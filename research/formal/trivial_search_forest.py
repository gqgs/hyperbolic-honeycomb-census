"""Encode the exact signed-clause projection and leaf-indexed arithmetic forest.

'pack' checks global IDs and signed sets from the independently generated whole
packet. 'emit' needs only the compact archive and Python's standard library.
The emitted modules use Lean constructors and data literals, no evaluator oracle.
"""
import argparse
from array import array
from collections import Counter
from hashlib import sha256
import json
import lzma
from pathlib import Path
import struct

K = 30
WIDTH = 10  # little-endian base-64 digits + ASCII 33, at fixed byte offsets
HEADER = struct.Struct("<8sIIII")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pack(directory, output):
    from three_cap_positive import table_data
    from trivial_search_trim_upper import Reader, roots

    path = lambda suffix: directory / ("p2_5." + suffix + ".xz")
    rows = table_data("p2_5")[-2]
    require(len(rows)==K and all(len(set(r))==len(r) and 0<len(r)<=K for r in rows),
            "unexpected original selector rows")
    tr = Reader(lzma.decompress(path("tree").read_bytes()), b"CROW1")
    nodes, refs = [], set()
    while tr.pos<len(tr.data):
        tag, seed, rk, edges = roots(tr, rows)
        if tag:
            refs.update(ref for mode,ref in edges if mode==0)
        else:
            refs.update(ref-1 for _,ref in edges if ref)
        nodes.append((tag, seed, rk, edges))
    del tr
    clauses, used = {}, set()
    total = 0
    with lzma.open(path("inputs"), "rt") as f:
        for line in f:
            signed, kind, _ = json.loads(line)
            require(kind in {"row","clash","path"}, "non-universal source clause")
            if total in refs:
                clauses[total] = tuple(2*(abs(i)-1)+int(i>0) for i in signed)
            total += 1
    base = total
    rr = Reader(lzma.decompress(path("rup").read_bytes()), b"CRUP1")
    while rr.pos<len(rr.data):
        lits = rr.seq()
        if total in refs:
            clauses[total] = tuple(lits)
        rr.seq()
        total += 1
    del rr
    require(set(clauses)==refs and total<2**20, "missing global clause")
    payload = bytearray(8*K*len(nodes))
    shape = bytearray()
    reached = set()
    states = [(len(nodes)-1, ())]
    stats = Counter()

    def fill(node, slot, chart, path, positive, position, ref):
        if ref is None:
            require(positive and chart in path, "missing chart implication")
            w = position
        else:
            head = 2*chart+int(positive)
            lits = set(clauses[ref])
            require(head in lits, "distinguished chart is absent from packet clause")
            prem = lits-{head}
            require(all(not li%2 and li//2 in path for li in prem),
                    "premise outside actual ancestor path")
            code = sum(1 << path.index(li//2) for li in prem)
            w = (((code<<20) | (ref+1))<<6) | position
            reconstructed = {2*j for a,j in enumerate(path) if (w>>26)>>a & 1}
            reconstructed.add(head)
            require(((w>>6)%(2**20)-1, reconstructed)==(ref,lits),
                    "failed signed global-clause round trip")
            if positive and chart in path:
                stats["redundant"] += 1
            else:
                used.add(ref)
                stats["positive_facts" if positive else "negative_facts"] += 1
        require(0<=w<1<<(6*WIDTH), "word outside printable payload")
        struct.pack_into("<Q",payload,8*(K*node+slot),w)

    while states:
        node, path = states.pop()
        require(node not in reached, "positive structure is not a tree")
        reached.add(node)
        tag, seed, rk, edges = nodes[node]
        require(set(seed)<=set(path), "child seed absent from descended path")
        if tag:
            stats["splits"] += 1
            for slot, (i, (mode, ref)) in enumerate(zip(rows[rk],edges,strict=True)):
                if mode==0:
                    fill(node,slot,i,path,False,0,ref)
                else:
                    require(mode==1 and ref<node,"positive subtree is not earlier")
                    states.append((ref,(i,)+path))
        else:
            stats["leaves"] += 1
            marks=dict(edges)
            require(len(marks)==len(edges),"duplicate leaf chart")
            for j,r in enumerate(rows):
                chosen = [i for i in r if i in marks]
                require(len(chosen)==1,"leaf does not fix a real row")
                i,=chosen
                fill(node,j,i,path,True,r.index(i),marks[i]-1 if marks[i] else None)
        stats["depth"] = max(stats["depth"],len(path))
    require(len(reached)==len(nodes),"disconnected positive shape")
    for node,(tag,_,rk,edges) in enumerate(nodes):
        if not tag:
            shape.append(0)
        else:
            keep = [(j,ref) for j,(mode,ref) in enumerate(edges) if mode]
            require(len(keep)>0, "all-dead shape node")
            shape.extend((rk+1,len(keep)))
            for j,child in keep:
                shape.extend(struct.pack("<BI",j,child))
    raw = HEADER.pack(b"PCFORE01",len(nodes),stats["leaves"],len(shape),len(payload))+shape+payload
    output.write_bytes(lzma.compress(raw, format=lzma.FORMAT_XZ, preset=6))
    print(json.dumps(dict(nodes=len(nodes), global_rows=total, originals=base, used_ids=len(used),
                          distinct_packet_ids=len(refs), **stats, archive_sha256=sha256(output.read_bytes()).hexdigest()),sort_keys=True))


def emit(archive, dest):
    dest.mkdir(parents=True,exist_ok=True)
    raw = lzma.decompress(archive.read_bytes())
    magic,n,leaves,shape_bytes,payload_bytes = HEADER.unpack_from(raw)
    require(magic==b"PCFORE01" and payload_bytes==n*8*K
            and len(raw)==HEADER.size+shape_bytes+payload_bytes, "incorrect forest archive")
    data = memoryview(raw)
    begin=HEADER.size+shape_bytes
    # Pure Nat pages keep each kernel lookup logarithmic in the number of
    # nodes. Each eight-node block stores 240 words in a single exact Nat.
    words=[v for v, in struct.iter_unpack("<Q",data[begin:])]
    wbits=max(1,max(words).bit_length())
    require(wbits<=6*WIDTH,"payload truncation")
    def tree(xs,var,offset):
        if len(xs)==1:
            return xs[0]
        k=len(xs)//2
        return f"(if {var} < {offset+k} then {tree(xs[:k],var,offset)} else {tree(xs[k:],var,offset+k)})"
    word_modules=[]
    for page,lo in enumerate(range(0,n,1024)):
        name=f"P25ForestWords{page:03}"
        values=[]
        for start in range(lo,min(n,lo+1024),8):
            chunk=words[K*start:K*(start+8)]
            packed=0
            for w in reversed(chunk):
                packed=(packed<<wbits)+w
            values.append(hex(packed))
        val=tree(values,"block",lo//8)
        (dest/(name+".lean")).write_text("namespace Census.TrivialForest.P25\n"
            +f"def bin{page} (block : Nat) : Nat := {val}\nend Census.TrivialForest.P25\n")
        word_modules.append(name)
    wmods="P25ForestWords"
    router=tree([f"bin{j} (id/8)" for j in range(len(word_modules))],"page",0)
    (dest/(wmods+".lean")).write_text("".join("import "+m+"\n" for m in word_modules)
        +"namespace Census.TrivialForest.P25\n"
        +"def word (id slot : Nat) : Nat :=\n  let page := id/1024\n  let packed := "+router+"\n"
        +f"  (packed >>> ({wbits}*((id%8)*30+slot))) % {1<<wbits}\nend Census.TrivialForest.P25\n")
    word_modules.append(wmods)
    at = HEADER.size
    expr, size, mass = [], [], []
    declarations, modules = [], []
    last="trivial_search_forest_shape"
    def flush():
        nonlocal last
        module=f"P25ForestShape{len(modules):03}"
        src=(f"import {last}\nnamespace Census.TrivialForest.P25\n"
             "set_option maxRecDepth 8192\nset_option maxHeartbeats 0\nset_option Elab.async false\n"
             +"\n".join(declarations)+"\nend Census.TrivialForest.P25\n")
        (dest/(module+".lean")).write_text(src)
        modules.append(module)
        last=module
        declarations.clear()
    for i in range(n):
        op=data[at]
        at+=1
        if op==0:
            expression=f"(.leaf {i})"
            work=b=1
        else:
            length=data[at]
            at+=1
            active=[]
            prev=-1
            for _ in range(length):
                slot,child=struct.unpack_from("<BI",data,at)
                at+=5
                require(prev<slot<K and child<i and expr[child], "malformed subtree")
                active.append((slot-prev-1,child))
                prev=slot
            t=".nil"
            b=0
            work=1
            for skip,child in reversed(active):
                t=f"(.next (a:={size[child]}) (b:={b}) {skip} {expr[child]} {t})"
                b+=size[child]
                work+=mass[child]
                expr[child]=None
            expression=f"(.split {i} {op-1} {t})"
        if work>=48 or i+1==n:
            label="rootShape" if i+1==n else f"sub{i}"
            declarations.append(f"def {label} : Shape 30 {b} := {expression}\n")
            expression=label
            work=1
            if len(declarations)>=16 or i+1==n:
                flush()
        expr.append(expression)
        size.append(b)
        mass.append(work)
    require(at==begin and size[-1]==leaves==31912,"unexpected root capacity")
    (dest/"P25ForestUpper.lean").write_text(
        f"import {last}\nimport P25ForestWords\nimport trivial_search_forest\n"
        +"namespace Census.TrivialForest.P25\n"
        +"set_option maxHeartbeats 0\nset_option maxRecDepth 20000\n"
        +"def schema : Schema p2_5 30 where\n"
        +"  row j := p2_5.rows.get j\n  real j := List.get_mem p2_5.rows j\n"
        +"  covers r hr := List.mem_iff_get.mp hr\n"
        +"  nonempty j := by\n"
        +"    have h : p2_5.rows.all (fun r => decide (0 < r.length))=true := by decide +kernel\n"
        +"    exact of_decide_eq_true (List.all_eq_true.mp h _ (List.get_mem p2_5.rows j))\n"
        +"def Uses (f : Fact) := used schema word [] rootShape f\n"
        +"theorem upper (clauses : ∀ f, Uses f → f.Valid p2_5) : (fullSolutions p2_5).length ≤ 31912 :=\n"
        +"  root_bound TrivialMask.good_p2_5 schema word rootShape clauses\n"
        +"#print axioms upper\nend Census.TrivialForest.P25\n")
    (dest/"P25Forest.modules").write_text("\n".join(word_modules+modules+["P25ForestUpper"])+"\n")
    print(f"{n} tree constructors, {leaves} leaves, {len(modules)} shape modules, {len(word_modules)-1} random-access Nat-word pages")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    sub=parser.add_subparsers(dest="mode",required=True)
    for cmd in ("pack","emit"):
        part=sub.add_parser(cmd)
        part.add_argument("source",type=Path)
        part.add_argument("target",type=Path)
    args=parser.parse_args()
    (pack if args.mode=="pack" else emit)(args.source,args.target)
