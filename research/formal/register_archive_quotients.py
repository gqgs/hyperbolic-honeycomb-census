"""Independent finite coverage certificates for the 17 colored flag templates.

Read the checked-in Lean graph/table literals and private option archive.
An omitted-rank target component is traversed in rank order. Its least
rooted BFS code over all starting vertices identifies the colored graph
up to rank-preserving, tag-preserving isomorphism. A complete map from
one source template is verified once per such graph. Row permutations
identify every actual target instance with the corresponding dictionary
entry. All deduplication uses exact tuple equality.
"""
import argparse
import ast
import hashlib
import json
import lzma
import re
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parent / "paper/witnesses.txt.xz"
ARCHIVE_SHA = "2b045a757e33ba747338136fc6e757aeedee83e9b1544bf6ca5ac7ab47226592"
RANKS = tuple(tuple(r for r in range(4) if r != k) for k in range(4))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unpack(word, n):
    return tuple((word >> (9*i)) & 511 for i in range(n))


def pack(xs):
    require(all(0 <= x < 512 for x in xs), "invalid nine-bit field")
    return sum(x << (9*i) for i, x in enumerate(xs))


@dataclass(frozen=True)
class Table:
    n: int
    fixed: tuple
    tags: tuple
    options: tuple


def inputs():
    lib = []
    pattern = r"^def g(\d+) : Graph := ⟨(\d+),(\d+),(\d+),#\[([\d,]+)\]⟩$"
    for idx,k,last,tags,edges in re.findall(pattern,(HERE/'RegisterMarkLibrary.lean').read_text(),re.M):
        n = int(last)+1
        require(int(idx)==len(lib), "unexpected template order")
        table = tuple(unpack(int(a),n) for a in edges.split(','))
        lib.append((int(k),unpack(int(tags),n),table))
    require(len(lib)==17,"unrecognized physical template literals")
    tables = {}
    pattern = r"^def p(\d+)_(\d+) : Problem := ⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(true|false),#\[(.*?)\],\[.*\]⟩$"
    for c,j,n,a,b,d,tags,orders,signs,rev,opts in re.findall(pattern,(HERE/'Tables.lean').read_text(),re.M):
        n = int(n)
        options = tuple((int(u),int(v)) for u,v in re.findall(r"⟨(\d+),(\d+)⟩",opts))
        tables[int(c),int(j)] = Table(n,tuple(unpack(int(v),n) for v in (a,b,d)),unpack(int(tags),n),options)
    require(len(tables)==35,"unrecognized subgroup table literals")
    raw = lzma.decompress(ARCHIVE.read_bytes())
    require(hashlib.sha256(raw).hexdigest()==ARCHIVE_SHA, "unexpected archive")
    records = defaultdict(list)
    for line in raw.splitlines():
        c,j,*ids=map(int,line.split())
        records[c,j].append(tuple(ids))
    return lib,tables,records


def assemble(p,ids):
    used = word = 0
    for i in ids:
        require(0 <= i < len(p.options),"invalid option")
        dom,val=p.options[i]
        require(not (dom&used), "overlapping options")
        used |= dom
        word |= val
    require(used == (1<<p.n)-1,"incomplete options")
    return word


def rooted(tags,steps,start):
    n=len(tags)
    label=[-1]*n
    label[start]=0
    order=[start]
    code=[]
    for q in order:
        row=[tags[q]]
        for step in steps:
            t=step[q]
            index=label[t]
            if index<0:
                index=label[t]=len(order)
                order.append(t)
            row.append(index)
        code.append(tuple(row))
    return tuple(code),order


def match(lib,k,code):
    for t,(r,tags,steps) in enumerate(lib):
        if r!=k:
            continue
        for root,tag in enumerate(tags):
            if tag!=code[0][0]:
                continue
            result=[-1]*len(tags)
            result[root]=0
            walk=[root]
            valid=True
            for j in walk:
                q=result[j]
                if code[q][0]!=tags[j]:
                    valid=False
                    break
                for d,rk in enumerate(RANKS[k],1):
                    v=steps[rk][j]
                    w=code[q][d]
                    if result[v]<0:
                        result[v]=w
                        walk.append(v)
                    elif result[v]!=w:
                        valid=False
                        break
                if not valid:
                    break
            if valid and len(walk)==len(tags):
                verify_map(lib,k,code,t,result)
                return t,tuple(result)
    raise ValueError("no template projects onto quotient")


def verify_map(lib,k,code,t,mapping):
    omitted,tags,steps=lib[t]
    require(omitted==k and len(mapping)==len(tags) and set(mapping)==set(range(len(code))),
            "invalid source or incomplete target coverage")
    for j,q in enumerate(mapping):
        require(code[q][0]==tags[j], "map changes tag")
        for d,r in enumerate(RANKS[k],1):
            require(mapping[steps[r][j]]==code[q][d], "map changes a retained edge")


class Dictionary:
    def __init__(self,lib):
        self.lib=lib
        self.rooted={}
        self.entries=[]
        self.occurrences=Counter()
        self.full_edges=Counter()
        self.target_rows=Counter()

    def lookup(self,k,rootcode):
        key=k,rootcode
        if key not in self.rooted:
            columns=tuple(zip(*rootcode))
            canonical=min(rooted(columns[0],columns[1:],i)[0] for i in range(len(rootcode)))
            t,mapping=match(self.lib,k,canonical)
            entry=len(self.entries)
            self.entries.append((k,canonical,t,mapping))
            columns=tuple(zip(*canonical))
            for i in range(len(canonical)):
                code,order=rooted(columns[0],columns[1:],i)
                inverse=[-1]*len(order)
                for j,r in enumerate(order):
                    inverse[r]=j
                self.rooted.setdefault((k,code),(entry,tuple(inverse)))
        return self.rooted[key]

    def components(self,p,word,verify_instances=False):
        end=unpack(word,p.n)
        require(all(q<p.n and end[q]==i for i,q in enumerate(end)), "endpoint fails involution")
        steps=(end,*p.fixed)
        for k,ranks in enumerate(RANKS):
            kept=tuple(steps[r] for r in ranks)
            seen=bytearray(p.n)
            for q in range(p.n):
                if seen[q]:
                    continue
                code,order=rooted(p.tags,kept,q)
                dic,perm=self.lookup(k,code)
                vertices=tuple(order[j] for j in perm)
                _,expected,t,mapping=self.entries[dic]
                for x in vertices:
                    require(not seen[x],"component images overlap")
                    seen[x]=1
                if verify_instances:
                    # This check does not use BFS numbering or graph isomorphism.
                    for j,v in enumerate(vertices):
                        a,b,c,d=expected[j]
                        require(p.tags[v]==a and kept[0][v]==vertices[b] and
                                kept[1][v]==vertices[c] and kept[2][v]==vertices[d],
                                "component permutation fails on actual rows")
                self.occurrences[k]+=1
                self.full_edges[k]+=3*len(mapping)
                self.target_rows[k]+=len(vertices)
                yield k,dic,t,mapping,vertices


def record_witness(dic,p,word):
    charts=[]
    choices=[None]*(4*p.n)
    origins=[None]*len(choices)
    for k,_,t,mapping,vertices in dic.components(p,word,True):
        img=[vertices[z] for z in mapping]
        chart=len(charts)
        for j,q in enumerate(img):
            i=k*p.n+q
            if choices[i] is None:
                choices[i],origins[i]=chart,j
        charts.append((t,pack(img)))
    require(None not in choices and None not in origins,"missing chart above a state")
    return charts,pack(choices),pack(origins)


def audit(write=False):
    lib,tables,records=inputs()
    dic=Dictionary(lib)
    by_rank=[set() for _ in range(4)]
    record_count=0
    for key,vals in sorted(records.items()):
        p=tables[key]
        exact=[set() for _ in range(4)]
        for ids in vals:
            word=assemble(p,ids)
            for k,d,_,_,verts in dic.components(p,word,True):
                # This comparison retains the actual table's numbered flags.
                exact[k].add((d,pack(verts)))
        for k in range(4):
            by_rank[k].update(exact[k])
        record_count+=len(vals)
    items=sorted(dic.entries)
    encoding=json.dumps(items,separators=(",",":"))+"\n"
    if write:
        (HERE/"register_mark_dictionary.json").write_text(encoding)
    else:
        require((HERE/"register_mark_dictionary.json").read_text()==encoding,"dictionary differs")
    result={"archive_records":record_count,"library_templates":len(lib),
            "components_per_rank":[dic.occurrences[k] for k in range(4)],
            "target_rows_visited":[dic.target_rows[k] for k in range(4)],
            "template_edges_without_reuse":[dic.full_edges[k] for k in range(4)],
            "exact_numbered_components":[len(t) for t in by_rank],
            "rooted_codes":[sum(1 for a,c in dic.rooted if a==k) for k in range(4)],
            "unrooted_quotients":[sum(1 for a,*_ in items if a==k) for k in range(4)],
            "dictionary_template_edges":sum(3*len(m) for k,c,t,m in items),
            "dictionary_sha256":hashlib.sha256(encoding.encode()).hexdigest()}
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true",help="emit the JSON quotient dictionary")
    audit(parser.parse_args().write)
