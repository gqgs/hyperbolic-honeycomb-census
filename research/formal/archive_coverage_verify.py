"""Independent replay of a witness stream as rank-closed product-graph relations.

The source and target selectors are decoded from the literal Lean inputs. Each
root pair is closed under the three fixed ranks once. At every record the
resulting relation must preserve state type and close under both actual
assembled endpoint transitions. No invariant or packing of projected images
is used by this checker.
"""
import argparse
import ast
from functools import cache
from hashlib import sha256
import lzma
from pathlib import Path
import re
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
LARGE={"p0_5":28354,"p1_4":29160,"p2_5":31912}
SMALL={"p0_1":"OneCapPositive","p0_2":"Proper0H2","p0_3":"Conjugate0H3Ordered","p0_4":"Conjugate0H4Ordered",
       "p1_1":"Proper1H1","p1_2":"Proper1H2","p1_3":"Proper1H3","p2_1":"ThreeCapPositive","p2_2":"Proper2H2",
       "p2_3":"Conjugate2H3Ordered","p2_4":"Conjugate2H4Ordered"}
FULL={"p0_0","p1_0","p2_0","p4_0","p5_0"}


def require(h,why):
    if not h:raise ValueError(why)


@cache
def inputs():
    text=(HERE/"Tables.lean").read_text();out={}
    rows=re.findall(r"^def (p\d+_\d+) : Problem := ⟨(\d+),(\d+),(\d+),(\d+),(\d+),[^#]+#\[(.*?)\],(\[.*\])⟩$",text,re.M)
    for name,size,*fields,charts,ors in rows:
        n=int(size)
        def unpack(s):
            t=int(s);l=[]
            for _ in range(n):
                l.append(t%512);t//=512
            require(not t,"bad fixed rank or chart padding")
            return l
        r=[unpack(w) for w in fields[:3]];kind=[v%7 for v in unpack(fields[3])];options=[]
        for d,w in re.findall(r"⟨(\d+),(\d+)⟩",charts):
            d=int(d);w=unpack(w)
            require(d<1<<n and all(v<n and ((d>>i)&1 or v==0) for i,v in enumerate(w)),"bad chart domain")
            options.append([(i,v) for i,v in enumerate(w) if (d>>i)&1])
        out[name]=r,kind,options
    require(len(out)==35,"missing original table")
    return out


def source_columns(name,count,dirs):
    name_upper=name.upper().replace("_","");options=len(inputs()[name][2])
    file=f"TrivialPositive{name_upper}N{count}Columns.lean"
    q=next((p/file for p in [*dirs,HERE/f".trivial-positive/p{name[1]}"] if (p/file).exists()),None)
    if q is None:raise FileNotFoundError(file)
    text=q.read_text(); root=re.search(r"^def columns \(i : Nat\) : Nat := (\w+) i$",text,re.M)[1]
    leaf={m:(int(at),[int(x,16) for x in a.split(",")]) for m,a,at in re.findall(
        r"^private def (\w+) \(i : Nat\) : Nat := \(#\[([^\]]*)\] : Array \(Nat\)\)\[\(i-(\d+)\)\]\?\.getD 0$",text,re.M)}
    branch={m:(int(k),lo,hi) for m,k,lo,hi in re.findall(
        r"^private def (\w+) \(i : Nat\) : Nat := if i < (\d+) then (\w+) i else (\w+) i$",text,re.M)}
    rows=[[] for _ in range(count)]
    for i in range(options):
        node=root;path=set()
        while node not in leaf:
            require(node not in path,"cyclic bit-column definition");path.add(node)
            k,a,b=branch[node];node=a if i<k else b
        lo,vals=leaf[node];j=max(0,i-lo)
        v=vals[j] if j<len(vals) else 0
        for b,c in enumerate(v.to_bytes((count+7)//8,"little")):
            if c:
                for a in range(8):
                    if (c>>a)&1:rows[b*8+a].append(i)
    return rows


def source_rows(name,dirs,named):
    if name in LARGE:return source_columns(name,LARGE[name],dirs)
    if name in SMALL:
        line=next(l for l in (HERE/(SMALL[name]+".lean")).read_text().splitlines()
                  if l.startswith("def markings : List (List Nat) := "))
        return ast.literal_eval(line.split(":=",1)[1].strip())
    require(name in FULL,"unexpected source")
    return [mask_ids(v) for tab,v in named if tab==name]


def mask_ids(v):return [i for i in range(v.bit_length()) if v>>i&1]


def archive():
    # Read the literal record concatenation in its declared order.
    total=(HERE/"RegisterTotals.lean").read_text().split("def records :",1)[1].split("\n\n",1)[0]
    order=re.findall(r"\((m\d+_\d+)\.map",total)
    text=(HERE/"RuntimeData.lean").read_text();values={};out=[]
    for m,s in re.findall(r"^def (m\w+) : List Nat := (.+)$",text,re.M):
        if s.startswith("["):values[m]=ast.literal_eval(s)
        else:
            require(re.fullmatch(r"[()\s+m0-9_b]+",s) is not None,"unknown archive list expression")
            values[m]=[v for ref in re.findall(r"m\d+_\d+(?:b\d+)?",s) for v in values[ref]]
    for m in order:out.extend(("p"+m[1:],v) for v in values[m])
    require(len(order)==15 and len(out)==10242,"wrong named input")
    return out


def endpoint(name,ids):
    r,kind,options=inputs()[name];end=[-1]*len(kind)
    for i in ids:
        require(0<=i<len(options),"chart index out of range")
        for x,y in options[i]:
            if end[x]!=-1:raise ValueError("overlap in literal assembly")
            end[x]=y
    require(-1 not in end,"incomplete assembly")
    return end


@cache
def relation(source,target,root):
    ss,st,_=inputs()[source];ts,tt,_=inputs()[target]
    require(root<len(tt),"root out of range")
    pairs={(0,root)};work=[(0,root)]
    while work:
        x,y=work.pop()
        require(st[x]==tt[y],"paired roots have distinct metric types")
        for r in range(3):
            z=(ss[r][x],ts[r][y])
            if z not in pairs:pairs.add(z);work.append(z)
    return pairs


def verify(packet,dirs):
    data=lzma.decompress(packet.read_bytes());named=archive()
    targets=[endpoint(n,mask_ids(m)) for n,m in named]
    names=[n for n in inputs() if n in LARGE or n in SMALL or n in FULL]
    i=0;positive=0;seen=set()
    for s in names:
        for raw in source_rows(s,dirs,named):
            require(3*i+3<=len(data),"truncated cover")
            w=int.from_bytes(data[3*i:3*i+3],"little");j=w%16384;root=w//16384
            require(j<len(named),"invalid target index")
            t,_=named[j];pair=relation(s,t,root);a=endpoint(s,raw);b=targets[j]
            if any((a[x],b[y]) not in pair for x,y in pair):raise ValueError(("rank zero fails",s,i,j,root))
            i+=1;positive+=len(pair);seen.add(j)
        print(s,"cumulative raw markings",i,flush=True)
    require(3*i==len(data),"trailing cover data")
    require(len(seen)==len(named),"some archive targets have no witness fiber")
    print(i,"witnesses;",positive,"rank-zero pair checks;",len(seen),"different named positions;",
          relation.cache_info().currsize,"fixed-rank product relations;",sha256(data).hexdigest())


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("packet",nargs="?",type=Path,default=HERE/"archive_coverage.xz")
    p.add_argument("--positive-dir",type=Path,action="append",default=[])
    p.add_argument("--tamper-test",action="store_true",help="change the first target within its original table")
    a=p.parse_args()
    if a.tamper_test:
        raw=bytearray(lzma.decompress(a.packet.read_bytes()))
        w=int.from_bytes(raw[:3],"little");require(w%16384 in (0,1),"unexpected two-row pilot")
        raw[:3]=(w^1).to_bytes(3,"little")
        with TemporaryDirectory() as d:
            mutant=Path(d)/"wrong-target.xz";mutant.write_bytes(lzma.compress(raw))
            try:verify(mutant,a.positive_dir)
            except ValueError as err:
                reason=err.args[0]
                require(isinstance(reason,tuple) and reason[:3]==("rank zero fails","p0_0",0),"unexpected rejection")
                print("semantic tamper rejected at the first actual rank-zero transition")
            else:raise RuntimeError("accepted wrong registered endpoint")
    else:verify(a.packet,a.positive_dir)
