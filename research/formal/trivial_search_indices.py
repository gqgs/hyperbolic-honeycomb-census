"""Generate and hash three actual indexed chart dictionaries and polygon rule examples."""
import argparse
from pathlib import Path
from trivial_search import HERE, NAMES
from three_cap_positive import lane, table_data


def chunks(vals):
    return "#[\n  "+",\n  ".join("#["+ ",".join(hex(x) for x in vals[j:j+16])+"]"
                                 for j in range(0,len(vals),16))+"]"


def generate(name):
    n,rank1,_,_,_,orders,_,opts=table_data(name)
    packed=[0]*n
    matrix=[{} for x in range(n)]
    supports=[]
    for i,(dom,value) in enumerate(opts):
        active=[x for x in range(n) if dom>>x&1]
        assert len(active)<64 and i+1<1024
        supports.append(len(active)+sum(x<<(6+9*j) for j,x in enumerate(active)))
        for x in active:
            y=lane(rank1,lane(value,x))
            if y in matrix[x]:
                raise ValueError("nonunique successor")
            matrix[x][y]=i
            packed[x]|=(i+1)<<(10*y)
    both={}
    for start in range(n):
        if lane(orders,start)!=3: continue
        for y,i in matrix[start].items():
            for z,j in matrix[y].items():
                if i==j or opts[i][0]&opts[j][0]: continue
                k=matrix[z].get(start)
                if k is not None and k in (i,j): continue
                both.setdefault(k is None,(start,[i,j],z,k))
    if len(both)!=2:
        raise ValueError("missing force or contradiction examples")
    out=["import Tables","import trivial_search_rules","",f"namespace Census.TrivialChain.{name}",
         "open TrivialMask PositiveSearch","set_option maxHeartbeats 0","set_option maxRecDepth 100000",
         "set_option Elab.async false",f"abbrev problem := Census.{name}",
         "def entries : Array (Array Nat) := "+chunks(packed),
         "def flags : Array (Array Nat) := "+chunks(supports),
         "def index : Index := readIndex entries","def support : Supports := readSupport flags",""]
    def proof(kind,size=6):
        leaves=[]
        for lo in range(0,len(opts),size):
            count=min(size,len(opts)-lo)
            arg="sparse problem index support" if kind=="index" else "cleanBlock problem"
            lab=f"{kind}_{lo}_{count}"
            out.append(f"private theorem {lab} : {arg} {lo} {count}=true := by decide +kernel")
            leaves.append((lo,count,lab))
        while len(leaves)>1:
            nex=[]
            for j in range(0,len(leaves),2):
                if j+1==len(leaves):
                    nex.append(leaves[j]);continue
                lo,a,left=leaves[j]
                _,b,right=leaves[j+1]
                lab=f"{kind}_{lo}_{a+b}"
                join="sparse_join problem index support" if kind=="index" else "clean_join problem"
                out.extend([f"private theorem {lab} : {arg} {lo} {a+b}=true :=",
                            f"  {join} {lo} {a} {b} {left} {right}"])
                nex.append((lo,a+b,lab))
            leaves=nex
        return leaves[0][2]
    ip=proof("index")
    cp=proof("clean")
    out += [f"theorem indexed : Represents problem index := sparse_checked problem index support {ip}",
            f"theorem cleanOptions : clean problem=true := clean_checked problem {cp}"]
    for missing,(s,route,z,k) in both.items():
        mask=sum(1<<i for i in route)
        w=f"⟨{s},{str(route).replace(' ','')},{z}⟩"
        if missing:
            out+= [f"theorem example_reject : Impossible problem {mask} :=",
                   f"  reject cleanOptions index indexed {w} (by decide +kernel) (by decide +kernel)"]
        else:
            out+= [f"theorem example_force : Forces problem {mask} (2^{k}) :=",
                   f"  force cleanOptions index indexed {w} (by decide +kernel) (by decide +kernel)"]
    out+=["#print axioms indexed","#print axioms example_force","#print axioms example_reject",
          f"end Census.TrivialChain.{name}",""]
    return "\n".join(out)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    for name in NAMES:
        target=HERE/f"trivial_search_{name}.lean"
        text=generate(name)
        if args.check:
            if target.read_text()!=text:
                raise ValueError(f"Mismatch in {target.name}")
        else:
            target.write_text(text)
        print(target.name,len(text),flush=True)
