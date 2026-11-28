"""Check the mixed RUP trace using bounded conditional-propagation cuts."""
import argparse
from pathlib import Path
from p25_original_check import joined
from p05_mixed_replay import Bundle, HERE, NAME, packfun, compile_serial, load_packet, mask, write


def portions(code,learned,first,position,group,cutsize):
    record=[];starts=[]
    for d,(row,units,fin) in enumerate(learned[position:position+group]):
        owner=first+position+d
        chunks=[units[k:k+cutsize] for k in range(0,len(units),cutsize)] or [[]]
        wanted=code[fin];sub=[]
        for part in reversed(chunks):
            sub.append(wanted)
            for prior,u in reversed(part):
                wanted=(wanted & ~(1<<(u^1))) | (code[prior]&~(1<<u))
        state=code[owner]
        starts.append(len(record))
        for k,(part,remain) in enumerate(zip(chunks,reversed(sub))):
            before=state
            for prior,u in part:
                if code[prior] & ~(state|1<<u):raise ValueError("unbound literal")
                state|=1<<(u^1)
            state&=remain
            final=1+fin if k+1==len(chunks) else 0
            record.append((owner,before,part,final))
        if code[fin]&~state:raise ValueError("conflict not covered")
    return record,starts


def local(bundle,code,learned,first,pos,group,cutsize):
    records,starts=portions(code,learned,first,pos,group,cutsize)
    tag=str(pos);size=len(records);lim=first+pos+len(starts);lo=first+pos
    bw=(len(code)-1).bit_length()+11
    defs=[];tests=[]
    for field,vs,chunk in [("before",[r[1] for r in records],8),
            ("commands",[sum(((idx<<11)|v)<<(bw*k) for k,(idx,v) in enumerate(r[2])) for r in records],8),
            ("shape",[len(units)+((owner-lo)<<4)+(final<<14) for owner,before,units,final in records],32),
            ("start",starts,16)]:
        defs+=packfun(field+tag,vs,chunk)
    if group>1024 or cutsize>=16:raise ValueError("owner or unit-count field overflow")
    defs.extend([f"def chunk{tag} (j : Nat) : MixedPropagation.Chunk :=",
        f"  let z:=shape{tag} j; ⟨{lo}+(z/16)%1024,before{tag} j,digits {1<<bw} (z%16) (commands{tag} j),z/16384⟩",
        f"def test{tag} (j : Nat) := MixedPropagation.valid word chunk{tag} {size} j",
        f"def begin{tag} (i : Nat) := MixedPropagation.entry word chunk{tag} {size} i (start{tag} (i-{lo}))"])
    for what,func,offset,length,stride in [("G","test",0,size,8),("E","begin",lo,len(starts),16)]:
        spans=[]
        for i in range(offset,offset+length,stride):
            n=min(stride,offset+length-i);h=what+tag+"_"+str(i)
            tests.append(f"private theorem {h} : segment {func}{tag} {i} {n}=true := by decide +kernel")
            spans.append((i,n,h))
        js,total=joined(func+tag,spans,what+tag+"J")
        tests.extend(js)
        tests.extend([f"private theorem {what}{tag} (i : Nat) (lb : {offset}≤i) (ub : i<{offset+length}) : {func}{tag} i=true :=",
               f"  P25UpperChunks.checkedAt _ {offset} {length} i lb ub {total}"])
    tests.extend([f"theorem marked{tag} (a : Nat → Bool) (i : Nat) (lb : {lo}≤i) (ub : i<{lim})",
        "    (prior : ∀ k<i,Sat a (word k)) : Sat a (word i) :=",
        f"  MixedPropagation.learned a word chunk{tag} {size} i _ prior (E{tag} i lb ub) (fun k hk => G{tag} k (Nat.zero_le _) hk)"])
    return bundle.emit("ChunkProof"+tag,[NAME+"Masks","P05MixedChunks"],[*defs,*tests]),(lo,len(starts),"marked"+tag)


def span(reg):
    if len(reg)==1:return [f"exact {reg[0][2]} a i lb ub prior"]
    m=len(reg)//2;k=reg[m][0]
    return [f"by_cases h : i < {k}","· have ub := h",*["  "+s for s in span(reg[:m])],"· have lb := Nat.le_of_not_gt h",*["  "+s for s in span(reg[m:])]]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path);p.add_argument("--start",type=int,default=0);p.add_argument("--count",type=int)
    p.add_argument("--group",type=int,default=64);p.add_argument("--cut-size",type=int,default=5)
    p.add_argument("--run",action="store_true");p.add_argument("--resume",action="store_true")
    p.add_argument("--dependency",type=Path,action="append",default=[]);p.add_argument("--rss-kib",type=int,default=970000)
    a=p.parse_args();out=a.output.resolve();out.mkdir(exist_ok=True,parents=True)
    doc,learned=load_packet();first=len(doc["inputs"]);stop=first+len(learned)
    code=[mask(c) for _,c in doc["inputs"]]+[mask(c) for c,_,_ in learned]
    b=Bundle(out);b.modules.append("P05MixedChunks");regions=[];files=[]
    count=min(len(learned)-a.start,a.count or len(learned))
    for pos in range(a.start,a.start+count,a.group):
        m,r=local(b,code,learned,first,pos,min(a.group,a.start+count-pos),a.cut_size);files.append(m);regions.append(r)
    if count==len(learned) and a.start==0:
        b.emit("Propagation",files,[
            f"theorem contradiction (a : Nat → Bool) (sources : ∀ i < {first},Sat a (word i)) : False := by",
            f"  have every (i : Nat) (ub : i<{stop}) : Sat a (word i) := by",
            "    induction i using Nat.strongRecOn with","    | ind i ih =>",f"      by_cases h : i<{first}",
            "      · exact sources i h","      have lb := Nat.le_of_not_gt h",
            "      have prior (j : Nat) (hj : j<i) := ih j hj (Nat.lt_trans hj ub)",
            *["      "+s for s in span(regions)],f"  have final := every {stop-1} (by decide)",
            f"  rw [show word {stop-1}=0 from by decide +kernel] at final","  exact none_zero _ final","#print axioms contradiction"])
    write(out/"mixed-chunk-modules.txt","\n".join(b.modules)+"\n")
    if a.run:compile_serial(out,b.modules,[d.resolve() for d in a.dependency],a.rss_kib,a.resume)
if __name__=="__main__":main()
