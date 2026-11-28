"""Generate an original-table upper proof for a requested zero subcube.
Search reads the actual p0_5 chart incidence and polygon action. Already proved
singleton exclusions are used as clause lemmas. A nonzero leaf aborts the run.
"""
import argparse
import json
import os
import re
import subprocess
from pathlib import Path
from p05_upper_seed_proof import Builder
from p05_upper_sample import literal,close
HERE=Path(__file__).resolve().parent
WORK=HERE/".p05-chart2"

class NegativeIndex(dict):
    """Search existing cores by an anchor option, preserving insertion order."""
    def __init__(self):
        super().__init__()
        self.bins={}
        self.empty=None
    def __setitem__(self,key,value):
        if key not in self:
            if key==0:self.empty=len(self)
            else:
                # The least-populated current option bin spreads long cores.
                available=[]
                left=key
                while left:
                    bit=left&-left;left-=bit;available.append(bit)
                anchor=min(available,key=lambda bit:(len(self.bins.get(bit,())),bit))
                self.bins.setdefault(anchor,[]).append((len(self),key))
        super().__setitem__(key,value)
    def first(self,mask):
        whole=mask;best=self.empty;result=0 if best is not None else None
        while mask:
            bit=mask&-mask
            for position,core in self.bins.get(bit,()):
                if best is not None and position>=best:break
                if core&whole==core:
                    best=position;result=core;break
            mask-=bit
        return result

class ZeroCube(Builder):
    def __init__(self,options):
        super().__init__(options[0],WORK)
        self.zero=NegativeIndex()
        self.options=options;self.prefix="P05Cube"+"x".join(map(str,options))
        for name,theorem in [("DeadOptionsP05","DeadOptions.P05.excluded"),("DeadOptionsP05Split","DeadOptions.P05.Split.excluded")]:
            src=(HERE/(name+".lean")).read_text()
            found=re.search(r"^def options : List Nat := (\[[^\n]*\])",src,re.M)
            for i in json.loads(found[1]):
                m=1<<i
                self.zero[m]=self.theorem(m,0,f"P05Chart2.absent_zero (i:={i}) (by decide +kernel) (fun _ sol => {theorem} sol {i} (by decide +kernel))")
        for i in [9,12,211,222,243,256]:
            self.zero[1<<i]="Census."+("P05UpperRows.Chart9.completions" if i==9 else "P05Relabel.completions_"+str(i))
        self.singles=sum(k for k in self.zero if k.bit_count()==1)
    def earlier(self,m):return self.zero.first(m)
    def choose(self,s):
        g=self.g
        off=s[1]|self.singles
        unhit=[j for j,row in enumerate(g.row_masks) if not s[0]&row]
        unhit.sort(key=lambda j:((g.row_masks[j]&~off).bit_count(),j))
        best=None;key=None
        for j in unhit:
            live=[]
            for i in g.rows[j]:
                if off & g.bits[i]:continue
                if self.earlier(s[0]|g.bits[i]) is not None:continue
                t=g.add(s,i,g.pairs)
                if t is not None:live.append((i,t))
                if key and len(live)>key[0]:break
            score=(len(live),-sum(sum(bool(t[0]&rm) for rm in g.row_masks) for _,t in live))
            if key is None or score<key:
                key=score;best=(j,dict(live))
                if not live:break
        return best
    def generate_cube(self):
        s=self.g.root;seed=0
        for i in self.options:
            s=self.g.add(s,i,self.g.pairs);seed|=1<<i
        if s is None:raise ValueError("direct polygon contradiction")
        n,core,proof=self.visit(s,seed)
        if any("terminal_one" in v for v in self.seq):raise ValueError("acceptance checks are outside this upper proof")
        if n and not isinstance(self,UpperCube):raise ValueError("cube has a positive leaf")
        end=proof if n else self.weaken(core,proof,seed)
        ns="Census.P05UpperRows."+self.prefix
        mods=[]
        for j in range(0,len(self.seq),64):
            mod=self.prefix+f"B{j//64:03}"
            imports=["import "+mods[-1]] if mods else ["import P05Chart2Cut","import P05RelabelCounts"]
            if not mods and n:imports.append("import trivial_search_upper_rules")
            lines=imports+["namespace "+ns,"open TrivialMask TrivialChain.p0_5","set_option Elab.async false",
                "set_option maxHeartbeats 0","set_option maxRecDepth 100000",
                "set_option exponentiation.threshold 2048","",*self.seq[j:j+64],"end "+ns]
            (WORK/(mod+".lean")).write_text("\n".join(lines)+"\n");mods.append(mod)
        name="bound" if n else "excluded"
        relation=f" ≤ {n}" if n else "=0"
        output=[f"import {mods[-1]}","namespace "+ns,"open TrivialMask",
                f"theorem {name} : count p0_5 {seed}{relation} := {end}",
                "#print axioms "+name,"end "+ns]
        (WORK/(self.prefix+".lean")).write_text("\n".join(output)+"\n")
        mods.append(self.prefix)
        print(self.options,"upper",n,"tree",dict(self.stats),"statements",len(self.seq),"modules",len(mods),flush=True)
        return mods

class UpperCube(ZeroCube):
    """Count at most one for a complete row cover, using no acceptance test."""
    def upper(self,m,n,term):
        key=(m,("upper",n))
        if key not in self.fact:
            name="n"+str(len(self.seq))
            self.seq.append(f"theorem {name} : count problem {m} ≤ {n} :=\n  {term}\n")
            self.fact[key]=name
        return self.fact[key]
    def rewind(self,events,val,end):
        if not val:return super().rewind(events,val,end)
        for m,i,x,path,z in reversed(events):
            w=f"⟨{x},{literal(path)},{z}⟩"
            end=self.upper(m,val,f"Nat.le_trans (close_eq {m} {i} {w} (by decide +kernel) (by decide +kernel)).le {end}")
        return end
    def sum_proof(self,m,row,proofs):
        if all(not val for val,_,_ in proofs):return super().sum_proof(m,row,proofs)
        tail=f"(TrivialRectangle.endUpper (p:=problem) (m:={m}))";n=0
        for i,(v,core,p) in reversed(list(zip(self.g.rows[row],proofs))):
            if not v:p=self.weaken(core,p,m|1<<i)
            h=p if v else f"({p}).le"
            tail=f"(TrivialRectangle.addUpper (i:={i}) (a:={v}) (b:={n}) {h} {tail})"
            n+=v
        return self.upper(m,n,f"TrivialRectangle.splitUpper good_p0_5 (j:={row}) (r:={literal(self.g.rows[row])}) (by decide +kernel) {tail}")
    def visit(self,s,seed):
        self.stats["visited"]+=1
        known=self.earlier(seed)
        if known is not None:return 0,known,self.zero[known]
        ev,m,failure=close(seed,self.geom)
        if failure or m!=s[0]:raise ValueError("independent closure mismatch")
        known=self.earlier(m)
        if known is not None:
            node=self.theorem(m,0,self.weaken(known,self.zero[known],m))
            root=self.rewind(ev,0,node);self.zero[seed]=root
            return 0,seed,root
        chosen=self.choose(s)
        if chosen is None:
            node=self.upper(m,1,f"TrivialRectangle.fullUpper good_p0_5 {m} (by decide +kernel)")
            return 1,seed,self.rewind(ev,1,node)
        row,live=chosen
        children=[]
        for i in self.g.rows[row]:
            if i in live:children.append(self.visit(live[i],m|1<<i))
            else:children.append((0,*self.exclusion(m,i)))
        total=sum(v for v,_,_ in children)
        if total:return total,seed,self.rewind(ev,total,self.sum_proof(m,row,children))
        core=0
        for i,(_,child,_) in zip(self.g.rows[row],children):core|=child&~(1<<i)
        if core&~m:raise ValueError("extraneous premise")
        node=self.sum_proof(core,row,children);self.zero[core]=node
        if not core&~seed:return 0,core,node
        end=self.rewind(ev,0,self.theorem(m,0,self.weaken(core,node,m)));self.zero[seed]=end
        return 0,seed,end

def lean_env():
    dirs=[WORK,*[HERE/d for d in [".wide-canonical",".p05-upper/charts",".p05-upper",
       ".dead-options",".trivial-search",".bit-rup-work",".trivial-prefix",".finite-positive",".finite-new",
       ".one-release",".checked"]],*sorted((HERE/".lake/packages").glob("*/.lake/build/lib/lean"))]
    return dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,dirs)))

def build(mod,where):
    out=WORK/(mod+".olean")
    subprocess.run([str(HERE.parent/"lean-4.24.0-linux/bin/lean"),"-j1","-M680","-s49152","--root=.","-o",
                    str(out),mod+".lean"],cwd=where,env=lean_env(),check=True)
    print("checked",mod,flush=True)
if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__);a.add_argument("options",nargs="+",type=int)
    a.add_argument("--build",action="store_true");a.add_argument("--resume",action="store_true")
    a.add_argument("--upper",action="store_true",help="permit terminal rows, bounding each by one independently of acceptance")
    args=a.parse_args();WORK.mkdir(exist_ok=True)
    modules=(UpperCube if args.upper else ZeroCube)(args.options).generate_cube()
    if args.build:
        if not (WORK/"P05Chart2Cut.olean").exists() or not args.resume:build("P05Chart2Cut",HERE)
        for mod in modules:
            if not args.resume or not (WORK/(mod+".olean")).exists():build(mod,WORK)
