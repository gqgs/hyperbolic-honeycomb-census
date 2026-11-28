"""Generate auditable Lean exact-count proofs for complete one-chart branches.

The search runs on the literal flag table with no solution list, expected count
or full row-tree packet. At each arithmetic split it recomputes every alternate
child. A rejected seed can reuse any earlier impossible subset. All operations,
including subset checks, compulsory row sums and leaf acceptance, are checked in Lean.
"""
import argparse
from collections import Counter
from pathlib import Path
import os
import subprocess
import shutil
from time import monotonic
from p05_upper_python import Geometry
from p05_upper_sample import geometry,close,literal

HERE=Path(__file__).resolve().parent


def elements(mask):
    while mask:
        b=mask&-mask;mask^=b;yield b.bit_length()-1


def support(m,geom):
    """Trace the chosen assumptions needed for one forced-overlap contradiction."""
    n,p,_,arcs,index=geom
    why={i:1<<i for i in elements(m)}
    while True:
        at={}
        for i,dep in why.items():
            for x,y in arcs[i].items():
                if x in at:return at[x][0]|dep
                at[x]=dep,y
        for x in range(n):
            z=x;cause=0
            for _ in range(p[x]-1):
                if z not in at:break
                dep,z=at[z];cause|=dep
            else:
                k=index.get((z,x))
                if k is None:return cause
                if k not in why:
                    why[k]=cause;break
        else:raise ValueError("no forward polygon contradiction")


class Builder:
    def __init__(self,opt,work):
        self.chart=opt;self.work=work;self.g=Geometry();self.g.precompute()
        self.geom=geometry();self.seq=[];self.fact={};self.zero={};self.stats=Counter()
        self.prefix=f"P05UpperChart{opt}"
    def theorem(self,m,val,term):
        if (m,val) in self.fact:return self.fact[m,val]
        name="n"+str(len(self.seq))
        self.seq.append(f"theorem {name} : count problem {m} = {val} :=\n  {term}\n")
        self.fact[m,val]=name
        return name
    def rewind(self,events,val,end):
        for m,i,x,route,z in reversed(events):
            w=f"⟨{x},{literal(route)},{z}⟩"
            end=self.theorem(m,val,f"(close_eq {m} {i} {w} (by decide +kernel) (by decide +kernel)).trans {end}")
        return end
    def explain(self,m):
        if m in self.zero:return self.zero[m]
        ev,t,why=close(m,self.geom)
        if why is None:raise ValueError(("unsupported core",list(elements(m))))
        if why[0]=="clash":
            _,i,j,x=why;term=f"clash_zero {t} {i} {j} {x} (by decide +kernel)"
        else:
            _,x,path,z=why;term=f"missing_zero {t} ⟨{x},{literal(path)},{z}⟩ (by decide +kernel) (by decide +kernel)"
        proof=self.rewind(ev,0,self.theorem(t,0,term))
        self.zero[m]=proof
        return proof
    def earlier(self,m):
        return next((k for k in self.zero if k&m==k),None)
    def exclusion(self,m,i):
        kid=m|1<<i
        earlier=self.earlier(kid)
        if earlier is not None:
            self.stats["reused"]+=1;return earlier,self.zero[earlier]
        # Prefer a concrete domain clash over a two-option closure, then a
        # trace exposing the relevant assumptions of the full failed branch.
        if self.g.root[1]>>i&1:
            core=1<<i
        else:
            strict=self.g.clash[i]&m
            pair=self.g.pairs[i]&m
            q=strict or pair
            if q:core=(1<<i)|(q&-q)
            else:core=support(kid,self.geom)
        earlier=self.earlier(core)
        if earlier is not None:core=earlier
        self.stats["explained"]+=1
        return core,self.explain(core)
    def weaken(self,core,proof,m):
        if core==m:return proof
        return f"(zero_weaken (seed := {m}) {proof} (by decide +kernel))"
    def choose(self,s):
        g=self.g
        unhit=[j for j,row in enumerate(g.row_masks) if not s[0]&row]
        unhit.sort(key=lambda j:((g.row_masks[j]&~s[1]).bit_count(),j))
        best=None;key=None
        for j in unhit:
            live=[]
            for i in g.rows[j]:
                if s[1]&g.bits[i]:continue
                t=g.add(s,i,g.pairs)
                if t is not None:live.append((i,t))
                if key and len(live)>key[0]:break
            score=(len(live),-sum(sum(bool(t[0]&rm) for rm in g.row_masks) for _,t in live))
            if key is None or score<key:
                key=score;best=(j,dict(live))
                if not live:break
        return best
    def sum_proof(self,m,row,proofs):
        tail=f"(show rowSum {m} [] = 0 from rfl)";total=0
        for i,(val,core,proof) in reversed(list(zip(self.g.rows[row],proofs))):
            if not val:proof=self.weaken(core,proof,m|1<<i)
            tail=f"(plus {m} {i} (a := {val}) (b := {total}) {proof}\n    {tail})";total+=val
        return self.theorem(m,total,f"row_eq {m} {row} {literal(self.g.rows[row])} {total} (by decide +kernel)\n    {tail}")
    def visit(self,s,seed):
        self.stats["visited"]+=1
        known=self.earlier(seed)
        if known is not None:return 0,known,self.zero[known]
        ev,m,failure=close(seed,self.geom)
        if failure or m!=s[0]:raise ValueError("independent closures disagree")
        known=self.earlier(m)
        if known is not None:
            n=self.theorem(m,0,self.weaken(known,self.zero[known],m))
            root=self.rewind(ev,0,n);self.zero[seed]=root
            return 0,seed,root
        chosen=self.choose(s)
        if chosen is None:
            n=self.theorem(m,1,f"terminal_one {m} (by decide +kernel) (by decide +kernel)")
            return 1,seed,self.rewind(ev,1,n)
        row,live=chosen
        proofs=[]
        for i in self.g.rows[row]:
            if i in live:proofs.append(self.visit(live[i],m|1<<i))
            else:
                core,proof=self.exclusion(m,i)
                proofs.append((0,core,proof))
        total=sum(v for v,_,_ in proofs)
        if total:
            node=self.sum_proof(m,row,proofs)
            return total,seed,self.rewind(ev,total,node)
        # Resolve all-zero children only on assumptions actually needed
        # by their proofs, and cache this smaller universal core.
        reduced=0
        for i,(_,core,_) in zip(self.g.rows[row],proofs):reduced |= core & ~(1<<i)
        if reduced & ~m:raise ValueError("bad row support")
        node=self.sum_proof(reduced,row,proofs);self.zero[reduced]=node
        if not reduced&~seed:return 0,reduced,node
        parent=self.theorem(m,0,self.weaken(reduced,node,m))
        cert=self.rewind(ev,0,parent);self.zero[seed]=cert
        return 0,seed,cert
    def generate(self):
        s=self.g.add(self.g.root,self.chart,self.g.pairs)
        if s is None:raise ValueError("initial option directly excluded")
        res,core,end=self.visit(s,1<<self.chart)
        if not res:end=self.weaken(core,end,1<<self.chart)
        self.work.mkdir(parents=True,exist_ok=True);mods=[]
        for k in range(0,len(self.seq),64):
            mod=self.prefix+f"B{k//64:03}"
            dep=mods[-1] if mods else "P05UpperReuse"
            body=[f"import {dep}",f"namespace Census.P05UpperRows.Chart{self.chart}",
                  "open TrivialMask TrivialChain.p0_5","set_option Elab.async false",
                  "set_option maxHeartbeats 0","set_option maxRecDepth 100000",
                  "set_option exponentiation.threshold 2048","",*self.seq[k:k+64]]
            body+=[f"end Census.P05UpperRows.Chart{self.chart}"]
            (self.work/(mod+".lean")).write_text("\n".join(body)+"\n");mods.append(mod)
        final=self.prefix
        (self.work/(final+".lean")).write_text(f"import {mods[-1]}\nnamespace Census.P05UpperRows.Chart{self.chart}\n"+
            f"theorem completions : Census.TrivialMask.count Census.p0_5 (2^{self.chart}) = {res} := {end}\n"+
            f"#print axioms completions\nend Census.P05UpperRows.Chart{self.chart}\n")
        print("initial option",self.chart,"count",res,"proof declarations",len(self.seq),
              "cached zero cores",len(self.zero),dict(self.stats),flush=True)
        return mods+[final]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("charts",type=int,nargs="*",default=[9,33])
    p.add_argument("--work",type=Path,default=HERE/".p05-upper/charts")
    local=HERE.parent/"lean-4.24.0-linux/bin/lean"
    p.add_argument("--lean",type=Path,default=local if local.exists() else Path(shutil.which("lean") or "lean"))
    p.add_argument("--dependency",action="append",type=Path,default=[])
    p.add_argument("--emit-only",action="store_true")
    a=p.parse_args();work=a.work.resolve()
    deps=[d.resolve() for d in a.dependency] or [HERE/d for d in [".p05-upper",".p05-upper/release",".one-release",
        ".trivial-search",".finite-positive",".checked"]]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work]+deps)))
    work.mkdir(parents=True,exist_ok=True)
    if not a.emit_only:
        if "version 4.24.0" not in subprocess.check_output([str(a.lean),"--version"],text=True):
            raise ValueError("use the pinned Lean 4.24.0")
        subprocess.run([str(a.lean),"-j1","-M760","-s49152","--root=.","-o",
                        str(work/"P05UpperReuse.olean"),"P05UpperReuse.lean"],cwd=HERE,env=env,check=True)
    for i in a.charts:
        modules=Builder(i,work).generate()
        if a.emit_only:continue
        for m in modules:
            out=work/(m+".olean")
            start=monotonic()
            subprocess.run([str(a.lean),"-j1","-M760","-s49152","--root=.","-o",str(out),m+".lean"],
                           env=env,cwd=work,check=True)
            print(m,round(monotonic()-start,1),"seconds",flush=True)


if __name__=="__main__":main()
