"""Check original-table chart transports and transport counts on singleton branches."""
import argparse
import subprocess
from collections import deque
from pathlib import Path
from endpoint_transport import Geometry, CAPSETS, Problem, subgroups, packed, inverse
from p25_original_check import compile_one

BASE=Path(__file__).resolve().parent

def permutations(link, subgroup, generators):
    geo=Geometry(CAPSETS[link])
    p=Problem(geo,subgroups(geo.group)[subgroup])
    lookup={side:j for j,side in enumerate(p.options)}
    for k in generators:
        g=geo.group[k]
        states=[p.orbit[geo.action[g][x]] for x in p.reps]
        charts=[lookup[tuple(sorted((states[x],states[y]) for x,y in side))] for side in p.options]
        yield k,states,charts

def pack_indices(xs, width):
    if any(not 0<=v<(1<<width) for v in xs):
        raise ValueError("chart index outside transport field")
    return hex(sum(v << (width*i) for i,v in enumerate(xs)))

def emit(out, table="p0_5"):
    if table=="p1_4":
        return "P14RootBranches",[]
    settings={"p0_5":(0,5,[1,2],528,10),"p2_5":(2,5,[2],366,9)}
    link,subgroup,generators,expected,width=settings[table]
    prefix="P05Relabel" if link==0 else "P25Relabel"
    package="Census."+prefix
    targets=[]; roots=[]; perms={}
    def put(name,imps,lines):
        f=out/(name+".lean")
        src="\n".join([*("import "+m for m in imps),"",
            "namespace "+package,"open EndpointTransport",
            "set_option maxRecDepth 100000","set_option maxHeartbeats 0","set_option Elab.async false",
            *lines,"end "+package,""])
        f.write_text(src);targets.append(name)
        return name
    for k,states,charts in permutations(link,subgroup,generators):
        perms[k]=charts
        c=f"c{k}";g=f"{prefix}G{k}";n=len(charts); assert n==expected and len(states)==336
        data=put(g+"Data",["EndpointTransportWide","Tables"],[
            f"def {c} : Code := ⟨{hex(packed(states))},{hex(packed(inverse(states)))},{pack_indices(charts,width)},{pack_indices(inverse(charts),width)}⟩",
            f"theorem points{k} : pointsOK {table} {table} {c}=true := by decide +kernel",
            f"theorem inverse{k} : pointsOK {table} {table} {c}.swap=true := by decide +kernel"])
        spans=[];deps=[]
        for s in range(0,n,16):
            length=min(n-s,16);th=f"charts{k}_{s}_{length}"
            deps.append(put(g+f"B{s:03}",[data],[f"theorem {th} : chartRangeAt {width} {table} {table} {c} {s} {length}=true := by decide +kernel"]))
            spans.append((s,length,th))
        lines=[]
        while len(spans)>1:
            nxt=[]
            for ix in range(0,len(spans),2):
                s,n1,l=spans[ix]
                if ix+1==len(spans):nxt.append((s,n1,l));continue
                t,n2,r=spans[ix+1];assert s+n1==t
                th=f"joined{k}_{s}_{n1+n2}"
                lines.append(f"private theorem {th} := range_join_at {width} {table} {table} {c} {s} {n1} {n2} {l} {r}")
                nxt.append((s,n1+n2,th))
            spans=nxt
        # The explicit type keeps the source compatible with Lean 4.24 theorem syntax.
        lines=[x.replace("private theorem ","private def ") for x in lines]
        lines += [f"theorem compatible{k} : WideCompatible {table} {table} {c} {width} := compatible_at {width} _ _ _ points{k} inverse{k} {spans[0][2]}",
                  f"#print axioms compatible{k}"]
        roots.append(put(g,deps,lines))
    if link==2:
        lines=["open TrivialMask"]
        for i,j in [(260,263),(261,262),(262,261),(263,260)]:
            lines.extend([f"private theorem le{i} : count p2_5 (2^{i}) ≤ count p2_5 (2^{j}) := by",
                f"  have b := compatible2.count_le TrivialChain.p2_5.cleanOptions TrivialChain.p2_5.cleanOptions good_p2_5 good_p2_5 {i} (by decide)",
                f"  have e : c2.optionAt 9 {i}={j} := by decide +kernel","  rwa [e] at b"])
        for i,j in [(263,260),(262,261)]:
            lines.extend([f"theorem orbit_{i}_{j} : count p2_5 (2^{i})=count p2_5 (2^{j}) := Nat.le_antisymm le{i} le{j}",f"#print axioms orbit_{i}_{j}"])
        return put(prefix+"Counts",[*roots,"trivial_search_p2_5","TrivialMaskTables","EndpointTransportCount"],lines),targets
    def orbit(start):
        reached={start:[]};q=deque([start])
        while q:
            x=q.popleft()
            for k,o in perms.items():
                y=o[x]
                if y not in reached:
                    reached[y]=reached[x]+[(x,k,y)];q.append(y)
        return reached
    comp=["P05UpperChart9","P05UpperChart33","trivial_search_p0_5","TrivialMaskTables","EndpointTransportCount",*roots]
    edges=set(); deriv=[]
    def chain(xs):
        r="Nat.le_refl _"
        for u,k,v in reversed(xs):
            r=f"Nat.le_trans h{u}_{k}_{v} ({r})"
        return r
    for seed in (9,33,2,3):
        group=orbit(seed)
        for x,path in sorted(group.items()):
            if x==seed:continue
            back=orbit(x)[seed]
            edges.update(path);edges.update(back)
            name=f"orbit_{seed}_{x}"
            deriv.extend([f"theorem {name} : count p0_5 (2^{x})=count p0_5 (2^{seed}) :=",
                          f"  Nat.le_antisymm ({chain(back)}) ({chain(path)})"])
            if seed in (9,33):
                deriv.extend([f"theorem completions_{x} : count p0_5 (2^{x})={0 if seed==9 else 2} :=",
                              f"  {name}.trans Census.P05UpperRows.Chart{seed}.completions"])
    lines=[]
    for u,k,v in sorted(edges):
        lines.extend([f"private theorem h{u}_{k}_{v} : count p0_5 (2^{u}) ≤ count p0_5 (2^{v}) := by",
            f"  have bound := compatible{k}.count_le TrivialChain.p0_5.cleanOptions TrivialChain.p0_5.cleanOptions good_p0_5 good_p0_5 {u} (by decide)",
            f"  have image : c{k}.optionAt 10 {u}={v} := by decide +kernel",
            "  rwa [image] at bound"])
    return put("P05RelabelCounts",comp,["open TrivialMask",*lines]+deriv+["#print axioms completions_256","#print axioms completions_240"]),targets

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--table",choices=["p0_5","p1_4","p2_5"],default="p0_5")
    ap.add_argument("out",type=Path);ap.add_argument("--build",action="store_true")
    ap.add_argument("--lean",type=Path,default=BASE.parent/"lean-4.24.0-linux/bin/lean")
    ap.add_argument("--deps",type=Path,action="append",default=[])
    args=ap.parse_args(); out=args.out.resolve();out.mkdir(exist_ok=True,parents=True)
    top,targets=emit(out,args.table)
    if args.build:
        dirs=[out,*(d.resolve() for d in args.deps),*BASE.glob(".lake/packages/*/.lake/build/lib/lean")]
        if "version 4.24.0," not in subprocess.check_output([str(args.lean),"--version"],text=True):
            ap.error("the pinned Lean 4.24.0 toolchain is required")
        transport=[] if args.table=="p1_4" else ["EndpointTransportWide","EndpointTransportCount"]
        for m in transport:
            compile_one(out,m,args.lean.resolve(),dirs,True,BASE/(m+".lean"))
        for m in targets:
            compile_one(out,m,args.lean.resolve(),dirs,True)
        roots={"p0_5":["P05RootBySymmetry","P05RootBranches"],
               "p1_4":["P14RootBranches"],"p2_5":["P25RootBranches"]}
        for m in ["trivial_search_branch_lower","OriginalBranchCounts",*roots[args.table]]:
            compile_one(out,m,args.lean.resolve(),dirs,True,BASE/(m+".lean"))
