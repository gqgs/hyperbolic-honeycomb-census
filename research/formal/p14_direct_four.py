"""Check p1_4 chart (3,409) by reusing globally certified implications from the (2,409) and (1,409) proofs."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

from archive_positive import compile_modules,write
from p14_direct_anchor import proof
from p14_direct_subtrees import generate,scan,visit,pages,PRE
from p25_original_check import joined


HERE=Path(__file__).resolve().parent
BASE="P14Direct3x409Src49152"
NEW="P14DirectFour"
NS="Census.P14DirectFour"
ROOTS=["Census.DirectTreeReuse.rules","Census.P14DirectLegacyFacts.valid",
       NS+".upper","Census.P14DirectFourModels.exact_four","Census.P14DirectFourModels.four_masks",
       "Census.P14DirectFourModels.partner_four","Census.P14DirectFourModels.full_after_four",
       "Census.P14DirectFourModels.upper_of_nine"]


def build_data(out,packet):
    data,rows,tree=scan()
    def branch(path):
        n=visit(tree,path)
        return proof(data[n[0]:n[1]],sum(1<<i for i in path))
    doc=branch([3,409])
    old={}
    for path,start,expected in [([2,409],0,10127),([1,409],10127,10292)]:
        facts=branch(path)["facts"]
        if len(facts)!=expected:raise ValueError("unexpected previous dictionary size")
        for k,(need,add,_) in enumerate(facts):
            old.setdefault((need,add),start+k)
    refs=[old.get((need,add),20419) for need,add,_ in doc["facts"]]
    print("exact earlier rule citations",sum(i<10127 for i in refs),sum(10127<=i<20419 for i in refs),flush=True)
    baseline=generate(out,[3,409],doc,rows,4,16,packet,49152)
    # The row tapes and original geometry fallback retain their existing
    # public formats. Replace just the unconditional rule checks and their join.
    modules=[m for m in baseline if m not in (BASE,BASE+"Joined") and BASE+"rulesAtChecks" not in m]
    def add(suffix,imports,lines):
        mod=NEW+suffix
        write(out/(mod+".lean"),"\n".join([*("import "+n for n in imports),"namespace "+NS,
               "open "+BASE+" DirectGeometry DirectTreeUpper TrivialMask TrivialChain.p1_4 BitRup BitRup.Lanes",
               *PRE,*lines,"end "+NS,""]))
        modules.append(mod);return mod
    lines=[]
    pages(lines,"prior",refs)
    lines+=["def reuse (j : Nat) := DirectTreeReuse.test P14DirectLegacyFacts.bank 20419 prior db rulesAt j"]
    check=add("Data",["P14DirectLegacyFacts",BASE+"Facts"],lines)
    spans=[];checks=[]
    nf=len(refs);nn=len(doc["nodes"])
    spans=[(j,min(8,nf-j),"check"+str(j)) for j in range(0,nf,8)]
    for k in range(0,len(spans),16):
        checks.append(add("Rule"+str(k),[check],[
            f"theorem {name} : segment reuse {j} {n} = true := by decide +kernel" for j,n,name in spans[k:k+16]]))
    ls,root=joined("reuse",spans,"R")
    ls += [f"theorem allRules : segment reuse 0 {nf} = true := {root}"]
    nodes=[(j,1,"nodeAtB"+str(j)) for j in range(nn)]
    ns,nroot=joined("nodeAt",nodes,"N")
    node_modules=[m for m in modules if m.startswith(BASE+"nodeAtChecks")]
    top=add("Joined",[*checks,*node_modules],ls+ns+[f"theorem allNodes : segment nodeAt 0 {nn} = true := {nroot}"])
    seed=(1<<3)|(1<<409)
    required=doc["nodes"][-1][0]
    body=[f"theorem validRule : ∀ j < {nf}, Valid p1_4 (db j) := DirectTreeReuse.rules P14DirectLegacyFacts.valid",
          "  (DirectTreeReuse.fallback cleanOptions indexed P14UpperChunks.original_valid_49152)",
          f"  (fun j h => segment_at reuse {nf} j allRules h)",
          f"theorem upper : count p1_4 {seed} ≤ 4 := by",
          f"  have certified (j : Nat) (lo : 0<j) (hi : j≤{nn}) : DirectTreeUpper.ok p1_4 d j=true := by",
          f"    have got := segment_at nodeAt {nn} (j-1) allNodes (by omega)",
          "    simpa only [nodeAt,Nat.sub_add_cancel lo] using got",
          f"  have h := @DirectTreeUpper.bound p1_4 d good_p1_4 rowEq validRule {nn} certified {nn} (by decide) (by decide)",
          f"  rw [show (d.node {nn}).m={required} from by decide +kernel,show (d.node {nn}).total=4 from by decide +kernel] at h"]
    if seed!=required:
        tape="["+",".join(map(str,doc["root"]))+"]"
        body.append(f"  rw [execute_eq validRule {seed} {tape} (show execute db {nf} {seed} {tape} = some {required} from by decide +kernel) (by decide +kernel)]")
    body+=["  exact h","#print axioms upper"]
    add("",[top],body)
    return modules


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work",type=Path,required=True)
    p.add_argument("--original-packet",type=Path,required=True)
    p.add_argument("--dependency",type=Path,action="append",required=True)
    p.add_argument("--resume",action="store_true")
    p.add_argument("--upper-only",action="store_true")
    a=p.parse_args()
    out=a.work.resolve();out.mkdir(exist_ok=True,parents=True)
    packet=a.original_packet.resolve();deps=[d.resolve() for d in a.dependency]
    modules=build_data(out,packet)
    core=["BitRupLanes","DirectGeometryRules","DirectGeometryCount","DirectTreeUpper",
          "DirectTreeSource","DirectTreeReuse","P14DirectLegacyFacts"]
    compile_modules(out,HERE,core+modules,deps,970000,a.resume)
    if a.upper_only:return
    compile_modules(out,HERE,["P14DirectFourModels"],deps,970000,a.resume)
    audit=out/"P14DirectFourTrust.lean"
    write(audit,"\n".join(["import P14DirectFourModels",*("#print axioms "+n for n in ROOTS),""]))
    code=("from pathlib import Path as P;import sys;from archive_positive import compile_modules;"
          "compile_modules(P(sys.argv[1]),P.cwd(),['P14DirectFourTrust'],[P(d) for d in sys.argv[2:]],970000,False)")
    proc=subprocess.run([sys.executable,"-B","-c",code,str(out),*map(str,deps)],cwd=HERE,check=True,text=True,
                        stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(proc.stdout,end="")
    for name in ROOTS:
        m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",proc.stdout)
        if not m or {x.strip() for x in m[1].split(",") if x.strip()}-{"propext","Classical.choice","Quot.sound"}:
            raise ValueError("unexpected trust for "+name)
    files={f"generated/{m}.lean":out/(m+".lean") for m in modules}
    files["generated/"+audit.name]=audit
    files["upstream/p1_4.inputs.xz"]=packet/"p1_4.inputs.xz"
    depsrc=[*(n+".lean" for n in core),"P14DirectFourModels.lean","P14DirectTwo409.lean",
            "p14_direct_four.py","p14_direct_subtrees.py","p14_direct_anchor.py","p25_original_check.py","p25_original.py",
            "archive_positive.py","direct_upper_p1_4.bin.xz","trivial_search_upper.sha256","lean-toolchain"]
    files.update({"formal/"+n:HERE/n for n in depsrc})
    rows=[]
    for n,f in sorted(files.items()):
        raw=f.read_bytes()
        if n.endswith(".lean"):
            stripped=re.sub(rb"/-.*?-/|--[^\n]*",b" ",raw,flags=re.S)
            if re.search(rb"\b(?:sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|trustCompiler)\b",stripped):
                raise ValueError("unsupported proof instruction in "+n)
        rows.append(sha256(raw).hexdigest()+"  "+n+"\n")
    manifest="".join(rows).encode()
    (out/"p14-four-sources.sha256").write_bytes(manifest)
    print(len(rows),"inputs/sources; SHA-256",sha256(manifest).hexdigest(),flush=True)


if __name__=="__main__":main()
