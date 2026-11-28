"""Bind the local fan certificate to its explicit scaled integer coordinates."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess

from local_fan_trace import Search

HERE = Path(__file__).resolve().parent
SCALE = 11475


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work",type=Path,required=True)
    ap.add_argument("--lean",default="lean")
    ap.add_argument("--emit-only",action="store_true")
    args = ap.parse_args()
    out = args.work.resolve()
    s = Search()
    s.finish()
    fs = list(s.faces)
    raw = sorted({v for vs,_,_ in fs for v in vs})
    def xyz(v):
        assert SCALE%v[3]==0
        return tuple(x*(SCALE//v[3]) for x in v[:3])
    def sig(p):
        x,y,z = xyz(p)
        return (x+100000*y+10000000000*z)**3
    checksums = [sum(sig(v) for v in vs) for vs,_,_ in fs]
    assert len(checksums)==len(set(checksums))
    buckets = [[] for _ in range(257)]
    for i,c in enumerate(checksums):
        buckets[c%257].append((c,i))
    data = []
    def write(n,imps,body):
        file = out/(n+".lean")
        file.write_text("".join("import "+d+"\n" for d in imps)+"\nnamespace Census.LocalFanTrace.Packet\nopen Metric\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"+body+"\nend Census.LocalFanTrace.Packet\n")
        data.append((n,imps))
    def table(z,typ,rows):
        chunks = []
        for a in range(0,len(rows),32):
            num=a//32
            chunks.append(f"{z}{num:02}")
            yield f"def {chunks[-1]} : Array ({typ}) := #[{','.join(rows[a:a+32])}]\n"
        yield f"def {z}At (i : Nat) : {typ} := (#[{','.join(chunks)}].getD (i/32) #[]).getD (i%32) default\n"
    zrows = ["("+",".join(map(str,xyz(p)))+")" for p in raw]
    brows = ["["+",".join(f"({c},{i})" for c,i in b)+"]" for b in buckets]
    source = "".join(table("P","Z",zrows))+"".join(table("B","List (Int × Nat)",brows))
    source += "def lookupFace (c : Int) : Nat := ((BAt (c%257).toNat).find? (fun q => q.1==c)).map Prod.snd |>.getD 0\n"
    write("LocalFanMetricData",["LocalFanStatic","LocalFanOriginalData"],source)
    def verify(name, n, formula):
        # Four group declarations keep each kernel reduction bounded.
        thms=[]
        for lo in range(0,n,48):
            count=min(48,n-lo)
            t=name+str(lo)
            thms.append(f"theorem {t} (i : Fin {count}) : {formula.replace('INDEX',f'({lo}+i.val)')} := by\n  have ok : ∀ j : Fin {count}, {formula.replace('INDEX',f'({lo}+j.val)')} := by decide +kernel\n  exact ok i\n")
        body="\n".join(thms)+f"\ntheorem {name} (i : Nat) (hi : i<{n}) : {formula.replace('INDEX','i')} := by\n"
        for lo in range(0,n,48):
            count=min(48,n-lo)
            body+= f"  {'by_cases h : i<'+str(lo+count) if lo+count<n else 'have h : i<'+str(n)+' := hi'}\n"
            indent="  · " if lo+count<n else "  "
            body+=indent+f"let k : Fin {count} := ⟨i-{lo}, by omega⟩\n"
            extra="    " if lo+count<n else "  "
            body+=extra+f"have eq : {lo}+k.val=i := by dsimp [k]; omega\n"+extra+f"exact eq ▸ {name}{lo} k\n"
        return body+f"#print axioms {name}\n"
    write("LocalFanMetricFaces",["LocalFanMetricData"],verify("faces_ok",len(fs),"checkFace PAt lookupFace packet INDEX=true"))
    write("LocalFanMetricWalls",["LocalFanMetricData"],verify("walls_ok",len(s.rows),"checkWall PAt packet "+str(len(fs))+" INDEX=true"))
    roots=[xyz(p) for p in fs[0][0]]
    assert roots==[(SCALE,2*SCALE,2*SCALE),(2*SCALE,SCALE,2*SCALE),(2*SCALE,2*SCALE,SCALE)]
    extra = """theorem anchor : (PAt (packet.face 0).a,PAt (packet.face 0).b,PAt (packet.face 0).c)=
      ((Metric.scale,2*Metric.scale,2*Metric.scale),(2*Metric.scale,Metric.scale,2*Metric.scale),(2*Metric.scale,2*Metric.scale,Metric.scale)) := by decide +kernel
"""
    write("LocalFanMetricTargets",["LocalFanMetricData"],extra+verify("targets_size",35,
          "((List.range "+str(len(fs))+").filter (packet.target INDEX).testBit).length=56"))
    digest = hashlib.sha256()
    for n,_ in data:
        digest.update(hashlib.sha256((out/(n+".lean")).read_bytes()).digest())
    print("metric sources",digest.hexdigest(),flush=True)
    if args.emit_only: return
    lean = shutil.which(args.lean)
    if lean is None or "version 4.24.0," not in subprocess.check_output([lean,"--version"],text=True):
        raise RuntimeError("requires Lean 4.24.0")
    lean=str(Path(lean).resolve())
    f=HERE/"formal"
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,*sorted(f.glob(".lake/packages/*/.lake/build/lib/lean"))])))
    (out/"LocalFanStatic.lean").write_text((f/"LocalFanStatic.lean").read_text())
    for n in ["LocalFanStatic",*(m for m,_ in data)]:
        print("Checking",n,flush=True)
        res=subprocess.run([lean,"-j1","-s49152","-M1300","--root=.","-o",n+".olean",n+".lean"],cwd=out,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(res.stdout,end="",flush=True)
        if res.returncode or any(x in res.stdout for x in ["sorryAx","declaration uses 'sorry'","Lean.ofReduceBool","Lean.trustCompiler"]):
            raise RuntimeError(n)

if __name__=="__main__":
    main()
