"""Factor the canonical RUP code into data-only modules without changing a digit.

Every copied local code is related to its signed-bank source by Lean definitional
equality; every routing block is transported by already proved function equalities.
"""
import argparse
from pathlib import Path
import re


def emit(source,out,stop=785,batch=16):
    out.mkdir(parents=True,exist_ok=True)
    ns="Census.TrivialForest.RawSlim"
    canonical="Census.P25SharedRup"
    data_modules=[]
    proof_modules=[]
    data_decls=[]
    eq_decls=[]
    for page in range(stop+1):
        name=f"P{page:04}"
        raw=(source/f"P25Shared{name}Data.lean").read_text().splitlines()
        local=[s for s in raw if s.startswith(("private def localCodePages ","def localCode ",
                                                 "def block","def code "))]
        if len(local)<4:
            raise ValueError("unrecognized canonical absolute-ID page")
        data_decls.extend([f"namespace {ns}.{name}",*local,f"end {ns}.{name}",""])
        for line in local:
            m=re.match(r"def block(\d+) ",line)
            if not m:continue
            k=int(m[1])
            label=f"e{page}_{k}"
            head=f"theorem {label} (j : Nat) : {ns}.{name}.block{k} j = {canonical}.{name}.block{k} j :="
            if k==0:
                proof=" rfl"
            else:
                lpage=page-(1<<(k-1))
                proof=f" by simp only [{ns}.{name}.block{k},{canonical}.{name}.block{k},e{lpage}_{k-1},e{page}_{k-1}]"
            eq_decls.append(head+proof)
        if page==stop:
            matches=re.findall(r"(?:(P\d+)\.)?block(\d+) j",local[-1])
            rewrites=[f"e{int(p[1:]) if p else page}_{int(k)}" for p,k in matches]
            eq_decls.append(f"theorem code_eq (j : Nat) : {ns}.{name}.code j = {canonical}.{name}.code j := by "+
                            f"simp only [{ns}.{name}.code,{canonical}.{name}.code,"+",".join(rewrites)+"]")
            eq_decls.append("#print axioms code_eq")
        if (page+1)%batch==0 or page==stop:
            data=f"P25ForestSlim{name}Data"
            proof=f"P25ForestSlim{name}Eq"
            prior=[] if not data_modules else ["import "+data_modules[-1]]
            (out/(data+".lean")).write_text("\n".join(prior+["set_option maxRecDepth 100000",*data_decls,""]))
            imports=[f"import {data}",f"import P25Shared{name}Data"]
            if proof_modules:imports.append("import "+proof_modules[-1])
            (out/(proof+".lean")).write_text("\n".join([*imports,f"namespace {ns}.Eq",
                "set_option maxRecDepth 100000","set_option maxHeartbeats 0","set_option Elab.async false",
                *eq_decls,f"end {ns}.Eq",""]))
            data_modules.append(data);proof_modules.append(proof)
            data_decls.clear();eq_decls.clear()
    (out/"P25ForestSlim.data").write_text("\n".join(data_modules)+"\n")
    (out/"P25ForestSlim.proofs").write_text("\n".join(proof_modules)+"\n")
    print(f"{stop+1} canonical pages, {len(data_modules)} compact data modules and {len(proof_modules)} equality modules")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--stop",type=int,default=785)
    a=p.parse_args()
    emit(a.source,a.output,a.stop)
