"""Replay the standalone original chart-3 pilot on the pinned Lean 4.24.0.
The existing chart-2 left/right DAG and original p0 geometry are prerequisites.
No SAT solver, candidate file, or accepted-mask archive is read."""
import argparse
import os
from pathlib import Path
import subprocess
from p05_chart2_zeros import HERE,lean_env

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,default=HERE/'.p05-c3-rup/pilot-clean')
    p.add_argument('--dependency',type=Path,action='append',default=[])
    p.add_argument('--lean',type=Path,default=HERE.parent/'lean-4.24.0-linux/bin/lean')
    a=p.parse_args();out=a.output.resolve();out.mkdir(parents=True,exist_ok=True)
    if 'version 4.24.0,' not in subprocess.check_output([a.lean,'--version'],text=True):p.error('expected Lean 4.24.0')
    env=lean_env()
    deps=[out,*a.dependency,HERE/'.p05-chart2/full-left',HERE/'.p05-chart2/full-right',HERE/'.p05-chart2/release']
    env['LEAN_PATH']=os.pathsep.join(str(d.resolve()) for d in deps)+os.pathsep+env['LEAN_PATH']
    for m in ['P05C3Rup','P05C3Input','P05C3Pilot']:
        subprocess.run([a.lean,'-j1','-M620','-s49152','--root=.','-o',out/(m+'.olean'),m+'.lean'],cwd=HERE,env=env,check=True)
if __name__=='__main__':main()
