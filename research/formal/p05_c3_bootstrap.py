"""Compile the small semantic adapters for the direct one-cap certificates.
All four imported geometric/census dependencies may be supplied with repeated
--dependency. Existing chart-2 proof roots and FiberComplement are required."""
import argparse,os,subprocess
from pathlib import Path
from p05_chart2_zeros import HERE,lean_env

def run(out,deps):
    out.mkdir(parents=True,exist_ok=True)
    env=lean_env();libs=[out,*deps,*[HERE/k for k in ('.p05-chart2/full-left','.p05-chart2/full-right','.p05-chart2/release','.p14-fiber-complement','.direct-upper-leaves')]]
    env['LEAN_PATH']=os.pathsep.join(str(x.resolve()) for x in libs)+os.pathsep+env['LEAN_PATH']
    for name in ('P05C3Rup','P05C3Input','P05C3Covered','P05C3Words'):
        subprocess.run([str(HERE.parent/'lean-4.24.0-linux/bin/lean'),'-j1','-M620','-s49152','--root=.','-o',out/(name+'.olean'),name+'.lean'],cwd=HERE,env=env,check=True)
def main():
    a=argparse.ArgumentParser();a.add_argument('--out',type=Path,default=HERE/'.p05-c3-rup')
    a.add_argument('--dependency',type=Path,action='append',default=[]);p=a.parse_args();run(p.out.resolve(),p.dependency)
if __name__=='__main__':main()
