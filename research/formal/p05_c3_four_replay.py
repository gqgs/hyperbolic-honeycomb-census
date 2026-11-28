"""Fresh private replay of one exact positive chart-3 frontier fiber.
Requires the existing chart-2 proof roots, original geometry, positive bank,
and FiberComplement. The certificate packet is self-contained."""
import argparse,os,subprocess
from pathlib import Path
from p05_c3_words import emit,build
from p05_chart2_zeros import HERE,lean_env
import json,lzma
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,default=HERE/'.p05-four-fresh')
    p.add_argument('--dependency',type=Path,action='append',default=[])
    a=p.parse_args();out=a.output.resolve();out.mkdir(exist_ok=True,parents=True)
    deps=[out,*a.dependency,*[HERE/s for s in ('.p05-chart2/full-left','.p05-chart2/full-right','.p05-chart2/release','.p14-fiber-complement','.direct-upper-leaves','.trivial-positive/p0','.trivial-positive','.branch-intersections/olean','.p05-chart3')]]
    env=lean_env();env['LEAN_PATH']=os.pathsep.join(str(d.resolve()) for d in deps)+os.pathsep+env['LEAN_PATH']
    def check(m):
        subprocess.run([str(HERE.parent/'lean-4.24.0-linux/bin/lean'),'-j1','-M600','-s49152','--root=.','-o',str(out/(m+'.olean')),m+'.lean'],cwd=HERE,env=env,check=True)
    for m in ['P05C3Rup','P05C3Input','P05C3Covered','P05C3Words']:check(m)
    f=HERE/'p05_c3_four.json.xz'
    with lzma.open(f,'rt') as inp:packet=json.load(inp)
    if len(packet['goals'])!=1 or packet['goals'][0][1]!=[245,97,49,3]:raise ValueError('wrong original fiber')
    build(out,emit(out,'P05C3Four',packet),deps=deps)
    check('P05C3FourExact')
if __name__=='__main__':main()
