"""Rebuild the compressed original chart-3 terminal from its raw geometric
CNF, both earlier chart-2 proof DAGs, and candidate mask hints. Only the
terminal replay (Python or Lean) establishes the resulting bound."""
from pathlib import Path
import argparse,hashlib,subprocess,sys
from p05_chart2_zeros import HERE
from p05_chart3_packet import frontier
from three_cap_positive import table_data
def command(*args):
    subprocess.run([str(x) for x in args],cwd=HERE,check=True)
def main():
    a=argparse.ArgumentParser();a.add_argument('out',type=Path)
    a.add_argument('--work',type=Path,default=Path('/tmp/p05-c3-construct'))
    a.add_argument('--input',type=Path,default=HERE/'.trivial-search')
    a.add_argument('--bank-parent',type=Path,default=HERE/'.p05-chart2/candidates')
    a.add_argument('--solver',type=Path,default=HERE.parent/'lean-4.24.0-linux/bin/cadical')
    p=a.parse_args();w=p.work.resolve();w.mkdir(exist_ok=True,parents=True)
    masks=p.input/'p0_5.masks';left=p.bank_parent/'p05_chart2_left_short.gdg.xz';right=p.bank_parent/'p05_chart2_right_short.gdg.xz'
    def py(script,*args):command(sys.executable,'-B',script,*args)
    py('p05_c3_bank.py',w/'bank',left,right)
    command('g++','-O3','-std=c++17','p05_c3_cofactor.cpp','-o',w/'cofactor')
    positives=list(map(int,masks.read_bytes().splitlines()))
    seeds=[list(t) for t in frontier(table_data('p0_5')[-2]) if set(t).isdisjoint([113,182,322])]
    if len(seeds)!=121:raise ValueError('wrong original frontier')
    def write(k,xs):(w/k).write_text(''.join(' '.join(map(str,a))+'\n' for a in xs))
    empty=[];nonempty=[]
    for s in seeds:
        mask=sum(1<<i for i in s)
        value=sum(m&mask==mask for m in positives)
        (nonempty if value else empty).append(s)
    write('zero-goals',empty);write('positive-goals',nonempty)
    flags=['--bank',w/'bank','--folder',p.input,'--solver',p.solver]
    py('p05_c3_cofactor.py',w/'zero-goals',w/'cozero',*flags,'--exe',w/'cofactor')
    py('p05_c3_cofactor.py',w/'positive-goals',w/'copos',*flags,'--exe',w/'cofactor','--masks',masks)
    write('extra-goals',[[53,3],[51,3],[52,3],[96,49,3],[50,49,3],[51,49,3]])
    py('p05_c3_cadical.py',w/'extra-goals',w/'extra',*flags,'--masks',masks)
    singles={int(row[2]) for line in (w/'bank').read_text().splitlines() if len(row:=line.split())==3}
    write('single-goals',[[k] for k in (48,94,113,182,322) if k not in singles])
    py('p05_c3_cadical.py',w/'single-goals',w/'singles',*flags)
    py('p05_c3_join.py',p.out,'--work',w,'--folder',p.input,'--order','p05_c3_order.txt')
    py('p05_c3_replay_word.py',p.out,left,right,'--recheck-bank-dags')
    print('rebuilt SHA-256',hashlib.sha256(p.out.read_bytes()).hexdigest())
if __name__=='__main__':main()
