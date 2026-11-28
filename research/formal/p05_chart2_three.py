"""Extract independently replayed exact bounds for three simple row-15 choices
from the two complete geometric proof packets. No alternate selector list is used.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from p05_chart2_pack import read,write,replay
from p05_chart2_minimize import deps,reindex,minimize

HERE=Path(__file__).resolve().parent
CASES=[("left",[2,50,351,352,389],"left352"),("right",[2,51,351,352,389],"right352"),
       ("left",[2,50,351,358,389],"left358")]

def slice_root(keys,rules,seed):
    j=keys.index((seed,0));keep={j}
    for k in range(j,-1,-1):
        if k in keep:keep.update(deps(rules[k]))
    order=sorted(keep);idx={k:v for v,k in enumerate(order)}
    return [keys[k] for k in order],[reindex(rules[k],idx.__getitem__) for k in order]

def build(out,packets=HERE):
    out.mkdir(exist_ok=True,parents=True)
    bank={n:read(packets/("p05_chart2_"+n+".gdg.xz")) for n in ("left","right")}
    keys=[];rules=[];known={};goals={}
    for side,options,name in CASES:
        seed=sum(1<<x for x in options)
        k,r=slice_root(*bank[side],seed)
        if replay(k,r)!=(seed,0):raise ValueError("wrong starting goal")
        k,r=minimize(k,r)
        if replay(k,r)!=(seed,0):raise ValueError("incorrect minimized root")
        ids=[]
        for key,rule in zip(k,r,strict=True):
            if key not in known:
                known[key]=len(keys);keys.append(key);rules.append(reindex(rule,ids.__getitem__))
            ids.append(known[key])
        goals[name]=ids[-1]
    file=out/"p05_chart2_three.gdg.xz"
    write(file,keys,rules)
    check,rr=read(file);replay(check,rr)
    for (_,options,name) in CASES:
        if check[goals[name]]!=(sum(1<<x for x in options),0):raise ValueError("goal lost")
    idx=out/"goals.json";idx.write_text(json.dumps(goals,sort_keys=True)+"\n")
    print("keys",len(keys),"goals",goals,"sha256",sha256(file.read_bytes()).hexdigest(),"bytes",file.stat().st_size)
    return file,idx

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("output",type=Path)
    ap.add_argument("--packets",type=Path,default=HERE,help="directory containing both regenerated full DAG packets")
    a=ap.parse_args();build(a.output,a.packets)
