"""Produce the compact four-crossing certificate from shared option supports.

All transition reads use intersections of the original option mask with a
per-table support mask. An independent assembled endpoint checks each such
read. Optional output is deterministic XZ-compressed JSON; positive paths
use the original rank names 1, 2, 3 and the implicit crossing has rank 0.
"""
import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path
import numpy as np
from archive_colors import archive_cases, lane
from archive_anchor_refinement import PROBES, local_tables, paths
from three_cap_positive import table_data


def pack11(values):
    result=0
    for k,v in enumerate(values):
        if not 0<=v<2048:
            raise ValueError("transition code requires eleven bits")
        result+=int(v)<<(11*k)
    return hex(result)


def case_packet(name,tables,local):
    ref=max(tables,key=lambda t:t[1])[0]
    lab,step=local[ref]
    tag=int(lab.min())
    here=int(np.flatnonzero(lab==tag)[0])
    frames=paths(step,here)
    probes=[frames[x] for x in PROBES[name]]
    back={}
    for z in set(lab.tolist()):
        source=int(np.flatnonzero(lab==z)[0])
        back[z]=min((w for q,w in paths(step,source).items() if lab[q]==tag),
                    key=lambda w:(len(w),w))
    wire=lambda w:[int(r)+1 for r in w]
    result={"anchorType":tag,"probes":list(map(wire,probes)),
            "returnWords":{str(z):wire(w) for z,w in sorted(back.items())},"tables":{}}
    seen=set()
    count=0
    fields=0
    dictionaries=0
    words=[]
    for table,n,_,_,records in tables:
        lab,step=local[table]
        roots=np.flatnonzero(lab==tag).tolist()
        def walk(x,w):
            for r in w:
                x=int(step[r,x])
            return x
        sites=[[walk(x,w) for w in probes] for x in roots]
        post=[8*int(lab[q])+roots.index(walk(q,back[int(lab[q])])) for q in range(n)]
        opts=table_data(table)[-1]
        by_site={}
        for x in sorted({s for row in sites for s in row}):
            vals={}
            for i,(domain,word) in enumerate(opts):
                if domain>>x&1:
                    dest=post[lane(word,x)]
                    vals[dest]=vals.get(dest,0)|(1<<i)
            by_site[x]=vals
            dictionaries+=len(vals)
        data=[]
        for m,e in records:
            h=[]
            succ=[]
            encoded=[]
            for row in sites:
                h0=0
                neighbors=[]
                for x in row:
                    vals=[v for v,s in by_site[x].items() if s&m]
                    if len(vals)!=1 or vals[0]!=post[lane(e,x)]:
                        raise ValueError("option support did not determine the actual transition")
                    v=vals[0]
                    encoded.append(v)
                    h0=(65599*h0+v//8)%(1<<64)
                    neighbors.append(v%8)
                h.append(h0)
                succ.append(neighbors)
            for B in (1000003,16777619,1099511628211):
                new=[]
                for i,ns in enumerate(succ):
                    v=h[i]
                    for j in ns:
                        v=(v*B+h[j])%(1<<64)
                    new.append(v)
                h=new
            key=min(h)
            if key in seen:
                raise ValueError("equal fourth-stage minima within one link")
            seen.add(key)
            words.append(key.to_bytes(8,"little"))
            data.append([pack11(encoded),hex(key)])
            fields+=len(encoded)
        result["tables"][table]={"types":lab.tolist(),"roots":roots,"probeSites":sites,"post":post,
            "supports":{str(x):[[v,hex(bits)] for v,bits in sorted(vals.items())]
                        for x,vals in by_site.items()},"records":data}
        count+=len(records)
    return result,b"".join(words),(count,fields,dictionaries)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,help="optional output path ending in .json.xz")
    a=parser.parse_args()
    tables=list(archive_cases())
    local=local_tables(tables)
    groups={}
    for t in tables:
        groups.setdefault(t[0].split("_")[0],[]).append(t)
    cases={}
    digests=[]
    present=set()
    for name,group in groups.items():
        tags=set(local[group[0][0]][0].tolist())
        if tags&present:
            raise ValueError("link-local types overlap")
        present.update(tags)
        cases[name],data,stats=case_packet(name,group,local)
        print(name,"records / checked transition fields / support masks",*stats,flush=True)
        digests.append(data)
    print("fourth minima little-endian u64 SHA-256",sha256(b"".join(digests)).hexdigest())
    text=json.dumps({"schema":1,"cases":cases},sort_keys=True,separators=(",",":")).encode()
    packet=lzma.compress(text,preset=6)
    print("packet bytes",len(packet),"JSON SHA-256",sha256(text).hexdigest(),
          "XZ SHA-256",sha256(packet).hexdigest())
    if a.output:
        a.output.write_bytes(packet)


if __name__=="__main__":
    main()
