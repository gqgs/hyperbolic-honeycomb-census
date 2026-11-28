"""Build bit-sliced witnesses for repeated polygon steps, shared across starts."""
from pathlib import Path
from collections import Counter
from trivial_positive import HERE,bits,require
from three_cap_positive import table_data,lane


def planes(name, path):
    n,s1,_,_,_,orders,_,opts=table_data(name)
    masks=[int(s) for s in Path(path).read_text().splitlines()]
    require(masks and all(0 < m < 1<<len(opts) for m in masks) and
            all(a<b for a,b in zip(masks,masks[1:])), "invalid or unordered mask")
    width=len(masks)
    columns=[bytearray((width+7)//8) for _ in opts]
    for j,m in enumerate(masks):
        for i in bits(m):
            columns[i][j//8] |= 1<<(j%8)
    cols=[int.from_bytes(a,"little") for a in columns]
    graph=[[] for _ in range(n)]
    lengths=[lane(orders,x) for x in range(n)]
    for i,(d,w) in enumerate(opts):
        for x in bits(d):
            z=lane(s1,lane(w,x))
            require(lengths[x]==lengths[z],"transition changes polygon order")
            graph[x].append((i,z))
    live=(1<<width)-1
    for row in graph:
        seen=0
        for i,_ in row:
            require(not (seen & cols[i]),"selected charts overlap")
            seen |= cols[i]
        require(seen == live,"flag missing a selected chart")
    store={0:0,live:1}
    labels={}
    ranks=(n-1).bit_length()
    for b in range(ranks):
        init=[live if (x>>b)&1 else 0 for x in range(n)]
        data=init
        for d in range(1,max(lengths)+1):
            nxt=[0]*n
            for x in range(n):
                if d>lengths[x]:
                    continue
                if d==lengths[x]:
                    val=init[x]
                    # Check the last transition directly, using only the bits
                    # of each input row which select that outgoing chart.
                    require(all((cols[i]&data[z])==(cols[i]&val) for i,z in graph[x]),"open polygon")
                else:
                    val=0
                    for i,z in graph[x]:
                        val |= cols[i]&data[z]
                    labels[b,d,x]=store.setdefault(val,len(store))
                nxt[x]=val
            data=nxt
    return cols,graph,lengths,labels,list(store),width


if __name__ == "__main__":
    import argparse,json
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("problem")
    p.add_argument("--input",type=Path,default=HERE/".trivial-search")
    args=p.parse_args()
    cols,graph,orders,labels,values,width=planes(args.problem,args.input/(args.problem+".masks"))
    def dictionaries(block):
        basis=set()
        m=(1<<block)-1
        for a in values:
            while a:
                basis.add(a&m)
                a>>=block
        return len(basis)
    print(json.dumps(dict(records=width,distinct_value_count=len(values),
        layers=len(labels),raw_bytes=sum((v.bit_length()+7)//8 for v in values),
        chunks={b:dictionaries(b) for b in [128,512,2048]})))
