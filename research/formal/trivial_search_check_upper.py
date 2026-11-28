"""Audit a whole selector upper bound without the proposer, SAT solver or known masks.

Each stored input clause has its own row/clash/polygon witness in the actual
flag table. Derived RUP clauses use local zero-based IDs in the deduplicated
base insertion order. The arithmetic certificate bounds every marked selector
by splitting a real row or proving that every real row is already covered.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
import lzma
from pathlib import Path
from tempfile import TemporaryDirectory

from three_cap_positive import table_data
from trivial_search_compact import NAMES, Verifier


def input_bytes(path):
    if path.is_file():
        return path.read_bytes()
    return lzma.decompress(Path(str(path)+".xz").read_bytes())


def words(data, magic):
    if not data.startswith(magic):
        raise ValueError("unexpected certificate version")
    value = shift = 0
    for byte in memoryview(data)[len(magic):]:
        value |= (byte & 127) << shift
        if byte < 128:
            yield value
            value = shift = 0
        else:
            shift += 7
            if shift > 35:
                raise ValueError("oversized unsigned certificate value")
    if shift:
        raise ValueError("truncated unsigned certificate value")


def take(it):
    k=next(it,None)
    if k is None:
        raise ValueError("truncated certificate record")
    return k


def literal_mask(entries, noptions):
    mask=0
    for lit in entries:
        if not 0<=lit<2*noptions:
            raise ValueError("literal outside option coordinates")
        mask |= 1<<lit
    return mask


def verify(name, directory):
    # This geometry-only witness adapter supplies an empty blocker table.
    # Any actual blocker input is rejected, independently of its alleged index.
    with TemporaryDirectory(prefix="empty-blocker-table-") as temp:
        path=Path(temp)
        (path/(name+".masks")).touch()
        real=Verifier(name,path)
    base=directory/name
    exact_rows=table_data(name)[-2]
    n=len(real.dom)
    rows_bits=[sum(1<<i for i in r) for r in exact_rows]
    dedup=set()
    clauses=[]
    with lzma.open(str(base)+".inputs.xz","rt") as source:
        for line in source:
            lits,kind,hint=json.loads(line)
            if kind not in {"row","path","clash"}:
                raise ValueError("every input must be unconditionally valid for the original selector")
            real.verify(lits,(kind,hint))
            if any(not x or abs(x)>n for x in lits):
                raise ValueError("bad original selector literal")
            bits=literal_mask((2*(abs(x)-1)+int(x>0) for x in lits),n)
            if bits not in dedup:
                clauses.append(bits)
                dedup.add(bits)
    bases=len(clauses)
    del dedup
    rup=input_bytes(Path(str(base)+".rup"))
    r=iter(words(rup,b"CRUP1"))
    hints=0
    for size in r:
        if size>2*n:
            raise ValueError("derived clause exceeds literal universe")
        row=literal_mask((take(r) for _ in range(size)),n)
        dead=row
        length=take(r)
        if not length or length>20000:
            raise ValueError("invalid RUP trail length")
        for k in range(length):
            idx=take(r)
            if idx>=len(clauses):
                raise ValueError("forward RUP reference")
            residue=clauses[idx]&~dead
            if k==length-1:
                if residue:
                    raise ValueError("RUP trail has no final conflict")
            else:
                if residue==0 or residue & (residue-1):
                    raise ValueError("nonunit RUP step")
                dead |= 1 << ((residue.bit_length()-1)^1)
        hints+=length
        clauses.append(row)
    rup_hash=sha256(rup).hexdigest()
    del rup
    raw=input_bytes(Path(str(base)+".tree"))
    tree=iter(words(raw,b"CROW1"))
    seeds,counts=[],[]
    leaves=nodes=0
    for tag in tree:
        k=take(tree)
        if k>n:
            raise ValueError("seed outside option universe")
        selected=[take(tree) for _ in range(k)]
        if any(i>=n for i in selected) or selected!=sorted(set(selected)):
            raise ValueError("noncanonical decision seed")
        seed=sum(1<<i for i in selected)
        premises=sum(1<<(2*i) for i in selected)
        if tag==0:
            hits=0
            length=take(tree)
            if length>n:
                raise ValueError("terminal outside option range")
            for _ in range(length):
                i,ref=take(tree),take(tree)
                if i>=n or hits>>i&1:
                    raise ValueError("invalid terminal chart")
                hits |= 1<<i
                if ref==0:
                    if not seed>>i&1:
                        raise ValueError("terminal chart not assumed")
                elif ref>len(clauses) or clauses[ref-1]&~(premises | 1<<(2*i+1)):
                    raise ValueError("terminal chart not conditionally forced")
            if any((row&hits).bit_count()!=1 for row in rows_bits):
                raise ValueError("terminal fails to fix every original row")
            bound=1
            leaves+=1
        elif tag==1:
            j=take(tree)
            if j>=len(exact_rows):
                raise ValueError("invalid original row")
            bound=0
            for i in exact_rows[j]:
                mode,witness=take(tree),take(tree)
                if mode==0:
                    if witness>=len(clauses) or clauses[witness]&~(premises|1<<(2*i)):
                        raise ValueError("row alternative not excluded by the universal clause")
                elif mode==1:
                    if witness>=len(seeds) or seeds[witness]&~(seed|1<<i):
                        raise ValueError("row alternative fails to extend its cited child seed")
                    bound+=counts[witness]
                else:
                    raise ValueError("unknown row alternative mode")
            nodes+=1
        else:
            raise ValueError("unknown arithmetic op")
        seeds.append(seed);counts.append(bound)
    if not counts or seeds[-1]:
        raise ValueError("final theorem did not cover the empty seed")
    return dict(upper=counts[-1],leaves=leaves,splits=nodes,base_clauses=bases,
                derived_clauses=len(clauses)-bases,hints=hints,rup_sha256=rup_hash,
                tree_sha256=sha256(raw).hexdigest())


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("table",choices=NAMES)
    p.add_argument("certificate_directory",type=Path)
    p.add_argument("--expect",type=int)
    a=p.parse_args()
    result=verify(a.table,a.certificate_directory)
    print(json.dumps(result,sort_keys=True),flush=True)
    if a.expect is not None and result["upper"]!=a.expect:
        raise SystemExit("unexpected arithmetic upper bound")
