"""Emit independently reduced RUP unit fragments for one prior-closed slice."""
import argparse
import re
from pathlib import Path
from bit_rup_slice import array, backward, header, read_cnf, sha


def chunks(cnf, trace, last, name, width=8, ids_out=None, original_vars=False):
    nv, n = header(cnf)
    used, learned, _ = backward(trace,last,n)
    original = read_cnf(cnf,used)
    if ids_out:
        ids_out.write_text("".join(f"{i}\n" for i in sorted(used)))
    return from_rows(nv, original, learned, last, name, width, original_vars, sha(cnf), sha(trace))


def from_rows(nv, original, learned, last, name, width, original_vars, cnf_sha, trace_sha):
    """Render a closed RUP proof directly from its signed rows and hints."""
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
        raise ValueError("invalid Lean namespace")
    if not all(re.fullmatch(r"[0-9a-f]{64}", digest) for digest in (cnf_sha, trace_sha)):
        raise ValueError("expected SHA-256 provenance digests")
    if nv < 0 or any(i <= 0 for i in (*original, *learned)):
        raise ValueError("invalid variable bound or nonpositive LRAT clause identifier")
    used = original.keys()
    stats = (len(learned), sum(len(h) for _, h in learned.values()),
             max((len(h) for _, h in learned.values()), default=0))
    if width < 1 or not learned or last != max(learned):
        raise ValueError("expected a positive fragment width and a final learned row")
    if set(original).intersection(learned):
        raise ValueError("input and learned clause IDs overlap")
    if any(not 1 <= abs(k) <= nv for cl in original.values() for k in cl):
        raise ValueError("input literal outside the variable range")
    if any(not 1 <= abs(k) <= nv for cl, _ in learned.values() for k in cl):
        raise ValueError("learned literal outside the variable range")
    if any(h not in original and h not in learned or h >= i
           for i, (_, hints) in learned.items() for h in hints):
        raise ValueError("non-prior or missing antecedent")
    numbers = sorted(used)+sorted(learned)
    local = {x:i for i,x in enumerate(numbers)}
    raw = [original[x] if x in used else learned[x][0] for x in numbers]
    variables = list(range(1,nv+1)) if original_vars else sorted({abs(x) for cl in raw for x in cl})
    locvar = {v:i for i,v in enumerate(variables)}
    rows = [[2*locvar[abs(x)]+int(x>0) for x in dict.fromkeys(cl)] for cl in raw]
    masks = [sum(1<<k for k in c) for c in rows]
    base = 2**max(1,(2*len(variables)-1).bit_length())
    out = ["import BitRupSparse", "", f"/-! RUP dependency closure of original LRAT row {last}.",
           f"DIMACS {cnf_sha}. ASCII LRAT {trace_sha}.",
           f"{len(used)} initial clauses, {stats[0]} derived rows, {stats[1]} cited antecedents. -/",
           f"namespace Census.BitRup.{name}","open Sparse","set_option maxHeartbeats 0","set_option maxRecDepth 120000","",
           "def variables : Array Nat := "+array(v-1 for v in variables),
           "def ids : Array Nat := "+array(numbers)]
    for pi,at in enumerate(range(0,len(rows),16)):
        out.append(f"private def page{pi} : Array (List Nat) := "+array(("["+ ",".join(map(str,c))+"]" for c in rows[at:at+16]),4))
    out+=["private def pages : Array (Array (List Nat)) := "+array(f"page{i}" for i in range((len(rows)+15)//16)),
          "def row (i : Nat) := (pages[i/16]?.getD #[])[i%16]?.getD []",
          ("abbrev relabel (a : Nat → Bool) := a" if original_vars else "def relabel (a : Nat → Bool) (i : Nat) := a (variables[i]?.getD 0)"),""]
    for i in range(len(used),len(rows)):
        dead = masks[i]
        unit = []
        post = [dead]
        for n in learned[numbers[i]][1]:
            j = local[n]
            rem = masks[j] & ~dead
            if not rem:
                conflict = j
                break
            if rem & (rem-1):
                raise ValueError(f"non-unit hint {n}")
            u = rem.bit_length()-1
            unit.append(j*base+u)
            dead |= 1 << (u^1)
            post.append(dead)
        else:
            raise ValueError("unterminated row")
        out.append(f"private theorem start{i} : Sparse.bits (row {i}) = {hex(post[0])} := by decide +kernel")
        for lo in range(0,len(unit),width):
            hi = min(lo+width,len(unit))
            # Splitting reduction at explicit, independently checked mask values
            # keeps even hundreds of successive propagations within one process.
            out.append(f"private theorem units{i}_{lo} : Sparse.advance row {base} {i} {hex(post[lo])} "
                       f"[{','.join(map(str,unit[lo:hi]))}] = some {hex(post[hi])} := by decide +kernel")
        out.extend([f"private theorem final{i} : (decide ({conflict} < {i}) && (row {conflict}).all (Sparse.has {hex(dead)})) = true := by decide +kernel",
                    f"private theorem derive{i} (a : Nat → Bool) (prior : ∀ j < {i}, Sparse.Satisfies a (row j)) : Sparse.Satisfies a (row {i}) := by",
                    "  apply Classical.byContradiction","  intro no",
                    f"  have d0 : ¬ Sat a {hex(post[0])} := by rw [← start{i},Sparse.sat_bits]; exact no"])
        for lo in range(0,len(unit),width):
            hi=min(lo+width,len(unit))
            out.append(f"  have d{hi} := Sparse.advance_sound a row {base} {i} prior _ _ _ d{lo} units{i}_{lo}")
        out.append(f"  exact Sparse.finish_conflict a row {i} prior _ _ d{len(unit)} final{i}")
    out.extend(["",f"theorem consequence (a : Nat → Bool) (initial : ∀ i < {len(used)}, Sparse.Satisfies (relabel a) (row i)) :",
                f"    Sparse.Satisfies (relabel a) (row {len(rows)-1}) := by"])
    for i in range(len(used),len(rows)):
        out.append(f"  have h{i} := derive{i} (relabel a) "+ ("initial" if i==len(used) else f"p{i}"))
        if i+1<len(rows):
            out.extend([f"  have p{i+1} : ∀ j < {i+1}, Sparse.Satisfies (relabel a) (row j) := by",
                        "    intro j h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with lo | rfl",
                        "    · exact "+ ("initial" if i==len(used) else f"p{i}")+" j lo",
                        f"    · exact h{i}"])
    out.extend([f"  exact h{len(rows)-1}","","#print axioms consequence",f"end Census.BitRup.{name}",""])
    return "\n".join(out)


def write_shards(text, directory, name, size, check=False):
    """Emit independently buildable numeric shards with one common dictionary."""
    if size < 1:
        raise ValueError("positive declarations per shard required")
    top = text.split("private theorem start",1)[0]
    top = top[:top.rfind("\n") + 1]
    end = f"end Census.BitRup.{name}\n"
    pattern = r"^private theorem ((?:start|units|final)[0-9_]+) : [^\n]+ := by decide \+kernel\n"
    numeric = re.findall(r"^private theorem (?:start|units|final)[0-9_]+ : [^\n]+ := by decide \+kernel\n",text,re.M)
    statements = re.sub(pattern,"",text[len(top):],flags=re.M)
    names = []
    files = {name+"Data": top + end}
    for begin in range(0,len(numeric),size):
        leaf = f"{name}B{begin//size:03}"
        names.append(leaf)
        files[leaf] = (f"import {name}Data\nnamespace Census.BitRup.{name}\n"
                       "set_option maxHeartbeats 0\nset_option maxRecDepth 120000\n"+
                       "".join(numeric[begin:begin+size]).replace("private theorem","theorem")+end)
    files[name] = ("".join(f"import {m}\n" for m in names)+
                   f"namespace Census.BitRup.{name}\nset_option maxHeartbeats 0\nset_option maxRecDepth 120000\n"+statements)
    directory.mkdir(parents=True,exist_ok=True)
    for module,script in files.items():
        path = directory/(module+".lean")
        if check:
            if script!=path.read_text(): raise SystemExit(f"stale {path}")
        else:
            path.write_text(script)
    return list(files)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cnf",type=Path);p.add_argument("lrat",type=Path)
    p.add_argument("--target",type=int,required=True);p.add_argument("--name",default="P25Chunk")
    p.add_argument("--shard-dir",type=Path);p.add_argument("--shard-size",type=int,default=16)
    p.add_argument("--output",type=Path);p.add_argument("--width",type=int,default=8)
    p.add_argument("--original-vars",action="store_true")
    p.add_argument("--ids-output",type=Path);p.add_argument("--check",action="store_true")
    a=p.parse_args()
    if a.width<=0 or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",a.name):
        p.error("a positive chunk width and simple Lean identifier are required")
    result=chunks(a.cnf,a.lrat,a.target,a.name,a.width,a.ids_output,a.original_vars)
    if a.shard_dir is not None:
        files=write_shards(result,a.shard_dir,a.name,a.shard_size,a.check)
        print(' '.join(files))
        return
    if a.output is None:
        p.error('--output or --shard-dir is required')
    if a.check:
        if a.output.read_text()!=result: raise SystemExit("stale generated certificate")
    else:
        a.output.write_text(result)

if __name__=="__main__":
    main()
