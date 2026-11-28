"""Generate proposed full automorphisms and subsets on the shared physical flag graph."""
from collections import deque
from pathlib import Path
from local_link_tables import HERE,CAPSETS,Geometry,word,scalar,hexwords,lit
from audit_geometry import compose,subgroups

def signed_paths(g):
    moves=(g.s1,g.s2,g.s3)
    # The word encodes r followed by the remainder as (r+1)+4*rest.
    def pack(w):
        z=0
        for r in reversed(w): z=r+1+4*z
        return z
    paths={0:()}; q=deque([0])
    while q:
        x=q.popleft()
        for r,st in enumerate(moves):
            y=st[x]
            if y not in paths:
                paths[y]=paths[x]+(r,)
                q.append(y)
    assert len(paths)==336
    roots={g.action[h][0] for h in g.group}
    ident=tuple(range(336)); q=deque([(ident,())]); seen={ident}
    left=set(range(336));probes=[]
    while left!=roots:
        perm,w=q.popleft()
        nxt={j for j in left if g.tags[perm[j]]==g.tags[perm[0]]}
        if nxt!=left:
            probes.append(w);left=nxt
        for r,st in enumerate(moves):
            if w and w[-1]==r:continue
            p=tuple(st[j] for j in perm)
            if p not in seen:
                seen.add(p);q.append((p,w+(r,)))
    return [pack(paths[j]) for j in range(336)],list(map(pack,probes))

def sym_data(geos):
    lines=["import LocalLinkData","namespace Census.LocalLinkTables"]
    selectors={}
    def case(c,key,ty,expr):
        lines.append(f"private def {key}{c} : {ty} := {expr}")
        selectors[key]=ty
    for c,g in enumerate(geos):
        elems=g.group; ord=len(elems); ids={u:i for i,u in enumerate(elems)}
        roots={g.action[a][0]:i for i,a in enumerate(elems)}
        paths,probes=signed_paths(g)
        assert max(paths).bit_length()<=64
        inv=[ids[tuple(a.index(i) for i in range(len(a)))] for a in elems]
        case(c,"order","Nat",str(ord))
        case(c,"actWords","Array Nat",hexwords([g.action[a] for a in elems]))
        case(c,"rootWord","Nat",hex(word([roots.get(x,ord) for x in range(336)])))
        case(c,"invWord","Nat",hex(word(inv)))
        case(c,"mulWords","Array Nat",hexwords([[ids[compose(a,b)] for b in elems] for a in elems]))
        case(c,"reachWords","Array Nat",scalar(hex(sum(v << (64*i) for i,v in enumerate(paths[k:k+16]))) for k in range(0,336,16)))
        case(c,"probes","List Nat",lit(probes))
        hlist=subgroups(elems) if c<4 else [frozenset(elems)]
        masks=[sum(1<<ids[a] for a in h) for h in hlist]
        case(c,"subsets","List Nat",lit(masks))
        # Label each original subgroup by its least conjugate in table order.
        representatives=[]
        for h in hlist:
            conj=[]
            for a in elems:
                ai=elems[inv[ids[a]]]
                image=frozenset(compose(compose(a,b),ai) for b in h)
                if image in hlist:conj.append((hlist.index(image),ids[a]))
            representatives.append(min(conj))
        case(c,"repWord","Nat",hex(word([t for t,a in representatives])))
        case(c,"conjWord","Nat",hex(word([a for t,a in representatives])))
    for key,ty in selectors.items():
        lines.extend([f"def {key} : Case → {ty}",*(f"  | ⟨{c},_⟩ => {key}{c}" for c in range(6))])
    lines.extend(["def action (c : Case) (i : Nat) (x : Flag) : Flag := Fin.ofNat 336 (slot ((actWords c)[i]!) x.val)",
       "def rootIndex (c : Case) (x : Flag) := slot (rootWord c) x.val",
       "def inverseIndex (c : Case) (i : Nat) := slot (invWord c) i",
       "def productIndex (c : Case) (i j : Nat) := slot ((mulWords c)[i]!) j",
       "def reachWord (c : Case) (x : Flag) := (((reachWords c)[x.val/16]! >>> (64*(x.val%16))) % (2^64))",
       "end Census.LocalLinkTables",""])
    return "\n".join(lines)

def symmetry_proofs(geos,out):
    from shutil import copyfile
    for name in ["LocalLinkSymCheck","LocalLinkSubCheck"]:
        if HERE.resolve()!=out.resolve():
            copyfile(HERE/(name+".lean"),out/(name+".lean"))
    order=["LocalLinkSymData","LocalLinkSymCheck","LocalLinkSubCheck"]
    def save(name,deps,body):
        head=[*("import "+m for m in deps),"namespace Census.LocalLinkTables","set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
        (out/(name+".lean")).write_text("\n".join([*head,*body,"end Census.LocalLinkTables",""]))
        order.append(name)
    def segments(tag,f,lo,end,size):
        parts=[];lines=[]
        for x in range(lo,end,size):
            k=min(size,end-x);name=f"{tag}B{x}"
            lines.append(f"private theorem {name} : block ({f}) {x} {k}=true := by decide +kernel")
            parts.append((x,k,name))
        while len(parts)>1:
            nxt=[]
            for j in range(0,len(parts),2):
                x,a,u=parts[j]
                if j+1==len(parts):nxt.append(parts[j]);continue
                _,b,v=parts[j+1];name=f"{tag}J{x}_{a+b}"
                lines.append(f"private theorem {name} : block ({f}) {x} {a+b}=true := @block_join ({f}) {x} {a} {b} {u} {v}")
                nxt.append((x,a+b,name))
            parts=nxt
        return lines,parts[0][-1]
    for c,g in enumerate(geos):
        prefix=f"LocalLinkSym{c}"
        size=len(g.group);mods=[]
        root=prefix+"Root";lines,k=segments("re"+str(c),f"rooted {c}",0,336,12)
        lines += [f"theorem ready{c} (x : Flag) : Ready {c} x :=",
            f"  of_decide_eq_true (by simpa [rooted] using block_at {k} x.val (by omega) (by omega))",
            f"theorem prod{c} : ∀ i : Fin (order {c}), Products {c} i.val := by decide +kernel"]
        if c>=4:
            lines.pop()
            lines.extend(f"private theorem prod{c}_{i} : Products {c} {i} := by decide +kernel" for i in range(size))
            lines.append(f"theorem prod{c} : ∀ i : Fin (order {c}), Products {c} i.val")
            lines.extend(f"  | ⟨{i},_⟩ => prod{c}_{i}" for i in range(size))
            high="Nat.succ ("*size+"n"+")"*size
            lines.append(f"  | ⟨{high},h⟩ => by have z : n+{size}<{size} := h; omega")
        save(root,["LocalLinkSymCheck"],lines)
        for i in range(size):
            name=prefix+f"A{i:02}"
            tag=f"act{c}_{i}";lines,k=segments(tag,f"acts {c} {i}",0,336,24)
            lines += [f"theorem valid{c}_{i} (x : Flag) : Laws {c} {i} x :=",
                f"  of_decide_eq_true (by simpa [acts] using block_at {k} x.val (by omega) (by omega))"]
            save(name,["LocalLinkSymCheck"],lines);mods.append(name)
        lines=[f"theorem valid{c} : (i : Fin (order {c})) → ∀ x, Laws {c} i.val x",
               *(f"  | ⟨{i},_⟩ => valid{c}_{i}" for i in range(size))]
        if c>=4:
            lines.append(f"  | ⟨{high},h⟩ => by have z : n+{size}<{size} := h; omega")
        save(prefix,[root,*mods],lines)
    lines=["theorem ready : ∀ c x, Ready c x",*(f"  | ⟨{c},_⟩ => ready{c}" for c in range(6)),
     "theorem valid : ∀ c (i : Fin (order c)) x, Laws c i.val x",*(f"  | ⟨{c},_⟩ => valid{c}" for c in range(6)),
     "theorem prod : ∀ c (i : Fin (order c)), Products c i.val",*(f"  | ⟨{c},_⟩ => prod{c}" for c in range(6)),
     "theorem id_root : ∀ c : Case, 0 < order c ∧ action c 0 0 = 0 := by decide +kernel",
     "#print axioms ready","#print axioms valid"]
    save("LocalLinkSymLaws",[f"LocalLinkSym{c}" for c in range(6)],lines)
    for c,g in enumerate(geos[:4]):
        lim=1<<len(g.group);chunks=[]
        for lo in range(0,lim,256):
            name=f"LocalLinkSub{c}B{lo:04}";lines,k=segments(f"sub{c}_{lo}",f"recognize {c}",lo,min(lo+256,lim),16)
            lines.append(f"theorem piece{c}_{lo} : block (recognize {c}) {lo} {min(lim-lo,256)}=true := {k}")
            save(name,["LocalLinkSubCheck"],lines);chunks.append(name)
        lines=[];facts=[f"piece{c}_{lo}" for lo in range(0,lim,256)]
        def join(fs):
            if len(fs)==1:return fs[0]
            n=len(fs)//2;return f"(block_join {join(fs[:n])} {join(fs[n:])})"
        lines += [f"theorem exhaustive{c} : ∀ m, m < 2^(order {c}) → recognize {c} m=true := by",
             f"  intro m h; exact block_at (show block (recognize {c}) 0 {lim}=true from {join(facts)}) m (by omega) h"]
        save(f"LocalLinkSub{c}",chunks,lines)
    save("LocalLinkSubLaws",["LocalLinkSub0","LocalLinkSub1","LocalLinkSub2","LocalLinkSub3"],[
        "theorem exhaustive : ∀ (c : Fin 4) m, m < 2^(order (c.castLE (by decide))) → recognize (c.castLE (by decide)) m=true",
        *(f"  | ⟨{c},_⟩ => exhaustive{c}" for c in range(4)),
        "theorem listedChecks : ∀ c : Case, listTest c = true := by decide +kernel",
        "#print axioms exhaustive"])
    (out/"local-sym.modules").write_text("\n".join(order)+"\n")

def conjugacy_proofs(geos,out):
    from shutil import copyfile
    copyfile(HERE/"LocalLinkConjCheck.lean",out/"LocalLinkConjCheck.lean")
    order=["LocalLinkConjCheck"]
    for c,g in enumerate(geos[:4]):
        size=len(subgroups(g.group))
        name=f"LocalLinkConj{c}"
        lines=["import LocalLinkConjCheck","namespace Census.LocalLinkTables","set_option maxHeartbeats 0","set_option maxRecDepth 100000"]
        for j in range(size):
            for k in range(size):
                lines.append(f"private theorem z{c}_{j}_{k} : classTest {c} {j} {k}=true := by decide +kernel")
            lines.extend([f"private theorem one{c}_{j} : (k : Fin (subsets {c}).length) → classTest {c} {j} k.val=true",
                          *(f"  | ⟨{k},_⟩ => z{c}_{j}_{k}" for k in range(size))])
            if size>=16:
                high="Nat.succ ("*size+"n"+")"*size
                lines.append(f"  | ⟨{high},h⟩ => by have z : n+{size}<{size} := h; omega")
        lines.extend([f"theorem class{c} : (j k : Fin (subsets {c}).length) → classTest {c} j.val k.val=true",
                      *(f"  | ⟨{j},_⟩ => one{c}_{j}" for j in range(size))])
        if size>=16:
            lines.append(f"  | ⟨{high},h⟩ => by have z : n+{size}<{size} := h; omega")
        lines.extend(["end Census.LocalLinkTables",""])
        (out/(name+".lean")).write_text("\n".join(lines));order.append(name)
    lines=[*(f"import LocalLinkConj{c}" for c in range(4)),"namespace Census.LocalLinkTables",
      "theorem classes : (c : Fin 4) → ∀ j k : Fin (subsets (c.castLE (by decide))).length,",
      "    classTest (c.castLE (by decide)) j.val k.val=true",*(f"  | ⟨{c},_⟩ => class{c}" for c in range(4)),
      "theorem distinctLists : ∀ c : Case, (subsets c).Nodup := by decide +kernel",
      "def originalReps (c : Case) := (List.range (subsets c).length).filter (fun j => j==slot (repWord c) j)",
      "theorem repLists : originalReps 0=[0,1,2,5] ∧ originalReps 1=[0,1,2,3,4] ∧",
      "    originalReps 2=[0,1,2,5] ∧ originalReps 3=[0,1,2,3,4,7,8,11,14,15] := by decide +kernel",
      "end Census.LocalLinkTables",""]
    (out/"LocalLinkConjLaws.lean").write_text("\n".join(lines));order.append("LocalLinkConjLaws")
    (out/"local-conjugacy.modules").write_text("\n".join(order)+"\n")

def main():
    import argparse
    import hashlib
    import os
    import shutil
    from coverage_columns_release import compile_modules
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    ap.add_argument("--rows-dir",type=Path,default=HERE/".local-link/olean",help="previously checked output of local_link_tables.py")
    ap.add_argument("--run",action="store_true")
    ap.add_argument("--resume",action="store_true")
    ap.add_argument("--lean",default="lean")
    ap.add_argument("--prebuilt",type=Path,action="append",default=[])
    args=ap.parse_args()
    out=args.output.resolve()
    if out==HERE:ap.error("choose a dedicated output directory")
    out.mkdir(parents=True,exist_ok=True)
    geos=[Geometry(x) for x in CAPSETS]
    (out/"LocalLinkSymData.lean").write_text(sym_data(geos))
    symmetry_proofs(geos,out)
    conjugacy_proofs(geos,out)
    semantic=["LocalLinkGroups","LocalLinkSubgroups","LocalLinkConjugacy","LocalLinkInventory"]
    for name in semantic:shutil.copyfile(HERE/(name+".lean"),out/(name+".lean"))
    numeric=(out/"local-sym.modules").read_text().splitlines()+(out/"local-conjugacy.modules").read_text().splitlines()
    digest=hashlib.sha256()
    for name in numeric+semantic:
        digest.update(name.encode()+bytes(1));digest.update(hashlib.sha256((out/(name+".lean")).read_bytes()).digest())
    print(f"{len(numeric)+len(semantic)} Lean modules, SHA-256 {digest.hexdigest()}",flush=True)
    if args.run:
        paths=[args.rows_dir,*args.prebuilt,*(HERE/z for z in [".one-release",".one-work",".physical-align",".fan-local"])]
        mathlib=[str(d.resolve()) for d in (HERE/".lake/packages").glob("*/.lake/build/lib/lean")]
        os.environ["LEAN_PATH"]=os.pathsep.join([*mathlib,os.getenv("LEAN_PATH","")])
        binary=Path(shutil.which(args.lean) or args.lean).resolve()
        compile_modules(out,numeric,binary,paths,1250000,3500000,args.resume)
        compile_modules(out,semantic,binary,paths,3500000,3500000,args.resume)

if __name__=="__main__":
    main()
