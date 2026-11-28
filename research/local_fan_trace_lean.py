"""Emit the bounded original-coordinate search as a Lean 4.24 proof packet."""
import hashlib
from pathlib import Path


def natlist(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def emit(s, out):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    modules = []
    context = "Census.LocalFanTrace.Packet"
    def write(name, deps, body):
        modules.append(name)
        imports = "".join("import " + dep + "\n" for dep in deps)
        (out / (name + ".lean")).write_text(imports + "\nnamespace " + context + "\n" +
            "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n" +
            body + "\nend " + context + "\n")

    fs = list(s.faces)
    walls = list(s.rows)
    points = sorted({v for face, _, _ in fs for v in face})
    ident = {p: i for i, p in enumerate(points)}
    face_rows = ["⟨" + ",".join(map(str, [*(ident[p] for p in vs), shape, *w])) + "⟩" for vs, shape, w in fs]
    wall_rows = [f"⟨{j},{ident[a]},{ident[b]},{natlist(opts)}⟩" for j, a, b, opts in walls]
    target_rows = [str(sum(1 << i for i in xs)) for xs in s.solutions]
    node_rows = []
    for mask, act in s.gates:
        typ, *args = act
        if typ in ("fan","stock"):
            val, core = args
            pos = ident[val] if typ == "fan" else val
            code = f".{typ} {pos} {natlist(core)}"
        elif typ == "leaf":
            code = f".leaf {args[0]}"
        elif typ == "branch":
            r, kids = args
            pairs = ",".join(f"({a},{b})" for a,b in zip(walls[r][3],kids,strict=True))
            code = f".split {r} [{pairs}]"
        else:
            raise ValueError(("unsupported rejection", act))
        node_rows.append(f"⟨{mask},{code}⟩")

    def table(key, typ, rows, width=48):
        chunkNames = []
        for lo in range(0,len(rows),width):
            k = lo // width
            mod = f"LocalFan{key}{k:03}"
            chunkNames.append(mod)
            code = ",\n".join(rows[lo:lo+width])
            write(mod, ["LocalFanTrace"], f"def {key}{k:03} : Array {typ} := #[\n{code}]\n")
        name = f"LocalFan{key}Table"
        vec = ",".join(f"{key}{i:03}" for i in range(len(chunkNames)))
        write(name, chunkNames, f"def {key}At (i : Nat) : {typ} :=\n  (#[{vec}].getD (i/{width}) #[]).getD (i%{width}) default\n")
        return name

    face = table("Faces", "Face", face_rows)
    wall = table("Walls", "Wall", wall_rows)
    target = table("Targets", "Nat", target_rows)
    nodes = table("Nodes", "Node", node_rows)
    write("LocalFanProgram", [face,wall,target,nodes],
          f"def packet : Data := ⟨FacesAt,{len(walls)},WallsAt,NodesAt,TargetsAt⟩\n")

    blocks = []
    width = 32
    for lo in range(0,len(node_rows),width):
        n = min(width, len(node_rows)-lo)
        k = lo // width
        mod = f"LocalFanChecks{k:03}"
        blocks.append(mod)
        write(mod, ["LocalFanProgram"], f"""theorem valid{k:03} (i : Fin {n}) : legal packet ({lo}+i.val)=true := by
  have check : ∀ j : Fin {n}, legal packet ({lo}+j.val)=true := by decide +kernel
  exact check i
""")
    # Code uses contiguous certified intervals. Each interval only imports
    # its own arithmetic and two already checked child intervals.
    def join(lo, hi):
        first = lo*width
        stop = min(hi*width,len(node_rows))
        name = f"LocalFanRange{lo:03}_{hi:03}"
        theorem = f"range{lo:03}_{hi:03}"
        if hi==lo+1:
            imports = [blocks[lo]]
            proof = f"  exact check_block (legal packet) {first} {stop-first} valid{lo:03} i low high"
        else:
            mid = (hi+lo)//2
            a, b = join(lo,mid), join(mid,hi)
            imports = [a,b]
            proof = f"  exact check_join (legal packet) {first} {mid*width} {stop} range{lo:03}_{mid:03} range{mid:03}_{hi:03} i low high"
        write(name,imports+["LocalFanRanges"],f"theorem {theorem} (i : Nat) (low : {first}≤i) (high : i<{stop}) : legal packet i=true := by\n{proof}\n")
        return name
    last = join(0,len(blocks))
    write("LocalFanCompleteness",[last], f"""theorem classified {{v : Nat → Prop}} (M : Model packet v) (root : v {s.root}) : Found packet v := by
  exact root_complete {s.end} {s.root} range000_{len(blocks):03} (by decide +kernel) M root
#print axioms classified
""")
    coords = ["⟨" + ",".join(map(str,p)) + "⟩" for p in points]
    # Plain text provenance for the geometric dictionary. The separate
    # coordinate checker reconstructs edge metrics directly from these rows.
    (out / "points.tsv").write_text("".join("\t".join(map(str,p))+"\n" for p in points))
    (out / "modules.txt").write_text("\n".join(modules)+"\n")
    manifest = "".join(f"{hashlib.sha256((out/(m+'.lean')).read_bytes()).hexdigest()}  {m}.lean\n" for m in modules)
    (out / "sources.sha256").write_text(manifest)
    print("Lean packet",len(modules),"modules, manifest",hashlib.sha256(manifest.encode()).hexdigest())
