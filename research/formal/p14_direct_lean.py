"""Generate or build the exact p1_4 count conditioned only on selecting chart 342.

The kernel replays the dictionary of geometric implications and every row.
Arguments to --prebuilt must contain the original selector modules, including
trivial_search_p1_4, TrivialMaskTables and trivial_search_upper_rules.
"""
import argparse
from pathlib import Path
import shutil

from p14_direct_anchor import proof
from p14_root_zero import replay

HERE = Path(__file__).resolve().parent
NAMESPACE = "namespace Census.P14Direct"
END = "end Census.P14Direct"
OPTIONS = ["set_option maxHeartbeats 0", "set_option maxRecDepth 120000",
           "set_option exponentiation.threshold 2048"]
OPEN = "open DirectGeometry TrivialMask BitRup"


def literal(items):
    return "[" + ",".join(map(str, items)) + "]"


def lookup(key, prefix, count, size):
    """Dispatch between small literal arrays with logarithmic kernel reductions."""
    def visit(lo, hi):
        if lo + 1 == hi:
            return f"({prefix}{lo:03}[{key}%{size}]?).getD (default)"
        mid = (lo + hi) // 2
        return f"(if {key}<{mid * size} then {visit(lo, mid)} else {visit(mid, hi)})"
    return visit(0, (count + size - 1) // size)


def proof_literal(witness):
    tag, *fields = witness
    if tag == "d":
        return f".derive {literal(fields[0])}"
    if tag == "c":
        return ".clash " + " ".join(map(str, fields))
    if tag != "h":
        raise ValueError(f"unknown geometric rule {tag}")
    start, route, tail, forced = fields
    result = f"(some {forced})" if forced is not None else "none"
    return f".walk ⟨{start},{literal(route)},{tail}⟩ {result}"


def modules(out):
    doc = proof((HERE / "p14_direct_chart342.bin").read_bytes())
    if doc["root"]:
        raise ValueError("the initial chart requires another implication tape")
    facts, nodes = doc["facts"], doc["nodes"]
    generated = []

    def write(name, lines):
        (out / (name + ".lean")).write_text("\n".join(lines) + "\n")
        generated.append(name)

    data = []
    rule_page = 64
    for k in range(0, len(facts), rule_page):
        page = k // rule_page
        batch = facts[k:k + rule_page]
        statements = [f"⟨{x},{y}⟩" for x, y, _ in batch]
        hints = [proof_literal(witness) for _, _, witness in batch]
        name = f"AnchorFacts{page:03}"
        data.append(name)
        write(name, ["import DirectGeometryRules", NAMESPACE, *OPTIONS,
                     f"def F{page:03} : Array DirectGeometry.Rule := #{literal(statements)}",
                     f"def H{page:03} : Array DirectGeometry.Proof := #{literal(hints)}", END])

    # Child 0 denotes contradiction. Real node IDs range from 1 to len(nodes).
    indexed = [(0, 0, 0, [])] + nodes
    node_page = 12
    for k in range(0, len(indexed), node_page):
        page = k // node_page
        records = []
        for mask, count, row, branches in indexed[k:k + node_page]:
            edges = [f"⟨{child},{literal(tape)}⟩" for child, tape in branches]
            records.append(f"⟨{mask},{count},{row},{literal(edges)}⟩")
        name = f"AnchorNodes{page:03}"
        data.append(name)
        write(name, ["import DirectGeometryCount", NAMESPACE, *OPTIONS,
                     f"def N{page:03} : Array DirectGeometry.Node := #{literal(records)}", END])

    write("AnchorTables", [*(f"import {n}" for n in data), "import trivial_search_p1_4",
          "import TrivialMaskTables", "import BitRupLanes", NAMESPACE, OPEN,
          "open TrivialChain.p1_4", *OPTIONS,
          "def db (i : Nat) : Rule := " + lookup("i", "F", len(facts), rule_page),
          "def ev (i : Nat) : Proof := " + lookup("i", "H", len(facts), rule_page),
          "def tree (i : Nat) : Node := " + lookup("i", "N", len(indexed), node_page),
          "def rulesAt (i : Nat) := ruleOK p1_4 index db i (ev i)",
          f"def nodeAt (i : Nat) := nodeOK p1_4 db {len(facts)} tree (i+1)", END])

    # Each kernel decision has bounded input. Join certified segments by their
    # endpoints rather than reevaluating the full proof database in a single task.
    checks = []
    joined = []
    for proc, count, step, width in [("rulesAt", len(facts), 8, 24), ("nodeAt", len(nodes), 1, 18)]:
        parts = [(i, min(step, count - i), f"{proc}_{i}") for i in range(0, count, step)]
        for b in range(0, len(parts), width):
            name = f"Anchor{proc}Checks{b // width:03}"
            checks.append(name)
            theorems = [f"theorem {tag} : Lanes.segment {proc} {i} {n}=true := by decide +kernel"
                        for i, n, tag in parts[b:b + width]]
            write(name, ["import AnchorTables", NAMESPACE, OPEN, *OPTIONS, *theorems, END])
        while len(parts) > 1:
            next_parts = []
            for j in range(0, len(parts), 2):
                i, n1, left = parts[j]
                if j + 1 == len(parts):
                    next_parts.append(parts[j])
                    continue
                _, n2, right = parts[j + 1]
                tag = f"J{proc}{i}_{n1 + n2}"
                joined.append(f"private theorem {tag} : Lanes.segment {proc} {i} {n1 + n2}=true"
                              f" := Lanes.segment_join {proc} {i} {n1} {n2} {left} {right}")
                next_parts.append((i, n1 + n2, tag))
            parts = next_parts
        joined.append(f"theorem {proc}All : Lanes.segment {proc} 0 {count}=true := {parts[0][2]}")
    write("AnchorJoined", [*(f"import {m}" for m in checks), NAMESPACE, OPEN, *OPTIONS, *joined, END])

    nf, nn = len(facts), len(nodes)
    write("AnchorCount", ["import AnchorJoined", NAMESPACE, OPEN, "open TrivialChain.p1_4", *OPTIONS,
          "theorem chart342 : count p1_4 (2^342) = 27 := by",
          f"  have facts : ∀ j<{nf}, Valid p1_4 (db j) := rules_sound cleanOptions indexed",
          f"    (fun j h => Lanes.segment_at rulesAt {nf} j rulesAtAll h)",
          f"  have checks (j : Nat) (pos : 0<j) (le : j≤{nn}) : nodeOK p1_4 db {nf} tree j=true := by",
          f"    have n := Lanes.segment_at nodeAt {nn} (j-1) nodeAtAll (by omega)",
          "    simpa only [nodeAt,Nat.sub_add_cancel pos] using n",
          f"  have exactCount := checkedNodes good_p1_4 facts checks {nn} (by decide) (by decide)",
          f"  rw [show (tree {nn}).m=2^342 from by decide +kernel, show (tree {nn}).total=27"
          " from by decide +kernel] at exactCount",
          "  exact exactCount", "#print axioms chart342", END])
    return generated


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--prebuilt", type=Path, action="append", default=[])
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    out = args.output.resolve()
    if out == HERE:
        parser.error("use a separate generated-module directory")
    out.mkdir(parents=True, exist_ok=True)
    generated = modules(out)
    base = ["DirectGeometryRules", "DirectGeometryCount"]
    for name in base:
        shutil.copyfile(HERE / (name + ".lean"), out / (name + ".lean"))
    names = base + generated
    (out / "replay.modules").write_text("\n".join(names) + "\n")
    if args.build:
        replay(out, names, args.lean, args.prebuilt)
    else:
        print(f"generated {len(names)} modules", flush=True)
