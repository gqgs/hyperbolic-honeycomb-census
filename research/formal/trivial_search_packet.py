"""Reconstitute both conditional p2_5 proofs from two trimmed, untrusted RUP traces.

For a normal checkout only the pinned certificate, emitter sources and Tables.lean are
needed. The --pack maintainer mode additionally reads private solver work products.
"""
import argparse
import hashlib
import json
import lzma
from pathlib import Path

from bit_rup_branch import write_refutation
from bit_rup_chunks import from_rows
from bit_rup_slice import backward, header, read_cnf, sha
from trivial_search_branch import render
from trivial_search_indices import generate as generate_index

HERE = Path(__file__).resolve().parent
PACKET = HERE / "trivial_search_packet.json.xz"
MANIFEST = HERE / "trivial_search_packet.sha256"
CASES = (
    ("BitRupP25Branch", "branch-pair", [314, 261], 0),
    ("BitRupP25Option314", "option314", [314], 24),
)


def make_packet(base, work):
    from trivial_search_compact import read_rows, read_facts, Verifier

    solver_input = base / "p2_5.compact.cnf"
    compact_facts = base / "p2_5.compact.facts"
    originals = list(read_rows(solver_input))
    facts = list(read_facts(compact_facts))
    verifier = Verifier("p2_5", base)
    cases = []
    for name, folder, units, _ in CASES:
        source = work / folder
        cnf, lrat = (source / (name + ext) for ext in (".cnf", ".lrat"))
        nv, n = header(cnf)
        last = int(lrat.read_bytes().splitlines()[-1].split()[0])
        used, learned, stats = backward(lrat, last, n)
        initial = read_cnf(cnf, used)
        original_ids = [int(x) for x in (source / (name + ".inputs")).read_text().splitlines()]
        if len(used) != len(original_ids):
            raise ValueError("antecedent map size mismatch")
        rows, records = [], set()
        for j, source_id in zip(sorted(used), original_ids):
            if source_id > 0:
                fact = facts[source_id-1]
                if initial[j] != originals[source_id-1]:
                    raise ValueError("original compact clause changed")
                verifier.verify(initial[j], fact)
                if fact[0] == "block":
                    records.add(fact[1])
            else:
                if initial[j] != [units[-source_id-1]]:
                    raise ValueError("wrong positive unit")
                fact = None
            rows.append([j, source_id, initial[j], fact])
        if len(records) != 1:
            raise ValueError("expected one excluded original solution")
        record, = records
        seed = sum(1 << (i-1) for i in units)
        if [i for i,b in enumerate(verifier.bans) if b & seed == seed] != [record]:
            raise ValueError("unexpected native census for conditional fixture")
        if learned[last][0]:
            raise ValueError("certificate must end with the empty clause")
        cases.append(dict(
            name=name, variables=nv, target=last, units=units, record=record,
            candidate=str(verifier.bans[record]), input_sha256=sha(cnf), trace_sha256=sha(lrat),
            stats=stats, initial=rows, derived=[[i, *learned[i]] for i in sorted(learned)]))
    return {"schema": 1, "problem": "p2_5", "compact_sha256": sha(solver_input),
            "facts_sha256": sha(compact_facts), "masks_sha256": sha(base / "p2_5.masks"),
            "cases": cases}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def manifest_bytes(directory, modules):
    return "".join(digest(directory / (m+".lean")) + "  " + m + ".lean\n"
                   for m in sorted(modules)).encode()


def emit(directory, packet=PACKET, verify=True):
    """Generate release sources; return generated module names in dependency order.

    Requires pre-existing library modules BitRupSparse, TrivialMaskTables,
    trivial_search_rules, trivial_search_compact and trivial_search_cover.
    """
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    doc = json.loads(lzma.decompress(Path(packet).read_bytes()))
    if doc["schema"] != 1 or doc["problem"] != "p2_5" or len(doc["cases"]) != len(CASES):
        raise ValueError("unknown certificate schema")
    index = "trivial_search_p2_5"
    (directory / (index + ".lean")).write_text(generate_index("p2_5"))
    modules = [index]
    for case, (name, _, units, semantic_size) in zip(doc["cases"], CASES):
        if (case["name"], case["units"]) != (name, units):
            raise ValueError("unexpected branch")
        original = {}
        hints = []
        unit_records = []
        for key, source_id, lits, fact in case["initial"]:
            if key in original:
                raise ValueError("duplicate input key")
            original[key] = lits
            if source_id > 0:
                tag, k = fact
                if tag == "block" and k != case["record"]:
                    raise ValueError("unexpected candidate")
                hints.append({"row": 4*k, "clash": 1, "path": 4*k+2, "block": 3}[tag])
            else:
                unit_records.append((source_id, lits))
        if unit_records != [(-j, [u]) for j, u in enumerate(units, 1)]:
            raise ValueError("unexpected unit sequence")
        learned = {j:(row, priors) for j,row,priors in case["derived"]}
        if learned[case["target"]][0] or len(learned) != len(case["derived"]):
            raise ValueError("certificate must conclude the empty clause")
        source = from_rows(case["variables"], original, learned, case["target"], name, 8, True,
                           case["input_sha256"], case["trace_sha256"])
        modules += write_refutation(source, directory, name, len(original), semantic_size)
        rendered = render(len(units) == 1, int(case["candidate"]), hints)
        for filename, contents in rendered.items():
            (directory / filename).write_text(contents)
            modules.append(filename[:-5])
    if len(set(modules)) != len(modules):
        raise ValueError("repeated output module")
    if verify and manifest_bytes(directory, modules) != MANIFEST.read_bytes():
        raise ValueError("conditional proof generated-source manifest mismatch")
    return modules


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path, help="write generated Lean sources here")
    p.add_argument("--pack", action="store_true",
                   help="maintainer only: replace packet from solver products")
    p.add_argument("--base", type=Path, default=HERE / ".trivial-search")
    p.add_argument("--work", type=Path, default=HERE / ".bit-rup-work")
    p.add_argument("--write-manifest", action="store_true")
    args = p.parse_args()
    if args.pack:
        data = make_packet(args.base, args.work)
        plain = json.dumps(data, sort_keys=True, separators=(",",":")).encode() + b"\n"
        PACKET.write_bytes(lzma.compress(plain, preset=6))
    modules = emit(args.output, verify=not args.write_manifest)
    if args.write_manifest:
        MANIFEST.write_bytes(manifest_bytes(args.output, modules))
    print(f"Verified {len(modules)} generated modules; packet {digest(PACKET)}; manifest {digest(MANIFEST)}")
