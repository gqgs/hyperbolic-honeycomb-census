"""Generate independently compilable projections from the physical library onto the 106 archive quotient graphs."""
from hashlib import sha256
import json
from pathlib import Path

from register_archive_quotients import pack


HERE = Path(__file__).resolve().parent
DICTIONARY_SHA = "1193854a3bd0c6699a959b7be0f912fd5a607601b08caab8699381aeb62a917c"


def main():
    raw = (HERE / "register_mark_dictionary.json").read_bytes()
    if sha256(raw).hexdigest() != DICTIONARY_SHA:
        raise ValueError("Dictionary bytes differ from the independently reproduced archive dictionary")
    entries = json.loads(raw)
    if len(entries) != 106:
        raise ValueError("Unexpected number of quotient graphs")
    generated = HERE / "RegisterQuotients"
    generated.mkdir(exist_ok=True)
    refs = []
    for block in range(0, len(entries), 8):
        name = f"B{block // 8:02}"
        lines = ["import RegisterQuotientMaps", "import RegisterMarkLibrary", "",
                 "namespace Census.RegisterMarks.Quotients", "set_option maxRecDepth 100000",
                 "set_option maxHeartbeats 0", "set_option Elab.async false"]
        for i, (omitted, rows, template, image) in enumerate(entries[block:block+8], start=block):
            n = len(rows)
            if set(image) != set(range(n)):
                raise ValueError(f"Projection {i} does not cover its target")
            retained = [r for r in range(4) if r != omitted]
            edges = [list(range(n)) if r == omitted else [row[1 + retained.index(r)] for row in rows]
                     for r in range(4)]
            tags = pack([row[0] for row in rows])
            for col in edges:
                if any(v >= n for v in col):
                    raise ValueError(f"Invalid target edge for projection {i}")
            g = f"q{i:03}"
            m = f"map{i:03}"
            sec = pack([image.index(v) for v in range(n)])
            lines.extend([f"def {g} : Graph := ⟨{omitted},{n-1},{tags},#[" +
                          ",".join(str(pack(col)) for col in edges) + "]⟩",
                          f"def {m} : Projection (library {template}) {g} :=",
                          f"  projection (image := {pack(image)}) (sectionWord := {sec}) (by decide +kernel)"])
            refs.append((g, template, m))
        lines.extend(["end Census.RegisterMarks.Quotients",""])
        (generated / f"{name}.lean").write_text("\n".join(lines))
    lines = [f"import RegisterQuotients.B{i:02}" for i in range((len(entries)+7)//8)]
    lines.extend(["", "namespace Census.RegisterMarks.Quotients",
                  "def dictionary : Fin 106 → (t : Fin 17) × (h : Graph) ×' Projection (library t) h"])
    for i, (g, t, m) in enumerate(refs):
        lines.append(f"  | ⟨{i},_⟩ => ⟨{t},{g},{m}⟩")
    lines.extend(["  | ⟨n+106,hn⟩ => False.elim (by omega)", "#print axioms dictionary",
                  "end Census.RegisterMarks.Quotients", ""])
    (HERE / "RegisterQuotientDictionary.lean").write_text("\n".join(lines))
    print("Generated 106 finite template projections")


if __name__ == "__main__":
    main()
