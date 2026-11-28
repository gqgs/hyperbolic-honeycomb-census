"""Split three opposite-cap searches at a row boundary. Lean verifies every prefix."""

import ast
import re

from generate import HERE


def selections(rows, chosen):
    if not rows:
        return [chosen]
    row, *rest = rows
    if set(row).intersection(chosen):
        return selections(rest, chosen)
    return [out for i in row for out in selections(rest, [i, *chosen])]


def literal(items):
    return str(items).replace(" ", "")


def emit():
    dest = HERE / "NegativeCases"
    dest.mkdir(exist_ok=True)
    data = (HERE / "Tables.lean").read_text().splitlines()
    for j in (4, 5, 6):
        problem = f"p3_{j}"
        line = next(s for s in data if s.startswith(f"def {problem} :"))
        rows = ast.literal_eval(re.search(r"\],(\[\[.*\]\])⟩$", line)[1])
        split = next(
            k
            for k in range(len(rows) + 1)
            if max(len(selections(rows[k:], v)) for v in selections(rows[:k], []))
            <= 130
        )
        before, after = rows[:split], rows[split:]
        prefixes = selections(before, [])
        header = "import NegativeSearch\nimport Tables\n"
        options = "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace Census\n"
        imports = []
        for start in range(0, len(prefixes), 4):
            mod = f"G{j}P{start // 4:03d}"
            imports.append("import NegativeCases." + mod)
            text = header + options
            for i in range(start, min(start + 4, len(prefixes))):
                text += (
                    f"theorem neg{j}_{i} : rejects {problem} {literal(after)} "
                    f"{literal(prefixes[i])} = true := by decide +kernel\n"
                )
            (dest / (mod + ".lean")).write_text(text + "end Census\n")
        text = "\n".join(imports) + "\n" + options
        text += f"theorem oppositeSubgroup{j} : (fullSolutions {problem}).length = 0 := by\n"
        text += f"  apply noSolutions_of_rejects\n  change rejects {problem} ({literal(before)} ++ {literal(after)}) [] = true\n"
        text += "  apply (rejects_prefix _ _ _ _).mpr\n  intro v hv\n"
        text += f"  have enum : selections {literal(before)} [] = {literal(prefixes)} := by decide +kernel\n"
        text += "  rw [enum] at hv\n  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv\n"
        text += "  rcases hv with " + " | ".join(["rfl"] * len(prefixes)) + "\n"
        text += "".join(f"  · exact neg{j}_{i}\n" for i in range(len(prefixes)))
        (dest / f"Case{j}.lean").write_text(
            text + f"#print axioms oppositeSubgroup{j}\nend Census\n"
        )


if __name__ == "__main__":
    emit()
