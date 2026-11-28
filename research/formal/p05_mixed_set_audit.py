"""Independent set-valued replay of the one-cap mixed fiber certificate.

This optional audit reads the signed packet directly. It reuses the original
option table and geometric generator permutations, and does not use the Lean
emitter, cofactor constructor, search tree, or implication decoder.
"""
from p05_mixed_replay import load_packet
from p05_wide_symmetry import permutations
from three_cap_positive import table_data


def members(mask):
    result = set()
    while mask:
        bit = mask & -mask
        result.add(bit.bit_length() - 1)
        mask -= bit
    return frozenset(result)


def lane(word, flag):
    return word // 512**flag % 512


def audit():
    if not __debug__:
        raise RuntimeError("the independent set audit requires enabled assertions")
    packet, learned = load_packet()
    n, rank_one, _, _, _, orders, rows, options = table_data("p0_5")
    end_chart = {}
    for i, (domain, value) in enumerate(options):
        for x in members(domain):
            pair = x, lane(rank_one, lane(value, x))
            assert pair not in end_chart
            end_chart[pair] = i

    keys = [members(int(word, 16)) for word in packet["keys"]]
    key_set = set(keys)
    assert len(key_set) == len(keys) == 13840
    row_sets = list(map(frozenset, rows))
    assert all(all(key & row for row in row_sets) for key in keys)
    seed = set(packet["seed"])
    actions = {g: p for g, _, p in permutations(0, 5, [1, 2])}
    for permutation in actions.values():
        assert {permutation[i] for i in seed} == seed
        assert {frozenset(permutation[i] for i in key) for key in keys} == key_set

    def image(g, i):
        for letter in packet["words"][g]:
            i = actions[letter][i]
        return i

    def original(kind, hint, clause):
        negative = [v//2 for v in clause if v % 2 == 0]
        if kind == "row":
            return all(2*j+1 in clause for j in rows[hint])
        if kind == "clash":
            i, j = negative
            return i != j and bool(options[i][0] & options[j][0])
        if kind == "canon":
            g, a, q, v, t = hint
            b = image(g, q)
            if set(clause) != {2*i for i in (a, q, v, t) if i >= 0}:
                return False
            if a not in rows[7] or b not in rows[7]:
                return False
            if v < 0:
                return a < b
            w = image(g, t)
            return a == b and v in rows[1] and w in rows[1] and v < w
        if kind != "path":
            raise ValueError(kind)
        start = hint
        x = start
        length = lane(orders, start) - 1
        for _ in range(length):
            i = next(i for i in negative if options[i][0] >> x & 1)
            x = lane(rank_one, lane(options[i][1], x))
        chart = end_chart.get((x, start))
        assert 0 <= start < n and 0 <= x < n and length >= 0
        return (chart is None or 2*chart+1 in clause or
                any(j != chart and options[j][0] & options[chart][0] for j in negative))

    facts = []
    for kind, hint, clause in packet["facts"]:
        assert original(kind, hint, clause), (kind, hint, clause)
        facts.append(frozenset(clause))

    def source(reference):
        kind, i = reference
        if kind == 0:
            return facts[i]
        if kind == 1:
            return frozenset(2*j for j in keys[i])
        assert kind == 2 and i in seed
        return frozenset([2*i+1])

    fixed_false = set()
    for u, reference in packet["units"]:
        assert source(reference) - fixed_false == {u}
        fixed_false.add(u ^ 1)
    clauses = []
    for reference, clause in packet["inputs"]:
        assert source(reference) <= set(clause) | fixed_false
        clauses.append(frozenset(clause))

    for clause, units, conflict in learned:
        false = set(clause)
        for ref, unit in units:
            assert 0 <= ref < len(clauses) and clauses[ref] - {unit} <= false
            false.add(unit ^ 1)
        assert 0 <= conflict < len(clauses) and clauses[conflict] <= false
        clauses.append(frozenset(clause))
    assert clauses[-1] == frozenset()
    print(f"Verified {len(keys)} keys, {len(facts)} facts, {len(packet['inputs'])} inputs, "
          f"{len(learned)} learned clauses and {sum(1+len(us) for _,us,_ in learned)} antecedents.")


if __name__ == "__main__":
    audit()
