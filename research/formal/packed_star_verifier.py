"""Verify decoded support and gallery data against a developed rank residue.

This module does not use the producer's packing, support, or graph algorithms.
The reference geometry consists of primitive integral frames and prototype
columns; it can be reconstructed before loading an exported packet.
"""
from itertools import accumulate


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def lanes(integer, width, count):
    require(type(integer) is int and 0 <= integer < 1 << (width * count), "lane overflow")
    return [(integer >> (width * k)) % (1 << width) for k in range(count)]


def unzig(n):
    require(type(n) is int and n >= 0, "invalid signed integer")
    return -(n // 2) - 1 if n % 2 else n // 2


def column(n):
    return tuple(unzig(x) for x in lanes(n, 72, 4))


def pairing(row, col):
    return sum(x * y for x, y in zip(row, col, strict=True))


def validate(component, prototypes, packet):
    offsets, lasts, points, indices, scales, weights, peaks, anchors, words, edges = packet
    n = len(component.rows)
    k = component.omitted
    require(len(lasts) == 4 and all(0 <= v < 1023 for v in lasts), "corner pool dimensions")
    sizes = [v + 1 for v in lasts]
    boundaries = list(accumulate(sizes, initial=0))
    require(list(offsets) == boundaries[:-1] and len(points) == len(peaks) == boundaries[-1],
            "corner pool layout")
    require(all(len(t) == n for t in (indices, scales, weights, edges)), "row count")
    require(len(words) == 16*n, "word table length")
    pool = [column(v) for v in points]
    maxima = list(map(unzig, peaks))
    ids = [lanes(v, 10, 4) for v in indices]
    table = [lanes(v, 10, 4) for v in edges]
    for i, row in enumerate(component.rows):
        require(table[i] == list(row.next), "transition differs from full frame graph")
        require(ids[i][k] == ids[0][k], "apex moves")
        scale = lanes(scales[i], 24, 4)
        score = column(weights[i])
        for r in range(4):
            t = ids[i][r]
            require(t < sizes[r] and scale[r] > 0, "invalid physical corner index or scale")
            point = pool[offsets[r] + t]
            require(point[3] > 0 and point == row.corners[r], "wrong physical point")
            physical = [pairing(line, prototypes[row.state][r]) for line in row.frame]
            require(physical == [scale[r]*v for v in point], "wrong lifted homogeneous column")
            for p in range(sizes[r]):
                pos = offsets[r] + p
                diff = maxima[pos] - pairing(score, pool[pos])
                require(diff == 0 if p == t else diff > 0, "support witness failed")
            if r != k:
                require(all((ids[i][j] == ids[table[i][r]][j]) == (j != r) for j in range(4)),
                        "incorrect shared panel")
    owner = {a >> 10: a % 1024 for a in anchors}
    require(len(owner) == len(anchors), "duplicate forest key")
    seen = set()
    for i in range(n):
        for mask in range(16):
            if not mask >> k & 1:
                continue
            key = sum((v + 1) << (10*r) for r, v in enumerate(ids[i]) if mask >> r & 1)
            seen.add(key)
            x = i
            word = words[16*i + mask]
            require(type(word) is int and 1 <= word < 2**129, "invalid gallery word")
            while word > 1:
                word, r = divmod(word, 4)
                require(not (mask >> r & 1), "gallery crosses the fixed face")
                x = table[x][r]
            require(word == 1 and owner.get(key) == x, "gallery ends at incorrect flag")
    require(set(owner) == seen, "unused forest key")
