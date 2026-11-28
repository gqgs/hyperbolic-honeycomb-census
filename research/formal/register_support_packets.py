"""Check support-plane and contact-gallery certificates for every register template.

Default replay reads integer hints and uses only exact arithmetic. Optionally
rediscover the hints with SciPy. Their source is immaterial to verification.
"""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
import lzma
from pathlib import Path

from packed_star_verifier import validate
from generate import ROOT
from one_cap_bulk_packets import certificate
from one_cap_support import find
from register_residue_templates import all_problems, exact_gauges, geometric_templates, require

HERE = Path(__file__).resolve().parent
PACKET_SHA = "1bb6d1e9f5d297593ada04e3634cf06ec54ebe7355166717154b3b210a5d42e5"
ARCHIVE_SHA = "2b045a757e33ba747338136fc6e757aeedee83e9b1544bf6ca5ac7ab47226592"


def digest(values):
    return sha256(json.dumps(values, separators=(",", ":")).encode()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--find-hints", type=Path,
                        help="write candidate integer hints to this file, with optional SciPy")
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument("--export", type=Path, help="write all 17 packets to an XZ-compressed JSON file")
    choices.add_argument("--replay", type=Path, help="load and independently decode a previously exported file")
    parser.add_argument("--negative-controls", action="store_true", help="check four single-entry corruptions")
    args = parser.parse_args()
    if args.find_hints and args.replay:
        parser.error("--find-hints and --replay cannot be combined")
    if not __debug__:
        raise RuntimeError("Run without Python's -O switch so every arithmetic test executes")
    archive = lzma.decompress((ROOT / "paper/witnesses.txt.xz").read_bytes())
    require(sha256(archive).hexdigest() == ARCHIVE_SHA, "unexpected register")
    records = defaultdict(list)
    for row in archive.splitlines():
        family, subgroup, *choices = map(int, row.split())
        if subgroup == 0:
            records[family, subgroup].append(choices)
    hint_path = HERE / "register_support_heights.json"
    hints = {} if args.find_hints else json.loads(hint_path.read_text())
    packets = {}
    saved = json.loads(lzma.decompress(args.replay.read_bytes())) if args.replay else {}
    counts = Counter()
    systems = list(all_problems())
    corners, moves = exact_gauges(systems)

    def check(rank, code, component, prototypes):
        key = digest([rank, code])
        require(key not in packets, "duplicate template digest")
        if args.find_hints:
            suggested = find(component)
            require(suggested is not None, f"no support function found for {key}")
            hints[key] = suggested
        require(key in hints, f"missing hint for template {key}")
        payload = saved[key] if args.replay else certificate(component, hints[key], prototypes)
        validate(component, prototypes, payload)
        if args.negative_controls and not packets:
            for field, transform in ((4, lambda x: 0), (6, lambda x: x + 2),
                                     (8, lambda x: 0), (9, lambda x: x ^ 1)):
                bad = [list(xs) for xs in payload]
                pos = (1 << rank) if field == 8 else 0
                bad[field][pos] = transform(bad[field][pos])
                try:
                    validate(component, prototypes, bad)
                except ValueError:
                    continue
                raise ValueError(f"Checker accepted corrupted field {field}")
        packets[key] = digest(payload)
        if args.export:
            saved[key] = payload
        counts[rank] += len(component.rows)
        # The opposite corner changes at each allowed edge. Together with the
        # checked per-corner score maxima this is the finite ScoreCover test.
        for row in component.rows:
            for r, other in enumerate(row.next):
                if r != rank:
                    peer = component.rows[other]
                    require(all((row.corners[t] == peer.corners[t]) == (t != r)
                                for t in range(4)), "adjacent score witnesses share wrong ranks")

    rooted, templates = geometric_templates(systems, records, corners, moves, visit=check)
    require(set(hints) == set(packets), "extra template in hint bundle")
    require([len(group) for group in templates] == [5, 5, 4, 3], "unexpected template set")
    if args.replay:
        require(set(saved) == set(packets), "unexpected exported template")
    if args.export:
        args.export.write_bytes(lzma.compress(json.dumps(saved, sort_keys=True, separators=(",", ":")).encode()))
    if args.find_hints:
        args.find_hints.write_text(json.dumps(hints, sort_keys=True, separators=(",", ":")) + "\n")
    print("Certified templates by omitted rank", [len(group) for group in templates])
    print("Rooted graph codes", [len(group) for group in rooted])
    print("Rows in the 17 complete physical templates", [counts[k] for k in range(4)])
    checksum = digest(sorted(packets.items()))
    if not args.find_hints:
        require(checksum == PACKET_SHA, "unexpected packet digest")
    print("SHA-256 of ordered template and packet digest pairs", checksum)


if __name__ == "__main__":
    main()
