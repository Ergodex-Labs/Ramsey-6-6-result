"""Published starting numbers and their independent cross-check against the raw data."""

import gzip
import json
from itertools import combinations
from math import comb
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
PUBLISHED = {(2, t): t for t in range(2, 7)}
PUBLISHED.update({
    (3, 3): 6, (3, 4): 9, (3, 5): 14, (3, 6): 18,
    (4, 4): 18, (4, 5): 25, (4, 6): 41, (5, 5): 46,
})
# Angeltveit and McKay, Appendix A, Table 1. Include order zero.
R45_MIN = (0, 0, 0, 0, 0, 1, 2, 3, 4, 6, 8, 10, 12,
           17, 22, 27, 32, 41, 50, 57, 68, 77, 88, 101, 116)
R45_MAX = (0, 0, 1, 3, 5, 8, 12, 16, 21, 27, 33, 40, 48,
           53, 60, 66, 72, 79, 85, 92, 100, 107, 114, 122, 132)
SIXBIT_COUNTS = bytes((c - 63).bit_count() if 63 <= c <= 126 else 0
                      for c in range(256))


def tiny_range(s, t, n):
    edges = list(combinations(range(n), 2))
    def clique_masks(k):
        return [sum(1 << i for i, (u, v) in enumerate(edges) if u in group and v in group)
                for group in combinations(range(n), k)]
    red, blue = clique_masks(s), clique_masks(t)
    counts = [g.bit_count() for g in range(1 << len(edges))
              if not any((g & c) == c for c in red) and all(g & c for c in blue)]
    return min(counts), max(counts)


def catalog_range(s, t, n):
    files = list((ROOT / "data" / "bdm").glob(f"r{s}{t}_{n}.g6*"))
    assert len(files) == 1, (s, t, n, files)
    path = files[0]
    counts = set()
    with (gzip.open(path, "rb") if path.suffix == ".gz" else path.open("rb")) as stream:
        for line in stream:
            data = line.rstrip(b"\r\n")
            assert len(data) == 1 + (comb(n, 2) + 5) // 6 and data[0] == 63 + n
            counts.add(sum(data[1:].translate(SIXBIT_COUNTS)))
    return min(counts), max(counts)


def published_base(path):
    data = json.loads(path.read_text())
    recorded = {tuple(map(int, key.split(","))): row["upper"]
                for key, row in data["ramsey_upper"].items()}
    assert recorded == {p: b for p, b in PUBLISHED.items() if p != (4, 6)}
    bounds = {orientation: upper for pair, upper in PUBLISHED.items()
              for orientation in (pair, pair[::-1])}
    ranges = {}
    checked = 0
    expected_pairs = set(PUBLISHED) - {(4, 6), (5, 5)}
    assert set(data["edge_bounds"]) == {f"{s},{t}" for s, t in expected_pairs}
    for pair_name, rows in data["edge_bounds"].items():
        s, t = map(int, pair_name.split(","))
        assert (s, t) in PUBLISHED and s <= t
        assert set(map(int, rows)) == set(range(PUBLISHED[s, t]))
        for order, row in rows.items():
            n = int(order)
            if s == 2:
                lo = hi = 0
            elif (s, t) == (4, 5):
                lo, hi = R45_MIN[n], R45_MAX[n]
            elif n <= 3 or (s, t) == (3, 3):
                lo, hi = tiny_range(s, t, n)
            else:
                lo, hi = catalog_range(s, t, n)
            lower, upper = row["e"], row["E"]
            assert lower <= lo <= hi <= upper, (s, t, n, lo, hi, lower, upper)
            if row["exact"]:
                assert (lower, upper) == (lo, hi), f"Inexact starting edge range marked exact: {(s, t, n)}"
            ranges.setdefault((s, t), {})[n] = (lower, upper)
            if s != t:
                ranges.setdefault((t, s), {})[n] = (comb(n, 2)-upper, comb(n, 2)-lower)
            checked += 1
    assert checked == sum(PUBLISHED[pair] for pair in expected_pairs)
    print(f"Checked all {checked} starting edge intervals. Starting Ramsey upper bounds: {PUBLISHED}",
          flush=True)
    return bounds, ranges
