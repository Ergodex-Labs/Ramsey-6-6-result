"""A second derivation of every headline equality and coordinate bound. Enumerate roots
and their exterior motifs directly in each top-order graph, including its color
reverse for the folded model. Compare as a multiset, without relying on row labels.
"""

import gzip
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import json



def inside_edges(adj, mask):
    return sum((row & mask).bit_count() for i, row in enumerate(adj) if mask & (1 << i)) // 2


size_of = {"count": 0, "edges": 2, "red3": 3, "blue3": 3, "wedges": 3}
channels = {
    "v+": (1, {"count": "nd", "edges": "Tp", "red3": "vK_p", "blue3": "vI_p", "wedges": "vW_p"}),
    "v-": (1, {"edges": "Tm", "red3": "vK_m", "blue3": "vI_m", "wedges": "vW_m"}),
}
for ch in ("ep", "em", "mpr", "mpb", "tp", "tm"):
    k = 3 if ch in ("tp", "tm") else 2
    names = {"count": "m_" + ch, "edges": "U_" + ch}
    if k == 2:
        names.update(red3="pK_" + ch, blue3="pI_" + ch, wedges="pW_" + ch)
    channels[ch] = k, names


def regions(adj):
    full = (1 << len(adj)) - 1
    blue = [full ^ mask ^ (1 << v) for v, mask in enumerate(adj)]
    for v in range(len(adj)):
        yield "v+", adj[v]
        yield "v-", blue[v]
    for i, j in combinations(range(len(adj)), 2):
        red = (adj[i] >> j) & 1
        yield ("ep", adj[i] & adj[j]) if red else ("em", blue[i] & blue[j])
        ch = "mpr" if red else "mpb"
        yield ch, adj[i] & blue[j]
        yield ch, adj[j] & blue[i]
    for i, j, h in combinations(range(len(adj)), 3):
        e = ((adj[i] >> j) & 1) + ((adj[j] >> h) & 1) + ((adj[h] >> i) & 1)
        if e == 3:
            yield "tp", adj[i] & adj[j] & adj[h]
        if e == 0:
            yield "tm", blue[i] & blue[j] & blue[h]


def motifs(adj, mask):
    vertices = [i for i in range(len(adj)) if mask & (1 << i)]
    red = blue = wedges = 0
    for i, j, h in combinations(vertices, 3):
        e = ((adj[i] >> j) & 1) + ((adj[j] >> h) & 1) + ((adj[h] >> i) & 1)
        red += e == 3
        blue += e == 0
        wedges += comb(e, 2)
    return {"count": 1, "edges": inside_edges(adj, mask), "red3": red, "blue3": blue, "wedges": wedges}


def moments(top):
    m = len(top[0])
    result = defaultdict(lambda: [0] * len(top))
    for h, adj in enumerate(top):
        cache = {}
        for ch, mask in regions(adj):
            if mask not in cache:
                cache[mask] = motifs(adj, mask)
            size = mask.bit_count()
            k, names = channels[ch]
            for motif, group in names.items():
                j = size_of[motif]
                count = cache[mask][motif]
                for a in range(m - k - j + 1):
                    result[group, a][h] += count * (comb(size - j, a) if size >= j else 0)
    return result


def neighborhood_bounds(s, t, ch):
    if ch in ("mpr", "mpb"):
        return s - 1, t - 1
    k, _ = channels[ch]
    return (s - k, t) if ch in ("v+", "ep", "tp") else (s, t - k)


def category_edges(root, c):
    files = list((root / "data" / "bdm").glob(f"r36_{c}.g6*"))
    assert len(files) == 1
    p = files[0]
    weights = bytes((i - 63).bit_count() if 63 <= i <= 126 else 0 for i in range(256))
    with (gzip.open(p, "rb") if p.suffix == ".gz" else p.open("rb")) as stream:
        return sorted({sum(line.rstrip(b"\r\n")[1:].translate(weights)) for line in stream})


def check(root, s, t, n, rows, rhs, lower, upper, bounds_ramsey, names=None, representatives=None):
    m = 8 if n == 144 else 7
    file = f"r{s}{t}_m8_loc_basis.json.gz" if m == 8 else f"r{s}{t}_m7_basis.json.gz"
    with gzip.open(root / "basis" / file, "rt") as f:
        all_graphs = json.load(f)["gq_m_masks"]
    def ramsey(a, b):
        return bounds_ramsey[tuple(sorted((a,b)))]
    if m == 8:
        assert representatives is not None and len(representatives) == 6090
        top = [all_graphs[i] for i in representatives]
        nd = 2 * ramsey(5,6) - n
        names = [f"x_{i}" for i in range(len(top))]
        for name in ("nd","Tp","Tm","vK_p","vI_p","vW_p","vK_m","vI_m","vW_m"):
            names.extend(f"{name}_{i}" for i in range(nd))
        for ch, (k, groups) in list(channels.items())[2:]:
            sizes = range(ramsey(*neighborhood_bounds(s,t,ch)))
            for name in groups.values():
                names.extend(f"{name}_{i}" for i in sizes)
    else:
        top = all_graphs
    ncol = len(names)
    index = {name: i for i, name in enumerate(names)}
    assert len(index) == ncol == len(lower) == len(upper)
    def key(row, b):
        return (tuple(sorted((i, x) for i, x in row.items() if x)), b)

    supplied = Counter(key(row, b) for row, b in zip(rows, rhs))
    checked = Counter()
    bounds = {}

    def consume(row, kind, b=0):
        k = key(row, b)
        assert supplied[k] > 0, (kind, list(k[0])[:8], b)
        supplied[k] -= 1
        checked[kind] += 1

    x = [index[f"x_{h}"] for h in range(len(top))]
    for i in x:
        bounds[i] = 1
    consume(dict.fromkeys(x, 1), "normalization", 1)
    by_motif = moments(top)
    if m == 8:
        full = (1 << m)-1
        blues = [[full ^ row ^ (1 << i) for i, row in enumerate(adj)] for adj in top]
        blue_counts = moments(blues)
        for motif_key in by_motif:
            by_motif[motif_key] = [Fraction(a+b, 2) for a,b in zip(by_motif[motif_key], blue_counts[motif_key])]
    degrees = list(range(n - ramsey(s, t - 1), ramsey(s - 1, t)))
    for ch, (k, groups) in channels.items():
        ns, nt = neighborhood_bounds(s, t, ch)
        if ch in ("v+", "v-"):
            sizes = degrees if ch == "v+" else [n - 1 - d for d in degrees]
        else:
            sizes = range(ramsey(ns, nt))
        oriented = 2 if ch in ("mpr", "mpb") else 1
        for motif, group in groups.items():
            j = size_of[motif]
            columns = [index[f"{group}_{i}"] for i in range(len(sizes))]
            for c in columns:
                bounds[c] = oriented * comb(k+j, k) * (3 if motif == "wedges" else 1)
            for a in range(m - k - j + 1):
                q = k + j + a
                row = {c: Fraction(comb(n,k+j) * comb(size-j,a), comb(n,q))
                       for c, size in zip(columns, sizes) if size >= j}
                row.update({c: -Fraction(count, comb(m,q)) for c, count in zip(x, by_motif[group,a]) if count})
                consume(row, "count by roots and by support")

        if "wedges" not in groups:
            continue
        for i, size in enumerate(sizes):
            group_names = dict(groups)
            group_names.setdefault("count", "nd")
            ids = {k0: index[f"{name}_{i}"] for k0, name in group_names.items()}
            if size < 3:
                for motif in ("red3", "blue3", "wedges"):
                    consume({ids[motif]: 1}, "too few vertices for a triple")
                continue
            # On a triple with e red edges, the number of red wedges is
            # C(e,2) = 1[e=3] + 1[e=0] + e - 1 for e=0,1,2,3.
            count_norm = comb(n,k)
            e_norm = comb(n,k+2)
            tri_norm = comb(n,k+3)
            consume({ids["wedges"]: 1, ids["red3"]: -1, ids["blue3"]: -1,
                     ids["edges"]: -Fraction((size-2)*e_norm,tri_norm),
                     ids["count"]: Fraction(comb(size,3)*count_norm,tri_norm)},
                    "wedge identity")
            for forbidden, motif in ((ns,"red3"), (nt,"blue3")):
                if forbidden <= 3:
                    consume({ids[motif]: 1}, "forbidden triangle")
            if ch == "ep" and (ns, nt) == (3, 6):
                possible = category_edges(root, size)
                classes = [index[f"pw_ep_{i}_{j}"] for j in range(len(possible))]
                for c in classes:
                    bounds[c] = oriented
                row = dict.fromkeys(classes, 1)
                row[ids["count"]] = -1
                consume(row, "partition by edge count")
                row = {c: Fraction(e*count_norm, e_norm) for c,e in zip(classes, possible)}
                row[ids["edges"]] = -1
                consume(row, "edges in a partition")
    assert not +supplied, list((+supplied).elements())[:1]
    assert set(bounds) == set(range(ncol))
    for i, hi in bounds.items():
        assert lower[i] <= 0 and upper[i] >= hi, (names[i], hi)
    print(f"  [Direct count] ({s},{t}) n={n}: all {sum(checked.values())} counting equations and all {ncol:,} "
          f"coordinate intervals follow from counting. {dict(checked)}", flush=True)
