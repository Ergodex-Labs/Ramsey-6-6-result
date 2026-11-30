"""Referee check of 28 order-eight square contractions by subset inclusion-exclusion.

For a rooted eight-vertex pattern, restrict it to the root and every subset
of its exterior vertices. Evaluate the literal weighted quadratic form there.
Inverting the subset sums recovers contributions by their distinct supports.
The comparison precedes complement folding and uses all 12,170 patterns.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import lru_cache
import gzip
from itertools import combinations, permutations, product
import json
from math import comb, lcm, prod
from pathlib import Path
import sys

sys.dont_write_bytecode = True
if not __debug__:
    raise SystemExit("Enable Python assertions.")

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "lib"))
import r66_m8_comp_audit as model


def read(path):
    with gzip.open(ROOT / path, "rt") as stream:
        return json.load(stream)


def triangle_or_edge_classes(graph, k):
    roots = combinations(range(8), 3) if k == 3 else permutations(range(8), 2)
    for vertices in roots:
        if any(not ((graph[i] >> j) & 1) for i, j in combinations(vertices, 2)):
            continue
        counts = [0] * 4
        for w in range(8):
            if w not in vertices:
                bits = [(graph[v] >> w) & 1 for v in vertices]
                i = 3 - sum(bits) if k == 3 else 2 * bits[0] + bits[1]
                counts[i] += 1
        yield counts


def polynomial(name, counts):
    shift = int(name.rsplit("_", 1)[1])
    if "K3" in name:
        x = counts[0 if "_s3_" in name else 3]
        cap = 17 - counts[0]
    else:
        x = counts[3 if "_cpp_" in name else 0]
        cap = (40 - counts[3]) * (45 - counts[2])
    return cap * (x - shift) * (x - shift - 1)


def shell_weight(spec, counts):
    def linear(terms):
        return sum(counts[i] * a for i, a in terms)
    if spec["wtype"] == "lin":
        return spec["c0"] + linear(spec["w1"])
    return (spec["c0_1"] + linear(spec["w1"])) * (spec["c0_2"] + linear(spec["w2"]))


def expand_family(task):
    family, blocks, top = task
    k = blocks[0]["spec"].get("k", 3 if family == "K_poly_4x4_K3" else 2)
    discrete = family.startswith("K_poly")
    anti = blocks[0]["kind"] == "anticolor_shell_zero_axiom"
    if discrete:
        def exterior_counts(graph):
            return triangle_or_edge_classes(graph, k)
    else:
        # Share the definition of the rooted shells, and check the algebra
        # computing every overlap coefficient by a different method.
        iterator = model._iter_anticolor_cnts if anti else model._iter_near_clique_cnts
        def exterior_counts(graph):
            return iterator(graph, 8, family)
    census = [Counter(tuple(c) for c in exterior_counts(graph)) for graph in top]

    # A fixed r-set is counted in C(8-r,q-r) q-sets. Invert subset inclusion
    # and use the finite-n lifting factor from equation (2) of the paper.
    weights = [sum((-1)**(q-r) * comb(8-r, q-r) *
                   Fraction(comb(144, q), comb(8, q) * comb(144, 8))
                   for q in range(r, 9)) for r in range(9)]
    scale = lcm(*(v.denominator for v in weights))
    lift = [int(scale * v) for v in weights]
    plain_orbits = list(range(len(top))), [1] * len(top)
    for block in blocks:
        spec, name, dim = block["spec"], block["name"], block["dim"]
        packed = block["Z"]
        assert [len(row) for row in packed] == list(range(dim, 0, -1))
        Z = [[Fraction(packed[min(i,j)][abs(i-j)]) for j in range(dim)] for i in range(dim)]
        D = lcm(*(a.denominator for row in Z for a in row))
        A = [[int(D * a) for a in row] for row in Z]
        if family == "K4_16_s4":
            maps = [[sum(((i >> p[j]) & 1) << j for j in range(4)) for i in range(16)]
                    for p in permutations(range(4))]
            A = [[sum(A[p[i]][p[j]] for p in maps) for j in range(16)] for i in range(16)]

        @lru_cache(None)
        def contribution(c):
            occupied = [i for i in range(dim) if c[i]]
            x = [0] * dim
            total = 0
            for sub in product(*(range(c[i] + 1) for i in occupied)):
                for i, v in zip(occupied, sub):
                    x[i] = v
                copies = prod(comb(c[i], x[i]) for i in occupied)
                quadratic = sum(A[i][j] * x[i] * x[j] for i in occupied for j in occupied)
                w = polynomial(name, x) if discrete else shell_weight(spec, x)
                total += lift[k + sum(sub)] * copies * w * quadratic
            return total

        direct = [Fraction(sum(n * contribution(c) for c, n in classes.items()), D * scale)
                  for classes in census]
        if discrete:
            # For this comparison of coefficients only, the order-81 premise is
            # the same one derived by the main verifier before order 144.
            bounds = {(3, 6): 18, (4, 6): 41, (5, 5): 46, (6, 5): 81}
            actual = model._contract_q8_and_z2(144, top, *plain_orbits, spec, Z, bounds, {})
        else:
            actual = model._contract_zero_axiom_shell(144, top, *plain_orbits, spec, Z, anti)
        assert direct == actual, f"Different graph coefficient in {name}"
    return len(blocks)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workers", type=int, default=4)
    args = ap.parse_args()
    if args.workers < 1:
        ap.error("--workers must be positive")
    top = read("basis/r66_m8_loc_basis.json.gz")["gq_m_masks"]
    blocks = read("certs/headline/r66_n144_comp_m8_infeas.compact.json.gz")["Z_blocks"]
    groups = {}
    for block in blocks:
        spec = block.get("spec", {})
        group = spec.get("family")
        if group == "K_poly_4x4":
            group += "_" + spec["anc"]
        elif block["kind"] not in ("near_clique_zero_axiom", "anticolor_shell_zero_axiom"):
            continue
        groups.setdefault(group, []).append(block)
    assert len(top) == 12170 and sum(map(len, groups.values())) == 28
    tasks = [(group, items, top) for group, items in groups.items()]
    with ProcessPoolExecutor(min(args.workers, len(tasks))) as pool:
        count = sum(pool.map(expand_family, tasks))
    print(f"Subset inversion agrees on all {len(top)*count:,} coefficients of {count} square blocks.")


if __name__ == "__main__":
    main()
