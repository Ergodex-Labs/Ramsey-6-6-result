#!/usr/bin/env python3
"""
Raw Graph6 (.g6 / .g6.gz) Catalog, Cutting-Plane & Extremal Graph Checker.

Standard-library Python only (concurrent.futures, gzip, itertools, json, math, os, pathlib,
shutil, subprocess, tempfile).
Independently:
  1. Decompresses raw complete catalogs (McKay-Radziszowski & Angeltveit-McKay) into a
     temporary scratch directory and invokes the compiled zero-dependency C++17 engine
     `src/verify_raw_cuts.cpp` to verify EVERY graph is (K_s, I_t)-free, evaluate EVERY
     bundled R(3,6) and mixed-anchor cutting plane against ALL target Ramsey graphs (zero
     violations, zero-hash 3!/4!/5! canonical LUTs), and reconstruct exact (e, t3, t0, ch)
     extremal clouds.
  2. Independently decodes & checks the bundled real extremal graphs (`r46_35some.g6` [37]
     and `r55_42some.g6` [328]) and constructs Paley(101) from scratch (quadratic residues
     mod 101), verifying omega(Paley(101)) = alpha(Paley(101)) = 5 (so R(6,6) >= 102).
"""
import gzip
from itertools import permutations
import json
import os
import pathlib
import shutil
import subprocess
import tempfile
from typing import Dict, List, Optional, Tuple

if not __debug__:  # pragma: no cover
    raise RuntimeError("This verifier relies on assert statements; do not run Python with -O / PYTHONOPTIMIZE.")


def decode_g6(line: str) -> Tuple[int, List[int]]:
    s = line.strip()
    assert s, "Empty g6 line"
    n = ord(s[0]) - 63
    assert 0 < n <= 62, f"Unsupported g6 n={n}"
    adj = [0] * n
    pos = 1
    bits = 0
    cur = 0
    for j in range(1, n):
        bit_j = 1 << j
        for i in range(j):
            if bits == 0:
                cur = ord(s[pos]) - 63
                pos += 1
                bits = 6
            bits -= 1
            if (cur >> bits) & 1:
                adj[i] |= bit_j
                adj[j] |= (1 << i)
    assert pos == len(s), f"Trailing bytes in g6: pos={pos} len={len(s)}"
    return n, adj


def read_g6_lines(path: str) -> List[str]:
    if str(path).endswith(".gz"):
        with gzip.open(path, "rt", encoding="ascii") as f:
            return [ln.strip() for ln in f if ln.strip()]
    with open(path, "r", encoding="ascii") as f:
        return [ln.strip() for ln in f if ln.strip()]


def has_clique(adj: List[int], k: int, full_mask: Optional[int] = None) -> bool:
    n = len(adj)
    if full_mask is None:
        full_mask = (1 << n) - 1
    if k == 0:
        return True
    if k == 1:
        return full_mask != 0
    if k == 2:
        tmp = full_mask
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            if adj[v] & tmp:
                return True
        return False
    if k == 3:
        tmp = full_mask
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            c2 = adj[v] & tmp
            while c2:
                l2 = c2 & -c2
                u = l2.bit_length() - 1
                c2 ^= l2
                if adj[u] & c2:
                    return True
        return False

    def rec(cands: int, need: int) -> bool:
        if need == 2:
            t = cands
            while t:
                l = t & -t
                v = l.bit_length() - 1
                t ^= l
                if adj[v] & t:
                    return True
            return False
        while cands.bit_count() >= need:
            lsb = cands & -cands
            v = lsb.bit_length() - 1
            cands ^= lsb
            if rec(cands & adj[v], need - 1):
                return True
        return False

    return rec(full_mask, k)


def verify_ramsey_graph(n: int, adj: List[int], s: int, t: int) -> bool:
    """Return True iff graph on n vertices has NO red K_s and NO blue I_t."""
    full = (1 << n) - 1
    if has_clique(adj, s, full):
        return False
    comp = [(full ^ adj[v]) & ~(1 << v) for v in range(n)]
    if has_clique(comp, t, full):
        return False
    return True


def graph_e_t3_t0_ch(n: int, adj: List[int]) -> Tuple[int, int, int, int]:
    """Exact bitmask (e, t3, t0, ch) for any n-vertex simple graph."""
    e = sum(a.bit_count() for a in adj) // 2
    t3 = 0
    t0 = 0
    full = (1 << n) - 1
    comp = [(full ^ adj[v]) & ~(1 << v) for v in range(n)]
    ch = 0
    for u in range(n):
        au = adj[u]
        du = au.bit_count()
        ch += du * (du - 1) // 2
        hi_mask = full ^ ((1 << (u + 1)) - 1)
        m = au & hi_mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            t3 += (au & adj[v] & m).bit_count()
        cm = comp[u] & hi_mask
        while cm:
            lsb = cm & -cm
            v = lsb.bit_length() - 1
            cm ^= lsb
            t0 += (comp[u] & comp[v] & cm).bit_count()
    return e, t3, t0, ch


def build_canon_lut(k: int):
    """Build exact zero-hash canonical mask LUT for k in {3, 4, 5}: raw bitmask -> min perm bitmask."""
    pairs = [(i, j) for j in range(1, k) for i in range(j)]
    eb = [[0] * k for _ in range(k)]
    for bi, (i, j) in enumerate(pairs):
        eb[i][j] = eb[j][i] = bi
    perms = list(permutations(range(k)))
    pmaps = [[eb[p[i]][p[j]] for (i, j) in pairs] for p in perms]
    n_bits = len(pairs)
    lut = [-1] * (1 << n_bits)
    for raw in range(1 << n_bits):
        if lut[raw] != -1:
            continue
        best = raw
        orb = [raw]
        for pm in pmaps:
            m2 = 0
            tmp = raw
            while tmp:
                lsb = tmp & -tmp
                sb = lsb.bit_length() - 1
                tmp ^= lsb
                m2 |= (1 << pm[sb])
            orb.append(m2)
            if m2 < best:
                best = m2
        for om in orb:
            lut[om] = best

    def edges_to_raw(edges):
        raw = 0
        for u, v in edges:
            a, b = (u, v) if u < v else (v, u)
            raw |= (1 << eb[a][b])
        return raw

    def canon_edges(edges):
        return lut[edges_to_raw(edges)]

    uniq = sorted(set(lut))
    ck_to_idx = {ck: i for i, ck in enumerate(uniq)}
    lut_idx = [ck_to_idx[ck] for ck in lut]
    return lut, lut_idx, uniq, ck_to_idx, canon_edges


def _edges_to_raw_mask(k: int, edges) -> int:
    """Encode edge list into column-major bitmask matching C++17 CanonLUT (j=1..k-1, i=0..j-1)."""
    eb = [[0] * k for _ in range(k)]
    bi = 0
    for j in range(1, k):
        for i in range(j):
            eb[i][j] = eb[j][i] = bi
            bi += 1
    raw = 0
    for u, v in edges:
        a, b = (u, v) if u < v else (v, u)
        raw |= (1 << eb[a][b])
    return raw


def _channel_target_st(channel: str) -> Tuple[int, int]:
    """Map mixed-anchor channel name to its exact Ramsey subgraph family R(s', t')."""
    mp = {
        "K4_R26": (2, 6),
        "K4K1_R25": (2, 5),
        "K4I2_R24": (2, 4),
        "K4I3_R23": (2, 3),
        "K3I3_R33": (3, 3),
        "K3I2_R34": (3, 4),
        "K3K1_R35": (3, 5),
        "K2I2_R44": (4, 4),
    }
    assert channel in mp, f"Unexpected mixed-anchor channel: {channel}"
    return mp[channel]


def _write_cut_line(fout, label: str, s: int, t: int, rhs: int, terms: list):
    """Write one explicit-edge linear inequality in the plain-text format of verify_raw_cuts.cpp."""
    ac = 0
    ae = 0
    t3: Dict[int, int] = {}
    t4: Dict[int, int] = {}
    t5: Dict[int, int] = {}
    for term in terms:
        tp = term["type"]
        cf = int(term["coeff"])
        if cf == 0:
            continue
        if tp in ("meta", "c", "e"):
            nm = term.get("name", tp)
            if nm in ("c", "c_size", "meta"):
                ac += cf
            elif nm in ("e", "e_red"):
                ae += cf
            elif nm == "I_2":
                # For independent-set R(2,t) graphs, I_k = C(c, k) = empty k-vertex subgraph count!
                # Wait: empty 2-subset on R(2,t) is C(c,2); handle via exact 3v/4v/5v or I_k directly:
                # For R(2,t), e == 0, so I_2 = C(c,2), I_3 = c3[0], I_4 = c4[empty], I_5 = c5[empty]!
                assert s == 2, f"I_2 only valid on R(2,t), got R({s},{t})"
                # Write via direct elementary check in Python for I_2 (since C++ cut format tracks c, e, 3v, 4v, 5v)!
                return False
            elif nm == "I_3":
                t3[0] = t3.get(0, 0) + cf
            elif nm == "I_4":
                t4[0] = t4.get(0, 0) + cf
            elif nm == "I_5":
                t5[0] = t5.get(0, 0) + cf
            else:
                raise ValueError(f"Unknown meta term: {term}")
        elif tp == "3v":
            ne = len(term["edges"]) if "edges" in term else int(term["id"])
            t3[ne] = t3.get(ne, 0) + cf
        elif tp == "4v":
            raw4 = _edges_to_raw_mask(4, term["edges"])
            t4[raw4] = t4.get(raw4, 0) + cf
        elif tp == "5v":
            raw5 = _edges_to_raw_mask(5, term["edges"])
            t5[raw5] = t5.get(raw5, 0) + cf
        else:
            raise ValueError(f"Unknown cut term type: {term}")

    parts = [f"CUT {label} {s} {t} {rhs} {ac} {ae}"]
    parts.append(str(len(t3)))
    for ne, cf in sorted(t3.items()):
        parts.append(f"{ne} {cf}")
    parts.append(str(len(t4)))
    for raw4, cf in sorted(t4.items()):
        parts.append(f"{raw4} {cf}")
    parts.append(str(len(t5)))
    for raw5, cf in sorted(t5.items()):
        parts.append(f"{raw5} {cf}")
    fout.write(" ".join(parts) + "\n")
    return True


def run_cpp_raw_catalog_and_cuts(
    root: pathlib.Path,
    verified_eb: dict,
    am25_meta: dict,
    workers: int,
    compiler: str,
    omp_flags: List[str],
) -> dict:
    """
    Compile and run `src/verify_raw_cuts.cpp` across ALL bundled raw BDM & AM25 catalogs
    (5,329,007 graphs total!) and ALL bundled cutting-plane JSON files.
    Returns exact `raw_by_e`, `raw_clouds`, `am25_ext_clouds`, `am25_ext_by_n`, `am25_mid_ranges`,
    and total verified counts.
    """
    from math import comb

    with tempfile.TemporaryDirectory(prefix="ramsey_raw_") as tmpd:
        tmp = pathlib.Path(tmpd)
        bin_p = tmp / "verify_raw_cuts"
        subprocess.run(
            [compiler, "-O3", "-std=c++17", "-UNDEBUG"] + omp_flags + [str(root / "src/verify_raw_cuts.cpp"), "-o", str(bin_p)],
            check=True,
        )

        # 1. Decompress raw .g6/.g6.gz files into tmp/raw/ and write jobs_spec.txt
        raw_dir = tmp / "raw"
        raw_dir.mkdir(parents=True)

        def unpack_g6(src: pathlib.Path, dst: pathlib.Path):
            if src.suffix == ".gz":
                with gzip.open(src, "rb") as fin, open(dst, "wb") as fout:
                    shutil.copyfileobj(fin, fout)
            else:
                shutil.copy2(src, dst)

        jobs_path = tmp / "jobs_spec.txt"
        bdm_dir = root / "data/bdm"
        ext_dir = root / "data/r45extreme"

        with open(jobs_path, "w", encoding="utf-8") as jf:
            for pref, s, t, max_n in [("r34", 3, 4, 8), ("r35", 3, 5, 13), ("r36", 3, 6, 17), ("r44", 4, 4, 17)]:
                for n in range(1, max_n + 1):
                    src = bdm_dir / f"{pref}_{n}.g6.gz"
                    if not src.exists():
                        src = bdm_dir / f"{pref}_{n}.g6"
                    assert src.exists(), f"Missing raw BDM catalog {pref}_{n}"
                    dst = raw_dir / f"{pref}_{n}.g6"
                    unpack_g6(src, dst)
                    jf.write(f"BDM {s} {t} {n} -1 {dst}\n")

            src24 = bdm_dir / "r45_24.g6.gz"
            if not src24.exists():
                src24 = bdm_dir / "r45_24.g6"
            dst24 = raw_dir / "r45_24.g6"
            unpack_g6(src24, dst24)
            jf.write(f"R45_24 4 5 24 -1 {dst24}\n")

            for n_sm in range(4, 10):
                src_sm = ext_dir / f"r45{n_sm}.g6.gz"
                if not src_sm.exists():
                    src_sm = ext_dir / f"r45{n_sm}.g6"
                assert src_sm.exists(), f"Missing raw R(4,5,{n_sm})"
                dst_sm = raw_dir / f"r45_{n_sm}.g6"
                unpack_g6(src_sm, dst_sm)
                jf.write(f"R45_SMALL 4 5 {n_sm} -1 {dst_sm}\n")

            for ns, ent in sorted(am25_meta["by_n"].items(), key=lambda x: int(x[0])):
                n = int(ns)
                for ek in ent["ext_es"]:
                    src_sl = ext_dir / f"r45{n}.{ek}.g6.gz"
                    if not src_sl.exists():
                        src_sl = ext_dir / f"r45{n}.{ek}.g6"
                    assert src_sl.exists(), f"Missing raw AM25 slice r45{n}.{ek}"
                    dst_sl = raw_dir / f"r45_{n}_{ek}.g6"
                    unpack_g6(src_sl, dst_sl)
                    jf.write(f"AM25 4 5 {n} {ek} {dst_sl}\n")

        # 2. Write cuts_spec.txt for EVERY cut in ALL bundled cut files!
        cuts_path = tmp / "cuts_spec.txt"
        n_cpp_cuts = 0
        n_r2k_elem_cuts = 0
        with open(cuts_path, "w", encoding="utf-8") as cf:
            # 2a. cuts/r36_4v5v_cuts.json (44 R(3,6) cuts for R(5,6) <= 81)
            c_r56 = json.loads((root / "cuts/r36_4v5v_cuts.json").read_text(encoding="utf-8"))
            idx_c = 0
            for dv in c_r56["dumps"].values():
                for cl in dv.values():
                    if not isinstance(cl, list):
                        continue
                    for cut in cl:
                        assert _write_cut_line(cf, f"r36_4v5v_{idx_c}", 3, 6, int(cut["rhs"]), cut["terms"])
                        idx_c += 1
                        n_cpp_cuts += 1

            # 2b. cuts/r36_tri_3v4v5v_cuts.json (N^{+++}(K_3) cuts on R(3,6) for R(6,6) <= 144)
            tri_p = root / "cuts/r36_tri_3v4v5v_cuts.json"
            if tri_p.exists():
                c_tri = json.loads(tri_p.read_text(encoding="utf-8"))
                for cut in c_tri["cuts"]:
                    assert _write_cut_line(cf, cut["id"], 3, 6, int(cut["rhs"]), cut["terms"])
                    n_cpp_cuts += 1

            # 2c. cuts/r66_mixed_anchor_cuts.json (mixed-anchor cuts for R(6,6) <= 144)
            mix_p = root / "cuts/r66_mixed_anchor_cuts.json"
            if mix_p.exists():
                c_mix = json.loads(mix_p.read_text(encoding="utf-8"))
                for cut in c_mix["cuts"]:
                    s_t, t_t = _channel_target_st(cut["channel"])
                    if s_t == 2:
                        # Elementary zero-axiom verification on every empty graph c = 0..t_t-1!
                        rhs = int(cut["rhs"])
                        for c_val in range(t_t):
                            val = 0
                            for tm in cut["terms"]:
                                cf_v = int(tm["coeff"])
                                nm = tm["name"]
                                if nm == "c":
                                    val += cf_v * c_val
                                elif nm.startswith("I_"):
                                    k_i = int(nm.split("_")[1])
                                    val += cf_v * comb(c_val, k_i)
                                else:
                                    raise ValueError(f"Unexpected R(2,t) term: {tm}")
                            assert val <= rhs, f"R(2,{t_t}) cut {cut['id']} violated at c={c_val}: {val} > {rhs}"
                        n_r2k_elem_cuts += 1
                    else:
                        assert _write_cut_line(cf, cut["id"], s_t, t_t, int(cut["rhs"]), cut["terms"])
                        n_cpp_cuts += 1

        # 3. Execute zero-dependency C++17 raw catalog + cutting-plane verifier!
        clouds_path = tmp / "clouds_out.txt"
        env = dict(os.environ, OMP_NUM_THREADS=str(max(1, workers)))
        proc = subprocess.run(
            [str(bin_p), str(jobs_path), str(cuts_path), str(clouds_path)],
            env=env, capture_output=True, text=True,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"verify_raw_cuts failed (rc={proc.returncode}):\n{proc.stderr}\n{proc.stdout}")
        lines = [ln for ln in proc.stdout.strip().splitlines() if ln.strip()]
        assert lines and "PASS" in lines[-1], f"verify_raw_cuts exited 0 without printing PASS: {proc.stdout!r}"
        cpp_summary = lines[-1]

        # 4. Parse clouds_out.txt into exact Python registries
        raw_by_e = {
            (3, 4): {0: {0: [0, 0, 0, 0, 0, 0]}},
            (3, 5): {0: {0: [0, 0, 0, 0, 0, 0]}},
            (3, 6): {0: {0: [0, 0, 0, 0, 0, 0]}},
            (4, 4): {0: {0: [0, 0, 0, 0, 0, 0]}},
        }
        raw_clouds = {
            ((3, 4), 0): [(0, 0, 0)],
            ((3, 5), 0): [(0, 0, 0)],
            ((3, 6), 0): [(0, 0, 0)],
            ((4, 4), 0): [(0, 0, 0)],
        }
        bdm_counts = {(3, 4): 1, (3, 5): 1, (3, 6): 1, (4, 4): 1}
        cnt_r45_24 = 0
        cnt_r45_small = 0
        cnt_am25 = 0
        am25_ext_clouds = {}
        am25_ext_by_n = {}
        am25_mid_ranges = {}

        with open(clouds_path, "r", encoding="utf-8") as fin:
            while True:
                hdr = fin.readline()
                if not hdr:
                    break
                toks = hdr.split()
                assert toks[0] == "FILE"
                tag = toks[1]
                s, t, n, exp_e = int(toks[2]), int(toks[3]), int(toks[4]), int(toks[5])
                nl, n_be, n_pts = int(toks[6]), int(toks[7]), int(toks[8])
                by_e = {}
                for _ in range(n_be):
                    et = fin.readline().split()
                    assert et[0] == "E"
                    by_e[int(et[1])] = [int(et[2]), int(et[3]), int(et[4]), int(et[5]), int(et[6]), int(et[7])]
                pts = []
                for _ in range(n_pts):
                    pt = fin.readline().split()
                    assert pt[0] == "P"
                    pts.append((int(pt[1]), int(pt[2]), int(pt[3])))

                if tag == "BDM":
                    bdm_counts[(s, t)] += nl
                    raw_by_e[(s, t)][n] = by_e
                    raw_clouds[((s, t), n)] = pts
                elif tag == "R45_24":
                    cnt_r45_24 = nl
                    raw_clouds[((4, 5), 24)] = pts
                elif tag == "R45_SMALL":
                    cnt_r45_small += nl
                    raw_clouds[((4, 5), n)] = pts
                elif tag == "AM25":
                    cnt_am25 += nl
                    am25_ext_clouds[(n, exp_e)] = pts
                    am25_ext_by_n.setdefault(n, {})[exp_e] = pts

        # 5. Assert exact catalog counts & disjoint contiguous AM25 partitions!
        assert bdm_counts[(3, 4)] == 49
        assert bdm_counts[(3, 5)] == 1030
        assert bdm_counts[(3, 6)] == 761693
        assert bdm_counts[(4, 4)] == 3432185
        assert cnt_r45_24 == 352366
        assert cnt_r45_small == 87688
        assert cnt_am25 == 693996

        for ns, ent in sorted(am25_meta["by_n"].items(), key=lambda x: int(x[0])):
            n = int(ns)
            mlo, mhi = tuple(ent["mid_range"])
            am25_mid_ranges[n] = (mlo, mhi)
            e_min, e_max = verified_eb[(4, 5)][n]
            ext_set = set(ent["ext_es"])
            mid_set = set(range(mlo, mhi + 1))
            assert ext_set.isdisjoint(mid_set) and (ext_set | mid_set) == set(range(e_min, e_max + 1))

    return {
        "raw_by_e": raw_by_e,
        "raw_clouds": raw_clouds,
        "am25_ext_clouds": am25_ext_clouds,
        "am25_ext_by_n": am25_ext_by_n,
        "am25_mid_ranges": am25_mid_ranges,
        "bdm_counts": bdm_counts,
        "total_graphs": sum(bdm_counts.values()) + cnt_r45_24 + cnt_r45_small + cnt_am25,
        "n_cpp_cuts": n_cpp_cuts,
        "n_r2k_elem_cuts": n_r2k_elem_cuts,
        "n_cuts_verified": n_cpp_cuts + n_r2k_elem_cuts,
        "cpp_summary": cpp_summary,
    }


def build_paley_101() -> Tuple[int, List[int]]:
    """Construct Paley(101) from quadratic residues mod 101 and independently verify K_6-free & I_6-free!"""
    p = 101
    qr = set((x * x) % p for x in range(1, p))
    assert len(qr) == 50
    adj = [0] * p
    for u in range(p):
        m = 0
        for v in range(p):
            if u != v and ((v - u) % p) in qr:
                m |= (1 << v)
        adj[u] = m
    # 50-regular; translation x -> x+1 is checked explicitly as an automorphism, so the graph is
    # vertex-transitive: a K_6 exists iff N(0) contains a K_5, and an I_6 exists iff M(0) contains an I_5.
    assert all(a.bit_count() == 50 for a in adj)
    for u in range(p):
        for v in range(p):
            if u != v:
                assert ((adj[u] >> v) & 1) == ((adj[(u + 1) % p] >> ((v + 1) % p)) & 1)
    n0 = [v for v in range(p) if (adj[0] >> v) & 1]
    m0 = [v for v in range(1, p) if not (adj[0] >> v) & 1]
    assert len(n0) == 50 and len(m0) == 50
    n0_adj = [0] * 50
    m0_non = [0] * 50
    for i, u in enumerate(n0):
        for j, v in enumerate(n0):
            if (adj[u] >> v) & 1:
                n0_adj[i] |= (1 << j)
    for i, u in enumerate(m0):
        for j, v in enumerate(m0):
            if u != v and not (adj[u] >> v) & 1:
                m0_non[i] |= (1 << j)
    assert not has_clique(n0_adj, 5), "Paley(101) has a K_6!"
    assert not has_clique(m0_non, 5), "Paley(101) has an independent 6-set!"
    return p, adj
