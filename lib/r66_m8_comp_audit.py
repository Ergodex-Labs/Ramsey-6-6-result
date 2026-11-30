#!/usr/bin/env python3
"""
Pure-Python Standard-Library From-Scratch Verifier for R(6,6) <= 144 (m=8 Complement-Orbit SDP).

ZERO third-party dependencies (standard library only: concurrent.futures, fractions, itertools,
json, math, multiprocessing, pathlib).

Mathematically verifies the complete R(6,6) <= 144 exact-rational Farkas infeasibility proof:
  1. Complement-orbit halving (12,170 canonical 8-vertex (K_6, I_6)-free graphs -> 6,090 orbits:
     10 self-complementary singletons + 6,080 unordered pairs {H, bar(H)}), using the explicitly
     permutation-witnessed involution computed from scratch in Stage 3.
  2. Exact reconstruction of all 401 complement-folded equality constraints (A_eq, b_eq) and all
     559 active base neighborhood/pair/triple inequality constraints (A_le, b_le) directly from
     the strictly upstream certified R(5,6) <= 81, e/E bounds, and Benson 3D hull registries.
  3. Exact reconstruction of all 65 active zero-extra-variable lifted linear cuts directly from
     the raw-catalog-certified cut files `cuts/r36_tri_3v4v5v_cuts.json` and
     `cuts/r66_mixed_anchor_cuts.json` (each scaled by an explicit positive rational alpha > 0).
  4. Exact zero-float-trust PSD certification (max_mu == 0) AND direct exact-integer contraction
     <Z_b, F_{b,o}> across ALL 233 complement-folded PSD blocks across 8 mathematical families:
       - standard_flag (106): complement-pair-deduplicated standard m=8 flag moment blocks
       - vertex_pair_localized (11): K1_lin, K1_quad (quadratic envelopes checked >= 0 on d in [63..80]), K2_lin
       - common_nbhd_localized (20): direct-tuple K3, K2+I1, and 18 R(4,6) linear edge-envelope blocks
       - higher_anchor_localized (42): K3, K2+K1, K4, K3+K1, K2+I2, K4+K1, K3+I2 localized blocks
       - near_clique_zero_axiom (13): zero-axiom K5 and K5-e exterior-spectrum localized blocks
       - higher_order_q8_localized (15): ell=k+2 (K2+K1, S3-split K3, K2/I2 cross-weights, full-S4 K4) blocks
       - anticolor_shell_zero_axiom (9): zero-axiom K4 cross-shell and K4+u localized blocks
       - z2_s4_discreteness_localized (17): Z2-split K3/P3 ell=5 (48+24), S4-(2,2) 2x2, K2 cross-weights,
         and exact Vandermonde non-SOS integer-discreteness 4x4 cubic/quartic blocks
  5. Exact bounded-variable conic Farkas contradiction gap > 0 (ZERO floating-point trust!).
  6. Direct real-graph soundness sanity check on Paley(101) (verifying the lifted cuts & localized
     PSD weights hold on the classical 101-vertex (K_6, I_6)-free graph!).
"""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import itertools
from itertools import combinations, permutations
import json
import math
from math import comb
import multiprocessing as mp
import pathlib
from typing import Dict, List, Tuple

import exact_rational_dual as ev
import flag_from_scratch as ffs
import raw_catalog_audit as rca
import sdp_from_scratch as spb

if not __debug__:  # pragma: no cover
    raise RuntimeError("This verifier relies on assert statements; do not run Python with -O / PYTHONOPTIMIZE.")


# =============================================================================
# 1. Complement-Orbit Partition (12,170 -> 6,090) & Folding Utilities
# =============================================================================
def build_comp_orbits(fam: dict):
    """Build complement-orbit partition from explicitly witnessed comp_map."""
    gq8 = fam["gq"][8]
    nm = len(gq8)
    assert nm == 12170, f"Expected 12170 (K_6,I_6)-free 8-graphs, got {nm}"
    comp_map = fam["comp_map"]
    assert len(comp_map) == nm
    for h in range(nm):
        ch = comp_map[h]
        assert 0 <= ch < nm and comp_map[ch] == h, f"comp_map not involution at {h}"
        assert gq8[h]["num_edges"] + gq8[ch]["num_edges"] == 28

    orb_of = [-1] * nm
    orb_sz = []
    oid = 0
    n_self = 0
    for h in range(nm):
        if orb_of[h] != -1:
            continue
        ch = comp_map[h]
        if ch == h:
            orb_of[h] = oid
            orb_sz.append(1)
            n_self += 1
        else:
            orb_of[h] = oid
            orb_of[ch] = oid
            orb_sz.append(2)
        oid += 1
    assert oid == 6090 and n_self == 10 and sum(orb_sz) == nm

    # Precompute folded sparse C_q orbit tables: orb_rows[q][j] = list of (o, sum w_o * C_q[j, h])
    # where w_o = 2 if orb_sz[o] == 1 else 1 (exact orbit-average numerator over denom 2!).
    orb_rows = {}
    for q in range(8):
        orows = []
        for j, row_h in enumerate(fam["nz_rows"][q]):
            omap = {}
            for h, cnt in row_h:
                o = orb_of[h]
                w_o = 2 if orb_sz[o] == 1 else 1
                omap[o] = omap.get(o, 0) + w_o * cnt
            orows.append(list(omap.items()))
        orb_rows[q] = orows
    return orb_of, orb_sz, orb_rows


def _fold_vec_to_orbits(vec_h: List[Fraction], orb_of: List[int], orb_sz: List[int]) -> Dict[int, Fraction]:
    out: Dict[int, Fraction] = {}
    for h, v in enumerate(vec_h):
        if v != 0:
            o = orb_of[h]
            out[o] = out.get(o, Fraction(0)) + v / orb_sz[o]
    return {o: v for o, v in out.items() if v != 0}


def _fold_int_dict_to_orbits(rd_int_h: Dict[int, int], denom_base: int, orb_of: List[int], orb_sz: List[int]) -> Dict[int, Fraction]:
    out: Dict[int, int] = {}
    for h, v in rd_int_h.items():
        if v != 0:
            o = orb_of[h]
            w_o = 2 if orb_sz[o] == 1 else 1
            out[o] = out.get(o, 0) + w_o * v
    denom = 2 * denom_base
    return {o: Fraction(v, denom) for o, v in out.items() if v != 0}


# =============================================================================
# 2. Exact Complement-Folded Primal Linear Skeleton (A_eq, b_eq, Active Base A_le)
# =============================================================================
def build_folded_m8_skeleton(fam: dict, coup: dict, extra: dict, n: int, R_up: dict, orb_of: List[int], orb_sz: List[int]):
    """Reconstruct exact complement-folded variable layout (7,194 vars) & all 401 A_eq rows."""
    s, t, m = fam["s"], fam["t"], fam["m"]
    assert (s, t, m) == (6, 6, 8)
    n_orb = len(orb_sz)

    d_max = min(n - 1, R_up[(5, 6)] - 1)
    d_min = max(0, n - R_up[(6, 5)])
    ds = list(range(d_min, d_max + 1))
    nd_len = len(ds)

    nvars = n_orb
    ubs = [Fraction(1)] * n_orb

    def alloc(cnt: int, ub_val) -> int:
        nonlocal nvars
        st = nvars
        ubs.extend([Fraction(ub_val)] * cnt)
        nvars += cnt
        return st

    eq_rows = []
    b_eq = []

    def add_eq(rd, rhs=Fraction(0)):
        eq_rows.append({c: v for c, v in rd.items() if v != 0})
        b_eq.append(rhs)

    def add_mom_eq(st, lhs_f, vec):
        rd = {}
        for i, v in enumerate(lhs_f):
            if v != 0:
                rd[st + i] = v
        for o, v in _fold_vec_to_orbits(vec, orb_of, orb_sz).items():
            rd[o] = rd.get(o, Fraction(0)) - v
        add_eq(rd, Fraction(0))

    add_eq({o: Fraction(1) for o in range(n_orb)}, Fraction(1))

    st_nd = alloc(nd_len, 1)
    st_Tp = alloc(nd_len, 3)
    st_Tm = alloc(nd_len, 3)
    sc_nd = Fraction(n)
    sc_T = Fraction(comb(n, 3))
    sc_4 = Fraction(comb(n, 4))

    for r, (q, vec) in coup["deg_star"].items():
        add_mom_eq(st_nd, [Fraction(comb(d, r)) * sc_nd / comb(n, q) for d in ds], vec)
    for a, (q, vec) in coup["T_plus"].items():
        add_mom_eq(st_Tp, [Fraction(comb(d - 2, a) if d >= 2 else 0) * sc_T / comb(n, q) for d in ds], vec)
    for b, (q, vec) in coup["T_minus"].items():
        add_mom_eq(st_Tm, [Fraction(comb(n - 3 - d, b) if n - 3 - d >= 0 else 0) * sc_T / comb(n, q) for d in ds], vec)

    slots = {"ds": ds, "st_nd": st_nd, "st_Tp": st_Tp, "st_Tm": st_Tm, "v_tri": {}, "pairs": {}}

    for side in ("plus", "minus"):
        sub_s, sub_t = (5, 6) if side == "plus" else (6, 5)
        sizes = ds if side == "plus" else [n - 1 - d for d in ds]
        st_Tv = st_Tp if side == "plus" else st_Tm
        suf = "p" if side == "plus" else "m"
        st_K = alloc(nd_len, 4)
        st_I = alloc(nd_len, 4)
        st_Ch = alloc(nd_len, 12)
        for idx, sz in enumerate(sizes):
            if sz < 3:
                add_eq({st_K + idx: Fraction(1)}); add_eq({st_I + idx: Fraction(1)}); add_eq({st_Ch + idx: Fraction(1)})
                continue
            add_eq({
                st_Ch + idx: Fraction(1), st_K + idx: Fraction(-1), st_I + idx: Fraction(-1),
                st_Tv + idx: -Fraction(sz - 2) * sc_T / sc_4,
                st_nd + idx: Fraction(comb(sz, 3)) * sc_nd / sc_4,
            })
        for r in range(m - 3):
            q_k, vk = extra[f"v_t3_{suf}"][r]; _, vi = extra[f"v_t0_{suf}"][r]; _, vc = extra[f"v_ch_{suf}"][r]
            lhs_c = [Fraction(comb(sz - 3, r) if sz >= 3 else 0) * sc_4 / comb(n, q_k) for sz in sizes]
            add_mom_eq(st_K, lhs_c, vk); add_mom_eq(st_I, lhs_c, vi); add_mom_eq(st_Ch, lhs_c, vc)
        slots["v_tri"][side] = {"sub_st": (sub_s, sub_t), "sizes": sizes, "st_Tv": st_Tv,
                                "st_K": st_K, "st_I": st_I, "st_Ch": st_Ch, "by_e_w": {}, "pw": {}}

    def add_common(pkey, c_max, sub_s, sub_t, m_mom, u_mom, q_bm, q_bu, ub_m, ub_u, do_tri):
        cs = list(range(0, c_max + 1)); nc = len(cs)
        st_m = alloc(nc, ub_m); st_u = alloc(nc, ub_u)
        sc_m = Fraction(comb(n, q_bm)); sc_u = Fraction(comb(n, q_bu))
        for r, (q, vec) in m_mom.items():
            add_mom_eq(st_m, [Fraction(comb(c, r)) * sc_m / comb(n, q) for c in cs], vec)
        for r, (q, vec) in u_mom.items():
            add_mom_eq(st_u, [Fraction(comb(c - 2, r) if c >= 2 else 0) * sc_u / comb(n, q) for c in cs], vec)
        pinfo = {"sub_st": (sub_s, sub_t), "cs": cs, "st_m": st_m, "st_u": st_u,
                 "sc_m": sc_m, "sc_u": sc_u, "tri": None}
        if do_tri:
            sc_5 = Fraction(comb(n, 5))
            mult_ub = 2 if pkey in ("mpr", "mpb") else 1
            st_pK = alloc(nc, 10 * mult_ub); st_pI = alloc(nc, 10 * mult_ub); st_pCh = alloc(nc, 30 * mult_ub)
            for idx, c in enumerate(cs):
                if c < 3:
                    add_eq({st_pK + idx: Fraction(1)}); add_eq({st_pI + idx: Fraction(1)}); add_eq({st_pCh + idx: Fraction(1)})
                    continue
                add_eq({st_pCh + idx: Fraction(1), st_pK + idx: Fraction(-1), st_pI + idx: Fraction(-1),
                        st_u + idx: -Fraction(c - 2) * sc_u / sc_5, st_m + idx: Fraction(comb(c, 3)) * sc_m / sc_5})
            for r in range(m - 4):
                q_k, vk = extra[f"{pkey}_t3"][r]; _, vi = extra[f"{pkey}_t0"][r]; _, vc = extra[f"{pkey}_ch"][r]
                lhs_c = [Fraction(comb(c - 3, r) if c >= 3 else 0) * sc_5 / comb(n, q_k) for c in cs]
                add_mom_eq(st_pK, lhs_c, vk); add_mom_eq(st_pI, lhs_c, vi); add_mom_eq(st_pCh, lhs_c, vc)
            pinfo["tri"] = {"st_pK": st_pK, "st_pI": st_pI, "st_pCh": st_pCh, "by_e_w": {}}
        slots["pairs"][pkey] = pinfo

    add_common("ep", min(n - 2, R_up[(4, 6)] - 1), 4, 6, coup["edge_plus"], coup["U_plus"], 2, 4, 1, 6, True)
    add_common("em", min(n - 2, R_up[(6, 4)] - 1), 6, 4, coup["edge_minus"], coup["U_minus"], 2, 4, 1, 6, True)
    c_pm_max = min(n - 2, R_up[(5, 5)] - 1)
    add_common("mpr", c_pm_max, 5, 5, extra["mp_red_ord"], extra["Up_red_ord"], 2, 4, 2, 12, True)
    add_common("mpb", c_pm_max, 5, 5, extra["mp_blue_ord"], extra["Up_blue_ord"], 2, 4, 2, 12, True)
    add_common("tp", min(n - 3, R_up[(3, 6)] - 1), 3, 6, coup["tri_plus"], coup["U_tri_plus"], 3, 5, 1, 10, False)
    add_common("tm", min(n - 3, R_up[(6, 3)] - 1), 6, 3, coup["tri_minus"], coup["U_tri_minus"], 3, 5, 1, 10, False)

    lbs = [Fraction(0)] * nvars
    return nvars, lbs, ubs, eq_rows, b_eq, slots


# =============================================================================
# 3. Exact Lifted Zero-Extra-Variable Cutting Planes (65 Active Cuts From Scratch)
# =============================================================================
def _cross_k2_i2_class(eac, ead, ebc, ebd):
    s = eac + ead + ebc + ebd
    if s == 0: return 0
    if s == 1: return 1
    if s == 3: return 5
    if s == 4: return 6
    if (eac + ead) == 2 or (ebc + ebd) == 2: return 3
    if (eac + ebc) == 2 or (ead + ebd) == 2: return 4
    return 2


_K3I2_TBL = ((0, 1, 2, 3), (1, 4, 5, 6), (2, 5, 7, 8), (3, 6, 8, 9))
_ANCHOR_SIZES = {
    "K3_R36": 3,
    "K4_R26": 4, "K4K1_R25": 5, "K4I2_R24": 6, "K4I3_R23": 7,
    "K3K1_R35": 4, "K3I2_R34": 5, "K3I3_R33": 6, "K2I2_R44": 4,
}
_INDEP_CHANNELS = {"K4_R26", "K4K1_R25", "K4I2_R24", "K4I3_R23"}


def _iter_cut_anchors(m: int, masks: List[int], cmasks: List[int], channel: str):
    """Yield (stratum_int, common_conditioned_nbhd_bitmask) for each anchor occurrence."""
    if channel == "K3_R36":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if (mab >> c) & 1:
                        yield (0, mab & masks[c])
    elif channel == "K4K1_R25":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    mabc = mab & masks[c]
                    for d in range(c + 1, m):
                        if not ((mabc >> d) & 1): continue
                        mabcd = mabc & masks[d]
                        ab = (1 << a) | (1 << b) | (1 << c) | (1 << d)
                        for w in range(m):
                            if (ab >> w) & 1: continue
                            yield ((masks[w] & ab).bit_count(), mabcd & cmasks[w])
    elif channel == "K4I2_R24":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    mabc = mab & masks[c]
                    for d in range(c + 1, m):
                        if not ((mabc >> d) & 1): continue
                        mabcd = mabc & masks[d]
                        ab = (1 << a) | (1 << b) | (1 << c) | (1 << d)
                        for w1 in range(m):
                            if (ab >> w1) & 1: continue
                            d1 = (masks[w1] & ab).bit_count()
                            cm1 = mabcd & cmasks[w1]
                            for w2 in range(w1 + 1, m):
                                if ((ab >> w2) & 1) or ((masks[w1] >> w2) & 1): continue
                                d2 = (masks[w2] & ab).bit_count()
                                yield (d1 + d2, cm1 & cmasks[w2])
    elif channel == "K4I3_R23":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    mabc = mab & masks[c]
                    for d in range(c + 1, m):
                        if not ((mabc >> d) & 1): continue
                        mabcd = mabc & masks[d]
                        ab = (1 << a) | (1 << b) | (1 << c) | (1 << d)
                        for w1 in range(m):
                            if (ab >> w1) & 1: continue
                            d1 = (masks[w1] & ab).bit_count()
                            for w2 in range(w1 + 1, m):
                                if ((ab >> w2) & 1) or ((masks[w1] >> w2) & 1): continue
                                d2 = (masks[w2] & ab).bit_count()
                                cw12 = cmasks[w1] & cmasks[w2]
                                for w3 in range(w2 + 1, m):
                                    if ((ab >> w3) & 1) or not ((cw12 >> w3) & 1): continue
                                    d3 = (masks[w3] & ab).bit_count()
                                    yield (d1 + d2 + d3, mabcd & cw12 & cmasks[w3])
    elif channel == "K3K1_R35":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    mabc = mab & masks[c]
                    ab = (1 << a) | (1 << b) | (1 << c)
                    for w in range(m):
                        if (ab >> w) & 1: continue
                        yield ((masks[w] & ab).bit_count(), mabc & cmasks[w])
    elif channel == "K3I2_R34":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    mabc = mab & masks[c]
                    ab = (1 << a) | (1 << b) | (1 << c)
                    for w1 in range(m):
                        if (ab >> w1) & 1: continue
                        d1 = (masks[w1] & ab).bit_count()
                        cm1 = mabc & cmasks[w1]
                        for w2 in range(w1 + 1, m):
                            if ((ab >> w2) & 1) or ((masks[w1] >> w2) & 1): continue
                            d2 = (masks[w2] & ab).bit_count()
                            yield (_K3I2_TBL[d1][d2], cm1 & cmasks[w2])
    elif channel == "K3I3_R33":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    mabc = mab & masks[c]
                    ab = (1 << a) | (1 << b) | (1 << c)
                    for w1 in range(m):
                        if (ab >> w1) & 1: continue
                        d1 = (masks[w1] & ab).bit_count()
                        for w2 in range(w1 + 1, m):
                            if ((ab >> w2) & 1) or ((masks[w1] >> w2) & 1): continue
                            d2 = (masks[w2] & ab).bit_count()
                            cw12 = cmasks[w1] & cmasks[w2]
                            for w3 in range(w2 + 1, m):
                                if ((ab >> w3) & 1) or not ((cw12 >> w3) & 1): continue
                                d3 = (masks[w3] & ab).bit_count()
                                yield (d1 + d2 + d3, mabc & cw12 & cmasks[w3])
    elif channel == "K2I2_R44":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                ab = (1 << a) | (1 << b)
                for c in range(m):
                    if (ab >> c) & 1: continue
                    mc = masks[c]
                    eac = (ma >> c) & 1; ebc = (masks[b] >> c) & 1
                    cm1 = mab & cmasks[c]
                    for d in range(c + 1, m):
                        if ((ab >> d) & 1) or ((mc >> d) & 1): continue
                        ead = (ma >> d) & 1; ebd = (masks[b] >> d) & 1
                        yield (_cross_k2_i2_class(eac, ead, ebc, ebd), cm1 & cmasks[d])
    else:
        raise ValueError(f"Unknown cut channel: {channel}")


def _sub_raw_colmajor(masks: List[int], verts) -> int:
    k = len(verts)
    raw = 0
    bit = 0
    for j in range(1, k):
        mj = masks[verts[j]]
        for i in range(j):
            if (mj >> verts[i]) & 1:
                raw |= (1 << bit)
            bit += 1
    return raw


def _eval_cut_channel_worker(args):
    """Evaluate all active cuts in ONE channel across all 12,170 8-graphs, folded to 6,090 orbits!"""
    ch, a_sz, max_k, need_ks, ch_cuts, masks_list, orb_of, orb_sz, n, m = args
    nm = len(masks_list)
    all_bits = (1 << m) - 1
    is_indep = (ch in _INDEP_CHANNELS)
    luts = {k: rca.build_canon_lut(k)[0] for k in need_ks}
    need_ks_sorted = sorted(need_ks)

    D = 1
    for q in range(a_sz, min(m, a_sz + max_k) + 1):
        D = math.lcm(D, comb(m, q))
    mult_q = {q: comb(n, q) * (D // comb(m, q)) for q in range(a_sz, min(m, a_sz + max_k) + 1)}

    by_st = {}
    need_pool = False
    need_specific = set()
    for cut_id, st_req, rhs, terms_p in ch_cuts:
        wmap = {("anc", 0): -rhs * mult_q[a_sz]}
        for k, key, cf in terms_p:
            wmap[key] = wmap.get(key, 0) + cf * mult_q[a_sz + k]
        by_st.setdefault(st_req, []).append((cut_id, list(wmap.items())))
        if st_req == "POOL":
            need_pool = True
        else:
            need_specific.add(st_req)

    out_orb_nums = {cut_id: {} for cut_id, _, _, _ in ch_cuts}
    need_e = (not is_indep) and (max_k >= 2)
    comb_tbl = ((0, 0, 0, 0, 0, 0), (1, 1, 0, 0, 0, 0), (1, 2, 1, 0, 0, 0),
                (1, 3, 3, 1, 0, 0), (1, 4, 6, 4, 1, 0), (1, 5, 10, 10, 5, 1))

    for h in range(nm):
        masks = masks_list[h]
        cmasks = [all_bits ^ masks[v] ^ (1 << v) for v in range(m)]
        o = orb_of[h]
        w_o = 2 if orb_sz[o] == 1 else 1
        loc = {}
        for st_int, cm in _iter_cut_anchors(m, masks, cmasks, ch):
            t_spec = (st_int in need_specific)
            if not t_spec and not need_pool:
                continue
            d_list = []
            if t_spec:
                ds = loc.get(st_int)
                if ds is None:
                    ds = {}; loc[st_int] = ds
                d_list.append(ds)
            if need_pool:
                dp = loc.get("POOL")
                if dp is None:
                    dp = {}; loc["POOL"] = dp
                d_list.append(dp)
            for d in d_list:
                d[("anc", 0)] = d.get(("anc", 0), 0) + 1
            if cm == 0 or max_k < 1:
                continue
            c = cm.bit_count()
            for d in d_list:
                d[("meta", "c")] = d.get(("meta", "c"), 0) + c
            if max_k < 2 or c < 2:
                continue
            if is_indep:
                rc = comb_tbl[c]
                for ki in (2, 3, 4):
                    if ki <= max_k and c >= ki:
                        fk = ("indep", ki)
                        vi = rc[ki]
                        for d in d_list:
                            d[fk] = d.get(fk, 0) + vi
                continue
            verts = []
            tmp = cm
            while tmp:
                lsb = tmp & -tmp
                verts.append(lsb.bit_length() - 1)
                tmp ^= lsb
            if need_e:
                e_in = 0
                for i1 in range(c):
                    mi1 = masks[verts[i1]]
                    for i2 in range(i1 + 1, c):
                        if (mi1 >> verts[i2]) & 1:
                            e_in += 1
                if e_in:
                    for d in d_list:
                        d[("meta", "e")] = d.get(("meta", "e"), 0) + e_in
            for k in need_ks_sorted:
                if c < k:
                    continue
                lut = luts[k]
                tp = f"{k}v"
                if c == k:
                    fk = (tp, lut[_sub_raw_colmajor(masks, verts)])
                    for d in d_list:
                        d[fk] = d.get(fk, 0) + 1
                else:
                    for sub in combinations(verts, k):
                        fk = (tp, lut[_sub_raw_colmajor(masks, sub)])
                        for d in d_list:
                            d[fk] = d.get(fk, 0) + 1
        for st_k, d_loc in loc.items():
            for cut_id, witems in by_st[st_k]:
                acc_i = 0
                for fk, wv in witems:
                    cnt = d_loc.get(fk, 0)
                    if cnt:
                        acc_i += wv * cnt
                if acc_i != 0:
                    dst = out_orb_nums[cut_id]
                    dst[o] = dst.get(o, 0) + w_o * acc_i

    denom = 2 * D
    res = {}
    for cut_id, nd in out_orb_nums.items():
        res[cut_id] = {o: Fraction(v, denom) for o, v in nd.items() if v != 0}
    return res


def build_active_lifted_cuts(
    active_extra: List[dict],
    fam: dict,
    orb_of: List[int],
    orb_sz: List[int],
    n: int,
    cuts_dir: pathlib.Path,
    workers: int = 8,
) -> Tuple[List[Dict[int, Fraction]], List[Fraction]]:
    """
    Reconstruct the exact orbit-folded Fraction rows for all 65 active lifted cuts directly
    from the Stage-1 verified cut files `cuts/r36_tri_3v4v5v_cuts.json` and
    `cuts/r66_mixed_anchor_cuts.json`.
    """
    cut_by_id = {}
    d_tri = json.loads((cuts_dir / "r36_tri_3v4v5v_cuts.json").read_text(encoding="utf-8"))
    for cut in d_tri["cuts"]:
        c2 = dict(cut)
        c2["channel"] = "K3_R36"
        c2["stratum"] = "POOL"
        cut_by_id[c2["id"]] = c2
    d_mix = json.loads((cuts_dir / "r66_mixed_anchor_cuts.json").read_text(encoding="utf-8"))
    for cut in d_mix["cuts"]:
        cut_by_id[cut["id"]] = cut

    _, _, _, _, ce3 = rca.build_canon_lut(3)
    _, _, _, _, ce4 = rca.build_canon_lut(4)
    _, _, _, _, ce5 = rca.build_canon_lut(5)
    ce_map = {3: ce3, 4: ce4, 5: ce5}

    by_ch = {}
    seen_ids = set()
    for ent in active_extra:
        cid = ent["cut_id"]
        if cid in seen_ids:
            continue
        seen_ids.add(cid)
        assert cid in cut_by_id, f"Active cut_id {cid!r} not found in Stage-1 verified cut files!"
        cut = cut_by_id[cid]
        ch = cut["channel"]
        a_sz = _ANCHOR_SIZES[ch]
        st_req = cut["stratum"]
        rhs = int(cut["rhs"])
        max_k = 0
        terms_p = []
        for t in cut["terms"]:
            tp = t["type"]; cf = int(t["coeff"])
            if cf == 0:
                continue
            if tp in ("meta", "c", "e"):
                nm_t = t.get("name", tp)
                if nm_t in ("c", "c_size", "meta"):
                    k = 1; key = ("meta", "c")
                elif nm_t in ("e", "e_red"):
                    k = 2; key = ("meta", "e")
                elif nm_t in ("I_2", "I_3", "I_4"):
                    k = int(nm_t.split("_")[1]); key = ("indep", k)
                else:
                    raise ValueError(f"Unknown cut meta term: {t}")
            elif tp in ("3v", "4v", "5v"):
                k = int(tp[0])
                key = (tp, ce_map[k](t["edges"]))
            else:
                raise ValueError(f"Unknown cut term: {t}")
            assert a_sz + k <= 8
            if k > max_k:
                max_k = k
            terms_p.append((k, key, cf))
        slot = by_ch.setdefault(ch, [a_sz, 0, set(), []])
        if max_k > slot[1]:
            slot[1] = max_k
        for k, key, _ in terms_p:
            if key[0] in ("3v", "4v", "5v"):
                slot[2].add(k)
        slot[3].append((cid, st_req, rhs, terms_p))

    masks_list = [H["mask"] for H in fam["gq"][8]]
    tasks = [
        (ch, a_sz, max_k, need_ks, ch_cuts, masks_list, orb_of, orb_sz, n, 8)
        for ch, (a_sz, max_k, need_ks, ch_cuts) in by_ch.items()
    ]
    rows_by_id = {}
    if workers > 1 and len(tasks) > 1 and "fork" in mp.get_all_start_methods():
        mctx = mp.get_context("fork")
        with ProcessPoolExecutor(max_workers=min(workers, len(tasks)), mp_context=mctx) as ex:
            for part in ex.map(_eval_cut_channel_worker, tasks):
                rows_by_id.update(part)
    else:
        for tk in tasks:
            rows_by_id.update(_eval_cut_channel_worker(tk))

    le_rows = []
    y_vals = []
    for ent in active_extra:
        cid = ent["cut_id"]
        alpha = ev.parse_exact(ent["alpha"])
        yv = ev.parse_exact(ent["y"])
        assert alpha > 0 and yv > 0
        ref = rows_by_id[cid]
        assert ref, f"Empty lifted cut row for {cid}"
        le_rows.append({o: alpha * v for o, v in ref.items()})
        y_vals.append(yv)
    return le_rows, y_vals


# =============================================================================
# 4. Pure-Python Direct Exact-Integer Contraction Engines for ALL 8 PSD Families
# =============================================================================
def _Z_to_int_wt(Z: List[List[Fraction]]) -> Tuple[List[List[int]], int]:
    """Convert exact symmetric Fraction Z -> (Z_wt, D_z) where Z_wt[i][j] = (2 if i!=j else 1) * int(Z[i][j]*D_z)."""
    d = len(Z)
    D = 1
    for i in range(d):
        Zi = Z[i]
        for j in range(i, d):
            den = Zi[j].denominator
            if den != 1:
                D = math.lcm(D, den)
    Z_wt = [[(2 if i != j else 1) * (Z[i][j].numerator * (D // Z[i][j].denominator)) for j in range(d)] for i in range(d)]
    return Z_wt, D


def _sc_int_table(n: int, m: int, max_q: int, q_min: int = 0) -> Tuple[List[int], int]:
    """Return (sc_int[0..max_q], D_sc) where sc_int[q] / D_sc = C(n,q) / (C(m,q) * C(n,max_q))."""
    sc_f = [Fraction(comb(n, q), comb(m, q)) / comb(n, max_q) if q >= q_min else Fraction(0) for q in range(max_q + 1)]
    D_sc = 1
    for v in sc_f:
        D_sc = math.lcm(D_sc, v.denominator)
    return [int(v * D_sc) for v in sc_f], D_sc


# --- 4.1 Family 1: standard_flag (106 blocks) ---
def _contract_std_comp(n: int, fam: dict, orb_of: List[int], orb_sz: List[int], orb_rows: dict, bname: str, Z: List[List[Fraction]]) -> List[Fraction]:
    m = fam["m"]
    n_orb = len(orb_sz)
    blk = fam["blocks"][bname]
    max_q = blk["max_q"]
    Z_wt, D_z = _Z_to_int_wt(Z)
    m_fact = math.factorial(m)
    denom = 2 * m_fact * comb(n, max_q) * D_z
    acc_o = [0] * n_orb
    for q, recs in blk["N_by_q"].items():
        if not recs:
            continue
        mult_q = comb(n, q) * (m_fact // comb(m, q))
        wj = [0] * len(fam["gq"][q])
        for j, f1, f2, cnt in recs:
            zw = Z_wt[f1][f2]
            if zw:
                wj[j] += zw * cnt
        if q == m:
            for h, v in enumerate(wj):
                if v:
                    o = orb_of[h]
                    acc_o[o] += (2 if orb_sz[o] == 1 else 1) * mult_q * v
        else:
            orows = orb_rows[q]
            for j, v in enumerate(wj):
                if v:
                    mv = mult_q * v
                    for o, coeff in orows[j]:
                        acc_o[o] += mv * coeff
    return [Fraction(v, denom) if v else Fraction(0) for v in acc_o]


# --- 4.2 Family 2: vertex_pair_localized (11 blocks) ---
def _contract_loc_comp(n: int, fam: dict, orb_of: List[int], orb_sz: List[int], orb_rows: dict,
                       loc: dict, const_f: Fraction, w_fracs: List[Fraction], Z: List[List[Fraction]]) -> List[Fraction]:
    m = fam["m"]
    n_orb = len(orb_sz)
    max_q = max(max(loc["N_by_q"].keys()), max(loc["T_by_q"].keys()))
    lcm_w = const_f.denominator
    for wf in w_fracs:
        if wf != 0:
            lcm_w = math.lcm(lcm_w, wf.denominator)
    c0_i = int(const_f * lcm_w)
    wc_i = [int(wf * lcm_w) for wf in w_fracs]
    Z_wt, D_z = _Z_to_int_wt(Z)
    m_fact = math.factorial(m)
    denom = 2 * m_fact * comb(n, max_q) * lcm_w * D_z
    acc_o = [0] * n_orb

    if c0_i != 0:
        for q, recs in loc["N_by_q"].items():
            if not recs:
                continue
            mult_q = c0_i * comb(n, q) * (m_fact // comb(m, q))
            wj = [0] * len(fam["gq"][q])
            for j, f1, f2, cnt in recs:
                zw = Z_wt[f1][f2]
                if zw:
                    wj[j] += zw * cnt
            if q == m:
                for h, v in enumerate(wj):
                    if v:
                        o = orb_of[h]
                        acc_o[o] += (2 if orb_sz[o] == 1 else 1) * mult_q * v
            else:
                orows = orb_rows[q]
                for j, v in enumerate(wj):
                    if v:
                        mv = mult_q * v
                        for o, coeff in orows[j]:
                            acc_o[o] += mv * coeff

    for q, recs in loc["T_by_q"].items():
        if not recs:
            continue
        mult_q = comb(n, q) * (m_fact // comb(m, q))
        wj = [0] * len(fam["gq"][q])
        for j, w, f1, f2, cnt in recs:
            wi = wc_i[w]
            if wi:
                zw = Z_wt[f1][f2]
                if zw:
                    wj[j] += wi * zw * cnt
        if q == m:
            for h, v in enumerate(wj):
                if v:
                    o = orb_of[h]
                    acc_o[o] += (2 if orb_sz[o] == 1 else 1) * mult_q * v
        else:
            orows = orb_rows[q]
            for j, v in enumerate(wj):
                if v:
                    mv = mult_q * v
                    for o, coeff in orows[j]:
                        acc_o[o] += mv * coeff
    return [Fraction(v, denom) if v else Fraction(0) for v in acc_o]


# --- 4.3 Family 3: common_nbhd_localized (20 blocks: k3_lin, k2_i1_lin, 18 k2_weighted) ---
def _contract_common_nbhd(n: int, masks_all: List[List[int]], orb_of: List[int], orb_sz: List[int],
                          meta: dict, Z: List[List[Fraction]], R_up: dict, verified_eb: dict) -> List[Fraction]:
    m = 8
    n_orb = len(orb_sz)
    Z_wt, D_z = _Z_to_int_wt(Z)
    subkind = meta["subkind"]

    if subkind in ("k3_lin", "k2_i1_lin"):
        c_max = int(meta["c_max"])
        if subkind == "k3_lin":
            assert c_max == min(n - 3, R_up[(3, 6)] - 1) and len(Z) == 8
        else:
            assert c_max == min(n - 3, R_up[(4, 5)] - 1) and len(Z) == 8
        sc_i, D_sc = _sc_int_table(n, m, 6, q_min=4)
        denom = 2 * D_z * D_sc
        acc_o = [0] * n_orb
        is_k3 = (subkind == "k3_lin")
        for h, masks in enumerate(masks_all):
            dC0 = dC1 = dT0 = dT1 = dT2 = 0
            if is_k3:
                for u0 in range(m):
                    m0 = masks[u0]
                    for u1 in range(u0 + 1, m):
                        if not ((m0 >> u1) & 1): continue
                        m1 = masks[u1]
                        for u2 in range(u1 + 1, m):
                            if not ((m0 >> u2) & 1) or not ((m1 >> u2) & 1): continue
                            rest = [w for w in range(m) if w != u0 and w != u1 and w != u2]
                            for p0, p1, p2 in permutations((u0, u1, u2)):
                                mp0, mp1, mp2 = masks[p0], masks[p1], masks[p2]
                                pats = [((mp0 >> w) & 1) | (((mp1 >> w) & 1) << 1) | (((mp2 >> w) & 1) << 2) for w in rest]
                                for i1 in range(5):
                                    p_1 = pats[i1]; Zp1 = Z_wt[p_1]
                                    dC0 += Zp1[p_1]
                                    for i2 in range(5):
                                        if i2 != i1:
                                            p_2 = pats[i2]
                                            if p_1 <= p_2:
                                                dC1 += Zp1[p_2]
                                for i0 in range(5):
                                    if pats[i0] != 7: continue
                                    for i1 in range(5):
                                        p_1 = pats[i1]; Zp1 = Z_wt[p_1]
                                        s01 = 1 if i1 == i0 else 2
                                        for i2 in range(5):
                                            p_2 = pats[i2]
                                            if p_1 > p_2: continue
                                            dist = s01 if (i2 == i0 or i2 == i1) else (s01 + 1)
                                            if dist == 1: dT0 += Zp1[p_2]
                                            elif dist == 2: dT1 += Zp1[p_2]
                                            else: dT2 += Zp1[p_2]
            else:
                for u0 in range(m):
                    m0 = masks[u0]
                    for u1 in range(m):
                        if u0 == u1 or not ((m0 >> u1) & 1): continue
                        m1 = masks[u1]
                        for w in range(m):
                            if w == u0 or w == u1: continue
                            mw = masks[w]
                            rest = [z for z in range(m) if z != u0 and z != u1 and z != w]
                            pats = [((m0 >> z) & 1) | (((m1 >> z) & 1) << 1) | (((mw >> z) & 1) << 2) for z in rest]
                            for i1 in range(5):
                                p_1 = pats[i1]; Zp1 = Z_wt[p_1]
                                dC0 += Zp1[p_1]
                                for i2 in range(5):
                                    if i2 != i1:
                                        p_2 = pats[i2]
                                        if p_1 <= p_2:
                                            dC1 += Zp1[p_2]
                            for i0 in range(5):
                                if pats[i0] != 3: continue
                                for i1 in range(5):
                                    p_1 = pats[i1]; Zp1 = Z_wt[p_1]
                                    s01 = 1 if i1 == i0 else 2
                                    for i2 in range(5):
                                        p_2 = pats[i2]
                                        if p_1 > p_2: continue
                                        dist = s01 if (i2 == i0 or i2 == i1) else (s01 + 1)
                                        if dist == 1: dT0 += Zp1[p_2]
                                        elif dist == 2: dT1 += Zp1[p_2]
                                        else: dT2 += Zp1[p_2]
            num = sc_i[4] * (c_max * dC0 - dT0) + sc_i[5] * (c_max * dC1 - dT1) - sc_i[6] * dT2
            if num:
                o = orb_of[h]
                acc_o[o] += (2 if orb_sz[o] == 1 else 1) * num
        return [Fraction(v, denom) if v else Fraction(0) for v in acc_o]

    if subkind == "k2_weighted":
        c_max = int(meta["c_max"])
        assert c_max == min(n - 2, R_up[(4, 6)] - 1) and len(Z) == 4
        lin_b = ev.parse_exact(meta["lin_b"]); lin_a = ev.parse_exact(meta["lin_a"])
        quad_c2 = ev.parse_exact(meta["quad_c2"]); sign_e = ev.parse_exact(meta["sign_e"])
        # Verify exact non-negativity across ALL c in [0, c_max] against certified e/E(4,6,c)!
        for c in range(c_max + 1):
            elo, ehi = spb.get_eb_verified(verified_eb, 4, 6, c)
            for et in (elo, ehi):
                assert lin_b + lin_a * c + quad_c2 * comb(c, 2) + sign_e * et >= 0, f"Unsound K2 weight at c={c}!"
        sc_i, D_sc = _sc_int_table(n, m, 6, q_min=3)
        D_w = math.lcm(lin_b.denominator, lin_a.denominator, quad_c2.denominator, sign_e.denominator)
        ib, ia, iq2, ie = int(lin_b * D_w), int(lin_a * D_w), int(quad_c2 * D_w), int(sign_e * D_w)
        denom = 2 * D_z * D_sc * D_w
        acc_o = [0] * n_orb
        for h, masks in enumerate(masks_all):
            dB = [0, 0]; dA = [0, 0, 0]; dQ = [0, 0, 0, 0]; dE = [0, 0, 0, 0]
            for u0 in range(m):
                m0 = masks[u0]
                for u1 in range(m):
                    if u0 == u1 or not ((m0 >> u1) & 1): continue
                    m1 = masks[u1]
                    rest = [w for w in range(m) if w != u0 and w != u1]
                    pats = [((m0 >> w) & 1) | (((m1 >> w) & 1) << 1) for w in rest]
                    commons = [i for i in range(6) if pats[i] == 3]
                    if ib:
                        for i1 in range(6):
                            p1 = pats[i1]; Zp1 = Z_wt[p1]
                            dB[0] += Zp1[p1]
                            for i2 in range(6):
                                if i2 != i1:
                                    p2 = pats[i2]
                                    if p1 <= p2: dB[1] += Zp1[p2]
                    if ia and commons:
                        for i0 in commons:
                            for i1 in range(6):
                                p1 = pats[i1]; Zp1 = Z_wt[p1]
                                s01 = 1 if i1 == i0 else 2
                                for i2 in range(6):
                                    p2 = pats[i2]
                                    if p1 > p2: continue
                                    dA[(s01 if (i2 == i0 or i2 == i1) else (s01 + 1)) - 1] += Zp1[p2]
                    if (iq2 or ie) and len(commons) >= 2:
                        nc = len(commons)
                        for a_i in range(nc):
                            i0 = commons[a_i]; v0 = rest[i0]; mv0 = masks[v0]
                            for b_i in range(a_i + 1, nc):
                                j0 = commons[b_i]; v1 = rest[j0]
                                is_ed = (mv0 >> v1) & 1
                                if not iq2 and not is_ed:
                                    continue
                                for i1 in range(6):
                                    p1 = pats[i1]; Zp1 = Z_wt[p1]
                                    s3 = 2 if (i1 == i0 or i1 == j0) else 3
                                    for i2 in range(6):
                                        p2 = pats[i2]
                                        if p1 > p2: continue
                                        di = (s3 if (i2 == i0 or i2 == j0 or i2 == i1) else (s3 + 1)) - 1
                                        zw = Zp1[p2]
                                        if iq2: dQ[di] += zw
                                        if is_ed and ie: dE[di] += zw
            num = 0
            if ib: num += ib * (sc_i[3] * dB[0] + sc_i[4] * dB[1])
            if ia: num += ia * (sc_i[3] * dA[0] + sc_i[4] * dA[1] + sc_i[5] * dA[2])
            if iq2: num += iq2 * (sc_i[4] * dQ[1] + sc_i[5] * dQ[2] + sc_i[6] * dQ[3])
            if ie: num += ie * (sc_i[4] * dE[1] + sc_i[5] * dE[2] + sc_i[6] * dE[3])
            if num:
                o = orb_of[h]
                acc_o[o] += (2 if orb_sz[o] == 1 else 1) * num
        return [Fraction(v, denom) if v else Fraction(0) for v in acc_o]

    raise AssertionError(f"Unknown common_nbhd_localized subkind: {subkind}")


# --- 4.4 Family 4: higher_anchor_localized (42 blocks) ---
def _iter_ha_family(m: int, masks: List[int], fam_key: tuple):
    kind = fam_key[0]
    if kind == "K3":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    for p0, p1, p2 in permutations((a, b, c)):
                        m0, m1, m2 = masks[p0], masks[p1], masks[p2]
                        cnt = [0] * 8; uv = []
                        for w in range(m):
                            if w == p0 or w == p1 or w == p2: continue
                            p = ((m0 >> w) & 1) | (((m1 >> w) & 1) << 1) | (((m2 >> w) & 1) << 2)
                            cnt[p] += 1
                            if p == 7: uv.append(w)
                        yield cnt, uv
    elif kind == "K2K1":
        stratum = fam_key[1]
        for u0 in range(m):
            m0 = masks[u0]
            for u1 in range(m):
                if u0 == u1 or not ((m0 >> u1) & 1): continue
                m1 = masks[u1]
                for w in range(m):
                    if w == u0 or w == u1: continue
                    if stratum is not None and ((m0 >> w) & 1) + ((m1 >> w) & 1) != stratum: continue
                    mw = masks[w]; cnt = [0] * 8; uv = []
                    for z in range(m):
                        if z == u0 or z == u1 or z == w: continue
                        p = ((m0 >> z) & 1) | (((m1 >> z) & 1) << 1) | (((mw >> z) & 1) << 2)
                        cnt[p] += 1
                        if p == 3: uv.append(z)
                    yield cnt, uv
    elif kind == "K4_S4":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    mabc = mab & masks[c]
                    for d in range(c + 1, m):
                        if not ((mabc >> d) & 1): continue
                        abcd = (1 << a) | (1 << b) | (1 << c) | (1 << d)
                        cnt = [0] * 5; uv = []
                        for w in range(m):
                            if (abcd >> w) & 1: continue
                            p = (masks[w] & abcd).bit_count()
                            cnt[p] += 1
                            if p == 4: uv.append(w)
                        yield cnt, uv
    elif kind == "K4_FULL":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    mabc = mab & masks[c]
                    for d in range(c + 1, m):
                        if not ((mabc >> d) & 1): continue
                        for p0, p1, p2, p3 in permutations((a, b, c, d)):
                            m0, m1, m2, m3 = masks[p0], masks[p1], masks[p2], masks[p3]
                            cnt = [0] * 16; uv = []
                            for w in range(m):
                                if w == p0 or w == p1 or w == p2 or w == p3: continue
                                p = ((m0 >> w) & 1) | (((m1 >> w) & 1) << 1) | (((m2 >> w) & 1) << 2) | (((m3 >> w) & 1) << 3)
                                cnt[p] += 1
                                if p == 15: uv.append(w)
                            yield cnt, uv
    elif kind == "K3K1":
        stratum = fam_key[1]
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    abc = (1 << a) | (1 << b) | (1 << c)
                    for u in range(m):
                        if (abc >> u) & 1: continue
                        if stratum is not None and (masks[u] & abc).bit_count() != stratum: continue
                        mu = masks[u]; abcu = abc | (1 << u)
                        cnt = [0] * 8; uv = []
                        for w in range(m):
                            if (abcu >> w) & 1: continue
                            p = (masks[w] & abc).bit_count() + (((mu >> w) & 1) << 2)
                            cnt[p] += 1
                            if p == 3: uv.append(w)
                        yield cnt, uv
    elif kind == "K2I2":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                ab = (1 << a) | (1 << b)
                for c in range(m):
                    if (ab >> c) & 1: continue
                    mc = masks[c]
                    for d in range(c + 1, m):
                        if (ab >> d) & 1 or ((mc >> d) & 1): continue
                        cd = (1 << c) | (1 << d); abcd = ab | cd
                        cnt = [0] * 9; uv = []
                        for w in range(m):
                            if (abcd >> w) & 1: continue
                            mw = masks[w]
                            p = (mw & ab).bit_count() * 3 + (mw & cd).bit_count()
                            cnt[p] += 1
                            if p == 6: uv.append(w)
                        yield cnt, uv
    elif kind == "K4K1":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    mabc = mab & masks[c]
                    for d in range(c + 1, m):
                        if not ((mabc >> d) & 1): continue
                        abcd = (1 << a) | (1 << b) | (1 << c) | (1 << d)
                        for u in range(m):
                            if (abcd >> u) & 1: continue
                            mu = masks[u]; abcdu = abcd | (1 << u)
                            cnt = [0] * 10; uv = []
                            for w in range(m):
                                if (abcdu >> w) & 1: continue
                                p = (masks[w] & abcd).bit_count() + 5 * ((mu >> w) & 1)
                                cnt[p] += 1
                                if p == 4: uv.append(w)
                            yield cnt, uv
    elif kind == "K3I2":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    abc = (1 << a) | (1 << b) | (1 << c)
                    for u in range(m):
                        if (abc >> u) & 1: continue
                        mu = masks[u]
                        for v in range(u + 1, m):
                            if (abc >> v) & 1 or ((mu >> v) & 1): continue
                            uv_b = (1 << u) | (1 << v); all5 = abc | uv_b
                            cnt = [0] * 12; uv = []
                            for w in range(m):
                                if (all5 >> w) & 1: continue
                                mw = masks[w]
                                p = (mw & abc).bit_count() * 3 + (mw & uv_b).bit_count()
                                cnt[p] += 1
                                if p == 9: uv.append(w)
                            yield cnt, uv
    else:
        raise ValueError(f"Unknown higher_anchor family: {fam_key}")


_HA_SPEC_TABLE = {
    "K3": (3, 8, 7, (3, 6)),
    "K2K1": (3, 8, 3, (4, 5)),
    "K4_S4": (4, 5, 4, (2, 6)),
    "K4_FULL": (4, 16, 15, (2, 6)),
    "K3K1": (4, 8, 3, (3, 5)),
    "K2I2": (4, 9, 6, (4, 4)),
    "K4K1": (5, 10, 4, (2, 5)),
    "K3I2": (5, 12, 9, (3, 4)),
}


def _contract_higher_anchor(n: int, masks_all: List[List[int]], orb_of: List[int], orb_sz: List[int],
                            meta: dict, Z: List[List[Fraction]], R_up: dict, verified_eb: dict) -> List[Fraction]:
    m = 8
    fam_key = tuple(meta["fam_key"])
    k, dim, t_pat, sub_st = _HA_SPEC_TABLE[fam_key[0]]
    assert len(Z) == dim
    fb = ev.parse_exact(meta["lin_b"]); fa = ev.parse_exact(meta["lin_a"])
    fq2 = ev.parse_exact(meta["quad_c2"]); fe = ev.parse_exact(meta["sign_e"])

    # Verify exact non-negativity of weight across ALL valid c in [0, R_up(sub_st) - 1]!
    c_cap = min(n - k, R_up[sub_st] - 1) if sub_st[0] >= 3 else (sub_st[1] - 1)
    for c in range(c_cap + 1):
        if fe != 0:
            elo, ehi = spb.get_eb_verified(verified_eb, sub_st[0], sub_st[1], c)
            for et in (elo, ehi):
                assert fb + fa * c + fq2 * comb(c, 2) + fe * et >= 0, f"Unsound higher-anchor weight on {fam_key} c={c}!"
        else:
            assert fb + fa * c + fq2 * comb(c, 2) >= 0, f"Unsound higher-anchor weight on {fam_key} c={c}!"

    has_qe = (fq2 != 0 or fe != 0)
    max_q = (k + 4) if has_qe else ((k + 3) if fa != 0 else (k + 2))
    assert max_q <= m
    sc_i, D_sc = _sc_int_table(n, m, max_q, q_min=k + 1)
    D_w = math.lcm(fb.denominator, fa.denominator, fq2.denominator, fe.denominator)
    ib, ia, iq2, ie = int(fb * D_w), int(fa * D_w), int(fq2 * D_w), int(fe * D_w)
    Z_wt, D_z = _Z_to_int_wt(Z)
    denom = 2 * D_z * D_sc * D_w
    acc_o = [0] * len(orb_sz)

    for h, masks in enumerate(masks_all):
        dB0 = dB1 = 0
        dA0 = dA1 = dA2 = 0
        dQ1 = dQ2 = dQ3 = 0
        dE1 = dE2 = dE3 = 0
        for cnt, u_verts in _iter_ha_family(m, masks, fam_key):
            ct = cnt[t_pat]
            if ib:
                for a in range(dim):
                    ca = cnt[a]
                    if not ca: continue
                    Za = Z_wt[a]
                    dB0 += ca * Za[a]
                    if ca >= 2: dB1 += ca * (ca - 1) * Za[a]
                    for b in range(a + 1, dim):
                        cb = cnt[b]
                        if cb: dB1 += ca * cb * Za[b]
            if ia and ct > 0:
                for a in range(dim):
                    ca = cnt[a]
                    if not ca: continue
                    Za = Z_wt[a]
                    if a == t_pat:
                        dA0 += ct * Za[a]
                        if ct >= 2: dA1 += 3 * ct * (ct - 1) * Za[a]
                        if ct >= 3: dA2 += ct * (ct - 1) * (ct - 2) * Za[a]
                    else:
                        dA1 += ca * ct * Za[a]
                        if ca >= 2: dA2 += ca * (ca - 1) * ct * Za[a]
                    for b in range(a + 1, dim):
                        cb = cnt[b]
                        if not cb: continue
                        if a == t_pat:
                            dA1 += ct * cb * Za[b]
                            if ct >= 2: dA2 += ct * (ct - 1) * cb * Za[b]
                        elif b == t_pat:
                            dA1 += ca * ct * Za[b]
                            if ct >= 2: dA2 += ca * ct * (ct - 1) * Za[b]
                        else:
                            dA2 += ca * cb * ct * Za[b]
            if (iq2 or ie) and ct >= 2:
                c2 = (ct * (ct - 1)) >> 1
                eu = 0
                if ie:
                    for i1 in range(ct):
                        mu1 = masks[u_verts[i1]]
                        for i2 in range(i1 + 1, ct):
                            if (mu1 >> u_verts[i2]) & 1:
                                eu += 1
                if not iq2 and not eu:
                    continue
                q_t1 = q_t2 = q_t3 = 0
                for a in range(dim):
                    ca = cnt[a]
                    if not ca: continue
                    Za = Z_wt[a]
                    if a == t_pat:
                        q_t1 += 4 * Za[a]
                        if ct >= 3: q_t2 += 5 * (ct - 2) * Za[a]
                        if ct >= 4: q_t3 += (ct - 2) * (ct - 3) * Za[a]
                    else:
                        q_t2 += ca * Za[a]
                        if ca >= 2: q_t3 += ca * (ca - 1) * Za[a]
                    for b in range(a + 1, dim):
                        cb = cnt[b]
                        if not cb: continue
                        if a == t_pat:
                            q_t2 += 2 * cb * Za[b]
                            if ct >= 3: q_t3 += (ct - 2) * cb * Za[b]
                        elif b == t_pat:
                            q_t2 += 2 * ca * Za[b]
                            if ct >= 3: q_t3 += (ct - 2) * ca * Za[b]
                        else:
                            q_t3 += ca * cb * Za[b]
                if iq2:
                    dQ1 += c2 * q_t1; dQ2 += c2 * q_t2; dQ3 += c2 * q_t3
                if ie and eu:
                    dE1 += eu * q_t1; dE2 += eu * q_t2; dE3 += eu * q_t3
        num = 0
        if ib: num += ib * (sc_i[k + 1] * dB0 + sc_i[k + 2] * dB1)
        if ia: num += ia * (sc_i[k + 1] * dA0 + sc_i[k + 2] * dA1 + sc_i[k + 3] * dA2)
        if iq2: num += iq2 * (sc_i[k + 2] * dQ1 + sc_i[k + 3] * dQ2 + sc_i[k + 4] * dQ3)
        if ie: num += ie * (sc_i[k + 2] * dE1 + sc_i[k + 3] * dE2 + sc_i[k + 4] * dE3)
        if num:
            o = orb_of[h]
            acc_o[o] += (2 if orb_sz[o] == 1 else 1) * num
    return [Fraction(v, denom) if v else Fraction(0) for v in acc_o]


# --- 4.5 & 4.7 Universal Stirling/Set-Partition Exact Contraction (Near-Clique & Anti-Color) ---
def _gen_set_partitions(n_el):
    if n_el == 0:
        return [()]
    out = []
    for part in _gen_set_partitions(n_el - 1):
        for i in range(len(part)):
            out.append(part[:i] + (part[i] + (n_el - 1,),) + part[i + 1:])
        out.append(part + ((n_el - 1,),))
    return out


_PARTS_4 = _gen_set_partitions(4)
assert len(_PARTS_4) == 15

_K5_9_MAP = {(0, 4): 0, (1, 3): 1, (0, 3): 2, (1, 2): 3, (0, 2): 4, (1, 1): 5, (0, 1): 6, (1, 0): 7, (0, 0): 8}
_K5_15_MAP = {}
for _r0 in (0, 1):
    for _r1 in (0, 1):
        for _rr in range(4):
            if _r0 == 1 and _r1 == 1 and _rr == 3:
                continue
            _K5_15_MAP[(_r0, _r1, _rr)] = len(_K5_15_MAP)

_S4_PERM16 = [
    [((t >> pm[0]) & 1) | (((t >> pm[1]) & 1) << 1) | (((t >> pm[2]) & 1) << 2) | (((t >> pm[3]) & 1) << 3)
     for t in range(16)]
    for pm in permutations(range(4))
]


def _accum_cnt_linear_dot(cnt: List[int], D: int, c0: int, w1_nz: List[Tuple[int, int]], Z_wt: List[List[int]], dq: List[int]):
    if c0:
        for a in range(D):
            ca = cnt[a]
            if not ca: continue
            Za = Z_wt[a]
            dq[0] += c0 * ca * Za[a]
            if ca >= 2: dq[1] += c0 * ca * (ca - 1) * Za[a]
            for b in range(a + 1, D):
                cb = cnt[b]
                if cb: dq[1] += c0 * ca * cb * Za[b]
    for p, wp in w1_nz:
        cp = cnt[p]
        if not cp: continue
        for a in range(D):
            ca = cnt[a]
            if not ca: continue
            Za = Z_wt[a]
            if a == p:
                dq[0] += wp * cp * Za[a]
                if cp >= 2: dq[1] += wp * 3 * cp * (cp - 1) * Za[a]
                if cp >= 3: dq[2] += wp * cp * (cp - 1) * (cp - 2) * Za[a]
            else:
                dq[1] += wp * ca * cp * Za[a]
                if ca >= 2: dq[2] += wp * ca * (ca - 1) * cp * Za[a]
            for b in range(a + 1, D):
                cb = cnt[b]
                if not cb: continue
                if a == p:
                    dq[1] += wp * cp * cb * Za[b]
                    if cp >= 2: dq[2] += wp * cp * (cp - 1) * cb * Za[b]
                elif b == p:
                    dq[1] += wp * ca * cp * Za[b]
                    if cp >= 2: dq[2] += wp * ca * cp * (cp - 1) * Za[b]
                else:
                    dq[2] += wp * ca * cb * cp * Za[b]


def _accum_cnt_quad_dot(cnt: List[int], D: int, c0_1: int, w1_nz: List[Tuple[int, int]],
                        c0_2: int, w2_nz: List[Tuple[int, int]], Z_wt: List[List[int]], dq: List[int]):
    lin_map = {}
    for p, wp in w1_nz:
        if c0_2: lin_map[p] = lin_map.get(p, 0) + c0_2 * wp
    for r, wr in w2_nz:
        if c0_1: lin_map[r] = lin_map.get(r, 0) + c0_1 * wr
    _accum_cnt_linear_dot(cnt, D, c0_1 * c0_2, [(p, v) for p, v in lin_map.items() if v != 0], Z_wt, dq)

    pr_map = {}
    for p, wp in w1_nz:
        if not cnt[p]: continue
        for r, wr in w2_nz:
            if not cnt[r]: continue
            key = (p, r) if p <= r else (r, p)
            pr_map[key] = pr_map.get(key, 0) + wp * wr

    nz_types = [a for a in range(D) if cnt[a] > 0]
    for (p, r), wpr in pr_map.items():
        if wpr == 0: continue
        for ia, a in enumerate(nz_types):
            Za = Z_wt[a]
            for ib in range(ia, len(nz_types)):
                b = nz_types[ib]
                zw = Za[b]
                if zw == 0: continue
                tup = (a, b, p, r)
                for part in _PARTS_4:
                    u = len(part)
                    ok = True
                    t_counts = {}
                    for blk in part:
                        t0 = tup[blk[0]]
                        for idx_m in blk[1:]:
                            if tup[idx_m] != t0:
                                ok = False; break
                        if not ok: break
                        t_counts[t0] = t_counts.get(t0, 0) + 1
                    if not ok: continue
                    ways = 1
                    for t_v, mult in t_counts.items():
                        ct = cnt[t_v]
                        if ct < mult: ways = 0; break
                        for step_k in range(mult):
                            ways *= (ct - step_k)
                    if ways:
                        dq[u - 1] += wpr * ways * zw


def _iter_near_clique_cnts(masks: List[int], m: int, fam: str):
    if fam in ("K5_5", "K5_9", "K5_15"):
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    mabc = mab & masks[c]
                    for d in range(c + 1, m):
                        if not ((mabc >> d) & 1): continue
                        mabcd = mabc & masks[d]
                        for e in range(d + 1, m):
                            if not ((mabcd >> e) & 1): continue
                            K = (a, b, c, d, e)
                            kbits = (1 << a) | (1 << b) | (1 << c) | (1 << d) | (1 << e)
                            rest = [w for w in range(m) if not ((kbits >> w) & 1)]
                            tds = [(masks[w] & kbits).bit_count() for w in rest]
                            if fam == "K5_5":
                                cnt = [0] * 5
                                for td in tds:
                                    if td < 5: cnt[4 - td] += 1
                                yield cnt
                            elif fam == "K5_9":
                                for v0 in K:
                                    mv0 = masks[v0]; cnt = [0] * 9
                                    for w, td in zip(rest, tds):
                                        r0 = (mv0 >> w) & 1
                                        tid = _K5_9_MAP.get((r0, td - r0), -1)
                                        if tid >= 0: cnt[tid] += 1
                                    yield cnt
                            else:
                                for i0 in range(5):
                                    mv0 = masks[K[i0]]
                                    for i1 in range(5):
                                        if i0 == i1: continue
                                        mv1 = masks[K[i1]]; cnt = [0] * 15
                                        for w, td in zip(rest, tds):
                                            r0 = (mv0 >> w) & 1; r1 = (mv1 >> w) & 1
                                            tid = _K5_15_MAP.get((r0, r1, td - r0 - r1), -1)
                                            if tid >= 0: cnt[tid] += 1
                                        yield cnt
    elif fam == "K5me_16":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    mabc = mab & masks[c]
                    cn = [w for w in range(m) if (mabc >> w) & 1]
                    if len(cn) < 2: continue
                    abc_b = (1 << a) | (1 << b) | (1 << c)
                    for iu in range(len(cn)):
                        u = cn[iu]; mu = masks[u]
                        for iv in range(iu + 1, len(cn)):
                            v = cn[iv]
                            if (mu >> v) & 1: continue
                            mv = masks[v]
                            kbits = abc_b | (1 << u) | (1 << v)
                            rest = [w for w in range(m) if not ((kbits >> w) & 1)]
                            rabc = [(masks[w] & abc_b).bit_count() for w in rest]
                            for xm, ym in ((mu, mv), (mv, mu)):
                                cnt = [0] * 16
                                for w, ra in zip(rest, rabc):
                                    cnt[(((xm >> w) & 1) << 3) | (((ym >> w) & 1) << 2) | ra] += 1
                                yield cnt
    else:
        raise ValueError(fam)


def _iter_anticolor_cnts(masks: List[int], m: int, fam: str):
    if fam == "K4_5":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    mabc = mab & masks[c]
                    for d in range(c + 1, m):
                        if not ((mabc >> d) & 1): continue
                        kb = (1 << a) | (1 << b) | (1 << c) | (1 << d)
                        cnt = [0] * 5
                        for w in range(m):
                            if (kb >> w) & 1: continue
                            cnt[4 - (masks[w] & kb).bit_count()] += 1
                        yield cnt
    elif fam == "K4_16_s4":
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    mabc = mab & masks[c]
                    for d in range(c + 1, m):
                        if not ((mabc >> d) & 1): continue
                        kb = (1 << a) | (1 << b) | (1 << c) | (1 << d)
                        mb, mc, md = masks[b], masks[c], masks[d]
                        cnt = [0] * 16
                        for w in range(m):
                            if (kb >> w) & 1: continue
                            p = ((ma >> w) & 1) | (((mb >> w) & 1) << 1) | (((mc >> w) & 1) << 2) | (((md >> w) & 1) << 3)
                            cnt[p] += 1
                        yield cnt
    elif fam in ("K4u_st0_10", "K4u_st0_16", "K4u_st1_10", "K4u_st1_16", "K4u_st2_18"):
        st_req = int(fam.split("_st")[1][0])
        mode = fam.split("_")[-1]
        for a in range(m):
            ma = masks[a]
            for b in range(a + 1, m):
                if not ((ma >> b) & 1): continue
                mab = ma & masks[b]
                for c in range(b + 1, m):
                    if not ((mab >> c) & 1): continue
                    mabc = mab & masks[c]
                    for d in range(c + 1, m):
                        if not ((mabc >> d) & 1): continue
                        K = (a, b, c, d); kb = (1 << a) | (1 << b) | (1 << c) | (1 << d)
                        for u in range(m):
                            if (kb >> u) & 1: continue
                            mu = masks[u]
                            if (mu & kb).bit_count() != st_req: continue
                            kbu = kb | (1 << u)
                            rest = [w for w in range(m) if not ((kbu >> w) & 1)]
                            tds = [(masks[w] & kb).bit_count() for w in rest]
                            if mode == "10":
                                cnt = [0] * 10
                                for w, td in zip(rest, tds):
                                    cnt[(4 - td) * 2 + (1 - ((mu >> w) & 1))] += 1
                                yield cnt
                            elif mode == "16":
                                v0_list = K if st_req == 0 else [v for v in K if (mu >> v) & 1]
                                for v0 in v0_list:
                                    mv0 = masks[v0]; cnt = [0] * 16
                                    for w, td in zip(rest, tds):
                                        r0 = (mv0 >> w) & 1; rr = td - r0
                                        cnt[((3 - rr) * 2 + (1 - r0)) * 2 + (1 - ((mu >> w) & 1))] += 1
                                    yield cnt
                            else:
                                b01 = mu & kb; cnt = [0] * 18
                                for w, td in zip(rest, tds):
                                    r01 = (masks[w] & b01).bit_count(); r23 = td - r01
                                    cnt[((2 - r01) * 3 + (2 - r23)) * 2 + (1 - ((mu >> w) & 1))] += 1
                                yield cnt
    else:
        raise ValueError(fam)


def _contract_zero_axiom_shell(n: int, masks_all: List[List[int]], orb_of: List[int], orb_sz: List[int],
                               meta: dict, Z: List[List[Fraction]], is_anticolor: bool) -> List[Fraction]:
    """Contract near_clique_zero_axiom (13 blocks) or anticolor_shell_zero_axiom (9 blocks)."""
    m = 8
    fam = meta["family"]; D = int(meta["dim"]); k = int(meta["k"]); max_q = int(meta["max_q"])
    assert len(Z) == D and max_q == 8
    # Verify 100% zero-axiom non-negativity of linear / quadratic weight on (K_6, I_6)-free graphs!
    if not is_anticolor:
        assert meta["wtype"] == "lin" and k == 5
        c0 = int(meta["c0"]); w1_nz = [(int(p), int(w)) for p, w in meta["w1"]]
        if fam == "K5_5": assert c0 == 20 and w1_nz == [(0, -1)]
        elif fam == "K5_9": assert (c0, w1_nz) in ((20, [(0, -1), (1, -1)]), (16, [(1, -1)]), (4, [(0, -1)]))
        elif fam == "K5_15":
            iu0 = _K5_15_MAP[(0, 1, 3)]; iu1 = _K5_15_MAP[(1, 0, 3)]; iu234 = _K5_15_MAP[(1, 1, 2)]
            assert (c0, w1_nz) in ((20, [(iu0, -1), (iu1, -1), (iu234, -1)]), (12, [(iu234, -1)]),
                                   (8, [(iu0, -1), (iu1, -1)]), (4, [(iu0, -1)]))
        elif fam == "K5me_16":
            assert (c0, w1_nz) in ((10, [(15, -2), (11, -1), (7, -1)]), (5, [(15, -1), (11, -1)]),
                                   (8, [(11, -1), (7, -1)]), (4, [(11, -1)]), (5, [(15, -1)]))
    else:
        if meta["wtype"] == "lin":
            assert k == 5 and int(meta["c0"]) == 5 and [(int(p), int(w)) for p, w in meta["w1"]] == [(0, -1), (1, -1)]
        else:
            assert k == 4 and int(meta["c0_1"]) == 5 and int(meta["c0_2"]) == 0
            w1_nz = [(int(p), int(w)) for p, w in meta["w1"]]
            w2_nz = [(int(p), int(w)) for p, w in meta["w2"]]
            assert w1_nz in ([(0, -1)], [(15, -1)]) and all(w > 0 for _, w in w2_nz)

    sc_i, D_sc = _sc_int_table(n, m, max_q, q_min=k + 1)
    # For K4_16_s4, pre-symmetrize Z over all 24 S_4 perms: <Z, sum_p P_p B P_p^T> = <sum_p P_p^T Z P_p, B>!
    if fam == "K4_16_s4":
        # Moving the 24 anchor relabelings into Z requires the scalar weight
        # to be invariant too. The first factor counts an invariant shell.
        weights = [0] * 16
        for pattern, weight in meta["w2"]:
            assert 0 <= pattern < 16
            weights[pattern] += weight
        assert all(weights[i] == weights[perm[i]] for perm in _S4_PERM16 for i in range(16)), (
            "The K4 weight must be invariant under all 24 anchor relabelings")
        Z_sym = [[Fraction(0)] * 16 for _ in range(16)]
        for pm in _S4_PERM16:
            for i in range(16):
                pi = pm[i]
                for j in range(16):
                    Z_sym[pi][pm[j]] += Z[i][j]
        Z_wt, D_z = _Z_to_int_wt(Z_sym)
    else:
        Z_wt, D_z = _Z_to_int_wt(Z)

    denom = 2 * D_z * D_sc
    acc_o = [0] * len(orb_sz)
    wtype = meta["wtype"]
    if wtype == "lin":
        c0 = int(meta["c0"]); w1_nz = [(int(p), int(w)) for p, w in meta["w1"]]
    else:
        c0_1 = int(meta["c0_1"]); w1_nz = [(int(p), int(w)) for p, w in meta["w1"]]
        c0_2 = int(meta["c0_2"]); w2_nz = [(int(p), int(w)) for p, w in meta["w2"]]

    for h, masks in enumerate(masks_all):
        dq = [0, 0, 0, 0]
        it = _iter_anticolor_cnts(masks, m, fam) if is_anticolor else _iter_near_clique_cnts(masks, m, fam)
        for cnt in it:
            if wtype == "lin":
                _accum_cnt_linear_dot(cnt, D, c0, w1_nz, Z_wt, dq)
            else:
                _accum_cnt_quad_dot(cnt, D, c0_1, w1_nz, c0_2, w2_nz, Z_wt, dq)
        num = 0
        for u in range(1, 5):
            if k + u <= max_q and dq[u - 1]:
                num += sc_i[k + u] * dq[u - 1]
        if num:
            o = orb_of[h]
            acc_o[o] += (2 if orb_sz[o] == 1 else 1) * num
    return [Fraction(v, denom) if v else Fraction(0) for v in acc_o]


# --- 4.6 & 4.8 Families 6 & 8: higher_order_q8_localized (15) & z2_s4_discreteness_localized (17) ---
def _make_pair_lut(nt):
    lut = {}; idx = 0
    for i in range(nt):
        for j in range(i, nt):
            lut[(i, j)] = lut[(j, i)] = idx
            idx += 1
    return lut


_P4 = _make_pair_lut(4)
_P6 = _make_pair_lut(6)
_P8 = _make_pair_lut(8)

# S_3 split of 72-dim K_3 ell=5 flags: 26 trivial + 24 (0,1)-antisym
_S3_PERMS = list(permutations((0, 1, 2)))
_S3_PERM72 = []
for _pm in _S3_PERMS:
    _mp = [0] * 72
    for _i in range(8):
        _pi = ((_i >> _pm[0]) & 1) | (((_i >> _pm[1]) & 1) << 1) | (((_i >> _pm[2]) & 1) << 2)
        for _j in range(_i, 8):
            _pj = ((_j >> _pm[0]) & 1) | (((_j >> _pm[1]) & 1) << 1) | (((_j >> _pm[2]) & 1) << 2)
            _b = _P8[(_i, _j)] * 2; _tb = _P8[(_pi, _pj)] * 2
            _mp[_b] = _tb; _mp[_b + 1] = _tb + 1
    _S3_PERM72.append(_mp)

_TRIV72_IDX = [-1] * 72
_nt = 0
for _p in range(72):
    if _TRIV72_IDX[_p] != -1: continue
    for _mp in _S3_PERM72: _TRIV72_IDX[_mp[_p]] = _nt
    _nt += 1
assert _nt == 26

_TAU72_01 = _S3_PERM72[_S3_PERMS.index((1, 0, 2))]
_ANTI72_SIGN = [0] * 72; _ANTI72_IDX = [-1] * 72; _ka = 0
for _p in range(72):
    _tp = _TAU72_01[_p]
    if _p < _tp:
        _ANTI72_SIGN[_p] = 1; _ANTI72_IDX[_p] = _ka
        _ANTI72_SIGN[_tp] = -1; _ANTI72_IDX[_tp] = _ka
        _ka += 1
assert _ka == 24

# Z_2 (bits 1 <-> 2) split of 72-dim k=3 ell=5 flags: 48 sym + 24 anti
_SWAP8_12 = [0, 1, 4, 5, 2, 3, 6, 7]
_TAU72_12 = [0] * 72
for _i in range(8):
    for _j in range(_i, 8):
        _b = _P8[(_i, _j)] * 2
        _tb = _P8[(_SWAP8_12[_i], _SWAP8_12[_j])] * 2
        _TAU72_12[_b] = _tb; _TAU72_12[_b + 1] = _tb + 1

_SYM48_IDX = [-1] * 72; _ANTI24_IDX = [-1] * 72; _ANTI24_SIGN = [0] * 72
_ns = 0; _na = 0
for _f in range(72):
    if _SYM48_IDX[_f] != -1: continue
    _tf = _TAU72_12[_f]
    if _tf == _f:
        _SYM48_IDX[_f] = _ns; _ns += 1
    else:
        _SYM48_IDX[_f] = _ns; _SYM48_IDX[_tf] = _ns; _ns += 1
        _ANTI24_IDX[_f] = _na; _ANTI24_SIGN[_f] = 1
        _ANTI24_IDX[_tf] = _na; _ANTI24_SIGN[_tf] = -1
        _na += 1
assert _ns == 48 and _na == 24


def _verify_k2_ell4_weight_sound(meta: dict, n: int, R_up: dict, verified_eb: dict):
    """Independently verify exact non-negativity of a K2_ell4 / I2_ell4 weight function."""
    d_max = min(n - 1, R_up[(5, 6)] - 1)
    d_min = max(0, n - R_up[(6, 5)])
    c_pp = min(n - 2, R_up[(4, 6)] - 1)
    c_pm = min(n - 2, R_up[(5, 5)] - 1)
    c_mm_red = min(n - 2, R_up[(6, 5)] - 1)
    if meta["wtype"] == "edge":
        fb = ev.parse_exact(meta["lin_b"]); fa = ev.parse_exact(meta["lin_a"]); fe = ev.parse_exact(meta["sign_e"])
        for c in range(c_pp + 1):
            elo, ehi = spb.get_eb_verified(verified_eb, 4, 6, c)
            for et in (elo, ehi):
                assert fb + fa * c + fe * et >= 0, f"Unsound K2_ell4 edge envelope at c={c}!"
    else:
        # Check BOTH linear factors (c0_1 + w1.c) >= 0 and (c0_2 + w2.c) >= 0 on every valid K2/I2!
        # pats on ordered (u0,u1): 0(--), 1(+-), 2(-+), 3(++)
        is_red = (meta["family"] == "K2_ell4")
        def check_lin_nonneg(c0, w):
            c0 = int(c0); w = [int(x) for x in w]
            # Allowed elementary nonnegative linear forms on red K_2 (or blue I_2):
            valid_forms = [
                (0, [1, 0, 0, 0]), (0, [0, 1, 0, 0]), (0, [0, 0, 1, 0]), (0, [0, 0, 0, 1]),
                (c_pm, [0, -1, 0, 0]), (c_pm, [0, 0, -1, 0]),
            ]
            if is_red:
                valid_forms.extend([
                    (c_pp, [0, 0, 0, -1]),
                    (c_mm_red, [-1, 0, 0, 0]),
                    (d_max - 1, [0, -1, 0, -1]),
                    (-(d_min - 1), [0, 1, 0, 1]),
                ])
            assert (c0, w) in valid_forms, f"Unrecognized K2/I2 linear factor: {(c0, w)} (is_red={is_red})"
        check_lin_nonneg(meta["c0_1"], meta["w1"])
        check_lin_nonneg(meta["c0_2"], meta["w2"])


def _contract_q8_and_z2(n: int, masks_all: List[List[int]], orb_of: List[int], orb_sz: List[int],
                        meta: dict, Z: List[List[Fraction]], R_up: dict, verified_eb: dict) -> List[Fraction]:
    """Contract higher_order_q8_localized (15) or z2_s4_discreteness_localized (17) blocks."""
    m = 8
    fam = meta["family"]
    dim = int(meta["dim"])
    assert len(Z) == dim
    sc_i, D_sc = _sc_int_table(n, m, 8, q_min=3)
    Z_wt, D_z = _Z_to_int_wt(Z)
    acc_o = [0] * len(orb_sz)

    if fam == "K2K1_ell5":
        c_max = int(meta["c_max"]); stratum = int(meta["stratum"])
        assert c_max == min(n - 3, R_up[(4, 5)] - 1) and dim == 42
        denom = 2 * D_z * D_sc
        for h, masks in enumerate(masks_all):
            dB = [0] * 9; dA = [0] * 9
            for a in range(m):
                ma = masks[a]
                for b in range(a + 1, m):
                    if not ((ma >> b) & 1): continue
                    ab = (1 << a) | (1 << b)
                    for w in range(m):
                        if w == a or w == b: continue
                        if ((ma >> w) & 1) + ((masks[b] >> w) & 1) != stratum: continue
                        abw = ab | (1 << w); mw = masks[w]
                        rest = [z for z in range(m) if not ((abw >> z) & 1)]
                        pats = {z: ((masks[z] & ab).bit_count() + 3 * ((mw >> z) & 1)) for z in rest}
                        u_bits = [1 << z for z in rest if pats[z] == 2]
                        pairs = []
                        nr = len(rest)
                        for i in range(nr):
                            zi = rest[i]; pzi = pats[zi]; mzi = masks[zi]
                            for j in range(i + 1, nr):
                                zj = rest[j]
                                pairs.append((_P6[(pzi, pats[zj])] * 2 + ((mzi >> zj) & 1), (1 << zi) | (1 << zj)))
                        for pi, mi in pairs:
                            Zpi = Z_wt[pi]
                            for pj, mj in pairs:
                                if pi > pj: continue
                                zw = Zpi[pj]
                                if not zw: continue
                                u12 = mi | mj
                                dB[3 + u12.bit_count()] += zw
                                for ub in u_bits:
                                    dA[3 + (u12 | ub).bit_count()] += zw
            num = sum(sc_i[q] * (c_max * dB[q] - dA[q]) for q in range(5, 9))
            if num:
                o = orb_of[h]
                acc_o[o] += (2 if orb_sz[o] == 1 else 1) * num
        return [Fraction(v, denom) if v else Fraction(0) for v in acc_o]

    if fam == "K3_ell5_triv":
        c_max = int(meta["c_max"])
        assert c_max == min(n - 3, R_up[(3, 6)] - 1) and dim == 26
        denom = 2 * D_z * D_sc
        for h, masks in enumerate(masks_all):
            dB = [0] * 9; dA = [0] * 9
            for a in range(m):
                ma = masks[a]
                for b in range(a + 1, m):
                    if not ((ma >> b) & 1): continue
                    mab = ma & masks[b]
                    for c in range(b + 1, m):
                        if not ((mab >> c) & 1): continue
                        abc = (1 << a) | (1 << b) | (1 << c)
                        rest = [w for w in range(m) if not ((abc >> w) & 1)]
                        mb, mc = masks[b], masks[c]
                        pats = {w: (((ma >> w) & 1) | (((mb >> w) & 1) << 1) | (((mc >> w) & 1) << 2)) for w in rest}
                        u_bits = [1 << w for w in rest if pats[w] == 7]
                        pairs = []
                        nr = len(rest)
                        for i in range(nr):
                            wi = rest[i]; pwi = pats[wi]; mwi = masks[wi]
                            for j in range(i + 1, nr):
                                wj = rest[j]
                                p72 = _P8[(pwi, pats[wj])] * 2 + ((mwi >> wj) & 1)
                                pairs.append((_TRIV72_IDX[p72], (1 << wi) | (1 << wj)))
                        for pi, mi in pairs:
                            Zpi = Z_wt[pi]
                            for pj, mj in pairs:
                                if pi > pj: continue
                                zw = Zpi[pj]
                                if not zw: continue
                                u12 = mi | mj
                                dB[3 + u12.bit_count()] += zw
                                for ub in u_bits:
                                    dA[3 + (u12 | ub).bit_count()] += zw
            num = sum(sc_i[q] * (c_max * dB[q] - dA[q]) for q in range(5, 9))
            if num:
                o = orb_of[h]
                acc_o[o] += (2 if orb_sz[o] == 1 else 1) * num
        return [Fraction(v, denom) if v else Fraction(0) for v in acc_o]

    if fam == "K3_ell5_anti":
        c_max = int(meta["c_max"])
        assert c_max == min(n - 3, R_up[(3, 6)] - 1) and dim == 24
        denom = 2 * D_z * D_sc
        for h, masks in enumerate(masks_all):
            dB = [0] * 9; dA = [0] * 9
            for a in range(m):
                ma = masks[a]
                for b in range(a + 1, m):
                    if not ((ma >> b) & 1): continue
                    mab = ma & masks[b]
                    for c in range(b + 1, m):
                        if not ((mab >> c) & 1): continue
                        abc = (1 << a) | (1 << b) | (1 << c)
                        rest = [w for w in range(m) if not ((abc >> w) & 1)]
                        nr = len(rest)
                        for p0, p1, p2 in permutations((a, b, c)):
                            mp0, mp1, mp2 = masks[p0], masks[p1], masks[p2]
                            pats = {w: (((mp0 >> w) & 1) | (((mp1 >> w) & 1) << 1) | (((mp2 >> w) & 1) << 2)) for w in rest}
                            u_bits = [1 << w for w in rest if pats[w] == 7]
                            apairs = []
                            for i in range(nr):
                                wi = rest[i]; pwi = pats[wi]; mwi = masks[wi]
                                for j in range(i + 1, nr):
                                    wj = rest[j]
                                    p72 = _P8[(pwi, pats[wj])] * 2 + ((mwi >> wj) & 1)
                                    sgn = _ANTI72_SIGN[p72]
                                    if sgn:
                                        apairs.append((_ANTI72_IDX[p72], sgn, (1 << wi) | (1 << wj)))
                            for ki, si, mi in apairs:
                                Zki = Z_wt[ki]
                                for kj, sj, mj in apairs:
                                    if ki > kj: continue
                                    zw = Zki[kj]
                                    if not zw: continue
                                    v_add = (si * sj) * zw
                                    u12 = mi | mj
                                    dB[3 + u12.bit_count()] += v_add
                                    for ub in u_bits:
                                        dA[3 + (u12 | ub).bit_count()] += v_add
            num = sum(sc_i[q] * (c_max * dB[q] - dA[q]) for q in range(5, 9))
            if num:
                o = orb_of[h]
                acc_o[o] += (2 if orb_sz[o] == 1 else 1) * num
        return [Fraction(v, denom) if v else Fraction(0) for v in acc_o]

    if fam in ("K2_ell4", "I2_ell4"):
        assert dim == 20
        _verify_k2_ell4_weight_sound(meta, n, R_up, verified_eb)
        edge_req = 1 if fam == "K2_ell4" else 0
        is_edge = (meta["wtype"] == "edge")
        if is_edge:
            fb = ev.parse_exact(meta["lin_b"]); fa = ev.parse_exact(meta["lin_a"]); fe = ev.parse_exact(meta["sign_e"])
            Dw = math.lcm(fb.denominator, fa.denominator, fe.denominator)
            ib, ia, ie = int(fb * Dw), int(fa * Dw), int(fe * Dw)
            denom = 2 * D_z * D_sc * Dw
        else:
            c0_1 = int(meta["c0_1"]); w1 = [int(x) for x in meta["w1"]]
            c0_2 = int(meta["c0_2"]); w2 = [int(x) for x in meta["w2"]]
            c00 = c0_1 * c0_2
            lin_w = [c0_2 * w1[p] + c0_1 * w2[p] for p in range(4)]
            pq_pairs = []
            for p in range(4):
                for q_p in range(4):
                    if w1[p] and w2[q_p]:
                        p0, q0 = (p, q_p) if p <= q_p else (q_p, p)
                        pq_pairs.append((p0, q0, w1[p] * w2[q_p]))
            need_p = {p for p in range(4) if lin_w[p]} | {p for p, _, _ in pq_pairs}
            need_pq = {(p0, q0) for p0, q0, _ in pq_pairs}
            denom = 2 * D_z * D_sc

        for h, masks in enumerate(masks_all):
            dB = [0] * 9
            dA = [[0] * 9 for _ in range(4)]
            dP = [[[0] * 9 for _ in range(4)] for _ in range(4)] if not is_edge else None
            dEpp = [0] * 9 if is_edge else None
            for u0 in range(m):
                m0 = masks[u0]
                for u1 in range(m):
                    if u0 == u1 or ((m0 >> u1) & 1) != edge_req: continue
                    m1 = masks[u1]
                    rest = [w for w in range(m) if w != u0 and w != u1]
                    pats = {w: (((m0 >> w) & 1) | (((m1 >> w) & 1) << 1)) for w in rest}
                    by_p = [[1 << w for w in rest if pats[w] == p] for p in range(4)]
                    pp_edges = []
                    if is_edge:
                        upp = [w for w in rest if pats[w] == 3]
                        for i in range(len(upp)):
                            wi = upp[i]; mwi = masks[wi]
                            for j in range(i + 1, len(upp)):
                                if (mwi >> upp[j]) & 1:
                                    pp_edges.append((1 << wi) | (1 << upp[j]))
                    pairs = []
                    for i in range(6):
                        wi = rest[i]; pwi = pats[wi]; mwi = masks[wi]
                        for j in range(i + 1, 6):
                            wj = rest[j]
                            pairs.append((_P4[(pwi, pats[wj])] * 2 + ((mwi >> wj) & 1), (1 << wi) | (1 << wj)))
                    for pi, mi in pairs:
                        Zpi = Z_wt[pi]
                        for pj, mj in pairs:
                            if pi > pj: continue
                            zw = Zpi[pj]
                            if not zw: continue
                            u12 = mi | mj
                            dB[2 + u12.bit_count()] += zw
                            if is_edge:
                                for b1 in by_p[3]:
                                    dA[3][2 + (u12 | b1).bit_count()] += zw
                                for em in pp_edges:
                                    dEpp[2 + (u12 | em).bit_count()] += zw
                            else:
                                for p in need_p:
                                    for b1 in by_p[p]:
                                        u121 = u12 | b1
                                        if lin_w[p]:
                                            dA[p][2 + u121.bit_count()] += zw
                                        for q_p in range(p, 4):
                                            if (p, q_p) in need_pq:
                                                for b2 in by_p[q_p]:
                                                    dP[p][q_p][2 + (u121 | b2).bit_count()] += zw
            num = 0
            if is_edge:
                for q in range(4, 9):
                    num += sc_i[q] * (ib * dB[q] + ia * dA[3][q] + ie * dEpp[q])
            else:
                for q in range(4, 9):
                    s_q = c00 * dB[q]
                    for p in range(4):
                        if lin_w[p]: s_q += lin_w[p] * dA[p][q]
                    for p0, q0, cpq in pq_pairs:
                        s_q += cpq * dP[p0][q0][q]
                    if s_q:
                        num += sc_i[q] * s_q
            if num:
                o = orb_of[h]
                acc_o[o] += (2 if orb_sz[o] == 1 else 1) * num
        return [Fraction(v, denom) if v else Fraction(0) for v in acc_o]

    if fam == "K4_q_16":
        assert dim == 16 and int(meta["lin_b"]) == 0 and int(meta["lin_a"]) == 4 and int(meta["quad_c2"]) == -2
        ib, ia, iq2 = 0, 4, -2
        denom = 2 * D_z * D_sc
        for h, masks in enumerate(masks_all):
            dA5 = dA6 = dA7 = dQ6 = dQ7 = dQ8 = 0
            for a in range(m):
                ma = masks[a]
                for b in range(a + 1, m):
                    if not ((ma >> b) & 1): continue
                    mab = ma & masks[b]
                    for c in range(b + 1, m):
                        if not ((mab >> c) & 1): continue
                        mabc = mab & masks[c]
                        for d in range(c + 1, m):
                            if not ((mabc >> d) & 1): continue
                            for p0, p1, p2, p3 in permutations((a, b, c, d)):
                                m0, m1, m2, m3 = masks[p0], masks[p1], masks[p2], masks[p3]
                                cnt = [0] * 16
                                for w in range(m):
                                    if w == p0 or w == p1 or w == p2 or w == p3: continue
                                    p = ((m0 >> w) & 1) | (((m1 >> w) & 1) << 1) | (((m2 >> w) & 1) << 2) | (((m3 >> w) & 1) << 3)
                                    cnt[p] += 1
                                ct = cnt[15]
                                if ct == 0: continue
                                c2 = (ct * (ct - 1)) >> 1
                                for i in range(16):
                                    ci = cnt[i]
                                    if not ci: continue
                                    Zi = Z_wt[i]
                                    if i == 15:
                                        dA5 += ct * Zi[15]
                                        if ct >= 2: dA6 += 3 * ct * (ct - 1) * Zi[15]
                                        if ct >= 3: dA7 += ct * (ct - 1) * (ct - 2) * Zi[15]
                                    else:
                                        dA6 += ci * ct * Zi[i]
                                        if ci >= 2: dA7 += ci * (ci - 1) * ct * Zi[i]
                                    for j in range(i + 1, 16):
                                        cj = cnt[j]
                                        if not cj: continue
                                        if j == 15:
                                            dA6 += ci * ct * Zi[15]
                                            if ct >= 2: dA7 += ci * ct * (ct - 1) * Zi[15]
                                        else:
                                            dA7 += ci * cj * ct * Zi[j]
                                if c2 > 0:
                                    for i in range(16):
                                        ci = cnt[i]
                                        if not ci: continue
                                        Zi = Z_wt[i]
                                        if i == 15:
                                            dQ6 += c2 * 4 * Zi[15]
                                            if ct >= 3: dQ7 += c2 * 5 * (ct - 2) * Zi[15]
                                            if ct >= 4: dQ8 += c2 * (ct - 2) * (ct - 3) * Zi[15]
                                        else:
                                            dQ7 += c2 * ci * Zi[i]
                                            if ci >= 2: dQ8 += c2 * ci * (ci - 1) * Zi[i]
                                        for j in range(i + 1, 16):
                                            cj = cnt[j]
                                            if not cj: continue
                                            if j == 15:
                                                dQ7 += c2 * 2 * ci * Zi[15]
                                                if ct >= 3: dQ8 += c2 * (ct - 2) * ci * Zi[15]
                                            else:
                                                dQ8 += c2 * ci * cj * Zi[j]
            num = (ia * (sc_i[5] * dA5 + sc_i[6] * dA6 + sc_i[7] * dA7)
                   + iq2 * (sc_i[6] * dQ6 + sc_i[7] * dQ7 + sc_i[8] * dQ8))
            if num:
                o = orb_of[h]
                acc_o[o] += (2 if orb_sz[o] == 1 else 1) * num
        return [Fraction(v, denom) if v else Fraction(0) for v in acc_o]

    if fam == "Z2_ell5":
        anc_kind = meta["anc_kind"]; w_pats = list(meta["w_pats"])
        c_max = int(meta["c_max"]); mode = meta["mode"]
        assert mode in ("sym48", "anti24") and dim == (48 if mode == "sym48" else 24)
        # Verify exact cap from certified R_up:
        if anc_kind == "K3" and w_pats == [6]: assert c_max == min(n - 3, R_up[(4, 5)] - 1)
        elif anc_kind == "P3_leaf" and w_pats == [6]: assert c_max == min(n - 3, R_up[(4, 5)] - 1)
        elif anc_kind == "P3_ctr" and w_pats == [0, 1]: assert c_max == min(n - 3, R_up[(6, 4)] - 1)
        elif anc_kind == "K3" and w_pats == [6, 7]: assert c_max == min(n - 3, R_up[(4, 6)] - 2)
        else: raise AssertionError(f"Unexpected Z2_ell5 spec: {anc_kind} {w_pats} {c_max}")
        w_mask = 0
        for wp in w_pats: w_mask |= (1 << wp)
        denom = 2 * D_z * D_sc
        for h, masks in enumerate(masks_all):
            dB = [0] * 9; dA = [0] * 9
            for u1 in range(m):
                m1 = masks[u1]
                for u2 in range(u1 + 1, m):
                    e12 = (m1 >> u2) & 1
                    if anc_kind in ("K3", "P3_leaf") and e12 != 1: continue
                    if anc_kind == "P3_ctr" and e12 != 0: continue
                    m2 = masks[u2]; u12 = (1 << u1) | (1 << u2)
                    for u0 in range(m):
                        if u0 == u1 or u0 == u2: continue
                        m0 = masks[u0]
                        d0 = ((m0 >> u1) & 1) + ((m0 >> u2) & 1)
                        if anc_kind in ("K3", "P3_ctr") and d0 != 2: continue
                        if anc_kind == "P3_leaf" and d0 != 1: continue
                        all3 = u12 | (1 << u0)
                        rest = [z for z in range(m) if not ((all3 >> z) & 1)]
                        pats = {z: (((m0 >> z) & 1) | (((m1 >> z) & 1) << 1) | (((m2 >> z) & 1) << 2)) for z in rest}
                        w_bits = [1 << z for z in rest if (w_mask >> pats[z]) & 1]
                        nr = len(rest)
                        if mode == "sym48":
                            pairs = []
                            for i in range(nr):
                                zi = rest[i]; pzi = pats[zi]; mzi = masks[zi]
                                for j in range(i + 1, nr):
                                    zj = rest[j]
                                    f72 = _P8[(pzi, pats[zj])] * 2 + ((mzi >> zj) & 1)
                                    pairs.append((_SYM48_IDX[f72], (1 << zi) | (1 << zj)))
                            for pi, mi in pairs:
                                Zpi = Z_wt[pi]
                                for pj, mj in pairs:
                                    if pi > pj: continue
                                    zw = Zpi[pj]
                                    if not zw: continue
                                    u_m = mi | mj
                                    dB[3 + u_m.bit_count()] += zw
                                    for wb in w_bits:
                                        dA[3 + (u_m | wb).bit_count()] += zw
                        else:
                            apairs = []
                            for i in range(nr):
                                zi = rest[i]; pzi = pats[zi]; mzi = masks[zi]
                                for j in range(i + 1, nr):
                                    zj = rest[j]
                                    f72 = _P8[(pzi, pats[zj])] * 2 + ((mzi >> zj) & 1)
                                    sgn = _ANTI24_SIGN[f72]
                                    if sgn:
                                        apairs.append((_ANTI24_IDX[f72], sgn, (1 << zi) | (1 << zj)))
                            for pi, si, mi in apairs:
                                Zpi = Z_wt[pi]
                                for pj, sj, mj in apairs:
                                    if pi > pj: continue
                                    zw = Zpi[pj]
                                    if not zw: continue
                                    v_add = (si * sj) * zw
                                    u_m = mi | mj
                                    dB[3 + u_m.bit_count()] += v_add
                                    for wb in w_bits:
                                        dA[3 + (u_m | wb).bit_count()] += v_add
            num = sum(sc_i[q] * (c_max * dB[q] - dA[q]) for q in range(5, 9))
            if num:
                o = orb_of[h]
                acc_o[o] += (2 if orb_sz[o] == 1 else 1) * num
        return [Fraction(v, denom) if v else Fraction(0) for v in acc_o]

    if fam == "K4u_st0_22":
        assert dim == 2 and int(meta["c_max"]) == 5
        c_max = 5
        _P_GRP = [0] * 16
        _P_GRP[3] = _P_GRP[12] = 1; _P_GRP[5] = _P_GRP[10] = 2; _P_GRP[6] = _P_GRP[9] = 3
        denom = 2 * D_z * D_sc
        for h, masks in enumerate(masks_all):
            dB = [0] * 9; dA = [0] * 9
            for a in range(m):
                ma = masks[a]
                for b in range(a + 1, m):
                    if not ((ma >> b) & 1): continue
                    mab = ma & masks[b]
                    for c in range(b + 1, m):
                        if not ((mab >> c) & 1): continue
                        mabc = mab & masks[c]
                        for d in range(c + 1, m):
                            if not ((mabc >> d) & 1): continue
                            kb = (1 << a) | (1 << b) | (1 << c) | (1 << d)
                            mb, mc, md = masks[b], masks[c], masks[d]
                            for u in range(m):
                                if (kb >> u) & 1: continue
                                mu = masks[u]
                                if (mu & kb) != 0: continue
                                kbu = kb | (1 << u)
                                w4_bits = []
                                by_grp = [[], [], [], []]
                                for w in range(m):
                                    if (kbu >> w) & 1: continue
                                    p = ((ma >> w) & 1) | (((mb >> w) & 1) << 1) | (((mc >> w) & 1) << 2) | (((md >> w) & 1) << 3)
                                    if p == 15:
                                        w4_bits.append(1 << w)
                                    else:
                                        g = _P_GRP[p]
                                        if g:
                                            by_grp[g].append((1 - ((mu >> w) & 1), 1 << w))
                                for gp, gn in ((1, 2), (2, 3), (3, 1)):
                                    pts = [(col, 1, bit) for col, bit in by_grp[gp]] + [(col, -1, bit) for col, bit in by_grp[gn]]
                                    for ci, si, bi in pts:
                                        Zci = Z_wt[ci]
                                        for cj, sj, bj in pts:
                                            if ci > cj: continue
                                            v_add = (si * sj) * Zci[cj]
                                            if not v_add: continue
                                            u_m = bi | bj
                                            dB[5 + u_m.bit_count()] += v_add
                                            for wb in w4_bits:
                                                dA[5 + (u_m | wb).bit_count()] += v_add
            num = sum(sc_i[q] * (c_max * dB[q] - dA[q]) for q in range(6, 9))
            if num:
                o = orb_of[h]
                acc_o[o] += (2 if orb_sz[o] == 1 else 1) * num
        return [Fraction(v, denom) if v else Fraction(0) for v in acc_o]

    if fam == "K_poly_4x4":
        assert dim == 4
        anc = meta["anc"]
        target_dims = list(meta["target_dims"])
        bterms = [(tuple(al), int(c)) for al, c in meta["binom_terms"]]
        nt = len(target_dims)
        # Verify exact non-negativity of polynomial on EVERY valid integer tuple!
        if anc == "K3":
            # K3 pats: 0=W_3 <= 17, 1=W_2 <= n-3, 2=W_1 <= n-3, 3=W_0 <= n-3
            c_caps = [min(n - 3, R_up[(3, 6)] - 1), n - 3, n - 3, n - 3]
        else:
            # K2 pats: 0=c-- <= 80, 1=c-+ <= 45, 2=c+- <= 45, 3=c++ <= 40
            c_caps = [min(n - 2, R_up[(6, 5)] - 1), min(n - 2, R_up[(5, 5)] - 1),
                      min(n - 2, R_up[(5, 5)] - 1), min(n - 2, R_up[(4, 6)] - 1)]
        # Verify exact non-negativity on ALL integer points in the valid box!
        ranges_chk = [range(c_caps[td] + 1) for td in target_dims]
        for pt in itertools.product(*ranges_chk):
            if sum(pt) > n - (3 if anc == "K3" else 2):
                continue
            val = sum(bc * math.prod(comb(pt[t], al[t]) for t in range(nt)) for al, bc in bterms)
            assert val >= 0, f"Unsound K_poly_4x4 polynomial at {pt}: {val} < 0!"

        k = 3 if anc == "K3" else 2
        denom = 2 * D_z * D_sc
        for h, masks in enumerate(masks_all):
            dq = [0] * 9
            def accum_cnt(cnt):
                xHs = [cnt[td] for td in target_dims]
                for i in range(4):
                    ci = cnt[i]
                    if not ci: continue
                    Zi = Z_wt[i]
                    for j in range(i, 4):
                        cj = cnt[j]
                        if not cj: continue
                        zw = Zi[j]
                        if not zw: continue
                        if i == j:
                            cases = [(1, ci, [1 if i == td else 0 for td in target_dims])]
                            if ci >= 2:
                                cases.append((2, ci * (ci - 1), [2 if i == td else 0 for td in target_dims]))
                        else:
                            cases = [(2, ci * cj, [(1 if i == td else 0) + (1 if j == td else 0) for td in target_dims])]
                        for u, mv, xss in cases:
                            xps = [xHs[t] - xss[t] for t in range(nt)]
                            for al, b_coeff in bterms:
                                ranges_r = [range(min(xss[t], al[t]) + 1) for t in range(nt)]
                                for rs in itertools.product(*ranges_r):
                                    q = k + u + sum(al[t] - rs[t] for t in range(nt))
                                    if q > 8: continue
                                    prod_c = b_coeff * mv
                                    for t in range(nt):
                                        dt = al[t] - rs[t]
                                        if dt > xps[t]: prod_c = 0; break
                                        prod_c *= comb(xss[t], rs[t]) * comb(xps[t], dt)
                                    if prod_c:
                                        dq[q] += prod_c * zw
            if anc == "K3":
                for a in range(m):
                    ma = masks[a]
                    for b in range(a + 1, m):
                        if not ((ma >> b) & 1): continue
                        mab = ma & masks[b]
                        for c in range(b + 1, m):
                            if not ((mab >> c) & 1): continue
                            abc = (1 << a) | (1 << b) | (1 << c)
                            cnt = [0, 0, 0, 0]
                            for w in range(m):
                                if (abc >> w) & 1: continue
                                cnt[3 - (masks[w] & abc).bit_count()] += 1
                            accum_cnt(cnt)
            else:
                for u0 in range(m):
                    m0 = masks[u0]
                    for u1 in range(m):
                        if u0 == u1 or not ((m0 >> u1) & 1): continue
                        m1 = masks[u1]
                        cnt = [0, 0, 0, 0]
                        for w in range(m):
                            if w == u0 or w == u1: continue
                            cnt[(((m0 >> w) & 1) << 1) | ((m1 >> w) & 1)] += 1
                        accum_cnt(cnt)
            num = sum(sc_i[q] * dq[q] for q in range(3, 9) if dq[q])
            if num:
                o = orb_of[h]
                acc_o[o] += (2 if orb_sz[o] == 1 else 1) * num
        return [Fraction(v, denom) if v else Fraction(0) for v in acc_o]

    raise AssertionError(f"Unknown q=8/Z2 block family: {fam}")


# =============================================================================
# 5. Parallel Worker Dispatch & Full R(6,6) <= 144 Verification Entrypoint
# =============================================================================
_G66 = {}


def _block_worker_r66(blk: dict):
    g = _G66
    bn = blk["name"]
    kind = blk["kind"]
    Z_raw = blk["Z"]
    ok, meth = ev.verify_psd_block_exact(Z_raw, bn)
    if not ok:
        return bn, kind, False, meth, None
    Z = ev.parse_Z_matrix_exact(Z_raw)
    n = g["n"]; fam = g["fam"]; orb_of = g["orb_of"]; orb_sz = g["orb_sz"]; orb_rows = g["orb_rows"]
    masks_all = g["masks_all"]; R_up = g["R_up"]; eb = g["verified_eb"]

    if kind == "standard_flag":
        vec = _contract_std_comp(n, fam, orb_of, orb_sz, orb_rows, blk["basis_name"], Z)
    elif kind == "vertex_pair_localized":
        qp = tuple(ev.parse_exact(x) for x in blk["quad_poly"]) if blk.get("quad_poly") else None
        loc, c0, wf = ffs.loc_block_weights(
            blk["loc_name"], fam, n, R_up, g["ds"], g["emin_p"], g["emax_p"], g["emin_m"], g["emax_m"], quad_poly=qp
        )
        vec = _contract_loc_comp(n, fam, orb_of, orb_sz, orb_rows, loc, c0, wf, Z)
    elif kind == "common_nbhd_localized":
        vec = _contract_common_nbhd(n, masks_all, orb_of, orb_sz, blk["spec"], Z, R_up, eb)
    elif kind == "higher_anchor_localized":
        vec = _contract_higher_anchor(n, masks_all, orb_of, orb_sz, blk["spec"], Z, R_up, eb)
    elif kind == "near_clique_zero_axiom":
        vec = _contract_zero_axiom_shell(n, masks_all, orb_of, orb_sz, blk["spec"], Z, is_anticolor=False)
    elif kind == "anticolor_shell_zero_axiom":
        vec = _contract_zero_axiom_shell(n, masks_all, orb_of, orb_sz, blk["spec"], Z, is_anticolor=True)
    elif kind in ("higher_order_q8_localized", "z2_s4_discreteness_localized"):
        vec = _contract_q8_and_z2(n, masks_all, orb_of, orb_sz, blk["spec"], Z, R_up, eb)
    else:
        raise AssertionError(f"Unknown R(6,6) PSD block family: {kind}")
    return bn, kind, True, meth, vec


def paley101_soundness_sanity_check(paley_adj: List[int], R_up: dict):
    """
    Human-interpretable real-graph sanity check on Paley(101) (101 vertices, 50-regular,
    self-complementary, omega = alpha = 5, proving R(6,6) >= 102):
    Directly verifies on Paley(101)'s concrete neighborhoods (exploiting vertex-transitivity
    with v_0 = 0) that all anchor neighborhood caps hold strictly!
    """
    m0 = paley_adj[0]
    n0 = [v for v in range(101) if (m0 >> v) & 1]
    assert len(n0) == 50
    # 1. Every red edge {0, u}: |N^{++}(0, u)| <= 40, |N^{+-}(0, u)| <= 45
    max_pp = max((m0 & paley_adj[u]).bit_count() for u in n0)
    max_pm = max((m0 & ~paley_adj[u] & ~(1 << u)).bit_count() for u in n0)
    assert max_pp <= R_up[(4, 6)] - 1 and max_pm <= R_up[(5, 5)] - 1
    # 2. Every red K_3 {0, u, v}: |N^{+++}(0, u, v)| <= 17 (exact in Paley(101)!)
    max_ppp = 0
    for i, u in enumerate(n0):
        mu = m0 & paley_adj[u]
        for v in n0[i + 1:]:
            if (mu >> v) & 1:
                c = (mu & paley_adj[v]).bit_count()
                if c > max_ppp:
                    max_ppp = c
    assert max_ppp <= R_up[(3, 6)] - 1
    # 3. Every red K_4 {0, u, v, w}: |N^{++++}| <= 5 (zero-axiom bound!)
    max_pppp = 0
    for i, u in enumerate(n0):
        mu = m0 & paley_adj[u]
        for j, v in enumerate(n0[i + 1:], i + 1):
            if not ((mu >> v) & 1): continue
            muv = mu & paley_adj[v]
            for w in n0[j + 1:]:
                if (muv >> w) & 1:
                    c = (muv & paley_adj[w]).bit_count()
                    if c > max_pppp:
                        max_pppp = c
    assert max_pppp <= 5
    return {"deg": 50, "max_Npp": max_pp, "max_Npm": max_pm, "max_Nppp": max_ppp, "max_Npppp": max_pppp}


def verify_r66_144_from_scratch(
    compact_cert_path: pathlib.Path,
    fam: dict,
    coup: dict,
    extra: dict,
    R_up: dict,
    verified_eb: dict,
    verified_hulls: dict,
    raw_clouds: dict,
    cuts_dir: pathlib.Path,
    paley_adj: List[int],
    workers: int = 16,
    transcript_path: pathlib.Path = None,
) -> dict:
    """
    Full from-scratch verification of Theorem 2: R(6,6) <= 144.
    Zero (6,6) self-use; peak RAM < 4 GiB; strict max_mu == 0!
    """
    global _G66
    cert = ev.load_json_any(str(compact_cert_path))
    for key in ("A_ge", "b_ge", "y_ge"):
        assert not cert.get(key), f"R(6,6)<=144 cert carries unsupported '{key}' section"
    meta = cert["meta"]
    assert ev._is_index(meta["n"], 10**6) and meta["n"] == 144
    n = meta["n"]
    assert meta["mode"] == "sdp_infeasible" and meta.get("e_lb_hyp") is None
    assert meta.get("s", 6) == 6 and meta.get("t", 6) == 6 and meta.get("m", 8) == 8

    # Zero-circularity guard: explicitly strip ANY (6,6) entry before building primal!
    R_chk = {k: v for k, v in R_up.items() if k != (6, 6)}
    eb_chk = {k: dict(v) for k, v in verified_eb.items() if k != (6, 6)}
    vh_chk = {k: v for k, v in verified_hulls.items() if k[0] != (6, 6)}
    assert R_chk[(5, 6)] <= 81 and R_chk[(6, 5)] <= 81, "Theorem 1 R(5,6) <= 81 must be certified before Theorem 2!"

    # 1. Complement-orbit partition (12,170 -> 6,090)
    orb_of, orb_sz, orb_rows = build_comp_orbits(fam)

    # 2. Exact complement-folded primal linear skeleton (401 A_eq rows) & 559 active base A_le rows
    nvars, lbs, ubs, eq_rows, b_eq, slots = build_folded_m8_skeleton(fam, coup, extra, n, R_chk, orb_of, orb_sz)
    assert ev._is_index(meta["n_vars"], 10**9) and nvars == meta["n_vars"] == 7194
    y_eq = [ev.parse_exact(v) for v in cert["y_eq"]]
    assert len(y_eq) == len(eq_rows) == 401
    from counting_rows import check as count_rows
    representatives = [h for h, ch in enumerate(fam["comp_map"]) if h <= ch]
    count_rows(cuts_dir.parent, 6, 6, n, eq_rows, b_eq, lbs, ubs, R_chk, representatives=representatives)

    base_le_rows = []
    base_b_le = []
    base_y_le = []
    for ent in cert["active_base"]:
        yv = ev.parse_exact(ent["y"])
        assert yv > 0
        rd, bv = spb.build_verified_active_le_row(
            ent["tag"], fam, n, slots, R_chk, eb_chk, vh_chk, raw_clouds, {}, {}, e_lb_hyp=None,
        )
        base_le_rows.append(rd)
        base_b_le.append(bv)
        base_y_le.append(yv)

    # 3. Exact from-scratch reconstruction of all 65 active lifted cutting planes!
    ext_le_rows, ext_y_le = build_active_lifted_cuts(cert["active_extra"], fam, orb_of, orb_sz, n, cuts_dir, workers=workers)

    # 4. Real-graph sanity check on Paley(101)
    p101_stats = paley101_soundness_sanity_check(paley_adj, R_chk)

    # 5. Parallel exact PSD certification (max_mu == 0) + exact-integer <Z_b, F_{b,o}> across ALL 233 blocks!
    ds = slots["ds"]
    emin_p = [spb.get_eb_verified(eb_chk, 5, 6, d)[0] for d in ds]
    emax_p = [spb.get_eb_verified(eb_chk, 5, 6, d)[1] for d in ds]
    emin_m = [spb.get_eb_verified(eb_chk, 6, 5, n - 1 - d)[0] for d in ds]
    emax_m = [spb.get_eb_verified(eb_chk, 6, 5, n - 1 - d)[1] for d in ds]

    _G66 = {
        "n": n, "fam": fam, "orb_of": orb_of, "orb_sz": orb_sz, "orb_rows": orb_rows,
        "masks_all": [H["mask"] for H in fam["gq"][8]],
        "R_up": R_chk, "verified_eb": eb_chk,
        "ds": ds, "emin_p": emin_p, "emax_p": emax_p, "emin_m": emin_m, "emax_m": emax_m,
    }
    z_blocks = cert["Z_blocks"]
    bnames = [b["name"] for b in z_blocks]
    assert len(set(bnames)) == len(bnames), "Duplicate Z_blocks names in R(6,6)<=144 cert"
    assert len(z_blocks) == 233

    sdp_coeff = [Fraction(0)] * nvars
    fam_counts = {}
    if workers > 1 and "fork" in mp.get_all_start_methods():
        mctx = mp.get_context("fork")
        with ProcessPoolExecutor(max_workers=min(workers, len(z_blocks)), mp_context=mctx) as ex:
            results = list(ex.map(_block_worker_r66, z_blocks, chunksize=1))
    else:
        results = [_block_worker_r66(b) for b in z_blocks]
    _G66 = {}

    for bn, kind, ok, meth, vec in results:
        if not ok:
            raise AssertionError(f"R(6,6) <= 144 PSD FAIL on {bn} ({kind}): {meth}")
        fam_counts[kind] = fam_counts.get(kind, 0) + 1
        for o, v in enumerate(vec):
            if v != 0:
                sdp_coeff[o] += v

    # 6. Exact bounded-variable conic Farkas contradiction check!
    a = list(sdp_coeff)
    for row, y in zip(eq_rows, y_eq):
        if y != 0:
            for col, val in row.items():
                a[col] += y * val
    for row, y in zip(base_le_rows, base_y_le):
        if y != 0:
            for col, val in row.items():
                a[col] -= y * val
    for row, y in zip(ext_le_rows, ext_y_le):
        if y != 0:
            for col, val in row.items():
                a[col] -= y * val
    rhs = ev._dot_exact(b_eq, y_eq) - ev._dot_exact(base_b_le, base_y_le)

    res = ev._check_certificate_inequality("sdp_infeasible", nvars, lbs, ubs, a, rhs)
    if transcript_path is not None:
        all_le_rows = base_le_rows + ext_le_rows
        all_b_le = base_b_le + [Fraction(0)] * len(ext_le_rows)
        all_y_le = base_y_le + ext_y_le
        z_named = [(b["name"], b["Z"]) for b in z_blocks]
        res["transcript_export"] = ev.write_ramsey_dual_v1(
            str(transcript_path), "R_6_6_le_144",
            lbs, ubs, eq_rows, b_eq, y_eq,
            all_le_rows, all_b_le, all_y_le,
            sdp_coeff, z_named, workers=workers,
        )
    res["n_blocks"] = len(z_blocks)
    res["max_mu"] = Fraction(0)
    res["family_counts"] = fam_counts
    res["n_active_base"] = len(base_le_rows)
    res["n_active_extra"] = len(ext_le_rows)
    res["paley101_stats"] = p101_stats
    return res
