#!/usr/bin/env python3
"""
From-Scratch Ancestor & Headline (m=6, m=7, m=8) SDP Primal Reconstructor & Checker.

Standard-library Python only (concurrent.futures, fractions, itertools, math, multiprocessing).
Reconstructs:
  1. Exact finite-n variable layouts, variable bounds (lb, ub), objective (c), and ALL
     equality coupling constraints (A_eq, b_eq) from scratch for m=6, m=7, and m=8 SDPs.
  2. Every active inequality constraint (A_le, b_le) from scratch directly from its
     semantic provenance tag, asserting that the referenced bound / 3D hull facet / raw BDM
     catalog / AM25 slice / R(3,6) cutting plane is ALREADY verified in the strict acyclic registry.
  3. Compact ancestor SDP verification (m=6, m=7, m=8, including R(5,6,75..80) with 44 R(3,6)
     4v/5v cuts & direct-tuple common-neighborhood localized PSD blocks!) via exact
     <Z_b, F_{b,h}> contraction computed from scratch (ZERO stored F_vars, ZERO .bin caches, mu == 0).
"""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import math
from math import comb
import multiprocessing as mp
from typing import Dict, List, Optional, Tuple

import exact_rational_dual as ev
import flag_from_scratch as ffs
import lp_primal_dual_audit as pla

if not __debug__:  # pragma: no cover
    raise RuntimeError("This verifier relies on assert statements; do not run Python with -O / PYTHONOPTIMIZE.")


def turan_edge_bounds(s: int, t: int, d: int) -> Tuple[int, int]:
    if d <= 1:
        return (0, 0)
    def turan(n, r):
        if r <= 0:
            return 0
        q, rem = divmod(n, r)
        return comb(n, 2) - (rem * comb(q + 1, 2) + (r - rem) * comb(q, 2))
    return (comb(d, 2) - turan(d, t - 1), turan(d, s - 1))


def get_eb_verified(eb: dict, s: int, t: int, d: int) -> Tuple[int, int]:
    if d <= 1:
        return (0, 0)
    if (s, t) in eb and d in eb[(s, t)]:
        return eb[(s, t)][d]
    if (t, s) in eb and d in eb[(t, s)]:
        lo, hi = eb[(t, s)][d]
        c2 = comb(d, 2)
        return (c2 - hi, c2 - lo)
    return turan_edge_bounds(s, t, d)


def get_bdm_by_e_raw(raw_by_e: dict, s: int, t: int, d: int) -> Optional[dict]:
    if d < 3:
        return None
    if (s, t) in raw_by_e and d in raw_by_e[(s, t)]:
        return raw_by_e[(s, t)][d]
    if (t, s) in raw_by_e and d in raw_by_e[(t, s)]:
        c2 = comb(d, 2)
        out = {}
        for e_old, v in raw_by_e[(t, s)][d].items():
            shift = (d - 2) * (c2 - 2 * e_old)
            out[c2 - e_old] = (v[2], v[3], v[0], v[1], v[4] + shift, v[5] + shift)
        return out
    return None


def get_pw_spec(am25_ext_by_n: dict, am25_mid_ranges: dict, s: int, t: int, d: int):
    if d < 3:
        return None
    if (s, t) == (4, 5) and d in am25_mid_ranges:
        return {"is_comp": False, "ext_es": sorted(am25_ext_by_n[d].keys()), "mid_range": am25_mid_ranges[d]}
    if (s, t) == (5, 4) and d in am25_mid_ranges:
        c2 = comb(d, 2)
        mlo, mhi = am25_mid_ranges[d]
        return {"is_comp": True, "ext_es": sorted(c2 - e for e in am25_ext_by_n[d].keys()), "mid_range": (c2 - mhi, c2 - mlo)}
    return None


def solve_exact_3x3(A, b):
    M = [[A[i][j] for j in range(3)] + [b[i]] for i in range(3)]
    for col in range(3):
        piv = next((r for r in range(col, 3) if M[r][col] != 0), None)
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        dv = M[col][col]
        for j in range(col, 4):
            M[col][j] /= dv
        for r in range(3):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for j in range(col, 4):
                    M[r][j] -= fac * M[col][j]
    return [M[i][3] for i in range(3)]


# ---------------------------------------------------------------------------
# 1. Core Variable & Equality Skeleton Builder (Exact Mirror for m=6, m=7, m=8)
# ---------------------------------------------------------------------------
def build_sdp_skeleton(
    fam: dict,
    coup: dict,
    extra: dict,
    n: int,
    R_up: dict,
    raw_by_e: dict,
    am25_ext_by_n: dict,
    am25_mid_ranges: dict,
    *,
    use_enh_lp: bool = True,
    use_pw: bool = False,
    use_v_bdm_by_e: bool = True,
    use_v_hulls_plus: bool = True,
    use_v_hulls_minus: bool = True,
    pair_enh_keys: Tuple[str, ...] = ("pp", "mm", "mpr", "mpb"),
    include_tri_plus: bool = True,
    include_tri_minus: bool = True,
):
    s, t, m = fam["s"], fam["t"], fam["m"]
    nm = len(fam["gq"][m])
    d_max = min(n - 1, R_up[(s - 1, t)] - 1)
    d_min = max(0, n - R_up[(s, t - 1)])
    ds = list(range(d_min, d_max + 1))
    nd_len = len(ds)

    nvars = nm
    ubs = [Fraction(1)] * nm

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
        for h, v in enumerate(vec):
            if v != 0:
                rd[h] = rd.get(h, Fraction(0)) - v
        add_eq(rd, Fraction(0))

    add_eq({i: Fraction(1) for i in range(nm)}, Fraction(1))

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

    if use_enh_lp:
        for side in ("plus", "minus"):
            sub_s, sub_t = (s - 1, t) if side == "plus" else (s, t - 1)
            sizes = ds if side == "plus" else [n - 1 - d for d in ds]
            st_Tv = st_Tp if side == "plus" else st_Tm
            suf = "p" if side == "plus" else "m"
            active_side = use_v_hulls_plus if side == "plus" else use_v_hulls_minus
            if not active_side:
                continue
            st_K = alloc(nd_len, 4)
            st_I = alloc(nd_len, 4)
            st_Ch = alloc(nd_len, 12)
            v_info = {"sub_st": (sub_s, sub_t), "sizes": sizes, "st_Tv": st_Tv,
                      "st_K": st_K, "st_I": st_I, "st_Ch": st_Ch, "by_e_w": {}, "pw": {}}
            for idx, sz in enumerate(sizes):
                if sz < 3:
                    add_eq({st_K + idx: Fraction(1)})
                    add_eq({st_I + idx: Fraction(1)})
                    add_eq({st_Ch + idx: Fraction(1)})
                    continue
                add_eq({st_Ch + idx: Fraction(1), st_K + idx: Fraction(-1), st_I + idx: Fraction(-1),
                        st_Tv + idx: -Fraction(sz - 2) * sc_T / sc_4,
                        st_nd + idx: Fraction(comb(sz, 3)) * sc_nd / sc_4})
                if sub_s <= 3:
                    add_eq({st_K + idx: Fraction(1)})
                if sub_t <= 3:
                    add_eq({st_I + idx: Fraction(1)})

                if use_v_bdm_by_e:
                    by_e = get_bdm_by_e_raw(raw_by_e, sub_s, sub_t, sz)
                    if by_e is not None:
                        es = sorted(by_e.keys())
                        st_w = alloc(len(es), 1)
                        add_eq({**{st_w + j: Fraction(1) for j in range(len(es))}, st_nd + idx: Fraction(-1)})
                        add_eq({**{st_w + j: Fraction(es[j]) * sc_nd / sc_T for j in range(len(es))}, st_Tv + idx: Fraction(-1)})
                        v_info["by_e_w"][idx] = (st_w, es, by_e)

                pw = get_pw_spec(am25_ext_by_n, am25_mid_ranges, sub_s, sub_t, sz) if use_pw else None
                if pw is not None:
                    ext_es = pw["ext_es"]; n_ext = len(ext_es)
                    st_we = alloc(n_ext, 1); st_Ke = alloc(n_ext, 4); st_Ie = alloc(n_ext, 4)
                    st_mid = alloc(4, 4)
                    wm, Tm, Km, Im = st_mid, st_mid + 1, st_mid + 2, st_mid + 3
                    ubs[wm] = Fraction(1); ubs[Tm] = Fraction(3)
                    add_eq({**{st_we + j: Fraction(1) for j in range(n_ext)}, wm: Fraction(1), st_nd + idx: Fraction(-1)})
                    add_eq({**{st_we + j: Fraction(ext_es[j]) * sc_nd / sc_T for j in range(n_ext)}, Tm: Fraction(1), st_Tv + idx: Fraction(-1)})
                    add_eq({**{st_Ke + j: Fraction(1) for j in range(n_ext)}, Km: Fraction(1), st_K + idx: Fraction(-1)})
                    add_eq({**{st_Ie + j: Fraction(1) for j in range(n_ext)}, Im: Fraction(1), st_I + idx: Fraction(-1)})
                    v_info["pw"][idx] = {"ext_es": ext_es, "st_we": st_we, "st_Ke": st_Ke, "st_Ie": st_Ie,
                                         "wm": wm, "Tm": Tm, "Km": Km, "Im": Im, "mid_range": pw["mid_range"], "is_comp": pw["is_comp"]}

            for r in range(m - 3):
                q_k, vk = extra[f"v_t3_{suf}"][r]; _, vi = extra[f"v_t0_{suf}"][r]; _, vc = extra[f"v_ch_{suf}"][r]
                lhs_c = [Fraction(comb(sz - 3, r) if sz >= 3 else 0) * sc_4 / comb(n, q_k) for sz in sizes]
                add_mom_eq(st_K, lhs_c, vk)
                add_mom_eq(st_I, lhs_c, vi)
                add_mom_eq(st_Ch, lhs_c, vc)
            slots["v_tri"][side] = v_info

    def add_common(name_key, c_max, sub_s, sub_t, m_mom, u_mom, q_bm, q_bu, ub_m, ub_u, do_pair_tri):
        cs = list(range(0, c_max + 1)); nc = len(cs)
        st_m = alloc(nc, ub_m); st_u = alloc(nc, ub_u)
        sc_m = Fraction(comb(n, q_bm)); sc_u = Fraction(comb(n, q_bu))
        for r, (q, vec) in m_mom.items():
            add_mom_eq(st_m, [Fraction(comb(c, r)) * sc_m / comb(n, q) for c in cs], vec)
        for r, (q, vec) in u_mom.items():
            add_mom_eq(st_u, [Fraction(comb(c - 2, r) if c >= 2 else 0) * sc_u / comb(n, q) for c in cs], vec)
        pinfo = {"sub_st": (sub_s, sub_t), "cs": cs, "st_m": st_m, "st_u": st_u,
                 "sc_m": sc_m, "sc_u": sc_u, "tri": None}
        if use_enh_lp and do_pair_tri:
            sc_5 = Fraction(comb(n, 5))
            mult_ub = 2 if name_key in ("mpr", "mpb") else 1
            st_pK = alloc(nc, 10 * mult_ub); st_pI = alloc(nc, 10 * mult_ub); st_pCh = alloc(nc, 30 * mult_ub)
            by_e_w = {}
            for idx, c in enumerate(cs):
                if c < 3:
                    add_eq({st_pK + idx: Fraction(1)}); add_eq({st_pI + idx: Fraction(1)}); add_eq({st_pCh + idx: Fraction(1)})
                    continue
                add_eq({st_pCh + idx: Fraction(1), st_pK + idx: Fraction(-1), st_pI + idx: Fraction(-1),
                        st_u + idx: -Fraction(c - 2) * sc_u / sc_5, st_m + idx: Fraction(comb(c, 3)) * sc_m / sc_5})
                if sub_s <= 3:
                    add_eq({st_pK + idx: Fraction(1)})
                if sub_t <= 3:
                    add_eq({st_pI + idx: Fraction(1)})
                by_e = get_bdm_by_e_raw(raw_by_e, sub_s, sub_t, c)
                if by_e is not None:
                    es = sorted(by_e.keys())
                    st_w = alloc(len(es), ub_m)
                    add_eq({**{st_w + j: Fraction(1) for j in range(len(es))}, st_m + idx: Fraction(-1)})
                    add_eq({**{st_w + j: Fraction(es[j]) * sc_m / sc_u for j in range(len(es))}, st_u + idx: Fraction(-1)})
                    by_e_w[idx] = (st_w, es, by_e)
            for r in range(m - 4):
                q_k, vk = extra[f"{name_key}_t3"][r]; _, vi = extra[f"{name_key}_t0"][r]; _, vc = extra[f"{name_key}_ch"][r]
                lhs_c = [Fraction(comb(c - 3, r) if c >= 3 else 0) * sc_5 / comb(n, q_k) for c in cs]
                add_mom_eq(st_pK, lhs_c, vk)
                add_mom_eq(st_pI, lhs_c, vi)
                add_mom_eq(st_pCh, lhs_c, vc)
            pinfo["tri"] = {"st_pK": st_pK, "st_pI": st_pI, "st_pCh": st_pCh, "by_e_w": by_e_w}
        slots["pairs"][name_key] = pinfo

    if (s - 2, t) in R_up:
        add_common("ep", min(n - 2, R_up[(s - 2, t)] - 1), s - 2, t, coup["edge_plus"], coup["U_plus"], 2, 4, 1, 6, "pp" in pair_enh_keys or "ep" in pair_enh_keys)
    if (s, t - 2) in R_up:
        add_common("em", min(n - 2, R_up[(s, t - 2)] - 1), s, t - 2, coup["edge_minus"], coup["U_minus"], 2, 4, 1, 6, "mm" in pair_enh_keys or "em" in pair_enh_keys)
    if use_enh_lp and (s - 1, t - 1) in R_up:
        c_pm_max = min(n - 2, R_up[(s - 1, t - 1)] - 1)
        add_common("mpr", c_pm_max, s - 1, t - 1, extra["mp_red_ord"], extra["Up_red_ord"], 2, 4, 2, 12, "mpr" in pair_enh_keys)
        add_common("mpb", c_pm_max, s - 1, t - 1, extra["mp_blue_ord"], extra["Up_blue_ord"], 2, 4, 2, 12, "mpb" in pair_enh_keys)
    if m >= 6 and include_tri_plus and (s - 3, t) in R_up:
        add_common("tp", min(n - 3, R_up[(s - 3, t)] - 1), s - 3, t, coup["tri_plus"], coup["U_tri_plus"], 3, 5, 1, 10, False)
    if m >= 6 and include_tri_minus and (s, t - 3) in R_up:
        add_common("tm", min(n - 3, R_up[(s, t - 3)] - 1), s, t - 3, coup["tri_minus"], coup["U_tri_minus"], 3, 5, 1, 10, False)

    lbs = [Fraction(0)] * nvars
    return nvars, lbs, ubs, eq_rows, b_eq, slots


def _assert_facet_certified(sub_st, sz, fac, R_up, verified_eb, verified_hulls, raw_clouds):
    cst, cn, cfac = pla.canon_facet_st(sub_st, sz, fac)
    if pla.is_elementary_combinatorial_facet(cst, cn, cfac, R_up):
        return
    if (cst, cn) in raw_clouds:
        a, b, cv, rhs = cfac
        mx = max(a * e + b * t3 + cv * t0 for e, t3, t0 in raw_clouds[(cst, cn)])
        assert mx <= rhs, f"Facet {cfac} violated on raw cloud R{cst} n={cn}: {mx} > {rhs}"
        return
    if (cst, cn) in verified_hulls and cfac in verified_hulls[(cst, cn)]:
        return
    a, b, cv, rhs = cfac
    if b == 0 and cv == 0:
        lo, hi = get_eb_verified(verified_eb, cst[0], cst[1], cn)
        if (a > 0 and rhs >= a * hi) or (a < 0 and rhs >= a * lo):
            return
    raise AssertionError(f"UNVERIFIED 3D hull facet in SDP: R{cst} n={cn} {cfac}")


# ---------------------------------------------------------------------------
# 2. Build Verified Active Inequality Rows From Scratch From Semantic Tags
# ---------------------------------------------------------------------------
def _tag_idx(v, bound: int) -> int:
    """An index taken from a semantic tag must be a genuine int in [0, bound) (no bools, no negative wrap-around)."""
    assert ev._is_index(v, bound), f"semantic-tag index {v!r} outside [0, {bound})"
    return v


def _tag_side(v) -> str:
    assert v in ("plus", "minus"), f"semantic-tag side {v!r} is neither 'plus' nor 'minus'"
    return v


def _tag_int(v) -> int:
    assert isinstance(v, int) and not isinstance(v, bool), f"semantic-tag integer {v!r} is not a genuine int"
    return v


def build_verified_active_le_row(
    tag: list,
    fam: dict,
    n: int,
    slots: dict,
    R_up: dict,
    verified_eb: dict,
    verified_hulls: dict,
    raw_clouds: dict,
    am25_ext_clouds: dict,
    am25_mid_ranges: dict,
    e_lb_hyp: Optional[int] = None,
    r36_4v5v_rows: Optional[list] = None,
) -> Tuple[Dict[int, Fraction], Fraction]:
    s, t, m = fam["s"], fam["t"], fam["m"]
    assert isinstance(tag, list) and len(tag) >= 2, f"Malformed semantic tag: {tag!r}"
    kind = tag[0]
    sc_nd = Fraction(n)
    sc_T = Fraction(comb(n, 3))
    sc_4 = Fraction(comb(n, 4))
    sc_5 = Fraction(comb(n, 5))
    ds = slots["ds"]
    st_nd, st_Tp, st_Tm = slots["st_nd"], slots["st_Tp"], slots["st_Tm"]

    if kind == "r36_4v5v_cut":
        assert r36_4v5v_rows is not None
        cut_idx = _tag_idx(tag[1], len(r36_4v5v_rows))
        alpha = ev.parse_exact(tag[2])
        assert alpha > 0
        base_r = r36_4v5v_rows[cut_idx]
        return {h: alpha * v for h, v in base_r.items()}, Fraction(0)

    if kind == "e_lb_hyp":
        elb = tag[1]
        assert e_lb_hyp is not None and ev._is_index(elb, 10**9) and elb == e_lb_hyp
        c2n = comb(n, 2); c2m = comb(m, 2)
        rd = {}
        for h, H in enumerate(fam["gq"][m]):
            if H["num_edges"] > 0:
                rd[h] = -Fraction(c2n * H["num_edges"], c2m)
        return rd, Fraction(-elb)

    if kind == "self_hull":
        assert isinstance(tag[1], list) and len(tag[1]) == 4
        a, b, cv, rhs = tuple(_tag_int(x) for x in tag[1])
        _assert_facet_certified((s, t), n, (a, b, cv, rhs), R_up, verified_eb, verified_hulls, raw_clouds)
        nm = len(fam["gq"][m])
        k3_id = [J["id"] for J in fam["gq"][3] if J["num_edges"] == 3][0]
        i3_id = [J["id"] for J in fam["gq"][3] if J["num_edges"] == 0][0]
        k3_cnt = [0] * nm
        for h, cnt in fam["nz_rows"][3][k3_id]:
            k3_cnt[h] = cnt
        i3_cnt = [0] * nm
        for h, cnt in fam["nz_rows"][3][i3_id]:
            i3_cnt[h] = cnt
        c2n, c3n, c2m, c3m = comb(n, 2), comb(n, 3), comb(m, 2), comb(m, 3)
        rd = {}
        for h, H in enumerate(fam["gq"][m]):
            val = (Fraction(a * c2n * H["num_edges"], c2m)
                   + Fraction(b * c3n * k3_cnt[h], c3m)
                   + Fraction(cv * c3n * i3_cnt[h], c3m))
            if val != 0:
                rd[h] = val
        return rd, Fraction(rhs)

    if kind in ("v_e_lo", "v_e_hi"):
        side, idx, val = _tag_side(tag[1]), _tag_idx(tag[2], len(ds)), _tag_int(tag[3])
        sub_s, sub_t = (s - 1, t) if side == "plus" else (s, t - 1)
        sz = ds[idx] if side == "plus" else (n - 1 - ds[idx])
        lo_ok, hi_ok = get_eb_verified(verified_eb, sub_s, sub_t, sz)
        st_Tv = st_Tp if side == "plus" else st_Tm
        if kind == "v_e_lo":
            assert val <= lo_ok, f"Unverified v_e_lo R({sub_s},{sub_t},{sz}): {val} > {lo_ok}"
            rd = {st_Tv + idx: Fraction(-1)}
            if val != 0: rd[st_nd + idx] = Fraction(val) * sc_nd / sc_T
            return rd, Fraction(0)
        else:
            assert val >= hi_ok, f"Unverified v_e_hi R({sub_s},{sub_t},{sz}): {val} < {hi_ok}"
            rd = {st_Tv + idx: Fraction(1)}
            if val != 0: rd[st_nd + idx] = Fraction(-val) * sc_nd / sc_T
            return rd, Fraction(0)

    if kind == "v_goodman":
        side, idx, which = _tag_side(tag[1]), _tag_idx(tag[2], len(ds)), tag[3]
        vi = slots["v_tri"][side]
        sz = vi["sizes"][idx]
        if which == "3K<=Ch":
            return {vi["st_K"] + idx: Fraction(3), vi["st_Ch"] + idx: Fraction(-1)}, Fraction(0)
        elif which == "Ch+I-2K<=C3":
            return {vi["st_Ch"] + idx: Fraction(1), vi["st_I"] + idx: Fraction(1),
                    vi["st_K"] + idx: Fraction(-2), st_nd + idx: -Fraction(comb(sz, 3)) * sc_nd / sc_4}, Fraction(0)
        raise AssertionError(f"Unknown v_goodman {which}")

    if kind == "v_bdm_by_e":
        side, idx, which = _tag_side(tag[1]), _tag_idx(tag[2], len(ds)), tag[3]
        vi = slots["v_tri"][side]
        st_w, es, by_e = vi["by_e_w"][idx]
        mp_col = {"K_lo": (vi["st_K"], 0, True), "K_hi": (vi["st_K"], 1, False),
                  "I_lo": (vi["st_I"], 2, True), "I_hi": (vi["st_I"], 3, False),
                  "Ch_lo": (vi["st_Ch"], 4, True), "Ch_hi": (vi["st_Ch"], 5, False)}
        assert which in mp_col, f"Unknown v_bdm_by_e {which!r}"
        st_s, col_i, is_lo = mp_col[which]
        if is_lo:
            rd = {st_w + j: Fraction(by_e[es[j]][col_i]) * sc_nd / sc_4 for j in range(len(es)) if by_e[es[j]][col_i] != 0}
            rd[st_s + idx] = Fraction(-1)
        else:
            rd = {st_w + j: Fraction(-by_e[es[j]][col_i]) * sc_nd / sc_4 for j in range(len(es)) if by_e[es[j]][col_i] != 0}
            rd[st_s + idx] = Fraction(1)
        return rd, Fraction(0)

    if kind == "v_hull":
        assert isinstance(tag[3], list) and len(tag[3]) == 4
        side, idx, fac = _tag_side(tag[1]), _tag_idx(tag[2], len(ds)), tuple(_tag_int(x) for x in tag[3])
        vi = slots["v_tri"][side]
        sub_st = vi["sub_st"]
        sz = vi["sizes"][idx]
        _assert_facet_certified(sub_st, sz, fac, R_up, verified_eb, verified_hulls, raw_clouds)
        a, b, cv, rhs = fac
        rd = {}
        if a != 0: rd[vi["st_Tv"] + idx] = Fraction(a) * sc_T / sc_4
        if b != 0: rd[vi["st_K"] + idx] = Fraction(b)
        if cv != 0: rd[vi["st_I"] + idx] = Fraction(cv)
        if rhs != 0: rd[st_nd + idx] = Fraction(-rhs) * sc_nd / sc_4
        return rd, Fraction(0)

    if kind in ("pw_ext", "pw_mid_lo", "pw_mid_hi", "pw_mid"):
        side, idx = _tag_side(tag[1]), _tag_idx(tag[2], len(ds))
        vi = slots["v_tri"][side]
        sz = vi["sizes"][idx]
        pwi = vi["pw"][idx]
        is_comp = pwi["is_comp"]
        if kind == "pw_ext":
            j_ext, b, cv, rhs = _tag_idx(tag[3], len(pwi["ext_es"])), _tag_int(tag[4]), _tag_int(tag[5]), _tag_int(tag[6])
            ek = pwi["ext_es"][j_ext]
            ek_45 = (comb(sz, 2) - ek) if is_comp else ek
            pts_sl = am25_ext_clouds[(sz, ek_45)]
            mx = max((b * t0 + cv * t3) if is_comp else (b * t3 + cv * t0) for _, t3, t0 in pts_sl)
            assert mx <= rhs, f"pw_ext violated on AM25 r45{sz}.{ek_45}: {mx} > {rhs}"
            rd = {}
            if b != 0: rd[pwi["st_Ke"] + j_ext] = Fraction(b)
            if cv != 0: rd[pwi["st_Ie"] + j_ext] = Fraction(cv)
            if rhs != 0: rd[pwi["st_we"] + j_ext] = Fraction(-rhs) * sc_nd / sc_4
            return rd, Fraction(0)
        if kind == "pw_mid_lo":
            mlo = pwi["mid_range"][0]
            return {pwi["wm"]: Fraction(mlo) * sc_nd / sc_T, pwi["Tm"]: Fraction(-1)}, Fraction(0)
        if kind == "pw_mid_hi":
            mhi = pwi["mid_range"][1]
            return {pwi["Tm"]: Fraction(1), pwi["wm"]: Fraction(-mhi) * sc_nd / sc_T}, Fraction(0)
        if kind == "pw_mid":
            assert isinstance(tag[3], list) and len(tag[3]) == 4
            a, b, cv, rhs = tuple(_tag_int(x) for x in tag[3])
            if is_comp:
                c2 = comb(sz, 2)
                fac45 = (-a, cv, b, rhs - a * c2)
            else:
                fac45 = (a, b, cv, rhs)
            a0, b0, c0, rhs0 = fac45
            mlo45, mhi45 = am25_mid_ranges[sz]
            ok_mid = (
                (((4, 5), sz, "mid") in verified_hulls and fac45 in verified_hulls[((4, 5), sz, "mid")])
                or (((4, 5), sz) in verified_hulls and fac45 in verified_hulls[((4, 5), sz)])
                or (b0 == 0 and c0 == 0 and ((a0 > 0 and rhs0 >= a0 * mhi45) or (a0 < 0 and rhs0 >= a0 * mlo45)))
                or pla.is_elementary_combinatorial_facet((4, 5), sz, fac45, R_up)
            )
            assert ok_mid, f"Unverified pw_mid R(4,5,{sz}): {fac45}"
            rd = {}
            if a != 0: rd[pwi["Tm"]] = Fraction(a) * sc_T / sc_4
            if b != 0: rd[pwi["Km"]] = Fraction(b)
            if cv != 0: rd[pwi["Im"]] = Fraction(cv)
            if rhs != 0: rd[pwi["wm"]] = Fraction(-rhs) * sc_nd / sc_4
            return rd, Fraction(0)

    if kind in ("p_e_lo", "p_e_hi", "p_goodman", "p_bdm_by_e", "p_hull"):
        pkey = tag[1]
        assert pkey in slots["pairs"], f"Unknown pair key {pkey!r}"
        pi = slots["pairs"][pkey]
        idx = _tag_idx(tag[2], len(pi["cs"]))
        sub_st = pi["sub_st"]
        c = pi["cs"][idx]
        sc_m, sc_u = pi["sc_m"], pi["sc_u"]
        st_m, st_u = pi["st_m"], pi["st_u"]
        if kind == "p_e_lo":
            val = _tag_int(tag[3])
            lo_ok, _ = get_eb_verified(verified_eb, sub_st[0], sub_st[1], c)
            assert val <= lo_ok, f"Unverified p_e_lo R{sub_st} c={c}: {val} > {lo_ok}"
            rd = {st_u + idx: Fraction(-1)}
            if val != 0: rd[st_m + idx] = Fraction(val) * sc_m / sc_u
            return rd, Fraction(0)
        if kind == "p_e_hi":
            val = _tag_int(tag[3])
            _, hi_ok = get_eb_verified(verified_eb, sub_st[0], sub_st[1], c)
            assert val >= hi_ok, f"Unverified p_e_hi R{sub_st} c={c}: {val} < {hi_ok}"
            rd = {st_u + idx: Fraction(1)}
            if val != 0: rd[st_m + idx] = Fraction(-val) * sc_m / sc_u
            return rd, Fraction(0)
        tr = pi["tri"]
        assert tr is not None, f"Pair key {pkey!r} has no triangle variables"
        if kind == "p_goodman":
            which = tag[3]
            if which == "3K<=Ch":
                return {tr["st_pK"] + idx: Fraction(3), tr["st_pCh"] + idx: Fraction(-1)}, Fraction(0)
            elif which == "Ch+I-2K<=C3":
                return {tr["st_pCh"] + idx: Fraction(1), tr["st_pI"] + idx: Fraction(1),
                        tr["st_pK"] + idx: Fraction(-2), st_m + idx: -Fraction(comb(c, 3)) * sc_m / sc_5}, Fraction(0)
            raise AssertionError(f"Unknown p_goodman {which!r}")
        if kind == "p_bdm_by_e":
            which = tag[3]
            st_w, es, by_e = tr["by_e_w"][idx]
            mp_col = {"K_lo": (tr["st_pK"], 0, True), "K_hi": (tr["st_pK"], 1, False),
                      "I_lo": (tr["st_pI"], 2, True), "I_hi": (tr["st_pI"], 3, False),
                      "Ch_lo": (tr["st_pCh"], 4, True), "Ch_hi": (tr["st_pCh"], 5, False)}
            assert which in mp_col, f"Unknown p_bdm_by_e {which!r}"
            st_s, col_i, is_lo = mp_col[which]
            if is_lo:
                rd = {st_w + j: Fraction(by_e[es[j]][col_i]) * sc_m / sc_5 for j in range(len(es)) if by_e[es[j]][col_i] != 0}
                rd[st_s + idx] = Fraction(-1)
            else:
                rd = {st_w + j: Fraction(-by_e[es[j]][col_i]) * sc_m / sc_5 for j in range(len(es)) if by_e[es[j]][col_i] != 0}
                rd[st_s + idx] = Fraction(1)
            return rd, Fraction(0)
        if kind == "p_hull":
            assert isinstance(tag[3], list) and len(tag[3]) == 4
            fac = tuple(_tag_int(x) for x in tag[3])
            _assert_facet_certified(sub_st, c, fac, R_up, verified_eb, verified_hulls, raw_clouds)
            a, b, cv, rhs = fac
            rd = {}
            if a != 0: rd[st_u + idx] = Fraction(a) * sc_u / sc_5
            if b != 0: rd[tr["st_pK"] + idx] = Fraction(b)
            if cv != 0: rd[tr["st_pI"] + idx] = Fraction(cv)
            if rhs != 0: rd[st_m + idx] = Fraction(-rhs) * sc_m / sc_5
            return rd, Fraction(0)

    raise AssertionError(f"Unknown active_le semantic tag: {tag}")


# ---------------------------------------------------------------------------
# 3. Direct Contraction for Direct-Tuple Common-Neighborhood Blocks (m=7 R(5,6))
# ---------------------------------------------------------------------------
def contract_nbhd_loc_Z_exact(n: int, fam: dict, meta: dict, nbhd_tab: dict, Z: List[List[Fraction]],
                              R_up: dict, verified_eb: dict) -> List[Fraction]:
    s, t, m = fam["s"], fam["t"], fam["m"]
    nm = len(fam["gq"][m])
    d_dim = len(Z)
    D_z = 1
    for i in range(d_dim):
        for j in range(i, d_dim):
            D_z = math.lcm(D_z, Z[i][j].denominator)
    Z_wt = [[(2 if i != j else 1) * (Z[i][j].numerator * (D_z // Z[i][j].denominator)) for j in range(d_dim)] for i in range(d_dim)]

    kind = meta["kind"]
    if kind == "k3_lin":
        is_red = bool(meta["is_red"])
        c_max = int(meta["c_max"])
        exp_cmax = min(n - 3, R_up[(s - 3, t)] - 1) if is_red else min(n - 3, R_up[(s, t - 3)] - 1)
        assert c_max == exp_cmax and d_dim == 8
        C_arr, T_arr = nbhd_tab[("k3", is_red)]
        sc = [Fraction(comb(n, q), comb(m, q)) / comb(n, 6) for q in (4, 5, 6)]
        D_sc = math.lcm(*(v.denominator for v in sc))
        sc_i = [int(v * D_sc) for v in sc]
        denom = D_z * D_sc
        out = []
        for h in range(nm):
            Ch = C_arr[h]; Th = T_arr[h]
            num = 0
            for a in range(8):
                Za = Z_wt[a]
                for b in range(a, 8):
                    zw = Za[b]
                    if zw == 0:
                        continue
                    s_ab = 0
                    for qi in range(3):
                        s_ab += sc_i[qi] * (c_max * Ch[qi][a][b] - Th[qi][a][b])
                    num += zw * s_ab
            out.append(Fraction(num, denom) if num else Fraction(0))
        return out

    if kind == "k2_weighted":
        er = int(meta["edge_req"]); tp = int(meta["target_pat"])
        sub_s, sub_t = map(int, meta["sub_st"])
        c_max = int(meta["c_max"])
        assert ((er, tp) == (1, 3) and (sub_s, sub_t) == (s - 2, t)) or \
               ((er, tp) == (0, 0) and (sub_s, sub_t) == (s, t - 2))
        assert c_max == min(n - 2, R_up[(sub_s, sub_t)] - 1) and d_dim == 4
        lin_b = ev.parse_exact(meta["lin_b"])
        lin_a = ev.parse_exact(meta["lin_a"])
        quad_c2 = ev.parse_exact(meta["quad_c2"])
        sign_e = ev.parse_exact(meta["sign_e"])
        for c in range(c_max + 1):
            elo, ehi = get_eb_verified(verified_eb, sub_s, sub_t, c)
            for e_test in (elo, ehi):
                assert lin_b + lin_a * c + quad_c2 * comb(c, 2) + sign_e * e_test >= 0, "Unsound edge envelope weight!"
        B_arr, A_arr, Q_arr, E_arr = nbhd_tab[("k2", er, tp)]
        sc = [Fraction(comb(n, q), comb(m, q)) / comb(n, 6) for q in (3, 4, 5, 6)]
        D_sc = math.lcm(*(v.denominator for v in sc))
        sc_i = [int(v * D_sc) for v in sc]
        D_w = math.lcm(lin_b.denominator, lin_a.denominator, quad_c2.denominator, sign_e.denominator)
        ib, ia, iq, ie = int(lin_b * D_w), int(lin_a * D_w), int(quad_c2 * D_w), int(sign_e * D_w)
        denom = D_z * D_sc * D_w
        out = []
        for h in range(nm):
            Bh, Ah, Qh, Eh = B_arr[h], A_arr[h], Q_arr[h], E_arr[h]
            num = 0
            for a in range(4):
                Za = Z_wt[a]
                for b in range(a, 4):
                    zw = Za[b]
                    if zw == 0:
                        continue
                    s_ab = 0
                    for qi in range(4):
                        term = ib * Bh[qi][a][b] + ia * Ah[qi][a][b] + iq * Qh[qi][a][b] + ie * Eh[qi][a][b]
                        if term:
                            s_ab += sc_i[qi] * term
                    num += zw * s_ab
            out.append(Fraction(num, denom) if num else Fraction(0))
        return out

    raise AssertionError(f"Unknown localized common-neighborhood block kind: {kind}")


# ---------------------------------------------------------------------------
# 4. Parallel Compact Ancestor SDP Checker (ZERO stored F_vars, ZERO .bin!)
# ---------------------------------------------------------------------------
_W_FAM = None
_W_N = None
_W_RUP = None
_W_EB = None
_W_DS = None
_W_EMINP = None
_W_EMAXP = None
_W_EMINM = None
_W_EMAXM = None
_W_NBHD_TAB = None


def _init_compact_worker(fam, n, R_up, verified_eb, ds, emin_p, emax_p, emin_m, emax_m, nbhd_tab):
    global _W_FAM, _W_N, _W_RUP, _W_EB, _W_DS, _W_EMINP, _W_EMAXP, _W_EMINM, _W_EMAXM, _W_NBHD_TAB
    _W_FAM = fam; _W_N = n; _W_RUP = R_up; _W_EB = verified_eb; _W_DS = ds
    _W_EMINP = emin_p; _W_EMAXP = emax_p; _W_EMINM = emin_m; _W_EMAXM = emax_m; _W_NBHD_TAB = nbhd_tab


def _compact_block_worker(args):
    bn, Z_raw, qpoly_raw, nbhd_meta = args
    ok, meth = ev.verify_psd_block_exact(Z_raw, bn)
    if not ok:
        return bn, False, meth, None
    Z = ev.parse_Z_matrix_exact(Z_raw)
    if bn in _W_FAM["blocks"]:
        vec = ffs.contract_std_Z_exact(_W_N, _W_FAM, bn, Z)
    elif nbhd_meta is not None:
        vec = contract_nbhd_loc_Z_exact(_W_N, _W_FAM, nbhd_meta, _W_NBHD_TAB, Z, _W_RUP, _W_EB)
    else:
        qpoly = tuple(ev.parse_exact(x) for x in qpoly_raw) if qpoly_raw is not None else None
        loc, c0, wf = ffs.loc_block_weights(bn, _W_FAM, _W_N, _W_RUP, _W_DS,
                                            _W_EMINP, _W_EMAXP, _W_EMINM, _W_EMAXM, quad_poly=qpoly)
        vec = ffs.contract_loc_Z_exact(_W_N, _W_FAM, loc, c0, wf, Z)
    return bn, True, meth, vec


def verify_compact_sdp_from_scratch(
    compact_cert: dict,
    fam: dict,
    coup: dict,
    extra: dict,
    R_up: dict,
    verified_eb: dict,
    verified_hulls: dict,
    raw_by_e: dict,
    raw_clouds: dict,
    am25_ext_by_n: dict,
    am25_ext_clouds: dict,
    am25_mid_ranges: dict,
    workers: int = 16,
    r36_4v5v_rows: Optional[list] = None,
    nbhd_tab: Optional[dict] = None,
) -> dict:
    """
    From-scratch verification of a compact ancestor SDP certificate (m=6, m=7, or m=8):
      1. Rebuilds n_vars, lb, ub, c, ALL A_eq/b_eq rows, and EVERY active A_le/b_le row
         from scratch using ONLY verified upstream bounds/hulls/raw clouds/cuts.
      2. Verifies EVERY Z_b >= 0 strictly (mu == 0, zero floating-point arithmetic!) AND contracts
         <Z_b, F_{b,h}> from scratch in parallel (checking K1_quad & linear envelopes!).
      3. Verifies exact rational Farkas contradiction or objective bound!
    """
    meta = compact_cert["meta"]
    for key in ("A_ge", "b_ge", "y_ge"):
        assert not compact_cert.get(key), f"Compact SDP carries unsupported '{key}' section"
    assert all(ev._is_index(meta[k], 10**6) for k in ("s", "t", "m", "n")), "s, t, m, n must be non-negative integers"
    s, t, m, n = meta["s"], meta["t"], meta["m"], meta["n"]
    assert (s, t, m) == (fam["s"], fam["t"], fam["m"])
    assert n >= m, f"compact SDP certificate for n={n} < m={m}"
    assert meta["mode"] in ("sdp_bound", "sdp_infeasible"), f"Unexpected compact SDP mode {meta['mode']!r}"
    nm = len(fam["gq"][m])

    sk_kw = meta["skeleton_kwargs"]
    nvars, lbs, ubs, eq_rows, b_eq, slots = build_sdp_skeleton(
        fam, coup, extra, n, R_up, raw_by_e, am25_ext_by_n, am25_mid_ranges,
        use_enh_lp=bool(sk_kw["use_enh_lp"]),
        use_pw=bool(sk_kw["use_pw"]),
        use_v_bdm_by_e=bool(sk_kw["use_v_bdm_by_e"]),
        use_v_hulls_plus=bool(sk_kw["use_v_hulls_plus"]),
        use_v_hulls_minus=bool(sk_kw["use_v_hulls_minus"]),
        pair_enh_keys=tuple(sk_kw["pair_enh_keys"]),
        include_tri_plus=bool(sk_kw["include_tri_plus"]),
        include_tri_minus=bool(sk_kw["include_tri_minus"]),
    )
    assert ev._is_index(meta["n_vars"], 10**9) and nvars == meta["n_vars"], f"n_vars mismatch: built={nvars} != cert={meta['n_vars']}"
    y_eq = [ev.parse_exact(v) for v in compact_cert["y_eq"]]
    assert len(y_eq) == len(eq_rows), f"n_eq mismatch: built={len(eq_rows)} != cert={len(y_eq)}"

    le_rows = []
    b_le = []
    y_le = []
    e_lb_hyp = meta.get("e_lb_hyp")
    assert e_lb_hyp is None or (meta["mode"] == "sdp_infeasible" and ev._is_index(e_lb_hyp, 10**9)), \
        "a hypothesis row e(G) >= e_lb_hyp is only allowed in an infeasibility certificate"
    for ent in compact_cert["active_le"]:
        yv = ev.parse_exact(ent["y"])
        assert yv > 0
        rd, bv = build_verified_active_le_row(
            ent["tag"], fam, n, slots, R_up, verified_eb, verified_hulls,
            raw_clouds, am25_ext_clouds, am25_mid_ranges,
            e_lb_hyp=e_lb_hyp, r36_4v5v_rows=r36_4v5v_rows,
        )
        le_rows.append(rd)
        b_le.append(bv)
        y_le.append(yv)

    ds = slots["ds"]
    emin_p = [get_eb_verified(verified_eb, s - 1, t, d)[0] for d in ds]
    emax_p = [get_eb_verified(verified_eb, s - 1, t, d)[1] for d in ds]
    emin_m = [get_eb_verified(verified_eb, s, t - 1, n - 1 - d)[0] for d in ds]
    emax_m = [get_eb_verified(verified_eb, s, t - 1, n - 1 - d)[1] for d in ds]

    qpolys = compact_cert.get("quad_polys", {})
    bnames = [b["name"] for b in compact_cert["Z_blocks"]]
    assert len(set(bnames)) == len(bnames), "Duplicate Z_blocks names in compact SDP"
    tasks = [(b["name"], b["Z"], qpolys.get(b["name"]), b.get("nbhd_meta")) for b in compact_cert["Z_blocks"]]

    sdp_coeff = [Fraction(0)] * nvars
    _init_compact_worker(fam, n, R_up, verified_eb, ds, emin_p, emax_p, emin_m, emax_m, nbhd_tab)
    if workers > 1 and len(tasks) > 1 and "fork" in mp.get_all_start_methods():
        ctx = mp.get_context("fork")
        with ProcessPoolExecutor(max_workers=min(workers, len(tasks)), mp_context=ctx) as ex:
            results = list(ex.map(_compact_block_worker, tasks))
    else:
        results = [_compact_block_worker(tsk) for tsk in tasks]

    for bn, ok, meth, vec in results:
        if not ok:
            raise AssertionError(f"Compact SDP PSD FAIL on {bn}: {meth}")
        for h, v in enumerate(vec):
            if v != 0:
                sdp_coeff[h] += v

    mode = meta["mode"]
    sense = meta.get("sense")
    c_vec = None
    claimed = None
    int_obj = bool(meta.get("integer_objective", False))
    if mode == "sdp_bound":
        c2n = comb(n, 2); c2m = comb(m, 2)
        c_vec = [Fraction(c2n * H["num_edges"], c2m) for H in fam["gq"][m]] + [Fraction(0)] * (nvars - nm)
        claimed = ev.parse_exact(meta["claimed_bound"])

    a = list(sdp_coeff)
    for row, y in zip(eq_rows, y_eq):
        if y != 0:
            for col, val in row.items():
                a[col] += y * val
    for row, y in zip(le_rows, y_le):
        if y != 0:
            for col, val in row.items():
                a[col] -= y * val
    rhs = ev._dot_exact(b_eq, y_eq) - ev._dot_exact(b_le, y_le)

    res = ev._check_certificate_inequality(
        mode, nvars, lbs, ubs, a, rhs,
        sense=sense, c=c_vec, claimed=claimed, int_obj=int_obj,
    )
    res["n_blocks"] = len(tasks)
    res["max_mu"] = Fraction(0)
    res["n_active_le"] = len(le_rows)
    return res
