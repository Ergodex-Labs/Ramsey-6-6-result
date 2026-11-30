#!/usr/bin/env python3
"""
Pure-Python Standard-Library Exact Primal-Semantics & Exact-Rational Dual LP Auditor.

For every LP certificate (a template plus sparse dual multipliers per facet) this module verifies BOTH:
  1. The exact-rational dual inequality (pure `fractions.Fraction`, zero floating-point arithmetic), AND
  2. That the template's feasible region contains the true vector of every real R(s,t,n)-graph:
       - `lp_template_audit.audit_template` regenerates EVERY equality row from first principles and checks
         variable families, canonical ASCII variable names, degree range, pair-class completeness, trivial
         variable bounds, and slice partitions;
       - `_verify_single_active_row` requires every active inequality row to belong to exactly one of the
         eight justified families, with exact variable sets and zero catch-all acceptance:
           1. bounds on e(G) already in the verified registry (or mid-slice range),
           2. elementary combinatorics (Goodman tangents, 3*t3 <= (R(s-2,t)-1)*e, degree-box Goodman, ...),
           3. exhaustively verified C++17 gluing lemmas (`G4`, `G3`, `R55-E130`, `R55-E128`,
              `R55-E127-ET0`, `R55-N23-E121`) with exact variable sets and vertex-count bounds,
           4. split point clouds of the raw complete `r45_24.g6` catalog,
           5. complete extreme-edge `r45extreme` slices or verified mid-slice hull facets,
           6. pair-region edge sums `S_*` checked against per-class edge bounds,
           7. degree-slice bounds, 3D hull facets, and Goodman tangents on N(v) / M(v),
           8. 4-vertex/triple extension-counting inequalities.
"""
from fractions import Fraction
import math
from math import comb
import re
from typing import Set, Tuple

import exact_rational_dual as ev
import lp_template_audit as lta

if not __debug__:  # pragma: no cover
    raise RuntimeError("This verifier relies on assert statements; do not run Python with -O / PYTHONOPTIMIZE.")


def turan_edge_bounds(s: int, t: int, n: int) -> Tuple[int, int]:
    """Elementary Turan theorem (1941): exact edge box [C(n,2)-ex(n,K_t), ex(n,K_s)]."""
    if n <= 1:
        return (0, 0)
    def ex_k(nv, r):
        if r <= 0:
            return 0
        q, rem = divmod(nv, r)
        return comb(nv, 2) - (rem * comb(q + 1, 2) + (r - rem) * comb(q, 2))
    return (comb(n, 2) - ex_k(n, t - 1), ex_k(n, s - 1))


def canon_facet_st(st: Tuple[int, int], n: int, fac: Tuple[int, int, int, int]):
    s, t = st
    a, b, cv, rhs = fac
    if s <= t:
        return (s, t), n, (a, b, cv, rhs)
    c2 = comb(n, 2)
    return (t, s), n, (-a, cv, b, rhs - a * c2)


def check_goodman_tangent(rdict: dict, d_var: str, e_var: str, t3_var: str, t0_var: str, m: int) -> bool:
    """Verify exact Goodman inequality: m*(t3+t0) >= m*C(m,3) + (4*e0 - m*(m-1))*e - 2*e0^2."""
    if rdict.get(t3_var) != Fraction(m) or rdict.get(t0_var) != Fraction(m):
        return False
    ce = rdict.get(e_var, Fraction(0))
    cx = rdict.get(d_var, Fraction(0))
    num = Fraction(m * (m - 1)) - ce
    if num.denominator != 1 or int(num) % 4 != 0:
        return False
    e0 = int(num) // 4
    rhs_const = Fraction(m * comb(m, 3) - 2 * e0 * e0)
    return cx == -rhs_const


def is_elementary_combinatorial_facet(st: Tuple[int, int], n: int, fac: Tuple[int, int, int, int], R_up: dict) -> bool:
    """Check if a*e + b*t3 + c*t0 <= rhs holds for EVERY R(s,t,n) graph purely by elementary combinatorics."""
    s, t = st
    a, b, cv, rhs = fac
    c2 = comb(n, 2)
    c3 = comb(n, 3)

    def _rup(ss, tt):
        if ss <= 1 or tt <= 1:
            return 1
        if ss == 2:
            return tt
        if tt == 2:
            return ss
        return R_up.get((ss, tt), n + 1)

    if n <= 2:
        pts_tiny = [(e, 0, 0) for e in range(c2 + 1) if not (s <= 2 and e > 0) and not (t <= 2 and e < c2)]
        return all(a * e + b * t3 + cv * t0 <= rhs for e, t3, t0 in pts_tiny)
    if n == 3:
        pts_tiny = [(0, 0, 1), (1, 0, 0), (2, 0, 0), (3, 1, 0)]
        pts_tiny = [(e, t3, t0) for (e, t3, t0) in pts_tiny if not (s <= 3 and t3 > 0) and not (t <= 3 and t0 > 0)]
        return all(a * e + b * t3 + cv * t0 <= rhs for e, t3, t0 in pts_tiny)
    if (a, b, cv) == (0, -1, 0) and rhs >= 0:
        return True
    if (a, b, cv) == (0, 0, -1) and rhs >= 0:
        return True
    if b == 0 and cv == 0:
        if a < 0 and rhs >= 0:
            return True
        if a > 0 and rhs >= a * c2:
            return True
    if a == 0 and b == cv and b > 0 and rhs >= b * c3:
        return True
    r_red = min(n - 2, _rup(s - 2, t) - 1) if n >= 2 else 0
    r_blu = min(n - 2, _rup(s, t - 2) - 1) if n >= 2 else 0
    if b == 3 and cv == 0 and a <= -r_red and rhs >= 0:
        return True
    if b == 0 and cv == 3 and a >= r_blu and rhs >= a * c2:
        return True
    if s <= 3 and a == 0 and cv == 0 and b > 0 and rhs >= 0:
        return True
    if t <= 3 and a == 0 and b == 0 and cv > 0 and rhs >= 0:
        return True
    d_max = min(n - 1, _rup(s - 1, t) - 1)
    d_min = max(0, n - _rup(s, t - 1))
    if b == 2 and cv == 2 and a == 2 * (n - 1 - d_min - d_max) and rhs >= 2 * c3 - n * d_min * d_max:
        return True
    if b == 2 and cv == 2 and a == 2 * (n - 1 - d_max) and rhs >= 2 * c3:
        return True
    if b == 1 and cv == 1 and a == (n - 1 - d_min - d_max) and 2 * rhs >= 2 * c3 - n * d_min * d_max:
        return True
    return False


_VALID_R24_RULES = ("e_ge_130", "e_ge_128", "e_ge_127_or_11e_t0_ge_1690")


def _select_r24_subset(pts_24: list, pts_24_comp: list, st_self: Tuple[int, int], n_self: int,
                       r24_rule: str, side: str, suf: str):
    """Select the exact subset of raw R(4,5,24) graphs corresponding to a split gluing variable."""
    assert r24_rule in _VALID_R24_RULES, f"Unknown r24_split_rule {r24_rule!r}"
    assert side in ("p", "m") and suf in ("s", "o")
    if st_self == (4, 6):
        assert side == "m", "For R(4,6) only non-neighbourhoods can be R(4,5,24)-graphs"
        assert n_self in (39, 40), f"Unexpected R(4,6) n={n_self} for r24 split"
        thr = 117 if n_self == 39 else 119
        return [pt for pt in pts_24 if (pt[0] <= thr if suf == "s" else pt[0] > thr)]
    if st_self == (5, 5):
        if r24_rule == "e_ge_127_or_11e_t0_ge_1690":
            # S* = {H in R(4,5,24) : e >= 127 or 11*e + t0 >= 1690}
            if side == "p":
                return [pt for pt in pts_24 if ((pt[0] >= 127 or 11 * pt[0] + pt[2] >= 1690) if suf == "s"
                                                else not (pt[0] >= 127 or 11 * pt[0] + pt[2] >= 1690))]
            return [pt for pt in pts_24_comp if (((276 - pt[0]) >= 127 or 11 * (276 - pt[0]) + pt[1] >= 1690) if suf == "s"
                                                 else not ((276 - pt[0]) >= 127 or 11 * (276 - pt[0]) + pt[1] >= 1690))]
        thr = 128 if r24_rule == "e_ge_128" else 130
        if side == "p":
            return [pt for pt in pts_24 if (pt[0] >= thr if suf == "s" else pt[0] < thr)]
        cthr = 276 - thr
        return [pt for pt in pts_24_comp if (pt[0] <= cthr if suf == "s" else pt[0] > cthr)]
    raise AssertionError(f"r24 split not supported on R{st_self}")


def verify_lp_cert_primal_and_dual(
    cert: dict,
    st_self: Tuple[int, int],
    n_self: int,
    R_up: dict,
    verified_eb: dict,
    verified_hulls: dict,
    raw_clouds: dict,
    am25_ext_clouds: dict,
    am25_mid_ranges: dict,
    verified_gluing: Set[str],
    allow_mid_range_self: bool = False,
) -> dict:
    """Single-certificate entry point routed through the exact same hardened template-group pipeline."""
    assert ev._is_index(cert["n_vars"], 10**9), f"Malformed n_vars: {cert.get('n_vars')!r}"
    n_vars = cert["n_vars"]
    empty = {"shape": [0, n_vars], "triplets": []}
    tmpl = {"n_vars": n_vars, "var_names": cert["var_names"], "lb": cert["lb"], "ub": cert["ub"],
            "A_eq": cert.get("A_eq") or empty, "b_eq": cert.get("b_eq", []),
            "A_le": cert.get("A_le") or empty, "b_le": cert.get("b_le", []),
            "A_ge": cert.get("A_ge") or empty, "b_ge": cert.get("b_ge", [])}
    nz = lambda key: [[i, v] for i, v in enumerate(cert.get(key, [])) if ev.parse_exact(v) != 0]
    facet = {"id": cert.get("id", ""), "st": list(st_self), "n": n_self, "mode": cert["mode"], "sense": cert["sense"],
             "claim": cert.get("claim", ""), "r24_split_rule": cert.get("r24_split_rule", "e_ge_130"),
             "integer_objective": bool(cert.get("integer_objective", False)),
             "claimed_bound": cert["claimed_bound"], "c_nz": nz("c"),
             "y_eq_nz": nz("y_eq"), "y_le_nz": nz("y_le"), "y_ge_nz": nz("y_ge")}
    (_, _, proved_facet, _), = verify_lp_template_group(
        {"template": tmpl, "facets": [facet]},
        R_up, verified_eb, verified_hulls, raw_clouds, am25_ext_clouds, am25_mid_ranges,
        verified_gluing, allow_mid_range_self=allow_mid_range_self,
    )
    return {"pass": True, "facet": proved_facet}


def _verify_single_active_row(
    kind: str, rdict: dict, bval: Fraction,
    st_self: Tuple[int, int], n_self: int, r24_rule: str,
    ds: list, pts_24: list, pts_24_comp: list,
    R_up: dict, verified_hulls: dict, am25_ext_clouds: dict, am25_mid_ranges: dict,
    verified_gluing: Set[str], allow_mid_range_self: bool, eb_of, verify_facet_sound, tinfo: dict,
):
    """Decide whether ONE active inequality row is a true statement about every real R(s,t,n)-graph.
    Every row must fall into one of the eight recognised families; there is no catch-all acceptance."""
    s, t = st_self
    keys = set(rdict.keys())
    assert keys and kind in ("le", "ge") and all(v != 0 for v in rdict.values()), f"Malformed active LP row ({kind}): {rdict}"

    # 1. Bound on e(G) itself
    if keys == {"e"}:
        coef = rdict["e"]
        bound = bval / coef
        is_hi = (kind == "le" and coef > 0) or (kind == "ge" and coef < 0)
        if allow_mid_range_self and st_self == (4, 5) and n_self in am25_mid_ranges:
            mlo, mhi = am25_mid_ranges[n_self]
            assert (bound >= mhi) if is_hi else (bound <= mlo), f"Unverified mid-slice e bound {rdict} {kind} {bval}"
            return
        lo_ok, hi_ok = eb_of(s, t, n_self)
        assert (bound >= hi_ok) if is_hi else (bound <= lo_ok), f"Unverified self e bound {rdict} {kind} {bval}"
        return

    # 2. Elementary combinatorial inequality in (e, T3, T0) of G itself
    if keys <= {"e", "T3", "T0"}:
        sgn = Fraction(1) if kind == "le" else Fraction(-1)
        a = sgn * rdict.get("e", Fraction(0))
        b = sgn * rdict.get("T3", Fraction(0))
        cv = sgn * rdict.get("T0", Fraction(0))
        rhs = sgn * bval
        assert a.denominator == 1 and b.denominator == 1 and cv.denominator == 1 and rhs.denominator == 1
        assert is_elementary_combinatorial_facet(st_self, n_self, (int(a), int(b), int(cv), int(rhs)), R_up), (
            f"Unverified global (e,T3,T0) row on R{st_self} n={n_self}: {(int(a), int(b), int(cv), int(rhs))}"
        )
        return

    # 3. Exhaustively verified gluing lemmas (exact variable sets, exact n, coefficient 1 everywhere)
    if bval != 0 and (any(k.startswith("r24_") for k in keys) or any(k.startswith("pw") for k in keys)):
        assert kind == "le" and all(v == 1 for v in rdict.values()), f"Malformed gluing row: {rdict} {kind} {bval}"
        g3 = ({"pwm_16_e101", "pwm_16_e102", "pwm_17_e88", "pwm_17_e89", "r24_m_ws"},
              {"pwm_16_e101", "pwm_16_e102", "pwm_17_e88", "pwm_17_e89", "r24_m_119_0_ws"})
        g4 = ({"pwm_15_e101", "pwm_15_e102", "r24_m_ws"}, {"pwm_15_e101", "pwm_15_e102", "r24_m_117_0_ws"})
        if st_self == (4, 6) and n_self == 40 and bval == 3 and keys in g3:
            assert "G3" in verified_gluing
            return
        if st_self == (4, 6) and n_self == 39 and bval == 3 and keys in g4:
            assert "G4" in verified_gluing
            return
        if st_self == (5, 5) and n_self >= 37 and bval == 4 and keys in ({"r24_m_ws"}, {"r24_p_ws"}):
            # One family at a time: each lemma bounds N+ and N- separately by 4, never their union.
            assert r24_rule in _VALID_R24_RULES, f"Unknown r24_split_rule {r24_rule!r}"
            if r24_rule == "e_ge_127_or_11e_t0_ge_1690":
                assert "R55-E127-ET0" in verified_gluing
            elif r24_rule == "e_ge_128":
                assert "R55-E128" in verified_gluing
            else:
                assert ("R55-E128" in verified_gluing or
                        (n_self == 45 and "R55-E130" in verified_gluing)), (
                    "The direct 130-edge check applies only at order 45; other orders need the larger family.")
            return
        if st_self == (5, 5) and n_self >= 37 and bval == 4:
            # G5 (R55-N23-E121): |{v : N+(v) in R(4,5,23, e>=121)}| <= 4 and complement separately.
            d_comp = n_self - 1 - 23
            if keys == {"pwp_23_e121", "pwp_23_e122"} or keys == {f"pwm_{d_comp}_e131", f"pwm_{d_comp}_e132"}:
                assert "R55-N23-E121" in verified_gluing
                return
        raise AssertionError(f"Unverified gluing inequality on R{st_self} n={n_self}: {rdict} <= {bval}")

    # 4. Split point clouds of the complete R(4,5,24) catalog
    if any(k.startswith("r24_") for k in keys):
        assert bval == 0, f"r24 row with non-zero rhs: {rdict} {kind} {bval}"
        assert st_self in ((4, 6), (5, 5)), f"r24 row on unexpected R{st_self}"
        ms = [re.fullmatch(r"(r24_([pm])_(?:\d+_\d+_)?)(w|e|t3|t0)([so])", k) for k in keys]
        assert all(ms) and len({(m.group(1), m.group(4)) for m in ms}) == 1, f"r24 row mixes variable groups: {sorted(keys)}"
        pref, side, suf = ms[0].group(1), ms[0].group(2), ms[0].group(4)
        sgn = Fraction(1) if kind == "le" else Fraction(-1)
        a = sgn * rdict.get(f"{pref}e{suf}", Fraction(0))
        b = sgn * rdict.get(f"{pref}t3{suf}", Fraction(0))
        cv = sgn * rdict.get(f"{pref}t0{suf}", Fraction(0))
        rhs = -sgn * rdict.get(f"{pref}w{suf}", Fraction(0))
        pts_use = _select_r24_subset(pts_24, pts_24_comp, st_self, n_self, r24_rule, side, suf)
        assert pts_24, "R(4,5,24) point cloud missing"
        assert pts_use, "r24 split row over an empty part of the R(4,5,24) catalog"
        for e, t3, t0 in pts_use:
            assert a * e + b * t3 + cv * t0 <= rhs, f"r45_24 split facet VIOLATED on raw r45_24.g6 at {(e, t3, t0)}"
        return

    # 5. Piecewise AM25 R(4,5) slice rows on 10..23-vertex neighbourhoods / non-neighbourhoods
    if any(k.startswith("pw") for k in keys):
        assert bval == 0, f"pw row with non-zero right-hand side: {rdict}"
        ms = [re.fullmatch(r"pw(e|t3|t0)?([pm])_(\d+)_(e\d+|mid)", k) for k in keys]
        assert all(ms) and len({(m.group(2), m.group(3), m.group(4)) for m in ms}) == 1, f"pw row mixes slices: {sorted(keys)}"
        side_ch, d_val, sl = ms[0].group(2), int(ms[0].group(3)), ms[0].group(4)
        sub_st = (s - 1, t) if side_ch == "p" else (s, t - 1)
        sz = d_val if side_ch == "p" else (n_self - 1 - d_val)
        is_comp = (sub_st == (5, 4))
        assert sub_st in ((4, 5), (5, 4)), f"Unexpected pw sub_st={sub_st}"
        sgn = Fraction(1) if kind == "le" else Fraction(-1)
        a = sgn * rdict.get(f"pwe{side_ch}_{d_val}_{sl}", Fraction(0))
        b = sgn * rdict.get(f"pwt3{side_ch}_{d_val}_{sl}", Fraction(0))
        cv = sgn * rdict.get(f"pwt0{side_ch}_{d_val}_{sl}", Fraction(0))
        rhs = -sgn * rdict.get(f"pw{side_ch}_{d_val}_{sl}", Fraction(0))
        if sl == "mid":
            mlo, mhi = am25_mid_ranges[sz]
            if is_comp:
                c2 = comb(sz, 2)
                a0, b0, c0, rhs0 = -a, cv, b, rhs - a * c2
            else:
                a0, b0, c0, rhs0 = a, b, cv, rhs
            if (b0, c0) == (0, 0):
                assert (a0 == 1 and rhs0 >= mhi) or (a0 == -1 and rhs0 >= -mlo), f"Unverified pw_mid e bound on R(4,5,{sz})"
                return
            assert a0.denominator == 1 and b0.denominator == 1 and c0.denominator == 1 and rhs0.denominator == 1, \
                f"Non-integral pw_mid facet on R(4,5,{sz})"
            fac_int = (int(a0), int(b0), int(c0), int(rhs0))
            if ((4, 5), sz) in verified_hulls and fac_int in verified_hulls[((4, 5), sz)]:
                return
            if ((4, 5), sz, "mid") in verified_hulls and fac_int in verified_hulls[((4, 5), sz, "mid")]:
                return
            if is_elementary_combinatorial_facet((4, 5), sz, fac_int, R_up):
                return
            raise AssertionError(f"Unverified pw_mid facet on R(4,5,{sz}): {fac_int}")
        assert a == 0, "extreme slices have a fixed edge count; no edge variable expected"
        ek = int(sl[1:])
        ek_45 = (comb(sz, 2) - ek) if is_comp else ek
        pts_sl = am25_ext_clouds[(sz, ek_45)]
        assert pts_sl, f"Empty AM25 slice r45{sz}.{ek_45}"
        for _, t3, t0 in pts_sl:
            val = (b * t0 + cv * t3) if is_comp else (b * t3 + cv * t0)
            assert val <= rhs, f"pw_ext facet VIOLATED on AM25 r45{sz}.{ek_45}"
        return

    # 6. Pair-region edge sums S_* against per-class edge bounds (all six families, complete class coverage)
    if any(k.startswith("S_") for k in keys):
        lta.validate_S_row(kind, rdict, bval, tinfo, st_self, n_self, eb_of)
        return

    # 7. Degree-slice rows: bounds / 3D hull facets / Goodman tangents on N(v) or M(v)
    if bval == 0:
        for d_val in ds:
            x_k = f"x_{d_val}"
            fams = ((s - 1, t, d_val, f"ep_{d_val}", f"tp0_{d_val}", f"tp3_{d_val}"),
                    (s, t - 1, n_self - 1 - d_val, f"em_{d_val}", f"tm0_{d_val}", f"tm3_{d_val}"))
            for sub_s, sub_t, sz, e_k, t3_k, t0_k in fams:
                if not (keys <= {x_k, e_k, t3_k, t0_k} and keys != {x_k}):
                    continue
                if kind == "ge" and check_goodman_tangent(rdict, x_k, e_k, t3_k, t0_k, sz):
                    return
                if keys <= {e_k, x_k}:
                    coef_e = rdict[e_k]
                    bnd_v = -rdict.get(x_k, Fraction(0)) / coef_e
                    is_lo = (kind == "ge" and coef_e > 0) or (kind == "le" and coef_e < 0)
                    lo_ok, hi_ok = eb_of(sub_s, sub_t, sz)
                    assert (bnd_v <= lo_ok) if is_lo else (bnd_v >= hi_ok), (
                        f"Unverified deg-slice e bound R({sub_s},{sub_t},{sz}): {bnd_v} vs [{lo_ok},{hi_ok}]"
                    )
                    return
                sgn = Fraction(1) if kind == "le" else Fraction(-1)
                a = sgn * rdict.get(e_k, Fraction(0))
                b = sgn * rdict.get(t3_k, Fraction(0))
                cv = sgn * rdict.get(t0_k, Fraction(0))
                rhs = -sgn * rdict.get(x_k, Fraction(0))
                assert a.denominator == 1 and b.denominator == 1 and cv.denominator == 1 and rhs.denominator == 1
                assert verify_facet_sound((sub_s, sub_t), sz, (int(a), int(b), int(cv), int(rhs))), (
                    f"Unverified 3D hull facet R({sub_s},{sub_t},{sz}): {(int(a), int(b), int(cv), int(rhs))}"
                )
                return

    # 8. 4-vertex count against triple count (extension-counting inequalities)
    if all(k in lta.N_TYPES or k in ("T0", "T1", "T2", "T3") for k in keys):
        lta.validate_NT_row(kind, rdict, bval, st_self, R_up)
        return

    raise AssertionError(f"Unclassified active LP row ({kind}) on R{st_self} n={n_self}: {sorted(rdict.items())[:8]} vs {bval}")


def verify_lp_template_group(
    group: dict,
    R_up: dict,
    verified_eb: dict,
    verified_hulls: dict,
    raw_clouds: dict,
    am25_ext_clouds: dict,
    am25_mid_ranges: dict,
    verified_gluing: Set[str],
    allow_mid_range_self: bool = False,
) -> list:
    """
    Lossless exact-rational primal + dual verification of a grouped LP template bundle.
    Audits the shared template structurally from first principles (regenerating every A_eq row),
    then verifies every facet's exact rational dual and every active inequality row.
    """
    tmpl = group["template"]
    vn = tmpl["var_names"]
    assert ev._is_index(tmpl["n_vars"], 10**9), f"Malformed n_vars: {tmpl.get('n_vars')!r}"
    n_vars = tmpl["n_vars"]
    assert len(vn) == n_vars
    lb = [ev.parse_exact(v) for v in tmpl["lb"]]
    ub = [ev.parse_exact(v) for v in tmpl["ub"]]
    assert len(lb) == n_vars and len(ub) == n_vars
    for j in range(n_vars):
        assert lb[j] <= ub[j], f"lb[{j}] > ub[{j}]"

    def parse_mat_rows(mat):
        if not mat:
            return []
        nr = int(mat["shape"][0])
        rows = [[] for _ in range(nr)]
        for r, col, v in mat.get("triplets", []):
            fv = ev.parse_exact(v)
            if fv != 0:
                rows[int(r)].append((int(col), fv))
        return rows

    # Structural template audit FIRST (checks shapes, unique triplets, canonical ASCII names,
    # bounds, degree range, complete pair classes, slice partitions, and EVERY A_eq identity).
    for fc in group["facets"]:
        assert (isinstance(fc["st"], list) and len(fc["st"]) == 2
                and all(isinstance(x, int) and not isinstance(x, bool) for x in list(fc["st"]) + [fc["n"]])), \
            f"Facet with malformed (s,t,n): {fc.get('st')!r}, {fc.get('n')!r}"
    sts = {(tuple(fc["st"]), fc["n"]) for fc in group["facets"]}
    assert len(sts) == 1, f"A template group must serve a single (s,t,n); got {sorted(sts)}"
    (st_tmpl, n_tmpl), = sts
    tinfo = lta.audit_template(tmpl, st_tmpl, n_tmpl, R_up, list(am25_ext_clouds.keys()), am25_mid_ranges)

    eq_rows = parse_mat_rows(tmpl.get("A_eq"))
    b_eq = [ev.parse_exact(v) for v in tmpl.get("b_eq", [])]
    assert len(eq_rows) == len(b_eq)
    le_rows = parse_mat_rows(tmpl.get("A_le"))
    b_le = [ev.parse_exact(v) for v in tmpl.get("b_le", [])]
    assert len(le_rows) == len(b_le)
    ge_rows = parse_mat_rows(tmpl.get("A_ge"))
    b_ge = [ev.parse_exact(v) for v in tmpl.get("b_ge", [])]
    assert len(ge_rows) == len(b_ge)

    ds = tinfo["ds"]
    pts_24 = raw_clouds.get(((4, 5), 24), [])
    pts_24_comp = [(276 - e, t0, t3) for (e, t3, t0) in pts_24]

    def eb_of(ss, tt, sz):
        if sz <= 1:
            return (0, 0)
        if (ss, tt) in verified_eb and sz in verified_eb[(ss, tt)]:
            return verified_eb[(ss, tt)][sz]
        if (tt, ss) in verified_eb and sz in verified_eb[(tt, ss)]:
            lo, hi = verified_eb[(tt, ss)][sz]
            c2 = comb(sz, 2)
            return (c2 - hi, c2 - lo)
        return turan_edge_bounds(ss, tt, sz)

    def verify_facet_sound(sub_st, sz, fac):
        cst, cn, cfac = canon_facet_st(sub_st, sz, fac)
        if is_elementary_combinatorial_facet(cst, cn, cfac, R_up):
            return True
        if (cst, cn) in raw_clouds:
            a, b, cv, rhs = cfac
            mx = max(a * e + b * t3 + cv * t0 for e, t3, t0 in raw_clouds[(cst, cn)])
            if mx <= rhs:
                return True
        if (cst, cn) in verified_hulls and cfac in verified_hulls[(cst, cn)]:
            return True
        a, b, cv, rhs = cfac
        if b == 0 and cv == 0:
            lo, hi = eb_of(cst[0], cst[1], cn)
            if (a > 0 and rhs >= a * hi) or (a < 0 and rhs >= a * lo):
                return True
        return False

    checked_rows = set()
    out = []

    for fc in group["facets"]:
        st_self = tuple(fc["st"])
        n_self = fc["n"]
        s, t = st_self
        mode = fc["mode"]
        assert mode == "lp_bound", f"Unexpected grouped LP mode {mode}"
        sense = fc["sense"]
        assert sense in ("min", "max")
        int_obj = bool(fc.get("integer_objective", False))
        claimed = ev.parse_exact(fc["claimed_bound"])
        r24_rule = fc.get("r24_split_rule", "e_ge_130")
        assert r24_rule in _VALID_R24_RULES, f"Unknown r24_split_rule {r24_rule!r}"

        for key_nz, n_rows in (("c_nz", n_vars), ("y_eq_nz", len(b_eq)), ("y_le_nz", len(b_le)), ("y_ge_nz", len(b_ge))):
            idxs = [ent[0] for ent in fc[key_nz]]
            assert all(ev._is_index(i, n_rows) for i in idxs), f"Bad index in {key_nz}"
            assert len(set(idxs)) == len(idxs), f"Duplicate index in {key_nz}"

        c_map = {}
        c_name_map = {}
        for j, vs in fc["c_nz"]:
            fv = ev.parse_exact(vs)
            if fv != 0:
                c_map[j] = fv
                c_name_map[vn[j]] = fv
        assert set(c_name_map.keys()) <= {"e", "T3", "T0"}, f"Unexpected LP objective vars: {c_name_map}"
        oa = c_name_map.get("e", Fraction(0))
        ob = c_name_map.get("T3", Fraction(0))
        oc = c_name_map.get("T0", Fraction(0))
        bnd_f = claimed
        if sense == "min":
            oa, ob, oc, bnd_f = -oa, -ob, -oc, -bnd_f
        assert oa.denominator == 1 and ob.denominator == 1 and oc.denominator == 1 and bnd_f.denominator == 1
        proved_facet = (int(oa), int(ob), int(oc), int(bnd_f))

        a_map = {}
        rhs = Fraction(0)
        for i, vs in fc["y_eq_nz"]:
            y = ev.parse_exact(vs)
            if y != 0:
                rhs += y * b_eq[i]
                for col, val in eq_rows[i]:
                    a_map[col] = a_map.get(col, Fraction(0)) + y * val

        act_le_idxs = []
        for i, vs in fc["y_le_nz"]:
            y = ev.parse_exact(vs)
            assert y >= 0, f"Negative y_le[{i}]={y}"
            if y > 0:
                act_le_idxs.append(i)
                rhs -= y * b_le[i]
                for col, val in le_rows[i]:
                    a_map[col] = a_map.get(col, Fraction(0)) - y * val

        act_ge_idxs = []
        for i, vs in fc["y_ge_nz"]:
            y = ev.parse_exact(vs)
            assert y >= 0, f"Negative y_ge[{i}]={y}"
            if y > 0:
                act_ge_idxs.append(i)
                rhs += y * b_ge[i]
                for col, val in ge_rows[i]:
                    a_map[col] = a_map.get(col, Fraction(0)) + y * val

        cols_touched = set(c_map.keys()) | set(a_map.keys())
        if sense == "min":
            bound = rhs
            for j in cols_touched:
                rj = c_map.get(j, Fraction(0)) - a_map.get(j, Fraction(0))
                if rj > 0:
                    bound += rj * lb[j]
                    if vn[j] == "e" and lb[j] > 0:
                        if allow_mid_range_self and st_self == (4, 5) and n_self in am25_mid_ranges:
                            assert lb[j] == am25_mid_ranges[n_self][0]
                        else:
                            lo_ok, _ = eb_of(s, t, n_self)
                            assert lb[j] <= lo_ok, f"UNVERIFIED self lb[e]={lb[j]} > {lo_ok}"
                elif rj < 0:
                    bound += rj * ub[j]
                    if vn[j] == "e" and ub[j] < comb(n_self, 2):
                        if allow_mid_range_self and st_self == (4, 5) and n_self in am25_mid_ranges:
                            assert ub[j] == am25_mid_ranges[n_self][1]
                        else:
                            _, hi_ok = eb_of(s, t, n_self)
                            assert ub[j] >= hi_ok, f"UNVERIFIED self ub[e]={ub[j]} < {hi_ok}"
            eff_bound = Fraction(math.ceil(bound)) if int_obj else bound
            assert eff_bound >= claimed, f"Min LP dual FAIL on {fc.get('id')}: {eff_bound} < {claimed}"
        else:
            bound = -rhs
            for j in cols_touched:
                rj = c_map.get(j, Fraction(0)) + a_map.get(j, Fraction(0))
                if rj > 0:
                    bound += rj * ub[j]
                    if vn[j] == "e" and ub[j] < comb(n_self, 2):
                        if allow_mid_range_self and st_self == (4, 5) and n_self in am25_mid_ranges:
                            assert ub[j] == am25_mid_ranges[n_self][1]
                        else:
                            _, hi_ok = eb_of(s, t, n_self)
                            assert ub[j] >= hi_ok, f"UNVERIFIED self ub[e]={ub[j]} < {hi_ok}"
                elif rj < 0:
                    bound += rj * lb[j]
                    if vn[j] == "e" and lb[j] > 0:
                        if allow_mid_range_self and st_self == (4, 5) and n_self in am25_mid_ranges:
                            assert lb[j] == am25_mid_ranges[n_self][0]
                        else:
                            lo_ok, _ = eb_of(s, t, n_self)
                            assert lb[j] <= lo_ok, f"UNVERIFIED self lb[e]={lb[j]} > {lo_ok}"
            eff_bound = Fraction(math.floor(bound)) if int_obj else bound
            assert eff_bound <= claimed, f"Max LP dual FAIL on {fc.get('id')}: {eff_bound} > {claimed}"

        for kind, idxs, mat_rows, b_vec in (("le", act_le_idxs, le_rows, b_le), ("ge", act_ge_idxs, ge_rows, b_ge)):
            for i in idxs:
                ck = (st_self, n_self, r24_rule, kind, i)
                if ck in checked_rows:
                    continue
                rdict = {vn[col]: val for col, val in mat_rows[i]}
                bval = b_vec[i]
                _verify_single_active_row(
                    kind, rdict, bval, st_self, n_self, r24_rule,
                    ds, pts_24, pts_24_comp,
                    R_up, verified_hulls, am25_ext_clouds, am25_mid_ranges,
                    verified_gluing, allow_mid_range_self, eb_of, verify_facet_sound, tinfo,
                )
                checked_rows.add(ck)

        out.append((st_self, n_self, proved_facet, fc.get("id", "")))
    return out
