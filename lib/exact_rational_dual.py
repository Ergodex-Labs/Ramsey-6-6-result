#!/usr/bin/env python3
"""
Exact-Rational Linear & Semidefinite Programming Dual Checker (Zero Floating-Point Trust).

Standard-library Python only (fractions, gzip, itertools, json, math, operator, re, concurrent.futures).
Rejects ALL floating-point tokens and non-canonical rational encodings; every algebraic equality,
dual feasibility inequality, objective/Farkas gap, and positive-semidefiniteness (PSD) proof is
checked strictly in exact arbitrary-precision Python `fractions.Fraction` / `int` arithmetic.

Exact PSD certification (zero tolerance shift, mu == 0 strictly enforced):
  1. For dimension d <= 25 (or as automatic fallback for boundary/rank-deficient blocks):
     Complete symmetric-pivoted LDL^T factorization in exact `fractions.Fraction`.
     By Sylvester's Law of Inertia, Z >= 0 iff every pivot d_k >= 0 and whenever the largest
     remaining diagonal is 0, the entire remaining Schur complement is identically 0.
  2. For strictly positive-definite blocks with dimension d > 25:
     An untrusted float64 Cholesky factor of (Z - alpha*I) is rounded to an exact dyadic
     lower-triangular matrix L_exact = L_int / 2^bits. Then EXACT arbitrary-precision
     integer arithmetic computes the residual
         R_int = (2^(2*bits)) * Z_int - D * (L_int @ L_int^T)
     (where Z = Z_int / D) and checks strict diagonal dominance R_int[i][i] > sum_{j!=i} |R_int[i][j]|
     for every row i. Because L_exact @ L_exact^T >= 0 identically and R_int / (D * 2^(2*bits)) > 0
     by Gershgorin's Circle Theorem, Z > 0 holds unconditionally with ZERO trust in float64.
"""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import gzip
from itertools import islice
import json
import math
from operator import mul
import re
from typing import Any, Dict, List, Optional, Tuple

if not __debug__:  # pragma: no cover
    raise RuntimeError("This verifier relies on assert statements; do not run Python with -O / PYTHONOPTIMIZE.")


def _is_index(i: Any, bound: int) -> bool:
    """True iff i is a genuine non-negative int below `bound` (no bools, no negative wrap-around indices)."""
    return isinstance(i, int) and not isinstance(i, bool) and 0 <= i < bound


def load_json_any(path: str) -> Any:
    if str(path).endswith(".gz"):
        with gzip.open(path, "rt", encoding="utf-8") as f:
            return json.load(f)
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)


_RE_EXACT = re.compile(r"-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?")
_RE_INDEX_KEY = re.compile(r"0|[1-9][0-9]*")


def parse_exact(v: Any) -> Fraction:
    """Strictly parse a JSON int or a canonical ASCII rational string 'p' or 'p/q'.

    Rejects floats/decimals, '+', spaces, underscores, leading zeros, non-ASCII digits,
    zero denominators, and booleans, guaranteeing identical parsing on every Python version."""
    if isinstance(v, bool):
        raise ValueError(f"Boolean not allowed as rational: {v!r}")
    if isinstance(v, int):
        return Fraction(v, 1)
    if isinstance(v, Fraction):
        return v
    if isinstance(v, str):
        if "." in v or "e" in v or "E" in v:
            raise ValueError(f"Decimal/scientific float string rejected: {v!r}")
        if _RE_EXACT.fullmatch(v) is None:
            raise ValueError(f"Not a canonical exact rational token: {v!r}")
        num, _, den = v.partition("/")
        return Fraction(int(num), int(den) if den else 1)
    raise ValueError(f"Non-exact rational token rejected ({type(v).__name__}): {v!r}")


def is_index_key(key: Any, bound: int) -> bool:
    """True iff `key` is the canonical decimal string of an integer in [0, bound)."""
    return isinstance(key, str) and _RE_INDEX_KEY.fullmatch(key) is not None and int(key) < bound


# ---------------------------------------------------------------------------
# Exact Zero-Float-Trust PSD Certification (mu == 0 strictly required)
# ---------------------------------------------------------------------------
def exact_ldlt_psd(Z: List[List[Fraction]]) -> Tuple[bool, str]:
    """Exact symmetric-pivoted LDL^T over Q (arbitrary-precision Fraction)."""
    d = len(Z)
    if d == 0:
        return True, "empty"
    M = [row[:] for row in Z]
    for i in range(d):
        for j in range(i + 1, d):
            if M[i][j] != M[j][i]:
                return False, f"Asymmetric Z[{i}][{j}] != Z[{j}][{i}]"

    for k in range(d):
        best_p = -1
        best_val = Fraction(0)
        for i in range(k, d):
            v = M[i][i]
            if v < 0:
                return False, f"Negative Schur diagonal at step {k}: {v}"
            if v > best_val:
                best_val = v
                best_p = i
        if best_p == -1:
            for i in range(k, d):
                for j in range(i + 1, d):
                    if M[i][j] != 0:
                        return False, f"Nonzero off-diagonal {M[i][j]} with zero diagonal at step {k}"
            return True, "exact_ldlt_semidef"

        if best_p != k:
            M[k], M[best_p] = M[best_p], M[k]
            for r in range(d):
                M[r][k], M[r][best_p] = M[r][best_p], M[r][k]

        piv = M[k][k]
        inv_piv = Fraction(1, 1) / piv
        row_k = M[k]
        for i in range(k + 1, d):
            mik = M[i][k]
            if mik == 0:
                continue
            fac = mik * inv_piv
            Mi = M[i]
            for j in range(i, d):
                mkj = row_k[j]
                if mkj != 0:
                    nv = Mi[j] - fac * mkj
                    Mi[j] = nv
                    M[j][i] = nv
    return True, "exact_ldlt"


def _float64_cholesky(A: List[List[float]]) -> Optional[List[List[float]]]:
    """Pure-Python untrusted float64 lower-triangular Cholesky hint."""
    n = len(A)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        Li = L[i]
        Ai = A[i]
        for j in range(i):
            Lj = L[j]
            s = sum(map(mul, Li[:j], Lj[:j])) if j else 0.0
            Li[j] = (Ai[j] - s) / Lj[j]
        s = sum(map(mul, Li[:i], Li[:i])) if i else 0.0
        diag = Ai[i] - s
        if not (diag > 0.0) or math.isnan(diag):
            return None
        Li[i] = math.sqrt(diag)
    return L


def exact_rump_gershgorin_psd(Z: List[List[Fraction]]) -> Tuple[bool, str]:
    """Zero-float-trust exact integer Rump-Cholesky + exact Gershgorin PD proof."""
    d = len(Z)
    if d == 0:
        return True, "empty"
    for i in range(d):
        if Z[i][i] < 0:
            return False, f"Negative diagonal Z[{i}][{i}]={Z[i][i]}"
        for j in range(i + 1, d):
            if Z[i][j] != Z[j][i]:
                return False, f"Asymmetric Z[{i}][{j}] != Z[{j}][{i}]"

    D = 1
    for i in range(d):
        Zi = Z[i]
        for j in range(i, d):
            den = Zi[j].denominator
            if den != 1:
                D = math.lcm(D, den)

    Z_int = [[0] * d for _ in range(d)]
    for i in range(d):
        Zi = Z[i]
        for j in range(i, d):
            f = Zi[j]
            val = f.numerator * (D // f.denominator)
            Z_int[i][j] = val
            Z_int[j][i] = val

    Af = [[float(Z[i][j]) for j in range(d)] for i in range(d)]
    if _float64_cholesky(Af) is None:
        return False, "not_pd_float_hint"

    min_diag = min(Af[i][i] for i in range(d))
    if min_diag <= 0.0:
        return False, "nonpos_diag"

    alpha_hi = min_diag
    alpha = min_diag * 0.5
    Lf_ok = None
    while alpha > 1e-15 * max(1.0, min_diag):
        Am = [row[:] for row in Af]
        for i in range(d):
            Am[i][i] -= alpha
        Lf = _float64_cholesky(Am)
        if Lf is not None:
            Lf_ok = Lf
            break
        alpha_hi = alpha
        alpha *= 0.25

    if Lf_ok is None:
        return False, "lambda_min_too_small_for_float64"

    lo_a, hi_a = alpha, alpha_hi
    for _ in range(4):
        mid = 0.5 * (lo_a + hi_a)
        Am = [row[:] for row in Af]
        for i in range(d):
            Am[i][i] -= mid
        if _float64_cholesky(Am) is not None:
            lo_a = mid
        else:
            hi_a = mid

    max_L = max(1.0, max(abs(Lf_ok[i][j]) for i in range(d) for j in range(i + 1)))
    target_eps = max(1e-17, (0.5 * lo_a) / (40.0 * d * max_L))
    base_bits = max(30, min(58, int(math.ceil(-math.log2(target_eps)))))

    for alpha_frac, bits in [(0.5, base_bits), (0.5, min(60, base_bits + 8)), (0.25, 58)]:
        alpha_use = alpha_frac * lo_a
        Am = [row[:] for row in Af]
        for i in range(d):
            Am[i][i] -= alpha_use
        Lf = _float64_cholesky(Am)
        if Lf is None:
            continue

        scale_f = float(1 << bits)
        L_int = [[int(round(Lf[i][j] * scale_f)) for j in range(i + 1)] for i in range(d)]
        shift2 = 2 * bits

        off_sums = [0] * d
        r_diags = [0] * d
        ok_dd = True
        for i in range(d):
            Li = L_int[i]
            r_ii = (Z_int[i][i] << shift2) - D * sum(map(mul, Li, Li))
            if r_ii <= 0:
                ok_dd = False
                break
            r_diags[i] = r_ii
        if not ok_dd:
            continue

        for i in range(d):
            Li = L_int[i]
            Zi_int = Z_int[i]
            oi = off_sums[i]
            r_ii = r_diags[i]
            for j in range(i + 1, d):
                dot_ij = sum(map(mul, Li, islice(L_int[j], i + 1)))
                r_ij = (Zi_int[j] << shift2) - D * dot_ij
                ar = -r_ij if r_ij < 0 else r_ij
                oi += ar
                off_sums[j] += ar
                if oi >= r_ii or off_sums[j] >= r_diags[j]:
                    ok_dd = False
                    break
            off_sums[i] = oi
            if not ok_dd:
                break
        if ok_dd:
            return True, f"exact_rump_gershgorin_2^{bits}"

    return False, "rump_gershgorin_failed"


def parse_Z_matrix_exact(Z_raw: List[List[Any]]) -> List[List[Fraction]]:
    """Parse full d x d or compact upper-triangular Z_raw into an exact symmetric Fraction matrix."""
    if not isinstance(Z_raw, list):
        raise ValueError("Z must be a list of rows")
    d = len(Z_raw)
    if d == 0:
        return []
    if not all(isinstance(row, list) for row in Z_raw):
        raise ValueError("Each row of Z must be a list")
    if len(Z_raw[0]) == d and (d == 1 or len(Z_raw[-1]) == d):
        Z = [[parse_exact(x) for x in row] for row in Z_raw]
        for row in Z:
            if len(row) != d:
                raise ValueError(f"Non-square full Z matrix: row len {len(row)} != {d}")
        return Z
    Z = [[Fraction(0)] * d for _ in range(d)]
    for i, row in enumerate(Z_raw):
        if len(row) != d - i:
            raise ValueError(f"Malformed upper-triangular Z row {i}: len {len(row)} != {d - i}")
        for off, x in enumerate(row):
            val = parse_exact(x)
            j = i + off
            Z[i][j] = val
            Z[j][i] = val
    return Z


def verify_psd_block_exact(Z_raw: List[List[Any]], name: str = "") -> Tuple[bool, str]:
    """Certify Z >= 0 strictly (mu == 0, ZERO float trust)."""
    try:
        Z = parse_Z_matrix_exact(Z_raw)
    except ValueError as exc:
        return False, f"Block {name}: {exc}"
    d = len(Z)
    if d == 0:
        return True, "empty"
    if d <= 25:
        return exact_ldlt_psd(Z)
    ok, method = exact_rump_gershgorin_psd(Z)
    if ok:
        return True, method
    return exact_ldlt_psd(Z)


def _psd_worker(args):
    idx, name, Z_raw = args
    ok, method = verify_psd_block_exact(Z_raw, name)
    return idx, name, ok, method


# ---------------------------------------------------------------------------
# Sparse Matrix Accumulation & Bounded-Variable Farkas Certificate Checks
# ---------------------------------------------------------------------------
def _accum_mat_T_y(mat: Optional[dict], y: List[Fraction], n_vars: int, out: List[Fraction], sign: int):
    if not mat or not y:
        return
    for r, col, val in mat.get("triplets", []):
        if not (_is_index(r, len(y)) and _is_index(col, n_vars)):
            raise AssertionError(f"Matrix triplet index out of range: ({r}, {col})")
        yv = y[r]
        if yv != 0:
            out[col] += sign * yv * parse_exact(val)


def _dot_exact(a: List[Fraction], b: List[Fraction]) -> Fraction:
    s = Fraction(0)
    for x, y in zip(a, b):
        if x != 0 and y != 0:
            s += x * y
    return s


def _build_a_rhs_linear(cert: dict, n_vars: int):
    b_eq = [parse_exact(v) for v in cert.get("b_eq", [])]
    y_eq = [parse_exact(v) for v in cert.get("y_eq", [])]
    assert len(b_eq) == len(y_eq)

    b_le = [parse_exact(v) for v in cert.get("b_le", [])]
    y_le = [parse_exact(v) for v in cert.get("y_le", [])]
    assert len(b_le) == len(y_le)
    for i, y in enumerate(y_le):
        if y < 0:
            raise AssertionError(f"Negative y_le[{i}] = {y}")

    b_ge = [parse_exact(v) for v in cert.get("b_ge", [])]
    y_ge = [parse_exact(v) for v in cert.get("y_ge", [])]
    assert len(b_ge) == len(y_ge)
    for i, y in enumerate(y_ge):
        if y < 0:
            raise AssertionError(f"Negative y_ge[{i}] = {y}")

    a = [Fraction(0)] * n_vars
    _accum_mat_T_y(cert.get("A_eq"), y_eq, n_vars, a, 1)
    _accum_mat_T_y(cert.get("A_ge"), y_ge, n_vars, a, 1)
    _accum_mat_T_y(cert.get("A_le"), y_le, n_vars, a, -1)
    rhs = _dot_exact(b_eq, y_eq) + _dot_exact(b_ge, y_ge) - _dot_exact(b_le, y_le)
    return a, rhs


def _check_certificate_inequality(
    mode: str,
    n_vars: int,
    lb: List[Fraction],
    ub: List[Fraction],
    a: List[Fraction],
    rhs: Fraction,
    sense: Optional[str] = None,
    c: Optional[List[Fraction]] = None,
    claimed: Optional[Fraction] = None,
    int_obj: bool = False,
) -> dict:
    """Given certified inequality a^T x >= rhs for all feasible x in [lb, ub], verify claim."""
    if mode in ("lp_infeasible", "sdp_infeasible"):
        max_ax = Fraction(0)
        for j in range(n_vars):
            aj = a[j]
            if aj > 0:
                max_ax += aj * ub[j]
            elif aj < 0:
                max_ax += aj * lb[j]
        gap = rhs - max_ax
        if gap <= 0:
            raise AssertionError(f"Farkas contradiction FAIL ({mode}): rhs - max_box(a^T x) = {gap} <= 0")
        return {"pass": True, "mode": mode, "gap": gap}

    assert c is not None and claimed is not None and sense in ("min", "max")
    if sense == "min":
        bound = rhs
        for j in range(n_vars):
            rj = c[j] - a[j]
            if rj > 0:
                bound += rj * lb[j]
            elif rj < 0:
                bound += rj * ub[j]
        eff_bound = Fraction(math.ceil(bound)) if int_obj else bound
        if eff_bound < claimed:
            raise AssertionError(f"Min bound FAIL: exact={bound} (eff={eff_bound}) < claimed={claimed}")
        return {"pass": True, "mode": mode, "sense": sense, "exact_bound": bound, "eff_bound": eff_bound, "claimed": claimed}
    else:
        bound = -rhs
        for j in range(n_vars):
            rj = c[j] + a[j]
            if rj > 0:
                bound += rj * ub[j]
            elif rj < 0:
                bound += rj * lb[j]
        eff_bound = Fraction(math.floor(bound)) if int_obj else bound
        if eff_bound > claimed:
            raise AssertionError(f"Max bound FAIL: exact={bound} (eff={eff_bound}) > claimed={claimed}")
        return {"pass": True, "mode": mode, "sense": sense, "exact_bound": bound, "eff_bound": eff_bound, "claimed": claimed}


def verify_lp_cert(cert: dict) -> dict:
    """Verify an exact-rational LP bound or infeasibility certificate (ZERO float trust)."""
    mode = cert["mode"]
    assert mode in ("lp_bound", "lp_infeasible"), f"Unexpected LP mode {mode}"
    assert _is_index(cert["n_vars"], 10**9), f"n_vars must be a non-negative integer, got {cert['n_vars']!r}"
    n_vars = cert["n_vars"]
    lb = [parse_exact(v) for v in cert["lb"]]
    ub = [parse_exact(v) for v in cert["ub"]]
    assert len(lb) == n_vars and len(ub) == n_vars
    for j in range(n_vars):
        assert lb[j] <= ub[j], f"lb[{j}] > ub[{j}]"
    a, rhs = _build_a_rhs_linear(cert, n_vars)
    if mode == "lp_infeasible":
        return _check_certificate_inequality(mode, n_vars, lb, ub, a, rhs)
    c = [parse_exact(v) for v in cert["c"]]
    assert len(c) == n_vars
    return _check_certificate_inequality(
        mode, n_vars, lb, ub, a, rhs,
        sense=cert["sense"], c=c,
        claimed=parse_exact(cert["claimed_bound"]),
        int_obj=bool(cert.get("integer_objective", False)),
    )


def _sdp_block_worker(args):
    idx, blk, n_vars = args
    name = blk["name"]
    Z_raw = blk["Z"]
    dim = len(Z_raw)
    if "dim" in blk and blk["dim"] != dim:
        return idx, name, False, f"Z is {dim}x{dim} but block declares dim={blk['dim']}", Fraction(0), {}
    ok, meth = verify_psd_block_exact(Z_raw, name)
    if not ok:
        return idx, name, False, meth, Fraction(0), {}
    Z = parse_Z_matrix_exact(Z_raw)
    f0_ip = Fraction(0)
    f0_obj = blk.get("F0")
    if f0_obj:
        f0_up = bool(f0_obj.get("upper_only", False)) if isinstance(f0_obj, dict) else False
        f0_trips = f0_obj.get("triplets", []) if isinstance(f0_obj, dict) else f0_obj
        for r, col, val in f0_trips:
            if not (_is_index(r, dim) and _is_index(col, dim)) or (f0_up and r > col):
                return idx, name, False, f"F0 index out of range ({r},{col})", Fraction(0), {}
            zv = Z[r][col]
            if zv != 0:
                f0_ip += (2 if (f0_up and r != col) else 1) * zv * parse_exact(val)
    ips = {}
    for vj_str, fobj in blk.get("F_vars", {}).items():
        if not is_index_key(vj_str, n_vars):
            return idx, name, False, f"F_vars key {vj_str!r} is not a canonical variable index below {n_vars}", Fraction(0), {}
        if isinstance(fobj, dict):
            up_only = bool(fobj.get("upper_only", False))
            entries = fobj.get("triplets", [])
        else:
            up_only = False
            entries = fobj
        acc = Fraction(0)
        for r, col, val in entries:
            if not (_is_index(r, dim) and _is_index(col, dim)) or (up_only and r > col):
                return idx, name, False, f"F_vars[{vj_str}] index out of range ({r},{col})", Fraction(0), {}
            zv = Z[r][col]
            if zv != 0:
                acc += (2 if (up_only and r != col) else 1) * zv * parse_exact(val)
        if acc != 0:
            ips[int(vj_str)] = acc
    return idx, name, True, meth, f0_ip, ips


def verify_sdp_cert_full(cert: dict, workers: int = 8) -> dict:
    """Verify a FULL exact-rational SDP certificate (with embedded A_eq, A_le, F_vars, Z), mu == 0."""
    mode = cert["mode"]
    assert mode in ("sdp_bound", "sdp_infeasible"), f"Unexpected SDP mode {mode}"
    assert _is_index(cert["n_vars"], 10**9), f"n_vars must be a non-negative integer, got {cert['n_vars']!r}"
    n_vars = cert["n_vars"]
    lb = [parse_exact(v) for v in cert["lb"]]
    ub = [parse_exact(v) for v in cert["ub"]]
    assert len(lb) == n_vars and len(ub) == n_vars
    for j in range(n_vars):
        assert lb[j] <= ub[j], f"lb[{j}] > ub[{j}]"

    # Reject unsupported '>=' sections that no primal reconstruction checks.
    for key in ("A_ge", "b_ge", "y_ge"):
        if cert.get(key):
            raise AssertionError(f"SDP certificate carries an unsupported, unverified '{key}' section")

    a, rhs = _build_a_rhs_linear(cert, n_vars)
    blocks = cert.get("sdp_blocks", [])

    tasks = [(idx, blk, n_vars) for idx, blk in enumerate(blocks)]
    methods = {}
    if workers > 1 and len(tasks) > 1:
        with ProcessPoolExecutor(max_workers=min(workers, len(tasks))) as ex:
            results = list(ex.map(_sdp_block_worker, tasks))
    else:
        results = [_sdp_block_worker(t) for t in tasks]

    for idx, name, ok, meth, f0_ip, ips in results:
        if not ok:
            raise AssertionError(f"PSD FAIL on block {name}: {meth}")
        methods[name] = meth
        rhs -= f0_ip
        for vj, acc in ips.items():
            a[vj] += acc

    if mode == "sdp_infeasible":
        res = _check_certificate_inequality(mode, n_vars, lb, ub, a, rhs)
    else:
        c = [parse_exact(v) for v in cert["c"]]
        assert len(c) == n_vars
        res = _check_certificate_inequality(
            mode, n_vars, lb, ub, a, rhs,
            sense=cert["sense"], c=c,
            claimed=parse_exact(cert["claimed_bound"]),
            int_obj=bool(cert.get("integer_objective", False)),
        )
    res["n_blocks"] = len(blocks)
    res["max_mu"] = Fraction(0)
    res["methods"] = methods
    return res


# ---------------------------------------------------------------------------
# RAMSEY_DUAL_V1 Plain-Text Certificate Exporter (for check_dual.py)
# ---------------------------------------------------------------------------
def build_exact_psd_witness(Z_raw: List[List[Any]], name: str = "") -> dict:
    """
    Construct an explicit zero-float-trust PSD witness for Z = Z_int / D_b >= 0:
      - Preferred: integer Cholesky + diagonal dominance witness (bits >= 0, l_lower),
        where R = (2^(2*bits)) * Z_int - D_b * (L_int @ L_int^T) satisfies R_ii >= sum_{j!=i} |R_ij|.
      - Fallback (bits == -1): exact rational unpivoted LDL^T (D_vec >= 0, strict lower L).
    """
    Z = parse_Z_matrix_exact(Z_raw)
    d = len(Z)
    D = 1
    for i in range(d):
        for j in range(i, d):
            D = math.lcm(D, Z[i][j].denominator)
    Z_int = [[int(Z[i][j] * D) for j in range(d)] for i in range(d)]
    z_upper = [Z_int[i][j] for i in range(d) for j in range(i, d)]

    Af = [[float(Z[i][j]) for j in range(d)] for i in range(d)]
    min_diag = min(Af[i][i] for i in range(d))
    if min_diag > 0.0 and _float64_cholesky(Af) is not None:
        lo_a, hi_a = 0.0, min_diag
        for _ in range(28):
            mid = 0.5 * (lo_a + hi_a)
            Am = [row[:] for row in Af]
            for i in range(d):
                Am[i][i] -= mid
            if _float64_cholesky(Am) is not None:
                lo_a = mid
            else:
                hi_a = mid
        if lo_a > 0.0:
            max_L = max(math.sqrt(max(Af[i][i], 1e-30)) for i in range(d))
            target_eps = max(1e-17, (0.5 * lo_a) / (40.0 * d * max_L))
            base_bits = max(24, min(58, int(math.ceil(-math.log2(target_eps)))))
            for alpha_frac, bits in [(0.5, base_bits), (0.5, min(60, base_bits + 8)), (0.25, 58)]:
                alpha_use = alpha_frac * lo_a
                Am = [row[:] for row in Af]
                for i in range(d):
                    Am[i][i] -= alpha_use
                Lf = _float64_cholesky(Am)
                if Lf is None:
                    continue
                scale_f = float(1 << bits)
                L_int = [[int(round(Lf[i][j] * scale_f)) for j in range(i + 1)] for i in range(d)]
                shift2 = 2 * bits
                off_sums = [0] * d
                r_diags = [0] * d
                ok_dd = True
                for i in range(d):
                    Li = L_int[i]
                    r_ii = (Z_int[i][i] << shift2) - D * sum(map(mul, Li, Li))
                    if r_ii < 0:
                        ok_dd = False
                        break
                    r_diags[i] = r_ii
                if not ok_dd:
                    continue
                for i in range(d):
                    Li = L_int[i]
                    Zi_int = Z_int[i]
                    oi = off_sums[i]
                    r_ii = r_diags[i]
                    for j in range(i + 1, d):
                        r_ij = (Zi_int[j] << shift2) - D * sum(map(mul, Li, islice(L_int[j], i + 1)))
                        ar = -r_ij if r_ij < 0 else r_ij
                        oi += ar
                        off_sums[j] += ar
                        if oi > r_ii or off_sums[j] > r_diags[j]:
                            ok_dd = False
                            break
                    off_sums[i] = oi
                    if not ok_dd:
                        break
                if ok_dd:
                    l_lower = [L_int[i][j] for i in range(d) for j in range(i + 1)]
                    return {"name": name, "dim": d, "D": D, "bits": bits, "z_upper": z_upper, "l_lower": l_lower}

    L = [[Fraction(1) if i == j else Fraction(0) for j in range(d)] for i in range(d)]
    Dv = [Fraction(0)] * d
    for j in range(d):
        dj = Z[j][j] - sum(L[j][k] * L[j][k] * Dv[k] for k in range(j))
        assert dj >= 0, f"Exact LDL^T witness failed on {name} at pivot {j}: {dj}"
        Dv[j] = dj
        for i in range(j + 1, d):
            s_ij = Z[i][j] - sum(L[i][k] * L[j][k] * Dv[k] for k in range(j))
            if dj == 0:
                assert s_ij == 0, f"Unpivoted LDL^T needs pivoting on {name} at ({i},{j})"
                L[i][j] = Fraction(0)
            else:
                L[i][j] = s_ij / dj
    L_strict = [L[i][j] for i in range(1, d) for j in range(i)]
    return {"name": name, "dim": d, "D": D, "bits": -1, "z_upper": z_upper, "D_vec": Dv, "L_strict": L_strict}


def _witness_worker(args):
    bn, Z_raw = args
    return build_exact_psd_witness(Z_raw, bn)


def write_ramsey_dual_v1(
    out_path: str,
    theorem_id: str,
    lbs: List[Fraction],
    ubs: List[Fraction],
    eq_rows: List[Dict[int, Fraction]],
    b_eq: List[Fraction],
    y_eq: List[Fraction],
    le_rows: List[Dict[int, Fraction]],
    b_le: List[Fraction],
    y_le: List[Fraction],
    sdp_sum: List[Fraction],
    z_blocks_named: List[Tuple[str, Any]],
    f0_sum: Fraction = Fraction(0),
    workers: int = 16,
) -> dict:
    """Export exact-rational RAMSEY_DUAL_V1 file for check_dual.py."""
    n_vars = len(lbs)
    act_eq = [(b_eq[i], y_eq[i], eq_rows[i]) for i in range(len(y_eq)) if y_eq[i] != 0]
    act_le = [(b_le[i], y_le[i], le_rows[i]) for i in range(len(y_le)) if y_le[i] > 0]
    sdp_nz = [(j, v) for j, v in enumerate(sdp_sum) if v != 0]

    if workers > 1 and len(z_blocks_named) > 1:
        with ProcessPoolExecutor(max_workers=min(workers, len(z_blocks_named))) as ex:
            witnesses = list(ex.map(_witness_worker, z_blocks_named, chunksize=1))
    else:
        witnesses = [_witness_worker(item) for item in z_blocks_named]

    with open(out_path, "w", encoding="utf-8") as f:
        f.write(f"RAMSEY_DUAL_V1 {theorem_id} {n_vars} {len(act_eq)} {len(act_le)} {len(witnesses)}\n")
        f.write("BOUNDS\n")
        for j in range(n_vars):
            lj, uj = lbs[j], ubs[j]
            f.write(f"{lj.numerator} {lj.denominator} {uj.numerator} {uj.denominator}\n")
        f.write("EQ_ROWS\n")
        for bv, yv, rd in act_eq:
            items = sorted((c, v) for c, v in rd.items() if v != 0)
            parts = [f"{bv.numerator} {bv.denominator} {yv.numerator} {yv.denominator} {len(items)}"]
            for c, v in items:
                parts.append(f"{c} {v.numerator} {v.denominator}")
            f.write(" ".join(parts) + "\n")
        f.write("LE_ROWS\n")
        for bv, yv, rd in act_le:
            items = sorted((c, v) for c, v in rd.items() if v != 0)
            parts = [f"{bv.numerator} {bv.denominator} {yv.numerator} {yv.denominator} {len(items)}"]
            for c, v in items:
                parts.append(f"{c} {v.numerator} {v.denominator}")
            f.write(" ".join(parts) + "\n")
        f.write("SDP_SUM\n")
        parts = [f"{f0_sum.numerator} {f0_sum.denominator} {len(sdp_nz)}"]
        for c, v in sdp_nz:
            parts.append(f"{c} {v.numerator} {v.denominator}")
        f.write(" ".join(parts) + "\n")
        f.write("BLOCKS\n")
        for w in witnesses:
            f.write(f"BLOCK {w['name']} {w['dim']} {w['D']} {w['bits']}\n")
            f.write(" ".join(str(x) for x in w["z_upper"]) + "\n")
            if w["bits"] >= 0:
                f.write(" ".join(str(x) for x in w["l_lower"]) + "\n")
            else:
                f.write(" ".join(f"{x.numerator} {x.denominator}" for x in w["D_vec"]) + "\n")
                f.write(" ".join(f"{x.numerator} {x.denominator}" for x in w["L_strict"]) + "\n")
    return {
        "n_eq": len(act_eq),
        "n_le": len(act_le),
        "n_blocks": len(witnesses),
        "n_dd": sum(1 for w in witnesses if w["bits"] >= 0),
        "n_ldlt": sum(1 for w in witnesses if w["bits"] == -1),
    }
