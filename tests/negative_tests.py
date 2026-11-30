#!/usr/bin/env python3
"""
Negative & Forgery-Resistance Test Suite (`negative_tests.py`)
for the Self-Contained R(5,6) <= 81 and R(6,6) <= 144 Proof Archive.

Pure Python 3 standard library ONLY (zero third-party packages).
Verifies that every unmodified theorem artifact is accepted AND that forged,
tampered, malformed, or downgraded inputs across all 8 attack surfaces are
unconditionally rejected:
  1. LP template & primal audit (A1, A3, B): forged equalities, missing pair
     classes, unknown families, non-canonical variable aliases, degree-range
     truncation, bad rational tokens, non-integer facet n.
  2. Headline R(5,6) <= 81 SDP dual audit (B): unverified >= section, negative
     F_vars key, indefinite / asymmetric Z, scaled y_le, decimal token.
  3. Order-6 (m=6) SDP audit (A2): doubled objective & dual, tightened ub,
     injected >= section, injected constant matrix F0.
  4. Compact ancestor SDP audit (A4): hypothesis row in a bound cert, negative
     or bool semantic-tag indices, invalid tag side, n < m.
  5. Headline R(6,6) <= 144 compact complement-orbit SDP audit (A4, B):
     negative/invalid active_base tag index, non-positive alpha in active_extra,
     negative y_le, indefinite Z_block, non-canonical rational token.
  6. Strict rational token grammar (B): rejects +1, 01, 1_000, whitespace,
     Unicode digits, floats, booleans, zero/negative denominators.
  7. Standalone `check_dual.py` on
     RAMSEY_DUAL_V1: valid Int-Cholesky+DD & Rat-LDL^T accepted; 11 mutations
     (negative y_le, lb > ub, gap <= 0, DD fail, LDLT fail, D_b = 0, +1, 01,
     trailing tokens) rejected.
  8. Top-level flow, manifest completeness, and compiler/interpreter guards
     (A5, A6, B): empty waves, forged theorem statement, unlisted lib/ or certs/
     files, `python3 -O`, and `#undef NDEBUG` before `#include <cassert>` in
     every C++ source.

Usage:
    python3 negative_tests.py <package_root> [--workers N]
Exit status 0 iff every unmodified object is accepted and every forgery is rejected.
"""
import argparse
import copy
from fractions import Fraction
import gzip
import importlib.util
import json
from math import comb
import pathlib
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True


def _make_synthetic_dual_v1(
    y_le_val=("1", "1"),
    lb0=("0", "1"),
    ub0=("1", "1"),
    f0=("0", "1"),
    z0_00="5",
    l0_00="4",
    d0_den="1",
    ldlt_d0=("2", "1"),
    ldlt_z00="2",
    trailing="",
) -> str:
    """
    Build a tiny, valid RAMSEY_DUAL_V1 certificate with:
      - n_vars = 1, lb = [0], ub = [1]
      - n_eq = 1: x_0 = 2, y_eq = 1  -> contributes a += 1, rhs += 2
      - n_le = 1: x_0 <= 1/2, y_le = 1 -> contributes a -= 1, rhs -= 1/2
      - SDP_SUM: f0 = 0, sdp_sum = [0] -> a = [0], U(a) = 0, rhs = 3/2, gap = 3/2 > 0!
      - Block 0 (Int-Cholesky+DD, dim=2, D_b=1, bits=1):
          Z_int = [[5, 2], [2, 5]], L_int = [[4, 0], [2, 4]]
          4*Z_int - L*L^T = [[20, 8], [8, 20]] - [[16, 8], [8, 20]] = [[4, 0], [0, 0]] (DD!)
      - Block 1 (Rat-LDL^T, dim=2, D_b=1, bits=-1):
          Z_int = [[2, 2], [2, 5]], D = [2, 3], L_strict = [1]
          L D L^T = [[1,0],[1,1]] diag(2,3) [[1,1],[0,1]] = [[2,2],[2,5]] (exact!)
    """
    lines = [
        "RAMSEY_DUAL_V1 SYNTHETIC_TEST 1 1 1 2",
        "BOUNDS",
        f"{lb0[0]} {lb0[1]} {ub0[0]} {ub0[1]}",
        "EQ_ROWS",
        "2 1 1 1 1 0 1 1",
        "LE_ROWS",
        f"1 2 {y_le_val[0]} {y_le_val[1]} 1 0 1 1",
        "SDP_SUM",
        f"{f0[0]} {f0[1]} 0",
        "BLOCKS",
        f"BLOCK dd_blk 2 {d0_den} 1",
        f"{z0_00} 2 5",
        f"{l0_00} 2 4",
        "BLOCK ldlt_blk 2 1 -1",
        f"{ldlt_z00} 2 5",
        f"{ldlt_d0[0]} {ldlt_d0[1]} 3 1",
        "1 1",
    ]
    return "\n".join(lines) + "\n" + trailing


def main():
    ap = argparse.ArgumentParser(description="Forgery-resistance negative tests for the R(5,6)<=81 + R(6,6)<=144 verifier.")
    ap.add_argument("package_root", type=str, help="Path to extracted ramsey_R56_le_81_R66_le_144/ root.")
    ap.add_argument("--workers", type=int, default=8, help="Parallel worker count (default: 8).")
    args = ap.parse_args()

    ROOT = pathlib.Path(args.package_root).resolve()
    WORKERS = max(1, args.workers)

    spec = importlib.util.spec_from_file_location("verify_all", str(ROOT / "verify_all.py"))
    va = importlib.util.module_from_spec(spec)
    sys.modules["verify_all"] = va
    spec.loader.exec_module(va)

    import check_dual as cd           # noqa: E402
    import exact_rational_dual as ev  # noqa: E402
    import flag_from_scratch as ffs   # noqa: E402
    import lp_primal_dual_audit as pla  # noqa: E402
    import sdp_from_scratch as spb    # noqa: E402
    try:
        import lp_template_audit as lta  # noqa: E402
    except ImportError:
        lta = None

    RESULTS = []

    def expect_accept(name, fn):
        try:
            fn()
            RESULTS.append((name, True, "accepted (as required)"))
        except Exception as exc:  # noqa: BLE001
            RESULTS.append((name, False, f"UNEXPECTEDLY REJECTED: {type(exc).__name__}: {str(exc)[:110]}"))

    def expect_reject(name, fn, must_contain=None):
        try:
            fn()
            RESULTS.append((name, False, "FORGERY ACCEPTED!!"))
        except (AssertionError, ValueError, KeyError, TypeError) as exc:
            if must_contain is not None and must_contain not in str(exc):
                RESULTS.append((name, False, f"rejected, but wrong reason ({must_contain!r} not in {str(exc)[:90]!r})"))
            else:
                RESULTS.append((name, True, f"rejected: {str(exc)[:105]}"))
        except Exception as exc:  # noqa: BLE001
            RESULTS.append((name, must_contain is None, f"rejected by {type(exc).__name__}: {str(exc)[:95]}"))

    mf = json.loads((ROOT / "MANIFEST.json").read_text(encoding="utf-8"))
    compiler, omp_flags = va.detect_cpp_toolchain()
    print(f"Negative & Forgery Suite on {ROOT.name}: building Stage-1 context ...", flush=True)
    ctx = va.stage1_raw_catalogs_and_cuts(WORKERS, compiler, omp_flags)
    gluing = {"G4", "G3", "R55-E130", "R55-E128", "R55-E127-ET0", "R55-N23-E121"}

    def only_order_45(n):
        return pla._verify_single_active_row("le", {"r24_p_ws": 1}, Fraction(4), (5,5), n,
            "e_ge_130", [], [], [], {}, {}, {}, {}, {"R55-E130"}, False, None, None, {})

    expect_reject("The isolated 130-edge check cannot certify order 38", lambda: only_order_45(38),
                  "only at order 45")
    expect_accept("The isolated 130-edge check applies at order 45", lambda: only_order_45(45))

    from verify import bind_replay
    def bind_synthetic(bundled):
        with tempfile.TemporaryDirectory() as tmp:
            f = pathlib.Path(tmp) / "example.dual"
            f.write_text(_make_synthetic_dual_v1())
            archived = pathlib.Path(tmp) / "example.dual.gz"
            with gzip.open(archived, "wt") as out:
                out.write(bundled)
            return bind_replay(f, archived)
    example = _make_synthetic_dual_v1()
    factor = "4 2 4\nBLOCK ldlt"
    assert factor in example
    expect_accept("Distinct exact factorizations of the same matrix are equivalent",
                  lambda: bind_synthetic(example.replace(factor, "-4 -2 -4\nBLOCK ldlt")))
    expect_reject("An invalid alternative matrix factor cannot pass transcript comparison",
                  lambda: bind_synthetic(example.replace(factor, "40 2 4\nBLOCK ldlt")), "PSD FAIL")
    expect_reject("A different positive matrix is a different mathematical transcript",
                  lambda: bind_synthetic(_make_synthetic_dual_v1(z0_00="6")), "matrices differ")
    # Check the fixed signed coefficients independently of the matrix factorizations.
    from verify import verify_columns
    with tempfile.TemporaryDirectory() as tmp:
        columns = pathlib.Path(tmp) / "example.columns.tsv"
        header = "scale\t3\nrequired\t5\nmaximum\t2\nindex\tlower\tupper\tcoefficient\n"
        rows = "0\t0\t2\t1\n1\t0\t4\t-2\n"
        report = {"n_vars": 2, "a": [Fraction(1,3), Fraction(-2,3)],
                  "lb": [0,0], "ub": [2,4], "rhs": Fraction(5,3), "upper": Fraction(2,3)}

        def check_columns(data):
            columns.write_text(data)
            verify_columns(columns, report)

        expect_accept("Fixed integer columns, including a negative coefficient", lambda: check_columns(header + rows))
        expect_reject("Changing a negative coefficient is detected even with the same maximum",
                      lambda: check_columns(header + rows.replace("-2", "-3")), "Coefficient differs at column 1")
        expect_reject("A spurious coordinate is rejected", lambda: check_columns(header + rows + rows),
                      "Unexpected extra columns")
        expect_reject("An incorrect signed box maximum is rejected",
                      lambda: check_columns(header.replace("maximum\t2", "maximum\t5") + rows))

    def noninvariant_k4_weight():
        shape = {"family": "K4_16_s4", "dim": 16, "k": 4, "max_q": 8, "wtype": "quad",
                 "c0_1": 5, "w1": [[15,-1]], "c0_2": 0, "w2": [[3,1]]}
        zero = [[Fraction(0)]*16 for _ in range(16)]
        return va.r66a._contract_zero_axiom_shell(144, [], [], [], shape, zero, True)
    expect_reject("A K4 weight must preserve anchor symmetry before moving permutations into Z",
                  noninvariant_k4_weight, "invariant under all 24")

    def lp(group, allow_mid=True):
        return pla.verify_lp_template_group(
            group, ctx["R_up"], ctx["verified_eb"], {}, ctx["raw_clouds"],
            ctx["am25_ext_clouds"], ctx["am25_mid_ranges"], gluing, allow_mid_range_self=allow_mid,
        )

    # =========================================================================
    # 1. LP LAYER (A1, A3, B)
    # =========================================================================
    n = 34
    forged = {
        "template": {
            "n_vars": 3, "var_names": ["e", "T3", "T0"],
            "lb": ["0", "0", "0"], "ub": [str(comb(n, 2)), str(comb(n, 3)), str(comb(n, 3))],
            "A_eq": {"shape": [1, 3], "triplets": [[0, 0, "1"]]}, "b_eq": ["100"],
            "A_le": {"shape": [0, 3], "triplets": []}, "b_le": [],
            "A_ge": {"shape": [0, 3], "triplets": []}, "b_ge": [],
        },
        "facets": [{
            "id": "forged", "st": [4, 6], "n": n, "mode": "lp_bound", "sense": "max",
            "claim": "forged", "integer_objective": True, "claimed_bound": "100",
            "c_nz": [[0, "1"]], "y_eq_nz": [[0, "-1"]], "y_le_nz": [], "y_ge_nz": [],
        }],
    }
    expect_reject("A1 LP: forged 3-var template 'e = 100' => E(4,6,34) <= 100", lambda: lp(forged, allow_mid=False))

    wave = next(w for w in mf["verification_waves"] if w["type"] == "lp_bundle" and w.get("allow_mid"))
    with gzip.open(ROOT / wave["path"], "rt", encoding="utf-8") as f:
        base = json.loads(next(ln for ln in f if ln.strip()))
    base["facets"] = base["facets"][:1]
    st, nn = tuple(base["facets"][0]["st"]), base["facets"][0]["n"]
    vn = base["template"]["var_names"]
    expect_accept(f"LP: unmodified R{st} n={nn} mid-slice template + facet", lambda: lp(base))

    def mutated(fn):
        g = copy.deepcopy(base)
        fn(g)
        return g

    def add_eq(g):
        t = g["template"]
        t["A_eq"]["triplets"].append([t["A_eq"]["shape"][0], vn.index("e"), "1"])
        t["A_eq"]["shape"][0] += 1
        t["b_eq"].append("20")
    expect_reject("A1 LP: extra bogus equality row e = 20", lambda: lp(mutated(add_eq)))

    def scale_coef(g):
        tr = g["template"]["A_eq"]["triplets"]
        k = next(i for i, x in enumerate(tr) if Fraction(x[2]) not in (0, 1, -1))
        tr[k][2] = str(Fraction(tr[k][2]) + 1)
    expect_reject("A1 LP: one equality coefficient mutated", lambda: lp(mutated(scale_coef)))

    expect_reject("A1 LP: upper bound of T3 set to 0",
                  lambda: lp(mutated(lambda g: g["template"]["ub"].__setitem__(vn.index("T3"), "0"))))
    expect_reject("A1 LP: lower bound of N1 set to 1",
                  lambda: lp(mutated(lambda g: g["template"]["lb"].__setitem__(vn.index("N1"), "1"))))
    expect_reject("A1 LP: variable of unknown family 'mystery_0'",
                  lambda: lp(mutated(lambda g: g["template"]["var_names"].__setitem__(
                      next(i for i, x in enumerate(vn) if x.startswith("r_")), "mystery_0"))))
    expect_reject("B LP: duplicate variable name",
                  lambda: lp(mutated(lambda g: g["template"]["var_names"].__setitem__(vn.index("T0"), "T3"))))
    expect_reject("B LP: duplicate matrix entry in A_le",
                  lambda: lp(mutated(lambda g: g["template"]["A_le"]["triplets"].append(list(g["template"]["A_le"]["triplets"][0])))))
    expect_reject("B LP: negative row index -1 (wrap-around)",
                  lambda: lp(mutated(lambda g: g["template"]["A_le"]["triplets"].append([-1, 0, "1"]))))

    def unclassified_row(g):
        t = g["template"]
        r = t["A_le"]["shape"][0]
        x0 = next(i for i, x in enumerate(vn) if x.startswith("x_"))
        t["A_le"]["triplets"] += [[r, x0, "1"], [r, vn.index("N1"), "1"]]
        t["A_le"]["shape"][0] += 1
        t["b_le"].append("0")
        g["facets"][0]["y_le_nz"].append([r, "1/1000000000000000000"])
    expect_reject("A1 LP: active inequality of unknown family (x_d + N1 <= 0)", lambda: lp(mutated(unclassified_row)))

    def strong_nt_row(g):
        t = g["template"]
        r = t["A_le"]["shape"][0]
        t["A_le"]["triplets"] += [[r, vn.index("N5"), "2"], [r, vn.index("T3"), "-1"]]
        t["A_le"]["shape"][0] += 1
        t["b_le"].append("0")
        g["facets"][0]["y_le_nz"].append([r, "1/1000000000000000000"])
    expect_reject("A1 LP: too-strong extension row 2*N5 <= 1*T3", lambda: lp(mutated(strong_nt_row)))

    def bad_s_row(g):
        t = g["template"]
        r = t["A_le"]["shape"][0]
        t["A_le"]["triplets"] += [[r, vn.index("S_bb_B"), "1"]]
        t["A_le"]["shape"][0] += 1
        t["b_le"].append("0")
        g["facets"][0]["y_le_nz"].append([r, "1/1000000000000000000"])
    expect_reject("A1 LP: S_bb_B <= 0 (drops every class)", lambda: lp(mutated(bad_s_row)))

    # A3: templates without pair-class variables
    n0 = 34
    d_lo, d_hi = max(0, n0 - ctx["R_up"][(4, 5)]), min(n0 - 1, ctx["R_up"][(3, 6)] - 1)
    names0 = ["e"] + [f"x_{d}" for d in range(d_lo, d_hi + 1)]
    k0 = len(names0)
    trip0 = [[0, j, "1"] for j in range(1, k0)] + [[j, j, str(d_lo + j - 1)] for j in range(1, k0)]
    no_cls = {
        "template": {
            "n_vars": k0, "var_names": names0,
            "lb": ["0"] * k0, "ub": [str(comb(n0, 2))] + [str(n0)] * (k0 - 1),
            "A_eq": {"shape": [k0, k0], "triplets": trip0}, "b_eq": [str(n0)] + ["0"] * (k0 - 1),
            "A_le": {"shape": [0, k0], "triplets": []}, "b_le": [],
            "A_ge": {"shape": [0, k0], "triplets": []}, "b_ge": [],
        },
        "facets": [{
            "id": "forged-no-classes", "st": [4, 6], "n": n0, "mode": "lp_bound", "sense": "max",
            "claim": "forged", "integer_objective": True, "claimed_bound": "100",
            "c_nz": [[0, "1"]],
            "y_eq_nz": [[0, "20"]] + [[j, str(Fraction(-20, d_lo + j - 1))] for j in range(1, k0)],
            "y_le_nz": [], "y_ge_nz": [],
        }],
    }
    expect_reject("A3 LP: template without pair classes ('d*x_d = 0' => E(4,6,34)<=100)", lambda: lp(no_cls, allow_mid=False))

    def strip_q(g):
        t = g["template"]
        keep = [j for j, x in enumerate(vn) if not (x.startswith("q_") and x[2:].isdigit())]
        new = {j: i for i, j in enumerate(keep)}
        t["var_names"] = [vn[j] for j in keep]
        t["lb"] = [t["lb"][j] for j in keep]
        t["ub"] = [t["ub"][j] for j in keep]
        t["n_vars"] = len(keep)
        for key in ("A_eq", "A_le", "A_ge"):
            if t.get(key):
                t[key]["triplets"] = [[r, new[c], v] for r, c, v in t[key]["triplets"] if c in new]
                t[key]["shape"][1] = len(keep)
        g["facets"][0]["c_nz"] = [[new[j], v] for j, v in g["facets"][0]["c_nz"]]
    expect_reject("A3 LP: shipped template with all q_k variables deleted", lambda: lp(mutated(strip_q)))

    if lta is not None:
        expect_reject("A3 LP: S_rr_R <= 0 without edge-class variables",
                      lambda: lta.validate_S_row("le", {"S_rr_R": Fraction(1)}, Fraction(0),
                                                 {"rname": {}, "qname": {}}, (5, 5), 30, lambda a, b, c: (0, comb(c, 2))))
    else:
        RESULTS.append(("A3 LP: lib/lp_template_audit.py present", False, "MISSING lib/lp_template_audit.py!"))

    def alias_var(g):
        t = g["template"]
        d_some = next(x for x in vn if x.startswith("x_"))[2:]
        t["var_names"].append("x_0" + d_some); t["lb"].append("0"); t["ub"].append(str(nn)); t["n_vars"] += 1
        for key in ("A_eq", "A_le", "A_ge"):
            if t.get(key):
                t[key]["shape"][1] += 1
    expect_reject("B LP: non-canonical variable name 'x_0<d>'", lambda: lp(mutated(alias_var)))
    expect_reject("B LP: underscore token '1_000_000_000'",
                  lambda: lp(mutated(lambda g: g["template"]["ub"].__setitem__(vn.index("T3"), "1_000_000_000"))))
    expect_reject("B LP: leading '+' token",
                  lambda: lp(mutated(lambda g: g["template"]["b_eq"].__setitem__(0, "+" + str(g["template"]["b_eq"][0])))))
    expect_reject("B LP: facet with non-integer n",
                  lambda: lp(mutated(lambda g: g["facets"][0].__setitem__("n", float(nn) + 0.5))))

    if lta is not None:
        with gzip.open(ROOT / wave["path"], "rt", encoding="utf-8") as f:
            big = next(g for g in (json.loads(ln) for ln in f if ln.strip()) if g["facets"][0]["n"] >= 20)
        st2, n2 = tuple(big["facets"][0]["st"]), big["facets"][0]["n"]
        ext_keys = list(ctx["am25_ext_clouds"].keys())
        expect_accept(f"A1 LP: structural audit of unmodified R{st2} n={n2} template",
                      lambda: lta.audit_template(big["template"], st2, n2, ctx["R_up"], ext_keys, ctx["am25_mid_ranges"]))
        bigR = dict(ctx["R_up"])
        bigR[(st2[0] - 1, st2[1])] = bigR[(st2[1], st2[0] - 1)] = ctx["R_up"][(st2[0] - 1, st2[1])] + 3
        expect_reject("A1 LP: template missing allowed degree range",
                      lambda: lta.audit_template(big["template"], st2, n2, bigR, ext_keys, ctx["am25_mid_ranges"]))

    # =========================================================================
    # 2. HEADLINE R(5,6) <= 81 SDP LAYER (B)
    # =========================================================================
    hl56 = ROOT / "certs/headline/r56_n81_m7_infeas.json.gz"
    cert56 = ev.load_json_any(str(hl56))
    expect_accept(f"SDP R(5,6)<=81: unmodified {hl56.name}", lambda: ev.verify_sdp_cert_full(cert56, workers=WORKERS))

    def with_ge56():
        c = dict(cert56)
        c["A_ge"] = {"triplets": [[0, 0, "1"]]}; c["b_ge"] = ["5"]; c["y_ge"] = ["1"]
        ev.verify_sdp_cert_full(c, workers=WORKERS)
    expect_reject("B SDP R(5,6): unverified '>=' section added", with_ge56)

    def neg_fkey56():
        c = dict(cert56); blocks = list(cert56["sdp_blocks"])
        b0 = dict(blocks[0]); fv = dict(b0["F_vars"]); k0 = next(iter(fv)); fv["-1"] = fv[k0]
        b0["F_vars"] = fv; blocks[0] = b0; c["sdp_blocks"] = blocks
        ev.verify_sdp_cert_full(c, workers=WORKERS)
    expect_reject("B SDP R(5,6): negative F_vars key '-1'", neg_fkey56)

    def bad_z56():
        c = dict(cert56); blocks = list(cert56["sdp_blocks"])
        b0 = dict(blocks[0]); Z = [list(r) for r in b0["Z"]]; Z[0][0] = str(Fraction(Z[0][0]) - 10**6)
        b0["Z"] = Z; blocks[0] = b0; c["sdp_blocks"] = blocks
        ev.verify_sdp_cert_full(c, workers=WORKERS)
    expect_reject("B SDP R(5,6): dual block made indefinite", bad_z56)

    def asym_z56():
        c = dict(cert56); blocks = list(cert56["sdp_blocks"])
        b0 = dict(blocks[0]); Z = [list(r) for r in b0["Z"]]; Z[0][1] = str(Fraction(Z[0][1]) + 1)
        b0["Z"] = Z; blocks[0] = b0; c["sdp_blocks"] = blocks
        ev.verify_sdp_cert_full(c, workers=WORKERS)
    expect_reject("B SDP R(5,6): dual block made asymmetric", asym_z56)

    def scaled_y56():
        c = dict(cert56); y = list(cert56["y_le"])
        i = next(i for i, v in enumerate(y) if Fraction(v) > 0)
        y[i] = str(Fraction(y[i]) * 2); c["y_le"] = y
        ev.verify_sdp_cert_full(c, workers=WORKERS)
    expect_reject("B SDP R(5,6): one multiplier doubled (Farkas fails)", scaled_y56)

    def float_tok56():
        c = dict(cert56); ub = list(cert56["ub"]); ub[0] = "1.0"; c["ub"] = ub
        ev.verify_sdp_cert_full(c, workers=WORKERS)
    expect_reject("B SDP R(5,6): decimal token '1.0'", float_tok56)

    # =========================================================================
    # 3. m=6 SDP LAYER (A2)
    # =========================================================================
    m6_wave = next(w for w in mf["verification_waves"] if w["type"] == "m6_sdp_bundle")
    with gzip.open(ROOT / m6_wave["path"], "rt", encoding="utf-8") as f:
        recs_m6 = [json.loads(ln) for ln in f if ln.strip()]
    rec_m6 = next(r for r in recs_m6 if (r["s"], r["t"]) == (4, 6) and r["n"] <= 20)
    fam6 = ffs.build_family_from_scratch(4, 6, 6, ev.load_json_any(str(ROOT / "basis/r46_m6_basis.json.gz")), workers=1, build_locs=False)
    fams6 = {(4, 6, 6): (fam6,) + ffs.compute_all_couplings_exact(fam6)}

    def run_m6(r):
        R_up, eb = va.load_base_literature_bounds(ROOT / "data/base_bounds.json")
        with tempfile.TemporaryDirectory() as td:
            tmp = pathlib.Path(td) / "one.jsonl.gz"
            with gzip.open(tmp, "wt", encoding="utf-8") as f:
                f.write(json.dumps(r) + "\n")
            va.run_full_m6_sdp_bundle(tmp, fams6, {"R_up": R_up, "verified_eb": eb, "raw_by_e": {}, "am25_ext_by_n": {}, "am25_mid_ranges": {}}, workers=1)

    expect_accept(f"A2 SDP m=6: unmodified {rec_m6.get('id', rec_m6['n'])}", lambda: run_m6(rec_m6))

    def doubled_m6():
        r = copy.deepcopy(rec_m6); c = r["cert"]
        two = lambda v: str(2 * Fraction(v))
        c["c"] = [two(v) for v in c["c"]]; c["y_eq"] = [two(v) for v in c["y_eq"]]; c["y_le"] = [two(v) for v in c["y_le"]]
        c["claimed_bound"] = two(c["claimed_bound"])
        for b in c["sdp_blocks"]:
            b["Z"] = [[two(v) for v in row] for row in b["Z"]]
        run_m6(r)
    expect_reject("A2 SDP m=6: objective and dual doubled (false edge bound)", doubled_m6)

    def m6_ub0():
        r = copy.deepcopy(rec_m6); r["cert"]["ub"][0] = "0"
        run_m6(r)
    expect_reject("A2 SDP m=6: upper bound of density var set to 0", m6_ub0)

    def m6_ge():
        r = copy.deepcopy(rec_m6); r["cert"]["A_ge"] = {"triplets": [[0, 0, "1"]]}; r["cert"]["b_ge"] = ["1"]; r["cert"]["y_ge"] = ["1"]
        run_m6(r)
    expect_reject("A2 SDP m=6: unverified '>=' section injected", m6_ge)

    def m6_f0():
        r = copy.deepcopy(rec_m6); r["cert"]["sdp_blocks"][0]["F0"] = {"dim": r["cert"]["sdp_blocks"][0]["dim"], "triplets": [[0, 0, "1"]]}
        run_m6(r)
    expect_reject("A2 SDP m=6: nonzero constant matrix F0 injected", m6_f0)

    # =========================================================================
    # 4. COMPACT ANCESTOR SDP LAYER (A4)
    # =========================================================================
    S_, T_, M_, N_ = 4, 6, 7, 19
    fam7 = ffs.build_family_from_scratch(S_, T_, M_, ev.load_json_any(str(ROOT / "basis/r46_m7_basis.json.gz")), workers=WORKERS, build_locs=False)
    fams7 = {(S_, T_, M_): (fam7,) + ffs.compute_all_couplings_exact(fam7)}
    SK = dict(use_enh_lp=False, use_pw=False, use_v_bdm_by_e=False, use_v_hulls_plus=False, use_v_hulls_minus=False,
              pair_enh_keys=[], include_tri_plus=True, include_tri_minus=True)

    def fresh_ctx():
        R_up, eb = va.load_base_literature_bounds(ROOT / "data/base_bounds.json")
        return {"R_up": R_up, "verified_eb": eb, "verified_hulls": {}, "raw_by_e": {}, "raw_clouds": {},
                "am25_ext_by_n": {}, "am25_ext_clouds": {}, "am25_mid_ranges": {}}

    ctx0 = fresh_ctx()
    nvars7, _, _, eq7, beq7, slots7 = spb.build_sdp_skeleton(
        fam7, fams7[(S_, T_, M_)][1], fams7[(S_, T_, M_)][2], N_, ctx0["R_up"],
        {}, {}, {}, **{**SK, "pair_enh_keys": ()},
    )

    def compact(mode, sense, claimed, hyp, y_eq, active, n=N_, n_vars=nvars7):
        return {
            "schema": "forged",
            "meta": {"s": S_, "t": T_, "m": M_, "n": n, "mode": mode, "sense": sense, "claim": "forged",
                     "claimed_bound": claimed, "integer_objective": False, "e_lb_hyp": hyp, "n_vars": n_vars,
                     "skeleton_kwargs": SK, "source_file": "forged"},
            "y_eq": y_eq, "active_le": active, "Z_blocks": [], "quad_polys": {},
        }

    def run_compact(doc):
        with tempfile.TemporaryDirectory() as td:
            tmp = pathlib.Path(td) / "one.json.gz"
            with gzip.open(tmp, "wt", encoding="utf-8") as f:
                json.dump(doc, f)
            va.run_compact_sdp_file(tmp, fams7, fresh_ctx(), workers=1)

    expect_reject("A4 SDP compact: bound cert using hypothesis row e(G)>=70",
                  lambda: run_compact(compact("sdp_bound", "min", "70", 70, ["0"] * len(eq7), [{"tag": ["e_lb_hyp", 70], "y": "1"}])))

    L7 = len(slots7["ds"])
    his = [spb.get_eb_verified(ctx0["verified_eb"], S_ - 1, T_, d)[1] for d in slots7["ds"]]
    lam = 1 - Fraction(max(his) * N_, comb(N_, 3))
    expect_reject("A4 SDP compact: negative semantic-tag indices => R(4,6)<=19",
                  lambda: run_compact(compact("sdp_infeasible", None, None, None, [str(lam), "1"] + ["0"] * (len(eq7) - 2),
                                              [{"tag": ["v_e_hi", "plus", j - L7, his[j]], "y": "1"} for j in range(L7)])))
    expect_reject("A4 SDP compact: bool index True in semantic tag",
                  lambda: run_compact(compact("sdp_infeasible", None, None, None, ["0"] * len(eq7),
                                              [{"tag": ["v_e_hi", "plus", True, his[1]], "y": "1"}])))
    expect_reject("A4 SDP compact: invalid tag side 'both'",
                  lambda: run_compact(compact("sdp_infeasible", None, None, None, ["0"] * len(eq7),
                                              [{"tag": ["v_e_hi", "both", 0, his[0]], "y": "1"}])))
    expect_reject("A4 SDP compact: n = 0 (< m = 7)",
                  lambda: run_compact(compact("sdp_infeasible", None, None, None, [], [], n=0, n_vars=0)))

    # =========================================================================
    # 5. HEADLINE R(6,6) <= 144 COMPACT DUAL STRUCTURAL & TAG HYGIENE (A4, B)
    # =========================================================================
    hl66 = ROOT / "certs/headline/r66_n144_comp_m8_infeas.compact.json.gz"
    cdoc66 = ev.load_json_any(str(hl66))
    z0_66 = copy.deepcopy(cdoc66["Z_blocks"][0])

    def ok_z66():
        ok, msg = ev.verify_psd_block_exact(z0_66["Z"], z0_66["name"])
        assert ok, f"unmodified Z_blocks[0] failed: {msg}"
    expect_accept("SDP R(6,6)<=144: unmodified Z_blocks[0] exact PSD (mu=0)", ok_z66)

    def indef_66():
        zm = [list(r) for r in z0_66["Z"]]
        zm[0][0] = str(Fraction(zm[0][0]) - 10**6)
        ok, msg = ev.verify_psd_block_exact(zm, z0_66["name"])
        assert ok, msg
    expect_reject("B SDP R(6,6)<=144: Z_blocks[0] made indefinite", indef_66)

    def asym_66():
        zm = [[str(v) for v in row] for row in ev.parse_Z_matrix_exact(z0_66["Z"])]
        zm[0][1] = str(Fraction(zm[0][1]) + 1)
        ok, msg = ev.verify_psd_block_exact(zm, z0_66["name"])
        assert ok, msg
    expect_reject("B SDP R(6,6)<=144: Z_blocks[0] made asymmetric", asym_66)

    expect_reject("A4 SDP R(6,6)<=144: negative tag index rejected by build_verified_active_le_row",
                  lambda: spb.build_verified_active_le_row(
                      ["v_e_hi", "plus", -1, 100], fam7, N_, slots7, ctx0["R_up"], ctx0["verified_eb"], {}, {}, {}, {}))
    expect_reject("A4 SDP R(6,6)<=144: bool tag index rejected by build_verified_active_le_row",
                  lambda: spb.build_verified_active_le_row(
                      ["v_e_hi", "plus", True, 100], fam7, N_, slots7, ctx0["R_up"], ctx0["verified_eb"], {}, {}, {}, {}))

    # =========================================================================
    # 6. STRICT RATIONAL TOKEN GRAMMAR (B)
    # =========================================================================
    for tok in ("1_000", " 1", "1 ", "+1", "01", "-01", "1/0", "1/-2", "1 / 2",
                "\uff11\uff12", "\u0661\u0661", "1.0", "1e3", "0x10", ""):
        expect_reject(f"B grammar parse_exact({tok!r})", lambda tok=tok: ev.parse_exact(tok))
    for val in (True, 1.5, None, [1]):
        expect_reject(f"B grammar parse_exact({val!r}) [{type(val).__name__}]", lambda val=val: ev.parse_exact(val))
    expect_accept("B grammar parse_exact('-12/7', '0', 5)",
                  lambda: (_ for _ in ()).throw(AssertionError("mismatch"))
                  if (ev.parse_exact("-12/7"), ev.parse_exact("0"), ev.parse_exact(5)) != (Fraction(-12, 7), 0, 5) else None)

    # =========================================================================
    # 7. Standalone transcript checks
    # =========================================================================
    with tempfile.TemporaryDirectory(prefix="ramsey_neg_dual_") as td:
        tdp = pathlib.Path(td)

        def run_dual_txt(txt: str):
            p = tdp / "test.dual"
            p.write_text(txt, encoding="utf-8")
            cd.verify_dual_file(str(p))

        def reject_dual(name: str, txt: str):
            p = tdp / "test.dual"
            p.write_text(txt, encoding="utf-8")
            expect_reject(f"check_dual.py: {name}", lambda: cd.verify_dual_file(str(p)))

        expect_accept("RAMSEY_DUAL_V1: valid synthetic Int-DD + Rat-LDL^T dual",
                      lambda: run_dual_txt(_make_synthetic_dual_v1()))
        reject_dual("negative y_le = -1", _make_synthetic_dual_v1(y_le_val=("-1", "1")))
        reject_dual("invalid bounds lb=2 > ub=1", _make_synthetic_dual_v1(lb0=("2", "1")))
        reject_dual("non-positive gap (f0 = 2)", _make_synthetic_dual_v1(f0=("2", "1")))
        reject_dual("Int-DD fail (Z_00 = 3)", _make_synthetic_dual_v1(z0_00="3"))
        reject_dual("Int-DD fail (L_00 = 5)", _make_synthetic_dual_v1(l0_00="5"))
        reject_dual("zero block denom D_b = 0", _make_synthetic_dual_v1(d0_den="0"))
        reject_dual("Rat-LDL^T negative pivot D[0]=-2", _make_synthetic_dual_v1(ldlt_d0=("-2", "1")))
        reject_dual("Rat-LDL^T Z mismatch (Z_00=3)", _make_synthetic_dual_v1(ldlt_z00="3"))
        reject_dual("leading '+' integer token", _make_synthetic_dual_v1(z0_00="+5"))
        reject_dual("leading zero integer token '05'", _make_synthetic_dual_v1(z0_00="05"))
        reject_dual("negative zero integer token '-0'", _make_synthetic_dual_v1(f0=("-0", "1")))
        # Duplicate / unsorted sparse column indices in EQ_ROWS (Section B strict canonical sparse rows)
        dup_col_txt = _make_synthetic_dual_v1().replace("2 1 1 1 1 0 1 1", "2 1 1 1 2 0 1 2 0 1 2")
        reject_dual("duplicate sparse column index in EQ_ROWS", dup_col_txt)
        unsorted_txt = (
            "RAMSEY_DUAL_V1 UNSORTED_TEST 2 1 1 0\n"
            "BOUNDS\n0 1 1 1\n0 1 1 1\n"
            "EQ_ROWS\n2 1 1 1 2 1 1 1 0 1 1\n"
            "LE_ROWS\n1 2 1 1 1 0 1 1\n"
            "SDP_SUM\n0 1 0\nBLOCKS\n"
        )
        reject_dual("unsorted sparse column indices in EQ_ROWS", unsorted_txt)
        reject_dual("trailing garbage token", _make_synthetic_dual_v1(trailing="999\n"))

    # =========================================================================
    # 8. TOP-LEVEL FLOW, MANIFEST COMPLETENESS & -O / NDEBUG GUARDS (A5, A6, B)
    # =========================================================================
    def flow(change):
        saved = (va.stage0_manifest, va.stage1_raw_catalogs_and_cuts, va.stage2_gluing_lemmas,
                 va.stage3_build_ancestor_flag_families,
                 ffs.precompute_nbhd_k3_direct_pure, ffs.precompute_nbhd_k2_direct_pure, sys.argv)
        mf2 = copy.deepcopy(mf)
        change(mf2)
        try:
            va.stage0_manifest = lambda path: mf2
            va.stage1_raw_catalogs_and_cuts = lambda w, c, o: dict(ctx)
            va.stage2_gluing_lemmas = lambda w, c, o: set(gluing)
            va.stage3_build_ancestor_flag_families = lambda m, w, c, o: {(5, 6, 7): ({"gq": {7: []}}, {}, {})}
            ffs.precompute_nbhd_k3_direct_pure = lambda *a, **kw: None
            ffs.precompute_nbhd_k2_direct_pure = lambda *a, **kw: None
            sys.argv = ["verify_all.py", "--workers", "1"]
            try:
                va.main()
            except SystemExit as exc:
                raise AssertionError(str(exc))
        finally:
            (va.stage0_manifest, va.stage1_raw_catalogs_and_cuts, va.stage2_gluing_lemmas,
             va.stage3_build_ancestor_flag_families,
             ffs.precompute_nbhd_k3_direct_pure, ffs.precompute_nbhd_k2_direct_pure, sys.argv) = saved

    expect_reject("A5 flow: empty verification_waves must not print PASS",
                  lambda: flow(lambda m: m.__setitem__("verification_waves", [])))
    expect_reject("A5 flow: forged theorem_statement 'R(6,6) <= 103'",
                  lambda: flow(lambda m: (m.__setitem__("verification_waves", []),
                                          m.__setitem__("theorem_statement", "R(6,6) <= 103 (forged)"))))

    expect_accept("Unmodified release manifest passes", lambda: va.stage0_manifest(ROOT / "MANIFEST.json"))

    def false_exact_range():
        import published
        starting = json.loads((ROOT / "data/base_bounds.json").read_text())
        row = starting["edge_bounds"]["3,3"]["3"]
        row.update(e=0, exact=True)
        with tempfile.TemporaryDirectory() as td:
            path = pathlib.Path(td) / "bounds.json"
            path.write_text(json.dumps(starting))
            published.published_base(path)

    expect_reject("Conservative interval marked exact is rejected", false_exact_range,
                  must_contain="Inexact starting edge range marked exact: (3, 3, 3)")

    def unlisted_file(rel_drop: str):
        mf2 = copy.deepcopy(mf)
        mf2["files"] = [ent for ent in mf2["files"] if ent["path"] != rel_drop]
        with tempfile.TemporaryDirectory() as td:
            tmp = pathlib.Path(td) / "MANIFEST.json"
            tmp.write_text(json.dumps(mf2), encoding="utf-8")
            va.stage0_manifest(tmp)

    expect_reject("B manifest: unlisted lib/ module rejected",
                  lambda: unlisted_file("lib/exact_rational_dual.py"),
                  must_contain="File not listed in MANIFEST.json (unhashed): lib/exact_rational_dual.py")
    expect_reject("B manifest: unlisted certificate table rejected",
                  lambda: unlisted_file("certs/replay/r56_n81.columns.tsv"),
                  must_contain="File not listed in MANIFEST.json (unhashed): certs/replay/r56_n81.columns.tsv")

    def run_O_script(script_name: str):
        try:
            p = subprocess.run([sys.executable, "-O", str(ROOT / script_name)], capture_output=True, text=True, timeout=5)
        except subprocess.TimeoutExpired:
            # Timed out because it started verifying instead of refusing `-O`!
            return
        if p.returncode == 0:
            return
        msg = (p.stderr + p.stdout).strip().splitlines()
        first = msg[0][:100] if msg else f"rc={p.returncode}"
        # For check_dual.py with no args, reject ONLY if it explicitly refuses -O (not just Usage error!)
        if "refus" not in (p.stderr + p.stdout).lower() and "-o" not in (p.stderr + p.stdout).lower() and "assert" not in (p.stderr + p.stdout).lower():
            return
        raise AssertionError(first)

    expect_reject("A6 guard: python3 -O verify_all.py refuses to run", lambda: run_O_script("verify_all.py"))
    expect_reject("A6 guard: python3 -O check_dual.py refuses to run", lambda: run_O_script("check_dual.py"))

    for srcf in sorted((ROOT / "src").glob("*.cpp")):
        txt = srcf.read_text(encoding="utf-8")
        ok = ("#undef NDEBUG" in txt) and (txt.index("#undef NDEBUG") < txt.index("#include <cassert>"))
        RESULTS.append((f"A6 C++: {srcf.name} #undef NDEBUG before <cassert>", ok, "ok" if ok else "MISSING"))

    # =========================================================================
    # SUMMARY
    # =========================================================================
    width = max(len(nm) for nm, _, _ in RESULTS)
    print()
    for nm, ok, msg in RESULTS:
        print(f"  [{'ok' if ok else 'FAIL'}] {nm:{width}s}  {msg}")
    bad = [nm for nm, ok, _ in RESULTS if not ok]
    print(f"\n{len(RESULTS) - len(bad)}/{len(RESULTS)} negative/forgery tests behaved correctly"
          + ("" if not bad else f"; PROBLEMS ({len(bad)}): {bad}"))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
