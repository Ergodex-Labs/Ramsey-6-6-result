#!/usr/bin/env python3
"""Rebuild every prerequisite and both finite-graph certificates in dependency order.

Run python3 verify.py full to compare both reconstructed transcripts with the distributed witnesses.
"""
import sys

if sys.version_info < (3, 10):
    raise SystemExit("verify_all.py requires Python >= 3.10 (it uses int.bit_count()); found Python %s." % sys.version.split()[0])
if not __debug__:
    raise SystemExit("verify_all.py refuses to run under -O / PYTHONOPTIMIZE: its checks are assert statements.")
sys.dont_write_bytecode = True

import argparse
from collections import deque
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import gc
import gzip
import hashlib
from itertools import combinations
import json
import math
from math import comb
import multiprocessing as mp
import os
import pathlib
import resource
import shutil
import subprocess
import tempfile
import time
from typing import Optional

ROOT = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "lib"))
sys.path.insert(0, str(ROOT))

import check_dual
import exact_rational_dual as ev
import flag_from_scratch as ffs
import lp_primal_dual_audit as pla
import r66_m8_comp_audit as r66a
import raw_catalog_audit as rca
import sdp_from_scratch as spb


def peak_rss_mib() -> float:
    """Return the largest single-process resident set size among this process and completed children, in MiB."""
    ru_self = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    ru_child = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    scale = (1024.0 * 1024.0) if sys.platform == "darwin" else 1024.0
    return max(ru_self, ru_child) / scale


def detect_cpp_toolchain():
    compiler = shutil.which("g++") or shutil.which("clang++")
    assert compiler is not None, "A C++17 compiler (g++ or clang++) is required in PATH!"
    omp_candidates = [["-fopenmp"]]
    for pref in ("/opt/homebrew/opt/libomp", "/usr/local/opt/libomp"):
        if os.path.isdir(pref):
            omp_candidates.append(["-Xpreprocessor", "-fopenmp", f"-I{pref}/include", f"-L{pref}/lib", "-lomp"])
    omp_flags = []
    with tempfile.TemporaryDirectory(prefix="ramsey_omp_") as tmpd:
        tp = pathlib.Path(tmpd)
        src = tp / "t.cpp"
        src.write_text("#include <omp.h>\nint main(){return omp_get_max_threads() > 0 ? 0 : 1;}\n", encoding="utf-8")
        for cand in omp_candidates:
            if subprocess.run([compiler, "-O2", "-std=c++17"] + cand + [str(src), "-o", str(tp / "t")],
                              stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0:
                omp_flags = cand
                break
    if not omp_flags:
        print("  [NOTE] No OpenMP support found: C++ engines will run single-threaded (on macOS install `brew install libomp`).", flush=True)
    return compiler, omp_flags


def list_stages(manifest_path: pathlib.Path) -> None:
    mf = json.loads(manifest_path.read_text(encoding="utf-8"))
    print("=" * 84)
    print(f"Archive: {mf['theorem_statement']}")
    print("Python standard library and C++17 | Exact rational replay")
    print("=" * 84)
    print("\nPublic-Literature Axioms (ONLY external assumptions):")
    for ax in mf["axioms"]:
        print(f"  - [{ax['id']}] {ax['citation']}")
    print("\nStrictly Acyclic Verification Stages:")
    stages_info = [
        ("Stage 0", "MANIFEST.json SHA-256 integrity on every file + Kahn DAG acyclicity check"),
        ("Stage 1", "Raw .g6 decoding & (K_s,I_t)-free audit of 5,329,007 graphs + 109 cutting planes + extremal graphs"),
        ("Stage 2", "On-the-fly C++17 compilation & execution of all 4 gluing searches and 1 inclusion for the gluing lemmas (G1-G5) + unit tests"),
        ("Stage 3", "From-scratch canonical flag-algebra generation (m=6, m=7 pure Python; m=8 C++17 + OEIS A000088)"),
        ("Stage 4", "Topological wave-by-wave verification of all ancestor Benson 3D hull LPs & m=6/7/8 SDPs (mu=0)"),
        ("Stage 5a", "THEOREM 1 — R(5,6) <= 81: complete entry-for-entry m=7 SDP primal+dual audit (87 blocks, mu=0)"),
        ("Stage 4b", "Post-Theorem-1 waves: 8 localized m=7 R(5,6,75..80) SDPs + Master Benson 3D hull LPs"),
        ("Stage 5b", "THEOREM 2 — R(6,6) <= 144: from-scratch m=8 complement-orbit SDP (233 blocks, 65 cuts, mu=0)"),
    ]
    for st_name, desc in stages_info:
        print(f"  {st_name:10s}: {desc}")
    print(f"\nVerification waves in MANIFEST.json ({len(mf['verification_waves'])} waves):")
    for idx, w in enumerate(mf["verification_waves"], 1):
        print(f"  {idx:2d}. [{w['type']:16s}] {w['name']}")
    print()


# ---------------------------------------------------------------------------
# Stage 0: Manifest SHA-256 & Strict DAG Acyclicity
# ---------------------------------------------------------------------------
def stage0_manifest(manifest_path: pathlib.Path) -> dict:
    t0 = time.time()
    print("=" * 84)
    print("[STAGE 0] Manifest Integrity (SHA-256) & Strict DAG Acyclicity Check")
    print("=" * 84, flush=True)
    mf = json.loads(manifest_path.read_text(encoding="utf-8"))

    checked = 0
    for ent in mf["files"]:
        rel = ent["path"]
        assert not rel.startswith("/") and ".." not in pathlib.Path(rel).parts, f"Unsafe path: {rel}"
        fp = ROOT / rel
        assert fp.is_file(), f"Missing file in bundle: {rel}"
        h = hashlib.sha256()
        with open(fp, "rb") as f:
            while True:
                chunk = f.read(1 << 20)
                if not chunk:
                    break
                h.update(chunk)
        got = h.hexdigest()
        assert got == ent["sha256"], f"SHA-256 MISMATCH on {rel}: {got} != {ent['sha256']}"
        assert fp.stat().st_size == ent["bytes"], f"Size mismatch on {rel}"
        checked += 1

    # Require every file under active source and proof-data directories (and top-level scripts) to be hashed.
    listed = {ent["path"] for ent in mf["files"]}
    assert len(listed) == len(mf["files"]), "Duplicate path in MANIFEST.json file list"
    for top_fn in ("verify.py", "verify_all.py", "check_dual.py"):
        if (ROOT / top_fn).is_file():
            assert top_fn in listed, f"Top-level script not listed in MANIFEST.json: {top_fn}"
    for sub in ("lib", "src", "basis", "cuts", "certs", "data", "tests"):
        sub_dir = ROOT / sub
        if not sub_dir.exists():
            continue
        for fp in sorted(sub_dir.rglob("*")):
            rel_parts = fp.relative_to(ROOT).parts
            if fp.is_dir() or "__pycache__" in rel_parts or any(part.startswith(".") for part in rel_parts):
                continue
            rel_p = fp.relative_to(ROOT).as_posix()
            assert rel_p in listed, f"File not listed in MANIFEST.json (unhashed): {rel_p}"
    for fspec in mf["flag_families"]:
        assert fspec["basis_path"] in listed, f"Basis file not listed in MANIFEST.json: {fspec['basis_path']}"
    for wave in mf["verification_waves"]:
        for rel in ([wave["path"]] if "path" in wave else []) + list(wave.get("paths", [])):
            assert rel in listed, f"Wave file not listed in MANIFEST.json: {rel}"

    nodes = {ax["id"]: [] for ax in mf["axioms"]}
    for th in mf["dag"]:
        assert th["id"] not in nodes, f"Duplicate DAG node {th['id']}"
        nodes[th["id"]] = list(th["depends_on"])
    indeg = {k: 0 for k in nodes}
    children = {k: [] for k in nodes}
    for k, deps in nodes.items():
        for d in deps:
            assert d in nodes, f"Missing dependency {d} referenced by {k}"
            children[d].append(k)
            indeg[k] += 1
    q = deque([k for k, v in indeg.items() if v == 0])
    order = []
    while q:
        u = q.popleft()
        order.append(u)
        for v in children[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    assert len(order) == len(nodes), "CYCLE DETECTED IN THEOREM DAG!"
    print(f"  [PASS] SHA-256 verified on {checked}/{checked} files + strict ACYCLIC DAG "
          f"({len(mf['axioms'])} axioms -> {len(mf['dag'])} stages) "
          f"({time.time()-t0:.2f}s | largest process RSS {peak_rss_mib():.0f} MiB)\n", flush=True)
    return mf


# ---------------------------------------------------------------------------
# Stage 1: Raw Catalogs (5,329,007 Graphs), 109 Cutting Planes & Extremal Graphs
# ---------------------------------------------------------------------------
def load_base_literature_bounds(base_path: pathlib.Path):
    from published import published_base
    return published_base(base_path)


def stage1_raw_catalogs_and_cuts(workers: int, compiler: str, omp_flags: list) -> dict:
    t0 = time.time()
    print("=" * 84)
    print("[STAGE 1] Raw .g6 Catalogs (5,329,007 Graphs), Cutting Planes & Extremal Graphs")
    print("=" * 84, flush=True)

    R_up, verified_eb = load_base_literature_bounds(ROOT / "data/base_bounds.json")
    am25_meta = json.loads((ROOT / "data/am25_slices_meta.json").read_text(encoding="utf-8"))

    raw_res = rca.run_cpp_raw_catalog_and_cuts(ROOT, verified_eb, am25_meta, workers, compiler, omp_flags)
    print(f"  [PASS] Raw BDM + AM25 catalogs: {raw_res['total_graphs']:,} graphs verified (K_s,I_t)-free; "
          f"{raw_res['n_cpp_cuts']} catalog cuts + {raw_res['n_r2k_elem_cuts']} axiom-free R(2,k) cuts -> 0 violations!", flush=True)
    print(f"         C++ engine: {raw_res['cpp_summary']}", flush=True)

    # Real extremal graphs: 37 R(4,6,35), 328 R(5,5,42), & Paley(101)
    t1 = time.time()
    r46_35_pts = []
    for ln in rca.read_g6_lines(str(ROOT / "data/bdm/r46_35some.g6")):
        nn, adj = rca.decode_g6(ln)
        assert nn == 35 and rca.verify_ramsey_graph(nn, adj, 4, 6)
        e, t3, t0_, _ = rca.graph_e_t3_t0_ch(nn, adj)
        r46_35_pts.append((e, t3, t0_))
    assert len(r46_35_pts) == 37

    r55_42_pts = []
    for ln in rca.read_g6_lines(str(ROOT / "data/bdm/r55_42some.g6")):
        nn, adj = rca.decode_g6(ln)
        assert nn == 42 and rca.verify_ramsey_graph(nn, adj, 5, 5)
        e, t3, t0_, _ = rca.graph_e_t3_t0_ch(nn, adj)
        r55_42_pts.append((e, t3, t0_))
    assert len(r55_42_pts) == 328

    p101, adj101 = rca.build_paley_101()
    print(f"  [PASS] Real extremal graphs verified: 37 R(4,6,35), 328 R(5,5,42), & Paley(101) (omega=alpha=5, R(6,6)>=102) ({time.time()-t1:.2f}s)")
    print(f"  [STAGE 1 DONE] {time.time()-t0:.2f}s | largest process RSS {peak_rss_mib():.0f} MiB\n", flush=True)

    return {
        "R_up": R_up,
        "verified_eb": verified_eb,
        "raw_by_e": raw_res["raw_by_e"],
        "raw_clouds": raw_res["raw_clouds"],
        "am25_ext_clouds": raw_res["am25_ext_clouds"],
        "am25_ext_by_n": raw_res["am25_ext_by_n"],
        "am25_mid_ranges": raw_res["am25_mid_ranges"],
        "r46_35_pts": r46_35_pts,
        "r55_42_pts": r55_42_pts,
        "paley_101": (p101, adj101),
    }


# ---------------------------------------------------------------------------
# Stage 2: All 5 Exhaustive Zero-Hash C++17 Gluing Lemmas (G1..G5)
# ---------------------------------------------------------------------------
def stage2_gluing_lemmas(workers: int, compiler: str, omp_flags: list) -> set:
    t0 = time.time()
    print("=" * 84)
    print("[STAGE 2] Four exhaustive gluing searches and one inclusion (G1–G5)")
    print("=" * 84, flush=True)

    with tempfile.TemporaryDirectory(prefix="ramsey_gluing_") as tmpd:
        tmp = pathlib.Path(tmpd)
        (tmp / "data/bdm").mkdir(parents=True)
        (tmp / "data/r45extreme").mkdir(parents=True)

        for rel in [
            "bdm/r45_24.g6", "bdm/r46_35some.g6", "bdm/r55_42some.g6",
            "r45extreme/r4523.101.g6", "r45extreme/r4523.102.g6",
            "r45extreme/r4523.121.g6", "r45extreme/r4523.122.g6",
            "r45extreme/r4522.88.g6", "r45extreme/r4522.89.g6",
        ]:
            src = ROOT / "data" / (rel + ".gz")
            if not src.exists():
                src = ROOT / "data" / rel
            dst = tmp / "data" / rel
            if src.suffix == ".gz":
                with gzip.open(src, "rb") as fin, open(dst, "wb") as fout:
                    shutil.copyfileobj(fin, fout)
            else:
                shutil.copy2(src, dst)

        specs = [
            ("G1 (R46-G4+E130)", "verify_gluing_r46_g4.cpp"),
            ("G2 (R46-G3)", "verify_gluing_r46_g3.cpp"),
            ("G4 (R55-E127-ET0)", "verify_gluing_r55_e127_et0.cpp"),
            ("G5 (R55-N23-E121)", "verify_gluing_r55_n23_e121.cpp"),
        ]
        def last_pass_line(stdout_text: str, tag: str) -> str:
            lines = [ln for ln in stdout_text.strip().splitlines() if ln.strip()]
            assert lines and "PASS" in lines[-1], f"{tag}: gluing program exited 0 without printing its PASS line"
            return lines[-1]

        def thr_lbl(w: int) -> str:
            return f"{w}t" if omp_flags else "1t, no OpenMP"

        bins = {}
        for label, src_name in specs:
            bin_p = tmp / src_name.replace(".cpp", "")
            subprocess.run([compiler, "-O3", "-std=c++17", "-UNDEBUG"] + omp_flags + [str(ROOT / "src" / src_name), "-o", str(bin_p)], check=True)
            bins[label] = (src_name, bin_p)

        data_arg = str(tmp / "data")
        if workers >= 2:
            # Load-balanced: give heaviest G4 (R55-E127-ET0, 0 skipped pairs) 3/4 of the threads, G1/G2/G5 get the remaining threads.
            w_heavy = max(1, (workers * 3) // 4)
            w_other = max(1, workers - w_heavy)
            env_h = dict(os.environ, OMP_NUM_THREADS=str(w_heavy))
            env_o = dict(os.environ, OMP_NUM_THREADS=str(w_other))

            t_g4 = time.time()
            p_g4 = subprocess.Popen(
                [str(bins["G4 (R55-E127-ET0)"][1]), data_arg],
                env=env_h, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            )
            for label in ("G1 (R46-G4+E130)", "G2 (R46-G3)", "G5 (R55-N23-E121)"):
                t1 = time.time()
                src_name, bin_p = bins[label]
                proc = subprocess.run([str(bin_p), data_arg], env=env_o, check=True, capture_output=True, text=True)
                last_ln = last_pass_line(proc.stdout, label)
                print(f"  [PASS] {label:18s} ({thr_lbl(w_other)}): {last_ln} ({time.time()-t1:.2f}s)", flush=True)

            out_g4, err_g4 = p_g4.communicate()
            if p_g4.returncode != 0:
                raise RuntimeError(f"G4 (R55-E127-ET0) failed (rc={p_g4.returncode}):\n{err_g4}\n{out_g4}")
            last_ln = last_pass_line(out_g4, "G4 (R55-E127-ET0)")
            print(f"  [PASS] {'G4 (R55-E127-ET0)':18s} ({thr_lbl(w_heavy)}): {last_ln} ({time.time()-t_g4:.2f}s)", flush=True)
        else:
            env1 = dict(os.environ, OMP_NUM_THREADS="1")
            for label, _ in specs:
                t1 = time.time()
                src_name, bin_p = bins[label]
                proc = subprocess.run([str(bin_p), data_arg], env=env1, check=True, capture_output=True, text=True)
                last_ln = last_pass_line(proc.stdout, label)
                print(f"  [PASS] {label:18s} (1t): {last_ln} ({time.time()-t1:.2f}s)", flush=True)

    print(f"  [STAGE 2 DONE] All 5 gluing lemmas (G1-G5) certified in {time.time()-t0:.2f}s | largest process RSS {peak_rss_mib():.0f} MiB\n", flush=True)
    print("  G3 follows from G4: every order-24 graph with at least 128 edges belongs to the e >= 127 branch.", flush=True)
    return {"G4", "G3", "R55-E130", "R55-E128", "R55-E127-ET0", "R55-N23-E121"}


# ---------------------------------------------------------------------------
# Stage 3: From-Scratch Flag-Algebra Generation (ZERO .bin Caches!)
# ---------------------------------------------------------------------------
def build_flag_family(fspec: dict, workers: int, compiler: str, omp_flags: list):
    s, t, m = int(fspec["s"]), int(fspec["t"]), int(fspec["m"])
    basis = ev.load_json_any(str(ROOT / fspec["basis_path"]))
    if m == 8:
        fam = ffs.build_family_from_scratch_cpp(
            s, t, m, basis, ROOT / "src/build_m8_flag_engine.cpp",
            workers=workers, compiler=compiler, omp_flags=omp_flags,
        )
    else:
        fam = ffs.build_family_from_scratch(s, t, m, basis, workers=workers, build_locs=bool(fspec.get("build_locs", True)))
    coup, extra = ffs.compute_all_couplings_exact(fam)
    return fam, coup, extra


def stage3_build_ancestor_flag_families(mf: dict, workers: int, compiler: str, omp_flags: list) -> dict:
    t0 = time.time()
    print("=" * 84)
    print("[STAGE 3] From-Scratch Flag-Algebra Generation (m=6, m=7, & R(4,6) m=8; ZERO .bin)")
    print("=" * 84, flush=True)
    fams = {}
    for fspec in mf["flag_families"]:
        s, t, m = int(fspec["s"]), int(fspec["t"]), int(fspec["m"])
        if (s, t, m) == (6, 6, 8):
            continue  # Built fresh right before Stage 5b after freeing ancestor families (keeps peak RAM < 4 GiB!)
        t1 = time.time()
        fam, coup, extra = build_flag_family(fspec, workers, compiler, omp_flags)
        fams[(s, t, m)] = (fam, coup, extra)
        print(f"  [PASS] R({s},{t}) m={m}: |G_{m}|={len(fam['gq'][m]):,}, "
              f"{len(fam['blocks'])} std + {len(fam['locs'])} loc blocks built from scratch ({time.time()-t1:.2f}s)", flush=True)
    print(f"  [STAGE 3 DONE] {len(fams)} ancestor families built in {time.time()-t0:.2f}s | largest process RSS {peak_rss_mib():.0f} MiB\n", flush=True)
    return fams


# ---------------------------------------------------------------------------
# Stage 4: Topological Wave-by-Wave Ancestor LP & SDP Verification
# ---------------------------------------------------------------------------
_LP_CTX = None


def _lp_worker(rec):
    ctx = _LP_CTX
    if "template" in rec:
        return pla.verify_lp_template_group(
            rec,
            ctx["R_up"], ctx["verified_eb"], ctx["verified_hulls"],
            ctx["raw_clouds"], ctx["am25_ext_clouds"], ctx["am25_mid_ranges"],
            ctx["verified_gluing"], allow_mid_range_self=ctx["allow_mid_range_self"],
        )
    st = tuple(rec["st"])
    n = int(rec["n"])
    res = pla.verify_lp_cert_primal_and_dual(
        rec["cert"], st, n,
        ctx["R_up"], ctx["verified_eb"], ctx["verified_hulls"],
        ctx["raw_clouds"], ctx["am25_ext_clouds"], ctx["am25_mid_ranges"],
        ctx["verified_gluing"], allow_mid_range_self=ctx["allow_mid_range_self"],
    )
    return [(st, n, res["facet"], rec.get("id", ""))]


def upd_eb(eb: dict, s: int, t: int, n: int, lo: Optional[int] = None, hi: Optional[int] = None):
    eb.setdefault((s, t), {})
    ol, oh = spb.get_eb_verified(eb, s, t, n)
    nl = max(ol, lo) if lo is not None else ol
    nh = min(oh, hi) if hi is not None else oh
    c2 = comb(n, 2)
    if s == t:
        nl = max(nl, c2 - nh)
        nh = min(nh, c2 - nl)
        assert nl <= nh, f"Contradictory e_bounds for R({s},{t},{n}): [{nl}, {nh}]!"
        eb[(s, t)][n] = (nl, nh)
    else:
        assert nl <= nh, f"Contradictory e_bounds for R({s},{t},{n}): [{nl}, {nh}]!"
        eb[(s, t)][n] = (nl, nh)
        eb.setdefault((t, s), {})
        eb[(t, s)][n] = (c2 - nh, c2 - nl)


def run_lp_bundle(bundle_path: pathlib.Path, ctx: dict, allow_mid: bool, workers: int) -> int:
    global _LP_CTX
    recs = []
    with gzip.open(bundle_path, "rt", encoding="utf-8") as f:
        for ln in f:
            if ln.strip():
                recs.append(json.loads(ln))
    if not recs:
        return 0
    _LP_CTX = dict(ctx, allow_mid_range_self=allow_mid)
    if workers > 1 and len(recs) > 1 and "fork" in mp.get_all_start_methods():
        mctx = mp.get_context("fork")
        with ProcessPoolExecutor(max_workers=min(workers, len(recs)), mp_context=mctx) as ex:
            nested = list(ex.map(_lp_worker, recs))
    else:
        nested = [_lp_worker(r) for r in recs]
    _LP_CTX = None
    results = [item for sub in nested for item in sub]

    vh = ctx["verified_hulls"]
    eb = ctx["verified_eb"]
    for st, n, (a, b, cv, rhs), _ in results:
        if allow_mid and st == (4, 5):
            vh.setdefault(((4, 5), n, "mid"), set()).add((a, b, cv, rhs))
            ext_pts = [pt for pts in ctx["am25_ext_by_n"][n].values() for pt in pts]
            ext_mx = max(a * e + b * t3 + cv * t0 for e, t3, t0 in ext_pts)
            vh.setdefault(((4, 5), n), set()).add((a, b, cv, max(rhs, ext_mx)))
        else:
            vh.setdefault((st, n), set()).add((a, b, cv, rhs))
            if (b, cv) == (0, 0):
                if a == 1:
                    upd_eb(eb, st[0], st[1], n, hi=rhs)
                elif a == -1:
                    upd_eb(eb, st[0], st[1], n, lo=-rhs)
    return len(results)


def build_r36_4v5v_rows_from_scratch(gq_7, n: int, cut_path: pathlib.Path):
    lut4, _, _, _, ce4 = rca.build_canon_lut(4)
    lut5, _, _, _, ce5 = rca.build_canon_lut(5)
    nm = len(gq_7); m = 7
    pairs4 = [(i, j) for j in range(1, 4) for i in range(j)]
    pairs5 = [(i, j) for j in range(1, 5) for i in range(j)]
    e_red = [H["num_edges"] for H in gq_7]
    c_npp = [0] * nm
    cnt4 = [{} for _ in range(nm)]
    cnt5 = [{} for _ in range(nm)]
    for h, H in enumerate(gq_7):
        masks = H["mask"]; d4 = cnt4[h]; d5 = cnt5[h]; sc = 0
        for u in range(m):
            mu = masks[u]
            for v in range(u + 1, m):
                if not ((mu >> v) & 1):
                    continue
                nb = [w for w in range(m) if w != u and w != v and ((mu >> w) & 1) and ((masks[v] >> w) & 1)]
                sc += len(nb)
                if len(nb) >= 4:
                    for sub in combinations(nb, 4):
                        raw = 0
                        for bi, (i, j) in enumerate(pairs4):
                            if (masks[sub[j]] >> sub[i]) & 1:
                                raw |= (1 << bi)
                        ck = lut4[raw]; d4[ck] = d4.get(ck, 0) + 1
                if len(nb) >= 5:
                    for sub in combinations(nb, 5):
                        raw = 0
                        for bi, (i, j) in enumerate(pairs5):
                            if (masks[sub[j]] >> sub[i]) & 1:
                                raw |= (1 << bi)
                        ck = lut5[raw]; d5[ck] = d5.get(ck, 0) + 1
        c_npp[h] = sc

    sc2 = Fraction(comb(n, 2), comb(m, 2))
    sc3 = Fraction(comb(n, 3), comb(m, 3))
    sc6 = Fraction(comb(n, 6), comb(m, 6))
    sc7 = Fraction(comb(n, 7), comb(m, 7))
    data = json.loads(cut_path.read_text(encoding="utf-8"))
    rows = []; seen = set()
    for dv in data["dumps"].values():
        for cl in dv.values():
            if not isinstance(cl, list):
                continue
            for cut in cl:
                rhs = int(cut["rhs"]); a_c = 0; a4 = {}; a5 = {}; sig = [rhs]
                for t in cut["terms"]:
                    tp = t["type"]; cf = int(t["coeff"])
                    if tp == "4v": ck = ce4(t["edges"]); a4[ck] = a4.get(ck, 0) + cf; sig.append(("4v", int(t["id"]), cf))
                    elif tp == "5v": ck = ce5(t["edges"]); a5[ck] = a5.get(ck, 0) + cf; sig.append(("5v", int(t["id"]), cf))
                    elif tp == "meta": a_c += cf; sig.append(("c", cf))
                ts = tuple(sig)
                if ts in seen:
                    continue
                seen.add(ts)
                rd = {}
                for h in range(nm):
                    val = Fraction(a_c * c_npp[h]) * sc3 - Fraction(rhs * e_red[h]) * sc2
                    if a4:
                        s4 = sum(cf * cnt4[h].get(ck, 0) for ck, cf in a4.items())
                        if s4: val += s4 * sc6
                    if a5:
                        s5 = sum(cf * cnt5[h].get(ck, 0) for ck, cf in a5.items())
                        if s5: val += s5 * sc7
                    if val != 0:
                        rd[h] = val
                if rd:
                    rows.append(rd)
    assert len(rows) == 44
    return rows


def run_compact_sdp_file(sdp_path: pathlib.Path, fams: dict, ctx: dict, workers: int, nbhd_tab: Optional[dict] = None):
    cdoc = ev.load_json_any(str(sdp_path))
    meta = cdoc["meta"]
    assert all(ev._is_index(meta[k], 10**6) for k in ("s", "t", "m", "n")), f"{sdp_path.name}: s, t, m, n must be non-negative integers"
    s, t, m, n = meta["s"], meta["t"], meta["m"], meta["n"]
    fam, coup, extra = fams[(s, t, m)]
    has_cut = any(e["tag"][0] == "r36_4v5v_cut" for e in cdoc["active_le"])
    r36_rows = build_r36_4v5v_rows_from_scratch(fam["gq"][7], n, ROOT / "cuts/r36_4v5v_cuts.json") if has_cut else None
    res = spb.verify_compact_sdp_from_scratch(
        cdoc, fam, coup, extra,
        ctx["R_up"], ctx["verified_eb"], ctx["verified_hulls"],
        ctx["raw_by_e"], ctx["raw_clouds"],
        ctx["am25_ext_by_n"], ctx["am25_ext_clouds"], ctx["am25_mid_ranges"],
        workers=workers, r36_4v5v_rows=r36_rows, nbhd_tab=nbhd_tab,
    )
    assert res["pass"] and res["max_mu"] == 0
    mode = meta["mode"]
    if mode == "sdp_infeasible":
        if meta.get("e_lb_hyp") is not None:
            assert ev._is_index(meta["e_lb_hyp"], 10**9)
            upd_eb(ctx["verified_eb"], s, t, n, hi=meta["e_lb_hyp"] - 1)
        else:
            ctx["R_up"][(s, t)] = ctx["R_up"][(t, s)] = min(ctx["R_up"].get((s, t), 9999), n)
    else:
        sense = meta["sense"]
        ebnd = int(math.ceil(res["exact_bound"])) if sense == "min" else int(math.floor(res["exact_bound"]))
        if sense == "min":
            upd_eb(ctx["verified_eb"], s, t, n, lo=ebnd)
        else:
            upd_eb(ctx["verified_eb"], s, t, n, hi=ebnd)
    return meta["source_file"], res


def _assert_full_sdp_cert_hygiene(cert: dict, nm: int, nvars: int, n_eq: int, what: str):
    """Structural checks a FULL SDP certificate must pass before any number in it is used."""
    for key in ("A_ge", "b_ge", "y_ge"):
        assert not cert.get(key), f"{what}: unsupported '{key}' section"
    assert ev._is_index(cert["n_vars"], 10**9) and cert["n_vars"] == nvars and len(cert["lb"]) == nvars and len(cert["ub"]) == nvars, f"{what}: variable count mismatch"
    n_le = len(cert["b_le"])
    assert len(cert["b_eq"]) == n_eq == len(cert["y_eq"]) and len(cert["y_le"]) == n_le, f"{what}: row count mismatch"
    for mat, nr in (("A_eq", n_eq), ("A_le", n_le)):
        for r, c, _ in cert[mat]["triplets"]:
            assert ev._is_index(r, nr) and ev._is_index(c, nvars), f"{what}: {mat} index out of range ({r},{c})"
    names = [blk["name"] for blk in cert["sdp_blocks"]]
    assert len(set(names)) == len(names), f"{what}: duplicate SDP block names"
    for blk in cert["sdp_blocks"]:
        dim = blk["dim"]
        assert blk.get("F0") is None, f"{what}: block {blk['name']} carries a constant term F0"
        assert ev._is_index(dim, 10**6) and len(blk["Z"]) == dim, f"{what}: bad Z shape in {blk['name']}"
        is_full = all(len(row) == dim for row in blk["Z"])
        is_utri = all(len(row) == dim - i for i, row in enumerate(blk["Z"]))
        assert is_full or is_utri, f"{what}: malformed Z rows in {blk['name']}"
        for hs, rec in blk["F_vars"].items():
            assert ev.is_index_key(hs, nm), f"{what}: bad F_vars key {hs!r} in {blk['name']}"
            assert rec["dim"] == dim and rec.get("upper_only") is True, f"{what}: F_vars[{hs}] of {blk['name']} is not upper-triangular dim {dim}"
            for r, c, _ in rec["triplets"]:
                assert ev._is_index(r, dim) and ev._is_index(c, dim) and r <= c, f"{what}: F_vars[{hs}] index out of range in {blk['name']}"


def run_full_m6_sdp_bundle(bundle_path: pathlib.Path, fams: dict, ctx: dict, workers: int) -> int:
    recs = []
    with gzip.open(bundle_path, "rt", encoding="utf-8") as f:
        for ln in f:
            if ln.strip():
                recs.append(json.loads(ln))
    for rec in recs:
        assert all(ev._is_index(rec[k], 10**6) for k in ("s", "t", "n")) and rec["n"] >= 6, f"m=6 SDP {rec.get('id')}: bad (s,t,n)"
        s, t, n = rec["s"], rec["t"], rec["n"]
        cert = rec["cert"]
        fam, coup, extra = fams[(s, t, 6)]
        nvars, lbs, ubs, eq_rows, b_eq, slots = spb.build_sdp_skeleton(
            fam, coup, extra, n, ctx["R_up"], ctx["raw_by_e"], ctx["am25_ext_by_n"], ctx["am25_mid_ranges"],
            use_enh_lp=False, use_pw=False, use_v_bdm_by_e=False,
            use_v_hulls_plus=False, use_v_hulls_minus=False, pair_enh_keys=(),
            include_tri_plus=True, include_tri_minus=True,
        )
        nm = len(fam["gq"][6])
        _assert_full_sdp_cert_hygiene(cert, nm, nvars, len(b_eq), f"m=6 SDP {rec['id']}")
        assert cert["mode"] == "sdp_bound" and cert["sense"] in ("min", "max"), f"m=6 SDP {rec['id']}: unexpected mode/sense"
        assert [ev.parse_exact(v) for v in cert["lb"]] == lbs, f"m=6 SDP {rec['id']}: lb differs from skeleton"
        assert [ev.parse_exact(v) for v in cert["ub"]] == ubs, f"m=6 SDP {rec['id']}: ub differs from skeleton"
        c_exp = [Fraction(comb(n, 2) * H["num_edges"], comb(6, 2)) for H in fam["gq"][6]] + [Fraction(0)] * (nvars - nm)
        assert [ev.parse_exact(v) for v in cert["c"]] == c_exp, f"m=6 SDP {rec['id']}: objective is not edge count"
        c_eq = [{} for _ in range(len(b_eq))]
        for r, c, v in cert["A_eq"]["triplets"]:
            fv = ev.parse_exact(v)
            if fv != 0:
                c_eq[r][c] = c_eq[r].get(c, Fraction(0)) + fv
        assert c_eq == eq_rows and [ev.parse_exact(v) for v in cert["b_eq"]] == b_eq

        ds = slots["ds"]
        exp_le = []
        sc_nd, sc_T = Fraction(n), Fraction(comb(n, 3))
        st_nd, st_Tp, st_Tm = slots["st_nd"], slots["st_Tp"], slots["st_Tm"]
        for idx, d in enumerate(ds):
            lo_p, hi_p = spb.get_eb_verified(ctx["verified_eb"], s - 1, t, d)
            lo_m, hi_m = spb.get_eb_verified(ctx["verified_eb"], s, t - 1, n - 1 - d)
            exp_le.append({st_nd + idx: Fraction(lo_p) * sc_nd / sc_T, st_Tp + idx: Fraction(-1)})
            exp_le.append({st_Tp + idx: Fraction(1), st_nd + idx: Fraction(-hi_p) * sc_nd / sc_T})
            exp_le.append({st_nd + idx: Fraction(lo_m) * sc_nd / sc_T, st_Tm + idx: Fraction(-1)})
            exp_le.append({st_Tm + idx: Fraction(1), st_nd + idx: Fraction(-hi_m) * sc_nd / sc_T})
        for pkey in ("ep", "em", "tp", "tm"):
            if pkey not in slots["pairs"]:
                continue
            pi = slots["pairs"][pkey]
            sub_s, sub_t = pi["sub_st"]
            for idx, c in enumerate(pi["cs"]):
                lo, hi = spb.get_eb_verified(ctx["verified_eb"], sub_s, sub_t, c)
                exp_le.append({pi["st_m"] + idx: Fraction(lo) * pi["sc_m"] / pi["sc_u"], pi["st_u"] + idx: Fraction(-1)})
                exp_le.append({pi["st_u"] + idx: Fraction(1), pi["st_m"] + idx: Fraction(-hi) * pi["sc_m"] / pi["sc_u"]})
        exp_le = [{k: v for k, v in rd.items() if v != 0} for rd in exp_le]
        c_le = [{} for _ in range(len(cert["b_le"]))]
        for r, c, v in cert["A_le"]["triplets"]:
            fv = ev.parse_exact(v)
            if fv != 0:
                c_le[r][c] = c_le[r].get(c, Fraction(0)) + fv
        assert c_le == exp_le and all(ev.parse_exact(v) == 0 for v in cert["b_le"])

        nm = len(fam["gq"][6])
        for blk in cert["sdp_blocks"]:
            exp = ffs.build_std_F_exact(n, fam, blk["name"])
            got = [{} for _ in range(nm)]
            for hs, fobj in blk["F_vars"].items():
                d = {}
                for r, c, vs in fobj["triplets"]:
                    d[(r, c)] = d.get((r, c), Fraction(0)) + ev.parse_exact(vs)
                got[int(hs)] = {k: v for k, v in d.items() if v != 0}
            assert got == exp

        res = ev.verify_sdp_cert_full(cert, workers=workers)
        assert res["pass"] and res["max_mu"] == 0
        sense = cert["sense"]
        ebnd = int(math.ceil(res["exact_bound"])) if sense == "min" else int(math.floor(res["exact_bound"]))
        if sense == "min":
            upd_eb(ctx["verified_eb"], s, t, n, lo=ebnd)
        else:
            upd_eb(ctx["verified_eb"], s, t, n, hi=ebnd)
    return len(recs)


# ---------------------------------------------------------------------------
# Stage 5a: Theorem 1 — Complete Entry-for-Entry Verification of R(5,6) <= 81
# ---------------------------------------------------------------------------
def _verify_nbhd_block_pure(blk, got, fam, nbhd_tab, n, R_up, e_bounds):
    s, t, m = fam["s"], fam["t"], fam["m"]
    nm = len(fam["gq"][m])
    meta = blk["nbhd_meta"]
    kind = meta["kind"]
    expected = [{} for _ in range(nm)]
    if kind == "k3_lin":
        is_red = bool(meta["is_red"])
        c_max = int(meta["c_max"])
        exp_cmax = min(n - 3, R_up[(s - 3, t)] - 1) if is_red else min(n - 3, R_up[(s, t - 3)] - 1)
        assert c_max == exp_cmax and blk["dim"] == 8
        C_arr, T_arr = nbhd_tab[("k3", is_red)]
        sc = [Fraction(comb(n, q), comb(m, q)) / comb(n, 6) for q in (4, 5, 6)]
        for h in range(nm):
            dh = {}
            for a in range(8):
                for b in range(a, 8):
                    val = sum((c_max * C_arr[h][qi][a][b] - T_arr[h][qi][a][b]) * sc[qi] for qi in range(3))
                    if val != 0:
                        dh[(a, b)] = val
            expected[h] = dh
    elif kind == "k2_weighted":
        er = int(meta["edge_req"]); tp = int(meta["target_pat"])
        sub_s, sub_t = map(int, meta["sub_st"])
        c_max = int(meta["c_max"])
        assert ((er, tp) == (1, 3) and (sub_s, sub_t) == (s - 2, t)) or \
               ((er, tp) == (0, 0) and (sub_s, sub_t) == (s, t - 2))
        assert c_max == min(n - 2, R_up[(sub_s, sub_t)] - 1) and blk["dim"] == 4
        lin_b = ev.parse_exact(meta["lin_b"]); lin_a = ev.parse_exact(meta["lin_a"])
        quad_c2 = ev.parse_exact(meta["quad_c2"]); sign_e = ev.parse_exact(meta["sign_e"])
        for c in range(c_max + 1):
            elo, ehi = spb.get_eb_verified(e_bounds, sub_s, sub_t, c)
            for e_test in (elo, ehi):
                assert lin_b + lin_a * c + quad_c2 * comb(c, 2) + sign_e * e_test >= 0
        B_arr, A_arr, Q_arr, E_arr = nbhd_tab[("k2", er, tp)]
        sc = [Fraction(comb(n, q), comb(m, q)) / comb(n, 6) for q in (3, 4, 5, 6)]
        for h in range(nm):
            dh = {}
            for a in range(4):
                for b in range(a, 4):
                    val = Fraction(0)
                    for qi in range(4):
                        term = (lin_b * B_arr[h][qi][a][b] + lin_a * A_arr[h][qi][a][b] +
                                quad_c2 * Q_arr[h][qi][a][b] + sign_e * E_arr[h][qi][a][b])
                        if term != 0:
                            val += term * sc[qi]
                    if val != 0:
                        dh[(a, b)] = val
            expected[h] = dh
    else:
        raise AssertionError(f"Unknown localized common-neighborhood kind: {kind}")
    assert got == expected, f"Localized common-nbhd block {blk['name']} F_vars MISMATCH!"


def verify_theorem1_r56_81(
    cert_path: pathlib.Path,
    fams: dict,
    ctx: dict,
    nbhd_tab: dict,
    workers: int,
    transcript_dir: Optional[pathlib.Path] = None,
) -> dict:
    t0 = time.time()
    print("\n" + "=" * 84)
    print("[STAGE 5a — THEOREM 1] Complete Entry-for-Entry Verification of R(5,6) <= 81")
    print("=" * 84, flush=True)
    cert = ev.load_json_any(str(cert_path))
    assert cert["mode"] == "sdp_infeasible"
    fam, coup, extra = fams[(5, 6, 7)]
    nm = len(fam["gq"][7])
    n = 81

    # Strict zero-circularity guard: delete ALL (5,6) and (6,5) entries before building primal!
    R_chk = {k: v for k, v in ctx["R_up"].items() if k not in ((5, 6), (6, 5))}
    eb_chk = {k: dict(v) for k, v in ctx["verified_eb"].items() if k not in ((5, 6), (6, 5))}
    vh_chk = {k: v for k, v in ctx["verified_hulls"].items() if k[0] not in ((5, 6), (6, 5))}

    nvars, lbs, ubs, eq_rows, b_eq, slots = spb.build_sdp_skeleton(
        fam, coup, extra, n, R_chk, ctx["raw_by_e"], ctx["am25_ext_by_n"], ctx["am25_mid_ranges"],
        use_enh_lp=True, use_pw=False, use_v_bdm_by_e=True,
        use_v_hulls_plus=True, use_v_hulls_minus=True,
        pair_enh_keys=("ep", "em", "mpr", "mpb"),
        include_tri_plus=True, include_tri_minus=True,
    )
    assert cert["n_vars"] == nvars == 1722
    _assert_full_sdp_cert_hygiene(cert, nm, nvars, len(b_eq), "Theorem 1 R(5,6)<=81")
    assert [ev.parse_exact(v) for v in cert["lb"]] == lbs
    assert [ev.parse_exact(v) for v in cert["ub"]] == ubs
    assert [ev.parse_exact(v) for v in cert["b_eq"]] == b_eq
    c_eq = [{} for _ in range(len(b_eq))]
    for r, c, v in cert["A_eq"]["triplets"]:
        fv = ev.parse_exact(v)
        if fv != 0:
            c_eq[r][c] = c_eq[r].get(c, Fraction(0)) + fv
    assert c_eq == eq_rows, "Theorem 1 R(5,6)<=81 A_eq MISMATCH!"

    from counting_rows import check as count_rows
    count_rows(ROOT, 5, 6, n, c_eq, b_eq, lbs, ubs, R_chk, names=cert["var_names"])

    cut_rows = build_r36_4v5v_rows_from_scratch(fam["gq"][7], n, ROOT / "cuts/r36_4v5v_cuts.json")
    n_tot_le = len(cert["b_le"])
    n_base_le = n_tot_le - len(cut_rows)
    c_le = [{} for _ in range(n_tot_le)]
    for r, c, v in cert["A_le"]["triplets"]:
        fv = ev.parse_exact(v)
        if fv != 0:
            c_le[r][c] = c_le[r].get(c, Fraction(0)) + fv
    c_ble = [ev.parse_exact(v) for v in cert["b_le"]]
    assert all(b == 0 for b in c_ble)

    for idx, exp_r in enumerate(cut_rows):
        got_r = c_le[n_base_le + idx]
        assert set(got_r.keys()) == set(exp_r.keys())
        k0 = next(iter(exp_r))
        alpha = got_r[k0] / exp_r[k0]
        assert alpha > 0
        for k, v in exp_r.items():
            assert got_r[k] == alpha * v

    y_eq = [ev.parse_exact(v) for v in cert["y_eq"]]
    y_le = [ev.parse_exact(v) for v in cert["y_le"]]
    h_meta = ev.load_json_any(str(ROOT / "certs/headline/r56_n81_active_tags.json.gz"))
    tag_by_row = {int(ent["row"]): ent["tag"] for ent in h_meta["active_base_tags"]}
    n_act_base = 0
    for i in range(n_base_le):
        if y_le[i] > 0:
            assert i in tag_by_row
            rd_exp, bv_exp = spb.build_verified_active_le_row(
                tag_by_row[i], fam, n, slots, R_chk, eb_chk, vh_chk,
                ctx["raw_clouds"], ctx["am25_ext_clouds"], ctx["am25_mid_ranges"],
                e_lb_hyp=None,
            )
            assert c_le[i] == rd_exp and c_ble[i] == bv_exp
            n_act_base += 1
    print(f"  [PASS] Primal linear constraints: {len(b_eq)} A_eq + {n_act_base} active base A_le + 44 R(3,6) cuts EXACT match!", flush=True)

    ds = slots["ds"]
    emin_p = [spb.get_eb_verified(eb_chk, 4, 6, d)[0] for d in ds]
    emax_p = [spb.get_eb_verified(eb_chk, 4, 6, d)[1] for d in ds]
    emin_m = [spb.get_eb_verified(eb_chk, 5, 5, n - 1 - d)[0] for d in ds]
    emax_m = [spb.get_eb_verified(eb_chk, 5, 5, n - 1 - d)[1] for d in ds]
    qpolys = h_meta["quad_polys"]

    n_std = n_loc = n_nbhd = 0
    for blk in cert["sdp_blocks"]:
        bn = blk["name"]
        assert blk.get("F0") is None
        got = [{} for _ in range(nm)]
        for hs, rec in blk["F_vars"].items():
            assert rec["dim"] == blk["dim"] and rec.get("upper_only", False)
            d = {}
            for r, c, vs in rec["triplets"]:
                d[(r, c)] = d.get((r, c), Fraction(0)) + ev.parse_exact(vs)
            got[int(hs)] = {k: v for k, v in d.items() if v != 0}
        if bn in fam["blocks"]:
            assert got == ffs.build_std_F_exact(n, fam, bn)
            n_std += 1
        elif "nbhd_meta" in blk:
            _verify_nbhd_block_pure(blk, got, fam, nbhd_tab, n, R_chk, eb_chk)
            n_nbhd += 1
        else:
            qp = tuple(ev.parse_exact(x) for x in qpolys[bn]) if bn in qpolys else None
            loc, c0, wf = ffs.loc_block_weights(bn, fam, n, R_chk, ds, emin_p, emax_p, emin_m, emax_m, quad_poly=qp)
            assert got == ffs.build_loc_F_exact(n, fam, loc, c0, wf)
            n_loc += 1
    print(f"  [PASS] Primal SDP blocks: ALL {n_std+n_loc+n_nbhd} ({n_std} std + {n_loc} loc + {n_nbhd} common-nbhd) F_vars EXACT match!", flush=True)

    res = ev.verify_sdp_cert_full(cert, workers=workers)
    assert res["pass"] and res["max_mu"] == 0 and res["gap"] > 0

    if transcript_dir is not None:
        # Compute exact sdp_sum = sum_b <Z_b, F_{b,j}> and write RAMSEY_DUAL_V1 + check via check_dual.py!
        sdp_sum = [Fraction(0)] * nvars
        z_named = []
        for blk in cert["sdp_blocks"]:
            Z = ev.parse_Z_matrix_exact(blk["Z"])
            z_named.append((blk["name"], blk["Z"]))
            for hs, rec in blk["F_vars"].items():
                h = int(hs)
                acc = Fraction(0)
                for r, c, vs in rec["triplets"]:
                    fv = ev.parse_exact(vs)
                    acc += (Z[r][c] * fv) if r == c else (2 * Z[r][c] * fv)
                if acc != 0:
                    sdp_sum[h] += acc
        transcript81 = transcript_dir / "r56_n81.dual"
        exp_inf = ev.write_ramsey_dual_v1(
            str(transcript81), "R_5_6_le_81", lbs, ubs, c_eq, b_eq, y_eq,
            c_le, c_ble, y_le, sdp_sum, z_named, workers=workers,
        )
        cd = check_dual.verify_dual_file(str(transcript81))
        assert cd["gap"] == res["gap"]
        print(f"  [TRANSCRIPT VERIFIED] {transcript81.name} ({transcript81.stat().st_size/1e3:.1f} KB, "
              f"{exp_inf['n_dd']} int-DD + {exp_inf['n_ldlt']} LDLT) verified by check_dual.py!", flush=True)

    ctx["R_up"][(5, 6)] = ctx["R_up"][(6, 5)] = min(ctx["R_up"].get((5, 6), 9999), 81)
    print(f"  [THEOREM 1 CERTIFIED] R(5,6) <= 81 | {res['n_blocks']} PSD blocks | max_mu = 0 | "
          f"exact Farkas gap = +{float(res['gap']):.6e} "
          f"({time.time()-t0:.2f}s | largest process RSS {peak_rss_mib():.0f} MiB)\n", flush=True)
    return res


EXPECTED_THEOREM_ID = "THM_R56_LE_81_AND_R66_LE_144"
EXPECTED_THEOREMS = ("R(5,6) <= 81", "R(6,6) <= 144")


def main():
    parser = argparse.ArgumentParser(description="Self-contained external-referee verifier for R(5,6) <= 81 and R(6,6) <= 144.")
    parser.add_argument("--workers", type=int, default=os.cpu_count() or 4,
                        help="Parallel worker processes / OpenMP threads (default: all CPU threads).")
    parser.add_argument("--list-stages", action="store_true",
                        help="Print human-readable summary of axioms, stages, and verification waves, then exit.")
    parser.add_argument("--export-transcripts", type=str, default=None,
                        help="Optional directory to write exact-rational RAMSEY_DUAL_V1 files for check_dual.py.")
    args = parser.parse_args()

    manifest_path = ROOT / "MANIFEST.json"
    if args.list_stages:
        list_stages(manifest_path)
        return

    workers = max(1, args.workers)
    transcript_dir = pathlib.Path(args.export_transcripts) if args.export_transcripts else None
    if transcript_dir is not None:
        transcript_dir.mkdir(parents=True, exist_ok=True)
    t_all = time.time()

    mf = stage0_manifest(manifest_path)
    # Hard-wire both headline theorems in code: MANIFEST.json cannot substitute weaker statements or omit headlines.
    theorem_id = mf.get("theorem_id")
    assert theorem_id == EXPECTED_THEOREM_ID, f"Unexpected theorem_id {theorem_id!r} (expected {EXPECTED_THEOREM_ID!r})"
    stmt = mf.get("theorem_statement", "")
    assert all(th in stmt for th in EXPECTED_THEOREMS), (
        f"MANIFEST theorem_statement {stmt!r} does not state both {EXPECTED_THEOREMS}"
    )
    proved = set()

    compiler, omp_flags = detect_cpp_toolchain()
    print(f"Theorems: {stmt}")
    print(f"Python: {sys.version.split()[0]} (stdlib ONLY!) | C++17: {pathlib.Path(compiler).name} | Workers: {workers}\n", flush=True)

    ctx = stage1_raw_catalogs_and_cuts(workers, compiler, omp_flags)
    ctx["verified_gluing"] = stage2_gluing_lemmas(workers, compiler, omp_flags)
    ctx["verified_hulls"] = {}
    fams = stage3_build_ancestor_flag_families(mf, workers, compiler, omp_flags)

    # Precompute direct explicit tuple tables for m=7 R(5,6) common-neighborhood blocks (used in Theorem 1 + 8 loc SDPs)
    gq7_56 = fams[(5, 6, 7)][0]["gq"][7]
    nbhd_tab_56 = {
        ("k3", True): ffs.precompute_nbhd_k3_direct_pure(gq7_56, 7, True),
        ("k3", False): ffs.precompute_nbhd_k3_direct_pure(gq7_56, 7, False),
        ("k2", 1, 3): ffs.precompute_nbhd_k2_direct_pure(gq7_56, 7, 1, 3),
        ("k2", 0, 0): ffs.precompute_nbhd_k2_direct_pure(gq7_56, 7, 0, 0),
    }

    print("=" * 84)
    print("[STAGE 4] Strict Topological Ancestor DAG Verification (LP + m=6/m=7/m=8 SDP)")
    print("=" * 84, flush=True)
    t4 = time.time()
    tot_lp = 0
    tot_sdp = 0
    thm1_res = None
    thm2_res = None

    for wave in mf["verification_waves"]:
        tw = time.time()
        wtype = wave["type"]
        wname = wave["name"]
        if wtype == "lp_bundle":
            cnt = run_lp_bundle(ROOT / wave["path"], ctx, bool(wave.get("allow_mid", False)), workers)
            tot_lp += cnt
            print(f"  [PASS] {wname}: {cnt:,} LP certs (primal+dual) ({time.time()-tw:.2f}s)", flush=True)
        elif wtype == "m6_sdp_bundle":
            cnt = run_full_m6_sdp_bundle(ROOT / wave["path"], fams, ctx, workers)
            tot_sdp += cnt
            print(f"  [PASS] {wname}: {cnt} m=6 SDPs from scratch (mu=0) ({time.time()-tw:.2f}s)", flush=True)
        elif wtype == "compact_sdp_list":
            cnt = 0
            for rel_p in wave["paths"]:
                run_compact_sdp_file(ROOT / rel_p, fams, ctx, workers, nbhd_tab=nbhd_tab_56)
                cnt += 1
                tot_sdp += 1
            print(f"  [PASS] {wname}: {cnt} compact SDPs from scratch (mu=0) ({time.time()-tw:.2f}s)", flush=True)
        elif wtype == "theorem1_r56_81":
            thm1_res = verify_theorem1_r56_81(ROOT / wave["path"], fams, ctx, nbhd_tab_56, workers, transcript_dir=transcript_dir)
            proved.add("THM_R56_LE_81")
            tot_sdp += 1
        elif wtype == "theorem2_r66_144":
            # Real extremal sanity check on ALL certified Benson hulls before Stage 5b!
            h46_35 = ctx["verified_hulls"].get(((4, 6), 35), set())
            for e, t3, t0_ in ctx["r46_35_pts"]:
                for a, b, cv, rhs in h46_35:
                    assert a * e + b * t3 + cv * t0_ <= rhs
            h55_42 = ctx["verified_hulls"].get(((5, 5), 42), set())
            for e, t3, t0_ in ctx["r55_42_pts"]:
                for a, b, cv, rhs in h55_42:
                    assert a * e + b * t3 + cv * t0_ <= rhs
            print(f"  [PASS] Extremal graph hull check: 37 R(4,6,35) x {len(h46_35)} facets & "
                  f"328 R(5,5,42) x {len(h55_42)} facets -> 0 violations!", flush=True)

            # Free ancestor flag families to guarantee < 4 GiB peak RAM for m=8 R(6,6) <= 144!
            fams.clear()
            nbhd_tab_56.clear()
            gc.collect()

            print("\n" + "=" * 84)
            print("[STAGE 5b — THEOREM 2] From-Scratch m=8 Complement-Orbit Proof of R(6,6) <= 144")
            print("=" * 84, flush=True)
            t_b66 = time.time()
            fspec66 = next(fs for fs in mf["flag_families"] if (int(fs["s"]), int(fs["t"]), int(fs["m"])) == (6, 6, 8))
            fam66, coup66, extra66 = build_flag_family(fspec66, workers, compiler, omp_flags)
            print(f"  [PASS] R(6,6) m=8 built from scratch: |G_8|={len(fam66['gq'][8]):,} "
                  f"(6,090 complement orbits explicitly permutation-witnessed), "
                  f"{len(fam66['blocks'])} std + {len(fam66['locs'])} loc blocks ({time.time()-t_b66:.2f}s | largest process RSS {peak_rss_mib():.0f} MiB)", flush=True)

            t_s5b = time.time()
            transcript144 = (transcript_dir / "r66_n144.dual") if transcript_dir is not None else None
            thm2_res = r66a.verify_r66_144_from_scratch(
                ROOT / wave["path"], fam66, coup66, extra66,
                ctx["R_up"], ctx["verified_eb"], ctx["verified_hulls"], ctx["raw_clouds"],
                ROOT / "cuts", ctx["paley_101"][1], workers=workers, transcript_path=transcript144,
            )
            assert thm2_res["pass"] and thm2_res["max_mu"] == 0 and thm2_res["gap"] > 0
            if transcript144 is not None:
                cd66 = check_dual.verify_dual_file(str(transcript144))
                assert cd66["gap"] == thm2_res["gap"]
                li = thm2_res["transcript_export"]
                print(f"  [TRANSCRIPT VERIFIED] {transcript144.name} ({transcript144.stat().st_size/1e6:.2f} MB, "
                      f"{li['n_dd']} int-DD + {li['n_ldlt']} LDLT) verified by check_dual.py!", flush=True)
            print(f"  [PASS] Paley(101) real-graph sanity: {thm2_res['paley101_stats']}", flush=True)
            print(f"  [PASS] 233 PSD blocks across 8 families: {thm2_res['family_counts']}", flush=True)
            print(f"  [THEOREM 2 CERTIFIED] R(6,6) <= 144 | {thm2_res['n_blocks']} PSD blocks | max_mu = 0 | "
                  f"exact Farkas gap = {thm2_res['gap'].numerator}/{thm2_res['gap'].denominator} "
                  f"(+{float(thm2_res['gap']):.6e}) ({time.time()-t_s5b:.2f}s | largest process RSS {peak_rss_mib():.0f} MiB)\n", flush=True)
            proved.add("THM_R66_LE_144")
            tot_sdp += 1
        else:
            raise AssertionError(f"Unknown wave type: {wtype}")

    assert tot_lp == mf["counts"]["lp_certs"] and tot_sdp == mf["counts"]["sdp_certs"], "Incomplete certificate inventory"
    missing = {"THM_R56_LE_81", "THM_R66_LE_144"} - proved
    if missing:
        raise SystemExit(f"FAILED: headline certificate(s) not verified in this run: {sorted(missing)}")

    print("=" * 84)
    print("  END-TO-END VERIFICATION PASSED: R(5,6) <= 81 AND R(6,6) <= 144")
    print(f"  Theorem 1: R(5,6) <= 81  | exact Farkas gap = +{float(thm1_res['gap']):.6e} | max_mu = 0")
    print(f"  Theorem 2: R(6,6) <= 144 | exact Farkas gap = +{float(thm2_res['gap']):.6e} | max_mu = 0")
    print(f"  LP certs verified: {tot_lp:,} | SDP certs verified: {tot_sdp} (exact rational arithmetic, no PSD shift)")
    print("  These theorems hold modulo the external assumptions specified in proof.pdf and the technical supplement.")
    print(f"  Total wall time: {time.time()-t_all:.2f}s | Largest process RSS: {peak_rss_mib():.0f} MiB ({peak_rss_mib()/1024:.2f} GiB)")
    print("=" * 84, flush=True)


if __name__ == "__main__":
    main()
