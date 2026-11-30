#!/usr/bin/env python3
"""
Pure-Python Standard-Library 100% From-Scratch Finite-n Flag-Algebra Engine.

Zero external dependencies (stdlib only: fractions, itertools, math, concurrent.futures).
Zero precomputed .bin caches! Generates from first principles:
  1. ALL canonical unlabeled (K_s, I_t)-free graphs G_0 .. G_m (zero-hash exact canon!).
  2. Exact bijective isomorphism verification against any certificate's graph & flag ordering.
  3. Exact subgraph containment matrices C_q[j][h] for q = 0..m.
  4. Exact linear coupling vectors (deg_star, T_plus/minus, edge/U, tri/U_tri, mixed pairs,
     vertex 4v moments, pair 5v moments) in exact `Fraction`.
  5. Exact standard block overlap tables N_by_q (all finite-n r >= 1 overlap terms included!)
     and exact localized block overlap tables N_by_q & T_by_q (K1_lin, K1_quad, K2_lin, I2_lin).
  6. Direct explicit tuple enumeration (zero algebraic shortcuts!) for common-neighborhood localized blocks
     (nbhd_K3_lin, nbhd_I3_lin, nbhd_K2_e_*, nbhd_I2_e_*).
  7. Both:
       - Entry-for-entry exact Fraction F_vars verification (for full unmodified headline certs), AND
       - Direct exact Fraction inner-product contraction <Z_b, F_{b,h}> (for compact ancestor certs).
"""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import combinations, permutations
import math
from math import comb
from typing import Dict, List, Optional, Tuple

if not __debug__:  # pragma: no cover
    raise RuntimeError("This verifier relies on assert statements; do not run Python with -O / PYTHONOPTIMIZE.")


# ---------------------------------------------------------------------------
# 1. Exact Zero-Hash Canonicalizer for Small Graphs & Rooted Flags (n <= 8)
# ---------------------------------------------------------------------------
def canon_graph_code(mask: List[int], n: int) -> int:
    """Exact zero-hash canonical upper-triangle bitcode for n-vertex unlabeled graph (n <= 8)."""
    if n <= 1:
        return 0
    degs = [m.bit_count() for m in mask]
    cols = [(degs[v], tuple(sorted(degs[u] for u in range(n) if (mask[v] >> u) & 1))) for v in range(n)]
    cols = [(cols[v], tuple(sorted(cols[u] for u in range(n) if (mask[v] >> u) & 1))) for v in range(n)]
    groups = {}
    for v, c in enumerate(cols):
        groups.setdefault(c, []).append(v)
    og = [groups[c] for c in sorted(groups.keys())]

    def gen_perms(gi, cur):
        if gi == len(og):
            yield cur
            return
        g = og[gi]
        if len(g) == 1:
            yield from gen_perms(gi + 1, cur + g)
        else:
            for p in permutations(g):
                yield from gen_perms(gi + 1, cur + list(p))

    best = None
    for perm in gen_perms(0, []):
        code = 0
        bit = 0
        for j in range(1, n):
            mj = mask[perm[j]]
            for i in range(j):
                if (mj >> perm[i]) & 1:
                    code |= (1 << bit)
                bit += 1
        if best is None or code < best:
            best = code
    return best


def canon_flag_code(mask: List[int], ell: int, k: int) -> int:
    """Exact zero-hash canonical code for ell-vertex flag with roots FIXED at 0..k-1."""
    r = ell - k
    if r <= 1:
        code = 0
        bit = 0
        for j in range(1, ell):
            mj = mask[j]
            for i in range(j):
                if (mj >> i) & 1:
                    code |= (1 << bit)
                bit += 1
        return code
    roots_prefix = tuple(range(k))
    best = None
    for p in permutations(range(k, ell)):
        perm = roots_prefix + p
        code = 0
        bit = 0
        for j in range(1, ell):
            mj = mask[perm[j]]
            for i in range(j):
                if (mj >> perm[i]) & 1:
                    code |= (1 << bit)
                bit += 1
        if best is None or code < best:
            best = code
    return best


def code_to_mask(code: int, n: int) -> List[int]:
    mask = [0] * n
    bit = 0
    for j in range(1, n):
        for i in range(j):
            if (code >> bit) & 1:
                mask[i] |= (1 << j)
                mask[j] |= (1 << i)
            bit += 1
    return mask


def mask_to_ordered_code(mask: List[int], n: int) -> int:
    code = 0
    bit = 0
    for j in range(1, n):
        mj = mask[j]
        for i in range(j):
            if (mj >> i) & 1:
                code |= (1 << bit)
            bit += 1
    return code


def induced_submask(mask: List[int], verts: List[int]) -> List[int]:
    k = len(verts)
    out = [0] * k
    for a in range(k):
        ma = mask[verts[a]]
        for b in range(a + 1, k):
            if (ma >> verts[b]) & 1:
                out[a] |= (1 << b)
                out[b] |= (1 << a)
    return out


def has_clique_small(mask: List[int], n: int, k: int, is_comp: bool = False) -> bool:
    if k <= 0:
        return True
    if n < k:
        return False
    full = (1 << n) - 1
    adj = [(full ^ mask[v]) & ~(1 << v) for v in range(n)] if is_comp else mask

    def rec(cand: int, rem: int) -> bool:
        if rem == 0:
            return True
        if cand.bit_count() < rem:
            return False
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            if rec(cand & adj[v], rem - 1):
                return True
        return False

    return rec(full, k)


# ---------------------------------------------------------------------------
# 2. Parallel From-Scratch Generation of G_0 .. G_m(s, t)
# ---------------------------------------------------------------------------
def _expand_level_chunk(args):
    s, t, q, chunk = args
    full_prev = (1 << (q - 1)) - 1
    seen = set()
    for prev_mask in chunk:
        for sub in range(1 << (q - 1)):
            if s >= 2 and sub.bit_count() >= s - 1:
                def chk_k(cand, rem):
                    if rem == 0:
                        return True
                    if cand.bit_count() < rem:
                        return False
                    while cand:
                        lsb = cand & -cand
                        v = lsb.bit_length() - 1
                        cand ^= lsb
                        if chk_k(cand & prev_mask[v], rem - 1):
                            return True
                    return False
                if chk_k(sub, s - 1):
                    continue
            if t >= 2:
                cs = full_prev ^ sub
                if cs.bit_count() >= t - 1:
                    def chk_i(cand, rem):
                        if rem == 0:
                            return True
                        if cand.bit_count() < rem:
                            return False
                        while cand:
                            lsb = cand & -cand
                            v = lsb.bit_length() - 1
                            cand ^= lsb
                            if chk_i(cand & (full_prev ^ prev_mask[v] ^ (1 << v)), rem - 1):
                                return True
                        return False
                    if chk_i(cs, t - 1):
                        continue
            fm = [prev_mask[i] | (((sub >> i) & 1) << (q - 1)) for i in range(q - 1)] + [sub]
            seen.add(canon_graph_code(fm, q))
    return seen


def generate_ramsey_graphs(s: int, t: int, max_m: int, workers: int = 16):
    """Generate ALL canonical unlabeled (K_s, I_t)-free graphs on q = 0..max_m vertices from scratch."""
    gq = {0: [([], 0)], 1: [([0], 0)]}
    for q in range(2, max_m + 1):
        prev = [m for m, _ in gq[q - 1]]
        if len(prev) < 40 or workers <= 1:
            keys = _expand_level_chunk((s, t, q, prev))
        else:
            step = max(1, (len(prev) + workers - 1) // workers)
            chunks = [(s, t, q, prev[i:i + step]) for i in range(0, len(prev), step)]
            keys = set()
            with ProcessPoolExecutor(max_workers=min(workers, len(chunks))) as ex:
                for ks in ex.map(_expand_level_chunk, chunks):
                    keys.update(ks)
        gq[q] = [(code_to_mask(k, q), k) for k in sorted(keys)]
    return gq


def _build_cq_chunk(args):
    m, h_chunk, c2i = args
    out = []
    for h, mask in h_chunk:
        per_q = {}
        for q in range(1, m):
            d = {}
            mp = c2i[q]
            for sub in combinations(range(m), q):
                sm = induced_submask(mask, sub)
                j = mp[canon_graph_code(sm, q)]
                d[j] = d.get(j, 0) + 1
            per_q[q] = d
        out.append((h, per_q))
    return out


def generate_all_flags_for_sigma(sigma_mask: List[int], k: int, ell: int, s: int, t: int) -> Dict[int, List[int]]:
    """Generate ALL valid (K_s, I_t)-free flags of size ell on fixed labeled root sigma (0..k-1)."""
    new_pairs = [(i, j) for i in range(ell) for j in range(i + 1, ell) if not (i < k and j < k)]
    np_cnt = len(new_pairs)
    seen = {}
    base = sigma_mask + [0] * (ell - k)
    for bits in range(1 << np_cnt):
        gm = base[:]
        tmp = bits
        while tmp:
            lsb = tmp & -tmp
            ei = lsb.bit_length() - 1
            tmp ^= lsb
            u, v = new_pairs[ei]
            gm[u] |= (1 << v)
            gm[v] |= (1 << u)
        if has_clique_small(gm, ell, s, False) or has_clique_small(gm, ell, t, True):
            continue
        fk = canon_flag_code(gm, ell, k)
        if fk not in seen:
            seen[fk] = gm
    return seen


# ---------------------------------------------------------------------------
# 3. Parallel From-Scratch Computation of N_by_q (Std) & N/T_by_q (Loc)
# ---------------------------------------------------------------------------
def _compute_std_N_chunk(args):
    """
    Compute exact N_by_q entries (j, f1, f2, cnt) with f1 <= f2 for a chunk of q-vertex graphs J.
    Uses exact automorphism-preserving ordered root embeddings (exact root automorphism orbit count).
    """
    q, j_chunk, blocks_spec = args
    # blocks_spec: list of (bname, k, ell, sigma_ordered_code, fcode_to_id)
    by_kell = {}
    for bname, k, ell, scode, f2i in blocks_spec:
        by_kell.setdefault((k, ell), {})[scode] = (bname, f2i)

    # Precompute covering pairs of df-subsets of 0..rc-1 for each (k, ell)
    cover_cache = {}
    for (k, ell) in by_kell:
        df = ell - k
        rc = q - k
        dsubs = list(combinations(range(rc), df))
        dmasks = [sum(1 << x for x in ds) for ds in dsubs]
        full_rem = (1 << rc) - 1
        cpairs = [(i1, i2) for i1 in range(len(dsubs)) for i2 in range(len(dsubs)) if (dmasks[i1] | dmasks[i2]) == full_rem]
        cover_cache[(k, ell)] = (dsubs, cpairs)

    out = {}  # bname -> list of (j, f1, f2, cnt)
    for j, jmask in j_chunk:
        for (k, ell), sc_map in by_kell.items():
            dsubs, cpairs = cover_cache[(k, ell)]
            if not cpairs:
                continue
            acc_b = {}
            for roots in permutations(range(q), k):
                # Ordered root subgraph bitcode (EXACT labeled match to sigma!)
                code = 0
                bit = 0
                for b in range(1, k):
                    mb = jmask[roots[b]]
                    for a in range(b):
                        if (mb >> roots[a]) & 1:
                            code |= (1 << bit)
                        bit += 1
                hit = sc_map.get(code)
                if hit is None:
                    continue
                bname, f2i = hit
                rset = set(roots)
                rest = [v for v in range(q) if v not in rset]
                rl = list(roots)
                fids = []
                for ds in dsubs:
                    verts = rl + [rest[idx] for idx in ds]
                    fids.append(f2i[canon_flag_code(induced_submask(jmask, verts), ell, k)])
                d = acc_b.setdefault(bname, {})
                for i1, i2 in cpairs:
                    f1, f2 = fids[i1], fids[i2]
                    if f1 <= f2:
                        key = (f1, f2)
                        d[key] = d.get(key, 0) + 1
            for bname, d in acc_b.items():
                lst = out.setdefault(bname, [])
                for (f1, f2), cnt in d.items():
                    lst.append((j, f1, f2, cnt))
    return out


def _compute_loc_NT_chunk(args):
    """Compute exact localized N_by_q (pairs) and/or T_by_q (triples) for a chunk of q-vertex graphs."""
    q, j_chunk, loc_spec = args
    # loc_spec: (lname, k, ell_w, ell, sigma_ordered_code, w2id, f2id, do_N, do_T)
    lname, k, ell_w, ell, scode, w2id, f2id, do_N, do_T = loc_spec
    df = ell - k
    dw = ell_w - k
    rc = q - k
    full_rem = (1 << rc) - 1

    dsubs = list(combinations(range(rc), df)) if rc >= df else []
    dmasks = [sum(1 << x for x in ds) for ds in dsubs]
    cpairs = [(i1, i2) for i1 in range(len(dsubs)) for i2 in range(len(dsubs)) if (dmasks[i1] | dmasks[i2]) == full_rem] if do_N else []

    wsubs = list(combinations(range(rc), dw)) if (do_T and rc >= dw) else []
    wmasks = [sum(1 << x for x in ws) for ws in wsubs]
    ctrips = []
    if do_T and wsubs and dsubs:
        for iw in range(len(wsubs)):
            wm = wmasks[iw]
            for i1 in range(len(dsubs)):
                wm1 = wm | dmasks[i1]
                for i2 in range(len(dsubs)):
                    if (wm1 | dmasks[i2]) == full_rem:
                        ctrips.append((iw, i1, i2))

    out_N = []
    out_T = []
    for j, jmask in j_chunk:
        acc_N = {}
        acc_T = {}
        for roots in permutations(range(q), k):
            code = 0
            bit = 0
            for b in range(1, k):
                mb = jmask[roots[b]]
                for a in range(b):
                    if (mb >> roots[a]) & 1:
                        code |= (1 << bit)
                    bit += 1
            if code != scode:
                continue
            rset = set(roots)
            rest = [v for v in range(q) if v not in rset]
            rl = list(roots)
            fids = [f2id[canon_flag_code(induced_submask(jmask, rl + [rest[idx] for idx in ds]), ell, k)] for ds in dsubs]
            if cpairs:
                for i1, i2 in cpairs:
                    f1, f2 = fids[i1], fids[i2]
                    if f1 <= f2:
                        key = (f1, f2)
                        acc_N[key] = acc_N.get(key, 0) + 1
            if ctrips:
                wids = [w2id[canon_flag_code(induced_submask(jmask, rl + [rest[idx] for idx in ws]), ell_w, k)] for ws in wsubs]
                for iw, i1, i2 in ctrips:
                    f1, f2 = fids[i1], fids[i2]
                    if f1 <= f2:
                        key = (wids[iw], f1, f2)
                        acc_T[key] = acc_T.get(key, 0) + 1
        for (f1, f2), cnt in acc_N.items():
            out_N.append((j, f1, f2, cnt))
        for (w, f1, f2), cnt in acc_T.items():
            out_T.append((j, w, f1, f2, cnt))
    return out_N, out_T


# ---------------------------------------------------------------------------
# 4. Build Full Verified Family Object FROM SCRATCH (Aligned to Basis Masks!)
# ---------------------------------------------------------------------------
def build_family_from_scratch(s: int, t: int, m: int, basis_doc: dict, workers: int = 16, build_locs: bool = True) -> dict:
    """
    Generate G_0..G_m(s,t), C_q, ALL std blocks N_by_q, and ALL loc blocks N_by_q & T_by_q
    100% FROM SCRATCH in pure Python stdlib!
    Proves 100% EXACT BIJECTION between our from-scratch graphs/flags and `basis_doc` masks!
    """
    assert basis_doc["s"] == s and basis_doc["t"] == t and basis_doc["m"] == m

    # 1. Generate G_0..G_m from scratch
    raw_gq = generate_ramsey_graphs(s, t, m, workers=workers)

    # 2. Prove exact bijection on G_m against basis_doc["gq_m_masks"]!
    cert_m_masks = basis_doc["gq_m_masks"]
    nm = len(raw_gq[m])
    assert len(cert_m_masks) == nm, f"|G_{m}| mismatch: basis={len(cert_m_masks)} != from-scratch={nm}"
    our_m_codes = {code for _, code in raw_gq[m]}
    seen_codes = set()
    gq_m_aligned = []
    for h, mask in enumerate(cert_m_masks):
        assert len(mask) == m
        assert not has_clique_small(mask, m, s, False), f"Basis graph {h} has K_{s}!"
        assert not has_clique_small(mask, m, t, True), f"Basis graph {h} has I_{t}!"
        ck = canon_graph_code(mask, m)
        assert ck in our_m_codes and ck not in seen_codes, f"Basis graph {h} breaks bijection!"
        seen_codes.add(ck)
        ne = sum(x.bit_count() for x in mask) // 2
        edges = [(u, v) for u in range(m) for v in range(u + 1, m) if (mask[u] >> v) & 1]
        gq_m_aligned.append({"id": h, "n": m, "mask": mask, "code": ck, "num_edges": ne, "edges": edges})
    assert len(seen_codes) == nm

    # Build gq[0..m] (q < m uses our canonical order; q == m uses verified aligned cert order!)
    gq = {}
    c2i = {}
    for q in range(m):
        gl = []
        mp = {}
        for j, (mask, ck) in enumerate(raw_gq[q]):
            ne = sum(x.bit_count() for x in mask) // 2
            edges = [(u, v) for u in range(q) for v in range(u + 1, q) if (mask[u] >> v) & 1]
            gl.append({"id": j, "n": q, "mask": mask, "code": ck, "num_edges": ne, "edges": edges})
            mp[ck] = j
        gq[q] = gl
        c2i[q] = mp
    gq[m] = gq_m_aligned
    c2i[m] = {H["code"]: H["id"] for H in gq_m_aligned}

    # 3. Compute exact C_q[q]: sparse representation nz_rows[q][j] = list of (h, cnt) for q=0..m!
    nz_rows = {0: [[(h, 1) for h in range(nm)]]}
    for q in range(1, m):
        nz_rows[q] = [[] for _ in range(len(gq[q]))]
    nz_rows[m] = [[(h, 1)] for h in range(nm)]

    items_m = [(H["id"], H["mask"]) for H in gq[m]]
    step = max(1, (nm + workers - 1) // max(1, workers))
    chunks = [(m, items_m[i:i + step], c2i) for i in range(0, nm, step)]
    if workers > 1 and len(chunks) > 1:
        with ProcessPoolExecutor(max_workers=min(workers, len(chunks))) as ex:
            parts = list(ex.map(_build_cq_chunk, chunks))
    else:
        parts = [_build_cq_chunk(c) for c in chunks]
    for part in parts:
        for h, per_q in part:
            for q, d in per_q.items():
                nr = nz_rows[q]
                for j, cnt in d.items():
                    nr[j].append((h, cnt))

    # 4. Verify & align ALL standard blocks from scratch!
    blocks = {}
    std_specs_by_q = {}
    for bdesc in basis_doc["std_blocks"]:
        bname = bdesc["name"]
        k, ell = int(bdesc["k"]), int(bdesc["ell"])
        smask = bdesc["sigma_mask"]
        fmasks = bdesc["fmasks"]
        assert len(smask) == k
        # Verify sigma is a valid (K_s, I_t)-free k-graph
        assert not has_clique_small(smask, k, s, False) and not has_clique_small(smask, k, t, True)
        scode = mask_to_ordered_code(smask, k)
        # Generate ALL valid ell-flags on sigma from scratch & prove 100% BIJECTION!
        our_flags = generate_all_flags_for_sigma(smask, k, ell, s, t)
        assert len(fmasks) == len(our_flags), f"Std block {bname} nf mismatch: {len(fmasks)} != {len(our_flags)}"
        f2i = {}
        for fi, fm in enumerate(fmasks):
            assert len(fm) == ell
            # Check roots 0..k-1 induce EXACTLY smask
            for a in range(k):
                for b in range(a + 1, k):
                    assert ((fm[a] >> b) & 1) == ((smask[a] >> b) & 1), f"{bname} flag {fi} root mismatch!"
            fk = canon_flag_code(fm, ell, k)
            assert fk in our_flags and fk not in f2i, f"{bname} flag {fi} breaks bijection!"
            f2i[fk] = fi
        min_q, max_q = ell, 2 * ell - k
        blocks[bname] = {"name": bname, "k": k, "ell": ell, "nf": len(fmasks), "min_q": min_q, "max_q": max_q, "N_by_q": {q: [] for q in range(min_q, max_q + 1)}}
        for q in range(min_q, max_q + 1):
            std_specs_by_q.setdefault(q, []).append((bname, k, ell, scode, f2i))

    # Compute exact N_by_q for ALL standard blocks across q in parallel!
    for q in sorted(std_specs_by_q.keys()):
        specs_q = std_specs_by_q[q]
        j_items = [(J["id"], J["mask"]) for J in gq[q]]
        st_j = max(1, (len(j_items) + workers - 1) // max(1, workers))
        j_chunks = [(q, j_items[i:i + st_j], specs_q) for i in range(0, len(j_items), st_j)]
        if workers > 1 and len(j_chunks) > 1:
            with ProcessPoolExecutor(max_workers=min(workers, len(j_chunks))) as ex:
                parts = list(ex.map(_compute_std_N_chunk, j_chunks))
        else:
            parts = [_compute_std_N_chunk(c) for c in j_chunks]
        for part in parts:
            for bname, lst in part.items():
                blocks[bname]["N_by_q"][q].extend(lst)

    # 5. Verify & build ALL localized blocks (N_by_q and T_by_q) from scratch!
    locs = {}
    if build_locs and basis_doc.get("loc_blocks"):
        for ldesc in basis_doc["loc_blocks"]:
            lname = ldesc["name"]
            k, ell_w, ell = int(ldesc["k"]), int(ldesc["ell_w"]), int(ldesc["ell"])
            smask = ldesc["sigma_mask"]
            wfmasks = ldesc["wfmasks"]
            fmasks = ldesc["fmasks"]
            scode = mask_to_ordered_code(smask, k)

            our_wf = generate_all_flags_for_sigma(smask, k, ell_w, s, t)
            assert len(wfmasks) == len(our_wf), f"Loc {lname} nwf mismatch"
            w2i = {}
            for wi, wfm in enumerate(wfmasks):
                wk = canon_flag_code(wfm, ell_w, k)
                assert wk in our_wf and wk not in w2i
                w2i[wk] = wi

            our_f = generate_all_flags_for_sigma(smask, k, ell, s, t)
            assert len(fmasks) == len(our_f), f"Loc {lname} nf mismatch"
            f2i = {}
            for fi, fm in enumerate(fmasks):
                fk = canon_flag_code(fm, ell, k)
                assert fk in our_f and fk not in f2i
                f2i[fk] = fi

            n_min_q, n_max_q = ell, 2 * ell - k
            t_min_q = max(ell, ell_w)
            t_max_q = min(m, 2 * ell + ell_w - 2 * k)
            N_by_q = {q: [] for q in range(n_min_q, n_max_q + 1)}
            T_by_q = {q: [] for q in range(t_min_q, t_max_q + 1)}

            all_qs = sorted(set(N_by_q.keys()) | set(T_by_q.keys()))
            for q in all_qs:
                do_N = (q in N_by_q)
                do_T = (q in T_by_q)
                lspec = (lname, k, ell_w, ell, scode, w2i, f2i, do_N, do_T)
                j_items = [(J["id"], J["mask"]) for J in gq[q]]
                st_j = max(1, (len(j_items) + workers - 1) // max(1, workers))
                j_chunks = [(q, j_items[i:i + st_j], lspec) for i in range(0, len(j_items), st_j)]
                if workers > 1 and len(j_chunks) > 1:
                    with ProcessPoolExecutor(max_workers=min(workers, len(j_chunks))) as ex:
                        parts = list(ex.map(_compute_loc_NT_chunk, j_chunks))
                else:
                    parts = [_compute_loc_NT_chunk(c) for c in j_chunks]
                for part_N, part_T in parts:
                    if do_N:
                        N_by_q[q].extend(part_N)
                    if do_T:
                        T_by_q[q].extend(part_T)

            locs[lname] = {
                "name": lname, "k": k, "ell_w": ell_w, "ell": ell,
                "nwf": len(wfmasks), "wfmasks": wfmasks, "nf": len(fmasks),
                "N_by_q": N_by_q, "T_by_q": T_by_q,
            }

    return {"s": s, "t": t, "m": m, "gq": gq, "nz_rows": nz_rows, "blocks": blocks, "locs": locs}


# ---------------------------------------------------------------------------
# 5. Pure-Python Exact Fraction Couplings (Zero numpy!)
# ---------------------------------------------------------------------------
def _lift_sparse(m: int, nm: int, nz_rows_q: List[List[Tuple[int, int]]], q: int, c_ints: List[int]) -> List[Fraction]:
    denom = comb(m, q)
    acc = [0] * nm
    for j, cv in enumerate(c_ints):
        if cv != 0:
            for h, cnt in nz_rows_q[j]:
                acc[h] += cv * cnt
    return [Fraction(v, denom) for v in acc]


def _count_triples_mask(jm: List[int], mask: int) -> Tuple[int, int, int]:
    verts = []
    tmp = mask
    while tmp:
        lsb = tmp & -tmp
        verts.append(lsb.bit_length() - 1)
        tmp ^= lsb
    nv = len(verts)
    t3 = t0 = ch = 0
    for i in range(nv):
        ui = verts[i]; mi = jm[ui]
        for j in range(i + 1, nv):
            uj = verts[j]; mj = jm[uj]; eij = (mi >> uj) & 1
            for k in range(j + 1, nv):
                uk = verts[k]
                ec = eij + ((mi >> uk) & 1) + ((mj >> uk) & 1)
                if ec == 3:
                    t3 += 1; ch += 3
                elif ec == 0:
                    t0 += 1
                elif ec == 2:
                    ch += 1
    return t3, t0, ch


def compute_all_couplings_exact(fam: dict) -> Tuple[dict, dict]:
    """Compute exact Fraction base + extra linear couplings from scratch (zero numpy!)."""
    gq, nz, m = fam["gq"], fam["nz_rows"], fam["m"]
    nm = len(gq[m])

    def lift(q, c_ints):
        return _lift_sparse(m, nm, nz[q], q, c_ints)

    coup = {}
    coup["deg_star"] = {}
    for r in range(m):
        q = r + 1
        c = [sum(1 for v in range(q) if J["mask"][v].bit_count() == r) for J in gq[q]]
        coup["deg_star"][r] = (q, lift(q, c))

    coup["T_plus"] = {}
    for a in range(m - 2):
        q = a + 3
        c = []
        for J in gq[q]:
            jm = J["mask"]; tot = 0
            for v in range(q):
                if jm[v].bit_count() == a + 2:
                    tmp = jm[v]
                    while tmp:
                        lsb = tmp & -tmp; u = lsb.bit_length() - 1; tmp ^= lsb
                        tot += (jm[u] & tmp).bit_count()
            c.append(tot)
        coup["T_plus"][a] = (q, lift(q, c))

    coup["T_minus"] = {}
    for b in range(m - 2):
        q = b + 3
        c = [sum(J["num_edges"] for v in range(q) if J["mask"][v] == 0) for J in gq[q]]
        coup["T_minus"][b] = (q, lift(q, c))

    coup["edge_plus"] = {}
    for r in range(m - 1):
        q = r + 2; full = (1 << q) - 1
        c = []
        for J in gq[q]:
            jm = J["mask"]; cnt = 0
            for u, v in J["edges"]:
                oth = full ^ (1 << u) ^ (1 << v)
                if (jm[u] & jm[v] & oth) == oth:
                    cnt += 1
            c.append(cnt)
        coup["edge_plus"][r] = (q, lift(q, c))

    coup["U_plus"] = {}
    for r in range(m - 3):
        q = r + 4; full = (1 << q) - 1
        c = []
        for J in gq[q]:
            jm = J["mask"]; tot = 0
            for u, v in J["edges"]:
                oth = full ^ (1 << u) ^ (1 << v)
                if (jm[u] & jm[v] & oth) == oth:
                    tmp = oth
                    while tmp:
                        lsb = tmp & -tmp; w = lsb.bit_length() - 1; tmp ^= lsb
                        tot += (jm[w] & tmp).bit_count()
            c.append(tot)
        coup["U_plus"][r] = (q, lift(q, c))

    coup["edge_minus"] = {}
    for r in range(m - 1):
        q = r + 2; full = (1 << q) - 1
        c = []
        for J in gq[q]:
            jm = J["mask"]; cnt = 0
            for u in range(q):
                for v in range(u + 1, q):
                    if not ((jm[u] >> v) & 1):
                        oth = full ^ (1 << u) ^ (1 << v)
                        if ((jm[u] | jm[v]) & oth) == 0:
                            cnt += 1
            c.append(cnt)
        coup["edge_minus"][r] = (q, lift(q, c))

    coup["U_minus"] = {}
    for r in range(m - 3):
        q = r + 4; full = (1 << q) - 1
        c = []
        for J in gq[q]:
            jm = J["mask"]; tot = 0
            for u in range(q):
                for v in range(u + 1, q):
                    if not ((jm[u] >> v) & 1):
                        oth = full ^ (1 << u) ^ (1 << v)
                        if ((jm[u] | jm[v]) & oth) == 0:
                            tmp = oth
                            while tmp:
                                lsb = tmp & -tmp; w = lsb.bit_length() - 1; tmp ^= lsb
                                tot += (jm[w] & tmp).bit_count()
            c.append(tot)
        coup["U_minus"][r] = (q, lift(q, c))

    coup["tri_plus"] = {}
    coup["U_tri_plus"] = {}
    coup["tri_minus"] = {}
    coup["U_tri_minus"] = {}
    if m >= 6:
        for r in range(m - 2):
            q = r + 3; full = (1 << q) - 1
            cp = []; cm = []
            for J in gq[q]:
                jm = J["mask"]; cntp = cntm = 0
                for u in range(q):
                    for v in range(u + 1, q):
                        euv = (jm[u] >> v) & 1
                        for w in range(v + 1, q):
                            euw = (jm[u] >> w) & 1; evw = (jm[v] >> w) & 1
                            oth = full ^ (1 << u) ^ (1 << v) ^ (1 << w)
                            if euv and euw and evw:
                                if (jm[u] & jm[v] & jm[w] & oth) == oth:
                                    cntp += 1
                            elif (not euv) and (not euw) and (not evw):
                                if ((jm[u] | jm[v] | jm[w]) & oth) == 0:
                                    cntm += 1
                cp.append(cntp); cm.append(cntm)
            coup["tri_plus"][r] = (q, lift(q, cp))
            coup["tri_minus"][r] = (q, lift(q, cm))
        for r in range(m - 4):
            q = r + 5; full = (1 << q) - 1
            cp = []; cm = []
            for J in gq[q]:
                jm = J["mask"]; tp = tm = 0
                for u in range(q):
                    for v in range(u + 1, q):
                        euv = (jm[u] >> v) & 1
                        for w in range(v + 1, q):
                            euw = (jm[u] >> w) & 1; evw = (jm[v] >> w) & 1
                            oth = full ^ (1 << u) ^ (1 << v) ^ (1 << w)
                            if euv and euw and evw and (jm[u] & jm[v] & jm[w] & oth) == oth:
                                tmp = oth
                                while tmp:
                                    lsb = tmp & -tmp; a = lsb.bit_length() - 1; tmp ^= lsb
                                    tp += (jm[a] & tmp).bit_count()
                            elif (not euv) and (not euw) and (not evw) and ((jm[u] | jm[v] | jm[w]) & oth) == 0:
                                tmp = oth
                                while tmp:
                                    lsb = tmp & -tmp; a = lsb.bit_length() - 1; tmp ^= lsb
                                    tm += (jm[a] & tmp).bit_count()
                cp.append(tp); cm.append(tm)
            coup["U_tri_plus"][r] = (q, lift(q, cp))
            coup["U_tri_minus"][r] = (q, lift(q, cm))

    # Extra couplings (mixed pairs, vertex 4v, pair 5v)
    extra = {}
    for kn in ("mp_red_ord", "mp_blue_ord", "Up_red_ord", "Up_blue_ord"):
        extra[kn] = {}
    for r in range(m - 1):
        q = r + 2; full = (1 << q) - 1
        cr = [0] * len(gq[q]); cb = [0] * len(gq[q])
        for j, J in enumerate(gq[q]):
            jm = J["mask"]
            for u in range(q):
                for v in range(q):
                    if u == v: continue
                    oth = full ^ (1 << u) ^ (1 << v)
                    if ((jm[u] & (~jm[v])) & oth) == oth:
                        if (jm[u] >> v) & 1: cr[j] += 1
                        else: cb[j] += 1
        extra["mp_red_ord"][r] = (q, lift(q, cr))
        extra["mp_blue_ord"][r] = (q, lift(q, cb))
    for r in range(m - 3):
        q = r + 4; full = (1 << q) - 1
        cr = [0] * len(gq[q]); cb = [0] * len(gq[q])
        for j, J in enumerate(gq[q]):
            jm = J["mask"]
            for u in range(q):
                for v in range(q):
                    if u == v: continue
                    oth = full ^ (1 << u) ^ (1 << v)
                    if ((jm[u] & (~jm[v])) & oth) == oth:
                        es = 0; tmp = oth
                        while tmp:
                            lsb = tmp & -tmp; a = lsb.bit_length() - 1; tmp ^= lsb
                            es += (jm[a] & tmp).bit_count()
                        if (jm[u] >> v) & 1: cr[j] += es
                        else: cb[j] += es
        extra["Up_red_ord"][r] = (q, lift(q, cr))
        extra["Up_blue_ord"][r] = (q, lift(q, cb))

    for kn in ("v_t3_p", "v_t0_p", "v_ch_p", "v_t3_m", "v_t0_m", "v_ch_m"):
        extra[kn] = {}
    for r in range(m - 3):
        q = r + 4; full = (1 << q) - 1; nq = len(gq[q])
        cp3, cp0, cpc = [0]*nq, [0]*nq, [0]*nq
        cm3, cm0, cmc = [0]*nq, [0]*nq, [0]*nq
        for j, J in enumerate(gq[q]):
            jm = J["mask"]
            for v in range(q):
                oth = full ^ (1 << v)
                if (jm[v] & oth) == oth:
                    t3, t0, ch = _count_triples_mask(jm, oth)
                    cp3[j] += t3; cp0[j] += t0; cpc[j] += ch
                elif (jm[v] & oth) == 0:
                    t3, t0, ch = _count_triples_mask(jm, oth)
                    cm3[j] += t3; cm0[j] += t0; cmc[j] += ch
        extra["v_t3_p"][r] = (q, lift(q, cp3)); extra["v_t0_p"][r] = (q, lift(q, cp0)); extra["v_ch_p"][r] = (q, lift(q, cpc))
        extra["v_t3_m"][r] = (q, lift(q, cm3)); extra["v_t0_m"][r] = (q, lift(q, cm0)); extra["v_ch_m"][r] = (q, lift(q, cmc))

    for pt in ("ep", "em", "mpr", "mpb"):
        for st in ("t3", "t0", "ch"):
            extra[f"{pt}_{st}"] = {}
    for r in range(m - 4):
        q = r + 5; full = (1 << q) - 1; nq = len(gq[q])
        acc = {f"{pt}_{st}": [0]*nq for pt in ("ep", "em", "mpr", "mpb") for st in ("t3", "t0", "ch")}
        for j, J in enumerate(gq[q]):
            jm = J["mask"]
            for u in range(q):
                for v in range(u + 1, q):
                    oth = full ^ (1 << u) ^ (1 << v)
                    is_red = bool((jm[u] >> v) & 1)
                    if is_red and ((jm[u] & jm[v]) & oth) == oth:
                        t3, t0, ch = _count_triples_mask(jm, oth)
                        acc["ep_t3"][j] += t3; acc["ep_t0"][j] += t0; acc["ep_ch"][j] += ch
                    elif (not is_red) and (((~jm[u]) & (~jm[v])) & oth) == oth:
                        t3, t0, ch = _count_triples_mask(jm, oth)
                        acc["em_t3"][j] += t3; acc["em_t0"][j] += t0; acc["em_ch"][j] += ch
            for u in range(q):
                for v in range(q):
                    if u == v: continue
                    oth = full ^ (1 << u) ^ (1 << v)
                    if ((jm[u] & (~jm[v])) & oth) == oth:
                        t3, t0, ch = _count_triples_mask(jm, oth)
                        pt = "mpr" if ((jm[u] >> v) & 1) else "mpb"
                        acc[f"{pt}_t3"][j] += t3; acc[f"{pt}_t0"][j] += t0; acc[f"{pt}_ch"][j] += ch
        for key, arr in acc.items():
            extra[key][r] = (q, lift(q, arr))
    return coup, extra


# ---------------------------------------------------------------------------
# 6. Exact Block F_vars Builders & Fast <Z_b, F_{b,h}> Contraction!
# ---------------------------------------------------------------------------
def k1_wf_ids(loc: dict) -> dict:
    wf = loc["wfmasks"]; ell_w = loc["ell_w"]; out = {}
    if ell_w == 2:
        for i in range(loc["nwf"]):
            out["red" if ((wf[i][0] >> 1) & 1) else "blue"] = i
    elif ell_w == 3:
        for i in range(loc["nwf"]):
            m0, m1 = wf[i][0], wf[i][1]
            d0 = ((m0 >> 1) & 1) + ((m0 >> 2) & 1)
            e12 = (m1 >> 2) & 1
            out[(d0, e12)] = i
    return out


def k2_wf_ids(loc: dict) -> dict:
    wf = loc["wfmasks"]; out = {}
    for i in range(loc["nwf"]):
        m2 = wf[i][2]
        out[((m2 >> 0) & 1, (m2 >> 1) & 1)] = i
    return out


def loc_block_weights(bname: str, fam: dict, n: int, R_up: dict, ds: List[int],
                      emin_p, emax_p, emin_m, emax_m, quad_poly=None):
    """
    Return (loc_dict, const_f, wf_list) for any localized block name.
    For K1_quad_{ep,em}_{lo,hi}, verifies exact non-negativity of quad_poly=(a2,a1,a0) for EVERY d in ds!
    """
    s, t = fam["s"], fam["t"]
    d_min, d_max = ds[0], ds[-1]

    if bname.startswith("K1_lin_"):
        loc = fam["locs"]["K1_lin"]; fi = k1_wf_ids(loc)
        wf = [Fraction(0)] * loc["nwf"]
        if bname == "K1_lin_dmax":
            wf[fi["red"]] = Fraction(-1)
            return loc, Fraction(d_max), wf
        elif bname == "K1_lin_dmin":
            wf[fi["red"]] = Fraction(1)
            return loc, Fraction(-d_min), wf
        raise AssertionError(f"Unknown loc block {bname}")

    if bname.startswith("K1_quad_"):
        loc = fam["locs"]["K1_quad"]; fi = k1_wf_ids(loc)

        def quad_wf(c2, c1, c0, ep=Fraction(0), em=Fraction(0)):
            wf = [Fraction(0)] * loc["nwf"]
            k_d2 = 2 * c2 + Fraction(2, n - 2) * (c2 + c1)
            k_dn = Fraction(1, n - 2) * (c2 + c1)
            for e12 in (0, 1):
                if (2, e12) in fi: wf[fi[(2, e12)]] += k_d2
                if (1, e12) in fi: wf[fi[(1, e12)]] += k_dn
            if (2, 1) in fi: wf[fi[(2, 1)]] += ep
            if (0, 1) in fi: wf[fi[(0, 1)]] += em
            return c0, wf

        if bname in ("K1_quad_degbox", "K1_quad_dbox"):
            c0, wf = quad_wf(Fraction(-1), Fraction(d_max + d_min), Fraction(-d_max * d_min))
            return loc, c0, wf
        if bname.startswith("K1_quad_int_"):
            a = int(bname.split("_")[-1])
            c0, wf = quad_wf(Fraction(1), Fraction(-(2 * a + 1)), Fraction(a * (a + 1)))
            return loc, c0, wf
        spec_map = {
            "K1_quad_ep_lo": (True, emin_p, Fraction(1), Fraction(0)),
            "K1_quad_ep_hi": (False, emax_p, Fraction(-1), Fraction(0)),
            "K1_quad_em_lo": (True, emin_m, Fraction(0), Fraction(1)),
            "K1_quad_em_hi": (False, emax_m, Fraction(0), Fraction(-1)),
        }
        assert bname in spec_map and quad_poly is not None, f"Missing quad_poly for {bname}"
        is_lo, ys, epc, emc = spec_map[bname]
        a2, a1, a0 = quad_poly
        for d, y in zip(ds, ys):
            val = a2 * d * d + a1 * d + a0 + (Fraction(int(y)) if is_lo else -Fraction(int(y)))
            assert val >= 0, f"UNSOUND QUADRATIC ENVELOPE in {bname} at d={d}: slack={val} < 0!"
        c0, wf = quad_wf(a2, a1, a0, ep=epc, em=emc)
        return loc, c0, wf

    if bname.startswith("K2_lin_") or bname.startswith("I2_lin_"):
        is_k2 = bname.startswith("K2_lin_")
        lname = "K2_lin" if is_k2 else "I2_lin"
        loc = fam["locs"][lname]; fi = k2_wf_ids(loc)
        c_pm_max = min(n - 2, R_up[(s - 1, t - 1)] - 1)
        pair_max = min(n - 2, R_up[(s - 2, t)] - 1) if is_k2 else min(n - 2, R_up[(s, t - 2)] - 1)
        pair_k2 = (1, 1) if is_k2 else (0, 0)
        d_off = 1 if is_k2 else 0
        stag = bname[len(lname) + 1:]
        specs = {
            "cmax": (Fraction(pair_max), {pair_k2: Fraction(-1)}),
            "cpp": (Fraction(pair_max), {pair_k2: Fraction(-1)}),
            "cmm": (Fraction(pair_max), {pair_k2: Fraction(-1)}),
            "cpm": (Fraction(2 * c_pm_max), {(1, 0): Fraction(-1), (0, 1): Fraction(-1)}),
            "dmax2": (Fraction(2 * (d_max - d_off)), {(1, 1): Fraction(-2), (1, 0): Fraction(-1), (0, 1): Fraction(-1)}),
            "dmax": (Fraction(2 * (d_max - d_off)), {(1, 1): Fraction(-2), (1, 0): Fraction(-1), (0, 1): Fraction(-1)}),
            "dmin2": (Fraction(-2 * (d_min - d_off)), {(1, 1): Fraction(2), (1, 0): Fraction(1), (0, 1): Fraction(1)}),
            "dmin": (Fraction(-2 * (d_min - d_off)), {(1, 1): Fraction(2), (1, 0): Fraction(1), (0, 1): Fraction(1)}),
            "cpm_a": (Fraction(c_pm_max), {(1, 0): Fraction(-1)}),
            "asym_cpm": (Fraction(c_pm_max), {(1, 0): Fraction(-1)}),
            "dmax_a": (Fraction(d_max - d_off), {(1, 1): Fraction(-1), (1, 0): Fraction(-1)}),
            "asym_dmax": (Fraction(d_max - d_off), {(1, 1): Fraction(-1), (1, 0): Fraction(-1)}),
            "dmin_a": (Fraction(-(d_min - d_off)), {(1, 1): Fraction(1), (1, 0): Fraction(1)}),
            "asym_dmin": (Fraction(-(d_min - d_off)), {(1, 1): Fraction(1), (1, 0): Fraction(1)}),
        }
        assert stag in specs, f"Unknown loc block {bname}"
        const_f, fdict = specs[stag]
        wf = [Fraction(0)] * loc["nwf"]
        for k2, v in fdict.items():
            if k2 in fi:
                wf[fi[k2]] = v
        return loc, const_f, wf

    raise AssertionError(f"Unknown localized block {bname}")


def build_std_F_exact(n: int, fam: dict, bname: str) -> List[Dict[Tuple[int, int], Fraction]]:
    """Build exact upper-triangular F_vars[h] dict for a standard block from scratch."""
    m = fam["m"]
    nm = len(fam["gq"][m])
    blk = fam["blocks"][bname]
    max_q = blk["max_q"]
    scale = comb(n, max_q)
    m_fact = math.factorial(m)
    denom = m_fact * scale
    acc = [{} for _ in range(nm)]
    nz_rows = fam["nz_rows"]
    for q, recs in blk["N_by_q"].items():
        if not recs:
            continue
        mult_q = comb(n, q) * (m_fact // comb(m, q))
        if q == m:
            for j, f1, f2, cnt in recs:
                key = (f1, f2)
                acc[j][key] = acc[j].get(key, 0) + mult_q * cnt
        else:
            nr = nz_rows[q]
            for j, f1, f2, cnt in recs:
                base = mult_q * cnt
                key = (f1, f2)
                for h, chv in nr[j]:
                    acc[h][key] = acc[h].get(key, 0) + base * chv
    return [{k: Fraction(v, denom) for k, v in d.items() if v != 0} for d in acc]


def build_loc_F_exact(n: int, fam: dict, loc: dict, const_f: Fraction, w_fracs: List[Fraction]) -> List[Dict[Tuple[int, int], Fraction]]:
    """Build exact upper-triangular F_vars[h] dict for a localized block from scratch."""
    m = fam["m"]
    nm = len(fam["gq"][m])
    max_q = max(max(loc["N_by_q"].keys()), max(loc["T_by_q"].keys()))
    scale = comb(n, max_q)
    m_fact = math.factorial(m)
    lcm_d = const_f.denominator
    for wf in w_fracs:
        if wf != 0:
            lcm_d = math.lcm(lcm_d, wf.denominator)
    c0_i = int(const_f * lcm_d)
    wc_i = [int(wf * lcm_d) for wf in w_fracs]
    denom = m_fact * scale * lcm_d
    acc = [{} for _ in range(nm)]
    nz_rows = fam["nz_rows"]

    if c0_i != 0:
        for q, recs in loc["N_by_q"].items():
            if not recs:
                continue
            mult_q = c0_i * comb(n, q) * (m_fact // comb(m, q))
            if q == m:
                for j, f1, f2, cnt in recs:
                    key = (f1, f2)
                    acc[j][key] = acc[j].get(key, 0) + mult_q * cnt
            else:
                nr = nz_rows[q]
                for j, f1, f2, cnt in recs:
                    base = mult_q * cnt
                    key = (f1, f2)
                    for h, chv in nr[j]:
                        acc[h][key] = acc[h].get(key, 0) + base * chv

    for q, recs in loc["T_by_q"].items():
        if not recs:
            continue
        mult_q = comb(n, q) * (m_fact // comb(m, q))
        if q == m:
            for j, w, f1, f2, cnt in recs:
                wi = wc_i[w]
                if wi == 0:
                    continue
                key = (f1, f2)
                acc[j][key] = acc[j].get(key, 0) + mult_q * wi * cnt
        else:
            nr = nz_rows[q]
            for j, w, f1, f2, cnt in recs:
                wi = wc_i[w]
                if wi == 0:
                    continue
                base = mult_q * wi * cnt
                key = (f1, f2)
                for h, chv in nr[j]:
                    acc[h][key] = acc[h].get(key, 0) + base * chv
    return [{k: Fraction(v, denom) for k, v in d.items() if v != 0} for d in acc]


def contract_std_Z_exact(n: int, fam: dict, bname: str, Z: List[List[Fraction]]) -> List[Fraction]:
    """
    Compute exact vector v[h] = <Z, F_{b,h}> directly via C_q^T @ <Z, N_q> (EXACT Fraction!).
    100% mathematically identical to building F_{b,h} and taking <Z, F_{b,h}>, and 100x faster!
    """
    m = fam["m"]
    nm = len(fam["gq"][m])
    blk = fam["blocks"][bname]
    max_q = blk["max_q"]
    scale = comb(n, max_q)
    # Find common denominator of Z to do inner contraction in pure Python int!
    D = 1
    d_dim = len(Z)
    for i in range(d_dim):
        Zi = Z[i]
        for j in range(i, d_dim):
            den = Zi[j].denominator
            if den != 1:
                D = math.lcm(D, den)
    # Z_sym_int[i][j] = (2 if i != j else 1) * int(Z[i][j] * D)
    Z_wt = [[(2 if i != j else 1) * (Z[i][j].numerator * (D // Z[i][j].denominator)) for j in range(d_dim)] for i in range(d_dim)]

    m_fact = math.factorial(m)
    denom = m_fact * scale * D
    acc_h = [0] * nm
    nz_rows = fam["nz_rows"]

    for q, recs in blk["N_by_q"].items():
        if not recs:
            continue
        mult_q = comb(n, q) * (m_fact // comb(m, q))
        nq = len(fam["gq"][q])
        wj = [0] * nq
        for j, f1, f2, cnt in recs:
            zw = Z_wt[f1][f2]
            if zw != 0:
                wj[j] += zw * cnt
        if q == m:
            for h, v in enumerate(wj):
                if v != 0:
                    acc_h[h] += mult_q * v
        else:
            nr = nz_rows[q]
            for j, v in enumerate(wj):
                if v != 0:
                    mv = mult_q * v
                    for h, chv in nr[j]:
                        acc_h[h] += mv * chv
    return [Fraction(v, denom) for v in acc_h]


def contract_loc_Z_exact(n: int, fam: dict, loc: dict, const_f: Fraction, w_fracs: List[Fraction], Z: List[List[Fraction]]) -> List[Fraction]:
    """Compute exact vector v[h] = <Z, F_{loc,h}> directly via C_q^T @ <Z, c0*N_q + sum w*T_q>."""
    m = fam["m"]
    nm = len(fam["gq"][m])
    max_q = max(max(loc["N_by_q"].keys()), max(loc["T_by_q"].keys()))
    scale = comb(n, max_q)
    lcm_w = const_f.denominator
    for wf in w_fracs:
        if wf != 0:
            lcm_w = math.lcm(lcm_w, wf.denominator)
    c0_i = int(const_f * lcm_w)
    wc_i = [int(wf * lcm_w) for wf in w_fracs]

    D = 1
    d_dim = len(Z)
    for i in range(d_dim):
        Zi = Z[i]
        for j in range(i, d_dim):
            den = Zi[j].denominator
            if den != 1:
                D = math.lcm(D, den)
    Z_wt = [[(2 if i != j else 1) * (Z[i][j].numerator * (D // Z[i][j].denominator)) for j in range(d_dim)] for i in range(d_dim)]

    m_fact = math.factorial(m)
    denom = m_fact * scale * lcm_w * D
    acc_h = [0] * nm
    nz_rows = fam["nz_rows"]

    if c0_i != 0:
        for q, recs in loc["N_by_q"].items():
            if not recs:
                continue
            mult_q = c0_i * comb(n, q) * (m_fact // comb(m, q))
            wj = [0] * len(fam["gq"][q])
            for j, f1, f2, cnt in recs:
                zw = Z_wt[f1][f2]
                if zw != 0:
                    wj[j] += zw * cnt
            if q == m:
                for h, v in enumerate(wj):
                    if v != 0:
                        acc_h[h] += mult_q * v
            else:
                nr = nz_rows[q]
                for j, v in enumerate(wj):
                    if v != 0:
                        mv = mult_q * v
                        for h, chv in nr[j]:
                            acc_h[h] += mv * chv

    for q, recs in loc["T_by_q"].items():
        if not recs:
            continue
        mult_q = comb(n, q) * (m_fact // comb(m, q))
        wj = [0] * len(fam["gq"][q])
        for j, w, f1, f2, cnt in recs:
            wi = wc_i[w]
            if wi != 0:
                zw = Z_wt[f1][f2]
                if zw != 0:
                    wj[j] += wi * zw * cnt
        if q == m:
            for h, v in enumerate(wj):
                if v != 0:
                    acc_h[h] += mult_q * v
        else:
            nr = nz_rows[q]
            for j, v in enumerate(wj):
                if v != 0:
                    mv = mult_q * v
                    for h, chv in nr[j]:
                        acc_h[h] += mv * chv
    return [Fraction(v, denom) for v in acc_h]


# ---------------------------------------------------------------------------
# 7. Pure-Python Direct Explicit Tuple Enumeration for common-neighborhood localized Blocks!
# ---------------------------------------------------------------------------
def precompute_nbhd_k3_direct_pure(gq_m: List[dict], m: int, is_red: bool):
    """EXPLICIT TUPLE ENUMERATION (zero algebraic shortcuts, pure Python stdlib!) for K3/I3 common-nbhd localized blocks."""
    nm = len(gq_m)
    edge_req = 1 if is_red else 0
    target = 7 if is_red else 0
    C_arr = [[[[0] * 8 for _ in range(8)] for _ in range(3)] for _ in range(nm)]
    T_arr = [[[[0] * 8 for _ in range(8)] for _ in range(3)] for _ in range(nm)]
    for h, H in enumerate(gq_m):
        masks = H["mask"]
        Ch = C_arr[h]; Th = T_arr[h]
        for u0 in range(m):
            m0 = masks[u0]
            for u1 in range(u0 + 1, m):
                if ((m0 >> u1) & 1) != edge_req:
                    continue
                m1 = masks[u1]
                for u2 in range(u1 + 1, m):
                    if ((m0 >> u2) & 1) != edge_req or ((m1 >> u2) & 1) != edge_req:
                        continue
                    rest = [w for w in range(m) if w != u0 and w != u1 and w != u2]
                    k_rest = len(rest)
                    for p0, p1, p2 in permutations((u0, u1, u2)):
                        mp0, mp1, mp2 = masks[p0], masks[p1], masks[p2]
                        pats = [((mp0 >> w) & 1) | (((mp1 >> w) & 1) << 1) | (((mp2 >> w) & 1) << 2) for w in rest]
                        for i1 in range(k_rest):
                            p_1 = pats[i1]
                            Ch[0][p_1][p_1] += 1
                            for i2 in range(k_rest):
                                if i2 != i1:
                                    Ch[1][p_1][pats[i2]] += 1
                        for i0 in range(k_rest):
                            if pats[i0] != target:
                                continue
                            for i1 in range(k_rest):
                                p_1 = pats[i1]
                                s01 = 1 if i1 == i0 else 2
                                for i2 in range(k_rest):
                                    distinct = s01 if (i2 == i0 or i2 == i1) else (s01 + 1)
                                    Th[distinct - 1][p_1][pats[i2]] += 1
    return C_arr, T_arr


def precompute_nbhd_k2_direct_pure(gq_m: List[dict], m: int, edge_req: int, target_pat: int):
    """EXPLICIT TUPLE ENUMERATION (zero algebraic shortcuts, pure Python stdlib!) for K2/I2 common-nbhd localized blocks."""
    nm = len(gq_m)
    B_arr = [[[[0] * 4 for _ in range(4)] for _ in range(4)] for _ in range(nm)]
    A_arr = [[[[0] * 4 for _ in range(4)] for _ in range(4)] for _ in range(nm)]
    Q_arr = [[[[0] * 4 for _ in range(4)] for _ in range(4)] for _ in range(nm)]
    E_arr = [[[[0] * 4 for _ in range(4)] for _ in range(4)] for _ in range(nm)]
    for h, H in enumerate(gq_m):
        masks = H["mask"]
        Bh = B_arr[h]; Ah = A_arr[h]; Qh = Q_arr[h]; Eh = E_arr[h]
        for u0 in range(m):
            m0 = masks[u0]
            for u1 in range(m):
                if u0 == u1 or ((m0 >> u1) & 1) != edge_req:
                    continue
                m1 = masks[u1]
                rest = [w for w in range(m) if w != u0 and w != u1]
                pats = [((m0 >> w) & 1) | (((m1 >> w) & 1) << 1) for w in rest]
                k_rest = len(rest)
                commons = [i for i in range(k_rest) if pats[i] == target_pat]
                for i1 in range(k_rest):
                    p1 = pats[i1]
                    Bh[0][p1][p1] += 1
                    for i2 in range(k_rest):
                        if i2 != i1:
                            Bh[1][p1][pats[i2]] += 1
                for i0 in commons:
                    for i1 in range(k_rest):
                        p1 = pats[i1]
                        s01 = 1 if i1 == i0 else 2
                        for i2 in range(k_rest):
                            distinct = s01 if (i2 == i0 or i2 == i1) else (s01 + 1)
                            Ah[distinct - 1][p1][pats[i2]] += 1
                nc = len(commons)
                for a_i in range(nc):
                    i0 = commons[a_i]; v0 = rest[i0]; mv0 = masks[v0]
                    for b_i in range(a_i + 1, nc):
                        j0 = commons[b_i]; v1 = rest[j0]
                        is_edge = (mv0 >> v1) & 1
                        for i1 in range(k_rest):
                            p1 = pats[i1]
                            s3 = 2 if (i1 == i0 or i1 == j0) else 3
                            for i2 in range(k_rest):
                                distinct = s3 if (i2 == i0 or i2 == j0 or i2 == i1) else (s3 + 1)
                                qi = distinct - 1
                                p2 = pats[i2]
                                Qh[qi][p1][p2] += 1
                                if is_edge:
                                    Eh[qi][p1][p2] += 1
    return B_arr, A_arr, Q_arr, E_arr


# ---------------------------------------------------------------------------
# 8. Fast Zero-Dependency C++17 From-Scratch Engine Bridge (m=8 Families)
# ---------------------------------------------------------------------------
def build_family_from_scratch_cpp(
    s: int,
    t: int,
    m: int,
    basis_doc: dict,
    cpp_src_path: str,
    compiler: str,
    omp_flags: List[str],
    workers: int = 16,
) -> dict:
    """
    Compile and run `src/build_m8_flag_engine.cpp` in a temporary directory to generate
    G_0..G_m, complement involution witnesses (for s == t), sparse C_q, standard N_by_q,
    and localized N_by_q/T_by_q 100% FROM SCRATCH (verifying OEIS A000088 + 200x literal 8!).
    Reads the temporary binary directly via stdlib `struct` and deletes all temp files on exit.
    """
    import os
    import pathlib
    import struct
    import subprocess
    import tempfile

    assert basis_doc["s"] == s and basis_doc["t"] == t and basis_doc["m"] == m
    with tempfile.TemporaryDirectory(prefix="ramsey_m8_") as tmpd:
        tmp = pathlib.Path(tmpd)
        bin_p = tmp / "build_m8_flag_engine"
        subprocess.run(
            [compiler, "-O3", "-std=c++17", "-UNDEBUG"] + omp_flags + [str(cpp_src_path), "-o", str(bin_p)],
            check=True,
        )
        desc_p = tmp / "basis_desc.txt"
        with open(desc_p, "w", encoding="utf-8") as f:
            f.write(f"{s} {t} {m}\n{len(basis_doc['gq_m_masks'])}\n")
            for ms in basis_doc["gq_m_masks"]:
                f.write(" ".join(map(str, ms)) + "\n")
            f.write(f"{len(basis_doc['std_blocks'])}\n")
            for sb in basis_doc["std_blocks"]:
                f.write(f"{sb['name']} {sb['k']} {sb['ell']} {len(sb['fmasks'])}\n")
                f.write(" ".join(map(str, sb["sigma_mask"])) + "\n")
                for fm in sb["fmasks"]:
                    f.write(" ".join(map(str, fm)) + "\n")
            loc_list = basis_doc.get("loc_blocks", [])
            f.write(f"{len(loc_list)}\n")
            for lb in loc_list:
                f.write(f"{lb['name']} {lb['k']} {lb['ell_w']} {lb['ell']} {len(lb['wfmasks'])} {len(lb['fmasks'])}\n")
                f.write(" ".join(map(str, lb["sigma_mask"])) + "\n")
                for fm in lb["wfmasks"]:
                    f.write(" ".join(map(str, fm)) + "\n")
                for fm in lb["fmasks"]:
                    f.write(" ".join(map(str, fm)) + "\n")

        out_bin = tmp / "fam_out.bin"
        env = dict(os.environ, OMP_NUM_THREADS=str(max(1, workers)))
        proc = subprocess.run([str(bin_p), str(desc_p), str(out_bin)], env=env, check=True, capture_output=True, text=True)
        lines = [ln for ln in proc.stdout.strip().splitlines() if ln.strip()]
        assert lines and "PASS" in lines[-1], f"build_m8_flag_engine exited 0 without printing PASS: {proc.stdout!r}"
        cpp_line = lines[-1]

        # Read compact binary using pure stdlib `struct`!
        raw = out_bin.read_bytes()
        pos = 0
        def r32():
            nonlocal pos
            v = struct.unpack_from("<i", raw, pos)[0]
            pos += 4
            return v
        def r64():
            nonlocal pos
            v = struct.unpack_from("<q", raw, pos)[0]
            pos += 8
            return v

        magic = r32()
        assert magic == 0x4D384647
        rs, rt, rm = r32(), r32(), r32()
        assert (rs, rt, rm) == (s, t, m)

        gq = {}
        for q in range(m + 1):
            nq = r32()
            ql = []
            for j in range(nq):
                ne = r32()
                ms = list(struct.unpack_from(f"<{q}i", raw, pos)) if q > 0 else []
                pos += 4 * q
                edges = [(u, v) for u in range(q) for v in range(u + 1, q) if (ms[u] >> v) & 1]
                ql.append({"id": j, "n": q, "mask": ms, "num_edges": ne, "edges": edges})
            gq[q] = ql

        nm = len(gq[m])
        comp_map = list(struct.unpack_from(f"<{nm}i", raw, pos))
        pos += 4 * nm

        nz_rows = {0: [[(h, 1) for h in range(nm)]]}
        for q in range(1, m):
            nq = len(gq[q])
            qr = []
            for _ in range(nq):
                cnt = r32()
                if cnt > 0:
                    flat = struct.unpack_from(f"<{2 * cnt}i", raw, pos)
                    pos += 8 * cnt
                    qr.append([(flat[2 * i], flat[2 * i + 1]) for i in range(cnt)])
                else:
                    qr.append([])
            nz_rows[q] = qr
        nz_rows[m] = [[(h, 1)] for h in range(nm)]

        pair_st = struct.Struct("<iiiq")
        trip_st = struct.Struct("<iiiiq")

        nstd = r32()
        blocks = {}
        for _ in range(nstd):
            nlen = r32()
            bname = raw[pos:pos + nlen].decode("ascii")
            pos += nlen
            k, ell, nf = r32(), r32(), r32()
            min_q, max_q = r32(), r32()
            N_by_q = {}
            for q in range(min_q, max_q + 1):
                nnz = r64()
                recs = list(pair_st.iter_unpack(raw[pos:pos + 20 * nnz])) if nnz > 0 else []
                pos += 20 * nnz
                N_by_q[q] = recs
            blocks[bname] = {"name": bname, "k": k, "ell": ell, "nf": nf, "min_q": min_q, "max_q": max_q, "N_by_q": N_by_q}

        nloc = r32()
        locs = {}
        for _ in range(nloc):
            nlen = r32()
            lname = raw[pos:pos + nlen].decode("ascii")
            pos += nlen
            k, ell_w, ell, nwf, nf = r32(), r32(), r32(), r32(), r32()
            wfmasks = []
            for _ in range(nwf):
                wfmasks.append(list(struct.unpack_from(f"<{ell_w}i", raw, pos)))
                pos += 4 * ell_w
            n_min_q, n_max_q = r32(), r32()
            N_by_q = {}
            for q in range(n_min_q, n_max_q + 1):
                nnz = r64()
                recs = list(pair_st.iter_unpack(raw[pos:pos + 20 * nnz])) if nnz > 0 else []
                pos += 20 * nnz
                N_by_q[q] = recs
            t_min_q, t_max_q = r32(), r32()
            T_by_q = {}
            for q in range(t_min_q, t_max_q + 1):
                nnz = r64()
                recs = list(trip_st.iter_unpack(raw[pos:pos + 24 * nnz])) if nnz > 0 else []
                pos += 24 * nnz
                T_by_q[q] = recs
            locs[lname] = {
                "name": lname, "k": k, "ell_w": ell_w, "ell": ell,
                "nwf": nwf, "wfmasks": wfmasks, "nf": nf,
                "N_by_q": N_by_q, "T_by_q": T_by_q,
            }
        assert pos == len(raw)

    return {
        "s": s, "t": t, "m": m, "gq": gq, "comp_map": comp_map,
        "nz_rows": nz_rows, "blocks": blocks, "locs": locs, "cpp_summary": cpp_line,
    }
