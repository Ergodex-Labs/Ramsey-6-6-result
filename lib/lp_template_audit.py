#!/usr/bin/env python3
"""
From-scratch structural audit of the ancestor-LP templates (stdlib only).

Every LP certificate is an exact dual certificate over a template
    (var_names, lb, ub, A_eq, b_eq, A_le, b_le, A_ge, b_ge).
The dual check proves that a facet holds on the template's feasible region. That says something about
graphs only if the feasible region contains the TRUE VECTOR of every (s,t,n)-graph G, i.e. the vector
obtained by giving every variable its combinatorial meaning:

    x_d          #vertices of degree d
    ep_d/em_d    sum over degree-d vertices v of e(N(v)) / e(M(v))            (M(v) = non-neighbourhood)
    tpK_d/tmK_d  sum over degree-d vertices of #triples in N(v) / M(v) with exactly K non-edges
    e, T0..T3    #edges, #triples with 0..3 edges
    N6 N5 N4c N4w N3t N3s N3p N2m N2p N1 N0   #induced 4-vertex subgraphs
    r_k / q_k    #edges / #non-edges uv of class (deg pair {d1,d2}, c = |N(u) & N(v)|) resp. (deg pair, b)
    S_rr_X, S_bb_X, S_mix_X   sum over edges (X=R) / non-edges (X=B) uv of edges inside rr / bb / private regions
    pw{p,m}_d_eK / _mid, pwe.., pwt3.., pwt0..   degree-d vertices split by exact edge count of N(v) / M(v)
    r24_{p,m}_..{w,e,t3,t0}{s,o}                 vertices with a 24-vertex N(v) / M(v), split by edge/t0 rule

`audit_template` proves, with no trust in whoever generated the template, that:
  1. the template is well formed (unique canonical ASCII names, no duplicate or out-of-range matrix entries, exact rationals);
  2. every variable belongs to one of the families above;
  3. the degree range contains every degree a real (s,t,n)-graph can have;
  4. the pair classes are well defined, pairwise distinct, and contain every class a real graph can realise;
  5. lower bounds are 0 and upper bounds are at least the trivial counting bound (only the bounds of `e` may be
     tighter - those are checked against the verified registry by the caller when active);
  6. the slice variables partition the vertices (all extreme slices of the Angeltveit-McKay table plus `mid`);
  7. EVERY equality row is (a scalar multiple of) an identity regenerated here from first principles by double
     counting - or the trivial row 0 = 0.
It also provides the validators for the inequality-row families not covered by registry-based checks
(`S_*` rows, 4-vertex/triple rows). Together with `lp_primal_dual_audit.py` this ensures every active
constraint used by an LP dual certificate holds for every real (s,t,n)-graph.
"""
from fractions import Fraction
from itertools import combinations
from math import comb
import re

if not __debug__:  # pragma: no cover
    raise RuntimeError("This verifier relies on assert statements; do not run Python with -O / PYTHONOPTIMIZE.")


def _req(cond, msg):
    if not cond:
        raise AssertionError("LP template audit: " + msg)


_RE_EXACT = re.compile(r"-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?")


def _exact(v, what="value") -> Fraction:
    """A JSON integer or a string 'p' / 'p/q' in plain ASCII digits - nothing else (no floats, '+', spaces,
    underscores, leading zeros, non-ASCII digits or zero denominators). Same grammar as exact_rational_dual.parse_exact."""
    if isinstance(v, int) and not isinstance(v, bool):
        return Fraction(v)
    _req(isinstance(v, str) and _RE_EXACT.fullmatch(v) is not None, f"{what}: {v!r} is not a canonical exact rational token")
    num, _, den = v.partition("/")
    return Fraction(int(num), int(den) if den else 1)


def _is_int(v) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def ramsey_ub(R_up: dict, a: int, b: int) -> int:
    """Upper bound on R(a,b) from the verified registry (exact trivial values for a or b <= 2)."""
    if a <= 1 or b <= 1:
        return 1
    if a == 2:
        return b
    if b == 2:
        return a
    v = R_up.get((a, b), R_up.get((b, a)))
    _req(v is not None, f"no verified upper bound on R({a},{b}) available")
    return int(v)


# ---------------------------------------------------------------------------
# 4-vertex multiplicity tables, by brute force over all 64 labelled graphs on 4 vertices
# ---------------------------------------------------------------------------
N_NAMES = {(6, (3, 3, 3, 3)): "N6", (5, (2, 2, 3, 3)): "N5", (4, (2, 2, 2, 2)): "N4c", (4, (1, 2, 2, 3)): "N4w",
           (3, (0, 2, 2, 2)): "N3t", (3, (1, 1, 1, 3)): "N3s", (3, (1, 1, 2, 2)): "N3p", (2, (1, 1, 1, 1)): "N2m",
           (2, (0, 1, 1, 2)): "N2p", (1, (0, 0, 1, 1)): "N1", (0, (0, 0, 0, 0)): "N0"}
_PAIRS4 = list(combinations(range(4), 2))


def _build_tables():
    reps = {}
    for bits in range(64):
        adj = [[0] * 4 for _ in range(4)]
        for i, (a, b) in enumerate(_PAIRS4):
            if (bits >> i) & 1:
                adj[a][b] = adj[b][a] = 1
        nm = N_NAMES[(sum(map(sum, adj)) // 2, tuple(sorted(map(sum, adj))))]
        reps.setdefault(nm, adj)
    assert len(reps) == 11
    wv = {}
    wp = {}
    for nm, adj in reps.items():
        for v in range(4):
            oth = [u for u in range(4) if u != v]
            dv = sum(adj[v][u] for u in oth)
            k = sum(1 for a, b in combinations(oth, 2) if not adj[a][b])
            if dv == 3:
                wv.setdefault(("p", k), {}).setdefault(nm, 0)
                wv[("p", k)][nm] += 1
            if dv == 0:
                wv.setdefault(("m", k), {}).setdefault(nm, 0)
                wv[("m", k)][nm] += 1
        for u, v in _PAIRS4:
            a, b = [w for w in range(4) if w not in (u, v)]
            reg = lambda w: {(1, 1): "c", (1, 0): "pu", (0, 1): "pv", (0, 0): "n"}[(adj[u][w], adj[v][w])]
            ra, rb = sorted([reg(a), reg(b)])
            pat = {("c", "c"): "cc", ("n", "n"): "nn", ("pu", "pu"): "pp", ("pv", "pv"): "pp", ("c", "n"): "cn",
                   ("c", "pu"): "cp", ("c", "pv"): "cp", ("n", "pu"): "np", ("n", "pv"): "np", ("pu", "pv"): "p1p2"}[(ra, rb)]
            key = (adj[u][v], pat, adj[a][b])
            wp.setdefault(key, {}).setdefault(nm, 0)
            wp[key][nm] += 1
    return sorted(reps), wv, wp


N_TYPES, _WV, _WP = _build_tables()

_SIZE = {"cc": lambda C, P1, P2, Nn: comb(C, 2), "nn": lambda C, P1, P2, Nn: comb(Nn, 2),
         "pp": lambda C, P1, P2, Nn: comb(P1, 2) + comb(P2, 2), "cn": lambda C, P1, P2, Nn: C * Nn,
         "cp": lambda C, P1, P2, Nn: C * (P1 + P2), "np": lambda C, P1, P2, Nn: Nn * (P1 + P2),
         "p1p2": lambda C, P1, P2, Nn: P1 * P2}
_SVAR = {("cc", 1): "S_rr_R", ("nn", 1): "S_bb_R", ("pp", 1): "S_mix_R", ("cc", 0): "S_rr_B", ("nn", 0): "S_bb_B", ("pp", 0): "S_mix_B"}

_RE_DEG = re.compile(r"(x|ep|em)_(\d+)$")
_RE_TRI = re.compile(r"t([pm])([0-3])_(\d+)$")
_RE_CLS = re.compile(r"([rq])_(\d+)$")
_RE_PW = re.compile(r"pw(e|t3|t0)?([pm])_(\d+)_(e\d+|mid)$")
_RE_R24 = re.compile(r"(r24_([pm])_(?:\d+_\d+_)?)(w|e|t3|t0)([so])$")


def edge_class_regions(n, cls):
    (d1, d2), c = cls
    return c, d1 - 1 - c, d2 - 1 - c, n - d1 - d2 + c          # |CN|, |P1|, |P2|, |CNN|


def nonedge_class_regions(n, cls):
    (d1, d2), b = cls
    c = b - (n - 2) + d1 + d2
    return c, d1 - c, d2 - c, b


def _parse_rows(mat, vn, n_rows_expected, what):
    if not mat:
        _req(n_rows_expected == 0, f"{what}: matrix missing but {n_rows_expected} right-hand sides given")
        return []
    _req(len(mat["shape"]) == 2 and all(_is_int(x) for x in mat["shape"]), f"{what}: malformed shape")
    nr, nc = mat["shape"]
    _req(nr == n_rows_expected and nc == len(vn), f"{what}: shape {mat['shape']} inconsistent with {n_rows_expected} rows x {len(vn)} variables")
    rows = [dict() for _ in range(nr)]
    seen = set()
    for trip in mat.get("triplets", []):
        _req(len(trip) == 3, f"{what}: malformed triplet")
        r, c, v = trip
        _req(isinstance(r, int) and isinstance(c, int) and not isinstance(r, bool) and not isinstance(c, bool)
             and 0 <= r < nr and 0 <= c < nc, f"{what}: index out of range ({r},{c})")
        _req((r, c) not in seen, f"{what}: duplicate entry at ({r},{c})")
        seen.add((r, c))
        fv = _exact(v, what)
        if fv != 0:
            rows[r][c] = fv
    return rows


def _infer_classes(vn, eq_rows, n):
    """Read the pair-class meaning (d1,d2,c) of every r_k / (d1,d2,b) of every q_k off the incidence rows.
    Correctness is enforced afterwards by requiring every equality row to coincide with an identity regenerated
    from this very class map."""
    is_r = [bool(re.fullmatch(r"r_\d+", x)) for x in vn]
    is_q = [bool(re.fullmatch(r"q_\d+", x)) for x in vn]
    deg_of = {}
    for j, x in enumerate(vn):
        m = _RE_DEG.fullmatch(x)
        if m:
            deg_of[j] = (m.group(1), int(m.group(2)))
    rmult, qmult, rc, qb = {}, {}, {}, {}
    for row in eq_rows:
        xs = [j for j in row if deg_of.get(j, ("", 0))[0] == "x"]
        eps = [j for j in row if deg_of.get(j, ("", 0))[0] == "ep"]
        ems = [j for j in row if deg_of.get(j, ("", 0))[0] == "em"]
        rs = [j for j in row if is_r[j]]
        qs = [j for j in row if is_q[j]]
        n_other = len(row) - len(xs) - len(eps) - len(ems) - len(rs) - len(qs)
        if n_other:
            continue
        if len(xs) == 1 and not eps and not ems:
            d = deg_of[xs[0]][1]
            if rs and not qs and row[xs[0]] == -d:
                for j in rs:
                    rmult.setdefault(j, {})[d] = row[j]
            if qs and not rs and row[xs[0]] == -(n - 1 - d):
                for j in qs:
                    qmult.setdefault(j, {})[d] = row[j]
        if len(eps) == 1 and rs and not qs and not xs and not ems and row[eps[0]] == -2:
            d = deg_of[eps[0]][1]
            for j in rs:
                rc.setdefault(j, {})[d] = row[j]
        if len(ems) == 1 and qs and not rs and len(xs) == 1 and not eps and row[ems[0]] == 2:
            d = deg_of[ems[0]][1]
            for j in qs:
                qb.setdefault(j, {})[d] = row[j]
    out = []
    for mult, par, flag, what in ((rmult, rc, is_r, "r"), (qmult, qb, is_q, "q")):
        cls = {}
        for j in range(len(vn)):
            if not flag[j]:
                continue
            md = mult.get(j)
            _req(md is not None, f"class variable {vn[j]} has no incidence row")
            _req(all(v in (1, 2) for v in md.values()), f"class variable {vn[j]}: bad multiplicities {md}")
            dl = sorted(d for d, v in md.items() for _ in range(int(v)))
            _req(len(dl) == 2, f"class variable {vn[j]}: endpoints {dl} are not a pair")
            vals = {par.get(j, {}).get(d, Fraction(0)) / md[d] for d in md}
            _req(len(vals) == 1, f"class variable {vn[j]}: inconsistent common-(non)neighbour count")
            val = vals.pop()
            _req(val.denominator == 1 and val >= 0, f"class variable {vn[j]}: non-integral parameter {val}")
            key = ((dl[0], dl[1]), int(val))
            _req(key not in cls, f"two class variables with the same meaning {key}")
            cls[key] = j
        out.append(cls)
    return out[0], out[1]


def _generate_identities(vn, col, st, n, ds, rcls, qcls):
    """All first-principles identities expressible in the template's variables."""
    table = {}

    def add(tag, named, rhs=0):
        row = {}
        for k, v in named.items():
            if v == 0:
                continue
            j = col.get(k) if isinstance(k, str) else k
            if j is None:
                return
            row[j] = row.get(j, 0) + Fraction(v)
        row = {j: v for j, v in row.items() if v != 0}
        if not row:
            return
        items = sorted(row.items())
        lead = items[0][1]
        table[(tuple((j, v / lead) for j, v in items), Fraction(rhs) / lead)] = tag

    X = lambda d: f"x_{d}"
    add("sum_d x_d = n", {X(d): 1 for d in ds}, n)
    add("sum_d d x_d = 2e", {**{X(d): d for d in ds}, "e": -2})
    add("sum_d ep_d = 3 T3", {**{f"ep_{d}": 1 for d in ds}, "T3": -3})
    add("sum_d em_d = T1", {**{f"em_{d}": 1 for d in ds}, "T1": -1})
    r = {"T2": -1}
    for d in ds:
        r[X(d)] = comb(d, 2); r[f"ep_{d}"] = -1
    add("non-adjacent pairs inside N(v) = T2", r)
    r = {"T0": -3}
    for d in ds:
        r[X(d)] = comb(n - 1 - d, 2); r[f"em_{d}"] = -1
    add("non-adjacent pairs inside M(v) = 3 T0", r)
    r = {}
    for d in ds:
        r[X(d)] = d * (2 * d - n); r[f"ep_{d}"] = -2; r[f"em_{d}"] = 2
    add("e(n-2) = T1 + 2 T2 + 3 T3", r)
    add("sum of 4-vertex counts = C(n,4)", {nm: 1 for nm in N_TYPES}, comb(n, 4))
    for side in "pm":
        for k in range(4):
            r = {f"t{side}{k}_{d}": 1 for d in ds}
            for nm, w in _WV.get((side, k), {}).items():
                r[nm] = r.get(nm, 0) - w
            add(f"sum_d t{side}{k}_d = 4-vertex counts", r)
    for d in ds:
        m = n - 1 - d
        add("triples in N(v)", {**{f"tp{k}_{d}": 1 for k in range(4)}, X(d): -comb(d, 3)})
        add("edges in triples of N(v)", {f"tp0_{d}": 3, f"tp1_{d}": 2, f"tp2_{d}": 1, f"ep_{d}": -(d - 2)})
        add("triples in M(v)", {**{f"tm{k}_{d}": 1 for k in range(4)}, X(d): -comb(m, 3)})
        add("edges in triples of M(v)", {f"tm0_{d}": 3, f"tm1_{d}": 2, f"tm2_{d}": 1, f"em_{d}": -(m - 2)})
        r5 = {X(d): -d}; r7 = {f"ep_{d}": -2}; r9 = {}
        for ((d1, d2), c), j in rcls.items():
            mult = (d1 == d) + (d2 == d)
            if mult:
                r5[j] = mult; r7[j] = mult * c
                r9[j] = (d2 - 1 - c if d1 == d else 0) + (d1 - 1 - c if d2 == d else 0)
        r6 = {X(d): -m}; r8 = {X(d): -m * (m - 1), f"em_{d}": 2}
        for ((d1, d2), b), j in qcls.items():
            mult = (d1 == d) + (d2 == d)
            if mult:
                c = b - (n - 2) + d1 + d2
                r6[j] = mult; r8[j] = mult * b; r9[j] = r9.get(j, 0) - mult * c
        # Class sums are valid only when the corresponding complete pair-class family is present.
        if rcls:
            add("edges at degree-d vertices", r5)
            add("2 e(N(v)) = sum of common-neighbour counts", r7)
        if qcls:
            add("non-edges at degree-d vertices", r6)
            add("2 e(M(v)) = |M|(|M|-1) - sum of common-non-neighbour counts", r8)
        if rcls and qcls:
            add("edges between N(v) and M(v), counted from both sides", r9)
    for alpha, cls, regions in ((1, rcls, edge_class_regions), (0, qcls, nonedge_class_regions)):
        for pat, f in _SIZE.items():
            if (pat, alpha) in _SVAR:
                sv = _SVAR[(pat, alpha)]
                r = {sv: 1}
                for nm, w in _WP.get((alpha, pat, 1), {}).items():
                    r[nm] = r.get(nm, 0) - w
                add(f"{sv} in 4-vertex counts", r)
            if not cls:
                continue
            sizes = {j: f(*regions(n, key)) for key, j in cls.items()}
            r = dict(sizes)
            for beta in (0, 1):
                for nm, w in _WP.get((alpha, pat, beta), {}).items():
                    r[nm] = r.get(nm, 0) - w
            add(f"pairs in regions '{pat}' of {'edges' if alpha else 'non-edges'}", r)
            if (pat, alpha) in _SVAR:
                sv = _SVAR[(pat, alpha)]
                r = dict(sizes); r[sv] = -1
                for nm, w in _WP.get((alpha, pat, 0), {}).items():
                    r[nm] = r.get(nm, 0) - w
                add(f"non-adjacent pairs in regions '{pat}' of {'edges' if alpha else 'non-edges'}", r)
    groups = {}
    for x in vn:
        m_ = re.fullmatch(r"pw([pm])_(\d+)_(e\d+|mid)", x)
        if m_:
            groups.setdefault((m_.group(1), int(m_.group(2))), set()).add(m_.group(3))
    for (side, d), sls in groups.items():
        add("slice counts", {X(d): -1, **{f"pw{side}_{d}_{sl}": 1 for sl in sls}})
        r = {f"e{side}_{d}": -1}
        for sl in sls:
            if sl == "mid":
                r[f"pwe{side}_{d}_mid"] = 1
            else:
                r[f"pw{side}_{d}_{sl}"] = int(sl[1:])
        add("slice edges", r)
        add("slice triangles", {f"t{side}0_{d}": -1, **{f"pwt3{side}_{d}_{sl}": 1 for sl in sls}})
        add("slice independent triples", {f"t{side}3_{d}": -1, **{f"pwt0{side}_{d}_{sl}": 1 for sl in sls}})
    for x in vn:
        m_ = re.fullmatch(r"(r24_([pm])_(?:\d+_\d+_)?)ws", x)
        if m_:
            pref, side = m_.group(1), m_.group(2)
            d = 24 if side == "p" else n - 25
            add("24-vertex split counts", {X(d): -1, pref + "ws": 1, pref + "wo": 1})
            add("24-vertex split edges", {f"e{side}_{d}": -1, pref + "es": 1, pref + "eo": 1})
            add("24-vertex split triangles", {f"t{side}0_{d}": -1, pref + "t3s": 1, pref + "t3o": 1})
            add("24-vertex split independent triples", {f"t{side}3_{d}": -1, pref + "t0s": 1, pref + "t0o": 1})
    return table


def audit_template(tmpl: dict, st, n: int, R_up: dict, slice_ext_keys, mid_ranges: dict) -> dict:
    """Run structural checks 1-7; raise AssertionError on any failure."""
    s, t = st
    _req(_is_int(s) and _is_int(t) and _is_int(n), "s, t, n must be integers")
    vn = tmpl["var_names"]
    nv = tmpl["n_vars"]
    _req(_is_int(nv) and len(vn) == nv and len(tmpl["lb"]) == nv and len(tmpl["ub"]) == nv, "inconsistent variable counts")
    _req(all(isinstance(x, str) for x in vn) and len(set(vn)) == nv, "variable names are not unique strings")
    for x in vn:
        _req(re.fullmatch(r"[A-Za-z0-9_]+", x) is not None and all(tok == str(int(tok)) for tok in re.findall(r"[0-9]+", x)),
             f"variable name {x!r} is not canonical ASCII")
    col = {x: j for j, x in enumerate(vn)}
    eq_rows = _parse_rows(tmpl.get("A_eq"), vn, len(tmpl.get("b_eq", [])), "A_eq")
    _parse_rows(tmpl.get("A_le"), vn, len(tmpl.get("b_le", [])), "A_le")
    _parse_rows(tmpl.get("A_ge"), vn, len(tmpl.get("b_ge", [])), "A_ge")

    # 2 + 3: variable families and degree range
    ds = sorted(int(x.split("_")[1]) for x in vn if x.startswith("x_"))
    _req(ds, "no degree variables")
    d_min = max(0, n - ramsey_ub(R_up, s, t - 1))
    d_max = min(n - 1, ramsey_ub(R_up, s - 1, t) - 1)
    _req(d_min <= d_max, f"empty degree range [{d_min},{d_max}]: no R({s},{t},{n})-graph exists")
    _req(set(range(d_min, d_max + 1)) <= set(ds), f"degree range {ds[0]}..{ds[-1]} does not cover [{d_min},{d_max}]")
    ds_set = set(ds)
    c2, c3, c4 = comb(n, 2), comb(n, 3), comb(n, 4)
    ext_by_size = {}
    for sz, ek in slice_ext_keys:
        ext_by_size.setdefault(int(sz), set()).add(int(ek))
    pw_groups = {}
    natural = [None] * nv
    for j, x in enumerate(vn):
        m = _RE_DEG.fullmatch(x)
        if m:
            d = int(m.group(2))
            _req(d in ds_set, f"{x}: degree without x-variable")
            natural[j] = {"x": n, "ep": n * comb(d, 2), "em": n * comb(n - 1 - d, 2)}[m.group(1)]
            continue
        m = _RE_TRI.fullmatch(x)
        if m:
            d = int(m.group(3))
            _req(d in ds_set, f"{x}: degree without x-variable")
            natural[j] = n * comb(d if m.group(1) == "p" else n - 1 - d, 3)
            continue
        if x == "e":
            continue
        if x in ("T0", "T1", "T2", "T3"):
            natural[j] = c3
            continue
        if x in N_TYPES:
            natural[j] = 0 if ((x == "N6" and s <= 4) or (x == "N0" and t <= 4)) else c4
            continue
        if _RE_CLS.fullmatch(x):
            natural[j] = c2
            continue
        if x in _SVAR.values():
            natural[j] = 6 * c4
            continue
        m = _RE_PW.fullmatch(x)
        if m:
            kind, side, d, sl = m.group(1), m.group(2), int(m.group(3)), m.group(4)
            _req(d in ds_set, f"{x}: degree without x-variable")
            _req(kind != "e" or sl == "mid", f"{x}: edge-sum variable only exists for the mid slice")
            sz = d if side == "p" else n - 1 - d
            natural[j] = {None: n, "e": n * comb(sz, 2), "t3": n * comb(sz, 3), "t0": n * comb(sz, 3)}[kind]
            if kind is None:
                pw_groups.setdefault((side, d), set()).add(sl)
            continue
        m = _RE_R24.fullmatch(x)
        if m:
            natural[j] = {"w": n, "e": n * 276, "t3": n * 2024, "t0": n * 2024}[m.group(3)]
            continue
        _req(False, f"variable {x!r} does not belong to any known family")

    # 5: bounds
    for j, x in enumerate(vn):
        lbj, ubj = _exact(tmpl["lb"][j], f"lb of {x}"), _exact(tmpl["ub"][j], f"ub of {x}")
        _req(lbj <= ubj, f"lb > ub for {x}")
        if x == "e":
            continue
        _req(lbj == 0, f"non-zero lower bound on {x}")
        _req(ubj >= natural[j], f"upper bound {ubj} on {x} is below the trivial counting bound {natural[j]}")

    # 6: slices partition the degree-d vertices
    for (side, d), sls in pw_groups.items():
        sub = (s - 1, t) if side == "p" else (s, t - 1)
        sz = d if side == "p" else n - 1 - d
        _req(sub in ((4, 5), (5, 4)) and sz in mid_ranges and sz in ext_by_size,
             f"slice variables for degree {d} side {side}: region is not a (4,5)-type graph with verified slices")
        want = {(comb(sz, 2) - ek) if sub == (5, 4) else ek for ek in ext_by_size[sz]}
        got = {int(sl[1:]) for sl in sls if sl != "mid"}
        _req(got == want and "mid" in sls, f"slice variables for degree {d} side {side} do not partition: {sorted(got)} vs {sorted(want)}")

    # 4: pair classes
    rcls, qcls = _infer_classes(vn, eq_rows, n)
    R_e = (ramsey_ub(R_up, s - 2, t) - 1, ramsey_ub(R_up, s - 1, t - 1) - 1, ramsey_ub(R_up, s, t - 1) - 1)
    R_n = (ramsey_ub(R_up, s - 1, t) - 1, ramsey_ub(R_up, s - 1, t - 1) - 1, ramsey_ub(R_up, s, t - 2) - 1)
    for key in rcls:
        _req(min(edge_class_regions(n, key)) >= 0 and set(key[0]) <= ds_set, f"edge class {key} has a negative region or unknown degree")
    for key in qcls:
        _req(min(nonedge_class_regions(n, key)) >= 0 and set(key[0]) <= ds_set, f"non-edge class {key} has a negative region or unknown degree")
    if rcls or qcls:
        real_ds = list(range(d_min, d_max + 1))
        for i, d1 in enumerate(real_ds):
            for d2 in real_ds[i:]:
                for c in range(0, min(d1, d2)):
                    C, P1, P2, Nn = edge_class_regions(n, ((d1, d2), c))
                    if min(P1, P2, Nn) >= 0 and C <= R_e[0] and max(P1, P2) <= R_e[1] and Nn <= R_e[2]:
                        _req(not rcls or ((d1, d2), c) in rcls, f"edge class {(d1, d2, c)} can occur but has no variable")
                for c in range(0, min(d1, d2) + 1):
                    b = n - 2 - d1 - d2 + c
                    if b < 0:
                        continue
                    if c <= R_n[0] and max(d1 - c, d2 - c) <= R_n[1] and b <= R_n[2]:
                        _req(not qcls or ((d1, d2), b) in qcls, f"non-edge class {(d1, d2, b)} can occur but has no variable")

    # 7: every equality row is a regenerated identity
    table = _generate_identities(vn, col, st, n, ds, rcls, qcls)
    b_eq = [_exact(v, "b_eq") for v in tmpl.get("b_eq", [])]
    for i, row in enumerate(eq_rows):
        row = {j: v for j, v in row.items() if v != 0}
        if not row:
            _req(b_eq[i] == 0, f"equality row {i} reads 0 = {b_eq[i]}")
            continue
        items = sorted(row.items())
        lead = items[0][1]
        key = (tuple((j, v / lead) for j, v in items), b_eq[i] / lead)
        _req(key in table, f"equality row {i} is not a recognised counting identity: "
             + " + ".join(f"{v}*{vn[j]}" for j, v in items[:8]) + (" ..." if len(items) > 8 else "") + f" = {b_eq[i]}")
    return {"ds": ds, "rcls": rcls, "qcls": qcls, "rname": {vn[j]: k for k, j in rcls.items()},
            "qname": {vn[j]: k for k, j in qcls.items()}, "n_identities": len(table)}


# ---------------------------------------------------------------------------
# Inequality-row families not covered by registry-based checks
# ---------------------------------------------------------------------------
_S_SPEC = {
    "S_rr_R": ("r", lambda s, t: (s - 2, t), lambda C, P1, P2, Nn: (C,)),
    "S_bb_R": ("r", lambda s, t: (s, t - 1), lambda C, P1, P2, Nn: (Nn,)),
    "S_mix_R": ("r", lambda s, t: (s - 1, t - 1), lambda C, P1, P2, Nn: (P1, P2)),
    "S_rr_B": ("q", lambda s, t: (s - 1, t), lambda C, P1, P2, Nn: (C,)),
    "S_bb_B": ("q", lambda s, t: (s, t - 2), lambda C, P1, P2, Nn: (Nn,)),
    "S_mix_B": ("q", lambda s, t: (s - 1, t - 1), lambda C, P1, P2, Nn: (P1, P2)),
}


def validate_S_row(kind: str, rdict: dict, bval, tinfo: dict, st, n: int, eb_of) -> None:
    """a*S + sum_k beta_k*class_k (<= or >=) 0 must follow from per-pair edge bounds of the regions."""
    s, t = st
    svars = [k for k in rdict if k in _S_SPEC]
    _req(len(svars) == 1 and bval == 0, f"malformed S row {sorted(rdict)[:6]}")
    sv = svars[0]
    ckind, sub_fn, pick = _S_SPEC[sv]
    names = tinfo["rname"] if ckind == "r" else tinfo["qname"]
    _req(names, f"S row for {sv}: the template has no {'edge' if ckind == 'r' else 'non-edge'} class variables")
    regions = edge_class_regions if ckind == "r" else nonedge_class_regions
    others = set(rdict) - {sv}
    _req(others <= set(names), f"S row for {sv} mixes in foreign variables {sorted(others - set(names))[:4]}")
    a = rdict[sv]
    _req(a != 0 and kind in ("le", "ge"), "malformed S row")
    upper = (kind == "le") == (a > 0)
    sub_s, sub_t = sub_fn(s, t)
    for name, key in names.items():
        g = -rdict.get(name, Fraction(0)) / a
        lo = hi = 0
        for size in pick(*regions(n, key)):
            l, h = eb_of(sub_s, sub_t, size)
            lo += l; hi += h
        if upper:
            _req(g >= hi, f"{sv} upper row: class {key} has coefficient {g} < max edges {hi}")
        else:
            _req(g <= lo, f"{sv} lower row: class {key} has coefficient {g} > min edges {lo}")


def validate_NT_row(kind: str, rdict: dict, bval, st, R_up: dict) -> None:
    """alpha*N_x - beta*T_y <= 0, justified by extension counting: mult*N_x <= K*T_y.

    Every rule is proved by counting extensions of a T_y-triple to an N_x-quadruple:
      (N6 ,T3): K3 + v in CN(a,b,c) [R(s-3,t)-1]                   => 4*N6  <= (R(s-3,t)-1)*T3
      (N5 ,T3): K3 + v adjacent to 2 of {a,b,c} [3*(R(s-2,t)-2)]   => 2*N5  <= 3*(R(s-2,t)-2)*T3
      (N5 ,T2): P3 + v in CN(a,b,c) [R(s-2,t)-1]                   => 2*N5  <= (R(s-2,t)-1)*T2
      (N4c,T2): P3 (a-b-c) + v in CN(a,c) cap M(b) [R(s-1,t-1)-1]  => 4*N4c <= (R(s-1,t-1)-1)*T2
      (N4w,T3): K3 + v adj to 1 of {a,b,c} [3*(R(s-1,t-1)-1)]      => 1*N4w <= 3*(R(s-1,t-1)-1)*T3
      (N4w,T2): P3 (x-a-y) + v in CN(a,x)\\N(y) or sym             => 2*N4w <= 2*(R(s-2,t-1)-1)*T2
      (N4w,T1): K2+K1 (ab,w) + v in CN(a,b) [R(s-2,t)-1]           => 1*N4w <= (R(s-2,t)-1)*T1
      (N3t,T1): K2+K1 (ab,w) + v in CN(a,b) cap M(w) [R(s-2,t-1)-1]=> 3*N3t <= (R(s-2,t-1)-1)*T1
      (N3s,T2): P3 (a-c-b) + v in N(c) cap M(a) cap M(b)           => 3*N3s <= (R(s-1,t-2)-1)*T2
      (N2m,T1): K2+K1 (ab,u) + v in N(u) cap M(a) cap M(b)         => 4*N2m <= (R(s-1,t-1)-1)*T1
      (N2p,T2): P3 (b-a-c) + v in M(a) cap M(b) cap M(c)           => 1*N2p <= (R(s,t-2)-1)*T2
      (N2p,T1): K2+K1 (ab,u) + v in (N(a)\\N(b) or N(b)\\N(a)) cap M(u) => 2*N2p <= 2*(R(s-1,t-2)-1)*T1
      (N1 ,T1): K2+K1 (ab,u) + v in M(a) cap M(b) cap M(u)         => 2*N1  <= (R(s,t-2)-1)*T1
      (N0 ,T0): I3 + v in M(a) cap M(b) cap M(c) [R(s,t-3)-1]      => 4*N0  <= (R(s,t-3)-1)*T0
    """
    s, t = st
    R = lambda a, b: ramsey_ub(R_up, a, b)
    _req(len(rdict) == 2 and bval == 0, f"malformed 4-vertex/triple row {sorted(rdict)}")
    nx = [k for k in rdict if k in N_TYPES]
    ty = [k for k in rdict if k in ("T0", "T1", "T2", "T3")]
    _req(len(nx) == 1 and len(ty) == 1, f"malformed 4-vertex/triple row {sorted(rdict)}")
    sgn = 1 if kind == "le" else -1
    alpha, beta = sgn * rdict[nx[0]], -sgn * rdict[ty[0]]
    _req(alpha > 0 and beta > 0, f"4-vertex/triple row has the wrong orientation {rdict}")
    rules = {
        ("N6", "T3"): (4, R(s - 3, t) - 1),
        ("N5", "T3"): (2, 3 * (R(s - 2, t) - 2)),
        ("N5", "T2"): (2, R(s - 2, t) - 1),
        ("N4c", "T2"): (4, R(s - 1, t - 1) - 1),
        ("N4w", "T3"): (1, 3 * (R(s - 1, t - 1) - 1)),
        ("N4w", "T2"): (2, 2 * (R(s - 2, t - 1) - 1)),
        ("N4w", "T1"): (1, R(s - 2, t) - 1),
        ("N3t", "T1"): (3, R(s - 2, t - 1) - 1),
        ("N3s", "T2"): (3, R(s - 1, t - 2) - 1),
        ("N2m", "T1"): (4, R(s - 1, t - 1) - 1),
        ("N2p", "T2"): (1, R(s, t - 2) - 1),
        ("N2p", "T1"): (2, 2 * (R(s - 1, t - 2) - 1)),
        ("N1", "T1"): (2, R(s, t - 2) - 1),
        ("N0", "T0"): (4, R(s, t - 3) - 1),
    }
    rule = rules.get((nx[0], ty[0]))
    _req(rule is not None, f"no justification known for a row relating {nx[0]} and {ty[0]}")
    mult, K = rule
    _req(K >= 0 and beta * mult >= alpha * K, f"row {alpha}*{nx[0]} <= {beta}*{ty[0]} is stronger than {mult}*{nx[0]} <= {K}*{ty[0]}")
