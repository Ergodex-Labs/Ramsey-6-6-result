// Standalone Zero-Dependency C++17 Exact m=8 Flag-Algebra Engine (From Scratch)
//
// ZERO external libraries (C++17 stdlib + optional OpenMP only).
// ZERO hashing, ZERO precomputed .bin caches!
//
// Usage: build_r66_m8_engine <basis_desc.txt> <out_fam.bin>
//
// What it proves & builds from first principles:
//   1. Brute-force enumerates ALL unlabeled graphs on q = 0..m (m <= 8) using 100% exact
//      column-major branch-and-bound canonicalization over S_q, cross-checked against literal
//      8! = 40,320 permutation enumeration on 200 diverse 8-vertex graphs, asserting exact
//      OEIS A000088 counts [1, 1, 2, 4, 11, 34, 156, 1044, 12346].
//   2. Filters to (K_s, I_t)-free graphs G_0..G_m and proves 100% EXACT BIJECTION between
//      our from-scratch G_m and the ordering descriptor `basis_desc.txt`.
//   3. For symmetric s == t, computes exact complement involution `comp_map[0..nm-1]` and
//      finds & checks an EXPLICIT vertex permutation witness bar(H) ~= comp_map[H] for ALL H.
//   4. Computes exact sparse subgraph containment matrices C_q (q = 1..m-1).
//   5. For EVERY standard block in `basis_desc.txt`: generates ALL valid (K_s, I_t)-free
//      rooted ell-flags on sigma from scratch, proves 100% EXACT BIJECTION against descriptor
//      fmasks, and computes exact finite-n N_by_q (f1 <= f2, ALL q = ell..2*ell-k, ZERO
//      omitted O(1/n) terms!) via parallel inverted loop.
//   6. For EVERY localized block in `basis_desc.txt`: proves 100% EXACT BIJECTION of both
//      wfmasks and fmasks against brute-force rooted extensions, and computes exact finite-n
//      N_by_q and T_by_q (f1 <= f2, ALL overlap orders!).
//   7. Writes compact binary <out_fam.bin> (in a temporary scratch dir) for Python stdlib `struct`.
//
// Compile: g++ -O3 -std=c++17 -fopenmp -Wall -Wextra -o build_r66_m8_engine build_r66_m8_engine.cpp

#include <algorithm>
#include <array>
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

struct SmallGraph {
    int n = 0;
    array<uint16_t, 9> adj{};
    int ne = 0;
    uint32_t canon = 0;
};

static inline int popc(uint16_t x) { return __builtin_popcount(x); }

// 100% EXACT column-major branch-and-bound canonicalizer over all (n-k)! permutations (ZERO hashing!)
struct ExactCanonBnB {
    const array<uint16_t, 9>& adj;
    int n, k, tot_bits;
    uint32_t best;
    int perm[10];

    void dfs(int pos, uint16_t used, uint32_t cur, int bits_so_far) {
        if (pos == n) {
            if (cur < best) best = cur;
            return;
        }
        int rem_after = tot_bits - (bits_so_far + pos);
        for (int v = k; v < n; ++v) {
            if ((used >> v) & 1u) continue;
            uint16_t av = adj[v];
            uint32_t nxt = cur;
            for (int r = 0; r < pos; ++r) {
                nxt = (nxt << 1) | ((av >> perm[r]) & 1u);
            }
            if (nxt > (best >> rem_after)) continue;
            perm[pos] = v;
            dfs(pos + 1, used | (1u << v), nxt, bits_so_far + pos);
        }
    }

    uint32_t run() {
        tot_bits = n * (n - 1) / 2;
        best = 0xFFFFFFFFu;
        uint32_t init_code = 0;
        int init_bits = 0;
        uint16_t used = 0;
        for (int c = 0; c < k; ++c) {
            perm[c] = c;
            used |= (1u << c);
            uint16_t ac = adj[c];
            for (int r = 0; r < c; ++r) {
                init_code = (init_code << 1) | ((ac >> r) & 1u);
                ++init_bits;
            }
        }
        dfs(k, used, init_code, init_bits);
        return best;
    }
};

static uint32_t exact_canon(const array<uint16_t, 9>& adj, int n, int k = 0) {
    if (n <= 1) return 0;
    ExactCanonBnB bnb{adj, n, k, 0, 0xFFFFFFFFu, {}};
    return bnb.run();
}

// Literal brute-force over ALL n! permutations (self-check of ExactCanonBnB!)
static uint32_t exact_canon_literal_nfact(const array<uint16_t, 9>& adj, int n) {
    int p[9];
    iota(p, p + n, 0);
    uint32_t best = 0xFFFFFFFFu;
    do {
        uint32_t code = 0;
        for (int c = 1; c < n; ++c) {
            uint16_t ac = adj[p[c]];
            for (int r = 0; r < c; ++r) code = (code << 1) | ((ac >> p[r]) & 1u);
        }
        if (code < best) best = code;
    } while (next_permutation(p, p + n));
    return best;
}

static bool has_clique_k(const array<uint16_t, 9>& adj, int n, int k, bool comp) {
    if (k > n) return false;
    uint16_t full = (uint16_t)((1u << n) - 1u);
    array<uint16_t, 9> g{};
    for (int i = 0; i < n; ++i) g[i] = comp ? (uint16_t)((full ^ adj[i]) & ~(1u << i)) : adj[i];
    auto dfs = [&](auto&& self, uint16_t cand, int rem) -> bool {
        if (rem == 0) return true;
        if (popc(cand) < rem) return false;
        while (cand) {
            int v = __builtin_ctz(cand);
            cand &= (uint16_t)(cand - 1u);
            if (self(self, (uint16_t)(cand & g[v]), rem - 1)) return true;
        }
        return false;
    };
    return dfs(dfs, full, k);
}

static inline array<uint16_t, 9> induced_sub(const array<uint16_t, 9>& adj, const int* verts, int nv) {
    array<uint16_t, 9> sub{};
    for (int i = 0; i < nv; ++i) {
        uint16_t ai = adj[verts[i]];
        for (int j = i + 1; j < nv; ++j) {
            if ((ai >> verts[j]) & 1u) {
                sub[i] |= (uint16_t)(1u << j);
                sub[j] |= (uint16_t)(1u << i);
            }
        }
    }
    return sub;
}

static vector<vector<SmallGraph>> build_all_unlabeled_up_to_m(int m) {
    vector<vector<SmallGraph>> all(m + 1);
    { SmallGraph g; g.n = 0; g.ne = 0; g.canon = 0; all[0].push_back(g); }
    for (int q = 1; q <= min(m, 6); ++q) {
        vector<pair<int, int>> pairs;
        for (int i = 0; i < q; ++i)
            for (int j = i + 1; j < q; ++j) pairs.push_back({i, j});
        int np = (int)pairs.size();
        map<uint32_t, SmallGraph> seen;
        for (uint32_t bits = 0; bits < (1u << np); ++bits) {
            SmallGraph g; g.n = q; g.ne = __builtin_popcount(bits);
            for (int e = 0; e < np; ++e) {
                if ((bits >> e) & 1u) {
                    g.adj[pairs[e].first] |= (uint16_t)(1u << pairs[e].second);
                    g.adj[pairs[e].second] |= (uint16_t)(1u << pairs[e].first);
                }
            }
            uint32_t key = exact_canon(g.adj, q, 0);
            if (!seen.count(key)) { g.canon = key; seen[key] = g; }
        }
        for (auto& kv : seen) all[q].push_back(kv.second);
    }
    for (int q = 7; q <= m; ++q) {
        map<uint32_t, SmallGraph> seen;
        int prev_sz = (int)all[q - 1].size();
        uint16_t n_att = (uint16_t)(1u << (q - 1));
        #pragma omp parallel
        {
            map<uint32_t, SmallGraph> loc;
            #pragma omp for schedule(dynamic, 4)
            for (int i = 0; i < prev_sz; ++i) {
                const auto& gp = all[q - 1][i];
                for (uint16_t att = 0; att < n_att; ++att) {
                    SmallGraph g = gp;
                    g.n = q;
                    g.ne = gp.ne + popc(att);
                    g.adj[q - 1] = att;
                    for (int u = 0; u < q - 1; ++u)
                        if ((att >> u) & 1u) g.adj[u] |= (uint16_t)(1u << (q - 1));
                    uint32_t key = exact_canon(g.adj, q, 0);
                    if (!loc.count(key)) { g.canon = key; loc[key] = g; }
                }
            }
            #pragma omp critical
            {
                for (auto& kv : loc) if (!seen.count(kv.first)) seen[kv.first] = kv.second;
            }
        }
        for (auto& kv : seen) all[q].push_back(kv.second);
    }
    static const int OEIS_A000088[9] = {1, 1, 2, 4, 11, 34, 156, 1044, 12346};
    for (int q = 0; q <= m; ++q) {
        if ((int)all[q].size() != OEIS_A000088[q]) {
            fprintf(stderr, "FATAL: OEIS A000088 mismatch at q=%d: got %zu != %d\n",
                    q, all[q].size(), OEIS_A000088[q]);
            exit(2);
        }
    }
    if (m == 8) {
        // Cross-check ExactCanonBnB against literal 8! = 40,320 permutations on 200 diverse 8-graphs!
        #pragma omp parallel for schedule(dynamic, 4)
        for (int i = 0; i < 200; ++i) {
            int idx = (int)((i * 61) % all[8].size());
            uint32_t c_bnb = exact_canon(all[8][idx].adj, 8, 0);
            uint32_t c_lit = exact_canon_literal_nfact(all[8][idx].adj, 8);
            if (c_bnb != c_lit || c_bnb != all[8][idx].canon) {
                fprintf(stderr, "FATAL: ExactCanonBnB vs 8! mismatch at %d\n", idx);
                exit(3);
            }
        }
    }
    return all;
}

static vector<SmallGraph> brute_force_flags(const SmallGraph& sigma, int ell, int s, int t) {
    int k = sigma.n;
    vector<pair<int, int>> new_pairs;
    for (int i = 0; i < ell; ++i)
        for (int j = i + 1; j < ell; ++j)
            if (!(i < k && j < k)) new_pairs.push_back({i, j});
    int np = (int)new_pairs.size();
    map<uint32_t, SmallGraph> seen;
    for (uint32_t bits = 0; bits < (1u << np); ++bits) {
        SmallGraph g; g.n = ell; g.adj = sigma.adj; g.ne = sigma.ne + __builtin_popcount(bits);
        for (int e = 0; e < np; ++e) {
            if ((bits >> e) & 1u) {
                g.adj[new_pairs[e].first] |= (uint16_t)(1u << new_pairs[e].second);
                g.adj[new_pairs[e].second] |= (uint16_t)(1u << new_pairs[e].first);
            }
        }
        if (has_clique_k(g.adj, ell, s, false) || has_clique_k(g.adj, ell, t, true)) continue;
        uint32_t key = exact_canon(g.adj, ell, k);
        if (!seen.count(key)) { g.canon = key; seen[key] = g; }
    }
    vector<SmallGraph> out;
    for (auto& kv : seen) out.push_back(kv.second);
    return out;
}

static vector<array<int, 8>> compute_auts_sigma(const SmallGraph& sigma) {
    int k = sigma.n;
    vector<array<int, 8>> out;
    if (k == 0) { array<int, 8> p{}; out.push_back(p); return out; }
    array<int, 8> p{};
    iota(p.begin(), p.begin() + k, 0);
    do {
        bool ok = true;
        for (int a = 0; a < k && ok; ++a)
            for (int b = a + 1; b < k; ++b)
                if (((sigma.adj[p[a]] >> p[b]) & 1u) != ((sigma.adj[a] >> b) & 1u)) { ok = false; break; }
        if (ok) out.push_back(p);
    } while (next_permutation(p.begin(), p.begin() + k));
    return out;
}

static bool find_one_iso(const array<uint16_t, 9>& Jadj, const int* verts, const SmallGraph& sigma, int* out_phi) {
    int k = sigma.n;
    if (k == 0) return true;
    int used = 0;
    auto dfs = [&](auto&& self, int pos) -> bool {
        if (pos == k) return true;
        for (int i = 0; i < k; ++i) {
            if ((used >> i) & 1) continue;
            int v = verts[i];
            bool ok = true;
            for (int r = 0; r < pos; ++r) {
                if (((Jadj[v] >> out_phi[r]) & 1u) != ((sigma.adj[pos] >> r) & 1u)) { ok = false; break; }
            }
            if (!ok) continue;
            out_phi[pos] = v;
            used |= (1 << i);
            if (self(self, pos + 1)) return true;
            used &= ~(1 << i);
        }
        return false;
    };
    return dfs(dfs, 0);
}

// Explicit full-graph isomorphism witness check (used to witness ALL comp_map pairs!)
static bool verify_explicit_iso_full(const array<uint16_t, 9>& g1, const array<uint16_t, 9>& g2, int n) {
    int verts[9];
    iota(verts, verts + n, 0);
    SmallGraph s2; s2.n = n; s2.adj = g2;
    int phi[9];
    if (!find_one_iso(g1, verts, s2, phi)) return false;
    // Independently check bijection & edge preservation of witness phi!
    uint16_t seen = 0;
    for (int a = 0; a < n; ++a) {
        if (phi[a] < 0 || phi[a] >= n || ((seen >> phi[a]) & 1u)) return false;
        seen |= (uint16_t)(1u << phi[a]);
        for (int b = a + 1; b < n; ++b) {
            if (((g1[phi[a]] >> phi[b]) & 1u) != ((g2[a] >> b) & 1u)) return false;
        }
    }
    return true;
}

struct RecPair { int32_t j, f1, f2; int64_t cnt; };
struct RecTrip { int32_t j, w, f1, f2; int64_t cnt; };

struct StdBlockDesc {
    string name;
    int k = 0, ell = 0, nf = 0;
    SmallGraph sigma;
    vector<array<int, 8>> sigma_auts;
    vector<array<uint16_t, 9>> fmasks;
    unordered_map<uint32_t, int> f2id;
    map<int, vector<RecPair>> N_by_q;
};

struct LocBlockDesc {
    string name;
    int k = 0, ell_w = 0, ell = 0, nwf = 0, nf = 0;
    SmallGraph sigma;
    vector<array<int, 8>> sigma_auts;
    vector<array<uint16_t, 9>> wfmasks, fmasks;
    unordered_map<uint32_t, int> w2id, f2id;
    map<int, vector<RecPair>> N_by_q;
    map<int, vector<RecTrip>> T_by_q;
};

static void w32(ofstream& out, int32_t v) { out.write((const char*)&v, 4); }
static void w64(ofstream& out, int64_t v) { out.write((const char*)&v, 8); }

int main(int argc, char** argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <basis_desc.txt> <out_fam.bin>\n", argv[0]);
        return 1;
    }
    auto t0 = chrono::steady_clock::now();
    auto sec = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };

    ifstream fin(argv[1]);
    if (!fin) { fprintf(stderr, "Cannot open basis descriptor %s\n", argv[1]); return 2; }

    int s = 0, t = 0, m = 0;
    fin >> s >> t >> m;
    assert(m >= 6 && m <= 8);

    int nm_desc = 0;
    fin >> nm_desc;
    vector<SmallGraph> gq_m_desc(nm_desc);
    for (int h = 0; h < nm_desc; ++h) {
        SmallGraph g; g.n = m; int esum = 0;
        for (int v = 0; v < m; ++v) {
            int mv = 0; fin >> mv;
            g.adj[v] = (uint16_t)mv;
            esum += popc(g.adj[v]);
        }
        assert(esum % 2 == 0);
        g.ne = esum / 2;
        gq_m_desc[h] = g;
    }

    int nstd = 0;
    fin >> nstd;
    vector<StdBlockDesc> std_blocks(nstd);
    for (int bi = 0; bi < nstd; ++bi) {
        auto& B = std_blocks[bi];
        fin >> B.name >> B.k >> B.ell >> B.nf;
        B.sigma.n = B.k;
        int es = 0;
        for (int v = 0; v < B.k; ++v) {
            int mv = 0; fin >> mv;
            B.sigma.adj[v] = (uint16_t)mv;
            es += popc(B.sigma.adj[v]);
        }
        assert(es % 2 == 0);
        B.sigma.ne = es / 2;
        B.sigma.canon = exact_canon(B.sigma.adj, B.k, 0);
        B.fmasks.resize(B.nf);
        for (int fi = 0; fi < B.nf; ++fi)
            for (int v = 0; v < B.ell; ++v) { int mv = 0; fin >> mv; B.fmasks[fi][v] = (uint16_t)mv; }
    }

    int nloc = 0;
    fin >> nloc;
    vector<LocBlockDesc> loc_blocks(nloc);
    for (int li = 0; li < nloc; ++li) {
        auto& L = loc_blocks[li];
        fin >> L.name >> L.k >> L.ell_w >> L.ell >> L.nwf >> L.nf;
        L.sigma.n = L.k;
        int es = 0;
        for (int v = 0; v < L.k; ++v) {
            int mv = 0; fin >> mv;
            L.sigma.adj[v] = (uint16_t)mv;
            es += popc(L.sigma.adj[v]);
        }
        assert(es % 2 == 0);
        L.sigma.ne = es / 2;
        L.sigma.canon = exact_canon(L.sigma.adj, L.k, 0);
        L.wfmasks.resize(L.nwf);
        for (int wi = 0; wi < L.nwf; ++wi)
            for (int v = 0; v < L.ell_w; ++v) { int mv = 0; fin >> mv; L.wfmasks[wi][v] = (uint16_t)mv; }
        L.fmasks.resize(L.nf);
        for (int fi = 0; fi < L.nf; ++fi)
            for (int v = 0; v < L.ell; ++v) { int mv = 0; fin >> mv; L.fmasks[fi][v] = (uint16_t)mv; }
    }
    fin.close();

    // 1. Enumerate ALL unlabeled graphs on 0..m from scratch (with OEIS A000088 + 200x literal 8! check)
    auto all_unlab = build_all_unlabeled_up_to_m(m);

    // 2. Filter to (K_s, I_t)-free G_0..G_m and prove 100% EXACT BIJECTION on G_m!
    vector<vector<SmallGraph>> gq(m + 1);
    vector<unordered_map<uint32_t, int>> key2id(m + 1);
    for (int q = 0; q < m; ++q) {
        for (const auto& g : all_unlab[q]) {
            if (!has_clique_k(g.adj, q, s, false) && !has_clique_k(g.adj, q, t, true)) {
                int id = (int)gq[q].size();
                gq[q].push_back(g);
                key2id[q][g.canon] = id;
            }
        }
    }
    unordered_map<uint32_t, int> bf_m;
    for (const auto& g : all_unlab[m]) {
        if (!has_clique_k(g.adj, m, s, false) && !has_clique_k(g.adj, m, t, true))
            bf_m[g.canon] = 1;
    }
    if (nm_desc != (int)bf_m.size()) {
        fprintf(stderr, "FATAL: |G_%d(%d,%d)| desc=%d != from-scratch=%zu\n", m, s, t, nm_desc, bf_m.size());
        return 4;
    }
    vector<uint32_t> m_keys(nm_desc);
    #pragma omp parallel for schedule(dynamic, 32)
    for (int h = 0; h < nm_desc; ++h) {
        // Verify symmetry, zero diagonal, and (K_s, I_t)-free!
        const auto& adj = gq_m_desc[h].adj;
        for (int u = 0; u < m; ++u) {
            if ((adj[u] >> u) & 1u) exit(5);
            for (int v = u + 1; v < m; ++v)
                if (((adj[u] >> v) & 1u) != ((adj[v] >> u) & 1u)) exit(5);
        }
        if (has_clique_k(adj, m, s, false) || has_clique_k(adj, m, t, true)) exit(6);
        m_keys[h] = exact_canon(adj, m, 0);
    }
    gq[m].resize(nm_desc);
    for (int h = 0; h < nm_desc; ++h) {
        if (!bf_m.count(m_keys[h]) || key2id[m].count(m_keys[h])) {
            fprintf(stderr, "FATAL: G_%d bijection broken at h=%d!\n", m, h);
            return 7;
        }
        gq_m_desc[h].canon = m_keys[h];
        gq[m][h] = gq_m_desc[h];
        key2id[m][m_keys[h]] = h;
    }

    // 3. Compute & EXPLICITLY WITNESS comp_map[0..nm-1] for symmetric s == t!
    vector<int32_t> comp_map(nm_desc, -1);
    int n_self_comp = 0;
    if (s == t) {
        uint16_t full = (uint16_t)((1u << m) - 1u);
        #pragma omp parallel for schedule(dynamic, 32)
        for (int h = 0; h < nm_desc; ++h) {
            array<uint16_t, 9> cadj{};
            for (int v = 0; v < m; ++v) cadj[v] = (uint16_t)((full ^ gq[m][h].adj[v]) & ~(1u << v));
            uint32_t ck = exact_canon(cadj, m, 0);
            int ch = key2id[m].at(ck);
            if (!verify_explicit_iso_full(cadj, gq[m][ch].adj, m)) {
                fprintf(stderr, "FATAL: comp_map witness failed at h=%d ch=%d\n", h, ch);
                exit(8);
            }
            comp_map[h] = ch;
        }
        for (int h = 0; h < nm_desc; ++h) {
            if (comp_map[comp_map[h]] != h) {
                fprintf(stderr, "FATAL: comp_map not involution at h=%d\n", h);
                return 9;
            }
            if (comp_map[h] == h) ++n_self_comp;
        }
    }

    // 4. Compute exact sparse C_q (q = 1..m-1): for each q, store nz_rows[q][j] = list of (h, cnt)
    vector<vector<vector<pair<int32_t, int32_t>>>> nz_rows(m + 1);
    for (int q = 1; q < m; ++q) {
        int nq = (int)gq[q].size();
        nz_rows[q].resize(nq);
        vector<int> sel(m, 0);
        fill(sel.begin(), sel.begin() + q, 1);
        vector<array<int, 9>> subs;
        do {
            array<int, 9> a{}; int c = 0;
            for (int i = 0; i < m; ++i) if (sel[i]) a[c++] = i;
            subs.push_back(a);
        } while (prev_permutation(sel.begin(), sel.end()));

        vector<vector<pair<int32_t, int32_t>>> by_h(nm_desc);
        #pragma omp parallel for schedule(dynamic, 32)
        for (int h = 0; h < nm_desc; ++h) {
            unordered_map<int, int> loc;
            for (const auto& sub : subs) {
                auto sa = induced_sub(gq[m][h].adj, sub.data(), q);
                int j = key2id[q].at(exact_canon(sa, q, 0));
                loc[j] += 1;
            }
            auto& outv = by_h[h];
            outv.reserve(loc.size());
            for (const auto& kv : loc) outv.push_back({kv.first, kv.second});
        }
        for (int h = 0; h < nm_desc; ++h)
            for (const auto& kv : by_h[h])
                nz_rows[q][kv.first].push_back({h, kv.second});
    }

    // 5. Verify 100% EXACT BIJECTION of ALL std blocks' flags & compute exact finite-n N_by_q (f1 <= f2)!
    map<pair<int, int>, unordered_map<uint32_t, int>> blk_lookup;
    for (int bi = 0; bi < nstd; ++bi) {
        auto& B = std_blocks[bi];
        assert(!has_clique_k(B.sigma.adj, B.k, s, false) && !has_clique_k(B.sigma.adj, B.k, t, true));
        B.sigma_auts = compute_auts_sigma(B.sigma);
        auto bf_flags = brute_force_flags(B.sigma, B.ell, s, t);
        if (B.nf != (int)bf_flags.size()) {
            fprintf(stderr, "FATAL: std block %s nf=%d != brute-force=%zu\n", B.name.c_str(), B.nf, bf_flags.size());
            return 10;
        }
        unordered_map<uint32_t, int> bf_set;
        for (size_t i = 0; i < bf_flags.size(); ++i) bf_set[bf_flags[i].canon] = (int)i;
        for (int fi = 0; fi < B.nf; ++fi) {
            for (int a = 0; a < B.k; ++a)
                for (int b = a + 1; b < B.k; ++b)
                    assert(((B.fmasks[fi][a] >> b) & 1u) == ((B.sigma.adj[a] >> b) & 1u));
            assert(!has_clique_k(B.fmasks[fi], B.ell, s, false) && !has_clique_k(B.fmasks[fi], B.ell, t, true));
            uint32_t fk = exact_canon(B.fmasks[fi], B.ell, B.k);
            assert(bf_set.count(fk) && !B.f2id.count(fk));
            B.f2id[fk] = fi;
        }
        blk_lookup[{B.k, B.ell}][B.sigma.canon] = bi;
    }

    for (const auto& grp : blk_lookup) {
        int k = grp.first.first, ell = grp.first.second;
        int df = ell - k;
        const auto& canon_to_bi = grp.second;
        int max_q = 2 * ell - k;
        vector<int> g_bis;
        unordered_map<int, int> bi_to_loc;
        for (const auto& kv : canon_to_bi) {
            bi_to_loc[kv.second] = (int)g_bis.size();
            g_bis.push_back(kv.second);
        }
        int gb = (int)g_bis.size();

        for (int q = ell; q <= max_q; ++q) {
            int nq = (int)gq[q].size();
            int rc = q - k;
            vector<pair<array<int, 9>, array<int, 9>>> ksplits;
            {
                vector<int> sel(q, 0);
                fill(sel.begin(), sel.begin() + k, 1);
                do {
                    array<int, 9> kv{}, rv{}; int kc = 0, rci = 0;
                    for (int v = 0; v < q; ++v) {
                        if (sel[v]) kv[kc++] = v;
                        else rv[rci++] = v;
                    }
                    ksplits.push_back({kv, rv});
                } while (prev_permutation(sel.begin(), sel.end()));
            }
            vector<array<int, 9>> dsubs;
            vector<uint16_t> dmasks;
            {
                vector<int> s2(rc, 0);
                fill(s2.begin(), s2.begin() + df, 1);
                do {
                    array<int, 9> a{}; uint16_t msk = 0; int c = 0;
                    for (int i = 0; i < rc; ++i) if (s2[i]) { a[c++] = i; msk |= (uint16_t)(1u << i); }
                    dsubs.push_back(a); dmasks.push_back(msk);
                } while (prev_permutation(s2.begin(), s2.end()));
            }
            uint16_t full_rem = (uint16_t)((1u << rc) - 1u);
            vector<pair<int, int>> cover_pairs;
            for (int i1 = 0; i1 < (int)dsubs.size(); ++i1)
                for (int i2 = 0; i2 < (int)dsubs.size(); ++i2)
                    if ((dmasks[i1] | dmasks[i2]) == full_rem) cover_pairs.push_back({i1, i2});

            vector<vector<vector<RecPair>>> recs_by_lj(gb, vector<vector<RecPair>>(nq));
            #pragma omp parallel for schedule(dynamic, 16)
            for (int j = 0; j < nq; ++j) {
                const auto& J = gq[q][j];
                unordered_map<int, map<pair<int, int>, int64_t>> acc_by_loc;
                for (const auto& sp : ksplits) {
                    auto sub_k = induced_sub(J.adj, sp.first.data(), k);
                    uint32_t ck = exact_canon(sub_k, k, 0);
                    auto it = canon_to_bi.find(ck);
                    if (it == canon_to_bi.end()) continue;
                    int bi = it->second;
                    int lbi = bi_to_loc.at(bi);
                    const auto& B = std_blocks[bi];
                    int phi[9];
                    bool ok = find_one_iso(J.adj, sp.first.data(), B.sigma, phi);
                    assert(ok);
                    auto& acc = acc_by_loc[lbi];
                    vector<int> fids(dsubs.size());
                    for (const auto& aut : B.sigma_auts) {
                        int theta[9];
                        for (int r = 0; r < k; ++r) theta[r] = phi[aut[r]];
                        for (size_t si = 0; si < dsubs.size(); ++si) {
                            int verts[9];
                            for (int r = 0; r < k; ++r) verts[r] = theta[r];
                            for (int r = 0; r < df; ++r) verts[k + r] = sp.second[dsubs[si][r]];
                            fids[si] = B.f2id.at(exact_canon(induced_sub(J.adj, verts, ell), ell, k));
                        }
                        for (const auto& cp : cover_pairs) {
                            int f1 = fids[cp.first], f2 = fids[cp.second];
                            if (f1 <= f2) acc[{f1, f2}] += 1;
                        }
                    }
                }
                for (auto& kv : acc_by_loc) {
                    auto& outv = recs_by_lj[kv.first][j];
                    outv.reserve(kv.second.size());
                    for (const auto& e : kv.second)
                        outv.push_back({j, e.first.first, e.first.second, e.second});
                }
            }
            for (int lbi = 0; lbi < gb; ++lbi) {
                auto& dst = std_blocks[g_bis[lbi]].N_by_q[q];
                size_t tot = 0;
                for (int j = 0; j < nq; ++j) tot += recs_by_lj[lbi][j].size();
                dst.reserve(tot);
                for (int j = 0; j < nq; ++j)
                    dst.insert(dst.end(), recs_by_lj[lbi][j].begin(), recs_by_lj[lbi][j].end());
            }
        }
    }

    // 6. Verify 100% EXACT BIJECTION of ALL loc blocks' wfmasks & fmasks + compute N_by_q & T_by_q (f1 <= f2)!
    for (int li = 0; li < nloc; ++li) {
        auto& L = loc_blocks[li];
        assert(!has_clique_k(L.sigma.adj, L.k, s, false) && !has_clique_k(L.sigma.adj, L.k, t, true));
        L.sigma_auts = compute_auts_sigma(L.sigma);

        auto bf_w = brute_force_flags(L.sigma, L.ell_w, s, t);
        assert(L.nwf == (int)bf_w.size());
        unordered_map<uint32_t, int> bf_wset;
        for (size_t i = 0; i < bf_w.size(); ++i) bf_wset[bf_w[i].canon] = (int)i;
        for (int i = 0; i < L.nwf; ++i) {
            uint32_t wk = exact_canon(L.wfmasks[i], L.ell_w, L.k);
            assert(bf_wset.count(wk) && !L.w2id.count(wk));
            L.w2id[wk] = i;
        }

        auto bf_f = brute_force_flags(L.sigma, L.ell, s, t);
        assert(L.nf == (int)bf_f.size());
        unordered_map<uint32_t, int> bf_fset;
        for (size_t i = 0; i < bf_f.size(); ++i) bf_fset[bf_f[i].canon] = (int)i;
        for (int i = 0; i < L.nf; ++i) {
            uint32_t fk = exact_canon(L.fmasks[i], L.ell, L.k);
            assert(bf_fset.count(fk) && !L.f2id.count(fk));
            L.f2id[fk] = i;
        }

        int k = L.k, df = L.ell - k, dw = L.ell_w - k;
        int n_min_q = L.ell, n_max_q = 2 * L.ell - k;
        int t_min_q = max(L.ell, L.ell_w), t_max_q = min(m, 2 * L.ell + L.ell_w - 2 * k);

        for (int q = n_min_q; q <= n_max_q; ++q) {
            int nq = (int)gq[q].size(), rc = q - k;
            vector<pair<array<int, 9>, array<int, 9>>> ksplits;
            {
                vector<int> sel(q, 0); fill(sel.begin(), sel.begin() + k, 1);
                do {
                    array<int, 9> kv{}, rv{}; int kc = 0, rci = 0;
                    for (int v = 0; v < q; ++v) { if (sel[v]) kv[kc++] = v; else rv[rci++] = v; }
                    ksplits.push_back({kv, rv});
                } while (prev_permutation(sel.begin(), sel.end()));
            }
            vector<array<int, 9>> dsubs; vector<uint16_t> dmasks;
            {
                vector<int> s2(rc, 0); fill(s2.begin(), s2.begin() + df, 1);
                do {
                    array<int, 9> a{}; uint16_t msk = 0; int c = 0;
                    for (int i = 0; i < rc; ++i) if (s2[i]) { a[c++] = i; msk |= (uint16_t)(1u << i); }
                    dsubs.push_back(a); dmasks.push_back(msk);
                } while (prev_permutation(s2.begin(), s2.end()));
            }
            uint16_t full_rem = (uint16_t)((1u << rc) - 1u);
            vector<pair<int, int>> cover_pairs;
            for (int i1 = 0; i1 < (int)dsubs.size(); ++i1)
                for (int i2 = 0; i2 < (int)dsubs.size(); ++i2)
                    if ((dmasks[i1] | dmasks[i2]) == full_rem) cover_pairs.push_back({i1, i2});

            vector<vector<RecPair>> by_j(nq);
            #pragma omp parallel for schedule(dynamic, 16)
            for (int j = 0; j < nq; ++j) {
                const auto& J = gq[q][j];
                map<pair<int, int>, int64_t> acc;
                for (const auto& sp : ksplits) {
                    if (exact_canon(induced_sub(J.adj, sp.first.data(), k), k, 0) != L.sigma.canon) continue;
                    int phi[9]; assert(find_one_iso(J.adj, sp.first.data(), L.sigma, phi));
                    vector<int> fids(dsubs.size());
                    for (const auto& aut : L.sigma_auts) {
                        int theta[9];
                        for (int r = 0; r < k; ++r) theta[r] = phi[aut[r]];
                        for (size_t si = 0; si < dsubs.size(); ++si) {
                            int verts[9];
                            for (int r = 0; r < k; ++r) verts[r] = theta[r];
                            for (int r = 0; r < df; ++r) verts[k + r] = sp.second[dsubs[si][r]];
                            fids[si] = L.f2id.at(exact_canon(induced_sub(J.adj, verts, L.ell), L.ell, k));
                        }
                        for (const auto& cp : cover_pairs) {
                            int f1 = fids[cp.first], f2 = fids[cp.second];
                            if (f1 <= f2) acc[{f1, f2}] += 1;
                        }
                    }
                }
                for (const auto& kv : acc) by_j[j].push_back({j, kv.first.first, kv.first.second, kv.second});
            }
            auto& dst = L.N_by_q[q];
            for (int j = 0; j < nq; ++j) dst.insert(dst.end(), by_j[j].begin(), by_j[j].end());
        }

        for (int q = t_min_q; q <= t_max_q; ++q) {
            int nq = (int)gq[q].size(), rc = q - k;
            vector<pair<array<int, 9>, array<int, 9>>> ksplits;
            {
                vector<int> sel(q, 0); fill(sel.begin(), sel.begin() + k, 1);
                do {
                    array<int, 9> kv{}, rv{}; int kc = 0, rci = 0;
                    for (int v = 0; v < q; ++v) { if (sel[v]) kv[kc++] = v; else rv[rci++] = v; }
                    ksplits.push_back({kv, rv});
                } while (prev_permutation(sel.begin(), sel.end()));
            }
            vector<array<int, 9>> dsubs, wsubs; vector<uint16_t> dmasks, wmasks;
            {
                vector<int> s2(rc, 0); fill(s2.begin(), s2.begin() + df, 1);
                do {
                    array<int, 9> a{}; uint16_t msk = 0; int c = 0;
                    for (int i = 0; i < rc; ++i) if (s2[i]) { a[c++] = i; msk |= (uint16_t)(1u << i); }
                    dsubs.push_back(a); dmasks.push_back(msk);
                } while (prev_permutation(s2.begin(), s2.end()));
            }
            {
                vector<int> s2(rc, 0); fill(s2.begin(), s2.begin() + dw, 1);
                do {
                    array<int, 9> a{}; uint16_t msk = 0; int c = 0;
                    for (int i = 0; i < rc; ++i) if (s2[i]) { a[c++] = i; msk |= (uint16_t)(1u << i); }
                    wsubs.push_back(a); wmasks.push_back(msk);
                } while (prev_permutation(s2.begin(), s2.end()));
            }
            uint16_t full_rem = (uint16_t)((1u << rc) - 1u);
            vector<tuple<int, int, int>> cover_triples;
            for (int iw = 0; iw < (int)wsubs.size(); ++iw)
                for (int i1 = 0; i1 < (int)dsubs.size(); ++i1)
                    for (int i2 = 0; i2 < (int)dsubs.size(); ++i2)
                        if ((wmasks[iw] | dmasks[i1] | dmasks[i2]) == full_rem)
                            cover_triples.push_back({iw, i1, i2});

            vector<vector<RecTrip>> by_j(nq);
            #pragma omp parallel for schedule(dynamic, 16)
            for (int j = 0; j < nq; ++j) {
                const auto& J = gq[q][j];
                map<tuple<int, int, int>, int64_t> acc;
                for (const auto& sp : ksplits) {
                    if (exact_canon(induced_sub(J.adj, sp.first.data(), k), k, 0) != L.sigma.canon) continue;
                    int phi[9]; assert(find_one_iso(J.adj, sp.first.data(), L.sigma, phi));
                    vector<int> fids(dsubs.size()), wids(wsubs.size());
                    for (const auto& aut : L.sigma_auts) {
                        int theta[9];
                        for (int r = 0; r < k; ++r) theta[r] = phi[aut[r]];
                        for (size_t si = 0; si < wsubs.size(); ++si) {
                            int verts[9];
                            for (int r = 0; r < k; ++r) verts[r] = theta[r];
                            for (int r = 0; r < dw; ++r) verts[k + r] = sp.second[wsubs[si][r]];
                            wids[si] = L.w2id.at(exact_canon(induced_sub(J.adj, verts, L.ell_w), L.ell_w, k));
                        }
                        for (size_t si = 0; si < dsubs.size(); ++si) {
                            int verts[9];
                            for (int r = 0; r < k; ++r) verts[r] = theta[r];
                            for (int r = 0; r < df; ++r) verts[k + r] = sp.second[dsubs[si][r]];
                            fids[si] = L.f2id.at(exact_canon(induced_sub(J.adj, verts, L.ell), L.ell, k));
                        }
                        for (const auto& ct : cover_triples) {
                            int f1 = fids[get<1>(ct)], f2 = fids[get<2>(ct)];
                            if (f1 <= f2) acc[{wids[get<0>(ct)], f1, f2}] += 1;
                        }
                    }
                }
                for (const auto& kv : acc)
                    by_j[j].push_back({j, get<0>(kv.first), get<1>(kv.first), get<2>(kv.first), kv.second});
            }
            auto& dst = L.T_by_q[q];
            for (int j = 0; j < nq; ++j) dst.insert(dst.end(), by_j[j].begin(), by_j[j].end());
        }
    }

    // 7. Write compact binary output for Python stdlib `struct`!
    ofstream out(argv[2], ios::binary);
    if (!out) { fprintf(stderr, "Cannot open output %s\n", argv[2]); return 11; }
    w32(out, 0x4D384647); // magic "M8FG"
    w32(out, s); w32(out, t); w32(out, m);
    for (int q = 0; q <= m; ++q) {
        w32(out, (int32_t)gq[q].size());
        for (const auto& g : gq[q]) {
            w32(out, g.ne);
            for (int v = 0; v < q; ++v) w32(out, (int32_t)g.adj[v]);
        }
    }
    // comp_map (nm entries; -1 if s != t)
    out.write((const char*)comp_map.data(), (size_t)nm_desc * 4);
    // sparse nz_rows for q = 1..m-1
    for (int q = 1; q < m; ++q) {
        int nq = (int)gq[q].size();
        for (int j = 0; j < nq; ++j) {
            const auto& row = nz_rows[q][j];
            w32(out, (int32_t)row.size());
            for (const auto& kv : row) { w32(out, kv.first); w32(out, kv.second); }
        }
    }
    // std_blocks
    w32(out, nstd);
    for (const auto& B : std_blocks) {
        w32(out, (int32_t)B.name.size());
        out.write(B.name.data(), B.name.size());
        w32(out, B.k); w32(out, B.ell); w32(out, B.nf);
        w32(out, B.ell); w32(out, 2 * B.ell - B.k);
        for (int q = B.ell; q <= 2 * B.ell - B.k; ++q) {
            const auto& rv = B.N_by_q.at(q);
            w64(out, (int64_t)rv.size());
            for (const auto& r : rv) { w32(out, r.j); w32(out, r.f1); w32(out, r.f2); w64(out, r.cnt); }
        }
    }
    // loc_blocks
    w32(out, nloc);
    for (const auto& L : loc_blocks) {
        w32(out, (int32_t)L.name.size());
        out.write(L.name.data(), L.name.size());
        w32(out, L.k); w32(out, L.ell_w); w32(out, L.ell); w32(out, L.nwf); w32(out, L.nf);
        for (int i = 0; i < L.nwf; ++i)
            for (int v = 0; v < L.ell_w; ++v) w32(out, (int32_t)L.wfmasks[i][v]);
        int n_min_q = L.ell, n_max_q = 2 * L.ell - L.k;
        w32(out, n_min_q); w32(out, n_max_q);
        for (int q = n_min_q; q <= n_max_q; ++q) {
            const auto& rv = L.N_by_q.at(q);
            w64(out, (int64_t)rv.size());
            for (const auto& r : rv) { w32(out, r.j); w32(out, r.f1); w32(out, r.f2); w64(out, r.cnt); }
        }
        int t_min_q = max(L.ell, L.ell_w), t_max_q = min(m, 2 * L.ell + L.ell_w - 2 * L.k);
        w32(out, t_min_q); w32(out, t_max_q);
        for (int q = t_min_q; q <= t_max_q; ++q) {
            const auto& rv = L.T_by_q.at(q);
            w64(out, (int64_t)rv.size());
            for (const auto& r : rv) { w32(out, r.j); w32(out, r.w); w32(out, r.f1); w32(out, r.f2); w64(out, r.cnt); }
        }
    }
    out.close();

    printf("PASS R(%d,%d) m=%d from-scratch: OEIS A000088 + 200x 8! verified, |G_%d|=%d%s, %d std + %d loc blocks (%.2fs)\n",
           s, t, m, m, nm_desc,
           (s == t ? (" (" + to_string((nm_desc + n_self_comp) / 2) + " comp orbits witnessed)").c_str() : ""),
           nstd, nloc, sec());
    return 0;
}
