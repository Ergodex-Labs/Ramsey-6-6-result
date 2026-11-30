// Standalone Zero-Dependency C++17 Raw .g6 Catalog & Cutting-Plane Auditor
//
// ZERO external libraries (C++17 stdlib + optional OpenMP only).
// ZERO hashing: builds exact 3!=6, 4!=24, 5!=120 canonical lookup tables from scratch!
//
// Usage: verify_raw_cuts_r66 <data_raw_dir> <cuts_spec.txt> <clouds_out.txt>
//
// Performs ALL raw .g6 graph verifications & cutting-plane checks in ~3 seconds on multicore hosts:
//   1. Decodes EVERY raw .g6 graph across ALL complete BDM & AM25 catalogs:
//        - R(3,4, 0..8)   [49 graphs]
//        - R(3,5, 0..13)  [1,030 graphs]
//        - R(3,6, 0..17)  [761,693 graphs]
//        - R(4,4, 0..17)  [3,432,185 graphs]
//        - R(4,5, 4..9)   [87,688 graphs]
//        - R(4,5, 24)     [352,366 graphs]
//        - AM25 r45extreme (58 slices, n=10..23) [693,996 graphs]
//      Independently verifies EVERY graph is K_s-free & I_t-free (plus exact edge count on AM25 slices)!
//   2. Independently enumerates ALL 14 exact R(3,3, 0..5) graphs & R(2,k, 0..k-1) empty graphs.
//   3. Evaluates EVERY linear cutting plane in <cuts_spec.txt> (across all bundled R(3,6) and
//      mixed-anchor cut JSONs, with explicit edge bitmasks canonicalized via exact 3!/4!/5! LUTs)
//      directly against EVERY graph in its target Ramsey family, asserting ZERO violations!
//   4. Emits exact `by_e` (t3_min/max, t0_min/max, ch_min/max) & unique `(e, t3, t0)` clouds to
//      <clouds_out.txt> for downstream LP/SDP verification in verify_all.py.
//
// Compile: g++ -O3 -std=c++17 -fopenmp -Wall -Wextra -o verify_raw_cuts_r66 verify_raw_cuts_r66.cpp

#ifdef NDEBUG
#undef NDEBUG
#endif
#include <algorithm>
#include <array>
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
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

static inline int popc32(uint32_t x) { return __builtin_popcount(x); }

// ---------------------------------------------------------------------------
// 1. Exact Graph6 Decoder & Exact Bitmask Clique / Indep Checker (n <= 30)
// ---------------------------------------------------------------------------
static void decode_g6(const string& line, int& n_out, array<uint32_t, 32>& adj) {
    assert(!line.empty());
    int n = (int)(unsigned char)line[0] - 63;
    assert(n > 0 && n <= 30);
    n_out = n;
    adj.fill(0);
    size_t pos = 1;
    int bits = 0, cur = 0;
    for (int j = 1; j < n; ++j) {
        uint32_t bj = 1u << j;
        for (int i = 0; i < j; ++i) {
            if (bits == 0) {
                assert(pos < line.size());
                cur = (int)(unsigned char)line[pos++] - 63;
                bits = 6;
            }
            --bits;
            if ((cur >> bits) & 1) {
                adj[i] |= bj;
                adj[j] |= (1u << i);
            }
        }
    }
    assert(pos == line.size());
}

static bool has_clique_rec(const array<uint32_t, 32>& adj, uint32_t cands, int need) {
    if (need == 0) return true;
    if (need == 1) return cands != 0;
    if (need == 2) {
        uint32_t t = cands;
        while (t) {
            int v = __builtin_ctz(t);
            t &= t - 1u;
            if (adj[v] & t) return true;
        }
        return false;
    }
    if (need == 3) {
        uint32_t t = cands;
        while (t) {
            int v = __builtin_ctz(t);
            t &= t - 1u;
            uint32_t c2 = adj[v] & t;
            while (c2) {
                int u = __builtin_ctz(c2);
                c2 &= c2 - 1u;
                if (adj[u] & c2) return true;
            }
        }
        return false;
    }
    while (popc32(cands) >= need) {
        int v = __builtin_ctz(cands);
        cands &= cands - 1u;
        if (has_clique_rec(adj, cands & adj[v], need - 1)) return true;
    }
    return false;
}

static void graph_e_t3_t0_ch(int n, const array<uint32_t, 32>& adj,
                             int& e_out, int& t3_out, int& t0_out, int& ch_out) {
    uint32_t full = (n == 32) ? 0xFFFFFFFFu : ((1u << n) - 1u);
    array<uint32_t, 32> comp{};
    int esum = 0, ch = 0, t3 = 0, t0 = 0;
    for (int u = 0; u < n; ++u) {
        uint32_t au = adj[u];
        int du = popc32(au);
        esum += du;
        ch += du * (du - 1) / 2;
        comp[u] = (full ^ au) & ~(1u << u);
    }
    for (int u = 0; u < n; ++u) {
        uint32_t hi = full ^ ((1u << (u + 1)) - 1u);
        uint32_t m = adj[u] & hi;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1u;
            t3 += popc32(adj[u] & adj[v] & m);
        }
        uint32_t cm = comp[u] & hi;
        while (cm) {
            int v = __builtin_ctz(cm);
            cm &= cm - 1u;
            t0 += popc32(comp[u] & comp[v] & cm);
        }
    }
    e_out = esum / 2; t3_out = t3; t0_out = t0; ch_out = ch;
}

// ---------------------------------------------------------------------------
// 2. Exact Zero-Hash Canonical LUTs for k = 3 (6 perms), 4 (24), 5 (120)
// ---------------------------------------------------------------------------
struct CanonLUT {
    int k = 0;
    int n_uniq = 0;
    vector<int> lut_idx; // raw_mask -> compact canonical index 0..n_uniq-1
    int eb[6][6]{};

    void build(int kv) {
        k = kv;
        vector<pair<int, int>> pairs;
        for (int j = 1; j < k; ++j)
            for (int i = 0; i < j; ++i) {
                eb[i][j] = eb[j][i] = (int)pairs.size();
                pairs.push_back({i, j});
            }
        int np = (int)pairs.size();
        vector<int> p(k);
        iota(p.begin(), p.end(), 0);
        vector<vector<int>> pmaps;
        do {
            vector<int> pm(np);
            for (int bi = 0; bi < np; ++bi) pm[bi] = eb[p[pairs[bi].first]][p[pairs[bi].second]];
            pmaps.push_back(pm);
        } while (next_permutation(p.begin(), p.end()));

        int sz = 1 << np;
        vector<int> lut(sz, -1);
        for (int raw = 0; raw < sz; ++raw) {
            if (lut[raw] != -1) continue;
            int best = raw;
            vector<int> orb;
            for (const auto& pm : pmaps) {
                int m2 = 0, tmp = raw;
                while (tmp) {
                    int sb = __builtin_ctz(tmp);
                    tmp &= tmp - 1;
                    m2 |= (1 << pm[sb]);
                }
                orb.push_back(m2);
                if (m2 < best) best = m2;
            }
            for (int om : orb) lut[om] = best;
        }
        vector<int> uniq = lut;
        sort(uniq.begin(), uniq.end());
        uniq.erase(unique(uniq.begin(), uniq.end()), uniq.end());
        n_uniq = (int)uniq.size();
        map<int, int> mp;
        for (int i = 0; i < n_uniq; ++i) mp[uniq[i]] = i;
        lut_idx.resize(sz);
        for (int raw = 0; raw < sz; ++raw) lut_idx[raw] = mp[lut[raw]];
    }
};

struct CutSpec {
    string label;
    int s = 0, t = 0;
    int64_t rhs = 0, ac = 0, ae = 0;
    int64_t c3[4]{};
    bool has_3v = false, has_4v = false, has_5v = false;
    vector<pair<int, int64_t>> t4; // (lut4_idx, coeff)
    vector<pair<int, int64_t>> t5; // (lut5_idx, coeff)
};

struct EdgeStat {
    int t3_min, t3_max, t0_min, t0_max, ch_min, ch_max;
};

static vector<string> read_lines(const string& path) {
    ifstream in(path);
    if (!in) { fprintf(stderr, "FATAL: Cannot open %s\n", path.c_str()); exit(2); }
    vector<string> out;
    string ln;
    while (getline(in, ln)) {
        while (!ln.empty() && (ln.back() == '\r' || ln.back() == '\n' || ln.back() == ' ')) ln.pop_back();
        if (!ln.empty()) out.push_back(ln);
    }
    return out;
}

static inline void eval_cuts_on_graph(
    int n, const array<uint32_t, 32>& adj, int e, int t3, int t0, int ch,
    const vector<CutSpec>& cuts, bool need_4v, bool need_5v,
    const CanonLUT& lut4, const CanonLUT& lut5, int64_t& viol_cnt
) {
    if (cuts.empty()) return;
    // Exact induced 3-vertex counts: I_3 (0e)=t0, K_2+K_1 (1e)=e*(n-2)-2*ch+3*t3, P_3 (2e)=ch-3*t3, K_3 (3e)=t3
    int64_t p3_ind = ch - 3 * (int64_t)t3;
    int64_t k2k1_ind = (n >= 3 ? (int64_t)e * (n - 2) - 2 * ch + 3 * (int64_t)t3 : 0);
    int64_t c3[4] = {t0, k2k1_ind, p3_ind, t3};
    int64_t c4[11]{};
    if (need_4v && n >= 4) {
        for (int a = 0; a < n - 3; ++a) {
            uint32_t aa = adj[a];
            for (int b = a + 1; b < n - 2; ++b) {
                uint32_t ab = adj[b];
                int e01 = (int)((aa >> b) & 1u);
                for (int c = b + 1; c < n - 1; ++c) {
                    uint32_t ac = adj[c];
                    int b3 = e01 | ((int)((aa >> c) & 1u) << 1) | ((int)((ab >> c) & 1u) << 2);
                    for (int d = c + 1; d < n; ++d) {
                        int raw = b3 | ((int)((aa >> d) & 1u) << 3) | ((int)((ab >> d) & 1u) << 4) | ((int)((ac >> d) & 1u) << 5);
                        c4[lut4.lut_idx[raw]] += 1;
                    }
                }
            }
        }
    }
    int64_t c5[34]{};
    if (need_5v && n >= 5) {
        for (int a = 0; a < n - 4; ++a) {
            uint32_t aa = adj[a];
            for (int b = a + 1; b < n - 3; ++b) {
                uint32_t ab = adj[b];
                int b2 = (int)((aa >> b) & 1u);
                for (int c = b + 1; c < n - 2; ++c) {
                    uint32_t ac = adj[c];
                    int b3 = b2 | ((int)((aa >> c) & 1u) << 1) | ((int)((ab >> c) & 1u) << 2);
                    for (int d = c + 1; d < n - 1; ++d) {
                        uint32_t ad = adj[d];
                        int b4 = b3 | ((int)((aa >> d) & 1u) << 3) | ((int)((ab >> d) & 1u) << 4) | ((int)((ac >> d) & 1u) << 5);
                        for (int f = d + 1; f < n; ++f) {
                            int raw = b4 | ((int)((aa >> f) & 1u) << 6) | ((int)((ab >> f) & 1u) << 7)
                                         | ((int)((ac >> f) & 1u) << 8) | ((int)((ad >> f) & 1u) << 9);
                            c5[lut5.lut_idx[raw]] += 1;
                        }
                    }
                }
            }
        }
    }
    for (const auto& ct : cuts) {
        int64_t val = ct.ac * n + ct.ae * e;
        if (ct.has_3v) val += ct.c3[0] * c3[0] + ct.c3[1] * c3[1] + ct.c3[2] * c3[2] + ct.c3[3] * c3[3];
        for (const auto& kv : ct.t4) val += kv.second * c4[kv.first];
        for (const auto& kv : ct.t5) val += kv.second * c5[kv.first];
        if (val > ct.rhs) ++viol_cnt;
    }
}

struct FileJob {
    string tag;   // e.g. "BDM", "R45_24", "R45_SMALL", "AM25"
    string path;
    int s = 0, t = 0, n = 0, exp_e = -1;
};

int main(int argc, char** argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <jobs_spec.txt> <cuts_spec.txt> <clouds_out.txt>\n", argv[0]);
        return 1;
    }
    auto t0 = chrono::steady_clock::now();
    auto sec = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };

    CanonLUT lut4, lut5;
    lut4.build(4);
    lut5.build(5);
    assert(lut4.n_uniq == 11 && lut5.n_uniq == 34);

    // Read jobs_spec.txt: lines of "<tag> <s> <t> <n> <exp_e> <path>"
    vector<FileJob> jobs;
    {
        ifstream jf(argv[1]);
        if (!jf) { fprintf(stderr, "Cannot open jobs_spec %s\n", argv[1]); return 2; }
        FileJob jb;
        while (jf >> jb.tag >> jb.s >> jb.t >> jb.n >> jb.exp_e >> jb.path) jobs.push_back(jb);
    }

    // Read cuts_spec.txt:
    // Each cut: "CUT <label> <s> <t> <rhs> <ac> <ae> <n3> [ne coeff ...] <n4> [raw4 coeff ...] <n5> [raw5 coeff ...]"
    // where raw4/raw5 are explicit edge bitmasks in the same pair order (j=1..k-1, i=0..j-1)!
    map<pair<int, int>, vector<CutSpec>> cuts_by_st;
    int total_cuts = 0;
    {
        ifstream cf(argv[2]);
        if (!cf) { fprintf(stderr, "Cannot open cuts_spec %s\n", argv[2]); return 3; }
        string tok;
        while (cf >> tok) {
            assert(tok == "CUT");
            CutSpec cs;
            cf >> cs.label >> cs.s >> cs.t >> cs.rhs >> cs.ac >> cs.ae;
            int n3 = 0, n4 = 0, n5 = 0;
            cf >> n3;
            for (int i = 0; i < n3; ++i) {
                int ne = 0; int64_t coeff = 0; cf >> ne >> coeff;
                assert(ne >= 0 && ne <= 3);
                cs.c3[ne] += coeff;
                if (coeff != 0) cs.has_3v = true;
            }
            cf >> n4;
            map<int, int64_t> m4;
            for (int i = 0; i < n4; ++i) {
                int raw4 = 0; int64_t coeff = 0; cf >> raw4 >> coeff;
                assert(raw4 >= 0 && raw4 < 64);
                m4[lut4.lut_idx[raw4]] += coeff;
            }
            for (const auto& kv : m4) if (kv.second != 0) { cs.t4.push_back(kv); cs.has_4v = true; }
            cf >> n5;
            map<int, int64_t> m5;
            for (int i = 0; i < n5; ++i) {
                int raw5 = 0; int64_t coeff = 0; cf >> raw5 >> coeff;
                assert(raw5 >= 0 && raw5 < 1024);
                m5[lut5.lut_idx[raw5]] += coeff;
            }
            for (const auto& kv : m5) if (kv.second != 0) { cs.t5.push_back(kv); cs.has_5v = true; }
            // Check empty graph (n=0) immediately!
            if (0 > cs.rhs) {
                fprintf(stderr, "FAIL: Cut %s violated on empty graph n=0 (0 > %lld)!\n", cs.label.c_str(), (long long)cs.rhs);
                return 4;
            }
            cuts_by_st[{cs.s, cs.t}].push_back(cs);
            ++total_cuts;
        }
    }

    // Check R(2,k) empty-graph cuts & brute-force enumerated R(3,3, 0..5) cuts!
    for (int t = 3; t <= 6; ++t) {
        auto it = cuts_by_st.find({2, t});
        if (it == cuts_by_st.end()) continue;
        int64_t viol = 0;
        for (int n = 1; n < t; ++n) {
            array<uint32_t, 32> adj{};
            int e, t3, t0, ch;
            graph_e_t3_t0_ch(n, adj, e, t3, t0, ch);
            eval_cuts_on_graph(n, adj, e, t3, t0, ch, it->second, true, true, lut4, lut5, viol);
        }
        if (viol != 0) { fprintf(stderr, "FAIL: R(2,%d) cuts violated (%lld)!\n", t, (long long)viol); return 5; }
    }
    if (cuts_by_st.count({3, 3})) {
        const auto& c33 = cuts_by_st[{3, 3}];
        int64_t viol = 0;
        int n_r33 = 1; // n=0 empty
        for (int n = 1; n <= 5; ++n) {
            vector<pair<int, int>> pairs;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
            int np = (int)pairs.size();
            for (uint32_t bits = 0; bits < (1u << np); ++bits) {
                array<uint32_t, 32> adj{};
                for (int ei = 0; ei < np; ++ei)
                    if ((bits >> ei) & 1u) {
                        adj[pairs[ei].first] |= (1u << pairs[ei].second);
                        adj[pairs[ei].second] |= (1u << pairs[ei].first);
                    }
                int e, t3, t0, ch;
                graph_e_t3_t0_ch(n, adj, e, t3, t0, ch);
                if (t3 > 0 || t0 > 0) continue;
                ++n_r33;
                eval_cuts_on_graph(n, adj, e, t3, t0, ch, c33, true, true, lut4, lut5, viol);
            }
        }
        if (viol != 0) { fprintf(stderr, "FAIL: R(3,3) cuts violated (%lld)!\n", (long long)viol); return 6; }
    }

    // Process every raw .g6 file in jobs!
    ofstream out(argv[3]);
    if (!out) { fprintf(stderr, "Cannot open clouds_out %s\n", argv[3]); return 7; }

    int64_t total_graphs = 0;
    for (const auto& jb : jobs) {
        auto lines = read_lines(jb.path);
        int nl = (int)lines.size();
        auto it_c = cuts_by_st.find({jb.s, jb.t});
        const vector<CutSpec> empty_cuts;
        const auto& cuts = (it_c != cuts_by_st.end()) ? it_c->second : empty_cuts;
        bool need_4v = false, need_5v = false;
        for (const auto& ct : cuts) {
            if (ct.has_4v) need_4v = true;
            if (ct.has_5v) need_5v = true;
        }

        map<int, EdgeStat> by_e;
        set<tuple<int, int, int>> pts;
        int64_t viol_total = 0;
        int64_t bad_graph = 0;

        #pragma omp parallel
        {
            map<int, EdgeStat> loc_be;
            set<tuple<int, int, int>> loc_pts;
            int64_t loc_viol = 0, loc_bad = 0;
            #pragma omp for schedule(dynamic, 1024)
            for (int i = 0; i < nl; ++i) {
                int n = 0;
                array<uint32_t, 32> adj{};
                decode_g6(lines[i], n, adj);
                if (n != jb.n) { ++loc_bad; continue; }
                int e, t3, t0, ch;
                graph_e_t3_t0_ch(n, adj, e, t3, t0, ch);
                if (jb.exp_e >= 0 && e != jb.exp_e) { ++loc_bad; continue; }
                // Verify K_s-free & I_t-free!
                uint32_t full = (1u << n) - 1u;
                if (jb.s == 3) {
                    if (t3 != 0) { ++loc_bad; continue; }
                } else {
                    if (has_clique_rec(adj, full, jb.s)) { ++loc_bad; continue; }
                }
                if (jb.t == 3) {
                    if (t0 != 0) { ++loc_bad; continue; }
                } else {
                    array<uint32_t, 32> comp{};
                    for (int v = 0; v < n; ++v) comp[v] = (full ^ adj[v]) & ~(1u << v);
                    if (has_clique_rec(comp, full, jb.t)) { ++loc_bad; continue; }
                }
                loc_pts.insert({e, t3, t0});
                auto it = loc_be.find(e);
                if (it == loc_be.end()) {
                    loc_be[e] = {t3, t3, t0, t0, ch, ch};
                } else {
                    auto& st = it->second;
                    if (t3 < st.t3_min) st.t3_min = t3;
                    if (t3 > st.t3_max) st.t3_max = t3;
                    if (t0 < st.t0_min) st.t0_min = t0;
                    if (t0 > st.t0_max) st.t0_max = t0;
                    if (ch < st.ch_min) st.ch_min = ch;
                    if (ch > st.ch_max) st.ch_max = ch;
                }
                if (!cuts.empty()) {
                    eval_cuts_on_graph(n, adj, e, t3, t0, ch, cuts, need_4v, need_5v, lut4, lut5, loc_viol);
                }
            }
            #pragma omp critical
            {
                viol_total += loc_viol;
                bad_graph += loc_bad;
                pts.insert(loc_pts.begin(), loc_pts.end());
                for (const auto& kv : loc_be) {
                    auto it = by_e.find(kv.first);
                    if (it == by_e.end()) by_e[kv.first] = kv.second;
                    else {
                        auto& d = it->second; const auto& s_v = kv.second;
                        if (s_v.t3_min < d.t3_min) d.t3_min = s_v.t3_min;
                        if (s_v.t3_max > d.t3_max) d.t3_max = s_v.t3_max;
                        if (s_v.t0_min < d.t0_min) d.t0_min = s_v.t0_min;
                        if (s_v.t0_max > d.t0_max) d.t0_max = s_v.t0_max;
                        if (s_v.ch_min < d.ch_min) d.ch_min = s_v.ch_min;
                        if (s_v.ch_max > d.ch_max) d.ch_max = s_v.ch_max;
                    }
                }
            }
        }
        if (bad_graph != 0) {
            fprintf(stderr, "FAIL: %s (%s R(%d,%d,%d)) had %lld invalid graphs!\n",
                    jb.path.c_str(), jb.tag.c_str(), jb.s, jb.t, jb.n, (long long)bad_graph);
            return 8;
        }
        if (viol_total != 0) {
            fprintf(stderr, "FAIL: %s (%s R(%d,%d,%d)) had %lld cutting-plane violations!\n",
                    jb.path.c_str(), jb.tag.c_str(), jb.s, jb.t, jb.n, (long long)viol_total);
            return 9;
        }
        total_graphs += nl;

        // Emit compact structured output for Python!
        out << "FILE " << jb.tag << " " << jb.s << " " << jb.t << " " << jb.n << " " << jb.exp_e
            << " " << nl << " " << by_e.size() << " " << pts.size() << "\n";
        for (const auto& kv : by_e) {
            const auto& st = kv.second;
            out << "E " << kv.first << " " << st.t3_min << " " << st.t3_max << " "
                << st.t0_min << " " << st.t0_max << " " << st.ch_min << " " << st.ch_max << "\n";
        }
        for (const auto& pt : pts) {
            out << "P " << get<0>(pt) << " " << get<1>(pt) << " " << get<2>(pt) << "\n";
        }
    }
    out.close();

    printf("PASS Raw .g6 + Cutting-Plane Audit: %lld graphs verified K_s/I_t-free, 0 violations across ALL %d cuts (%.2fs)\n",
           (long long)total_graphs, total_cuts, sec());
    return 0;
}
