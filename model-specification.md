# Graph counts used in the certificates

Technical supplement to *Two finite Ramsey bounds from local graph counts*. Sections 3–6 describe the names and formulas in the proof data. The article gives the proof and verification commands. The catalogues establish local facts only over their published ranges. In the final witness only inequalities with nonzero multipliers enter the calculation.

## 3. Pattern counts

### 3.1 Exact Finite-$n$ Subgraph Densities & Lifting Formula
Fix $(s, t)$ and working order $m \in \{7, 8\}$. Let $\mathcal{G}_q = \mathcal{G}_q(s, t)$ be a complete set of pairwise non-isomorphic representatives of $\mathcal{R}(s, t, q)$ for $0 \le q \le m$ (specifically $|\mathcal{G}_7(5,6)| = 979$ and $|\mathcal{G}_8(6,6)| = 12{,}170$). For any $G \in \mathcal{R}(s, t, n)$ ($n \ge m$), define its exact $m$-vertex induced subgraph density vector $x(G) \in \mathbb{R}_{\ge 0}^{|\mathcal{G}_m|}$ by
$$x_H(G) := \frac{1}{\binom{n}{m}} \left|\left\{ S \in \binom{V(G)}{m} : G[S] \cong H \right\}\right|, \qquad \sum_{H \in \mathcal{G}_m} x_H(G) = 1.$$
For any graph functional $f$ defined on $q$-vertex induced subgraphs ($q \le m$), double-counting $q$-subsets inside $m$-subsets yields the exact finite-$n$ lifting identity
$$\sum_{S \in \binom{V(G)}{q}} f(G[S]) = \frac{\binom{n}{q}}{\binom{m}{q}} \sum_{H \in \mathcal{G}_m} x_H(G) \sum_{T \in \binom{V(H)}{q}} f(H[T]). \tag{1}$$
Equivalently, setting $(C_q)_{J, H} := |\{T \in \binom{V(H)}{q} : H[T] \cong J\}|$, the induced $q$-subgraph density vector is $p_q(G) = \frac{1}{\binom{m}{q}} C_q \, x(G)$.

### 3.2 Exact Finite-$n$ Standard Flag Moment Matrices
Let $\sigma$ be a labeled graph type on $k = |V(\sigma)|$ vertices, and let $\mathcal{F}^{\sigma}_\ell$ be the finite set of all $(K_s, I_t)$-free $\sigma$-flags on $\ell$ vertices with $2\ell - k \le m$. For any injective embedding $\phi : V(\sigma) \hookrightarrow V(G)$ inducing $\sigma$, let $N(F; \phi)$ denote the number of $(\ell - k)$-subsets $U \subseteq V(G) \setminus \mathrm{im}(\phi)$ such that $(G[\mathrm{im}(\phi) \cup U], \phi) \cong F$. The unnormalized Gram sum
$$M^{\sigma, \ell}(G) := \frac{1}{\binom{n}{2\ell - k}} \sum_{\phi: V(\sigma) \hookrightarrow V(G)} N(\cdot; \phi) \, N(\cdot; \phi)^T \succeq 0 \tag{2}$$
is automatically positive semidefinite for every $G \in \mathcal{R}(s, t, n)$. Expanding each product $N(F_1; \phi) N(F_2; \phi)$ over all possible overlap sizes $r = |U_1 \cap U_2| \in \{0, 1, \dots, \ell - k\}$ places $q = 2\ell - k - r \le 2\ell - k \le m$ distinct vertices in $\mathrm{im}(\phi) \cup U_1 \cup U_2$. Applying (1) separately at each exact overlap order $q$ expresses $M^{\sigma, \ell}(G)$ as an **exact rational linear matrix function** of $x(G)$:
$$M^{\sigma, \ell}(G) = \sum_{H \in \mathcal{G}_m} x_H(G) \, F^{\sigma, \ell}_H \succeq 0, \qquad \text{with exact weights } \frac{\binom{n}{q}}{\binom{m}{q}\binom{n}{2\ell - k}} \in \mathbb{Q}_{>0}. \tag{3}$$
All $r \ge 1$ overlap terms are retained verbatim with exact rational hypergeometric weights.

### 3.3 Averaging a coloring with its complement

On a diagonal Ramsey class both colorings provide valid full vectors, including all local coordinates. Average these two vectors before eliminating the repeated pattern coordinates. If a complement orbit has mass $X_o$, each pattern in it has averaged density $X_o/|o|$. For every representative the generator checks an explicit isomorphism from its complement to the designated representative. There are ten singleton and 6,080 doubleton orbits at order eight.

### 3.4 Counts in neighborhoods and pair regions (`A_eq` and Base `A_le`)
For any $G \in \mathcal{R}(s, t, n)$, every vertex $v$ has red degree $d(v) \in [d_{\min}, d_{\max}]$, where $d_{\max} := \min(n-1, R_{\text{up}}(s-1, t) - 1)$ and $d_{\min} := \max(0, n - R_{\text{up}}(s, t-1))$ (giving $d \in [35, 40]$ for $R(5,6,81)$ and $d \in [63, 80]$ for $R(6,6,144)$). We introduce exact scaled nonnegative LP variables:
- **Vertex-degree shells ($d \in [d_{\min}, d_{\max}]$):**
  $$\tilde{n}_d := \frac{1}{n} |\{v : d_R(v) = d\}|, \quad \tilde{T}^+_d := \frac{1}{\binom{n}{3}} \sum_{d_R(v)=d} e(G[N_R(v)]), \quad \tilde{T}^-_d := \frac{1}{\binom{n}{3}} \sum_{d_R(v)=d} e(G[N_B(v)]),$$
  together with scaled triple totals $(\widetilde{vK}^\pm_d, \widetilde{vI}^\pm_d, \widetilde{vW}^\pm_d)$ normalized by $\binom{n}{4}$, summing $(t_3, t_0, W)$ over $G[N_R(v)]$ (resp. $G[N_B(v)]$).
- **Common-neighborhood pair & triple shells:**
  - Red edges $uv \in E$: $N^{++}(u,v) := N_R(u) \cap N_R(v) \in \mathcal{R}(s-2, t, c)$ ($0 \le c \le R_{\text{up}}(s-2,t)-1$; for $R(6,6)$, $0 \le c \le 40$).
  - Blue non-edges $uv \notin E$: $N^{--}(u,v) := N_B(u) \cap N_B(v) \in \mathcal{R}(s, t-2, c)$ ($0 \le c \le 40$).
  - Mixed common neighborhoods of ordered pairs $(u, v)$ with $uv \in E$ (resp. $uv \notin E$): $N^{+-}(u,v) := N_R(u) \cap N_B(v) \in \mathcal{R}(s-1, t-1, c)$ ($0 \le c \le 45$ in $R(6,6)$).
  - Common neighborhoods of triangles: $N^{+++}(K_3) \in \mathcal{R}(s-3, t, c)$ ($0 \le c \le 17$ in $R(6,6)$) and $N^{---}(I_3) \in \mathcal{R}(s, t-3, c)$.

These auxiliary variables are coupled **exactly** to $x(G)$ via `A_eq` through all falling-factorial binomial moments fitting within $q \le m$:
- Vertices: $\sum_d \binom{d}{r} n_d$ ($r = 0..m-1$), $\sum_d \binom{d-2}{r} T^+_d$ ($r = 0..m-3$), $\sum_d \binom{d-3}{r} (vK^+_d, vI^+_d, vW^+_d)$ ($r = 0..m-4$), and identically on $N_B(v)$ with size $n-1-d$.
- Pairs ($N^{++}$, $N^{--}$, and mixed $N^{+-}$): $\sum_c \binom{c}{r} m_c$ ($r = 0..m-2$, i.e. degree $6$ at $m=8$), $\sum_c \binom{c-2}{r} U_c$ ($r = 0..m-4$, degree $4$ at $m=8$), and $\sum_c \binom{c-3}{r} (pK_c, pI_c, pW_c)$ ($r = 0..m-5$, degree $3$ at $m=8$). Consequently, the LP relaxation automatically enforces every nonnegative degree-$\le 3$ polynomial weighting $P(c) \ge 0$ of every 3D polyhedral facet and every degree-$\le 4$ weighting of every edge bound.

The next three formulas use raw counts. At fixed pair-region size $c$, the solver coordinates for $m_c$, $U_c$ and $(pK_c,pI_c)$ are divided by $\binom n2$, $\binom n4$ and $\binom n5$, respectively. Substituting the raw counts gives the scaled solver rows. For example, the coefficient multiplying the normalized pair count in the normalized edge lower bound is $e(s',t',c)\binom n2/\binom n4$. At vertex roots the corresponding support sizes are one, three and four.

At every neighborhood size $c$ and vertex degree $d$, we enforce
1. The exact Goodman triple identity on every $c$-vertex graph $H_0$:
   $$W(H_0) - t_3(H_0) - t_0(H_0) - (c - 2)\, e(H_0) + \binom{c}{3} = 0, \tag{4}$$
   together with $3 t_3(H_0) \le W(H_0)$ and $W(H_0) + t_0(H_0) - 2 t_3(H_0) \le \binom{c}{3}$ (since $W = 3 t_3 + \#(\text{induced } P_3)$ and $t_3 + t_0 + \#(\text{induced } P_3) \le \binom{c}{3}$).
2. Exact auxiliary edge bounds $e(s', t', c)\, m_c \le U_c \le E(s', t', c)\, m_c$.
3. Every certified Benson 3D polyhedral facet $a\, U_c + b\, pK_c + \gamma\, pI_c \le \mathrm{rhs} \cdot m_c$ from the audited hull bundle (Primary Bundle for $R(5,6) \le 81$; Master Bundle for $R(6,6) \le 144$).

---

## 4. Local inequalities and Gluing Lemmas, $m=8$ $E(4,6)$ Records, Benson 3D Hulls & Theorem 1

### 4.1 Gluing

A gluing lemma bounds how many vertices in $G \in \mathcal{R}(s, t, n)$ can simultaneously have a neighborhood belonging to an extremal subclass $\mathcal{S} \subseteq \mathcal{R}(s', t', d)$:
- **Red-edge gluing principle (in $\mathcal{R}(5, 5, n)$):** If no graph $G \in \mathcal{R}(5, 5, n)$ contains a red edge $ab$ with both $G[N_R(a)] \in \mathcal{S}$ and $G[N_R(b)] \in \mathcal{S}$, then $S_G := \{v \in V(G) : G[N_R(v)] \in \mathcal{S}\}$ is an independent set, forcing $|S_G| \le 4$ (as $G$ is $I_5$-free).
- **Blue-edge gluing principle (in $\mathcal{R}(4, 6, n)$):** Symmetrically, if no $G \in \mathcal{R}(4, 6, n)$ contains a blue non-edge $ab$ with both $G[N_B(a)] \in \mathcal{S}$ and $G[N_B(b)] \in \mathcal{S}$, then $S_G$ is a red clique, forcing $|S_G| \le 3$ (as $G$ is $K_4$-free).

To rule out an edge (or non-edge) $ab$ with $(N(a), N(b)) \cong (A, B) \in \mathcal{S} \times \mathcal{S}$, every possible induced overlap $K \cong A[N(a) \cap N(b)] \cong B[N(a) \cap N(b)]$ is enumerated using exact (zero-hash) degree-sequence bucketing and explicitly verified automorphism orbits, and the remaining cross-edges between $A \setminus K$ and $B \setminus K$ (plus exterior vertices when constrained by $n$) are proved unsatisfiable by a standalone pure-C++17 exact bitmask/search solver compiled from source, first unit-tested with $0$ false UNSATs on real graphs (`r46_35some.g6` and `r55_42some.g6`). This certifies:

| Lemma | Family & Target Subclass $\mathcal{S}$ | Certified Multiplicity Cap & Consequence |
|---|---|---|
| **G1** | $\mathcal{R}(4,6,n)$ (all $n$): $\mathcal{S} = \mathcal{R}(4,5,24, e \le 117) \cup \mathcal{R}(4,5,23, e \in \{101,102\})$ ($176$ graphs) | $|\{v : N_B(v) \in \mathcal{S}\}| \le 3$ for all $n$ (yields $e(4,6,39) \ge 289$ via exact LP) |
| **G2** | $\mathcal{R}(4,6,40)$ ($d_R \in [15,17]$): $\mathcal{S} = \mathcal{R}(4,5,24, e \le 119) \cup \mathcal{R}(4,5,23,101..102) \cup \mathcal{R}(4,5,22,88..89)$ ($5{,}437$ graphs) | $|\{v : N_B(v) \in \mathcal{S}\}| \le 3$ in $\mathcal{R}(4,6,40)$ (yields $e(4,6,40) \ge 318$ via exact LP) |
| **G3** | $\mathcal{R}(5,5,n)$ (all $n \ge 37$): $\mathcal{S}_{128} = \mathcal{R}(4,5,24, e \ge 128)$ | $|\{v : N_R(v) \in \mathcal{S}_{128}\}| \le 4$ and complement $|\{v : N_B(v) \in \overline{\mathcal{S}_{128}}\}| \le 4$ for all $n \ge 37$ (feeds Primary Hull Bundle) |
| **G4** | $\mathcal{R}(5,5,n)$ (all $n \ge 37$): $\mathcal{S}^* = \{H \in \mathcal{R}(4,5,24) : e(H) \ge 127 \text{ or } 11e(H) + t_0(H) \ge 1690\}$ ($5{,}129$ graphs) | $|\{v : N_R(v) \in \mathcal{S}^*\}| \le 4$ and complement $|\{v : N_B(v) \in \overline{\mathcal{S}^* }\}| \le 4$ for all $n \ge 37$ (feeds Master Hull Bundle) |
| **G5** | $\mathcal{R}(5,5,n)$ (all $n \ge 37$): $\mathcal{S}_{23} = \mathcal{R}(4,5,23, e \ge 121)$ ($121$ graphs) | $|\{v : N_R(v) \in \mathcal{S}_{23}\}| \le 4$ and complement $|\{v : N_B(v) \in \overline{\mathcal{S}_{23}}\}| \le 4$ for all $n \ge 37$ (feeds Master Hull Bundle) |

The order-24 edge-128 family is contained in the star family because $128>127$. This proves G3 directly from G4. The code checks the two blue tests and the two larger red tests in four C++ programs. The direct order-45 edge-130 subtest also appears in the blue-gluing executable. At the other orders, the cap on the edge-130 subset is justified by inclusion.

### 4.2 Auxiliary Exact SDP Edge Records (Waves 2 & 4a)
All `89` ancestor exact-rational SDP edge certificates (`66` core minimal-DAG records + `23` intermediate Wave 2–3 auxiliary records; together with Theorems 1 and 2, `91` exact-rational SDP certificates in total) pass exact duality with $\max_b \mu_b = 0$:
- **Level 0 — Strict-Literature Order-$6$/$7$ & Order-$8$ $E(4, 6)$ Records:** `22` minimal-DAG strict order-$6$ SDPs, `8` pure-literature order-$7$ SDPs (plus `23` intermediate Wave 2–3 auxiliary SDPs across the topological waves), and **six exact order-$8$ localized SDPs** certifying
  $$E(4, 6, 35) \le 274, \quad E(4, 6, 36) \le 285, \quad E(4, 6, 37) \le 296, \quad E(4, 6, 38) \le 306, \quad E(4, 6, 39) \le 316, \quad E(4, 6, 40) \le 323.$$
  *(For $n = 39$, the maximization SDP proves the exact rational bound $31699/100$, yielding $\lfloor 316.99 \rfloor = 316$.)*
- **Level 1 — $R(5, 5, 38..45)$ Records (`8` SDPs):** $8$ exact order-$7$ SDPs certifying $e(5,5,38..45) \ge [295, 315, 337, 360, 384, 409, 436, 464]$ (upper bounds follow identically by self-complementarity $E(5,5,n) = \binom{n}{2} - e(5,5,n)$).
- **Level 2 — $R(5, 6, 70..80)$ Records (`22` SDPs):** $14$ baseline order-$7$ SDPs ($n = 70..78$, including $e(5,6,71) \ge 1004$ and $e(5,6,73) \ge 1080$) together with $8$ localized order-$7$ SDPs certifying
  $$E(5,6,75..80) \le [1384, 1409, 1433, 1454, 1471, 1483], \qquad e(5,6,79) \ge 1341, \qquad e(5,6,80) \ge 1396.$$

### 4.3 Certified Benson 3D Polyhedral Hulls (Primary & Master Bundles)
For every pair $(s, t) \in \{(4,5), (4,6), (5,5), (5,6)\}$ and order $n$, the integer point cloud $\mathcal{P}(s, t, n) := \{(e(G), t_3(G), t_0(G)) : G \in \mathcal{R}(s, t, n)\} \subset \mathbb{Z}^3$ is outer-approximated by an exact-rational polyhedron $\{(e, t_3, t_0) : a_i e + b_i t_3 + \gamma_i t_0 \le \mathrm{rhs}_i\}$ via Benson's algorithm:
- Each facet $(a, b, \gamma, \mathrm{rhs}) \in \mathbb{Z}^4$ is proved by an **independent exact-rational LP dual certificate** maximizing $a e + b t_3 + \gamma t_0$ over the vertex-degree-and-neighborhood LP of $\mathcal{R}(s, t, n)$ (coupling $\sum_v e(N_R(v)) = 3 t_3$, $\sum_v e(N_B(v)) = (n-2)e - 2 \sum_v \binom{d_v}{2} + 3 t_3$, etc. with neighborhood $(e, t_3, t_0)$ hulls, raw McKay–Radziszowski / `r45extreme` slices, Wave-1 gluing caps, and Wave-2/4a SDP edge bounds).
- Because $e, t_3, t_0 \in \mathbb{Z}$ and $a, b, \gamma \in \mathbb{Z}$, any exact rational upper bound $U \in \mathbb{Q}$ certifies $a e + b t_3 + \gamma t_0 \le \lfloor U \rfloor$.
The reduced distribution has 8,321 LP certificates. An identical integer inequality with identical domain is recorded once. A bound restricted to the middle edge range and one valid on a whole class have different domains.

### 4.4 Exact Specification of Theorem 1 ($R(5, 6) \le 81$)
Using the published inputs listed in proof.pdf, Wave 1 gluing, Wave 2 $E(4,6,35..40)$ and $e(5,5,38..45)$, the Primary Benson 3D Hull Bundle, and $44$ exact $\mathcal{R}(3, 6)$ cutting planes lifted to $N^{++}(K_2)$ (with **all** $(5, 6)$ entries explicitly deleted before construction), the order-$7$ exact finite-$n$ SDP for $\mathcal{R}(5, 6, 81)$ comprises:
- $1{,}722$ variables ($979$ canonical $7$-vertex graphs + vertex, pair, triple, and neighborhood variables on $d_R \in [35, 40]$),
- $308$ exact equality constraints (`A_eq`), $4{,}522$ base linear inequalities (`A_le`) + $44$ exact $\mathcal{R}(3,6)$ cutting planes on $N^{++}(K_2) \in \mathcal{R}(3, 6, 0..17)$ (each exhaustively verified with $0 / 761{,}693$ violations on the raw McKay–Radziszowski $\mathcal{R}(3, 6)$ catalog),
- **$87$ PSD blocks**: $52$ standard order-$7$ flag blocks, $15$ base vertex/pair localized blocks ($K_1$ degree-box and quadratic edge envelopes, $K_2$ and $I_2$ linear degree/codegree blocks), and $20$ direct-tuple triple/edge-envelope localized blocks:
  - $2$ triangle blocks ($8\times 8$): $5 - |N^{+++}(K_3)| \ge 0$ (axiom-free, since $N^{+++}(K_3) \in \mathcal{R}(2,6)$ has size $c \le 5$) and $13 - |N^{---}(I_3)| \ge 0$ (via Axiom 1 $R(3,5) = 14$, since $N^{---}(I_3) \in \mathcal{R}(5,3)$ has size $c \le 13$),
  - $8$ red-edge linear $\mathcal{R}(3,6)$ edge-envelope blocks ($4\times 4$: $6$ lower + $2$ upper envelopes $b + a c^{++} \pm e(N^{++}) \ge 0$ across $c \in [0, 17]$),
  - $10$ blue-non-edge linear $\mathcal{R}(5,4)$ edge-envelope blocks ($4\times 4$: $9$ lower + $1$ upper envelopes $b + a c^{--} \pm e(N^{--}) \ge 0$ across $c \in [0, 24]$).
- **Exact rational dual verdict:** `PASS`, $0$ warnings, $\max_b \mu_b = 0$, exact Farkas contradiction gap $\Delta_{81} = +2.1591 \times 10^{-6} > 0$.

---

## 5. The 65 active lifted inequalities in $R(6, 6) \le 144$

### 5.1 General Finite-$n$ Anchor-Lifting Principle
Let $A$ be a labeled $a$-vertex anchor motif (optionally stratified by cross-edge isomorphism class), and let $S(A) \subseteq V(G) \setminus V(A)$ be a canonical conditioned vertex subset that **necessarily** induces a graph $G[S(A)] \in \mathcal{R}(s', t')$ for every $G \in \mathcal{R}(s, t, n)$. Suppose a pure-integer inequality
$$\sum_{i} c_i \, f_i(H_0) \le \mathrm{rhs} \qquad (c_i, \mathrm{rhs} \in \mathbb{Z}) \tag{5}$$
holds for **every** graph $H_0 \in \mathcal{R}(s', t', c)$ ($0 \le c \le R(s', t') - 1$), where each $f_i(H_0)$ counts induced $k_i$-vertex subgraphs of $H_0$ ($k_i \in \{0, 1, \dots, 5\}$) with $a + \max_i k_i \le m$. Summing (5) over all occurrences of anchor $A$ in $G$ and lifting each $q = a + k_i$-vertex term via (1) yields an **exact finite-$n$ linear inequality $\sum_{H \in \mathcal{G}_m} r_H x_H \le 0$ with zero extra LP variables**, which folds onto complement orbits via Lemma 1 as $r_o = \frac{1}{|o|} \sum_{H \in o} r_H$.

### 5.2 Active rows and common regions

For a red clique of size $p$ and a disjoint blue clique of size $q$, take the vertices joined in red to the first and in blue to the second. A red $(6-p)$-clique or a blue $(6-q)$-clique there would extend to a forbidden six-clique. Cross-edges between the roots specify the stratum in the row.

| Red roots | Blue roots | Region class | Active rows |
| ---: | ---: | --- | ---: |
| 3 | 0 | $(3,6)$ | 18 |
| 2 | 2 | $(4,4)$ | 20 |
| 3 | 1 | $(3,5)$ | 6 |
| 3 | 2 | $(3,4)$ | 8 |
| 3 | 3 | $(3,3)$ | 1 |
| 4 | 1 | $(2,5)$ | 6 |
| 4 | 2 | $(2,4)$ | 5 |
| 4 | 3 | $(2,3)$ | 1 |

The reported search pool had 805 lifted cuts. The compact witness retains the 65 with positive multipliers and all 559 active base inequalities. The base support consists of 2 vertex edge bounds, 101 vertex hull facets, 3 vertex Goodman inequalities, 50 pair edge bounds, 50 pair Goodman inequalities, and 353 pair hull facets. A zero multiplier contributes zero in the certificate lemma on page 4 of the paper. The replay verifies each listed local cut, constructs all 6,090 folded coefficients of each active lifted row, and checks the assigned multiplier. [Triangle cuts](cuts/r36_tri_3v4v5v_cuts.json) · [Mixed-anchor cuts](cuts/r66_mixed_anchor_cuts.json)

The 12 cuts in the last three rows are inequalities on independent regions of bounded size. The single $(3,3)$ cut says that the number of edges is at most the number of vertices, since the maximum degree is two.


---

## 6. Exact Soundness Proofs for All `233` PSD Blocks in $R(6, 6) \le 144$

### 6.1 Universal Finite-$n$ Localized Positivstellensatz Lemma
**Lemma 2.** *Let $\sigma$ be a $k$-vertex anchor type, let $v(\phi; G) \in \mathbb{R}^D$ be a vector of rooted subgraph counts around an anchor embedding $\phi: V(\sigma) \hookrightarrow V(G)$ of exterior degree $d_v$ (each entry counts $d_v$-vertex exterior extensions of $\phi$), and let $w(\phi; G) \in \mathbb{R}$ be a scalar graph polynomial with rational coefficients of degree $d_w$ in exterior vertices of $\phi$ such that*
$$w(\phi; G) \ge 0 \qquad \text{for every valid anchor embedding } \phi \text{ in every } G \in \mathcal{R}(s, t, n),$$
*with total vertex budget $q_{\max} := k + 2 d_v + d_w \le m$. Then the finite-$n$ localized moment matrix*
$$M(\sigma, v, w; G) := \frac{1}{\binom{n}{q_{\max}}} \sum_{\phi: V(\sigma) \hookrightarrow V(G)} w(\phi; G) \, v(\phi; G) v(\phi; G)^T \succeq 0 \tag{6}$$
*is an exact rational linear matrix function $\sum_{H \in \mathcal{G}_m} x_H(G) F_H \succeq 0$ (retaining all overlap levels $q \le q_{\max}$ via exact set-partition / binomial expansion and (1), with zero $O(1/n)$ error). Moreover, for any fixed projection matrix $U \in \mathbb{Q}^{D \times D'}$ (such as exact $\{0, 1\}$ orbit-sum or $\{0, \pm 1\}$ antisymmetric/irreducible bases of an $\mathrm{Aut}(\sigma)$-isotypic component), $U^T M(\sigma, v, w; G) U \succeq 0$ holds unconditionally.*

Every one of the `233` PSD blocks in Theorem 2 ($R(6,6) \le 144$) is an instance of Lemma 2 (constructed on the red side and automatically symmetrized across both colors by Lemma 1), partitioned into $8$ families:

### 6.2 Family 1 (`standard_flag`): Complement-Folded Standard Flag Moment Blocks (`106` blocks)
Complement-orbit-deduplicated standard moment matrices (2) for all $k \in \{0, 1, 2, 3, 4, 5, 6\}$ with $w(\phi) \equiv 1$ ($1\,k_0, 1\,k_1, 1\,k_2, 2\,k_3, 6\,k_4, 18\,k_5, 77\,k_6$; $\max d = 272$).

### 6.3 Family 2 (`vertex_pair_localized`): Vertex ($K_1$) & Edge ($K_2$) Localized Blocks (`11` blocks)
Using $d_{\min} = 63, d_{\max} = 80$ (from Theorem 1, $R(5,6) \le 81$), $c^{++} \le 40$ ($R(4,6) \le 41$), and $c^{+-} \le 45$ ($R(5,5) \le 46$):
- Vertex linear upper degree ($k=1, \ell=4, 20\times 20$): $w(v) = 80 - d_R(v) \ge 0$.
- Vertex quadratic degree-box ($k=1, \ell=3, 6\times 6$): $w(v) = (80 - d_R(v))(d_R(v) - 63) \ge 0$.
- Vertex quadratic edge envelopes ($2$ blocks, $k=1, \ell=3, 6\times 6$): exact rational quadratic envelopes $w_{\text{lo}}(v) = e(N_R(v)) - (c_2 d^2 + c_1 d + c_0) \ge 0$ and $w_{\text{hi}}(v) = (c'_2 d^2 + c'_1 d + c'_0) - e(N_R(v)) \ge 0$, verified exact $\ge 0$ for every integer $d \in [63, 80]$ against the certified $e/E(5,6,d)$ bounds.
- Red-edge linear blocks ($7$ blocks, $k=2, \ell=4, 20\times 20$; $4$ symmetric and $3$ asymmetric in $(u_0, u_1)$): nonnegative linear weights $40 - c^{++}$, $90 - (c^{+-} + c^{-+})$, $158 - (d'(u_0) + d'(u_1))$, $(d'(u_0) + d'(u_1)) - 124$, $45 - c^{+-}$, $79 - d'(u_0)$, and $d'(u_0) - 62 \ge 0$, where $d'(u_0) := d_R(u_0) - 1 = c^{++} + c^{+-}$.

### 6.4 Family 3 (`common_nbhd_localized`): Triangle, Edge-Plus-Vertex & Linear $\mathcal{R}(4,6)$ Edge-Envelope Blocks (`20` blocks)
- Triangle common-neighborhood cap ($k=3, \ell=4, 8\times 8, q \le 6$): $w(K_3) = 17 - |N^{+++}(K_3)| \ge 0$ (Axiom 1 $R(3,6) = 18$).
- Red-edge plus vertex cap ($k=3, \ell=4, 8\times 8, q \le 6$): on red edge $u_0 u_1$ and vertex $w$, $w(u_0, u_1; w) = 24 - |N^{++-}(u_0, u_1; w)| \ge 0$ (Axiom 1 $R(4,5) = 25$).
- `18` red-edge linear $\mathcal{R}(4,6)$ edge envelopes ($k=2, \ell=3, 4\times 4, q \le 6$: `16` lower + `2` upper): exact rational linear convex-hull envelopes $b + a c^{++} \pm e(N^{++}(u_0, u_1)) \ge 0$ verified $\ge 0$ for every integer $c \in [0, 40]$ using certified $e/E(4, 6, c)$.

### 6.5 Family 4 (`higher_anchor_localized`): Higher-Anchor Quadratic, Integer-Discreteness & Stratified Blocks (`42` blocks)
Every weight below is nonnegative on integers $c \in [0, c_{\max}]$ via $c(c_{\max} - c) \ge 0$, discrete integrality $(c - a)(c - a - 1) \ge 0$ ($\forall c, a \in \mathbb{Z}$), or exact rational linear edge envelopes $b + a c \pm e \ge 0$:
1. **Triangle $K_3$ (`11` blocks, $k=3, \ell=4, 8\times 8, q \le 7$, $N^{+++}(K_3) \in \mathcal{R}(3,6), c \le 17$):** $c(17-c)$, $(c-15)(c-16)$, $(c-16)(c-17)$, and $8$ exact $\mathcal{R}(3,6)$ linear edge envelopes (`6` lower, `2` upper).
2. **Stratified $K_2 + K_1$ (`15` blocks, $k=3, \ell=4, 8\times 8, q \le 7$, $N^{++-}(u_0, u_1; w) \in \mathcal{R}(4,5), c \le 24$, stratified by $\deg_R(w, \{u_0, u_1\}) \in \{0, 1, 2\}$):** $(24-c)$ and $c(24-c)$ on each of the $3$ strata ($6$ blocks), plus $9$ exact $\mathcal{R}(4,5)$ linear edge envelopes on the $P_3$ stratum $\deg_R = 1$ (`8` lower, `1` upper).
3. **Clique $K_4$ (`4` blocks, $k=4, \ell=5$, $N^{++++}(K_4) \in \mathcal{R}(2,6), c \le 5$, axiom-free):** full $16\times 16$ linear block $5 - c \ge 0$ ($q \le 7$), plus three $q=8$ $S_4$-symmetric $5\times 5$ blocks $c(5-c)$, $(c-3)(c-4)$, $(c-4)(c-5) \ge 0$.
4. **Stratified $K_3 + K_1$ (`9` blocks, $k=4, \ell=5, 8\times 8\ S_3$-sym, $N^{+++-}(K_3; u) \in \mathcal{R}(3,5), c \le 13$, stratified by $\deg_R(u, K_3) \in \{0,1,2,3\}$):** $(13-c)$ ($q \le 7$) and $c(13-c)$ ($q=8$) on all $4$ strata ($8$ blocks), plus $(c-12)(c-13)$ on the $\deg_R = 0$ stratum ($q=8$).
5. **Disjoint $K_2 + I_2$ (`1` block, $k=4, \ell=5, 9\times 9\ (\mathbb{Z}_2\times\mathbb{Z}_2)$-sym, $q=8$):** $c(17-c) \ge 0$ on $N^{++--}(K_2, I_2) \in \mathcal{R}(4,4)$ ($c \le 17$).
6. **Order-$5$ Anchors $K_4 + K_1$ & $K_3 + I_2$ (`2` blocks, $k=5, \ell=6, q=8$):** $10\times 10\ S_4$-sym block $4 - |N^{++++-}(K_4; u)| \ge 0$ (axiom-free $\mathcal{R}(2,5)$) and $12\times 12\ (S_3\times\mathbb{Z}_2)$-sym block $8 - |N^{+++--}(K_3, I_2)| \ge 0$ (Axiom 1 $R(3,4) = 9$).

### 6.6 Family 5 (`near_clique_zero_axiom`): Near-Clique ($K_5$ & $K_5 - e$) Exterior-Spectrum Blocks (`13` blocks — elementary clique consequences)
**Elementary Proof for Every $(K_6, I_6)$-Free Graph $G$ (Zero External Axioms):**
- **Anchor $S = K_5$ ($k=5, q=8$):** No exterior vertex is red to all $5$ vertices of $S$ (else $K_6$). For each $v_i \in S$, define $U_i := N_R(S \setminus \{v_i\}) \cap N_B(v_i)$. No two vertices of $U_i$ are joined by a red edge (else together with $S \setminus \{v_i\}$ they form $K_6$); hence $U_i \cup \{v_i\}$ is a blue clique, forcing $|U_i| \le 4$ (else $I_6$). Letting $W_4 := \bigsqcup_{i=0}^4 U_i$, we immediately obtain $|W_4| \le 20$, $|W_4 \setminus U_0| \le 16$, $|U_0| + |U_1| \le 8$, and $|U_2|+|U_3|+|U_4| \le 12$. This produces **`8` axiom-free linear blocks**: $5\times 5$ ($20-|W_4|$), $9\times 9$ ($20-|W_4|$, $16-|W_4\setminus U_0|$, $4-|U_0|$), and $15\times 15$ ($20-|W_4|$, $12-|U_2|-|U_3|-|U_4|$, $8-|U_0|-|U_1|$, $4-|U_0|$).
- **Anchor $S = K_5 - e$ with missing blue edge $\{u, v\}$ ($k=5, 16\times 16, q=8$):** Let $Z := N_R(S)$, $Y_u := N_R(S \setminus \{v\}) \cap N_B(v)$, $Y_v := N_R(S \setminus \{u\}) \cap N_B(u)$, $X_u := Z \cup Y_u = N_R(S \setminus \{v\})$, and $X_v := Z \cup Y_v$. Since $S \setminus \{v\} \cong K_4$, $X_u$ contains no red edge (else $K_6$), so $|X_u| \le 5$ and $|Z| \le 5$; moreover $Y_u \cup \{v\}$ is a blue clique, forcing $|Y_u| \le 4$. This produces **`5` axiom-free $16\times 16$ blocks**: $10 - |X_u| - |X_v|$, $5 - |X_u|$, $8 - |Y_u| - |Y_v|$, $4 - |Y_u|$, and $5 - |Z| \ge 0$.

### 6.7 Family 6 (`higher_order_q8_localized`): Order-$8$ Higher-Flag ($\ell = k+2$) & Cross-Weighted Blocks (`15` blocks)
1. **Stratified $K_2 + K_1$ at $\ell = 5$ (`3` blocks, $k=3, \ell=5, 42\times 42\ \mathbb{Z}_2$-sym, $q=8$):** $(24 - |N^{++-}(a,b;w)|) \ge 0$ lifted from $\ell=4$ ($8\times 8$) to $2$-vertex exterior flags ($\ell=5$, $42\times 42$) across all $3$ strata $\deg_R(w, \{a,b\}) \in \{0, 1, 2\}$.
2. **$S_3$-Decomposed $K_3$ at $\ell = 5$ (`2` blocks, $k=3, \ell=5, q=8$):** Exact pure-integer $\{0,1\}$ $S_3$-orbit basis ($26\times 26$) and $\{0, \pm 1\}$ $(0,1)$-antisymmetric basis $v_p - v_{\tau(p)}$ ($24\times 24$) for $(17 - |N^{+++}(K_3)|) \ge 0$; together they are $100\%$ equivalent to the full $72\times 72$ $S_3$-invariant moment block.
3. **Cross-Weighted $K_2$ and $I_2$ at $\ell = 4$ (`9` blocks, $k=2, \ell=4, 20\times 20, q=8$):** Products of two nonnegative pair bounds (with $c^{++} \le 40$, $c^{+-} \le 45$, $c^{--} \le 80$ on a red edge since $N^{--}(u_0, u_1) \subseteq N_B(u_0) \in \mathcal{R}(6,5)$, and $d'(u_0) \le 79$):
   $$(40-c^{++})(45-c^{+-}),\quad c^{++}(40-c^{++}),\quad (40-c^{++})(79-d'(u_0)),\quad c^{+-}(45-c^{+-}),\quad c^{+-}(45-c^{-+}),\quad (45-c^{+-})(80-c^{--}),$$
   together with `2` exact $\mathcal{R}(4,6)$ upper linear edge envelopes $b + a c^{++} - e(N^{++}) \ge 0$ lifted to $\ell=4$ ($20\times 20$), and $c^{+-}(45 - c^{+-}) \ge 0$ on a blue non-edge $I_2$ ($20\times 20$).
4. **Full $16\times 16$ $S_4$-Symmetric Quadratic $K_4$ (`1` block, $k=4, \ell=5, 16\times 16, q=8$, axiom-free):** $c(5 - c) \ge 0$ on $N^{++++}(K_4)$.

### 6.8 Family 7 (`anticolor_shell_zero_axiom`): Anti-Color Shell-Coupling & Lifted $K_4 + u$ Blocks (`9` blocks — elementary clique consequences)
On any red $K_4$, $W_4(K_4) := N_R(K_4)$ is a blue clique of size $\le 5$ (zero external axioms). Partition exterior vertices into shells $W_j(K_4) := \{w \notin K_4 : |N_R(w) \cap K_4| = j\}$ ($j \in \{0..4\}$):
- **`4` cross-shell anti-color quadratic blocks ($k=4, q=8$, $5\times 5$ and $16\times 16$ full $S_4$):** $(5 - |W_4|)\,|W_0| \ge 0$ and $(5 - |W_4|)\,|W_2| \ge 0$, coupling the red-clique shell $W_4$ with anti-color shells $W_0$ and $W_2$.
- **`5` lifted $K_4 + u$ blocks ($k=5, q=8$):** Adjoining a fifth vertex $u \notin K_4$ with $\deg_R(u, K_4) = \mathrm{st} \in \{0, 1, 2\}$ preserves $|W_4(K_4) \setminus \{u\}| \le 5$, yielding $(5 - |W_4(K_4)\setminus\{u\}|) \ge 0$ on $10\times 10$ ($S_4$-sym, $\mathrm{st}=0,1$), $16\times 16$ ($S_3$-sym, $\mathrm{st}=0,1$), and $18\times 18$ ($S_2 \times S_2$-sym, $\mathrm{st}=2$).

### 6.9 Family 8 (`z2_s4_discreteness_localized`): $\mathbb{Z}_2$-Split Triangle/$P_3$, $S_4$ Specht-Module & Integer-Discreteness Blocks (`17` blocks)
1. **Additional $K_2$ ($\ell=4$) cross-weights (`3` blocks, $20\times 20$):** $(40 - c^{++})\, c^{--}$, $(40 - c^{++})(d_R(u_0) - 63)$, and $(45 - c^{+-})(d_R(u_0) - 63) \ge 0$.
2. **Exact $\mathbb{Z}_2$-split (`48x48` symmetric + `24x24` antisymmetric, pure $\{0, \pm 1\}$) $K_3$ and $P_3$ blocks at $\ell = 5$ (`7` blocks, $q=8$):**
   - On $K_3$ (distinguished $u_0$, unordered $\{u_1, u_2\}$): $(24 - |U_0|)$ (`48+24`, where $U_0 = N_R(u_1, u_2) \cap N_B(u_0) \in \mathcal{R}(4,5)$), and the **tightened $-1$ bound** $(39 - |W_3| - |U_0|) \ge 0$ (`48+24`), valid because $W_3 \sqcup U_0 = N_R(u_1, u_2) \setminus \{u_0\}$ while $u_0 \in N_R(u_1, u_2) \in \mathcal{R}(4,6)$ already occupies $1$ of the at most $40$ vertices of $N_R(u_1, u_2)$.
   - On red $P_3$ with leaf $u_0$ (red edge $u_1 u_2$, $u_0$ red to $u_1$ and blue to $u_2$): $(24 - |N^{++-}(u_1, u_2; u_0)|)$ (`48x48`).
   - On red $P_3$ with center $u_0$ ($u_0$ red to both $u_1, u_2$, $u_1 u_2$ blue): $(40 - |N_B(u_1, u_2) \setminus \{u_0\}|)$ (`48+24`, since $N_B(u_1, u_2) \in \mathcal{R}(6,4)$ has size $\le 40$).
3. **Axiom-Free $S_4$ Specht-Module $(2,2)$ Block (`1` block, $k=5, 2\times 2, q=8$):** On $K_4 + u$ ($\deg_R(u, K_4) = 0$), the $2$-dimensional irreducible representation $(2,2)$ of $S_4$ acts on the $6$-element shell $W_2(K_4)$ (pairs $\{i,j\} \subset K_4$) via pure-integer basis vectors $e_1 = (v_{01}+v_{23}) - (v_{02}+v_{13})$ and $e_2 = (v_{01}+v_{23}) - (v_{03}+v_{12})$, weighted by $(5 - |W_4(K_4)|) \ge 0$ (zero external axioms).
4. **Non-SOS Integer-Discreteness Cubic & Quartic Blocks (`6` blocks, $4\times 4, q=8$):** For every $x \in \mathbb{Z}$ and $a \in \mathbb{Z}$, $(x - a)(x - a - 1) = (x - a - \tfrac{1}{2})^2 - \tfrac{1}{4} \ge 0$, strictly tighter by $-\tfrac{1}{4}$ than any real sum-of-squares polynomial. Writing $W_3 := |N^{+++}(K_3)|$ (exterior vertices red to all $3$ vertices of $K_3$) and $W_0 := |N^{---}(K_3)|$ (exterior vertices blue to all $3$ vertices of $K_3$), we evaluate in exact integer binomial basis:
   - On $K_3$ (`4` blocks, $4\times 4$): $(17 - W_3)(W_3 - 13)(W_3 - 14)$, $(17 - W_3)(W_3 - 14)(W_3 - 15)$, $(17 - W_3)(W_0 - 15)(W_0 - 16)$, and $(17 - W_3)(W_0 - 18)(W_0 - 19) \ge 0$.
   - On $K_2$ (`2` blocks, $4\times 4$): $(40 - c^{++})(45 - c^{+-})(c^{++} - 33)(c^{++} - 34)$ and $(40 - c^{++})(45 - c^{+-})(c^{--} - 36)(c^{--} - 37) \ge 0$.
