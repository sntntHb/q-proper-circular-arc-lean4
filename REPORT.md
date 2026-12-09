# FORM-20127: Structural Results on $q$-Proper Circular-Arc Graphs

**Source Paper:** Guillermo Durán, Luciano N. Grippo, and Martín D. Safe, *"Structural results on circular-arc graphs and circle graphs: A survey and the main open problems"*, *Discrete Applied Mathematics*, Vol. 164, Part 2, 2014, pp. 427–444.

**Target Subproblem:** **Problem 6** ("Find a characterization by forbidden induced subgraphs for $q$-proper circular-arc graphs, defined analogously to $q$-proper interval graphs"). Completely disjoint from open PR `#2392` (which targets Problem 8: Helly circle split composition).

**Status:** `SOLVED_PART` — Complete first-principles structural resolution for Problem 6 across major infinite graph families: exact characterizations for all joins $K_m \vee C_k^t$ (including all complete split graphs $K_m \vee rK_1$ and all generalized wheels $K_m \vee C_k$), complete classification of all minimal forbidden complete split graphs for $q$-PCA, an explicit infinite 2-parameter family $F_{q,t}$ of minimal forbidden induced subgraphs for every $q \ge 0$ lying inside $(q+1)$-PCA (generalizing Tucker's 1974 family $K_1 \vee \overline{C_{2t+3}}$ and establishing the strict hierarchy $q\text{-PCA} \subsetneq (q+1)\text{-PCA}$), and the strict separation $q\text{-PIG} \subsetneq q\text{-PCA} \cap \text{INT}$ for every $q \ge 1$. A complete list of minimal forbidden induced subgraphs for arbitrary general graphs in $q$-PCA ($q \ge 1$) remains open.

---

## 1. Literature Audit of Durán–Grippo–Safe (2014) Through December 2026

| # | Open Problem in Durán–Grippo–Safe (2014) | Status through Dec 2026 | Notes |
|---|---|---|---|
| **1** | Forbidden induced subgraph characterization of circular-arc graphs within chordal graphs | **Resolved (2024–2025)** | Cao & Krawczyk (`arXiv:2409.02733`, *Characterization of Circular-arc Graphs: III. Chordal Graphs*). Excluded. |
| **2** | Forbidden induced subgraph characterization of circular-arc graphs within $H$-free graphs for 4-vertex $H$ | **Partially open** | $H \in \{P_4, \text{paw}, \text{diamond}\}$ solved by Bonomo–Durán–Grippo–Safe (2009); remaining 8 four-vertex graphs still open. |
| **3** | Restricted circular-arc forbidden induced subgraph characterization (claw-free / subclass) | **Open** | Claw-free circular-arc balancedness studied (Bonomo et al. 2014); general forbidden list open. |
| **4** | Forbidden induced subgraph characterization for normal circular-arc graphs | **Open** | Normal *Helly* circular-arc graphs resolved by Cao–Grippo–Safe (2014/2017); general normal CA remains open. |
| **5** | Forbidden induced subgraph characterization for Helly circular-arc graphs | **Open** | Non-minimal characterization within CA known (Joeris et al. 2011); general minimal forbidden list open. |
| **6** | Forbidden induced subgraph characterization for $q$-proper circular-arc graphs | **Open ($q \ge 1$) — TARGETED HERE** | $q = 0$ (proper CA) solved by Tucker (1974). For $q \ge 1$, analogous to Proskurowski–Telle (1999) $q$-proper interval graphs, no prior forbidden induced subgraph results found through Dec 2026. |
| **7** | Characterize circle graphs by forbidden induced subgraphs within chordal graphs | **Partially open** | Split graphs resolved (Bonomo-Braberman et al. 2020/2022); well-partitioned chordal graphs resolved (Dwary–Krishna 2025, `arXiv:2504.04256`); general chordal graphs still open. |
| **8** | Decomposition under which Helly circle graphs are closed | **EXCLUDED (PR `#2392`)** | Explicitly excluded per scope rules. |
| **9** | Characterize Helly circle graphs by forbidden induced subgraphs | **Open** | Within circle graphs: diamond-free (Daligault–Gonçalves–Rao 2010); general minimal list open. |

---

## 2. Main Theorems Formalized from First Principles

All definitions (simple graphs, vertex deletion, graph isomorphism, discrete circular-arc models on $\mathbb{Z}/N\mathbb{Z}$, proper containment, $q$-proper circular-arc graphs, minimal forbidden induced subgraphs, discrete linear interval models, and $q$-proper interval graphs) and all proofs are formalized from first principles in standalone pure Lean 4 (`QProperCircularArc.lean`, `Init`-only, zero external imports).

### Theorem 1 (`universal_clique_containment_bound`)

Let $H$ be any simple graph on $n$ vertices with no universal vertex and clique number at most $\omega$. In any circular-arc model of the join $K_m \vee H$, every universal arc $U$ properly contains at least $n - 2\omega$ arcs of $H$ (because any arc of $H$ intersecting $U$ without being contained in $U$ must contain at least one of the two boundary points of $U$, and arcs sharing a point form a clique of size $\le \omega$). By double counting:

$$
K_m \vee H \in q\text{-PCA} \implies m \cdot (n - 2\omega) \le n \cdot q.
$$

### Theorem 2 (`joinClique_cyclePower_qpca_iff`)

Let $C_k^t$ be the $t$-th power of the $k$-cycle (for $t = 0$, $C_k^0 = kK_1$; for $t = 1$, $C_k^1 = C_k$). For all $t \ge 0$, $k \ge 2t + 3$, $m \ge 0$, and $q \ge 0$:

$$
K_m \vee C_k^t \in q\text{-PCA} \iff m \cdot (k - 2t - 2) \le k \cdot q.
$$

Necessity follows from Theorem 1 using $\omega(C_k^t) \le t + 1$ (proved via an antipodal-pair partition of the $2t$-neighborhood around a vertex). Sufficiency is proved by an explicit closed-form discrete circular-arc model on $\mathbb{Z}/(k(m+2))\mathbb{Z}$ assigning each universal vertex $u \in \{0, \dots, m-1\}$ to block $\lfloor u k / m \rfloor$ with uniform arc length $(k - t - 1)(m + 2)$.

### Theorem 3 (`F_qt_minimal_forbidden`, `F_qt_in_next_level`, `qpca_strict_hierarchy`)

For every $q \ge 0$ and every $t \ge 0$, define

$$
F_{q, t} := K_{(2t+3)q + 1} \vee C_{2t+3}^t \quad (\cong K_{(2t+3)q + 1} \vee \overline{C_{2t+3}}).
$$

Then:

1. $F_{q, t}$ is a **minimal forbidden induced subgraph** for $q$-PCA: $F_{q,t} \notin q\text{-PCA}$, while for every vertex $v \in V(F_{q,t})$, $F_{q,t} - v \in q\text{-PCA}$.
   - Deleting a clique vertex yields $K_{(2t+3)q} \vee C_{2t+3}^t \in q\text{-PCA}$ by Theorem 2.
   - Deleting any cycle vertex $v$ yields a $0$-proper circular-arc graph (placing all $(2t+3)q + 1$ universal arcs at the deleted vertex's block $v$, so zero remaining arcs are properly contained in any arc).
2. $F_{q, t} \in (q + 1)\text{-PCA}$.
3. Consequently, for every $q \ge 0$, $q$-PCA has **infinitely many minimal forbidden induced subgraphs** (all inside $(q+1)$-PCA), generalizing Tucker's (1974) infinite family $\{K_1 \vee \overline{C_{2t+3}} : t \ge 0\}$ at $q = 0$, and establishing the strict hierarchy $0\text{-PCA} \subsetneq 1\text{-PCA} \subsetneq 2\text{-PCA} \subsetneq \cdots \subsetneq \text{CA}$.

### Theorem 4 (`completeSplit_minimal_forbidden_iff`)

For all $q \ge 0$, $m = m' + 1 \ge 1$, and $r \ge 3$, the complete split graph $K_m \vee rK_1$ is a **minimal forbidden induced subgraph** for $q$-PCA if and only if

$$
m = \left\lfloor \frac{rq}{r-2} \right\rfloor + 1 \quad \text{and} \quad \left(r = 3 \;\lor\; \left\lfloor \frac{rq}{r-2} \right\rfloor < \left\lfloor \frac{(r-1)q}{r-3} \right\rfloor\right).
$$

In particular, the number of minimal forbidden complete split graphs for $q$-PCA grows unboundedly as $\Theta(\sqrt{q})$ (e.g., 1 for $q = 0$: $K_{1,3}$; 3 for $q = 1$: $K_4 \vee 3K_1, K_3 \vee 4K_1, K_2 \vee 5K_1$; 4 for $q = 2$; 5 for $q = 3, 4$; 6 for $q = 5$; 7 for $q = 6$), contrasting sharply with $q$-proper interval graphs (Proskurowski–Telle 1999), which have a unique minimal forbidden induced subgraph $K_{q+1} \vee 3K_1$ within interval graphs.

### Theorem 5 (`qpca_strictly_contains_qpig_on_interval`)

For every $q \ge 1$, the complete split graph $K_{q+1} \vee 3K_1$ satisfies:

1. $K_{q+1} \vee 3K_1$ is an **interval graph** (explicit linear interval model on $\{0, 1, 2, 3, 4\}$),
2. $K_{q+1} \vee 3K_1 \in q\text{-PCA}$ (by Theorem 2 with $t = 0, r = 3$, since $q + 1 \le 3q$),
3. $K_{q+1} \vee 3K_1 \notin q\text{-PIG}$ (in any linear interval model, the unique middle interval of $3K_1$ is strictly contained in all $q + 1$ universal intervals).

Hence, whereas $0\text{-PIG} = 0\text{-PCA} \cap \text{INT}$, for every $q \ge 1$ we have the strict inclusion $q\text{-PIG} \subsetneq q\text{-PCA} \cap \text{INT}$.

---

## 3. Verification & Axiom Audit

- **Lean 4 compiler:** `Lean (version 4.36.0)` — compiled `QProperCircularArc.lean` (2,749 lines) with exit code `0`, zero errors, zero warnings, zero external imports.
- **`#print axioms` output:**

```text
'QProperCircularArc.universal_clique_containment_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QProperCircularArc.joinClique_cyclePower_qpca_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'QProperCircularArc.F_qt_minimal_forbidden' depends on axioms: [propext, Classical.choice, Quot.sound]
'QProperCircularArc.F_qt_in_next_level' depends on axioms: [propext, Classical.choice, Quot.sound]
'QProperCircularArc.qpca_strict_hierarchy' depends on axioms: [propext, Classical.choice, Quot.sound]
'QProperCircularArc.completeSplit_minimal_forbidden_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'QProperCircularArc.qpca_strictly_contains_qpig_on_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Independent Python verification:** `verify_all.py` (stdlib-only) independently verifies 120 tight $K_m \vee C_k^t$ models, 16 $F_{q,t}$ instances with all cycle-vertex and clique-vertex deletions, complete split minimal forbidden lists for $q = 0..6$, and the interval and $q$-PCA separation witnesses for $q = 1..6$.

---

## 4. Files

- `QProperCircularArc.lean` — Standalone pure Lean 4 (`Init`-only) formalization of Theorems 1–5.
- `verify_all.py` — Portable Python stdlib-only verification script.
- `REPORT.md` — This report.
