# Structural Results on $q$-Proper Circular-Arc Graphs in Lean 4

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4813](https://img.shields.io/badge/unsolved--science-PR_%234813-brightgreen)](https://github.com/Okidoki9903/unsolved-science/pull/4813)
[![Verify Lean 4](https://github.com/sntntHb/q-proper-circular-arc-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/q-proper-circular-arc-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076076.svg)](https://doi.org/10.5281/zenodo.25076076)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) first-principles structural resolution for **Problem 6** ($q$-proper circular-arc graphs) of Guillermo Durán, Luciano N. Grippo, and Martín D. Safe, *Structural results on circular-arc graphs and circle graphs: A survey and the main open problems*, *Discrete Applied Mathematics*, Vol. 164, Part 2, 2014, pp. 427–444 (`FORM-20127`).

## Main Results

1. **Universal Clique-Number Containment Bound (`universal_clique_containment_bound`):** For any $n$-vertex graph $H$ with no universal vertex and clique number at most $\omega$, $K_m \vee H \in q\text{-PCA} \implies m(n - 2\omega) \le nq$.
2. **Complete Join-of-Cycle-Power Characterization (`joinClique_cyclePower_qpca_iff`):** For all $t \ge 0$, $k \ge 2t + 3$, $m \ge 0$, and $q \ge 0$:

$$
K_m \vee C_k^t \in q\text{-PCA} \iff m(k - 2t - 2) \le kq,
$$

unifying all complete split graphs ($t = 0$), generalized wheels ($t = 1$), and cycle powers ($t \ge 0$).
3. **Infinite Family of Minimal Forbidden Induced Subgraphs & Strict Hierarchy (`F_qt_minimal_forbidden`, `F_qt_in_next_level`, `qpca_strict_hierarchy`):** For every $q \ge 0$ and $t \ge 0$, $F_{q,t} := K_{(2t+3)q+1} \vee C_{2t+3}^t \cong K_{(2t+3)q+1} \vee \overline{C_{2t+3}}$ is a minimal forbidden induced subgraph for $q$-PCA lying in $(q+1)$-PCA, generalizing Tucker's (1974) family at $q = 0$ and proving $q\text{-PCA} \subsetneq (q+1)\text{-PCA}$.
4. **Complete Classification of Minimal Forbidden Complete Split Graphs (`completeSplit_minimal_forbidden_iff`):** Exact if-and-only-if classification of all minimal forbidden $K_m \vee rK_1$ for $q$-PCA (count grows as $\Theta(\sqrt{q})$, vs. 1 for $q$-PIG).
5. **Strict Separation from $q$-Proper Interval Graphs (`qpca_strictly_contains_qpig_on_interval`):** For every $q \ge 1$, $K_{q+1} \vee 3K_1 \in (q\text{-PCA} \cap \text{INT}) \setminus q\text{-PIG}$.

*Scope note:* Completely disjoint from open PR `#2392` on `Okidoki9903/unsolved-science` (which addresses Problem 8 on Helly circle split composition). The complete minimal forbidden list for arbitrary general graphs in $q$-PCA ($q \ge 1$) remains open.

## Files

- [`QProperCircularArc.lean`](QProperCircularArc.lean) — 2,749-line standalone pure Lean 4 (`Init`-only) formalization (all 7 main theorems audited to `[propext, Classical.choice, Quot.sound]`).
- [`verify_all.py`](verify_all.py) — portable stdlib-only verifier checking 120 tight $K_m \vee C_k^t$ models, 16 $F_{q,t}$ instances, minimal forbidden complete split graphs ($q = 0..6$), and interval separations ($q = 1..6$).
- [`REPORT.md`](REPORT.md) — full literature audit (through Dec 2026), proof overview, and axiom audit.

## Verification

```bash
lean QProperCircularArc.lean
python3 verify_all.py
```
