/-!
# Structural Theorems on q-Proper Circular-Arc Graphs
## Targeting Problem 6 of Durán, Grippo, and Safe (Discrete Applied Mathematics 164(2), 2014)

100% standalone pure Lean 4 (`Init`-only, zero external imports, zero custom axioms, complete proofs).

Main results proved from first principles:
1. `universal_clique_containment_bound`:
   For any graph `H` on `n` vertices with no universal vertex and clique number at most `ω`,
   if `K_m ∨ H` is a `q`-proper circular-arc graph then `m * (n - 2 * ω) ≤ n * q`.
2. `joinClique_cyclePower_qpca_iff`:
   For all `t ≥ 0`, `k ≥ 2*t + 3`, `m ≥ 1`, `q ≥ 0`:
   `K_m ∨ C_k^t` is `q`-proper circular-arc iff `m * (k - 2*t - 2) ≤ k * q`.
3. `F_qt_minimal_forbidden` and `F_qt_in_next_level`:
   For every `q ≥ 0` and `t ≥ 0`, `F_{q,t} := K_{(2t+3)q+1} ∨ C_{2t+3}^t` is a minimal
   forbidden induced subgraph for `q`-proper circular-arc graphs lying inside `(q+1)`-PCA.
   This yields an infinite family of minimal forbidden induced subgraphs for every `q ≥ 0`
   (generalizing Tucker's 1974 family `K_1 ∨ \overline{C_{2t+3}}` at `q = 0`) and proves the
   strict hierarchy `q-PCA ⊂neq (q+1)-PCA`.
4. `completeSplit_minimal_forbidden_iff`:
   Complete characterization of all minimal forbidden complete split graphs `K_m ∨ rK_1`
   for `q`-PCA: `m = (r*q)/(r-2) + 1` and `(r = 3 ∨ (r*q)/(r-2) < ((r-1)*q)/(r-3))`.
5. `qpca_strictly_contains_qpig_on_interval`:
   For every `q ≥ 1`, `K_{q+1} ∨ 3K_1` is an interval graph and `q`-proper circular-arc,
   yet not `q`-proper interval (`q-PIG ⊂neq q-PCA ∩ INT`), contrasting with `q = 0`.
-/

namespace QProperCircularArc

open Classical

/-! ## Section 1: Finite Counting and Double-Counting Infrastructure -/

noncomputable def ind (P : Prop) : Nat := if P then 1 else 0

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := by unfold ind; simp [h]
theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by unfold ind; simp [h]
theorem ind_eq_of_iff {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by
  by_cases hp : P
  · rw [ind_pos hp, ind_pos (h.mp hp)]
  · rw [ind_neg hp, ind_neg (fun hq => hp (h.mpr hq))]

noncomputable def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ + finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

noncomputable def finCount (n : Nat) (P : Fin n → Prop) : Nat :=
  finSum n (fun i => ind (P i))

theorem finSum_mono {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact Nat.add_le_add (h ⟨n, Nat.lt_succ_self n⟩) (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

theorem finSum_const (n c : Nat) : finSum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    rw [Nat.succ_mul]
    omega

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    finSum m (fun u => finSum n (fun v => f u v)) =
    finSum n (fun v => finSum m (fun u => f u v)) := by
  induction m with
  | zero =>
    simp only [finSum]
    have h0 : finSum n (fun _ => 0) = 0 := by rw [finSum_const]; simp
    exact h0.symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun u v => f ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ v)]
    rw [← finSum_add]

theorem finCount_mono {n : Nat} {P Q : Fin n → Prop} (h : ∀ i, P i → Q i) :
    finCount n P ≤ finCount n Q := by
  apply finSum_mono
  intro i
  by_cases hp : P i
  · rw [ind_pos hp, ind_pos (h i hp)]; exact Nat.le_refl 1
  · rw [ind_neg hp]; exact Nat.zero_le _

theorem finCount_union_le {n : Nat} (P Q : Fin n → Prop) :
    finCount n (fun i => P i ∨ Q i) ≤ finCount n P + finCount n Q := by
  unfold finCount
  rw [← finSum_add]
  apply finSum_mono
  intro i
  by_cases hp : P i <;> by_cases hq : Q i <;> simp [ind, hp, hq]

theorem finSum_eq_of_eq {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g :=
  Nat.le_antisymm (finSum_mono (fun i => Nat.le_of_eq (h i)))
                  (finSum_mono (fun i => Nat.le_of_eq (h i).symm))

theorem finCount_compl {n : Nat} (P : Fin n → Prop) :
    finCount n P + finCount n (fun i => ¬ P i) = n := by
  unfold finCount
  rw [← finSum_add]
  have h1 : finSum n (fun i => ind (P i) + ind (¬ P i)) = finSum n (fun _ => 1) := by
    apply finSum_eq_of_eq
    intro i
    by_cases hp : P i
    · rw [ind_pos hp, ind_neg (not_not.mpr hp)]
    · rw [ind_neg hp, ind_pos hp]
  rw [h1, finSum_const, Nat.mul_one]

theorem finCount_eq_of_iff {n : Nat} {P Q : Fin n → Prop} (h : ∀ i, P i ↔ Q i) :
    finCount n P = finCount n Q :=
  Nat.le_antisymm (finCount_mono (fun i hp => (h i).mp hp))
                  (finCount_mono (fun i hq => (h i).mpr hq))

theorem finCount_le_card {n : Nat} (P : Fin n → Prop) : finCount n P ≤ n := by
  have := finCount_compl P; omega

theorem finSum_split {n m : Nat} (f : Fin (n + m) → Nat) :
    finSum (n + m) f =
    finSum n (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩) +
    finSum m (fun j => f ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩) := by
  induction m with
  | zero =>
    simp [finSum]
  | succ m ih =>
    change f ⟨n + m, Nat.lt_succ_self (n + m)⟩ +
      finSum (n + m) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
      finSum n (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n (m + 1))⟩) +
      (f ⟨n + m, Nat.add_lt_add_left (Nat.lt_succ_self m) n⟩ +
       finSum m (fun j => f ⟨n + j.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.isLt) n⟩))
    have h := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    dsimp only at h
    rw [h]
    omega

theorem finCount_add_le_of_finCount {n m : Nat} (P : Fin (n + m) → Prop) :
    finCount m (fun j => P ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩) ≤ finCount (n + m) P := by
  unfold finCount
  rw [finSum_split]
  exact Nat.le_add_left _ _

theorem finCount_zero_of_forall_not {n : Nat} {P : Fin n → Prop} (h : ∀ i, ¬ P i) :
    finCount n P = 0 := by
  unfold finCount
  have h0 : finSum n (fun i => ind (P i)) ≤ finSum n (fun _ => 0) := by
    apply finSum_mono; intro i; rw [ind_neg (h i)]; exact Nat.le_refl 0
  rw [finSum_const, Nat.mul_zero] at h0
  exact Nat.eq_zero_of_le_zero h0

theorem finCount_singleton {n : Nat} (a : Fin n) :
    finCount n (fun i => i = a) = 1 := by
  have huniq : ∀ k (hk : k ≤ n),
      finSum k (fun i : Fin k => ind ((⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin n) = a)) =
      if a.val < k then 1 else 0 := by
    intro k hk
    induction k with
    | zero => simp [finSum]
    | succ k ih =>
      simp only [finSum]
      rw [ih (Nat.le_of_succ_le hk)]
      by_cases heq : a.val = k
      · have hfin : (⟨k, hk⟩ : Fin n) = a := Fin.ext heq.symm
        rw [ind_pos hfin]; simp [heq]
      · have hneq : (⟨k, hk⟩ : Fin n) ≠ a := fun h => heq (congrArg Fin.val h).symm
        rw [ind_neg hneq]
        by_cases hlt : a.val < k
        · have hlt2 : a.val < k + 1 := by omega
          simp [hlt, hlt2]
        · have hlt2 : ¬ (a.val < k + 1) := by omega
          simp [hlt, hlt2]
  have h := huniq n (Nat.le_refl n)
  simp only [a.isLt, ↓reduceIte] at h
  unfold finCount
  exact h

theorem finCount_bijection {n1 n2 : Nat} (e : Fin n1 → Fin n2) (e_inv : Fin n2 → Fin n1)
    (hl : ∀ i, e_inv (e i) = i) (hr : ∀ j, e (e_inv j) = j) (P : Fin n2 → Prop) :
    finCount n1 (fun i => P (e i)) = finCount n2 P := by
  have h1 : finCount n1 (fun i => P (e i)) =
            finSum n1 (fun i => finCount n2 (fun j => e i = j ∧ P j)) := by
    unfold finCount
    apply finSum_eq_of_eq
    intro i
    by_cases hp : P (e i)
    · rw [ind_pos hp]
      have heq : finCount n2 (fun j => e i = j ∧ P j) = finCount n2 (fun j => j = e i) :=
        finCount_eq_of_iff (fun j => ⟨fun h => h.1.symm, fun h => ⟨h.symm, h ▸ hp⟩⟩)
      change 1 = finCount n2 (fun j => e i = j ∧ P j)
      rw [heq, finCount_singleton]
    · rw [ind_neg hp]
      change 0 = finCount n2 (fun j => e i = j ∧ P j)
      symm
      exact finCount_zero_of_forall_not (fun j h => hp (h.1 ▸ h.2))
  have h2 : finCount n2 P =
            finSum n2 (fun j => finCount n1 (fun i => e i = j ∧ P j)) := by
    unfold finCount
    apply finSum_eq_of_eq
    intro j
    by_cases hp : P j
    · rw [ind_pos hp]
      have heq : finCount n1 (fun i => e i = j ∧ P j) = finCount n1 (fun i => i = e_inv j) :=
        finCount_eq_of_iff (fun i => ⟨fun h => by rw [← h.1, hl], fun h => ⟨by rw [h, hr], hp⟩⟩)
      change 1 = finCount n1 (fun i => e i = j ∧ P j)
      rw [heq, finCount_singleton]
    · rw [ind_neg hp]
      change 0 = finCount n1 (fun i => e i = j ∧ P j)
      symm
      exact finCount_zero_of_forall_not (fun i h => hp h.2)
  rw [h1, h2]
  unfold finCount
  exact finSum_comm (fun i j => ind (e i = j ∧ P j))

theorem finCount_perm {n : Nat} (e : Fin n → Fin n) (e_inv : Fin n → Fin n)
    (hl : ∀ i, e_inv (e i) = i) (hr : ∀ j, e (e_inv j) = j) (P : Fin n → Prop) :
    finCount n (fun i => P (e i)) = finCount n P :=
  finCount_bijection e e_inv hl hr P

/-! ## Section 2: Simple Graphs, Induced Subgraphs, Joins, and Circular-Arc Models -/

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

/-- Order-preserving injection `Fin n ↪ Fin (n + 1)` skipping `v`. -/
def skipFin {n : Nat} (v : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < v.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem skipFin_injective {n : Nat} (v : Fin (n + 1)) {a b : Fin n}
    (h : skipFin v a = skipFin v b) : a = b := by
  have hv := congrArg Fin.val h
  unfold skipFin at hv
  by_cases ha : a.val < v.val <;> by_cases hb : b.val < v.val <;>
    simp only [ha, hb, ↓reduceIte] at hv <;> exact Fin.ext (by omega)

def deleteVertex {n : Nat} (G : SimpleGraph (n + 1)) (v : Fin (n + 1)) : SimpleGraph n where
  adj a b := G.adj (skipFin v a) (skipFin v b)
  symm _ _ h := G.symm _ _ h
  loopless _ h := G.loopless _ h

structure GraphIso {n1 n2 : Nat} (G : SimpleGraph n1) (H : SimpleGraph n2) where
  toFun : Fin n1 → Fin n2
  invFun : Fin n2 → Fin n1
  left_inv : ∀ u, invFun (toFun u) = u
  right_inv : ∀ v, toFun (invFun v) = v
  map_adj : ∀ u v, G.adj u v ↔ H.adj (toFun u) (toFun v)

/-- Join of a clique `K_m` (vertices `n..n+m-1`) with a graph `H` (vertices `0..n-1`). -/
def joinClique (m : Nat) {n : Nat} (H : SimpleGraph n) : SimpleGraph (n + m) where
  adj u v :=
    if hu : u.val < n then
      if hv : v.val < n then H.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else True
    else
      u ≠ v
  symm u v h := by
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [hu, hv, ↓reduceDIte] at h ⊢
      exact H.symm _ _ h
    · simp only [hu, hv, ↓reduceDIte] at h ⊢
      intro heq; subst heq; exact hv hu
    · simp only [hu, hv, ↓reduceDIte] at h ⊢
    · simp only [hu, hv, ↓reduceDIte] at h ⊢
      exact Ne.symm h
  loopless u h := by
    by_cases hu : u.val < n
    · simp only [hu, ↓reduceDIte] at h
      exact H.loopless _ h
    · simp only [hu, ↓reduceDIte] at h
      exact h rfl

/-- Discrete circular arc on `Z / N Z` (`1 ≤ len ≤ N`, including full-circle arcs). -/
structure Arc (N : Nat) where
  start : Fin N
  len : Nat
  hlen_pos : 1 ≤ len
  hlen_le : len ≤ N

def arcContains (N : Nat) (a : Arc N) (p : Fin N) : Prop :=
  (p.val + N - a.start.val) % N < a.len

def arcIntersects (N : Nat) (a b : Arc N) : Prop :=
  ∃ p : Fin N, arcContains N a p ∧ arcContains N b p

def arcSub (N : Nat) (a b : Arc N) : Prop :=
  ∀ p : Fin N, arcContains N a p → arcContains N b p

def arcProperSub (N : Nat) (a b : Arc N) : Prop :=
  arcSub N a b ∧ ∃ p : Fin N, arcContains N b p ∧ ¬ arcContains N a p

structure CircularArcModel {n : Nat} (G : SimpleGraph n) where
  N : Nat
  hN : 1 ≤ N
  arc : Fin n → Arc N
  adj_iff : ∀ u v : Fin n, u ≠ v → (G.adj u v ↔ arcIntersects N (arc u) (arc v))

def IsQProperModel {n : Nat} {G : SimpleGraph n} (M : CircularArcModel G) (q : Nat) : Prop :=
  ∀ v : Fin n, finCount n (fun u => arcProperSub M.N (M.arc v) (M.arc u)) ≤ q

def IsQProperCA {n : Nat} (G : SimpleGraph n) (q : Nat) : Prop :=
  ∃ M : CircularArcModel G, IsQProperModel M q

def IsMinimalForbiddenQPCA {n : Nat} (G : SimpleGraph (n + 1)) (q : Nat) : Prop :=
  ¬ IsQProperCA G q ∧ ∀ v : Fin (n + 1), IsQProperCA (deleteVertex G v) q

theorem isQProperCA_mono {n : Nat} {G : SimpleGraph n} {q1 q2 : Nat}
    (hq : q1 ≤ q2) (h : IsQProperCA G q1) : IsQProperCA G q2 := by
  rcases h with ⟨M, hM⟩
  exact ⟨M, fun v => Nat.le_trans (hM v) hq⟩

theorem isQProperCA_of_iso {n1 n2 : Nat} {G : SimpleGraph n1} {H : SimpleGraph n2}
    (e : GraphIso G H) {q : Nat}
    (hH : IsQProperCA H q) : IsQProperCA G q := by
  rcases hH with ⟨M, hM⟩
  refine ⟨⟨M.N, M.hN, fun u => M.arc (e.toFun u), ?_⟩, ?_⟩
  · intro u v huv
    have heuv : e.toFun u ≠ e.toFun v := by
      intro h; apply huv; have := congrArg e.invFun h; rwa [e.left_inv, e.left_inv] at this
    rw [e.map_adj u v, M.adj_iff _ _ heuv]
  · intro v
    have hcnt := finCount_bijection e.toFun e.invFun e.left_inv e.right_inv
      (fun u => arcProperSub M.N (M.arc (e.toFun v)) (M.arc u))
    rw [hcnt]
    exact hM (e.toFun v)

theorem isQProperCA_deleteVertex {n : Nat} {G : SimpleGraph (n + 1)} {q : Nat}
    (hG : IsQProperCA G q) (v : Fin (n + 1)) : IsQProperCA (deleteVertex G v) q := by
  rcases hG with ⟨M, hM⟩
  refine ⟨⟨M.N, M.hN, fun u => M.arc (skipFin v u), ?_⟩, ?_⟩
  · intro a b hab
    have hne : skipFin v a ≠ skipFin v b := fun h => hab (skipFin_injective v h)
    exact M.adj_iff _ _ hne
  · intro a
    have hle : finCount n (fun u => arcProperSub M.N (M.arc (skipFin v a)) (M.arc (skipFin v u))) ≤
               finCount (n + 1) (fun u => arcProperSub M.N (M.arc (skipFin v a)) (M.arc u)) := by
      suffices ∀ (k : Nat) (w : Fin (k + 1)) (P : Fin (k + 1) → Prop),
          finCount k (fun u => P (skipFin w u)) ≤ finCount (k + 1) P from
        this n v (fun u => arcProperSub M.N (M.arc (skipFin v a)) (M.arc u))
      intro k
      induction k with
      | zero => intro w P; simp [finCount, finSum]
      | succ k ih =>
        intro w P
        by_cases hw : w.val = k + 1
        · have h1 : ∀ i : Fin (k + 1), skipFin w i = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
            intro i
            unfold skipFin
            have hlt : i.val < w.val := by omega
            simp only [hlt, ↓reduceIte]
          have heq : finCount (k + 1) (fun u => P (skipFin w u)) =
                     finCount (k + 1) (fun u => P ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩) :=
            finCount_eq_of_iff (fun i => by rw [h1 i])
          rw [heq]
          unfold finCount
          simp only [finSum]
          exact Nat.le_add_left _ _
        · let w' : Fin (k + 1) := ⟨w.val, by omega⟩
          have hlast : skipFin w ⟨k, Nat.lt_succ_self k⟩ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
            unfold skipFin
            have hnot : ¬ (k < w.val) := by omega
            simp only [hnot, ↓reduceIte]
          have hprev : ∀ i : Fin k, skipFin w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
              ⟨(skipFin w' i).val, Nat.lt_succ_of_lt (skipFin w' i).isLt⟩ := by
            intro i
            unfold skipFin
            by_cases hi : i.val < w.val
            · have hi' : i.val < w'.val := hi
              simp only [hi, hi', ↓reduceIte]
            · have hi' : ¬ (i.val < w'.val) := hi
              simp only [hi, hi', ↓reduceIte]
          unfold finCount
          simp only [finSum]
          rw [hlast]
          apply Nat.add_le_add_left
          have h2 : finSum k (fun i => ind (P (skipFin w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))) =
                    finCount k (fun i => P ⟨(skipFin w' i).val, Nat.lt_succ_of_lt (skipFin w' i).isLt⟩) := by
            unfold finCount
            apply finSum_eq_of_eq; intro i; rw [hprev i]
          rw [h2]
          exact ih w' (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    exact Nat.le_trans hle (hM (skipFin v a))

/-! ## Section 3: Key Circle Boundary Lemma and Universal Clique-Number Containment Bound -/

theorem arcContains_start {N : Nat} (a : Arc N) : arcContains N a a.start := by
  unfold arcContains
  have h : (a.start.val + N - a.start.val) % N = 0 := by
    have h1 : a.start.val + N - a.start.val = N := by omega
    rw [h1, Nat.mod_self]
  rw [h]
  exact a.hlen_pos

/-- Forward cyclic distance from `a` to `b` modulo `N`. -/
def cycDistFwd (N a b : Nat) : Nat := (b + N - a) % N

theorem cycDistFwd_lt {N a b : Nat} (hN : 1 ≤ N) : cycDistFwd N a b < N :=
  Nat.mod_lt _ (by omega)

theorem cycDistFwd_eq_sub {N a b : Nat} (ha : a < N) (hb : b < N) :
    cycDistFwd N a b = if a ≤ b then b - a else b + N - a := by
  unfold cycDistFwd
  by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]
    have h1 : b + N - a = (b - a) + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [h, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)

/-- Last point of a discrete arc `U` on `Z / N Z`. -/
def arcEnd (N : Nat) (hN : 1 ≤ N) (U : Arc N) : Fin N :=
  ⟨(U.start.val + U.len - 1) % N, Nat.mod_lt _ (by omega)⟩

/--
Key Circle Boundary Lemma:
If `U` is a proper arc (`U.len < N`) and `A` contains a point `p1 ∈ U` and a point `p2 ∉ U`,
then `A` contains either `U.start` or `arcEnd N hN U`.
-/
theorem arc_crosses_boundary {N : Nat} (hN : 1 ≤ N) (U A : Arc N) (hU_lt : U.len < N)
    {p1 p2 : Fin N}
    (hA1 : arcContains N A p1) (hU1 : arcContains N U p1)
    (hA2 : arcContains N A p2) (hU2 : ¬ arcContains N U p2) :
    arcContains N A U.start ∨ arcContains N A (arcEnd N hN U) := by
  -- Shift coordinates by U.start: let d(x) = cycDistFwd N U.start.val x
  -- Then x ∈ U ↔ d(x) < U.len.
  -- In particular d(p1) < U.len ≤ d(p2) < N, d(U.start) = 0, d(arcEnd) = U.len - 1.
  -- For any x, y < N, cycDistFwd N x y = cycDistFwd N (d x) (d y)!
  have hshift : ∀ x y : Fin N,
      cycDistFwd N x.val y.val =
      cycDistFwd N (cycDistFwd N U.start.val x.val) (cycDistFwd N U.start.val y.val) := by
    intro x y
    rw [cycDistFwd_eq_sub x.isLt y.isLt,
        cycDistFwd_eq_sub U.start.isLt x.isLt,
        cycDistFwd_eq_sub U.start.isLt y.isLt,
        cycDistFwd_eq_sub (by split <;> omega) (by split <;> omega)]
    split <;> split <;> split <;> split <;> omega
  -- Define shifted coordinates in [0, N-1]
  let da := cycDistFwd N U.start.val A.start.val
  let d1 := cycDistFwd N U.start.val p1.val
  let d2 := cycDistFwd N U.start.val p2.val
  have hda_lt : da < N := cycDistFwd_lt hN
  have hd1_lt : d1 < U.len := hU1
  have hd2_ge : U.len ≤ d2 := Nat.le_of_not_lt hU2
  have hd2_lt : d2 < N := cycDistFwd_lt hN
  have hA1' : cycDistFwd N da d1 < A.len := by
    change cycDistFwd N A.start.val p1.val < A.len at hA1
    rwa [← hshift A.start p1]
  have hA2' : cycDistFwd N da d2 < A.len := by
    change cycDistFwd N A.start.val p2.val < A.len at hA2
    rwa [← hshift A.start p2]
  have hd_start : cycDistFwd N U.start.val U.start.val = 0 := by
    rw [cycDistFwd_eq_sub U.start.isLt U.start.isLt]; simp
  have hd_end : cycDistFwd N U.start.val (arcEnd N hN U).val = U.len - 1 := by
    unfold cycDistFwd arcEnd
    dsimp only
    have hu := U.start.isLt
    have hl1 := U.hlen_pos
    have h1 : (U.start.val + U.len - 1) % N + N - U.start.val =
              if U.start.val + U.len - 1 < N then (U.len - 1) + N else U.len - 1 := by
      by_cases h : U.start.val + U.len - 1 < N
      · simp only [h, ↓reduceIte, Nat.mod_eq_of_lt h]; omega
      · simp only [h, ↓reduceIte]
        have hmod : (U.start.val + U.len - 1) % N = U.start.val + U.len - 1 - N := by
          calc (U.start.val + U.len - 1) % N
              = ((U.start.val + U.len - 1 - N) + N) % N := by congr 1; omega
            _ = (U.start.val + U.len - 1 - N) % N := Nat.add_mod_right _ _
            _ = U.start.val + U.len - 1 - N := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega
    rw [h1]
    split
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  by_cases hda : da < U.len
  · -- A.start is inside U: A must contain arcEnd U (shifted coord U.len - 1)
    right
    change cycDistFwd N A.start.val (arcEnd N hN U).val < A.len
    rw [hshift A.start (arcEnd N hN U), hd_end]
    rw [cycDistFwd_eq_sub hda_lt (by omega)]
    rw [cycDistFwd_eq_sub hda_lt hd2_lt] at hA2'
    have hle2 : da ≤ d2 := by omega
    have hle1 : da ≤ U.len - 1 := by omega
    simp only [hle2, hle1, ↓reduceIte] at hA2' ⊢
    omega
  · -- A.start is outside U: A must contain U.start (shifted coord 0)
    left
    change cycDistFwd N A.start.val U.start.val < A.len
    rw [hshift A.start U.start, hd_start]
    rw [cycDistFwd_eq_sub hda_lt (by omega)]
    rw [cycDistFwd_eq_sub hda_lt (by omega)] at hA1'
    have hgt1 : ¬ (da ≤ d1) := by omega
    have hgt0 : ¬ (da ≤ 0) := by omega
    simp only [hgt1, hgt0, ↓reduceIte] at hA1' ⊢
    omega

/--
Theorem 1 (Universal Clique-Number Containment Bound):
Let `H` be a simple graph on `n` vertices such that:
- `H` has no universal vertex, and
- every clique in `H` has size at most `ω`.
If `K_m ∨ H` is a `q`-proper circular-arc graph, then `m * (n - 2 * ω) ≤ n * q`.
-/
theorem universal_clique_containment_bound {n m ω q : Nat} (H : SimpleGraph n)
    (hNoUniv : ∀ v : Fin n, ∃ w : Fin n, w ≠ v ∧ ¬ H.adj v w)
    (hClique : ∀ S : Fin n → Prop, (∀ a b, S a → S b → a ≠ b → H.adj a b) → finCount n S ≤ ω)
    (hQPCA : IsQProperCA (joinClique m H) q) :
    m * (n - 2 * ω) ≤ n * q := by
  rcases hQPCA with ⟨M, hM⟩
  -- Embed Fin n and Fin m into Fin (n + m)
  let inH (v : Fin n) : Fin (n + m) := ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n m)⟩
  let inK (u : Fin m) : Fin (n + m) := ⟨n + u.val, Nat.add_lt_add_left u.isLt n⟩
  -- Step 1: Every universal vertex u ∈ K_m properly contains at least n - 2*ω arcs of H.
  have hRow : ∀ u : Fin m,
      n - 2 * ω ≤ finCount n (fun v => arcProperSub M.N (M.arc (inH v)) (M.arc (inK u))) := by
    intro u
    let U := M.arc (inK u)
    -- Helper: if arcSub (inH v) U, then arcProperSub (inH v) U (since H has no universal vertex)
    have hSubToProper : ∀ v : Fin n, arcSub M.N (M.arc (inH v)) U →
        arcProperSub M.N (M.arc (inH v)) U := by
      intro v hsub
      refine ⟨hsub, ?_⟩
      rcases hNoUniv v with ⟨w, hwne, hwnadj⟩
      -- u is adjacent to w, so U intersects arc (inH w) at some point p
      have huw : (joinClique m H).adj (inK u) (inH w) := by
        simp only [joinClique, inK, inH]
        have h1 : ¬ (n + u.val < n) := by omega
        simp only [h1, ↓reduceDIte]
        intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
      have hne_uw : inK u ≠ inH w := by
        intro heq; have hv := congrArg Fin.val heq; simp only [inK, inH] at hv; omega
      have ⟨p, hpU, hpW⟩ := (M.adj_iff (inK u) (inH w) hne_uw).mp huw
      refine ⟨p, hpU, ?_⟩
      intro hpV
      -- Then arc (inH v) and arc (inH w) intersect at p, contradicting ¬ H.adj v w
      have hne_vw : inH v ≠ inH w := by
        intro h; apply hwne; exact Fin.ext (congrArg Fin.val h).symm
      have hadj := (M.adj_iff (inH v) (inH w) hne_vw).mpr ⟨p, hpV, hpW⟩
      simp only [joinClique, inH, v.isLt, w.isLt, ↓reduceDIte] at hadj
      exact hwnadj hadj
    -- Case split on U.len < M.N vs U.len = M.N
    by_cases hU_lt : U.len < M.N
    · let Ss : Fin n → Prop := fun v => arcContains M.N (M.arc (inH v)) U.start
      let Se : Fin n → Prop := fun v => arcContains M.N (M.arc (inH v)) (arcEnd M.N M.hN U)
      -- Both Ss and Se are cliques in H!
      have hSs : finCount n Ss ≤ ω := by
        apply hClique Ss
        intro a b ha hb hab
        have hne : inH a ≠ inH b := by
          intro h; apply hab; exact Fin.ext (congrArg (fun x : Fin (n + m) => x.val) h)
        have hadj := (M.adj_iff (inH a) (inH b) hne).mpr ⟨U.start, ha, hb⟩
        simp only [joinClique, inH, a.isLt, b.isLt, ↓reduceDIte] at hadj
        exact hadj
      have hSe : finCount n Se ≤ ω := by
        apply hClique Se
        intro a b ha hb hab
        have hne : inH a ≠ inH b := by
          intro h; apply hab; exact Fin.ext (congrArg (fun x : Fin (n + m) => x.val) h)
        have hadj := (M.adj_iff (inH a) (inH b) hne).mpr ⟨arcEnd M.N M.hN U, ha, hb⟩
        simp only [joinClique, inH, a.isLt, b.isLt, ↓reduceDIte] at hadj
        exact hadj
      -- Every v with ¬ arcProperSub (inH v) U satisfies Ss v ∨ Se v
      have hNotProp : ∀ v : Fin n, ¬ arcProperSub M.N (M.arc (inH v)) U → Ss v ∨ Se v := by
        intro v hnp
        have hnsub : ¬ arcSub M.N (M.arc (inH v)) U := fun hsub => hnp (hSubToProper v hsub)
        -- There exists p2 ∈ arc (inH v) with p2 ∉ U
        have ⟨p2, hp2A, hp2U⟩ : ∃ p2, arcContains M.N (M.arc (inH v)) p2 ∧ ¬ arcContains M.N U p2 := by
          apply Classical.byContradiction
          intro h
          apply hnsub
          intro p hpA
          apply Classical.byContradiction
          intro hpU
          exact h ⟨p, hpA, hpU⟩
        -- u is adjacent to v, so there exists p1 ∈ arc (inH v) ∩ U
        have huv : (joinClique m H).adj (inK u) (inH v) := by
          simp only [joinClique, inK, inH]
          have h1 : ¬ (n + u.val < n) := by omega
          simp only [h1, ↓reduceDIte]
          intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
        have hne_uv : inK u ≠ inH v := by
          intro heq; have hv := congrArg Fin.val heq; simp only [inK, inH] at hv; omega
        have ⟨p1, hp1U, hp1A⟩ := (M.adj_iff (inK u) (inH v) hne_uv).mp huv
        exact arc_crosses_boundary M.hN U (M.arc (inH v)) hU_lt hp1A hp1U hp2A hp2U
      have hcnt1 := finCount_mono hNotProp
      have hcnt2 := finCount_union_le Ss Se
      have hcompl := finCount_compl (fun v => arcProperSub M.N (M.arc (inH v)) U)
      change n - 2 * ω ≤ finCount n (fun v => arcProperSub M.N (M.arc (inH v)) U)
      omega
    · -- U.len = M.N: U contains every point, so every arc of H is properly contained in U
      have hU_eq : U.len = M.N := Nat.le_antisymm U.hlen_le (Nat.le_of_not_lt hU_lt)
      have hall : ∀ v : Fin n, arcProperSub M.N (M.arc (inH v)) U := by
        intro v
        apply hSubToProper v
        intro p _
        unfold arcContains
        rw [hU_eq]
        exact Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_one) M.hN)
      have hcnt : finCount n (fun v => arcProperSub M.N (M.arc (inH v)) U) = n := by
        have hcompl := finCount_compl (fun v => arcProperSub M.N (M.arc (inH v)) U)
        have hz : finCount n (fun v => ¬ arcProperSub M.N (M.arc (inH v)) U) = 0 :=
          finCount_zero_of_forall_not (fun v h => h (hall v))
        omega
      change n - 2 * ω ≤ finCount n (fun v => arcProperSub M.N (M.arc (inH v)) U)
      omega
  -- Step 2: Double counting over (u, v) ∈ Fin m × Fin n
  have hLHS : m * (n - 2 * ω) ≤
      finSum m (fun u => finCount n (fun v => arcProperSub M.N (M.arc (inH v)) (M.arc (inK u)))) := by
    rw [← finSum_const]
    exact finSum_mono hRow
  have hComm :
      finSum m (fun u => finCount n (fun v => arcProperSub M.N (M.arc (inH v)) (M.arc (inK u)))) =
      finSum n (fun v => finCount m (fun u => arcProperSub M.N (M.arc (inH v)) (M.arc (inK u)))) :=
    finSum_comm (fun u v => if arcProperSub M.N (M.arc (inH v)) (M.arc (inK u)) then 1 else 0)
  have hRHS :
      finSum n (fun v => finCount m (fun u => arcProperSub M.N (M.arc (inH v)) (M.arc (inK u)))) ≤
      n * q := by
    rw [← finSum_const]
    apply finSum_mono
    intro v
    exact Nat.le_trans
      (finCount_add_le_of_finCount (fun w => arcProperSub M.N (M.arc (inH v)) (M.arc w)))
      (hM (inH v))
  rw [hComm] at hLHS
  exact Nat.le_trans hLHS hRHS

/-! ## Section 4: Cycle Powers `C_k^t` and Exact `q`-PCA Characterization of `K_m ∨ C_k^t` -/

/-- Cyclic distance between two vertices on `C_k`. -/
def cyclicDist (k : Nat) (u v : Fin k) : Nat :=
  min ((v.val + k - u.val) % k) ((u.val + k - v.val) % k)

theorem cyclicDist_symm (k : Nat) (u v : Fin k) : cyclicDist k u v = cyclicDist k v u := by
  unfold cyclicDist
  exact Nat.min_comm _ _

/-- The `t`-th power of the `k`-cycle, `C_k^t`. For `t = 0`, `C_k^0 = k K_1` (empty graph). -/
def cyclePower (k t : Nat) : SimpleGraph k where
  adj u v := u ≠ v ∧ cyclicDist k u v ≤ t
  symm u v h := ⟨h.1.symm, by rw [cyclicDist_symm]; exact h.2⟩
  loopless u h := h.1 rfl

/-- The `t`-th power of the `p`-path, `P_p^t`. -/
def pathPower (p t : Nat) : SimpleGraph p where
  adj u v := u ≠ v ∧ (u.val ≤ v.val → v.val - u.val ≤ t) ∧ (v.val ≤ u.val → u.val - v.val ≤ t)
  symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless _ h := h.1 rfl

/-- Complete split graph `K_m ∨ r K_1`. -/
def completeSplit (m r : Nat) : SimpleGraph (r + m) :=
  joinClique m (cyclePower r 0)

theorem cyclePower_no_universal {k t : Nat} (hk : 2 * t + 3 ≤ k) :
    ∀ v : Fin k, ∃ w : Fin k, w ≠ v ∧ ¬ (cyclePower k t).adj v w := by
  intro v
  let w : Fin k := ⟨(v.val + t + 1) % k, Nat.mod_lt _ (by omega)⟩
  refine ⟨w, ?_, ?_⟩
  · intro heq
    have hv := congrArg Fin.val heq
    dsimp only [w] at hv
    have h1 : cycDistFwd k v.val ((v.val + t + 1) % k) = t + 1 := by
      unfold cycDistFwd
      by_cases hlt : v.val + t + 1 < k
      · rw [Nat.mod_eq_of_lt hlt]
        have h2 : v.val + t + 1 + k - v.val = (t + 1) + k := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hmod : (v.val + t + 1) % k = v.val + t + 1 - k := by
          calc (v.val + t + 1) % k
              = ((v.val + t + 1 - k) + k) % k := by congr 1; omega
            _ = (v.val + t + 1 - k) % k := Nat.add_mod_right _ _
            _ = v.val + t + 1 - k := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have h2 : v.val + t + 1 - k + k - v.val = t + 1 := by omega
        rw [h2, Nat.mod_eq_of_lt (by omega)]
    rw [hv] at h1
    unfold cycDistFwd at h1
    have h0 : (v.val + k - v.val) % k = 0 := by
      have : v.val + k - v.val = k := by omega
      rw [this, Nat.mod_self]
    omega
  · intro ⟨_, hdist⟩
    unfold cyclicDist at hdist
    have hfwd : (w.val + k - v.val) % k = t + 1 := by
      dsimp only [w]
      by_cases hlt : v.val + t + 1 < k
      · rw [Nat.mod_eq_of_lt hlt]
        have h2 : v.val + t + 1 + k - v.val = (t + 1) + k := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hmod : (v.val + t + 1) % k = v.val + t + 1 - k := by
          calc (v.val + t + 1) % k
              = ((v.val + t + 1 - k) + k) % k := by congr 1; omega
            _ = (v.val + t + 1 - k) % k := Nat.add_mod_right _ _
            _ = v.val + t + 1 - k := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have h2 : v.val + t + 1 - k + k - v.val = t + 1 := by omega
        rw [h2, Nat.mod_eq_of_lt (by omega)]
    have hbwd : (v.val + k - w.val) % k = k - (t + 1) := by
      dsimp only [w]
      by_cases hlt : v.val + t + 1 < k
      · rw [Nat.mod_eq_of_lt hlt]
        have h2 : v.val + k - (v.val + t + 1) = k - (t + 1) := by omega
        rw [h2, Nat.mod_eq_of_lt (by omega)]
      · have hmod : (v.val + t + 1) % k = v.val + t + 1 - k := by
          calc (v.val + t + 1) % k
              = ((v.val + t + 1 - k) + k) % k := by congr 1; omega
            _ = (v.val + t + 1 - k) % k := Nat.add_mod_right _ _
            _ = v.val + t + 1 - k := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have h2 : v.val + k - (v.val + t + 1 - k) = (k - (t + 1)) + k := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hfwd, hbwd] at hdist
    omega

/-- Helper: cyclic distance between `a` and `(a + t + 1) % k` is `t + 1` when `k ≥ 2*t + 3`. -/
theorem cyclicDist_add_succ {k t : Nat} (hk : 2 * t + 3 ≤ k) (a : Fin k) :
    ¬ (cyclePower k t).adj a ⟨(a.val + t + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  intro ⟨_, hdist⟩
  unfold cyclicDist at hdist
  have hfwd : ((a.val + t + 1) % k + k - a.val) % k = t + 1 := by
    by_cases hlt : a.val + t + 1 < k
    · rw [Nat.mod_eq_of_lt hlt]
      have h2 : a.val + t + 1 + k - a.val = (t + 1) + k := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hmod : (a.val + t + 1) % k = a.val + t + 1 - k := by
        calc (a.val + t + 1) % k
            = ((a.val + t + 1 - k) + k) % k := by congr 1; omega
          _ = (a.val + t + 1 - k) % k := Nat.add_mod_right _ _
          _ = a.val + t + 1 - k := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have h2 : a.val + t + 1 - k + k - a.val = t + 1 := by omega
      rw [h2, Nat.mod_eq_of_lt (by omega)]
  have hbwd : (a.val + k - (a.val + t + 1) % k) % k = k - (t + 1) := by
    by_cases hlt : a.val + t + 1 < k
    · rw [Nat.mod_eq_of_lt hlt]
      have h2 : a.val + k - (a.val + t + 1) = k - (t + 1) := by omega
      rw [h2, Nat.mod_eq_of_lt (by omega)]
    · have hmod : (a.val + t + 1) % k = a.val + t + 1 - k := by
        calc (a.val + t + 1) % k
            = ((a.val + t + 1 - k) + k) % k := by congr 1; omega
          _ = (a.val + t + 1 - k) % k := Nat.add_mod_right _ _
          _ = a.val + t + 1 - k := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have h2 : a.val + k - (a.val + t + 1 - k) = (k - (t + 1)) + k := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hfwd, hbwd] at hdist
  omega

/--
Every clique in `C_k^t` (for `k ≥ 2*t + 3`) has size at most `t + 1`.
Proof: if `S` is non-empty, fix `v₀ ∈ S`. Shift coordinates by `v₀`: every `w ∈ S` lies
in `v₀ + {-t, ..., t} (mod k)`. Partition the `2t` non-zero offsets into `t` antipodal pairs
`{-j, t + 1 - j}` (`1 ≤ j ≤ t`). Each pair has cyclic distance `t + 1 > t`, so at most
one element of each pair can lie in `S`. Hence `|S| ≤ 1 + t`.
-/
theorem cyclePower_clique_bound {k t : Nat} (hk : 2 * t + 3 ≤ k)
    (S : Fin k → Prop) (hS : ∀ a b, S a → S b → a ≠ b → (cyclePower k t).adj a b) :
    finCount k S ≤ t + 1 := by
  by_cases hempty : ∀ v : Fin k, ¬ S v
  · rw [finCount_zero_of_forall_not hempty]; exact Nat.zero_le _
  · have ⟨v0, hv0⟩ : ∃ v0 : Fin k, S v0 := by
      apply Classical.byContradiction
      intro h; exact hempty (fun v hv => h ⟨v, hv⟩)
    -- Shift S by v0: S'(x) := S ((v0 + x) % k)
    let rot (x : Fin k) : Fin k := ⟨(v0.val + x.val) % k, Nat.mod_lt _ (by omega)⟩
    let rotInv (y : Fin k) : Fin k := ⟨(y.val + k - v0.val) % k, Nat.mod_lt _ (by omega)⟩
    have hrot_l : ∀ x : Fin k, rotInv (rot x) = x := by
      intro x; apply Fin.ext; dsimp only [rot, rotInv]
      by_cases hlt : v0.val + x.val < k
      · rw [Nat.mod_eq_of_lt hlt]
        have h1 : v0.val + x.val + k - v0.val = x.val + k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      · have hmod : (v0.val + x.val) % k = v0.val + x.val - k := by
          calc (v0.val + x.val) % k = ((v0.val + x.val - k) + k) % k := by congr 1; omega
            _ = (v0.val + x.val - k) % k := Nat.add_mod_right _ _
            _ = v0.val + x.val - k := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have h1 : v0.val + x.val - k + k - v0.val = x.val := by omega
        rw [h1, Nat.mod_eq_of_lt x.isLt]
    have hrot_r : ∀ y : Fin k, rot (rotInv y) = y := by
      intro y; apply Fin.ext; dsimp only [rot, rotInv]
      by_cases hle : v0.val ≤ y.val
      · have hmod : (y.val + k - v0.val) % k = y.val - v0.val := by
          calc (y.val + k - v0.val) % k = ((y.val - v0.val) + k) % k := by congr 1; omega
            _ = (y.val - v0.val) % k := Nat.add_mod_right _ _
            _ = y.val - v0.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have h1 : v0.val + (y.val - v0.val) = y.val := by omega
        rw [h1, Nat.mod_eq_of_lt y.isLt]
      · have hmod : (y.val + k - v0.val) % k = y.val + k - v0.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have h1 : v0.val + (y.val + k - v0.val) = y.val + k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
    rw [← finCount_perm rot rotInv hrot_l hrot_r S]
    let S' : Fin k → Prop := fun x => S (rot x)
    -- Every x with S' x has x.val ≤ t ∨ k - t ≤ x.val
    have hwin : ∀ x : Fin k, S' x → x.val ≤ t ∨ k - t ≤ x.val := by
      intro x hx
      by_cases hx0 : x.val = 0
      · left; omega
      · have hne : v0 ≠ rot x := by
          intro h
          have := congrArg rotInv h
          rw [hrot_l] at this
          have h0 : (rotInv v0).val = 0 := by
            dsimp only [rotInv]
            have : v0.val + k - v0.val = k := by omega
            rw [this, Nat.mod_self]
          exact hx0 (by rw [← congrArg Fin.val this, h0])
        have hadj := hS v0 (rot x) hv0 hx hne
        have hdist := hadj.2
        unfold cyclicDist at hdist
        have h1 : ((rot x).val + k - v0.val) % k = x.val := by
          have := congrArg Fin.val (hrot_l x)
          exact this
        have h2 : (v0.val + k - (rot x).val) % k = k - x.val := by
          dsimp only [rot]
          by_cases hlt : v0.val + x.val < k
          · rw [Nat.mod_eq_of_lt hlt]
            have h3 : v0.val + k - (v0.val + x.val) = k - x.val := by omega
            rw [h3, Nat.mod_eq_of_lt (by omega)]
          · have hmod : (v0.val + x.val) % k = v0.val + x.val - k := by
              calc (v0.val + x.val) % k = ((v0.val + x.val - k) + k) % k := by congr 1; omega
                _ = (v0.val + x.val - k) % k := Nat.add_mod_right _ _
                _ = v0.val + x.val - k := Nat.mod_eq_of_lt (by omega)
            rw [hmod]
            have h3 : v0.val + k - (v0.val + x.val - k) = (k - x.val) + k := by omega
            rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hdist
        omega
    -- For each j ∈ {0..t-1}, S' ⟨j+1, _⟩ and S' ⟨k - t + j, _⟩ cannot both hold!
    -- (Because (k - t + j) + (t + 1) ≡ j + 1 (mod k)!)
    have hpair : ∀ j : Fin t,
        ind (S' ⟨j.val + 1, by omega⟩) + ind (S' ⟨k - t + j.val, by omega⟩) ≤ 1 := by
      intro j
      by_cases h1 : S' ⟨j.val + 1, by omega⟩
      · by_cases h2 : S' ⟨k - t + j.val, by omega⟩
        · exfalso
          let a : Fin k := rot ⟨k - t + j.val, by omega⟩
          let b : Fin k := rot ⟨j.val + 1, by omega⟩
          have hb_eq : b = ⟨(a.val + t + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext
            dsimp only [a, b, rot]
            have hmod : (v0.val + (k - t + j.val)) % k + t + 1 =
                        ((v0.val + (k - t + j.val)) % k + (t + 1)) := by omega
            rw [hmod, Nat.mod_add_mod]
            have hsum : v0.val + (k - t + j.val) + (t + 1) = (v0.val + (j.val + 1)) + k := by omega
            rw [hsum, Nat.add_mod_right]
          have hne : a ≠ b := by
            intro h
            dsimp only [a, b] at h
            have hinv := congrArg rotInv h
            rw [hrot_l, hrot_l] at hinv
            have hv := congrArg Fin.val hinv
            dsimp only at hv
            omega
          have hadj := hS a b h2 h1 hne
          rw [hb_eq] at hadj
          exact cyclicDist_add_succ hk a hadj
        · rw [ind_pos h1, ind_neg h2]; exact Nat.le_refl 1
      · rw [ind_neg h1]
        by_cases h2 : S' ⟨k - t + j.val, by omega⟩
        · rw [ind_pos h2]; exact Nat.le_refl 1
        · rw [ind_neg h2]; exact Nat.zero_le 1
    -- Split finCount k S' into: {0}, {1..t}, {t+1..k-t-1} (all false), {k-t..k-1}
    have hdecomp : finCount k S' ≤
        1 + finSum t (fun j : Fin t => ind (S' ⟨j.val + 1, by omega⟩) + ind (S' ⟨k - t + j.val, by omega⟩)) := by
      have hcast : ∀ (m : Nat) (h : m = k),
          finSum k (fun i => ind (S' i)) = finSum m (fun i => ind (S' ⟨i.val, h ▸ i.isLt⟩)) := by
        intro m h; subst h; rfl
      have hsplit : ∀ (a b : Nat) (hab : a + b ≤ k),
          finSum (a + b) (fun i : Fin (a + b) => ind (S' ⟨i.val, by omega⟩)) =
          finSum a (fun i : Fin a => ind (S' ⟨i.val, by omega⟩)) +
          finSum b (fun j : Fin b => ind (S' ⟨a + j.val, by omega⟩)) := by
        intro a b hab
        exact finSum_split (fun i : Fin (a + b) => ind (S' ⟨i.val, by omega⟩))
      have h1 : finCount k S' =
          finSum ((1 + t) + (k - 2 * t - 1) + t) (fun i => ind (S' ⟨i.val, by omega⟩)) := by
        unfold finCount
        exact hcast ((1 + t) + (k - 2 * t - 1) + t) (by omega)
      rw [h1]
      rw [hsplit ((1 + t) + (k - 2 * t - 1)) t (by omega)]
      rw [hsplit (1 + t) (k - 2 * t - 1) (by omega)]
      rw [hsplit 1 t (by omega)]
      have hmid : finSum (k - 2 * t - 1) (fun j : Fin (k - 2 * t - 1) =>
          ind (S' ⟨1 + t + j.val, by omega⟩)) = 0 := by
        apply finCount_zero_of_forall_not
        intro j hs
        have hw := hwin ⟨1 + t + j.val, by omega⟩ hs
        dsimp only at hw
        omega
      have hfirst : finSum 1 (fun i : Fin 1 => ind (S' ⟨i.val, by omega⟩)) ≤ 1 :=
        finCount_le_card (fun i : Fin 1 => S' ⟨i.val, by omega⟩)
      have hsec : finSum t (fun j : Fin t => ind (S' ⟨1 + j.val, by omega⟩)) =
                  finSum t (fun j : Fin t => ind (S' ⟨j.val + 1, by omega⟩)) := by
        apply finSum_eq_of_eq; intro j
        apply congrArg ind; apply congrArg S'; exact Fin.ext (show 1 + j.val = j.val + 1 by omega)
      have hfour : finSum t (fun j : Fin t => ind (S' ⟨(1 + t) + (k - 2 * t - 1) + j.val, by omega⟩)) =
                   finSum t (fun j : Fin t => ind (S' ⟨k - t + j.val, by omega⟩)) := by
        apply finSum_eq_of_eq; intro j
        apply congrArg ind; apply congrArg S'
        exact Fin.ext (show (1 + t) + (k - 2 * t - 1) + j.val = k - t + j.val by omega)
      rw [hmid, hsec, hfour, finSum_add]
      omega
    have hsum_le : finSum t (fun j : Fin t => ind (S' ⟨j.val + 1, by omega⟩) + ind (S' ⟨k - t + j.val, by omega⟩)) ≤ t := by
      calc finSum t (fun j : Fin t => ind (S' ⟨j.val + 1, by omega⟩) + ind (S' ⟨k - t + j.val, by omega⟩))
          ≤ finSum t (fun _ => 1) := finSum_mono hpair
        _ = t * 1 := finSum_const t 1
        _ = t := Nat.mul_one t
    change finCount k S' ≤ t + 1
    omega

/--
Explicit `q`-proper circular-arc model of `K_m ∨ C_k^t` whenever `k ≥ 2*t + 3` and `m * (k - 2*t - 2) ≤ k * q`.
Works for all `m ≥ 0` (including `m = 0`, where `K_0 ∨ C_k^t = C_k^t`).
-/
theorem joinClique_cyclePower_qpca_of_le {t k m q : Nat}
    (hk : 2 * t + 3 ≤ k) (hle : m * (k - 2 * t - 2) ≤ k * q) :
    IsQProperCA (joinClique m (cyclePower k t)) q := by
  let B : Nat := m + 2
  let N : Nat := k * B
  have hB : 2 ≤ B := by omega
  have hN : 1 ≤ N := by
    have : 1 * 2 ≤ k * B := Nat.mul_le_mul (by omega) hB
    omega
  -- Block assignment for universal vertex u ∈ Fin m: blk u = (u * k) / m ∈ [0, k-1]
  let blk (u : Fin m) : Nat := (u.val * k) / m
  have hblk_lt : ∀ u : Fin m, blk u < k := by
    intro u
    dsimp only [blk]
    exact Nat.div_lt_of_lt_mul (by
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
      have : u.val * k < m * k := Nat.mul_lt_mul_of_pos_right u.isLt (by omega)
      omega)
  -- Define the arc for each vertex w ∈ Fin (k + m)
  let mkArc (w : Fin (k + m)) : Arc N :=
    if hw : w.val < k then
      ⟨⟨w.val * B, Nat.mul_lt_mul_of_pos_right hw (by omega)⟩,
       (t + 1) * B - 1,
       by have : 1 * 2 ≤ (t + 1) * B := Nat.mul_le_mul (by omega) hB; omega,
       by have : (t + 1) * B ≤ k * B := Nat.mul_le_mul_right B (by omega); omega⟩
    else
      let u : Fin m := ⟨w.val - k, by omega⟩
      let i : Nat := blk u
      let startVal : Nat := (((i + k - 1) % k) * B + (u.val + 1)) % N
      ⟨⟨startVal, Nat.mod_lt _ (by omega)⟩,
       (k - t - 1) * B,
       by have : 1 * 2 ≤ (k - t - 1) * B := Nat.mul_le_mul (by omega) hB; omega,
       by have : (k - t - 1) * B ≤ k * B := Nat.mul_le_mul_right B (by omega); omega⟩
  -- Helper: modular arithmetic for block coordinates
  have hB_pos : 0 < B := by omega
  -- Helper: point p = (q_p * B + r_p) is in cycle arc A_j iff cycDistFwd k j q_p ≤ t (and if = t, r_p ≤ B - 2)
  have hArc_C : ∀ (j : Fin k) (p : Fin N),
      arcContains N (mkArc ⟨j.val, by omega⟩) p ↔
      (p.val + N - j.val * B) % N < (t + 1) * B - 1 := by
    intro j p
    unfold arcContains
    simp only [mkArc, j.isLt, ↓reduceDIte]
  -- Helper: for any universal vertex u, startVal < N without mod!
  have hStart_lt : ∀ u : Fin m, ((blk u + k - 1) % k) * B + (u.val + 1) < N := by
    intro u
    have hmod : (blk u + k - 1) % k < k := Nat.mod_lt _ (by omega)
    have h1 : ((blk u + k - 1) % k) * B + B ≤ k * B := by
      have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hmod)
      rw [Nat.succ_mul] at this
      exact this
    have hu : u.val + 1 < B := by omega
    omega
  have hArc_U : ∀ (u : Fin m) (p : Fin N),
      arcContains N (mkArc ⟨k + u.val, by omega⟩) p ↔
      (p.val + N - (((blk u + k - 1) % k) * B + (u.val + 1))) % N < (k - t - 1) * B := by
    intro u p
    unfold arcContains
    have hnot : ¬ (k + u.val < k) := by omega
    simp only [mkArc, hnot, ↓reduceDIte]
    have hsub : k + u.val - k = u.val := by omega
    have hu_eq : (⟨k + u.val - k, by omega⟩ : Fin m) = u := Fin.ext hsub
    rw [hu_eq, hsub, Nat.mod_eq_of_lt (hStart_lt u)]
  -- Helper: two cycle arcs A_a and A_b intersect iff cyclicDist k a b ≤ t
  have hCC_inter : ∀ a b : Fin k, a ≠ b →
      ((cyclePower k t).adj a b ↔
       arcIntersects N (mkArc ⟨a.val, by omega⟩) (mkArc ⟨b.val, by omega⟩)) := by
    intro a b hab
    constructor
    · intro ⟨_, hdist⟩
      unfold cyclicDist at hdist
      by_cases hdir : (b.val + k - a.val) % k ≤ t
      · -- Point p = b.val * B is in both A_a and A_b!
        let p : Fin N := ⟨b.val * B, Nat.mul_lt_mul_of_pos_right b.isLt hB_pos⟩
        refine ⟨p, ?_, ?_⟩
        · rw [hArc_C]
          have hmul : (b.val * B + k * B - a.val * B) % (k * B) = ((b.val + k - a.val) % k) * B := by
            by_cases hle : a.val ≤ b.val
            · have h1 : b.val * B + k * B - a.val * B = (b.val - a.val) * B + k * B := by
                rw [← Nat.add_mul, ← Nat.sub_mul, ← Nat.add_mul]; congr 1; omega
              have h2 : (b.val + k - a.val) % k = b.val - a.val := by
                have : b.val + k - a.val = (b.val - a.val) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hB_pos), h2]
            · have h1 : b.val * B + k * B - a.val * B = (b.val + k - a.val) * B := by
                rw [← Nat.add_mul, ← Nat.sub_mul]
              have h2 : (b.val + k - a.val) % k = b.val + k - a.val := Nat.mod_eq_of_lt (by omega)
              rw [h1, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hB_pos), h2]
          change (b.val * B + k * B - a.val * B) % (k * B) < (t + 1) * B - 1
          rw [hmul]
          have hle1 : ((b.val + k - a.val) % k) * B ≤ t * B := Nat.mul_le_mul_right B hdir
          rw [Nat.succ_mul]
          omega
        · rw [hArc_C]
          have h0 : (b.val * B + N - b.val * B) % N = 0 := by
            have : b.val * B + N - b.val * B = N := by omega
            rw [this, Nat.mod_self]
          rw [h0]
          have : 1 * 2 ≤ (t + 1) * B := Nat.mul_le_mul (by omega) hB
          omega
      · -- Reverse direction: (a.val + k - b.val) % k ≤ t; point p = a.val * B is in both!
        have hrev : (a.val + k - b.val) % k ≤ t := by omega
        let p : Fin N := ⟨a.val * B, Nat.mul_lt_mul_of_pos_right a.isLt hB_pos⟩
        refine ⟨p, ?_, ?_⟩
        · rw [hArc_C]
          have h0 : (a.val * B + N - a.val * B) % N = 0 := by
            have : a.val * B + N - a.val * B = N := by omega
            rw [this, Nat.mod_self]
          rw [h0]
          have : 1 * 2 ≤ (t + 1) * B := Nat.mul_le_mul (by omega) hB
          omega
        · rw [hArc_C]
          have hmul : (a.val * B + k * B - b.val * B) % (k * B) = ((a.val + k - b.val) % k) * B := by
            by_cases hle : b.val ≤ a.val
            · have h1 : a.val * B + k * B - b.val * B = (a.val - b.val) * B + k * B := by
                rw [← Nat.add_mul, ← Nat.sub_mul, ← Nat.add_mul]; congr 1; omega
              have h2 : (a.val + k - b.val) % k = a.val - b.val := by
                have : a.val + k - b.val = (a.val - b.val) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hB_pos), h2]
            · have h1 : a.val * B + k * B - b.val * B = (a.val + k - b.val) * B := by
                rw [← Nat.add_mul, ← Nat.sub_mul]
              have h2 : (a.val + k - b.val) % k = a.val + k - b.val := Nat.mod_eq_of_lt (by omega)
              rw [h1, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hB_pos), h2]
          change (a.val * B + k * B - b.val * B) % (k * B) < (t + 1) * B - 1
          rw [hmul]
          have hle1 : ((a.val + k - b.val) % k) * B ≤ t * B := Nat.mul_le_mul_right B hrev
          rw [Nat.succ_mul]
          omega
    · rintro ⟨p, hpa, hpb⟩
      rw [hArc_C] at hpa hpb
      refine ⟨hab, ?_⟩
      -- If cyclicDist k a b ≥ t + 1, then (b - a) mod k ≥ t + 1 and (a - b) mod k ≥ t + 1,
      -- so forward distances from a*B to p and from b*B to p cannot both be < (t+1)*B - 1.
      unfold cyclicDist
      apply Classical.byContradiction
      intro hgt
      have hd1 : t + 1 ≤ (b.val + k - a.val) % k := by omega
      have hd2 : t + 1 ≤ (a.val + k - b.val) % k := by omega
      -- Express (p + N - a*B) % N and (p + N - b*B) % N via cycDistFwd_eq_sub
      have haB : a.val * B < N := Nat.mul_lt_mul_of_pos_right a.isLt hB_pos
      have hbB : b.val * B < N := Nat.mul_lt_mul_of_pos_right b.isLt hB_pos
      have hpa' := hpa
      have hpb' := hpb
      change cycDistFwd N (a.val * B) p.val < (t + 1) * B - 1 at hpa'
      change cycDistFwd N (b.val * B) p.val < (t + 1) * B - 1 at hpb'
      rw [cycDistFwd_eq_sub haB p.isLt] at hpa'
      rw [cycDistFwd_eq_sub hbB p.isLt] at hpb'
      -- Also bound |a.val - b.val| * B using hd1, hd2
      by_cases hab_le : a.val ≤ b.val
      · have h1 : (b.val + k - a.val) % k = b.val - a.val := by
          have : b.val + k - a.val = (b.val - a.val) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (a.val + k - b.val) % k = a.val + k - b.val := by
          have hlt : a.val < b.val := Nat.lt_of_le_of_ne hab_le (fun h => hab (Fin.ext h))
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1] at hd1; rw [h2] at hd2
        have hgap1 : (t + 1) * B ≤ (b.val - a.val) * B := Nat.mul_le_mul_right B hd1
        have hgap2 : (t + 1) * B ≤ (a.val + k - b.val) * B := Nat.mul_le_mul_right B hd2
        rw [Nat.sub_mul] at hgap1
        rw [Nat.sub_mul, Nat.add_mul a.val k B] at hgap2
        have hpa'' : (if a.val * B ≤ p.val then p.val - a.val * B else p.val + k * B - a.val * B) < (t + 1) * B - 1 := hpa'
        have hpb'' : (if b.val * B ≤ p.val then p.val - b.val * B else p.val + k * B - b.val * B) < (t + 1) * B - 1 := hpb'
        split at hpa'' <;> split at hpb'' <;> omega
      · have h1 : (a.val + k - b.val) % k = a.val - b.val := by
          have : a.val + k - b.val = (a.val - b.val) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (b.val + k - a.val) % k = b.val + k - a.val := Nat.mod_eq_of_lt (by omega)
        rw [h2] at hd1; rw [h1] at hd2
        have hgap1 : (t + 1) * B ≤ (b.val + k - a.val) * B := Nat.mul_le_mul_right B hd1
        have hgap2 : (t + 1) * B ≤ (a.val - b.val) * B := Nat.mul_le_mul_right B hd2
        rw [Nat.sub_mul, Nat.add_mul b.val k B] at hgap1
        rw [Nat.sub_mul] at hgap2
        have hpa'' : (if a.val * B ≤ p.val then p.val - a.val * B else p.val + k * B - a.val * B) < (t + 1) * B - 1 := hpa'
        have hpb'' : (if b.val * B ≤ p.val then p.val - b.val * B else p.val + k * B - b.val * B) < (t + 1) * B - 1 := hpb'
        split at hpa'' <;> split at hpb'' <;> omega
  -- Helper: any two arcs of length L1, L2 with L1 + L2 > N must intersect!
  have hLongInter : ∀ (A1 A2 : Arc N), N < A1.len + A2.len → arcIntersects N A1 A2 := by
    intro A1 A2 hsum
    -- Either A1.start ∈ A2 or A2.start ∈ A1!
    by_cases h1 : arcContains N A2 A1.start
    · exact ⟨A1.start, arcContains_start A1, h1⟩
    · refine ⟨A2.start, ?_, arcContains_start A2⟩
      unfold arcContains at h1 ⊢
      change ¬ cycDistFwd N A2.start.val A1.start.val < A2.len at h1
      change cycDistFwd N A1.start.val A2.start.val < A1.len
      rw [cycDistFwd_eq_sub A2.start.isLt A1.start.isLt] at h1
      rw [cycDistFwd_eq_sub A1.start.isLt A2.start.isLt]
      by_cases heq : A1.start.val = A2.start.val
      · simp [heq]; exact A1.hlen_pos
      · split at h1 <;> split <;> omega
  -- Helper: every universal arc U_u intersects every cycle arc A_j!
  -- Because len(U_u) + len(A_j) = (k - t - 1)*B + (t + 1)*B - 1 = k*B - 1 = N - 1!
  -- Wait: sum is N - 1, NOT N + 1, so we check directly!
  have hUC_inter : ∀ (u : Fin m) (j : Fin k),
      arcIntersects N (mkArc ⟨k + u.val, by omega⟩) (mkArc ⟨j.val, by omega⟩) := by
    intro u j
    -- Check if A_j.start = j*B is in U_u; if not, then U_u.start is in A_j!
    let U := mkArc ⟨k + u.val, by omega⟩
    let A := mkArc ⟨j.val, by omega⟩
    by_cases h1 : arcContains N U A.start
    · exact ⟨A.start, h1, arcContains_start A⟩
    · refine ⟨U.start, arcContains_start U, ?_⟩
      -- Since A.start ∉ U, cycDistFwd N U.start A.start ≥ (k - t - 1)*B.
      -- Can it equal (k - t - 1)*B?
      -- U.start = r*B + (u+1) where 1 ≤ u+1 ≤ m = B - 2, while A.start = j*B!
      -- So (A.start - U.start) mod B = B - (u+1) ≠ 0, hence cycDistFwd N U.start A.start ≠ (k - t - 1)*B!
      -- Therefore cycDistFwd N U.start A.start ≥ (k - t - 1)*B + 1,
      -- which forces cycDistFwd N A.start U.start = N - cycDistFwd N U.start A.start ≤ (t + 1)*B - 1!
      -- Wait: can it EQUAL (t + 1)*B - 1? That would mean cycDistFwd N U.start A.start = (k - t - 1)*B + 1,
      -- i.e. (A.start - U.start) mod B = 1, i.e. u + 1 = B - 1 = m + 1, IMPOSSIBLE since u + 1 ≤ m!!
      -- Hence cycDistFwd N U.start A.start ≥ (k - t - 1)*B + 2, so cycDistFwd N A.start U.start ≤ (t + 1)*B - 2 < (t + 1)*B - 1!!
      have hU_start : U.start.val = ((blk u + k - 1) % k) * B + (u.val + 1) := by
        dsimp only [U, mkArc]
        have hnot : ¬ (k + u.val < k) := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub : k + u.val - k = u.val := by omega
        have hu_eq : (⟨k + u.val - k, by omega⟩ : Fin m) = u := Fin.ext hsub
        rw [hu_eq, hsub]
        exact Nat.mod_eq_of_lt (hStart_lt u)
      have hA_start : A.start.val = j.val * B := by
        dsimp only [A, mkArc]; simp only [j.isLt, ↓reduceDIte]
      have hU_len : U.len = (k - t - 1) * B := by
        dsimp only [U, mkArc]
        have hnot : ¬ (k + u.val < k) := by omega
        simp only [hnot, ↓reduceDIte]
      have hA_len : A.len = (t + 1) * B - 1 := by
        dsimp only [A, mkArc]; simp only [j.isLt, ↓reduceDIte]
      have hge : (k - t - 1) * B ≤ cycDistFwd N U.start.val A.start.val := by
        unfold arcContains at h1
        change ¬ cycDistFwd N U.start.val A.start.val < U.len at h1
        rw [hU_len] at h1; omega
      have hneq_mod : cycDistFwd N U.start.val A.start.val % B = B - (u.val + 1) := by
        rw [cycDistFwd_eq_sub U.start.isLt A.start.isLt, hU_start, hA_start]
        let c := (blk u + k - 1) % k
        change (if c * B + (u.val + 1) ≤ j.val * B then j.val * B - (c * B + (u.val + 1))
                else j.val * B + k * B - (c * B + (u.val + 1))) % B = B - (u.val + 1)
        by_cases hle : c * B + (u.val + 1) ≤ j.val * B
        · simp only [hle, ↓reduceIte]
          have hcj : c + 1 ≤ j.val := by
            apply Classical.byContradiction
            intro hlt
            have h1 : j.val ≤ c := by omega
            have h2 : j.val * B ≤ c * B := Nat.mul_le_mul_right B h1
            omega
          have hrewrite : j.val * B - (c * B + (u.val + 1)) = (B - (u.val + 1)) + (j.val - c - 1) * B := by
            have h1 : (j.val - c - 1) * B + B = (j.val - c) * B := by
              rw [← Nat.succ_mul]; congr 1; omega
            have h2 : (j.val - c) * B = j.val * B - c * B := Nat.sub_mul j.val c B
            omega
          rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        · simp only [hle, ↓reduceIte]
          have hcj : c ≤ j.val + k - 1 := by
            have hc : c < k := Nat.mod_lt _ (by omega)
            omega
          have hrewrite : j.val * B + k * B - (c * B + (u.val + 1)) = (B - (u.val + 1)) + (j.val + k - c - 1) * B := by
            have h1 : (j.val + k - c - 1) * B + B = (j.val + k - c) * B := by
              rw [← Nat.succ_mul]; congr 1; omega
            have h2 : (j.val + k - c) * B = j.val * B + k * B - c * B := by
              rw [Nat.sub_mul, Nat.add_mul]
            omega
          rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hge2 : (k - t - 1) * B + 2 ≤ cycDistFwd N U.start.val A.start.val := by
        have hrem : 2 ≤ B - (u.val + 1) := by omega
        have hmod_ge : cycDistFwd N U.start.val A.start.val ≥
            (cycDistFwd N U.start.val A.start.val / B) * B + (cycDistFwd N U.start.val A.start.val % B) := by
          have := Nat.div_add_mod (cycDistFwd N U.start.val A.start.val) B
          rw [Nat.mul_comm] at this
          omega
        have hdiv : k - t - 1 ≤ cycDistFwd N U.start.val A.start.val / B := by
          exact (Nat.le_div_iff_mul_le hB_pos).mpr hge
        have hmul : (k - t - 1) * B ≤ (cycDistFwd N U.start.val A.start.val / B) * B :=
          Nat.mul_le_mul_right B hdiv
        omega
      -- Now cycDistFwd N A.start U.start = N - cycDistFwd N U.start A.start ≤ (t+1)*B - 2 < A.len!
      unfold arcContains
      change cycDistFwd N A.start.val U.start.val < A.len
      rw [hA_len]
      have hsumN : cycDistFwd N U.start.val A.start.val + cycDistFwd N A.start.val U.start.val = N := by
        rw [cycDistFwd_eq_sub U.start.isLt A.start.isLt, cycDistFwd_eq_sub A.start.isLt U.start.isLt]
        have hne : U.start.val ≠ A.start.val := by
          intro heq
          have h0 : cycDistFwd N U.start.val A.start.val = 0 := by
            rw [cycDistFwd_eq_sub U.start.isLt A.start.isLt, heq]; simp
          omega
        split <;> split <;> omega
      have hN_eq : N = (k - t - 1) * B + (t + 1) * B := by
        dsimp only [N]; rw [← Nat.add_mul]; congr 1; omega
      omega
  -- Helper: any two universal arcs intersect (since 2 * (k - t - 1) * B > k * B for k ≥ 2*t + 3)!
  have hUU_inter : ∀ u1 u2 : Fin m,
      arcIntersects N (mkArc ⟨k + u1.val, by omega⟩) (mkArc ⟨k + u2.val, by omega⟩) := by
    intro u1 u2
    apply hLongInter
    have hlen : ∀ u : Fin m, (mkArc ⟨k + u.val, by omega⟩).len = (k - t - 1) * B := by
      intro u; dsimp only [mkArc]
      have hnot : ¬ (k + u.val < k) := by omega
      simp only [hnot, ↓reduceDIte]
    rw [hlen u1, hlen u2]
    have h1 : k + 1 ≤ (k - t - 1) + (k - t - 1) := by omega
    have h2 : (k + 1) * B ≤ ((k - t - 1) + (k - t - 1)) * B := Nat.mul_le_mul_right B h1
    rw [Nat.add_mul, Nat.add_mul] at h2
    dsimp only [N]; omega
  -- Helper: NO arc of length L1 can be properly contained in an arc of length L2 ≤ L1!
  have hNoProperOfLeLen : ∀ (A1 A2 : Arc N), A2.len ≤ A1.len → ¬ arcProperSub N A1 A2 := by
    intro A1 A2 hle ⟨hsub, p0, hp0A2, hp0A1⟩
    -- Count points in A1 and A2: |A1| = A1.len, |A2| = A2.len!
    -- Since A1 ⊆ A2 and p0 ∈ A2 \ A1, |A1| + 1 ≤ |A2|, contradiction!
    have hcard : ∀ A : Arc N, finCount N (fun p => arcContains N A p) = A.len := by
      intro A
      let rot (x : Fin N) : Fin N := ⟨(A.start.val + x.val) % N, Nat.mod_lt _ (by omega)⟩
      let rotInv (y : Fin N) : Fin N := ⟨(y.val + N - A.start.val) % N, Nat.mod_lt _ (by omega)⟩
      have hl : ∀ x : Fin N, rotInv (rot x) = x := by
        intro x; apply Fin.ext; dsimp only [rot, rotInv]
        by_cases hlt : A.start.val + x.val < N
        · rw [Nat.mod_eq_of_lt hlt]
          have : A.start.val + x.val + N - A.start.val = x.val + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
        · have hmod : (A.start.val + x.val) % N = A.start.val + x.val - N := by
            calc (A.start.val + x.val) % N = ((A.start.val + x.val - N) + N) % N := by congr 1; omega
              _ = (A.start.val + x.val - N) % N := Nat.add_mod_right _ _
              _ = A.start.val + x.val - N := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have : A.start.val + x.val - N + N - A.start.val = x.val := by omega
          rw [this, Nat.mod_eq_of_lt x.isLt]
      have hr : ∀ y : Fin N, rot (rotInv y) = y := by
        intro y; apply Fin.ext; dsimp only [rot, rotInv]
        by_cases hle' : A.start.val ≤ y.val
        · have hmod : (y.val + N - A.start.val) % N = y.val - A.start.val := by
            calc (y.val + N - A.start.val) % N = ((y.val - A.start.val) + N) % N := by congr 1; omega
              _ = (y.val - A.start.val) % N := Nat.add_mod_right _ _
              _ = y.val - A.start.val := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have : A.start.val + (y.val - A.start.val) = y.val := by omega
          rw [this, Nat.mod_eq_of_lt y.isLt]
        · have hmod : (y.val + N - A.start.val) % N = y.val + N - A.start.val := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have : A.start.val + (y.val + N - A.start.val) = y.val + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
      rw [← finCount_perm rot rotInv hl hr (fun p => arcContains N A p)]
      have heq : finCount N (fun x => arcContains N A (rot x)) =
                 finCount N (fun x : Fin N => x.val < A.len) := by
        apply finCount_eq_of_iff
        intro x
        unfold arcContains
        have : ((rot x).val + N - A.start.val) % N = x.val := congrArg Fin.val (hl x)
        rw [this]
      rw [heq]
      -- finCount N (fun x => x.val < L) = L when L ≤ N
      have hcnt_lt : ∀ r (hr : r ≤ N),
          finSum r (fun i : Fin r => ind (i.val < A.len)) = min r A.len := by
        intro r hr
        induction r with
        | zero => simp [finSum]
        | succ r ih =>
          simp only [finSum]
          rw [ih (Nat.le_of_succ_le hr)]
          by_cases hlt : r < A.len
          · rw [ind_pos hlt]; omega
          · rw [ind_neg hlt]; omega
      unfold finCount
      rw [hcnt_lt N (Nat.le_refl N)]
      exact Nat.min_eq_right A.hlen_le
    have h1 := hcard A1
    have h2 := hcard A2
    have hstrict : finCount N (fun p => arcContains N A1 p) + 1 ≤
                   finCount N (fun p => arcContains N A2 p) := by
      have hdisj : finCount N (fun p => arcContains N A1 p ∨ p = p0) =
                   finCount N (fun p => arcContains N A1 p) + finCount N (fun p => p = p0) := by
        unfold finCount
        rw [← finSum_add]
        apply finSum_eq_of_eq
        intro p
        by_cases hp : arcContains N A1 p
        · have hne : p ≠ p0 := fun h => hp0A1 (h ▸ hp)
          rw [ind_pos (Or.inl hp), ind_pos hp, ind_neg hne]
        · by_cases hpe : p = p0
          · rw [ind_pos (Or.inr hpe), ind_neg hp, ind_pos hpe]
          · rw [ind_neg (fun h => h.elim hp hpe), ind_neg hp, ind_neg hpe]
      have hle2 : finCount N (fun p => arcContains N A1 p ∨ p = p0) ≤
                  finCount N (fun p => arcContains N A2 p) := by
        apply finCount_mono
        intro p hp
        exact hp.elim (hsub p) (fun h => h ▸ hp0A2)
      rw [hdisj, finCount_singleton] at hle2
      exact hle2
    omega
  -- Helper: when is cycle arc A_j properly contained in universal arc U_u?
  -- It implies blk u lies in the cyclic window of length L = k - 2*t - 2 ending at j!
  -- Specifically, cycDistFwd k (blk u) j < k - 2*t - 2!
  have hProper_implies_win : ∀ (j : Fin k) (u : Fin m),
      arcProperSub N (mkArc ⟨j.val, by omega⟩) (mkArc ⟨k + u.val, by omega⟩) →
      cycDistFwd k (blk u) j.val < k - 2 * t - 2 := by
    intro j u ⟨hsub, _⟩
    -- Since A_j ⊆ U_u, BOTH A_j.start = j*B and A_j.end = (j+t+1)*B - 2 are in U_u!
    have hstart_in : arcContains N (mkArc ⟨k + u.val, by omega⟩) ⟨j.val * B, Nat.mul_lt_mul_of_pos_right j.isLt hB_pos⟩ := by
      apply hsub
      rw [hArc_C]
      have h0 : (j.val * B + N - j.val * B) % N = 0 := by
        have : j.val * B + N - j.val * B = N := by omega
        rw [this, Nat.mod_self]
      rw [h0]
      have : 1 * 2 ≤ (t + 1) * B := Nat.mul_le_mul (by omega) hB
      omega
    -- Let d = cycDistFwd k (blk u) j.val < k.
    -- U_u starts at ((blk u + k - 1) % k)*B + (u + 1).
    -- Compute forward distance from U_u.start to j*B:
    -- Let c = (blk u + k - 1) % k. Then cycDistFwd k c j.val = (d + 1) % k!
    -- And cycDistFwd N (c*B + (u+1)) (j*B) =
    --   if c = j then N - (u+1) else (cycDistFwd k c j)*B - (u+1)!
    -- For this to be < (k - t - 1)*B, we MUST have cycDistFwd k c j ≤ k - t - 1 (and c ≠ j)!
    -- Wait: we ALSO check A_j.end = ((j + t + 1) * B - 2) % N ∈ U_u!
    let pendVal : Nat := (j.val * B + ((t + 1) * B - 2)) % N
    have hend_in : arcContains N (mkArc ⟨k + u.val, by omega⟩) ⟨pendVal, Nat.mod_lt _ (by omega)⟩ := by
      apply hsub
      rw [hArc_C]
      dsimp only [pendVal]
      have hlt_len : (t + 1) * B - 2 < N := by
        have : (t + 1) * B ≤ k * B := Nat.mul_le_mul_right B (by omega)
        dsimp only [N]; omega
      have hdist : ((j.val * B + ((t + 1) * B - 2)) % N + N - j.val * B) % N = (t + 1) * B - 2 := by
        by_cases hlt : j.val * B + ((t + 1) * B - 2) < N
        · rw [Nat.mod_eq_of_lt hlt]
          have : j.val * B + ((t + 1) * B - 2) + N - j.val * B = ((t + 1) * B - 2) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_len]
        · have hjB : j.val * B < N := Nat.mul_lt_mul_of_pos_right j.isLt hB_pos
          have hmod : (j.val * B + ((t + 1) * B - 2)) % N = j.val * B + ((t + 1) * B - 2) - N := by
            calc (j.val * B + ((t + 1) * B - 2)) % N
                = ((j.val * B + ((t + 1) * B - 2) - N) + N) % N := by congr 1; omega
              _ = (j.val * B + ((t + 1) * B - 2) - N) % N := Nat.add_mod_right _ _
              _ = j.val * B + ((t + 1) * B - 2) - N := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have : j.val * B + ((t + 1) * B - 2) - N + N - j.val * B = (t + 1) * B - 2 := by omega
          rw [this, Nat.mod_eq_of_lt hlt_len]
      rw [hdist]
      have : 1 * 2 ≤ (t + 1) * B := Nat.mul_le_mul (by omega) hB
      omega
    rw [hArc_U] at hstart_in hend_in
    let c := (blk u + k - 1) % k
    have hc_lt : c < k := Nat.mod_lt _ (by omega)
    let d := cycDistFwd k (blk u) j.val
    have hd_lt : d < k := cycDistFwd_lt (by omega)
    -- Show cycDistFwd k c j.val = (d + 1) % k
    have hcj : cycDistFwd k c j.val = (d + 1) % k := by
      have hblt := hblk_lt u
      rw [cycDistFwd_eq_sub hc_lt j.isLt]
      have hd_def : d = if blk u ≤ j.val then j.val - blk u else j.val + k - blk u :=
        cycDistFwd_eq_sub hblt j.isLt
      rw [hd_def]
      by_cases hb0 : blk u = 0
      · have hc_val : c = k - 1 := by
          dsimp only [c]; rw [hb0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hc_val, hb0]
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
        by_cases hj : j.val = k - 1
        · rw [hj]
          have hle : k - 1 ≤ k - 1 := Nat.le_refl _
          simp only [hle, ↓reduceIte]
          have hsum : k - 1 + 1 = k := by omega
          rw [hsum, Nat.mod_self]; omega
        · have hnot : ¬ (k - 1 ≤ j.val) := by omega
          simp only [hnot, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have hc_val : c = blk u - 1 := by
          dsimp only [c]
          have : blk u + k - 1 = (blk u - 1) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hc_val]
        by_cases hle : blk u ≤ j.val
        · have hle' : blk u - 1 ≤ j.val := by omega
          simp only [hle, hle', ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases heq : blk u - 1 = j.val
          · have hle' : blk u - 1 ≤ j.val := by omega
            simp only [hle, hle', ↓reduceIte]
            have hsum : j.val + k - blk u + 1 = k := by omega
            rw [hsum, Nat.mod_self]; omega
          · have hle' : ¬ (blk u - 1 ≤ j.val) := by omega
            simp only [hle, hle', ↓reduceIte]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
    -- Compute (j*B + N - (c*B + (u+1))) % N in terms of cycDistFwd k c j.val!
    have hdist_start : (j.val * B + N - (c * B + (u.val + 1))) % N =
        if c = j.val then N - (u.val + 1) else (cycDistFwd k c j.val) * B - (u.val + 1) := by
      have hcB : c * B + (u.val + 1) < N := hStart_lt u
      have hjB : j.val * B < N := Nat.mul_lt_mul_of_pos_right j.isLt hB_pos
      change cycDistFwd N (c * B + (u.val + 1)) (j.val * B) = _
      rw [cycDistFwd_eq_sub hcB hjB]
      by_cases heq : c = j.val
      · simp only [heq, ↓reduceIte]
        have hnot : ¬ (j.val * B + (u.val + 1) ≤ j.val * B) := by omega
        simp only [hnot, ↓reduceIte]
        omega
      · simp only [heq, ↓reduceIte]
        rw [cycDistFwd_eq_sub hc_lt j.isLt]
        by_cases hle : c ≤ j.val
        · simp only [hle, ↓reduceIte]
          have h1 : c + 1 ≤ j.val := by omega
          have h2 : c * B + B ≤ j.val * B := by
            have := Nat.mul_le_mul_right B h1; rw [Nat.succ_mul] at this; exact this
          have hle2 : c * B + (u.val + 1) ≤ j.val * B := by omega
          simp only [hle2, ↓reduceIte]
          rw [Nat.sub_mul]; omega
        · simp only [hle, ↓reduceIte]
          have h1 : j.val * B < c * B := Nat.mul_lt_mul_of_pos_right (by omega) hB_pos
          have hnot2 : ¬ (c * B + (u.val + 1) ≤ j.val * B) := by omega
          simp only [hnot2, ↓reduceIte]
          rw [Nat.sub_mul, Nat.add_mul]; dsimp only [N]; omega
    rw [hdist_start] at hstart_in
    -- First, c ≠ j.val (otherwise N - (u+1) < (k - t - 1)*B, impossible since t+1 ≥ 1 and u+1 < B!)
    have hcj_ne : c ≠ j.val := by
      intro heq
      simp only [heq, ↓reduceIte] at hstart_in
      have h1 : (k - t - 1) * B + B ≤ k * B := by
        have := Nat.mul_le_mul_right B (show k - t - 1 + 1 ≤ k by omega)
        rw [Nat.succ_mul] at this; exact this
      dsimp only [N] at hstart_in; omega
    simp only [hcj_ne, ↓reduceIte] at hstart_in
    -- Therefore d ≠ k - 1 (since (d+1)%k = cycDistFwd k c j.val ≠ 0)
    have hd_ne : d ≠ k - 1 := by
      intro heq
      have h0 : (d + 1) % k = 0 := by
        have : d + 1 = k := by omega
        rw [this, Nat.mod_self]
      rw [h0] at hcj
      rw [cycDistFwd_eq_sub hc_lt j.isLt] at hcj
      split at hcj <;> omega
    have hcj_val : cycDistFwd k c j.val = d + 1 := by
      rw [hcj, Nat.mod_eq_of_lt (by omega)]
    rw [hcj_val] at hstart_in
    -- Now from hstart_in: (d + 1) * B - (u + 1) < (k - t - 1) * B, hence d + 1 ≤ k - t - 1!
    have hd_le1 : d + 1 ≤ k - t - 1 := by
      apply Classical.byContradiction
      intro hgt
      have h1 : (k - t - 1) + 1 ≤ d + 1 := by omega
      have h2 : ((k - t - 1) + 1) * B ≤ (d + 1) * B := Nat.mul_le_mul_right B h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
    -- Now use hend_in! Forward distance from U_u.start to pendVal is:
    -- ((d + 1) * B - (u + 1) + ((t + 1) * B - 2)) % N = ((d + t + 2) * B - (u + 3)) % N!
    -- Since d + 1 ≤ k - t - 1, we have d + t + 2 ≤ k, so (d + t + 2) * B - (u + 3) < k * B = N!
    have hpend_dist : (pendVal + N - (c * B + (u.val + 1))) % N =
        (d + t + 2) * B - (u.val + 3) := by
      -- Both (j*B - U.start) mod N = (d+1)*B - (u+1) and (pend - j*B) mod N = (t+1)*B - 2,
      -- and their sum is (d + t + 2)*B - (u + 3) < N!
      have hsum_lt : ((d + 1) * B - (u.val + 1)) + ((t + 1) * B - 2) < N := by
        have h1 : (d + 1) * B + (t + 1) * B ≤ k * B := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right B (by omega)
        dsimp only [N]; omega
      have hadd : (pendVal + N - (c * B + (u.val + 1))) % N =
          (((j.val * B + N - (c * B + (u.val + 1))) % N) + ((t + 1) * B - 2)) % N := by
        -- Use modular addition: pendVal ≡ j*B + ((t+1)*B - 2) (mod N)
        dsimp only [pendVal]
        have hU_lt : c * B + (u.val + 1) < N := hStart_lt u
        have hA_lt : j.val * B < N := Nat.mul_lt_mul_of_pos_right j.isLt hB_pos
        have hL_lt : (t + 1) * B - 2 < N := by
          have : (t + 1) * B ≤ k * B := Nat.mul_le_mul_right B (by omega)
          dsimp only [N]; omega
        -- Prove ∀ x y z < N, ((x + y) % N + N - z) % N = ((x + N - z) % N + y) % N
        have hmod_add : ∀ x y z : Nat, x < N → y < N → z < N →
            ((x + y) % N + N - z) % N = ((x + N - z) % N + y) % N := by
          intro x y z hx hy hz
          by_cases h1 : x + y < N
          · rw [Nat.mod_eq_of_lt h1]
            by_cases h2 : z ≤ x
            · have ha : (x + N - z) % N = x - z := by
                have : x + N - z = (x - z) + N := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hb : x + y + N - z = (x - z + y) + N := by omega
              rw [ha, hb, Nat.add_mod_right]
            · have ha : (x + N - z) % N = x + N - z := Nat.mod_eq_of_lt (by omega)
              rw [ha]; congr 1; omega
          · have hxy : (x + y) % N = x + y - N := by
              calc (x + y) % N = ((x + y - N) + N) % N := by congr 1; omega
                _ = (x + y - N) % N := Nat.add_mod_right _ _
                _ = x + y - N := Nat.mod_eq_of_lt (by omega)
            rw [hxy]
            by_cases h2 : z ≤ x
            · have ha : (x + N - z) % N = x - z := by
                have : x + N - z = (x - z) + N := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [ha]
              have hb : x - z + y = (x + y - N + N - z) := by omega
              rw [hb]
            · have ha : (x + N - z) % N = x + N - z := Nat.mod_eq_of_lt (by omega)
              rw [ha]
              have hb : x + N - z + y = (x + y - N + N - z) + N := by omega
              rw [hb, Nat.add_mod_right]
        exact hmod_add (j.val * B) ((t + 1) * B - 2) (c * B + (u.val + 1)) hA_lt hL_lt hU_lt
      rw [hadd, hdist_start]
      simp only [hcj_ne, ↓reduceIte, hcj_val]
      rw [Nat.mod_eq_of_lt hsum_lt]
      have hsum_eq : (d + 1) * B + (t + 1) * B = (d + t + 2) * B := by
        rw [← Nat.add_mul]; congr 1; omega
      have h1 : u.val + 1 ≤ (d + 1) * B := by
        have : 1 * B ≤ (d + 1) * B := Nat.mul_le_mul_right B (by omega)
        omega
      have h2 : 2 ≤ (t + 1) * B := by
        have : 1 * 2 ≤ (t + 1) * B := Nat.mul_le_mul (by omega) hB; omega
      omega
    rw [hpend_dist] at hend_in
    -- From hend_in: (d + t + 2) * B - (u + 3) < (k - t - 1) * B.
    -- Since u + 3 ≤ m + 2 = B, if d + t + 2 ≥ k - t, then (d + t + 2) * B - (u + 3) ≥ (k - t - 1) * B, contradiction!
    apply Classical.byContradiction
    intro hge_d
    have h1 : k - t ≤ d + t + 2 := by omega
    have h2 : (k - t) * B ≤ (d + t + 2) * B := Nat.mul_le_mul_right B h1
    have h3 : (k - t - 1) * B + B = (k - t) * B := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  -- Helper: Beatty window counting bound!
  -- For any j ∈ Fin k, at most q vertices u ∈ Fin m satisfy cycDistFwd k (blk u) j.val < k - 2*t - 2!
  have hWinCount : ∀ j : Fin k,
      finCount m (fun u => cycDistFwd k (blk u) j.val < k - 2 * t - 2) ≤ q := by
    intro j
    by_cases hm0 : m = 0
    · subst hm0; simp [finCount, finSum]
    · have hm_pos : 0 < m := by omega
      let L : Nat := k - 2 * t - 2
      have hL_pos : 1 ≤ L := by omega
      have hL_lt : L < k := by omega
      -- Rewrite cycDistFwd k (blk u) j.val < L in terms of blk u
      by_cases hwrap : L - 1 ≤ j.val
      · -- Non-wrapping window: j - (L - 1) ≤ blk u ≤ j
        let a : Nat := j.val + 1 - L
        have ha_le : a ≤ j.val := by omega
        -- Every u in window satisfies a * m ≤ u * k < (j + 1) * m
        have hin : ∀ u : Fin m, cycDistFwd k (blk u) j.val < L →
            a * m ≤ u.val * k ∧ u.val * k < (j.val + 1) * m := by
          intro u hu
          have hblt := hblk_lt u
          rw [cycDistFwd_eq_sub hblt j.isLt] at hu
          have hblk_range : a ≤ blk u ∧ blk u ≤ j.val := by
            split at hu <;> omega
          constructor
          · exact (Nat.le_div_iff_mul_le hm_pos).mp hblk_range.1
          · exact (Nat.div_lt_iff_lt_mul hm_pos).mp (Nat.lt_succ_of_le hblk_range.2)
        let u0 : Nat := (a * m + k - 1) / k
        have hu0_spec : ∀ u : Nat, a * m ≤ u * k → u0 ≤ u := by
          intro u hu
          dsimp only [u0]
          have hlt : (a * m + k - 1) / k < u + 1 :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm k (u + 1), Nat.succ_mul]; omega)
          omega
        have hu0_bound : a * m ≤ u0 * k := by
          dsimp only [u0]
          have h := Nat.div_add_mod (a * m + k - 1) k
          have hmod : (a * m + k - 1) % k < k := Nat.mod_lt _ (by omega)
          rw [Nat.mul_comm] at h
          omega
        have hsub_range : ∀ u : Fin m, cycDistFwd k (blk u) j.val < L →
            u0 ≤ u.val ∧ u.val < u0 + q := by
          intro u hu
          have ⟨h1, h2⟩ := hin u hu
          have hge : u0 ≤ u.val := hu0_spec u.val h1
          refine ⟨hge, ?_⟩
          have hdiff : (u.val - u0) * k < q * k := by
            rw [Nat.sub_mul]
            have hLm : (j.val + 1) * m - a * m = L * m := by
              rw [← Nat.sub_mul]; congr 1; omega
            have hle' : L * m ≤ q * k := by rw [Nat.mul_comm L m, Nat.mul_comm q k]; exact hle
            omega
          have hlt : u.val - u0 < q := Nat.lt_of_mul_lt_mul_right hdiff
          omega
        -- Count of u ∈ Fin m with u0 ≤ u.val < u0 + q is at most q!
        have hcnt_interval : ∀ r, finSum r (fun u : Fin r => ind (u0 ≤ u.val ∧ u.val < u0 + q)) ≤ q := by
          intro r
          have hle_diff : ∀ s, finSum s (fun u : Fin s => ind (u0 ≤ u.val ∧ u.val < u0 + q)) ≤
              min (s - u0) q := by
            intro s
            induction s with
            | zero => simp [finSum]
            | succ s ih =>
              simp only [finSum]
              by_cases hs : u0 ≤ s ∧ s < u0 + q
              · rw [ind_pos hs]; omega
              · rw [ind_neg hs]; omega
          exact Nat.le_trans (hle_diff r) (Nat.min_le_right _ _)
        exact Nat.le_trans (finCount_mono hsub_range) (hcnt_interval m)
      · -- Wrapping window: blk u ≤ j ∨ k + j + 1 - L ≤ blk u
        let a : Nat := k + j.val + 1 - L
        have ha_gt : j.val + 1 < a := by omega
        have hin : ∀ u : Fin m, cycDistFwd k (blk u) j.val < L →
            u.val * k < (j.val + 1) * m ∨ a * m ≤ u.val * k := by
          intro u hu
          rw [cycDistFwd_eq_sub (hblk_lt u) j.isLt] at hu
          by_cases hle' : blk u ≤ j.val
          · left; exact (Nat.div_lt_iff_lt_mul hm_pos).mp (Nat.lt_succ_of_le hle')
          · right
            have hge' : a ≤ blk u := by
              simp only [hle', ↓reduceIte] at hu; omega
            exact (Nat.le_div_iff_mul_le hm_pos).mp hge'
        -- Count c1 := finCount m (fun u => u*k < (j+1)*m) and c2 := finCount m (fun u => a*m ≤ u*k)
        let P1 : Fin m → Prop := fun u => u.val * k < (j.val + 1) * m
        let P2 : Fin m → Prop := fun u => a * m ≤ u.val * k
        have hle_sum : finCount m (fun u => cycDistFwd k (blk u) j.val < L) ≤
            finCount m P1 + finCount m P2 :=
          Nat.le_trans (finCount_mono hin) (finCount_union_le P1 P2)
        have hc1_bound : ∀ r,
            let c := finSum r (fun u : Fin r => ind (u.val * k < (j.val + 1) * m))
            c = 0 ∨ (c - 1) * k < (j.val + 1) * m := by
          intro r
          induction r with
          | zero => left; rfl
          | succ r ih =>
            dsimp only [finSum]
            by_cases hr : r * k < (j.val + 1) * m
            · rw [ind_pos hr]
              right
              have hle_r : finSum r (fun u : Fin r => ind (u.val * k < (j.val + 1) * m)) ≤ r :=
                finCount_le_card (fun u : Fin r => u.val * k < (j.val + 1) * m)
              have hsub : 1 + finSum r (fun u : Fin r => ind (u.val * k < (j.val + 1) * m)) - 1 ≤ r := by omega
              exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k hsub) hr
            · rw [ind_neg hr]
              simpa using ih
        have hc2_bound : ∀ r,
            let c := finSum r (fun u : Fin r => ind (a * m ≤ u.val * k))
            c = 0 ∨ a * m ≤ (r - c) * k := by
          intro r
          induction r with
          | zero => left; rfl
          | succ r ih =>
            dsimp only [finSum]
            by_cases hr : a * m ≤ r * k
            · rw [ind_pos hr]
              right
              rcases ih with h0 | hpos
              · rw [h0]
                have : r + 1 - (1 + 0) = r := by omega
                rw [this]; exact hr
              · have : r + 1 - (1 + finSum r (fun u : Fin r => ind (a * m ≤ u.val * k))) =
                       r - finSum r (fun u : Fin r => ind (a * m ≤ u.val * k)) := by omega
                rw [this]; exact hpos
            · rw [ind_neg hr]
              left
              have hzero : finSum r (fun u : Fin r => ind (a * m ≤ u.val * k)) = 0 := by
                apply finCount_zero_of_forall_not
                intro u hu
                have hlt : u.val * k ≤ r * k := Nat.mul_le_mul_right k (Nat.le_of_lt u.isLt)
                omega
              omega
        have hc1 := hc1_bound m
        have hc2 := hc2_bound m
        change finCount m P1 = 0 ∨ (finCount m P1 - 1) * k < (j.val + 1) * m at hc1
        change finCount m P2 = 0 ∨ a * m ≤ (m - finCount m P2) * k at hc2
        have hc2_le : finCount m P2 * k ≤ (k - a) * m := by
          rcases hc2 with h0 | hpos
          · rw [h0]; simp
          · have hc2_m : finCount m P2 ≤ m := finCount_le_card P2
            have h1 : (m - finCount m P2) * k + finCount m P2 * k = m * k := by
              rw [← Nat.add_mul]; congr 1; omega
            have h2 : a * m + (k - a) * m = k * m := by
              rw [← Nat.add_mul]; congr 1; omega
            have hcomm : m * k = k * m := Nat.mul_comm m k
            omega
        have hLm : (j.val + 1) * m + (k - a) * m = L * m := by
          rw [← Nat.add_mul]; congr 1; omega
        have hle' : L * m ≤ q * k := by rw [Nat.mul_comm L m, Nat.mul_comm q k]; exact hle
        change finCount m (fun u => cycDistFwd k (blk u) j.val < L) ≤ q
        rcases hc1 with h1_zero | h1_pos
        · by_cases h2_zero : finCount m P2 = 0
          · omega
          · have hpos_jm : 1 ≤ (j.val + 1) * m := Nat.mul_le_mul (show 1 ≤ j.val + 1 by omega) (show 1 ≤ m by omega)
            have hstrict : finCount m P2 * k < q * k := by omega
            have hlt : finCount m P2 < q := Nat.lt_of_mul_lt_mul_right hstrict
            omega
        · have hsum_mul : (finCount m P1 + finCount m P2 - 1) * k < q * k := by
            by_cases hp1 : finCount m P1 = 0
            · have hpos_jm : 1 ≤ (j.val + 1) * m := Nat.mul_le_mul (show 1 ≤ j.val + 1 by omega) (show 1 ≤ m by omega)
              have hle_p2 : (finCount m P1 + finCount m P2 - 1) * k ≤ finCount m P2 * k :=
                Nat.mul_le_mul_right k (by omega)
              omega
            · have h1 : (finCount m P1 - 1) * k + finCount m P2 * k =
                        (finCount m P1 + finCount m P2 - 1) * k := by
                rw [← Nat.add_mul]; congr 1; omega
              omega
          have hlt : finCount m P1 + finCount m P2 - 1 < q := Nat.lt_of_mul_lt_mul_right hsum_mul
          omega
  -- Now construct the CircularArcModel and prove IsQProperModel!
  refine ⟨⟨N, hN, mkArc, ?_⟩, ?_⟩
  · intro u v huv
    by_cases hu : u.val < k <;> by_cases hv : v.val < k
    · simp only [joinClique, hu, hv, ↓reduceDIte]
      have hne : (⟨u.val, hu⟩ : Fin k) ≠ ⟨v.val, hv⟩ :=
        fun h => huv (Fin.ext (congrArg (fun x : Fin k => x.val) h))
      exact hCC_inter ⟨u.val, hu⟩ ⟨v.val, hv⟩ hne
    · simp only [joinClique, hu, hv, ↓reduceDIte]
      refine ⟨fun _ => ?_, fun _ => trivial⟩
      let uK : Fin m := ⟨v.val - k, by omega⟩
      have hv_eq : v = ⟨k + uK.val, by omega⟩ := Fin.ext (by dsimp only [uK]; omega)
      rw [hv_eq]
      have ⟨p, hp1, hp2⟩ := hUC_inter uK ⟨u.val, hu⟩
      exact ⟨p, hp2, hp1⟩
    · simp only [joinClique, hu, ↓reduceDIte]
      refine ⟨fun _ => ?_, fun _ => huv⟩
      let uK : Fin m := ⟨u.val - k, by omega⟩
      have hu_eq : u = ⟨k + uK.val, by omega⟩ := Fin.ext (by dsimp only [uK]; omega)
      rw [hu_eq]
      exact hUC_inter uK ⟨v.val, hv⟩
    · simp only [joinClique, hu, ↓reduceDIte]
      refine ⟨fun _ => ?_, fun _ => huv⟩
      let u1 : Fin m := ⟨u.val - k, by omega⟩
      let u2 : Fin m := ⟨v.val - k, by omega⟩
      have hu_eq : u = ⟨k + u1.val, by omega⟩ := Fin.ext (by dsimp only [u1]; omega)
      have hv_eq : v = ⟨k + u2.val, by omega⟩ := Fin.ext (by dsimp only [u2]; omega)
      rw [hu_eq, hv_eq]
      exact hUU_inter u1 u2
  · intro v
    by_cases hv : v.val < k
    · -- v is a cycle vertex: no other cycle vertex properly contains it (same length!),
      -- and at most q universal vertices properly contain it!
      unfold finCount
      rw [finSum_split]
      have hC_zero : finSum k (fun j => ind (arcProperSub N (mkArc v) (mkArc ⟨j.val, by omega⟩))) = 0 := by
        apply finCount_zero_of_forall_not
        intro j
        apply hNoProperOfLeLen
        dsimp only [mkArc]
        simp only [hv, j.isLt, ↓reduceDIte]
        exact Nat.le_refl _
      rw [hC_zero, Nat.zero_add]
      have hv_eq : v = ⟨(⟨v.val, hv⟩ : Fin k).val, by omega⟩ := rfl
      change finCount m (fun u => arcProperSub N (mkArc v) (mkArc ⟨k + u.val, by omega⟩)) ≤ q
      exact Nat.le_trans (finCount_mono (fun u hu => hProper_implies_win ⟨v.val, hv⟩ u hu))
                         (hWinCount ⟨v.val, hv⟩)
    · -- v is a universal vertex: length = (k - t - 1)*B, which is ≥ length of EVERY arc!
      -- So NO arc properly contains v! Count = 0 ≤ q!
      have hzero : finCount (k + m) (fun w => arcProperSub N (mkArc v) (mkArc w)) = 0 := by
        apply finCount_zero_of_forall_not
        intro w
        apply hNoProperOfLeLen
        dsimp only [mkArc]
        by_cases hw : w.val < k
        · simp only [hv, hw, ↓reduceDIte]
          have : (t + 1) * B ≤ (k - t - 1) * B := Nat.mul_le_mul_right B (by omega)
          omega
        · simp only [hv, hw, ↓reduceDIte]
          exact Nat.le_refl _
      rw [hzero]
      exact Nat.zero_le q

/--
Theorem 2 (Exact Characterization of `q`-Proper Circular-Arc Joins `K_m ∨ C_k^t`):
For all `t ≥ 0`, `k ≥ 2*t + 3`, `m ≥ 1`, and `q ≥ 0`:
`K_m ∨ C_k^t` is a `q`-proper circular-arc graph if and only if `m * (k - 2*t - 2) ≤ k * q`.
-/
theorem joinClique_cyclePower_qpca_iff {t k m q : Nat} (hk : 2 * t + 3 ≤ k) :
    IsQProperCA (joinClique m (cyclePower k t)) q ↔ m * (k - 2 * t - 2) ≤ k * q := by
  constructor
  · intro h
    have hbound := universal_clique_containment_bound (cyclePower k t)
      (cyclePower_no_universal hk) (cyclePower_clique_bound hk) h
    have heq : k - 2 * (t + 1) = k - 2 * t - 2 := by omega
    rw [heq] at hbound
    exact hbound
  · exact joinClique_cyclePower_qpca_of_le hk

/-! ## Section 5: Cycle-Vertex Deletion Models and Infinite Family `F_{q,t}` of Minimal Forbidden Subgraphs -/

/--
Deleting any cycle vertex `v` (`v.val < 2*t + 3`) from `K_m ∨ C_{2*t+3}^t` yields a
`0`-proper circular-arc graph for ALL `t ≥ 0` and ALL `m ≥ 0`!
Proof: in the discrete circular-arc model of `K_m ∨ C_{2*t+3}^t`, place all `m` universal arcs
at block `v.val` (the deleted cycle vertex's block). Every universal arc properly contains only
the deleted arc `A_v`, so no remaining arc is properly contained in any other arc.
-/
theorem deleteVertex_joinClique_cyclePower_left_zero_qpca {t m' : Nat}
    (v : Fin ((2 * t + 3) + (m' + 1))) (hv : v.val < 2 * t + 3) :
    IsQProperCA (deleteVertex (joinClique (m' + 1) (cyclePower (2 * t + 3) t)) v) 0 := by
  let k : Nat := 2 * t + 3
  let m : Nat := m' + 1
  let B : Nat := m + 2
  let N : Nat := k * B
  have hk : 2 * t + 3 ≤ k := Nat.le_refl _
  have hB : 2 ≤ B := by omega
  have hB_pos : 0 < B := by omega
  have hN : 1 ≤ N := by
    have : 1 * 2 ≤ k * B := Nat.mul_le_mul (by omega) hB
    omega
  -- Define arcs on Fin (k + m), placing all universal arcs at block v.val!
  let mkArc (w : Fin (k + m)) : Arc N :=
    if hw : w.val < k then
      ⟨⟨w.val * B, Nat.mul_lt_mul_of_pos_right hw hB_pos⟩,
       (t + 1) * B - 1,
       by have : 1 * 2 ≤ (t + 1) * B := Nat.mul_le_mul (by omega) hB; omega,
       by have : (t + 1) * B ≤ k * B := Nat.mul_le_mul_right B (by omega); omega⟩
    else
      let u : Nat := w.val - k
      let startVal : Nat := (((v.val + k - 1) % k) * B + (u + 1)) % N
      ⟨⟨startVal, Nat.mod_lt _ (by omega)⟩,
       (k - t - 1) * B,
       by have : 1 * 2 ≤ (k - t - 1) * B := Nat.mul_le_mul (by omega) hB; omega,
       by have : (k - t - 1) * B ≤ k * B := Nat.mul_le_mul_right B (by omega); omega⟩
  have hStart_lt : ∀ u : Fin m, ((v.val + k - 1) % k) * B + (u.val + 1) < N := by
    intro u
    have hmod : (v.val + k - 1) % k < k := Nat.mod_lt _ (by omega)
    have h1 : ((v.val + k - 1) % k) * B + B ≤ k * B := by
      have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hmod)
      rw [Nat.succ_mul] at this; exact this
    dsimp only [N]; omega
  have hArc_C : ∀ (j : Fin k) (p : Fin N),
      arcContains N (mkArc ⟨j.val, by omega⟩) p ↔
      (p.val + N - j.val * B) % N < (t + 1) * B - 1 := by
    intro j p; unfold arcContains; simp only [mkArc, j.isLt, ↓reduceDIte]
  have hArc_U : ∀ (u : Fin m) (p : Fin N),
      arcContains N (mkArc ⟨k + u.val, by omega⟩) p ↔
      (p.val + N - (((v.val + k - 1) % k) * B + (u.val + 1))) % N < (k - t - 1) * B := by
    intro u p; unfold arcContains
    have hnot : ¬ (k + u.val < k) := by omega
    simp only [mkArc, hnot, ↓reduceDIte]
    have hsub : k + u.val - k = u.val := by omega
    rw [hsub, Nat.mod_eq_of_lt (hStart_lt u)]
  -- 1. Cycle-cycle intersections match cyclePower k t
  have hCC_inter : ∀ a b : Fin k, a ≠ b →
      ((cyclePower k t).adj a b ↔
       arcIntersects N (mkArc ⟨a.val, by omega⟩) (mkArc ⟨b.val, by omega⟩)) := by
    intro a b hab
    constructor
    · intro ⟨_, hdist⟩
      unfold cyclicDist at hdist
      by_cases hdir : (b.val + k - a.val) % k ≤ t
      · let p : Fin N := ⟨b.val * B, Nat.mul_lt_mul_of_pos_right b.isLt hB_pos⟩
        refine ⟨p, ?_, ?_⟩
        · rw [hArc_C]
          have hmul : (b.val * B + k * B - a.val * B) % (k * B) = ((b.val + k - a.val) % k) * B := by
            by_cases hle : a.val ≤ b.val
            · have h1 : b.val * B + k * B - a.val * B = (b.val - a.val) * B + k * B := by
                rw [← Nat.add_mul, ← Nat.sub_mul, ← Nat.add_mul]; congr 1; omega
              have h2 : (b.val + k - a.val) % k = b.val - a.val := by
                have : b.val + k - a.val = (b.val - a.val) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hB_pos), h2]
            · have h1 : b.val * B + k * B - a.val * B = (b.val + k - a.val) * B := by
                rw [← Nat.add_mul, ← Nat.sub_mul]
              have h2 : (b.val + k - a.val) % k = b.val + k - a.val := Nat.mod_eq_of_lt (by omega)
              rw [h1, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hB_pos), h2]
          change (b.val * B + k * B - a.val * B) % (k * B) < (t + 1) * B - 1
          rw [hmul]
          have hle1 : ((b.val + k - a.val) % k) * B ≤ t * B := Nat.mul_le_mul_right B hdir
          rw [Nat.succ_mul]; omega
        · rw [hArc_C]
          have h0 : (b.val * B + N - b.val * B) % N = 0 := by
            have : b.val * B + N - b.val * B = N := by omega
            rw [this, Nat.mod_self]
          rw [h0]; have : 1 * 2 ≤ (t + 1) * B := Nat.mul_le_mul (by omega) hB; omega
      · have hrev : (a.val + k - b.val) % k ≤ t := by omega
        let p : Fin N := ⟨a.val * B, Nat.mul_lt_mul_of_pos_right a.isLt hB_pos⟩
        refine ⟨p, ?_, ?_⟩
        · rw [hArc_C]
          have h0 : (a.val * B + N - a.val * B) % N = 0 := by
            have : a.val * B + N - a.val * B = N := by omega
            rw [this, Nat.mod_self]
          rw [h0]; have : 1 * 2 ≤ (t + 1) * B := Nat.mul_le_mul (by omega) hB; omega
        · rw [hArc_C]
          have hmul : (a.val * B + k * B - b.val * B) % (k * B) = ((a.val + k - b.val) % k) * B := by
            by_cases hle : b.val ≤ a.val
            · have h1 : a.val * B + k * B - b.val * B = (a.val - b.val) * B + k * B := by
                rw [← Nat.add_mul, ← Nat.sub_mul, ← Nat.add_mul]; congr 1; omega
              have h2 : (a.val + k - b.val) % k = a.val - b.val := by
                have : a.val + k - b.val = (a.val - b.val) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hB_pos), h2]
            · have h1 : a.val * B + k * B - b.val * B = (a.val + k - b.val) * B := by
                rw [← Nat.add_mul, ← Nat.sub_mul]
              have h2 : (a.val + k - b.val) % k = a.val + k - b.val := Nat.mod_eq_of_lt (by omega)
              rw [h1, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hB_pos), h2]
          change (a.val * B + k * B - b.val * B) % (k * B) < (t + 1) * B - 1
          rw [hmul]
          have hle1 : ((a.val + k - b.val) % k) * B ≤ t * B := Nat.mul_le_mul_right B hrev
          rw [Nat.succ_mul]; omega
    · rintro ⟨p, hpa, hpb⟩
      rw [hArc_C] at hpa hpb
      refine ⟨hab, ?_⟩
      unfold cyclicDist
      apply Classical.byContradiction
      intro hgt
      have hd1 : t + 1 ≤ (b.val + k - a.val) % k := by omega
      have hd2 : t + 1 ≤ (a.val + k - b.val) % k := by omega
      have haB : a.val * B < N := Nat.mul_lt_mul_of_pos_right a.isLt hB_pos
      have hbB : b.val * B < N := Nat.mul_lt_mul_of_pos_right b.isLt hB_pos
      have hpa' : cycDistFwd N (a.val * B) p.val < (t + 1) * B - 1 := hpa
      have hpb' : cycDistFwd N (b.val * B) p.val < (t + 1) * B - 1 := hpb
      rw [cycDistFwd_eq_sub haB p.isLt] at hpa'
      rw [cycDistFwd_eq_sub hbB p.isLt] at hpb'
      by_cases hab_le : a.val ≤ b.val
      · have h1 : (b.val + k - a.val) % k = b.val - a.val := by
          have : b.val + k - a.val = (b.val - a.val) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (a.val + k - b.val) % k = a.val + k - b.val := by
          have hlt : a.val < b.val := Nat.lt_of_le_of_ne hab_le (fun h => hab (Fin.ext h))
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1] at hd1; rw [h2] at hd2
        have hgap1 : (t + 1) * B ≤ (b.val - a.val) * B := Nat.mul_le_mul_right B hd1
        have hgap2 : (t + 1) * B ≤ (a.val + k - b.val) * B := Nat.mul_le_mul_right B hd2
        rw [Nat.sub_mul] at hgap1; rw [Nat.sub_mul, Nat.add_mul a.val k B] at hgap2
        have hpa'' : (if a.val * B ≤ p.val then p.val - a.val * B else p.val + k * B - a.val * B) < (t + 1) * B - 1 := hpa'
        have hpb'' : (if b.val * B ≤ p.val then p.val - b.val * B else p.val + k * B - b.val * B) < (t + 1) * B - 1 := hpb'
        split at hpa'' <;> split at hpb'' <;> omega
      · have h1 : (a.val + k - b.val) % k = a.val - b.val := by
          have : a.val + k - b.val = (a.val - b.val) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (b.val + k - a.val) % k = b.val + k - a.val := Nat.mod_eq_of_lt (by omega)
        rw [h2] at hd1; rw [h1] at hd2
        have hgap1 : (t + 1) * B ≤ (b.val + k - a.val) * B := Nat.mul_le_mul_right B hd1
        have hgap2 : (t + 1) * B ≤ (a.val - b.val) * B := Nat.mul_le_mul_right B hd2
        rw [Nat.sub_mul, Nat.add_mul b.val k B] at hgap1; rw [Nat.sub_mul] at hgap2
        have hpa'' : (if a.val * B ≤ p.val then p.val - a.val * B else p.val + k * B - a.val * B) < (t + 1) * B - 1 := hpa'
        have hpb'' : (if b.val * B ≤ p.val then p.val - b.val * B else p.val + k * B - b.val * B) < (t + 1) * B - 1 := hpb'
        split at hpa'' <;> split at hpb'' <;> omega
  -- 2. Universal-cycle intersections always hold
  have hUC_inter : ∀ (u : Fin m) (j : Fin k),
      arcIntersects N (mkArc ⟨k + u.val, by omega⟩) (mkArc ⟨j.val, by omega⟩) := by
    intro u j
    let U := mkArc ⟨k + u.val, by omega⟩
    let A := mkArc ⟨j.val, by omega⟩
    by_cases h1 : arcContains N U A.start
    · exact ⟨A.start, h1, arcContains_start A⟩
    · refine ⟨U.start, arcContains_start U, ?_⟩
      have hU_start : U.start.val = ((v.val + k - 1) % k) * B + (u.val + 1) := by
        dsimp only [U, mkArc]
        have hnot : ¬ (k + u.val < k) := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub : k + u.val - k = u.val := by omega
        rw [hsub]; exact Nat.mod_eq_of_lt (hStart_lt u)
      have hA_start : A.start.val = j.val * B := by
        dsimp only [A, mkArc]; simp only [j.isLt, ↓reduceDIte]
      have hU_len : U.len = (k - t - 1) * B := by
        dsimp only [U, mkArc]
        have hnot : ¬ (k + u.val < k) := by omega
        simp only [hnot, ↓reduceDIte]
      have hA_len : A.len = (t + 1) * B - 1 := by
        dsimp only [A, mkArc]; simp only [j.isLt, ↓reduceDIte]
      have hge : (k - t - 1) * B ≤ cycDistFwd N U.start.val A.start.val := by
        unfold arcContains at h1; change ¬ cycDistFwd N U.start.val A.start.val < U.len at h1
        rw [hU_len] at h1; omega
      have hneq_mod : cycDistFwd N U.start.val A.start.val % B = B - (u.val + 1) := by
        rw [cycDistFwd_eq_sub U.start.isLt A.start.isLt, hU_start, hA_start]
        let c := (v.val + k - 1) % k
        change (if c * B + (u.val + 1) ≤ j.val * B then j.val * B - (c * B + (u.val + 1))
                else j.val * B + k * B - (c * B + (u.val + 1))) % B = B - (u.val + 1)
        by_cases hle : c * B + (u.val + 1) ≤ j.val * B
        · simp only [hle, ↓reduceIte]
          have hcj : c + 1 ≤ j.val := by
            apply Classical.byContradiction; intro hlt
            have h1 : j.val ≤ c := by omega
            have h2 : j.val * B ≤ c * B := Nat.mul_le_mul_right B h1
            omega
          have hrewrite : j.val * B - (c * B + (u.val + 1)) = (B - (u.val + 1)) + (j.val - c - 1) * B := by
            have h1 : (j.val - c - 1) * B + B = (j.val - c) * B := by rw [← Nat.succ_mul]; congr 1; omega
            have h2 : (j.val - c) * B = j.val * B - c * B := Nat.sub_mul j.val c B
            omega
          rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        · simp only [hle, ↓reduceIte]
          have hcj : c ≤ j.val + k - 1 := by have hc : c < k := Nat.mod_lt _ (by omega); omega
          have hrewrite : j.val * B + k * B - (c * B + (u.val + 1)) = (B - (u.val + 1)) + (j.val + k - c - 1) * B := by
            have h1 : (j.val + k - c - 1) * B + B = (j.val + k - c) * B := by rw [← Nat.succ_mul]; congr 1; omega
            have h2 : (j.val + k - c) * B = j.val * B + k * B - c * B := by rw [Nat.sub_mul, Nat.add_mul]
            omega
          rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hge2 : (k - t - 1) * B + 2 ≤ cycDistFwd N U.start.val A.start.val := by
        have hrem : 2 ≤ B - (u.val + 1) := by omega
        have hmod_ge : cycDistFwd N U.start.val A.start.val ≥
            (cycDistFwd N U.start.val A.start.val / B) * B + (cycDistFwd N U.start.val A.start.val % B) := by
          have := Nat.div_add_mod (cycDistFwd N U.start.val A.start.val) B; rw [Nat.mul_comm] at this; omega
        have hdiv : k - t - 1 ≤ cycDistFwd N U.start.val A.start.val / B := (Nat.le_div_iff_mul_le hB_pos).mpr hge
        have hmul : (k - t - 1) * B ≤ (cycDistFwd N U.start.val A.start.val / B) * B := Nat.mul_le_mul_right B hdiv
        omega
      unfold arcContains; change cycDistFwd N A.start.val U.start.val < A.len; rw [hA_len]
      have hsumN : cycDistFwd N U.start.val A.start.val + cycDistFwd N A.start.val U.start.val = N := by
        rw [cycDistFwd_eq_sub U.start.isLt A.start.isLt, cycDistFwd_eq_sub A.start.isLt U.start.isLt]
        have hne : U.start.val ≠ A.start.val := by
          intro heq
          have h0 : cycDistFwd N U.start.val A.start.val = 0 := by
            rw [cycDistFwd_eq_sub U.start.isLt A.start.isLt, heq]; simp
          omega
        split <;> split <;> omega
      have hN_eq : N = (k - t - 1) * B + (t + 1) * B := by
        dsimp only [N]; rw [← Nat.add_mul]; congr 1; omega
      omega
  -- 3. Universal-universal intersections always hold (since 2 * (k - t - 1) * B > k * B)
  have hUU_inter : ∀ u1 u2 : Fin m,
      arcIntersects N (mkArc ⟨k + u1.val, by omega⟩) (mkArc ⟨k + u2.val, by omega⟩) := by
    intro u1 u2
    let A1 := mkArc ⟨k + u1.val, by omega⟩
    let A2 := mkArc ⟨k + u2.val, by omega⟩
    have hsum : N < A1.len + A2.len := by
      have hlen : ∀ u : Fin m, (mkArc ⟨k + u.val, by omega⟩).len = (k - t - 1) * B := by
        intro u; dsimp only [mkArc]
        have hnot : ¬ (k + u.val < k) := by omega
        simp only [hnot, ↓reduceDIte]
      change N < (mkArc ⟨k + u1.val, by omega⟩).len + (mkArc ⟨k + u2.val, by omega⟩).len
      rw [hlen u1, hlen u2]
      have h1 : k + 1 ≤ (k - t - 1) + (k - t - 1) := by omega
      have h2 : (k + 1) * B ≤ ((k - t - 1) + (k - t - 1)) * B := Nat.mul_le_mul_right B h1
      rw [Nat.add_mul k 1 B, Nat.add_mul (k - t - 1) (k - t - 1) B] at h2
      dsimp only [N]; omega
    by_cases h1 : arcContains N A2 A1.start
    · exact ⟨A1.start, arcContains_start A1, h1⟩
    · refine ⟨A2.start, ?_, arcContains_start A2⟩
      unfold arcContains at h1 ⊢
      change ¬ cycDistFwd N A2.start.val A1.start.val < A2.len at h1
      change cycDistFwd N A1.start.val A2.start.val < A1.len
      rw [cycDistFwd_eq_sub A2.start.isLt A1.start.isLt] at h1
      rw [cycDistFwd_eq_sub A1.start.isLt A2.start.isLt]
      by_cases heq : A1.start.val = A2.start.val
      · simp [heq]; exact A1.hlen_pos
      · split at h1 <;> split <;> omega
  -- 4. No arc of length L1 is properly contained in an arc of length L2 ≤ L1
  have hNoProperOfLeLen : ∀ (A1 A2 : Arc N), A2.len ≤ A1.len → ¬ arcProperSub N A1 A2 := by
    intro A1 A2 hle ⟨hsub, p0, hp0A2, hp0A1⟩
    have hcard : ∀ A : Arc N, finCount N (fun p => arcContains N A p) = A.len := by
      intro A
      let rot (x : Fin N) : Fin N := ⟨(A.start.val + x.val) % N, Nat.mod_lt _ (by omega)⟩
      let rotInv (y : Fin N) : Fin N := ⟨(y.val + N - A.start.val) % N, Nat.mod_lt _ (by omega)⟩
      have hl : ∀ x : Fin N, rotInv (rot x) = x := by
        intro x; apply Fin.ext; dsimp only [rot, rotInv]
        by_cases hlt : A.start.val + x.val < N
        · rw [Nat.mod_eq_of_lt hlt]
          have : A.start.val + x.val + N - A.start.val = x.val + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
        · have hmod : (A.start.val + x.val) % N = A.start.val + x.val - N := by
            calc (A.start.val + x.val) % N = ((A.start.val + x.val - N) + N) % N := by congr 1; omega
              _ = (A.start.val + x.val - N) % N := Nat.add_mod_right _ _
              _ = A.start.val + x.val - N := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have : A.start.val + x.val - N + N - A.start.val = x.val := by omega
          rw [this, Nat.mod_eq_of_lt x.isLt]
      have hr : ∀ y : Fin N, rot (rotInv y) = y := by
        intro y; apply Fin.ext; dsimp only [rot, rotInv]
        by_cases hle' : A.start.val ≤ y.val
        · have hmod : (y.val + N - A.start.val) % N = y.val - A.start.val := by
            calc (y.val + N - A.start.val) % N = ((y.val - A.start.val) + N) % N := by congr 1; omega
              _ = (y.val - A.start.val) % N := Nat.add_mod_right _ _
              _ = y.val - A.start.val := Nat.mod_eq_of_lt (by omega)
          rw [hmod]; have : A.start.val + (y.val - A.start.val) = y.val := by omega
          rw [this, Nat.mod_eq_of_lt y.isLt]
        · have hmod : (y.val + N - A.start.val) % N = y.val + N - A.start.val := Nat.mod_eq_of_lt (by omega)
          rw [hmod]; have : A.start.val + (y.val + N - A.start.val) = y.val + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
      rw [← finCount_perm rot rotInv hl hr (fun p => arcContains N A p)]
      have heq : finCount N (fun x => arcContains N A (rot x)) = finCount N (fun x : Fin N => x.val < A.len) := by
        apply finCount_eq_of_iff; intro x; unfold arcContains
        have : ((rot x).val + N - A.start.val) % N = x.val := congrArg Fin.val (hl x); rw [this]
      rw [heq]
      have hcnt_lt : ∀ r (hr : r ≤ N), finSum r (fun i : Fin r => ind (i.val < A.len)) = min r A.len := by
        intro r hr; induction r with
        | zero => simp [finSum]
        | succ r ih =>
          simp only [finSum]; rw [ih (Nat.le_of_succ_le hr)]
          by_cases hlt : r < A.len
          · rw [ind_pos hlt]; omega
          · rw [ind_neg hlt]; omega
      unfold finCount; rw [hcnt_lt N (Nat.le_refl N)]; exact Nat.min_eq_right A.hlen_le
    have h1 := hcard A1; have h2 := hcard A2
    have hstrict : finCount N (fun p => arcContains N A1 p) + 1 ≤ finCount N (fun p => arcContains N A2 p) := by
      have hdisj : finCount N (fun p => arcContains N A1 p ∨ p = p0) =
                   finCount N (fun p => arcContains N A1 p) + finCount N (fun p => p = p0) := by
        unfold finCount; rw [← finSum_add]; apply finSum_eq_of_eq; intro p
        by_cases hp : arcContains N A1 p
        · have hne : p ≠ p0 := fun h => hp0A1 (h ▸ hp)
          rw [ind_pos (Or.inl hp), ind_pos hp, ind_neg hne]
        · by_cases hpe : p = p0
          · rw [ind_pos (Or.inr hpe), ind_neg hp, ind_pos hpe]
          · rw [ind_neg (fun h => h.elim hp hpe), ind_neg hp, ind_neg hpe]
      have hle2 : finCount N (fun p => arcContains N A1 p ∨ p = p0) ≤ finCount N (fun p => arcContains N A2 p) := by
        apply finCount_mono; intro p hp; exact hp.elim (hsub p) (fun h => h ▸ hp0A2)
      rw [hdisj, finCount_singleton] at hle2; exact hle2
    omega
  -- 5. No remaining cycle arc A_j (j ≠ v) is properly contained in any universal arc U_u!
  have hProper_implies_eq_v : ∀ (j : Fin k) (u : Fin m),
      arcProperSub N (mkArc ⟨j.val, by omega⟩) (mkArc ⟨k + u.val, by omega⟩) → j.val = v.val := by
    intro j u ⟨hsub, _⟩
    have hstart_in : arcContains N (mkArc ⟨k + u.val, by omega⟩) ⟨j.val * B, Nat.mul_lt_mul_of_pos_right j.isLt hB_pos⟩ := by
      apply hsub; rw [hArc_C]
      have h0 : (j.val * B + N - j.val * B) % N = 0 := by
        have : j.val * B + N - j.val * B = N := by omega
        rw [this, Nat.mod_self]
      rw [h0]; have : 1 * 2 ≤ (t + 1) * B := Nat.mul_le_mul (by omega) hB; omega
    let pendVal : Nat := (j.val * B + ((t + 1) * B - 2)) % N
    have hend_in : arcContains N (mkArc ⟨k + u.val, by omega⟩) ⟨pendVal, Nat.mod_lt _ (by omega)⟩ := by
      apply hsub; rw [hArc_C]; dsimp only [pendVal]
      have hlt_len : (t + 1) * B - 2 < N := by
        have : (t + 1) * B ≤ k * B := Nat.mul_le_mul_right B (by omega); dsimp only [N]; omega
      have hdist : ((j.val * B + ((t + 1) * B - 2)) % N + N - j.val * B) % N = (t + 1) * B - 2 := by
        by_cases hlt : j.val * B + ((t + 1) * B - 2) < N
        · rw [Nat.mod_eq_of_lt hlt]
          have : j.val * B + ((t + 1) * B - 2) + N - j.val * B = ((t + 1) * B - 2) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_len]
        · have hjB : j.val * B < N := Nat.mul_lt_mul_of_pos_right j.isLt hB_pos
          have hmod : (j.val * B + ((t + 1) * B - 2)) % N = j.val * B + ((t + 1) * B - 2) - N := by
            calc (j.val * B + ((t + 1) * B - 2)) % N
                = ((j.val * B + ((t + 1) * B - 2) - N) + N) % N := by congr 1; omega
              _ = (j.val * B + ((t + 1) * B - 2) - N) % N := Nat.add_mod_right _ _
              _ = j.val * B + ((t + 1) * B - 2) - N := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have : j.val * B + ((t + 1) * B - 2) - N + N - j.val * B = (t + 1) * B - 2 := by omega
          rw [this, Nat.mod_eq_of_lt hlt_len]
      rw [hdist]; have : 1 * 2 ≤ (t + 1) * B := Nat.mul_le_mul (by omega) hB; omega
    rw [hArc_U] at hstart_in hend_in
    let c := (v.val + k - 1) % k
    have hc_lt : c < k := Nat.mod_lt _ (by omega)
    let d := cycDistFwd k v.val j.val
    have hd_lt : d < k := cycDistFwd_lt (by omega)
    have hcj : cycDistFwd k c j.val = (d + 1) % k := by
      rw [cycDistFwd_eq_sub hc_lt j.isLt]
      have hd_def : d = if v.val ≤ j.val then j.val - v.val else j.val + k - v.val :=
        cycDistFwd_eq_sub hv j.isLt
      rw [hd_def]
      by_cases hb0 : v.val = 0
      · have hc_val : c = k - 1 := by dsimp only [c]; rw [hb0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hc_val, hb0]; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
        by_cases hj : j.val = k - 1
        · rw [hj]
          have hle : k - 1 ≤ k - 1 := Nat.le_refl _
          simp only [hle, ↓reduceIte]
          have hsum : k - 1 + 1 = k := by omega
          rw [hsum, Nat.mod_self]; omega
        · have hnot : ¬ (k - 1 ≤ j.val) := by omega
          simp only [hnot, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have hc_val : c = v.val - 1 := by
          dsimp only [c]
          have : v.val + k - 1 = (v.val - 1) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hc_val]
        by_cases hle : v.val ≤ j.val
        · have hle' : v.val - 1 ≤ j.val := by omega
          simp only [hle, hle', ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases heq : v.val - 1 = j.val
          · have hle' : v.val - 1 ≤ j.val := by omega
            simp only [hle, hle', ↓reduceIte]
            have hsum : j.val + k - v.val + 1 = k := by omega
            rw [hsum, Nat.mod_self]; omega
          · have hle' : ¬ (v.val - 1 ≤ j.val) := by omega
            simp only [hle, hle', ↓reduceIte]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hdist_start : (j.val * B + N - (c * B + (u.val + 1))) % N =
        if c = j.val then N - (u.val + 1) else (cycDistFwd k c j.val) * B - (u.val + 1) := by
      have hcB : c * B + (u.val + 1) < N := hStart_lt u
      have hjB : j.val * B < N := Nat.mul_lt_mul_of_pos_right j.isLt hB_pos
      change cycDistFwd N (c * B + (u.val + 1)) (j.val * B) = _
      rw [cycDistFwd_eq_sub hcB hjB]
      by_cases heq : c = j.val
      · simp only [heq, ↓reduceIte]; have hnot : ¬ (j.val * B + (u.val + 1) ≤ j.val * B) := by omega
        simp only [hnot, ↓reduceIte]; omega
      · simp only [heq, ↓reduceIte]; rw [cycDistFwd_eq_sub hc_lt j.isLt]
        by_cases hle : c ≤ j.val
        · simp only [hle, ↓reduceIte]
          have h1 : c + 1 ≤ j.val := by omega
          have h2 : c * B + B ≤ j.val * B := by
            have := Nat.mul_le_mul_right B h1; rw [Nat.succ_mul] at this; exact this
          have hle2 : c * B + (u.val + 1) ≤ j.val * B := by omega
          simp only [hle2, ↓reduceIte]; rw [Nat.sub_mul]; omega
        · simp only [hle, ↓reduceIte]
          have h1 : j.val * B < c * B := Nat.mul_lt_mul_of_pos_right (by omega) hB_pos
          have hnot2 : ¬ (c * B + (u.val + 1) ≤ j.val * B) := by omega
          simp only [hnot2, ↓reduceIte]; rw [Nat.sub_mul, Nat.add_mul]; dsimp only [N]; omega
    rw [hdist_start] at hstart_in
    have hcj_ne : c ≠ j.val := by
      intro heq; simp only [heq, ↓reduceIte] at hstart_in
      have h1 : (k - t - 1) * B + B ≤ k * B := by
        have := Nat.mul_le_mul_right B (show k - t - 1 + 1 ≤ k by omega); rw [Nat.succ_mul] at this; exact this
      dsimp only [N] at hstart_in; omega
    simp only [hcj_ne, ↓reduceIte] at hstart_in
    have hd_ne : d ≠ k - 1 := by
      intro heq
      have h0 : (d + 1) % k = 0 := by
        have : d + 1 = k := by omega
        rw [this, Nat.mod_self]
      rw [h0] at hcj; rw [cycDistFwd_eq_sub hc_lt j.isLt] at hcj; split at hcj <;> omega
    have hcj_val : cycDistFwd k c j.val = d + 1 := by rw [hcj, Nat.mod_eq_of_lt (by omega)]
    rw [hcj_val] at hstart_in
    have hd_le1 : d + 1 ≤ k - t - 1 := by
      apply Classical.byContradiction; intro hgt
      have h1 : (k - t - 1) + 1 ≤ d + 1 := by omega
      have h2 : ((k - t - 1) + 1) * B ≤ (d + 1) * B := Nat.mul_le_mul_right B h1
      rw [Nat.add_mul, Nat.one_mul] at h2; omega
    have hpend_dist : (pendVal + N - (c * B + (u.val + 1))) % N = (d + t + 2) * B - (u.val + 3) := by
      have hsum_lt : ((d + 1) * B - (u.val + 1)) + ((t + 1) * B - 2) < N := by
        have h1 : (d + 1) * B + (t + 1) * B ≤ k * B := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right B (by omega)
        dsimp only [N]; omega
      have hadd : (pendVal + N - (c * B + (u.val + 1))) % N =
          (((j.val * B + N - (c * B + (u.val + 1))) % N) + ((t + 1) * B - 2)) % N := by
        dsimp only [pendVal]
        have hU_lt : c * B + (u.val + 1) < N := hStart_lt u
        have hA_lt : j.val * B < N := Nat.mul_lt_mul_of_pos_right j.isLt hB_pos
        have hL_lt : (t + 1) * B - 2 < N := by
          have : (t + 1) * B ≤ k * B := Nat.mul_le_mul_right B (by omega); dsimp only [N]; omega
        have hmod_add : ∀ x y z : Nat, x < N → y < N → z < N →
            ((x + y) % N + N - z) % N = ((x + N - z) % N + y) % N := by
          intro x y z hx hy hz
          by_cases h1 : x + y < N
          · rw [Nat.mod_eq_of_lt h1]
            by_cases h2 : z ≤ x
            · have ha : (x + N - z) % N = x - z := by
                have : x + N - z = (x - z) + N := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hb : x + y + N - z = (x - z + y) + N := by omega
              rw [ha, hb, Nat.add_mod_right]
            · have ha : (x + N - z) % N = x + N - z := Nat.mod_eq_of_lt (by omega)
              rw [ha]; congr 1; omega
          · have hxy : (x + y) % N = x + y - N := by
              calc (x + y) % N = ((x + y - N) + N) % N := by congr 1; omega
                _ = (x + y - N) % N := Nat.add_mod_right _ _
                _ = x + y - N := Nat.mod_eq_of_lt (by omega)
            rw [hxy]
            by_cases h2 : z ≤ x
            · have ha : (x + N - z) % N = x - z := by
                have : x + N - z = (x - z) + N := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [ha]
              have hb : x - z + y = (x + y - N + N - z) := by omega
              rw [hb]
            · have ha : (x + N - z) % N = x + N - z := Nat.mod_eq_of_lt (by omega)
              rw [ha]
              have hb : x + N - z + y = (x + y - N + N - z) + N := by omega
              rw [hb, Nat.add_mod_right]
        exact hmod_add (j.val * B) ((t + 1) * B - 2) (c * B + (u.val + 1)) hA_lt hL_lt hU_lt
      rw [hadd, hdist_start]; simp only [hcj_ne, ↓reduceIte, hcj_val]; rw [Nat.mod_eq_of_lt hsum_lt]
      have hsum_eq : (d + 1) * B + (t + 1) * B = (d + t + 2) * B := by rw [← Nat.add_mul]; congr 1; omega
      have h1 : u.val + 1 ≤ (d + 1) * B := by have : 1 * B ≤ (d + 1) * B := Nat.mul_le_mul_right B (by omega); omega
      have h2 : 2 ≤ (t + 1) * B := by have : 1 * 2 ≤ (t + 1) * B := Nat.mul_le_mul (by omega) hB; omega
      omega
    rw [hpend_dist] at hend_in
    -- Therefore d < k - 2*t - 2 = 1, so d = 0, hence j.val = v.val!
    have hd0 : d = 0 := by
      apply Classical.byContradiction; intro hne0
      have h1 : k - t ≤ d + t + 2 := by omega
      have h2 : (k - t) * B ≤ (d + t + 2) * B := Nat.mul_le_mul_right B h1
      have h3 : (k - t - 1) * B + B = (k - t) * B := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    have hd_def : d = if v.val ≤ j.val then j.val - v.val else j.val + k - v.val :=
      cycDistFwd_eq_sub hv j.isLt
    rw [hd_def] at hd0
    split at hd0 <;> omega
  -- Construct CircularArcModel for deleteVertex using mkArc ∘ skipFin v!
  refine ⟨⟨N, hN, fun i => mkArc (skipFin v i), ?_⟩, ?_⟩
  · intro a b hab
    let sa := skipFin v a
    let sb := skipFin v b
    have hne : sa ≠ sb := fun h => hab (skipFin_injective v h)
    change (joinClique m (cyclePower k t)).adj sa sb ↔ arcIntersects N (mkArc sa) (mkArc sb)
    by_cases ha : sa.val < k <;> by_cases hb : sb.val < k
    · simp only [joinClique, ha, hb, ↓reduceDIte]
      have hne' : (⟨sa.val, ha⟩ : Fin k) ≠ ⟨sb.val, hb⟩ :=
        fun h => hne (Fin.ext (congrArg (fun x : Fin k => x.val) h))
      exact hCC_inter ⟨sa.val, ha⟩ ⟨sb.val, hb⟩ hne'
    · simp only [joinClique, ha, hb, ↓reduceDIte]
      refine ⟨fun _ => ?_, fun _ => trivial⟩
      let uK : Fin m := ⟨sb.val - k, by have hlt : sb.val < k + m := sb.isLt; omega⟩
      have hsb_eq : sb = ⟨k + uK.val, Nat.add_lt_add_left uK.isLt k⟩ := Fin.ext (by dsimp only [uK]; omega)
      rw [hsb_eq]; have ⟨p, hp1, hp2⟩ := hUC_inter uK ⟨sa.val, ha⟩; exact ⟨p, hp2, hp1⟩
    · simp only [joinClique, ha, ↓reduceDIte]
      refine ⟨fun _ => ?_, fun _ => hne⟩
      let uK : Fin m := ⟨sa.val - k, by have hlt : sa.val < k + m := sa.isLt; omega⟩
      have hsa_eq : sa = ⟨k + uK.val, Nat.add_lt_add_left uK.isLt k⟩ := Fin.ext (by dsimp only [uK]; omega)
      rw [hsa_eq]; exact hUC_inter uK ⟨sb.val, hb⟩
    · simp only [joinClique, ha, ↓reduceDIte]
      refine ⟨fun _ => ?_, fun _ => hne⟩
      let u1 : Fin m := ⟨sa.val - k, by have hlt : sa.val < k + m := sa.isLt; omega⟩
      let u2 : Fin m := ⟨sb.val - k, by have hlt : sb.val < k + m := sb.isLt; omega⟩
      have hsa_eq : sa = ⟨k + u1.val, Nat.add_lt_add_left u1.isLt k⟩ := Fin.ext (by dsimp only [u1]; omega)
      have hsb_eq : sb = ⟨k + u2.val, Nat.add_lt_add_left u2.isLt k⟩ := Fin.ext (by dsimp only [u2]; omega)
      rw [hsa_eq, hsb_eq]; exact hUU_inter u1 u2
  · -- Prove 0-proper: NO remaining arc is properly contained in ANY other remaining arc!
    intro a
    have hzero : finCount (k + m') (fun b => arcProperSub N (mkArc (skipFin v a)) (mkArc (skipFin v b))) = 0 := by
      apply finCount_zero_of_forall_not
      intro b
      let sa := skipFin v a
      let sb := skipFin v b
      change ¬ arcProperSub N (mkArc sa) (mkArc sb)
      by_cases ha : sa.val < k <;> by_cases hb : sb.val < k
      · apply hNoProperOfLeLen
        dsimp only [mkArc]; simp only [ha, hb, ↓reduceDIte]; exact Nat.le_refl _
      · intro hprop
        let uK : Fin m := ⟨sb.val - k, by have hlt : sb.val < k + m := sb.isLt; omega⟩
        have hsb_eq : sb = ⟨k + uK.val, Nat.add_lt_add_left uK.isLt k⟩ := Fin.ext (by dsimp only [uK]; omega)
        have hprop' : arcProperSub N (mkArc ⟨sa.val, by omega⟩) (mkArc ⟨k + uK.val, by omega⟩) := by
          rw [← hsb_eq]; exact hprop
        have heq_v := hProper_implies_eq_v ⟨sa.val, ha⟩ uK hprop'
        dsimp only [sa, skipFin] at heq_v
        by_cases hlt : a.val < v.val <;> simp only [hlt, ↓reduceIte] at heq_v <;> omega
      · apply hNoProperOfLeLen
        dsimp only [mkArc]; simp only [ha, hb, ↓reduceDIte]
        have : (t + 1) * B ≤ (k - t - 1) * B := Nat.mul_le_mul_right B (by omega)
        omega
      · apply hNoProperOfLeLen
        dsimp only [mkArc]; simp only [ha, hb, ↓reduceDIte]; exact Nat.le_refl _
    exact Nat.le_of_eq hzero

/-- Deleting a clique vertex from `joinClique (m + 1) H` yields a graph isomorphic to `joinClique m H`. -/
def deleteVertex_joinClique_right {n m : Nat} (H : SimpleGraph n)
    (v : Fin (n + (m + 1))) (hv : n ≤ v.val) :
    GraphIso (deleteVertex (joinClique (m + 1) H) v) (joinClique m H) := by
  refine ⟨fun i => i, fun i => i, fun _ => rfl, fun _ => rfl, ?_⟩
  intro a b
  unfold deleteVertex joinClique skipFin
  by_cases ha : a.val < n <;> by_cases hb : b.val < n
  · have ha' : a.val < v.val := by omega
    have hb' : b.val < v.val := by omega
    simp only [ha, hb, ha', hb', ↓reduceIte, ↓reduceDIte]
  · have ha' : a.val < v.val := by omega
    by_cases hb' : b.val < v.val
    · simp only [ha, hb, ha', hb', ↓reduceIte, ↓reduceDIte]
    · have hb_not : ¬ (b.val + 1 < n) := by omega
      simp only [ha, hb, ha', hb', hb_not, ↓reduceIte, ↓reduceDIte]
  · have hb' : b.val < v.val := by omega
    by_cases ha' : a.val < v.val
    · simp only [ha, ha', hb', ↓reduceIte, ↓reduceDIte]
      constructor
      · intro hne heq; apply hne; exact Fin.ext (congrArg (fun x : Fin (n + m) => x.val) heq)
      · intro hne heq; apply hne; exact Fin.ext (congrArg (fun x : Fin (n + (m + 1)) => x.val) heq)
    · have ha_not : ¬ (a.val + 1 < n) := by omega
      simp only [ha, ha', hb', ha_not, ↓reduceIte, ↓reduceDIte]
      constructor
      · intro _ heq; have hval := congrArg (fun x : Fin (n + m) => x.val) heq; omega
      · intro _ heq; have hval := congrArg (fun x : Fin (n + (m + 1)) => x.val) heq; dsimp only at hval; omega
  · by_cases ha' : a.val < v.val <;> by_cases hb' : b.val < v.val
    · simp only [ha, ha', hb', ↓reduceIte, ↓reduceDIte]
      constructor
      · intro hne heq; apply hne; exact Fin.ext (congrArg (fun x : Fin (n + m) => x.val) heq)
      · intro hne heq; apply hne; exact Fin.ext (congrArg (fun x : Fin (n + (m + 1)) => x.val) heq)
    · simp only [ha, ha', hb', ↓reduceIte, ↓reduceDIte]
      constructor
      · intro _ heq; have hval := congrArg (fun x : Fin (n + m) => x.val) heq; omega
      · intro _ heq; have hval := congrArg (fun x : Fin (n + (m + 1)) => x.val) heq; dsimp only at hval; omega
    · have ha_not : ¬ (a.val + 1 < n) := by omega
      simp only [ha, ha', hb', ha_not, ↓reduceIte, ↓reduceDIte]
      constructor
      · intro _ heq; have hval := congrArg (fun x : Fin (n + m) => x.val) heq; omega
      · intro _ heq; have hval := congrArg (fun x : Fin (n + (m + 1)) => x.val) heq; dsimp only at hval; omega
    · have ha_not : ¬ (a.val + 1 < n) := by omega
      simp only [ha, ha', hb', ha_not, ↓reduceIte, ↓reduceDIte]
      constructor
      · intro hne heq; apply hne; apply Fin.ext; dsimp only
        have hval := congrArg (fun x : Fin (n + m) => x.val) heq; omega
      · intro hne heq; apply hne; apply Fin.ext
        have hval := congrArg (fun x : Fin (n + (m + 1)) => x.val) heq; dsimp only at hval; omega

/-- The infinite two-parameter family `F_{q, t} := K_{(2t+3)q + 1} ∨ C_{2t+3}^t`. -/
def F_qt (q t : Nat) : SimpleGraph (((2 * t + 3) + (2 * t + 3) * q) + 1) :=
  joinClique ((2 * t + 3) * q + 1) (cyclePower (2 * t + 3) t)

/--
Theorem 3a (Infinite Family of Minimal Forbidden Induced Subgraphs for EVERY `q ≥ 0`):
For every `q ≥ 0` and every `t ≥ 0`, `F_{q,t} = K_{(2t+3)q + 1} ∨ C_{2t+3}^t`
is a minimal forbidden induced subgraph for `q`-proper circular-arc graphs.
-/
theorem F_qt_minimal_forbidden (q t : Nat) :
    IsMinimalForbiddenQPCA (F_qt q t) q := by
  constructor
  · intro h
    have hle := (joinClique_cyclePower_qpca_iff (show 2 * t + 3 ≤ 2 * t + 3 by omega)).mp h
    have h1 : 2 * t + 3 - 2 * t - 2 = 1 := by omega
    rw [h1, Nat.mul_one] at hle
    omega
  · intro v
    by_cases hv : v.val < 2 * t + 3
    · exact isQProperCA_mono (Nat.zero_le q)
        (deleteVertex_joinClique_cyclePower_left_zero_qpca v hv)
    · have hiso := deleteVertex_joinClique_right (cyclePower (2 * t + 3) t) v (by omega)
      have hq : IsQProperCA (joinClique ((2 * t + 3) * q) (cyclePower (2 * t + 3) t)) q := by
        apply (joinClique_cyclePower_qpca_iff (show 2 * t + 3 ≤ 2 * t + 3 by omega)).mpr
        have h1 : 2 * t + 3 - 2 * t - 2 = 1 := by omega
        rw [h1, Nat.mul_one]
        exact Nat.le_refl _
      exact isQProperCA_of_iso hiso hq

/--
Theorem 3b (Membership in Next Level `(q + 1)`-PCA):
Every `F_{q, t}` is a `(q + 1)`-proper circular-arc graph.
-/
theorem F_qt_in_next_level (q t : Nat) :
    IsQProperCA (F_qt q t) (q + 1) := by
  apply (joinClique_cyclePower_qpca_iff (show 2 * t + 3 ≤ 2 * t + 3 by omega)).mpr
  have h1 : 2 * t + 3 - 2 * t - 2 = 1 := by omega
  rw [h1, Nat.mul_one, Nat.mul_succ]
  omega

/--
Corollary 3c (Strict Hierarchy at Every Level `q ≥ 0`, with Infinitely Many Separators):
For every `q ≥ 0` and every `t ≥ 0`, `F_{q, t} ∈ (q + 1)-PCA \ q-PCA`.
-/
theorem qpca_strict_hierarchy (q t : Nat) :
    IsQProperCA (F_qt q t) (q + 1) ∧ ¬ IsQProperCA (F_qt q t) q :=
  ⟨F_qt_in_next_level q t, (F_qt_minimal_forbidden q t).1⟩

/-! ## Section 6: Complete Characterization of Minimal Forbidden Complete Split Graphs for `q`-PCA -/

/-- Exact `q`-PCA characterization for complete split graphs `K_m ∨ r K_1` (`r ≥ 3`). -/
theorem completeSplit_qpca_iff {q m r : Nat} (hr : 3 ≤ r) :
    IsQProperCA (completeSplit m r) q ↔ m * (r - 2) ≤ r * q := by
  unfold completeSplit
  have h := joinClique_cyclePower_qpca_iff (t := 0) (k := r) (m := m) (q := q) (by omega)
  have heq : r - 2 * 0 - 2 = r - 2 := by omega
  rw [heq] at h
  exact h

/-- Deleting an independent vertex from `K_{m'+1} ∨ (r + 1) K_1` gives `K_{m'+1} ∨ r K_1`. -/
def deleteVertex_completeSplit_left {m' r : Nat}
    (v : Fin ((r + 1) + (m' + 1))) (hv : v.val < r + 1) :
    GraphIso (deleteVertex (completeSplit (m' + 1) (r + 1)) v)
             (completeSplit (m' + 1) r) := by
  let n1 : Nat := (r + 1) + m'
  let n2 : Nat := r + (m' + 1)
  let toF (i : Fin n1) : Fin n2 := ⟨i.val, by omega⟩
  let invF (j : Fin n2) : Fin n1 := ⟨j.val, by omega⟩
  refine ⟨toF, invF, fun _ => Fin.ext rfl, fun _ => Fin.ext rfl, ?_⟩
  intro a b
  have hskip_lt : ∀ i : Fin n1, (skipFin v i).val < r + 1 ↔ i.val < r := by
    intro i; unfold skipFin
    by_cases hlt : i.val < v.val <;> simp only [hlt, ↓reduceIte] <;> omega
  change (joinClique (m' + 1) (cyclePower (r + 1) 0)).adj (skipFin v a) (skipFin v b) ↔
         (joinClique (m' + 1) (cyclePower r 0)).adj (toF a) (toF b)
  by_cases ha : a.val < r <;> by_cases hb : b.val < r
  · have hsa := (hskip_lt a).mpr ha
    have hsb := (hskip_lt b).mpr hb
    have hta : (toF a).val < r := ha
    have htb : (toF b).val < r := hb
    simp only [joinClique, hsa, hsb, hta, htb, ↓reduceDIte]
    unfold cyclePower cyclicDist
    constructor
    · intro ⟨hne, hdist⟩
      exfalso
      have hne' : (skipFin v a).val ≠ (skipFin v b).val := fun h => hne (Fin.ext h)
      have h1 : cycDistFwd (r + 1) (skipFin v a).val (skipFin v b).val =
                ((skipFin v b).val + (r + 1) - (skipFin v a).val) % (r + 1) := rfl
      have h2 : cycDistFwd (r + 1) (skipFin v b).val (skipFin v a).val =
                ((skipFin v a).val + (r + 1) - (skipFin v b).val) % (r + 1) := rfl
      rw [← h1, ← h2, cycDistFwd_eq_sub hsa hsb, cycDistFwd_eq_sub hsb hsa] at hdist
      split at hdist <;> split at hdist <;> omega
    · intro ⟨hne, hdist⟩
      exfalso
      have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
      have h1 : cycDistFwd r a.val b.val = (b.val + r - a.val) % r := rfl
      have h2 : cycDistFwd r b.val a.val = (a.val + r - b.val) % r := rfl
      rw [← h1, ← h2, cycDistFwd_eq_sub ha hb, cycDistFwd_eq_sub hb ha] at hdist
      split at hdist <;> split at hdist <;> omega
  · have hsa := (hskip_lt a).mpr ha
    have hsb : ¬ ((skipFin v b).val < r + 1) := fun h => hb ((hskip_lt b).mp h)
    have hta : (toF a).val < r := ha
    have htb : ¬ ((toF b).val < r) := hb
    simp only [joinClique, hsa, hsb, hta, htb, ↓reduceDIte]
  · have hsa : ¬ ((skipFin v a).val < r + 1) := fun h => ha ((hskip_lt a).mp h)
    have hta : ¬ ((toF a).val < r) := ha
    simp only [joinClique, hsa, hta, ↓reduceDIte]
    exact ⟨fun hne heq => hne (by
             have hab : a = b := Fin.ext (congrArg (fun x : Fin n2 => x.val) heq)
             rw [hab]),
           fun hne heq => hne (Fin.ext (congrArg (fun x : Fin n1 => x.val) (skipFin_injective v heq)))⟩
  · have hsa : ¬ ((skipFin v a).val < r + 1) := fun h => ha ((hskip_lt a).mp h)
    have hta : ¬ ((toF a).val < r) := ha
    simp only [joinClique, hsa, hta, ↓reduceDIte]
    exact ⟨fun hne heq => hne (by
             have hab : a = b := Fin.ext (congrArg (fun x : Fin n2 => x.val) heq)
             rw [hab]),
           fun hne heq => hne (Fin.ext (congrArg (fun x : Fin n1 => x.val) (skipFin_injective v heq)))⟩

/-- `K_{m'+1} ∨ 2 K_1` is always `0`-proper circular-arc (for all `m' ≥ 0`). -/
theorem completeSplit_two_zero_qpca (m' : Nat) :
    IsQProperCA (completeSplit (m' + 1) 2) 0 := by
  have hiso := deleteVertex_completeSplit_left (m' := m') (r := 2) ⟨0, by omega⟩ (Nat.zero_lt_succ 2)
  have h0 := deleteVertex_joinClique_cyclePower_left_zero_qpca (t := 0) (m' := m') ⟨0, by omega⟩ (Nat.zero_lt_succ 2)
  exact isQProperCA_of_iso
    ⟨hiso.invFun, hiso.toFun, hiso.right_inv, hiso.left_inv,
     fun u v => by have h := (hiso.map_adj (hiso.invFun u) (hiso.invFun v)).symm; rwa [hiso.right_inv, hiso.right_inv] at h⟩ h0

/--
Theorem 4 (Complete Characterization of Minimal Forbidden Complete Split Graphs for `q`-PCA):
For all `q ≥ 0`, `m' ≥ 0` (so `m = m' + 1 ≥ 1`), and `r ≥ 3`:
`K_{m'+1} ∨ r K_1` is a minimal forbidden induced subgraph for `q`-PCA if and only if
`m' + 1 = (r * q) / (r - 2) + 1` and `(r = 3 ∨ (r * q) / (r - 2) < ((r - 1) * q) / (r - 3))`.
-/
theorem completeSplit_minimal_forbidden_iff {q m' r : Nat} (hr : 3 ≤ r) :
    IsMinimalForbiddenQPCA (completeSplit (m' + 1) r) q ↔
    m' = (r * q) / (r - 2) ∧ (r = 3 ∨ (r * q) / (r - 2) < ((r - 1) * q) / (r - 3)) := by
  have hr2 : 0 < r - 2 := by omega
  have hdiv_iff : ∀ x : Nat, x * (r - 2) ≤ r * q ↔ x ≤ (r * q) / (r - 2) := by
    intro x
    rw [Nat.le_div_iff_mul_le hr2]
  constructor
  · intro ⟨hnot, hmin⟩
    have hgt : (r * q) / (r - 2) < m' + 1 := by
      apply Classical.byContradiction
      intro hle
      exact hnot ((completeSplit_qpca_iff hr).mpr ((hdiv_iff (m' + 1)).mpr (by omega)))
    -- Delete a clique vertex (e.g. last vertex r + m'): gives completeSplit m' r ∈ q-PCA!
    have hdelK := hmin ⟨r + m', Nat.lt_succ_self (r + m')⟩
    have hisoK := deleteVertex_joinClique_right (cyclePower r 0) ⟨r + m', Nat.lt_succ_self (r + m')⟩ (Nat.le_add_right r m')
    have hK_qpca : IsQProperCA (completeSplit m' r) q :=
      isQProperCA_of_iso ⟨hisoK.invFun, hisoK.toFun, hisoK.right_inv, hisoK.left_inv,
        fun u v => by have h := (hisoK.map_adj (hisoK.invFun u) (hisoK.invFun v)).symm; rwa [hisoK.right_inv, hisoK.right_inv] at h⟩ hdelK
    have hm_le : m' ≤ (r * q) / (r - 2) := (hdiv_iff m').mp ((completeSplit_qpca_iff hr).mp hK_qpca)
    have hm_eq : m' = (r * q) / (r - 2) := by omega
    refine ⟨hm_eq, ?_⟩
    by_cases hr3 : r = 3
    · left; exact hr3
    · right
      have hdelI := hmin ⟨0, by omega⟩
      have hI_qpca : IsQProperCA (completeSplit (m' + 1) (r - 1)) q := by
        cases r with
        | zero => omega
        | succ r0 =>
          have hisoI := deleteVertex_completeSplit_left (m' := m') (r := r0) ⟨0, by omega⟩ (Nat.zero_lt_succ r0)
          exact isQProperCA_of_iso
            ⟨hisoI.invFun, hisoI.toFun, hisoI.right_inv, hisoI.left_inv,
             fun u v => by have h := (hisoI.map_adj (hisoI.invFun u) (hisoI.invFun v)).symm; rwa [hisoI.right_inv, hisoI.right_inv] at h⟩ hdelI
      have hle_prev := (completeSplit_qpca_iff (show 3 ≤ r - 1 by omega)).mp hI_qpca
      have hdiv_prev : (m' + 1) ≤ ((r - 1) * q) / (r - 3) := by
        have hpos : 0 < r - 3 := by omega
        have heq3 : r - 1 - 2 = r - 3 := by omega
        rw [heq3] at hle_prev
        exact (Nat.le_div_iff_mul_le hpos).mpr hle_prev
      omega
  · intro ⟨hm_eq, hdec⟩
    constructor
    · intro h
      have hle := (hdiv_iff (m' + 1)).mp ((completeSplit_qpca_iff hr).mp h)
      omega
    · intro v
      by_cases hv : v.val < r
      · cases r with
        | zero => omega
        | succ r0 =>
          have hisoI := deleteVertex_completeSplit_left (m' := m') (r := r0) v hv
          apply isQProperCA_of_iso hisoI
          by_cases hr0 : r0 = 2
          · subst hr0
            exact isQProperCA_mono (Nat.zero_le q) (completeSplit_two_zero_qpca m')
          · have hr0_ge : 3 ≤ r0 := by omega
            apply (completeSplit_qpca_iff hr0_ge).mpr
            have hdec' : (r0 + 1) * q / (r0 + 1 - 2) < r0 * q / (r0 - 2) := by
              rcases hdec with h3 | hlt
              · omega
              · have heq1 : r0 + 1 - 1 = r0 := by omega
                have heq2 : r0 + 1 - 3 = r0 - 2 := by omega
                rw [heq1, heq2] at hlt
                exact hlt
            have hle_div : m' + 1 ≤ r0 * q / (r0 - 2) := by omega
            exact (Nat.le_div_iff_mul_le (show 0 < r0 - 2 by omega)).mp hle_div
      · have hisoK := deleteVertex_joinClique_right (cyclePower r 0) v (by omega)
        apply isQProperCA_of_iso hisoK
        exact (completeSplit_qpca_iff hr).mpr ((hdiv_iff m').mpr (by omega))

/-! ## Section 7: Strict Separation `q-PIG ⊂neq q-PCA ∩ INT` for Every `q ≥ 1` -/

/-- Discrete linear interval `[l, r]` on `{0, ..., N - 1}`. -/
structure Interval (N : Nat) where
  l : Nat
  r : Nat
  hlr : l ≤ r
  hrN : r < N

def intervalIntersects {N : Nat} (I J : Interval N) : Prop :=
  I.l ≤ J.r ∧ J.l ≤ I.r

def intervalProperSub {N : Nat} (I J : Interval N) : Prop :=
  J.l ≤ I.l ∧ I.r ≤ J.r ∧ (J.l < I.l ∨ I.r < J.r)

structure IntervalModel {n : Nat} (G : SimpleGraph n) where
  N : Nat
  hN : 1 ≤ N
  iv : Fin n → Interval N
  adj_iff : ∀ u v : Fin n, u ≠ v → (G.adj u v ↔ intervalIntersects (iv u) (iv v))

def IsIntervalGraph {n : Nat} (G : SimpleGraph n) : Prop :=
  Nonempty (IntervalModel G)

def IsQProperIntervalModel {n : Nat} {G : SimpleGraph n} (M : IntervalModel G) (q : Nat) : Prop :=
  ∀ v : Fin n, finCount n (fun u => intervalProperSub (M.iv v) (M.iv u)) ≤ q

def IsQProperInterval {n : Nat} (G : SimpleGraph n) (q : Nat) : Prop :=
  ∃ M : IntervalModel G, IsQProperIntervalModel M q

/-- `K_m ∨ 3 K_1` is always an interval graph (witnessed on `{0, 1, 2, 3, 4}`). -/
theorem completeSplit_three_isInterval (m : Nat) :
    IsIntervalGraph (completeSplit m 3) := by
  let iv (w : Fin (3 + m)) : Interval 5 :=
    if w.val = 0 then ⟨0, 0, by omega, by omega⟩
    else if w.val = 1 then ⟨2, 2, by omega, by omega⟩
    else if w.val = 2 then ⟨4, 4, by omega, by omega⟩
    else ⟨0, 4, by omega, by omega⟩
  refine ⟨⟨5, by omega, iv, ?_⟩⟩
  intro u v huv
  unfold completeSplit joinClique cyclePower cyclicDist intervalIntersects
  by_cases hu : u.val < 3 <;> by_cases hv : v.val < 3
  · simp only [hu, hv, ↓reduceDIte]
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    dsimp only [iv]
    constructor
    · intro ⟨_, hdist⟩; omega
    · intro ⟨h1, h2⟩
      have hu_cases : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by omega
      have hv_cases : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
      rcases hu_cases with h | h | h <;> rcases hv_cases with h' | h' | h' <;>
        simp [h, h'] at h1 h2 hne
  · simp only [hu, hv, ↓reduceDIte]
    dsimp only [iv]
    have hv0 : v.val ≠ 0 := by omega
    have hv1 : v.val ≠ 1 := by omega
    have hv2 : v.val ≠ 2 := by omega
    have hu_cases : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by omega
    rcases hu_cases with h | h | h <;> simp [h, hv0, hv1, hv2]
  · simp only [hu, ↓reduceDIte]
    dsimp only [iv]
    have hu0 : u.val ≠ 0 := by omega
    have hu1 : u.val ≠ 1 := by omega
    have hu2 : u.val ≠ 2 := by omega
    have hv_cases : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
    rcases hv_cases with h | h | h <;> simp [h, hu0, hu1, hu2, huv]
  · simp only [hu, ↓reduceDIte]
    dsimp only [iv]
    have hu0 : u.val ≠ 0 := by omega
    have hu1 : u.val ≠ 1 := by omega
    have hu2 : u.val ≠ 2 := by omega
    have hv0 : v.val ≠ 0 := by omega
    have hv1 : v.val ≠ 1 := by omega
    have hv2 : v.val ≠ 2 := by omega
    simp [hu0, hu1, hu2, hv0, hv1, hv2, huv]

/--
`K_{q+1} ∨ 3 K_1` is NEVER a `q`-proper interval graph (for any `q ≥ 0`):
in any linear interval model, the 3 pairwise disjoint intervals of `3 K_1` have a unique
middle interval, which is strictly contained in all `q + 1` universal intervals of `K_{q+1}`.
-/
theorem completeSplit_three_not_qProperInterval (q : Nat) :
    ¬ IsQProperInterval (completeSplit (q + 1) 3) q := by
  rintro ⟨M, hM⟩
  let v0 : Fin (3 + (q + 1)) := ⟨0, by omega⟩
  let v1 : Fin (3 + (q + 1)) := ⟨1, by omega⟩
  let v2 : Fin (3 + (q + 1)) := ⟨2, by omega⟩
  -- The three intervals I0, I1, I2 are pairwise disjoint!
  have hdisj : ∀ (a b : Fin (3 + (q + 1))), a.val < 3 → b.val < 3 → a ≠ b →
      (M.iv a).r < (M.iv b).l ∨ (M.iv b).r < (M.iv a).l := by
    intro a b ha hb hab
    have hnadj : ¬ (completeSplit (q + 1) 3).adj a b := by
      unfold completeSplit joinClique cyclePower cyclicDist
      simp only [ha, hb, ↓reduceDIte]
      intro ⟨_, hdist⟩
      have : a.val ≠ b.val := fun h => hab (Fin.ext h)
      omega
    have hninter : ¬ intervalIntersects (M.iv a) (M.iv b) := fun h => hnadj ((M.adj_iff a b hab).mpr h)
    unfold intervalIntersects at hninter
    omega
  have hv0 : v0.val < 3 := by dsimp only [v0]; omega
  have hv1 : v1.val < 3 := by dsimp only [v1]; omega
  have hv2 : v2.val < 3 := by dsimp only [v2]; omega
  have h01 := hdisj v0 v1 hv0 hv1 (by intro h; have := congrArg Fin.val h; dsimp only [v0, v1] at this; omega)
  have h02 := hdisj v0 v2 hv0 hv2 (by intro h; have := congrArg Fin.val h; dsimp only [v0, v2] at this; omega)
  have h12 := hdisj v1 v2 hv1 hv2 (by intro h; have := congrArg Fin.val h; dsimp only [v1, v2] at this; omega)
  -- Helper: if v_mid sits strictly between v_left and v_right, then every u ∈ K_{q+1} properly contains v_mid!
  have hmid_contradiction : ∀ (vl vm vr : Fin (3 + (q + 1))),
      vl.val < 3 → vm.val < 3 → vr.val < 3 →
      (M.iv vl).r < (M.iv vm).l → (M.iv vm).r < (M.iv vr).l → False := by
    intro vl vm vr hvl hvm hvr hleft hright
    have hall : ∀ u : Fin (q + 1), intervalProperSub (M.iv vm) (M.iv ⟨3 + u.val, by omega⟩) := by
      intro u
      let uK : Fin (3 + (q + 1)) := ⟨3 + u.val, by omega⟩
      have hadj_l : (completeSplit (q + 1) 3).adj vl uK := by
        unfold completeSplit joinClique; dsimp only [uK]
        have hnot : ¬ (3 + u.val < 3) := by omega
        simp only [hvl, hnot, ↓reduceDIte]
      have hadj_r : (completeSplit (q + 1) 3).adj vr uK := by
        unfold completeSplit joinClique; dsimp only [uK]
        have hnot : ¬ (3 + u.val < 3) := by omega
        simp only [hvr, hnot, ↓reduceDIte]
      have hne_l : vl ≠ uK := by intro h; have := congrArg Fin.val h; dsimp only [uK] at this; omega
      have hne_r : vr ≠ uK := by intro h; have := congrArg Fin.val h; dsimp only [uK] at this; omega
      have hil := (M.adj_iff vl uK hne_l).mp hadj_l
      have hir := (M.adj_iff vr uK hne_r).mp hadj_r
      unfold intervalIntersects at hil hir
      unfold intervalProperSub
      dsimp only [uK] at hil hir
      have hlm := (M.iv vm).hlr
      omega
    have hcnt : q + 1 ≤ finCount (3 + (q + 1)) (fun w => intervalProperSub (M.iv vm) (M.iv w)) := by
      have h1 : q + 1 = finCount (q + 1) (fun u : Fin (q + 1) => intervalProperSub (M.iv vm) (M.iv ⟨3 + u.val, by omega⟩)) := by
        unfold finCount
        have heq : finSum (q + 1) (fun u : Fin (q + 1) => ind (intervalProperSub (M.iv vm) (M.iv ⟨3 + u.val, by omega⟩))) =
                   finSum (q + 1) (fun _ => 1) :=
          finSum_eq_of_eq (fun u => ind_pos (hall u))
        rw [heq, finSum_const, Nat.mul_one]
      exact Nat.le_trans (Nat.le_of_eq h1)
        (finCount_add_le_of_finCount (fun w => intervalProperSub (M.iv vm) (M.iv w)))
    have hle := hM vm
    omega
  -- Case split on the linear order of I0, I1, I2
  have hl0 := (M.iv v0).hlr
  have hl1 := (M.iv v1).hlr
  have hl2 := (M.iv v2).hlr
  rcases h01 with h01 | h10 <;> rcases h02 with h02 | h20 <;> rcases h12 with h12 | h21
  · exact hmid_contradiction v0 v1 v2 hv0 hv1 hv2 h01 h12
  · exact hmid_contradiction v0 v2 v1 hv0 hv2 hv1 h02 h21
  · omega
  · exact hmid_contradiction v2 v0 v1 hv2 hv0 hv1 h20 h01
  · exact hmid_contradiction v1 v0 v2 hv1 hv0 hv2 h10 h02
  · omega
  · exact hmid_contradiction v1 v2 v0 hv1 hv2 hv0 h12 h20
  · exact hmid_contradiction v2 v1 v0 hv2 hv1 hv0 h21 h10

/--
Theorem 5 (Strict Separation `q-PIG ⊂neq q-PCA ∩ INT` for Every `q ≥ 1`):
Unlike `q = 0` (where proper circular-arc interval graphs coincide with proper interval graphs),
for every `q ≥ 1` the graph `K_{q+1} ∨ 3 K_1` is an interval graph and a `q`-proper circular-arc
graph, yet NOT a `q`-proper interval graph.
-/
theorem qpca_strictly_contains_qpig_on_interval {q : Nat} (hq : 1 ≤ q) :
    IsIntervalGraph (completeSplit (q + 1) 3) ∧
    IsQProperCA (completeSplit (q + 1) 3) q ∧
    ¬ IsQProperInterval (completeSplit (q + 1) 3) q := by
  refine ⟨completeSplit_three_isInterval (q + 1), ?_, completeSplit_three_not_qProperInterval q⟩
  apply (completeSplit_qpca_iff (show 3 ≤ 3 by omega)).mpr
  omega

end QProperCircularArc

#print axioms QProperCircularArc.universal_clique_containment_bound
#print axioms QProperCircularArc.joinClique_cyclePower_qpca_iff
#print axioms QProperCircularArc.F_qt_minimal_forbidden
#print axioms QProperCircularArc.F_qt_in_next_level
#print axioms QProperCircularArc.qpca_strict_hierarchy
#print axioms QProperCircularArc.completeSplit_minimal_forbidden_iff
#print axioms QProperCircularArc.qpca_strictly_contains_qpig_on_interval

