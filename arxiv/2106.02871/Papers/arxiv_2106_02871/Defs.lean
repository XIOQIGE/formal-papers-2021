module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeniy Vodolazskiy, "Discrete Frechet
   distance for closed curves", arXiv:2106.02871, https://arxiv.org/abs/2106.02871. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Chain
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.Bounds.Defs

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Ring

/-!
# Problem Formulation: Discrete Fréchet Distance for Open and Closed Curves

This module formalizes Section 2 of Evgeniy Vodolazskiy,
*Discrete Frechet distance for closed curves* (`arXiv:2106.02871`), covering:

* Couplings between finite point sequences `U : Fin m → M` and `V : Fin n → M` in a
  pseudo-metric space `(M, dist)`, with strict monotone steps in `{(1, 0), (0, 1), (1, 1)}`.
* Definition 1 (`main.tex:200-205`, Eiter–Mannila 1994): the discrete Fréchet distance
  `discreteFrechetDist U V = min_{L ∈ C(U, V)} ‖L‖`.
* Definition 2 (`main.tex:212-216`): cyclic shifts `cyclicShift U s` of a sequence `U`.
* Definition 3 (`main.tex:221-227`): the discrete Fréchet distance between closed sequences
  `closedDiscreteFrechetDist U V = min_{s_U ≤ m} min_{s_V ≤ n} δ_{dF}(S(U, s_U), S(V, s_V))`.

## Main definitions

* `CouplingStep`: a single valid monotone step `(1, 0)`, `(0, 1)`, or `(1, 1)` on `Fin m × Fin n`.
* `Coupling`: a valid coupling between sequences of lengths `m` and `n`.
* `couplingCost`: the length `‖L‖ = max_{(a, b) ∈ L} dist (U a) (V b)` of a coupling `L`.
* `discreteFrechetDist`: the discrete Fréchet distance `δ_{dF}(U, V)` (Definition 1).
* `cyclicShift`: the cyclic shift `S(U, s)` of a sequence `U` by `s` positions (Definition 2).
* `closedDiscreteFrechetDist`: the closed discrete Fréchet distance `δ_{dcF}(U, V)`
  (Definition 3).

## Main results

* `Coupling.nodup`: every coupling consists of distinct index pairs.
* `isLeast_discreteFrechetDist`: `discreteFrechetDist U V` is achieved as the least coupling cost.
* `discreteFrechetDist_nonneg`, `discreteFrechetDist_self`, `discreteFrechetDist_symm`:
  basic metric properties of the open discrete Fréchet distance.
* `cyclicShift_apply_eq_ite`: agreement of `cyclicShift` with the piecewise formula in
  Definition 2 (`main.tex:215`).
* `isLeast_closedDiscreteFrechetDist`: `closedDiscreteFrechetDist U V` is achieved as the least
  shifted discrete Fréchet distance over `sU ≤ m` and `sV ≤ n`.
* `closedDiscreteFrechetDist_le_iff`: threshold characterization of `δ_{dcF}(U, V) ≤ r`.
* `closedDiscreteFrechetDist_symm`, `closedDiscreteFrechetDist_cyclicShift_left`,
  `closedDiscreteFrechetDist_cyclicShift_right`: symmetry and cyclic-shift invariance.
-/

public section

namespace Papers.arxiv_2106_02871

/-- Maximum element of a nonempty list in a linear order. -/
def listMax {α : Type*} [LinearOrder α] : (l : List α) → l ≠ [] → α
  | [x], _ => x
  | x :: y :: rest, _ => max x (listMax (y :: rest) (List.cons_ne_nil _ _))

/-- The maximum of a nonempty list belongs to the list. -/
theorem listMax_mem {α : Type*} [LinearOrder α] :
    ∀ (l : List α) (hl : l ≠ []), listMax l hl ∈ l
  | [_], _ => List.mem_singleton_self _
  | x :: y :: rest, _ => by
    unfold listMax
    rcases max_choice x (listMax (y :: rest) (List.cons_ne_nil _ _)) with h | h
    · rw [h]
      exact List.mem_cons_self
    · rw [h]
      exact List.mem_cons_of_mem x (listMax_mem (y :: rest) (List.cons_ne_nil _ _))

/-- Every element of a nonempty list is at most its maximum. -/
theorem le_listMax {α : Type*} [LinearOrder α] :
    ∀ (l : List α) (hl : l ≠ []) (x : α), x ∈ l → x ≤ listMax l hl := by
  intro l hl x hx
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx
      exact le_rfl
    | cons b rest =>
      unfold listMax
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_max_left _ _
      · exact (ih (List.cons_ne_nil _ _) hx').trans (le_max_right _ _)

/-- The maximum of a nonempty list is at most `c` iff every element of the list is at most `c`. -/
theorem listMax_le_iff {α : Type*} [LinearOrder α] (l : List α) (hl : l ≠ []) (c : α) :
    listMax l hl ≤ c ↔ ∀ x ∈ l, x ≤ c := by
  constructor
  · intro h x hx
    exact (le_listMax l hl x hx).trans h
  · intro h
    exact h _ (listMax_mem l hl)

/-- Monotonicity of `listMax` under elementwise subset inclusion. -/
theorem listMax_le_listMax_of_subset {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    listMax l₁ h₁ ≤ listMax l₂ h₂ :=
  (listMax_le_iff l₁ h₁ _).mpr fun x hx ↦ le_listMax l₂ h₂ x (hsub x hx)

/-! ### Couplings and Open Discrete Fréchet Distance (Definition 1) -/

/-- A single monotone step between consecutive pairs in a coupling: each coordinate advances by
`0` or `1`, and at least one coordinate advances by `1` (so consecutive pairs are distinct). -/
def CouplingStep {m n : ℕ} (p q : Fin m × Fin n) : Prop :=
  (q.1.val = p.1.val ∨ q.1.val = p.1.val + 1) ∧
  (q.2.val = p.2.val ∨ q.2.val = p.2.val + 1) ∧
  q ≠ p

/-- Characterization of `CouplingStep`. -/
theorem couplingStep_iff {m n : ℕ} (p q : Fin m × Fin n) :
    CouplingStep p q ↔
      (q.1.val = p.1.val ∨ q.1.val = p.1.val + 1) ∧
      (q.2.val = p.2.val ∨ q.2.val = p.2.val + 1) ∧
      q ≠ p := by
  rfl

/-- A coupling step strictly increases the coordinate sum `p.1.val + p.2.val`. -/
theorem CouplingStep.sum_lt {m n : ℕ} {p q : Fin m × Fin n} (h : CouplingStep p q) :
    p.1.val + p.2.val < q.1.val + q.2.val := by
  rcases h with ⟨h1, h2, hne⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exfalso
    apply hne
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · omega
  · omega
  · omega

/-- Swapping coordinates preserves `CouplingStep`. -/
theorem CouplingStep.swap {m n : ℕ} {p q : Fin m × Fin n} (h : CouplingStep p q) :
    CouplingStep p.swap q.swap := by
  rcases h with ⟨h1, h2, hne⟩
  refine ⟨h2, h1, ?_⟩
  intro hswap
  exact hne (Prod.swap_injective hswap)

/-- A coupling of two sequences of lengths `m` and `n` (`main.tex:189-199`): a nonempty chain of
monotone steps starting at `(0, 0)` and ending at `(m - 1, n - 1)`. -/
@[ext]
structure Coupling (m n : ℕ) where
  /-- Sequence of index pairs `(a_t, b_t)` in `Fin m × Fin n`. -/
  pairs : List (Fin m × Fin n)
  /-- A coupling has at least one pair. -/
  nonempty : pairs ≠ []
  /-- First coordinate starts at index `0` (`a_1 = 1` in 1-based indexing). -/
  head_fst : (pairs.head nonempty).1.val = 0
  /-- Second coordinate starts at index `0` (`b_1 = 1` in 1-based indexing). -/
  head_snd : (pairs.head nonempty).2.val = 0
  /-- First coordinate ends at index `m - 1` (`a_l = m` in 1-based indexing). -/
  last_fst : (pairs.getLast nonempty).1.val + 1 = m
  /-- Second coordinate ends at index `n - 1` (`b_l = n` in 1-based indexing). -/
  last_snd : (pairs.getLast nonempty).2.val + 1 = n
  /-- Consecutive pairs advance monotonically by `(1, 0)`, `(0, 1)`, or `(1, 1)`. -/
  isChain : pairs.IsChain CouplingStep

/-- Every coupling consists of pairwise distinct pairs (`main.tex:193`). -/
theorem Coupling.nodup {m n : ℕ} (L : Coupling m n) : L.pairs.Nodup := by
  have hlt : L.pairs.IsChain (fun p q : Fin m × Fin n ↦ p.1.val + p.2.val < q.1.val + q.2.val) :=
    L.isChain.imp fun _ _ h ↦ h.sum_lt
  have hpair : L.pairs.Pairwise (fun p q : Fin m × Fin n ↦ p.1.val + p.2.val < q.1.val + q.2.val) :=
    List.isChain_iff_pairwise.mp hlt
  exact hpair.imp fun h heq ↦ (heq ▸ h).false

/-- Swapping the two coordinates of a coupling yields a coupling between the reversed sequences. -/
def Coupling.swap {m n : ℕ} (L : Coupling m n) : Coupling n m where
  pairs := L.pairs.map Prod.swap
  nonempty := by simp [L.nonempty]
  head_fst := by
    have h := L.head_snd
    simpa [List.head_map] using h
  head_snd := by
    have h := L.head_fst
    simpa [List.head_map] using h
  last_fst := by
    have h := L.last_snd
    simpa [List.getLast_map] using h
  last_snd := by
    have h := L.last_fst
    simpa [List.getLast_map] using h
  isChain := List.isChain_map Prod.swap |>.mpr (L.isChain.imp fun _ _ h ↦ h.swap)

private def rowPairs (m n : ℕ) (hn : 0 < n) : List (Fin m × Fin n) :=
  (List.finRange m).map fun i ↦ (i, ⟨0, hn⟩)

private def colPairs (m n : ℕ) (hm : 0 < m) : List (Fin m × Fin n) :=
  (List.finRange n).tail.map fun j ↦ (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, j)

private lemma isChain_finRange_succ (k : ℕ) :
    (List.finRange k).IsChain (fun a b : Fin k ↦ b.val = a.val + 1) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.getElem_finRange, Fin.val_cast]

private lemma rowPairs_nonempty {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    rowPairs m n hn ≠ [] := by
  simp [rowPairs, List.finRange_eq_nil_iff, hm.ne']

private lemma rowPairs_head {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (rowPairs m n hn).head (rowPairs_nonempty hm hn) = (⟨0, hm⟩, ⟨0, hn⟩) := by
  have hlen : 0 < (rowPairs m n hn).length := List.length_pos_iff.mpr (rowPairs_nonempty hm hn)
  rw [List.head_eq_getElem_zero]
  simp [rowPairs]

private lemma rowPairs_getLast {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (rowPairs m n hn).getLast (rowPairs_nonempty hm hn) =
      (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, ⟨0, hn⟩) := by
  rw [List.getLast_eq_getElem]
  simp [rowPairs]

private lemma rowPairs_isChain {m n : ℕ} (hn : 0 < n) :
    (rowPairs m n hn).IsChain CouplingStep := by
  rw [rowPairs, List.isChain_map]
  refine (isChain_finRange_succ m).imp fun a b h ↦ ?_
  refine ⟨Or.inr h, Or.inl rfl, ?_⟩
  intro heq
  have : b.val = a.val := congrArg (fun p : Fin m × Fin n ↦ p.1.val) heq
  omega

private lemma colPairs_isChain {m n : ℕ} (hm : 0 < m) :
    (colPairs m n hm).IsChain CouplingStep := by
  rw [colPairs, List.isChain_map]
  have htail : (List.finRange n).tail.IsChain (fun a b : Fin n ↦ b.val = a.val + 1) :=
    (isChain_finRange_succ n).tail
  refine htail.imp fun a b h ↦ ?_
  refine ⟨Or.inl rfl, Or.inr h, ?_⟩
  intro heq
  have : b.val = a.val := congrArg (fun p : Fin m × Fin n ↦ p.2.val) heq
  omega

/-- Canonical right-then-up coupling from `(0, 0)` to `(m - 1, n - 1)`. -/
def canonicalCoupling {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : Coupling m n where
  pairs := rowPairs m n hn ++ colPairs m n hm
  nonempty := List.append_ne_nil_of_left_ne_nil (rowPairs_nonempty hm hn) _
  head_fst := by
    rw [List.head_append_of_ne_nil (rowPairs_nonempty hm hn), rowPairs_head hm hn]
  head_snd := by
    rw [List.head_append_of_ne_nil (rowPairs_nonempty hm hn), rowPairs_head hm hn]
  last_fst := by
    cases hcol : colPairs m n hm with
    | nil =>
      simp only [List.append_nil]
      rw [rowPairs_getLast hm hn]
      dsimp only
      omega
    | cons c cs =>
      rw [List.getLast_append_of_ne_nil _ (by simp)]
      have hmem : (c :: cs).getLast (List.cons_ne_nil _ _) ∈ colPairs m n hm := by
        rw [hcol]
        exact List.getLast_mem _
      rw [colPairs, List.mem_map] at hmem
      rcases hmem with ⟨j, _, hj⟩
      rw [← hj]
      dsimp only
      omega
  last_snd := by
    cases hcol : colPairs m n hm with
    | nil =>
      have hn1 : n = 1 := by
        have hlen : (colPairs m n hm).length = 0 := by rw [hcol]; rfl
        simp only [colPairs, List.length_map, List.length_tail, List.length_finRange] at hlen
        omega
      simp only [List.append_nil]
      rw [rowPairs_getLast hm hn]
      dsimp only
      omega
    | cons c cs =>
      rw [List.getLast_append_of_ne_nil _ (by simp)]
      have hne : colPairs m n hm ≠ [] := by rw [hcol]; exact List.cons_ne_nil _ _
      have hge2 : 2 ≤ n := by
        have hlen : 0 < (colPairs m n hm).length := List.length_pos_iff.mpr hne
        simp only [colPairs, List.length_map, List.length_tail, List.length_finRange] at hlen
        omega
      have hlast : (c :: cs).getLast (List.cons_ne_nil _ _) =
          (colPairs m n hm).getLast hne := by
        simp [hcol]
      rw [hlast, List.getLast_eq_getElem]
      simp only [colPairs, List.length_map, List.length_tail, List.length_finRange,
        List.getElem_map, List.getElem_tail, List.getElem_finRange, Fin.val_cast]
      omega
  isChain := by
    rw [List.isChain_append]
    refine ⟨rowPairs_isChain hn, colPairs_isChain hm, fun x hx y hy ↦ ?_⟩
    rw [List.getLast?_eq_some_getLast (rowPairs_nonempty hm hn), Option.mem_def,
      Option.some.injEq] at hx
    subst hx
    rw [rowPairs_getLast hm hn]
    have hne : colPairs m n hm ≠ [] := by
      intro hempty
      rw [hempty] at hy
      simp at hy
    have hge2 : 2 ≤ n := by
      have hlen : 0 < (colPairs m n hm).length := List.length_pos_iff.mpr hne
      simp only [colPairs, List.length_map, List.length_tail, List.length_finRange] at hlen
      omega
    rw [List.head?_eq_some_head hne, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have hhead : (colPairs m n hm).head hne =
        (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, ⟨1, hge2⟩) := by
      rw [List.head_eq_getElem_zero]
      simp [colPairs]
    rw [hhead]
    refine ⟨Or.inl rfl, Or.inr rfl, ?_⟩
    intro heq
    have : (1 : ℕ) = 0 := congrArg (fun p : Fin m × Fin n ↦ p.2.val) heq
    omega

/-- The diagonal coupling between two sequences of the same positive length `m`. -/
def diagCoupling {m : ℕ} (hm : 0 < m) : Coupling m m where
  pairs := (List.finRange m).map fun i ↦ (i, i)
  nonempty := by simp [List.finRange_eq_nil_iff, hm.ne']
  head_fst := by
    rw [List.head_eq_getElem_zero]
    simp
  head_snd := by
    rw [List.head_eq_getElem_zero]
    simp
  last_fst := by
    rw [List.getLast_eq_getElem]
    simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
      Fin.val_cast]
    omega
  last_snd := by
    rw [List.getLast_eq_getElem]
    simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
      Fin.val_cast]
    omega
  isChain := by
    rw [List.isChain_map]
    refine (isChain_finRange_succ m).imp fun a b h ↦ ⟨Or.inr h, Or.inr h, ?_⟩
    intro heq
    have hba : b.val = a.val := congrArg Fin.val (Prod.mk.inj heq).1
    rw [h] at hba
    exact Nat.succ_ne_self a.val hba

/-- The length `‖L‖ = max_{(a, b) ∈ L} dist (U a) (V b)` of a coupling `L` (`main.tex:195-198`). -/
noncomputable def couplingCost {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (L : Coupling m n) : ℝ :=
  listMax (L.pairs.map fun p ↦ dist (U p.1) (V p.2)) (by simp [L.nonempty])

/-- Every pair in `L` has distance at most `couplingCost U V L`. -/
theorem dist_le_couplingCost {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (L : Coupling m n) {p : Fin m × Fin n}
    (hp : p ∈ L.pairs) : dist (U p.1) (V p.2) ≤ couplingCost U V L :=
  le_listMax _ _ _ (List.mem_map_of_mem hp)

/-- The coupling cost is achieved at some pair in `L`. -/
theorem exists_mem_couplingCost_eq {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (L : Coupling m n) :
    ∃ p ∈ L.pairs, dist (U p.1) (V p.2) = couplingCost U V L := by
  have hmem := listMax_mem (L.pairs.map fun p ↦ dist (U p.1) (V p.2)) (by simp [L.nonempty])
  exact List.mem_map.mp hmem

/-- `couplingCost U V L ≤ r` iff every pair `(a, b) ∈ L` has `dist (U a) (V b) ≤ r`. -/
theorem couplingCost_le_iff {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (L : Coupling m n) (r : ℝ) :
    couplingCost U V L ≤ r ↔ ∀ p ∈ L.pairs, dist (U p.1) (V p.2) ≤ r := by
  unfold couplingCost
  rw [listMax_le_iff]
  constructor
  · intro h p hp
    exact h _ (List.mem_map_of_mem hp)
  · intro h x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact h p hp

/-- The coupling cost is nonnegative. -/
theorem couplingCost_nonneg {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (L : Coupling m n) : 0 ≤ couplingCost U V L := by
  rcases exists_mem_couplingCost_eq U V L with ⟨p, _, hp⟩
  rw [← hp]
  exact dist_nonneg

/-- Swapping the sequences and the coupling leaves the coupling cost unchanged. -/
@[simp]
theorem couplingCost_swap {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (L : Coupling m n) :
    couplingCost V U L.swap = couplingCost U V L := by
  apply le_antisymm
  · rw [couplingCost_le_iff]
    intro p hp
    simp only [Coupling.swap, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    simpa [dist_comm] using dist_le_couplingCost U V L hq
  · rw [couplingCost_le_iff]
    intro q hq
    have hmem : q.swap ∈ L.swap.pairs := List.mem_map_of_mem hq
    simpa [dist_comm] using dist_le_couplingCost V U L.swap hmem

/-- **Definition 1** (`main.tex:200-205`, Eiter–Mannila 1994): the discrete Fréchet distance
`δ_{dF}(U, V) = min_{L ∈ C(U, V)} ‖L‖` between two finite sequences in a pseudo-metric space. -/
noncomputable def discreteFrechetDist {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) : ℝ :=
  sInf { r : ℝ | ∃ L : Coupling m n, couplingCost U V L = r }

private lemma finite_couplingCosts {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) :
    ({ r : ℝ | ∃ L : Coupling m n, couplingCost U V L = r }).Finite := by
  have hsub : { r : ℝ | ∃ L : Coupling m n, couplingCost U V L = r } ⊆
      Set.range (fun p : Fin m × Fin n ↦ dist (U p.1) (V p.2)) := by
    rintro r ⟨L, rfl⟩
    rcases exists_mem_couplingCost_eq U V L with ⟨p, _, hp⟩
    exact ⟨p, hp⟩
  exact (Set.finite_range _).subset hsub

private lemma isLeast_sInf_of_finite_nonempty {s : Set ℝ} (hfin : s.Finite) (hne : s.Nonempty) :
    IsLeast s (sInf s) := by
  classical
  have hne' : hfin.toFinset.Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  have hleast : IsLeast s (hfin.toFinset.min' hne') := by
    refine ⟨hfin.mem_toFinset.mp (Finset.min'_mem _ hne'), fun x hx ↦ ?_⟩
    exact Finset.min'_le _ x (hfin.mem_toFinset.mpr hx)
  simpa [hleast.csInf_eq] using hleast

/-- For nonempty sequences (`0 < m`, `0 < n`), `discreteFrechetDist U V` is the minimum of all
coupling costs (achieved by some optimal coupling). -/
theorem isLeast_discreteFrechetDist {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) :
    IsLeast { r : ℝ | ∃ L : Coupling m n, couplingCost U V L = r }
      (discreteFrechetDist U V) := by
  have hne : ({ r : ℝ | ∃ L : Coupling m n, couplingCost U V L = r }).Nonempty :=
    ⟨couplingCost U V (canonicalCoupling hm hn), canonicalCoupling hm hn, rfl⟩
  exact isLeast_sInf_of_finite_nonempty (finite_couplingCosts U V) hne

/-- `discreteFrechetDist U V` is at most the cost of any coupling `L`. -/
theorem discreteFrechetDist_le_couplingCost {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (L : Coupling m n) :
    discreteFrechetDist U V ≤ couplingCost U V L :=
  csInf_le (finite_couplingCosts U V).bddBelow ⟨L, rfl⟩

/-- Threshold characterization: `δ_{dF}(U, V) ≤ r` iff there exists a coupling of cost `≤ r`. -/
theorem discreteFrechetDist_le_iff {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) (r : ℝ) :
    discreteFrechetDist U V ≤ r ↔ ∃ L : Coupling m n, couplingCost U V L ≤ r := by
  constructor
  · intro h
    rcases (isLeast_discreteFrechetDist hm hn U V).1 with ⟨L, hL⟩
    exact ⟨L, hL.le.trans h⟩
  · rintro ⟨L, hL⟩
    exact (discreteFrechetDist_le_couplingCost U V L).trans hL

/-- The discrete Fréchet distance is nonnegative. -/
theorem discreteFrechetDist_nonneg {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) :
    0 ≤ discreteFrechetDist U V := by
  rcases (isLeast_discreteFrechetDist hm hn U V).1 with ⟨L, hL⟩
  rw [← hL]
  exact couplingCost_nonneg U V L

/-- The discrete Fréchet distance from a nonempty sequence to itself is zero. -/
theorem discreteFrechetDist_self {M : Type*} [PseudoMetricSpace M] {m : ℕ}
    (hm : 0 < m) (U : Fin m → M) : discreteFrechetDist U U = 0 := by
  apply le_antisymm _ (discreteFrechetDist_nonneg hm hm U U)
  refine (discreteFrechetDist_le_couplingCost U U (diagCoupling hm)).trans ?_
  rw [couplingCost_le_iff]
  intro p hp
  simp only [diagCoupling, List.mem_map] at hp
  rcases hp with ⟨i, _, rfl⟩
  simp

/-- The discrete Fréchet distance is symmetric. -/
theorem discreteFrechetDist_symm {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) :
    discreteFrechetDist U V = discreteFrechetDist V U := by
  unfold discreteFrechetDist
  congr 1
  ext r
  constructor
  · rintro ⟨L, rfl⟩
    exact ⟨L.swap, couplingCost_swap U V L⟩
  · rintro ⟨L, rfl⟩
    exact ⟨L.swap, couplingCost_swap V U L⟩

/-! ### Cyclic Shifts and Closed Discrete Fréchet Distance (Definitions 2 & 3) -/

/-- **Definition 2** (`main.tex:212-216`): the cyclic shift `S(U, s)` of a sequence `U` by `s`
positions. -/
def cyclicShift {M : Type*} {m : ℕ} (U : Fin m → M) (s : ℕ) : Fin m → M :=
  fun i ↦ U ⟨(i.val + s) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Pointwise evaluation of `cyclicShift U s`. -/
theorem cyclicShift_apply {M : Type*} {m : ℕ} (U : Fin m → M) (s : ℕ) (i : Fin m) :
    cyclicShift U s i = U ⟨(i.val + s) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  rfl

/-- Agreement of `cyclicShift` with the piecewise formula in Definition 2 (`main.tex:215`):
for `s ≤ m`, `u'_i = u_{i+s}` when `i + s < m` and `u'_i = u_{i+s-m}` when `i + s ≥ m`
(in 0-based indexing). -/
theorem cyclicShift_apply_eq_ite {M : Type*} {m : ℕ} (U : Fin m → M) {s : ℕ} (hs : s ≤ m)
    (i : Fin m) :
    cyclicShift U s i =
      if h : i.val + s < m then U ⟨i.val + s, h⟩
      else U ⟨i.val + s - m, by omega⟩ := by
  unfold cyclicShift
  split_ifs with h
  · congr 1
    exact Fin.ext (Nat.mod_eq_of_lt h)
  · congr 1
    apply Fin.ext
    dsimp only
    have hlt : i.val + s - m < m := by omega
    have hge : m ≤ i.val + s := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]

/-- Shifting by `0` leaves a sequence unchanged. -/
@[simp]
theorem cyclicShift_zero {M : Type*} {m : ℕ} (U : Fin m → M) : cyclicShift U 0 = U := by
  funext i
  simp [cyclicShift, Nat.mod_eq_of_lt i.isLt]

/-- Shifting by `m` leaves a sequence of length `m` unchanged. -/
@[simp]
theorem cyclicShift_self {M : Type*} {m : ℕ} (U : Fin m → M) : cyclicShift U m = U := by
  funext i
  simp [cyclicShift, Nat.mod_eq_of_lt i.isLt]

/-- Cyclic shifts compose additively: `S(S(U, s₁), s₂) = S(U, s₁ + s₂)`. -/
theorem cyclicShift_cyclicShift {M : Type*} {m : ℕ} (U : Fin m → M) (s₁ s₂ : ℕ) :
    cyclicShift (cyclicShift U s₁) s₂ = cyclicShift U (s₁ + s₂) := by
  funext i
  simp only [cyclicShift]
  congr 1
  apply Fin.ext
  have : ((i.val + s₂) % m + s₁) % m = (i.val + (s₁ + s₂)) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    ring_nf
  exact this

/-- Shifting depends only on `s % m`. -/
theorem cyclicShift_mod {M : Type*} {m : ℕ} (U : Fin m → M) (s : ℕ) :
    cyclicShift U (s % m) = cyclicShift U s := by
  funext i
  simp only [cyclicShift]
  congr 1
  apply Fin.ext
  dsimp only
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- **Definition 3** (`main.tex:221-227`): the discrete Fréchet distance between closed sequences
`U` and `V`, minimizing `δ_{dF}(S(U, s_U), S(V, s_V))` over all cyclic shifts
`s_U ∈ {0, ..., m}` and `s_V ∈ {0, ..., n}`. -/
noncomputable def closedDiscreteFrechetDist {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) : ℝ :=
  sInf { r : ℝ | ∃ sU ≤ m, ∃ sV ≤ n,
    discreteFrechetDist (cyclicShift U sU) (cyclicShift V sV) = r }

private lemma finite_closedShiftDists {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) :
    ({ r : ℝ | ∃ sU ≤ m, ∃ sV ≤ n,
      discreteFrechetDist (cyclicShift U sU) (cyclicShift V sV) = r }).Finite := by
  have hsub : { r : ℝ | ∃ sU ≤ m, ∃ sV ≤ n,
      discreteFrechetDist (cyclicShift U sU) (cyclicShift V sV) = r } ⊆
      Set.range (fun p : Fin (m + 1) × Fin (n + 1) ↦
        discreteFrechetDist (cyclicShift U p.1.val) (cyclicShift V p.2.val)) := by
    rintro r ⟨sU, hsU, sV, hsV, rfl⟩
    exact ⟨(⟨sU, Nat.lt_succ_of_le hsU⟩, ⟨sV, Nat.lt_succ_of_le hsV⟩), rfl⟩
  exact (Set.finite_range _).subset hsub

/-- `closedDiscreteFrechetDist U V` is achieved as the minimum shifted discrete Fréchet distance
over `sU ≤ m` and `sV ≤ n`. -/
theorem isLeast_closedDiscreteFrechetDist {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) :
    IsLeast { r : ℝ | ∃ sU ≤ m, ∃ sV ≤ n,
      discreteFrechetDist (cyclicShift U sU) (cyclicShift V sV) = r }
      (closedDiscreteFrechetDist U V) := by
  have hne : ({ r : ℝ | ∃ sU ≤ m, ∃ sV ≤ n,
      discreteFrechetDist (cyclicShift U sU) (cyclicShift V sV) = r }).Nonempty :=
    ⟨discreteFrechetDist (cyclicShift U 0) (cyclicShift V 0), 0, Nat.zero_le _, 0,
      Nat.zero_le _, rfl⟩
  exact isLeast_sInf_of_finite_nonempty (finite_closedShiftDists U V) hne

/-- `closedDiscreteFrechetDist U V` is at most `discreteFrechetDist (cyclicShift U sU)
(cyclicShift V sV)` for any cyclic shifts `sU, sV : ℕ`. -/
theorem closedDiscreteFrechetDist_le_shifted {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) (sU sV : ℕ) :
    closedDiscreteFrechetDist U V ≤
      discreteFrechetDist (cyclicShift U sU) (cyclicShift V sV) := by
  rw [← cyclicShift_mod U sU, ← cyclicShift_mod V sV]
  exact (isLeast_closedDiscreteFrechetDist U V).2
    ⟨sU % m, (Nat.mod_lt sU hm).le, sV % n, (Nat.mod_lt sV hn).le, rfl⟩

/-- `closedDiscreteFrechetDist U V ≤ discreteFrechetDist U V`. -/
theorem closedDiscreteFrechetDist_le_open {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) :
    closedDiscreteFrechetDist U V ≤ discreteFrechetDist U V := by
  have h := (isLeast_closedDiscreteFrechetDist U V).2
    ⟨0, Nat.zero_le _, 0, Nat.zero_le _, rfl⟩
  simpa using h

/-- Threshold characterization: `δ_{dcF}(U, V) ≤ r` iff there exist shifts `sU, sV` and a
coupling between `S(U, sU)` and `S(V, sV)` of cost at most `r`. -/
theorem closedDiscreteFrechetDist_le_iff {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) (r : ℝ) :
    closedDiscreteFrechetDist U V ≤ r ↔
      ∃ (sU : Fin m) (sV : Fin n) (L : Coupling m n),
        couplingCost (cyclicShift U sU.val) (cyclicShift V sV.val) L ≤ r := by
  constructor
  · intro h
    rcases (isLeast_closedDiscreteFrechetDist U V).1 with ⟨sU, _, sV, _, hEq⟩
    have hd : discreteFrechetDist (cyclicShift U (sU % m)) (cyclicShift V (sV % n)) ≤ r := by
      rw [cyclicShift_mod, cyclicShift_mod, hEq]
      exact h
    rcases (discreteFrechetDist_le_iff hm hn _ _ r).mp hd with ⟨L, hL⟩
    exact ⟨⟨sU % m, Nat.mod_lt _ hm⟩, ⟨sV % n, Nat.mod_lt _ hn⟩, L, hL⟩
  · rintro ⟨sU, sV, L, hL⟩
    exact (closedDiscreteFrechetDist_le_shifted hm hn U V sU.val sV.val).trans
      ((discreteFrechetDist_le_couplingCost _ _ L).trans hL)

/-- The closed discrete Fréchet distance is nonnegative. -/
theorem closedDiscreteFrechetDist_nonneg {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) :
    0 ≤ closedDiscreteFrechetDist U V := by
  rcases (isLeast_closedDiscreteFrechetDist U V).1 with ⟨sU, _, sV, _, hEq⟩
  rw [← hEq]
  exact discreteFrechetDist_nonneg hm hn _ _

/-- The closed discrete Fréchet distance from a nonempty sequence to itself is zero. -/
theorem closedDiscreteFrechetDist_self {M : Type*} [PseudoMetricSpace M] {m : ℕ}
    (hm : 0 < m) (U : Fin m → M) : closedDiscreteFrechetDist U U = 0 := by
  apply le_antisymm _ (closedDiscreteFrechetDist_nonneg hm hm U U)
  exact (closedDiscreteFrechetDist_le_open U U).trans (discreteFrechetDist_self hm U).le

/-- The closed discrete Fréchet distance is symmetric. -/
theorem closedDiscreteFrechetDist_symm {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) :
    closedDiscreteFrechetDist U V = closedDiscreteFrechetDist V U := by
  unfold closedDiscreteFrechetDist
  congr 1
  ext r
  constructor
  · rintro ⟨sU, hsU, sV, hsV, hEq⟩
    exact ⟨sV, hsV, sU, hsU, by rw [discreteFrechetDist_symm]; exact hEq⟩
  · rintro ⟨sV, hsV, sU, hsU, hEq⟩
    exact ⟨sU, hsU, sV, hsV, by rw [discreteFrechetDist_symm]; exact hEq⟩

/-- The closed discrete Fréchet distance is invariant under cyclic shifts of the first curve. -/
theorem closedDiscreteFrechetDist_cyclicShift_left {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) (s : ℕ) :
    closedDiscreteFrechetDist (cyclicShift U s) V = closedDiscreteFrechetDist U V := by
  apply le_antisymm
  · rcases (isLeast_closedDiscreteFrechetDist U V).1 with ⟨sU, _, sV, _, hEq⟩
    rw [← hEq]
    have hshift : cyclicShift (cyclicShift U s) (sU + (m - s % m)) = cyclicShift U sU := by
      rw [cyclicShift_cyclicShift]
      funext i
      simp only [cyclicShift]
      congr 1
      apply Fin.ext
      dsimp only
      have hsm : s % m < m := Nat.mod_lt s hm
      have hmul : s + (m - s % m) = m * (s / m + 1) := by
        have hdiv := Nat.div_add_mod s m
        rw [Nat.mul_succ]
        omega
      have h1 : i.val + (s + (sU + (m - s % m))) = i.val + sU + m * (s / m + 1) := by omega
      rw [h1, Nat.add_mul_mod_self_left]
    rw [← hshift]
    exact closedDiscreteFrechetDist_le_shifted hm hn (cyclicShift U s) V
      (sU + (m - s % m)) sV
  · rcases (isLeast_closedDiscreteFrechetDist (cyclicShift U s) V).1 with ⟨sU, _, sV, _, hEq⟩
    rw [← hEq, cyclicShift_cyclicShift]
    exact closedDiscreteFrechetDist_le_shifted hm hn U V (s + sU) sV

/-- The closed discrete Fréchet distance is invariant under cyclic shifts of the second curve. -/
theorem closedDiscreteFrechetDist_cyclicShift_right {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) (s : ℕ) :
    closedDiscreteFrechetDist U (cyclicShift V s) = closedDiscreteFrechetDist U V := by
  rw [closedDiscreteFrechetDist_symm, closedDiscreteFrechetDist_cyclicShift_left hn hm,
    closedDiscreteFrechetDist_symm]

end Papers.arxiv_2106_02871
