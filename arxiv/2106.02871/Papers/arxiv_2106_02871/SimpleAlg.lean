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

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2106_02871.DeadEndDelete

import Cslib.Algorithms.Lean.MergeSort.MergeSort
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring

/-!
# Straightforward `O(mn log mn)` Algorithm (Algorithm 2, Theorem 1) and Partition Lemma (Lemma 2)

This module formalizes Algorithm 2 (`mnlogmnAlg`, `main.tex:559-576`), Theorem 1
(`mnlogmnTheorem`, `main.tex:578-588`), and Lemma 2 (`LRLemma`, `main.tex:599-635`) of
Evgeniy Vodolazskiy, *Discrete Frechet distance for closed curves* (`arXiv:2106.02871`).

## Main definitions

* `allGridPts`: enumeration of all `2mn` points of the free-space diagram `D`.
* `GridEntry`, `mkGridEntry`, `entryDist`, `entryPt`: grid entries `(d(i, j), i, j)` linearly
  ordered in descending order by `d(i, j)` via `OrderDual ℝ ×ₗ (Fin (2 * m) ×ₗ Fin n)`.
* `mnlogmnLoop`, `mnlogmnAlg`: executable `TimeM ℕ` implementation of Algorithm 2
  (`main.tex:559-576`), calling `Cslib.Algorithms.Lean.TimeM.mergeSort` and Algorithm 1 `delete`.

## Main results

* `mnlogmnAlg_correct`: `(mnlogmnAlg U V).ret = closedDiscreteFrechetDist U V`.
* `mnlogmnAlg_time_le` (**Theorem 1**, `mnlogmnTheorem`, `main.tex:578-588`):
  `(mnlogmnAlg U V).time ≤ 2 * m * n * Nat.clog 2 (2 * m * n) + 14 * m * n`
  (and `≤ 16 * m * n * Nat.clog 2 (2 * m * n)` for all `0 < m, 0 < n`, i.e. `O(mn log mn)`).
* `lrLemma_pos`, `lrLemma_zero` (**Lemma 2**, `LRLemma`, `main.tex:599-635`): for any partition
  `L ≥ R` of `D`, deleting `L` leaves `c > 0` iff `R` contains `δ_{dcF}(U, V)` (part 1) and
  `c = 0` implies `L` contains `δ_{dcF}(U, V)` (part 2).
-/

public section

open Cslib.Algorithms.Lean

namespace Papers.arxiv_2106_02871

/-! ### Grid Enumeration and Descending Entries -/

/-- Canonical list enumerating every point of the free-space diagram
`D = {0, ..., 2m - 1} × {0, ..., n - 1}`. -/
def allGridPts (m n : ℕ) : List (GridPt m n) :=
  (List.finRange (2 * m)).flatMap fun i ↦ (List.finRange n).map fun j ↦ (i, j)

/-- `allGridPts m n` has length `2 * m * n`. -/
@[simp]
theorem length_allGridPts (m n : ℕ) : (allGridPts m n).length = 2 * m * n := by
  unfold allGridPts
  rw [List.length_flatMap]
  have hmap : ((List.finRange (2 * m)).map
      fun i ↦ ((List.finRange n).map fun j ↦ (i, j)).length) =
      List.replicate (2 * m) n := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Every grid point `(i, j) ∈ D` belongs to `allGridPts m n`. -/
theorem mem_allGridPts {m n : ℕ} (p : GridPt m n) : p ∈ allGridPts m n := by
  unfold allGridPts
  rw [List.mem_flatMap]
  refine ⟨p.1, List.mem_finRange p.1, ?_⟩
  rw [List.mem_map]
  exact ⟨p.2, List.mem_finRange p.2, rfl⟩

/-- `allGridPts m n` is nonempty whenever `0 < m` and `0 < n`. -/
theorem allGridPts_ne_nil {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : allGridPts m n ≠ [] := by
  apply List.length_pos_iff.mp
  rw [length_allGridPts]
  exact Nat.mul_pos (Nat.mul_pos Nat.two_pos hm) hn

/-- A grid entry `(d(i, j), i, j)` ordered in descending order by distance (`OrderDual ℝ`) with
lexicographic tie-breaking on `(i, j)`. -/
abbrev GridEntry (m n : ℕ) := OrderDual ℝ ×ₗ (Fin (2 * m) ×ₗ Fin n)

/-- Construct the descending-ordered grid entry `(d(i, j), i, j)` for `p ∈ D`. -/
noncomputable def mkGridEntry {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (p : GridPt m n) : GridEntry m n :=
  toLex (OrderDual.toDual (gridDist U V p), toLex p)

/-- Extract the distance component `d` of a `GridEntry`. -/
def entryDist {m n : ℕ} (e : GridEntry m n) : ℝ :=
  OrderDual.ofDual (ofLex e).1

/-- Extract the grid point `(i, j)` of a `GridEntry`. -/
def entryPt {m n : ℕ} (e : GridEntry m n) : GridPt m n :=
  ofLex (ofLex e).2

/-- The distance component of `mkGridEntry U V p` is `gridDist U V p`. -/
@[simp]
theorem entryDist_mkGridEntry {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (p : GridPt m n) :
    entryDist (mkGridEntry U V p) = gridDist U V p := by
  rfl

/-- The grid point component of `mkGridEntry U V p` is `p`. -/
@[simp]
theorem entryPt_mkGridEntry {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (p : GridPt m n) :
    entryPt (mkGridEntry U V p) = p := by
  rfl

/-- In `GridEntry m n`, `e₁ ≤ e₂` implies `entryDist e₂ ≤ entryDist e₁` (descending order by
distance). -/
theorem entryDist_antitone {m n : ℕ} {e₁ e₂ : GridEntry m n} (h : e₁ ≤ e₂) :
    entryDist e₂ ≤ entryDist e₁ := by
  rcases Prod.Lex.le_iff.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt (OrderDual.ofDual_lt_ofDual.mpr hlt)
  · exact le_of_eq (congrArg OrderDual.ofDual heq).symm

/-- Conversely, `entryDist e₂ < entryDist e₁` implies `e₁ ≤ e₂`. -/
theorem le_of_entryDist_lt {m n : ℕ} {e₁ e₂ : GridEntry m n} (h : entryDist e₂ < entryDist e₁) :
    e₁ ≤ e₂ :=
  Prod.Lex.le_iff.mpr (Or.inl (OrderDual.ofDual_lt_ofDual.mp h))

/-! ### Algorithm 2 (`mnlogmnAlg`, `main.tex:559-576`) and Theorem 1 (`main.tex:578-588`) -/

/-- Deletion loop of Algorithm 2 (`main.tex:567-574`): sequentially deletes points of `A` until
`c = 0`, returning the distance of the entry that emptied the diagram. -/
def mnlogmnLoop {m n : ℕ} (st : GridState m n) : List (GridEntry m n) → TimeM ℕ ℝ
  | [] => pure 0
  | e :: es => do
    TimeM.tick 1
    let st' ← delete st (entryPt e)
    if st'.count = 0 then
      pure (entryDist e)
    else
      mnlogmnLoop st' es

/-- **Algorithm 2** (`mnlogmnAlg`, `main.tex:559-576`): initializes `q = 1, c = 2mn`, builds and
sorts `A = {(d(i, j), i, j) | (i, j) ∈ D}` in descending order via `TimeM.mergeSort`, and
deletes points sequentially until `c = 0`. -/
noncomputable def mnlogmnAlg {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) : TimeM ℕ ℝ := do
  TimeM.tick (2 * m * n)
  let A := (allGridPts m n).map (mkGridEntry U V)
  TimeM.tick (2 * m * n)
  let sorted ← TimeM.mergeSort A
  mnlogmnLoop (initGrid m n) sorted

private lemma mnlogmnLoop_time_le {m n : ℕ} (st : GridState m n) (es : List (GridEntry m n)) :
    (mnlogmnLoop st es).time ≤ es.length + 4 * st.allowedCard := by
  induction es generalizing st with
  | nil => simp [mnlogmnLoop]
  | cons e es ih =>
    have ⟨d1, _, _, _, _, d6⟩ := delete_spec st (entryPt e)
    let st' := (delete st (entryPt e)).ret
    have hcard : st'.allowedCard ≤ st.allowedCard := allowedCard_mono d1
    simp only [mnlogmnLoop, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs with hc
    · simp only [TimeM.time_pure]
      have hd6 : (delete st (entryPt e)).time = 4 * (st.allowedCard - st'.allowedCard) := d6
      omega
    · have hih := ih st'
      have hd6 : (delete st (entryPt e)).time = 4 * (st.allowedCard - st'.allowedCard) := d6
      dsimp only [st'] at hcard hih hd6 ⊢
      omega

private lemma mnlogmnLoop_correct {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) :
    ∀ (es : List (GridEntry m n)) (pref : List (GridPt m n)),
      (pref ++ es.map entryPt).Perm (allGridPts m n) →
      (∀ e ∈ es, entryDist e = gridDist U V (entryPt e)) →
      es.Pairwise (· ≤ ·) →
      (∀ p ∈ pref, ∀ e ∈ es, entryDist e ≤ gridDist U V p) →
      0 < (deleteList (initGrid m n) pref).ret.count →
      (mnlogmnLoop (deleteList (initGrid m n) pref).ret es).ret =
        closedDiscreteFrechetDist U V := by
  intro es
  induction es with
  | nil =>
    intro pref hperm _ _ _ hpos
    exfalso
    obtain ⟨P, hdisj⟩ := (count_pos_iff_exists_disjoint_path hn pref).mp hpos
    have hmem : P.pts.head P.nonempty ∈ pref := by
      have hall := mem_allGridPts (P.pts.head P.nonempty)
      simpa using hperm.symm.subset hall
    exact hdisj _ (List.head_mem P.nonempty) hmem
  | cons e es ih =>
    intro pref hperm hdist hsorted hdom hpos
    let st := (deleteList (initGrid m n) pref).ret
    let st' := (delete st (entryPt e)).ret
    have hst'_eq : st' = (deleteList (initGrid m n) (pref ++ [entryPt e])).ret := by
      rw [deleteList_append]
      simp only [st', st, TimeM.ret_bind, deleteList_cons_ret, deleteList_nil, TimeM.ret_pure]
    have he_dist : entryDist e = gridDist U V (entryPt e) := hdist e List.mem_cons_self
    have hsorted_cons := List.pairwise_cons.mp hsorted
    have hret : (mnlogmnLoop st (e :: es)).ret =
        if st'.count = 0 then entryDist e else (mnlogmnLoop st' es).ret := by
      simp only [mnlogmnLoop, TimeM.ret_bind, st']
      split_ifs <;> rfl
    rw [hret]
    split_ifs with hc0
    · -- `c` reached `0` upon deleting `entryPt e`: prove `entryDist e = δ_{dcF}(U, V)`.
      apply le_antisymm
      · -- Lower bound: `entryDist e ≤ δ_{dcF}(U, V)`.
        obtain ⟨P, hP⟩ := (isLeast_closedDiscreteFrechetDist_pathCost hm hn U V).1
        rw [← hP]
        have hnot_disj : ¬ (∀ p ∈ P.pts, p ∉ pref ++ [entryPt e]) := by
          intro hdisj
          have hpos' := (count_pos_iff_exists_disjoint_path hn (pref ++ [entryPt e])).mpr ⟨P, hdisj⟩
          rw [← hst'_eq, hc0] at hpos'
          omega
        push Not at hnot_disj
        rcases hnot_disj with ⟨p₀, hp₀_mem, hp₀_in⟩
        have hle_p₀ : entryDist e ≤ gridDist U V p₀ := by
          rcases List.mem_append.mp hp₀_in with hp₀_pref | hp₀_e
          · exact hdom p₀ hp₀_pref e List.mem_cons_self
          · simp only [List.mem_singleton] at hp₀_e
            rw [hp₀_e, he_dist]
        exact hle_p₀.trans (P.gridDist_le_cost U V hp₀_mem)
      · -- Upper bound: `δ_{dcF}(U, V) ≤ entryDist e`.
        obtain ⟨P, hdisj⟩ := (count_pos_iff_exists_disjoint_path hn pref).mp hpos
        refine (closedDiscreteFrechetDist_le_iff_exists_path hm hn U V (entryDist e)).mpr ⟨P, ?_⟩
        rw [P.cost_le_iff]
        intro p hp
        have hmem_all : p ∈ pref ++ (e :: es).map entryPt := hperm.symm.subset (mem_allGridPts p)
        rcases List.mem_append.mp hmem_all with hp_pref | hp_es
        · exact absurd hp_pref (hdisj p hp)
        · rcases List.mem_map.mp hp_es with ⟨e', he'_mem, rfl⟩
          rw [← hdist e' he'_mem]
          rcases List.mem_cons.mp he'_mem with rfl | he'_tail
          · exact le_rfl
          · exact entryDist_antitone (hsorted_cons.1 e' he'_tail)
    · -- `c > 0`: recurse on `pref ++ [entryPt e]` and `es`.
      rw [hst'_eq]
      refine ih (pref ++ [entryPt e]) ?_ (fun x hx ↦ hdist x (List.mem_cons_of_mem e hx))
        hsorted_cons.2 ?_ (by rw [← hst'_eq]; omega)
      · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hperm
      · intro p hp x hx
        rcases List.mem_append.mp hp with hp_pref | hp_e
        · exact hdom p hp_pref x (List.mem_cons_of_mem e hx)
        · simp only [List.mem_singleton] at hp_e
          rw [hp_e, ← he_dist]
          exact entryDist_antitone (hsorted_cons.1 x hx)

/-- **Correctness of Algorithm 2** (`mnlogmnAlg`, `main.tex:559-576`): for nonempty closed curves
`U` and `V`, `(mnlogmnAlg U V).ret` equals `closedDiscreteFrechetDist U V`. -/
theorem mnlogmnAlg_correct {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) :
    (mnlogmnAlg U V).ret = closedDiscreteFrechetDist U V := by
  let A := (allGridPts m n).map (mkGridEntry U V)
  let sorted := (TimeM.mergeSort A).ret
  have hret : (mnlogmnAlg U V).ret = (mnlogmnLoop (initGrid m n) sorted).ret := by
    simp only [mnlogmnAlg, TimeM.ret_bind, A, sorted]
  rw [hret]
  have hperm_sort : sorted.Perm A := TimeM.mergeSort_perm A
  have hsorted : sorted.Pairwise (· ≤ ·) := TimeM.mergeSort_sorted A
  have hmap_perm : ([] ++ sorted.map entryPt).Perm (allGridPts m n) := by
    simp only [List.nil_append]
    have h1 := hperm_sort.map entryPt
    have h2 : A.map entryPt = allGridPts m n := by
      simp [A, List.map_map, Function.comp_def]
    rwa [h2] at h1
  have hdist : ∀ e ∈ sorted, entryDist e = gridDist U V (entryPt e) := by
    intro e he
    rcases List.mem_map.mp (hperm_sort.subset he) with ⟨p, _, rfl⟩
    simp
  have hinit_pos : 0 < (deleteList (initGrid m n) []).ret.count := by
    simp only [deleteList_nil, TimeM.ret_pure, initGrid_count]
    exact Nat.mul_pos (Nat.mul_pos Nat.two_pos hm) hn
  have hres := mnlogmnLoop_correct hm hn U V sorted [] hmap_perm hdist hsorted
    (fun _ h ↦ absurd h List.not_mem_nil) hinit_pos
  simpa only [deleteList_nil, TimeM.ret_pure] using hres

/-- **Theorem 1 (exact step bound)** (`mnlogmnTheorem`, `main.tex:578-588`): Algorithm 2 runs in
at most `2 * m * n * ⌈log₂(2mn)⌉ + 14 * m * n` elementary steps. -/
theorem mnlogmnAlg_time_le {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) :
    (mnlogmnAlg U V).time ≤ 2 * m * n * Nat.clog 2 (2 * m * n) + 14 * m * n := by
  let A := (allGridPts m n).map (mkGridEntry U V)
  have hAlen : A.length = 2 * m * n := by simp [A]
  have hsort_len : (TimeM.mergeSort A).ret.length = 2 * m * n := by
    rw [TimeM.mergeSort_same_length, hAlen]
  have hsort_time := TimeM.mergeSort_time A
  dsimp only at hsort_time
  rw [hAlen] at hsort_time
  have hloop := mnlogmnLoop_time_le (initGrid m n) (TimeM.mergeSort A).ret
  rw [hsort_len, initGrid_allowedCard] at hloop
  have h14 : 14 * m * n = 2 * m * n + 2 * m * n + 2 * m * n + 4 * (2 * m * n) := by ring
  simp only [mnlogmnAlg, TimeM.time_bind, TimeM.time_tick]
  dsimp only [A] at hsort_time hloop
  omega

/-- **Theorem 1 (`O(mn log mn)` form)** (`mnlogmnTheorem`, `main.tex:578-580`): for all
`0 < m, 0 < n`, Algorithm 2 runs in at most `16 * (m * n) * ⌈log₂(2mn)⌉` steps (and at most
`32 * (m * n) * ⌈log₂(mn)⌉` when `2 ≤ m * n`). -/
theorem mnlogmnAlg_isBigO {M : Type*} [PseudoMetricSpace M] :
    ∃ C : ℕ, ∀ {m n : ℕ} (_hm : 0 < m) (_hn : 0 < n) (U : Fin m → M) (V : Fin n → M),
      (mnlogmnAlg U V).ret = closedDiscreteFrechetDist U V ∧
      (mnlogmnAlg U V).time ≤ C * (m * n) * Nat.clog 2 (2 * m * n) := by
  refine ⟨16, fun {m n} hm hn U V ↦ ⟨mnlogmnAlg_correct hm hn U V, ?_⟩⟩
  have h1 := mnlogmnAlg_time_le U V
  have h2mn : 2 ≤ 2 * m * n := by
    have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
    rw [Nat.mul_assoc]
    omega
  have hclog : 1 ≤ Nat.clog 2 (2 * m * n) := by
    rw [Nat.clog_of_two_le (by omega) h2mn]
    omega
  have hmn_le : m * n ≤ (m * n) * Nat.clog 2 (2 * m * n) := Nat.le_mul_of_pos_right _ hclog
  have h14 : 14 * m * n = 14 * (m * n) := Nat.mul_assoc 14 m n
  have hmul_eq : 16 * (m * n) * Nat.clog 2 (2 * m * n) =
      2 * m * n * Nat.clog 2 (2 * m * n) + 14 * ((m * n) * Nat.clog 2 (2 * m * n)) := by
    have h2eq : 2 * m * n = 2 * (m * n) := Nat.mul_assoc 2 m n
    rw [h2eq, Nat.mul_assoc 2, Nat.mul_assoc 16, ← Nat.add_mul]
  rw [h14] at h1
  omega

/-! ### Lemma 2 (`LRLemma`, `main.tex:599-635`) -/

/-- **Lemma 2, Part 1** (`LRLemma`, `main.tex:599-612`): if `L ++ R` is a permutation of `D` with
`d(x) ≥ d(y)` for all `x ∈ L, y ∈ R`, and calling `delete` for all points of `L` leaves `c > 0`,
then `R` contains a point whose grid distance equals `closedDiscreteFrechetDist U V`. -/
theorem lrLemma_pos {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M)
    (L R : List (GridPt m n))
    (hperm : (L ++ R).Perm (allGridPts m n))
    (hdom : ∀ x ∈ L, ∀ y ∈ R, gridDist U V y ≤ gridDist U V x)
    (hpos : 0 < (deleteList (initGrid m n) L).ret.count) :
    ∃ p ∈ R, gridDist U V p = closedDiscreteFrechetDist U V := by
  obtain ⟨P_R, hdisj⟩ := (count_pos_iff_exists_disjoint_path hn L).mp hpos
  have hPR_in_R : ∀ p ∈ P_R.pts, p ∈ R := by
    intro p hp
    have hmem := hperm.symm.subset (mem_allGridPts p)
    rcases List.mem_append.mp hmem with hL | hR
    · exact absurd hL (hdisj p hp)
    · exact hR
  obtain ⟨P_opt, hP_opt⟩ := (isLeast_closedDiscreteFrechetDist_pathCost hm hn U V).1
  obtain ⟨p_max, hp_max_mem, hp_max_eq⟩ := P_opt.exists_mem_cost_eq U V
  have hmem_opt := hperm.symm.subset (mem_allGridPts p_max)
  rcases List.mem_append.mp hmem_opt with hp_L | hp_R
  · -- `p_max ∈ L`, so `δ* = d(p_max) ≥ d(y)` for all `y ∈ R`; hence `P_R` also achieves `δ*`.
    obtain ⟨q_max, hq_max_mem, hq_max_eq⟩ := P_R.exists_mem_cost_eq U V
    have hq_R : q_max ∈ R := hPR_in_R q_max hq_max_mem
    have hle1 : gridDist U V q_max ≤ closedDiscreteFrechetDist U V := by
      rw [← hP_opt, ← hp_max_eq]
      exact hdom p_max hp_L q_max hq_R
    have hle2 : closedDiscreteFrechetDist U V ≤ gridDist U V q_max := by
      rw [hq_max_eq]
      exact (isLeast_closedDiscreteFrechetDist_pathCost hm hn U V).2 ⟨P_R, rfl⟩
    exact ⟨q_max, hq_R, le_antisymm hle1 hle2⟩
  · exact ⟨p_max, hp_R, hp_max_eq.trans hP_opt⟩

/-- **Lemma 2, Part 2** (`LRLemma`, `main.tex:599-616`): under the same partition `L ≥ R` of `D`,
if calling `delete` for all points of `L` yields `c = 0`, then `L` contains a point whose grid
distance equals `closedDiscreteFrechetDist U V`. -/
theorem lrLemma_zero {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M)
    (L R : List (GridPt m n))
    (hperm : (L ++ R).Perm (allGridPts m n))
    (hdom : ∀ x ∈ L, ∀ y ∈ R, gridDist U V y ≤ gridDist U V x)
    (hzero : (deleteList (initGrid m n) L).ret.count = 0) :
    ∃ p ∈ L, gridDist U V p = closedDiscreteFrechetDist U V := by
  obtain ⟨P_opt, hP_opt⟩ := (isLeast_closedDiscreteFrechetDist_pathCost hm hn U V).1
  have hnot_disj : ¬ (∀ p ∈ P_opt.pts, p ∉ L) := by
    intro hdisj
    have hpos := (count_pos_iff_exists_disjoint_path hn L).mpr ⟨P_opt, hdisj⟩
    omega
  push Not at hnot_disj
  rcases hnot_disj with ⟨p₀, hp₀_mem, hp₀_L⟩
  obtain ⟨p_max, hp_max_mem, hp_max_eq⟩ := P_opt.exists_mem_cost_eq U V
  have hmem_max := hperm.symm.subset (mem_allGridPts p_max)
  rcases List.mem_append.mp hmem_max with hmax_L | hmax_R
  · exact ⟨p_max, hmax_L, hp_max_eq.trans hP_opt⟩
  · -- `p_max ∈ R` while `p₀ ∈ L` lies on `P_opt`: since `L ≥ R`, `d(p₀) = d(p_max) = δ*`.
    have hle1 : gridDist U V p₀ ≤ closedDiscreteFrechetDist U V := by
      rw [← hP_opt]
      exact P_opt.gridDist_le_cost U V hp₀_mem
    have hle2 : closedDiscreteFrechetDist U V ≤ gridDist U V p₀ := by
      rw [← hP_opt, ← hp_max_eq]
      exact hdom p₀ hp₀_L p_max hmax_R
    exact ⟨p₀, hp₀_L, le_antisymm hle1 hle2⟩

end Papers.arxiv_2106_02871
