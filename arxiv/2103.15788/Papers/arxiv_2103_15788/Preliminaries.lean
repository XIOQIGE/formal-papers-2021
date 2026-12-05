module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kübra Tanınmış, Markus Sinnl, "A branch-and-cut algorithm for submodular interdiction games",
arXiv:2103.15788, https://arxiv.org/abs/2103.15788 (DOI: 10.1287/ijoc.2022.1196). Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.Combinatorial.Submodular
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.Linarith

/-!
# Submodular Interdiction Games: Preliminaries and Single-Level Reformulations

This module establishes the submodular set-function inequalities, ordered-prefix telescoping
identities, problem definitions, and single-level reformulations for submodular interdiction games
on a finite ground set `N`:

* **Submodular inequalities**: Nemhauser-Wolsey-Fisher upper and lower bounds for general
  submodular functions `z : Finset N → ℝ`, together with monotone diminishing-returns and
  nonnegativity properties for marginal returns `marginalReturn`.
* **Ordered prefixes and telescoping**: `orderedPrefix` and exact telescoping identities for
  marginal returns over all elements, after removing an interdicted subset `D`, and over suffix
  segments, yielding the ordered-prefix lower bound on `z (S \ interdictedSet x)`. Here
  `sum_marginalReturn_orderedPrefix` and `sum_marginalReturn_orderedPrefix_sdiff` retain the exact
  `- z ∅` offset, which cancels out in `submodular_sdiff_ge_orderedPrefix` so the bound holds
  without requiring `z ∅ = 0`.
* **Submodular interdiction game formulation**: binary and unit-box interdiction vectors
  (`IsBinaryVec`, `IsUnitBoxVec`), interdicted and available item sets (`interdictedSet`,
  `availableSet`), leader and follower feasibility (`IsLeaderFeasible`, `IsKnapsackFeasible`,
  `IsFollowerFeasible`), the follower value function (`followerValue`), single-level feasibility
  (`IsSingleLevelFeasible`), leader optimality (`IsLeaderOptimal`), and maximal follower solutions
  (`IsMaximalFollowerSolution`).
* **Existence of optimal interdiction strategies and single-level/big-M equivalences**: existence
  of a leader-optimal binary vector when the leader feasible region is nonempty, characterization
  of the follower value via valid big-M penalties, and equivalence between the bilevel problem,
  the epigraph single-level formulation, and the big-M cut reformulation. Both
  `isGreatest_bigM_followerValue` and `isSingleLevelFeasible_iff_forall_bigM` state the
  nonemptiness of each follower feasible set and the big-M validity threshold explicitly.

## Main declarations

* `Papers.arxiv_2103_15788.submodular_union_sub_le_sum_marginalReturn`,
  `Papers.arxiv_2103_15788.sum_marginalReturn_erase_le_submodular_union_sub`,
  `Papers.arxiv_2103_15788.submodular_nemhauser_upper`,
  `Papers.arxiv_2103_15788.submodular_nemhauser_lower`: Nemhauser-Wolsey-Fisher inequalities for
  submodular functions.
* `Papers.arxiv_2103_15788.marginalReturn_le_of_subset_of_monotone`,
  `Papers.arxiv_2103_15788.marginalReturn_antitone_and_nonneg`,
  `Papers.arxiv_2103_15788.submodular_le_add_sum_marginalReturn`: monotone submodular
  marginal-return bounds.
* `Papers.arxiv_2103_15788.orderedPrefix`,
  `Papers.arxiv_2103_15788.sum_marginalReturn_orderedPrefix`,
  `Papers.arxiv_2103_15788.sum_marginalReturn_orderedPrefix_sdiff`,
  `Papers.arxiv_2103_15788.sum_marginalReturn_orderedPrefix_sub_prefix`,
  `Papers.arxiv_2103_15788.submodular_sdiff_ge_orderedPrefix`: ordered prefixes, telescoping
  identities, and the ordered-prefix submodular inequality.
* `Papers.arxiv_2103_15788.IsBinaryVec`,
  `Papers.arxiv_2103_15788.IsUnitBoxVec`,
  `Papers.arxiv_2103_15788.interdictedSet`,
  `Papers.arxiv_2103_15788.availableSet`,
  `Papers.arxiv_2103_15788.IsLeaderFeasible`,
  `Papers.arxiv_2103_15788.IsKnapsackFeasible`,
  `Papers.arxiv_2103_15788.IsFollowerFeasible`,
  `Papers.arxiv_2103_15788.knapsackFeasibleFinset`,
  `Papers.arxiv_2103_15788.followerFeasibleFinset`,
  `Papers.arxiv_2103_15788.followerValue`,
  `Papers.arxiv_2103_15788.IsSingleLevelFeasible`,
  `Papers.arxiv_2103_15788.IsLeaderOptimal`,
  `Papers.arxiv_2103_15788.IsMaximalFollowerSolution`: core interdiction game definitions and
  APIs.
* `Papers.arxiv_2103_15788.exists_isLeaderOptimal`,
  `Papers.arxiv_2103_15788.isGreatest_bigM_followerValue`,
  `Papers.arxiv_2103_15788.isSingleLevelFeasible_iff_forall_bigM`,
  `Papers.arxiv_2103_15788.isLeast_singleLevel_iff`,
  `Papers.arxiv_2103_15788.isLeast_bigM_iff`: existence of optimal leader solutions and
  single-level/big-M reformulation equivalences.

## Source correspondence

Formalizes Section 1.1, Section 2.1, Section 2.2, and foundational definitions used in Sections 3
and 4.2 of Tanınmış and Sinnl (arXiv:2103.15788):

* ``: `IsBinaryVec`, `interdictedSet`, `availableSet`, `IsLeaderFeasible`,
  `IsKnapsackFeasible`, `IsFollowerFeasible`, `knapsackFeasibleFinset`, `followerFeasibleFinset`,
  `followerValue`, `IsLeaderOptimal`, `exists_isLeaderOptimal`.
* ``, ``, ``:
  `submodular_union_sub_le_sum_marginalReturn`,
  `sum_marginalReturn_erase_le_submodular_union_sub`, `submodular_nemhauser_upper`,
  `submodular_nemhauser_lower`.
* ``, ``, ``:
  `marginalReturn_le_of_subset_of_monotone`, `marginalReturn_antitone_and_nonneg`,
  `submodular_le_add_sum_marginalReturn`.
* ``--``: `IsSingleLevelFeasible`,
  `isLeast_singleLevel_iff`.
* ``: `isGreatest_bigM_followerValue`,
  `isSingleLevelFeasible_iff_forall_bigM`, `isLeast_bigM_iff`.
* ``: `orderedPrefix`, `sum_marginalReturn_orderedPrefix`,
  `sum_marginalReturn_orderedPrefix_sdiff`, `sum_marginalReturn_orderedPrefix_sub_prefix`,
  `submodular_sdiff_ge_orderedPrefix`.
* Section 4.2 (maximal follower solutions): `IsMaximalFollowerSolution`,
  `isMaximalFollowerSolution_iff_not_ssubset`, `exists_isMaximalFollowerSolution_superset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_15788

/-! ### Submodular inequalities -/

section SubmodularInequalities

variable {N : Type*} [DecidableEq N]

private lemma submodular_union_sub_le_sum_marginalReturn_of_disjoint {z : Finset N → ℝ}
    (hz : TauCeti.IsSubmodular z) (S D : Finset N) (hdisj : Disjoint S D) :
    z (S ∪ D) - z S ≤ ∑ i ∈ D, marginalReturn z i S := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D' ha ih =>
    rw [Finset.disjoint_insert_right] at hdisj
    have haSD : a ∉ S ∪ D' := by simp [hdisj.1, ha]
    have hmr : marginalReturn z a (S ∪ D') ≤ marginalReturn z a S :=
      hz.marginalReturn_le_of_subset Finset.subset_union_left haSD
    have hih := ih hdisj.2
    rw [Finset.union_insert, Finset.sum_insert ha]
    rw [marginalReturn_def] at hmr
    linarith

/-- For a submodular set function `z : Finset N → ℝ` and finite sets `S, T`, the gain from passing
from `S` to `S ∪ T` is at most the sum of the marginal returns at `S` over `T \ S`. -/
theorem submodular_union_sub_le_sum_marginalReturn {z : Finset N → ℝ}
    (hz : TauCeti.IsSubmodular z) (S T : Finset N) :
    z (S ∪ T) - z S ≤ ∑ i ∈ T \ S, marginalReturn z i S := by
  simpa only [Finset.union_sdiff_self_eq_union] using
    submodular_union_sub_le_sum_marginalReturn_of_disjoint hz S (T \ S) Finset.disjoint_sdiff

private lemma sum_marginalReturn_erase_le_submodular_union_sub_of_disjoint {z : Finset N → ℝ}
    (hz : TauCeti.IsSubmodular z) (T D : Finset N) (hdisj : Disjoint T D) :
    ∑ i ∈ D, marginalReturn z i ((T ∪ D).erase i) ≤ z (T ∪ D) - z T := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D' ha ih =>
    rw [Finset.disjoint_insert_right] at hdisj
    have haTD : a ∉ T ∪ D' := by simp [hdisj.1, ha]
    rw [Finset.union_insert, Finset.sum_insert ha, Finset.erase_insert haTD]
    have hsum :
        ∑ i ∈ D', marginalReturn z i ((insert a (T ∪ D')).erase i) ≤
          ∑ i ∈ D', marginalReturn z i ((T ∪ D').erase i) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hsub : (T ∪ D').erase i ⊆ (insert a (T ∪ D')).erase i :=
        Finset.erase_subset_erase i (Finset.subset_insert a (T ∪ D'))
      exact hz.marginalReturn_le_of_subset hsub (Finset.notMem_erase i _)
    have hih := ih hdisj.2
    rw [marginalReturn_def]
    linarith

/-- For a submodular set function `z : Finset N → ℝ` and finite sets `S, T`, the sum over
`i ∈ S \ T` of the marginal returns of `i` at `(S ∪ T).erase i` is at most `z (S ∪ T) - z T`. -/
theorem sum_marginalReturn_erase_le_submodular_union_sub {z : Finset N → ℝ}
    (hz : TauCeti.IsSubmodular z) (S T : Finset N) :
    ∑ i ∈ S \ T, marginalReturn z i ((S ∪ T).erase i) ≤ z (S ∪ T) - z T := by
  have h := sum_marginalReturn_erase_le_submodular_union_sub_of_disjoint hz T (S \ T)
    Finset.disjoint_sdiff
  rwa [Finset.union_sdiff_self_eq_union, Finset.union_comm] at h

/-- First Nemhauser-Wolsey-Fisher inequality for a submodular set function `z : Finset N → ℝ`. -/
theorem submodular_nemhauser_upper {z : Finset N → ℝ} (hz : TauCeti.IsSubmodular z)
    (S T : Finset N) :
    z T ≤ z S + ∑ i ∈ T \ S, marginalReturn z i S -
      ∑ i ∈ S \ T, marginalReturn z i ((S ∪ T).erase i) := by
  have h1 := submodular_union_sub_le_sum_marginalReturn hz S T
  have h2 := sum_marginalReturn_erase_le_submodular_union_sub hz S T
  linarith

/-- Second Nemhauser-Wolsey-Fisher inequality for a submodular set function `z : Finset N → ℝ`. -/
theorem submodular_nemhauser_lower {z : Finset N → ℝ} (hz : TauCeti.IsSubmodular z)
    (S T : Finset N) :
    z T ≤ z S + ∑ i ∈ T \ S, marginalReturn z i (S ∩ T) -
      ∑ i ∈ S \ T, marginalReturn z i (S.erase i) := by
  have h1 := submodular_union_sub_le_sum_marginalReturn hz (S ∩ T) T
  have h2 := sum_marginalReturn_erase_le_submodular_union_sub hz S (S ∩ T)
  have hu1 : (S ∩ T) ∪ T = T := Finset.union_eq_right.mpr Finset.inter_subset_right
  have hu2 : S ∪ (S ∩ T) = S := Finset.union_eq_left.mpr Finset.inter_subset_left
  have hs1 : T \ (S ∩ T) = T \ S := by
    ext a; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hs2 : S \ (S ∩ T) = S \ T := by
    ext a; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [hu1, hs1] at h1
  rw [hu2, hs2] at h2
  linarith

/-- For a monotone submodular set function `z : Finset N → ℝ`, marginal returns are antitone under
subset inclusion for every element `i : N` (including `i ∈ T`). -/
theorem marginalReturn_le_of_subset_of_monotone {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {S T : Finset N} (hST : S ⊆ T) (i : N) :
    marginalReturn z i T ≤ marginalReturn z i S := by
  by_cases hi : i ∈ T
  · rw [marginalReturn_of_mem z hi]
    exact hmono.marginalReturn_nonneg i S
  · exact hsub.marginalReturn_le_of_subset hST hi

/-- For a monotone submodular set function `z : Finset N → ℝ` and `S ⊆ T`, the marginal return of
any item `i` satisfies `0 ≤ marginalReturn z i T ≤ marginalReturn z i S`. -/
theorem marginalReturn_antitone_and_nonneg {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) {S T : Finset N} (hST : S ⊆ T) (i : N) :
    0 ≤ marginalReturn z i T ∧ marginalReturn z i T ≤ marginalReturn z i S :=
  ⟨hmono.marginalReturn_nonneg i T, marginalReturn_le_of_subset_of_monotone hmono hsub hST i⟩

/-- For a monotone submodular set function `z : Finset N → ℝ`, `z T` is bounded above by `z S`
plus the sum of marginal returns at `S` over `T \ S`. -/
theorem submodular_le_add_sum_marginalReturn {z : Finset N → ℝ} (hmono : Monotone z)
    (hsub : TauCeti.IsSubmodular z) (S T : Finset N) :
    z T ≤ z S + ∑ i ∈ T \ S, marginalReturn z i S := by
  have hupper := submodular_nemhauser_upper hsub S T
  have hnonneg : 0 ≤ ∑ i ∈ S \ T, marginalReturn z i ((S ∪ T).erase i) :=
    Finset.sum_nonneg fun i _ ↦ hmono.marginalReturn_nonneg i _
  linarith

end SubmodularInequalities

/-! ### Ordered prefixes and telescoping -/

section OrderedPrefix

variable {N : Type*} [DecidableEq N]

/-- The prefix subset `{σ s | s < t}` of elements preceding index `t` in the ordering
`σ : Fin T → N`. -/
def orderedPrefix {T : ℕ} (σ : Fin T → N) (t : Fin T) : Finset N :=
  (Finset.Iio t).image σ

/-- Definitional formula for `orderedPrefix`. -/
theorem orderedPrefix_def {T : ℕ} (σ : Fin T → N) (t : Fin T) :
    orderedPrefix σ t = (Finset.Iio t).image σ := by rfl

@[simp] theorem mem_orderedPrefix_iff {T : ℕ} (σ : Fin T → N) (t : Fin T) (a : N) :
    a ∈ orderedPrefix σ t ↔ ∃ s : Fin T, s < t ∧ σ s = a := by
  simp [orderedPrefix_def]

@[simp] theorem orderedPrefix_zero {T : ℕ} [NeZero T] (σ : Fin T → N) :
    orderedPrefix σ 0 = ∅ := by
  ext a
  simp

/-- Every ordered prefix is contained in the full image `Finset.univ.image σ`. -/
theorem orderedPrefix_subset {T : ℕ} (σ : Fin T → N) (t : Fin T) :
    orderedPrefix σ t ⊆ Finset.univ.image σ :=
  Finset.image_subset_image (Finset.subset_univ _)

/-- `orderedPrefix σ` is monotone with respect to index order. -/
theorem orderedPrefix_mono {T : ℕ} (σ : Fin T → N) : Monotone (orderedPrefix σ) :=
  fun _ _ hst ↦ Finset.image_subset_image (Finset.Iio_subset_Iio hst)

/-- For an injective ordering `σ : Fin T → N`, the item `σ t` does not lie in its own prefix
`orderedPrefix σ t`. -/
theorem notMem_orderedPrefix_of_injective {T : ℕ} {σ : Fin T → N} (hσ : Function.Injective σ)
    (t : Fin T) : σ t ∉ orderedPrefix σ t := by
  simp only [mem_orderedPrefix_iff, not_exists, not_and]
  intro s hst hEq
  exact ne_of_lt hst (hσ hEq)

/-- Advancing an index in `Fin (T + 1)` adjoins `σ t.castSucc` to the ordered prefix. -/
theorem orderedPrefix_succ {T : ℕ} (σ : Fin (T + 1) → N) (t : Fin T) :
    orderedPrefix σ t.succ = insert (σ t.castSucc) (orderedPrefix σ t.castSucc) := by
  ext a
  simp only [mem_orderedPrefix_iff, Finset.mem_insert]
  constructor
  · rintro ⟨s, hst, rfl⟩
    rcases lt_or_eq_of_le (Fin.le_castSucc_iff.mpr hst) with hlt | rfl
    · exact Or.inr ⟨s, hlt, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨s, hst, rfl⟩)
    · exact ⟨t.castSucc, Fin.castSucc_lt_succ, rfl⟩
    · exact ⟨s, hst.trans Fin.castSucc_lt_succ, rfl⟩

/-- Prefix telescoping of marginal returns along `σ : Fin T → N`. -/
theorem sum_marginalReturn_orderedPrefix {T : ℕ} (z : Finset N → ℝ) (σ : Fin T → N) :
    ∑ t : Fin T, marginalReturn z (σ t) (orderedPrefix σ t) =
      z (Finset.univ.image σ) - z ∅ := by
  simpa only [orderedPrefix_def] using sum_marginalReturn z σ

/-- Prefix telescoping of marginal returns along `σ : Fin T → N` after removing a set `D`. -/
theorem sum_marginalReturn_orderedPrefix_sdiff {T : ℕ} (z : Finset N → ℝ) (σ : Fin T → N)
    (D : Finset N) :
    ∑ t : Fin T, (if σ t ∈ D then 0 else marginalReturn z (σ t) (orderedPrefix σ t \ D)) =
      z (Finset.univ.image σ \ D) - z ∅ := by
  let z' : Finset N → ℝ := fun S ↦ z (S \ D)
  have hsum := sum_marginalReturn_orderedPrefix z' σ
  simp only [z', Finset.empty_sdiff] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hmem : σ t ∈ D
  · simp [hmem, marginalReturn_def, Finset.insert_sdiff_of_mem _ hmem]
  · simp [hmem, marginalReturn_def, Finset.insert_sdiff_of_notMem _ hmem]

/-- Suffix telescoping identity: subtracting the value of the first `m` elements of `σ : Fin T → N`
from `z (Finset.univ.image σ)` equals the sum of marginal returns over indices `t` with
`m ≤ t.val`. -/
theorem sum_marginalReturn_orderedPrefix_sub_prefix {T : ℕ} (z : Finset N → ℝ) (σ : Fin T → N)
    (m : ℕ) :
    z (Finset.univ.image σ) -
        z ((Finset.univ.filter (fun t : Fin T ↦ t.val < m)).image σ) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ m ≤ t.val),
        marginalReturn z (σ t) (orderedPrefix σ t) := by
  by_cases hm : m < T
  · let i : Fin T := ⟨m, hm⟩
    have hlt : Finset.univ.filter (fun t : Fin T ↦ t.val < m) = Finset.Iio i := by
      ext t; simp [i, Fin.lt_def]
    have hge : Finset.univ.filter (fun t : Fin T ↦ m ≤ t.val) =
        Finset.univ.filter (fun t : Fin T ↦ ¬ t.val < m) := by
      ext t; simp [not_lt]
    have htotal := sum_marginalReturn_orderedPrefix z σ
    have hpref :
        ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.val < m),
            marginalReturn z (σ t) (orderedPrefix σ t) =
          z ((Finset.univ.filter (fun t : Fin T ↦ t.val < m)).image σ) - z ∅ := by
      rw [hlt]
      simpa only [orderedPrefix_def] using sum_marginalReturn_Iio z σ i
    have hsplit :
        (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.val < m),
            marginalReturn z (σ t) (orderedPrefix σ t)) +
          (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ m ≤ t.val),
            marginalReturn z (σ t) (orderedPrefix σ t)) =
          ∑ t : Fin T, marginalReturn z (σ t) (orderedPrefix σ t) := by
      rw [hge, Finset.sum_filter_add_sum_filter_not]
    linarith
  · have hlt : Finset.univ.filter (fun t : Fin T ↦ t.val < m) = Finset.univ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_of_lt_of_le t.isLt (not_lt.mp hm)
    have hge : Finset.univ.filter (fun t : Fin T ↦ m ≤ t.val) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      exact lt_of_lt_of_le t.isLt (not_lt.mp hm)
    rw [hlt, hge, Finset.sum_empty, sub_self]

end OrderedPrefix

/-! ### Core definitions for submodular interdiction games -/

section InterdictionVectors

variable {N : Type*}

/-- A vector `x : N → ℝ` is binary if every coordinate equals `0` or `1`
(`Optimization.IsBinaryVec`). -/
abbrev IsBinaryVec {N : Type*} (x : N → ℝ) : Prop :=
  Optimization.IsBinaryVec x

/-- Definitional equality for `IsBinaryVec`. -/
theorem isBinaryVec_def (x : N → ℝ) : IsBinaryVec x = (∀ i, x i = 0 ∨ x i = 1) := by rfl

theorem isBinaryVec_iff {x : N → ℝ} : IsBinaryVec x ↔ ∀ i, x i = 0 ∨ x i = 1 := by rfl

/-- A vector `x : N → ℝ` lies in the unit hypercube `[0, 1]^N` if every coordinate satisfies
`0 ≤ x i ≤ 1` (`Optimization.IsUnitIntervalVec`). -/
abbrev IsUnitBoxVec {N : Type*} (x : N → ℝ) : Prop :=
  Optimization.IsUnitIntervalVec x

/-- Definitional equality for `IsUnitBoxVec`. -/
theorem isUnitBoxVec_def (x : N → ℝ) : IsUnitBoxVec x = (∀ i, 0 ≤ x i ∧ x i ≤ 1) := by rfl

theorem isUnitBoxVec_iff {x : N → ℝ} : IsUnitBoxVec x ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  rfl

namespace IsUnitBoxVec

/-- Every coordinate of a unit-box vector is nonnegative. -/
theorem nonneg {x : N → ℝ} (hx : IsUnitBoxVec x) (i : N) : 0 ≤ x i := (hx i).1

/-- Every coordinate of a unit-box vector is at most `1`. -/
theorem le_one {x : N → ℝ} (hx : IsUnitBoxVec x) (i : N) : x i ≤ 1 := (hx i).2

/-- For a unit-box vector `x`, `1 - x i` is nonnegative for every `i`. -/
theorem sub_nonneg {x : N → ℝ} (hx : IsUnitBoxVec x) (i : N) : 0 ≤ 1 - x i :=
  _root_.sub_nonneg.mpr (IsUnitBoxVec.le_one hx i)

end IsUnitBoxVec

namespace IsBinaryVec

/-- Coordinatewise disjunction for a binary vector. -/
theorem apply {x : N → ℝ} (hx : IsBinaryVec x) (i : N) : x i = 0 ∨ x i = 1 := hx i

/-- Every coordinate of a binary vector is nonnegative. -/
theorem nonneg {x : N → ℝ} (hx : IsBinaryVec x) (i : N) : 0 ≤ x i :=
  (hx i).nonneg

/-- Every coordinate of a binary vector is at most `1`. -/
theorem le_one {x : N → ℝ} (hx : IsBinaryVec x) (i : N) : x i ≤ 1 :=
  (hx i).le_one

/-- Every binary vector lies in the unit hypercube `[0, 1]^N`. -/
theorem isUnitBoxVec {x : N → ℝ} (hx : IsBinaryVec x) : IsUnitBoxVec x :=
  hx.isUnitIntervalVec

/-- For a binary vector `x`, `1 - x i` is nonnegative for every `i`. -/
theorem sub_nonneg {x : N → ℝ} (hx : IsBinaryVec x) (i : N) : 0 ≤ 1 - x i :=
  IsUnitBoxVec.sub_nonneg hx.isUnitIntervalVec i

/-- A coordinate of a binary vector that does not equal `1` equals `0`. -/
theorem eq_zero_of_ne_one {x : N → ℝ} (hx : IsBinaryVec x) {i : N} (hi : x i ≠ 1) : x i = 0 :=
  (hx i).eq_zero_of_ne_one hi

/-- A coordinate of a binary vector that does not equal `0` equals `1`. -/
theorem eq_one_of_ne_zero {x : N → ℝ} (hx : IsBinaryVec x) {i : N} (hi : x i ≠ 0) : x i = 1 :=
  (hx i).eq_one_of_ne_zero hi

end IsBinaryVec

/-- The zero vector is binary. -/
theorem isBinaryVec_zero : IsBinaryVec (0 : N → ℝ) := Optimization.isBinaryVec_zero

/-- The `{0, 1}`-valued indicator vector of a finite set `D : Finset N` is binary. -/
theorem isBinaryVec_indicator [DecidableEq N] (D : Finset N) :
    IsBinaryVec (fun i : N ↦ if i ∈ D then (1 : ℝ) else 0) :=
  fun i ↦ Optimization.isBinary_ite (i ∈ D)

end InterdictionVectors

section InterdictedAndAvailable

variable {N : Type*} [Fintype N]

/-- The set of items interdicted by `x : N → ℝ`, namely `{i ∈ N | x i = 1}`. -/
noncomputable def interdictedSet (x : N → ℝ) : Finset N :=
  @Finset.filter N (fun i ↦ x i = 1) (Classical.decPred _) Finset.univ

/-- Definitional formula for `interdictedSet`. -/
theorem interdictedSet_def (x : N → ℝ) :
    interdictedSet x = @Finset.filter N (fun i ↦ x i = 1) (Classical.decPred _) Finset.univ := by
  rfl

@[simp] theorem mem_interdictedSet_iff {x : N → ℝ} {i : N} :
    i ∈ interdictedSet x ↔ x i = 1 := by
  simp [interdictedSet_def]

/-- No item is interdicted by the zero vector. -/
@[simp] theorem interdictedSet_zero : interdictedSet (0 : N → ℝ) = ∅ := by
  ext i
  simp

/-- The interdicted set of the `{0, 1}`-valued indicator of `D` is `D`. -/
@[simp] theorem interdictedSet_indicator [DecidableEq N] (D : Finset N) :
    interdictedSet (fun i : N ↦ if i ∈ D then (1 : ℝ) else 0) = D := by
  ext i
  by_cases hi : i ∈ D <;> simp [hi]

/-- The set of items completely available under `x : N → ℝ`, namely `{i ∈ N | x i = 0}`. -/
noncomputable def availableSet (x : N → ℝ) : Finset N :=
  @Finset.filter N (fun i ↦ x i = 0) (Classical.decPred _) Finset.univ

/-- Definitional formula for `availableSet`. -/
theorem availableSet_def (x : N → ℝ) :
    availableSet x = @Finset.filter N (fun i ↦ x i = 0) (Classical.decPred _) Finset.univ := by
  rfl

@[simp] theorem mem_availableSet_iff {x : N → ℝ} {i : N} :
    i ∈ availableSet x ↔ x i = 0 := by
  simp [availableSet_def]

/-- Every item is available under the zero vector. -/
@[simp] theorem availableSet_zero : availableSet (0 : N → ℝ) = Finset.univ := by
  ext i
  simp

/-- The available set and the interdicted set of any vector `x` are disjoint. -/
theorem disjoint_availableSet_interdictedSet (x : N → ℝ) :
    Disjoint (availableSet x) (interdictedSet x) := by
  rw [Finset.disjoint_left]
  intro i hi0 hi1
  rw [mem_availableSet_iff] at hi0
  rw [mem_interdictedSet_iff] at hi1
  linarith

namespace IsBinaryVec

/-- For a binary vector `x`, an item is outside `interdictedSet x` if and only if `x i = 0`. -/
theorem notMem_interdictedSet_iff {x : N → ℝ} (hx : IsBinaryVec x) {i : N} :
    i ∉ interdictedSet x ↔ x i = 0 := by
  rw [mem_interdictedSet_iff]
  constructor
  · exact IsBinaryVec.eq_zero_of_ne_one hx
  · intro h0 h1; linarith

/-- A binary vector equals the `{0, 1}`-valued indicator of its interdicted set. -/
theorem eq_indicator_interdictedSet [DecidableEq N] {x : N → ℝ} (hx : IsBinaryVec x) :
    x = fun i ↦ if i ∈ interdictedSet x then (1 : ℝ) else 0 := by
  funext i
  by_cases hi : i ∈ interdictedSet x
  · simp [hi, mem_interdictedSet_iff.mp hi]
  · simp [hi, (IsBinaryVec.notMem_interdictedSet_iff hx).mp hi]

/-- Two binary vectors are equal if and only if they have the same interdicted set. -/
theorem interdictedSet_eq_iff {x y : N → ℝ} (hx : IsBinaryVec x) (hy : IsBinaryVec y) :
    interdictedSet x = interdictedSet y ↔ x = y := by
  constructor
  · intro h
    classical
    rw [IsBinaryVec.eq_indicator_interdictedSet hx, IsBinaryVec.eq_indicator_interdictedSet hy, h]
  · rintro rfl; rfl

/-- For a binary vector `x`, `availableSet x` is the complement of `interdictedSet x`. -/
theorem availableSet_eq_compl_interdictedSet [DecidableEq N] {x : N → ℝ} (hx : IsBinaryVec x) :
    availableSet x = (interdictedSet x)ᶜ := by
  ext i
  rw [mem_availableSet_iff, Finset.mem_compl, IsBinaryVec.notMem_interdictedSet_iff hx]

/-- For a binary vector `x`, `availableSet x` and `interdictedSet x` partition `Finset.univ`. -/
theorem availableSet_union_interdictedSet [DecidableEq N] {x : N → ℝ} (hx : IsBinaryVec x) :
    availableSet x ∪ interdictedSet x = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_availableSet_iff, mem_interdictedSet_iff, Finset.mem_univ,
    iff_true]
  exact hx i

/-- For a binary vector `x`, a subset `S` lies in `availableSet x` if and only if it is disjoint
from `interdictedSet x`. -/
theorem subset_availableSet_iff_disjoint {x : N → ℝ} (hx : IsBinaryVec x) {S : Finset N} :
    S ⊆ availableSet x ↔ Disjoint S (interdictedSet x) := by
  rw [Finset.subset_iff, Finset.disjoint_left]
  refine forall₂_congr fun i _ ↦ ?_
  rw [mem_availableSet_iff, IsBinaryVec.notMem_interdictedSet_iff hx]

/-- Weighting a sum over `S` by a binary vector `x` restricts the sum to
`S ∩ interdictedSet x`. -/
theorem sum_mul_eq_sum_inter_interdictedSet [DecidableEq N] {x : N → ℝ} (hx : IsBinaryVec x)
    (S : Finset N) (f : N → ℝ) :
    ∑ i ∈ S, f i * x i = ∑ i ∈ S ∩ interdictedSet x, f i := by
  have hinter : S ∩ interdictedSet x = S.filter (fun i ↦ i ∈ interdictedSet x) := by
    ext i
    simp
  rw [hinter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ interdictedSet x
  · simp [hi, mem_interdictedSet_iff.mp hi]
  · simp [hi, (IsBinaryVec.notMem_interdictedSet_iff hx).mp hi]

/-- If `S` is disjoint from `interdictedSet x` for a binary vector `x`, then every weighted sum
`∑ i ∈ S, f i * x i` vanishes. -/
theorem sum_mul_eq_zero_of_disjoint {x : N → ℝ} (hx : IsBinaryVec x) {S : Finset N}
    (hS : Disjoint S (interdictedSet x)) (f : N → ℝ) :
    ∑ i ∈ S, f i * x i = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hnot : i ∉ interdictedSet x := Finset.disjoint_left.mp hS hi
  rw [(IsBinaryVec.notMem_interdictedSet_iff hx).mp hnot, mul_zero]

end IsBinaryVec

/-- Key ordered-prefix inequality for monotone submodular set functions: removing the interdicted
items of a binary vector `x` from `Finset.univ.image σ` reduces the objective value by at most the
sum of prefix marginal returns of interdicted items. -/
theorem submodular_sdiff_ge_orderedPrefix [DecidableEq N] {T : ℕ} {z : Finset N → ℝ}
    (hmono : Monotone z) (hsub : TauCeti.IsSubmodular z) (σ : Fin T → N) {x : N → ℝ}
    (hx : IsBinaryVec x) :
    z (Finset.univ.image σ) - ∑ t : Fin T, marginalReturn z (σ t) (orderedPrefix σ t) * x (σ t) ≤
      z (Finset.univ.image σ \ interdictedSet x) := by
  have hsdiff := sum_marginalReturn_orderedPrefix_sdiff z σ (interdictedSet x)
  have hfull := sum_marginalReturn_orderedPrefix z σ
  have hterm :
      ∑ t : Fin T, marginalReturn z (σ t) (orderedPrefix σ t) * (1 - x (σ t)) ≤
        ∑ t : Fin T,
          (if σ t ∈ interdictedSet x then 0
            else marginalReturn z (σ t) (orderedPrefix σ t \ interdictedSet x)) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    by_cases hmem : σ t ∈ interdictedSet x
    · simp [hmem, mem_interdictedSet_iff.mp hmem]
    · simp only [hmem, ↓reduceIte, (IsBinaryVec.notMem_interdictedSet_iff hx).mp hmem,
        sub_zero, mul_one]
      exact marginalReturn_le_of_subset_of_monotone hmono hsub Finset.sdiff_subset (σ t)
  have hrewrite :
      ∑ t : Fin T, marginalReturn z (σ t) (orderedPrefix σ t) * (1 - x (σ t)) =
        (∑ t : Fin T, marginalReturn z (σ t) (orderedPrefix σ t)) -
          ∑ t : Fin T, marginalReturn z (σ t) (orderedPrefix σ t) * x (σ t) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  linarith

end InterdictedAndAvailable

/-! ### Leader and follower feasibility, value function, and optimality -/

section KnapsackFeasibility

variable {ι N : Type*}

/-- A follower item selection `S : Finset N` satisfies the linear knapsack constraints `C(S) ≤ Q`
if `∑ i ∈ S, c l i ≤ Q l` for every constraint index `l : ι`. -/
def IsKnapsackFeasible (c : ι → N → ℝ) (Q : ι → ℝ) (S : Finset N) : Prop :=
  ∀ l, ∑ i ∈ S, c l i ≤ Q l

/-- Definitional equality for `IsKnapsackFeasible`. -/
theorem isKnapsackFeasible_def (c : ι → N → ℝ) (Q : ι → ℝ) (S : Finset N) :
    IsKnapsackFeasible c Q S = (∀ l, ∑ i ∈ S, c l i ≤ Q l) := by rfl

@[simp] theorem isKnapsackFeasible_iff {c : ι → N → ℝ} {Q : ι → ℝ} {S : Finset N} :
    IsKnapsackFeasible c Q S ↔ ∀ l, ∑ i ∈ S, c l i ≤ Q l := Iff.rfl

/-- The empty subset is knapsack-feasible if and only if every capacity `Q l` is nonnegative. -/
theorem isKnapsackFeasible_empty_iff {c : ι → N → ℝ} {Q : ι → ℝ} :
    IsKnapsackFeasible c Q ∅ ↔ ∀ l, 0 ≤ Q l := by
  simp

namespace IsKnapsackFeasible

/-- Coordinatewise knapsack bound for a knapsack-feasible set. -/
theorem apply {c : ι → N → ℝ} {Q : ι → ℝ} {S : Finset N} (hS : IsKnapsackFeasible c Q S) (l : ι) :
    ∑ i ∈ S, c l i ≤ Q l := hS l

/-- Downward monotonicity of knapsack feasibility under nonnegative item weights. -/
theorem of_subset {c : ι → N → ℝ} {Q : ι → ℝ} {S T : Finset N} (hS : IsKnapsackFeasible c Q S)
    (hc : ∀ l i, 0 ≤ c l i) (hTS : T ⊆ S) : IsKnapsackFeasible c Q T :=
  fun l ↦ (Finset.sum_le_sum_of_subset_of_nonneg hTS fun i _ _ ↦ hc l i).trans (hS l)

/-- Removing any subset `D` preserves knapsack feasibility under nonnegative item weights. -/
theorem sdiff [DecidableEq N] {c : ι → N → ℝ} {Q : ι → ℝ} {S : Finset N}
    (hS : IsKnapsackFeasible c Q S) (hc : ∀ l i, 0 ≤ c l i) (D : Finset N) :
    IsKnapsackFeasible c Q (S \ D) :=
  hS.of_subset hc Finset.sdiff_subset

/-- Replacing an element `a ∈ S` by an element `b` whose weight is at most that of `a` in every
knapsack constraint preserves knapsack feasibility when weights are nonnegative. -/
theorem insert_erase_of_le [DecidableEq N] {c : ι → N → ℝ} {Q : ι → ℝ} {S : Finset N}
    (hS : IsKnapsackFeasible c Q S) (hc : ∀ l i, 0 ≤ c l i) {a b : N} (ha : a ∈ S)
    (hba : ∀ l, c l b ≤ c l a) : IsKnapsackFeasible c Q (insert b (S.erase a)) := by
  intro l
  by_cases hb : b ∈ S.erase a
  · rw [Finset.insert_eq_of_mem hb]
    exact hS.of_subset hc (Finset.erase_subset a S) l
  · rw [Finset.sum_insert hb]
    have hsplit : c l a + ∑ i ∈ S.erase a, c l i = ∑ i ∈ S, c l i :=
      Finset.add_sum_erase S (c l) ha
    linarith [hba l, hS l]

end IsKnapsackFeasible

/-- A knapsack-feasible follower solution `S` is maximal if no knapsack-feasible superset strictly
contains `S`. -/
def IsMaximalFollowerSolution (c : ι → N → ℝ) (Q : ι → ℝ) (S : Finset N) : Prop :=
  IsKnapsackFeasible c Q S ∧ ∀ S', IsKnapsackFeasible c Q S' → S ⊆ S' → S' = S

/-- Definitional equality for `IsMaximalFollowerSolution`. -/
theorem isMaximalFollowerSolution_def (c : ι → N → ℝ) (Q : ι → ℝ) (S : Finset N) :
    IsMaximalFollowerSolution c Q S =
      (IsKnapsackFeasible c Q S ∧ ∀ S', IsKnapsackFeasible c Q S' → S ⊆ S' → S' = S) := by rfl

@[simp] theorem isMaximalFollowerSolution_iff {c : ι → N → ℝ} {Q : ι → ℝ} {S : Finset N} :
    IsMaximalFollowerSolution c Q S ↔
      IsKnapsackFeasible c Q S ∧ ∀ S', IsKnapsackFeasible c Q S' → S ⊆ S' → S' = S := Iff.rfl

namespace IsMaximalFollowerSolution

/-- Every maximal follower solution is knapsack-feasible. -/
theorem isKnapsackFeasible {c : ι → N → ℝ} {Q : ι → ℝ} {S : Finset N}
    (hS : IsMaximalFollowerSolution c Q S) : IsKnapsackFeasible c Q S := hS.1

/-- Any knapsack-feasible superset of a maximal follower solution equals it. -/
theorem eq_of_subset {c : ι → N → ℝ} {Q : ι → ℝ} {S S' : Finset N}
    (hS : IsMaximalFollowerSolution c Q S) (hS' : IsKnapsackFeasible c Q S') (hsub : S ⊆ S') :
    S' = S := hS.2 S' hS' hsub

/-- No knapsack-feasible solution strictly contains a maximal follower solution. -/
theorem not_ssubset {c : ι → N → ℝ} {Q : ι → ℝ} {S S' : Finset N}
    (hS : IsMaximalFollowerSolution c Q S) (hS' : IsKnapsackFeasible c Q S') : ¬ S ⊂ S' :=
  fun hss ↦ hss.ne.symm (hS.eq_of_subset hS' hss.subset)

end IsMaximalFollowerSolution

/-- Equivalent strict-inclusion characterization of maximal follower solutions. -/
theorem isMaximalFollowerSolution_iff_not_ssubset {c : ι → N → ℝ} {Q : ι → ℝ} {S : Finset N} :
    IsMaximalFollowerSolution c Q S ↔
      IsKnapsackFeasible c Q S ∧ ∀ S', IsKnapsackFeasible c Q S' → ¬ S ⊂ S' := by
  refine ⟨fun h ↦ ⟨h.1, fun S' hS' ↦ h.not_ssubset hS'⟩, fun ⟨hS, hmax⟩ ↦ ⟨hS, ?_⟩⟩
  intro S' hS' hsub
  by_contra hne
  exact hmax S' hS' (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ hne hEq.symm⟩)

/-- Every knapsack-feasible follower solution on a finite ground set is contained in some maximal
follower solution. -/
theorem exists_isMaximalFollowerSolution_superset [Finite N] {c : ι → N → ℝ} {Q : ι → ℝ}
    {S : Finset N} (hS : IsKnapsackFeasible c Q S) :
    ∃ T, S ⊆ T ∧ IsMaximalFollowerSolution c Q T := by
  classical
  have _ : Fintype N := Fintype.ofFinite N
  let F : Finset (Finset N) :=
    Finset.univ.filter (fun T : Finset N ↦ IsKnapsackFeasible c Q T ∧ S ⊆ T)
  have hFne : F.Nonempty :=
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, Finset.Subset.refl S⟩⟩
  obtain ⟨T, hTF, hTmax⟩ := F.exists_max_image Finset.card hFne
  have hTmem := (Finset.mem_filter.mp hTF).2
  refine ⟨T, hTmem.2, hTmem.1, fun T' hT' hTT' ↦ ?_⟩
  have hT'F : T' ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT', hTmem.2.trans hTT'⟩
  exact (Finset.eq_of_subset_of_card_le hTT' (hTmax T' hT'F)).symm

end KnapsackFeasibility

section GameFormulation

variable {ι M N : Type*} [Fintype N]

/-- A leader decision `x : N → ℝ` is feasible if it is binary and satisfies `A *ᵥ x ≤ b`. -/
def IsLeaderFeasible (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ) : Prop :=
  IsBinaryVec x ∧ A.mulVec x ≤ b

/-- Definitional equality for `IsLeaderFeasible`. -/
theorem isLeaderFeasible_def (A : Matrix M N ℝ) (b : M → ℝ) (x : N → ℝ) :
    IsLeaderFeasible A b x = (IsBinaryVec x ∧ A.mulVec x ≤ b) := by rfl

@[simp] theorem isLeaderFeasible_iff {A : Matrix M N ℝ} {b : M → ℝ} {x : N → ℝ} :
    IsLeaderFeasible A b x ↔ IsBinaryVec x ∧ A.mulVec x ≤ b := Iff.rfl

namespace IsLeaderFeasible

/-- Every leader-feasible vector is binary. -/
theorem isBinaryVec {A : Matrix M N ℝ} {b : M → ℝ} {x : N → ℝ} (hx : IsLeaderFeasible A b x) :
    IsBinaryVec x := hx.1

/-- Every leader-feasible vector lies in `[0, 1]^N`. -/
theorem isUnitBoxVec {A : Matrix M N ℝ} {b : M → ℝ} {x : N → ℝ} (hx : IsLeaderFeasible A b x) :
    IsUnitBoxVec x := hx.1.isUnitBoxVec

/-- Every leader-feasible vector satisfies the linear inequality system `A *ᵥ x ≤ b`. -/
theorem mulVec_le {A : Matrix M N ℝ} {b : M → ℝ} {x : N → ℝ} (hx : IsLeaderFeasible A b x) :
    A.mulVec x ≤ b := hx.2

end IsLeaderFeasible

/-- A follower item selection `S : Finset N` is feasible under interdiction vector `x` if it is
disjoint from `interdictedSet x` and satisfies the knapsack constraints `C(S) ≤ Q`. -/
def IsFollowerFeasible (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ) (S : Finset N) : Prop :=
  Disjoint S (interdictedSet x) ∧ IsKnapsackFeasible c Q S

/-- Definitional equality for `IsFollowerFeasible`. -/
theorem isFollowerFeasible_def (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ) (S : Finset N) :
    IsFollowerFeasible c Q x S = (Disjoint S (interdictedSet x) ∧ IsKnapsackFeasible c Q S) := by
  rfl

@[simp] theorem isFollowerFeasible_iff {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} {S : Finset N} :
    IsFollowerFeasible c Q x S ↔ Disjoint S (interdictedSet x) ∧ IsKnapsackFeasible c Q S :=
  Iff.rfl

/-- The empty subset is follower-feasible under `x` if and only if every capacity `Q l` is
nonnegative. -/
theorem isFollowerFeasible_empty_iff {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} :
    IsFollowerFeasible c Q x ∅ ↔ ∀ l, 0 ≤ Q l := by
  simp

namespace IsFollowerFeasible

/-- A follower-feasible set contains no interdicted items. -/
theorem disjoint {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} {S : Finset N}
    (hS : IsFollowerFeasible c Q x S) : Disjoint S (interdictedSet x) := hS.1

/-- Every follower-feasible set is knapsack-feasible. -/
theorem isKnapsackFeasible {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} {S : Finset N}
    (hS : IsFollowerFeasible c Q x S) : IsKnapsackFeasible c Q S := hS.2

/-- Downward monotonicity of follower feasibility under nonnegative item weights. -/
theorem of_subset {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} {S T : Finset N}
    (hS : IsFollowerFeasible c Q x S) (hc : ∀ l i, 0 ≤ c l i) (hTS : T ⊆ S) :
    IsFollowerFeasible c Q x T :=
  ⟨Finset.disjoint_of_subset_left hTS hS.1, hS.2.of_subset hc hTS⟩

end IsFollowerFeasible

/-- Removing the interdicted items of `x` from any knapsack-feasible set `S` yields a
follower-feasible set for `x` when item weights are nonnegative. -/
theorem isFollowerFeasible_sdiff_interdictedSet [DecidableEq N] {c : ι → N → ℝ} {Q : ι → ℝ}
    {S : Finset N} (hS : IsKnapsackFeasible c Q S) (hc : ∀ l i, 0 ≤ c l i) (x : N → ℝ) :
    IsFollowerFeasible c Q x (S \ interdictedSet x) :=
  ⟨Finset.sdiff_disjoint, hS.sdiff hc (interdictedSet x)⟩

/-- The finite set of all knapsack-feasible follower solutions `S ⊆ N`. -/
noncomputable def knapsackFeasibleFinset (c : ι → N → ℝ) (Q : ι → ℝ) : Finset (Finset N) :=
  @Finset.filter (Finset N) (IsKnapsackFeasible c Q) (Classical.decPred _) Finset.univ

/-- Definitional formula for `knapsackFeasibleFinset`. -/
theorem knapsackFeasibleFinset_def (c : ι → N → ℝ) (Q : ι → ℝ) :
    knapsackFeasibleFinset c Q =
      @Finset.filter (Finset N) (IsKnapsackFeasible c Q) (Classical.decPred _) Finset.univ := by
  rfl

@[simp] theorem mem_knapsackFeasibleFinset_iff {c : ι → N → ℝ} {Q : ι → ℝ} {S : Finset N} :
    S ∈ knapsackFeasibleFinset c Q ↔ IsKnapsackFeasible c Q S := by
  simp [knapsackFeasibleFinset_def]

/-- `knapsackFeasibleFinset c Q` is nonempty if and only if some knapsack-feasible set exists. -/
theorem knapsackFeasibleFinset_nonempty_iff {c : ι → N → ℝ} {Q : ι → ℝ} :
    (knapsackFeasibleFinset c Q).Nonempty ↔ ∃ S, IsKnapsackFeasible c Q S := by
  simp [Finset.Nonempty]

/-- If every knapsack capacity is nonnegative, then `knapsackFeasibleFinset c Q` is nonempty. -/
theorem knapsackFeasibleFinset_nonempty_of_nonneg {c : ι → N → ℝ} {Q : ι → ℝ}
    (hQ : ∀ l, 0 ≤ Q l) : (knapsackFeasibleFinset c Q).Nonempty :=
  ⟨∅, mem_knapsackFeasibleFinset_iff.mpr (isKnapsackFeasible_empty_iff.mpr hQ)⟩

/-- The finite set of all follower-feasible solutions `S ⊆ N` under interdiction vector `x`. -/
noncomputable def followerFeasibleFinset (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ) :
    Finset (Finset N) :=
  @Finset.filter (Finset N) (IsFollowerFeasible c Q x) (Classical.decPred _) Finset.univ

/-- Definitional formula for `followerFeasibleFinset`. -/
theorem followerFeasibleFinset_def (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ) :
    followerFeasibleFinset c Q x =
      @Finset.filter (Finset N) (IsFollowerFeasible c Q x) (Classical.decPred _) Finset.univ := by
  rfl

@[simp] theorem mem_followerFeasibleFinset_iff {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ}
    {S : Finset N} : S ∈ followerFeasibleFinset c Q x ↔ IsFollowerFeasible c Q x S := by
  simp [followerFeasibleFinset_def]

/-- Every follower-feasible set for `x` lies in `knapsackFeasibleFinset c Q`. -/
theorem followerFeasibleFinset_subset_knapsackFeasibleFinset (c : ι → N → ℝ) (Q : ι → ℝ)
    (x : N → ℝ) : followerFeasibleFinset c Q x ⊆ knapsackFeasibleFinset c Q := by
  intro S hS
  exact mem_knapsackFeasibleFinset_iff.mpr (mem_followerFeasibleFinset_iff.mp hS).2

/-- `followerFeasibleFinset c Q x` is nonempty if and only if some follower-feasible set exists. -/
theorem followerFeasibleFinset_nonempty_iff {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ} :
    (followerFeasibleFinset c Q x).Nonempty ↔ ∃ S, IsFollowerFeasible c Q x S := by
  simp [Finset.Nonempty]

/-- If every knapsack capacity is nonnegative, then `followerFeasibleFinset c Q x` is nonempty for
every `x`. -/
theorem followerFeasibleFinset_nonempty_of_nonneg {c : ι → N → ℝ} {Q : ι → ℝ}
    (hQ : ∀ l, 0 ≤ Q l) (x : N → ℝ) : (followerFeasibleFinset c Q x).Nonempty :=
  ⟨∅, mem_followerFeasibleFinset_iff.mpr (isFollowerFeasible_empty_iff.mpr hQ)⟩

/-- The follower's optimal objective value `Φ(x) = max {z S | IsFollowerFeasible c Q x S}`,
defaulting to `0` when the follower feasible set is empty. -/
noncomputable def followerValue (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ) : ℝ :=
  if h : (followerFeasibleFinset c Q x).Nonempty then
    (followerFeasibleFinset c Q x).sup' h z
  else 0

/-- Definitional formula for `followerValue`. -/
theorem followerValue_def (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (x : N → ℝ) :
    followerValue z c Q x =
      if h : (followerFeasibleFinset c Q x).Nonempty then
        (followerFeasibleFinset c Q x).sup' h z
      else 0 := by rfl

/-- When `followerFeasibleFinset c Q x` is nonempty, `followerValue` equals its `Finset.sup'`. -/
theorem followerValue_eq_sup' {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ}
    (h : (followerFeasibleFinset c Q x).Nonempty) :
    followerValue z c Q x = (followerFeasibleFinset c Q x).sup' h z := by
  simp [followerValue_def, h]

/-- When `followerFeasibleFinset c Q x` is empty, `followerValue` equals `0`. -/
theorem followerValue_eq_zero_of_not_nonempty {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ}
    {x : N → ℝ} (h : ¬ (followerFeasibleFinset c Q x).Nonempty) :
    followerValue z c Q x = 0 := by
  simp [followerValue_def, h]

/-- Every follower-feasible set `S` has objective value at most `followerValue z c Q x`. -/
theorem le_followerValue {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ}
    {S : Finset N} (hS : IsFollowerFeasible c Q x S) :
    z S ≤ followerValue z c Q x := by
  have hmem : S ∈ followerFeasibleFinset c Q x := mem_followerFeasibleFinset_iff.mpr hS
  have hne : (followerFeasibleFinset c Q x).Nonempty := ⟨S, hmem⟩
  rw [followerValue_eq_sup' hne]
  exact Finset.le_sup' z hmem

/-- When the follower feasible set is nonempty, `followerValue z c Q x ≤ w` holds if and only if
every follower-feasible set `S` satisfies `z S ≤ w`. -/
theorem followerValue_le_iff {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ}
    (hne : (followerFeasibleFinset c Q x).Nonempty) {w : ℝ} :
    followerValue z c Q x ≤ w ↔ ∀ S, IsFollowerFeasible c Q x S → z S ≤ w := by
  rw [followerValue_eq_sup' hne, Finset.sup'_le_iff]
  simp

/-- Whenever `followerFeasibleFinset c Q x` is nonempty, `followerValue z c Q x` is attained by a
follower-feasible set `S`. -/
theorem exists_isFollowerFeasible_eq_followerValue {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ}
    {x : N → ℝ} (hne : (followerFeasibleFinset c Q x).Nonempty) :
    ∃ S, IsFollowerFeasible c Q x S ∧ z S = followerValue z c Q x := by
  obtain ⟨S, hS, hmax⟩ := (followerFeasibleFinset c Q x).exists_mem_eq_sup' hne z
  exact ⟨S, mem_followerFeasibleFinset_iff.mp hS, (followerValue_eq_sup' hne).symm ▸ hmax.symm⟩

/-- When the follower feasible set is nonempty, `followerValue z c Q x` is the greatest element of
the image of `z` on follower-feasible sets. -/
theorem isGreatest_followerValue {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {x : N → ℝ}
    (hne : (followerFeasibleFinset c Q x).Nonempty) :
    IsGreatest (z '' {S | IsFollowerFeasible c Q x S}) (followerValue z c Q x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hS, hzS⟩ := exists_isFollowerFeasible_eq_followerValue hne
    exact ⟨S, hS, hzS⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact le_followerValue hS

/-- Two vectors with the same interdicted set induce the same follower value. -/
theorem followerValue_congr_interdictedSet {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ}
    {x y : N → ℝ} (h : interdictedSet x = interdictedSet y) :
    followerValue z c Q x = followerValue z c Q y := by
  have hset : followerFeasibleFinset c Q x = followerFeasibleFinset c Q y := by
    ext S
    simp [h]
  simp only [followerValue_def, hset]

/-- Increasing the interdicted set cannot increase the follower value (provided the more restricted
follower problem remains feasible). -/
theorem followerValue_antitone_interdictedSet {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ}
    {x y : N → ℝ} (hxy : interdictedSet x ⊆ interdictedSet y)
    (hne : (followerFeasibleFinset c Q y).Nonempty) :
    followerValue z c Q y ≤ followerValue z c Q x := by
  rw [followerValue_le_iff hne]
  intro S hS
  exact le_followerValue ⟨Finset.disjoint_of_subset_right hxy hS.1, hS.2⟩

/-- Feasibility of `(w, x)` in the single-level epigraph reformulation: `x` is leader-feasible and
`followerValue z c Q x ≤ w`. -/
def IsSingleLevelFeasible (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (A : Matrix M N ℝ)
    (b : M → ℝ) (w : ℝ) (x : N → ℝ) : Prop :=
  IsLeaderFeasible A b x ∧ followerValue z c Q x ≤ w

/-- Definitional equality for `IsSingleLevelFeasible`. -/
theorem isSingleLevelFeasible_def (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (A : Matrix M N ℝ) (b : M → ℝ) (w : ℝ) (x : N → ℝ) :
    IsSingleLevelFeasible z c Q A b w x =
      (IsLeaderFeasible A b x ∧ followerValue z c Q x ≤ w) := by rfl

@[simp] theorem isSingleLevelFeasible_iff {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ}
    {A : Matrix M N ℝ} {b : M → ℝ} {w : ℝ} {x : N → ℝ} :
    IsSingleLevelFeasible z c Q A b w x ↔
      IsLeaderFeasible A b x ∧ followerValue z c Q x ≤ w := Iff.rfl

namespace IsSingleLevelFeasible

/-- The leader component of a single-level feasible pair is leader-feasible. -/
theorem isLeaderFeasible {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ}
    {b : M → ℝ} {w : ℝ} {x : N → ℝ} (h : IsSingleLevelFeasible z c Q A b w x) :
    IsLeaderFeasible A b x := h.1

/-- The epigraph variable `w` upper-bounds `followerValue z c Q x`. -/
theorem followerValue_le {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ}
    {b : M → ℝ} {w : ℝ} {x : N → ℝ} (h : IsSingleLevelFeasible z c Q A b w x) :
    followerValue z c Q x ≤ w := h.2

/-- Every follower-feasible set for `x` has objective value at most `w`. -/
theorem le_of_isFollowerFeasible {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ}
    {A : Matrix M N ℝ} {b : M → ℝ} {w : ℝ} {x : N → ℝ}
    (h : IsSingleLevelFeasible z c Q A b w x) {S : Finset N}
    (hS : IsFollowerFeasible c Q x S) : z S ≤ w :=
  (le_followerValue hS).trans h.2

end IsSingleLevelFeasible

/-- A leader decision `x` is optimal for the submodular interdiction game if it is leader-feasible
and minimizes `followerValue z c Q` over all leader-feasible strategies. -/
def IsLeaderOptimal (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (A : Matrix M N ℝ)
    (b : M → ℝ) (x : N → ℝ) : Prop :=
  IsLeaderFeasible A b x ∧
    ∀ x', IsLeaderFeasible A b x' → followerValue z c Q x ≤ followerValue z c Q x'

/-- Definitional equality for `IsLeaderOptimal`. -/
theorem isLeaderOptimal_def (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ) (A : Matrix M N ℝ)
    (b : M → ℝ) (x : N → ℝ) :
    IsLeaderOptimal z c Q A b x =
      (IsLeaderFeasible A b x ∧
        ∀ x', IsLeaderFeasible A b x' → followerValue z c Q x ≤ followerValue z c Q x') := by rfl

@[simp] theorem isLeaderOptimal_iff {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ}
    {A : Matrix M N ℝ} {b : M → ℝ} {x : N → ℝ} :
    IsLeaderOptimal z c Q A b x ↔
      IsLeaderFeasible A b x ∧
        ∀ x', IsLeaderFeasible A b x' → followerValue z c Q x ≤ followerValue z c Q x' :=
  Iff.rfl

namespace IsLeaderOptimal

/-- Every leader-optimal strategy is leader-feasible. -/
theorem isLeaderFeasible {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ}
    {b : M → ℝ} {x : N → ℝ} (hx : IsLeaderOptimal z c Q A b x) :
    IsLeaderFeasible A b x := hx.1

/-- A leader-optimal strategy achieves a follower value no larger than any leader-feasible
strategy. -/
theorem le_followerValue {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ}
    {b : M → ℝ} {x : N → ℝ} (hx : IsLeaderOptimal z c Q A b x) {x' : N → ℝ}
    (hx' : IsLeaderFeasible A b x') : followerValue z c Q x ≤ followerValue z c Q x' :=
  hx.2 x' hx'

/-- The follower value of a leader-optimal strategy is the least value attainable over all
leader-feasible strategies. -/
theorem isLeast_followerValue {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ} {A : Matrix M N ℝ}
    {b : M → ℝ} {x : N → ℝ} (hx : IsLeaderOptimal z c Q A b x) :
    IsLeast (followerValue z c Q '' {x' | IsLeaderFeasible A b x'}) (followerValue z c Q x) := by
  refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
  rintro _ ⟨x', hx', rfl⟩
  exact hx.2 x' hx'

end IsLeaderOptimal

end GameFormulation

/-! ### Existence of optimal leader strategies and single-level/big-M reformulations -/

section Reformulations

variable {ι M N : Type*} [Fintype N]

/-- Whenever the leader feasible region is nonempty, there exists an optimal binary leader
strategy minimizing the follower value function. -/
theorem exists_isLeaderOptimal (z : Finset N → ℝ) (c : ι → N → ℝ) (Q : ι → ℝ)
    (A : Matrix M N ℝ) (b : M → ℝ) (hfeas : ∃ x, IsLeaderFeasible A b x) :
    ∃ x, IsLeaderOptimal z c Q A b x := by
  classical
  let ind : Finset N → N → ℝ := fun D i ↦ if i ∈ D then 1 else 0
  let F : Finset (Finset N) := Finset.univ.filter (fun D ↦ IsLeaderFeasible A b (ind D))
  obtain ⟨x₀, hx₀⟩ := hfeas
  have hFne : F.Nonempty := by
    refine ⟨interdictedSet x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hEq : ind (interdictedSet x₀) = x₀ :=
      (IsBinaryVec.eq_indicator_interdictedSet hx₀.isBinaryVec).symm
    rwa [hEq]
  obtain ⟨D, hDF, hDmin⟩ := F.exists_min_image (fun D ↦ followerValue z c Q (ind D)) hFne
  refine ⟨ind D, (Finset.mem_filter.mp hDF).2, fun x' hx' ↦ ?_⟩
  have hEq' : ind (interdictedSet x') = x' :=
    (IsBinaryVec.eq_indicator_interdictedSet hx'.isBinaryVec).symm
  have hmem : interdictedSet x' ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rwa [hEq']
  have hle := hDmin (interdictedSet x') hmem
  rwa [hEq'] at hle

/-- Big-M value-function characterization: for a binary vector `x` with nonempty follower feasible
set and a valid big-M penalty vector `bigM : N → ℝ`, `followerValue z c Q x` is the greatest value
of `z S - ∑ i ∈ S, bigM i * x i` over all knapsack-feasible sets `S`. -/
theorem isGreatest_bigM_followerValue {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ}
    {x : N → ℝ} (hx : IsBinaryVec x) (hne : (followerFeasibleFinset c Q x).Nonempty)
    {bigM : N → ℝ}
    (hM : ∀ S, IsKnapsackFeasible c Q S → z S - ∑ i ∈ S, bigM i * x i ≤ followerValue z c Q x) :
    IsGreatest {v | ∃ S, IsKnapsackFeasible c Q S ∧ v = z S - ∑ i ∈ S, bigM i * x i}
      (followerValue z c Q x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hS, hzS⟩ := exists_isFollowerFeasible_eq_followerValue (z := z) hne
    refine ⟨S, hS.isKnapsackFeasible, ?_⟩
    rw [IsBinaryVec.sum_mul_eq_zero_of_disjoint hx hS.disjoint bigM, sub_zero, hzS]
  · rintro v ⟨S, hS, rfl⟩
    exact hM S hS

/-- Equivalence between single-level epigraph feasibility and satisfaction of all big-M
interdiction cuts, assuming nonempty follower feasible sets and a valid big-M penalty vector
`bigM : N → ℝ` on all leader-feasible strategies. -/
theorem isSingleLevelFeasible_iff_forall_bigM {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ}
    {A : Matrix M N ℝ} {b : M → ℝ} {bigM : N → ℝ}
    (hne : ∀ x, IsLeaderFeasible A b x → (followerFeasibleFinset c Q x).Nonempty)
    (hM : ∀ x, IsLeaderFeasible A b x → ∀ S, IsKnapsackFeasible c Q S →
      z S - ∑ i ∈ S, bigM i * x i ≤ followerValue z c Q x)
    {w : ℝ} {x : N → ℝ} :
    IsSingleLevelFeasible z c Q A b w x ↔
      IsLeaderFeasible A b x ∧
        ∀ S, IsKnapsackFeasible c Q S → z S - ∑ i ∈ S, bigM i * x i ≤ w := by
  constructor
  · rintro ⟨hx, hw⟩
    exact ⟨hx, fun S hS ↦ (hM x hx S hS).trans hw⟩
  · rintro ⟨hx, hcut⟩
    refine ⟨hx, ?_⟩
    obtain ⟨S, hS, hzS⟩ := exists_isFollowerFeasible_eq_followerValue (z := z) (hne x hx)
    have hSval := hcut S hS.isKnapsackFeasible
    rw [IsBinaryVec.sum_mul_eq_zero_of_disjoint hx.isBinaryVec hS.disjoint bigM,
      sub_zero, hzS] at hSval
    exact hSval

/-- Equivalence of optimal values between the single-level epigraph formulation and the bilevel
min-max submodular interdiction game. -/
theorem isLeast_singleLevel_iff {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ}
    {A : Matrix M N ℝ} {b : M → ℝ} {v : ℝ} :
    IsLeast {w | ∃ x, IsSingleLevelFeasible z c Q A b w x} v ↔
      IsLeast (followerValue z c Q '' {x | IsLeaderFeasible A b x}) v := by
  constructor
  · rintro ⟨⟨x, hx, hxv⟩, hlb⟩
    refine ⟨?_, ?_⟩
    · have hvx : v ≤ followerValue z c Q x := hlb ⟨x, hx, le_rfl⟩
      exact ⟨x, hx, le_antisymm hxv hvx⟩
    · rintro _ ⟨x', hx', rfl⟩
      exact hlb ⟨x', hx', le_rfl⟩
  · rintro ⟨⟨x, hx, hxv⟩, hlb⟩
    refine ⟨⟨x, hx, le_of_eq hxv⟩, ?_⟩
    rintro w ⟨x', hx', hxw⟩
    exact (hlb ⟨x', hx', rfl⟩).trans hxw

/-- Equivalence of optimal leader strategies between the bilevel game and the single-level
epigraph reformulation `(2)--(5)`. -/
theorem isLeaderOptimal_iff_singleLevel {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ}
    {A : Matrix M N ℝ} {b : M → ℝ} {x : N → ℝ} :
    IsLeaderOptimal z c Q A b x ↔
      ∃ w : ℝ, IsSingleLevelFeasible z c Q A b w x ∧
        ∀ w' : ℝ, ∀ x' : N → ℝ, IsSingleLevelFeasible z c Q A b w' x' → w ≤ w' := by
  constructor
  · intro hx
    refine ⟨followerValue z c Q x, ⟨hx.1, le_rfl⟩, fun w' x' hx' ↦ ?_⟩
    exact (hx.2 x' hx'.1).trans hx'.2
  · rintro ⟨w, ⟨hx, hxw⟩, hmin⟩
    refine ⟨hx, fun x' hx' ↦ ?_⟩
    exact hxw.trans (hmin (followerValue z c Q x') x' ⟨hx', le_rfl⟩)

/-- Equivalence of optimal values between the big-M cut reformulation and the bilevel min-max
submodular interdiction game under valid big-M penalties and nonempty follower feasible sets. -/
theorem isLeast_bigM_iff {z : Finset N → ℝ} {c : ι → N → ℝ} {Q : ι → ℝ}
    {A : Matrix M N ℝ} {b : M → ℝ} {bigM : N → ℝ}
    (hne : ∀ x, IsLeaderFeasible A b x → (followerFeasibleFinset c Q x).Nonempty)
    (hM : ∀ x, IsLeaderFeasible A b x → ∀ S, IsKnapsackFeasible c Q S →
      z S - ∑ i ∈ S, bigM i * x i ≤ followerValue z c Q x)
    {v : ℝ} :
    IsLeast {w | ∃ x, IsLeaderFeasible A b x ∧
        ∀ S, IsKnapsackFeasible c Q S → z S - ∑ i ∈ S, bigM i * x i ≤ w} v ↔
      IsLeast (followerValue z c Q '' {x | IsLeaderFeasible A b x}) v := by
  have hset :
      {w | ∃ x, IsLeaderFeasible A b x ∧
          ∀ S, IsKnapsackFeasible c Q S → z S - ∑ i ∈ S, bigM i * x i ≤ w} =
        {w | ∃ x, IsSingleLevelFeasible z c Q A b w x} := by
    ext w
    simp only [Set.mem_ofPred_eq, isSingleLevelFeasible_iff_forall_bigM hne hM]
  rw [hset, isLeast_singleLevel_iff]

end Reformulations

end Papers.arxiv_2103_15788
