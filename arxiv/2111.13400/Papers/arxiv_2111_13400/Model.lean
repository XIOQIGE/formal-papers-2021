module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Leitner, Ivana Ljubić, Michele
   Monaci, Markus Sinnl, Kübra Tanınmış, "An Exact Method for Fortification Games",
   arXiv:2111.13400, https://arxiv.org/abs/2111.13400, DOI:
   https://doi.org/10.1016/j.ejor.2022.10.038. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Level 0-1 Fortification Games: Core Model and Penalty Reformulation

Core mathematical formulation of three-level 0-1 defender–attacker–defender fortification games
from Markus Leitner, Ivana Ljubić, Michele Monaci, Markus Sinnl, and Kübra Tanınmış,
*An Exact Method for Fortification Games* (`arXiv:2111.13400v2`,
`main_v2.tex`).

## Main declarations

- **Game data structure**: `FortificationGame`.
- **Feasible regions, support, and modifications**: `FortificationGame.fortSet`,
  `FortificationGame.interdictSet`, `FortificationGame.interdictSetAt`,
  `FortificationGame.prohibitedRecourseSet`, `FortificationGame.support`,
  `FortificationGame.fortDrop`, `FortificationGame.residualInterdict`, together with
  membership/evaluation lemmas and feasibility preservation (`FortificationGame.zero_mem_fortSet`,
  `FortificationGame.zero_mem_interdictSet`, `FortificationGame.zero_mem_interdictSetAt`,
  `FortificationGame.fortDrop_mem_interdictSet`,
  `FortificationGame.residualInterdict_mem_interdictSetAt`).
- **Objectives, value functions, finiteness, and attainment**: `FortificationGame.recourseObj`,
  `FortificationGame.interdictVal`, `FortificationGame.fortVal`, `FortificationGame.optVal`,
  `FortificationGame.finite_setOf_isBinaryVec`, `FortificationGame.finite_fortSet`,
  `FortificationGame.finite_interdictSet`, `FortificationGame.finite_interdictSetAt`,
  `FortificationGame.finite_recourseSet`, `FortificationGame.exists_isMinOn_recourseObj`,
  `FortificationGame.isLeast_recourseObj_interdictVal`,
  `FortificationGame.interdictVal_le_recourseObj`, `FortificationGame.le_interdictVal`,
  `FortificationGame.interdictVal_mono_left`, `FortificationGame.exists_isMaxOn_interdictVal`,
  `FortificationGame.isGreatest_interdictVal_fortVal`,
  `FortificationGame.interdictVal_le_fortVal`, `FortificationGame.fortVal_le`,
  `FortificationGame.exists_isMinOn_fortVal`, `FortificationGame.isLeast_fortVal_optVal`,
  `FortificationGame.optVal_le_fortVal`, `FortificationGame.le_optVal`.
- **Prohibition-to-penalty exactness**: `FortificationGame.prohibitedRecourseVal`,
  `FortificationGame.prohibitedFortVal`, `FortificationGame.prohibitedOptVal`,
  `FortificationGame.prohibitedGame`,
  `FortificationGame.prohibitedRecourseVal_eq_interdictVal_penalty`,
  `FortificationGame.prohibitedFortVal_eq_fortVal_penalty`,
  `FortificationGame.prohibitedOptVal_eq_optVal_penalty`,
  `FortificationGame.prohibitedRecourseVal_eq_interdictVal_of_sum_abs_le`,
  `FortificationGame.prohibitedOptVal_eq_optVal_of_sum_abs_le`,
  `FortificationGame.prohibitedRecourseSet_nonempty_of_downMonotone`,
  `FortificationGame.prohibitedRecourseVal_eq_interdictVal_of_downMonotone`,
  `FortificationGame.prohibitedFortVal_eq_fortVal_of_downMonotone`,
  `FortificationGame.prohibitedOptVal_eq_optVal_of_downMonotone`.
- **Intended-domain witness**: `FortificationGame.twoAssetKnapsackGame`.

## Source correspondence

Covers `main_v2.tex`:
- Section 1 (`\label{eq:P1}`, lines 133–148): `FortificationGame`, `fortSet`, `interdictSet`,
  `interdictSetAt`, `recourseObj`, `interdictVal`, `fortVal`, `optVal`.
- Section 1, Remark 1 (`\label{remark_P1}`, lines 162–181) and Section 4.1 down-monotonicity
  (`lines 944–950`): `prohibitedRecourseSet`, `prohibitedRecourseVal`, `prohibitedFortVal`,
  `prohibitedOptVal`, `prohibitedGame`, and the prohibition-to-penalty equivalence theorems.
- Section 2.1 (`lines 288–299`), Section 2.2 (`lines 356–361`, `lines 430–448`): value function
  notation (`interdictVal`, `fortVal`), `support`, `fortDrop`, and `residualInterdict`.

-/

@[expose] public section

namespace Papers.arxiv_2111_13400

/-- A three-level 0-1 fortification game over asset index type `N`, storing fortification costs
`f`, interdiction costs `g`, depreciation penalties `d`, recourse costs `c`, fortification budget
`B_F`, interdiction budget `B_I`, and recourse feasible set `Y`. -/
@[ext]
structure FortificationGame (N : Type*) where
  /-- Fortification cost `f_i` for each asset `i ∈ N`. -/
  fortCost : N → ℝ
  /-- Interdiction cost `g_i` for each asset `i ∈ N`. -/
  interdictCost : N → ℝ
  /-- Depreciation cost `d_i` added when asset `i ∈ N` is both interdicted and used. -/
  deprecCost : N → ℝ
  /-- Nominal recourse objective coefficient `c_i` for each asset `i ∈ N`. -/
  recourseCost : N → ℝ
  /-- Fortification budget `B_F`. -/
  fortBudget : ℝ
  /-- Interdiction budget `B_I`. -/
  interdictBudget : ℝ
  /-- Feasible region `Y ⊆ {0, 1}^N` of the third-level recourse problem. -/
  recourseSet : Set (N → ℝ)

namespace FortificationGame

/-! ### Feasible regions, support, and strategy modifications -/

section FeasibleSetsAndModifications

variable {N : Type*}

/-- Set `W` of feasible binary fortification strategies `w : N → ℝ` satisfying `f ⬝ᵥ w ≤ B_F`. -/
def fortSet [Fintype N] (G : FortificationGame N) : Set (N → ℝ) :=
  {w | Optimization.IsBinaryVec w ∧ G.fortCost ⬝ᵥ w ≤ G.fortBudget}

lemma fortSet_def [Fintype N] (G : FortificationGame N) :
    G.fortSet = {w | Optimization.IsBinaryVec w ∧ G.fortCost ⬝ᵥ w ≤ G.fortBudget} := rfl

@[simp, grind =]
lemma mem_fortSet_iff [Fintype N] (G : FortificationGame N) {w : N → ℝ} :
    w ∈ G.fortSet ↔ Optimization.IsBinaryVec w ∧ G.fortCost ⬝ᵥ w ≤ G.fortBudget := Iff.rfl

/-- Set `X` of feasible binary interdiction strategies `x : N → ℝ` satisfying `g ⬝ᵥ x ≤ B_I`. -/
def interdictSet [Fintype N] (G : FortificationGame N) : Set (N → ℝ) :=
  {x | Optimization.IsBinaryVec x ∧ G.interdictCost ⬝ᵥ x ≤ G.interdictBudget}

lemma interdictSet_def [Fintype N] (G : FortificationGame N) :
    G.interdictSet = {x | Optimization.IsBinaryVec x ∧ G.interdictCost ⬝ᵥ x ≤ G.interdictBudget} :=
  rfl

@[simp, grind =]
lemma mem_interdictSet_iff [Fintype N] (G : FortificationGame N) {x : N → ℝ} :
    x ∈ G.interdictSet ↔ Optimization.IsBinaryVec x ∧ G.interdictCost ⬝ᵥ x ≤ G.interdictBudget :=
  Iff.rfl

/-- Set `X(w)` of interdiction strategies `x ∈ X` respecting fortification `w` via `x ≤ 1 - w`. -/
def interdictSetAt [Fintype N] (G : FortificationGame N) (w : N → ℝ) : Set (N → ℝ) :=
  {x ∈ G.interdictSet | ∀ i, x i ≤ 1 - w i}

lemma interdictSetAt_def [Fintype N] (G : FortificationGame N) (w : N → ℝ) :
    G.interdictSetAt w = {x ∈ G.interdictSet | ∀ i, x i ≤ 1 - w i} := rfl

@[simp, grind =]
lemma mem_interdictSetAt_iff [Fintype N] (G : FortificationGame N) {w x : N → ℝ} :
    x ∈ G.interdictSetAt w ↔ x ∈ G.interdictSet ∧ ∀ i, x i ≤ 1 - w i := Iff.rfl

/-- Every strategy in `G.interdictSetAt w` belongs to `G.interdictSet`. -/
theorem interdictSetAt_subset_interdictSet [Fintype N] (G : FortificationGame N) (w : N → ℝ) :
    G.interdictSetAt w ⊆ G.interdictSet :=
  fun _ hx ↦ hx.1

/-- Recourse feasible set `Y(x)` when interdiction `x` prohibits asset usage (`y ≤ 1 - x`). -/
def prohibitedRecourseSet (G : FortificationGame N) (x : N → ℝ) : Set (N → ℝ) :=
  {y ∈ G.recourseSet | ∀ i, y i ≤ 1 - x i}

lemma prohibitedRecourseSet_def (G : FortificationGame N) (x : N → ℝ) :
    G.prohibitedRecourseSet x = {y ∈ G.recourseSet | ∀ i, y i ≤ 1 - x i} := rfl

@[simp, grind =]
lemma mem_prohibitedRecourseSet_iff (G : FortificationGame N) {x y : N → ℝ} :
    y ∈ G.prohibitedRecourseSet x ↔ y ∈ G.recourseSet ∧ ∀ i, y i ≤ 1 - x i := Iff.rfl

/-- Every strategy in `G.prohibitedRecourseSet x` belongs to `G.recourseSet`. -/
theorem prohibitedRecourseSet_subset_recourseSet (G : FortificationGame N) (x : N → ℝ) :
    G.prohibitedRecourseSet x ⊆ G.recourseSet :=
  fun _ hy ↦ hy.1

/-- Support `S(x) = {i ∈ N : x i = 1}` of a binary strategy vector `x : N → ℝ`. -/
noncomputable def support [Fintype N] (x : N → ℝ) : Finset N :=
  @Finset.filter N (fun i ↦ x i = 1) (Classical.decPred _) Finset.univ

lemma support_def [Fintype N] (x : N → ℝ) :
    support x = @Finset.filter N (fun i ↦ x i = 1) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_support_iff [Fintype N] {x : N → ℝ} {i : N} : i ∈ support x ↔ x i = 1 := by
  simp [support]

/-- Modified strategy obtained from `x` by zeroing out all coordinates in `P`. -/
noncomputable def fortDrop (x : N → ℝ) (P : Finset N) : N → ℝ :=
  fun i ↦ @ite ℝ (i ∈ P) (Classical.propDecidable _) 0 (x i)

lemma fortDrop_def (x : N → ℝ) (P : Finset N) :
    fortDrop x P = fun i ↦ @ite ℝ (i ∈ P) (Classical.propDecidable _) 0 (x i) := rfl

@[simp, grind =]
lemma fortDrop_apply (x : N → ℝ) (P : Finset N) (i : N) :
    fortDrop x P i = @ite ℝ (i ∈ P) (Classical.propDecidable _) 0 (x i) := rfl

/-- Evaluation of `fortDrop x P` at a coordinate inside `P`. -/
theorem fortDrop_of_mem {x : N → ℝ} {P : Finset N} {i : N} (hi : i ∈ P) :
    fortDrop x P i = 0 := by
  simp [hi]

/-- Evaluation of `fortDrop x P` at a coordinate outside `P`. -/
theorem fortDrop_of_notMem {x : N → ℝ} {P : Finset N} {i : N} (hi : i ∉ P) :
    fortDrop x P i = x i := by
  simp [hi]

/-- Zeroing out coordinates in `P` preserves binarity of `x`. -/
theorem isBinaryVec_fortDrop {x : N → ℝ} (hx : Optimization.IsBinaryVec x) (P : Finset N) :
    Optimization.IsBinaryVec (fortDrop x P) := fun i ↦ by
  by_cases hi : i ∈ P
  · rw [fortDrop_of_mem hi]; exact Optimization.isBinary_zero
  · rw [fortDrop_of_notMem hi]; exact hx i

/-- On a nonnegative vector `x`, `fortDrop x P` is coordinatewise bounded above by `x`. -/
theorem fortDrop_le_self {x : N → ℝ} (hx : ∀ i, 0 ≤ x i) (P : Finset N) (i : N) :
    fortDrop x P i ≤ x i := by
  by_cases hi : i ∈ P
  · rw [fortDrop_of_mem hi]; exact hx i
  · rw [fortDrop_of_notMem hi]

/-- Dropping coordinates in `P ∩ support x` agrees with `fortDrop x P` when `x` is binary. -/
theorem fortDrop_inter_support_eq [Fintype N] [DecidableEq N] {x : N → ℝ}
    (hx : Optimization.IsBinaryVec x) (P : Finset N) :
    fortDrop x (P ∩ support x) = fortDrop x P := by
  ext i
  by_cases hiP : i ∈ P
  · by_cases hix : i ∈ support x
    · rw [fortDrop_of_mem (Finset.mem_inter.mpr ⟨hiP, hix⟩), fortDrop_of_mem hiP]
    · rw [fortDrop_of_notMem (fun h ↦ hix (Finset.mem_inter.mp h).2), fortDrop_of_mem hiP]
      exact (hx i).eq_zero_of_ne_one (by simpa using hix)
  · rw [fortDrop_of_notMem (fun h ↦ hiP (Finset.mem_inter.mp h).1), fortDrop_of_notMem hiP]

/-- Residual strategy `i ↦ x i * (1 - w i)` removing assets blocked by `w`. -/
noncomputable def residualInterdict (x w : N → ℝ) : N → ℝ :=
  fun i ↦ x i * (1 - w i)

lemma residualInterdict_def (x w : N → ℝ) :
    residualInterdict x w = fun i ↦ x i * (1 - w i) := rfl

@[simp, grind =]
lemma residualInterdict_apply (x w : N → ℝ) (i : N) :
    residualInterdict x w i = x i * (1 - w i) := rfl

/-- The residual strategy of two binary vectors is binary. -/
theorem isBinaryVec_residualInterdict {x w : N → ℝ} (hx : Optimization.IsBinaryVec x)
    (hw : Optimization.IsBinaryVec w) : Optimization.IsBinaryVec (residualInterdict x w) :=
  fun i ↦ (hx i).mul (hw i).one_sub

/-- For nonnegative `x` and `w`, `residualInterdict x w` is coordinatewise at most `x`. -/
theorem residualInterdict_le_left {x w : N → ℝ} (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (i : N) :
    residualInterdict x w i ≤ x i := by
  rw [residualInterdict_apply]
  have hle : 1 - w i ≤ 1 := sub_le_self 1 (hw i)
  simpa using mul_le_mul_of_nonneg_left hle (hx i)

/-- For `x ≤ 1` and `w ≤ 1`, `residualInterdict x w` satisfies `≤ 1 - w` coordinatewise. -/
theorem residualInterdict_le_one_sub {x w : N → ℝ} (hx : ∀ i, x i ≤ 1) (hw : ∀ i, w i ≤ 1)
    (i : N) : residualInterdict x w i ≤ 1 - w i := by
  rw [residualInterdict_apply]
  simpa using mul_le_mul_of_nonneg_right (hx i) (sub_nonneg.mpr (hw i))

/-- Dropping `support w` agrees with `residualInterdict x w` whenever `w` is binary. -/
theorem fortDrop_support_eq_residualInterdict [Fintype N] (x : N → ℝ) {w : N → ℝ}
    (hw : Optimization.IsBinaryVec w) :
    fortDrop x (support w) = residualInterdict x w := by
  ext i
  rcases hw i with hw0 | hw1
  · have hnot : i ∉ support w := by
      rw [mem_support_iff, hw0]
      norm_num
    rw [fortDrop_of_notMem hnot, residualInterdict_apply, hw0, sub_zero, mul_one]
  · have hmem : i ∈ support w := mem_support_iff.mpr hw1
    rw [fortDrop_of_mem hmem, residualInterdict_apply, hw1, sub_self, mul_zero]

end FeasibleSetsAndModifications

/-! ### Objectives, value functions, and feasibility preservation -/

section ObjectivesAndValues

variable {N : Type*}

/-- Third-level recourse objective `c ⬝ᵥ y + ∑ i, d_i x_i y_i`. -/
noncomputable def recourseObj [Fintype N] (G : FortificationGame N) (x y : N → ℝ) : ℝ :=
  G.recourseCost ⬝ᵥ y + ∑ i : N, G.deprecCost i * x i * y i

lemma recourseObj_def [Fintype N] (G : FortificationGame N) (x y : N → ℝ) :
    G.recourseObj x y = G.recourseCost ⬝ᵥ y + ∑ i : N, G.deprecCost i * x i * y i := rfl

@[simp, grind =]
lemma recourseObj_apply [Fintype N] (G : FortificationGame N) (x y : N → ℝ) :
    G.recourseObj x y = G.recourseCost ⬝ᵥ y + ∑ i : N, G.deprecCost i * x i * y i := rfl

/-- Interdiction value function `Φ_I(x) = inf_{y ∈ Y} recourseObj G x y`. -/
noncomputable def interdictVal [Fintype N] (G : FortificationGame N) (x : N → ℝ) : ℝ :=
  sInf (G.recourseObj x '' G.recourseSet)

lemma interdictVal_def [Fintype N] (G : FortificationGame N) (x : N → ℝ) :
    G.interdictVal x = sInf (G.recourseObj x '' G.recourseSet) := rfl

@[simp, grind =]
lemma interdictVal_apply [Fintype N] (G : FortificationGame N) (x : N → ℝ) :
    G.interdictVal x = sInf (G.recourseObj x '' G.recourseSet) := rfl

/-- Fortification value function `Φ_F(w) = sup_{x ∈ X(w)} Φ_I(x)`. -/
noncomputable def fortVal [Fintype N] (G : FortificationGame N) (w : N → ℝ) : ℝ :=
  sSup (G.interdictVal '' G.interdictSetAt w)

lemma fortVal_def [Fintype N] (G : FortificationGame N) (w : N → ℝ) :
    G.fortVal w = sSup (G.interdictVal '' G.interdictSetAt w) := rfl

@[simp, grind =]
lemma fortVal_apply [Fintype N] (G : FortificationGame N) (w : N → ℝ) :
    G.fortVal w = sSup (G.interdictVal '' G.interdictSetAt w) := rfl

/-- Optimal three-level objective value `z^* = inf_{w ∈ W} Φ_F(w)`. -/
noncomputable def optVal [Fintype N] (G : FortificationGame N) : ℝ :=
  sInf (G.fortVal '' G.fortSet)

lemma optVal_def [Fintype N] (G : FortificationGame N) :
    G.optVal = sInf (G.fortVal '' G.fortSet) := rfl

@[simp, grind =]
lemma optVal_apply [Fintype N] (G : FortificationGame N) :
    G.optVal = sInf (G.fortVal '' G.fortSet) := rfl

section FeasibilityHelpers

variable [Fintype N] (G : FortificationGame N)

/-- The zero vector is a feasible fortification strategy when `0 ≤ G.fortBudget`. -/
theorem zero_mem_fortSet (hB : 0 ≤ G.fortBudget) : (0 : N → ℝ) ∈ G.fortSet :=
  ⟨Optimization.isBinaryVec_zero, by simpa using hB⟩

/-- The zero vector is a feasible interdiction strategy when `0 ≤ G.interdictBudget`. -/
theorem zero_mem_interdictSet (hB : 0 ≤ G.interdictBudget) : (0 : N → ℝ) ∈ G.interdictSet :=
  ⟨Optimization.isBinaryVec_zero, by simpa using hB⟩

/-- The zero vector belongs to `G.interdictSetAt w` when `0 ≤ G.interdictBudget` and
`∀ i, w i ≤ 1`. -/
theorem zero_mem_interdictSetAt (hB : 0 ≤ G.interdictBudget) {w : N → ℝ} (hw : ∀ i, w i ≤ 1) :
    (0 : N → ℝ) ∈ G.interdictSetAt w :=
  ⟨G.zero_mem_interdictSet hB, fun i ↦ by simpa using hw i⟩

/-- Dropping any finset `P` of assets from a feasible interdiction strategy `x` stays in
`G.interdictSet` when interdiction costs are nonnegative. -/
theorem fortDrop_mem_interdictSet (hg : ∀ i, 0 ≤ G.interdictCost i) {x : N → ℝ}
    (hx : x ∈ G.interdictSet) (P : Finset N) : fortDrop x P ∈ G.interdictSet := by
  refine ⟨isBinaryVec_fortDrop hx.1 P, ?_⟩
  calc
    G.interdictCost ⬝ᵥ fortDrop x P = ∑ i, G.interdictCost i * fortDrop x P i := rfl
    _ ≤ ∑ i, G.interdictCost i * x i :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (fortDrop_le_self (fun j ↦ (hx.1 j).nonneg) P i) (hg i)
    _ = G.interdictCost ⬝ᵥ x := rfl
    _ ≤ G.interdictBudget := hx.2

/-- Restricting a feasible interdiction strategy `x` to assets unfortified by a binary vector `w`
yields a feasible strategy in `G.interdictSetAt w` when interdiction costs are nonnegative. -/
theorem residualInterdict_mem_interdictSetAt (hg : ∀ i, 0 ≤ G.interdictCost i) {x w : N → ℝ}
    (hx : x ∈ G.interdictSet) (hw : Optimization.IsBinaryVec w) :
    residualInterdict x w ∈ G.interdictSetAt w := by
  refine ⟨⟨isBinaryVec_residualInterdict hx.1 hw, ?_⟩,
    residualInterdict_le_one_sub (fun i ↦ (hx.1 i).le_one) (fun i ↦ (hw i).le_one)⟩
  calc
    G.interdictCost ⬝ᵥ residualInterdict x w = ∑ i, G.interdictCost i * residualInterdict x w i :=
      rfl
    _ ≤ ∑ i, G.interdictCost i * x i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (residualInterdict_le_left (fun j ↦ (hx.1 j).nonneg) (fun j ↦ (hw j).nonneg) i) (hg i)
    _ = G.interdictCost ⬝ᵥ x := rfl
    _ ≤ G.interdictBudget := hx.2

end FeasibilityHelpers

end ObjectivesAndValues

/-! ### Finiteness, attainment, extrema bounds, and monotonicity -/

section FinitenessAndAttainment

variable {N : Type*}

/-- The set of binary vectors indexed by a finite type `N` is finite. -/
theorem finite_setOf_isBinaryVec [Finite N] :
    {x : N → ℝ | Optimization.IsBinaryVec x}.Finite := by
  have hsub : {x : N → ℝ | Optimization.IsBinaryVec x} ⊆
      Set.range (fun b : N → Bool ↦ fun i ↦ if b i then (1 : ℝ) else 0) := by
    classical
    intro x hx
    refine ⟨fun i ↦ decide (x i = 1), funext fun i ↦ ?_⟩
    rcases (Optimization.isBinaryVec_iff.mp hx i) with h0 | h1
    · simp [h0]
    · simp [h1]
  exact (Set.finite_range _).subset hsub

/-- Every binary recourse feasible set `G.recourseSet` on a finite index type `N` is finite. -/
theorem finite_recourseSet [Finite N] (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) : G.recourseSet.Finite :=
  finite_setOf_isBinaryVec.subset hY

/-- Every prohibited binary recourse set `G.prohibitedRecourseSet x` on a finite index type `N`
is finite. -/
theorem finite_prohibitedRecourseSet [Finite N] (G : FortificationGame N)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (x : N → ℝ) :
    (G.prohibitedRecourseSet x).Finite :=
  (G.finite_recourseSet hY).subset (G.prohibitedRecourseSet_subset_recourseSet x)

section FiniteTypeExtrema

variable [Fintype N] (G : FortificationGame N)

/-- The fortification feasible set `G.fortSet` is finite. -/
theorem finite_fortSet : G.fortSet.Finite :=
  finite_setOf_isBinaryVec.subset fun _ h ↦ h.1

/-- The interdiction feasible set `G.interdictSet` is finite. -/
theorem finite_interdictSet : G.interdictSet.Finite :=
  finite_setOf_isBinaryVec.subset fun _ h ↦ h.1

/-- For any fortification `w`, `G.interdictSetAt w` is finite. -/
theorem finite_interdictSetAt (w : N → ℝ) : (G.interdictSetAt w).Finite :=
  G.finite_interdictSet.subset (G.interdictSetAt_subset_interdictSet w)

/-- For any interdiction `x`, the recourse problem attains its minimum on a nonempty binary `Y`. -/
theorem exists_isMinOn_recourseObj (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) (x : N → ℝ) :
    ∃ y ∈ G.recourseSet, IsMinOn (G.recourseObj x) G.recourseSet y :=
  Set.exists_min_image _ _ (G.finite_recourseSet hY) hYne

/-- `G.interdictVal x` is the least element of `G.recourseObj x '' G.recourseSet` when `Y` is
binary and nonempty. -/
theorem isLeast_recourseObj_interdictVal (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) (x : N → ℝ) :
    IsLeast (G.recourseObj x '' G.recourseSet) (G.interdictVal x) :=
  (hYne.image _).isLeast_csInf ((G.finite_recourseSet hY).image _)

/-- For any `y ∈ G.recourseSet`, `G.interdictVal x ≤ G.recourseObj x y` when `Y` is binary. -/
theorem interdictVal_le_recourseObj (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (x : N → ℝ) {y : N → ℝ} (hy : y ∈ G.recourseSet) :
    G.interdictVal x ≤ G.recourseObj x y :=
  csInf_le ((G.finite_recourseSet hY).image _).bddBelow ⟨y, hy, rfl⟩

/-- Lower-bound principle for `G.interdictVal`: if `a ≤ G.recourseObj x y` for all `y ∈ Y` and
`Y` is nonempty, then `a ≤ G.interdictVal x`. -/
theorem le_interdictVal (hYne : G.recourseSet.Nonempty) (x : N → ℝ) {a : ℝ}
    (h : ∀ y ∈ G.recourseSet, a ≤ G.recourseObj x y) : a ≤ G.interdictVal x :=
  le_csInf (hYne.image _) fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸ h y hy

/-- `G.interdictVal` is monotone when `d ≥ 0`, `Y` is binary and nonempty, and `x₁ ≤ x₂`. -/
theorem interdictVal_mono_left (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {x₁ x₂ : N → ℝ} (hx : x₁ ≤ x₂) : G.interdictVal x₁ ≤ G.interdictVal x₂ := by
  refine G.le_interdictVal hYne x₂ fun y hy ↦ ?_
  refine (G.interdictVal_le_recourseObj hY x₁ hy).trans ?_
  simp only [recourseObj_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hx i) (hd i)) (hY y hy i).nonneg

/-- For any `w` with nonempty `G.interdictSetAt w`, `G.interdictVal` attains its maximum. -/
theorem exists_isMaxOn_interdictVal {w : N → ℝ} (hne : (G.interdictSetAt w).Nonempty) :
    ∃ x ∈ G.interdictSetAt w, IsMaxOn G.interdictVal (G.interdictSetAt w) x :=
  Set.exists_max_image _ _ (G.finite_interdictSetAt w) hne

/-- `G.fortVal w` is the greatest element of `G.interdictVal '' G.interdictSetAt w` when
`G.interdictSetAt w` is nonempty. -/
theorem isGreatest_interdictVal_fortVal {w : N → ℝ} (hne : (G.interdictSetAt w).Nonempty) :
    IsGreatest (G.interdictVal '' G.interdictSetAt w) (G.fortVal w) :=
  (hne.image _).isGreatest_csSup ((G.finite_interdictSetAt w).image _)

/-- For any `x ∈ G.interdictSetAt w`, `G.interdictVal x ≤ G.fortVal w`. -/
theorem interdictVal_le_fortVal {w x : N → ℝ} (hx : x ∈ G.interdictSetAt w) :
    G.interdictVal x ≤ G.fortVal w :=
  le_csSup ((G.finite_interdictSetAt w).image _).bddAbove ⟨x, hx, rfl⟩

/-- Upper-bound principle for `G.fortVal`: if `G.interdictVal x ≤ a` for all `x ∈ X(w)` and
`X(w)` is nonempty, then `G.fortVal w ≤ a`. -/
theorem fortVal_le {w : N → ℝ} (hne : (G.interdictSetAt w).Nonempty) {a : ℝ}
    (h : ∀ x ∈ G.interdictSetAt w, G.interdictVal x ≤ a) : G.fortVal w ≤ a :=
  csSup_le (hne.image _) fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ h x hx

/-- When `G.fortSet` is nonempty, `G.fortVal` attains its minimum over `G.fortSet`. -/
theorem exists_isMinOn_fortVal (hne : G.fortSet.Nonempty) :
    ∃ w ∈ G.fortSet, IsMinOn G.fortVal G.fortSet w :=
  Set.exists_min_image _ _ G.finite_fortSet hne

/-- `G.optVal` is the least element of `G.fortVal '' G.fortSet` when `G.fortSet` is nonempty. -/
theorem isLeast_fortVal_optVal (hne : G.fortSet.Nonempty) :
    IsLeast (G.fortVal '' G.fortSet) G.optVal :=
  (hne.image _).isLeast_csInf (G.finite_fortSet.image _)

/-- For any `w ∈ G.fortSet`, `G.optVal ≤ G.fortVal w`. -/
theorem optVal_le_fortVal {w : N → ℝ} (hw : w ∈ G.fortSet) : G.optVal ≤ G.fortVal w :=
  csInf_le (G.finite_fortSet.image _).bddBelow ⟨w, hw, rfl⟩

/-- Lower-bound principle for `G.optVal`: if `a ≤ G.fortVal w` for all `w ∈ G.fortSet` and
`G.fortSet` is nonempty, then `a ≤ G.optVal`. -/
theorem le_optVal (hne : G.fortSet.Nonempty) {a : ℝ} (h : ∀ w ∈ G.fortSet, a ≤ G.fortVal w) :
    a ≤ G.optVal :=
  le_csInf (hne.image _) fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ h w hw

end FiniteTypeExtrema

end FinitenessAndAttainment

/-! ### Prohibition-to-penalty exactness -/

section ProhibitionPenalty

variable {N : Type*}

/-- Game obtained from `G` by replacing depreciation penalties `d` with `M`. -/
def prohibitedGame (G : FortificationGame N) (M : N → ℝ) : FortificationGame N :=
  { G with deprecCost := M }

lemma prohibitedGame_def (G : FortificationGame N) (M : N → ℝ) :
    G.prohibitedGame M = { G with deprecCost := M } := rfl

@[simp, grind =]
lemma prohibitedGame_fortCost (G : FortificationGame N) (M : N → ℝ) :
    (G.prohibitedGame M).fortCost = G.fortCost := rfl

@[simp, grind =]
lemma prohibitedGame_interdictCost (G : FortificationGame N) (M : N → ℝ) :
    (G.prohibitedGame M).interdictCost = G.interdictCost := rfl

@[simp, grind =]
lemma prohibitedGame_deprecCost (G : FortificationGame N) (M : N → ℝ) :
    (G.prohibitedGame M).deprecCost = M := rfl

@[simp, grind =]
lemma prohibitedGame_recourseCost (G : FortificationGame N) (M : N → ℝ) :
    (G.prohibitedGame M).recourseCost = G.recourseCost := rfl

@[simp, grind =]
lemma prohibitedGame_fortBudget (G : FortificationGame N) (M : N → ℝ) :
    (G.prohibitedGame M).fortBudget = G.fortBudget := rfl

@[simp, grind =]
lemma prohibitedGame_interdictBudget (G : FortificationGame N) (M : N → ℝ) :
    (G.prohibitedGame M).interdictBudget = G.interdictBudget := rfl

@[simp, grind =]
lemma prohibitedGame_recourseSet (G : FortificationGame N) (M : N → ℝ) :
    (G.prohibitedGame M).recourseSet = G.recourseSet := rfl

@[simp, grind =]
lemma prohibitedGame_fortSet [Fintype N] (G : FortificationGame N) (M : N → ℝ) :
    (G.prohibitedGame M).fortSet = G.fortSet := rfl

@[simp, grind =]
lemma prohibitedGame_interdictSet [Fintype N] (G : FortificationGame N) (M : N → ℝ) :
    (G.prohibitedGame M).interdictSet = G.interdictSet := rfl

@[simp, grind =]
lemma prohibitedGame_interdictSetAt [Fintype N] (G : FortificationGame N) (M : N → ℝ)
    (w : N → ℝ) : (G.prohibitedGame M).interdictSetAt w = G.interdictSetAt w := rfl

/-- Recourse value function `inf_{y ∈ Y(x)} c ⬝ᵥ y` under asset prohibition. -/
noncomputable def prohibitedRecourseVal [Fintype N] (G : FortificationGame N) (x : N → ℝ) : ℝ :=
  sInf ((fun y ↦ G.recourseCost ⬝ᵥ y) '' G.prohibitedRecourseSet x)

lemma prohibitedRecourseVal_def [Fintype N] (G : FortificationGame N) (x : N → ℝ) :
    G.prohibitedRecourseVal x =
      sInf ((fun y ↦ G.recourseCost ⬝ᵥ y) '' G.prohibitedRecourseSet x) := rfl

@[simp, grind =]
lemma prohibitedRecourseVal_apply [Fintype N] (G : FortificationGame N) (x : N → ℝ) :
    G.prohibitedRecourseVal x =
      sInf ((fun y ↦ G.recourseCost ⬝ᵥ y) '' G.prohibitedRecourseSet x) := rfl

/-- Fortification value function `sup_{x ∈ X(w)} prohibitedRecourseVal G x` under asset
prohibition. -/
noncomputable def prohibitedFortVal [Fintype N] (G : FortificationGame N) (w : N → ℝ) : ℝ :=
  sSup (G.prohibitedRecourseVal '' G.interdictSetAt w)

lemma prohibitedFortVal_def [Fintype N] (G : FortificationGame N) (w : N → ℝ) :
    G.prohibitedFortVal w = sSup (G.prohibitedRecourseVal '' G.interdictSetAt w) := rfl

@[simp, grind =]
lemma prohibitedFortVal_apply [Fintype N] (G : FortificationGame N) (w : N → ℝ) :
    G.prohibitedFortVal w = sSup (G.prohibitedRecourseVal '' G.interdictSetAt w) := rfl

/-- Optimal value `inf_{w ∈ W} prohibitedFortVal G w` of the asset-prohibition game. -/
noncomputable def prohibitedOptVal [Fintype N] (G : FortificationGame N) : ℝ :=
  sInf (G.prohibitedFortVal '' G.fortSet)

lemma prohibitedOptVal_def [Fintype N] (G : FortificationGame N) :
    G.prohibitedOptVal = sInf (G.prohibitedFortVal '' G.fortSet) := rfl

@[simp, grind =]
lemma prohibitedOptVal_apply [Fintype N] (G : FortificationGame N) :
    G.prohibitedOptVal = sInf (G.prohibitedFortVal '' G.fortSet) := rfl

/-- Under down-monotonicity of a nonempty binary recourse set `Y`, the prohibited recourse set
`Y(x)` is nonempty for every vector `x ≤ 1` (in particular every binary `x`). -/
theorem prohibitedRecourseSet_nonempty_of_downMonotone (G : FortificationGame N)
    (hYne : G.recourseSet.Nonempty) (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hdown : ∀ y ∈ G.recourseSet, ∀ y', Optimization.IsBinaryVec y' → y' ≤ y → y' ∈ G.recourseSet)
    {x : N → ℝ} (hx : ∀ i, x i ≤ 1) : (G.prohibitedRecourseSet x).Nonempty := by
  obtain ⟨y, hy⟩ := hYne
  refine ⟨0, hdown y hy 0 Optimization.isBinaryVec_zero fun i ↦ (hY y hy i).nonneg, ?_⟩
  intro i
  simpa using hx i

/-- When `G.recourseCost ≤ 0`, the penalty vector `-G.recourseCost` gives nonnegative depreciation
costs in `G.prohibitedGame (-G.recourseCost)`. -/
theorem prohibitedGame_neg_deprecCost_nonneg (G : FortificationGame N)
    (hc : ∀ i, G.recourseCost i ≤ 0) (i : N) :
    0 ≤ (G.prohibitedGame (-G.recourseCost)).deprecCost i :=
  neg_nonneg.mpr (hc i)

private lemma mul_eq_zero_of_isBinary_of_le_one_sub {a b : ℝ} (ha : Optimization.IsBinary a)
    (hb : Optimization.IsBinary b) (hle : b ≤ 1 - a) : a * b = 0 := by
  rcases Optimization.isBinary_iff a |>.mp ha with rfl | rfl
  · simp
  · rcases Optimization.isBinary_iff b |>.mp hb with rfl | rfl
    · simp
    · linarith

private lemma recourseObj_eq_dotProduct_of_mem_prohibited [Fintype N]
    (G : FortificationGame N) (M : N → ℝ) (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    {x y : N → ℝ} (hx : Optimization.IsBinaryVec x) (hy : y ∈ G.prohibitedRecourseSet x) :
    (G.prohibitedGame M).recourseObj x y = G.recourseCost ⬝ᵥ y := by
  have hzero : ∑ i : N, M i * x i * y i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hxy : x i * y i = 0 :=
        mul_eq_zero_of_isBinary_of_le_one_sub (hx i) (hY y hy.1 i) (hy.2 i)
      rw [mul_assoc, hxy, mul_zero]
  simp [recourseObj_apply, hzero]

private lemma dotProduct_sub_le_sum_abs [Fintype N] (c : N → ℝ) {y₀ y : N → ℝ}
    (hy₀ : Optimization.IsBinaryVec y₀) (hy : Optimization.IsBinaryVec y) :
    c ⬝ᵥ y₀ - c ⬝ᵥ y ≤ ∑ j, |c j| := by
  calc
    c ⬝ᵥ y₀ - c ⬝ᵥ y = ∑ j, c j * (y₀ j - y j) := by
      simp only [dotProduct, ← Finset.sum_sub_distrib, mul_sub]
    _ ≤ ∑ j, |c j| := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rcases Optimization.isBinary_iff (y₀ j) |>.mp (hy₀ j) with h0 | h1 <;>
        rcases Optimization.isBinary_iff (y j) |>.mp (hy j) with g0 | g1
      · simp [h0, g0, abs_nonneg]
      · simpa [h0, g1] using neg_le_abs (c j)
      · simpa [h1, g0] using le_abs_self (c j)
      · simp [h1, g1, abs_nonneg]

section PenaltyEquivalence

variable [Fintype N] (G : FortificationGame N)

/-- Exactness of Big-$M$ penalty reformulation at the recourse level: when `M` is nonnegative and
upper-bounds every objective difference between recourse strategies, prohibiting interdicted
assets gives the same inner optimal value as penalizing with `M`. -/
theorem prohibitedRecourseVal_eq_interdictVal_penalty
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) {M : N → ℝ}
    (hM0 : ∀ i, 0 ≤ M i)
    (hM : ∀ y₀ ∈ G.recourseSet, ∀ y ∈ G.recourseSet, ∀ i,
      G.recourseCost ⬝ᵥ y₀ - G.recourseCost ⬝ᵥ y ≤ M i)
    {x : N → ℝ} (hx : Optimization.IsBinaryVec x)
    (hPne : (G.prohibitedRecourseSet x).Nonempty) :
    G.prohibitedRecourseVal x = (G.prohibitedGame M).interdictVal x := by
  have hYne : G.recourseSet.Nonempty := hPne.mono (G.prohibitedRecourseSet_subset_recourseSet x)
  have hPfin : (G.prohibitedRecourseSet x).Finite := G.finite_prohibitedRecourseSet hY x
  refine le_antisymm ?_ ?_
  · refine (G.prohibitedGame M).le_interdictVal hYne x fun y hy ↦ ?_
    by_cases hyP : y ∈ G.prohibitedRecourseSet x
    · rw [recourseObj_eq_dotProduct_of_mem_prohibited G M hY hx hyP, prohibitedRecourseVal_apply]
      exact csInf_le (hPfin.image _).bddBelow ⟨y, hyP, rfl⟩
    · obtain ⟨y₀, hy₀⟩ := hPne
      have hnot : ¬ ∀ i, y i ≤ 1 - x i := fun hall ↦ hyP ⟨hy, hall⟩
      push Not at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      have hx1 : x i₀ = 1 := by
        rcases Optimization.isBinary_iff (x i₀) |>.mp (hx i₀) with h0 | h1
        · exfalso; have hle := (hY y hy i₀).le_one; linarith
        · exact h1
      have hy1 : y i₀ = 1 := by
        rcases Optimization.isBinary_iff (y i₀) |>.mp (hY y hy i₀) with h0 | h1
        · exfalso; have hle := (hx i₀).le_one; linarith
        · exact h1
      have hsum : M i₀ ≤ ∑ i : N, M i * x i * y i := by
        have hterm : M i₀ = M i₀ * x i₀ * y i₀ := by rw [hx1, hy1]; ring
        rw [hterm]
        exact Finset.single_le_sum
          (fun i _ ↦ mul_nonneg (mul_nonneg (hM0 i) (hx i).nonneg) (hY y hy i).nonneg)
          (Finset.mem_univ i₀)
      have hdiff : G.recourseCost ⬝ᵥ y₀ ≤ G.recourseCost ⬝ᵥ y + M i₀ := by
        linarith [hM y₀ hy₀.1 y hy i₀]
      have hinf : G.prohibitedRecourseVal x ≤ G.recourseCost ⬝ᵥ y₀ :=
        csInf_le (hPfin.image _).bddBelow ⟨y₀, hy₀, rfl⟩
      have hobj : G.recourseCost ⬝ᵥ y + M i₀ ≤ (G.prohibitedGame M).recourseObj x y := by
        simp [recourseObj_apply, hsum]
      exact hinf.trans (hdiff.trans hobj)
  · refine le_csInf (hPne.image (fun y ↦ G.recourseCost ⬝ᵥ y)) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [← recourseObj_eq_dotProduct_of_mem_prohibited G M hY hx hy]
    exact (G.prohibitedGame M).interdictVal_le_recourseObj hY x hy.1

/-- Exactness of Big-$M$ penalty reformulation at the fortification value level. -/
theorem prohibitedFortVal_eq_fortVal_penalty
    (hPne : ∀ x ∈ G.interdictSet, (G.prohibitedRecourseSet x).Nonempty)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) {M : N → ℝ}
    (hM0 : ∀ i, 0 ≤ M i)
    (hM : ∀ y₀ ∈ G.recourseSet, ∀ y ∈ G.recourseSet, ∀ i,
      G.recourseCost ⬝ᵥ y₀ - G.recourseCost ⬝ᵥ y ≤ M i)
    (w : N → ℝ) :
    G.prohibitedFortVal w = (G.prohibitedGame M).fortVal w := by
  simp only [prohibitedFortVal_apply, fortVal_apply, prohibitedGame_interdictSetAt]
  exact congrArg sSup (Set.image_congr fun x hx ↦
    G.prohibitedRecourseVal_eq_interdictVal_penalty hY hM0 hM hx.1.1 (hPne x hx.1))

/-- Exactness of Big-$M$ penalty reformulation for the optimal three-level game value. -/
theorem prohibitedOptVal_eq_optVal_penalty
    (hPne : ∀ x ∈ G.interdictSet, (G.prohibitedRecourseSet x).Nonempty)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) {M : N → ℝ}
    (hM0 : ∀ i, 0 ≤ M i)
    (hM : ∀ y₀ ∈ G.recourseSet, ∀ y ∈ G.recourseSet, ∀ i,
      G.recourseCost ⬝ᵥ y₀ - G.recourseCost ⬝ᵥ y ≤ M i) :
    G.prohibitedOptVal = (G.prohibitedGame M).optVal := by
  simp only [prohibitedOptVal_apply, optVal_apply, prohibitedGame_fortSet]
  exact congrArg sInf (Set.image_congr fun w _ ↦
    G.prohibitedFortVal_eq_fortVal_penalty hPne hY hM0 hM w)

/-- Specialization of Big-$M$ recourse exactness when `∑ j, |c_j| ≤ M_i` for every asset `i`. -/
theorem prohibitedRecourseVal_eq_interdictVal_of_sum_abs_le
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) {M : N → ℝ}
    (hM : ∀ i, ∑ j, |G.recourseCost j| ≤ M i) {x : N → ℝ} (hx : Optimization.IsBinaryVec x)
    (hPne : (G.prohibitedRecourseSet x).Nonempty) :
    G.prohibitedRecourseVal x = (G.prohibitedGame M).interdictVal x :=
  G.prohibitedRecourseVal_eq_interdictVal_penalty hY
    (fun i ↦ (Finset.sum_nonneg fun j _ ↦ abs_nonneg (G.recourseCost j)).trans (hM i))
    (fun y₀ hy₀ y hy i ↦
      (dotProduct_sub_le_sum_abs G.recourseCost (hY y₀ hy₀) (hY y hy)).trans (hM i))
    hx hPne

/-- Specialization of Big-$M$ overall exactness when `∑ j, |c_j| ≤ M_i` for every asset `i`. -/
theorem prohibitedOptVal_eq_optVal_of_sum_abs_le
    (hPne : ∀ x ∈ G.interdictSet, (G.prohibitedRecourseSet x).Nonempty)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) {M : N → ℝ}
    (hM : ∀ i, ∑ j, |G.recourseCost j| ≤ M i) :
    G.prohibitedOptVal = (G.prohibitedGame M).optVal :=
  G.prohibitedOptVal_eq_optVal_penalty hPne hY
    (fun i ↦ (Finset.sum_nonneg fun j _ ↦ abs_nonneg (G.recourseCost j)).trans (hM i))
    (fun y₀ hy₀ y hy i ↦
      (dotProduct_sub_le_sum_abs G.recourseCost (hY y₀ hy₀) (hY y hy)).trans (hM i))

/-- Under down-monotonicity of a binary recourse set `Y`, setting `M = -c` yields exact
prohibition-to-penalty equivalence at the recourse level for every binary `x`. -/
theorem prohibitedRecourseVal_eq_interdictVal_of_downMonotone
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hdown : ∀ y ∈ G.recourseSet, ∀ y', Optimization.IsBinaryVec y' → y' ≤ y → y' ∈ G.recourseSet)
    {x : N → ℝ} (hx : Optimization.IsBinaryVec x) :
    G.prohibitedRecourseVal x = (G.prohibitedGame (-G.recourseCost)).interdictVal x := by
  have himg : (fun y ↦ G.recourseCost ⬝ᵥ y) '' G.prohibitedRecourseSet x =
      (G.prohibitedGame (-G.recourseCost)).recourseObj x '' G.recourseSet := by
    ext r
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, hy.1, ?_⟩
      exact recourseObj_eq_dotProduct_of_mem_prohibited G (-G.recourseCost) hY hx hy
    · rintro ⟨y, hy, rfl⟩
      have hy'bin : Optimization.IsBinaryVec (residualInterdict y x) :=
        isBinaryVec_residualInterdict (hY y hy) hx
      have hy'mem : residualInterdict y x ∈ G.recourseSet :=
        hdown y hy (residualInterdict y x) hy'bin
          (residualInterdict_le_left (fun i ↦ (hY y hy i).nonneg) (fun i ↦ (hx i).nonneg))
      have hy'P : residualInterdict y x ∈ G.prohibitedRecourseSet x :=
        ⟨hy'mem, residualInterdict_le_one_sub (fun i ↦ (hY y hy i).le_one)
          (fun i ↦ (hx i).le_one)⟩
      refine ⟨residualInterdict y x, hy'P, ?_⟩
      simp only [recourseObj_apply, prohibitedGame_recourseCost, prohibitedGame_deprecCost,
        Pi.neg_apply, dotProduct, residualInterdict_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  simp only [prohibitedRecourseVal_apply, interdictVal_apply, prohibitedGame_recourseSet, himg]

/-- Under down-monotonicity of a binary recourse set `Y`, setting `M = -c` preserves the
fortification value function `Φ_F(w)`. -/
theorem prohibitedFortVal_eq_fortVal_of_downMonotone
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hdown : ∀ y ∈ G.recourseSet, ∀ y', Optimization.IsBinaryVec y' → y' ≤ y → y' ∈ G.recourseSet)
    (w : N → ℝ) :
    G.prohibitedFortVal w = (G.prohibitedGame (-G.recourseCost)).fortVal w := by
  simp only [prohibitedFortVal_apply, fortVal_apply, prohibitedGame_interdictSetAt]
  exact congrArg sSup (Set.image_congr fun x hx ↦
    G.prohibitedRecourseVal_eq_interdictVal_of_downMonotone hY hdown hx.1.1)

/-- Under down-monotonicity of a binary recourse set `Y`, setting `M = -c` preserves the optimal
three-level objective value `z^*`. -/
theorem prohibitedOptVal_eq_optVal_of_downMonotone
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hdown : ∀ y ∈ G.recourseSet, ∀ y', Optimization.IsBinaryVec y' → y' ≤ y → y' ∈ G.recourseSet) :
    G.prohibitedOptVal = (G.prohibitedGame (-G.recourseCost)).optVal := by
  simp only [prohibitedOptVal_apply, optVal_apply, prohibitedGame_fortSet]
  exact congrArg sInf (Set.image_congr fun w _ ↦
    G.prohibitedFortVal_eq_fortVal_of_downMonotone hY hdown w)

end PenaltyEquivalence

end ProhibitionPenalty

/-! ### Intended-domain non-vacuity witness -/

section Witness

/-- Concrete two-asset down-monotone fortification game with unit fortification and interdiction
budgets, item profits `2` and `3` (encoded as recourse costs `-2` and `-3`), and cardinality-one
recourse constraint `y 0 + y 1 ≤ 1`. -/
noncomputable def twoAssetKnapsackGame : FortificationGame (Fin 2) where
  fortCost := fun _ ↦ 1
  interdictCost := fun _ ↦ 1
  deprecCost := fun i ↦ if i = 0 then 2 else 3
  recourseCost := fun i ↦ if i = 0 then -2 else -3
  fortBudget := 1
  interdictBudget := 1
  recourseSet := {y | Optimization.IsBinaryVec y ∧ y 0 + y 1 ≤ 1}

lemma twoAssetKnapsackGame_def :
    twoAssetKnapsackGame =
      { fortCost := fun _ ↦ 1
        interdictCost := fun _ ↦ 1
        deprecCost := fun i ↦ if i = 0 then 2 else 3
        recourseCost := fun i ↦ if i = 0 then -2 else -3
        fortBudget := 1
        interdictBudget := 1
        recourseSet := {y | Optimization.IsBinaryVec y ∧ y 0 + y 1 ≤ 1} } := rfl

@[simp, grind =] lemma twoAssetKnapsackGame_fortCost :
    twoAssetKnapsackGame.fortCost = fun _ ↦ 1 := rfl
@[simp, grind =] lemma twoAssetKnapsackGame_interdictCost :
    twoAssetKnapsackGame.interdictCost = fun _ ↦ 1 := rfl
@[simp, grind =] lemma twoAssetKnapsackGame_deprecCost :
    twoAssetKnapsackGame.deprecCost = fun i ↦ if i = 0 then 2 else 3 := rfl
@[simp, grind =] lemma twoAssetKnapsackGame_recourseCost :
    twoAssetKnapsackGame.recourseCost = fun i ↦ if i = 0 then -2 else -3 := rfl
@[simp, grind =] lemma twoAssetKnapsackGame_fortBudget :
    twoAssetKnapsackGame.fortBudget = 1 := rfl
@[simp, grind =] lemma twoAssetKnapsackGame_interdictBudget :
    twoAssetKnapsackGame.interdictBudget = 1 := rfl
@[simp, grind =] lemma twoAssetKnapsackGame_recourseSet :
    twoAssetKnapsackGame.recourseSet = {y | Optimization.IsBinaryVec y ∧ y 0 + y 1 ≤ 1} := rfl

/-- The two-asset witness satisfies nonnegativity, nonemptiness, binarity, and down-monotonicity,
and achieves `optVal = -3` and `prohibitedOptVal = -3` (fortifying asset `1`). -/
theorem twoAssetKnapsackGame_spec :
    (∀ i, 0 ≤ twoAssetKnapsackGame.fortCost i) ∧
    (∀ i, 0 ≤ twoAssetKnapsackGame.interdictCost i) ∧
    (∀ i, 0 ≤ twoAssetKnapsackGame.deprecCost i) ∧
    (∀ i, twoAssetKnapsackGame.recourseCost i ≤ 0) ∧
    0 ≤ twoAssetKnapsackGame.fortBudget ∧
    0 ≤ twoAssetKnapsackGame.interdictBudget ∧
    twoAssetKnapsackGame.fortSet.Nonempty ∧
    twoAssetKnapsackGame.recourseSet.Nonempty ∧
    (∀ y ∈ twoAssetKnapsackGame.recourseSet, Optimization.IsBinaryVec y) ∧
    (∀ y ∈ twoAssetKnapsackGame.recourseSet, ∀ y',
      Optimization.IsBinaryVec y' → y' ≤ y → y' ∈ twoAssetKnapsackGame.recourseSet) ∧
    twoAssetKnapsackGame.optVal = -3 ∧
    twoAssetKnapsackGame.prohibitedOptVal = -3 := by
  have hf : ∀ i, 0 ≤ twoAssetKnapsackGame.fortCost i := by
    intro i; fin_cases i <;> simp [twoAssetKnapsackGame]
  have hg : ∀ i, 0 ≤ twoAssetKnapsackGame.interdictCost i := by
    intro i; fin_cases i <;> simp [twoAssetKnapsackGame]
  have hd : ∀ i, 0 ≤ twoAssetKnapsackGame.deprecCost i := by
    intro i; fin_cases i <;> simp [twoAssetKnapsackGame]
  have hc : ∀ i, twoAssetKnapsackGame.recourseCost i ≤ 0 := by
    intro i; fin_cases i <;> simp [twoAssetKnapsackGame]
  have hBf : 0 ≤ twoAssetKnapsackGame.fortBudget := by simp [twoAssetKnapsackGame]
  have hBi : 0 ≤ twoAssetKnapsackGame.interdictBudget := by simp [twoAssetKnapsackGame]
  have hWne : twoAssetKnapsackGame.fortSet.Nonempty :=
    ⟨0, twoAssetKnapsackGame.zero_mem_fortSet hBf⟩
  have hYbin : ∀ y ∈ twoAssetKnapsackGame.recourseSet, Optimization.IsBinaryVec y := fun _ hy ↦ hy.1
  have hYne : twoAssetKnapsackGame.recourseSet.Nonempty :=
    ⟨0, Optimization.isBinaryVec_zero, by norm_num⟩
  have hdown : ∀ y ∈ twoAssetKnapsackGame.recourseSet, ∀ y',
      Optimization.IsBinaryVec y' → y' ≤ y → y' ∈ twoAssetKnapsackGame.recourseSet :=
    fun y hy y' hy' hle ↦ ⟨hy', by linarith [hy.2, hle 0, hle 1]⟩
  have hy_bound : ∀ y : Fin 2 → ℝ, y ∈ twoAssetKnapsackGame.recourseSet →
      y 1 = 0 ∨ (y 0 = 0 ∧ y 1 = 1) := by
    intro y hy
    rcases Optimization.isBinary_iff (y 0) |>.mp (hy.1 0) with h0 | h1 <;>
      rcases Optimization.isBinary_iff (y 1) |>.mp (hy.1 1) with k0 | k1
    · exact Or.inl k0
    · exact Or.inr ⟨h0, k1⟩
    · exact Or.inl k0
    · exfalso; linarith [hy.2]
  have hobj_ge : ∀ x y : Fin 2 → ℝ, (∀ i, 0 ≤ x i) → y ∈ twoAssetKnapsackGame.recourseSet →
      -3 ≤ twoAssetKnapsackGame.recourseObj x y := by
    intro x y hx hy
    simp only [recourseObj_apply, dotProduct, Fin.sum_univ_two, twoAssetKnapsackGame]
    norm_num
    have h0 : 0 ≤ 2 * x 0 * y 0 := mul_nonneg (mul_nonneg (by norm_num) (hx 0)) (hy.1 0).nonneg
    have h1 : 0 ≤ 3 * x 1 * y 1 := mul_nonneg (mul_nonneg (by norm_num) (hx 1)) (hy.1 1).nonneg
    rcases hy_bound y hy with hk | ⟨h00, h11⟩
    · have hy0 := (hy.1 0).le_one
      linarith
    · linarith
  let w₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hw1 : w₁ ∈ twoAssetKnapsackGame.fortSet := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [w₁], ?_⟩
    simp [twoAssetKnapsackGame, dotProduct, Fin.sum_univ_two, w₁]
  have hopt_le : twoAssetKnapsackGame.optVal ≤ -3 := by
    refine (twoAssetKnapsackGame.optVal_le_fortVal hw1).trans ?_
    refine twoAssetKnapsackGame.fortVal_le
      ⟨0, twoAssetKnapsackGame.zero_mem_interdictSetAt hBi
        (fun i ↦ by fin_cases i <;> simp [w₁])⟩ ?_
    intro x hx
    have hx1 : x 1 = 0 := by
      have hxle : x 1 ≤ 1 - w₁ 1 := hx.2 1
      have h0 : 0 ≤ x 1 := (hx.1.1 1).nonneg
      have hw11 : w₁ 1 = 1 := by simp [w₁]
      linarith
    refine (twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin x (y := w₁)
      ⟨fun i ↦ by fin_cases i <;> simp [w₁], by simp [w₁]⟩).trans ?_
    simp [recourseObj_apply, dotProduct, Fin.sum_univ_two, twoAssetKnapsackGame, hx1, w₁]
  have hopt_ge : -3 ≤ twoAssetKnapsackGame.optVal := by
    refine twoAssetKnapsackGame.le_optVal hWne fun w hw ↦ ?_
    refine le_trans ?_ (twoAssetKnapsackGame.interdictVal_le_fortVal
      (twoAssetKnapsackGame.zero_mem_interdictSetAt hBi (fun i ↦ (hw.1 i).le_one)))
    exact twoAssetKnapsackGame.le_interdictVal hYne 0 fun y hy ↦
      hobj_ge 0 y (fun _ ↦ le_rfl) hy
  have hopt : twoAssetKnapsackGame.optVal = -3 := le_antisymm hopt_le hopt_ge
  have hgame : twoAssetKnapsackGame.prohibitedGame (-twoAssetKnapsackGame.recourseCost) =
      twoAssetKnapsackGame := by
    ext i
    · rfl
    · rfl
    · fin_cases i <;> simp [prohibitedGame, twoAssetKnapsackGame]
    · rfl
    · rfl
    · rfl
    · simp [prohibitedGame]
  have hproh : twoAssetKnapsackGame.prohibitedOptVal = -3 := by
    rw [twoAssetKnapsackGame.prohibitedOptVal_eq_optVal_of_downMonotone hYbin hdown, hgame, hopt]
  exact ⟨hf, hg, hd, hc, hBf, hBi, hWne, hYne, hYbin, hdown, hopt, hproh⟩

end Witness

end FortificationGame

end Papers.arxiv_2111_13400
