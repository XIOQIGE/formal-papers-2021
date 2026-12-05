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

public import Papers.arxiv_2111_13400.FortificationCut

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Three-Level 0-1 Fortification Games: Strengthening Fortification Cuts

Enumerative, lower-bound, and combined strengthening methods for fortification cuts from
Sections 2.2 and 2.3 (*Strengthening the Fortification Cuts with Enumeration* and
*Strengthening the Fortification Cuts with a Lower Bound*) of Markus Leitner, Ivana Ljubić,
Michele Monaci, Markus Sinnl, and Kübra Tanınmış, *An Exact Method for Fortification Games*
(`arXiv:2111.13400v2`, `main_v2.tex`).

## Main declarations

- **Enumerative strengthening predicates and cut RHS**: `FortificationGame.IsEnumCoeffCond`,
  `FortificationGame.IsEnumStrengtheningCoeff`, `FortificationGame.enumCutRHS`,
  `FortificationGame.isEnumCoeffCond_deprecCost`,
  `FortificationGame.isEnumStrengtheningCoeff_deprecCost`,
  `FortificationGame.enumCutRHS_le_fortVal_of_cond2`, `FortificationGame.enumCut_valid`,
  `FortificationGame.enumCut_dominates_fortCut`,
  `FortificationGame.enumCut_dominates_fortCut_of_isEnumStrengtheningCoeff`,
  `FortificationGame.isEnumCoeffCond_of_lowerBound`,
  `FortificationGame.isEnumStrengtheningCoeff_of_lowerBound`.
- **Lower-bound strengthening**: `FortificationGame.boundCutCoeff`, `FortificationGame.boundCutRHS`,
  `FortificationGame.recourseMinNoInterdict`, `FortificationGame.recourseMinNoInterdict_eq_sInf`,
  `FortificationGame.boundCutRHS_le_fortVal`, `FortificationGame.boundCut_valid`,
  `FortificationGame.boundCut_valid_of_le_fortVal`, `FortificationGame.boundCut_dominates_fortCut`,
  `FortificationGame.recourseMinNoInterdict_le_fortVal`,
  `FortificationGame.recourseMinNoInterdict_le_optVal`.
- **Combined strengthening**: `FortificationGame.combinedCutCoeff`,
  `FortificationGame.combinedCutRHS`, `FortificationGame.combinedCutRHS_le_fortVal`,
  `FortificationGame.combinedCut_valid`, `FortificationGame.combinedCut_valid_of_le_fortVal`,
  `FortificationGame.combinedCut_dominates_enumCut`,
  `FortificationGame.combinedCut_dominates_boundCut`,
  `FortificationGame.combinedCut_dominates_fortCut`,
  `FortificationGame.combinedCutCoeff_eq_boundCutCoeff_of_gap_le`,
  `FortificationGame.combinedCutRHS_eq_boundCutRHS_of_gap_le`.
- **Witness verification**: `FortificationGame.twoAssetKnapsackGame_strengthening_witness`.

## Source correspondence

Covers Sections 2.2 and 2.3 (lines 420–595) of `main_v2.tex`:
- Section 2.2 (`\label{section:Lift_enum}`, lines 420–515):
  - Theorem `\label{th:enum}` / `\label{theo:liftEnum}` and `\eqref{eq:liftEnum}` (lines 430–489):
    `IsEnumCoeffCond`, `IsEnumStrengtheningCoeff`, `enumCutRHS`,
    `enumCutRHS_le_fortVal_of_cond2`, `enumCut_valid`, `enumCut_dominates_fortCut`,
    `enumCut_dominates_fortCut_of_isEnumStrengtheningCoeff`.
  - Feasibility of `dTilde = d` (lines 492–493): `isEnumCoeffCond_deprecCost`,
    `isEnumStrengtheningCoeff_deprecCost`.
  - Remark `\label{remark_liftEnum}` (lines 506–515): `isEnumCoeffCond_of_lowerBound`,
    `isEnumStrengtheningCoeff_of_lowerBound`.
- Section 2.3 (`\label{section:Lift_LB}`, lines 517–595):
  - Theorem `\label{th:lower}` and `\eqref{eq:liftBound}` (lines 524–546): `boundCutCoeff`,
    `boundCutRHS`, `boundCutRHS_le_fortVal`, `boundCut_valid`, `boundCut_valid_of_le_fortVal`,
    `boundCut_dominates_fortCut`.
  - Remark `\label{remark_liftLB}` (lines 549–553): `recourseMinNoInterdict`,
    `recourseMinNoInterdict_eq_sInf`, `recourseMinNoInterdict_le_fortVal`,
    `recourseMinNoInterdict_le_optVal`.
  - Corollary `\label{theo:combined_lifting}` (lines 555–572): `combinedCutCoeff`,
    `combinedCutRHS`, `combinedCutRHS_le_fortVal`, `combinedCut_valid`,
    `combinedCut_valid_of_le_fortVal`, `combinedCut_dominates_enumCut`,
    `combinedCut_dominates_boundCut`, `combinedCut_dominates_fortCut`.
  - Remark on small lower-bound gaps (lines 591–594):
    `combinedCutCoeff_eq_boundCutCoeff_of_gap_le`,
    `combinedCutRHS_eq_boundCutRHS_of_gap_le`.

-/

@[expose] public section

namespace Papers.arxiv_2111_13400

namespace FortificationGame

/-! ### Strengthening definitions and basic evaluations -/

section Definitions

variable {N : Type*}

/-- Second condition for enumerative cut strengthening at interdiction `xHat`: for every subset
`P ⊆ support xHat` realizable inside some `w ∈ G.fortSet`, the drop in interdiction value from
zeroing `P` is at most `∑ i ∈ P, dTilde i`. -/
def IsEnumCoeffCond [Fintype N] (G : FortificationGame N) (xHat dTilde : N → ℝ) : Prop :=
  ∀ P ⊆ support xHat, (∃ w ∈ G.fortSet, ∀ i ∈ P, w i = 1) →
    G.interdictVal xHat - G.interdictVal (fortDrop xHat P) ≤ ∑ i ∈ P, dTilde i

lemma isEnumCoeffCond_def [Fintype N] (G : FortificationGame N) (xHat dTilde : N → ℝ) :
    G.IsEnumCoeffCond xHat dTilde =
      (∀ P ⊆ support xHat, (∃ w ∈ G.fortSet, ∀ i ∈ P, w i = 1) →
        G.interdictVal xHat - G.interdictVal (fortDrop xHat P) ≤ ∑ i ∈ P, dTilde i) := rfl

@[simp, grind =]
lemma isEnumCoeffCond_iff [Fintype N] (G : FortificationGame N) (xHat dTilde : N → ℝ) :
    G.IsEnumCoeffCond xHat dTilde ↔
      ∀ P ⊆ support xHat, (∃ w ∈ G.fortSet, ∀ i ∈ P, w i = 1) →
        G.interdictVal xHat - G.interdictVal (fortDrop xHat P) ≤ ∑ i ∈ P, dTilde i := Iff.rfl

/-- Full enumerative cut-strengthening condition for `dTilde` at `xHat`: `dTilde ≤ G.deprecCost`
coordinatewise together with `G.IsEnumCoeffCond xHat dTilde`. -/
def IsEnumStrengtheningCoeff [Fintype N] (G : FortificationGame N) (xHat dTilde : N → ℝ) :
    Prop :=
  (∀ i, dTilde i ≤ G.deprecCost i) ∧ G.IsEnumCoeffCond xHat dTilde

lemma isEnumStrengtheningCoeff_def [Fintype N] (G : FortificationGame N) (xHat dTilde : N → ℝ) :
    G.IsEnumStrengtheningCoeff xHat dTilde =
      ((∀ i, dTilde i ≤ G.deprecCost i) ∧ G.IsEnumCoeffCond xHat dTilde) := rfl

@[simp, grind =]
lemma isEnumStrengtheningCoeff_iff [Fintype N] (G : FortificationGame N) (xHat dTilde : N → ℝ) :
    G.IsEnumStrengtheningCoeff xHat dTilde ↔
      (∀ i, dTilde i ≤ G.deprecCost i) ∧ G.IsEnumCoeffCond xHat dTilde := Iff.rfl

/-- Right-hand side `Φ_I(xHat) - ∑ i, dTilde i * xHat i * w i` of an enumeratively strengthened
fortification cut. -/
noncomputable def enumCutRHS [Fintype N] (G : FortificationGame N) (dTilde xHat w : N → ℝ) : ℝ :=
  G.interdictVal xHat - ∑ i, dTilde i * xHat i * w i

lemma enumCutRHS_def [Fintype N] (G : FortificationGame N) (dTilde xHat w : N → ℝ) :
    G.enumCutRHS dTilde xHat w = G.interdictVal xHat - ∑ i, dTilde i * xHat i * w i := rfl

@[simp, grind =]
lemma enumCutRHS_apply [Fintype N] (G : FortificationGame N) (dTilde xHat w : N → ℝ) :
    G.enumCutRHS dTilde xHat w = G.interdictVal xHat - ∑ i, dTilde i * xHat i * w i := rfl

/-- Coefficient `min (max (Φ_I(xHat) - zLow) 0) (G.deprecCost i)` of the lower-bound
strengthened fortification cut. -/
noncomputable def boundCutCoeff [Fintype N] (G : FortificationGame N) (xHat : N → ℝ)
    (zLow : ℝ) (i : N) : ℝ :=
  min (max (G.interdictVal xHat - zLow) 0) (G.deprecCost i)

lemma boundCutCoeff_def [Fintype N] (G : FortificationGame N) (xHat : N → ℝ) (zLow : ℝ) (i : N) :
    G.boundCutCoeff xHat zLow i =
      min (max (G.interdictVal xHat - zLow) 0) (G.deprecCost i) := rfl

@[simp, grind =]
lemma boundCutCoeff_apply [Fintype N] (G : FortificationGame N) (xHat : N → ℝ) (zLow : ℝ) (i : N) :
    G.boundCutCoeff xHat zLow i =
      min (max (G.interdictVal xHat - zLow) 0) (G.deprecCost i) := rfl

/-- Right-hand side `Φ_I(xHat) - ∑ i, G.boundCutCoeff xHat zLow i * xHat i * w i` of a
lower-bound strengthened fortification cut. -/
noncomputable def boundCutRHS [Fintype N] (G : FortificationGame N) (xHat : N → ℝ) (zLow : ℝ)
    (w : N → ℝ) : ℝ :=
  G.interdictVal xHat - ∑ i, G.boundCutCoeff xHat zLow i * xHat i * w i

lemma boundCutRHS_def [Fintype N] (G : FortificationGame N) (xHat : N → ℝ) (zLow : ℝ)
    (w : N → ℝ) :
    G.boundCutRHS xHat zLow w =
      G.interdictVal xHat - ∑ i, G.boundCutCoeff xHat zLow i * xHat i * w i := rfl

@[simp, grind =]
lemma boundCutRHS_apply [Fintype N] (G : FortificationGame N) (xHat : N → ℝ) (zLow : ℝ)
    (w : N → ℝ) :
    G.boundCutRHS xHat zLow w =
      G.interdictVal xHat - ∑ i, G.boundCutCoeff xHat zLow i * xHat i * w i := rfl

/-- Minimum recourse objective `Φ_I(0) = inf_{y ∈ Y} c ⬝ᵥ y` in the absence of interdiction. -/
noncomputable def recourseMinNoInterdict [Fintype N] (G : FortificationGame N) : ℝ :=
  G.interdictVal 0

lemma recourseMinNoInterdict_def [Fintype N] (G : FortificationGame N) :
    G.recourseMinNoInterdict = G.interdictVal 0 := rfl

@[simp, grind =]
lemma recourseMinNoInterdict_apply [Fintype N] (G : FortificationGame N) :
    G.recourseMinNoInterdict = G.interdictVal 0 := rfl

/-- `G.recourseMinNoInterdict` equals `sInf ((fun y ↦ G.recourseCost ⬝ᵥ y) '' G.recourseSet)`. -/
theorem recourseMinNoInterdict_eq_sInf [Fintype N] (G : FortificationGame N) :
    G.recourseMinNoInterdict = sInf ((fun y ↦ G.recourseCost ⬝ᵥ y) '' G.recourseSet) := by
  rw [recourseMinNoInterdict_apply, interdictVal_apply]
  refine congrArg sInf (Set.image_congr fun y _ ↦ ?_)
  simp [recourseObj_apply]

/-- Coefficient `min (max (Φ_I(xHat) - zLow) 0) (dTilde i)` of the combined strengthened
fortification cut. -/
noncomputable def combinedCutCoeff [Fintype N] (G : FortificationGame N) (dTilde xHat : N → ℝ)
    (zLow : ℝ) (i : N) : ℝ :=
  min (max (G.interdictVal xHat - zLow) 0) (dTilde i)

lemma combinedCutCoeff_def [Fintype N] (G : FortificationGame N) (dTilde xHat : N → ℝ)
    (zLow : ℝ) (i : N) :
    G.combinedCutCoeff dTilde xHat zLow i =
      min (max (G.interdictVal xHat - zLow) 0) (dTilde i) := rfl

@[simp, grind =]
lemma combinedCutCoeff_apply [Fintype N] (G : FortificationGame N) (dTilde xHat : N → ℝ)
    (zLow : ℝ) (i : N) :
    G.combinedCutCoeff dTilde xHat zLow i =
      min (max (G.interdictVal xHat - zLow) 0) (dTilde i) := rfl

/-- Right-hand side `Φ_I(xHat) - ∑ i, G.combinedCutCoeff dTilde xHat zLow i * xHat i * w i` of a
combined strengthened fortification cut. -/
noncomputable def combinedCutRHS [Fintype N] (G : FortificationGame N) (dTilde xHat : N → ℝ)
    (zLow : ℝ) (w : N → ℝ) : ℝ :=
  G.interdictVal xHat - ∑ i, G.combinedCutCoeff dTilde xHat zLow i * xHat i * w i

lemma combinedCutRHS_def [Fintype N] (G : FortificationGame N) (dTilde xHat : N → ℝ)
    (zLow : ℝ) (w : N → ℝ) :
    G.combinedCutRHS dTilde xHat zLow w =
      G.interdictVal xHat - ∑ i, G.combinedCutCoeff dTilde xHat zLow i * xHat i * w i := rfl

@[simp, grind =]
lemma combinedCutRHS_apply [Fintype N] (G : FortificationGame N) (dTilde xHat : N → ℝ)
    (zLow : ℝ) (w : N → ℝ) :
    G.combinedCutRHS dTilde xHat zLow w =
      G.interdictVal xHat - ∑ i, G.combinedCutCoeff dTilde xHat zLow i * xHat i * w i := rfl

end Definitions

/-! ### Enumerative strengthening -/

section EnumerativeStrengthening

variable {N : Type*} [Fintype N] (G : FortificationGame N)

/-- The original depreciation cost vector `G.deprecCost` always satisfies `IsEnumCoeffCond`
when depreciation costs are nonnegative and `G.recourseSet` is binary and nonempty. -/
theorem isEnumCoeffCond_deprecCost (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    (xHat : N → ℝ) : G.IsEnumCoeffCond xHat G.deprecCost := by
  classical
  rw [isEnumCoeffCond_iff]
  intro P hP _
  refine sub_le_comm.mp ?_
  refine G.le_interdictVal hYne (fortDrop xHat P) fun y hy ↦ ?_
  have hle : G.interdictVal xHat ≤ G.recourseObj xHat y :=
    G.interdictVal_le_recourseObj hY xHat hy
  have hdiff : G.recourseObj xHat y - G.recourseObj (fortDrop xHat P) y =
      ∑ i ∈ P, G.deprecCost i * y i := by
    simp only [recourseObj_apply]
    have hsub : G.recourseCost ⬝ᵥ y + ∑ i, G.deprecCost i * xHat i * y i -
        (G.recourseCost ⬝ᵥ y + ∑ i, G.deprecCost i * fortDrop xHat P i * y i) =
        ∑ i, (G.deprecCost i * xHat i * y i - G.deprecCost i * fortDrop xHat P i * y i) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [hsub, ← Finset.sum_add_sum_compl P]
    have h1 : ∑ i ∈ P,
        (G.deprecCost i * xHat i * y i - G.deprecCost i * fortDrop xHat P i * y i) =
        ∑ i ∈ P, G.deprecCost i * y i :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hxi : xHat i = 1 := mem_support_iff.mp (hP hi)
        rw [hxi, fortDrop_of_mem hi]
        ring
    have h2 : ∑ i ∈ Pᶜ,
        (G.deprecCost i * xHat i * y i - G.deprecCost i * fortDrop xHat P i * y i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [fortDrop_of_notMem (Finset.mem_compl.mp hi), sub_self]
    rw [h1, h2, add_zero]
  have hsum : ∑ i ∈ P, G.deprecCost i * y i ≤ ∑ i ∈ P, G.deprecCost i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hd i) (hY y hy i).le_one
  linarith

/-- The original depreciation cost vector `G.deprecCost` always satisfies
`IsEnumStrengtheningCoeff` when depreciation costs are nonnegative and `G.recourseSet` is
binary and nonempty. -/
theorem isEnumStrengtheningCoeff_deprecCost (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    (xHat : N → ℝ) : G.IsEnumStrengtheningCoeff xHat G.deprecCost :=
  (G.isEnumStrengtheningCoeff_iff xHat G.deprecCost).mpr
    ⟨fun _ ↦ le_rfl, G.isEnumCoeffCond_deprecCost hd hY hYne xHat⟩

/-- Pointwise bound for enumeratively strengthened fortification cuts: under nonnegative
interdiction costs and `IsEnumCoeffCond`, `G.enumCutRHS dTilde xHat w ≤ G.fortVal w` for all
`xHat ∈ G.interdictSet` and `w ∈ G.fortSet`. -/
theorem enumCutRHS_le_fortVal_of_cond2 (hg : ∀ i, 0 ≤ G.interdictCost i)
    {xHat dTilde w : N → ℝ} (hx : xHat ∈ G.interdictSet) (hw : w ∈ G.fortSet)
    (hcond2 : G.IsEnumCoeffCond xHat dTilde) :
    G.enumCutRHS dTilde xHat w ≤ G.fortVal w := by
  classical
  let P : Finset N := support xHat ∩ support w
  have hPsub : P ⊆ support xHat := Finset.inter_subset_left
  have hPw : ∃ w' ∈ G.fortSet, ∀ i ∈ P, w' i = 1 :=
    ⟨w, hw, fun i hi ↦ mem_support_iff.mp (Finset.mem_inter.mp hi).2⟩
  have hcond := (G.isEnumCoeffCond_iff xHat dTilde).mp hcond2 P hPsub hPw
  have hxBin := ((G.mem_interdictSet_iff).mp hx).1
  have hwBin := ((G.mem_fortSet_iff).mp hw).1
  have hsum : ∑ i, dTilde i * xHat i * w i = ∑ i ∈ P, dTilde i := by
    rw [← Finset.sum_add_sum_compl P]
    have h1 : ∑ i ∈ P, dTilde i * xHat i * w i = ∑ i ∈ P, dTilde i :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hxi : xHat i = 1 := mem_support_iff.mp (Finset.mem_inter.mp hi).1
        have hwi : w i = 1 := mem_support_iff.mp (Finset.mem_inter.mp hi).2
        rw [hxi, hwi, mul_one, mul_one]
    have h2 : ∑ i ∈ Pᶜ, dTilde i * xHat i * w i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hnot : i ∉ P := Finset.mem_compl.mp hi
        by_cases hxi : xHat i = 1
        · have hwi0 : w i = 0 := (hwBin i).eq_zero_of_ne_one fun hwi ↦
            hnot (Finset.mem_inter.mpr ⟨mem_support_iff.mpr hxi, mem_support_iff.mpr hwi⟩)
          rw [hwi0, mul_zero]
        · have hxi0 : xHat i = 0 := (hxBin i).eq_zero_of_ne_one hxi
          rw [hxi0, mul_zero, zero_mul]
    rw [h1, h2, add_zero]
  have hdrop : fortDrop xHat P = residualInterdict xHat w := by
    have hcomm : P = support w ∩ support xHat := Finset.inter_comm (support xHat) (support w)
    rw [hcomm, fortDrop_inter_support_eq hxBin (support w),
      fortDrop_support_eq_residualInterdict xHat hwBin]
  have hmem : fortDrop xHat P ∈ G.interdictSetAt w := by
    rw [hdrop]
    exact G.residualInterdict_mem_interdictSetAt hg hx hwBin
  have hval := G.interdictVal_le_fortVal hmem
  rw [enumCutRHS_apply, hsum]
  linarith

/-- Validity of enumeratively strengthened fortification cuts for the value-function single-level
reformulation. -/
theorem enumCut_valid (hg : ∀ i, 0 ≤ G.interdictCost i) {xHat dTilde w : N → ℝ} {θ : ℝ}
    (hx : xHat ∈ G.interdictSet) (hfeas : G.IsValueFuncFeasible w θ)
    (hstr : G.IsEnumStrengtheningCoeff xHat dTilde) :
    G.enumCutRHS dTilde xHat w ≤ θ := by
  have hf := (G.isValueFuncFeasible_iff w θ).mp hfeas
  have hs := (G.isEnumStrengtheningCoeff_iff xHat dTilde).mp hstr
  exact (G.enumCutRHS_le_fortVal_of_cond2 hg hx hf.1 hs.2).trans hf.2

/-- Pointwise dominance of enumeratively strengthened cuts over the basic fortification cut
when `dTilde ≤ G.deprecCost` and `xHat`, `w` are nonnegative. -/
theorem enumCut_dominates_fortCut {dTilde xHat w : N → ℝ} (hd1 : ∀ i, dTilde i ≤ G.deprecCost i)
    (hx : ∀ i, 0 ≤ xHat i) (hw : ∀ i, 0 ≤ w i) :
    G.fortCutRHS xHat w ≤ G.enumCutRHS dTilde xHat w := by
  simp only [fortCutRHS_apply, enumCutRHS_apply]
  refine sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ ?_) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd1 i) (hx i)) (hw i)

/-- Pointwise dominance of enumeratively strengthened cuts over the basic fortification cut
under `IsEnumStrengtheningCoeff`. -/
theorem enumCut_dominates_fortCut_of_isEnumStrengtheningCoeff {dTilde xHat w : N → ℝ}
    (hstr : G.IsEnumStrengtheningCoeff xHat dTilde) (hx : ∀ i, 0 ≤ xHat i)
    (hw : ∀ i, 0 ≤ w i) : G.fortCutRHS xHat w ≤ G.enumCutRHS dTilde xHat w :=
  G.enumCut_dominates_fortCut ((G.isEnumStrengtheningCoeff_iff xHat dTilde).mp hstr).1 hx hw

/-- Replacing `G.interdictVal` in the right-hand side of `IsEnumCoeffCond` by a global lower
bound `phiLow ≤ G.interdictVal` capped at `∑ i ∈ P, G.deprecCost i` still implies
`IsEnumCoeffCond`. -/
theorem isEnumCoeffCond_of_lowerBound (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {phiLow : (N → ℝ) → ℝ} (hlow : ∀ x, phiLow x ≤ G.interdictVal x) {xHat dTilde : N → ℝ}
    (hcond : ∀ P ⊆ support xHat, (∃ w ∈ G.fortSet, ∀ i ∈ P, w i = 1) →
      min (G.interdictVal xHat - phiLow (fortDrop xHat P)) (∑ i ∈ P, G.deprecCost i) ≤
        ∑ i ∈ P, dTilde i) :
    G.IsEnumCoeffCond xHat dTilde := by
  rw [isEnumCoeffCond_iff]
  intro P hP hw
  rcases min_le_iff.mp (hcond P hP hw) with h1 | h2
  · have hphi := hlow (fortDrop xHat P)
    linarith
  · exact (G.isEnumCoeffCond_deprecCost hd hY hYne xHat P hP hw).trans h2

/-- Full enumerative strengthening sufficiency using a global lower bound `phiLow ≤ G.interdictVal`
capped at `∑ i ∈ P, G.deprecCost i`. -/
theorem isEnumStrengtheningCoeff_of_lowerBound (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {phiLow : (N → ℝ) → ℝ} (hlow : ∀ x, phiLow x ≤ G.interdictVal x) {xHat dTilde : N → ℝ}
    (hd1 : ∀ i, dTilde i ≤ G.deprecCost i)
    (hcond : ∀ P ⊆ support xHat, (∃ w ∈ G.fortSet, ∀ i ∈ P, w i = 1) →
      min (G.interdictVal xHat - phiLow (fortDrop xHat P)) (∑ i ∈ P, G.deprecCost i) ≤
        ∑ i ∈ P, dTilde i) :
    G.IsEnumStrengtheningCoeff xHat dTilde :=
  (G.isEnumStrengtheningCoeff_iff xHat dTilde).mpr
    ⟨hd1, G.isEnumCoeffCond_of_lowerBound hd hY hYne hlow hcond⟩

end EnumerativeStrengthening

/-! ### Lower-bound strengthening -/

section LowerBoundStrengthening

variable {N : Type*} [Fintype N] (G : FortificationGame N)

/-- Pointwise bound for lower-bound strengthened fortification cuts: whenever `zLow ≤ G.fortVal w`
for binary `w` and `xHat ∈ G.interdictSet`, `G.boundCutRHS xHat zLow w ≤ G.fortVal w`. -/
theorem boundCutRHS_le_fortVal (hg : ∀ i, 0 ≤ G.interdictCost i)
    (hd : ∀ i, 0 ≤ G.deprecCost i) (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) {xHat w : N → ℝ} {zLow : ℝ} (hx : xHat ∈ G.interdictSet)
    (hw : Optimization.IsBinaryVec w) (hz : zLow ≤ G.fortVal w) :
    G.boundCutRHS xHat zLow w ≤ G.fortVal w := by
  have hxBin := ((G.mem_interdictSet_iff).mp hx).1
  by_cases hex : ∃ i₀ : N,
      xHat i₀ = 1 ∧ w i₀ = 1 ∧ max (G.interdictVal xHat - zLow) 0 ≤ G.deprecCost i₀
  · obtain ⟨i₀, hxi, hwi, hle⟩ := hex
    have hterm_nonneg : ∀ i : N, 0 ≤ G.boundCutCoeff xHat zLow i * xHat i * w i := fun i ↦
      mul_nonneg (mul_nonneg (by rw [boundCutCoeff_apply]; exact le_min (le_max_right _ _) (hd i))
        (hxBin i).nonneg) (hw i).nonneg
    have hterm_i0 : max (G.interdictVal xHat - zLow) 0 =
        G.boundCutCoeff xHat zLow i₀ * xHat i₀ * w i₀ := by
      rw [boundCutCoeff_apply, min_eq_left hle, hxi, hwi, mul_one, mul_one]
    have hsum : max (G.interdictVal xHat - zLow) 0 ≤
        ∑ i, G.boundCutCoeff xHat zLow i * xHat i * w i := by
      rw [hterm_i0]
      exact Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ i₀)
    have hmax : G.interdictVal xHat - zLow ≤ max (G.interdictVal xHat - zLow) 0 :=
      le_max_left _ _
    rw [boundCutRHS_apply]
    linarith
  · push Not at hex
    have heq : G.boundCutRHS xHat zLow w = G.fortCutRHS xHat w := by
      simp only [boundCutRHS_apply, fortCutRHS_apply]
      refine congrArg (G.interdictVal xHat - ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      by_cases hxi : xHat i = 1
      · by_cases hwi : w i = 1
        · rw [boundCutCoeff_apply, min_eq_right (le_of_lt (hex i hxi hwi))]
        · have hwi0 : w i = 0 := (hw i).eq_zero_of_ne_one hwi
          rw [hwi0, mul_zero, mul_zero]
      · have hxi0 : xHat i = 0 := (hxBin i).eq_zero_of_ne_one hxi
        rw [hxi0, mul_zero, zero_mul, mul_zero, zero_mul]
    rw [heq]
    exact G.fortCutRHS_le_fortVal hg hd hY hYne hx hw

/-- Global validity of lower-bound strengthened fortification cuts when `zLow ≤ G.optVal`. -/
theorem boundCut_valid (hg : ∀ i, 0 ≤ G.interdictCost i) (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {xHat w : N → ℝ} {zLow θ : ℝ} (hx : xHat ∈ G.interdictSet)
    (hfeas : G.IsValueFuncFeasible w θ) (hz : zLow ≤ G.optVal) :
    G.boundCutRHS xHat zLow w ≤ θ := by
  have hf := (G.isValueFuncFeasible_iff w θ).mp hfeas
  have hwBin := ((G.mem_fortSet_iff).mp hf.1).1
  exact (G.boundCutRHS_le_fortVal hg hd hY hYne hx hwBin
    (hz.trans (G.optVal_le_fortVal hf.1))).trans hf.2

/-- Local branch-and-bound validity of lower-bound strengthened fortification cuts when
`zLow ≤ G.fortVal w` on the active branch. -/
theorem boundCut_valid_of_le_fortVal (hg : ∀ i, 0 ≤ G.interdictCost i)
    (hd : ∀ i, 0 ≤ G.deprecCost i) (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) {xHat w : N → ℝ} {zLow θ : ℝ} (hx : xHat ∈ G.interdictSet)
    (hfeas : G.IsValueFuncFeasible w θ) (hz : zLow ≤ G.fortVal w) :
    G.boundCutRHS xHat zLow w ≤ θ := by
  have hf := (G.isValueFuncFeasible_iff w θ).mp hfeas
  have hwBin := ((G.mem_fortSet_iff).mp hf.1).1
  exact (G.boundCutRHS_le_fortVal hg hd hY hYne hx hwBin hz).trans hf.2

/-- Pointwise dominance of lower-bound strengthened cuts over the basic fortification cut for
nonnegative `xHat` and `w`. -/
theorem boundCut_dominates_fortCut {xHat w : N → ℝ} {zLow : ℝ} (hx : ∀ i, 0 ≤ xHat i)
    (hw : ∀ i, 0 ≤ w i) : G.fortCutRHS xHat w ≤ G.boundCutRHS xHat zLow w := by
  simp only [fortCutRHS_apply, boundCutRHS_apply]
  refine sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ ?_) _
  have hle : G.boundCutCoeff xHat zLow i ≤ G.deprecCost i := by
    rw [boundCutCoeff_apply]
    exact min_le_right _ _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (hx i)) (hw i)

/-- The no-interdiction recourse minimum `G.recourseMinNoInterdict` is a lower bound on
`G.fortVal w` whenever `0 ≤ G.interdictBudget` and `∀ i, w i ≤ 1`. -/
theorem recourseMinNoInterdict_le_fortVal (hBi : 0 ≤ G.interdictBudget) {w : N → ℝ}
    (hw : ∀ i, w i ≤ 1) : G.recourseMinNoInterdict ≤ G.fortVal w := by
  rw [recourseMinNoInterdict_apply]
  exact G.interdictVal_le_fortVal (G.zero_mem_interdictSetAt hBi hw)

/-- The no-interdiction recourse minimum `G.recourseMinNoInterdict` is a global lower bound on
`G.optVal` whenever both budgets `G.fortBudget` and `G.interdictBudget` are nonnegative. -/
theorem recourseMinNoInterdict_le_optVal (hBf : 0 ≤ G.fortBudget)
    (hBi : 0 ≤ G.interdictBudget) : G.recourseMinNoInterdict ≤ G.optVal := by
  refine G.le_optVal ⟨0, G.zero_mem_fortSet hBf⟩ fun w hw ↦ ?_
  have hwBin := ((G.mem_fortSet_iff).mp hw).1
  exact G.recourseMinNoInterdict_le_fortVal hBi fun i ↦ (hwBin i).le_one

end LowerBoundStrengthening

/-! ### Combined strengthening -/

section CombinedStrengthening

variable {N : Type*} [Fintype N] (G : FortificationGame N)

/-- Pointwise bound for combined enumerative and lower-bound strengthened cuts without assuming
`0 ≤ dTilde`: `IsEnumCoeffCond` together with `interdictVal_mono_left` yields `0 ≤ dTilde i` on
every active coordinate `xHat i = 1`, `w i = 1`. -/
theorem combinedCutRHS_le_fortVal (hg : ∀ i, 0 ≤ G.interdictCost i)
    (hd : ∀ i, 0 ≤ G.deprecCost i) (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) {dTilde xHat w : N → ℝ} {zLow : ℝ}
    (hx : xHat ∈ G.interdictSet) (hw : w ∈ G.fortSet)
    (hcond2 : G.IsEnumCoeffCond xHat dTilde) (hz : zLow ≤ G.fortVal w) :
    G.combinedCutRHS dTilde xHat zLow w ≤ G.fortVal w := by
  have hxBin := ((G.mem_interdictSet_iff).mp hx).1
  have hwBin := ((G.mem_fortSet_iff).mp hw).1
  have hdTilde_nonneg : ∀ i, xHat i = 1 → w i = 1 → 0 ≤ dTilde i := by
    intro i hxi hwi
    have hPsub : ({i} : Finset N) ⊆ support xHat :=
      Finset.singleton_subset_iff.mpr (mem_support_iff.mpr hxi)
    have hPw : ∃ w' ∈ G.fortSet, ∀ j ∈ ({i} : Finset N), w' j = 1 :=
      ⟨w, hw, fun j hj ↦ by rw [Finset.mem_singleton.mp hj, hwi]⟩
    have hcond := (G.isEnumCoeffCond_iff xHat dTilde).mp hcond2 {i} hPsub hPw
    rw [Finset.sum_singleton] at hcond
    have hle : fortDrop xHat {i} ≤ xHat :=
      fun j ↦ fortDrop_le_self (fun k ↦ (hxBin k).nonneg) {i} j
    have hmono := G.interdictVal_mono_left hd hY hYne hle
    linarith
  by_cases hex : ∃ i₀ : N,
      xHat i₀ = 1 ∧ w i₀ = 1 ∧ max (G.interdictVal xHat - zLow) 0 ≤ dTilde i₀
  · obtain ⟨i₀, hxi, hwi, hle⟩ := hex
    have hterm_nonneg : ∀ i : N, 0 ≤ G.combinedCutCoeff dTilde xHat zLow i * xHat i * w i := by
      intro i
      by_cases hxi1 : xHat i = 1
      · by_cases hwi1 : w i = 1
        · have hcoeff : 0 ≤ G.combinedCutCoeff dTilde xHat zLow i := by
            rw [combinedCutCoeff_apply]
            exact le_min (le_max_right _ _) (hdTilde_nonneg i hxi1 hwi1)
          exact mul_nonneg (mul_nonneg hcoeff (hxBin i).nonneg) (hwBin i).nonneg
        · have hwi0 : w i = 0 := (hwBin i).eq_zero_of_ne_one hwi1
          rw [hwi0, mul_zero]
      · have hxi0 : xHat i = 0 := (hxBin i).eq_zero_of_ne_one hxi1
        rw [hxi0, mul_zero, zero_mul]
    have hterm_i0 : max (G.interdictVal xHat - zLow) 0 =
        G.combinedCutCoeff dTilde xHat zLow i₀ * xHat i₀ * w i₀ := by
      rw [combinedCutCoeff_apply, min_eq_left hle, hxi, hwi, mul_one, mul_one]
    have hsum : max (G.interdictVal xHat - zLow) 0 ≤
        ∑ i, G.combinedCutCoeff dTilde xHat zLow i * xHat i * w i := by
      rw [hterm_i0]
      exact Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ i₀)
    have hmax : G.interdictVal xHat - zLow ≤ max (G.interdictVal xHat - zLow) 0 :=
      le_max_left _ _
    rw [combinedCutRHS_apply]
    linarith
  · push Not at hex
    have heq : G.combinedCutRHS dTilde xHat zLow w = G.enumCutRHS dTilde xHat w := by
      simp only [combinedCutRHS_apply, enumCutRHS_apply]
      refine congrArg (G.interdictVal xHat - ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      by_cases hxi : xHat i = 1
      · by_cases hwi : w i = 1
        · rw [combinedCutCoeff_apply, min_eq_right (le_of_lt (hex i hxi hwi))]
        · have hwi0 : w i = 0 := (hwBin i).eq_zero_of_ne_one hwi
          rw [hwi0, mul_zero, mul_zero]
      · have hxi0 : xHat i = 0 := (hxBin i).eq_zero_of_ne_one hxi
        rw [hxi0, mul_zero, zero_mul, mul_zero, zero_mul]
    rw [heq]
    exact G.enumCutRHS_le_fortVal_of_cond2 hg hx hw hcond2

/-- Global validity of combined strengthened fortification cuts for the value-function
reformulation when `zLow ≤ G.optVal`. -/
theorem combinedCut_valid (hg : ∀ i, 0 ≤ G.interdictCost i) (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {dTilde xHat w : N → ℝ} {zLow θ : ℝ} (hx : xHat ∈ G.interdictSet)
    (hfeas : G.IsValueFuncFeasible w θ) (hcond2 : G.IsEnumCoeffCond xHat dTilde)
    (hz : zLow ≤ G.optVal) : G.combinedCutRHS dTilde xHat zLow w ≤ θ := by
  have hf := (G.isValueFuncFeasible_iff w θ).mp hfeas
  exact (G.combinedCutRHS_le_fortVal hg hd hY hYne hx hf.1 hcond2
    (hz.trans (G.optVal_le_fortVal hf.1))).trans hf.2

/-- Local branch-and-bound validity of combined strengthened fortification cuts when
`zLow ≤ G.fortVal w` on the active branch. -/
theorem combinedCut_valid_of_le_fortVal (hg : ∀ i, 0 ≤ G.interdictCost i)
    (hd : ∀ i, 0 ≤ G.deprecCost i) (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) {dTilde xHat w : N → ℝ} {zLow θ : ℝ}
    (hx : xHat ∈ G.interdictSet) (hfeas : G.IsValueFuncFeasible w θ)
    (hcond2 : G.IsEnumCoeffCond xHat dTilde) (hz : zLow ≤ G.fortVal w) :
    G.combinedCutRHS dTilde xHat zLow w ≤ θ := by
  have hf := (G.isValueFuncFeasible_iff w θ).mp hfeas
  exact (G.combinedCutRHS_le_fortVal hg hd hY hYne hx hf.1 hcond2 hz).trans hf.2

/-- Pointwise dominance of combined strengthened cuts over enumeratively strengthened cuts for
nonnegative `xHat` and `w`. -/
theorem combinedCut_dominates_enumCut {dTilde xHat w : N → ℝ} {zLow : ℝ} (hx : ∀ i, 0 ≤ xHat i)
    (hw : ∀ i, 0 ≤ w i) : G.enumCutRHS dTilde xHat w ≤ G.combinedCutRHS dTilde xHat zLow w := by
  simp only [enumCutRHS_apply, combinedCutRHS_apply]
  refine sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ ?_) _
  have hle : G.combinedCutCoeff dTilde xHat zLow i ≤ dTilde i := by
    rw [combinedCutCoeff_apply]
    exact min_le_right _ _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (hx i)) (hw i)

/-- Pointwise dominance of combined strengthened cuts over lower-bound strengthened cuts when
`dTilde ≤ G.deprecCost` and `xHat`, `w` are nonnegative. -/
theorem combinedCut_dominates_boundCut {dTilde xHat w : N → ℝ} {zLow : ℝ}
    (hd1 : ∀ i, dTilde i ≤ G.deprecCost i) (hx : ∀ i, 0 ≤ xHat i) (hw : ∀ i, 0 ≤ w i) :
    G.boundCutRHS xHat zLow w ≤ G.combinedCutRHS dTilde xHat zLow w := by
  simp only [boundCutRHS_apply, combinedCutRHS_apply]
  refine sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ ?_) _
  have hle : G.combinedCutCoeff dTilde xHat zLow i ≤ G.boundCutCoeff xHat zLow i := by
    rw [combinedCutCoeff_apply, boundCutCoeff_apply]
    exact min_le_min_left _ (hd1 i)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (hx i)) (hw i)

/-- Pointwise dominance of combined strengthened cuts over the basic fortification cut when
`dTilde ≤ G.deprecCost` and `xHat`, `w` are nonnegative. -/
theorem combinedCut_dominates_fortCut {dTilde xHat w : N → ℝ} {zLow : ℝ}
    (hd1 : ∀ i, dTilde i ≤ G.deprecCost i) (hx : ∀ i, 0 ≤ xHat i) (hw : ∀ i, 0 ≤ w i) :
    G.fortCutRHS xHat w ≤ G.combinedCutRHS dTilde xHat zLow w :=
  (G.boundCut_dominates_fortCut hx hw).trans (G.combinedCut_dominates_boundCut hd1 hx hw)

/-- When the positive lower-bound gap `(Φ_I(xHat) - zLow)^+` does not exceed `dTilde i` and
`dTilde i ≤ G.deprecCost i`, the combined cut coefficient agrees with `G.boundCutCoeff`. -/
theorem combinedCutCoeff_eq_boundCutCoeff_of_gap_le {dTilde xHat : N → ℝ} {zLow : ℝ} {i : N}
    (hd1 : dTilde i ≤ G.deprecCost i)
    (hgap : max (G.interdictVal xHat - zLow) 0 ≤ dTilde i) :
    G.combinedCutCoeff dTilde xHat zLow i = G.boundCutCoeff xHat zLow i := by
  rw [combinedCutCoeff_apply, boundCutCoeff_apply, min_eq_left hgap,
    min_eq_left (hgap.trans hd1)]

/-- When `dTilde ≤ G.deprecCost` and `(Φ_I(xHat) - zLow)^+ ≤ dTilde i` on every active
coordinate `xHat i ≠ 0`, the combined cut right-hand side equals `G.boundCutRHS`. -/
theorem combinedCutRHS_eq_boundCutRHS_of_gap_le {dTilde xHat w : N → ℝ} {zLow : ℝ}
    (hd1 : ∀ i, dTilde i ≤ G.deprecCost i)
    (hgap : ∀ i, xHat i ≠ 0 → max (G.interdictVal xHat - zLow) 0 ≤ dTilde i) :
    G.combinedCutRHS dTilde xHat zLow w = G.boundCutRHS xHat zLow w := by
  simp only [combinedCutRHS_apply, boundCutRHS_apply]
  refine congrArg (G.interdictVal xHat - ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  by_cases hxi : xHat i = 0
  · rw [hxi, mul_zero, zero_mul, mul_zero, zero_mul]
  · rw [G.combinedCutCoeff_eq_boundCutCoeff_of_gap_le (hd1 i) (hgap i hxi)]

end CombinedStrengthening

/-! ### Intended-domain witness verification -/

section Witness

/-- Explicit strengthening verification on `twoAssetKnapsackGame` at `xHat = (0, 1)`,
`dTilde = (0, 1)`, and `zLow = twoAssetKnapsackGame.recourseMinNoInterdict` (`= -3`):
1. `twoAssetKnapsackGame.recourseMinNoInterdict = -3` and `zLow ≤ twoAssetKnapsackGame.optVal`.
2. `xHat ∈ twoAssetKnapsackGame.interdictSet` and `dTilde` satisfies
   `twoAssetKnapsackGame.IsEnumStrengtheningCoeff xHat dTilde`.
3. `twoAssetKnapsackGame.boundCutCoeff xHat zLow = fun _ ↦ 1` and
   `twoAssetKnapsackGame.combinedCutCoeff dTilde xHat zLow = dTilde`.
4. At `w₁ = (0, 1)`, the enumerative, lower-bound, and combined strengthened cuts all equal `-3`,
   strictly dominating the basic fortification cut right-hand side `-5`. -/
theorem twoAssetKnapsackGame_strengthening_witness :
    let xHat : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let dTilde : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let w₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let zLow : ℝ := twoAssetKnapsackGame.recourseMinNoInterdict
    zLow = -3 ∧
    zLow ≤ twoAssetKnapsackGame.optVal ∧
    xHat ∈ twoAssetKnapsackGame.interdictSet ∧
    twoAssetKnapsackGame.IsEnumStrengtheningCoeff xHat dTilde ∧
    twoAssetKnapsackGame.boundCutCoeff xHat zLow = (fun _ ↦ 1) ∧
    twoAssetKnapsackGame.combinedCutCoeff dTilde xHat zLow = dTilde ∧
    twoAssetKnapsackGame.fortCutRHS xHat w₁ = -5 ∧
    twoAssetKnapsackGame.enumCutRHS dTilde xHat w₁ = -3 ∧
    twoAssetKnapsackGame.boundCutRHS xHat zLow w₁ = -3 ∧
    twoAssetKnapsackGame.combinedCutRHS dTilde xHat zLow w₁ = -3 ∧
    twoAssetKnapsackGame.fortCutRHS xHat w₁ < twoAssetKnapsackGame.enumCutRHS dTilde xHat w₁ ∧
    twoAssetKnapsackGame.fortCutRHS xHat w₁ < twoAssetKnapsackGame.boundCutRHS xHat zLow w₁ ∧
    twoAssetKnapsackGame.fortCutRHS xHat w₁ <
      twoAssetKnapsackGame.combinedCutRHS dTilde xHat zLow w₁ := by
  intro xHat dTilde w₁ zLow
  have hspec := twoAssetKnapsackGame_spec
  have hBf := hspec.2.2.2.2.1
  have hBi := hspec.2.2.2.2.2.1
  have hYne := hspec.2.2.2.2.2.2.2.1
  have hYbin := hspec.2.2.2.2.2.2.2.2.1
  have hrec0 : (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) ∈
      twoAssetKnapsackGame.recourseSet := by
    rw [twoAssetKnapsackGame_recourseSet, Set.mem_ofPred_eq]
    exact ⟨fun i ↦ by fin_cases i <;> simp, by norm_num⟩
  have hrec1 : (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) ∈
      twoAssetKnapsackGame.recourseSet := by
    rw [twoAssetKnapsackGame_recourseSet, Set.mem_ofPred_eq]
    exact ⟨fun i ↦ by fin_cases i <;> simp, by norm_num⟩
  have hval0 : twoAssetKnapsackGame.interdictVal 0 = -3 := by
    refine le_antisymm ?_ ?_
    · refine (twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin 0 hrec0).trans ?_
      rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
      simp [dotProduct, Fin.sum_univ_two]
    · refine twoAssetKnapsackGame.le_interdictVal hYne 0 fun y hy ↦ ?_
      rw [twoAssetKnapsackGame_recourseSet, Set.mem_ofPred_eq] at hy
      rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
      simp only [dotProduct, Fin.sum_univ_two]
      norm_num
      have hy0 := (hy.1 0).nonneg
      linarith [hy.2]
  have hzLow : zLow = -3 := by
    simpa [zLow, recourseMinNoInterdict_apply] using hval0
  have hzLow_opt : zLow ≤ twoAssetKnapsackGame.optVal :=
    twoAssetKnapsackGame.recourseMinNoInterdict_le_optVal hBf hBi
  have hxHat_mem : xHat ∈ twoAssetKnapsackGame.interdictSet := by
    rw [mem_interdictSet_iff, twoAssetKnapsackGame_interdictCost,
      twoAssetKnapsackGame_interdictBudget]
    refine ⟨fun i ↦ by fin_cases i <;> simp [xHat], ?_⟩
    simp [dotProduct, xHat]
  have hval_xHat : twoAssetKnapsackGame.interdictVal xHat = -2 := by
    refine le_antisymm ?_ ?_
    · refine (twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin xHat hrec1).trans ?_
      rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
      simp [dotProduct, xHat]
    · refine twoAssetKnapsackGame.le_interdictVal hYne xHat fun y hy ↦ ?_
      rw [twoAssetKnapsackGame_recourseSet, Set.mem_ofPred_eq] at hy
      rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
      simp only [dotProduct, Fin.sum_univ_two, xHat]
      norm_num
      have hy0 := (hy.1 0).le_one
      linarith
  have hstr : twoAssetKnapsackGame.IsEnumStrengtheningCoeff xHat dTilde := by
    classical
    rw [isEnumStrengtheningCoeff_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [twoAssetKnapsackGame_deprecCost]
      fin_cases i <;> norm_num [dTilde]
    · rw [isEnumCoeffCond_iff]
      intro P hP _
      have hsub : P ⊆ ({1} : Finset (Fin 2)) := by
        intro i hi
        have hmem := mem_support_iff.mp (hP hi)
        fin_cases i
        · simp [xHat] at hmem
        · simp
      rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
      · have hdrop0 : fortDrop xHat (∅ : Finset (Fin 2)) = xHat := by
          ext i
          simp
        simp [hdrop0]
      · have hdrop0 : fortDrop xHat ({1} : Finset (Fin 2)) = 0 := by
          ext i
          fin_cases i <;> simp [xHat]
        rw [hdrop0, hval_xHat, hval0, Finset.sum_singleton]
        norm_num [dTilde]
  have hboundCoeff : twoAssetKnapsackGame.boundCutCoeff xHat zLow = fun _ ↦ 1 := by
    ext i
    rw [boundCutCoeff_apply, twoAssetKnapsackGame_deprecCost, hval_xHat, hzLow]
    fin_cases i <;> norm_num
  have hcombCoeff : twoAssetKnapsackGame.combinedCutCoeff dTilde xHat zLow = dTilde := by
    ext i
    rw [combinedCutCoeff_apply, hval_xHat, hzLow]
    fin_cases i <;> norm_num [dTilde]
  have hfortRHS : twoAssetKnapsackGame.fortCutRHS xHat w₁ = -5 := by
    rw [fortCutRHS_apply, twoAssetKnapsackGame_deprecCost, hval_xHat]
    simp only [Fin.sum_univ_two, xHat, w₁]
    norm_num
  have henumRHS : twoAssetKnapsackGame.enumCutRHS dTilde xHat w₁ = -3 := by
    rw [enumCutRHS_apply, hval_xHat]
    simp only [Fin.sum_univ_two, dTilde, xHat, w₁]
    norm_num
  have hboundRHS : twoAssetKnapsackGame.boundCutRHS xHat zLow w₁ = -3 := by
    rw [boundCutRHS_apply, hboundCoeff, hval_xHat]
    simp only [Fin.sum_univ_two, xHat, w₁]
    norm_num
  have hcombRHS : twoAssetKnapsackGame.combinedCutRHS dTilde xHat zLow w₁ = -3 := by
    rw [combinedCutRHS_apply, hcombCoeff, hval_xHat]
    simp only [Fin.sum_univ_two, dTilde, xHat, w₁]
    norm_num
  refine ⟨hzLow, hzLow_opt, hxHat_mem, hstr, hboundCoeff, hcombCoeff, hfortRHS, henumRHS,
    hboundRHS, hcombRHS, ?_, ?_, ?_⟩ <;> linarith

end Witness

end FortificationGame

end Papers.arxiv_2111_13400
