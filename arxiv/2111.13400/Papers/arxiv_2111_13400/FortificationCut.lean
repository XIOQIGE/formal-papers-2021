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

public import Papers.arxiv_2111_13400.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases

/-!
# Three-Level 0-1 Fortification Games: Single-Level Reformulation and Fortification Cuts

Single-level mixed-integer programming reformulations and fortification cuts from Section 2.1
(*Single-level Reformulation and Fortification Cuts*) of Markus Leitner, Ivana Ljubić,
Michele Monaci, Markus Sinnl, and Kübra Tanınmış, *An Exact Method for Fortification Games*
(`arXiv:2111.13400v2`, `main_v2.tex`).

## Main declarations

- **Cut right-hand sides and single-level reformulations**: `FortificationGame.bigMCutRHS`,
  `FortificationGame.fortCutRHS`, `FortificationGame.IsValueFuncFeasible`,
  `FortificationGame.IsBigMCutFeasible`, `FortificationGame.IsFortCutFeasible`,
  `FortificationGame.valueFuncOptVal`, `FortificationGame.bigMReformOptVal`,
  `FortificationGame.fortCutReformOptVal`, `FortificationGame.bigMCutRHS_deprecCost`,
  `FortificationGame.isBigMCutFeasible_deprecCost_iff`.
- **Big-$M$ identity and single-level reformulation**:
  `FortificationGame.mul_eq_zero_of_mem_interdictSetAt`,
  `FortificationGame.bigMCutRHS_eq_interdictVal_of_mem_interdictSetAt`,
  `FortificationGame.fortCutRHS_eq_interdictVal_of_mem_interdictSetAt`,
  `FortificationGame.bigMCutRHS_le_fortVal`, `FortificationGame.sum_deprecCost_sufficient_bigM`,
  `FortificationGame.fortVal_eq_sSup_bigMCutRHS`,
  `FortificationGame.isBigMCutFeasible_iff_isValueFuncFeasible`,
  `FortificationGame.optVal_eq_valueFuncOptVal`, `FortificationGame.optVal_eq_bigMReformOptVal`.
- **Fortification cuts and dominance over Big-$M$**:
  `FortificationGame.interdictVal_residual_ge_fortCutRHS`,
  `FortificationGame.fortCutRHS_le_fortVal`, `FortificationGame.fortCut_valid`,
  `FortificationGame.fortVal_eq_sSup_fortCutRHS`,
  `FortificationGame.isFortCutFeasible_iff_isValueFuncFeasible`,
  `FortificationGame.optVal_eq_fortCutReformOptVal`,
  `FortificationGame.exists_isMinOn_fortCutReform`, `FortificationGame.bigMCutRHS_le_fortCutRHS`,
  `FortificationGame.isBigMCutFeasible_of_isFortCutFeasible`,
  `FortificationGame.fortCut_lpRelax_dominates_bigM`,
  `FortificationGame.bigMCutRHS_lt_fortCutRHS_of_lt`.
- **Witness verification**: `FortificationGame.twoAssetKnapsackGame_fortCutReformOptVal`,
  `FortificationGame.twoAssetKnapsackGame_fortCut_witness`.

## Source correspondence

Covers Section 2.1 (lines 287–418) of `main_v2.tex`:
- `\eqref{eq:eq7}` (lines 296–302): `mul_eq_zero_of_mem_interdictSetAt`,
  `bigMCutRHS_eq_interdictVal_of_mem_interdictSetAt`, `sum_deprecCost_sufficient_bigM`,
  `fortVal_eq_sSup_bigMCutRHS`, `fortVal_eq_sSup_fortCutRHS`.
- `\eqref{eq:reform_obj}`–`\eqref{eq:reform_feas}` (lines 303–307): `IsValueFuncFeasible`,
  `valueFuncOptVal`, `optVal_eq_valueFuncOptVal`.
- `\eqref{eq:PhiF}` and `\eqref{eq:fortification-obj}`–`\eqref{eq:fortification}` (lines 309–319):
  `bigMCutRHS`, `IsBigMCutFeasible`, `bigMReformOptVal`, `bigMCutRHS_le_fortVal`,
  `isBigMCutFeasible_iff_isValueFuncFeasible`, `optVal_eq_bigMReformOptVal`.
- Theorem `\label{theo:fort_cut}` and `\eqref{eq:fort_cut}` (lines 334–412): `fortCutRHS`,
  `IsFortCutFeasible`, `fortCutReformOptVal`, `interdictVal_residual_ge_fortCutRHS`,
  `fortCutRHS_le_fortVal`, `fortCut_valid`, `isFortCutFeasible_iff_isValueFuncFeasible`,
  `optVal_eq_fortCutReformOptVal`, `exists_isMinOn_fortCutReform`.
- Big-$M$ dual-bound comparison (lines 327–330): `bigMCutRHS_le_fortCutRHS`,
  `isBigMCutFeasible_of_isFortCutFeasible`, `fortCut_lpRelax_dominates_bigM`,
  `bigMCutRHS_lt_fortCutRHS_of_lt`, and the concrete witness checks on `twoAssetKnapsackGame`.

-/

@[expose] public section

namespace Papers.arxiv_2111_13400

namespace FortificationGame

/-! ### Cut right-hand sides and single-level reformulations -/

section Definitions

variable {N : Type*}

/-- Right-hand side `Φ_I(x) - ∑ i, M i * x i * w i` of a Big-$M$ fortification cut at
interdiction strategy `x` and fortification strategy `w`. -/
noncomputable def bigMCutRHS [Fintype N] (G : FortificationGame N) (M x w : N → ℝ) : ℝ :=
  G.interdictVal x - ∑ i, M i * x i * w i

lemma bigMCutRHS_def [Fintype N] (G : FortificationGame N) (M x w : N → ℝ) :
    G.bigMCutRHS M x w = G.interdictVal x - ∑ i, M i * x i * w i := rfl

@[simp, grind =]
lemma bigMCutRHS_apply [Fintype N] (G : FortificationGame N) (M x w : N → ℝ) :
    G.bigMCutRHS M x w = G.interdictVal x - ∑ i, M i * x i * w i := rfl

/-- Right-hand side `Φ_I(x) - ∑ i, d_i * x i * w i` of a fortification cut using the
depreciation costs `G.deprecCost` as tight cut coefficients. -/
noncomputable def fortCutRHS [Fintype N] (G : FortificationGame N) (x w : N → ℝ) : ℝ :=
  G.interdictVal x - ∑ i, G.deprecCost i * x i * w i

lemma fortCutRHS_def [Fintype N] (G : FortificationGame N) (x w : N → ℝ) :
    G.fortCutRHS x w = G.interdictVal x - ∑ i, G.deprecCost i * x i * w i := rfl

@[simp, grind =]
lemma fortCutRHS_apply [Fintype N] (G : FortificationGame N) (x w : N → ℝ) :
    G.fortCutRHS x w = G.interdictVal x - ∑ i, G.deprecCost i * x i * w i := rfl

/-- Feasibility of `(w, θ)` in the value-function single-level reformulation: `w ∈ G.fortSet`
and `G.fortVal w ≤ θ`. -/
def IsValueFuncFeasible [Fintype N] (G : FortificationGame N) (w : N → ℝ) (θ : ℝ) : Prop :=
  w ∈ G.fortSet ∧ G.fortVal w ≤ θ

lemma isValueFuncFeasible_def [Fintype N] (G : FortificationGame N) (w : N → ℝ) (θ : ℝ) :
    G.IsValueFuncFeasible w θ = (w ∈ G.fortSet ∧ G.fortVal w ≤ θ) := rfl

@[simp, grind =]
lemma isValueFuncFeasible_iff [Fintype N] (G : FortificationGame N) (w : N → ℝ) (θ : ℝ) :
    G.IsValueFuncFeasible w θ ↔ w ∈ G.fortSet ∧ G.fortVal w ≤ θ := Iff.rfl

/-- Feasibility of `(w, θ)` in the Big-$M$ single-level reformulation: `w ∈ G.fortSet` and
`G.bigMCutRHS M x w ≤ θ` for all `x ∈ G.interdictSet`. -/
def IsBigMCutFeasible [Fintype N] (G : FortificationGame N) (M w : N → ℝ) (θ : ℝ) : Prop :=
  w ∈ G.fortSet ∧ ∀ x ∈ G.interdictSet, G.bigMCutRHS M x w ≤ θ

lemma isBigMCutFeasible_def [Fintype N] (G : FortificationGame N) (M w : N → ℝ) (θ : ℝ) :
    G.IsBigMCutFeasible M w θ =
      (w ∈ G.fortSet ∧ ∀ x ∈ G.interdictSet, G.bigMCutRHS M x w ≤ θ) := rfl

@[simp, grind =]
lemma isBigMCutFeasible_iff [Fintype N] (G : FortificationGame N) (M w : N → ℝ) (θ : ℝ) :
    G.IsBigMCutFeasible M w θ ↔ w ∈ G.fortSet ∧ ∀ x ∈ G.interdictSet, G.bigMCutRHS M x w ≤ θ :=
  Iff.rfl

/-- Feasibility of `(w, θ)` in the fortification-cut single-level reformulation: `w ∈ G.fortSet`
and `G.fortCutRHS x w ≤ θ` for all `x ∈ G.interdictSet`. -/
def IsFortCutFeasible [Fintype N] (G : FortificationGame N) (w : N → ℝ) (θ : ℝ) : Prop :=
  w ∈ G.fortSet ∧ ∀ x ∈ G.interdictSet, G.fortCutRHS x w ≤ θ

lemma isFortCutFeasible_def [Fintype N] (G : FortificationGame N) (w : N → ℝ) (θ : ℝ) :
    G.IsFortCutFeasible w θ = (w ∈ G.fortSet ∧ ∀ x ∈ G.interdictSet, G.fortCutRHS x w ≤ θ) := rfl

@[simp, grind =]
lemma isFortCutFeasible_iff [Fintype N] (G : FortificationGame N) (w : N → ℝ) (θ : ℝ) :
    G.IsFortCutFeasible w θ ↔ w ∈ G.fortSet ∧ ∀ x ∈ G.interdictSet, G.fortCutRHS x w ≤ θ :=
  Iff.rfl

/-- Optimal value `sInf {θ : ℝ | ∃ w, G.IsValueFuncFeasible w θ}` of the value-function
single-level reformulation. -/
noncomputable def valueFuncOptVal [Fintype N] (G : FortificationGame N) : ℝ :=
  sInf {θ : ℝ | ∃ w, G.IsValueFuncFeasible w θ}

lemma valueFuncOptVal_def [Fintype N] (G : FortificationGame N) :
    G.valueFuncOptVal = sInf {θ : ℝ | ∃ w, G.IsValueFuncFeasible w θ} := rfl

@[simp, grind =]
lemma valueFuncOptVal_apply [Fintype N] (G : FortificationGame N) :
    G.valueFuncOptVal = sInf {θ : ℝ | ∃ w, G.IsValueFuncFeasible w θ} := rfl

/-- Optimal value `sInf {θ : ℝ | ∃ w, G.IsBigMCutFeasible M w θ}` of the Big-$M$ single-level
reformulation. -/
noncomputable def bigMReformOptVal [Fintype N] (G : FortificationGame N) (M : N → ℝ) : ℝ :=
  sInf {θ : ℝ | ∃ w, G.IsBigMCutFeasible M w θ}

lemma bigMReformOptVal_def [Fintype N] (G : FortificationGame N) (M : N → ℝ) :
    G.bigMReformOptVal M = sInf {θ : ℝ | ∃ w, G.IsBigMCutFeasible M w θ} := rfl

@[simp, grind =]
lemma bigMReformOptVal_apply [Fintype N] (G : FortificationGame N) (M : N → ℝ) :
    G.bigMReformOptVal M = sInf {θ : ℝ | ∃ w, G.IsBigMCutFeasible M w θ} := rfl

/-- Optimal value `sInf {θ : ℝ | ∃ w, G.IsFortCutFeasible w θ}` of the fortification-cut
single-level reformulation. -/
noncomputable def fortCutReformOptVal [Fintype N] (G : FortificationGame N) : ℝ :=
  sInf {θ : ℝ | ∃ w, G.IsFortCutFeasible w θ}

lemma fortCutReformOptVal_def [Fintype N] (G : FortificationGame N) :
    G.fortCutReformOptVal = sInf {θ : ℝ | ∃ w, G.IsFortCutFeasible w θ} := rfl

@[simp, grind =]
lemma fortCutReformOptVal_apply [Fintype N] (G : FortificationGame N) :
    G.fortCutReformOptVal = sInf {θ : ℝ | ∃ w, G.IsFortCutFeasible w θ} := rfl

/-- Instantiating the Big-$M$ cut right-hand side at `M = G.deprecCost` equals
`G.fortCutRHS`. -/
theorem bigMCutRHS_deprecCost [Fintype N] (G : FortificationGame N) (x w : N → ℝ) :
    G.bigMCutRHS G.deprecCost x w = G.fortCutRHS x w := rfl

/-- Instantiating Big-$M$ single-level feasibility at `M = G.deprecCost` is equivalent to
fortification-cut feasibility. -/
theorem isBigMCutFeasible_deprecCost_iff [Fintype N] (G : FortificationGame N) (w : N → ℝ)
    (θ : ℝ) : G.IsBigMCutFeasible G.deprecCost w θ ↔ G.IsFortCutFeasible w θ := Iff.rfl

end Definitions

/-! ### Big-$M$ identity and single-level reformulation -/

section BigMReformulation

variable {N : Type*} [Fintype N] (G : FortificationGame N)

private lemma sSup_image_interdictSet_le_iff (hBi : 0 ≤ G.interdictBudget) (f : (N → ℝ) → ℝ)
    {θ : ℝ} :
    sSup (f '' G.interdictSet) ≤ θ ↔ ∀ x ∈ G.interdictSet, f x ≤ θ := by
  have hneX : G.interdictSet.Nonempty := ⟨0, G.zero_mem_interdictSet hBi⟩
  constructor
  · intro hsup x hx
    exact (le_csSup (G.finite_interdictSet.image _).bddAbove ⟨x, hx, rfl⟩).trans hsup
  · intro hle
    refine csSup_le (hneX.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hle x hx

/-- Any feasible interdiction `x ∈ G.interdictSetAt w` satisfies `x i * w i = 0` for every
coordinate `i` whenever `w` is nonnegative. -/
theorem mul_eq_zero_of_mem_interdictSetAt {x w : N → ℝ} (hx : x ∈ G.interdictSetAt w)
    (hw : ∀ i, 0 ≤ w i) : ∀ i, x i * w i = 0 := by
  intro i
  have hx' := (G.mem_interdictSetAt_iff).mp hx
  have hxBin := ((G.mem_interdictSet_iff).mp hx'.1).1
  rcases Optimization.isBinary_iff (x i) |>.mp (hxBin i) with h0 | h1
  · simp [h0]
  · have hwi : w i = 0 := le_antisymm (by linarith [hx'.2 i]) (hw i)
    simp [hwi]

/-- For `x ∈ G.interdictSetAt w` and nonnegative `w`, `G.bigMCutRHS M x w` coincides with
`G.interdictVal x`. -/
theorem bigMCutRHS_eq_interdictVal_of_mem_interdictSetAt (M : N → ℝ) {x w : N → ℝ}
    (hx : x ∈ G.interdictSetAt w) (hw : ∀ i, 0 ≤ w i) :
    G.bigMCutRHS M x w = G.interdictVal x := by
  rw [bigMCutRHS_apply]
  have hzero : ∑ i, M i * x i * w i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [mul_assoc, G.mul_eq_zero_of_mem_interdictSetAt hx hw i, mul_zero]
  rw [hzero, sub_zero]

/-- For `x ∈ G.interdictSetAt w` and nonnegative `w`, `G.fortCutRHS x w` coincides with
`G.interdictVal x`. -/
theorem fortCutRHS_eq_interdictVal_of_mem_interdictSetAt {x w : N → ℝ}
    (hx : x ∈ G.interdictSetAt w) (hw : ∀ i, 0 ≤ w i) :
    G.fortCutRHS x w = G.interdictVal x :=
  G.bigMCutRHS_eq_interdictVal_of_mem_interdictSetAt G.deprecCost hx hw

/-- Valid inequality for Big-$M$ cuts: when `x ∈ G.interdictSet`, `w` is binary,
`G.interdictSetAt w` is nonempty, `M` is nonnegative, and `M i` bounds all value differences
between strategies in `G.interdictSet`, we have `G.bigMCutRHS M x w ≤ G.fortVal w`. -/
theorem bigMCutRHS_le_fortVal (M : N → ℝ) {x w : N → ℝ} (hx : x ∈ G.interdictSet)
    (hw : Optimization.IsBinaryVec w) (hne : (G.interdictSetAt w).Nonempty)
    (hM0 : ∀ i, 0 ≤ M i)
    (hM : ∀ x₁ ∈ G.interdictSet, ∀ x₂ ∈ G.interdictSet, ∀ i,
      G.interdictVal x₁ - G.interdictVal x₂ ≤ M i) :
    G.bigMCutRHS M x w ≤ G.fortVal w := by
  by_cases hxw : x ∈ G.interdictSetAt w
  · rw [G.bigMCutRHS_eq_interdictVal_of_mem_interdictSetAt M hxw (fun i ↦ (hw i).nonneg)]
    exact G.interdictVal_le_fortVal hxw
  · have hnot : ¬ ∀ i, x i ≤ 1 - w i := fun h ↦ hxw ((G.mem_interdictSetAt_iff).mpr ⟨hx, h⟩)
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hxBin := ((G.mem_interdictSet_iff).mp hx).1
    have hx1 : x i₀ = 1 := by
      rcases Optimization.isBinary_iff (x i₀) |>.mp (hxBin i₀) with h0 | h1
      · exfalso; have hle := (hw i₀).le_one; linarith
      · exact h1
    have hw1 : w i₀ = 1 := by
      rcases Optimization.isBinary_iff (w i₀) |>.mp (hw i₀) with h0 | h1
      · exfalso; have hle := (hxBin i₀).le_one; linarith
      · exact h1
    have hsum : M i₀ ≤ ∑ i, M i * x i * w i := by
      have hterm : M i₀ = M i₀ * x i₀ * w i₀ := by rw [hx1, hw1]; ring
      rw [hterm]
      exact Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (mul_nonneg (hM0 i) (hxBin i).nonneg) (hw i).nonneg)
        (Finset.mem_univ i₀)
    obtain ⟨x₂, hx₂⟩ := hne
    have hdiff := hM x hx x₂ (G.interdictSetAt_subset_interdictSet w hx₂) i₀
    have hle2 := G.interdictVal_le_fortVal hx₂
    rw [bigMCutRHS_apply]
    linarith

/-- Any vector `M` satisfying `∑ j, G.deprecCost j ≤ M i` for all `i` is a valid Big-$M$ bound
between strategies in `G.interdictSet` when `G.deprecCost ≥ 0` and `G.recourseSet` is binary and
nonempty. -/
theorem sum_deprecCost_sufficient_bigM (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {M : N → ℝ} (hM : ∀ i, ∑ j, G.deprecCost j ≤ M i) :
    ∀ x₁ ∈ G.interdictSet, ∀ x₂ ∈ G.interdictSet, ∀ i,
      G.interdictVal x₁ - G.interdictVal x₂ ≤ M i := by
  intro x₁ hx₁ x₂ hx₂ i
  obtain ⟨y₂, hy₂, hmin⟩ := G.exists_isMinOn_recourseObj hY hYne x₂
  have h1 : G.interdictVal x₁ ≤ G.recourseObj x₁ y₂ := G.interdictVal_le_recourseObj hY x₁ hy₂
  have h2 : G.recourseObj x₂ y₂ ≤ G.interdictVal x₂ :=
    G.le_interdictVal hYne x₂ fun y hy ↦ hmin hy
  have hx₁Bin := ((G.mem_interdictSet_iff).mp hx₁).1
  have hx₂Bin := ((G.mem_interdictSet_iff).mp hx₂).1
  have hdiff : G.recourseObj x₁ y₂ - G.recourseObj x₂ y₂ ≤ ∑ j, G.deprecCost j := by
    simp only [recourseObj_apply]
    have hsub : G.recourseCost ⬝ᵥ y₂ + ∑ j, G.deprecCost j * x₁ j * y₂ j -
        (G.recourseCost ⬝ᵥ y₂ + ∑ j, G.deprecCost j * x₂ j * y₂ j) =
        ∑ j, G.deprecCost j * (x₁ j - x₂ j) * y₂ j := by
      have hconst : G.recourseCost ⬝ᵥ y₂ + ∑ j, G.deprecCost j * x₁ j * y₂ j -
          (G.recourseCost ⬝ᵥ y₂ + ∑ j, G.deprecCost j * x₂ j * y₂ j) =
          ∑ j, (G.deprecCost j * x₁ j * y₂ j - G.deprecCost j * x₂ j * y₂ j) := by
        rw [Finset.sum_sub_distrib]
        ring
      rw [hconst]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsub]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hy2 := hY y₂ hy₂ j
    have hprod : 0 ≤ G.deprecCost j * y₂ j := mul_nonneg (hd j) hy2.nonneg
    have hle1 : x₁ j - x₂ j ≤ 1 := by linarith [(hx₁Bin j).le_one, (hx₂Bin j).nonneg]
    have hxy : G.deprecCost j * (x₁ j - x₂ j) * y₂ j ≤ G.deprecCost j * y₂ j := by
      calc G.deprecCost j * (x₁ j - x₂ j) * y₂ j
          = (G.deprecCost j * y₂ j) * (x₁ j - x₂ j) := by ring
        _ ≤ (G.deprecCost j * y₂ j) * 1 := mul_le_mul_of_nonneg_left hle1 hprod
        _ = G.deprecCost j * y₂ j := mul_one _
    exact hxy.trans (mul_le_of_le_one_right (hd j) hy2.le_one)
  have hobj : G.interdictVal x₁ - G.interdictVal x₂ ≤
      G.recourseObj x₁ y₂ - G.recourseObj x₂ y₂ := by linarith
  exact hobj.trans (hdiff.trans (hM i))

/-- Value-function identity for Big-$M$ cuts: `G.fortVal w` equals the supremum of
`G.bigMCutRHS M x w` over `x ∈ G.interdictSet` for every binary `w`. -/
theorem fortVal_eq_sSup_bigMCutRHS (hBi : 0 ≤ G.interdictBudget) {M : N → ℝ}
    (hM0 : ∀ i, 0 ≤ M i)
    (hM : ∀ x₁ ∈ G.interdictSet, ∀ x₂ ∈ G.interdictSet, ∀ i,
      G.interdictVal x₁ - G.interdictVal x₂ ≤ M i)
    {w : N → ℝ} (hw : Optimization.IsBinaryVec w) :
    G.fortVal w = sSup ((fun x ↦ G.bigMCutRHS M x w) '' G.interdictSet) := by
  have hneAt : (G.interdictSetAt w).Nonempty :=
    ⟨0, G.zero_mem_interdictSetAt hBi (fun i ↦ (hw i).le_one)⟩
  have hneX : G.interdictSet.Nonempty := ⟨0, G.zero_mem_interdictSet hBi⟩
  refine le_antisymm ?_ ?_
  · refine G.fortVal_le hneAt fun x hx ↦ ?_
    rw [← G.bigMCutRHS_eq_interdictVal_of_mem_interdictSetAt M hx (fun i ↦ (hw i).nonneg)]
    exact le_csSup (G.finite_interdictSet.image _).bddAbove
      ⟨x, G.interdictSetAt_subset_interdictSet w hx, rfl⟩
  · refine csSup_le (hneX.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact G.bigMCutRHS_le_fortVal M hx hw hneAt hM0 hM

/-- Equivalence between Big-$M$ single-level cut feasibility and value-function epigraph
feasibility under nonnegative interdiction budget and sufficient Big-$M$ bounds. -/
theorem isBigMCutFeasible_iff_isValueFuncFeasible (hBi : 0 ≤ G.interdictBudget) {M : N → ℝ}
    (hM0 : ∀ i, 0 ≤ M i)
    (hM : ∀ x₁ ∈ G.interdictSet, ∀ x₂ ∈ G.interdictSet, ∀ i,
      G.interdictVal x₁ - G.interdictVal x₂ ≤ M i)
    {w : N → ℝ} {θ : ℝ} :
    G.IsBigMCutFeasible M w θ ↔ G.IsValueFuncFeasible w θ := by
  simp only [isBigMCutFeasible_iff, isValueFuncFeasible_iff]
  refine and_congr_right fun hw ↦ ?_
  have hwBin : Optimization.IsBinaryVec w := ((G.mem_fortSet_iff).mp hw).1
  rw [G.fortVal_eq_sSup_bigMCutRHS hBi hM0 hM hwBin]
  exact (G.sSup_image_interdictSet_le_iff hBi (fun x ↦ G.bigMCutRHS M x w)).symm

/-- Equivalence between `G.optVal` and the epigraph value-function reformulation
`G.valueFuncOptVal`, holding unconditionally for both empty and nonempty `G.fortSet`. -/
theorem optVal_eq_valueFuncOptVal : G.optVal = G.valueFuncOptVal := by
  by_cases hne : G.fortSet.Nonempty
  · have hSne : {θ : ℝ | ∃ w, G.IsValueFuncFeasible w θ}.Nonempty := by
      obtain ⟨w₀, hw₀⟩ := hne
      exact ⟨G.fortVal w₀, w₀, (G.isValueFuncFeasible_iff w₀ (G.fortVal w₀)).mpr ⟨hw₀, le_rfl⟩⟩
    have hSbdd : BddBelow {θ : ℝ | ∃ w, G.IsValueFuncFeasible w θ} := by
      refine ⟨G.optVal, fun θ ⟨w, hfeas⟩ ↦ ?_⟩
      have hw := (G.isValueFuncFeasible_iff w θ).mp hfeas
      exact (G.optVal_le_fortVal hw.1).trans hw.2
    refine le_antisymm ?_ ?_
    · rw [valueFuncOptVal_apply]
      refine le_csInf hSne fun θ ⟨w, hfeas⟩ ↦ ?_
      have hw := (G.isValueFuncFeasible_iff w θ).mp hfeas
      exact (G.optVal_le_fortVal hw.1).trans hw.2
    · refine G.le_optVal hne fun w hw ↦ ?_
      rw [valueFuncOptVal_apply]
      exact csInf_le hSbdd ⟨w, (G.isValueFuncFeasible_iff w (G.fortVal w)).mpr ⟨hw, le_rfl⟩⟩
  · have hempW : G.fortSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hempS : {θ : ℝ | ∃ w, G.IsValueFuncFeasible w θ} = ∅ := by
      ext θ
      simp [hempW]
    rw [optVal_apply, valueFuncOptVal_apply, hempW, Set.image_empty, hempS]

/-- Exactness of the Big-$M$ single-level reformulation under nonnegative interdiction budget
and sufficient Big-$M$ bounds. -/
theorem optVal_eq_bigMReformOptVal (hBi : 0 ≤ G.interdictBudget) {M : N → ℝ}
    (hM0 : ∀ i, 0 ≤ M i)
    (hM : ∀ x₁ ∈ G.interdictSet, ∀ x₂ ∈ G.interdictSet, ∀ i,
      G.interdictVal x₁ - G.interdictVal x₂ ≤ M i) :
    G.optVal = G.bigMReformOptVal M := by
  rw [G.optVal_eq_valueFuncOptVal, valueFuncOptVal_apply, bigMReformOptVal_apply]
  have hset : {θ : ℝ | ∃ w, G.IsValueFuncFeasible w θ} =
      {θ : ℝ | ∃ w, G.IsBigMCutFeasible M w θ} := by
    ext θ
    simp only [Set.mem_ofPred_eq]
    exact exists_congr fun w ↦ (G.isBigMCutFeasible_iff_isValueFuncFeasible hBi hM0 hM).symm
  rw [hset]

end BigMReformulation

/-! ### Fortification cuts and dominance over Big-$M$ -/

section FortificationCutTheorem

variable {N : Type*} [Fintype N] (G : FortificationGame N)

/-- Residual-strategy lower bound for fortification cuts: for nonnegative `d`, `x`, `w` and
nonempty binary `G.recourseSet`, `G.fortCutRHS x w ≤ G.interdictVal (residualInterdict x w)`. -/
theorem interdictVal_residual_ge_fortCutRHS (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {x w : N → ℝ} (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) :
    G.fortCutRHS x w ≤ G.interdictVal (residualInterdict x w) := by
  rw [fortCutRHS_apply]
  refine G.le_interdictVal hYne (residualInterdict x w) fun y hy ↦ ?_
  have hle : G.interdictVal x ≤ G.recourseObj x y := G.interdictVal_le_recourseObj hY x hy
  have hnonneg : 0 ≤ ∑ i, G.deprecCost i * x i * w i * (1 - y i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hd i) (hx i)) (hw i))
        (sub_nonneg.mpr (hY y hy i).le_one)
  have hdiff : G.recourseObj (residualInterdict x w) y -
      (G.recourseObj x y - ∑ i, G.deprecCost i * x i * w i) =
      ∑ i, G.deprecCost i * x i * w i * (1 - y i) := by
    simp only [recourseObj_apply, residualInterdict_apply]
    have hstep : G.recourseCost ⬝ᵥ y + ∑ i, G.deprecCost i * (x i * (1 - w i)) * y i -
        (G.recourseCost ⬝ᵥ y + ∑ i, G.deprecCost i * x i * y i -
          ∑ i, G.deprecCost i * x i * w i) =
        ∑ i, (G.deprecCost i * (x i * (1 - w i)) * y i - G.deprecCost i * x i * y i +
          G.deprecCost i * x i * w i) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hstep]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Pointwise fortification-cut bound `G.fortCutRHS x w ≤ G.fortVal w` for every feasible
interdiction `x ∈ G.interdictSet` and binary fortification `w`. -/
theorem fortCutRHS_le_fortVal (hg : ∀ i, 0 ≤ G.interdictCost i)
    (hd : ∀ i, 0 ≤ G.deprecCost i) (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y)
    (hYne : G.recourseSet.Nonempty) {x w : N → ℝ} (hx : x ∈ G.interdictSet)
    (hw : Optimization.IsBinaryVec w) : G.fortCutRHS x w ≤ G.fortVal w := by
  have hxBin := ((G.mem_interdictSet_iff).mp hx).1
  have hcut := G.interdictVal_residual_ge_fortCutRHS hd hY hYne
    (fun i ↦ (hxBin i).nonneg) (fun i ↦ (hw i).nonneg)
  have hmem := G.residualInterdict_mem_interdictSetAt hg hx hw
  exact hcut.trans (G.interdictVal_le_fortVal hmem)

/-- Validity of fortification cuts for the value-function reformulation: every feasible
`(w, θ)` satisfies `G.fortCutRHS x w ≤ θ` for all `x ∈ G.interdictSet`. -/
theorem fortCut_valid (hg : ∀ i, 0 ≤ G.interdictCost i) (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {w : N → ℝ} {θ : ℝ} (hfeas : G.IsValueFuncFeasible w θ) :
    ∀ x ∈ G.interdictSet, G.fortCutRHS x w ≤ θ := by
  have hw := (G.isValueFuncFeasible_iff w θ).mp hfeas
  have hwBin : Optimization.IsBinaryVec w := ((G.mem_fortSet_iff).mp hw.1).1
  exact fun x hx ↦ (G.fortCutRHS_le_fortVal hg hd hY hYne hx hwBin).trans hw.2

/-- Value-function identity for fortification cuts: `G.fortVal w` equals the supremum of
`G.fortCutRHS x w` over `x ∈ G.interdictSet` for every binary `w`. -/
theorem fortVal_eq_sSup_fortCutRHS (hBi : 0 ≤ G.interdictBudget)
    (hg : ∀ i, 0 ≤ G.interdictCost i) (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {w : N → ℝ} (hw : Optimization.IsBinaryVec w) :
    G.fortVal w = sSup ((fun x ↦ G.fortCutRHS x w) '' G.interdictSet) := by
  have hneAt : (G.interdictSetAt w).Nonempty :=
    ⟨0, G.zero_mem_interdictSetAt hBi (fun i ↦ (hw i).le_one)⟩
  have hneX : G.interdictSet.Nonempty := ⟨0, G.zero_mem_interdictSet hBi⟩
  refine le_antisymm ?_ ?_
  · refine G.fortVal_le hneAt fun x hx ↦ ?_
    rw [← G.fortCutRHS_eq_interdictVal_of_mem_interdictSetAt hx (fun i ↦ (hw i).nonneg)]
    exact le_csSup (G.finite_interdictSet.image _).bddAbove
      ⟨x, G.interdictSetAt_subset_interdictSet w hx, rfl⟩
  · refine csSup_le (hneX.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact G.fortCutRHS_le_fortVal hg hd hY hYne hx hw

/-- Sufficiency and necessity of fortification cuts: `(w, θ)` is feasible for the fortification-cut
reformulation if and only if it is feasible for the value-function reformulation. -/
theorem isFortCutFeasible_iff_isValueFuncFeasible (hBi : 0 ≤ G.interdictBudget)
    (hg : ∀ i, 0 ≤ G.interdictCost i) (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty)
    {w : N → ℝ} {θ : ℝ} :
    G.IsFortCutFeasible w θ ↔ G.IsValueFuncFeasible w θ := by
  simp only [isFortCutFeasible_iff, isValueFuncFeasible_iff]
  refine and_congr_right fun hw ↦ ?_
  have hwBin : Optimization.IsBinaryVec w := ((G.mem_fortSet_iff).mp hw).1
  rw [G.fortVal_eq_sSup_fortCutRHS hBi hg hd hY hYne hwBin]
  exact (G.sSup_image_interdictSet_le_iff hBi (fun x ↦ G.fortCutRHS x w)).symm

/-- Exactness of the fortification-cut single-level reformulation under nonnegative interdiction
budget, nonnegative costs, and nonempty binary recourse set. -/
theorem optVal_eq_fortCutReformOptVal (hBi : 0 ≤ G.interdictBudget)
    (hg : ∀ i, 0 ≤ G.interdictCost i) (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty) :
    G.optVal = G.fortCutReformOptVal := by
  rw [G.optVal_eq_valueFuncOptVal, valueFuncOptVal_apply, fortCutReformOptVal_apply]
  have hset : {θ : ℝ | ∃ w, G.IsValueFuncFeasible w θ} =
      {θ : ℝ | ∃ w, G.IsFortCutFeasible w θ} := by
    ext θ
    simp only [Set.mem_ofPred_eq]
    exact exists_congr fun w ↦
      (G.isFortCutFeasible_iff_isValueFuncFeasible hBi hg hd hY hYne).symm
  rw [hset]

/-- Existence and attainment of an optimal solution `(w, θ)` in the fortification-cut single-level
reformulation matching `G.optVal`. -/
theorem exists_isMinOn_fortCutReform (hBf : 0 ≤ G.fortBudget) (hBi : 0 ≤ G.interdictBudget)
    (hg : ∀ i, 0 ≤ G.interdictCost i) (hd : ∀ i, 0 ≤ G.deprecCost i)
    (hY : ∀ y ∈ G.recourseSet, Optimization.IsBinaryVec y) (hYne : G.recourseSet.Nonempty) :
    ∃ w θ, G.IsFortCutFeasible w θ ∧ θ = G.optVal ∧
      ∀ w' θ', G.IsFortCutFeasible w' θ' → θ ≤ θ' := by
  have hWne : G.fortSet.Nonempty := ⟨0, G.zero_mem_fortSet hBf⟩
  obtain ⟨w, hw, hmin⟩ := G.exists_isMinOn_fortVal hWne
  have hfeas : G.IsFortCutFeasible w (G.fortVal w) :=
    (G.isFortCutFeasible_iff_isValueFuncFeasible hBi hg hd hY hYne).mpr
      ((G.isValueFuncFeasible_iff w (G.fortVal w)).mpr ⟨hw, le_rfl⟩)
  have hopt : G.fortVal w = G.optVal :=
    le_antisymm (G.le_optVal hWne fun w' hw' ↦ hmin hw') (G.optVal_le_fortVal hw)
  refine ⟨w, G.fortVal w, hfeas, hopt, fun w' θ' hfeas' ↦ ?_⟩
  have hvf := (G.isValueFuncFeasible_iff w' θ').mp
    ((G.isFortCutFeasible_iff_isValueFuncFeasible hBi hg hd hY hYne).mp hfeas')
  exact (hmin hvf.1).trans hvf.2

/-- Pointwise dominance of fortification cuts over Big-$M$ cuts: whenever `G.deprecCost ≤ M`
coordinatewise and `x`, `w` are nonnegative, `G.bigMCutRHS M x w ≤ G.fortCutRHS x w`. -/
theorem bigMCutRHS_le_fortCutRHS {M x w : N → ℝ} (hM : ∀ i, G.deprecCost i ≤ M i)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) :
    G.bigMCutRHS M x w ≤ G.fortCutRHS x w := by
  simp only [bigMCutRHS_apply, fortCutRHS_apply]
  refine sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ ?_) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM i) (hx i)) (hw i)

/-- MIP-level dominance: when `G.deprecCost ≤ M` coordinatewise, every `(w, θ)` satisfying all
fortification cuts also satisfies all Big-$M$ cuts. -/
theorem isBigMCutFeasible_of_isFortCutFeasible {M w : N → ℝ} {θ : ℝ}
    (hM : ∀ i, G.deprecCost i ≤ M i) (hfeas : G.IsFortCutFeasible w θ) :
    G.IsBigMCutFeasible M w θ := by
  have hfort := (G.isFortCutFeasible_iff w θ).mp hfeas
  have hwBin := ((G.mem_fortSet_iff).mp hfort.1).1
  refine (G.isBigMCutFeasible_iff M w θ).mpr ⟨hfort.1, fun x hx ↦ ?_⟩
  have hxBin := ((G.mem_interdictSet_iff).mp hx).1
  exact (G.bigMCutRHS_le_fortCutRHS hM (fun i ↦ (hxBin i).nonneg)
    (fun i ↦ (hwBin i).nonneg)).trans (hfort.2 x hx)

/-- LP-relaxation dominance: for any vector `w ∈ [0, 1]^N`, if `G.deprecCost ≤ M` coordinatewise
and `(w, θ)` satisfies all fortification cuts over `G.interdictSet`, then `(w, θ)` satisfies all
Big-$M$ cuts over `G.interdictSet`. -/
theorem fortCut_lpRelax_dominates_bigM {M w : N → ℝ} {θ : ℝ}
    (hM : ∀ i, G.deprecCost i ≤ M i) (hw : Optimization.IsUnitIntervalVec w)
    (hfort : ∀ x ∈ G.interdictSet, G.fortCutRHS x w ≤ θ) :
    ∀ x ∈ G.interdictSet, G.bigMCutRHS M x w ≤ θ := by
  intro x hx
  have hxBin := ((G.mem_interdictSet_iff).mp hx).1
  exact (G.bigMCutRHS_le_fortCutRHS hM (fun i ↦ (hxBin i).nonneg)
    (fun i ↦ (hw i).1)).trans (hfort x hx)

/-- Strict LP-relaxation tightening: if `G.deprecCost ≤ M` everywhere, `G.deprecCost i₀ < M i₀`,
`x ∈ G.interdictSet` has `x i₀ = 1`, and `w ∈ [0, 1]^N` has `0 < w i₀`, then the fortification cut
strictly dominates the Big-$M$ cut (`G.bigMCutRHS M x w < G.fortCutRHS x w`). -/
theorem bigMCutRHS_lt_fortCutRHS_of_lt {M x w : N → ℝ} (hM : ∀ i, G.deprecCost i ≤ M i)
    (hx : x ∈ G.interdictSet) (hw : Optimization.IsUnitIntervalVec w) {i₀ : N}
    (hxi : x i₀ = 1) (hwi : 0 < w i₀) (hstrict : G.deprecCost i₀ < M i₀) :
    G.bigMCutRHS M x w < G.fortCutRHS x w := by
  have hxBin := ((G.mem_interdictSet_iff).mp hx).1
  simp only [bigMCutRHS_apply, fortCutRHS_apply]
  refine sub_lt_sub_left (Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩) _
  · intro i _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM i) (hxBin i).nonneg) (hw i).1
  · rw [hxi, mul_one, mul_one]
    exact mul_lt_mul_of_pos_right hstrict hwi

end FortificationCutTheorem

/-! ### Intended-domain witness verification -/

section Witness

/-- On `twoAssetKnapsackGame`, the fortification-cut single-level reformulation achieves the
exact three-level optimal value `-3`. -/
theorem twoAssetKnapsackGame_fortCutReformOptVal :
    twoAssetKnapsackGame.fortCutReformOptVal = -3 := by
  have hspec := twoAssetKnapsackGame_spec
  have hg := hspec.2.1
  have hd := hspec.2.2.1
  have hBi := hspec.2.2.2.2.2.1
  have hYne := hspec.2.2.2.2.2.2.2.1
  have hYbin := hspec.2.2.2.2.2.2.2.2.1
  have hopt := hspec.2.2.2.2.2.2.2.2.2.2.1
  rw [← twoAssetKnapsackGame.optVal_eq_fortCutReformOptVal hBi hg hd hYbin hYne, hopt]

/-- Explicit witness check on `twoAssetKnapsackGame`:
1. The optimal binary fortification `w₁ = ![0, 1]` and `θ = -3` are feasible for both the
   value-function and fortification-cut reformulations, and for Big-$M$ with `M = 5 = ∑ j, d_j`.
2. Both `twoAssetKnapsackGame.bigMReformOptVal (fun _ ↦ 5)` and
   `twoAssetKnapsackGame.fortCutReformOptVal` equal `-3`.
3. At the fractional LP point `wFrac = ![0, 1 / 4]` (`f ⬝ᵥ wFrac ≤ 1`), `(wFrac, -3)` satisfies
   every Big-$M$ cut (`M = 5`) while strictly violating the fortification cut at `x₁ = ![0, 1]`. -/
theorem twoAssetKnapsackGame_fortCut_witness :
    let w₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let wFrac : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1 / 4
    let M : Fin 2 → ℝ := fun _ ↦ 5
    twoAssetKnapsackGame.IsValueFuncFeasible w₁ (-3) ∧
    twoAssetKnapsackGame.IsFortCutFeasible w₁ (-3) ∧
    twoAssetKnapsackGame.IsBigMCutFeasible M w₁ (-3) ∧
    twoAssetKnapsackGame.bigMReformOptVal M = -3 ∧
    Optimization.IsUnitIntervalVec wFrac ∧
    twoAssetKnapsackGame.fortCost ⬝ᵥ wFrac ≤ twoAssetKnapsackGame.fortBudget ∧
    (∀ x ∈ twoAssetKnapsackGame.interdictSet, twoAssetKnapsackGame.bigMCutRHS M x wFrac ≤ -3) ∧
    (w₁ ∈ twoAssetKnapsackGame.interdictSet ∧ -3 < twoAssetKnapsackGame.fortCutRHS w₁ wFrac) := by
  intro w₁ wFrac M
  have hspec := twoAssetKnapsackGame_spec
  have hg := hspec.2.1
  have hd := hspec.2.2.1
  have hBi := hspec.2.2.2.2.2.1
  have hYne := hspec.2.2.2.2.2.2.2.1
  have hYbin := hspec.2.2.2.2.2.2.2.2.1
  have hopt := hspec.2.2.2.2.2.2.2.2.2.2.1
  have hw1_fort : w₁ ∈ twoAssetKnapsackGame.fortSet := by
    rw [mem_fortSet_iff, twoAssetKnapsackGame_fortCost, twoAssetKnapsackGame_fortBudget]
    refine ⟨fun i ↦ by fin_cases i <;> simp [w₁], ?_⟩
    simp [dotProduct, Fin.sum_univ_two, w₁]
  have hw1_interdict : w₁ ∈ twoAssetKnapsackGame.interdictSet := by
    rw [mem_interdictSet_iff, twoAssetKnapsackGame_interdictCost,
      twoAssetKnapsackGame_interdictBudget]
    refine ⟨fun i ↦ by fin_cases i <;> simp [w₁], ?_⟩
    simp [dotProduct, Fin.sum_univ_two, w₁]
  have hfortVal_w1 : twoAssetKnapsackGame.fortVal w₁ ≤ -3 := by
    refine twoAssetKnapsackGame.fortVal_le
      ⟨0, twoAssetKnapsackGame.zero_mem_interdictSetAt hBi
        (fun i ↦ by fin_cases i <;> simp [w₁])⟩ ?_
    intro x hx
    have hx' := (twoAssetKnapsackGame.mem_interdictSetAt_iff).mp hx
    have hxBin := ((twoAssetKnapsackGame.mem_interdictSet_iff).mp hx'.1).1
    have hx1 : x 1 = 0 := by
      have hle : x 1 ≤ 1 - w₁ 1 := hx'.2 1
      have h0 : 0 ≤ x 1 := (hxBin 1).nonneg
      have hw11 : w₁ 1 = 1 := by simp [w₁]
      linarith
    have hy_mem : w₁ ∈ twoAssetKnapsackGame.recourseSet := by
      rw [twoAssetKnapsackGame_recourseSet, Set.mem_ofPred_eq]
      exact ⟨fun i ↦ by fin_cases i <;> simp [w₁], by simp [w₁]⟩
    refine (twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin x hy_mem).trans ?_
    rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
    simp [dotProduct, Fin.sum_univ_two, hx1, w₁]
  have hvf : twoAssetKnapsackGame.IsValueFuncFeasible w₁ (-3) :=
    (twoAssetKnapsackGame.isValueFuncFeasible_iff w₁ (-3)).mpr ⟨hw1_fort, hfortVal_w1⟩
  have hfc : twoAssetKnapsackGame.IsFortCutFeasible w₁ (-3) :=
    (twoAssetKnapsackGame.isFortCutFeasible_iff_isValueFuncFeasible hBi hg hd hYbin hYne).mpr hvf
  have hM_ge : ∀ i : Fin 2, twoAssetKnapsackGame.deprecCost i ≤ M i := by
    intro i
    rw [twoAssetKnapsackGame_deprecCost]
    fin_cases i <;> norm_num [M]
  have hbc : twoAssetKnapsackGame.IsBigMCutFeasible M w₁ (-3) :=
    twoAssetKnapsackGame.isBigMCutFeasible_of_isFortCutFeasible hM_ge hfc
  have hM_sum : ∀ i : Fin 2, ∑ j, twoAssetKnapsackGame.deprecCost j ≤ M i := by
    intro i
    rw [twoAssetKnapsackGame_deprecCost]
    simp only [Fin.sum_univ_two, Fin.isValue, M]
    norm_num
  have hMsuff := twoAssetKnapsackGame.sum_deprecCost_sufficient_bigM hd hYbin hYne hM_sum
  have hM0 : ∀ i : Fin 2, 0 ≤ M i := fun _ ↦ by norm_num [M]
  have hbigM_opt : twoAssetKnapsackGame.bigMReformOptVal M = -3 := by
    rw [← twoAssetKnapsackGame.optVal_eq_bigMReformOptVal hBi hM0 hMsuff, hopt]
  have hwFrac_unit : Optimization.IsUnitIntervalVec wFrac := by
    intro i
    fin_cases i <;> norm_num [wFrac]
  have hwFrac_budget :
      twoAssetKnapsackGame.fortCost ⬝ᵥ wFrac ≤ twoAssetKnapsackGame.fortBudget := by
    rw [twoAssetKnapsackGame_fortCost, twoAssetKnapsackGame_fortBudget]
    simp only [dotProduct, Fin.sum_univ_two, wFrac]
    norm_num
  have hrec0 : (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) ∈
      twoAssetKnapsackGame.recourseSet := by
    rw [twoAssetKnapsackGame_recourseSet, Set.mem_ofPred_eq]
    exact ⟨fun i ↦ by fin_cases i <;> simp, by norm_num⟩
  have hrec1 : (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) ∈
      twoAssetKnapsackGame.recourseSet := by
    rw [twoAssetKnapsackGame_recourseSet, Set.mem_ofPred_eq]
    exact ⟨fun i ↦ by fin_cases i <;> simp, by norm_num⟩
  have hbigM_frac : ∀ x ∈ twoAssetKnapsackGame.interdictSet,
      twoAssetKnapsackGame.bigMCutRHS M x wFrac ≤ -3 := by
    intro x hx
    rw [mem_interdictSet_iff, twoAssetKnapsackGame_interdictCost,
      twoAssetKnapsackGame_interdictBudget] at hx
    have hxBin := hx.1
    have hdot : x 0 + x 1 ≤ 1 := by
      simpa [dotProduct, Fin.sum_univ_two] using hx.2
    rw [bigMCutRHS_apply]
    rcases Optimization.isBinary_iff (x 0) |>.mp (hxBin 0) with hx0 | hx0 <;>
      rcases Optimization.isBinary_iff (x 1) |>.mp (hxBin 1) with hx1 | hx1
    · have hval : twoAssetKnapsackGame.interdictVal x ≤ -3 := by
        refine (twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin x hrec0).trans ?_
        rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
        simp only [dotProduct, Fin.sum_univ_two, hx1]
        norm_num
      have hpen : ∑ i : Fin 2, M i * x i * wFrac i = 0 := by
        simp only [Fin.sum_univ_two, hx0, hx1, M]
        norm_num
      linarith
    · have hval : twoAssetKnapsackGame.interdictVal x ≤ -2 := by
        refine (twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin x hrec1).trans ?_
        rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
        simp only [dotProduct, Fin.sum_univ_two, hx0]
        norm_num
      have hpen : ∑ i : Fin 2, M i * x i * wFrac i = 5 / 4 := by
        simp only [Fin.sum_univ_two, hx0, hx1, wFrac, M]
        norm_num
      linarith
    · have hval : twoAssetKnapsackGame.interdictVal x ≤ -3 := by
        refine (twoAssetKnapsackGame.interdictVal_le_recourseObj hYbin x hrec0).trans ?_
        rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
        simp only [dotProduct, Fin.sum_univ_two, hx1]
        norm_num
      have hpen : ∑ i : Fin 2, M i * x i * wFrac i = 0 := by
        simp only [Fin.sum_univ_two, hx0, hx1, wFrac, M]
        norm_num
      linarith
    · exfalso; linarith
  have hviol : -3 < twoAssetKnapsackGame.fortCutRHS w₁ wFrac := by
    have hval_ge : -2 ≤ twoAssetKnapsackGame.interdictVal w₁ := by
      refine twoAssetKnapsackGame.le_interdictVal hYne w₁ fun y hy ↦ ?_
      rw [twoAssetKnapsackGame_recourseSet, Set.mem_ofPred_eq] at hy
      rw [recourseObj_apply, twoAssetKnapsackGame_recourseCost, twoAssetKnapsackGame_deprecCost]
      simp only [dotProduct, Fin.sum_univ_two, w₁]
      norm_num
      have hy0 := (hy.1 0).le_one
      linarith
    have hpen : ∑ i : Fin 2, twoAssetKnapsackGame.deprecCost i * w₁ i * wFrac i = 3 / 4 := by
      rw [twoAssetKnapsackGame_deprecCost]
      simp only [Fin.sum_univ_two, w₁, wFrac]
      norm_num
    rw [fortCutRHS_apply, hpen]
    linarith
  exact ⟨hvf, hfc, hbc, hbigM_opt, hwFrac_unit, hwFrac_budget, hbigM_frac, hw1_interdict, hviol⟩

end Witness

end FortificationGame

end Papers.arxiv_2111_13400
