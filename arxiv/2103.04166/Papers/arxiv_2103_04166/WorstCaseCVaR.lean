module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duy Anh Nguyen, "Workload Balancing Among
   Heathcare Workers Under Uncertain Service Time Using Distributionally Robust Optimization",
   arXiv:2103.04166 (v1), https://arxiv.org/abs/2103.04166. Original paper copyright (c) 2021
   Duy Anh Nguyen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2103_04166.Defs
public import Papers.arxiv_2103_04166.Duality

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

/-!
# Worst-Case CVaR Linear Reformulation, Minimax Equivalence, and Stability

This module formalizes the finite-dimensional linear programming reformulation of the worst-case
Conditional Value-at-Risk of a convex piecewise-affine loss over a polyhedral mean-support
ambiguity set, together with the minimax identity, chance-constraint guarantee, positive scaling,
and uniform Lipschitz stability under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `maxAffineLoss`, `le_maxAffineLoss`, `maxAffineLoss_le_iff`, `continuous_maxAffineLoss`,
  `worstCaseLinearCVaR`.
* `cvarLiftedVec`, `cvarLiftedConst`, `maxAffineLoss_cvarLifted_eq`,
  `cvarObj_maxAffineLoss_eq_integral`.
* `IsCVaRReforDualFeasible`, `optionEquivFinSucc`, `cvarReforLP_iff_isMomentDualFeasible`.
* `cvar_maxAffineLoss_le_momentDualObj_of_isCompact`,
  `exists_worstCaseLinearCVaR_primal_max_and_lp_min`,
  `exists_worstCaseLinearCVaR_primal_max_and_lp_min_of_strict`,
  `worstCaseLinearCVaR_eq_sInf_lp`, `worstCaseLinearCVaR_eq_sInf_lp_of_strict`,
  `worstCaseLinearCVaR_minimax_eq`, `worstCaseLinearCVaR_eq_wcCvar`.
* `bddAbove_cvar_maxAffineLoss_image`, `cvar_le_worstCaseLinearCVaR`,
  `prob_le_zero_ge_one_sub_of_worstCaseLinearCVaR_nonpos`, `worstCaseLinearCVaR_pos_smul`,
  `abs_worstCaseLinearCVaR_sub_le`.

## Source correspondence

* `Fair.tex` (`arXiv:2103.04166v1`):
  * Section 3 (``, ``): `maxAffineLoss`, `worstCaseLinearCVaR`,
    `cvarLiftedVec`, `cvarLiftedConst`, `maxAffineLoss_cvarLifted_eq`,
    `cvarObj_maxAffineLoss_eq_integral`, `prob_le_zero_ge_one_sub_of_worstCaseLinearCVaR_nonpos`.
  * Section 3 (``, ``): `IsCVaRReforDualFeasible`,
    `cvarReforLP_iff_isMomentDualFeasible`, `cvar_maxAffineLoss_le_momentDualObj_of_isCompact`,
    `exists_worstCaseLinearCVaR_primal_max_and_lp_min`, `worstCaseLinearCVaR_eq_sInf_lp`,
    `worstCaseLinearCVaR_eq_sInf_lp_of_strict`, `worstCaseLinearCVaR_minimax_eq`,
    `worstCaseLinearCVaR_eq_wcCvar`.
  * Section 3 (``, ``): `worstCaseLinearCVaR_pos_smul`,
    `abs_worstCaseLinearCVaR_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_04166

open MeasureTheory Set LinearProgramming
open scoped ENNReal BigOperators Matrix

/-! ### 1. Piecewise-Affine Loss, Worst-Case CVaR, and Lifting -/

section MaxAffineLoss

/-- Pointwise maximum of finitely many affine branches `ξ ↦ a k ⬝ᵥ ξ + b k`. -/
def maxAffineLoss {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    (a : κ → I → ℝ) (b : κ → ℝ) (ξ : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ a k ⬝ᵥ ξ + b k

/-- Definitional unfolding of `maxAffineLoss`. -/
theorem maxAffineLoss_def {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    (a : κ → I → ℝ) (b : κ → ℝ) (ξ : I → ℝ) :
    maxAffineLoss a b ξ =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ a k ⬝ᵥ ξ + b k := by
  rfl

/-- Simplification of `maxAffineLoss a b ξ` to a `Finset.univ.sup'`. -/
@[simp, grind =]
theorem maxAffineLoss_apply {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    (a : κ → I → ℝ) (b : κ → ℝ) (ξ : I → ℝ) :
    maxAffineLoss a b ξ =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ a k ⬝ᵥ ξ + b k := by
  rfl

/-- Every affine branch `a k ⬝ᵥ ξ + b k` is bounded above by `maxAffineLoss a b ξ`. -/
theorem le_maxAffineLoss {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    (a : κ → I → ℝ) (b : κ → ℝ) (ξ : I → ℝ) (k : κ) :
    a k ⬝ᵥ ξ + b k ≤ maxAffineLoss a b ξ := by
  rw [maxAffineLoss_apply]
  exact Finset.le_sup' (fun j ↦ a j ⬝ᵥ ξ + b j) (Finset.mem_univ k)

/-- `maxAffineLoss a b ξ ≤ β` holds if and only if every branch satisfies
`a k ⬝ᵥ ξ + b k ≤ β`. -/
@[grind =]
theorem maxAffineLoss_le_iff {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    {a : κ → I → ℝ} {b : κ → ℝ} {ξ : I → ℝ} {β : ℝ} :
    maxAffineLoss a b ξ ≤ β ↔ ∀ k : κ, a k ⬝ᵥ ξ + b k ≤ β := by
  rw [maxAffineLoss_apply, Finset.sup'_le_iff]
  exact ⟨fun h k ↦ h k (Finset.mem_univ k), fun h k _ ↦ h k⟩

private lemma exists_eq_maxAffineLoss {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    (a : κ → I → ℝ) (b : κ → ℝ) (ξ : I → ℝ) :
    ∃ k : κ, a k ⬝ᵥ ξ + b k = maxAffineLoss a b ξ := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun k ↦ a k ⬝ᵥ ξ + b k
  exact ⟨k, by rw [maxAffineLoss_apply, hk]⟩

private lemma continuous_finset_sup' {α κ : Type*} [TopologicalSpace α]
    (s : Finset κ) (hs : s.Nonempty) {f : κ → α → ℝ} (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous (fun x ↦ s.sup' hs fun k ↦ f k x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | cons a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp only [Finset.cons_empty, Finset.sup'_singleton]
      exact hf a (Finset.mem_singleton_self a)
    · have hEq : (fun x ↦ (Finset.cons a t hat).sup' hs fun k ↦ f k x) =
          fun x ↦ max (f a x) (t.sup' ht fun k ↦ f k x) := by
        ext x
        exact Finset.sup'_cons ht (f := fun k ↦ f k x)
      rw [hEq]
      exact (hf a (Finset.mem_cons_self a t)).max
        (ih ht fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

/-- Every `maxAffineLoss a b` is continuous on `I → ℝ`. -/
theorem continuous_maxAffineLoss {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    (a : κ → I → ℝ) (b : κ → ℝ) :
    Continuous (maxAffineLoss a b) := by
  have hEq : maxAffineLoss a b =
      fun ξ ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ a k ⬝ᵥ ξ + b k := by
    ext ξ
    exact maxAffineLoss_apply a b ξ
  rw [hEq]
  refine continuous_finset_sup' Finset.univ Finset.univ_nonempty fun k _ ↦ ?_
  change Continuous fun ξ : I → ℝ ↦ (∑ i : I, a k i * ξ i) + b k
  fun_prop

/-- Every `maxAffineLoss a b` is Borel-measurable on `I → ℝ`. -/
theorem measurable_maxAffineLoss {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    (a : κ → I → ℝ) (b : κ → ℝ) :
    Measurable (maxAffineLoss a b) :=
  (continuous_maxAffineLoss a b).measurable

/-- Worst-case Conditional Value-at-Risk of `maxAffineLoss a b` over the mean-support
ambiguity set `meanSupportAmbiguitySet Ξ μ`. -/
noncomputable def worstCaseLinearCVaR {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    (Ξ : Set (I → ℝ)) (μ : I → ℝ) (ε : ℝ) (a : κ → I → ℝ) (b : κ → ℝ) : ℝ :=
  sSup ((fun Q ↦ cvar Q ε (maxAffineLoss a b)) '' meanSupportAmbiguitySet Ξ μ)

/-- Definitional unfolding of `worstCaseLinearCVaR`. -/
theorem worstCaseLinearCVaR_def {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    (Ξ : Set (I → ℝ)) (μ : I → ℝ) (ε : ℝ) (a : κ → I → ℝ) (b : κ → ℝ) :
    worstCaseLinearCVaR Ξ μ ε a b =
      sSup ((fun Q ↦ cvar Q ε (maxAffineLoss a b)) '' meanSupportAmbiguitySet Ξ μ) := by
  rfl

/-- Simplification of `worstCaseLinearCVaR` to the `sSup` over `meanSupportAmbiguitySet`. -/
@[simp, grind =]
theorem worstCaseLinearCVaR_apply {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    (Ξ : Set (I → ℝ)) (μ : I → ℝ) (ε : ℝ) (a : κ → I → ℝ) (b : κ → ℝ) :
    worstCaseLinearCVaR Ξ μ ε a b =
      sSup ((fun Q ↦ cvar Q ε (maxAffineLoss a b)) '' meanSupportAmbiguitySet Ξ μ) := by
  rfl

end MaxAffineLoss

section CVaRLifting

/-- Linear coefficients of the `(Option κ)`-indexed piecewise-affine integrand representing the
Rockafellar–Uryasev excess-loss objective: `0` at `none` and `ε⁻¹ • a k` at `some k`. -/
noncomputable def cvarLiftedVec {I κ : Type*} (ε : ℝ) (a : κ → I → ℝ) (o : Option κ) : I → ℝ :=
  Option.elim o 0 fun k ↦ ε⁻¹ • a k

/-- Definitional unfolding of `cvarLiftedVec`. -/
theorem cvarLiftedVec_def {I κ : Type*} (ε : ℝ) (a : κ → I → ℝ) (o : Option κ) :
    cvarLiftedVec ε a o = Option.elim o 0 (fun k ↦ ε⁻¹ • a k) := by
  rfl

/-- Evaluation of `cvarLiftedVec` at `none`. -/
@[simp, grind =]
theorem cvarLiftedVec_none {I κ : Type*} (ε : ℝ) (a : κ → I → ℝ) :
    cvarLiftedVec ε a none = 0 := by
  rfl

/-- Evaluation of `cvarLiftedVec` at `some k`. -/
@[simp, grind =]
theorem cvarLiftedVec_some {I κ : Type*} (ε : ℝ) (a : κ → I → ℝ) (k : κ) :
    cvarLiftedVec ε a (some k) = ε⁻¹ • a k := by
  rfl

/-- Constant offsets of the `(Option κ)`-indexed piecewise-affine integrand representing the
Rockafellar–Uryasev objective at threshold `τ`: `τ` at `none` and `ε⁻¹ * b k + (1 - ε⁻¹) * τ`
at `some k`. -/
noncomputable def cvarLiftedConst {κ : Type*} (ε : ℝ) (b : κ → ℝ) (τ : ℝ) (o : Option κ) : ℝ :=
  Option.elim o τ fun k ↦ ε⁻¹ * b k + (1 - ε⁻¹) * τ

/-- Definitional unfolding of `cvarLiftedConst`. -/
theorem cvarLiftedConst_def {κ : Type*} (ε : ℝ) (b : κ → ℝ) (τ : ℝ) (o : Option κ) :
    cvarLiftedConst ε b τ o = Option.elim o τ (fun k ↦ ε⁻¹ * b k + (1 - ε⁻¹) * τ) := by
  rfl

/-- Evaluation of `cvarLiftedConst` at `none`. -/
@[simp, grind =]
theorem cvarLiftedConst_none {κ : Type*} (ε : ℝ) (b : κ → ℝ) (τ : ℝ) :
    cvarLiftedConst ε b τ none = τ := by
  rfl

/-- Evaluation of `cvarLiftedConst` at `some k`. -/
@[simp, grind =]
theorem cvarLiftedConst_some {κ : Type*} (ε : ℝ) (b : κ → ℝ) (τ : ℝ) (k : κ) :
    cvarLiftedConst ε b τ (some k) = ε⁻¹ * b k + (1 - ε⁻¹) * τ := by
  rfl

/-- Pointwise excess-loss identity for `0 < ε`: the lifted `Option κ` piecewise-affine function
equals `τ + ε⁻¹ * max 0 (maxAffineLoss a b ξ - τ)` at every `ξ`. -/
theorem maxAffineLoss_cvarLifted_eq {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    {ε : ℝ} (hε : 0 < ε) (a : κ → I → ℝ) (b : κ → ℝ) (τ : ℝ) (ξ : I → ℝ) :
    maxAffineLoss (cvarLiftedVec ε a) (cvarLiftedConst ε b τ) ξ =
      τ + ε⁻¹ * max 0 (maxAffineLoss a b ξ - τ) := by
  refine le_antisymm ?_ ?_
  · refine maxAffineLoss_le_iff.mpr fun o ↦ ?_
    rcases o with _ | k
    · simp only [cvarLiftedVec_none, cvarLiftedConst_none, zero_dotProduct, zero_add]
      have hpos : 0 ≤ ε⁻¹ * max 0 (maxAffineLoss a b ξ - τ) :=
        mul_nonneg (inv_nonneg.mpr hε.le) (le_max_left _ _)
      linarith
    · simp only [cvarLiftedVec_some, cvarLiftedConst_some, smul_dotProduct, smul_eq_mul]
      have hk : a k ⬝ᵥ ξ + b k ≤ maxAffineLoss a b ξ := le_maxAffineLoss a b ξ k
      have hmax : maxAffineLoss a b ξ - τ ≤ max 0 (maxAffineLoss a b ξ - τ) := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_left
        ((sub_le_sub_right hk τ).trans hmax) (inv_nonneg.mpr hε.le)
      have heq : ε⁻¹ * (a k ⬝ᵥ ξ) + (ε⁻¹ * b k + (1 - ε⁻¹) * τ) =
          τ + ε⁻¹ * (a k ⬝ᵥ ξ + b k - τ) := by ring
      linarith
  · rcases le_or_gt (maxAffineLoss a b ξ) τ with hle | hlt
    · have h0 : max 0 (maxAffineLoss a b ξ - τ) = 0 := max_eq_left (sub_nonpos.mpr hle)
      rw [h0, mul_zero, add_zero]
      simpa using le_maxAffineLoss (cvarLiftedVec ε a) (cvarLiftedConst ε b τ) ξ none
    · obtain ⟨k, hk⟩ := exists_eq_maxAffineLoss a b ξ
      have h0 : max 0 (maxAffineLoss a b ξ - τ) = maxAffineLoss a b ξ - τ :=
        max_eq_right (sub_pos.mpr hlt).le
      rw [h0, ← hk]
      have hbranch := le_maxAffineLoss (cvarLiftedVec ε a) (cvarLiftedConst ε b τ) ξ (some k)
      simp only [cvarLiftedVec_some, cvarLiftedConst_some, smul_dotProduct,
        smul_eq_mul] at hbranch
      have heq : τ + ε⁻¹ * (a k ⬝ᵥ ξ + b k - τ) =
          ε⁻¹ * (a k ⬝ᵥ ξ) + (ε⁻¹ * b k + (1 - ε⁻¹) * τ) := by ring
      linarith

/-- On a compact support `Ξ`, the Rockafellar–Uryasev objective
`cvarObj Q ε (maxAffineLoss a b) τ` equals the expectation under `Q` of the lifted `Option κ`
piecewise-affine loss. -/
theorem cvarObj_maxAffineLoss_eq_integral {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    {Ξ : Set (I → ℝ)} {μ : I → ℝ} {Q : Measure (I → ℝ)}
    (hΞ : IsCompact Ξ) (hQ : Q ∈ meanSupportAmbiguitySet Ξ μ)
    {ε : ℝ} (hε : 0 < ε) (a : κ → I → ℝ) (b : κ → ℝ) (τ : ℝ) :
    cvarObj Q ε (maxAffineLoss a b) τ =
      ∫ ξ, maxAffineLoss (cvarLiftedVec ε a) (cvarLiftedConst ε b τ) ξ ∂Q := by
  have hprob : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanSupportAmbiguitySet hQ
  have hint : Integrable (maxAffineLoss a b) Q :=
    integrable_of_continuous_of_mem_meanSupportAmbiguitySet_of_isCompact hΞ hQ
      (continuous_maxAffineLoss a b)
  have hmax_int : Integrable (fun ξ ↦ max 0 (maxAffineLoss a b ξ - τ)) Q :=
    (integrable_zero _ _ Q).sup (hint.sub (integrable_const τ))
  have hcongr : (fun ξ ↦ maxAffineLoss (cvarLiftedVec ε a) (cvarLiftedConst ε b τ) ξ) =
      fun ξ ↦ τ + ε⁻¹ * max 0 (maxAffineLoss a b ξ - τ) :=
    funext (maxAffineLoss_cvarLifted_eq hε a b τ)
  rw [hcongr, integral_add (integrable_const τ) (hmax_int.const_mul ε⁻¹), integral_const,
    integral_const_mul, cvarObj_apply]
  simp

end CVaRLifting

/-! ### 2. CVaR Reformulation LP Feasibility and Bridge to Moment Duality -/

section CVaRReforFeasible

/-- Feasibility predicate for the finite-dimensional linear program reformulating the worst-case
CVaR of `maxAffineLoss a b` over `Matrix.matrixPolyhedron G h`. -/
def IsCVaRReforDualFeasible {I M κ : Type*} [Fintype M]
    (G : Matrix M I ℝ) (h : M → ℝ) (ε : ℝ) (a : κ → I → ℝ) (b : κ → ℝ)
    (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ) (η : κ → M → ℝ) : Prop :=
  (∀ m, 0 ≤ η₀ m) ∧
    (∀ k m, 0 ≤ η k m) ∧
    (∀ k, b k - (1 - ε) * τ ≤ ε * (γ - h ⬝ᵥ η k)) ∧
    (∀ k, ε • (Gᵀ *ᵥ η k + lam) = a k) ∧
    τ ≤ γ - h ⬝ᵥ η₀ ∧
    Gᵀ *ᵥ η₀ + lam = 0

/-- Definitional unfolding of `IsCVaRReforDualFeasible`. -/
theorem isCVaRReforDualFeasible_def {I M κ : Type*} [Fintype M]
    (G : Matrix M I ℝ) (h : M → ℝ) (ε : ℝ) (a : κ → I → ℝ) (b : κ → ℝ)
    (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ) (η : κ → M → ℝ) :
    IsCVaRReforDualFeasible G h ε a b γ τ lam η₀ η =
      ((∀ m, 0 ≤ η₀ m) ∧
        (∀ k m, 0 ≤ η k m) ∧
        (∀ k, b k - (1 - ε) * τ ≤ ε * (γ - h ⬝ᵥ η k)) ∧
        (∀ k, ε • (Gᵀ *ᵥ η k + lam) = a k) ∧
        τ ≤ γ - h ⬝ᵥ η₀ ∧
        Gᵀ *ᵥ η₀ + lam = 0) := by
  rfl

/-- Logical equivalence expanding `IsCVaRReforDualFeasible`. -/
@[simp, grind =]
theorem isCVaRReforDualFeasible_iff {I M κ : Type*} [Fintype M]
    {G : Matrix M I ℝ} {h : M → ℝ} {ε : ℝ} {a : κ → I → ℝ} {b : κ → ℝ}
    {γ τ : ℝ} {lam : I → ℝ} {η₀ : M → ℝ} {η : κ → M → ℝ} :
    IsCVaRReforDualFeasible G h ε a b γ τ lam η₀ η ↔
      (∀ m, 0 ≤ η₀ m) ∧
        (∀ k m, 0 ≤ η k m) ∧
        (∀ k, b k - (1 - ε) * τ ≤ ε * (γ - h ⬝ᵥ η k)) ∧
        (∀ k, ε • (Gᵀ *ᵥ η k + lam) = a k) ∧
        τ ≤ γ - h ⬝ᵥ η₀ ∧
        Gᵀ *ᵥ η₀ + lam = 0 := by
  exact Iff.rfl

/-- Canonical equivalence between `Option κ` and `Fin (Fintype.card κ + 1)` sending `none` to `0`
and `some k` to `(Fintype.equivFin κ k).succ`. -/
noncomputable def optionEquivFinSucc (κ : Type*) [Fintype κ] :
    Option κ ≃ Fin (Fintype.card κ + 1) where
  toFun
    | none => 0
    | some k => (Fintype.equivFin κ k).succ
  invFun := Fin.cases none (fun j ↦ some ((Fintype.equivFin κ).symm j))
  left_inv
    | none => rfl
    | some k => by simp
  right_inv i := by
    induction i using Fin.cases with
    | zero => simp
    | succ j => simp

/-- `optionEquivFinSucc` sends `none` to `0`. -/
@[simp]
theorem optionEquivFinSucc_none (κ : Type*) [Fintype κ] :
    optionEquivFinSucc κ none = 0 := by
  rfl

/-- `optionEquivFinSucc` sends `some k` to `(Fintype.equivFin κ k).succ`. -/
@[simp]
theorem optionEquivFinSucc_some (κ : Type*) [Fintype κ] (k : κ) :
    optionEquivFinSucc κ (some k) = (Fintype.equivFin κ k).succ := by
  rfl

/-- `(optionEquivFinSucc κ).symm` sends `0` to `none`. -/
@[simp]
theorem optionEquivFinSucc_symm_zero (κ : Type*) [Fintype κ] :
    (optionEquivFinSucc κ).symm 0 = none := by
  rfl

/-- `(optionEquivFinSucc κ).symm` sends `j.succ` to `some ((Fintype.equivFin κ).symm j)`. -/
@[simp]
theorem optionEquivFinSucc_symm_succ (κ : Type*) [Fintype κ] (j : Fin (Fintype.card κ)) :
    (optionEquivFinSucc κ).symm j.succ = some ((Fintype.equivFin κ).symm j) := by
  simp [optionEquivFinSucc]

private lemma piecewiseAffineLoss_comp_optionEquivFinSucc {I κ : Type*} [Fintype I] [Fintype κ]
    [Nonempty κ] (c : Option κ → I → ℝ) (d : Option κ → ℝ) (ξ : I → ℝ) :
    piecewiseAffineLoss (c ∘ (optionEquivFinSucc κ).symm) (d ∘ (optionEquivFinSucc κ).symm) ξ =
      maxAffineLoss c d ξ := by
  refine le_antisymm ?_ ?_
  · rw [piecewiseAffineLoss_le_iff]
    intro idx
    exact le_maxAffineLoss c d ξ ((optionEquivFinSucc κ).symm idx)
  · rw [maxAffineLoss_le_iff]
    intro o
    have h := le_piecewiseAffineLoss (c ∘ (optionEquivFinSucc κ).symm)
      (d ∘ (optionEquivFinSucc κ).symm) ξ (optionEquivFinSucc κ o)
    simpa [Function.comp_apply] using h

/-- For `0 < ε`, CVaR reformulation dual feasibility is equivalent to `IsMomentDualFeasible` on
the lifted `Fin (Fintype.card κ + 1)` piecewise-affine system at fixed `τ`. -/
theorem cvarReforLP_iff_isMomentDualFeasible {I M κ : Type*} [Fintype M] [Fintype κ]
    {G : Matrix M I ℝ} {h : M → ℝ} {ε : ℝ} (hε : 0 < ε)
    {a : κ → I → ℝ} {b : κ → ℝ} {γ τ : ℝ} {lam : I → ℝ}
    {η₀ : M → ℝ} {η : κ → M → ℝ} :
    IsCVaRReforDualFeasible G h ε a b γ τ lam η₀ η ↔
      IsMomentDualFeasible G h
        (cvarLiftedVec ε a ∘ (optionEquivFinSucc κ).symm)
        (cvarLiftedConst ε b τ ∘ (optionEquivFinSucc κ).symm)
        γ lam
        ((fun o ↦ Option.elim o η₀ η) ∘ (optionEquivFinSucc κ).symm) := by
  let e := optionEquivFinSucc κ
  rw [isCVaRReforDualFeasible_iff, isMomentDualFeasible_iff]
  have hnonneg :
      ((∀ m, 0 ≤ η₀ m) ∧ (∀ k m, 0 ≤ η k m)) ↔
        ∀ idx : Fin (Fintype.card κ + 1), ∀ m,
          0 ≤ ((fun o ↦ Option.elim o η₀ η) ∘ e.symm) idx m := by
    refine ⟨fun ⟨h0, hk⟩ idx m ↦ ?_, fun H ↦ ⟨fun m ↦ ?_, fun k m ↦ ?_⟩⟩
    · rcases hidx : e.symm idx with _ | k
      · simp [hidx, h0 m]
      · simp [hidx, hk k m]
    · simpa [e] using H (e none) m
    · simpa [e] using H (e (some k)) m
  have hcons :
      ((∀ k, b k - (1 - ε) * τ ≤ ε * (γ - h ⬝ᵥ η k)) ∧
        (∀ k, ε • (Gᵀ *ᵥ η k + lam) = a k) ∧
        τ ≤ γ - h ⬝ᵥ η₀ ∧
        Gᵀ *ᵥ η₀ + lam = 0) ↔
      ∀ idx : Fin (Fintype.card κ + 1),
        h ⬝ᵥ ((fun o ↦ Option.elim o η₀ η) ∘ e.symm) idx ≤
            γ - (cvarLiftedConst ε b τ ∘ e.symm) idx ∧
          Gᵀ *ᵥ ((fun o ↦ Option.elim o η₀ η) ∘ e.symm) idx =
            (cvarLiftedVec ε a ∘ e.symm) idx - lam := by
    have hnone_ineq : h ⬝ᵥ η₀ ≤ γ - τ ↔ τ ≤ γ - h ⬝ᵥ η₀ := by
      constructor <;> intro h1 <;> linarith
    have hnone_eq : Gᵀ *ᵥ η₀ = 0 - lam ↔ Gᵀ *ᵥ η₀ + lam = 0 := by
      rw [eq_sub_iff_add_eq]
    have hsome_ineq : ∀ k,
        h ⬝ᵥ η k ≤ γ - (ε⁻¹ * b k + (1 - ε⁻¹) * τ) ↔
          b k - (1 - ε) * τ ≤ ε * (γ - h ⬝ᵥ η k) := by
      intro k
      constructor <;> intro h1
      · have hmul := mul_le_mul_of_nonneg_left h1 hε.le
        have hrhs : ε * (γ - (ε⁻¹ * b k + (1 - ε⁻¹) * τ)) =
            ε * γ - (b k - (1 - ε) * τ) := by
          calc
            ε * (γ - (ε⁻¹ * b k + (1 - ε⁻¹) * τ))
                = ε * γ - (ε * ε⁻¹) * b k - (ε - ε * ε⁻¹) * τ := by ring
            _ = ε * γ - 1 * b k - (ε - 1) * τ := by rw [mul_inv_cancel₀ hε.ne']
            _ = ε * γ - (b k - (1 - ε) * τ) := by ring
        linarith
      · have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
        have hlhs : ε⁻¹ * (b k - (1 - ε) * τ) = ε⁻¹ * b k + (1 - ε⁻¹) * τ := by
          calc
            ε⁻¹ * (b k - (1 - ε) * τ)
                = ε⁻¹ * b k + (ε⁻¹ * ε - ε⁻¹) * τ := by ring
            _ = ε⁻¹ * b k + (1 - ε⁻¹) * τ := by rw [inv_mul_cancel₀ hε.ne']
        have hrhs : ε⁻¹ * (ε * (γ - h ⬝ᵥ η k)) = γ - h ⬝ᵥ η k := by
          rw [inv_mul_cancel_left₀ hε.ne']
        linarith
    have hsome_eq : ∀ k, Gᵀ *ᵥ η k = ε⁻¹ • a k - lam ↔ ε • (Gᵀ *ᵥ η k + lam) = a k := by
      intro k
      rw [eq_sub_iff_add_eq]
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
      · rw [h1, ← mul_smul, mul_inv_cancel₀ hε.ne', one_smul]
      · rw [← h1, ← mul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    refine ⟨fun ⟨hb, ha, hτ, h0⟩ idx ↦ ?_, fun H ↦ ?_⟩
    · rcases hidx : e.symm idx with _ | k
      · simp only [Function.comp_apply, hidx, Option.elim_none, cvarLiftedConst_none,
          cvarLiftedVec_none]
        exact ⟨hnone_ineq.mpr hτ, hnone_eq.mpr h0⟩
      · simp only [Function.comp_apply, hidx, Option.elim_some, cvarLiftedConst_some,
          cvarLiftedVec_some]
        exact ⟨(hsome_ineq k).mpr (hb k), (hsome_eq k).mpr (ha k)⟩
    · have H0 := H (e none)
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Option.elim_none,
        cvarLiftedConst_none, cvarLiftedVec_none, e] at H0
      refine ⟨fun k ↦ ?_, fun k ↦ ?_, hnone_ineq.mp H0.1, hnone_eq.mp H0.2⟩
      · have Hk := H (e (some k))
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Option.elim_some,
          cvarLiftedConst_some, cvarLiftedVec_some, e] at Hk
        exact (hsome_ineq k).mp Hk.1
      · have Hk := H (e (some k))
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Option.elim_some,
          cvarLiftedConst_some, cvarLiftedVec_some, e] at Hk
        exact (hsome_eq k).mp Hk.2
  tauto

end CVaRReforFeasible

/-! ### 3. Weak Duality, Strong Duality, and Minimax Equivalence -/

section CVaRDuality

variable {I M κ : Type*} [Fintype I] [Fintype M] [Fintype κ]

/-- **Weak CVaR moment duality**: over a compact polyhedron `Matrix.matrixPolyhedron G h`, any
measure `Q ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ` and any feasible tuple
`(γ, τ, lam, η₀, η)` satisfy `cvar Q ε (maxAffineLoss a b) ≤ momentDualObj μ γ lam`. -/
theorem cvar_maxAffineLoss_le_momentDualObj_of_isCompact [Nonempty κ]
    {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    {Q : Measure (I → ℝ)} (hQ : Q ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ)
    (hε : ε ∈ Set.Ioo 0 1)
    {a : κ → I → ℝ} {b : κ → ℝ} {γ τ : ℝ} {lam : I → ℝ}
    {η₀ : M → ℝ} {η : κ → M → ℝ}
    (hdual : IsCVaRReforDualFeasible G h ε a b γ τ lam η₀ η) :
    cvar Q ε (maxAffineLoss a b) ≤ momentDualObj μ γ lam := by
  have hprob : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanSupportAmbiguitySet hQ
  have hint : Integrable (maxAffineLoss a b) Q :=
    integrable_of_continuous_of_mem_meanSupportAmbiguitySet_of_isCompact hΞ hQ
      (continuous_maxAffineLoss a b)
  have hle_obj : cvar Q ε (maxAffineLoss a b) ≤ cvarObj Q ε (maxAffineLoss a b) τ :=
    cvar_le_cvarObj hε hint τ
  rw [cvarObj_maxAffineLoss_eq_integral hΞ hQ hε.1 a b τ] at hle_obj
  simp_rw [← piecewiseAffineLoss_comp_optionEquivFinSucc] at hle_obj
  have hmom := (cvarReforLP_iff_isMomentDualFeasible hε.1).mp hdual
  have hweak := expected_piecewiseAffineLoss_le_momentDualObj_of_isCompact hΞ hQ hmom
  exact hle_obj.trans (by simpa [Function.comp_def] using hweak)

private abbrev CVaRReforVar (I M κ : Type*) : Type _ :=
  Unit ⊕ Unit ⊕ I ⊕ (Option κ × M)

private abbrev CVaRReforRow (I M κ : Type*) : Type _ :=
  (Option κ × M) ⊕ Option κ ⊕ (Option κ × I) ⊕ (Option κ × I)

private def optScale (ε : ℝ) : Option κ → ℝ
  | none => 1
  | some _ => ε

private def tauCoeff (ε : ℝ) : Option κ → ℝ
  | none => -1
  | some _ => 1 - ε

private def packCVaRRefor (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ) (η : κ → M → ℝ) :
    CVaRReforVar I M κ → ℝ
  | Sum.inl () => γ
  | Sum.inr (Sum.inl ()) => τ
  | Sum.inr (Sum.inr (Sum.inl i)) => lam i
  | Sum.inr (Sum.inr (Sum.inr (o, m))) => Option.elim o η₀ η m

private def cvarReforCost (μ : I → ℝ) : CVaRReforVar I M κ → ℝ
  | Sum.inl () => 1
  | Sum.inr (Sum.inl ()) => 0
  | Sum.inr (Sum.inr (Sum.inl i)) => μ i
  | Sum.inr (Sum.inr (Sum.inr _)) => 0

private def cvarReforRHS (a : κ → I → ℝ) (b : κ → ℝ) : CVaRReforRow I M κ → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl none) => 0
  | Sum.inr (Sum.inl (some k)) => b k
  | Sum.inr (Sum.inr (Sum.inl (none, _))) => 0
  | Sum.inr (Sum.inr (Sum.inl (some k, i))) => a k i
  | Sum.inr (Sum.inr (Sum.inr (none, _))) => 0
  | Sum.inr (Sum.inr (Sum.inr (some k, i))) => -a k i

private noncomputable def cvarReforMatrix (G : Matrix M I ℝ) (h : M → ℝ) (ε : ℝ) :
    Matrix (CVaRReforRow I M κ) (CVaRReforVar I M κ) ℝ :=
  Matrix.of fun r j ↦ by
    classical
    exact match r, j with
    | Sum.inl om, Sum.inr (Sum.inr (Sum.inr om')) => if om' = om then 1 else 0
    | Sum.inl _, _ => 0
    | Sum.inr (Sum.inl o), Sum.inl () => optScale ε o
    | Sum.inr (Sum.inl o), Sum.inr (Sum.inl ()) => tauCoeff ε o
    | Sum.inr (Sum.inl o), Sum.inr (Sum.inr (Sum.inr om')) =>
        if om'.1 = o then -(optScale ε o * h om'.2) else 0
    | Sum.inr (Sum.inl _), _ => 0
    | Sum.inr (Sum.inr (Sum.inl oi)), Sum.inr (Sum.inr (Sum.inl i')) =>
        if i' = oi.2 then optScale ε oi.1 else 0
    | Sum.inr (Sum.inr (Sum.inl oi)), Sum.inr (Sum.inr (Sum.inr om')) =>
        if om'.1 = oi.1 then optScale ε oi.1 * G om'.2 oi.2 else 0
    | Sum.inr (Sum.inr (Sum.inl _)), _ => 0
    | Sum.inr (Sum.inr (Sum.inr oi)), Sum.inr (Sum.inr (Sum.inl i')) =>
        if i' = oi.2 then -(optScale ε oi.1) else 0
    | Sum.inr (Sum.inr (Sum.inr oi)), Sum.inr (Sum.inr (Sum.inr om')) =>
        if om'.1 = oi.1 then -(optScale ε oi.1 * G om'.2 oi.2) else 0
    | Sum.inr (Sum.inr (Sum.inr _)), _ => 0

private lemma cvarReforCost_dotProduct (μ : I → ℝ) (u : CVaRReforVar I M κ → ℝ) :
    cvarReforCost (κ := κ) (M := M) μ ⬝ᵥ u =
      momentDualObj μ (u (Sum.inl ())) (fun i ↦ u (Sum.inr (Sum.inr (Sum.inl i)))) := by
  rw [momentDualObj_def]
  simp [dotProduct, cvarReforCost, Fintype.sum_sum_type]

private lemma cvarReforMatrix_mulVec_inl (G : Matrix M I ℝ) (h : M → ℝ) (ε : ℝ)
    (u : CVaRReforVar I M κ → ℝ) (om : Option κ × M) :
    (cvarReforMatrix G h ε *ᵥ u) (Sum.inl om) = u (Sum.inr (Sum.inr (Sum.inr om))) := by
  classical
  simp [Matrix.mulVec, dotProduct, cvarReforMatrix, Fintype.sum_sum_type]

private lemma cvarReforMatrix_mulVec_inr_inl (G : Matrix M I ℝ) (h : M → ℝ) (ε : ℝ)
    (u : CVaRReforVar I M κ → ℝ) (o : Option κ) :
    (cvarReforMatrix G h ε *ᵥ u) (Sum.inr (Sum.inl o)) =
      optScale ε o * u (Sum.inl ()) + tauCoeff ε o * u (Sum.inr (Sum.inl ())) -
        optScale ε o * (h ⬝ᵥ fun m ↦ u (Sum.inr (Sum.inr (Sum.inr (o, m))))) := by
  classical
  simp only [Matrix.mulVec, dotProduct, cvarReforMatrix, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, PUnit.default_eq_unit, zero_mul, Finset.sum_const_zero,
    ite_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_mul,
    Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, sub_eq_add_neg]
  ring

private lemma cvarReforMatrix_mulVec_pos (G : Matrix M I ℝ) (h : M → ℝ) (ε : ℝ)
    (u : CVaRReforVar I M κ → ℝ) (oi : Option κ × I) :
    (cvarReforMatrix G h ε *ᵥ u) (Sum.inr (Sum.inr (Sum.inl oi))) =
      optScale ε oi.1 * (u (Sum.inr (Sum.inr (Sum.inl oi.2))) +
        (Gᵀ *ᵥ fun m ↦ u (Sum.inr (Sum.inr (Sum.inr (oi.1, m))))) oi.2) := by
  classical
  simp [Matrix.mulVec, dotProduct, cvarReforMatrix, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ite_mul, Finset.sum_ite_irrel, mul_assoc, ← Finset.mul_sum, mul_add]

private lemma cvarReforMatrix_mulVec_neg (G : Matrix M I ℝ) (h : M → ℝ) (ε : ℝ)
    (u : CVaRReforVar I M κ → ℝ) (oi : Option κ × I) :
    (cvarReforMatrix G h ε *ᵥ u) (Sum.inr (Sum.inr (Sum.inr oi))) =
      -(optScale ε oi.1) * (u (Sum.inr (Sum.inr (Sum.inl oi.2))) +
        (Gᵀ *ᵥ fun m ↦ u (Sum.inr (Sum.inr (Sum.inr (oi.1, m))))) oi.2) := by
  classical
  simp [Matrix.mulVec, dotProduct, cvarReforMatrix, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ite_mul, Finset.sum_ite_irrel, mul_assoc, ← Finset.mul_sum, mul_add, neg_mul]

private lemma isUnrestrictedIneqPrimalFeasible_cvarReforMatrix_iff
    {G : Matrix M I ℝ} {h : M → ℝ} {ε : ℝ} {a : κ → I → ℝ} {b : κ → ℝ}
    {u : CVaRReforVar I M κ → ℝ} :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (cvarReforMatrix G h ε) (cvarReforRHS a b) u ↔
      IsCVaRReforDualFeasible G h ε a b
        (u (Sum.inl ()))
        (u (Sum.inr (Sum.inl ())))
        (fun i ↦ u (Sum.inr (Sum.inr (Sum.inl i))))
        (fun m ↦ u (Sum.inr (Sum.inr (Sum.inr (none, m)))))
        (fun k m ↦ u (Sum.inr (Sum.inr (Sum.inr (some k, m))))) := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, isCVaRReforDualFeasible_iff]
  refine ⟨fun hu ↦ ⟨fun m ↦ ?_, fun k m ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩,
    fun ⟨hη0, hηk, hb, ha, hτ, h0⟩ r ↦ ?_⟩
  · simpa [cvarReforRHS, cvarReforMatrix_mulVec_inl] using hu (Sum.inl (none, m))
  · simpa [cvarReforRHS, cvarReforMatrix_mulVec_inl] using hu (Sum.inl (some k, m))
  · have hrow := hu (Sum.inr (Sum.inl (some k)))
    rw [cvarReforRHS, cvarReforMatrix_mulVec_inr_inl, optScale, tauCoeff] at hrow
    linarith
  · ext i
    have hpos := hu (Sum.inr (Sum.inr (Sum.inl (some k, i))))
    have hneg := hu (Sum.inr (Sum.inr (Sum.inr (some k, i))))
    rw [cvarReforRHS, cvarReforMatrix_mulVec_pos, optScale] at hpos
    rw [cvarReforRHS, cvarReforMatrix_mulVec_neg, optScale] at hneg
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    linarith
  · have hrow := hu (Sum.inr (Sum.inl none))
    rw [cvarReforRHS, cvarReforMatrix_mulVec_inr_inl, optScale, tauCoeff] at hrow
    linarith
  · ext i
    have hpos := hu (Sum.inr (Sum.inr (Sum.inl (none, i))))
    have hneg := hu (Sum.inr (Sum.inr (Sum.inr (none, i))))
    rw [cvarReforRHS, cvarReforMatrix_mulVec_pos, optScale, one_mul] at hpos
    rw [cvarReforRHS, cvarReforMatrix_mulVec_neg, optScale, neg_one_mul] at hneg
    simp only [Pi.add_apply, Pi.zero_apply]
    linarith
  · rcases r with ⟨o, m⟩ | o | ⟨o, i⟩ | ⟨o, i⟩
    · rcases o with _ | k
      · simpa [cvarReforRHS, cvarReforMatrix_mulVec_inl] using hη0 m
      · simpa [cvarReforRHS, cvarReforMatrix_mulVec_inl] using hηk k m
    · rcases o with _ | k
      · rw [cvarReforRHS, cvarReforMatrix_mulVec_inr_inl, optScale, tauCoeff]
        linarith
      · rw [cvarReforRHS, cvarReforMatrix_mulVec_inr_inl, optScale, tauCoeff]
        linarith [hb k]
    · rcases o with _ | k
      · rw [cvarReforRHS, cvarReforMatrix_mulVec_pos, optScale, one_mul]
        have heq := congrFun h0 i
        simp only [Pi.add_apply, Pi.zero_apply] at heq
        linarith
      · rw [cvarReforRHS, cvarReforMatrix_mulVec_pos, optScale]
        have heq := congrFun (ha k) i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at heq
        linarith
    · rcases o with _ | k
      · rw [cvarReforRHS, cvarReforMatrix_mulVec_neg, optScale, neg_one_mul]
        have heq := congrFun h0 i
        simp only [Pi.add_apply, Pi.zero_apply] at heq
        linarith
      · rw [cvarReforRHS, cvarReforMatrix_mulVec_neg, optScale]
        have heq := congrFun (ha k) i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at heq
        linarith

private lemma cvarReforMatrix_transpose_mulVec_gamma (G : Matrix M I ℝ) (h : M → ℝ) (ε : ℝ)
    (y : CVaRReforRow I M κ → ℝ) :
    ((cvarReforMatrix G h ε)ᵀ *ᵥ y) (Sum.inl ()) =
      ∑ o : Option κ, optScale ε o * y (Sum.inr (Sum.inl o)) := by
  classical
  simp [Matrix.mulVec, dotProduct, cvarReforMatrix, Fintype.sum_sum_type]

private lemma cvarReforMatrix_transpose_mulVec_tau (G : Matrix M I ℝ) (h : M → ℝ) (ε : ℝ)
    (y : CVaRReforRow I M κ → ℝ) :
    ((cvarReforMatrix G h ε)ᵀ *ᵥ y) (Sum.inr (Sum.inl ())) =
      ∑ o : Option κ, tauCoeff ε o * y (Sum.inr (Sum.inl o)) := by
  classical
  simp [Matrix.mulVec, dotProduct, cvarReforMatrix, Fintype.sum_sum_type]

private lemma cvarReforMatrix_transpose_mulVec_lam (G : Matrix M I ℝ) (h : M → ℝ) (ε : ℝ)
    (y : CVaRReforRow I M κ → ℝ) (i : I) :
    ((cvarReforMatrix G h ε)ᵀ *ᵥ y) (Sum.inr (Sum.inr (Sum.inl i))) =
      ∑ o : Option κ, optScale ε o *
        (y (Sum.inr (Sum.inr (Sum.inl (o, i)))) -
          y (Sum.inr (Sum.inr (Sum.inr (o, i))))) := by
  classical
  simp only [Matrix.mulVec, dotProduct, cvarReforMatrix, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [zero_mul, Finset.sum_const_zero, zero_add, ite_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, neg_mul, Finset.sum_neg_distrib, Fintype.sum_option,
    mul_add, mul_neg, Finset.sum_add_distrib, sub_eq_add_neg]

private lemma cvarReforMatrix_transpose_mulVec_eta (G : Matrix M I ℝ) (h : M → ℝ) (ε : ℝ)
    (y : CVaRReforRow I M κ → ℝ) (o : Option κ) (m : M) :
    ((cvarReforMatrix G h ε)ᵀ *ᵥ y) (Sum.inr (Sum.inr (Sum.inr (o, m)))) =
      y (Sum.inl (o, m)) - optScale ε o * h m * y (Sum.inr (Sum.inl o)) +
        optScale ε o * (G *ᵥ fun i ↦
          y (Sum.inr (Sum.inr (Sum.inl (o, i)))) -
            y (Sum.inr (Sum.inr (Sum.inr (o, i))))) m := by
  classical
  have hsum1 : (∑ x : Option κ, ∑ x_1 : M,
      if (o, m) = (x, x_1) then y (Sum.inl (x, x_1)) else 0) = y (Sum.inl (o, m)) := by
    rw [← Fintype.sum_prod_type', Finset.sum_ite_eq Finset.univ (o, m)]
    simp
  simp only [Matrix.mulVec, dotProduct, cvarReforMatrix, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, hsum1, neg_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, mul_sub,
    Finset.sum_sub_distrib]
  ring

private lemma cvarReforRHS_dotProduct (a : κ → I → ℝ) (b : κ → ℝ)
    (y : CVaRReforRow I M κ → ℝ) :
    cvarReforRHS a b ⬝ᵥ y =
      ∑ k : κ,
        (b k * y (Sum.inr (Sum.inl (some k))) +
          a k ⬝ᵥ fun i ↦
            y (Sum.inr (Sum.inr (Sum.inl (some k, i)))) -
              y (Sum.inr (Sum.inr (Sum.inr (some k, i))))) := by
  simp only [dotProduct, cvarReforRHS, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_option, zero_mul, Finset.sum_const_zero, zero_add, neg_mul,
    Finset.sum_neg_distrib, mul_add, mul_neg, Finset.sum_add_distrib, sub_eq_add_neg]

private lemma exists_discreteAmbiguityMeasure_of_cvarReforDualOptimal [Nonempty κ]
    {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (hε : ε ∈ Set.Ioo 0 1)
    (a : κ → I → ℝ) (b : κ → ℝ)
    {y : CVaRReforRow I M κ → ℝ}
    (hyFeas : LinearProgramming.IsUnrestrictedIneqDualFeasible
      (cvarReforMatrix G h ε) (cvarReforCost μ) y) :
    ∃ Q_star ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ,
      cvarReforRHS a b ⬝ᵥ y ≤ cvar Q_star ε (maxAffineLoss a b) := by
  have hyEq := hyFeas.transpose_mulVec_eq
  have hyNonneg := hyFeas.nonneg
  let w : Option κ → I → ℝ := fun o i ↦
    y (Sum.inr (Sum.inr (Sum.inl (o, i)))) - y (Sum.inr (Sum.inr (Sum.inr (o, i))))
  let p : Option κ → ℝ := fun o ↦ optScale ε o * y (Sum.inr (Sum.inl o))
  let z : Option κ → I → ℝ := fun o ↦ optScale ε o • w o
  have hoptScale_nonneg : ∀ o : Option κ, 0 ≤ optScale ε o := fun o ↦ by
    rcases o with _ | _ <;> simp [optScale, hε.1.le]
  have hp0 : ∀ o : Option κ, 0 ≤ p o := fun o ↦
    mul_nonneg (hoptScale_nonneg o) (hyNonneg (Sum.inr (Sum.inl o)))
  have hγ : ∑ o : Option κ, optScale ε o * y (Sum.inr (Sum.inl o)) = 1 := by
    have hcol := congrFun hyEq (Sum.inl ())
    rw [cvarReforMatrix_transpose_mulVec_gamma] at hcol
    simpa [cvarReforCost] using hcol
  have hτ : ∑ o : Option κ, tauCoeff ε o * y (Sum.inr (Sum.inl o)) = 0 := by
    have hcol := congrFun hyEq (Sum.inr (Sum.inl ()))
    rw [cvarReforMatrix_transpose_mulVec_tau] at hcol
    simpa [cvarReforCost] using hcol
  have hp1 : ∑ o : Option κ, p o = 1 := hγ
  have hyk_sum : ∑ k : κ, y (Sum.inr (Sum.inl (some k))) = 1 := by
    have hadd : ∑ o : Option κ,
        (optScale ε o + tauCoeff ε o) * y (Sum.inr (Sum.inl o)) = 1 := by
      have h1 : (∑ o : Option κ,
          (optScale ε o * y (Sum.inr (Sum.inl o)) +
            tauCoeff ε o * y (Sum.inr (Sum.inl o)))) = 1 := by
        rw [Finset.sum_add_distrib, hγ, hτ, add_zero]
      simpa [add_mul] using h1
    rw [Fintype.sum_option] at hadd
    simpa [optScale, tauCoeff] using hadd
  have hp_some_sum : ∑ k : κ, p (some k) = ε := by
    have h1 : ∑ k : κ, p (some k) = ε * ∑ k : κ, y (Sum.inr (Sum.inl (some k))) := by
      simp [p, optScale, Finset.mul_sum]
    rw [h1, hyk_sum, mul_one]
  have hz_sum : ∑ o : Option κ, z o = μ := by
    ext i
    have hcol := congrFun hyEq (Sum.inr (Sum.inr (Sum.inl i)))
    rw [cvarReforMatrix_transpose_mulVec_lam] at hcol
    simpa [z, w, cvarReforCost, Finset.sum_apply, smul_eq_mul] using hcol
  have hz_poly : ∀ o : Option κ, G *ᵥ z o ≤ p o • h := by
    intro o m
    have hcol := congrFun hyEq (Sum.inr (Sum.inr (Sum.inr (o, m))))
    rw [cvarReforMatrix_transpose_mulVec_eta] at hcol
    have hcost0 : (cvarReforCost (M := M) (κ := κ) μ)
        (Sum.inr (Sum.inr (Sum.inr (o, m)))) = 0 := rfl
    rw [hcost0] at hcol
    have hslack0 : 0 ≤ y (Sum.inl (o, m)) := hyNonneg (Sum.inl (o, m))
    change (G *ᵥ (optScale ε o • w o)) m ≤ (optScale ε o * y (Sum.inr (Sum.inl o))) * h m
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    linarith
  let ξ_k : Option κ → I → ℝ := fun o ↦ if p o = 0 then μ else (p o)⁻¹ • z o
  have hξ_mem : ∀ o, ξ_k o ∈ Matrix.matrixPolyhedron G h := by
    intro o
    dsimp only [ξ_k]
    split_ifs with hpo
    · exact hμ
    · have hp_pos : 0 < p o := lt_of_le_of_ne (hp0 o) (Ne.symm hpo)
      rw [Matrix.mem_matrixPolyhedron_iff]
      intro m
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      calc
        (p o)⁻¹ * (G *ᵥ z o) m ≤ (p o)⁻¹ * (p o * h m) :=
          mul_le_mul_of_nonneg_left (hz_poly o m) (inv_nonneg.mpr hp_pos.le)
        _ = h m := inv_mul_cancel_left₀ hpo (h m)
  have hpξ_eq : ∀ o, p o • ξ_k o = z o := by
    intro o
    dsimp only [ξ_k]
    split_ifs with hpo
    · have hz0 : G *ᵥ z o ≤ 0 := by simpa [hpo] using hz_poly o
      have hzo : z o = 0 :=
        eq_zero_of_mulVec_nonpos_of_isCompact_matrixPolyhedron hΞ ⟨μ, hμ⟩ hz0
      simp [hpo, hzo]
    · exact smul_inv_smul₀ hpo (z o)
  have hξ_mean : ∑ o : Option κ, p o • ξ_k o = μ := by
    simpa [hpξ_eq] using hz_sum
  let Q_star := discreteAmbiguityMeasure p ξ_k
  have hQ_mem : Q_star ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ :=
    discreteAmbiguityMeasure_mem_meanSupportAmbiguitySet hp0 hp1 hξ_mem hξ_mean
  refine ⟨Q_star, hQ_mem, ?_⟩
  have hprob : IsProbabilityMeasure Q_star :=
    isProbabilityMeasure_of_mem_meanSupportAmbiguitySet hQ_mem
  have hint : Integrable (maxAffineLoss a b) Q_star :=
    integrable_of_continuous_of_mem_meanSupportAmbiguitySet_of_isCompact hΞ hQ_mem
      (continuous_maxAffineLoss a b)
  rw [cvar_apply]
  refine le_csInf ⟨cvarObj Q_star ε (maxAffineLoss a b) 0, 0, rfl⟩ ?_
  rintro _ ⟨τ', rfl⟩
  rw [cvarObj_apply, integral_discreteAmbiguityMeasure hp0 ξ_k
    (fun ξ ↦ max 0 (maxAffineLoss a b ξ - τ')), Fintype.sum_option]
  have hnone_nn : 0 ≤ p none * max 0 (maxAffineLoss a b (ξ_k none) - τ') :=
    mul_nonneg (hp0 none) (le_max_left _ _)
  have hsum_ge : ε * (cvarReforRHS a b ⬝ᵥ y) - ε * τ' ≤
      ∑ k : κ, p (some k) * max 0 (maxAffineLoss a b (ξ_k (some k)) - τ') := by
    have hbranch : ∀ k : κ, p (some k) * (a k ⬝ᵥ ξ_k (some k) + b k - τ') ≤
        p (some k) * max 0 (maxAffineLoss a b (ξ_k (some k)) - τ') := fun k ↦
      mul_le_mul_of_nonneg_left
        ((sub_le_sub_right (le_maxAffineLoss a b (ξ_k (some k)) k) τ').trans (le_max_right _ _))
        (hp0 (some k))
    have hsum_term : ∑ k : κ, p (some k) * (a k ⬝ᵥ ξ_k (some k) + b k - τ') =
        ε * (cvarReforRHS a b ⬝ᵥ y) - ε * τ' := by
      rw [cvarReforRHS_dotProduct]
      calc
        ∑ k : κ, p (some k) * (a k ⬝ᵥ ξ_k (some k) + b k - τ')
            = ∑ k : κ, (a k ⬝ᵥ (p (some k) • ξ_k (some k)) + b k * p (some k) -
                p (some k) * τ') := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [dotProduct_smul, smul_eq_mul]
              ring
        _ = ∑ k : κ, (ε * (b k * y (Sum.inr (Sum.inl (some k))) + a k ⬝ᵥ w (some k)) -
              p (some k) * τ') := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hpξ_eq (some k)]
            change a k ⬝ᵥ (optScale ε (some k) • w (some k)) +
                b k * (optScale ε (some k) * y (Sum.inr (Sum.inl (some k)))) -
                p (some k) * τ' =
              ε * (b k * y (Sum.inr (Sum.inl (some k))) + a k ⬝ᵥ w (some k)) - p (some k) * τ'
            rw [dotProduct_smul, smul_eq_mul, optScale]
            ring
        _ = (∑ k : κ, ε * (b k * y (Sum.inr (Sum.inl (some k))) + a k ⬝ᵥ w (some k))) -
              (∑ k : κ, p (some k)) * τ' := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
        _ = ε * (∑ k : κ, (b k * y (Sum.inr (Sum.inl (some k))) + a k ⬝ᵥ w (some k))) -
              ε * τ' := by
            rw [hp_some_sum, Finset.mul_sum]
    exact hsum_term ▸ Finset.sum_le_sum fun k _ ↦ hbranch k
  have hmul := mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le hnone_nn hsum_ge)
    (inv_nonneg.mpr hε.1.le)
  have hrhs_eq : τ' + ε⁻¹ * (ε * (cvarReforRHS a b ⬝ᵥ y) - ε * τ') =
      cvarReforRHS a b ⬝ᵥ y := by
    calc
      τ' + ε⁻¹ * (ε * (cvarReforRHS a b ⬝ᵥ y) - ε * τ')
          = τ' + (ε⁻¹ * ε) * (cvarReforRHS a b ⬝ᵥ y) - (ε⁻¹ * ε) * τ' := by ring
      _ = τ' + 1 * (cvarReforRHS a b ⬝ᵥ y) - 1 * τ' := by rw [inv_mul_cancel₀ hε.1.ne']
      _ = cvarReforRHS a b ⬝ᵥ y := by ring
  linarith

/-- **Strong CVaR moment duality with simultaneous primal `max` and LP dual `min` attainment**:
over a compact polyhedron `Matrix.matrixPolyhedron G h` containing `μ`, for `ε ∈ Set.Ioo 0 1`,
there exist a finitely supported worst-case probability measure `Q_star` and optimal LP variables
`(γ, τ, lam, η₀, η)` attaining `worstCaseLinearCVaR` and the LP minimum with zero duality gap. -/
theorem exists_worstCaseLinearCVaR_primal_max_and_lp_min [Nonempty κ]
    {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (hε : ε ∈ Set.Ioo 0 1)
    (a : κ → I → ℝ) (b : κ → ℝ) :
    ∃ (Q_star : Measure (I → ℝ)) (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ) (η : κ → M → ℝ),
      Q_star ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ ∧
      IsCVaRReforDualFeasible G h ε a b γ τ lam η₀ η ∧
      IsGreatest
        ((fun Q : Measure (I → ℝ) ↦ cvar Q ε (maxAffineLoss a b)) ''
          meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ)
        (cvar Q_star ε (maxAffineLoss a b)) ∧
      IsLeast
        {v : ℝ | ∃ (γ' τ' : ℝ) (lam' : I → ℝ) (η₀' : M → ℝ) (η' : κ → M → ℝ),
          IsCVaRReforDualFeasible G h ε a b γ' τ' lam' η₀' η' ∧ v = momentDualObj μ γ' lam'}
        (momentDualObj μ γ lam) ∧
      cvar Q_star ε (maxAffineLoss a b) = momentDualObj μ γ lam := by
  let A := cvarReforMatrix (κ := κ) G h ε
  let rhs : CVaRReforRow I M κ → ℝ := cvarReforRHS a b
  let cost : CVaRReforVar I M κ → ℝ := cvarReforCost μ
  let e := optionEquivFinSucc κ
  have hP : ∃ u, LinearProgramming.IsUnrestrictedIneqPrimalFeasible A rhs u := by
    obtain ⟨γ₀, lam₀, η', hmom₀⟩ := exists_isMomentDualFeasible_of_isCompact hΞ ⟨μ, hμ⟩
      (cvarLiftedVec ε a ∘ e.symm) (cvarLiftedConst ε b 0 ∘ e.symm)
    let η₀_init : M → ℝ := η' (e none)
    let η_init : κ → M → ℝ := fun k ↦ η' (e (some k))
    have hη_eq : (fun o ↦ Option.elim o η₀_init η_init) ∘ e.symm = η' := by
      ext idx m
      rcases hidx : e.symm idx with _ | k
      · have he : idx = e none := by rw [← hidx, Equiv.apply_symm_apply]
        simp [Function.comp_apply, η₀_init, he]
      · have he : idx = e (some k) := by rw [← hidx, Equiv.apply_symm_apply]
        simp [Function.comp_apply, η_init, he]
    rw [← hη_eq] at hmom₀
    have hfeas₀ := (cvarReforLP_iff_isMomentDualFeasible hε.1).mpr hmom₀
    refine ⟨packCVaRRefor γ₀ 0 lam₀ η₀_init η_init, ?_⟩
    rw [isUnrestrictedIneqPrimalFeasible_cvarReforMatrix_iff]
    exact hfeas₀
  have hbdd : BddBelow ((cost ⬝ᵥ ·) ''
      {u | LinearProgramming.IsUnrestrictedIneqPrimalFeasible A rhs u}) := by
    refine ⟨cvar (Measure.dirac μ) ε (maxAffineLoss a b), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    change cvar (Measure.dirac μ) ε (maxAffineLoss a b) ≤ cvarReforCost μ ⬝ᵥ u
    rw [cvarReforCost_dotProduct]
    exact cvar_maxAffineLoss_le_momentDualObj_of_isCompact hΞ
      (dirac_mem_meanSupportAmbiguitySet hμ) hε
      (isUnrestrictedIneqPrimalFeasible_cvarReforMatrix_iff.mp hu)
  obtain ⟨u, y, huOpt, hyOpt, hLP_eq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow hP hbdd
  let γ : ℝ := u (Sum.inl ())
  let τ : ℝ := u (Sum.inr (Sum.inl ()))
  let lam : I → ℝ := fun i ↦ u (Sum.inr (Sum.inr (Sum.inl i)))
  let η₀ : M → ℝ := fun m ↦ u (Sum.inr (Sum.inr (Sum.inr (none, m))))
  let η : κ → M → ℝ := fun k m ↦ u (Sum.inr (Sum.inr (Sum.inr (some k, m))))
  have hdual : IsCVaRReforDualFeasible G h ε a b γ τ lam η₀ η :=
    isUnrestrictedIneqPrimalFeasible_cvarReforMatrix_iff.mp huOpt.isUnrestrictedIneqPrimalFeasible
  obtain ⟨Q_star, hQ_mem, hRHS_le⟩ :=
    exists_discreteAmbiguityMeasure_of_cvarReforDualOptimal hΞ hμ hε a b
      hyOpt.isUnrestrictedIneqDualFeasible
  have hQ_ge : momentDualObj μ γ lam ≤ cvar Q_star ε (maxAffineLoss a b) := by
    have hcost_u : cost ⬝ᵥ u = momentDualObj μ γ lam := cvarReforCost_dotProduct μ u
    linarith
  have hQ_le : cvar Q_star ε (maxAffineLoss a b) ≤ momentDualObj μ γ lam :=
    cvar_maxAffineLoss_le_momentDualObj_of_isCompact hΞ hQ_mem hε hdual
  have hValEq : cvar Q_star ε (maxAffineLoss a b) = momentDualObj μ γ lam :=
    le_antisymm hQ_le hQ_ge
  refine ⟨Q_star, γ, τ, lam, η₀, η, hQ_mem, hdual, ?_, ?_, hValEq⟩
  · refine ⟨⟨Q_star, hQ_mem, rfl⟩, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    rw [hValEq]
    exact cvar_maxAffineLoss_le_momentDualObj_of_isCompact hΞ hQ hε hdual
  · refine ⟨⟨γ, τ, lam, η₀, η, hdual, rfl⟩, ?_⟩
    rintro _ ⟨γ', τ', lam', η₀', η', hdual', rfl⟩
    rw [← hValEq]
    exact cvar_maxAffineLoss_le_momentDualObj_of_isCompact hΞ hQ_mem hε hdual'

/-- **Slater-condition strong CVaR moment duality with simultaneous attainment**: when
`Matrix.matrixPolyhedron G h` is compact and `∀ m, (G *ᵥ μ) m < h m`, both primal maximum and LP
minimum are attained with zero duality gap. -/
theorem exists_worstCaseLinearCVaR_primal_max_and_lp_min_of_strict [Nonempty κ]
    {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hlt : ∀ m : M, (G *ᵥ μ) m < h m)
    (hε : ε ∈ Set.Ioo 0 1)
    (a : κ → I → ℝ) (b : κ → ℝ) :
    ∃ (Q_star : Measure (I → ℝ)) (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ) (η : κ → M → ℝ),
      Q_star ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ ∧
      IsCVaRReforDualFeasible G h ε a b γ τ lam η₀ η ∧
      IsGreatest
        ((fun Q : Measure (I → ℝ) ↦ cvar Q ε (maxAffineLoss a b)) ''
          meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ)
        (cvar Q_star ε (maxAffineLoss a b)) ∧
      IsLeast
        {v : ℝ | ∃ (γ' τ' : ℝ) (lam' : I → ℝ) (η₀' : M → ℝ) (η' : κ → M → ℝ),
          IsCVaRReforDualFeasible G h ε a b γ' τ' lam' η₀' η' ∧ v = momentDualObj μ γ' lam'}
        (momentDualObj μ γ lam) ∧
      cvar Q_star ε (maxAffineLoss a b) = momentDualObj μ γ lam :=
  exists_worstCaseLinearCVaR_primal_max_and_lp_min hΞ (mem_matrixPolyhedron_of_lt hlt) hε a b

/-- **Worst-case linear CVaR LP reformulation**: over a compact polyhedron
`Matrix.matrixPolyhedron G h` containing `μ`, `worstCaseLinearCVaR` equals the infimal LP
objective `momentDualObj μ γ lam` over `IsCVaRReforDualFeasible`. -/
theorem worstCaseLinearCVaR_eq_sInf_lp [Nonempty κ]
    {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (hε : ε ∈ Set.Ioo 0 1)
    (a : κ → I → ℝ) (b : κ → ℝ) :
    worstCaseLinearCVaR (Matrix.matrixPolyhedron G h) μ ε a b =
      sInf {v : ℝ | ∃ (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ) (η : κ → M → ℝ),
        IsCVaRReforDualFeasible G h ε a b γ τ lam η₀ η ∧ v = momentDualObj μ γ lam} := by
  obtain ⟨Q_star, γ, τ, lam, η₀, η, _, _, hMax, hMin, hEq⟩ :=
    exists_worstCaseLinearCVaR_primal_max_and_lp_min hΞ hμ hε a b
  rw [worstCaseLinearCVaR_def, hMax.csSup_eq, hMin.csInf_eq, hEq]

/-- **Slater-condition worst-case linear CVaR LP reformulation**: when
`Matrix.matrixPolyhedron G h` is compact and `∀ m, (G *ᵥ μ) m < h m`, `worstCaseLinearCVaR`
equals the infimal LP objective over `IsCVaRReforDualFeasible`. -/
theorem worstCaseLinearCVaR_eq_sInf_lp_of_strict [Nonempty κ]
    {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hlt : ∀ m : M, (G *ᵥ μ) m < h m)
    (hε : ε ∈ Set.Ioo 0 1)
    (a : κ → I → ℝ) (b : κ → ℝ) :
    worstCaseLinearCVaR (Matrix.matrixPolyhedron G h) μ ε a b =
      sInf {v : ℝ | ∃ (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ) (η : κ → M → ℝ),
        IsCVaRReforDualFeasible G h ε a b γ τ lam η₀ η ∧ v = momentDualObj μ γ lam} :=
  worstCaseLinearCVaR_eq_sInf_lp hΞ (mem_matrixPolyhedron_of_lt hlt) hε a b

omit [Fintype M] in
/-- **Minimax equivalence for worst-case linear CVaR**: over a compact polyhedron
`Matrix.matrixPolyhedron G h` containing `μ`, the supremum over `Q` of the infimum over `τ`
equals the infimum over `τ` of the worst-case expected lifted loss. -/
theorem worstCaseLinearCVaR_minimax_eq [Finite M] [Nonempty κ]
    {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (hε : ε ∈ Set.Ioo 0 1)
    (a : κ → I → ℝ) (b : κ → ℝ) :
    worstCaseLinearCVaR (Matrix.matrixPolyhedron G h) μ ε a b =
      sInf (Set.range fun τ : ℝ ↦
        worstCaseExpectedLoss (Matrix.matrixPolyhedron G h) μ
          (cvarLiftedVec ε a ∘ (optionEquivFinSucc κ).symm)
          (cvarLiftedConst ε b τ ∘ (optionEquivFinSucc κ).symm)) := by
  let _ : Fintype M := Fintype.ofFinite M
  let e := optionEquivFinSucc κ
  have hQ_ne : (meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ).Nonempty :=
    ⟨Measure.dirac μ, dirac_mem_meanSupportAmbiguitySet hμ⟩
  have hle_tau : ∀ τ : ℝ, worstCaseLinearCVaR (Matrix.matrixPolyhedron G h) μ ε a b ≤
      worstCaseExpectedLoss (Matrix.matrixPolyhedron G h) μ
        (cvarLiftedVec ε a ∘ e.symm) (cvarLiftedConst ε b τ ∘ e.symm) := by
    intro τ
    rw [worstCaseLinearCVaR_def]
    refine csSup_le (hQ_ne.image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hprob : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanSupportAmbiguitySet hQ
    have hint : Integrable (maxAffineLoss a b) Q :=
      integrable_of_continuous_of_mem_meanSupportAmbiguitySet_of_isCompact hΞ hQ
        (continuous_maxAffineLoss a b)
    have h1 := cvar_le_cvarObj hε hint τ
    rw [cvarObj_maxAffineLoss_eq_integral hΞ hQ hε.1 a b τ] at h1
    simp_rw [← piecewiseAffineLoss_comp_optionEquivFinSucc] at h1
    have hbdd_exp := (bddAbove_expected_piecewiseAffineLoss_image hΞ hμ
      (cvarLiftedVec ε a ∘ e.symm) (cvarLiftedConst ε b τ ∘ e.symm)).2
    have h2 : ∫ ξ, piecewiseAffineLoss (cvarLiftedVec ε a ∘ e.symm)
        (cvarLiftedConst ε b τ ∘ e.symm) ξ ∂Q ≤
        worstCaseExpectedLoss (Matrix.matrixPolyhedron G h) μ
          (cvarLiftedVec ε a ∘ e.symm) (cvarLiftedConst ε b τ ∘ e.symm) := by
      rw [worstCaseExpectedLoss_def]
      exact le_csSup hbdd_exp ⟨Q, hQ, rfl⟩
    exact h1.trans (by simpa [Function.comp_def] using h2)
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨τ, rfl⟩
    exact hle_tau τ
  · obtain ⟨Q_star, γ, τ_star, lam, η₀, η, _, hdual, hMax, _, hEq⟩ :=
      exists_worstCaseLinearCVaR_primal_max_and_lp_min hΞ hμ hε a b
    have hbdd_range : BddBelow (Set.range fun τ : ℝ ↦
        worstCaseExpectedLoss (Matrix.matrixPolyhedron G h) μ
          (cvarLiftedVec ε a ∘ e.symm) (cvarLiftedConst ε b τ ∘ e.symm)) :=
      ⟨worstCaseLinearCVaR (Matrix.matrixPolyhedron G h) μ ε a b, by
        rintro _ ⟨τ, rfl⟩; exact hle_tau τ⟩
    have hsInf_le : sInf (Set.range fun τ : ℝ ↦
        worstCaseExpectedLoss (Matrix.matrixPolyhedron G h) μ
          (cvarLiftedVec ε a ∘ e.symm) (cvarLiftedConst ε b τ ∘ e.symm)) ≤
        worstCaseExpectedLoss (Matrix.matrixPolyhedron G h) μ
          (cvarLiftedVec ε a ∘ e.symm) (cvarLiftedConst ε b τ_star ∘ e.symm) :=
      csInf_le hbdd_range ⟨τ_star, rfl⟩
    have hmom := (cvarReforLP_iff_isMomentDualFeasible hε.1).mp hdual
    have hdual_bdd : BddBelow {v : ℝ | ∃ (γ' : ℝ) (lam' : I → ℝ)
        (η' : Fin (Fintype.card κ + 1) → M → ℝ),
        IsMomentDualFeasible G h (cvarLiftedVec ε a ∘ e.symm)
          (cvarLiftedConst ε b τ_star ∘ e.symm) γ' lam' η' ∧
          v = momentDualObj μ γ' lam'} := by
      refine ⟨∫ ξ, piecewiseAffineLoss (cvarLiftedVec ε a ∘ e.symm)
        (cvarLiftedConst ε b τ_star ∘ e.symm) ξ ∂Measure.dirac μ, ?_⟩
      rintro _ ⟨γ', lam', η', hmom', rfl⟩
      exact expected_piecewiseAffineLoss_le_momentDualObj_of_isCompact hΞ
        (dirac_mem_meanSupportAmbiguitySet hμ) hmom'
    have hexp_le : worstCaseExpectedLoss (Matrix.matrixPolyhedron G h) μ
        (cvarLiftedVec ε a ∘ e.symm) (cvarLiftedConst ε b τ_star ∘ e.symm) ≤
        momentDualObj μ γ lam := by
      rw [worstCaseExpectedLoss_eq_sInf_momentDualObj hΞ hμ]
      exact csInf_le hdual_bdd ⟨γ, lam, (fun o ↦ Option.elim o η₀ η) ∘ e.symm, hmom, rfl⟩
    have hval : worstCaseLinearCVaR (Matrix.matrixPolyhedron G h) μ ε a b =
        momentDualObj μ γ lam := by
      rw [worstCaseLinearCVaR_def, hMax.csSup_eq, hEq]
    exact hsInf_le.trans (hexp_le.trans_eq hval.symm)

omit [Fintype M] in
/-- **Minimax equivalence with `ProbabilityTheory.wcCvar`**: over a compact polyhedron
`Matrix.matrixPolyhedron G h` containing `μ`, `worstCaseLinearCVaR` agrees with
`ProbabilityTheory.wcCvar`. -/
theorem worstCaseLinearCVaR_eq_wcCvar [Finite M] [Nonempty κ]
    {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (hε : ε ∈ Set.Ioo 0 1)
    (a : κ → I → ℝ) (b : κ → ℝ) :
    worstCaseLinearCVaR (Matrix.matrixPolyhedron G h) μ ε a b =
      ProbabilityTheory.wcCvar
        (meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ) ε (maxAffineLoss a b) := by
  let _ : Fintype M := Fintype.ofFinite M
  let e := optionEquivFinSucc κ
  rw [worstCaseLinearCVaR_minimax_eq hΞ hμ hε a b, ProbabilityTheory.wcCvar_def]
  refine congr_arg sInf (congr_arg Set.range (funext fun τ ↦ ?_))
  have hQ_ne : (meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ).Nonempty :=
    ⟨Measure.dirac μ, dirac_mem_meanSupportAmbiguitySet hμ⟩
  let ℱ := meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ
  let g : Measure (I → ℝ) → ℝ := fun Q ↦ ∫ ξ, max (maxAffineLoss a b ξ - τ) 0 ∂Q
  let f : Measure (I → ℝ) → ℝ := fun Q ↦ ∫ ξ, piecewiseAffineLoss
    (cvarLiftedVec ε a ∘ e.symm) (cvarLiftedConst ε b τ ∘ e.symm) ξ ∂Q
  have hf_eq : ∀ Q ∈ ℱ, f Q = τ + ε⁻¹ * g Q := by
    intro Q hQ
    have h1 := cvarObj_maxAffineLoss_eq_integral hΞ hQ hε.1 a b τ
    simp_rw [← piecewiseAffineLoss_comp_optionEquivFinSucc] at h1
    have h2 : cvarObj Q ε (maxAffineLoss a b) τ = τ + ε⁻¹ * g Q := by
      rw [cvarObj_apply]
      congr 2
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ max_comm 0 (maxAffineLoss a b ξ - τ))
    simpa [f, Function.comp_def] using h1.symm.trans h2
  have hbdd_f : BddAbove (f '' ℱ) :=
    (bddAbove_expected_piecewiseAffineLoss_image hΞ hμ _ _).2
  have ⟨B, hB⟩ := hbdd_f
  have hbdd_g : BddAbove (g '' ℱ) := by
    refine ⟨ε * (B - τ), ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have hle : τ + ε⁻¹ * g Q ≤ B := (hf_eq Q hQ) ▸ hB ⟨Q, hQ, rfl⟩
    have hmul := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr hle) hε.1.le
    rw [← mul_assoc, mul_inv_cancel₀ hε.1.ne', one_mul] at hmul
    exact hmul
  rw [worstCaseExpectedLoss_def]
  change sSup (f '' ℱ) = τ + ε⁻¹ * sSup (g '' ℱ)
  refine le_antisymm ?_ ?_
  · refine csSup_le (hQ_ne.image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    rw [hf_eq Q hQ]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (le_csSup hbdd_g ⟨Q, hQ, rfl⟩) (inv_nonneg.mpr hε.1.le)) τ
  · have hs : sSup (g '' ℱ) ≤ ε * (sSup (f '' ℱ) - τ) := by
      refine csSup_le (hQ_ne.image _) ?_
      rintro _ ⟨Q, hQ, rfl⟩
      have hle : τ + ε⁻¹ * g Q ≤ sSup (f '' ℱ) :=
        (hf_eq Q hQ) ▸ le_csSup hbdd_f ⟨Q, hQ, rfl⟩
      have hmul := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr hle) hε.1.le
      rw [← mul_assoc, mul_inv_cancel₀ hε.1.ne', one_mul] at hmul
      exact hmul
    have hmul := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hε.1.le)
    rw [← mul_assoc, inv_mul_cancel₀ hε.1.ne', one_mul] at hmul
    linarith

end CVaRDuality

/-! ### 4. Chance Guarantee, Positive Homogeneity, and Uniform Lipschitz Stability -/

section DownstreamProperties

/-- On a compact support `Ξ`, the image of `Q ↦ cvar Q ε (maxAffineLoss a b)` over
`meanSupportAmbiguitySet Ξ μ` is bounded above. -/
theorem bddAbove_cvar_maxAffineLoss_image {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    {Ξ : Set (I → ℝ)} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact Ξ) (hε : ε ∈ Set.Ioo 0 1)
    (a : κ → I → ℝ) (b : κ → ℝ) :
    BddAbove ((fun Q ↦ cvar Q ε (maxAffineLoss a b)) '' meanSupportAmbiguitySet Ξ μ) := by
  obtain ⟨C, hC⟩ := hΞ.exists_bound_of_continuousOn (continuous_maxAffineLoss a b).continuousOn
  refine ⟨C, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  have hprob : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanSupportAmbiguitySet hQ
  have hint : Integrable (maxAffineLoss a b) Q :=
    integrable_of_continuous_of_mem_meanSupportAmbiguitySet_of_isCompact hΞ hQ
      (continuous_maxAffineLoss a b)
  have hae : ∀ᵐ ξ ∂Q, ξ ∈ Ξ := ae_mem_of_mem_meanSupportAmbiguitySet hQ
  have hzero_ae : (fun ξ ↦ max 0 (maxAffineLoss a b ξ - C)) =ᵐ[Q] 0 := by
    refine hae.mono fun ξ hξ ↦ ?_
    have hle : maxAffineLoss a b ξ ≤ C :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC ξ hξ)
    exact max_eq_left (sub_nonpos.mpr hle)
  have hint_zero : ∫ ξ, max 0 (maxAffineLoss a b ξ - C) ∂Q = 0 := by
    rw [integral_congr_ae hzero_ae]
    simp
  have hobj_eq : cvarObj Q ε (maxAffineLoss a b) C = C := by
    rw [cvarObj_apply, hint_zero, mul_zero, add_zero]
  exact (cvar_le_cvarObj hε hint C).trans_eq hobj_eq

/-- Every `Q ∈ meanSupportAmbiguitySet Ξ μ` satisfies `cvar Q ε (maxAffineLoss a b)` bounded above
by `worstCaseLinearCVaR Ξ μ ε a b`. -/
theorem cvar_le_worstCaseLinearCVaR {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    {Ξ : Set (I → ℝ)} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact Ξ) {Q : Measure (I → ℝ)} (hQ : Q ∈ meanSupportAmbiguitySet Ξ μ)
    (hε : ε ∈ Set.Ioo 0 1) (a : κ → I → ℝ) (b : κ → ℝ) :
    cvar Q ε (maxAffineLoss a b) ≤ worstCaseLinearCVaR Ξ μ ε a b := by
  rw [worstCaseLinearCVaR_def]
  exact le_csSup (bddAbove_cvar_maxAffineLoss_image hΞ hε a b) ⟨Q, hQ, rfl⟩

/-- **Safe CVaR-to-chance guarantee**: if `worstCaseLinearCVaR Ξ μ ε a b ≤ 0` over a compact
support `Ξ`, then every ambiguity measure `Q ∈ meanSupportAmbiguitySet Ξ μ` satisfies
`1 - ε ≤ Q.real {ξ | maxAffineLoss a b ξ ≤ 0}`. -/
theorem prob_le_zero_ge_one_sub_of_worstCaseLinearCVaR_nonpos
    {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    {Ξ : Set (I → ℝ)} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact Ξ) {Q : Measure (I → ℝ)} (hQ : Q ∈ meanSupportAmbiguitySet Ξ μ)
    (hε : ε ∈ Set.Ioo 0 1) {a : κ → I → ℝ} {b : κ → ℝ}
    (hr : worstCaseLinearCVaR Ξ μ ε a b ≤ 0) :
    1 - ε ≤ Q.real {ξ | maxAffineLoss a b ξ ≤ 0} := by
  have hprob : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanSupportAmbiguitySet hQ
  have hint : Integrable (maxAffineLoss a b) Q :=
    integrable_of_continuous_of_mem_meanSupportAmbiguitySet_of_isCompact hΞ hQ
      (continuous_maxAffineLoss a b)
  exact prob_le_zero_ge_one_sub_of_cvar_nonpos hε (measurable_maxAffineLoss a b) hint
    ((cvar_le_worstCaseLinearCVaR hΞ hQ hε a b).trans hr)

private lemma maxAffineLoss_pos_smul {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    {t : ℝ} (ht : 0 ≤ t) (a : κ → I → ℝ) (b : κ → ℝ) (ξ : I → ℝ) :
    maxAffineLoss (t • a) (t • b) ξ = t * maxAffineLoss a b ξ := by
  refine le_antisymm ?_ ?_
  · refine maxAffineLoss_le_iff.mpr fun k ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (le_maxAffineLoss a b ξ k) ht
    simpa [Pi.smul_apply, smul_dotProduct, smul_eq_mul, mul_add] using hmul
  · obtain ⟨k, hk⟩ := exists_eq_maxAffineLoss a b ξ
    rw [← hk]
    have hle := le_maxAffineLoss (t • a) (t • b) ξ k
    simpa [Pi.smul_apply, smul_dotProduct, smul_eq_mul, mul_add] using hle

private lemma cvar_pos_smul {Ξ : Type*} [MeasurableSpace Ξ]
    {Q : Measure Ξ} [IsProbabilityMeasure Q] {ε t : ℝ} (hε : ε ∈ Set.Ioo 0 1) (ht : 0 < t)
    {ℓ : Ξ → ℝ} (hℓ : Integrable ℓ Q) :
    cvar Q ε (fun ξ ↦ t * ℓ ξ) = t * cvar Q ε ℓ := by
  have hsmul_int : Integrable (fun ξ ↦ t * ℓ ξ) Q := hℓ.const_mul t
  have hobj : ∀ τ' : ℝ, cvarObj Q ε (fun ξ ↦ t * ℓ ξ) (t * τ') = t * cvarObj Q ε ℓ τ' := by
    intro τ'
    have hmax : (fun ξ ↦ max 0 (t * ℓ ξ - t * τ')) = fun ξ ↦ t * max 0 (ℓ ξ - τ') := by
      ext ξ
      rw [← mul_sub, mul_max_of_nonneg _ _ ht.le, mul_zero]
    rw [cvarObj_apply, cvarObj_apply, hmax, integral_const_mul]
    ring
  refine le_antisymm ?_ ?_
  · have hle : cvar Q ε (fun ξ ↦ t * ℓ ξ) / t ≤ cvar Q ε ℓ := by
      conv_rhs => rw [cvar_apply]
      refine le_csInf ⟨cvarObj Q ε ℓ 0, 0, rfl⟩ ?_
      rintro _ ⟨τ', rfl⟩
      rw [div_le_iff₀ ht, mul_comm, ← hobj τ']
      exact cvar_le_cvarObj hε hsmul_int (t * τ')
    rw [div_le_iff₀ ht, mul_comm] at hle
    exact hle
  · conv_rhs => rw [cvar_apply]
    refine le_csInf ⟨cvarObj Q ε (fun ξ ↦ t * ℓ ξ) 0, 0, rfl⟩ ?_
    rintro _ ⟨τ, rfl⟩
    have h1 := cvar_le_cvarObj hε hℓ (τ / t)
    have hmul := mul_le_mul_of_nonneg_left h1 ht.le
    have heq : t * (τ / t) = τ := mul_div_cancel₀ τ ht.ne'
    rw [← hobj (τ / t), heq] at hmul
    exact hmul

/-- **Positive homogeneity of worst-case linear CVaR**: for `0 < t`, compact `Ξ`, nonempty
`meanSupportAmbiguitySet Ξ μ`, and `ε ∈ Set.Ioo 0 1`, scaling `(a, b)` by `t` scales
`worstCaseLinearCVaR Ξ μ ε a b` by `t`. -/
theorem worstCaseLinearCVaR_pos_smul {I κ : Type*} [Fintype I] [Fintype κ] [Nonempty κ]
    {Ξ : Set (I → ℝ)} {μ : I → ℝ} {ε t : ℝ}
    (hΞ : IsCompact Ξ) (hne : (meanSupportAmbiguitySet Ξ μ).Nonempty)
    (hε : ε ∈ Set.Ioo 0 1) (ht : 0 < t)
    (a : κ → I → ℝ) (b : κ → ℝ) :
    worstCaseLinearCVaR Ξ μ ε (t • a) (t • b) = t * worstCaseLinearCVaR Ξ μ ε a b := by
  have hloss : maxAffineLoss (t • a) (t • b) = fun ξ ↦ t * maxAffineLoss a b ξ :=
    funext (maxAffineLoss_pos_smul ht.le a b)
  have hcvar_eq : ∀ {Q : Measure (I → ℝ)}, Q ∈ meanSupportAmbiguitySet Ξ μ →
      cvar Q ε (maxAffineLoss (t • a) (t • b)) = t * cvar Q ε (maxAffineLoss a b) := by
    intro Q hQ
    have hprob : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanSupportAmbiguitySet hQ
    have hint : Integrable (maxAffineLoss a b) Q :=
      integrable_of_continuous_of_mem_meanSupportAmbiguitySet_of_isCompact hΞ hQ
        (continuous_maxAffineLoss a b)
    rw [hloss, cvar_pos_smul hε ht hint]
  refine le_antisymm ?_ ?_
  · rw [worstCaseLinearCVaR_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    change cvar Q ε (maxAffineLoss (t • a) (t • b)) ≤ t * worstCaseLinearCVaR Ξ μ ε a b
    rw [hcvar_eq hQ]
    exact mul_le_mul_of_nonneg_left (cvar_le_worstCaseLinearCVaR hΞ hQ hε a b) ht.le
  · have hdiv : worstCaseLinearCVaR Ξ μ ε a b ≤
        worstCaseLinearCVaR Ξ μ ε (t • a) (t • b) / t := by
      rw [worstCaseLinearCVaR_def]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨Q, hQ, rfl⟩
      change cvar Q ε (maxAffineLoss a b) ≤ _
      rw [le_div_iff₀ ht, mul_comm, ← hcvar_eq hQ]
      exact cvar_le_worstCaseLinearCVaR hΞ hQ hε (t • a) (t • b)
    rw [le_div_iff₀ ht, mul_comm] at hdiv
    exact hdiv

private lemma worstCaseLinearCVaR_sub_le_of_bound
    {I κ₁ κ₂ : Type*} [Fintype I] [Fintype κ₁] [Nonempty κ₁] [Fintype κ₂] [Nonempty κ₂]
    {Ξ : Set (I → ℝ)} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact Ξ) (hne : (meanSupportAmbiguitySet Ξ μ).Nonempty)
    (hε : ε ∈ Set.Ioo 0 1)
    {a₁ : κ₁ → I → ℝ} {b₁ : κ₁ → ℝ} {a₂ : κ₂ → I → ℝ} {b₂ : κ₂ → ℝ}
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ ξ ∈ Ξ, maxAffineLoss a₁ b₁ ξ ≤ maxAffineLoss a₂ b₂ ξ + L) :
    worstCaseLinearCVaR Ξ μ ε a₁ b₁ ≤ worstCaseLinearCVaR Ξ μ ε a₂ b₂ + ε⁻¹ * L := by
  rw [worstCaseLinearCVaR_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have hprob : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanSupportAmbiguitySet hQ
  have hint₁ : Integrable (maxAffineLoss a₁ b₁) Q :=
    integrable_of_continuous_of_mem_meanSupportAmbiguitySet_of_isCompact hΞ hQ
      (continuous_maxAffineLoss a₁ b₁)
  have hint₂ : Integrable (maxAffineLoss a₂ b₂) Q :=
    integrable_of_continuous_of_mem_meanSupportAmbiguitySet_of_isCompact hΞ hQ
      (continuous_maxAffineLoss a₂ b₂)
  have hae : ∀ᵐ ξ ∂Q, ξ ∈ Ξ := ae_mem_of_mem_meanSupportAmbiguitySet hQ
  have hcvar_le : cvar Q ε (maxAffineLoss a₁ b₁) ≤ cvar Q ε (maxAffineLoss a₂ b₂) + ε⁻¹ * L := by
    have hsub : cvar Q ε (maxAffineLoss a₁ b₁) - ε⁻¹ * L ≤ cvar Q ε (maxAffineLoss a₂ b₂) := by
      conv_rhs => rw [cvar_apply]
      refine le_csInf ⟨cvarObj Q ε (maxAffineLoss a₂ b₂) 0, 0, rfl⟩ ?_
      rintro _ ⟨τ, rfl⟩
      have hmax₁ : Integrable (fun ξ ↦ max 0 (maxAffineLoss a₁ b₁ ξ - τ)) Q :=
        (integrable_zero _ _ Q).sup (hint₁.sub (integrable_const τ))
      have hmax₂ : Integrable (fun ξ ↦ max 0 (maxAffineLoss a₂ b₂ ξ - τ) + L) Q :=
        ((integrable_zero _ _ Q).sup (hint₂.sub (integrable_const τ))).add (integrable_const L)
      have hint_mono : ∫ ξ, max 0 (maxAffineLoss a₁ b₁ ξ - τ) ∂Q ≤
          ∫ ξ, (max 0 (maxAffineLoss a₂ b₂ ξ - τ) + L) ∂Q := by
        refine integral_mono_ae hmax₁ hmax₂ (hae.mono fun ξ hξ ↦ ?_)
        have h1 : maxAffineLoss a₁ b₁ ξ - τ ≤ max 0 (maxAffineLoss a₂ b₂ ξ - τ) + L :=
          (sub_le_sub_right (hbound ξ hξ) τ).trans (by
            linarith [le_max_right (0 : ℝ) (maxAffineLoss a₂ b₂ ξ - τ)])
        exact max_le (add_nonneg (le_max_left _ _) hL) h1
      have hrhs_int : ∫ ξ, (max 0 (maxAffineLoss a₂ b₂ ξ - τ) + L) ∂Q =
          ∫ ξ, max 0 (maxAffineLoss a₂ b₂ ξ - τ) ∂Q + L := by
        have hadd := integral_add
          ((integrable_zero _ _ Q).sup (hint₂.sub (integrable_const τ))) (integrable_const L)
        simpa [Pi.add_def] using hadd
      have hobj_le : cvarObj Q ε (maxAffineLoss a₁ b₁) τ ≤
          cvarObj Q ε (maxAffineLoss a₂ b₂) τ + ε⁻¹ * L := by
        rw [cvarObj_apply, cvarObj_apply]
        have hmul :=
          mul_le_mul_of_nonneg_left (hint_mono.trans_eq hrhs_int) (inv_nonneg.mpr hε.1.le)
        linarith
      exact (sub_le_iff_le_add).mpr ((cvar_le_cvarObj hε hint₁ τ).trans hobj_le)
    linarith
  linarith [cvar_le_worstCaseLinearCVaR hΞ hQ hε a₂ b₂]

/-- **Uniform Lipschitz stability of worst-case linear CVaR**: if `maxAffineLoss a₁ b₁` and
`maxAffineLoss a₂ b₂` differ by at most `L ≥ 0` on a compact support `Ξ`, then the worst-case
CVaR values differ by at most `ε⁻¹ * L`. -/
theorem abs_worstCaseLinearCVaR_sub_le
    {I κ₁ κ₂ : Type*} [Fintype I] [Fintype κ₁] [Nonempty κ₁] [Fintype κ₂] [Nonempty κ₂]
    {Ξ : Set (I → ℝ)} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact Ξ) (hne : (meanSupportAmbiguitySet Ξ μ).Nonempty)
    (hε : ε ∈ Set.Ioo 0 1)
    {a₁ : κ₁ → I → ℝ} {b₁ : κ₁ → ℝ} {a₂ : κ₂ → I → ℝ} {b₂ : κ₂ → ℝ}
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ ξ ∈ Ξ, |maxAffineLoss a₁ b₁ ξ - maxAffineLoss a₂ b₂ ξ| ≤ L) :
    |worstCaseLinearCVaR Ξ μ ε a₁ b₁ - worstCaseLinearCVaR Ξ μ ε a₂ b₂| ≤ ε⁻¹ * L := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · refine sub_le_iff_le_add'.mpr (worstCaseLinearCVaR_sub_le_of_bound hΞ hne hε hL fun ξ hξ ↦ ?_)
    have h1 := (le_abs_self _).trans (hbound ξ hξ)
    linarith
  · refine sub_le_iff_le_add'.mpr (worstCaseLinearCVaR_sub_le_of_bound hΞ hne hε hL fun ξ hξ ↦ ?_)
    have h1 := (neg_le_abs _).trans (hbound ξ hξ)
    linarith

end DownstreamProperties

end Papers.arxiv_2103_04166
