module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "A Unified Convergence Rate
   Analysis of The Accelerated Smoothed Gap Reduction Algorithm", arXiv:2104.01314 (v2),
   https://arxiv.org/abs/2104.01314. Original paper copyright (c) 2021 Quoc Tran-Dinh, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01314.Algorithm
public import Papers.arxiv_2104_01314.Models

/-!
# Linear Convergence Rate Analysis of ASGARD+ Under Primal and Dual Strong Convexity

Formalization of Section 3.4 (Case 3: both `f` and `g⋆` strongly convex with `μf > 0` and
`μg > 0`) of Quoc Tran-Dinh, *A Unified Convergence Rate Analysis of The Accelerated Smoothed Gap
Reduction Algorithm* (`arXiv:2104.01314v2`), on real Hilbert spaces `E` and `F`.

## Main declarations

* **Condition number, smoothness of `g ∘ K`, constant step size, and complexity bounds**:
  `Papers.arxiv_2104_01314.asgardConditionNumber`,
  `Papers.arxiv_2104_01314.asgardConditionNumber_def`,
  `Papers.arxiv_2104_01314.asgardConditionNumber_nonneg`,
  `Papers.arxiv_2104_01314.asgardConditionNumber_pos`,
  `Papers.arxiv_2104_01314.hasLipschitzGrad_comp_of_isStronglyConvexWith_fenchelConjugate`,
  `Papers.arxiv_2104_01314.asgardLinearTau`, `Papers.arxiv_2104_01314.asgardLinearTau_def`,
  `Papers.arxiv_2104_01314.asgardLinearTau_pos`,
  `Papers.arxiv_2104_01314.asgardLinearTau_le_one`,
  `Papers.arxiv_2104_01314.asgardLinearTau_lt_one`,
  `Papers.arxiv_2104_01314.asgardLinearTau_mem_Ioc`,
  `Papers.arxiv_2104_01314.asgardLinearTau_mem_Ioo`,
  `Papers.arxiv_2104_01314.asgardLinearTau_sq`,
  `Papers.arxiv_2104_01314.mul_asgardLinearTau_sq`,
  `Papers.arxiv_2104_01314.one_sub_asgardLinearTau_le_sqrt_two`,
  `Papers.arxiv_2104_01314.one_sub_asgardLinearTau_pow_le_sqrt_two`,
  `Papers.arxiv_2104_01314.one_sub_asgardLinearTau_le`,
  `Papers.arxiv_2104_01314.one_sub_asgardLinearTau_pow_le`,
  `Papers.arxiv_2104_01314.one_sub_asgardLinearTau_pow_le_of_mul_le_sq`,
  `Papers.arxiv_2104_01314.inv_one_add_asgardLinearTau_le`,
  `Papers.arxiv_2104_01314.inv_one_add_asgardLinearTau_pow_le`,
  `Papers.arxiv_2104_01314.asgardLinear_eps_complexity`.
* **Initial residual quantities and parameter compatibility**:
  `Papers.arxiv_2104_01314.asgardLinearPrimalInitPoint`,
  `Papers.arxiv_2104_01314.asgardLinearPrimalInitPoint_def`,
  `Papers.arxiv_2104_01314.asgardLinearGapInit`,
  `Papers.arxiv_2104_01314.asgardLinearGapInit_def`,
  `Papers.arxiv_2104_01314.bddAbove_image_asgardLinearPrimalInitPoint`,
  `Papers.arxiv_2104_01314.asgardLinearPrimalInitPoint_le_asgardLinearGapInit`,
  `Papers.arxiv_2104_01314.asgardLinearPrimalInit`,
  `Papers.arxiv_2104_01314.asgardLinearPrimalInit_def`,
  `Papers.arxiv_2104_01314.asgardLinearDualInit`,
  `Papers.arxiv_2104_01314.asgardLinearDualInit_def`,
  `Papers.arxiv_2104_01314.asgardLinearTau_param_cond_one`,
  `Papers.arxiv_2104_01314.asgardLinearTau_param_cond_two`,
  `Papers.arxiv_2104_01314.asgardLinearTau_param_cond`.
* **Sharp linear convergence bounds and iterate limits**:
  `Papers.arxiv_2104_01314.asgardLyapunov_one_asgardLinearTau_le`,
  `Papers.arxiv_2104_01314.asgardLyapunov_asgardLinearTau_le`,
  `Papers.arxiv_2104_01314.saddleLagrangian_sub_asgardLinearTau_le`,
  `Papers.arxiv_2104_01314.gapFunc_asgardLinearTau_le`,
  `Papers.arxiv_2104_01314.erealGapFunc_asgardLinearTau_le`,
  `Papers.arxiv_2104_01314.toReal_primalObj_sub_primalOptVal_asgardLinearTau_le`,
  `Papers.arxiv_2104_01314.toReal_primalObj_sub_primalOptVal_asgardLinearTau_le_of_lipschitzWith`,
  `Papers.arxiv_2104_01314.toReal_dualObj_sub_dualOptVal_asgardLinearTau_le`,
  `Papers.arxiv_2104_01314.toReal_dualObj_sub_dualOptVal_asgardLinearTau_le_of_lipschitzWith`,
  `Papers.arxiv_2104_01314.tendsto_toReal_primalObj_asgardLinearTau`,
  `Papers.arxiv_2104_01314.tendsto_toReal_dualObj_asgardLinearTau`.

## Source correspondence

Anchored to `OptLetter2021_Revision_June.tex` (`arXiv:2104.01314v2`):
* `\label{sec:both_f_gstar_scvx}`, `\eqref{eq:key_est40}`,
  `\eqref{eq:key_est40b}`, `\eqref{eq:key_est40c}`, `\eqref{eq:recursive_form}` (lines 633–689):
  `asgardConditionNumber`, `asgardLinearTau`, `asgardLinearPrimalInitPoint`, `asgardLinearGapInit`,
  `asgardLinearPrimalInit`, `asgardLinearDualInit`, `asgardLinearTau_param_cond`,
  `asgardLyapunov_asgardLinearTau_le`, `gapFunc_asgardLinearTau_le`,
  `erealGapFunc_asgardLinearTau_le`, `toReal_primalObj_sub_primalOptVal_asgardLinearTau_le`,
  `toReal_dualObj_sub_dualOptVal_asgardLinearTau_le`.
* `\label{re:cond_number}` (lines 692–699):
  `hasLipschitzGrad_comp_of_isStronglyConvexWith_fenchelConjugate`,
  `one_sub_asgardLinearTau_le_sqrt_two`, `one_sub_asgardLinearTau_pow_le_sqrt_two`,
  `one_sub_asgardLinearTau_le`, `one_sub_asgardLinearTau_pow_le`,
  `one_sub_asgardLinearTau_pow_le_of_mul_le_sq`, `inv_one_add_asgardLinearTau_le`,
  `inv_one_add_asgardLinearTau_pow_le`, `asgardLinear_eps_complexity`.
* `\label{re:optimal_rate}` (lines 702–707): `tendsto_toReal_primalObj_asgardLinearTau`,
  `tendsto_toReal_dualObj_asgardLinearTau`.

## Formalization Notes

* In `\label{th:convergence_1b}` (Section 3.4, lines 646–685 of `arXiv:2104.01314v2`):
  1. Induction from `𝒱_1(x)` to `𝒱_k(x)` and the update `β_k = β_{k - 1} / (1 + τ)` yield exponents
     `k - 1` (rather than `k`) in `(1 - τ) ^ (k - 1)` and `(1 + τ) ^ (k - 1)` across
     `\eqref{eq:key_est40}`, `\eqref{eq:key_est40b}`, and `\eqref{eq:key_est40c}`, and
     `\eqref{eq:key_est40}` omits the numerator factor `β_0` in `β_0 / (2 * (1 + τ) ^ (k - 1))`
     (refuted in `Papers.arxiv_2104_01314.erratum_theorem3a_unadjusted_false`,
     `Papers.arxiv_2104_01314.erratum_theorem3a_missing_beta0_false`, and
     `Papers.arxiv_2104_01314.erratum_theorem3b_unadjusted_false`).
  2. In `\eqref{eq:key_est40c}` (line 664), `\bar{\mathcal{R}}_d^\star` writes
     `F_{β_0}(x^0) - D(\tilde{y}^0)` in place of `F_{β_0}(x^0) + D(\tilde{y}^0)`
     (refuted in `Papers.arxiv_2104_01314.erratum_theorem3c_unadjusted_false`).
-/

public section

noncomputable section

open Bornology Filter Metric Set Topology
open scoped NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2104_01314

/-! ### Condition number, smoothness of `g ∘ K`, and constant linear-rate step size -/

section ConditionNumberAndStepSize

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Composite condition number `κ_F = ‖K‖ ^ 2 / (μf * μg)` associated with `K : E →L[ℝ] F` and
strong-convexity moduli `μf` and `μg`. -/
def asgardConditionNumber (K : E →L[ℝ] F) (μf μg : ℝ) : ℝ := ‖K‖ ^ 2 / (μf * μg)
theorem asgardConditionNumber_def (K : E →L[ℝ] F) (μf μg : ℝ) :
    asgardConditionNumber K μf μg = ‖K‖ ^ 2 / (μf * μg) := by rfl

/-- Nonnegativity of `asgardConditionNumber` when `0 ≤ μf` and `0 ≤ μg`. -/
theorem asgardConditionNumber_nonneg (K : E →L[ℝ] F) {μf μg : ℝ} (hμf : 0 ≤ μf) (hμg : 0 ≤ μg) :
    0 ≤ asgardConditionNumber K μf μg := by
  rw [asgardConditionNumber_def]; exact div_nonneg (sq_nonneg ‖K‖) (mul_nonneg hμf hμg)

/-- Strict positivity of `asgardConditionNumber` when `K ≠ 0`, `0 < μf`, and `0 < μg`. -/
theorem asgardConditionNumber_pos {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ}
    (hμf : 0 < μf) (hμg : 0 < μg) : 0 < asgardConditionNumber K μf μg := by
  rw [asgardConditionNumber_def]
  exact div_pos (pow_pos (norm_pos_iff.mpr hK) 2) (mul_pos hμf hμg)

/-- Smoothness of the linear composition `x ↦ (g (K x)).toReal` with Lipschitz gradient modulus
`‖K‖ ^ 2 / μg` whenever `g ∈ Γ₀(F)` and `g⋆` is `μg`-strongly convex (`0 < μg`). -/
theorem hasLipschitzGrad_comp_of_isStronglyConvexWith_fenchelConjugate
    [CompleteSpace E] [CompleteSpace F] {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {μg : ℝ} (hμg : 0 < μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    (K : E →L[ℝ] F) :
    (∀ x : E, g (K x) ≠ ⊤) ∧
      ∃ grad : E → E, TauCeti.HasLipschitzGrad (‖K‖ ^ 2 / μg) (fun x ↦ (g (K x)).toReal) grad := by
  have hg_fin : ∀ u : F, g u ≠ ⊤ :=
    apply_ne_top_of_isStronglyConvexWith_fenchelConjugate hg hμg hg_sc
  obtain ⟨hgc_prop, hgc_lsc, hgc_conv⟩ := hg.fenchelConjugate
  have hdual := (VariationalAnalysis.isStronglyConvexWith_iff_hasLipschitzGrad_fenchelConjugate
    hgc_prop hgc_conv hgc_lsc hμg).mp hg_sc
  rw [hg.biconjugate_eq] at hdual
  obtain ⟨_, gradG, hgradG⟩ := hdual
  obtain ⟨_, hderivG, hlipG⟩ := TauCeti.hasLipschitzGrad_iff.mp hgradG
  refine ⟨fun x ↦ hg_fin (K x), fun x ↦ ContinuousLinearMap.adjoint K (gradG (K x)), ?_⟩
  refine TauCeti.hasLipschitzGrad_iff.mpr
    ⟨div_nonneg (sq_nonneg ‖K‖) hμg.le, fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · have hcomp := (hderivG (K x)).comp x K.hasFDerivAt
    have hadj : (innerSL ℝ (gradG (K x))).comp K =
        innerSL ℝ (ContinuousLinearMap.adjoint K (gradG (K x))) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        ContinuousLinearMap.adjoint_inner_left]
    simpa only [Function.comp_def, hadj] using hcomp
  · calc ‖ContinuousLinearMap.adjoint K (gradG (K x₁)) -
            ContinuousLinearMap.adjoint K (gradG (K x₂))‖
        = ‖ContinuousLinearMap.adjoint K (gradG (K x₁) - gradG (K x₂))‖ := by rw [← map_sub]
      _ ≤ ‖ContinuousLinearMap.adjoint K‖ * ‖gradG (K x₁) - gradG (K x₂)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖K‖ * ‖gradG (K x₁) - gradG (K x₂)‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖K‖ * (μg⁻¹ * ‖K x₁ - K x₂‖) :=
          mul_le_mul_of_nonneg_left (hlipG (K x₁) (K x₂)) (norm_nonneg K)
      _ = ‖K‖ * (μg⁻¹ * ‖K (x₁ - x₂)‖) := by rw [← map_sub]
      _ ≤ ‖K‖ * (μg⁻¹ * (‖K‖ * ‖x₁ - x₂‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (K.le_opNorm _) (inv_nonneg.mpr hμg.le)) (norm_nonneg K)
      _ = (‖K‖ ^ 2 / μg) * ‖x₁ - x₂‖ := by rw [div_eq_mul_inv, sq]; ring

/-- Constant step size `τ = 1 / √(1 + κ_F)` of ASGARD+ under primal and dual strong convexity. -/
def asgardLinearTau (K : E →L[ℝ] F) (μf μg : ℝ) : ℝ :=
  1 / Real.sqrt (1 + asgardConditionNumber K μf μg)
theorem asgardLinearTau_def (K : E →L[ℝ] F) (μf μg : ℝ) :
    asgardLinearTau K μf μg = 1 / Real.sqrt (1 + asgardConditionNumber K μf μg) := by rfl

/-- Strict positivity of `asgardLinearTau` when `0 < μf` and `0 < μg`. -/
theorem asgardLinearTau_pos (K : E →L[ℝ] F) {μf μg : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) :
    0 < asgardLinearTau K μf μg := by
  have hκ := asgardConditionNumber_nonneg K hμf.le hμg.le
  rw [asgardLinearTau_def]; exact one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))

/-- Upper bound `asgardLinearTau K μf μg ≤ 1` when `0 < μf` and `0 < μg`. -/
theorem asgardLinearTau_le_one (K : E →L[ℝ] F) {μf μg : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) :
    asgardLinearTau K μf μg ≤ 1 := by
  have hκ := asgardConditionNumber_nonneg K hμf.le hμg.le
  have hsqrt : 1 ≤ Real.sqrt (1 + asgardConditionNumber K μf μg) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [asgardLinearTau_def]; exact div_le_one_of_le₀ hsqrt (Real.sqrt_nonneg _)

/-- Strict upper bound `asgardLinearTau K μf μg < 1` when `K ≠ 0`, `0 < μf`, and `0 < μg`. -/
theorem asgardLinearTau_lt_one {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ}
    (hμf : 0 < μf) (hμg : 0 < μg) : asgardLinearTau K μf μg < 1 := by
  have hκ := asgardConditionNumber_pos hK hμf hμg
  have hsqrt : 1 < Real.sqrt (1 + asgardConditionNumber K μf μg) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  rw [asgardLinearTau_def, div_lt_one (by linarith)]; exact hsqrt

/-- Membership `asgardLinearTau K μf μg ∈ (0, 1]` when `0 < μf` and `0 < μg`. -/
theorem asgardLinearTau_mem_Ioc (K : E →L[ℝ] F) {μf μg : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) :
    asgardLinearTau K μf μg ∈ Set.Ioc 0 1 :=
  ⟨asgardLinearTau_pos K hμf hμg, asgardLinearTau_le_one K hμf hμg⟩

/-- Membership `asgardLinearTau K μf μg ∈ (0, 1)` when `K ≠ 0`, `0 < μf`, and `0 < μg`. -/
theorem asgardLinearTau_mem_Ioo {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ}
    (hμf : 0 < μf) (hμg : 0 < μg) : asgardLinearTau K μf μg ∈ Set.Ioo 0 1 :=
  ⟨asgardLinearTau_pos K hμf hμg, asgardLinearTau_lt_one hK hμf hμg⟩

/-- Exact squared step-size identity `τ ^ 2 = (μf * μg) / (‖K‖ ^ 2 + μf * μg)` when `0 < μf` and
`0 < μg`. -/
theorem asgardLinearTau_sq (K : E →L[ℝ] F) {μf μg : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) :
    (asgardLinearTau K μf μg) ^ 2 = μf * μg / (‖K‖ ^ 2 + μf * μg) := by
  have hμ : 0 < μf * μg := mul_pos hμf hμg
  have h1 : 1 + asgardConditionNumber K μf μg = (‖K‖ ^ 2 + μf * μg) / (μf * μg) := by
    rw [asgardConditionNumber_def]; field_simp [hμ.ne']; ring
  rw [asgardLinearTau_def, div_pow, one_pow, Real.sq_sqrt (by rw [h1]; positivity), h1, one_div,
    inv_div]

/-- Equivalent product relation `‖K‖ ^ 2 * τ ^ 2 = μf * μg * (1 - τ ^ 2)` when `0 < μf` and
`0 < μg`. -/
theorem mul_asgardLinearTau_sq (K : E →L[ℝ] F) {μf μg : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) :
    ‖K‖ ^ 2 * (asgardLinearTau K μf μg) ^ 2 =
      μf * μg * (1 - (asgardLinearTau K μf μg) ^ 2) := by
  have hden : 0 < ‖K‖ ^ 2 + μf * μg := add_pos_of_nonneg_of_pos (sq_nonneg ‖K‖) (mul_pos hμf hμg)
  rw [asgardLinearTau_sq K hμf hμg]; field_simp [hden.ne']; ring

private lemma one_sub_asgardLinearTau_nonneg_of_one_le {K : E →L[ℝ] F} {μf μg : ℝ}
    (hκ : 1 ≤ asgardConditionNumber K μf μg) : 0 ≤ 1 - asgardLinearTau K μf μg := by
  have hsqrt1 : 1 ≤ Real.sqrt (1 + asgardConditionNumber K μf μg) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [sub_nonneg, asgardLinearTau_def]; exact div_le_one_of_le₀ hsqrt1 (Real.sqrt_nonneg _)

/-- Sharper condition-number bound `1 - τ ≤ 1 - 1 / (√2 * √κ_F)` whenever `1 ≤ κ_F`. -/
theorem one_sub_asgardLinearTau_le_sqrt_two {K : E →L[ℝ] F} {μf μg : ℝ}
    (hκ : 1 ≤ asgardConditionNumber K μf μg) :
    1 - asgardLinearTau K μf μg ≤
      1 - 1 / (Real.sqrt 2 * Real.sqrt (asgardConditionNumber K μf μg)) := by
  set κ := asgardConditionNumber K μf μg
  have hsqrt_le : Real.sqrt (1 + κ) ≤ Real.sqrt 2 * Real.sqrt κ := by
    rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt (by linarith)
  have hdiv_le : 1 / (Real.sqrt 2 * Real.sqrt κ) ≤ asgardLinearTau K μf μg := by
    rw [asgardLinearTau_def]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) hsqrt_le
  linarith

/-- Sharper multi-step condition-number bound
`(1 - τ) ^ m ≤ (1 - 1 / (√2 * √κ_F)) ^ m` for all `m : ℕ` whenever `1 ≤ κ_F`. -/
theorem one_sub_asgardLinearTau_pow_le_sqrt_two {K : E →L[ℝ] F} {μf μg : ℝ}
    (hκ : 1 ≤ asgardConditionNumber K μf μg) (m : ℕ) :
    (1 - asgardLinearTau K μf μg) ^ m ≤
      (1 - 1 / (Real.sqrt 2 * Real.sqrt (asgardConditionNumber K μf μg))) ^ m :=
  pow_le_pow_left₀ (one_sub_asgardLinearTau_nonneg_of_one_le hκ)
    (one_sub_asgardLinearTau_le_sqrt_two hκ) m

/-- Condition-number bound `1 - τ ≤ 1 - 1 / ((1 + √2) * √κ_F)` whenever `1 ≤ κ_F`. -/
theorem one_sub_asgardLinearTau_le {K : E →L[ℝ] F} {μf μg : ℝ}
    (hκ : 1 ≤ asgardConditionNumber K μf μg) :
    1 - asgardLinearTau K μf μg ≤
      1 - 1 / ((1 + Real.sqrt 2) * Real.sqrt (asgardConditionNumber K μf μg)) := by
  set κ := asgardConditionNumber K μf μg
  have hsqrtκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hκ)
  have hdiv_le : 1 / ((1 + Real.sqrt 2) * Real.sqrt κ) ≤ 1 / (Real.sqrt 2 * Real.sqrt κ) :=
    one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hsqrtκ_pos)
      (mul_le_mul_of_nonneg_right (by linarith) hsqrtκ_pos.le)
  linarith [one_sub_asgardLinearTau_le_sqrt_two hκ]

/-- Multi-step condition-number bound
`(1 - τ) ^ m ≤ (1 - 1 / ((1 + √2) * √κ_F)) ^ m` for all `m : ℕ` whenever `1 ≤ κ_F`. -/
theorem one_sub_asgardLinearTau_pow_le {K : E →L[ℝ] F} {μf μg : ℝ}
    (hκ : 1 ≤ asgardConditionNumber K μf μg) (m : ℕ) :
    (1 - asgardLinearTau K μf μg) ^ m ≤
      (1 - 1 / ((1 + Real.sqrt 2) * Real.sqrt (asgardConditionNumber K μf μg))) ^ m :=
  pow_le_pow_left₀ (one_sub_asgardLinearTau_nonneg_of_one_le hκ)
    (one_sub_asgardLinearTau_le hκ) m

/-- Multi-step condition-number bound under `0 < μf`, `0 < μg`, and `μf * μg ≤ ‖K‖ ^ 2`. -/
theorem one_sub_asgardLinearTau_pow_le_of_mul_le_sq {K : E →L[ℝ] F} {μf μg : ℝ}
    (hμf : 0 < μf) (hμg : 0 < μg) (hKμ : μf * μg ≤ ‖K‖ ^ 2) (m : ℕ) :
    (1 - asgardLinearTau K μf μg) ^ m ≤
      (1 - 1 / ((1 + Real.sqrt 2) * Real.sqrt (asgardConditionNumber K μf μg))) ^ m :=
  one_sub_asgardLinearTau_pow_le
    ((asgardConditionNumber_def K μf μg).symm ▸ (one_le_div (mul_pos hμf hμg)).mpr hKμ) m

/-- Dual-step contraction bound `1 / (1 + τ) ≤ 1 - 1 / ((1 + √2) * √κ_F)` whenever `1 ≤ κ_F`. -/
theorem inv_one_add_asgardLinearTau_le {K : E →L[ℝ] F} {μf μg : ℝ}
    (hκ : 1 ≤ asgardConditionNumber K μf μg) :
    1 / (1 + asgardLinearTau K μf μg) ≤
      1 - 1 / ((1 + Real.sqrt 2) * Real.sqrt (asgardConditionNumber K μf μg)) := by
  set κ := asgardConditionNumber K μf μg
  have hsqrt_pos : 0 < Real.sqrt (1 + κ) := Real.sqrt_pos.mpr (by linarith)
  have hinv_eq : 1 / (1 + asgardLinearTau K μf μg) = 1 - 1 / (1 + Real.sqrt (1 + κ)) := by
    rw [asgardLinearTau_def]
    change 1 / (1 + 1 / Real.sqrt (1 + κ)) = 1 - 1 / (1 + Real.sqrt (1 + κ))
    field_simp [hsqrt_pos.ne', (by linarith : 1 + Real.sqrt (1 + κ) ≠ 0)]
    ring
  have h1_le_sqrtκ : 1 ≤ Real.sqrt κ := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hκ
  have hsqrt1_le : Real.sqrt (1 + κ) ≤ Real.sqrt 2 * Real.sqrt κ := by
    rw [← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt (by linarith)
  have hden_le : 1 + Real.sqrt (1 + κ) ≤ (1 + Real.sqrt 2) * Real.sqrt κ := by
    calc 1 + Real.sqrt (1 + κ) ≤ Real.sqrt κ + Real.sqrt 2 * Real.sqrt κ :=
          add_le_add h1_le_sqrtκ hsqrt1_le
      _ = (1 + Real.sqrt 2) * Real.sqrt κ := by ring
  have hdiv_le : 1 / ((1 + Real.sqrt 2) * Real.sqrt κ) ≤ 1 / (1 + Real.sqrt (1 + κ)) :=
    one_div_le_one_div_of_le (by linarith) hden_le
  linarith

/-- Multi-step dual contraction bound
`(1 / (1 + τ)) ^ m ≤ (1 - 1 / ((1 + √2) * √κ_F)) ^ m` for all `m : ℕ` whenever `1 ≤ κ_F`. -/
theorem inv_one_add_asgardLinearTau_pow_le {K : E →L[ℝ] F} {μf μg : ℝ}
    (hκ : 1 ≤ asgardConditionNumber K μf μg) (m : ℕ) :
    (1 / (1 + asgardLinearTau K μf μg)) ^ m ≤
      (1 - 1 / ((1 + Real.sqrt 2) * Real.sqrt (asgardConditionNumber K μf μg))) ^ m := by
  have hτ_pos : 0 < asgardLinearTau K μf μg := by
    rw [asgardLinearTau_def]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  exact pow_le_pow_left₀ (by positivity) (inv_one_add_asgardLinearTau_le hκ) m

/-- Iteration complexity bound `O(√κ_F * log ((A + B) / ε))` to achieve an `ε`-accurate
composite linear convergence residual `(1 - τ) ^ (k - 1) * A + B / (1 + τ) ^ (k - 1) ≤ ε`. -/
theorem asgardLinear_eps_complexity {K : E →L[ℝ] F} {μf μg : ℝ}
    (hκ : 1 ≤ asgardConditionNumber K μf μg) {A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + B) (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hk_log : (1 + Real.sqrt 2) * Real.sqrt (asgardConditionNumber K μf μg) *
      Real.log ((A + B) / ε) ≤ ((k - 1 : ℕ) : ℝ)) :
    (1 - asgardLinearTau K μf μg) ^ (k - 1) * A +
      B / (1 + asgardLinearTau K μf μg) ^ (k - 1) ≤ ε := by
  set τ := asgardLinearTau K μf μg
  set κ := asgardConditionNumber K μf μg
  set M := (1 + Real.sqrt 2) * Real.sqrt κ
  set c := 1 / M
  set m : ℕ := k - 1
  have hm_cast : (m : ℝ) = (k : ℝ) - 1 := by simpa [m] using Nat.cast_sub hk
  have hM_pos : 0 < M :=
    mul_pos (by linarith [Real.sqrt_pos.mpr zero_lt_two])
      (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hκ))
  have hτ_pos : 0 < τ := by
    dsimp only [τ]
    rw [asgardLinearTau_def]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have h1_sub_nn : 0 ≤ 1 - τ := one_sub_asgardLinearTau_nonneg_of_one_le hκ
  have h1_sub_le_inv : 1 - τ ≤ 1 / (1 + τ) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg τ]
  have hinv_le_exp : 1 / (1 + τ) ≤ Real.exp (-c) := by
    have h1 := inv_one_add_asgardLinearTau_le hκ
    have h2 : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
    exact h1.trans h2
  have hexp_pow : (Real.exp (-c)) ^ m = Real.exp (-(c * (m : ℝ))) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hpow1 : (1 - τ) ^ m ≤ Real.exp (-(c * (m : ℝ))) :=
    (pow_le_pow_left₀ h1_sub_nn (h1_sub_le_inv.trans hinv_le_exp) m).trans_eq hexp_pow
  have hpow2 : (1 / (1 + τ)) ^ m ≤ Real.exp (-(c * (m : ℝ))) :=
    (pow_le_pow_left₀ (by positivity) hinv_le_exp m).trans_eq hexp_pow
  have hlog_le : Real.log ((A + B) / ε) ≤ c * (m : ℝ) := by
    have hc_eq : c * (m : ℝ) = (m : ℝ) / M := by
      dsimp only [c]
      rw [one_div, div_eq_inv_mul]
    rw [hc_eq]
    exact (le_div_iff₀ hM_pos).mpr (by linarith)
  have hexp_le : Real.exp (-(c * (m : ℝ))) ≤ ε / (A + B) := by
    have hneg : -(c * (m : ℝ)) ≤ Real.log (ε / (A + B)) := by
      rw [Real.log_div hAB.ne' hε.ne'] at hlog_le
      rw [Real.log_div hε.ne' hAB.ne']
      linarith
    exact (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log (div_pos hε hAB))
  have hcomb : (1 - τ) ^ m * A + B / (1 + τ) ^ m ≤ Real.exp (-(c * (m : ℝ))) * (A + B) := by
    rw [show B / (1 + τ) ^ m = (1 / (1 + τ)) ^ m * B by rw [one_div_pow]; ring]
    calc (1 - τ) ^ m * A + (1 / (1 + τ)) ^ m * B
        ≤ Real.exp (-(c * (m : ℝ))) * A + Real.exp (-(c * (m : ℝ))) * B :=
          add_le_add (mul_le_mul_of_nonneg_right hpow1 hA) (mul_le_mul_of_nonneg_right hpow2 hB)
      _ = Real.exp (-(c * (m : ℝ))) * (A + B) := by ring
  exact hcomb.trans
    ((mul_le_mul_of_nonneg_right hexp_le hAB.le).trans_eq (div_mul_cancel₀ ε hAB.ne'))

/-! ### Initial residual quantities and parameter compatibility -/

/-- Pointwise primal initial residual `R̄_p(x)`. -/
def asgardLinearPrimalInitPoint (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F)
    (μf μg β₀ : ℝ) (x₀ : E) (yTilde₀ yDot : F) (x : E) : ℝ :=
  (1 - asgardLinearTau K μf μg) *
      (smoothedPrimal f g K β₀ yDot x₀ - saddleLagrangian f g K x yTilde₀) +
    ‖K‖ ^ 2 * (asgardLinearTau K μf μg) ^ 2 / (2 * (μg + β₀)) * ‖x₀ - x‖ ^ 2
theorem asgardLinearPrimalInitPoint_def (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F)
    (μf μg β₀ : ℝ) (x₀ : E) (yTilde₀ yDot : F) (x : E) :
    asgardLinearPrimalInitPoint f g K μf μg β₀ x₀ yTilde₀ yDot x =
      (1 - asgardLinearTau K μf μg) *
          (smoothedPrimal f g K β₀ yDot x₀ - saddleLagrangian f g K x yTilde₀) +
        ‖K‖ ^ 2 * (asgardLinearTau K μf μg) ^ 2 / (2 * (μg + β₀)) * ‖x₀ - x‖ ^ 2 := by rfl

/-- Supremum primal-gap initial residual `R̄_p = sup_{x ∈ X} R̄_p(x)` over `X : Set E`. -/
def asgardLinearGapInit (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F)
    (μf μg β₀ : ℝ) (x₀ : E) (yTilde₀ yDot : F) (X : Set E) : ℝ :=
  sSup (asgardLinearPrimalInitPoint f g K μf μg β₀ x₀ yTilde₀ yDot '' X)
theorem asgardLinearGapInit_def (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F)
    (μf μg β₀ : ℝ) (x₀ : E) (yTilde₀ yDot : F) (X : Set E) :
    asgardLinearGapInit f g K μf μg β₀ x₀ yTilde₀ yDot X =
      sSup (asgardLinearPrimalInitPoint f g K μf μg β₀ x₀ yTilde₀ yDot '' X) := by rfl

/-- Saddle-point primal initial residual `R̄_p^⋆ = R̄_p(xStar)`. -/
def asgardLinearPrimalInit (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F)
    (μf μg β₀ : ℝ) (x₀ : E) (yTilde₀ yDot : F) (xStar : E) : ℝ :=
  asgardLinearPrimalInitPoint f g K μf μg β₀ x₀ yTilde₀ yDot xStar
theorem asgardLinearPrimalInit_def (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F)
    (μf μg β₀ : ℝ) (x₀ : E) (yTilde₀ yDot : F) (xStar : E) :
    asgardLinearPrimalInit f g K μf μg β₀ x₀ yTilde₀ yDot xStar =
      asgardLinearPrimalInitPoint f g K μf μg β₀ x₀ yTilde₀ yDot xStar := by rfl

/-- First ASGARD+ parameter inequality at step `j ≥ 1` for constant step size
`τ = asgardLinearTau K μf μg` when `0 < μf`, `0 < μg`, and `0 < β₀`. -/
theorem asgardLinearTau_param_cond_one (K : E →L[ℝ] F) {μf μg β₀ : ℝ}
    (hμf : 0 < μf) (hμg : 0 < μg) (hβ₀ : 0 < β₀) {j : ℕ} (hj : 1 ≤ j) :
    asgardL K μg (fun _ ↦ asgardLinearTau K μf μg) β₀ j * (asgardLinearTau K μf μg) ^ 2 ≤
      (asgardL K μg (fun _ ↦ asgardLinearTau K μf μg) β₀ (j - 1) + μf) *
          (1 - asgardLinearTau K μf μg) * (asgardLinearTau K μf μg) ^ 2 +
        μf * (1 - asgardLinearTau K μf μg) * asgardLinearTau K μf μg := by
  rcases j with _ | m; · exact absurd hj (by omega)
  simp only [Nat.add_sub_cancel]
  set τ := asgardLinearTau K μf μg
  have hτ_pos : 0 < τ := asgardLinearTau_pos K hμf hμg
  set βm := asgardBeta (fun _ ↦ τ) β₀ m
  have hβm : 0 < βm := asgardBeta_pos hβ₀ (fun _ ↦ by linarith) m
  have hL_succ : asgardL K μg (fun _ ↦ τ) β₀ (m + 1) = ‖K‖ ^ 2 / (μg + βm / (1 + τ)) := by
    rw [asgardL_def, asgardBeta_succ]
  have hprod_id : ‖K‖ ^ 2 * τ ^ 2 = μf * μg * (1 - τ ^ 2) := mul_asgardLinearTau_sq K hμf hμg
  have hμf_term : μf * (1 - τ) * τ ^ 2 + μf * (1 - τ) * τ = ‖K‖ ^ 2 / μg * τ ^ 3 := by
    calc μf * (1 - τ) * τ ^ 2 + μf * (1 - τ) * τ
        = (μf * μg * (1 - τ ^ 2)) / μg * τ := by field_simp [hμg.ne']; ring
      _ = ‖K‖ ^ 2 / μg * τ ^ 3 := by rw [← hprod_id]; ring
  have hfrac : 1 / (μg + βm / (1 + τ)) ≤ (1 - τ) / (μg + βm) + τ / μg := by
    have hden1 : 0 < 1 + τ := by linarith
    have hden2 : 0 < μg + βm / (1 + τ) := by positivity
    have hden3 : 0 < μg + βm := by linarith
    rw [show 1 / (μg + βm / (1 + τ)) = (1 + τ) / ((1 + τ) * μg + βm) by
          field_simp [hden1.ne', hden2.ne'],
        show (1 - τ) / (μg + βm) + τ / μg = (μg + τ * βm) / ((μg + βm) * μg) by
          field_simp [hden3.ne', hμg.ne']; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (μg + τ * βm) * ((1 + τ) * μg + βm) - (1 + τ) * ((μg + βm) * μg) =
        τ ^ 2 * μg * βm + τ * βm ^ 2 := by ring
    linarith [show 0 ≤ τ ^ 2 * μg * βm + τ * βm ^ 2 by positivity]
  have hL_bound : asgardL K μg (fun _ ↦ τ) β₀ (m + 1) ≤
      (1 - τ) * asgardL K μg (fun _ ↦ τ) β₀ m + τ * (‖K‖ ^ 2 / μg) := by
    rw [hL_succ, asgardL_def K μg (fun _ ↦ τ) β₀ m]
    calc ‖K‖ ^ 2 / (μg + βm / (1 + τ)) = ‖K‖ ^ 2 * (1 / (μg + βm / (1 + τ))) := by ring
      _ ≤ ‖K‖ ^ 2 * ((1 - τ) / (μg + βm) + τ / μg) :=
          mul_le_mul_of_nonneg_left hfrac (sq_nonneg ‖K‖)
      _ = (1 - τ) * (‖K‖ ^ 2 / (μg + βm)) + τ * (‖K‖ ^ 2 / μg) := by ring
  linarith [mul_le_mul_of_nonneg_right hL_bound (sq_nonneg τ)]

/-- Second ASGARD+ parameter inequality at step `j ≥ 1` for constant step size
`τ = asgardLinearTau K μf μg` when `0 < μf`, `0 < μg`, and `0 < β₀`. -/
theorem asgardLinearTau_param_cond_two (K : E →L[ℝ] F) {μf μg β₀ : ℝ}
    (hμf : 0 < μf) (hμg : 0 < μg) (hβ₀ : 0 < β₀) {j : ℕ} (hj : 1 ≤ j) :
    (asgardL K μg (fun _ ↦ asgardLinearTau K μf μg) β₀ (j - 1) + μf) *
        asgardL K μg (fun _ ↦ asgardLinearTau K μf μg) β₀ j * (asgardLinearTau K μf μg) ^ 2 ≤
      (asgardL K μg (fun _ ↦ asgardLinearTau K μf μg) β₀ (j - 1) + μf) *
          (asgardL K μg (fun _ ↦ asgardLinearTau K μf μg) β₀ j + μf) *
          asgardLinearTau K μf μg * (asgardLinearTau K μf μg) ^ 2 +
        (asgardL K μg (fun _ ↦ asgardLinearTau K μf μg) β₀ j + μf) ^ 2 *
          (asgardLinearTau K μf μg) ^ 2 := by
  rcases j with _ | m; · exact absurd hj (by omega)
  simp only [Nat.add_sub_cancel]
  set τ := asgardLinearTau K μf μg
  have hτ_pos : 0 < τ := asgardLinearTau_pos K hμf hμg
  have hβm : 0 < asgardBeta (fun _ ↦ τ) β₀ m := asgardBeta_pos hβ₀ (fun _ ↦ by linarith) m
  have hβ_succ : 0 < asgardBeta (fun _ ↦ τ) β₀ (m + 1) :=
    asgardBeta_pos hβ₀ (fun _ ↦ by linarith) (m + 1)
  have hLm_nn := asgardL_nonneg_of_add_nonneg K (add_nonneg hμg.le hβm.le)
  have hLs_nn := asgardL_nonneg_of_add_nonneg K (add_nonneg hμg.le hβ_succ.le)
  have hL_mono := asgardL_le_asgardL_succ K hμg.le hβm hτ_pos.le
  have hsq : (asgardL K μg (fun _ ↦ τ) β₀ m + μf) * asgardL K μg (fun _ ↦ τ) β₀ (m + 1) ≤
      (asgardL K μg (fun _ ↦ τ) β₀ (m + 1) + μf) ^ 2 := by nlinarith
  have hextra : 0 ≤ (asgardL K μg (fun _ ↦ τ) β₀ m + μf) *
      (asgardL K μg (fun _ ↦ τ) β₀ (m + 1) + μf) * τ * τ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg τ)]

/-- Combined ASGARD+ parameter compatibility at step `j ≥ 1` for `τ = asgardLinearTau K μf μg`. -/
theorem asgardLinearTau_param_cond (K : E →L[ℝ] F) {μf μg β₀ : ℝ}
    (hμf : 0 < μf) (hμg : 0 < μg) (hβ₀ : 0 < β₀) {j : ℕ} (hj : 1 ≤ j) :
    asgardL K μg (fun _ ↦ asgardLinearTau K μf μg) β₀ j * (asgardLinearTau K μf μg) ^ 2 ≤
      (asgardL K μg (fun _ ↦ asgardLinearTau K μf μg) β₀ (j - 1) + μf) *
          (1 - asgardLinearTau K μf μg) * (asgardLinearTau K μf μg) ^ 2 +
        μf * (1 - asgardLinearTau K μf μg) * asgardLinearTau K μf μg ∧
    (asgardL K μg (fun _ ↦ asgardLinearTau K μf μg) β₀ (j - 1) + μf) *
        asgardL K μg (fun _ ↦ asgardLinearTau K μf μg) β₀ j * (asgardLinearTau K μf μg) ^ 2 ≤
      (asgardL K μg (fun _ ↦ asgardLinearTau K μf μg) β₀ (j - 1) + μf) *
          (asgardL K μg (fun _ ↦ asgardLinearTau K μf μg) β₀ j + μf) *
          asgardLinearTau K μf μg * (asgardLinearTau K μf μg) ^ 2 +
        (asgardL K μg (fun _ ↦ asgardLinearTau K μf μg) β₀ j + μf) ^ 2 *
          (asgardLinearTau K μf μg) ^ 2 :=
  ⟨asgardLinearTau_param_cond_one K hμf hμg hβ₀ hj,
    asgardLinearTau_param_cond_two K hμf hμg hβ₀ hj⟩

end ConditionNumberAndStepSize

/-! ### Boundedness of the primal initial residual on bounded subsets -/

section GapInitBddAbove

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- When `f ∈ Γ₀(E)`, `0 < μf`, `0 < μg`, `0 < β₀`, and `X ⊆ dom(f)` is bounded,
`asgardLinearPrimalInitPoint f g K μf μg β₀ x₀ yTilde₀ yDot '' X` is bounded above. -/
theorem bddAbove_image_asgardLinearPrimalInitPoint
    {f : E → EReal} (hf : VariationalAnalysis.InGamma0 f) (g : F → EReal) (K : E →L[ℝ] F)
    {μf μg β₀ : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) (hβ₀ : 0 < β₀)
    (x₀ : E) (yTilde₀ yDot : F) {X : Set E} (hXb : IsBounded X)
    (hX_dom : X ⊆ {x : E | f x ≠ ⊤}) :
    BddAbove (asgardLinearPrimalInitPoint f g K μf μg β₀ x₀ yTilde₀ yDot '' X) := by
  obtain ⟨z₀, hz₀⟩ := hf.fenchelConjugate.exists_ne_top
  obtain ⟨rX, hrX⟩ := hXb.subset_closedBall (0 : E)
  set M : ℝ := max rX 0
  have hM_nn : 0 ≤ M := le_max_right rX 0
  set τ := asgardLinearTau K μf μg
  have h1_sub_nn : 0 ≤ 1 - τ := sub_nonneg.mpr (asgardLinearTau_le_one K hμf hμg)
  have hcoef_nn : 0 ≤ ‖K‖ ^ 2 * τ ^ 2 / (2 * (μg + β₀)) :=
    div_nonneg (mul_nonneg (sq_nonneg ‖K‖) (sq_nonneg τ))
      (mul_pos zero_lt_two (add_pos hμg hβ₀)).le
  refine ⟨(1 - τ) * (smoothedPrimal f g K β₀ yDot x₀ +
      (TauCeti.fenchelConjugate (innerₗ E) f z₀).toReal + M * ‖z₀‖ + ‖K‖ * M * ‖yTilde₀‖ +
      (TauCeti.fenchelConjugate (innerₗ F) g yTilde₀).toReal) +
    ‖K‖ ^ 2 * τ ^ 2 / (2 * (μg + β₀)) * (‖x₀‖ + M) ^ 2, ?_⟩
  rintro _ ⟨x, hxX, rfl⟩
  have hx_norm : ‖x‖ ≤ M := (mem_closedBall_zero_iff.mp (hrX hxX)).trans (le_max_left rX 0)
  have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ E) (hX_dom hxX) hz₀
  rw [innerₗ_apply_apply] at hfy
  have hxz₀ : -⟪x, z₀⟫ ≤ M * ‖z₀‖ := by
    calc -⟪x, z₀⟫ = ⟪x, -z₀⟫ := (inner_neg_right x z₀).symm
      _ ≤ ‖x‖ * ‖-z₀‖ := real_inner_le_norm x (-z₀)
      _ = ‖x‖ * ‖z₀‖ := by rw [norm_neg]
      _ ≤ M * ‖z₀‖ := mul_le_mul_of_nonneg_right hx_norm (norm_nonneg z₀)
  have hKy : -⟪K x, yTilde₀⟫ ≤ ‖K‖ * M * ‖yTilde₀‖ := by
    calc -⟪K x, yTilde₀⟫ = ⟪K (-x), yTilde₀⟫ := by rw [map_neg, inner_neg_left]
      _ ≤ (‖K‖ * ‖-x‖) * ‖yTilde₀‖ := (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (K.le_opNorm (-x)) (norm_nonneg yTilde₀))
      _ = ‖K‖ * ‖x‖ * ‖yTilde₀‖ := by rw [norm_neg, mul_assoc]
      _ ≤ ‖K‖ * M * ‖yTilde₀‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx_norm (norm_nonneg K)) (norm_nonneg yTilde₀)
  have hlag_bound : smoothedPrimal f g K β₀ yDot x₀ - saddleLagrangian f g K x yTilde₀ ≤
      smoothedPrimal f g K β₀ yDot x₀ + (TauCeti.fenchelConjugate (innerₗ E) f z₀).toReal +
        M * ‖z₀‖ + ‖K‖ * M * ‖yTilde₀‖ +
        (TauCeti.fenchelConjugate (innerₗ F) g yTilde₀).toReal := by
    rw [saddleLagrangian_apply]; linarith
  have hdist_sq : ‖x₀ - x‖ ^ 2 ≤ (‖x₀‖ + M) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le x₀ x).trans (by linarith)) 2
  rw [asgardLinearPrimalInitPoint_def]
  exact add_le_add (mul_le_mul_of_nonneg_left hlag_bound h1_sub_nn)
    (mul_le_mul_of_nonneg_left hdist_sq hcoef_nn)

/-- Pointwise bound `R̄_p(x) ≤ R̄_p` for `x ∈ X` whenever `X ⊆ dom(f)` is bounded. -/
theorem asgardLinearPrimalInitPoint_le_asgardLinearGapInit
    {f : E → EReal} (hf : VariationalAnalysis.InGamma0 f) (g : F → EReal) (K : E →L[ℝ] F)
    {μf μg β₀ : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) (hβ₀ : 0 < β₀)
    (x₀ : E) (yTilde₀ yDot : F) {X : Set E} (hXb : IsBounded X)
    (hX_dom : X ⊆ {x : E | f x ≠ ⊤}) {x : E} (hx : x ∈ X) :
    asgardLinearPrimalInitPoint f g K μf μg β₀ x₀ yTilde₀ yDot x ≤
      asgardLinearGapInit f g K μf μg β₀ x₀ yTilde₀ yDot X := by
  rw [asgardLinearGapInit_def]
  exact le_csSup
    (bddAbove_image_asgardLinearPrimalInitPoint hf g K hμf hμg hβ₀ x₀ yTilde₀ yDot hXb hX_dom)
    ⟨x, hx, rfl⟩

end GapInitBddAbove

/-! ### Dual initial residual and linear convergence bounds -/

private lemma bddAbove_norm_sub_sq_image {G : Type*} [NormedAddCommGroup G] (yDot : G)
    {Y : Set G} (hYb : IsBounded Y) : BddAbove ((fun y ↦ ‖yDot - y‖ ^ 2) '' Y) := by
  obtain ⟨rY, hrY⟩ := hYb.subset_closedBall yDot
  refine ⟨(max rY 0) ^ 2, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by rw [norm_sub_rev]; exact (mem_closedBall_iff_norm.mp (hrY hy)).trans (le_max_left _ _)) 2

private lemma erealGapFunc_eq_coe_gapFunc_of_forall_le {G₁ G₂ : Type*} [NormedAddCommGroup G₁]
    [InnerProductSpace ℝ G₁] [NormedAddCommGroup G₂] [InnerProductSpace ℝ G₂]
    (f : G₁ → EReal) (g : G₂ → EReal) (K : G₁ →L[ℝ] G₂) {X : Set G₁} {Y : Set G₂}
    (hX : X.Nonempty) (hY : Y.Nonempty) (x : G₁) (y : G₂) {B : ℝ}
    (hB : ∀ xTilde ∈ X, ∀ yTilde ∈ Y,
      saddleLagrangian f g K x yTilde - saddleLagrangian f g K xTilde y ≤ B) :
    erealGapFunc f g K X Y x y = (gapFunc f g K X Y x y : EReal) := by
  have hBddS : BddAbove {r : ℝ | ∃ xTilde ∈ X, ∃ yTilde ∈ Y,
      r = saddleLagrangian f g K x yTilde - saddleLagrangian f g K xTilde y} :=
    ⟨B, by rintro r ⟨x', hx', y', hy', rfl⟩; exact hB x' hx' y' hy'⟩
  have hmem_le {x' : G₁} (hx' : x' ∈ X) {y' : G₂} (hy' : y' ∈ Y) :
      ((saddleLagrangian f g K x y' - saddleLagrangian f g K x' y : ℝ) : EReal) ≤
        erealGapFunc f g K X Y x y := by
    rw [erealGapFunc_def]
    exact le_trans
      (le_biSup (fun w ↦ ((saddleLagrangian f g K x w -
        saddleLagrangian f g K x' y : ℝ) : EReal)) hy')
      (le_biSup (fun z ↦ ⨆ w ∈ Y, ((saddleLagrangian f g K x w -
        saddleLagrangian f g K z y : ℝ) : EReal)) hx')
  refine le_antisymm ?_ ?_
  · rw [erealGapFunc_def, gapFunc_def]
    exact iSup₂_le fun x' hx' ↦ iSup₂_le fun y' hy' ↦
      EReal.coe_le_coe_iff.mpr (le_csSup hBddS ⟨x', hx', y', hy', rfl⟩)
  · obtain ⟨x₁, hx₁⟩ := hX; obtain ⟨y₁, hy₁⟩ := hY
    have hne_bot : erealGapFunc f g K X Y x y ≠ ⊥ :=
      ne_bot_of_gt (lt_of_lt_of_le (EReal.coe_ne_bot _).bot_lt (hmem_le hx₁ hy₁))
    have hle_B : erealGapFunc f g K X Y x y ≤ (B : EReal) := by
      rw [erealGapFunc_def]
      exact iSup₂_le fun x' hx' ↦ iSup₂_le fun y' hy' ↦ EReal.coe_le_coe_iff.mpr (hB x' hx' y' hy')
    have hne_top : erealGapFunc f g K X Y x y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top B) hle_B
    rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff, gapFunc_def]
    refine csSup_le ⟨_, x₁, hx₁, y₁, hy₁, rfl⟩ ?_
    rintro r ⟨x', hx', y', hy', rfl⟩
    have hxy := hmem_le hx' hy'
    rwa [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hxy

section LinearConvergence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Repaired dual initial residual `R̄_d^⋆`. -/
def asgardLinearDualInit (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F)
    (μf μg β₀ : ℝ) (x₀ : E) (yTilde₀ yDot : F) (MfStar : ℝ) : ℝ :=
  (1 - asgardLinearTau K μf μg) *
      (smoothedPrimal f g K β₀ yDot x₀ + (dualObj f g K yTilde₀).toReal) +
    ‖K‖ ^ 2 * (asgardLinearTau K μf μg) ^ 2 / (2 * (μg + β₀)) * (‖x₀‖ + MfStar) ^ 2
theorem asgardLinearDualInit_def (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F)
    (μf μg β₀ : ℝ) (x₀ : E) (yTilde₀ yDot : F) (MfStar : ℝ) :
    asgardLinearDualInit f g K μf μg β₀ x₀ yTilde₀ yDot MfStar =
      (1 - asgardLinearTau K μf μg) *
          (smoothedPrimal f g K β₀ yDot x₀ + (dualObj f g K yTilde₀).toReal) +
        ‖K‖ ^ 2 * (asgardLinearTau K μf μg) ^ 2 / (2 * (μg + β₀)) * (‖x₀‖ + MfStar) ^ 2 := by rfl

/-- Initial `k = 1` Lyapunov bound `𝒱_1(x) ≤ R̄_p(x)` for `τ = asgardLinearTau K μf μg`. -/
theorem asgardLyapunov_one_asgardLinearTau_le
    {f : E → EReal} {g : F → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ} (hμf : 0 < μf)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 < μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {x : E} (hx : f x ≠ ⊤) :
    asgardLyapunov f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot 1 x ≤
      asgardLinearPrimalInitPoint f g K μf μg β₀ x₀ yTilde₀ yDot x := by
  have h1 := asgardLyapunov_one_le (τ := fun _ ↦ asgardLinearTau K μf μg)
    hf hg hK hμf.le hf_sc hμg.le hg_sc hβ₀ (asgardLinearTau_mem_Ioc K hμf hμg) hx₀ hyTilde₀ yDot hx
  rw [asgardL_zero] at h1; rw [asgardLinearPrimalInitPoint_def]
  have hcoef : ‖K‖ ^ 2 / (μg + β₀) * (asgardLinearTau K μf μg) ^ 2 / 2 =
      ‖K‖ ^ 2 * (asgardLinearTau K μf μg) ^ 2 / (2 * (μg + β₀)) := by
    field_simp [(add_pos hμg hβ₀).ne']
  rwa [hcoef] at h1

/-- Multi-step linear Lyapunov contraction `𝒱_k(x) ≤ (1 - τ) ^ (k - 1) * R̄_p(x)` for `1 ≤ k` and
`x ∈ dom(f)` under primal and dual strong convexity (`0 < μf`, `0 < μg`). -/
theorem asgardLyapunov_asgardLinearTau_le
    {f : E → EReal} {g : F → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ} (hμf : 0 < μf)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 < μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) {x : E} (hx : f x ≠ ⊤) :
    asgardLyapunov f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot k x ≤
      (1 - asgardLinearTau K μf μg) ^ (k - 1) *
        asgardLinearPrimalInitPoint f g K μf μg β₀ x₀ yTilde₀ yDot x := by
  set τ := asgardLinearTau K μf μg
  have hτ_mem : τ ∈ Set.Ioc 0 1 := asgardLinearTau_mem_Ioc K hμf hμg
  have hmulti := asgardLyapunov_le_stepProdOneSub_mul_one hf hg hK hμf.le hf_sc hμg.le hg_sc hβ₀ hk
    (fun _ _ ↦ hτ_mem) x₀ hyTilde₀ yDot
    (fun _ h1j _ ↦ asgardLinearTau_param_cond_one K hμf hμg hβ₀ h1j)
    (fun _ h1j _ ↦ asgardLinearTau_param_cond_two K hμf hμg hβ₀ h1j) hx
  rw [stepProdOneSub_const_one_pred τ hk] at hmulti
  exact hmulti.trans (mul_le_mul_of_nonneg_left
    (asgardLyapunov_one_asgardLinearTau_le hf hg hK hμf hf_sc hμg hg_sc hβ₀ hx₀ hyTilde₀ yDot hx)
    (pow_nonneg (sub_nonneg.mpr hτ_mem.2) (k - 1)))

/-- Pointwise linear saddle-Lagrangian estimate
`ℒ(x^k, y) - ℒ(x, ỹ^k) ≤ (1 - τ) ^ (k - 1) * R̄_p(x) +
β₀ / (2 * (1 + τ) ^ (k - 1)) * ‖yDot - y‖ ^ 2` for `1 ≤ k`, `x ∈ dom(f)`, and `y ∈ dom(g⋆)`. -/
theorem saddleLagrangian_sub_asgardLinearTau_le
    {f : E → EReal} {g : F → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ} (hμf : 0 < μf)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 < μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) {x : E} (hx : f x ≠ ⊤)
    {y : F} (hy : TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤) :
    saddleLagrangian f g K
        (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot k).x y -
      saddleLagrangian f g K x
        (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot k).yTilde ≤
      (1 - asgardLinearTau K μf μg) ^ (k - 1) *
          asgardLinearPrimalInitPoint f g K μf μg β₀ x₀ yTilde₀ yDot x +
        β₀ / (2 * (1 + asgardLinearTau K μf μg) ^ (k - 1)) * ‖yDot - y‖ ^ 2 := by
  set τ := asgardLinearTau K μf μg
  have hτ_pos : 0 < τ := asgardLinearTau_pos K hμf hμg
  have hβ : 0 < asgardBeta (fun _ ↦ τ) β₀ (k - 1) :=
    asgardBeta_pos hβ₀ (fun _ ↦ by linarith) (k - 1)
  have hconv := saddleLagrangian_sub_le_asgardLyapunov_add f hg K hμf.le hμg.le x₀ yTilde₀ yDot
    hβ x hy
  have hlyap := asgardLyapunov_asgardLinearTau_le hf hg hK hμf hf_sc hμg hg_sc hβ₀ hx₀ hyTilde₀
    yDot hk hx
  have hβ_eq : asgardBeta (fun _ ↦ τ) β₀ (k - 1) / 2 = β₀ / (2 * (1 + τ) ^ (k - 1)) := by
    rw [asgardBeta_const, div_div, mul_comm _ 2]
  rw [hβ_eq, norm_sub_rev y yDot] at hconv; linarith

/-- **Linear convergence of the restricted primal-dual gap function** on nonempty bounded subsets
`X ⊆ dom(f)` and `Y ⊆ dom(g⋆)` for `1 ≤ k`:
`G_{X × Y}(x^k, ỹ^k) ≤ (1 - τ) ^ (k - 1) * R̄_p +
β₀ / (2 * (1 + τ) ^ (k - 1)) * sup_{y ∈ Y} ‖yDot - y‖ ^ 2`. -/
theorem gapFunc_asgardLinearTau_le
    {f : E → EReal} {g : F → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ} (hμf : 0 < μf)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 < μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤) (yDot : F)
    {k : ℕ} (hk : 1 ≤ k) {X : Set E} {Y : Set F} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXb : IsBounded X) (hYb : IsBounded Y) (hX_dom : X ⊆ {x : E | f x ≠ ⊤})
    (hY_dom : Y ⊆ {y : F | TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤}) :
    gapFunc f g K X Y
        (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot k).x
        (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot k).yTilde ≤
      (1 - asgardLinearTau K μf μg) ^ (k - 1) *
          asgardLinearGapInit f g K μf μg β₀ x₀ yTilde₀ yDot X +
        β₀ / (2 * (1 + asgardLinearTau K μf μg) ^ (k - 1)) *
          sSup ((fun y ↦ ‖yDot - y‖ ^ 2) '' Y) := by
  set τ := asgardLinearTau K μf μg
  have hτ_mem : τ ∈ Set.Ioc 0 1 := asgardLinearTau_mem_Ioc K hμf hμg
  have hpow_nn : 0 ≤ (1 - τ) ^ (k - 1) := pow_nonneg (sub_nonneg.mpr hτ_mem.2) (k - 1)
  have hβ_coef_nn : 0 ≤ β₀ / (2 * (1 + τ) ^ (k - 1)) :=
    div_nonneg hβ₀.le (mul_nonneg zero_le_two (pow_nonneg (by linarith [hτ_mem.1]) (k - 1)))
  have hBddY := bddAbove_norm_sub_sq_image yDot hYb
  refine gapFunc_le_of_forall_le hX hY fun x hx y hy ↦ ?_
  have hpt := saddleLagrangian_sub_asgardLinearTau_le hf hg hK hμf hf_sc hμg hg_sc hβ₀ hx₀
    hyTilde₀ yDot hk (hX_dom hx) (hY_dom hy)
  exact hpt.trans (add_le_add
    (mul_le_mul_of_nonneg_left (asgardLinearPrimalInitPoint_le_asgardLinearGapInit hf g K hμf hμg
      hβ₀ x₀ yTilde₀ yDot hXb hX_dom hx) hpow_nn)
    (mul_le_mul_of_nonneg_left (le_csSup hBddY ⟨y, hy, rfl⟩) hβ_coef_nn))

/-- Extended-real restricted gap function linear convergence bound over nonempty bounded subsets
`X ⊆ dom(f)` and `Y ⊆ dom(g⋆)` for `1 ≤ k`, together with exact agreement
`erealGapFunc = (gapFunc : EReal)`. -/
theorem erealGapFunc_asgardLinearTau_le
    {f : E → EReal} {g : F → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ} (hμf : 0 < μf)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 < μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤) (yDot : F)
    {k : ℕ} (hk : 1 ≤ k) {X : Set E} {Y : Set F} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXb : IsBounded X) (hYb : IsBounded Y) (hX_dom : X ⊆ {x : E | f x ≠ ⊤})
    (hY_dom : Y ⊆ {y : F | TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤}) :
    erealGapFunc f g K X Y
        (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot k).x
        (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot k).yTilde =
      (gapFunc f g K X Y
          (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot k).x
          (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot k).yTilde :
        EReal) ∧
    erealGapFunc f g K X Y
        (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot k).x
        (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot k).yTilde ≤
      (((1 - asgardLinearTau K μf μg) ^ (k - 1) *
          asgardLinearGapInit f g K μf μg β₀ x₀ yTilde₀ yDot X +
        β₀ / (2 * (1 + asgardLinearTau K μf μg) ^ (k - 1)) *
          sSup ((fun y ↦ ‖yDot - y‖ ^ 2) '' Y) : ℝ) : EReal) := by
  have hτ_mem : asgardLinearTau K μf μg ∈ Set.Ioc 0 1 := asgardLinearTau_mem_Ioc K hμf hμg
  have hpow_nn : 0 ≤ (1 - asgardLinearTau K μf μg) ^ (k - 1) :=
    pow_nonneg (sub_nonneg.mpr hτ_mem.2) (k - 1)
  have hβ_coef_nn : 0 ≤ β₀ / (2 * (1 + asgardLinearTau K μf μg) ^ (k - 1)) :=
    div_nonneg hβ₀.le (mul_nonneg zero_le_two (pow_nonneg (by linarith [hτ_mem.1]) (k - 1)))
  have hBddY := bddAbove_norm_sub_sq_image yDot hYb
  have heq := erealGapFunc_eq_coe_gapFunc_of_forall_le f g K hX hY
    (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot k).x
    (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot k).yTilde
    (fun x hx y hy ↦ (saddleLagrangian_sub_asgardLinearTau_le hf hg hK hμf hf_sc hμg hg_sc hβ₀
      hx₀ hyTilde₀ yDot hk (hX_dom hx) (hY_dom hy)).trans (add_le_add
        (mul_le_mul_of_nonneg_left (asgardLinearPrimalInitPoint_le_asgardLinearGapInit hf g K hμf
          hμg hβ₀ x₀ yTilde₀ yDot hXb hX_dom hx) hpow_nn)
        (mul_le_mul_of_nonneg_left (le_csSup hBddY ⟨y, hy, rfl⟩) hβ_coef_nn)))
  refine ⟨heq, heq.trans_le (EReal.coe_le_coe_iff.mpr ?_)⟩
  exact gapFunc_asgardLinearTau_le hf hg hK hμf hf_sc hμg hg_sc hβ₀ hx₀ hyTilde₀ yDot hk
    hX hY hXb hYb hX_dom hY_dom

/-- **Linear convergence of the last-iterate primal objective residual**: under `0 < μf`,
`0 < μg`, a saddle point `(xStar, yStar)`, and `Mg`-Lipschitz continuity of `g` on `dom(g)`,
for all `1 ≤ k`, `F(x^k) ≠ ⊤` and
`F(x^k) - F⋆ ≤ (1 - τ) ^ (k - 1) * R̄_p^⋆ + β₀ / (2 * (1 + τ) ^ (k - 1)) * (‖yDot‖ + Mg) ^ 2`. -/
theorem toReal_primalObj_sub_primalOptVal_asgardLinearTau_le
    {f : E → EReal} {g : F → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ} (hμf : 0 < μf)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 < μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    {Mg : ℝ≥0} (hg_Lip : LipschitzOnWith Mg (fun u ↦ (g u).toReal) {u : F | g u ≠ ⊤})
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) :
    primalObj f g K
        (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot k).x ≠ ⊤ ∧
      (primalObj f g K (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀
          yDot k).x).toReal - (primalOptVal f g K).toReal ≤
        (1 - asgardLinearTau K μf μg) ^ (k - 1) *
            asgardLinearPrimalInit f g K μf μg β₀ x₀ yTilde₀ yDot xStar +
          β₀ / (2 * (1 + asgardLinearTau K μf μg) ^ (k - 1)) * (‖yDot‖ + (Mg : ℝ)) ^ 2 := by
  set τ := asgardLinearTau K μf μg
  have hτ_mem : τ ∈ Set.Ioc 0 1 := asgardLinearTau_mem_Ioc K hμf hμg
  have hg_fin : ∀ u : F, g u ≠ ⊤ :=
    apply_ne_top_of_isStronglyConvexWith_fenchelConjugate hg hμg hg_sc
  have hg_dom : {u : F | g u ≠ ⊤} = Set.univ := Set.eq_univ_of_forall hg_fin
  have hg_Lip_univ : LipschitzWith Mg (fun u ↦ (g u).toReal) :=
    lipschitzOnWith_univ.mp (hg_dom ▸ hg_Lip)
  have hβ : 0 < asgardBeta (fun _ ↦ τ) β₀ (k - 1) :=
    asgardBeta_pos hβ₀ (fun _ ↦ by linarith [hτ_mem.1]) (k - 1)
  have hxk := asgardState_x_ne_top hf g hK μf hμg.le hβ₀ (fun _ ↦ hτ_mem) hx₀ yTilde₀ yDot k
  have hyTilde := asgardState_yTilde_ne_top f hg K μf μg hβ₀ (fun _ ↦ hτ_mem) x₀ hyTilde₀ yDot k
  obtain ⟨hpr_top, hopt_eq, hpr_le⟩ := toReal_primalObj_sub_le_asgardLyapunov_add hf hg K
    hμf.le hμg.le hg_fin hg_Lip_univ hsp x₀ yTilde₀ yDot hβ hxk hyTilde
  have hlyap := asgardLyapunov_asgardLinearTau_le hf hg hK hμf hf_sc hμg hg_sc hβ₀ hx₀ hyTilde₀
    yDot hk (isSaddlePoint_iff.mp hsp).1
  have hβ_eq : asgardBeta (fun _ ↦ τ) β₀ (k - 1) / 2 = β₀ / (2 * (1 + τ) ^ (k - 1)) := by
    rw [asgardBeta_const, div_div, mul_comm _ 2]
  refine ⟨hpr_top, ?_⟩
  rw [hopt_eq, asgardLinearPrimalInit_def]; rw [hβ_eq] at hpr_le; linarith

/-- Global `LipschitzWith` specialization of
`toReal_primalObj_sub_primalOptVal_asgardLinearTau_le`. -/
theorem toReal_primalObj_sub_primalOptVal_asgardLinearTau_le_of_lipschitzWith
    {f : E → EReal} {g : F → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ} (hμf : 0 < μf)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 < μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    {Mg : ℝ≥0} (hg_Lip : LipschitzWith Mg (fun u ↦ (g u).toReal)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) {yTilde₀ : F}
    (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤) (yDot : F) {k : ℕ} (hk : 1 ≤ k) :
    primalObj f g K
        (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot k).x ≠ ⊤ ∧
      (primalObj f g K (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀
          yDot k).x).toReal - (primalOptVal f g K).toReal ≤
        (1 - asgardLinearTau K μf μg) ^ (k - 1) *
            asgardLinearPrimalInit f g K μf μg β₀ x₀ yTilde₀ yDot xStar +
          β₀ / (2 * (1 + asgardLinearTau K μf μg) ^ (k - 1)) * (‖yDot‖ + (Mg : ℝ)) ^ 2 :=
  toReal_primalObj_sub_primalOptVal_asgardLinearTau_le hf hg hK hμf hf_sc hμg hg_sc hsp
    hg_Lip.lipschitzOnWith hβ₀ hx₀ hyTilde₀ yDot hk

/-- **Linear convergence of the averaged-iterate dual objective residual**: under `0 < μf`,
`0 < μg`, a saddle point `(xStar, yStar)`, and `MfStar`-Lipschitz continuity of `f⋆` on `dom(f⋆)`,
for all `1 ≤ k`, `D(ỹ^k) ≠ ⊤` and
`D(ỹ^k) - D⋆ ≤ (1 - τ) ^ (k - 1) * R̄_d^⋆ + β₀ * ‖yDot - yStar‖ ^ 2 / (2 * (1 + τ) ^ (k - 1))`. -/
theorem toReal_dualObj_sub_dualOptVal_asgardLinearTau_le
    {f : E → EReal} {g : F → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ} (hμf : 0 < μf)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 < μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    {MfStar : ℝ≥0} (hfc_Lip : LipschitzOnWith MfStar
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) f z).toReal)
      {z : E | TauCeti.fenchelConjugate (innerₗ E) f z ≠ ⊤})
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) :
    dualObj f g K (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀
        yDot k).yTilde ≠ ⊤ ∧
      (dualObj f g K (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀
          yDot k).yTilde).toReal - (dualOptVal f g K).toReal ≤
        (1 - asgardLinearTau K μf μg) ^ (k - 1) *
            asgardLinearDualInit f g K μf μg β₀ x₀ yTilde₀ yDot (MfStar : ℝ) +
          β₀ * ‖yDot - yStar‖ ^ 2 / (2 * (1 + asgardLinearTau K μf μg) ^ (k - 1)) := by
  set τ := asgardLinearTau K μf μg
  have hτ_mem : τ ∈ Set.Ioc 0 1 := asgardLinearTau_mem_Ioc K hμf hμg
  have hfc_fin : ∀ z : E, TauCeti.fenchelConjugate (innerₗ E) f z ≠ ⊤ :=
    fenchelConjugate_ne_top_of_isStronglyConvexWith hf hμf hf_sc
  have hfc_dom : {z : E | TauCeti.fenchelConjugate (innerₗ E) f z ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall hfc_fin
  have hfc_Lip_univ : LipschitzWith MfStar
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) f z).toReal) :=
    lipschitzOnWith_univ.mp (hfc_dom ▸ hfc_Lip)
  have hβ : 0 < asgardBeta (fun _ ↦ τ) β₀ (k - 1) :=
    asgardBeta_pos hβ₀ (fun _ ↦ by linarith [hτ_mem.1]) (k - 1)
  have hxk := asgardState_x_ne_top hf g hK μf hμg.le hβ₀ (fun _ ↦ hτ_mem) hx₀ yTilde₀ yDot k
  have hyTilde := asgardState_yTilde_ne_top f hg K μf μg hβ₀ (fun _ ↦ hτ_mem) x₀ hyTilde₀ yDot k
  obtain ⟨hd_top, hd_opt, xTilde, hxTilde_dom, -, hx₀_sub_norm, hd_le⟩ :=
    exists_subgrad_and_toReal_dualObj_sub_le_asgardLyapunov_add hf hg K hμf.le hμg.le
      hfc_fin hfc_Lip_univ hsp x₀ yTilde₀ yDot hβ hxk hyTilde
  have hlyap := asgardLyapunov_asgardLinearTau_le hf hg hK hμf hf_sc hμg hg_sc hβ₀ hx₀ hyTilde₀
    yDot hk hxTilde_dom
  have hneg_lag := neg_saddleLagrangian_le_toReal_dualObj hg K hxTilde_dom
    (hfc_fin (-ContinuousLinearMap.adjoint K yTilde₀)) hyTilde₀
  have h1_sub_nn : 0 ≤ 1 - τ := sub_nonneg.mpr hτ_mem.2
  have hcoef_nn : 0 ≤ ‖K‖ ^ 2 * τ ^ 2 / (2 * (μg + β₀)) :=
    div_nonneg (mul_nonneg (sq_nonneg ‖K‖) (sq_nonneg τ))
      (mul_nonneg zero_le_two (add_pos hμg hβ₀).le)
  have hinit_le : asgardLinearPrimalInitPoint f g K μf μg β₀ x₀ yTilde₀ yDot xTilde ≤
      asgardLinearDualInit f g K μf μg β₀ x₀ yTilde₀ yDot (MfStar : ℝ) := by
    rw [asgardLinearPrimalInitPoint_def, asgardLinearDualInit_def]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) h1_sub_nn)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx₀_sub_norm 2) hcoef_nn)
  have hlyap_dual := hlyap.trans (mul_le_mul_of_nonneg_left hinit_le (pow_nonneg h1_sub_nn (k - 1)))
  have hβ_term : asgardBeta (fun _ ↦ τ) β₀ (k - 1) / 2 * ‖yDot - yStar‖ ^ 2 =
      β₀ * ‖yDot - yStar‖ ^ 2 / (2 * (1 + τ) ^ (k - 1)) := by
    rw [asgardBeta_const]
    have hden : 0 < (1 + τ) ^ (k - 1) := pow_pos (by linarith [hτ_mem.1]) (k - 1)
    field_simp [hden.ne']
  refine ⟨hd_top, ?_⟩
  rw [hd_opt]; rw [hβ_term] at hd_le; linarith

/-- Global `LipschitzWith` specialization of
`toReal_dualObj_sub_dualOptVal_asgardLinearTau_le`. -/
theorem toReal_dualObj_sub_dualOptVal_asgardLinearTau_le_of_lipschitzWith
    {f : E → EReal} {g : F → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ} (hμf : 0 < μf)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 < μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    {MfStar : ℝ≥0} (hfc_Lip : LipschitzWith MfStar
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) f z).toReal))
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤) {yTilde₀ : F}
    (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤) (yDot : F) {k : ℕ} (hk : 1 ≤ k) :
    dualObj f g K (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀
        yDot k).yTilde ≠ ⊤ ∧
      (dualObj f g K (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀
          yDot k).yTilde).toReal - (dualOptVal f g K).toReal ≤
        (1 - asgardLinearTau K μf μg) ^ (k - 1) *
            asgardLinearDualInit f g K μf μg β₀ x₀ yTilde₀ yDot (MfStar : ℝ) +
          β₀ * ‖yDot - yStar‖ ^ 2 / (2 * (1 + asgardLinearTau K μf μg) ^ (k - 1)) :=
  toReal_dualObj_sub_dualOptVal_asgardLinearTau_le hf hg hK hμf hf_sc hμg hg_sc hsp
    hfc_Lip.lipschitzOnWith hβ₀ hx₀ hyTilde₀ yDot hk

private lemma tendsto_linear_rhs_zero {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (A B : ℝ) :
    Tendsto (fun k : ℕ ↦ (1 - τ) ^ (k - 1) * A + B / (2 * (1 + τ) ^ (k - 1))) atTop (nhds 0) := by
  have h1τ : 0 < 1 + τ := by linarith [hτ.1]
  have hsub : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop := tendsto_sub_atTop_nat 1
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hτ.2] : 0 ≤ 1 - τ)
    (by linarith [hτ.1])
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 1 / (1 + τ))
    ((div_lt_one h1τ).mpr (by linarith [hτ.1]))
  have hterm1 : Tendsto (fun k : ℕ ↦ (1 - τ) ^ (k - 1) * A) atTop (nhds 0) := by
    simpa only [Function.comp_def, zero_mul] using (h1.comp hsub).mul_const A
  have hterm2 : Tendsto (fun k : ℕ ↦ B / (2 * (1 + τ) ^ (k - 1))) atTop (nhds 0) := by
    have heq : (fun k : ℕ ↦ B / (2 * (1 + τ) ^ (k - 1))) =
        fun k : ℕ ↦ (B / 2) * (1 / (1 + τ)) ^ (k - 1) := by ext k; rw [one_div_pow]; ring
    rw [heq]; simpa only [Function.comp_def, mul_zero] using (h2.comp hsub).const_mul (B / 2)
  simpa only [add_zero] using hterm1.add hterm2

/-- Asymptotic convergence `(primalObj f g K x^k).toReal → (primalOptVal f g K).toReal` on the
**last primal iterate** `x^k` under the assumptions of the linear primal convergence theorem. -/
theorem tendsto_toReal_primalObj_asgardLinearTau
    {f : E → EReal} {g : F → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ} (hμf : 0 < μf)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 < μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    {Mg : ℝ≥0} (hg_Lip : LipschitzOnWith Mg (fun u ↦ (g u).toReal) {u : F | g u ≠ ⊤})
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤) (yDot : F) :
    Tendsto (fun k : ℕ ↦
      (primalObj f g K
        (asgardState f g K μf μg (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀
          yDot k).x).toReal)
      atTop (nhds (primalOptVal f g K).toReal) := by
  set τ := asgardLinearTau K μf μg
  have hdiff : Tendsto (fun k : ℕ ↦ (primalObj f g K
      (asgardState f g K μf μg (fun _ ↦ τ) β₀ x₀ yTilde₀ yDot k).x).toReal -
      (primalOptVal f g K).toReal) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_linear_rhs_zero (asgardLinearTau_mem_Ioo hK hμf hμg)
        (asgardLinearPrimalInit f g K μf μg β₀ x₀ yTilde₀ yDot xStar)
        (β₀ * (‖yDot‖ + (Mg : ℝ)) ^ 2))
      (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    · obtain ⟨hpr_top, -⟩ := toReal_primalObj_sub_primalOptVal_asgardLinearTau_le hf hg hK hμf
        hf_sc hμg hg_sc hsp hg_Lip hβ₀ hx₀ hyTilde₀ yDot hk
      have hmin : primalOptVal f g K ≤ primalObj f g K
          (asgardState f g K μf μg (fun _ ↦ τ) β₀ x₀ yTilde₀ yDot k).x := by
        rw [hsp.primalOptVal_eq_coe_saddleLagrangian hf hg,
          ← hsp.primalObj_eq_coe_saddleLagrangian hf hg]
        exact hsp.isMinOn_primalObj hf hg (mem_univ _)
      exact sub_nonneg.mpr (EReal.toReal_le_toReal hmin
        (by rw [hsp.primalOptVal_eq_coe_saddleLagrangian hf hg]; exact EReal.coe_ne_bot _) hpr_top)
    · obtain ⟨-, hle⟩ := toReal_primalObj_sub_primalOptVal_asgardLinearTau_le hf hg hK hμf
        hf_sc hμg hg_sc hsp hg_Lip hβ₀ hx₀ hyTilde₀ yDot hk
      rwa [show β₀ / (2 * (1 + τ) ^ (k - 1)) * (‖yDot‖ + (Mg : ℝ)) ^ 2 =
        (β₀ * (‖yDot‖ + (Mg : ℝ)) ^ 2) / (2 * (1 + τ) ^ (k - 1)) by ring] at hle
  simpa only [sub_add_cancel, zero_add] using hdiff.add_const (primalOptVal f g K).toReal

private lemma toReal_dualObj_sub_dualOptVal_nonneg
    {f : E → EReal} {g : F → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) {K : E →L[ℝ] F} {xStar : E} {yStar y : F}
    (hsp : IsSaddlePoint f g K xStar yStar) (hy_top : dualObj f g K y ≠ ⊤) :
    0 ≤ (dualObj f g K y).toReal - (dualOptVal f g K).toReal := by
  have hmin : dualOptVal f g K ≤ dualObj f g K y := by
    rw [hsp.dualOptVal_eq_coe_neg_saddleLagrangian hf hg,
      ← hsp.dualObj_eq_coe_neg_saddleLagrangian hf hg]
    exact hsp.isMinOn_dualObj hf hg (mem_univ y)
  exact sub_nonneg.mpr (EReal.toReal_le_toReal hmin
    (by rw [hsp.dualOptVal_eq_coe_neg_saddleLagrangian hf hg, ← EReal.coe_neg]
        exact EReal.coe_ne_bot _) hy_top)

/-- Asymptotic convergence `(dualObj f g K ỹ^k).toReal → (dualOptVal f g K).toReal` on the
**averaged dual iterate** `ỹ^k` under the assumptions of the linear dual convergence theorem. -/
theorem tendsto_toReal_dualObj_asgardLinearTau
    {f : E → EReal} {g : F → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) {K : E →L[ℝ] F} (hK : K ≠ 0) {μf μg : ℝ} (hμf : 0 < μf)
    (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f) (hμg : 0 < μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    {MfStar : ℝ≥0} (hfc_Lip : LipschitzOnWith MfStar
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) f z).toReal)
      {z : E | TauCeti.fenchelConjugate (innerₗ E) f z ≠ ⊤})
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤) (yDot : F) :
    Tendsto (fun k : ℕ ↦ (dualObj f g K (asgardState f g K μf μg
      (fun _ ↦ asgardLinearTau K μf μg) β₀ x₀ yTilde₀ yDot k).yTilde).toReal)
      atTop (nhds (dualOptVal f g K).toReal) := by
  set τ := asgardLinearTau K μf μg
  have hdiff : Tendsto (fun k : ℕ ↦ (dualObj f g K
      (asgardState f g K μf μg (fun _ ↦ τ) β₀ x₀ yTilde₀ yDot k).yTilde).toReal -
      (dualOptVal f g K).toReal) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_linear_rhs_zero (asgardLinearTau_mem_Ioo hK hμf hμg)
        (asgardLinearDualInit f g K μf μg β₀ x₀ yTilde₀ yDot (MfStar : ℝ))
        (β₀ * ‖yDot - yStar‖ ^ 2))
      (eventually_atTop.mpr ⟨1, fun k hk ↦ toReal_dualObj_sub_dualOptVal_nonneg hf hg hsp
        (toReal_dualObj_sub_dualOptVal_asgardLinearTau_le hf hg hK hμf hf_sc hμg hg_sc hsp
          hfc_Lip hβ₀ hx₀ hyTilde₀ yDot hk).1⟩)
      (eventually_atTop.mpr ⟨1, fun k hk ↦ (toReal_dualObj_sub_dualOptVal_asgardLinearTau_le hf hg
        hK hμf hf_sc hμg hg_sc hsp hfc_Lip hβ₀ hx₀ hyTilde₀ yDot hk).2⟩)
  simpa only [sub_add_cancel, zero_add] using hdiff.add_const (dualOptVal f g K).toReal

end LinearConvergence

end Papers.arxiv_2104_01314

end
