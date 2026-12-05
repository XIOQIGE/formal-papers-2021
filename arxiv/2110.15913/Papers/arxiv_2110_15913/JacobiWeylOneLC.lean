module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2110_15913.DonoghueOneLC
public import Papers.arxiv_2110_15913.JacobiBoundary
public import Papers.arxiv_2110_15913.JacobiNormalizedSol

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Papers.arxiv_2110_15913.JacobiFrobeniusLogBounds
import Papers.arxiv_2110_15913.JacobiRightConnections
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Explicit Weyl–Titchmarsh $m$-Functions for the One-Limit-Point Jacobi Operator

This module formalizes the explicit Weyl–Titchmarsh $m$-functions and Weyl–Titchmarsh–Kodaira
solutions of Subsection 5.2 (`main.tex` lines 1247–1353) of Gesztesy, Piorkowski, and Stanfill
(`arXiv:2110.15913v1`) under standard Lean axioms across all Jacobi parameter regimes in which
precisely one interval endpoint is in the limit-point case (`α ∈ (-∞, -1] ∪ [1, ∞)`,
`β ∈ (-1, 1)`):

1. **Explicit Jacobi Weyl–Titchmarsh $m$-function `jacobiWeylM` and solution `jacobiPsi0`**
   (`(1257)` and `(6.27)`–`(6.32)`): closed-form Gamma and digamma representations across all six
   regimes `(I)` (`α ≥ 1, β ∈ (-1, 0)`), `(II)` (`α ≥ 1, β = 0`), `(III)` (`α ≥ 1, β ∈ (0, 1)`),
   `(IV)` (`α ≤ -1, β ∈ (-1, 0)`), `(V)` (`α ≤ -1, β = 0`), and `(VI)` (`α ≤ -1, β ∈ (0, 1)`),
   together with Frobenius decompositions in terms of `y_{1,α,β,-1}` and `y_{2,α,β,-1}`.
2. **Operator-theoretic identification (`slOneLCWeylM_and_Sol_jacobi`)**: for every
   `α ∈ (-∞, -1] ∪ [1, ∞)`, `β ∈ (-1, 1)`, and `z ∈ ρ(T_{0,α,β})`, `slOneLCWeylM` coincides with
   `jacobiWeylM α β z`, `slOneLCWeylSol` is represented on `(-1, 1)` by `jacobiPsi0 α β z`, and
   `jacobiPsi0 α β z ∈ L²((c, 1); r_{α,β} dx)` for every `c ∈ (-1, 1)`.

## Formalization notes

None (all six explicit Weyl–Titchmarsh formulas `(I)`–`(VI)` in `(6.27)`–`(6.32)` are exact).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace LinearPMap NNReal Real Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Explicit Weyl–Titchmarsh $m$-Function `jacobiWeylM` and Solution `jacobiPsi0` -/

/-- Explicit closed-form Jacobi Weyl–Titchmarsh $m$-function `m_{0,α,β}(z)` for
`α ∈ (-∞, -1] ∪ [1, ∞)` and `β ∈ (-1, 1)`, unifying cases `(I)`–`(VI)` in `(6.27)`–`(6.32)`
(`main.tex` lines 1274–1352). -/
@[expose] def jacobiWeylM (α β : ℝ) (z : ℂ) : ℂ :=
  let μ : ℝ := |α|
  let σ : ℂ := jacobiSigma α β z
  if β < 0 then
    (2 : ℂ) ^ ((1 + α + β : ℝ) : ℂ) * (β : ℂ) *
      (Complex.Gamma (1 + (β : ℂ)) / Complex.Gamma (1 - (β : ℂ))) *
      ((Complex.Gamma (jacobiParamA μ (-β) σ) * Complex.Gamma (jacobiParamA μ (-β) (-σ))) /
        (Complex.Gamma (jacobiParamA μ β σ) * Complex.Gamma (jacobiParamA μ β (-σ))))
  else if β = 0 then
    -(2 : ℂ) ^ (-((α : ℂ) + 1)) *
      (2 * (Real.eulerMascheroniConstant : ℂ) +
        Complex.digamma (jacobiParamA μ 0 σ) +
        Complex.digamma (jacobiParamA μ 0 (-σ)))
  else
    -(β : ℂ)⁻¹ * (2 : ℂ) ^ ((-1 - α - β : ℝ) : ℂ) *
      (Complex.Gamma (1 - (β : ℂ)) / Complex.Gamma (1 + (β : ℂ))) *
      ((Complex.Gamma (jacobiParamA μ β σ) * Complex.Gamma (jacobiParamA μ β (-σ))) /
        (Complex.Gamma (jacobiParamA μ (-β) σ) * Complex.Gamma (jacobiParamA μ (-β) (-σ))))

/-- Definitional unfolding of `jacobiWeylM`. -/
theorem jacobiWeylM_def (α β : ℝ) (z : ℂ) :
    jacobiWeylM α β z =
      (let μ : ℝ := |α|
       let σ : ℂ := jacobiSigma α β z
       if β < 0 then
         (2 : ℂ) ^ ((1 + α + β : ℝ) : ℂ) * (β : ℂ) *
           (Complex.Gamma (1 + (β : ℂ)) / Complex.Gamma (1 - (β : ℂ))) *
           ((Complex.Gamma (jacobiParamA μ (-β) σ) * Complex.Gamma (jacobiParamA μ (-β) (-σ))) /
             (Complex.Gamma (jacobiParamA μ β σ) * Complex.Gamma (jacobiParamA μ β (-σ))))
       else if β = 0 then
         -(2 : ℂ) ^ (-((α : ℂ) + 1)) *
           (2 * (Real.eulerMascheroniConstant : ℂ) +
             Complex.digamma (jacobiParamA μ 0 σ) +
             Complex.digamma (jacobiParamA μ 0 (-σ)))
       else
         -(β : ℂ)⁻¹ * (2 : ℂ) ^ ((-1 - α - β : ℝ) : ℂ) *
           (Complex.Gamma (1 - (β : ℂ)) / Complex.Gamma (1 + (β : ℂ))) *
           ((Complex.Gamma (jacobiParamA μ β σ) * Complex.Gamma (jacobiParamA μ β (-σ))) /
             (Complex.Gamma (jacobiParamA μ (-β) σ) *
               Complex.Gamma (jacobiParamA μ (-β) (-σ))))) := rfl

/-- Explicit Weyl–Titchmarsh–Kodaira solution
`ψ_{0,α,β}(z, x) = θ_{0,α,β}(z, x) + m_{0,α,β}(z) φ_{0,α,β}(z, x)` from `(1257)`. -/
@[expose] def jacobiPsi0 (α β : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  jacobiTheta0 α β z x + jacobiWeylM α β z * jacobiPhi0 α β z x

/-- Definitional unfolding of `jacobiPsi0`. -/
theorem jacobiPsi0_def (α β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiPsi0 α β z x = jacobiTheta0 α β z x + jacobiWeylM α β z * jacobiPhi0 α β z x := rfl

/-- **All six closed-form Weyl–Titchmarsh $m$-function expressions `(I)`–`(VI)`** in
`(6.27)`–`(6.32)` (`main.tex` lines 1279–1348). -/
theorem jacobiWeylM_six_cases (α β : ℝ) (z : ℂ) :
    let σ := jacobiSigma α β z
    (1 ≤ α ∧ β < 0 →
      jacobiWeylM α β z =
        (2 : ℂ) ^ ((1 + α + β : ℝ) : ℂ) * (β : ℂ) *
          (Complex.Gamma (1 + (β : ℂ)) / Complex.Gamma (1 - (β : ℂ))) *
          ((Complex.Gamma ((1 + (α : ℂ) - (β : ℂ) + σ) / 2) *
              Complex.Gamma ((1 + (α : ℂ) - (β : ℂ) - σ) / 2)) /
            (Complex.Gamma ((1 + (α : ℂ) + (β : ℂ) + σ) / 2) *
              Complex.Gamma ((1 + (α : ℂ) + (β : ℂ) - σ) / 2)))) ∧
    (1 ≤ α ∧ β = 0 →
      jacobiWeylM α 0 z =
        -(2 : ℂ) ^ (-((α : ℂ) + 1)) *
          (2 * (Real.eulerMascheroniConstant : ℂ) +
            Complex.digamma ((1 + (α : ℂ) + jacobiSigma α 0 z) / 2) +
            Complex.digamma ((1 + (α : ℂ) - jacobiSigma α 0 z) / 2))) ∧
    (1 ≤ α ∧ 0 < β →
      jacobiWeylM α β z =
        (β : ℂ)⁻¹ * (2 : ℂ) ^ ((-1 - α - β : ℝ) : ℂ) *
          (-Complex.Gamma (1 - (β : ℂ)) / Complex.Gamma (1 + (β : ℂ))) *
          ((Complex.Gamma ((1 + (α : ℂ) + (β : ℂ) + σ) / 2) *
              Complex.Gamma ((1 + (α : ℂ) + (β : ℂ) - σ) / 2)) /
            (Complex.Gamma ((1 + (α : ℂ) - (β : ℂ) + σ) / 2) *
              Complex.Gamma ((1 + (α : ℂ) - (β : ℂ) - σ) / 2)))) ∧
    (α ≤ -1 ∧ β < 0 →
      jacobiWeylM α β z =
        (2 : ℂ) ^ ((1 + α + β : ℝ) : ℂ) * (β : ℂ) *
          (Complex.Gamma (1 + (β : ℂ)) / Complex.Gamma (1 - (β : ℂ))) *
          ((Complex.Gamma ((1 - (α : ℂ) - (β : ℂ) + σ) / 2) *
              Complex.Gamma ((1 - (α : ℂ) - (β : ℂ) - σ) / 2)) /
            (Complex.Gamma ((1 + (β : ℂ) - (α : ℂ) + σ) / 2) *
              Complex.Gamma ((1 + (β : ℂ) - (α : ℂ) - σ) / 2)))) ∧
    (α ≤ -1 ∧ β = 0 →
      jacobiWeylM α 0 z =
        -(2 : ℂ) ^ (-((α : ℂ) + 1)) *
          (2 * (Real.eulerMascheroniConstant : ℂ) +
            Complex.digamma ((1 - (α : ℂ) + jacobiSigma α 0 z) / 2) +
            Complex.digamma ((1 - (α : ℂ) - jacobiSigma α 0 z) / 2))) ∧
    (α ≤ -1 ∧ 0 < β →
      jacobiWeylM α β z =
        -(β : ℂ)⁻¹ * (2 : ℂ) ^ ((-1 - α - β : ℝ) : ℂ) *
          (Complex.Gamma (1 - (β : ℂ)) / Complex.Gamma (1 + (β : ℂ))) *
          ((Complex.Gamma ((1 + (β : ℂ) - (α : ℂ) + σ) / 2) *
              Complex.Gamma ((1 + (β : ℂ) - (α : ℂ) - σ) / 2)) /
            (Complex.Gamma ((1 - (α : ℂ) - (β : ℂ) + σ) / 2) *
              Complex.Gamma ((1 - (α : ℂ) - (β : ℂ) - σ) / 2)))) := by
  intro σ
  dsimp only [σ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hα, hβ⟩
    have habs : |α| = α := abs_of_pos (by linarith)
    rw [jacobiWeylM_def]
    simp only [habs, hβ, ↓reduceIte, jacobiParamA_apply]
    have h1 : (1 + (α : ℂ) + -(β : ℂ) + jacobiSigma α β z) / 2 =
        (1 + (α : ℂ) - (β : ℂ) + jacobiSigma α β z) / 2 := by ring
    have h2 : (1 + (α : ℂ) + -(β : ℂ) + -jacobiSigma α β z) / 2 =
        (1 + (α : ℂ) - (β : ℂ) - jacobiSigma α β z) / 2 := by ring
    have h3 : (1 + (α : ℂ) + (β : ℂ) + -jacobiSigma α β z) / 2 =
        (1 + (α : ℂ) + (β : ℂ) - jacobiSigma α β z) / 2 := by ring
    rw [h1, h2, h3]
  · rintro ⟨hα, _⟩
    have habs : |α| = α := abs_of_pos (by linarith)
    rw [jacobiWeylM_def]
    simp only [habs, lt_irrefl, ↓reduceIte, jacobiParamA_apply, add_zero]
    rw [show (1 + (α : ℂ) + -jacobiSigma α 0 z) / 2 =
      (1 + (α : ℂ) - jacobiSigma α 0 z) / 2 by ring]
  · rintro ⟨hα, hβ⟩
    have habs : |α| = α := abs_of_pos (by linarith)
    rw [jacobiWeylM_def]
    simp only [habs, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hβ.not_gt,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq hβ.ne', jacobiParamA_apply]
    have h1 : (1 + (α : ℂ) + (β : ℂ) + -jacobiSigma α β z) / 2 =
        (1 + (α : ℂ) + (β : ℂ) - jacobiSigma α β z) / 2 := by ring
    have h2 : (1 + (α : ℂ) + -(β : ℂ) + jacobiSigma α β z) / 2 =
        (1 + (α : ℂ) - (β : ℂ) + jacobiSigma α β z) / 2 := by ring
    have h3 : (1 + (α : ℂ) + -(β : ℂ) + -jacobiSigma α β z) / 2 =
        (1 + (α : ℂ) - (β : ℂ) - jacobiSigma α β z) / 2 := by ring
    rw [h1, h2, h3]; ring
  · rintro ⟨hα, hβ⟩
    have habs : |α| = -α := abs_of_neg (by linarith)
    rw [jacobiWeylM_def]
    simp only [habs, hβ, ↓reduceIte, jacobiParamA_apply]
    have h1 : (1 + ((-α : ℝ) : ℂ) + -(β : ℂ) + jacobiSigma α β z) / 2 =
        (1 - (α : ℂ) - (β : ℂ) + jacobiSigma α β z) / 2 := by push_cast; ring
    have h2 : (1 + ((-α : ℝ) : ℂ) + -(β : ℂ) + -jacobiSigma α β z) / 2 =
        (1 - (α : ℂ) - (β : ℂ) - jacobiSigma α β z) / 2 := by push_cast; ring
    have h3 : (1 + ((-α : ℝ) : ℂ) + (β : ℂ) + jacobiSigma α β z) / 2 =
        (1 + (β : ℂ) - (α : ℂ) + jacobiSigma α β z) / 2 := by push_cast; ring
    have h4 : (1 + ((-α : ℝ) : ℂ) + (β : ℂ) + -jacobiSigma α β z) / 2 =
        (1 + (β : ℂ) - (α : ℂ) - jacobiSigma α β z) / 2 := by push_cast; ring
    rw [h1, h2, h3, h4]
  · rintro ⟨hα, _⟩
    have habs : |α| = -α := abs_of_neg (by linarith)
    rw [jacobiWeylM_def]
    simp only [habs, lt_irrefl, ↓reduceIte, jacobiParamA_apply, add_zero]
    have h1 : (1 + ((-α : ℝ) : ℂ) + jacobiSigma α 0 z) / 2 =
        (1 - (α : ℂ) + jacobiSigma α 0 z) / 2 := by push_cast; ring
    have h2 : (1 + ((-α : ℝ) : ℂ) + -jacobiSigma α 0 z) / 2 =
        (1 - (α : ℂ) - jacobiSigma α 0 z) / 2 := by push_cast; ring
    rw [h1, h2]
  · rintro ⟨hα, hβ⟩
    have habs : |α| = -α := abs_of_neg (by linarith)
    rw [jacobiWeylM_def]
    simp only [habs, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hβ.not_gt,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq hβ.ne', jacobiParamA_apply]
    have h1 : (1 + ((-α : ℝ) : ℂ) + (β : ℂ) + jacobiSigma α β z) / 2 =
        (1 + (β : ℂ) - (α : ℂ) + jacobiSigma α β z) / 2 := by push_cast; ring
    have h2 : (1 + ((-α : ℝ) : ℂ) + (β : ℂ) + -jacobiSigma α β z) / 2 =
        (1 + (β : ℂ) - (α : ℂ) - jacobiSigma α β z) / 2 := by push_cast; ring
    have h3 : (1 + ((-α : ℝ) : ℂ) + -(β : ℂ) + jacobiSigma α β z) / 2 =
        (1 - (α : ℂ) - (β : ℂ) + jacobiSigma α β z) / 2 := by push_cast; ring
    have h4 : (1 + ((-α : ℝ) : ℂ) + -(β : ℂ) + -jacobiSigma α β z) / 2 =
        (1 - (α : ℂ) - (β : ℂ) - jacobiSigma α β z) / 2 := by push_cast; ring
    rw [h1, h2, h3, h4]

/-- **Piecewise Frobenius representations of `ψ_{0,α,β}(z, x)`** in `(6.27)`–`(6.32)` (`main.tex`
lines 1277, 1295, 1306, 1321, 1333, 1344) across `β < 0`, `β = 0`, and `0 < β`. -/
theorem jacobiPsi0_piecewise (α β : ℝ) (z : ℂ) (x : ℝ) :
    (β < 0 →
      jacobiPsi0 α β z x =
        jacobiY1Neg α β z x -
          (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ * jacobiY2Neg α β z x * jacobiWeylM α β z) ∧
    (β = 0 →
      jacobiPsi0 α 0 z x =
        -(2 : ℂ) ^ (-((α : ℂ) + 1)) * jacobiY2ZeroNeg α z x +
          jacobiY1Neg α 0 z x * jacobiWeylM α 0 z) ∧
    (0 < β →
      jacobiPsi0 α β z x =
        (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ * jacobiY2Neg α β z x +
          jacobiY1Neg α β z x * jacobiWeylM α β z) := by
  refine ⟨fun hβ_neg ↦ ?_, fun _ ↦ ?_, fun hβ_pos ↦ ?_⟩
  · rw [jacobiPsi0_def, jacobiTheta0_of_neg α hβ_neg, jacobiPhi0_of_neg α hβ_neg]; ring
  · rw [jacobiPsi0_def, jacobiTheta0_zero α z, jacobiPhi0_of_nonneg α le_rfl]; ring
  · rw [jacobiPsi0_def, jacobiTheta0_of_pos α hβ_pos, jacobiPhi0_of_nonneg α hβ_pos.le]; ring

/-! ### 2. Right-Endpoint `L²` Eigenfunctions and Left-Endpoint Connection Coefficients -/

private lemma ordinaryHypergeometric_comm (a b c w : ℂ) :
    ordinaryHypergeometric a b c w = ordinaryHypergeometric b a c w := by
  simp only [ordinaryHypergeometric, ordinaryHypergeometricSeries_symm]

private lemma continuousOn_hg_one_sub_Icc (a b c : ℂ) :
    ContinuousOn (fun x : ℝ ↦ ordinaryHypergeometric a b c (((1 - x) / 2 : ℝ) : ℂ))
      (Set.Icc 0 1) := by
  intro x hx
  have hmem : (((1 - x) / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hx.2])]
    linarith [hx.1]
  have hana : ContinuousAt (ordinaryHypergeometric (𝔸 := ℂ) a b c) (((1 - x) / 2 : ℝ) : ℂ) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c _ hmem).continuousAt
  have haff : Continuous (fun t : ℝ ↦ (((1 - t) / 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).div_const 2)
  exact (ContinuousAt.comp (g := ordinaryHypergeometric (𝔸 := ℂ) a b c)
    (f := fun t : ℝ ↦ (((1 - t) / 2 : ℝ) : ℂ)) hana haff.continuousAt).continuousWithinAt

private lemma memLp_slMeasure_zero_one_of_integrable {α β : ℝ} {u : ℝ → ℂ}
    (hu : ContinuousOn u (Set.Ioo 0 1))
    (hint : IntegrableOn (fun x ↦ jacobiR α β x * ‖u x‖ ^ 2) (Set.Ioo 0 1) volume) :
    MemLp u 2 (slMeasure ((0 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)) := by
  have hoo := openInterval_coe_coe 0 1
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo (-1) 1 := Ioo_subset_Ioo_left (by norm_num)
  have hrm : AEMeasurable (fun x ↦ ENNReal.ofReal (jacobiR α β x))
      (volume.restrict (openInterval ((0 : ℝ) : EReal) ((1 : ℝ) : EReal))) :=
    hoo ▸ ((continuousOn_jacobiR α β).mono hsub).aestronglyMeasurable
      measurableSet_Ioo |>.aemeasurable.ennreal_ofReal
  have hm_sl : AEStronglyMeasurable u
      (slMeasure ((0 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)) :=
    (hoo ▸ hu.aestronglyMeasurable measurableSet_Ioo).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq_norm hm_sl, slMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' hrm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), hoo]
  refine hint.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal (jacobiR_pos α β (hsub hx)).le]

private lemma memLp_jacobiY1Pos_of_gt_neg_one {α β : ℝ} (hα : -1 < α)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    MemLp (jacobiY1Pos α β z) 2
      (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)) := by
  have hoo := openInterval_coe_coe (-1) 1
  have hsol : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
      (jacobiP α β) (jacobiQ α β) (jacobiR α β)
      (jacobiY1Pos α β z) (fun x ↦ (jacobiP α β x : ℂ) * deriv (jacobiY1Pos α β z) x)
      (fun x ↦ z * jacobiY1Pos α β z x) :=
    isSLQuasiSol_of_jacobiDiffExpr ((contDiffOn_jacobiY1Pos α β z).of_le le_top) fun _ hx ↦
      jacobiDiffExpr_jacobiY1Pos (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) β z hx
  have hLC_L := (isLimitCircleAtLeft_jacobi_iff α β).mpr hβ
  have hcont_Icc : ContinuousOn (jacobiY1Pos α β z) (Set.Icc 0 1) := by
    have hc := continuousOn_hg_one_sub_Icc (jacobiParamA α β (jacobiSigma α β z))
      (jacobiParamA α β (-jacobiSigma α β z)) (1 + (α : ℂ))
    exact hc.congr fun x _ ↦ jacobiY1Pos_def α β z x
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Icc
  have hR_int := (integrableOn_jacobiR_Ioo_zero_one_iff α β).mpr hα
  have hint : IntegrableOn (fun x ↦ jacobiR α β x * ‖jacobiY1Pos α β z x‖ ^ 2)
      (Set.Ioo 0 1) volume := by
    refine (hR_int.mul_const (max M 0 ^ 2)).mono'
      (((continuousOn_jacobiR α β).mono (Ioo_subset_Ioo_left (by norm_num))).aestronglyMeasurable
        measurableSet_Ioo |>.mul
        (((hcont_Icc.mono Ioo_subset_Icc_self).norm.pow 2).aestronglyMeasurable
          measurableSet_Ioo)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hr_pos := jacobiR_pos α β ⟨(by norm_num : (-1 : ℝ) < 0).trans hx.1, hx.2⟩
    rw [Real.norm_of_nonneg (mul_nonneg hr_pos.le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((hM x (Ioo_subset_Icc_self hx)).trans (le_max_left M 0)) 2)
      hr_pos.le
  have h0_mem : (0 : ℝ) ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [hoo]; norm_num
  have hR : MemL2NearRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)
      (jacobiY1Pos α β z) :=
    ⟨0, h0_mem, memLp_slMeasure_zero_one_of_integrable (hcont_Icc.mono Ioo_subset_Icc_self) hint⟩
  exact (memLp_slMeasure_iff_memL2NearLeft_and_memL2NearRight (jacobiHyp2_1 α β)
    (hoo ▸ (contDiffOn_jacobiY1Pos α β z).continuousOn)).mpr ⟨hLC_L z _ _ hsol, hR⟩

private lemma memLp_jacobiY2Pos_of_lt_one {α β : ℝ} (hα : α < 1) (hα0 : α ≠ 0)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    MemLp (jacobiY2Pos α β z) 2
      (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)) := by
  have hoo := openInterval_coe_coe (-1) 1
  have hsol : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
      (jacobiP α β) (jacobiQ α β) (jacobiR α β)
      (jacobiY2Pos α β z) (fun x ↦ (jacobiP α β x : ℂ) * deriv (jacobiY2Pos α β z) x)
      (fun x ↦ z * jacobiY2Pos α β z x) :=
    isSLQuasiSol_of_jacobiDiffExpr ((contDiffOn_jacobiY2Pos α β z).of_le le_top) fun _ hx ↦
      jacobiDiffExpr_jacobiY2Pos (Or.inr fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) β z hx
  have hLC_L := (isLimitCircleAtLeft_jacobi_iff α β).mpr hβ
  let F : ℝ → ℂ := fun x ↦
    ordinaryHypergeometric (jacobiParamA (-α) β (jacobiSigma α β z))
      (jacobiParamA (-α) β (-jacobiSigma α β z)) (1 - (α : ℂ)) (((1 - x) / 2 : ℝ) : ℂ)
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := continuousOn_hg_one_sub_Icc _ _ _
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
  have hR_int := (integrableOn_jacobiR_Ioo_zero_one_iff (-α) β).mpr (by linarith)
  have hint : IntegrableOn (fun x ↦ jacobiR α β x * ‖jacobiY2Pos α β z x‖ ^ 2)
      (Set.Ioo 0 1) volume := by
    refine (hR_int.mul_const (max M 0 ^ 2)).mono'
      (((continuousOn_jacobiR α β).mono (Ioo_subset_Ioo_left (by norm_num))).aestronglyMeasurable
        measurableSet_Ioo |>.mul
        ((((contDiffOn_jacobiY2Pos α β z).continuousOn.mono
          (Ioo_subset_Ioo_left (by norm_num))).norm.pow 2).aestronglyMeasurable
          measurableSet_Ioo)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hr_pos := jacobiR_pos α β ⟨(by norm_num : (-1 : ℝ) < 0).trans hx.1, hx.2⟩
    rw [Real.norm_of_nonneg (mul_nonneg hr_pos.le (sq_nonneg _)),
      jacobiY2Pos_of_ne_zero hα0, norm_mul,
      show ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) = (((1 - x) ^ (-α) : ℝ) : ℂ) by
        rw [Complex.ofReal_cpow h1x.le, Complex.ofReal_neg],
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos h1x _).le, mul_pow,
      jacobiR_apply, jacobiR_apply]
    have hpow : (1 - x) ^ α * (1 + x) ^ β * (((1 - x) ^ (-α)) ^ 2 * ‖F x‖ ^ 2) =
        ((1 - x) ^ (-α) * (1 + x) ^ β) * ‖F x‖ ^ 2 := by
      rw [sq ((1 - x) ^ (-α))]
      calc (1 - x) ^ α * (1 + x) ^ β * ((1 - x) ^ (-α) * (1 - x) ^ (-α) * ‖F x‖ ^ 2)
          = ((1 - x) ^ α * (1 - x) ^ (-α)) * ((1 - x) ^ (-α) * (1 + x) ^ β) * ‖F x‖ ^ 2 := by ring
        _ = ((1 - x) ^ (-α) * (1 + x) ^ β) * ‖F x‖ ^ 2 := by
            rw [← Real.rpow_add h1x, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hpow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((hM x (Ioo_subset_Icc_self hx)).trans (le_max_left M 0)) 2)
      (mul_nonneg (Real.rpow_pos_of_pos h1x _).le (Real.rpow_pos_of_pos hx1 _).le)
  have h0_mem : (0 : ℝ) ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [hoo]; norm_num
  have hR : MemL2NearRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)
      (jacobiY2Pos α β z) :=
    ⟨0, h0_mem, memLp_slMeasure_zero_one_of_integrable
      ((contDiffOn_jacobiY2Pos α β z).continuousOn.mono (Ioo_subset_Ioo_left (by norm_num))) hint⟩
  exact (memLp_slMeasure_iff_memL2NearLeft_and_memL2NearRight (jacobiHyp2_1 α β)
    (hoo ▸ (contDiffOn_jacobiY2Pos α β z).continuousOn)).mpr ⟨hLC_L z _ _ hsol, hR⟩

/-- Unnormalized right-endpoint `L²` Frobenius solution at `x = +1`:
`jacobiY1Pos α β z` for `α ≥ 1` and `(2 : ℂ) ^ (α : ℂ) * jacobiY2Pos α β z` for `α ≤ -1`. -/
@[expose] def jacobiRightL2Sol (α β : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  if 0 ≤ α then jacobiY1Pos α β z x else (2 : ℂ) ^ (α : ℂ) * jacobiY2Pos α β z x

private lemma jacobiRightL2Sol_of_nonneg {α : ℝ} (hα : 0 ≤ α) (β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiRightL2Sol α β z x = jacobiY1Pos α β z x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hα h

private lemma jacobiRightL2Sol_of_neg {α : ℝ} (hα : α < 0) (β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiRightL2Sol α β z x = (2 : ℂ) ^ (α : ℂ) * jacobiY2Pos α β z x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hα.not_ge

private lemma jacobiDiffExpr_smul_sol (α β : ℝ) (c : ℂ) (y : ℝ → ℂ) (x : ℝ) :
    jacobiDiffExpr α β (fun t ↦ c * y t) x = c * jacobiDiffExpr α β y x := by
  have hd : deriv (fun t ↦ c * y t) = fun t ↦ c * deriv y t :=
    funext fun _ ↦ deriv_const_mul_field c
  rw [jacobiDiffExpr_apply, jacobiDiffExpr_apply, hd, deriv_const_mul_field]
  dsimp only
  ring

private lemma contDiffOn_jacobiRightL2Sol (α β : ℝ) (z : ℂ) :
    ContDiffOn ℝ ⊤ (jacobiRightL2Sol α β z) (Set.Ioo (-1) 1) := by
  rcases le_or_gt 0 α with hα0 | hα0
  · rw [funext (jacobiRightL2Sol_of_nonneg hα0 β z)]
    exact contDiffOn_jacobiY1Pos α β z
  · rw [funext (jacobiRightL2Sol_of_neg hα0 β z)]
    exact contDiffOn_const.mul (contDiffOn_jacobiY2Pos α β z)

private lemma isSLQuasiSol_jacobiRightL2Sol {α : ℝ} (hα : α ≤ -1 ∨ 1 ≤ α) (β : ℝ) (z : ℂ) :
    IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β) (jacobiR α β)
      (jacobiRightL2Sol α β z)
      (fun x ↦ (jacobiP α β x : ℂ) * deriv (jacobiRightL2Sol α β z) x)
      (fun x ↦ z * jacobiRightL2Sol α β z x) := by
  refine isSLQuasiSol_of_jacobiDiffExpr ((contDiffOn_jacobiRightL2Sol α β z).of_le le_top)
    fun x hx ↦ ?_
  rcases hα with hle | hge
  · rw [funext (jacobiRightL2Sol_of_neg (by linarith) β z), jacobiDiffExpr_smul_sol,
      jacobiDiffExpr_jacobiY2Pos (Or.inr fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) β z hx]
    ring
  · rw [funext (jacobiRightL2Sol_of_nonneg (by linarith) β z)]
    exact jacobiDiffExpr_jacobiY1Pos (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) β z hx

private lemma memLp_jacobiRightL2Sol {α β : ℝ} (hα : α ≤ -1 ∨ 1 ≤ α) (hβ : β ∈ Set.Ioo (-1) 1)
    (z : ℂ) :
    MemLp (jacobiRightL2Sol α β z) 2
      (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)) := by
  rcases hα with hle | hge
  · rw [funext (jacobiRightL2Sol_of_neg (by linarith) β z)]
    exact (memLp_jacobiY2Pos_of_lt_one (by linarith) (by linarith) hβ z).const_mul _
  · rw [funext (jacobiRightL2Sol_of_nonneg (by linarith) β z)]
    exact memLp_jacobiY1Pos_of_gt_neg_one (by linarith) hβ z

private lemma not_eqOn_zero_jacobiRightL2Sol {α : ℝ} (hα : α ≤ -1 ∨ 1 ≤ α) (β : ℝ) (z : ℂ) :
    ¬ EqOn (jacobiRightL2Sol α β z) 0 (Set.Ioo (-1) 1) := by
  intro hzero
  have : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot := nhdsWithin_Iio_neBot le_rfl
  rcases hα with hle | hge
  · have hα_neg : α < 0 := by linarith
    have hα_ne : α ≠ 0 := hα_neg.ne
    let F : ℝ → ℂ := fun x ↦
      ordinaryHypergeometric (jacobiParamA (-(α : ℂ)) β (jacobiSigma α β z))
        (jacobiParamA (-(α : ℂ)) β (-jacobiSigma α β z)) (1 - (α : ℂ)) (((1 - x) / 2 : ℝ) : ℂ)
    have hF_tend : Tendsto F (nhdsWithin 1 (Set.Iio 1)) (𝓝 1) := by
      have hc := (continuousOn_hg_one_sub_Icc (jacobiParamA (-(α : ℂ)) β (jacobiSigma α β z))
        (jacobiParamA (-(α : ℂ)) β (-jacobiSigma α β z)) (1 - (α : ℂ))) 1 ⟨zero_le_one, le_rfl⟩
      have hle_f : nhdsWithin (1 : ℝ) (Set.Iio 1) ≤ nhdsWithin 1 (Set.Icc 0 1) := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one : (0 : ℝ) < 1)]
        exact nhdsWithin_mono _ Ioo_subset_Icc_self
      have ht := hc.tendsto.mono_left hle_f
      rw [sub_self, zero_div, Complex.ofReal_zero, ordinaryHypergeometric_zero] at ht
      exact ht
    have hF0 : Tendsto F (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_Ioo_nhdsWithin_one] with x hx
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have hz_x : jacobiRightL2Sol α β z x = 0 := hzero hx
      rw [jacobiRightL2Sol_of_neg hα_neg, jacobiY2Pos_of_ne_zero hα_ne] at hz_x
      have h2_inv : (2 : ℂ) ^ (-(α : ℂ)) * (2 : ℂ) ^ (α : ℂ) = 1 := by
        rw [← Complex.cpow_add _ _ two_ne_zero, neg_add_cancel, Complex.cpow_zero]
      have h2_ne : (2 : ℂ) ^ (α : ℂ) ≠ 0 :=
        fun h0 ↦ one_ne_zero (by rw [h0, mul_zero] at h2_inv; exact h2_inv.symm)
      have hp_inv : ((1 - x : ℝ) : ℂ) ^ (α : ℂ) * ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) = 1 := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr h1x.ne'), add_neg_cancel,
          Complex.cpow_zero]
      have hp_ne : ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) ≠ 0 :=
        fun h0 ↦ one_ne_zero (by rw [h0, mul_zero] at hp_inv; exact hp_inv.symm)
      have hmul : ((2 : ℂ) ^ (α : ℂ) * ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ))) * F x = 0 := by
        dsimp only [F]; rw [← mul_assoc] at hz_x; exact hz_x
      exact ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2_ne hp_ne)).symm
    exact one_ne_zero (tendsto_nhds_unique hF_tend hF0)
  · have hα0 : 0 ≤ α := by linarith
    have hF_tend : Tendsto (jacobiY1Pos α β z) (nhdsWithin 1 (Set.Iio 1)) (𝓝 1) := by
      have hc := (continuousOn_hg_one_sub_Icc (jacobiParamA α β (jacobiSigma α β z))
        (jacobiParamA α β (-jacobiSigma α β z)) (1 + (α : ℂ))) 1 ⟨zero_le_one, le_rfl⟩
      have hle_f : nhdsWithin (1 : ℝ) (Set.Iio 1) ≤ nhdsWithin 1 (Set.Icc 0 1) := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one : (0 : ℝ) < 1)]
        exact nhdsWithin_mono _ Ioo_subset_Icc_self
      have ht := hc.tendsto.mono_left hle_f
      rw [sub_self, zero_div, Complex.ofReal_zero, ordinaryHypergeometric_zero] at ht
      exact ht.congr fun x ↦ (jacobiY1Pos_def α β z x).symm
    have hF0 : Tendsto (jacobiY1Pos α β z) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_Ioo_nhdsWithin_one] with x hx
      have hz_x : jacobiRightL2Sol α β z x = 0 := hzero hx
      rw [jacobiRightL2Sol_of_nonneg hα0] at hz_x
      exact hz_x.symm
    exact one_ne_zero (tendsto_nhds_unique hF_tend hF0)

private lemma jacobiWronskIntegrandNeg_congr_nhds (α β : ℝ) {f g : ℝ → ℂ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) :
    jacobiWronskIntegrandNeg α β f x = jacobiWronskIntegrandNeg α β g x := by
  rw [jacobiWronskIntegrandNeg_apply, jacobiWronskIntegrandNeg_apply, h.eq_of_nhds, h.deriv_eq]

private lemma jacobiWronskPrimeIntegrandNeg_congr_nhds (α β : ℝ) {f g : ℝ → ℂ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) :
    jacobiWronskPrimeIntegrandNeg α β f x = jacobiWronskPrimeIntegrandNeg α β g x := by
  rw [jacobiWronskPrimeIntegrandNeg_apply, jacobiWronskPrimeIntegrandNeg_apply,
    h.eq_of_nhds, h.deriv_eq]

/-- Plücker–Cramer expansion in `(jacobiTheta0, jacobiPhi0)` from left Wronskian limits. -/
private lemma eq_theta0_phi0_of_tendsto_wronskNeg (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1)
    (z : ℂ) {y : ℝ → ℂ} {C_θ C_φ : ℂ}
    (hsol : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
      (jacobiP α β) (jacobiQ α β) (jacobiR α β)
      y (fun t ↦ (jacobiP α β t : ℂ) * deriv y t) (fun t ↦ z * y t))
    (hθ_lim : Tendsto (jacobiWronskIntegrandNeg α β y)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 C_θ))
    (hφ_lim : Tendsto (jacobiWronskPrimeIntegrandNeg α β y)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 C_φ)) :
    EqOn y (fun x ↦ C_θ * jacobiTheta0 α β z x + C_φ * jacobiPhi0 α β z x) (Set.Ioo (-1) 1) := by
  intro x hx
  have hoo := openInterval_coe_coe (-1) 1
  have hx_open : x ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by rwa [hoo]
  have : (nhdsWithin (-1 : ℝ) (Set.Ioi (-1))).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hev_oo : ∀ᶠ t : ℝ in nhdsWithin (-1) (Set.Ioi (-1)), t ∈ Set.Ioo (-1 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with t h1 h2 using ⟨h1, h2⟩
  have hplucker : ∀ (f g : ℝ → ℂ) {t : ℝ}, t ∈ Set.Ioo (-1 : ℝ) 1 →
      slWronskian f (fun s ↦ (jacobiP α β s : ℂ) * deriv f s)
          g (fun s ↦ (jacobiP α β s : ℂ) * deriv g s) t =
        jacobiWronskIntegrandNeg α β f t * jacobiWronskPrimeIntegrandNeg α β g t -
          jacobiWronskPrimeIntegrandNeg α β f t * jacobiWronskIntegrandNeg α β g t := by
    intro f g t ht
    have hWu : (jacobiNonprincipalNeg α β t : ℂ) * (jacobiPrincipalNegQuasi α β t : ℂ) -
        (jacobiNonprincipalNegQuasi α β t : ℂ) * (jacobiPrincipalNeg α β t : ℂ) = 1 := by
      have hw := congrArg (Complex.ofReal : ℝ → ℂ)
        (wronskian_jacobiNonprincipalNeg_jacobiPrincipalNeg α β ht)
      simpa only [slWronskian_apply, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_one] using hw
    rw [slWronskian_apply, jacobiWronskIntegrandNeg_apply, jacobiWronskIntegrandNeg_apply,
      jacobiWronskPrimeIntegrandNeg_apply, jacobiWronskPrimeIntegrandNeg_apply]
    linear_combination -(f t * ((jacobiP α β t : ℂ) * deriv g t) -
      ((jacobiP α β t : ℂ) * deriv f t) * g t) * hWu
  have hW_yφ : slWronskian y (fun s ↦ (jacobiP α β s : ℂ) * deriv y s)
      (jacobiPhi0 α β z) (fun s ↦ (jacobiP α β s : ℂ) * deriv (jacobiPhi0 α β z) s) x = C_θ := by
    have hconst : ∀ᶠ t : ℝ in nhdsWithin (-1) (Set.Ioi (-1)),
        slWronskian y (fun s ↦ (jacobiP α β s : ℂ) * deriv y s)
          (jacobiPhi0 α β z) (fun s ↦ (jacobiP α β s : ℂ) * deriv (jacobiPhi0 α β z) s) x =
        jacobiWronskIntegrandNeg α β y t *
            jacobiWronskPrimeIntegrandNeg α β (jacobiPhi0 α β z) t -
          jacobiWronskPrimeIntegrandNeg α β y t *
            jacobiWronskIntegrandNeg α β (jacobiPhi0 α β z) t := by
      filter_upwards [hev_oo] with t ht
      have ht_open : t ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by rwa [hoo]
      rw [← hplucker y (jacobiPhi0 α β z) ht]
      exact slWronskian_eq_const_of_hom (jacobiHyp2_1 α β) hsol (isSLQuasiSol_jacobiPhi0 α β z)
        ht_open hx_open
    have htend := (hθ_lim.mul (tendsto_jacobiWronskPrimeIntegrandNeg_jacobiPhi0 α hβ z)).sub
      (hφ_lim.mul (tendsto_jacobiWronskIntegrandNeg_jacobiPhi0 α hβ z))
    rw [mul_one, mul_zero, sub_zero] at htend
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst) htend
  have hW_θy : slWronskian (jacobiTheta0 α β z)
      (fun s ↦ (jacobiP α β s : ℂ) * deriv (jacobiTheta0 α β z) s)
      y (fun s ↦ (jacobiP α β s : ℂ) * deriv y s) x = C_φ := by
    have hconst : ∀ᶠ t : ℝ in nhdsWithin (-1) (Set.Ioi (-1)),
        slWronskian (jacobiTheta0 α β z)
          (fun s ↦ (jacobiP α β s : ℂ) * deriv (jacobiTheta0 α β z) s)
          y (fun s ↦ (jacobiP α β s : ℂ) * deriv y s) x =
        jacobiWronskIntegrandNeg α β (jacobiTheta0 α β z) t *
            jacobiWronskPrimeIntegrandNeg α β y t -
          jacobiWronskPrimeIntegrandNeg α β (jacobiTheta0 α β z) t *
            jacobiWronskIntegrandNeg α β y t := by
      filter_upwards [hev_oo] with t ht
      have ht_open : t ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by rwa [hoo]
      rw [← hplucker (jacobiTheta0 α β z) y ht]
      exact slWronskian_eq_const_of_hom (jacobiHyp2_1 α β) (isSLQuasiSol_jacobiTheta0 α hβ z)
        hsol ht_open hx_open
    have htend := ((tendsto_jacobiWronskIntegrandNeg_jacobiTheta0 α hβ z).mul hφ_lim).sub
      ((tendsto_jacobiWronskPrimeIntegrandNeg_jacobiTheta0 α hβ z).mul hθ_lim)
    rw [one_mul, zero_mul, sub_zero] at htend
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst) htend
  have hW1 := wronskian_jacobiTheta0_jacobiPhi0 α hβ z hx
  dsimp only
  rw [← hW_yφ, ← hW_θy, slWronskian_apply, slWronskian_apply]
  linear_combination -y x * hW1

private lemma gamma_prod_beta_ne_zero {β : ℝ} (hβ : β ≠ 0) :
    (-(β : ℂ) * Complex.Gamma (β : ℂ) * Complex.Gamma (1 - (β : ℂ)) =
        (β : ℂ) * Complex.Gamma (1 + (β : ℂ)) * Complex.Gamma (-(β : ℂ))) ∧
    (Complex.Gamma (-(β : ℂ)) * Complex.Gamma (1 + (β : ℂ)) =
        -Complex.Gamma (1 - (β : ℂ)) * Complex.Gamma (β : ℂ)) := by
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hmβc : -(β : ℂ) ≠ 0 := neg_ne_zero.mpr hβc
  have hG1 : Complex.Gamma (1 + (β : ℂ)) = (β : ℂ) * Complex.Gamma (β : ℂ) := by
    rw [add_comm, Complex.Gamma_add_one (β : ℂ) hβc]
  have hG2 : Complex.Gamma (1 - (β : ℂ)) = -(β : ℂ) * Complex.Gamma (-(β : ℂ)) := by
    rw [show 1 - (β : ℂ) = -(β : ℂ) + 1 by ring, Complex.Gamma_add_one (-(β : ℂ)) hmβc]
  rw [hG1, hG2]
  exact ⟨by ring, by ring⟩

private lemma not_int_one_add_beta {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (hβ0 : β ≠ 0) :
    ∀ k : ℤ, 1 + (β : ℂ) ≠ k := fun k hk ↦ by
  have hr : 1 + β = (k : ℝ) := by exact_mod_cast hk
  rcases le_or_gt k 0 with hk0 | hk_pos
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    linarith [hβ.1]
  · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hk_pos) with rfl | hk2
    · exact hβ0 (by push_cast at hr; linarith)
    · have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith [hβ.2]

private lemma two_cpow_inv_ne_zero (s : ℂ) : (2 : ℂ) ^ s ≠ 0 := by
  have h1 : (2 : ℂ) ^ s * (2 : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]
  exact fun h0 ↦ one_ne_zero (by rw [h0, zero_mul] at h1; exact h1.symm)

/-- Unified connection decomposition `jacobiRightL2Sol α β z = C_θ * θ_0 + C_φ * φ_0` on `(-1, 1)`
with `C_φ / C_θ = jacobiWeylM α β z` whenever `C_θ ≠ 0`, valid across all six cases `(I)`–`(VI)`. -/
private lemma jacobiRightL2Sol_connection {α β : ℝ} (hα : α ≤ -1 ∨ 1 ≤ α)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    ∃ C_θ C_φ : ℂ,
      EqOn (jacobiRightL2Sol α β z)
        (fun x ↦ C_θ * jacobiTheta0 α β z x + C_φ * jacobiPhi0 α β z x) (Set.Ioo (-1) 1) ∧
      (C_θ ≠ 0 → C_φ / C_θ = jacobiWeylM α β z) := by
  let μ : ℝ := |α|
  let σ : ℂ := jacobiSigma α β z
  have hμ_ge1 : 1 ≤ μ := by
    dsimp only [μ]
    rcases hα with hle | hge
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hge
  have hΓμ : Complex.Gamma (1 + (μ : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ by
      have hr : 1 + μ = -(m : ℝ) := by exact_mod_cast hm
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have h12_eq : ∀ {x : ℝ}, -1 < x →
      hgW20 (jacobiParamA α β σ) (jacobiParamA α β (-σ)) (1 + (β : ℂ)) ((1 + x) / 2) =
        (2 : ℂ) ^ (β : ℂ) * jacobiY2Neg α β z x ∨ β = 0 := by
    intro x hx
    by_cases hβ0 : β = 0
    · exact Or.inr hβ0
    · left
      rw [jacobiY2Neg_eq_two_cpow_mul_hgW20 hβ0 z hx, ← mul_assoc,
        ← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero, one_mul]
  by_cases hβ0 : β = 0
  · subst hβ0
    let aμ : ℂ := jacobiParamA μ 0 σ
    let bμ : ℂ := jacobiParamA μ 0 (-σ)
    rcases hα with hle | hge
    · have hα_neg : α < 0 := by linarith
      have hα_ne : α ≠ 0 := hα_neg.ne
      have habs : μ = -α := abs_of_neg hα_neg
      let C_θ : ℂ := (2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 - (α : ℂ)) /
        (Complex.Gamma aμ * Complex.Gamma bμ)
      let C_φ : ℂ := -Complex.Gamma (1 - (α : ℂ)) * digammaPairDivGamma aμ bμ
      refine ⟨C_θ, C_φ, ?_, fun hCθ ↦ ?_⟩
      · let w_pos : ℝ → ℂ := fun t ↦
          ((1 + t : ℝ) : ℂ) ^ (-(α : ℂ)) * jacobiY2ZeroPos (-α) (z + (α : ℝ)) t
        let w_neg : ℝ → ℂ := fun x ↦ w_pos (-x)
        have hexp : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, jacobiY2Pos α 0 z x =
            (-Complex.Gamma (1 - (α : ℂ)) * digammaPairDivGamma aμ bμ * (2 : ℂ) ^ (-(α : ℂ))) *
              jacobiPhi0 α 0 z x -
            (Complex.Gamma (1 - (α : ℂ)) / (Complex.Gamma aμ * Complex.Gamma bμ)) * w_neg x := by
          intro x hx
          have hmx : -x ∈ Set.Ioo (-1 : ℝ) 1 := mapsTo_neg_Ioo hx
          have hab : ∀ n : ℕ,
              jacobiParamA ((0 : ℝ) : ℂ) ((-α : ℝ) : ℂ) (jacobiSigma 0 (-α) (z + (α : ℝ))) +
                jacobiParamA ((0 : ℝ) : ℂ) ((-α : ℝ) : ℂ) (-jacobiSigma 0 (-α) (z + (α : ℝ))) +
                n ≠ 0 := fun n h ↦ by
            rw [jacobiParamA_add_neg] at h
            have hr : 1 + (0 : ℝ) + (-α) + (n : ℝ) = 0 := by exact_mod_cast h
            linarith [Nat.cast_nonneg (α := ℝ) n]
          have hconn := hgW10_add_connection_entire hab (mapsTo_half_one_add hmx)
          have hsig : jacobiSigma 0 (-α) (z + (α : ℝ)) = σ := by
            dsimp only [σ]
            have h1 := (jacobiSigma_neg_right 0 α z).symm
            rw [show ((1 + (0 : ℝ)) * α : ℝ) = α by ring] at h1
            exact h1.trans (by simp only [jacobiSigma_apply]; congr 2; push_cast; ring)
          have ha_eq : jacobiParamA ((0 : ℝ) : ℂ) ((-α : ℝ) : ℂ) σ = aμ := by
            dsimp only [aμ]
            rw [jacobiParamA_apply, jacobiParamA_apply, habs]; push_cast; ring
          have hb_eq : jacobiParamA ((0 : ℝ) : ℂ) ((-α : ℝ) : ℂ) (-σ) = bμ := by
            dsimp only [bμ]
            rw [jacobiParamA_apply, jacobiParamA_apply, habs]; push_cast; ring
          have ha_eq0 : jacobiParamA 0 ((-α : ℝ) : ℂ) σ = aμ := by
            rw [← Complex.ofReal_zero]; exact ha_eq
          have hb_eq0 : jacobiParamA 0 ((-α : ℝ) : ℂ) (-σ) = bμ := by
            rw [← Complex.ofReal_zero]; exact hb_eq
          rw [hsig, ha_eq, hb_eq,
            show aμ + bμ = 1 - (α : ℂ) by
              dsimp only [aμ, bμ]; rw [jacobiParamA_add_neg, habs]; push_cast; ring] at hconn
          have h11 : hgW11 aμ bμ (1 - (α : ℂ)) ((1 + -x) / 2) =
              jacobiY1Pos 0 (-α) (z + (α : ℝ)) (-x) := by
            rw [hgW11_apply, jacobiY1Pos_apply, hsig, ha_eq, hb_eq,
              show aμ + bμ - (1 - (α : ℂ)) + 1 = 1 + ((0 : ℝ) : ℂ) by
                dsimp only [aμ, bμ]; rw [jacobiParamA_add_neg, habs]; push_cast; ring,
              show (1 - (1 + -x) / 2 : ℝ) = (1 - -x) / 2 by ring]
          have h21 : hgW21Ln aμ bμ ((1 + -x) / 2) = jacobiY2ZeroPos (-α) (z + (α : ℝ)) (-x) := by
            rw [hgW21Ln_apply, jacobiY2ZeroPos_apply, hgW20Ln_apply, hsig, ha_eq0, hb_eq0,
              show (1 - (1 + -x) / 2 : ℝ) = (1 - -x) / 2 by ring]
          have heul := cpow_mul_jacobiY1Pos_neg_beta (by norm_num : (-1 : ℝ) < 0) α z hmx
          rw [show ((1 + (0 : ℝ)) * α : ℝ) = α by ring,
            show (1 + -x : ℝ) = 1 - x by ring,
            show jacobiY1Pos 0 α z (-x) = jacobiPhi0 α 0 z x by
              rw [jacobiY1Pos_eq_jacobiY1Neg, neg_neg, jacobiPhi0_of_nonneg α le_rfl]] at heul
          rw [jacobiY2Pos_eq_jacobiY2Neg, y2Neg_connection_of_y1Neg 0 hα_ne z (-x),
            show ((1 + (0 : ℝ)) * α : ℝ) = α by ring,
            show (1 + -x : ℝ) = 1 - x by ring,
            jacobiY1Neg_def, ← hgW10_apply, hsig, ha_eq, hb_eq,
            show 1 + ((-α : ℝ) : ℂ) = 1 - (α : ℂ) by push_cast; ring, hconn, h11, h21]
          dsimp only [w_neg, w_pos]
          rw [show (1 + -x : ℝ) = 1 - x by ring]
          linear_combination (-Complex.Gamma (1 - (α : ℂ)) * digammaPairDivGamma aμ bμ) * heul
        have hw_diff : DifferentiableOn ℝ w_neg (Set.Ioo (-1) 1) :=
          (differentiableOn_cpow_y2ZeroPos α z).comp differentiable_neg.differentiableOn
            mapsTo_neg_Ioo
        have hneg_t : Tendsto (fun t : ℝ ↦ -t) (nhdsWithin (-1) (Set.Ioi (-1)))
            (nhdsWithin 1 (Set.Iio 1)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa only [neg_neg] using (tendsto_neg (-1 : ℝ)).mono_left nhdsWithin_le_nhds)
            (by filter_upwards [self_mem_nhdsWithin] with t ht using mem_Iio.mpr
                  (by linarith [mem_Ioi.mp ht]))
        have hw_inv : (fun s : ℝ ↦ w_neg (-s)) = w_pos :=
          funext fun s ↦ by dsimp only [w_neg]; rw [neg_neg]
        have hw_lim1 : Tendsto (jacobiWronskIntegrandNeg α 0 w_neg)
            (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 (-2)) := by
          have ht := ((tendsto_jacobiWronskIntegrandPos_cpow_y2ZeroPos α z).comp hneg_t).neg
          refine ht.congr fun t ↦ ?_
          have hc := jacobiWronskIntegrandPos_comp_neg 0 α w_neg (-t)
          simp only [lt_irrefl, ↓reduceIte, neg_neg, hw_inv] at hc
          dsimp only [Function.comp_apply]
          rw [hc]; ring
        have hw_lim2 : Tendsto (jacobiWronskPrimeIntegrandNeg α 0 w_neg)
            (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
          have ht := (tendsto_jacobiWronskPrimeIntegrandPos_cpow_y2ZeroPos α z).comp hneg_t
          refine ht.congr fun t ↦ ?_
          have hc := jacobiWronskPrimeIntegrandPos_comp_neg 0 α w_neg (-t)
          simp only [lt_irrefl, ↓reduceIte, one_mul, neg_neg, hw_inv] at hc
          exact hc
        have hev_oo : ∀ᶠ t : ℝ in nhdsWithin (-1) (Set.Ioi (-1)), t ∈ Set.Ioo (-1 : ℝ) 1 := by
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with t h1 h2
            using ⟨h1, h2⟩
        have hφ_diff : DifferentiableOn ℝ (jacobiPhi0 α 0 z) (Set.Ioo (-1) 1) :=
          (contDiffOn_jacobiPhi0 α 0 z).differentiableOn (by simp)
        let k₁ : ℂ := (2 : ℂ) ^ (α : ℂ) *
          (-Complex.Gamma (1 - (α : ℂ)) * digammaPairDivGamma aμ bμ * (2 : ℂ) ^ (-(α : ℂ)))
        let k₂ : ℂ := -(2 : ℂ) ^ (α : ℂ) *
          (Complex.Gamma (1 - (α : ℂ)) / (Complex.Gamma aμ * Complex.Gamma bμ))
        have hR_eq : EqOn (jacobiRightL2Sol α 0 z)
            (fun t ↦ k₁ * jacobiPhi0 α 0 z t + k₂ * w_neg t) (Set.Ioo (-1) 1) := fun t ht ↦ by
          rw [jacobiRightL2Sol_of_neg hα_neg, hexp t ht]; dsimp only [k₁, k₂]; ring
        have h2_cancel : (2 : ℂ) ^ (α : ℂ) * (2 : ℂ) ^ (-(α : ℂ)) = 1 := by
          rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]
        have hk₁ : k₁ = C_φ := by
          dsimp only [k₁, C_φ]; linear_combination (-Complex.Gamma (1 - (α : ℂ)) *
            digammaPairDivGamma aμ bμ) * h2_cancel
        have hk₂ : k₂ * (-2) = C_θ := by
          dsimp only [k₂, C_θ]
          rw [Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]; ring
        have hlim1 : Tendsto (jacobiWronskIntegrandNeg α 0 (jacobiRightL2Sol α 0 z))
            (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 C_θ) := by
          have hl := ((tendsto_jacobiWronskIntegrandNeg_jacobiPhi0 α hβ z).const_mul k₁).add
            (hw_lim1.const_mul k₂)
          rw [mul_zero, zero_add, hk₂] at hl
          refine hl.congr' ?_
          filter_upwards [hev_oo] with t ht
          have hev_eq := eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hR_eq
          exact ((jacobiWronskIntegrandNeg_congr_nhds α 0 hev_eq).trans
            (jacobiWronskIntegrandNeg_add_smul α 0 k₁ k₂ hφ_diff hw_diff ht)).symm
        have hlim2 : Tendsto (jacobiWronskPrimeIntegrandNeg α 0 (jacobiRightL2Sol α 0 z))
            (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 C_φ) := by
          have hl := ((tendsto_jacobiWronskPrimeIntegrandNeg_jacobiPhi0 α hβ z).const_mul k₁).add
            (hw_lim2.const_mul k₂)
          have hval : k₁ * 1 + k₂ * 0 = C_φ := by rw [mul_one, mul_zero, add_zero, hk₁]
          rw [hval] at hl
          refine hl.congr' ?_
          filter_upwards [hev_oo] with t ht
          have hev_eq := eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hR_eq
          exact ((jacobiWronskPrimeIntegrandNeg_congr_nhds α 0 hev_eq).trans
            (jacobiWronskPrimeIntegrandNeg_add_smul α 0 k₁ k₂ hφ_diff hw_diff ht)).symm
        exact eq_theta0_phi0_of_tendsto_wronskNeg α hβ z
          (isSLQuasiSol_jacobiRightL2Sol (Or.inl hle) 0 z) hlim1 hlim2
      · have hden_ne : Complex.Gamma aμ * Complex.Gamma bμ ≠ 0 :=
          fun h0 ↦ hCθ (by dsimp only [C_θ]; rw [h0, div_zero])
        obtain ⟨hΓa_ne, hΓb_ne⟩ := mul_ne_zero_iff.mp hden_ne
        have ha_nn : ∀ m : ℕ, aμ ≠ -(m : ℂ) := fun m hm ↦
          hΓa_ne (hm ▸ Complex.Gamma_neg_nat_eq_zero m)
        have hb_nn : ∀ m : ℕ, bμ ≠ -(m : ℂ) := fun m hm ↦
          hΓb_ne (hm ▸ Complex.Gamma_neg_nat_eq_zero m)
        have hΓ_ne : Complex.Gamma (1 - (α : ℂ)) ≠ 0 := by
          rwa [show 1 - (α : ℂ) = 1 + (μ : ℂ) by rw [habs]; push_cast; ring]
        have h2_ne := two_cpow_inv_ne_zero ((α : ℂ) + 1)
        dsimp only [C_φ, C_θ]
        rw [digammaPairDivGamma_eq_digamma ha_nn hb_nn, jacobiWeylM_def]
        simp only [lt_irrefl, ↓reduceIte]
        change (-Complex.Gamma (1 - (α : ℂ)) *
            ((Complex.digamma aμ + Complex.digamma bμ +
              2 * (Real.eulerMascheroniConstant : ℂ)) /
              (Complex.Gamma aμ * Complex.Gamma bμ))) /
          ((2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 - (α : ℂ)) /
            (Complex.Gamma aμ * Complex.Gamma bμ)) =
          -(2 : ℂ) ^ (-((α : ℂ) + 1)) *
            (2 * (Real.eulerMascheroniConstant : ℂ) +
              Complex.digamma aμ + Complex.digamma bμ)
        rw [Complex.cpow_neg]
        field_simp [hΓa_ne, hΓb_ne, hΓ_ne, h2_ne]
        ring
    · have hα_0 : 0 ≤ α := by linarith
      have habs : μ = α := abs_of_pos (by linarith)
      let C_θ : ℂ := (2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) /
        (Complex.Gamma aμ * Complex.Gamma bμ)
      let C_φ : ℂ := -Complex.Gamma (1 + (α : ℂ)) * digammaPairDivGamma aμ bμ
      refine ⟨C_θ, C_φ, fun x hx ↦ ?_, fun hCθ ↦ ?_⟩
      · have hξ : (1 - x) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have hab : ∀ n : ℕ, aμ + bμ + n ≠ 0 := fun n h ↦ by
          dsimp only [aμ, bμ] at h
          rw [jacobiParamA_add_neg, add_zero, habs] at h
          have hr : 1 + α + (n : ℝ) = 0 := by exact_mod_cast h
          linarith [Nat.cast_nonneg (α := ℝ) n]
        have hconn := hgW10_add_connection_entire hab hξ
        have hsum : aμ + bμ = 1 + (α : ℂ) := by
          dsimp only [aμ, bμ]; rw [jacobiParamA_add_neg, add_zero, habs]
        have h11 : hgW11 aμ bμ (aμ + bμ) ((1 - x) / 2) = jacobiPhi0 α 0 z x := by
          rw [hgW11_apply, show aμ + bμ - (aμ + bμ) + 1 = 1 + ((0 : ℝ) : ℂ) by
              rw [Complex.ofReal_zero]; ring,
            show (1 - (1 - x) / 2 : ℝ) = (1 + x) / 2 by ring,
            jacobiPhi0_of_nonneg α le_rfl, jacobiY1Neg_def]
          dsimp only [aμ, bμ]; rw [Complex.ofReal_zero, habs]
        have h21 : hgW21Ln aμ bμ ((1 - x) / 2) =
            -(2 : ℂ) ^ ((α : ℂ) + 1) * jacobiTheta0 α 0 z x := by
          have h2_inv : (2 : ℂ) ^ ((α : ℂ) + 1) * (2 : ℂ) ^ (-((α : ℂ) + 1)) = 1 := by
            rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]
          rw [hgW21Ln_apply, ← hgW20Ln_apply, show (1 - (1 - x) / 2 : ℝ) = (1 + x) / 2 by ring,
            jacobiTheta0_zero, jacobiY2ZeroNeg_apply]
          dsimp only [aμ, bμ]; rw [habs]
          linear_combination -hgW20Ln (jacobiParamA α 0 σ) (jacobiParamA α 0 (-σ))
            ((1 + x) / 2) * h2_inv
        dsimp only
        rw [jacobiRightL2Sol_of_nonneg hα_0, jacobiY1Pos_def, ← hgW10_apply]
        have ha_eq : jacobiParamA (α : ℂ) ((0 : ℝ) : ℂ) (jacobiSigma α 0 z) = aμ := by
          dsimp only [aμ]; rw [Complex.ofReal_zero, habs]
        have hb_eq : jacobiParamA (α : ℂ) ((0 : ℝ) : ℂ) (-jacobiSigma α 0 z) = bμ := by
          dsimp only [bμ]; rw [Complex.ofReal_zero, habs]
        rw [ha_eq, hb_eq, ← hsum, hconn, h11, h21, hsum]
        dsimp only [C_θ, C_φ]; ring
      · have hden_ne : Complex.Gamma aμ * Complex.Gamma bμ ≠ 0 :=
          fun h0 ↦ hCθ (by dsimp only [C_θ]; rw [h0, div_zero])
        obtain ⟨hΓa_ne, hΓb_ne⟩ := mul_ne_zero_iff.mp hden_ne
        have ha_nn : ∀ m : ℕ, aμ ≠ -(m : ℂ) := fun m hm ↦
          hΓa_ne (hm ▸ Complex.Gamma_neg_nat_eq_zero m)
        have hb_nn : ∀ m : ℕ, bμ ≠ -(m : ℂ) := fun m hm ↦
          hΓb_ne (hm ▸ Complex.Gamma_neg_nat_eq_zero m)
        have hΓ_ne : Complex.Gamma (1 + (α : ℂ)) ≠ 0 := by rwa [← habs]
        have h2_ne := two_cpow_inv_ne_zero ((α : ℂ) + 1)
        dsimp only [C_φ, C_θ]
        rw [digammaPairDivGamma_eq_digamma ha_nn hb_nn, jacobiWeylM_def]
        simp only [lt_irrefl, ↓reduceIte]
        change (-Complex.Gamma (1 + (α : ℂ)) *
            ((Complex.digamma aμ + Complex.digamma bμ +
              2 * (Real.eulerMascheroniConstant : ℂ)) /
              (Complex.Gamma aμ * Complex.Gamma bμ))) /
          ((2 : ℂ) ^ ((α : ℂ) + 1) * Complex.Gamma (1 + (α : ℂ)) /
            (Complex.Gamma aμ * Complex.Gamma bμ)) =
          -(2 : ℂ) ^ (-((α : ℂ) + 1)) *
            (2 * (Real.eulerMascheroniConstant : ℂ) +
              Complex.digamma aμ + Complex.digamma bμ)
        rw [Complex.cpow_neg]
        field_simp [hΓa_ne, hΓb_ne, hΓ_ne, h2_ne]
        ring
  · -- Nonzero β: unified treatment of Cases (I), (III), (IV), (VI)
    let A₁ : ℂ := Complex.Gamma (1 + (μ : ℂ)) * Complex.Gamma (-(β : ℂ)) /
      (Complex.Gamma (jacobiParamA μ (-β) σ) * Complex.Gamma (jacobiParamA μ (-β) (-σ)))
    let A₂ : ℂ := Complex.Gamma (1 + (μ : ℂ)) * Complex.Gamma (β : ℂ) /
      (Complex.Gamma (jacobiParamA μ β σ) * Complex.Gamma (jacobiParamA μ β (-σ)))
    have hy_conn : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        jacobiRightL2Sol α β z x =
          A₁ * jacobiY1Neg α β z x + (A₂ * (2 : ℂ) ^ (β : ℂ)) * jacobiY2Neg α β z x := by
      intro x hx
      have hc := not_int_one_add_beta hβ hβ0
      have hw20 : hgW20 (jacobiParamA α β σ) (jacobiParamA α β (-σ)) (1 + (β : ℂ))
          ((1 + x) / 2) = (2 : ℂ) ^ (β : ℂ) * jacobiY2Neg α β z x :=
        (h12_eq hx.1).resolve_right hβ0
      rcases hα with hle | hge
      · have hα_neg : α < 0 := by linarith
        have hα_ne : α ≠ 0 := hα_neg.ne
        have habs : μ = -α := abs_of_neg hα_neg
        have hcab : ∀ n : ℕ,
            (1 + (β : ℂ)) - jacobiParamA α β σ - jacobiParamA α β (-σ) + 1 + n ≠ 0 := fun n h ↦ by
          rw [sub_sub, jacobiParamA_add_neg,
            show (1 + (β : ℂ)) - (1 + (α : ℂ) + (β : ℂ)) + 1 = 1 + (μ : ℂ) by
              rw [habs]; push_cast; ring] at h
          have hr : 1 + μ + (n : ℝ) = 0 := by exact_mod_cast h
          linarith [Nat.cast_nonneg (α := ℝ) n]
        have h21 := hgW21_connection hcab hc (mapsTo_half_one_add hx)
        dsimp only at h21
        have hy2 : (2 : ℂ) ^ (α : ℂ) * jacobiY2Pos α β z x =
            hgW21 (jacobiParamA α β σ) (jacobiParamA α β (-σ)) (1 + (β : ℂ)) ((1 + x) / 2) := by
          rw [hgW21_apply, jacobiY2Pos_of_ne_zero hα_ne,
            show (1 + (β : ℂ)) - jacobiParamA α β σ - jacobiParamA α β (-σ) = -(α : ℂ) by
              rw [sub_sub, jacobiParamA_add_neg]; ring,
            show (1 - (1 + x) / 2 : ℝ) = (1 - x) / 2 by ring,
            show (((1 - x) / 2 : ℝ) : ℂ) ^ (-(α : ℂ)) =
              (2 : ℂ) ^ (α : ℂ) * ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) by
              rw [show (1 - x) / 2 = 2⁻¹ * (1 - x) by ring, Complex.ofReal_mul,
                Complex.mul_cpow_ofReal_nonneg (by norm_num) (sub_pos.mpr hx.2).le,
                Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (by norm_num),
                ← Complex.cpow_neg]; push_cast; simp,
            show (1 + (β : ℂ)) - jacobiParamA α β σ = jacobiParamA (-(α : ℂ)) β (-σ) by
              simp only [jacobiParamA_apply]; ring,
            show (1 + (β : ℂ)) - jacobiParamA α β (-σ) = jacobiParamA (-(α : ℂ)) β σ by
              simp only [jacobiParamA_apply]; ring,
            ordinaryHypergeometric_comm (jacobiParamA (-(α : ℂ)) β (-σ)),
            show -(α : ℂ) + 1 = 1 - (α : ℂ) by ring]
          dsimp only [σ]; ring
        rw [jacobiRightL2Sol_of_neg hα_neg, hy2, h21, hw20, hgW10_apply, ← jacobiY1Neg_def]
        dsimp only [A₁, A₂]
        rw [habs,
          show 1 + (1 + (β : ℂ)) - jacobiParamA α β σ - jacobiParamA α β (-σ) =
            1 + ((-α : ℝ) : ℂ) by rw [sub_sub, jacobiParamA_add_neg]; push_cast; ring,
          show 1 - (1 + (β : ℂ)) = -(β : ℂ) by ring,
          show 1 + (β : ℂ) - 1 = (β : ℂ) by ring,
          show 1 - jacobiParamA α β σ = jacobiParamA ((-α : ℝ) : ℂ) (-(β : ℂ)) (-σ) by
            simp only [jacobiParamA_apply]; push_cast; ring,
          show 1 - jacobiParamA α β (-σ) = jacobiParamA ((-α : ℝ) : ℂ) (-(β : ℂ)) σ by
            simp only [jacobiParamA_apply]; push_cast; ring,
          show (1 + (β : ℂ)) - jacobiParamA α β σ = jacobiParamA ((-α : ℝ) : ℂ) (β : ℂ) (-σ) by
            simp only [jacobiParamA_apply]; push_cast; ring,
          show (1 + (β : ℂ)) - jacobiParamA α β (-σ) = jacobiParamA ((-α : ℝ) : ℂ) (β : ℂ) σ by
            simp only [jacobiParamA_apply]; push_cast; ring]
        ring
      · have hα_0 : 0 ≤ α := by linarith
        have habs : μ = α := abs_of_pos (by linarith)
        have hcab : ∀ n : ℕ,
            jacobiParamA α β σ + jacobiParamA α β (-σ) - (1 + (β : ℂ)) + 1 + n ≠ 0 := fun n h ↦ by
          rw [jacobiParamA_add_neg,
            show 1 + (α : ℂ) + (β : ℂ) - (1 + (β : ℂ)) + 1 = 1 + (μ : ℂ) by
              rw [habs]; ring] at h
          have hr : 1 + μ + (n : ℝ) = 0 := by exact_mod_cast h
          linarith [Nat.cast_nonneg (α := ℝ) n]
        have h11 := hgW11_connection hcab hc (mapsTo_half_one_add hx)
        dsimp only at h11
        have hy1 : jacobiY1Pos α β z x =
            hgW11 (jacobiParamA α β σ) (jacobiParamA α β (-σ)) (1 + (β : ℂ)) ((1 + x) / 2) := by
          rw [hgW11_apply, jacobiY1Pos_apply,
            show (1 - (1 + x) / 2 : ℝ) = (1 - x) / 2 by ring,
            jacobiParamA_add_neg,
            show 1 + (α : ℂ) + (β : ℂ) - (1 + (β : ℂ)) + 1 = 1 + (α : ℂ) by ring]
        rw [jacobiRightL2Sol_of_nonneg hα_0, hy1, h11, hw20, hgW10_apply, ← jacobiY1Neg_def]
        dsimp only [A₁, A₂]
        rw [habs, jacobiParamA_add_neg,
          show 1 + (α : ℂ) + (β : ℂ) - (1 + (β : ℂ)) + 1 = 1 + (α : ℂ) by ring,
          show 1 - (1 + (β : ℂ)) = -(β : ℂ) by ring,
          show 1 + (β : ℂ) - 1 = (β : ℂ) by ring,
          show jacobiParamA α β σ - (1 + (β : ℂ)) + 1 = jacobiParamA (α : ℂ) (-(β : ℂ)) σ by
            simp only [jacobiParamA_apply]; ring,
          show jacobiParamA α β (-σ) - (1 + (β : ℂ)) + 1 = jacobiParamA (α : ℂ) (-(β : ℂ)) (-σ) by
            simp only [jacobiParamA_apply]; ring]
        ring
    have h2_sum : (2 : ℂ) ^ (β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) =
        (2 : ℂ) ^ ((1 + α + β : ℝ) : ℂ) := by
      rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; push_cast; ring
    have h2_inv : (2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1) = 1 := by
      rw [← Complex.cpow_add _ _ two_ne_zero, neg_add_cancel, Complex.cpow_zero]
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0
    obtain ⟨_, hΓ_pos_id⟩ := gamma_prod_beta_ne_zero hβ0
    rcases lt_or_gt_of_ne hβ0 with hβ_neg | hβ_pos
    · -- Cases (I) & (IV): β < 0
      refine ⟨A₁, -A₂ * (2 : ℂ) ^ ((1 + α + β : ℝ) : ℂ) * (β : ℂ), fun x hx ↦ ?_, fun hA₁ ↦ ?_⟩
      · dsimp only
        rw [hy_conn x hx, jacobiTheta0_of_neg α hβ_neg, jacobiPhi0_of_neg α hβ_neg, ← h2_sum]
        calc A₁ * jacobiY1Neg α β z x +
              A₂ * (2 : ℂ) ^ (β : ℂ) * jacobiY2Neg α β z x
            = A₁ * jacobiY1Neg α β z x + A₂ * (2 : ℂ) ^ (β : ℂ) *
                (((2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1)) *
                  ((β : ℂ)⁻¹ * (β : ℂ))) * jacobiY2Neg α β z x := by
              rw [h2_inv, inv_mul_cancel₀ hβc, mul_one, mul_one]
          _ = _ := by ring
      · have hden1 : Complex.Gamma (jacobiParamA μ (-β) σ) *
            Complex.Gamma (jacobiParamA μ (-β) (-σ)) ≠ 0 :=
          fun h0 ↦ hA₁ (by dsimp only [A₁]; rw [h0, div_zero])
        have hΓmβ : Complex.Gamma (-(β : ℂ)) ≠ 0 :=
          Complex.Gamma_ne_zero fun m hm ↦ by
            have hr : -β = -(m : ℝ) := by exact_mod_cast hm
            linarith [hβ_neg, Nat.cast_nonneg (α := ℝ) m]
        have hG2_ne : Complex.Gamma (1 - (β : ℂ)) ≠ 0 :=
          Complex.Gamma_ne_zero fun m hm ↦ by
            have hr : 1 - β = -(m : ℝ) := by exact_mod_cast hm
            linarith [hβ_neg, Nat.cast_nonneg (α := ℝ) m]
        rw [jacobiWeylM_def, ite_eq_left_iff.mpr fun h ↦ absurd hβ_neg h]
        dsimp only [A₁, A₂, μ, σ] at *
        obtain ⟨hd1a, hd1b⟩ := mul_ne_zero_iff.mp hden1
        by_cases hden2 : Complex.Gamma (jacobiParamA (|α| : ℝ) β (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA (|α| : ℝ) β (-jacobiSigma α β z)) = 0
        · rw [hden2, div_zero, neg_zero, zero_mul, zero_mul, zero_div, div_zero, mul_zero]
        · obtain ⟨hd2a, hd2b⟩ := mul_ne_zero_iff.mp hden2
          field_simp [hΓμ, hΓmβ, hG2_ne, hd1a, hd1b, hd2a, hd2b]
          linear_combination -hΓ_pos_id
    · -- Cases (III) & (VI): 0 < β
      refine ⟨A₂ * (2 : ℂ) ^ ((1 + α + β : ℝ) : ℂ) * (β : ℂ), A₁, fun x hx ↦ ?_, fun hCθ ↦ ?_⟩
      · dsimp only
        rw [hy_conn x hx, jacobiTheta0_of_pos α hβ_pos, jacobiPhi0_of_nonneg α hβ_pos.le, ← h2_sum]
        calc A₁ * jacobiY1Neg α β z x +
              A₂ * (2 : ℂ) ^ (β : ℂ) * jacobiY2Neg α β z x
            = A₁ * jacobiY1Neg α β z x + A₂ * (2 : ℂ) ^ (β : ℂ) *
                (((2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1)) *
                  ((β : ℂ)⁻¹ * (β : ℂ))) * jacobiY2Neg α β z x := by
              rw [h2_inv, inv_mul_cancel₀ hβc, mul_one, mul_one]
          _ = _ := by ring
      · have hden2 : Complex.Gamma (jacobiParamA μ β σ) *
            Complex.Gamma (jacobiParamA μ β (-σ)) ≠ 0 :=
          fun h0 ↦ hCθ (by dsimp only [A₂]; rw [h0, div_zero, zero_mul, zero_mul])
        have hΓβ : Complex.Gamma (β : ℂ) ≠ 0 :=
          Complex.Gamma_ne_zero fun m hm ↦ by
            have hr : β = -(m : ℝ) := by exact_mod_cast hm
            linarith [hβ_pos, Nat.cast_nonneg (α := ℝ) m]
        have h2_ne := two_cpow_inv_ne_zero ((1 + α + β : ℝ) : ℂ)
        rw [jacobiWeylM_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hβ_pos.not_gt,
          ite_eq_right_iff.mpr fun heq ↦ absurd heq hβ_pos.ne',
          show ((-1 - α - β : ℝ) : ℂ) = -((1 + α + β : ℝ) : ℂ) by push_cast; ring,
          Complex.cpow_neg]
        dsimp only [A₁, A₂, μ, σ] at *
        obtain ⟨hd2a, hd2b⟩ := mul_ne_zero_iff.mp hden2
        by_cases hden1 : Complex.Gamma (jacobiParamA (|α| : ℝ) (-β) (jacobiSigma α β z)) *
            Complex.Gamma (jacobiParamA (|α| : ℝ) (-β) (-jacobiSigma α β z)) = 0
        · rw [hden1, div_zero, zero_div, div_zero, mul_zero]
        · obtain ⟨hd1a, hd1b⟩ := mul_ne_zero_iff.mp hden1
          have hG1 : Complex.Gamma (1 + (β : ℂ)) ≠ 0 :=
            Complex.Gamma_ne_zero fun m hm ↦ by
              have hr : 1 + β = -(m : ℝ) := by exact_mod_cast hm
              linarith [hβ_pos, Nat.cast_nonneg (α := ℝ) m]
          field_simp [hΓμ, hΓβ, hG1, hd1a, hd1b, hd2a, hd2b, hβc, h2_ne]
          linear_combination hΓ_pos_id

/-! ### 3. Operator Identification of `jacobiPsi0` and `jacobiWeylM` -/

/-- **Identification of `slOneLCWeylM` and `slOneLCWeylSol` with `jacobiWeylM` and `jacobiPsi0`**
(`(1257)` and `(6.27)`–`(6.32)`): for `α ∈ (-∞, -1] ∪ [1, ∞)`, `β ∈ (-1, 1)`, and
`z ∈ ρ(T_{0,α,β})`,
1. `slOneLCWeylM` equals `jacobiWeylM α β z`.
2. `slMaxRep0` of `slOneLCWeylSol` equals `jacobiPsi0 α β z` on `(-1, 1)` (and hence a.e. in
   `L²((-1, 1); r_{α,β} dx)`).
3. `jacobiPsi0 α β z ∈ L²((c, 1); r_{α,β} dx)` for every `c ∈ (-1, 1)` (`(1257)`), with
   `\wti ψ_{0,α,β}(z, -1) = 1` and `\wti ψ'_{0,α,β}(z, -1) = m_{0,α,β}(z)`. -/
theorem slOneLCWeylM_and_Sol_jacobi {α β : ℝ} (hα : α ≤ -1 ∨ 1 ≤ α) (hβ : β ∈ Set.Ioo (-1) 1)
    {z : ℂ}
    (hz : z ∈ (slOneLCExt (jacobiHyp2_1 α β) (jacobiOneLCFrame1 α hβ)
      (jacobiOneLCFrame2 α hβ) 0).resolventSet) :
    let h := jacobiHyp2_1 α β
    let v₁ : (slMaxOp h).domain := jacobiOneLCFrame1 α hβ
    let v₂ : (slMaxOp h).domain := jacobiOneLCFrame2 α hβ
    slOneLCWeylM h v₁ v₂ z = jacobiWeylM α β z ∧
    EqOn (slMaxRep0 h (slOneLCWeylSol h v₁ v₂ z)) (jacobiPsi0 α β z) (Set.Ioo (-1) 1) ∧
    ((slOneLCWeylSol h v₁ v₂ z : jacobiHilbert α β) : ℝ → ℂ) =ᵐ[
      slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)] jacobiPsi0 α β z ∧
    (∀ c ∈ Set.Ioo (-1 : ℝ) 1,
      MemLp (jacobiPsi0 α β z) 2 (slMeasure (c : EReal) ((1 : ℝ) : EReal) (jacobiR α β))) ∧
    jacobiWronskTildeNeg α β (jacobiPsi0 α β z) = 1 ∧
    jacobiWronskTildePrimeNeg α β (jacobiPsi0 α β z) = jacobiWeylM α β z := by
  intro h v₁ v₂
  have hoo := openInterval_coe_coe (-1) 1
  have hv : IsRealSLLeftBoundaryFrame h v₁ v₂ := isRealSLLeftBoundaryFrame_jacobiOneLCFrame α hβ
  have hmem := memLp_jacobiRightL2Sol hα hβ z
  have hsol := isSLQuasiSol_jacobiRightL2Sol hα β z
  let Y_lp : jacobiHilbert α β := hmem.toLp (jacobiRightL2Sol α β z)
  have hsol' : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
      (jacobiP α β) (jacobiQ α β) (jacobiR α β)
      (jacobiRightL2Sol α β z)
      (fun x ↦ (jacobiP α β x : ℂ) * deriv (jacobiRightL2Sol α β z) x)
      ((z • Y_lp : jacobiHilbert α β) : ℝ → ℂ) :=
    hsol.congr_rhs h (by
      filter_upwards [hmem.coeFn_toLp, Lp.coeFn_smul z Y_lp] with t ht1 ht2
      rw [ht2, Pi.smul_apply, smul_eq_mul, ht1])
  have hY_dom : Y_lp ∈ (slMaxOp h).domain :=
    (mem_slMaxOp_domain_iff h Y_lp).mpr
      ⟨jacobiRightL2Sol α β z, _, z • Y_lp, hsol', hmem.coeFn_toLp.symm⟩
  let Y : (slMaxOp h).domain := ⟨Y_lp, hY_dom⟩
  have hY_op : slMaxOp h Y = z • (Y : jacobiHilbert α β) :=
    slMaxOp_apply_eq_of_isSLQuasiSol h (g := Y) hsol' hmem.coeFn_toLp.symm
  obtain ⟨hY_rep0, _, _⟩ := eqOn_slMaxRep_of_isSLQuasiSol (g := Y) h hsol' hmem.coeFn_toLp.symm
  obtain ⟨C_θ, C_φ, hconn, hdiv⟩ := jacobiRightL2Sol_connection hα hβ z
  have hc1_Y : ContDiffOn ℝ 1 (jacobiRightL2Sol α β z) (Set.Ioo (-1) 1) :=
    (contDiffOn_jacobiRightL2Sol α β z).of_le le_top
  obtain ⟨hbc1_eq, hbc2_eq⟩ :=
    (bcValLeft_jacobiOneLCFrame_limits_and_wronskTilde α hβ Y).1 hc1_Y hmem.coeFn_toLp.symm
  have hev_oo : ∀ᶠ x : ℝ in nhdsWithin (-1) (Set.Ioi (-1)), x ∈ Set.Ioo (-1 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with x h1 h2 using ⟨h1, h2⟩
  have hθ_diff : DifferentiableOn ℝ (jacobiTheta0 α β z) (Set.Ioo (-1) 1) :=
    (contDiffOn_jacobiTheta0 α β z).differentiableOn (by simp)
  have hφ_diff : DifferentiableOn ℝ (jacobiPhi0 α β z) (Set.Ioo (-1) 1) :=
    (contDiffOn_jacobiPhi0 α β z).differentiableOn (by simp)
  have hlim1 : Tendsto (jacobiWronskIntegrandNeg α β (jacobiRightL2Sol α β z))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 C_θ) := by
    have hl := ((tendsto_jacobiWronskIntegrandNeg_jacobiTheta0 α hβ z).const_mul C_θ).add
      ((tendsto_jacobiWronskIntegrandNeg_jacobiPhi0 α hβ z).const_mul C_φ)
    rw [mul_one, mul_zero, add_zero] at hl
    refine hl.congr' ?_
    filter_upwards [hev_oo] with x hx
    have hev_eq := eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hconn
    exact ((jacobiWronskIntegrandNeg_congr_nhds α β hev_eq).trans
      (jacobiWronskIntegrandNeg_add_smul α β C_θ C_φ hθ_diff hφ_diff hx)).symm
  have hlim2 : Tendsto (jacobiWronskPrimeIntegrandNeg α β (jacobiRightL2Sol α β z))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 C_φ) := by
    have hl := ((tendsto_jacobiWronskPrimeIntegrandNeg_jacobiTheta0 α hβ z).const_mul C_θ).add
      ((tendsto_jacobiWronskPrimeIntegrandNeg_jacobiPhi0 α hβ z).const_mul C_φ)
    rw [mul_zero, mul_one, zero_add] at hl
    refine hl.congr' ?_
    filter_upwards [hev_oo] with x hx
    have hev_eq := eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hconn
    exact ((jacobiWronskPrimeIntegrandNeg_congr_nhds α β hev_eq).trans
      (jacobiWronskPrimeIntegrandNeg_add_smul α β C_θ C_φ hθ_diff hφ_diff hx)).symm
  have hbc1_Y : bcVal1Left h v₂ Y = C_θ := hbc1_eq.trans (jacobiWronskTildeNeg_eq_of_tendsto hlim1)
  have hbc2_Y : bcVal2Left h v₁ Y = C_φ :=
    hbc2_eq.trans (jacobiWronskTildePrimeNeg_eq_of_tendsto hlim2)
  have hCθ_ne : C_θ ≠ 0 := by
    intro h0
    let T₀ := slOneLCExt h v₁ v₂ 0
    have hmem_T₀ : (Y : jacobiHilbert α β) ∈ T₀.domain :=
      (mem_slOneLCExt_zero_domain_of_mem h v₁ v₂ Y).mpr (hbc1_Y.trans h0)
    have hT₀_op : T₀ ⟨Y.1, hmem_T₀⟩ = z • (Y : jacobiHilbert α β) :=
      (slOneLCExt_apply_eq h v₁ v₂ 0 ⟨Y.1, hmem_T₀⟩).trans hY_op
    have hY_zero : Y_lp = 0 :=
      congrArg Subtype.val (T₀.eq_zero_of_apply_eq_smul hz ⟨Y.1, hmem_T₀⟩ hT₀_op)
    have hrep_zero : EqOn (jacobiRightL2Sol α β z) 0 (Set.Ioo (-1) 1) := by
      have hae0 : jacobiRightL2Sol α β z =ᵐ[slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
          (jacobiR α β)] (0 : ℝ → ℂ) :=
        hmem.coeFn_toLp.symm.trans (by
          change (Y_lp : ℝ → ℂ) =ᵐ[_] 0
          rw [hY_zero]
          exact Lp.coeFn_zero ℂ 2 _)
      obtain ⟨h0_on, _⟩ := hsol.1.eqOn_of_ae_eq h
        (IsQuasiDiffPair.zero ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β)) hae0
      exact hoo ▸ h0_on
    exact not_eqOn_zero_jacobiRightL2Sol hα β z hrep_zero
  have hψ_eq : C_θ⁻¹ • Y = slOneLCWeylSol h v₁ v₂ z := by
    refine eq_slOneLCWeylSol_of_slMaxOp_eq hv hz ?_ ?_
    · rw [LinearPMap.map_smul, hY_op]
      change C_θ⁻¹ • (z • (Y : jacobiHilbert α β)) = z • (C_θ⁻¹ • (Y : jacobiHilbert α β))
      rw [smul_comm]
    · rw [bcVal1Left_smul, hbc1_Y, inv_mul_cancel₀ hCθ_ne]
  have hm_eq : slOneLCWeylM h v₁ v₂ z = jacobiWeylM α β z := by
    rw [slOneLCWeylM_def, ← hψ_eq, bcVal2Left_smul, hbc2_Y, inv_mul_eq_div, hdiv hCθ_ne]
  have hrep_ψ : EqOn (slMaxRep0 h (slOneLCWeylSol h v₁ v₂ z)) (jacobiPsi0 α β z)
      (Set.Ioo (-1) 1) := by
    intro x hx
    have hx_open : x ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by rwa [hoo]
    rw [← hψ_eq, (slMaxRep_smul h C_θ⁻¹ Y).1 hx_open]
    dsimp only
    rw [← hY_rep0 hx_open, hconn hx]
    dsimp only
    rw [jacobiPsi0_def, ← hdiv hCθ_ne]
    field_simp [hCθ_ne]
  have hae_ψ : ((slOneLCWeylSol h v₁ v₂ z : jacobiHilbert α β) : ℝ → ℂ) =ᵐ[
      slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)] jacobiPsi0 α β z := by
    refine (slMaxRep0_ae_eq h (slOneLCWeylSol h v₁ v₂ z)).symm.trans ?_
    rw [ae_slMeasure_eq h, hoo]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hrep_ψ hx
  have hmem_psi_all : MemLp (jacobiPsi0 α β z) 2
      (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)) :=
    (Lp.memLp (slOneLCWeylSol h v₁ v₂ z : jacobiHilbert α β)).ae_eq hae_ψ
  have hmem_c : ∀ c ∈ Set.Ioo (-1 : ℝ) 1,
      MemLp (jacobiPsi0 α β z) 2 (slMeasure (c : EReal) ((1 : ℝ) : EReal) (jacobiR α β)) := by
    intro c hc
    have hc_open : c ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by rwa [hoo]
    have hpsi_cont : ContinuousOn (jacobiPsi0 α β z)
        (openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)) := by
      rw [hoo]
      exact ((contDiffOn_jacobiTheta0 α β z).add
        (contDiffOn_const.mul (contDiffOn_jacobiPhi0 α β z))).continuousOn
    have hL2R : MemL2NearRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)
        (jacobiPsi0 α β z) :=
      ((memLp_slMeasure_iff_memL2NearLeft_and_memL2NearRight h hpsi_cont).mp hmem_psi_all).2
    exact (memL2NearRight_iff_forall h hpsi_cont).mp hL2R c hc_open
  have hpsi_fn : jacobiPsi0 α β z =
      fun t ↦ 1 * jacobiTheta0 α β z t + jacobiWeylM α β z * jacobiPhi0 α β z t :=
    funext fun t ↦ by rw [jacobiPsi0_def, one_mul]
  have hpsi_lim1 : jacobiWronskTildeNeg α β (jacobiPsi0 α β z) = 1 := by
    refine jacobiWronskTildeNeg_eq_of_tendsto ?_
    have hl := (tendsto_jacobiWronskIntegrandNeg_jacobiTheta0 α hβ z).add
      ((tendsto_jacobiWronskIntegrandNeg_jacobiPhi0 α hβ z).const_mul (jacobiWeylM α β z))
    rw [mul_zero, add_zero] at hl
    refine hl.congr' ?_
    filter_upwards [hev_oo] with x hx
    rw [hpsi_fn, jacobiWronskIntegrandNeg_add_smul α β 1 (jacobiWeylM α β z) hθ_diff hφ_diff hx,
      one_mul]
  have hpsi_lim2 : jacobiWronskTildePrimeNeg α β (jacobiPsi0 α β z) = jacobiWeylM α β z := by
    refine jacobiWronskTildePrimeNeg_eq_of_tendsto ?_
    have hl := (tendsto_jacobiWronskPrimeIntegrandNeg_jacobiTheta0 α hβ z).add
      ((tendsto_jacobiWronskPrimeIntegrandNeg_jacobiPhi0 α hβ z).const_mul (jacobiWeylM α β z))
    rw [mul_one, zero_add] at hl
    refine hl.congr' ?_
    filter_upwards [hev_oo] with x hx
    rw [hpsi_fn,
      jacobiWronskPrimeIntegrandNeg_add_smul α β 1 (jacobiWeylM α β z) hθ_diff hφ_diff hx,
      one_mul]
  exact ⟨hm_eq, hrep_ψ, hae_ψ, hmem_c, hpsi_lim1, hpsi_lim2⟩

end Papers.arxiv_2110_15913

end
