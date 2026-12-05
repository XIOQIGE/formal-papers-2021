module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaining Zhang, Min-Hsiu Hsieh, Liu Liu,
   Dacheng Tao, "Toward Trainability of Deep Quantum Neural Networks", arXiv:2112.15002,
   https://arxiv.org/abs/2112.15002. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15002.PauliGates
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Technical Lemmas (Appendix A of `arXiv:2112.15002`)

Uniform angle integration on `[0, 2π]`, commuting/anticommuting observable decomposition, and
the three technical lemmas in Appendix A of `arXiv:2112.15002` ("Toward Trainability of Deep
Quantum Neural Networks" by Kaining Zhang, Min-Hsiu Hsieh, Liu Liu, and Dacheng Tao).

## Main definitions

* `Papers.arxiv_2112_15002.uniformAngleMeasure`: the uniform probability measure on `[0, 2π]`,
  `ProbabilityTheory.cond volume (Set.Icc 0 (2 * Real.pi))`.
* `Papers.arxiv_2112_15002.commPart`, `Papers.arxiv_2112_15002.antiCommPart`:
  `O₁ = (O + G O G)/2` and `O₂ = (O - G O G)/2`.
* `Papers.arxiv_2112_15002.seqCircuit`: sequential `p`-parameter variational quantum circuit
  `V(θ) = V_p(θ_p) ⋯ V_1(θ_1)` (`main.tex`, Lemma `tqnn_params_shifting`).

## Main results

* `Papers.arxiv_2112_15002.lemma_parameter_shift_rule`: Lemma 1 (`tqnn_params_shifting`,
  `main.tex:464-470`, and Eq. `tqnn_gradient_calculate`).
* `Papers.arxiv_2112_15002.lemma_expectation_prod` (and `_of_isHermitian`, `_complex`):
  Lemma 2 (`tqnn_lemma_wawbwcwd`, `main.tex:493-502`).
* `Papers.arxiv_2112_15002.lemma_expectation_shift_sq` (and `_of_isHermitian`, `_complex`):
  Lemma 3 (`tqnn_lemma_w_plus_minus`, `main.tex:539-547`).
-/

public section

namespace Papers.arxiv_2112_15002

open Matrix MeasureTheory ProbabilityTheory Cslib.Quantum
open scoped ComplexOrder

/-! ### Uniform probability measure on `[0, 2π]` -/

/-- The uniform probability measure on `[0, 2π]`, formalized as Lebesgue measure conditioned on
`Set.Icc (0 : ℝ) (2 * Real.pi)`. -/
noncomputable def uniformAngleMeasure : Measure ℝ :=
  ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (0 : ℝ) (2 * Real.pi))

private theorem volume_Icc_two_pi :
    MeasureTheory.volume (Set.Icc (0 : ℝ) (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
  simp [Real.volume_Icc]

private theorem volume_Icc_two_pi_ne_zero :
    MeasureTheory.volume (Set.Icc (0 : ℝ) (2 * Real.pi)) ≠ 0 := by
  rw [volume_Icc_two_pi]
  exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'

private theorem volume_Icc_two_pi_ne_top :
    MeasureTheory.volume (Set.Icc (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
  rw [volume_Icc_two_pi]
  exact ENNReal.ofReal_ne_top

/-- `uniformAngleMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUniformAngle : IsProbabilityMeasure uniformAngleMeasure :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    volume_Icc_two_pi_ne_zero volume_Icc_two_pi_ne_top

/-- Integration against `uniformAngleMeasure` equals `(2π)⁻¹` times the interval integral on
`0 .. 2π`. -/
theorem integral_uniformAngleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ θ, f θ ∂uniformAngleMeasure = (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  rw [uniformAngleMeasure, ProbabilityTheory.cond, MeasureTheory.integral_smul_measure,
    volume_Icc_two_pi, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- Every continuous function on `ℝ` is integrable against `uniformAngleMeasure`. -/
theorem integrable_uniformAngleMeasure_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) :
    Integrable f uniformAngleMeasure := by
  rw [uniformAngleMeasure, ProbabilityTheory.cond]
  have hion : IntegrableOn f (Set.Icc (0 : ℝ) (2 * Real.pi)) volume :=
    hf.continuousOn.integrableOn_Icc
  exact hion.integrable.smul_measure (ENNReal.inv_ne_top.mpr volume_Icc_two_pi_ne_zero)

/-- `uniformAngleMeasure` is concentrated on the compact interval `[0, 2π]`. -/
theorem ae_mem_Icc_uniformAngleMeasure :
    ∀ᵐ θ ∂uniformAngleMeasure, θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
  ProbabilityTheory.ae_cond_mem measurableSet_Icc

/-- `uniformAngleMeasure` assigns measure `1` to `[0, 2π]`. -/
theorem uniformAngleMeasure_Icc :
    uniformAngleMeasure (Set.Icc (0 : ℝ) (2 * Real.pi)) = 1 :=
  ProbabilityTheory.cond_apply_self volume_Icc_two_pi_ne_zero volume_Icc_two_pi_ne_top

private theorem integral_ofReal_uniformAngle {f : ℝ → ℝ} (hf : Integrable f uniformAngleMeasure) :
    ∫ θ, (f θ : ℂ) ∂uniformAngleMeasure = ((∫ θ, f θ ∂uniformAngleMeasure : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf

/-- `𝔼[cos(2θ)] = 0` for `θ ~ Unif[0, 2π]`. -/
theorem integral_cos_two_mul_uniformAngle :
    ∫ θ, Real.cos (2 * θ) ∂uniformAngleMeasure = 0 := by
  rw [integral_uniformAngleMeasure, smul_eq_mul]
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi)
    (c := (2 : ℝ)) (f := Real.cos) (by norm_num)
  rw [h, smul_eq_mul, integral_cos]
  have hsin : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : (2 : ℝ) * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  simp [hsin]

/-- `𝔼[sin(2θ)] = 0` for `θ ~ Unif[0, 2π]`. -/
theorem integral_sin_two_mul_uniformAngle :
    ∫ θ, Real.sin (2 * θ) ∂uniformAngleMeasure = 0 := by
  rw [integral_uniformAngleMeasure, smul_eq_mul]
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi)
    (c := (2 : ℝ)) (f := Real.sin) (by norm_num)
  rw [h, smul_eq_mul, integral_sin]
  have hcos : Real.cos (2 * (2 * Real.pi)) = 1 := by
    have : (2 : ℝ) * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.cos_nat_mul_pi]
    norm_num
  simp [hcos]

/-- `𝔼[cos(2θ) sin(2θ)] = 0` for `θ ~ Unif[0, 2π]`. -/
theorem integral_cos_two_mul_mul_sin_two_mul_uniformAngle :
    ∫ θ, Real.cos (2 * θ) * Real.sin (2 * θ) ∂uniformAngleMeasure = 0 := by
  rw [integral_uniformAngleMeasure, smul_eq_mul]
  have hrew : (fun θ : ℝ ↦ Real.cos (2 * θ) * Real.sin (2 * θ)) =
      fun θ ↦ Real.sin (2 * θ) * Real.cos (2 * θ) := by
    ext θ; ring
  rw [hrew]
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi)
    (c := (2 : ℝ)) (f := fun x ↦ Real.sin x * Real.cos x) (by norm_num)
  rw [h, smul_eq_mul, integral_sin_mul_cos₁]
  have hsin : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : (2 : ℝ) * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  simp [hsin]

/-- `𝔼[cos(2θ)²] = 1/2` for `θ ~ Unif[0, 2π]`. -/
theorem integral_cos_two_mul_sq_uniformAngle :
    ∫ θ, Real.cos (2 * θ) ^ 2 ∂uniformAngleMeasure = 1 / 2 := by
  rw [integral_uniformAngleMeasure, smul_eq_mul]
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi)
    (c := (2 : ℝ)) (f := fun x ↦ Real.cos x ^ 2) (by norm_num)
  rw [h, smul_eq_mul, integral_cos_sq]
  have hsin : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : (2 : ℝ) * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [mul_zero, Real.sin_zero, hsin, sub_zero, zero_add]
  field_simp [hpi]

/-- `𝔼[sin(2θ)²] = 1/2` for `θ ~ Unif[0, 2π]`. -/
theorem integral_sin_two_mul_sq_uniformAngle :
    ∫ θ, Real.sin (2 * θ) ^ 2 ∂uniformAngleMeasure = 1 / 2 := by
  rw [integral_uniformAngleMeasure, smul_eq_mul]
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi)
    (c := (2 : ℝ)) (f := fun x ↦ Real.sin x ^ 2) (by norm_num)
  rw [h, smul_eq_mul, integral_sin_sq]
  have hsin : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : (2 : ℝ) * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [mul_zero, Real.sin_zero, hsin, zero_mul, sub_zero, zero_add]
  field_simp [hpi]

private theorem integral_trig_prod_complex (a₁ b₁ c₁ a₂ b₂ c₂ : ℂ) :
    ∫ θ, (a₁ + (Real.cos (2 * θ) : ℂ) * b₁ - (Real.sin (2 * θ) : ℂ) * c₁) *
         (a₂ + (Real.cos (2 * θ) : ℂ) * b₂ - (Real.sin (2 * θ) : ℂ) * c₂)
         ∂uniformAngleMeasure =
      a₁ * a₂ + (1 / 2 : ℂ) * b₁ * b₂ + (1 / 2 : ℂ) * c₁ * c₂ := by
  have hc_cos_r : Continuous (fun θ : ℝ ↦ Real.cos (2 * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hc_sin_r : Continuous (fun θ : ℝ ↦ Real.sin (2 * θ)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hrcos : Integrable (fun θ : ℝ ↦ Real.cos (2 * θ)) uniformAngleMeasure :=
    integrable_uniformAngleMeasure_of_continuous hc_cos_r
  have hrsin : Integrable (fun θ : ℝ ↦ Real.sin (2 * θ)) uniformAngleMeasure :=
    integrable_uniformAngleMeasure_of_continuous hc_sin_r
  have hrcs : Integrable (fun θ : ℝ ↦ Real.cos (2 * θ) * Real.sin (2 * θ)) uniformAngleMeasure :=
    integrable_uniformAngleMeasure_of_continuous (hc_cos_r.mul hc_sin_r)
  have hrc2 : Integrable (fun θ : ℝ ↦ Real.cos (2 * θ) ^ 2) uniformAngleMeasure :=
    integrable_uniformAngleMeasure_of_continuous (hc_cos_r.pow 2)
  have hrs2 : Integrable (fun θ : ℝ ↦ Real.sin (2 * θ) ^ 2) uniformAngleMeasure :=
    integrable_uniformAngleMeasure_of_continuous (hc_sin_r.pow 2)
  have hexp : (fun θ : ℝ ↦
      (a₁ + (Real.cos (2 * θ) : ℂ) * b₁ - (Real.sin (2 * θ) : ℂ) * c₁) *
      (a₂ + (Real.cos (2 * θ) : ℂ) * b₂ - (Real.sin (2 * θ) : ℂ) * c₂)) =
      fun θ ↦ (a₁ * a₂) +
        (a₁ * b₂ + b₁ * a₂) * (Real.cos (2 * θ) : ℂ) +
        (-(a₁ * c₂ + c₁ * a₂)) * (Real.sin (2 * θ) : ℂ) +
        (b₁ * b₂) * ((Real.cos (2 * θ) ^ 2 : ℝ) : ℂ) +
        (-(b₁ * c₂ + c₁ * b₂)) * ((Real.cos (2 * θ) * Real.sin (2 * θ) : ℝ) : ℂ) +
        (c₁ * c₂) * ((Real.sin (2 * θ) ^ 2 : ℝ) : ℂ) := by
    ext θ
    push_cast
    ring
  rw [hexp,
      integral_add (integrable_uniformAngleMeasure_of_continuous (by fun_prop))
        (integrable_uniformAngleMeasure_of_continuous (by fun_prop)),
      integral_add (integrable_uniformAngleMeasure_of_continuous (by fun_prop))
        (integrable_uniformAngleMeasure_of_continuous (by fun_prop)),
      integral_add (integrable_uniformAngleMeasure_of_continuous (by fun_prop))
        (integrable_uniformAngleMeasure_of_continuous (by fun_prop)),
      integral_add (integrable_uniformAngleMeasure_of_continuous (by fun_prop))
        (integrable_uniformAngleMeasure_of_continuous (by fun_prop)),
      integral_add (integrable_uniformAngleMeasure_of_continuous (by fun_prop))
        (integrable_uniformAngleMeasure_of_continuous (by fun_prop))]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_ofReal_uniformAngle hrcos, integral_ofReal_uniformAngle hrsin,
    integral_ofReal_uniformAngle hrcs, integral_ofReal_uniformAngle hrc2,
    integral_ofReal_uniformAngle hrs2, integral_cos_two_mul_uniformAngle,
    integral_sin_two_mul_uniformAngle, integral_cos_two_mul_mul_sin_two_mul_uniformAngle,
    integral_cos_two_mul_sq_uniformAngle, integral_sin_two_mul_sq_uniformAngle]
  push_cast
  ring

private theorem integral_trig_shift_sq_complex (b c : ℂ) :
    ∫ θ, ((-2 * (Real.sin (2 * θ) : ℂ)) * b - (2 * (Real.cos (2 * θ) : ℂ)) * c) ^ 2
        ∂uniformAngleMeasure =
      2 * b ^ 2 + 2 * c ^ 2 := by
  have heq : (fun θ : ℝ ↦
      ((-2 * (Real.sin (2 * θ) : ℂ)) * b - (2 * (Real.cos (2 * θ) : ℂ)) * c) ^ 2) =
      fun θ ↦ ((0 : ℂ) + (Real.cos (2 * θ) : ℂ) * (-2 * c) - (Real.sin (2 * θ) : ℂ) * (2 * b)) *
              ((0 : ℂ) + (Real.cos (2 * θ) : ℂ) * (-2 * c) - (Real.sin (2 * θ) : ℂ) * (2 * b)) := by
    ext θ
    ring
  rw [heq, integral_trig_prod_complex]
  ring

/-! ### Commuting and anticommuting decomposition of an observable -/

/-- The commuting part `O₁ = (O + G O G) / 2` of `O` with respect to an involution `G`
(`main.tex`, Lemma `tqnn_lemma_wawbwcwd`). -/
noncomputable def commPart {ι : Type*} [Fintype ι] (G O : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((2 : ℂ)⁻¹) • (O + G * O * G)

/-- The anticommuting part `O₂ = (O - G O G) / 2` of `O` with respect to an involution `G`
(`main.tex`, Lemmas `tqnn_lemma_wawbwcwd` and `tqnn_lemma_w_plus_minus`). -/
noncomputable def antiCommPart {ι : Type*} [Fintype ι] (G O : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((2 : ℂ)⁻¹) • (O - G * O * G)

/-- `O₁ + O₂ = O` (`main.tex:518`). -/
theorem commPart_add_antiCommPart {ι : Type*} [Fintype ι] (G O : Matrix ι ι ℂ) :
    commPart G O + antiCommPart G O = O := by
  unfold commPart antiCommPart
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `O₁` commutes with `G` (`main.tex:519`). -/
theorem commPart_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG : G * G = 1) (O : Matrix ι ι ℂ) :
    commPart G O * G = G * commPart G O := by
  unfold commPart
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
    hG, Matrix.mul_one]
  rw [← Matrix.mul_assoc G G (O * G), hG, Matrix.one_mul, add_comm]

/-- `O₂` anticommutes with `G` (`main.tex:520`). -/
theorem antiCommPart_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG : G * G = 1) (O : Matrix ι ι ℂ) :
    antiCommPart G O * G = -(G * antiCommPart G O) := by
  unfold antiCommPart
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    hG, Matrix.mul_one]
  rw [← Matrix.mul_assoc G G (O * G), hG, Matrix.one_mul, ← smul_neg, neg_sub]

/-- When `O` commutes with `G`, `O₁ = O` and `O₂ = 0`. -/
theorem commPart_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G O : Matrix ι ι ℂ} (hG : G * G = 1) (hcomm : O * G = G * O) :
    commPart G O = O := by
  unfold commPart
  have hGOG : G * O * G = O := by
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hG, Matrix.one_mul]
  rw [hGOG]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- When `O` commutes with `G`, `O₂ = 0`. -/
theorem antiCommPart_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G O : Matrix ι ι ℂ} (hG : G * G = 1) (hcomm : O * G = G * O) :
    antiCommPart G O = 0 := by
  unfold antiCommPart
  have hGOG : G * O * G = O := by
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hG, Matrix.one_mul]
  rw [hGOG, sub_self, smul_zero]

/-- When `O` anticommutes with `G`, `O₁ = 0`. -/
theorem commPart_of_anticommute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G O : Matrix ι ι ℂ} (hG : G * G = 1) (hanti : O * G = -(G * O)) :
    commPart G O = 0 := by
  unfold commPart
  have hGOG : G * O * G = -O := by
    rw [Matrix.mul_assoc, hanti, Matrix.mul_neg, ← Matrix.mul_assoc, hG, Matrix.one_mul]
  rw [hGOG, add_neg_cancel, smul_zero]

/-- When `O` anticommutes with `G`, `O₂ = O`. -/
theorem antiCommPart_of_anticommute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G O : Matrix ι ι ℂ} (hG : G * G = 1) (hanti : O * G = -(G * O)) :
    antiCommPart G O = O := by
  unfold antiCommPart
  have hGOG : G * O * G = -O := by
    rw [Matrix.mul_assoc, hanti, Matrix.mul_neg, ← Matrix.mul_assoc, hG, Matrix.one_mul]
  rw [hGOG, sub_neg_eq_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- If `G` and `O` are Hermitian, then `commPart G O` is Hermitian. -/
theorem commPart_isHermitian {ι : Type*} [Fintype ι] {G O : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (hO : O.IsHermitian) : (commPart G O).IsHermitian := by
  unfold commPart
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hG.eq, hO.eq, Matrix.mul_assoc]
  simp

/-- If `G` and `O` are Hermitian, then `antiCommPart G O` is Hermitian. -/
theorem antiCommPart_isHermitian {ι : Type*} [Fintype ι] {G O : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (hO : O.IsHermitian) : (antiCommPart G O).IsHermitian := by
  unfold antiCommPart
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hG.eq, hO.eq, Matrix.mul_assoc]
  simp

/-- If `G` is Hermitian unitary and `O` is Hermitian, then `i O₂ G` is Hermitian
(`main.tex:522` and `main.tex:571`). -/
theorem I_smul_antiCommPart_mul_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G O : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_sq : G * G = 1)
    (hO : O.IsHermitian) :
    (Complex.I • (antiCommPart G O * G)).IsHermitian := by
  have h1 : G * antiCommPart G O = -(antiCommPart G O * G) := by
    rw [antiCommPart_mul_eq hG_sq O, neg_neg]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    hG_herm.eq, (antiCommPart_isHermitian hG_herm hO).eq, h1]
  simp

/-- Heisenberg-picture conjugation identity:
`W(θ)ᴴ O W(θ) = O₁ + cos(2θ) O₂ - sin(2θ) (i O₂ G)` for `W(θ) = exp(-i θ G)`. -/
theorem rotGate_conj_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_sq : G * G = 1)
    (O : Matrix ι ι ℂ) (θ : ℝ) :
    (rotGate G θ)ᴴ * O * rotGate G θ =
      commPart G O + (Real.cos (2 * θ) : ℂ) • antiCommPart G O -
        (Real.sin (2 * θ) : ℂ) • (Complex.I • (antiCommPart G O * G)) := by
  rw [conjTranspose_rotGate hG_herm hG_sq θ, rotGate_eq_cos_sub_I_sin hG_sq θ]
  have hO2G : antiCommPart G O * G = ((2 : ℂ)⁻¹) • (O * G - G * O) := by
    unfold antiCommPart
    simp only [Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc, hG_sq, Matrix.mul_one]
  rw [hO2G]
  unfold commPart antiCommPart
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hcos2 : (Real.cos (2 * θ) : ℂ) = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 := by
    exact_mod_cast Real.cos_two_mul' θ
  have hsin2 : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [hcos2, hsin2]
  linear_combination
    (O i j + (G * O * G) i j) * (2 : ℂ)⁻¹ * hsc -
    (Real.sin θ : ℂ) ^ 2 * (G * O * G) i j * hI2

/-- Trace expansion (`main.tex`, Eq. `tqnn_lemma_wawbwcwd_1_3`):
`Tr[O W(θ) ρ W(θ)ᴴ] = Tr[O₁ ρ] + cos(2θ) Tr[O₂ ρ] - sin(2θ) Tr[i O₂ G ρ]`. -/
theorem trace_rotGate_conj_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_sq : G * G = 1)
    (O ρ : Matrix ι ι ℂ) (θ : ℝ) :
    Matrix.trace (O * rotGate G θ * ρ * (rotGate G θ)ᴴ) =
      Matrix.trace (commPart G O * ρ) +
        (Real.cos (2 * θ) : ℂ) * Matrix.trace (antiCommPart G O * ρ) -
        (Real.sin (2 * θ) : ℂ) * Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ) := by
  have hcyc : Matrix.trace (O * rotGate G θ * ρ * (rotGate G θ)ᴴ) =
      Matrix.trace (((rotGate G θ)ᴴ * O * rotGate G θ) * ρ) := by
    calc
      Matrix.trace (O * rotGate G θ * ρ * (rotGate G θ)ᴴ)
          = Matrix.trace ((rotGate G θ)ᴴ * (O * rotGate G θ) * ρ) := by
            rw [Matrix.trace_mul_cycle (O * rotGate G θ) ρ (rotGate G θ)ᴴ]
      _ = Matrix.trace (((rotGate G θ)ᴴ * O * rotGate G θ) * ρ) := by
            simp [Matrix.mul_assoc]
  rw [hcyc, rotGate_conj_eq hG_herm hG_sq O θ, Matrix.sub_mul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

/-- Shifted trace difference (`main.tex:563`):
`Tr[O W_+ ρ W_+ᴴ] - Tr[O W_- ρ W_-ᴴ] = -2 sin(2θ) Tr[O₂ ρ] - 2 cos(2θ) Tr[i O₂ G ρ]`. -/
theorem trace_rotGate_shift_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_sq : G * G = 1)
    (O ρ : Matrix ι ι ℂ) (θ : ℝ) :
    Matrix.trace (O * rotGate G (θ + Real.pi / 4) * ρ * (rotGate G (θ + Real.pi / 4))ᴴ) -
      Matrix.trace (O * rotGate G (θ - Real.pi / 4) * ρ * (rotGate G (θ - Real.pi / 4))ᴴ) =
      (-2 * (Real.sin (2 * θ) : ℂ)) * Matrix.trace (antiCommPart G O * ρ) -
        (2 * (Real.cos (2 * θ) : ℂ)) * Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ) := by
  rw [trace_rotGate_conj_eq hG_herm hG_sq O ρ (θ + Real.pi / 4),
      trace_rotGate_conj_eq hG_herm hG_sq O ρ (θ - Real.pi / 4)]
  have hc_plus : Real.cos (2 * (θ + Real.pi / 4)) = -Real.sin (2 * θ) := by
    have : 2 * (θ + Real.pi / 4) = 2 * θ + Real.pi / 2 := by ring
    rw [this, Real.cos_add_pi_div_two]
  have hc_minus : Real.cos (2 * (θ - Real.pi / 4)) = Real.sin (2 * θ) := by
    have : 2 * (θ - Real.pi / 4) = 2 * θ - Real.pi / 2 := by ring
    rw [this, Real.cos_sub_pi_div_two]
  have hs_plus : Real.sin (2 * (θ + Real.pi / 4)) = Real.cos (2 * θ) := by
    have : 2 * (θ + Real.pi / 4) = 2 * θ + Real.pi / 2 := by ring
    rw [this, Real.sin_add_pi_div_two]
  have hs_minus : Real.sin (2 * (θ - Real.pi / 4)) = -Real.cos (2 * θ) := by
    have : 2 * (θ - Real.pi / 4) = 2 * θ - Real.pi / 2 := by ring
    rw [this, Real.sin_sub_pi_div_two]
  rw [hc_plus, hc_minus, hs_plus, hs_minus]
  push_cast
  ring

/-! ### Lemma 1: Parameter-shift rule (`tqnn_params_shifting`, `main.tex:464-490`) -/

/-- Single-parameter derivative via the parameter-shift rule (`main.tex`, Eq. (2) and proof of
Lemma `tqnn_params_shifting`). -/
theorem hasDerivAt_trace_rotGate_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_sq : G * G = 1)
    (O ρ : Matrix ι ι ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Matrix.trace (O * rotGate G t * ρ * (rotGate G t)ᴴ)).re)
      ((Matrix.trace (O * rotGate G (θ + Real.pi / 4) * ρ * (rotGate G (θ + Real.pi / 4))ᴴ)).re -
       (Matrix.trace (O * rotGate G (θ - Real.pi / 4) * ρ * (rotGate G (θ - Real.pi / 4))ᴴ)).re)
      θ := by
  have hfun : (fun t : ℝ ↦ (Matrix.trace (O * rotGate G t * ρ * (rotGate G t)ᴴ)).re) =
      fun t ↦ (Matrix.trace (commPart G O * ρ)).re +
        Real.cos (2 * t) * (Matrix.trace (antiCommPart G O * ρ)).re -
        Real.sin (2 * t) * (Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ)).re := by
    ext t
    rw [trace_rotGate_conj_eq hG_herm hG_sq O ρ t]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hval :
      (Matrix.trace (O * rotGate G (θ + Real.pi / 4) * ρ * (rotGate G (θ + Real.pi / 4))ᴴ)).re -
        (Matrix.trace (O * rotGate G (θ - Real.pi / 4) * ρ * (rotGate G (θ - Real.pi / 4))ᴴ)).re =
      (-2 * Real.sin (2 * θ)) * (Matrix.trace (antiCommPart G O * ρ)).re -
        (2 * Real.cos (2 * θ)) * (Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ)).re := by
    have h := congrArg Complex.re (trace_rotGate_shift_sub_eq hG_herm hG_sq O ρ θ)
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, zero_mul, sub_zero, add_zero, neg_zero] at h
    exact h
  rw [hfun, hval]
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-Real.sin (2 * θ) * 2) θ :=
    (Real.hasDerivAt_cos (2 * θ)).comp θ h2t
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ :=
    (Real.hasDerivAt_sin (2 * θ)).comp θ h2t
  have hd := ((hasDerivAt_const θ (Matrix.trace (commPart G O * ρ)).re).add
    (hcos.mul_const (Matrix.trace (antiCommPart G O * ρ)).re)).sub
    (hsin.mul_const (Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ)).re)
  convert hd using 1
  ring

/-- Sandwich version of the single-parameter shift rule for `V(t) = A * rotGate G t * B`. -/
theorem hasDerivAt_trace_sandwich_rotGate_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_sq : G * G = 1)
    (A B O ρ : Matrix ι ι ℂ) (θ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (Matrix.trace (O * (A * rotGate G t * B) * ρ * (A * rotGate G t * B)ᴴ)).re)
      ((Matrix.trace (O * (A * rotGate G (θ + Real.pi / 4) * B) * ρ *
          (A * rotGate G (θ + Real.pi / 4) * B)ᴴ)).re -
       (Matrix.trace (O * (A * rotGate G (θ - Real.pi / 4) * B) * ρ *
          (A * rotGate G (θ - Real.pi / 4) * B)ᴴ)).re)
      θ := by
  have hrew : ∀ t : ℝ,
      Matrix.trace (O * (A * rotGate G t * B) * ρ * (A * rotGate G t * B)ᴴ) =
        Matrix.trace ((Aᴴ * O * A) * rotGate G t * (B * ρ * Bᴴ) * (rotGate G t)ᴴ) := by
    intro t
    have h1 : (A * rotGate G t * B)ᴴ = Bᴴ * (rotGate G t)ᴴ * Aᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1]
    calc
      Matrix.trace (O * (A * rotGate G t * B) * ρ * (Bᴴ * (rotGate G t)ᴴ * Aᴴ))
          = Matrix.trace ((O * (A * rotGate G t * B) * ρ * (Bᴴ * (rotGate G t)ᴴ)) * Aᴴ) := by
            simp [Matrix.mul_assoc]
      _ = Matrix.trace (Aᴴ * (O * (A * rotGate G t * B) * ρ * (Bᴴ * (rotGate G t)ᴴ))) := by
            rw [Matrix.trace_mul_comm]
      _ = Matrix.trace ((Aᴴ * O * A) * rotGate G t * (B * ρ * Bᴴ) * (rotGate G t)ᴴ) := by
            simp [Matrix.mul_assoc]
  simp_rw [hrew]
  exact hasDerivAt_trace_rotGate_re hG_herm hG_sq (Aᴴ * O * A) (B * ρ * Bᴴ) θ

/-- A sequential `p`-parameter variational quantum circuit
`V(θ) = V_p(θ_p) ⋯ V_1(θ_1)` where each block `V_k(θ_k) = leftM k * exp(-i θ_k G_k) * rightM k`
depends on a single parameter `θ_k` (`main.tex`, proof of Lemma `tqnn_params_shifting`). -/
noncomputable def seqCircuit {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (leftM rightM G : Fin p → Matrix ι ι ℂ) (θ : Fin p → ℝ) : Matrix ι ι ℂ :=
  (List.finRange p).foldl
    (fun acc k ↦ leftM k * rotGate (G k) (θ k) * rightM k * acc) 1

private theorem foldl_mul_left {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List α) (f : α → Matrix ι ι ℂ) (acc : Matrix ι ι ℂ) :
    l.foldl (fun a k ↦ f k * a) acc = l.foldl (fun a k ↦ f k * a) 1 * acc := by
  induction l generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, Matrix.mul_one]
    rw [ih (f k * acc), ih (f k), Matrix.mul_assoc]

private theorem foldl_update_of_not_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (leftM rightM G : Fin p → Matrix ι ι ℂ) (θ : Fin p → ℝ) (j : Fin p) (t : ℝ) :
    ∀ (l : List (Fin p)), j ∉ l → ∀ (acc : Matrix ι ι ℂ),
      l.foldl (fun a r ↦ leftM r * rotGate (G r) (Function.update θ j t r) * rightM r * a) acc =
        l.foldl (fun a r ↦ leftM r * rotGate (G r) (θ r) * rightM r * a) acc := by
  intro l
  induction l with
  | nil => intro _ acc; rfl
  | cons r rs ih =>
    intro hnot acc
    have hrj : r ≠ j := fun h ↦ hnot (h ▸ List.mem_cons_self)
    have hnot_rs : j ∉ rs := fun h ↦ hnot (List.mem_cons_of_mem r h)
    simp only [List.foldl_cons, Function.update_of_ne hrj]
    exact ih hnot_rs _

private theorem foldl_split_at_update {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (leftM rightM G : Fin p → Matrix ι ι ℂ) (θ : Fin p → ℝ) (j : Fin p) :
    ∀ (l : List (Fin p)), l.Nodup → j ∈ l → ∀ (acc : Matrix ι ι ℂ),
      ∃ A B : Matrix ι ι ℂ, ∀ t : ℝ,
        l.foldl (fun a k ↦ leftM k * rotGate (G k) (Function.update θ j t k) * rightM k * a) acc =
          A * rotGate (G j) t * B := by
  intro l
  induction l with
  | nil =>
    intro _ hj
    exact absurd hj List.not_mem_nil
  | cons k rest ih =>
    intro hnodup hj acc
    rw [List.nodup_cons] at hnodup
    obtain ⟨hk_not_mem, hrest_nodup⟩ := hnodup
    by_cases hkj : k = j
    · subst hkj
      refine ⟨rest.foldl (fun a r ↦ leftM r * rotGate (G r) (θ r) * rightM r * a) 1 * leftM k,
        rightM k * acc, fun t ↦ ?_⟩
      simp only [List.foldl_cons, Function.update_self]
      rw [foldl_update_of_not_mem leftM rightM G θ k t rest hk_not_mem,
          foldl_mul_left rest (fun r ↦ leftM r * rotGate (G r) (θ r) * rightM r)]
      simp [Matrix.mul_assoc]
    · have hj_rest : j ∈ rest := (List.mem_cons.mp hj).resolve_left (Ne.symm hkj)
      obtain ⟨A, B, hAB⟩ := ih hrest_nodup hj_rest
        (leftM k * rotGate (G k) (θ k) * rightM k * acc)
      refine ⟨A, B, fun t ↦ ?_⟩
      simp only [List.foldl_cons, Function.update_of_ne hkj]
      exact hAB t

private theorem add_smul_single_eq_update {p : ℕ} (θ : Fin p → ℝ) (j : Fin p) (c : ℝ) :
    θ + c • Pi.single j (1 : ℝ) = Function.update θ j (θ j + c) := by
  ext k
  by_cases h : k = j
  · subst h; simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

private theorem sub_smul_single_eq_update {p : ℕ} (θ : Fin p → ℝ) (j : Fin p) (c : ℝ) :
    θ - c • Pi.single j (1 : ℝ) = Function.update θ j (θ j - c) := by
  ext k
  by_cases h : k = j
  · subst h; simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

/-- **Lemma 1** (`tqnn_params_shifting`, `main.tex:464-470`, and Eq. `tqnn_gradient_calculate`):
for a sequential `p`-parameter circuit `V(θ) = V_p(θ_p) ⋯ V_1(θ_1)` whose `j`-th generator `G_j`
is Hermitian unitary, the partial derivative of `f(θ) = Tr[O V(θ) ρ V(θ)ᴴ]` with respect to `θ_j`
satisfies the parameter-shift rule
`∂f/∂θ_j(θ) = f(θ + (π/4) e_j) - f(θ - (π/4) e_j)`. -/
theorem lemma_parameter_shift_rule {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (leftM rightM G : Fin p → Matrix ι ι ℂ) (O ρ : Matrix ι ι ℂ)
    (j : Fin p) (hG_herm : (G j).IsHermitian) (hG_unit : G j ∈ unitaryGroup ι ℂ)
    (θ : Fin p → ℝ) :
    let f : (Fin p → ℝ) → ℝ :=
      fun φ ↦ (Matrix.trace (O * seqCircuit leftM rightM G φ * ρ *
        (seqCircuit leftM rightM G φ)ᴴ)).re
    deriv (fun t : ℝ ↦ f (Function.update θ j t)) (θ j) =
      f (θ + (Real.pi / 4) • Pi.single j 1) - f (θ - (Real.pi / 4) • Pi.single j 1) := by
  have hG_sq : G j * G j = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hG_unit
    rw [Matrix.star_eq_conjTranspose, hG_herm.eq] at h
    exact h
  obtain ⟨A, B, hAB⟩ := foldl_split_at_update leftM rightM G θ j
    (List.finRange p) (List.nodup_finRange p) (List.mem_finRange j) 1
  dsimp only
  rw [add_smul_single_eq_update, sub_smul_single_eq_update]
  have hfun : (fun t : ℝ ↦ (Matrix.trace (O * seqCircuit leftM rightM G (Function.update θ j t) *
      ρ * (seqCircuit leftM rightM G (Function.update θ j t))ᴴ)).re) =
      fun t : ℝ ↦ (Matrix.trace (O * (A * rotGate (G j) t * B) * ρ *
        (A * rotGate (G j) t * B)ᴴ)).re := by
    ext t
    simp only [seqCircuit, hAB t]
  rw [hfun]
  have hd := hasDerivAt_trace_sandwich_rotGate_re hG_herm hG_sq A B O ρ (θ j)
  simpa only [seqCircuit, hAB] using hd.deriv

/-! ### Lemma 2: Quadratic expectation of a single rotation gate (`tqnn_lemma_wawbwcwd`) -/

/-- **Lemma 2 (complex form)** (`tqnn_lemma_wawbwcwd`, `main.tex:493-502`):
for a Hermitian unitary `G`, `W(θ) = exp(-i θ G)`, and `θ ~ Unif[0, 2π]`,
`𝔼_θ [Tr[O W ρ₁ Wᴴ] Tr[O W ρ₂ Wᴴ]] = Tr[O₁ ρ₁] Tr[O₁ ρ₂] + (1/2) Tr[O₂ ρ₁] Tr[O₂ ρ₂]
 + (1/2) Tr[i O₂ G ρ₁] Tr[i O₂ G ρ₂]`. -/
theorem expectation_trace_mul_trace_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_sq : G * G = 1)
    (O ρ₁ ρ₂ : Matrix ι ι ℂ) :
    ∫ θ, Matrix.trace (O * rotGate G θ * ρ₁ * (rotGate G θ)ᴴ) *
         Matrix.trace (O * rotGate G θ * ρ₂ * (rotGate G θ)ᴴ) ∂uniformAngleMeasure =
      Matrix.trace (commPart G O * ρ₁) * Matrix.trace (commPart G O * ρ₂) +
        (1 / 2 : ℂ) * Matrix.trace (antiCommPart G O * ρ₁) *
          Matrix.trace (antiCommPart G O * ρ₂) +
        (1 / 2 : ℂ) * Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ₁) *
          Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ₂) := by
  have heq : (fun θ : ℝ ↦
      Matrix.trace (O * rotGate G θ * ρ₁ * (rotGate G θ)ᴴ) *
      Matrix.trace (O * rotGate G θ * ρ₂ * (rotGate G θ)ᴴ)) =
      fun θ ↦
        (Matrix.trace (commPart G O * ρ₁) +
          (Real.cos (2 * θ) : ℂ) * Matrix.trace (antiCommPart G O * ρ₁) -
          (Real.sin (2 * θ) : ℂ) *
            Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ₁)) *
        (Matrix.trace (commPart G O * ρ₂) +
          (Real.cos (2 * θ) : ℂ) * Matrix.trace (antiCommPart G O * ρ₂) -
          (Real.sin (2 * θ) : ℂ) *
            Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ₂)) := by
    ext θ
    rw [trace_rotGate_conj_eq hG_herm hG_sq O ρ₁ θ,
        trace_rotGate_conj_eq hG_herm hG_sq O ρ₂ θ]
  rw [heq, integral_trig_prod_complex]

/-- **Lemma 2 (real Hermitian form)**: for Hermitian `O`, `ρ₁`, `ρ₂` and Hermitian unitary `G`. -/
theorem expectation_trace_mul_trace_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G O ρ₁ ρ₂ : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_sq : G * G = 1)
    (hO : O.IsHermitian) (hρ₁ : ρ₁.IsHermitian) (hρ₂ : ρ₂.IsHermitian) :
    ∫ θ, (Matrix.trace (O * rotGate G θ * ρ₁ * (rotGate G θ)ᴴ)).re *
         (Matrix.trace (O * rotGate G θ * ρ₂ * (rotGate G θ)ᴴ)).re ∂uniformAngleMeasure =
      (Matrix.trace (commPart G O * ρ₁)).re * (Matrix.trace (commPart G O * ρ₂)).re +
        (1 / 2 : ℝ) * (Matrix.trace (antiCommPart G O * ρ₁)).re *
          (Matrix.trace (antiCommPart G O * ρ₂)).re +
        (1 / 2 : ℝ) * (Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ₁)).re *
          (Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ₂)).re := by
  have hC := expectation_trace_mul_trace_complex hG_herm hG_sq O ρ₁ ρ₂
  have hcont : Continuous (fun θ : ℝ ↦
      (Matrix.trace (O * rotGate G θ * ρ₁ * (rotGate G θ)ᴴ)).re *
      (Matrix.trace (O * rotGate G θ * ρ₂ * (rotGate G θ)ᴴ)).re) := by
    have hf : ∀ ρ : Matrix ι ι ℂ, Continuous (fun θ : ℝ ↦
        (Matrix.trace (O * rotGate G θ * ρ * (rotGate G θ)ᴴ)).re) := fun ρ ↦ by
      have heq : (fun θ : ℝ ↦ (Matrix.trace (O * rotGate G θ * ρ * (rotGate G θ)ᴴ)).re) =
          fun θ ↦ (Matrix.trace (commPart G O * ρ)).re +
            Real.cos (2 * θ) * (Matrix.trace (antiCommPart G O * ρ)).re -
            Real.sin (2 * θ) * (Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ)).re := by
        ext θ
        rw [trace_rotGate_conj_eq hG_herm hG_sq O ρ θ]
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [heq]
      exact (continuous_const.add
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_const)).sub
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul continuous_const)
    exact (hf ρ₁).mul (hf ρ₂)
  have hL : (fun θ : ℝ ↦
      Matrix.trace (O * rotGate G θ * ρ₁ * (rotGate G θ)ᴴ) *
      Matrix.trace (O * rotGate G θ * ρ₂ * (rotGate G θ)ᴴ)) =
      fun θ ↦ (((Matrix.trace (O * rotGate G θ * ρ₁ * (rotGate G θ)ᴴ)).re *
        (Matrix.trace (O * rotGate G θ * ρ₂ * (rotGate G θ)ᴴ)).re : ℝ) : ℂ) := by
    ext θ
    rw [trace_conj_eq_ofReal_re hO hρ₁ (rotGate G θ),
        trace_conj_eq_ofReal_re hO hρ₂ (rotGate G θ)]
    push_cast
    rfl
  rw [hL, integral_ofReal_uniformAngle (integrable_uniformAngleMeasure_of_continuous hcont)] at hC
  have hO1 := commPart_isHermitian hG_herm hO
  have hO2 := antiCommPart_isHermitian hG_herm hO
  have hIO2G := I_smul_antiCommPart_mul_isHermitian hG_herm hG_sq hO
  rw [trace_mul_eq_ofReal_re hO1 hρ₁, trace_mul_eq_ofReal_re hO1 hρ₂,
      trace_mul_eq_ofReal_re hO2 hρ₁, trace_mul_eq_ofReal_re hO2 hρ₂,
      trace_mul_eq_ofReal_re hIO2G hρ₁, trace_mul_eq_ofReal_re hIO2G hρ₂] at hC
  have hre := congrArg Complex.re hC
  simpa [Complex.add_re, Complex.mul_re] using hre

/-- **Lemma 2** (`tqnn_lemma_wawbwcwd`, `main.tex:493-502`): exact statement for quantum states
`IsDensityMatrix ρ₁`, `IsDensityMatrix ρ₂`, Hermitian observable `O`, and Hermitian unitary `G`. -/
theorem lemma_expectation_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G O ρ₁ ρ₂ : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_unit : G ∈ unitaryGroup ι ℂ)
    (hO : O.IsHermitian) (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂) :
    ∫ θ, (Matrix.trace (O * rotGate G θ * ρ₁ * (rotGate G θ)ᴴ)).re *
         (Matrix.trace (O * rotGate G θ * ρ₂ * (rotGate G θ)ᴴ)).re ∂uniformAngleMeasure =
      (Matrix.trace (commPart G O * ρ₁)).re * (Matrix.trace (commPart G O * ρ₂)).re +
        (1 / 2 : ℝ) * (Matrix.trace (antiCommPart G O * ρ₁)).re *
          (Matrix.trace (antiCommPart G O * ρ₂)).re +
        (1 / 2 : ℝ) * (Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ₁)).re *
          (Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ₂)).re := by
  have hG_sq : G * G = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hG_unit
    rw [Matrix.star_eq_conjTranspose, hG_herm.eq] at h
    exact h
  exact expectation_trace_mul_trace_of_isHermitian hG_herm hG_sq hO
    hρ₁.posSemidef.isHermitian hρ₂.posSemidef.isHermitian

/-- Specialization of Lemma 2 to `ρ₁ = ρ₂ = Δ` (Hermitian) when `O` commutes with `G`. -/
theorem expectation_trace_sq_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G O Δ : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_sq : G * G = 1)
    (hO : O.IsHermitian) (hΔ : Δ.IsHermitian) (hcomm : O * G = G * O) :
    ∫ θ, (Matrix.trace (O * rotGate G θ * Δ * (rotGate G θ)ᴴ)).re ^ 2 ∂uniformAngleMeasure =
      (Matrix.trace (O * Δ)).re ^ 2 := by
  have h := expectation_trace_mul_trace_of_isHermitian hG_herm hG_sq hO hΔ hΔ
  simp only [← sq] at h
  rw [h, commPart_of_commute hG_sq hcomm, antiCommPart_of_commute hG_sq hcomm]
  simp

/-- Specialization of Lemma 2 to `ρ₁ = ρ₂ = Δ` (Hermitian) when `O` anticommutes with `G`. -/
theorem expectation_trace_sq_of_anticommute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G O Δ : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_sq : G * G = 1)
    (hO : O.IsHermitian) (hΔ : Δ.IsHermitian) (hanti : O * G = -(G * O)) :
    ∫ θ, (Matrix.trace (O * rotGate G θ * Δ * (rotGate G θ)ᴴ)).re ^ 2 ∂uniformAngleMeasure =
      (1 / 2 : ℝ) * (Matrix.trace (O * Δ)).re ^ 2 +
        (1 / 2 : ℝ) * (Matrix.trace ((Complex.I • (O * G)) * Δ)).re ^ 2 := by
  have h := expectation_trace_mul_trace_of_isHermitian hG_herm hG_sq hO hΔ hΔ
  rw [commPart_of_anticommute hG_sq hanti, antiCommPart_of_anticommute hG_sq hanti] at h
  simp only [Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero, zero_add] at h
  have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x ↦ (sq x).symm
  simp only [hsq] at h
  convert h using 1
  ring

/-! ### Lemma 3: Expected squared shift difference (`tqnn_lemma_w_plus_minus`) -/

/-- **Lemma 3 (complex form)** (`tqnn_lemma_w_plus_minus`, `main.tex:539-547`):
for a Hermitian unitary `G`, `W_± = exp(-i (θ ± π/4) G)`, and `θ ~ Unif[0, 2π]`,
`𝔼_θ [(Tr[O W_+ ρ W_+ᴴ] - Tr[O W_- ρ W_-ᴴ])²] = 2 Tr[O₂ ρ]² + 2 Tr[i O₂ G ρ]²`. -/
theorem expectation_trace_shift_sub_sq_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_sq : G * G = 1)
    (O ρ : Matrix ι ι ℂ) :
    ∫ θ, (Matrix.trace (O * rotGate G (θ + Real.pi / 4) * ρ * (rotGate G (θ + Real.pi / 4))ᴴ) -
          Matrix.trace (O * rotGate G (θ - Real.pi / 4) * ρ * (rotGate G (θ - Real.pi / 4))ᴴ)) ^ 2
        ∂uniformAngleMeasure =
      2 * Matrix.trace (antiCommPart G O * ρ) ^ 2 +
        2 * Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ) ^ 2 := by
  have heq : (fun θ : ℝ ↦
      (Matrix.trace (O * rotGate G (θ + Real.pi / 4) * ρ * (rotGate G (θ + Real.pi / 4))ᴴ) -
       Matrix.trace (O * rotGate G (θ - Real.pi / 4) * ρ * (rotGate G (θ - Real.pi / 4))ᴴ)) ^ 2) =
      fun θ ↦ ((-2 * (Real.sin (2 * θ) : ℂ)) * Matrix.trace (antiCommPart G O * ρ) -
        (2 * (Real.cos (2 * θ) : ℂ)) *
          Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ)) ^ 2 := by
    ext θ
    rw [trace_rotGate_shift_sub_eq hG_herm hG_sq O ρ θ]
  rw [heq, integral_trig_shift_sq_complex]

/-- **Lemma 3 (real Hermitian form)**: for Hermitian `O`, `ρ` and Hermitian unitary `G`. -/
theorem expectation_trace_shift_sub_sq_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G O ρ : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_sq : G * G = 1)
    (hO : O.IsHermitian) (hρ : ρ.IsHermitian) :
    ∫ θ, ((Matrix.trace (O * rotGate G (θ + Real.pi / 4) * ρ *
            (rotGate G (θ + Real.pi / 4))ᴴ)).re -
          (Matrix.trace (O * rotGate G (θ - Real.pi / 4) * ρ *
            (rotGate G (θ - Real.pi / 4))ᴴ)).re) ^ 2
        ∂uniformAngleMeasure =
      2 * (Matrix.trace (antiCommPart G O * ρ)).re ^ 2 +
        2 * (Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ)).re ^ 2 := by
  have hC := expectation_trace_shift_sub_sq_complex hG_herm hG_sq O ρ
  have hcont : Continuous (fun θ : ℝ ↦
      ((Matrix.trace (O * rotGate G (θ + Real.pi / 4) * ρ *
          (rotGate G (θ + Real.pi / 4))ᴴ)).re -
       (Matrix.trace (O * rotGate G (θ - Real.pi / 4) * ρ *
          (rotGate G (θ - Real.pi / 4))ᴴ)).re) ^ 2) := by
    have heq : (fun θ : ℝ ↦
        (Matrix.trace (O * rotGate G (θ + Real.pi / 4) * ρ *
          (rotGate G (θ + Real.pi / 4))ᴴ)).re -
        (Matrix.trace (O * rotGate G (θ - Real.pi / 4) * ρ *
          (rotGate G (θ - Real.pi / 4))ᴴ)).re) =
        fun θ ↦ (-2 * Real.sin (2 * θ)) * (Matrix.trace (antiCommPart G O * ρ)).re -
          (2 * Real.cos (2 * θ)) *
            (Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ)).re := by
      ext θ
      have h := congrArg Complex.re (trace_rotGate_shift_sub_eq hG_herm hG_sq O ρ θ)
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
        mul_zero, zero_mul, sub_zero, add_zero, neg_zero] at h
      exact h
    have hdiff_cont : Continuous (fun θ : ℝ ↦
        (Matrix.trace (O * rotGate G (θ + Real.pi / 4) * ρ *
          (rotGate G (θ + Real.pi / 4))ᴴ)).re -
        (Matrix.trace (O * rotGate G (θ - Real.pi / 4) * ρ *
          (rotGate G (θ - Real.pi / 4))ᴴ)).re) := by
      rw [heq]
      exact ((continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul continuous_const).sub
        ((continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul continuous_const)
    exact hdiff_cont.pow 2
  have hL : (fun θ : ℝ ↦
      (Matrix.trace (O * rotGate G (θ + Real.pi / 4) * ρ * (rotGate G (θ + Real.pi / 4))ᴴ) -
       Matrix.trace (O * rotGate G (θ - Real.pi / 4) * ρ * (rotGate G (θ - Real.pi / 4))ᴴ)) ^ 2) =
      fun θ ↦ ((((Matrix.trace (O * rotGate G (θ + Real.pi / 4) * ρ *
          (rotGate G (θ + Real.pi / 4))ᴴ)).re -
        (Matrix.trace (O * rotGate G (θ - Real.pi / 4) * ρ *
          (rotGate G (θ - Real.pi / 4))ᴴ)).re) ^ 2 : ℝ) : ℂ) := by
    ext θ
    rw [trace_conj_eq_ofReal_re hO hρ (rotGate G (θ + Real.pi / 4)),
        trace_conj_eq_ofReal_re hO hρ (rotGate G (θ - Real.pi / 4))]
    push_cast
    rfl
  rw [hL, integral_ofReal_uniformAngle (integrable_uniformAngleMeasure_of_continuous hcont)] at hC
  have hO2 := antiCommPart_isHermitian hG_herm hO
  have hIO2G := I_smul_antiCommPart_mul_isHermitian hG_herm hG_sq hO
  rw [trace_mul_eq_ofReal_re hO2 hρ, trace_mul_eq_ofReal_re hIO2G hρ] at hC
  have hre := congrArg Complex.re hC
  simpa [Complex.add_re, Complex.mul_re, sq] using hre

/-- **Lemma 3** (`tqnn_lemma_w_plus_minus`, `main.tex:539-547`): exact statement for a quantum
state `IsDensityMatrix ρ`, Hermitian observable `O`, and Hermitian unitary `G`. -/
theorem lemma_expectation_shift_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G O ρ : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_unit : G ∈ unitaryGroup ι ℂ)
    (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ) :
    ∫ θ, ((Matrix.trace (O * rotGate G (θ + Real.pi / 4) * ρ *
            (rotGate G (θ + Real.pi / 4))ᴴ)).re -
          (Matrix.trace (O * rotGate G (θ - Real.pi / 4) * ρ *
            (rotGate G (θ - Real.pi / 4))ᴴ)).re) ^ 2
        ∂uniformAngleMeasure =
      2 * (Matrix.trace (antiCommPart G O * ρ)).re ^ 2 +
        2 * (Matrix.trace ((Complex.I • (antiCommPart G O * G)) * ρ)).re ^ 2 := by
  have hG_sq : G * G = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hG_unit
    rw [Matrix.star_eq_conjTranspose, hG_herm.eq] at h
    exact h
  exact expectation_trace_shift_sub_sq_of_isHermitian hG_herm hG_sq hO hρ.posSemidef.isHermitian

/-- Anticommuting lower bound from Lemma 3: if `O` anticommutes with `G`, then the expected
squared shift difference is at least `2 (Re Tr[O ρ])²`. -/
theorem expectation_trace_shift_sub_sq_ge_of_anticommute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G O ρ : Matrix ι ι ℂ} (hG_herm : G.IsHermitian) (hG_sq : G * G = 1)
    (hO : O.IsHermitian) (hρ : ρ.IsHermitian) (hanti : O * G = -(G * O)) :
    2 * (Matrix.trace (O * ρ)).re ^ 2 ≤
      ∫ θ, ((Matrix.trace (O * rotGate G (θ + Real.pi / 4) * ρ *
              (rotGate G (θ + Real.pi / 4))ᴴ)).re -
            (Matrix.trace (O * rotGate G (θ - Real.pi / 4) * ρ *
              (rotGate G (θ - Real.pi / 4))ᴴ)).re) ^ 2
        ∂uniformAngleMeasure := by
  rw [expectation_trace_shift_sub_sq_of_isHermitian hG_herm hG_sq hO hρ,
      antiCommPart_of_anticommute hG_sq hanti]
  have hnn : 0 ≤ 2 * (Matrix.trace ((Complex.I • (O * G)) * ρ)).re ^ 2 := by positivity
  linarith

end Papers.arxiv_2112_15002
