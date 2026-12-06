module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Confidence disc and square for Cauchy distributions", arXiv:2104.06124,
   https://arxiv.org/abs/2104.06124, DOI: https://doi.org/10.37863/umzh.v75i3.6797. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06124.ConfidenceRegions
public import Papers.arxiv_2104_06124.Subtraction

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Verified Counterexamples and Sharp Repairs for Statement Discrepancies in `arXiv:2104.06124`

Counterexamples on genuine `cauchyMeasure` probability spaces and sharp repaired statements under
standard Lean axioms for the four statement discrepancies in Yuichi Akaoka, Kazuki Okamura, and
Yoshiki Otobe, *"Confidence disc and square for Cauchy distributions"*, `arXiv:2104.06124`
(`3-confidence_disc-revised.tex`):

1. **Finite-sample bias of `V_N`** (Lemma 3.4, Eq. (3), `lines 518–520`):
   `cauchySampleLogVar` has strictly positive finite-sample bias relative to `cauchyLogVar μ σ`
   for every `2 ≤ N`, whereas `cauchySampleLogVarCorrected` is unbiased.
2. **Interval supremum lower bound off `{∃ j < N, X_j ∈ I}`** (Section 4.6):
   `sSup_{θ ∈ I} ‖shiftedGeometricMean - γ‖` can fall strictly below `σ` with positive
   probability when no sample point lies in `I`.
3. **Non-integrability and failure of uniform integrability at `N = 1`**
   (Proposition 4.1):
   at `N = 1`, `shiftedGeometricMean k 1 x θ = x 0` is independent of `θ`, hence not integrable
   under `cauchyMeasure`, so uniform integrability holds over `{N : ℕ // 2 ≤ N}` but fails over
   `ℕ+` and `ℕ`.
4. **Branch phase factor in fractional-moment identities** (Proposition 2.4
   versus Remark 2.1):
   when `k ≠ 0`, `cauchyBranchPow k` introduces the branch factor `exp (2k p π i)` in the
   trigonometric positive-half-line expectation and absolute-moment ratio identities.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Papers.arxiv_2104_06124

private lemma scale_nnreal_ne_zero {σ : ℝ} (hσ : 0 < σ) : (⟨σ, hσ.le⟩ : ℝ≥0) ≠ 0 :=
  fun h ↦ hσ.ne' (congrArg Subtype.val h)

/-! ### 1. Finite-Sample Bias of `cauchySampleLogVar` -/

/-- Exact value `cauchyLogVar 0 1 = π ^ 2 / 2` for the standard Cauchy law `C(0, 1)`. -/
theorem cauchyLogVar_zero_one : cauchyLogVar 0 1 = Real.pi ^ 2 / 2 := by
  have hparam : cauchyComplexParam 0 1 = Complex.I := by rw [cauchyComplexParam_def]; simp
  rw [cauchyLogVar_def, hparam, Complex.arg_I]; ring

/-- For every `2 ≤ N` and i.i.d. `C(μ, σ)` sample (`0 < σ`), the expectation of
`cauchySampleLogVar` strictly exceeds `cauchyLogVar μ σ`. -/
theorem cauchySampleLogVar_expectation_gt (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ)
    {N : ℕ} (hN : 2 ≤ N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    cauchyLogVar μ σ < ∫ ω, cauchySampleLogVar k N X ω ∂P := by
  rw [cauchySampleLogVar_expectation μ hσ k hN hindep hlaw]
  have hv : 0 < cauchyLogVar μ σ := cauchyLogVar_pos μ hσ
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : 0 < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hnum_pos : 0 < cauchyLogVar μ σ +
      (N : ℝ) * ‖cauchyBranchLog k (cauchyComplexParam μ σ)‖ ^ 2 := by positivity
  linarith [div_pos hnum_pos (mul_pos hN_pos hN1_pos)]

/-- For every `2 ≤ N` and i.i.d. `C(μ, σ)` sample (`0 < σ`), `cauchySampleLogVar` is not an
unbiased estimator of `cauchyLogVar μ σ`. -/
theorem cauchySampleLogVar_not_unbiased (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ)
    {N : ℕ} (hN : 2 ≤ N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, cauchySampleLogVar k N X ω ∂P ≠ cauchyLogVar μ σ :=
  (cauchySampleLogVar_expectation_gt μ hσ k hN hindep hlaw).ne'

/-- At `μ = 0`, `σ = 1`, `N = 2`, `k = 0`, `E[V_2] = π ^ 2 = 2 * cauchyLogVar 0 1`. -/
theorem cauchySampleLogVar_expectation_std_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure 0 1) P) :
    ∫ ω, cauchySampleLogVar 0 2 X ω ∂P = Real.pi ^ 2 := by
  have hlaw' : ∀ j, HasLaw (X j) (cauchyMeasure 0 ⟨1, one_pos.le⟩) P := hlaw
  rw [cauchySampleLogVar_expectation 0 one_pos 0 le_rfl hindep hlaw', cauchyLogVar_zero_one]
  have hparam : cauchyComplexParam 0 1 = Complex.I := by rw [cauchyComplexParam_def]; simp
  have hlog : cauchyBranchLog 0 Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [cauchyBranchLog_of_ne_zero 0 Complex.I_ne_zero,
      cauchyBranchArg_eq_arg_of_im_nonneg (by simp : 0 ≤ Complex.I.im), Complex.arg_I]; simp
  have hnorm : ‖cauchyBranchLog 0 (cauchyComplexParam 0 1)‖ = Real.pi / 2 := by
    rw [hparam, hlog, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos Real.pi_pos)]
  rw [hnorm]; norm_num; ring

/-- Concrete i.i.d. `C(0, 1)` counterexample at `N = 2, k = 0` showing `cauchySampleLogVar` is
biased whereas `cauchySampleLogVarCorrected` is unbiased. -/
theorem exists_iid_cauchy_sampleLogVar_not_unbiased :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun X P ∧ (∀ j, HasLaw (X j) (cauchyMeasure 0 1) P) ∧
        ∫ ω, cauchySampleLogVar 0 2 X ω ∂P ≠ cauchyLogVar 0 1 ∧
        ∫ ω, cauchySampleLogVarCorrected 0 2 X ω ∂P = cauchyLogVar 0 1 := by
  obtain ⟨Ω, mΩ, P, hP, X, hindep, hlaw⟩ := exists_iid_cauchy_sample 0 one_pos
  have hlaw' : ∀ j, HasLaw (X j) (cauchyMeasure 0 1) P := hlaw
  exact ⟨Ω, mΩ, P, hP, X, hindep, hlaw',
    cauchySampleLogVar_not_unbiased 0 one_pos 0 le_rfl hindep hlaw,
    cauchySampleLogVarCorrected_expectation 0 one_pos 0 le_rfl hindep hlaw⟩

/-! ### 2. Interval Supremum Lower Bound Failure Off `{∃ j < N, X_j ∈ I}` -/

private lemma shiftedGeometricMean_two_eval_of_bounds {x : ℕ → ℝ} {θ : ℝ}
    (hx0 : x 0 ∈ Icc (9 / 10 : ℝ) (11 / 10))
    (hx1 : x 1 ∈ Icc (-11 / 10 : ℝ) (-9 / 10))
    (hθ : θ ∈ Icc (-1 / 10 : ℝ) (1 / 10)) :
    ‖shiftedGeometricMean 0 2 x θ - cauchyComplexParam 0 1‖ ≤ 3 / 10 := by
  have h0_pos : 0 < x 0 - θ := by linarith [hx0.1, hθ.2]
  have h0_lo : (4 / 5 : ℝ) ≤ x 0 - θ := by linarith [hx0.1, hθ.2]
  have h0_hi : x 0 - θ ≤ 6 / 5 := by linarith [hx0.2, hθ.1]
  have h1_neg : x 1 - θ < 0 := by linarith [hx1.2, hθ.1]
  have h1_lo : (4 / 5 : ℝ) ≤ θ - x 1 := by linarith [hx1.2, hθ.1]
  have h1_hi : θ - x 1 ≤ 6 / 5 := by linarith [hx1.1, hθ.2]
  have hinv2 : ((2 : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) := by norm_num
  have hpow0 : cauchyBranchPow 0 ((x 0 - θ : ℝ) : ℂ) ((2 : ℕ) : ℝ)⁻¹ =
      (Real.sqrt (x 0 - θ) : ℂ) := by
    rw [hinv2, cauchyBranchPow_zero_ofReal_pos h0_pos, Real.sqrt_eq_rpow]
  have hexp_half : Complex.exp (((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I) = Complex.I := by
    rw [show ((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I by
      push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  have hpow1 : cauchyBranchPow 0 ((x 1 - θ : ℝ) : ℂ) ((2 : ℕ) : ℝ)⁻¹ =
      Complex.I * (Real.sqrt (θ - x 1) : ℂ) := by
    rw [hinv2, cauchyBranchPow_zero_ofReal_neg h1_neg, hexp_half,
      show -(x 1 - θ) = θ - x 1 by ring, Real.sqrt_eq_rpow]
  have hprod : ∏ j ∈ Finset.range 2,
      cauchyBranchPow 0 ((x j - θ : ℝ) : ℂ) ((2 : ℕ) : ℝ)⁻¹ =
      Complex.I * (Real.sqrt ((x 0 - θ) * (θ - x 1)) : ℂ) := by
    rw [Finset.prod_range_succ, Finset.prod_range_one, hpow0, hpow1,
      Real.sqrt_mul h0_pos.le, Complex.ofReal_mul]; ring
  have hr_lo : (4 / 5 : ℝ) ≤ Real.sqrt ((x 0 - θ) * (θ - x 1)) := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)] using
      Real.sqrt_le_sqrt (by nlinarith : (4 / 5 : ℝ) ^ 2 ≤ (x 0 - θ) * (θ - x 1))
  have hr_hi : Real.sqrt ((x 0 - θ) * (θ - x 1)) ≤ 6 / 5 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6 / 5)] using
      Real.sqrt_le_sqrt (by nlinarith : (x 0 - θ) * (θ - x 1) ≤ (6 / 5 : ℝ) ^ 2)
  have hr_abs : |Real.sqrt ((x 0 - θ) * (θ - x 1)) - 1| ≤ 1 / 5 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hθ_abs : |θ| ≤ 1 / 10 := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hparam : cauchyComplexParam 0 1 = Complex.I := by rw [cauchyComplexParam_def]; simp
  have hdiff : shiftedGeometricMean 0 2 x θ - cauchyComplexParam 0 1 =
      (θ : ℂ) + ((Real.sqrt ((x 0 - θ) * (θ - x 1)) - 1 : ℝ) : ℂ) * Complex.I := by
    rw [shiftedGeometricMean_apply, hparam, hprod]; push_cast; ring
  rw [hdiff]
  calc ‖(θ : ℂ) + ((Real.sqrt ((x 0 - θ) * (θ - x 1)) - 1 : ℝ) : ℂ) * Complex.I‖
      ≤ ‖(θ : ℂ)‖ + ‖((Real.sqrt ((x 0 - θ) * (θ - x 1)) - 1 : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = |θ| + |Real.sqrt ((x 0 - θ) * (θ - x 1)) - 1| := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 1 / 10 + 1 / 5 := add_le_add hθ_abs hr_abs
    _ = 3 / 10 := by norm_num

/-- Deterministic counterexample to the unguarded supremum lower bound at `N = 2, μ = 0, σ = 1`:
when `x 0 ∈ [9/10, 11/10]` and `x 1 ∈ [-11/10, -9/10]`, the supremum over `[-1/10, 1/10]` is
strictly below `σ = 1`. -/
theorem sup_shiftedGeometricMean_lt_one_at_two {x : ℕ → ℝ}
    (hx0 : x 0 ∈ Icc (9 / 10 : ℝ) (11 / 10))
    (hx1 : x 1 ∈ Icc (-11 / 10 : ℝ) (-9 / 10)) :
    sSup ((fun θ : ℝ ↦ ‖shiftedGeometricMean 0 2 x θ - cauchyComplexParam 0 1‖) ''
      Icc (-1 / 10 : ℝ) (1 / 10)) < 1 := by
  have hne : ((fun θ : ℝ ↦
      ‖shiftedGeometricMean 0 2 x θ - cauchyComplexParam 0 1‖) ''
      Icc (-1 / 10 : ℝ) (1 / 10)).Nonempty :=
    (nonempty_Icc.mpr (by norm_num)).image _
  have hle : sSup ((fun θ : ℝ ↦
      ‖shiftedGeometricMean 0 2 x θ - cauchyComplexParam 0 1‖) ''
      Icc (-1 / 10 : ℝ) (1 / 10)) ≤ 3 / 10 := by
    refine csSup_le hne ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact shiftedGeometricMean_two_eval_of_bounds hx0 hx1 hθ
  linarith

private lemma cauchyMeasure_std_Icc_pos {a b : ℝ} (hab : a < b) :
    0 < cauchyMeasure 0 1 (Icc a b) := by
  let M : ℝ := max |a| |b|
  let c : ℝ := Real.pi⁻¹ * (M ^ 2 + 1)⁻¹
  have hc_pos : 0 < c := by positivity
  have hlow : ∀ x ∈ Icc a b, ENNReal.ofReal c ≤ cauchyPDF 0 1 x := fun x hx ↦ by
    have hx_abs : |x| ≤ M := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
    have hx_sq : x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    have hpdf : c ≤ cauchyPDFReal 0 1 x := by
      rw [cauchyPDFReal_def]; dsimp only [c]
      have hden_pos : 0 < (x - 0) ^ 2 + ((1 : ℝ≥0) : ℝ) ^ 2 := by positivity
      have hden_le : (x - 0) ^ 2 + ((1 : ℝ≥0) : ℝ) ^ 2 ≤ M ^ 2 + 1 := by
        simp only [sub_zero, NNReal.coe_one, one_pow]; linarith
      calc Real.pi⁻¹ * (M ^ 2 + 1)⁻¹
          ≤ Real.pi⁻¹ * ((x - 0) ^ 2 + ((1 : ℝ≥0) : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hden_pos hden_le) (by positivity)
        _ = Real.pi⁻¹ * ((1 : ℝ≥0) : ℝ) * ((x - 0) ^ 2 + ((1 : ℝ≥0) : ℝ) ^ 2)⁻¹ := by simp
    rw [cauchyPDF_def]
    exact ENNReal.ofReal_le_ofReal hpdf
  rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
  have hmono : ∫⁻ _ in Icc a b, ENNReal.ofReal c ≤ ∫⁻ x in Icc a b, cauchyPDF 0 1 x :=
    setLIntegral_mono' measurableSet_Icc hlow
  have hconst : ∫⁻ _ in Icc a b, ENNReal.ofReal c = ENNReal.ofReal c * ENNReal.ofReal (b - a) := by
    rw [setLIntegral_const, Real.volume_Icc]
  have hpos : 0 < ENNReal.ofReal c * ENNReal.ofReal (b - a) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  exact lt_of_lt_of_le hpos (hconst ▸ hmono)

/-- For any i.i.d. `C(0, 1)` sample, the event where the supremum of
`‖shiftedGeometricMean 0 2 - i‖` over `[-1/10, 1/10]` is strictly less than `σ = 1` has
strictly positive probability. -/
theorem pos_prob_sup_shiftedGeometricMean_lt_scale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure 0 1) P) :
    0 < P {ω | sSup ((fun θ : ℝ ↦
      ‖shiftedGeometricMean 0 2 (fun j ↦ X j ω) θ - cauchyComplexParam 0 1‖) ''
      Icc (-1 / 10 : ℝ) (1 / 10)) < 1} := by
  let A₀ : Set ℝ := Icc (9 / 10 : ℝ) (11 / 10)
  let A₁ : Set ℝ := Icc (-11 / 10 : ℝ) (-9 / 10)
  have hsub : {ω | (X 0 ω, X 1 ω) ∈ A₀ ×ˢ A₁} ⊆
      {ω | sSup ((fun θ : ℝ ↦
        ‖shiftedGeometricMean 0 2 (fun j ↦ X j ω) θ - cauchyComplexParam 0 1‖) ''
        Icc (-1 / 10 : ℝ) (1 / 10)) < 1} := fun ω ⟨hx0, hx1⟩ ↦
    sup_shiftedGeometricMean_lt_one_at_two (x := fun j ↦ X j ω) hx0 hx1
  have hprod : HasLaw (fun ω ↦ (X 0 ω, X 1 ω))
      ((cauchyMeasure 0 1).prod (cauchyMeasure 0 1)) P :=
    (hindep.indepFun (by decide : (0 : ℕ) ≠ 1)).hasLaw_prod (hlaw 0) (hlaw 1)
  have hmeas_prod : MeasurableSet (A₀ ×ˢ A₁) := measurableSet_Icc.prod measurableSet_Icc
  have hpos_event : 0 < P {ω | (X 0 ω, X 1 ω) ∈ A₀ ×ˢ A₁} := by
    rw [hprod.measure_eq (p := (· ∈ A₀ ×ˢ A₁)) hmeas_prod,
      show {x : ℝ × ℝ | x ∈ A₀ ×ˢ A₁} = A₀ ×ˢ A₁ from rfl, Measure.prod_prod]
    exact ENNReal.mul_pos (cauchyMeasure_std_Icc_pos (by norm_num : (9 / 10 : ℝ) < 11 / 10)).ne'
      (cauchyMeasure_std_Icc_pos (by norm_num : (-11 / 10 : ℝ) < -9 / 10)).ne'
  exact lt_of_lt_of_le hpos_event (measure_mono hsub)

/-- Concrete i.i.d. `C(0, 1)` counterexample with `0 ∈ interior [-1/10, 1/10]` showing that
`sSup_{θ ∈ [-1/10, 1/10]} ‖shiftedGeometricMean 0 2 - i‖ < 1` occurs with strictly positive
probability. -/
theorem exists_iid_cauchy_pos_prob_sup_shiftedGeometricMean_lt_scale :
    (0 : ℝ) ∈ interior (Icc (-1 / 10 : ℝ) (1 / 10)) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun X P ∧ (∀ j, HasLaw (X j) (cauchyMeasure 0 1) P) ∧
        0 < P {ω | sSup ((fun θ : ℝ ↦
          ‖shiftedGeometricMean 0 2 (fun j ↦ X j ω) θ - cauchyComplexParam 0 1‖) ''
          Icc (-1 / 10 : ℝ) (1 / 10)) < 1} := by
  refine ⟨by rw [interior_Icc]; norm_num, ?_⟩
  obtain ⟨Ω, mΩ, P, hP, X, hindep, hlaw⟩ := exists_iid_cauchy_sample 0 one_pos
  have hlaw' : ∀ j, HasLaw (X j) (cauchyMeasure 0 1) P := hlaw
  exact ⟨Ω, mΩ, P, hP, X, hindep, hlaw',
    pos_prob_sup_shiftedGeometricMean_lt_scale hindep hlaw'⟩

/-! ### 3. Non-Integrability and Failure of Uniform Integrability at `N = 1` -/

/-- At `N = 1`, `shiftedGeometricMean k 1 x θ` collapses to `(x 0 : ℂ)` identically in `θ`. -/
theorem shiftedGeometricMean_one_eq (k : ℤ) (x : ℕ → ℝ) (θ : ℝ) :
    shiftedGeometricMean k 1 x θ = (x 0 : ℂ) := by
  rw [shiftedGeometricMean_apply, Finset.prod_range_one]
  simp only [Nat.cast_one, inv_one, cauchyBranchPow_one, Complex.ofReal_sub]
  ring

/-- For `N = 1` and any nonempty compact interval `Icc a b`, the supremum
`sSup_{θ ∈ Icc a b} ‖shiftedGeometricMean k 1 X θ - γ‖` is not integrable whenever `X 0` has law
`C(μ, σ)` (`0 < σ`). -/
theorem not_integrable_sup_shiftedGeometricMean_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {a b : ℝ} (hab : a ≤ b) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX0 : HasLaw (X 0) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ¬ Integrable (fun ω ↦ sSup ((fun θ : ℝ ↦
      ‖shiftedGeometricMean k 1 (fun j ↦ X j ω) θ - cauchyComplexParam μ σ‖) '' Icc a b))
      P := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩
  have hX0' : HasLaw (X 0) (cauchyMeasure μ σ₀) P := hX0
  have : IsProbabilityMeasure P := hX0'.isProbabilityMeasure
  have hs_eq : ∀ ω : Ω,
      sSup ((fun θ : ℝ ↦ ‖shiftedGeometricMean k 1 (fun j ↦ X j ω) θ -
        cauchyComplexParam μ σ‖) '' Icc a b) =
        ‖(X 0 ω : ℂ) - cauchyComplexParam μ σ‖ := fun ω ↦ by
    have himg : (fun θ : ℝ ↦ ‖shiftedGeometricMean k 1 (fun j ↦ X j ω) θ -
        cauchyComplexParam μ σ‖) '' Icc a b =
        {‖(X 0 ω : ℂ) - cauchyComplexParam μ σ‖} := by
      simp_rw [shiftedGeometricMean_one_eq]
      exact (nonempty_Icc.mpr hab).image_const _
    rw [himg, csSup_singleton]
  simp_rw [hs_eq]
  intro hint
  have hint_id_X0 : Integrable (X 0) P := by
    refine (hint.add (integrable_const ‖cauchyComplexParam μ σ‖)).mono'
      hX0'.aemeasurable.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have htri : ‖(X 0 ω : ℂ)‖ ≤
        ‖(X 0 ω : ℂ) - cauchyComplexParam μ σ‖ + ‖cauchyComplexParam μ σ‖ := by
      simpa using norm_add_le ((X 0 ω : ℂ) - cauchyComplexParam μ σ) (cauchyComplexParam μ σ)
    simpa [Real.norm_eq_abs, Complex.norm_real] using htri
  have hint_cauchy : Integrable (id : ℝ → ℝ) (cauchyMeasure μ σ₀) := by
    have hmap : Integrable (id : ℝ → ℝ) (P.map (X 0)) :=
      (integrable_map_measure measurable_id.aestronglyMeasurable hX0'.aemeasurable).mpr
        hint_id_X0
    rwa [hX0'.map_eq] at hmap
  exact TauCeti.Probability.not_integrable_id_cauchyMeasure μ (scale_nnreal_ne_zero hσ)
    hint_cauchy

/-- Uniform integrability of `sSup_{θ ∈ Icc a b} ‖shiftedGeometricMean k N X θ - γ‖` fails over
`N : ℕ+` because the `N = 1` term is not integrable. -/
theorem not_uniformIntegrable_sup_shiftedGeometricMean_pnat (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {a b : ℝ} (hab : a ≤ b) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX0 : HasLaw (X 0) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ¬ UniformIntegrable (fun (N : ℕ+) ω ↦ sSup ((fun θ : ℝ ↦
      ‖shiftedGeometricMean k N.1 (fun j ↦ X j ω) θ - cauchyComplexParam μ σ‖) '' Icc a b))
      1 P := by
  intro hUI
  exact not_integrable_sup_shiftedGeometricMean_one μ hσ hab k hX0
    ((hUI.memLp (1 : ℕ+)).integrable le_rfl)

/-- Uniform integrability of `sSup_{θ ∈ Icc a b} ‖shiftedGeometricMean k N X θ - γ‖` also fails
over `N : ℕ` because the `N = 1` term is not integrable. -/
theorem not_uniformIntegrable_sup_shiftedGeometricMean_nat (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {a b : ℝ} (hab : a ≤ b) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX0 : HasLaw (X 0) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ¬ UniformIntegrable (fun (N : ℕ) ω ↦ sSup ((fun θ : ℝ ↦
      ‖shiftedGeometricMean k N (fun j ↦ X j ω) θ - cauchyComplexParam μ σ‖) '' Icc a b))
      1 P := by
  intro hUI
  exact not_integrable_sup_shiftedGeometricMean_one μ hσ hab k hX0
    ((hUI.memLp 1).integrable le_rfl)

/-- Concrete i.i.d. `C(0, 1)` witness showing uniform integrability of the `Icc (-1) 1` supremum
fails over `ℕ+`. -/
theorem exists_iid_cauchy_not_uniformIntegrable_pnat :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun X P ∧ (∀ j, HasLaw (X j) (cauchyMeasure 0 1) P) ∧
        ¬ UniformIntegrable (fun (N : ℕ+) ω ↦ sSup ((fun θ : ℝ ↦
          ‖shiftedGeometricMean 0 N.1 (fun j ↦ X j ω) θ - cauchyComplexParam 0 1‖) ''
          Icc (-1 : ℝ) 1)) 1 P := by
  obtain ⟨Ω, mΩ, P, hP, X, hindep, hlaw⟩ := exists_iid_cauchy_sample 0 one_pos
  have hlaw' : ∀ j, HasLaw (X j) (cauchyMeasure 0 1) P := hlaw
  exact ⟨Ω, mΩ, P, hP, X, hindep, hlaw',
    not_uniformIntegrable_sup_shiftedGeometricMean_pnat 0 one_pos (by norm_num) 0 (hlaw 0)⟩

/-! ### 4. Branch Phase Factor in Fractional-Moment Identities -/

/-- General-branch repair of the positive-half-line fractional-moment trigonometric identity: for
all `k : ℤ` and `0 < |p| < 1`, switching from branch `0` to `k` introduces the phase factor
`exp (2 * k * p * π * I)`. -/
theorem cauchy_branchPow_pos_expectation_trig (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ)
    {p : ℝ} (hp : |p| < 1) (hp0 : p ≠ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω in {ω | 0 < X ω}, cauchyBranchPow k (X ω : ℂ) p ∂P =
      Complex.exp (((2 * (k : ℝ) * p * Real.pi : ℝ) : ℂ) * Complex.I) *
        ((‖cauchyComplexParam μ σ‖ ^ p *
          Real.sin (p * (Real.pi - Complex.arg (cauchyComplexParam μ σ))) /
            Real.sin (p * Real.pi) : ℝ) : ℂ) := by
  let γ : ℂ := cauchyComplexParam μ σ
  have hγ_ne : γ ≠ 0 := cauchyComplexParam_ne_zero hσ
  have hcγ_ne : conj γ ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hγ_ne
  rw [cauchy_branchPow_pos_expectation μ hσ k hp hp0 hX,
    cauchyBranchPow_eq_zero_mul k hγ_ne p, cauchyBranchPow_eq_zero_mul k hcγ_ne p,
    ← mul_sub, mul_div_assoc, cauchy_branchPow_zero_pos_expectation μ hσ hp hp0]

/-- General-branch repair of the absolute fractional-moment ratio identity: for all `k : ℤ` and
`|p| < 1`, the branch-`k` complex ratio equals `exp (2 * k * p * π * I) * E[|X| ^ p]`. -/
theorem cauchy_abs_rpow_expectation_branchPow (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ)
    {p : ℝ} (hp : |p| < 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    (cauchyBranchPow k (cauchyComplexParam μ σ) p +
      cauchyBranchPow k (-conj (cauchyComplexParam μ σ)) p) /
        (1 + Complex.exp ((p : ℂ) * (Real.pi : ℂ) * Complex.I)) =
      Complex.exp (((2 * (k : ℝ) * p * Real.pi : ℝ) : ℂ) * Complex.I) *
        ((∫ ω, |X ω| ^ p ∂P : ℝ) : ℂ) := by
  let γ : ℂ := cauchyComplexParam μ σ
  have hγ_ne : γ ≠ 0 := cauchyComplexParam_ne_zero hσ
  have hncγ_ne : -conj γ ≠ 0 :=
    neg_ne_zero.mpr ((map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hγ_ne)
  rw [cauchyBranchPow_eq_zero_mul k hγ_ne p, cauchyBranchPow_eq_zero_mul k hncγ_ne p,
    ← mul_add, mul_div_assoc, ← cauchy_abs_rpow_expectation_eq_branchPow_zero μ hσ hp hX]

private lemma exp_two_mul_one_mul_half_pi_I :
    Complex.exp (((2 * ((1 : ℤ) : ℝ) * (1 / 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
  rw [show (((2 * ((1 : ℤ) : ℝ) * (1 / 2 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) =
    (Real.pi : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- Exact evaluation at `μ = 0, σ = 1, k = 1, p = 1 / 2` showing the positive-half-line
trigonometric expression equals `√2 / 2` while the branch-`1` expectation equals `-(√2 / 2)`. -/
theorem cauchy_branchPow_pos_expectation_branch_one_eval
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure 0 1) P) :
    (‖cauchyComplexParam 0 1‖ ^ (1 / 2 : ℝ) *
      Real.sin ((1 / 2 : ℝ) * (Real.pi - Complex.arg (cauchyComplexParam 0 1))) /
        Real.sin ((1 / 2 : ℝ) * Real.pi) = Real.sqrt 2 / 2) ∧
    (∫ ω in {ω | 0 < X ω}, cauchyBranchPow 1 (X ω : ℂ) (1 / 2) ∂P =
      -((Real.sqrt 2 / 2 : ℝ) : ℂ)) := by
  have hparam : cauchyComplexParam 0 1 = Complex.I := by rw [cauchyComplexParam_def]; simp
  have htrig : ‖cauchyComplexParam 0 1‖ ^ (1 / 2 : ℝ) *
      Real.sin ((1 / 2 : ℝ) * (Real.pi - Complex.arg (cauchyComplexParam 0 1))) /
        Real.sin ((1 / 2 : ℝ) * Real.pi) = Real.sqrt 2 / 2 := by
    rw [hparam, Complex.norm_I, Real.one_rpow, one_mul, Complex.arg_I,
      show (1 / 2 : ℝ) * (Real.pi - Real.pi / 2) = Real.pi / 4 by ring,
      show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring,
      Real.sin_pi_div_four, Real.sin_pi_div_two, div_one]
  refine ⟨htrig, ?_⟩
  have hX' : HasLaw X (cauchyMeasure 0 ⟨1, one_pos.le⟩) P := hX
  rw [cauchy_branchPow_pos_expectation_trig 0 one_pos 1 (by norm_num) (by norm_num) hX', htrig,
    exp_two_mul_one_mul_half_pi_I, neg_one_mul]

/-- Disproof of the branch-independent reading of the positive-half-line trigonometric identity at
`μ = 0, σ = 1, k = 1, p = 1 / 2`. -/
theorem cauchy_branchPow_pos_expectation_ne_trig_branch_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure 0 1) P) :
    ∫ ω in {ω | 0 < X ω}, cauchyBranchPow 1 (X ω : ℂ) (1 / 2) ∂P ≠
      ((‖cauchyComplexParam 0 1‖ ^ (1 / 2 : ℝ) *
        Real.sin ((1 / 2 : ℝ) * (Real.pi - Complex.arg (cauchyComplexParam 0 1))) /
          Real.sin ((1 / 2 : ℝ) * Real.pi) : ℝ) : ℂ) := by
  obtain ⟨htrig, hint⟩ := cauchy_branchPow_pos_expectation_branch_one_eval hX
  rw [hint, htrig]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.neg_re, Complex.ofReal_re] at hre
  linarith [show (0 : ℝ) < Real.sqrt 2 / 2 by positivity]

/-- Exact evaluation `E[|X| ^ (1 / 2)] = √2` for `X ~ C(0, 1)`. -/
theorem cauchy_abs_rpow_half_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure 0 1) P) :
    ∫ ω, |X ω| ^ (1 / 2 : ℝ) ∂P = Real.sqrt 2 := by
  have hX' : HasLaw X (cauchyMeasure 0 ⟨1, one_pos.le⟩) P := hX
  rw [cauchy_abs_rpow_expectation 0 one_pos (by norm_num) hX']
  have hparam : cauchyComplexParam 0 1 = Complex.I := by rw [cauchyComplexParam_def]; simp
  rw [hparam, Complex.norm_I, Real.one_rpow, one_mul, Complex.arg_I, sub_self, mul_zero,
    Real.cos_zero, show (1 / 2 : ℝ) * Real.pi / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  field_simp [Real.sqrt_ne_zero'.mpr two_pos]
  nlinarith [Real.sq_sqrt zero_le_two]

/-- Disproof of the branch-independent reading of the absolute fractional-moment ratio identity at
`μ = 0, σ = 1, k = 1, p = 1 / 2`. -/
theorem cauchy_abs_rpow_ne_branchPow_ratio_branch_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure 0 1) P) :
    ((∫ ω, |X ω| ^ (1 / 2 : ℝ) ∂P : ℝ) : ℂ) ≠
      (cauchyBranchPow 1 (cauchyComplexParam 0 1) (1 / 2) +
        cauchyBranchPow 1 (-conj (cauchyComplexParam 0 1)) (1 / 2)) /
        (1 + Complex.exp (((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I)) := by
  have hX' : HasLaw X (cauchyMeasure 0 ⟨1, one_pos.le⟩) P := hX
  rw [cauchy_abs_rpow_expectation_branchPow 0 one_pos 1 (by norm_num) hX',
    exp_two_mul_one_mul_half_pi_I, neg_one_mul, cauchy_abs_rpow_half_eval hX]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.neg_re, Complex.ofReal_re] at hre
  linarith [Real.sqrt_pos.mpr two_pos]

/-- Concrete `C(0, 1)` witness (`id` on `(ℝ, cauchyMeasure 0 1)`) exhibiting both branch-`1`
fractional-moment discrepancies at `p = 1 / 2`. -/
theorem exists_cauchy_branchPow_discrepancy_branch_one :
    HasLaw (id : ℝ → ℝ) (cauchyMeasure 0 1) (cauchyMeasure 0 1) ∧
      (∫ ω in {ω : ℝ | 0 < ω}, cauchyBranchPow 1 (ω : ℂ) (1 / 2) ∂(cauchyMeasure 0 1) ≠
        ((‖cauchyComplexParam 0 1‖ ^ (1 / 2 : ℝ) *
          Real.sin ((1 / 2 : ℝ) * (Real.pi - Complex.arg (cauchyComplexParam 0 1))) /
            Real.sin ((1 / 2 : ℝ) * Real.pi) : ℝ) : ℂ)) ∧
      (((∫ ω : ℝ, |ω| ^ (1 / 2 : ℝ) ∂(cauchyMeasure 0 1) : ℝ) : ℂ) ≠
        (cauchyBranchPow 1 (cauchyComplexParam 0 1) (1 / 2) +
          cauchyBranchPow 1 (-conj (cauchyComplexParam 0 1)) (1 / 2)) /
          (1 + Complex.exp (((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I))) :=
  ⟨HasLaw.id,
    cauchy_branchPow_pos_expectation_ne_trig_branch_one (HasLaw.id (μ := cauchyMeasure 0 1)),
    cauchy_abs_rpow_ne_branchPow_ratio_branch_one (HasLaw.id (μ := cauchyMeasure 0 1))⟩

end Papers.arxiv_2104_06124

end
