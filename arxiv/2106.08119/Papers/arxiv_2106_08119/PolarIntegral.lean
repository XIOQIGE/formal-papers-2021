module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, Mark Rudelson, "When a
   system of real quadratic equations has a solution", arXiv:2106.08119,
   https://arxiv.org/abs/2106.08119, DOI: https://doi.org/10.1016/j.aim.2022.108391. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08119.BenchmarkIntegral
public import Papers.arxiv_2106_08119.HomogeneousCriterion
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Polar Coordinate Reduction, Numerical Estimates, and Traceless Triple Witness

This module formalizes the polar coordinate reduction of the $\mathbb{R}^m$ Fourier integral to the
unit sphere $\mathbb{S}^{m-1}$, the quantitative numerical estimates for $\eta = 10^{-6}$ and
$m \ge 3$, and an explicit diagonal $m = 3$ traceless Frobenius-orthonormal witness under standard
Lean axioms for Alexander Barvinok and Mark Rudelson, *When a system of real quadratic equations has
a solution*, `arXiv:2106.08119v2` (`main.tex`).

## Main declarations

1. **Polar coordinate reduction and Fourier solvability bridges**:
   `Papers.arxiv_2106_08119.toSphere_univ_toReal_pos`,
   `Papers.arxiv_2106_08119.integrable_norm_detInvSqrt_of_sphere_bounds`,
   `Papers.arxiv_2106_08119.fourier_integral_eq_toSphere_smul_uniformSphere_integral`,
   `Papers.arxiv_2106_08119.fourier_trace_integral_ne_zero_of_re_polar_pos`,
   `Papers.arxiv_2106_08119.fourier_homog_integral_ne_zero_of_re_polar_pos`.
2. **Quantitative numerical constants and estimates (`barvinokRudelsonEta = 10⁻⁶`, `3 ≤ m`)**:
   `Papers.arxiv_2106_08119.barvinokRudelsonEta`, `barvinokRudelsonEta_def`,
   `barvinokRudelsonEta_pos`, `rpow_half_le_one_div_ten_sqrt`, `sqrt_eta_div_le_one_div_ten_sqrt`,
   `three_div_forty_mul_exp_one_eighth_lt`, `peeling_threshold_shift_le`,
   `peeling_exponent_le_neg_five_sq`, `sum_Icc_exp_neg_five_sq_lt`,
   `tsum_succ_exp_neg_five_sq_lt`, `benchmark_quarter_sub_tail_pos`.
3. **Domain-authentic `m = 3` traceless orthonormal witness**:
   `Papers.arxiv_2106_08119.exists_traceless_orthonormal_triple_norm_sum_sq_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.08119v2`):
- `` (L200–202): `barvinokRudelsonEta`.
- `` (``–``, L964–983): polar integrability, factorization,
  and inhomogeneous/homogeneous Fourier criterion bridges.
- `` (``, ``, L1017–1077):
  `three_div_forty_mul_exp_one_eighth_lt`, `peeling_threshold_shift_le`,
  `peeling_exponent_le_neg_five_sq`, `sum_Icc_exp_neg_five_sq_lt`,
  `benchmark_quarter_sub_tail_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_08119

open Filter Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator Topology

/-! ### 1. Polar coordinate reduction of the $\mathbb{R}^m$ Fourier integral -/

section PolarReduction

/-- For `1 ≤ m`, the surface area of the unit sphere in `EuclideanSpace ℝ (Fin m)` is positive. -/
theorem toSphere_univ_toReal_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin m))).toSphere
      Set.univ).toReal := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  exact ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)

/-- For `1 ≤ m` and symmetric matrices `A` whose unit-sphere combinations have unit Frobenius norm
and operator norm at most `1 / (10 * √m)`, `t ↦ ‖detInvSqrt (matrixCombo A t)‖` is integrable. -/
theorem integrable_norm_detInvSqrt_of_sphere_bounds {m n : ℕ} (hm : 1 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).IsSymm)
    (hHS : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      (matrixCombo A w * matrixCombo A w).trace = 1)
    (hOp : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      ‖matrixCombo A w‖ ≤ 1 / (10 * Real.sqrt (m : ℝ))) :
    Integrable (fun t : EuclideanSpace ℝ (Fin m) ↦ ‖detInvSqrt (matrixCombo A t)‖)
      MeasureTheory.volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hcont : Continuous fun t : EuclideanSpace ℝ (Fin m) ↦ ‖detInvSqrt (matrixCombo A t)‖ :=
    continuous_norm.comp (continuous_detInvSqrt_matrixCombo hA)
  refine ⟨hcont.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)).mpr ?_⟩
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hcont.measurable.ennreal_ofReal,
    finrank_euclideanSpace_fin]
  let g (τ : ℝ) : ℝ := τ ^ (m - 1) * (1 + τ ^ 2 / (100 * (m : ℝ))) ^ ((1 - 100 * (m : ℝ)) / 4)
  have hg_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact mul_nonneg (pow_nonneg (mem_Ioi.mp hτ).le _) (Real.rpow_nonneg (by positivity) _)
  have hg_lt_top : ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (g τ) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal hg_nn).mp
      (integrableOn_pow_mul_rpow_Ioi_zero hm).hasFiniteIntegral
  have hray (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
      ∫⁻ τ in Ioi (0 : ℝ),
        ENNReal.ofReal (τ ^ (m - 1)) * ENNReal.ofReal ‖detInvSqrt (matrixCombo A (τ • w.1))‖ ≤
        ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (g τ) :=
    setLIntegral_mono' measurableSet_Ioi fun τ hτ ↦ by
      have hτ_pos : 0 < τ := mem_Ioi.mp hτ
      rw [matrixCombo_smul, ← ENNReal.ofReal_mul (pow_nonneg hτ_pos.le _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (norm_detInvSqrt_smul_le_rpow hm (isSymm_matrixCombo hA w.1) (hHS w.1 w.2) (hOp w.1 w.2) τ)
        (pow_nonneg hτ_pos.le _))
  exact (lintegral_mono hray).trans_lt <|
    (lintegral_const _).trans_lt (ENNReal.mul_lt_top hg_lt_top (measure_lt_top _ _))

/-- Polar coordinate factorization of the $\mathbb{R}^m$ Fourier integral of `detInvSqrt` into the
sphere surface area times the expectation over `uniformSphereMeasure`. -/
theorem fourier_integral_eq_toSphere_smul_uniformSphere_integral {m n : ℕ} (hm : 1 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).IsSymm)
    (hHS : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      (matrixCombo A w * matrixCombo A w).trace = 1)
    (hOp : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      ‖matrixCombo A w‖ ≤ 1 / (10 * Real.sqrt (m : ℝ))) (α : Fin m → ℝ) :
    ∫ t : EuclideanSpace ℝ (Fin m),
        detInvSqrt (matrixCombo A t) * Complex.exp (-Complex.I * ∑ i : Fin m, (α i * t i : ℝ)) =
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin m))).toSphere
          Set.univ).toReal •
        ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
          (∫ τ in Set.Ioi (0 : ℝ), ((τ : ℂ) ^ (m - 1)) * detInvSqrt (τ • matrixCombo A w.1) *
            Complex.exp (-Complex.I * (τ : ℂ) * ∑ i : Fin m, (α i * w.1 i : ℝ)))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let G (t : EuclideanSpace ℝ (Fin m)) : ℂ :=
    detInvSqrt (matrixCombo A t) * Complex.exp (-Complex.I * ∑ i : Fin m, (α i * t i : ℝ))
  have hG_cont : Continuous G := by
    have := continuous_detInvSqrt_matrixCombo hA; dsimp only [G]; fun_prop
  have hG_int : Integrable G volume :=
    (integrable_norm_detInvSqrt_of_sphere_bounds hm hA hHS hOp).mono'
      hG_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ by
        have hexp : ‖Complex.exp (-Complex.I * ∑ i : Fin m, (α i * t i : ℝ))‖ = 1 := by
          rw [show -Complex.I * ∑ i : Fin m, (α i * t i : ℝ) =
            ((-(∑ i : Fin m, α i * t i) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        simp only [G, norm_mul, hexp, mul_one, le_rfl])
  change ∫ t : EuclideanSpace ℝ (Fin m), G t = _
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi G hG_int, finrank_euclideanSpace_fin]
  have hinner (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
      (∫ τ in Ioi (0 : ℝ), τ ^ (m - 1) • G (τ • w.1)) =
        ∫ τ in Ioi (0 : ℝ), ((τ : ℂ) ^ (m - 1)) * detInvSqrt (τ • matrixCombo A w.1) *
          Complex.exp (-Complex.I * (τ : ℂ) * ∑ i : Fin m, (α i * w.1 i : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
      dsimp only [G]
      rw [Complex.real_smul, Complex.ofReal_pow, matrixCombo_smul, ← mul_assoc]
      congr 1; congr 1
      have hsum : ∑ i : Fin m, (α i * (τ • w.1) i : ℝ) = τ * ∑ i : Fin m, α i * w.1 i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring
      rw [hsum]; push_cast; ring
  simp_rw [hinner]
  rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    smul_smul, mul_inv_cancel₀ (toSphere_univ_toReal_pos hm).ne', one_smul]

/-- If the real part of the unit-sphere polar expectation is positive, then the trace-matched
quadratic system `∀ i, quadEval (A i) x = (A i).trace` admits a real solution. -/
theorem fourier_trace_integral_ne_zero_of_re_polar_pos {m n : ℕ} (hm : 1 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).IsSymm)
    (hHS : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      (matrixCombo A w * matrixCombo A w).trace = 1)
    (hOp : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      ‖matrixCombo A w‖ ≤ 1 / (10 * Real.sqrt (m : ℝ)))
    (hRe : 0 < (∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      (∫ τ in Set.Ioi (0 : ℝ), ((τ : ℂ) ^ (m - 1)) * detInvSqrt (τ • matrixCombo A w.1) *
        Complex.exp (-Complex.I * (τ : ℂ) * ((matrixCombo A w.1).trace : ℂ) / 2))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).re) :
    HasQuadSolution A (fun i ↦ (A i).trace) := by
  refine hasQuadSolution_of_fourier_integral_ne_zero hA (fun i ↦ (A i).trace)
    (integrable_norm_detInvSqrt_of_sphere_bounds hm hA hHS hOp) ?_
  rw [fourier_integral_eq_toSphere_smul_uniformSphere_integral hm hA hHS hOp
    (fun i ↦ (A i).trace / 2)]
  have htr_eq (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (τ : ℝ) :
      -Complex.I * (τ : ℂ) * ∑ i : Fin m, ((A i).trace / 2 * w.1 i : ℝ) =
        -Complex.I * (τ : ℂ) * ((matrixCombo A w.1).trace : ℂ) / 2 := by
    have hsum : ∑ i : Fin m, (A i).trace / 2 * w.1 i = (matrixCombo A w.1).trace / 2 := by
      rw [trace_matrixCombo, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; push_cast; ring
  simp_rw [htr_eq]
  intro hzero; have hre0 := congrArg Complex.re hzero
  rw [Complex.smul_re, smul_eq_mul, Complex.zero_re] at hre0
  linarith [mul_pos (toSphere_univ_toReal_pos hm) hRe]

/-- For traceless symmetric matrices `A`, if the real part of the unit-sphere polar expectation is
positive, then the homogeneous system `∀ i, quadEval (A i) x = 0` admits a nonzero solution. -/
theorem fourier_homog_integral_ne_zero_of_re_polar_pos {m n : ℕ} (hm : 1 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).IsSymm) (htr : ∀ i, (A i).trace = 0)
    (hHS : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      (matrixCombo A w * matrixCombo A w).trace = 1)
    (hOp : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      ‖matrixCombo A w‖ ≤ 1 / (10 * Real.sqrt (m : ℝ)))
    (hRe : 0 < (∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      (∫ τ in Set.Ioi (0 : ℝ), ((τ : ℂ) ^ (m - 1)) * detInvSqrt (τ • matrixCombo A w.1) *
        Complex.exp (-Complex.I * (τ : ℂ) * ((matrixCombo A w.1).trace : ℂ) / 2))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).re) :
    HasNonzeroQuadSolution A := by
  have hInt := integrable_norm_detInvSqrt_of_sphere_bounds hm hA hHS hOp
  have hmn : m < n := by have := two_mul_lt_of_integrable_norm_detInvSqrt hm hA hInt; omega
  refine hasNonzeroQuadSolution_of_fourier_integral_ne_zero hA hmn hInt ?_
  have hexp0 : (∫ t : EuclideanSpace ℝ (Fin m), detInvSqrt (matrixCombo A t)) =
      ∫ t : EuclideanSpace ℝ (Fin m), detInvSqrt (matrixCombo A t) *
        Complex.exp (-Complex.I * ∑ i : Fin m, ((0 : Fin m → ℝ) i * t i : ℝ)) := by simp
  rw [hexp0, fourier_integral_eq_toSphere_smul_uniformSphere_integral hm hA hHS hOp 0]
  have htr_zero (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (τ : ℝ) :
      -Complex.I * (τ : ℂ) * ∑ i : Fin m, ((0 : Fin m → ℝ) i * w.1 i : ℝ) =
        -Complex.I * (τ : ℂ) * ((matrixCombo A w.1).trace : ℂ) / 2 := by
    simp [trace_matrixCombo, htr]
  simp_rw [htr_zero]
  intro hzero; have hre0 := congrArg Complex.re hzero
  rw [Complex.smul_re, smul_eq_mul, Complex.zero_re] at hre0
  linarith [mul_pos (toSphere_univ_toReal_pos hm) hRe]

end PolarReduction

/-! ### 2. Quantitative numerical constants and estimates for `η = 10⁻⁶` and `3 ≤ m` -/

section NumericalBounds

/-- Explicit absolute constant `η = 10⁻⁶` for the quadratic solvability threshold. -/
noncomputable def barvinokRudelsonEta : ℝ := (10 : ℝ)⁻¹ ^ 6

/-- Definitional formula `barvinokRudelsonEta = (10 : ℝ)⁻¹ ^ 6`. -/
theorem barvinokRudelsonEta_def : barvinokRudelsonEta = (10 : ℝ)⁻¹ ^ 6 := by rfl

/-- Strict positivity `0 < barvinokRudelsonEta`. -/
theorem barvinokRudelsonEta_pos : 0 < barvinokRudelsonEta := by
  rw [barvinokRudelsonEta_def]; positivity

/-- For `1 ≤ m` and `0 ≤ s ≤ barvinokRudelsonEta / m`, `s ^ (1 / 2) ≤ 1 / (10 * √m)`. -/
theorem rpow_half_le_one_div_ten_sqrt {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ barvinokRudelsonEta / (m : ℝ)) :
    s ^ (1 / 2 : ℝ) ≤ 1 / (10 * Real.sqrt (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : s ≤ (1 / (10 * Real.sqrt (m : ℝ))) ^ 2 := by
    refine hs.trans ?_
    rw [barvinokRudelsonEta_def, div_pow, one_pow, mul_pow, Real.sq_sqrt hm_pos.le]
    field_simp [hm_pos.ne']; norm_num
  refine (Real.rpow_le_rpow hs0 h1 (by norm_num)).trans_eq ?_
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num [Real.rpow_one]

/-- For `1 ≤ m` and `0 ≤ s ≤ barvinokRudelsonEta / m`, `√s ≤ 1 / (10 * √m)`. -/
theorem sqrt_eta_div_le_one_div_ten_sqrt {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ barvinokRudelsonEta / (m : ℝ)) :
    Real.sqrt s ≤ 1 / (10 * Real.sqrt (m : ℝ)) := by
  rw [Real.sqrt_eq_rpow]; exact rpow_half_le_one_div_ten_sqrt hm hs0 hs

/-- Numerical upper bound `(3 / 40) * exp (1 / 8) < 1 / 10`. -/
theorem three_div_forty_mul_exp_one_eighth_lt :
    (3 / 40 : ℝ) * Real.exp (1 / 8) < 1 / 10 := by
  have h1 : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8) := by linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
  have h2 : Real.exp (1 / 8) ≤ 8 / 7 := by
    rw [show (1 / 8 : ℝ) = -(-1 / 8) by ring, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
  linarith

/-- Peeling threshold shift inequality
`(3 / (m + 2) * (η / m)) ^ (1 / 4) + k / (8 * √m) ≤ k / (5 * √m)` for `1 ≤ m` and `1 ≤ k`. -/
theorem peeling_threshold_shift_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (3 / ((m : ℝ) + 2) * (barvinokRudelsonEta / (m : ℝ))) ^ (1 / 4 : ℝ) +
        (k : ℝ) / (8 * Real.sqrt (m : ℝ)) ≤
      (k : ℝ) / (5 * Real.sqrt (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have heta : 0 < barvinokRudelsonEta := barvinokRudelsonEta_pos
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  let b : ℝ := 3 / (40 * Real.sqrt (m : ℝ))
  have hb_pos : 0 < b := by positivity
  have h4 : 3 / ((m : ℝ) + 2) * (barvinokRudelsonEta / (m : ℝ)) ≤ b ^ 4 := by
    dsimp only [b]; rw [barvinokRudelsonEta_def, div_pow, mul_pow,
      show (Real.sqrt (m : ℝ)) ^ 4 = ((Real.sqrt (m : ℝ)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hm_pos.le, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (m : ℝ)]
  have hrpow : (3 / ((m : ℝ) + 2) * (barvinokRudelsonEta / (m : ℝ))) ^ (1 / 4 : ℝ) ≤ b := by
    refine (Real.rpow_le_rpow (by positivity) h4 (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast b 4, ← Real.rpow_mul hb_pos.le]; norm_num [Real.rpow_one]
  have hk_diff : b ≤ (k : ℝ) / (5 * Real.sqrt (m : ℝ)) - (k : ℝ) / (8 * Real.sqrt (m : ℝ)) := by
    dsimp only [b]
    rw [show (k : ℝ) / (5 * Real.sqrt (m : ℝ)) - (k : ℝ) / (8 * Real.sqrt (m : ℝ)) =
      (3 * (k : ℝ)) / (40 * Real.sqrt (m : ℝ)) by field_simp [hsqrt_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- Peeling exponent bound
`((k + 1) ^ 4) / 8 - (k / (8 * √m)) ^ 2 * (m - 1) / (2 * s ^ (1 / 2)) ≤ -5 * k ^ 2`
for `3 ≤ m`, `1 ≤ k ≤ 5 * (η * m) ^ (1 / 4)`, and `0 < s ≤ η / m`. -/
theorem peeling_exponent_le_neg_five_sq {m k : ℕ} (hm : 3 ≤ m) (hk1 : 1 ≤ k)
    (hk_hi : (k : ℝ) ≤ 5 * (barvinokRudelsonEta * (m : ℝ)) ^ (1 / 4 : ℝ))
    {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ barvinokRudelsonEta / (m : ℝ)) :
    ((k : ℝ) + 1) ^ 4 / 8 -
        ((k : ℝ) / (8 * Real.sqrt (m : ℝ))) ^ 2 * ((m : ℝ) - 1) / (2 * s ^ (1 / 2 : ℝ)) ≤
      -5 * (k : ℝ) ^ 2 := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm_sub_pos : 0 < (m : ℝ) - 1 := by linarith
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hs_rpow_pos : 0 < s ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hs_pos _
  have hk1_pow : ((k : ℝ) + 1) ^ 4 / 8 ≤ 2 * (k : ℝ) ^ 4 := by
    have hp := pow_le_pow_left₀ (by positivity) (by linarith : (k : ℝ) + 1 ≤ 2 * (k : ℝ)) 4
    linarith [show (2 * (k : ℝ)) ^ 4 / 8 = 2 * (k : ℝ) ^ 4 by ring]
  have hk_sq : (k : ℝ) ^ 2 ≤ (1 / 40 : ℝ) * Real.sqrt (m : ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hk_hi 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul (mul_nonneg barvinokRudelsonEta_pos.le hm_pos.le),
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul barvinokRudelsonEta_pos.le, barvinokRudelsonEta_def,
      show Real.sqrt ((10 : ℝ)⁻¹ ^ 6) = (10 : ℝ)⁻¹ ^ 3 by
        rw [show (10 : ℝ)⁻¹ ^ 6 = ((10 : ℝ)⁻¹ ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
    ring
  have hterm1 : ((k : ℝ) + 1) ^ 4 / 8 ≤ (1 / 20 : ℝ) * (k : ℝ) ^ 2 * Real.sqrt (m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hk_sq (by positivity : 0 ≤ 2 * (k : ℝ) ^ 2)
    linarith [show 2 * (k : ℝ) ^ 2 * (k : ℝ) ^ 2 = 2 * (k : ℝ) ^ 4 by ring]
  have hs_half : s ^ (1 / 2 : ℝ) ≤ (1 / 1000 : ℝ) / Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; refine Real.sqrt_le_iff.mpr ⟨by positivity, hs_le.trans_eq ?_⟩
    rw [barvinokRudelsonEta_def, div_pow, Real.sq_sqrt hm_pos.le]; ring
  have hterm2 : (125 / 24 : ℝ) * (k : ℝ) ^ 2 * Real.sqrt (m : ℝ) ≤
      ((k : ℝ) / (8 * Real.sqrt (m : ℝ))) ^ 2 * ((m : ℝ) - 1) / (2 * s ^ (1 / 2 : ℝ)) := by
    have hdiv : ((k : ℝ) / (8 * Real.sqrt (m : ℝ))) ^ 2 * ((m : ℝ) - 1) /
          (2 * ((1 / 1000 : ℝ) / Real.sqrt (m : ℝ))) ≤
        ((k : ℝ) / (8 * Real.sqrt (m : ℝ))) ^ 2 * ((m : ℝ) - 1) / (2 * s ^ (1 / 2 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hs_half zero_le_two)
    refine le_trans ?_ hdiv
    have hsimp : ((k : ℝ) / (8 * Real.sqrt (m : ℝ))) ^ 2 * ((m : ℝ) - 1) /
          (2 * ((1 / 1000 : ℝ) / Real.sqrt (m : ℝ))) =
        (125 / 16 : ℝ) * (k : ℝ) ^ 2 * (((m : ℝ) - 1) / Real.sqrt (m : ℝ)) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hm_pos.le]
      field_simp [hm_pos.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hm_pos.le]; ring
    rw [hsimp]
    have hratio : (2 / 3 : ℝ) * Real.sqrt (m : ℝ) ≤ ((m : ℝ) - 1) / Real.sqrt (m : ℝ) := by
      refine (le_div_iff₀ hsqrt_pos).mpr ?_; rw [mul_assoc, ← sq, Real.sq_sqrt hm_pos.le]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hratio
      (by positivity : 0 ≤ (125 / 16 : ℝ) * (k : ℝ) ^ 2)]
  have hcomb : (1 / 20 : ℝ) * (k : ℝ) ^ 2 * Real.sqrt (m : ℝ) -
      (125 / 24 : ℝ) * (k : ℝ) ^ 2 * Real.sqrt (m : ℝ) ≤ -5 * (k : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (k : ℝ), mul_le_mul_of_nonneg_left hsqrt_ge1 (sq_nonneg (k : ℝ))]
  linarith

private lemma eight_div_three_le_exp_one : (8 / 3 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h; exact h

private lemma exp_neg_five_lt_inv_101 : Real.exp (-5) < 1 / 101 := by
  have h5 : (101 : ℝ) < Real.exp 5 := by
    have hp := pow_le_pow_left₀ (by norm_num) eight_div_three_le_exp_one 5
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hp
    linarith [show (101 : ℝ) < (8 / 3 : ℝ) ^ 5 by norm_num]
  rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) h5

private lemma one_sub_mul_sum_Icc_pow {r : ℝ} (K : ℕ) :
    (1 - r) * ∑ k ∈ Finset.Icc 1 K, r ^ k = r - r ^ (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 K), mul_add, ih]; ring

private lemma sum_Icc_exp_neg_five_sq_le_geom (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, Real.exp (-5 * (k : ℝ) ^ 2) ≤
      Real.exp (-5) / (1 - Real.exp (-5)) := by
  let r : ℝ := Real.exp (-5)
  have hr_pos : 0 < r := Real.exp_pos (-5)
  have hr_lt : r < 1 / 101 := exp_neg_five_lt_inv_101
  have hterm : ∑ k ∈ Finset.Icc 1 K, Real.exp (-5 * (k : ℝ) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 K, r ^ k := Finset.sum_le_sum fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    rw [show r ^ k = Real.exp (-5 * (k : ℝ)) by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have htel := one_sub_mul_sum_Icc_pow (r := r) K
  have hrK_nn : 0 ≤ r ^ (K + 1) := pow_nonneg hr_pos.le (K + 1)
  exact hterm.trans ((le_div_iff₀' (by linarith)).mpr (by linarith))

/-- Finite Gaussian-peeling sum bound `∑ k ∈ Icc 1 K, exp (-5 * k ^ 2) < 1 / 100`. -/
theorem sum_Icc_exp_neg_five_sq_lt (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, Real.exp (-5 * (k : ℝ) ^ 2) < 1 / 100 := by
  have hr_lt : Real.exp (-5) < 1 / 101 := exp_neg_five_lt_inv_101
  exact (sum_Icc_exp_neg_five_sq_le_geom K).trans_lt ((div_lt_iff₀ (by linarith)).mpr (by linarith))

/-- Infinite Gaussian-peeling series bound `∑' k : ℕ, exp (-5 * (k + 1) ^ 2) < 1 / 100`. -/
theorem tsum_succ_exp_neg_five_sq_lt :
    (∑' k : ℕ, Real.exp (-5 * ((k + 1 : ℕ) : ℝ) ^ 2)) < 1 / 100 := by
  have hr_lt : Real.exp (-5) < 1 / 101 := exp_neg_five_lt_inv_101
  have hsum_le (K : ℕ) : ∑ k ∈ Finset.range K, Real.exp (-5 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      Real.exp (-5) / (1 - Real.exp (-5)) := by
    have hbij : ∑ k ∈ Finset.range K, Real.exp (-5 * ((k + 1 : ℕ) : ℝ) ^ 2) =
        ∑ k ∈ Finset.Icc 1 K, Real.exp (-5 * (k : ℝ) ^ 2) :=
      Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, Finset.mem_range.mp hk⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
          Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩) (fun _ _ ↦ rfl)
    rw [hbij]; exact sum_Icc_exp_neg_five_sq_le_geom K
  have hsumm := summable_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) hsum_le
  exact (hsumm.tsum_le_of_sum_range_le hsum_le).trans_lt
    ((div_lt_iff₀ (by linarith)).mpr (by linarith))

/-- For every `3 ≤ m`, one quarter of the benchmark integral on `(0, 5 * √m]` strictly exceeds
`(1 / (20 * m)) * m ^ (m / 2) * exp (-3 * m)`. -/
theorem benchmark_quarter_sub_tail_pos {m : ℕ} (hm : 3 ≤ m) :
    0 < (1 / 4 : ℝ) *
          (∫ τ in Set.Ioc (0 : ℝ) (5 * Real.sqrt (m : ℝ)), τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4)) -
        (1 / (20 * (m : ℝ))) * (m : ℝ) ^ ((m : ℝ) / 2) * Real.exp (-3 * (m : ℝ)) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm_sub_pos : 0 < (m : ℝ) - 1 := by linarith
  have hbench := le_integral_Ioc_pow_mul_exp_neg_sq_div_four (by omega : 2 ≤ m)
  let d : ℕ := m - 3
  have hd_eq : d + 3 = m := Nat.sub_add_cancel hm
  have hm_cast : (m : ℝ) = (d : ℝ) + 3 := by exact_mod_cast hd_eq.symm
  have hexp3_ge : (18 : ℝ) ≤ Real.exp 3 := by
    have hp := pow_le_pow_left₀ (by norm_num) eight_div_three_le_exp_one 3
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hp
    linarith [show (18 : ℝ) ≤ (8 / 3 : ℝ) ^ 3 by norm_num]
  have hexp_neg3_le : Real.exp (-3) ≤ 1 / 18 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp3_ge
  have hexp_neg25_le : Real.exp (-25 / 8) ≤ 1 / 18 :=
    (Real.exp_le_exp.mpr (by norm_num : (-25 / 8 : ℝ) ≤ -3)).trans hexp_neg3_le
  have hbase_ge : (4 / 5 : ℝ) ^ m ≤ (2 / Real.exp 1) ^ ((m : ℝ) / 2) := by
    have h1 : (4 / 5 : ℝ) ≤ Real.sqrt (2 / Real.exp 1) :=
      Real.le_sqrt_of_sq_le ((le_div_iff₀ (Real.exp_pos 1)).mpr
        (by linarith [Real.exp_one_lt_d9, show (4 / 5 : ℝ) ^ 2 * 3 ≤ 2 by norm_num]))
    refine (pow_le_pow_left₀ (by norm_num) h1 m).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hsqrt_ratio : Real.sqrt (2 * Real.pi / ((m : ℝ) - 1)) ≤
      2 * Real.sqrt (Real.pi / (m : ℝ)) := by
    rw [show (2 : ℝ) * Real.sqrt (Real.pi / (m : ℝ)) = Real.sqrt (4 * (Real.pi / (m : ℝ))) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_div_assoc', div_le_div_iff₀ hm_sub_pos hm_pos]; nlinarith [Real.pi_gt_three]
  have hinv_le_sqrt : 1 / (m : ℝ) ≤ Real.sqrt (Real.pi / (m : ℝ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hm_pos]; nlinarith [Real.pi_gt_three]
  have ht2_decay : (2 : ℝ) ^ m * Real.exp (-25 * ((m : ℝ) - 1) / 8) ≤
      (2 / 81 : ℝ) * (4 / 5 : ℝ) ^ d := by
    have hexp_split : Real.exp (-25 * ((m : ℝ) - 1) / 8) =
        Real.exp (-25 / 8) ^ 2 * Real.exp (-25 / 8) ^ d := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1
      rw [hm_cast]; push_cast; ring
    rw [hexp_split, ← hd_eq, show (2 : ℝ) ^ (d + 3) = 8 * (2 : ℝ) ^ d by rw [pow_add]; ring]
    calc _ = (8 * Real.exp (-25 / 8) ^ 2) * (2 * Real.exp (-25 / 8)) ^ d := by rw [mul_pow]; ring
      _ ≤ (8 * (1 / 18 : ℝ) ^ 2) * (4 / 5 : ℝ) ^ d :=
          mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.exp_pos _).le hexp_neg25_le 2) (by norm_num))
            (pow_le_pow_left₀ (by positivity) (by linarith) d) (by positivity) (by norm_num)
      _ = (2 / 81 : ℝ) * (4 / 5 : ℝ) ^ d := by ring
  have ht3_decay : Real.exp (-3 * (m : ℝ)) ≤ (1 / 5832 : ℝ) * (4 / 5 : ℝ) ^ d := by
    have hexp_split : Real.exp (-3 * (m : ℝ)) = Real.exp (-3) ^ 3 * Real.exp (-3) ^ d := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1
      rw [hm_cast]; push_cast; ring
    rw [hexp_split]
    calc Real.exp (-3) ^ 3 * Real.exp (-3) ^ d
      _ ≤ (1 / 18 : ℝ) ^ 3 * (4 / 5 : ℝ) ^ d :=
          mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hexp_neg3_le 3)
            (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) d) (by positivity) (by norm_num)
      _ = (1 / 5832 : ℝ) * (4 / 5 : ℝ) ^ d := by ring
  let S : ℝ := (m : ℝ) ^ ((m : ℝ) / 2) * Real.sqrt (Real.pi / (m : ℝ))
  have hS_pos : 0 < S :=
    mul_pos (Real.rpow_pos_of_pos hm_pos _) (Real.sqrt_pos.mpr (div_pos Real.pi_pos hm_pos))
  have hT1 : S * ((16 / 125 : ℝ) * (4 / 5 : ℝ) ^ d) ≤
      (1 / 4 : ℝ) * ((m : ℝ) ^ ((m : ℝ) / 2) * Real.sqrt (Real.pi / (m : ℝ)) *
        (2 / Real.exp 1) ^ ((m : ℝ) / 2)) := by
    have hd3 : (4 / 5 : ℝ) ^ m = (64 / 125 : ℝ) * (4 / 5 : ℝ) ^ d := by rw [← hd_eq, pow_add]; ring
    calc S * ((16 / 125 : ℝ) * (4 / 5 : ℝ) ^ d)
      _ = (1 / 4 : ℝ) * (S * (4 / 5 : ℝ) ^ m) := by rw [hd3]; ring
      _ ≤ (1 / 4 : ℝ) * (S * (2 / Real.exp 1) ^ ((m : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbase_ge hS_pos.le) (by norm_num)
  have hT2 : (1 / 4 : ℝ) * (Real.sqrt (2 * Real.pi / ((m : ℝ) - 1)) * (2 : ℝ) ^ m *
        (m : ℝ) ^ ((m : ℝ) / 2) * Real.exp (-25 * ((m : ℝ) - 1) / 8)) ≤
      S * ((1 / 81 : ℝ) * (4 / 5 : ℝ) ^ d) := by
    calc _ = (1 / 4 : ℝ) * (m : ℝ) ^ ((m : ℝ) / 2) * Real.sqrt (2 * Real.pi / ((m : ℝ) - 1)) *
            ((2 : ℝ) ^ m * Real.exp (-25 * ((m : ℝ) - 1) / 8)) := by ring
      _ ≤ (1 / 4 : ℝ) * (m : ℝ) ^ ((m : ℝ) / 2) * (2 * Real.sqrt (Real.pi / (m : ℝ))) *
            ((2 / 81 : ℝ) * (4 / 5 : ℝ) ^ d) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_ratio (by positivity)) ht2_decay
            (by positivity) (by positivity)
      _ = S * ((1 / 81 : ℝ) * (4 / 5 : ℝ) ^ d) := by dsimp only [S]; ring
  have hT3 : (1 / (20 * (m : ℝ))) * (m : ℝ) ^ ((m : ℝ) / 2) * Real.exp (-3 * (m : ℝ)) ≤
      S * ((1 / 116640 : ℝ) * (4 / 5 : ℝ) ^ d) := by
    calc _ = (1 / 20 : ℝ) * (m : ℝ) ^ ((m : ℝ) / 2) * (1 / (m : ℝ)) *
            Real.exp (-3 * (m : ℝ)) := by ring
      _ ≤ (1 / 20 : ℝ) * (m : ℝ) ^ ((m : ℝ) / 2) * Real.sqrt (Real.pi / (m : ℝ)) *
            ((1 / 5832 : ℝ) * (4 / 5 : ℝ) ^ d) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv_le_sqrt (by positivity)) ht3_decay
            (by positivity) (by positivity)
      _ = S * ((1 / 116640 : ℝ) * (4 / 5 : ℝ) ^ d) := by dsimp only [S]; ring
  have hpos_rem : 0 < S * (((16 / 125 : ℝ) - 1 / 81 - 1 / 116640) * (4 / 5 : ℝ) ^ d) :=
    mul_pos hS_pos (mul_pos (by norm_num) (pow_pos (by norm_num) d))
  linarith

end NumericalBounds

/-! ### 3. Domain-authentic `m = 3` traceless orthonormal witness -/

section Witnesses

/-- There exist `N > 3` and a Frobenius-orthonormal triple `A : Fin 3 → Matrix (Fin N) (Fin N) ℝ`
of traceless symmetric matrices satisfying `‖∑ i : Fin 3, A i ^ 2‖ ≤ barvinokRudelsonEta / 3`. -/
theorem exists_traceless_orthonormal_triple_norm_sum_sq_le :
    ∃ (N : ℕ) (A : Fin 3 → Matrix (Fin N) (Fin N) ℝ),
      3 < N ∧ IsFrobeniusOrthonormal A ∧ (∀ i : Fin 3, (A i).trace = 0) ∧
        ‖∑ i : Fin 3, A i ^ 2‖ ≤ barvinokRudelsonEta / 3 := by
  let K : ℕ := 2 * 10 ^ 6
  let N : ℕ := (3 * K) * 2
  have hN3 : 3 < N := by dsimp only [N, K]; norm_num
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by dsimp only [K]; norm_num
  let e : (Fin 3 × Fin K) × Fin 2 ≃ Fin N :=
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv
  let c : ℝ := (Real.sqrt (2 * (K : ℝ)))⁻¹
  have hc_sq : c ^ 2 = (2 * (K : ℝ))⁻¹ := by dsimp only [c]; rw [inv_pow, Real.sq_sqrt h2K_pos.le]
  let d (i : Fin 3) (p : Fin N) : ℝ :=
    if (e.symm p).1.1 = i then (if (e.symm p).2 = 0 then c else -c) else 0
  let A (i : Fin 3) : Matrix (Fin N) (Fin N) ℝ := diagonal (d i)
  refine ⟨N, A, hN3, ?_, ?_, ?_⟩
  · rw [isFrobeniusOrthonormal_iff]
    refine ⟨fun i ↦ isSymm_diagonal (d i), fun i j ↦ ?_⟩
    dsimp only [A]; rw [diagonal_mul_diagonal, trace_diagonal, ← e.sum_comp]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      have hsq (q : (Fin 3 × Fin K) × Fin 2) :
          d i (e q) * d i (e q) = if q.1.1 = i then c ^ 2 else 0 := by
        dsimp only [d]; rw [e.symm_apply_apply]
        by_cases h1 : q.1.1 = i
        · by_cases h2 : q.2 = 0 <;> simp [h1, h2, sq]
        · simp [h1]
      simp_rw [hsq]
      calc ∑ q : (Fin 3 × Fin K) × Fin 2, (if q.1.1 = i then c ^ 2 else 0)
        _ = ∑ ik : Fin 3 × Fin K, ∑ _b : Fin 2, (if ik.1 = i then c ^ 2 else 0) :=
            Fintype.sum_prod_type _
        _ = ∑ x : Fin 3, ∑ _k : Fin K, ∑ _b : Fin 2, (if x = i then c ^ 2 else 0) :=
            Fintype.sum_prod_type _
        _ = ∑ x : Fin 3, (if x = i then 2 * (K : ℝ) * c ^ 2 else 0) :=
            Finset.sum_congr rfl fun x _ ↦ by
              by_cases hx : x = i
              · simp [hx]; ring
              · simp [hx]
        _ = 2 * (K : ℝ) * c ^ 2 := by simp
        _ = 1 := by rw [hc_sq, mul_inv_cancel₀ h2K_pos.ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      dsimp only [d]; rw [e.symm_apply_apply]; by_cases h1 : q.1.1 = i <;> simp [h1, hij]
  · intro i; dsimp only [A]; rw [trace_diagonal, ← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun ik _ ↦ ?_
    rw [Fin.sum_univ_two]; dsimp only [d]; rw [e.symm_apply_apply, e.symm_apply_apply]
    by_cases hik : ik.1 = i <;> simp [hik]
  · have hsum_diag : (∑ i : Fin 3, A i ^ 2) = diagonal (fun _ : Fin N ↦ c ^ 2) := by
      rw [Fin.sum_univ_three]; simp only [A, sq, diagonal_mul_diagonal]
      rw [diagonal_add, diagonal_add]; congr 1; funext p
      have hp_term (i : Fin 3) :
          d i p * d i p = if (e.symm p).1.1 = i then c ^ 2 else 0 := by
        dsimp only [d]
        by_cases h1 : (e.symm p).1.1 = i
        · by_cases h2 : (e.symm p).2 = 0 <;> simp [h1, h2, sq]
        · simp [h1]
      rw [hp_term 0, hp_term 1, hp_term 2]
      generalize (e.symm p).1.1 = i₀; fin_cases i₀ <;> simp [sq]
    rw [hsum_diag, l2_opNorm_diagonal]
    have hnorm_le : ‖fun _ : Fin N ↦ c ^ 2‖ ≤ c ^ 2 :=
      (pi_norm_le_iff_of_nonneg (sq_nonneg c)).mpr fun _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg c)]
    refine hnorm_le.trans ?_
    rw [hc_sq, barvinokRudelsonEta_def]; dsimp only [K]; norm_num

end Witnesses

end Papers.arxiv_2106_08119
