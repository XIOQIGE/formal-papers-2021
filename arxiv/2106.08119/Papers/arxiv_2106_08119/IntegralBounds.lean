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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2106_08119.DetInvSqrt

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Tail and Initial-Interval Radial Integral Estimates for `detInvSqrt`

This module formalizes the radial tail estimate (``) and initial-interval modulus and
real-part bounds (``) under standard Lean axioms from Section 5 (`Estimating
integrals`) of Alexander Barvinok and Mark Rudelson, *When a system of real quadratic equations has
a solution*, `arXiv:2106.08119v2` (`main.tex`).

## Main declarations

- Spectral helpers: `Papers.arxiv_2106_08119.trace_pow_eq_sum_eigenvalues_pow_of_isSymm`,
  `Papers.arxiv_2106_08119.abs_eigenvalues_le_opNorm_of_isHermitian`.
- Radial majorant, integrability, and tail bound:
  `Papers.arxiv_2106_08119.norm_detInvSqrt_smul_le_rpow`,
  `Papers.arxiv_2106_08119.integrableOn_pow_mul_rpow_Ioi_zero`,
  `Papers.arxiv_2106_08119.integrableOn_pow_mul_norm_detInvSqrt_Ioi_zero`,
  `Papers.arxiv_2106_08119.integrableOn_pow_mul_norm_detInvSqrt_Ioi_tail`,
  `Papers.arxiv_2106_08119.integrableOn_pow_mul_detInvSqrt_mul_cexp_Ioi_zero`,
  `Papers.arxiv_2106_08119.integral_Ioi_pow_mul_norm_detInvSqrt_lt`.
- Initial-interval bounds:
  `Papers.arxiv_2106_08119.exp_neg_sq_div_four_le_norm_detInvSqrt_smul`,
  `Papers.arxiv_2106_08119.norm_detInvSqrt_smul_le_exp_fourth_moment`,
  `Papers.arxiv_2106_08119.integral_Ioc_pow_mul_norm_detInvSqrt_le`,
  `Papers.arxiv_2106_08119.half_mul_exp_le_re_detInvSqrt_smul_mul_cexp`,
  `Papers.arxiv_2106_08119.half_mul_integral_Ioc_le_re_integral_detInvSqrt`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.08119v2`, ``):
- `` (L806–844): `norm_detInvSqrt_smul_le_rpow`,
  `integrableOn_pow_mul_rpow_Ioi_zero`, `integrableOn_pow_mul_norm_detInvSqrt_Ioi_zero`,
  `integrableOn_pow_mul_norm_detInvSqrt_Ioi_tail`,
  `integrableOn_pow_mul_detInvSqrt_mul_cexp_Ioi_zero`, `integral_Ioi_pow_mul_norm_detInvSqrt_lt`.
- ``, `` (L848–911):
  `exp_neg_sq_div_four_le_norm_detInvSqrt_smul`, `norm_detInvSqrt_smul_le_exp_fourth_moment`,
  `integral_Ioc_pow_mul_norm_detInvSqrt_le`, `half_mul_exp_le_re_detInvSqrt_smul_mul_cexp`,
  `half_mul_integral_Ioc_le_re_integral_detInvSqrt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_08119

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology

/-! ### 1. Eigenvalue-power trace identities and spectral-norm bounds -/

section SpectralMoments

/-- For any real symmetric `n × n` matrix `A` and `k : ℕ`, `(A ^ k).trace` equals the sum of the
`k`-th powers of the eigenvalues of `A`. -/
theorem trace_pow_eq_sum_eigenvalues_pow_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (k : ℕ) :
    (A ^ k).trace = ∑ j : n, (isHermitian_iff_isSymm.mpr hA).eigenvalues j ^ k :=
  (isHermitian_iff_isSymm.mpr hA).trace_pow_eq_sum_eigenvalues_pow k

/-- Every eigenvalue of a real Hermitian `n × n` matrix `A` has absolute value bounded by `‖A‖`. -/
theorem abs_eigenvalues_le_opNorm_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (j : n) : |hA.eigenvalues j| ≤ ‖A‖ := by
  let v : EuclideanSpace ℝ n := hA.eigenvectorBasis j
  have hv : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j
  have heig : toEuclideanCLM (𝕜 := ℝ) A v = hA.eigenvalues j • v := by
    apply WithLp.ofLp_injective 2
    simpa only [ofLp_toEuclideanCLM, WithLp.ofLp_smul] using hA.mulVec_eigenvectorBasis j
  calc |hA.eigenvalues j|
    _ = ‖hA.eigenvalues j • v‖ := by rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
    _ = ‖toEuclideanCLM (𝕜 := ℝ) A v‖ := by rw [heig]
    _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) A‖ * ‖v‖ := (toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v
    _ = ‖A‖ := by rw [l2_opNorm_toEuclideanCLM, hv, mul_one]

private lemma norm_detInvSqrt_smul_eq_exp_sum_log {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (τ : ℝ) :
    ‖detInvSqrt (τ • A)‖ =
      Real.exp (-(1 / 4 : ℝ) * ∑ j : Fin n, Real.log (1 + hA.eigenvalues j ^ 2 * τ ^ 2)) := by
  rw [norm_detInvSqrt_smul_of_isHermitian hA τ]
  have hprod : ∏ j : Fin n, (1 + hA.eigenvalues j ^ 2 * τ ^ 2) ^ (-(1 / 4 : ℝ)) =
      ∏ j : Fin n, Real.exp (-(1 / 4 : ℝ) * Real.log (1 + hA.eigenvalues j ^ 2 * τ ^ 2)) :=
    Finset.prod_congr rfl fun _ _ ↦ by rw [Real.rpow_def_of_pos (by positivity), mul_comm]
  rw [hprod, ← Real.exp_sum, Finset.mul_sum]

end SpectralMoments

/-! ### 2. Radial majorant, full-line integrability, and tail bound -/

section TailBound

private lemma continuous_detInvSqrt_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    Continuous fun τ : ℝ ↦ detInvSqrt (τ • A) :=
  continuous_detInvSqrt_comp (continuous_id.smul continuous_const) fun τ ↦ hA.smul τ

/-- Pointwise radial decay bound
`‖detInvSqrt (τ • A)‖ ≤ (1 + τ ^ 2 / (100 * m)) ^ ((1 - 100 * m) / 4)` for any symmetric `A`
satisfying `(A * A).trace = 1` and `‖A‖ ≤ 1 / (10 * √m)` with `1 ≤ m`. -/
theorem norm_detInvSqrt_smul_le_rpow {m n : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hHS : (A * A).trace = 1)
    (hOp : ‖A‖ ≤ 1 / (10 * Real.sqrt (m : ℝ))) (τ : ℝ) :
    ‖detInvSqrt (τ • A)‖ ≤ (1 + τ ^ 2 / (100 * (m : ℝ))) ^ ((1 - 100 * (m : ℝ)) / 4) := by
  let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h100m_pos : (0 : ℝ) < 100 * (m : ℝ) := by positivity
  set B : ℝ := τ ^ 2 / (100 * (m : ℝ))
  have hB_nn : 0 ≤ B := by positivity
  have h1B_pos : 0 < 1 + B := by linarith
  have hlog_le : ∀ j : Fin n, 100 * (m : ℝ) * hH.eigenvalues j ^ 2 * Real.log (1 + B) ≤
      Real.log (1 + hH.eigenvalues j ^ 2 * τ ^ 2) := fun j ↦ by
    set p : ℝ := 100 * (m : ℝ) * hH.eigenvalues j ^ 2
    have habs : |hH.eigenvalues j| ≤ 1 / (10 * Real.sqrt (m : ℝ)) :=
      (abs_eigenvalues_le_opNorm_of_isHermitian hH j).trans hOp
    have hsq : hH.eigenvalues j ^ 2 ≤ 1 / (100 * (m : ℝ)) := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq ?_
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
    have hb := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ B) (by positivity)
      ((le_div_iff₀' h100m_pos).mp hsq)
    have hpB : p * B = hH.eigenvalues j ^ 2 * τ ^ 2 := by dsimp [p, B]; field_simp [h100m_pos.ne']
    rw [hpB] at hb
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos h1B_pos p) hb
    rwa [Real.log_rpow h1B_pos] at hlog
  have hsum : 100 * (m : ℝ) * Real.log (1 + B) ≤
      ∑ j : Fin n, Real.log (1 + hH.eigenvalues j ^ 2 * τ ^ 2) := by
    calc 100 * (m : ℝ) * Real.log (1 + B)
      _ = ∑ j : Fin n, 100 * (m : ℝ) * hH.eigenvalues j ^ 2 * Real.log (1 + B) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum,
            ← trace_pow_eq_sum_eigenvalues_pow_of_isSymm hA 2, sq A, hHS, mul_one]
      _ ≤ ∑ j : Fin n, Real.log (1 + hH.eigenvalues j ^ 2 * τ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hlog_le j
  have htight : ‖detInvSqrt (τ • A)‖ ≤ (1 + B) ^ (-25 * (m : ℝ)) := by
    rw [norm_detInvSqrt_smul_eq_exp_sum_log hH τ, Real.rpow_def_of_pos h1B_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  exact htight.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))

private lemma hasDerivAt_neg_inv_mul_one_add_sq_rpow {q : ℝ} (hq : 1 < q) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -(1 / (q - 1)) * (1 + u ^ 2) ^ (1 - q))
      ((1 + s ^ 2) ^ (-q) * (2 * s)) s := by
  have h1s : 0 < 1 + s ^ 2 := by positivity
  have hd_inner : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add 1
  refine ((hd_inner.rpow_const (p := 1 - q) (Or.inl h1s.ne')).const_mul
    (-(1 / (q - 1)))).congr_deriv ?_
  rw [show 1 - q - 1 = -q by ring]; field_simp [sub_ne_zero.mpr hq.ne']; ring

private lemma tendsto_neg_inv_mul_one_add_sq_rpow_atTop {q : ℝ} (hq : 1 < q) :
    Tendsto (fun u : ℝ ↦ -(1 / (q - 1)) * (1 + u ^ 2) ^ (1 - q)) atTop (𝓝 0) := by
  have hsq := tendsto_atTop_add_const_left atTop (1 : ℝ) (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hrpow : Tendsto (fun u : ℝ ↦ (1 + u ^ 2) ^ (1 - q)) atTop (𝓝 0) := by
    rw [show 1 - q = -(q - 1) by ring]; exact (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).comp hsq
  simpa using hrpow.const_mul (-(1 / (q - 1)))

private lemma pow_sub_one_mul_rpow_le_deriv_majorant {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : 1 / 2 ≤ s) :
    s ^ (m - 1) * (1 + s ^ 2) ^ ((1 - 100 * (m : ℝ)) / 4) ≤
      (1 + s ^ 2) ^ (-((98 * (m : ℝ) + 1) / 4)) * (2 * s) := by
  have h1s_pos : 0 < 1 + s ^ 2 := by positivity
  have hs_le : s ≤ (1 + s ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hpow : s ^ (m - 1) ≤ (1 + s ^ 2) ^ (((m : ℝ) - 1) / 2) := by
    refine (pow_le_pow_left₀ (by linarith) hs_le (m - 1)).trans_eq ?_
    rw [← Real.rpow_natCast, Nat.cast_sub hm, Nat.cast_one, ← Real.rpow_mul h1s_pos.le]
    congr 1; ring
  have h1 := mul_le_mul_of_nonneg_right hpow
    (Real.rpow_nonneg h1s_pos.le ((1 - 100 * (m : ℝ)) / 4))
  refine (h1.trans (le_mul_of_one_le_right (b := 2 * s) (by positivity) (by linarith))).trans_eq ?_
  rw [← Real.rpow_add h1s_pos]; congr 2; ring

private lemma integrableOn_pow_mul_rpow_Ioi_half {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun s : ℝ ↦ s ^ (m - 1) * (1 + s ^ 2) ^ ((1 - 100 * (m : ℝ)) / 4))
      (Ioi (1 / 2 : ℝ)) volume := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : 1 < (98 * (m : ℝ) + 1) / 4 := by linarith
  have hmaj := integrableOn_Ioi_deriv_of_nonneg' (a := (1 / 2 : ℝ))
    (fun s _ ↦ hasDerivAt_neg_inv_mul_one_add_sq_rpow hq s)
    (fun s hs ↦ mul_nonneg (by positivity) (by linarith [mem_Ioi.mp hs]))
    (tendsto_neg_inv_mul_one_add_sq_rpow_atTop hq)
  have hcont : Continuous fun s : ℝ ↦ s ^ (m - 1) * (1 + s ^ 2) ^ ((1 - 100 * (m : ℝ)) / 4) :=
    (continuous_pow (m - 1)).mul <| Continuous.rpow_const
      (continuous_const.add (continuous_pow 2)) fun _ ↦ Or.inl (by positivity)
  refine hmaj.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs_pos : 0 < s := by linarith [mem_Ioi.mp hs]
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_sub_one_mul_rpow_le_deriv_majorant hm (mem_Ioi.mp hs).le

private lemma majorant_comp_ten_mul_sqrt {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    ((10 * Real.sqrt (m : ℝ)) * s) ^ (m - 1) *
        (1 + ((10 * Real.sqrt (m : ℝ)) * s) ^ 2 / (100 * (m : ℝ))) ^ ((1 - 100 * (m : ℝ)) / 4) =
      (10 * Real.sqrt (m : ℝ)) ^ (m - 1) *
        (s ^ (m - 1) * (1 + s ^ 2) ^ ((1 - 100 * (m : ℝ)) / 4)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hcs : ((10 * Real.sqrt (m : ℝ)) * s) ^ 2 / (100 * (m : ℝ)) = s ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; field_simp [hm_pos.ne']; ring
  rw [mul_pow, hcs, mul_assoc]

private lemma integrableOn_pow_mul_rpow_Ioi_tail {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn
      (fun τ : ℝ ↦ τ ^ (m - 1) * (1 + τ ^ 2 / (100 * (m : ℝ))) ^ ((1 - 100 * (m : ℝ)) / 4))
      (Ioi (5 * Real.sqrt (m : ℝ))) volume := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [show 5 * Real.sqrt (m : ℝ) = (10 * Real.sqrt (m : ℝ)) * (1 / 2 : ℝ) by ring,
    ← integrableOn_Ioi_comp_mul_left_iff _ (1 / 2 : ℝ) (by positivity),
    funext (majorant_comp_ten_mul_sqrt hm)]
  exact (integrableOn_pow_mul_rpow_Ioi_half hm).const_mul _

/-- For `1 ≤ m`, the `A`-independent radial majorant
`τ ↦ τ ^ (m - 1) * (1 + τ ^ 2 / (100 * m)) ^ ((1 - 100 * m) / 4)` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_rpow_Ioi_zero {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn
      (fun τ : ℝ ↦ τ ^ (m - 1) * (1 + τ ^ 2 / (100 * (m : ℝ))) ^ ((1 - 100 * (m : ℝ)) / 4))
      (Ioi (0 : ℝ)) volume := by
  have hcont : Continuous
      (fun τ : ℝ ↦ τ ^ (m - 1) * (1 + τ ^ 2 / (100 * (m : ℝ))) ^ ((1 - 100 * (m : ℝ)) / 4)) :=
    (continuous_pow (m - 1)).mul <| Continuous.rpow_const
      (continuous_const.add ((continuous_pow 2).div_const (100 * (m : ℝ))))
      fun _ ↦ Or.inl (by positivity)
  rw [← Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ 5 * Real.sqrt (m : ℝ))]
  exact (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union
    (integrableOn_pow_mul_rpow_Ioi_tail hm)

/-- For `1 ≤ m` and any symmetric `A` with `(A * A).trace = 1` and `‖A‖ ≤ 1 / (10 * √m)`,
`τ ↦ τ ^ (m - 1) * ‖detInvSqrt (τ • A)‖` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_norm_detInvSqrt_Ioi_zero {m n : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hHS : (A * A).trace = 1)
    (hOp : ‖A‖ ≤ 1 / (10 * Real.sqrt (m : ℝ))) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ (m - 1) * ‖detInvSqrt (τ • A)‖) (Ioi (0 : ℝ)) volume := by
  have hcont : Continuous fun τ : ℝ ↦ τ ^ (m - 1) * ‖detInvSqrt (τ • A)‖ :=
    (continuous_pow (m - 1)).mul (continuous_norm.comp (continuous_detInvSqrt_smul hA))
  refine (integrableOn_pow_mul_rpow_Ioi_zero hm).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  have hτ_pos : 0 < τ := mem_Ioi.mp hτ
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hτ_pos.le _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (norm_detInvSqrt_smul_le_rpow hm hA hHS hOp τ)
    (pow_nonneg hτ_pos.le _)

/-- For `1 ≤ m` and any symmetric `A` with `(A * A).trace = 1` and `‖A‖ ≤ 1 / (10 * √m)`,
`τ ↦ τ ^ (m - 1) * ‖detInvSqrt (τ • A)‖` is integrable on `(5 * √m, ∞)`. -/
theorem integrableOn_pow_mul_norm_detInvSqrt_Ioi_tail {m n : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hHS : (A * A).trace = 1)
    (hOp : ‖A‖ ≤ 1 / (10 * Real.sqrt (m : ℝ))) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ (m - 1) * ‖detInvSqrt (τ • A)‖)
      (Ioi (5 * Real.sqrt (m : ℝ))) volume :=
  (integrableOn_pow_mul_norm_detInvSqrt_Ioi_zero hm hA hHS hOp).mono_set
    (Ioi_subset_Ioi (by positivity))

/-- For `1 ≤ m` and any symmetric `A` with `(A * A).trace = 1` and `‖A‖ ≤ 1 / (10 * √m)`,
`τ ↦ τ ^ (m - 1) * detInvSqrt (τ • A) * exp (-I * τ * A.trace / 2)` is Bochner integrable on
`(0, ∞)`. -/
theorem integrableOn_pow_mul_detInvSqrt_mul_cexp_Ioi_zero {m n : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hHS : (A * A).trace = 1)
    (hOp : ‖A‖ ≤ 1 / (10 * Real.sqrt (m : ℝ))) :
    IntegrableOn (fun τ : ℝ ↦ ((τ : ℂ) ^ (m - 1)) * detInvSqrt (τ • A) *
      Complex.exp (-Complex.I * (τ : ℂ) * (A.trace : ℂ) / 2)) (Ioi (0 : ℝ)) volume := by
  have hcont : Continuous fun τ : ℝ ↦ ((τ : ℂ) ^ (m - 1)) * detInvSqrt (τ • A) *
      Complex.exp (-Complex.I * (τ : ℂ) * (A.trace : ℂ) / 2) :=
    ((Complex.continuous_ofReal.pow (m - 1)).mul (continuous_detInvSqrt_smul hA)).mul <|
      Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).div_const 2)
  refine (integrableOn_pow_mul_norm_detInvSqrt_Ioi_zero hm hA hHS hOp).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  have hexp_norm : ‖Complex.exp (-Complex.I * (τ : ℂ) * (A.trace : ℂ) / 2)‖ = 1 := by
    rw [show -Complex.I * (τ : ℂ) * (A.trace : ℂ) / 2 =
      ((-(τ * A.trace / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hexp_norm, mul_one, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (mem_Ioi.mp hτ).le]

private lemma tail_prefactor_lt {m : ℕ} (hm : 2 ≤ m) :
    (4 / (98 * (m : ℝ) - 3)) * (4 / 5 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 / (20 * (m : ℝ)) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hrpow_lt : (4 / 5 : ℝ) ^ (-(3 / 4 : ℝ)) < 6 / 5 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
    rw [← Real.rpow_natCast ((4 / 5 : ℝ) ^ _), ← Real.rpow_mul (by positivity),
      show -(3 / 4 : ℝ) * (4 : ℕ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  refine (mul_lt_mul_of_pos_left hrpow_lt (div_pos (by norm_num) (by linarith))).trans ?_
  rw [div_mul_div_comm, div_lt_div_iff₀ (by linarith) (by positivity)]; linarith

private lemma ten_mul_four_fifths_rpow_lt_exp_neg_three :
    10 * (4 / 5 : ℝ) ^ (49 / 2 : ℝ) < Real.exp (-3) := by
  have hrpow_le : (4 / 5 : ℝ) ^ (49 / 2 : ℝ) ≤ (4 / 5 : ℝ) ^ (24 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have hpow24 : (4 / 5 : ℝ) ^ (24 : ℕ) < (17 / 100 : ℝ) ^ (3 : ℕ) := by
    rw [show (24 : ℕ) = 8 * 3 by rfl, pow_mul]
    exact pow_lt_pow_left₀ (by norm_num : (4 / 5 : ℝ) ^ 8 < 17 / 100) (by positivity) (by decide)
  have he1 : Real.exp 1 < 68 / 25 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he3 : Real.exp 3 < 203 / 10 := by
    rw [show Real.exp 3 = Real.exp 1 ^ (3 : ℕ) by rw [← Real.exp_nat_mul]; norm_num]
    linarith [pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide : 3 ≠ 0),
      show (68 / 25 : ℝ) ^ 3 < 203 / 10 by norm_num]
  have hexp_lb : 10 / 203 < Real.exp (-3) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 3)]; simpa using he3
  linarith [show (17 / 100 : ℝ) ^ 3 = 4913 / 1000000 by norm_num]

/-- Strict tail integral bound on `(5 * √m, ∞)` for `2 ≤ m` and any symmetric `A` satisfying
`(A * A).trace = 1` and `‖A‖ ≤ 1 / (10 * √m)`. -/
theorem integral_Ioi_pow_mul_norm_detInvSqrt_lt {m n : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hHS : (A * A).trace = 1)
    (hOp : ‖A‖ ≤ 1 / (10 * Real.sqrt (m : ℝ))) :
    ∫ τ in Ioi (5 * Real.sqrt (m : ℝ)), τ ^ (m - 1) * ‖detInvSqrt (τ • A)‖ <
      (1 / (20 * (m : ℝ))) * (m : ℝ) ^ ((m : ℝ) / 2) * Real.exp (-3 * (m : ℝ)) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set c : ℝ := 10 * Real.sqrt (m : ℝ)
  have hc_pos : 0 < c := by positivity
  have hmono1 := setIntegral_mono_on (integrableOn_pow_mul_norm_detInvSqrt_Ioi_tail hm1 hA hHS hOp)
    (integrableOn_pow_mul_rpow_Ioi_tail hm1) measurableSet_Ioi fun τ hτ ↦
      mul_le_mul_of_nonneg_left (norm_detInvSqrt_smul_le_rpow hm1 hA hHS hOp τ)
        (pow_nonneg (le_trans (by positivity) (mem_Ioi.mp hτ).le) _)
  have hcov : ∫ τ in Ioi (5 * Real.sqrt (m : ℝ)),
        τ ^ (m - 1) * (1 + τ ^ 2 / (100 * (m : ℝ))) ^ ((1 - 100 * (m : ℝ)) / 4) =
      (m : ℝ) ^ ((m : ℝ) / 2) * (10 : ℝ) ^ m *
        ∫ s in Ioi (1 / 2 : ℝ), s ^ (m - 1) * (1 + s ^ 2) ^ ((1 - 100 * (m : ℝ)) / 4) := by
    rw [show 5 * Real.sqrt (m : ℝ) = c * (1 / 2 : ℝ) by dsimp only [c]; ring,
      ← integral_comp_mul_left_Ioi' _ (1 / 2 : ℝ) hc_pos, smul_eq_mul,
      funext (majorant_comp_ten_mul_sqrt hm1), integral_const_mul, ← mul_assoc]
    congr 1; rw [← pow_succ', Nat.sub_add_cancel hm1]; dsimp only [c]
    rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((m : ℝ) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul hm_pos.le, show (1 / 2 : ℝ) * (m : ℝ) = (m : ℝ) / 2 by ring, mul_comm]
  set q : ℝ := (98 * (m : ℝ) + 1) / 4
  have hq : 1 < q := by dsimp only [q]; linarith
  have hderiv_nn : ∀ s ∈ Ioi (1 / 2 : ℝ), 0 ≤ (1 + s ^ 2) ^ (-q) * (2 * s) :=
    fun s hs ↦ mul_nonneg (by positivity) (by linarith [mem_Ioi.mp hs])
  have hmono2 : ∫ s in Ioi (1 / 2 : ℝ), s ^ (m - 1) * (1 + s ^ 2) ^ ((1 - 100 * (m : ℝ)) / 4) ≤
      (4 / (98 * (m : ℝ) - 3)) * (4 / 5 : ℝ) ^ ((98 * (m : ℝ) - 3) / 4) := by
    refine (setIntegral_mono_on (integrableOn_pow_mul_rpow_Ioi_half hm1)
      (integrableOn_Ioi_deriv_of_nonneg' (fun s _ ↦ hasDerivAt_neg_inv_mul_one_add_sq_rpow hq s)
        hderiv_nn (tendsto_neg_inv_mul_one_add_sq_rpow_atTop hq))
      measurableSet_Ioi fun s hs ↦
        pow_sub_one_mul_rpow_le_deriv_majorant hm1 (mem_Ioi.mp hs).le).trans_eq ?_
    rw [integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun s _ ↦ hasDerivAt_neg_inv_mul_one_add_sq_rpow hq s) hderiv_nn
      (tendsto_neg_inv_mul_one_add_sq_rpow_atTop hq), zero_sub, neg_mul, neg_neg]
    have hq_sub : q - 1 = (98 * (m : ℝ) - 3) / 4 := by dsimp only [q]; ring
    rw [hq_sub, one_div_div, show (1 : ℝ) + (1 / 2 : ℝ) ^ 2 = (4 / 5 : ℝ)⁻¹ by norm_num,
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    congr 2; dsimp only [q]; ring
  have halg : (m : ℝ) ^ ((m : ℝ) / 2) * (10 : ℝ) ^ m *
        ((4 / (98 * (m : ℝ) - 3)) * (4 / 5 : ℝ) ^ ((98 * (m : ℝ) - 3) / 4)) =
      ((4 / (98 * (m : ℝ) - 3)) * (4 / 5 : ℝ) ^ (-(3 / 4 : ℝ))) *
        (m : ℝ) ^ ((m : ℝ) / 2) * (10 * (4 / 5 : ℝ) ^ (49 / 2 : ℝ)) ^ m := by
    rw [show (98 * (m : ℝ) - 3) / 4 = -(3 / 4 : ℝ) + (49 / 2 : ℝ) * (m : ℝ) by ring,
      Real.rpow_add (by positivity), Real.rpow_mul (by positivity), Real.rpow_natCast, mul_pow]
    ring
  have hpow_exp : (10 * (4 / 5 : ℝ) ^ (49 / 2 : ℝ)) ^ m < Real.exp (-3 * (m : ℝ)) := by
    have h1 := pow_lt_pow_left₀ ten_mul_four_fifths_rpow_lt_exp_neg_three
      (by positivity) (by omega : m ≠ 0)
    rwa [← Real.exp_nat_mul, show (m : ℝ) * (-3) = -3 * (m : ℝ) by ring] at h1
  have hpos_m : 0 < (m : ℝ) ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos hm_pos _
  have hpos_b : 0 < (10 * (4 / 5 : ℝ) ^ (49 / 2 : ℝ)) ^ m := by positivity
  rw [hcov] at hmono1
  exact ((hmono1.trans (mul_le_mul_of_nonneg_left hmono2 (by positivity))).trans_eq halg).trans_lt
    ((mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (tail_prefactor_lt hm) hpos_m)
      hpos_b).trans (mul_lt_mul_of_pos_left hpow_exp (by positivity)))

end TailBound

/-! ### 3. Initial-interval `[0, 5 * √m]` modulus upper bound and real-part lower bound -/

section InitialInterval

private lemma sub_half_sq_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let ψ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt ψ (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have h1t : 1 + t ≠ 0 := by linarith
    refine ((((hasDerivAt_id' t).const_add 1).log h1t).sub
      ((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv ?_
    field_simp [h1t]; ring
  have hmono : MonotoneOn ψ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by have ht0 : 0 ≤ t := interior_subset ht; rw [(hd t ht0).deriv]; positivity
  have h0 : ψ 0 ≤ ψ u := hmono self_mem_Ici hu hu
  dsimp only [ψ] at h0
  simp only [add_zero, Real.log_one, zero_pow two_ne_zero, zero_div, sub_zero] at h0; linarith

/-- Global lower bound `exp (-τ ^ 2 / 4) ≤ ‖detInvSqrt (τ • A)‖` for any symmetric `A` satisfying
`(A * A).trace = 1` and every `τ : ℝ`. -/
theorem exp_neg_sq_div_four_le_norm_detInvSqrt_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hHS : (A * A).trace = 1) (τ : ℝ) :
    Real.exp (-τ ^ 2 / 4) ≤ ‖detInvSqrt (τ • A)‖ := by
  let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  rw [norm_detInvSqrt_smul_eq_exp_sum_log hH τ]; refine Real.exp_le_exp.mpr ?_
  have hsum : ∑ j : Fin n, Real.log (1 + hH.eigenvalues j ^ 2 * τ ^ 2) ≤ τ ^ 2 := by
    refine (Finset.sum_le_sum (g := fun j ↦ hH.eigenvalues j ^ 2 * τ ^ 2) fun j _ ↦ ?_).trans_eq ?_
    · have hpos : 0 < 1 + hH.eigenvalues j ^ 2 * τ ^ 2 := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    · rw [← Finset.sum_mul, ← trace_pow_eq_sum_eigenvalues_pow_of_isSymm hA 2, sq A, hHS, one_mul]
  linarith

/-- Global fourth-moment upper bound
`‖detInvSqrt (τ • A)‖ ≤ exp (-τ ^ 2 / 4 + (τ ^ 4 / 8) * ∑ λ_j ^ 4)` for any symmetric `A`
satisfying `(A * A).trace = 1` and every `τ : ℝ`. -/
theorem norm_detInvSqrt_smul_le_exp_fourth_moment {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hHS : (A * A).trace = 1) (τ : ℝ) :
    ‖detInvSqrt (τ • A)‖ ≤ Real.exp (-τ ^ 2 / 4 +
      (τ ^ 4 / 8) * ∑ j : Fin n, (isHermitian_iff_isSymm.mpr hA).eigenvalues j ^ 4) := by
  let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  rw [norm_detInvSqrt_smul_eq_exp_sum_log hH τ]; refine Real.exp_le_exp.mpr ?_
  have hsum : τ ^ 2 - (τ ^ 4 / 2) * ∑ j : Fin n, hH.eigenvalues j ^ 4 ≤
      ∑ j : Fin n, Real.log (1 + hH.eigenvalues j ^ 2 * τ ^ 2) := by
    have heq : τ ^ 2 - (τ ^ 4 / 2) * ∑ j : Fin n, hH.eigenvalues j ^ 4 =
        ∑ j : Fin n, (hH.eigenvalues j ^ 2 * τ ^ 2 - (hH.eigenvalues j ^ 2 * τ ^ 2) ^ 2 / 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← trace_pow_eq_sum_eigenvalues_pow_of_isSymm hA 2, sq A, hHS, one_mul, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact heq.trans_le (Finset.sum_le_sum fun _ _ ↦ sub_half_sq_le_log_one_add (by positivity))
  linarith

/-- Initial-interval upper bound on `(0, 5 * √m]` for any `m : ℕ` and symmetric `A` with
`(A * A).trace = 1`. -/
theorem integral_Ioc_pow_mul_norm_detInvSqrt_le {m n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hHS : (A * A).trace = 1) :
    ∫ τ in Ioc (0 : ℝ) (5 * Real.sqrt (m : ℝ)), τ ^ (m - 1) * ‖detInvSqrt (τ • A)‖ ≤
      Real.exp ((625 * (m : ℝ) ^ 2 / 8) *
          ∑ j : Fin n, (isHermitian_iff_isSymm.mpr hA).eigenvalues j ^ 4) *
        ∫ τ in Ioc (0 : ℝ) (5 * Real.sqrt (m : ℝ)), τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4) := by
  let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  set C : ℝ := Real.exp ((625 * (m : ℝ) ^ 2 / 8) * ∑ j : Fin n, hH.eigenvalues j ^ 4)
  have hcontL : Continuous fun τ : ℝ ↦ τ ^ (m - 1) * ‖detInvSqrt (τ • A)‖ :=
    (continuous_pow (m - 1)).mul (continuous_norm.comp (continuous_detInvSqrt_smul hA))
  have hcontR : Continuous fun τ : ℝ ↦ C * (τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4)) := by fun_prop
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hcontL.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hcontR.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun τ hτ ↦ ?_
  rcases mem_Ioc.mp hτ with ⟨hτ0, hτ1⟩
  have hτ4 : τ ^ 4 ≤ 625 * (m : ℝ) ^ 2 := (pow_le_pow_left₀ hτ0.le hτ1 4).trans_eq <| by
    rw [show (5 * Real.sqrt (m : ℝ)) ^ 4 = 625 * ((Real.sqrt (m : ℝ)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Nat.cast_nonneg m)]
  have hsum4_nn : 0 ≤ ∑ j : Fin n, hH.eigenvalues j ^ 4 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hexp : ‖detInvSqrt (τ • A)‖ ≤ C * Real.exp (-τ ^ 2 / 4) := by
    refine (norm_detInvSqrt_smul_le_exp_fourth_moment hA hHS τ).trans ?_
    dsimp only [C]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hmul : (τ ^ 4 / 8) * ∑ j : Fin n, hH.eigenvalues j ^ 4 ≤
        (625 * (m : ℝ) ^ 2 / 8) * ∑ j : Fin n, hH.eigenvalues j ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith) hsum4_nn
    linarith
  exact (mul_le_mul_of_nonneg_left hexp (pow_nonneg hτ0.le _)).trans_eq (by ring)

private lemma one_sub_I_mul_cpow_neg_half_mul_cexp (x : ℝ) :
    ((1 : ℂ) - Complex.I * (x : ℂ)) ^ (-(1 / 2 : ℂ)) * Complex.exp (-Complex.I * (x : ℂ) / 2) =
      Complex.exp (((-(1 / 4 : ℝ) * Real.log (1 + x ^ 2) : ℝ) : ℂ) +
        (((Real.arctan x - x) / 2 : ℝ) : ℂ) * Complex.I) := by
  set z : ℂ := (1 : ℂ) - Complex.I * (x : ℂ)
  have hre : 0 < z.re := by simp [z]
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hre
  have hnorm : ‖z‖ = (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
    have hz_eq : z = ⟨1, -x⟩ := by apply Complex.ext <;> simp [z]
    rw [hz_eq, Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_rpow]; ring_nf
  have harg : z.arg = -Real.arctan x := by
    rw [← Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl hre))
        (Complex.arg_lt_pi_div_two_iff.mpr (.inl hre)), Complex.tan_arg]
    simp [z, Real.arctan_neg]
  have hlog : Complex.log z =
      (((1 / 2 : ℝ) * Real.log (1 + x ^ 2) : ℝ) : ℂ) - (Real.arctan x : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re, hnorm, Real.log_rpow (by positivity : 0 < 1 + x ^ 2)]
    · simp [Complex.log_im, harg]
  rw [Complex.cpow_def_of_ne_zero hz_ne, hlog, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma re_detInvSqrt_smul_mul_cexp_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (τ : ℝ) :
    (detInvSqrt (τ • A) * Complex.exp (-Complex.I * (τ : ℂ) * (A.trace : ℂ) / 2)).re =
      ‖detInvSqrt (τ • A)‖ * Real.cos
        (∑ j : Fin n, (Real.arctan (τ * hA.eigenvalues j) - τ * hA.eigenvalues j) / 2) := by
  have htrA : A.trace = ∑ j : Fin n, hA.eigenvalues j := by simpa using hA.trace_eq_sum_eigenvalues
  have htr : -Complex.I * (τ : ℂ) * (A.trace : ℂ) / 2 =
      ∑ j : Fin n, (-Complex.I * ((τ * hA.eigenvalues j : ℝ) : ℂ) / 2) := by
    rw [htrA]; push_cast; rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hprod : detInvSqrt (τ • A) * Complex.exp (-Complex.I * (τ : ℂ) * (A.trace : ℂ) / 2) =
      ∏ j : Fin n, (((1 : ℂ) - Complex.I * ((τ * hA.eigenvalues j : ℝ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (-Complex.I * ((τ * hA.eigenvalues j : ℝ) : ℂ) / 2)) := by
    rw [detInvSqrt_smul_of_isHermitian hA τ, htr, Complex.exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [one_sub_I_mul_cpow_neg_half_mul_cexp, ← Complex.exp_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul] at hprod
  have hsum1 : (∑ j : Fin n, ((-(1 / 4 : ℝ) * Real.log (1 + (τ * hA.eigenvalues j) ^ 2) : ℝ) : ℂ)) =
      ((-(1 / 4 : ℝ) * ∑ j : Fin n, Real.log (1 + hA.eigenvalues j ^ 2 * τ ^ 2) : ℝ) : ℂ) := by
    push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  have hsum2 : (∑ j : Fin n,
      (((Real.arctan (τ * hA.eigenvalues j) - τ * hA.eigenvalues j) / 2 : ℝ) : ℂ)) =
      ((∑ j : Fin n, (Real.arctan (τ * hA.eigenvalues j) - τ * hA.eigenvalues j) / 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hsum1, hsum2, Complex.exp_add, ← Complex.ofReal_exp] at hprod
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, norm_detInvSqrt_smul_eq_exp_sum_log hA τ]

private lemma abs_arctan_sub_div_two_add_cube_div_six_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |(Real.arctan x - x) / 2 + x ^ 3 / 6| ≤ x ^ 4 / 20 := by
  let φ : ℝ → ℝ := fun u ↦ (Real.arctan u - u) / 2 + u ^ 3 / 6
  let ψ : ℝ → ℝ := fun u ↦ u ^ 5 / 10 - φ u
  have hdφ : ∀ u : ℝ, HasDerivAt φ (u ^ 4 / (2 * (1 + u ^ 2))) u := fun u ↦ by
    refine ((((Real.hasDerivAt_arctan u).sub (hasDerivAt_id' u)).div_const 2).add
      ((hasDerivAt_pow 3 u).div_const 6)).congr_deriv ?_
    have h1u : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp [h1u]; ring
  have hdψ : ∀ u : ℝ, HasDerivAt ψ (u ^ 6 / (2 * (1 + u ^ 2))) u := fun u ↦ by
    refine (((hasDerivAt_pow 5 u).div_const 10).sub (hdφ u)).congr_deriv ?_
    have h1u : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp [h1u]; ring
  have hmonoφ : Monotone φ := monotone_of_deriv_nonneg (fun u ↦ (hdφ u).differentiableAt)
    fun u ↦ by rw [(hdφ u).deriv]; positivity
  have hmonoψ : Monotone ψ := monotone_of_deriv_nonneg (fun u ↦ (hdψ u).differentiableAt)
    fun u ↦ by rw [(hdψ u).deriv]; positivity
  have hnn : ∀ u : ℝ, 0 ≤ u → |φ u| ≤ u ^ 5 / 10 := fun u hu ↦ by
    have hge : 0 ≤ φ u := by simpa [φ] using hmonoφ hu
    have hle : 0 ≤ ψ u := by simpa [ψ, φ] using hmonoψ hu
    rw [abs_of_nonneg hge]; dsimp only [ψ] at hle; linarith
  have habs5 : |φ x| ≤ |x| ^ 5 / 10 := by
    rcases le_total 0 x with hx0 | hx0
    · simpa only [abs_of_nonneg hx0] using hnn x hx0
    · have hb := hnn (-x) (neg_nonneg.mpr hx0)
      have hodd : φ (-x) = -φ x := by dsimp only [φ]; rw [Real.arctan_neg]; ring
      rwa [hodd, abs_neg, ← abs_of_nonpos hx0] at hb
  have h4 : |x| ^ 4 = x ^ 4 := by rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring
  refine habs5.trans ?_
  rw [pow_succ', h4, show |x| * x ^ 4 / 10 = |x| * (x ^ 4 / 10) by ring]
  exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans_eq (by ring)

/-- Pointwise real-part lower bound `(1 / 2) * exp (-τ ^ 2 / 4) ≤
(detInvSqrt (τ • A) * exp (-I * τ * A.trace / 2)).re` for `τ ∈ [0, 5 * √m]`, `1 ≤ m`, and any
symmetric `A` satisfying `(A * A).trace = 1`, `‖A‖ ≤ 1 / (10 * √m)`,
`|∑ j, λ_j ^ 3| ≤ 1 / (25 * m ^ (3 / 2))`, and `∑ j, λ_j ^ 4 ≤ 1 / (625 * m ^ 2)`. -/
theorem half_mul_exp_le_re_detInvSqrt_smul_mul_cexp {m n : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hHS : (A * A).trace = 1)
    (hOp : ‖A‖ ≤ 1 / (10 * Real.sqrt (m : ℝ)))
    (h3 : |∑ j : Fin n, (isHermitian_iff_isSymm.mpr hA).eigenvalues j ^ 3| ≤
      1 / (25 * (m : ℝ) ^ (3 / 2 : ℝ)))
    (h4 : ∑ j : Fin n, (isHermitian_iff_isSymm.mpr hA).eigenvalues j ^ 4 ≤
      1 / (625 * (m : ℝ) ^ 2))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 5 * Real.sqrt (m : ℝ)) :
    (1 / 2 : ℝ) * Real.exp (-τ ^ 2 / 4) ≤
      (detInvSqrt (τ • A) * Complex.exp (-Complex.I * (τ : ℂ) * (A.trace : ℂ) / 2)).re := by
  let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  rw [re_detInvSqrt_smul_mul_cexp_eq hH τ]
  set g : ℝ := ∑ j : Fin n, (Real.arctan (τ * hH.eigenvalues j) - τ * hH.eigenvalues j) / 2
  let φ : ℝ → ℝ := fun u ↦ (Real.arctan u - u) / 2 + u ^ 3 / 6
  have hg_split : g = -(τ ^ 3 / 6) * (∑ j : Fin n, hH.eigenvalues j ^ 3) +
      ∑ j : Fin n, φ (τ * hH.eigenvalues j) := by
    dsimp only [g, φ]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hx_half : ∀ j : Fin n, |τ * hH.eigenvalues j| ≤ 1 / 2 := fun j ↦ by
    rw [abs_mul, abs_of_nonneg hτ0]
    refine (mul_le_mul hτ1 ((abs_eigenvalues_le_opNorm_of_isHermitian hH j).trans hOp)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp [hsqrt_pos.ne']; ring
  have hφ_sum : |∑ j : Fin n, φ (τ * hH.eigenvalues j)| ≤
      (τ ^ 4 / 20) * ∑ j : Fin n, hH.eigenvalues j ^ 4 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ abs_arctan_sub_div_two_add_cube_div_six_le (hx_half j)).trans_eq
        ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hτ3 : τ ^ 3 ≤ 125 * (m : ℝ) ^ (3 / 2 : ℝ) := (pow_le_pow_left₀ hτ0 hτ1 3).trans_eq <| by
    rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((m : ℝ) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul hm_pos.le]; norm_num
  have hτ4 : τ ^ 4 ≤ 625 * (m : ℝ) ^ 2 := (pow_le_pow_left₀ hτ0 hτ1 4).trans_eq <| by
    rw [show (5 * Real.sqrt (m : ℝ)) ^ 4 = 625 * ((Real.sqrt (m : ℝ)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hm_pos.le]
  have hm32_pos : 0 < (m : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hterm1 : |-(τ ^ 3 / 6) * ∑ j : Fin n, hH.eigenvalues j ^ 3| ≤ 5 / 6 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ τ ^ 3 / 6)]
    have hle : (τ ^ 3 / 6) * |∑ j : Fin n, hH.eigenvalues j ^ 3| ≤
        (125 * (m : ℝ) ^ (3 / 2 : ℝ) / 6) * (1 / (25 * (m : ℝ) ^ (3 / 2 : ℝ))) :=
      mul_le_mul (by linarith) h3 (abs_nonneg _) (by positivity)
    exact hle.trans_eq (by field_simp [hm32_pos.ne']; ring)
  have hterm2 : (τ ^ 4 / 20) * ∑ j : Fin n, hH.eigenvalues j ^ 4 ≤ 1 / 20 := by
    have hsum4_nn : 0 ≤ ∑ j : Fin n, hH.eigenvalues j ^ 4 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hle : (τ ^ 4 / 20) * ∑ j : Fin n, hH.eigenvalues j ^ 4 ≤
        (625 * (m : ℝ) ^ 2 / 20) * (1 / (625 * (m : ℝ) ^ 2)) :=
      mul_le_mul (by linarith) h4 hsum4_nn (by positivity)
    exact hle.trans_eq (by field_simp [hm_pos.ne'])
  have hg_abs : |g| ≤ Real.pi / 3 := by
    have htri := hg_split ▸ abs_add_le (-(τ ^ 3 / 6) * ∑ j : Fin n, hH.eigenvalues j ^ 3)
      (∑ j : Fin n, φ (τ * hH.eigenvalues j))
    linarith [Real.pi_gt_three]
  have hcos_abs : Real.cos |g| = Real.cos g := by
    rcases abs_cases g with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hcos_ge : 1 / 2 ≤ Real.cos g := by
    rw [← hcos_abs, ← Real.cos_pi_div_three]
    exact Real.antitoneOn_cos ⟨abs_nonneg g, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hg_abs
  rw [mul_comm]
  exact mul_le_mul (exp_neg_sq_div_four_le_norm_detInvSqrt_smul hA hHS τ) hcos_ge
    (by norm_num) (norm_nonneg _)

/-- Initial-interval real-part lower bound on `(0, 5 * √m]` for `1 ≤ m` and any symmetric `A`
satisfying `(A * A).trace = 1`, `‖A‖ ≤ 1 / (10 * √m)`, `|∑ j, λ_j ^ 3| ≤ 1 / (25 * m ^ (3 / 2))`,
and `∑ j, λ_j ^ 4 ≤ 1 / (625 * m ^ 2)`. -/
theorem half_mul_integral_Ioc_le_re_integral_detInvSqrt {m n : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hHS : (A * A).trace = 1)
    (hOp : ‖A‖ ≤ 1 / (10 * Real.sqrt (m : ℝ)))
    (h3 : |∑ j : Fin n, (isHermitian_iff_isSymm.mpr hA).eigenvalues j ^ 3| ≤
      1 / (25 * (m : ℝ) ^ (3 / 2 : ℝ)))
    (h4 : ∑ j : Fin n, (isHermitian_iff_isSymm.mpr hA).eigenvalues j ^ 4 ≤
      1 / (625 * (m : ℝ) ^ 2)) :
    (1 / 2 : ℝ) *
        (∫ τ in Ioc (0 : ℝ) (5 * Real.sqrt (m : ℝ)), τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4)) ≤
      (∫ τ in Ioc (0 : ℝ) (5 * Real.sqrt (m : ℝ)),
        ((τ : ℂ) ^ (m - 1)) * detInvSqrt (τ • A) *
          Complex.exp (-Complex.I * (τ : ℂ) * (A.trace : ℂ) / 2)).re := by
  let F : ℝ → ℂ := fun τ ↦ ((τ : ℂ) ^ (m - 1)) * detInvSqrt (τ • A) *
    Complex.exp (-Complex.I * (τ : ℂ) * (A.trace : ℂ) / 2)
  have hF_int : IntegrableOn F (Ioc (0 : ℝ) (5 * Real.sqrt (m : ℝ))) volume :=
    (integrableOn_pow_mul_detInvSqrt_mul_cexp_Ioi_zero hm hA hHS hOp).mono_set Ioc_subset_Ioi_self
  change (1 / 2 : ℝ) * _ ≤ RCLike.re (∫ τ in Ioc (0 : ℝ) (5 * Real.sqrt (m : ℝ)), F τ)
  rw [← integral_re hF_int, ← integral_const_mul]
  have hcontL : Continuous fun τ : ℝ ↦ (1 / 2 : ℝ) * (τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4)) := by
    fun_prop
  refine setIntegral_mono_on (hcontL.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    hF_int.re measurableSet_Ioc fun τ hτ ↦ ?_
  rcases mem_Ioc.mp hτ with ⟨hτ0, hτ1⟩
  have hF_re : RCLike.re (F τ) = τ ^ (m - 1) *
      (detInvSqrt (τ • A) * Complex.exp (-Complex.I * (τ : ℂ) * (A.trace : ℂ) / 2)).re := by
    simp only [F, RCLike.re_eq_complex_re, mul_assoc, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hF_re, show (1 / 2 : ℝ) * (τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4)) =
    τ ^ (m - 1) * ((1 / 2 : ℝ) * Real.exp (-τ ^ 2 / 4)) by ring]
  exact mul_le_mul_of_nonneg_left
    (half_mul_exp_le_re_detInvSqrt_smul_mul_cexp hm hA hHS hOp h3 h4 hτ0.le hτ1)
    (pow_nonneg hτ0.le _)

end InitialInterval

end Papers.arxiv_2106_08119
