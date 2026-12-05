module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyi Zhang, Efstathios Paparoditis,
   Dimitris N. Politis, "Simultaneous statistical inference for second order parameters of time
   series under weak conditions", arXiv:2110.14067, https://arxiv.org/abs/2110.14067, DOI:
   https://doi.org/10.1214/24-aos2439. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14067.MediumRangeDependence
public import PaperLib.Statistics.TimeSeries.ARMAFilter
public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Complex.ParameterSeries
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# Causal Autoregressive Recognition, Weak-Stationarity Stability, and White-Noise Examples

Formalizes causal finite-order autoregressive recognition under $(m, \alpha)$-short range
dependence (fixed order $p$ and bounded order $p_T = O(1)$), weak-stationarity stability of causal
linear filters, and Gaussian white-noise innovation examples with AR(1) autocovariances.

## Main declarations

- `arCharPoly`, `causalLinearFunctional`, `exists_exp_decay_armaTransferCoeff_arCharPoly`,
  `exists_exp_decay_armaTransferCoeff_arCharPoly_of_bdd`, `isWeaklyStationary_causalLinearProcess`,
  `isShortRangeDependentScalar_causalLinearFunctional`, `isShortRangeDependent_causalAR`,
  `isShortRangeDependent_causalAR_of_bddOrder`, `isShortRangeDependent_causalAR_whiteNoise`.
- `example1LinearNoise`, `example1NonlinearNoise`, `example1NonstationaryNoise`,
  `isWhiteNoise_example1LinearNoise`, `isWhiteNoise_example1NonlinearNoise`,
  `integral_sq_mul_sq_example1NonlinearNoise`, `isWhiteNoise_example1NonstationaryNoise`,
  `integral_pow_four_example1NonstationaryNoise_zero`,
  `integral_pow_four_example1NonstationaryNoise_one`, `integral_ar1_eq_zero`, `integral_ar1_mul_eq`,
  `isShortRangeDependentScalar_stdGaussian_witness`, `not_isMediumRangeDependent_const_one`
  (all in `namespace Papers.arxiv_2110_14067`).

## Source correspondence

Corresponds to `Arxiv.tex`: Lemma 2(ii) (`\label{lemma.recognize}`,
`Arxiv.tex:314-319`, `1314-1333`), Example 1 (`Arxiv.tex:135-156`), and Section 5 (`947-955`).
-/

public section

namespace Papers.arxiv_2110_14067

open Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

section CausalARRecognition

/-- Autoregressive characteristic polynomial $P_a(X) = 1 - \sum_{j = 0}^{p - 1} a_j X^{j + 1}$. -/
noncomputable def arCharPoly {p : ℕ} (a : Fin p → ℝ) : Polynomial ℝ :=
  1 - ∑ j : Fin p, Polynomial.C (a j) * Polynomial.X ^ (j.1 + 1)
lemma arCharPoly_def {p : ℕ} (a : Fin p → ℝ) :
    arCharPoly a = 1 - ∑ j : Fin p, Polynomial.C (a j) * Polynomial.X ^ (j.1 + 1) := by rfl

/-- Constant term $(P_a)_0 = 1$ of `arCharPoly a`. -/
theorem arCharPoly_coeff_zero {p : ℕ} (a : Fin p → ℝ) : (arCharPoly a).coeff 0 = 1 := by
  simp [arCharPoly_def, Polynomial.coeff_X_pow]

/-- Higher coefficients $(P_a)_{k + 1}$ of `arCharPoly a`. -/
theorem arCharPoly_coeff_succ {p : ℕ} (a : Fin p → ℝ) (k : ℕ) :
    (arCharPoly a).coeff (k + 1) = if h : k < p then -a ⟨k, h⟩ else 0 := by
  rw [arCharPoly_def, Polynomial.coeff_sub, Polynomial.coeff_one,
    ite_eq_right (Nat.succ_ne_zero k), zero_sub, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k < p
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]; · simp
    · intro j _ hj; rw [ite_eq_right fun h ↦ hj (Fin.ext (Nat.succ.inj h.symm)), mul_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · rw [dite_eq_right hk, neg_eq_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right (by have := j.isLt; omega), mul_zero]

private lemma abs_armaTransferCoeff_arCharPoly_le_of_closedBall {p : ℕ} (a : Fin p → ℝ) {R c₀ : ℝ}
    (hR1 : 1 < R) (hc₀ : 0 < c₀) (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      c₀ ≤ ‖1 - ∑ j : Fin p, (a j : ℂ) * z ^ (j.1 + 1)‖) (n : ℕ) :
    |armaTransferCoeff (arCharPoly a) 1 n| ≤ c₀⁻¹ * R ^ (-(n : ℤ)) := by
  let Pℂ : ℂ → ℂ := fun z ↦ 1 - ∑ j : Fin p, (a j : ℂ) * z ^ (j.1 + 1)
  have hR_pos : 0 < R := by linarith
  have hR_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) R, Pℂ z ≠ 0 := fun z hz h0 ↦ by
    have := hbound z hz; dsimp only [Pℂ] at h0; rw [h0, norm_zero] at this; linarith
  let Rnn : ℝ≥0 := ⟨R, hR_pos.le⟩
  have hfps := DifferentiableOn.hasFPowerSeriesOnBall (c := 0) (R := Rnn) (fun z hz ↦
    ((differentiable_const (1 : ℂ)).sub (Differentiable.fun_sum fun j _ ↦
      (differentiable_const _).mul (differentiable_pow _))).differentiableAt.inv
      (hR_ne z hz) |>.differentiableWithinAt) (NNReal.coe_pos.mp hR_pos)
  let c : ℕ → ℂ := fun k ↦ cauchyPowerSeries (fun z ↦ (Pℂ z)⁻¹) 0 Rnn k (fun _ ↦ 1)
  have hsum_c : ∀ z : ℂ, ‖z‖ < R → HasSum (fun k : ℕ ↦ c k * z ^ k) (Pℂ z)⁻¹ := fun z hz ↦ by
    have hs := hfps.hasSum (by
      rwa [Metric.mem_eball, edist_zero_right, eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm])
    simp only [zero_add] at hs; refine hs.congr_fun fun k ↦ ?_
    change _ = cauchyPowerSeries (fun z ↦ (Pℂ z)⁻¹) 0 Rnn k (fun _ ↦ z)
    rw [show (fun _ : Fin k ↦ z) = fun _ ↦ z • (1 : ℂ) by simp,
      ContinuousMultilinearMap.map_smul_univ]; simp [c, mul_comm]
  have hprod_id : ∀ z : ℂ, ‖z‖ < R → HasSum (fun m : ℕ ↦ (∑ k ∈ Finset.range (m + 1),
      ((arCharPoly a).coeff k : ℂ) * c (m - k)) * z ^ m) 1 := fun z hz ↦ by
    have hterm (j : Fin p) : HasSum (fun m : ℕ ↦
        if j.1 + 1 ≤ m then ((a j : ℂ) * c (m - (j.1 + 1))) * z ^ m else 0)
        ((a j : ℂ) * z ^ (j.1 + 1) * (Pℂ z)⁻¹) := by
      rw [← hasSum_nat_add_iff' (j.1 + 1), Finset.sum_eq_zero fun m hm ↦
        ite_eq_right (by rw [Finset.mem_range] at hm; omega), sub_zero]
      exact ((hsum_c z hz).mul_left ((a j : ℂ) * z ^ (j.1 + 1))).congr_fun fun m ↦ by
        rw [ite_eq_left (by omega : j.1 + 1 ≤ m + (j.1 + 1)), Nat.add_sub_cancel, pow_add]; ring
    have hsub := (hsum_c z hz).sub (hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j)
    rw [show (Pℂ z)⁻¹ - ∑ j : Fin p, (a j : ℂ) * z ^ (j.1 + 1) * (Pℂ z)⁻¹ = 1 by
      rw [← Finset.sum_mul, show (Pℂ z)⁻¹ - (∑ j : Fin p, (a j : ℂ) * z ^ (j.1 + 1)) * (Pℂ z)⁻¹ =
        Pℂ z * (Pℂ z)⁻¹ by dsimp only [Pℂ]; ring]
      exact mul_inv_cancel₀ (hR_ne z (by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.le))
    ] at hsub
    refine hsub.congr_fun fun m ↦ ?_
    rw [Finset.sum_range_succ', arCharPoly_coeff_zero, Complex.ofReal_one, one_mul, Nat.sub_zero,
      add_comm, add_mul, Finset.sum_mul]; simp_rw [arCharPoly_coeff_succ]
    let F : ℕ → ℂ := fun x ↦
      if h : x < p ∧ x + 1 ≤ m then -(a ⟨x, h.1⟩ : ℂ) * c (m - (x + 1)) * z ^ m else 0
    have hF (N : ℕ) (hN : min p m ≤ N) :
        ∑ x ∈ Finset.range N, F x = ∑ x ∈ Finset.range (min p m), F x :=
      (Finset.sum_subset (Finset.range_mono hN) fun x _ hnot ↦
        dite_eq_right (by rw [Finset.mem_range] at hnot; omega)).symm
    have hL : -∑ j : Fin p, (if j.1 + 1 ≤ m then (a j : ℂ) * c (m - (j.1 + 1)) * z ^ m else 0) =
        ∑ x ∈ Finset.range p, F x := by
      rw [← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hjn : j.1 + 1 ≤ m
      · rw [ite_eq_left hjn, show F j.1 = _ from dite_eq_left ⟨j.isLt, hjn⟩]; ring
      · rw [ite_eq_right hjn, neg_zero, show F j.1 = 0 from dite_eq_right fun h ↦ hjn h.2]
    have hR : ∑ x ∈ Finset.range m, ((if h : x < p then -a ⟨x, h⟩ else 0 : ℝ) : ℂ) *
        c (m - (x + 1)) * z ^ m = ∑ x ∈ Finset.range m, F x :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [Finset.mem_range] at hx; by_cases hxp : x < p
        · rw [dite_eq_left hxp, show F x = _ from dite_eq_left ⟨hxp, by omega⟩, Complex.ofReal_neg]
        · rw [dite_eq_right hxp, Complex.ofReal_zero, zero_mul, zero_mul,
            show F x = 0 from dite_eq_right fun h ↦ hxp h.1]
    rw [hR, hF m (min_le_right p m), ← hF p (min_le_left p m), ← hL, sub_eq_add_neg]
  have hc_conv : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1),
      ((arCharPoly a).coeff k : ℂ) * c (m - k) = if m = 0 then 1 else 0 := by
    let u₁ (m : ℕ) : ℂ := ∑ k ∈ Finset.range (m + 1), ((arCharPoly a).coeff k : ℂ) * c (m - k)
    let u₂ (m : ℕ) : ℂ := if m = 0 then 1 else 0
    have hp₁ : HasFPowerSeriesAt (fun _ : ℂ ↦ (1 : ℂ)) (FormalMultilinearSeries.ofScalars ℂ u₁) 0 :=
      hasFPowerSeriesAt_iff.mpr (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hR_pos)
        fun z hz ↦ by
          simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm, u₁] using
            hprod_id z (by simpa [Metric.mem_ball, dist_zero_right] using hz))
    have hp₂ : HasFPowerSeriesAt (fun _ : ℂ ↦ (1 : ℂ)) (FormalMultilinearSeries.ofScalars ℂ u₂) 0 :=
      hasFPowerSeriesAt_iff.mpr (Eventually.of_forall fun z ↦
        (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun m ↦ by split_ifs with hm <;> simp [u₂, hm])
    intro m; simpa only [FormalMultilinearSeries.coeff_ofScalars, u₁, u₂] using
      congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff m)
        (hp₁.eq_formalMultilinearSeries hp₂)
  have hc_eq : ∀ m : ℕ, c m = (armaTransferCoeff (arCharPoly a) 1 m : ℂ) := fun m ↦ by
    induction m using Nat.strong_induction_on with | ind m ih =>
    have h1 := hc_conv m
    have h2ℂ : ∑ k ∈ Finset.range (m + 1), ((arCharPoly a).coeff k : ℂ) *
        (armaTransferCoeff (arCharPoly a) 1 (m - k) : ℂ) = if m = 0 then (1 : ℂ) else 0 := by
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Polynomial.coeff_one,
        apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using
        congrArg (fun x : ℝ ↦ (x : ℂ)) (sum_coeff_mul_armaTransferCoeff
          (by rw [arCharPoly_coeff_zero]; exact one_ne_zero : (arCharPoly a).coeff 0 ≠ 0) 1 m)
    rw [Finset.sum_range_succ', arCharPoly_coeff_zero, Complex.ofReal_one, one_mul,
      Nat.sub_zero] at h1 h2ℂ
    rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [ih (m - (k + 1)) (by rw [Finset.mem_range] at hk; omega)]] at h1
    exact add_left_cancel (h1.trans h2ℂ.symm)
  have hcb := TauCeti.norm_cauchyPowerSeries_apply_le_of_bound (f := fun z ↦ (Pℂ z)⁻¹)
    (c := 0) (w := 1) (R := Rnn) (r := 1) (M := c₀⁻¹) hR_pos (fun z hz ↦ by
      rw [norm_inv]; exact inv_anti₀ hc₀ (hbound z (Metric.sphere_subset_closedBall hz)))
    (by simp) n
  simp only [sub_zero, one_div, inv_pow] at hcb
  rw [show |armaTransferCoeff (arCharPoly a) 1 n| = ‖c n‖ by
    rw [hc_eq n, Complex.norm_real, Real.norm_eq_abs], zpow_neg, zpow_natCast]; exact hcb

private lemma pow_sub_one_le_mul_two_pow {x R : ℝ} (hx1 : 1 ≤ x) (hxR : x ≤ R) (hR2 : R ≤ 2) :
    ∀ k : ℕ, x ^ k - 1 ≤ (k : ℝ) * (2 : ℝ) ^ k * (R - 1)
  | 0 => by simp
  | k + 1 => by
    have hk0 : 0 ≤ x ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ hx1)
    have hR1 : 0 ≤ R - 1 := by linarith
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have ih := pow_sub_one_le_mul_two_pow hx1 hxR hR2 k
    calc x ^ (k + 1) - 1 = x * (x ^ k - 1) + (x - 1) := by rw [pow_succ']; ring
      _ ≤ 2 * ((k : ℝ) * (2 : ℝ) ^ k * (R - 1)) + (R - 1) := by nlinarith
      _ = ((k : ℝ) * (2 : ℝ) ^ (k + 1) + 1) * (R - 1) := by rw [pow_succ']; ring
      _ ≤ (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1)) * (R - 1) := by push_cast; nlinarith

/-- **Uniform exponential decay of causal AR($p_T$) transfer coefficients for $p_T = O(1)$.** -/
theorem exists_exp_decay_armaTransferCoeff_arCharPoly_of_bdd {p : ℕ → ℕ}
    (hp : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp) (a : ∀ T, Fin (p T) → ℝ)
    (ha : ∃ Ca ≥ 0, ∀ᶠ T in atTop, ∀ j : Fin (p T), |a T j| ≤ Ca)
    (hroot : ∃ c₀ > 0, ∀ᶠ T in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 →
      c₀ ≤ ‖1 - ∑ j : Fin (p T), (a T j : ℂ) * z ^ (j.1 + 1)‖) :
    ∃ C ≥ 0, ∃ r > (1 : ℝ), ∀ᶠ T in atTop, ∀ n : ℕ,
      |armaTransferCoeff (arCharPoly (a T)) 1 n| ≤ C * r ^ (-(n : ℤ)) := by
  obtain ⟨Cp, hCp, hp_ev⟩ := hp; obtain ⟨Ca, hCa, ha_ev⟩ := ha; obtain ⟨c₀, hc₀, hroot_ev⟩ := hroot
  set P₀ : ℕ := Nat.ceil Cp; set L : ℝ := Ca * (P₀ : ℝ) * ((P₀ : ℝ) * (2 : ℝ) ^ P₀) + 1
  have hL_pos : 0 < L := by positivity
  set R : ℝ := min 2 (1 + c₀ / (2 * L))
  have hR1 : 1 < R := lt_min one_lt_two (by linarith [div_pos hc₀ (by positivity : 0 < 2 * L)])
  have hRL : L * (R - 1) ≤ c₀ / 2 := (mul_le_mul_of_nonneg_left
    (by linarith [min_le_right 2 (1 + c₀ / (2 * L))] : R - 1 ≤ c₀ / (2 * L)) hL_pos.le).trans_eq
    (by field_simp [hL_pos.ne'])
  refine ⟨(c₀ / 2)⁻¹, by positivity, R, hR1, ?_⟩
  filter_upwards [hp_ev, ha_ev, hroot_ev] with T hpT haT hunit n
  have hpP₀ : p T ≤ P₀ := by exact_mod_cast hpT.trans (Nat.le_ceil Cp)
  refine abs_armaTransferCoeff_arCharPoly_le_of_closedBall (a T) hR1 (half_pos hc₀)
    (fun z hz ↦ ?_) n
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  by_cases hz1 : ‖z‖ ≤ 1
  · linarith [hunit z hz1]
  · push Not at hz1; have hzn_pos : 0 < ‖z‖ := zero_lt_one.trans hz1
    let z₀ : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
    have hz₀_norm : ‖z₀‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hzn_pos.ne']
    have hz_eq : z = (‖z‖ : ℂ) * z₀ := by
      dsimp only [z₀]; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hzn_pos.ne',
        Complex.ofReal_one, one_mul]
    have hsub_eq : (1 - ∑ j : Fin (p T), (a T j : ℂ) * z₀ ^ (j.1 + 1)) -
        (1 - ∑ j : Fin (p T), (a T j : ℂ) * z ^ (j.1 + 1)) =
        ∑ j : Fin (p T), (a T j : ℂ) * (z ^ (j.1 + 1) - z₀ ^ (j.1 + 1)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    have hdiff_le : ‖(1 - ∑ j : Fin (p T), (a T j : ℂ) * z₀ ^ (j.1 + 1)) -
        (1 - ∑ j : Fin (p T), (a T j : ℂ) * z ^ (j.1 + 1))‖ ≤ c₀ / 2 := by
      rw [hsub_eq]; refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j : Fin (p T), ‖(a T j : ℂ) * (z ^ (j.1 + 1) - z₀ ^ (j.1 + 1))‖ ≤
          Ca * ((P₀ : ℝ) * (2 : ℝ) ^ P₀ * (R - 1)) := fun j ↦ by
        have hkP : j.1 + 1 ≤ P₀ := by have := j.isLt; omega
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖z ^ (j.1 + 1) - z₀ ^ (j.1 + 1)‖ =
          ‖z‖ ^ (j.1 + 1) - 1 by
            conv_lhs => rw [hz_eq, mul_pow, show (‖z‖ : ℂ) ^ (j.1 + 1) * z₀ ^ (j.1 + 1) -
              z₀ ^ (j.1 + 1) = (((‖z‖ ^ (j.1 + 1) - 1 : ℝ) : ℂ)) * z₀ ^ (j.1 + 1) by
              push_cast; ring]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz₀_norm, one_pow,
              mul_one, abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ hz1.le))]]
        have h1 := pow_sub_one_le_mul_two_pow hz1.le hz (min_le_left _ _) (j.1 + 1)
        have h2 : ((j.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j.1 + 1) ≤ (P₀ : ℝ) * (2 : ℝ) ^ P₀ :=
          mul_le_mul (by exact_mod_cast hkP) (pow_le_pow_right₀ one_le_two hkP)
            (by positivity) (by positivity)
        exact mul_le_mul (haT j) (h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith)))
          (sub_nonneg.mpr (one_le_pow₀ hz1.le)) hCa
      refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hpP₀)
        (mul_nonneg hCa (mul_nonneg (by positivity) (by linarith)))).trans
        ((by dsimp only [L]; nlinarith :
          (P₀ : ℝ) * (Ca * ((P₀ : ℝ) * (2 : ℝ) ^ P₀ * (R - 1))) ≤ L * (R - 1)).trans hRL)
    linarith [hunit z₀ hz₀_norm.le, norm_le_norm_add_norm_sub'
      (1 - ∑ j : Fin (p T), (a T j : ℂ) * z₀ ^ (j.1 + 1))
      (1 - ∑ j : Fin (p T), (a T j : ℂ) * z ^ (j.1 + 1))]

/-- **Exponential decay of causal AR($p$) transfer coefficients.** -/
theorem exists_exp_decay_armaTransferCoeff_arCharPoly {p : ℕ} (a : Fin p → ℝ)
    (hroot : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - ∑ j : Fin p, (a j : ℂ) * z ^ (j.1 + 1) ≠ 0) :
    ∃ C ≥ 0, ∃ r > (1 : ℝ), ∀ n : ℕ,
      |armaTransferCoeff (arCharPoly a) 1 n| ≤ C * r ^ (-(n : ℤ)) := by
  let f : ℂ → ℝ := fun z ↦ ‖1 - ∑ j : Fin p, (a j : ℂ) * z ^ (j.1 + 1)‖
  obtain ⟨z₀, hz₀, hz₀_min⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    ⟨0, by simp⟩ (by fun_prop : Continuous f).continuousOn
  have hc₀_pos : 0 < f z₀ := norm_pos_iff.mpr
    (hroot z₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hz₀))
  obtain ⟨C, hC, r, hr1, hev⟩ := exists_exp_decay_armaTransferCoeff_arCharPoly_of_bdd
    (p := fun _ ↦ p) ⟨p, Nat.cast_nonneg p, Eventually.of_forall fun _ ↦ le_rfl⟩
    (fun _ ↦ a) ⟨∑ k : Fin p, |a k|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
      Eventually.of_forall fun _ j ↦ Finset.single_le_sum (f := fun k : Fin p ↦ |a k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)⟩
    ⟨f z₀, hc₀_pos, Eventually.of_forall fun _ z hz ↦
      hz₀_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)⟩
  exact ⟨C, hC, r, hr1, hev.exists.choose_spec⟩

end CausalARRecognition

section CausalLinearFunctional

/-- Causal linear filter functional $\sum_{j=0}^\infty \psi_j g_{i-j}(u_j, u_{j+1}, \dots)$. -/
noncomputable def causalLinearFunctional {E : Type*} (ψ : ℕ → ℝ) (g : ℤ → (ℕ → E) → ℝ) (i : ℤ)
    (u : ℕ → E) : ℝ := ∑' j : ℕ, ψ j * g (i - (j : ℤ)) (fun r ↦ u (r + j))
lemma causalLinearFunctional_def {E : Type*} (ψ : ℕ → ℝ) (g : ℤ → (ℕ → E) → ℝ) (i : ℤ) :
    causalLinearFunctional ψ g i = fun u ↦ ∑' j : ℕ, ψ j * g (i - (j : ℤ)) (fun r ↦ u (r + j)) :=
  by rfl
@[simp, grind =] lemma causalLinearFunctional_apply {E : Type*} (ψ : ℕ → ℝ) (g : ℤ → (ℕ → E) → ℝ)
    (i : ℤ) (u : ℕ → E) :
    causalLinearFunctional ψ g i u = ∑' j : ℕ, ψ j * g (i - (j : ℤ)) (fun r ↦ u (r + j)) := by rfl

/-- Evaluating `causalProcess` on `causalLinearFunctional ψ g i` equals `causalLinearProcess ψ`. -/
theorem causalProcess_causalLinearFunctional {E : Type*} (ψ : ℕ → ℝ) (g : ℤ → (ℕ → E) → ℝ) (i : ℤ)
    (ω : ℤ → E) : causalProcess (causalLinearFunctional ψ g i) i ω =
      causalLinearProcess ψ (fun t ↦ causalProcess (g t) t) i ω := by
  simp only [causalProcess_apply, causalLinearFunctional_apply, causalLinearProcess_apply]
  refine tsum_congr fun j ↦ ?_; congr 2; ext r; congr 1; push_cast; ring

/-- Measurability of each `g t` implies measurability of `causalLinearFunctional ψ g i`. -/
theorem measurable_causalLinearFunctional {E : Type*} [MeasurableSpace E] (ψ : ℕ → ℝ)
    {g : ℤ → (ℕ → E) → ℝ} (hg : ∀ t, Measurable (g t)) (i : ℤ) :
    Measurable (causalLinearFunctional ψ g i) :=
  (StronglyMeasurable.tsum fun j : ℕ ↦ (measurable_const.mul ((hg (i - (j : ℤ))).comp
    (Measurable.of_eval fun r ↦ measurable_pi_apply (r + j)))).stronglyMeasurable).measurable

private lemma eLpNorm_two_eq_ofReal_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, (f ω) ^ 2 ∂P)) := by
  have h2 := (integral_rpow_eq_eLpNorm_toReal_rpow two_pos
    (show MemLp f (ENNReal.ofReal 2) P by simpa using hf)).2
  simp only [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num, Real.rpow_two, sq_abs] at h2
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top, h2, Real.sqrt_sq ENNReal.toReal_nonneg]

private lemma tendsto_toLp_partialSum_causalLinearProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℤ → Ω → ℝ} (hε : ∀ t : ℤ, MemLp (ε t) 2 P) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hbound : ∀ t : ℤ, eLpNorm (ε t) 2 P ≤ ENNReal.ofReal M₀) {ψ : ℕ → ℝ}
    (hψ : Summable (fun j : ℕ ↦ |ψ j|)) (hY : ∀ t : ℤ, MemLp (causalLinearProcess ψ ε t) 2 P)
    (hS : ∀ N t, MemLp (fun ω ↦ ∑ j ∈ Finset.range N, ψ j * ε (t - (j : ℤ)) ω) 2 P) (t : ℤ) :
    Tendsto (fun N : ℕ ↦ (hS N t).toLp (fun ω ↦ ∑ j ∈ Finset.range N, ψ j * ε (t - (j : ℤ)) ω))
      atTop (𝓝 ((hY t).toLp (causalLinearProcess ψ ε t))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_le : ∀ N : ℕ, ‖(hS N t).toLp (fun ω ↦ ∑ j ∈ Finset.range N, ψ j * ε (t - (j : ℤ)) ω) -
      (hY t).toLp (causalLinearProcess ψ ε t)‖ ≤ (∑' j : ℕ, |ψ (j + N)|) * M₀ := fun N ↦ by
    set SN : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range N, ψ j * ε (t - (j : ℤ)) ω
    have hdiff_ae : (causalLinearProcess ψ ε t - SN) =ᵐ[P]
        causalLinearProcess (fun j : ℕ ↦ ψ (j + N)) ε (t - (N : ℤ)) := by
      filter_upwards [ae_summable_abs_mul_lag_of_eLpNorm_le one_le_two ENNReal.ofReal_ne_top hψ
        (fun r ↦ (hε r).aestronglyMeasurable) hbound t] with ω hω
      have hsp := hω.of_abs.sum_add_tsum_nat_add N
      have hidx : ∑' j : ℕ, ψ (j + N) * ε (t - ((j + N : ℕ) : ℤ)) ω =
          causalLinearProcess (fun j : ℕ ↦ ψ (j + N)) ε (t - (N : ℤ)) ω :=
        tsum_congr fun j ↦ by congr 2; push_cast; ring
      rw [hidx] at hsp; simp only [Pi.sub_apply, SN, causalLinearProcess_apply] at hsp ⊢; linarith
    have hsub_ae : ((hS N t).toLp SN - (hY t).toLp (causalLinearProcess ψ ε t)) =ᵐ[P]
        -(causalLinearProcess ψ ε t - SN) := by
      filter_upwards [Lp.coeFn_sub ((hS N t).toLp SN) ((hY t).toLp _), (hS N t).coeFn_toLp,
        (hY t).coeFn_toLp] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Pi.neg_apply, Pi.sub_apply]; ring
    have htail_abs : Summable (fun j : ℕ ↦ |ψ (j + N)|) := (summable_nat_add_iff N).mpr hψ
    have hle := eLpNorm_causalLinearProcess_le (p := 2) one_le_two htail_abs
      (fun r ↦ (hε r).aestronglyMeasurable) hbound (t - (N : ℤ))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) htail_abs,
      ← ENNReal.ofReal_mul (tsum_nonneg fun _ ↦ abs_nonneg _)] at hle
    rw [Lp.norm_def, eLpNorm_congr_ae hsub_ae, eLpNorm_neg, eLpNorm_congr_ae hdiff_ae]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) hM₀))
  have htail_lim : Tendsto (fun N : ℕ ↦ (∑' j : ℕ, |ψ (j + N)|) * M₀) atTop (𝓝 0) := by
    simp_rw [show ∀ N : ℕ, ∑' j : ℕ, |ψ (j + N)| =
      (∑' j : ℕ, |ψ j|) - ∑ j ∈ Finset.range N, |ψ j| from fun N ↦ by
        linarith [hψ.sum_add_tsum_nat_add N]]
    simpa only [sub_self, zero_mul] using
      ((tendsto_const_nhds (x := ∑' j : ℕ, |ψ j|)).sub hψ.hasSum.tendsto_sum_nat).mul_const M₀
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le htail_lim
private lemma tendsto_integral_mul_of_toLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {F G : ℕ → Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hF : ∀ N, MemLp (F N) 2 P) (hG : ∀ N, MemLp (G N) 2 P)
    (hFl : Tendsto (fun N ↦ (hF N).toLp (F N)) atTop (𝓝 (hf.toLp f)))
    (hGl : Tendsto (fun N ↦ (hG N).toLp (G N)) atTop (𝓝 (hg.toLp g))) :
    Tendsto (fun N ↦ ∫ ω, F N ω * G N ω ∂P) atTop (𝓝 (∫ ω, f ω * g ω ∂P)) := by
  have h_in : ∀ {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P),
      inner ℝ (hu.toLp u) (hv.toLp v) = ∫ ω, u ω * v ω ∂P := fun hu hv ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with ω h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
  simpa only [h_in (hF _) (hG _), h_in hf hg] using Filter.Tendsto.inner (𝕜 := ℝ) hFl hGl
private lemma integral_partialSum_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} (hε : ∀ t, MemLp (ε t) 2 P) (ψ : ℕ → ℝ) (A B : ℕ) (u v : ℤ) :
    ∫ ω, (∑ i ∈ Finset.range A, ψ i * ε (u - (i : ℤ)) ω) *
        (∑ j ∈ Finset.range B, ψ j * ε (v - (j : ℤ)) ω) ∂P =
      ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B,
        (ψ i * ψ j) * ∫ ω, ε (u - (i : ℤ)) ω * ε (v - (j : ℤ)) ω ∂P := by
  have hint (i j : ℕ) : Integrable
      (fun ω ↦ (ψ i * ψ j) * (ε (u - (i : ℤ)) ω * ε (v - (j : ℤ)) ω)) P :=
    ((hε _).integrable_mul (hε _)).const_mul _
  rw [show (fun ω ↦ (∑ i ∈ Finset.range A, ψ i * ε (u - (i : ℤ)) ω) *
      (∑ j ∈ Finset.range B, ψ j * ε (v - (j : ℤ)) ω)) = fun ω ↦ ∑ i ∈ Finset.range A,
        ∑ j ∈ Finset.range B, (ψ i * ψ j) * (ε (u - (i : ℤ)) ω * ε (v - (j : ℤ)) ω) by
    ext ω; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [integral_finsetSum _ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- **Weak-stationarity preservation under absolutely summable causal linear filters.** -/
theorem isWeaklyStationary_causalLinearProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsWeaklyStationary ε P) {ψ : ℕ → ℝ}
    (hψ : Summable (fun j : ℕ ↦ |ψ j|)) : IsWeaklyStationary (causalLinearProcess ψ ε) P := by
  set M₀ : ℝ := Real.sqrt (∫ ω, (ε 0 ω) ^ 2 ∂P)
  have hbound (t : ℤ) : eLpNorm (ε t) 2 P ≤ ENNReal.ofReal M₀ := by
    have hv_t := variance_eq_sub (hε.memLp t); have hv_0 := variance_eq_sub (hε.memLp 0)
    rw [hε.integral_eq t, (hε.autocovariance_zero_eq_variance t).symm.trans
      (hε.autocovariance_zero_eq_variance 0)] at hv_t; simp only [Pi.pow_apply] at hv_t hv_0
    rw [eLpNorm_two_eq_ofReal_sqrt (hε.memLp t),
      show ∫ ω, (ε t ω) ^ 2 ∂P = ∫ ω, (ε 0 ω) ^ 2 ∂P by linarith]
  let Y : ℤ → Ω → ℝ := causalLinearProcess ψ ε
  let S (N : ℕ) (t : ℤ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range N, ψ j * ε (t - (j : ℤ)) ω
  have hY_mem (t : ℤ) : MemLp (Y t) 2 P := memLp_causalLinearProcess_of_eLpNorm_le
    one_le_two ENNReal.ofReal_ne_top hψ (fun r ↦ (hε.memLp r).aestronglyMeasurable) hbound t
  have hS_mem (N : ℕ) (t : ℤ) : MemLp (S N t) 2 P := by
    rw [show S N t = ∑ j ∈ Finset.range N, fun ω ↦ ψ j * ε (t - (j : ℤ)) ω by ext ω; simp [S]]
    exact memLp_finsetSum' (Finset.range N) fun j _ ↦ (hε.memLp _).const_mul _
  have hS_L2 := tendsto_toLp_partialSum_causalLinearProcess hε.memLp (Real.sqrt_nonneg _) hbound
    hψ hY_mem hS_mem
  have hmean_lim (t : ℤ) : Tendsto (fun N : ℕ ↦ ∫ ω, S N t ω ∂P) atTop (𝓝 (∫ ω, Y t ω ∂P)) := by
    simpa only [mul_one] using tendsto_integral_mul_of_toLp (hY_mem t) (memLp_const 1)
      (fun N ↦ hS_mem N t) (fun _ ↦ memLp_const 1) (hS_L2 t) tendsto_const_nhds
  have hmean_eq (t : ℤ) : ∫ ω, Y t ω ∂P = ∫ ω, Y 0 ω ∂P := by
    have hint (N : ℕ) (u : ℤ) : ∫ ω, S N u ω ∂P = ∑ j ∈ Finset.range N, ψ j * ∫ ω, ε 0 ω ∂P := by
      rw [integral_finsetSum _ fun j _ ↦ ((hε.memLp _).integrable one_le_two).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hε.integral_eq]
    exact tendsto_nhds_unique (hmean_lim t) (by simpa only [hint _ 0, ← hint _ t] using hmean_lim 0)
  refine ⟨hY_mem, hmean_eq, fun t s ↦ ?_⟩
  have hprod_S (N : ℕ) : ∫ ω, S N t ω * S N s ω ∂P = ∫ ω, S N (t - s) ω * S N 0 ω ∂P := by
    rw [integral_partialSum_mul_eq hε.memLp ψ N N t s,
      integral_partialSum_mul_eq hε.memLp ψ N N (t - s) 0]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    have hc1 := covariance_eq_sub (hε.memLp (t - (i : ℤ))) (hε.memLp (s - (j : ℤ)))
    have hc2 := covariance_eq_sub (hε.memLp ((t - s) - (i : ℤ))) (hε.memLp (0 - (j : ℤ)))
    rw [hε.integral_eq (t - (i : ℤ)), hε.integral_eq (s - (j : ℤ)), hε.cov_eq] at hc1
    rw [hε.integral_eq ((t - s) - (i : ℤ)), hε.integral_eq (0 - (j : ℤ)), hε.cov_eq,
      show t - s - (i : ℤ) - (0 - (j : ℤ)) = t - (i : ℤ) - (s - (j : ℤ)) by ring] at hc2
    simp only [Pi.mul_apply] at hc1 hc2; linarith
  have hprod_eq := tendsto_nhds_unique (tendsto_integral_mul_of_toLp (hY_mem t) (hY_mem s)
    (fun N ↦ hS_mem N t) (fun N ↦ hS_mem N s) (hS_L2 t) (hS_L2 s)) (by
      simpa only [← hprod_S] using tendsto_integral_mul_of_toLp (hY_mem (t - s)) (hY_mem 0)
        (fun N ↦ hS_mem N (t - s)) (fun N ↦ hS_mem N 0) (hS_L2 (t - s)) (hS_L2 0))
  rw [covariance_eq_sub (hY_mem t) (hY_mem s), covariance_eq_sub (hY_mem (t - s)) (hY_mem 0),
    hmean_eq t, hmean_eq s, hmean_eq (t - s)]; simp only [Pi.mul_apply]; linarith

private lemma exists_bound_rpow_mul_inv_pow_half {α r : ℝ} (hr : 1 < r) :
    ∃ B ≥ 0, ∀ s : ℕ, (1 + (s : ℝ)) ^ α * (r⁻¹) ^ (s / 2) ≤ B := by
  have hsr : 1 < Real.sqrt r := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hr
  set k : ℕ := Nat.ceil α
  have hlim_nat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k / (Real.sqrt r) ^ (n + 1))
      atTop (𝓝 0) :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hsr).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun s : ℕ ↦ (1 + (s : ℝ)) ^ α * (r⁻¹) ^ (s / 2)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun s ↦ ?_)
      (by simpa only [mul_zero] using hlim_nat.const_mul (r * Real.sqrt r))
    have hpow_le : (1 + (s : ℝ)) ^ α ≤ ((s + 1 : ℕ) : ℝ) ^ k := by
      rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, add_comm]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) s])
        (Nat.le_ceil α)
    have h1 : (Real.sqrt r)⁻¹ ^ (2 * (s / 2)) = (r⁻¹) ^ (s / 2) := by
      rw [pow_mul, inv_pow, Real.sq_sqrt (by linarith)]
    have hsr_pos : 0 < Real.sqrt r := by positivity
    have h2 : (r⁻¹) ^ (s / 2) ≤ r / (Real.sqrt r) ^ s := by
      rw [← h1, inv_pow, div_eq_mul_inv, show ((Real.sqrt r) ^ (2 * (s / 2)))⁻¹ =
        r * ((Real.sqrt r) ^ (2 * (s / 2) + 2))⁻¹ by
        rw [pow_add, mul_inv, Real.sq_sqrt (by linarith), mul_left_comm,
          mul_inv_cancel₀ (by linarith), mul_one]]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (pow_le_pow_right₀ hsr.le (by omega : s ≤ 2 * (s / 2) + 2))) (by linarith)
    have hsq : (r⁻¹) ^ (s / 2) ≤ (r * Real.sqrt r) / (Real.sqrt r) ^ (s + 1) :=
      h2.trans_eq (by rw [pow_succ, mul_div_mul_right _ _ hsr_pos.ne'])
    exact (mul_le_mul hpow_le hsq (by positivity) (by positivity)).trans_eq (by ring)
  obtain ⟨B, hB⟩ := hlim.bddAbove_range
  exact ⟨max B 0, le_max_right _ _, fun s ↦ (hB ⟨s, rfl⟩).trans (le_max_left _ _)⟩

/-- **Preservation of $(m, \alpha)$-short range dependence under causal linear filters.** -/
theorem isShortRangeDependentScalar_causalLinearFunctional {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)] {g : ℕ → ℤ → (ℕ → E) → ℝ}
    {m α : ℝ} (hX : IsShortRangeDependentScalar μ g m α) (ψ : ℕ → ℕ → ℝ)
    (hψ_sum : ∀ T, Summable (fun j : ℕ ↦ |ψ T j|))
    (hψ_decay : ∃ C ≥ 0, ∃ r > (1 : ℝ), ∀ᶠ T in atTop, ∀ j : ℕ, |ψ T j| ≤ C * r ^ (-(j : ℤ))) :
    IsShortRangeDependentScalar μ (fun T i ↦ causalLinearFunctional (ψ T) (g T) i) m α := by
  obtain ⟨Cψ, hCψ, r, hr1, hψ_ev⟩ := hψ_decay
  obtain ⟨hm4, hα, _, hg_meas, hmem_all, hmean_all, hB_all, ⟨C₁, hC₁, hC₁_ev⟩,
    ⟨C₂, hC₂, hdep_ev⟩⟩ := isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  have hm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ m)
  have h1r : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr1)
  have hgeom : Summable (fun j : ℕ ↦ Cψ * (r⁻¹) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr1)).mul_left Cψ
  have htsum_geom : ∑' j : ℕ, Cψ * (r⁻¹) ^ j = Cψ / (1 - r⁻¹) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr1),
      div_eq_mul_inv]
  let X (T : ℕ) (t : ℤ) := causalProcess (g T t) t
  let gY (T : ℕ) (t : ℤ) (_ : Unit) := causalLinearFunctional (ψ T) (g T) t
  have hM_of (T : ℕ) {B : ℝ} (hB : ∀ t, (eLpNorm (X T t) (ENNReal.ofReal m)
      (Measure.infinitePi (μ T))).toReal ≤ B) (t : ℤ) :
      eLpNorm (X T t) (ENNReal.ofReal m) (Measure.infinitePi (μ T)) ≤ ENNReal.ofReal B :=
    (ENNReal.ofReal_toReal (hmem_all T t ()).eLpNorm_ne_top) ▸ ENNReal.ofReal_le_ofReal (hB t)
  have htsum_ψ_of {T : ℕ} (hψT : ∀ j : ℕ, |ψ T j| ≤ Cψ * r ^ (-(j : ℤ))) :
      ∑' j : ℕ, |ψ T j| ≤ Cψ / (1 - r⁻¹) := htsum_geom ▸
    (hψ_sum T).tsum_le_tsum (fun j ↦ by
      simpa only [zpow_neg, zpow_natCast, inv_pow] using hψT j) hgeom
  have hY_mem_bound (T : ℕ) {B : ℝ} (hB_nn : 0 ≤ B)
      (hB : ∀ t : ℤ, (eLpNorm (X T t) (ENNReal.ofReal m) (Measure.infinitePi (μ T))).toReal ≤ B)
      (i : ℤ) : MemLp (causalProcess (gY T i ()) i) (ENNReal.ofReal m) (Measure.infinitePi (μ T)) ∧
        (eLpNorm (causalProcess (gY T i ()) i) (ENNReal.ofReal m)
          (Measure.infinitePi (μ T))).toReal ≤ (∑' j : ℕ, |ψ T j|) * B := by
    rw [show causalProcess (gY T i ()) i = causalLinearProcess (ψ T) (X T) i from
      funext fun ω ↦ causalProcess_causalLinearFunctional (ψ T) (g T) i ω]
    refine ⟨memLp_causalLinearProcess_of_eLpNorm_le hm1 ENNReal.ofReal_ne_top (hψ_sum T)
      (fun t ↦ (hmem_all T t ()).aestronglyMeasurable) (hM_of T hB) i, ?_⟩
    have hle := eLpNorm_causalLinearProcess_le hm1 (hψ_sum T)
      (fun t ↦ (hmem_all T t ()).aestronglyMeasurable) (hM_of T hB) i
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) (hψ_sum T),
      ← ENNReal.ofReal_mul (tsum_nonneg fun _ ↦ abs_nonneg _)] at hle
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) hB_nn))
  rw [isShortRangeDependentScalar_iff, isMediumRangeDependent_iff]
  refine ⟨hm4, hα, le_rfl,
    fun T i _ ↦ measurable_causalLinearFunctional (ψ T) (fun t ↦ hg_meas T t ()) i,
    fun T i _ ↦ (hY_mem_bound T (hB_all T).choose_spec.1
      (fun t ↦ (hB_all T).choose_spec.2 t ()) i).1, fun T i _ ↦ ?_,
    fun T ↦ ⟨_, mul_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) (hB_all T).choose_spec.1,
      fun i _ ↦ (hY_mem_bound T (hB_all T).choose_spec.1
        (fun t ↦ (hB_all T).choose_spec.2 t ()) i).2⟩,
    ⟨(Cψ / (1 - r⁻¹)) * C₁, mul_nonneg (div_nonneg hCψ h1r.le) hC₁, by
      filter_upwards [hψ_ev, hC₁_ev] with T hψT hle i _
      exact ((hY_mem_bound T hC₁ (fun t ↦ hle t ()) i).2).trans
        (mul_le_mul_of_nonneg_right (htsum_ψ_of hψT) hC₁)⟩, ?_⟩
  · obtain ⟨B, hB_nn, hB⟩ := hB_all T; set P : Measure (ℤ → E) := Measure.infinitePi (μ T)
    simp_rw [causalProcess_causalLinearFunctional, causalLinearProcess_apply]
    have hlint : ∑' j : ℕ, ∫⁻ ω, ‖ψ T j * X T (i - (j : ℤ)) ω‖ₑ ∂P ≠ ⊤ := by
      have hle (j : ℕ) : ∫⁻ ω, ‖ψ T j * X T (i - (j : ℤ)) ω‖ₑ ∂P ≤
          ENNReal.ofReal (|ψ T j| * B) := by
        have h1 : ∫⁻ ω, ‖X T (i - (j : ℤ)) ω‖ₑ ∂P ≤ ENNReal.ofReal B :=
          (eLpNorm_one_eq_lintegral_eNorm (hmem_all T _ ()).aestronglyMeasurable) ▸
            (eLpNorm_le_eLpNorm_of_exponent_le hm1).trans (hM_of T (fun t ↦ hB t ()) _)
        simp_rw [eNorm_mul]; rw [lintegral_const_mul' _ _ (by simp), Real.eNorm_eq_ofReal_abs]
        exact (mul_le_mul_right h1 _).trans_eq (ENNReal.ofReal_mul (abs_nonneg _)).symm
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((tsum_le_tsum hle).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (abs_nonneg _) hB_nn)
          ((hψ_sum T).mul_right B)).symm)
    rw [integral_tsum (fun j ↦ (hmem_all T _ ()).aestronglyMeasurable.const_mul (ψ T j)) hlint]
    simp_rw [integral_const_mul, hmean_all T _ (), mul_zero]; exact tsum_zero
  · obtain ⟨B, hB, hB_le⟩ := exists_bound_rpow_mul_inv_pow_half (α := α) hr1
    refine ⟨C₂ * ((2 ^ α + B) * (Cψ / (1 - r⁻¹))), mul_nonneg hC₂ (mul_nonneg
      (add_nonneg (by positivity) hB) (div_nonneg hCψ h1r.le)), ?_⟩
    filter_upwards [hψ_ev, hC₁_ev, hdep_ev] with T hψT hle ⟨hbdd, htail⟩
    set P : Measure (ℤ → E) := Measure.infinitePi (μ T); set Q := P.prod P
    let δ (l : ℕ) := supPhysDepCoeff (fun t (_ : Unit) ↦ g T t) (μ T) (ENNReal.ofReal m) (l : ℤ)
    have hδ_nn (l : ℕ) : 0 ≤ δ l := supPhysDepCoeff_nonneg _ _ _ _
    have hphys_Y (i : ℤ) (s : ℕ) : physDepCoeff (gY T i ()) (μ T) (ENNReal.ofReal m) i (s : ℤ) ≤
        ∑' j : ℕ, |ψ T j| * (if j ≤ s then δ (s - j) else 0) := by
      let D (j : ℕ) (w : (ℤ → E) × (ℤ → E)) := X T (i - (j : ℤ)) w.1 -
        coupledCausalProcess (g T (i - (j : ℤ))) (i - (j : ℤ)) ((s - j : ℕ) : ℤ) w
      have hM_Q (t : ℤ) : eLpNorm (fun w : (ℤ → E) × (ℤ → E) ↦ X T t w.1)
          (ENNReal.ofReal m) Q ≤ ENNReal.ofReal C₁ := by
        rw [show (fun w : (ℤ → E) × (ℤ → E) ↦ X T t w.1) = X T t ∘ Prod.fst from rfl,
          eLpNorm_comp_measurePreserving (hmem_all T t ()).aestronglyMeasurable
            (measurePreserving_fst (μ := P) (ν := P))]; exact hM_of T (fun r ↦ hle r ()) t
      have hsum1 : ∀ᵐ w ∂Q, Summable (fun j : ℕ ↦ ψ T j * X T (i - (j : ℤ)) w.1) :=
        (ae_summable_abs_mul_lag_of_eLpNorm_le hm1 ENNReal.ofReal_ne_top (hψ_sum T)
          (fun t ↦ ((hmem_all T t ()).comp_measurePreserving (measurePreserving_fst (μ := P)
            (ν := P))).aestronglyMeasurable) hM_Q i).mono fun _ hw ↦ hw.of_abs
      have hsum2 : ∀ᵐ w ∂Q, Summable (fun j : ℕ ↦ ψ T j * causalProcess (g T (i - (j : ℤ)))
          (i - (j : ℤ)) (Function.update w.1 (i - (s : ℤ)) (w.2 (i - (s : ℤ))))) := by
        filter_upwards [(measurePreserving_swapCoord (μ T) (i - (s : ℤ))).quasiMeasurePreserving.ae
          hsum1] with w hw; simpa only [swapCoord_apply] using hw
      have hae_eq : (fun w : (ℤ → E) × (ℤ → E) ↦ causalProcess (gY T i ()) i w.1 -
            coupledCausalProcess (gY T i ()) i (s : ℤ) w) =ᵐ[Q]
          ∑ j ∈ Finset.range (s + 1), fun w ↦ ψ T j * D j w := by
        filter_upwards [hsum1, hsum2] with w hw1 hw2; dsimp only [X] at hw1
        simp only [gY, coupledCausalProcess_of_nonneg _ (Int.natCast_nonneg s),
          causalProcess_causalLinearFunctional, causalLinearProcess_apply, Finset.sum_apply]
        rw [← hw1.tsum_sub hw2, tsum_eq_sum (s := Finset.range (s + 1)) fun j hj ↦ by
          rw [Finset.mem_range] at hj
          rw [show causalProcess (g T (i - (j : ℤ))) (i - (j : ℤ))
              (Function.update w.1 (i - (s : ℤ)) (w.2 (i - (s : ℤ)))) =
              causalProcess (g T (i - (j : ℤ))) (i - (j : ℤ)) w.1 by
            simp only [causalProcess_apply]; congr 1; ext r
            exact Function.update_of_ne (by omega) _ _, sub_self]]
        refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
        simp only [D, X, mul_sub, coupledCausalProcess_of_nonneg _ (Int.natCast_nonneg (s - j)),
          show i - (j : ℤ) - ((s - j : ℕ) : ℤ) = i - (s : ℤ) by omega]
      have hmemD : ∀ j : ℕ, MemLp (D j) (ENNReal.ofReal m) Q := fun j ↦
        ((hmem_all T _ ()).comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P))).sub
          (memLp_coupledCausalProcess (hg_meas T _ ()) (hmem_all T _ ()) _)
      rw [physDepCoeff_def, eLpNorm_congr_ae hae_eq, tsum_eq_sum (s := Finset.range (s + 1))
        fun j hj ↦ by rw [Finset.mem_range] at hj; rw [ite_eq_right (by omega), mul_zero]]
      refine (eLpNorm_toReal_sum_le hm1 fun j _ ↦ (hmemD j).const_mul (ψ T j)).trans
        (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj; rw [ite_eq_left (by omega : j ≤ s),
        show (fun w ↦ ψ T j * D j w) = ψ T j • D j from rfl, eLpNorm_const_smul,
        ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        ((physDepCoeff_def (g T (i - (j : ℤ))) (μ T) (ENNReal.ofReal m) (i - (j : ℤ))
          ((s - j : ℕ) : ℤ)).symm ▸ physDepCoeff_le_supPhysDepCoeff
            (g := fun t (_ : Unit) ↦ g T t) (hbdd (s - j)) (i - (j : ℤ)) ()) (abs_nonneg _)
    have hsup_Y : ∀ s : ℕ, supPhysDepCoeff (gY T) (μ T) (ENNReal.ofReal m) (s : ℤ) ≤
        ∑' j : ℕ, |ψ T j| * (if j ≤ s then δ (s - j) else 0) := fun s ↦ by
      rw [supPhysDepCoeff_def]
      exact csSup_le ⟨_, ⟨(0, ()), rfl⟩⟩ fun _ ⟨⟨i, _⟩, h⟩ ↦ h ▸ hphys_Y i s
    refine ⟨fun s ↦ ⟨_, by rintro _ ⟨⟨i, _⟩, rfl⟩; exact hphys_Y i s⟩, fun s₀ ↦ ?_⟩
    have hrow_j : ∀ j : ℕ, Summable (fun l : ℕ ↦ if j ≤ s₀ + l then δ (s₀ + l - j) else 0) ∧
        ∑' l : ℕ, (if j ≤ s₀ + l then δ (s₀ + l - j) else 0) ≤
          C₂ * (1 + ((s₀ - j : ℕ) : ℝ)) ^ (-α) := fun j ↦ by
      have hsh : Summable (fun l : ℕ ↦ if j ≤ s₀ + l then δ (s₀ + l - j) else 0) := by
        rw [← summable_nat_add_iff (j - s₀)]; exact (htail (s₀ - j)).1.congr fun l ↦ by
          rw [ite_eq_left (by omega : j ≤ s₀ + (l + (j - s₀)))]; congr 1; omega
      refine ⟨hsh, ?_⟩
      rw [← hsh.sum_add_tsum_nat_add (j - s₀),
        Finset.sum_eq_zero fun l hl ↦ ite_eq_right (by rw [Finset.mem_range] at hl; omega),
        zero_add, show (∑' l : ℕ, if j ≤ s₀ + (l + (j - s₀)) then δ (s₀ + (l + (j - s₀)) - j)
          else 0) = ∑' l : ℕ, δ ((s₀ - j) + l) from tsum_congr fun l ↦ by
          rw [ite_eq_left (by omega)]; congr 1; omega,
        Real.rpow_neg (by positivity), ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) α), mul_comm]
      simpa only [Real.rpow_zero, mul_one] using (htail (s₀ - j)).2
    have hrpow_le_one (n : ℕ) : (1 + (n : ℝ)) ^ (-α) ≤ 1 := by
      rw [Real.rpow_neg (by positivity)]; exact inv_le_one_of_one_le₀
        (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith))
    have hsum_split : Summable (fun j : ℕ ↦ |ψ T j| * (1 + ((s₀ - j : ℕ) : ℝ)) ^ (-α)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun j ↦ (mul_le_mul_of_nonneg_left (hrpow_le_one _) (abs_nonneg _)).trans_eq (mul_one _))
        (hψ_sum T)
    let F (l j : ℕ) : ℝ≥0∞ := ENNReal.ofReal (|ψ T j| * if j ≤ s₀ + l then δ (s₀ + l - j) else 0)
    have htonelli : ∑' l : ℕ, ENNReal.ofReal
          (supPhysDepCoeff (gY T) (μ T) (ENNReal.ofReal m) ((s₀ + l : ℕ) : ℤ)) ≤
        ENNReal.ofReal (∑' j : ℕ, |ψ T j| * (C₂ * (1 + ((s₀ - j : ℕ) : ℝ)) ^ (-α))) := by
      calc ∑' l : ℕ, ENNReal.ofReal _ ≤ ∑' l : ℕ, ∑' j : ℕ, F l j :=
            tsum_le_tsum fun l ↦ (ENNReal.ofReal_le_ofReal (hsup_Y (s₀ + l))).trans_eq
              (ENNReal.ofReal_tsum_of_nonneg
                (fun j ↦ mul_nonneg (abs_nonneg _) (by split_ifs; exacts [hδ_nn _, le_rfl]))
                (summable_of_ne_finset_zero (s := Finset.range (s₀ + l + 1)) fun j hj ↦ by
                  rw [Finset.mem_range] at hj; rw [ite_eq_right (by omega), mul_zero]))
        _ = ∑' j : ℕ, ENNReal.ofReal
              (|ψ T j| * ∑' l : ℕ, (if j ≤ s₀ + l then δ (s₀ + l - j) else 0)) :=
            tsum_comm.trans (tsum_congr fun j ↦ by
              dsimp only [F]; rw [← ENNReal.ofReal_tsum_of_nonneg (fun l ↦ mul_nonneg
                (abs_nonneg _) (by split_ifs; exacts [hδ_nn _, le_rfl]))
                ((hrow_j j).1.mul_left _), tsum_mul_left])
        _ ≤ ENNReal.ofReal (∑' j : ℕ, |ψ T j| * (C₂ * (1 + ((s₀ - j : ℕ) : ℝ)) ^ (-α))) :=
            (tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (hrow_j j).2 (abs_nonneg _))).trans_eq
              (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
                ((hsum_split.mul_left C₂).congr fun j ↦ by ring)).symm
    have hY_sum : Summable (fun l : ℕ ↦
        supPhysDepCoeff (gY T) (μ T) (ENNReal.ofReal m) ((s₀ + l : ℕ) : ℤ)) :=
      (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htonelli))).congr fun l ↦
          Real.coe_toNNReal _ (supPhysDepCoeff_nonneg _ _ _ _)
    refine ⟨hY_sum, ?_⟩
    have htsum_le : ∑' l : ℕ, supPhysDepCoeff (gY T) (μ T) (ENNReal.ofReal m) ((s₀ + l : ℕ) : ℤ) ≤
        C₂ * ∑' j : ℕ, |ψ T j| * (1 + ((s₀ - j : ℕ) : ℝ)) ^ (-α) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ supPhysDepCoeff_nonneg _ _ _ _) hY_sum]
        at htonelli
      refine ((ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ by positivity)).mp
        htonelli).trans_eq ?_; rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by ring
    set s₁ : ℕ := s₀ / 2 + 1
    have hpart1 : (1 + (s₀ : ℝ)) ^ α * ∑ j ∈ Finset.range s₁,
        |ψ T j| * (1 + ((s₀ - j : ℕ) : ℝ)) ^ (-α) ≤ 2 ^ α * (Cψ / (1 - r⁻¹)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans ((Finset.mul_sum _ _ _).symm.le.trans
        (mul_le_mul_of_nonneg_left (((hψ_sum T).sum_le_tsum _ fun _ _ ↦ abs_nonneg _).trans
          (htsum_ψ_of hψT)) (by positivity)))
      rw [Finset.mem_range] at hj
      have hrat : (1 + (s₀ : ℝ)) / (1 + ((s₀ - j : ℕ) : ℝ)) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [show (s₀ : ℝ) ≤ 2 * ((s₀ - j : ℕ) : ℝ) + 1 by exact_mod_cast (by omega)]
      have hpow : (1 + (s₀ : ℝ)) ^ α * (1 + ((s₀ - j : ℕ) : ℝ)) ^ (-α) ≤ 2 ^ α := by
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
          ← Real.div_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hrat (by linarith)
      exact (by ring : (1 + (s₀ : ℝ)) ^ α * (|ψ T j| * (1 + ((s₀ - j : ℕ) : ℝ)) ^ (-α)) =
        ((1 + (s₀ : ℝ)) ^ α * (1 + ((s₀ - j : ℕ) : ℝ)) ^ (-α)) * |ψ T j|).trans_le
        (mul_le_mul_of_nonneg_right hpow (abs_nonneg _))
    have hpart2 : (1 + (s₀ : ℝ)) ^ α * ∑' j : ℕ,
        |ψ T (j + s₁)| * (1 + ((s₀ - (j + s₁) : ℕ) : ℝ)) ^ (-α) ≤ B * (Cψ / (1 - r⁻¹)) := by
      have htail_le : ∑' j : ℕ, |ψ T (j + s₁)| * (1 + ((s₀ - (j + s₁) : ℕ) : ℝ)) ^ (-α) ≤
          (Cψ / (1 - r⁻¹)) * (r⁻¹) ^ (s₀ / 2) := by
        refine (((summable_nat_add_iff s₁).mpr hsum_split).tsum_le_tsum (fun j ↦
          (mul_le_mul_of_nonneg_left (hrpow_le_one _) (abs_nonneg _)).trans
            (by rw [mul_one]; simpa only [zpow_neg, zpow_natCast, inv_pow] using hψT (j + s₁)))
          ((summable_nat_add_iff s₁).mpr hgeom)).trans ?_
        simp_rw [pow_add, ← mul_assoc, tsum_mul_right, htsum_geom]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
          (inv_le_one_of_one_le₀ hr1.le) (by omega)) (div_nonneg hCψ h1r.le)
      exact (mul_le_mul_of_nonneg_left htail_le (by positivity)).trans
        ((by ring : (1 + (s₀ : ℝ)) ^ α * ((Cψ / (1 - r⁻¹)) * (r⁻¹) ^ (s₀ / 2)) =
          ((1 + (s₀ : ℝ)) ^ α * (r⁻¹) ^ (s₀ / 2)) * (Cψ / (1 - r⁻¹))).trans_le
          (mul_le_mul_of_nonneg_right (hB_le s₀) (div_nonneg hCψ h1r.le)))
    rw [Real.rpow_zero, mul_one]
    have hmul_le := mul_le_mul_of_nonneg_left htsum_le (by positivity : 0 ≤ (1 + (s₀ : ℝ)) ^ α)
    rw [← hsum_split.sum_add_tsum_nat_add s₁] at hmul_le
    nlinarith [hpart1, hpart2]

private lemma summable_abs_of_exp_decay {ψ : ℕ → ℝ} {C r : ℝ} (hr1 : 1 < r)
    (hdec : ∀ j : ℕ, |ψ j| ≤ C * r ^ (-(j : ℤ))) : Summable (fun j : ℕ ↦ |ψ j|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun j ↦ by simpa only [zpow_neg, zpow_natCast, inv_pow] using hdec j)
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr1)).mul_left C)
private lemma ae_ar_recursion_of_srd {E : Type*} [MeasurableSpace E] {μ : ℕ → ℤ → Measure E}
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m α : ℝ} (hX : IsShortRangeDependentScalar μ g m α) (T : ℕ)
    {p : ℕ} (a : Fin p → ℝ)
    (hψ_abs : Summable (fun j : ℕ ↦ |armaTransferCoeff (arCharPoly a) 1 j|)) (i : ℤ) :
    let ψ := armaTransferCoeff (arCharPoly a) 1
    ∀ᵐ ω ∂Measure.infinitePi (μ T), causalProcess (causalLinearFunctional ψ (g T) i) i ω =
      causalProcess (g T i) i ω + ∑ j : Fin p, a j *
        causalProcess (causalLinearFunctional ψ (g T) (i - ((j.1 + 1 : ℕ) : ℤ)))
          (i - ((j.1 + 1 : ℕ) : ℤ)) ω := by
  intro ψ; obtain ⟨hm4, _, _, _, hmem_all, _, hB_all, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  obtain ⟨B, _, hB⟩ := hB_all T
  have hm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ m)
  have hM_le (t : ℤ) : eLpNorm (causalProcess (g T t) t) (ENNReal.ofReal m)
      (Measure.infinitePi (μ T)) ≤ ENNReal.ofReal B :=
    (ENNReal.ofReal_toReal (hmem_all T t ()).eLpNorm_ne_top) ▸ ENNReal.ofReal_le_ofReal (hB t ())
  filter_upwards [polyLagFilter_causalLinearProcess_armaTransferCoeff_ae_of_eLpNorm_le hm1
    ENNReal.ofReal_ne_top (C := arCharPoly a) (D := 1)
    (by rw [arCharPoly_coeff_zero]; exact one_ne_zero) hψ_abs (ε := fun t ↦ causalProcess (g T t) t)
    (fun t ↦ (hmem_all T t ()).aestronglyMeasurable) hM_le i] with ω hω
  have hsupp : (arCharPoly a).support ⊆ Finset.range (p + 1) := fun k hk ↦ by
    rw [Finset.mem_range]; by_contra hge; rw [Polynomial.mem_support_iff] at hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [arCharPoly_coeff_succ, dite_eq_right (by omega)] at hk; exact hk rfl
  rw [polyLagFilter_fun_apply, polyLagFilter_eq_sum_of_subset hsupp, polyLagFilter_fun_apply,
    polyLagFilter_one, Finset.sum_range_succ', arCharPoly_coeff_zero, Nat.cast_zero, sub_zero,
    one_smul, ← Fin.sum_univ_eq_sum_range, show ∑ j : Fin p, (arCharPoly a).coeff (j.1 + 1) •
      causalLinearProcess ψ (fun t ↦ causalProcess (g T t) t) (i - ((j.1 + 1 : ℕ) : ℤ)) ω =
      -∑ j : Fin p, a j * causalLinearProcess ψ (fun t ↦ causalProcess (g T t) t)
        (i - ((j.1 + 1 : ℕ) : ℤ)) ω by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [arCharPoly_coeff_succ, dite_eq_left j.isLt, smul_eq_mul, neg_mul]] at hω
  simp_rw [causalProcess_causalLinearFunctional]; linarith

/-- **Recognition of causal finite-order autoregressive processes.** -/
theorem isShortRangeDependent_causalAR {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)] {g : ℕ → ℤ → (ℕ → E) → ℝ}
    {m α : ℝ} (hX : IsShortRangeDependentScalar μ g m α) {p : ℕ} (a : Fin p → ℝ)
    (hroot : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - ∑ j : Fin p, (a j : ℂ) * z ^ (j.1 + 1) ≠ 0) :
    ∃ ψ : ℕ → ℝ, (∃ C ≥ 0, ∃ r > (1 : ℝ), ∀ j : ℕ, |ψ j| ≤ C * r ^ (-(j : ℤ))) ∧
      (∀ (T : ℕ) (i : ℤ), ∀ᵐ ω ∂Measure.infinitePi (μ T),
        causalProcess (causalLinearFunctional ψ (g T) i) i ω = causalProcess (g T i) i ω +
          ∑ j : Fin p, a j * causalProcess (causalLinearFunctional ψ (g T)
            (i - ((j.1 + 1 : ℕ) : ℤ))) (i - ((j.1 + 1 : ℕ) : ℤ)) ω) ∧
      IsShortRangeDependentScalar μ (fun T i ↦ causalLinearFunctional ψ (g T) i) m α := by
  let ψ : ℕ → ℝ := armaTransferCoeff (arCharPoly a) 1
  obtain ⟨Cψ, hCψ, r, hr1, hψ_decay⟩ := exists_exp_decay_armaTransferCoeff_arCharPoly a hroot
  have hψ_abs := summable_abs_of_exp_decay hr1 hψ_decay
  exact ⟨ψ, ⟨Cψ, hCψ, r, hr1, hψ_decay⟩, fun T i ↦ ae_ar_recursion_of_srd hX T a hψ_abs i,
    isShortRangeDependentScalar_causalLinearFunctional hX (fun _ ↦ ψ) (fun _ ↦ hψ_abs)
      ⟨Cψ, hCψ, r, hr1, Eventually.of_forall fun _ ↦ hψ_decay⟩⟩

/-- **Recognition of causal autoregressive processes of bounded order $p_T = O(1)$.** -/
theorem isShortRangeDependent_causalAR_of_bddOrder {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)] {g : ℕ → ℤ → (ℕ → E) → ℝ}
    {m α : ℝ} (hX : IsShortRangeDependentScalar μ g m α) {p : ℕ → ℕ}
    (hp : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp) (a : ∀ T, Fin (p T) → ℝ)
    (ha : ∃ Ca ≥ 0, ∀ᶠ T in atTop, ∀ j : Fin (p T), |a T j| ≤ Ca)
    (hroot_all : ∀ (T : ℕ) (z : ℂ), ‖z‖ ≤ 1 →
      1 - ∑ j : Fin (p T), (a T j : ℂ) * z ^ (j.1 + 1) ≠ 0)
    (hroot_unif : ∃ c₀ > 0, ∀ᶠ T in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 →
      c₀ ≤ ‖1 - ∑ j : Fin (p T), (a T j : ℂ) * z ^ (j.1 + 1)‖) :
    ∃ ψ : ℕ → ℕ → ℝ,
      (∃ C ≥ 0, ∃ r > (1 : ℝ), ∀ᶠ T in atTop, ∀ j : ℕ, |ψ T j| ≤ C * r ^ (-(j : ℤ))) ∧
      (∀ (T : ℕ) (i : ℤ), ∀ᵐ ω ∂Measure.infinitePi (μ T),
        causalProcess (causalLinearFunctional (ψ T) (g T) i) i ω = causalProcess (g T i) i ω +
          ∑ j : Fin (p T), a T j * causalProcess (causalLinearFunctional (ψ T) (g T)
            (i - ((j.1 + 1 : ℕ) : ℤ))) (i - ((j.1 + 1 : ℕ) : ℤ)) ω) ∧
      IsShortRangeDependentScalar μ (fun T i ↦ causalLinearFunctional (ψ T) (g T) i) m α := by
  let ψ : ℕ → ℕ → ℝ := fun T ↦ armaTransferCoeff (arCharPoly (a T)) 1
  have hψ_sum : ∀ T, Summable (fun j : ℕ ↦ |ψ T j|) := fun T ↦ by
    obtain ⟨C, _, r, hr1, hdec⟩ := exists_exp_decay_armaTransferCoeff_arCharPoly (a T) (hroot_all T)
    exact summable_abs_of_exp_decay hr1 hdec
  have hψ_unif := exists_exp_decay_armaTransferCoeff_arCharPoly_of_bdd hp a ha hroot_unif
  exact ⟨ψ, hψ_unif, fun T i ↦ ae_ar_recursion_of_srd hX T (a T) (hψ_sum T) i,
    isShortRangeDependentScalar_causalLinearFunctional hX ψ hψ_sum hψ_unif⟩

/-- **White-noise companion for causal AR($p$) recognition.** -/
theorem isShortRangeDependent_causalAR_whiteNoise {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)] {g : ℕ → ℤ → (ℕ → E) → ℝ}
    {m α : ℝ} (hX : IsShortRangeDependentScalar μ g m α) {σSq : ℕ → ℝ} (hσ : ∀ T, 0 < σSq T)
    (hwn : ∀ T, IsWhiteNoise (fun i ↦ causalProcess (g T i) i) (σSq T) (Measure.infinitePi (μ T)))
    {p : ℕ} (a : Fin p → ℝ)
    (hroot : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - ∑ j : Fin p, (a j : ℂ) * z ^ (j.1 + 1) ≠ 0) :
    ∃ ψ : ℕ → ℝ, (∃ C ≥ 0, ∃ r > (1 : ℝ), ∀ j : ℕ, |ψ j| ≤ C * r ^ (-(j : ℤ))) ∧
      (∀ (T : ℕ) (i : ℤ), ∀ᵐ ω ∂Measure.infinitePi (μ T),
        causalProcess (causalLinearFunctional ψ (g T) i) i ω = causalProcess (g T i) i ω +
          ∑ j : Fin p, a j * causalProcess (causalLinearFunctional ψ (g T)
            (i - ((j.1 + 1 : ℕ) : ℤ))) (i - ((j.1 + 1 : ℕ) : ℤ)) ω) ∧
      (∀ T : ℕ, IsWeaklyStationary (fun i ↦ causalProcess (causalLinearFunctional ψ (g T) i) i)
        (Measure.infinitePi (μ T)) ∧ 0 < autocovariance
          (fun i ↦ causalProcess (causalLinearFunctional ψ (g T) i) i)
          (Measure.infinitePi (μ T)) 0) ∧
      IsShortRangeDependentScalar μ (fun T i ↦ causalLinearFunctional ψ (g T) i) m α := by
  let ψ : ℕ → ℝ := armaTransferCoeff (arCharPoly a) 1
  obtain ⟨Cψ, hCψ, r, hr1, hψ_decay⟩ := exists_exp_decay_armaTransferCoeff_arCharPoly a hroot
  have hψ_abs := summable_abs_of_exp_decay hr1 hψ_decay
  refine ⟨ψ, ⟨Cψ, hCψ, r, hr1, hψ_decay⟩, fun T i ↦ ae_ar_recursion_of_srd hX T a hψ_abs i,
    fun T ↦ ?_, isShortRangeDependentScalar_causalLinearFunctional hX (fun _ ↦ ψ)
      (fun _ ↦ hψ_abs) ⟨Cψ, hCψ, r, hr1, Eventually.of_forall fun _ ↦ hψ_decay⟩⟩
  rw [show (fun i ↦ causalProcess (causalLinearFunctional ψ (g T) i) i) =
    causalLinearProcess ψ (fun i ↦ causalProcess (g T i) i) from
    funext fun i ↦ funext fun ω ↦ causalProcess_causalLinearFunctional ψ (g T) i ω]
  have hws := isWeaklyStationary_causalLinearProcess (hwn T).isWeaklyStationary hψ_abs
  refine ⟨hws, ?_⟩
  rw [hws.autocovariance_zero_eq_variance 0, (hwn T).variance_causalLinearProcess_eq hψ_abs 0]
  have hr2 : (r⁻¹) ^ 2 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hr1) two_ne_zero
  have hsq_sum : Summable (fun j : ℕ ↦ (ψ j) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ by
      have hj : |ψ j| ≤ Cψ * (r⁻¹) ^ j := by
        simpa only [zpow_neg, zpow_natCast, inv_pow] using hψ_decay j
      exact (sq_abs (ψ j)).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) hj 2).trans_eq
        (by ring))) ((summable_geometric_of_lt_one (by positivity) hr2).mul_left (Cψ ^ 2))
  have h0 := hsq_sum.sum_le_tsum {0} (fun j _ ↦ sq_nonneg (ψ j))
  exact mul_pos (hσ T) (lt_of_lt_of_le zero_lt_one
    (by simpa [ψ, armaTransferCoeff_zero, arCharPoly_coeff_zero] using h0))

end CausalLinearFunctional

section Example1

private noncomputable abbrev stdGaussProd : Measure (ℤ → ℝ) :=
  Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1

/-- Independent Gaussian white-noise innovations: $\varepsilon_i = e_i$. -/
def example1LinearNoise (i : ℤ) (ω : ℤ → ℝ) : ℝ := ω i
lemma example1LinearNoise_def (i : ℤ) : example1LinearNoise i = fun ω : ℤ → ℝ ↦ ω i := by rfl
@[simp, grind =] lemma example1LinearNoise_apply (i : ℤ) (ω : ℤ → ℝ) :
    example1LinearNoise i ω = ω i := by rfl

/-- Dependent product-normal white-noise innovations: $\varepsilon_i = e_i e_{i - 1}$. -/
def example1NonlinearNoise (i : ℤ) (ω : ℤ → ℝ) : ℝ := ω i * ω (i - 1)
lemma example1NonlinearNoise_def (i : ℤ) :
    example1NonlinearNoise i = fun ω : ℤ → ℝ ↦ ω i * ω (i - 1) := by rfl
@[simp, grind =] lemma example1NonlinearNoise_apply (i : ℤ) (ω : ℤ → ℝ) :
    example1NonlinearNoise i ω = ω i * ω (i - 1) := by rfl

/-- Alternating white noise: $\varepsilon_{2i} = e_{2i}$, $\varepsilon_{2i+1} = e_{2i+1} e_{2i}$. -/
def example1NonstationaryNoise (i : ℤ) (ω : ℤ → ℝ) : ℝ :=
  if Even i then ω i else ω i * ω (i - 1)
lemma example1NonstationaryNoise_def (i : ℤ) :
    example1NonstationaryNoise i = fun ω : ℤ → ℝ ↦ if Even i then ω i else ω i * ω (i - 1) := by rfl
@[simp, grind =] lemma example1NonstationaryNoise_apply (i : ℤ) (ω : ℤ → ℝ) :
    example1NonstationaryNoise i ω = if Even i then ω i else ω i * ω (i - 1) := by rfl

private lemma memLp_eval_stdGaussProd (i : ℤ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : ℤ → ℝ ↦ ω i) p stdGaussProd :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) p hp).comp_measurePreserving
    (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ gaussianReal 0 1) i)
private lemma integral_comp_eval_stdGaussProd {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal 0 1)) (i : ℤ) :
    ∫ ω, f (ω i) ∂stdGaussProd = ∫ x, f x ∂gaussianReal 0 1 := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℤ ↦ gaussianReal 0 1) i
  have hm := integral_map (μ := stdGaussProd) (φ := fun ω : ℤ → ℝ ↦ ω i)
    (measurable_pi_apply i).aemeasurable (f := f) (by rwa [hmp.map_eq])
  rwa [hmp.map_eq, eq_comm] at hm
private lemma integral_eval_stdGaussProd (i : ℤ) : ∫ ω, ω i ∂stdGaussProd = 0 :=
  (integral_comp_eval_stdGaussProd measurable_id.aestronglyMeasurable i).trans
    integral_id_gaussianReal
private lemma integral_sq_eval_stdGaussProd (i : ℤ) : ∫ ω, (ω i) ^ 2 ∂stdGaussProd = 1 := by
  simpa using (integral_comp_eval_stdGaussProd (f := fun x : ℝ ↦ x ^ 2)
    (measurable_id.pow_const 2).aestronglyMeasurable i).trans
    (TauCeti.Probability.integral_sq_gaussianReal 0 1)
private lemma integral_pow_four_eval_stdGaussProd (i : ℤ) : ∫ ω, (ω i) ^ 4 ∂stdGaussProd = 3 := by
  simpa [integral_comp_eval_stdGaussProd (f := fun x : ℝ ↦ x ^ 4)
    (measurable_id.pow_const 4).aestronglyMeasurable i] using
    TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
private lemma meas_coord {S : Set ℤ} {r : ℤ} (hr : r ∈ S) :
    Measurable[TauCeti.Probability.blockSigma (fun k (x : ℤ → ℝ) ↦ x k) S] (fun ω ↦ ω r) :=
  TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun k (x : ℤ → ℝ) ↦ x k) hr
private lemma indepFun_eval_block (i : ℤ) {S : Set ℤ} (hi : i ∉ S) {f : (ℤ → ℝ) → ℝ}
    (hf : Measurable[TauCeti.Probability.blockSigma (fun r (x : ℤ → ℝ) ↦ x r) S] f) :
    IndepFun (fun ω : ℤ → ℝ ↦ ω i) f stdGaussProd :=
  TauCeti.Probability.indepFun_of_measurable_blockSigma
    ((TauCeti.Probability.iIndepFun_eval_infinitePi _).precomp Subtype.val_injective)
    (fun r _ ↦ measurable_pi_apply r) (Set.disjoint_singleton_left.mpr hi)
    (meas_coord (S := {i}) rfl) hf
private lemma integral_mul_indep_zero (i : ℤ) {S : Set ℤ} (hi : i ∉ S) {f : (ℤ → ℝ) → ℝ}
    (hf : Measurable[TauCeti.Probability.blockSigma (fun r (x : ℤ → ℝ) ↦ x r) S] f) :
    ∫ ω, ω i * f ω ∂stdGaussProd = 0 := by
  rw [(indepFun_eval_block i hi hf).integral_fun_mul_eq_mul_integral
    (measurable_pi_apply i).aestronglyMeasurable
    (hf.mono (TauCeti.Probability.blockSigma_le _ fun r _ ↦ measurable_pi_apply r)
      le_rfl).aestronglyMeasurable, integral_eval_stdGaussProd, zero_mul]

/-- The linear Gaussian innovations $\varepsilon_i = e_i$ form unit-variance weak white noise. -/
theorem isWhiteNoise_example1LinearNoise :
    IsWhiteNoise example1LinearNoise 1 (Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1) := by
  refine ⟨fun i ↦ memLp_eval_stdGaussProd i 2 (by simp), fun i ↦ integral_eval_stdGaussProd i,
    fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [example1LinearNoise_def, variance_eq_sub (memLp_eval_stdGaussProd i 2 (by simp)),
      integral_eval_stdGaussProd]; simpa using integral_sq_eval_stdGaussProd i
  · rw [example1LinearNoise_def, example1LinearNoise_def,
      covariance_eq_sub (memLp_eval_stdGaussProd i 2 (by simp))
        (memLp_eval_stdGaussProd j 2 (by simp)), integral_eval_stdGaussProd,
      integral_eval_stdGaussProd, mul_zero, sub_zero]
    exact integral_mul_indep_zero i (by simp [hij]) (meas_coord (S := {j}) rfl)

/-- The product-normal innovations $\varepsilon_i = e_i e_{i - 1}$ form weak white noise. -/
theorem isWhiteNoise_example1NonlinearNoise :
    IsWhiteNoise example1NonlinearNoise 1 (Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1) := by
  have hmem (i : ℤ) : MemLp (example1NonlinearNoise i) 2 stdGaussProd := by
    simpa [example1NonlinearNoise_def, show (4 : ℝ) / 2 = 2 by norm_num] using
      (eLpNorm_mul_half_le (m := 4) (by norm_num)
        (by simpa using memLp_eval_stdGaussProd i 4 (by simp))
        (by simpa using memLp_eval_stdGaussProd (i - 1) 4 (by simp))).1
  have hmean (i : ℤ) : ∫ ω, example1NonlinearNoise i ω ∂stdGaussProd = 0 :=
    integral_mul_indep_zero i (show i ∉ ({i - 1} : Set ℤ) by simp; omega) (meas_coord rfl)
  have hcov_lt {a b : ℤ} (hab : a < b) :
      cov[example1NonlinearNoise a, example1NonlinearNoise b; stdGaussProd] = 0 := by
    rw [covariance_eq_sub (hmem a) (hmem b), hmean a, hmean b, mul_zero, sub_zero,
      show (fun ω : ℤ → ℝ ↦ (example1NonlinearNoise a * example1NonlinearNoise b) ω) =
        fun ω ↦ ω b * (ω a * ω (a - 1) * ω (b - 1)) by ext ω; simp; ring]
    exact integral_mul_indep_zero b (S := {a, a - 1, b - 1}) (by simp; omega)
      (((meas_coord (by simp)).mul (meas_coord (by simp))).mul (meas_coord (by simp)))
  refine ⟨hmem, hmean, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [variance_eq_sub (hmem i), hmean i]
    have hsq : ∫ ω, (example1NonlinearNoise i ω) ^ 2 ∂stdGaussProd = 1 := by
      simp_rw [example1NonlinearNoise_apply, mul_pow]
      rw [(((TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun (by omega : i ≠ i - 1)).comp
        (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integral_fun_mul_eq_mul_integral
        ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
        ((measurable_pi_apply (i - 1)).pow_const 2).aestronglyMeasurable,
        integral_sq_eval_stdGaussProd, integral_sq_eval_stdGaussProd, mul_one]
    simpa only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      using hsq
  · rcases lt_or_gt_of_ne hij with h | h; · exact hcov_lt h
    · rw [covariance_comm]; exact hcov_lt h

/-- Product-normal fourth cross-moment: $\mathbb{E}[\varepsilon_i^2 \varepsilon_{i-1}^2] = 3$. -/
theorem integral_sq_mul_sq_example1NonlinearNoise (i : ℤ) :
    ∫ ω, (example1NonlinearNoise i ω) ^ 2 * (example1NonlinearNoise (i - 1) ω) ^ 2
      ∂(Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1) = 3 := by
  rw [show (fun ω : ℤ → ℝ ↦ (example1NonlinearNoise i ω) ^ 2 *
      (example1NonlinearNoise (i - 1) ω) ^ 2) =
      fun ω ↦ (ω i) ^ 2 * ((ω (i - 1)) ^ 4 * (ω (i - 2)) ^ 2) by
    ext ω; simp only [example1NonlinearNoise_apply, show i - 1 - 1 = i - 2 by ring]; ring]
  have hind1 : IndepFun (fun ω : ℤ → ℝ ↦ (ω i) ^ 2)
      (fun ω ↦ (ω (i - 1)) ^ 4 * (ω (i - 2)) ^ 2) stdGaussProd :=
    (indepFun_eval_block i (S := {i - 1, i - 2}) (by simp; omega)
      (((meas_coord (by simp)).pow_const 4).mul ((meas_coord (by simp)).pow_const 2))).comp
      (measurable_id.pow_const 2) measurable_id
  have hind2 : IndepFun (fun ω : ℤ → ℝ ↦ (ω (i - 1)) ^ 4) (fun ω ↦ (ω (i - 2)) ^ 2) stdGaussProd :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun (by omega : i - 1 ≠ i - 2)).comp
      (measurable_id.pow_const 4) (measurable_id.pow_const 2)
  rw [hind1.integral_fun_mul_eq_mul_integral
      ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
      (((measurable_pi_apply (i - 1)).pow_const 4).mul
        ((measurable_pi_apply (i - 2)).pow_const 2)).aestronglyMeasurable,
    hind2.integral_fun_mul_eq_mul_integral
      ((measurable_pi_apply (i - 1)).pow_const 4).aestronglyMeasurable
      ((measurable_pi_apply (i - 2)).pow_const 2).aestronglyMeasurable]
  simp [integral_sq_eval_stdGaussProd, integral_pow_four_eval_stdGaussProd]

/-- Alternating innovations form unit-variance weak white noise. -/
theorem isWhiteNoise_example1NonstationaryNoise :
    IsWhiteNoise example1NonstationaryNoise 1
      (Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1) := by
  have heq (i : ℤ) : example1NonstationaryNoise i =
      if Even i then example1LinearNoise i else example1NonlinearNoise i := by
    ext ω; by_cases hi : Even i <;> simp [example1NonstationaryNoise_apply, hi]
  have hmem (i : ℤ) : MemLp (example1NonstationaryNoise i) 2 stdGaussProd := by
    rw [heq i]; split_ifs
    exacts [isWhiteNoise_example1LinearNoise.memLp i, isWhiteNoise_example1NonlinearNoise.memLp i]
  have hmean (i : ℤ) : ∫ ω, example1NonstationaryNoise i ω ∂stdGaussProd = 0 := by
    rw [heq i]; split_ifs
    exacts [isWhiteNoise_example1LinearNoise.integral_eq_zero i,
      isWhiteNoise_example1NonlinearNoise.integral_eq_zero i]
  have hpair {a b : ℤ} (hab : a < b) :
      cov[example1NonstationaryNoise a, example1NonstationaryNoise b; stdGaussProd] = 0 := by
    rw [covariance_eq_sub (hmem a) (hmem b), hmean a, hmean b, mul_zero, sub_zero]
    have hmeas_a : Measurable[TauCeti.Probability.blockSigma (fun r (x : ℤ → ℝ) ↦ x r)
        (Set.Iio b)] (example1NonstationaryNoise a) := by
      rw [heq a]; split_ifs
      exacts [meas_coord (Set.mem_Iio.mpr hab), (meas_coord (Set.mem_Iio.mpr hab)).mul
        (meas_coord (Set.mem_Iio.mpr (by omega : a - 1 < b)))]
    by_cases hb : Even b
    · rw [show (fun ω : ℤ → ℝ ↦ (example1NonstationaryNoise a * example1NonstationaryNoise b) ω) =
        fun ω ↦ ω b * example1NonstationaryNoise a ω by ext ω; simp [hb, mul_comm]]
      exact integral_mul_indep_zero b (by simp) hmeas_a
    · rw [show (fun ω : ℤ → ℝ ↦ (example1NonstationaryNoise a * example1NonstationaryNoise b) ω) =
        fun ω ↦ ω b * (example1NonstationaryNoise a ω * ω (b - 1)) by
        ext ω; simp only [Pi.mul_apply, example1NonstationaryNoise_apply, ite_eq_right hb]; ring]
      exact integral_mul_indep_zero b (by simp)
        (hmeas_a.mul (meas_coord (Set.mem_Iio.mpr (by omega : b - 1 < b))))
  refine ⟨hmem, hmean, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [heq i]; split_ifs
    exacts [isWhiteNoise_example1LinearNoise.variance_eq i,
      isWhiteNoise_example1NonlinearNoise.variance_eq i]
  · rcases lt_or_gt_of_ne hij with h | h; · exact hpair h
    · rw [covariance_comm]; exact hpair h

/-- Fourth moment of `example1NonstationaryNoise` at time `0`: $\mathbb{E}[\varepsilon_0^4] = 3$. -/
theorem integral_pow_four_example1NonstationaryNoise_zero :
    ∫ ω, (example1NonstationaryNoise 0 ω) ^ 4
      ∂(Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1) = 3 := by
  simpa [example1NonstationaryNoise_apply] using integral_pow_four_eval_stdGaussProd 0

/-- Fourth moment of `example1NonstationaryNoise` at time `1`: $\mathbb{E}[\varepsilon_1^4] = 9$. -/
theorem integral_pow_four_example1NonstationaryNoise_one :
    ∫ ω, (example1NonstationaryNoise 1 ω) ^ 4
      ∂(Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1) = 9 := by
  simp_rw [example1NonstationaryNoise_apply, ite_eq_right (by decide : ¬ Even (1 : ℤ)), mul_pow]
  rw [(((TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun
      (by omega : (1 : ℤ) ≠ 1 - 1)).comp (measurable_id.pow_const 4)
      (measurable_id.pow_const 4)).integral_fun_mul_eq_mul_integral
      ((measurable_pi_apply 1).pow_const 4).aestronglyMeasurable
      ((measurable_pi_apply (1 - 1)).pow_const 4).aestronglyMeasurable,
    integral_pow_four_eval_stdGaussProd, integral_pow_four_eval_stdGaussProd]; norm_num

/-- **Causal AR(1) mean zero** under any unit-variance weak white-noise innovation sequence. -/
theorem integral_ar1_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsWhiteNoise ε 1 P) {ρ : ℝ} (hρ : |ρ| < 1)
    (i : ℤ) : ∫ ω, causalLinearProcess (fun j : ℕ ↦ ρ ^ j) ε i ω ∂P = 0 :=
  hε.integral_causalLinearProcess_eq_zero (by
    simpa only [abs_pow] using summable_geometric_of_lt_one (abs_nonneg ρ) hρ) i

/-- **Causal AR(1) autocovariance identity**: $\mathbb{E}[X_i X_{i+k}] = \rho^k / (1 - \rho^2)$. -/
theorem integral_ar1_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsWhiteNoise ε 1 P) {ρ : ℝ} (hρ : |ρ| < 1)
    (i : ℤ) (k : ℕ) : ∫ ω, causalLinearProcess (fun j : ℕ ↦ ρ ^ j) ε i ω *
      causalLinearProcess (fun j : ℕ ↦ ρ ^ j) ε (i + (k : ℤ)) ω ∂P = ρ ^ k / (1 - ρ ^ 2) := by
  have hsum_abs : Summable (fun j : ℕ ↦ |ρ ^ j|) := by
    simpa only [abs_pow] using summable_geometric_of_lt_one (abs_nonneg ρ) hρ
  have hρ2 : ρ ^ 2 < 1 := by simpa [sq_abs, sq] using mul_self_lt_mul_self (abs_nonneg ρ) hρ
  let X : ℤ → Ω → ℝ := causalLinearProcess (fun j : ℕ ↦ ρ ^ j) ε
  let S : ℕ → ℤ → Ω → ℝ := fun N t ω ↦ ∑ j ∈ Finset.range N, ρ ^ j * ε (t - (j : ℤ)) ω
  have hX_mem (t : ℤ) : MemLp (X t) 2 P := hε.memLp_causalLinearProcess hsum_abs t
  have hS_mem (N : ℕ) (t : ℤ) : MemLp (S N t) 2 P := by
    rw [show S N t = ∑ j ∈ Finset.range N, fun ω ↦ ρ ^ j * ε (t - (j : ℤ)) ω by ext ω; simp [S]]
    exact memLp_finsetSum' (Finset.range N) fun j _ ↦ (hε.memLp _).const_mul _
  have hbound (r : ℤ) : eLpNorm (ε r) 2 P ≤ ENNReal.ofReal 1 := by
    rw [eLpNorm_two_eq_ofReal_sqrt (hε.memLp r), hε.integral_sq_eq r, Real.sqrt_one]
  have hS_L2 := tendsto_toLp_partialSum_causalLinearProcess hε.memLp zero_le_one hbound hsum_abs
    hX_mem hS_mem
  have hinner_lim := tendsto_integral_mul_of_toLp (hX_mem i) (hX_mem (i + (k : ℤ)))
    (fun N ↦ hS_mem N i) (fun N ↦ hS_mem (N + k) (i + (k : ℤ))) (hS_L2 i)
    ((hS_L2 (i + (k : ℤ))).comp (tendsto_add_atTop_nat k))
  have hS_prod (N : ℕ) : ∫ ω, S N i ω * S (N + k) (i + (k : ℤ)) ω ∂P =
      ρ ^ k * ∑ j ∈ Finset.range N, (ρ ^ 2) ^ j := by
    dsimp only [S]; rw [integral_partialSum_mul_eq hε.memLp (fun j ↦ ρ ^ j) N (N + k) i
      (i + (k : ℤ)), Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_eq_single (j + k)]
    · rw [show i + (k : ℤ) - ((j + k : ℕ) : ℤ) = i - (j : ℤ) by push_cast; ring,
        show (fun ω ↦ ε (i - (j : ℤ)) ω * ε (i - (j : ℤ)) ω) = fun ω ↦ (ε (i - (j : ℤ)) ω) ^ 2 by
          ext ω; ring, hε.integral_sq_eq, mul_one, pow_add, ← pow_mul, mul_comm 2 j, pow_mul]; ring
    · exact fun l _ _ ↦ by rw [hε.integral_mul_eq_zero (by omega), mul_zero]
    · exact fun hnot ↦ by rw [Finset.mem_range] at hj hnot; omega
  rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one (sq_nonneg ρ) hρ2]
  exact tendsto_nhds_unique (by simpa only [hS_prod] using hinner_lim)
    ((summable_geometric_of_lt_one (sq_nonneg ρ) hρ2).hasSum.tendsto_sum_nat.const_mul (ρ ^ k))

/-- Positive witness: i.i.d. standard Gaussian coordinates are $(4, 2)$-short range dependent. -/
theorem isShortRangeDependentScalar_stdGaussian_witness :
    IsShortRangeDependentScalar (fun _ _ ↦ gaussianReal 0 1) (fun _ _ u ↦ u 0) 4 2 := by
  have heLp_eq (i : ℤ) : eLpNorm (causalProcess (fun u : ℕ → ℝ ↦ u 0) i) (ENNReal.ofReal 4)
      stdGaussProd = eLpNorm (id : ℝ → ℝ) (ENNReal.ofReal 4) (gaussianReal 0 1) := by
    rw [show causalProcess (fun u : ℕ → ℝ ↦ u 0) i = id ∘ Function.eval i by ext ω; simp]
    exact eLpNorm_comp_measurePreserving (aestronglyMeasurable_id (μ := gaussianReal 0 1))
      (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ gaussianReal 0 1) i) (p := ENNReal.ofReal 4)
  have hmem_i (i : ℤ) :
      MemLp (causalProcess (fun u : ℕ → ℝ ↦ u 0) i) (ENNReal.ofReal 4) stdGaussProd := by
    simpa only [causalProcess_def, Nat.cast_zero, sub_zero, show ENNReal.ofReal 4 = 4 by norm_num]
      using memLp_eval_stdGaussProd i 4 (by simp)
  set C0 : ℝ := (eLpNorm (id : ℝ → ℝ) (ENNReal.ofReal 4) (gaussianReal 0 1)).toReal
  rw [isShortRangeDependentScalar_iff, isMediumRangeDependent_iff]
  refine ⟨le_rfl, by norm_num, le_rfl, fun _ _ _ ↦ measurable_pi_apply 0, fun _ i _ ↦ hmem_i i,
    fun _ i _ ↦ by simpa [causalProcess_apply] using integral_eval_stdGaussProd i,
    fun _ ↦ ⟨C0, ENNReal.toReal_nonneg, fun i _ ↦ le_of_eq (congrArg ENNReal.toReal (heLp_eq i))⟩,
    ⟨C0, ENNReal.toReal_nonneg, Eventually.of_forall fun _ i _ ↦
      le_of_eq (congrArg ENNReal.toReal (heLp_eq i))⟩,
    ⟨2 * C0, by positivity, Eventually.of_forall fun _ ↦ ⟨fun l ↦
      bddAbove_range_physDepCoeff_of_eLpNorm_le (by norm_num) (fun _ _ ↦ measurable_pi_apply 0)
        (C := C0) (fun i _ ↦ ⟨hmem_i i, le_of_eq (congrArg ENNReal.toReal (heLp_eq i))⟩) (l : ℤ),
      fun k ↦ ?_⟩⟩⟩
  have hzero_pos {l : ℕ} (hl : 0 < l) : supPhysDepCoeff (fun _ (_ : Unit) (u : ℕ → ℝ) ↦ u 0)
      (fun _ ↦ gaussianReal 0 1) (ENNReal.ofReal 4) (l : ℤ) = 0 := by
    rw [supPhysDepCoeff_def]
    refine le_antisymm (csSup_le ⟨_, ⟨(0, ()), rfl⟩⟩ fun _ ⟨⟨i, _⟩, h⟩ ↦ h ▸ le_of_eq ?_)
      (Real.sSup_nonneg fun _ ⟨_, h⟩ ↦ h ▸ physDepCoeff_nonneg _ _ _ _ _)
    change physDepCoeff (fun u : ℕ → ℝ ↦ u 0) (fun _ ↦ gaussianReal 0 1) (ENNReal.ofReal 4) i l = 0
    rw [physDepCoeff_def, show (fun w : (ℤ → ℝ) × (ℤ → ℝ) ↦
        causalProcess (fun u : ℕ → ℝ ↦ u 0) i w.1 -
          coupledCausalProcess (fun u : ℕ → ℝ ↦ u 0) i (l : ℤ) w) = 0 by
      ext w; simp [Function.update_of_ne (by omega : i ≠ i - (l : ℤ))],
      eLpNorm_zero, ENNReal.toReal_zero]
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun l hl ↦ hzero_pos (by
      simp only [Finset.mem_singleton] at hl; omega), ?_⟩
  rw [Real.rpow_zero, mul_one, tsum_eq_single 0 fun l hl ↦ hzero_pos (by omega), add_zero]
  cases k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Real.one_rpow, one_mul, supPhysDepCoeff_def]
    refine csSup_le ⟨_, ⟨(0, ()), rfl⟩⟩ fun _ ⟨⟨i, _⟩, h⟩ ↦ h ▸ ?_
    exact (physDepCoeff_le_two_mul_eLpNorm (measurable_pi_apply 0) (by norm_num) (hmem_i i)
      0).trans_eq (congrArg (fun x ↦ 2 * ENNReal.toReal x) (heLp_eq i))
  | succ k => rw [hzero_pos (Nat.succ_pos k), mul_zero]; positivity

/-- Negative witness: the constant process $X_i = 1$ fails zero-mean medium range dependence. -/
theorem not_isMediumRangeDependent_const_one :
    ¬ IsMediumRangeDependent (ι := fun _ ↦ Unit) (fun _ _ ↦ gaussianReal 0 1)
      (fun _ _ _ _ ↦ (1 : ℝ)) 4 2 0 := by
  intro h; have h1 := (isMediumRangeDependent_iff.mp h).2.2.2.2.2.1 0 0 ()
  simp [causalProcess_apply] at h1

end Example1
end Papers.arxiv_2110_14067
