/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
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

public import Papers.arxiv_2110_14067.LagWindowPluginRate
public import Papers.arxiv_2110_14067.PluginVarianceEstimators

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Consistent Variance Estimation for Sample Autocovariances and Autocorrelations

Establishes uniform stochastic convergence rates (Lemma 4(i)–(ii)) of the plug-in lag-window
covariance estimators `sampleAutocovVarEst` and `sampleAutocorrVarEst` for sample autocovariances
and sample autocorrelations of non-stationary short-range dependent time series under
`arXiv:2110.14067`.

## Main declarations

* `Papers.«arxiv-2110.14067».consistentVariance_autocov`: Lemma 4(i) (`\eqref{eq.sigmaX}`).
* `Papers.«arxiv-2110.14067».consistentVariance_autocorr`: Lemma 4(ii) (`\eqref{eq.sigmaCorr}`).

## Source correspondence

Corresponds to `Arxiv.tex` (`arXiv:2110.14067`):
* `\label{lemma.consistent_variance}` parts (i)–(ii) (`\label{eq.sigmaX}`, `\label{eq.sigmaCorr}`,
  `Arxiv.tex:722-763`, proof `1774-1992`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

/-- **Lemma 4(i)** (`\label{lemma.consistent_variance}`, `\eqref{eq.sigmaX}`): uniform stochastic
convergence rate of the plug-in lag-window covariance estimator `sampleAutocovVarEst` for sample
autocovariances over nonempty lag sets `ℋ T ⊆ {0, ..., d T}`. -/
theorem consistentVariance_autocov {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) {m αX βX αs αl : ℝ}
    (hm : 8 ≤ m) (hαX : 2 < αX) (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (d : ℕ → ℕ) (hd_pos : ∀ᶠ T in atTop, 1 ≤ d T)
    (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (ℋ : ℕ → Finset ℕ) (hℋ_ne : ∀ T, (ℋ T).Nonempty)
    (hℋ_le : ∀ T, ∀ j ∈ ℋ T, j ≤ d T)
    (hexp : GaussianApproxExponentCond m αX βX βX αs αl) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ (ℋ T ×ˢ ℋ T).sup' ((hℋ_ne T).product (hℋ_ne T)) fun p ↦
        |sampleAutocovVarEst K (k T) (fun i ↦ causalProcess (g T i) i ω) T p.1 p.2 -
          normalizedSumCovMatrix (Measure.infinitePi (μ T))
            (fun i (j : ℕ) ω' ↦ causalProcess (g T i) i ω' *
                causalProcess (g T (i - (j : ℤ))) (i - (j : ℤ)) ω' -
              autocovariance (fun r ↦ causalProcess (g T r) r)
                (Measure.infinitePi (μ T)) (j : ℤ)) T p.1 p.2|)
      (fun T ↦ kernelBiasRate αX (k T) * (T : ℝ) ^ (αX * βX) +
        k T * (T : ℝ) ^ (8 * βX / m + αX * βX - 1 / 2)) := by
  have hβX : 0 ≤ βX := nonneg_exponent_of_pos_nat_bound hd_pos hd
  obtain ⟨_, _, _, _, _, hmean_all, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  obtain ⟨Cd, hCd, hd_ev⟩ := hd
  have hcard_d : ∃ Cs ≥ 0, ∀ᶠ T in atTop,
      ((Finset.univ : Finset (Fin (d T + 1))).card : ℝ) ≤ Cs * (T : ℝ) ^ βX :=
    ⟨Cd + 1, by linarith, ((eventually_ge_atTop 1).and hd_ev).mono fun T ⟨hT1, hdT⟩ ↦ by
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      have h1 : (1 : ℝ) ≤ (T : ℝ) ^ βX := Real.one_le_rpow (by exact_mod_cast hT1) hβX
      nlinarith⟩
  let gZ : ∀ T, ℤ → Fin (d T + 1) → (ℕ → E) → ℝ := fun T i r ↦
    quadraticCombFunctional (g T) (μ T) (d T) (autocovSingleWeight (d T) r.1) i
  have hmrd_Z : IsMediumRangeDependent μ gZ (m / 2) (αX - 1) (αX * βX) :=
    isMediumRangeDependent_quadraticLinearComb (ι := fun T ↦ Fin (d T + 1))
      hm hαX hβX hX d ⟨Cd, hCd, hd_ev⟩ (fun T r ↦ autocovSingleWeight (d T) r.1)
      ⟨1, zero_le_one, Eventually.of_forall fun T r ↦
        (sum_sq_autocovSingleWeight_le_one (d T) r.1).trans_eq (one_pow 2).symm⟩
  have hZ_eq (T : ℕ) (r : Fin (d T + 1)) (i : ℤ) (ω : ℤ → E) :
      causalProcess (gZ T i r) i ω =
        causalProcess (g T i) i ω * causalProcess (g T (i - (r.1 : ℤ))) (i - (r.1 : ℤ)) ω -
          autocovariance (fun t ↦ causalProcess (g T t) t) (Measure.infinitePi (μ T)) (r.1 : ℤ) :=
    causalProcess_quadraticCombFunctional_autocovSingleWeight (Nat.lt_succ_iff.mp r.isLt)
      (hstat T) (hmean_all T 0 ()) i ω
  let σ : ℕ → ℕ → ℝ := fun T j ↦
    autocovariance (fun t ↦ causalProcess (g T t) t) (Measure.infinitePi (μ T)) (j : ℤ)
  let Zh : ∀ T, ℤ → Fin (d T + 1) → (ℤ → E) → ℝ := fun T i r ω ↦
    causalProcess (g T i) i ω * causalProcess (g T (i - (r.1 : ℤ))) (i - (r.1 : ℤ)) ω -
      sampleAutocovLag (fun t ↦ causalProcess (g T t) t ω) T r.1
  let M_σ : ∀ T, (ℤ → E) → ℝ := fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty
    fun r : Fin (d T + 1) ↦ |sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T r.1 - σ T r.1|
  have hMσ_O := isBigOProb_sup'_sampleAutocovLag_sub hm hαX hβX hX hstat d ⟨Cd, hCd, hd_ev⟩
  let L_K : ∀ T, Fin (d T + 1) × Fin (d T + 1) → (ℤ → E) → ℝ := fun T q ω ↦
    ∑ i₁ ∈ Finset.Icc (q.1.1 + 1) T,
      (∑ i₂ ∈ Finset.Icc (q.2.1 + 1) T, K (((i₁ : ℝ) - (i₂ : ℝ)) / k T)) *
        causalProcess (gZ T (i₁ : ℤ) q.1) (i₁ : ℤ) ω
  let M_L : ∀ T, (ℤ → E) → ℝ := fun T ω ↦
    Finset.univ.sup' Finset.univ_nonempty fun q : Fin (d T + 1) × Fin (d T + 1) ↦ |L_K T q ω|
  obtain ⟨Clin, hClin, hlin_ev⟩ := mediumRangeDependent_linearComb_bound hmrd_Z
  set C_K : ℝ := 2 * (1 + ∫ x in Set.Ioi (0 : ℝ), K x)
  have hCK_nn : 0 ≤ C_K := mul_nonneg zero_le_two
    (add_nonneg zero_le_one (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ hK.nonneg _))
  have hrow_le {T : ℕ} (hk1 : 1 ≤ k T) (a : ℕ) (i₁ : ℤ) :
      ∑ i₂ ∈ Finset.Icc (a + 1) T, K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) ≤ C_K * k T := by
    have himg : ∑ i₂ ∈ Finset.Icc (a + 1) T, K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) =
        ∑ z ∈ (Finset.Icc (a + 1) T).image (Nat.cast : ℕ → ℤ),
          K (((i₁ : ℝ) - (z : ℝ)) / k T) := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.cast_injective h]; simp
    rw [himg]
    exact (hK.sum_div_le_two_mul_tsum (zero_lt_one.trans_le hk1) _ i₁).trans
      (two_mul_tsum_kernel_le hK hk1)
  have hLK_lp : ∀ᶠ T in atTop, ∀ q ∈ (Finset.univ : Finset (Fin (d T + 1) × Fin (d T + 1))),
      eLpNorm (L_K T q) (ENNReal.ofReal (m / 2)) (Measure.infinitePi (μ T)) ≤
        ENNReal.ofReal ((Clin * C_K) * |k T * (T : ℝ) ^ (αX * βX + 1 / 2)|) := by
    filter_upwards [eventually_ge_atTop 1, hk.eventually_ge_atTop 1, hlin_ev] with
      T hT1 hk1 hlinT q _
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
    set b₁ : ℕ := min q.1.1 T
    let w : ℤ → ℝ := fun i₁ ↦ if (b₁ : ℤ) + 1 ≤ i₁ then
      ∑ i₂ ∈ Finset.Icc (q.2.1 + 1) T, K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) else 0
    have hLK_eq : L_K T q = ∑ i₁ ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        fun ω ↦ w i₁ * causalProcess (gZ T i₁ q.1) i₁ ω := by
      ext ω; simp only [L_K, Finset.sum_apply, w]
      rw [show Finset.Icc (q.1.1 + 1) T = Finset.Icc (b₁ + 1) T by
        ext r; simp only [Finset.mem_Icc, b₁]; omega]
      simp_rw [← Int.cast_natCast (R := ℝ)]
      rw [sum_Icc_nat_eq_int (b₁ + 1) T (fun z₁ ↦
        (∑ i₂ ∈ Finset.Icc (q.2.1 + 1) T, K (((z₁ : ℝ) - ((i₂ : ℤ) : ℝ)) / k T)) *
          causalProcess (gZ T z₁ q.1) z₁ ω), Nat.cast_add, Nat.cast_one,
        show Finset.Icc ((b₁ : ℤ) + 1) (T : ℤ) =
          (Finset.Icc (1 : ℤ) (T : ℤ)).filter (fun i₁ ↦ (b₁ : ℤ) + 1 ≤ i₁) by
          ext i₁; simp only [Finset.mem_Icc, Finset.mem_filter]; omega, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i₁ _ ↦ by split_ifs <;> ring
    have hw_sq : Real.sqrt (∑ i₁ ∈ Finset.Icc (1 : ℤ) (T : ℤ), (w i₁) ^ 2) ≤
        C_K * k T * Real.sqrt (T : ℝ) := by
      have hle : ∑ i₁ ∈ Finset.Icc (1 : ℤ) (T : ℤ), (w i₁) ^ 2 ≤ (T : ℝ) * (C_K * k T) ^ 2 := by
        refine (Finset.sum_le_sum (g := fun _ ↦ (C_K * k T) ^ 2) fun i₁ _ ↦ ?_).trans_eq ?_
        · dsimp only [w]; split_ifs
          · exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ hK.nonneg _)
              (hrow_le hk1 q.2.1 i₁) 2
          · rw [zero_pow two_ne_zero]; positivity
        · rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
            show (T : ℤ) + 1 - 1 = (T : ℤ) by ring, Int.toNat_natCast]
      exact (Real.sqrt_le_sqrt hle).trans_eq (by
        rw [Real.sqrt_mul (Nat.cast_nonneg T), Real.sqrt_sq (mul_nonneg hCK_nn (by linarith))]
        ring)
    have hmem_sum : MemLp (L_K T q) (ENNReal.ofReal (m / 2)) (Measure.infinitePi (μ T)) := by
      rw [hLK_eq]
      exact memLp_finsetSum' _ fun i₁ _ ↦
        (isMediumRangeDependent_iff.mp hmrd_Z |>.2.2.2.2.1 T i₁ q.1).const_mul (w i₁)
    rw [← ENNReal.ofReal_toReal hmem_sum.eLpNorm_ne_top]
    refine ENNReal.ofReal_le_ofReal (((hLK_eq ▸ hlinT q.1 w).trans (mul_le_mul_of_nonneg_left
      hw_sq (mul_nonneg hClin (Real.rpow_nonneg hT_pos.le _)))).trans_eq ?_)
    rw [abs_of_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hT_pos _)), Real.sqrt_eq_rpow,
      show Clin * (T : ℝ) ^ (αX * βX) * (C_K * k T * (T : ℝ) ^ (1 / 2 : ℝ)) =
        Clin * C_K * (k T * ((T : ℝ) ^ (αX * βX) * (T : ℝ) ^ (1 / 2 : ℝ))) by ring,
      ← Real.rpow_add hT_pos]
  have hML_sup := isBigOProb_sup'_of_eLpNorm_le (fun _ ↦ Finset.univ_nonempty)
    (ENNReal.ofReal_ne_zero_iff.mpr (by linarith : 0 < m / 2)) ENNReal.ofReal_ne_top
    (mul_nonneg hClin hCK_nn) hLK_lp
  have hML_O : IsBigOProb (fun T ↦ Measure.infinitePi (μ T)) M_L
      (fun T ↦ k T * (T : ℝ) ^ (αX * βX + 4 * βX / m + 1 / 2)) := by
    refine isBigOProb_of_rate_const_mul hML_sup
      (Real.rpow_pos_of_pos (by linarith : 0 < Cd + 1) (4 / m)) ?_
    filter_upwards [eventually_ge_atTop 1, hk.eventually_ge_atTop 1, hd_ev] with T hT1 hk1 hdT
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
    rw [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ m / 2),
      show (1 : ℝ) / (m / 2) = 2 / m by field_simp [show m ≠ 0 by linarith],
      abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      abs_of_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hT_pos _)),
      abs_of_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hT_pos _))]
    have h1 : (1 : ℝ) ≤ (T : ℝ) ^ βX := Real.one_le_rpow (by exact_mod_cast hT1) hβX
    have hc_le :
        (((Finset.univ : Finset (Fin (d T + 1) × Fin (d T + 1))).card : ℕ) : ℝ) ≤
          ((Cd + 1) * (T : ℝ) ^ βX) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow, Nat.cast_add,
        Nat.cast_one]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have hpow : (((Finset.univ : Finset (Fin (d T + 1) × Fin (d T + 1))).card : ℕ) : ℝ) ^
        (2 / m) ≤ (Cd + 1) ^ (4 / m) * (T : ℝ) ^ (4 * βX / m) := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hc_le (by positivity)).trans_eq ?_
      rw [← Real.rpow_natCast (_ * _), ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        Real.mul_rpow (by linarith) (Real.rpow_nonneg hT_pos.le _), ← Real.rpow_mul hT_pos.le]
      congr 2 <;> ring
    refine (mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (by linarith) (Real.rpow_nonneg hT_pos.le _))).trans_eq ?_
    rw [show (Cd + 1) ^ (4 / m) * (T : ℝ) ^ (4 * βX / m) *
          (k T * (T : ℝ) ^ (αX * βX + 1 / 2)) =
        (Cd + 1) ^ (4 / m) * (k T * ((T : ℝ) ^ (4 * βX / m) *
          (T : ℝ) ^ (αX * βX + 1 / 2))) by ring, ← Real.rpow_add hT_pos]
    congr 3; ring
  have hexp_16 : 2 * αX * βX + 6 * βX / m - 1 ≤ 8 * βX / m + αX * βX - 1 / 2 := by
    have h16 := hexp.sixteen_sum_lt_one; have hdiv : 0 ≤ βX / m := div_nonneg hβX (by linarith)
    have hprod : 0 ≤ αX * βX := mul_nonneg (by linarith) hβX
    rw [mul_div_assoc] at h16 ⊢; rw [mul_div_assoc]; linarith
  have h_lin_term : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ 2 * ((T : ℝ)⁻¹ * (M_σ T ω * M_L T ω)))
      (fun T ↦ kernelBiasRate αX (k T) * (T : ℝ) ^ (αX * βX) +
        k T * (T : ℝ) ^ (8 * βX / m + αX * βX - 1 / 2)) := by
    have hinv : IsBigOProb (fun T ↦ Measure.infinitePi (μ T)) (fun (T : ℕ) _ ↦ (T : ℝ)⁻¹)
        (fun T ↦ (T : ℝ) ^ (-(1 : ℝ))) :=
      isBigOProb_of_const_bound one_pos ((eventually_ge_atTop 1).mono fun T hT1 _ ↦ by
        rw [Real.rpow_neg_one, one_mul])
    have hmul1 := isBigOProb_mul hMσ_O hML_O
    have hmul2 := isBigOProb_mono (r₂ := fun T ↦ k T * (T : ℝ) ^ (2 * αX * βX + 6 * βX / m - 1))
      (isBigOProb_mul hinv hmul1)
      (((eventually_ge_atTop 1).and (hk.eventually_ge_atTop 1)).mono fun T ⟨hT1, hk1⟩ ↦ by
        have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
        rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hT_pos _)
            (mul_pos (Real.rpow_pos_of_pos hT_pos _)
              (mul_pos (by linarith) (Real.rpow_pos_of_pos hT_pos _)))),
          abs_of_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hT_pos _)),
          show (T : ℝ) ^ (-(1 : ℝ)) * ((T : ℝ) ^ (αX * βX + 2 * βX / m - 1 / 2) *
              (k T * (T : ℝ) ^ (αX * βX + 4 * βX / m + 1 / 2))) =
            k T * ((T : ℝ) ^ (-(1 : ℝ)) * (T : ℝ) ^ (αX * βX + 2 * βX / m - 1 / 2) *
              (T : ℝ) ^ (αX * βX + 4 * βX / m + 1 / 2)) by ring,
          ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
        exact le_of_eq (by congr 2; ring))
    exact isBigOProb_le_covRate hk hexp_16 (isBigOProb_const_mul 2 hmul2)
  have h_sq_term : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ C_K * ((T : ℝ)⁻¹ * k T * ((T : ℝ) * (M_σ T ω * M_σ T ω))))
      (fun T ↦ kernelBiasRate αX (k T) * (T : ℝ) ^ (αX * βX) +
        k T * (T : ℝ) ^ (8 * βX / m + αX * βX - 1 / 2)) := by
    have hT_O : IsBigOProb (fun T ↦ Measure.infinitePi (μ T)) (fun (T : ℕ) _ ↦ (T : ℝ))
        (fun T ↦ (T : ℝ) ^ (1 : ℝ)) :=
      isBigOProb_of_const_bound one_pos
        (Eventually.of_forall fun _ _ ↦ by rw [Real.rpow_one, one_mul])
    have hTM2 := isBigOProb_rpow_mul_rpow (le_of_eq (by ring) :
      1 + ((αX * βX + 2 * βX / m - 1 / 2) + (αX * βX + 2 * βX / m - 1 / 2)) ≤
        2 * αX * βX + 4 * βX / m) hT_O
      (isBigOProb_rpow_mul_rpow le_rfl hMσ_O hMσ_O)
    refine isBigOProb_le_covRate hk ?_
      (isBigOProb_const_mul C_K (isBigOProb_inv_T_mul_k hk hTM2))
    have hdiv : 0 ≤ βX / m := div_nonneg hβX (by linarith)
    rw [mul_div_assoc, mul_div_assoc] at hexp_16 ⊢; linarith
  have hD_int_O : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ (Finset.univ ×ˢ Finset.univ).sup'
        (Finset.univ_nonempty.product Finset.univ_nonempty) fun q : Fin (d T + 1) × Fin (d T + 1) ↦
          |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (q.1.1 + 1) T, ∑ i₂ ∈ Finset.Icc (q.2.1 + 1) T,
              K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
                (Zh T (i₁ : ℤ) q.1 ω * Zh T (i₂ : ℤ) q.2 ω -
                  causalProcess (gZ T (i₁ : ℤ) q.1) (i₁ : ℤ) ω *
                    causalProcess (gZ T (i₂ : ℤ) q.2) (i₂ : ℤ) ω)|)
      (fun T ↦ kernelBiasRate αX (k T) * (T : ℝ) ^ (αX * βX) +
        k T * (T : ℝ) ^ (8 * βX / m + αX * βX - 1 / 2)) := by
    refine isBigOProb_of_le_eventually (isBigOProb_add h_lin_term h_sq_term)
      ((hk.eventually_ge_atTop 1).mono fun T hk1 ↦ Eventually.of_forall fun ω ↦ ?_)
    have hMσ_nn : 0 ≤ M_σ T ω := sup'_nonneg_of Finset.univ_nonempty fun _ _ ↦ abs_nonneg _
    have hML_nn : 0 ≤ M_L T ω := sup'_nonneg_of Finset.univ_nonempty fun _ _ ↦ abs_nonneg _
    rw [abs_of_nonneg (sup'_nonneg_of _ fun _ _ ↦ abs_nonneg _),
      abs_of_nonneg (add_nonneg (mul_nonneg zero_le_two
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) (mul_nonneg hMσ_nn hML_nn)))
        (mul_nonneg hCK_nn (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
          (by linarith)) (mul_nonneg (Nat.cast_nonneg T) (mul_nonneg hMσ_nn hMσ_nn)))))]
    refine Finset.sup'_le _ _ fun q _ ↦ ?_
    set δ₁ : ℝ := sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T q.1.1 - σ T q.1.1
    set δ₂ : ℝ := sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T q.2.1 - σ T q.2.1
    have hδ₁ : |δ₁| ≤ M_σ T ω := Finset.le_sup'
      (f := fun r : Fin (d T + 1) ↦
        |sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T r.1 - σ T r.1|)
      (Finset.mem_univ q.1)
    have hδ₂ : |δ₂| ≤ M_σ T ω := Finset.le_sup'
      (f := fun r : Fin (d T + 1) ↦
        |sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T r.1 - σ T r.1|)
      (Finset.mem_univ q.2)
    have halg : (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (q.1.1 + 1) T, ∑ i₂ ∈ Finset.Icc (q.2.1 + 1) T,
          K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
            (Zh T (i₁ : ℤ) q.1 ω * Zh T (i₂ : ℤ) q.2 ω -
              causalProcess (gZ T (i₁ : ℤ) q.1) (i₁ : ℤ) ω *
                causalProcess (gZ T (i₂ : ℤ) q.2) (i₂ : ℤ) ω) =
        (T : ℝ)⁻¹ * (-δ₂ * L_K T q ω - δ₁ * L_K T (q.2, q.1) ω +
          δ₁ * δ₂ * ∑ i₁ ∈ Finset.Icc (q.1.1 + 1) T,
            ∑ i₂ ∈ Finset.Icc (q.2.1 + 1) T, K (((i₁ : ℝ) - (i₂ : ℝ)) / k T)) := by
      congr 1
      have hterm2 : ∑ i₁ ∈ Finset.Icc (q.1.1 + 1) T, ∑ i₂ ∈ Finset.Icc (q.2.1 + 1) T,
          K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) * causalProcess (gZ T (i₂ : ℤ) q.2) (i₂ : ℤ) ω =
          L_K T (q.2, q.1) ω := by
        dsimp only [L_K]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [show ((i₁ : ℝ) - (i₂ : ℝ)) / k T = -(((i₂ : ℝ) - (i₁ : ℝ)) / k T) by ring, hK.symm]
      have hlhs1 : L_K T q ω =
          ∑ i₁ ∈ Finset.Icc (q.1.1 + 1) T, ∑ i₂ ∈ Finset.Icc (q.2.1 + 1) T,
            K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) * causalProcess (gZ T (i₁ : ℤ) q.1) (i₁ : ℤ) ω := by
        dsimp only [L_K]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
      rw [← hterm2, hlhs1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [hZ_eq T q.1 (i₁ : ℤ) ω, hZ_eq T q.2 (i₂ : ℤ) ω]
      dsimp only [Zh, δ₁, δ₂, σ]; ring
    have hKsum : ∑ i₁ ∈ Finset.Icc (q.1.1 + 1) T, ∑ i₂ ∈ Finset.Icc (q.2.1 + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) ≤ (T : ℝ) * (C_K * k T) := by
      have hK1 : ∑ i₁ ∈ Finset.Icc (q.1.1 + 1) T, ∑ i₂ ∈ Finset.Icc (q.2.1 + 1) T,
          K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) ≤ ∑ _i₁ ∈ Finset.Icc (q.1.1 + 1) T, (C_K * k T) :=
        Finset.sum_le_sum fun i₁ _ ↦ hrow_le hk1 q.2.1 (i₁ : ℤ)
      refine hK1.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hCK_nn (zero_le_one.trans hk1))
      exact_mod_cast (show (Finset.Icc (q.1.1 + 1) T).card ≤ T by rw [Nat.card_Icc]; omega)
    have hL1 : |L_K T q ω| ≤ M_L T ω :=
      Finset.le_sup' (f := fun r ↦ |L_K T r ω|) (Finset.mem_univ q)
    have hL2 : |L_K T (q.2, q.1) ω| ≤ M_L T ω :=
      Finset.le_sup' (f := fun r ↦ |L_K T r ω|) (Finset.mem_univ (q.2, q.1))
    rw [halg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))]
    have htri : |-δ₂ * L_K T q ω - δ₁ * L_K T (q.2, q.1) ω +
        δ₁ * δ₂ * ∑ i₁ ∈ Finset.Icc (q.1.1 + 1) T,
          ∑ i₂ ∈ Finset.Icc (q.2.1 + 1) T, K (((i₁ : ℝ) - (i₂ : ℝ)) / k T)| ≤
        2 * (M_σ T ω * M_L T ω) + (M_σ T ω * M_σ T ω) * ((T : ℝ) * (C_K * k T)) := by
      refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
      rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hK.nonneg _)]
      linarith [mul_le_mul hδ₂ hL1 (abs_nonneg _) hMσ_nn,
        mul_le_mul hδ₁ hL2 (abs_nonneg _) hMσ_nn,
        mul_le_mul (mul_le_mul hδ₁ hδ₂ (abs_nonneg _) hMσ_nn) hKsum
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hK.nonneg _)
          (mul_nonneg hMσ_nn hMσ_nn)]
    exact (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (Nat.cast_nonneg T))).trans_eq (by ring)
  have hcov_fin := isBigOProb_plugin_cov_of_interior hK hk hm hmrd_Z hcard_d (fun _ r ↦ r.1)
    (fun _ r ↦ Nat.lt_succ_iff.mp r.isLt) ⟨Cd, hCd, hd_ev⟩
    (by
      have hdiv : 0 ≤ βX / m := div_nonneg hβX (by linarith)
      have hmul : 2 * βX ≤ αX * βX := mul_le_mul_of_nonneg_right hαX.le hβX
      rw [mul_div_assoc, mul_div_assoc]; linarith)
    le_rfl hD_int_O
  refine isBigOProb_of_le_eventually hcov_fin (Eventually.of_forall fun T ↦
    Eventually.of_forall fun ω ↦ ?_)
  rw [abs_of_nonneg (sup'_nonneg_of ((hℋ_ne T).product (hℋ_ne T)) fun _ _ ↦ abs_nonneg _),
    abs_of_nonneg (sup'_nonneg_of Finset.univ_nonempty fun _ _ ↦ abs_nonneg _)]
  refine Finset.sup'_le ((hℋ_ne T).product (hℋ_ne T)) _ fun p hp ↦ ?_
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
  let q : Fin (d T + 1) × Fin (d T + 1) :=
    (⟨p.1, Nat.lt_succ_of_le (hℋ_le T p.1 hp1)⟩, ⟨p.2, Nat.lt_succ_of_le (hℋ_le T p.2 hp2)⟩)
  have hcov_eq : normalizedSumCovMatrix (Measure.infinitePi (μ T))
      (fun i (j : ℕ) ω' ↦ causalProcess (g T i) i ω' *
          causalProcess (g T (i - (j : ℤ))) (i - (j : ℤ)) ω' -
        autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (j : ℤ))
      T p.1 p.2 =
      normalizedSumCovMatrix (Measure.infinitePi (μ T))
        (fun i r ↦ causalProcess (gZ T i r) i) T q.1 q.2 := by
    simp only [normalizedSumCovMatrix_apply]
    congr 1; refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_)
    dsimp only; rw [hZ_eq T q.1 i₁ ω', hZ_eq T q.2 i₂ ω']
  have hest_eq : sampleAutocovVarEst K (k T) (fun i ↦ causalProcess (g T i) i ω) T p.1 p.2 =
      (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (q.1.1 + 1) T, ∑ i₂ ∈ Finset.Icc (q.2.1 + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) * Zh T (i₁ : ℤ) q.1 ω * Zh T (i₂ : ℤ) q.2 ω := by
    simp only [sampleAutocovVarEst_apply]; rfl
  rw [hcov_eq, hest_eq]
  exact Finset.le_sup' (f := fun r : Fin (d T + 1) × Fin (d T + 1) ↦
    |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (r.1.1 + 1) T, ∑ i₂ ∈ Finset.Icc (r.2.1 + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) * Zh T (i₁ : ℤ) r.1 ω * Zh T (i₂ : ℤ) r.2 ω -
      normalizedSumCovMatrix (Measure.infinitePi (μ T))
        (fun i s ↦ causalProcess (gZ T i s) i) T r.1 r.2|) (Finset.mem_univ q)

private lemma autocorrInfluence_sub_sq_le {c Cσ M σ0 σr σh0 σhr x2 xrx : ℝ}
    (hc : 0 < c) (hCσ : 0 ≤ Cσ) (hM_nn : 0 ≤ M) (hM_le : M ≤ c / 2)
    (hσ0 : c ≤ σ0) (hσr : |σr| ≤ Cσ) (hd0 : |σh0 - σ0| ≤ M) (hdr : |σhr - σr| ≤ M) :
    let K₁ : ℝ := 4 * (Cσ + c / 2) / c ^ 2 + 2 / c
    let K₂ : ℝ := 4 / c ^ 2 + 6 * Cσ / c ^ 3 + 2 / c ^ 2
    (-(σhr / σh0 ^ 2) * (x2 - σh0) + (1 / σh0) * (xrx - σhr) -
        (-(σr / σ0 ^ 2) * (x2 - σ0) + (1 / σ0) * (xrx - σr))) ^ 2 ≤
      3 * K₁ ^ 2 * (M * M) + 3 * K₂ ^ 2 * (M * M) * (x2 - σ0) ^ 2 +
        3 * K₂ ^ 2 * (M * M) * (xrx - σr) ^ 2 := by
  intro K₁ K₂
  have hσ0_pos : 0 < σ0 := hc.trans_le hσ0
  have hσh0_ge : c / 2 ≤ σh0 := by linarith [(abs_sub_le_iff.mp hd0).2]
  have hσh0_pos : 0 < σh0 := by linarith
  have hσhr_abs : |σhr| ≤ Cσ + c / 2 := by
    have h1 := abs_add_le (σhr - σr) σr; rw [sub_add_cancel] at h1; linarith
  have hc1 : |(σhr / σh0 ^ 2) * (σh0 - σ0) - (1 / σh0) * (σhr - σr)| ≤ K₁ * M := by
    have hb1 : |σhr / σh0 ^ 2| ≤ 4 * (Cσ + c / 2) / c ^ 2 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hσh0_pos)]
      exact ((div_le_div_of_nonneg_right hσhr_abs (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (half_pos hc).le hσh0_ge 2))).trans_eq
        (by field_simp [hc.ne']; norm_num)
    have hb2 : |1 / σh0| ≤ 2 / c := by
      rw [abs_of_pos (one_div_pos.mpr hσh0_pos)]
      exact (one_div_le_one_div_of_le (half_pos hc) hσh0_ge).trans_eq
        (by field_simp [hc.ne'])
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]; dsimp only [K₁]
    linarith [mul_le_mul hb1 hd0 (abs_nonneg _) (by positivity),
      mul_le_mul hb2 hdr (abs_nonneg _) (by positivity)]
  have hinv_diff : |1 / σh0 - 1 / σ0| ≤ (2 / c ^ 2) * M := by
    rw [div_sub_div _ _ hσh0_pos.ne' hσ0_pos.ne', one_mul, mul_one, abs_div,
      abs_of_pos (mul_pos hσh0_pos hσ0_pos), abs_sub_comm]
    exact ((div_le_div_of_nonneg_right hd0 (by positivity)).trans
      (div_le_div_of_nonneg_left hM_nn (by positivity)
        (by nlinarith : c ^ 2 / 2 ≤ σh0 * σ0))).trans_eq (by field_simp [hc.ne'])
  have hc2 : |σhr / σh0 ^ 2 - σr / σ0 ^ 2| ≤ K₂ * M := by
    rw [show σhr / σh0 ^ 2 - σr / σ0 ^ 2 =
      (σhr - σr) / σh0 ^ 2 + σr * (1 / σh0 - 1 / σ0) * (1 / σh0 + 1 / σ0) by ring]
    have hpart1 : |(σhr - σr) / σh0 ^ 2| ≤ (4 / c ^ 2) * M := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hσh0_pos)]
      exact ((div_le_div_of_nonneg_right hdr (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left hM_nn (by positivity)
          (pow_le_pow_left₀ (half_pos hc).le hσh0_ge 2))).trans_eq
        (by field_simp [hc.ne']; ring)
    have hsum_inv : |1 / σh0 + 1 / σ0| ≤ 3 / c := by
      rw [abs_of_pos (add_pos (one_div_pos.mpr hσh0_pos) (one_div_pos.mpr hσ0_pos))]
      have hi1 : 1 / σh0 ≤ 2 / c :=
        (one_div_le_one_div_of_le (half_pos hc) hσh0_ge).trans_eq (by field_simp [hc.ne'])
      have hi2 : 1 / σ0 ≤ 1 / c := one_div_le_one_div_of_le hc hσ0
      have hsum_eq : 2 / c + 1 / c = 3 / c := by ring
      linarith
    have hpart2 : |σr * (1 / σh0 - 1 / σ0) * (1 / σh0 + 1 / σ0)| ≤ (6 * Cσ / c ^ 3) * M := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul hσr hinv_diff (abs_nonneg _) hCσ) hsum_inv
        (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hc.ne']; ring)
    refine (abs_add_le _ _).trans ?_; dsimp only [K₂]
    linarith [mul_nonneg (div_nonneg zero_le_two (sq_nonneg c)) hM_nn]
  have hc3 : |1 / σh0 - 1 / σ0| ≤ K₂ * M := hinv_diff.trans (mul_le_mul_of_nonneg_right (by
    dsimp only [K₂]; linarith [div_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (sq_nonneg c),
      div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hCσ) (pow_nonneg hc.le 3)]) hM_nn)
  set u0 := x2 - σ0; set ur := xrx - σr
  rw [show -(σhr / σh0 ^ 2) * (x2 - σh0) + (1 / σh0) * (xrx - σhr) -
        (-(σr / σ0 ^ 2) * (x2 - σ0) + (1 / σ0) * (xrx - σr)) =
      ((σhr / σh0 ^ 2) * (σh0 - σ0) - (1 / σh0) * (σhr - σr)) -
        (σhr / σh0 ^ 2 - σr / σ0 ^ 2) * u0 + (1 / σh0 - 1 / σ0) * ur by dsimp only [u0, ur]; ring,
    ← sq_abs]
  have habs_le : |((σhr / σh0 ^ 2) * (σh0 - σ0) - (1 / σh0) * (σhr - σr)) -
        (σhr / σh0 ^ 2 - σr / σ0 ^ 2) * u0 + (1 / σh0 - 1 / σ0) * ur| ≤
      K₁ * M + K₂ * M * |u0| + K₂ * M * |ur| := by
    refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul_of_nonneg_right hc2 (abs_nonneg u0),
      mul_le_mul_of_nonneg_right hc3 (abs_nonneg ur)]
  have h3sq (a b d₀ : ℝ) : (a + b + d₀) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * d₀ ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - d₀), sq_nonneg (b - d₀)]
  refine ((pow_le_pow_left₀ (abs_nonneg _) habs_le 2).trans (h3sq _ _ _)).trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring

/-- **Lemma 4(ii)** (`\label{lemma.consistent_variance}`, `\eqref{eq.sigmaCorr}`): uniform
stochastic convergence rate of the plug-in lag-window covariance estimator `sampleAutocorrVarEst`
for sample autocorrelations over nonempty lag sets `ℐ T ⊆ {1, ..., d T}` under `\eqref{eq.condH}`
and `c ≤ σ_0`. -/
theorem consistentVariance_autocorr {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) {m αX βX αs αl c : ℝ}
    (hm : 8 ≤ m) (hαX : 2 < αX) (hc : 0 < c) (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (hσ0 : ∀ᶠ T in atTop,
      c ≤ autocovariance (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)) 0)
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (ℐ : ℕ → Finset ℕ) (hℐ_ne : ∀ T, (ℐ T).Nonempty)
    (hℐ_mem : ∀ T, ∀ j ∈ ℐ T, 1 ≤ j ∧ j ≤ d T)
    (hexp : GaussianApproxExponentCond m αX βX βX αs αl) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ (ℐ T ×ˢ ℐ T).sup' ((hℐ_ne T).product (hℐ_ne T)) fun p ↦
        |sampleAutocorrVarEst K (k T) (fun i ↦ causalProcess (g T i) i ω) T p.1 p.2 -
          normalizedSumCovMatrix (Measure.infinitePi (μ T))
            (fun i (j : ℕ) ↦ causalProcess (quadraticCombFunctional (g T) (μ T) (d T)
              (autocorrLinWeight (d T) (fun l ↦ autocovariance
                (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (l : ℤ)) j) i) i)
            T p.1 p.2|)
      (fun T ↦ kernelBiasRate αX (k T) * (T : ℝ) ^ (αX * βX) +
        k T * (T : ℝ) ^ (8 * βX / m + αX * βX - 1 / 2)) := by
  have hd_pos : ∀ᶠ T in atTop, 1 ≤ d T := Eventually.of_forall fun T ↦
    let ⟨j, hj⟩ := hℐ_ne T; (hℐ_mem T j hj).1.trans (hℐ_mem T j hj).2
  have hβX : 0 ≤ βX := nonneg_exponent_of_pos_nat_bound hd_pos hd
  obtain ⟨_, _, _, hg_meas, _, hmean_all, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  obtain ⟨Cσ, hCσ, hσ_ev⟩ := autocovariance_decay_of_shortRangeDependent hX hstat
  obtain ⟨Cd, hCd, hd_ev⟩ := hd
  have hcard_d : ∃ Cs ≥ 0, ∀ᶠ T in atTop,
      ((Finset.univ : Finset (Fin (d T + 1))).card : ℝ) ≤ Cs * (T : ℝ) ^ βX :=
    ⟨Cd + 1, by linarith, ((eventually_ge_atTop 1).and hd_ev).mono fun T ⟨hT1, hdT⟩ ↦ by
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      have h1 : (1 : ℝ) ≤ (T : ℝ) ^ βX := Real.one_le_rpow (by exact_mod_cast hT1) hβX
      nlinarith⟩
  let σ : ℕ → ℕ → ℝ := fun T l ↦
    autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (l : ℤ)
  have hσ_le : ∀ᶠ T in atTop, ∀ l : ℕ, |σ T l| ≤ Cσ := hσ_ev.mono fun T hT l ↦
    (le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by linarith))).trans (hT l)
  let gZ : ∀ T, ℤ → Fin (d T + 1) → (ℕ → E) → ℝ := fun T i r ↦
    quadraticCombFunctional (g T) (μ T) (d T) (autocorrLinWeight (d T) (σ T) r.1) i
  have hmrd_Z : IsMediumRangeDependent μ gZ (m / 2) (αX - 1) (αX * βX) :=
    isMediumRangeDependent_quadraticLinearComb (ι := fun T ↦ Fin (d T + 1))
      hm hαX hβX hX d ⟨Cd, hCd, hd_ev⟩ (fun T r ↦ autocorrLinWeight (d T) (σ T) r.1)
      ⟨Cσ / c ^ 2 + 1 / c, by positivity, (hσ0.and hσ_le).mono fun T ⟨h0, hl⟩ r ↦
        (sum_sq_autocorrLinWeight_le (d T) r.1 hc h0 (hl r.1)).trans
          (by rw [add_sq, div_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, div_pow, one_pow]
              have hpos : 0 ≤ 2 * (Cσ / c ^ 2) * (1 / c) := by positivity
              linarith)⟩
  let gU : ∀ T, ℤ → Fin (d T + 1) → (ℕ → E) → ℝ := fun T i r ↦
    quadraticCombFunctional (g T) (μ T) (d T) (autocovSingleWeight (d T) r.1) i
  have hmrd_U : IsMediumRangeDependent μ gU (m / 2) (αX - 1) (αX * βX) :=
    isMediumRangeDependent_quadraticLinearComb (ι := fun T ↦ Fin (d T + 1))
      hm hαX hβX hX d ⟨Cd, hCd, hd_ev⟩ (fun T r ↦ autocovSingleWeight (d T) r.1)
      ⟨1, zero_le_one, Eventually.of_forall fun T r ↦
        (sum_sq_autocovSingleWeight_le_one (d T) r.1).trans_eq (one_pow 2).symm⟩
  let Zh : ∀ T, ℤ → Fin (d T + 1) → (ℤ → E) → ℝ := fun T i r ω ↦
    sampleAutocorrInfluence (fun t ↦ causalProcess (g T t) t ω) T r.1 i
  have hZh_m (T : ℕ) (i : ℤ) (r : Fin (d T + 1)) : Measurable (Zh T i r) :=
    measurable_sampleAutocorrInfluence (fun t ↦ measurable_causalProcess (hg_meas T t ()) t) T r.1
      i
  let M_σ : ∀ T, (ℤ → E) → ℝ := fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty
    fun r : Fin (d T + 1) ↦ |sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T r.1 - σ T r.1|
  have hMσ_O := isBigOProb_sup'_sampleAutocovLag_sub hm hαX hβX hX hstat d ⟨Cd, hCd, hd_ev⟩
  have hMσ_m (T : ℕ) : Measurable (M_σ T) := measurable_sup'_of Finset.univ_nonempty fun r _ ↦
    ((measurable_sampleAutocovLag_of (fun i ↦ measurable_causalProcess (hg_meas T i ()) i) T
      r.1).sub measurable_const).norm
  let Q_U : ∀ T, (ℤ → E) → ℝ := fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty
    fun r : Fin (d T + 1) ↦ ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gU T i r) i ω) ^ 2
  have hQU_O := isBigOProb_sup'_sum_sq_of_mrd hm hmrd_U (fun _ ↦ Finset.univ_nonempty) hcard_d
    (N := fun T ↦ T) (γN := 1) ⟨1, zero_le_one, Eventually.of_forall fun T ↦ by simp⟩
  have hexp_neg : αX * βX + 2 * βX / m - 1 / 2 < 0 := by
    have h16 := hexp.sixteen_sum_lt_one; have hdiv : 0 ≤ βX / m := div_nonneg hβX (by linarith)
    have hprod : 0 ≤ αX * βX := mul_nonneg (by linarith) hβX; rw [mul_div_assoc] at h16 ⊢; linarith
  set K₁ : ℝ := 4 * (Cσ + c / 2) / c ^ 2 + 2 / c
  set K₂ : ℝ := 4 / c ^ 2 + 6 * Cσ / c ^ 3 + 2 / c ^ 2
  have hM2_O := isBigOProb_rpow_mul_rpow (e := 2 * αX * βX + 4 * βX / m - 1)
    (le_of_eq (by ring)) hMσ_O hMσ_O
  have hT_O : IsBigOProb (fun T ↦ Measure.infinitePi (μ T)) (fun (T : ℕ) _ ↦ (T : ℝ))
      (fun T ↦ (T : ℝ) ^ (1 : ℝ)) :=
    isBigOProb_of_const_bound one_pos
      (Eventually.of_forall fun _ _ ↦ by rw [Real.rpow_one, one_mul])
  have hTM2_O := isBigOProb_const_mul (3 * K₁ ^ 2) (isBigOProb_rpow_mul_rpow
    (e := 2 * (αX * βX + 4 * βX / m)) (by
      have hdiv : 0 ≤ βX / m := div_nonneg hβX (by linarith)
      simp only [mul_div_assoc]; linarith) hT_O hM2_O)
  have hM2Q_O := isBigOProb_const_mul (6 * K₂ ^ 2) (isBigOProb_rpow_mul_rpow
    (e := 2 * (αX * βX + 4 * βX / m)) (le_of_eq (by ring))
    hM2_O hQU_O)
  have hΔ_O : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun r : Fin (d T + 1) ↦
        ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (Zh T i r ω - causalProcess (gZ T i r) i ω) ^ 2)
      (fun T ↦ (T : ℝ) ^ (2 * (αX * βX + 4 * βX / m))) := by
    refine isBigOProb_of_high_prob_le (E_good := fun T ↦ {ω | |M_σ T ω| ≤ c / 2})
      (isBigOProb_add hTM2_O hM2Q_O)
      (fun T ↦ ((hMσ_m T).norm measurableSet_Iic).nullMeasurableSet)
      (tendsto_probReal_le_of_isBigOProb_rpow_neg hexp_neg (half_pos hc) hMσ_O hMσ_m) ?_
    filter_upwards [eventually_ge_atTop 1, hσ0, hσ_le] with T hT1 hσ0T hσT ω hMω
    have hM_nn : 0 ≤ M_σ T ω := sup'_nonneg_of Finset.univ_nonempty fun _ _ ↦ abs_nonneg _
    have hM_le : M_σ T ω ≤ c / 2 := by have h := hMω; rwa [abs_of_nonneg hM_nn] at h
    have hQU_nn : 0 ≤ Q_U T ω := sup'_nonneg_of Finset.univ_nonempty fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [abs_of_nonneg (sup'_nonneg_of Finset.univ_nonempty fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg T)
        (mul_self_nonneg _))) (mul_nonneg (by positivity) (mul_nonneg (mul_self_nonneg _)
        hQU_nn)))]
    refine Finset.sup'_le Finset.univ_nonempty _ fun r _ ↦ ?_
    have hpt (i : ℤ) : (Zh T i r ω - causalProcess (gZ T i r) i ω) ^ 2 ≤
        3 * K₁ ^ 2 * (M_σ T ω * M_σ T ω) +
          3 * K₂ ^ 2 * (M_σ T ω * M_σ T ω) * (causalProcess (gU T i 0) i ω) ^ 2 +
          3 * K₂ ^ 2 * (M_σ T ω * M_σ T ω) * (causalProcess (gU T i r) i ω) ^ 2 := by
      have hu0 := causalProcess_quadraticCombFunctional_autocovSingleWeight (Nat.zero_le (d T))
        (hstat T) (hmean_all T 0 ()) i ω
      have hur := causalProcess_quadraticCombFunctional_autocovSingleWeight
        (Nat.lt_succ_iff.mp r.isLt) (hstat T) (hmean_all T 0 ()) i ω
      have hz := causalProcess_quadraticCombFunctional_autocorrLinWeight
        (Nat.lt_succ_iff.mp r.isLt) (σ T) (hstat T) (hmean_all T 0 ()) i ω
      have h0e : causalProcess (gU T i 0) i ω = (causalProcess (g T i) i ω) ^ 2 - σ T 0 := by
        dsimp only [gU]; rw [Fin.val_zero, hu0]; simp [sq, σ]
      have hre : causalProcess (gU T i r) i ω =
          causalProcess (g T i) i ω * causalProcess (g T (i - (r.1 : ℤ))) (i - (r.1 : ℤ)) ω -
            σ T r.1 := by
        dsimp only [gU]; exact hur
      have hbd := autocorrInfluence_sub_sq_le hc hCσ hM_nn hM_le hσ0T (hσT r.1)
        (Finset.le_sup' (f := fun l : Fin (d T + 1) ↦
          |sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T l.1 - σ T l.1|)
          (Finset.mem_univ (0 : Fin (d T + 1))))
        (Finset.le_sup' (f := fun l : Fin (d T + 1) ↦
          |sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T l.1 - σ T l.1|)
          (Finset.mem_univ r))
        (x2 := (causalProcess (g T i) i ω) ^ 2)
        (xrx := causalProcess (g T i) i ω *
          causalProcess (g T (i - (r.1 : ℤ))) (i - (r.1 : ℤ)) ω)
      dsimp only [Zh, gZ]; rw [sampleAutocorrInfluence_apply, hz, h0e, hre]
      exact hbd
    refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
      show (T : ℤ) + 1 - 1 = (T : ℤ) by ring, Int.toNat_natCast, ← Finset.mul_sum]
    have hQ0 : ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gU T i 0) i ω) ^ 2 ≤ Q_U T ω :=
      Finset.le_sup' (f := fun l : Fin (d T + 1) ↦
        ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gU T i l) i ω) ^ 2)
        (Finset.mem_univ (0 : Fin (d T + 1)))
    have hQr : ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gU T i r) i ω) ^ 2 ≤ Q_U T ω :=
      Finset.le_sup' (f := fun l : Fin (d T + 1) ↦
        ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), (causalProcess (gU T i l) i ω) ^ 2)
        (Finset.mem_univ r)
    have hK₂_nn : 0 ≤ 3 * K₂ ^ 2 * (M_σ T ω * M_σ T ω) := by positivity
    nlinarith
  have hcov_fin := isBigOProb_plugin_cov_of_sum_sq hK hk hm hmrd_Z hcard_d (fun _ r ↦ r.1)
    (M := d) (fun _ r ↦ Nat.lt_succ_iff.mp r.isLt) ⟨Cd, hCd, hd_ev⟩ (fun T i j ↦ hZh_m T i j)
    (γΔ := αX * βX + 4 * βX / m) (e₂ := 8 * βX / m + αX * βX - 1 / 2)
    (by
      have h16 := hexp.sixteen_sum_lt_one; have hdiv : 0 ≤ βX / m := div_nonneg hβX (by linarith)
      have hprod : 0 ≤ αX * βX := mul_nonneg (by linarith) hβX
      simp only [mul_div_assoc] at h16 ⊢; linarith)
    hΔ_O
    (by
      have hdiv : 0 ≤ βX / m := div_nonneg hβX (by linarith)
      have hmul : 2 * βX ≤ αX * βX := mul_le_mul_of_nonneg_right hαX.le hβX
      simp only [mul_div_assoc]; linarith)
    (by
      have hdiv : 0 ≤ βX / m := div_nonneg hβX (by linarith)
      simp only [mul_div_assoc]; linarith)
    (by
      have hdiv : 0 ≤ βX / m := div_nonneg hβX (by linarith)
      simp only [mul_div_assoc]; linarith)
  refine isBigOProb_of_le_eventually hcov_fin (Eventually.of_forall fun T ↦
    Eventually.of_forall fun ω ↦ ?_)
  rw [abs_of_nonneg (sup'_nonneg_of ((hℐ_ne T).product (hℐ_ne T)) fun _ _ ↦ abs_nonneg _),
    abs_of_nonneg (sup'_nonneg_of Finset.univ_nonempty fun _ _ ↦ abs_nonneg _)]
  refine Finset.sup'_le ((hℐ_ne T).product (hℐ_ne T)) _ fun p hp ↦ ?_
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
  let q : Fin (d T + 1) × Fin (d T + 1) :=
    (⟨p.1, Nat.lt_succ_of_le (hℐ_mem T p.1 hp1).2⟩,
     ⟨p.2, Nat.lt_succ_of_le (hℐ_mem T p.2 hp2).2⟩)
  have hcov_eq : normalizedSumCovMatrix (Measure.infinitePi (μ T))
      (fun i (j : ℕ) ↦ causalProcess (quadraticCombFunctional (g T) (μ T) (d T)
        (autocorrLinWeight (d T) (fun l ↦ autocovariance
          (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (l : ℤ)) j) i) i)
      T p.1 p.2 =
      normalizedSumCovMatrix (Measure.infinitePi (μ T))
        (fun i s ↦ causalProcess (gZ T i s) i) T q.1 q.2 := by
    simp only [normalizedSumCovMatrix_apply]; rfl
  have hest_eq : sampleAutocorrVarEst K (k T) (fun i ↦ causalProcess (g T i) i ω) T p.1 p.2 =
      (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (q.1.1 + 1) T, ∑ i₂ ∈ Finset.Icc (q.2.1 + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) * Zh T (i₁ : ℤ) q.1 ω * Zh T (i₂ : ℤ) q.2 ω := by
    simp only [sampleAutocorrVarEst_apply]; rfl
  rw [hcov_eq, hest_eq]
  exact Finset.le_sup' (f := fun r : Fin (d T + 1) × Fin (d T + 1) ↦
    |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (r.1.1 + 1) T, ∑ i₂ ∈ Finset.Icc (r.2.1 + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) * Zh T (i₁ : ℤ) r.1 ω * Zh T (i₂ : ℤ) r.2 ω -
      normalizedSumCovMatrix (Measure.infinitePi (μ T))
        (fun i s ↦ causalProcess (gZ T i s) i) T r.1 r.2|) (Finset.mem_univ q)

end Papers.arxiv_2110_14067
