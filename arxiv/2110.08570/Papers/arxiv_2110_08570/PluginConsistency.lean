module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ocran, R. Minkah, K. Doku-Amponsah, "A
   Reduced-Bias Weighted least square estimation of the Extreme Value Index", arXiv:2110.08570
   (v1), https://arxiv.org/abs/2110.08570. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08570.AsymptoticWeights
public import Papers.arxiv_2110_08570.SlopeAndLyapunov
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Random Plug-In Consistency for the WLS Slope and EVI Estimators

This module establishes uniform $C^1$ derivative bounds for the WLS slope and intercept weights on
compact intervals $[\rho - \delta, \rho + \delta] \subset (-\infty, 0)$, together with a finite-sum
Sobolev/Cauchy--Schwarz stochastic equicontinuity argument yielding plug-in convergence in
probability for an arbitrary random consistent estimator $\hat{\rho}_k \to_p \rho < 0$ (without
requiring independence between $\hat{\rho}_k$ and the responses $Z_k$).

## Main declarations

- `Papers.arxiv_2110_08570.tendsto_measureReal_abs_wlsSlopeEst_of_consistent_rho`,
  `Papers.arxiv_2110_08570.tendstoInMeasure_wlsSlopeEst_of_consistent_rho`: weak consistency
  $\hat{b}_{n,k}(\hat{\rho}_k) \to_p 0$ for random consistent $\hat{\rho}_k \to_p \rho < 0$.
- `Papers.arxiv_2110_08570.tendsto_measureReal_rpow_mul_wlsSlopeEst_of_consistent_rho`,
  `Papers.arxiv_2110_08570.tendstoInMeasure_rpow_mul_wlsSlopeEst_of_consistent_rho`: sharp
  polynomial rate $k^\alpha \hat{b}_{n,k}(\hat{\rho}_k) \to_p 0$ for every $\alpha < 1/2$ and
  random consistent $\hat{\rho}_k \to_p \rho < 0$ (sharp repair of Lemma 4(ii), `(ii)`).
- `Papers.arxiv_2110_08570.tendsto_measureReal_abs_sqrt_mul_wlsEviEst_sub_of_consistent_rho`:
  asymptotic equivalence $\sqrt{k}(\hat{\gamma}_{wls}^+(\hat{\rho}_k) - \hat{\gamma}_{wls}^+(\rho))
  \to_p 0$ for random consistent $\hat{\rho}_k \to_p \rho < 0$, used in Theorem 1 (``).

## Source correspondence

- `WLS-April9-2022.tex`, Section 2.1 (`(ii)` and ``).

## Formalization Notes

See `Papers/arxiv_2110_08570/README.md` (`## Formalization Notes`) for the sharp rate repair of
`(ii)`.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace Papers.arxiv_2110_08570

/-! ### Uniform Design-Variance Lower Bound and $C^1$ Weight Derivatives on Compact Intervals -/

private theorem normWlsWeight_ge_quarter_inv {k : ℕ} (hk : 8 ≤ k) {j : Fin k}
    (hj : (j : ℕ) < 3 * k / 4) :
    1 / (4 * (k : ℝ)) ≤ normWlsWeight k j := by
  have hk0 : 0 < k := by omega
  have hsub_nat : k ≤ 4 * (k - (j : ℕ)) := by omega
  have hj_le : (j : ℕ) ≤ k := j.isLt.le
  have hsub_real : (k : ℝ) ≤ 4 * ((k : ℝ) - (j : ℝ)) := by
    have hcast : ((k : ℕ) : ℝ) ≤ ((4 * (k - (j : ℕ)) : ℕ) : ℝ) := Nat.cast_le.mpr hsub_nat
    push_cast [Nat.cast_sub hj_le] at hcast
    exact hcast
  have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk0
    linarith
  rw [normWlsWeight_eq hk0 j]
  have hden1 : 0 < 4 * (k : ℝ) := by positivity
  have hden2 : 0 < (k : ℝ) * ((k : ℝ) + 1) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hmul_le : (k : ℝ) * ((k : ℝ) + 1) ≤ (4 * ((k : ℝ) - (j : ℝ))) * (2 * (k : ℝ)) :=
    mul_le_mul hsub_real hk1_le (by positivity) (by linarith)
  linarith [one_mul ((k : ℝ) * ((k : ℝ) + 1)),
    show 2 * ((k : ℝ) - (j : ℝ)) * (4 * (k : ℝ)) = 4 * ((k : ℝ) - (j : ℝ)) * (2 * (k : ℝ)) by ring]

private theorem wlsCovariate_le_quarter_rpow' {k : ℕ} {t : ℝ} (ht : t < 0)
    {j : Fin k} (hj : (j : ℕ) < k / 4) :
    wlsCovariate k t j ≤ ((1 : ℝ) / 4) ^ (-t) := by
  rw [wlsCovariate_def]
  refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
  have hnat : 4 * ((j : ℕ) + 1) ≤ k + 1 := by omega
  have hreal : 4 * ((j : ℝ) + 1) ≤ (k : ℝ) + 1 := by
    have hcast : ((4 * ((j : ℕ) + 1) : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    exact hcast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem wlsCovariate_ge_half_rpow' {k : ℕ} {t : ℝ} (ht : t < 0)
    {j : Fin k} (hj : k / 2 ≤ (j : ℕ)) :
    ((1 : ℝ) / 2) ^ (-t) ≤ wlsCovariate k t j := by
  rw [wlsCovariate_def]
  refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
  have hnat : k + 1 ≤ 2 * ((j : ℕ) + 1) := by omega
  have hreal : (k : ℝ) + 1 ≤ 2 * ((j : ℝ) + 1) := by
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((2 * ((j : ℕ) + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    exact hcast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Uniform positive lower bound on $S_2(k, t)$ over compact intervals
$t \in [3\rho/2, \rho/2] \subset (-\infty, 0)$ for all $k \ge 8$. -/
theorem exists_pos_le_wlsS2_on_Icc {ρ : ℝ} (hρ : ρ < 0) :
    ∃ c > 0, ∀ k : ℕ, 8 ≤ k → ∀ t ∈ Icc (3 * ρ / 2) (ρ / 2), c ≤ wlsS2 k t := by
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hgap0 : 0 < ((1 : ℝ) / 2) ^ (-(3 * ρ / 2)) * (1 - ((1 : ℝ) / 2) ^ (-(ρ / 2))) := by
    have h1 : 0 < ((1 : ℝ) / 2) ^ (-(3 * ρ / 2)) := Real.rpow_pos_of_pos hhalf_pos _
    have h2 : ((1 : ℝ) / 2) ^ (-(ρ / 2)) < 1 :=
      Real.rpow_lt_one hhalf_pos.le (by norm_num) (by linarith)
    nlinarith
  set δ0 : ℝ := (((1 : ℝ) / 2) ^ (-(3 * ρ / 2)) * (1 - ((1 : ℝ) / 2) ^ (-(ρ / 2)))) / 2
  have hδ0 : 0 < δ0 := by dsimp [δ0]; linarith
  refine ⟨(1 / 32 : ℝ) * δ0 ^ 2, by positivity, fun k hk t ht ↦ ?_⟩
  have hk0 : 0 < k := by omega
  have ht_neg : t < 0 := lt_of_le_of_lt ht.2 (by linarith)
  set a : ℝ := ((1 : ℝ) / 4) ^ (-t)
  set b : ℝ := ((1 : ℝ) / 2) ^ (-t)
  have hba_eq : b - a = ((1 : ℝ) / 2) ^ (-t) * (1 - ((1 : ℝ) / 2) ^ (-t)) := by
    have hq : ((1 : ℝ) / 4) ^ (-t) = (((1 : ℝ) / 2) ^ (-t)) * (((1 : ℝ) / 2) ^ (-t)) := by
      have h14 : (1 : ℝ) / 4 = ((1 : ℝ) / 2) * ((1 : ℝ) / 2) := by norm_num
      rw [h14, Real.mul_rpow hhalf_pos.le hhalf_pos.le]
    dsimp only [a, b]
    rw [hq]
    ring
  have hb_ge : ((1 : ℝ) / 2) ^ (-(3 * ρ / 2)) ≤ ((1 : ℝ) / 2) ^ (-t) :=
    Real.rpow_le_rpow_of_exponent_ge hhalf_pos (by norm_num) (by linarith [ht.1])
  have hb_le : ((1 : ℝ) / 2) ^ (-t) ≤ ((1 : ℝ) / 2) ^ (-(ρ / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hhalf_pos (by norm_num) (by linarith [ht.2])
  have h2δ_le : 2 * δ0 ≤ b - a := by
    rw [hba_eq]
    have h1 : 0 ≤ 1 - ((1 : ℝ) / 2) ^ (-(ρ / 2)) := by
      have := Real.rpow_lt_one hhalf_pos.le (by norm_num) (show 0 < -(ρ / 2) by linarith)
      linarith
    have h2 : 0 ≤ ((1 : ℝ) / 2) ^ (-t) := (Real.rpow_pos_of_pos hhalf_pos _).le
    have hmul := mul_le_mul hb_ge
      (by linarith : 1 - ((1 : ℝ) / 2) ^ (-(ρ / 2)) ≤ 1 - ((1 : ℝ) / 2) ^ (-t)) h1 h2
    dsimp [δ0]
    linarith
  rw [wlsS2_eq_sum_sq hk0 t]
  let sLow : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < k / 4
  let sHigh : Finset (Fin k) :=
    Finset.univ.filter fun j : Fin k ↦ k / 2 ≤ (j : ℕ) ∧ (j : ℕ) < 3 * k / 4
  have hcard_low : k ≤ 8 * sLow.card := by
    have hbij : sLow.card = k / 4 := by
      have himg : sLow = (Finset.range (k / 4)).attach.image
          (fun x ↦ (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin k)) := by
        ext j
        simp only [sLow, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach]
        constructor
        · intro hj
          exact ⟨⟨j.1, Finset.mem_range.mpr hj⟩, rfl⟩
        · rintro ⟨⟨m, hm⟩, rfl⟩
          exact Finset.mem_range.mp hm
      rw [himg, Finset.card_image_of_injective]
      · simp
      · intro x y hxy
        exact Subtype.ext (congr_arg Fin.val hxy)
    omega
  have hcard_high : k ≤ 8 * sHigh.card := by
    have hbij : sHigh.card = 3 * k / 4 - k / 2 := by
      have himg : sHigh = (Finset.Ico (k / 2) (3 * k / 4)).attach.image
          (fun x ↦ (⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩ : Fin k)) := by
        ext j
        simp only [sHigh, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach]
        constructor
        · intro hj
          exact ⟨⟨j.1, Finset.mem_Ico.mpr hj⟩, rfl⟩
        · rintro ⟨⟨m, hm⟩, rfl⟩
          exact Finset.mem_Ico.mp hm
      rw [himg, Finset.card_image_of_injective]
      · simp [Nat.card_Ico]
      · intro x y hxy
        exact Subtype.ext (congr_arg Fin.val hxy)
    omega
  have hmid : wlsS1 k t ≤ (a + b) / 2 ∨ (a + b) / 2 ≤ wlsS1 k t := le_total _ _
  rcases hmid with hle | hge
  · have hsub : ∑ j ∈ sHigh, normWlsWeight k j * (wlsCovariate k t j - wlsS1 k t) ^ 2 ≤
        ∑ j : Fin k, normWlsWeight k j * (wlsCovariate k t j - wlsS1 k t) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun j ↦
        mul_nonneg (normWlsWeight_pos hk0 j).le (sq_nonneg _)
    have hterm : ∀ j ∈ sHigh,
        (1 / (4 * (k : ℝ))) * δ0 ^ 2 ≤
          normWlsWeight k j * (wlsCovariate k t j - wlsS1 k t) ^ 2 := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have hw : 1 / (4 * (k : ℝ)) ≤ normWlsWeight k j := normWlsWeight_ge_quarter_inv hk hj'.2
      have hcov : b ≤ wlsCovariate k t j := wlsCovariate_ge_half_rpow' ht_neg hj'.1
      have hdiff : δ0 ≤ wlsCovariate k t j - wlsS1 k t := by linarith
      have hsq : δ0 ^ 2 ≤ (wlsCovariate k t j - wlsS1 k t) ^ 2 := by nlinarith
      exact mul_le_mul hw hsq (sq_nonneg δ0) (normWlsWeight_pos hk0 j).le
    have hsum_ge : (sHigh.card : ℝ) * ((1 / (4 * (k : ℝ))) * δ0 ^ 2) ≤
        ∑ j ∈ sHigh, normWlsWeight k j * (wlsCovariate k t j - wlsS1 k t) ^ 2 := by
      calc
        (sHigh.card : ℝ) * ((1 / (4 * (k : ℝ))) * δ0 ^ 2)
            = ∑ _j ∈ sHigh, (1 / (4 * (k : ℝ))) * δ0 ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ ∑ j ∈ sHigh, normWlsWeight k j * (wlsCovariate k t j - wlsS1 k t) ^ 2 :=
              Finset.sum_le_sum hterm
    have hk_le_card : (k : ℝ) ≤ 8 * (sHigh.card : ℝ) := by exact_mod_cast hcard_high
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
    have hleft : (1 / 32 : ℝ) * δ0 ^ 2 ≤ (sHigh.card : ℝ) * ((1 / (4 * (k : ℝ))) * δ0 ^ 2) := by
      rw [show (sHigh.card : ℝ) * ((1 / (4 * (k : ℝ))) * δ0 ^ 2) =
          ((sHigh.card : ℝ) / (4 * (k : ℝ))) * δ0 ^ 2 by ring]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ0)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    exact (hleft.trans hsum_ge).trans hsub
  · have hsub : ∑ j ∈ sLow, normWlsWeight k j * (wlsCovariate k t j - wlsS1 k t) ^ 2 ≤
        ∑ j : Fin k, normWlsWeight k j * (wlsCovariate k t j - wlsS1 k t) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun j ↦
        mul_nonneg (normWlsWeight_pos hk0 j).le (sq_nonneg _)
    have hterm : ∀ j ∈ sLow,
        (1 / (4 * (k : ℝ))) * δ0 ^ 2 ≤
          normWlsWeight k j * (wlsCovariate k t j - wlsS1 k t) ^ 2 := by
      intro j hj
      have hj' : (j : ℕ) < k / 4 := (Finset.mem_filter.mp hj).2
      have hw : 1 / (4 * (k : ℝ)) ≤ normWlsWeight k j :=
        normWlsWeight_ge_quarter_inv hk (by omega)
      have hcov : wlsCovariate k t j ≤ a := wlsCovariate_le_quarter_rpow' ht_neg hj'
      have hdiff : δ0 ≤ wlsS1 k t - wlsCovariate k t j := by linarith
      have hsq : δ0 ^ 2 ≤ (wlsCovariate k t j - wlsS1 k t) ^ 2 := by nlinarith
      exact mul_le_mul hw hsq (sq_nonneg δ0) (normWlsWeight_pos hk0 j).le
    have hsum_ge : (sLow.card : ℝ) * ((1 / (4 * (k : ℝ))) * δ0 ^ 2) ≤
        ∑ j ∈ sLow, normWlsWeight k j * (wlsCovariate k t j - wlsS1 k t) ^ 2 := by
      calc
        (sLow.card : ℝ) * ((1 / (4 * (k : ℝ))) * δ0 ^ 2)
            = ∑ _j ∈ sLow, (1 / (4 * (k : ℝ))) * δ0 ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ ∑ j ∈ sLow, normWlsWeight k j * (wlsCovariate k t j - wlsS1 k t) ^ 2 :=
              Finset.sum_le_sum hterm
    have hk_le_card : (k : ℝ) ≤ 8 * (sLow.card : ℝ) := by exact_mod_cast hcard_low
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
    have hleft : (1 / 32 : ℝ) * δ0 ^ 2 ≤ (sLow.card : ℝ) * ((1 / (4 * (k : ℝ))) * δ0 ^ 2) := by
      rw [show (sLow.card : ℝ) * ((1 / (4 * (k : ℝ))) * δ0 ^ 2) =
          ((sLow.card : ℝ) / (4 * (k : ℝ))) * δ0 ^ 2 by ring]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ0)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    exact (hleft.trans hsum_ge).trans hsub

private theorem abs_rpow_mul_log_le {u t : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (ht : t < 0) :
    |-(Real.log u * u ^ (-t))| ≤ (-t)⁻¹ := by
  have hlog : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  have hpow : 0 < u ^ (-t) := Real.rpow_pos_of_pos hu0 _
  have hnonneg : 0 ≤ -(Real.log u * u ^ (-t)) := by nlinarith
  rw [abs_of_nonneg hnonneg]
  set y : ℝ := (-t) * (-Real.log u)
  have hy_nonneg : 0 ≤ y := by dsimp [y]; nlinarith
  have hexp : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hmul_le : y * Real.exp (-y) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-y)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  have hpow_eq : u ^ (-t) = Real.exp (-y) := by
    rw [Real.rpow_def_of_pos hu0]
    congr 1
    dsimp [y]
    ring
  rw [hpow_eq]
  have hnt : 0 < -t := neg_pos.mpr ht
  rw [inv_eq_one_div, le_div_iff₀' hnt]
  have heq : (-t) * -(Real.log u * Real.exp (-y)) = y * Real.exp (-y) := by
    dsimp [y]; ring
  linarith [heq, hmul_le]

private theorem hasDerivAt_wlsCovariate (k : ℕ) (j : Fin k) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ wlsCovariate k s j)
      (-(Real.log (((j : ℝ) + 1) / ((k : ℝ) + 1)) * wlsCovariate k t j)) t := by
  have hu : 0 < ((j : ℝ) + 1) / ((k : ℝ) + 1) := by positivity
  have hfun : (fun s : ℝ ↦ wlsCovariate k s j) =
      fun s : ℝ ↦ Real.exp (-s * Real.log (((j : ℝ) + 1) / ((k : ℝ) + 1))) := by
    ext s
    rw [wlsCovariate_def, Real.rpow_def_of_pos hu, mul_comm]
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ -s * Real.log (((j : ℝ) + 1) / ((k : ℝ) + 1)))
      (-Real.log (((j : ℝ) + 1) / ((k : ℝ) + 1))) t := by
    simpa using ((hasDerivAt_id t).neg).mul_const (Real.log (((j : ℝ) + 1) / ((k : ℝ) + 1)))
  have h2 := h1.exp
  have heq :
      Real.exp (-t * Real.log (((j : ℝ) + 1) / ((k : ℝ) + 1))) *
          (-Real.log (((j : ℝ) + 1) / ((k : ℝ) + 1))) =
        -(Real.log (((j : ℝ) + 1) / ((k : ℝ) + 1)) * wlsCovariate k t j) := by
    rw [wlsCovariate_def, Real.rpow_def_of_pos hu]
    have hmul : Real.log (((j : ℝ) + 1) / ((k : ℝ) + 1)) * -t =
        -t * Real.log (((j : ℝ) + 1) / ((k : ℝ) + 1)) := by ring
    rw [hmul]
    ring
  rwa [heq] at h2

private theorem abs_covDeriv_le {k : ℕ} {ρ t : ℝ} (hρ : ρ < 0) (ht : t ≤ ρ / 2) (j : Fin k) :
    |-(Real.log (((j : ℝ) + 1) / ((k : ℝ) + 1)) * wlsCovariate k t j)| ≤ 2 / (-ρ) := by
  have hu0 : 0 < ((j : ℝ) + 1) / ((k : ℝ) + 1) := by positivity
  have hu1 : ((j : ℝ) + 1) / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr j.isLt
    linarith
  have ht_neg : t < 0 := lt_of_le_of_lt ht (by linarith)
  rw [wlsCovariate_def]
  have h1 := abs_rpow_mul_log_le hu0 hu1 ht_neg
  have h2 : (-t)⁻¹ ≤ 2 / (-ρ) := by
    have hnt : (-ρ) / 2 ≤ -t := by linarith
    have hinv := inv_anti₀ (by linarith : (0 : ℝ) < (-ρ) / 2) hnt
    simpa [inv_div] using hinv
  exact h1.trans h2

private theorem exists_c1_wlsSlopeWeight {ρ : ℝ} (hρ : ρ < 0) :
    ∃ (w' : (k : ℕ) → ℝ → Fin k → ℝ) (M : ℝ), 0 < M ∧
      ∀ k : ℕ, 8 ≤ k → ∀ j : Fin k,
        (∀ t ∈ Icc (3 * ρ / 2) (ρ / 2),
          HasDerivAt (fun s : ℝ ↦ wlsSlopeWeight k s j) (w' k t j) t) ∧
        ContinuousOn (fun t : ℝ ↦ w' k t j) (Icc (3 * ρ / 2) (ρ / 2)) ∧
        (∀ t ∈ Icc (3 * ρ / 2) (ρ / 2), |w' k t j| ≤ M / (k : ℝ)) := by
  obtain ⟨c, hc, hS2_ge⟩ := exists_pos_le_wlsS2_on_Icc hρ
  set C1 : ℝ := 2 / (-ρ)
  have hC1 : 0 < C1 := by dsimp [C1]; exact div_pos zero_lt_two (neg_pos.mpr hρ)
  let covD : (k : ℕ) → ℝ → Fin k → ℝ := fun k t j ↦
    -(Real.log (((j : ℝ) + 1) / ((k : ℝ) + 1)) * wlsCovariate k t j)
  let s1D : (k : ℕ) → ℝ → ℝ := fun k t ↦ ∑ i : Fin k, normWlsWeight k i * covD k t i
  let s2D : (k : ℕ) → ℝ → ℝ := fun k t ↦
    (∑ i : Fin k, normWlsWeight k i * (2 * wlsCovariate k t i * covD k t i)) -
      2 * wlsS1 k t * s1D k t
  let w' : (k : ℕ) → ℝ → Fin k → ℝ := fun k t j ↦
    normWlsWeight k j *
      (((covD k t j - s1D k t) * wlsS2 k t -
        (wlsCovariate k t j - wlsS1 k t) * s2D k t) / wlsS2 k t ^ 2)
  refine ⟨w', 2 * ((2 * C1) / c + 4 * C1 / c ^ 2), by positivity, fun k hk j ↦ ?_⟩
  have hk0 : 0 < k := by omega
  have hcov_cont : ∀ i : Fin k, Continuous (fun t : ℝ ↦ wlsCovariate k t i) := fun i ↦ by
    have hu : 0 < ((i : ℝ) + 1) / ((k : ℝ) + 1) := by positivity
    have hfun : (fun t : ℝ ↦ wlsCovariate k t i) =
        fun t : ℝ ↦ (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ (-t) := by
      ext t; exact wlsCovariate_def k t i
    rw [hfun]
    exact Continuous.rpow continuous_const continuous_neg fun _ ↦ Or.inl hu.ne'
  have hcovD_cont : ∀ i : Fin k, Continuous (fun t : ℝ ↦ covD k t i) := fun i ↦
    (continuous_const.mul (hcov_cont i)).neg
  have hs1_cont : Continuous (fun t : ℝ ↦ wlsS1 k t) := by
    have hfun : (fun t : ℝ ↦ wlsS1 k t) =
        fun t : ℝ ↦ ∑ i : Fin k, normWlsWeight k i * wlsCovariate k t i := by
      ext t; exact wlsS1_def k t
    rw [hfun]
    fun_prop
  have hs2_cont : Continuous (fun t : ℝ ↦ wlsS2 k t) := by
    have hfun : (fun t : ℝ ↦ wlsS2 k t) =
        fun t : ℝ ↦ (∑ i : Fin k, normWlsWeight k i * wlsCovariate k t i ^ 2) - wlsS1 k t ^ 2 := by
      ext t; exact wlsS2_def k t
    rw [hfun]
    fun_prop
  have hs1D_cont : Continuous (fun t : ℝ ↦ s1D k t) := by
    dsimp only [s1D]
    fun_prop
  have hs2D_cont : Continuous (fun t : ℝ ↦ s2D k t) := by
    dsimp only [s2D]
    fun_prop
  have hs1_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ wlsS1 k s) (s1D k t) t := fun t ↦ by
    have hfun : (fun s : ℝ ↦ wlsS1 k s) =
        fun s : ℝ ↦ ∑ i : Fin k, normWlsWeight k i * wlsCovariate k s i := by
      ext s; exact wlsS1_def k s
    rw [hfun]
    exact HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_wlsCovariate k i t).const_mul _
  have hs2_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ wlsS2 k s) (s2D k t) t := fun t ↦ by
    have hfun : (fun s : ℝ ↦ wlsS2 k s) =
        fun s : ℝ ↦ (∑ i : Fin k, normWlsWeight k i * wlsCovariate k s i ^ 2) - wlsS1 k s ^ 2 := by
      ext s; exact wlsS2_def k s
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin k, normWlsWeight k i * wlsCovariate k s i ^ 2)
        (∑ i : Fin k, normWlsWeight k i * (2 * wlsCovariate k t i * covD k t i)) t := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hsq : HasDerivAt (fun s : ℝ ↦ wlsCovariate k s i ^ 2)
          (2 * wlsCovariate k t i * covD k t i) t := by
        simpa [pow_one, covD, mul_assoc] using (hasDerivAt_wlsCovariate k i t).fun_pow 2
      exact hsq.const_mul _
    have h2 : HasDerivAt (fun s : ℝ ↦ wlsS1 k s ^ 2) (2 * wlsS1 k t * s1D k t) t := by
      simpa [pow_one, mul_assoc] using (hs1_deriv t).fun_pow 2
    exact h1.sub h2
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hs2_ne : wlsS2 k t ≠ 0 := (lt_of_lt_of_le hc (hS2_ge k hk t ht)).ne'
    have hfun : (fun s : ℝ ↦ wlsSlopeWeight k s j) =
        fun s : ℝ ↦ normWlsWeight k j * ((wlsCovariate k s j - wlsS1 k s) / wlsS2 k s) := by
      ext s; rw [wlsSlopeWeight_def]; ring
    rw [hfun]
    exact (((hasDerivAt_wlsCovariate k j t).sub (hs1_deriv t)).div (hs2_deriv t) hs2_ne).const_mul _
  · refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.div ?_ (hs2_cont.pow 2).continuousOn fun t ht ↦ ?_
    · exact (((hcovD_cont j).sub hs1D_cont).mul hs2_cont).sub
        (((hcov_cont j).sub hs1_cont).mul hs2D_cont) |>.continuousOn
    · exact pow_ne_zero 2 (lt_of_lt_of_le hc (hS2_ge k hk t ht)).ne'
  · intro t ht
    have ht_neg : t ≤ 0 := le_trans ht.2 (by linarith)
    have hS2_t : c ≤ wlsS2 k t := hS2_ge k hk t ht
    have hS2_pos : 0 < wlsS2 k t := lt_of_lt_of_le hc hS2_t
    have hcovD_bd : ∀ i : Fin k, |covD k t i| ≤ C1 := fun i ↦ abs_covDeriv_le hρ ht.2 i
    have hs1D_bd : |s1D k t| ≤ C1 := by
      calc
        |s1D k t| ≤ ∑ i : Fin k, |normWlsWeight k i * covD k t i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin k, normWlsWeight k i * C1 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_of_pos (normWlsWeight_pos hk0 i)]
              exact mul_le_mul_of_nonneg_left (hcovD_bd i) (normWlsWeight_pos hk0 i).le
        _ = C1 := by rw [← Finset.sum_mul, sum_normWlsWeight hk0, one_mul]
    have hs2D_bd : |s2D k t| ≤ 4 * C1 := by
      have h1 : |∑ i : Fin k, normWlsWeight k i * (2 * wlsCovariate k t i * covD k t i)| ≤
          2 * C1 := by
        calc
          |∑ i : Fin k, normWlsWeight k i * (2 * wlsCovariate k t i * covD k t i)|
              ≤ ∑ i : Fin k, |normWlsWeight k i * (2 * wlsCovariate k t i * covD k t i)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin k, normWlsWeight k i * (2 * C1) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (normWlsWeight_pos hk0 i),
                  abs_of_pos (by norm_num : (0 : ℝ) < 2),
                  abs_of_pos (wlsCovariate_pos k t i)]
                have hci := wlsCovariate_le_one ht_neg i
                have hdi := hcovD_bd i
                have hinner : 2 * wlsCovariate k t i * |covD k t i| ≤ 2 * C1 := by
                  nlinarith [wlsCovariate_pos k t i, abs_nonneg (covD k t i)]
                exact mul_le_mul_of_nonneg_left hinner (normWlsWeight_pos hk0 i).le
          _ = 2 * C1 := by rw [← Finset.sum_mul, sum_normWlsWeight hk0, one_mul]
      have h2 : |2 * wlsS1 k t * s1D k t| ≤ 2 * C1 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (wlsS1_nonneg hk0 t)]
        have hs1_le := wlsS1_le_one hk0 ht_neg
        nlinarith [wlsS1_nonneg hk0 t]
      calc
        |s2D k t| ≤ |∑ i : Fin k, normWlsWeight k i * (2 * wlsCovariate k t i * covD k t i)| +
            |2 * wlsS1 k t * s1D k t| := abs_sub _ _
        _ ≤ 2 * C1 + 2 * C1 := add_le_add h1 h2
        _ = 4 * C1 := by ring
    have hdiff_bd : |wlsCovariate k t j - wlsS1 k t| ≤ 1 := by
      have hc0 := (wlsCovariate_pos k t j).le
      have hc1 := wlsCovariate_le_one ht_neg j
      have hs0 := wlsS1_nonneg hk0 t
      have hs1 := wlsS1_le_one hk0 ht_neg
      rw [abs_le]
      constructor <;> linarith
    have hw_le : normWlsWeight k j ≤ 2 / (k : ℝ) := by
      rw [normWlsWeight_eq hk0 j]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
      rw [div_le_div_iff₀ (by positivity) hk_pos]
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hfrac_bd :
        |((covD k t j - s1D k t) * wlsS2 k t - (wlsCovariate k t j - wlsS1 k t) * s2D k t) /
            wlsS2 k t ^ 2| ≤ (2 * C1) / c + 4 * C1 / c ^ 2 := by
      have hsplit :
          ((covD k t j - s1D k t) * wlsS2 k t - (wlsCovariate k t j - wlsS1 k t) * s2D k t) /
              wlsS2 k t ^ 2 =
            (covD k t j - s1D k t) / wlsS2 k t -
              (wlsCovariate k t j - wlsS1 k t) * s2D k t / wlsS2 k t ^ 2 := by
        have hne := hS2_pos.ne'
        field_simp
      rw [hsplit]
      have hA : |(covD k t j - s1D k t) / wlsS2 k t| ≤ (2 * C1) / c := by
        rw [abs_div, abs_of_pos hS2_pos]
        have hnum : |covD k t j - s1D k t| ≤ 2 * C1 := by
          calc
            |covD k t j - s1D k t| ≤ |covD k t j| + |s1D k t| := abs_sub _ _
            _ ≤ C1 + C1 := add_le_add (hcovD_bd j) hs1D_bd
            _ = 2 * C1 := by ring
        exact div_le_div₀ (by positivity) hnum hc hS2_t
      have hB : |(wlsCovariate k t j - wlsS1 k t) * s2D k t / wlsS2 k t ^ 2| ≤ 4 * C1 / c ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hS2_pos)]
        have hnum : |wlsCovariate k t j - wlsS1 k t| * |s2D k t| ≤ 4 * C1 := by
          calc
            |wlsCovariate k t j - wlsS1 k t| * |s2D k t| ≤ 1 * (4 * C1) :=
              mul_le_mul hdiff_bd hs2D_bd (abs_nonneg _) zero_le_one
            _ = 4 * C1 := one_mul _
        exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hc)
          (pow_le_pow_left₀ hc.le hS2_t 2)
      exact (abs_sub _ _).trans (add_le_add hA hB)
    dsimp only [w']
    rw [abs_mul, abs_of_pos (normWlsWeight_pos hk0 j)]
    calc
      normWlsWeight k j *
          |((covD k t j - s1D k t) * wlsS2 k t - (wlsCovariate k t j - wlsS1 k t) * s2D k t) /
            wlsS2 k t ^ 2|
          ≤ (2 / (k : ℝ)) * ((2 * C1) / c + 4 * C1 / c ^ 2) :=
            mul_le_mul hw_le hfrac_bd (abs_nonneg _) (by positivity)
      _ = 2 * ((2 * C1) / c + 4 * C1 / c ^ 2) / (k : ℝ) := by ring

/-- Uniform $C^1$ derivative bound on the WLS intercept weights over $[3\rho/2, \rho/2]$ for
$k \ge 8$. -/
theorem exists_c1_wlsInterceptWeight {ρ : ℝ} (hρ : ρ < 0) :
    ∃ (w' : (k : ℕ) → ℝ → Fin k → ℝ) (M : ℝ), 0 < M ∧
      ∀ k : ℕ, 8 ≤ k → ∀ j : Fin k,
        (∀ t ∈ Icc (3 * ρ / 2) (ρ / 2),
          HasDerivAt (fun s : ℝ ↦ wlsInterceptWeight k s j) (w' k t j) t) ∧
        ContinuousOn (fun t : ℝ ↦ w' k t j) (Icc (3 * ρ / 2) (ρ / 2)) ∧
        (∀ t ∈ Icc (3 * ρ / 2) (ρ / 2), |w' k t j| ≤ M / (k : ℝ)) := by
  obtain ⟨m', Mm, hMm, hm'⟩ := exists_c1_wlsSlopeWeight hρ
  obtain ⟨c, hc, hS2_ge⟩ := exists_pos_le_wlsS2_on_Icc hρ
  set C1 : ℝ := 2 / (-ρ)
  have hC1 : 0 < C1 := by dsimp [C1]; exact div_pos zero_lt_two (neg_pos.mpr hρ)
  let covD : (k : ℕ) → ℝ → Fin k → ℝ := fun k t j ↦
    -(Real.log (((j : ℝ) + 1) / ((k : ℝ) + 1)) * wlsCovariate k t j)
  let s1D : (k : ℕ) → ℝ → ℝ := fun k t ↦ ∑ i : Fin k, normWlsWeight k i * covD k t i
  let w' : (k : ℕ) → ℝ → Fin k → ℝ := fun k t j ↦
    -(s1D k t * wlsSlopeWeight k t j + wlsS1 k t * m' k t j)
  refine ⟨w', C1 * (2 / c) + Mm, by positivity, fun k hk j ↦ ?_⟩
  have hk0 : 0 < k := by omega
  obtain ⟨hmd, hmc, hmbd⟩ := hm' k hk j
  have hcov_cont : ∀ i : Fin k, Continuous (fun t : ℝ ↦ wlsCovariate k t i) := fun i ↦ by
    have hu : 0 < ((i : ℝ) + 1) / ((k : ℝ) + 1) := by positivity
    have hfun : (fun t : ℝ ↦ wlsCovariate k t i) =
        fun t : ℝ ↦ (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ (-t) := by
      ext t; exact wlsCovariate_def k t i
    rw [hfun]
    exact Continuous.rpow continuous_const continuous_neg fun _ ↦ Or.inl hu.ne'
  have hcovD_cont : ∀ i : Fin k, Continuous (fun t : ℝ ↦ covD k t i) := fun i ↦
    (continuous_const.mul (hcov_cont i)).neg
  have hs1_cont : Continuous (fun t : ℝ ↦ wlsS1 k t) := by
    have hfun : (fun t : ℝ ↦ wlsS1 k t) =
        fun t : ℝ ↦ ∑ i : Fin k, normWlsWeight k i * wlsCovariate k t i := by
      ext t; exact wlsS1_def k t
    rw [hfun]
    fun_prop
  have hs2_cont : Continuous (fun t : ℝ ↦ wlsS2 k t) := by
    have hfun : (fun t : ℝ ↦ wlsS2 k t) =
        fun t : ℝ ↦ (∑ i : Fin k, normWlsWeight k i * wlsCovariate k t i ^ 2) - wlsS1 k t ^ 2 := by
      ext t; exact wlsS2_def k t
    rw [hfun]
    fun_prop
  have hs1D_cont : Continuous (fun t : ℝ ↦ s1D k t) := by
    dsimp only [s1D]
    fun_prop
  have hs1_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ wlsS1 k s) (s1D k t) t := fun t ↦ by
    have hfun : (fun s : ℝ ↦ wlsS1 k s) =
        fun s : ℝ ↦ ∑ i : Fin k, normWlsWeight k i * wlsCovariate k s i := by
      ext s; exact wlsS1_def k s
    rw [hfun]
    exact HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_wlsCovariate k i t).const_mul _
  have hm_cont : ContinuousOn (fun t : ℝ ↦ wlsSlopeWeight k t j) (Icc (3 * ρ / 2) (ρ / 2)) := by
    have hfun : (fun t : ℝ ↦ wlsSlopeWeight k t j) =
        fun t : ℝ ↦ normWlsWeight k j * (wlsCovariate k t j - wlsS1 k t) / wlsS2 k t := by
      ext t; exact wlsSlopeWeight_def k t j
    rw [hfun]
    refine ContinuousOn.div ?_ hs2_cont.continuousOn fun t ht ↦
      (lt_of_lt_of_le hc (hS2_ge k hk t ht)).ne'
    exact (continuous_const.mul ((hcov_cont j).sub hs1_cont)).continuousOn
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hfun : (fun s : ℝ ↦ wlsInterceptWeight k s j) =
        fun s : ℝ ↦ normWlsWeight k j - wlsS1 k s * wlsSlopeWeight k s j := by
      ext s
      rw [wlsInterceptWeight_def, wlsSlopeWeight_def]
      ring
    rw [hfun]
    have hprod := (hs1_deriv t).fun_mul (hmd t ht)
    have hsub := (hasDerivAt_const t (normWlsWeight k j)).fun_sub hprod
    have hval : 0 - (s1D k t * wlsSlopeWeight k t j + wlsS1 k t * m' k t j) = w' k t j := by
      dsimp only [w']; ring
    rwa [hval] at hsub
  · exact ((hs1D_cont.continuousOn.mul hm_cont).add (hs1_cont.continuousOn.mul hmc)).neg
  · intro t ht
    have ht_neg : t ≤ 0 := le_trans ht.2 (by linarith)
    have hS2_t : c ≤ wlsS2 k t := hS2_ge k hk t ht
    have hS2_pos : 0 < wlsS2 k t := lt_of_lt_of_le hc hS2_t
    have hs1D_bd : |s1D k t| ≤ C1 := by
      calc
        |s1D k t| ≤ ∑ i : Fin k, |normWlsWeight k i * covD k t i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin k, normWlsWeight k i * C1 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_of_pos (normWlsWeight_pos hk0 i)]
              exact mul_le_mul_of_nonneg_left (abs_covDeriv_le hρ ht.2 i)
                (normWlsWeight_pos hk0 i).le
        _ = C1 := by rw [← Finset.sum_mul, sum_normWlsWeight hk0, one_mul]
    have hw_le : normWlsWeight k j ≤ 2 / (k : ℝ) := by
      rw [normWlsWeight_eq hk0 j]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
      rw [div_le_div_iff₀ (by positivity) hk_pos]
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hm_bd : |wlsSlopeWeight k t j| ≤ (2 / c) / (k : ℝ) := by
      rw [wlsSlopeWeight_def, abs_div, abs_mul, abs_of_pos (normWlsWeight_pos hk0 j),
        abs_of_pos hS2_pos]
      have hdiff : |wlsCovariate k t j - wlsS1 k t| ≤ 1 := by
        have hc0 := (wlsCovariate_pos k t j).le
        have hc1 := wlsCovariate_le_one ht_neg j
        have hs0 := wlsS1_nonneg hk0 t
        have hs1 := wlsS1_le_one hk0 ht_neg
        rw [abs_le]
        constructor <;> linarith
      have hnum : normWlsWeight k j * |wlsCovariate k t j - wlsS1 k t| ≤ 2 / (k : ℝ) := by
        calc
          normWlsWeight k j * |wlsCovariate k t j - wlsS1 k t| ≤ (2 / (k : ℝ)) * 1 :=
            mul_le_mul hw_le hdiff (abs_nonneg _) (by positivity)
          _ = 2 / (k : ℝ) := mul_one _
      calc
        normWlsWeight k j * |wlsCovariate k t j - wlsS1 k t| / wlsS2 k t
            ≤ (2 / (k : ℝ)) / c := div_le_div₀ (by positivity) hnum hc hS2_t
        _ = (2 / c) / (k : ℝ) := by ring
    dsimp only [w']
    rw [abs_neg]
    calc
      |s1D k t * wlsSlopeWeight k t j + wlsS1 k t * m' k t j|
          ≤ |s1D k t * wlsSlopeWeight k t j| + |wlsS1 k t * m' k t j| := abs_add_le _ _
      _ = |s1D k t| * |wlsSlopeWeight k t j| + |wlsS1 k t| * |m' k t j| := by
            rw [abs_mul, abs_mul]
      _ ≤ C1 * ((2 / c) / (k : ℝ)) + 1 * (Mm / (k : ℝ)) := by
            have hs1_abs : |wlsS1 k t| ≤ 1 := by
              rw [abs_of_nonneg (wlsS1_nonneg hk0 t)]
              exact wlsS1_le_one hk0 ht_neg
            exact add_le_add
              (mul_le_mul hs1D_bd hm_bd (abs_nonneg _) hC1.le)
              (mul_le_mul hs1_abs (hmbd t ht) (abs_nonneg _) zero_le_one)
      _ = (C1 * (2 / c) + Mm) / (k : ℝ) := by ring

/-! ### Finite-Sum Cauchy--Schwarz Stochastic Equicontinuity Engine -/

private theorem intervalIntegral_sq_le_mul_integral_sq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    (∫ s in a..b, f s) ^ 2 ≤ (b - a) * ∫ s in a..b, f s ^ 2 := by
  by_cases heq : a = b
  · subst heq; simp
  have hlt : a < b := lt_of_le_of_ne hab heq
  set I : ℝ := ∫ s in a..b, f s
  have hint_f : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hint_f2 : IntervalIntegrable (fun s ↦ f s ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hnonneg : 0 ≤ ∫ s in a..b, ((b - a) * f s - I) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg _
  have hexp :
      (∫ s in a..b, ((b - a) * f s - I) ^ 2) =
        (b - a) ^ 2 * (∫ s in a..b, f s ^ 2) - (b - a) * I ^ 2 := by
    have hpt : (fun s ↦ ((b - a) * f s - I) ^ 2) =
        fun s ↦ (b - a) ^ 2 * f s ^ 2 - 2 * (b - a) * I * f s + I ^ 2 := by
      ext s; ring
    rw [hpt]
    have h1 : IntervalIntegrable (fun s ↦ (b - a) ^ 2 * f s ^ 2) volume a b :=
      hint_f2.const_mul _
    have h2 : IntervalIntegrable (fun s ↦ 2 * (b - a) * I * f s) volume a b :=
      hint_f.const_mul _
    have h3 : IntervalIntegrable (fun _ : ℝ ↦ I ^ 2) volume a b :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_add (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [I]
    ring
  rw [hexp] at hnonneg
  have hpos : 0 < b - a := sub_pos.mpr hlt
  nlinarith

/-- Cauchy--Schwarz integral bound $(\int_u^v f)^2 \le |v - u| \int_a^b f^2$ on $[a, b]$. -/
theorem intervalIntegral_sub_sq_le {f : ℝ → ℝ} {a b u v : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    (∫ s in u..v, f s) ^ 2 ≤ |v - u| * ∫ s in a..b, f s ^ 2 := by
  have hab : a ≤ b := le_trans hu.1 hu.2
  have hf2 : ContinuousOn (fun s ↦ f s ^ 2) (Icc a b) := hf.pow 2
  rcases le_total u v with huv | hvu
  · have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    have hcs := intervalIntegral_sq_le_mul_integral_sq huv (hf.mono hsub)
    have hmono : ∫ s in u..v, f s ^ 2 ≤ ∫ s in a..b, f s ^ 2 := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((hf2.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc (μ := volume) hu.1)
        ((hf2.mono (Icc_subset_Icc hu.1 hv.2)).intervalIntegrable_of_Icc (μ := volume) huv)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        ((hf2.mono (Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc (μ := volume) hv.1)
        ((hf2.mono (Icc_subset_Icc hv.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hv.2)
      have hn1 : 0 ≤ ∫ s in a..u, f s ^ 2 :=
        intervalIntegral.integral_nonneg hu.1 fun _ _ ↦ sq_nonneg _
      have hn2 : 0 ≤ ∫ s in v..b, f s ^ 2 :=
        intervalIntegral.integral_nonneg hv.2 fun _ _ ↦ sq_nonneg _
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hcs.trans (mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr huv))
  · rw [intervalIntegral.integral_symm, neg_sq]
    have hsub : Icc v u ⊆ Icc a b := Icc_subset_Icc hv.1 hu.2
    have hcs := intervalIntegral_sq_le_mul_integral_sq hvu (hf.mono hsub)
    have hmono : ∫ s in v..u, f s ^ 2 ≤ ∫ s in a..b, f s ^ 2 := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((hf2.mono (Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc (μ := volume) hv.1)
        ((hf2.mono (Icc_subset_Icc hv.1 hu.2)).intervalIntegrable_of_Icc (μ := volume) hvu)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        ((hf2.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc (μ := volume) hu.1)
        ((hf2.mono (Icc_subset_Icc hu.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hu.2)
      have hn1 : 0 ≤ ∫ s in a..v, f s ^ 2 :=
        intervalIntegral.integral_nonneg hv.1 fun _ _ ↦ sq_nonneg _
      have hn2 : 0 ≤ ∫ s in u..b, f s ^ 2 :=
        intervalIntegral.integral_nonneg hu.2 fun _ _ ↦ sq_nonneg _
      linarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hcs.trans (mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hvu))

private theorem intervalIntegrable_fin_sum {k : ℕ} {f : Fin k → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i : Fin k, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun s ↦ ∑ i : Fin k, f i s) volume a b := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact (ih fun i ↦ hf i.castSucc).add (hf (Fin.last m))

private theorem intervalIntegral_fin_sum {k : ℕ} {f : Fin k → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i : Fin k, IntervalIntegrable (f i) volume a b) :
    (∫ s in a..b, ∑ i : Fin k, f i s) = ∑ i : Fin k, ∫ s in a..b, f i s := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp_rw [Fin.sum_univ_castSucc]
    rw [intervalIntegral.integral_add
      (intervalIntegrable_fin_sum fun i ↦ hf i.castSucc) (hf (Fin.last m)),
      ih fun i ↦ hf i.castSucc]

private theorem integrable_fin_sum_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {f : Fin k → Ω → ℝ} (hf : ∀ i : Fin k, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i : Fin k, f i ω) P := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact (ih fun i ↦ hf i.castSucc).add (hf (Fin.last m))

private theorem integral_fin_sum_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {f : Fin k → Ω → ℝ} (hf : ∀ i : Fin k, Integrable (f i) P) :
    (∫ ω, ∑ i : Fin k, f i ω ∂P) = ∑ i : Fin k, ∫ ω, f i ω ∂P := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp_rw [Fin.sum_univ_castSucc]
    rw [integral_add (integrable_fin_sum_local fun i ↦ hf i.castSucc) (hf (Fin.last m)),
      ih fun i ↦ hf i.castSucc]

private theorem tendsto_measureReal_abs_sqrt_sum_weight_sub_of_c1 {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {ρhat : (k : ℕ) → Ω k → ℝ}
    (hρhat : ∀ η : ℝ, 0 < η →
      Tendsto (fun k ↦ (P k).real {ω | η ≤ |ρhat k ω - ρ|}) atTop (𝓝 0))
    {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hindep : ∀ k, iIndepFun (Z k) (P k))
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k))
    {w w' : (k : ℕ) → ℝ → Fin k → ℝ} {M : ℝ} (hM : 0 < M)
    (hw : ∀ k : ℕ, 8 ≤ k → ∀ j : Fin k,
      (∀ t ∈ Icc (3 * ρ / 2) (ρ / 2), HasDerivAt (fun s : ℝ ↦ w k s j) (w' k t j) t) ∧
      ContinuousOn (fun t : ℝ ↦ w' k t j) (Icc (3 * ρ / 2) (ρ / 2)) ∧
      (∀ t ∈ Icc (3 * ρ / 2) (ρ / 2), |w' k t j| ≤ M / (k : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦
      (P k).real {ω | ε ≤ |√(k : ℝ) * ∑ j : Fin k,
        (w k (ρhat k ω) j - w k ρ j) * (Z k j ω - (γ + b k * wlsCovariate k ρ j))|})
      atTop (𝓝 0) := by
  set a : ℝ := 3 * ρ / 2
  set bI : ℝ := ρ / 2
  set δ : ℝ := -ρ / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hab : a ≤ bI := by dsimp [a, bI]; linarith
  have hba_eq : bI - a = 2 * δ := by dsimp [a, bI, δ]; ring
  have hρ_mem : ρ ∈ Icc a bI := ⟨by dsimp [a]; linarith, by dsimp [bI]; linarith⟩
  have hb_small : ∀ᶠ k in atTop, |b k| ≤ γ / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hb).eventually (Iic_mem_nhds (by positivity))
  rw [Metric.tendsto_atTop]
  intro τ hτ
  set K : ℝ := 8 * δ * M ^ 2 * γ ^ 2
  have hK : 0 < K := by positivity
  set η : ℝ := min δ (τ * ε ^ 2 / (4 * K))
  have hη_pos : 0 < η := lt_min hδ (by positivity)
  have hη_le_δ : η ≤ δ := min_le_left _ _
  have hη_bound : η * K / ε ^ 2 ≤ τ / 4 := by
    have h1 : η ≤ τ * ε ^ 2 / (4 * K) := min_le_right _ _
    have h2 : η * K ≤ τ * ε ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right h1 hK.le
      have hK0 : K ≠ 0 := hK.ne'
      have heq : τ * ε ^ 2 / (4 * K) * K = τ * ε ^ 2 / 4 := by field_simp
      linarith
    rw [div_le_iff₀ (sq_pos_of_pos hε)]
    linarith
  have hρhat_ev : ∀ᶠ k in atTop, (P k).real {ω | η ≤ |ρhat k ω - ρ|} < τ / 2 :=
    (hρhat η hη_pos).eventually (gt_mem_nhds (by linarith))
  have hall_ev : ∀ᶠ k in atTop,
      (P k).real {ω | ε ≤ |√(k : ℝ) * ∑ j : Fin k,
        (w k (ρhat k ω) j - w k ρ j) * (Z k j ω - (γ + b k * wlsCovariate k ρ j))|} < τ := by
    filter_upwards [eventually_ge_atTop 8, hlaw, hb_small, hρhat_ev] with k hk8 hlaw_k hbk hρ_sm
    have hk0 : 0 < k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
    let μ : Fin k → ℝ := fun j ↦ γ + b k * wlsCovariate k ρ j
    let ξ : Fin k → Ω k → ℝ := fun j ω ↦ Z k j ω - μ j
    have hμ_pos : ∀ j : Fin k, 0 < μ j := fun j ↦ by
      have hcov_pos : 0 < wlsCovariate k ρ j := wlsCovariate_pos k ρ j
      have hcov_le : wlsCovariate k ρ j ≤ 1 := wlsCovariate_le_one hρ.le j
      have habs : |b k * wlsCovariate k ρ j| ≤ γ / 2 := by
        rw [abs_mul, abs_of_pos hcov_pos]; nlinarith
      dsimp only [μ]; linarith [(abs_le.mp habs).1]
    have hμ_ub : ∀ j : Fin k, μ j ≤ 2 * γ := fun j ↦ by
      have hcov_pos : 0 < wlsCovariate k ρ j := wlsCovariate_pos k ρ j
      have hcov_le : wlsCovariate k ρ j ≤ 1 := wlsCovariate_le_one hρ.le j
      have habs : |b k * wlsCovariate k ρ j| ≤ γ / 2 := by
        rw [abs_mul, abs_of_pos hcov_pos]; nlinarith
      dsimp only [μ]; linarith [(abs_le.mp habs).2]
    have hξ_mem : ∀ j : Fin k, MemLp (ξ j) 2 (P k) := fun j ↦
      ((hlaw_k j).memLp (TauCeti.Probability.memLp_id_expMeasure (inv_pos.mpr (hμ_pos j)))).sub
        (memLp_const _)
    have hξ_int : ∀ j : Fin k, Integrable (ξ j) (P k) := fun j ↦ (hξ_mem j).integrable one_le_two
    have hξ_mean : ∀ j : Fin k, ∫ ω, ξ j ω ∂(P k) = 0 := fun j ↦ by
      dsimp only [ξ]
      have hZ_int : Integrable (Z k j) (P k) :=
        ((hlaw_k j).memLp
          (TauCeti.Probability.memLp_id_expMeasure (inv_pos.mpr (hμ_pos j)))).integrable one_le_two
      rw [integral_sub hZ_int (integrable_const _), integral_const, probReal_univ, one_smul,
        integral_of_hasLaw_expMeasure (hμ_pos j) (hlaw_k j), sub_self]
    have hξ_sq : ∀ j : Fin k, ∫ ω, ξ j ω ^ 2 ∂(P k) = μ j ^ 2 := fun j ↦ by
      have hv := variance_eq_sub (hξ_mem j)
      change variance (ξ j) (P k) = ∫ ω, ξ j ω ^ 2 ∂(P k) - (∫ ω, ξ j ω ∂(P k)) ^ 2 at hv
      rw [hξ_mean j, zero_pow two_ne_zero, sub_zero] at hv
      rw [← hv]
      dsimp only [ξ]
      rw [variance_sub_const (hlaw_k j).aemeasurable.aestronglyMeasurable _,
        variance_of_hasLaw_expMeasure (hμ_pos j) (hlaw_k j)]
    have hξ_indep : iIndepFun ξ (P k) :=
      (hindep k).comp (fun j x ↦ x - μ j) fun _ ↦ measurable_id.sub measurable_const
    let G : Fin k → Fin k → ℝ := fun i j ↦ ∫ s in a..bI, w' k s i * w' k s j
    let Q : Ω k → ℝ := fun ω ↦
      (k : ℝ) * ∑ i : Fin k, ∑ j : Fin k, G i j * (ξ i ω * ξ j ω)
    have hQ_eq : ∀ ω,
        Q ω = ∫ s in a..bI, (√(k : ℝ) * ∑ j : Fin k, w' k s j * ξ j ω) ^ 2 := fun ω ↦ by
      have hexp :
          (fun s : ℝ ↦ (√(k : ℝ) * ∑ j : Fin k, w' k s j * ξ j ω) ^ 2) =
            fun s : ℝ ↦ (k : ℝ) * ∑ i : Fin k, ∑ j : Fin k,
              (w' k s i * w' k s j) * (ξ i ω * ξ j ω) := by
        ext s
        rw [mul_pow, Real.sq_sqrt hk_pos.le, sq, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      dsimp only [Q, G]
      rw [hexp, intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral_fin_sum (k := k)
        (f := fun i s ↦ ∑ j : Fin k, w' k s i * w' k s j * (ξ i ω * ξ j ω))]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [intervalIntegral_fin_sum (k := k)
          (f := fun j s ↦ w' k s i * w' k s j * (ξ i ω * ξ j ω))]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [intervalIntegral.integral_mul_const]
        · intro j
          exact (((hw k hk8 i).2.1.mul (hw k hk8 j).2.1).mul
            continuousOn_const).intervalIntegrable_of_Icc (μ := volume) hab
      · intro i
        refine ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab ?_
        have hcont : ContinuousOn
            (fun s ↦ ∑ j : Fin k, w' k s i * w' k s j * (ξ i ω * ξ j ω)) (Icc a bI) := by
          have hi := (hw k hk8 i).2.1
          have hj := fun j : Fin k ↦ (hw k hk8 j).2.1
          fun_prop
        exact hcont
    have hQ_nonneg : ∀ ω, 0 ≤ Q ω := fun ω ↦ by
      rw [hQ_eq ω]
      exact intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hQ_int : Integrable Q (P k) := by
      refine Integrable.const_mul ?_ _
      refine integrable_fin_sum_local fun i ↦ ?_
      refine integrable_fin_sum_local fun j ↦ ?_
      exact ((hξ_mem i).integrable_mul (hξ_mem j)).const_mul _
    have hQ_expect : ∫ ω, Q ω ∂(P k) ≤ K := by
      dsimp only [Q]
      rw [integral_const_mul, integral_fin_sum_local]
      · have hdiag :
            (∑ i : Fin k, ∫ ω, (∑ j : Fin k, G i j * (ξ i ω * ξ j ω)) ∂(P k)) =
              ∑ i : Fin k, G i i * μ i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_fin_sum_local]
          · rw [Finset.sum_eq_single i]
            · rw [integral_const_mul]
              have hsq' : (fun ω ↦ ξ i ω * ξ i ω) = fun ω ↦ ξ i ω ^ 2 := by ext ω; ring
              rw [hsq', hξ_sq i]
            · intro j _ hji
              rw [integral_const_mul]
              have hind : IndepFun (ξ i) (ξ j) (P k) := hξ_indep.indepFun (Ne.symm hji)
              have hv_add := hind.variance_add (hξ_mem i) (hξ_mem j)
              have hv_sum := variance_eq_sub ((hξ_mem i).add (hξ_mem j))
              have hvi := variance_eq_sub (hξ_mem i)
              have hvj := variance_eq_sub (hξ_mem j)
              change variance (ξ i + ξ j) (P k) =
                ∫ ω, (ξ i ω + ξ j ω) ^ 2 ∂(P k) - (∫ ω, (ξ i ω + ξ j ω) ∂(P k)) ^ 2 at hv_sum
              change variance (ξ i) (P k) =
                ∫ ω, ξ i ω ^ 2 ∂(P k) - (∫ ω, ξ i ω ∂(P k)) ^ 2 at hvi
              change variance (ξ j) (P k) =
                ∫ ω, ξ j ω ^ 2 ∂(P k) - (∫ ω, ξ j ω ∂(P k)) ^ 2 at hvj
              have hmean_add : ∫ ω, (ξ i ω + ξ j ω) ∂(P k) = 0 := by
                rw [integral_add (hξ_int i) (hξ_int j), hξ_mean i, hξ_mean j, add_zero]
              rw [hmean_add, zero_pow two_ne_zero, sub_zero] at hv_sum
              rw [hξ_mean i, zero_pow two_ne_zero, sub_zero] at hvi
              rw [hξ_mean j, zero_pow two_ne_zero, sub_zero] at hvj
              have hsq_i : Integrable (fun ω ↦ ξ i ω ^ 2) (P k) := (hξ_mem i).integrable_sq
              have hsq_j : Integrable (fun ω ↦ ξ j ω ^ 2) (P k) := (hξ_mem j).integrable_sq
              have hmul_int : Integrable (fun ω ↦ 2 * (ξ i ω * ξ j ω)) (P k) :=
                ((hξ_mem i).integrable_mul (hξ_mem j)).const_mul 2
              have h12 : Integrable (fun ω ↦ ξ i ω ^ 2 + 2 * (ξ i ω * ξ j ω)) (P k) :=
                hsq_i.add hmul_int
              have hexp_sq :
                  ∫ ω, (ξ i ω + ξ j ω) ^ 2 ∂(P k) =
                    (∫ ω, ξ i ω ^ 2 ∂(P k)) + 2 * (∫ ω, ξ i ω * ξ j ω ∂(P k)) +
                      (∫ ω, ξ j ω ^ 2 ∂(P k)) := by
                have hpt : (fun ω ↦ (ξ i ω + ξ j ω) ^ 2) =
                    fun ω ↦ (ξ i ω ^ 2 + 2 * (ξ i ω * ξ j ω)) + ξ j ω ^ 2 := by ext ω; ring
                rw [hpt, integral_add h12 hsq_j, integral_add hsq_i hmul_int, integral_const_mul]
              have hcross : ∫ ω, ξ i ω * ξ j ω ∂(P k) = 0 := by linarith
              rw [hcross, mul_zero]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro j
            exact ((hξ_mem i).integrable_mul (hξ_mem j)).const_mul _
        rw [hdiag]
        have hG_bd : ∀ i : Fin k, G i i ≤ (2 * δ) * (M / (k : ℝ)) ^ 2 := fun i ↦ by
          dsimp only [G]
          have hle : ∀ s ∈ Icc a bI, w' k s i * w' k s i ≤ (M / (k : ℝ)) ^ 2 := fun s hs ↦ by
            have habs := (hw k hk8 i).2.2 s hs
            have h1 := sq_le_sq' (by linarith [(abs_le.mp habs).1]) (abs_le.mp habs).2
            linarith [show w' k s i * w' k s i = w' k s i ^ 2 by ring]
          have hint1 : IntervalIntegrable (fun s ↦ w' k s i * w' k s i) volume a bI :=
            ((hw k hk8 i).2.1.mul (hw k hk8 i).2.1).intervalIntegrable_of_Icc hab
          have hmono := intervalIntegral.integral_mono_on hab hint1 intervalIntegrable_const hle
          rw [intervalIntegral.integral_const, smul_eq_mul, hba_eq] at hmono
          exact hmono
        have hG_nonneg : ∀ i : Fin k, 0 ≤ G i i := fun i ↦
          intervalIntegral.integral_nonneg hab fun s _ ↦ mul_self_nonneg _
        calc
          (k : ℝ) * ∑ i : Fin k, G i i * μ i ^ 2
              ≤ (k : ℝ) * ∑ _i : Fin k, ((2 * δ) * (M / (k : ℝ)) ^ 2) * (2 * γ) ^ 2 := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hk_pos.le
                have hμ2 : μ i ^ 2 ≤ (2 * γ) ^ 2 :=
                  pow_le_pow_left₀ (hμ_pos i).le (hμ_ub i) 2
                exact mul_le_mul (hG_bd i) hμ2 (sq_nonneg _) (by positivity)
          _ = K := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                dsimp only [K]
                have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
                field_simp
                ring
      · intro i
        exact integrable_fin_sum_local fun j ↦
          ((hξ_mem i).integrable_mul (hξ_mem j)).const_mul _
    have hpt_le : ∀ ω, |ρhat k ω - ρ| < η →
        (√(k : ℝ) * ∑ j : Fin k, (w k (ρhat k ω) j - w k ρ j) * ξ j ω) ^ 2 ≤ η * Q ω := by
      intro ω hω
      have hmem : ρhat k ω ∈ Icc a bI := by
        have habs := abs_lt.mp hω
        exact ⟨by dsimp [a, δ] at *; linarith, by dsimp [bI, δ] at *; linarith⟩
      let f : ℝ → ℝ := fun s ↦ √(k : ℝ) * ∑ j : Fin k, w' k s j * ξ j ω
      let F : ℝ → ℝ := fun s ↦ √(k : ℝ) * ∑ j : Fin k, w k s j * ξ j ω
      have hf_cont : ContinuousOn f (Icc a bI) := by
        have hj := fun j : Fin k ↦ (hw k hk8 j).2.1
        dsimp only [f]
        fun_prop
      have hF_deriv : ∀ s ∈ Icc a bI, HasDerivAt F (f s) s := fun s hs ↦ by
        exact (HasDerivAt.fun_sum fun j _ ↦
          ((hw k hk8 j).1 s hs).mul_const (ξ j ω)).const_mul _
      have hsub_eq :
          √(k : ℝ) * ∑ j : Fin k, (w k (ρhat k ω) j - w k ρ j) * ξ j ω =
            F (ρhat k ω) - F ρ := by
        dsimp only [F]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hftc : ∫ s in ρ..(ρhat k ω), f s = F (ρhat k ω) - F ρ := by
        have hsub : uIcc ρ (ρhat k ω) ⊆ Icc a bI := uIcc_subset_Icc hρ_mem hmem
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hF_deriv s (hsub hs))
          ((hf_cont.mono hsub).intervalIntegrable)
      rw [hsub_eq, ← hftc, hQ_eq ω]
      have hcs := intervalIntegral_sub_sq_le hf_cont hρ_mem hmem
      exact hcs.trans (mul_le_mul_of_nonneg_right hω.le
        (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _))
    have hsubset :
        {ω | ε ≤ |√(k : ℝ) * ∑ j : Fin k, (w k (ρhat k ω) j - w k ρ j) * ξ j ω|} ⊆
          {ω | η ≤ |ρhat k ω - ρ|} ∪ {ω | ε ^ 2 / η ≤ Q ω} := by
      intro ω hω
      by_cases h1 : η ≤ |ρhat k ω - ρ|
      · exact Or.inl h1
      · refine Or.inr ?_
        have hlt : |ρhat k ω - ρ| < η := not_le.mp h1
        have hsq_ge : ε ^ 2 ≤
            (√(k : ℝ) * ∑ j : Fin k, (w k (ρhat k ω) j - w k ρ j) * ξ j ω) ^ 2 := by
          have := pow_le_pow_left₀ hε.le hω 2
          rwa [sq_abs] at this
        have hle := hsq_ge.trans (hpt_le ω hlt)
        change ε ^ 2 / η ≤ Q ω
        rw [div_le_iff₀ hη_pos]
        linarith
    have hmarkov : (P k).real {ω | ε ^ 2 / η ≤ Q ω} ≤ η * K / ε ^ 2 := by
      have hpos_t : 0 < ε ^ 2 / η := by positivity
      have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hQ_nonneg) hQ_int
        (ε ^ 2 / η)
      rw [← le_div_iff₀' hpos_t] at h1
      have h2 := h1.trans (div_le_div_of_nonneg_right hQ_expect hpos_t.le)
      have heq : K / (ε ^ 2 / η) = η * K / ε ^ 2 := by field_simp
      linarith [h2, heq]
    have hunion :
        (P k).real {ω | ε ≤ |√(k : ℝ) * ∑ j : Fin k, (w k (ρhat k ω) j - w k ρ j) * ξ j ω|} ≤
          (P k).real {ω | η ≤ |ρhat k ω - ρ|} + (P k).real {ω | ε ^ 2 / η ≤ Q ω} :=
      (measureReal_mono hsubset).trans (measureReal_union_le _ _)
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall_ev
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hN k hk

/-! ### Plug-In Perturbation for the WLS EVI Estimator (Random Consistent $\hat{\rho}_k$) -/

/-- **Random plug-in asymptotic equivalence for $\hat{\gamma}_{wls}^+$**: if $\hat{\rho}_k \to_p
\rho < 0$ (arbitrary dependence on $Z_k$) and $\sqrt{k} b_k \to 0$, then
$$\sqrt{k}\bigl(\hat{\gamma}_{wls}^+(\hat{\rho}_k) - \hat{\gamma}_{wls}^+(\rho)\bigr) \to_p 0.$$
-/
theorem tendsto_measureReal_abs_sqrt_mul_wlsEviEst_sub_of_consistent_rho {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {b : ℕ → ℝ} (hb : Tendsto (fun k : ℕ ↦ √(k : ℝ) * b k) atTop (𝓝 0))
    {ρhat : (k : ℕ) → Ω k → ℝ}
    (hρhat : ∀ η : ℝ, 0 < η →
      Tendsto (fun k ↦ (P k).real {ω | η ≤ |ρhat k ω - ρ|}) atTop (𝓝 0))
    {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hindep : ∀ k, iIndepFun (Z k) (P k))
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦
      (P k).real {ω | ε ≤ |√(k : ℝ) *
        (wlsEviEst k (ρhat k ω) (fun j ↦ Z k j ω) - wlsEviEst k ρ (fun j ↦ Z k j ω))|})
      atTop (𝓝 0) := by
  obtain ⟨w', M, hM, hw⟩ := exists_c1_wlsInterceptWeight hρ
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ (√(k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hprod : Tendsto (fun k : ℕ ↦ (√(k : ℝ))⁻¹ * (√(k : ℝ) * b k)) atTop (𝓝 0) := by
      simpa using hinv.mul hb
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hpos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
    field_simp [hpos.ne']
  have hstoch :=
    tendsto_measureReal_abs_sqrt_sum_weight_sub_of_c1 hγ hρ hb0 hρhat hindep hlaw hM hw
      (half_pos hε)
  set δ : ℝ := -ρ / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hρhat_δ := hρhat δ hδ
  have hbias_small : ∀ᶠ (k : ℕ) in atTop, |√(k : ℝ) * b k| * (M * δ) < ε / 2 := by
    have hlim : Tendsto (fun k : ℕ ↦ |√(k : ℝ) * b k| * (M * δ)) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs] using (tendsto_zero_iff_norm_tendsto_zero.mp hb).mul_const (M * δ)
    exact hlim.eventually (gt_mem_nhds (half_pos hε))
  have hsum_zero :
      Tendsto (fun k ↦
        (P k).real {ω | δ ≤ |ρhat k ω - ρ|} +
          (P k).real {ω | ε / 2 ≤ |√(k : ℝ) * ∑ j : Fin k,
            (wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) *
              (Z k j ω - (γ + b k * wlsCovariate k ρ j))|})
        atTop (𝓝 0) := by
    simpa using hρhat_δ.add hstoch
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 8, hbias_small] with k hk8 hbias_k
  have hk0 : 0 < k := by omega
  have hsub :
      {ω | ε ≤ |√(k : ℝ) *
        (wlsEviEst k (ρhat k ω) (fun j ↦ Z k j ω) - wlsEviEst k ρ (fun j ↦ Z k j ω))|} ⊆
        {ω | δ ≤ |ρhat k ω - ρ|} ∪
        {ω | ε / 2 ≤ |√(k : ℝ) * ∑ j : Fin k,
          (wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) *
            (Z k j ω - (γ + b k * wlsCovariate k ρ j))|} := by
    intro ω hω
    change ε ≤ |√(k : ℝ) *
      (wlsEviEst k (ρhat k ω) (fun j ↦ Z k j ω) - wlsEviEst k ρ (fun j ↦ Z k j ω))| at hω
    by_cases h1 : δ ≤ |ρhat k ω - ρ|
    · exact Or.inl h1
    · refine Or.inr ?_
      change ε / 2 ≤ |√(k : ℝ) * ∑ j : Fin k,
        (wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) *
          (Z k j ω - (γ + b k * wlsCovariate k ρ j))|
      have hlt : |ρhat k ω - ρ| < δ := not_le.mp h1
      have hmem : ρhat k ω ∈ Icc (3 * ρ / 2) (ρ / 2) := by
        have habs := abs_lt.mp hlt
        exact ⟨by dsimp [δ] at *; linarith, by dsimp [δ] at *; linarith⟩
      have hρ_mem : ρ ∈ Icc (3 * ρ / 2) (ρ / 2) := ⟨by linarith, by linarith⟩
      have hdiff_sum :
          √(k : ℝ) *
              (wlsEviEst k (ρhat k ω) (fun j ↦ Z k j ω) - wlsEviEst k ρ (fun j ↦ Z k j ω)) =
            (√(k : ℝ) * ∑ j : Fin k,
              (wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) *
                (Z k j ω - (γ + b k * wlsCovariate k ρ j))) +
            (√(k : ℝ) * b k) *
              ∑ j : Fin k,
                (wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) *
                  wlsCovariate k ρ j := by
        rw [wlsEviEst_eq_sum, wlsEviEst_eq_sum, ← Finset.sum_sub_distrib]
        have h1sum :
            ∑ j : Fin k, (wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) = 0 := by
          rw [Finset.sum_sub_distrib, sum_wlsInterceptWeight hk0, sum_wlsInterceptWeight hk0,
            sub_self]
        have hinner :
            (∑ j : Fin k,
                (wlsInterceptWeight k (ρhat k ω) j * Z k j ω -
                  wlsInterceptWeight k ρ j * Z k j ω)) =
              (∑ j : Fin k,
                (wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) *
                  (Z k j ω - (γ + b k * wlsCovariate k ρ j))) +
              b k *
                ∑ j : Fin k,
                  (wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) *
                    wlsCovariate k ρ j := by
          calc
            (∑ j : Fin k,
                (wlsInterceptWeight k (ρhat k ω) j * Z k j ω -
                  wlsInterceptWeight k ρ j * Z k j ω))
                = ∑ j : Fin k,
                    ((wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) *
                        (Z k j ω - (γ + b k * wlsCovariate k ρ j)) +
                      γ * (wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) +
                      b k *
                        ((wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) *
                          wlsCovariate k ρ j)) :=
                  Finset.sum_congr rfl fun j _ ↦ by ring
            _ = (∑ j : Fin k,
                  (wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) *
                    (Z k j ω - (γ + b k * wlsCovariate k ρ j))) +
                  γ * (∑ j : Fin k,
                    (wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j)) +
                  b k *
                    ∑ j : Fin k,
                      (wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) *
                        wlsCovariate k ρ j := by
                  simp only [Finset.sum_add_distrib, Finset.mul_sum]
            _ = _ := by rw [h1sum, mul_zero, add_zero]
        rw [hinner]
        ring
      have hbias_term :
          |(√(k : ℝ) * b k) *
              ∑ j : Fin k,
                (wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) *
                  wlsCovariate k ρ j| ≤ |√(k : ℝ) * b k| * (M * δ) := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hmv : ∀ j : Fin k,
            |wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j| ≤
              (M / (k : ℝ)) * δ := fun j ↦ by
          have hsub_I : uIcc ρ (ρhat k ω) ⊆ Icc (3 * ρ / 2) (ρ / 2) :=
            uIcc_subset_Icc hρ_mem hmem
          have hftc :
              ∫ s in ρ..(ρhat k ω), w' k s j =
                wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun s hs ↦ (hw k hk8 j).1 s (hsub_I hs))
              (((hw k hk8 j).2.1.mono hsub_I).intervalIntegrable)
          rw [← hftc]
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun s ↦ w' k s j) (C := M / (k : ℝ)) fun s hs ↦ by
              have hs' : s ∈ Icc (3 * ρ / 2) (ρ / 2) := hsub_I (Ioc_subset_Icc_self hs)
              rw [Real.norm_eq_abs]
              exact (hw k hk8 j).2.2 s hs'
          rw [Real.norm_eq_abs] at hbd
          exact hbd.trans (mul_le_mul_of_nonneg_left hlt.le (by positivity))
        calc
          |∑ j : Fin k,
              (wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) *
                wlsCovariate k ρ j|
              ≤ ∑ j : Fin k,
                  |(wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) *
                    wlsCovariate k ρ j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin k, (M / (k : ℝ)) * δ := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul, abs_of_pos (wlsCovariate_pos k ρ j)]
                exact (mul_le_mul_of_nonneg_right (hmv j) (wlsCovariate_pos k ρ j).le).trans
                  (mul_le_of_le_one_right (by positivity) (wlsCovariate_le_one hρ.le j))
          _ = M * δ := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
                field_simp
      have htri :
          |√(k : ℝ) *
              (wlsEviEst k (ρhat k ω) (fun j ↦ Z k j ω) - wlsEviEst k ρ (fun j ↦ Z k j ω))| ≤
            |√(k : ℝ) * ∑ j : Fin k,
              (wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) *
                (Z k j ω - (γ + b k * wlsCovariate k ρ j))| +
            |(√(k : ℝ) * b k) *
              ∑ j : Fin k,
                (wlsInterceptWeight k (ρhat k ω) j - wlsInterceptWeight k ρ j) *
                  wlsCovariate k ρ j| := by
        rw [hdiff_sum]
        exact abs_add_le _ _
      linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-! ### Sharp Repair of Lemma 4(ii) for Random Consistent $\hat{\rho}_k \to_p \rho < 0$ -/

/-- **Sharp repair of Lemma 4(ii) with random consistent $\hat{\rho}_k \to_p \rho < 0$**
(`(ii)`): for every $\alpha < 1/2$, if $b_k \to 0$, $k^\alpha b_k \to 0$, and
$\hat{\rho}_k \to_p \rho < 0$ (without assuming independence between $\hat{\rho}_k$ and $Z_k$),
then $k^\alpha \hat{b}_{n,k}(\hat{\rho}_k) \to_p 0$. -/
theorem tendsto_measureReal_rpow_mul_wlsSlopeEst_of_consistent_rho {Ω : ℕ → Type*}
    {mΩ : ∀ k, MeasurableSpace (Ω k)} {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {γ ρ α : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    (hα : α < 1 / 2) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hbα : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ α * b k) atTop (𝓝 0))
    {ρhat : (k : ℕ) → Ω k → ℝ}
    (hρhat : ∀ η : ℝ, 0 < η →
      Tendsto (fun k ↦ (P k).real {ω | η ≤ |ρhat k ω - ρ|}) atTop (𝓝 0))
    {Z : (k : ℕ) → Fin k → Ω k → ℝ}
    (hindep : ∀ k, iIndepFun (Z k) (P k))
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) (P k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦
      (P k).real {ω | ε ≤ |(k : ℝ) ^ α * wlsSlopeEst k (ρhat k ω) (fun j ↦ Z k j ω)|})
      atTop (𝓝 0) := by
  obtain ⟨w', M, hM, hw⟩ := exists_c1_wlsSlopeWeight hρ
  have hbase := tendsto_measureReal_rpow_mul_wlsSlopeEst_of_exp hγ hρ hα hb hbα hindep hlaw
    (half_pos hε)
  have hstoch :=
    tendsto_measureReal_abs_sqrt_sum_weight_sub_of_c1 hγ hρ hb hρhat hindep hlaw hM hw
      (show 0 < ε / 4 by linarith)
  set δ : ℝ := -ρ / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hρhat_δ := hρhat δ hδ
  have hbias_small : ∀ᶠ (k : ℕ) in atTop, |(k : ℝ) ^ α * b k| * (M * δ) < ε / 4 := by
    have hlim : Tendsto (fun k : ℕ ↦ |(k : ℝ) ^ α * b k| * (M * δ)) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs] using (tendsto_zero_iff_norm_tendsto_zero.mp hbα).mul_const (M * δ)
    exact hlim.eventually (gt_mem_nhds (by linarith))
  have hsum_zero :
      Tendsto (fun k ↦
        (P k).real {ω | ε / 2 ≤ |(k : ℝ) ^ α * wlsSlopeEst k ρ (fun j ↦ Z k j ω)|} +
          ((P k).real {ω | δ ≤ |ρhat k ω - ρ|} +
            (P k).real {ω | ε / 4 ≤ |√(k : ℝ) * ∑ j : Fin k,
              (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
                (Z k j ω - (γ + b k * wlsCovariate k ρ j))|}))
        atTop (𝓝 0) := by
    simpa using hbase.add (hρhat_δ.add hstoch)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 8, hbias_small] with k hk8 hbias_k
  have hk0 : 0 < k := by omega
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk0
  have hrpow_le_sqrt : (k : ℝ) ^ α ≤ √(k : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hk_ge1 hα.le
  have hsub :
      {ω | ε ≤ |(k : ℝ) ^ α * wlsSlopeEst k (ρhat k ω) (fun j ↦ Z k j ω)|} ⊆
        {ω | ε / 2 ≤ |(k : ℝ) ^ α * wlsSlopeEst k ρ (fun j ↦ Z k j ω)|} ∪
        ({ω | δ ≤ |ρhat k ω - ρ|} ∪
          {ω | ε / 4 ≤ |√(k : ℝ) * ∑ j : Fin k,
            (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
              (Z k j ω - (γ + b k * wlsCovariate k ρ j))|}) := by
    intro ω hω
    change ε ≤ |(k : ℝ) ^ α * wlsSlopeEst k (ρhat k ω) (fun j ↦ Z k j ω)| at hω
    by_cases h0 : ε / 2 ≤ |(k : ℝ) ^ α * wlsSlopeEst k ρ (fun j ↦ Z k j ω)|
    · exact Or.inl h0
    · refine Or.inr ?_
      by_cases h1 : δ ≤ |ρhat k ω - ρ|
      · exact Or.inl h1
      · refine Or.inr ?_
        change ε / 4 ≤ |√(k : ℝ) * ∑ j : Fin k,
          (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
            (Z k j ω - (γ + b k * wlsCovariate k ρ j))|
        have hlt : |ρhat k ω - ρ| < δ := not_le.mp h1
        have hmem : ρhat k ω ∈ Icc (3 * ρ / 2) (ρ / 2) := by
          have habs := abs_lt.mp hlt
          exact ⟨by dsimp [δ] at *; linarith, by dsimp [δ] at *; linarith⟩
        have hρ_mem : ρ ∈ Icc (3 * ρ / 2) (ρ / 2) := ⟨by linarith, by linarith⟩
        have hdiff_ge :
            ε / 2 ≤ |(k : ℝ) ^ α *
              (wlsSlopeEst k (ρhat k ω) (fun j ↦ Z k j ω) -
                wlsSlopeEst k ρ (fun j ↦ Z k j ω))| := by
          have htri :
              |(k : ℝ) ^ α * wlsSlopeEst k (ρhat k ω) (fun j ↦ Z k j ω)| ≤
                |(k : ℝ) ^ α * wlsSlopeEst k ρ (fun j ↦ Z k j ω)| +
                  |(k : ℝ) ^ α *
                    (wlsSlopeEst k (ρhat k ω) (fun j ↦ Z k j ω) -
                      wlsSlopeEst k ρ (fun j ↦ Z k j ω))| := by
            have heq : (k : ℝ) ^ α * wlsSlopeEst k (ρhat k ω) (fun j ↦ Z k j ω) =
                (k : ℝ) ^ α * wlsSlopeEst k ρ (fun j ↦ Z k j ω) +
                  (k : ℝ) ^ α *
                    (wlsSlopeEst k (ρhat k ω) (fun j ↦ Z k j ω) -
                      wlsSlopeEst k ρ (fun j ↦ Z k j ω)) := by ring
            rw [heq]
            exact abs_add_le _ _
          linarith [not_le.mp h0]
        have hdiff_sum :
            (k : ℝ) ^ α *
                (wlsSlopeEst k (ρhat k ω) (fun j ↦ Z k j ω) -
                  wlsSlopeEst k ρ (fun j ↦ Z k j ω)) =
              ((k : ℝ) ^ α * ∑ j : Fin k,
                (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
                  (Z k j ω - (γ + b k * wlsCovariate k ρ j))) +
              ((k : ℝ) ^ α * b k) *
                ∑ j : Fin k,
                  (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
                    wlsCovariate k ρ j := by
          rw [wlsSlopeEst_eq_sum, wlsSlopeEst_eq_sum, ← Finset.sum_sub_distrib]
          have h1sum :
              ∑ j : Fin k, (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) = 0 := by
            rw [Finset.sum_sub_distrib, sum_wlsSlopeWeight hk0, sum_wlsSlopeWeight hk0, sub_self]
          have hinner :
              (∑ j : Fin k,
                  (wlsSlopeWeight k (ρhat k ω) j * Z k j ω -
                    wlsSlopeWeight k ρ j * Z k j ω)) =
                (∑ j : Fin k,
                  (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
                    (Z k j ω - (γ + b k * wlsCovariate k ρ j))) +
                b k *
                  ∑ j : Fin k,
                    (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
                      wlsCovariate k ρ j := by
            calc
              (∑ j : Fin k,
                  (wlsSlopeWeight k (ρhat k ω) j * Z k j ω -
                    wlsSlopeWeight k ρ j * Z k j ω))
                  = ∑ j : Fin k,
                      ((wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
                          (Z k j ω - (γ + b k * wlsCovariate k ρ j)) +
                        γ * (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) +
                        b k *
                          ((wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
                            wlsCovariate k ρ j)) :=
                    Finset.sum_congr rfl fun j _ ↦ by ring
              _ = (∑ j : Fin k,
                    (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
                      (Z k j ω - (γ + b k * wlsCovariate k ρ j))) +
                    γ * (∑ j : Fin k,
                      (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j)) +
                    b k *
                      ∑ j : Fin k,
                        (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
                          wlsCovariate k ρ j := by
                    simp only [Finset.sum_add_distrib, Finset.mul_sum]
              _ = _ := by rw [h1sum, mul_zero, add_zero]
          rw [hinner]
          ring
        have hbias_term :
            |((k : ℝ) ^ α * b k) *
                ∑ j : Fin k,
                  (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
                    wlsCovariate k ρ j| ≤ |(k : ℝ) ^ α * b k| * (M * δ) := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hmv : ∀ j : Fin k,
              |wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j| ≤
                (M / (k : ℝ)) * δ := fun j ↦ by
            have hsub_I : uIcc ρ (ρhat k ω) ⊆ Icc (3 * ρ / 2) (ρ / 2) :=
              uIcc_subset_Icc hρ_mem hmem
            have hftc :
                ∫ s in ρ..(ρhat k ω), w' k s j =
                  wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j :=
              intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun s hs ↦ (hw k hk8 j).1 s (hsub_I hs))
                (((hw k hk8 j).2.1.mono hsub_I).intervalIntegrable)
            rw [← hftc]
            have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
              (f := fun s ↦ w' k s j) (C := M / (k : ℝ)) fun s hs ↦ by
                have hs' : s ∈ Icc (3 * ρ / 2) (ρ / 2) := hsub_I (Ioc_subset_Icc_self hs)
                rw [Real.norm_eq_abs]
                exact (hw k hk8 j).2.2 s hs'
            rw [Real.norm_eq_abs] at hbd
            exact hbd.trans (mul_le_mul_of_nonneg_left hlt.le (by positivity))
          calc
            |∑ j : Fin k,
                (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
                  wlsCovariate k ρ j|
                ≤ ∑ j : Fin k,
                    |(wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
                      wlsCovariate k ρ j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin k, (M / (k : ℝ)) * δ := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  rw [abs_mul, abs_of_pos (wlsCovariate_pos k ρ j)]
                  exact (mul_le_mul_of_nonneg_right (hmv j) (wlsCovariate_pos k ρ j).le).trans
                    (mul_le_of_le_one_right (by positivity) (wlsCovariate_le_one hρ.le j))
            _ = M * δ := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
                  field_simp
        have hstoch_le :
            |(k : ℝ) ^ α * ∑ j : Fin k,
              (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
                (Z k j ω - (γ + b k * wlsCovariate k ρ j))| ≤
              |√(k : ℝ) * ∑ j : Fin k,
                (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
                  (Z k j ω - (γ + b k * wlsCovariate k ρ j))| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _),
            abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_right hrpow_le_sqrt (abs_nonneg _)
        have htri :
            |(k : ℝ) ^ α *
                (wlsSlopeEst k (ρhat k ω) (fun j ↦ Z k j ω) -
                  wlsSlopeEst k ρ (fun j ↦ Z k j ω))| ≤
              |(k : ℝ) ^ α * ∑ j : Fin k,
                (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
                  (Z k j ω - (γ + b k * wlsCovariate k ρ j))| +
              |((k : ℝ) ^ α * b k) *
                ∑ j : Fin k,
                  (wlsSlopeWeight k (ρhat k ω) j - wlsSlopeWeight k ρ j) *
                    wlsCovariate k ρ j| := by
          rw [hdiff_sum]
          exact abs_add_le _ _
        linarith
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))

/-- **Sharp repair of Lemma 4(ii) with random consistent $\hat{\rho}_k \to_p \rho < 0$**
(`(ii)`, fixed probability space): $k^\alpha \hat{b}_{n,k}(\hat{\rho}_k) \to_p 0$ as
$k \to \infty$ for every $\alpha < 1 / 2$ whenever $b_k \to 0$, $k^\alpha b_k \to 0$, and
$\hat{\rho}_k \to_p \rho < 0$. -/
theorem tendstoInMeasure_rpow_mul_wlsSlopeEst_of_consistent_rho {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ ρ α : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    (hα : α < 1 / 2) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hbα : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ α * b k) atTop (𝓝 0))
    {ρhat : ℕ → Ω → ℝ} (hρhat : TendstoInMeasure P ρhat atTop (fun _ ↦ ρ))
    {Z : (k : ℕ) → Fin k → Ω → ℝ}
    (hindep : ∀ k, iIndepFun (Z k) P)
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) P) :
    TendstoInMeasure P (fun (k : ℕ) ω ↦ (k : ℝ) ^ α * wlsSlopeEst k (ρhat k ω) (fun j ↦ Z k j ω))
      atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hρhat ⊢
  intro ε hε
  have hρhat' : ∀ η : ℝ, 0 < η →
      Tendsto (fun k ↦ P.real {ω | η ≤ |ρhat k ω - ρ|}) atTop (𝓝 0) := fun η hη ↦ by
    simpa [Real.norm_eq_abs] using hρhat η hη
  simpa [Real.norm_eq_abs] using
    tendsto_measureReal_rpow_mul_wlsSlopeEst_of_consistent_rho (P := fun _ ↦ P) hγ hρ hα hb hbα
      hρhat' hindep hlaw hε

/-- Weak consistency $\hat{b}_{n,k}(\hat{\rho}_k) \to_p 0$ for random consistent
$\hat{\rho}_k \to_p \rho < 0$ (specializing $\alpha = 0$). -/
theorem tendstoInMeasure_wlsSlopeEst_of_consistent_rho {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ ρ : ℝ} (hγ : 0 < γ) (hρ : ρ < 0)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {ρhat : ℕ → Ω → ℝ} (hρhat : TendstoInMeasure P ρhat atTop (fun _ ↦ ρ))
    {Z : (k : ℕ) → Fin k → Ω → ℝ}
    (hindep : ∀ k, iIndepFun (Z k) P)
    (hlaw : ∀ᶠ k in atTop,
      ∀ j : Fin k, HasLaw (Z k j) (expMeasure (γ + b k * wlsCovariate k ρ j)⁻¹) P) :
    TendstoInMeasure P (fun (k : ℕ) ω ↦ wlsSlopeEst k (ρhat k ω) (fun j ↦ Z k j ω)) atTop
      (fun _ ↦ 0) := by
  have hb0 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (0 : ℝ) * b k) atTop (𝓝 0) := by
    simpa using hb
  simpa using tendstoInMeasure_rpow_mul_wlsSlopeEst_of_consistent_rho hγ hρ
    (by norm_num : (0 : ℝ) < 1 / 2) hb hb0 hρhat hindep hlaw

end Papers.arxiv_2110_08570
