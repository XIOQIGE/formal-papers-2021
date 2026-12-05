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

public import Papers.arxiv_2110_14067.WildBootstrapAutocov

import PaperLib.Probability.GaussianTail.MaxAntiConcentration
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Wild Bootstrap Gaussian Approximation for Simultaneous Autocorrelations

Establishes Theorem 4(ii) (`\label{thm.bootstrap}`, `\eqref{eq.Boot_delta_rho}`) of
`arXiv:2110.14067`: conditional Kolmogorov-distance consistency `o_p(1)` for `bootAutocorrRoot`
over growing lag sets `ℐ T ⊆ {1, ..., d T}` under `GaussianApproxExponentCond` and `c ≤ σ_0`.

## Main declarations

* `Papers.«arxiv-2110.14067».bootAutocorrRoot_kolmogorov_isLittleOProb`,
  `Papers.«arxiv-2110.14067».bootAutocorrRoot_kolmogorov_isLittleOProb_hasLaw`: Theorem 4(ii)
  simultaneous autocorrelation wild-bootstrap approximation in both `multivariateGaussian` and
  `HasLaw` forms.

## Source correspondence

Corresponds to `Arxiv.tex` (`arXiv:2110.14067`), Theorem 4(ii)
(`\label{thm.bootstrap}`, `\eqref{eq.Boot_delta_rho}`, lines 889–930 and 2114–2240).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

/-! ### Section 3: Theorem 4(ii) — Simultaneous Autocorrelation Bootstrap Approximation -/

private lemma abs_bootAutocorr_sub_lin_le {c Cσ : ℝ} (hc : 0 < c) {T : ℕ} (hT : 1 ≤ T)
    (X : ℤ → ℝ) (ε : EuclideanSpace ℝ (Fin T)) (σ : ℕ → ℝ) (hσ0 : c ≤ σ 0) (j : ℕ)
    (hσj : |σ j| ≤ Cσ) (hd0 : |sampleAutocovLag X T 0 - σ 0| ≤ c / 4)
    (hdj : |sampleAutocovLag X T j - σ j| ≤ c / 4)
    (hs0 : |bootSampleAutocovLag X T ε 0 - sampleAutocovLag X T 0| ≤ c / 4) :
    let Uj : ℝ := ∑ r : Fin T, (if j ≤ r.1 then
      (Real.sqrt (T : ℝ))⁻¹ * sampleAutocorrInfluence X T j (r.1 + 1) else 0) * ε r
    let Kb : ℝ := (Cσ + c / 4) / (3 * c / 4) ^ 2
    let Kq : ℝ := 1 / ((3 * c / 4) * (c / 2)) + (Cσ + c / 4) / ((3 * c / 4) ^ 2 * (c / 2))
    let B_b : ℝ := |(Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc 1 (min j T),
      if hi : i - 1 < T then secondOrderResidual X T 0 i * ε ⟨i - 1, hi⟩ else 0|
    let D_0 : ℝ := |bootSampleAutocovLag X T ε 0 - sampleAutocovLag X T 0|
    let D_j : ℝ := |bootSampleAutocovLag X T ε j - sampleAutocovLag X T j|
    |Real.sqrt (T : ℝ) * (bootSampleAutocorrLag X T ε j - sampleAutocorrLag X T j) - Uj| ≤
      Kb * B_b + Kq * (Real.sqrt (T : ℝ) * D_j * D_0 + Real.sqrt (T : ℝ) * (D_0 * D_0)) := by
  intro Uj Kb Kq B_b D_0 D_j
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsqrt_inv : Real.sqrt (T : ℝ) * (T : ℝ)⁻¹ = (Real.sqrt (T : ℝ))⁻¹ := by
    field_simp [hT_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne']; exact Real.sq_sqrt hT_pos.le
  set σh0 := sampleAutocovLag X T 0; set σhj := sampleAutocovLag X T j
  set σs0 := bootSampleAutocovLag X T ε 0; set σsj := bootSampleAutocovLag X T ε j
  have hσh0_ge : 3 * c / 4 ≤ σh0 := by linarith [(abs_sub_le_iff.mp hd0).2]
  have hσs0_ge : c / 2 ≤ σs0 := by linarith [(abs_sub_le_iff.mp hs0).2]
  have hσh0_pos : 0 < σh0 := by linarith
  have hσs0_pos : 0 < σs0 := by linarith
  have hCσ_nn : 0 ≤ Cσ := (abs_nonneg (σ j)).trans hσj
  have hσhj_abs : |σhj| ≤ Cσ + c / 4 := by
    have := abs_add_le (σhj - σ j) (σ j); rw [sub_add_cancel] at this; linarith
  have hlin_ratio : σsj / σs0 - σhj / σh0 =
      (-(σhj / σh0 ^ 2) * (σs0 - σh0) + (1 / σh0) * (σsj - σhj)) +
        (-((σsj - σhj) * (σs0 - σh0)) / (σh0 * σs0) +
          σhj * (σs0 - σh0) ^ 2 / (σh0 ^ 2 * σs0)) := by
    field_simp [hσh0_pos.ne', hσs0_pos.ne']; ring
  have hUj_eq : Uj = -(σhj / σh0 ^ 2) * ((Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc (j + 1) T,
      if hi : i - 1 < T then secondOrderResidual X T 0 i * ε ⟨i - 1, hi⟩ else 0) +
      (1 / σh0) * ((Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc (j + 1) T,
        if hi : i - 1 < T then secondOrderResidual X T j i * ε ⟨i - 1, hi⟩ else 0) := by
    have h1 := sum_fin_filter_Icc_eq (Icc_subset_Icc_left (Nat.le_add_left 1 j) :
      Icc (j + 1) T ⊆ Icc 1 T)
      (fun i ↦ (Real.sqrt (T : ℝ))⁻¹ * sampleAutocorrInfluence X T j (i : ℤ)) ε
    have h1' : Uj = ∑ i ∈ Icc (j + 1) T, if hi : i - 1 < T then
        ((Real.sqrt (T : ℝ))⁻¹ * sampleAutocorrInfluence X T j (i : ℤ)) * ε ⟨i - 1, hi⟩
        else 0 := by
      rw [← h1]; refine sum_congr rfl fun r _ ↦ ?_
      have hr : r.1 + 1 ∈ Icc (j + 1) T ↔ j ≤ r.1 := by simp only [mem_Icc]; have := r.isLt; omega
      simp only [hr, Nat.cast_add, Nat.cast_one]
    have hterm (i : ℕ) : (if hi : i - 1 < T then ((Real.sqrt (T : ℝ))⁻¹ *
          sampleAutocorrInfluence X T j (i : ℤ)) * ε ⟨i - 1, hi⟩ else 0) =
        -(σhj / σh0 ^ 2) * ((Real.sqrt (T : ℝ))⁻¹ * (if hi : i - 1 < T then
          secondOrderResidual X T 0 i * ε ⟨i - 1, hi⟩ else 0)) +
        (1 / σh0) * ((Real.sqrt (T : ℝ))⁻¹ * (if hi : i - 1 < T then
          secondOrderResidual X T j i * ε ⟨i - 1, hi⟩ else 0)) := by
      rw [sampleAutocorrInfluence_apply, secondOrderResidual_apply, secondOrderResidual_apply]
      split_ifs with hi
      · dsimp only [σhj, σh0]; simp only [Nat.cast_zero, sub_zero, ← sq]; ring
      · simp
    rw [h1', sum_congr rfl fun i _ ↦ hterm i, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      ← mul_sum]
  have hdiff_j : Real.sqrt (T : ℝ) * (σsj - σhj) = (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc (j + 1) T,
      if hi : i - 1 < T then secondOrderResidual X T j i * ε ⟨i - 1, hi⟩ else 0 := by
    rw [show σsj - σhj = bootSampleAutocovLag X T ε j - sampleAutocovLag X T j from rfl,
      bootSampleAutocovLag_sub_eq_sum_Icc, ← mul_assoc, hsqrt_inv]
    exact congrArg _ (sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)
  have hdiff_0 : Real.sqrt (T : ℝ) * (σs0 - σh0) =
      ((Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc 1 (min j T),
        if hi : i - 1 < T then secondOrderResidual X T 0 i * ε ⟨i - 1, hi⟩ else 0) +
      ((Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc (j + 1) T,
        if hi : i - 1 < T then secondOrderResidual X T 0 i * ε ⟨i - 1, hi⟩ else 0) := by
    rw [show σs0 - σh0 = bootSampleAutocovLag X T ε 0 - sampleAutocovLag X T 0 from rfl,
      bootSampleAutocovLag_sub_eq_sum_Icc, zero_add, ← mul_assoc, hsqrt_inv, ← mul_add,
      show Icc (j + 1) T = Icc (min j T + 1) T from by ext i; simp only [mem_Icc]; omega,
      ← sum_union (disjoint_left.mpr fun i h1 h2 ↦ by simp only [mem_Icc] at h1 h2; omega),
      show Icc 1 (min j T) ∪ Icc (min j T + 1) T = Icc 1 T from by
        ext i; simp only [mem_Icc, mem_union]; omega]
    exact congrArg _ (sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)
  have halg : Real.sqrt (T : ℝ) * (σsj / σs0 - σhj / σh0) - Uj =
      -(σhj / σh0 ^ 2) * ((Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc 1 (min j T),
        if hi : i - 1 < T then secondOrderResidual X T 0 i * ε ⟨i - 1, hi⟩ else 0) +
      (-(Real.sqrt (T : ℝ) * ((σsj - σhj) * (σs0 - σh0)) / (σh0 * σs0)) +
        Real.sqrt (T : ℝ) * (σhj * (σs0 - σh0) ^ 2) / (σh0 ^ 2 * σs0)) := by
    rw [hlin_ratio]; linear_combination -(σhj / σh0 ^ 2) * hdiff_0 + (1 / σh0) * hdiff_j - hUj_eq
  rw [bootSampleAutocorrLag_apply, sampleAutocorrLag_apply]
  change |Real.sqrt (T : ℝ) * (σsj / σs0 - σhj / σh0) - Uj| ≤ _; rw [halg]
  have h1 : |-(σhj / σh0 ^ 2) * ((Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc 1 (min j T),
      if hi : i - 1 < T then secondOrderResidual X T 0 i * ε ⟨i - 1, hi⟩ else 0)| ≤ Kb * B_b := by
    rw [abs_mul, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hσh0_pos)]
    exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hσhj_abs (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hσh0_ge 2))) (abs_nonneg _)
  have h2 : |-(Real.sqrt (T : ℝ) * ((σsj - σhj) * (σs0 - σh0)) / (σh0 * σs0))| ≤
      Kq * (Real.sqrt (T : ℝ) * D_j * D_0) := by
    rw [abs_neg, abs_div, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (mul_pos hσh0_pos hσs0_pos), div_eq_mul_inv, mul_comm _ (σh0 * σs0)⁻¹]
    exact ((mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
      (mul_le_mul hσh0_ge hσs0_ge (by positivity) (by positivity))) (by positivity)).trans_eq
      (by dsimp only [D_j, D_0]; ring)).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by positivity))
  have h3 : |Real.sqrt (T : ℝ) * (σhj * (σs0 - σh0) ^ 2) / (σh0 ^ 2 * σs0)| ≤
      Kq * (Real.sqrt (T : ℝ) * (D_0 * D_0)) := by
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (mul_pos (sq_pos_of_pos hσh0_pos) hσs0_pos), sq]
    exact (((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      hσhj_abs (by positivity)) (Real.sqrt_nonneg _)) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul
        (pow_le_pow_left₀ (by positivity) hσh0_ge 2) hσs0_ge
        (by positivity) (by positivity)))).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (by positivity))
  exact ((abs_add_le _ _).trans (add_le_add h1 ((abs_add_le _ _).trans
    (add_le_add h2 h3)))).trans_eq (by ring)

private lemma tendsto_autocorr_antiConc_zero {ι : ℕ → Type*} [∀ T, Fintype (ι T)]
    [∀ T, DecidableEq (ι T)] [∀ T, Nonempty (ι T)]
    {S₁ : ∀ T, Matrix (ι T) (ι T) ℝ} {c m αX βX CL Cp : ℝ} (hc : 0 < c) (hαX : 2 < αX)
    (hβX : 0 ≤ βX) (hCL : 0 ≤ CL) (hS₁ : ∀ᶠ T in atTop, (S₁ T).PosSemidef)
    (hdiag_lo : ∀ᶠ T in atTop, ∀ k : ι T, c ≤ Real.sqrt (S₁ T k k))
    (hdiag_hi : ∀ᶠ T in atTop, ∀ k : ι T, Real.sqrt (S₁ T k k) ≤ CL * (T : ℝ) ^ (αX * βX))
    (hcard : ∀ᶠ T in atTop, (Fintype.card (ι T) : ℝ) ≤ Cp * (T : ℝ) ^ βX)
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    (hk_lim : Tendsto (fun (T : ℕ) ↦ k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2))
      atTop (𝓝 0)) :
    let u : ℕ → ℝ := fun T ↦ k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2)
    let η : ℕ → ℝ := fun T ↦ (max 0 (u T)) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (-(3 / 2 : ℝ) * αX * βX)
    Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(multivariateGaussian 0 (S₁ T)).real
          {y : EuclideanSpace ℝ (ι T) | univ.sup' univ_nonempty (fun j ↦ |y j|) ≤ x + η T} -
        (multivariateGaussian 0 (S₁ T)).real
          {y : EuclideanSpace ℝ (ι T) | univ.sup' univ_nonempty (fun j ↦ |y j|) ≤ x}|))
      atTop (𝓝 0) := by
  intro u η
  obtain ⟨Cac, hCac, hanti⟩ := exists_sSup_gaussian_max_abs_antiConcentration hc
  let L : ℕ → ℝ := fun T ↦ max 2 ((CL + 1) * (T : ℝ) ^ (αX * βX))
  have hu_pos : ∀ᶠ T in atTop, 0 < u T :=
    (eventually_ge_atTop 1).and (hk.eventually_ge_atTop 1) |>.mono fun T ⟨hT1, hk1⟩ ↦ by
      have : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
      dsimp only [u]; positivity
  have hη_pos : ∀ᶠ T in atTop, 0 < η T := hu_pos.and (eventually_ge_atTop 1) |>.mono
    fun T ⟨huT, hT1⟩ ↦ mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le huT (le_max_right _ _)) _)
      (Real.rpow_pos_of_pos (by exact_mod_cast hT1) _)
  have hmax_lim : Tendsto (fun T ↦ max 0 (u T)) atTop (𝓝 0) := by
    simpa only [max_self] using (tendsto_const_nhds (x := (0 : ℝ))).max hk_lim
  have hu4 : Tendsto (fun T ↦ (max 0 (u T)) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
      hmax_lim.rpow_const (p := (1 / 4 : ℝ)) (Or.inr (by norm_num))
  have hη_zero : Tendsto η atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_ge_atTop 1).mono fun T hT1 ↦ mul_le_of_le_one_right
        (Real.rpow_nonneg (le_max_left _ _) _) (Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast hT1) (by nlinarith : -(3 / 2 : ℝ) * αX * βX ≤ 0))) hu4
  have hB_ev : ∀ᶠ T in atTop, sSup (Set.range fun x : ℝ ↦
      |(multivariateGaussian 0 (S₁ T)).real
          {y : EuclideanSpace ℝ (ι T) | univ.sup' univ_nonempty (fun j ↦ |y j|) ≤ x + η T} -
        (multivariateGaussian 0 (S₁ T)).real
          {y : EuclideanSpace ℝ (ι T) | univ.sup' univ_nonempty (fun j ↦ |y j|) ≤ x}|) ≤
      Cac * L T * η T * (1 + Real.sqrt (Real.log (Fintype.card (ι T) : ℝ)) +
        Real.sqrt |Real.log (η T)| + Real.sqrt (Real.log (L T))) := by
    filter_upwards [eventually_ge_atTop 1, hS₁, hdiag_lo, hdiag_hi, hη_pos] with
      T hT1 hS₁T hlo hhi hηT
    have : (1 : ℝ) ≤ (T : ℝ) ^ (αX * βX) :=
      Real.one_le_rpow (by exact_mod_cast hT1) (mul_nonneg (by linarith) hβX)
    exact hanti hS₁T (lt_of_lt_of_le one_lt_two (le_max_left _ _))
      (fun j ↦ ⟨hlo j, (hhi j).trans ((mul_le_mul_of_nonneg_right (by linarith)
        (by positivity)).trans (le_max_right _ _))⟩) hηT
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)) hB_ev ?_
  have hlog_η_half := tendsto_rpow_mul_sqrt_abs_log_zero (p := 1 / 4) (by norm_num)
    (hu_pos.mono fun _ h ↦ lt_of_lt_of_le h (le_max_right _ _)) hmax_lim
  by_cases hβ0 : βX = 0
  · have hlog_η2 := tendsto_rpow_mul_sqrt_abs_log_zero (p := 1) one_pos hη_pos hη_zero
    let B₀ : ℝ := max 2 (CL + 1)
    have hlim0 : Tendsto (fun T ↦ Cac * B₀ * (η T * (1 + Real.sqrt (Real.log (max Cp 1)) +
        Real.sqrt (Real.log B₀)) + η T * Real.sqrt |Real.log (η T)|)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun T ↦ η T * Real.sqrt |Real.log (η T)|) atTop (𝓝 0) := by
        simpa using hlog_η2
      simpa only [mul_zero, zero_mul, add_zero] using
        ((hη_zero.mul_const (1 + Real.sqrt (Real.log (max Cp 1)) +
          Real.sqrt (Real.log B₀))).add h2).const_mul (Cac * B₀)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim0
    filter_upwards [hcard, hη_pos] with T hcT hηT
    have hcard_le : Real.sqrt (Real.log (Fintype.card (ι T) : ℝ)) ≤
        Real.sqrt (Real.log (max Cp 1)) := Real.sqrt_le_sqrt (Real.log_le_log (by
      exact_mod_cast Fintype.card_pos (α := ι T)) (by
      rw [hβ0, Real.rpow_zero, mul_one] at hcT; exact hcT.trans (le_max_left Cp 1)))
    rw [show L T = B₀ by simp [L, B₀, hβ0]]
    exact (mul_le_mul_of_nonneg_left (by linarith :
      1 + Real.sqrt (Real.log (Fintype.card (ι T) : ℝ)) + Real.sqrt |Real.log (η T)| +
        Real.sqrt (Real.log B₀) ≤ (1 + Real.sqrt (Real.log (max Cp 1)) + Real.sqrt (Real.log B₀)) +
          Real.sqrt |Real.log (η T)|) (by positivity)).trans_eq (by ring)
  · have hγ_pos : 0 < αX * βX := mul_pos (by linarith) (lt_of_le_of_ne hβX (Ne.symm hβ0))
    let γ := αX * βX; let Cp' := max Cp 1
    have hL_le := eventually_L_le_mul_rpow hCL hγ_pos.le
    have hlogT_γ : Tendsto (fun T : ℕ ↦ Real.sqrt |Real.log (T : ℝ)| * (T : ℝ) ^ (-(γ / 2)))
        atTop (𝓝 0) := by
      simpa [Real.sqrt_eq_rpow] using tendsto_log_pow_rpow_neg_zero (r := 1 / 2) (half_pos hγ_pos)
    have hconst_γ : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-(γ / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (half_pos hγ_pos)).comp tendsto_natCast_atTop_atTop
    let Klog := 1 + Real.sqrt (Real.log Cp') + Real.sqrt (Real.log (CL + 3))
    let Krt := Real.sqrt βX + Real.sqrt γ + Real.sqrt (3 / 2 * γ)
    have hT_big : Tendsto (fun T : ℕ ↦ Cac * (CL + 3) * ((max 0 (u T)) ^ (1 / 4 : ℝ) *
        ((T : ℝ) ^ (-(γ / 2)) * (Klog + Krt * Real.sqrt |Real.log (T : ℝ)|)) +
        (1 / 2 : ℝ) * ((max 0 (u T)) ^ (1 / 4 : ℝ) * Real.sqrt |Real.log (max 0 (u T))|) *
          (T : ℝ) ^ (-(γ / 2)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-(γ / 2)) *
          (Klog + Krt * Real.sqrt |Real.log (T : ℝ)|)) atTop (𝓝 0) := by
        simpa [mul_add] using (hconst_γ.mul_const Klog).add
          ((hlogT_γ.const_mul Krt).congr fun T ↦ by ring)
      simpa [mul_zero] using ((hu4.mul h1).add ((hlog_η_half.const_mul (1 / 2 : ℝ)).mul
        hconst_γ)).const_mul (Cac * (CL + 3))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hT_big
    filter_upwards [eventually_ge_atTop 1, hcard, hL_le, hu_pos] with T hT1 hcT hLT huT
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
    have hmax_pos : 0 < max 0 (u T) := lt_of_lt_of_le huT (le_max_right _ _)
    have hlog_card := sqrt_log_mul_rpow_le (by exact_mod_cast Fintype.card_pos (α := ι T))
      (le_max_right Cp 1 : 1 ≤ Cp') hβX hT1
      (hcT.trans (mul_le_mul_of_nonneg_right (le_max_left Cp 1) (by positivity)))
    have hlog_L := sqrt_log_mul_rpow_le (le_trans one_le_two (le_max_left _ _))
      (by linarith : 1 ≤ CL + 3) hγ_pos.le hT1 hLT
    have hlog_η : Real.sqrt |Real.log (η T)| ≤ (1 / 2 : ℝ) * Real.sqrt |Real.log (max 0 (u T))| +
        Real.sqrt (3 / 2 * γ) * Real.sqrt |Real.log (T : ℝ)| := by
      have habs : |Real.log (η T)| ≤ (1 / 4 : ℝ) * |Real.log (max 0 (u T))| +
          (3 / 2 * γ) * |Real.log (T : ℝ)| := by
        dsimp only [η, γ]
        rw [Real.log_mul (Real.rpow_pos_of_pos hmax_pos _).ne'
            (Real.rpow_pos_of_pos hT_pos _).ne', Real.log_rpow hmax_pos, Real.log_rpow hT_pos]
        refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg (by norm_num)])
          (le_of_eq ?_))
        rw [abs_mul, abs_of_nonpos (by nlinarith : -(3 / 2 : ℝ) * αX * βX ≤ 0)]; ring
      refine (Real.sqrt_le_sqrt habs).trans ?_; rw [Real.sqrt_eq_rpow]
      refine (Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num)
        (by norm_num)).trans_eq ?_
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
        Real.sqrt_mul (by positivity), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hLη : Cac * L T * η T ≤ Cac * (CL + 3) * ((max 0 (u T)) ^ (1 / 4 : ℝ) *
        (T : ℝ) ^ (-(γ / 2))) := by
      have hLT' : L T ≤ (CL + 3) * (T : ℝ) ^ γ := hLT
      rw [mul_assoc Cac]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLT'
        (show 0 ≤ η T by positivity)) hCac.le).trans_eq ?_
      dsimp only [η]
      rw [show -(3 / 2 : ℝ) * αX * βX = -(3 / 2 : ℝ) * γ by dsimp only [γ]; ring]
      calc Cac * ((CL + 3) * (T : ℝ) ^ γ * ((max 0 (u T)) ^ (1 / 4 : ℝ) *
            (T : ℝ) ^ (-(3 / 2 : ℝ) * γ)))
          = Cac * (CL + 3) * ((max 0 (u T)) ^ (1 / 4 : ℝ) *
              ((T : ℝ) ^ γ * (T : ℝ) ^ (-(3 / 2 : ℝ) * γ))) := by ring
        _ = _ := by rw [← Real.rpow_add hT_pos]; congr 3; ring
    have hbr : 1 + Real.sqrt (Real.log (Fintype.card (ι T) : ℝ)) + Real.sqrt |Real.log (η T)| +
        Real.sqrt (Real.log (L T)) ≤ (Klog + Krt * Real.sqrt |Real.log (T : ℝ)|) +
          (1 / 2 : ℝ) * Real.sqrt |Real.log (max 0 (u T))| := by
      dsimp only [Klog, Krt]; linarith
    exact (mul_le_mul hLη hbr (by positivity) (by positivity)).trans_eq (by ring)

private lemma autocorr_delta_bounds {m αX βX Kb Kq A₁ A₂ A₃ c : ℝ} (hm : 8 ≤ m) (hαX : 2 < αX)
    (hβX : 0 ≤ βX) (hKb : 0 ≤ Kb) (hKq : 0 ≤ Kq) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃)
    (hc : 0 < c) (h16 : 16 * βX / m + 16 * αX * βX < 1) {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    (hk_lim : Tendsto (fun (T : ℕ) ↦ k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2))
      atTop (𝓝 0)) :
    let u : ℕ → ℝ := fun T ↦ k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2)
    let η : ℕ → ℝ := fun T ↦ (max 0 (u T)) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (-(3 / 2 : ℝ) * αX * βX)
    let δ₁ : ℕ → ℝ := fun T ↦ A₁ * ((T : ℝ)⁻¹ * Real.sqrt (k T) * (T : ℝ) ^ (1 / 2 + 6 * βX / m))
    let δ₂ : ℕ → ℝ := fun T ↦ A₂ * ((T : ℝ)⁻¹ * Real.sqrt (k T) * (T : ℝ) ^ (1 / 2 : ℝ))
    let δ₃ : ℕ → ℝ := fun T ↦
      A₃ * ((Real.sqrt (T : ℝ))⁻¹ * Real.sqrt (k T) * (T : ℝ) ^ (βX / 2 + 6 * βX / m))
    (∀ᶠ T in atTop, δ₂ T < c / 4) ∧ (∀ᶠ T in atTop,
      Kb * δ₃ T + Kq * (Real.sqrt (T : ℝ) * δ₁ T * δ₂ T + Real.sqrt (T : ℝ) * (δ₂ T * δ₂ T)) ≤
        η T) := by
  intro u η δ₁ δ₂ δ₃
  have hu_nn_lim : Tendsto (fun T ↦ max 0 (u T)) atTop (𝓝 0) := by
    simpa only [max_self] using (tendsto_const_nhds (x := (0 : ℝ))).max hk_lim
  have hδ₂_lim : Tendsto δ₂ atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa [Real.sqrt_zero] using hu_nn_lim.sqrt.const_mul A₂)
    filter_upwards [eventually_ge_atTop 1, hk.eventually_ge_atTop 1] with T hT1 hk1
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
    have h1 : (T : ℝ)⁻¹ * (T : ℝ) ^ (1 / 2 : ℝ) ≤
        (T : ℝ) ^ ((8 * βX / m + 7 * αX * βX - 1 / 2) / 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hT_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hT1)
        (by linarith [show 0 ≤ 8 * βX / m + 7 * αX * βX by positivity])
    have hu_nn : 0 ≤ u T := by dsimp only [u]; positivity
    have hsq : Real.sqrt (k T) * (T : ℝ) ^ ((8 * βX / m + 7 * αX * βX - 1 / 2) / 2) =
        Real.sqrt (max 0 (u T)) := by
      rw [max_eq_right hu_nn, Real.sqrt_mul (by linarith), Real.sqrt_eq_rpow ((T : ℝ) ^ _),
        ← Real.rpow_mul hT_pos.le, mul_one_div]
    dsimp only [δ₂]; rw [← hsq]
    calc A₂ * ((T : ℝ)⁻¹ * Real.sqrt (k T) * (T : ℝ) ^ (1 / 2 : ℝ))
        = A₂ * (Real.sqrt (k T) * ((T : ℝ)⁻¹ * (T : ℝ) ^ (1 / 2 : ℝ))) := by ring
      _ ≤ A₂ * (Real.sqrt (k T) * (T : ℝ) ^ ((8 * βX / m + 7 * αX * βX - 1 / 2) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)) hA₂
  refine ⟨hδ₂_lim.eventually (gt_mem_nhds (by positivity)), ?_⟩
  have hu14 : Tendsto (fun T ↦ (max 0 (u T)) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
      hu_nn_lim.rpow_const (p := (1 / 4 : ℝ)) (Or.inr (by norm_num))
  have hu34 : Tendsto (fun T ↦ (max 0 (u T)) ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)] using
      hu_nn_lim.rpow_const (p := (3 / 4 : ℝ)) (Or.inr (by norm_num))
  have hcoef : Tendsto (fun T ↦ Kb * A₃ * (max 0 (u T)) ^ (1 / 4 : ℝ) +
      Kq * (A₁ * A₂ + A₂ ^ 2) * (max 0 (u T)) ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa [mul_zero, add_zero] using
      (hu14.const_mul (Kb * A₃)).add (hu34.const_mul (Kq * (A₁ * A₂ + A₂ ^ 2)))
  filter_upwards [eventually_ge_atTop 1, hk.eventually_ge_atTop 1,
    hcoef.eventually (gt_mem_nhds one_pos)] with T hT1 hk1 hlt
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hT1' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hk_pos : 0 < k T := by linarith
  have hu_pos : 0 < u T := by dsimp only [u]; positivity
  have hu_half_eta : (max 0 (u T)) ^ (1 / 4 : ℝ) * η T =
      Real.sqrt (k T) * (T : ℝ) ^ (4 * βX / m + 2 * αX * βX - 1 / 4) := by
    dsimp only [η, u]; rw [max_eq_right hu_pos.le, ← mul_assoc, ← Real.rpow_add hu_pos,
      show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.mul_rpow hk_pos.le (by positivity),
      ← Real.sqrt_eq_rpow (k T), ← Real.rpow_mul hT_pos.le, mul_assoc, ← Real.rpow_add hT_pos]
    congr 2; ring
  have hu_three_eta : (max 0 (u T)) ^ (3 / 4 : ℝ) * η T =
      k T * (T : ℝ) ^ (8 * βX / m + 11 / 2 * αX * βX - 1 / 2) := by
    dsimp only [η, u]; rw [max_eq_right hu_pos.le, ← mul_assoc, ← Real.rpow_add hu_pos,
      show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one, mul_assoc, ← Real.rpow_add hT_pos]
    congr 2; ring
  have hbm : 0 ≤ βX / m := div_nonneg hβX (by linarith)
  have hαβ : 0 ≤ αX * βX := mul_nonneg (by linarith) hβX
  have hδ3_le : δ₃ T ≤ A₃ * ((max 0 (u T)) ^ (1 / 4 : ℝ) * η T) := by
    have hexp3 : 6 * βX / m + βX / 2 - 1 / 2 ≤ 4 * βX / m + 2 * αX * βX - 1 / 4 := by
      rw [mul_div_assoc] at h16; have h2β : 2 * βX ≤ αX * βX := by nlinarith
      rw [show 6 * βX / m = 6 * (βX / m) by ring, show 4 * βX / m = 4 * (βX / m) by ring]; linarith
    dsimp only [δ₃]; rw [hu_half_eta, Real.sqrt_eq_rpow, ← Real.rpow_neg hT_pos.le,
      mul_assoc _ (Real.sqrt (k T)), mul_comm (Real.sqrt (k T)), ← mul_assoc _ _ (Real.sqrt (k T)),
      ← Real.rpow_add hT_pos, mul_comm (Real.sqrt (k T))]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hT1' ?_) (Real.sqrt_nonneg _)) hA₃
    linarith
  have hδ12_le : Real.sqrt (T : ℝ) * δ₁ T * δ₂ T ≤
      A₁ * A₂ * ((max 0 (u T)) ^ (3 / 4 : ℝ) * η T) := by
    have hT_eq : Real.sqrt (T : ℝ) * ((T : ℝ)⁻¹ * (T : ℝ) ^ (1 / 2 + 6 * βX / m)) *
        ((T : ℝ)⁻¹ * (T : ℝ) ^ (1 / 2 : ℝ)) = (T : ℝ) ^ (6 * βX / m - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one]; simp only [← Real.rpow_add hT_pos]; congr 1; ring
    dsimp only [δ₁, δ₂]; rw [hu_three_eta]
    calc Real.sqrt (T : ℝ) * (A₁ * ((T : ℝ)⁻¹ * Real.sqrt (k T) *
            (T : ℝ) ^ (1 / 2 + 6 * βX / m))) * (A₂ * ((T : ℝ)⁻¹ * Real.sqrt (k T) *
            (T : ℝ) ^ (1 / 2 : ℝ)))
        = A₁ * A₂ * ((Real.sqrt (k T) * Real.sqrt (k T)) * (Real.sqrt (T : ℝ) *
            ((T : ℝ)⁻¹ * (T : ℝ) ^ (1 / 2 + 6 * βX / m)) *
            ((T : ℝ)⁻¹ * (T : ℝ) ^ (1 / 2 : ℝ)))) := by ring
      _ = A₁ * A₂ * (k T * (T : ℝ) ^ (6 * βX / m - 1 / 2)) := by
          rw [Real.mul_self_sqrt hk_pos.le, hT_eq]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hT1' (by
            rw [show 6 * βX / m = 6 * (βX / m) by ring, show 8 * βX / m = 8 * (βX / m) by ring]
            linarith)) hk_pos.le) (by positivity)
  have hδ22_le : Real.sqrt (T : ℝ) * (δ₂ T * δ₂ T) ≤
      A₂ ^ 2 * ((max 0 (u T)) ^ (3 / 4 : ℝ) * η T) := by
    have hT_eq : Real.sqrt (T : ℝ) * ((T : ℝ)⁻¹ * (T : ℝ) ^ (1 / 2 : ℝ)) *
        ((T : ℝ)⁻¹ * (T : ℝ) ^ (1 / 2 : ℝ)) = (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one]; simp only [← Real.rpow_add hT_pos]; congr 1; ring
    dsimp only [δ₂]; rw [hu_three_eta]
    calc Real.sqrt (T : ℝ) * (A₂ * ((T : ℝ)⁻¹ * Real.sqrt (k T) * (T : ℝ) ^ (1 / 2 : ℝ)) *
          (A₂ * ((T : ℝ)⁻¹ * Real.sqrt (k T) * (T : ℝ) ^ (1 / 2 : ℝ))))
        = A₂ ^ 2 * ((Real.sqrt (k T) * Real.sqrt (k T)) * (Real.sqrt (T : ℝ) *
            ((T : ℝ)⁻¹ * (T : ℝ) ^ (1 / 2 : ℝ)) * ((T : ℝ)⁻¹ * (T : ℝ) ^ (1 / 2 : ℝ)))) := by ring
      _ = A₂ ^ 2 * (k T * (T : ℝ) ^ (-(1 / 2 : ℝ))) := by rw [Real.mul_self_sqrt hk_pos.le, hT_eq]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hT1' (by
            rw [show 8 * βX / m = 8 * (βX / m) by ring]; linarith)) hk_pos.le) (by positivity)
  calc Kb * δ₃ T + Kq * (Real.sqrt (T : ℝ) * δ₁ T * δ₂ T + Real.sqrt (T : ℝ) * (δ₂ T * δ₂ T))
      ≤ (Kb * A₃ * (max 0 (u T)) ^ (1 / 4 : ℝ) +
          Kq * (A₁ * A₂ + A₂ ^ 2) * (max 0 (u T)) ^ (3 / 4 : ℝ)) * η T := by
        nlinarith [mul_le_mul_of_nonneg_left hδ3_le hKb,
          mul_le_mul_of_nonneg_left (add_le_add hδ12_le hδ22_le) hKq]
    _ ≤ 1 * η T := mul_le_mul_of_nonneg_right hlt.le (by positivity)
    _ = η T := one_mul _

private lemma autocorr_Piece2_isLittleOProb {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {K : ℝ → ℝ} (hK : IsLagWindowKernel K) {k : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) {m αX βX c Cd Cσ : ℝ} (hm : 8 ≤ m) (hαX : 2 < αX)
    (hc : 0 < c) (hβX : 0 ≤ βX) (h2αβ : 2 * αX * βX ≤ 1) (hCd : 0 ≤ Cd)
    (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (hσ0 : ∀ᶠ T in atTop,
      c ≤ autocovariance (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)) 0)
    (hσ_le : ∀ᶠ T in atTop, ∀ l : ℕ,
      |autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (l : ℤ)| ≤ Cσ)
    (d : ℕ → ℕ) (hd_pos : ∀ᶠ T in atTop, 1 ≤ d T)
    (hd_ev : ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (ℐ : ℕ → Finset ℕ) (hℐ_ne : ∀ T, (ℐ T).Nonempty)
    (hℐ_mem : ∀ T, ∀ j ∈ ℐ T, 1 ≤ j ∧ j ≤ d T) (h16 : 16 * βX / m + 16 * αX * βX < 1)
    (hk_lim : Tendsto (fun T ↦ k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2))
      atTop (𝓝 0))
    (U : ∀ T, (ℤ → E) → EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ ↥(ℐ T))
    (hU : ∀ T ω ε (j : ↥(ℐ T)), U T ω ε j = ∑ r : Fin T, (if j.1 ≤ r.1 then
      (Real.sqrt (T : ℝ))⁻¹ * sampleAutocorrInfluence (fun t ↦ causalProcess (g T t) t ω) T j.1
        (r.1 + 1) else 0) * ε r)
    (η : ℕ → ℝ) (hη : ∀ T, η T =
      (max 0 (k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2))) ^ (1 / 4 : ℝ) *
        (T : ℝ) ^ (-(3 / 2 : ℝ) * αX * βX))
    [∀ T, Nonempty ↥(ℐ T)] :
    IsLittleOProb (fun T ↦ Measure.infinitePi (μ T)) (fun T ω ↦
      (bootstrapMultiplierMeasure K (k T) T).real {ε | η T <
        |bootAutocorrRoot (fun i ↦ causalProcess (g T i) i ω) T (ℐ T) (hℐ_ne T) ε -
          univ.sup' univ_nonempty (fun j : ↥(ℐ T) ↦ |U T ω ε j|)|}) (fun _ ↦ 1) := by
  obtain ⟨_, _, _, hg_meas, _, _, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  let σ : ℕ → ℕ → ℝ := fun T l ↦
    autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (l : ℤ)
  rw [isLittleOProb_iff_measureReal]; intro ε_p hε_p
  refine Metric.tendsto_atTop.mpr fun η_p hη_p ↦ eventually_atTop.mp ?_
  let ℐ_fin : ∀ T, Finset (Fin (d T + 1)) := fun T ↦ univ.filter fun j : Fin (d T + 1) ↦ j.1 ∈ ℐ T
  have hℐ_fin_ne (T : ℕ) : (ℐ_fin T).Nonempty :=
    let ⟨j, hj⟩ := hℐ_ne T
    ⟨⟨j, Nat.lt_succ_of_le (hℐ_mem T j hj).2⟩, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hℐ_fin_card : ∃ Cs ≥ 0, ∀ᶠ T in atTop, ((ℐ_fin T).card : ℝ) ≤ Cs * (T : ℝ) ^ βX :=
    ⟨Cd + 1, by linarith, ((eventually_ge_atTop 1).and hd_ev).mono fun T ⟨hT1, hdT⟩ ↦ by
      have h1 : (1 : ℝ) ≤ (T : ℝ) ^ βX := Real.one_le_rpow (by exact_mod_cast hT1) hβX
      have hcle : ((ℐ_fin T).card : ℝ) ≤ (d T : ℝ) + 1 := by
        exact_mod_cast (card_le_univ (ℐ_fin T)).trans_eq (Fintype.card_fin _)
      nlinarith⟩
  let M_σ : ∀ T, (ℤ → E) → ℝ := fun T ω ↦ univ.sup' univ_nonempty fun l : Fin (d T + 1) ↦
    |sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T l.1 - σ T l.1|
  have hMσ_m (T : ℕ) : Measurable (M_σ T) := measurable_sup'_of univ_nonempty fun l _ ↦
    ((measurable_sampleAutocovLag_of (fun i ↦ measurable_causalProcess (hg_meas T i ()) i) T
      l.1).sub measurable_const).norm
  have hexp_neg : αX * βX + 2 * βX / m - 1 / 2 < 0 := by
    have : 0 ≤ βX / m := div_nonneg hβX (by linarith)
    have : 0 ≤ αX * βX := mul_nonneg (by linarith) hβX; rw [mul_div_assoc] at h16 ⊢; linarith
  have hE0_ev : ∀ᶠ T in atTop, 1 - η_p / 8 ≤ (Measure.infinitePi (μ T)).real
      {ω | |M_σ T ω| ≤ c / 4} := (tendsto_probReal_le_of_isBigOProb_rpow_neg hexp_neg
    (by positivity : 0 < c / 4) (isBigOProb_sup'_sampleAutocovLag_sub hm hαX hβX hX hstat d
      ⟨Cd, hCd, hd_ev⟩) hMσ_m).eventually (Ici_mem_nhds (by linarith : 1 - η_p / 8 < 1))
  obtain ⟨A₁, hA₁, E₁, hE1_m, hE1_ev, hQ1_ev⟩ := exists_goodEvent_bootResidualSum_tail_le hK hk
    hm hαX hβX h2αβ hX hstat d ⟨Cd, hCd, hd_ev⟩ (fun T ↦ T) (γN := 1)
    ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp⟩ ℐ_fin hℐ_fin_ne hℐ_fin_card
    (fun _ j ↦ j) (fun T j ↦ Icc (j.1 + 1) T)
    (fun _ _ _ hi ↦ mem_Icc.mpr ⟨by have := (mem_Icc.mp hi).1; omega, (mem_Icc.mp hi).2⟩)
    (fun _ _ _ hi ↦ mem_Icc.mpr ⟨by have := (mem_Icc.mp hi).1; omega, (mem_Icc.mp hi).2⟩)
    (fun T ↦ (T : ℝ)⁻¹) (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    (by positivity : 0 < ε_p / 3) (by positivity : 0 < η_p / 8)
  obtain ⟨A₂, hA₂, E₂, hE2_m, hE2_ev, hQ2_ev⟩ := exists_goodEvent_bootResidualSum_tail_le (αp := 0)
    hK hk hm hαX hβX h2αβ hX hstat d ⟨Cd, hCd, hd_ev⟩ (fun T ↦ T) (γN := 1)
    ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp⟩ (fun _ ↦ {(0 : Fin (_ + 1))})
    (fun _ ↦ singleton_nonempty _) ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp⟩
    (fun _ _ ↦ 0) (fun T _ ↦ Icc 1 T) (fun _ _ _ hi ↦ hi) (fun _ _ _ hi ↦ hi)
    (fun T ↦ (T : ℝ)⁻¹) (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    (by positivity : 0 < ε_p / 3) (by positivity : 0 < η_p / 8)
  obtain ⟨A₃, hA₃, E₃, hE3_m, hE3_ev, hQ3_ev⟩ := exists_goodEvent_bootResidualSum_tail_le hK hk
    hm hαX hβX h2αβ hX hstat d ⟨Cd, hCd, hd_ev⟩ d (γN := βX) ⟨Cd, hCd, hd_ev⟩
    ℐ_fin hℐ_fin_ne hℐ_fin_card (fun _ _ ↦ 0) (fun T j ↦ Icc 1 (min j.1 T))
    (fun _ j _ hi ↦ mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
      (mem_Icc.mp hi).2.trans ((min_le_left _ _).trans (Nat.lt_succ_iff.mp j.isLt))⟩)
    (fun _ _ _ hi ↦ mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (min_le_right _ _)⟩)
    (fun T ↦ (Real.sqrt (T : ℝ))⁻¹) (fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
    (by positivity : 0 < ε_p / 3) (by positivity : 0 < η_p / 8)
  let δ₁ : ℕ → ℝ := fun T ↦ A₁ * ((T : ℝ)⁻¹ * Real.sqrt (k T) * (T : ℝ) ^ (1 / 2 + 6 * βX / m))
  let δ₂ : ℕ → ℝ := fun T ↦ A₂ * ((T : ℝ)⁻¹ * Real.sqrt (k T) * (T : ℝ) ^ (1 / 2 : ℝ))
  let δ₃ : ℕ → ℝ := fun T ↦
    A₃ * ((Real.sqrt (T : ℝ))⁻¹ * Real.sqrt (k T) * (T : ℝ) ^ (βX / 2 + 6 * βX / m))
  have hCσ_nn : 0 ≤ Cσ := by obtain ⟨T, hT⟩ := hσ_le.exists; exact (abs_nonneg _).trans (hT 0)
  let Kb : ℝ := (Cσ + c / 4) / (3 * c / 4) ^ 2
  let Kq : ℝ := 1 / ((3 * c / 4) * (c / 2)) + (Cσ + c / 4) / ((3 * c / 4) ^ 2 * (c / 2))
  obtain ⟨hδ2_ev, hδ_eta_ev⟩ := autocorr_delta_bounds hm hαX hβX (by positivity : 0 ≤ Kb)
    (by positivity : 0 ≤ Kq) hA₁.le hA₂.le hA₃.le hc h16 hk hk_lim
  filter_upwards [eventually_ge_atTop 1, hd_pos, hσ0, hσ_le, hE0_ev, hE1_ev, hE2_ev, hE3_ev,
    hQ1_ev, hQ2_ev, hQ3_ev, hδ2_ev, hδ_eta_ev] with
    T hT1 hdT hσ0T hσlT hE0 hE1 hE2 hE3 hQ1 hQ2 hQ3 hδ2_c hδ_eta
  set P := Measure.infinitePi (μ T); set Q := bootstrapMultiplierMeasure K (k T) T
  let E₀ : Set (ℤ → E) := {ω | |M_σ T ω| ≤ c / 4}
  have hE0_m : MeasurableSet E₀ := (hMσ_m T).norm measurableSet_Iic
  have hE_meas : MeasurableSet (E₀ ∩ E₁ T ∩ E₂ T ∩ E₃ T) :=
    ((hE0_m.inter (hE1_m T)).inter (hE2_m T)).inter (hE3_m T)
  have hEgood : 1 - η_p / 2 ≤ P.real (E₀ ∩ E₁ T ∩ E₂ T ∩ E₃ T) := by
    have hle : P.real (E₀ ∩ E₁ T ∩ E₂ T ∩ E₃ T)ᶜ ≤
        P.real E₀ᶜ + P.real (E₁ T)ᶜ + P.real (E₂ T)ᶜ + P.real (E₃ T)ᶜ := by
      have hsub : (E₀ ∩ E₁ T ∩ E₂ T ∩ E₃ T)ᶜ ⊆ E₀ᶜ ∪ ((E₁ T)ᶜ ∪ ((E₂ T)ᶜ ∪ (E₃ T)ᶜ)) := by
        intro _ hx; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, not_and]
          at hx ⊢; tauto
      linarith [(measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _),
        measureReal_union_le (μ := P) (E₁ T)ᶜ ((E₂ T)ᶜ ∪ (E₃ T)ᶜ),
        measureReal_union_le (μ := P) (E₂ T)ᶜ (E₃ T)ᶜ]
    rw [probReal_compl_eq_one_sub hE0_m, probReal_compl_eq_one_sub (hE1_m T),
      probReal_compl_eq_one_sub (hE2_m T), probReal_compl_eq_one_sub (hE3_m T),
      probReal_compl_eq_one_sub hE_meas] at hle; linarith
  have hPiece2_good (ω : ℤ → E) (hω : ω ∈ E₀ ∩ E₁ T ∩ E₂ T ∩ E₃ T) : Q.real {ε | η T <
      |bootAutocorrRoot (fun i ↦ causalProcess (g T i) i ω) T (ℐ T) (hℐ_ne T) ε -
        univ.sup' univ_nonempty (fun j : ↥(ℐ T) ↦ |U T ω ε j|)|} ≤ ε_p := by
    rcases hω with ⟨⟨⟨hω0, hω1⟩, hω2⟩, hω3⟩
    let X : ℤ → ℝ := fun i ↦ causalProcess (g T i) i ω
    let Bad1 : Set (EuclideanSpace ℝ (Fin T)) := {ε' | δ₁ T < (ℐ_fin T).sup' (hℐ_fin_ne T)
      fun j ↦ |(T : ℝ)⁻¹ * ∑ i ∈ Icc (j.1 + 1) T,
        if hi : i - 1 < T then secondOrderResidual X T j.1 i * ε' ⟨i - 1, hi⟩ else 0|}
    let Bad2 : Set (EuclideanSpace ℝ (Fin T)) := {ε' | δ₂ T <
      ({(0 : Fin (d T + 1))} : Finset _).sup' (singleton_nonempty _) fun _ ↦
        |(T : ℝ)⁻¹ * ∑ i ∈ Icc 1 T,
          if hi : i - 1 < T then secondOrderResidual X T 0 i * ε' ⟨i - 1, hi⟩ else 0|}
    let Bad3 : Set (EuclideanSpace ℝ (Fin T)) := {ε' | δ₃ T < (ℐ_fin T).sup' (hℐ_fin_ne T)
      fun j ↦ |(Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc 1 (min j.1 T),
        if hi : i - 1 < T then secondOrderResidual X T 0 i * ε' ⟨i - 1, hi⟩ else 0|}
    have hsub : {ε | η T < |bootAutocorrRoot X T (ℐ T) (hℐ_ne T) ε -
          univ.sup' univ_nonempty (fun j : ↥(ℐ T) ↦ |U T ω ε j|)|} ⊆ Bad1 ∪ (Bad2 ∪ Bad3) := by
      intro ε hε; by_contra hnot
      simp only [Bad1, Bad2, Bad3, Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt] at hnot
      rcases hnot with ⟨hb1, hb2, hb3⟩
      have hM_le : M_σ T ω ≤ c / 4 := (abs_le.mp hω0).2
      have hd0 : |sampleAutocovLag X T 0 - σ T 0| ≤ c / 4 :=
        (le_sup' (f := fun l : Fin (d T + 1) ↦ |sampleAutocovLag X T l.1 - σ T l.1|)
          (mem_univ (0 : Fin (d T + 1)))).trans hM_le
      have hD0_le : |bootSampleAutocovLag X T ε 0 - sampleAutocovLag X T 0| ≤ δ₂ T := by
        have hb2' := (le_sup' (f := fun _ : Fin (d T + 1) ↦ |(T : ℝ)⁻¹ * ∑ i ∈ Icc 1 T,
          if hi : i - 1 < T then secondOrderResidual X T 0 i * ε ⟨i - 1, hi⟩ else 0|)
          (mem_singleton_self 0)).trans hb2
        rw [bootSampleAutocovLag_sub_eq_sum_Icc, zero_add]
        exact (le_of_eq (congrArg abs (congrArg ((T : ℝ)⁻¹ * ·)
          (sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)))).trans hb2'
      have hsup_diff := abs_sup'_sub_sup'_le
        (f := fun j : ↥(ℐ T) ↦ Real.sqrt (T : ℝ) *
          (bootSampleAutocorrLag X T ε j.1 - sampleAutocorrLag X T j.1))
        (g := fun j : ↥(ℐ T) ↦ U T ω ε j) (η := η T) fun j : ↥(ℐ T) ↦ by
        have hj_lt : j.1 < d T + 1 := Nat.lt_succ_of_le (hℐ_mem T j.1 j.2).2
        have hj_fin : ⟨j.1, hj_lt⟩ ∈ ℐ_fin T := mem_filter.mpr ⟨mem_univ _, j.2⟩
        have hdj : |sampleAutocovLag X T j.1 - σ T j.1| ≤ c / 4 :=
          (le_sup' (f := fun l : Fin (d T + 1) ↦ |sampleAutocovLag X T l.1 - σ T l.1|)
            (mem_univ ⟨j.1, hj_lt⟩)).trans hM_le
        have hDj_le : |bootSampleAutocovLag X T ε j.1 - sampleAutocovLag X T j.1| ≤ δ₁ T := by
          have hb1' := (le_sup' (f := fun l : Fin (d T + 1) ↦
            |(T : ℝ)⁻¹ * ∑ i ∈ Icc (l.1 + 1) T, if hi : i - 1 < T then
              secondOrderResidual X T l.1 i * ε ⟨i - 1, hi⟩ else 0|) hj_fin).trans hb1
          rw [bootSampleAutocovLag_sub_eq_sum_Icc]
          exact (le_of_eq (congrArg abs (congrArg ((T : ℝ)⁻¹ * ·)
            (sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)))).trans hb1'
        have hBb_le : |(Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc 1 (min j.1 T),
            if hi : i - 1 < T then secondOrderResidual X T 0 i * ε ⟨i - 1, hi⟩ else 0| ≤ δ₃ T :=
          (le_sup' (f := fun l : Fin (d T + 1) ↦ |(Real.sqrt (T : ℝ))⁻¹ *
            ∑ i ∈ Icc 1 (min l.1 T), if hi : i - 1 < T then
              secondOrderResidual X T 0 i * ε ⟨i - 1, hi⟩ else 0|) hj_fin).trans hb3
        rw [hU T ω ε j]
        exact (abs_bootAutocorr_sub_lin_le hc hT1 X ε (σ T) hσ0T j.1 (hσlT j.1)
          hd0 hdj (hD0_le.trans hδ2_c.le)).trans ((add_le_add (mul_le_mul_of_nonneg_left
            hBb_le (by positivity)) (mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_left hDj_le (Real.sqrt_nonneg _)) hD0_le
                (abs_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left (mul_le_mul hD0_le hD0_le (abs_nonneg _) (by positivity))
                (Real.sqrt_nonneg _))) (by positivity))).trans ((hη T).symm ▸ hδ_eta))
      rw [← mul_sup'_abs_eq_univ (hℐ_ne T) (Real.sqrt_nonneg _)
        (fun j ↦ bootSampleAutocorrLag X T ε j - sampleAutocorrLag X T j),
        ← bootAutocorrRoot_apply] at hsup_diff
      exact absurd hsup_diff (not_le.mpr hε)
    have hm1 : Q.real Bad1 ≤ ε_p / 3 := hQ1 ω hω1
    have h_eq : (1 / 2 + 6 * (0 : ℝ) / m : ℝ) = 1 / 2 := by ring
    have hm2 : Q.real Bad2 ≤ ε_p / 3 := by
      dsimp only [Bad2, δ₂, X]; simpa only [h_eq, Fin.val_zero] using hQ2 ω hω2
    have hm3 : Q.real Bad3 ≤ ε_p / 3 := hQ3 ω hω3
    linarith [(measureReal_mono (μ := Q) hsub (measure_ne_top _ _)).trans
      (measureReal_union_le _ _), measureReal_union_le (μ := Q) Bad2 Bad3]
  have hsubP : {ω | ε_p * |(1 : ℝ)| < |Q.real {ε | η T <
      |bootAutocorrRoot (fun i ↦ causalProcess (g T i) i ω) T (ℐ T) (hℐ_ne T) ε -
        univ.sup' univ_nonempty (fun j : ↥(ℐ T) ↦ |U T ω ε j|)|}|} ⊆
      (E₀ ∩ E₁ T ∩ E₂ T ∩ E₃ T)ᶜ := fun ω hω hgood ↦ by
    simp only [Set.mem_ofPred_eq, abs_one, mul_one, abs_of_nonneg (measureReal_nonneg (μ := Q))]
      at hω
    exact absurd (hPiece2_good ω hgood) (not_le.mpr hω)
  have hP_le : P.real {ω | ε_p * |(1 : ℝ)| < |Q.real {ε | η T <
      |bootAutocorrRoot (fun i ↦ causalProcess (g T i) i ω) T (ℐ T) (hℐ_ne T) ε -
        univ.sup' univ_nonempty (fun j : ↥(ℐ T) ↦ |U T ω ε j|)|}|} ≤ η_p / 2 :=
    (measureReal_mono hsubP).trans (by rw [probReal_compl_eq_one_sub hE_meas]; linarith)
  dsimp only [P, Q] at hP_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact lt_of_le_of_lt hP_le (half_lt_self hη_p)

private lemma autocorr_Piece1_isLittleOProb {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {K : ℝ → ℝ} (hK : IsLagWindowKernel K) {k : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) {m αX βX αs αl c Cd CL Cp : ℝ} (hm : 8 ≤ m) (hαX : 2 < αX)
    (hc : 0 < c) (hβX : 0 ≤ βX) (hCd : 0 ≤ Cd) (hCL : 0 ≤ CL) (hCp : 0 ≤ Cp)
    (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (hσ0 : ∀ᶠ T in atTop,
      c ≤ autocovariance (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)) 0)
    (d : ℕ → ℕ)
    (hd_ev : ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (ℐ : ℕ → Finset ℕ) (hℐ_ne : ∀ T, (ℐ T).Nonempty)
    (hℐ_mem : ∀ T, ∀ j ∈ ℐ T, 1 ≤ j ∧ j ≤ d T)
    (hexp : GaussianApproxExponentCond m αX βX βX αs αl)
    (hv_lim : Tendsto (fun T ↦ kernelBiasRate αX (k T) * (T : ℝ) ^ (7 * αX * βX)) atTop (𝓝 0))
    (hk_lim : Tendsto (fun T ↦ k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2))
      atTop (𝓝 0))
    [∀ T, Nonempty ↥(ℐ T)]
    (S₁ : ∀ T, Matrix ↥(ℐ T) ↥(ℐ T) ℝ)
    (hS₁ : S₁ = fun T ↦ normalizedSumCovMatrix (Measure.infinitePi (μ T))
      (fun i (j : ↥(ℐ T)) ↦ autocorrInfluence (fun r ↦ causalProcess (g T r) r)
        (Measure.infinitePi (μ T)) i j.1) T)
    (hS₁_psd : ∀ᶠ T in atTop, (S₁ T).PosSemidef)
    (hdiag_lo : ∀ᶠ T in atTop, ∀ k : ↥(ℐ T), c ≤ Real.sqrt (S₁ T k k))
    (hdiag_hi : ∀ᶠ T in atTop, ∀ k : ↥(ℐ T), Real.sqrt (S₁ T k k) ≤ CL * (T : ℝ) ^ (αX * βX))
    (hcard : ∀ᶠ T in atTop, (Fintype.card ↥(ℐ T) : ℝ) ≤ Cp * (T : ℝ) ^ βX)
    (U : ∀ T : ℕ, (ℤ → E) → EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ ↥(ℐ T))
    (hU : ∀ T ω ε (j : ↥(ℐ T)), U T ω ε j = ∑ r : Fin T, (if j.1 ≤ r.1 then
      (Real.sqrt (T : ℝ))⁻¹ * sampleAutocorrInfluence (fun t ↦ causalProcess (g T t) t ω) T j.1
        (r.1 + 1) else 0) * ε r) :
    IsLittleOProb (fun T ↦ Measure.infinitePi (μ T)) (fun T ω ↦ sSup (Set.range fun x : ℝ ↦
      |(bootstrapMultiplierMeasure K (k T) T).real
          {ε | univ.sup' univ_nonempty (fun j ↦ |U T ω ε j|) ≤ x} -
        (multivariateGaussian 0 (S₁ T)).real
          {y : EuclideanSpace ℝ ↥(ℐ T) | univ.sup' univ_nonempty (fun j ↦ |y j|) ≤ x}|))
      (fun _ ↦ 1) := by
  obtain ⟨_, _, _, _, _, hmean_all, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  let σ : ℕ → ℕ → ℝ := fun T l ↦
    autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (l : ℤ)
  let W : ∀ T : ℕ, (ℤ → E) → ↥(ℐ T) → Fin T → ℝ := fun T ω j r ↦ if j.1 ≤ r.1 then
    (Real.sqrt (T : ℝ))⁻¹ * sampleAutocorrInfluence (fun t ↦ causalProcess (g T t) t ω) T j.1
      (r.1 + 1) else 0
  let S₂ : ∀ T, (ℤ → E) → Matrix ↥(ℐ T) ↥(ℐ T) ℝ := fun T ω ↦ Matrix.of fun j₁ j₂ : ↥(ℐ T) ↦
    ∑ r₁ : Fin T, ∑ r₂ : Fin T, W T ω j₁ r₁ * W T ω j₂ r₂ * K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k T)
  have hU_eq (T : ℕ) (ω : ℤ → E) : U T ω = fun ε ↦
      WithLp.toLp 2 (fun j : ↥(ℐ T) ↦ ∑ r : Fin T, W T ω j r * ε r) :=
    funext fun ε ↦ by ext j; exact hU T ω ε j
  have hΔ : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ univ.sup' univ_nonempty fun q : ↥(ℐ T) × ↥(ℐ T) ↦
        |S₂ T ω q.1 q.2 - S₁ T q.1 q.2|)
      (fun T ↦ kernelBiasRate αX (k T) * (T : ℝ) ^ (αX * βX) +
        k T * (T : ℝ) ^ (8 * βX / m + αX * βX - 1 / 2)) := by
    refine isBigOProb_of_le_eventually (consistentVariance_autocorr hK hk hm hαX hc hX hstat hσ0 d
      ⟨Cd, hCd, hd_ev⟩ ℐ hℐ_ne hℐ_mem hexp) (Eventually.of_forall fun T ↦ Eventually.of_forall
      fun ω ↦ ?_)
    rw [abs_of_nonneg (sup'_nonneg_of univ_nonempty fun _ _ ↦ abs_nonneg _),
      abs_of_nonneg (sup'_nonneg_of ((hℐ_ne T).product (hℐ_ne T)) fun _ _ ↦ abs_nonneg _)]
    refine sup'_le univ_nonempty _ fun q _ ↦ ?_
    have h1 : S₂ T ω q.1 q.2 = sampleAutocorrVarEst K (k T)
        (fun i ↦ causalProcess (g T i) i ω) T q.1.1 q.2.1 := by
      simp only [S₂, sampleAutocorrVarEst_apply, Matrix.of_apply]
      simpa only [W, Nat.cast_add, Nat.cast_one] using sum_fin_kernel_eq_Icc T q.1.1 q.2.1 K (k T)
        (fun i ↦ sampleAutocorrInfluence (fun t ↦ causalProcess (g T t) t ω) T q.1.1 i)
        (fun i ↦ sampleAutocorrInfluence (fun t ↦ causalProcess (g T t) t ω) T q.2.1 i)
    have h2 : S₁ T q.1 q.2 = normalizedSumCovMatrix (Measure.infinitePi (μ T))
        (fun i (j : ℕ) ↦ causalProcess (quadraticCombFunctional (g T) (μ T) (d T)
          (autocorrLinWeight (d T) (σ T) j) i) i) T q.1.1 q.2.1 := by
      simp only [hS₁, normalizedSumCovMatrix_apply]; congr 1
      refine sum_congr rfl fun i₁ _ ↦ sum_congr rfl fun i₂ _ ↦
        integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_)
      dsimp only
      rw [causalProcess_autocorrLinWeight_eq_autocorrInfluence (hℐ_mem T q.1.1 q.1.2).2 (hstat T)
          (hmean_all T 0 ()) i₁ ω',
        causalProcess_autocorrLinWeight_eq_autocorrInfluence (hℐ_mem T q.2.1 q.2.2).2 (hstat T)
          (hmean_all T 0 ()) i₂ ω']
    rw [h1, h2]
    exact le_sup' (s := ℐ T ×ˢ ℐ T) (f := fun p : ℕ × ℕ ↦ |sampleAutocorrVarEst K (k T)
      (fun i ↦ causalProcess (g T i) i ω) T p.1 p.2 - normalizedSumCovMatrix
        (Measure.infinitePi (μ T)) (fun i j ↦ causalProcess (quadraticCombFunctional (g T) (μ T)
          (d T) (autocorrLinWeight (d T) (σ T) j) i) i) T p.1 p.2|)
      (mem_product.mpr ⟨q.1.2, q.2.2⟩ : (q.1.1, q.2.1) ∈ ℐ T ×ˢ ℐ T)
  have hP1_O := isBigOProb_bootMaxComp_covRate (S₁ := S₁) (S₂ := S₂) (ξ := U)
    hc (by linarith) hβX hβX (fun h ↦ mul_pos (by linarith) h) hS₁_psd hdiag_lo
    ⟨CL, hCL, hdiag_hi⟩ ⟨Cp, hCp, hcard⟩
    (Eventually.of_forall fun T ω ↦ posSemidef_linear_bootstrapCovMatrix hK (k T) T (W T ω))
    (Eventually.of_forall fun T ω ↦ by
      rw [hU_eq T ω]; exact hasLaw_linear_bootstrapMultiplierMeasure hK (k T) T (W T ω))
    (hk.eventually_ge_atTop 2 |>.mono fun _ _ ↦ (kernelBiasRate_pos (by linarith)).le)
    (hk.eventually_ge_atTop 2 |>.mono fun _ _ ↦ by linarith) hΔ hv_lim hk_lim
  refine isLittleOProb_of_isBigOProb_mul_tendsto_zero
    (a := fun T ↦ (kernelBiasRate αX (k T) * (T : ℝ) ^ (7 * αX * βX)) ^ ((1 : ℝ) / 6) +
      (k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2)) ^ ((1 : ℝ) / 6)) ?_ ?_
  · simpa only [mul_one] using hP1_O
  · simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 6 ≠ 0)] using
      (hv_lim.rpow_const (p := (1 : ℝ) / 6) (Or.inr (by norm_num))).add
        (hk_lim.rpow_const (p := (1 : ℝ) / 6) (Or.inr (by norm_num)))

/-- **Theorem 4(ii)** (`\label{thm.bootstrap}`, `\eqref{eq.Boot_delta_rho}`): conditional
Kolmogorov consistency `o_p(1)` for `bootAutocorrRoot` over nonempty lag sets
`ℐ T ⊆ {1, ..., d T}` under `\eqref{eq.condH}` and `c ≤ σ_0`. -/
theorem bootAutocorrRoot_kolmogorov_isLittleOProb
    {E : Type*} [MeasurableSpace E] {μ : ℕ → ℤ → Measure E}
    [∀ T i, IsProbabilityMeasure (μ T i)] {g : ℕ → ℤ → (ℕ → E) → ℝ} {K : ℝ → ℝ}
    (hK : IsLagWindowKernel K) {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    {m αX βX αs αl c : ℝ} (hm : 8 ≤ m) (hαX : 2 < αX) (hc : 0 < c)
    (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (hσ0 : ∀ᶠ T in atTop,
      c ≤ autocovariance (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)) 0)
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (ℐ : ℕ → Finset ℕ) (hℐ_ne : ∀ T, (ℐ T).Nonempty)
    (hℐ_mem : ∀ T, ∀ j ∈ ℐ T, 1 ≤ j ∧ j ≤ d T)
    (hexp : GaussianApproxExponentCond m αX βX βX αs αl)
    (hvar : ∀ᶠ T in atTop, ∀ j ∈ ℐ T,
      c ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc (1 : ℤ) (T : ℤ),
        autocorrInfluence (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) i j ω)
        2 (Measure.infinitePi (μ T))).toReal)
    (hv_lim : Tendsto (fun T ↦ kernelBiasRate αX (k T) * (T : ℝ) ^ (7 * αX * βX)) atTop (𝓝 0))
    (hk_lim : Tendsto (fun T ↦ k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2))
      atTop (𝓝 0)) :
    IsLittleOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ sSup (Set.range fun x : ℝ ↦
        |(bootstrapMultiplierMeasure K (k T) T).real
            {ε | bootAutocorrRoot (fun i ↦ causalProcess (g T i) i ω) T (ℐ T) (hℐ_ne T) ε ≤ x} -
          (multivariateGaussian 0 (normalizedSumCovMatrix (Measure.infinitePi (μ T))
            (fun i (j : ↥(ℐ T)) ↦ autocorrInfluence (fun r ↦ causalProcess (g T r) r)
              (Measure.infinitePi (μ T)) i j.1) T)).real
            {y : EuclideanSpace ℝ ↥(ℐ T) | (univ : Finset ↥(ℐ T)).sup'
              ⟨⟨(hℐ_ne T).choose, (hℐ_ne T).choose_spec⟩, mem_univ _⟩
              (fun j ↦ |y j|) ≤ x}|))
      (fun _ ↦ 1) := by
  have hd_pos : ∀ᶠ T in atTop, 1 ≤ d T := Eventually.of_forall fun T ↦
    let ⟨j, hj⟩ := hℐ_ne T; (hℐ_mem T j hj).1.trans (hℐ_mem T j hj).2
  have hβX : 0 ≤ βX := nonneg_exponent_of_pos_nat_bound hd_pos hd
  have h2αβ : 2 * αX * βX ≤ 1 := by
    have h16 := hexp.sixteen_sum_lt_one; have : 0 ≤ βX / m := div_nonneg hβX (by linarith)
    rw [mul_div_assoc] at h16; linarith
  obtain ⟨_, _, _, _, _, hmean_all, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  obtain ⟨Cσ, hCσ, hσ_ev⟩ := autocovariance_decay_of_shortRangeDependent hX hstat
  obtain ⟨Cd, hCd, hd_ev⟩ := hd
  let _ (T : ℕ) : Nonempty ↥(ℐ T) := ⟨⟨(hℐ_ne T).choose, (hℐ_ne T).choose_spec⟩⟩
  let σ : ℕ → ℕ → ℝ := fun T l ↦
    autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (l : ℤ)
  have hσ_le : ∀ᶠ T in atTop, ∀ l : ℕ, |σ T l| ≤ Cσ := hσ_ev.mono fun T hT l ↦
    (le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by linarith))).trans (hT l)
  let gZ : ∀ T, ℤ → Fin (d T + 1) → (ℕ → E) → ℝ := fun T i r ↦
    quadraticCombFunctional (g T) (μ T) (d T) (autocorrLinWeight (d T) (σ T) r.1) i
  have hmrd_Z : IsMediumRangeDependent μ gZ (m / 2) (αX - 1) (αX * βX) :=
    isMediumRangeDependent_quadraticLinearComb (ι := fun T ↦ Fin (d T + 1)) hm hαX hβX hX d
      ⟨Cd, hCd, hd_ev⟩ (fun T r ↦ autocorrLinWeight (d T) (σ T) r.1)
      ⟨Cσ / c ^ 2 + 1 / c, by positivity, (hσ0.and hσ_le).mono fun T ⟨h0, hl⟩ r ↦
        (sum_sq_autocorrLinWeight_le (d T) r.1 hc h0 (hl r.1)).trans (by
          rw [add_sq, div_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, div_pow, one_pow]
          linarith [show 0 ≤ 2 * (Cσ / c ^ 2) * (1 / c) by positivity])⟩
  obtain ⟨hS₁_psd, hdiag_lo, ⟨CL, hCL, hdiag_hi_ev⟩, ⟨Cp, hCp, hcard_ev⟩⟩ :=
    normalizedSumCovMatrix_mrd_props hm hβX hmrd_Z ℐ hℐ_ne (fun T j hj ↦ (hℐ_mem T j hj).2)
      ⟨Cd, hCd, hd_ev⟩ (fun T i j ω ↦ autocorrInfluence (fun r ↦ causalProcess (g T r) r)
        (Measure.infinitePi (μ T)) i j ω) (fun T i j ω ↦
          (causalProcess_autocorrLinWeight_eq_autocorrInfluence (hℐ_mem T j.1 j.2).2 (hstat T)
            (hmean_all T 0 ()) i ω).symm) hvar
  let S₁ : ∀ T, Matrix ↥(ℐ T) ↥(ℐ T) ℝ := fun T ↦ normalizedSumCovMatrix
    (Measure.infinitePi (μ T)) (fun i (j : ↥(ℐ T)) ↦ autocorrInfluence
      (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) i j.1) T
  let U : ∀ T, (ℤ → E) → EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ ↥(ℐ T) := fun T ω ε ↦
    WithLp.toLp 2 (fun j : ↥(ℐ T) ↦ ∑ r : Fin T, (if j.1 ≤ r.1 then (Real.sqrt (T : ℝ))⁻¹ *
      sampleAutocorrInfluence (fun t ↦ causalProcess (g T t) t ω) T j.1 (r.1 + 1) else 0) * ε r)
  let η : ℕ → ℝ := fun T ↦ (max 0 (k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2))) ^
    (1 / 4 : ℝ) * (T : ℝ) ^ (-(3 / 2 : ℝ) * αX * βX)
  have hP1_o := autocorr_Piece1_isLittleOProb hK hk hm hαX hc hβX hCd hCL hCp hX hstat hσ0 d
    hd_ev ℐ hℐ_ne hℐ_mem hexp hv_lim hk_lim S₁ rfl hS₁_psd hdiag_lo hdiag_hi_ev hcard_ev
    U (fun _ _ _ _ ↦ rfl)
  have hP2_o := autocorr_Piece2_isLittleOProb hK hk hm hαX hc hβX h2αβ hCd hX hstat hσ0 hσ_le d
    hd_pos hd_ev ℐ hℐ_ne hℐ_mem hexp.sixteen_sum_lt_one hk_lim U (fun _ _ _ _ ↦ rfl) η
    (fun _ ↦ rfl)
  have hP3_o : IsLittleOProb (fun T ↦ Measure.infinitePi (μ T)) (fun T _ ↦ sSup (Set.range
      fun x : ℝ ↦ |(multivariateGaussian 0 (S₁ T)).real {y : EuclideanSpace ℝ ↥(ℐ T) |
        univ.sup' univ_nonempty (fun j ↦ |y j|) ≤ x + η T} - (multivariateGaussian 0 (S₁ T)).real
        {y : EuclideanSpace ℝ ↥(ℐ T) | univ.sup' univ_nonempty (fun j ↦ |y j|) ≤ x}|))
      (fun _ ↦ 1) :=
    isLittleOProb_of_tendsto_zero (tendsto_autocorr_antiConc_zero hc hαX hβX hCL hS₁_psd hdiag_lo
      hdiag_hi_ev hcard_ev hk hk_lim)
  refine isLittleOProb_of_le_eventually (isLittleOProb_add (isLittleOProb_add hP1_o hP2_o) hP3_o)
    (Eventually.of_forall fun T ↦ Eventually.of_forall fun ω ↦ ?_)
  rw [abs_of_nonneg (Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)),
    abs_of_nonneg (add_nonneg (add_nonneg (Real.sSup_nonneg
      (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)) measureReal_nonneg)
      (Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)))]
  exact kolmogorov_sSup_sub_le_three_pieces (bootstrapMultiplierMeasure K (k T) T)
    (multivariateGaussian 0 (S₁ T)) (η := η T)
    (bootAutocorrRoot (fun i ↦ causalProcess (g T i) i ω) T (ℐ T) (hℐ_ne T))
    (fun ε ↦ univ.sup' univ_nonempty fun j : ↥(ℐ T) ↦ |U T ω ε j|)
    (fun y : EuclideanSpace ℝ ↥(ℐ T) ↦ univ.sup' univ_nonempty fun j ↦ |y j|)

/-- **`HasLaw` companion to Theorem 4(ii)** (`\eqref{eq.Boot_delta_rho}`). -/
theorem bootAutocorrRoot_kolmogorov_isLittleOProb_hasLaw
    {E : Type*} [MeasurableSpace E] {Ω' : ℕ → Type*} [∀ T, MeasurableSpace (Ω' T)]
    {P' : ∀ T, Measure (Ω' T)} {μ : ℕ → ℤ → Measure E}
    [∀ T i, IsProbabilityMeasure (μ T i)] {g : ℕ → ℤ → (ℕ → E) → ℝ} {K : ℝ → ℝ}
    (hK : IsLagWindowKernel K) {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    {m αX βX αs αl c : ℝ} (hm : 8 ≤ m) (hαX : 2 < αX) (hc : 0 < c)
    (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (hσ0 : ∀ᶠ T in atTop,
      c ≤ autocovariance (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T)) 0)
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (ℐ : ℕ → Finset ℕ) (hℐ_ne : ∀ T, (ℐ T).Nonempty)
    (hℐ_mem : ∀ T, ∀ j ∈ ℐ T, 1 ≤ j ∧ j ≤ d T)
    (hexp : GaussianApproxExponentCond m αX βX βX αs αl)
    (hvar : ∀ᶠ T in atTop, ∀ j ∈ ℐ T,
      c ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc (1 : ℤ) (T : ℤ),
        autocorrInfluence (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) i j ω)
        2 (Measure.infinitePi (μ T))).toReal)
    (Y : ∀ T, Ω' T → EuclideanSpace ℝ ↥(ℐ T))
    (hY : ∀ T, HasLaw (Y T) (multivariateGaussian 0 (normalizedSumCovMatrix
      (Measure.infinitePi (μ T)) (fun i (j : ↥(ℐ T)) ↦ autocorrInfluence
        (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) i j.1) T)) (P' T))
    (hv_lim : Tendsto (fun T ↦ kernelBiasRate αX (k T) * (T : ℝ) ^ (7 * αX * βX)) atTop (𝓝 0))
    (hk_lim : Tendsto (fun T ↦ k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2))
      atTop (𝓝 0)) :
    IsLittleOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ sSup (Set.range fun x : ℝ ↦
        |(bootstrapMultiplierMeasure K (k T) T).real
            {ε | bootAutocorrRoot (fun i ↦ causalProcess (g T i) i ω) T (ℐ T) (hℐ_ne T) ε ≤ x} -
          (P' T).real {y | (univ : Finset ↥(ℐ T)).sup'
            ⟨⟨(hℐ_ne T).choose, (hℐ_ne T).choose_spec⟩, mem_univ _⟩
            (fun j ↦ |Y T y j|) ≤ x}|))
      (fun _ ↦ 1) := by
  refine isLittleOProb_of_le_eventually (bootAutocorrRoot_kolmogorov_isLittleOProb hK hk hm hαX
    hc hX hstat hσ0 d hd ℐ hℐ_ne hℐ_mem hexp hvar hv_lim hk_lim) (Eventually.of_forall fun T ↦
      Eventually.of_forall fun ω ↦ le_of_eq (congrArg abs ?_))
  let _ : Nonempty ↥(ℐ T) := ⟨⟨(hℐ_ne T).choose, (hℐ_ne T).choose_spec⟩⟩
  exact sSup_kolmogorov_hasLaw_congr (hY T)

end Papers.arxiv_2110_14067
