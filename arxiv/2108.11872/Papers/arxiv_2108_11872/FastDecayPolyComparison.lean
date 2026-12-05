module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_11872.FastDecayBounds
public import Papers.arxiv_2108_11872.FastDecayComparison
public import Papers.arxiv_2108_11872.FastDecayExpSpectrum
public import Papers.arxiv_2108_11872.FastDecayPolySpectrum
public import Papers.arxiv_2108_11872.IndividualGD
public import Papers.arxiv_2108_11872.IndividualRidge
public import Papers.arxiv_2108_11872.Setup

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Relative Sub-optimality Lower Bound for Fast Power-Law Eigenvalue Decay

Formalization of Theorem `thm:mainGDvsRidge_Upper:poly`: the finite-sample lower bound comparing
fixed-stepsize gradient descent against uniform-grid ridge regression when empirical covariance
eigenvalues decay as a fast power law ($s_i = i^{-\alpha}$, $\alpha > 1$).

## Main declarations

- `Papers.arxiv_2108_11872.relSuboptimality_poly_decay_lower`: finite-sample lower bound on
  $\mathcal{S}(\mathcal{C}^{\mathrm{GD}}(\eta, k), \mathcal{C}^{\mathrm{Ridge}}(\lambda_{\min}, k))$
  under fast power-law eigenvalue decay for all $\alpha > 1$ using `polyComparisonConst α`.

## Source correspondence

- Fast power-law relative sub-optimality lower bound (`thm:mainGDvsRidge_Upper:poly`): Section 2.2
  (lines 331–353) and Appendix B.8.

## Formalization Notes

- For `thm:mainGDvsRidge_Upper:poly`, applying the tight $1/16$ spectral threshold bound
  `fast_poly_uMinWith_tight_bound` alongside `gd_fast_decay_lower_with (c := 1 / 16)` avoids the
  missing `(1 - e^{-1/64})^{-1}` discrepancy in `polyComparisonConst α` (which writes
  $(1 - e^{-1/64})$ instead of $(1 - e^{-1/64})^{-1}$) and establishes the stated bound with
  constant `polyComparisonConst α` directly for every $\alpha > 1$.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2108_11872

/-! ### Shared Discretization Helpers and Spectral Sum Bounds -/

section Helpers

private lemma relSuboptimality_nonneg_of_grids {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    {C₁ C₂ : Finset (ℝ → ℝ)} (hC₁ : C₁.Nonempty) (hC₂ : C₂.Nonempty) :
    0 ≤ M.relSuboptimality C₁ C₂ := by
  rw [LinearRegressionModel.relSuboptimality_apply]
  exact div_nonneg
    ((M.le_classExcessRisk_iff C₁ hC₁ 0).mpr fun _ _ => M.excessRisk_spectralShrinker_nonneg _)
    ((M.le_classExcessRisk_iff C₂ hC₂ 0).mpr fun _ _ => M.excessRisk_spectralShrinker_nonneg _)

private lemma grid_params_of_optLam_lt_fourth {lamMin optLam eps δ : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hlamMin0 : 0 < lamMin) (hopt0 : 0 < optLam) (hopt_lt : optLam < 1 / 4)
    (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ)) (hj : j ≤ k - 2) (heps0 : 0 ≤ eps)
    (_heps1 : eps ≤ 1) (hopt_eq : optLam = lamMin + ((j : ℝ) + eps) * δ)
    (hk_64 : (1 / lamMin) * (64 * Real.log (1 + 1 / optLam)) ≤ (k : ℝ)) :
    lamMin < 1 ∧ 0 < δ ∧ lamMin ≤ optLam ∧ optLam ≤ 1 ∧ 64 ≤ k ∧ δ ≤ optLam ∧
      (3 / 4 : ℝ) ≤ ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2 := by
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < k := by positivity
  have hj_le : (j : ℝ) + eps ≤ (k : ℝ) - 1 := by
    have hj' : (j : ℝ) ≤ (k : ℝ) - 2 := by exact_mod_cast hj
    linarith
  have hlamMin_lt1 : lamMin < 1 := by
    by_contra hge; push Not at hge
    have hmul : ((j : ℝ) + eps) * δ = (((j : ℝ) + eps) / ((k : ℝ) - 1)) * (1 - lamMin) := by
      rw [hδ_def]; ring
    have hfrac_le : ((j : ℝ) + eps) / ((k : ℝ) - 1) ≤ 1 := (div_le_one hk1_pos).mpr hj_le
    have hsub_le : 1 - lamMin ≤ 0 := by linarith
    have hge1 : 1 ≤ lamMin + (((j : ℝ) + eps) / ((k : ℝ) - 1)) * (1 - lamMin) := by
      nlinarith
    linarith
  have hδ_pos : 0 < δ := by rw [hδ_def]; exact div_pos (sub_pos.mpr hlamMin_lt1) hk1_pos
  have hlamMin_le : lamMin ≤ optLam := by
    rw [hopt_eq]; linarith [mul_nonneg (add_nonneg (Nat.cast_nonneg j) heps0) hδ_pos.le]
  have hopt_le1 : optLam ≤ 1 := by linarith
  have hlog_gt1 : 1 < Real.log (1 + 1 / optLam) := by
    have h5 : 5 < 1 + 1 / optLam := by
      have : 4 < 1 / optLam := (lt_div_iff₀ hopt0).mpr (by linarith)
      linarith
    have he5 : Real.exp 1 < 5 := by linarith [Real.exp_one_lt_d9]
    exact Real.lt_log_iff_exp_lt (by positivity) |>.mpr (he5.trans h5)
  have hk_lamMin_gt : 64 < (k : ℝ) * lamMin := by
    have h1 : 64 / lamMin < (1 / lamMin) * (64 * Real.log (1 + 1 / optLam)) := by
      rw [show (1 / lamMin) * (64 * Real.log (1 + 1 / optLam)) =
        (64 * Real.log (1 + 1 / optLam)) / lamMin by ring]
      exact div_lt_div_of_pos_right (by linarith) hlamMin0
    have h2 : 64 / lamMin < (k : ℝ) := h1.trans_le hk_64
    exact (div_lt_iff₀ hlamMin0).mp h2
  have hk_real_gt : (64 : ℝ) < k := by
    have : (k : ℝ) * lamMin < (k : ℝ) * 1 := by nlinarith
    linarith
  have hk64 : 64 ≤ k := Nat.le_of_lt (Nat.cast_lt.mp hk_real_gt)
  have hδ_le : δ ≤ optLam := by
    have h1 : 1 - lamMin ≤ 1 := by linarith
    have h2 : 1 / ((k : ℝ) - 1) ≤ 2 / (k : ℝ) := by
      rw [div_le_div_iff₀ hk1_pos hk_pos]; linarith
    have h3 : 2 / (k : ℝ) ≤ lamMin := by
      rw [div_le_iff₀ hk_pos]; linarith
    calc δ = (1 - lamMin) * (1 / ((k : ℝ) - 1)) := by rw [hδ_def]; ring
      _ ≤ 1 * (2 / (k : ℝ)) := mul_le_mul h1 h2 (div_nonneg zero_le_one hk1_pos.le) zero_le_one
      _ ≤ lamMin := by linarith
      _ ≤ optLam := hlamMin_le
  have hk_ratio : (3 / 4 : ℝ) ≤ ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2 := by
    have hk_r : (64 : ℝ) ≤ k := by exact_mod_cast hk64
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  exact ⟨hlamMin_lt1, hδ_pos, hlamMin_le, hopt_le1, hk64, hδ_le, hk_ratio⟩

private lemma ridgeErrorFun_spectral_eq {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω) (δ : ℝ) :
    M.optLam * ∫ s, ridgeErrorFun M.optLam δ s ∂(M.spectralMeasure : Measure ℝ) =
      (δ ^ 2 / d) * (∑ i : Fin M.sampleCov.rank,
        (if M.optLam < M.posEigenvalues i then (M.posEigenvalues i)⁻¹ ^ 2 else 0) +
        M.optLam ^ (-3 : ℝ) * ∑ i : Fin M.sampleCov.rank,
          (if M.posEigenvalues i ≤ M.optLam then M.posEigenvalues i else 0)) := by
  have hlam0 := M.optLam_pos
  rw [M.integral_spectralMeasure_of_zero_eq_zero (ridgeErrorFun_zero hlam0.le δ)]
  have hterm : ∀ i : Fin M.sampleCov.rank,
      M.optLam * ridgeErrorFun M.optLam δ (M.posEigenvalues i) =
        δ ^ 2 * ((if M.optLam < M.posEigenvalues i then (M.posEigenvalues i)⁻¹ ^ 2 else 0) +
          M.optLam ^ (-3 : ℝ) *
            (if M.posEigenvalues i ≤ M.optLam then M.posEigenvalues i else 0)) := by
    intro i; rw [ridgeErrorFun_apply]
    have hsi : 0 < M.posEigenvalues i := M.posEigenvalues_pos i
    have h3 : M.optLam ^ (-3 : ℝ) = (M.optLam ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hlam0.le, Real.rpow_natCast]
    by_cases hgt : M.optLam < M.posEigenvalues i
    · have hle : ¬ M.posEigenvalues i ≤ M.optLam := not_le.mpr hgt
      rw [ite_eq_left hgt, ite_eq_left hgt, ite_eq_right hle, mul_zero, add_zero]
      field_simp
    · have hle : M.posEigenvalues i ≤ M.optLam := not_lt.mp hgt
      rw [ite_eq_right hgt, ite_eq_right hgt, ite_eq_left hle, zero_add, h3]
      field_simp
  rw [show M.optLam * ((d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank,
      ridgeErrorFun M.optLam δ (M.posEigenvalues i)) =
      (d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank,
        M.optLam * ridgeErrorFun M.optLam δ (M.posEigenvalues i) by
    rw [← mul_assoc, mul_comm M.optLam (d : ℝ)⁻¹, mul_assoc, Finset.mul_sum]]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma gdErrorFun_nonneg_of_pos {lam η s : ℝ} (hlam : 0 < lam) (_hη : 0 ≤ η) (hs : 0 ≤ s) :
    0 ≤ gdErrorFun lam η s := by
  rw [gdErrorFun_apply]
  split_ifs <;> positivity

private lemma rpow_neg_le_iff_ge {x y α : ℝ} (hx : 0 < x) (hy : 0 < y) (hα : 0 < α) :
    x ^ (-α) ≤ y ↔ y ^ (-α⁻¹) ≤ x := by
  rw [← not_lt, ← not_lt]; exact not_congr (rpow_neg_lt_iff_gt hx hy hα)

private lemma fast_poly_num_sum_ge (r : ℕ) {α lam v : ℝ} (hα : 1 < α)
    (hlam0 : 0 < lam) (hv0 : 0 < v) (hlam_lt : lam < v)
    (hv12 : 12 < v ^ (-α⁻¹)) (hrank : lam ^ (-α⁻¹) ≤ r) :
    ((11 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) * v ^ (-(2 + α⁻¹)) ≤
      ∑ i : Fin r,
        if v < ((i : ℕ) + 1 : ℝ) ^ (-α) then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  set M₀ : ℕ := Nat.ceil (v ^ (-α⁻¹))
  have hM₀_ge13 : 13 ≤ M₀ := by
    by_contra hlt; push Not at hlt
    have h1 : v ^ (-α⁻¹) ≤ ((12 : ℕ) : ℝ) := Nat.ceil_le.mp (by omega)
    norm_num at h1; linarith
  set N₁ : ℕ := M₀ - 1
  have hN₁_add : N₁ + 1 = M₀ := Nat.sub_add_cancel (by omega)
  have hN₁_lt : (N₁ : ℝ) < v ^ (-α⁻¹) := by
    have h1 := Nat.lt_ceil.mp (Nat.sub_lt (by omega : 0 < M₀) one_pos)
    exact h1
  have hM₀_lt_L : v ^ (-α⁻¹) < lam ^ (-α⁻¹) :=
    Real.rpow_lt_rpow_of_neg hlam0 hlam_lt (neg_lt_zero.mpr (inv_pos.mpr hα0))
  have hN₁_le_r : N₁ ≤ r := Nat.cast_le.mp (hN₁_lt.le.trans (hM₀_lt_L.le.trans hrank))
  have hN₁_ge : (11 / 12 : ℝ) * v ^ (-α⁻¹) ≤ (N₁ : ℝ) := by
    have h1 : v ^ (-α⁻¹) ≤ (M₀ : ℝ) := Nat.le_ceil _
    have h2 : (M₀ : ℝ) = (N₁ : ℝ) + 1 := by exact_mod_cast hN₁_add.symm
    linarith
  have hsum_ge : ∑ j ∈ Finset.Ico 0 N₁, ((j + 1 : ℕ) : ℝ) ^ (2 * α) ≤
      ∑ i : Fin r,
        if v < ((i : ℕ) + 1 : ℝ) ^ (-α) then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      if v < (i + 1 : ℝ) ^ (-α) then ((i + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0),
      Nat.Ico_zero_eq_range]
    refine le_trans (Finset.sum_le_sum fun i hi => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN₁_le_r)
        fun _ _ _ => by split_ifs <;> positivity)
    have hi_lt : i + 1 < M₀ := by have := Finset.mem_range.mp hi; omega
    have hi_rpow : ((i : ℝ) + 1) < v ^ (-α⁻¹) := by exact_mod_cast Nat.lt_ceil.mp hi_lt
    have hgt : v < ((i : ℝ) + 1) ^ (-α) :=
      (rpow_neg_lt_iff_gt (by positivity) hv0 hα0).mpr hi_rpow
    rw [ite_eq_left hgt]
    have hid : (((i : ℝ) + 1) ^ (-α))⁻¹ ^ 2 = ((i + 1 : ℕ) : ℝ) ^ (2 * α) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        Nat.cast_add, Nat.cast_one]
      congr 1; push_cast; ring
    exact hid.symm.le
  have hmono : MonotoneOn (fun x : ℝ => x ^ (2 * α)) (Set.Icc ((0 : ℕ) : ℝ) (N₁ : ℝ)) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow (by simpa using hx.1) hxy (by positivity)
  have hint_le : ∫ x in (0 : ℝ)..(N₁ : ℝ), x ^ (2 * α) ≤
      ∑ j ∈ Finset.Ico 0 N₁, ((j + 1 : ℕ) : ℝ) ^ (2 * α) := by
    simpa only [Nat.cast_zero] using hmono.integral_le_sum_Ico (Nat.zero_le N₁)
  have hint_eq : ∫ x in (0 : ℝ)..(N₁ : ℝ), x ^ (2 * α) =
      (N₁ : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 * α)),
      show 2 * α + 1 = 1 + 2 * α by ring, Real.zero_rpow (by linarith), sub_zero]
  have hrpow_le : ((11 / 12 : ℝ) * v ^ (-α⁻¹)) ^ (1 + 2 * α) ≤ (N₁ : ℝ) ^ (1 + 2 * α) :=
    Real.rpow_le_rpow (by positivity) hN₁_ge (by positivity)
  have hid2 : ((11 / 12 : ℝ) * v ^ (-α⁻¹)) ^ (1 + 2 * α) / (1 + 2 * α) =
      ((11 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) * v ^ (-(2 + α⁻¹)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hv0.le,
      show (-α⁻¹) * (1 + 2 * α) = -(2 + α⁻¹) by field_simp; ring]
    ring
  refine le_trans ?_ (hint_le.trans hsum_ge)
  rw [hint_eq, ← hid2]
  exact div_le_div_of_nonneg_right hrpow_le (by positivity)

private lemma fast_poly_ridge_upper_sums (r : ℕ) {α lam : ℝ} (hα : 1 < α)
    (hlam0 : 0 < lam) (hL12 : 12 < lam ^ (-α⁻¹)) :
    lam * (∑ i : Fin r,
        if lam < ((i : ℕ) + 1 : ℝ) ^ (-α) then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) +
      lam ^ (-2 : ℝ) * (∑ i : Fin r,
        if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ lam then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) ≤
      ((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1)) * lam ^ (-(1 + α⁻¹)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  set L : ℝ := lam ^ (-α⁻¹)
  set M_L : ℕ := Nat.ceil L
  have hM_ge13 : 13 ≤ M_L := by
    by_contra hlt; push Not at hlt
    have h1 : L ≤ ((12 : ℕ) : ℝ) := Nat.ceil_le.mp (by omega)
    norm_num at h1; linarith
  have hM_lt : (M_L : ℝ) < L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hML_eq : lam * L ^ (1 + 2 * α) = lam ^ (-(1 + α⁻¹)) := by
    dsimp [L]
    conv_lhs => lhs; rw [← Real.rpow_one lam]
    rw [← Real.rpow_mul hlam0.le, ← Real.rpow_add hlam0]
    congr 1; field_simp; ring
  have hbig_le : ∑ i : Fin r,
      (if lam < ((i : ℕ) + 1 : ℝ) ^ (-α) then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) ≤
      ((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) * L ^ (1 + 2 * α) := by
    have hterm : ∀ i : ℕ,
        (if lam < (i + 1 : ℝ) ^ (-α) then ((i + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) ≤
          if i + 1 ∈ Finset.Ico 1 M_L then ((i + 1 : ℕ) : ℝ) ^ (2 * α) else 0 := by
      intro i; split_ifs with hlt hmem
      · have hid : ((i + 1 : ℝ) ^ (-α))⁻¹ ^ 2 = ((i + 1 : ℕ) : ℝ) ^ (2 * α) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
            Nat.cast_add, Nat.cast_one]
          congr 1; push_cast; ring
        exact hid.le
      · exfalso; apply hmem; rw [Finset.mem_Ico]
        exact ⟨by omega, Nat.lt_ceil.mpr
          (by simpa [Nat.cast_add, Nat.cast_one] using
            (rpow_neg_lt_iff_gt (by positivity) hlam0 hα0).mp hlt)⟩
      · positivity
      · exact le_rfl
    have hsum1 : ∑ i : Fin r,
        (if lam < ((i : ℕ) + 1 : ℝ) ^ (-α) then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) ≤
        ∑ j ∈ Finset.Ico 1 M_L, (j : ℝ) ^ (2 * α) := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        if lam < (i + 1 : ℝ) ^ (-α) then ((i + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0)]
      calc ∑ i ∈ Finset.range r, _ ≤ ∑ i ∈ Finset.range (r + M_L), _ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right r M_L))
              fun _ _ _ => by split_ifs <;> positivity
        _ ≤ ∑ i ∈ Finset.range (r + M_L),
              (if i + 1 ∈ Finset.Ico 1 M_L then ((i + 1 : ℕ) : ℝ) ^ (2 * α) else 0) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = ∑ j ∈ Finset.Ico 1 (r + M_L + 1),
              (if j ∈ Finset.Ico 1 M_L then (j : ℝ) ^ (2 * α) else 0) := by
            have h := Finset.sum_Ico_add
              (fun j : ℕ => if j ∈ Finset.Ico 1 M_L then (j : ℝ) ^ (2 * α) else 0) 0 (r + M_L) 1
            rw [Nat.Ico_zero_eq_range] at h; simpa only [zero_add, add_comm 1] using h
        _ = ∑ j ∈ Finset.Ico 1 M_L, (j : ℝ) ^ (2 * α) := by
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
            ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    have hmono : MonotoneOn (fun x : ℝ => x ^ (2 * α)) (Set.Icc ((1 : ℕ) : ℝ) (M_L : ℝ)) :=
      fun _ hx _ _ hxy => Real.rpow_le_rpow (by linarith [hx.1]) hxy (by positivity)
    have hint1 : ∑ j ∈ Finset.Ico 1 M_L, (j : ℝ) ^ (2 * α) ≤
        ∫ x in (1 : ℝ)..(M_L : ℝ), x ^ (2 * α) := by
      simpa only [Nat.cast_one] using hmono.sum_le_integral_Ico (by omega : 1 ≤ M_L)
    have hint2 : ∫ x in (1 : ℝ)..(M_L : ℝ), x ^ (2 * α) ≤ ∫ x in (0 : ℝ)..(L + 1), x ^ (2 * α) :=
      intervalIntegral.integral_mono_interval zero_le_one (by exact_mod_cast (by omega : 1 ≤ M_L))
        hM_lt.le (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
          Real.rpow_nonneg hx.1.le (2 * α))
        (continuousOn_id.rpow_const fun _ _ => Or.inr (by positivity)).intervalIntegrable
    have hint_eq : ∫ x in (0 : ℝ)..(L + 1), x ^ (2 * α) =
        (L + 1) ^ (1 + 2 * α) / (1 + 2 * α) := by
      rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 * α)),
        show 2 * α + 1 = 1 + 2 * α by ring, Real.zero_rpow (by linarith), sub_zero]
    have hL1 : (L + 1) ^ (1 + 2 * α) ≤ ((13 / 12 : ℝ) * L) ^ (1 + 2 * α) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have hid : ((13 / 12 : ℝ) * L) ^ (1 + 2 * α) / (1 + 2 * α) =
        ((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) * L ^ (1 + 2 * α) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    exact hsum1.trans (hint1.trans (hint2.trans ((hint_eq ▸
      div_le_div_of_nonneg_right hL1 (by positivity)).trans_eq hid)))
  have hsmall_le : ∑ i : Fin r,
      (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ lam then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) ≤
      lam + L ^ (1 - α) / (α - 1) := by
    rcases le_or_gt r (M_L - 1) with hrM | hMr
    · have hzero : ∑ i : Fin r,
          (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ lam then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun hle => by
          have h1 : M_L ≤ (i : ℕ) + 1 := Nat.ceil_le.mpr
            (by simpa using (rpow_neg_le_iff_ge (by positivity) hlam0 hα0).mp hle)
          omega
      rw [hzero]; have : 0 < α - 1 := sub_pos.mpr hα; positivity
    · have hsum1 : ∑ i : Fin r,
          (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ lam then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) ≤
          ∑ j ∈ Finset.Ico M_L (r + 1), (j : ℝ) ^ (-α) := by
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
          if (i + 1 : ℝ) ^ (-α) ≤ lam then (i + 1 : ℝ) ^ (-α) else 0)]
        calc ∑ i ∈ Finset.range r, _ ≤ ∑ i ∈ Finset.range r,
              (if i + 1 ∈ Finset.Ico M_L (r + 1) then ((i + 1 : ℕ) : ℝ) ^ (-α) else 0) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hir : i < r := Finset.mem_range.mp hi
                split_ifs with hle hmem
                · rw [Nat.cast_add, Nat.cast_one]
                · exfalso; apply hmem; rw [Finset.mem_Ico]
                  exact ⟨Nat.ceil_le.mpr (by simpa using
                    (rpow_neg_le_iff_ge (by positivity) hlam0 hα0).mp hle), by omega⟩
                · positivity
                · exact le_rfl
          _ = ∑ j ∈ Finset.Ico 1 (r + 1),
                (if j ∈ Finset.Ico M_L (r + 1) then (j : ℝ) ^ (-α) else 0) := by
              have h := Finset.sum_Ico_add
                (fun j : ℕ => if j ∈ Finset.Ico M_L (r + 1) then (j : ℝ) ^ (-α) else 0) 0 r 1
              rw [Nat.Ico_zero_eq_range] at h; simpa only [zero_add, add_comm 1] using h
          _ = ∑ j ∈ Finset.Ico M_L (r + 1), (j : ℝ) ^ (-α) := by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
              ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      have hMr' : M_L < r + 1 := by omega
      have hsplit := Finset.sum_eq_sum_Ico_succ_bot hMr' (fun j : ℕ => (j : ℝ) ^ (-α))
      have hbot : (M_L : ℝ) ^ (-α) ≤ lam := by
        have h1 : (M_L : ℝ) ^ (-α) ≤ L ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.le_ceil L) (neg_nonpos.mpr hα0.le)
        have h2 : L ^ (-α) = lam := by
          dsimp [L]; rw [← Real.rpow_mul hlam0.le, neg_mul_neg, inv_mul_cancel₀ hα0.ne',
            Real.rpow_one]
        linarith
      have hshift : ∑ j ∈ Finset.Ico (M_L + 1) (r + 1), (j : ℝ) ^ (-α) =
          ∑ k ∈ Finset.Ico M_L r, ((k + 1 : ℕ) : ℝ) ^ (-α) := by
        have h := Finset.sum_Ico_add (fun j : ℕ => (j : ℝ) ^ (-α)) M_L r 1
        simpa only [add_comm 1] using h.symm
      have hanti : AntitoneOn (fun x : ℝ => x ^ (-α)) (Set.Icc (M_L : ℝ) (r : ℝ)) :=
        fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos
          (lt_of_lt_of_le (by positivity) hx.1) hxy (neg_nonpos.mpr hα0.le)
      have hint1 : ∑ k ∈ Finset.Ico M_L r, ((k + 1 : ℕ) : ℝ) ^ (-α) ≤
          ∫ x in (M_L : ℝ)..(r : ℝ), x ^ (-α) :=
        hanti.sum_le_integral_Ico (by omega : M_L ≤ r)
      have hint2 : ∫ x in (M_L : ℝ)..(r : ℝ), x ^ (-α) ≤ ∫ x in L..(r : ℝ), x ^ (-α) :=
        intervalIntegral.integral_mono_interval (Nat.le_ceil L)
          (by exact_mod_cast (by omega : M_L ≤ r)) le_rfl
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
            Real.rpow_nonneg ((by positivity : 0 < L).le.trans hx.1.le) (-α))
          (continuousOn_id.rpow_const fun x hx => Or.inl (by
            have hle_M : L ≤ (r : ℝ) :=
              (Nat.le_ceil L).trans (by exact_mod_cast (by omega : M_L ≤ r))
            rw [Set.uIcc_of_le hle_M] at hx
            exact ((by positivity : 0 < L).trans_le hx.1).ne')).intervalIntegrable
      have hLr : L ≤ (r : ℝ) := (Nat.le_ceil L).trans (by exact_mod_cast (by omega : M_L ≤ r))
      have hint_eq : ∫ x in L..(r : ℝ), x ^ (-α) =
          (L ^ (1 - α) - (r : ℝ) ^ (1 - α)) / (α - 1) := by
        rw [integral_rpow (Or.inr ⟨by linarith, fun hmem => by
          rw [Set.uIcc_of_le hLr] at hmem; linarith [hmem.1, (by positivity : 0 < L)]⟩)]
        have hne1 : 1 - α ≠ 0 := by linarith
        have hne2 : α - 1 ≠ 0 := by linarith
        rw [show -α + 1 = 1 - α by ring, div_eq_div_iff hne1 hne2]; ring
      have htail_bound : ∫ x in L..(r : ℝ), x ^ (-α) ≤ L ^ (1 - α) / (α - 1) := by
        rw [hint_eq]
        exact div_le_div_of_nonneg_right
          (by linarith [Real.rpow_nonneg (Nat.cast_nonneg r) (1 - α)]) (sub_pos.mpr hα).le
      linarith [hsum1, hsplit, hbot, hshift, hint1, hint2, htail_bound]
  have h1 : lam * (∑ i : Fin r,
      if lam < ((i : ℕ) + 1 : ℝ) ^ (-α) then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) ≤
      ((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) * lam ^ (-(1 + α⁻¹)) := by
    calc _ ≤ lam * (((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) * L ^ (1 + 2 * α)) :=
          mul_le_mul_of_nonneg_left hbig_le hlam0.le
      _ = ((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) * (lam * L ^ (1 + 2 * α)) := by ring
      _ = _ := by rw [hML_eq]
  have hL_rel : L ^ (1 - α) = lam ^ (1 - α⁻¹) := by
    dsimp [L]; rw [← Real.rpow_mul hlam0.le, show (-α⁻¹) * (1 - α) = 1 - α⁻¹ by field_simp; ring]
  have hlam_m2 : lam ^ (-2 : ℝ) * lam = lam⁻¹ := by
    conv_lhs => rhs; rw [← Real.rpow_one lam]
    rw [← Real.rpow_add hlam0, show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  have hlam_m2_tail : lam ^ (-2 : ℝ) * lam ^ (1 - α⁻¹) = lam ^ (-(1 + α⁻¹)) := by
    rw [← Real.rpow_add hlam0]; congr 1; ring
  have hlam_inv_le : lam⁻¹ ≤ (1 / 12 : ℝ) * lam ^ (-(1 + α⁻¹)) := by
    have hL_inv : L⁻¹ ≤ 1 / 12 := by
      calc L⁻¹ ≤ (12 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hL12.le
        _ = 1 / 12 := by norm_num
    have hmul : L⁻¹ * lam ^ (-(1 + α⁻¹)) = lam⁻¹ := by
      dsimp [L]; rw [← Real.rpow_neg hlam0.le, neg_neg, ← Real.rpow_add hlam0,
        show α⁻¹ + -(1 + α⁻¹) = -1 by ring, Real.rpow_neg_one]
    calc lam⁻¹ = L⁻¹ * lam ^ (-(1 + α⁻¹)) := hmul.symm
      _ ≤ (1 / 12 : ℝ) * lam ^ (-(1 + α⁻¹)) :=
          mul_le_mul_of_nonneg_right hL_inv (by positivity)
  have hfrac_le : (1 / 12 : ℝ) + 1 / (α - 1) ≤ α / (α - 1) := by
    have hαm : 0 < α - 1 := sub_pos.mpr hα
    rw [div_add_div _ _ (by norm_num) hαm.ne', div_le_div_iff₀ (by positivity) hαm]
    nlinarith
  have h2 : lam ^ (-2 : ℝ) * (∑ i : Fin r,
      if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ lam then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) ≤
      (α / (α - 1)) * lam ^ (-(1 + α⁻¹)) := by
    calc _ ≤ lam ^ (-2 : ℝ) * (lam + L ^ (1 - α) / (α - 1)) :=
          mul_le_mul_of_nonneg_left hsmall_le (by positivity)
      _ = lam ^ (-2 : ℝ) * lam + (lam ^ (-2 : ℝ) * lam ^ (1 - α⁻¹)) / (α - 1) := by
          rw [hL_rel]; ring
      _ = lam⁻¹ + lam ^ (-(1 + α⁻¹)) / (α - 1) := by rw [hlam_m2, hlam_m2_tail]
      _ ≤ (1 / 12 : ℝ) * lam ^ (-(1 + α⁻¹)) + (1 / (α - 1)) * lam ^ (-(1 + α⁻¹)) := by
          linarith [show lam ^ (-(1 + α⁻¹)) / (α - 1) =
            (1 / (α - 1)) * lam ^ (-(1 + α⁻¹)) by ring]
      _ = ((1 / 12 : ℝ) + 1 / (α - 1)) * lam ^ (-(1 + α⁻¹)) := by ring
      _ ≤ (α / (α - 1)) * lam ^ (-(1 + α⁻¹)) :=
          mul_le_mul_of_nonneg_right hfrac_le (by positivity)
  linarith

end Helpers

/-! ### Constant Comparison and `thm:mainGDvsRidge_Upper:poly` -/

section PolynomialComparison

private lemma c8_ge_inv9 : (1 / 9 : ℝ) ≤ 1 - Real.exp (-(1 / 8 : ℝ)) := by
  have h := (one_sub_exp_neg_bounds (by norm_num : (0 : ℝ) < 1 / 8)).1
  norm_num at h; exact h

private lemma c32_pos : 0 < 1 - Real.exp (-(1 / 32 : ℝ)) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

private lemma c32_le : 1 - Real.exp (-(1 / 32 : ℝ)) ≤ 1 / 32 :=
  (one_sub_exp_neg_bounds (by norm_num : (0 : ℝ) < 1 / 32)).2

private lemma poly_v_bound {α : ℝ} (hα : 1 < α) :
    1 ≤ (512 / 27 : ℝ) *
      ((11 / 13 : ℝ) * (11 / 12) * (5 / 6) * (1 / 6630 : ℝ) ^ (1 / 2 : ℝ) *
        (2 : ℝ) ^ (4 + α + α ^ 2)) ^ (1 + 2 * α) := by
  set v : ℝ := (11 / 13 : ℝ) * (11 / 12) * (5 / 6) * (1 / 6630 : ℝ) ^ (1 / 2 : ℝ) *
    (2 : ℝ) ^ (4 + α + α ^ 2)
  have hsqrt_sq : ((1 / 6630 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 1 / 6630 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  rcases le_or_gt α (3 / 2) with hα32 | hα32
  · set v₀ : ℝ := (11 / 13 : ℝ) * (11 / 12) * (5 / 6) * (1 / 6630 : ℝ) ^ (1 / 2 : ℝ) * 64
    have hv₀_pos : 0 < v₀ := by positivity
    have hv₀_le : v₀ ≤ v := by
      have h6 : (64 : ℝ) ≤ (2 : ℝ) ^ (4 + α + α ^ 2) := by
        rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      dsimp [v₀, v]; gcongr
    have hv₀_le1 : v₀ ≤ 1 := by
      have hsq : v₀ ^ 2 ≤ 1 := by
        have hv₀_sq : v₀ ^ 2 =
            ((11 / 13 : ℝ) * (11 / 12) * (5 / 6) * 64) ^ 2 *
              ((1 / 6630 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
          dsimp [v₀]; ring
        rw [hv₀_sq, hsqrt_sq]; norm_num
      nlinarith
    have hv₀_pow : v₀ ^ (4 : ℝ) ≤ v ^ (1 + 2 * α) := by
      have h1 : v₀ ^ (4 : ℝ) ≤ v₀ ^ (1 + 2 * α) :=
        Real.rpow_le_rpow_of_exponent_ge hv₀_pos hv₀_le1 (by linarith)
      have h2 : v₀ ^ (1 + 2 * α) ≤ v ^ (1 + 2 * α) :=
        Real.rpow_le_rpow hv₀_pos.le hv₀_le (by positivity)
      exact h1.trans h2
    have hv₀_rat : 1 ≤ (512 / 27 : ℝ) * v₀ ^ (4 : ℝ) := by
      have hv₀_p4 : v₀ ^ (4 : ℝ) =
          ((11 / 13 : ℝ) * (11 / 12) * (5 / 6) * 64) ^ 4 *
            (((1 / 6630 : ℝ) ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        dsimp [v₀]; ring
      rw [hv₀_p4, hsqrt_sq]; norm_num
    nlinarith
  · have hv_ge1 : 1 ≤ v := by
      set v₁ : ℝ := (11 / 13 : ℝ) * (11 / 12) * (5 / 6) * (1 / 6630 : ℝ) ^ (1 / 2 : ℝ) * 128
      have hv₁_pos : 0 < v₁ := by positivity
      have hv₁_le : v₁ ≤ v := by
        have h7 : (128 : ℝ) ≤ (2 : ℝ) ^ (4 + α + α ^ 2) := by
          rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
        dsimp [v₁, v]; gcongr
      have hv₁_sq : 1 ≤ v₁ ^ 2 := by
        have hv₁_eq : v₁ ^ 2 =
            ((11 / 13 : ℝ) * (11 / 12) * (5 / 6) * 128) ^ 2 *
              ((1 / 6630 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
          dsimp [v₁]; ring
        rw [hv₁_eq, hsqrt_sq]; norm_num
      nlinarith
    have hv_pow_ge1 : 1 ≤ v ^ (1 + 2 * α) := Real.one_le_rpow hv_ge1 (by positivity)
    linarith

private lemma poly_rhs_fac_le {α : ℝ} (hα : 1 < α) :
    (11 / 13 : ℝ) ^ (1 + 2 * α) *
      (1 + ((α - 1) / α) * (13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) ≤ 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hid : (11 / 13 : ℝ) ^ (1 + 2 * α) *
      (1 + ((α - 1) / α) * (13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) =
      (11 / 13 : ℝ) ^ (1 + 2 * α) + ((α - 1) / α) / (1 + 2 * α) * (11 / 12 : ℝ) ^ (1 + 2 * α) := by
    have hm : (11 / 13 : ℝ) ^ (1 + 2 * α) * (13 / 12 : ℝ) ^ (1 + 2 * α) =
        (11 / 12 : ℝ) ^ (1 + 2 * α) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    linear_combination (((α - 1) / α) / (1 + 2 * α)) * hm
  have h1113 : (11 / 13 : ℝ) ^ (1 + 2 * α) ≤ (11 / 13 : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  have h1113' : (11 / 13 : ℝ) ^ (3 : ℝ) = 1331 / 2197 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h1112 : (11 / 12 : ℝ) ^ (1 + 2 * α) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have ha_le : ((α - 1) / α) / (1 + 2 * α) ≤ 1 / 3 := by
    have h1 : (α - 1) / α ≤ 1 := (div_le_one hα0).mpr (by linarith)
    have h2 : 3 ≤ 1 + 2 * α := by linarith
    exact div_le_div₀ zero_le_one h1 (by norm_num) h2
  nlinarith [show 0 ≤ ((α - 1) / α) / (1 + 2 * α) by positivity]

private lemma polyComparisonConst_le_exact {α : ℝ} (hα : 1 < α) :
    polyComparisonConst α ≤
      ((3 / 64 : ℝ) * (1 - Real.exp (-(1 / 8 : ℝ))) ^ 2 *
          ((11 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) *
          (2 * fastPolyTightK α) ^ (-(2 + α⁻¹))) /
        ((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α + 1 := by linarith
  have hαm : 0 < α - 1 := sub_pos.mpr hα
  have hc8 := c8_ge_inv9
  have hc16_pos := c16_pos
  have hc16 := inv_17_le_c16
  have hc32_pos := c32_pos
  have hc32 := c32_le
  have hc64_pos := c64_pos
  have hc64 := inv_65_le_c64
  set c₈ := 1 - Real.exp (-(1 / 8 : ℝ))
  set c₁₆ := 1 - Real.exp (-(1 / 16 : ℝ))
  set c₃₂ := 1 - Real.exp (-(1 / 32 : ℝ))
  set c₆₄ := 1 - Real.exp (-(1 / 64 : ℝ))
  set B := (2 : ℝ) ^ (1 + α + α⁻¹) * 6 * (6 / 5 : ℝ) ^ (α + 1) * c₁₆⁻¹
  have hB_pos : 0 < B := by positivity
  set lhs_in := (11 / 12 : ℝ) * B ^ (-1 / (α + 1))
  set rhs_in := (2 : ℝ) ^ (-(2 + α * (1 + α))) * (1 + (2 : ℝ) ^ (4 + 3 * α) * c₆₄) ^ (-1 / (α + 1))
  have hlhs_pos : 0 < lhs_in := by positivity
  have hrhs_pos : 0 < rhs_in := by positivity
  have h2K_pow : (2 * fastPolyTightK α) ^ (-(2 + α⁻¹)) = B ^ (-((1 + 2 * α) / (α + 1))) := by
    have h2eq : (2 : ℝ) = ((2 : ℝ) ^ ((α + 1) / α)) ^ (α / (α + 1)) := by
      rw [← Real.rpow_mul zero_le_two,
        show ((α + 1) / α) * (α / (α + 1)) = 1 by field_simp, Real.rpow_one]
    have h2K_eq : 2 * fastPolyTightK α = B ^ (α / (α + 1)) := by
      conv_lhs => lhs; rw [h2eq]
      rw [fastPolyTightK_apply, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      have hpow : (2 : ℝ) ^ ((α + 1) / α) * (2 : ℝ) ^ α = (2 : ℝ) ^ (1 + α + α⁻¹) := by
        rw [← Real.rpow_add zero_lt_two]; congr 1; field_simp; ring
      dsimp [B]; linear_combination (6 * (6 / 5 : ℝ) ^ (α + 1) * c₁₆⁻¹) * hpow
    rw [h2K_eq, ← Real.rpow_mul hB_pos.le]
    congr 1; field_simp; ring
  have hlhs_pow : (11 / 12 : ℝ) ^ (1 + 2 * α) * (2 * fastPolyTightK α) ^ (-(2 + α⁻¹)) =
      lhs_in ^ (1 + 2 * α) := by
    rw [h2K_pow]
    conv_rhs =>
      rw [show lhs_in = (11 / 12 : ℝ) * B ^ (-1 / (α + 1)) from rfl,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB_pos.le]
    congr 2; ring
  have hrhs_pow : (2 : ℝ) ^ (-(1 + 2 * α) * (2 + α * (1 + α))) *
      (1 + (2 : ℝ) ^ (4 + 3 * α) * c₆₄) ^ (-((1 + 2 * α) / (α + 1))) =
      rhs_in ^ (1 + 2 * α) := by
    dsimp [rhs_in]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul (by positivity)]
    congr 2 <;> ring_nf
  have hpoly_eq : polyComparisonConst α =
      (((α - 1) / α) * c₃₂ ^ 2 / (32 * (1 + 2 * α))) * rhs_in ^ (1 + 2 * α) := by
    rw [polyComparisonConst_apply, ← hrhs_pow]
    have h1 : ((2 : ℝ) ^ ((1 + 2 * α) * (2 + α * (1 + α))))⁻¹ =
        (2 : ℝ) ^ (-(1 + 2 * α) * (2 + α * (1 + α))) := by
      rw [← Real.rpow_neg zero_le_two]; congr 1; ring
    have h2 : ((1 + (2 : ℝ) ^ (4 + 3 * α) * c₆₄) ^ ((1 + 2 * α) / (α + 1)))⁻¹ =
        (1 + (2 : ℝ) ^ (4 + 3 * α) * c₆₄) ^ (-((1 + 2 * α) / (α + 1))) :=
      (Real.rpow_neg (by positivity) _).symm
    change (((α - 1) / α) * c₃₂ ^ 2) /
        (32 * (2 : ℝ) ^ ((1 + 2 * α) * (2 + α * (1 + α))) * (1 + 2 * α) *
          (1 + (2 : ℝ) ^ (4 + 3 * α) * c₆₄) ^ ((1 + 2 * α) / (α + 1))) = _
    rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv, h1, h2,
      div_eq_mul_inv (((α - 1) / α) * c₃₂ ^ 2) (32 * (1 + 2 * α)), mul_inv]
    ring
  have h_in_lb : (11 / 13 : ℝ) * (11 / 12) * (5 / 6) * (1 / 6630 : ℝ) ^ (1 / 2 : ℝ) *
      (2 : ℝ) ^ (4 + α + α ^ 2) ≤ (11 / 13 : ℝ) * (lhs_in / rhs_in) := by
    have hB_pow : B ^ (-1 / (α + 1)) =
        (2 : ℝ) ^ (-(1 + α + α⁻¹) / (α + 1)) * (5 / 6 : ℝ) * (c₁₆ / 6) ^ (1 / (α + 1)) := by
      have hB_eq : B = (2 : ℝ) ^ (1 + α + α⁻¹) * ((6 / 5 : ℝ) ^ (α + 1) * (6 * c₁₆⁻¹)) := by
        dsimp [B]; ring
      have hc_pow_eq : (6 * c₁₆⁻¹) ^ (-1 / (α + 1)) = (c₁₆ / 6) ^ (1 / (α + 1)) := by
        rw [show -1 / (α + 1) = -(1 / (α + 1)) by ring, Real.rpow_neg (by positivity),
          ← Real.inv_rpow (by positivity)]
        congr 1; field_simp
      rw [hB_eq, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6 / 5),
        show (α + 1) * (-1 / (α + 1)) = -1 by field_simp, Real.rpow_neg_one,
        show ((6 / 5 : ℝ))⁻¹ = 5 / 6 by norm_num, hc_pow_eq,
        show (1 + α + α⁻¹) * (-1 / (α + 1)) = -(1 + α + α⁻¹) / (α + 1) by ring]
      ring
    have hrhs_ub : (1 + (2 : ℝ) ^ (4 + 3 * α) * c₆₄) ^ (1 / (α + 1)) ≥
        (2 : ℝ) ^ ((4 + 3 * α) / (α + 1)) * c₆₄ ^ (1 / (α + 1)) := by
      have h1 : (2 : ℝ) ^ (4 + 3 * α) * c₆₄ ≤ 1 + (2 : ℝ) ^ (4 + 3 * α) * c₆₄ := by linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (one_div_pos.mpr hα1).le
      have hmul : ((2 : ℝ) ^ (4 + 3 * α) * c₆₄) ^ (1 / (α + 1)) =
          (2 : ℝ) ^ ((4 + 3 * α) / (α + 1)) * c₆₄ ^ (1 / (α + 1)) := by
        rw [Real.mul_rpow (by positivity) hc64_pos.le, ← Real.rpow_mul zero_le_two, mul_one_div]
      exact hmul.symm.trans_le h2
    have hdiv_ge : lhs_in / rhs_in ≥
        (11 / 12 : ℝ) * (5 / 6) * (c₁₆ * c₆₄ / 6) ^ (1 / (α + 1)) *
          (2 : ℝ) ^ (2 + α * (1 + α) + (3 + 2 * α - α⁻¹) / (α + 1)) := by
      have hid_rhs : (rhs_in)⁻¹ =
          (2 : ℝ) ^ (2 + α * (1 + α)) * (1 + (2 : ℝ) ^ (4 + 3 * α) * c₆₄) ^ (1 / (α + 1)) := by
        dsimp [rhs_in]
        rw [mul_inv, ← Real.rpow_neg zero_le_two, neg_neg,
          ← Real.rpow_neg (by positivity), show -(-1 / (α + 1)) = 1 / (α + 1) by ring]
      have hid_2 : (2 : ℝ) ^ (-(1 + α + α⁻¹) / (α + 1)) * (2 : ℝ) ^ (2 + α * (1 + α)) *
          (2 : ℝ) ^ ((4 + 3 * α) / (α + 1)) =
          (2 : ℝ) ^ (2 + α * (1 + α) + (3 + 2 * α - α⁻¹) / (α + 1)) := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
        congr 1; field_simp; ring
      have hid_c : (c₁₆ / 6) ^ (1 / (α + 1)) * c₆₄ ^ (1 / (α + 1)) =
          (c₁₆ * c₆₄ / 6) ^ (1 / (α + 1)) := by
        rw [← Real.mul_rpow (by positivity) hc64_pos.le]; congr 1; ring
      rw [div_eq_mul_inv, hid_rhs]
      calc (11 / 12 : ℝ) * B ^ (-1 / (α + 1)) *
            ((2 : ℝ) ^ (2 + α * (1 + α)) * (1 + (2 : ℝ) ^ (4 + 3 * α) * c₆₄) ^ (1 / (α + 1)))
          ≥ (11 / 12 : ℝ) * B ^ (-1 / (α + 1)) *
            ((2 : ℝ) ^ (2 + α * (1 + α)) *
              ((2 : ℝ) ^ ((4 + 3 * α) / (α + 1)) * c₆₄ ^ (1 / (α + 1)))) := by gcongr
        _ = (11 / 12 : ℝ) * (5 / 6) * ((c₁₆ / 6) ^ (1 / (α + 1)) * c₆₄ ^ (1 / (α + 1))) *
            ((2 : ℝ) ^ (-(1 + α + α⁻¹) / (α + 1)) * (2 : ℝ) ^ (2 + α * (1 + α)) *
              (2 : ℝ) ^ ((4 + 3 * α) / (α + 1))) := by rw [hB_pow]; ring
        _ = _ := by rw [hid_c, hid_2]
    have hc_pow : (1 / 6630 : ℝ) ^ (1 / 2 : ℝ) ≤ (c₁₆ * c₆₄ / 6) ^ (1 / (α + 1)) := by
      have hc_le1 : c₁₆ * c₆₄ / 6 ≤ 1 := by
        have h1 : c₁₆ ≤ 1 := by linarith [Real.exp_pos (-(1 / 16 : ℝ))]
        have h2 : c₆₄ ≤ 1 := by linarith [Real.exp_pos (-(1 / 64 : ℝ))]
        nlinarith
      have hexp_le : 1 / (α + 1) ≤ (1 / 2 : ℝ) := by
        rw [div_le_div_iff₀ hα1 (by norm_num)]; linarith
      have h1 : (1 / 6630 : ℝ) ≤ c₁₆ * c₆₄ / 6 := by nlinarith
      calc (1 / 6630 : ℝ) ^ (1 / 2 : ℝ) ≤ (c₁₆ * c₆₄ / 6) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
        _ ≤ (c₁₆ * c₆₄ / 6) ^ (1 / (α + 1)) :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) hc_le1 hexp_le
    have h2_pow : (2 : ℝ) ^ (4 + α + α ^ 2) ≤
        (2 : ℝ) ^ (2 + α * (1 + α) + (3 + 2 * α - α⁻¹) / (α + 1)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hfrac : 2 ≤ (3 + 2 * α - α⁻¹) / (α + 1) := by
        rw [le_div_iff₀ hα1]
        have hinv1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα.le
        linarith
      linarith [show 2 + α * (1 + α) = 2 + α + α ^ 2 by ring]
    calc (11 / 13 : ℝ) * (11 / 12) * (5 / 6) * (1 / 6630 : ℝ) ^ (1 / 2 : ℝ) *
          (2 : ℝ) ^ (4 + α + α ^ 2)
        = (11 / 13 : ℝ) * ((11 / 12 : ℝ) * (5 / 6) * ((1 / 6630 : ℝ) ^ (1 / 2 : ℝ) *
            (2 : ℝ) ^ (4 + α + α ^ 2))) := by ring
      _ ≤ (11 / 13 : ℝ) * ((11 / 12 : ℝ) * (5 / 6) * ((c₁₆ * c₆₄ / 6) ^ (1 / (α + 1)) *
            (2 : ℝ) ^ (2 + α * (1 + α) + (3 + 2 * α - α⁻¹) / (α + 1)))) := by gcongr
      _ = (11 / 13 : ℝ) * ((11 / 12 : ℝ) * (5 / 6) * (c₁₆ * c₆₄ / 6) ^ (1 / (α + 1)) *
            (2 : ℝ) ^ (2 + α * (1 + α) + (3 + 2 * α - α⁻¹) / (α + 1))) := by ring
      _ ≤ (11 / 13 : ℝ) * (lhs_in / rhs_in) := by gcongr
  have h512 : (512 / 27 : ℝ) ≤ (3 / 2 : ℝ) * (c₈ / c₃₂) ^ 2 := by
    have hfrac : (32 / 9 : ℝ) ≤ c₈ / c₃₂ := by
      rw [div_le_div_iff₀ (by norm_num) hc32_pos]; nlinarith
    have hsq := pow_le_pow_left₀ (by norm_num) hfrac 2
    nlinarith
  have hmain_pow : 1 ≤ (3 / 2 : ℝ) * (c₈ / c₃₂) ^ 2 * ((11 / 13 : ℝ) * (lhs_in / rhs_in)) ^
      (1 + 2 * α) := by
    have hv_pow : ((11 / 13 : ℝ) * (11 / 12) * (5 / 6) * (1 / 6630 : ℝ) ^ (1 / 2 : ℝ) *
        (2 : ℝ) ^ (4 + α + α ^ 2)) ^ (1 + 2 * α) ≤
        ((11 / 13 : ℝ) * (lhs_in / rhs_in)) ^ (1 + 2 * α) :=
      Real.rpow_le_rpow (by positivity) h_in_lb (by positivity)
    have h1 := poly_v_bound hα
    have h2 := mul_le_mul h512 hv_pow (by positivity) (by positivity)
    linarith
  have hrhs_fac := poly_rhs_fac_le hα
  have hden_pos : 0 < (13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1) := by positivity
  have h_final_ratio :
      (1 + ((α - 1) / α) * (13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) ≤
        (3 / 2 : ℝ) * (c₈ / c₃₂) ^ 2 * (lhs_in / rhs_in) ^ (1 + 2 * α) := by
    have h1113_pos : (0 : ℝ) < (11 / 13 : ℝ) ^ (1 + 2 * α) := by positivity
    have hmul : (11 / 13 : ℝ) ^ (1 + 2 * α) *
        (1 + ((α - 1) / α) * (13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) ≤
        (11 / 13 : ℝ) ^ (1 + 2 * α) *
          ((3 / 2 : ℝ) * (c₈ / c₃₂) ^ 2 * (lhs_in / rhs_in) ^ (1 + 2 * α)) := by
      calc _ ≤ 1 := hrhs_fac
        _ ≤ (3 / 2 : ℝ) * (c₈ / c₃₂) ^ 2 * ((11 / 13 : ℝ) * (lhs_in / rhs_in)) ^ (1 + 2 * α) :=
            hmain_pow
        _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    exact le_of_mul_le_mul_left hmul h1113_pos
  have hdiv_lhs : rhs_in ^ (1 + 2 * α) *
      (1 + ((α - 1) / α) * (13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) ≤
      (3 / 2 : ℝ) * (c₈ / c₃₂) ^ 2 * lhs_in ^ (1 + 2 * α) := by
    have h1 := mul_le_mul_of_nonneg_left h_final_ratio (by positivity : 0 ≤ rhs_in ^ (1 + 2 * α))
    have hid : rhs_in ^ (1 + 2 * α) *
        ((3 / 2 : ℝ) * (c₈ / c₃₂) ^ 2 * (lhs_in / rhs_in) ^ (1 + 2 * α)) =
        (3 / 2 : ℝ) * (c₈ / c₃₂) ^ 2 * lhs_in ^ (1 + 2 * α) := by
      rw [Real.div_rpow hlhs_pos.le hrhs_pos.le]; field_simp
    exact h1.trans_eq hid
  rw [hpoly_eq, le_div_iff₀ hden_pos]
  have h_id_lhs : (((α - 1) / α) * c₃₂ ^ 2 / (32 * (1 + 2 * α))) * rhs_in ^ (1 + 2 * α) *
      ((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1)) =
      (c₃₂ ^ 2 / (32 * (1 + 2 * α))) *
        (rhs_in ^ (1 + 2 * α) *
          (1 + ((α - 1) / α) * (13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α))) := by
    field_simp; ring
  have h_id_rhs : (3 / 64 : ℝ) * c₈ ^ 2 * (lhs_in ^ (1 + 2 * α) / (1 + 2 * α)) =
      (c₃₂ ^ 2 / (32 * (1 + 2 * α))) * ((3 / 2 : ℝ) * (c₈ / c₃₂) ^ 2 * lhs_in ^ (1 + 2 * α)) := by
    field_simp; ring
  rw [h_id_lhs,
    show (3 / 64 : ℝ) * c₈ ^ 2 * ((11 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) *
        (2 * fastPolyTightK α) ^ (-(2 + α⁻¹)) =
      (3 / 64 : ℝ) * c₈ ^ 2 * (lhs_in ^ (1 + 2 * α) / (1 + 2 * α)) by
        rw [← hlhs_pow]; ring,
    h_id_rhs]
  exact mul_le_mul_of_nonneg_left hdiv_lhs (by positivity)

/-- Finite-sample lower bound on the relative sub-optimality of fixed-stepsize gradient descent
versus uniform-grid ridge regression under fast power-law eigenvalue decay
$s_i = i^{-\alpha}$ for all $\alpha > 1$ (`thm:mainGDvsRidge_Upper:poly`). -/
theorem relSuboptimality_poly_decay_lower
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {lamMin α eps δ η : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hlamMin0 : 0 < lamMin) (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hα : 1 < α)
    (hrank : M.optLam ^ (-α⁻¹) ≤ M.sampleCov.rank)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hj : j ≤ k - 2) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hopt_eq : M.optLam = lamMin + ((j : ℝ) + eps) * δ)
    (hlam : M.optLam < (2 : ℝ) ^ (-(1 + 2 * α)) *
      (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1)))
    (hk_ge : (1 / lamMin) * max (64 * Real.log (1 + 1 / M.optLam))
        (((17 * (2 : ℝ) ^ α) / M.optLam ^ (1 - α⁻¹)) *
          ((α + 1) / (α - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ≤ (k : ℝ))
    (hψ : M.ψ = 1) :
    (polyComparisonConst α / min (1 - eps) eps ^ 2) * (M.optLam * k / (1 - lamMin)) ^ 2 ≤
      M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α + 1 := by linarith
  have hαm : 0 < α - 1 := sub_pos.mpr hα
  have hlam0 := M.optLam_pos
  have hc64 := c64_pos
  have hlam_fourth : M.optLam < 1 / 4 := by
    have h2pow : (2 : ℝ) ^ (-(1 + 2 * α)) ≤ 1 / 8 := by
      rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℝ)) by
        rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg zero_le_two,
          Real.rpow_natCast]; norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hbr_gt1 : 1 < 1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ :=
      lt_add_of_pos_right 1 (by positivity)
    have hbr_le1 : (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^
        (-α / (α + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbr_gt1.le
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα0.le) hα1.le)
    have hprod : (2 : ℝ) ^ (-(1 + 2 * α)) *
        (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1)) ≤
        (1 / 8 : ℝ) * 1 := mul_le_mul h2pow hbr_le1 (by positivity) (by norm_num)
    linarith
  have hk_64 : (1 / lamMin) * (64 * Real.log (1 + 1 / M.optLam)) ≤ (k : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hk_ge
  obtain ⟨hlamMin_lt1, hδ_pos, hlamMin_le, hopt_le1, hk64, hδ_le, hk_ratio⟩ :=
    grid_params_of_optLam_lt_fourth hk hlamMin0 hlam0 hlam_fourth hδ_def hj heps0 heps1 hopt_eq
      hk_64
  by_cases heps_edge : eps = 0 ∨ eps = 1
  · have hmin0 : min (1 - eps) eps = 0 := by rcases heps_edge with rfl | rfl <;> norm_num
    rw [hmin0, zero_pow two_ne_zero, div_zero, zero_mul]
    exact relSuboptimality_nonneg_of_grids M (gdGrid_nonempty η (by omega))
      (uniformRidgeGrid_nonempty lamMin (by omega))
  · have heps0_lt : 0 < eps := lt_of_le_of_ne heps0 fun h => heps_edge (Or.inl h.symm)
    have heps1_lt : eps < 1 := lt_of_le_of_ne heps1 fun h => heps_edge (Or.inr h)
    have hmin_pos : 0 < min (1 - eps) eps ^ 2 :=
      sq_pos_of_pos (lt_min (sub_pos.mpr heps1_lt) heps0_lt)
    have hk_pos : (0 : ℝ) < k := by positivity
    have hη0 : 0 < η := by rw [hη_def]; exact inv_pos.mpr (mul_pos hk_pos hlamMin0)
    have hη_poly : η ≤ (M.optLam ^ (1 - α⁻¹) / (17 * 2 ^ α)) * ((α - 1) / (α + 1)) *
        (1 - Real.exp (-(1 / 64 : ℝ))) := by
      have hk_p : (1 / lamMin) * (((17 * (2 : ℝ) ^ α) / M.optLam ^ (1 - α⁻¹)) *
          ((α + 1) / (α - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ≤ (k : ℝ) :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hk_ge
      have hk_mul : (((17 * (2 : ℝ) ^ α) / M.optLam ^ (1 - α⁻¹)) * ((α + 1) / (α - 1)) *
          (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ≤ (k : ℝ) * lamMin := by
        rw [← div_le_iff₀ hlamMin0]; exact hk_p.trans_eq' (by ring)
      have hinv := inv_anti₀ (by positivity) hk_mul
      rw [hη_def]
      refine hinv.trans_eq ?_
      have h2ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two α).ne'
      have hcne : 1 - Real.exp (-(1 / 64 : ℝ)) ≠ 0 := hc64.ne'
      have hlamne : M.optLam ^ (1 - α⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hlam0 _).ne'
      have hαp : α + 1 ≠ 0 := hα1.ne'; have hαn : α - 1 ≠ 0 := hαm.ne'
      field_simp
    obtain ⟨h2lam_lt_u, h2u_half, hden_pos, hA_le, huMin_le, h12_gt⟩ :=
      fast_poly_uMinWith_tight_bound M hα hrank hlam heig hη0 hη_poly
    set u := fastPolyTightK α * M.optLam
    set uMin := fastDecayUMinWith (1 / 16) M η
    have hK_pos : 0 < fastPolyTightK α := fastPolyTightK_pos α
    have hu_pos : 0 < u := mul_pos hK_pos hlam0
    have hu_eq : 2 * u = 2 * fastPolyTightK α * M.optLam := by dsimp [u]; ring
    have hL12 : 12 < M.optLam ^ (-α⁻¹) := by
      have hpow := Real.rpow_lt_rpow_of_neg hlam0 (by linarith : M.optLam < 2 * u)
        (neg_lt_zero.mpr (inv_pos.mpr hα0))
      rw [← hu_eq] at h12_gt
      exact h12_gt.trans hpow
    have hr_pos : 0 < M.sampleCov.rank := Nat.cast_pos.mp (by linarith : (0 : ℝ) < M.sampleCov.rank)
    have hs1_eq : M.eigenvalues ⟨0, NeZero.pos d⟩ = 1 := by
      change M.posEigenvalues ⟨0, hr_pos⟩ = 1; rw [heig ⟨0, hr_pos⟩]; simp
    have hη1 : η ≤ (64 * M.eigenvalues ⟨0, NeZero.pos d⟩ *
        Real.log (1 + M.eigenvalues ⟨0, NeZero.pos d⟩ / M.optLam))⁻¹ := by
      rw [hs1_eq]
      have hk1 : 64 * 1 * Real.log (1 + 1 / M.optLam) ≤ (k : ℝ) * lamMin := by
        rw [mul_one, ← div_le_iff₀ hlamMin0]; exact hk_64.trans_eq' (by ring)
      have hlog0 : 0 < Real.log (1 + 1 / M.optLam) :=
        Real.log_pos (by have : 0 < 1 / M.optLam := one_div_pos.mpr hlam0; linarith)
      rw [hη_def]; exact inv_anti₀ (by positivity) hk1
    have hηs1_lt : η * 1 < 1 := eta_s1_lt_inv_of_hη₁ hlam0 hη0 (by linarith) (hs1_eq ▸ hη1)
    have ht_ge : (η * M.optLam)⁻¹ ≤ (k : ℝ) := by
      rw [hη_def, mul_inv, inv_inv, ← div_eq_mul_inv]
      calc (k : ℝ) * lamMin / M.optLam ≤ (k : ℝ) * M.optLam / M.optLam := by gcongr
        _ = k := mul_div_cancel_right₀ _ hlam0.ne'
    have hfeas : ∃ w : ℝ, 2 * M.optLam < w ∧ w ≤ M.eigenvalues ⟨0, NeZero.pos d⟩ ∧
        0 < fastDecayDenom M w ∧ fastDecayA M w η ≤ 1 - Real.exp (-(1 / 16 : ℝ)) :=
      ⟨u, h2lam_lt_u, hs1_eq ▸ by linarith, hden_pos, hA_le⟩
    have huMin_half : uMin < M.eigenvalues ⟨0, NeZero.pos d⟩ / 2 := by
      rw [hs1_eq]; exact lt_of_le_of_lt huMin_le (by linarith)
    have hgd_raw := gd_fast_decay_lower_with (c := 1 / 16) (by norm_num) (by norm_num)
      M hη0 hη1 ht_ge hfeas huMin_half
    rw [hs1_eq, hψ, mul_one, show (-2 * (1 / 16 : ℝ)) = -(1 / 8 : ℝ) by norm_num] at hgd_raw
    set A : Set ℝ := Set.Ioc (2 * uMin) 1
    have hzeroA : A.indicator (gdErrorFun M.optLam η) 0 = 0 :=
      Set.indicator_of_notMem (Set.notMem_Ioc_of_le (by
        have : 2 * M.optLam < uMin :=
          (fastDecayUMinWith_mem M η ⟨u, h2lam_lt_u, hden_pos, hA_le⟩).1
        linarith)) _
    have hind : ∫ s in A, gdErrorFun M.optLam η s ∂(M.spectralMeasure : Measure ℝ) =
        (d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank,
          A.indicator (gdErrorFun M.optLam η) (M.posEigenvalues i) := by
      rw [← integral_indicator measurableSet_Ioc]
      exact M.integral_spectralMeasure_of_zero_eq_zero hzeroA
    have hsum_gd_s1 :
        M.optLam * ∑ i : Fin M.sampleCov.rank,
            (if 2 * u < ((i : ℕ) + 1 : ℝ) ^ (-α)
              then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) ≤
          ∑ i : Fin M.sampleCov.rank,
            A.indicator (gdErrorFun M.optLam η) (M.posEigenvalues i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [heig i]
      by_cases hgt : 2 * u < ((i : ℕ) + 1 : ℝ) ^ (-α)
      · rw [ite_eq_left hgt]
        have hle1 : ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_cast; omega) (neg_nonpos.mpr hα0.le)
        have hmem : ((i : ℕ) + 1 : ℝ) ^ (-α) ∈ A :=
          ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left huMin_le zero_le_two) hgt, hle1⟩
        rw [Set.indicator_of_mem hmem, gdErrorFun_of_gt (by linarith)]
        rw [div_eq_mul_inv, ← inv_pow]
      · rw [ite_eq_right hgt, mul_zero]
        by_cases hmem : ((i : ℕ) + 1 : ℝ) ^ (-α) ∈ A
        · rw [Set.indicator_of_mem hmem]
          exact gdErrorFun_nonneg_of_pos hlam0 hη0.le (by positivity)
        · rw [Set.indicator_of_notMem hmem]
    have hnum_sum := fast_poly_num_sum_ge M.sampleCov.rank hα hlam0 (by linarith)
      (by linarith) h12_gt hrank
    rw [← hu_eq] at hnum_sum
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hgd_lb :
        (1 / 4 : ℝ) * (1 - Real.exp (-(1 / 8 : ℝ))) ^ 2 * (M.optLam ^ 2 / d) *
            (((11 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) * (2 * u) ^ (-(2 + α⁻¹))) ≤
          M.classExcessRisk (gdGrid η k) := by
      calc _ ≤ (1 / 4 : ℝ) * (1 - Real.exp (-(1 / 8 : ℝ))) ^ 2 * (M.optLam ^ 2 / d) *
              ∑ i : Fin M.sampleCov.rank,
                (if 2 * u < ((i : ℕ) + 1 : ℝ) ^ (-α)
                  then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) := by gcongr
        _ = (1 / 4 : ℝ) * (1 - Real.exp (-(1 / 8 : ℝ))) ^ 2 * M.optLam *
              ((d : ℝ)⁻¹ * (M.optLam * ∑ i : Fin M.sampleCov.rank,
                (if 2 * u < ((i : ℕ) + 1 : ℝ) ^ (-α)
                  then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0))) := by ring
        _ ≤ (1 / 4 : ℝ) * (1 - Real.exp (-(1 / 8 : ℝ))) ^ 2 * M.optLam *
              ((d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank,
                A.indicator (gdErrorFun M.optLam η) (M.posEigenvalues i)) := by gcongr
        _ ≤ M.classExcessRisk (gdGrid η k) := by rwa [hind] at hgd_raw
    have hridge_ub :
        M.classExcessRisk (uniformRidgeGrid lamMin k) ≤
          4 * min (1 - eps) eps ^ 2 * (δ ^ 2 / d) * M.optLam⁻¹ *
            (((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1)) *
              M.optLam ^ (-(1 + α⁻¹))) := by
      have hrb := (ridge_fine_discretization_bounds M hk hδ_def hlamMin0.le hlamMin_le hopt_le1
        hδ_pos hδ_le hj heps0_lt.le heps1_lt.le hopt_eq hψ).2
      rw [mul_assoc (4 * min (1 - eps) eps ^ 2), ridgeErrorFun_spectral_eq] at hrb
      simp_rw [heig] at hrb
      have hsums := fast_poly_ridge_upper_sums M.sampleCov.rank hα hlam0 hL12
      have h3m : M.optLam ^ (-3 : ℝ) = M.optLam⁻¹ * M.optLam ^ (-2 : ℝ) := by
        rw [← Real.rpow_neg_one M.optLam, ← Real.rpow_add hlam0]; norm_num
      have hcomb :
          (∑ i : Fin M.sampleCov.rank,
              if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-α)
                then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) +
            M.optLam ^ (-3 : ℝ) * ∑ i : Fin M.sampleCov.rank,
              (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam
                then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) ≤
            M.optLam⁻¹ * (((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1)) *
              M.optLam ^ (-(1 + α⁻¹))) := by
        have hdiv := mul_le_mul_of_nonneg_left hsums (inv_nonneg.mpr hlam0.le)
        refine hdiv.trans_eq' ?_
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hlam0.ne', one_mul, ← mul_assoc, ← h3m]
      calc M.classExcessRisk (uniformRidgeGrid lamMin k)
          ≤ 4 * min (1 - eps) eps ^ 2 * ((δ ^ 2 / d) *
              ((∑ i : Fin M.sampleCov.rank,
                  if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-α)
                    then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) +
                M.optLam ^ (-3 : ℝ) * ∑ i : Fin M.sampleCov.rank,
                  (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam
                    then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0))) := hrb
        _ ≤ 4 * min (1 - eps) eps ^ 2 * ((δ ^ 2 / d) *
              (M.optLam⁻¹ * (((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1)) *
                M.optLam ^ (-(1 + α⁻¹))))) := by gcongr
        _ = _ := by ring
    have hridge_pos : 0 < M.classExcessRisk (uniformRidgeGrid lamMin k) := by
      have hrb := (ridge_fine_discretization_bounds M hk hδ_def hlamMin0.le hlamMin_le hopt_le1
        hδ_pos hδ_le hj heps0_lt.le heps1_lt.le hopt_eq hψ).1
      rw [mul_assoc ((1 / 32 : ℝ) * min (1 - eps) eps ^ 2), ridgeErrorFun_spectral_eq] at hrb
      let i0 : Fin M.sampleCov.rank := ⟨0, hr_pos⟩
      have hsi0 : M.posEigenvalues i0 = 1 := by rw [heig i0]; simp [i0]
      have hterm0 : 0 < if M.optLam < M.posEigenvalues i0
          then (M.posEigenvalues i0)⁻¹ ^ 2 else 0 := by
        rw [hsi0, ite_eq_left (by linarith)]; norm_num
      have hsingle : (if M.optLam < M.posEigenvalues i0
            then (M.posEigenvalues i0)⁻¹ ^ 2 else 0) ≤
          ∑ i : Fin M.sampleCov.rank,
            if M.optLam < M.posEigenvalues i then (M.posEigenvalues i)⁻¹ ^ 2 else 0 :=
        Finset.single_le_sum
          (f := fun i : Fin M.sampleCov.rank =>
            if M.optLam < M.posEigenvalues i then (M.posEigenvalues i)⁻¹ ^ 2 else 0)
          (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ i0)
      have hsum_pos : 0 < ∑ i : Fin M.sampleCov.rank,
          (if M.optLam < M.posEigenvalues i then (M.posEigenvalues i)⁻¹ ^ 2 else 0) +
          M.optLam ^ (-3 : ℝ) * ∑ i : Fin M.sampleCov.rank,
            (if M.posEigenvalues i ≤ M.optLam then M.posEigenvalues i else 0) :=
        add_pos_of_pos_of_nonneg (hterm0.trans_le hsingle)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => by
            split_ifs; exacts [(M.posEigenvalues_pos m).le, le_rfl]))
      have hlow : 0 < (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 *
          ((δ ^ 2 / d) * (∑ i : Fin M.sampleCov.rank,
            (if M.optLam < M.posEigenvalues i then (M.posEigenvalues i)⁻¹ ^ 2 else 0) +
            M.optLam ^ (-3 : ℝ) * ∑ i : Fin M.sampleCov.rank,
              (if M.posEigenvalues i ≤ M.optLam then M.posEigenvalues i else 0))) := by
        positivity
      exact hlow.trans_le hrb
    have hgd_lb_nn :
        0 ≤ (1 / 4 : ℝ) * (1 - Real.exp (-(1 / 8 : ℝ))) ^ 2 * (M.optLam ^ 2 / d) *
          (((11 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) * (2 * u) ^ (-(2 + α⁻¹))) :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
          (div_nonneg (sq_nonneg _) hd_pos.le))
        (mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg zero_le_two hu_pos.le) _))
    have hdiv := div_le_div₀ (hgd_lb_nn.trans hgd_lb) hgd_lb hridge_pos hridge_ub
    have hu_split : (2 * u) ^ (-(2 + α⁻¹)) =
        (2 * fastPolyTightK α) ^ (-(2 + α⁻¹)) * M.optLam ^ (-(2 + α⁻¹)) := by
      rw [show 2 * u = (2 * fastPolyTightK α) * M.optLam by dsimp [u]; ring,
        Real.mul_rpow (by positivity) hlam0.le]
    have hlam_ratio : M.optLam ^ 2 * M.optLam ^ (-(2 + α⁻¹)) /
        (M.optLam⁻¹ * M.optLam ^ (-(1 + α⁻¹))) = M.optLam ^ 2 := by
      have hl1 : M.optLam ^ 2 * M.optLam ^ (-(2 + α⁻¹)) = M.optLam ^ (-α⁻¹) := by
        rw [← Real.rpow_natCast M.optLam 2, ← Real.rpow_add hlam0]; congr 1; ring
      have hl2 : M.optLam⁻¹ * M.optLam ^ (-(1 + α⁻¹)) = M.optLam ^ (-(2 + α⁻¹)) := by
        rw [← Real.rpow_neg_one M.optLam, ← Real.rpow_add hlam0]; congr 1; ring
      rw [hl1, hl2, ← Real.rpow_sub hlam0,
        show -α⁻¹ - -(2 + α⁻¹) = (2 : ℕ) by ring, Real.rpow_natCast]
    have h1mlam_ne : 1 - lamMin ≠ 0 := (sub_pos.mpr hlamMin_lt1).ne'
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hid_div :
        ((1 / 4 : ℝ) * (1 - Real.exp (-(1 / 8 : ℝ))) ^ 2 * (M.optLam ^ 2 / d) *
            (((11 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) * (2 * u) ^ (-(2 + α⁻¹)))) /
          (4 * min (1 - eps) eps ^ 2 * (δ ^ 2 / d) * M.optLam⁻¹ *
            (((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1)) *
              M.optLam ^ (-(1 + α⁻¹)))) =
          (((((1 / 16 : ℝ) * (1 - Real.exp (-(1 / 8 : ℝ))) ^ 2 *
                ((11 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) *
                (2 * fastPolyTightK α) ^ (-(2 + α⁻¹))) /
              ((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1))) *
            (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2)) / min (1 - eps) eps ^ 2) *
            (M.optLam * k / (1 - lamMin)) ^ 2 := by
      rw [hu_split, hδ_def]
      have hlam_inv_ne : M.optLam⁻¹ * M.optLam ^ (-(1 + α⁻¹)) ≠ 0 := by positivity
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hden_ne : (13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1) ≠ 0 := by
        positivity
      calc ((1 / 4 : ℝ) * (1 - Real.exp (-(1 / 8 : ℝ))) ^ 2 * (M.optLam ^ 2 / d) *
              (((11 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) *
                ((2 * fastPolyTightK α) ^ (-(2 + α⁻¹)) * M.optLam ^ (-(2 + α⁻¹))))) /
            (4 * min (1 - eps) eps ^ 2 * (((1 - lamMin) / ((k : ℝ) - 1)) ^ 2 / d) *
              M.optLam⁻¹ * (((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1)) *
                M.optLam ^ (-(1 + α⁻¹))))
          = (((((1 / 16 : ℝ) * (1 - Real.exp (-(1 / 8 : ℝ))) ^ 2 *
                ((11 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) *
                (2 * fastPolyTightK α) ^ (-(2 + α⁻¹))) /
              ((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1))) *
              (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2)) / min (1 - eps) eps ^ 2) *
              (M.optLam ^ 2 * M.optLam ^ (-(2 + α⁻¹)) /
                (M.optLam⁻¹ * M.optLam ^ (-(1 + α⁻¹)))) *
              ((k : ℝ) ^ 2 / (1 - lamMin) ^ 2) := by
                field_simp; ring
        _ = _ := by rw [hlam_ratio, div_pow, mul_pow]; field_simp
    have hcomp := polyComparisonConst_le_exact hα
    have hcoeff_le :
        polyComparisonConst α ≤
          (((1 / 16 : ℝ) * (1 - Real.exp (-(1 / 8 : ℝ))) ^ 2 *
              ((11 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) *
              (2 * fastPolyTightK α) ^ (-(2 + α⁻¹))) /
            ((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1))) *
            (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) := by
      refine hcomp.trans ?_
      have hid34 : ((3 / 64 : ℝ) * (1 - Real.exp (-(1 / 8 : ℝ))) ^ 2 *
            ((11 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) *
            (2 * fastPolyTightK α) ^ (-(2 + α⁻¹))) /
          ((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1)) =
          (((1 / 16 : ℝ) * (1 - Real.exp (-(1 / 8 : ℝ))) ^ 2 *
              ((11 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) *
              (2 * fastPolyTightK α) ^ (-(2 + α⁻¹))) /
            ((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1))) * (3 / 4 : ℝ) := by
        ring
      rw [hid34]
      exact mul_le_mul_of_nonneg_left hk_ratio (by positivity)
    calc (polyComparisonConst α / min (1 - eps) eps ^ 2) * (M.optLam * k / (1 - lamMin)) ^ 2
        ≤ (((((1 / 16 : ℝ) * (1 - Real.exp (-(1 / 8 : ℝ))) ^ 2 *
                ((11 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) *
                (2 * fastPolyTightK α) ^ (-(2 + α⁻¹))) /
              ((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1))) *
              (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2)) / min (1 - eps) eps ^ 2) *
            (M.optLam * k / (1 - lamMin)) ^ 2 := by gcongr
      _ = ((1 / 4 : ℝ) * (1 - Real.exp (-(1 / 8 : ℝ))) ^ 2 * (M.optLam ^ 2 / d) *
              (((11 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α)) * (2 * u) ^ (-(2 + α⁻¹)))) /
            (4 * min (1 - eps) eps ^ 2 * (δ ^ 2 / d) * M.optLam⁻¹ *
              (((13 / 12 : ℝ) ^ (1 + 2 * α) / (1 + 2 * α) + α / (α - 1)) *
                M.optLam ^ (-(1 + α⁻¹)))) := hid_div.symm
      _ ≤ M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) := by
          rw [LinearRegressionModel.relSuboptimality_apply]; exact hdiv

end PolynomialComparison

end Papers.arxiv_2108_11872
