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
public import Papers.arxiv_2108_11872.FastDecayExpSpectrum
public import Papers.arxiv_2108_11872.FastDecayPolySpectrum
public import Papers.arxiv_2108_11872.IndividualGD
public import Papers.arxiv_2108_11872.IndividualRidge
public import Papers.arxiv_2108_11872.Setup

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Relative Sub-optimality Lower Bounds for Fast Eigenvalue Decay

Formalization of the lower bounds comparing fixed-stepsize gradient descent against uniform-grid
ridge regression when empirical covariance eigenvalues decay exponentially ($s_i = e^{-\rho (i-1)}$,
$\rho > 0$) or with a fast power law ($s_i = i^{-\alpha}$, $\alpha > 1$).

## Main declarations

- `Papers.arxiv_2108_11872.expComparisonConst`,
  `Papers.arxiv_2108_11872.polyComparisonConst`: explicit prefactors $C_{\rho}$ and
  $C_{\alpha}$ matching Theorems `thm:mainGDvsRidge_Upper:exp` and
  `thm:mainGDvsRidge_Upper:poly`.
- `Papers.arxiv_2108_11872.relSuboptimality_exp_decay_lower`: finite-sample lower bound on
  $\mathcal{S}(\mathcal{C}^{\mathrm{GD}}(\eta, k), \mathcal{C}^{\mathrm{Ridge}}(\lambda_{\min}, k))$
  under exponential eigenvalue decay for all $\rho > 0$.

## Source correspondence

- Exponential-decay relative sub-optimality lower bound and comparison constants: Section 2.2
  (`thm:mainGDvsRidge_Upper:exp`, `thm:mainGDvsRidge_Upper:poly`) and Appendix B.8.

## Formalization Notes

- For `thm:mainGDvsRidge_Upper:exp`, the proof establishes the bound for all $\rho > 0$ directly
  by splitting on whether the minimizing iteration count $m$ is at least $t^{\star}(u_0)$ or
  strictly less than $t^{\star}(u_0)$ at $u_0 = (c_{\rho} / 2) \lambda_{\star}$, avoiding the
  $\rho \le 2$ breakdown in Proposition `prop:Expdecay`.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2108_11872

/-! ### Comparison Constants and Shared Discretization Helpers -/

section Constants

/-- Explicit prefactor $C_{\rho}$ in Theorem `thm:mainGDvsRidge_Upper:exp`:
$$C_{\rho} = \frac{(1 - e^{-1/64})^3}{512 e^2 (1 + e^{2\rho})(1 - e^{-1/64} + 2 e^{\rho})^2}.$$ -/
@[expose] def expComparisonConst (ρ : ℝ) : ℝ :=
  (1 - Real.exp (-(1 / 64 : ℝ))) ^ 3 /
    (512 * Real.exp 1 ^ 2 * (1 + Real.exp (2 * ρ)) *
      (1 - Real.exp (-(1 / 64 : ℝ)) + 2 * Real.exp ρ) ^ 2)

theorem expComparisonConst_def (ρ : ℝ) :
    expComparisonConst ρ =
      (1 - Real.exp (-(1 / 64 : ℝ))) ^ 3 /
        (512 * Real.exp 1 ^ 2 * (1 + Real.exp (2 * ρ)) *
          (1 - Real.exp (-(1 / 64 : ℝ)) + 2 * Real.exp ρ) ^ 2) := rfl

@[simp, grind =]
theorem expComparisonConst_apply (ρ : ℝ) :
    expComparisonConst ρ =
      (1 - Real.exp (-(1 / 64 : ℝ))) ^ 3 /
        (512 * Real.exp 1 ^ 2 * (1 + Real.exp (2 * ρ)) *
          (1 - Real.exp (-(1 / 64 : ℝ)) + 2 * Real.exp ρ) ^ 2) := rfl

/-- Positivity of `expComparisonConst ρ` for every `ρ : ℝ`. -/
theorem expComparisonConst_pos (ρ : ℝ) : 0 < expComparisonConst ρ := by
  rw [expComparisonConst_apply]; have hc := c64_pos; positivity

/-- Algebraic equivalence expressing `expComparisonConst ρ` in terms of `expDecayC ρ`. -/
theorem expComparisonConst_eq (ρ : ℝ) :
    expComparisonConst ρ =
      (1 - Real.exp (-(1 / 64 : ℝ))) /
        (128 * (1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2) := by
  have hc := c64_pos
  have hc_ne : 1 - Real.exp (-(1 / 64 : ℝ)) ≠ 0 := hc.ne'
  have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have h1p : 1 + Real.exp (2 * ρ) ≠ 0 := by positivity
  have hexp : expDecayC ρ =
      (2 * Real.exp 1 / (1 - Real.exp (-(1 / 64 : ℝ)))) *
        (1 - Real.exp (-(1 / 64 : ℝ)) + 2 * Real.exp ρ) := by
    rw [expDecayC_apply, Real.exp_add]; field_simp; ring
  have hden_ne : 1 - Real.exp (-(1 / 64 : ℝ)) + 2 * Real.exp ρ ≠ 0 := by positivity
  rw [expComparisonConst_apply, hexp]; field_simp; ring

/-- Explicit prefactor $C_{\alpha}$ in Theorem `thm:mainGDvsRidge_Upper:poly`:
$$C_{\alpha} = \frac{\frac{\alpha - 1}{\alpha} (1 - e^{-1/32})^2}{32 \cdot 2^{(1 + 2\alpha)
(2 + \alpha(1 + \alpha))} (1 + 2\alpha)(1 + 2^{4 + 3\alpha}
(1 - e^{-1/64}))^{\frac{1 + 2\alpha}{\alpha + 1}}}.$$ -/
@[expose] def polyComparisonConst (α : ℝ) : ℝ :=
  ((α - 1) / α) * (1 - Real.exp (-(1 / 32 : ℝ))) ^ 2 /
    (32 * (2 : ℝ) ^ ((1 + 2 * α) * (2 + α * (1 + α))) * (1 + 2 * α) *
      (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))) ^
        ((1 + 2 * α) / (α + 1)))

theorem polyComparisonConst_def (α : ℝ) :
    polyComparisonConst α =
      ((α - 1) / α) * (1 - Real.exp (-(1 / 32 : ℝ))) ^ 2 /
        (32 * (2 : ℝ) ^ ((1 + 2 * α) * (2 + α * (1 + α))) * (1 + 2 * α) *
          (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))) ^
            ((1 + 2 * α) / (α + 1))) := rfl

@[simp, grind =]
theorem polyComparisonConst_apply (α : ℝ) :
    polyComparisonConst α =
      ((α - 1) / α) * (1 - Real.exp (-(1 / 32 : ℝ))) ^ 2 /
        (32 * (2 : ℝ) ^ ((1 + 2 * α) * (2 + α * (1 + α))) * (1 + 2 * α) *
          (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))) ^
            ((1 + 2 * α) / (α + 1))) := rfl

/-- Positivity of `polyComparisonConst α` for every `α > 1`. -/
theorem polyComparisonConst_pos {α : ℝ} (hα : 1 < α) : 0 < polyComparisonConst α := by
  rw [polyComparisonConst_apply]
  have hc32 : 0 < 1 - Real.exp (-(1 / 32 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc64 := c64_pos
  have h1 : 0 < α - 1 := sub_pos.mpr hα
  positivity

end Constants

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
    (heps1 : eps ≤ 1) (hopt_eq : optLam = lamMin + ((j : ℝ) + eps) * δ)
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

end Helpers

/-! ### Exponential Eigenvalue Decay (`thm:mainGDvsRidge_Upper:exp`) -/

section ExponentialComparison

private lemma exp_decay_ridge_upper_sums (r : ℕ) {ρ optLam : ℝ}
    (hρ : 0 < ρ) (hlam0 : 0 < optLam) (hlam1 : optLam < 1) :
    optLam ^ 2 * (∑ i : Fin r,
        if optLam < Real.exp (-ρ * (i : ℝ)) then (Real.exp (-ρ * (i : ℝ)))⁻¹ ^ 2 else 0) +
      optLam⁻¹ * (∑ i : Fin r,
        if Real.exp (-ρ * (i : ℝ)) ≤ optLam then Real.exp (-ρ * (i : ℝ)) else 0) ≤
      (2 * Real.exp (2 * ρ) + Real.exp ρ) / (Real.exp (2 * ρ) - 1) := by
  have hexp_pos : 0 < Real.exp ρ := Real.exp_pos ρ
  have hexp_gt : 1 < Real.exp ρ := Real.one_lt_exp_iff.mpr hρ
  have hexp2_gt : 1 < Real.exp (2 * ρ) := Real.one_lt_exp_iff.mpr (by linarith)
  set N₁ : ℕ := Nat.ceil (ρ⁻¹ * Real.log (1 / optLam))
  have hlog_pos : 0 < ρ⁻¹ * Real.log (1 / optLam) :=
    mul_pos (inv_pos.mpr hρ) (Real.log_pos (one_lt_one_div hlam0 hlam1))
  have hsum_big : ∑ i : Fin r,
      (if optLam < Real.exp (-ρ * (i : ℝ)) then (Real.exp (-ρ * (i : ℝ)))⁻¹ ^ 2 else 0) ≤
      (Real.exp (2 * ρ) / optLam ^ 2) / (Real.exp (2 * ρ) - 1) := by
    have hterm : ∀ i : ℕ,
        (if optLam < Real.exp (-ρ * (i : ℝ)) then (Real.exp (-ρ * (i : ℝ)))⁻¹ ^ 2 else 0) ≤
          if i ∈ Finset.range N₁ then (Real.exp (2 * ρ)) ^ i else 0 := by
      intro i; split_ifs with hlt hmem
      · have hid : (Real.exp (-ρ * (i : ℝ)))⁻¹ ^ 2 = (Real.exp (2 * ρ)) ^ i := by
          rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1; push_cast; ring
        exact hid.le
      · exfalso; apply hmem; rw [Finset.mem_range]
        have h1 : ρ * (i : ℝ) < Real.log (1 / optLam) := by
          have hlog_lt := (Real.log_lt_iff_lt_exp hlam0).mpr hlt
          rw [one_div, Real.log_inv]; linarith
        exact Nat.lt_ceil.mpr
          ((mul_lt_mul_of_pos_left h1 (inv_pos.mpr hρ)).trans_eq' (by field_simp))
      · positivity
      · exact le_rfl
    have hsum1 : ∑ i : Fin r,
        (if optLam < Real.exp (-ρ * (i : ℝ)) then (Real.exp (-ρ * (i : ℝ)))⁻¹ ^ 2 else 0) ≤
        ∑ i ∈ Finset.range N₁, (Real.exp (2 * ρ)) ^ i := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        if optLam < Real.exp (-ρ * (i : ℝ)) then (Real.exp (-ρ * (i : ℝ)))⁻¹ ^ 2 else 0)]
      calc ∑ i ∈ Finset.range r, _ ≤ ∑ i ∈ Finset.range (r + N₁), _ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right r N₁))
              fun _ _ _ => by split_ifs <;> positivity
        _ ≤ ∑ i ∈ Finset.range (r + N₁),
              (if i ∈ Finset.range N₁ then (Real.exp (2 * ρ)) ^ i else 0) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = ∑ i ∈ Finset.range N₁, (Real.exp (2 * ρ)) ^ i := by
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
            ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hN₁_lt : (N₁ : ℝ) < 1 + ρ⁻¹ * Real.log (1 / optLam) :=
      (Nat.ceil_lt_add_one hlog_pos.le).trans_eq (add_comm _ 1)
    have hpow_le : (Real.exp (2 * ρ)) ^ N₁ ≤ Real.exp (2 * ρ) / optLam ^ 2 := by
      have hr : 2 * ρ * (N₁ : ℝ) ≤ 2 * ρ + 2 * Real.log (1 / optLam) := by
        have h1 : ρ * (N₁ : ℝ) < ρ + Real.log (1 / optLam) := by
          have := mul_lt_mul_of_pos_left hN₁_lt hρ
          rwa [mul_add, mul_one, mul_inv_cancel_left₀ hρ.ne'] at this
        linarith
      have hlog_exp : Real.exp (2 * Real.log (1 / optLam)) = (optLam ^ 2)⁻¹ := by
        rw [show (2 : ℝ) * Real.log (1 / optLam) = ((2 : ℕ) : ℝ) * Real.log (1 / optLam) by
              norm_num,
          Real.exp_nat_mul, Real.exp_log (one_div_pos.mpr hlam0), one_div, inv_pow]
      calc (Real.exp (2 * ρ)) ^ N₁ = Real.exp (2 * ρ * (N₁ : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (2 * ρ + 2 * Real.log (1 / optLam)) := Real.exp_le_exp.mpr hr
        _ = Real.exp (2 * ρ) / optLam ^ 2 := by
            rw [Real.exp_add, hlog_exp, div_eq_mul_inv]
    rw [geom_sum_eq hexp2_gt.ne' N₁] at hsum1
    have hsub_le : (Real.exp (2 * ρ)) ^ N₁ - 1 ≤ Real.exp (2 * ρ) / optLam ^ 2 := by linarith
    exact hsum1.trans (div_le_div_of_nonneg_right hsub_le (sub_pos.mpr hexp2_gt).le)
  have hsum_tail : ∑ i : Fin r,
      (if Real.exp (-ρ * (i : ℝ)) ≤ optLam then Real.exp (-ρ * (i : ℝ)) else 0) ≤
      optLam * (Real.exp (2 * ρ) + Real.exp ρ) / (Real.exp (2 * ρ) - 1) := by
    rcases le_or_gt r N₁ with hrN | hNr
    · have hzero : ∑ i : Fin r,
          (if Real.exp (-ρ * (i : ℝ)) ≤ optLam then Real.exp (-ρ * (i : ℝ)) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun hle => by
          have hi_lt : (i : ℝ) < ρ⁻¹ * Real.log (1 / optLam) :=
            Nat.lt_ceil.mp (i.2.trans_le hrN)
          have h1 : ρ * (i : ℝ) < Real.log (1 / optLam) := by
            have := mul_lt_mul_of_pos_left hi_lt hρ
            rwa [mul_inv_cancel_left₀ hρ.ne'] at this
          have h2 : Real.exp (ρ * (i : ℝ)) < 1 / optLam :=
            (Real.exp_lt_exp.mpr h1).trans_eq (Real.exp_log (one_div_pos.mpr hlam0))
          have h3 : optLam < Real.exp (-ρ * (i : ℝ)) := by
            rw [show -ρ * (i : ℝ) = -(ρ * (i : ℝ)) by ring, Real.exp_neg,
              lt_inv_comm₀ hlam0 (Real.exp_pos _)]
            simpa only [one_div] using h2
          linarith
      rw [hzero]; positivity
    · have hterm' : ∀ i : Fin r,
          (if Real.exp (-ρ * (i : ℝ)) ≤ optLam then Real.exp (-ρ * (i : ℝ)) else 0) ≤
            if N₁ ≤ (i : ℕ) then (Real.exp (-ρ)) ^ (i : ℕ) else 0 := by
        intro i; split_ifs with hle hN
        · rw [← Real.exp_nat_mul, mul_comm (-ρ)]
        · exfalso; apply hN; refine Nat.ceil_le.mpr ?_
          have hlog : Real.log (1 / optLam) ≤ ρ * (i : ℝ) := by
            rw [one_div, Real.log_inv]
            have := Real.log_le_log (Real.exp_pos _) hle
            rw [Real.log_exp] at this; linarith
          exact (mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hρ).le).trans_eq (by field_simp)
        · positivity
        · exact le_rfl
      have hsum1 : ∑ i : Fin r,
          (if Real.exp (-ρ * (i : ℝ)) ≤ optLam then Real.exp (-ρ * (i : ℝ)) else 0) ≤
          ∑ i ∈ Finset.Ico N₁ r, (Real.exp (-ρ)) ^ i := by
        calc _ ≤ ∑ i : Fin r, (if N₁ ≤ (i : ℕ) then (Real.exp (-ρ)) ^ (i : ℕ) else 0) :=
              Finset.sum_le_sum fun i _ => hterm' i
          _ = ∑ i ∈ Finset.range r, (if N₁ ≤ i then (Real.exp (-ρ)) ^ i else 0) :=
              Fin.sum_univ_eq_sum_range (fun i => if N₁ ≤ i then (Real.exp (-ρ)) ^ i else 0) r
          _ = ∑ i ∈ Finset.Ico N₁ r, (Real.exp (-ρ)) ^ i := by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
              ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      have hneg_lt : Real.exp (-ρ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hρ)
      have hsub_ne : Real.exp (-ρ) ≠ 1 := hneg_lt.ne
      rw [geom_sum_Ico_eq hsub_ne hNr.le] at hsum1
      have hfrac : ((Real.exp (-ρ)) ^ r - (Real.exp (-ρ)) ^ N₁) / (Real.exp (-ρ) - 1) ≤
          (Real.exp (-ρ)) ^ N₁ / (1 - Real.exp (-ρ)) := by
        have hsub_n : Real.exp (-ρ) - 1 ≠ 0 := sub_ne_zero.mpr hsub_ne
        have h1sub : 1 - Real.exp (-ρ) ≠ 0 := (sub_pos.mpr hneg_lt).ne'
        rw [show ((Real.exp (-ρ)) ^ r - (Real.exp (-ρ)) ^ N₁) / (Real.exp (-ρ) - 1) =
            ((Real.exp (-ρ)) ^ N₁ - (Real.exp (-ρ)) ^ r) / (1 - Real.exp (-ρ)) by
          rw [div_eq_div_iff hsub_n h1sub]; ring]
        exact div_le_div_of_nonneg_right
          (by linarith [pow_nonneg (Real.exp_pos (-ρ)).le r]) (sub_pos.mpr hneg_lt).le
      have hN₁_pow : (Real.exp (-ρ)) ^ N₁ ≤ optLam := by
        have h1 : Real.log (1 / optLam) ≤ ρ * (N₁ : ℝ) := by
          have := mul_le_mul_of_nonneg_left (Nat.le_ceil (ρ⁻¹ * Real.log (1 / optLam))) hρ.le
          rwa [mul_inv_cancel_left₀ hρ.ne'] at this
        have h2 : 1 / optLam ≤ Real.exp (ρ * (N₁ : ℝ)) :=
          (Real.exp_log (one_div_pos.mpr hlam0)).symm.trans_le (Real.exp_le_exp.mpr h1)
        rw [← Real.exp_nat_mul, show ((N₁ : ℕ) : ℝ) * -ρ = -(ρ * (N₁ : ℝ)) by ring,
          Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hlam0]
        simpa only [one_div] using h2
      have hid : 1 / (1 - Real.exp (-ρ)) =
          (Real.exp (2 * ρ) + Real.exp ρ) / (Real.exp (2 * ρ) - 1) := by
        rw [show (2 : ℝ) * ρ = ((2 : ℕ) : ℝ) * ρ by norm_num, Real.exp_nat_mul, Real.exp_neg]
        have hsub1 : Real.exp ρ - 1 ≠ 0 := (sub_pos.mpr hexp_gt).ne'
        have hsub2 : Real.exp ρ ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp; ring
      calc _ ≤ (Real.exp (-ρ)) ^ N₁ / (1 - Real.exp (-ρ)) := hsum1.trans hfrac
        _ = (Real.exp (-ρ)) ^ N₁ * (1 / (1 - Real.exp (-ρ))) := by ring
        _ ≤ optLam * (1 / (1 - Real.exp (-ρ))) :=
            mul_le_mul_of_nonneg_right hN₁_pow (one_div_nonneg.mpr (sub_pos.mpr hneg_lt).le)
        _ = optLam * (Real.exp (2 * ρ) + Real.exp ρ) / (Real.exp (2 * ρ) - 1) := by
            rw [hid]; ring
  have h1 : optLam ^ 2 * ∑ i : Fin r,
      (if optLam < Real.exp (-ρ * (i : ℝ)) then (Real.exp (-ρ * (i : ℝ)))⁻¹ ^ 2 else 0) ≤
      Real.exp (2 * ρ) / (Real.exp (2 * ρ) - 1) := by
    have hm := mul_le_mul_of_nonneg_left hsum_big (sq_nonneg optLam)
    refine hm.trans_eq ?_; field_simp
  have h2 : optLam⁻¹ * ∑ i : Fin r,
      (if Real.exp (-ρ * (i : ℝ)) ≤ optLam then Real.exp (-ρ * (i : ℝ)) else 0) ≤
      (Real.exp (2 * ρ) + Real.exp ρ) / (Real.exp (2 * ρ) - 1) := by
    have hm := mul_le_mul_of_nonneg_left hsum_tail (inv_nonneg.mpr hlam0.le)
    refine hm.trans_eq ?_; field_simp
  calc _ ≤ Real.exp (2 * ρ) / (Real.exp (2 * ρ) - 1) +
        (Real.exp (2 * ρ) + Real.exp ρ) / (Real.exp (2 * ρ) - 1) := add_le_add h1 h2
    _ = _ := by ring

private lemma exp_decay_num_sum_ge (r : ℕ) {ρ optLam u₀ : ℝ}
    (hρ : 0 < ρ) (hlam0 : 0 < optLam) (hrank : 1 + ρ⁻¹ * Real.log (1 / optLam) ≤ r)
    (h2lam : 2 * optLam < u₀) (hu₀ : 2 * u₀ < 1 / 2) :
    ((3 / 4 : ℝ) / (4 * u₀ ^ 2 * (Real.exp (2 * ρ) - 1))) ≤
      ∑ i : Fin r,
        if 2 * u₀ < Real.exp (-ρ * (i : ℝ)) then (Real.exp (-ρ * (i : ℝ)))⁻¹ ^ 2 else 0 := by
  have hu₀_pos : 0 < 2 * u₀ := by linarith
  have hexp2_gt : 1 < Real.exp (2 * ρ) := Real.one_lt_exp_iff.mpr (by linarith)
  set N₀ : ℕ := Nat.ceil (ρ⁻¹ * Real.log (1 / (2 * u₀)))
  have hlog_pos : 0 < ρ⁻¹ * Real.log (1 / (2 * u₀)) :=
    mul_pos (inv_pos.mpr hρ) (Real.log_pos (one_lt_one_div hu₀_pos (by linarith)))
  have hN₀_lt_r : N₀ ≤ r := by
    have h1 : (N₀ : ℝ) < 1 + ρ⁻¹ * Real.log (1 / (2 * u₀)) :=
      (Nat.ceil_lt_add_one hlog_pos.le).trans_eq (add_comm _ 1)
    have h2 : Real.log (1 / (2 * u₀)) < Real.log (1 / optLam) :=
      Real.log_lt_log (one_div_pos.mpr hu₀_pos) (one_div_lt_one_div_of_lt hlam0 (by linarith))
    have h3 : (N₀ : ℝ) < r := by
      have := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hρ)
      linarith
    exact Nat.cast_le.mp h3.le
  have hsum_ge : ∑ i ∈ Finset.range N₀, (Real.exp (2 * ρ)) ^ i ≤
      ∑ i : Fin r,
        if 2 * u₀ < Real.exp (-ρ * (i : ℝ)) then (Real.exp (-ρ * (i : ℝ)))⁻¹ ^ 2 else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      if 2 * u₀ < Real.exp (-ρ * (i : ℝ)) then (Real.exp (-ρ * (i : ℝ)))⁻¹ ^ 2 else 0)]
    refine le_trans (Finset.sum_le_sum fun i hi => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN₀_lt_r)
        fun _ _ _ => by split_ifs <;> positivity)
    have hi_lt : (i : ℝ) < ρ⁻¹ * Real.log (1 / (2 * u₀)) :=
      Nat.lt_ceil.mp (Finset.mem_range.mp hi)
    have hrho : ρ * (i : ℝ) < Real.log (1 / (2 * u₀)) := by
      have := mul_lt_mul_of_pos_left hi_lt hρ
      rwa [mul_inv_cancel_left₀ hρ.ne'] at this
    have hexp_lt : Real.exp (ρ * (i : ℝ)) < 1 / (2 * u₀) :=
      (Real.exp_lt_exp.mpr hrho).trans_eq (Real.exp_log (one_div_pos.mpr hu₀_pos))
    have hgt : 2 * u₀ < Real.exp (-ρ * (i : ℝ)) := by
      rw [show -ρ * (i : ℝ) = -(ρ * (i : ℝ)) by ring, Real.exp_neg,
        lt_inv_comm₀ hu₀_pos (Real.exp_pos _)]
      simpa only [one_div] using hexp_lt
    rw [ite_eq_left hgt, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    exact (congrArg Real.exp (by push_cast; ring)).le
  have hpow_ge : 1 / (4 * u₀ ^ 2) ≤ (Real.exp (2 * ρ)) ^ N₀ := by
    have h1 : Real.log (1 / (2 * u₀)) ≤ ρ * (N₀ : ℝ) := by
      have := mul_le_mul_of_nonneg_left (Nat.le_ceil (ρ⁻¹ * Real.log (1 / (2 * u₀)))) hρ.le
      rwa [mul_inv_cancel_left₀ hρ.ne'] at this
    have h2 : 1 / (2 * u₀) ≤ Real.exp (ρ * (N₀ : ℝ)) :=
      (Real.exp_log (one_div_pos.mpr hu₀_pos)).symm.trans_le (Real.exp_le_exp.mpr h1)
    have hsq := pow_le_pow_left₀ (one_div_nonneg.mpr hu₀_pos.le) h2 2
    rw [div_pow, one_pow, show (2 * u₀) ^ 2 = 4 * u₀ ^ 2 by ring,
      ← Real.exp_nat_mul] at hsq
    refine hsq.trans_eq ?_; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hsub_ge : (3 / 4 : ℝ) / (4 * u₀ ^ 2) ≤ (Real.exp (2 * ρ)) ^ N₀ - 1 := by
    have hsq4 : 4 * u₀ ^ 2 ≤ 1 / 4 := by
      have h1 := pow_le_pow_left₀ hu₀_pos.le hu₀.le 2
      linarith
    have hdiv4 : (4 : ℝ) ≤ (4 * u₀ ^ 2)⁻¹ := by
      have h4u2_pos : 0 < 4 * u₀ ^ 2 := by nlinarith
      rw [le_inv_comm₀ (by norm_num) h4u2_pos]
      linarith
    rw [one_div] at hpow_ge
    rw [div_eq_mul_inv]; linarith
  rw [geom_sum_eq hexp2_gt.ne' N₀] at hsum_ge
  refine le_trans ?_ hsum_ge
  have hdiv := div_le_div_of_nonneg_right hsub_ge (sub_pos.mpr hexp2_gt).le
  exact hdiv.trans_eq' (by field_simp)

private lemma exp_decay_low_sum_ge (r : ℕ) {ρ optLam u₀ : ℝ}
    (hρ : 0 < ρ) (hlam0 : 0 < optLam) (hrank : 1 + ρ⁻¹ * Real.log (1 / optLam) ≤ r)
    (h2lam : 2 * optLam ≤ u₀) (hu₀2 : u₀ ≤ 2) :
    (1 - 4 * Real.exp (2 * ρ) * optLam ^ 2 / u₀ ^ 2) /
        (optLam ^ 2 * (Real.exp (2 * ρ) - 1)) ≤
      ∑ i : Fin r,
        if optLam < Real.exp (-ρ * (i : ℝ)) ∧ Real.exp (-ρ * (i : ℝ)) ≤ u₀ / 2 then
          (Real.exp (-ρ * (i : ℝ)))⁻¹ ^ 2 else 0 := by
  have hu₀_pos : 0 < u₀ := by linarith
  have hexp_gt : 1 < Real.exp ρ := Real.one_lt_exp_iff.mpr hρ
  have hexp2_gt : 1 < Real.exp (2 * ρ) := Real.one_lt_exp_iff.mpr (by linarith)
  let a : ℕ := Nat.ceil (ρ⁻¹ * Real.log (2 / u₀))
  let b : ℕ := Nat.ceil (ρ⁻¹ * Real.log (1 / optLam))
  have ha_nn : 0 ≤ ρ⁻¹ * Real.log (2 / u₀) :=
    mul_nonneg (inv_nonneg.mpr hρ.le) (Real.log_nonneg ((one_le_div hu₀_pos).mpr hu₀2))
  have hlog_le : ρ⁻¹ * Real.log (2 / u₀) ≤ ρ⁻¹ * Real.log (1 / optLam) := by
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (inv_nonneg.mpr hρ.le)
    rw [div_le_div_iff₀ hu₀_pos hlam0, one_mul]; exact h2lam
  have hab : a ≤ b := Nat.ceil_mono hlog_le
  have hb_le_r : b ≤ r := by
    have hb_lt : (b : ℝ) < 1 + ρ⁻¹ * Real.log (1 / optLam) :=
      (Nat.ceil_lt_add_one (ha_nn.trans hlog_le)).trans_eq (add_comm _ 1)
    exact Nat.cast_le.mp (hb_lt.le.trans hrank)
  have hsum_ge : ∑ i ∈ Finset.Ico a b, (Real.exp (2 * ρ)) ^ i ≤
      ∑ i : Fin r,
        if optLam < Real.exp (-ρ * (i : ℝ)) ∧ Real.exp (-ρ * (i : ℝ)) ≤ u₀ / 2 then
          (Real.exp (-ρ * (i : ℝ)))⁻¹ ^ 2 else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      if optLam < Real.exp (-ρ * (i : ℝ)) ∧ Real.exp (-ρ * (i : ℝ)) ≤ u₀ / 2 then
        (Real.exp (-ρ * (i : ℝ)))⁻¹ ^ 2 else 0)]
    refine le_trans (Finset.sum_le_sum fun i hi => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le hb_le_r))
        fun _ _ _ => by split_ifs <;> positivity)
    have hi_a : a ≤ i := (Finset.mem_Ico.mp hi).1
    have hi_b : i < b := (Finset.mem_Ico.mp hi).2
    have hle_u2 : Real.exp (-ρ * (i : ℝ)) ≤ u₀ / 2 := by
      have hrho : Real.log (2 / u₀) ≤ ρ * (i : ℝ) := by
        have := mul_le_mul_of_nonneg_left (Nat.ceil_le.mp hi_a) hρ.le
        rwa [mul_inv_cancel_left₀ hρ.ne'] at this
      have hexp : 2 / u₀ ≤ Real.exp (ρ * (i : ℝ)) :=
        (Real.exp_log (div_pos zero_lt_two hu₀_pos)).symm.trans_le (Real.exp_le_exp.mpr hrho)
      rw [show -ρ * (i : ℝ) = -(ρ * (i : ℝ)) by ring, Real.exp_neg, ← one_div,
        div_le_div_iff₀ (Real.exp_pos _) zero_lt_two]
      have := mul_le_mul_of_nonneg_left hexp hu₀_pos.le
      rw [mul_div_cancel₀ _ hu₀_pos.ne'] at this; linarith
    have hgt_lam : optLam < Real.exp (-ρ * (i : ℝ)) := by
      have hrho : ρ * (i : ℝ) < Real.log (1 / optLam) := by
        have := mul_lt_mul_of_pos_left (Nat.lt_ceil.mp hi_b) hρ
        rwa [mul_inv_cancel_left₀ hρ.ne'] at this
      have hexp : Real.exp (ρ * (i : ℝ)) < 1 / optLam :=
        (Real.exp_lt_exp.mpr hrho).trans_eq (Real.exp_log (one_div_pos.mpr hlam0))
      rw [show -ρ * (i : ℝ) = -(ρ * (i : ℝ)) by ring, Real.exp_neg,
        lt_inv_comm₀ hlam0 (Real.exp_pos _)]
      simpa only [one_div] using hexp
    rw [ite_eq_left ⟨hgt_lam, hle_u2⟩, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    exact (congrArg Real.exp (by push_cast; ring)).le
  have hb_pow : 1 / optLam ^ 2 ≤ (Real.exp (2 * ρ)) ^ b := by
    have h1 : Real.log (1 / optLam) ≤ ρ * (b : ℝ) := by
      have := mul_le_mul_of_nonneg_left (Nat.le_ceil (ρ⁻¹ * Real.log (1 / optLam))) hρ.le
      rwa [mul_inv_cancel_left₀ hρ.ne'] at this
    have h2 : 1 / optLam ≤ Real.exp (ρ * (b : ℝ)) :=
      (Real.exp_log (one_div_pos.mpr hlam0)).symm.trans_le (Real.exp_le_exp.mpr h1)
    have hsq := pow_le_pow_left₀ (one_div_nonneg.mpr hlam0.le) h2 2
    rw [div_pow, one_pow, ← Real.exp_nat_mul] at hsq
    refine hsq.trans_eq ?_; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have ha_pow : (Real.exp (2 * ρ)) ^ a ≤ 4 * Real.exp (2 * ρ) / u₀ ^ 2 := by
    have ha1 : (Real.exp ρ) ^ a ≤ 2 * Real.exp ρ / u₀ := by
      rcases Nat.eq_zero_or_pos a with ha0 | hapos
      · rw [ha0, pow_zero]
        have := one_le_mul_of_one_le_of_one_le hexp_gt.le ((one_le_div hu₀_pos).mpr hu₀2)
        linarith [show Real.exp ρ * (2 / u₀) = 2 * Real.exp ρ / u₀ by ring]
      · have hrho : ρ * ((a - 1 : ℕ) : ℝ) < Real.log (2 / u₀) := by
          have := mul_lt_mul_of_pos_left (Nat.lt_ceil.mp (Nat.sub_lt hapos one_pos)) hρ
          rwa [mul_inv_cancel_left₀ hρ.ne'] at this
        have hexp : (Real.exp ρ) ^ (a - 1) < 2 / u₀ := by
          rw [← Real.exp_nat_mul, mul_comm]
          exact (Real.exp_lt_exp.mpr hrho).trans_eq (Real.exp_log (div_pos zero_lt_two hu₀_pos))
        have hpow_eq : (Real.exp ρ) ^ a = Real.exp ρ * (Real.exp ρ) ^ (a - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hapos, pow_succ']
        rw [hpow_eq]; have := mul_le_mul_of_nonneg_left hexp.le (Real.exp_pos ρ).le
        linarith [show Real.exp ρ * (2 / u₀) = 2 * Real.exp ρ / u₀ by ring]
    have hsq := pow_le_pow_left₀ (pow_nonneg (Real.exp_pos ρ).le a) ha1 2
    have hl : ((Real.exp ρ) ^ a) ^ 2 = (Real.exp (2 * ρ)) ^ a := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
    have hr : (2 * Real.exp ρ / u₀) ^ 2 = 4 * Real.exp (2 * ρ) / u₀ ^ 2 := by
      rw [div_pow, mul_pow, ← Real.exp_nat_mul]; push_cast; ring
    linarith
  rw [geom_sum_Ico_eq hexp2_gt.ne' hab] at hsum_ge
  refine le_trans ?_ hsum_ge
  have h1 : (1 / optLam ^ 2 - 4 * Real.exp (2 * ρ) / u₀ ^ 2) / (Real.exp (2 * ρ) - 1) ≤
      ((Real.exp (2 * ρ)) ^ b - (Real.exp (2 * ρ)) ^ a) / (Real.exp (2 * ρ) - 1) :=
    div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hexp2_gt).le
  refine h1.trans_eq' ?_; field_simp

private lemma exp_decay_pointwise_ge {lam η u₀ s : ℝ} {m : ℕ}
    (hlam0 : 0 < lam) (hη0 : 0 < η) (h2u : 2 * u₀ < s) (hs1 : s ≤ 1)
    (hlam_u : lam < u₀) (hu₀1 : u₀ ≤ 1) (hηs1 : η * 1 < 1)
    (hη1 : η ≤ (64 * 1 * Real.log (1 + 1 / lam))⁻¹)
    (hm_ge : optIterCount lam η u₀ ≤ (m : ℝ)) :
    (1 / 324 : ℝ) * (lam / s ^ 2) ≤
      (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ m - lam / (lam + s)) ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hηsi_lt : η * s < 1 := (mul_le_mul_of_nonneg_left hs1 hη0.le).trans_lt hηs1
  have h1ms_pos : 0 < 1 - η * s := sub_pos.mpr hηsi_lt
  have h1ms_le : 1 - η * s ≤ 1 := sub_le_self 1 (mul_pos hη0 hs0).le
  have h1_lt_inv : (1 : ℝ) < η⁻¹ := (lt_inv_comm₀ zero_lt_one hη0).mpr (by simpa using hηs1)
  have hsi_inv : s < η⁻¹ := hs1.trans_lt h1_lt_inv
  have h13 := optIterCount_sub_mul_ge hlam0 hη0 (by linarith) (by linarith)
    hu₀1 h2u.le hsi_inv hη1
  have hu₀0 : 0 < u₀ := hlam0.trans hlam_u
  have ht_le : optIterCount lam η s ≤ optIterCount lam η u₀ :=
    optIterCount_antitoneOn hlam0 hη0 ⟨hu₀0.le, by linarith⟩ ⟨hs0.le, hsi_inv⟩ (by linarith)
  have hdiff_nn : 0 ≤ optIterCount lam η u₀ - optIterCount lam η s := sub_nonneg.mpr ht_le
  have h18 : (1 / 8 : ℝ) ≤ η * s * (optIterCount lam η u₀ - optIterCount lam η s) := by
    calc (1 / 8 : ℝ) ≤ 2 * (13 / 192 : ℝ) := by norm_num
      _ ≤ 2 * (η * u₀ * (optIterCount lam η u₀ - optIterCount lam η s)) := by linarith
      _ = (η * (2 * u₀)) * (optIterCount lam η u₀ - optIterCount lam η s) := by ring
      _ ≤ (η * s) * (optIterCount lam η u₀ - optIterCount lam η s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2u.le hη0.le) hdiff_nn
      _ = η * s * (optIterCount lam η u₀ - optIterCount lam η s) := by ring
  have hpow_ub : (1 - η * s) ^ (optIterCount lam η u₀ - optIterCount lam η s) ≤
      Real.exp (-(1 / 8 : ℝ)) := by
    have hbase : 1 - η * s ≤ Real.exp (-(η * s)) := by linarith [Real.add_one_le_exp (-(η * s))]
    calc _ ≤ (Real.exp (-(η * s))) ^ (optIterCount lam η u₀ - optIterCount lam η s) :=
          Real.rpow_le_rpow h1ms_pos.le hbase hdiff_nn
      _ = Real.exp (-(η * s * (optIterCount lam η u₀ - optIterCount lam η s))) := by
          rw [← Real.exp_mul]; ring_nf
      _ ≤ Real.exp (-(1 / 8 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hm_rpow : (1 - η * s) ^ m ≤ (1 - η * s) ^ optIterCount lam η u₀ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge h1ms_pos h1ms_le hm_ge
  have hlam_eq := (rpow_optIterCount_eq hlam0 hη0 hs0 hηsi_lt).symm
  have hc8 : (1 / 9 : ℝ) ≤ 1 - Real.exp (-(1 / 8 : ℝ)) := by
    have := (one_sub_exp_neg_bounds (by norm_num : (0 : ℝ) < 1 / 8)).1
    norm_num at this; exact this
  have hgap : (1 / 18 : ℝ) * (lam / s) ≤ lam / (lam + s) - (1 - η * s) ^ m := by
    have hid : lam / (lam + s) - (1 - η * s) ^ optIterCount lam η u₀ =
        (lam / (lam + s)) *
          (1 - (1 - η * s) ^ (optIterCount lam η u₀ - optIterCount lam η s)) := by
      rw [hlam_eq]
      conv_lhs =>
        arg 2
        rw [show optIterCount lam η u₀ =
            optIterCount lam η s + (optIterCount lam η u₀ - optIterCount lam η s) by ring,
          Real.rpow_add h1ms_pos]
      ring
    have h2 : (1 / 2 : ℝ) * (lam / s) ≤ lam / (lam + s) := by
      rw [show (1 / 2 : ℝ) * (lam / s) = lam / (2 * s) by ring]
      exact div_le_div_of_nonneg_left hlam0.le (by positivity) (by linarith)
    have h3 : (1 / 9 : ℝ) ≤
        1 - (1 - η * s) ^ (optIterCount lam η u₀ - optIterCount lam η s) := by linarith
    have hmul := mul_le_mul h2 h3 (by norm_num) (by positivity)
    linarith
  have hsq : (1 / 324 : ℝ) * (lam ^ 2 / s ^ 2) ≤ ((1 - η * s) ^ m - lam / (lam + s)) ^ 2 := by
    rw [show ((1 - η * s) ^ m - lam / (lam + s)) ^ 2 =
          (lam / (lam + s) - (1 - η * s) ^ m) ^ 2 by ring,
      show (1 / 324 : ℝ) * (lam ^ 2 / s ^ 2) = ((1 / 18 : ℝ) * (lam / s)) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hgap 2
  calc (1 / 324 : ℝ) * (lam / s ^ 2)
      = lam⁻¹ * ((1 / 324 : ℝ) * (lam ^ 2 / s ^ 2)) := by field_simp
    _ ≤ (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ m - lam / (lam + s)) ^ 2 :=
        mul_le_mul (le_add_of_nonneg_right (inv_nonneg.mpr hs0.le)) hsq
          (by positivity) (by positivity)

private lemma exp_decay_pointwise_lt {lam η u₀ s : ℝ} {m : ℕ}
    (hlam0 : 0 < lam) (hη0 : 0 < η) (hlam_lt : lam < s) (hs_u2 : s ≤ u₀ / 2)
    (hs1 : s ≤ 1) (hu₀1 : u₀ ≤ 1) (hηs1 : η * 1 < 1)
    (hη1 : η ≤ (64 * 1 * Real.log (1 + 1 / lam))⁻¹)
    (hm_lt : (m : ℝ) < optIterCount lam η u₀) :
    (1 / 1156 : ℝ) * (lam / s ^ 2) ≤
      (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ m - lam / (lam + s)) ^ 2 := by
  have hs0 : 0 < s := hlam0.trans hlam_lt
  have hηsi_lt : η * s < 1 := (mul_le_mul_of_nonneg_left hs1 hη0.le).trans_lt hηs1
  have h1ms_pos : 0 < 1 - η * s := sub_pos.mpr hηsi_lt
  have h1ms_le : 1 - η * s ≤ 1 := sub_le_self 1 (mul_pos hη0 hs0).le
  have h1_lt_inv : (1 : ℝ) < η⁻¹ := (lt_inv_comm₀ zero_lt_one hη0).mpr (by simpa using hηs1)
  have hu₀_pos : 0 < u₀ := by linarith
  have hu₀_inv : u₀ < η⁻¹ := hu₀1.trans_lt h1_lt_inv
  have hsi_inv : s < η⁻¹ := hs1.trans_lt h1_lt_inv
  have h13 := optIterCount_sub_mul_ge hlam0 hη0 (by linarith) hlam_lt hs1 (by linarith)
    hu₀_inv hη1
  have ht_le : optIterCount lam η u₀ ≤ optIterCount lam η s :=
    optIterCount_antitoneOn hlam0 hη0 ⟨hs0.le, hsi_inv⟩ ⟨hu₀_pos.le, hu₀_inv⟩ (by linarith)
  have hdiff_nn : 0 ≤ optIterCount lam η s - optIterCount lam η u₀ := sub_nonneg.mpr ht_le
  have hpow_ub : (1 - η * s) ^ (optIterCount lam η s - optIterCount lam η u₀) ≤
      Real.exp (-(1 / 16 : ℝ)) := by
    have hbase : 1 - η * s ≤ Real.exp (-(η * s)) := by linarith [Real.add_one_le_exp (-(η * s))]
    calc _ ≤ (Real.exp (-(η * s))) ^ (optIterCount lam η s - optIterCount lam η u₀) :=
          Real.rpow_le_rpow h1ms_pos.le hbase hdiff_nn
      _ = Real.exp (-(η * s * (optIterCount lam η s - optIterCount lam η u₀))) := by
          rw [← Real.exp_mul]; ring_nf
      _ ≤ Real.exp (-(1 / 16 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hlam_eq := (rpow_optIterCount_eq hlam0 hη0 hs0 hηsi_lt).symm
  have hprod : lam / (lam + s) =
      (1 - η * s) ^ optIterCount lam η u₀ *
        (1 - η * s) ^ (optIterCount lam η s - optIterCount lam η u₀) := by
    rw [hlam_eq, ← Real.rpow_add h1ms_pos]; congr 1; ring
  have hm_ge_pow : (1 - η * s) ^ optIterCount lam η u₀ ≤ (1 - η * s) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge h1ms_pos h1ms_le hm_lt.le
  have hpow_u₀_nn : 0 ≤ (1 - η * s) ^ optIterCount lam η u₀ := Real.rpow_nonneg h1ms_pos.le _
  have h16 : (1 / 17 : ℝ) ≤ 1 - Real.exp (-(1 / 16 : ℝ)) := inv_17_le_c16
  have h2 : (1 / 2 : ℝ) * (lam / s) ≤ lam / (lam + s) := by
    rw [show (1 / 2 : ℝ) * (lam / s) = lam / (2 * s) by ring]
    exact div_le_div_of_nonneg_left hlam0.le (by positivity) (by linarith)
  have hm_ge_b : lam / (lam + s) ≤ (1 - η * s) ^ m := by
    have hq1 : (1 - η * s) ^ (optIterCount lam η s - optIterCount lam η u₀) ≤ 1 :=
      Real.rpow_le_one h1ms_pos.le h1ms_le hdiff_nn
    have hb_le : lam / (lam + s) ≤ (1 - η * s) ^ optIterCount lam η u₀ := by
      rw [hprod]; exact mul_le_of_le_one_right hpow_u₀_nn hq1
    exact hb_le.trans hm_ge_pow
  have hgap : (1 / 34 : ℝ) * (lam / s) ≤ (1 - η * s) ^ m - lam / (lam + s) := by
    have hb_ub : lam / (lam + s) ≤ (1 - η * s) ^ m * Real.exp (-(1 / 16 : ℝ)) := by
      rw [hprod]
      exact mul_le_mul hm_ge_pow hpow_ub (Real.rpow_nonneg h1ms_pos.le _)
        (pow_nonneg h1ms_pos.le _)
    have hc16_nn : 0 ≤ 1 - Real.exp (-(1 / 16 : ℝ)) := c16_pos.le
    have h1 : (1 - Real.exp (-(1 / 16 : ℝ))) * (lam / (lam + s)) ≤
        (1 - Real.exp (-(1 / 16 : ℝ))) * (1 - η * s) ^ m :=
      mul_le_mul_of_nonneg_left hm_ge_b hc16_nn
    have h2' : (1 / 17 : ℝ) * ((1 / 2 : ℝ) * (lam / s)) ≤
        (1 - Real.exp (-(1 / 16 : ℝ))) * (lam / (lam + s)) :=
      mul_le_mul h16 h2 (by positivity) hc16_nn
    linarith
  have hsq : (1 / 1156 : ℝ) * (lam ^ 2 / s ^ 2) ≤ ((1 - η * s) ^ m - lam / (lam + s)) ^ 2 := by
    rw [show (1 / 1156 : ℝ) * (lam ^ 2 / s ^ 2) = ((1 / 34 : ℝ) * (lam / s)) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hgap 2
  calc (1 / 1156 : ℝ) * (lam / s ^ 2)
      = lam⁻¹ * ((1 / 1156 : ℝ) * (lam ^ 2 / s ^ 2)) := by field_simp
    _ ≤ (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ m - lam / (lam + s)) ^ 2 :=
        mul_le_mul (le_add_of_nonneg_right (inv_nonneg.mpr hs0.le)) hsq
          (by positivity) (by positivity)

/-- Finite-sample lower bound on the relative sub-optimality of fixed-stepsize gradient descent
versus uniform-grid ridge regression under exponential eigenvalue decay
$s_i = \exp(-\rho (i - 1))$ for all $\rho > 0$ (`thm:mainGDvsRidge_Upper:exp`). -/
theorem relSuboptimality_exp_decay_lower
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {lamMin ρ eps δ η : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hlamMin0 : 0 < lamMin) (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hρ : 0 < ρ)
    (hrank : 1 + ρ⁻¹ * Real.log (1 / M.optLam) ≤ M.sampleCov.rank)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-ρ * (i : ℝ)))
    (hj : j ≤ k - 2) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hopt_eq : M.optLam = lamMin + ((j : ℝ) + eps) * δ)
    (hlam : M.optLam < (2 * expDecayC ρ)⁻¹)
    (hk_ge : (1 / lamMin) * max (64 * Real.log (1 + 1 / M.optLam))
        ((8 * Real.exp 1 / M.optLam) *
          ((1 + Real.exp (-ρ)) / (1 - Real.exp (-(1 / 64 : ℝ))))) ≤ (k : ℝ))
    (hψ : M.ψ = 1) :
    (expComparisonConst ρ / min (1 - eps) eps ^ 2) * (M.optLam * k / (1 - lamMin)) ^ 2 ≤
      M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) := by
  have hlam0 := M.optLam_pos
  have hC_pos := expDecayC_pos ρ
  have hC_gt2 : 2 < expDecayC ρ := two_lt_expDecayC ρ
  have hlam_fourth : M.optLam < 1 / 4 := by
    have h4 : (4 : ℝ) < 2 * expDecayC ρ := by linarith
    have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < 4) h4
    rw [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num] at hinv; exact hlam.trans hinv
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
    have hr_pos : 0 < M.sampleCov.rank := by
      have hprod : 0 < ρ⁻¹ * Real.log (1 / M.optLam) :=
        mul_pos (inv_pos.mpr hρ) (Real.log_pos (one_lt_one_div hlam0 (by linarith)))
      exact Nat.cast_pos.mp (by linarith : (0 : ℝ) < M.sampleCov.rank)
    have hs1_eq : M.eigenvalues ⟨0, NeZero.pos d⟩ = 1 := by
      change M.posEigenvalues ⟨0, hr_pos⟩ = 1; rw [heig ⟨0, hr_pos⟩]; simp
    have hk_pos : (0 : ℝ) < k := by positivity
    have hη0 : 0 < η := by rw [hη_def]; exact inv_pos.mpr (mul_pos hk_pos hlamMin0)
    have hη1 : η ≤ (64 * 1 * Real.log (1 + 1 / M.optLam))⁻¹ := by
      have hk1 : 64 * 1 * Real.log (1 + 1 / M.optLam) ≤ (k : ℝ) * lamMin := by
        rw [mul_one, ← div_le_iff₀ hlamMin0]
        exact hk_64.trans_eq' (by ring)
      have hlog0 : 0 < Real.log (1 + 1 / M.optLam) :=
        Real.log_pos (by have : 0 < 1 / M.optLam := one_div_pos.mpr hlam0; linarith)
      rw [hη_def]; exact inv_anti₀ (by positivity) hk1
    have hηs1_lt : η * 1 < 1 := eta_s1_lt_inv_of_hη₁ hlam0 hη0 (by linarith) hη1
    have h1_lt_inv : (1 : ℝ) < η⁻¹ := (lt_inv_comm₀ zero_lt_one hη0).mpr (by simpa using hηs1_lt)
    have hridge_ub : M.classExcessRisk (uniformRidgeGrid lamMin k) ≤
        4 * min (1 - eps) eps ^ 2 * (δ ^ 2 / d) *
          (((2 * Real.exp (2 * ρ) + Real.exp ρ) / (Real.exp (2 * ρ) - 1)) / M.optLam ^ 2) := by
      have hrb := (ridge_fine_discretization_bounds M hk hδ_def hlamMin0.le hlamMin_le hopt_le1
        hδ_pos hδ_le hj heps0 heps1 hopt_eq hψ).2
      rw [mul_assoc (4 * min (1 - eps) eps ^ 2), ridgeErrorFun_spectral_eq] at hrb
      have hsums := exp_decay_ridge_upper_sums M.sampleCov.rank hρ hlam0 (by linarith)
      simp_rw [heig] at hrb
      have h3m : M.optLam ^ (-3 : ℝ) = M.optLam⁻¹ / M.optLam ^ 2 := by
        rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hlam0.le, Real.rpow_natCast]
        field_simp
      have hsums_eq :
          (∑ i : Fin M.sampleCov.rank,
              if M.optLam < Real.exp (-ρ * (i : ℝ)) then (Real.exp (-ρ * (i : ℝ)))⁻¹ ^ 2 else 0) +
            M.optLam ^ (-3 : ℝ) * ∑ i : Fin M.sampleCov.rank,
              (if Real.exp (-ρ * (i : ℝ)) ≤ M.optLam then Real.exp (-ρ * (i : ℝ)) else 0) =
          (M.optLam ^ 2 * (∑ i : Fin M.sampleCov.rank,
              if M.optLam < Real.exp (-ρ * (i : ℝ))
              then (Real.exp (-ρ * (i : ℝ)))⁻¹ ^ 2 else 0) +
            M.optLam⁻¹ * (∑ i : Fin M.sampleCov.rank,
              if Real.exp (-ρ * (i : ℝ)) ≤ M.optLam then Real.exp (-ρ * (i : ℝ)) else 0)) /
            M.optLam ^ 2 := by
        rw [h3m]; field_simp
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
      have h1 :
          (∑ i : Fin M.sampleCov.rank,
              if M.optLam < Real.exp (-ρ * (i : ℝ)) then (Real.exp (-ρ * (i : ℝ)))⁻¹ ^ 2 else 0) +
            M.optLam ^ (-3 : ℝ) * ∑ i : Fin M.sampleCov.rank,
              (if Real.exp (-ρ * (i : ℝ)) ≤ M.optLam then Real.exp (-ρ * (i : ℝ)) else 0) ≤
            ((2 * Real.exp (2 * ρ) + Real.exp ρ) / (Real.exp (2 * ρ) - 1)) / M.optLam ^ 2 :=
        hsums_eq.trans_le (div_le_div_of_nonneg_right hsums (sq_nonneg M.optLam))
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ δ ^ 2 / d)
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * min (1 - eps) eps ^ 2)
      exact hrb.trans (h3.trans_eq (by ring))
    have hexp_2p1 : 2 * Real.exp (2 * ρ) + Real.exp ρ ≤ 3 * (1 + Real.exp (2 * ρ)) := by
      have hsq : 0 ≤ (Real.exp ρ - 1) ^ 2 := sq_nonneg _
      have hexp_id : (Real.exp ρ - 1) ^ 2 = Real.exp (2 * ρ) - 2 * Real.exp ρ + 1 := by
        rw [show (2 : ℝ) * ρ = ((2 : ℕ) : ℝ) * ρ by norm_num, Real.exp_nat_mul]; ring
      linarith [Real.exp_pos ρ]
    have hhexp2_sub : 0 < Real.exp (2 * ρ) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
    have hridge_ub2 : M.classExcessRisk (uniformRidgeGrid lamMin k) ≤
        4 * min (1 - eps) eps ^ 2 * (δ ^ 2 / d) *
          ((3 * (1 + Real.exp (2 * ρ)) / (Real.exp (2 * ρ) - 1)) / M.optLam ^ 2) := by
      refine hridge_ub.trans ?_
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
      gcongr
    have hridge_pos : 0 < M.classExcessRisk (uniformRidgeGrid lamMin k) := by
      have hrb := (ridge_fine_discretization_bounds M hk hδ_def hlamMin0.le hlamMin_le hopt_le1
        hδ_pos hδ_le hj heps0 heps1 hopt_eq hψ).1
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
          (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i0)
      have h1 : 0 < ∑ i : Fin M.sampleCov.rank,
          if M.optLam < M.posEigenvalues i then (M.posEigenvalues i)⁻¹ ^ 2 else 0 :=
        hterm0.trans_le hsingle
      have h2 : 0 ≤ M.optLam ^ (-3 : ℝ) * ∑ i : Fin M.sampleCov.rank,
          if M.posEigenvalues i ≤ M.optLam then M.posEigenvalues i else 0 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by
          split_ifs
          · exact (M.posEigenvalues_pos j).le
          · exact le_rfl)
      have hsum_pos : 0 < ∑ i : Fin M.sampleCov.rank,
          (if M.optLam < M.posEigenvalues i then (M.posEigenvalues i)⁻¹ ^ 2 else 0) +
          M.optLam ^ (-3 : ℝ) * ∑ i : Fin M.sampleCov.rank,
            (if M.posEigenvalues i ≤ M.optLam then M.posEigenvalues i else 0) :=
        add_pos_of_pos_of_nonneg h1 h2
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
      have hlow : 0 < (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 *
          ((δ ^ 2 / d) * (∑ i : Fin M.sampleCov.rank,
            (if M.optLam < M.posEigenvalues i then (M.posEigenvalues i)⁻¹ ^ 2 else 0) +
            M.optLam ^ (-3 : ℝ) * ∑ i : Fin M.sampleCov.rank,
              (if M.posEigenvalues i ≤ M.optLam then M.posEigenvalues i else 0))) := by
        positivity
      exact hlow.trans_le hrb
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    set u₀ : ℝ := (expDecayC ρ / 2) * M.optLam
    have hC_gt695 : 695 < expDecayC ρ := by
      have h1 := expDecayC_gt_mul_exp (ρ := ρ)
      have he1 : 1 < Real.exp ρ := Real.one_lt_exp_iff.mpr hρ
      have h2 : (695 : ℝ) < 695 * Real.exp ρ := lt_mul_of_one_lt_right (by norm_num) he1
      linarith
    have hu₀_gt : 2 * M.optLam < u₀ := by
      have h2_lt : 2 < expDecayC ρ / 2 := by linarith
      exact mul_lt_mul_of_pos_right h2_lt hlam0
    have h2u₀_half : 2 * u₀ < 1 / 2 := by
      have hm := mul_lt_mul_of_pos_left hlam (by positivity : 0 < 2 * expDecayC ρ)
      rw [mul_inv_cancel₀ (by positivity)] at hm
      have hCM : expDecayC ρ * M.optLam < 1 / 2 := by linarith
      change 2 * ((expDecayC ρ / 2) * M.optLam) < 1 / 2
      linarith
    have hu₀_lt_inv : u₀ < η⁻¹ := by linarith
    have hu₀_pos : 0 < u₀ := by linarith
    obtain ⟨Φ, hΦ, hmin_eq⟩ :=
      M.exists_mem_classExcessRisk_eq (gdGrid η k) (gdGrid_nonempty η (by omega))
    change Φ ∈ @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
      (fun t : ℕ => gdShrinker η (t + 1)) (Finset.range k) at hΦ
    rw [@Finset.mem_image ℕ (ℝ → ℝ) (Classical.decEq _)] at hΦ
    obtain ⟨j₀, hj₀, rfl⟩ := hΦ
    let m : ℕ := j₀ + 1
    have hm_risk : M.classExcessRisk (gdGrid η k) =
        M.excessRisk (M.spectralShrinker (gdShrinker η m)) := hmin_eq.symm
    rw [LinearRegressionModel.relSuboptimality_apply, hm_risk, excessRisk_gdShrinker, hψ, one_mul]
    rcases le_or_gt (optIterCount M.optLam η u₀) (m : ℝ) with hm_ge | hm_lt
    · have hpt : ∀ i : Fin M.sampleCov.rank,
          2 * u₀ < M.posEigenvalues i →
            (1 / 324 : ℝ) * (M.optLam / M.posEigenvalues i ^ 2) ≤
              (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
                ((1 - η * M.posEigenvalues i) ^ m -
                  M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 := by
        intro i hsi_gt
        have hsi_le1 : M.posEigenvalues i ≤ 1 := by
          rw [heig i]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le)
            (Nat.cast_nonneg _))
        exact exp_decay_pointwise_ge hlam0 hη0 hsi_gt hsi_le1 (by linarith) (by linarith)
          hηs1_lt hη1 hm_ge
      have hsum_gd_lb :
          (1 / 324 : ℝ) * (3 / 4 : ℝ) /
              (d * expDecayC ρ ^ 2 * (Real.exp (2 * ρ) - 1)) ≤
            (M.optLam / d) * ∑ i : Fin M.sampleCov.rank,
              (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
                ((1 - η * M.posEigenvalues i) ^ m -
                  M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 := by
        have h4u2 : 4 * u₀ ^ 2 = expDecayC ρ ^ 2 * M.optLam ^ 2 := by dsimp [u₀]; ring
        have hnum := exp_decay_num_sum_ge M.sampleCov.rank hρ hlam0 hrank hu₀_gt h2u₀_half
        rw [h4u2] at hnum
        simp_rw [← heig] at hnum
        have hsum1 : ∑ i : Fin M.sampleCov.rank,
            (if 2 * u₀ < M.posEigenvalues i then (1 / 324 : ℝ) *
              (M.optLam / M.posEigenvalues i ^ 2) else 0) ≤
            ∑ i : Fin M.sampleCov.rank,
              (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
                ((1 - η * M.posEigenvalues i) ^ m -
                  M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with hgt
          · exact hpt i hgt
          · have hsi := M.posEigenvalues_pos i; positivity
        have hsum2 : ∑ i : Fin M.sampleCov.rank,
            (if 2 * u₀ < M.posEigenvalues i then (1 / 324 : ℝ) *
              (M.optLam / M.posEigenvalues i ^ 2) else 0) =
            (1 / 324 : ℝ) * M.optLam * ∑ i : Fin M.sampleCov.rank,
              (if 2 * u₀ < M.posEigenvalues i then (M.posEigenvalues i)⁻¹ ^ 2 else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        calc (1 / 324 : ℝ) * (3 / 4 : ℝ) / (d * expDecayC ρ ^ 2 * (Real.exp (2 * ρ) - 1))
            = (M.optLam / d) * ((1 / 324 : ℝ) * M.optLam *
                ((3 / 4 : ℝ) / (expDecayC ρ ^ 2 * M.optLam ^ 2 * (Real.exp (2 * ρ) - 1)))) := by
              field_simp
          _ ≤ (M.optLam / d) * ((1 / 324 : ℝ) * M.optLam * ∑ i : Fin M.sampleCov.rank,
                (if 2 * u₀ < M.posEigenvalues i then (M.posEigenvalues i)⁻¹ ^ 2 else 0)) := by
              gcongr
          _ = (M.optLam / d) * ∑ i : Fin M.sampleCov.rank,
                (if 2 * u₀ < M.posEigenvalues i then (1 / 324 : ℝ) *
                  (M.optLam / M.posEigenvalues i ^ 2) else 0) := by rw [← hsum2]
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum1 (by positivity)
      have hden_pos : 0 < 4 * min (1 - eps) eps ^ 2 * (δ ^ 2 / d) *
          ((3 * (1 + Real.exp (2 * ρ)) / (Real.exp (2 * ρ) - 1)) / M.optLam ^ 2) := by
        positivity
      have hdiv := div_le_div₀ (le_trans (by positivity) hsum_gd_lb) hsum_gd_lb hridge_pos
        hridge_ub2
      refine le_trans ?_ hdiv
      have hid : ((1 / 324 : ℝ) * (3 / 4 : ℝ) / (d * expDecayC ρ ^ 2 * (Real.exp (2 * ρ) - 1))) /
          (4 * min (1 - eps) eps ^ 2 * (δ ^ 2 / d) *
            ((3 * (1 + Real.exp (2 * ρ)) / (Real.exp (2 * ρ) - 1)) / M.optLam ^ 2)) =
          ((1 / 5184 : ℝ) / ((1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2)) *
            (1 / min (1 - eps) eps ^ 2) * (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) *
            (M.optLam * k / (1 - lamMin)) ^ 2 := by
        have h1mlam : 1 - lamMin ≠ 0 := (sub_pos.mpr hlamMin_lt1).ne'
        have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        rw [hδ_def]; field_simp; ring
      rw [hid, expComparisonConst_eq]
      have hc64_128 : (1 - Real.exp (-(1 / 64 : ℝ))) / 128 ≤ (3 / 4 : ℝ) / 5184 := by
        have := c64_le; linarith
      have hpre_le : (1 - Real.exp (-(1 / 64 : ℝ))) /
            (128 * (1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2) ≤
          ((1 / 5184 : ℝ) / ((1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2)) * (3 / 4 : ℝ) := by
        have h1 := div_le_div_of_nonneg_right hc64_128
          (by positivity : 0 ≤ (1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2)
        have hden_ne : (1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2 ≠ 0 := by positivity
        have hl : (1 - Real.exp (-(1 / 64 : ℝ))) /
              (128 * (1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2) =
            ((1 - Real.exp (-(1 / 64 : ℝ))) / 128) /
              ((1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2) := by field_simp
        have hr : ((1 / 5184 : ℝ) / ((1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2)) * (3 / 4 : ℝ) =
            ((3 / 4 : ℝ) / 5184) / ((1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2) := by field_simp
        rw [hl, hr]; exact h1
      calc ((1 - Real.exp (-(1 / 64 : ℝ))) /
              (128 * (1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2) / min (1 - eps) eps ^ 2) *
            (M.optLam * k / (1 - lamMin)) ^ 2
          = ((1 - Real.exp (-(1 / 64 : ℝ))) /
              (128 * (1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2)) *
              ((1 / min (1 - eps) eps ^ 2) * (M.optLam * k / (1 - lamMin)) ^ 2) := by ring
        _ ≤ (((1 / 5184 : ℝ) / ((1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2)) * (3 / 4 : ℝ)) *
              ((1 / min (1 - eps) eps ^ 2) * (M.optLam * k / (1 - lamMin)) ^ 2) :=
            mul_le_mul_of_nonneg_right hpre_le (by positivity)
        _ ≤ (((1 / 5184 : ℝ) / ((1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2)) *
              (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2)) *
              ((1 / min (1 - eps) eps ^ 2) * (M.optLam * k / (1 - lamMin)) ^ 2) := by
            gcongr
        _ = _ := by ring
    · have hpt : ∀ i : Fin M.sampleCov.rank,
          M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u₀ / 2 →
            (1 / 1156 : ℝ) * (M.optLam / M.posEigenvalues i ^ 2) ≤
              (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
                ((1 - η * M.posEigenvalues i) ^ m -
                  M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 := by
        intro i hi
        have hsi_le1 : M.posEigenvalues i ≤ 1 := by
          rw [heig i]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le)
            (Nat.cast_nonneg _))
        exact exp_decay_pointwise_lt hlam0 hη0 hi.1 hi.2 hsi_le1 (by linarith) hηs1_lt hη1 hm_lt
      have hlow_coeff : (1 / 2 : ℝ) ≤ 1 - 4 * Real.exp (2 * ρ) * M.optLam ^ 2 / u₀ ^ 2 := by
        have hC695 := expDecayC_gt_mul_exp (ρ := ρ)
        have hid : 4 * Real.exp (2 * ρ) * M.optLam ^ 2 / u₀ ^ 2 =
            16 * (Real.exp ρ / expDecayC ρ) ^ 2 := by
          dsimp [u₀]; rw [show 2 * ρ = ρ + ρ by ring, Real.exp_add]; field_simp; ring
        have hrat : Real.exp ρ / expDecayC ρ ≤ 1 / 695 := by
          rw [div_le_div_iff₀ hC_pos (by norm_num)]; linarith
        have hsq : (Real.exp ρ / expDecayC ρ) ^ 2 ≤ 1 / 483025 :=
          (pow_le_pow_left₀ (by positivity) hrat 2).trans_eq (by norm_num)
        rw [hid]; linarith
      have hsum_gd_lb :
          (1 / 2312 : ℝ) / (d * (Real.exp (2 * ρ) - 1)) ≤
            (M.optLam / d) * ∑ i : Fin M.sampleCov.rank,
              (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
                ((1 - η * M.posEigenvalues i) ^ m -
                  M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 := by
        have hlow := exp_decay_low_sum_ge M.sampleCov.rank hρ hlam0 hrank hu₀_gt.le (by linarith)
        simp_rw [← heig] at hlow
        have hlow_half : (1 / 2 : ℝ) / (M.optLam ^ 2 * (Real.exp (2 * ρ) - 1)) ≤
            ∑ i : Fin M.sampleCov.rank,
              if M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u₀ / 2 then
                (M.posEigenvalues i)⁻¹ ^ 2 else 0 :=
          le_trans (div_le_div_of_nonneg_right hlow_coeff (by positivity)) hlow
        have hsum1 : ∑ i : Fin M.sampleCov.rank,
            (if M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u₀ / 2 then
              (1 / 1156 : ℝ) * (M.optLam / M.posEigenvalues i ^ 2) else 0) ≤
            ∑ i : Fin M.sampleCov.rank,
              (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
                ((1 - η * M.posEigenvalues i) ^ m -
                  M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with hmem
          · exact hpt i hmem
          · have hsi := M.posEigenvalues_pos i; positivity
        have hsum2 : ∑ i : Fin M.sampleCov.rank,
            (if M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u₀ / 2 then
              (1 / 1156 : ℝ) * (M.optLam / M.posEigenvalues i ^ 2) else 0) =
            (1 / 1156 : ℝ) * M.optLam * ∑ i : Fin M.sampleCov.rank,
              (if M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u₀ / 2 then
                (M.posEigenvalues i)⁻¹ ^ 2 else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        calc (1 / 2312 : ℝ) / (d * (Real.exp (2 * ρ) - 1))
            = (M.optLam / d) * ((1 / 1156 : ℝ) * M.optLam *
                ((1 / 2 : ℝ) / (M.optLam ^ 2 * (Real.exp (2 * ρ) - 1)))) := by
              field_simp; ring
          _ ≤ (M.optLam / d) * ((1 / 1156 : ℝ) * M.optLam * ∑ i : Fin M.sampleCov.rank,
                (if M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u₀ / 2 then
                  (M.posEigenvalues i)⁻¹ ^ 2 else 0)) := by gcongr
          _ = (M.optLam / d) * ∑ i : Fin M.sampleCov.rank,
                (if M.optLam < M.posEigenvalues i ∧ M.posEigenvalues i ≤ u₀ / 2 then
                  (1 / 1156 : ℝ) * (M.optLam / M.posEigenvalues i ^ 2) else 0) := by
              rw [← hsum2]
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum1 (by positivity)
      have hdiv := div_le_div₀ (le_trans (by positivity) hsum_gd_lb) hsum_gd_lb hridge_pos
        hridge_ub2
      refine le_trans ?_ hdiv
      have hid : ((1 / 2312 : ℝ) / (d * (Real.exp (2 * ρ) - 1))) /
          (4 * min (1 - eps) eps ^ 2 * (δ ^ 2 / d) *
            ((3 * (1 + Real.exp (2 * ρ)) / (Real.exp (2 * ρ) - 1)) / M.optLam ^ 2)) =
          ((1 / 27744 : ℝ) / (1 + Real.exp (2 * ρ))) * (1 / min (1 - eps) eps ^ 2) *
            (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) * (M.optLam * k / (1 - lamMin)) ^ 2 := by
        have h1mlam : 1 - lamMin ≠ 0 := (sub_pos.mpr hlamMin_lt1).ne'
        have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        rw [hδ_def]; field_simp; ring
      rw [hid, expComparisonConst_eq]
      have hC_sq : 695 ^ 2 ≤ expDecayC ρ ^ 2 := pow_le_pow_left₀ (by norm_num) hC_gt695.le 2
      have hpre_le : (1 - Real.exp (-(1 / 64 : ℝ))) /
            (128 * (1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2) ≤
          ((1 / 27744 : ℝ) / (1 + Real.exp (2 * ρ))) * (3 / 4 : ℝ) := by
        have hc64 := c64_le
        have h1 : (1 - Real.exp (-(1 / 64 : ℝ))) / (128 * expDecayC ρ ^ 2) ≤
            (1 / 64 : ℝ) / (128 * 695 ^ 2) :=
          div_le_div₀ (by positivity) hc64 (by positivity) (by linarith)
        have h2 : (1 / 64 : ℝ) / (128 * 695 ^ 2) ≤ (3 / 4 : ℝ) / 27744 := by norm_num
        have h3 := div_le_div_of_nonneg_right (h1.trans h2)
          (by positivity : 0 ≤ 1 + Real.exp (2 * ρ))
        have hden_ne : 1 + Real.exp (2 * ρ) ≠ 0 := by positivity
        have hl : (1 - Real.exp (-(1 / 64 : ℝ))) /
              (128 * (1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2) =
            (1 - Real.exp (-(1 / 64 : ℝ))) / (128 * expDecayC ρ ^ 2) /
              (1 + Real.exp (2 * ρ)) := by field_simp
        have hr : ((1 / 27744 : ℝ) / (1 + Real.exp (2 * ρ))) * (3 / 4 : ℝ) =
            (3 / 4 : ℝ) / 27744 / (1 + Real.exp (2 * ρ)) := by field_simp
        rw [hl, hr]; exact h3
      calc ((1 - Real.exp (-(1 / 64 : ℝ))) /
              (128 * (1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2) / min (1 - eps) eps ^ 2) *
            (M.optLam * k / (1 - lamMin)) ^ 2
          = ((1 - Real.exp (-(1 / 64 : ℝ))) /
              (128 * (1 + Real.exp (2 * ρ)) * expDecayC ρ ^ 2)) *
              ((1 / min (1 - eps) eps ^ 2) * (M.optLam * k / (1 - lamMin)) ^ 2) := by ring
        _ ≤ (((1 / 27744 : ℝ) / (1 + Real.exp (2 * ρ))) * (3 / 4 : ℝ)) *
              ((1 / min (1 - eps) eps ^ 2) * (M.optLam * k / (1 - lamMin)) ^ 2) :=
            mul_le_mul_of_nonneg_right hpre_le (by positivity)
        _ ≤ (((1 / 27744 : ℝ) / (1 + Real.exp (2 * ρ))) *
              (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2)) *
              ((1 / min (1 - eps) eps ^ 2) * (M.optLam * k / (1 - lamMin)) ^ 2) := by
            gcongr
        _ = _ := by ring

end ExponentialComparison

end Papers.arxiv_2108_11872
