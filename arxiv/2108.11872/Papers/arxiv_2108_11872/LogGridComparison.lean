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

public import Papers.arxiv_2108_11872.SlowDecay

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Slow Power-Law Decay: Gradient Descent vs. Logarithmic-Grid Ridge Regression

Two-sided discretization bounds for logarithmic-grid ridge regression across all interior intervals
(`0 ≤ j ≤ k - 2`) and finite-sample relative sub-optimality bounds against fixed-stepsize gradient
descent under slow power-law eigenvalue decay $s_i = i^{-\alpha}$ with $\alpha \in (0, 1)$.

## Main declarations

- `Papers.arxiv_2108_11872.log_ridge_discretization_bounds_two_le`
- `Papers.arxiv_2108_11872.exists_logGrid_coords_of_not_mem`,
  `Papers.arxiv_2108_11872.exists_gd_frac_of_not_mem`
- `Papers.arxiv_2108_11872.slowDecayLogGridUpperThreshold`,
  `Papers.arxiv_2108_11872.slowDecayLogGridRankThreshold`,
  `Papers.arxiv_2108_11872.one_lt_slowDecayLogGridRankThreshold`
- `Papers.arxiv_2108_11872.relSuboptimality_slow_decay_log_grid_upper`,
  `Papers.arxiv_2108_11872.relSuboptimality_slow_decay_log_grid_lower`,
  `Papers.arxiv_2108_11872.relSuboptimality_slow_decay_log_grid`,
  `Papers.arxiv_2108_11872.relSuboptimality_slow_decay_log_grid_of_not_mem`

## Source correspondence

- Appendix A.2 and Appendix B.9 (`thm:log-ridgeVsGD`).

## Formalization Notes

- Uses the sharp `1/36 * min eps (1 - eps) ^ 2` lower bound and `2` upper-bound prefactor from
  `Papers/arxiv_2108_11872/IndividualRidge.lean` (see errata documented there).
- Retains the fractional-part factor $\min\{1 - \kappa, \kappa\}^2$ in the lower bound for
  `thm:log-ridgeVsGD`; `log_grid_uniform_lower_counterexample` in
  `Papers/arxiv_2108_11872/LogGridCounterexample.lean` proves that this factor cannot be absorbed
  into a constant independent of $d, n, \sigma, k$.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2108_11872

/-! ### Logarithmic Ridge Grid Discretization Across All Interior Intervals -/

private lemma exp_small_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    Real.exp u ≤ 3 / 2 ∧ (Real.exp u - 1) ^ 2 ≤ 2 * u ^ 2 ∧
      u ≤ Real.exp u - 1 ∧ u / 3 ≤ 1 - Real.exp (-u) := by
  have hexp_le : Real.exp u ≤ 3 / 2 :=
    (Real.exp_bound_div_one_sub_of_interval hu0 (by linarith)).trans
      (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hexp_sub_le : Real.exp u - 1 ≤ (67 / 54 : ℝ) * u := by
    have hb := Real.exp_bound' hu0 (by linarith : u ≤ 1) (by norm_num : 0 < 3)
    have hs : (∑ m ∈ Finset.range 3, u ^ m / m.factorial) = 1 + u + u ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hs, show u ^ 3 * ((3 : ℕ) + 1) / ((Nat.factorial 3 : ℝ) * (3 : ℕ)) =
      (2 / 9 : ℝ) * u ^ 3 by norm_num [Nat.factorial]; ring] at hb
    nlinarith
  have hsq : (Real.exp u - 1) ^ 2 ≤ 2 * u ^ 2 := by
    have h1 : (Real.exp u - 1) ^ 2 ≤ ((67 / 54 : ℝ) * u) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp hu0)) hexp_sub_le 2
    nlinarith
  have hlow_sub : u / 3 ≤ 1 - Real.exp (-u) := by
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    rw [Real.exp_neg, ← one_div, one_sub_div hexp_pos.ne', div_le_div_iff₀ (by norm_num) hexp_pos]
    nlinarith [Real.add_one_le_exp u]
  exact ⟨hexp_le, hsq, by linarith [Real.add_one_le_exp u], hlow_sub⟩

private lemma ridgeTerm_log_right_bounds {optLam δ eps s : ℝ}
    (hopt : 0 < optLam) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (heps0 : 0 < eps) (heps1 : eps < 1) (hs : 0 < s) :
    (1 / 36 : ℝ) * min eps (1 - eps) ^ 2 *
        (optLam * (δ ^ 2 * ((s * optLam) / (optLam + s) ^ 3))) ≤
      ridgeTerm s optLam (optLam * Real.exp (eps * δ)) ∧
    ridgeTerm s optLam (optLam * Real.exp (eps * δ)) ≤
      2 * eps ^ 2 * (optLam * (δ ^ 2 * ((s * optLam) / (optLam + s) ^ 3))) := by
  set u : ℝ := eps * δ; have hu0 : 0 ≤ u := by positivity
  obtain ⟨hexp_le, hsq_ub, hle_exp_sub, _⟩ := exp_small_bounds hu0 (by nlinarith)
  have hexp_ge : 1 ≤ Real.exp u := Real.one_le_exp hu0
  have hmin_sq : min eps (1 - eps) ^ 2 ≤ eps ^ 2 :=
    pow_le_pow_left₀ (le_min heps0.le (sub_nonneg.mpr heps1.le)) (min_le_left _ _) 2
  rw [show optLam * (δ ^ 2 * ((s * optLam) / (optLam + s) ^ 3)) =
        s * optLam ^ 2 * δ ^ 2 / (optLam + s) ^ 3 by ring, ridgeTerm_apply,
    show s * (optLam * Real.exp u - optLam) ^ 2 = s * optLam ^ 2 * (Real.exp u - 1) ^ 2 by ring]
  refine ⟨?_, ?_⟩
  · have hden : (optLam * Real.exp u + s) ^ 2 * (optLam + s) ≤ 4 * (optLam + s) ^ 3 := by
      have h1 : (optLam * Real.exp u + s) ^ 2 ≤ (2 * (optLam + s)) ^ 2 := by gcongr; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ optLam + s)]
    have hnum : eps ^ 2 * δ ^ 2 ≤ (Real.exp u - 1) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hu0 hle_exp_sub 2
    calc (1 / 36 : ℝ) * min eps (1 - eps) ^ 2 * (s * optLam ^ 2 * δ ^ 2 / (optLam + s) ^ 3)
        ≤ (1 / 4 : ℝ) * eps ^ 2 * (s * optLam ^ 2 * δ ^ 2 / (optLam + s) ^ 3) := by
          gcongr; nlinarith
      _ = s * optLam ^ 2 * (eps ^ 2 * δ ^ 2) / (4 * (optLam + s) ^ 3) := by
          have : optLam + s ≠ 0 := by linarith
          field_simp
      _ ≤ s * optLam ^ 2 * (Real.exp u - 1) ^ 2 /
            ((optLam * Real.exp u + s) ^ 2 * (optLam + s)) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
  · have hden : (optLam + s) ^ 3 ≤ (optLam * Real.exp u + s) ^ 2 * (optLam + s) := by
      have h1 : (optLam + s) ^ 2 ≤ (optLam * Real.exp u + s) ^ 2 := by gcongr; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ optLam + s)]
    calc s * optLam ^ 2 * (Real.exp u - 1) ^ 2 / ((optLam * Real.exp u + s) ^ 2 * (optLam + s))
        ≤ s * optLam ^ 2 * (2 * (eps ^ 2 * δ ^ 2)) / (optLam + s) ^ 3 :=
          div_le_div₀ (by positivity)
            (by gcongr; exact hsq_ub.trans_eq (by dsimp [u]; ring)) (by positivity) hden
      _ = 2 * eps ^ 2 * (s * optLam ^ 2 * δ ^ 2 / (optLam + s) ^ 3) := by ring

private lemma ridgeTerm_log_left_bounds {optLam δ eps s : ℝ}
    (hopt : 0 < optLam) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (heps0 : 0 < eps) (heps1 : eps < 1) (hs : 0 < s) :
    (1 / 36 : ℝ) * min eps (1 - eps) ^ 2 *
        (optLam * (δ ^ 2 * ((s * optLam) / (optLam + s) ^ 3))) ≤
      ridgeTerm s optLam (optLam * Real.exp (-((1 - eps) * δ))) ∧
    ridgeTerm s optLam (optLam * Real.exp (-((1 - eps) * δ))) ≤
      2 * (1 - eps) ^ 2 * (optLam * (δ ^ 2 * ((s * optLam) / (optLam + s) ^ 3))) := by
  set u : ℝ := (1 - eps) * δ; have hu0 : 0 ≤ u := by positivity
  obtain ⟨_, hsq_ub, _, hlow_sub⟩ := exp_small_bounds hu0 (by nlinarith)
  have hneg_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hmin_sq : min eps (1 - eps) ^ 2 ≤ (1 - eps) ^ 2 :=
    pow_le_pow_left₀ (le_min heps0.le (sub_nonneg.mpr heps1.le)) (min_le_right _ _) 2
  rw [show optLam * (δ ^ 2 * ((s * optLam) / (optLam + s) ^ 3)) =
        s * optLam ^ 2 * δ ^ 2 / (optLam + s) ^ 3 by ring, ridgeTerm_apply,
    show s * (optLam * Real.exp (-u) - optLam) ^ 2 =
        s * optLam ^ 2 * (1 - Real.exp (-u)) ^ 2 by ring]
  refine ⟨?_, ?_⟩
  · have hden : (optLam * Real.exp (-u) + s) ^ 2 * (optLam + s) ≤ (optLam + s) ^ 3 := by
      have h1 : (optLam * Real.exp (-u) + s) ^ 2 ≤ (optLam + s) ^ 2 := by gcongr; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ optLam + s)]
    have hnum : (1 / 9 : ℝ) * ((1 - eps) ^ 2 * δ ^ 2) ≤ (1 - Real.exp (-u)) ^ 2 :=
      (show (1 / 9 : ℝ) * ((1 - eps) ^ 2 * δ ^ 2) = (u / 3) ^ 2 by dsimp [u]; ring) ▸
        pow_le_pow_left₀ (by positivity) hlow_sub 2
    calc (1 / 36 : ℝ) * min eps (1 - eps) ^ 2 * (s * optLam ^ 2 * δ ^ 2 / (optLam + s) ^ 3)
        ≤ (1 / 9 : ℝ) * (1 - eps) ^ 2 * (s * optLam ^ 2 * δ ^ 2 / (optLam + s) ^ 3) := by
          gcongr; nlinarith
      _ = s * optLam ^ 2 * ((1 / 9 : ℝ) * ((1 - eps) ^ 2 * δ ^ 2)) / (optLam + s) ^ 3 := by ring
      _ ≤ s * optLam ^ 2 * (1 - Real.exp (-u)) ^ 2 /
            ((optLam * Real.exp (-u) + s) ^ 2 * (optLam + s)) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
  · have hden : Real.exp (-u) ^ 2 * (optLam + s) ^ 3 ≤
        (optLam * Real.exp (-u) + s) ^ 2 * (optLam + s) := by
      have h1 : (Real.exp (-u) * (optLam + s)) ^ 2 ≤ (optLam * Real.exp (-u) + s) ^ 2 := by
        gcongr; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ optLam + s)]
    have hrat : s * optLam ^ 2 * (1 - Real.exp (-u)) ^ 2 / (Real.exp (-u) ^ 2 * (optLam + s) ^ 3) =
        s * optLam ^ 2 * (Real.exp u - 1) ^ 2 / (optLam + s) ^ 3 := by
      have h1 : Real.exp (-u) ≠ 0 := (Real.exp_pos (-u)).ne'
      have h2 : optLam + s ≠ 0 := by linarith
      rw [Real.exp_neg]; field_simp
    calc s * optLam ^ 2 * (1 - Real.exp (-u)) ^ 2 /
          ((optLam * Real.exp (-u) + s) ^ 2 * (optLam + s))
        ≤ s * optLam ^ 2 * (1 - Real.exp (-u)) ^ 2 / (Real.exp (-u) ^ 2 * (optLam + s) ^ 3) :=
          div_le_div₀ (by positivity) le_rfl (by positivity) hden
      _ = s * optLam ^ 2 * (Real.exp u - 1) ^ 2 / (optLam + s) ^ 3 := hrat
      _ ≤ s * optLam ^ 2 * (2 * ((1 - eps) ^ 2 * δ ^ 2)) / (optLam + s) ^ 3 := by
          gcongr; exact hsq_ub.trans_eq (by dsimp [u]; ring)
      _ = 2 * (1 - eps) ^ 2 * (s * optLam ^ 2 * δ ^ 2 / (optLam + s) ^ 3) := by ring

section DiscretizationTwoLe

variable {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]

private lemma ridgeShrinker_le_of_pt (M : LinearRegressionModel n d Ω) {lamMin lam c : ℝ} {k : ℕ}
    (hlam : 0 ≤ lam) (hψ : M.ψ = 1)
    (hpt : ∀ s > 0, ridgeTerm s M.optLam lam ≤
      c * (M.optLam * logRidgeErrorFun lamMin M.optLam k s)) :
    M.excessRisk (M.spectralShrinker (ridgeShrinker lam)) ≤
      c * M.optLam *
        ∫ s, logRidgeErrorFun lamMin M.optLam k s ∂(M.spectralMeasure : Measure ℝ) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [M.excessRisk_ridgeShrinker lam hlam, mul_assoc c M.optLam,
    M.integral_spectralMeasure_of_zero_eq_zero (logRidgeErrorFun_zero lamMin M.optLam k), hψ]
  simp_rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
  have h := hpt (M.posEigenvalues i) (M.posEigenvalues_pos i); rw [ridgeTerm_apply] at h
  calc (1 / (d : ℝ)) * ((M.posEigenvalues i * (lam - M.optLam) ^ 2) /
        ((lam + M.posEigenvalues i) ^ 2 * (M.optLam + M.posEigenvalues i)))
      ≤ (1 / (d : ℝ)) *
          (c * (M.optLam * logRidgeErrorFun lamMin M.optLam k (M.posEigenvalues i))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = c * (M.optLam * ((d : ℝ)⁻¹ * logRidgeErrorFun lamMin M.optLam k (M.posEigenvalues i))) :=
        by ring

private lemma le_ridgeShrinker_of_pt (M : LinearRegressionModel n d Ω) {lamMin lam c : ℝ} {k : ℕ}
    (hlam : 0 ≤ lam) (hψ : M.ψ = 1)
    (hpt : ∀ s > 0, c * (M.optLam * logRidgeErrorFun lamMin M.optLam k s) ≤
      ridgeTerm s M.optLam lam) :
    c * M.optLam * ∫ s, logRidgeErrorFun lamMin M.optLam k s ∂(M.spectralMeasure : Measure ℝ) ≤
      M.excessRisk (M.spectralShrinker (ridgeShrinker lam)) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [M.excessRisk_ridgeShrinker lam hlam, mul_assoc c M.optLam,
    M.integral_spectralMeasure_of_zero_eq_zero (logRidgeErrorFun_zero lamMin M.optLam k), hψ]
  simp_rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
  have h := hpt (M.posEigenvalues i) (M.posEigenvalues_pos i); rw [ridgeTerm_apply] at h
  calc c * (M.optLam * ((d : ℝ)⁻¹ * logRidgeErrorFun lamMin M.optLam k (M.posEigenvalues i)))
      = (1 / (d : ℝ)) *
          (c * (M.optLam * logRidgeErrorFun lamMin M.optLam k (M.posEigenvalues i))) := by ring
    _ ≤ (1 / (d : ℝ)) * ((M.posEigenvalues i * (lam - M.optLam) ^ 2) /
          ((lam + M.posEigenvalues i) ^ 2 * (M.optLam + M.posEigenvalues i))) :=
        mul_le_mul_of_nonneg_left h (by positivity)

private lemma log_ridge_grid_reduction_two_le
    (M : LinearRegressionModel n d Ω) {lamMin eps : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hlamMin0 : 0 < lamMin) (hlamMin1 : lamMin < 1)
    (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : M.optLam =
      Real.exp (-(((j : ℝ) + eps) * (Real.log (1 / lamMin) / (k - 1 : ℝ))))) :
    M.classExcessRisk (logRidgeGrid lamMin k) =
      min (M.excessRisk (M.spectralShrinker (ridgeShrinker
          (M.optLam * Real.exp (-((1 - eps) * (Real.log (1 / lamMin) / (k - 1 : ℝ))))))))
        (M.excessRisk (M.spectralShrinker (ridgeShrinker
          (M.optLam * Real.exp (eps * (Real.log (1 / lamMin) / (k - 1 : ℝ))))))) := by
  classical
  set δ : ℝ := Real.log (1 / lamMin) / (k - 1 : ℝ)
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k - 1 : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (1 / lamMin) := Real.log_pos (one_lt_one_div hlamMin0 hlamMin1)
  have hδ_pos : 0 < δ := div_pos hlog_pos hk1_pos
  have hlam1_eq : logRidgeGridLam lamMin k (j + 1) = M.optLam * Real.exp (-((1 - eps) * δ)) := by
    rw [logRidgeGridLam_apply, hopt_eq, ← Real.exp_add]
    congr 1; rw [Nat.cast_add, Nat.cast_one]; dsimp [δ]; ring
  have hlam2_eq : logRidgeGridLam lamMin k j = M.optLam * Real.exp (eps * δ) := by
    rw [logRidgeGridLam_apply, hopt_eq, ← Real.exp_add]; congr 1; dsimp [δ]; ring
  set C : Finset (ℝ → ℝ) := logRidgeGrid lamMin k
  have hC : C.Nonempty := logRidgeGrid_nonempty lamMin (by omega)
  have hmem_lam : ∀ m < k, ridgeShrinker (logRidgeGridLam lamMin k m) ∈ C := fun m hm => by
    change ridgeShrinker (logRidgeGridLam lamMin k m) ∈
      @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
        (fun i : ℕ => ridgeShrinker (logRidgeGridLam lamMin k i)) (Finset.range k)
    exact (@Finset.mem_image ℕ (ℝ → ℝ) (Classical.decEq _) _ _ _).mpr
      ⟨m, Finset.mem_range.mpr hm, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [M.classExcessRisk_eq_min' C hC]
    exact le_min
      (hlam1_eq ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ (hmem_lam (j + 1) (by omega))))
      (hlam2_eq ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ (hmem_lam j (by omega))))
  · rw [M.le_classExcessRisk_iff C hC]; intro Φ hΦ
    change Φ ∈ @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
      (fun i : ℕ => ridgeShrinker (logRidgeGridLam lamMin k i)) (Finset.range k) at hΦ
    obtain ⟨m, _, rfl⟩ := (@Finset.mem_image ℕ (ℝ → ℝ) (Classical.decEq _) _ _ _).mp hΦ
    rcases le_or_gt m j with hmj | hjm
    · refine (min_le_right _ _).trans ?_; rw [← hlam2_eq]
      have hexp : 1 ≤ Real.exp (eps * δ) := Real.one_le_exp (by positivity)
      refine M.excessRisk_ridgeShrinker_mono_right (by rw [hlam2_eq]; nlinarith [M.optLam_pos]) ?_
      rw [logRidgeGridLam_apply, logRidgeGridLam_apply, Real.exp_le_exp]
      exact neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmj) hlog_pos.le) hk1_pos.le)
    · refine (min_le_left _ _).trans ?_; rw [← hlam1_eq]
      have hexp : Real.exp (-((1 - eps) * δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      refine M.excessRisk_ridgeShrinker_mono_left (Real.exp_pos _).le ?_
        (by rw [hlam1_eq]; nlinarith [M.optLam_pos])
      rw [logRidgeGridLam_apply, logRidgeGridLam_apply, Real.exp_le_exp]
      exact neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : j + 1 ≤ m)) hlog_pos.le)
        hk1_pos.le)

/-- Two-sided excess-risk discretization bounds for ridge regression on a logarithmic grid
$\mathcal{C}^{\log\text{-Ridge}}(\lambda_{\min}, k)$ across all interior intervals
$0 \le j \le k - 2$. -/
theorem log_ridge_discretization_bounds_two_le
    (M : LinearRegressionModel n d Ω) {lamMin eps : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hlamMin0 : 0 < lamMin) (hlamMin1 : lamMin < 1)
    (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : M.optLam =
      Real.exp (-(((j : ℝ) + eps) * (Real.log (1 / lamMin) / (k - 1 : ℝ)))))
    (hk_log : 1 + 3 * Real.log (1 / lamMin) ≤ (k : ℝ)) (hψ : M.ψ = 1) :
    (1 / 36 : ℝ) * min eps (1 - eps) ^ 2 * M.optLam *
        ∫ s, logRidgeErrorFun lamMin M.optLam k s ∂(M.spectralMeasure : Measure ℝ) ≤
      M.classExcessRisk (logRidgeGrid lamMin k) ∧
    M.classExcessRisk (logRidgeGrid lamMin k) ≤
      2 * min eps (1 - eps) ^ 2 * M.optLam *
        ∫ s, logRidgeErrorFun lamMin M.optLam k s ∂(M.spectralMeasure : Measure ℝ) := by
  set δ : ℝ := Real.log (1 / lamMin) / (k - 1 : ℝ)
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k - 1 : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (1 / lamMin) := Real.log_pos (one_lt_one_div hlamMin0 hlamMin1)
  have hδ0 : 0 < δ := div_pos hlog_pos hk1_pos
  have hδ1 : δ ≤ 1 / 3 := by dsimp [δ]; rw [div_le_div_iff₀ hk1_pos (by norm_num)]; linarith
  have hred := log_ridge_grid_reduction_two_le M hk hlamMin0 hlamMin1 hj heps0 heps1 hopt_eq
  refine ⟨?_, ?_⟩
  · rw [hred]
    exact le_min
      (le_ridgeShrinker_of_pt M (mul_nonneg M.optLam_pos.le (Real.exp_pos _).le) hψ fun s hs =>
        (logRidgeErrorFun_apply _ _ _ _).symm ▸
          (ridgeTerm_log_left_bounds M.optLam_pos hδ0 hδ1 heps0 heps1 hs).1)
      (le_ridgeShrinker_of_pt M (mul_nonneg M.optLam_pos.le (Real.exp_pos _).le) hψ fun s hs =>
        (logRidgeErrorFun_apply _ _ _ _).symm ▸
          (ridgeTerm_log_right_bounds M.optLam_pos hδ0 hδ1 heps0 heps1 hs).1)
  · rw [hred]; rcases le_or_gt eps (1 - eps) with heps | heps
    · rw [min_eq_left heps]
      exact (min_le_right _ _).trans (ridgeShrinker_le_of_pt M
        (mul_nonneg M.optLam_pos.le (Real.exp_pos _).le) hψ fun s hs =>
          (logRidgeErrorFun_apply _ _ _ _).symm ▸
            (ridgeTerm_log_right_bounds M.optLam_pos hδ0 hδ1 heps0 heps1 hs).2)
    · rw [min_eq_right heps.le]
      exact (min_le_left _ _).trans (ridgeShrinker_le_of_pt M
        (mul_nonneg M.optLam_pos.le (Real.exp_pos _).le) hψ fun s hs =>
          (logRidgeErrorFun_apply _ _ _ _).symm ▸
            (ridgeTerm_log_left_bounds M.optLam_pos hδ0 hδ1 heps0 heps1 hs).2)

end DiscretizationTwoLe

/-! ### Grid Avoidance Helpers and Threshold Definitions -/

section GridAvoidanceAndThresholds

variable {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]

private lemma logGrid_params_of_sigma
    (M : LinearRegressionModel n d Ω) {lamMin σMin : ℝ} {k : ℕ}
    (hσMin0 : 0 < σMin) (hσMin_lt : σMin < M.σ / Real.sqrt 2)
    (hlamMin_def : lamMin = σMin ^ 2 * (d : ℝ) / (n : ℝ))
    (hoptLam_le : M.optLam ≤ 1) (hk_ge : 3 / lamMin ≤ (k : ℝ)) (hψ : M.ψ = 1) :
    0 < lamMin ∧ lamMin < M.optLam / 2 ∧ lamMin < 1 / 2 ∧
      2 ≤ k ∧ 2 / (k : ℝ) < lamMin ∧ 1 + 3 * Real.log (1 / lamMin) ≤ (k : ℝ) ∧
      Real.log (1 / lamMin) = Real.log ((n : ℝ) / ((d : ℝ) * σMin ^ 2)) ∧
      M.optLam / lamMin = M.σ ^ 2 / σMin ^ 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hlamMin0 : 0 < lamMin := by rw [hlamMin_def]; positivity
  have hσMin_sq : σMin ^ 2 < M.σ ^ 2 / 2 := by
    have hsq : σMin ^ 2 < (M.σ / Real.sqrt 2) ^ 2 := by gcongr
    rwa [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hopt_eq : M.optLam = M.σ ^ 2 * (d : ℝ) / (n : ℝ) := by rw [M.optLam_def, hψ, one_mul]
  have hlamMin_half : lamMin < M.optLam / 2 := by
    rw [hlamMin_def, hopt_eq, show M.σ ^ 2 * (d : ℝ) / (n : ℝ) / 2 =
        (M.σ ^ 2 / 2) * (d : ℝ) / (n : ℝ) by ring]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hσMin_sq hd0) hn0
  have hlamMin_half1 : lamMin < 1 / 2 := hlamMin_half.trans_le (by linarith)
  have hk_gt6 : (6 : ℝ) < (k : ℝ) :=
    lt_of_lt_of_le (by rw [lt_div_iff₀ hlamMin0]; linarith) hk_ge
  have hk2 : 2 ≤ k := Nat.le_of_lt (Nat.cast_lt.mp (by linarith : (2 : ℝ) < k))
  have hk0 : (0 : ℝ) < k := by positivity
  have hlamMin_gt : 2 / (k : ℝ) < lamMin := by
    have h1 : (3 : ℝ) ≤ (k : ℝ) * lamMin := (div_le_iff₀ hlamMin0).mp hk_ge
    rw [div_lt_iff₀ hk0]; linarith
  have hlog_le : 1 + 3 * Real.log (1 / lamMin) ≤ (k : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hlamMin0)
    have hmul : 3 * (1 / lamMin) = 3 / lamMin := by ring
    linarith
  refine ⟨hlamMin0, hlamMin_half, hlamMin_half1, hk2, hlamMin_gt, hlog_le, ?_, ?_⟩
  · congr 1; rw [hlamMin_def]; field_simp
  · rw [hopt_eq, hlamMin_def]; field_simp

/-- Existence of interior logarithmic-grid coordinates `j ≤ k - 2` and `eps ∈ (0, 1)` when
`M.optLam` avoids the grid points `logRidgeGridLam lamMin k`. -/
theorem exists_logGrid_coords_of_not_mem
    (M : LinearRegressionModel n d Ω) {lamMin σMin : ℝ} {k : ℕ}
    (hσMin0 : 0 < σMin) (hσMin_lt : σMin < M.σ / Real.sqrt 2)
    (hlamMin_def : lamMin = σMin ^ 2 * (d : ℝ) / (n : ℝ))
    (hoptLam_le : M.optLam ≤ 1) (hk_ge : 3 / lamMin ≤ (k : ℝ))
    (hψ : M.ψ = 1)
    (hnot_mem : M.optLam ∉ (Finset.range k).image (logRidgeGridLam lamMin k)) :
    2 ≤ k ∧ lamMin ≤ M.optLam / 2 ∧ M.optLam / 2 < 1 ∧
      1 + 3 * Real.log (1 / lamMin) ≤ (k : ℝ) ∧
      ∃ j ≤ k - 2, ∃ eps ∈ Set.Ioo (0 : ℝ) 1,
        Real.log M.optLam = -((j + eps) * (Real.log (1 / lamMin) / (k - 1 : ℝ))) ∧
        M.optLam = Real.exp (-((j + eps) * (Real.log (1 / lamMin) / (k - 1 : ℝ)))) := by
  obtain ⟨hlamMin0, hlamMin_half, hlamMin_half1, hk2, _, hlog_le, _, _⟩ :=
    logGrid_params_of_sigma M hσMin0 hσMin_lt hlamMin_def hoptLam_le hk_ge hψ
  refine ⟨hk2, hlamMin_half.le, by linarith, hlog_le, ?_⟩
  have hlamMin1 : lamMin < 1 := hlamMin_half1.trans (by norm_num)
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk1_pos : (0 : ℝ) < (k - 1 : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (1 / lamMin) := Real.log_pos (one_lt_one_div hlamMin0 hlamMin1)
  set δ : ℝ := Real.log (1 / lamMin) / (k - 1 : ℝ)
  have hδ_pos : 0 < δ := div_pos hlog_pos hk1_pos
  set x : ℝ := -Real.log M.optLam / δ
  have hx0 : 0 ≤ x :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos M.optLam_pos.le hoptLam_le)) hδ_pos.le
  have hx_lt : x < (k - 1 : ℝ) := by
    have hlog_lt : Real.log lamMin < Real.log M.optLam :=
      Real.log_lt_log hlamMin0 (hlamMin_half.trans (by linarith [M.optLam_pos]))
    have hneg_lt : -Real.log M.optLam < Real.log (1 / lamMin) := by
      rw [one_div, Real.log_inv]; linarith
    have hprod : Real.log (1 / lamMin) = (k - 1 : ℝ) * δ := by dsimp [δ]; field_simp
    dsimp [x]; rw [div_lt_iff₀ hδ_pos]; linarith
  set j : ℕ := Nat.floor x
  have hj_le_x : (j : ℝ) ≤ x := Nat.floor_le hx0
  have hx_lt_j1 : x < (j : ℝ) + 1 := Nat.lt_floor_add_one x
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hj_lt_k1 : j < k - 1 :=
    Nat.cast_lt.mp (by rw [hk1_cast]; exact hj_le_x.trans_lt hx_lt)
  set eps : ℝ := x - (j : ℝ)
  have heps_pos : 0 < eps := by
    refine lt_of_le_of_ne (sub_nonneg.mpr hj_le_x) fun h0 => hnot_mem ?_
    have hxj : x = (j : ℝ) := by dsimp [eps] at h0; linarith
    have hlog_opt : Real.log M.optLam = -((j : ℝ) * Real.log (1 / lamMin) / (k - 1 : ℝ)) := by
      have hmul : -Real.log M.optLam = x * δ := by dsimp [x]; field_simp
      rw [hxj] at hmul; dsimp [δ] at hmul
      linarith [mul_div_assoc (j : ℝ) (Real.log (1 / lamMin)) ((k : ℝ) - 1)]
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    rw [logRidgeGridLam_apply, ← hlog_opt, Real.exp_log M.optLam_pos]
  have hlog_eq : Real.log M.optLam = -((j + eps) * δ) := by
    have hj_eps : (j : ℝ) + eps = x := by dsimp [eps]; ring
    rw [hj_eps]; dsimp [x]; field_simp
  exact ⟨j, by omega, eps, ⟨heps_pos, by dsimp [eps]; linarith⟩, hlog_eq,
    by rw [← hlog_eq, Real.exp_log M.optLam_pos]⟩

/-- Existence of an integer part `ℓ : ℤ` and fractional part `κ ∈ (0, 1)` for `(η * M.optLam)⁻¹`
when `η = (k * lamMin)⁻¹`, `0 < lamMin < M.optLam`, and `(k * lamMin / M.optLam) ∉ {0, ..., k - 1}`.
-/
theorem exists_gd_frac_of_not_mem
    (M : LinearRegressionModel n d Ω) {lamMin η : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hlamMin0 : 0 < lamMin) (hlamMin_lt : lamMin < M.optLam)
    (hη_def : η = (k * lamMin)⁻¹)
    (hnot_nat : ∀ m : ℕ, m < k → (k : ℝ) * lamMin / M.optLam ≠ (m : ℝ)) :
    ∃ ℓ : ℤ, ∃ κ ∈ Set.Ioo (0 : ℝ) 1, (η * M.optLam)⁻¹ = (ℓ : ℝ) + κ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hopt_pos : 0 < M.optLam := M.optLam_pos
  set x : ℝ := (η * M.optLam)⁻¹
  have hx_eq : x = (k : ℝ) * lamMin / M.optLam := by dsimp [x]; rw [hη_def]; field_simp
  have hx_lt_k : x < (k : ℝ) := by
    rw [hx_eq, div_lt_iff₀ hopt_pos]; exact mul_lt_mul_of_pos_left hlamMin_lt hk_pos
  set m : ℕ := Nat.floor x
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by rw [hx_eq]; positivity)
  have hx_lt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hm_lt : m < k := Nat.cast_lt.mp (hm_le.trans_lt hx_lt_k)
  set κ : ℝ := x - (m : ℝ)
  have hκ_pos : 0 < κ := by
    refine lt_of_le_of_ne (sub_nonneg.mpr hm_le) fun h0 => hnot_nat m hm_lt ?_
    rw [← hx_eq]; dsimp [κ] at h0; linarith
  exact ⟨(m : ℤ), κ, ⟨hκ_pos, by dsimp [κ]; linarith⟩, by push_cast; dsimp [κ]; ring⟩

/-- Upper rank threshold above which the logarithmic-grid slow-decay finite-rank remainder is
dominated by $\lambda_{\star}^2 / \lambda_{\min}^2$. -/
def slowDecayLogGridUpperThreshold (α lamStar : ℝ) (k : ℕ) (lamMin : ℝ) : ℝ :=
  ((lamMin ^ 2 * (k : ℝ) ^ 2 / lamStar ^ 2) *
    (lamStar ^ (-(α⁻¹ - 1)) + lamStar ^ (-2 : ℝ) * slowDecayTailJ α lamStar k lamMin)) ^
    (1 / (1 - α))

theorem slowDecayLogGridUpperThreshold_def (α lamStar : ℝ) (k : ℕ) (lamMin : ℝ) :
    slowDecayLogGridUpperThreshold α lamStar k lamMin =
      ((lamMin ^ 2 * (k : ℝ) ^ 2 / lamStar ^ 2) *
        (lamStar ^ (-(α⁻¹ - 1)) + lamStar ^ (-2 : ℝ) * slowDecayTailJ α lamStar k lamMin)) ^
        (1 / (1 - α)) := by
  rfl

@[simp, grind =]
theorem slowDecayLogGridUpperThreshold_apply (α lamStar : ℝ) (k : ℕ) (lamMin : ℝ) :
    slowDecayLogGridUpperThreshold α lamStar k lamMin =
      ((lamMin ^ 2 * (k : ℝ) ^ 2 / lamStar ^ 2) *
        (lamStar ^ (-(α⁻¹ - 1)) + lamStar ^ (-2 : ℝ) * slowDecayTailJ α lamStar k lamMin)) ^
        (1 / (1 - α)) := by
  rfl

/-- Combined explicit rank threshold for the two-sided slow power-law relative sub-optimality
comparison against logarithmic-grid ridge regression. -/
def slowDecayLogGridRankThreshold (α lamStar : ℝ) (k : ℕ) (lamMin κ : ℝ) : ℝ :=
  max (slowDecayLogGridUpperThreshold α lamStar k lamMin)
    (max ((2 : ℝ) ^ (1 / (1 - α)) * (1 + lamStar ^ (-α⁻¹)))
      (slowDecayLowerRankThreshold α lamStar k lamMin κ))

theorem slowDecayLogGridRankThreshold_def (α lamStar : ℝ) (k : ℕ) (lamMin κ : ℝ) :
    slowDecayLogGridRankThreshold α lamStar k lamMin κ =
      max (slowDecayLogGridUpperThreshold α lamStar k lamMin)
        (max ((2 : ℝ) ^ (1 / (1 - α)) * (1 + lamStar ^ (-α⁻¹)))
          (slowDecayLowerRankThreshold α lamStar k lamMin κ)) := by
  rfl

@[simp, grind =]
theorem slowDecayLogGridRankThreshold_apply (α lamStar : ℝ) (k : ℕ) (lamMin κ : ℝ) :
    slowDecayLogGridRankThreshold α lamStar k lamMin κ =
      max (slowDecayLogGridUpperThreshold α lamStar k lamMin)
        (max ((2 : ℝ) ^ (1 / (1 - α)) * (1 + lamStar ^ (-α⁻¹)))
          (slowDecayLowerRankThreshold α lamStar k lamMin κ)) := by
  rfl

/-- The logarithmic-grid slow-decay rank threshold strictly exceeds `1` whenever `0 < α < 1` and
`0 < lamStar`. -/
theorem one_lt_slowDecayLogGridRankThreshold {α lamStar : ℝ} {k : ℕ} {lamMin κ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam0 : 0 < lamStar) :
    1 < slowDecayLogGridRankThreshold α lamStar k lamMin κ := by
  rw [slowDecayLogGridRankThreshold_apply]
  refine lt_of_lt_of_le ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
  have hpow : 1 < (2 : ℝ) ^ (1 / (1 - α)) :=
    Real.one_lt_rpow (by norm_num) (one_div_pos.mpr (sub_pos.mpr hα1))
  have htail : 1 < 1 + lamStar ^ (-α⁻¹) := lt_add_of_pos_right 1 (Real.rpow_pos_of_pos hlam0 _)
  nlinarith

end GridAvoidanceAndThresholds

/-! ### Spectral Integral Estimates and Log-Grid Relative Sub-Optimality -/

section LogGridComparison

variable {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]

private lemma rank_pos_of_slow_ge_log (M : LinearRegressionModel n d Ω) {α : ℝ} (hα1 : α < 1)
    (hr_ge : (2 : ℝ) ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹)) ≤ M.sampleCov.rank) :
    0 < M.sampleCov.rank := by
  have hpow : 1 < (2 : ℝ) ^ (1 / (1 - α)) :=
    Real.one_lt_rpow (by norm_num) (one_div_pos.mpr (sub_pos.mpr hα1))
  have htail : 1 < 1 + M.optLam ^ (-α⁻¹) :=
    lt_add_of_pos_right 1 (Real.rpow_pos_of_pos M.optLam_pos _)
  exact Nat.cast_pos.mp (lt_trans zero_lt_one (by nlinarith : (1 : ℝ) < M.sampleCov.rank))

private lemma eta_bounds_slow_log (M : LinearRegressionModel n d Ω) {lamMin η α : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hlamMin_gt : 2 / (k : ℝ) < lamMin) (hlamMin_le : lamMin ≤ M.optLam)
    (hoptLam_le : M.optLam ≤ 1) (hη_def : η = (k * lamMin)⁻¹) (hr_pos : 0 < M.sampleCov.rank)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α)) :
    0 < η ∧ η ≤ (max (M.eigenvalues ⟨0, NeZero.pos d⟩) M.optLam)⁻¹ ∧
      Nat.ceil (η * M.optLam)⁻¹ ≤ k := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_lamMin : 2 < (k : ℝ) * lamMin := (div_lt_iff₀' hk_pos).mp hlamMin_gt
  have heig0 : M.eigenvalues ⟨0, NeZero.pos d⟩ = 1 := by
    change M.posEigenvalues ⟨0, hr_pos⟩ = 1; rw [heig ⟨0, hr_pos⟩]; norm_num
  have hmax_le : max (M.eigenvalues ⟨0, NeZero.pos d⟩) M.optLam ≤ 1 := by
    rw [heig0]; exact max_le le_rfl hoptLam_le
  refine ⟨by rw [hη_def]; positivity, ?_, Nat.ceil_le.mpr ?_⟩
  · rw [hη_def]
    exact (inv_anti₀ (by norm_num) (by linarith : (1 : ℝ) ≤ k * lamMin)).trans
      (inv_anti₀ (lt_of_lt_of_le M.optLam_pos (le_max_right _ _)) hmax_le)
  · have h_eq : (η * M.optLam)⁻¹ = ((k : ℝ) * lamMin) / M.optLam := by rw [hη_def]; field_simp
    exact h_eq ▸ div_le_of_le_mul₀ M.optLam_pos.le (Nat.cast_nonneg k) (by nlinarith)

private lemma scaledDist_logGrid_eq {lamMin a eps δ : ℝ} {k j : ℕ} {Γ : Finset ℝ}
    (hk : 2 ≤ k) (hlam0 : 0 < lamMin) (hlam1 : lamMin < 1) (hj : j ≤ k - 2)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) (hδ : δ = Real.log (1 / lamMin) / (k - 1 : ℝ))
    (ha : Real.log a = -((j + eps) * δ))
    (hΓ : Γ = (Finset.range k).image fun m : ℕ => Real.exp (-((m : ℝ) * δ))) :
    scaledDist δ (Real.log a) (Γ.image Real.log) = min eps (1 - eps) := by
  have hΓ' : Γ = (Finset.range k).image fun m : ℕ =>
      Real.exp (-((m : ℝ) * Real.log (1 / lamMin) / (k - 1 : ℝ))) := by
    rw [hΓ, hδ]; exact Finset.image_congr fun m _ => by rw [mul_div_assoc]
  rw [hΓ', hδ, min_comm]
  exact scaledDist_logGrid hk hlam0 hlam1 hj heps0 heps1 (hδ ▸ ha)

private lemma sum_tail_sub_le_low_tail_log (r : ℕ) {α lamStar lamMin κ : ℝ} {k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlamStar0 : 0 < lamStar) (hlamStar1 : lamStar ≤ 1)
    (hlamMin_gt : 2 / (k : ℝ) < lamMin) (hk : 2 ≤ k) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    (∑ i : Fin r, (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ lamStar
        then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)) -
      (4 * k * lamMin / (lamStar ^ 2 * κ)) ^ (α⁻¹ - 1) / (1 - α) ≤
    ∑ i : Fin r, (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ lamStar ^ 2 * κ / (4 * k * lamMin)
      then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlamMin0 : 0 < lamMin := lt_trans (by positivity) hlamMin_gt
  have hk_lamMin : 2 < (k : ℝ) * lamMin := (div_lt_iff₀' hk_pos).mp hlamMin_gt
  set b : ℝ := lamStar ^ 2 * κ / (4 * k * lamMin)
  have hb_pos : 0 < b := by positivity
  have hb_lt1 : b < 1 := by
    have hlamSq : lamStar ^ 2 ≤ 1 := by nlinarith
    dsimp [b]; rw [div_lt_one (by positivity)]; nlinarith
  have hsplit :
      ∑ i : Fin r, (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ lamStar
        then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) ≤
      ∑ i : Fin r, (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ b
        then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) +
      ∑ i : Fin r, (if b < ((i : ℕ) + 1 : ℝ) ^ (-α)
        then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ => by
      split_ifs <;> linarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (i : ℕ) + 1) (-α)]
  have hmid_le :
      ∑ i : Fin r, (if b < ((i : ℕ) + 1 : ℝ) ^ (-α)
        then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) ≤
      (4 * k * lamMin / (lamStar ^ 2 * κ)) ^ (α⁻¹ - 1) / (1 - α) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun m : ℕ => if b < (m + 1 : ℝ) ^ (-α) then (m + 1 : ℝ) ^ (-α) else 0)]
    have hb_gt : 1 < b ^ (-α⁻¹) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hb_pos hb_lt1 (neg_lt_zero.mpr (inv_pos.mpr hα0))
    set M : ℕ := Nat.ceil (b ^ (-α⁻¹))
    have hM_ge : 2 ≤ M := by
      by_contra hlt; push Not at hlt
      linarith [Nat.ceil_le.mp (by omega : M ≤ 1)]
    have hsum1 :
        ∑ m ∈ Finset.range r, (if b < (m + 1 : ℝ) ^ (-α) then (m + 1 : ℝ) ^ (-α) else 0) ≤
          ∑ m ∈ Finset.range (M - 1), ((m : ℝ) + 1) ^ (-α) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
      rw [Finset.mem_filter, Finset.mem_range] at hm; rw [Finset.mem_range]
      have hlt := Real.rpow_lt_rpow_of_neg hb_pos hm.2 (neg_lt_zero.mpr (inv_pos.mpr hα0))
      rw [← Real.rpow_mul (by positivity), neg_mul_neg, mul_inv_cancel₀ hα0.ne',
        Real.rpow_one] at hlt
      have hm_lt : m + 1 < M := Nat.cast_lt.mp (by push_cast; exact hlt.trans_le (Nat.le_ceil _))
      omega
    have hsum2 :
        ∑ m ∈ Finset.range (M - 1), ((m : ℝ) + 1) ^ (-α) =
          1 + ∑ m ∈ Finset.Ico 1 (M - 1), ((m + 1 : ℕ) : ℝ) ^ (-α) := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M - 1)
        (fun m : ℕ => ((m : ℝ) + 1) ^ (-α))]
      simp [Nat.cast_add, Nat.cast_one]
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-α)) (Set.Icc ((1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ)) :=
      fun x hx y hy hxy => Real.rpow_le_rpow_of_nonpos
        ((by norm_num : (0 : ℝ) < (1 : ℕ)).trans_le hx.1) hxy (neg_nonpos.mpr hα0.le)
    have hint1 :
        ∑ m ∈ Finset.Ico 1 (M - 1), ((m + 1 : ℕ) : ℝ) ^ (-α) ≤
          ∫ x in (1 : ℝ)..((M - 1 : ℕ) : ℝ), x ^ (-α) := by
      simpa [Nat.cast_one] using hanti.sum_le_integral_Ico (by omega : 1 ≤ M - 1)
    have hM_sub_lt : ((M - 1 : ℕ) : ℝ) < b ^ (-α⁻¹) := by
      have h1 : (M : ℝ) < b ^ (-α⁻¹) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hint2 :
        ∫ x in (1 : ℝ)..((M - 1 : ℕ) : ℝ), x ^ (-α) ≤ ∫ x in (1 : ℝ)..(b ^ (-α⁻¹)), x ^ (-α) :=
      intervalIntegral.integral_mono_interval le_rfl (by exact_mod_cast (by omega : 1 ≤ M - 1))
        hM_sub_lt.le (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
          Real.rpow_nonneg (zero_le_one.trans hx.1.le) (-α))
        ((continuousOn_id.rpow_const fun x hx => Or.inl (show id x ≠ 0 by
          change x ≠ 0; rw [Set.uIcc_of_le hb_gt.le] at hx; linarith [hx.1])).intervalIntegrable)
    have hint_eq : ∫ x in (1 : ℝ)..(b ^ (-α⁻¹)), x ^ (-α) = (b ^ (1 - α⁻¹) - 1) / (1 - α) := by
      rw [integral_rpow (Or.inr ⟨by linarith, fun hmem => by
        rw [Set.uIcc_of_le hb_gt.le] at hmem; linarith [hmem.1]⟩),
        show -α + 1 = 1 - α by ring, Real.one_rpow, ← Real.rpow_mul hb_pos.le,
        show (-α⁻¹) * (1 - α) = 1 - α⁻¹ by field_simp; ring]
    have h1m : 0 < 1 - α := sub_pos.mpr hα1
    have hpow_eq : b ^ (1 - α⁻¹) = (4 * k * lamMin / (lamStar ^ 2 * κ)) ^ (α⁻¹ - 1) := by
      rw [show (1 - α⁻¹ : ℝ) = -(α⁻¹ - 1) by ring, Real.rpow_neg hb_pos.le,
        ← Real.inv_rpow hb_pos.le]
      congr 1; dsimp [b]; field_simp
    have halg : 1 + (b ^ (1 - α⁻¹) - 1) / (1 - α) ≤ b ^ (1 - α⁻¹) / (1 - α) := by
      rw [show 1 + (b ^ (1 - α⁻¹) - 1) / (1 - α) = (b ^ (1 - α⁻¹) - α) / (1 - α) by
        field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) h1m.le
    rw [hpow_eq] at hint_eq halg; linarith
  linarith

private lemma integral_gdErrorFun_log_slow
    (M : LinearRegressionModel n d Ω) {lamMin α η : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hlamMin_gt : 2 / (k : ℝ) < lamMin) (hlamMin_le : lamMin ≤ M.optLam)
    (hoptLam_le : M.optLam ≤ 1) (hη_def : η = (k * lamMin)⁻¹) (hα0 : 0 < α) (hα1 : α < 1)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α)) :
    ∫ s, gdErrorFun M.optLam η s ∂(M.spectralMeasure : Measure ℝ) ≤
      (d : ℝ)⁻¹ * (M.optLam ^ (-(1 + α⁻¹)) +
        M.optLam ^ (-4 : ℝ) * slowDecayTailJ α M.optLam k lamMin +
        ((k : ℝ) ^ 2 * lamMin ^ 2)⁻¹ * ∑ i : Fin M.sampleCov.rank,
          (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlamMin0 : 0 < lamMin := lt_trans (by positivity) hlamMin_gt
  have hk_lamMin : 2 < (k : ℝ) * lamMin := (div_lt_iff₀' hk_pos).mp hlamMin_gt
  have hη0 : 0 < η := by rw [hη_def]; positivity
  have hlam : 0 < M.optLam := M.optLam_pos
  rw [M.integral_spectralMeasure_of_zero_eq_zero (gdErrorFun_zero hlam hη0.le)]
  have hηlam_le : η * M.optLam ≤ 1 := by rw [hη_def, inv_mul_le_iff₀ (by positivity)]; nlinarith
  have hηlamSq_le : η * M.optLam ^ 2 ≤ M.optLam := by nlinarith
  have hcut_eq : η * M.optLam ^ 2 = M.optLam ^ 2 / ((k : ℝ) * lamMin) := by rw [hη_def]; ring
  have hterm_le : ∀ i : Fin M.sampleCov.rank,
      gdErrorFun M.optLam η (M.posEigenvalues i) ≤
        M.optLam * (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-α)
            then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) +
          M.optLam ^ (-4 : ℝ) * (if M.optLam ^ 2 / ((k : ℝ) * lamMin) < ((i : ℕ) + 1 : ℝ) ^ (-α)
              ∧ ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam
            then (((i : ℕ) + 1 : ℝ) ^ (-α)) ^ 3 else 0) +
          ((k : ℝ) ^ 2 * lamMin ^ 2)⁻¹ * (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam
            then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) := by
    intro i; rw [heig i, gdErrorFun_eq_piecewise_of_le hηlamSq_le, hcut_eq]
    set s : ℝ := ((i : ℕ) + 1 : ℝ) ^ (-α); have hs_pos : 0 < s := by positivity
    by_cases hs1 : s ≤ M.optLam ^ 2 / ((k : ℝ) * lamMin)
    · have hs_le : s ≤ M.optLam := hs1.trans (hcut_eq ▸ hηlamSq_le)
      simp only [hs1, hs_le, not_lt.mpr hs_le, not_lt_of_ge hs1, and_true, ↓reduceIte,
        hη_def, mul_zero, zero_add]; exact le_of_eq (by ring)
    · by_cases hs2 : s ≤ M.optLam
      · simp only [hs1, hs2, not_lt.mpr hs2, not_le.mp hs1, and_self, ↓reduceIte, mul_zero,
          zero_add]
        have heq : s ^ 3 / M.optLam ^ 4 = M.optLam ^ (-4 : ℝ) * s ^ 3 := by
          rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam.le,
            Real.rpow_natCast, div_eq_inv_mul]
        exact heq ▸ le_add_of_nonneg_right (by positivity)
      · simp only [hs1, hs2, not_le.mp hs2, and_false, ↓reduceIte, mul_zero, add_zero]
        rw [div_eq_mul_inv, inv_pow]
  have h1 := sum_inv_sq_slow_poly_le M.sampleCov.rank hα0 hlam
  have h2 := sum_cube_slow_poly_le (k := k) M.sampleCov.rank hα0 hα1 hlam hoptLam_le hlamMin0
    (by omega) (by linarith)
  have h3 : M.optLam * M.optLam ^ (-(2 + α⁻¹)) = M.optLam ^ (-(1 + α⁻¹)) := by
    conv_lhs => lhs; rw [← Real.rpow_one M.optLam]
    rw [← Real.rpow_add hlam, show (1 : ℝ) + -(2 + α⁻¹) = -(1 + α⁻¹) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ i : Fin M.sampleCov.rank, gdErrorFun M.optLam η (M.posEigenvalues i)
      ≤ M.optLam * ∑ i : Fin M.sampleCov.rank, (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-α)
            then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) +
          M.optLam ^ (-4 : ℝ) * ∑ i : Fin M.sampleCov.rank,
            (if M.optLam ^ 2 / ((k : ℝ) * lamMin) < ((i : ℕ) + 1 : ℝ) ^ (-α) ∧
                ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam
              then (((i : ℕ) + 1 : ℝ) ^ (-α)) ^ 3 else 0) +
          ((k : ℝ) ^ 2 * lamMin ^ 2)⁻¹ * ∑ i : Fin M.sampleCov.rank,
            (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) := by
        simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using
          Finset.sum_le_sum fun i _ => hterm_le i
    _ ≤ M.optLam ^ (-(1 + α⁻¹)) + M.optLam ^ (-4 : ℝ) * slowDecayTailJ α M.optLam k lamMin +
          ((k : ℝ) ^ 2 * lamMin ^ 2)⁻¹ * ∑ i : Fin M.sampleCov.rank,
            (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) := by
        gcongr; exact (mul_le_mul_of_nonneg_left h1 hlam.le).trans_eq h3

private lemma integral_gdErrorFun_Ioc_log_slow
    (M : LinearRegressionModel n d Ω) {lamMin α η κ : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hlamMin_gt : 2 / (k : ℝ) < lamMin) (hoptLam_le : M.optLam ≤ 1)
    (hκ1 : κ < 1) (hη_def : η = (k * lamMin)⁻¹)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α)) :
    ∫ s in Set.Ioc 0 (η * M.optLam ^ 2 * κ / 4),
        gdErrorFun M.optLam η s ∂(M.spectralMeasure : Measure ℝ) =
      (d : ℝ)⁻¹ * ((k : ℝ) * lamMin)⁻¹ ^ 2 * ∑ i : Fin M.sampleCov.rank,
        (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam ^ 2 * κ / (4 * k * lamMin)
          then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_lamMin : 2 < (k : ℝ) * lamMin := (div_lt_iff₀' hk_pos).mp hlamMin_gt
  have hη0 : 0 < η := by rw [hη_def]; positivity
  have hηlam_le : η * M.optLam ≤ 1 := by rw [hη_def, inv_mul_le_iff₀ (by positivity)]; nlinarith
  rw [← integral_indicator measurableSet_Ioc, M.integral_spectralMeasure_of_zero_eq_zero
    (Set.indicator_of_notMem (Set.notMem_Ioc_of_le le_rfl) _)]
  have hcut : η * M.optLam ^ 2 * κ / 4 = M.optLam ^ 2 * κ / (4 * k * lamMin) := by
    rw [hη_def]; ring
  rw [mul_assoc (d : ℝ)⁻¹]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [heig i, hcut]; set s : ℝ := ((i : ℕ) + 1 : ℝ) ^ (-α); have hs_pos : 0 < s := by positivity
  by_cases hs : s ≤ M.optLam ^ 2 * κ / (4 * k * lamMin)
  · have hmem : s ∈ Set.Ioc 0 (M.optLam ^ 2 * κ / (4 * k * lamMin)) := ⟨hs_pos, hs⟩
    rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h => absurd hs h, gdErrorFun_apply]
    have hηlam2 : M.optLam ^ 2 * κ / (4 * k * lamMin) ≤ η * M.optLam ^ 2 := by
      rw [← hcut]; nlinarith [mul_pos hη0 (sq_pos_of_pos M.optLam_pos)]
    have hηlam1 : η * M.optLam ^ 2 ≤ M.optLam := by nlinarith [M.optLam_pos]
    split_ifs <;> first | linarith | rw [hη_def]
  · have hnmem : s ∉ Set.Ioc 0 (M.optLam ^ 2 * κ / (4 * k * lamMin)) := fun h => hs h.2
    rw [Set.indicator_of_notMem hnmem, ite_eq_right_iff.mpr fun h => absurd h hs, mul_zero]

private lemma classExcessRisk_logRidge_slow_bounds
    (M : LinearRegressionModel n d Ω) {lamMin α eps : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hlamMin0 : 0 < lamMin) (hlamMin1 : lamMin < 1) (hopt1 : M.optLam ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hr_ge : (2 : ℝ) ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹)) ≤ M.sampleCov.rank)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_exp : M.optLam =
      Real.exp (-(((j : ℝ) + eps) * (Real.log (1 / lamMin) / (k - 1 : ℝ)))))
    (hk_log : 1 + 3 * Real.log (1 / lamMin) ≤ (k : ℝ)) (hψ : M.ψ = 1) :
    let S_tail := ∑ i : Fin M.sampleCov.rank,
      (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)
    (1 / 36 : ℝ) * min eps (1 - eps) ^ 2 * M.optLam *
        ((d : ℝ)⁻¹ * (1 / 8 : ℝ) *
          (Real.log (1 / lamMin) ^ 2 / ((k : ℝ) ^ 2 * M.optLam ^ 2)) * S_tail) ≤
      M.classExcessRisk (logRidgeGrid lamMin k) ∧
    M.classExcessRisk (logRidgeGrid lamMin k) ≤
      2 * min eps (1 - eps) ^ 2 * M.optLam *
        ((d : ℝ)⁻¹ *
          (Real.log (1 / lamMin) ^ 2 / ((k - 1 : ℝ) ^ 2 * M.optLam ^ 2)) * (2 * S_tail)) ∧
    0 < S_tail := by
  intro S_tail
  have hlam : 0 < M.optLam := M.optLam_pos
  have htail_lb : (M.sampleCov.rank : ℝ) ^ (1 - α) / 2 ≤ S_tail :=
    sum_slow_poly_tail_ge M.sampleCov.rank hα0 hα1 hlam hopt1 hr_ge
  have hr_pos := rank_pos_of_slow_ge_log M hα1 hr_ge
  have hS_pos : 0 < S_tail := lt_of_lt_of_le (by positivity) htail_lb
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k - 1 : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlog_pos : 0 < Real.log (1 / lamMin) := Real.log_pos (one_lt_one_div hlamMin0 hlamMin1)
  have hm2 : M.optLam ^ (-2 : ℝ) = (M.optLam ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam.le, Real.rpow_natCast]
  have hterm_lb : ∀ i : Fin M.sampleCov.rank,
      (1 / 8 : ℝ) * M.optLam ^ (-2 : ℝ) *
          (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) ≤
        (M.posEigenvalues i * M.optLam) / (M.optLam + M.posEigenvalues i) ^ 3 := by
    intro i; rw [heig i]
    set s : ℝ := ((i : ℕ) + 1 : ℝ) ^ (-α)
    have hs_pos : 0 < s := by positivity
    split_ifs with hs
    · have hsum_le : (M.optLam + s) ^ 3 ≤ 8 * M.optLam ^ 3 :=
        (by gcongr; linarith : (M.optLam + s) ^ 3 ≤ (2 * M.optLam) ^ 3).trans_eq (by ring)
      rw [hm2]
      calc (1 / 8 : ℝ) * (M.optLam ^ 2)⁻¹ * s = s * M.optLam / (8 * M.optLam ^ 3) := by field_simp
        _ ≤ s * M.optLam / (M.optLam + s) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsum_le
    · rw [mul_zero]; positivity
  have hterm_ub : ∀ i : Fin M.sampleCov.rank,
      (M.posEigenvalues i * M.optLam) / (M.optLam + M.posEigenvalues i) ^ 3 ≤
        M.optLam * (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-α)
            then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) +
          M.optLam ^ (-2 : ℝ) * (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam
            then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) := by
    intro i; rw [heig i]
    set s : ℝ := ((i : ℕ) + 1 : ℝ) ^ (-α)
    have hs_pos : 0 < s := by positivity
    by_cases h1 : M.optLam < s
    · simp only [h1, not_le.mpr h1, ↓reduceIte, mul_zero, add_zero]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by gcongr; linarith : s ^ 3 ≤ (M.optLam + s) ^ 3)).trans_eq (by field_simp)
    · simp only [h1, not_lt.mp h1, ↓reduceIte, mul_zero, zero_add]; rw [hm2]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by gcongr; linarith : M.optLam ^ 3 ≤ (M.optLam + s) ^ 3)).trans_eq (by field_simp)
  have hfirst_le : M.optLam * ∑ i : Fin M.sampleCov.rank, (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-α)
        then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) ≤ M.optLam ^ (-2 : ℝ) * S_tail := by
    have h1 := sum_inv_sq_slow_poly_le M.sampleCov.rank hα0 hlam
    have h1m : 0 < 1 - α := sub_pos.mpr hα1
    have h2 : M.optLam * M.optLam ^ (-(2 + α⁻¹)) = M.optLam ^ (-2 : ℝ) * M.optLam ^ (1 - α⁻¹) := by
      conv_lhs => lhs; rw [← Real.rpow_one M.optLam]
      rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]; congr 1; ring
    have h3 : M.optLam ^ (1 - α⁻¹) ≤ (M.sampleCov.rank : ℝ) ^ (1 - α) / 2 := by
      have ha : ((2 : ℝ) ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹))) ^ (1 - α) ≤
          (M.sampleCov.rank : ℝ) ^ (1 - α) := by gcongr
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
        one_div_mul_cancel h1m.ne', Real.rpow_one] at ha
      have hb : (M.optLam ^ (-α⁻¹)) ^ (1 - α) ≤ (1 + M.optLam ^ (-α⁻¹)) ^ (1 - α) := by
        gcongr; linarith
      rw [← Real.rpow_mul hlam.le, show (-α⁻¹) * (1 - α) = 1 - α⁻¹ by field_simp; ring] at hb
      linarith
    exact (mul_le_mul_of_nonneg_left h1 hlam.le).trans
      (h2.symm ▸ mul_le_mul_of_nonneg_left (h3.trans htail_lb) (by positivity))
  have hint_eq : ∫ s, logRidgeErrorFun lamMin M.optLam k s ∂(M.spectralMeasure : Measure ℝ) =
      (d : ℝ)⁻¹ * ((Real.log (1 / lamMin) / (k - 1 : ℝ)) ^ 2 *
        ∑ i : Fin M.sampleCov.rank,
          (M.posEigenvalues i * M.optLam) / (M.optLam + M.posEigenvalues i) ^ 3) := by
    rw [M.integral_spectralMeasure_of_zero_eq_zero (logRidgeErrorFun_zero lamMin M.optLam k)]
    simp_rw [logRidgeErrorFun_apply, ← Finset.mul_sum]
  have hint_lb : (d : ℝ)⁻¹ * (1 / 8 : ℝ) *
      (Real.log (1 / lamMin) ^ 2 / ((k : ℝ) ^ 2 * M.optLam ^ 2)) * S_tail ≤
      ∫ s, logRidgeErrorFun lamMin M.optLam k s ∂(M.spectralMeasure : Measure ℝ) := by
    have hδ_sq : Real.log (1 / lamMin) ^ 2 / (k : ℝ) ^ 2 ≤
        (Real.log (1 / lamMin) / (k - 1 : ℝ)) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr; linarith)
    have hsum_ge : (1 / 8 : ℝ) * M.optLam ^ (-2 : ℝ) * S_tail ≤
        ∑ i : Fin M.sampleCov.rank,
          (M.posEigenvalues i * M.optLam) / (M.optLam + M.posEigenvalues i) ^ 3 := by
      simpa only [← Finset.mul_sum] using Finset.sum_le_sum fun i _ => hterm_lb i
    have heq : (Real.log (1 / lamMin) ^ 2 / (k : ℝ) ^ 2) *
          ((1 / 8 : ℝ) * M.optLam ^ (-2 : ℝ) * S_tail) =
        (1 / 8 : ℝ) * (Real.log (1 / lamMin) ^ 2 / ((k : ℝ) ^ 2 * M.optLam ^ 2)) * S_tail := by
      rw [hm2]; ring
    rw [hint_eq, mul_assoc (d : ℝ)⁻¹ (1 / 8 : ℝ), mul_assoc (d : ℝ)⁻¹]
    exact mul_le_mul_of_nonneg_left
      (heq ▸ mul_le_mul hδ_sq hsum_ge (by positivity) (by positivity)) (by positivity)
  have hint_ub : ∫ s, logRidgeErrorFun lamMin M.optLam k s ∂(M.spectralMeasure : Measure ℝ) ≤
      (d : ℝ)⁻¹ * (Real.log (1 / lamMin) ^ 2 / ((k - 1 : ℝ) ^ 2 * M.optLam ^ 2)) *
        (2 * S_tail) := by
    have hsum_le : ∑ i : Fin M.sampleCov.rank,
          (M.posEigenvalues i * M.optLam) / (M.optLam + M.posEigenvalues i) ^ 3 ≤
        M.optLam ^ (-2 : ℝ) * (2 * S_tail) := by
      have h0 : ∑ i : Fin M.sampleCov.rank,
            (M.posEigenvalues i * M.optLam) / (M.optLam + M.posEigenvalues i) ^ 3 ≤
          M.optLam * ∑ i : Fin M.sampleCov.rank, (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-α)
            then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) + M.optLam ^ (-2 : ℝ) * S_tail := by
        simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using
          Finset.sum_le_sum fun i _ => hterm_ub i
      linarith
    have heq : (Real.log (1 / lamMin) / (k - 1 : ℝ)) ^ 2 * (M.optLam ^ (-2 : ℝ) * (2 * S_tail)) =
        (Real.log (1 / lamMin) ^ 2 / ((k - 1 : ℝ) ^ 2 * M.optLam ^ 2)) * (2 * S_tail) := by
      have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
      have hlam_ne : M.optLam ≠ 0 := hlam.ne'
      rw [hm2, div_pow]; field_simp
    rw [hint_eq, mul_assoc (d : ℝ)⁻¹]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq heq) (by positivity)
  obtain ⟨hridge_lb, hridge_ub⟩ := log_ridge_discretization_bounds_two_le M hk hlamMin0 hlamMin1
    hj heps0 heps1 hopt_exp hk_log hψ
  exact ⟨(mul_le_mul_of_nonneg_left hint_lb (by positivity)).trans hridge_lb,
    hridge_ub.trans (mul_le_mul_of_nonneg_left hint_ub (by positivity)), hS_pos⟩

/-- Finite-sample upper bound on the relative sub-optimality of fixed-stepsize gradient descent
versus logarithmic-grid ridge regression under slow power-law eigenvalue decay
$s_i = i^{-\alpha}$ with $\alpha \in (0, 1)$, together with the thresholded bound above
`slowDecayLogGridUpperThreshold`. -/
theorem relSuboptimality_slow_decay_log_grid_upper
    (M : LinearRegressionModel n d Ω) {lamMin σMin α eps δ η : ℝ} {k j : ℕ} {Γ : Finset ℝ}
    (hσMin0 : 0 < σMin) (hσMin_lt : σMin < M.σ / Real.sqrt 2)
    (hlamMin_def : lamMin = σMin ^ 2 * (d : ℝ) / (n : ℝ))
    (hoptLam_le : M.optLam ≤ 1) (hk_ge : 3 / lamMin ≤ (k : ℝ))
    (hδ_def : δ = Real.log (1 / lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hα0 : 0 < α) (hα1 : α < 1)
    (hr_ge : (2 : ℝ) ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹)) ≤ M.sampleCov.rank)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : Real.log M.optLam = -((j + eps) * δ)) (hψ : M.ψ = 1)
    (hΓ : Γ = (Finset.range k).image fun m : ℕ => Real.exp (-((m : ℝ) * δ))) :
    M.relSuboptimality (gdGrid η k) (logRidgeGrid lamMin k) ≤
      (10368 / (scaledDist δ (Real.log M.optLam) (Γ.image Real.log) ^ 2 *
          Real.log ((n : ℝ) / ((d : ℝ) * σMin ^ 2)) ^ 2)) *
        (((k : ℝ) ^ 2 / (M.sampleCov.rank : ℝ) ^ (1 - α)) *
            (M.optLam ^ (-(α⁻¹ - 1)) +
              M.optLam ^ (-2 : ℝ) * slowDecayTailJ α M.optLam k lamMin) +
          M.σ ^ 4 / σMin ^ 4) ∧
    (slowDecayLogGridUpperThreshold α M.optLam k lamMin ≤ M.sampleCov.rank →
      M.relSuboptimality (gdGrid η k) (logRidgeGrid lamMin k) ≤
        (20736 / (scaledDist δ (Real.log M.optLam) (Γ.image Real.log) ^ 2 *
            Real.log ((n : ℝ) / ((d : ℝ) * σMin ^ 2)) ^ 2)) *
          (M.σ ^ 4 / σMin ^ 4)) := by
  obtain ⟨hlamMin0, _, hlamMin_half1, hk2, hlamMin_gt, hlog_le, hlog_eq, hrat_eq⟩ :=
    logGrid_params_of_sigma M hσMin0 hσMin_lt hlamMin_def hoptLam_le hk_ge hψ
  have hlamMin1 : lamMin < 1 := hlamMin_half1.trans (by norm_num)
  have hlam : 0 < M.optLam := M.optLam_pos
  have hr_pos := rank_pos_of_slow_ge_log M hα1 hr_ge
  have hopt_exp : M.optLam =
      Real.exp (-(((j : ℝ) + eps) * (Real.log (1 / lamMin) / (k - 1 : ℝ)))) := by
    rw [← hδ_def, ← hopt_eq, Real.exp_log hlam]
  obtain ⟨hη0, hη1, hceil⟩ :=
    eta_bounds_slow_log M hk2 hlamMin_gt (by linarith) hoptLam_le hη_def hr_pos heig
  have hgd_ub := (gd_fine_discretization_upper M hη0 hη1 hceil).trans_eq (by rw [hψ, mul_one])
  have hgd_int := integral_gdErrorFun_log_slow M hk2 hlamMin_gt (by linarith) hoptLam_le hη_def
    hα0 hα1 heig
  obtain ⟨hden_ge_raw, _, hS_pos⟩ := classExcessRisk_logRidge_slow_bounds M hk2 hlamMin0 hlamMin1
    hoptLam_le hα0 hα1 hr_ge heig hj heps0 heps1 hopt_exp hlog_le hψ
  set S_tail := ∑ i : Fin M.sampleCov.rank,
    (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)
  set D := scaledDist δ (Real.log M.optLam) (Γ.image Real.log)
  set L := Real.log ((n : ℝ) / ((d : ℝ) * σMin ^ 2))
  set J_term := M.optLam ^ (-(α⁻¹ - 1)) + M.optLam ^ (-2 : ℝ) * slowDecayTailJ α M.optLam k lamMin
  set numUB := 18 * M.optLam * ((d : ℝ)⁻¹ * (M.optLam ^ (-(1 + α⁻¹)) +
    M.optLam ^ (-4 : ℝ) * slowDecayTailJ α M.optLam k lamMin +
    ((k : ℝ) ^ 2 * lamMin ^ 2)⁻¹ * S_tail))
  set denLB := (1 / 36 : ℝ) * D ^ 2 * M.optLam *
    ((d : ℝ)⁻¹ * (1 / 8 : ℝ) * (L ^ 2 / ((k : ℝ) ^ 2 * M.optLam ^ 2)) * S_tail)
  have htail_ge : (M.sampleCov.rank : ℝ) ^ (1 - α) / 2 ≤ S_tail :=
    sum_slow_poly_tail_ge M.sampleCov.rank hα0 hα1 hlam hoptLam_le hr_ge
  have hdist : D = min eps (1 - eps) :=
    scaledDist_logGrid_eq hk2 hlamMin0 hlamMin1 hj heps0.le heps1.le hδ_def hopt_eq hΓ
  have heps_min_pos : 0 < D ^ 2 := hdist ▸ sq_pos_of_pos (lt_min heps0 (sub_pos.mpr heps1))
  have hL_pos : 0 < L := hlog_eq ▸ Real.log_pos (one_lt_one_div hlamMin0 hlamMin1)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hnum_nn : 0 ≤ M.classExcessRisk (gdGrid η k) :=
    (M.le_classExcessRisk_iff _ (gdGrid_nonempty η (by omega)) 0).mpr fun _ _ =>
      M.excessRisk_spectralShrinker_nonneg _
  have hnum_le : M.classExcessRisk (gdGrid η k) ≤ numUB :=
    hgd_ub.trans (mul_le_mul_of_nonneg_left hgd_int (by positivity))
  have hden_ge : denLB ≤ M.classExcessRisk (logRidgeGrid lamMin k) := by
    rw [← hdist, hlog_eq] at hden_ge_raw
    exact hden_ge_raw
  have hpow1 : M.optLam ^ 2 * M.optLam ^ (-(1 + α⁻¹)) = M.optLam ^ (-(α⁻¹ - 1)) := by
    rw [← Real.rpow_natCast M.optLam 2, ← Real.rpow_add hlam]; congr 1; push_cast; ring
  have hpow2 : M.optLam ^ 2 * M.optLam ^ (-4 : ℝ) = M.optLam ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast M.optLam 2, ← Real.rpow_add hlam]; congr 1; norm_num
  have hsig_eq : M.optLam ^ 2 / lamMin ^ 2 = M.σ ^ 4 / σMin ^ 4 := by
    rw [← div_pow, hrat_eq, div_pow]; ring
  have hratio_eq : numUB / denLB =
      (5184 / (D ^ 2 * L ^ 2)) * (((k : ℝ) ^ 2 / S_tail) * J_term + M.σ ^ 4 / σMin ^ 4) := by
    have hS_ne : S_tail ≠ 0 := hS_pos.ne'
    have h1 : numUB / denLB = (5184 / (D ^ 2 * L ^ 2)) *
        (((k : ℝ) ^ 2 / S_tail) * (M.optLam ^ 2 * M.optLam ^ (-(1 + α⁻¹)) +
          (M.optLam ^ 2 * M.optLam ^ (-4 : ℝ)) * slowDecayTailJ α M.optLam k lamMin) +
          M.optLam ^ 2 / lamMin ^ 2) := by
      dsimp [numUB, denLB]; field_simp; ring
    rw [h1, hpow1, hpow2, hsig_eq]
  have hJ_nn : 0 ≤ J_term := by
    have h1 : 0 ≤ slowDecayTailJ α M.optLam k lamMin := by
      rw [slowDecayTailJ_apply]; split_ifs with ha hb
      · have : 0 < 3 * α - 1 := by linarith
        positivity
      · have hk_lamMin : 2 < (k : ℝ) * lamMin := (div_lt_iff₀' (by positivity)).mp hlamMin_gt
        linarith [Real.log_nonneg ((one_le_div hlam).mpr (by linarith) :
          1 ≤ (k : ℝ) * lamMin / M.optLam)]
      · have : 0 < 1 - 3 * α := by linarith [lt_of_le_of_ne (not_lt.mp ha) hb]
        positivity
    positivity
  have hrem_bound : M.relSuboptimality (gdGrid η k) (logRidgeGrid lamMin k) ≤
      (10368 / (D ^ 2 * L ^ 2)) *
        (((k : ℝ) ^ 2 / (M.sampleCov.rank : ℝ) ^ (1 - α)) * J_term + M.σ ^ 4 / σMin ^ 4) := by
    rw [LinearRegressionModel.relSuboptimality_apply]
    refine (div_le_div₀ (hnum_nn.trans hnum_le) hnum_le (by positivity) hden_ge).trans ?_
    rw [hratio_eq]
    have hS_inv : (k : ℝ) ^ 2 / S_tail ≤ 2 * ((k : ℝ) ^ 2 / (M.sampleCov.rank : ℝ) ^ (1 - α)) := by
      rw [show 2 * ((k : ℝ) ^ 2 / (M.sampleCov.rank : ℝ) ^ (1 - α)) =
          (k : ℝ) ^ 2 / ((M.sampleCov.rank : ℝ) ^ (1 - α) / 2) by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) htail_ge
    have h1 : ((k : ℝ) ^ 2 / S_tail) * J_term ≤
        2 * (((k : ℝ) ^ 2 / (M.sampleCov.rank : ℝ) ^ (1 - α)) * J_term) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hS_inv hJ_nn
    have h2 : M.σ ^ 4 / σMin ^ 4 ≤ 2 * (M.σ ^ 4 / σMin ^ 4) := by
      linarith [show 0 ≤ M.σ ^ 4 / σMin ^ 4 by positivity]
    calc (5184 / (D ^ 2 * L ^ 2)) * (((k : ℝ) ^ 2 / S_tail) * J_term + M.σ ^ 4 / σMin ^ 4)
        ≤ (5184 / (D ^ 2 * L ^ 2)) *
            (2 * (((k : ℝ) ^ 2 / (M.sampleCov.rank : ℝ) ^ (1 - α)) * J_term) +
              2 * (M.σ ^ 4 / σMin ^ 4)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = (10368 / (D ^ 2 * L ^ 2)) *
            (((k : ℝ) ^ 2 / (M.sampleCov.rank : ℝ) ^ (1 - α)) * J_term + M.σ ^ 4 / σMin ^ 4) := by
          ring
  refine ⟨hrem_bound, fun hthr => hrem_bound.trans ?_⟩
  rw [slowDecayLogGridUpperThreshold_apply] at hthr
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have hrpow := Real.rpow_le_rpow (by positivity) hthr h1m.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1m.ne', Real.rpow_one] at hrpow
  have hrem_le_sig : ((k : ℝ) ^ 2 / (M.sampleCov.rank : ℝ) ^ (1 - α)) * J_term ≤
      M.σ ^ 4 / σMin ^ 4 := by
    rw [← hsig_eq]
    have hdiv := div_le_div_of_nonneg_right hrpow
      (mul_pos (by positivity : 0 < (M.sampleCov.rank : ℝ) ^ (1 - α))
        (div_pos (sq_pos_of_pos hlamMin0) (sq_pos_of_pos hlam))).le
    have hmul : ((lamMin ^ 2 * (k : ℝ) ^ 2 / M.optLam ^ 2) * J_term) /
        ((M.sampleCov.rank : ℝ) ^ (1 - α) * (lamMin ^ 2 / M.optLam ^ 2)) =
        ((k : ℝ) ^ 2 / (M.sampleCov.rank : ℝ) ^ (1 - α)) * J_term := by field_simp
    have hrhs : (M.sampleCov.rank : ℝ) ^ (1 - α) /
        ((M.sampleCov.rank : ℝ) ^ (1 - α) * (lamMin ^ 2 / M.optLam ^ 2)) =
        M.optLam ^ 2 / lamMin ^ 2 := by field_simp
    rwa [hmul, hrhs] at hdiv
  calc (10368 / (D ^ 2 * L ^ 2)) *
        (((k : ℝ) ^ 2 / (M.sampleCov.rank : ℝ) ^ (1 - α)) * J_term + M.σ ^ 4 / σMin ^ 4)
      ≤ (10368 / (D ^ 2 * L ^ 2)) * (M.σ ^ 4 / σMin ^ 4 + M.σ ^ 4 / σMin ^ 4) :=
        mul_le_mul_of_nonneg_left (add_le_add hrem_le_sig le_rfl) (by positivity)
    _ = (20736 / (D ^ 2 * L ^ 2)) * (M.σ ^ 4 / σMin ^ 4) := by ring

/-- Finite-sample lower bound on the relative sub-optimality of fixed-stepsize gradient descent
versus logarithmic-grid ridge regression under slow power-law eigenvalue decay
$s_i = i^{-\alpha}$ with $\alpha \in (0, 1)$. -/
theorem relSuboptimality_slow_decay_log_grid_lower
    (M : LinearRegressionModel n d Ω) {lamMin σMin α eps δ η κ : ℝ} {k j : ℕ}
    {ℓ : ℤ} {Γ : Finset ℝ}
    (hσMin0 : 0 < σMin) (hσMin_lt : σMin < M.σ / Real.sqrt 2)
    (hlamMin_def : lamMin = σMin ^ 2 * (d : ℝ) / (n : ℝ))
    (hoptLam_le : M.optLam ≤ 1) (hk_ge : 3 / lamMin ≤ (k : ℝ))
    (hδ_def : δ = Real.log (1 / lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hα0 : 0 < α) (hα1 : α < 1)
    (hr_ge : (2 : ℝ) ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹)) ≤ M.sampleCov.rank)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : Real.log M.optLam = -((j + eps) * δ))
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hdiv : (η * M.optLam)⁻¹ = (ℓ : ℝ) + κ) (hψ : M.ψ = 1)
    (hΓ : Γ = (Finset.range k).image fun m : ℕ => Real.exp (-((m : ℝ) * δ))) :
    (min (1 - κ) κ ^ 2 /
        (256 * scaledDist δ (Real.log M.optLam) (Γ.image Real.log) ^ 2 *
          Real.log ((n : ℝ) / ((d : ℝ) * σMin ^ 2)) ^ 2)) *
        (1 - 2 * (4 * k * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) /
          ((1 - α) * (M.sampleCov.rank : ℝ) ^ (1 - α))) *
        (M.σ ^ 4 / σMin ^ 4) ≤
      M.relSuboptimality (gdGrid η k) (logRidgeGrid lamMin k) := by
  obtain ⟨hlamMin0, _, hlamMin_half1, hk2, hlamMin_gt, hlog_le, hlog_eq, hrat_eq⟩ :=
    logGrid_params_of_sigma M hσMin0 hσMin_lt hlamMin_def hoptLam_le hk_ge hψ
  have hlamMin1 : lamMin < 1 := hlamMin_half1.trans (by norm_num)
  have hlam : 0 < M.optLam := M.optLam_pos
  have hr_pos := rank_pos_of_slow_ge_log M hα1 hr_ge
  have hrel_nn : 0 ≤ M.relSuboptimality (gdGrid η k) (logRidgeGrid lamMin k) := by
    rw [LinearRegressionModel.relSuboptimality_apply]
    refine div_nonneg ?_ ?_
    · exact (M.le_classExcessRisk_iff _ (gdGrid_nonempty η (by omega)) 0).mpr fun _ _ =>
        M.excessRisk_spectralShrinker_nonneg _
    · exact (M.le_classExcessRisk_iff _ (logRidgeGrid_nonempty lamMin (by omega)) 0).mpr
        fun _ _ => M.excessRisk_spectralShrinker_nonneg _
  set D := scaledDist δ (Real.log M.optLam) (Γ.image Real.log)
  set L := Real.log ((n : ℝ) / ((d : ℝ) * σMin ^ 2))
  set rem := 2 * (4 * k * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) /
    ((1 - α) * (M.sampleCov.rank : ℝ) ^ (1 - α))
  rcases le_or_gt 1 rem with hrem_ge | hrem_lt
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr hrem_ge)) (by positivity)).trans hrel_nn
  · obtain ⟨hη0, hη1, _⟩ :=
      eta_bounds_slow_log M hk2 hlamMin_gt (by linarith) hoptLam_le hη_def hr_pos heig
    have hgd_lb := gd_fine_discretization_lower M hη0 hη1 (by omega : 1 ≤ k) hκ0 hκ1 hdiv
    rw [hψ, mul_one,
      integral_gdErrorFun_Ioc_log_slow M hk2 hlamMin_gt hoptLam_le hκ1 hη_def heig] at hgd_lb
    have hopt_exp : M.optLam =
        Real.exp (-(((j : ℝ) + eps) * (Real.log (1 / lamMin) / (k - 1 : ℝ)))) := by
      rw [← hδ_def, ← hopt_eq, Real.exp_log hlam]
    obtain ⟨hden_lb_raw, hden_le_raw, hS_pos⟩ := classExcessRisk_logRidge_slow_bounds M hk2
      hlamMin0 hlamMin1 hoptLam_le hα0 hα1 hr_ge heig hj heps0 heps1 hopt_exp hlog_le hψ
    set S_tail := ∑ i : Fin M.sampleCov.rank,
      (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)
    set S_low := ∑ i : Fin M.sampleCov.rank,
      (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam ^ 2 * κ / (4 * k * lamMin)
        then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)
    have h1m : 0 < 1 - α := sub_pos.mpr hα1
    have htail_ge : (M.sampleCov.rank : ℝ) ^ (1 - α) / 2 ≤ S_tail :=
      sum_slow_poly_tail_ge M.sampleCov.rank hα0 hα1 hlam hoptLam_le hr_ge
    have hlow_ge : S_tail * (1 - rem) ≤ S_low := by
      have h1 := sum_tail_sub_le_low_tail_log M.sampleCov.rank hα0 hα1 hlam hoptLam_le
        hlamMin_gt hk2 hκ0 hκ1
      have h2 : (4 * k * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) / (1 - α) =
          ((M.sampleCov.rank : ℝ) ^ (1 - α) / 2) * rem := by
        dsimp [rem]
        have : (M.sampleCov.rank : ℝ) ^ (1 - α) ≠ 0 := by positivity
        have : 1 - α ≠ 0 := h1m.ne'
        field_simp
      have h3 : ((M.sampleCov.rank : ℝ) ^ (1 - α) / 2) * rem ≤ S_tail * rem :=
        mul_le_mul_of_nonneg_right htail_ge (by positivity)
      linarith
    have hdist : D = min eps (1 - eps) :=
      scaledDist_logGrid_eq hk2 hlamMin0 hlamMin1 hj heps0.le heps1.le hδ_def hopt_eq hΓ
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have heps_min_pos : 0 < D ^ 2 := hdist ▸ sq_pos_of_pos (lt_min heps0 (sub_pos.mpr heps1))
    have hL_pos : 0 < L := hlog_eq ▸ Real.log_pos (one_lt_one_div hlamMin0 hlamMin1)
    have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < (k - 1 : ℝ) := by linarith
    set numLB := (1 / 16 : ℝ) * (min (1 - κ) κ) ^ 2 * M.optLam *
      ((d : ℝ)⁻¹ * ((k : ℝ) * lamMin)⁻¹ ^ 2 * (S_tail * (1 - rem)))
    set denUB := 2 * D ^ 2 * M.optLam *
      ((d : ℝ)⁻¹ * (L ^ 2 / ((k - 1 : ℝ) ^ 2 * M.optLam ^ 2)) * (2 * S_tail))
    have hnum_ge : numLB ≤ M.classExcessRisk (gdGrid η k) :=
      le_trans (by dsimp [numLB]; gcongr) hgd_lb
    have hden_le : M.classExcessRisk (logRidgeGrid lamMin k) ≤ denUB := by
      rw [← hdist, hlog_eq] at hden_le_raw
      exact hden_le_raw
    have hden_pos : 0 < M.classExcessRisk (logRidgeGrid lamMin k) := by
      rw [hlog_eq] at hden_lb_raw
      exact lt_of_lt_of_le (by positivity) hden_lb_raw
    have hnum_lb_nn : 0 ≤ numLB :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (mul_nonneg hS_pos.le (sub_nonneg.mpr hrem_lt.le)))
    have hsig_eq : M.optLam ^ 2 / lamMin ^ 2 = M.σ ^ 4 / σMin ^ 4 := by
      rw [← div_pow, hrat_eq, div_pow]; ring
    have heq : numLB / denUB =
        ((min (1 - κ) κ ^ 2 / (64 * D ^ 2 * L ^ 2)) * (1 - rem) * (M.σ ^ 4 / σMin ^ 4)) *
          (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) := by
      have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
      have hS_ne : S_tail ≠ 0 := hS_pos.ne'
      dsimp [numLB, denUB]; rw [← hsig_eq]; field_simp; ring
    have hk_ratio : (1 / 4 : ℝ) ≤ ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2 := by
      have h2k : (k : ℝ) ≤ 2 * ((k : ℝ) - 1) := by linarith
      have hsq : (k : ℝ) ^ 2 ≤ 4 * ((k : ℝ) - 1) ^ 2 := by nlinarith only [h2k, hk1_pos]
      rw [le_div_iff₀ (sq_pos_of_pos hk_pos)]; linarith
    have hpre_nn : 0 ≤ (min (1 - κ) κ ^ 2 / (64 * D ^ 2 * L ^ 2)) *
        (1 - rem) * (M.σ ^ 4 / σMin ^ 4) :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hrem_lt.le)) (by positivity)
    have hratio_ge : (min (1 - κ) κ ^ 2 / (256 * D ^ 2 * L ^ 2)) * (1 - rem) *
          (M.σ ^ 4 / σMin ^ 4) ≤ numLB / denUB := by
      rw [heq]
      calc (min (1 - κ) κ ^ 2 / (256 * D ^ 2 * L ^ 2)) * (1 - rem) * (M.σ ^ 4 / σMin ^ 4)
          = ((min (1 - κ) κ ^ 2 / (64 * D ^ 2 * L ^ 2)) * (1 - rem) * (M.σ ^ 4 / σMin ^ 4)) *
              (1 / 4 : ℝ) := by field_simp; ring
        _ ≤ ((min (1 - κ) κ ^ 2 / (64 * D ^ 2 * L ^ 2)) * (1 - rem) * (M.σ ^ 4 / σMin ^ 4)) *
              (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hk_ratio hpre_nn
    rw [LinearRegressionModel.relSuboptimality_apply]
    exact hratio_ge.trans (div_le_div₀ (hnum_lb_nn.trans hnum_ge) hnum_ge hden_pos hden_le)

/-- Combined two-sided slow power-law relative sub-optimality bounds comparing gradient descent
against logarithmic-grid ridge regression above `slowDecayLogGridRankThreshold`. -/
theorem relSuboptimality_slow_decay_log_grid
    (M : LinearRegressionModel n d Ω) {lamMin σMin α eps δ η κ : ℝ} {k j : ℕ}
    {ℓ : ℤ} {Γ : Finset ℝ}
    (hσMin0 : 0 < σMin) (hσMin_lt : σMin < M.σ / Real.sqrt 2)
    (hlamMin_def : lamMin = σMin ^ 2 * (d : ℝ) / (n : ℝ))
    (hoptLam_le : M.optLam ≤ 1) (hk_ge : 3 / lamMin ≤ (k : ℝ))
    (hδ_def : δ = Real.log (1 / lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hα0 : 0 < α) (hα1 : α < 1)
    (hr_ge : slowDecayLogGridRankThreshold α M.optLam k lamMin κ ≤ M.sampleCov.rank)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : Real.log M.optLam = -((j + eps) * δ))
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hdiv : (η * M.optLam)⁻¹ = (ℓ : ℝ) + κ) (hψ : M.ψ = 1)
    (hΓ : Γ = (Finset.range k).image fun m : ℕ => Real.exp (-((m : ℝ) * δ))) :
    (min (1 - κ) κ ^ 2 /
        (512 * scaledDist δ (Real.log M.optLam) (Γ.image Real.log) ^ 2 *
          Real.log ((n : ℝ) / ((d : ℝ) * σMin ^ 2)) ^ 2)) *
        (M.σ ^ 4 / σMin ^ 4) ≤
      M.relSuboptimality (gdGrid η k) (logRidgeGrid lamMin k) ∧
    M.relSuboptimality (gdGrid η k) (logRidgeGrid lamMin k) ≤
      (20736 /
        (scaledDist δ (Real.log M.optLam) (Γ.image Real.log) ^ 2 *
          Real.log ((n : ℝ) / ((d : ℝ) * σMin ^ 2)) ^ 2)) *
        (M.σ ^ 4 / σMin ^ 4) := by
  rw [slowDecayLogGridRankThreshold_apply] at hr_ge
  have hr_up : slowDecayLogGridUpperThreshold α M.optLam k lamMin ≤ M.sampleCov.rank :=
    (le_max_left _ _).trans hr_ge
  have hr_tail : (2 : ℝ) ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹)) ≤ M.sampleCov.rank :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hr_ge)
  have hr_lo : slowDecayLowerRankThreshold α M.optLam k lamMin κ ≤ M.sampleCov.rank :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hr_ge)
  have hup := (relSuboptimality_slow_decay_log_grid_upper M hσMin0 hσMin_lt hlamMin_def hoptLam_le
    hk_ge hδ_def hη_def hα0 hα1 hr_tail heig hj heps0 heps1 hopt_eq hψ hΓ).2 hr_up
  have hlo := relSuboptimality_slow_decay_log_grid_lower M hσMin0 hσMin_lt hlamMin_def hoptLam_le
    hk_ge hδ_def hη_def hα0 hα1 hr_tail heig hj heps0 heps1 hopt_eq hκ0 hκ1 hdiv hψ hΓ
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have hr_pos := rank_pos_of_slow_ge_log M hα1 hr_tail
  have hlamMin0 : 0 < lamMin := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    rw [hlamMin_def]; positivity
  rw [slowDecayLowerRankThreshold_apply] at hr_lo
  have hrpow := Real.rpow_le_rpow (by positivity) hr_lo h1m.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    one_div_mul_cancel h1m.ne', Real.rpow_one, ← Real.rpow_mul (by positivity),
    show α⁻¹ * (1 - α) = α⁻¹ - 1 by field_simp] at hrpow
  have h4 : 4 * (4 * (k : ℝ) * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) ≤
      (1 - α) * (M.sampleCov.rank : ℝ) ^ (1 - α) := by
    have hmul := mul_le_mul_of_nonneg_left hrpow h1m.le
    rwa [← mul_assoc, mul_div_cancel₀ _ h1m.ne'] at hmul
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 * (4 * k * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) /
      ((1 - α) * (M.sampleCov.rank : ℝ) ^ (1 - α)) := by
    have : 2 * (4 * k * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) /
        ((1 - α) * (M.sampleCov.rank : ℝ) ^ (1 - α)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  set D := scaledDist δ (Real.log M.optLam) (Γ.image Real.log)
  set L := Real.log ((n : ℝ) / ((d : ℝ) * σMin ^ 2))
  have hlo' : (min (1 - κ) κ ^ 2 / (512 * D ^ 2 * L ^ 2)) * (M.σ ^ 4 / σMin ^ 4) ≤
      (min (1 - κ) κ ^ 2 / (256 * D ^ 2 * L ^ 2)) *
        (1 - 2 * (4 * k * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) /
          ((1 - α) * (M.sampleCov.rank : ℝ) ^ (1 - α))) * (M.σ ^ 4 / σMin ^ 4) := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hhalf
        (by positivity : 0 ≤ min (1 - κ) κ ^ 2 / (256 * D ^ 2 * L ^ 2)))
      (by positivity : 0 ≤ M.σ ^ 4 / σMin ^ 4)
    exact hmul.trans_eq' (by ring)
  exact ⟨hlo'.trans hlo, hup⟩

/-- Two-sided slow power-law relative sub-optimality bounds comparing fixed-stepsize gradient
descent against logarithmic-grid ridge regression directly from grid avoidance
`M.optLam ∉ Γ` and `(η * M.optLam)⁻¹ ∉ {0, ..., k - 1}`. -/
theorem relSuboptimality_slow_decay_log_grid_of_not_mem
    (M : LinearRegressionModel n d Ω) {lamMin σMin α δ η : ℝ} {k : ℕ} {Γ : Finset ℝ}
    (hσMin0 : 0 < σMin) (hσMin_lt : σMin < M.σ / Real.sqrt 2)
    (hlamMin_def : lamMin = σMin ^ 2 * (d : ℝ) / (n : ℝ))
    (hoptLam_le : M.optLam ≤ 1) (hk_ge : 3 / lamMin ≤ (k : ℝ))
    (hδ_def : δ = Real.log (1 / lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hα0 : 0 < α) (hα1 : α < 1)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hψ : M.ψ = 1)
    (hΓ : Γ = (Finset.range k).image fun m : ℕ => Real.exp (-((m : ℝ) * δ)))
    (hnot_mem : M.optLam ∉ Γ)
    (hnot_nat : ∀ m : ℕ, m < k → (η * M.optLam)⁻¹ ≠ (m : ℝ)) :
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1,
      1 < slowDecayLogGridRankThreshold α M.optLam k lamMin κ ∧
      (slowDecayLogGridRankThreshold α M.optLam k lamMin κ ≤ M.sampleCov.rank →
        (min (1 - κ) κ ^ 2 /
            (512 * scaledDist δ (Real.log M.optLam) (Γ.image Real.log) ^ 2 *
              Real.log ((n : ℝ) / ((d : ℝ) * σMin ^ 2)) ^ 2)) *
            (M.σ ^ 4 / σMin ^ 4) ≤
          M.relSuboptimality (gdGrid η k) (logRidgeGrid lamMin k) ∧
        M.relSuboptimality (gdGrid η k) (logRidgeGrid lamMin k) ≤
          (20736 /
            (scaledDist δ (Real.log M.optLam) (Γ.image Real.log) ^ 2 *
              Real.log ((n : ℝ) / ((d : ℝ) * σMin ^ 2)) ^ 2)) *
            (M.σ ^ 4 / σMin ^ 4)) := by
  have hnot_mem' : M.optLam ∉ (Finset.range k).image (logRidgeGridLam lamMin k) := by
    intro hm; apply hnot_mem
    obtain ⟨m, hm_range, hm_eq⟩ := Finset.mem_image.mp hm
    rw [hΓ, hδ_def, ← hm_eq]; refine Finset.mem_image.mpr ⟨m, hm_range, ?_⟩
    rw [logRidgeGridLam_apply, mul_div_assoc]
  obtain ⟨hk2, hlamMin_half, _, _, j, hj, eps, ⟨heps0, heps1⟩, hlog_opt, _⟩ :=
    exists_logGrid_coords_of_not_mem M hσMin0 hσMin_lt hlamMin_def hoptLam_le hk_ge hψ hnot_mem'
  have hlamMin0 : 0 < lamMin := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    rw [hlamMin_def]; positivity
  have hlamMin_lt : lamMin < M.optLam := hlamMin_half.trans_lt (by linarith [M.optLam_pos])
  have hnot_nat' : ∀ m : ℕ, m < k → (k : ℝ) * lamMin / M.optLam ≠ (m : ℝ) := by
    intro m hm hEq; apply hnot_nat m hm
    rw [← hEq, hη_def]; have hopt_ne : M.optLam ≠ 0 := M.optLam_pos.ne'; field_simp
  obtain ⟨ℓ, κ, ⟨hκ0, hκ1⟩, hdiv⟩ :=
    exists_gd_frac_of_not_mem M (by omega) hlamMin0 hlamMin_lt hη_def hnot_nat'
  have hopt_eq : Real.log M.optLam = -((j + eps) * δ) := by rwa [hδ_def]
  refine ⟨κ, ⟨hκ0, hκ1⟩, one_lt_slowDecayLogGridRankThreshold hα0 hα1 M.optLam_pos, fun hr_ge => ?_⟩
  exact relSuboptimality_slow_decay_log_grid M hσMin0 hσMin_lt hlamMin_def hoptLam_le hk_ge
    hδ_def hη_def hα0 hα1 hr_ge heig hj heps0 heps1 hopt_eq hκ0 hκ1 hdiv hψ hΓ

end LogGridComparison

end Papers.arxiv_2108_11872
