module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cheng, Jiantang Zhang, Min Zhong,
   "Extract the information from the big data with randomly distributed noise",
   arXiv:2102.09128 (v1), https://arxiv.org/abs/2102.09128v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09128.Algorithm
public import Papers.arxiv_2102_09128.ErrorEstimates
public import Papers.arxiv_2102_09128.Statistics

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# High-Probability Convergence Rates, Optimal Group Scaling, and Benchmarks (Theorem 3.8)

This module formalizes under standard Lean axioms Theorem 3.8 (`\eqref{estimate11}`,
repaired `\eqref{estimate12}`, and `\eqref{final}`), Remark 3.9 (`\label{remark}`), the necessity
of the bounded-error / bounded-noise-ratio condition for `k ≥ 3`, and joint non-vacuity on the
Section 5 numerical benchmarks:

1. **High-probability intermediate estimates (`\eqref{estimate11}` and repaired
   `\eqref{estimate12}`)**:
   under `α = cBar * σ^2 / N` and the `1 - p` noise event `Δ_M^2 ≤ zBar_{M,p} σ^2 / N`,
   `norm_error_deriv_k_le_of_noise_le` and `norm_error_value_le_of_noise_le` specialize Lemma 3.4.
2. **Main convergence theorem (`\eqref{final}`, Theorem 3.8)**:
   - `norm_error_weakDeriv_le_of_noise_le`: for all `1 < k`, `0 < p < 0.37`, `0 < cBar`, `S₀ > 0`,
     and `y ∈ H^k(0, 1)` with `‖y'‖_{L^2(0, 1)} ≤ Q`, there exist `C₁, C₂ > 0` independent of
     `h_M, σ, N` such that whenever `M > k`, `N > k`, `h_M^2 / N < σ^2`, `σ^2 / N ≤ S₀`, and
     `Δ_M^2 ≤ zBar_{M,p} σ^2 / N`, every `0 ≤ j ≤ k - 1` satisfies
     `‖e^{(j)}‖_{L^2(0, 1)} ≤ C₁ h_M^{k - j} + C₂ (σ^2 / N)^{(k - j) / (2k)}`.
   - `norm_error_weakDeriv_le_k2_unconditional`: for `k = 2`, the same convergence estimate holds
     without any upper bound `S₀` on `σ^2 / N`.
   - `prob_error_weakDeriv_convergence`: full probabilistic Theorem 3.8 showing that for i.i.d.
     Gaussian noise `η_1, ..., η_{MN} ~ N(0, σ^2)`, the simultaneous event of `\eqref{important}`,
     `\eqref{estimate11}`, repaired `\eqref{estimate12}`, and `\eqref{final}` for all
     `0 ≤ j ≤ k - 1` holds with probability at least `1 - p`.
3. **Remark 3.9 and `k = 3` unbounded-noise sharpness**:
   - `norm_error_deriv_convergence_k2` and `optimal_group_scaling_k2`: `k = 2, j = 1` rate
     `O(h_M + (σ^2 / N)^{1/4})` and optimal group balance `N = L^{4/5}`, `M = L^{1/5}`.
   - `counterexample_k3_unbounded_noise`: for `k = 3`, a quadratic null-penalty mode `c σ x(1 - x)`
     grows linearly in `σ` as `σ → ∞` while `(σ^2 / N)^{1/3} = O(σ^{2/3})`, confirming the role of
     the bounded-error regime (`‖e‖^{2(k-1)/k} ≤ 1`, line 557) for `k ≥ 3`.
4. **Section 5 benchmark non-vacuity**: `benchmark1_joint_nonvacuity` and
   `benchmark2_joint_nonvacuity` verify joint satisfiability of all standing hypotheses on the two
   exact Section 5 cubic and quartic test functions.

## Main declarations

* `Papers.«arxiv-2102.09128».norm_error_deriv_k_le_of_noise_le`,
  `Papers.«arxiv-2102.09128».norm_error_value_le_of_noise_le`,
  `Papers.«arxiv-2102.09128».norm_error_weakDeriv_le_of_noise_le`,
  `Papers.«arxiv-2102.09128».norm_error_weakDeriv_le_k2_unconditional`,
  `Papers.«arxiv-2102.09128».prob_error_weakDeriv_convergence`
* `Papers.«arxiv-2102.09128».norm_error_deriv_convergence_k2`,
  `Papers.«arxiv-2102.09128».optimal_group_scaling_k2`,
  `Papers.«arxiv-2102.09128».counterexample_k3_unbounded_noise`
* `Papers.«arxiv-2102.09128».benchmark1_joint_nonvacuity`,
  `Papers.«arxiv-2102.09128».benchmark2_joint_nonvacuity`

## Source correspondence

* `stochastic_submit.tex` (`arXiv:2102.09128v1`):
  * Section 3, Theorem 3.8 (`\label{main}`, `\eqref{estimate11}`, `\eqref{estimate12}`,
    `\eqref{final}`, lines 527–607): `norm_error_deriv_k_le_of_noise_le`,
    `norm_error_value_le_of_noise_le`, `norm_error_weakDeriv_le_of_noise_le`,
    `norm_error_weakDeriv_le_k2_unconditional`, `prob_error_weakDeriv_convergence`.
  * Section 3, Remark 3.9 (`\label{remark}`, lines 609–615): `norm_error_deriv_convergence_k2`,
    `optimal_group_scaling_k2`.
  * Section 5, Numerical examples (lines 756–830): `benchmark1_joint_nonvacuity`,
    `benchmark2_joint_nonvacuity`.

## Formalization notes

* In `arXiv:2102.09128v1`, Theorem 3.8 equation `\eqref{estimate12}` (line 540) repeats the fine
  mesh `h = 1 / (M N)` in place of `h_M = 1 / M` (inherited from Lemma 3.4 `\eqref{estimate2}`),
  and line 557 assumes `‖e‖^{2(k-1)/k} ≤ ε₀ = 1` without proof; for `k ≥ 3`,
  `counterexample_k3_unbounded_noise` shows that an upper bound on `σ^2 / N` (or `‖e‖`) is indeed
  required when `σ → ∞`, whereas for `k = 2` (`norm_error_weakDeriv_le_k2_unconditional`) the
  bound holds uniformly for all `σ^2 > h_M^2 / N`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology

namespace Papers.arxiv_2102_09128

/-- **Theorem 3.8, estimate `\eqref{estimate11}`**: under `α = cBar * σ^2 / N` and the
`1 - p` noise event `Δ_M^2 ≤ zBar_{M,p} σ^2 / N`,
`‖e^{(k)}‖_{L^2(0, 1)} ≤ √(2 zBar_{M,p} / cBar + 2 Q^2 h_M^2 / (cBar N σ^2)) + 2 ‖y^{(k)}‖`. -/
theorem norm_error_deriv_k_le_of_noise_le {M N k : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hMk : k < M) {cBar σ p Q : ℝ} (hcBar : 0 < cBar) (hσ : 0 < σ) (_hp : p ∈ Set.Ioo 0 1)
    (y : TauCeti.Wkp volume unitIntervalOpen 2 k) (hQ : ‖weakDerivLpL 1 k hk y‖ ≤ Q)
    (yTilde : Fin M → ℝ)
    (hnoise : noiseGroupStatSq M yTilde
        (fun i ↦ groupExactMean M N
          (fun x ↦ contRep1DL 0 k hk y (Set.projIcc (0 : ℝ) 1 zero_le_one x)) i) ≤
      chiSqZBar M p * σ ^ 2 / (N : ℝ)) :
    let α : ℝ := cBar * σ ^ 2 / (N : ℝ)
    have hα : 0 < α := by positivity
    let fStar := tikhonovMinimizer hM hk hMk hα (endpointVal0 k hk y) (endpointVal1 k hk y) yTilde
    let e := fStar - y
    ‖weakDerivLpL k k le_rfl e‖ ≤
      √(2 * chiSqZBar M p / cBar +
          2 * Q ^ 2 * coarseMesh M ^ 2 / (cBar * (N : ℝ) * σ ^ 2)) +
        2 * ‖weakDerivLpL k k le_rfl y‖ := by
  intro α hα fStar e
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h1 := norm_error_deriv_k_le hM hN hk hMk hα y yTilde hQ
  dsimp only at h1
  let Y : Fin M → ℝ := fun i ↦ groupExactMean M N
    (fun x ↦ contRep1DL 0 k hk y (Set.projIcc (0 : ℝ) 1 zero_le_one x)) i
  have hterm1 : 2 * noiseGroupStatSq M yTilde Y / α ≤ 2 * chiSqZBar M p / cBar := by
    calc 2 * noiseGroupStatSq M yTilde Y / α
        ≤ 2 * (chiSqZBar M p * σ ^ 2 / (N : ℝ)) / α :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnoise zero_le_two) hα.le
      _ = 2 * chiSqZBar M p / cBar := by
          dsimp only [α]; field_simp [hcBar.ne', hNpos.ne', hσ2.ne']
  have hterm2 : 2 * Q ^ 2 * coarseMesh M ^ 2 / (α * (N : ℝ) ^ 2) =
      2 * Q ^ 2 * coarseMesh M ^ 2 / (cBar * (N : ℝ) * σ ^ 2) := by
    dsimp only [α]; field_simp [hcBar.ne', hNpos.ne', hσ2.ne']
  have hsqrt : √(2 * noiseGroupStatSq M yTilde Y / α +
      2 * Q ^ 2 * coarseMesh M ^ 2 / (α * (N : ℝ) ^ 2)) ≤
      √(2 * chiSqZBar M p / cBar +
        2 * Q ^ 2 * coarseMesh M ^ 2 / (cBar * (N : ℝ) * σ ^ 2)) :=
    Real.sqrt_le_sqrt (by linarith)
  exact h1.trans (add_le_add hsqrt le_rfl)

/-- **Theorem 3.8, repaired estimate `\eqref{estimate12}`**: under `α = cBar * σ^2 / N` and the
`1 - p` noise event `Δ_M^2 ≤ zBar_{M,p} σ^2 / N`,
`‖e‖_{L^2} ≤ h_M ‖e'‖_{L^2} + √((8 zBar_{M,p} σ^2 + 2 cBar σ^2 ‖y^{(k)}‖^2) / N +
  8 Q^2 h_M^2 / N^2)`. -/
theorem norm_error_value_le_of_noise_le {M N k : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hMk : k < M) {cBar σ p Q : ℝ} (hcBar : 0 < cBar) (hσ : 0 < σ) (_hp : p ∈ Set.Ioo 0 1)
    (y : TauCeti.Wkp volume unitIntervalOpen 2 k) (hQ : ‖weakDerivLpL 1 k hk y‖ ≤ Q)
    (yTilde : Fin M → ℝ)
    (hnoise : noiseGroupStatSq M yTilde
        (fun i ↦ groupExactMean M N
          (fun x ↦ contRep1DL 0 k hk y (Set.projIcc (0 : ℝ) 1 zero_le_one x)) i) ≤
      chiSqZBar M p * σ ^ 2 / (N : ℝ)) :
    let α : ℝ := cBar * σ ^ 2 / (N : ℝ)
    have hα : 0 < α := by positivity
    let fStar := tikhonovMinimizer hM hk hMk hα (endpointVal0 k hk y) (endpointVal1 k hk y) yTilde
    let e := fStar - y
    ‖TauCeti.Wkp.value k e‖ ≤
      coarseMesh M * ‖weakDerivLpL 1 k hk e‖ +
        √((8 * chiSqZBar M p * σ ^ 2 +
            2 * cBar * σ ^ 2 * ‖weakDerivLpL k k le_rfl y‖ ^ 2) / (N : ℝ) +
          8 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2) := by
  intro α hα fStar e
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2 := norm_error_value_le_coarseMesh hM hN hk hMk hα y yTilde hQ
  dsimp only at h2
  let Y : Fin M → ℝ := fun i ↦ groupExactMean M N
    (fun x ↦ contRep1DL 0 k hk y (Set.projIcc (0 : ℝ) 1 zero_le_one x)) i
  have hinside : 8 * noiseGroupStatSq M yTilde Y +
      8 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 +
      2 * α * ‖weakDerivLpL k k le_rfl y‖ ^ 2 ≤
      (8 * chiSqZBar M p * σ ^ 2 +
        2 * cBar * σ ^ 2 * ‖weakDerivLpL k k le_rfl y‖ ^ 2) / (N : ℝ) +
      8 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 := by
    have h8 : 8 * noiseGroupStatSq M yTilde Y ≤ 8 * (chiSqZBar M p * σ ^ 2 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hnoise (by norm_num)
    have hα_eq : 2 * α * ‖weakDerivLpL k k le_rfl y‖ ^ 2 =
        (2 * cBar * σ ^ 2 * ‖weakDerivLpL k k le_rfl y‖ ^ 2) / (N : ℝ) := by
      dsimp only [α]; ring
    rw [hα_eq]
    have hsum_div : 8 * (chiSqZBar M p * σ ^ 2 / (N : ℝ)) +
        (2 * cBar * σ ^ 2 * ‖weakDerivLpL k k le_rfl y‖ ^ 2) / (N : ℝ) =
        (8 * chiSqZBar M p * σ ^ 2 +
          2 * cBar * σ ^ 2 * ‖weakDerivLpL k k le_rfl y‖ ^ 2) / (N : ℝ) := by ring
    linarith
  exact h2.trans (add_le_add le_rfl (Real.sqrt_le_sqrt hinside))

private lemma young_mesh_delta {h δ : ℝ} (hh : 0 ≤ h) (hδ : 0 ≤ δ) {k : ℕ} (hk : 1 ≤ k) :
    h * δ ^ (((k : ℝ) - 1) / (k : ℝ)) ≤ h ^ k + δ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rcases eq_or_lt_of_le hk with rfl | hgt
    · simp
    · have hexp_ne : ((k : ℝ) - 1) / (k : ℝ) ≠ 0 := by
        have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hgt
        exact div_ne_zero (by linarith) hkpos.ne'
      rw [Real.zero_rpow hexp_ne, mul_zero]; positivity
  · rcases le_total h (δ ^ ((1 : ℝ) / (k : ℝ))) with hle | hge
    · calc h * δ ^ (((k : ℝ) - 1) / (k : ℝ))
          ≤ δ ^ ((1 : ℝ) / (k : ℝ)) * δ ^ (((k : ℝ) - 1) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hδ _)
        _ = δ ^ ((1 : ℝ) / (k : ℝ) + ((k : ℝ) - 1) / (k : ℝ)) :=
            (Real.rpow_add hδ_pos _ _).symm
        _ = δ ^ (1 : ℝ) := by
            congr 1; rw [← add_div, add_sub_cancel, div_self hkpos.ne']
        _ = δ := Real.rpow_one δ
        _ ≤ h ^ k + δ := le_add_of_nonneg_left (pow_nonneg hh k)
    · have hpow : δ ^ (((k : ℝ) - 1) / (k : ℝ)) ≤ h ^ (k - 1) := by
        have h1 : (δ ^ ((1 : ℝ) / (k : ℝ))) ^ (k - 1) ≤ h ^ (k - 1) :=
          pow_le_pow_left₀ (Real.rpow_nonneg hδ _) hge (k - 1)
        have h2 : (δ ^ ((1 : ℝ) / (k : ℝ))) ^ (k - 1) = δ ^ (((k : ℝ) - 1) / (k : ℝ)) := by
          rw [← Real.rpow_natCast (δ ^ ((1 : ℝ) / (k : ℝ))) (k - 1),
            ← Real.rpow_mul hδ, Nat.cast_sub hk, Nat.cast_one]
          congr 1; ring
        rwa [h2] at h1
      calc h * δ ^ (((k : ℝ) - 1) / (k : ℝ))
          ≤ h * h ^ (k - 1) := mul_le_mul_of_nonneg_left hpow hh
        _ = h ^ ((k - 1) + 1) := by rw [pow_succ']
        _ = h ^ k := by rw [Nat.sub_add_cancel hk]
        _ ≤ h ^ k + δ := le_add_of_nonneg_right hδ

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : (a + b) ^ m ≤ (2 * max a b) ^ m := pow_le_pow_left₀ (by positivity) h1 m
  have h3 : (max a b) ^ m ≤ a ^ m + b ^ m := by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab]; linarith [pow_nonneg ha m]
    · rw [max_eq_left hab]; linarith [pow_nonneg hb m]
  calc (a + b) ^ m ≤ (2 * max a b) ^ m := h2
    _ = (2 : ℝ) ^ m * (max a b) ^ m := mul_pow 2 (max a b) m
    _ ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := mul_le_mul_of_nonneg_left h3 (by positivity)

private lemma convergence_step_of_uniform_bounds {k : ℕ} (hk : 2 ≤ k) {A₀ B₀ E₀ : ℝ}
    (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hE₀ : 0 < E₀) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (j : ℕ) (hjk : j < k) (h δ : ℝ), 0 < h → h ≤ 1 → 0 < δ →
        ∀ (e : TauCeti.Wkp volume unitIntervalOpen 2 k),
          ‖weakDerivLpL k k le_rfl e‖ ≤ A₀ →
          ‖TauCeti.Wkp.value k e‖ ≤ h * ‖weakDerivLpL 1 k (by omega) e‖ + B₀ * δ →
          ‖TauCeti.Wkp.value k e‖ ≤ E₀ →
          ‖weakDerivLpL j k hjk.le e‖ ≤
            C₁ * h ^ (k - j) + C₂ * (δ ^ 2) ^ (((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let ε₀ : ℝ := max 1 (E₀ ^ (2 * ((k : ℝ) - 1) / (k : ℝ)) + 4 ^ (2 * (k - 1)))
  have hε₀ : 0 < ε₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨K, hK_pos, hK⟩ := sobolev_interpolation_wkp_l2_sq (by omega : 1 ≤ k) hε₀
  let Kstar : ℝ := (2 : ℝ) ^ (k - 1) * K ^ ((k : ℝ) / 2)
  have hKstar_pos : 0 < Kstar := by positivity
  let M_fac : ℝ := (1 + A₀ ^ 2) ^ ((k : ℝ) / 2)
  have hM_fac_pos : 0 < M_fac := by positivity
  let C1_1 : ℝ := Kstar * M_fac
  have hC1_1_pos : 0 < C1_1 := by positivity
  let C2_1 : ℝ := (C1_1 * B₀ ^ (k - 1)) ^ ((1 : ℝ) / (k : ℝ))
  have hC2_1_pos : 0 < C2_1 := by positivity
  let C_prime : ℝ := max C1_1 C2_1
  let C_dbl : ℝ := 2 * (2 * C_prime + B₀)
  have hC_dbl_pos : 0 < C_dbl := by positivity
  let C_mid : ℝ := √(K * (A₀ ^ 2 + C_dbl ^ 2)) * (2 : ℝ) ^ (k - 1)
  have hC_mid_pos : 0 < C_mid := by positivity
  let C_large : ℝ := √(K * (A₀ ^ 2 + E₀ ^ 2))
  have hC_large_pos : 0 < C_large := by positivity
  let C₁ : ℝ := max 1 (max (C1_1 + C2_1) C_mid)
  let C₂ : ℝ := max 1 (max (C2_1 + B₀) (max C_mid C_large))
  refine ⟨C₁, C₂, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun j hjk h δ hh0 hh1 hδ0 e hek he0 heE₀ ↦ ?_⟩
  have hdelta_pow : (δ ^ 2) ^ (((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ))) =
      δ ^ (((k : ℝ) - (j : ℝ)) / (k : ℝ)) := by
    rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ0.le, Nat.cast_ofNat]
    congr 1; field_simp [hkpos.ne']
  rw [hdelta_pow]
  have hj1_bound : ‖weakDerivLpL 1 k (by omega) e‖ ≤
      C1_1 * h ^ (k - 1) + C2_1 * δ ^ (((k : ℝ) - 1) / (k : ℝ)) := by
    rcases eq_or_lt_of_le (norm_nonneg (TauCeti.Wkp.value k e)) with hve0 | hve_pos
    · have hve_eq0 : TauCeti.Wkp.value k e = 0 := norm_eq_zero.mp hve0.symm
      rcases eq_or_lt_of_le (norm_nonneg (weakDerivLpL 1 k (by omega) e)) with he10 | he1_pos
      · linarith [show 0 ≤ C1_1 * h ^ (k - 1) + C2_1 * δ ^ (((k : ℝ) - 1) / (k : ℝ)) by positivity]
      · let ε : ℝ := min ε₀ (‖weakDerivLpL 1 k (by omega) e‖ ^ 2 / (2 * K * A₀ ^ 2))
        have hε_pos : 0 < ε := lt_min hε₀ (by positivity)
        have h1 := hK 1 (by omega) hε_pos (min_le_left _ _) e
        rw [hve_eq0, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h1
        have h2 : K * ε * ‖weakDerivLpL k k le_rfl e‖ ^ 2 ≤
            K * (‖weakDerivLpL 1 k (by omega) e‖ ^ 2 / (2 * K * A₀ ^ 2)) * A₀ ^ 2 := by
          gcongr
          exact min_le_right _ _
        have h3 : K * (‖weakDerivLpL 1 k (by omega) e‖ ^ 2 / (2 * K * A₀ ^ 2)) * A₀ ^ 2 =
            ‖weakDerivLpL 1 k (by omega) e‖ ^ 2 / 2 := by
          field_simp [hK_pos.ne', hA₀.ne']
        linarith [sq_pos_of_pos he1_pos]
    · let ε : ℝ := ‖TauCeti.Wkp.value k e‖ ^ (2 * ((k : ℝ) - 1) / (k : ℝ))
      have hexp_pos : 0 < 2 * ((k : ℝ) - 1) / (k : ℝ) := by positivity
      have hε_pos : 0 < ε := Real.rpow_pos_of_pos hve_pos _
      have hε_le : ε ≤ ε₀ :=
        (Real.rpow_le_rpow (norm_nonneg _) heE₀ hexp_pos.le).trans
          ((le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _))
      have h1 := hK 1 (by omega) hε_pos hε_le e
      rw [Nat.cast_one] at h1
      have h_rpow_eq : K * ε ^ (-(1 : ℝ) / ((k : ℝ) - 1)) * ‖TauCeti.Wkp.value k e‖ ^ 2 =
          K * ε := by
        dsimp only [ε]
        rw [mul_assoc, ← Real.rpow_mul (norm_nonneg _),
          ← Real.rpow_natCast ‖TauCeti.Wkp.value k e‖ 2, ← Real.rpow_add hve_pos]
        congr 2; field_simp [hkpos.ne', hkm1_pos.ne']; ring
      rw [h_rpow_eq] at h1
      have hsq : ‖weakDerivLpL 1 k (by omega) e‖ ^ 2 ≤ K * (1 + A₀ ^ 2) * ε := by
        have h2 : K * ε * ‖weakDerivLpL k k le_rfl e‖ ^ 2 ≤ K * ε * A₀ ^ 2 := by gcongr
        linarith
      have hpow_k : ‖weakDerivLpL 1 k (by omega) e‖ ^ k ≤
          K ^ ((k : ℝ) / 2) * M_fac * ‖TauCeti.Wkp.value k e‖ ^ (k - 1) := by
        have hk2_pos : 0 < (k : ℝ) / 2 := by positivity
        have hr1 : (‖weakDerivLpL 1 k (by omega) e‖ ^ 2) ^ ((k : ℝ) / 2) ≤
            (K * (1 + A₀ ^ 2) * ε) ^ ((k : ℝ) / 2) :=
          Real.rpow_le_rpow (sq_nonneg _) hsq hk2_pos.le
        have hlhs : (‖weakDerivLpL 1 k (by omega) e‖ ^ 2) ^ ((k : ℝ) / 2) =
            ‖weakDerivLpL 1 k (by omega) e‖ ^ k := by
          rw [← Real.rpow_natCast ‖weakDerivLpL 1 k (by omega) e‖ 2,
            ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
            mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
        have hrhs : (K * (1 + A₀ ^ 2) * ε) ^ ((k : ℝ) / 2) =
            K ^ ((k : ℝ) / 2) * M_fac * ‖TauCeti.Wkp.value k e‖ ^ (k - 1) := by
          rw [Real.mul_rpow (by positivity) hε_pos.le, Real.mul_rpow hK_pos.le (by positivity)]
          dsimp only [M_fac, ε]
          rw [← Real.rpow_mul (norm_nonneg _)]
          have hexp : 2 * ((k : ℝ) - 1) / (k : ℝ) * ((k : ℝ) / 2) = ((k - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hkpos.ne']
          rw [hexp, Real.rpow_natCast]
        rwa [hlhs, hrhs] at hr1
      have hve_pow : ‖TauCeti.Wkp.value k e‖ ^ (k - 1) ≤
          (2 : ℝ) ^ (k - 1) * (h ^ (k - 1) * ‖weakDerivLpL 1 k (by omega) e‖ ^ (k - 1) +
            B₀ ^ (k - 1) * δ ^ (k - 1)) := by
        calc ‖TauCeti.Wkp.value k e‖ ^ (k - 1)
            ≤ (h * ‖weakDerivLpL 1 k (by omega) e‖ + B₀ * δ) ^ (k - 1) :=
              pow_le_pow_left₀ (norm_nonneg _) he0 (k - 1)
          _ ≤ (2 : ℝ) ^ (k - 1) * ((h * ‖weakDerivLpL 1 k (by omega) e‖) ^ (k - 1) +
                (B₀ * δ) ^ (k - 1)) :=
              add_pow_le_two_pow_mul (by positivity) (by positivity) (k - 1)
          _ = (2 : ℝ) ^ (k - 1) * (h ^ (k - 1) * ‖weakDerivLpL 1 k (by omega) e‖ ^ (k - 1) +
                B₀ ^ (k - 1) * δ ^ (k - 1)) := by rw [mul_pow, mul_pow]
      have hpoly : ‖weakDerivLpL 1 k (by omega) e‖ ^ k ≤
          C1_1 * h ^ (k - 1) * ‖weakDerivLpL 1 k (by omega) e‖ ^ (k - 1) +
            C1_1 * B₀ ^ (k - 1) * δ ^ (k - 1) := by
        have hmul := mul_le_mul_of_nonneg_left hve_pow
          (show 0 ≤ K ^ ((k : ℝ) / 2) * M_fac by positivity)
        refine hpow_k.trans (hmul.trans_eq ?_)
        dsimp only [C1_1, Kstar]; ring
      rcases le_or_gt ‖weakDerivLpL 1 k (by omega) e‖ (C1_1 * h ^ (k - 1)) with hcase1 | hcase2
      · linarith [show 0 ≤ C2_1 * δ ^ (((k : ℝ) - 1) / (k : ℝ)) by positivity]
      · let r : ℝ := ‖weakDerivLpL 1 k (by omega) e‖ - C1_1 * h ^ (k - 1)
        have hr_pos : 0 < r := by linarith
        have hr_le : r ≤ ‖weakDerivLpL 1 k (by omega) e‖ := by
          dsimp only [r]; linarith [show 0 ≤ C1_1 * h ^ (k - 1) by positivity]
        have hrk : r ^ k ≤ C1_1 * B₀ ^ (k - 1) * δ ^ (k - 1) := by
          have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
          have h1 : r ^ k = r ^ (k - 1) * r := by
            conv_lhs => rw [hk_eq]
            rw [pow_succ]
          have h2 : r ^ (k - 1) * r ≤ ‖weakDerivLpL 1 k (by omega) e‖ ^ (k - 1) * r :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr_pos.le hr_le (k - 1)) hr_pos.le
          have h3 : ‖weakDerivLpL 1 k (by omega) e‖ ^ (k - 1) * r =
              ‖weakDerivLpL 1 k (by omega) e‖ ^ k -
                C1_1 * h ^ (k - 1) * ‖weakDerivLpL 1 k (by omega) e‖ ^ (k - 1) := by
            have hpow : ‖weakDerivLpL 1 k (by omega) e‖ ^ k =
                ‖weakDerivLpL 1 k (by omega) e‖ ^ (k - 1) *
                  ‖weakDerivLpL 1 k (by omega) e‖ := by
              have hbase := pow_succ ‖weakDerivLpL 1 k (by omega) e‖ (k - 1)
              rwa [← hk_eq] at hbase
            dsimp only [r]; rw [hpow]; ring
          linarith
        have hr_bound : r ≤ C2_1 * δ ^ (((k : ℝ) - 1) / (k : ℝ)) := by
          have hk1_pos : 0 < (1 : ℝ) / (k : ℝ) := by positivity
          have hp := Real.rpow_le_rpow (pow_nonneg hr_pos.le k) hrk hk1_pos.le
          have hl : (r ^ k) ^ ((1 : ℝ) / (k : ℝ)) = r := by
            rw [← Real.rpow_natCast r k, ← Real.rpow_mul hr_pos.le,
              mul_one_div_cancel hkpos.ne', Real.rpow_one]
          have hr_eq : (C1_1 * B₀ ^ (k - 1) * δ ^ (k - 1)) ^ ((1 : ℝ) / (k : ℝ)) =
              C2_1 * δ ^ (((k : ℝ) - 1) / (k : ℝ)) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
            dsimp only [C2_1]
            rw [← Real.rpow_natCast δ (k - 1), ← Real.rpow_mul hδ0.le,
              Nat.cast_sub (by omega), Nat.cast_one, mul_one_div]
          rwa [hl, hr_eq] at hp
        dsimp only [r] at hr_bound; linarith
  have hj0_bound : ‖TauCeti.Wkp.value k e‖ ≤ (C1_1 + C2_1) * h ^ k + (C2_1 + B₀) * δ := by
    have hmul := mul_le_mul_of_nonneg_left hj1_bound hh0.le
    have hyoung := young_mesh_delta hh0.le hδ0.le (by omega : 1 ≤ k)
    have hh_pow : h * (C1_1 * h ^ (k - 1)) = C1_1 * h ^ k := by
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      conv_rhs => rw [hk_eq, pow_succ']
      ring
    linarith [mul_le_mul_of_nonneg_left hyoung hC2_1_pos.le]
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · rw [weakDerivLpL_zero]
    have hδ1 : δ ^ (((k : ℝ) - (0 : ℕ)) / (k : ℝ)) = δ := by
      simp [div_self hkpos.ne']
    rw [hδ1]
    have hC1_ge : C1_1 + C2_1 ≤ C₁ := (le_max_left _ _).trans (le_max_right _ _)
    have hC2_ge : C2_1 + B₀ ≤ C₂ := (le_max_left _ _).trans (le_max_right _ _)
    exact hj0_bound.trans (add_le_add
      (mul_le_mul_of_nonneg_right hC1_ge (pow_nonneg hh0.le k))
      (mul_le_mul_of_nonneg_right hC2_ge hδ0.le))
  · let R : ℝ := h + δ ^ ((1 : ℝ) / (k : ℝ))
    have hR_pos : 0 < R := by positivity
    have hkj_pos : (0 : ℝ) < (k : ℝ) - (j : ℝ) := by
      have : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
      linarith
    rcases le_or_gt R 2 with hR2 | hR2
    · let ε : ℝ := R ^ (2 * ((k : ℝ) - (j : ℝ)))
      have hε_pos : 0 < ε := Real.rpow_pos_of_pos hR_pos _
      have hε_le : ε ≤ ε₀ := by
        have h1 : ε ≤ 2 ^ (2 * ((k : ℝ) - (j : ℝ))) :=
          Real.rpow_le_rpow hR_pos.le hR2 (by positivity)
        have h2 : 2 ^ (2 * ((k : ℝ) - (j : ℝ))) ≤ (2 : ℝ) ^ (2 * (k - 1)) := by
          have hexp_le : 2 * ((k : ℝ) - (j : ℝ)) ≤ ((2 * (k - 1) : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one]
            have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_pos
            linarith
          calc (2 : ℝ) ^ (2 * ((k : ℝ) - (j : ℝ)))
              ≤ (2 : ℝ) ^ ((2 * (k - 1) : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
            _ = (2 : ℝ) ^ (2 * (k - 1)) := Real.rpow_natCast 2 _
        have h3 : (2 : ℝ) ^ (2 * (k - 1)) ≤ (4 : ℝ) ^ (2 * (k - 1)) :=
          pow_le_pow_left₀ zero_le_two (by norm_num) _
        exact h1.trans (h2.trans (h3.trans ((le_add_of_nonneg_left (by positivity)).trans
          (le_max_right _ _))))
      have he_R : ‖TauCeti.Wkp.value k e‖ ≤ C_dbl * R ^ k := by
        have hhR : h ^ k ≤ R ^ k :=
          pow_le_pow_left₀ hh0.le (le_add_of_nonneg_right (by positivity)) k
        have hδR : δ ≤ R ^ k := by
          have h1 : (δ ^ ((1 : ℝ) / (k : ℝ))) ^ k ≤ R ^ k :=
            pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left hh0.le) k
          have h2 : (δ ^ ((1 : ℝ) / (k : ℝ))) ^ k = δ := by
            rw [← Real.rpow_natCast (δ ^ ((1 : ℝ) / (k : ℝ))) k, ← Real.rpow_mul hδ0.le,
              one_div_mul_cancel hkpos.ne', Real.rpow_one]
          rwa [h2] at h1
        have hC1_le : C1_1 + C2_1 ≤ 2 * C_prime + B₀ := by
          dsimp only [C_prime]
          linarith [le_max_left C1_1 C2_1, le_max_right C1_1 C2_1, hB₀]
        have hC2_le : C2_1 + B₀ ≤ 2 * C_prime + B₀ := by
          dsimp only [C_prime]
          linarith [le_max_right C1_1 C2_1, hC1_1_pos]
        calc ‖TauCeti.Wkp.value k e‖
            ≤ (C1_1 + C2_1) * h ^ k + (C2_1 + B₀) * δ := hj0_bound
          _ ≤ (2 * C_prime + B₀) * R ^ k + (2 * C_prime + B₀) * R ^ k := by gcongr
          _ = C_dbl * R ^ k := by dsimp only [C_dbl]; ring
      have h1 := hK j hjk hε_pos hε_le e
      have h2 : K * ε * ‖weakDerivLpL k k le_rfl e‖ ^ 2 ≤ K * A₀ ^ 2 * ε := by
        have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hek 2)
          (show 0 ≤ K * ε by positivity)
        linarith
      have h3 : K * ε ^ (-(j : ℝ) / ((k : ℝ) - (j : ℝ))) * ‖TauCeti.Wkp.value k e‖ ^ 2 ≤
          K * C_dbl ^ 2 * ε := by
        have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he_R 2)
          (show 0 ≤ K * ε ^ (-(j : ℝ) / ((k : ℝ) - (j : ℝ))) by positivity)
        refine hmul.trans_eq ?_
        have hrpow_combine : ε ^ (-(j : ℝ) / ((k : ℝ) - (j : ℝ))) * (R ^ k) ^ 2 = ε := by
          dsimp only [ε]
          rw [← Real.rpow_mul hR_pos.le, ← Real.rpow_natCast (R ^ k) 2,
            ← Real.rpow_natCast R k, ← Real.rpow_mul hR_pos.le, ← Real.rpow_add hR_pos]
          congr 1; field_simp [hkj_pos.ne']; ring
        calc K * ε ^ (-(j : ℝ) / ((k : ℝ) - (j : ℝ))) * (C_dbl * R ^ k) ^ 2
            = K * C_dbl ^ 2 * (ε ^ (-(j : ℝ) / ((k : ℝ) - (j : ℝ))) * (R ^ k) ^ 2) := by ring
          _ = K * C_dbl ^ 2 * ε := by rw [hrpow_combine]
      have hsq : ‖weakDerivLpL j k hjk.le e‖ ^ 2 ≤
          (√(K * (A₀ ^ 2 + C_dbl ^ 2)) * R ^ (k - j)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast R (k - j),
          ← Real.rpow_natCast (R ^ ((k - j : ℕ) : ℝ)) 2, ← Real.rpow_mul hR_pos.le,
          Nat.cast_sub hjk.le, Nat.cast_ofNat]
        have heq_exp : ((k : ℝ) - (j : ℝ)) * 2 = 2 * ((k : ℝ) - (j : ℝ)) := by ring
        rw [heq_exp]
        change ‖weakDerivLpL j k hjk.le e‖ ^ 2 ≤ K * (A₀ ^ 2 + C_dbl ^ 2) * ε
        linarith
      have hle := sq_le_sq.mp hsq
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at hle
      have hR_split : R ^ (k - j) ≤
          (2 : ℝ) ^ (k - 1) * (h ^ (k - j) + δ ^ (((k : ℝ) - (j : ℝ)) / (k : ℝ))) := by
        have hpow_le : (2 : ℝ) ^ (k - j) ≤ (2 : ℝ) ^ (k - 1) :=
          pow_le_pow_right₀ one_le_two (by omega)
        have hδ_term : (δ ^ ((1 : ℝ) / (k : ℝ))) ^ (k - j) =
            δ ^ (((k : ℝ) - (j : ℝ)) / (k : ℝ)) := by
          rw [← Real.rpow_natCast (δ ^ ((1 : ℝ) / (k : ℝ))) (k - j),
            ← Real.rpow_mul hδ0.le, Nat.cast_sub hjk.le, one_div_mul_eq_div]
        calc R ^ (k - j)
            ≤ (2 : ℝ) ^ (k - j) * (h ^ (k - j) + (δ ^ ((1 : ℝ) / (k : ℝ))) ^ (k - j)) :=
              add_pow_le_two_pow_mul hh0.le (by positivity) (k - j)
          _ ≤ (2 : ℝ) ^ (k - 1) * (h ^ (k - j) + δ ^ (((k : ℝ) - (j : ℝ)) / (k : ℝ))) := by
              rw [hδ_term]; gcongr
      have hC1_ge : C_mid ≤ C₁ := (le_max_right _ _).trans (le_max_right _ _)
      have hC2_ge : C_mid ≤ C₂ :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc ‖weakDerivLpL j k hjk.le e‖
          ≤ √(K * (A₀ ^ 2 + C_dbl ^ 2)) * R ^ (k - j) := hle
        _ ≤ C_mid * (h ^ (k - j) + δ ^ (((k : ℝ) - (j : ℝ)) / (k : ℝ))) := by
            dsimp only [C_mid]; nlinarith [show 0 ≤ √(K * (A₀ ^ 2 + C_dbl ^ 2)) by positivity]
        _ ≤ C₁ * h ^ (k - j) + C₂ * δ ^ (((k : ℝ) - (j : ℝ)) / (k : ℝ)) := by
            have : C_mid * (h ^ (k - j) + δ ^ (((k : ℝ) - (j : ℝ)) / (k : ℝ))) =
                C_mid * h ^ (k - j) + C_mid * δ ^ (((k : ℝ) - (j : ℝ)) / (k : ℝ)) := by ring
            rw [this]; gcongr
    · have hδ1 : 1 < δ ^ ((1 : ℝ) / (k : ℝ)) := by dsimp only [R] at hR2; linarith
      have hδ_pow_ge : 1 ≤ δ ^ (((k : ℝ) - (j : ℝ)) / (k : ℝ)) := by
        have h1 : (1 : ℝ) ^ (k - j) ≤ (δ ^ ((1 : ℝ) / (k : ℝ))) ^ (k - j) :=
          pow_le_pow_left₀ zero_le_one hδ1.le (k - j)
        rw [one_pow, ← Real.rpow_natCast (δ ^ ((1 : ℝ) / (k : ℝ))) (k - j),
          ← Real.rpow_mul hδ0.le, Nat.cast_sub hjk.le, one_div_mul_eq_div] at h1
        exact h1
      have h1 := hK j hjk zero_lt_one (le_max_left _ _) e
      rw [mul_one, Real.one_rpow, mul_one] at h1
      have hsq : ‖weakDerivLpL j k hjk.le e‖ ^ 2 ≤ C_large ^ 2 := by
        dsimp only [C_large]; rw [Real.sq_sqrt (by positivity)]
        have hk_sq : K * ‖weakDerivLpL k k le_rfl e‖ ^ 2 ≤ K * A₀ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hek 2) hK_pos.le
        have h0_sq : K * ‖TauCeti.Wkp.value k e‖ ^ 2 ≤ K * E₀ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) heE₀ 2) hK_pos.le
        linarith
      have hle := sq_le_sq.mp hsq
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hC_large_pos.le] at hle
      have hC2_ge : C_large ≤ C₂ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc ‖weakDerivLpL j k hjk.le e‖
          ≤ C_large := hle
        _ = C_large * 1 := (mul_one _).symm
        _ ≤ C₂ * δ ^ (((k : ℝ) - (j : ℝ)) / (k : ℝ)) :=
            mul_le_mul hC2_ge hδ_pow_ge zero_le_one (by positivity)
        _ ≤ C₁ * h ^ (k - j) + C₂ * δ ^ (((k : ℝ) - (j : ℝ)) / (k : ℝ)) :=
            le_add_of_nonneg_left (by positivity)

private lemma chiSqZBar_two_pos_and_le {M : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 0.37) : 0 < chiSqZBar 2 p ∧ chiSqZBar M p ≤ chiSqZBar 2 p :=
  ⟨lt_trans zero_lt_one (one_lt_chiSqZBar (by decide : 1 ≤ 2) ⟨hp0, by linarith⟩),
    chiSqZBar_le_of_le (by decide : 1 ≤ 2) hM ⟨hp0, by linarith⟩⟩

private lemma norm_error_deriv_k_le_uniform {M N k : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N)
    (hk : 1 ≤ k) (hMk : k < M) {cBar σ p Q : ℝ} (hcBar : 0 < cBar) (hσ : 0 < σ)
    (hp0 : 0 < p) (hp1 : p < 0.37) (hmesh_noise : coarseMesh M ^ 2 / (N : ℝ) < σ ^ 2)
    (y : TauCeti.Wkp volume unitIntervalOpen 2 k) (hQ : ‖weakDerivLpL 1 k hk y‖ ≤ Q)
    (yTilde : Fin M → ℝ)
    (hnoise : noiseGroupStatSq M yTilde
        (fun i ↦ groupExactMean M N
          (fun x ↦ contRep1DL 0 k hk y (Set.projIcc (0 : ℝ) 1 zero_le_one x)) i) ≤
      chiSqZBar M p * σ ^ 2 / (N : ℝ)) :
    let α : ℝ := cBar * σ ^ 2 / (N : ℝ)
    have hα : 0 < α := mul_pos (mul_pos hcBar (sq_pos_of_pos hσ))
      (inv_pos.mpr (Nat.cast_pos.mpr hN))
    let fStar := tikhonovMinimizer (by omega : 1 ≤ M) hk hMk hα (endpointVal0 k hk y)
      (endpointVal1 k hk y) yTilde
    let e := fStar - y
    ‖weakDerivLpL k k le_rfl e‖ ≤
      √(2 * chiSqZBar 2 p / cBar + 2 * Q ^ 2 / cBar) + 2 * ‖weakDerivLpL k k le_rfl y‖ := by
  intro α hα fStar e
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  obtain ⟨_, hz_le⟩ := chiSqZBar_two_pos_and_le hM hp0 hp1
  have hratio1 : coarseMesh M ^ 2 / ((N : ℝ) * σ ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity), ← div_le_iff₀' hNpos]
    exact hmesh_noise.le
  have h1 := norm_error_deriv_k_le_of_noise_le (by omega : 1 ≤ M) hN hk hMk hcBar hσ
    ⟨hp0, by linarith⟩ y hQ yTilde hnoise
  dsimp only at h1
  have ht1 : 2 * chiSqZBar M p / cBar ≤ 2 * chiSqZBar 2 p / cBar := by gcongr
  have ht2 : 2 * Q ^ 2 * coarseMesh M ^ 2 / (cBar * (N : ℝ) * σ ^ 2) ≤ 2 * Q ^ 2 / cBar := by
    have heq : 2 * Q ^ 2 * coarseMesh M ^ 2 / (cBar * (N : ℝ) * σ ^ 2) =
        (2 * Q ^ 2 / cBar) * (coarseMesh M ^ 2 / ((N : ℝ) * σ ^ 2)) := by ring
    rw [heq]; nlinarith [show 0 ≤ 2 * Q ^ 2 / cBar by positivity]
  have hsq : √(2 * chiSqZBar M p / cBar +
      2 * Q ^ 2 * coarseMesh M ^ 2 / (cBar * (N : ℝ) * σ ^ 2)) ≤
      √(2 * chiSqZBar 2 p / cBar + 2 * Q ^ 2 / cBar) :=
    Real.sqrt_le_sqrt (by linarith)
  exact h1.trans (add_le_add hsq le_rfl)

private lemma norm_error_value_le_linear_noise {M N k : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N)
    (hk : 1 ≤ k) (hMk : k < M) {cBar σ p Q : ℝ} (hcBar : 0 < cBar) (hσ : 0 < σ)
    (hp0 : 0 < p) (hp1 : p < 0.37) (hmesh_noise : coarseMesh M ^ 2 / (N : ℝ) < σ ^ 2)
    (y : TauCeti.Wkp volume unitIntervalOpen 2 k) (hQ : ‖weakDerivLpL 1 k hk y‖ ≤ Q)
    (yTilde : Fin M → ℝ)
    (hnoise : noiseGroupStatSq M yTilde
        (fun i ↦ groupExactMean M N
          (fun x ↦ contRep1DL 0 k hk y (Set.projIcc (0 : ℝ) 1 zero_le_one x)) i) ≤
      chiSqZBar M p * σ ^ 2 / (N : ℝ)) :
    let α : ℝ := cBar * σ ^ 2 / (N : ℝ)
    have hα : 0 < α := div_pos (mul_pos hcBar (sq_pos_of_pos hσ)) (Nat.cast_pos.mpr hN)
    let fStar := tikhonovMinimizer (by omega : 1 ≤ M) hk hMk hα (endpointVal0 k hk y)
      (endpointVal1 k hk y) yTilde
    let e := fStar - y
    ‖TauCeti.Wkp.value k e‖ ≤
      coarseMesh M * ‖weakDerivLpL 1 k hk e‖ +
        (√(8 * chiSqZBar 2 p + 2 * cBar * ‖weakDerivLpL k k le_rfl y‖ ^ 2 + 8 * Q ^ 2) + 1) *
          √(σ ^ 2 / (N : ℝ)) := by
  intro α hα fStar e
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  obtain ⟨hz2_pos, hz_le⟩ := chiSqZBar_two_pos_and_le hM hp0 hp1
  have hratio2 : coarseMesh M ^ 2 / (N : ℝ) ^ 2 ≤ σ ^ 2 / (N : ℝ) := by
    rw [sq (N : ℝ), ← div_div]
    exact div_le_div_of_nonneg_right hmesh_noise.le hNpos.le
  let B₀ : ℝ := √(8 * chiSqZBar 2 p + 2 * cBar * ‖weakDerivLpL k k le_rfl y‖ ^ 2 + 8 * Q ^ 2) + 1
  let δ : ℝ := √(σ ^ 2 / (N : ℝ))
  have hδ_sq : δ ^ 2 = σ ^ 2 / (N : ℝ) := Real.sq_sqrt (by positivity)
  have h2 := norm_error_value_le_of_noise_le (by omega : 1 ≤ M) hN hk hMk hcBar hσ
    ⟨hp0, by linarith⟩ y hQ yTilde hnoise
  dsimp only at h2
  have hinside : (8 * chiSqZBar M p * σ ^ 2 +
      2 * cBar * σ ^ 2 * ‖weakDerivLpL k k le_rfl y‖ ^ 2) / (N : ℝ) +
      8 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 ≤ (B₀ * δ) ^ 2 := by
    rw [mul_pow, hδ_sq]
    have hB_sq : (8 * chiSqZBar 2 p + 2 * cBar * ‖weakDerivLpL k k le_rfl y‖ ^ 2 + 8 * Q ^ 2) ≤
        B₀ ^ 2 := by
      have hs : √(8 * chiSqZBar 2 p + 2 * cBar * ‖weakDerivLpL k k le_rfl y‖ ^ 2 + 8 * Q ^ 2) ≤
          B₀ := by dsimp only [B₀]; linarith
      have hsq2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      rwa [Real.sq_sqrt (by positivity)] at hsq2
    have hterm1 : (8 * chiSqZBar M p * σ ^ 2 +
        2 * cBar * σ ^ 2 * ‖weakDerivLpL k k le_rfl y‖ ^ 2) / (N : ℝ) ≤
        (8 * chiSqZBar 2 p + 2 * cBar * ‖weakDerivLpL k k le_rfl y‖ ^ 2) * (σ ^ 2 / (N : ℝ)) := by
      have heq : (8 * chiSqZBar M p * σ ^ 2 +
          2 * cBar * σ ^ 2 * ‖weakDerivLpL k k le_rfl y‖ ^ 2) / (N : ℝ) =
          (8 * chiSqZBar M p + 2 * cBar * ‖weakDerivLpL k k le_rfl y‖ ^ 2) *
            (σ ^ 2 / (N : ℝ)) := by ring
      rw [heq]; gcongr
    have hterm2 : 8 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 ≤
        (8 * Q ^ 2) * (σ ^ 2 / (N : ℝ)) := by
      have heq : 8 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 =
          (8 * Q ^ 2) * (coarseMesh M ^ 2 / (N : ℝ) ^ 2) := by ring
      rw [heq]; gcongr
    nlinarith [show 0 ≤ σ ^ 2 / (N : ℝ) by positivity]
  have hsqrt : √((8 * chiSqZBar M p * σ ^ 2 +
      2 * cBar * σ ^ 2 * ‖weakDerivLpL k k le_rfl y‖ ^ 2) / (N : ℝ) +
      8 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2) ≤ B₀ * δ := by
    have hs := Real.sqrt_le_sqrt hinside
    rwa [Real.sqrt_sq (by positivity)] at hs
  exact h2.trans (add_le_add le_rfl hsqrt)

private lemma norm_error_value_le_of_uniform_bounds {M N k : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N)
    (hk : 1 ≤ k) (hMk : k < M) {cBar σ p Q S₀ : ℝ} (hcBar : 0 < cBar) (hσ : 0 < σ)
    (hp0 : 0 < p) (hp1 : p < 0.37) (hmesh_noise : coarseMesh M ^ 2 / (N : ℝ) < σ ^ 2)
    (hnoise_max : σ ^ 2 / (N : ℝ) ≤ S₀)
    (y : TauCeti.Wkp volume unitIntervalOpen 2 k) (hQ : ‖weakDerivLpL 1 k hk y‖ ≤ Q)
    (yTilde : Fin M → ℝ)
    (hnoise : noiseGroupStatSq M yTilde
        (fun i ↦ groupExactMean M N
          (fun x ↦ contRep1DL 0 k hk y (Set.projIcc (0 : ℝ) 1 zero_le_one x)) i) ≤
      chiSqZBar M p * σ ^ 2 / (N : ℝ)) :
    let fStar := tikhonovMinimizer (by omega : 1 ≤ M) hk hMk
      (show 0 < cBar * σ ^ 2 / (N : ℝ) by positivity)
      (endpointVal0 k hk y) (endpointVal1 k hk y) yTilde
    let e := fStar - y
    ‖TauCeti.Wkp.value k e‖ ≤
      (Classical.choose (norm_value_le_stepProjL_add_weakDerivLpL hk)) *
        √((8 * chiSqZBar 2 p + 2 * cBar * ‖weakDerivLpL k k le_rfl y‖ ^ 2 + 8 * Q ^ 2) * S₀) +
      ((Classical.choose (norm_value_le_stepProjL_add_weakDerivLpL hk)) + 1) *
        (√(2 * chiSqZBar 2 p / cBar + 2 * Q ^ 2 / cBar) + 2 * ‖weakDerivLpL k k le_rfl y‖) := by
  intro fStar e
  let α : ℝ := cBar * σ ^ 2 / (N : ℝ)
  have hα : 0 < α := by positivity
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  obtain ⟨hz2_pos, hz_le⟩ := chiSqZBar_two_pos_and_le hM hp0 hp1
  have hS₀_pos : 0 < S₀ := lt_of_lt_of_le (by positivity) hnoise_max
  have hratio2 : coarseMesh M ^ 2 / (N : ℝ) ^ 2 ≤ S₀ := by
    have h1 : coarseMesh M ^ 2 / (N : ℝ) ^ 2 ≤ σ ^ 2 / (N : ℝ) := by
      rw [sq (N : ℝ), ← div_div]
      exact div_le_div_of_nonneg_right hmesh_noise.le hNpos.le
    exact h1.trans hnoise_max
  let κ := Classical.choose (norm_value_le_stepProjL_add_weakDerivLpL hk)
  have hκ_spec := Classical.choose_spec (norm_value_le_stepProjL_add_weakDerivLpL hk)
  have hκ_pos : 0 < κ := hκ_spec.1
  let yCont : ℝ → ℝ := fun x ↦ contRep1DL 0 k hk y (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  let Y : Fin M → ℝ := fun i ↦ groupExactMean M N yCont i
  let ve := TauCeti.Wkp.value k e
  have hproj_sq : ‖stepProjL M ve‖ ^ 2 ≤
      (8 * chiSqZBar 2 p + 2 * cBar * ‖weakDerivLpL k k le_rfl y‖ ^ 2 + 8 * Q ^ 2) * S₀ := by
    have hps := norm_stepProjL_sq hM1 ve
    have hcell_e : ∀ i : Fin M,
        (cellAvgLp M i ve) ^ 2 ≤
          2 * ((cellAvgWkp M k i y - yTilde i) ^ 2 + (yTilde i - cellAvgWkp M k i fStar) ^ 2) :=
      fun i ↦ by
        have he_avg : cellAvgLp M i ve = cellAvgWkp M k i fStar - cellAvgWkp M k i y := by
          dsimp only [ve, e]; rw [← cellAvgWkp_def, cellAvgWkp_sub]
        rw [he_avg]
        nlinarith [sq_nonneg ((cellAvgWkp M k i y - yTilde i) +
            (yTilde i - cellAvgWkp M k i fStar)),
          sq_nonneg ((cellAvgWkp M k i y - yTilde i) - (yTilde i - cellAvgWkp M k i fStar))]
    have hsum_e : ∑ i : Fin M, (cellAvgLp M i ve) ^ 2 ≤
        2 * ((∑ i : Fin M, (yTilde i - cellAvgWkp M k i y) ^ 2) +
          ∑ i : Fin M, (yTilde i - cellAvgWkp M k i fStar) ^ 2) := by
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcell_e i
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
      refine hs.trans_eq ?_
      congr 2
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hfit_fStar : (1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgWkp M k i fStar) ^ 2 ≤
        2 * noiseGroupStatSq M yTilde Y + 2 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 +
          α * ‖weakDerivLpL k k le_rfl y‖ ^ 2 := by
      have hpen_nn : 0 ≤ α * ‖weakDerivLpL k k le_rfl fStar‖ ^ 2 :=
        mul_nonneg hα.le (sq_nonneg _)
      have hphi := tikhonovFunctional_minimizer_le_noise hM1 hN hk hMk hα y yTilde hQ
      dsimp only [yCont, Y, fStar, α] at hphi ⊢
      rw [tikhonovFunctional_def] at hphi
      simp_rw [cellAvgWkp_def]
      linarith
    have hfit_y : (1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgWkp M k i y) ^ 2 ≤
        2 * noiseGroupStatSq M yTilde Y + 2 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 := by
      have hsplit_y : ∀ i : Fin M,
          (yTilde i - cellAvgWkp M k i y) ^ 2 ≤
            2 * ((yTilde i - Y i) ^ 2 + (Y i - cellAvgWkp M k i y) ^ 2) := fun i ↦ by
        nlinarith [sq_nonneg ((yTilde i - Y i) - (Y i - cellAvgWkp M k i y))]
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsplit_y i
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
      have hdisc := mean_sq_groupExactMean_sub_cellAvgWkp_le hM1 hN hk y hQ
      rw [noiseGroupStatSq_def]
      calc (1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgWkp M k i y) ^ 2
          ≤ (1 / (M : ℝ)) * (2 * ((∑ i : Fin M, (yTilde i - Y i) ^ 2) +
              ∑ i : Fin M, (Y i - cellAvgWkp M k i y) ^ 2)) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 2 * ((∑ i : Fin M, (yTilde i - Y i) ^ 2) / (M : ℝ)) +
              2 * ((1 / (M : ℝ)) * ∑ i : Fin M, (Y i - cellAvgWkp M k i y) ^ 2) := by
            field_simp [hMpos.ne']
        _ ≤ 2 * ((∑ i : Fin M, (yTilde i - Y i) ^ 2) / (M : ℝ)) +
              2 * (Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2) := by linarith
        _ = _ := by ring
    have hraw : ‖stepProjL M ve‖ ^ 2 ≤
        8 * noiseGroupStatSq M yTilde Y + 8 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 +
          2 * α * ‖weakDerivLpL k k le_rfl y‖ ^ 2 := by
      have hstep_eq : ‖stepProjL M ve‖ ^ 2 =
          (1 / (M : ℝ)) * ∑ i : Fin M, (cellAvgLp M i ve) ^ 2 := by
        rw [hps, coarseMesh_def]
      have hstep_le : (1 / (M : ℝ)) * ∑ i : Fin M, (cellAvgLp M i ve) ^ 2 ≤
          2 * ((1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgWkp M k i y) ^ 2) +
            2 * ((1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgWkp M k i fStar) ^ 2) := by
        calc (1 / (M : ℝ)) * ∑ i : Fin M, (cellAvgLp M i ve) ^ 2
            ≤ (1 / (M : ℝ)) * (2 * ((∑ i : Fin M, (yTilde i - cellAvgWkp M k i y) ^ 2) +
                ∑ i : Fin M, (yTilde i - cellAvgWkp M k i fStar) ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum_e (by positivity)
          _ = 2 * ((1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgWkp M k i y) ^ 2) +
                2 * ((1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgWkp M k i fStar) ^ 2) := by
              ring
      have hcomb : 2 * (2 * noiseGroupStatSq M yTilde Y +
            2 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2) +
          2 * (2 * noiseGroupStatSq M yTilde Y +
            2 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 +
            α * ‖weakDerivLpL k k le_rfl y‖ ^ 2) =
          8 * noiseGroupStatSq M yTilde Y + 8 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 +
            2 * α * ‖weakDerivLpL k k le_rfl y‖ ^ 2 := by ring
      linarith
    have h8n : 8 * noiseGroupStatSq M yTilde Y ≤ 8 * chiSqZBar 2 p * S₀ := by
      calc 8 * noiseGroupStatSq M yTilde Y
          ≤ 8 * (chiSqZBar M p * σ ^ 2 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hnoise (by norm_num)
        _ ≤ 8 * (chiSqZBar 2 p * S₀) := by
            have : chiSqZBar M p * σ ^ 2 / (N : ℝ) = chiSqZBar M p * (σ ^ 2 / (N : ℝ)) := by ring
            rw [this]; gcongr
        _ = 8 * chiSqZBar 2 p * S₀ := by ring
    have h8q : 8 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 ≤ 8 * Q ^ 2 * S₀ := by
      have : 8 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 =
          (8 * Q ^ 2) * (coarseMesh M ^ 2 / (N : ℝ) ^ 2) := by ring
      rw [this]; gcongr
    have h2a : 2 * α * ‖weakDerivLpL k k le_rfl y‖ ^ 2 ≤
        2 * cBar * ‖weakDerivLpL k k le_rfl y‖ ^ 2 * S₀ := by
      have : 2 * α * ‖weakDerivLpL k k le_rfl y‖ ^ 2 =
          (2 * cBar * ‖weakDerivLpL k k le_rfl y‖ ^ 2) * (σ ^ 2 / (N : ℝ)) := by
        dsimp only [α]; ring
      rw [this]; gcongr
    linarith
  have hproj_norm : ‖stepProjL M ve‖ ≤
      √((8 * chiSqZBar 2 p + 2 * cBar * ‖weakDerivLpL k k le_rfl y‖ ^ 2 + 8 * Q ^ 2) * S₀) := by
    have hsq : ‖stepProjL M ve‖ ^ 2 ≤
        (√((8 * chiSqZBar 2 p + 2 * cBar *
          ‖weakDerivLpL k k le_rfl y‖ ^ 2 + 8 * Q ^ 2) * S₀)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; exact hproj_sq
    have hle := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at hle
  have hek_norm : ‖weakDerivLpL k k le_rfl e‖ ≤
      √(2 * chiSqZBar 2 p / cBar + 2 * Q ^ 2 / cBar) + 2 * ‖weakDerivLpL k k le_rfl y‖ :=
    norm_error_deriv_k_le_uniform hM hN hk hMk hcBar hσ hp0 hp1 hmesh_noise y hQ yTilde hnoise
  calc ‖TauCeti.Wkp.value k e‖
      ≤ κ * ‖stepProjL M ve‖ + (κ + 1) * ‖weakDerivLpL k k le_rfl e‖ :=
        hκ_spec.2 M hMk.le e
    _ ≤ _ := by gcongr

/-- **Theorem 3.8, estimate `\eqref{final}`** (`arXiv:2102.09128v1`, line 544): for `1 < k`,
`0 < p < 0.37`, `0 < cBar`, `0 < S₀`, and `y ∈ H^k(0, 1)` with `‖y'‖_{L^2(0, 1)} ≤ Q`, there exist
constants `C₁, C₂ > 0` independent of `h_M, σ, N` such that whenever `M > k`, `N > k`,
`h_M^2 / N < σ^2`, `σ^2 / N ≤ S₀`, and `Δ_M^2 ≤ zBar_{M,p} σ^2 / N`, every `0 ≤ j < k` satisfies
`‖e^{(j)}‖_{L^2(0, 1)} ≤ C₁ h_M^{k - j} + C₂ (σ^2 / N)^{(k - j) / (2k)}`. -/
theorem norm_error_weakDeriv_le_of_noise_le {k : ℕ} (hk : 1 < k) {cBar p Q S₀ : ℝ}
    (hcBar : 0 < cBar) (hp0 : 0 < p) (hp1 : p < 0.37) (hS₀ : 0 < S₀)
    (y : TauCeti.Wkp volume unitIntervalOpen 2 k) (hQ : ‖weakDerivLpL 1 k (by omega) y‖ ≤ Q) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {M N : ℕ} (hMk : k < M) (hNk : k < N) {σ : ℝ} (hσ : 0 < σ)
        (hmesh_noise : coarseMesh M ^ 2 / (N : ℝ) < σ ^ 2)
        (hnoise_max : σ ^ 2 / (N : ℝ) ≤ S₀)
        (yTilde : Fin M → ℝ),
        noiseGroupStatSq M yTilde
            (fun i ↦ groupExactMean M N
              (fun x ↦ contRep1DL 0 k (by omega) y (Set.projIcc (0 : ℝ) 1 zero_le_one x)) i) ≤
          chiSqZBar M p * σ ^ 2 / (N : ℝ) →
        ∀ (j : ℕ) (hjk : j < k),
          let α : ℝ := cBar * σ ^ 2 / (N : ℝ)
          have hα : 0 < α := mul_pos (mul_pos hcBar (sq_pos_of_pos hσ))
            (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
          let fStar := tikhonovMinimizer (by omega : 1 ≤ M) (by omega : 1 ≤ k) hMk hα
            (endpointVal0 k (by omega) y) (endpointVal1 k (by omega) y) yTilde
          let e := fStar - y
          ‖weakDerivLpL j k hjk.le e‖ ≤
            C₁ * coarseMesh M ^ (k - j) +
              C₂ * (σ ^ 2 / (N : ℝ)) ^ (((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ))) := by
  have hz2_pos : 0 < chiSqZBar 2 p :=
    lt_trans zero_lt_one (one_lt_chiSqZBar (by decide : 1 ≤ 2) ⟨hp0, by linarith⟩)
  let κ := Classical.choose (norm_value_le_stepProjL_add_weakDerivLpL (by omega : 1 ≤ k))
  have hκ_pos : 0 < κ :=
    (Classical.choose_spec (norm_value_le_stepProjL_add_weakDerivLpL (by omega : 1 ≤ k))).1
  let A₀ : ℝ := √(2 * chiSqZBar 2 p / cBar + 2 * Q ^ 2 / cBar) + 2 * ‖weakDerivLpL k k le_rfl y‖ + 1
  let B₀ : ℝ := √(8 * chiSqZBar 2 p + 2 * cBar * ‖weakDerivLpL k k le_rfl y‖ ^ 2 + 8 * Q ^ 2) + 1
  let E₀ : ℝ :=
    κ * √((8 * chiSqZBar 2 p + 2 * cBar * ‖weakDerivLpL k k le_rfl y‖ ^ 2 + 8 * Q ^ 2) * S₀) +
      (κ + 1) * (√(2 * chiSqZBar 2 p / cBar + 2 * Q ^ 2 / cBar) +
        2 * ‖weakDerivLpL k k le_rfl y‖) + 1
  have hA₀ : 0 < A₀ := by positivity
  have hB₀ : 0 < B₀ := by positivity
  have hE₀ : 0 < E₀ := by positivity
  obtain ⟨C₁, C₂, hC₁, hC₂, hstep⟩ :=
    convergence_step_of_uniform_bounds (by omega : 2 ≤ k) hA₀ hB₀ hE₀
  refine ⟨C₁, C₂, hC₁, hC₂, fun {M N} hMk hNk {σ} hσ hmesh_noise hnoise_max yTilde hnoise
    j hjk ↦ ?_⟩
  dsimp only
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hN1 : 1 ≤ N := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let α : ℝ := cBar * σ ^ 2 / (N : ℝ)
  have hα : 0 < α := mul_pos (mul_pos hcBar (sq_pos_of_pos hσ))
    (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
  let fStar := tikhonovMinimizer hM1 (by omega : 1 ≤ k) hMk hα
    (endpointVal0 k (by omega) y) (endpointVal1 k (by omega) y) yTilde
  let e := fStar - y
  let δ : ℝ := √(σ ^ 2 / (N : ℝ))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : δ ^ 2 = σ ^ 2 / (N : ℝ) := Real.sq_sqrt (by positivity)
  have hek_le : ‖weakDerivLpL k k le_rfl e‖ ≤ A₀ := by
    have hunif := norm_error_deriv_k_le_uniform hM2 hN1 (by omega : 1 ≤ k) hMk hcBar hσ hp0 hp1
      hmesh_noise y hQ yTilde hnoise
    dsimp only [A₀]; linarith
  have he0_le : ‖TauCeti.Wkp.value k e‖ ≤
      coarseMesh M * ‖weakDerivLpL 1 k (by omega) e‖ + B₀ * δ :=
    norm_error_value_le_linear_noise hM2 hN1 (by omega : 1 ≤ k) hMk hcBar hσ hp0 hp1
      hmesh_noise y hQ yTilde hnoise
  have heE₀ : ‖TauCeti.Wkp.value k e‖ ≤ E₀ := by
    have hv := norm_error_value_le_of_uniform_bounds hM2 hN1 (by omega : 1 ≤ k) hMk hcBar hσ
      hp0 hp1 hmesh_noise hnoise_max y hQ yTilde hnoise
    dsimp only [κ, E₀] at hv ⊢
    linarith
  have hh1 : coarseMesh M ≤ 1 := by
    rw [coarseMesh_def, div_le_one hMpos]
    exact_mod_cast hM1
  have hres := hstep j hjk (coarseMesh M) δ (coarseMesh_pos hM1) hh1 hδ_pos e hek_le he0_le heE₀
  rwa [hδ_sq] at hres

/-- **Unconditional `k = 2` convergence (`\eqref{final}` without an upper noise cap `S₀`)**:
for `k = 2`, `e = f_* - y` satisfies `e(0) = e(1) = 0`, so Poincaré's inequality
`‖e‖_{L^2(0, 1)} ≤ ‖e''‖_{L^2(0, 1)}` holds unconditionally for all `σ^2 > h_M^2 / N`. -/
theorem norm_error_weakDeriv_le_k2_unconditional {cBar p Q : ℝ}
    (hcBar : 0 < cBar) (hp0 : 0 < p) (hp1 : p < 0.37)
    (y : TauCeti.Wkp volume unitIntervalOpen 2 2) (hQ : ‖weakDerivLpL 1 2 (by decide) y‖ ≤ Q) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {M N : ℕ} (hMk : 2 < M) (hNk : 2 < N) {σ : ℝ} (hσ : 0 < σ)
        (hmesh_noise : coarseMesh M ^ 2 / (N : ℝ) < σ ^ 2)
        (yTilde : Fin M → ℝ),
        noiseGroupStatSq M yTilde
            (fun i ↦ groupExactMean M N
              (fun x ↦ contRep1DL 0 2 (by decide) y (Set.projIcc (0 : ℝ) 1 zero_le_one x)) i) ≤
          chiSqZBar M p * σ ^ 2 / (N : ℝ) →
        ∀ (j : ℕ) (hjk : j < 2),
          let α : ℝ := cBar * σ ^ 2 / (N : ℝ)
          have hα : 0 < α := mul_pos (mul_pos hcBar (sq_pos_of_pos hσ))
            (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
          let fStar := tikhonovMinimizer (by omega : 1 ≤ M) (by decide : 1 ≤ 2) hMk hα
            (endpointVal0 2 (by decide) y) (endpointVal1 2 (by decide) y) yTilde
          let e := fStar - y
          ‖weakDerivLpL j 2 hjk.le e‖ ≤
            C₁ * coarseMesh M ^ (2 - j) +
              C₂ * (σ ^ 2 / (N : ℝ)) ^ (((2 : ℝ) - (j : ℝ)) / 4) := by
  have hz2_pos : 0 < chiSqZBar 2 p :=
    lt_trans zero_lt_one (one_lt_chiSqZBar (by decide : 1 ≤ 2) ⟨hp0, by linarith⟩)
  let A₀ : ℝ := √(2 * chiSqZBar 2 p / cBar + 2 * Q ^ 2 / cBar) + 2 * ‖weakDerivLpL 2 2 le_rfl y‖ + 1
  let B₀ : ℝ := √(8 * chiSqZBar 2 p + 2 * cBar * ‖weakDerivLpL 2 2 le_rfl y‖ ^ 2 + 8 * Q ^ 2) + 1
  have hA₀ : 0 < A₀ := by positivity
  have hB₀ : 0 < B₀ := by positivity
  obtain ⟨C₁, C₂, hC₁, hC₂, hstep⟩ :=
    convergence_step_of_uniform_bounds (by decide : 2 ≤ 2) hA₀ hB₀ hA₀
  refine ⟨C₁, C₂, hC₁, hC₂, fun {M N} hMk hNk {σ} hσ hmesh_noise yTilde hnoise j hjk ↦ ?_⟩
  dsimp only
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hN1 : 1 ≤ N := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let α : ℝ := cBar * σ ^ 2 / (N : ℝ)
  have hα : 0 < α := mul_pos (mul_pos hcBar (sq_pos_of_pos hσ))
    (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
  let fStar := tikhonovMinimizer hM1 (by decide : 1 ≤ 2) hMk hα
    (endpointVal0 2 (by decide) y) (endpointVal1 2 (by decide) y) yTilde
  let e := fStar - y
  let δ : ℝ := √(σ ^ 2 / (N : ℝ))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : δ ^ 2 = σ ^ 2 / (N : ℝ) := Real.sq_sqrt (by positivity)
  have hek_le : ‖weakDerivLpL 2 2 le_rfl e‖ ≤ A₀ := by
    have hunif := norm_error_deriv_k_le_uniform hM2 hN1 (by decide : 1 ≤ 2) hMk hcBar hσ hp0 hp1
      hmesh_noise y hQ yTilde hnoise
    dsimp only [A₀]; linarith
  have he0_le : ‖TauCeti.Wkp.value 2 e‖ ≤
      coarseMesh M * ‖weakDerivLpL 1 2 (by decide) e‖ + B₀ * δ :=
    norm_error_value_le_linear_noise hM2 hN1 (by decide : 1 ≤ 2) hMk hcBar hσ hp0 hp1
      hmesh_noise y hQ yTilde hnoise
  have he_adm : fStar ∈ admissibleForTarget 2 (by decide) y :=
    tikhonovMinimizer_mem_admissibleSet hM1 (by decide : 1 ≤ 2) hMk hα
      (endpointVal0 2 (by decide) y) (endpointVal1 2 (by decide) y) yTilde
  have he_zero_adm : e ∈ admissibleSet 2 (by decide) 0 0 :=
    sub_mem_admissibleSet_zero he_adm (self_mem_admissibleForTarget 2 (by decide) y)
  have heE₀ : ‖TauCeti.Wkp.value 2 e‖ ≤ A₀ :=
    (norm_value_le_secondDeriv_of_admissible_zero e he_zero_adm).trans hek_le
  have hh1 : coarseMesh M ≤ 1 := by
    rw [coarseMesh_def, div_le_one hMpos]
    exact_mod_cast hM1
  have hres := hstep j hjk (coarseMesh M) δ (coarseMesh_pos hM1) hh1 hδ_pos e hek_le he0_le heE₀
  have hexp : (((2 : ℕ) : ℝ) - (j : ℝ)) / (2 * ((2 : ℕ) : ℝ)) = ((2 : ℝ) - (j : ℝ)) / 4 := by
    norm_num
  rwa [hδ_sq, hexp] at hres

/-- **Theorem 3.8 (full probabilistic convergence theorem, `arXiv:2102.09128v1`, lines 527–546)**:
for `y ∈ H^k(0, 1)` (`1 < k`), `‖y'‖_{L^2(0, 1)} ≤ Q`, i.i.d. Gaussian noise
`η_1, ..., η_{MN} ~ N(0, σ^2)`, `0 < p < 0.37`, `0 < cBar`, and `0 < S₀`, there exist `C₁, C₂ > 0`
independent of `h_M, σ, N` such that for all `M > k`, `N > k` with `h_M^2 / N < σ^2` and
`σ^2 / N ≤ S₀`, with probability at least `1 - p`, the group noise bound
`Δ_M^2 ≤ zBar_{M,p} σ^2 / N`, `\eqref{estimate11}`, repaired `\eqref{estimate12}`, and
`\eqref{final}` for every `0 ≤ j < k` all hold simultaneously. -/
theorem prob_error_weakDeriv_convergence {k : ℕ} (hk : 1 < k) {cBar p Q S₀ : ℝ}
    (hcBar : 0 < cBar) (hp0 : 0 < p) (hp1 : p < 0.37) (hS₀ : 0 < S₀)
    (y : TauCeti.Wkp volume unitIntervalOpen 2 k) (hQ : ‖weakDerivLpL 1 k (by omega) y‖ ≤ Q) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {M N : ℕ} (hMk : k < M) (hNk : k < N) {σ : ℝ} (hσ : 0 < σ)
        (hmesh_noise : coarseMesh M ^ 2 / (N : ℝ) < σ ^ 2)
        (hnoise_max : σ ^ 2 / (N : ℝ) ≤ S₀)
        {η : Fin (M * N) → Ω → ℝ},
        iIndepFun η P →
        (∀ idx : Fin (M * N),
          HasLaw (η idx) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) →
        let yCont : ℝ → ℝ :=
          fun x ↦ contRep1DL 0 k (by omega) y (Set.projIcc (0 : ℝ) 1 zero_le_one x)
        let Y : Fin M → ℝ := fun i ↦ groupExactMean M N yCont i
        let yTilde : Ω → Fin M → ℝ := fun w i ↦
          groupSampleMean M N (fun idx ↦ yCont (fineSamplePoint M N idx) + η idx w) i
        let α : ℝ := cBar * σ ^ 2 / (N : ℝ)
        have hα : 0 < α := mul_pos (mul_pos hcBar (sq_pos_of_pos hσ))
          (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
        let fStar : Ω → TauCeti.Wkp volume unitIntervalOpen 2 k := fun w ↦
          tikhonovMinimizer (by omega : 1 ≤ M) (by omega : 1 ≤ k) hMk hα
            (endpointVal0 k (by omega) y) (endpointVal1 k (by omega) y) (yTilde w)
        1 - p ≤ P.real {w : Ω |
          noiseGroupStatSq M (yTilde w) Y ≤ chiSqZBar M p * σ ^ 2 / (N : ℝ) ∧
          ‖weakDerivLpL k k le_rfl (fStar w - y)‖ ≤
            √(2 * chiSqZBar M p / cBar +
              2 * Q ^ 2 * coarseMesh M ^ 2 / (cBar * (N : ℝ) * σ ^ 2)) +
              2 * ‖weakDerivLpL k k le_rfl y‖ ∧
          ‖TauCeti.Wkp.value k (fStar w - y)‖ ≤
            coarseMesh M * ‖weakDerivLpL 1 k (by omega) (fStar w - y)‖ +
              √((8 * chiSqZBar M p * σ ^ 2 +
                2 * cBar * σ ^ 2 * ‖weakDerivLpL k k le_rfl y‖ ^ 2) / (N : ℝ) +
                8 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2) ∧
          ∀ (j : ℕ) (hjk : j < k),
            ‖weakDerivLpL j k hjk.le (fStar w - y)‖ ≤
              C₁ * coarseMesh M ^ (k - j) +
                C₂ * (σ ^ 2 / (N : ℝ)) ^ (((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ)))} := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hdet⟩ :=
    norm_error_weakDeriv_le_of_noise_le hk hcBar hp0 hp1 hS₀ y hQ
  refine ⟨C₁, C₂, hC₁, hC₂, fun {Ω} _ {P} _ {M N} hMk hNk {σ} hσ hmesh_noise hnoise_max
    {η} hindep hlaw ↦ ?_⟩
  dsimp only
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hN1 : 1 ≤ N := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let yCont : ℝ → ℝ := fun x ↦ contRep1DL 0 k (by omega) y (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  let Y : Fin M → ℝ := fun i ↦ groupExactMean M N yCont i
  let yTilde : Ω → Fin M → ℝ := fun w i ↦
    groupSampleMean M N (fun idx ↦ yCont (fineSamplePoint M N idx) + η idx w) i
  let α : ℝ := cBar * σ ^ 2 / (N : ℝ)
  have hα : 0 < α := mul_pos (mul_pos hcBar (sq_pos_of_pos hσ))
    (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
  let fStar : Ω → TauCeti.Wkp volume unitIntervalOpen 2 k := fun w ↦
    tikhonovMinimizer hM1 (by omega : 1 ≤ k) hMk hα
      (endpointVal0 k (by omega) y) (endpointVal1 k (by omega) y) (yTilde w)
  have hprob := prob_groupNoiseSq_le_chiSqZBar_of_lt_37 hM2 hN1 hσ hp0 hp1 hindep hlaw
  refine hprob.trans (MeasureTheory.measureReal_mono fun w hw ↦ ?_)
  have hnoise_w : noiseGroupStatSq M (yTilde w) Y ≤ chiSqZBar M p * σ ^ 2 / (N : ℝ) := by
    simp only [Set.mem_ofPred_eq] at hw
    have hstat_eq : noiseGroupStatSq M (yTilde w) Y =
        (∑ i : Fin M, (groupSampleMean M N (fun idx ↦ η idx w) i) ^ 2) / (M : ℝ) := by
      rw [noiseGroupStatSq_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [yTilde, Y]
      rw [groupSampleMean_add_noise_sub_exact]
    rw [hstat_eq]
    convert hw using 4 with i
    rw [groupSampleMean_def]
    rfl
  exact ⟨hnoise_w,
    norm_error_deriv_k_le_of_noise_le hM1 hN1 (by omega : 1 ≤ k) hMk hcBar hσ ⟨hp0, by linarith⟩
      y hQ (yTilde w) hnoise_w,
    norm_error_value_le_of_noise_le hM1 hN1 (by omega : 1 ≤ k) hMk hcBar hσ ⟨hp0, by linarith⟩
      y hQ (yTilde w) hnoise_w,
    fun j hjk ↦ hdet hMk hNk hσ hmesh_noise hnoise_max (yTilde w) hnoise_w j hjk⟩

/-- **Remark 3.9 (`arXiv:2102.09128v1`, lines 609–613)**: for `k = 2` and `j = 1`, the first
derivative reconstruction error satisfies `‖e'‖_{L^2(0, 1)} ≤ C₁ h_M + C₂ (σ^2 / N)^{1 / 4}`. -/
theorem norm_error_deriv_convergence_k2 {cBar p Q : ℝ}
    (hcBar : 0 < cBar) (hp0 : 0 < p) (hp1 : p < 0.37)
    (y : TauCeti.Wkp volume unitIntervalOpen 2 2) (hQ : ‖weakDerivLpL 1 2 (by decide) y‖ ≤ Q) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {M N : ℕ} (hMk : 2 < M) (hNk : 2 < N) {σ : ℝ} (hσ : 0 < σ)
        (hmesh_noise : coarseMesh M ^ 2 / (N : ℝ) < σ ^ 2)
        (yTilde : Fin M → ℝ),
        noiseGroupStatSq M yTilde
            (fun i ↦ groupExactMean M N
              (fun x ↦ contRep1DL 0 2 (by decide) y (Set.projIcc (0 : ℝ) 1 zero_le_one x)) i) ≤
          chiSqZBar M p * σ ^ 2 / (N : ℝ) →
        let α : ℝ := cBar * σ ^ 2 / (N : ℝ)
        have hα : 0 < α := mul_pos (mul_pos hcBar (sq_pos_of_pos hσ))
          (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
        let fStar := tikhonovMinimizer (by omega : 1 ≤ M) (by decide : 1 ≤ 2) hMk hα
          (endpointVal0 2 (by decide) y) (endpointVal1 2 (by decide) y) yTilde
        let e := fStar - y
        ‖weakDerivLpL 1 2 (by decide) e‖ ≤
          C₁ * coarseMesh M + C₂ * (σ ^ 2 / (N : ℝ)) ^ ((1 : ℝ) / 4) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, h2⟩ :=
    norm_error_weakDeriv_le_k2_unconditional hcBar hp0 hp1 y hQ
  refine ⟨C₁, C₂, hC₁, hC₂, fun {M N} hMk hNk {σ} hσ hmesh_noise yTilde hnoise ↦ ?_⟩
  have h1 := h2 hMk hNk hσ hmesh_noise yTilde hnoise 1 (by decide)
  dsimp only at h1 ⊢
  have hexp : ((2 : ℝ) - ((1 : ℕ) : ℝ)) / 4 = (1 : ℝ) / 4 := by norm_num
  have hpow1 : coarseMesh M ^ (2 - 1) = coarseMesh M := pow_one _
  rwa [hpow1, hexp] at h1

/-- **Remark 3.9 optimal group scaling (`arXiv:2102.09128v1`, line 614)**: when `L = M * N` with
`M = L^{1/5}` and `N = L^{4/5}`, both the discretization term `h_M = 1 / M` and the noise term
`(σ^2 / N)^{1/4}` scale at the balanced rate `L^{-1/5}`. -/
theorem optimal_group_scaling_k2 {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ) :
    let M : ℝ := L ^ ((1 : ℝ) / 5)
    let N : ℝ := L ^ ((4 : ℝ) / 5)
    M * N = L ∧
      1 / M = L ^ (-(1 : ℝ) / 5) ∧
      (σ ^ 2 / N) ^ ((1 : ℝ) / 4) = σ ^ ((1 : ℝ) / 2) * L ^ (-(1 : ℝ) / 5) := by
  intro M N
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hL _
  have hN_pos : 0 < N := Real.rpow_pos_of_pos hL _
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [M, N]
    rw [← Real.rpow_add hL]
    norm_num
  · dsimp only [M]
    rw [one_div, ← Real.rpow_neg hL.le]
    congr 1; norm_num
  · dsimp only [N]
    rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg σ) (inv_nonneg.mpr hN_pos.le),
      ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le, Nat.cast_ofNat,
      ← Real.rpow_neg hL.le, ← Real.rpow_mul hL.le]
    congr 1 <;> congr 1 <;> norm_num

/-- **Sharpness of the bounded-error regime (`arXiv:2102.09128v1`, line 557) for `k = 3`**:
for `k = 3`, `j = 1`, `y = 0`, `M = 4`, `N = 4` (satisfying `1 < k < M, N`), `cBar = 1`
(`α = σ^2 / 4`), and `p = 0.05`, there exists a family of observation vectors `yTilde(σ)` inside
the `1 - p` confidence set `Δ_M^2 ≤ zBar_{4, p} σ^2 / N` for every `σ > 0` such that the unique
minimizer `f_*(σ) = σ x(1 - x)` lies in the nullspace of the `H^3` penalty (`f_*''' = 0`) and
satisfies `‖e'(σ)‖_{L^2(0, 1)} = σ / √3`, growing linearly as `σ → ∞` rather than
`O((σ^2 / N)^{1/3})`. -/
theorem counterexample_k3_unbounded_noise :
    let φ : ℝ → ℝ := fun x ↦ x * (1 - x)
    let y₀ : TauCeti.Wkp volume unitIntervalOpen 2 3 := wkpOfContDiffOn 3 φ (by fun_prop)
    let z₀ : TauCeti.Wkp volume unitIntervalOpen 2 3 := 0
    ∀ (C₁ C₂ : ℝ), ∃ σ : ℝ, ∃ hσ : 0 < σ,
      coarseMesh 4 ^ 2 / ((4 : ℕ) : ℝ) < σ ^ 2 ∧
      let yTilde : Fin 4 → ℝ := fun i ↦ σ * cellAvgWkp 4 3 i y₀
      let Y : Fin 4 → ℝ := fun i ↦ groupExactMean 4 4
        (fun x ↦ contRep1DL 0 3 (by decide) z₀ (Set.projIcc (0 : ℝ) 1 zero_le_one x)) i
      let α : ℝ := 1 * σ ^ 2 / ((4 : ℕ) : ℝ)
      have hα : 0 < α := mul_pos (mul_pos one_pos (sq_pos_of_pos hσ))
        (inv_pos.mpr (Nat.cast_pos.mpr (by decide : 0 < 4)))
      let fStar := tikhonovMinimizer (by decide : 1 ≤ 4) (by decide : 1 ≤ 3) (by decide : 3 < 4)
        hα (endpointVal0 3 (by decide) z₀) (endpointVal1 3 (by decide) z₀) yTilde
      noiseGroupStatSq 4 yTilde Y ≤ chiSqZBar 4 (1 / 20) * σ ^ 2 / ((4 : ℕ) : ℝ) ∧
        C₁ * coarseMesh 4 ^ 2 + C₂ * (σ ^ 2 / ((4 : ℕ) : ℝ)) ^ ((2 : ℝ) / 6) <
          ‖weakDerivLpL 1 3 (by decide) (fStar - z₀)‖ := by
  intro φ y₀ z₀ C₁ C₂
  have hy₀_cd : ContDiff ℝ 3 φ := by fun_prop
  have hy₀_val : (TauCeti.Wkp.value 3 y₀ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] φ :=
    value_wkpOfContDiffOn_ae (p := 2) 3 φ hy₀_cd.contDiffOn
  have hφ_exp : φ = fun t : ℝ ↦ t - t ^ 2 := by ext t; dsimp only [φ]; ring
  have hd1 : deriv φ = fun t ↦ 1 - 2 * t := by
    ext t; rw [hφ_exp]
    have h : HasDerivAt (fun x : ℝ ↦ x - x ^ 2) (1 - 2 * t) t := by
      have hbase := (hasDerivAt_id t).sub (hasDerivAt_pow 2 t)
      exact hbase.congr_deriv (by norm_num)
    exact h.deriv
  have hd2 : deriv (deriv φ) = fun _ ↦ (-2 : ℝ) := by
    ext t; rw [hd1]
    have h : HasDerivAt (fun u : ℝ ↦ 1 - 2 * u) (-2) t := by
      have hbase := (hasDerivAt_const t 1).sub ((hasDerivAt_id t).const_mul 2)
      exact hbase.congr_deriv (by norm_num)
    exact h.deriv
  have hy₀_top : weakDerivLpL 3 3 le_rfl y₀ = 0 := by
    apply Lp.ext
    have hae := weakDerivLpL_wkpOfContDiffOn_ae (p := 2) 3 3 le_rfl φ hy₀_cd.contDiffOn
    have hd3 : iteratedDeriv 3 φ = fun _ ↦ (0 : ℝ) := by
      ext s
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2]
      simp
    filter_upwards [hae, Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))] with x hx hz
    rw [hx, hd3, hz, Pi.zero_apply]
  have hy₀_end0 : endpointVal0 3 (by decide) y₀ = 0 := by
    rw [endpointVal0_def, contRep1DL_wkpOfContDiff_apply 0 3 (by decide) φ hy₀_cd]
    simp [iteratedDeriv_zero, φ]
  have hy₀_end1 : endpointVal1 3 (by decide) y₀ = 0 := by
    rw [endpointVal1_def, contRep1DL_wkpOfContDiff_apply 0 3 (by decide) φ hy₀_cd]
    simp [iteratedDeriv_zero, φ]
  have hy₀_deriv_ge : 1 / 4 ≤ ‖weakDerivLpL 1 3 (by decide) y₀‖ := by
    have hae1 := weakDerivLpL_wkpOfContDiffOn_ae (p := 2) 1 3 (by decide) φ hy₀_cd.contDiffOn
    have hsq : (1 / 4 : ℝ) ^ 2 ≤ ‖weakDerivLpL 1 3 (by decide) y₀‖ ^ 2 := by
      rw [l2_norm_sq_eq_setIntegral,
        MeasureTheory.integral_congr_ae (hae1.mono fun _ hx ↦ congrArg (· ^ 2) hx)]
      have hsub : Set.Ioo (0 : ℝ) (1 / 4) ⊆ Set.Ioo 0 1 :=
        Set.Ioo_subset_Ioo (by norm_num) (by norm_num)
      have hcont1 : Continuous (iteratedDeriv 1 φ) := by
        rw [iteratedDeriv_one, hd1]; fun_prop
      have hsub_int : ∫ x in Set.Ioo (0 : ℝ) (1 / 4), iteratedDeriv 1 φ x ^ 2 ≤
          ∫ x in Set.Ioo (0 : ℝ) 1, iteratedDeriv 1 φ x ^ 2 :=
        setIntegral_mono_set
          ((hcont1.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset
      have hmono : ∫ _ in Set.Ioo (0 : ℝ) (1 / 4), (1 / 2 : ℝ) ^ 2 ≤
          ∫ x in Set.Ioo (0 : ℝ) (1 / 4), iteratedDeriv 1 φ x ^ 2 := by
        refine setIntegral_mono_on
          (continuous_const.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          ((hcont1.pow 2).integrableOn_Icc.mono_set (hsub.trans Set.Ioo_subset_Icc_self))
          measurableSet_Ioo fun x hx ↦ ?_
        have hfx : (1 / 2 : ℝ) ≤ iteratedDeriv 1 φ x := by
          rw [iteratedDeriv_one, hd1]
          linarith [hx.2]
        exact pow_le_pow_left₀ (by norm_num) hfx 2
      rw [setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hmono
      linarith
    have hle := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (by norm_num), abs_of_nonneg (norm_nonneg _)] at hle
  have hcell_le_quarter : ∀ i : Fin 4, (cellAvgWkp 4 3 i y₀) ^ 2 ≤ 1 / 4 := fun i ↦ by
    have hab : coarseGrid 4 i.val ≤ coarseGrid 4 (i.val + 1) :=
      (coarseGrid_lt_succ (by decide) i.val).le
    have hsub_ae := ae_restrict_of_ae_restrict_of_subset (Ioo_coarseGrid_subset 4 i) hy₀_val
    have havg_eq : cellAvgWkp 4 3 i y₀ =
        (4 : ℝ) * ∫ x in coarseGrid 4 i.val..coarseGrid 4 (i.val + 1), φ x := by
      rw [cellAvgWkp_def, cellAvgLp_eq_setIntegral, MeasureTheory.integral_congr_ae hsub_ae,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, coarseMesh_def]
      norm_num
    have hnn : 0 ≤ cellAvgWkp 4 3 i y₀ := by
      rw [havg_eq]
      refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab fun x hx ↦ ?_)
      have h0 : 0 ≤ coarseGrid 4 i.val := (coarseGrid_mem_Icc i.isLt.le).1
      have h1 : coarseGrid 4 (i.val + 1) ≤ 1 :=
        (coarseGrid_mem_Icc (Nat.succ_le_of_lt i.isLt)).2
      dsimp only [φ]
      nlinarith [hx.1, hx.2]
    have hle_quarter : cellAvgWkp 4 3 i y₀ ≤ 1 / 4 := by
      rw [havg_eq]
      have hint_le : ∫ x in coarseGrid 4 i.val..coarseGrid 4 (i.val + 1), φ x ≤
          ∫ _ in coarseGrid 4 i.val..coarseGrid 4 (i.val + 1), (1 / 4 : ℝ) :=
        intervalIntegral.integral_mono_on hab (hy₀_cd.continuous.intervalIntegrable _ _)
          intervalIntegrable_const fun x _ ↦ by dsimp only [φ]; nlinarith [sq_nonneg (x - 1 / 2)]
      rw [intervalIntegral.integral_const, smul_eq_mul, coarseGrid_succ_sub, coarseMesh_def]
        at hint_le
      linarith
    nlinarith
  let K_rhs : ℝ := max 0 C₁ * coarseMesh 4 ^ 2 + max 0 C₂
  let τ : ℝ := max 2 (4 * K_rhs + 1)
  have hτ_pos : 0 < τ := by positivity
  have hτ_ge2 : 2 ≤ τ := le_max_left _ _
  let σ : ℝ := τ ^ 3
  have hσ_pos : 0 < σ := pow_pos hτ_pos 3
  have hσ_ge2 : 2 ≤ σ := by
    have : (2 : ℝ) ≤ τ ^ 3 := by nlinarith [sq_nonneg τ]
    exact this
  refine ⟨σ, hσ_pos, ?_, ?_⟩
  · rw [coarseMesh_def]; nlinarith
  · let yTilde : Fin 4 → ℝ := fun i ↦ σ * cellAvgWkp 4 3 i y₀
    let Y : Fin 4 → ℝ := fun i ↦ groupExactMean 4 4
      (fun x ↦ contRep1DL 0 3 (by decide) z₀ (Set.projIcc (0 : ℝ) 1 zero_le_one x)) i
    let α : ℝ := 1 * σ ^ 2 / ((4 : ℕ) : ℝ)
    have hα : 0 < α := mul_pos (mul_pos one_pos (sq_pos_of_pos hσ_pos))
      (inv_pos.mpr (Nat.cast_pos.mpr (by decide : 0 < 4)))
    let fStar := tikhonovMinimizer (by decide : 1 ≤ 4) (by decide : 1 ≤ 3) (by decide : 3 < 4)
      hα (endpointVal0 3 (by decide) z₀) (endpointVal1 3 (by decide) z₀) yTilde
    refine ⟨?_, ?_⟩
    · have hY0 : Y = 0 := by
        ext i
        dsimp only [Y]
        have h0 : contRep1DL 0 3 (by decide) z₀ = 0 := by
          dsimp only [z₀]; exact map_zero _
        simp [groupExactMean_def, groupSampleMean_def, h0]
      change noiseGroupStatSq 4 yTilde Y ≤ chiSqZBar 4 (1 / 20) * σ ^ 2 / ((4 : ℕ) : ℝ)
      rw [hY0, noiseGroupStatSq_def]
      have hsum_le : ∑ i : Fin 4, (yTilde i - (0 : Fin 4 → ℝ) i) ^ 2 ≤ σ ^ 2 := by
        have hterm : ∀ i : Fin 4, (yTilde i - (0 : Fin 4 → ℝ) i) ^ 2 ≤ σ ^ 2 / 4 := fun i ↦ by
          dsimp only [yTilde]; simp only [Pi.zero_apply, sub_zero, mul_pow]
          nlinarith [hcell_le_quarter i, sq_nonneg σ]
        have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
        refine hs.trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring
      have hz_gt1 : 1 ≤ chiSqZBar 4 (1 / 20) :=
        (one_lt_chiSqZBar (by decide : 1 ≤ 4) (by constructor <;> norm_num)).le
      have hdiv : (∑ i : Fin 4, (yTilde i - (0 : Fin 4 → ℝ) i) ^ 2) / ((4 : ℕ) : ℝ) ≤
          σ ^ 2 / ((4 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hsum_le (by norm_num)
      calc (∑ i : Fin 4, (yTilde i - (0 : Fin 4 → ℝ) i) ^ 2) / ((4 : ℕ) : ℝ)
          ≤ σ ^ 2 / ((4 : ℕ) : ℝ) := hdiv
        _ = 1 * σ ^ 2 / ((4 : ℕ) : ℝ) := by ring
        _ ≤ chiSqZBar 4 (1 / 20) * σ ^ 2 / ((4 : ℕ) : ℝ) := by gcongr
    · have hfStar_eq : fStar = σ • y₀ := by
        symm
        have h0_end0 : endpointVal0 3 (by decide) z₀ = 0 := by
          rw [endpointVal0_def]; dsimp only [z₀]; rw [map_zero]; rfl
        have h0_end1 : endpointVal1 3 (by decide) z₀ = 0 := by
          rw [endpointVal1_def]; dsimp only [z₀]; rw [map_zero]; rfl
        refine tikhonovMinimizer_unique (by decide : 1 ≤ 4) (by decide : 1 ≤ 3) (by decide : 3 < 4)
          hα (endpointVal0 3 (by decide) z₀) (endpointVal1 3 (by decide) z₀) yTilde
          ⟨by rw [endpointVal0_def, map_smul, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
              ← endpointVal0_def, hy₀_end0, mul_zero, h0_end0],
            by rw [endpointVal1_def, map_smul, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
              ← endpointVal1_def, hy₀_end1, mul_zero, h0_end1]⟩ fun g _ ↦ ?_
        have h0 : tikhonovFunctional 4 3 α yTilde (σ • y₀) = 0 := by
          rw [tikhonovFunctional_def, map_smul, hy₀_top, smul_zero, norm_zero]
          have havg_eq : ∀ i : Fin 4,
              cellAvgLp 4 i (TauCeti.Wkp.value 3 (σ • y₀)) = yTilde i := fun i ↦ by
            rw [← cellAvgWkp_def, cellAvgWkp_smul]
          simp [havg_eq]
        rw [h0]
        exact tikhonovFunctional_nonneg hα.le yTilde g
      change C₁ * coarseMesh 4 ^ 2 + C₂ * (σ ^ 2 / ((4 : ℕ) : ℝ)) ^ ((2 : ℝ) / 6) <
        ‖weakDerivLpL 1 3 (by decide) (fStar - z₀)‖
      have he_norm : ‖weakDerivLpL 1 3 (by decide) (fStar - z₀)‖ =
          σ * ‖weakDerivLpL 1 3 (by decide) y₀‖ := by
        have hz0 : z₀ = 0 := rfl
        rw [hfStar_eq, hz0, sub_zero, map_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos hσ_pos]
      rw [he_norm]
      have hσ_pow : (σ ^ 2 / ((4 : ℕ) : ℝ)) ^ ((2 : ℝ) / 6) ≤ τ ^ 2 := by
        have h1 : (σ ^ 2 / ((4 : ℕ) : ℝ)) ^ ((2 : ℝ) / 6) ≤ (σ ^ 2) ^ ((2 : ℝ) / 6) :=
          Real.rpow_le_rpow (by positivity) (div_le_self (sq_nonneg σ) (by norm_num))
            (by norm_num)
        refine h1.trans_eq ?_
        dsimp only [σ]
        rw [← Real.rpow_natCast (τ ^ 3) 2, ← Real.rpow_natCast τ 3,
          ← Real.rpow_mul hτ_pos.le, ← Real.rpow_mul hτ_pos.le]
        have : ((3 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * ((2 : ℝ) / 6) = (2 : ℕ) := by norm_num
        rw [this, Real.rpow_natCast]
      have hτ_sq_ge1 : 1 ≤ τ ^ 2 := by nlinarith
      have hC1_le : C₁ * coarseMesh 4 ^ 2 ≤ (max 0 C₁ * coarseMesh 4 ^ 2) * τ ^ 2 := by
        have h1 : C₁ * coarseMesh 4 ^ 2 ≤ max 0 C₁ * coarseMesh 4 ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right 0 C₁) (pow_nonneg (coarseMesh_nonneg 4) 2)
        have hnn : 0 ≤ max 0 C₁ * coarseMesh 4 ^ 2 :=
          mul_nonneg (le_max_left 0 C₁) (pow_nonneg (coarseMesh_nonneg 4) 2)
        nlinarith
      have hC2_le : C₂ * (σ ^ 2 / ((4 : ℕ) : ℝ)) ^ ((2 : ℝ) / 6) ≤ max 0 C₂ * τ ^ 2 :=
        (mul_le_mul_of_nonneg_right (le_max_right 0 C₂)
          (Real.rpow_nonneg (by positivity) _)).trans
          (mul_le_mul_of_nonneg_left hσ_pow (le_max_left 0 C₂))
      have hτ_ge_K : 4 * K_rhs + 1 ≤ τ := le_max_right _ _
      have hK_nn : 0 ≤ K_rhs := add_nonneg
        (mul_nonneg (le_max_left 0 C₁) (pow_nonneg (coarseMesh_nonneg 4) 2))
        (le_max_left 0 C₂)
      have hmul_norm : σ * (1 / 4) ≤ σ * ‖weakDerivLpL 1 3 (by decide) y₀‖ :=
        mul_le_mul_of_nonneg_left hy₀_deriv_ge hσ_pos.le
      have hσ_eq : σ = τ ^ 2 * τ := by dsimp only [σ]; ring
      have hK_mul : K_rhs * τ ^ 2 < (τ ^ 2 * τ) * (1 / 4) := by
        have h1 : 4 * (K_rhs * τ ^ 2) < τ ^ 2 * τ := by
          have : 4 * (K_rhs * τ ^ 2) = τ ^ 2 * (4 * K_rhs) := by ring
          rw [this]
          nlinarith
        linarith
      dsimp only [K_rhs] at hK_mul
      nlinarith

/-- **Section 5 Benchmark 1 joint non-vacuity (`arXiv:2102.09128v1`, lines 756–798)**: on the
Section 5 cubic test function `y₁(x) = x^3 + 2x^2 - 0.5x + 1` with `k = 2, L = 1000, M = 10`,
`N = 100, σ^2 = 0.2, cBar = 0.0239, p = 0.05, Q = 5`, all standing hypotheses hold simultaneously
and yield a unique minimizer `f_*` satisfying `norm_error_weakDeriv_le_k2_unconditional`. -/
theorem benchmark1_joint_nonvacuity :
    let y₁ : TauCeti.Wkp volume unitIntervalOpen 2 2 :=
      wkpOfContDiffOn 2 (fun x : ℝ ↦ x ^ 3 + 2 * x ^ 2 - (1 / 2) * x + 1) (by fun_prop)
    1 < 2 ∧ 2 < 10 ∧ 2 < 100 ∧ 10 * 100 = 1000 ∧
      (0 : ℝ) < 239 / 10000 ∧ (0 : ℝ) < √(1 / 5) ∧
      (0 : ℝ) < 1 / 20 ∧ (1 / 20 : ℝ) < 0.37 ∧
      coarseMesh 10 ^ 2 / ((100 : ℕ) : ℝ) < (√(1 / 5)) ^ 2 ∧
      ‖weakDerivLpL 1 2 (by decide) y₁‖ ≤ 5 ∧
      ∀ yTilde : Fin 10 → ℝ, ∃! fStar,
        fStar ∈ admissibleForTarget 2 (by decide) y₁ ∧
          ∀ g ∈ admissibleForTarget 2 (by decide) y₁,
            tikhonovFunctional 10 2 ((239 / 10000) * (√(1 / 5)) ^ 2 / ((100 : ℕ) : ℝ))
              yTilde fStar ≤
            tikhonovFunctional 10 2 ((239 / 10000) * (√(1 / 5)) ^ 2 / ((100 : ℕ) : ℝ))
              yTilde g := by
  intro y₁
  have hf_cd : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 3 + 2 * x ^ 2 - (1 / 2) * x + 1) := by fun_prop
  have hd1 : deriv (fun x : ℝ ↦ x ^ 3 + 2 * x ^ 2 - (1 / 2) * x + 1) =
      fun s : ℝ ↦ 3 * s ^ 2 + 4 * s - 1 / 2 := by
    ext s
    have h : HasDerivAt (fun x : ℝ ↦ x ^ 3 + 2 * x ^ 2 - (1 / 2) * x + 1)
        (3 * s ^ 2 + 4 * s - 1 / 2) s := by
      have hbase := (((hasDerivAt_pow 3 s).add ((hasDerivAt_pow 2 s).const_mul 2)).sub
        ((hasDerivAt_id s).const_mul (1 / 2))).add (hasDerivAt_const s 1)
      exact (hbase.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply, id_eq])).congr_deriv (by norm_num; ring)
    exact h.deriv
  have hy1_ae : (weakDerivLpL 1 2 (by decide) y₁ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun s : ℝ ↦ 3 * s ^ 2 + 4 * s - 1 / 2 := by
    refine (weakDerivLpL_wkpOfContDiffOn_ae (p := 2) 1 2 (by decide) _ hf_cd.contDiffOn).trans ?_
    filter_upwards with x; rw [iteratedDeriv_one, hd1]
  have hy1_le : ‖weakDerivLpL 1 2 (by decide) y₁‖ ≤ 5 := by
    have hsq : ‖weakDerivLpL 1 2 (by decide) y₁‖ ^ 2 ≤ 5 ^ 2 := by
      rw [l2_norm_sq_eq_setIntegral,
        MeasureTheory.integral_congr_ae (hy1_ae.mono fun _ hx ↦ congrArg (· ^ 2) hx)]
      have hcont : Continuous (fun s : ℝ ↦ 3 * s ^ 2 + 4 * s - 1 / 2) := by fun_prop
      have hpow_int : ∫ x in Set.Ioo (0 : ℝ) 1, (3 * x ^ 2 + 4 * x - 1 / 2) ^ 2 = 623 / 60 := by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        let Qp : ℝ → ℝ := fun t ↦
          (9 / 5) * t ^ 5 + 6 * t ^ 4 + (13 / 3) * t ^ 3 - 2 * t ^ 2 + (1 / 4) * t
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt Qp ((3 * t ^ 2 + 4 * t - 1 / 2) ^ 2) t := fun t _ ↦ by
          have hbase := ((((hasDerivAt_pow 5 t).const_mul (9 / 5 : ℝ)).add
            ((hasDerivAt_pow 4 t).const_mul 6)).add
            ((hasDerivAt_pow 3 t).const_mul (13 / 3 : ℝ))).sub
            ((hasDerivAt_pow 2 t).const_mul 2) |>.add ((hasDerivAt_id t).const_mul (1 / 4 : ℝ))
          exact (hbase.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
            dsimp only [Qp, Pi.add_apply, Pi.sub_apply, id_eq])).congr_deriv (by norm_num; ring)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((hcont.pow 2).intervalIntegrable 0 1)
        rw [hftc]; dsimp only [Qp]; norm_num
      rw [hpow_int]; norm_num
    have hle := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by norm_num)] at hle
  have hα_pos : 0 < (239 / 10000 : ℝ) * (√(1 / 5)) ^ 2 / ((100 : ℕ) : ℝ) := by positivity
  refine ⟨by decide, by decide, by decide, rfl, by norm_num, by positivity, by norm_num,
    by norm_num, ?_, hy1_le, fun yTilde ↦ existsUnique_tikhonovMinimizer
      (by decide : 1 ≤ 10) (by decide : 1 ≤ 2) (by decide : 2 < 10) hα_pos
      (endpointVal0 2 (by decide) y₁) (endpointVal1 2 (by decide) y₁) yTilde⟩
  rw [coarseMesh_def, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **Section 5 Benchmark 2 joint non-vacuity (`arXiv:2102.09128v1`, lines 821–830)**: on the
Section 5 quartic test function `y₂(x) = 1 + 10 x^2 (1 - x)^2` with `k = 2, L = 10^6, M = 10`,
`N = 10^5, σ^2 = 0.25, cBar = 1, p = 0.05, Q = 5`, all standing hypotheses hold simultaneously
and yield a unique minimizer `f_*` satisfying `norm_error_weakDeriv_le_k2_unconditional`. -/
theorem benchmark2_joint_nonvacuity :
    let y₂ : TauCeti.Wkp volume unitIntervalOpen 2 2 :=
      wkpOfContDiffOn 2 (fun x : ℝ ↦ 1 + 10 * x ^ 2 * (1 - x) ^ 2) (by fun_prop)
    1 < 2 ∧ 2 < 10 ∧ 2 < 100000 ∧ 10 * 100000 = 1000000 ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧
      (0 : ℝ) < 1 / 20 ∧ (1 / 20 : ℝ) < 0.37 ∧
      coarseMesh 10 ^ 2 / ((100000 : ℕ) : ℝ) < (1 / 2 : ℝ) ^ 2 ∧
      ‖weakDerivLpL 1 2 (by decide) y₂‖ ≤ 5 ∧
      ∀ yTilde : Fin 10 → ℝ, ∃! fStar,
        fStar ∈ admissibleForTarget 2 (by decide) y₂ ∧
          ∀ g ∈ admissibleForTarget 2 (by decide) y₂,
            tikhonovFunctional 10 2 (1 * (1 / 2 : ℝ) ^ 2 / ((100000 : ℕ) : ℝ)) yTilde fStar ≤
              tikhonovFunctional 10 2 (1 * (1 / 2 : ℝ) ^ 2 / ((100000 : ℕ) : ℝ)) yTilde g := by
  intro y₂
  have hf_cd : ContDiff ℝ 2 (fun x : ℝ ↦ 1 + 10 * x ^ 2 * (1 - x) ^ 2) := by fun_prop
  have hf_exp : (fun x : ℝ ↦ 1 + 10 * x ^ 2 * (1 - x) ^ 2) =
      fun s : ℝ ↦ 10 * s ^ 4 - 20 * s ^ 3 + 10 * s ^ 2 + 1 := by
    ext s; ring
  have hd1 : deriv (fun x : ℝ ↦ 1 + 10 * x ^ 2 * (1 - x) ^ 2) =
      fun s : ℝ ↦ 40 * s ^ 3 - 60 * s ^ 2 + 20 * s := by
    ext s; rw [hf_exp]
    have h : HasDerivAt (fun x : ℝ ↦ 10 * x ^ 4 - 20 * x ^ 3 + 10 * x ^ 2 + 1)
        (40 * s ^ 3 - 60 * s ^ 2 + 20 * s) s := by
      have hbase := (((hasDerivAt_pow 4 s).const_mul 10).sub
        ((hasDerivAt_pow 3 s).const_mul 20)).add
        (((hasDerivAt_pow 2 s).const_mul 10).add (hasDerivAt_const s 1))
      exact (hbase.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply]; ring)).congr_deriv (by norm_num; ring)
    exact h.deriv
  have hy2_ae : (weakDerivLpL 1 2 (by decide) y₂ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun s : ℝ ↦ 40 * s ^ 3 - 60 * s ^ 2 + 20 * s := by
    refine (weakDerivLpL_wkpOfContDiffOn_ae (p := 2) 1 2 (by decide) _ hf_cd.contDiffOn).trans ?_
    filter_upwards with x; rw [iteratedDeriv_one, hd1]
  have hy2_le : ‖weakDerivLpL 1 2 (by decide) y₂‖ ≤ 5 := by
    have hsq : ‖weakDerivLpL 1 2 (by decide) y₂‖ ^ 2 ≤ 5 ^ 2 := by
      rw [l2_norm_sq_eq_setIntegral,
        MeasureTheory.integral_congr_ae (hy2_ae.mono fun _ hx ↦ congrArg (· ^ 2) hx)]
      have hcont : Continuous (fun s : ℝ ↦ 40 * s ^ 3 - 60 * s ^ 2 + 20 * s) := by fun_prop
      have hmono : ∫ x in Set.Ioo (0 : ℝ) 1, (40 * x ^ 3 - 60 * x ^ 2 + 20 * x) ^ 2 ≤
          ∫ _ in Set.Ioo (0 : ℝ) 1, (5 : ℝ) ^ 2 := by
        refine setIntegral_mono_on
          ((hcont.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioo fun x hx ↦ ?_
        have h3_poly : 40 * x ^ 3 - 60 * x ^ 2 + 20 * x = 20 * x * (1 - x) * (1 - 2 * x) := by ring
        rw [h3_poly, ← sq_abs]
        have hx1m : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
        have hx1m_nn : 0 ≤ x * (1 - x) := by nlinarith [hx.1, hx.2]
        have h2x_abs : |1 - 2 * x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
        have habs : |20 * x * (1 - x) * (1 - 2 * x)| ≤ 5 := by
          calc |20 * x * (1 - x) * (1 - 2 * x)|
              = 20 * (x * (1 - x)) * |1 - 2 * x| := by
                rw [show 20 * x * (1 - x) * (1 - 2 * x) = 20 * (x * (1 - x)) * (1 - 2 * x) by ring,
                  abs_mul, abs_of_nonneg (by positivity)]
            _ ≤ 20 * (1 / 4) * 1 := by
                gcongr
            _ = 5 := by norm_num
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [Real.volume_real_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hmono
    have hle := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by norm_num)] at hle
  have hα_pos : 0 < (1 : ℝ) * (1 / 2 : ℝ) ^ 2 / ((100000 : ℕ) : ℝ) := by positivity
  refine ⟨by decide, by decide, by decide, rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, hy2_le, fun yTilde ↦ existsUnique_tikhonovMinimizer
      (by decide : 1 ≤ 10) (by decide : 1 ≤ 2) (by decide : 2 < 10) hα_pos
      (endpointVal0 2 (by decide) y₂) (endpointVal1 2 (by decide) y₂) yTilde⟩
  rw [coarseMesh_def]; norm_num

end Papers.arxiv_2102_09128

end
