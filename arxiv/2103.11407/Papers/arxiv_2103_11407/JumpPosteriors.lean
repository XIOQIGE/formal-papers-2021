module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.LevyDensities
public import Papers.arxiv_2103_11407.MixedTruncatedPoisson
public import TauCeti.Probability.Distributions.Gamma.Poisson
public import TauCeti.Probability.Distributions.MultivariateHypergeometric.Basic

/-!
# Exchangeable Cluster Probability Functions, Posterior Jumps, and Truncated Bernoulli Laws

This module formalizes the multi-group exchangeable cluster probability function (ECPF) weights,
the generalized Gamma ECPF evaluation (including the missing `(κ + ζ) ^ (r * α)` factor in
equation `(3.12)` and an unconditional counterexample on `ggLevyDensity (1 / 2) 1 1`), the Section
4 Bernoulli GG-Beta ECPF likelihood factorization `(4.2)`, posterior jump densities and Gamma/Beta
conjugacy for both generalized Gamma and stable-Beta CRMs, and the mixed zero-truncated Binomial /
multivariate Hypergeometric representation of Corollary 3.8.

## Main declarations

* ECPF and generalized Gamma ECPF calculations: `ecpfWeight`,
  `ecpfWeight_eq_factorial_mul_psi_mul_mtp`, `ecpfWeight_ggLevyDensity`, `ecpf`,
  `factorial_mul_ecpf_gg`, `factorial_mul_ecpf_ggLevyDensity`, `ecpf_gg_eq312_counterexample`,
  `berECPF_eq_factorial_mul_ecpf`.
* Posterior jump densities and measures: `jumpPosteriorDensity`,
  `jumpPosteriorDensity_of_pos`, `jumpPosteriorDensity_of_nonpos`, `jumpPosteriorMeasure`,
  `jumpPosteriorMeasure_gg_eq_gammaMeasure`, `jumpPosteriorMeasure_ggLevyDensity_eq_gammaMeasure`,
  `jumpPosteriorDensity_sbp_eq`, `jumpPosteriorDensity_sbpLevyDensity_eq`,
  `bind_jumpPosteriorMeasure_gg_poissonMeasure`,
  `bind_jumpPosteriorMeasure_ggLevyDensity_poissonMeasure`.
* Mixed zero-truncated Binomial and multivariate Hypergeometric: `bernoulliJointTruncWeight`,
  `bernoulliJointTruncWeight_sbp`, `bernoulliJointTruncWeight_bp`, `bernoulliJointTruncMeasure`,
  `bernoulliJointTruncMeasure_singleton`, `map_sum_bernoulliJointTruncMeasure_singleton`,
  `isProbabilityMeasure_bernoulliJointTruncMeasure`,
  `isProbabilityMeasure_bernoulliJointTruncMeasure_sbp`,
  `cond_bernoulliJointTruncMeasure_eq_multivariateHypergeometric`,
  `multivariateHypergeometricMeasure_ones_singleton`.

## Source correspondence

* Section 3.2 (`ECPF`, `JumpsDist1`), Section 3.2.1 (`GGBlikelihood`), and Section 3.3.2
  (`expBeta`) (`arXiv:2103.11407v1`).
* Section 3.7, equations `truncatedMBernoulli` and Corollary `jointtruncbernoulli`
  (`arXiv:2103.11407v1`).
* Section 4.2, equation `berECPF` (`arXiv:2103.11407v1`).

## Formalization notes

* Equation `(3.12)` (``, Section 3.2.1) omits `(κ + ζ) ^ (r * α)` on the
  right-hand side; see `factorial_mul_ecpf_ggLevyDensity` and `ecpf_gg_eq312_counterexample`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2103_11407

/-! ## Section 1: ECPF Weights, Generalized Gamma ECPF, and Section 4 `(4.2)` -/

/-- The cluster weight `ϖ(m | κ, τ) = ∫₀^∞ κ ^ m * x ^ m * exp (-x * κ) * τ x dx`. -/
def ecpfWeight (τ : ℝ → ℝ) (κ : ℝ) (m : ℕ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), κ ^ m * x ^ m * Real.exp (-x * κ) * τ x

/-- Unfolding lemma for `ecpfWeight`. -/
theorem ecpfWeight_def (τ : ℝ → ℝ) (κ : ℝ) (m : ℕ) :
    ecpfWeight τ κ m = ∫ x in Ioi (0 : ℝ), κ ^ m * x ^ m * Real.exp (-x * κ) * τ x :=
  (rfl)

/-- For `1 ≤ m` and nonzero Laplace exponent, the ECPF cluster weight satisfies
`ϖ(m | κ, τ) = m! * ψ(κ) * mtpUnivariatePMF τ κ m`. -/
theorem ecpfWeight_eq_factorial_mul_psi_mul_mtp (τ : ℝ → ℝ) (κ : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hψ : ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x ≠ 0) :
    ecpfWeight τ κ m =
      (m.factorial : ℝ) * (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x) *
        mtpUnivariatePMF τ κ m := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [ecpfWeight, mtpUnivariatePMF_of_ne_zero τ κ hm0]
  have hpull : ∫ x in Ioi (0 : ℝ), κ ^ m * x ^ m * Real.exp (-x * κ) * τ x =
      κ ^ m * ∫ x in Ioi (0 : ℝ), x ^ m * Real.exp (-x * κ) * τ x := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  rw [hpull]
  set I := ∫ x in Ioi (0 : ℝ), x ^ m * Real.exp (-x * κ) * τ x
  set ψ := ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x
  field_simp [hfac, hψ]

private lemma integral_gg_moment {α ζ κ θ : ℝ} {m : ℕ}
    (hα1 : α < 1) (hκ : 0 < κ) (hζ : 0 ≤ ζ) (hm : 1 ≤ m)
    {τ : ℝ → ℝ}
    (hτ : ∀ x > 0, τ x = θ / Real.Gamma (1 - α) * x ^ (-α - 1) * Real.exp (-ζ * x)) :
    ∫ x in Ioi (0 : ℝ), x ^ m * Real.exp (-x * κ) * τ x =
      θ / Real.Gamma (1 - α) * (κ + ζ) ^ (α - m) * Real.Gamma (m - α) := by
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      x ^ m * Real.exp (-x * κ) * τ x = x ^ m * Real.exp (-x * κ) * ggLevyDensity α ζ θ x := by
    intro x hx
    rw [hτ x hx, ggLevyDensity_of_pos α ζ θ hx]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_pow_exp_mul_ggLevyDensity hα1 hm (add_pos_of_pos_of_nonneg hκ hζ)]

/-- Closed-form ECPF cluster weight for `ggLevyDensity α ζ θ₀` when `α < 1`, `1 ≤ m`, and
`0 < κ + ζ`. -/
theorem ecpfWeight_ggLevyDensity {α ζ κ θ₀ : ℝ} {m : ℕ}
    (hα1 : α < 1) (hm : 1 ≤ m) (hκζ : 0 < κ + ζ) :
    ecpfWeight (ggLevyDensity α ζ θ₀) κ m =
      θ₀ * (κ / (κ + ζ)) ^ m * (κ + ζ) ^ α * (Real.Gamma (m - α) / Real.Gamma (1 - α)) := by
  rw [ecpfWeight]
  have hpull : ∫ x in Ioi (0 : ℝ),
      κ ^ m * x ^ m * Real.exp (-x * κ) * ggLevyDensity α ζ θ₀ x =
      κ ^ m * ∫ x in Ioi (0 : ℝ), x ^ m * Real.exp (-x * κ) * ggLevyDensity α ζ θ₀ x := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  rw [hpull, integral_pow_exp_mul_ggLevyDensity hα1 hm hκζ, Real.rpow_sub hκζ,
    Real.rpow_natCast, div_pow]
  ring

/-- The exchangeable cluster probability function (ECPF) `ϱ(counts; n | γ₀, τ, κ)`. -/
def ecpf {r : ℕ} (counts : Fin r → ℕ) (γ₀ : ℝ) (τ : ℝ → ℝ) (κ : ℝ) : ℝ :=
  γ₀ ^ r / (∑ k, counts k).factorial *
    Real.exp (-γ₀ * (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x)) *
    ∏ k, ecpfWeight τ κ (counts k)

/-- Unfolding lemma for `ecpf`. -/
theorem ecpf_def {r : ℕ} (counts : Fin r → ℕ) (γ₀ : ℝ) (τ : ℝ → ℝ) (κ : ℝ) :
    ecpf counts γ₀ τ κ =
      γ₀ ^ r / (∑ k, counts k).factorial *
        Real.exp (-γ₀ * (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x)) *
        ∏ k, ecpfWeight τ κ (counts k) :=
  (rfl)

/-- **Repaired generalized Gamma ECPF identity** (for any Lévy density matching `ggLevyDensity`
on `(0, ∞)`): with the missing `(κ + ζ) ^ (r * α)` factor included, `n! * ecpf counts γ₀ τ κ`
equals `exp (-θ₀ * γ₀ * ψ_gg) * θ₀ ^ r * γ₀ ^ r * (κ / (κ + ζ)) ^ n * (κ + ζ) ^ (r * α) *
∏ k, Γ(counts k - α) / Γ(1 - α)`. -/
theorem factorial_mul_ecpf_gg {r : ℕ} {counts : Fin r → ℕ} (hcounts : ∀ k, 1 ≤ counts k)
    {α ζ κ θ₀ γ₀ ψ_gg : ℝ} (hα1 : α < 1) (hκ : 0 < κ) (hζ : 0 ≤ ζ) {τ : ℝ → ℝ}
    (hτ : ∀ x > 0, τ x = θ₀ / Real.Gamma (1 - α) * x ^ (-α - 1) * Real.exp (-ζ * x))
    (hψ : ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x = θ₀ * ψ_gg) :
    ((∑ k, counts k).factorial : ℝ) * ecpf counts γ₀ τ κ =
      Real.exp (-θ₀ * γ₀ * ψ_gg) * θ₀ ^ r * γ₀ ^ r * (κ / (κ + ζ)) ^ (∑ k, counts k) *
        (κ + ζ) ^ ((r : ℝ) * α) * ∏ k, Real.Gamma (counts k - α) / Real.Gamma (1 - α) := by
  have hrate : 0 < κ + ζ := add_pos_of_pos_of_nonneg hκ hζ
  have hfac : ((∑ k, counts k).factorial : ℝ) ≠ 0 := by positivity
  have hwt : ∀ k : Fin r, ecpfWeight τ κ (counts k) =
      θ₀ * (κ / (κ + ζ)) ^ counts k * (κ + ζ) ^ α *
        (Real.Gamma (counts k - α) / Real.Gamma (1 - α)) := fun k ↦ by
    rw [ecpfWeight]
    have hpull : ∫ x in Ioi (0 : ℝ), κ ^ counts k * x ^ counts k * Real.exp (-x * κ) * τ x =
        κ ^ counts k * ∫ x in Ioi (0 : ℝ), x ^ counts k * Real.exp (-x * κ) * τ x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
    rw [hpull, integral_gg_moment hα1 hκ hζ (hcounts k) hτ, Real.rpow_sub hrate,
      Real.rpow_natCast, div_pow]
    ring
  rw [ecpf, hψ]
  have hprod : ∏ k : Fin r, ecpfWeight τ κ (counts k) =
      θ₀ ^ r * (κ / (κ + ζ)) ^ (∑ k, counts k) * (κ + ζ) ^ ((r : ℝ) * α) *
        ∏ k, Real.Gamma (counts k - α) / Real.Gamma (1 - α) := by
    simp_rw [hwt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, ← Real.rpow_natCast ((κ + ζ) ^ α) r,
      ← Real.rpow_mul hrate.le, mul_comm α (r : ℝ)]
  rw [hprod]
  have hexp : -γ₀ * (θ₀ * ψ_gg) = -θ₀ * γ₀ * ψ_gg := by ring
  rw [hexp]
  field_simp [hfac]

/-- **Unconditional generalized Gamma ECPF identity** for `ggLevyDensity α ζ θ₀`:
`n! * ecpf counts γ₀ (ggLevyDensity α ζ θ₀) κ` equals
`exp (-θ₀ * γ₀ * ggLaplaceExponent α ζ κ) * θ₀ ^ r * γ₀ ^ r * (κ / (κ + ζ)) ^ n *
(κ + ζ) ^ (r * α) * ∏ k, Γ(counts k - α) / Γ(1 - α)`. -/
theorem factorial_mul_ecpf_ggLevyDensity {r : ℕ} {counts : Fin r → ℕ}
    (hcounts : ∀ k, 1 ≤ counts k) {α ζ κ θ₀ γ₀ : ℝ} (hα1 : α < 1) (hκ : 0 < κ) (hζ : 0 ≤ ζ)
    (hζ_pos : α ≤ 0 → 0 < ζ) :
    ((∑ k, counts k).factorial : ℝ) * ecpf counts γ₀ (ggLevyDensity α ζ θ₀) κ =
      Real.exp (-θ₀ * γ₀ * ggLaplaceExponent α ζ κ) * θ₀ ^ r * γ₀ ^ r *
        (κ / (κ + ζ)) ^ (∑ k, counts k) * (κ + ζ) ^ ((r : ℝ) * α) *
        ∏ k, Real.Gamma (counts k - α) / Real.Gamma (1 - α) :=
  factorial_mul_ecpf_gg hcounts hα1 hκ hζ (fun _ hx ↦ ggLevyDensity_of_pos α ζ θ₀ hx)
    (integral_one_sub_exp_mul_ggLevyDensity hα1 hζ hζ_pos hκ.le)

/-- **Unconditional counterexample to equation `GGBlikelihood` as printed** (missing
`(κ + ζ) ^ (r * α)`): for `τ := ggLevyDensity (1 / 2) 1 1` with `κ = 1`, `γ₀ = 1`, `r = 1`, and
`counts = ![1]`, the true value `n! * ecpf` equals `exp (-2 * (√2 - 1)) * (1 / 2) * √2`, whereas
the printed formula without `(κ + ζ) ^ (r * α)` evaluates to `exp (-2 * (√2 - 1)) * (1 / 2)`. -/
theorem ecpf_gg_eq312_counterexample :
    let α : ℝ := 1 / 2
    let ζ : ℝ := 1
    let κ : ℝ := 1
    let θ₀ : ℝ := 1
    let γ₀ : ℝ := 1
    let ψ_gg : ℝ := ggLaplaceExponent α ζ κ
    let counts : Fin 1 → ℕ := ![1]
    let τ : ℝ → ℝ := ggLevyDensity α ζ θ₀
    ((∑ k, counts k).factorial : ℝ) * ecpf counts γ₀ τ κ =
      Real.exp (-2 * (Real.sqrt 2 - 1)) * (1 / 2) * Real.sqrt 2 ∧
    ((∑ k, counts k).factorial : ℝ) * ecpf counts γ₀ τ κ ≠
      Real.exp (-θ₀ * γ₀ * ψ_gg) * θ₀ ^ 1 * γ₀ ^ 1 * (κ / (κ + ζ)) ^ (∑ k, counts k) *
        ∏ k, Real.Gamma (counts k - α) / Real.Gamma (1 - α) := by
  intro α ζ κ θ₀ γ₀ ψ_gg counts τ
  have hcounts : ∀ k : Fin 1, 1 ≤ counts k := fun k ↦ by
    fin_cases k
    simp [counts]
  have htrue := factorial_mul_ecpf_ggLevyDensity hcounts (α := α) (ζ := ζ) (κ := κ)
    (θ₀ := θ₀) (γ₀ := γ₀) (by norm_num [α]) (by norm_num [κ]) (by norm_num [ζ])
    (fun h ↦ by linarith)
  have hψ : ggLaplaceExponent α ζ κ = 2 * (Real.sqrt 2 - 1) := by
    rw [ggLaplaceExponent_pos (by norm_num [α]) κ]
    dsimp only [α, ζ, κ]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.one_rpow,
      show (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 by rw [Real.sqrt_eq_rpow]]
    ring
  have hsum : ∑ k : Fin 1, counts k = 1 := by simp [counts]
  have hprod : (∏ k : Fin 1, Real.Gamma ((counts k : ℝ) - α) / Real.Gamma (1 - α)) = 1 := by
    have hGne : Real.Gamma (1 - α) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by norm_num [α] : (0 : ℝ) < 1 - α)).ne'
    simp [counts, div_self hGne]
  have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
  have hval : ((∑ k, counts k).factorial : ℝ) * ecpf counts γ₀ τ κ =
      Real.exp (-2 * (Real.sqrt 2 - 1)) * (1 / 2) * Real.sqrt 2 := by
    rw [htrue, hψ, hsum, hprod]
    simp only [α, ζ, κ, θ₀, γ₀, pow_one, Nat.cast_one, one_mul, mul_one, neg_mul]
    norm_num [h2pow]
  refine ⟨hval, ?_⟩
  dsimp only [ψ_gg]
  rw [hval, hψ, hsum, hprod]
  simp only [ζ, κ, θ₀, γ₀, pow_one, one_mul, mul_one, neg_mul]
  intro heq
  have hsq : Real.sqrt 2 = 1 := by
    have hcancel : Real.exp (-(2 * (Real.sqrt 2 - 1))) * (1 / 2) * Real.sqrt 2 =
        Real.exp (-(2 * (Real.sqrt 2 - 1))) * (1 / 2) * 1 := by
      linarith [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num]
    have hfactor : Real.exp (-(2 * (Real.sqrt 2 - 1))) * (1 / 2) ≠ 0 := by positivity
    exact mul_left_cancel₀ hfactor hcancel
  have h2 : (2 : ℝ) = 1 := by
    have := congrArg (fun x : ℝ ↦ x ^ 2) hsq
    norm_num at this
  norm_num at h2

/-- **Section 4 Bernoulli GG-Beta ECPF likelihood factorization**: in the `0 < α < 1`, `0 ≤ ζ`,
`γ₀ = 1` generalized Gamma regime, rewriting `θ₀` in terms of `ψ₀ := θ₀ * ggLaplaceExponent α ζ κ`
turns `n! * ecpf counts 1 (ggLevyDensity α ζ θ₀) κ * ∏ j, (ψ j / κ) ^ (d j)` into the explicit
Section 4 factor `(4.2)`. -/
theorem berECPF_eq_factorial_mul_ecpf {r J : ℕ} {counts : Fin r → ℕ}
    (hcounts : ∀ k, 1 ≤ counts k) {α ζ θ₀ κ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hζ : 0 ≤ ζ) (hκ : 0 < κ)
    (ψ : Fin J → ℝ) (d : Fin J → ℕ) :
    let ψ₀ := θ₀ * ggLaplaceExponent α ζ κ
    ψ₀ ^ r * Real.exp (-ψ₀) *
        (∏ k : Fin r,
          κ ^ counts k * (κ + ζ) ^ (α - counts k) / ((κ + ζ) ^ α - ζ ^ α) *
            (α * Real.Gamma (counts k - α) / Real.Gamma (1 - α))) *
        (∏ j : Fin J, (ψ j / κ) ^ d j) =
      ((∑ k, counts k).factorial : ℝ) * ecpf counts 1 (ggLevyDensity α ζ θ₀) κ *
        (∏ j : Fin J, (ψ j / κ) ^ d j) := by
  intro ψ₀
  have hrate : 0 < κ + ζ := add_pos_of_pos_of_nonneg hκ hζ
  have hdiff : (κ + ζ) ^ α - ζ ^ α ≠ 0 :=
    sub_ne_zero.mpr (Real.rpow_lt_rpow hζ (by linarith) hα0).ne'
  have hψ₀ : ψ₀ = θ₀ * (((κ + ζ) ^ α - ζ ^ α) / α) := by
    dsimp [ψ₀]
    rw [ggLaplaceExponent_pos hα0]
  have hecpf := factorial_mul_ecpf_ggLevyDensity hcounts hα1 hκ hζ
    (fun h ↦ absurd h (not_le_of_gt hα0)) (θ₀ := θ₀) (γ₀ := 1)
  rw [hecpf, one_pow, mul_one]
  have hprod_split :
      (∏ k : Fin r,
        κ ^ counts k * (κ + ζ) ^ (α - counts k) / ((κ + ζ) ^ α - ζ ^ α) *
          (α * Real.Gamma (counts k - α) / Real.Gamma (1 - α))) =
      (α / ((κ + ζ) ^ α - ζ ^ α)) ^ r * (κ / (κ + ζ)) ^ (∑ k, counts k) *
        (κ + ζ) ^ ((r : ℝ) * α) *
        ∏ k : Fin r, Real.Gamma (counts k - α) / Real.Gamma (1 - α) := by
    have hterm : ∀ k : Fin r,
        κ ^ counts k * (κ + ζ) ^ (α - counts k) / ((κ + ζ) ^ α - ζ ^ α) *
          (α * Real.Gamma (counts k - α) / Real.Gamma (1 - α)) =
        (α / ((κ + ζ) ^ α - ζ ^ α)) *
          ((κ / (κ + ζ)) ^ counts k * (κ + ζ) ^ α *
            (Real.Gamma (counts k - α) / Real.Gamma (1 - α))) := fun k ↦ by
      rw [Real.rpow_sub hrate, Real.rpow_natCast, div_pow]
      ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum, ← Real.rpow_natCast ((κ + ζ) ^ α) r,
      ← Real.rpow_mul hrate.le, mul_comm α (r : ℝ)]
    ring
  have hpow_r : (θ₀ * (((κ + ζ) ^ α - ζ ^ α) / α)) ^ r * (α / ((κ + ζ) ^ α - ζ ^ α)) ^ r =
      θ₀ ^ r := by
    rw [← mul_pow, mul_assoc,
      show (((κ + ζ) ^ α - ζ ^ α) / α) * (α / ((κ + ζ) ^ α - ζ ^ α)) = 1 by
        field_simp [hα0.ne', hdiff],
      mul_one]
  have hrexp : -(θ₀ * (((κ + ζ) ^ α - ζ ^ α) / α)) = -θ₀ * 1 * ggLaplaceExponent α ζ κ := by
    rw [ggLaplaceExponent_pos hα0]; ring
  rw [hprod_split, hψ₀, hrexp]
  calc
    (θ₀ * (((κ + ζ) ^ α - ζ ^ α) / α)) ^ r * Real.exp (-θ₀ * 1 * ggLaplaceExponent α ζ κ) *
        ((α / ((κ + ζ) ^ α - ζ ^ α)) ^ r * (κ / (κ + ζ)) ^ (∑ k, counts k) *
          (κ + ζ) ^ ((r : ℝ) * α) *
          ∏ k, Real.Gamma (counts k - α) / Real.Gamma (1 - α)) *
        ∏ j, (ψ j / κ) ^ d j
        = Real.exp (-θ₀ * 1 * ggLaplaceExponent α ζ κ) *
            ((θ₀ * (((κ + ζ) ^ α - ζ ^ α) / α)) ^ r * (α / ((κ + ζ) ^ α - ζ ^ α)) ^ r) *
            (κ / (κ + ζ)) ^ (∑ k, counts k) * (κ + ζ) ^ ((r : ℝ) * α) *
            (∏ k, Real.Gamma (counts k - α) / Real.Gamma (1 - α)) *
            ∏ j, (ψ j / κ) ^ d j := by ring
    _ = _ := by rw [hpow_r]

/-! ## Section 2: Posterior Jump Densities and Conjugate Laws -/

/-- The posterior density of an observed jump `t` given total feature count `n`, rate `κ`, and
Lévy density `τ` (supported on `(0, ∞)`). -/
def jumpPosteriorDensity (τ : ℝ → ℝ) (κ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if 0 < t then
    t ^ n * Real.exp (-t * κ) * τ t /
      (∫ v in Ioi (0 : ℝ), v ^ n * Real.exp (-v * κ) * τ v)
  else 0

/-- Unfolding lemma for `jumpPosteriorDensity`. -/
theorem jumpPosteriorDensity_def (τ : ℝ → ℝ) (κ : ℝ) (n : ℕ) (t : ℝ) :
    jumpPosteriorDensity τ κ n t =
      if 0 < t then
        t ^ n * Real.exp (-t * κ) * τ t /
          (∫ v in Ioi (0 : ℝ), v ^ n * Real.exp (-v * κ) * τ v)
      else 0 :=
  (rfl)

/-- For `0 < t`, `jumpPosteriorDensity τ κ n t` evaluates to the normalized tilted density. -/
@[simp]
theorem jumpPosteriorDensity_of_pos (τ : ℝ → ℝ) (κ : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    jumpPosteriorDensity τ κ n t =
      t ^ n * Real.exp (-t * κ) * τ t /
        (∫ v in Ioi (0 : ℝ), v ^ n * Real.exp (-v * κ) * τ v) := by
  simp [jumpPosteriorDensity, ht]

/-- For `t ≤ 0`, `jumpPosteriorDensity τ κ n t` vanishes. -/
@[simp]
theorem jumpPosteriorDensity_of_nonpos (τ : ℝ → ℝ) (κ : ℝ) (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    jumpPosteriorDensity τ κ n t = 0 := by
  simp [jumpPosteriorDensity, ht.not_gt]

/-- The posterior jump measure on `ℝ` with density `jumpPosteriorDensity τ κ n` against Lebesgue
measure. -/
def jumpPosteriorMeasure (τ : ℝ → ℝ) (κ : ℝ) (n : ℕ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (jumpPosteriorDensity τ κ n t)

/-- Unfolding lemma for `jumpPosteriorMeasure`. -/
theorem jumpPosteriorMeasure_def (τ : ℝ → ℝ) (κ : ℝ) (n : ℕ) :
    jumpPosteriorMeasure τ κ n =
      volume.withDensity fun t ↦ ENNReal.ofReal (jumpPosteriorDensity τ κ n t) :=
  (rfl)

/-- For a generalized Gamma Lévy density `τ` with parameters `(α, ζ, θ₀)`, the posterior jump
distribution given observed count `n ≥ 1` and total rate `κ > 0` is
`gammaMeasure (n - α) (ζ + κ)`. -/
theorem jumpPosteriorMeasure_gg_eq_gammaMeasure {α ζ κ θ₀ : ℝ} {n : ℕ}
    (hα1 : α < 1) (hκ : 0 < κ) (hζ : 0 ≤ ζ) (hθ : 0 < θ₀) (hn : 1 ≤ n) {τ : ℝ → ℝ}
    (hτ : ∀ x > 0, τ x = θ₀ / Real.Gamma (1 - α) * x ^ (-α - 1) * Real.exp (-ζ * x)) :
    jumpPosteriorMeasure τ κ n = gammaMeasure (n - α) (ζ + κ) := by
  have hshape : 0 < (n : ℝ) - α := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hrate : 0 < ζ + κ := add_pos_of_nonneg_of_pos hζ hκ
  rw [jumpPosteriorMeasure, gammaMeasure]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht0
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · rw [jumpPosteriorDensity_of_nonpos τ κ n ht_neg.le, ENNReal.ofReal_zero,
      gammaPDF_of_neg ht_neg]
  · rw [jumpPosteriorDensity_of_pos τ κ n ht_pos, gammaPDF_of_nonneg ht_pos.le,
      integral_gg_moment hα1 hκ hζ hn hτ, hτ t ht_pos]
    congr 1
    have hpow : t ^ n * t ^ (-α - 1) = t ^ ((n : ℝ) - α - 1) := by
      rw [← Real.rpow_natCast t n, ← Real.rpow_add ht_pos]
      congr 1
      ring
    have hexp : Real.exp (-t * κ) * Real.exp (-ζ * t) = Real.exp (-((ζ + κ) * t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hG1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hrate_eq : κ + ζ = ζ + κ := add_comm κ ζ
    have hrpow : ((κ + ζ) ^ (α - (n : ℝ)))⁻¹ = (ζ + κ) ^ ((n : ℝ) - α) := by
      rw [hrate_eq, ← Real.rpow_neg hrate.le]
      congr 1
      ring
    calc
      t ^ n * Real.exp (-t * κ) *
          (θ₀ / Real.Gamma (1 - α) * t ^ (-α - 1) * Real.exp (-ζ * t)) /
          (θ₀ / Real.Gamma (1 - α) * (κ + ζ) ^ (α - n) * Real.Gamma (n - α))
          = (θ₀ / Real.Gamma (1 - α)) * ((t ^ n * t ^ (-α - 1)) *
              (Real.exp (-t * κ) * Real.exp (-ζ * t))) /
            ((θ₀ / Real.Gamma (1 - α)) * ((κ + ζ) ^ (α - n) * Real.Gamma (n - α))) := by ring
      _ = (t ^ ((n : ℝ) - α - 1) * Real.exp (-((ζ + κ) * t))) /
            ((κ + ζ) ^ (α - n) * Real.Gamma (n - α)) := by
          rw [hpow, hexp, mul_div_mul_left _ _ (div_ne_zero hθ.ne' hG1)]
      _ = ((κ + ζ) ^ (α - n))⁻¹ / Real.Gamma (n - α) *
            t ^ ((n : ℝ) - α - 1) * Real.exp (-((ζ + κ) * t)) := by ring
      _ = (ζ + κ) ^ ((n : ℝ) - α) / Real.Gamma ((n : ℝ) - α) *
            t ^ ((n : ℝ) - α - 1) * Real.exp (-((ζ + κ) * t)) := by rw [hrpow]

/-- Unconditional Gamma posterior jump law for `ggLevyDensity α ζ θ₀`. -/
theorem jumpPosteriorMeasure_ggLevyDensity_eq_gammaMeasure {α ζ κ θ₀ : ℝ} {n : ℕ}
    (hα1 : α < 1) (hκ : 0 < κ) (hζ : 0 ≤ ζ) (hθ : 0 < θ₀) (hn : 1 ≤ n) :
    jumpPosteriorMeasure (ggLevyDensity α ζ θ₀) κ n = gammaMeasure (n - α) (ζ + κ) :=
  jumpPosteriorMeasure_gg_eq_gammaMeasure hα1 hκ hζ hθ hn
    (fun _ hx ↦ ggLevyDensity_of_pos α ζ θ₀ hx)

/-- For a stable-Beta Lévy density `ρ_{α,β}(p) = θ * p ^ (-α - 1) * (1 - p) ^ (β + α - 1)` on
`(0, 1)` (and `0` outside), the posterior jump density `jumpPosteriorDensity ρ κ n p` is the
exponentially tilted Beta density proportional to
`exp (-p * κ) * p ^ (n - α - 1) * (1 - p) ^ (β + α - 1)` on `(0, 1)`. -/
theorem jumpPosteriorDensity_sbp_eq {α β θ κ : ℝ} {n : ℕ} (hθ : 0 < θ) {ρ : ℝ → ℝ}
    (hρ_in : ∀ p ∈ Ioo (0 : ℝ) 1, ρ p = θ * p ^ (-α - 1) * (1 - p) ^ (β + α - 1))
    (hρ_out : ∀ p, 1 ≤ p → ρ p = 0) (p : ℝ) :
    jumpPosteriorDensity ρ κ n p =
      if 0 < p ∧ p < 1 then
        Real.exp (-p * κ) * p ^ ((n : ℝ) - α - 1) * (1 - p) ^ (β + α - 1) /
          (∫ v in Ioo (0 : ℝ) 1,
            Real.exp (-v * κ) * v ^ ((n : ℝ) - α - 1) * (1 - v) ^ (β + α - 1))
      else 0 := by
  have hint_eq : ∫ v in Ioi (0 : ℝ), v ^ n * Real.exp (-v * κ) * ρ v =
      θ * ∫ v in Ioo (0 : ℝ) 1,
        Real.exp (-v * κ) * v ^ ((n : ℝ) - α - 1) * (1 - v) ^ (β + α - 1) := by
    have hcongr : ∀ v ∈ Ioo (0 : ℝ) 1,
        v ^ n * Real.exp (-v * κ) * ρ v =
          θ * (Real.exp (-v * κ) * v ^ ((n : ℝ) - α - 1) * (1 - v) ^ (β + α - 1)) := by
      intro v hv
      rw [hρ_in v hv]
      have hpow : v ^ n * v ^ (-α - 1) = v ^ ((n : ℝ) - α - 1) := by
        rw [← Real.rpow_natCast v n, ← Real.rpow_add hv.1]
        congr 1
        ring
      calc
        v ^ n * Real.exp (-v * κ) * (θ * v ^ (-α - 1) * (1 - v) ^ (β + α - 1))
            = θ * (Real.exp (-v * κ) * (v ^ n * v ^ (-α - 1)) * (1 - v) ^ (β + α - 1)) := by ring
        _ = θ * (Real.exp (-v * κ) * v ^ ((n : ℝ) - α - 1) * (1 - v) ^ (β + α - 1)) := by
            rw [hpow]
    have h_ae : (fun v ↦ v ^ n * Real.exp (-v * κ) * ρ v) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (Ioo (0 : ℝ) 1).indicator
          (fun v ↦ θ * (Real.exp (-v * κ) * v ^ ((n : ℝ) - α - 1) * (1 - v) ^ (β + α - 1))) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun v hv ↦ ?_)
      by_cases hv1 : v < 1
      · have hmem : v ∈ Ioo (0 : ℝ) 1 := ⟨hv, hv1⟩
        simp only [Set.indicator_of_mem hmem]
        exact hcongr v hmem
      · have hnot : v ∉ Ioo (0 : ℝ) 1 := fun h ↦ hv1 h.2
        simp only [Set.indicator_of_notMem hnot]
        rw [hρ_out v (le_of_not_gt hv1), mul_zero]
    rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Ioo_subset_Ioi_self,
      integral_const_mul]
  by_cases hp : 0 < p ∧ p < 1
  · rw [ite_eq_left hp, jumpPosteriorDensity_of_pos ρ κ n hp.1, hρ_in p hp, hint_eq]
    have hpow : p ^ n * p ^ (-α - 1) = p ^ ((n : ℝ) - α - 1) := by
      rw [← Real.rpow_natCast p n, ← Real.rpow_add hp.1]
      congr 1
      ring
    calc
      p ^ n * Real.exp (-p * κ) * (θ * p ^ (-α - 1) * (1 - p) ^ (β + α - 1)) /
          (θ * ∫ v in Ioo (0 : ℝ) 1,
            Real.exp (-v * κ) * v ^ ((n : ℝ) - α - 1) * (1 - v) ^ (β + α - 1))
          = (θ * (Real.exp (-p * κ) * (p ^ n * p ^ (-α - 1)) * (1 - p) ^ (β + α - 1))) /
            (θ * ∫ v in Ioo (0 : ℝ) 1,
              Real.exp (-v * κ) * v ^ ((n : ℝ) - α - 1) * (1 - v) ^ (β + α - 1)) := by ring
      _ = Real.exp (-p * κ) * p ^ ((n : ℝ) - α - 1) * (1 - p) ^ (β + α - 1) /
            (∫ v in Ioo (0 : ℝ) 1,
              Real.exp (-v * κ) * v ^ ((n : ℝ) - α - 1) * (1 - v) ^ (β + α - 1)) := by
          rw [hpow, mul_div_mul_left _ _ hθ.ne']
  · rw [ite_eq_right hp]
    by_cases hp0 : 0 < p
    · have hp1 : 1 ≤ p := le_of_not_gt fun h ↦ hp ⟨hp0, h⟩
      rw [jumpPosteriorDensity_of_pos ρ κ n hp0, hρ_out p hp1, mul_zero, zero_div]
    · rw [jumpPosteriorDensity_of_nonpos ρ κ n (le_of_not_gt hp0)]

/-- Unconditional exponentially tilted Beta posterior jump density `(3.16)` for
`sbpLevyDensity α β θ`. -/
theorem jumpPosteriorDensity_sbpLevyDensity_eq {α β θ κ : ℝ} {n : ℕ} (hθ : 0 < θ) (p : ℝ) :
    jumpPosteriorDensity (sbpLevyDensity α β θ) κ n p =
      if 0 < p ∧ p < 1 then
        Real.exp (-p * κ) * p ^ ((n : ℝ) - α - 1) * (1 - p) ^ (β + α - 1) /
          (∫ v in Ioo (0 : ℝ) 1,
            Real.exp (-v * κ) * v ^ ((n : ℝ) - α - 1) * (1 - v) ^ (β + α - 1))
      else 0 :=
  jumpPosteriorDensity_sbp_eq hθ (fun _ hp ↦ sbpLevyDensity_of_mem α β θ hp)
    (fun _ hp ↦ sbpLevyDensity_of_notMem α β θ (fun h ↦ not_lt_of_ge hp h.2)) p

/-- **Predictive negative binomial law for generalized Gamma posterior jumps**:
mixing `poissonMeasure (γ * t.toNNReal)` against the generalized Gamma posterior jump law
`gammaMeasure (n - α) (ζ + κ)` yields
`negativeBinomialMeasure (n - α) ((ζ + κ) / (ζ + κ + γ))`. -/
theorem bind_jumpPosteriorMeasure_gg_poissonMeasure {α ζ κ : ℝ} {n : ℕ}
    (hα1 : α < 1) (hκ : 0 < κ) (hζ : 0 ≤ ζ) (hn : 1 ≤ n) (γ : ℝ≥0) :
    (gammaMeasure ((n : ℝ) - α) (ζ + κ)).bind (fun t ↦ poissonMeasure (γ * Real.toNNReal t)) =
      negativeBinomialMeasure ((n : ℝ) - α) ((ζ + κ) / (ζ + κ + γ)) := by
  have hshape : 0 < (n : ℝ) - α := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hrate : 0 < ζ + κ := add_pos_of_nonneg_of_pos hζ hκ
  exact bind_gammaMeasure_poissonMeasure_mul_toNNReal hshape hrate γ

/-- **Predictive negative binomial law directly on
`jumpPosteriorMeasure (ggLevyDensity α ζ θ₀)`**. -/
theorem bind_jumpPosteriorMeasure_ggLevyDensity_poissonMeasure {α ζ κ θ₀ : ℝ} {n : ℕ}
    (hα1 : α < 1) (hκ : 0 < κ) (hζ : 0 ≤ ζ) (hθ : 0 < θ₀) (hn : 1 ≤ n) (γ : ℝ≥0) :
    (jumpPosteriorMeasure (ggLevyDensity α ζ θ₀) κ n).bind
        (fun t ↦ poissonMeasure (γ * Real.toNNReal t)) =
      negativeBinomialMeasure ((n : ℝ) - α) ((ζ + κ) / (ζ + κ + γ)) := by
  rw [jumpPosteriorMeasure_ggLevyDensity_eq_gammaMeasure hα1 hκ hζ hθ hn]
  exact bind_jumpPosteriorMeasure_gg_poissonMeasure hα1 hκ hζ hn γ

/-! ## Section 3: Mixed Zero-Truncated Binomial and Multivariate Hypergeometric -/

/-- The joint zero-truncated Bernoulli weight
`b(m | ρ) = ∫₀¹ p ^ m * (1 - p) ^ (M - m) * ρ p dp / ∫₀¹ (1 - (1 - p) ^ M) * ρ p dp`. -/
def bernoulliJointTruncWeight (ρ : ℝ → ℝ) (M : ℕ) (m : ℕ) : ℝ :=
  (∫ p in Ioo (0 : ℝ) 1, p ^ m * (1 - p) ^ (M - m) * ρ p) /
    (∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * ρ p)

/-- Unfolding lemma for `bernoulliJointTruncWeight`. -/
theorem bernoulliJointTruncWeight_def (ρ : ℝ → ℝ) (M : ℕ) (m : ℕ) :
    bernoulliJointTruncWeight ρ M m =
      (∫ p in Ioo (0 : ℝ) 1, p ^ m * (1 - p) ^ (M - m) * ρ p) /
        (∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * ρ p) :=
  (rfl)

/-- Closed-form joint zero-truncated Bernoulli weight for the stable-Beta Lévy density
`sbpLevyDensity α β θ` when `θ ≠ 0`, `α < 1`, `0 < β + α`, and `1 ≤ m ≤ M`. -/
theorem bernoulliJointTruncWeight_sbp {α β θ : ℝ} {M m : ℕ}
    (hα : α < 1) (hβα : 0 < β + α) (hθ : θ ≠ 0) (hm : 1 ≤ m) (hmM : m ≤ M) :
    bernoulliJointTruncWeight (sbpLevyDensity α β θ) M m =
      (Real.Gamma (m - α) * Real.Gamma (M - m + β + α) / Real.Gamma (M + β)) /
        (∑ i ∈ Finset.Icc 1 M,
          Real.Gamma (1 - α) * Real.Gamma (β + α + (i : ℝ) - 1) / Real.Gamma (β + (i : ℝ))) := by
  rw [bernoulliJointTruncWeight,
    integral_pow_mul_one_sub_pow_mul_sbpLevyDensity_eq_gamma hα hβα hm hmM,
    integral_one_sub_one_sub_pow_mul_sbpLevyDensity M hα hβα, mul_div_mul_left _ _ hθ]

/-- For the homogeneous Beta process `bpLevyDensity θ` (`θ ≠ 0`), `(M.choose m) * b(m | ρ)` equals
`m⁻¹ / ∑ i ∈ Icc 1 M, i⁻¹` for `1 ≤ m ≤ M`. -/
theorem choose_mul_bernoulliJointTruncWeight_bp {θ : ℝ} {M m : ℕ}
    (hθ : θ ≠ 0) (hm : 1 ≤ m) (hmM : m ≤ M) :
    (M.choose m : ℝ) * bernoulliJointTruncWeight (bpLevyDensity θ) M m =
      (m : ℝ)⁻¹ / (∑ i ∈ Finset.Icc 1 M, (i : ℝ)⁻¹) := by
  have hsbp : bpLevyDensity θ = sbpLevyDensity 0 1 θ := by
    ext p; exact (sbpLevyDensity_zero_one θ p).symm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hG : Real.Gamma ((m : ℝ) - 0) * Real.Gamma ((M : ℝ) - m + 1 + 0) /
        Real.Gamma ((M : ℝ) + 1) =
      ((m - 1).factorial * (M - m).factorial : ℝ) / (M.factorial : ℝ) := by
    have hm1 : ((m : ℝ) - 0) = ((m - 1 : ℕ) : ℝ) + 1 := by
      rw [sub_zero, Nat.cast_sub hm, Nat.cast_one]; ring
    have hMm1 : ((M : ℝ) - m + 1 + 0) = ((M - m : ℕ) : ℝ) + 1 := by
      rw [add_zero, Nat.cast_sub hmM]
    rw [hm1, hMm1, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
      Real.Gamma_nat_eq_factorial]
  have hbin : (M.choose m : ℝ) *
        (((m - 1).factorial * (M - m).factorial : ℝ) / (M.factorial : ℝ)) = (m : ℝ)⁻¹ := by
    have hcomb := Nat.choose_mul_factorial_mul_factorial hmM
    have hm_split : m.factorial = m * (m - 1).factorial :=
      (Nat.mul_factorial_pred (Nat.pos_iff_ne_zero.mp hm)).symm
    rw [hm_split] at hcomb
    have hcombR : (M.choose m : ℝ) * (m * (m - 1).factorial * (M - m).factorial : ℝ) =
        (M.factorial : ℝ) := by
      rw [← mul_assoc]
      exact_mod_cast hcomb
    have hMfac : (M.factorial : ℝ) ≠ 0 := by positivity
    have hfac1 : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
    have hfac2 : ((M - m).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hm_pos.ne', hMfac, hfac1, hfac2]
    linear_combination hcombR
  rw [bernoulliJointTruncWeight]
  have hnum : ∫ p in Ioo (0 : ℝ) 1, p ^ m * (1 - p) ^ (M - m) * bpLevyDensity θ p =
      θ * (((m - 1).factorial * (M - m).factorial : ℝ) / (M.factorial : ℝ)) := by
    simp_rw [hsbp]
    rw [integral_pow_mul_one_sub_pow_mul_sbpLevyDensity_eq_gamma zero_lt_one (by norm_num) hm hmM,
      hG]
  rw [hnum, integral_one_sub_one_sub_pow_mul_bpLevyDensity, mul_div_mul_left _ _ hθ,
    ← mul_div_assoc, hbin]

/-- The joint zero-truncated Bernoulli measure on binary count vectors `a : Fin M → ℕ`, assigning
weight `ENNReal.ofReal (bernoulliJointTruncWeight ρ M (∑ i, a i))` to vectors with
`(∀ i, a i ≤ 1) ∧ 0 < ∑ i, a i` and `0` elsewhere. -/
def bernoulliJointTruncMeasure (ρ : ℝ → ℝ) (M : ℕ) : Measure (Fin M → ℕ) :=
  Measure.sum fun a : Fin M → ℕ ↦
    (if (∀ i, a i ≤ 1) ∧ 0 < ∑ i, a i then
      ENNReal.ofReal (bernoulliJointTruncWeight ρ M (∑ i, a i))
    else 0) • Measure.dirac a

/-- Unfolding lemma for `bernoulliJointTruncMeasure`. -/
theorem bernoulliJointTruncMeasure_def (ρ : ℝ → ℝ) (M : ℕ) :
    bernoulliJointTruncMeasure ρ M =
      Measure.sum fun a : Fin M → ℕ ↦
        (if (∀ i, a i ≤ 1) ∧ 0 < ∑ i, a i then
          ENNReal.ofReal (bernoulliJointTruncWeight ρ M (∑ i, a i))
        else 0) • Measure.dirac a :=
  (rfl)

/-- Singleton mass of `bernoulliJointTruncMeasure ρ M`. -/
@[simp, grind =]
theorem bernoulliJointTruncMeasure_singleton (ρ : ℝ → ℝ) (M : ℕ) (a : Fin M → ℕ) :
    bernoulliJointTruncMeasure ρ M {a} =
      if (∀ i, a i ≤ 1) ∧ 0 < ∑ i, a i then
        ENNReal.ofReal (bernoulliJointTruncWeight ρ M (∑ i, a i))
      else 0 := by
  rw [bernoulliJointTruncMeasure, Measure.sum_apply _ (measurableSet_singleton a)]
  rw [tsum_eq_single a]
  · simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton a),
      Set.indicator_of_mem (Set.mem_singleton a), Pi.one_apply, mul_one]
  · intro b hb
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton a),
      Set.indicator_of_notMem (show b ∉ ({a} : Set (Fin M → ℕ)) from hb), mul_zero]

/-- The finite set of binary vectors `a : Fin M → ℕ` with coordinate sum `m`. -/
private def binaryVectorsOfSum (M m : ℕ) : Finset (Fin M → ℕ) :=
  (Finset.piAntidiag Finset.univ m).filter (fun a ↦ ∀ i, a i ≤ 1)

private lemma mem_binaryVectorsOfSum {M m : ℕ} {a : Fin M → ℕ} :
    a ∈ binaryVectorsOfSum M m ↔ ∑ i, a i = m ∧ ∀ i, a i ≤ 1 := by
  classical
  simp [binaryVectorsOfSum, Finset.mem_piAntidiag]

/-- The number of binary vectors in `Fin M → ℕ` summing to `m` is `M.choose m`. -/
private lemma card_binaryVectorsOfSum (M m : ℕ) :
    (binaryVectorsOfSum M m).card = M.choose m := by
  classical
  have hbij : (binaryVectorsOfSum M m).card =
      (Finset.powersetCard m (Finset.univ : Finset (Fin M))).card := by
    refine Finset.card_bij (fun a _ ↦ Finset.univ.filter fun i ↦ a i = 1) ?_ ?_ ?_
    · intro a ha
      rw [mem_binaryVectorsOfSum] at ha
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hsum : ∑ i : Fin M, a i = (Finset.univ.filter fun i ↦ a i = 1).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hle := ha.2 i
        split_ifs with h <;> omega
      omega
    · intro a ha b hb heq
      rw [mem_binaryVectorsOfSum] at ha hb
      funext i
      have hiff : a i = 1 ↔ b i = 1 := by
        have := Finset.ext_iff.mp heq i
        simpa using this
      have ha' := ha.2 i
      have hb' := hb.2 i
      omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i ↦ if i ∈ s then 1 else 0, ?_, ?_⟩
      · rw [mem_binaryVectorsOfSum]
        refine ⟨?_, fun i ↦ by split_ifs <;> omega⟩
        simp [hs.2]
      · ext i
        simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Binomial identity for the zero-truncated sum
`∑_{m=1}^{M} C(M, m) p^m (1-p)^(M-m) = 1 - (1-p)^M`. -/
private lemma sum_Icc_choose_mul_pow (M : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) * (p ^ m * (1 - p) ^ (M - m)) = 1 - (1 - p) ^ M := by
  have hbinom := add_pow p (1 - p) M
  rw [add_sub_cancel, one_pow, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos M)] at hbinom
  have hico : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := rfl
  rw [hico] at hbinom
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one] at hbinom
  have hcomm : ∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) * (p ^ m * (1 - p) ^ (M - m)) =
      ∑ m ∈ Finset.Icc 1 M, p ^ m * (1 - p) ^ (M - m) * (M.choose m : ℝ) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- For `1 ≤ m`, the pushforward of `bernoulliJointTruncMeasure ρ M` under `a ↦ ∑ i, a i`
assigns mass `ENNReal.ofReal ((M.choose m : ℝ) * bernoulliJointTruncWeight ρ M m)` to `{m}`. -/
theorem map_sum_bernoulliJointTruncMeasure_singleton {ρ : ℝ → ℝ} {M m : ℕ}
    (hm1 : 1 ≤ m)
    (hρ_nonneg : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ ρ p)
    (hpos : 0 < ∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * ρ p) :
    (bernoulliJointTruncMeasure ρ M).map (fun a : Fin M → ℕ ↦ ∑ i, a i) {m} =
      ENNReal.ofReal ((M.choose m : ℝ) * bernoulliJointTruncWeight ρ M m) := by
  classical
  rw [Measure.map_apply (.of_discrete) (measurableSet_singleton m)]
  have hpre : (fun a : Fin M → ℕ ↦ ∑ i, a i) ⁻¹' {m} = {a : Fin M → ℕ | ∑ i, a i = m} := rfl
  rw [hpre, bernoulliJointTruncMeasure, Measure.sum_apply _ (.of_discrete)]
  have htsum : ∑' a : Fin M → ℕ,
      ((if (∀ i, a i ≤ 1) ∧ 0 < ∑ i, a i then
        ENNReal.ofReal (bernoulliJointTruncWeight ρ M (∑ i, a i))
      else 0) • Measure.dirac a) {b | ∑ i, b i = m} =
      ∑ a ∈ binaryVectorsOfSum M m, ENNReal.ofReal (bernoulliJointTruncWeight ρ M m) := by
    rw [tsum_eq_sum (s := binaryVectorsOfSum M m)]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [mem_binaryVectorsOfSum] at ha
      have hpos_sum : 0 < ∑ i, a i := by omega
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (.of_discrete),
        Set.indicator_of_mem (show a ∈ {b : Fin M → ℕ | ∑ i, b i = m} from ha.1),
        Pi.one_apply, mul_one, ite_eq_left ⟨ha.2, hpos_sum⟩, ha.1]
    · intro a ha
      rw [mem_binaryVectorsOfSum, not_and_or] at ha
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (.of_discrete)]
      rcases ha with hsum | hbin
      · rw [Set.indicator_of_notMem (show a ∉ {b : Fin M → ℕ | ∑ i, b i = m} from hsum), mul_zero]
      · rw [ite_eq_right (fun h ↦ hbin h.1), zero_mul]
  rw [htsum, Finset.sum_const, nsmul_eq_mul, card_binaryVectorsOfSum]
  have hwt_nn : 0 ≤ bernoulliJointTruncWeight ρ M m := by
    rw [bernoulliJointTruncWeight]
    refine div_nonneg ?_ hpos.le
    refine setIntegral_nonneg measurableSet_Ioo fun p hp ↦ ?_
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
    exact mul_nonneg (mul_nonneg (pow_nonneg hp.1.le _) (pow_nonneg h1p _)) (hρ_nonneg p hp)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- Under nonnegativity and integrability on `(0, 1)` with positive normalizing integral,
`bernoulliJointTruncMeasure ρ M` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliJointTruncMeasure {ρ : ℝ → ℝ} {M : ℕ}
    (hρ_nonneg : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ ρ p)
    (hint : ∀ m ∈ Finset.Icc 1 M,
      IntegrableOn (fun p ↦ p ^ m * (1 - p) ^ (M - m) * ρ p) (Ioo 0 1))
    (hpos : 0 < ∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * ρ p) :
    IsProbabilityMeasure (bernoulliJointTruncMeasure ρ M) := by
  classical
  refine ⟨?_⟩
  have hmap_univ : bernoulliJointTruncMeasure ρ M Set.univ =
      (bernoulliJointTruncMeasure ρ M).map (fun a : Fin M → ℕ ↦ ∑ i, a i) Set.univ := by
    rw [Measure.map_apply (.of_discrete) MeasurableSet.univ, Set.preimage_univ]
  rw [hmap_univ]
  have hsupport : (bernoulliJointTruncMeasure ρ M).map (fun a : Fin M → ℕ ↦ ∑ i, a i) Set.univ =
      ∑ m ∈ Finset.Icc 1 M,
        (bernoulliJointTruncMeasure ρ M).map (fun a : Fin M → ℕ ↦ ∑ i, a i) {m} := by
    rw [← measure_biUnion_finset (fun m _ n _ hmn ↦ Set.disjoint_singleton.mpr hmn)
      (fun _ _ ↦ measurableSet_singleton _)]
    have hdiff : ((bernoulliJointTruncMeasure ρ M).map (fun a : Fin M → ℕ ↦ ∑ i, a i))
        (⋃ m ∈ Finset.Icc 1 M, ({m} : Set ℕ))ᶜ = 0 := by
      rw [Measure.map_apply (.of_discrete) (.of_discrete), bernoulliJointTruncMeasure,
        Measure.sum_apply _ (.of_discrete), tsum_eq_zero_iff]
      intro a
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (.of_discrete)]
      by_cases ha : (∀ i, a i ≤ 1) ∧ 0 < ∑ i, a i
      · have hle : ∑ i, a i ≤ M := by
          calc ∑ i : Fin M, a i ≤ ∑ _ : Fin M, 1 := Finset.sum_le_sum fun i _ ↦ ha.1 i
            _ = M := by simp
        have hmem : a ∉ (fun b : Fin M → ℕ ↦ ∑ i, b i) ⁻¹'
            (⋃ m ∈ Finset.Icc 1 M, ({m} : Set ℕ))ᶜ := by
          simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_Icc,
            Set.mem_singleton_iff, not_not]
          exact ⟨∑ i, a i, ⟨ha.2, hle⟩, rfl⟩
        rw [Set.indicator_of_notMem hmem, mul_zero]
      · rw [ite_eq_right ha, zero_mul]
    have huniv : (Set.univ : Set ℕ) =
        (⋃ m ∈ Finset.Icc 1 M, ({m} : Set ℕ)) ∪ (⋃ m ∈ Finset.Icc 1 M, ({m} : Set ℕ))ᶜ :=
      (Set.union_compl_self _).symm
    rw [huniv, measure_union disjoint_compl_right (.of_discrete), hdiff, add_zero]
  rw [hsupport]
  have hterms : ∑ m ∈ Finset.Icc 1 M,
      (bernoulliJointTruncMeasure ρ M).map (fun a : Fin M → ℕ ↦ ∑ i, a i) {m} =
      ∑ m ∈ Finset.Icc 1 M,
        ENNReal.ofReal ((M.choose m : ℝ) * bernoulliJointTruncWeight ρ M m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    exact map_sum_bernoulliJointTruncMeasure_singleton hm.1 hρ_nonneg hpos
  rw [hterms, ← ENNReal.ofReal_sum_of_nonneg]
  · have hsum_real :
        ∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) * bernoulliJointTruncWeight ρ M m = 1 := by
      have hdiv : ∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) * bernoulliJointTruncWeight ρ M m =
          (∑ m ∈ Finset.Icc 1 M,
            (M.choose m : ℝ) * ∫ p in Ioo (0 : ℝ) 1, p ^ m * (1 - p) ^ (M - m) * ρ p) /
            (∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * ρ p) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [bernoulliJointTruncWeight, mul_div_assoc]
      rw [hdiv, div_eq_one_iff_eq hpos.ne']
      have hpull : ∑ m ∈ Finset.Icc 1 M,
          (M.choose m : ℝ) * ∫ p in Ioo (0 : ℝ) 1, p ^ m * (1 - p) ^ (M - m) * ρ p =
          ∫ p in Ioo (0 : ℝ) 1,
            ∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) * (p ^ m * (1 - p) ^ (M - m) * ρ p) := by
        have h1 : ∀ m ∈ Finset.Icc 1 M,
            (M.choose m : ℝ) * ∫ p in Ioo (0 : ℝ) 1, p ^ m * (1 - p) ^ (M - m) * ρ p =
              ∫ p in Ioo (0 : ℝ) 1, (M.choose m : ℝ) * (p ^ m * (1 - p) ^ (M - m) * ρ p) :=
          fun m _ ↦ (integral_const_mul _ _).symm
        rw [Finset.sum_congr rfl h1]
        exact (integral_finsetSum _ fun m hm ↦ (hint m hm).const_mul _).symm
      rw [hpull]
      refine setIntegral_congr_fun measurableSet_Ioo fun p _ ↦ ?_
      have hfac : ∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) * (p ^ m * (1 - p) ^ (M - m) * ρ p) =
          (∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) * (p ^ m * (1 - p) ^ (M - m))) * ρ p := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfac, sum_Icc_choose_mul_pow]
    rw [hsum_real, ENNReal.ofReal_one]
  · intro m _
    rw [bernoulliJointTruncWeight]
    refine mul_nonneg (Nat.cast_nonneg _) (div_nonneg ?_ hpos.le)
    refine setIntegral_nonneg measurableSet_Ioo fun p hp ↦ ?_
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
    exact mul_nonneg (mul_nonneg (pow_nonneg hp.1.le _) (pow_nonneg h1p _)) (hρ_nonneg p hp)

/-- Unconditional probability-measure witness for `bernoulliJointTruncMeasure` under the
stable-Beta Lévy density `sbpLevyDensity α β θ` when `α < 1`, `0 < β + α`, `0 < θ`, and
`1 ≤ M`. -/
theorem isProbabilityMeasure_bernoulliJointTruncMeasure_sbp {α β θ : ℝ} {M : ℕ}
    (hα : α < 1) (hβα : 0 < β + α) (hθ : 0 < θ) (hM : 1 ≤ M) :
    IsProbabilityMeasure (bernoulliJointTruncMeasure (sbpLevyDensity α β θ) M) := by
  refine isProbabilityMeasure_bernoulliJointTruncMeasure
    (fun p _ ↦ sbpLevyDensity_nonneg hθ.le p)
    (fun m hm ↦ integrableOn_pow_mul_one_sub_pow_mul_sbpLevyDensity hα hβα
      (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2)
    ?_
  rw [integral_one_sub_one_sub_pow_mul_sbpLevyDensity_eq_sum_beta M hα hβα]
  refine mul_pos hθ (Finset.sum_pos (fun i hi ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩)
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
  rw [ProbabilityTheory.beta]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))

/-- **Corollary 3.8 (multivariate Hypergeometric conditioning of mixed zero-truncated
Bernoulli)**: conditioning `bernoulliJointTruncMeasure ρ M` on `{a | ∑ i, a i = m}` (for
`1 ≤ m ≤ M` with positive weight) yields
`multivariateHypergeometricMeasure (fun _ : Fin M ↦ 1) m`, which assigns uniform mass
`(M.choose m : ℝ≥0∞)⁻¹` to every binary vector summing to `m`. -/
theorem cond_bernoulliJointTruncMeasure_eq_multivariateHypergeometric {ρ : ℝ → ℝ} {M m : ℕ}
    (hm1 : 1 ≤ m) (hmM : m ≤ M)
    (hρ_nonneg : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ ρ p)
    (hpos_denom : 0 < ∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * ρ p)
    (hpos_wt : 0 < bernoulliJointTruncWeight ρ M m) :
    cond (bernoulliJointTruncMeasure ρ M) {a : Fin M → ℕ | ∑ i, a i = m} =
      multivariateHypergeometricMeasure (fun _ : Fin M ↦ 1) m := by
  classical
  have hmass : bernoulliJointTruncMeasure ρ M {a : Fin M → ℕ | ∑ i, a i = m} =
      ENNReal.ofReal ((M.choose m : ℝ) * bernoulliJointTruncWeight ρ M m) := by
    have hmap := map_sum_bernoulliJointTruncMeasure_singleton hm1 hρ_nonneg hpos_denom
    rwa [Measure.map_apply (.of_discrete) (measurableSet_singleton m)] at hmap
  have hchoose_pos : 0 < (M.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmM
  have htot_pos : 0 < (M.choose m : ℝ) * bernoulliJointTruncWeight ρ M m :=
    mul_pos hchoose_pos hpos_wt
  apply Measure.ext_of_singleton
  intro a
  rw [cond_apply (.of_discrete), hmass, multivariateHypergeometricMeasure_singleton]
  by_cases hsum : ∑ i, a i = m
  · rw [ite_eq_left hsum]
    have hinter : ({b : Fin M → ℕ | ∑ i, b i = m} ∩ {a}) = {a} := by
      ext b
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hsum, h⟩⟩
    rw [hinter, bernoulliJointTruncMeasure_singleton, multivariateHypergeometricWeight_def]
    by_cases hbin : ∀ i, a i ≤ 1
    · have hpos_sum : 0 < ∑ i, a i := by omega
      rw [ite_eq_left ⟨hbin, hpos_sum⟩, hsum, ← ENNReal.ofReal_inv_of_pos htot_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr htot_pos.le)]
      have hprod_one : (∏ i : Fin M, ((1 : ℕ).choose (a i) : ℝ≥0∞)) = 1 := by
        refine Finset.prod_eq_one fun i _ ↦ ?_
        have hle := hbin i
        interval_cases a i <;> simp
      have hsum_one : ∑ _ : Fin M, (1 : ℕ) = M := by simp
      rw [hprod_one, hsum_one, one_div]
      have hcalc : ((M.choose m : ℝ) * bernoulliJointTruncWeight ρ M m)⁻¹ *
          bernoulliJointTruncWeight ρ M m = (M.choose m : ℝ)⁻¹ := by
        field_simp [hchoose_pos.ne', hpos_wt.ne']
      rw [hcalc, ENNReal.ofReal_inv_of_pos hchoose_pos, ENNReal.ofReal_natCast]
    · rw [ite_eq_right (fun h ↦ hbin h.1), mul_zero]
      push Not at hbin
      obtain ⟨i, hi⟩ := hbin
      have hzero : (∏ j : Fin M, ((1 : ℕ).choose (a j) : ℝ≥0∞)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])
      rw [hzero, ENNReal.zero_div]
  · rw [ite_eq_right hsum]
    have hinter : ({b : Fin M → ℕ | ∑ i, b i = m} ∩ {a}) = ∅ := by
      ext b
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hb hba
      exact hsum (hba ▸ hb)
    rw [hinter, measure_empty, mul_zero]

/-- On every binary vector `a : Fin M → ℕ` summing to `m`, the singleton mass of
`multivariateHypergeometricMeasure (fun _ : Fin M ↦ 1) m` is `(M.choose m : ℝ≥0∞)⁻¹`. -/
theorem multivariateHypergeometricMeasure_ones_singleton {M m : ℕ} {a : Fin M → ℕ}
    (hbin : ∀ i, a i ≤ 1) (hsum : ∑ i, a i = m) :
    multivariateHypergeometricMeasure (fun _ : Fin M ↦ 1) m {a} = (M.choose m : ℝ≥0∞)⁻¹ := by
  rw [multivariateHypergeometricMeasure_singleton, ite_eq_left hsum,
    multivariateHypergeometricWeight_def, hsum]
  have hprod_one : (∏ i : Fin M, ((1 : ℕ).choose (a i) : ℝ≥0∞)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hle := hbin i
    interval_cases a i <;> simp
  have hsum_one : ∑ _ : Fin M, (1 : ℕ) = M := by simp
  rw [hprod_one, hsum_one, one_div]

end Papers.arxiv_2103_11407
