module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalambos D. Charalambous, Christos
   Kourtellaris, Themistoklis Charalambous, "On the Fragile Rates of Linear Feedback Coding
   Schemes of Gaussian Channels with Memory", arXiv:2106.08610 (v1),
   https://arxiv.org/abs/2106.08610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08610.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stationary Closed Forms and Butman Sign-Alternating Strategy Reductions

This module establishes the closed-form error-variance, transmit-power, and mutual-information
identities for Butman's linear feedback coding scheme on autoregressive Gaussian channels,
formalizes the reduction under Butman's sign-alternating gain condition and constant-step-power
allocation, constructs the explicit constant-step-power gain sequence `butmanB2Gains`, and proves
both sufficiency and converse uniqueness of the `(B2)` rate together with algebraic
counterexamples for compiled-source formula discrepancies under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_08610.one_div_mseRec_succ_eq`, `mseRec_zero_le`, `mseRec_succ_le`,
  `mseRec_le`, `stepPowerRec_nonneg`, `butmanMutualInfoFormula_eq_half_log_div_mseRec`: reciprocal
  update, monotonicity, and telescoping identity $I_n = \frac{1}{2}\log(K_\Theta / \Sigma_{n-1})$.
* `Papers.arxiv_2106_08610.sub_mul_sq_mul_mseRec_eq`, `butmanMutualInfoFormula_eq_stepPowerRec`:
  division-by-$g_t$ identities expressing mutual information via step powers $\kappa_k$.
* `Papers.arxiv_2106_08610.mseRec_stationary_eq`, `stepPowerRec_succ_stationary_eq`,
  `stepPowerRec_zero_eq`, `butmanMutualInfoFormula_stationary_eq`,
  `butmanMutualInfoFormula_stationary_eq_chi_sq`: stationary-$K_W$ closed forms and repaired
  gain-ratio identities, paired with `counterexample_inn_b_14a`, `counterexample_inn_b_15`, and
  `counterexample_inn_b_16_17`.
* `Papers.arxiv_2106_08610.butmanMse_zero_eq`, `butmanMse_eq_closedForm`,
  `IsButmanSignStrategy.sub_sq_eq`, `IsButmanSignStrategy.sum_sub_sq_eq`,
  `IsButmanSignStrategy.butmanMse_eq`, `butmanChi_zero_sq_eq`,
  `IsButmanSignStrategy.chi_succ_sq_eq`, `butmanMutualInfoFormula_const_eq`,
  `IsButmanSignStrategy.butmanMutualInfoFormula_eq`, `counterexample_ihara_8_chi2_unsquared`:
  closed-form reductions under Butman's sign-alternating strategy.
* `Papers.arxiv_2106_08610.butmanB2Gains`, `butmanB2Gains_sub_sq_eq`,
  `butmanStepPower_butmanB2Gains`, `isButmanSignStrategy_butmanB2Gains`,
  `abs_div_butmanB2Gains_eq_butmanB2Chi`, `butmanMutualInfoFormula_butmanB2Gains`,
  `IsButmanSignStrategy.rate_eq_butmanB2Rate_of_const_stepPower`,
  `not_isButmanSignStrategy_of_c_eq_zero_of_stepPower_pos`: explicit `(B2)` gain sequence,
  converse rate uniqueness, and non-degeneracy characterization at $c = 0$.

## Source correspondence

* `arXiv:2106.08610v1`, Section I-C (Observation 1.1, Facts 1--5, `\label{butman_cs_1}`--
  `\label{ihara_8_aa}`, Assumptions `\label{ass:a1}`) and Section II (Theorem
  `\ref{thm_batman_gen}` part (b) `\label{inn_b_11}`--`\label{inn_b_17}` and Proposition
  `\ref{prop_but}`).

## Formalization Notes

See `README.md#formalization-notes` for compiled-source discrepancies in `\label{ihara_8}`, and
`\label{inn_b_14a}`--`\label{inn_b_17}`, verified by the algebraic
counterexamples below.
-/

public section

namespace Papers.arxiv_2106_08610

open Finset

/-! ### Telescoping, Monotonicity, and Stationary Closed-Form Identities -/

private theorem mseRec_zero_div_eq {KΘ KV₁ : ℝ} (KW c g : ℕ → ℝ) (hKΘ : 0 < KΘ)
    (hKV₁ : 0 < KV₁) :
    KΘ / mseRec KΘ KV₁ KW c g 0 = (g 0 ^ 2 * KΘ + KV₁) / KV₁ := by
  rw [mseRec_zero]
  have hKΘ_ne : KΘ ≠ 0 := hKΘ.ne'
  have hKV₁_ne : KV₁ ≠ 0 := hKV₁.ne'
  field_simp

private theorem mseRec_div_succ_eq {KΘ KV₁ : ℝ} {KW c g : ℕ → ℝ} (hKΘ : 0 < KΘ)
    (hKV₁ : 0 < KV₁) (hKW : ∀ k, 0 < KW (k + 1)) (k : ℕ) :
    mseRec KΘ KV₁ KW c g k / mseRec KΘ KV₁ KW c g (k + 1) =
      ((g (k + 1) - c (k + 1) * g k) ^ 2 * mseRec KΘ KV₁ KW c g k + KW (k + 1)) /
        KW (k + 1) := by
  rw [mseRec_succ]
  have hprev : mseRec KΘ KV₁ KW c g k ≠ 0 := (mseRec_pos hKΘ hKV₁ hKW k).ne'
  have hkw : KW (k + 1) ≠ 0 := (hKW k).ne'
  field_simp

/-- Reciprocal error-variance step identity
$\frac{1}{\Sigma_{k+1}} = \frac{1}{\Sigma_k} + \frac{(g_{k+1} - c_{k+1} g_k)^2}{K_{W_{k+1}}}$. -/
theorem one_div_mseRec_succ_eq {KΘ KV₁ : ℝ} {KW c g : ℕ → ℝ} (hKΘ : 0 < KΘ)
    (hKV₁ : 0 < KV₁) (hKW : ∀ k, 0 < KW (k + 1)) (k : ℕ) :
    1 / mseRec KΘ KV₁ KW c g (k + 1) =
      1 / mseRec KΘ KV₁ KW c g k + (g (k + 1) - c (k + 1) * g k) ^ 2 / KW (k + 1) := by
  rw [mseRec_succ]
  have hprev : mseRec KΘ KV₁ KW c g k ≠ 0 := (mseRec_pos hKΘ hKV₁ hKW k).ne'
  have hkw : KW (k + 1) ≠ 0 := (hKW k).ne'
  field_simp; ring

/-- Initial estimation error variance is bounded above by the prior message variance $K_\Theta$.
-/
theorem mseRec_zero_le {KΘ KV₁ : ℝ} (KW c g : ℕ → ℝ) (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁) :
    mseRec KΘ KV₁ KW c g 0 ≤ KΘ := by
  rw [mseRec_zero, div_le_iff₀ (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hKΘ.le) hKV₁)]
  nlinarith [mul_nonneg (sq_nonneg (g 0)) (sq_nonneg KΘ)]

/-- Estimation error variance `mseRec` is nonincreasing in the time index $k$. -/
theorem mseRec_succ_le {KΘ KV₁ : ℝ} {KW c g : ℕ → ℝ} (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁)
    (hKW : ∀ k, 0 < KW (k + 1)) (k : ℕ) :
    mseRec KΘ KV₁ KW c g (k + 1) ≤ mseRec KΘ KV₁ KW c g k := by
  have hp : 0 < mseRec KΘ KV₁ KW c g k := mseRec_pos hKΘ hKV₁ hKW k
  rw [mseRec_succ,
    div_le_iff₀ (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hp.le) (hKW k))]
  nlinarith [mul_nonneg (sq_nonneg (g (k + 1) - c (k + 1) * g k))
    (sq_nonneg (mseRec KΘ KV₁ KW c g k))]

/-- Every step of `mseRec` is bounded above by the prior message variance $K_\Theta$. -/
theorem mseRec_le {KΘ KV₁ : ℝ} {KW c g : ℕ → ℝ} (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁)
    (hKW : ∀ k, 0 < KW (k + 1)) (k : ℕ) :
    mseRec KΘ KV₁ KW c g k ≤ KΘ := by
  induction k with
  | zero => exact mseRec_zero_le KW c g hKΘ hKV₁
  | succ k ih => exact (mseRec_succ_le hKΘ hKV₁ hKW k).trans ih

/-- Per-step transmit power `stepPowerRec` is nonnegative under positive channel variances. -/
theorem stepPowerRec_nonneg {KΘ KV₁ : ℝ} {KW c g : ℕ → ℝ} (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁)
    (hKW : ∀ k, 0 < KW (k + 1)) (k : ℕ) :
    0 ≤ stepPowerRec KΘ KV₁ KW c g k := by
  cases k with
  | zero => rw [stepPowerRec_zero]; exact mul_nonneg (sq_nonneg _) hKΘ.le
  | succ k =>
    rw [stepPowerRec_succ]; exact mul_nonneg (sq_nonneg _) (mseRec_nonneg hKΘ hKV₁ hKW k)

/-- Telescoping identity expressing $(n+1)$-step mutual information directly in terms of the
ratio $K_\Theta / \Sigma_n$ for arbitrary positive time-varying innovation variances. -/
theorem butmanMutualInfoFormula_eq_half_log_div_mseRec {KΘ KV₁ : ℝ} {KW c g : ℕ → ℝ}
    (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁) (hKW : ∀ k, 0 < KW (k + 1)) (n : ℕ) :
    butmanMutualInfoFormula KΘ KV₁ KW c g (n + 1) =
      2⁻¹ * Real.log (KΘ / mseRec KΘ KV₁ KW c g n) := by
  induction n with
  | zero =>
    rw [butmanMutualInfoFormula_succ, sum_range_zero, mul_zero, add_zero,
      mseRec_zero_div_eq KW c g hKΘ hKV₁]
  | succ n ih =>
    rw [butmanMutualInfoFormula_succ] at ih ⊢
    rw [sum_range_succ, mul_add, ← add_assoc, ih, ← mseRec_div_succ_eq hKΘ hKV₁ hKW n, ← mul_add]
    have h1 : 0 < KΘ / mseRec KΘ KV₁ KW c g n := div_pos hKΘ (mseRec_pos hKΘ hKV₁ hKW n)
    have h2 : 0 < mseRec KΘ KV₁ KW c g n / mseRec KΘ KV₁ KW c g (n + 1) :=
      div_pos (mseRec_pos hKΘ hKV₁ hKW n) (mseRec_pos hKΘ hKV₁ hKW (n + 1))
    rw [← Real.log_mul h1.ne' h2.ne']
    congr 2
    have hne : mseRec KΘ KV₁ KW c g n ≠ 0 := (mseRec_pos hKΘ hKV₁ hKW n).ne'
    field_simp

/-- Division-by-$g_{k+1}$ algebraic identity rewriting the innovation signal-to-noise numerator
in terms of the step power $\kappa_{k+1}$ whenever $g_{k+1} \ne 0$. -/
theorem sub_mul_sq_mul_mseRec_eq (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {k : ℕ}
    (hg : g (k + 1) ≠ 0) :
    (g (k + 1) - c (k + 1) * g k) ^ 2 * mseRec KΘ KV₁ KW c g k =
      (1 - c (k + 1) * (g k / g (k + 1))) ^ 2 * stepPowerRec KΘ KV₁ KW c g (k + 1) := by
  rw [stepPowerRec_succ]; field_simp

/-- Mutual information formula in terms of per-step powers $\kappa_k$ when $g_{k+1} \ne 0$ for
all $k < n$. -/
theorem butmanMutualInfoFormula_eq_stepPowerRec (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {n : ℕ}
    (hg : ∀ k < n, g (k + 1) ≠ 0) :
    butmanMutualInfoFormula KΘ KV₁ KW c g (n + 1) =
      2⁻¹ * Real.log ((stepPowerRec KΘ KV₁ KW c g 0 + KV₁) / KV₁) +
        2⁻¹ * ∑ k ∈ range n,
          Real.log (((1 - c (k + 1) * (g k / g (k + 1))) ^ 2 *
            stepPowerRec KΘ KV₁ KW c g (k + 1) + KW (k + 1)) / KW (k + 1)) := by
  rw [butmanMutualInfoFormula_succ, stepPowerRec_zero]
  congr 2
  refine sum_congr rfl fun k hk ↦ ?_
  rw [sub_mul_sq_mul_mseRec_eq KΘ KV₁ KW c g (hg k (mem_range.mp hk))]

/-- Closed-form expression for `mseRec` when the innovation variances are stationary
($K_{W_{k+1}} = K_{W_0} > 0$). -/
theorem mseRec_stationary_eq {KΘ KV₁ KW₀ : ℝ} {KW c g : ℕ → ℝ}
    (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁) (hKW₀ : 0 < KW₀)
    (hKW : ∀ k, KW (k + 1) = KW₀) (k : ℕ) :
    mseRec KΘ KV₁ KW c g k =
      (KW₀ * KΘ * KV₁) /
        (g 0 ^ 2 * KW₀ * KΘ +
          (∑ j ∈ range k, (g (j + 1) - c (j + 1) * g j) ^ 2 * KΘ * KV₁) +
          KW₀ * KV₁) := by
  have hKW_pos : ∀ j, 0 < KW (j + 1) := fun j ↦ (hKW j).symm ▸ hKW₀
  have hDenPos : ∀ m, 0 < g 0 ^ 2 * KW₀ * KΘ +
      (∑ j ∈ range m, (g (j + 1) - c (j + 1) * g j) ^ 2 * KΘ * KV₁) + KW₀ * KV₁ := fun m ↦ by
    have hsum : 0 ≤ ∑ j ∈ range m, (g (j + 1) - c (j + 1) * g j) ^ 2 * KΘ * KV₁ :=
      sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) hKΘ.le) hKV₁.le
    linarith [mul_nonneg (mul_nonneg (sq_nonneg (g 0)) hKW₀.le) hKΘ.le, mul_pos hKW₀ hKV₁]
  induction k with
  | zero =>
    rw [mseRec_zero, sum_range_zero, add_zero]
    have := hKW₀.ne'; have : g 0 ^ 2 * KΘ + KV₁ ≠ 0 := by positivity
    have : g 0 ^ 2 * KW₀ * KΘ + KW₀ * KV₁ ≠ 0 := by positivity
    field_simp
  | succ k ih =>
    have hrec := one_div_mseRec_succ_eq (c := c) (g := g) hKΘ hKV₁ hKW_pos k
    rw [hKW k, ih] at hrec
    have := (mul_pos (mul_pos hKW₀ hKΘ) hKV₁).ne'; have := (hDenPos k).ne'; have := hKW₀.ne'
    have hinv : 1 / mseRec KΘ KV₁ KW c g (k + 1) =
        (g 0 ^ 2 * KW₀ * KΘ +
          (∑ j ∈ range (k + 1), (g (j + 1) - c (j + 1) * g j) ^ 2 * KΘ * KV₁) +
          KW₀ * KV₁) / (KW₀ * KΘ * KV₁) := by
      rw [hrec, sum_range_succ]; field_simp; ring
    have hflip := congr_arg (1 / ·) hinv
    rwa [one_div_one_div, one_div_div] at hflip

/-- Closed-form expression for `stepPowerRec` at positive step $k + 1$ when
$K_{W_{j+1}} = K_{W_0}$. -/
theorem stepPowerRec_succ_stationary_eq {KΘ KV₁ KW₀ : ℝ} {KW c g : ℕ → ℝ}
    (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁) (hKW₀ : 0 < KW₀)
    (hKW : ∀ k, KW (k + 1) = KW₀) (k : ℕ) :
    stepPowerRec KΘ KV₁ KW c g (k + 1) =
      (g (k + 1) ^ 2 * KW₀ * KΘ * KV₁) /
        (g 0 ^ 2 * KW₀ * KΘ +
          (∑ j ∈ range k, (g (j + 1) - c (j + 1) * g j) ^ 2 * KΘ * KV₁) +
          KW₀ * KV₁) := by
  rw [stepPowerRec_succ, mseRec_stationary_eq hKΘ hKV₁ hKW₀ hKW k, ← mul_div_assoc]; ring_nf

/-- Initial transmit power equals $g_0^2 K_\Theta$ regardless of $K_{V_1}$. -/
theorem stepPowerRec_zero_eq (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) :
    stepPowerRec KΘ KV₁ KW c g 0 = g 0 ^ 2 * KΘ :=
  stepPowerRec_zero KΘ KV₁ KW c g

/-- Counterexample showing that at $K_\Theta = 1$, $K_{V_1} = 1$, $g_0 = 1$, the initial transmit
power `stepPowerRec` equals $1$ rather than
$\frac{g_0^2 K_\Theta K_{V_1}}{g_0^2 K_\Theta + K_{V_1}} = \frac{1}{2}$. -/
theorem counterexample_inn_b_14a :
    let KW : ℕ → ℝ := fun _ ↦ 1
    let c : ℕ → ℝ := fun _ ↦ 0
    let g : ℕ → ℝ := fun _ ↦ 1
    stepPowerRec 1 1 KW c g 0 = 1 ∧
      (g 0 ^ 2 * 1 * 1) / (g 0 ^ 2 * 1 + 1) = (1 / 2 : ℝ) ∧
      stepPowerRec 1 1 KW c g 0 ≠ (g 0 ^ 2 * 1 * 1) / (g 0 ^ 2 * 1 + 1) := by
  dsimp only; rw [stepPowerRec_zero]; norm_num

/-- Repaired stationary-$K_W$ mutual information expression in terms of $\kappa_{k+1} / K_{W_0}$
when $g_{k+1} \ne 0$ for all $k < n$. -/
theorem butmanMutualInfoFormula_stationary_eq {KW₀ : ℝ} (KΘ KV₁ : ℝ) {KW c g : ℕ → ℝ} {n : ℕ}
    (hKW₀ : 0 < KW₀) (hKW : ∀ k, KW (k + 1) = KW₀) (hg : ∀ k < n, g (k + 1) ≠ 0) :
    butmanMutualInfoFormula KΘ KV₁ KW c g (n + 1) =
      2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) +
        2⁻¹ * ∑ k ∈ range n,
          Real.log ((1 - c (k + 1) * (g k / g (k + 1))) ^ 2 *
            (stepPowerRec KΘ KV₁ KW c g (k + 1) / KW₀) + 1) := by
  rw [butmanMutualInfoFormula_eq_stepPowerRec KΘ KV₁ KW c g hg, stepPowerRec_zero]
  congr 2
  refine sum_congr rfl fun k _ ↦ ?_
  rw [hKW k]; congr 1; have := hKW₀.ne'; field_simp

/-- Repaired stationary-$K_W$ gain-ratio recursion and mutual information formula in terms of
squared signed ratios $\chi_k^2 = (g_{k+1} / g_k)^2$. -/
theorem butmanMutualInfoFormula_stationary_eq_chi_sq {KΘ KV₁ KW₀ : ℝ} {KW c g : ℕ → ℝ} {n : ℕ}
    (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁) (hKW₀ : 0 < KW₀) (hKW : ∀ k, KW (k + 1) = KW₀)
    (hg : ∀ k ≤ n + 1, g k ≠ 0) :
    let χ : ℕ → ℝ := fun k ↦ g (k + 1) / g k
    (∀ k, 1 ≤ k → k ≤ n →
      (χ k) ^ 2 =
        (1 + (1 - c k / χ (k - 1)) ^ 2 * (stepPowerRec KΘ KV₁ KW c g k / KW₀)) *
          (stepPowerRec KΘ KV₁ KW c g (k + 1) / stepPowerRec KΘ KV₁ KW c g k)) ∧
      butmanMutualInfoFormula KΘ KV₁ KW c g (n + 1) =
        2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) +
          2⁻¹ * ∑ k ∈ range n,
            Real.log ((χ (k + 1)) ^ 2 *
              (stepPowerRec KΘ KV₁ KW c g (k + 1) / stepPowerRec KΘ KV₁ KW c g (k + 2))) := by
  intro χ
  have hKW_pos : ∀ j, 0 < KW (j + 1) := fun j ↦ (hKW j).symm ▸ hKW₀
  have hRec : ∀ m < n,
      (χ (m + 1)) ^ 2 =
        (1 + (1 - c (m + 1) / χ m) ^ 2 * (stepPowerRec KΘ KV₁ KW c g (m + 1) / KW₀)) *
          (stepPowerRec KΘ KV₁ KW c g (m + 2) / stepPowerRec KΘ KV₁ KW c g (m + 1)) := by
    intro m hmn
    have hgm : g m ≠ 0 := hg m (by omega)
    have hgm1 : g (m + 1) ≠ 0 := hg (m + 1) (by omega)
    have hdiv : 1 / χ m = g m / g (m + 1) := by dsimp [χ]; field_simp
    have hsub : (1 - c (m + 1) / χ m) ^ 2 * stepPowerRec KΘ KV₁ KW c g (m + 1) =
        (g (m + 1) - c (m + 1) * g m) ^ 2 * mseRec KΘ KV₁ KW c g m := by
      rw [div_eq_mul_one_div, hdiv, ← sub_mul_sq_mul_mseRec_eq KΘ KV₁ KW c g hgm1]
    have hm_pos : 0 < mseRec KΘ KV₁ KW c g m := mseRec_pos hKΘ hKV₁ hKW_pos m
    have hm1_pos : 0 < mseRec KΘ KV₁ KW c g (m + 1) := mseRec_pos hKΘ hKV₁ hKW_pos (m + 1)
    have hfactor : 1 + (1 - c (m + 1) / χ m) ^ 2 * (stepPowerRec KΘ KV₁ KW c g (m + 1) / KW₀) =
        mseRec KΘ KV₁ KW c g m / mseRec KΘ KV₁ KW c g (m + 1) := by
      rw [mseRec_div_succ_eq hKΘ hKV₁ hKW_pos m, hKW m, ← mul_div_assoc, hsub]
      have := hKW₀.ne'; field_simp; ring
    rw [hfactor, stepPowerRec_succ, stepPowerRec_succ]; dsimp [χ]
    have := hm_pos.ne'; have := hm1_pos.ne'; field_simp
  refine ⟨fun k hk1 hkn ↦ ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    simpa using hRec m hkn
  · rw [butmanMutualInfoFormula_stationary_eq KΘ KV₁ hKW₀ hKW fun k _ ↦ hg (k + 1) (by omega)]
    congr 2
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := mem_range.mp hk
    have hgm : g k ≠ 0 := hg k (by omega)
    have hgm1 : g (k + 1) ≠ 0 := hg (k + 1) (by omega)
    have hgm2 : g (k + 2) ≠ 0 := hg (k + 2) (by omega)
    have hdiv : g k / g (k + 1) = 1 / χ k := by dsimp [χ]; field_simp
    have hstep1 : stepPowerRec KΘ KV₁ KW c g (k + 1) ≠ 0 := by
      rw [stepPowerRec_succ]
      exact mul_ne_zero (pow_ne_zero 2 hgm1) (mseRec_pos hKΘ hKV₁ hKW_pos k).ne'
    have hstep2 : stepPowerRec KΘ KV₁ KW c g (k + 2) ≠ 0 := by
      rw [stepPowerRec_succ]
      exact mul_ne_zero (pow_ne_zero 2 hgm2) (mseRec_pos hKΘ hKV₁ hKW_pos (k + 1)).ne'
    congr 1
    rw [hdiv, ← div_eq_mul_one_div, add_comm]
    calc
      1 + (1 - c (k + 1) / χ k) ^ 2 * (stepPowerRec KΘ KV₁ KW c g (k + 1) / KW₀) =
          ((1 + (1 - c (k + 1) / χ k) ^ 2 * (stepPowerRec KΘ KV₁ KW c g (k + 1) / KW₀)) *
            (stepPowerRec KΘ KV₁ KW c g (k + 2) / stepPowerRec KΘ KV₁ KW c g (k + 1))) *
            (stepPowerRec KΘ KV₁ KW c g (k + 1) / stepPowerRec KΘ KV₁ KW c g (k + 2)) := by
        field_simp
      _ = (χ (k + 1)) ^ 2 *
          (stepPowerRec KΘ KV₁ KW c g (k + 1) / stepPowerRec KΘ KV₁ KW c g (k + 2)) := by
        rw [← hRec k hkn]

/-- Counterexample at $K_\Theta = 2$, $K_{V_1} = 1$, $K_{W_0} = 1$, $c_k = 1/2$, $g_k = (-2)^k$,
$n = 1$ refuting the extra $K_\Theta K_{V_1}$ denominator factor in stationary mutual
information. -/
theorem counterexample_inn_b_15 :
    let KΘ : ℝ := 2
    let KV₁ : ℝ := 1
    let KW₀ : ℝ := 1
    let KW : ℕ → ℝ := fun _ ↦ 1
    let c : ℕ → ℝ := fun _ ↦ 1 / 2
    let g : ℕ → ℝ := fun k ↦ (-2 : ℝ) ^ k
    butmanMutualInfoFormula KΘ KV₁ KW c g 2 ≠
      2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) +
        2⁻¹ * ∑ k ∈ range 1,
          Real.log ((1 - c (k + 1) * (g k / g (k + 1))) ^ 2 *
            (stepPowerRec KΘ KV₁ KW c g (k + 1) / (KW₀ * KΘ * KV₁)) + 1) := by
  dsimp only
  rw [butmanMutualInfoFormula_succ, sum_range_one, sum_range_one, stepPowerRec_succ, mseRec_zero]
  intro h; norm_num at h
  have hlog : Real.log (31 / 6 : ℝ) = Real.log (37 / 12 : ℝ) := by linarith
  exact absurd hlog (Real.log_lt_log (by norm_num) (by norm_num : (37 / 12 : ℝ) < 31 / 6)).ne'

/-- Counterexample at $K_\Theta = 2$, $K_{V_1} = 1$, $K_{W_0} = 1$, $c_k = 1/2$, $g_k = (-2)^k$
showing that the unsquared gain ratio $\chi_1 = g_2 / g_1 = -2 < 0$ violates both the unsquared
gain-ratio recursion and the unsquared logarithm formula. -/
theorem counterexample_inn_b_16_17 :
    let KΘ : ℝ := 2
    let KV₁ : ℝ := 1
    let KW₀ : ℝ := 1
    let KW : ℕ → ℝ := fun _ ↦ 1
    let c : ℕ → ℝ := fun _ ↦ 1 / 2
    let g : ℕ → ℝ := fun k ↦ (-2 : ℝ) ^ k
    let χ : ℕ → ℝ := fun k ↦ g (k + 1) / g k
    χ 1 < 0 ∧
      χ 1 ≠ (1 + (1 - c 1 / χ 0) ^ 2 * (stepPowerRec KΘ KV₁ KW c g 1 / (KW₀ * KΘ * KV₁))) *
        (stepPowerRec KΘ KV₁ KW c g 2 / stepPowerRec KΘ KV₁ KW c g 1) ∧
      χ 1 ≠ (1 + (1 - c 1 / χ 0) ^ 2 * (stepPowerRec KΘ KV₁ KW c g 1 / KW₀)) *
        (stepPowerRec KΘ KV₁ KW c g 2 / stepPowerRec KΘ KV₁ KW c g 1) ∧
      χ 1 * (stepPowerRec KΘ KV₁ KW c g 1 / stepPowerRec KΘ KV₁ KW c g 2) < 0 ∧
      butmanMutualInfoFormula KΘ KV₁ KW c g 2 ≠
        2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) +
          2⁻¹ * ∑ k ∈ range 1,
            Real.log (χ (k + 1) *
              (stepPowerRec KΘ KV₁ KW c g (k + 1) / stepPowerRec KΘ KV₁ KW c g (k + 2))) := by
  dsimp only
  rw [butmanMutualInfoFormula_succ, sum_range_one, sum_range_one]
  simp only [stepPowerRec_succ, mseRec_succ, mseRec_zero]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun h ↦ ?_⟩
  norm_num at h
  exact absurd h (Real.log_lt_log (by norm_num) (by norm_num : (31 / 12 : ℝ) < 31 / 6)).ne'

/-! ### Butman's Sign Strategy, Constant-Step-Power Gains, and Reductions -/

/-- Closed-form initial estimation error variance $\Sigma_0 = K_W / (g_0^2 + K_W)$ for unit
message variance $K_\Theta = 1$. -/
theorem butmanMse_zero_eq (KW c : ℝ) (g : ℕ → ℝ) :
    butmanMse KW c g 0 = KW / (g 0 ^ 2 + KW) := by
  rw [butmanMse_apply, mseRec_zero, one_mul, mul_one]

/-- Closed-form expression for `butmanMse` for $K_W > 0$ and unit message variance
$K_\Theta = 1$. -/
theorem butmanMse_eq_closedForm {KW : ℝ} (c : ℝ) (g : ℕ → ℝ) (hKW : 0 < KW) (k : ℕ) :
    butmanMse KW c g k =
      KW / (g 0 ^ 2 + (∑ j ∈ range k, (g (j + 1) - c * g j) ^ 2) + KW) := by
  rw [butmanMse_apply, mseRec_stationary_eq zero_lt_one hKW hKW (fun _ ↦ rfl) k]
  have hmul : ∑ j ∈ range k, (g (j + 1) - c * g j) ^ 2 * 1 * KW =
      KW * ∑ j ∈ range k, (g (j + 1) - c * g j) ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  rw [hmul]
  have hfac : g 0 ^ 2 * KW * 1 + KW * (∑ j ∈ range k, (g (j + 1) - c * g j) ^ 2) + KW * KW =
      KW * (g 0 ^ 2 + (∑ j ∈ range k, (g (j + 1) - c * g j) ^ 2) + KW) := by ring
  rw [hfac, show KW * 1 * KW = KW * KW by ring, mul_div_mul_left _ _ hKW.ne']

private theorem sub_sq_eq_of_sign_eq_neg {c x y : ℝ} (h : Real.sign y = -Real.sign (c * x)) :
    (y - c * x) ^ 2 = y ^ 2 * (1 + |c| * |x / y|) ^ 2 := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.sign_of_neg hy] at h
    have hcx : 0 < c * x := by
      rcases lt_trichotomy (c * x) 0 with hlt | heq | hgt
      · rw [Real.sign_of_neg hlt] at h; norm_num at h
      · rw [heq, Real.sign_zero] at h; norm_num at h
      · exact hgt
    have habs_cx : |c| * |x| = c * x := by rw [← abs_mul, abs_of_pos hcx]
    rw [abs_div, abs_of_neg hy]
    have hlin : -y * (1 + |c| * (|x| / -y)) = -(y - c * x) := by
      have := hy.ne; field_simp; linarith [habs_cx]
    calc
      (y - c * x) ^ 2 = (-(y - c * x)) ^ 2 := by ring
      _ = (-y * (1 + |c| * (|x| / -y))) ^ 2 := by rw [hlin]
      _ = y ^ 2 * (1 + |c| * (|x| / -y)) ^ 2 := by ring
  · rw [Real.sign_zero, eq_comm, neg_eq_zero, Real.sign_eq_zero_iff] at h; simp [h]
  · rw [Real.sign_of_pos hy] at h
    have hcx : c * x < 0 := by
      rcases lt_trichotomy (c * x) 0 with hlt | heq | hgt
      · exact hlt
      · rw [heq, Real.sign_zero] at h; norm_num at h
      · rw [Real.sign_of_pos hgt] at h; norm_num at h
    have habs_cx : |c| * |x| = -(c * x) := by rw [← abs_mul, abs_of_neg hcx]
    rw [abs_div, abs_of_pos hy]
    have hlin : y * (1 + |c| * (|x| / y)) = y - c * x := by
      have := hy.ne'; field_simp; linarith [habs_cx]
    calc
      (y - c * x) ^ 2 = (y * (1 + |c| * (|x| / y))) ^ 2 := by rw [hlin]
      _ = y ^ 2 * (1 + |c| * (|x| / y)) ^ 2 := by ring

/-- Under Butman's sign-alternating condition $\mathrm{sgn}(g_{k+1}) = -\mathrm{sgn}(c\,g_k)$,
$(g_{k+1} - c\,g_k)^2 = g_{k+1}^2 (1 + |c|\,|g_k / g_{k+1}|)^2$ holds unconditionally for all
$k + 1 < n$. -/
theorem IsButmanSignStrategy.sub_sq_eq {c : ℝ} {n : ℕ} {g : ℕ → ℝ}
    (h : IsButmanSignStrategy c n g) {k : ℕ} (hk : k + 1 < n) :
    (g (k + 1) - c * g k) ^ 2 = g (k + 1) ^ 2 * (1 + |c| * |g k / g (k + 1)|) ^ 2 :=
  sub_sq_eq_of_sign_eq_neg ((isButmanSignStrategy_iff c n g).mp h k hk)

/-- Summed version of Butman's sign-alternating identity over $\{0, \dots, k - 1\}$ for
$k < n$. -/
theorem IsButmanSignStrategy.sum_sub_sq_eq {c : ℝ} {n : ℕ} {g : ℕ → ℝ}
    (h : IsButmanSignStrategy c n g) {k : ℕ} (hk : k < n) :
    ∑ j ∈ range k, (g (j + 1) - c * g j) ^ 2 =
      ∑ j ∈ range k, g (j + 1) ^ 2 * (1 + |c| * |g j / g (j + 1)|) ^ 2 :=
  sum_congr rfl fun j hj ↦ h.sub_sq_eq (by have := mem_range.mp hj; omega)

/-- Closed-form `butmanMse` under Butman's sign-alternating gain condition. -/
theorem IsButmanSignStrategy.butmanMse_eq {KW c : ℝ} {n : ℕ} {g : ℕ → ℝ}
    (h : IsButmanSignStrategy c n g) (hKW : 0 < KW) {k : ℕ} (hk : k < n) :
    butmanMse KW c g k =
      KW / (g 0 ^ 2 +
        (∑ j ∈ range k, g (j + 1) ^ 2 * (1 + |c| * |g j / g (j + 1)|) ^ 2) + KW) := by
  rw [butmanMse_eq_closedForm c g hKW k, h.sum_sub_sq_eq hk]

/-- Repaired initial squared gain-ratio identity $|g_1 / g_0|^2 = (1 + \kappa_0 / K_W)
(\kappa_1 / \kappa_0)$ for $K_W > 0$ and $g_0 \ne 0$. -/
theorem butmanChi_zero_sq_eq {KW : ℝ} (c : ℝ) {g : ℕ → ℝ} (hKW : 0 < KW) (hg0 : g 0 ≠ 0) :
    |g 1 / g 0| ^ 2 =
      (1 + butmanStepPower KW c g 0 / KW) *
        (butmanStepPower KW c g 1 / butmanStepPower KW c g 0) := by
  rw [sq_abs, butmanStepPower_apply, butmanStepPower_apply, stepPowerRec_zero, stepPowerRec_succ,
    mseRec_zero]
  have := hKW.ne'
  have : g 0 ^ 2 * 1 + KW ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) zero_le_one) hKW).ne'
  field_simp; ring

/-- Higher-step squared gain-ratio recursion under Butman's sign-alternating condition and
nonzero gains. -/
theorem IsButmanSignStrategy.chi_succ_sq_eq {KW c : ℝ} {n : ℕ} {g : ℕ → ℝ}
    (h : IsButmanSignStrategy c n g) (hKW : 0 < KW) (hg : ∀ j < n, g j ≠ 0)
    {k : ℕ} (hk : k + 1 < n) :
    let χ : ℕ → ℝ := fun j ↦ |g (j + 1) / g j|
    (χ (k + 1)) ^ 2 =
      (1 + (1 + |c| / χ k) ^ 2 * (butmanStepPower KW c g (k + 1) / KW)) *
        (butmanStepPower KW c g (k + 2) / butmanStepPower KW c g (k + 1)) := by
  intro χ
  have hgk : g k ≠ 0 := hg k (by omega)
  have hgk1 : g (k + 1) ≠ 0 := hg (k + 1) hk
  have hKW_pos : ∀ j, 0 < (fun _ : ℕ ↦ KW) (j + 1) := fun _ ↦ hKW
  have hm_pos : 0 < mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k :=
    mseRec_pos zero_lt_one hKW hKW_pos k
  have hm1_pos : 0 < mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (k + 1) :=
    mseRec_pos zero_lt_one hKW hKW_pos (k + 1)
  have hdiv : 1 / χ k = |g k / g (k + 1)| := by
    dsimp [χ]; rw [abs_div, abs_div]
    have := abs_ne_zero.mpr hgk; have := abs_ne_zero.mpr hgk1; field_simp
  have hsub : (1 + |c| / χ k) ^ 2 * butmanStepPower KW c g (k + 1) =
      (g (k + 1) - c * g k) ^ 2 * mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k := by
    rw [div_eq_mul_one_div, hdiv, butmanStepPower_apply, stepPowerRec_succ, h.sub_sq_eq hk]; ring
  have hfac : 1 + (1 + |c| / χ k) ^ 2 * (butmanStepPower KW c g (k + 1) / KW) =
      mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k /
        mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (k + 1) := by
    rw [mseRec_div_succ_eq zero_lt_one hKW hKW_pos k, ← mul_div_assoc, hsub]
    have := hKW.ne'; field_simp; ring
  rw [hfac, butmanStepPower_apply, butmanStepPower_apply, stepPowerRec_succ, stepPowerRec_succ]
  dsimp [χ]; rw [sq_abs]
  have := hm_pos.ne'; have := hm1_pos.ne'; field_simp

/-- Time-invariant mutual information formula for $K_\Theta = 1$ and $K_{V_1} = K_{W_k} = K_W$
for blocklength $n \ge 1$. -/
theorem butmanMutualInfoFormula_const_eq {KW : ℝ} (c : ℝ) (g : ℕ → ℝ) (hKW : 0 < KW)
    {n : ℕ} (hn : 1 ≤ n) :
    butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g n =
      2⁻¹ * Real.log (1 + butmanStepPower KW c g 0 / KW) +
        2⁻¹ * ∑ k ∈ range (n - 1),
          Real.log (1 + (g (k + 1) - c * g k) ^ 2 * (butmanMse KW c g k / KW)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, butmanMutualInfoFormula_succ, butmanStepPower_apply, stepPowerRec_zero]
  have := hKW.ne'
  congr 1
  · congr 2; field_simp; ring
  · congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [butmanMse_apply]; congr 1; field_simp; ring

/-- Under Butman's sign-alternating condition and nonzero gains, mutual information reduces to the
positive-sign gain-ratio expression in terms of $\chi_k = |g_{k+1} / g_k|$ and $\kappa_k$. -/
theorem IsButmanSignStrategy.butmanMutualInfoFormula_eq {KW c : ℝ} {n : ℕ} {g : ℕ → ℝ}
    (h : IsButmanSignStrategy c n g) (hKW : 0 < KW) (hg : ∀ k < n, g k ≠ 0) (hn : 1 ≤ n) :
    let χ : ℕ → ℝ := fun k ↦ |g (k + 1) / g k|
    butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g n =
      2⁻¹ * Real.log (1 + butmanStepPower KW c g 0 / KW) +
        2⁻¹ * ∑ k ∈ range (n - 1),
          Real.log (1 + (1 + |c| / χ k) ^ 2 * (butmanStepPower KW c g (k + 1) / KW)) := by
  intro χ
  rw [butmanMutualInfoFormula_const_eq c g hKW hn]
  congr 2
  refine sum_congr rfl fun k hk ↦ ?_
  have hk1 : k + 1 < n := by have := mem_range.mp hk; omega
  have hdiv : |g k / g (k + 1)| = 1 / χ k := by
    dsimp [χ]; rw [abs_div, abs_div]
    have := abs_ne_zero.mpr (hg k (by omega)); have := abs_ne_zero.mpr (hg (k + 1) hk1); field_simp
  congr 1
  rw [h.sub_sq_eq hk1, hdiv, ← div_eq_mul_one_div, butmanStepPower_apply, stepPowerRec_succ,
    ← butmanMse_apply]
  ring

private noncomputable def butmanB2State (KW c κ : ℝ) : ℕ → ℝ × ℝ
  | 0 =>
      let g₀ := Real.sqrt κ
      (g₀, (1 * KW) / (g₀ ^ 2 * 1 + KW))
  | k + 1 =>
      let prev := butmanB2State KW c κ k
      let s : ℝ := if c = 0 then 1 else -Real.sign c
      let gk1 := s ^ (k + 1) * Real.sqrt (κ / prev.2)
      (gk1, (KW * prev.2) / ((gk1 - c * prev.1) ^ 2 * prev.2 + KW))

/-- Explicit constant-step-power gain sequence $g_k^*$ realizing Butman's `(B2)` coding scheme:
$g_0^* = \sqrt{\kappa}$ and $g_{k+1}^* = s^{k+1} \sqrt{\kappa / \Sigma_k^*}$ where
$s = -\mathrm{sgn}(c)$ for $c \ne 0$ and $s = 1$ for $c = 0$. -/
noncomputable def butmanB2Gains (KW c κ : ℝ) (k : ℕ) : ℝ :=
  (butmanB2State KW c κ k).1

private theorem butmanB2State_snd_eq (KW c κ : ℝ) (k : ℕ) :
    (butmanB2State KW c κ k).2 = butmanMse KW c (butmanB2Gains KW c κ) k := by
  induction k with
  | zero => rw [butmanMse_apply, mseRec_zero]; rfl
  | succ k ih => rw [butmanMse_apply, mseRec_succ, ← butmanMse_apply, ← ih]; rfl

@[simp, grind =] theorem butmanB2Gains_zero (KW c κ : ℝ) :
    butmanB2Gains KW c κ 0 = Real.sqrt κ := by rfl

@[simp, grind =] theorem butmanB2Gains_succ (KW c κ : ℝ) (k : ℕ) :
    butmanB2Gains KW c κ (k + 1) =
      (if c = 0 then (1 : ℝ) else -Real.sign c) ^ (k + 1) *
        Real.sqrt (κ / butmanMse KW c (butmanB2Gains KW c κ) k) := by
  change (if c = 0 then (1 : ℝ) else -Real.sign c) ^ (k + 1) *
      Real.sqrt (κ / (butmanB2State KW c κ k).2) = _
  rw [butmanB2State_snd_eq]

theorem butmanB2Gains_def (KW c κ : ℝ) :
    butmanB2Gains KW c κ = fun k ↦ match k with
      | 0 => Real.sqrt κ
      | m + 1 =>
          (if c = 0 then (1 : ℝ) else -Real.sign c) ^ (m + 1) *
            Real.sqrt (κ / butmanMse KW c (butmanB2Gains KW c κ) m) := by
  ext (_ | m)
  · exact butmanB2Gains_zero KW c κ
  · exact butmanB2Gains_succ KW c κ m

private theorem real_sign_mul (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy), Real.sign_of_neg hx,
      Real.sign_of_neg hy]; norm_num
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy), Real.sign_of_neg hx,
      Real.sign_of_pos hy]; norm_num
  · simp
  · simp
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy), Real.sign_of_pos hx,
      Real.sign_of_neg hy]; norm_num
  · simp
  · rw [Real.sign_of_pos (mul_pos hx hy), Real.sign_of_pos hx, Real.sign_of_pos hy]; norm_num

private theorem signFactor_sq (c : ℝ) :
    (if c = 0 then (1 : ℝ) else -Real.sign c) ^ 2 = 1 := by
  split_ifs with hc
  · norm_num
  · rcases lt_or_gt_of_ne hc with hlt | hgt <;>
      [rw [Real.sign_of_neg hlt]; rw [Real.sign_of_pos hgt]] <;> norm_num

private theorem abs_signFactor (c : ℝ) :
    |if c = 0 then (1 : ℝ) else -Real.sign c| = 1 := by
  split_ifs with hc
  · norm_num
  · rcases lt_or_gt_of_ne hc with hlt | hgt <;>
      [rw [Real.sign_of_neg hlt]; rw [Real.sign_of_pos hgt]] <;> norm_num

private theorem neg_mul_signFactor (c : ℝ) :
    -(c * (if c = 0 then (1 : ℝ) else -Real.sign c)) = |c| := by
  split_ifs with hc
  · subst hc; simp
  · rcases lt_or_gt_of_ne hc with hlt | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

private theorem abs_butmanB2Gains_zero (KW c κ : ℝ) :
    |butmanB2Gains KW c κ 0| = Real.sqrt κ := by
  rw [butmanB2Gains_zero, abs_of_nonneg (Real.sqrt_nonneg κ)]

private theorem abs_butmanB2Gains_succ {KW : ℝ} (c : ℝ) {κ : ℝ} (k : ℕ) :
    |butmanB2Gains KW c κ (k + 1)| =
      Real.sqrt (κ / butmanMse KW c (butmanB2Gains KW c κ) k) := by
  rw [butmanB2Gains_succ, abs_mul, abs_pow, abs_signFactor, one_pow, one_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]

private theorem butmanB2Gains_eq_sign_mul_abs (KW c κ : ℝ) (k : ℕ) :
    butmanB2Gains KW c κ k =
      (if c = 0 then (1 : ℝ) else -Real.sign c) ^ k * |butmanB2Gains KW c κ k| := by
  cases k with
  | zero => rw [pow_zero, one_mul, abs_butmanB2Gains_zero, butmanB2Gains_zero]
  | succ k => rw [abs_butmanB2Gains_succ, butmanB2Gains_succ]

/-- Squared innovation-gain identity for `butmanB2Gains`:
$(g_{k+1}^* - c g_k^*)^2 = (|g_{k+1}^*| + |c|\,|g_k^*|)^2$ for all $c \in \mathbb{R}$. -/
theorem butmanB2Gains_sub_sq_eq (KW c κ : ℝ) (k : ℕ) :
    (butmanB2Gains KW c κ (k + 1) - c * butmanB2Gains KW c κ k) ^ 2 =
      (|butmanB2Gains KW c κ (k + 1)| + |c| * |butmanB2Gains KW c κ k|) ^ 2 := by
  let s : ℝ := if c = 0 then 1 else -Real.sign c
  have hs2 : s ^ 2 = 1 := signFactor_sq c
  have hpow : (s ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hs2, one_pow]
  conv_lhs =>
    rw [butmanB2Gains_eq_sign_mul_abs KW c κ k, butmanB2Gains_eq_sign_mul_abs KW c κ (k + 1)]
  calc
    (s ^ (k + 1) * |butmanB2Gains KW c κ (k + 1)| - c * (s ^ k * |butmanB2Gains KW c κ k|)) ^ 2
      = (s ^ k) ^ 2 *
          (s * |butmanB2Gains KW c κ (k + 1)| - c * |butmanB2Gains KW c κ k|) ^ 2 := by
        rw [pow_succ]; ring
    _ = s ^ 2 * (s * |butmanB2Gains KW c κ (k + 1)| - c * |butmanB2Gains KW c κ k|) ^ 2 := by
        rw [hpow, hs2]
    _ = (s ^ 2 * |butmanB2Gains KW c κ (k + 1)| +
          (-(c * s)) * |butmanB2Gains KW c κ k|) ^ 2 := by ring
    _ = (|butmanB2Gains KW c κ (k + 1)| + |c| * |butmanB2Gains KW c κ k|) ^ 2 := by
        rw [hs2, one_mul, neg_mul_signFactor c]

/-- Every transmission step of `butmanB2Gains KW c κ` achieves exact transmit power $\kappa$
when $K_W > 0$ and $\kappa \ge 0$. -/
theorem butmanStepPower_butmanB2Gains {KW : ℝ} (c : ℝ) {κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ)
    (k : ℕ) :
    butmanStepPower KW c (butmanB2Gains KW c κ) k = κ := by
  cases k with
  | zero =>
    rw [butmanStepPower_apply, stepPowerRec_zero, butmanB2Gains_zero, Real.sq_sqrt hκ, mul_one]
  | succ k =>
    have hm_pos : 0 < butmanMse KW c (butmanB2Gains KW c κ) k := by
      rw [butmanMse_apply]; exact mseRec_pos zero_lt_one hKW (fun _ ↦ hKW) k
    rw [butmanStepPower_apply, stepPowerRec_succ, ← butmanMse_apply, ← sq_abs,
      abs_butmanB2Gains_succ, Real.sq_sqrt (div_nonneg hκ hm_pos.le),
      div_mul_cancel₀ _ hm_pos.ne']

/-- When $\kappa = 0$ or $c \ne 0$ (with $K_W > 0$ and $\kappa \ge 0$), `butmanB2Gains KW c κ`
satisfies Butman's sign-alternating condition `IsButmanSignStrategy c n`. -/
theorem isButmanSignStrategy_butmanB2Gains {KW c κ : ℝ} (hKW : 0 < KW) (hκ : 0 ≤ κ)
    (hc : κ = 0 ∨ c ≠ 0) (n : ℕ) :
    IsButmanSignStrategy c n (butmanB2Gains KW c κ) := by
  rw [isButmanSignStrategy_iff]
  intro k _
  have hg0 : ∀ j, butmanB2Gains KW c 0 j = 0 := by rintro (_ | j) <;> simp
  rcases hc with rfl | hc_ne
  · simp [hg0]
  · rcases hκ.eq_or_lt with rfl | hκ_pos
    · simp [hg0]
    · have habs_pos : ∀ j, 0 < |butmanB2Gains KW c κ j| := by
        rintro (_ | j)
        · rw [abs_butmanB2Gains_zero]; exact Real.sqrt_pos.mpr hκ_pos
        · rw [abs_butmanB2Gains_succ]
          refine Real.sqrt_pos.mpr (div_pos hκ_pos ?_)
          rw [butmanMse_apply]; exact mseRec_pos zero_lt_one hKW (fun _ ↦ hKW) j
      let s : ℝ := if c = 0 then 1 else -Real.sign c
      have hs_def : s = -Real.sign c := ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hc_ne
      have hs_sign : ∀ m : ℕ, Real.sign (s ^ m) = s ^ m := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, real_sign_mul, ih, hs_def]
          rcases lt_or_gt_of_ne hc_ne with hlt | hgt
          · rw [Real.sign_of_neg hlt]; norm_num
          · rw [Real.sign_of_pos hgt, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]
      rw [butmanB2Gains_eq_sign_mul_abs KW c κ (k + 1), butmanB2Gains_eq_sign_mul_abs KW c κ k]
      change Real.sign (s ^ (k + 1) * |butmanB2Gains KW c κ (k + 1)|) =
        -Real.sign (c * (s ^ k * |butmanB2Gains KW c κ k|))
      rw [real_sign_mul, Real.sign_of_pos (habs_pos (k + 1)), mul_one, hs_sign (k + 1),
        show c * (s ^ k * |butmanB2Gains KW c κ k|) = (c * s ^ k) * |butmanB2Gains KW c κ k|
          by ring,
        real_sign_mul, Real.sign_of_pos (habs_pos k), mul_one, real_sign_mul, hs_sign k,
        pow_succ', hs_def]
      ring

private theorem gain_ne_zero_of_butmanStepPower_pos {KW c κ : ℝ} {g : ℕ → ℝ} {j : ℕ}
    (hsp : butmanStepPower KW c g j = κ) (hκ : 0 < κ) : g j ≠ 0 := by
  intro hj
  rw [butmanStepPower_apply] at hsp
  cases j with
  | zero => rw [stepPowerRec_zero, hj] at hsp; norm_num at hsp; linarith
  | succ j => rw [stepPowerRec_succ, hj] at hsp; norm_num at hsp; linarith

private theorem butmanMutualInfoFormula_eq_zero_of_prefix_zero {KW : ℝ} (c : ℝ) {g : ℕ → ℝ}
    {n : ℕ} (hKW : 0 < KW) (hg : ∀ k < n + 1, g k = 0) :
    butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (n + 1) = 0 := by
  rw [butmanMutualInfoFormula_succ, hg 0 (Nat.zero_lt_succ n)]
  have hne : KW ≠ 0 := hKW.ne'
  have hsum : ∑ k ∈ range n, Real.log (((g (k + 1) - c * g k) ^ 2 *
      mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k + KW) / KW) = 0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    have hk_lt := mem_range.mp hk
    rw [hg (k + 1) (by omega), hg k (by omega)]
    have h1 : ((0 - c * 0) ^ 2 * mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k + KW) / KW = 1 := by
      field_simp; ring
    rw [h1, Real.log_one]
  have h0 : ((0 : ℝ) ^ 2 * 1 + KW) / KW = 1 := by field_simp; ring
  rw [hsum, h0, Real.log_one]; ring

/-- For $K_W > 0$ and $\kappa > 0$, the successive gain ratios $|g_{k+1}^* / g_k^*|$ of
`butmanB2Gains KW c κ` equal `butmanB2Chi KW c κ k` for all $k : \mathbb{N}$. -/
theorem abs_div_butmanB2Gains_eq_butmanB2Chi {KW : ℝ} (c : ℝ) {κ : ℝ} (hKW : 0 < KW)
    (hκ : 0 < κ) (k : ℕ) :
    |butmanB2Gains KW c κ (k + 1) / butmanB2Gains KW c κ k| = butmanB2Chi KW c κ k := by
  have hKW_pos : ∀ j, 0 < (fun _ : ℕ ↦ KW) (j + 1) := fun _ ↦ hKW
  have hg_ne : ∀ j, butmanB2Gains KW c κ j ≠ 0 := fun j ↦
    gain_ne_zero_of_butmanStepPower_pos (butmanStepPower_butmanB2Gains c hKW hκ.le j) hκ
  induction k with
  | zero =>
    have hsq := butmanChi_zero_sq_eq (KW := KW) c hKW (hg_ne 0)
    rw [butmanStepPower_butmanB2Gains c hKW hκ.le 0,
      butmanStepPower_butmanB2Gains c hKW hκ.le 1, div_self hκ.ne', mul_one] at hsq
    rw [butmanB2Chi_zero, ← hsq, Real.sqrt_sq (abs_nonneg _)]
  | succ k ih =>
    set g := butmanB2Gains KW c κ
    have hm_pos : 0 < mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k :=
      mseRec_pos zero_lt_one hKW hKW_pos k
    have hm1_pos : 0 < mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (k + 1) :=
      mseRec_pos zero_lt_one hKW hKW_pos (k + 1)
    have hdiv : |g k| / |g (k + 1)| = 1 / butmanB2Chi KW c κ k := by
      rw [← ih, abs_div]
      have := abs_ne_zero.mpr (hg_ne k); have := abs_ne_zero.mpr (hg_ne (k + 1)); field_simp
    have hsub : (g (k + 1) - c * g k) ^ 2 * mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k =
        (1 + |c| / butmanB2Chi KW c κ k) ^ 2 * κ := by
      have h1 : |g (k + 1)| + |c| * |g k| =
          |g (k + 1)| * (1 + |c| * (|g k| / |g (k + 1)|)) := by
        have := abs_ne_zero.mpr (hg_ne (k + 1)); field_simp
      rw [butmanB2Gains_sub_sq_eq KW c κ k, h1, mul_pow, sq_abs, hdiv, ← div_eq_mul_one_div]
      calc
        g (k + 1) ^ 2 * (1 + |c| / butmanB2Chi KW c κ k) ^ 2 *
            mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k
          = (1 + |c| / butmanB2Chi KW c κ k) ^ 2 * butmanStepPower KW c g (k + 1) := by
              rw [butmanStepPower_apply, stepPowerRec_succ]; ring
        _ = (1 + |c| / butmanB2Chi KW c κ k) ^ 2 * κ := by
              rw [butmanStepPower_butmanB2Gains c hKW hκ.le (k + 1)]
    have hfac : 1 + (1 + |c| / butmanB2Chi KW c κ k) ^ 2 * (κ / KW) =
        mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k /
          mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (k + 1) := by
      rw [mseRec_div_succ_eq zero_lt_one hKW hKW_pos k, hsub]
      have := hKW.ne'; field_simp; ring
    have hsq : |g (k + 2) / g (k + 1)| ^ 2 =
        1 + (1 + |c| / butmanB2Chi KW c κ k) ^ 2 * (κ / KW) := by
      have hsp1 := butmanStepPower_butmanB2Gains (KW := KW) c hKW hκ.le (k + 1)
      have hsp2 := butmanStepPower_butmanB2Gains (KW := KW) c hKW hκ.le (k + 2)
      rw [butmanStepPower_apply, stepPowerRec_succ] at hsp1 hsp2
      rw [hfac, sq_abs]
      have hratio : (g (k + 2) ^ 2 * mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (k + 1)) /
          (g (k + 1) ^ 2 * mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k) = 1 := by
        rw [hsp1, hsp2, div_self hκ.ne']
      have := hm_pos.ne'; have := hm1_pos.ne'; have := hg_ne (k + 1)
      calc
        (g (k + 2) / g (k + 1)) ^ 2 =
            ((g (k + 2) ^ 2 * mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (k + 1)) /
              (g (k + 1) ^ 2 * mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k)) *
              (mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k /
                mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (k + 1)) := by field_simp
        _ = mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k /
              mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (k + 1) := by rw [hratio, one_mul]
    rw [butmanB2Chi_succ, ← hsq, Real.sqrt_sq (abs_nonneg _)]

/-- Counterexample at $K_W = 1$, $c = 1/2$, $\kappa = 3$ showing that the initial gain ratio
satisfies $|g_1^* / g_0^*| = 2 \ne 4 = 1 + \kappa / K_W$. -/
theorem counterexample_ihara_8_chi2_unsquared :
    let KW : ℝ := 1
    let c : ℝ := 1 / 2
    let κ : ℝ := 3
    let g := butmanB2Gains KW c κ
    IsButmanSignStrategy c 2 g ∧
      (∀ k, butmanStepPower KW c g k = κ) ∧
      |g 1 / g 0| = 2 ∧
      1 + butmanStepPower KW c g 0 / KW = 4 ∧
      |g 1 / g 0| ≠ 1 + butmanStepPower KW c g 0 / KW := by
  dsimp only
  have hKW : (0 : ℝ) < 1 := zero_lt_one
  have hκ : (0 : ℝ) < 3 := by norm_num
  have hsp : ∀ k, butmanStepPower 1 (1 / 2) (butmanB2Gains 1 (1 / 2) 3) k = 3 :=
    butmanStepPower_butmanB2Gains (1 / 2) hKW hκ.le
  have hchi : |butmanB2Gains 1 (1 / 2) 3 1 / butmanB2Gains 1 (1 / 2) 3 0| = 2 := by
    rw [abs_div_butmanB2Gains_eq_butmanB2Chi (1 / 2) hKW hκ 0, butmanB2Chi_zero,
      show (1 + 3 / 1 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨isButmanSignStrategy_butmanB2Gains hKW hκ.le (Or.inr (by norm_num)) 2,
    hsp, hchi, by rw [hsp 0]; norm_num, by rw [hchi, hsp 0]; norm_num⟩

/-- Normalized mutual information of `butmanB2Gains KW c κ` over $n + 1$ channel uses equals
`butmanB2Rate KW c κ (n + 1)` for all $K_W > 0$, $\kappa \ge 0$, and $c \in \mathbb{R}$. -/
theorem butmanMutualInfoFormula_butmanB2Gains {KW : ℝ} (c : ℝ) {κ : ℝ} (hKW : 0 < KW)
    (hκ : 0 ≤ κ) (n : ℕ) :
    (1 / ((n + 1 : ℕ) : ℝ)) *
        butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) (butmanB2Gains KW c κ) (n + 1) =
      butmanB2Rate KW c κ (n + 1) := by
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · have hg0 : ∀ k < n + 1, butmanB2Gains KW c 0 k = 0 := by rintro (_ | k) _ <;> simp
    rw [butmanB2Rate_succ, butmanMutualInfoFormula_eq_zero_of_prefix_zero c hKW hg0]; simp
  · let g := butmanB2Gains KW c κ
    rw [butmanMutualInfoFormula_const_eq c g hKW (Nat.le_add_left 1 n), Nat.add_sub_cancel,
      butmanStepPower_butmanB2Gains c hKW hκ_pos.le 0, butmanB2Rate_succ]
    have hg_ne : ∀ j, g j ≠ 0 := fun j ↦
      gain_ne_zero_of_butmanStepPower_pos (butmanStepPower_butmanB2Gains c hKW hκ_pos.le j) hκ_pos
    have hsum :
        ∑ k ∈ range n, Real.log (1 + (g (k + 1) - c * g k) ^ 2 * (butmanMse KW c g k / KW)) =
          ∑ k ∈ range n, Real.log (1 + (1 + |c| / butmanB2Chi KW c κ k) ^ 2 * (κ / KW)) := by
      refine sum_congr rfl fun k _ ↦ ?_
      have hdiv : |g k| / |g (k + 1)| = 1 / butmanB2Chi KW c κ k := by
        dsimp [g]
        rw [← abs_div_butmanB2Gains_eq_butmanB2Chi c hKW hκ_pos k, abs_div]
        have := abs_ne_zero.mpr (hg_ne k); have := abs_ne_zero.mpr (hg_ne (k + 1)); field_simp
      have h1 : |g (k + 1)| + |c| * |g k| =
          |g (k + 1)| * (1 + |c| * (|g k| / |g (k + 1)|)) := by
        have := abs_ne_zero.mpr (hg_ne (k + 1)); field_simp
      congr 1
      dsimp [g] at h1 hdiv ⊢
      rw [butmanB2Gains_sub_sq_eq KW c κ k, h1, mul_pow, sq_abs, hdiv, ← div_eq_mul_one_div]
      calc
        1 + butmanB2Gains KW c κ (k + 1) ^ 2 * (1 + |c| / butmanB2Chi KW c κ k) ^ 2 *
            (butmanMse KW c (butmanB2Gains KW c κ) k / KW)
          = 1 + (1 + |c| / butmanB2Chi KW c κ k) ^ 2 *
              (butmanStepPower KW c (butmanB2Gains KW c κ) (k + 1) / KW) := by
              rw [butmanStepPower_apply, stepPowerRec_succ, ← butmanMse_apply]; ring
        _ = 1 + (1 + |c| / butmanB2Chi KW c κ k) ^ 2 * (κ / KW) := by
              rw [butmanStepPower_butmanB2Gains c hKW hκ_pos.le (k + 1)]
    rw [hsum]; ring

/-- Converse reduction: every gain sequence $g$ satisfying `IsButmanSignStrategy c (n + 1) g`
and constant step power $\kappa_k = \kappa$ for $k < n + 1$ achieves normalized mutual information
`butmanB2Rate KW c κ (n + 1)`. -/
theorem IsButmanSignStrategy.rate_eq_butmanB2Rate_of_const_stepPower {KW c κ : ℝ} {n : ℕ}
    {g : ℕ → ℝ} (hSign : IsButmanSignStrategy c (n + 1) g) (hKW : 0 < KW) (hκ : 0 ≤ κ)
    (hPow : ∀ k < n + 1, butmanStepPower KW c g k = κ) :
    (1 / ((n + 1 : ℕ) : ℝ)) *
        butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (n + 1) =
      butmanB2Rate KW c κ (n + 1) := by
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · have hg0 : ∀ k < n + 1, g k = 0 := fun k hk ↦ by
      have hsp := hPow k hk
      rw [butmanStepPower_apply] at hsp
      cases k with
      | zero => rw [stepPowerRec_zero, mul_one] at hsp; exact sq_eq_zero_iff.mp hsp
      | succ k =>
        rw [stepPowerRec_succ] at hsp
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsp).resolve_right
          (mseRec_pos zero_lt_one hKW (fun _ ↦ hKW) k).ne')
    rw [butmanB2Rate_succ, butmanMutualInfoFormula_eq_zero_of_prefix_zero c hKW hg0]; simp
  · have hg_ne : ∀ k < n + 1, g k ≠ 0 := fun k hk ↦
      gain_ne_zero_of_butmanStepPower_pos (hPow k hk) hκ_pos
    have hchi_eq : ∀ k < n, |g (k + 1) / g k| = butmanB2Chi KW c κ k := fun k hk ↦ by
      induction k with
      | zero =>
        have hsq := butmanChi_zero_sq_eq (KW := KW) c hKW (hg_ne 0 (Nat.zero_lt_succ n))
        rw [hPow 0 (by omega), hPow 1 (by omega), div_self hκ_pos.ne', mul_one] at hsq
        rw [butmanB2Chi_zero, ← hsq, Real.sqrt_sq (abs_nonneg _)]
      | succ k ih =>
        have hsq := hSign.chi_succ_sq_eq hKW hg_ne (k := k) (by omega)
        dsimp only at hsq
        rw [ih (by omega), hPow (k + 1) (by omega), hPow (k + 2) (by omega),
          div_self hκ_pos.ne', mul_one] at hsq
        rw [butmanB2Chi_succ, ← hsq, Real.sqrt_sq (abs_nonneg _)]
    rw [hSign.butmanMutualInfoFormula_eq hKW hg_ne (Nat.le_add_left 1 n), Nat.add_sub_cancel,
      hPow 0 (Nat.zero_lt_succ n), butmanB2Rate_succ]
    have hsum : ∑ k ∈ range n,
          Real.log (1 + (1 + |c| / |g (k + 1) / g k|) ^ 2 *
            (butmanStepPower KW c g (k + 1) / KW)) =
        ∑ k ∈ range n, Real.log (1 + (1 + |c| / butmanB2Chi KW c κ k) ^ 2 * (κ / KW)) :=
      sum_congr rfl fun k hk ↦ by
        have hk_lt := mem_range.mp hk
        rw [hchi_eq k hk_lt, hPow (k + 1) (by omega)]
    rw [hsum]; ring

/-- At memoryless pole $c = 0$, horizon $n \ge 2$, and strictly positive power $\kappa > 0$,
no gain sequence $g$ simultaneously satisfies `IsButmanSignStrategy 0 n g` and
`butmanStepPower KW 0 g 1 = κ`, because three-valued `Real.sign` alternation forces $g_1 = 0$. -/
theorem not_isButmanSignStrategy_of_c_eq_zero_of_stepPower_pos (KW : ℝ) {n : ℕ} {κ : ℝ}
    (hn : 2 ≤ n) (hκ : 0 < κ) (g : ℕ → ℝ) :
    ¬ (IsButmanSignStrategy 0 n g ∧ butmanStepPower KW 0 g 1 = κ) := by
  rintro ⟨hSign, hPow⟩
  have h1 : Real.sign (g 1) = -Real.sign (0 * g 0) :=
    (isButmanSignStrategy_iff 0 n g).mp hSign 0 (by omega)
  rw [zero_mul, Real.sign_zero, neg_zero, Real.sign_eq_zero_iff] at h1
  rw [butmanStepPower_apply, stepPowerRec_succ, h1, zero_pow two_ne_zero, zero_mul] at hPow
  linarith

end Papers.arxiv_2106_08610
