module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Ma, Michèle Wigger, "First- and
   Second-Moment Constrained Gaussian Channels", arXiv:2102.02388 (v1),
   https://arxiv.org/abs/2102.02388. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02388.LowSNR

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Formalization Notes Counterexamples and Repaired Formulations

This module formalizes explicit mathematical counterexamples (on genuine canonical carriers
satisfying all standing assumptions $\alpha_1, \alpha_2 \in (0, 1)$ and $A, \sigma > 0$) to four
compiled-source discrepancies in `arXiv:2102.02388v1`, together with their repaired counterparts:

1. **High-SNR boundary between single- and dual-multiplier regimes**: at
   $(\alpha_1, \alpha_2) = (\zeta_1(0, 1)/\zeta_0(0, 1), \zeta_2(0, 1)/\zeta_0(0, 1)) \in (0, 1)^2$,
   the strict inequality in the single-second-moment regime fails with equality at
   $\lambda_2^* = 1$, yet no strictly positive pair $(\lambda_1', \lambda_2') \in (0, \infty)^2$
   matches $(\alpha_1, \alpha_2)$ (or solves either the un-repaired or repaired dual-multiplier
   system). Relaxing the strict inequality to $\le$ restores KKT feasibility and uniqueness at
   $(0, 1)$.
2. **High-SNR dual-multiplier second-moment equation**: at
   $(\lambda_1, \lambda_2) = (2, 1) \in (0, \infty)^2$ and
   $(\alpha_1, \alpha_2) = (\zeta_1(2, 1)/\zeta_0(2, 1), \zeta_2(2, 1)/\zeta_0(2, 1)) \in (0, 1)^2$,
   all earlier regimes fail, $(2, 1)$ is the unique solution to the first-moment equation and
   repaired second-moment equation, and the compiled second-moment equation fails with positive
   discrepancy $3\zeta_0(2, 1) + (1 - e^{-3})/2 > 0$.
3. **Low-SNR variational capacity limit**: at $(\alpha_1, \alpha_2, \sigma) = (1/3, 1/6, 1)$, the
   true low-SNR normalized capacity limit is $5/72$, whereas the compiled variational expression
   with $\frac{1}{2}\mathbb{E}[T^2] \le \alpha_2$ and no $1/(2\sigma^2)$ factor evaluates to $2/9$
   (and $(2/9)/(2\sigma^2) = 1/9 \ne 5/72$).
4. **Low-SNR binary support reduction**: at $(\alpha_1, \alpha_2) = (1/4, 1/4)$ and $A = 1/2$, the
   normalized variance supremum over $[0, 1]$ is $3/16$, whereas every probability measure
   concentrated on $\{0, A\} = \{0, 1/2\}$ has variance at most $1/16$ (giving supremum
   $1/16 \ne 3/16$).

## Main declarations

* `Papers.arxiv_2102_02388.jeffreys_zeta_nonneg`,
  `Papers.arxiv_2102_02388.jeffreys_zeta_pos`,
  `Papers.arxiv_2102_02388.zeta_ratios_inj`,
  `Papers.arxiv_2102_02388.kkt_multipliers_unique`: Jeffreys divergence bounds and global
  uniqueness of exponential-quadratic KKT multipliers.
* `Papers.arxiv_2102_02388.theorem_1_case4_boundary_counterexample`,
  `Papers.arxiv_2102_02388.theorem_1_case3_boundary_repaired`: counterexample and repaired
  formulation for the high-SNR boundary between single- and dual-multiplier regimes.
* `Papers.arxiv_2102_02388.theorem_1_case4_eq2_counterexample`,
  `Papers.arxiv_2102_02388.theorem_1_case4_eq2_repaired`: counterexample and repaired
  formulation for the high-SNR dual-multiplier second-moment equation.
* `Papers.arxiv_2102_02388.proposition_1_low_snr_counterexample`,
  `Papers.arxiv_2102_02388.proposition_1_low_snr_repaired`: counterexample and repaired
  formulation for the low-SNR variational capacity characterization.
* `Papers.arxiv_2102_02388.lemma_1_binary_support_counterexample`,
  `Papers.arxiv_2102_02388.lemma_1_binary_support_repaired`: counterexample and repaired
  formulation for the low-SNR binary support reduction.

## Source correspondence

* Section III (`\label{thm:High-SNR}` in `long_draft_v9_michele.tex`).
* Section IV (`\label{prop:low}`, `\label{lemma:binary}` in
  `long_draft_v9_michele.tex`).
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_02388

/-! ### Jeffreys divergence and KKT multiplier uniqueness for `zeta` -/

section JeffreysUniqueness

private noncomputable def expQuadDensity (l₁ l₂ y : ℝ) : ℝ :=
  Real.exp (-l₁ * y - l₂ * y ^ 2) / zeta 0 l₁ l₂

private lemma expQuadDensity_pos (l₁ l₂ y : ℝ) : 0 < expQuadDensity l₁ l₂ y :=
  div_pos (Real.exp_pos _) (zeta_pos 0 l₁ l₂)

private lemma continuous_expQuadDensity (l₁ l₂ : ℝ) : Continuous (expQuadDensity l₁ l₂) := by
  unfold expQuadDensity
  fun_prop

private lemma integral_pow_mul_expQuadDensity (k : ℕ) (l₁ l₂ : ℝ) :
    ∫ y in (0 : ℝ)..1, y ^ k * expQuadDensity l₁ l₂ y = zeta k l₁ l₂ / zeta 0 l₁ l₂ := by
  have hfun : (fun y : ℝ ↦ y ^ k * expQuadDensity l₁ l₂ y) =
      fun y : ℝ ↦ (zeta 0 l₁ l₂)⁻¹ * (y ^ k * Real.exp (-l₁ * y - l₂ * y ^ 2)) := by
    ext y
    simp only [expQuadDensity]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, ← zeta_def, inv_mul_eq_div]

private lemma integral_expQuadDensity (l₁ l₂ : ℝ) :
    ∫ y in (0 : ℝ)..1, expQuadDensity l₁ l₂ y = 1 := by
  have h := integral_pow_mul_expQuadDensity 0 l₁ l₂
  simp only [pow_zero, one_mul, div_self (zeta_pos 0 l₁ l₂).ne'] at h
  exact h

private lemma log_expQuadDensity_sub (l₁ l₂ l₁' l₂' y : ℝ) :
    Real.log (expQuadDensity l₁' l₂' y) - Real.log (expQuadDensity l₁ l₂ y) =
      (Real.log (zeta 0 l₁ l₂) - Real.log (zeta 0 l₁' l₂')) -
        (l₁' - l₁) * y - (l₂' - l₂) * y ^ 2 := by
  have hz : zeta 0 l₁ l₂ ≠ 0 := (zeta_pos 0 l₁ l₂).ne'
  have hz' : zeta 0 l₁' l₂' ≠ 0 := (zeta_pos 0 l₁' l₂').ne'
  simp only [expQuadDensity]
  rw [Real.log_div (Real.exp_pos _).ne' hz', Real.log_div (Real.exp_pos _).ne' hz,
    Real.log_exp, Real.log_exp]
  ring

private lemma mul_log_sub_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (Real.log a - Real.log b) := by
  rcases le_total a b with hab | hab
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
      (sub_nonpos.mpr (Real.log_le_log ha hab))
  · exact mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (Real.log_le_log hb hab))

private lemma mul_log_sub_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < (a - b) * (Real.log a - Real.log b) := by
  refine lt_of_le_of_ne (mul_log_sub_nonneg ha hb) (fun h0 ↦ ?_)
  rcases mul_eq_zero.mp h0.symm with hsub | hlog
  · exact hne (sub_eq_zero.mp hsub)
  · exact hne (Real.log_injOn_pos ha hb (sub_eq_zero.mp hlog))

private lemma jeffreys_zeta_eq (l₁ l₂ l₁' l₂' : ℝ) :
    ∫ y in (0 : ℝ)..1,
        (expQuadDensity l₁' l₂' y - expQuadDensity l₁ l₂ y) *
          (Real.log (expQuadDensity l₁' l₂' y) - Real.log (expQuadDensity l₁ l₂ y)) =
      (l₁ - l₁') * (zeta 1 l₁' l₂' / zeta 0 l₁' l₂' - zeta 1 l₁ l₂ / zeta 0 l₁ l₂) +
        (l₂ - l₂') * (zeta 2 l₁' l₂' / zeta 0 l₁' l₂' - zeta 2 l₁ l₂ / zeta 0 l₁ l₂) := by
  set p := expQuadDensity l₁' l₂'
  set q := expQuadDensity l₁ l₂
  set c : ℝ := Real.log (zeta 0 l₁ l₂) - Real.log (zeta 0 l₁' l₂')
  have hp : Continuous p := continuous_expQuadDensity l₁' l₂'
  have hq : Continuous q := continuous_expQuadDensity l₁ l₂
  have hfun : (fun y : ℝ ↦ (p y - q y) * (Real.log (p y) - Real.log (q y))) =
      fun y : ℝ ↦
        (c * (p y - q y) - (l₁' - l₁) * (y ^ 1 * p y - y ^ 1 * q y)) -
          (l₂' - l₂) * (y ^ 2 * p y - y ^ 2 * q y) := by
    ext y
    rw [log_expQuadDensity_sub l₁ l₂ l₁' l₂' y]
    dsimp only [c]
    ring
  have hi0 : IntervalIntegrable (fun y : ℝ ↦ p y - q y) volume 0 1 :=
    (hp.sub hq).intervalIntegrable 0 1
  have hi1p : IntervalIntegrable (fun y : ℝ ↦ y ^ 1 * p y) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi1q : IntervalIntegrable (fun y : ℝ ↦ y ^ 1 * q y) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi2p : IntervalIntegrable (fun y : ℝ ↦ y ^ 2 * p y) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi2q : IntervalIntegrable (fun y : ℝ ↦ y ^ 2 * q y) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [hfun, intervalIntegral.integral_sub
      (hi0.const_mul c |>.sub ((hi1p.sub hi1q).const_mul (l₁' - l₁)))
      ((hi2p.sub hi2q).const_mul (l₂' - l₂)),
    intervalIntegral.integral_sub (hi0.const_mul c) ((hi1p.sub hi1q).const_mul (l₁' - l₁)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hp.intervalIntegrable 0 1) (hq.intervalIntegrable 0 1),
    intervalIntegral.integral_sub hi1p hi1q,
    intervalIntegral.integral_sub hi2p hi2q,
    integral_expQuadDensity l₁' l₂', integral_expQuadDensity l₁ l₂,
    integral_pow_mul_expQuadDensity 1 l₁' l₂', integral_pow_mul_expQuadDensity 1 l₁ l₂,
    integral_pow_mul_expQuadDensity 2 l₁' l₂', integral_pow_mul_expQuadDensity 2 l₁ l₂]
  ring

/-- Nonnegativity of the Jeffreys divergence pairing for `zeta` moment ratios. -/
theorem jeffreys_zeta_nonneg (l₁ l₂ l₁' l₂' : ℝ) :
    0 ≤ (l₁ - l₁') * (zeta 1 l₁' l₂' / zeta 0 l₁' l₂' - zeta 1 l₁ l₂ / zeta 0 l₁ l₂) +
      (l₂ - l₂') * (zeta 2 l₁' l₂' / zeta 0 l₁' l₂' - zeta 2 l₁ l₂ / zeta 0 l₁ l₂) := by
  rw [← jeffreys_zeta_eq]
  exact intervalIntegral.integral_nonneg zero_le_one fun y _ ↦
    mul_log_sub_nonneg (expQuadDensity_pos l₁' l₂' y) (expQuadDensity_pos l₁ l₂ y)

/-- Strict positivity of the Jeffreys divergence pairing whenever `(l₁', l₂') ≠ (l₁, l₂)`. -/
theorem jeffreys_zeta_pos {l₁ l₂ l₁' l₂' : ℝ} (hne : l₁' ≠ l₁ ∨ l₂' ≠ l₂) :
    0 < (l₁ - l₁') * (zeta 1 l₁' l₂' / zeta 0 l₁' l₂' - zeta 1 l₁ l₂ / zeta 0 l₁ l₂) +
      (l₂ - l₂') * (zeta 2 l₁' l₂' / zeta 0 l₁' l₂' - zeta 2 l₁ l₂ / zeta 0 l₁ l₂) := by
  rw [← jeffreys_zeta_eq]
  have hcont : Continuous (fun y : ℝ ↦
      (expQuadDensity l₁' l₂' y - expQuadDensity l₁ l₂ y) *
        (Real.log (expQuadDensity l₁' l₂' y) - Real.log (expQuadDensity l₁ l₂ y))) := by
    refine Continuous.mul ((continuous_expQuadDensity l₁' l₂').sub
      (continuous_expQuadDensity l₁ l₂)) ?_
    exact (Continuous.log (continuous_expQuadDensity l₁' l₂')
      (fun y ↦ (expQuadDensity_pos l₁' l₂' y).ne')).sub
      (Continuous.log (continuous_expQuadDensity l₁ l₂)
        (fun y ↦ (expQuadDensity_pos l₁ l₂ y).ne'))
  have hex : ∃ y₀ ∈ Set.Ioo (0 : ℝ) 1,
      expQuadDensity l₁' l₂' y₀ ≠ expQuadDensity l₁ l₂ y₀ := by
    by_contra! hall
    have h12 : Real.log (expQuadDensity l₁' l₂' (1 / 2)) -
        Real.log (expQuadDensity l₁ l₂ (1 / 2)) = 0 := by
      rw [hall (1 / 2) ⟨by norm_num, by norm_num⟩, sub_self]
    have h13 : Real.log (expQuadDensity l₁' l₂' (1 / 3)) -
        Real.log (expQuadDensity l₁ l₂ (1 / 3)) = 0 := by
      rw [hall (1 / 3) ⟨by norm_num, by norm_num⟩, sub_self]
    have h14 : Real.log (expQuadDensity l₁' l₂' (1 / 4)) -
        Real.log (expQuadDensity l₁ l₂ (1 / 4)) = 0 := by
      rw [hall (1 / 4) ⟨by norm_num, by norm_num⟩, sub_self]
    rw [log_expQuadDensity_sub] at h12 h13 h14
    rcases hne with h1 | h2
    · exact h1 (by linarith)
    · exact h2 (by linarith)
  obtain ⟨y₀, hy₀, hy₀_ne⟩ := hex
  exact intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    (fun y _ ↦ mul_log_sub_nonneg (expQuadDensity_pos l₁' l₂' y) (expQuadDensity_pos l₁ l₂ y))
    ⟨y₀, Ioo_subset_Icc_self hy₀, mul_log_sub_pos (expQuadDensity_pos l₁' l₂' y₀)
      (expQuadDensity_pos l₁ l₂ y₀) hy₀_ne⟩

/-- Global injectivity of the normalized first- and second-moment map
`(l₁, l₂) ↦ (zeta 1 l₁ l₂ / zeta 0 l₁ l₂, zeta 2 l₁ l₂ / zeta 0 l₁ l₂)` on `ℝ × ℝ`. -/
theorem zeta_ratios_inj {l₁ l₂ l₁' l₂' : ℝ}
    (h1 : zeta 1 l₁' l₂' / zeta 0 l₁' l₂' = zeta 1 l₁ l₂ / zeta 0 l₁ l₂)
    (h2 : zeta 2 l₁' l₂' / zeta 0 l₁' l₂' = zeta 2 l₁ l₂ / zeta 0 l₁ l₂) :
    l₁' = l₁ ∧ l₂' = l₂ := by
  by_contra hne
  have hne' : l₁' ≠ l₁ ∨ l₂' ≠ l₂ := by
    by_contra h
    push Not at h
    exact hne h
  have hpos := jeffreys_zeta_pos hne'
  rw [h1, h2, sub_self, sub_self, mul_zero, mul_zero, add_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Global uniqueness of KKT multiplier pairs `(l₁, l₂) ∈ [0, ∞)²` satisfying primal
feasibility and complementary slackness for given `(α₁, α₂)`. -/
theorem kkt_multipliers_unique {α₁ α₂ l₁ l₂ l₁' l₂' : ℝ}
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (h1 : zeta 1 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₁) (h2 : zeta 2 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₂)
    (hcs1 : l₁ * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂ - α₁) = 0)
    (hcs2 : l₂ * (zeta 2 l₁ l₂ / zeta 0 l₁ l₂ - α₂) = 0)
    (hl₁' : 0 ≤ l₁') (hl₂' : 0 ≤ l₂')
    (h1' : zeta 1 l₁' l₂' / zeta 0 l₁' l₂' ≤ α₁) (h2' : zeta 2 l₁' l₂' / zeta 0 l₁' l₂' ≤ α₂)
    (hcs1' : l₁' * (zeta 1 l₁' l₂' / zeta 0 l₁' l₂' - α₁) = 0)
    (hcs2' : l₂' * (zeta 2 l₁' l₂' / zeta 0 l₁' l₂' - α₂) = 0) :
    l₁' = l₁ ∧ l₂' = l₂ := by
  by_contra hne
  have hne' : l₁' ≠ l₁ ∨ l₂' ≠ l₂ := by
    by_contra h
    push Not at h
    exact hne h
  have hpos := jeffreys_zeta_pos hne'
  set m₁ := zeta 1 l₁ l₂ / zeta 0 l₁ l₂
  set m₂ := zeta 2 l₁ l₂ / zeta 0 l₁ l₂
  set m₁' := zeta 1 l₁' l₂' / zeta 0 l₁' l₂'
  set m₂' := zeta 2 l₁' l₂' / zeta 0 l₁' l₂'
  have ht1 : (l₁ - l₁') * (m₁' - m₁) ≤ 0 := by
    have ha : l₁ * (m₁' - α₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl₁ (sub_nonpos.mpr h1')
    have hb : l₁' * (m₁ - α₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl₁' (sub_nonpos.mpr h1)
    have hid : (l₁ - l₁') * (m₁' - m₁) =
        l₁ * (m₁' - α₁) - l₁ * (m₁ - α₁) - l₁' * (m₁' - α₁) + l₁' * (m₁ - α₁) := by ring
    linarith
  have ht2 : (l₂ - l₂') * (m₂' - m₂) ≤ 0 := by
    have ha : l₂ * (m₂' - α₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl₂ (sub_nonpos.mpr h2')
    have hb : l₂' * (m₂ - α₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl₂' (sub_nonpos.mpr h2)
    have hid : (l₂ - l₂') * (m₂' - m₂) =
        l₂ * (m₂' - α₂) - l₂ * (m₂ - α₂) - l₂' * (m₂' - α₂) + l₂' * (m₂ - α₂) := by ring
    linarith
  change 0 < (l₁ - l₁') * (m₁' - m₁) + (l₂ - l₂') * (m₂' - m₂) at hpos
  linarith

end JeffreysUniqueness

/-! ### Exact algebraic identity for the compiled dual-multiplier second-moment equation -/

section DualSecondMomentIdentity

private lemma case4SecondEqPaper_sub_eq (l₁ : ℝ) {l₂ : ℝ} (hl₂ : 0 < l₂) (α₂ : ℝ) :
    Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) *
        (α₂ - (l₂ - l₁ ^ 2) / (2 * l₂ ^ 2)) *
        (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
          gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) -
      ((2 * l₂)⁻¹ * Real.exp (-(l₁ + l₂)) * (l₁ / l₂ - 1) - l₁ / (2 * l₂ ^ 2)) =
      (α₂ - zeta 2 l₁ l₂ / zeta 0 l₁ l₂ + l₁ ^ 2 / l₂ ^ 2 +
        l₁ / (2 * l₂) * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂)) * zeta 0 l₁ l₂ := by
  have hz0 : zeta 0 l₁ l₂ ≠ 0 := (zeta_pos 0 l₁ l₂).ne'
  have hrep := (div_zeta_two_eq_iff l₁ hl₂ (zeta 2 l₁ l₂ / zeta 0 l₁ l₂)).mp rfl
  have hq : Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) *
      (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
        gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) = zeta 0 l₁ l₂ :=
    (zeta_pos_right l₁ hl₂).symm
  have rec0 := zeta_rec_zero l₁ l₂
  set Qdiff := gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
    gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))
  have h1 : Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) *
      (α₂ - (l₂ - l₁ ^ 2) / (2 * l₂ ^ 2)) * Qdiff =
      (α₂ - (l₂ - l₁ ^ 2) / (2 * l₂ ^ 2)) * zeta 0 l₁ l₂ := by
    calc Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) *
          (α₂ - (l₂ - l₁ ^ 2) / (2 * l₂ ^ 2)) * Qdiff
        = (α₂ - (l₂ - l₁ ^ 2) / (2 * l₂ ^ 2)) *
            (Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) * Qdiff) := by ring
      _ = (α₂ - (l₂ - l₁ ^ 2) / (2 * l₂ ^ 2)) * zeta 0 l₁ l₂ := by rw [hq]
  have h2 : (zeta 2 l₁ l₂ / zeta 0 l₁ l₂ - (2 * l₂ + l₁ ^ 2) / (4 * l₂ ^ 2)) * zeta 0 l₁ l₂ =
      (2 * l₂)⁻¹ * Real.exp (-(l₁ + l₂)) * (l₁ / (2 * l₂) - 1) - l₁ / (4 * l₂ ^ 2) := by
    calc (zeta 2 l₁ l₂ / zeta 0 l₁ l₂ - (2 * l₂ + l₁ ^ 2) / (4 * l₂ ^ 2)) * zeta 0 l₁ l₂
        = Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) *
            (zeta 2 l₁ l₂ / zeta 0 l₁ l₂ - (2 * l₂ + l₁ ^ 2) / (4 * l₂ ^ 2)) * Qdiff := by
          rw [← hq]; ring
      _ = (2 * l₂)⁻¹ * Real.exp (-(l₁ + l₂)) * (l₁ / (2 * l₂) - 1) - l₁ / (4 * l₂ ^ 2) := hrep
  have h3 : (2 * l₂)⁻¹ * Real.exp (-(l₁ + l₂)) * (l₁ / l₂ - 1) - l₁ / (2 * l₂ ^ 2) =
      ((2 * l₂)⁻¹ * Real.exp (-(l₁ + l₂)) * (l₁ / (2 * l₂) - 1) - l₁ / (4 * l₂ ^ 2)) -
        l₁ / (4 * l₂ ^ 2) * (1 - Real.exp (-(l₁ + l₂))) := by
    field_simp [hl₂.ne']
    ring
  rw [h1, h3, ← h2, ← rec0]
  field_simp [hl₂.ne', hz0]
  ring

end DualSecondMomentIdentity

/-! ### Analytic bounds for Counterexample 1 (dual-multiplier boundary) -/

section BoundaryBounds

private lemma two_mul_sub_one_div_add_one_le_log {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  set c : ℝ := 2 / (x + 1)
  have hint_nonneg : 0 ≤ ∫ t in (1 : ℝ)..x, (1 - c * t) ^ 2 / t := by
    refine intervalIntegral.integral_nonneg hx fun t ht ↦ ?_
    exact div_nonneg (sq_nonneg _) (lt_of_lt_of_le zero_lt_one ht.1).le
  have h0_notMem : (0 : ℝ) ∉ Set.uIcc 1 x := by
    rw [Set.uIcc_of_le hx]
    rintro ⟨h1, _⟩
    linarith
  have hi_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 1 x :=
    intervalIntegral.intervalIntegrable_inv (fun t ht h0 ↦ h0_notMem (h0 ▸ ht)) continuousOn_id
  have hi_c : IntervalIntegrable (fun _ : ℝ ↦ 2 * c) volume 1 x :=
    intervalIntegrable_const
  have hi_t : IntervalIntegrable (fun t : ℝ ↦ c ^ 2 * t) volume 1 x :=
    (continuous_const.mul continuous_id).intervalIntegrable 1 x
  have hcongr : ∫ t in (1 : ℝ)..x, (1 - c * t) ^ 2 / t =
      ∫ t in (1 : ℝ)..x, (t⁻¹ - 2 * c + c ^ 2 * t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht_ne : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht.1).ne'
    field_simp [ht_ne]
    ring
  rw [hcongr, intervalIntegral.integral_add (hi_inv.sub hi_c) hi_t,
    intervalIntegral.integral_sub hi_inv hi_c, integral_inv h0_notMem, div_one,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_id] at hint_nonneg
  have halg : 2 * c * (x - 1) - c ^ 2 * ((x ^ 2 - 1 ^ 2) / 2) = 2 * (x - 1) / (x + 1) := by
    dsimp only [c]
    field_simp [hx_pos.ne']
    ring
  linarith

private lemma two_mul_sq_div_add_le_mul_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * (a - b) ^ 2 / (a + b) ≤ (a - b) * (Real.log a - Real.log b) := by
  wlog hba : b ≤ a generalizing a b
  · have hab : a ≤ b := le_of_not_ge hba
    have h := this hb ha hab
    have h1 : 2 * (b - a) ^ 2 / (b + a) = 2 * (a - b) ^ 2 / (a + b) := by ring
    have h2 : (b - a) * (Real.log b - Real.log a) = (a - b) * (Real.log a - Real.log b) := by
      ring
    rwa [h1, h2] at h
  have hx : 1 ≤ a / b := (one_le_div hb).mpr hba
  have hlog := two_mul_sub_one_div_add_one_le_log hx
  rw [Real.log_div ha.ne' hb.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hba)
  have h1 : (a - b) * (2 * (a / b - 1) / (a / b + 1)) = 2 * (a - b) ^ 2 / (a + b) := by
    field_simp [hb.ne']
  rwa [h1] at hmul

private lemma sq_integral_abs_sub_le_jeffreys (l₁ l₂ l₁' l₂' : ℝ) :
    (∫ y in (0 : ℝ)..1, |expQuadDensity l₁' l₂' y - expQuadDensity l₁ l₂ y|) ^ 2 ≤
      ∫ y in (0 : ℝ)..1,
        (expQuadDensity l₁' l₂' y - expQuadDensity l₁ l₂ y) *
          (Real.log (expQuadDensity l₁' l₂' y) - Real.log (expQuadDensity l₁ l₂ y)) := by
  set p := expQuadDensity l₁' l₂'
  set q := expQuadDensity l₁ l₂
  have hp : Continuous p := continuous_expQuadDensity l₁' l₂'
  have hq : Continuous q := continuous_expQuadDensity l₁ l₂
  set A : ℝ := ∫ y in (0 : ℝ)..1, (p y - q y) ^ 2 / (p y + q y)
  set B : ℝ := ∫ y in (0 : ℝ)..1, |p y - q y|
  have hquad : ∀ c : ℝ, 0 ≤ A - 2 * c * B + 2 * c ^ 2 := by
    intro c
    have hnonneg : 0 ≤ ∫ y in (0 : ℝ)..1, (|p y - q y| - c * (p y + q y)) ^ 2 / (p y + q y) := by
      refine intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ ?_
      exact div_nonneg (sq_nonneg _) (add_pos (expQuadDensity_pos l₁' l₂' y)
        (expQuadDensity_pos l₁ l₂ y)).le
    have hcongr : ∫ y in (0 : ℝ)..1, (|p y - q y| - c * (p y + q y)) ^ 2 / (p y + q y) =
        ∫ y in (0 : ℝ)..1,
          ((p y - q y) ^ 2 / (p y + q y) - 2 * c * |p y - q y| + c ^ 2 * (p y + q y)) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hden : p y + q y ≠ 0 :=
        (add_pos (expQuadDensity_pos l₁' l₂' y) (expQuadDensity_pos l₁ l₂ y)).ne'
      have hsq : |p y - q y| ^ 2 = (p y - q y) ^ 2 := sq_abs _
      field_simp [hden]
      nlinarith [hsq]
    have hpq_cont : Continuous (fun y : ℝ ↦ p y + q y) := hp.add hq
    have hpq_ne : ∀ y : ℝ, p y + q y ≠ 0 := fun y ↦
      (add_pos (expQuadDensity_pos l₁' l₂' y) (expQuadDensity_pos l₁ l₂ y)).ne'
    have hiA : IntervalIntegrable (fun y : ℝ ↦ (p y - q y) ^ 2 / (p y + q y)) volume 0 1 :=
      (((hp.sub hq).pow 2).div hpq_cont hpq_ne).intervalIntegrable 0 1
    have hiB : IntervalIntegrable (fun y : ℝ ↦ 2 * c * |p y - q y|) volume 0 1 :=
      (continuous_const.mul (hp.sub hq).abs).intervalIntegrable 0 1
    have hiC : IntervalIntegrable (fun y : ℝ ↦ c ^ 2 * (p y + q y)) volume 0 1 :=
      (continuous_const.mul hpq_cont).intervalIntegrable 0 1
    rw [hcongr, intervalIntegral.integral_add (hiA.sub hiB) hiC,
      intervalIntegral.integral_sub hiA hiB, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hp.intervalIntegrable 0 1) (hq.intervalIntegrable 0 1),
      integral_expQuadDensity l₁' l₂', integral_expQuadDensity l₁ l₂] at hnonneg
    dsimp only [A, B]
    linarith
  have hB_sq : B ^ 2 ≤ 2 * A := by
    have h := hquad (B / 2)
    linarith
  have h2A : 2 * A ≤ ∫ y in (0 : ℝ)..1,
      (p y - q y) * (Real.log (p y) - Real.log (q y)) := by
    dsimp only [A]
    rw [← intervalIntegral.integral_const_mul]
    have hpq_cont : Continuous (fun y : ℝ ↦ p y + q y) := hp.add hq
    have hpq_ne : ∀ y : ℝ, p y + q y ≠ 0 := fun y ↦
      (add_pos (expQuadDensity_pos l₁' l₂' y) (expQuadDensity_pos l₁ l₂ y)).ne'
    have hiL : IntervalIntegrable
        (fun y : ℝ ↦ 2 * ((p y - q y) ^ 2 / (p y + q y))) volume 0 1 :=
      (continuous_const.mul (((hp.sub hq).pow 2).div hpq_cont hpq_ne)).intervalIntegrable 0 1
    have hiR : IntervalIntegrable
        (fun y : ℝ ↦ (p y - q y) * (Real.log (p y) - Real.log (q y))) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      refine Continuous.mul (hp.sub hq) ?_
      exact (Continuous.log hp (fun y ↦ (expQuadDensity_pos l₁' l₂' y).ne')).sub
        (Continuous.log hq (fun y ↦ (expQuadDensity_pos l₁ l₂ y).ne'))
    refine intervalIntegral.integral_mono_on zero_le_one hiL hiR fun y _ ↦ ?_
    have hpt := two_mul_sq_div_add_le_mul_log_sub
      (expQuadDensity_pos l₁' l₂' y) (expQuadDensity_pos l₁ l₂ y)
    simpa only [mul_div_assoc'] using hpt
  exact hB_sq.trans h2A

private lemma second_moment_diff_le_of_first_moment_eq {l₁ l₂ l₁' l₂' : ℝ}
    (h1 : zeta 1 l₁' l₂' / zeta 0 l₁' l₂' = zeta 1 l₁ l₂ / zeta 0 l₁ l₂)
    (h2_gt : zeta 2 l₁ l₂ / zeta 0 l₁ l₂ < zeta 2 l₁' l₂' / zeta 0 l₁' l₂') :
    zeta 2 l₁' l₂' / zeta 0 l₁' l₂' - zeta 2 l₁ l₂ / zeta 0 l₁ l₂ ≤ (l₂ - l₂') / 64 := by
  set p := expQuadDensity l₁' l₂'
  set q := expQuadDensity l₁ l₂
  have hp : Continuous p := continuous_expQuadDensity l₁' l₂'
  have hq : Continuous q := continuous_expQuadDensity l₁ l₂
  set m₂ := zeta 2 l₁ l₂ / zeta 0 l₁ l₂
  set m₂' := zeta 2 l₁' l₂' / zeta 0 l₁' l₂'
  have hdiff_eq : m₂' - m₂ = ∫ y in (0 : ℝ)..1, (y ^ 2 - y + 1 / 8) * (p y - q y) := by
    have hfun : (fun y : ℝ ↦ (y ^ 2 - y + 1 / 8) * (p y - q y)) =
        fun y : ℝ ↦
          ((y ^ 2 * p y - y ^ 2 * q y) - (y ^ 1 * p y - y ^ 1 * q y)) +
            (1 / 8 : ℝ) * (p y - q y) := by
      ext y; ring
    have hi0 : IntervalIntegrable (fun y : ℝ ↦ p y - q y) volume 0 1 :=
      (hp.sub hq).intervalIntegrable 0 1
    have hi1p : IntervalIntegrable (fun y : ℝ ↦ y ^ 1 * p y) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hi1q : IntervalIntegrable (fun y : ℝ ↦ y ^ 1 * q y) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hi2p : IntervalIntegrable (fun y : ℝ ↦ y ^ 2 * p y) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hi2q : IntervalIntegrable (fun y : ℝ ↦ y ^ 2 * q y) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [hfun, intervalIntegral.integral_add ((hi2p.sub hi2q).sub (hi1p.sub hi1q))
        (hi0.const_mul (1 / 8)),
      intervalIntegral.integral_sub (hi2p.sub hi2q) (hi1p.sub hi1q),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hp.intervalIntegrable 0 1) (hq.intervalIntegrable 0 1),
      intervalIntegral.integral_sub hi1p hi1q,
      intervalIntegral.integral_sub hi2p hi2q,
      integral_expQuadDensity l₁' l₂', integral_expQuadDensity l₁ l₂,
      integral_pow_mul_expQuadDensity 1 l₁' l₂', integral_pow_mul_expQuadDensity 1 l₁ l₂,
      integral_pow_mul_expQuadDensity 2 l₁' l₂', integral_pow_mul_expQuadDensity 2 l₁ l₂]
    dsimp only [m₂', m₂]
    rw [h1]
    ring
  have habs_le : |m₂' - m₂| ≤ (1 / 8 : ℝ) * ∫ y in (0 : ℝ)..1, |p y - q y| := by
    rw [hdiff_eq, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    have hiL : IntervalIntegrable
        (fun y : ℝ ↦ |(y ^ 2 - y + 1 / 8) * (p y - q y)|) volume 0 1 :=
      (((continuous_pow 2 |>.sub continuous_id |>.add continuous_const).mul
        (hp.sub hq)).abs).intervalIntegrable 0 1
    have hiR : IntervalIntegrable (fun y : ℝ ↦ (1 / 8 : ℝ) * |p y - q y|) volume 0 1 :=
      (continuous_const.mul (hp.sub hq).abs).intervalIntegrable 0 1
    refine intervalIntegral.integral_mono_on zero_le_one hiL hiR fun y hy ↦ ?_
    rw [abs_mul]
    have hpoly : |y ^ 2 - y + 1 / 8| ≤ 1 / 8 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (y - 1 / 2)], by nlinarith [hy.1, hy.2]⟩
    exact mul_le_mul_of_nonneg_right hpoly (abs_nonneg _)
  have hsq : (m₂' - m₂) ^ 2 ≤ (1 / 64 : ℝ) * ((l₂ - l₂') * (m₂' - m₂)) := by
    have h1_sq : (m₂' - m₂) ^ 2 ≤ (1 / 64 : ℝ) * (∫ y in (0 : ℝ)..1, |p y - q y|) ^ 2 := by
      rw [← sq_abs (m₂' - m₂)]
      nlinarith [abs_nonneg (m₂' - m₂)]
    have hj := sq_integral_abs_sub_le_jeffreys l₁ l₂ l₁' l₂'
    rw [jeffreys_zeta_eq] at hj
    change (∫ y in (0 : ℝ)..1, |p y - q y|) ^ 2 ≤
      (l₁ - l₁') * (zeta 1 l₁' l₂' / zeta 0 l₁' l₂' - zeta 1 l₁ l₂ / zeta 0 l₁ l₂) +
        (l₂ - l₂') * (m₂' - m₂) at hj
    rw [h1, sub_self, mul_zero, zero_add] at hj
    linarith
  have hpos : 0 < m₂' - m₂ := sub_pos.mpr h2_gt
  nlinarith

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · have hba : b ≤ a := le_of_not_ge hab
    have h := this hb ha hba
    rwa [abs_sub_comm (Real.exp (-a)) (Real.exp (-b)), abs_sub_comm a b]
  have hnonneg : 0 ≤ Real.exp (-a) - Real.exp (-b) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))
  rw [abs_of_nonneg hnonneg, abs_of_nonpos (sub_nonpos.mpr hab)]
  have hexp_a : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have h1 : 1 - Real.exp (a - b) ≤ b - a := by
    linarith [Real.add_one_le_exp (a - b)]
  have hprod : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (a - b)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  rw [hprod]
  have hsub_nn : 0 ≤ 1 - Real.exp (a - b) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  calc Real.exp (-a) * (1 - Real.exp (a - b))
      ≤ 1 * (1 - Real.exp (a - b)) := mul_le_mul_of_nonneg_right hexp_a hsub_nn
    _ ≤ 1 * (b - a) := mul_le_mul_of_nonneg_left h1 zero_le_one
    _ = -(a - b) := by ring

private lemma exp_sub_exp_ge_of_le {c u v : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) (hvu : v ≤ u) :
    c * (u - v) ≤ Real.exp (c * u) - Real.exp (c * v) := by
  have h1 : c * (u - v) ≤ Real.exp (c * (u - v)) - 1 := by
    linarith [Real.add_one_le_exp (c * (u - v))]
  have h2 : 1 ≤ Real.exp (c * v) := Real.one_le_exp (mul_nonneg hc hv)
  have h3 : Real.exp (c * u) - Real.exp (c * v) =
      Real.exp (c * v) * (Real.exp (c * (u - v)) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  rw [h3]
  exact le_mul_of_one_le_left (mul_nonneg hc (sub_nonneg.mpr hvu)) h2 |>.trans
    (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)

private lemma alpha1_zero_one_gt_one_third :
    (1 / 3 : ℝ) < zeta 1 0 1 / zeta 0 0 1 := by
  have hz0_pos : 0 < zeta 0 0 1 := zeta_pos 0 0 1
  have rec0 := zeta_rec_zero 0 1
  simp only [zero_mul, add_zero, zero_add] at rec0
  have hexp_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_inv_lt : Real.exp (-1) < 10 / 27 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hz1_gt : (17 / 54 : ℝ) < zeta 1 0 1 := by linarith
  have hz0_le : zeta 0 0 1 ≤ 503 / 630 := by
    rw [zeta_def]
    have hcongr : ∫ y in (0 : ℝ)..1, y ^ 0 * Real.exp (-0 * y - 1 * y ^ 2) =
        ∫ y in (0 : ℝ)..1, Real.exp (-y ^ 2) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp
    have hpoly : ∫ y in (0 : ℝ)..1, (1 - y ^ 2 + y ^ 4 / 2 + (2 / 9 : ℝ) * y ^ 6) = 503 / 630 := by
      have hi0 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun y : ℝ ↦ y ^ 2) volume 0 1 :=
        (continuous_pow 2).intervalIntegrable 0 1
      have hi4 : IntervalIntegrable (fun y : ℝ ↦ y ^ 4 / 2) volume 0 1 :=
        ((continuous_pow 4).div_const 2).intervalIntegrable 0 1
      have hi6 : IntervalIntegrable (fun y : ℝ ↦ (2 / 9 : ℝ) * y ^ 6) volume 0 1 :=
        (continuous_const.mul (continuous_pow 6)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add ((hi0.sub hi2).add hi4) hi6,
        intervalIntegral.integral_add (hi0.sub hi2) hi4,
        intervalIntegral.integral_sub hi0 hi2,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow, integral_pow]
      norm_num
    rw [hcongr, ← hpoly]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-y ^ 2)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun y : ℝ ↦
        1 - y ^ 2 + y ^ 4 / 2 + (2 / 9 : ℝ) * y ^ 6).intervalIntegrable 0 1)
      fun y hy ↦ ?_
    have hbound := Real.exp_bound (x := -y ^ 2)
      (by rw [abs_neg, abs_of_nonneg (sq_nonneg y)]; nlinarith [hy.1, hy.2])
      (n := 3) (by norm_num)
    have hsum : (∑ m ∈ Finset.range 3, (-y ^ 2) ^ m / (m.factorial : ℝ)) =
        1 - y ^ 2 + y ^ 4 / 2 := by
      simp [Finset.sum_range_succ]
      ring
    rw [hsum] at hbound
    have herr : |-y ^ 2| ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) /
        ((Nat.factorial 3 : ℕ) * (3 : ℕ))) = (2 / 9 : ℝ) * y ^ 6 := by
      rw [abs_neg, abs_of_nonneg (sq_nonneg y)]
      norm_num
      ring
    rw [herr] at hbound
    linarith [(le_abs_self _).trans hbound]
  rw [lt_div_iff₀ hz0_pos]
  nlinarith

private lemma l1_lower_bound_on_boundary {l₁' l₂' : ℝ}
    (hl₁' : 0 < l₁') (hl₂'0 : 0 < l₂') (hl₂'1 : l₂' ≤ 1)
    (h1 : zeta 1 l₁' l₂' / zeta 0 l₁' l₂' = zeta 1 0 1 / zeta 0 0 1) :
    Real.exp (-l₁' * (zeta 1 0 1 / zeta 0 0 1)) *
        (zeta 1 0 1 / zeta 0 0 1) * Real.exp (-1) * (1 - l₂') ≤ l₁' := by
  set α₁ : ℝ := zeta 1 0 1 / zeta 0 0 1
  have hα₁_pos : 0 < α₁ := div_pos (zeta_pos 1 0 1) (zeta_pos 0 0 1)
  have hα₁_lt : α₁ < 1 / 2 := div_zeta_zero_left_one_lt_half one_pos
  have hint_prime : ∫ y in (0 : ℝ)..1, (y - α₁) * Real.exp (-l₁' * y - l₂' * y ^ 2) = 0 := by
    have hfun : (fun y : ℝ ↦ (y - α₁) * Real.exp (-l₁' * y - l₂' * y ^ 2)) =
        fun y : ℝ ↦ y ^ 1 * Real.exp (-l₁' * y - l₂' * y ^ 2) -
          α₁ * (y ^ 0 * Real.exp (-l₁' * y - l₂' * y ^ 2)) := by
      ext y; ring
    rw [hfun, intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, ← zeta_def, ← zeta_def]
    have hz0 := (zeta_pos 0 l₁' l₂').ne'
    have hmul : zeta 1 l₁' l₂' = α₁ * zeta 0 l₁' l₂' := (div_eq_iff hz0).mp h1
    linarith
  have hint_base : ∫ y in (0 : ℝ)..1, (y - α₁) * Real.exp (-y ^ 2) = 0 := by
    have hfun : (fun y : ℝ ↦ (y - α₁) * Real.exp (-y ^ 2)) =
        fun y : ℝ ↦ y ^ 1 * Real.exp (-0 * y - 1 * y ^ 2) -
          α₁ * (y ^ 0 * Real.exp (-0 * y - 1 * y ^ 2)) := by
      ext y; simp; ring
    rw [hfun, intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, ← zeta_def, ← zeta_def]
    have hz0 := (zeta_pos 0 0 1).ne'
    have hmul : zeta 1 0 1 = α₁ * zeta 0 0 1 := (div_eq_iff hz0).mp rfl
    linarith
  set W : ℝ := ∫ y in (0 : ℝ)..1, (y - α₁) ^ 2 * Real.exp (-l₂' * y ^ 2)
  have hW_pos : 0 < W := by
    refine intervalIntegral.integral_pos zero_lt_one
      (by fun_prop : Continuous _).continuousOn
      (fun y _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) ?_
    refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact mul_pos (sq_pos_of_ne_zero (by linarith)) (Real.exp_pos _)
  have hsplit : Real.exp (-l₁' * α₁) *
        ∫ y in (0 : ℝ)..1, (y - α₁) * Real.exp (-l₂' * y ^ 2) =
      ∫ y in (0 : ℝ)..1,
        (y - α₁) * (Real.exp (-l₁' * α₁) - Real.exp (-l₁' * y)) * Real.exp (-l₂' * y ^ 2) := by
    have h1 : ∫ y in (0 : ℝ)..1,
        (y - α₁) * (Real.exp (-l₁' * α₁) - Real.exp (-l₁' * y)) * Real.exp (-l₂' * y ^ 2) =
        ∫ y in (0 : ℝ)..1,
          (Real.exp (-l₁' * α₁) * ((y - α₁) * Real.exp (-l₂' * y ^ 2)) -
            (y - α₁) * Real.exp (-l₁' * y - l₂' * y ^ 2)) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hexp : Real.exp (-l₁' * y - l₂' * y ^ 2) =
          Real.exp (-l₁' * y) * Real.exp (-l₂' * y ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    rw [h1, intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, hint_prime, sub_zero]
  have hupper : ∫ y in (0 : ℝ)..1,
      (y - α₁) * (Real.exp (-l₁' * α₁) - Real.exp (-l₁' * y)) * Real.exp (-l₂' * y ^ 2) ≤
      l₁' * W := by
    dsimp only [W]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1) fun y hy ↦ ?_
    have hexp_diff : |Real.exp (-l₁' * α₁) - Real.exp (-l₁' * y)| ≤ l₁' * |y - α₁| := by
      have h := abs_exp_neg_sub_exp_neg_le (mul_nonneg hl₁'.le hα₁_pos.le)
        (mul_nonneg hl₁'.le hy.1)
      have halg : |l₁' * α₁ - l₁' * y| = l₁' * |y - α₁| := by
        rw [← mul_sub, abs_mul, abs_of_pos hl₁', abs_sub_comm]
      simpa only [neg_mul] using h.trans_eq halg
    have hle1 : (y - α₁) * (Real.exp (-l₁' * α₁) - Real.exp (-l₁' * y)) ≤
        l₁' * (y - α₁) ^ 2 := by
      calc (y - α₁) * (Real.exp (-l₁' * α₁) - Real.exp (-l₁' * y))
          ≤ |(y - α₁) * (Real.exp (-l₁' * α₁) - Real.exp (-l₁' * y))| := le_abs_self _
        _ = |y - α₁| * |Real.exp (-l₁' * α₁) - Real.exp (-l₁' * y)| := abs_mul _ _
        _ ≤ |y - α₁| * (l₁' * |y - α₁|) := mul_le_mul_of_nonneg_left hexp_diff (abs_nonneg _)
        _ = l₁' * (y - α₁) ^ 2 := by rw [← sq_abs (y - α₁)]; ring
    have hmul := mul_le_mul_of_nonneg_right hle1 (Real.exp_pos (-l₂' * y ^ 2)).le
    linarith
  have hlower : (1 - l₂') * α₁ * Real.exp (-1) * W ≤
      ∫ y in (0 : ℝ)..1, (y - α₁) * Real.exp (-l₂' * y ^ 2) := by
    have hdiff : ∫ y in (0 : ℝ)..1, (y - α₁) * Real.exp (-l₂' * y ^ 2) =
        ∫ y in (0 : ℝ)..1,
          (y - α₁) * Real.exp (-y ^ 2) *
            (Real.exp ((1 - l₂') * y ^ 2) - Real.exp ((1 - l₂') * α₁ ^ 2)) := by
      have h1 : ∫ y in (0 : ℝ)..1,
          (y - α₁) * Real.exp (-y ^ 2) *
            (Real.exp ((1 - l₂') * y ^ 2) - Real.exp ((1 - l₂') * α₁ ^ 2)) =
          ∫ y in (0 : ℝ)..1,
            ((y - α₁) * Real.exp (-l₂' * y ^ 2) -
              Real.exp ((1 - l₂') * α₁ ^ 2) * ((y - α₁) * Real.exp (-y ^ 2))) := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        have hexp : Real.exp (-y ^ 2) * Real.exp ((1 - l₂') * y ^ 2) =
            Real.exp (-l₂' * y ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc (y - α₁) * Real.exp (-y ^ 2) *
              (Real.exp ((1 - l₂') * y ^ 2) - Real.exp ((1 - l₂') * α₁ ^ 2))
            = (y - α₁) * (Real.exp (-y ^ 2) * Real.exp ((1 - l₂') * y ^ 2)) -
                Real.exp ((1 - l₂') * α₁ ^ 2) * ((y - α₁) * Real.exp (-y ^ 2)) := by ring
          _ = (y - α₁) * Real.exp (-l₂' * y ^ 2) -
                Real.exp ((1 - l₂') * α₁ ^ 2) * ((y - α₁) * Real.exp (-y ^ 2)) := by rw [hexp]
      rw [h1, intervalIntegral.integral_sub
          ((by fun_prop : Continuous _).intervalIntegrable 0 1)
          ((by fun_prop : Continuous _).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, hint_base, mul_zero, sub_zero]
    rw [hdiff]
    dsimp only [W]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1) fun y hy ↦ ?_
    have hpt1 : (1 - l₂') * (y - α₁) ^ 2 * (y + α₁) ≤
        (y - α₁) * (Real.exp ((1 - l₂') * y ^ 2) - Real.exp ((1 - l₂') * α₁ ^ 2)) := by
      rcases le_total α₁ y with hyα | hαy
      · have hsq : α₁ ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith [hα₁_pos]) hyα
        have hexp := exp_sub_exp_ge_of_le (sub_nonneg.mpr hl₂'1) (sq_nonneg α₁) hsq
        have hmul := mul_le_mul_of_nonneg_left hexp (sub_nonneg.mpr hyα)
        have halg : (y - α₁) * ((1 - l₂') * (y ^ 2 - α₁ ^ 2)) =
            (1 - l₂') * (y - α₁) ^ 2 * (y + α₁) := by ring
        linarith
      · have hsq : y ^ 2 ≤ α₁ ^ 2 := sq_le_sq' (by linarith [hy.1, hα₁_pos]) hαy
        have hexp := exp_sub_exp_ge_of_le (sub_nonneg.mpr hl₂'1) (sq_nonneg y) hsq
        have hmul := mul_le_mul_of_nonneg_left hexp (sub_nonneg.mpr hαy)
        have halg1 : (α₁ - y) * ((1 - l₂') * (α₁ ^ 2 - y ^ 2)) =
            (1 - l₂') * (y - α₁) ^ 2 * (y + α₁) := by ring
        have halg2 : (α₁ - y) *
            (Real.exp ((1 - l₂') * α₁ ^ 2) - Real.exp ((1 - l₂') * y ^ 2)) =
            (y - α₁) *
            (Real.exp ((1 - l₂') * y ^ 2) - Real.exp ((1 - l₂') * α₁ ^ 2)) := by ring
        linarith
    have hpt2 : (1 - l₂') * α₁ * Real.exp (-1) * ((y - α₁) ^ 2 * Real.exp (-l₂' * y ^ 2)) ≤
        (1 - l₂') * (y - α₁) ^ 2 * (y + α₁) * Real.exp (-y ^ 2) := by
      have hexp1 : Real.exp (-1) ≤ Real.exp (-y ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hy.1, hy.2])
      have hexp2 : Real.exp (-l₂' * y ^ 2) ≤ 1 := by
        rw [neg_mul]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl₂'0.le (sq_nonneg y)))
      have hya : α₁ ≤ y + α₁ := le_add_of_nonneg_left hy.1
      have hnonneg_sq : 0 ≤ (1 - l₂') * (y - α₁) ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hl₂'1) (sq_nonneg _)
      have h1 : α₁ * Real.exp (-1) * Real.exp (-l₂' * y ^ 2) ≤ (y + α₁) * Real.exp (-y ^ 2) := by
        calc α₁ * Real.exp (-1) * Real.exp (-l₂' * y ^ 2)
            ≤ α₁ * Real.exp (-1) * 1 :=
              mul_le_mul_of_nonneg_left hexp2 (mul_nonneg hα₁_pos.le (Real.exp_pos _).le)
          _ = α₁ * Real.exp (-1) := mul_one _
          _ ≤ (y + α₁) * Real.exp (-y ^ 2) :=
              mul_le_mul hya hexp1 (Real.exp_pos _).le (by linarith [hy.1, hα₁_pos])
      calc (1 - l₂') * α₁ * Real.exp (-1) * ((y - α₁) ^ 2 * Real.exp (-l₂' * y ^ 2))
          = ((1 - l₂') * (y - α₁) ^ 2) * (α₁ * Real.exp (-1) * Real.exp (-l₂' * y ^ 2)) := by ring
        _ ≤ ((1 - l₂') * (y - α₁) ^ 2) * ((y + α₁) * Real.exp (-y ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hnonneg_sq
        _ = (1 - l₂') * (y - α₁) ^ 2 * (y + α₁) * Real.exp (-y ^ 2) := by ring
    have hpt3 : (1 - l₂') * (y - α₁) ^ 2 * (y + α₁) * Real.exp (-y ^ 2) ≤
        (y - α₁) * Real.exp (-y ^ 2) *
          (Real.exp ((1 - l₂') * y ^ 2) - Real.exp ((1 - l₂') * α₁ ^ 2)) := by
      have hmul := mul_le_mul_of_nonneg_right hpt1 (Real.exp_pos (-y ^ 2)).le
      linarith
    exact hpt2.trans hpt3
  have hcomb : Real.exp (-l₁' * α₁) * ((1 - l₂') * α₁ * Real.exp (-1) * W) ≤ l₁' * W := by
    have h1 := mul_le_mul_of_nonneg_left hlower (Real.exp_pos (-l₁' * α₁)).le
    linarith
  have hdiv : Real.exp (-l₁' * α₁) * α₁ * Real.exp (-1) * (1 - l₂') * W ≤ l₁' * W := by
    linarith
  exact le_of_mul_le_mul_right hdiv hW_pos

end BoundaryBounds

/-! ### Counterexample 1 & Repaired Formulation: High-SNR boundary -/

section Counterexample1

private lemma div_zeta_zero_left_two_lt_one_third :
    zeta 2 0 1 / zeta 0 0 1 < 1 / 3 := by
  have hz0_pos : 0 < zeta 0 0 1 := zeta_pos 0 0 1
  rw [div_lt_iff₀ hz0_pos]
  have hdiff : (1 / 3 : ℝ) * zeta 0 0 1 - zeta 2 0 1 =
      ∫ y in (0 : ℝ)..1, (1 / 3 - y ^ 2) * (Real.exp (-y ^ 2) - Real.exp (-1 / 3)) := by
    have hi1 : IntervalIntegrable (fun y : ℝ ↦ (1 / 3 - y ^ 2) * Real.exp (-y ^ 2))
        volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun y : ℝ ↦ (1 / 3 - y ^ 2) * Real.exp (-1 / 3))
        volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hcongr : ∫ y in (0 : ℝ)..1,
        (1 / 3 - y ^ 2) * (Real.exp (-y ^ 2) - Real.exp (-1 / 3)) =
        ∫ y in (0 : ℝ)..1,
          ((1 / 3 - y ^ 2) * Real.exp (-y ^ 2) - (1 / 3 - y ^ 2) * Real.exp (-1 / 3)) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      ring
    have hint1 : ∫ y in (0 : ℝ)..1, (1 / 3 - y ^ 2) * Real.exp (-y ^ 2) =
        (1 / 3 : ℝ) * zeta 0 0 1 - zeta 2 0 1 := by
      have hfun : (fun y : ℝ ↦ (1 / 3 - y ^ 2) * Real.exp (-y ^ 2)) =
          fun y : ℝ ↦ (1 / 3 : ℝ) * (y ^ 0 * Real.exp (-0 * y - 1 * y ^ 2)) -
            y ^ 2 * Real.exp (-0 * y - 1 * y ^ 2) := by
        ext y; simp; ring
      rw [hfun, intervalIntegral.integral_sub
          ((by fun_prop : Continuous _).intervalIntegrable 0 1)
          ((by fun_prop : Continuous _).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, ← zeta_def, ← zeta_def]
    have hint2 : ∫ y in (0 : ℝ)..1, (1 / 3 - y ^ 2) * Real.exp (-1 / 3) = 0 := by
      have hfun : (fun y : ℝ ↦ (1 / 3 - y ^ 2) * Real.exp (-1 / 3)) =
          fun y : ℝ ↦ Real.exp (-1 / 3) * (1 / 3 - y ^ 2) := by
        ext y; ring
      rw [hfun, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const
          ((continuous_pow 2).intervalIntegrable 0 1),
        intervalIntegral.integral_const, smul_eq_mul, integral_pow]
      norm_num
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2, hint1, hint2, sub_zero]
  have hpos : 0 < (1 / 3 : ℝ) * zeta 0 0 1 - zeta 2 0 1 := by
    rw [hdiff]
    refine intervalIntegral.integral_pos zero_lt_one
      (by fun_prop : Continuous _).continuousOn (fun y _ ↦ ?_) ?_
    · rcases le_total (y ^ 2) (1 / 3) with hy | hy
      · exact mul_nonneg (sub_nonneg.mpr hy)
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy)
          (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      exact mul_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num)))
  linarith

/-- Counterexample 1 (boundary between single-second-moment and dual-multiplier high-SNR regimes):
at `α₁ = zeta 1 0 1 / zeta 0 0 1` and `α₂ = zeta 2 0 1 / zeta 0 0 1`:
1. `0 < α₁ < 1 / 2` and `0 < α₂ < 1 / 3` (so `(α₁, α₂) ∈ (0, 1)²` fails the inactive regime);
2. `l₂^* = 1 > 0` solves the single-second-moment equation, yet fails the strict inequality
   `1 - Real.exp (-1) < 2 * Real.sqrt (Real.pi * 1) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * 1)))`;
3. the single-first-moment strict inequality fails for every `l₁ ≠ 0` solving its equation;
4. no strictly positive pair `(l₁', l₂') ∈ (0, ∞)²` matches `(α₁, α₂)` or satisfies the
   dual-multiplier equations (with either the compiled or repaired second-moment equation). -/
theorem theorem_1_case4_boundary_counterexample :
    let α₁ := zeta 1 0 1 / zeta 0 0 1
    let α₂ := zeta 2 0 1 / zeta 0 0 1
    (0 < α₁ ∧ α₁ < 1 / 2 ∧ 0 < α₂ ∧ α₂ < 1 / 3) ∧
      ((2 * Real.sqrt (Real.pi * 1) * ((2 * 1)⁻¹ - α₂) *
          (1 / 2 - gaussianQ (Real.sqrt (2 * 1))) = Real.exp (-1)) ∧
        ¬ (1 - Real.exp (-1) <
          2 * Real.sqrt (Real.pi * 1) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * 1))))) ∧
      (∀ l₁ : ℝ, l₁ ≠ 0 →
        1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) = α₁ →
        ¬ (2 / l₁ ^ 2 - Real.exp (-l₁) * (1 + 2 / l₁) / (1 - Real.exp (-l₁)) < α₂)) ∧
      (∀ l₁' l₂' : ℝ, 0 < l₁' → 0 < l₂' →
        ¬ (zeta 1 l₁' l₂' / zeta 0 l₁' l₂' = α₁ ∧
          zeta 2 l₁' l₂' / zeta 0 l₁' l₂' = α₂)) ∧
      (∀ l₁' l₂' : ℝ, 0 < l₁' → 0 < l₂' →
        ¬ ((Real.sqrt (Real.pi * l₂') * Real.exp (l₁' ^ 2 / (4 * l₂')) *
              (2 * α₁ + l₁' / l₂') *
              (gaussianQ (l₁' / Real.sqrt (2 * l₂')) -
                gaussianQ ((l₁' + 2 * l₂') / Real.sqrt (2 * l₂'))) =
              1 - Real.exp (-(l₁' + l₂'))) ∧
            (Real.sqrt (Real.pi / l₂') * Real.exp (l₁' ^ 2 / (4 * l₂')) *
              (α₂ - (l₂' - l₁' ^ 2) / (2 * l₂' ^ 2)) *
              (gaussianQ (l₁' / Real.sqrt (2 * l₂')) -
                gaussianQ ((l₁' + 2 * l₂') / Real.sqrt (2 * l₂'))) =
              (2 * l₂')⁻¹ * Real.exp (-(l₁' + l₂')) * (l₁' / l₂' - 1) -
                l₁' / (2 * l₂' ^ 2)))) ∧
      (∀ l₁' l₂' : ℝ, 0 < l₁' → 0 < l₂' →
        ¬ ((Real.sqrt (Real.pi * l₂') * Real.exp (l₁' ^ 2 / (4 * l₂')) *
              (2 * α₁ + l₁' / l₂') *
              (gaussianQ (l₁' / Real.sqrt (2 * l₂')) -
                gaussianQ ((l₁' + 2 * l₂') / Real.sqrt (2 * l₂'))) =
              1 - Real.exp (-(l₁' + l₂'))) ∧
            (Real.sqrt (Real.pi / l₂') * Real.exp (l₁' ^ 2 / (4 * l₂')) *
              (α₂ - (2 * l₂' + l₁' ^ 2) / (4 * l₂' ^ 2)) *
              (gaussianQ (l₁' / Real.sqrt (2 * l₂')) -
                gaussianQ ((l₁' + 2 * l₂') / Real.sqrt (2 * l₂'))) =
              (2 * l₂')⁻¹ * Real.exp (-(l₁' + l₂')) * (l₁' / (2 * l₂') - 1) -
                l₁' / (4 * l₂' ^ 2)))) := by
  dsimp only
  set α₁ : ℝ := zeta 1 0 1 / zeta 0 0 1
  set α₂ : ℝ := zeta 2 0 1 / zeta 0 0 1
  have hbounds : 0 < α₁ ∧ α₁ < 1 / 2 ∧ 0 < α₂ ∧ α₂ < 1 / 3 :=
    ⟨div_pos (zeta_pos 1 0 1) (zeta_pos 0 0 1), div_zeta_zero_left_one_lt_half one_pos,
      div_pos (zeta_pos 2 0 1) (zeta_pos 0 0 1), div_zeta_zero_left_two_lt_one_third⟩
  have hα₁_pos : 0 < α₁ := hbounds.1
  have hcase3 : (2 * Real.sqrt (Real.pi * 1) * ((2 * 1)⁻¹ - α₂) *
      (1 / 2 - gaussianQ (Real.sqrt (2 * 1))) = Real.exp (-1)) ∧
      ¬ (1 - Real.exp (-1) <
        2 * Real.sqrt (Real.pi * 1) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * 1)))) := by
    refine ⟨(div_zeta_zero_left_two_eq_iff one_pos α₂).mp rfl, ?_⟩
    rw [← div_zeta_zero_left_one_lt_iff one_pos α₁]
    exact lt_irrefl α₁
  have hcase2 : ∀ l₁ : ℝ, l₁ ≠ 0 →
      1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) = α₁ →
      ¬ (2 / l₁ ^ 2 - Real.exp (-l₁) * (1 + 2 / l₁) / (1 - Real.exp (-l₁)) < α₂) := by
    intro l₁ hl₁ h1 hlt
    rw [← div_zeta_zero_right_one hl₁] at h1
    rw [← div_zeta_zero_right_two hl₁] at hlt
    have hj := jeffreys_zeta_nonneg 0 1 l₁ 0
    change 0 ≤ (0 - l₁) * (zeta 1 l₁ 0 / zeta 0 l₁ 0 - α₁) +
      (1 - 0) * (zeta 2 l₁ 0 / zeta 0 l₁ 0 - α₂) at hj
    rw [h1, sub_self, mul_zero, zero_add, sub_zero, one_mul] at hj
    linarith
  have hno_match : ∀ l₁' l₂' : ℝ, 0 < l₁' → 0 < l₂' →
      ¬ (zeta 1 l₁' l₂' / zeta 0 l₁' l₂' = α₁ ∧ zeta 2 l₁' l₂' / zeta 0 l₁' l₂' = α₂) := by
    rintro l₁' l₂' hl₁' _ ⟨h1, h2⟩
    have hinj := zeta_ratios_inj h1 h2
    linarith
  have hno_paper : ∀ l₁' l₂' : ℝ, 0 < l₁' → 0 < l₂' →
      ¬ ((Real.sqrt (Real.pi * l₂') * Real.exp (l₁' ^ 2 / (4 * l₂')) *
            (2 * α₁ + l₁' / l₂') *
            (gaussianQ (l₁' / Real.sqrt (2 * l₂')) -
              gaussianQ ((l₁' + 2 * l₂') / Real.sqrt (2 * l₂'))) =
            1 - Real.exp (-(l₁' + l₂'))) ∧
          (Real.sqrt (Real.pi / l₂') * Real.exp (l₁' ^ 2 / (4 * l₂')) *
            (α₂ - (l₂' - l₁' ^ 2) / (2 * l₂' ^ 2)) *
            (gaussianQ (l₁' / Real.sqrt (2 * l₂')) -
              gaussianQ ((l₁' + 2 * l₂') / Real.sqrt (2 * l₂'))) =
            (2 * l₂')⁻¹ * Real.exp (-(l₁' + l₂')) * (l₁' / l₂' - 1) -
              l₁' / (2 * l₂' ^ 2))) := by
    rintro l₁' l₂' hl₁' hl₂' ⟨heq1, heq2⟩
    have hm1 : zeta 1 l₁' l₂' / zeta 0 l₁' l₂' = α₁ :=
      (div_zeta_one_eq_iff l₁' hl₂' α₁).mpr heq1
    have hsub := case4SecondEqPaper_sub_eq l₁' hl₂' α₂
    rw [heq2, sub_self, hm1] at hsub
    have hm2_eq : zeta 2 l₁' l₂' / zeta 0 l₁' l₂' - α₂ =
        (l₁' / l₂') ^ 2 + l₁' / (2 * l₂') * α₁ := by
      have hz0 := (zeta_pos 0 l₁' l₂').ne'
      have h0 : α₂ - zeta 2 l₁' l₂' / zeta 0 l₁' l₂' + l₁' ^ 2 / l₂' ^ 2 +
          l₁' / (2 * l₂') * α₁ = 0 :=
        (mul_eq_zero.mp hsub.symm).resolve_right hz0
      linear_combination -h0
    have hm2_pos : 0 < zeta 2 l₁' l₂' / zeta 0 l₁' l₂' - α₂ := by
      rw [hm2_eq]
      have h1_pos : 0 < l₁' / (2 * l₂') * α₁ :=
        mul_pos (div_pos hl₁' (by positivity)) hα₁_pos
      nlinarith [sq_nonneg (l₁' / l₂')]
    have hj := jeffreys_zeta_pos (l₁ := 0) (l₂ := 1) (l₁' := l₁') (l₂' := l₂')
      (Or.inl hl₁'.ne')
    change 0 < (0 - l₁') * (zeta 1 l₁' l₂' / zeta 0 l₁' l₂' - α₁) +
      (1 - l₂') * (zeta 2 l₁' l₂' / zeta 0 l₁' l₂' - α₂) at hj
    rw [hm1, sub_self, mul_zero, zero_add] at hj
    have hl₂'_lt : l₂' < 1 := by
      by_contra hge
      rw [not_lt] at hge
      have hnonpos : (1 - l₂') * (zeta 2 l₁' l₂' / zeta 0 l₁' l₂' - α₂) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) hm2_pos.le
      linarith
    have hm2_le : zeta 2 l₁' l₂' / zeta 0 l₁' l₂' - α₂ ≤ (1 - l₂') / 64 :=
      second_moment_diff_le_of_first_moment_eq hm1 (sub_pos.mp hm2_pos)
    have hinv_ge : 1 ≤ 1 / l₂' := (one_le_div hl₂').mpr hl₂'_lt.le
    have hm2_ge : l₁' ^ 2 + (α₁ / 2) * l₁' ≤ zeta 2 l₁' l₂' / zeta 0 l₁' l₂' - α₂ := by
      rw [hm2_eq]
      have hsq : l₁' ^ 2 ≤ (l₁' / l₂') ^ 2 := by
        have hle : l₁' ≤ l₁' / l₂' := by
          calc l₁' = l₁' * 1 := (mul_one l₁').symm
            _ ≤ l₁' * (1 / l₂') := mul_le_mul_of_nonneg_left hinv_ge hl₁'.le
            _ = l₁' / l₂' := by ring
        exact sq_le_sq' (by linarith) hle
      have hlin : (α₁ / 2) * l₁' ≤ l₁' / (2 * l₂') * α₁ := by
        calc (α₁ / 2) * l₁' = (α₁ / 2) * (l₁' * 1) := by ring
          _ ≤ (α₁ / 2) * (l₁' * (1 / l₂')) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_ge hl₁'.le)
                (by positivity)
          _ = l₁' / (2 * l₂') * α₁ := by ring
      linarith
    rcases le_total (1 / 4) l₁' with hl₁'_ge | hl₁'_le
    · have h16 : (1 / 16 : ℝ) ≤ zeta 2 l₁' l₂' / zeta 0 l₁' l₂' - α₂ := by
        have hlin : 0 ≤ (α₁ / 2) * l₁' := mul_nonneg (by positivity) hl₁'.le
        nlinarith
      have h64 : (1 - l₂') / 64 ≤ 1 / 64 := by linarith
      linarith
    · have hl₁_low := l1_lower_bound_on_boundary hl₁' hl₂' hl₂'_lt.le hm1
      have hexp1 : (7 / 8 : ℝ) ≤ Real.exp (-(l₁' * α₁)) := by
        have h1 : l₁' * α₁ ≤ 1 / 8 := by nlinarith
        linarith [Real.add_one_le_exp (-(l₁' * α₁))]
      have hexp2 : (9 / 25 : ℝ) ≤ Real.exp (-1) := by
        have hlt := Real.exp_one_lt_d9
        rw [Real.exp_neg]
        exact (le_inv_comm₀ (by norm_num) (Real.exp_pos 1)).mpr (by linarith)
      have hα₁_gt : (1 / 3 : ℝ) < α₁ := alpha1_zero_one_gt_one_third
      have hl₁'_ge2 : (21 / 200 : ℝ) * (1 - l₂') ≤ l₁' := by
        have hexp_pos : 0 ≤ Real.exp (-(l₁' * α₁)) := (Real.exp_pos _).le
        have hprod : (21 / 200 : ℝ) ≤ Real.exp (-(l₁' * α₁)) * α₁ * Real.exp (-1) := by
          calc (21 / 200 : ℝ) = (7 / 8) * (1 / 3) * (9 / 25) := by norm_num
            _ ≤ Real.exp (-(l₁' * α₁)) * α₁ * Real.exp (-1) := by
                refine mul_le_mul (mul_le_mul hexp1 hα₁_gt.le (by norm_num) hexp_pos)
                  hexp2 (by norm_num) (mul_nonneg hexp_pos hα₁_pos.le)
        rw [← neg_mul] at hprod
        have hmul := mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr hl₂'_lt.le)
        linarith
      have hlow2 : (7 / 400 : ℝ) * (1 - l₂') ≤ (α₁ / 2) * l₁' := by
        have h1 : (1 / 6 : ℝ) ≤ α₁ / 2 := by linarith
        calc (7 / 400 : ℝ) * (1 - l₂') = (1 / 6) * ((21 / 200 : ℝ) * (1 - l₂')) := by ring
          _ ≤ (α₁ / 2) * l₁' := mul_le_mul h1 hl₁'_ge2 (by positivity) (by positivity)
      have hsq_nn : 0 ≤ l₁' ^ 2 := sq_nonneg l₁'
      have hstrict : (1 - l₂') / 64 < (7 / 400 : ℝ) * (1 - l₂') := by linarith
      linarith
  have hno_repaired : ∀ l₁' l₂' : ℝ, 0 < l₁' → 0 < l₂' →
      ¬ ((Real.sqrt (Real.pi * l₂') * Real.exp (l₁' ^ 2 / (4 * l₂')) *
            (2 * α₁ + l₁' / l₂') *
            (gaussianQ (l₁' / Real.sqrt (2 * l₂')) -
              gaussianQ ((l₁' + 2 * l₂') / Real.sqrt (2 * l₂'))) =
            1 - Real.exp (-(l₁' + l₂'))) ∧
          (Real.sqrt (Real.pi / l₂') * Real.exp (l₁' ^ 2 / (4 * l₂')) *
            (α₂ - (2 * l₂' + l₁' ^ 2) / (4 * l₂' ^ 2)) *
            (gaussianQ (l₁' / Real.sqrt (2 * l₂')) -
              gaussianQ ((l₁' + 2 * l₂') / Real.sqrt (2 * l₂'))) =
            (2 * l₂')⁻¹ * Real.exp (-(l₁' + l₂')) * (l₁' / (2 * l₂') - 1) -
              l₁' / (4 * l₂' ^ 2))) := by
    rintro l₁' l₂' hl₁' hl₂' ⟨heq1, heq2⟩
    exact hno_match l₁' l₂' hl₁' hl₂'
      ⟨(div_zeta_one_eq_iff l₁' hl₂' α₁).mpr heq1,
       (div_zeta_two_eq_iff l₁' hl₂' α₂).mpr heq2⟩
  exact ⟨hbounds, hcase3, hcase2, hno_match, hno_paper, hno_repaired⟩

/-- Repaired formulation at the boundary `α₁ = zeta 1 0 1 / zeta 0 0 1`,
`α₂ = zeta 2 0 1 / zeta 0 0 1`: relaxing the strict inequality in the single-second-moment regime
to `≤` includes `l₂^* = 1 > 0` and makes `(0, 1)` the unique KKT multiplier pair in `[0, ∞)²`. -/
theorem theorem_1_case3_boundary_repaired :
    let α₁ := zeta 1 0 1 / zeta 0 0 1
    let α₂ := zeta 2 0 1 / zeta 0 0 1
    (2 * Real.sqrt (Real.pi * 1) * ((2 * 1)⁻¹ - α₂) *
        (1 / 2 - gaussianQ (Real.sqrt (2 * 1))) = Real.exp (-1)) ∧
      (1 - Real.exp (-1) ≤
        2 * Real.sqrt (Real.pi * 1) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * 1)))) ∧
      (∀ l₁ l₂ : ℝ, 0 ≤ l₁ → 0 ≤ l₂ →
        zeta 1 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₁ →
        zeta 2 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₂ →
        l₁ * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂ - α₁) = 0 →
        l₂ * (zeta 2 l₁ l₂ / zeta 0 l₁ l₂ - α₂) = 0 →
        l₁ = 0 ∧ l₂ = 1) := by
  dsimp only
  set α₁ : ℝ := zeta 1 0 1 / zeta 0 0 1
  set α₂ : ℝ := zeta 2 0 1 / zeta 0 0 1
  refine ⟨(div_zeta_zero_left_two_eq_iff one_pos α₂).mp rfl,
    (div_zeta_zero_left_one_le_iff one_pos α₁).mp le_rfl, ?_⟩
  intro l₁ l₂ hl₁ hl₂ h1 h2 hcs1 hcs2
  exact kkt_multipliers_unique le_rfl zero_le_one le_rfl le_rfl (by simp) (by simp)
    hl₁ hl₂ h1 h2 hcs1 hcs2

end Counterexample1

/-! ### Counterexample 2 & Repaired Formulation: Dual-multiplier second-moment equation -/

section Counterexample2

/-- Counterexample 2 (dual-multiplier second-moment equation): at `(l₁, l₂) = (2, 1) ∈ (0, ∞)²`,
`α₁ = zeta 1 2 1 / zeta 0 2 1`, `α₂ = zeta 2 2 1 / zeta 0 2 1`:
1. `0 < α₁ < 1 / 2` and `0 < α₂ < 1 / 3` (standing assumptions `(α₁, α₂) ∈ (0, 1)²`);
2. both single-multiplier regimes fail for every candidate multiplier;
3. `(2, 1)` solves the dual-multiplier first-moment equation and repaired second-moment equation;
4. the compiled dual-multiplier second-moment equation fails at `(2, 1)` with exact discrepancy
   `3 * zeta 0 2 1 + (1 - Real.exp (-3)) / 2 > 0`. -/
theorem theorem_1_case4_eq2_counterexample :
    let α₁ := zeta 1 2 1 / zeta 0 2 1
    let α₂ := zeta 2 2 1 / zeta 0 2 1
    (0 < α₁ ∧ α₁ < 1 / 2 ∧ 0 < α₂ ∧ α₂ < 1 / 3) ∧
      (∀ l₁ : ℝ, l₁ ≠ 0 →
        1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) = α₁ →
        ¬ (2 / l₁ ^ 2 - Real.exp (-l₁) * (1 + 2 / l₁) / (1 - Real.exp (-l₁)) < α₂)) ∧
      (∀ l₂ : ℝ, 0 < l₂ →
        2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - α₂) *
          (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) = Real.exp (-l₂) →
        ¬ (1 - Real.exp (-l₂) <
          2 * Real.sqrt (Real.pi * l₂) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))))) ∧
      ((Real.sqrt (Real.pi * 1) * Real.exp (2 ^ 2 / (4 * 1)) * (2 * α₁ + 2 / 1) *
          (gaussianQ (2 / Real.sqrt (2 * 1)) -
            gaussianQ ((2 + 2 * 1) / Real.sqrt (2 * 1))) =
          1 - Real.exp (-(2 + 1))) ∧
        (Real.sqrt (Real.pi / 1) * Real.exp (2 ^ 2 / (4 * 1)) *
          (α₂ - (2 * 1 + 2 ^ 2) / (4 * 1 ^ 2)) *
          (gaussianQ (2 / Real.sqrt (2 * 1)) -
            gaussianQ ((2 + 2 * 1) / Real.sqrt (2 * 1))) =
          (2 * 1)⁻¹ * Real.exp (-(2 + 1)) * (2 / (2 * 1) - 1) - 2 / (4 * 1 ^ 2))) ∧
      ((Real.sqrt (Real.pi / 1) * Real.exp (2 ^ 2 / (4 * 1)) *
          (α₂ - (1 - 2 ^ 2) / (2 * 1 ^ 2)) *
          (gaussianQ (2 / Real.sqrt (2 * 1)) -
            gaussianQ ((2 + 2 * 1) / Real.sqrt (2 * 1))) ≠
          (2 * 1)⁻¹ * Real.exp (-(2 + 1)) * (2 / 1 - 1) - 2 / (2 * 1 ^ 2)) ∧
        (Real.sqrt (Real.pi / 1) * Real.exp (2 ^ 2 / (4 * 1)) *
            (α₂ - (1 - 2 ^ 2) / (2 * 1 ^ 2)) *
            (gaussianQ (2 / Real.sqrt (2 * 1)) -
              gaussianQ ((2 + 2 * 1) / Real.sqrt (2 * 1))) -
          ((2 * 1)⁻¹ * Real.exp (-(2 + 1)) * (2 / 1 - 1) - 2 / (2 * 1 ^ 2)) =
          3 * zeta 0 2 1 + (1 - Real.exp (-3)) / 2) ∧
        0 < 3 * zeta 0 2 1 + (1 - Real.exp (-3)) / 2) := by
  dsimp only
  set α₁ : ℝ := zeta 1 2 1 / zeta 0 2 1
  set α₂ : ℝ := zeta 2 2 1 / zeta 0 2 1
  have hα₁_pos : 0 < α₁ := div_pos (zeta_pos 1 2 1) (zeta_pos 0 2 1)
  have hα₂_pos : 0 < α₂ := div_pos (zeta_pos 2 2 1) (zeta_pos 0 2 1)
  have hα₁_lt : α₁ < 1 / 2 := by
    have hj := jeffreys_zeta_pos (l₁ := 0) (l₂ := 1) (l₁' := 2) (l₂' := 1)
      (Or.inl (by norm_num))
    change 0 < (0 - 2) * (α₁ - zeta 1 0 1 / zeta 0 0 1) +
      (1 - 1) * (α₂ - zeta 2 0 1 / zeta 0 0 1) at hj
    have hlt_01 : α₁ < zeta 1 0 1 / zeta 0 0 1 := by linarith
    exact hlt_01.trans (div_zeta_zero_left_one_lt_half one_pos)
  have hα₂_lt : α₂ < 1 / 3 := by
    have hj := jeffreys_zeta_pos (l₁ := 2) (l₂ := 0) (l₁' := 2) (l₂' := 1)
      (Or.inr one_ne_zero)
    change 0 < (2 - 2) * (α₁ - zeta 1 2 0 / zeta 0 2 0) +
      (0 - 1) * (α₂ - zeta 2 2 0 / zeta 0 2 0) at hj
    have hlt_20 : α₂ < zeta 2 2 0 / zeta 0 2 0 := by linarith
    have h20 : zeta 2 2 0 / zeta 0 2 0 =
        2 / 2 ^ 2 - Real.exp (-2) * (1 + 2 / 2) / (1 - Real.exp (-2)) :=
      div_zeta_zero_right_two (by norm_num)
    have hexp2_lt : Real.exp 2 < 9 := by
      have h1 := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      nlinarith [Real.exp_pos 1]
    have hexp_neg2_gt : (1 / 9 : ℝ) < Real.exp (-2) := by
      rw [Real.exp_neg]
      exact (lt_inv_comm₀ (by norm_num) (Real.exp_pos 2)).mpr (by linarith)
    have hexp_neg2_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hden_pos : 0 < 1 - Real.exp (-2) := sub_pos.mpr hexp_neg2_lt
    have hfrac_gt : (1 / 4 : ℝ) < Real.exp (-2) * (1 + 2 / 2) / (1 - Real.exp (-2)) := by
      rw [lt_div_iff₀ hden_pos]
      linarith
    linarith
  have hcase2 : ∀ l₁ : ℝ, l₁ ≠ 0 →
      1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) = α₁ →
      ¬ (2 / l₁ ^ 2 - Real.exp (-l₁) * (1 + 2 / l₁) / (1 - Real.exp (-l₁)) < α₂) := by
    intro l₁ hl₁ h1 hlt
    rw [← div_zeta_zero_right_one hl₁] at h1
    rw [← div_zeta_zero_right_two hl₁] at hlt
    have hj := jeffreys_zeta_nonneg 2 1 l₁ 0
    change 0 ≤ (2 - l₁) * (zeta 1 l₁ 0 / zeta 0 l₁ 0 - α₁) +
      (1 - 0) * (zeta 2 l₁ 0 / zeta 0 l₁ 0 - α₂) at hj
    rw [h1, sub_self, mul_zero, zero_add, sub_zero, one_mul] at hj
    linarith
  have hcase3 : ∀ l₂ : ℝ, 0 < l₂ →
      2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - α₂) *
        (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) = Real.exp (-l₂) →
      ¬ (1 - Real.exp (-l₂) <
        2 * Real.sqrt (Real.pi * l₂) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂)))) := by
    intro l₂ hl₂ h2 hlt
    rw [← div_zeta_zero_left_two_eq_iff hl₂ α₂] at h2
    rw [← div_zeta_zero_left_one_lt_iff hl₂ α₁] at hlt
    have hj := jeffreys_zeta_nonneg 2 1 0 l₂
    change 0 ≤ (2 - 0) * (zeta 1 0 l₂ / zeta 0 0 l₂ - α₁) +
      (1 - l₂) * (zeta 2 0 l₂ / zeta 0 0 l₂ - α₂) at hj
    rw [h2, sub_self, mul_zero, add_zero, sub_zero] at hj
    linarith
  have hrep : (Real.sqrt (Real.pi * 1) * Real.exp (2 ^ 2 / (4 * 1)) * (2 * α₁ + 2 / 1) *
        (gaussianQ (2 / Real.sqrt (2 * 1)) -
          gaussianQ ((2 + 2 * 1) / Real.sqrt (2 * 1))) =
        1 - Real.exp (-(2 + 1))) ∧
      (Real.sqrt (Real.pi / 1) * Real.exp (2 ^ 2 / (4 * 1)) *
        (α₂ - (2 * 1 + 2 ^ 2) / (4 * 1 ^ 2)) *
        (gaussianQ (2 / Real.sqrt (2 * 1)) -
          gaussianQ ((2 + 2 * 1) / Real.sqrt (2 * 1))) =
        (2 * 1)⁻¹ * Real.exp (-(2 + 1)) * (2 / (2 * 1) - 1) - 2 / (4 * 1 ^ 2)) :=
    ⟨(div_zeta_one_eq_iff 2 one_pos α₁).mp rfl,
     (div_zeta_two_eq_iff 2 one_pos α₂).mp rfl⟩
  have hsub_eq : Real.sqrt (Real.pi / 1) * Real.exp (2 ^ 2 / (4 * 1)) *
        (α₂ - (1 - 2 ^ 2) / (2 * 1 ^ 2)) *
        (gaussianQ (2 / Real.sqrt (2 * 1)) -
          gaussianQ ((2 + 2 * 1) / Real.sqrt (2 * 1))) -
      ((2 * 1)⁻¹ * Real.exp (-(2 + 1)) * (2 / 1 - 1) - 2 / (2 * 1 ^ 2)) =
      3 * zeta 0 2 1 + (1 - Real.exp (-3)) / 2 := by
    have h := case4SecondEqPaper_sub_eq 2 one_pos α₂
    have rec0 := zeta_rec_zero 2 1
    have h3 : -(2 + 1 : ℝ) = -3 := by norm_num
    rw [h3] at rec0
    have hz0 := (zeta_pos 0 2 1).ne'
    have hmul1 : (zeta 1 2 1 / zeta 0 2 1) * zeta 0 2 1 = zeta 1 2 1 :=
      div_mul_cancel₀ _ hz0
    dsimp only [α₂] at h ⊢
    rw [sub_self, zero_add] at h
    calc Real.sqrt (Real.pi / 1) * Real.exp (2 ^ 2 / (4 * 1)) *
          (zeta 2 2 1 / zeta 0 2 1 - (1 - 2 ^ 2) / (2 * 1 ^ 2)) *
          (gaussianQ (2 / Real.sqrt (2 * 1)) -
            gaussianQ ((2 + 2 * 1) / Real.sqrt (2 * 1))) -
        ((2 * 1)⁻¹ * Real.exp (-(2 + 1)) * (2 / 1 - 1) - 2 / (2 * 1 ^ 2))
        = (2 ^ 2 / 1 ^ 2 + 2 / (2 * 1) * (zeta 1 2 1 / zeta 0 2 1)) * zeta 0 2 1 := h
      _ = 4 * zeta 0 2 1 + (zeta 1 2 1 / zeta 0 2 1) * zeta 0 2 1 := by ring
      _ = 4 * zeta 0 2 1 + zeta 1 2 1 := by rw [hmul1]
      _ = 3 * zeta 0 2 1 + (1 - Real.exp (-3)) / 2 := by linarith
  have hpos : 0 < 3 * zeta 0 2 1 + (1 - Real.exp (-3)) / 2 := by
    have hz0 : 0 < zeta 0 2 1 := zeta_pos 0 2 1
    have hexp : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hne : Real.sqrt (Real.pi / 1) * Real.exp (2 ^ 2 / (4 * 1)) *
        (α₂ - (1 - 2 ^ 2) / (2 * 1 ^ 2)) *
        (gaussianQ (2 / Real.sqrt (2 * 1)) -
          gaussianQ ((2 + 2 * 1) / Real.sqrt (2 * 1))) ≠
      (2 * 1)⁻¹ * Real.exp (-(2 + 1)) * (2 / 1 - 1) - 2 / (2 * 1 ^ 2) :=
    sub_ne_zero.mp (hsub_eq.symm ▸ hpos.ne')
  exact ⟨⟨hα₁_pos, hα₁_lt, hα₂_pos, hα₂_lt⟩, hcase2, hcase3, hrep, hne, hsub_eq, hpos⟩

/-- Repaired formulation at `(l₁, l₂) = (2, 1)`: `(2, 1) ∈ (0, ∞)²` is the unique solution
in `ℝ × (0, ∞)` to the first-moment equation and repaired second-moment equation, and the unique
KKT multiplier pair in `[0, ∞)²`. -/
theorem theorem_1_case4_eq2_repaired :
    let α₁ := zeta 1 2 1 / zeta 0 2 1
    let α₂ := zeta 2 2 1 / zeta 0 2 1
    (∀ l₁' l₂' : ℝ, 0 < l₂' →
      (((Real.sqrt (Real.pi * l₂') * Real.exp (l₁' ^ 2 / (4 * l₂')) *
          (2 * α₁ + l₁' / l₂') *
          (gaussianQ (l₁' / Real.sqrt (2 * l₂')) -
            gaussianQ ((l₁' + 2 * l₂') / Real.sqrt (2 * l₂'))) =
          1 - Real.exp (-(l₁' + l₂'))) ∧
        (Real.sqrt (Real.pi / l₂') * Real.exp (l₁' ^ 2 / (4 * l₂')) *
          (α₂ - (2 * l₂' + l₁' ^ 2) / (4 * l₂' ^ 2)) *
          (gaussianQ (l₁' / Real.sqrt (2 * l₂')) -
            gaussianQ ((l₁' + 2 * l₂') / Real.sqrt (2 * l₂'))) =
          (2 * l₂')⁻¹ * Real.exp (-(l₁' + l₂')) * (l₁' / (2 * l₂') - 1) -
            l₁' / (4 * l₂' ^ 2))) ↔
      (l₁' = 2 ∧ l₂' = 1))) ∧
      (∀ l₁' l₂' : ℝ, 0 ≤ l₁' → 0 ≤ l₂' →
        zeta 1 l₁' l₂' / zeta 0 l₁' l₂' ≤ α₁ →
        zeta 2 l₁' l₂' / zeta 0 l₁' l₂' ≤ α₂ →
        l₁' * (zeta 1 l₁' l₂' / zeta 0 l₁' l₂' - α₁) = 0 →
        l₂' * (zeta 2 l₁' l₂' / zeta 0 l₁' l₂' - α₂) = 0 →
        l₁' = 2 ∧ l₂' = 1) := by
  dsimp only
  set α₁ : ℝ := zeta 1 2 1 / zeta 0 2 1
  set α₂ : ℝ := zeta 2 2 1 / zeta 0 2 1
  constructor
  · intro l₁' l₂' hl₂'
    rw [← div_zeta_one_eq_iff l₁' hl₂' α₁, ← div_zeta_two_eq_iff l₁' hl₂' α₂]
    refine ⟨fun ⟨h1, h2⟩ ↦ zeta_ratios_inj h1 h2, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · intro l₁' l₂' hl₁' hl₂' h1 h2 hcs1 hcs2
    exact kkt_multipliers_unique (by norm_num) (by norm_num) le_rfl le_rfl
      (by simp) (by simp) hl₁' hl₂' h1 h2 hcs1 hcs2

end Counterexample2

/-! ### Counterexample 3 & Repaired Formulation: Low-SNR variational capacity -/

section Counterexample3

/-- Counterexample 3 (low-SNR variational capacity formula): at `α₁ = 1 / 3 ∈ (0, 1)`,
`α₂ = 1 / 6 ∈ (0, 1)`, and `σ = 1 > 0`:
1. the true low-SNR normalized capacity limit `channelCapacity 1 (1 / 3) (1 / 6) A / A ^ 2` as
   `A → 0⁺` is `5 / 72`;
2. the compiled variational expression with constraint `2⁻¹ * ∫ t, t ^ 2 ∂ν ≤ 1 / 6` and no
   `(2 * σ ^ 2)⁻¹` factor evaluates to `2 / 9`;
3. `5 / 72 ≠ 2 / 9` and `5 / 72 ≠ (2 / 9) / (2 * 1 ^ 2)`. -/
theorem proposition_1_low_snr_counterexample :
    ((0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 6 ∧ (1 / 6 : ℝ) < 1 ∧ (0 : ℝ) < 1) ∧
      Filter.Tendsto (fun A ↦ channelCapacity 1 (1 / 3) (1 / 6) A / A ^ 2)
        (𝓝[>] 0) (𝓝 (5 / 72)) ∧
      sSup { v : ℝ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
        (∀ᵐ t ∂ν, t ∈ Set.Icc 0 1) ∧
        (∫ t, t ∂ν ≤ 1 / 3) ∧
        (2⁻¹ * ∫ t, t ^ 2 ∂ν ≤ 1 / 6) ∧
        v = Var[id; ν] } = 2 / 9 ∧
      ((5 / 72 : ℝ) ≠ 2 / 9 ∧ (5 / 72 : ℝ) ≠ (2 / 9) / (2 * 1 ^ 2)) := by
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩
  · have h := theorem_2_low_snr (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num : (0 : ℝ) < 1)
    dsimp only at h
    have hval : min (1 / 3 : ℝ) (min (1 / 6) (1 / 2)) *
        (1 - min (1 / 3 : ℝ) (min (1 / 6) (1 / 2))) / (2 * 1 ^ 2) = 5 / 72 := by
      norm_num
    rwa [hval] at h
  · have hset : { v : ℝ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
        (∀ᵐ t ∂ν, t ∈ Set.Icc 0 1) ∧
        (∫ t, t ∂ν ≤ 1 / 3) ∧
        (2⁻¹ * ∫ t, t ^ 2 ∂ν ≤ 1 / 6) ∧
        v = Var[id; ν] } =
        { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν (1 / 3) (1 / 3) ∧
          v = Var[id; ν] } := by
      ext v
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨ν, h1, h2, h3, h4, rfl⟩
        exact ⟨ν, ⟨h1, h2, h3, by linarith⟩, rfl⟩
      · rintro ⟨ν, ⟨h1, h2, h3, h4⟩, rfl⟩
        exact ⟨ν, h1, h2, h3, by linarith, rfl⟩
    rw [hset, sSup_variance_isNormalizedConstrainedInput_eq
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3)]
    norm_num

/-- Repaired formulation at `α₁ = 1 / 3`, `α₂ = 1 / 6`, `σ = 1`: replacing
`2⁻¹ * ∫ t, t ^ 2 ∂ν ≤ 1 / 6` by `∫ t, t ^ 2 ∂ν ≤ 1 / 6` and dividing by `2 * σ ^ 2`
gives `5 / 72`, matching `channelCapacity 1 (1 / 3) (1 / 6) A / A ^ 2` as `A → 0⁺`. -/
theorem proposition_1_low_snr_repaired :
    Filter.Tendsto (fun A ↦ channelCapacity 1 (1 / 3) (1 / 6) A / A ^ 2) (𝓝[>] 0)
        (𝓝 ((sSup { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν (1 / 3) (1 / 6) ∧
          v = Var[id; ν] }) / (2 * 1 ^ 2))) ∧
      (sSup { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν (1 / 3) (1 / 6) ∧
        v = Var[id; ν] }) / (2 * 1 ^ 2) = 5 / 72 := by
  refine ⟨proposition_1_low_snr (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [sSup_variance_isNormalizedConstrainedInput_eq
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 6)]
  norm_num

end Counterexample3

/-! ### Counterexample 4 & Repaired Formulation: Binary support reduction -/

section Counterexample4

private lemma variance_le_of_ae_mem_pair_zero_half {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ t ∂ν, t ∈ ({0, 1 / 2} : Set ℝ)) :
    Var[id; ν] ≤ 1 / 16 := by
  have h2 : MemLp id 2 ν := by
    refine MemLp.of_bound aestronglyMeasurable_id (1 / 2) (hsupp.mono fun t ht ↦ ?_)
    rcases ht with rfl | rfl <;> norm_num
  have hvar : Var[id; ν] = ∫ t, t ^ 2 ∂ν - (∫ t, t ∂ν) ^ 2 := by
    have hsub := integral_sub_sq_eq_variance_add_sq h2 0
    simp only [sub_zero] at hsub
    linarith
  have hsq_eq : ∫ t, t ^ 2 ∂ν = (1 / 2 : ℝ) * ∫ t, t ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hsupp.mono fun t ht ↦ ?_)
    rcases ht with rfl | rfl <;> norm_num
  rw [hvar, hsq_eq]
  nlinarith [sq_nonneg (∫ t, t ∂ν - 1 / 4)]

/-- Counterexample 4 (binary support reduction): at `α₁ = 1 / 4 ∈ (0, 1)`, `α₂ = 1 / 4 ∈ (0, 1)`,
and `A = 1 / 2 > 0`:
1. the normalized variance supremum over `[0, 1]` equals `3 / 16`;
2. every probability measure concentrated on `{0, A} = {0, 1 / 2}` has variance at most `1 / 16`;
3. the constrained variance supremum over `{0, 1 / 2}` equals `1 / 16`;
4. `3 / 16 ≠ 1 / 16`. -/
theorem lemma_1_binary_support_counterexample :
    ((0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2) ∧
      sSup { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν (1 / 4) (1 / 4) ∧
        v = Var[id; ν] } = 3 / 16 ∧
      (∀ ν : Measure ℝ, IsProbabilityMeasure ν →
        (∀ᵐ t ∂ν, t ∈ ({0, 1 / 2} : Set ℝ)) → Var[id; ν] ≤ 1 / 16) ∧
      sSup { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν (1 / 4) (1 / 4) ∧
        (∀ᵐ t ∂ν, t ∈ ({0, 1 / 2} : Set ℝ)) ∧ v = Var[id; ν] } = 1 / 16 ∧
      (3 / 16 : ℝ) ≠ 1 / 16 := by
  refine ⟨by norm_num, ?_, ?_, ?_, by norm_num⟩
  · rw [sSup_variance_isNormalizedConstrainedInput_eq
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 4)]
    norm_num
  · intro ν hprob hsupp
    exact variance_le_of_ae_mem_pair_zero_half hsupp
  · set S : Set ℝ := { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν (1 / 4) (1 / 4) ∧
      (∀ᵐ t ∂ν, t ∈ ({0, 1 / 2} : Set ℝ)) ∧ v = Var[id; ν] }
    let ν₀ : Measure ℝ := binaryScaledMeasure (1 / 2) (1 / 2)
    have hν₀_prob : IsProbabilityMeasure ν₀ :=
      isProbabilityMeasure_binaryScaledMeasure (by norm_num) (by norm_num) (1 / 2)
    have hν₀_supp : ∀ᵐ t ∂ν₀, t ∈ ({0, 1 / 2} : Set ℝ) :=
      ae_mem_pair_binaryScaledMeasure (1 / 2) (1 / 2)
    have hν₀_icc : ∀ᵐ t ∂ν₀, t ∈ Set.Icc 0 1 := by
      filter_upwards [hν₀_supp] with t ht
      rcases ht with rfl | rfl <;> norm_num
    have hν₀_adm : IsNormalizedConstrainedInput ν₀ (1 / 4) (1 / 4) := by
      refine ⟨hν₀_prob, hν₀_icc, ?_, ?_⟩
      · rw [integral_id_binaryScaledMeasure (by norm_num) (by norm_num) (1 / 2)]
        norm_num
      · rw [integral_sq_binaryScaledMeasure (by norm_num) (by norm_num) (1 / 2)]
        norm_num
    have hν₀_var : Var[id; ν₀] = 1 / 16 := by
      have h2 : MemLp id 2 ν₀ := hν₀_adm.memLp_two
      have hsub := integral_sub_sq_eq_variance_add_sq h2 0
      simp only [sub_zero] at hsub
      rw [integral_sq_binaryScaledMeasure (by norm_num) (by norm_num) (1 / 2),
        integral_id_binaryScaledMeasure (by norm_num) (by norm_num) (1 / 2)] at hsub
      linarith
    have hne : S.Nonempty := ⟨1 / 16, ν₀, hν₀_adm, hν₀_supp, hν₀_var.symm⟩
    have hbdd : BddAbove S := ⟨1 / 16, fun _ ⟨ν, hν, hsupp, hv⟩ ↦ by
      let _ := hν.isProbabilityMeasure
      exact hv ▸ variance_le_of_ae_mem_pair_zero_half hsupp⟩
    exact le_antisymm
      (csSup_le hne fun _ ⟨ν, hν, hsupp, hv⟩ ↦ by
        let _ := hν.isProbabilityMeasure
        exact hv ▸ variance_le_of_ae_mem_pair_zero_half hsupp)
      (le_csSup hbdd ⟨ν₀, hν₀_adm, hν₀_supp, hν₀_var.symm⟩)

/-- Repaired formulation at `α₁ = 1 / 4`, `α₂ = 1 / 4`: replacing `{0, A}` by `{0, 1}` yields
equality of the variance suprema, both equal to `3 / 16`. -/
theorem lemma_1_binary_support_repaired :
    sSup { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν (1 / 4) (1 / 4) ∧
        v = Var[id; ν] } =
      sSup { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν (1 / 4) (1 / 4) ∧
        (∀ᵐ t ∂ν, t ∈ ({0, 1} : Set ℝ)) ∧ v = Var[id; ν] } ∧
      sSup { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν (1 / 4) (1 / 4) ∧
        (∀ᵐ t ∂ν, t ∈ ({0, 1} : Set ℝ)) ∧ v = Var[id; ν] } = 3 / 16 := by
  have hbin := lemma_low_binary (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hval : sSup { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν (1 / 4) (1 / 4) ∧
      v = Var[id; ν] } = 3 / 16 := by
    rw [sSup_variance_isNormalizedConstrainedInput_eq
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 4)]
    norm_num
  exact ⟨hbin, hbin.symm.trans hval⟩

end Counterexample4

end Papers.arxiv_2102_02388
