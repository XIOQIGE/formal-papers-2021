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

public import Papers.arxiv_2102_02388.ErrataCounterexamples
public import Papers.arxiv_2102_02388.HighSNRBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymptotic High-SNR Capacity and Dual Optimization

This module formalizes the dual convex optimization analysis and the four-regime asymptotic
high-SNR capacity theorem for first- and second-moment constrained additive white Gaussian noise
channels (`arXiv:2102.02388v1`).

## Main declarations

* `Papers.arxiv_2102_02388.highSNRObjective`,
  `Papers.arxiv_2102_02388.highSNRObjective_def`,
  `Papers.arxiv_2102_02388.continuous_zeta`,
  `Papers.arxiv_2102_02388.continuous_highSNRObjective`: dual objective
  $\Gamma(\lambda_1, \lambda_2) = \log \zeta_0(\lambda_1, \lambda_2) + \lambda_1 \alpha_1 +
  \lambda_2 \alpha_2$ and joint continuity on $\mathbb{R}^2$.
* `Papers.arxiv_2102_02388.hasDerivAt_zeta_left`,
  `Papers.arxiv_2102_02388.hasDerivAt_zeta_right`,
  `Papers.arxiv_2102_02388.hasDerivAt_highSNRObjective_left`,
  `Papers.arxiv_2102_02388.hasDerivAt_highSNRObjective_right`,
  `Papers.arxiv_2102_02388.hasDerivAt_highSNRObjective_line`: partial and directional
  derivatives via differentiation under the integral sign.
* `Papers.arxiv_2102_02388.strictConvexOn_highSNRObjective`,
  `Papers.arxiv_2102_02388.isMinOn_highSNRObjective_iff_kkt`,
  `Papers.arxiv_2102_02388.isMinOn_highSNRObjective_unique`,
  `Papers.arxiv_2102_02388.highSNRObjective_coercive`,
  `Papers.arxiv_2102_02388.exists_kkt_multipliers`,
  `Papers.arxiv_2102_02388.existsUnique_kkt_multipliers`: joint strict convexity via Young's
  inequality, coercivity on $[0, \infty)^2$, KKT optimality equivalence, and existence and
  uniqueness of KKT multipliers.
* `Papers.arxiv_2102_02388.strictAnti_div_zeta_zero_right_one`,
  `Papers.arxiv_2102_02388.existsUnique_case2_multiplier`,
  `Papers.arxiv_2102_02388.strictAnti_div_zeta_zero_left_two`,
  `Papers.arxiv_2102_02388.existsUnique_case3_multiplier`: strict monotonicity and unique
  solvability in the single-multiplier regimes.
* `Papers.arxiv_2102_02388.theorem_1_case1`,
  `Papers.arxiv_2102_02388.limsup_theorem_1_case1`,
  `Papers.arxiv_2102_02388.theorem_1_case2`,
  `Papers.arxiv_2102_02388.limsup_theorem_1_case2`,
  `Papers.arxiv_2102_02388.theorem_1_case3`,
  `Papers.arxiv_2102_02388.limsup_theorem_1_case3`,
  `Papers.arxiv_2102_02388.existsUnique_case4_multipliers`,
  `Papers.arxiv_2102_02388.theorem_1_case4`,
  `Papers.arxiv_2102_02388.limsup_theorem_1_case4`,
  `Papers.arxiv_2102_02388.theorem_1_case4_of_not_cases`,
  `Papers.arxiv_2102_02388.highSNR_regimes_pairwise_disjoint`,
  `Papers.arxiv_2102_02388.highSNR_regimes_partition`,
  `Papers.arxiv_2102_02388.theorem_1_high_snr`: regime-by-regime and master four-case high-SNR
  capacity asymptotics (`Filter.Tendsto` and `Filter.limsup`) and four-regime partition of
  $(0, \infty)^2$.

## Source correspondence

* Section III (`\label{thm:High-SNR}` in `long_draft_v9_michele.tex`): `theorem_1_case1`,
  `theorem_1_case2`, `theorem_1_case3`, `existsUnique_case4_multipliers`, `theorem_1_case4`,
  `theorem_1_high_snr`.
* Section V.C (`\label{eq:partial}`–`\label{eq:partial1}` in `long_draft_v9_michele.tex`):
  `highSNRObjective`, `hasDerivAt_zeta_left`, `hasDerivAt_zeta_right`,
  `hasDerivAt_highSNRObjective_left`, `hasDerivAt_highSNRObjective_right`,
  `hasDerivAt_highSNRObjective_line`, `strictConvexOn_highSNRObjective`,
  `isMinOn_highSNRObjective_iff_kkt`, `exists_kkt_multipliers`, `existsUnique_kkt_multipliers`,
  `highSNR_regimes_partition`.

## Formalization Notes

* At the boundary between the single-multiplier and dual-multiplier regimes, relaxing the strict
  inequalities in the second conditions of the single-multiplier regimes to non-strict (`≤`)
  ensures the four cases partition $(0, \infty)^2$ and admit a unique KKT multiplier pair at every
  point.
* In the second equation of the dual-multiplier regime, the formalization uses the repaired
  rational coefficient $(2\lambda_2 + \lambda_1^2)/(4\lambda_2^2)$ and right-hand side
  $(2\lambda_2)^{-1} e^{-(\lambda_1 + \lambda_2)}(\lambda_1/(2\lambda_2) - 1) -
  \lambda_1/(4\lambda_2^2)$ matching the integration-by-parts recurrence.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_02388

/-! ### Dual objective, continuity, partial derivatives, and strict convexity -/

section DualObjective

/-- Dual objective function
$\Gamma(\lambda_1, \lambda_2) = \log \zeta_0(\lambda_1, \lambda_2) + \lambda_1 \alpha_1 +
\lambda_2 \alpha_2$. -/
noncomputable def highSNRObjective (α₁ α₂ l₁ l₂ : ℝ) : ℝ :=
  Real.log (zeta 0 l₁ l₂) + l₁ * α₁ + l₂ * α₂

/-- Definitional unfolding of `highSNRObjective`. -/
theorem highSNRObjective_def (α₁ α₂ l₁ l₂ : ℝ) :
    highSNRObjective α₁ α₂ l₁ l₂ = Real.log (zeta 0 l₁ l₂) + l₁ * α₁ + l₂ * α₂ :=
  rfl

private lemma abs_exp_sub_exp_le_of_le {u v C : ℝ} (hu : u ≤ C) (hv : v ≤ C) :
    |Real.exp u - Real.exp v| ≤ Real.exp C * |u - v| := by
  wlog hvu : v ≤ u generalizing u v
  · rw [abs_sub_comm (Real.exp u), abs_sub_comm u v]
    exact this hv hu (le_of_not_ge hvu)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
    abs_of_nonneg (sub_nonneg.mpr hvu)]
  have h1 : 1 - Real.exp (v - u) ≤ u - v := by linarith [Real.add_one_le_exp (v - u)]
  have h2 : 0 ≤ 1 - Real.exp (v - u) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hvu))
  have hprod : Real.exp u - Real.exp v = Real.exp u * (1 - Real.exp (v - u)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  rw [hprod]
  exact mul_le_mul (Real.exp_le_exp.mpr hu) h1 h2 (Real.exp_pos C).le

/-- Joint continuity of `(l₁, l₂) ↦ zeta i l₁ l₂` on `ℝ × ℝ`. -/
theorem continuous_zeta (i : ℕ) : Continuous (fun p : ℝ × ℝ ↦ zeta i p.1 p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨l₁₀, l₂₀⟩ ε hε
  set M : ℝ := Real.exp (|l₁₀| + |l₂₀| + 2)
  have hM : 0 < M := Real.exp_pos _
  refine ⟨min 1 (ε / (2 * M)), lt_min zero_lt_one (div_pos hε (by positivity)), ?_⟩
  rintro ⟨l₁, l₂⟩ hp
  rw [Prod.dist_eq, lt_min_iff, max_lt_iff, max_lt_iff] at hp
  obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := hp
  have hl₁_abs : |l₁| ≤ |l₁₀| + 1 := by
    have h := abs_sub_abs_le_abs_sub l₁ l₁₀
    rw [Real.dist_eq] at h1a
    linarith
  have hl₂_abs : |l₂| ≤ |l₂₀| + 1 := by
    have h := abs_sub_abs_le_abs_sub l₂ l₂₀
    rw [Real.dist_eq] at h1b
    linarith
  have hdiff : zeta i l₁ l₂ - zeta i l₁₀ l₂₀ =
      ∫ y in (0 : ℝ)..1,
        y ^ i * (Real.exp (-l₁ * y - l₂ * y ^ 2) - Real.exp (-l₁₀ * y - l₂₀ * y ^ 2)) := by
    rw [zeta_def, zeta_def, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring
  have habs_le : |zeta i l₁ l₂ - zeta i l₁₀ l₂₀| ≤ M * (|l₁ - l₁₀| + |l₂ - l₂₀|) := by
    rw [hdiff]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    have hiL : IntervalIntegrable (fun y : ℝ ↦
        |y ^ i * (Real.exp (-l₁ * y - l₂ * y ^ 2) - Real.exp (-l₁₀ * y - l₂₀ * y ^ 2))|)
        volume 0 1 :=
      (((continuous_pow i).mul ((by fun_prop : Continuous _).sub
        (by fun_prop : Continuous _))).abs).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one hiL
      (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1)
        (c := M * (|l₁ - l₁₀| + |l₂ - l₂₀|))) fun y hy ↦ ?_
    · simpa using hmono
    · have hy0 : 0 ≤ y := hy.1
      have hy1 : y ≤ 1 := hy.2
      have hypow : y ^ i ≤ 1 := pow_le_one₀ hy0 hy1
      have hysq : y ^ 2 ≤ 1 := pow_le_one₀ hy0 hy1
      have hu : -l₁ * y - l₂ * y ^ 2 ≤ |l₁₀| + |l₂₀| + 2 := by
        calc -l₁ * y - l₂ * y ^ 2 ≤ |-l₁ * y - l₂ * y ^ 2| := le_abs_self _
          _ ≤ |-l₁ * y| + |l₂ * y ^ 2| := abs_sub _ _
          _ = |l₁| * y + |l₂| * y ^ 2 := by
              rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hy0, abs_of_nonneg (sq_nonneg y)]
          _ ≤ (|l₁₀| + 1) * 1 + (|l₂₀| + 1) * 1 := by gcongr
          _ = |l₁₀| + |l₂₀| + 2 := by ring
      have hv : -l₁₀ * y - l₂₀ * y ^ 2 ≤ |l₁₀| + |l₂₀| + 2 := by
        calc -l₁₀ * y - l₂₀ * y ^ 2 ≤ |-l₁₀ * y - l₂₀ * y ^ 2| := le_abs_self _
          _ ≤ |-l₁₀ * y| + |l₂₀ * y ^ 2| := abs_sub _ _
          _ = |l₁₀| * y + |l₂₀| * y ^ 2 := by
              rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hy0, abs_of_nonneg (sq_nonneg y)]
          _ ≤ |l₁₀| * 1 + |l₂₀| * 1 := by gcongr
          _ ≤ |l₁₀| + |l₂₀| + 2 := by linarith
      have hexp := abs_exp_sub_exp_le_of_le hu hv
      have harg : |(-l₁ * y - l₂ * y ^ 2) - (-l₁₀ * y - l₂₀ * y ^ 2)| ≤
          |l₁ - l₁₀| + |l₂ - l₂₀| := by
        calc |(-l₁ * y - l₂ * y ^ 2) - (-l₁₀ * y - l₂₀ * y ^ 2)|
            = |(l₁₀ - l₁) * y + (l₂₀ - l₂) * y ^ 2| := by ring_nf
          _ ≤ |(l₁₀ - l₁) * y| + |(l₂₀ - l₂) * y ^ 2| := abs_add_le _ _
          _ = |l₁ - l₁₀| * y + |l₂ - l₂₀| * y ^ 2 := by
              rw [abs_mul, abs_sub_comm l₁₀ l₁, abs_of_nonneg hy0,
                abs_mul, abs_sub_comm l₂₀ l₂, abs_of_nonneg (sq_nonneg y)]
          _ ≤ |l₁ - l₁₀| * 1 + |l₂ - l₂₀| * 1 := by gcongr
          _ = |l₁ - l₁₀| + |l₂ - l₂₀| := by ring
      rw [abs_mul, abs_of_nonneg (pow_nonneg hy0 i)]
      calc y ^ i * |Real.exp (-l₁ * y - l₂ * y ^ 2) - Real.exp (-l₁₀ * y - l₂₀ * y ^ 2)|
          ≤ 1 * (M * |(-l₁ * y - l₂ * y ^ 2) - (-l₁₀ * y - l₂₀ * y ^ 2)|) :=
            mul_le_mul hypow hexp (abs_nonneg _) zero_le_one
        _ ≤ 1 * (M * (|l₁ - l₁₀| + |l₂ - l₂₀|)) := by gcongr
        _ = M * (|l₁ - l₁₀| + |l₂ - l₂₀|) := one_mul _
  rw [Real.dist_eq] at h2a h2b ⊢
  have hsum : |l₁ - l₁₀| + |l₂ - l₂₀| < ε / (2 * M) + ε / (2 * M) := add_lt_add h2a h2b
  calc |zeta i l₁ l₂ - zeta i l₁₀ l₂₀|
      ≤ M * (|l₁ - l₁₀| + |l₂ - l₂₀|) := habs_le
    _ < M * (ε / (2 * M) + ε / (2 * M)) := mul_lt_mul_of_pos_left hsum hM
    _ = ε := by field_simp [hM.ne']; ring

/-- Joint continuity of `(l₁, l₂) ↦ highSNRObjective α₁ α₂ l₁ l₂` on `ℝ × ℝ`. -/
theorem continuous_highSNRObjective (α₁ α₂ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ highSNRObjective α₁ α₂ p.1 p.2) := by
  have hlog : Continuous (fun p : ℝ × ℝ ↦ Real.log (zeta 0 p.1 p.2)) :=
    (continuous_zeta 0).log fun p ↦ (zeta_pos 0 p.1 p.2).ne'
  exact (hlog.add (continuous_fst.mul continuous_const)).add
    (continuous_snd.mul continuous_const)

private lemma hasDerivAt_zeta_line (i : ℕ) (l₁ l₂ d₁ d₂ t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ zeta i (l₁ + t * d₁) (l₂ + t * d₂))
      (-(d₁ * zeta (i + 1) (l₁ + t₀ * d₁) (l₂ + t₀ * d₂) +
        d₂ * zeta (i + 2) (l₁ + t₀ * d₁) (l₂ + t₀ * d₂))) t₀ := by
  let F : ℝ → ℝ → ℝ := fun t y ↦ y ^ i * Real.exp (-(l₁ + t * d₁) * y - (l₂ + t * d₂) * y ^ 2)
  let F' : ℝ → ℝ → ℝ := fun t y ↦
    -(d₁ * y ^ (i + 1) + d₂ * y ^ (i + 2)) * Real.exp (-(l₁ + t * d₁) * y - (l₂ + t * d₂) * y ^ 2)
  let M : ℝ := (|d₁| + |d₂|) * Real.exp (|l₁| + (|t₀| + 1) * |d₁| + |l₂| + (|t₀| + 1) * |d₂|)
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (x₀ := t₀) (F := F) (F' := F')
    (s := Metric.ball t₀ 1) (bound := fun _ ↦ M)
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Eventually.of_forall fun t ↦ (by fun_prop : Continuous (F t)).aestronglyMeasurable)
    ((by fun_prop : Continuous (F t₀)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous (F' t₀)).aestronglyMeasurable)
    (ae_of_all _ fun y hy t ht ↦ ?_)
    intervalIntegrable_const
    (ae_of_all _ fun y _ t _ ↦ ?_)
  · have hint_eq : ∫ y in (0 : ℝ)..1, F' t₀ y =
        -(d₁ * zeta (i + 1) (l₁ + t₀ * d₁) (l₂ + t₀ * d₂) +
          d₂ * zeta (i + 2) (l₁ + t₀ * d₁) (l₂ + t₀ * d₂)) := by
      have h1 : IntervalIntegrable
          (fun y : ℝ ↦ d₁ * (y ^ (i + 1) * Real.exp (-(l₁ + t₀ * d₁) * y - (l₂ + t₀ * d₂) * y ^ 2)))
          volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
      have h2 : IntervalIntegrable
          (fun y : ℝ ↦ d₂ * (y ^ (i + 2) * Real.exp (-(l₁ + t₀ * d₁) * y - (l₂ + t₀ * d₂) * y ^ 2)))
          volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
      have hcongr : (fun y : ℝ ↦ F' t₀ y) = fun y : ℝ ↦
          -(d₁ * (y ^ (i + 1) * Real.exp (-(l₁ + t₀ * d₁) * y - (l₂ + t₀ * d₂) * y ^ 2)) +
            d₂ * (y ^ (i + 2) * Real.exp (-(l₁ + t₀ * d₁) * y - (l₂ + t₀ * d₂) * y ^ 2))) := by
        ext y
        dsimp only [F']
        ring
      rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ← zeta_def, ← zeta_def]
    exact hdom.2.congr_deriv hint_eq
  · rw [Set.uIoc_of_le zero_le_one] at hy
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hy0 : 0 ≤ y := hy.1.le
    have hy1 : y ≤ 1 := hy.2
    have ht_abs : |t| ≤ |t₀| + 1 := by
      have h := abs_sub_abs_le_abs_sub t t₀
      linarith
    have hcoeff : |d₁ * y ^ (i + 1) + d₂ * y ^ (i + 2)| ≤ |d₁| + |d₂| := by
      have hp1 : y ^ (i + 1) ≤ 1 := pow_le_one₀ hy0 hy1
      have hp2 : y ^ (i + 2) ≤ 1 := pow_le_one₀ hy0 hy1
      calc |d₁ * y ^ (i + 1) + d₂ * y ^ (i + 2)|
          ≤ |d₁ * y ^ (i + 1)| + |d₂ * y ^ (i + 2)| := abs_add_le _ _
        _ = |d₁| * y ^ (i + 1) + |d₂| * y ^ (i + 2) := by
            rw [abs_mul, abs_of_nonneg (pow_nonneg hy0 _),
              abs_mul, abs_of_nonneg (pow_nonneg hy0 _)]
        _ ≤ |d₁| * 1 + |d₂| * 1 := by gcongr
        _ = |d₁| + |d₂| := by ring
    have hexp_arg : -(l₁ + t * d₁) * y - (l₂ + t * d₂) * y ^ 2 ≤
        |l₁| + (|t₀| + 1) * |d₁| + |l₂| + (|t₀| + 1) * |d₂| := by
      have hysq : y ^ 2 ≤ 1 := pow_le_one₀ hy0 hy1
      calc -(l₁ + t * d₁) * y - (l₂ + t * d₂) * y ^ 2
          ≤ |-(l₁ + t * d₁) * y - (l₂ + t * d₂) * y ^ 2| := le_abs_self _
        _ ≤ |-(l₁ + t * d₁) * y| + |(l₂ + t * d₂) * y ^ 2| := abs_sub _ _
        _ = |l₁ + t * d₁| * y + |l₂ + t * d₂| * y ^ 2 := by
            rw [abs_mul, abs_neg, abs_of_nonneg hy0, abs_mul, abs_of_nonneg (sq_nonneg y)]
        _ ≤ (|l₁| + |t| * |d₁|) * 1 + (|l₂| + |t| * |d₂|) * 1 := by
            gcongr
            · exact (abs_add_le l₁ (t * d₁)).trans_eq (by rw [abs_mul])
            · exact (abs_add_le l₂ (t * d₂)).trans_eq (by rw [abs_mul])
        _ ≤ (|l₁| + (|t₀| + 1) * |d₁|) * 1 + (|l₂| + (|t₀| + 1) * |d₂|) * 1 := by gcongr
        _ = |l₁| + (|t₀| + 1) * |d₁| + |l₂| + (|t₀| + 1) * |d₂| := by ring
    dsimp only [F', M]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hcoeff (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
  · dsimp only [F, F']
    have hlin : HasDerivAt (fun x : ℝ ↦ -(l₁ + x * d₁) * y - (l₂ + x * d₂) * y ^ 2)
        (-(d₁ * y + d₂ * y ^ 2)) t := by
      have hd := ((hasDerivAt_id t).mul_const (-(d₁ * y + d₂ * y ^ 2))).const_add
        (-l₁ * y - l₂ * y ^ 2)
      refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
      simp only [id_eq]
      ring
    have hexp := hlin.exp.const_mul (y ^ i)
    refine hexp.congr_deriv ?_
    ring

/-- Partial derivative of `x ↦ zeta i x l₂` with respect to its first argument. -/
theorem hasDerivAt_zeta_left (i : ℕ) (l₁ l₂ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ zeta i x l₂) (-zeta (i + 1) l₁ l₂) l₁ := by
  have h := hasDerivAt_zeta_line i 0 l₂ 1 0 l₁
  simp only [zero_add, mul_one, mul_zero, zero_mul, add_zero, one_mul] at h
  exact h

/-- Partial derivative of `x ↦ zeta i l₁ x` with respect to its second argument. -/
theorem hasDerivAt_zeta_right (i : ℕ) (l₁ l₂ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ zeta i l₁ x) (-zeta (i + 2) l₁ l₂) l₂ := by
  have h := hasDerivAt_zeta_line i l₁ 0 0 1 l₂
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h
  exact h

/-- Directional derivative of `highSNRObjective α₁ α₂` along a line
`t ↦ (l₁ + t * d₁, l₂ + t * d₂)`. -/
theorem hasDerivAt_highSNRObjective_line (α₁ α₂ l₁ l₂ d₁ d₂ t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ highSNRObjective α₁ α₂ (l₁ + t * d₁) (l₂ + t * d₂))
      (d₁ * (α₁ - zeta 1 (l₁ + t₀ * d₁) (l₂ + t₀ * d₂) / zeta 0 (l₁ + t₀ * d₁) (l₂ + t₀ * d₂)) +
        d₂ * (α₂ - zeta 2 (l₁ + t₀ * d₁) (l₂ + t₀ * d₂) / zeta 0 (l₁ + t₀ * d₁) (l₂ + t₀ * d₂)))
      t₀ := by
  have hz := (hasDerivAt_zeta_line 0 l₁ l₂ d₁ d₂ t₀).log
    (zeta_pos 0 (l₁ + t₀ * d₁) (l₂ + t₀ * d₂)).ne'
  have hlin1 : HasDerivAt (fun t : ℝ ↦ (l₁ + t * d₁) * α₁) (d₁ * α₁) t₀ := by
    have h := (((hasDerivAt_id t₀).mul_const d₁).const_add l₁).mul_const α₁
    exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
  have hlin2 : HasDerivAt (fun t : ℝ ↦ (l₂ + t * d₂) * α₂) (d₂ * α₂) t₀ := by
    have h := (((hasDerivAt_id t₀).mul_const d₂).const_add l₂).mul_const α₂
    exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
  have hsum := (hz.add hlin1).add hlin2
  refine hsum.congr_deriv ?_
  simp only [zero_add]
  ring

/-- Partial derivative of `highSNRObjective α₁ α₂` with respect to `λ₁`. -/
theorem hasDerivAt_highSNRObjective_left (α₁ α₂ l₁ l₂ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ highSNRObjective α₁ α₂ x l₂)
      (α₁ - zeta 1 l₁ l₂ / zeta 0 l₁ l₂) l₁ := by
  have h := hasDerivAt_highSNRObjective_line α₁ α₂ 0 l₂ 1 0 l₁
  simp only [zero_add, mul_one, mul_zero, zero_mul, add_zero, one_mul] at h
  exact h

/-- Partial derivative of `highSNRObjective α₁ α₂` with respect to `λ₂`. -/
theorem hasDerivAt_highSNRObjective_right (α₁ α₂ l₁ l₂ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ highSNRObjective α₁ α₂ l₁ x)
      (α₂ - zeta 2 l₁ l₂ / zeta 0 l₁ l₂) l₂ := by
  have h := hasDerivAt_highSNRObjective_line α₁ α₂ l₁ 0 0 1 l₂
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h
  exact h

/-- Joint strict convexity of `(l₁, l₂) ↦ highSNRObjective α₁ α₂ l₁ l₂` on `ℝ × ℝ` via
Young's inequality. -/
theorem strictConvexOn_highSNRObjective (α₁ α₂ : ℝ) :
    StrictConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ highSNRObjective α₁ α₂ p.1 p.2) := by
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
  have hu1 : u < 1 := by linarith
  have hpq : (u⁻¹).HolderConjugate v⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ hu).mpr hu1, by simp [huv]⟩
  set A : ℝ := zeta 0 x.1 x.2
  set B : ℝ := zeta 0 y.1 y.2
  have hA : 0 < A := zeta_pos 0 x.1 x.2
  have hB : 0 < B := zeta_pos 0 y.1 y.2
  let f : ℝ → ℝ := fun t ↦ (Real.exp (-x.1 * t - x.2 * t ^ 2) / A) ^ u
  let g : ℝ → ℝ := fun t ↦ (Real.exp (-y.1 * t - y.2 * t ^ 2) / B) ^ v
  have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun t ↦ Real.rpow_nonneg (by positivity) u
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦ Real.rpow_nonneg (by positivity) v
  have hf_pow : ∀ t : ℝ, f t ^ u⁻¹ = Real.exp (-x.1 * t - x.2 * t ^ 2) / A := fun t ↦ by
    dsimp only [f]
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hu.ne', Real.rpow_one]
  have hg_pow : ∀ t : ℝ, g t ^ v⁻¹ = Real.exp (-y.1 * t - y.2 * t ^ 2) / B := fun t ↦ by
    dsimp only [g]
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hv.ne', Real.rpow_one]
  have hfg_eq : ∀ t : ℝ, f t * g t =
      Real.exp (-(u * x.1 + v * y.1) * t - (u * x.2 + v * y.2) * t ^ 2) / (A ^ u * B ^ v) := by
    intro t
    dsimp only [f, g]
    rw [Real.div_rpow (Real.exp_pos _).le hA.le u, Real.div_rpow (Real.exp_pos _).le hB.le v,
      ← Real.exp_mul, ← Real.exp_mul, div_mul_div_comm, ← Real.exp_add]
    congr 2
    ring
  have hyoung : ∀ t : ℝ, f t * g t ≤
      u * (Real.exp (-x.1 * t - x.2 * t ^ 2) / A) +
        v * (Real.exp (-y.1 * t - y.2 * t ^ 2) / B) := fun t ↦ by
    have h := Real.young_inequality_of_nonneg (hf_nn t) (hg_nn t) hpq
    rw [hf_pow t, hg_pow t, div_inv_eq_mul, div_inv_eq_mul, mul_comm _ u, mul_comm _ v] at h
    exact h
  have hstrict_pt : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1,
      f t₀ * g t₀ < u * (Real.exp (-x.1 * t₀ - x.2 * t₀ ^ 2) / A) +
        v * (Real.exp (-y.1 * t₀ - y.2 * t₀ ^ 2) / B) := by
    by_contra! hall
    have heq_on : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (-x.1 * t - x.2 * t ^ 2) / A = Real.exp (-y.1 * t - y.2 * t ^ 2) / B := by
      intro t ht
      have hle := hyoung t
      have hge := hall t ht
      have heq_y : f t * g t = f t ^ u⁻¹ / u⁻¹ + g t ^ v⁻¹ / v⁻¹ := by
        rw [hf_pow t, hg_pow t, div_inv_eq_mul, div_inv_eq_mul, mul_comm _ u, mul_comm _ v]
        exact le_antisymm hle hge
      have hpow_eq := (Real.young_inequality_eq_iff_of_nonneg (hf_nn t) (hg_nn t) hpq).mp heq_y
      rwa [hf_pow t, hg_pow t] at hpow_eq
    have hlog_on : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        -x.1 * t - x.2 * t ^ 2 - Real.log A = -y.1 * t - y.2 * t ^ 2 - Real.log B := by
      intro t ht
      have h := congrArg Real.log (heq_on t ht)
      rwa [Real.log_div (Real.exp_pos _).ne' hA.ne', Real.log_div (Real.exp_pos _).ne' hB.ne',
        Real.log_exp, Real.log_exp] at h
    have h12 := hlog_on (1 / 2) ⟨by norm_num, by norm_num⟩
    have h13 := hlog_on (1 / 3) ⟨by norm_num, by norm_num⟩
    have h14 := hlog_on (1 / 4) ⟨by norm_num, by norm_num⟩
    exact hxy (Prod.ext (by linarith) (by linarith))
  obtain ⟨t₀, ht₀, hlt₀⟩ := hstrict_pt
  let rhs : ℝ → ℝ := fun t ↦
    u * (Real.exp (-x.1 * t - x.2 * t ^ 2) / A) + v * (Real.exp (-y.1 * t - y.2 * t ^ 2) / B)
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, (rhs t - f t * g t) := by
    refine intervalIntegral.integral_pos zero_lt_one ?_ (fun t _ ↦ sub_nonneg.mpr (hyoung t))
      ⟨t₀, ht₀, sub_pos.mpr hlt₀⟩
    have hf_cont : Continuous f := by
      dsimp only [f]
      fun_prop
    have hg_cont : Continuous g := by
      dsimp only [g]
      fun_prop
    exact ((by fun_prop : Continuous rhs).sub (hf_cont.mul hg_cont)).continuousOn
  have hi_rhs : IntervalIntegrable rhs volume 0 1 :=
    (by fun_prop : Continuous rhs).intervalIntegrable 0 1
  have hi_fg : IntervalIntegrable (fun t : ℝ ↦ f t * g t) volume 0 1 := by
    have hf_cont : Continuous f := by
      dsimp only [f]
      fun_prop
    have hg_cont : Continuous g := by
      dsimp only [g]
      fun_prop
    exact (hf_cont.mul hg_cont).intervalIntegrable 0 1
  have hint_rhs : ∫ t in (0 : ℝ)..1, rhs t = 1 := by
    have hiA : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-x.1 * t - x.2 * t ^ 2) / A)
        volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hiB : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-y.1 * t - y.2 * t ^ 2) / B)
        volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hzA : ∫ t in (0 : ℝ)..1, Real.exp (-x.1 * t - x.2 * t ^ 2) / A = 1 := by
      rw [intervalIntegral.integral_div]
      have hz0 : zeta 0 x.1 x.2 = ∫ t in (0 : ℝ)..1, Real.exp (-x.1 * t - x.2 * t ^ 2) := by
        simp [zeta_def]
      rw [← hz0]
      exact div_self hA.ne'
    have hzB : ∫ t in (0 : ℝ)..1, Real.exp (-y.1 * t - y.2 * t ^ 2) / B = 1 := by
      rw [intervalIntegral.integral_div]
      have hz0 : zeta 0 y.1 y.2 = ∫ t in (0 : ℝ)..1, Real.exp (-y.1 * t - y.2 * t ^ 2) := by
        simp [zeta_def]
      rw [← hz0]
      exact div_self hB.ne'
    dsimp only [rhs]
    rw [intervalIntegral.integral_add (hiA.const_mul u) (hiB.const_mul v),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hzA, hzB]
    linarith
  have hint_fg : ∫ t in (0 : ℝ)..1, f t * g t =
      zeta 0 (u * x.1 + v * y.1) (u * x.2 + v * y.2) / (A ^ u * B ^ v) := by
    simp_rw [hfg_eq]
    rw [intervalIntegral.integral_div]
    congr 1
    simp [zeta_def]
  rw [intervalIntegral.integral_sub hi_rhs hi_fg, hint_rhs, hint_fg, sub_pos] at hint_pos
  have hpow_pos : 0 < A ^ u * B ^ v := mul_pos (Real.rpow_pos_of_pos hA u)
    (Real.rpow_pos_of_pos hB v)
  have hzeta_lt : zeta 0 (u * x.1 + v * y.1) (u * x.2 + v * y.2) < A ^ u * B ^ v :=
    (div_lt_one hpow_pos).mp hint_pos
  have hlog_lt : Real.log (zeta 0 (u * x.1 + v * y.1) (u * x.2 + v * y.2)) <
      u * Real.log A + v * Real.log B := by
    have h := Real.log_lt_log (zeta_pos 0 _ _) hzeta_lt
    rwa [Real.log_mul (Real.rpow_pos_of_pos hA u).ne' (Real.rpow_pos_of_pos hB v).ne',
      Real.log_rpow hA, Real.log_rpow hB] at h
  simp only [smul_eq_mul, highSNRObjective_def]
  change Real.log (zeta 0 (u * x.1 + v * y.1) (u * x.2 + v * y.2)) +
      (u * x.1 + v * y.1) * α₁ + (u * x.2 + v * y.2) * α₂ <
    u * (Real.log A + x.1 * α₁ + x.2 * α₂) + v * (Real.log B + y.1 * α₁ + y.2 * α₂)
  linarith

end DualObjective

/-! ### Coercivity, KKT optimality, existence, and uniqueness -/

section KKTAndCoercivity

private lemma strictConvexOn_highSNRObjective_line (α₁ α₂ l₁ l₂ d₁ d₂ : ℝ)
    (hne : d₁ ≠ 0 ∨ d₂ ≠ 0) :
    StrictConvexOn ℝ Set.univ
      (fun t : ℝ ↦ highSNRObjective α₁ α₂ (l₁ + t * d₁) (l₂ + t * d₂)) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ ht u v hu hv huv ↦ ?_⟩
  have hp_ne : (l₁ + t₁ * d₁, l₂ + t₁ * d₂) ≠ (l₁ + t₂ * d₁, l₂ + t₂ * d₂) := by
    intro heq
    rw [Prod.ext_iff] at heq
    rcases hne with hd1 | hd2
    · exact ht (mul_right_cancel₀ hd1 (by linarith [heq.1]))
    · exact ht (mul_right_cancel₀ hd2 (by linarith [heq.2]))
  have hsc := (strictConvexOn_highSNRObjective α₁ α₂).2
    (Set.mem_univ (l₁ + t₁ * d₁, l₂ + t₁ * d₂))
    (Set.mem_univ (l₁ + t₂ * d₁, l₂ + t₂ * d₂)) hp_ne hu hv huv
  have hcoord : u • (l₁ + t₁ * d₁, l₂ + t₁ * d₂) + v • (l₁ + t₂ * d₁, l₂ + t₂ * d₂) =
      (l₁ + (u * t₁ + v * t₂) * d₁, l₂ + (u * t₁ + v * t₂) * d₂) := by
    ext
    · calc u * (l₁ + t₁ * d₁) + v * (l₁ + t₂ * d₁)
          = (u + v) * l₁ + (u * t₁ + v * t₂) * d₁ := by ring
        _ = 1 * l₁ + (u * t₁ + v * t₂) * d₁ := by rw [huv]
        _ = l₁ + (u * t₁ + v * t₂) * d₁ := by ring
    · calc u * (l₂ + t₁ * d₂) + v * (l₂ + t₂ * d₂)
          = (u + v) * l₂ + (u * t₁ + v * t₂) * d₂ := by ring
        _ = 1 * l₂ + (u * t₁ + v * t₂) * d₂ := by rw [huv]
        _ = l₂ + (u * t₁ + v * t₂) * d₂ := by ring
  rw [hcoord] at hsc
  simpa [smul_eq_mul] using hsc

/-- First-order KKT optimality equivalence on `[0, ∞)²` for `highSNRObjective α₁ α₂`. -/
theorem isMinOn_highSNRObjective_iff_kkt (α₁ α₂ l₁ l₂ : ℝ)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    IsMinOn (fun p : ℝ × ℝ ↦ highSNRObjective α₁ α₂ p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (l₁, l₂) ↔
      zeta 1 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₁ ∧
        zeta 2 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₂ ∧
        l₁ * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂ - α₁) = 0 ∧
        l₂ * (zeta 2 l₁ l₂ / zeta 0 l₁ l₂ - α₂) = 0 := by
  set m₁ : ℝ := zeta 1 l₁ l₂ / zeta 0 l₁ l₂
  set m₂ : ℝ := zeta 2 l₁ l₂ / zeta 0 l₁ l₂
  have hdir_deriv : ∀ d₁ d₂ : ℝ,
      HasDerivAt (fun t : ℝ ↦ highSNRObjective α₁ α₂ (l₁ + t * d₁) (l₂ + t * d₂))
        (d₁ * (α₁ - m₁) + d₂ * (α₂ - m₂)) 0 := fun d₁ d₂ ↦ by
    have h := hasDerivAt_highSNRObjective_line α₁ α₂ l₁ l₂ d₁ d₂ 0
    simpa [m₁, m₂] using h
  constructor
  · intro hmin
    have hdir_nn : ∀ d₁ d₂ : ℝ, 0 ≤ l₁ + d₁ → 0 ≤ l₂ + d₂ →
        0 ≤ d₁ * (α₁ - m₁) + d₂ * (α₂ - m₂) := by
      intro d₁ d₂ hd₁ hd₂
      let φ : ℝ → ℝ := fun t ↦ highSNRObjective α₁ α₂ (l₁ + t * d₁) (l₂ + t * d₂)
      have htend : Tendsto (slope φ 0) (𝓝[>] 0)
          (𝓝 (d₁ * (α₁ - m₁) + d₂ * (α₂ - m₂))) :=
        (hasDerivAt_iff_tendsto_slope.mp (hdir_deriv d₁ d₂)).mono_left
          (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦
            Set.mem_compl_singleton_iff.mpr ht.ne')
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ slope φ 0 t := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hmem : (l₁ + t * d₁, l₂ + t * d₂) ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := by
          refine ⟨?_, ?_⟩
          · calc (0 : ℝ) = (1 - t) * 0 + t * 0 := by ring
              _ ≤ (1 - t) * l₁ + t * (l₁ + d₁) := by
                  gcongr
                  · linarith [ht.2]
                  · exact ht.1.le
              _ = l₁ + t * d₁ := by ring
          · calc (0 : ℝ) = (1 - t) * 0 + t * 0 := by ring
              _ ≤ (1 - t) * l₂ + t * (l₂ + d₂) := by
                  gcongr
                  · linarith [ht.2]
                  · exact ht.1.le
              _ = l₂ + t * d₂ := by ring
        have hle : φ 0 ≤ φ t := by
          simpa [φ] using hmin hmem
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr ht.1.le)
      exact ge_of_tendsto htend hev
    have h1 : m₁ ≤ α₁ := by
      have h := hdir_nn 1 0 (by linarith) (by linarith)
      linarith
    have h2 : m₂ ≤ α₂ := by
      have h := hdir_nn 0 1 (by linarith) (by linarith)
      linarith
    have hcs1 : l₁ * (m₁ - α₁) = 0 := by
      have hge : 0 ≤ l₁ * (m₁ - α₁) := by
        have h := hdir_nn (-l₁) 0 (by linarith) (by linarith)
        linarith
      have hle : l₁ * (m₁ - α₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl₁ (sub_nonpos.mpr h1)
      exact le_antisymm hle hge
    have hcs2 : l₂ * (m₂ - α₂) = 0 := by
      have hge : 0 ≤ l₂ * (m₂ - α₂) := by
        have h := hdir_nn 0 (-l₂) (by linarith) (by linarith)
        linarith
      have hle : l₂ * (m₂ - α₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl₂ (sub_nonpos.mpr h2)
      exact le_antisymm hle hge
    exact ⟨h1, h2, hcs1, hcs2⟩
  · rintro ⟨h1, h2, hcs1, hcs2⟩ ⟨l₁', l₂'⟩ ⟨hl₁', hl₂'⟩
    by_cases heq : l₁' = l₁ ∧ l₂' = l₂
    · rcases heq with ⟨rfl, rfl⟩
      exact le_rfl
    · have hne : l₁' - l₁ ≠ 0 ∨ l₂' - l₂ ≠ 0 := by
        by_contra h
        push Not at h
        exact heq ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩
      have hsc := strictConvexOn_highSNRObjective_line α₁ α₂ l₁ l₂ (l₁' - l₁) (l₂' - l₂) hne
      have hlt := hsc.lt_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one
        (hdir_deriv (l₁' - l₁) (l₂' - l₂))
      rw [slope_def_field, sub_zero, div_one] at hlt
      have hd_nn : 0 ≤ (l₁' - l₁) * (α₁ - m₁) + (l₂' - l₂) * (α₂ - m₂) := by
        have ha : 0 ≤ l₁' * (α₁ - m₁) := mul_nonneg hl₁' (sub_nonneg.mpr h1)
        have hb : 0 ≤ l₂' * (α₂ - m₂) := mul_nonneg hl₂' (sub_nonneg.mpr h2)
        have hid : (l₁' - l₁) * (α₁ - m₁) + (l₂' - l₂) * (α₂ - m₂) =
            l₁' * (α₁ - m₁) + l₁ * (m₁ - α₁) + l₂' * (α₂ - m₂) + l₂ * (m₂ - α₂) := by ring
        linarith
      have h01 : highSNRObjective α₁ α₂ (l₁ + 0 * (l₁' - l₁)) (l₂ + 0 * (l₂' - l₂)) <
          highSNRObjective α₁ α₂ (l₁ + 1 * (l₁' - l₁)) (l₂ + 1 * (l₂' - l₂)) := by
        linarith
      have h0 : l₁ + 0 * (l₁' - l₁) = l₁ ∧ l₂ + 0 * (l₂' - l₂) = l₂ := by constructor <;> ring
      have h1' : l₁ + 1 * (l₁' - l₁) = l₁' ∧ l₂ + 1 * (l₂' - l₂) = l₂' := by constructor <;> ring
      rw [h0.1, h0.2, h1'.1, h1'.2] at h01
      exact h01.le

/-- Uniqueness of global minimizers of `highSNRObjective α₁ α₂` on `[0, ∞)²` from strict
convexity. -/
theorem isMinOn_highSNRObjective_unique {α₁ α₂ l₁ l₂ l₁' l₂' : ℝ}
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hl₁' : 0 ≤ l₁') (hl₂' : 0 ≤ l₂')
    (hmin : IsMinOn (fun p : ℝ × ℝ ↦ highSNRObjective α₁ α₂ p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (l₁, l₂))
    (hmin' : IsMinOn (fun p : ℝ × ℝ ↦ highSNRObjective α₁ α₂ p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (l₁', l₂')) :
    l₁ = l₁' ∧ l₂ = l₂' :=
  Prod.ext_iff.mp
    (((strictConvexOn_highSNRObjective α₁ α₂).subset (Set.subset_univ _)
      ((convex_Ici 0).prod (convex_Ici 0))).eq_of_isMinOn hmin hmin' ⟨hl₁, hl₂⟩ ⟨hl₁', hl₂'⟩)

/-- Coercivity lower bound on `[0, ∞)²`: for `0 < α₁`, `0 < α₂`, and
`δ = min α₁ (min α₂ 1) / 2`, `highSNRObjective α₁ α₂ l₁ l₂ ≥ log δ + δ * (l₁ + l₂)`. -/
theorem highSNRObjective_coercive {α₁ α₂ l₁ l₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    let δ := min α₁ (min α₂ 1) / 2
    Real.log δ + δ * (l₁ + l₂) ≤ highSNRObjective α₁ α₂ l₁ l₂ := by
  dsimp only
  set δ : ℝ := min α₁ (min α₂ 1) / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := by
    have h : min α₁ (min α₂ 1) ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [δ]
    linarith
  have hδ1 : δ ≤ 1 := by linarith
  have h2δ_α₁ : 2 * δ ≤ α₁ := by
    have h : min α₁ (min α₂ 1) ≤ α₁ := min_le_left _ _
    dsimp only [δ]
    linarith
  have h2δ_α₂ : 2 * δ ≤ α₂ := by
    have h : min α₁ (min α₂ 1) ≤ α₂ := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [δ]
    linarith
  have hsplit : zeta 0 l₁ l₂ =
      (∫ y in (0 : ℝ)..δ, Real.exp (-l₁ * y - l₂ * y ^ 2)) +
        (∫ y in δ..1, Real.exp (-l₁ * y - l₂ * y ^ 2)) := by
    have h0 : zeta 0 l₁ l₂ = ∫ y in (0 : ℝ)..1, Real.exp (-l₁ * y - l₂ * y ^ 2) := by
      simp [zeta_def]
    rw [h0, ← intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous _).intervalIntegrable 0 δ)
      ((by fun_prop : Continuous _).intervalIntegrable δ 1)]
  have hint2_nn : 0 ≤ ∫ y in δ..1, Real.exp (-l₁ * y - l₂ * y ^ 2) :=
    intervalIntegral.integral_nonneg hδ1 fun y _ ↦ (Real.exp_pos _).le
  have hint1_ge : δ * Real.exp (-δ * (l₁ + l₂)) ≤
      ∫ y in (0 : ℝ)..δ, Real.exp (-l₁ * y - l₂ * y ^ 2) := by
    have hconst : ∫ _ in (0 : ℝ)..δ, Real.exp (-δ * (l₁ + l₂)) =
        δ * Real.exp (-δ * (l₁ + l₂)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hδ_pos.le intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable 0 δ) fun y hy ↦ ?_
    rw [Real.exp_le_exp]
    have hy_sq : y ^ 2 ≤ δ := by nlinarith [hy.1, hy.2, hδ1]
    have h1 : l₁ * y ≤ l₁ * δ := mul_le_mul_of_nonneg_left hy.2 hl₁
    have h2 : l₂ * y ^ 2 ≤ l₂ * δ := mul_le_mul_of_nonneg_left hy_sq hl₂
    linarith
  have hzeta_ge : δ * Real.exp (-δ * (l₁ + l₂)) ≤ zeta 0 l₁ l₂ := by linarith
  have hlog_ge : Real.log δ - δ * (l₁ + l₂) ≤ Real.log (zeta 0 l₁ l₂) := by
    have h := Real.log_le_log (mul_pos hδ_pos (Real.exp_pos _)) hzeta_ge
    rw [Real.log_mul hδ_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    linarith
  have hlin_ge : 2 * δ * (l₁ + l₂) ≤ l₁ * α₁ + l₂ * α₂ := by
    have ha : 2 * δ * l₁ ≤ l₁ * α₁ := by
      rw [mul_comm l₁ α₁]
      exact mul_le_mul_of_nonneg_right h2δ_α₁ hl₁
    have hb : 2 * δ * l₂ ≤ l₂ * α₂ := by
      rw [mul_comm l₂ α₂]
      exact mul_le_mul_of_nonneg_right h2δ_α₂ hl₂
    linarith
  rw [highSNRObjective_def]
  linarith

/-- Existence of KKT multipliers `(l₁, l₂) ∈ [0, ∞)²` for all `0 < α₁` and `0 < α₂`. -/
theorem exists_kkt_multipliers {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ∃ l₁ l₂ : ℝ, 0 ≤ l₁ ∧ 0 ≤ l₂ ∧
      zeta 1 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₁ ∧
      zeta 2 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₂ ∧
      l₁ * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂ - α₁) = 0 ∧
      l₂ * (zeta 2 l₁ l₂ / zeta 0 l₁ l₂ - α₂) = 0 := by
  set δ : ℝ := min α₁ (min α₂ 1) / 2
  have hδ_pos : 0 < δ := by positivity
  set R : ℝ := max 0 ((1 - Real.log δ) / δ)
  have hR_nn : 0 ≤ R := le_max_left _ _
  let K : Set (ℝ × ℝ) := Set.Icc 0 R ×ˢ Set.Icc 0 R
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, hR_nn⟩, ⟨le_rfl, hR_nn⟩⟩
  obtain ⟨⟨l₁, l₂⟩, hlK, hminK⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_highSNRObjective α₁ α₂).continuousOn
  have hl₁ : 0 ≤ l₁ := hlK.1.1
  have hl₂ : 0 ≤ l₂ := hlK.2.1
  have h0_val : highSNRObjective α₁ α₂ 0 0 = 0 := by
    simp [highSNRObjective_def, zeta_zero_zero.1]
  have hmin_le_zero : highSNRObjective α₁ α₂ l₁ l₂ ≤ 0 := by
    have h := hminK (⟨⟨le_rfl, hR_nn⟩, ⟨le_rfl, hR_nn⟩⟩ : (0, 0) ∈ K)
    simpa [h0_val] using h
  have hmin_all : IsMinOn (fun p : ℝ × ℝ ↦ highSNRObjective α₁ α₂ p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (l₁, l₂) := by
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    have hx1_nn : 0 ≤ x₁ := hx₁
    have hx2_nn : 0 ≤ x₂ := hx₂
    by_cases hxK : (x₁, x₂) ∈ K
    · exact hminK hxK
    · have hsum_gt : (1 - Real.log δ) / δ < x₁ + x₂ := by
        have hR_le : (1 - Real.log δ) / δ ≤ R := le_max_right _ _
        rcases not_and_or.mp hxK with h1 | h2
        · have hx1_gt : R < x₁ := lt_of_not_ge fun hle ↦ h1 ⟨hx1_nn, hle⟩
          linarith
        · have hx2_gt : R < x₂ := lt_of_not_ge fun hle ↦ h2 ⟨hx2_nn, hle⟩
          linarith
      have hcoerc : Real.log δ + δ * (x₁ + x₂) ≤ highSNRObjective α₁ α₂ x₁ x₂ :=
        highSNRObjective_coercive hα₁ hα₂ hx1_nn hx2_nn
      have h1_lt : 1 < Real.log δ + δ * (x₁ + x₂) := by
        have hmul : 1 - Real.log δ < δ * (x₁ + x₂) := by
          have h := mul_lt_mul_of_pos_left hsum_gt hδ_pos
          rwa [mul_div_cancel₀ _ hδ_pos.ne'] at h
        linarith
      change highSNRObjective α₁ α₂ l₁ l₂ ≤ highSNRObjective α₁ α₂ x₁ x₂
      linarith
  obtain ⟨h1, h2, hcs1, hcs2⟩ := (isMinOn_highSNRObjective_iff_kkt α₁ α₂ l₁ l₂ hl₁ hl₂).mp hmin_all
  exact ⟨l₁, l₂, hl₁, hl₂, h1, h2, hcs1, hcs2⟩

/-- Existence and uniqueness of KKT multipliers `(l₁, l₂) ∈ [0, ∞)²` for all `0 < α₁` and
`0 < α₂`. -/
theorem existsUnique_kkt_multipliers {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ∃! p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      zeta 1 p.1 p.2 / zeta 0 p.1 p.2 ≤ α₁ ∧
      zeta 2 p.1 p.2 / zeta 0 p.1 p.2 ≤ α₂ ∧
      p.1 * (zeta 1 p.1 p.2 / zeta 0 p.1 p.2 - α₁) = 0 ∧
      p.2 * (zeta 2 p.1 p.2 / zeta 0 p.1 p.2 - α₂) = 0 := by
  obtain ⟨l₁, l₂, hl₁, hl₂, h1, h2, hcs1, hcs2⟩ := exists_kkt_multipliers hα₁ hα₂
  refine ⟨(l₁, l₂), ⟨hl₁, hl₂, h1, h2, hcs1, hcs2⟩, ?_⟩
  rintro ⟨l₁', l₂'⟩ ⟨hl₁', hl₂', h1', h2', hcs1', hcs2'⟩
  have hmin := (isMinOn_highSNRObjective_iff_kkt α₁ α₂ l₁ l₂ hl₁ hl₂).mpr ⟨h1, h2, hcs1, hcs2⟩
  have hmin' := (isMinOn_highSNRObjective_iff_kkt α₁ α₂ l₁' l₂' hl₁' hl₂').mpr
    ⟨h1', h2', hcs1', hcs2'⟩
  have heq := isMinOn_highSNRObjective_unique hl₁ hl₂ hl₁' hl₂' hmin hmin'
  exact Prod.ext heq.1.symm heq.2.symm

end KKTAndCoercivity

/-! ### Strict monotonicity and unique solvability in single-multiplier regimes -/

section SingleMultiplier

/-- Strict antitone property of `l₁ ↦ zeta 1 l₁ 0 / zeta 0 l₁ 0` on `ℝ`. -/
theorem strictAnti_div_zeta_zero_right_one :
    StrictAnti (fun l₁ : ℝ ↦ zeta 1 l₁ 0 / zeta 0 l₁ 0) := by
  intro a b hab
  have hj := jeffreys_zeta_pos (l₁ := a) (l₂ := 0) (l₁' := b) (l₂' := 0) (Or.inl hab.ne')
  simp only [sub_self, zero_mul, add_zero] at hj
  have hba : 0 < b - a := sub_pos.mpr hab
  have hneg : zeta 1 b 0 / zeta 0 b 0 - zeta 1 a 0 / zeta 0 a 0 < 0 := by
    nlinarith
  exact sub_neg.mp hneg

/-- Existence and uniqueness of the positive multiplier `l₁ > 0` in the single-first-moment regime
for `0 < α₁ < 1 / 2`. -/
theorem existsUnique_case2_multiplier {α₁ : ℝ} (hα₁_pos : 0 < α₁) (hα₁_lt : α₁ < 1 / 2) :
    ∃! l₁ : ℝ, 0 < l₁ ∧ 1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) = α₁ := by
  let φ : ℝ → ℝ := fun l₁ ↦ zeta 1 l₁ 0 / zeta 0 l₁ 0
  have hcont : Continuous φ :=
    ((continuous_zeta 1).comp (continuous_id.prodMk continuous_const)).div
      ((continuous_zeta 0).comp (continuous_id.prodMk continuous_const))
      fun x ↦ (zeta_pos 0 x 0).ne'
  set R : ℝ := 2 / α₁
  have hR_pos : 0 < R := by positivity
  have hφ0 : φ 0 = 1 / 2 := by
    simp [φ, zeta_zero_zero.1, zeta_zero_zero.2.1]
  have hφR : φ R ≤ α₁ / 2 := by
    change zeta 1 R 0 / zeta 0 R 0 ≤ α₁ / 2
    rw [div_zeta_zero_right_one hR_pos.ne']
    have hexp_pos : 0 < Real.exp (-R) := Real.exp_pos _
    have hexp_lt : Real.exp (-R) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hR_pos)
    have hterm_nn : 0 ≤ Real.exp (-R) / (1 - Real.exp (-R)) :=
      div_nonneg hexp_pos.le (sub_pos.mpr hexp_lt).le
    have hinv : 1 / R = α₁ / 2 := by
      dsimp only [R]
      field_simp [hα₁_pos.ne']
    linarith
  have hmem_ivt : α₁ ∈ Set.Icc (φ R) (φ 0) := ⟨by linarith, by linarith⟩
  obtain ⟨l₁, hl₁_mem, hl₁_eq⟩ :=
    intermediate_value_Icc' hR_pos.le hcont.continuousOn hmem_ivt
  have hl₁_pos : 0 < l₁ := by
    refine lt_of_le_of_ne hl₁_mem.1 (fun h0 ↦ ?_)
    rw [← h0, hφ0] at hl₁_eq
    linarith
  refine ⟨l₁, ⟨hl₁_pos, (div_zeta_zero_right_one hl₁_pos.ne').symm.trans hl₁_eq⟩, ?_⟩
  intro l₁' ⟨hl₁'_pos, hl₁'_eq⟩
  have hφ_eq : φ l₁' = φ l₁ := by
    dsimp only [φ]
    rw [div_zeta_zero_right_one hl₁'_pos.ne', hl₁'_eq, ← hl₁_eq]
  exact strictAnti_div_zeta_zero_right_one.injective hφ_eq

/-- Strict antitone property of `l₂ ↦ zeta 2 0 l₂ / zeta 0 0 l₂` on `ℝ`. -/
theorem strictAnti_div_zeta_zero_left_two :
    StrictAnti (fun l₂ : ℝ ↦ zeta 2 0 l₂ / zeta 0 0 l₂) := by
  intro a b hab
  have hj := jeffreys_zeta_pos (l₁ := 0) (l₂ := a) (l₁' := 0) (l₂' := b) (Or.inr hab.ne')
  simp only [sub_self, zero_mul, zero_add] at hj
  have hba : 0 < b - a := sub_pos.mpr hab
  have hneg : zeta 2 0 b / zeta 0 0 b - zeta 2 0 a / zeta 0 0 a < 0 := by
    nlinarith
  exact sub_neg.mp hneg

/-- Existence and uniqueness of the positive multiplier `l₂ > 0` in the single-second-moment regime
for `0 < α₂ < 1 / 3`. -/
theorem existsUnique_case3_multiplier {α₂ : ℝ} (hα₂_pos : 0 < α₂) (hα₂_lt : α₂ < 1 / 3) :
    ∃! l₂ : ℝ, 0 < l₂ ∧
      2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - α₂) *
        (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) = Real.exp (-l₂) := by
  let ψ : ℝ → ℝ := fun l₂ ↦ zeta 2 0 l₂ / zeta 0 0 l₂
  have hcont : Continuous ψ :=
    ((continuous_zeta 2).comp (continuous_const.prodMk continuous_id)).div
      ((continuous_zeta 0).comp (continuous_const.prodMk continuous_id))
      fun x ↦ (zeta_pos 0 0 x).ne'
  set R : ℝ := 1 / (2 * α₂)
  have hR_pos : 0 < R := by positivity
  have hψ0 : ψ 0 = 1 / 3 := by
    simp [ψ, zeta_zero_zero.1, zeta_zero_zero.2.2]
  have hψR : ψ R < α₂ := by
    change zeta 2 0 R / zeta 0 0 R < α₂
    have hz0 : 0 < zeta 0 0 R := zeta_pos 0 0 R
    have rec2 := zeta_rec_succ 0 0 R
    simp only [zero_mul, add_zero, Nat.cast_zero, zero_add, one_mul] at rec2
    have hexp_pos : 0 < Real.exp (-R) := Real.exp_pos _
    have hlt_zeta : 2 * R * zeta 2 0 R < zeta 0 0 R := by linarith
    have hdiv : zeta 2 0 R / zeta 0 0 R < 1 / (2 * R) := by
      rw [div_lt_div_iff₀ hz0 (by positivity)]
      linarith
    have hinv : 1 / (2 * R) = α₂ := by
      dsimp only [R]
      field_simp [hα₂_pos.ne']
    rwa [hinv] at hdiv
  have hmem_ivt : α₂ ∈ Set.Icc (ψ R) (ψ 0) := ⟨hψR.le, by linarith⟩
  obtain ⟨l₂, hl₂_mem, hl₂_eq⟩ :=
    intermediate_value_Icc' hR_pos.le hcont.continuousOn hmem_ivt
  have hl₂_pos : 0 < l₂ := by
    refine lt_of_le_of_ne hl₂_mem.1 (fun h0 ↦ ?_)
    rw [← h0, hψ0] at hl₂_eq
    linarith
  refine ⟨l₂, ⟨hl₂_pos, (div_zeta_zero_left_two_eq_iff hl₂_pos α₂).mp hl₂_eq⟩, ?_⟩
  intro l₂' ⟨hl₂'_pos, hl₂'_eq⟩
  have hψ_eq : ψ l₂' = ψ l₂ := by
    dsimp only [ψ]
    rw [(div_zeta_zero_left_two_eq_iff hl₂'_pos α₂).mpr hl₂'_eq, ← hl₂_eq]
  exact strictAnti_div_zeta_zero_left_two.injective hψ_eq

end SingleMultiplier

/-! ### Asymptotic high-SNR capacity theorem across all four regimes -/

section Theorem1

private lemma case1_kkt_iff (α₁ α₂ : ℝ) :
    (1 / 2 ≤ α₁ ∧ 1 / 3 ≤ α₂) ↔
      (0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧
        zeta 1 0 0 / zeta 0 0 0 ≤ α₁ ∧
        zeta 2 0 0 / zeta 0 0 0 ≤ α₂ ∧
        (0 : ℝ) * (zeta 1 0 0 / zeta 0 0 0 - α₁) = 0 ∧
        (0 : ℝ) * (zeta 2 0 0 / zeta 0 0 0 - α₂) = 0) := by
  simp [zeta_zero_zero.1, zeta_zero_zero.2.1, zeta_zero_zero.2.2]

private lemma case2_kkt_iff {α₁ α₂ l₁ : ℝ} (hl₁ : 0 < l₁) :
    (1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) = α₁ ∧
        2 / l₁ ^ 2 - Real.exp (-l₁) * (1 + 2 / l₁) / (1 - Real.exp (-l₁)) ≤ α₂) ↔
      (0 ≤ l₁ ∧ 0 ≤ (0 : ℝ) ∧
        zeta 1 l₁ 0 / zeta 0 l₁ 0 ≤ α₁ ∧
        zeta 2 l₁ 0 / zeta 0 l₁ 0 ≤ α₂ ∧
        l₁ * (zeta 1 l₁ 0 / zeta 0 l₁ 0 - α₁) = 0 ∧
        (0 : ℝ) * (zeta 2 l₁ 0 / zeta 0 l₁ 0 - α₂) = 0) := by
  rw [← div_zeta_zero_right_one hl₁.ne', ← div_zeta_zero_right_two hl₁.ne']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hl₁.le, le_rfl, h1.le, h2, by simp [h1], by simp⟩
  · rintro ⟨_, _, _, h2, hcs1, _⟩
    rcases mul_eq_zero.mp hcs1 with h0 | hsub
    · exact absurd h0 hl₁.ne'
    · exact ⟨sub_eq_zero.mp hsub, h2⟩

private lemma case3_kkt_iff {α₁ α₂ l₂ : ℝ} (hl₂ : 0 < l₂) :
    (2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - α₂) *
          (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) = Real.exp (-l₂) ∧
        1 - Real.exp (-l₂) ≤
          2 * Real.sqrt (Real.pi * l₂) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂)))) ↔
      (0 ≤ (0 : ℝ) ∧ 0 ≤ l₂ ∧
        zeta 1 0 l₂ / zeta 0 0 l₂ ≤ α₁ ∧
        zeta 2 0 l₂ / zeta 0 0 l₂ ≤ α₂ ∧
        (0 : ℝ) * (zeta 1 0 l₂ / zeta 0 0 l₂ - α₁) = 0 ∧
        l₂ * (zeta 2 0 l₂ / zeta 0 0 l₂ - α₂) = 0) := by
  rw [← div_zeta_zero_left_two_eq_iff hl₂ α₂, ← div_zeta_zero_left_one_le_iff hl₂ α₁]
  constructor
  · rintro ⟨h2, h1⟩
    exact ⟨le_rfl, hl₂.le, h1, h2.le, by simp, by simp [h2]⟩
  · rintro ⟨_, _, h1, _, _, hcs2⟩
    rcases mul_eq_zero.mp hcs2 with h0 | hsub
    · exact absurd h0 hl₂.ne'
    · exact ⟨sub_eq_zero.mp hsub, h1⟩

private lemma case4_kkt_iff {α₁ α₂ l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    (Real.sqrt (Real.pi * l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) * (2 * α₁ + l₁ / l₂) *
          (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
            gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) =
          1 - Real.exp (-(l₁ + l₂)) ∧
        Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) *
          (α₂ - (2 * l₂ + l₁ ^ 2) / (4 * l₂ ^ 2)) *
          (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
            gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) =
          (2 * l₂)⁻¹ * Real.exp (-(l₁ + l₂)) * (l₁ / (2 * l₂) - 1) -
            l₁ / (4 * l₂ ^ 2)) ↔
      (0 ≤ l₁ ∧ 0 ≤ l₂ ∧
        zeta 1 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₁ ∧
        zeta 2 l₁ l₂ / zeta 0 l₁ l₂ ≤ α₂ ∧
        l₁ * (zeta 1 l₁ l₂ / zeta 0 l₁ l₂ - α₁) = 0 ∧
        l₂ * (zeta 2 l₁ l₂ / zeta 0 l₁ l₂ - α₂) = 0) := by
  rw [← div_zeta_one_eq_iff l₁ hl₂ α₁, ← div_zeta_two_eq_iff l₁ hl₂ α₂]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hl₁.le, hl₂.le, h1.le, h2.le, by simp [h1], by simp [h2]⟩
  · rintro ⟨_, _, _, _, hcs1, hcs2⟩
    rcases mul_eq_zero.mp hcs1 with h01 | hsub1
    · exact absurd h01 hl₁.ne'
    · rcases mul_eq_zero.mp hcs2 with h02 | hsub2
      · exact absurd h02 hl₂.ne'
      · exact ⟨sub_eq_zero.mp hsub1, sub_eq_zero.mp hsub2⟩

/-- High-SNR capacity asymptotics (`Tendsto`) when both moment constraints are inactive:
`1 / 2 ≤ α₁` and `1 / 3 ≤ α₂`. -/
theorem theorem_1_case1 {σ α₁ α₂ : ℝ} (hσ : 0 < σ) (hα₁ : 1 / 2 ≤ α₁) (hα₂ : 1 / 3 ≤ α₂) :
    Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A -
        Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)))
      atTop (nhds 0) := by
  obtain ⟨hl0, hr0, h1, h2, hcs1, hcs2⟩ := (case1_kkt_iff α₁ α₂).mp ⟨hα₁, hα₂⟩
  have hlim := tendsto_channelCapacity_sub_log_of_kkt hσ hl0 hr0 h1 h2 hcs1 hcs2
  simpa [zeta_zero_zero.1] using hlim

/-- High-SNR capacity asymptotics (`limsup`) when both moment constraints are inactive:
`1 / 2 ≤ α₁` and `1 / 3 ≤ α₂`. -/
theorem limsup_theorem_1_case1 {σ α₁ α₂ : ℝ} (hσ : 0 < σ) (hα₁ : 1 / 2 ≤ α₁) (hα₂ : 1 / 3 ≤ α₂) :
    Filter.limsup (fun A ↦ channelCapacity σ α₁ α₂ A -
        Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2))) Filter.atTop = 0 :=
  (theorem_1_case1 hσ hα₁ hα₂).limsup_eq

/-- High-SNR capacity asymptotics (`Tendsto`) when only the first-moment constraint is active. -/
theorem theorem_1_case2 {σ α₁ α₂ l₁ : ℝ} (hσ : 0 < σ) (hl₁ : 0 < l₁)
    (h1 : 1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) = α₁)
    (h2 : 2 / l₁ ^ 2 - Real.exp (-l₁) * (1 + 2 / l₁) / (1 - Real.exp (-l₁)) ≤ α₂) :
    Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A -
        Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)))
      atTop (nhds (Real.log (zeta 0 l₁ 0) + l₁ * α₁)) := by
  obtain ⟨hl0, hr0, hk1, hk2, hcs1, hcs2⟩ := (case2_kkt_iff hl₁).mp ⟨h1, h2⟩
  have hlim := tendsto_channelCapacity_sub_log_of_kkt hσ hl0 hr0 hk1 hk2 hcs1 hcs2
  simpa using hlim

/-- High-SNR capacity asymptotics (`limsup`) when only the first-moment constraint is active. -/
theorem limsup_theorem_1_case2 {σ α₁ α₂ l₁ : ℝ} (hσ : 0 < σ) (hl₁ : 0 < l₁)
    (h1 : 1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) = α₁)
    (h2 : 2 / l₁ ^ 2 - Real.exp (-l₁) * (1 + 2 / l₁) / (1 - Real.exp (-l₁)) ≤ α₂) :
    Filter.limsup (fun A ↦ channelCapacity σ α₁ α₂ A -
        Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2))) Filter.atTop =
      Real.log (zeta 0 l₁ 0) + l₁ * α₁ :=
  (theorem_1_case2 hσ hl₁ h1 h2).limsup_eq

/-- High-SNR capacity asymptotics (`Tendsto`) when only the second-moment constraint is active. -/
theorem theorem_1_case3 {σ α₁ α₂ l₂ : ℝ} (hσ : 0 < σ) (hl₂ : 0 < l₂)
    (h2 : 2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - α₂) *
      (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) = Real.exp (-l₂))
    (h1 : 1 - Real.exp (-l₂) ≤
      2 * Real.sqrt (Real.pi * l₂) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂)))) :
    Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A -
        Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)))
      atTop (nhds (Real.log (zeta 0 0 l₂) + l₂ * α₂)) := by
  obtain ⟨hl0, hr0, hk1, hk2, hcs1, hcs2⟩ := (case3_kkt_iff hl₂).mp ⟨h2, h1⟩
  have hlim := tendsto_channelCapacity_sub_log_of_kkt hσ hl0 hr0 hk1 hk2 hcs1 hcs2
  simpa using hlim

/-- High-SNR capacity asymptotics (`limsup`) when only the second-moment constraint is active. -/
theorem limsup_theorem_1_case3 {σ α₁ α₂ l₂ : ℝ} (hσ : 0 < σ) (hl₂ : 0 < l₂)
    (h2 : 2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - α₂) *
      (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) = Real.exp (-l₂))
    (h1 : 1 - Real.exp (-l₂) ≤
      2 * Real.sqrt (Real.pi * l₂) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂)))) :
    Filter.limsup (fun A ↦ channelCapacity σ α₁ α₂ A -
        Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2))) Filter.atTop =
      Real.log (zeta 0 0 l₂) + l₂ * α₂ :=
  (theorem_1_case3 hσ hl₂ h2 h1).limsup_eq

/-- Existence and uniqueness of the positive multiplier pair `(l₁, l₂) ∈ (0, ∞) × (0, ∞)` when
both moment constraints are active. -/
theorem existsUnique_case4_multipliers {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hc1 : ¬ (1 / 2 ≤ α₁ ∧ 1 / 3 ≤ α₂))
    (hc2 : ¬ ∃ l₁ : ℝ, 0 < l₁ ∧
      1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) = α₁ ∧
      2 / l₁ ^ 2 - Real.exp (-l₁) * (1 + 2 / l₁) / (1 - Real.exp (-l₁)) ≤ α₂)
    (hc3 : ¬ ∃ l₂ : ℝ, 0 < l₂ ∧
      2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - α₂) *
        (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) = Real.exp (-l₂) ∧
      1 - Real.exp (-l₂) ≤
        2 * Real.sqrt (Real.pi * l₂) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂)))) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      (Real.sqrt (Real.pi * p.2) * Real.exp (p.1 ^ 2 / (4 * p.2)) * (2 * α₁ + p.1 / p.2) *
        (gaussianQ (p.1 / Real.sqrt (2 * p.2)) -
          gaussianQ ((p.1 + 2 * p.2) / Real.sqrt (2 * p.2))) =
        1 - Real.exp (-(p.1 + p.2))) ∧
      (Real.sqrt (Real.pi / p.2) * Real.exp (p.1 ^ 2 / (4 * p.2)) *
        (α₂ - (2 * p.2 + p.1 ^ 2) / (4 * p.2 ^ 2)) *
        (gaussianQ (p.1 / Real.sqrt (2 * p.2)) -
          gaussianQ ((p.1 + 2 * p.2) / Real.sqrt (2 * p.2))) =
        (2 * p.2)⁻¹ * Real.exp (-(p.1 + p.2)) * (p.1 / (2 * p.2) - 1) -
          p.1 / (4 * p.2 ^ 2)) := by
  obtain ⟨l₁, l₂, hl₁, hl₂, h1, h2, hcs1, hcs2⟩ := exists_kkt_multipliers hα₁ hα₂
  have hl₁_pos : 0 < l₁ := by
    refine lt_of_le_of_ne hl₁ (fun h0 ↦ ?_)
    rw [← h0] at h1 h2 hcs2
    rcases eq_or_lt_of_le hl₂ with h2_0 | hl₂_pos
    · rw [← h2_0] at h1 h2
      exact hc1 ((case1_kkt_iff α₁ α₂).mpr ⟨le_rfl, le_rfl, h1, h2, by simp, by simp⟩)
    · exact hc3 ⟨l₂, hl₂_pos, (case3_kkt_iff hl₂_pos).mpr
        ⟨le_rfl, hl₂, h1, h2, by simp, hcs2⟩⟩
  have hl₂_pos : 0 < l₂ := by
    refine lt_of_le_of_ne hl₂ (fun h0 ↦ ?_)
    rw [← h0] at h1 h2 hcs1
    exact hc2 ⟨l₁, hl₁_pos, (case2_kkt_iff hl₁_pos).mpr
      ⟨hl₁, le_rfl, h1, h2, hcs1, by simp⟩⟩
  obtain ⟨heq1, heq2⟩ := (case4_kkt_iff hl₁_pos hl₂_pos).mpr ⟨hl₁, hl₂, h1, h2, hcs1, hcs2⟩
  refine ⟨(l₁, l₂), ⟨hl₁_pos, hl₂_pos, heq1, heq2⟩, ?_⟩
  rintro ⟨l₁', l₂'⟩ ⟨hl₁'_pos, hl₂'_pos, heq1', heq2'⟩
  obtain ⟨hl₁', hl₂', h1', h2', hcs1', hcs2'⟩ :=
    (case4_kkt_iff hl₁'_pos hl₂'_pos).mp ⟨heq1', heq2'⟩
  have hu := kkt_multipliers_unique hl₁ hl₂ h1 h2 hcs1 hcs2 hl₁' hl₂' h1' h2' hcs1' hcs2'
  exact Prod.ext hu.1 hu.2

/-- High-SNR capacity asymptotics (`Tendsto`) when both moment constraints are active. -/
theorem theorem_1_case4 {σ α₁ α₂ l₁ l₂ : ℝ} (hσ : 0 < σ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (h1 : Real.sqrt (Real.pi * l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) * (2 * α₁ + l₁ / l₂) *
      (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
        gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) =
      1 - Real.exp (-(l₁ + l₂)))
    (h2 : Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) *
      (α₂ - (2 * l₂ + l₁ ^ 2) / (4 * l₂ ^ 2)) *
      (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
        gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) =
      (2 * l₂)⁻¹ * Real.exp (-(l₁ + l₂)) * (l₁ / (2 * l₂) - 1) - l₁ / (4 * l₂ ^ 2)) :
    Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A -
        Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)))
      atTop (nhds (Real.log (zeta 0 l₁ l₂) + l₁ * α₁ + l₂ * α₂)) := by
  obtain ⟨hl0, hr0, hk1, hk2, hcs1, hcs2⟩ := (case4_kkt_iff hl₁ hl₂).mp ⟨h1, h2⟩
  exact tendsto_channelCapacity_sub_log_of_kkt hσ hl0 hr0 hk1 hk2 hcs1 hcs2

/-- High-SNR capacity asymptotics (`limsup`) when both moment constraints are active. -/
theorem limsup_theorem_1_case4 {σ α₁ α₂ l₁ l₂ : ℝ} (hσ : 0 < σ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (h1 : Real.sqrt (Real.pi * l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) * (2 * α₁ + l₁ / l₂) *
      (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
        gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) =
      1 - Real.exp (-(l₁ + l₂)))
    (h2 : Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) *
      (α₂ - (2 * l₂ + l₁ ^ 2) / (4 * l₂ ^ 2)) *
      (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
        gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) =
      (2 * l₂)⁻¹ * Real.exp (-(l₁ + l₂)) * (l₁ / (2 * l₂) - 1) - l₁ / (4 * l₂ ^ 2)) :
    Filter.limsup (fun A ↦ channelCapacity σ α₁ α₂ A -
        Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2))) Filter.atTop =
      Real.log (zeta 0 l₁ l₂) + l₁ * α₁ + l₂ * α₂ :=
  (theorem_1_case4 hσ hl₁ hl₂ h1 h2).limsup_eq

/-- Existence, uniqueness, and high-SNR capacity asymptotics in the dual-multiplier regime from
exclusion of the first three regimes. -/
theorem theorem_1_case4_of_not_cases {σ α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hσ : 0 < σ)
    (hc1 : ¬ (1 / 2 ≤ α₁ ∧ 1 / 3 ≤ α₂))
    (hc2 : ¬ ∃ l₁ : ℝ, 0 < l₁ ∧
      1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) = α₁ ∧
      2 / l₁ ^ 2 - Real.exp (-l₁) * (1 + 2 / l₁) / (1 - Real.exp (-l₁)) ≤ α₂)
    (hc3 : ¬ ∃ l₂ : ℝ, 0 < l₂ ∧
      2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - α₂) *
        (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) = Real.exp (-l₂) ∧
      1 - Real.exp (-l₂) ≤
        2 * Real.sqrt (Real.pi * l₂) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂)))) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      (Real.sqrt (Real.pi * p.2) * Real.exp (p.1 ^ 2 / (4 * p.2)) * (2 * α₁ + p.1 / p.2) *
        (gaussianQ (p.1 / Real.sqrt (2 * p.2)) -
          gaussianQ ((p.1 + 2 * p.2) / Real.sqrt (2 * p.2))) =
        1 - Real.exp (-(p.1 + p.2))) ∧
      (Real.sqrt (Real.pi / p.2) * Real.exp (p.1 ^ 2 / (4 * p.2)) *
        (α₂ - (2 * p.2 + p.1 ^ 2) / (4 * p.2 ^ 2)) *
        (gaussianQ (p.1 / Real.sqrt (2 * p.2)) -
          gaussianQ ((p.1 + 2 * p.2) / Real.sqrt (2 * p.2))) =
        (2 * p.2)⁻¹ * Real.exp (-(p.1 + p.2)) * (p.1 / (2 * p.2) - 1) -
          p.1 / (4 * p.2 ^ 2)) ∧
      Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A -
          Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)))
        atTop (nhds (Real.log (zeta 0 p.1 p.2) + p.1 * α₁ + p.2 * α₂)) ∧
      Filter.limsup (fun A ↦ channelCapacity σ α₁ α₂ A -
          Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2))) Filter.atTop =
        Real.log (zeta 0 p.1 p.2) + p.1 * α₁ + p.2 * α₂ := by
  obtain ⟨⟨l₁, l₂⟩, ⟨hl₁, hl₂, heq1, heq2⟩, huniq⟩ :=
    existsUnique_case4_multipliers hα₁ hα₂ hc1 hc2 hc3
  refine ⟨(l₁, l₂), ⟨hl₁, hl₂, heq1, heq2,
    theorem_1_case4 hσ hl₁ hl₂ heq1 heq2, limsup_theorem_1_case4 hσ hl₁ hl₂ heq1 heq2⟩, ?_⟩
  rintro ⟨l₁', l₂'⟩ ⟨hl₁', hl₂', heq1', heq2', _, _⟩
  exact huniq (l₁', l₂') ⟨hl₁', hl₂', heq1', heq2'⟩

/-- Mutual exclusiveness of the four high-SNR parameter regimes for all `α₁, α₂ : ℝ`. -/
theorem highSNR_regimes_pairwise_disjoint (α₁ α₂ : ℝ) :
    let c1 := 1 / 2 ≤ α₁ ∧ 1 / 3 ≤ α₂
    let c2 := ∃ l₁ : ℝ, 0 < l₁ ∧
      1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) = α₁ ∧
      2 / l₁ ^ 2 - Real.exp (-l₁) * (1 + 2 / l₁) / (1 - Real.exp (-l₁)) ≤ α₂
    let c3 := ∃ l₂ : ℝ, 0 < l₂ ∧
      2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - α₂) *
        (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) = Real.exp (-l₂) ∧
      1 - Real.exp (-l₂) ≤
        2 * Real.sqrt (Real.pi * l₂) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂)))
    let c4 := ∃ l₁ l₂ : ℝ, 0 < l₁ ∧ 0 < l₂ ∧
      (Real.sqrt (Real.pi * l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) * (2 * α₁ + l₁ / l₂) *
        (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
          gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) =
        1 - Real.exp (-(l₁ + l₂))) ∧
      (Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) *
        (α₂ - (2 * l₂ + l₁ ^ 2) / (4 * l₂ ^ 2)) *
        (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
          gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) =
        (2 * l₂)⁻¹ * Real.exp (-(l₁ + l₂)) * (l₁ / (2 * l₂) - 1) -
          l₁ / (4 * l₂ ^ 2))
    ¬ (c1 ∧ c2) ∧ ¬ (c1 ∧ c3) ∧ ¬ (c1 ∧ c4) ∧ ¬ (c2 ∧ c3) ∧ ¬ (c2 ∧ c4) ∧ ¬ (c3 ∧ c4) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, ⟨l₁, hl₁, h2a, h2b⟩⟩
    obtain ⟨k1a, k1b, k1c, k1d, k1e, k1f⟩ := (case1_kkt_iff α₁ α₂).mp h1
    obtain ⟨k2a, k2b, k2c, k2d, k2e, k2f⟩ := (case2_kkt_iff hl₁).mp ⟨h2a, h2b⟩
    have hu := kkt_multipliers_unique k1a k1b k1c k1d k1e k1f k2a k2b k2c k2d k2e k2f
    linarith
  · rintro ⟨h1, ⟨l₂, hl₂, h3a, h3b⟩⟩
    obtain ⟨k1a, k1b, k1c, k1d, k1e, k1f⟩ := (case1_kkt_iff α₁ α₂).mp h1
    obtain ⟨k3a, k3b, k3c, k3d, k3e, k3f⟩ := (case3_kkt_iff hl₂).mp ⟨h3a, h3b⟩
    have hu := kkt_multipliers_unique k1a k1b k1c k1d k1e k1f k3a k3b k3c k3d k3e k3f
    linarith
  · rintro ⟨h1, ⟨l₁, l₂, hl₁, _, h4a, h4b⟩⟩
    obtain ⟨k1a, k1b, k1c, k1d, k1e, k1f⟩ := (case1_kkt_iff α₁ α₂).mp h1
    obtain ⟨k4a, k4b, k4c, k4d, k4e, k4f⟩ := (case4_kkt_iff hl₁ (by assumption)).mp ⟨h4a, h4b⟩
    have hu := kkt_multipliers_unique k1a k1b k1c k1d k1e k1f k4a k4b k4c k4d k4e k4f
    linarith
  · rintro ⟨⟨l₁, hl₁, h2a, h2b⟩, ⟨l₂, hl₂, h3a, h3b⟩⟩
    obtain ⟨k2a, k2b, k2c, k2d, k2e, k2f⟩ := (case2_kkt_iff hl₁).mp ⟨h2a, h2b⟩
    obtain ⟨k3a, k3b, k3c, k3d, k3e, k3f⟩ := (case3_kkt_iff hl₂).mp ⟨h3a, h3b⟩
    have hu := kkt_multipliers_unique k2a k2b k2c k2d k2e k2f k3a k3b k3c k3d k3e k3f
    linarith
  · rintro ⟨⟨l₁, hl₁, h2a, h2b⟩, ⟨l₁', l₂', hl₁', hl₂', h4a, h4b⟩⟩
    obtain ⟨k2a, k2b, k2c, k2d, k2e, k2f⟩ := (case2_kkt_iff hl₁).mp ⟨h2a, h2b⟩
    obtain ⟨k4a, k4b, k4c, k4d, k4e, k4f⟩ := (case4_kkt_iff hl₁' hl₂').mp ⟨h4a, h4b⟩
    have hu := kkt_multipliers_unique k2a k2b k2c k2d k2e k2f k4a k4b k4c k4d k4e k4f
    linarith
  · rintro ⟨⟨l₂, hl₂, h3a, h3b⟩, ⟨l₁', l₂', hl₁', hl₂', h4a, h4b⟩⟩
    obtain ⟨k3a, k3b, k3c, k3d, k3e, k3f⟩ := (case3_kkt_iff hl₂).mp ⟨h3a, h3b⟩
    obtain ⟨k4a, k4b, k4c, k4d, k4e, k4f⟩ := (case4_kkt_iff hl₁' hl₂').mp ⟨h4a, h4b⟩
    have hu := kkt_multipliers_unique k3a k3b k3c k3d k3e k3f k4a k4b k4c k4d k4e k4f
    linarith

/-- Exhaustive partition of `(0, ∞) × (0, ∞)` into the four high-SNR regimes. -/
theorem highSNR_regimes_partition {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    (1 / 2 ≤ α₁ ∧ 1 / 3 ≤ α₂) ∨
      (∃ l₁ : ℝ, 0 < l₁ ∧
        1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) = α₁ ∧
        2 / l₁ ^ 2 - Real.exp (-l₁) * (1 + 2 / l₁) / (1 - Real.exp (-l₁)) ≤ α₂) ∨
      (∃ l₂ : ℝ, 0 < l₂ ∧
        2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - α₂) *
          (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) = Real.exp (-l₂) ∧
        1 - Real.exp (-l₂) ≤
          2 * Real.sqrt (Real.pi * l₂) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂)))) ∨
      (∃ l₁ l₂ : ℝ, 0 < l₁ ∧ 0 < l₂ ∧
        (Real.sqrt (Real.pi * l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) * (2 * α₁ + l₁ / l₂) *
          (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
            gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) =
          1 - Real.exp (-(l₁ + l₂))) ∧
        (Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) *
          (α₂ - (2 * l₂ + l₁ ^ 2) / (4 * l₂ ^ 2)) *
          (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
            gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) =
          (2 * l₂)⁻¹ * Real.exp (-(l₁ + l₂)) * (l₁ / (2 * l₂) - 1) -
            l₁ / (4 * l₂ ^ 2))) := by
  by_cases hc1 : 1 / 2 ≤ α₁ ∧ 1 / 3 ≤ α₂
  · exact Or.inl hc1
  · by_cases hc2 : ∃ l₁ : ℝ, 0 < l₁ ∧
        1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) = α₁ ∧
        2 / l₁ ^ 2 - Real.exp (-l₁) * (1 + 2 / l₁) / (1 - Real.exp (-l₁)) ≤ α₂
    · exact Or.inr (Or.inl hc2)
    · by_cases hc3 : ∃ l₂ : ℝ, 0 < l₂ ∧
          2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - α₂) *
            (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) = Real.exp (-l₂) ∧
          1 - Real.exp (-l₂) ≤
            2 * Real.sqrt (Real.pi * l₂) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂)))
      · exact Or.inr (Or.inr (Or.inl hc3))
      · obtain ⟨⟨l₁, l₂⟩, ⟨hl₁, hl₂, h4a, h4b⟩, _⟩ :=
          existsUnique_case4_multipliers hα₁ hα₂ hc1 hc2 hc3
        exact Or.inr (Or.inr (Or.inr ⟨l₁, l₂, hl₁, hl₂, h4a, h4b⟩))

section MasterTheorem

attribute [local instance] Classical.propDecidable

/-- Complete four-regime asymptotic high-SNR capacity characterization across all `0 < α₁`,
`0 < α₂`, and `0 < σ`, including unique multiplier existence and both `Filter.Tendsto` and
`Filter.limsup` asymptotics. -/
theorem theorem_1_high_snr {σ α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hσ : 0 < σ) :
    if 1 / 2 ≤ α₁ ∧ 1 / 3 ≤ α₂ then
      Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A -
          Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)))
        atTop (nhds 0) ∧
      Filter.limsup (fun A ↦ channelCapacity σ α₁ α₂ A -
          Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2))) Filter.atTop = 0
    else if ∃ l₁ : ℝ, 0 < l₁ ∧
        1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) = α₁ ∧
        2 / l₁ ^ 2 - Real.exp (-l₁) * (1 + 2 / l₁) / (1 - Real.exp (-l₁)) ≤ α₂ then
      ∃! l₁ : ℝ, 0 < l₁ ∧
        1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) = α₁ ∧
        2 / l₁ ^ 2 - Real.exp (-l₁) * (1 + 2 / l₁) / (1 - Real.exp (-l₁)) ≤ α₂ ∧
        Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A -
            Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)))
          atTop (nhds (Real.log (zeta 0 l₁ 0) + l₁ * α₁)) ∧
        Filter.limsup (fun A ↦ channelCapacity σ α₁ α₂ A -
            Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2))) Filter.atTop =
          Real.log (zeta 0 l₁ 0) + l₁ * α₁
    else if ∃ l₂ : ℝ, 0 < l₂ ∧
        2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - α₂) *
          (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) = Real.exp (-l₂) ∧
        1 - Real.exp (-l₂) ≤
          2 * Real.sqrt (Real.pi * l₂) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) then
      ∃! l₂ : ℝ, 0 < l₂ ∧
        2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - α₂) *
          (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) = Real.exp (-l₂) ∧
        1 - Real.exp (-l₂) ≤
          2 * Real.sqrt (Real.pi * l₂) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) ∧
        Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A -
            Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)))
          atTop (nhds (Real.log (zeta 0 0 l₂) + l₂ * α₂)) ∧
        Filter.limsup (fun A ↦ channelCapacity σ α₁ α₂ A -
            Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2))) Filter.atTop =
          Real.log (zeta 0 0 l₂) + l₂ * α₂
    else
      ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
        (Real.sqrt (Real.pi * p.2) * Real.exp (p.1 ^ 2 / (4 * p.2)) * (2 * α₁ + p.1 / p.2) *
          (gaussianQ (p.1 / Real.sqrt (2 * p.2)) -
            gaussianQ ((p.1 + 2 * p.2) / Real.sqrt (2 * p.2))) =
          1 - Real.exp (-(p.1 + p.2))) ∧
        (Real.sqrt (Real.pi / p.2) * Real.exp (p.1 ^ 2 / (4 * p.2)) *
          (α₂ - (2 * p.2 + p.1 ^ 2) / (4 * p.2 ^ 2)) *
          (gaussianQ (p.1 / Real.sqrt (2 * p.2)) -
            gaussianQ ((p.1 + 2 * p.2) / Real.sqrt (2 * p.2))) =
          (2 * p.2)⁻¹ * Real.exp (-(p.1 + p.2)) * (p.1 / (2 * p.2) - 1) -
            p.1 / (4 * p.2 ^ 2)) ∧
        Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A -
            Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2)))
          atTop (nhds (Real.log (zeta 0 p.1 p.2) + p.1 * α₁ + p.2 * α₂)) ∧
        Filter.limsup (fun A ↦ channelCapacity σ α₁ α₂ A -
            Real.log (A / Real.sqrt (2 * Real.pi * Real.exp 1 * σ ^ 2))) Filter.atTop =
          Real.log (zeta 0 p.1 p.2) + p.1 * α₁ + p.2 * α₂ := by
  split_ifs with hc1 hc2 hc3
  · exact ⟨theorem_1_case1 hσ hc1.1 hc1.2, limsup_theorem_1_case1 hσ hc1.1 hc1.2⟩
  · obtain ⟨l₁, hl₁, h1, h2⟩ := hc2
    refine ⟨l₁, ⟨hl₁, h1, h2, theorem_1_case2 hσ hl₁ h1 h2,
      limsup_theorem_1_case2 hσ hl₁ h1 h2⟩, ?_⟩
    intro l₁' ⟨hl₁', h1', h2', _, _⟩
    have heq : 1 / l₁' - Real.exp (-l₁') / (1 - Real.exp (-l₁')) =
        1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) := h1'.trans h1.symm
    rw [← div_zeta_zero_right_one hl₁'.ne', ← div_zeta_zero_right_one hl₁.ne'] at heq
    exact strictAnti_div_zeta_zero_right_one.injective heq
  · obtain ⟨l₂, hl₂, h2, h1⟩ := hc3
    refine ⟨l₂, ⟨hl₂, h2, h1, theorem_1_case3 hσ hl₂ h2 h1,
      limsup_theorem_1_case3 hσ hl₂ h2 h1⟩, ?_⟩
    intro l₂' ⟨hl₂', h2', h1', _, _⟩
    have heq : zeta 2 0 l₂' / zeta 0 0 l₂' = zeta 2 0 l₂ / zeta 0 0 l₂ := by
      rw [(div_zeta_zero_left_two_eq_iff hl₂' α₂).mpr h2',
        (div_zeta_zero_left_two_eq_iff hl₂ α₂).mpr h2]
    exact strictAnti_div_zeta_zero_left_two.injective heq
  · exact theorem_1_case4_of_not_cases hα₁ hα₂ hσ hc1 hc2 hc3

end MasterTheorem

end Theorem1

end Papers.arxiv_2102_02388
