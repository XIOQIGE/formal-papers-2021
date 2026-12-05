module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Narayanan Moothedath, Jaya Prakash
   Champati, James Gross, "Energy Efficient Sampling Policies for Edge Computing Feedback
   Systems", arXiv:2109.09474 (v1), https://arxiv.org/abs/2109.09474, DOI:
   https://doi.org/10.1109/TMC.2022.3165852. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09474.ExponentialCase
public import Papers.arxiv_2109_09474.RayleighConvexity

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Discrete-Offset Rayleigh Convexity and System Instantiations

Formalization of the discrete-offset Rayleigh convexity analysis, proof-step counterexample,
multi-step offset energy difference, optimal offset existence, and strict offset improvement from
Section 4.3, together with the concrete CPS and VAS system instantiations and joint non-vacuity
witnesses from Section 5 of Vishnu Narayanan Moothedath, Jaya Prakash Champati, and James Gross,
*"Energy Efficient Sampling Policies for Edge Computing Feedback Systems"* (`arXiv:2109.09474v1`).

## Main declarations

* `Papers.arxiv_2109_09474.rayleighDiscretePenalty`,
  `Papers.arxiv_2109_09474.rayleighSecondDerivTerm`,
  `Papers.arxiv_2109_09474.rayleighDiscretePenalty_eq_sub`: shifted discrete-offset Rayleigh
  penalty $f_n(t) = (a + b t)\sum_{k=0}^\infty \exp(-((k + n)t)^2 / (2\sigma^2))$ and its
  finite-prefix decomposition relative to `rayleighPeriodicPenalty`.
* `Papers.arxiv_2109_09474.rayleighSecondDerivTerm_two_lt_one`,
  `Papers.arxiv_2109_09474.not_monotone_rayleighSecondDerivTerm`: explicit counterexample at
  $a = 1, b = 0, \sigma = 1, t = 2$ ($k = 2$ vs. $k = 1$) disproving the claim that the second
  derivative summands are monotone in $k$.
* `Papers.arxiv_2109_09474.rayleighDiscretePenaltyDeriv`,
  `Papers.arxiv_2109_09474.rayleighDiscretePenaltyDeriv2`,
  `Papers.arxiv_2109_09474.hasDerivAt_rayleighDiscretePenalty`,
  `Papers.arxiv_2109_09474.hasDerivAt_rayleighDiscretePenaltyDeriv`,
  `Papers.arxiv_2109_09474.rayleighDiscretePenaltyDeriv2_eq_tsum`,
  `Papers.arxiv_2109_09474.rayleighDiscretePenaltyDeriv2_pos`,
  `Papers.arxiv_2109_09474.strictConvexOn_rayleighDiscretePenalty`,
  `Papers.arxiv_2109_09474.convexOn_rayleighDiscretePenalty`,
  `Papers.arxiv_2109_09474.strictConvexOn_rayleighEnergyPenalty_nat_mul`,
  `Papers.arxiv_2109_09474.convexOn_rayleighEnergyPenalty_nat_mul`,
  `Papers.arxiv_2109_09474.existsUnique_rayleighDiscreteOptInterval`,
  `Papers.arxiv_2109_09474.rayleighDiscreteOptInterval`,
  `Papers.arxiv_2109_09474.strictMin_rayleighEnergyPenalty_nat_mul`,
  `Papers.arxiv_2109_09474.isMinOn_rayleighEnergyPenalty_nat_mul`,
  `Papers.arxiv_2109_09474.energyPenalty_rayleighMeasure_nat_mul_ge`: twice
  differentiability, single-crossing second-derivative positivity, convexity on $(0, \infty)$ for
  all $n \in \mathbb{N}$, and unique inner minimizer $T_s^*(n)$ for $n \ge 1$.
* `Papers.arxiv_2109_09474.rayleighEnergyPenalty_nat_mul_sub_periodic`,
  `Papers.arxiv_2109_09474.rayleighEnergyPenalty_two_mul_lt_periodic`,
  `Papers.arxiv_2109_09474.exists_rayleigh_offset_strict_lt_periodic`,
  `Papers.arxiv_2109_09474.exists_energyPenalty_rayleighMeasure_offset_lt_periodic`,
  `Papers.arxiv_2109_09474.exists_systemEnergyPenalty_rayleighMeasure_offset_lt_periodic`,
  `Papers.arxiv_2109_09474.exists_isMinOn_rayleighEnergyPenalty_offset`,
  `Papers.arxiv_2109_09474.exists_isMinOn_energyPenalty_rayleighMeasure_offset`: exact multi-step
  offset penalty comparison, optimal offset existence on $[T_s, \infty)$, and strict benefit of an
  initial offset $\delta > T_s$ for every $(\alpha, \beta, \sigma)$.
* `Papers.arxiv_2109_09474.cpsSystemParams`, `Papers.arxiv_2109_09474.cpsRate`,
  `Papers.arxiv_2109_09474.cpsSystemParams_waitWeight_div_sampleWeight`,
  `Papers.arxiv_2109_09474.cps_offset_irrelevant_witness`: CPS system parameters and global
  offset-irrelevance witness on `expMeasure cpsRate`.
* `Papers.arxiv_2109_09474.vasSystemParams`, `Papers.arxiv_2109_09474.vasMean`,
  `Papers.arxiv_2109_09474.vasScale`,
  `Papers.arxiv_2109_09474.vasSystemParams_ratio_bounds`,
  `Papers.arxiv_2109_09474.integral_id_vasRayleighMeasure`,
  `Papers.arxiv_2109_09474.vasPeriodicOptInterval_lt_three_fourths`,
  `Papers.arxiv_2109_09474.vas_strict_offset_improvement_at_opt`: VAS system parameters,
  periodic optimum upper bound $T_s^\# < 3/4$, and strict improvement of offset sampling over all
  purely periodic policies in both energy penalty and expected total cycle energy.

## Source correspondence

* Section 4.3 (`Lemma:DiscreteConvexity`, `Algo`): `rayleighDiscretePenalty`,
  `rayleighSecondDerivTerm`, `rayleighDiscretePenalty_eq_sub`,
  `rayleighSecondDerivTerm_two_lt_one`, `not_monotone_rayleighSecondDerivTerm`,
  `rayleighDiscretePenaltyDeriv`, `rayleighDiscretePenaltyDeriv2`,
  `hasDerivAt_rayleighDiscretePenalty`, `hasDerivAt_rayleighDiscretePenaltyDeriv`,
  `rayleighDiscretePenaltyDeriv2_eq_tsum`, `rayleighDiscretePenaltyDeriv2_pos`,
  `strictConvexOn_rayleighDiscretePenalty`, `convexOn_rayleighDiscretePenalty`,
  `strictConvexOn_rayleighEnergyPenalty_nat_mul`, `convexOn_rayleighEnergyPenalty_nat_mul`,
  `existsUnique_rayleighDiscreteOptInterval`, `rayleighDiscreteOptInterval`,
  `strictMin_rayleighEnergyPenalty_nat_mul`, `isMinOn_rayleighEnergyPenalty_nat_mul`,
  `energyPenalty_rayleighMeasure_nat_mul_ge`.
* Section 4.3 (offset comparison, existence of optimal offset, and offset advantage):
  `rayleighEnergyPenalty_nat_mul_sub_periodic`, `rayleighEnergyPenalty_two_mul_lt_periodic`,
  `exists_rayleigh_offset_strict_lt_periodic`,
  `exists_energyPenalty_rayleighMeasure_offset_lt_periodic`,
  `exists_systemEnergyPenalty_rayleighMeasure_offset_lt_periodic`,
  `continuousOn_rayleighEnergyPenalty_offset`, `exists_isMinOn_rayleighEnergyPenalty_offset`,
  `exists_isMinOn_energyPenalty_rayleighMeasure_offset`.
* Section 5 (`sec:numerical`, `prelim`, `tab:Example`, CPS and VAS evaluation):
  `cpsSystemParams`, `cpsRate`, `cpsSystemParams_waitWeight_div_sampleWeight`,
  `integral_id_cpsExpMeasure`, `cps_offset_irrelevant_witness`, `vasSystemParams`, `vasMean`,
  `vasScale`, `vasScale_pos`, `vasSystemParams_ratio_bounds`, `integral_id_vasRayleighMeasure`,
  `vasPeriodicOptInterval_lt_three_fourths`, `vas_strict_offset_improvement_at_opt`.

## Formalization Notes

* Section 4.3 (`Lemma:DiscreteConvexity` proof of `arXiv:2109.09474v1`): in the proof of Lemma 9
  (`Lemma:DiscreteConvexity`), the displayed expression for $f_0''(t)$ contains minor typographic
  slips ($s^2$ in place of $\sigma^2$, division by $\sigma^2$ instead of $\sigma^4$, and an extra
  $+n$ in the exponent), and the proof asserts that the summands of $f_0''(t)$ are non-decreasing
  with $k$ so that removing the first $n - 1$ terms preserves nonnegativity. Because of the Gaussian
  decay factor $\exp(-k^2 t^2 / (2\sigma^2))$, the summands approach $0$ as $k \to \infty$ and are
  not monotone in $k$ in general; at $a = 1, b = 0, \sigma = 1, t = 2$, the $k = 2$ term $60 e^{-8}$
  is strictly smaller than the $k = 1$ term $3 e^{-2}$ (`rayleighSecondDerivTerm_two_lt_one`,
  `not_monotone_rayleighSecondDerivTerm`). Nonetheless, the summands change sign at most once from
  nonpositive to strictly positive as $k$ grows, so the tail series remains strictly positive on
  $(0, \infty)$ (`rayleighDiscretePenaltyDeriv2_pos`) and `Lemma:DiscreteConvexity` holds for every
  $n \in \mathbb{N}$ (`convexOn_rayleighDiscretePenalty`, `strictConvexOn_rayleighDiscretePenalty`).
* Section 5 (`tab:Example` of `arXiv:2109.09474v1`): Table I rounds the VAS weight ratio
  $\beta / \alpha = P_0 / (\tau_c (P_c - P_0)) = 3340000 / 153621 \approx 21.7418$ to $21.7$
  (`vasSystemParams_ratio_bounds`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2109_09474

/-! ### Discrete-Offset Rayleigh Penalty and Proof-Step Counterexample -/

/-- Shifted discrete-offset Rayleigh function
$f_n(t) = (a + b t) \sum_{k=0}^\infty \exp(-((k + n)t)^2 / (2\sigma^2))$ for $n \in \mathbb{N}$.
-/
noncomputable def rayleighDiscretePenalty (a b σ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (a + b * t) * rayleighThetaSeries σ t ((n : ℝ) * t)

/-- Definitional expansion of `rayleighDiscretePenalty`. -/
theorem rayleighDiscretePenalty_def (a b σ : ℝ) (n : ℕ) (t : ℝ) :
    rayleighDiscretePenalty a b σ n t =
      (a + b * t) * rayleighThetaSeries σ t ((n : ℝ) * t) :=
  rfl

/-- At $n = 0$, `rayleighDiscretePenalty` reduces to $(a + b t)\,\mathrm{rayleighPeriodicSeries}\,
\sigma\,t$. -/
@[simp]
theorem rayleighDiscretePenalty_zero (a b σ t : ℝ) :
    rayleighDiscretePenalty a b σ 0 t = (a + b * t) * rayleighPeriodicSeries σ t := by
  rw [rayleighDiscretePenalty_def, rayleighThetaSeries_def, rayleighPeriodicSeries_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  congr 1
  ring

/-- The $k$-th summand $\frac{k^2}{\sigma^4}(k^2 t^2 (a + b t) - \sigma^2 (a + 3 b t))
\exp(-k^2 t^2 / (2\sigma^2))$ of the second derivative of $f_0(t)$. -/
noncomputable def rayleighSecondDerivTerm (a b σ t : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) ^ 2 / σ ^ 4) * ((k : ℝ) ^ 2 * t ^ 2 * (a + b * t) - σ ^ 2 * (a + 3 * b * t)) *
    Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))

/-- Definitional expansion of `rayleighSecondDerivTerm`. -/
theorem rayleighSecondDerivTerm_def (a b σ t : ℝ) (k : ℕ) :
    rayleighSecondDerivTerm a b σ t k =
      ((k : ℝ) ^ 2 / σ ^ 4) * ((k : ℝ) ^ 2 * t ^ 2 * (a + b * t) - σ ^ 2 * (a + 3 * b * t)) *
        Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)) :=
  rfl

/-- The $k = 0$ summand of `rayleighSecondDerivTerm` vanishes identically. -/
@[simp]
theorem rayleighSecondDerivTerm_zero (a b σ t : ℝ) :
    rayleighSecondDerivTerm a b σ t 0 = 0 := by
  simp [rayleighSecondDerivTerm_def]

/-- Exact finite-prefix decomposition expressing `rayleighDiscretePenalty a b σ n t` as the
periodic Rayleigh penalty plus $b\sigma\sqrt{\pi / 2}$ minus the first $n$ Gaussian terms. -/
theorem rayleighDiscretePenalty_eq_sub (a b : ℝ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (n : ℕ) :
    rayleighDiscretePenalty a b σ n t =
      rayleighPeriodicPenalty a b σ t + b * σ * Real.sqrt (Real.pi / 2) -
        ∑ k ∈ Finset.range n,
          (a + b * t) * Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)) := by
  have hsplit := (summable_rayleighPeriodicSeries hσ ht).sum_add_tsum_nat_add n
  have htheta : rayleighThetaSeries σ t ((n : ℝ) * t) =
      rayleighPeriodicSeries σ t -
        ∑ k ∈ Finset.range n, Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)) := by
    rw [rayleighThetaSeries_nat_mul, rayleighPeriodicSeries_def]
    linarith
  rw [rayleighDiscretePenalty_def, htheta, mul_sub, Finset.mul_sum, rayleighPeriodicPenalty_def]
  ring

/-- Concrete witness $60 e^{-8} < 3 e^{-2}$ showing that the $k = 2$ summand of
`rayleighSecondDerivTerm 1 0 1 2` is strictly smaller than the $k = 1$ summand. -/
theorem rayleighSecondDerivTerm_two_lt_one :
    rayleighSecondDerivTerm 1 0 1 2 2 < rayleighSecondDerivTerm 1 0 1 2 1 := by
  rw [rayleighSecondDerivTerm_def, rayleighSecondDerivTerm_def]
  have h1 :
      ((1 : ℕ) : ℝ) ^ 2 / 1 ^ 4 *
          (((1 : ℕ) : ℝ) ^ 2 * 2 ^ 2 * (1 + 0 * 2) - 1 ^ 2 * (1 + 3 * 0 * 2)) *
          Real.exp (-(((1 : ℕ) : ℝ) ^ 2 * 2 ^ 2) / (2 * 1 ^ 2)) =
        3 * Real.exp (-2) := by
    norm_num
  have h2 :
      ((2 : ℕ) : ℝ) ^ 2 / 1 ^ 4 *
          (((2 : ℕ) : ℝ) ^ 2 * 2 ^ 2 * (1 + 0 * 2) - 1 ^ 2 * (1 + 3 * 0 * 2)) *
          Real.exp (-(((2 : ℕ) : ℝ) ^ 2 * 2 ^ 2) / (2 * 1 ^ 2)) =
        60 * Real.exp (-8) := by
    norm_num
  rw [h1, h2]
  have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hexp6 : (27 : ℝ) ≤ Real.exp 6 := by
    calc (27 : ℝ) = (3 : ℝ) ^ 3 := by norm_num
      _ ≤ Real.exp 2 ^ 3 := pow_le_pow_left₀ (by norm_num) hexp2 3
      _ = Real.exp (3 * 2) := (Real.exp_nat_mul 2 3).symm
      _ = Real.exp 6 := by norm_num
  have hexp_split : Real.exp (-8) = Real.exp (-2) * (Real.exp 6)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    norm_num
  have hexp6_pos : 0 < Real.exp 6 := Real.exp_pos 6
  have hexp_neg2_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have hinv : (Real.exp 6)⁻¹ ≤ (27 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp6
  calc 60 * Real.exp (-8)
      = Real.exp (-2) * (60 * (Real.exp 6)⁻¹) := by rw [hexp_split]; ring
    _ ≤ Real.exp (-2) * (60 * (27 : ℝ)⁻¹) := by gcongr
    _ < Real.exp (-2) * 3 := by gcongr; norm_num
    _ = 3 * Real.exp (-2) := by ring

/-- Disproof of the monotonicity claim in the proof of discrete-offset convexity: the summands
`rayleighSecondDerivTerm a b σ t k` need not be monotone in $k$. -/
theorem not_monotone_rayleighSecondDerivTerm :
    ¬ ∀ (a b σ t : ℝ), 0 < a → 0 ≤ b → 0 < σ → 0 < t →
      Monotone (rayleighSecondDerivTerm a b σ t) := by
  intro hmono
  have hle := hmono 1 0 1 2 zero_lt_one le_rfl zero_lt_one zero_lt_two (by omega : 1 ≤ 2)
  exact not_lt_of_ge hle rayleighSecondDerivTerm_two_lt_one

/-! ### Twice Differentiability and Convexity of `rayleighDiscretePenalty` -/

/-- First derivative $f_n'(t)$ of the shifted discrete-offset Rayleigh function with respect to $t$.
-/
noncomputable def rayleighDiscretePenaltyDeriv (a b σ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  rayleighPeriodicPenaltyDeriv a b σ t -
    ∑ k ∈ Finset.range n,
      (b - (k : ℝ) ^ 2 * t * (a + b * t) / σ ^ 2) *
        Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))

/-- Definitional expansion of `rayleighDiscretePenaltyDeriv`. -/
theorem rayleighDiscretePenaltyDeriv_def (a b σ : ℝ) (n : ℕ) (t : ℝ) :
    rayleighDiscretePenaltyDeriv a b σ n t =
      rayleighPeriodicPenaltyDeriv a b σ t -
        ∑ k ∈ Finset.range n,
          (b - (k : ℝ) ^ 2 * t * (a + b * t) / σ ^ 2) *
            Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)) :=
  rfl

/-- Second derivative $f_n''(t)$ of the shifted discrete-offset Rayleigh function with respect to
$t$. -/
noncomputable def rayleighDiscretePenaltyDeriv2 (a b σ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  rayleighPeriodicPenaltyDeriv2 a b σ t -
    ∑ k ∈ Finset.range n, rayleighSecondDerivTerm a b σ t k

/-- Definitional expansion of `rayleighDiscretePenaltyDeriv2`. -/
theorem rayleighDiscretePenaltyDeriv2_def (a b σ : ℝ) (n : ℕ) (t : ℝ) :
    rayleighDiscretePenaltyDeriv2 a b σ n t =
      rayleighPeriodicPenaltyDeriv2 a b σ t -
        ∑ k ∈ Finset.range n, rayleighSecondDerivTerm a b σ t k :=
  rfl

private lemma hasDerivAt_rayleighGaussian (σ : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-((k : ℝ) ^ 2 * y ^ 2) / (2 * σ ^ 2)))
      (-((k : ℝ) ^ 2 * t / σ ^ 2) * Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))) t := by
  have hfn : (fun y : ℝ ↦ Real.exp (-((k : ℝ) ^ 2 * y ^ 2) / (2 * σ ^ 2))) =
      fun y : ℝ ↦ Real.exp (-((k : ℝ) ^ 2 / (2 * σ ^ 2)) * y ^ 2) := by
    ext y
    congr 1
    ring
  rw [hfn]
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  refine (hpow.const_mul (-((k : ℝ) ^ 2 / (2 * σ ^ 2)))).exp.congr_deriv ?_
  rw [mul_comm]
  congr 1
  · ring
  · congr 1
    ring

private lemma hasDerivAt_discretePrefixTerm (a b σ : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ (a + b * y) * Real.exp (-((k : ℝ) ^ 2 * y ^ 2) / (2 * σ ^ 2)))
      ((b - (k : ℝ) ^ 2 * t * (a + b * t) / σ ^ 2) *
        Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))) t := by
  have hlin : HasDerivAt (fun y : ℝ ↦ a + b * y) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  refine (hlin.mul (hasDerivAt_rayleighGaussian σ k t)).congr_deriv ?_
  ring

private lemma hasDerivAt_discretePrefixTermDeriv (a b : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (k : ℕ) (t : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦
        (b - (k : ℝ) ^ 2 * y * (a + b * y) / σ ^ 2) *
          Real.exp (-((k : ℝ) ^ 2 * y ^ 2) / (2 * σ ^ 2)))
      (rayleighSecondDerivTerm a b σ t k) t := by
  have hpoly_eq : (fun y : ℝ ↦ b - (k : ℝ) ^ 2 * y * (a + b * y) / σ ^ 2) =
      fun y : ℝ ↦ b - ((k : ℝ) ^ 2 * a / σ ^ 2) * y - ((k : ℝ) ^ 2 * b / σ ^ 2) * y ^ 2 := by
    ext y
    ring
  have hpoly : HasDerivAt (fun y : ℝ ↦ b - (k : ℝ) ^ 2 * y * (a + b * y) / σ ^ 2)
      (0 - ((k : ℝ) ^ 2 * a / σ ^ 2) * 1 - ((k : ℝ) ^ 2 * b / σ ^ 2) * (2 * t)) t := by
    rw [hpoly_eq]
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact ((hasDerivAt_const t b).sub ((hasDerivAt_id t).const_mul _)).sub (hpow.const_mul _)
  refine (hpoly.mul (hasDerivAt_rayleighGaussian σ k t)).congr_deriv ?_
  rw [rayleighSecondDerivTerm_def]
  have hσ_ne : σ ≠ 0 := hσ.ne'
  field_simp
  ring

/-- First derivative of `rayleighDiscretePenalty a b σ n` at $t > 0$ for $\sigma > 0$. -/
theorem hasDerivAt_rayleighDiscretePenalty (a b : ℝ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (n : ℕ) :
    HasDerivAt (rayleighDiscretePenalty a b σ n)
      (rayleighDiscretePenaltyDeriv a b σ n t) t := by
  let g : ℝ → ℝ := fun y ↦
    rayleighPeriodicPenalty a b σ y + b * σ * Real.sqrt (Real.pi / 2) -
      ∑ k ∈ Finset.range n,
        (a + b * y) * Real.exp (-((k : ℝ) ^ 2 * y ^ 2) / (2 * σ ^ 2))
  have hev : rayleighDiscretePenalty a b σ n =ᶠ[𝓝 t] g :=
    eventuallyEq_of_mem (Ioi_mem_nhds ht) fun y hy ↦
      rayleighDiscretePenalty_eq_sub a b hσ hy n
  have hsum : HasDerivAt
      (fun y : ℝ ↦ ∑ k ∈ Finset.range n,
        (a + b * y) * Real.exp (-((k : ℝ) ^ 2 * y ^ 2) / (2 * σ ^ 2)))
      (∑ k ∈ Finset.range n,
        (b - (k : ℝ) ^ 2 * t * (a + b * t) / σ ^ 2) *
          Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))) t :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_discretePrefixTerm a b σ k t
  have hg : HasDerivAt g (rayleighDiscretePenaltyDeriv a b σ n t) t := by
    rw [rayleighDiscretePenaltyDeriv_def]
    exact ((hasDerivAt_rayleighPeriodicPenalty a b hσ ht).add_const _).sub hsum
  exact hg.congr_of_eventuallyEq hev

/-- Second derivative of `rayleighDiscretePenalty a b σ n` at $t > 0$ for $\sigma > 0$. -/
theorem hasDerivAt_rayleighDiscretePenaltyDeriv (a b : ℝ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (n : ℕ) :
    HasDerivAt (rayleighDiscretePenaltyDeriv a b σ n)
      (rayleighDiscretePenaltyDeriv2 a b σ n t) t := by
  have hfn : rayleighDiscretePenaltyDeriv a b σ n =
      fun y : ℝ ↦ rayleighPeriodicPenaltyDeriv a b σ y -
        ∑ k ∈ Finset.range n,
          (b - (k : ℝ) ^ 2 * y * (a + b * y) / σ ^ 2) *
            Real.exp (-((k : ℝ) ^ 2 * y ^ 2) / (2 * σ ^ 2)) := by
    ext y
    exact rayleighDiscretePenaltyDeriv_def a b σ n y
  have hsum : HasDerivAt
      (fun y : ℝ ↦ ∑ k ∈ Finset.range n,
        (b - (k : ℝ) ^ 2 * y * (a + b * y) / σ ^ 2) *
          Real.exp (-((k : ℝ) ^ 2 * y ^ 2) / (2 * σ ^ 2)))
      (∑ k ∈ Finset.range n, rayleighSecondDerivTerm a b σ t k) t :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_discretePrefixTermDeriv a b hσ k t
  rw [hfn, rayleighDiscretePenaltyDeriv2_def]
  exact (hasDerivAt_rayleighPeriodicPenaltyDeriv a b hσ ht).sub hsum

/-- Summability of the second-derivative summands `rayleighSecondDerivTerm a b σ t` for
$\sigma > 0$ and $t > 0$. -/
theorem summable_rayleighSecondDerivTerm (a b : ℝ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Summable (rayleighSecondDerivTerm a b σ t) := by
  have hs1 := (summable_rayleighPeriodicSeriesDeriv2 hσ ht).mul_left a
  have hs2 := (summable_rayleighWaitSeriesDeriv2 hσ ht).mul_left b
  refine (hs1.add hs2).congr fun k ↦ ?_
  rw [rayleighSecondDerivTerm_def]
  ring

private theorem rayleighPeriodicPenaltyDeriv2_eq_tsum (a b : ℝ) {σ t : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) :
    rayleighPeriodicPenaltyDeriv2 a b σ t = ∑' k : ℕ, rayleighSecondDerivTerm a b σ t k := by
  have hs1 := (summable_rayleighPeriodicSeriesDeriv2 hσ ht).mul_left a
  have hs2 := (summable_rayleighWaitSeriesDeriv2 hσ ht).mul_left b
  rw [rayleighPeriodicPenaltyDeriv2_def, rayleighPeriodicSeriesDeriv2_def,
    rayleighWaitSeriesDeriv2_def, ← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2]
  refine tsum_congr fun k ↦ ?_
  rw [rayleighSecondDerivTerm_def]
  ring

/-- Tail series representation
`rayleighDiscretePenaltyDeriv2 a b σ n t = ∑' m : ℕ, rayleighSecondDerivTerm a b σ t (m + n)`
for $\sigma > 0$ and $t > 0$. -/
theorem rayleighDiscretePenaltyDeriv2_eq_tsum (a b : ℝ) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (n : ℕ) :
    rayleighDiscretePenaltyDeriv2 a b σ n t =
      ∑' m : ℕ, rayleighSecondDerivTerm a b σ t (m + n) := by
  have hsplit := (summable_rayleighSecondDerivTerm a b hσ ht).sum_add_tsum_nat_add n
  rw [rayleighDiscretePenaltyDeriv2_def, rayleighPeriodicPenaltyDeriv2_eq_tsum a b hσ ht]
  linarith

/-- Strict positivity of `rayleighDiscretePenaltyDeriv2 a b σ n t` for $a \ge 0$, $b \ge 0$,
$a + b > 0$, $\sigma > 0$, $t > 0$, and every $n \in \mathbb{N}$, proved via the single sign
crossing of `rayleighSecondDerivTerm a b σ t`. -/
theorem rayleighDiscretePenaltyDeriv2_pos {a b σ t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : 0 < a + b) (hσ : 0 < σ) (ht : 0 < t) (n : ℕ) :
    0 < rayleighDiscretePenaltyDeriv2 a b σ n t := by
  let A : ℝ := t ^ 2 * (a + b * t)
  let C : ℝ := σ ^ 2 * (a + 3 * b * t)
  have hab_t : 0 < a + b * t := by
    by_cases ha0 : a = 0
    · have hb_pos : 0 < b := by linarith
      have hbt : 0 < b * t := mul_pos hb_pos ht
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbt : 0 ≤ b * t := mul_nonneg hb ht.le
      linarith
  have hA : 0 < A := mul_pos (sq_pos_of_pos ht) hab_t
  have hterm_eq : ∀ k : ℕ,
      rayleighSecondDerivTerm a b σ t k =
        ((k : ℝ) ^ 2 / σ ^ 4) * ((k : ℝ) ^ 2 * A - C) *
          Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)) := by
    intro k
    rw [rayleighSecondDerivTerm_def]
    dsimp only [A, C]
    ring
  by_cases hsign : 0 ≤ (n : ℝ) ^ 2 * A - C
  · rw [rayleighDiscretePenaltyDeriv2_eq_tsum a b hσ ht n]
    have hsumm : Summable (fun m : ℕ ↦ rayleighSecondDerivTerm a b σ t (m + n)) :=
      (summable_rayleighSecondDerivTerm a b hσ ht).comp_injective (add_left_injective n)
    refine hsumm.tsum_pos (fun m ↦ ?_) 1 ?_
    · rw [hterm_eq]
      have hsq : (n : ℝ) ^ 2 ≤ ((m + n : ℕ) : ℝ) ^ 2 := by
        have hle : (n : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n m
        gcongr
      have hfac : 0 ≤ ((m + n : ℕ) : ℝ) ^ 2 * A - C := by
        have hmul : (n : ℝ) ^ 2 * A ≤ ((m + n : ℕ) : ℝ) ^ 2 * A :=
          mul_le_mul_of_nonneg_right hsq hA.le
        linarith
      positivity
    · rw [hterm_eq]
      have hsq : (n : ℝ) ^ 2 < ((1 + n : ℕ) : ℝ) ^ 2 := by
        have hlt : (n : ℝ) < ((1 + n : ℕ) : ℝ) := by exact_mod_cast Nat.lt_add_of_pos_left one_pos
        gcongr
      have hfac : 0 < ((1 + n : ℕ) : ℝ) ^ 2 * A - C := by
        have hmul : (n : ℝ) ^ 2 * A < ((1 + n : ℕ) : ℝ) ^ 2 * A :=
          mul_lt_mul_of_pos_right hsq hA
        linarith
      have h1n : (0 : ℝ) < ((1 + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 1 + n)
      positivity
  · push Not at hsign
    rw [rayleighDiscretePenaltyDeriv2_def]
    have hper : 0 < rayleighPeriodicPenaltyDeriv2 a b σ t :=
      rayleighPeriodicPenaltyDeriv2_pos ha hb hsum hσ ht
    have hfin : ∑ k ∈ Finset.range n, rayleighSecondDerivTerm a b σ t k ≤ 0 := by
      refine Finset.sum_nonpos fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [hterm_eq]
      have hsq : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
        have hle : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.le
        gcongr
      have hfac : ((k : ℝ) ^ 2 * A - C) ≤ 0 := by
        have hmul : (k : ℝ) ^ 2 * A ≤ (n : ℝ) ^ 2 * A :=
          mul_le_mul_of_nonneg_right hsq hA.le
        linarith
      have hpref : 0 ≤ ((k : ℝ) ^ 2 / σ ^ 4) := by positivity
      have hexp : 0 ≤ Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)) :=
        (Real.exp_pos _).le
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpref hfac) hexp
    linarith

/-- Nonnegativity of `rayleighDiscretePenaltyDeriv2 a b σ n t` for $a \ge 0$, $b \ge 0$,
$\sigma > 0$, $t > 0$, and $n \in \mathbb{N}$. -/
theorem rayleighDiscretePenaltyDeriv2_nonneg {a b σ t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (ht : 0 < t) (n : ℕ) :
    0 ≤ rayleighDiscretePenaltyDeriv2 a b σ n t := by
  by_cases hsum : a + b = 0
  · obtain rfl : a = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    rw [rayleighDiscretePenaltyDeriv2_def, rayleighPeriodicPenaltyDeriv2_def]
    have hterm0 : ∀ k : ℕ, rayleighSecondDerivTerm 0 0 σ t k = 0 := fun k ↦ by
      simp [rayleighSecondDerivTerm_def]
    simp [hterm0]
  · exact (rayleighDiscretePenaltyDeriv2_pos ha hb (lt_of_le_of_ne (add_nonneg ha hb)
      (Ne.symm hsum)) hσ ht n).le

private lemma strictConvexOn_of_hasDerivAt2_pos {f f' f'' : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hopen : IsOpen s)
    (hf' : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ s, HasDerivAt f' (f'' x) x)
    (hpos : ∀ x ∈ s, 0 < f'' x) :
    StrictConvexOn ℝ s f := by
  refine strictConvexOn_of_deriv2_pos hs
    (fun x hx ↦ (hf' x hx).continuousAt.continuousWithinAt) ?_
  rw [hopen.interior_eq]
  intro x hx
  have hderiv_eq : EqOn (deriv f) f' s :=
    deriv_eqOn hopen fun y hy ↦ (hf' y hy).hasDerivWithinAt
  have hderiv2 : HasDerivWithinAt (deriv f) (f'' x) s x :=
    (hf'' x hx).hasDerivWithinAt.congr (fun y hy ↦ hderiv_eq hy) (hderiv_eq hx)
  change 0 < deriv (deriv f) x
  rw [(hderiv2.hasDerivAt (hopen.mem_nhds hx)).deriv]
  exact hpos x hx

/-- Strict convexity of `rayleighDiscretePenalty a b σ n` on $(0, \infty)$ for $a \ge 0$,
$b \ge 0$, $a + b > 0$, $\sigma > 0$, and every $n \in \mathbb{N}$. -/
theorem strictConvexOn_rayleighDiscretePenalty {a b σ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : 0 < a + b) (hσ : 0 < σ) (n : ℕ) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (rayleighDiscretePenalty a b σ n) :=
  strictConvexOn_of_hasDerivAt2_pos (convex_Ioi 0) isOpen_Ioi
    (fun _ ht ↦ hasDerivAt_rayleighDiscretePenalty a b hσ ht n)
    (fun _ ht ↦ hasDerivAt_rayleighDiscretePenaltyDeriv a b hσ ht n)
    (fun _ ht ↦ rayleighDiscretePenaltyDeriv2_pos ha hb hsum hσ ht n)

/-- Convexity of `rayleighDiscretePenalty a b σ n` on $(0, \infty)$ for $a \ge 0$, $b \ge 0$,
$\sigma > 0$, and every $n \in \mathbb{N}$. -/
theorem convexOn_rayleighDiscretePenalty {a b σ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (n : ℕ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (rayleighDiscretePenalty a b σ n) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (f' := rayleighDiscretePenaltyDeriv a b σ n)
    (f'' := rayleighDiscretePenaltyDeriv2 a b σ n)
    (fun t ht ↦ (hasDerivAt_rayleighDiscretePenalty a b hσ ht n).continuousAt.continuousWithinAt)
    ?_ ?_ ?_
  · rw [interior_Ioi]
    exact fun t ht ↦ (hasDerivAt_rayleighDiscretePenalty a b hσ ht n).hasDerivWithinAt
  · rw [interior_Ioi]
    exact fun t ht ↦ (hasDerivAt_rayleighDiscretePenaltyDeriv a b hσ ht n).hasDerivWithinAt
  · rw [interior_Ioi]
    exact fun t ht ↦ rayleighDiscretePenaltyDeriv2_nonneg ha hb hσ ht n

/-- Decomposition of the integer-multiple offset Rayleigh energy penalty
`rayleighEnergyPenalty α β σ Ts ((n : ℝ) * Ts)` into `rayleighDiscretePenalty α β σ n Ts` plus
an affine function of $T_s$. -/
theorem rayleighEnergyPenalty_nat_mul_eq (α β σ : ℝ) (n : ℕ) (Ts : ℝ) :
    rayleighEnergyPenalty α β σ Ts ((n : ℝ) * Ts) =
      rayleighDiscretePenalty α β σ n Ts +
        ((n : ℝ) * β * Ts + (α - β * σ * Real.sqrt (Real.pi / 2))) := by
  rw [rayleighEnergyPenalty_def, rayleighDiscretePenalty_def]
  ring

private lemma convexOn_rayleighDiscreteAffine (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) (σ : ℝ) (n : ℕ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun Ts : ℝ ↦ (n : ℝ) * β * Ts + (α - β * σ * Real.sqrt (Real.pi / 2))) :=
  ((convexOn_id (convex_Ioi 0)).smul (mul_nonneg (Nat.cast_nonneg n) hβ)).add
    (convexOn_const _ (convex_Ioi 0))

/-- Strict convexity of $T_s \mapsto \mathrm{rayleighEnergyPenalty}\,\alpha\,\beta\,\sigma\,T_s\,
(n T_s)$ on $(0, \infty)$ for $\alpha \ge 0$, $\beta \ge 0$, $\alpha + \beta > 0$, $\sigma > 0$,
and every $n \in \mathbb{N}$. -/
theorem strictConvexOn_rayleighEnergyPenalty_nat_mul {α β σ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : 0 < α + β) (hσ : 0 < σ) (n : ℕ) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun Ts : ℝ ↦ rayleighEnergyPenalty α β σ Ts ((n : ℝ) * Ts)) := by
  have hfn : (fun Ts : ℝ ↦ rayleighEnergyPenalty α β σ Ts ((n : ℝ) * Ts)) =
      rayleighDiscretePenalty α β σ n +
        fun Ts : ℝ ↦ (n : ℝ) * β * Ts + (α - β * σ * Real.sqrt (Real.pi / 2)) := by
    ext Ts
    exact rayleighEnergyPenalty_nat_mul_eq α β σ n Ts
  rw [hfn]
  exact (strictConvexOn_rayleighDiscretePenalty hα hβ hsum hσ n).add_convexOn
    (convexOn_rayleighDiscreteAffine α hβ σ n)

/-- Convexity of $T_s \mapsto \mathrm{rayleighEnergyPenalty}\,\alpha\,\beta\,\sigma\,T_s\,
(n T_s)$ on $(0, \infty)$ for $\alpha \ge 0$, $\beta \ge 0$, $\sigma > 0$, and every
$n \in \mathbb{N}$. -/
theorem convexOn_rayleighEnergyPenalty_nat_mul {α β σ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hσ : 0 < σ) (n : ℕ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun Ts : ℝ ↦ rayleighEnergyPenalty α β σ Ts ((n : ℝ) * Ts)) := by
  have hfn : (fun Ts : ℝ ↦ rayleighEnergyPenalty α β σ Ts ((n : ℝ) * Ts)) =
      rayleighDiscretePenalty α β σ n +
        fun Ts : ℝ ↦ (n : ℝ) * β * Ts + (α - β * σ * Real.sqrt (Real.pi / 2)) := by
    ext Ts
    exact rayleighEnergyPenalty_nat_mul_eq α β σ n Ts
  rw [hfn]
  exact (convexOn_rayleighDiscretePenalty hα hβ hσ n).add
    (convexOn_rayleighDiscreteAffine α hβ σ n)

/-! ### Inner Bisection Minimizer for Integer-Multiple Offset Policies -/

private lemma hasDerivAt_rayleighEnergyPenalty_nat_mul (α β : ℝ) {σ Ts : ℝ}
    (hσ : 0 < σ) (hTs : 0 < Ts) (n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ rayleighEnergyPenalty α β σ t ((n : ℝ) * t))
      (rayleighDiscretePenaltyDeriv α β σ n Ts + (n : ℝ) * β) Ts := by
  have hfn : (fun t : ℝ ↦ rayleighEnergyPenalty α β σ t ((n : ℝ) * t)) =
      fun t : ℝ ↦ rayleighDiscretePenalty α β σ n t +
        ((n : ℝ) * β * t + (α - β * σ * Real.sqrt (Real.pi / 2))) := by
    ext t
    exact rayleighEnergyPenalty_nat_mul_eq α β σ n t
  rw [hfn]
  have haff : HasDerivAt
      (fun t : ℝ ↦ (n : ℝ) * β * t + (α - β * σ * Real.sqrt (Real.pi / 2)))
      ((n : ℝ) * β) Ts := by
    simpa using ((hasDerivAt_id Ts).const_mul ((n : ℝ) * β)).add_const
      (α - β * σ * Real.sqrt (Real.pi / 2))
  exact (hasDerivAt_rayleighDiscretePenalty α β hσ hTs n).add haff

private lemma strictMonoOn_rayleighDiscreteEnergyDeriv {α β σ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : 0 < α + β) (hσ : 0 < σ) (n : ℕ) :
    StrictMonoOn (fun t : ℝ ↦ rayleighDiscretePenaltyDeriv α β σ n t + (n : ℝ) * β)
      (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact fun t ht ↦
      ((hasDerivAt_rayleighDiscretePenaltyDeriv α β hσ ht n).add_const
        _).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro t ht
    rw [((hasDerivAt_rayleighDiscretePenaltyDeriv α β hσ ht n).add_const _).deriv]
    exact rayleighDiscretePenaltyDeriv2_pos hα hβ hsum hσ ht n

/-- Existence and uniqueness of the positive sampling interval $T_s^*(n) > 0$ solving the
first-order optimality condition for $T_s \mapsto \mathcal{E}(T_s, n T_s)$ when $\alpha, \beta,
\sigma > 0$ and $n \ge 1$. -/
theorem existsUnique_rayleighDiscreteOptInterval {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    ∃! Ts : ℝ, 0 < Ts ∧ rayleighDiscretePenaltyDeriv α β σ n Ts + (n : ℝ) * β = 0 := by
  let f : ℝ → ℝ := fun t ↦ rayleighEnergyPenalty α β σ t ((n : ℝ) * t)
  let f' : ℝ → ℝ := fun t ↦ rayleighDiscretePenaltyDeriv α β σ n t + (n : ℝ) * β
  let M : ℝ := f 1
  have h_zero : Tendsto f (𝓝[>] 0) atTop := by
    have htend : Tendsto
        (fun t : ℝ ↦ rayleighPeriodicPenalty α β σ t + (α - (n : ℝ) * (α + β)))
        (𝓝[>] 0) atTop :=
      (tendsto_rayleighPeriodicPenalty_nhdsGT_zero hα hβ.le hσ).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ htend
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hsum_le :
        (∑ k ∈ Finset.range n,
          (α + β * t) * Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))) ≤
          (n : ℝ) * (α + β) := by
      have hterm : ∀ k ∈ Finset.range n,
          (α + β * t) * Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)) ≤ α + β := by
        intro k _
        have hexp_le : Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
            (by positivity))
        have hab_le : α + β * t ≤ α + β := by nlinarith [ht.2]
        have hab_nn : 0 ≤ α + β * t := by
          have hbt : 0 < β * t := mul_pos hβ ht.1
          linarith
        calc (α + β * t) * Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2))
            ≤ (α + β * t) * 1 := mul_le_mul_of_nonneg_left hexp_le hab_nn
          _ = α + β * t := mul_one _
          _ ≤ α + β := hab_le
      calc (∑ k ∈ Finset.range n,
            (α + β * t) * Real.exp (-((k : ℝ) ^ 2 * t ^ 2) / (2 * σ ^ 2)))
          ≤ ∑ _k ∈ Finset.range n, (α + β) := Finset.sum_le_sum hterm
        _ = (n : ℝ) * (α + β) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hnt_nn : 0 ≤ (n : ℝ) * β * t :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hβ.le) ht.1.le
    dsimp only [f]
    rw [rayleighEnergyPenalty_nat_mul_eq, rayleighDiscretePenalty_eq_sub α β hσ ht.1 n]
    linarith
  have h_top : Tendsto f atTop atTop := by
    have htend : Tendsto (fun t : ℝ ↦ β * t + (α - β * σ * Real.sqrt (Real.pi / 2)))
        atTop atTop :=
      (tendsto_id.const_mul_atTop hβ).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' atTop ?_ htend
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    change 0 < t at ht
    have htheta : 0 ≤ (α + β * t) * rayleighThetaSeries σ t ((n : ℝ) * t) :=
      mul_nonneg (by positivity) (rayleighThetaSeries_pos hσ ht _).le
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnt : β * t ≤ β * ((n : ℝ) * t) := by
      have hbt : 0 < β * t := mul_pos hβ ht
      calc β * t = (β * t) * 1 := (mul_one _).symm
        _ ≤ (β * t) * (n : ℝ) := mul_le_mul_of_nonneg_left hn1 hbt.le
        _ = β * ((n : ℝ) * t) := by ring
    dsimp only [f]
    rw [rayleighEnergyPenalty_def]
    linarith
  have ha_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ M + 1 ≤ f t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      h_zero.eventually_ge_atTop (M + 1)] with t ht0 ht1 hft
    exact ⟨⟨ht0, ht1⟩, hft⟩
  obtain ⟨a, ⟨ha_pos, ha_lt⟩, ha_ge⟩ := ha_ev.exists
  have hb_ev : ∀ᶠ t in atTop, 1 < t ∧ M + 1 ≤ f t :=
    (eventually_gt_atTop (1 : ℝ)).and (h_top.eventually_ge_atTop (M + 1))
  obtain ⟨b, hb_gt, hb_ge⟩ := hb_ev.exists
  have hf_cont : ContinuousOn f (Icc a b) := fun t ht ↦
    (hasDerivAt_rayleighEnergyPenalty_nat_mul α β hσ
      (ha_pos.trans_le ht.1) n).continuousAt.continuousWithinAt
  obtain ⟨Ts, hTs_mem, hTs_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, ha_lt.le, hb_gt.le⟩ hf_cont
  have hTs_le_one : f Ts ≤ M := hTs_min ⟨ha_lt.le, hb_gt.le⟩
  have hTs_ne_a : Ts ≠ a := by
    rintro rfl
    linarith
  have hTs_ne_b : Ts ≠ b := by
    rintro rfl
    linarith
  have hTs_Ioo : Ts ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hTs_mem.1 hTs_ne_a.symm, lt_of_le_of_ne hTs_mem.2 hTs_ne_b⟩
  have hTs_pos : 0 < Ts := ha_pos.trans hTs_Ioo.1
  have hTs_local : IsLocalMin f Ts :=
    hTs_min.isLocalMin (mem_of_superset (isOpen_Ioo.mem_nhds hTs_Ioo) Ioo_subset_Icc_self)
  have hTs_deriv : f' Ts = 0 :=
    hTs_local.hasDerivAt_eq_zero (hasDerivAt_rayleighEnergyPenalty_nat_mul α β hσ hTs_pos n)
  refine ⟨Ts, ⟨hTs_pos, hTs_deriv⟩, ?_⟩
  rintro Ts' ⟨hTs'_pos, hTs'_deriv⟩
  have hmono := strictMonoOn_rayleighDiscreteEnergyDeriv hα.le hβ.le (add_pos hα hβ) hσ n
  exact hmono.injOn hTs'_pos hTs_pos (hTs'_deriv.trans hTs_deriv.symm)

/-- Unique positive optimal sampling interval $T_s^*(n) > 0$ minimizing $T_s \mapsto
\mathcal{E}(T_s, n T_s)$ for $\alpha, \beta, \sigma > 0$ and $n \ge 1$ (and $0$ outside the
valid parameter domain). -/
noncomputable def rayleighDiscreteOptInterval (α β σ : ℝ) (n : ℕ) : ℝ :=
  if h : 0 < α ∧ 0 < β ∧ 0 < σ ∧ 1 ≤ n then
    Classical.choose (existsUnique_rayleighDiscreteOptInterval h.1 h.2.1 h.2.2.1 h.2.2.2).exists
  else 0

/-- Definitional expansion of `rayleighDiscreteOptInterval`. -/
theorem rayleighDiscreteOptInterval_def (α β σ : ℝ) (n : ℕ) :
    rayleighDiscreteOptInterval α β σ n =
      if h : 0 < α ∧ 0 < β ∧ 0 < σ ∧ 1 ≤ n then
        Classical.choose
          (existsUnique_rayleighDiscreteOptInterval h.1 h.2.1 h.2.2.1 h.2.2.2).exists
      else 0 :=
  rfl

/-- Positivity of `rayleighDiscreteOptInterval α β σ n` for $\alpha, \beta, \sigma > 0$ and
$n \ge 1$. -/
theorem rayleighDiscreteOptInterval_pos {α β σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < rayleighDiscreteOptInterval α β σ n := by
  have h : 0 < α ∧ 0 < β ∧ 0 < σ ∧ 1 ≤ n := ⟨hα, hβ, hσ, hn⟩
  rw [rayleighDiscreteOptInterval_def, dite_eq_left h]
  exact (Classical.choose_spec
    (existsUnique_rayleighDiscreteOptInterval hα hβ hσ hn).exists).1

/-- First-order optimality condition satisfied by `rayleighDiscreteOptInterval α β σ n` for
$\alpha, \beta, \sigma > 0$ and $n \ge 1$. -/
theorem rayleighDiscreteOptInterval_spec {α β σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ)
    {n : ℕ} (hn : 1 ≤ n) :
    rayleighDiscretePenaltyDeriv α β σ n (rayleighDiscreteOptInterval α β σ n) +
        (n : ℝ) * β = 0 := by
  have h : 0 < α ∧ 0 < β ∧ 0 < σ ∧ 1 ≤ n := ⟨hα, hβ, hσ, hn⟩
  rw [rayleighDiscreteOptInterval_def, dite_eq_left h]
  exact (Classical.choose_spec
    (existsUnique_rayleighDiscreteOptInterval hα hβ hσ hn).exists).2

/-- Uniqueness characterization of `rayleighDiscreteOptInterval α β σ n` among positive reals. -/
theorem rayleighDiscreteOptInterval_eq_of_spec {α β σ Ts : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) (hTs : 0 < Ts)
    (hspec : rayleighDiscretePenaltyDeriv α β σ n Ts + (n : ℝ) * β = 0) :
    rayleighDiscreteOptInterval α β σ n = Ts :=
  (existsUnique_rayleighDiscreteOptInterval hα hβ hσ hn).unique
    ⟨rayleighDiscreteOptInterval_pos hα hβ hσ hn, rayleighDiscreteOptInterval_spec hα hβ hσ hn⟩
    ⟨hTs, hspec⟩

/-- At $n = 1$, `rayleighDiscreteOptInterval α β σ 1` coincides with the periodic optimizer
`rayleighOptInterval α β σ`. -/
theorem rayleighDiscreteOptInterval_one_eq {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) :
    rayleighDiscreteOptInterval α β σ 1 = rayleighOptInterval α β σ := by
  refine rayleighDiscreteOptInterval_eq_of_spec hα hβ hσ le_rfl
    (rayleighOptInterval_pos hα hβ hσ) ?_
  rw [rayleighDiscretePenaltyDeriv_def, Finset.range_one, Finset.sum_singleton]
  simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_div, sub_zero, neg_zero, Real.exp_zero, mul_one, Nat.cast_one, one_mul]
  linarith [rayleighOptInterval_spec hα hβ hσ]

/-- Strict global optimality of `rayleighDiscreteOptInterval α β σ n` for $T_s \mapsto
\mathrm{rayleighEnergyPenalty}\,\alpha\,\beta\,\sigma\,T_s\,(n T_s)$ on $(0, \infty)$. -/
theorem strictMin_rayleighEnergyPenalty_nat_mul {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n)
    {Ts : ℝ} (hTs : 0 < Ts) (hne : Ts ≠ rayleighDiscreteOptInterval α β σ n) :
    rayleighEnergyPenalty α β σ (rayleighDiscreteOptInterval α β σ n)
        ((n : ℝ) * rayleighDiscreteOptInterval α β σ n) <
      rayleighEnergyPenalty α β σ Ts ((n : ℝ) * Ts) := by
  set Topt := rayleighDiscreteOptInterval α β σ n
  have hopt_pos : 0 < Topt := rayleighDiscreteOptInterval_pos hα hβ hσ hn
  have hopt_deriv : rayleighDiscretePenaltyDeriv α β σ n Topt + (n : ℝ) * β = 0 :=
    rayleighDiscreteOptInterval_spec hα hβ hσ hn
  have hmono := strictMonoOn_rayleighDiscreteEnergyDeriv hα.le hβ.le (add_pos hα hβ) hσ n
  let f : ℝ → ℝ := fun t ↦ rayleighEnergyPenalty α β σ t ((n : ℝ) * t)
  let f' : ℝ → ℝ := fun t ↦ rayleighDiscretePenaltyDeriv α β σ n t + (n : ℝ) * β
  change f Topt < f Ts
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcont : ContinuousOn f (Icc Ts Topt) := fun x hx ↦
      (hasDerivAt_rayleighEnergyPenalty_nat_mul α β hσ
        (hTs.trans_le hx.1) n).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Ioo Ts Topt, HasDerivAt f (f' x) x := fun x hx ↦
      hasDerivAt_rayleighEnergyPenalty_nat_mul α β hσ (hTs.trans hx.1) n
    obtain ⟨c, ⟨hTsc, hcopt⟩, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hc_deriv : f' c < 0 := by
      have h1 := hmono (hTs.trans hTsc) hopt_pos hcopt
      change f' c < f' Topt at h1
      linarith [hopt_deriv]
    have hden : 0 < Topt - Ts := sub_pos.mpr hlt
    have hsub : f Topt - f Ts = f' c * (Topt - Ts) := by
      rw [hc_eq, div_mul_cancel₀ _ hden.ne']
    nlinarith
  · have hcont : ContinuousOn f (Icc Topt Ts) := fun x hx ↦
      (hasDerivAt_rayleighEnergyPenalty_nat_mul α β hσ
        (hopt_pos.trans_le hx.1) n).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Ioo Topt Ts, HasDerivAt f (f' x) x := fun x hx ↦
      hasDerivAt_rayleighEnergyPenalty_nat_mul α β hσ (hopt_pos.trans hx.1) n
    obtain ⟨c, ⟨hoptc, hcTs⟩, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont hderiv
    have hc_deriv : 0 < f' c := by
      have h1 := hmono hopt_pos (hopt_pos.trans hoptc) hoptc
      change f' Topt < f' c at h1
      linarith [hopt_deriv]
    have hden : 0 < Ts - Topt := sub_pos.mpr hgt
    have hsub : f Ts - f Topt = f' c * (Ts - Topt) := by
      rw [hc_eq, div_mul_cancel₀ _ hden.ne']
    nlinarith

/-- Global optimality of `rayleighDiscreteOptInterval α β σ n` for $T_s \mapsto
\mathrm{rayleighEnergyPenalty}\,\alpha\,\beta\,\sigma\,T_s\,(n T_s)$ on $(0, \infty)$. -/
theorem isMinOn_rayleighEnergyPenalty_nat_mul {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    IsMinOn (fun Ts : ℝ ↦ rayleighEnergyPenalty α β σ Ts ((n : ℝ) * Ts))
      (Set.Ioi (0 : ℝ)) (rayleighDiscreteOptInterval α β σ n) := by
  intro Ts hTs
  change rayleighEnergyPenalty α β σ (rayleighDiscreteOptInterval α β σ n)
      ((n : ℝ) * rayleighDiscreteOptInterval α β σ n) ≤
    rayleighEnergyPenalty α β σ Ts ((n : ℝ) * Ts)
  by_cases hne : Ts = rayleighDiscreteOptInterval α β σ n
  · rw [hne]
  · exact (strictMin_rayleighEnergyPenalty_nat_mul hα hβ hσ hn hTs hne).le

/-- Probabilistic global optimality for integer-multiple offset policies $\delta = n T_s$
($1 \le n$) under a Rayleigh TTE distribution. -/
theorem energyPenalty_rayleighMeasure_nat_mul_ge {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {σ : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T (rayleighMeasure σ) P)
    {n : ℕ} (hn : 1 ≤ n) (Ts : ℝ) (hTs : 0 < Ts) :
    let Topt := rayleighDiscreteOptInterval α β σ n
    let hopt := rayleighDiscreteOptInterval_pos hα hβ (pos_of_hasLaw_rayleighMeasure hT) hn
    have hle_opt : Topt ≤ (n : ℝ) * Topt :=
      le_mul_of_one_le_left hopt.le (by exact_mod_cast hn)
    have hle_Ts : Ts ≤ (n : ℝ) * Ts :=
      le_mul_of_one_le_left hTs.le (by exact_mod_cast hn)
    energyPenalty α β ⟨Topt, (n : ℝ) * Topt, hopt, hle_opt⟩ T P ≤
      energyPenalty α β ⟨Ts, (n : ℝ) * Ts, hTs, hle_Ts⟩ T P := by
  intro Topt hopt hle_opt hle_Ts
  have hσ : 0 < σ := pos_of_hasLaw_rayleighMeasure hT
  rw [energyPenalty_rayleighMeasure_offset α β ⟨Topt, (n : ℝ) * Topt, hopt, hle_opt⟩ hT,
    energyPenalty_rayleighMeasure_offset α β ⟨Ts, (n : ℝ) * Ts, hTs, hle_Ts⟩ hT]
  exact isMinOn_rayleighEnergyPenalty_nat_mul hα hβ hσ hn hTs

/-! ### Multi-Step Offset Energy Difference and Strict Benefit of Initial Offset -/

/-- Exact finite-sum comparison between the integer-multiple offset penalty
$\mathcal{E}(T_s, n T_s)$ and the periodic penalty $\mathcal{E}(T_s)$ for $1 \le n$. -/
theorem rayleighEnergyPenalty_nat_mul_sub_periodic {α β σ Ts : ℝ}
    (hσ : 0 < σ) (hTs : 0 < Ts) {n : ℕ} (hn : 1 ≤ n) :
    rayleighEnergyPenalty α β σ Ts ((n : ℝ) * Ts) -
        rayleighPeriodicPenalty α β σ Ts =
      ∑ k ∈ Finset.range (n - 1),
        (β * Ts - (α + β * Ts) *
          Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * Ts ^ 2) / (2 * σ ^ 2))) := by
  have hsub := rayleighDiscretePenalty_eq_sub α β hσ hTs n
  have hpen : rayleighEnergyPenalty α β σ Ts ((n : ℝ) * Ts) -
      rayleighPeriodicPenalty α β σ Ts =
      β * ((n : ℝ) * Ts) + α -
        ∑ k ∈ Finset.range n,
          (α + β * Ts) * Real.exp (-((k : ℝ) ^ 2 * Ts ^ 2) / (2 * σ ^ 2)) := by
    rw [rayleighEnergyPenalty_nat_mul_eq, hsub]
    ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hpen, Nat.add_sub_cancel, Finset.sum_range_succ']
  simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- Sufficient condition $\exp(T_s^2 / (2\sigma^2)) < 1 + \alpha / (\beta T_s)$ for the two-step
offset policy $\delta = 2 T_s$ to achieve strictly lower energy penalty than periodic sampling
$\delta = T_s$. -/
theorem rayleighEnergyPenalty_two_mul_lt_periodic {α β σ Ts : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) (hTs : 0 < Ts)
    (hexp : Real.exp (Ts ^ 2 / (2 * σ ^ 2)) < 1 + α / (β * Ts)) :
    rayleighEnergyPenalty α β σ Ts (2 * Ts) < rayleighPeriodicPenalty α β σ Ts := by
  have hdiff := rayleighEnergyPenalty_nat_mul_sub_periodic (α := α) (β := β) hσ hTs
    (n := 2) (by omega)
  norm_num at hdiff
  have hbt : 0 < β * Ts := mul_pos hβ hTs
  have hmul : β * Ts * Real.exp (Ts ^ 2 / (2 * σ ^ 2)) < α + β * Ts := by
    have h1 : β * Ts * Real.exp (Ts ^ 2 / (2 * σ ^ 2)) < β * Ts * (1 + α / (β * Ts)) :=
      mul_lt_mul_of_pos_left hexp hbt
    have h2 : β * Ts * (1 + α / (β * Ts)) = α + β * Ts := by
      field_simp [hbt.ne']
      ring
    linarith
  have hexp_pos : 0 < Real.exp (-(Ts ^ 2 / (2 * σ ^ 2))) := Real.exp_pos _
  have hcancel : Real.exp (Ts ^ 2 / (2 * σ ^ 2)) * Real.exp (-(Ts ^ 2 / (2 * σ ^ 2))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlt : β * Ts < (α + β * Ts) * Real.exp (-(Ts ^ 2 / (2 * σ ^ 2))) := by
    have h1 := mul_lt_mul_of_pos_right hmul hexp_pos
    calc β * Ts = β * Ts * 1 := (mul_one _).symm
      _ = β * Ts * (Real.exp (Ts ^ 2 / (2 * σ ^ 2)) *
          Real.exp (-(Ts ^ 2 / (2 * σ ^ 2)))) := by rw [hcancel]
      _ = β * Ts * Real.exp (Ts ^ 2 / (2 * σ ^ 2)) *
          Real.exp (-(Ts ^ 2 / (2 * σ ^ 2))) := by ring
      _ < (α + β * Ts) * Real.exp (-(Ts ^ 2 / (2 * σ ^ 2))) := h1
  have hab_pos : 0 < α + β * Ts := by positivity
  have hexp_eq : Real.exp (-Ts ^ 2 / (2 * σ ^ 2)) = Real.exp (-(Ts ^ 2 / (2 * σ ^ 2))) := by
    congr 1
    ring
  rw [hexp_eq] at hdiff
  linarith

/-- For every choice of positive weights $\alpha, \beta > 0$ and Rayleigh scale $\sigma > 0$,
there exists a non-periodic sampling policy $\pi$ ($\pi.T_s < \pi.\delta$) whose Rayleigh energy
penalty is strictly smaller than that of the periodic policy with interval $\pi.T_s$. -/
theorem exists_rayleigh_offset_strict_lt_periodic {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) :
    ∃ π : SamplingPolicy, π.Ts < π.offset ∧ ¬ π.isPeriodic ∧
      rayleighEnergyPenalty α β σ π.Ts π.offset < rayleighPeriodicPenalty α β σ π.Ts := by
  have hcont : Continuous (fun Ts : ℝ ↦ Real.exp (Ts ^ 2 / (2 * σ ^ 2))) := by fun_prop
  have h1 : Tendsto (fun Ts : ℝ ↦ Real.exp (Ts ^ 2 / (2 * σ ^ 2))) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Real.exp ((0 : ℝ) ^ 2 / (2 * σ ^ 2)) = 1 := by simp
    rw [← h0]
    exact hcont.continuousWithinAt
  have h2 : Tendsto (fun Ts : ℝ ↦ 1 + (α / β) * Ts⁻¹) (𝓝[>] 0) atTop :=
    tendsto_const_nhds.add_atTop (tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos hα hβ))
  have hev1 : ∀ᶠ Ts in 𝓝[>] (0 : ℝ), 0 < Ts := self_mem_nhdsWithin
  have hev2 : ∀ᶠ Ts in 𝓝[>] (0 : ℝ), Real.exp (Ts ^ 2 / (2 * σ ^ 2)) < 2 :=
    h1.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
  have hev3 : ∀ᶠ Ts in 𝓝[>] (0 : ℝ), 2 < 1 + (α / β) * Ts⁻¹ :=
    h2.eventually_gt_atTop 2
  obtain ⟨Ts, hTs, hexp_lt, hgt⟩ := (hev1.and (hev2.and hev3)).exists
  have hexp : Real.exp (Ts ^ 2 / (2 * σ ^ 2)) < 1 + α / (β * Ts) := by
    have hdiv : 1 + (α / β) * Ts⁻¹ = 1 + α / (β * Ts) := by ring
    linarith
  refine ⟨⟨Ts, 2 * Ts, hTs, by linarith⟩, by linarith, ?_, ?_⟩
  · rw [SamplingPolicy.isPeriodic_def]
    dsimp only
    linarith
  · exact rayleighEnergyPenalty_two_mul_lt_periodic hα hβ hσ hTs hexp

/-- Probabilistic strict offset improvement: for any Rayleigh-distributed TTE random variable and
positive weights $\alpha, \beta > 0$, there exists a non-periodic policy $\pi$ strictly improving
the expected energy penalty over its periodic counterpart. -/
theorem exists_energyPenalty_rayleighMeasure_offset_lt_periodic {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T (rayleighMeasure σ) P) :
    ∃ π : SamplingPolicy, π.Ts < π.offset ∧ ¬ π.isPeriodic ∧
      energyPenalty α β π T P <
        energyPenalty α β (SamplingPolicy.periodic π.Ts π.ts_pos) T P := by
  have hσ : 0 < σ := pos_of_hasLaw_rayleighMeasure hT
  obtain ⟨π, hlt, hnp, hpen⟩ := exists_rayleigh_offset_strict_lt_periodic hα hβ hσ
  refine ⟨π, hlt, hnp, ?_⟩
  rw [energyPenalty_rayleighMeasure_offset α β π hT,
    energyPenalty_rayleighMeasure α β π.Ts π.ts_pos hT]
  exact hpen

/-- Probabilistic strict offset improvement in `systemEnergyPenalty` for any physical system
`sys` under a Rayleigh TTE distribution. -/
theorem exists_systemEnergyPenalty_rayleighMeasure_offset_lt_periodic
    (sys : FeedbackSystemParams) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T (rayleighMeasure σ) P) :
    ∃ π : SamplingPolicy, π.Ts < π.offset ∧ ¬ π.isPeriodic ∧
      systemEnergyPenalty sys π T P <
        systemEnergyPenalty sys (SamplingPolicy.periodic π.Ts π.ts_pos) T P :=
  exists_energyPenalty_rayleighMeasure_offset_lt_periodic
    sys.sampleWeight_pos sys.waitWeight_pos hT

/-- Continuity of $\delta \mapsto \mathrm{rayleighEnergyPenalty}\,\alpha\,\beta\,\sigma\,T_s\,
\delta$ on $[T_s, \infty)$ for fixed $\sigma > 0$ and $T_s > 0$. -/
theorem continuousOn_rayleighEnergyPenalty_offset (α β : ℝ) {σ Ts : ℝ}
    (hσ : 0 < σ) (hTs : 0 < Ts) :
    ContinuousOn (rayleighEnergyPenalty α β σ Ts) (Set.Ici Ts) := by
  have htheta : ContinuousOn (rayleighThetaSeries σ Ts) (Set.Ici Ts) := by
    rw [show rayleighThetaSeries σ Ts =
        fun δ : ℝ ↦ ∑' k : ℕ, Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2)) from
      funext (rayleighThetaSeries_def σ Ts)]
    refine continuousOn_tsum (fun k ↦ by fun_prop)
      (summable_rayleighThetaSeries hσ hTs Ts) fun k δ hδ ↦ ?_
    change Ts ≤ δ at hδ
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hden : 0 < 2 * σ ^ 2 := by positivity
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) hden.le
    have h0 : 0 ≤ (k : ℝ) * Ts + Ts := by positivity
    have hle : (k : ℝ) * Ts + Ts ≤ (k : ℝ) * Ts + δ := by linarith
    exact pow_le_pow_left₀ h0 hle 2
  have hfn : rayleighEnergyPenalty α β σ Ts =
      fun δ : ℝ ↦ (α + β * Ts) * rayleighThetaSeries σ Ts δ -
        β * σ * Real.sqrt (Real.pi / 2) + β * δ + α :=
    funext (rayleighEnergyPenalty_def α β σ Ts)
  rw [hfn]
  exact (((continuousOn_const.mul htheta).sub continuousOn_const).add
    (continuousOn_const.mul continuousOn_id)).add continuousOn_const

/-- Existence of an optimal initial offset $\delta^* \in [T_s, \infty)$ minimizing
$\delta \mapsto \mathrm{rayleighEnergyPenalty}\,\alpha\,\beta\,\sigma\,T_s\,\delta$ for any
fixed $T_s > 0$, $\alpha \ge 0$, $\beta > 0$, and $\sigma > 0$. -/
theorem exists_isMinOn_rayleighEnergyPenalty_offset {α β σ Ts : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hσ : 0 < σ) (hTs : 0 < Ts) :
    ∃ δ ∈ Set.Ici Ts, IsMinOn (rayleighEnergyPenalty α β σ Ts) (Set.Ici Ts) δ := by
  let f : ℝ → ℝ := rayleighEnergyPenalty α β σ Ts
  let M : ℝ := f Ts
  have hf_top : Tendsto f atTop atTop := by
    have htend : Tendsto (fun δ : ℝ ↦ β * δ + (α - β * σ * Real.sqrt (Real.pi / 2)))
        atTop atTop :=
      (tendsto_id.const_mul_atTop hβ).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' atTop ?_ htend
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with δ _
    have hfirst : 0 ≤ (α + β * Ts) * rayleighThetaSeries σ Ts δ :=
      mul_nonneg (by positivity) (rayleighThetaSeries_pos hσ hTs δ).le
    dsimp only [f]
    rw [rayleighEnergyPenalty_def]
    linarith
  obtain ⟨B, hB⟩ := eventually_atTop.1 (hf_top.eventually_ge_atTop M)
  let b : ℝ := max Ts B
  have hTsb : Ts ≤ b := le_max_left Ts B
  have hf_cont : ContinuousOn f (Icc Ts b) :=
    (continuousOn_rayleighEnergyPenalty_offset α β hσ hTs).mono Icc_subset_Ici_self
  obtain ⟨δ, hδ_mem, hδ_min⟩ := isCompact_Icc.exists_isMinOn ⟨Ts, le_rfl, hTsb⟩ hf_cont
  refine ⟨δ, hδ_mem.1, fun y hy ↦ ?_⟩
  change f δ ≤ f y
  by_cases hyb : y ≤ b
  · exact hδ_min ⟨hy, hyb⟩
  · have hBy : B ≤ y := (le_max_right Ts B).trans (not_le.mp hyb).le
    exact (hδ_min ⟨le_rfl, hTsb⟩).trans (hB y hBy)

/-- Probabilistic existence of an optimal initial offset $\delta \ge T_s$ minimizing the expected
energy penalty for a fixed sampling interval $T_s > 0$ under a Rayleigh TTE law. -/
theorem exists_isMinOn_energyPenalty_rayleighMeasure_offset {α : ℝ} (hα : 0 ≤ α)
    {β : ℝ} (hβ : 0 < β) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T (rayleighMeasure σ) P) {Ts : ℝ} (hTs : 0 < Ts) :
    ∃ δ : ℝ, ∃ hδ : Ts ≤ δ,
      ∀ δ' : ℝ, (hδ' : Ts ≤ δ') →
        energyPenalty α β ⟨Ts, δ, hTs, hδ⟩ T P ≤
          energyPenalty α β ⟨Ts, δ', hTs, hδ'⟩ T P := by
  have hσ : 0 < σ := pos_of_hasLaw_rayleighMeasure hT
  obtain ⟨δ, hδ, hmin⟩ := exists_isMinOn_rayleighEnergyPenalty_offset hα hβ hσ hTs
  refine ⟨δ, hδ, fun δ' hδ' ↦ ?_⟩
  rw [energyPenalty_rayleighMeasure_offset α β ⟨Ts, δ, hTs, hδ⟩ hT,
    energyPenalty_rayleighMeasure_offset α β ⟨Ts, δ', hTs, hδ'⟩ hT]
  exact hmin hδ'

/-! ### Concrete CPS and VAS System Instantiations and Witnesses -/

/-- Cyber-physical system (CPS) parameters: idle power $P_0 = 15\,\mathrm{mW}$, communication power
$P_c = 45\,\mathrm{mW}$, communication delay $\tau_c = 4\,\mathrm{ms}$, and processing delay
$\tau_s = 5\,\mathrm{ms}$. -/
noncomputable def cpsSystemParams : FeedbackSystemParams where
  idlePower := 15 / 1000
  commPower := 45 / 1000
  commDelay := 4 / 1000
  procDelay := 5 / 1000
  idlePower_pos := by norm_num
  idlePower_lt_commPower := by norm_num
  commDelay_pos := by norm_num
  procDelay_nonneg := by norm_num

@[simp]
theorem cpsSystemParams_idlePower : cpsSystemParams.idlePower = 15 / 1000 :=
  rfl

@[simp]
theorem cpsSystemParams_commPower : cpsSystemParams.commPower = 45 / 1000 :=
  rfl

@[simp]
theorem cpsSystemParams_commDelay : cpsSystemParams.commDelay = 4 / 1000 :=
  rfl

@[simp]
theorem cpsSystemParams_procDelay : cpsSystemParams.procDelay = 5 / 1000 :=
  rfl

/-- Exponential failure rate $\lambda = 1 / 10\,\mathrm{s}^{-1}$ (mean TTE $10\,\mathrm{s}$) for
the CPS failure-detection system. -/
noncomputable def cpsRate : ℝ :=
  1 / 10

/-- Definitional expansion of `cpsRate`. -/
theorem cpsRate_def : cpsRate = 1 / 10 :=
  rfl

/-- Positivity of the CPS exponential rate `cpsRate`. -/
theorem cpsRate_pos : 0 < cpsRate := by
  rw [cpsRate_def]
  norm_num

/-- Exact weight ratio $\beta / \alpha = 125$ for the CPS system parameters. -/
theorem cpsSystemParams_waitWeight_div_sampleWeight :
    cpsSystemParams.waitWeight / cpsSystemParams.sampleWeight = 125 := by
  rw [FeedbackSystemParams.waitWeight_def, FeedbackSystemParams.sampleWeight_def,
    cpsSystemParams_idlePower, cpsSystemParams_commPower, cpsSystemParams_commDelay]
  norm_num

/-- Expected TTE $\int x\,\mathrm{d}(\mathrm{expMeasure}\,\mathrm{cpsRate}) = 10\,\mathrm{s}$
for the CPS exponential distribution. -/
theorem integral_id_cpsExpMeasure :
    ∫ x, x ∂expMeasure cpsRate = 10 := by
  rw [TauCeti.Probability.integral_id_expMeasure cpsRate_pos, cpsRate_def]
  norm_num

/-- Joint non-vacuity and offset-irrelevance witness on the CPS exponential TTE space: the
periodic policy at `expOptInterval` uniquely minimizes `systemEnergyPenalty` over all policies
$\pi = (T_s, \delta)$ on `Measure.map id (expMeasure cpsRate)`. -/
theorem cps_offset_irrelevant_witness :
    let Topt := expOptInterval cpsSystemParams.sampleWeight cpsSystemParams.waitWeight cpsRate
    let hTopt := expOptInterval_pos cpsRate_pos
      cpsSystemParams.sampleWeight_pos cpsSystemParams.waitWeight_pos
    (∀ π : SamplingPolicy,
      systemEnergyPenalty cpsSystemParams (SamplingPolicy.periodic Topt hTopt)
        id (expMeasure cpsRate) ≤
        systemEnergyPenalty cpsSystemParams π id (expMeasure cpsRate)) ∧
    (∀ π : SamplingPolicy,
      systemEnergyPenalty cpsSystemParams π id (expMeasure cpsRate) =
        systemEnergyPenalty cpsSystemParams (SamplingPolicy.periodic Topt hTopt)
          id (expMeasure cpsRate) ↔
        π.Ts = Topt ∧ π.offset = Topt) := by
  intro Topt hTopt
  have hprob : IsProbabilityMeasure (expMeasure cpsRate) :=
    isProbabilityMeasure_expMeasure cpsRate_pos
  have hLaw : HasLaw id (expMeasure cpsRate) (expMeasure cpsRate) := HasLaw.id
  exact ⟨fun π ↦ systemEnergyPenalty_expMeasure_offset_ge cpsSystemParams hLaw π,
    fun π ↦ systemEnergyPenalty_expMeasure_offset_eq_iff cpsSystemParams hLaw π⟩

/-- Video analytics system (VAS) parameters: idle power $P_0 = 334\,\mathrm{mW}$, communication
power $P_c = 2.96\,\mathrm{W}$, communication delay $\tau_c = 5.85\,\mathrm{ms}$, and processing
delay $\tau_s = 525\,\mathrm{ms}$. -/
noncomputable def vasSystemParams : FeedbackSystemParams where
  idlePower := 334 / 1000
  commPower := 2960 / 1000
  commDelay := 585 / 100000
  procDelay := 525 / 1000
  idlePower_pos := by norm_num
  idlePower_lt_commPower := by norm_num
  commDelay_pos := by norm_num
  procDelay_nonneg := by norm_num

@[simp]
theorem vasSystemParams_idlePower : vasSystemParams.idlePower = 334 / 1000 :=
  rfl

@[simp]
theorem vasSystemParams_commPower : vasSystemParams.commPower = 2960 / 1000 :=
  rfl

@[simp]
theorem vasSystemParams_commDelay : vasSystemParams.commDelay = 585 / 100000 :=
  rfl

@[simp]
theorem vasSystemParams_procDelay : vasSystemParams.procDelay = 525 / 1000 :=
  rfl

/-- Mean task completion time $\mathbb{E}[\mathcal{T}] = 4.84\,\mathrm{s}$ for the VAS Rayleigh
TTE distribution. -/
noncomputable def vasMean : ℝ :=
  484 / 100

/-- Definitional expansion of `vasMean`. -/
theorem vasMean_def : vasMean = 484 / 100 :=
  rfl

/-- Rayleigh scale parameter $\sigma = \mathrm{vasMean} / \sqrt{\pi / 2}$ for the VAS TTE
distribution. -/
noncomputable def vasScale : ℝ :=
  vasMean / Real.sqrt (Real.pi / 2)

/-- Definitional expansion of `vasScale`. -/
theorem vasScale_def : vasScale = vasMean / Real.sqrt (Real.pi / 2) :=
  rfl

/-- Positivity of the VAS Rayleigh scale parameter `vasScale`. -/
theorem vasScale_pos : 0 < vasScale := by
  rw [vasScale_def, vasMean_def]
  positivity

/-- Exact bounds $21.7 < \beta / \alpha < 21.8$ on the VAS weight ratio
$\beta / \alpha = 3340000 / 153621$. -/
theorem vasSystemParams_ratio_bounds :
    217 / 10 < vasSystemParams.waitWeight / vasSystemParams.sampleWeight ∧
      vasSystemParams.waitWeight / vasSystemParams.sampleWeight < 218 / 10 := by
  rw [FeedbackSystemParams.waitWeight_def, FeedbackSystemParams.sampleWeight_def,
    vasSystemParams_idlePower, vasSystemParams_commPower, vasSystemParams_commDelay]
  constructor <;> norm_num

/-- Expected task time $\int x\,\mathrm{d}(\mathrm{rayleighMeasure}\,\mathrm{vasScale}) =
\mathrm{vasMean}$ for the VAS Rayleigh distribution. -/
theorem integral_id_vasRayleighMeasure :
    ∫ x, x ∂rayleighMeasure vasScale = vasMean := by
  rw [integral_id_rayleighMeasure vasScale_pos, vasScale_def]
  have hsqrt_ne : Real.sqrt (Real.pi / 2) ≠ 0 := by positivity
  exact div_mul_cancel₀ vasMean hsqrt_ne

/-- Strict upper bound $T_s^\# < 3 / 4$ on the optimal periodic sampling interval for the VAS
Rayleigh system. -/
theorem vasPeriodicOptInterval_lt_three_fourths :
    rayleighOptInterval vasSystemParams.sampleWeight
      vasSystemParams.waitWeight vasScale < 3 / 4 := by
  set α := vasSystemParams.sampleWeight
  set β := vasSystemParams.waitWeight
  set σ := vasScale
  have hα : 0 < α := vasSystemParams.sampleWeight_pos
  have hβ : 0 < β := vasSystemParams.waitWeight_pos
  have hσ : 0 < σ := vasScale_pos
  set t : ℝ := 3 / 4
  have ht : 0 < t := by norm_num
  have hsqrt_lt : Real.sqrt (Real.pi / 2) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_four]
  have hsqrt_pos : 0 < Real.sqrt (Real.pi / 2) := by positivity
  have hσ_lb : 242 / 100 < σ := by
    dsimp only [σ]
    rw [vasScale_def, vasMean_def, lt_div_iff₀ hsqrt_pos]
    linarith
  have hpi_lb : 2 ≤ Real.pi := Real.two_le_pi
  have ht_le_dual : t ≤ 2 * Real.pi * σ := by
    have h1 : 4 * (242 / 100 : ℝ) ≤ 2 * Real.pi * σ := by nlinarith
    dsimp only [t]
    linarith
  have hser_lb : 1 / 2 + Real.sqrt (Real.pi / 2) * (σ / t) ≤ rayleighPeriodicSeries σ t := by
    rw [rayleighPeriodicSeries_poisson_succ hσ ht]
    have htail : 0 ≤ Real.sqrt (2 * Real.pi) * (σ / t) * ∑' k : ℕ,
        Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * (2 * Real.pi * σ ^ 2 / t) ^ 2) / (2 * σ ^ 2)) :=
      mul_nonneg (by positivity) (tsum_nonneg fun k ↦ (Real.exp_pos _).le)
    linarith
  have hderiv_lb : -(Real.sqrt (Real.pi / 2) * (σ / t ^ 2)) ≤ rayleighPeriodicSeriesDeriv σ t := by
    rw [rayleighPeriodicSeriesDeriv_poisson hσ ht]
    have hpref : 0 ≤ Real.sqrt (2 * Real.pi) * σ / t ^ 4 := by positivity
    have htsum : 0 ≤ ∑' k : ℕ,
        (4 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 - t ^ 2) *
          Real.exp (-(2 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 / t ^ 2)) := by
      refine tsum_nonneg fun k ↦ mul_nonneg ?_ (Real.exp_pos _).le
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
      have hsq1 : t ^ 2 ≤ 4 * Real.pi ^ 2 * σ ^ 2 := by nlinarith
      have hsq2 : 4 * Real.pi ^ 2 * σ ^ 2 ≤
          4 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 := by
        have hpos : 0 ≤ 4 * Real.pi ^ 2 * σ ^ 2 := by positivity
        calc 4 * Real.pi ^ 2 * σ ^ 2 = (4 * Real.pi ^ 2 * σ ^ 2) * 1 := (mul_one _).symm
          _ ≤ (4 * Real.pi ^ 2 * σ ^ 2) * ((k + 1 : ℕ) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hk1 hpos
          _ = 4 * Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 := by ring
      linarith
    linarith [mul_nonneg hpref htsum]
  have hab_pos : 0 < α + β * t := by positivity
  have hpen_deriv_lb :
      β / 2 - α * vasMean / t ^ 2 ≤ rayleighPeriodicPenaltyDeriv α β σ t := by
    rw [rayleighPeriodicPenaltyDeriv_def, rayleighWaitSeriesDeriv_def]
    have h1 : β * (1 / 2 + Real.sqrt (Real.pi / 2) * (σ / t)) ≤
        β * rayleighPeriodicSeries σ t := mul_le_mul_of_nonneg_left hser_lb hβ.le
    have h2 : (α + β * t) * (-(Real.sqrt (Real.pi / 2) * (σ / t ^ 2))) ≤
        (α + β * t) * rayleighPeriodicSeriesDeriv σ t :=
      mul_le_mul_of_nonneg_left hderiv_lb hab_pos.le
    have hσ_mean : σ * Real.sqrt (Real.pi / 2) = vasMean := by
      dsimp only [σ]
      rw [vasScale_def]
      exact div_mul_cancel₀ vasMean hsqrt_pos.ne'
    have hid :
        β * (1 / 2 + Real.sqrt (Real.pi / 2) * (σ / t)) +
          (α + β * t) * (-(Real.sqrt (Real.pi / 2) * (σ / t ^ 2))) =
          β / 2 - α * vasMean / t ^ 2 := by
      rw [← hσ_mean]
      field_simp [ht.ne']
      ring
    linarith
  have hpen_num : 0 < β / 2 - α * vasMean / t ^ 2 := by
    dsimp only [α, β, t]
    rw [FeedbackSystemParams.waitWeight_def, FeedbackSystemParams.sampleWeight_def,
      vasSystemParams_idlePower, vasSystemParams_commPower, vasSystemParams_commDelay, vasMean_def]
    norm_num
  have hderiv_pos : 0 < rayleighPeriodicPenaltyDeriv α β σ t :=
    lt_of_lt_of_le hpen_num hpen_deriv_lb
  set Topt := rayleighOptInterval α β σ
  have hopt_pos : 0 < Topt := rayleighOptInterval_pos hα hβ hσ
  have hopt_spec : rayleighPeriodicPenaltyDeriv α β σ Topt = 0 :=
    rayleighOptInterval_spec hα hβ hσ
  by_contra! hle
  have hmono :=
    (strictMonoOn_rayleighPeriodicPenaltyDeriv hα.le hβ.le (add_pos hα hβ) hσ).monotoneOn
      ht hopt_pos hle
  linarith

/-- Joint non-vacuity and strict offset-improvement witness on the VAS Rayleigh TTE space: at
the optimal periodic interval $T_{\mathrm{opt}} = \mathrm{rayleighOptInterval}$, the non-periodic
offset policy $\pi_{\mathrm{opt},2} = (T_{\mathrm{opt}}, 2 T_{\mathrm{opt}})$ strictly improves both
`systemEnergyPenalty` against $(T_{\mathrm{opt}}, T_{\mathrm{opt}})$ and `expectedCycleEnergy`
against EVERY purely periodic policy $(T_s, T_s)$ ($T_s > 0$) on `Measure.map id (rayleighMeasure
vasScale)`. -/
theorem vas_strict_offset_improvement_at_opt :
    let Topt := rayleighOptInterval vasSystemParams.sampleWeight
      vasSystemParams.waitWeight vasScale
    let hTopt := rayleighOptInterval_pos vasSystemParams.sampleWeight_pos
      vasSystemParams.waitWeight_pos vasScale_pos
    let πOpt2 : SamplingPolicy := ⟨Topt, 2 * Topt, hTopt, by linarith⟩
    ¬ πOpt2.isPeriodic ∧
    systemEnergyPenalty vasSystemParams πOpt2 id (rayleighMeasure vasScale) <
      systemEnergyPenalty vasSystemParams (SamplingPolicy.periodic Topt hTopt)
        id (rayleighMeasure vasScale) ∧
    (∀ Ts : ℝ, (hTs : 0 < Ts) →
      expectedCycleEnergy vasSystemParams πOpt2 id (rayleighMeasure vasScale) <
        expectedCycleEnergy vasSystemParams (SamplingPolicy.periodic Ts hTs)
          id (rayleighMeasure vasScale)) := by
  intro Topt hTopt πOpt2
  have hprob : IsProbabilityMeasure (rayleighMeasure vasScale) :=
    isProbabilityMeasure_rayleighMeasure vasScale_pos
  have hLaw : HasLaw id (rayleighMeasure vasScale) (rayleighMeasure vasScale) := HasLaw.id
  have hnp : ¬ πOpt2.isPeriodic := by
    rw [SamplingPolicy.isPeriodic_def]
    dsimp only [πOpt2]
    linarith
  set α := vasSystemParams.sampleWeight
  set β := vasSystemParams.waitWeight
  set σ := vasScale
  have hα : 0 < α := vasSystemParams.sampleWeight_pos
  have hβ : 0 < β := vasSystemParams.waitWeight_pos
  have hσ : 0 < σ := vasScale_pos
  have hTopt_ub : Topt < 3 / 4 := vasPeriodicOptInterval_lt_three_fourths
  have hsqrt_lt : Real.sqrt (Real.pi / 2) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_four]
  have hsqrt_pos : 0 < Real.sqrt (Real.pi / 2) := by positivity
  have hσ_lb : 242 / 100 < σ := by
    dsimp only [σ]
    rw [vasScale_def, vasMean_def, lt_div_iff₀ hsqrt_pos]
    linarith
  set x : ℝ := Topt ^ 2 / (2 * σ ^ 2)
  have hx_nn : 0 ≤ x := by positivity
  have hx_lt : x < 1 / 20 := by
    have hnum : Topt ^ 2 < (3 / 4 : ℝ) ^ 2 := pow_lt_pow_left₀ hTopt_ub hTopt.le (by norm_num)
    have hden : 2 * (242 / 100 : ℝ) ^ 2 < 2 * σ ^ 2 := by nlinarith
    have hdiv : Topt ^ 2 / (2 * σ ^ 2) < (3 / 4 : ℝ) ^ 2 / (2 * (242 / 100 : ℝ) ^ 2) := by
      calc Topt ^ 2 / (2 * σ ^ 2)
          < (3 / 4 : ℝ) ^ 2 / (2 * σ ^ 2) := div_lt_div_of_pos_right hnum (by positivity)
        _ < (3 / 4 : ℝ) ^ 2 / (2 * (242 / 100 : ℝ) ^ 2) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) hden
    have hnum_bound : (3 / 4 : ℝ) ^ 2 / (2 * (242 / 100 : ℝ) ^ 2) < 1 / 20 := by norm_num
    exact lt_trans hdiv hnum_bound
  have hexp_ub : Real.exp x < 20 / 19 := by
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h19 : (19 / 20 : ℝ) < 1 - x := by linarith
    have hpos19 : (0 : ℝ) < 19 / 20 := by norm_num
    have hexp_neg_pos : (19 / 20 : ℝ) < Real.exp (-x) := lt_of_lt_of_le h19 h1
    have hexp_eq : Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hexp_eq]
    calc (Real.exp (-x))⁻¹ < (19 / 20 : ℝ)⁻¹ := inv_strictAnti₀ hpos19 hexp_neg_pos
      _ = 20 / 19 := by norm_num
  have hrhs_lb : (347 / 327 : ℝ) < 1 + α / (β * Topt) := by
    have hratio_ub : β / α < 218 / 10 := vasSystemParams_ratio_bounds.2
    have hαβ_lb : (10 / 218 : ℝ) < α / β := by
      have hpos : 0 < β / α := div_pos hβ hα
      have hinv := inv_strictAnti₀ hpos hratio_ub
      simp_rw [inv_div] at hinv
      linarith
    have hbt_lt : β * Topt < β * (3 / 4) := mul_lt_mul_of_pos_left hTopt_ub hβ
    have hdiv_gt : α / (β * (3 / 4)) < α / (β * Topt) :=
      div_lt_div_of_pos_left hα (mul_pos hβ hTopt) hbt_lt
    have hdiv_eq : α / (β * (3 / 4)) = (4 / 3) * (α / β) := by ring
    linarith
  have hexp_cond : Real.exp (Topt ^ 2 / (2 * σ ^ 2)) < 1 + α / (β * Topt) := by
    have hcmp : (20 / 19 : ℝ) < 347 / 327 := by norm_num
    exact hexp_ub.trans (hcmp.trans hrhs_lb)
  have hpen_lt : rayleighEnergyPenalty α β σ Topt (2 * Topt) <
      rayleighPeriodicPenalty α β σ Topt :=
    rayleighEnergyPenalty_two_mul_lt_periodic hα hβ hσ hTopt hexp_cond
  refine ⟨hnp, ?_, ?_⟩
  · rw [systemEnergyPenalty_rayleighMeasure_offset vasSystemParams πOpt2 hLaw,
      systemEnergyPenalty_rayleighMeasure vasSystemParams Topt hTopt hLaw]
    exact hpen_lt
  · intro Ts hTs
    rw [expectedCycleEnergy_rayleighMeasure_offset vasSystemParams πOpt2 hLaw,
      expectedCycleEnergy_rayleighMeasure vasSystemParams Ts hTs hLaw]
    have hmin : rayleighPeriodicPenalty α β σ Topt ≤ rayleighPeriodicPenalty α β σ Ts :=
      isMinOn_rayleighPeriodicPenalty hα hβ hσ hTs
    dsimp only [πOpt2]
    linarith

end Papers.arxiv_2109_09474
