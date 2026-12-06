module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Yukalov, "A Resolution of St.
   Petersburg Paradox", arXiv:2111.14635, https://arxiv.org/abs/2111.14635. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.IntermediateValue

/-!
# General Priors, Repeated Games, and the Inverse St. Petersburg Paradox

Formalization of Sections 8, 9, and 10 of V. I. Yukalov, *A Resolution of St. Petersburg Paradox*,
`arXiv:2111.14635`, J. Math. Econ. 97 (2021) 102537, under standard Lean axioms.

## Main declarations

- **General priors and logit transformations**: `priorPosteriorWeight`, `priorTrialPMF`,
  `priorPosteriorPMF`, `hasDerivAt_priorPosteriorWeight`,
  `priorPosteriorWeight_secondDeriv_of_crit`, `priorPosteriorWeight_le_of_log_concave`,
  `priorPosteriorWeight_strict_max_of_log_strictConcave`, `logitPosteriorWeight`,
  `logitPosteriorPMF`, `logitPosteriorWeight_secondDeriv_of_crit`,
  `logitPosteriorWeight_le_of_concave`, `logitPosteriorWeight_strict_max_of_strictConcave`.
- **Concrete prior/logit families**: `powerPrior_eq_crit`, `strict_max_powerPriorWeight`,
  `logPriorOptEquation`, `existsUnique_logPriorOpt`, `logPrior_eq_crit`,
  `strict_max_logPriorWeight`, `strict_max_logPriorWeight_scaled`, `powerLogitOpt`,
  `powerLogit_eq_crit`, `strict_max_powerLogitWeight`.
- **Repeated Bernoulli games**: `repeatedMeanValue`, `repeatedMeanValue_pow_two`,
  `dyadicRepeatedWeight`, `summable_dyadicRepeatedWeight`, `dyadicRepeatedPMF`,
  `exists_optimal_dyadicRepeated`, `intRepeatedWeight`, `summable_intRepeatedWeight_iff`,
  `intRepeatedPMF`, `continuousRepeatedWeight`, `repeatedOptRuns`,
  `strict_max_continuousRepeatedWeight`, `strict_max_continuousRepeatedWeight_at_one_of_one_lt_abs`.
- **Martingale roulette (inverse paradox)**: `martingaleLoss`, `martingaleExpectedValue`,
  `rouletteWinProb`, `rouletteExpectedValue_eq`, `tendsto_martingaleExpectedValue_atBot`,
  `martingaleExpectedUtility`, `tendsto_martingaleExpectedUtility_of_bounded`,
  `tendsto_martingaleExpectedUtility_arctan`, `martingaleExpectedUtility_arctan_limit_gt`,
  `binaryInverseAbsProb`, `rouletteStepPMF`, `rouletteStopProb_one`, `rouletteStopProb_two`,
  `roulette_stage_three_exact_values`, `roulette_numerical_bounds`,
  `tendsto_rouletteStopProb`, `tendsto_rouletteContinueProb`.

## Source correspondence

- Eqs. (30)–(41) (Sec. 8 priors): `priorTrialPMF`, `priorPosteriorWeight`, `priorPosteriorPMF`,
  `hasDerivAt_priorPosteriorWeight`, `priorPosteriorWeight_deriv_eq_zero_iff`,
  `hasDerivAt_priorPosteriorWeight_deriv`, `priorPosteriorWeight_secondDeriv_of_crit`,
  `priorPosteriorWeight_le_of_log_concave`, `priorPosteriorWeight_strict_max_of_log_strictConcave`,
  `powerPrior_eq_crit`, `powerPriorWeight_at_opt`, `powerPriorWeight_le_max`,
  `strict_max_powerPriorWeight`, `logPriorOptEquation`, `existsUnique_logPriorOpt`,
  `logPrior_eq_crit`, `strict_max_logPriorWeight`, `strict_max_logPriorWeight_scaled`.
- Eqs. (L1)–(L5) (Sec. 8 logit): `logitPosteriorWeight`, `logitPosteriorPMF`,
  `hasDerivAt_logitPosteriorWeight`, `logitPosteriorWeight_secondDeriv_of_crit`,
  `logitPosteriorWeight_le_of_concave`, `logitPosteriorWeight_strict_max_of_strictConcave`,
  `powerLogitOpt`, `powerLogit_eq_crit`, `powerLogitWeight_le_max`, `strict_max_powerLogitWeight`.
- Eqs. (42)–(45) (Sec. 9): `repeatedMeanValue`, `repeatedMeanValue_pow_two`,
  `dyadicRepeatedWeight`, `summable_dyadicRepeatedWeight`, `dyadicRepeatedPMF`,
  `exists_optimal_dyadicRepeated`, `intRepeatedWeight`, `summable_intRepeatedWeight_iff`,
  `intRepeatedPMF`, `continuousRepeatedWeight`, `repeatedOptRuns`, `repeatedMeanValue_opt_eq`,
  `continuousRepeatedWeight_le_max`, `strict_max_continuousRepeatedWeight`,
  `strict_max_continuousRepeatedWeight_ge_one_of_abs_le_one`,
  `strict_max_continuousRepeatedWeight_at_one_of_one_lt_abs`.
- Eqs. (46)–(53), Eq. (20) (Sec. 10): `martingaleLoss`, `martingaleLoss_eq`,
  `martingaleExpectedValue`, `martingaleExpectedValue_eq`, `rouletteWinProb`,
  `rouletteExpectedValue_eq`, `tendsto_rouletteExpectedValue_atBot`, `martingaleExpectedUtility`,
  `tendsto_martingaleExpectedUtility_of_bounded`, `tendsto_martingaleExpectedUtility_arctan`,
  `martingaleExpectedUtility_arctan_limit_gt`, `binaryInverseAbsProb`, `rouletteStepPMF`,
  `rouletteStopProb_one`, `rouletteContinueProb_one`, `rouletteStopProb_two`,
  `rouletteContinueProb_two`, `roulette_stage_three_exact_values`, `roulette_numerical_bounds`,
  `tendsto_rouletteStopProb`, `tendsto_rouletteContinueProb`.

## Formalization Notes

- Section 10 (`main.tex` line 1366) misprints $U_3 = -1.166\, x_0$ after quoting
  $U_3 = -0.166\, x_0$ on line 1364 (`roulette_stage_three_exact_values` establishes
  $U_3 = -(1141/6859)\, x_0 \ne -1.166\, x_0$ for $x_0 > 0$). Rounding slips on
  $p_1(L_1) = 39/58 \approx 0.6724$ (printed $0.671$) and $p_1(L_3) = 29679/51358 \approx 0.5779$
  (printed $0.579$) are enclosed in `roulette_numerical_bounds`. See
  `README.md#formalization-notes`.
-/

public section

open Filter Topology
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2111_14635

/-! ### Internal helpers for PMFs, concavity maxima, and derivative-sign optimization -/

private lemma hasSum_ofReal_normalized {α : Type*} [Nonempty α] (w : α → ℝ)
    (hw_pos : ∀ a, 0 < w a) (hsum : Summable w) :
    HasSum (fun a ↦ ENNReal.ofReal (w a / ∑' x, w x)) 1 := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hZpos : 0 < ∑' x, w x := hsum.tsum_pos (fun a ↦ (hw_pos a).le) a₀ (hw_pos a₀)
  have hdiv : HasSum (fun a ↦ w a / ∑' x, w x) 1 := by
    simpa [div_self hZpos.ne'] using hsum.hasSum.div_const (∑' x, w x)
  have htsum : ∑' a, ENNReal.ofReal (w a / ∑' x, w x) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ div_nonneg (hw_pos a).le hZpos.le)
      hdiv.summable, hdiv.tsum_eq, ENNReal.ofReal_one]
  exact htsum ▸ CompleteLattice.summable.hasSum

private lemma concaveOn_le_of_hasDerivAt_zero {g : ℝ → ℝ} {s : Set ℝ} {x_opt x : ℝ}
    (hg : ConcaveOn ℝ s g) (hx_opt : x_opt ∈ s) (hx : x ∈ s) (hg' : HasDerivAt g 0 x_opt) :
    g x ≤ g x_opt := by
  rcases lt_trichotomy x x_opt with hlt | rfl | hgt
  · have hsl : 0 ≤ slope g x x_opt := hg.le_slope_of_hasDerivAt hx hx_opt hlt hg'
    rw [slope_def_field] at hsl
    linarith [(div_nonneg_iff.mp hsl).elim (fun h ↦ h.1)
      (fun h ↦ absurd h.2 (sub_pos.mpr hlt).not_ge)]
  · exact le_rfl
  · have hsl : slope g x_opt x ≤ 0 := hg.slope_le_of_hasDerivAt hx_opt hx hgt hg'
    rw [slope_def_field] at hsl
    linarith [(div_nonpos_iff.mp hsl).elim
      (fun h ↦ absurd h.2 (sub_pos.mpr hgt).not_ge) (fun h ↦ h.1)]

private lemma strictConcaveOn_lt_of_hasDerivAt_zero {g : ℝ → ℝ} {s : Set ℝ} {x_opt x : ℝ}
    (hg : StrictConcaveOn ℝ s g) (hx_opt : x_opt ∈ s) (hx : x ∈ s) (hne : x ≠ x_opt)
    (hg' : HasDerivAt g 0 x_opt) : g x < g x_opt := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsl := hg.lt_slope_of_hasDerivAt hx hx_opt hlt hg'
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hsl; linarith
  · have hsl := hg.slope_lt_of_hasDerivAt hx_opt hx hgt hg'
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hsl; linarith

private lemma strict_max_on_Ici_of_deriv_sign {w w' : ℝ → ℝ} {a x_opt : ℝ} (ha : a < x_opt)
    (hw_cont : ContinuousOn w (Set.Ici a))
    (hderiv_pos : ∀ x ∈ Set.Ioo a x_opt, HasDerivAt w (w' x) x ∧ 0 < w' x)
    (hderiv_neg : ∀ x ∈ Set.Ioi x_opt, HasDerivAt w (w' x) x ∧ w' x < 0)
    {x : ℝ} (hx : a ≤ x) (hne : x ≠ x_opt) : w x < w x_opt := by
  have hmono : StrictMonoOn w (Set.Icc a x_opt) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := w') (convex_Icc a x_opt)
      (hw_cont.mono Set.Icc_subset_Ici_self) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht; exact (hderiv_pos t ht).1.hasDerivWithinAt
    · rw [interior_Icc] at ht; exact (hderiv_pos t ht).2
  have hanti : StrictAntiOn w (Set.Ici x_opt) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := w') (convex_Ici x_opt)
      (hw_cont.mono (Set.Ici_subset_Ici.mpr ha.le)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht; exact (hderiv_neg t ht).1.hasDerivWithinAt
    · rw [interior_Ici] at ht; exact (hderiv_neg t ht).2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmono ⟨hx, hlt.le⟩ ⟨ha.le, le_rfl⟩ hlt
  · exact hanti le_rfl hgt.le hgt

/-! ### Section 1: General prior probabilities and logit transformations -/

/-- Posterior weight `φ(x) * exp (β * x)` associated with prior factor `φ` and belief `β`. -/
noncomputable def priorPosteriorWeight (φ : ℝ → ℝ) (β x : ℝ) : ℝ := φ x * Real.exp (β * x)

lemma priorPosteriorWeight_def (φ : ℝ → ℝ) (β x : ℝ) :
    priorPosteriorWeight φ β x = φ x * Real.exp (β * x) := by rfl

lemma priorPosteriorWeight_pos {φ : ℝ → ℝ} {β x : ℝ} (hφ : 0 < φ x) :
    0 < priorPosteriorWeight φ β x := mul_pos hφ (Real.exp_pos _)

lemma priorPosteriorWeight_nonneg {φ : ℝ → ℝ} {β x : ℝ} (hφ : 0 ≤ φ x) :
    0 ≤ priorPosteriorWeight φ β x := mul_nonneg hφ (Real.exp_pos _).le

/-- Trial prior probability mass function over `ℕ` normalized from positive weights `φ (U n)`. -/
noncomputable def priorTrialPMF (φ : ℝ → ℝ) (U : ℕ → ℝ) (hφ : ∀ n, 0 < φ (U n))
    (hsum : Summable (fun n ↦ φ (U n))) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (φ (U n) / ∑' k, φ (U k)),
    (by exact hasSum_ofReal_normalized (fun n ↦ φ (U n)) hφ hsum)⟩

@[simp, grind =]
lemma priorTrialPMF_apply (φ : ℝ → ℝ) (U : ℕ → ℝ) (hφ : ∀ n, 0 < φ (U n))
    (hsum : Summable (fun n ↦ φ (U n))) (n : ℕ) :
    priorTrialPMF φ U hφ hsum n = ENNReal.ofReal (φ (U n) / ∑' k, φ (U k)) := by rfl

/-- Monotonicity of the trial prior probability in utility whenever `φ` is strictly increasing on
a set containing the utilities. -/
theorem priorTrialPMF_lt_of_strictMonoOn {φ : ℝ → ℝ} {U : ℕ → ℝ} {s : Set ℝ}
    (hφ : ∀ n, 0 < φ (U n)) (hsum : Summable (fun n ↦ φ (U n)))
    (hmono : StrictMonoOn φ s) {i j : ℕ} (hi : U i ∈ s) (hj : U j ∈ s) (hU : U i < U j) :
    priorTrialPMF φ U hφ hsum i < priorTrialPMF φ U hφ hsum j := by
  have hZpos : 0 < ∑' k, φ (U k) := hsum.tsum_pos (fun k ↦ (hφ k).le) 0 (hφ 0)
  rw [priorTrialPMF_apply, priorTrialPMF_apply]
  exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (hφ j) hZpos)).mpr
    (div_lt_div_of_pos_right (hmono hi hj hU) hZpos)

/-- Posterior choice probability mass function over `ℕ` associated with prior factor `φ` and
belief parameter `β`. -/
noncomputable def priorPosteriorPMF (φ : ℝ → ℝ) (U : ℕ → ℝ) (β : ℝ) (hφ : ∀ n, 0 < φ (U n))
    (hsum : Summable (fun n ↦ priorPosteriorWeight φ β (U n))) : PMF ℕ :=
  ⟨fun n ↦
    ENNReal.ofReal (priorPosteriorWeight φ β (U n) / ∑' k, priorPosteriorWeight φ β (U k)),
    (by
      exact hasSum_ofReal_normalized (fun n ↦ priorPosteriorWeight φ β (U n))
        (fun n ↦ priorPosteriorWeight_pos (hφ n)) hsum)⟩

@[simp, grind =]
lemma priorPosteriorPMF_apply (φ : ℝ → ℝ) (U : ℕ → ℝ) (β : ℝ) (hφ : ∀ n, 0 < φ (U n))
    (hsum : Summable (fun n ↦ priorPosteriorWeight φ β (U n))) (n : ℕ) :
    priorPosteriorPMF φ U β hφ hsum n =
      ENNReal.ofReal
        (priorPosteriorWeight φ β (U n) / ∑' k, priorPosteriorWeight φ β (U k)) := by rfl

/-- First derivative of `priorPosteriorWeight φ β` at `x`. -/
theorem hasDerivAt_priorPosteriorWeight {φ : ℝ → ℝ} {β φ' x : ℝ} (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (priorPosteriorWeight φ β) ((φ' + β * φ x) * Real.exp (β * x)) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (β * t)) (β * Real.exp (β * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul β).exp
  change HasDerivAt (fun t ↦ φ t * Real.exp (β * t)) _ x
  convert hφ.fun_mul hexp using 1; ring

/-- The derivative of `priorPosteriorWeight φ β` vanishes iff `φ' + β * φ x = 0`. -/
theorem priorPosteriorWeight_deriv_eq_zero_iff {φ : ℝ → ℝ} {β φ' x : ℝ}
    (hφ : HasDerivAt φ φ' x) :
    deriv (priorPosteriorWeight φ β) x = 0 ↔ φ' + β * φ x = 0 := by
  rw [(hasDerivAt_priorPosteriorWeight hφ).deriv, mul_eq_zero, or_iff_left (Real.exp_pos _).ne']

/-- Second-derivative formula for `priorPosteriorWeight φ β` given first derivative function `φ₁`
and second derivative `φ''` at `x`. -/
theorem hasDerivAt_priorPosteriorWeight_deriv {φ φ₁ : ℝ → ℝ} {β φ'' x : ℝ}
    (hφ : HasDerivAt φ (φ₁ x) x) (hφ₁ : HasDerivAt φ₁ φ'' x) :
    HasDerivAt (fun t ↦ (φ₁ t + β * φ t) * Real.exp (β * t))
      ((φ'' + 2 * β * φ₁ x + β ^ 2 * φ x) * Real.exp (β * x)) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (β * t)) (β * Real.exp (β * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul β).exp
  convert (hφ₁.fun_add (hφ.const_mul β)).fun_mul hexp using 1; ring

/-- At a stationary point where `φ₁ x + β * φ x = 0` and `φ'' - β ^ 2 * φ x < 0`, the first
derivative of `priorPosteriorWeight φ β` vanishes and the second derivative is strictly
negative. -/
theorem priorPosteriorWeight_secondDeriv_of_crit {φ φ₁ : ℝ → ℝ} {β φ'' x : ℝ}
    (hφ : HasDerivAt φ (φ₁ x) x) (hφ₁ : HasDerivAt φ₁ φ'' x)
    (hcrit : φ₁ x + β * φ x = 0) (hsec : φ'' - β ^ 2 * φ x < 0) :
    HasDerivAt (priorPosteriorWeight φ β) 0 x ∧
      HasDerivAt (fun t ↦ (φ₁ t + β * φ t) * Real.exp (β * t))
        ((φ'' - β ^ 2 * φ x) * Real.exp (β * x)) x ∧
      (φ'' - β ^ 2 * φ x) * Real.exp (β * x) < 0 := by
  have heq : φ'' + 2 * β * φ₁ x + β ^ 2 * φ x = φ'' - β ^ 2 * φ x := by
    rw [show φ₁ x = -β * φ x by linarith]; ring
  exact ⟨by simpa [hcrit] using hasDerivAt_priorPosteriorWeight (β := β) hφ,
    by simpa [heq] using hasDerivAt_priorPosteriorWeight_deriv (β := β) hφ hφ₁,
    mul_neg_of_neg_of_pos hsec (Real.exp_pos _)⟩

private lemma logPriorPosterior_hasDerivAt_zero {φ : ℝ → ℝ} {β φ' x_opt : ℝ}
    (hpos : 0 < φ x_opt) (hφ' : HasDerivAt φ φ' x_opt) (hcrit : φ' + β * φ x_opt = 0) :
    HasDerivAt (fun t ↦ Real.log (φ t) + β * t) 0 x_opt := by
  have hderiv_val : φ' / φ x_opt + β = 0 := by have hne := hpos.ne'; field_simp; linarith
  rw [← hderiv_val]
  simpa [mul_one] using (hφ'.log hpos.ne').fun_add ((hasDerivAt_id x_opt).const_mul β)

/-- Global maximization of `priorPosteriorWeight φ β` on a convex domain `s` when `log ∘ φ` is
concave on `s` and the first-order optimality condition holds at `x_opt ∈ s`. -/
theorem priorPosteriorWeight_le_of_log_concave {φ : ℝ → ℝ} {s : Set ℝ} {β φ' x_opt : ℝ}
    (hs : Convex ℝ s) (hφ_pos : ∀ x ∈ s, 0 < φ x)
    (hlog : ConcaveOn ℝ s (fun t ↦ Real.log (φ t)))
    (hx_opt : x_opt ∈ s) (hφ' : HasDerivAt φ φ' x_opt) (hcrit : φ' + β * φ x_opt = 0)
    {x : ℝ} (hx : x ∈ s) :
    priorPosteriorWeight φ β x ≤ priorPosteriorWeight φ β x_opt := by
  have hexp : ∀ t ∈ s, priorPosteriorWeight φ β t = Real.exp (Real.log (φ t) + β * t) :=
    fun t ht ↦ by simp only [priorPosteriorWeight, Real.exp_add, Real.exp_log (hφ_pos t ht)]
  rw [hexp x hx, hexp x_opt hx_opt]
  exact Real.exp_le_exp.mpr (concaveOn_le_of_hasDerivAt_zero
    (hlog.add ((LinearMap.mul ℝ ℝ β).concaveOn hs)) hx_opt hx
    (logPriorPosterior_hasDerivAt_zero (hφ_pos x_opt hx_opt) hφ' hcrit))

/-- Strict global maximization of `priorPosteriorWeight φ β` on a convex domain `s` when
`log ∘ φ` is strictly concave on `s` and the first-order optimality condition holds at
`x_opt ∈ s`. -/
theorem priorPosteriorWeight_strict_max_of_log_strictConcave {φ : ℝ → ℝ} {s : Set ℝ}
    {β φ' x_opt : ℝ} (hs : Convex ℝ s) (hφ_pos : ∀ x ∈ s, 0 < φ x)
    (hlog : StrictConcaveOn ℝ s (fun t ↦ Real.log (φ t)))
    (hx_opt : x_opt ∈ s) (hφ' : HasDerivAt φ φ' x_opt) (hcrit : φ' + β * φ x_opt = 0)
    {x : ℝ} (hx : x ∈ s) (hne : x ≠ x_opt) :
    priorPosteriorWeight φ β x < priorPosteriorWeight φ β x_opt := by
  have hexp : ∀ t ∈ s, priorPosteriorWeight φ β t = Real.exp (Real.log (φ t) + β * t) :=
    fun t ht ↦ by simp only [priorPosteriorWeight, Real.exp_add, Real.exp_log (hφ_pos t ht)]
  rw [hexp x hx, hexp x_opt hx_opt]
  exact Real.exp_lt_exp.mpr (strictConcaveOn_lt_of_hasDerivAt_zero
    (hlog.add_concaveOn ((LinearMap.mul ℝ ℝ β).concaveOn hs)) hx_opt hx hne
    (logPriorPosterior_hasDerivAt_zero (hφ_pos x_opt hx_opt) hφ' hcrit))

/-! ### Power prior `φ(x) = x ^ α` (`α > 0`) -/

/-- First- and second-order optimality conditions at `x_opt = α / |β|` for the power prior
`φ(x) = x ^ α` (`α > 0`, `β < 0`). -/
theorem powerPrior_eq_crit {α β : ℝ} (hα : 0 < α) (hβ : β < 0) :
    let x_opt := α / |β|
    0 < x_opt ∧
      HasDerivAt (fun t : ℝ ↦ t ^ α) (α * x_opt ^ (α - 1)) x_opt ∧
      α * x_opt ^ (α - 1) + β * x_opt ^ α = 0 ∧
      HasDerivAt (fun t : ℝ ↦ α * t ^ (α - 1)) (α * (α - 1) * x_opt ^ (α - 2)) x_opt ∧
      α * (α - 1) * x_opt ^ (α - 2) - β ^ 2 * x_opt ^ α = -α * x_opt ^ (α - 2) ∧
      α * (α - 1) * x_opt ^ (α - 2) - β ^ 2 * x_opt ^ α < 0 ∧
      HasDerivAt (priorPosteriorWeight (fun t : ℝ ↦ t ^ α) β) 0 x_opt := by
  intro x_opt
  have hx_pos : 0 < x_opt := div_pos hα (abs_pos.mpr hβ.ne)
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * x_opt ^ (α - 1)) x_opt :=
    Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
  have hpow1 : x_opt ^ α = x_opt * x_opt ^ (α - 1) := by
    rw [← Real.rpow_one_add' hx_pos.le (by rw [add_sub_cancel]; exact hα.ne')]; congr 1; ring
  have hcrit : α * x_opt ^ (α - 1) + β * x_opt ^ α = 0 := by
    rw [hpow1]
    have hbx : β * x_opt = -α := by simp only [x_opt, abs_of_neg hβ]; field_simp [hβ.ne]
    calc α * x_opt ^ (α - 1) + β * (x_opt * x_opt ^ (α - 1))
        = (α + β * x_opt) * x_opt ^ (α - 1) := by ring
      _ = 0 := by rw [hbx]; ring
  have hderiv2 :
      HasDerivAt (fun t : ℝ ↦ α * t ^ (α - 1)) (α * (α - 1) * x_opt ^ (α - 2)) x_opt := by
    have hbase := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hx_pos.ne')).const_mul α
    simpa [show α * ((α - 1) * x_opt ^ (α - 1 - 1)) = α * (α - 1) * x_opt ^ (α - 2) by
      rw [show α - 1 - 1 = α - 2 by ring]; ring] using hbase
  have hpow2 : x_opt ^ α = x_opt ^ 2 * x_opt ^ (α - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hx_pos]; congr 1; ring
  have hsec_eq :
      α * (α - 1) * x_opt ^ (α - 2) - β ^ 2 * x_opt ^ α = -α * x_opt ^ (α - 2) := by
    rw [hpow2]
    have hbx2 : β ^ 2 * x_opt ^ 2 = α ^ 2 := by
      simp only [x_opt, abs_of_neg hβ]; field_simp [hβ.ne]
    calc α * (α - 1) * x_opt ^ (α - 2) - β ^ 2 * (x_opt ^ 2 * x_opt ^ (α - 2))
        = (α * (α - 1) - β ^ 2 * x_opt ^ 2) * x_opt ^ (α - 2) := by ring
      _ = -α * x_opt ^ (α - 2) := by rw [hbx2]; ring
  exact ⟨hx_pos, hderiv1, hcrit, hderiv2, hsec_eq,
    hsec_eq ▸ mul_neg_of_neg_of_pos (neg_lt_zero.mpr hα) (Real.rpow_pos_of_pos hx_pos _),
    by simpa [hcrit] using hasDerivAt_priorPosteriorWeight (β := β) hderiv1⟩

/-- Evaluation of the power-prior posterior weight at its maximizer `α / |β|`. -/
theorem powerPriorWeight_at_opt {α β : ℝ} (hβ : β < 0) :
    priorPosteriorWeight (fun t : ℝ ↦ t ^ α) β (α / |β|) = (α / |β|) ^ α * Real.exp (-α) := by
  rw [priorPosteriorWeight_def, abs_of_neg hβ]; congr 2; field_simp [hβ.ne]

/-- Strict global maximum of `x ^ α * exp (β * x)` over `x ≥ 0` at `α / |β|`. -/
theorem strict_max_powerPriorWeight {α β x : ℝ} (hα : 0 < α) (hβ : β < 0)
    (hx : 0 ≤ x) (hne : x ≠ α / |β|) :
    priorPosteriorWeight (fun t : ℝ ↦ t ^ α) β x <
      priorPosteriorWeight (fun t : ℝ ↦ t ^ α) β (α / |β|) := by
  have hx_opt_pos : 0 < α / |β| := div_pos hα (abs_pos.mpr hβ.ne)
  have hopt_pos : 0 < priorPosteriorWeight (fun t : ℝ ↦ t ^ α) β (α / |β|) :=
    priorPosteriorWeight_pos (Real.rpow_pos_of_pos hx_opt_pos α)
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simpa [priorPosteriorWeight, Real.zero_rpow hα.ne'] using hopt_pos
  · have hw_pos : 0 < priorPosteriorWeight (fun t : ℝ ↦ t ^ α) β x :=
      priorPosteriorWeight_pos (Real.rpow_pos_of_pos hx_pos α)
    rw [← Real.log_lt_log_iff hw_pos hopt_pos, powerPriorWeight_at_opt hβ, priorPosteriorWeight_def,
      Real.log_mul (Real.rpow_pos_of_pos hx_pos α).ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.rpow_pos_of_pos hx_opt_pos α).ne' (Real.exp_pos _).ne',
      Real.log_rpow hx_pos, Real.log_rpow hx_opt_pos, Real.log_exp, Real.log_exp]
    let u : ℝ := |β| * x / α
    have hu_pos : 0 < u := div_pos (mul_pos (abs_pos.mpr hβ.ne) hx_pos) hα
    have hu_ne : u ≠ 1 := fun hu ↦ hne <| by
      have h1 : |β| * x = α := (div_eq_one_iff_eq hα.ne').mp hu
      have habs : |β| ≠ 0 := (abs_pos.mpr hβ.ne).ne'; field_simp; linarith
    have hlog_u := Real.log_lt_sub_one_of_pos hu_pos hu_ne
    have hlog_x : Real.log x = Real.log u + Real.log (α / |β|) := by
      rw [← Real.log_mul hu_pos.ne' hx_opt_pos.ne']; congr 1
      simp only [u]; field_simp [hα.ne', (abs_pos.mpr hβ.ne).ne']
    have hbx : β * x = -(α * u) := by simp only [u, abs_of_neg hβ]; field_simp [hα.ne']
    rw [hlog_x, hbx]; nlinarith

/-- Non-strict global upper bound for the power-prior posterior weight over `x ≥ 0`. -/
theorem powerPriorWeight_le_max {α β x : ℝ} (hα : 0 < α) (hβ : β < 0) (hx : 0 ≤ x) :
    priorPosteriorWeight (fun t : ℝ ↦ t ^ α) β x ≤
      priorPosteriorWeight (fun t : ℝ ↦ t ^ α) β (α / |β|) := by
  by_cases hne : x = α / |β|; · rw [hne]
  · exact (strict_max_powerPriorWeight hα hβ hx hne).le

/-! ### Logarithmic prior `φ(x) = log (1 + x)` -/

/-- Optimality equation `(1 + x) * log (1 + x) = 1 / |β|` for the logarithmic prior. -/
def logPriorOptEquation (β x : ℝ) : Prop := (1 + x) * Real.log (1 + x) = 1 / |β|

lemma logPriorOptEquation_def (β x : ℝ) :
    logPriorOptEquation β x ↔ (1 + x) * Real.log (1 + x) = 1 / |β| := by rfl

/-- Strict monotonicity of `x ↦ (1 + x) * log (1 + x)` on `[0, ∞)`. -/
theorem strictMonoOn_one_add_mul_log :
    StrictMonoOn (fun x : ℝ ↦ (1 + x) * Real.log (1 + x)) (Set.Ici 0) := by
  intro x hx y _ hxy
  have h1x : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
  calc (1 + x) * Real.log (1 + x) < (1 + x) * Real.log (1 + y) :=
        mul_lt_mul_of_pos_left (Real.log_lt_log h1x (by linarith)) h1x
    _ < (1 + y) * Real.log (1 + y) :=
        mul_lt_mul_of_pos_right (by linarith) (Real.log_pos (by linarith [Set.mem_Ici.mp hx]))

/-- As `x → +∞`, `(1 + x) * log (1 + x) → +∞`. -/
theorem tendsto_one_add_mul_log_atTop :
    Tendsto (fun x : ℝ ↦ (1 + x) * Real.log (1 + x)) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 + x) atTop atTop := tendsto_const_nhds.add_atTop tendsto_id
  exact h1.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp h1)

lemma logPriorOpt_pos {β x : ℝ} (hβ : β < 0) (hx : 0 ≤ x) (heq : logPriorOptEquation β x) :
    0 < x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [logPriorOptEquation, abs_of_neg hβ] at heq; linarith [inv_pos.mpr (neg_pos.mpr hβ)]
  · exact hpos

/-- Existence and uniqueness of the positive solution `x_opt > 0` to
`(1 + x) * log (1 + x) = 1 / |β|` for every negative belief parameter `β < 0`. -/
theorem existsUnique_logPriorOpt {β : ℝ} (hβ : β < 0) :
    ∃! x_opt : ℝ, 0 < x_opt ∧ logPriorOptEquation β x_opt := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 + x) * Real.log (1 + x)) (Set.Ici 0) :=
    (continuous_const.add continuous_id).continuousOn.mul
      (ContinuousOn.log (continuous_const.add continuous_id).continuousOn
        (fun x hx ↦ by linarith [Set.mem_Ici.mp hx]))
  have htarget : 1 / |β| ∈ Set.Ici (((1 : ℝ) + 0) * Real.log (1 + 0)) := by
    simp only [Set.mem_Ici, add_zero, Real.log_one, mul_zero]
    exact div_nonneg zero_le_one (abs_nonneg β)
  obtain ⟨x_opt, hx_mem, hx_eq⟩ :=
    intermediate_value_Ici hcont tendsto_one_add_mul_log_atTop htarget
  refine ⟨x_opt, ⟨logPriorOpt_pos hβ (Set.mem_Ici.mp hx_mem) hx_eq, hx_eq⟩,
    fun y ⟨hy_pos, hy_eq⟩ ↦ strictMonoOn_one_add_mul_log.injOn (Set.mem_Ici.mpr hy_pos.le)
      hx_mem (hy_eq.trans hx_eq.symm)⟩

/-- First- and second-order optimality conditions at `x_opt` for the logarithmic prior
`φ(x) = log (1 + x)`. -/
theorem logPrior_eq_crit {β x_opt : ℝ} (hβ : β < 0) (hx : 0 < x_opt)
    (heq : logPriorOptEquation β x_opt) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + x_opt)⁻¹ x_opt ∧
      (1 + x_opt)⁻¹ + β * Real.log (1 + x_opt) = 0 ∧
      HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) (-((1 + x_opt) ^ 2)⁻¹) x_opt ∧
      -((1 + x_opt) ^ 2)⁻¹ - β ^ 2 * Real.log (1 + x_opt) < 0 ∧
      HasDerivAt (priorPosteriorWeight (fun t : ℝ ↦ Real.log (1 + t)) β) 0 x_opt := by
  have h1x : 0 < 1 + x_opt := by linarith
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + x_opt)⁻¹ x_opt := by
    simpa [one_mul, zero_add] using ((hasDerivAt_id x_opt).const_add 1).log h1x.ne'
  have hcrit : (1 + x_opt)⁻¹ + β * Real.log (1 + x_opt) = 0 := by
    rw [logPriorOptEquation_def, abs_of_neg hβ] at heq
    have h1 : (1 + x_opt) * Real.log (1 + x_opt) = (-β)⁻¹ := by simpa [one_div] using heq
    have h2 : (-β) * ((1 + x_opt) * Real.log (1 + x_opt)) = 1 := by
      rw [h1, mul_inv_cancel₀ (neg_ne_zero.mpr hβ.ne)]
    field_simp [h1x.ne']; linarith
  have hderiv2 : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) (-((1 + x_opt) ^ 2)⁻¹) x_opt := by
    simpa [neg_div, one_div] using ((hasDerivAt_id x_opt).const_add 1).fun_inv h1x.ne'
  have hsec_neg : -((1 + x_opt) ^ 2)⁻¹ - β ^ 2 * Real.log (1 + x_opt) < 0 := by
    have h1 : -((1 + x_opt) ^ 2)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (sq_pos_of_pos h1x))
    have h2 : 0 ≤ β ^ 2 * Real.log (1 + x_opt) :=
      mul_nonneg (sq_nonneg β) (Real.log_nonneg (by linarith))
    linarith
  exact ⟨hderiv1, hcrit, hderiv2, hsec_neg,
    by simpa [hcrit] using hasDerivAt_priorPosteriorWeight (β := β) hderiv1⟩

/-- Strict global maximum of `log (1 + x) * exp (β * x)` over `x ≥ 0` at `x_opt`. -/
theorem strict_max_logPriorWeight {β x_opt x : ℝ} (hβ : β < 0) (hx_opt : 0 < x_opt)
    (heq : logPriorOptEquation β x_opt) (hx : 0 ≤ x) (hne : x ≠ x_opt) :
    priorPosteriorWeight (fun t : ℝ ↦ Real.log (1 + t)) β x <
      priorPosteriorWeight (fun t : ℝ ↦ Real.log (1 + t)) β x_opt := by
  let w : ℝ → ℝ := priorPosteriorWeight (fun t : ℝ ↦ Real.log (1 + t)) β
  let w' : ℝ → ℝ := fun t ↦
    Real.exp (β * t) / (1 + t) * (1 - |β| * ((1 + t) * Real.log (1 + t)))
  have hw_cont : ContinuousOn w (Set.Ici 0) :=
    (ContinuousOn.log (continuous_const.add continuous_id).continuousOn
      (fun t ht ↦ by change (1 : ℝ) + t ≠ 0; linarith [Set.mem_Ici.mp ht])).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hw_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt w (w' t) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1t.ne'
    convert hasDerivAt_priorPosteriorWeight (β := β) hlog using 1
    simp only [w', abs_of_neg hβ]; field_simp [h1t.ne']; ring
  have habs : 0 < |β| := abs_pos.mpr hβ.ne
  change w x < w x_opt
  refine strict_max_on_Ici_of_deriv_sign (w' := w') hx_opt hw_cont
    (fun t ht ↦ ⟨hw_deriv t ht.1.le, ?_⟩) (fun t ht ↦ ⟨hw_deriv t (hx_opt.trans ht).le, ?_⟩)
    hx hne
  · have hgt : (1 + t) * Real.log (1 + t) < 1 / |β| := heq ▸
      strictMonoOn_one_add_mul_log (Set.mem_Ici.mpr ht.1.le) (Set.mem_Ici.mpr hx_opt.le) ht.2
    have hmul : |β| * ((1 + t) * Real.log (1 + t)) < 1 := by
      simpa [one_div, mul_inv_cancel₀ habs.ne'] using mul_lt_mul_of_pos_left hgt habs
    exact mul_pos (div_pos (Real.exp_pos _) (by linarith [ht.1])) (by linarith)
  · have hgt : 1 / |β| < (1 + t) * Real.log (1 + t) := heq ▸
      strictMonoOn_one_add_mul_log (Set.mem_Ici.mpr hx_opt.le)
        (Set.mem_Ici.mpr (hx_opt.trans ht).le) ht
    have hmul : 1 < |β| * ((1 + t) * Real.log (1 + t)) := by
      simpa [one_div, mul_inv_cancel₀ habs.ne'] using mul_lt_mul_of_pos_left hgt habs
    exact mul_neg_of_pos_of_neg (div_pos (Real.exp_pos _) (by linarith [hx_opt.trans ht]))
      (by linarith)

/-- Scaled logarithmic prior optimization (`U = U₀ * x`, `U₀ > 0`) over `U ≥ 0`. -/
theorem strict_max_logPriorWeight_scaled {U₀ β x_opt U : ℝ} (hU₀ : 0 < U₀) (hβ : β < 0)
    (hx_opt : 0 < x_opt) (heq : logPriorOptEquation (β * U₀) x_opt)
    (hU : 0 ≤ U) (hne : U ≠ U₀ * x_opt) :
    priorPosteriorWeight (fun u : ℝ ↦ Real.log (1 + u / U₀)) β U <
      priorPosteriorWeight (fun u : ℝ ↦ Real.log (1 + u / U₀)) β (U₀ * x_opt) := by
  have hx_ne : U / U₀ ≠ x_opt := fun h ↦ hne (by rw [← h]; field_simp [hU₀.ne'])
  have hcore := strict_max_logPriorWeight (mul_neg_of_neg_of_pos hβ hU₀) hx_opt heq
    (div_nonneg hU hU₀.le) hx_ne
  simpa [priorPosteriorWeight, show (β * U₀) * (U / U₀) = β * U by field_simp [hU₀.ne'],
    show (β * U₀) * x_opt = β * (U₀ * x_opt) by ring,
    show U₀ * x_opt / U₀ = x_opt by field_simp [hU₀.ne']] using hcore

/-! ### General logit transformation `V(x) = b * x ^ γ + c` -/

/-- Unnormalized logit posterior weight `exp (V x + β * x)` for value transformation `V`. -/
noncomputable def logitPosteriorWeight (V : ℝ → ℝ) (β x : ℝ) : ℝ := Real.exp (V x + β * x)

lemma logitPosteriorWeight_def (V : ℝ → ℝ) (β x : ℝ) :
    logitPosteriorWeight V β x = Real.exp (V x + β * x) := by rfl

lemma logitPosteriorWeight_pos (V : ℝ → ℝ) (β x : ℝ) : 0 < logitPosteriorWeight V β x :=
  Real.exp_pos _

/-- Logit posterior probability mass function over `ℕ` when `exp (V (U n) + β * U n)` is
summable. -/
noncomputable def logitPosteriorPMF (V : ℝ → ℝ) (U : ℕ → ℝ) (β : ℝ)
    (hsum : Summable (fun n ↦ logitPosteriorWeight V β (U n))) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (logitPosteriorWeight V β (U n) / ∑' k, logitPosteriorWeight V β (U k)),
    (by
      exact hasSum_ofReal_normalized (fun n ↦ logitPosteriorWeight V β (U n))
        (fun n ↦ logitPosteriorWeight_pos V β (U n)) hsum)⟩

@[simp, grind =]
lemma logitPosteriorPMF_apply (V : ℝ → ℝ) (U : ℕ → ℝ) (β : ℝ)
    (hsum : Summable (fun n ↦ logitPosteriorWeight V β (U n))) (n : ℕ) :
    logitPosteriorPMF V U β hsum n =
      ENNReal.ofReal (logitPosteriorWeight V β (U n) / ∑' k, logitPosteriorWeight V β (U k)) := by
  rfl

/-- First derivative of `logitPosteriorWeight V β` at `x`. -/
theorem hasDerivAt_logitPosteriorWeight {V : ℝ → ℝ} {β V' x : ℝ} (hV : HasDerivAt V V' x) :
    HasDerivAt (logitPosteriorWeight V β) ((V' + β) * Real.exp (V x + β * x)) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ V t + β * t) (V' + β) x := by
    simpa [mul_one] using hV.fun_add ((hasDerivAt_id x).const_mul β)
  change HasDerivAt (fun t ↦ Real.exp (V t + β * t)) _ x
  simpa [mul_comm] using hexp.exp

/-- First- and second-order optimality conditions for `logitPosteriorWeight V β`: when
`β + V₁ x = 0` and `V'' < 0`, the first derivative vanishes and the second derivative equals
`V'' * exp (V x + β * x) < 0`. -/
theorem logitPosteriorWeight_secondDeriv_of_crit {V V₁ : ℝ → ℝ} {β V'' x : ℝ}
    (hV : HasDerivAt V (V₁ x) x) (hV₁ : HasDerivAt V₁ V'' x)
    (hcrit : β + V₁ x = 0) (hsec : V'' < 0) :
    HasDerivAt (logitPosteriorWeight V β) 0 x ∧
      HasDerivAt (fun t ↦ (V₁ t + β) * Real.exp (V t + β * t))
        (V'' * Real.exp (V x + β * x)) x ∧
      V'' * Real.exp (V x + β * x) < 0 := by
  have hsum_zero : V₁ x + β = 0 := by linarith
  have harg : HasDerivAt (fun t ↦ V t + β * t) (V₁ x + β) x := by
    simpa [mul_one] using hV.fun_add ((hasDerivAt_id x).const_mul β)
  have hexp : HasDerivAt (fun t ↦ Real.exp (V t + β * t))
      ((V₁ x + β) * Real.exp (V x + β * x)) x := by simpa [mul_comm] using harg.exp
  exact ⟨by simpa [hsum_zero] using hasDerivAt_logitPosteriorWeight (β := β) hV,
    by simpa [hsum_zero] using (hV₁.add_const β).fun_mul hexp,
    mul_neg_of_neg_of_pos hsec (Real.exp_pos _)⟩

/-- Global maximization of `logitPosteriorWeight V β` on a convex domain `s` when `V` is concave
on `s` and `V' x_opt = -β`. -/
theorem logitPosteriorWeight_le_of_concave {V : ℝ → ℝ} {s : Set ℝ} {β x_opt : ℝ}
    (hs : Convex ℝ s) (hV : ConcaveOn ℝ s V) (hx_opt : x_opt ∈ s)
    (hV' : HasDerivAt V (-β) x_opt) {x : ℝ} (hx : x ∈ s) :
    logitPosteriorWeight V β x ≤ logitPosteriorWeight V β x_opt := by
  have hg' : HasDerivAt (fun t ↦ V t + β * t) 0 x_opt := by
    simpa [mul_one] using hV'.fun_add ((hasDerivAt_id x_opt).const_mul β)
  exact Real.exp_le_exp.mpr (concaveOn_le_of_hasDerivAt_zero
    (hV.add ((LinearMap.mul ℝ ℝ β).concaveOn hs)) hx_opt hx hg')

/-- Strict global maximum of `logitPosteriorWeight V β` on a convex domain `s` when `V` is
strictly concave on `s` and `V' x_opt = -β`. -/
theorem logitPosteriorWeight_strict_max_of_strictConcave {V : ℝ → ℝ} {s : Set ℝ} {β x_opt : ℝ}
    (hs : Convex ℝ s) (hV : StrictConcaveOn ℝ s V) (hx_opt : x_opt ∈ s)
    (hV' : HasDerivAt V (-β) x_opt) {x : ℝ} (hx : x ∈ s) (hne : x ≠ x_opt) :
    logitPosteriorWeight V β x < logitPosteriorWeight V β x_opt := by
  have hg' : HasDerivAt (fun t ↦ V t + β * t) 0 x_opt := by
    simpa [mul_one] using hV'.fun_add ((hasDerivAt_id x_opt).const_mul β)
  exact Real.exp_lt_exp.mpr (strictConcaveOn_lt_of_hasDerivAt_zero
    (hV.add_concaveOn ((LinearMap.mul ℝ ℝ β).concaveOn hs)) hx_opt hx hne hg')

/-- Optimal point `(b * γ / |β|) ^ (1 / (1 - γ))` for `V(x) = b * x ^ γ + c`. -/
noncomputable def powerLogitOpt (b γ β : ℝ) : ℝ := (b * γ / |β|) ^ (1 / (1 - γ))

lemma powerLogitOpt_def (b γ β : ℝ) : powerLogitOpt b γ β = (b * γ / |β|) ^ (1 / (1 - γ)) := by rfl

lemma powerLogitOpt_pos {b γ β : ℝ} (hb : 0 < b) (hγ0 : 0 < γ) (hβ : β < 0) :
    0 < powerLogitOpt b γ β :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hb hγ0) (abs_pos.mpr hβ.ne)) _

private lemma powerLogitOpt_rpow {b γ β : ℝ} (hb : 0 < b) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hβ : β < 0) : (powerLogitOpt b γ β) ^ (γ - 1) = |β| / (b * γ) := by
  rw [powerLogitOpt_def, ← Real.rpow_mul (div_pos (mul_pos hb hγ0) (abs_pos.mpr hβ.ne)).le]
  have hexp : 1 / (1 - γ) * (γ - 1) = -1 := by
    have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'; field_simp; ring
  rw [hexp, Real.rpow_neg_one, inv_div]

/-- First- and second-order optimality conditions for `V(x) = b * x ^ γ + c`
(`b > 0`, `0 < γ < 1`, `β < 0`). -/
theorem powerLogit_eq_crit {b γ c β : ℝ} (hb : 0 < b) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : β < 0) :
    let x_opt := powerLogitOpt b γ β
    0 < x_opt ∧
      HasDerivAt (fun t : ℝ ↦ b * t ^ γ + c) (-β) x_opt ∧
      HasDerivAt (fun t : ℝ ↦ b * γ * t ^ (γ - 1)) (b * γ * (γ - 1) * x_opt ^ (γ - 2)) x_opt ∧
      b * γ * (γ - 1) * x_opt ^ (γ - 2) < 0 := by
  intro x_opt
  have hx_pos : 0 < x_opt := powerLogitOpt_pos hb hγ0 hβ
  have hval : b * (γ * x_opt ^ (γ - 1)) = -β := by
    rw [powerLogitOpt_rpow hb hγ0 hγ1 hβ, abs_of_neg hβ]; field_simp [(mul_pos hb hγ0).ne']
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ b * t ^ γ + c) (-β) x_opt := by
    simpa [hval] using
      ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hx_pos.ne')).const_mul b).add_const c
  have hderiv2 :
      HasDerivAt (fun t : ℝ ↦ b * γ * t ^ (γ - 1)) (b * γ * (γ - 1) * x_opt ^ (γ - 2)) x_opt := by
    have hbase := (Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hx_pos.ne')).const_mul (b * γ)
    simpa [show b * γ * ((γ - 1) * x_opt ^ (γ - 1 - 1)) = b * γ * (γ - 1) * x_opt ^ (γ - 2) by
      rw [show γ - 1 - 1 = γ - 2 by ring]; ring] using hbase
  exact ⟨hx_pos, hderiv1, hderiv2, mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos hb hγ0) (sub_neg.mpr hγ1)) (Real.rpow_pos_of_pos hx_pos _)⟩

/-- Strict global maximum of `exp (b * x ^ γ + c + β * x)` over `x ≥ 0` at `powerLogitOpt b γ β`. -/
theorem strict_max_powerLogitWeight {b γ c β x : ℝ} (hb : 0 < b) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hβ : β < 0) (hx : 0 ≤ x) (hne : x ≠ powerLogitOpt b γ β) :
    logitPosteriorWeight (fun t : ℝ ↦ b * t ^ γ + c) β x <
      logitPosteriorWeight (fun t : ℝ ↦ b * t ^ γ + c) β (powerLogitOpt b γ β) := by
  let x_opt := powerLogitOpt b γ β
  have hx_opt_pos := powerLogitOpt_pos hb hγ0 hβ
  have hpow_opt : x_opt ^ (γ - 1) = -β / (b * γ) := by
    simpa [abs_of_neg hβ] using powerLogitOpt_rpow hb hγ0 hγ1 hβ
  let h : ℝ → ℝ := fun t ↦ b * t ^ γ + β * t
  let h' : ℝ → ℝ := fun t ↦ b * γ * t ^ (γ - 1) + β
  have hh_cont : ContinuousOn h (Set.Ici 0) :=
    ((continuous_const.mul (continuous_id.rpow_const (fun _ ↦ Or.inr hγ0.le))).add
      (continuous_const.mul continuous_id)).continuousOn
  have hh_deriv : ∀ t : ℝ, 0 < t → HasDerivAt h (h' t) t := fun t ht ↦ by
    have hr := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl ht.ne')).const_mul b
    have hl : HasDerivAt (fun s : ℝ ↦ β * s) β t := by simpa using (hasDerivAt_id t).const_mul β
    simpa [h, h', mul_assoc] using hr.fun_add hl
  have hbg : 0 < b * γ := mul_pos hb hγ0
  have hmax : h x < h x_opt := by
    refine strict_max_on_Ici_of_deriv_sign (w' := h') hx_opt_pos hh_cont
      (fun t ht ↦ ⟨hh_deriv t ht.1, ?_⟩) (fun t ht ↦ ⟨hh_deriv t (hx_opt_pos.trans ht), ?_⟩)
      hx hne
    · have hmul : -β < b * γ * t ^ (γ - 1) := by
        calc -β = b * γ * x_opt ^ (γ - 1) := by rw [hpow_opt]; field_simp [hbg.ne']
          _ < b * γ * t ^ (γ - 1) :=
            mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg ht.1 ht.2 (sub_neg.mpr hγ1)) hbg
      linarith [show h' t = b * γ * t ^ (γ - 1) + β from rfl]
    · have hmul : b * γ * t ^ (γ - 1) < -β := by
        calc b * γ * t ^ (γ - 1) < b * γ * x_opt ^ (γ - 1) :=
            mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx_opt_pos ht (sub_neg.mpr hγ1)) hbg
          _ = -β := by rw [hpow_opt]; field_simp [hbg.ne']
      linarith [show h' t = b * γ * t ^ (γ - 1) + β from rfl]
  simp only [logitPosteriorWeight]
  exact Real.exp_lt_exp.mpr (by linarith [show h x < h x_opt from hmax])

/-- Non-strict global upper bound for the power-logit posterior weight over `x ≥ 0`. -/
theorem powerLogitWeight_le_max {b γ c β x : ℝ} (hb : 0 < b) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hβ : β < 0) (hx : 0 ≤ x) :
    logitPosteriorWeight (fun t : ℝ ↦ b * t ^ γ + c) β x ≤
      logitPosteriorWeight (fun t : ℝ ↦ b * t ^ γ + c) β (powerLogitOpt b γ β) := by
  by_cases hne : x = powerLogitOpt b γ β
  · rw [hne]
  · exact (strict_max_powerLogitWeight hb hγ0 hγ1 hβ hx hne).le

/-! ### Section 2: Repeated Bernoulli Games -/

/-- Average per-game expected monetary value `U_N = 1 + log₂ N` for `N` repeated games. -/
noncomputable def repeatedMeanValue (N : ℕ) : ℝ := 1 + Real.logb 2 (N : ℝ)

lemma repeatedMeanValue_def (N : ℕ) : repeatedMeanValue N = 1 + Real.logb 2 (N : ℝ) := by rfl

/-- On dyadic run counts `N = 2 ^ k`, the average per-game value simplifies to `k + 1`. -/
@[simp]
theorem repeatedMeanValue_pow_two (k : ℕ) : repeatedMeanValue (2 ^ k) = (k : ℝ) + 1 := by
  rw [repeatedMeanValue_def, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
    Real.logb_rpow two_pos (by norm_num), add_comm]

lemma one_le_repeatedMeanValue {N : ℕ} (hN : 1 ≤ N) : 1 ≤ repeatedMeanValue N := by
  linarith [repeatedMeanValue_def N,
    Real.logb_nonneg one_lt_two (by exact_mod_cast hN : (1 : ℝ) ≤ N)]

lemma repeatedMeanValue_pos {N : ℕ} (hN : 1 ≤ N) : 0 < repeatedMeanValue N :=
  lt_of_lt_of_le zero_lt_one (one_le_repeatedMeanValue hN)

/-- Divergence of `repeatedMeanValue N` to `+∞` as `N → ∞`. -/
theorem tendsto_repeatedMeanValue_atTop : Tendsto repeatedMeanValue atTop atTop := by
  have hnat : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / Real.log 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (Real.log_pos one_lt_two)
  refine ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop hnat).congr fun N ↦ ?_
  rw [repeatedMeanValue_def, Real.logb]

/-- Unnormalized weight `(k + 1) * exp (β * (k + 1))` for `N = 2 ^ k` (`k : ℕ`). -/
noncomputable def dyadicRepeatedWeight (β : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * Real.exp (β * ((k : ℝ) + 1))

lemma dyadicRepeatedWeight_def (β : ℝ) (k : ℕ) :
    dyadicRepeatedWeight β k = ((k : ℝ) + 1) * Real.exp (β * ((k : ℝ) + 1)) := by rfl

lemma dyadicRepeatedWeight_eq (β : ℝ) (k : ℕ) :
    dyadicRepeatedWeight β k =
      repeatedMeanValue (2 ^ k) * Real.exp (β * repeatedMeanValue (2 ^ k)) := by
  rw [dyadicRepeatedWeight_def, repeatedMeanValue_pow_two]

lemma dyadicRepeatedWeight_pos (β : ℝ) (k : ℕ) : 0 < dyadicRepeatedWeight β k :=
  mul_pos (by positivity) (Real.exp_pos _)

/-- Summability of `dyadicRepeatedWeight β` for every negative belief parameter `β < 0`. -/
theorem summable_dyadicRepeatedWeight {β : ℝ} (hβ : β < 0) : Summable (dyadicRepeatedWeight β) := by
  have hnorm : ‖Real.exp β‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; exact hβ
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h0 := summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr hβ)
  refine ((h1.add h0).mul_left (Real.exp β)).congr fun k ↦ ?_
  rw [dyadicRepeatedWeight_def, mul_add β (k : ℝ) 1, Real.exp_add, mul_comm β (k : ℝ),
    Real.exp_nat_mul]
  simp only [pow_one, mul_one]; ring

/-- Normalized `PMF ℕ` over dyadic run counts `N = 2 ^ k` (`k : ℕ`) for any `β < 0`. -/
noncomputable def dyadicRepeatedPMF {β : ℝ} (hβ : β < 0) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (dyadicRepeatedWeight β k / ∑' j, dyadicRepeatedWeight β j),
    (by
      exact hasSum_ofReal_normalized (dyadicRepeatedWeight β) (dyadicRepeatedWeight_pos β)
        (summable_dyadicRepeatedWeight hβ))⟩

@[simp, grind =]
lemma dyadicRepeatedPMF_apply {β : ℝ} (hβ : β < 0) (k : ℕ) :
    dyadicRepeatedPMF hβ k =
      ENNReal.ofReal (dyadicRepeatedWeight β k / ∑' j, dyadicRepeatedWeight β j) := by rfl

/-- Existence of a finite stochastically optimal dyadic run index `k_opt : ℕ` maximizing
`dyadicRepeatedPMF hβ` for every `β < 0`. -/
theorem exists_optimal_dyadicRepeated {β : ℝ} (hβ : β < 0) :
    ∃ k_opt : ℕ, ∀ k : ℕ, dyadicRepeatedPMF hβ k ≤ dyadicRepeatedPMF hβ k_opt := by
  have hsum := summable_dyadicRepeatedWeight hβ
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (dyadicRepeatedWeight_pos β 0)))
  obtain ⟨k_opt, _, hk_opt⟩ := Finset.exists_max_image (Finset.range (N + 1))
    (dyadicRepeatedWeight β) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨k_opt, fun k ↦ ?_⟩
  have hle : dyadicRepeatedWeight β k ≤ dyadicRepeatedWeight β k_opt := by
    by_cases hk : k < N + 1
    · exact hk_opt k (Finset.mem_range.mpr hk)
    · exact (hN k (by omega)).le.trans (hk_opt 0 (Finset.mem_range.mpr (Nat.succ_pos N)))
  have hZpos := hsum.tsum_pos (fun j ↦ (dyadicRepeatedWeight_pos β j).le) 0
    (dyadicRepeatedWeight_pos β 0)
  rw [dyadicRepeatedPMF_apply, dyadicRepeatedPMF_apply]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hle hZpos.le)

/-- Unnormalized weight `(1 + log₂ N) * exp (β * (1 + log₂ N))` over positive integer run counts
`N : ℕ+`. -/
noncomputable def intRepeatedWeight (β : ℝ) (N : ℕ+) : ℝ :=
  repeatedMeanValue N * Real.exp (β * repeatedMeanValue N)

lemma intRepeatedWeight_def (β : ℝ) (N : ℕ+) :
    intRepeatedWeight β N = repeatedMeanValue N * Real.exp (β * repeatedMeanValue N) := by rfl

lemma intRepeatedWeight_pos (β : ℝ) (N : ℕ+) : 0 < intRepeatedWeight β N :=
  mul_pos (repeatedMeanValue_pos N.pos) (Real.exp_pos _)

private lemma intRepeatedWeight_eq_rpow (β : ℝ) (N : ℕ+) :
    intRepeatedWeight β N = Real.exp β * repeatedMeanValue N * (N : ℝ) ^ (β / Real.log 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N.pos
  have hexp : Real.exp (β * Real.logb 2 (N : ℝ)) = (N : ℝ) ^ (β / Real.log 2) := by
    rw [Real.logb, Real.rpow_def_of_pos hNpos]; congr 1; ring
  rw [intRepeatedWeight_def, repeatedMeanValue_def, mul_add β 1 _, Real.exp_add, mul_one, hexp]
  ring

/-- Summability of `intRepeatedWeight β` over all `N : ℕ+` when `β < -Real.log 2`. -/
theorem summable_intRepeatedWeight_of_lt_neg_log_two {β : ℝ} (hβ : β < -Real.log 2) :
    Summable (intRepeatedWeight β) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let p : ℝ := -β / Real.log 2
  have hp : 1 < p := (one_lt_div hlog2).mpr (by linarith)
  let δ : ℝ := (p - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hq : 1 < p - δ := by dsimp [δ]; linarith
  have hp_pnat : Summable (fun N : ℕ+ ↦ 1 / (N : ℝ) ^ (p - δ)) :=
    (Real.summable_one_div_nat_rpow.mpr hq).comp_injective PNat.coe_injective
  let C : ℝ := Real.exp β * (1 + (δ * Real.log 2)⁻¹)
  refine Summable.of_nonneg_of_le (fun N ↦ (intRepeatedWeight_pos β N).le) (fun N ↦ ?_)
    (hp_pnat.mul_left C)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast N.pos
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hNδ1 : 1 ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1 hδ.le
  have hlog_bound : Real.log (N : ℝ) ≤ (N : ℝ) ^ δ / δ := by
    have h1 : δ * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ δ) := (Real.log_rpow hNpos _).symm
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos δ)
    exact (le_div_iff₀' hδ).mpr (by linarith)
  have hmean_bound : repeatedMeanValue N ≤ (1 + (δ * Real.log 2)⁻¹) * (N : ℝ) ^ δ := by
    rw [repeatedMeanValue_def, Real.logb]
    calc 1 + Real.log (N : ℝ) / Real.log 2
        ≤ (N : ℝ) ^ δ + ((N : ℝ) ^ δ / δ) / Real.log 2 :=
          add_le_add hNδ1 (div_le_div_of_nonneg_right hlog_bound hlog2.le)
      _ = (1 + (δ * Real.log 2)⁻¹) * (N : ℝ) ^ δ := by field_simp [hδ.ne', hlog2.ne']
  have hrpow_eq : (N : ℝ) ^ δ * (N : ℝ) ^ (β / Real.log 2) = 1 / (N : ℝ) ^ (p - δ) := by
    rw [← Real.rpow_add hNpos, show δ + β / Real.log 2 = -(p - δ) by dsimp [p]; ring,
      Real.rpow_neg hNpos.le, one_div]
  rw [intRepeatedWeight_eq_rpow]
  calc Real.exp β * repeatedMeanValue N * (N : ℝ) ^ (β / Real.log 2)
      ≤ Real.exp β * ((1 + (δ * Real.log 2)⁻¹) * (N : ℝ) ^ δ) * (N : ℝ) ^ (β / Real.log 2) := by
        gcongr
    _ = C * (1 / (N : ℝ) ^ (p - δ)) := by
        rw [← hrpow_eq]; simp only [C]; ring

/-- Divergence of `intRepeatedWeight β` over all `N : ℕ+` whenever `-Real.log 2 ≤ β`. -/
theorem not_summable_intRepeatedWeight_of_neg_log_two_le {β : ℝ} (hβ : -Real.log 2 ≤ β) :
    ¬ Summable (intRepeatedWeight β) := by
  intro hsum
  have hexp_ge : (-1 : ℝ) ≤ β / Real.log 2 :=
    (le_div_iff₀ (Real.log_pos one_lt_two)).mpr (by linarith)
  have hle : ∀ N : ℕ+, Real.exp β * (N : ℝ) ^ (-1 : ℝ) ≤ intRepeatedWeight β N := fun N ↦ by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast N.pos
    have hmean := one_le_repeatedMeanValue N.pos
    have hrpow := Real.rpow_le_rpow_of_exponent_le hN1 hexp_ge
    rw [intRepeatedWeight_eq_rpow]
    calc Real.exp β * (N : ℝ) ^ (-1 : ℝ) ≤ Real.exp β * 1 * (N : ℝ) ^ (β / Real.log 2) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le
      _ ≤ Real.exp β * repeatedMeanValue N * (N : ℝ) ^ (β / Real.log 2) := by gcongr
  have hpnat_inv : Summable (fun N : ℕ+ ↦ (N : ℝ) ^ (-1 : ℝ)) := by
    have hpnat_sum := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum
    simpa [inv_mul_cancel_left₀ (Real.exp_pos β).ne'] using hpnat_sum.mul_left (Real.exp β)⁻¹
  have hnat_sum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
    let e : ℕ ≃ ℕ+ := ⟨fun n ↦ ⟨n + 1, Nat.succ_pos n⟩, fun N ↦ N.val - 1,
      fun n ↦ by simp, fun N ↦ Subtype.ext (Nat.sub_add_cancel N.pos)⟩
    exact (summable_nat_add_iff 1).mp ((e.summable_iff.mpr hpnat_inv).congr fun _ ↦ rfl)
  exact (lt_irrefl (-1 : ℝ)) (Real.summable_nat_rpow.mp hnat_sum)

/-- Exact summability characterization for `intRepeatedWeight β` over `ℕ+`: summable iff
`β < -Real.log 2`. -/
theorem summable_intRepeatedWeight_iff (β : ℝ) :
    Summable (intRepeatedWeight β) ↔ β < -Real.log 2 :=
  ⟨fun h ↦ by
    by_contra hge; exact not_summable_intRepeatedWeight_of_neg_log_two_le (not_lt.mp hge) h,
   summable_intRepeatedWeight_of_lt_neg_log_two⟩

/-- Normalized `PMF ℕ+` over positive integer run counts `N : ℕ+` for `β < -Real.log 2`. -/
noncomputable def intRepeatedPMF {β : ℝ} (hβ : β < -Real.log 2) : PMF ℕ+ :=
  ⟨fun N ↦ ENNReal.ofReal (intRepeatedWeight β N / ∑' M, intRepeatedWeight β M),
    (by
      exact hasSum_ofReal_normalized (intRepeatedWeight β) (intRepeatedWeight_pos β)
        (summable_intRepeatedWeight_of_lt_neg_log_two hβ))⟩

@[simp, grind =]
lemma intRepeatedPMF_apply {β : ℝ} (hβ : β < -Real.log 2) (N : ℕ+) :
    intRepeatedPMF hβ N =
      ENNReal.ofReal (intRepeatedWeight β N / ∑' M, intRepeatedWeight β M) := by rfl

/-- Continuous repeated-game weight `(1 + log₂ N) * exp (β * (1 + log₂ N))`. -/
noncomputable def continuousRepeatedWeight (β N : ℝ) : ℝ :=
  (1 + Real.logb 2 N) * Real.exp (β * (1 + Real.logb 2 N))

lemma continuousRepeatedWeight_def (β N : ℝ) :
    continuousRepeatedWeight β N =
      (1 + Real.logb 2 N) * Real.exp (β * (1 + Real.logb 2 N)) := by rfl

/-- Continuous optimal number of repeated runs `N_opt = 2 ^ (1 / |β| - 1)`. -/
noncomputable def repeatedOptRuns (β : ℝ) : ℝ := (2 : ℝ) ^ (1 / |β| - 1)

lemma repeatedOptRuns_def (β : ℝ) : repeatedOptRuns β = (2 : ℝ) ^ (1 / |β| - 1) := by rfl
lemma repeatedOptRuns_pos (β : ℝ) : 0 < repeatedOptRuns β := Real.rpow_pos_of_pos two_pos _

/-- At `N_opt = 2 ^ (1 / |β| - 1)`, the mean repeated value `1 + log₂ N_opt` equals `1 / |β|`. -/
theorem repeatedMeanValue_opt_eq (β : ℝ) :
    1 + Real.logb 2 (repeatedOptRuns β) = 1 / |β| := by
  rw [repeatedOptRuns_def, Real.logb_rpow two_pos (by norm_num)]; ring

private lemma continuousRepeatedWeight_at_opt {β : ℝ} (hβ : β < 0) :
    continuousRepeatedWeight β (repeatedOptRuns β) = (|β| * Real.exp 1)⁻¹ := by
  rw [continuousRepeatedWeight_def, repeatedMeanValue_opt_eq β, abs_of_neg hβ,
    show β * (1 / -β) = -1 by field_simp [hβ.ne], Real.exp_neg]
  field_simp [hβ.ne]

private lemma exp_sub_one_mul_exp {β u : ℝ} (hβ : β < 0) :
    Real.exp (|β| * u - 1) * Real.exp (β * u) = (Real.exp 1)⁻¹ := by
  rw [← Real.exp_add, abs_of_neg hβ, show -β * u - 1 + β * u = -1 by ring, Real.exp_neg]

/-- Global upper bound on `continuousRepeatedWeight β` for `β < 0`. -/
theorem continuousRepeatedWeight_le_max {β : ℝ} (hβ : β < 0) (N : ℝ) :
    continuousRepeatedWeight β N ≤ continuousRepeatedWeight β (repeatedOptRuns β) := by
  rw [continuousRepeatedWeight_at_opt hβ, continuousRepeatedWeight_def]
  have habs_pos : 0 < |β| := abs_pos.mpr hβ.ne
  let u : ℝ := 1 + Real.logb 2 N
  have hexp : |β| * u ≤ Real.exp (|β| * u - 1) := by simpa using Real.add_one_le_exp (|β| * u - 1)
  have hmul : |β| * (u * Real.exp (β * u)) ≤ (Real.exp 1)⁻¹ := by
    calc |β| * (u * Real.exp (β * u)) = (|β| * u) * Real.exp (β * u) := by ring
      _ ≤ Real.exp (|β| * u - 1) * Real.exp (β * u) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = (Real.exp 1)⁻¹ := exp_sub_one_mul_exp hβ
  calc u * Real.exp (β * u) ≤ (Real.exp 1)⁻¹ / |β| := (le_div_iff₀' habs_pos).mpr hmul
    _ = (|β| * Real.exp 1)⁻¹ := by field_simp [habs_pos.ne']

/-- Strict global maximum of `continuousRepeatedWeight β` over `N > 0` at `2 ^ (1 / |β| - 1)`. -/
theorem strict_max_continuousRepeatedWeight {β N : ℝ} (hβ : β < 0) (hN : 0 < N)
    (hne : N ≠ repeatedOptRuns β) :
    continuousRepeatedWeight β N < continuousRepeatedWeight β (repeatedOptRuns β) := by
  rw [continuousRepeatedWeight_at_opt hβ, continuousRepeatedWeight_def]
  have habs_pos : 0 < |β| := abs_pos.mpr hβ.ne
  let u : ℝ := 1 + Real.logb 2 N
  have hu_ne : u ≠ 1 / |β| := fun hu ↦ hne <| by
    have hlogb : Real.logb 2 N = 1 / |β| - 1 := by linarith [show u = 1 + Real.logb 2 N from rfl]
    rw [repeatedOptRuns_def, ← hlogb, Real.rpow_logb two_pos (by norm_num) hN]
  have hy : |β| * u - 1 ≠ 0 := fun h ↦ hu_ne <| by
    have h1 : |β| * u = 1 := sub_eq_zero.mp h; field_simp [habs_pos.ne']; linarith
  have hmul : |β| * (u * Real.exp (β * u)) < (Real.exp 1)⁻¹ := by
    calc |β| * (u * Real.exp (β * u)) = (|β| * u) * Real.exp (β * u) := by ring
      _ < Real.exp (|β| * u - 1) * Real.exp (β * u) :=
        mul_lt_mul_of_pos_right (by simpa using Real.add_one_lt_exp hy) (Real.exp_pos _)
      _ = (Real.exp 1)⁻¹ := exp_sub_one_mul_exp hβ
  calc u * Real.exp (β * u) < (Real.exp 1)⁻¹ / |β| := (lt_div_iff₀' habs_pos).mpr hmul
    _ = (|β| * Real.exp 1)⁻¹ := by field_simp [habs_pos.ne']

/-- When `|β| ≤ 1`, the global maximizer `repeatedOptRuns β` satisfies `1 ≤ repeatedOptRuns β`, so
it is the unique global maximizer on `[1, ∞)`. -/
theorem strict_max_continuousRepeatedWeight_ge_one_of_abs_le_one {β N : ℝ} (hβ : β < 0)
    (habs : |β| ≤ 1) (hN : 1 ≤ N) (hne : N ≠ repeatedOptRuns β) :
    1 ≤ repeatedOptRuns β ∧
      continuousRepeatedWeight β N < continuousRepeatedWeight β (repeatedOptRuns β) :=
  ⟨Real.one_le_rpow one_le_two (by linarith [(one_le_div (abs_pos.mpr hβ.ne)).mpr habs]),
    strict_max_continuousRepeatedWeight hβ (lt_of_lt_of_le zero_lt_one hN) hne⟩

/-- When `1 < |β|`, `continuousRepeatedWeight β` is strictly decreasing on `[1, ∞)`. -/
theorem strictAntiOn_continuousRepeatedWeight_Ici_one {β : ℝ} (hβ : β < 0) (habs : 1 < |β|) :
    StrictAntiOn (continuousRepeatedWeight β) (Set.Ici (1 : ℝ)) := by
  let g : ℝ → ℝ := fun x ↦ x * Real.exp (β * x)
  have hg_cont : ContinuousOn g (Set.Ici (1 / |β|)) :=
    (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hg_anti : StrictAntiOn g (Set.Ici (1 / |β|)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun x ↦ (1 + β * x) * Real.exp (β * x)) (convex_Ici (1 / |β|)) hg_cont
      (fun x _ ↦ ?_) (fun x hx ↦ ?_)
    · have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (β * t)) (β * Real.exp (β * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul β).exp
      have hd : HasDerivAt g ((1 + β * x) * Real.exp (β * x)) x := by
        convert h1.fun_mul h2 using 1; ring
      exact hd.hasDerivWithinAt
    · rw [interior_Ici] at hx
      have hmul : 1 < |β| * x := (div_lt_iff₀' (abs_pos.mpr hβ.ne)).mp hx
      rw [abs_of_neg hβ] at hmul; exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
  have hu_mono : StrictMonoOn (fun N : ℝ ↦ 1 + Real.logb 2 N) (Set.Ici (1 : ℝ)) :=
    fun _ ha _ _ hab ↦
      add_lt_add_right (Real.logb_lt_logb one_lt_two (lt_of_lt_of_le zero_lt_one ha) hab) 1
  have hu_mem : ∀ N ∈ Set.Ici (1 : ℝ), 1 + Real.logb 2 N ∈ Set.Ici (1 / |β|) := fun N hN ↦
    Set.mem_Ici.mpr (by
      linarith [Real.logb_nonneg one_lt_two (Set.mem_Ici.mp hN),
        (div_lt_one (abs_pos.mpr hβ.ne)).mpr habs])
  exact hg_anti.comp_strictMonoOn hu_mono hu_mem

/-- When `1 < |β|`, `continuousRepeatedWeight β` on `[1, ∞)` attains its strict max at `N = 1`. -/
theorem strict_max_continuousRepeatedWeight_at_one_of_one_lt_abs {β N : ℝ} (hβ : β < 0)
    (habs : 1 < |β|) (hN : 1 < N) :
    continuousRepeatedWeight β N < continuousRepeatedWeight β 1 :=
  strictAntiOn_continuousRepeatedWeight_Ici_one hβ habs le_rfl hN.le hN

/-! ### Section 3: Inverse St. Petersburg Paradox (Martingale Roulette) -/

/-- Accumulated loss `x_n = - ∑_{k=0}^{n-1} 2 ^ k * x₀` after `n` losing spins under the doubling
martingale strategy with initial stake `x₀`. -/
noncomputable def martingaleLoss (x₀ : ℝ) (n : ℕ) : ℝ :=
  - ∑ k ∈ Finset.range n, (2 : ℝ) ^ k * x₀

lemma martingaleLoss_def (x₀ : ℝ) (n : ℕ) :
    martingaleLoss x₀ n = - ∑ k ∈ Finset.range n, (2 : ℝ) ^ k * x₀ := by rfl

/-- Closed-form expression `x_n = -((2 ^ n - 1) * x₀)` for the accumulated martingale loss. -/
theorem martingaleLoss_eq (x₀ : ℝ) (n : ℕ) :
    martingaleLoss x₀ n = -(((2 : ℝ) ^ n - 1) * x₀) := by
  have hsum : ∑ k ∈ Finset.range n, (2 : ℝ) ^ k = (2 : ℝ) ^ n - 1 := by
    induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [martingaleLoss_def, ← Finset.sum_mul, hsum]

/-- Stage-`n` martingale expected value under win probability `p` and initial stake `x₀`. -/
noncomputable def martingaleExpectedValue (p x₀ : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, p * (1 - p) ^ k * x₀) + (1 - p) ^ n * martingaleLoss x₀ n

lemma martingaleExpectedValue_def (p x₀ : ℝ) (n : ℕ) :
    martingaleExpectedValue p x₀ n =
      (∑ k ∈ Finset.range n, p * (1 - p) ^ k * x₀) + (1 - p) ^ n * martingaleLoss x₀ n := by rfl

/-- Finite geometric identity `∑_{k=0}^{n-1} p * (1 - p) ^ k = 1 - (1 - p) ^ n`. -/
theorem sum_range_mul_one_sub_pow (p : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, p * (1 - p) ^ k = 1 - (1 - p) ^ n := by
  induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- Closed form `U_n = (1 - 2 ^ n * (1 - p) ^ n) * x₀` for the martingale expected value. -/
theorem martingaleExpectedValue_eq (p x₀ : ℝ) (n : ℕ) :
    martingaleExpectedValue p x₀ n = (1 - (2 : ℝ) ^ n * (1 - p) ^ n) * x₀ := by
  rw [martingaleExpectedValue_def, ← Finset.sum_mul, sum_range_mul_one_sub_pow, martingaleLoss_eq]
  ring

/-- American roulette win probability `p = 18 / 38` for even-money bets. -/
noncomputable def rouletteWinProb : ℝ := 18 / 38

lemma rouletteWinProb_def : rouletteWinProb = 18 / 38 := by rfl
lemma rouletteWinProb_pos : 0 < rouletteWinProb := by norm_num [rouletteWinProb]
lemma rouletteWinProb_lt_half : rouletteWinProb < 1 / 2 := by norm_num [rouletteWinProb]
lemma rouletteWinProb_lt_one : rouletteWinProb < 1 := by norm_num [rouletteWinProb]

/-- Closed form `U_n = (1 - (20 / 19) ^ n) * x₀` for American roulette with `p = 18 / 38`. -/
theorem rouletteExpectedValue_eq (x₀ : ℝ) (n : ℕ) :
    martingaleExpectedValue rouletteWinProb x₀ n = (1 - (20 / 19 : ℝ) ^ n) * x₀ := by
  rw [martingaleExpectedValue_eq, ← mul_pow,
    show (2 : ℝ) * (1 - rouletteWinProb) = 20 / 19 by norm_num [rouletteWinProb]]

/-- Negativity of `martingaleExpectedValue p x₀ n` for `p < 1 / 2`, `x₀ > 0`, and `n ≥ 1`. -/
theorem martingaleExpectedValue_neg {p x₀ : ℝ} (hp : p < 1 / 2) (hx₀ : 0 < x₀)
    {n : ℕ} (hn : 1 ≤ n) : martingaleExpectedValue p x₀ n < 0 := by
  rw [martingaleExpectedValue_eq, ← mul_pow]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr (one_lt_pow₀ (by linarith) (by omega))) hx₀

/-- Strict monotonic decrease of `n ↦ martingaleExpectedValue p x₀ n` for `p < 1 / 2` and
`x₀ > 0`. -/
theorem strictAnti_martingaleExpectedValue {p x₀ : ℝ} (hp : p < 1 / 2) (hx₀ : 0 < x₀) :
    StrictAnti (martingaleExpectedValue p x₀) := fun _ _ hmn ↦ by
  rw [martingaleExpectedValue_eq, martingaleExpectedValue_eq, ← mul_pow, ← mul_pow]
  exact mul_lt_mul_of_pos_right
    (by linarith [pow_lt_pow_right₀ (by linarith : 1 < 2 * (1 - p)) hmn]) hx₀

/-- Divergence of `martingaleExpectedValue p x₀ n` to `-∞` as `n → ∞` whenever `p < 1 / 2` and
`x₀ > 0`. -/
theorem tendsto_martingaleExpectedValue_atBot {p x₀ : ℝ} (hp : p < 1 / 2) (hx₀ : 0 < x₀) :
    Tendsto (martingaleExpectedValue p x₀) atTop atBot := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 2 * (1 - p))
  have hneg : Tendsto (fun n : ℕ ↦ (1 : ℝ) + -((2 * (1 - p)) ^ n)) atTop atBot :=
    (tendsto_const_nhds (x := (1 : ℝ))).add_atBot (tendsto_neg_atTop_atBot.comp hpow)
  refine (hneg.atBot_mul_const hx₀).congr fun n ↦ ?_
  rw [martingaleExpectedValue_eq, ← mul_pow]; ring

theorem rouletteExpectedValue_neg {x₀ : ℝ} (hx₀ : 0 < x₀) {n : ℕ} (hn : 1 ≤ n) :
    martingaleExpectedValue rouletteWinProb x₀ n < 0 :=
  martingaleExpectedValue_neg rouletteWinProb_lt_half hx₀ hn
theorem strictAnti_rouletteExpectedValue {x₀ : ℝ} (hx₀ : 0 < x₀) :
    StrictAnti (martingaleExpectedValue rouletteWinProb x₀) :=
  strictAnti_martingaleExpectedValue rouletteWinProb_lt_half hx₀
theorem tendsto_rouletteExpectedValue_atBot {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (martingaleExpectedValue rouletteWinProb x₀) atTop atBot :=
  tendsto_martingaleExpectedValue_atBot rouletteWinProb_lt_half hx₀

/-- Stage-`n` martingale expected utility `Ũ_n` under utility function `u`. -/
noncomputable def martingaleExpectedUtility (u : ℝ → ℝ) (p x₀ : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, p * (1 - p) ^ k * u x₀) + (1 - p) ^ n * u (martingaleLoss x₀ n)

lemma martingaleExpectedUtility_def (u : ℝ → ℝ) (p x₀ : ℝ) (n : ℕ) :
    martingaleExpectedUtility u p x₀ n =
      (∑ k ∈ Finset.range n, p * (1 - p) ^ k * u x₀) + (1 - p) ^ n * u (martingaleLoss x₀ n) := by
  rfl

lemma martingaleExpectedUtility_eq (u : ℝ → ℝ) (p x₀ : ℝ) (n : ℕ) :
    martingaleExpectedUtility u p x₀ n =
      (1 - (1 - p) ^ n) * u x₀ + (1 - p) ^ n * u (martingaleLoss x₀ n) := by
  rw [martingaleExpectedUtility_def, ← Finset.sum_mul, sum_range_mul_one_sub_pow]

/-- Convergence of expected martingale utility to `u x₀` for any bounded utility `u` when
`0 < p < 1`. -/
theorem tendsto_martingaleExpectedUtility_of_bounded {u : ℝ → ℝ} {p x₀ C : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hu : ∀ y, |u y| ≤ C) :
    Tendsto (martingaleExpectedUtility u p x₀) atTop (𝓝 (u x₀)) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - p) (by linarith)
  have hupper : Tendsto (fun n : ℕ ↦ C * (1 - p) ^ n) atTop (𝓝 0) := by
    simpa using hpow.const_mul C
  have htail : Tendsto (fun n : ℕ ↦ (1 - p) ^ n * u (martingaleLoss x₀ n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hupper.neg) hupper
      (fun n ↦ by
        linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hu (martingaleLoss x₀ n))).1
          (pow_nonneg (by linarith : 0 ≤ 1 - p) n)])
      (fun n ↦ by
        linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hu (martingaleLoss x₀ n))).2
          (pow_nonneg (by linarith : 0 ≤ 1 - p) n)])
  have hfirst : Tendsto (fun n : ℕ ↦ (1 - (1 - p) ^ n) * u x₀) atTop (𝓝 (u x₀)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).mul_const (u x₀)
  simpa [add_zero] using
    (hfirst.add htail).congr fun n ↦ (martingaleExpectedUtility_eq u p x₀ n).symm

/-- Aloysius utility witness using `u = Real.arctan`: for `p = 18 / 38`, expected utility
converges to `arctan x₀`. -/
theorem tendsto_martingaleExpectedUtility_arctan (x₀ : ℝ) :
    Tendsto (martingaleExpectedUtility Real.arctan rouletteWinProb x₀)
      atTop (𝓝 (Real.arctan x₀)) :=
  tendsto_martingaleExpectedUtility_of_bounded rouletteWinProb_pos rouletteWinProb_lt_one
    (fun y ↦ (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y⟩).le)

/-- Strict Aloysius asymptotic inequality `lim_{n → ∞} Ũ_n > arctan 0` for `x₀ > 0`. -/
theorem martingaleExpectedUtility_arctan_limit_gt {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ L : ℝ, Tendsto (martingaleExpectedUtility Real.arctan rouletteWinProb x₀) atTop (𝓝 L) ∧
      Real.arctan 0 < L :=
  ⟨Real.arctan x₀, tendsto_martingaleExpectedUtility_arctan x₀, Real.arctan_strictMono hx₀⟩

/-- Neutral-belief (`β = 0`) binary choice probabilities using inverse absolute values `|uᵢ|⁻¹`. -/
noncomputable def binaryInverseAbsProb (u₁ u₂ : ℝ) : ℝ × ℝ :=
  (|u₁|⁻¹ / (|u₁|⁻¹ + |u₂|⁻¹), |u₂|⁻¹ / (|u₁|⁻¹ + |u₂|⁻¹))

lemma binaryInverseAbsProb_def (u₁ u₂ : ℝ) :
    binaryInverseAbsProb u₁ u₂ = (|u₁|⁻¹ / (|u₁|⁻¹ + |u₂|⁻¹), |u₂|⁻¹ / (|u₁|⁻¹ + |u₂|⁻¹)) := by rfl

theorem binaryInverseAbsProb_fst {u₁ u₂ : ℝ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    (binaryInverseAbsProb u₁ u₂).1 = |u₂| / (|u₁| + |u₂|) := by
  have ha₁ := abs_pos.mpr hu₁; have ha₂ := abs_pos.mpr hu₂
  rw [binaryInverseAbsProb_def]; field_simp; ring
theorem binaryInverseAbsProb_snd {u₁ u₂ : ℝ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    (binaryInverseAbsProb u₁ u₂).2 = |u₁| / (|u₁| + |u₂|) := by
  have ha₁ := abs_pos.mpr hu₁; have ha₂ := abs_pos.mpr hu₂
  rw [binaryInverseAbsProb_def]; field_simp; ring
theorem binaryInverseAbsProb_add {u₁ u₂ : ℝ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    (binaryInverseAbsProb u₁ u₂).1 + (binaryInverseAbsProb u₁ u₂).2 = 1 := by
  rw [binaryInverseAbsProb_fst hu₁ hu₂, binaryInverseAbsProb_snd hu₁ hu₂]
  have hsum : 0 < |u₁| + |u₂| := add_pos (abs_pos.mpr hu₁) (abs_pos.mpr hu₂); field_simp; ring
theorem binaryInverseAbsProb_pos {u₁ u₂ : ℝ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    0 < (binaryInverseAbsProb u₁ u₂).1 ∧ 0 < (binaryInverseAbsProb u₁ u₂).2 := by
  rw [binaryInverseAbsProb_fst hu₁ hu₂, binaryInverseAbsProb_snd hu₁ hu₂]
  have hsum : 0 < |u₁| + |u₂| := add_pos (abs_pos.mpr hu₁) (abs_pos.mpr hu₂)
  exact ⟨div_pos (abs_pos.mpr hu₂) hsum, div_pos (abs_pos.mpr hu₁) hsum⟩

/-- Neutral-belief stopping probability at stage `n` in American martingale roulette. -/
noncomputable def rouletteStopProb (x₀ : ℝ) (n : ℕ) : ℝ :=
  (binaryInverseAbsProb (martingaleExpectedValue rouletteWinProb x₀ n)
    (martingaleExpectedValue rouletteWinProb x₀ (n + 1))).1

/-- Neutral-belief continuation probability at stage `n` in American martingale roulette. -/
noncomputable def rouletteContinueProb (x₀ : ℝ) (n : ℕ) : ℝ :=
  (binaryInverseAbsProb (martingaleExpectedValue rouletteWinProb x₀ n)
    (martingaleExpectedValue rouletteWinProb x₀ (n + 1))).2

lemma rouletteStopProb_add_rouletteContinueProb {x₀ : ℝ} (hx₀ : 0 < x₀) {n : ℕ} (hn : 1 ≤ n) :
    rouletteStopProb x₀ n + rouletteContinueProb x₀ n = 1 :=
  binaryInverseAbsProb_add (rouletteExpectedValue_neg hx₀ hn).ne
    (rouletteExpectedValue_neg hx₀ (Nat.le_succ_of_le hn)).ne

/-- Binary `PMF Bool` at stage `n : ℕ+` (`true` = stop at `L_n`, `false` = continue). -/
noncomputable def rouletteStepPMF (x₀ : ℝ) (hx₀ : 0 < x₀) (n : ℕ+) : PMF Bool :=
  ⟨fun b ↦ ENNReal.ofReal (if b then rouletteStopProb x₀ n else rouletteContinueProb x₀ n), by
    have hu₁ := (rouletteExpectedValue_neg hx₀ n.pos).ne
    have hu₂ := (rouletteExpectedValue_neg hx₀ (Nat.le_succ_of_le n.pos)).ne
    have hpos := binaryInverseAbsProb_pos hu₁ hu₂
    have hsum : ∑ b : Bool,
        ENNReal.ofReal (if b then rouletteStopProb x₀ n else rouletteContinueProb x₀ n) = 1 := by
      rw [Fintype.sum_bool]
      simp [rouletteStopProb, rouletteContinueProb, ← ENNReal.ofReal_add hpos.1.le hpos.2.le,
        binaryInverseAbsProb_add hu₁ hu₂]
    exact hsum ▸ hasSum_fintype _⟩

@[simp, grind =]
lemma rouletteStepPMF_apply (x₀ : ℝ) (hx₀ : 0 < x₀) (n : ℕ+) (b : Bool) :
    rouletteStepPMF x₀ hx₀ n b =
      ENNReal.ofReal (if b then rouletteStopProb x₀ n else rouletteContinueProb x₀ n) := by rfl

private lemma abs_rouletteExpectedValue {x₀ : ℝ} (hx₀ : 0 < x₀) {n : ℕ} (hn : 1 ≤ n) :
    |martingaleExpectedValue rouletteWinProb x₀ n| = ((20 / 19 : ℝ) ^ n - 1) * x₀ := by
  rw [abs_of_neg (rouletteExpectedValue_neg hx₀ hn), rouletteExpectedValue_eq]; ring

private lemma roulette_den_ne_zero (n : ℕ) (hn : 1 ≤ n) :
    ((20 / 19 : ℝ) ^ n - 1) + ((20 / 19 : ℝ) ^ (n + 1) - 1) ≠ 0 := by
  linarith [one_lt_pow₀ (by norm_num : (1 : ℝ) < 20 / 19) (by omega : n ≠ 0),
    one_lt_pow₀ (by norm_num : (1 : ℝ) < 20 / 19) (by omega : n + 1 ≠ 0)]

/-- Scale-free closed form for `rouletteStopProb x₀ n` for `x₀ > 0` and `n ≥ 1`. -/
theorem rouletteStopProb_eq {x₀ : ℝ} (hx₀ : 0 < x₀) {n : ℕ} (hn : 1 ≤ n) :
    rouletteStopProb x₀ n = ((20 / 19 : ℝ) ^ (n + 1) - 1) /
      (((20 / 19 : ℝ) ^ n - 1) + ((20 / 19 : ℝ) ^ (n + 1) - 1)) := by
  rw [rouletteStopProb, binaryInverseAbsProb_fst (rouletteExpectedValue_neg hx₀ hn).ne
    (rouletteExpectedValue_neg hx₀ (Nat.le_succ_of_le hn)).ne,
    abs_rouletteExpectedValue hx₀ hn, abs_rouletteExpectedValue hx₀ (Nat.le_succ_of_le hn)]
  have hx0_ne := hx₀.ne'; have hden := roulette_den_ne_zero n hn; field_simp

/-- Scale-free closed form for `rouletteContinueProb x₀ n` for `x₀ > 0` and `n ≥ 1`. -/
theorem rouletteContinueProb_eq {x₀ : ℝ} (hx₀ : 0 < x₀) {n : ℕ} (hn : 1 ≤ n) :
    rouletteContinueProb x₀ n = ((20 / 19 : ℝ) ^ n - 1) /
      (((20 / 19 : ℝ) ^ n - 1) + ((20 / 19 : ℝ) ^ (n + 1) - 1)) := by
  rw [rouletteContinueProb, binaryInverseAbsProb_snd (rouletteExpectedValue_neg hx₀ hn).ne
    (rouletteExpectedValue_neg hx₀ (Nat.le_succ_of_le hn)).ne,
    abs_rouletteExpectedValue hx₀ hn, abs_rouletteExpectedValue hx₀ (Nat.le_succ_of_le hn)]
  have hx0_ne := hx₀.ne'; have hden := roulette_den_ne_zero n hn; field_simp

theorem rouletteStopProb_one {x₀ : ℝ} (hx₀ : 0 < x₀) : rouletteStopProb x₀ 1 = 39 / 58 := by
  rw [rouletteStopProb_eq hx₀ le_rfl]; norm_num
theorem rouletteContinueProb_one {x₀ : ℝ} (hx₀ : 0 < x₀) : rouletteContinueProb x₀ 1 = 19 / 58 := by
  rw [rouletteContinueProb_eq hx₀ le_rfl]; norm_num
theorem rouletteStopProb_two {x₀ : ℝ} (hx₀ : 0 < x₀) : rouletteStopProb x₀ 2 = 1141 / 1882 := by
  rw [rouletteStopProb_eq hx₀ (by decide)]; norm_num
theorem rouletteContinueProb_two {x₀ : ℝ} (hx₀ : 0 < x₀) :
    rouletteContinueProb x₀ 2 = 741 / 1882 := by
  rw [rouletteContinueProb_eq hx₀ (by decide)]; norm_num

/-- Exact rational values and bounds at stage 3 for American martingale roulette:
`U_3 = -(1141 / 6859) * x₀` (so `-(0.167) * x₀ < U_3 < -(0.166) * x₀`, correcting `-1.166 * x₀`
and establishing `U_3 ≠ -(1.166) * x₀` for `x₀ > 0`), `p₁(L_1) = 39 / 58 ∈ (0.672, 0.673)`,
`p₂(L_2) = 19 / 58 ∈ (0.327, 0.328)`, `p₁(L_3) = 29679 / 51358 ∈ (0.5778, 0.5779)`, and
`p₂(L_4) = 21679 / 51358 ∈ (0.4221, 0.4222)`. -/
theorem roulette_stage_three_exact_values {x₀ : ℝ} (hx₀ : 0 < x₀) :
    martingaleExpectedValue rouletteWinProb x₀ 3 = -(1141 / 6859 : ℝ) * x₀ ∧
      martingaleExpectedValue rouletteWinProb x₀ 3 ≠ -(1.166 : ℝ) * x₀ ∧
      rouletteStopProb x₀ 3 = 29679 / 51358 ∧
      rouletteContinueProb x₀ 3 = 21679 / 51358 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rouletteExpectedValue_eq]; norm_num
  · rw [rouletteExpectedValue_eq]; intro h
    have h1 : (1 - (20 / 19 : ℝ) ^ 3) = -(1.166 : ℝ) := mul_right_cancel₀ hx₀.ne' h
    norm_num at h1
  · rw [rouletteStopProb_eq hx₀ (by decide)]; norm_num
  · rw [rouletteContinueProb_eq hx₀ (by decide)]; norm_num

/-- Decimal enclosures verifying that `39 / 58 > 0.672 > 0.671` and
`29679 / 51358 < 0.578 < 0.579`. -/
theorem roulette_numerical_bounds {x₀ : ℝ} (hx₀ : 0 < x₀) :
    (0.672 : ℝ) < rouletteStopProb x₀ 1 ∧
      rouletteStopProb x₀ 1 < (0.673 : ℝ) ∧
      (0.5778 : ℝ) < rouletteStopProb x₀ 3 ∧
      rouletteStopProb x₀ 3 < (0.5779 : ℝ) := by
  rw [rouletteStopProb_one hx₀, (roulette_stage_three_exact_values hx₀).2.2.1]
  norm_num

/-- Asymptotic stopping probability `lim_{n → ∞} p₁(L_n) = 20 / 39`. -/
theorem tendsto_rouletteStopProb {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (rouletteStopProb x₀) atTop (𝓝 (20 / 39)) := by
  have hinv := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 19 / 20) (by norm_num)
  have hnum : Tendsto (fun n : ℕ ↦ (20 / 19 : ℝ) - (19 / 20 : ℝ) ^ n) atTop (𝓝 (20 / 19)) := by
    simpa using (tendsto_const_nhds (x := (20 / 19 : ℝ))).sub hinv
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (19 / 20 : ℝ) ^ n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hdiv : Tendsto (fun n : ℕ ↦ ((20 / 19 : ℝ) - (19 / 20 : ℝ) ^ n) /
      ((1 - (19 / 20 : ℝ) ^ n) + ((20 / 19 : ℝ) - (19 / 20 : ℝ) ^ n))) atTop (𝓝 (20 / 39)) := by
    convert hnum.div (h1.add hnum) (by norm_num) using 2; norm_num
  refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  rw [rouletteStopProb_eq hx₀ hn]
  have hr : (20 / 19 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [show (19 / 20 : ℝ) ^ n = ((20 / 19 : ℝ) ^ n)⁻¹ by rw [← inv_pow]; norm_num, pow_succ']
  field_simp

/-- Asymptotic continuation probability `lim_{n → ∞} p₂(L_{n+1}) = 19 / 39`. -/
theorem tendsto_rouletteContinueProb {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (rouletteContinueProb x₀) atTop (𝓝 (19 / 39)) := by
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_rouletteStopProb hx₀)
  rw [show (1 - 20 / 39 : ℝ) = 19 / 39 by norm_num] at hsub
  refine hsub.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  linarith [rouletteStopProb_add_rouletteContinueProb hx₀ hn]

end Papers.arxiv_2111_14635
