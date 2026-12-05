module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Leonardos, Georgios Piliouras,
   Kelly Spendlove, "Exploration-Exploitation in Multi-Agent Competition: Convergence with
   Bounded Rationality", arXiv:2106.12928 (v1), https://arxiv.org/abs/2106.12928. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2106_12928.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field

/-!
# Q-Learning Derivation, Exponential Discounting, Temperature Limits, and EWA Learning

Formalization of the discrete- and continuous-time Q-value discounting formulas, high- and
low-temperature exploration/exploitation limits of Boltzmann action selection, both derivations of
the continuous-time smooth Q-learning dynamics, and the reduction from Experience Weighted
Attraction (EWA) learning for Stefanos Leonardos, Georgios Piliouras, and Kelly Spendlove,
*Exploration-Exploitation in Multi-Agent Competition: Convergence with Bounded Rationality*
(`arXiv:2106.12928v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_12928.qValue_eq_temp_mul_log_gibbsWeight_add`,
  `Papers.arxiv_2106_12928.sub_dotProduct_eq_temp_mul_log_gibbsWeight`: centered log-probability
  inversion of Boltzmann--Gibbs choice distributions (`ProbabilityTheory.gibbsWeight`).
* `Papers.arxiv_2106_12928.tendsto_gibbsWeight_atTop_uniform`,
  `Papers.arxiv_2106_12928.tendsto_gibbsWeight_zero_right_eq_one`,
  `Papers.arxiv_2106_12928.tendsto_gibbsWeight_zero_right_eq_zero`,
  `Papers.arxiv_2106_12928.tendsto_gibbsWeight_zero_right_pi_single`: uniform-exploration
  ($T \to \infty$) and best-response pure-exploitation ($T \to 0^+$) limits.
* `Papers.arxiv_2106_12928.qValueDiscrete`,
  `Papers.arxiv_2106_12928.qValueDiscrete_eq_geom_sum`,
  `Papers.arxiv_2106_12928.qValueDiscrete_zero_init`,
  `Papers.arxiv_2106_12928.qValueContinuous`,
  `Papers.arxiv_2106_12928.qValueContinuous_eq_discounted_integral`,
  `Papers.arxiv_2106_12928.hasDerivAt_qValueContinuous_formula`: discrete geometric discounting
  and continuous-time exponentially discounted integral representations of Q-values.
* `Papers.arxiv_2106_12928.hasDerivAt_gibbsWeight`,
  `Papers.arxiv_2106_12928.hasDerivAt_boltzmann_qlearning_unrescaled`,
  `Papers.arxiv_2106_12928.hasDerivAt_boltzmann_qlearning_rescaled`,
  `Papers.arxiv_2106_12928.hasDerivAt_polymatrix_boltzmann_qlearning`,
  `Papers.arxiv_2106_12928.isQLearningTrajectory_of_boltzmann`: smooth Q-learning ODE derivation
  for single-agent and multi-agent polymatrix games.
* `Papers.arxiv_2106_12928.gibbsWeight_step_multiplicative`,
  `Papers.arxiv_2106_12928.gibbsWeight_qValue_rpow`,
  `Papers.arxiv_2106_12928.log_gibbsWeight_qValue_sub_log`,
  `Papers.arxiv_2106_12928.qlearning_deriv_of_log_rate_ansatz`,
  `Papers.arxiv_2106_12928.ewaExperienceStep`, `Papers.arxiv_2106_12928.ewaAttractionStep`,
  `Papers.arxiv_2106_12928.ewaAttractionStep_zero_rho_one`,
  `Papers.arxiv_2106_12928.ewaAttractionStep_smul_eq_qlearning_step`: multiplicative Boltzmann
  recursion, power-weighted Boltzmann update, log-rate simplex normalization, and EWA reduction.

## Source correspondence

* `polymatrix.tex` (`arXiv:2106.12928v1`):
  * Section 3 (`\eqref{eq:update_q}`, `\eqref{eq:update_x}`, `polymatrix.tex:39`,
    `\eqref{eq:kdynamics}`, `polymatrix.tex:30-47`): `qValueDiscrete`,
    `gibbsWeight_step_multiplicative`, `hasDerivAt_polymatrix_boltzmann_qlearning`,
    `isQLearningTrajectory_of_boltzmann`.
  * Section 3, Proposition 3.1 (`\label{lem:qcontinuous}`, `polymatrix.tex:49-56`) and Remark 1
    (`\label{rem:rates}`, `polymatrix.tex:58-61`): `qValueContinuous_eq_discounted_integral`,
    `hasDerivAt_qValueContinuous_formula`, `tendsto_gibbsWeight_atTop_uniform`,
    `tendsto_gibbsWeight_zero_right_eq_one`, `tendsto_gibbsWeight_zero_right_eq_zero`.
* `appendix_v2.tex` (`arXiv:2106.12928v1`):
  * Appendix A, Proposition 3.1 proof (`\eqref{eq:appendix:qupdates}`, `appendix_v2.tex:5-35`):
    `qValueDiscrete_eq_geom_sum`, `qValueDiscrete_zero_init`, `qValueContinuous_eq_conv_integral`,
    `qValueContinuous_eq_initial_add_discounted_integral`,
    `qValueContinuous_eq_discounted_integral`.
  * Appendix A.1, Proposition A.1 (`\label{prop:main}`, `\eqref{eq:boltzmann}`, `\eqref{eq:qlear}`,
    `\eqref{eq:star}`, `appendix_v2.tex:40-77`): `qValue_eq_temp_mul_log_gibbsWeight_add`,
    `sub_dotProduct_eq_temp_mul_log_gibbsWeight`, `hasDerivAt_gibbsWeight`,
    `hasDerivAt_boltzmann_qlearning_intermediate`, `hasDerivAt_boltzmann_qlearning_unrescaled`,
    `hasDerivAt_boltzmann_qlearning_rescaled`.
  * Appendix A.1, Alternative Derivation (`\eqref{eq:astast}`, `appendix_v2.tex:79-111`) and EWA
    Learning (`appendix_v2.tex:113-123`): `gibbsWeight_qValue_rpow`,
    `log_gibbsWeight_qValue_sub_log`, `qlearning_deriv_of_log_rate_ansatz`, `ewaExperienceStep`,
    `ewaAttractionStep`, `ewaAttractionStep_zero_rho_one`,
    `ewaAttractionStep_zero_rho_one_delta_one`, `ewaAttractionStep_smul_eq_qlearning_step`.

## Formalization Notes

Minor typographic slips in display equations of Section 3 and Appendix A (e.g., an omitted weight
$x_{kj}$ in `polymatrix.tex:42`, corrected in `appendix_v2.tex:57`, and the unrescaled prefactor
$\alpha / T$ reconciled via $\tau \mapsto (T / \alpha)\tau$ in `appendix_v2.tex:74-76`) are handled
explicitly; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_12928

open Filter GameTheory MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

/-! ### 1. Boltzmann log-inversion (`appendix_v2.tex:64-72`) -/

section BoltzmannInversion

variable {A : Type*} [Fintype A]

private lemma gibbsWeight_add_const (T : ℝ) (Q : A → ℝ) (c : ℝ) :
    gibbsWeight T (fun j ↦ Q j + c) = gibbsWeight T Q := by
  ext i
  simp only [gibbsWeight_def, add_div, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos (c / T)).ne'

private lemma log_gibbsWeight [Nonempty A] (T : ℝ) (Q : A → ℝ) (i : A) :
    Real.log (gibbsWeight T Q i) = Q i / T - Real.log (∑ j : A, Real.exp (Q j / T)) := by
  have hZ : 0 < ∑ j : A, Real.exp (Q j / T) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [gibbsWeight_def, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]

/-- Recovering `Q i` from `Real.log (gibbsWeight T Q i)` and the log-partition constant when
`T ≠ 0`. -/
theorem qValue_eq_temp_mul_log_gibbsWeight_add [Nonempty A] {T : ℝ} (hT : T ≠ 0)
    (Q : A → ℝ) (i : A) :
    Q i = T * (Real.log (gibbsWeight T Q i) + Real.log (∑ j : A, Real.exp (Q j / T))) := by
  rw [log_gibbsWeight, sub_add_cancel, mul_div_cancel₀ (Q i) hT]

/-- Centered Q-value identity: subtracting the Boltzmann-expected Q-value cancels the partition
constant and yields $T (\ln x_i - \sum_j x_j \ln x_j)$ when $T \ne 0$. -/
theorem sub_dotProduct_eq_temp_mul_log_gibbsWeight [Nonempty A] {T : ℝ} (hT : T ≠ 0)
    (Q : A → ℝ) (i : A) :
    Q i - (gibbsWeight T Q ⬝ᵥ Q) =
      T * (Real.log (gibbsWeight T Q i) -
        ∑ j : A, gibbsWeight T Q j * Real.log (gibbsWeight T Q j)) := by
  let x := gibbsWeight T Q
  let C := Real.log (∑ j : A, Real.exp (Q j / T))
  have hsum : ∑ j : A, x j = 1 := sum_gibbsWeight T Q
  have hQi : Q i = T * (Real.log (x i) + C) := qValue_eq_temp_mul_log_gibbsWeight_add hT Q i
  have hdot : x ⬝ᵥ Q = T * ∑ j : A, x j * Real.log (x j) + T * C := by
    have hq : x ⬝ᵥ Q = ∑ j : A, x j * (T * (Real.log (x j) + C)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← qValue_eq_temp_mul_log_gibbsWeight_add hT Q j]
    rw [hq]
    simp_rw [mul_add, mul_left_comm _ T, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hsum, one_mul]
  rw [hQi, hdot]; ring

end BoltzmannInversion

/-! ### 2. Asymptotic exploration and exploitation temperature limits (`polymatrix.tex:58-61`) -/

section TemperatureLimits

variable {A : Type*} [Fintype A]

private theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ι → ℝ}
    {l : Filter ℝ} (hf : ∀ j ∈ s, Tendsto (f j) l (𝓝 (g j))) :
    Tendsto (fun T ↦ ∑ j ∈ s, f j T) l (𝓝 (∑ j ∈ s, g j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr fun _ ↦ rfl

/-- High-temperature pure-exploration limit: as $T \to +\infty$, `gibbsWeight T Q i` converges to
the uniform probability `|A|⁻¹`. -/
theorem tendsto_gibbsWeight_atTop_uniform [Nonempty A] (Q : A → ℝ) (i : A) :
    Tendsto (fun T : ℝ ↦ gibbsWeight T Q i) atTop (𝓝 (Fintype.card A : ℝ)⁻¹) := by
  have hexp : ∀ j : A, Tendsto (fun T : ℝ ↦ Real.exp (Q j / T)) atTop (𝓝 1) := fun j ↦ by
    have h0 := (Real.continuous_exp.tendsto 0).comp
      ((tendsto_const_nhds (x := Q j)).div_atTop tendsto_id)
    rw [Real.exp_zero] at h0
    exact h0.congr fun _ ↦ rfl
  have hsum : Tendsto (fun T : ℝ ↦ ∑ j : A, Real.exp (Q j / T)) atTop
      (𝓝 (Fintype.card A : ℝ)) := by
    simpa using tendsto_sum_finset Finset.univ fun j _ ↦ hexp j
  have hdiv := (hexp i).div hsum (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [one_div] at hdiv
  exact hdiv.congr fun _ ↦ by simp [gibbsWeight_def]

private theorem tendsto_exp_sub_div_zero_right_of_lt {a b : ℝ} (hab : a < b) :
    Tendsto (fun T : ℝ ↦ Real.exp ((a - b) / T)) (𝓝[>] 0) (𝓝 0) := by
  have htop : Tendsto (fun T : ℝ ↦ (b - a) * T⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop (sub_pos.mpr hab) tendsto_inv_nhdsGT_zero
  have hbot : Tendsto (fun T : ℝ ↦ (a - b) / T) (𝓝[>] 0) atBot :=
    (tendsto_neg_atTop_atBot.comp htop).congr fun T ↦ by simp [div_eq_mul_inv]; ring
  exact (Real.tendsto_exp_atBot.comp hbot).congr fun _ ↦ rfl

private theorem tendsto_shifted_partition_zero_right (Q : A → ℝ) {istar : A}
    (hmax : ∀ j : A, j ≠ istar → Q j < Q istar) :
    Tendsto (fun T : ℝ ↦ ∑ j : A, Real.exp ((Q j - Q istar) / T)) (𝓝[>] 0) (𝓝 1) := by
  classical
  have herase : Tendsto
      (fun T : ℝ ↦ ∑ j ∈ Finset.univ.erase istar, Real.exp ((Q j - Q istar) / T))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_sum_finset (Finset.univ.erase istar) fun j hj ↦
      tendsto_exp_sub_div_zero_right_of_lt (hmax j (Finset.ne_of_mem_erase hj))
  have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add herase
  rw [add_zero] at hadd
  exact hadd.congr fun T ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ istar), sub_self, zero_div, Real.exp_zero]

/-- Zero-temperature pure-exploitation limit on the strict maximizer: if `istar` strictly maximizes
`Q`, then `gibbsWeight T Q istar → 1` as $T \to 0^+$. -/
theorem tendsto_gibbsWeight_zero_right_eq_one (Q : A → ℝ) {istar : A}
    (hmax : ∀ j : A, j ≠ istar → Q j < Q istar) :
    Tendsto (fun T : ℝ ↦ gibbsWeight T Q istar) (𝓝[>] 0) (𝓝 1) := by
  have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div
    (tendsto_shifted_partition_zero_right Q hmax) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr fun T ↦ ?_
  simpa [gibbsWeight_def, sub_eq_add_neg] using
    congr_fun (gibbsWeight_add_const T Q (-Q istar)) istar

/-- Zero-temperature pure-exploitation limit off the strict maximizer: if `istar` strictly
maximizes `Q`, then `gibbsWeight T Q j → 0` as $T \to 0^+$ for every `j ≠ istar`. -/
theorem tendsto_gibbsWeight_zero_right_eq_zero (Q : A → ℝ) {istar j : A}
    (hmax : ∀ k : A, k ≠ istar → Q k < Q istar) (hne : j ≠ istar) :
    Tendsto (fun T : ℝ ↦ gibbsWeight T Q j) (𝓝[>] 0) (𝓝 0) := by
  have hdiv := (tendsto_exp_sub_div_zero_right_of_lt (hmax j hne)).div
    (tendsto_shifted_partition_zero_right Q hmax) one_ne_zero
  rw [zero_div] at hdiv
  refine hdiv.congr fun T ↦ ?_
  simpa [gibbsWeight_def, sub_eq_add_neg] using
    congr_fun (gibbsWeight_add_const T Q (-Q istar)) j

/-- Vector form of the zero-temperature best-response limit: if `istar` strictly maximizes `Q`,
then `gibbsWeight T Q` converges to `Pi.single istar 1` as $T \to 0^+$. -/
theorem tendsto_gibbsWeight_zero_right_pi_single [DecidableEq A] (Q : A → ℝ) {istar : A}
    (hmax : ∀ j : A, j ≠ istar → Q j < Q istar) :
    Tendsto (fun T : ℝ ↦ gibbsWeight T Q) (𝓝[>] 0) (𝓝 (Pi.single istar 1)) := by
  rw [tendsto_pi_nhds]; intro j
  by_cases hj : j = istar
  · subst hj; simpa [Pi.single_eq_same] using tendsto_gibbsWeight_zero_right_eq_one Q hmax
  · simpa [Pi.single_eq_of_ne hj] using tendsto_gibbsWeight_zero_right_eq_zero Q hmax hj

end TemperatureLimits

/-! ### 3. Discrete Q-value recursion and continuous-time discounting (`appendix_v2.tex:5-35`) -/

section QValueDiscounting

variable {A : Type*}

/-- Discrete-time Q-learning value recursion $Q_i(n + 1) = Q_i(n) + \alpha (r_i(n) - Q_i(n))$
initialized at $Q(0) = Q_0$. -/
def qValueDiscrete (α : ℝ) (Q₀ : A → ℝ) (r : ℕ → A → ℝ) : ℕ → A → ℝ
  | 0 => Q₀
  | n + 1 => fun i ↦ qValueDiscrete α Q₀ r n i + α * (r n i - qValueDiscrete α Q₀ r n i)

@[simp, grind =]
theorem qValueDiscrete_zero (α : ℝ) (Q₀ : A → ℝ) (r : ℕ → A → ℝ) :
    qValueDiscrete α Q₀ r 0 = Q₀ := by rfl

@[simp, grind =]
theorem qValueDiscrete_succ (α : ℝ) (Q₀ : A → ℝ) (r : ℕ → A → ℝ) (n : ℕ) (i : A) :
    qValueDiscrete α Q₀ r (n + 1) i =
      qValueDiscrete α Q₀ r n i + α * (r n i - qValueDiscrete α Q₀ r n i) := by rfl

/-- Convex-combination form $Q_i(n + 1) = \alpha r_i(n) + (1 - \alpha) Q_i(n)$ of the discrete
Q-value recursion. -/
theorem qValueDiscrete_succ_convex (α : ℝ) (Q₀ : A → ℝ) (r : ℕ → A → ℝ) (n : ℕ) (i : A) :
    qValueDiscrete α Q₀ r (n + 1) i = α * r n i + (1 - α) * qValueDiscrete α Q₀ r n i := by
  rw [qValueDiscrete_succ]; ring

/-- Closed-form geometric discounting expansion of the discrete Q-learning recursion at step
`n + 1`. -/
theorem qValueDiscrete_eq_geom_sum (α : ℝ) (Q₀ : A → ℝ) (r : ℕ → A → ℝ) (n : ℕ) (i : A) :
    qValueDiscrete α Q₀ r (n + 1) i =
      (1 - α) ^ (n + 1) * Q₀ i +
        ∑ k ∈ Finset.range (n + 1), α * (1 - α) ^ k * r (n - k) i := by
  induction n with
  | zero => simp [qValueDiscrete_succ]; ring
  | succ n ih =>
    rw [qValueDiscrete_succ_convex, ih, Finset.sum_range_succ' _ (n + 1)]
    have hmul : (1 - α) * ∑ k ∈ Finset.range (n + 1), α * (1 - α) ^ k * r (n - k) i =
        ∑ k ∈ Finset.range (n + 1), α * (1 - α) ^ (k + 1) * r (n + 1 - (k + 1)) i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.succ_sub_succ_eq_sub]; ring
    rw [mul_add, hmul]; simp only [pow_zero, mul_one, Nat.sub_zero]; ring

/-- With zero initial Q-values $Q(0) = 0$, the discrete Q-value at step `n + 1` is the pure
geometrically discounted sum of past rewards. -/
theorem qValueDiscrete_zero_init (α : ℝ) (r : ℕ → A → ℝ) (n : ℕ) (i : A) :
    qValueDiscrete α 0 r (n + 1) i =
      ∑ k ∈ Finset.range (n + 1), α * (1 - α) ^ k * r (n - k) i := by
  rw [qValueDiscrete_eq_geom_sum]; simp

/-- Continuous-time exponentially discounted Q-value integral
$Q_i(t) = \alpha e^{-\alpha t} \int_0^t e^{\alpha s} r_i(s)\,ds$. -/
noncomputable def qValueContinuous (α : ℝ) (r : ℝ → A → ℝ) (t : ℝ) (i : A) : ℝ :=
  α * Real.exp (-α * t) * ∫ s in (0 : ℝ)..t, Real.exp (α * s) * r s i

/-- Definitional equality for `qValueContinuous`. -/
theorem qValueContinuous_def (α : ℝ) (r : ℝ → A → ℝ) :
    qValueContinuous α r =
      fun t i ↦ α * Real.exp (-α * t) * ∫ s in (0 : ℝ)..t, Real.exp (α * s) * r s i := by rfl

@[simp, grind =]
theorem qValueContinuous_apply (α : ℝ) (r : ℝ → A → ℝ) (t : ℝ) (i : A) :
    qValueContinuous α r t i =
      α * Real.exp (-α * t) * ∫ s in (0 : ℝ)..t, Real.exp (α * s) * r s i := by rfl

/-- Initial value `qValueContinuous α r 0 i = 0` at time `t = 0`. -/
theorem qValueContinuous_zero (α : ℝ) (r : ℝ → A → ℝ) (i : A) :
    qValueContinuous α r 0 i = 0 := by simp [qValueContinuous_apply]

/-- Change-of-variables identity equating $\alpha \int_0^t e^{-\alpha s} r_i(t - s)\,ds$ and
$\alpha e^{-\alpha t} \int_0^t e^{\alpha s} r_i(s)\,ds$. -/
theorem qValueContinuous_eq_conv_integral (α : ℝ) (r : ℝ → A → ℝ) (t : ℝ) (i : A) :
    α * (∫ s in (0 : ℝ)..t, Real.exp (-α * s) * r (t - s) i) =
      α * Real.exp (-α * t) * ∫ s in (0 : ℝ)..t, Real.exp (α * s) * r s i := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (α * u) * r u i
  have hrew : (fun s ↦ Real.exp (-α * s) * r (t - s) i) =
      fun s ↦ Real.exp (-α * t) * g (t - s) := by
    ext s; simp only [g, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left g t,
    sub_self, sub_zero, mul_assoc]

/-- Integrating-factor solution of $\dot{Q}_i(s) = \alpha (r_i(s) - Q_i(s))$ on $[0, t]$ for
general initial value $Q_i(0)$. -/
theorem qValueContinuous_eq_initial_add_discounted_integral (α : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {Q r : ℝ → A → ℝ} (i : A) (hr : ContinuousOn (fun s ↦ r s i) (Icc 0 t))
    (hQcont : ContinuousOn (fun s ↦ Q s i) (Icc 0 t))
    (hQderiv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun u ↦ Q u i) (α * (r s i - Q s i)) s) :
    Q t i = Real.exp (-α * t) * Q 0 i +
      α * Real.exp (-α * t) * ∫ s in (0 : ℝ)..t, Real.exp (α * s) * r s i := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (α * s) * Q s i
  let f : ℝ → ℝ := fun s ↦ α * (Real.exp (α * s) * r s i)
  have hexp_cont : Continuous fun s : ℝ ↦ Real.exp (α * s) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hfcont : ContinuousOn f (uIcc 0 t) := by
    rw [uIcc_of_le ht]; exact continuousOn_const.mul (hexp_cont.continuousOn.mul hr)
  have hFderiv : ∀ s ∈ Ioo 0 t, HasDerivAt F (f s) s := fun s hs ↦ by
    have hdexp : HasDerivAt (fun u : ℝ ↦ Real.exp (α * u)) (Real.exp (α * s) * α) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul α).exp
    convert hdexp.mul (hQderiv s hs) using 1; simp only [f]; ring
  have hFcont : ContinuousOn F (Icc 0 t) := hexp_cont.continuousOn.mul hQcont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hFcont hFderiv
    hfcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  have hmul := congrArg (fun z ↦ Real.exp (-α * t) * z) hftc.symm
  dsimp only [F] at hmul
  have hexp_cancel : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc
    Q t i = (Real.exp (-α * t) * Real.exp (α * t)) * Q t i := by rw [hexp_cancel, one_mul]
    _ = Real.exp (-α * t) * (Real.exp (α * t) * Q t i - Real.exp (α * 0) * Q 0 i) +
          Real.exp (-α * t) * (Real.exp (α * 0) * Q 0 i) := by ring
    _ = Real.exp (-α * t) * Q 0 i +
          α * Real.exp (-α * t) * ∫ s in (0 : ℝ)..t, Real.exp (α * s) * r s i := by
      rw [hmul, mul_zero, Real.exp_zero, one_mul]; ring

/-- Continuous-time Q-value exponential discounting: if $Q_i(0) = 0$ and
$\dot{Q}_i(s) = \alpha (r_i(s) - Q_i(s))$ on $(0, t)$ with $Q_i, r_i$ continuous on $[0, t]$, then
both discounted integral formulas hold at time $t \ge 0$. -/
theorem qValueContinuous_eq_discounted_integral (α : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {Q r : ℝ → A → ℝ} (i : A) (hQ0 : Q 0 i = 0)
    (hr : ContinuousOn (fun s ↦ r s i) (Icc 0 t))
    (hQcont : ContinuousOn (fun s ↦ Q s i) (Icc 0 t))
    (hQderiv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun u ↦ Q u i) (α * (r s i - Q s i)) s) :
    Q t i = α * (∫ s in (0 : ℝ)..t, Real.exp (-α * s) * r (t - s) i) ∧
      Q t i = α * Real.exp (-α * t) * ∫ s in (0 : ℝ)..t, Real.exp (α * s) * r s i := by
  have h2 : Q t i = α * Real.exp (-α * t) * ∫ s in (0 : ℝ)..t, Real.exp (α * s) * r s i := by
    rw [qValueContinuous_eq_initial_add_discounted_integral α ht i hr hQcont hQderiv, hQ0,
      mul_zero, zero_add]
  exact ⟨h2.trans (qValueContinuous_eq_conv_integral α r t i).symm, h2⟩

/-- Converse verification: when $s \mapsto r_i(s)$ is continuous on $\mathbb{R}$, the explicit
discounted integral `qValueContinuous α r` satisfies $Q_i(0) = 0$ and solves the linear ODE
$\dot{Q}_i(t) = \alpha (r_i(t) - Q_i(t))$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_qValueContinuous_formula (α : ℝ) {r : ℝ → A → ℝ} (i : A)
    (hr : Continuous fun s ↦ r s i) :
    qValueContinuous α r 0 i = 0 ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ qValueContinuous α r s i)
        (α * (r t i - qValueContinuous α r t i)) t := by
  refine ⟨qValueContinuous_zero α r i, fun t ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ Real.exp (α * s) * r s i
  have hg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hr
  have hint : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, g u) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt
  have hexp : HasDerivAt (fun s : ℝ ↦ α * Real.exp (-α * s))
      (α * (Real.exp (-α * t) * (-α))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) t := by
      simpa using (hasDerivAt_id t).const_mul (-α)
    exact (hlin.exp).const_mul α
  have hexp_cancel : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  convert hexp.mul hint using 1
  · ext s; rfl
  · simp only [qValueContinuous_apply, g]
    nth_rw 1 [← one_mul (r t i), ← hexp_cancel]; ring

end QValueDiscounting

/-! ### 4. Smooth Q-learning ODE derivation (`polymatrix.tex:42-47`, `appendix_v2.tex:40-77`) -/

section SmoothQLearningDerivation

/-- Time derivative of a Boltzmann strategy trajectory `s ↦ gibbsWeight T (Q s) i` in terms of
the Q-value derivatives `Q'`. -/
theorem hasDerivAt_gibbsWeight {A : Type*} [Fintype A] [Nonempty A] (T : ℝ)
    {Q : ℝ → A → ℝ} {Q' : A → ℝ} {t : ℝ}
    (hQ : ∀ j : A, HasDerivAt (fun s ↦ Q s j) (Q' j) t) (i : A) :
    HasDerivAt (fun s ↦ gibbsWeight T (Q s) i)
      ((1 / T) * gibbsWeight T (Q t) i *
        (Q' i - ∑ j : A, gibbsWeight T (Q t) j * Q' j)) t := by
  have hexp : ∀ j : A,
      HasDerivAt (fun s ↦ Real.exp (Q s j / T)) (Real.exp (Q t j / T) * (Q' j / T)) t :=
    fun j ↦ ((hQ j).div_const T).exp
  have hsum : HasDerivAt (fun s ↦ ∑ j : A, Real.exp (Q s j / T))
      (∑ j : A, Real.exp (Q t j / T) * (Q' j / T)) t := by
    have hs := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hexp j
    rwa [Finset.sum_fn] at hs
  have hZ : ∑ j : A, Real.exp (Q t j / T) ≠ 0 :=
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  convert (hexp i).div hsum hZ using 1
  · ext s; simp [gibbsWeight_def]
  · simp only [gibbsWeight_def]
    have hnum : ∑ j : A, Real.exp (Q t j / T) / (∑ k : A, Real.exp (Q t k / T)) * Q' j =
        (∑ j : A, Real.exp (Q t j / T) * Q' j) / ∑ k : A, Real.exp (Q t k / T) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hden : ∑ j : A, Real.exp (Q t j / T) * (Q' j / T) =
        (∑ j : A, Real.exp (Q t j / T) * Q' j) / T := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hnum, hden]; field_simp [hZ]

/-- Intermediate Boltzmann Q-learning derivative before substituting the log-inversion identity:
if $\dot{Q}_j(t) = \alpha (r_j(t) - Q_j(t))$, then $\dot{x}_i(t)$ separates into centered reward
and centered Q-value terms. -/
theorem hasDerivAt_boltzmann_qlearning_intermediate {A : Type*} [Fintype A] [Nonempty A]
    (T α : ℝ) {Q r : ℝ → A → ℝ} {t : ℝ}
    (hQ : ∀ j : A, HasDerivAt (fun s ↦ Q s j) (α * (r t j - Q t j)) t) (i : A) :
    let x := fun s ↦ gibbsWeight T (Q s)
    HasDerivAt (fun s ↦ x s i)
      ((α / T) * x t i *
        (r t i - ∑ j : A, x t j * r t j - (Q t i - (x t ⬝ᵥ Q t)))) t := by
  intro x
  have hsum : ∑ j : A, x t j * (α * (r t j - Q t j)) =
      α * (∑ j : A, x t j * r t j - (x t ⬝ᵥ Q t)) := by
    have h1 : ∑ j : A, x t j * (α * (r t j - Q t j)) =
        ∑ j : A, (α * (x t j * r t j) - α * (x t j * Q t j)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, dotProduct, mul_sub]
  convert hasDerivAt_gibbsWeight T hQ i using 1
  change (α / T) * x t i * (r t i - ∑ j : A, x t j * r t j - (Q t i - (x t ⬝ᵥ Q t))) =
    (1 / T) * x t i * (α * (r t i - Q t i) - ∑ j : A, x t j * (α * (r t j - Q t j)))
  rw [hsum]; ring

/-- Unrescaled continuous-time smooth Q-learning dynamics for a Boltzmann learner with temperature
`T ≠ 0` and learning rate `α`. -/
theorem hasDerivAt_boltzmann_qlearning_unrescaled {A : Type*} [Fintype A] [Nonempty A]
    {T : ℝ} (hT : T ≠ 0) (α : ℝ) {Q r : ℝ → A → ℝ} {t : ℝ}
    (hQ : ∀ j : A, HasDerivAt (fun s ↦ Q s j) (α * (r t j - Q t j)) t) (i : A) :
    let x := fun s ↦ gibbsWeight T (Q s)
    HasDerivAt (fun s ↦ x s i)
      ((α / T) * x t i *
        (r t i - ∑ j : A, x t j * r t j -
          T * (Real.log (x t i) - ∑ j : A, x t j * Real.log (x t j)))) t := by
  intro x
  have hint := hasDerivAt_boltzmann_qlearning_intermediate T α hQ i
  dsimp only at hint
  rwa [sub_dotProduct_eq_temp_mul_log_gibbsWeight hT (Q t) i] at hint

/-- Time-rescaled derivation of the smooth Q-learning ODE: for `0 < α` and `0 < T`, rescaling time
via `u ↦ (T / α) * u` cancels the prefactor `α / T` and yields the canonical replicator-entropy
dynamics. -/
theorem hasDerivAt_boltzmann_qlearning_rescaled {A : Type*} [Fintype A] [Nonempty A]
    {α T : ℝ} (hα : 0 < α) (hT : 0 < T) {Q r : ℝ → A → ℝ} {τ : ℝ}
    (hQ : ∀ j : A, HasDerivAt (fun s ↦ Q s j)
      (α * (r ((T / α) * τ) j - Q ((T / α) * τ) j)) ((T / α) * τ)) (i : A) :
    let x_tilde := fun u ↦ gibbsWeight T (Q ((T / α) * u))
    let r_tilde := fun u ↦ r ((T / α) * u)
    HasDerivAt (fun u ↦ x_tilde u i)
      (x_tilde τ i *
        (r_tilde τ i - ∑ j : A, r_tilde τ j * x_tilde τ j -
          T * (Real.log (x_tilde τ i) -
            ∑ j : A, x_tilde τ j * Real.log (x_tilde τ j)))) τ := by
  intro x_tilde r_tilde
  have hun := hasDerivAt_boltzmann_qlearning_unrescaled hT.ne' α hQ i
  dsimp only at hun
  have hscale : HasDerivAt (fun u : ℝ ↦ (T / α) * u) (T / α) τ := by
    simpa using (hasDerivAt_id τ).const_mul (T / α)
  have hcomm : ∑ j : A, r_tilde τ j * x_tilde τ j = ∑ j : A, x_tilde τ j * r_tilde τ j :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcancel : (α / T) * (T / α) = 1 := by field_simp [hα.ne', hT.ne']
  convert hun.comp τ hscale using 1
  · ext u; rfl
  · change x_tilde τ i * (r_tilde τ i - ∑ j : A, r_tilde τ j * x_tilde τ j -
        T * (Real.log (x_tilde τ i) - ∑ j : A, x_tilde τ j * Real.log (x_tilde τ j))) =
      (α / T) * x_tilde τ i * (r_tilde τ i - ∑ j : A, x_tilde τ j * r_tilde τ j -
        T * (Real.log (x_tilde τ i) - ∑ j : A, x_tilde τ j * Real.log (x_tilde τ j))) * (T / α)
    rw [hcomm]; nth_rw 1 [← one_mul (x_tilde τ i), ← hcancel]; ring

/-- Multi-agent polymatrix Q-learning derivation: when each player `k` updates action Q-values at
rate `α k` against pure-action expected payoffs `Γ.pureActionReward k (x t)` and plays
`gibbsWeight (T k) (Q s k)` with `T k ≠ 0`, the joint choice probabilities evolve along
`(α k / T k) * qLearningField Γ T (x t) k i`. -/
theorem hasDerivAt_polymatrix_boltzmann_qlearning {V : Type*} [Fintype V]
    {S : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
    (Γ : PolymatrixGame V S) (α T : V → ℝ) (hT : ∀ k, T k ≠ 0)
    {Q : ℝ → ∀ k, S k → ℝ} {t : ℝ}
    (hQ : ∀ (k : V) (j : S k), HasDerivAt (fun s ↦ Q s k j)
      (α k * (Γ.pureActionReward k (fun l ↦ gibbsWeight (T l) (Q t l)) j - Q t k j)) t)
    (k : V) (i : S k) :
    let x := fun s l ↦ gibbsWeight (T l) (Q s l)
    HasDerivAt (fun s ↦ x s k i) ((α k / T k) * qLearningField Γ T (x t) k i) t := by
  intro x
  let r_k : ℝ → S k → ℝ := fun s j ↦ Γ.pureActionReward k (x s) j
  have hun := hasDerivAt_boltzmann_qlearning_unrescaled (hT k) (α k) (r := r_k) (hQ k) i
  dsimp only at hun
  convert hun using 1
  simp only [qLearningField_apply, dotProduct, r_k, x]; ring

/-- Unit-timescale (`α = T`) Boltzmann Q-value trajectories on `[0, ∞)` generate forward interior
trajectories `IsQLearningTrajectory Γ T x` of the polymatrix Q-learning vector field. -/
theorem isQLearningTrajectory_of_boltzmann {V : Type*} [Fintype V]
    {S : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
    (Γ : PolymatrixGame V S) (T : V → ℝ) (hT : ∀ k, T k ≠ 0) {Q : ℝ → ∀ k, S k → ℝ}
    (hQ : ∀ t ∈ Ici (0 : ℝ), ∀ (k : V) (j : S k), HasDerivAt (fun s ↦ Q s k j)
      (T k * (Γ.pureActionReward k (fun l ↦ gibbsWeight (T l) (Q t l)) j - Q t k j)) t) :
    IsQLearningTrajectory Γ T (fun s k ↦ gibbsWeight (T k) (Q s k)) := by
  rw [isQLearningTrajectory_iff]
  refine ⟨mem_profileInterior_iff.mpr fun k ↦ isInteriorProbDist_gibbsWeight (T k) (Q 0 k), ?_⟩
  intro t ht; refine HasDerivAt.hasDerivWithinAt ?_
  rw [hasDerivAt_pi]; intro k; rw [hasDerivAt_pi]; intro i
  have hstep := hasDerivAt_polymatrix_boltzmann_qlearning Γ T T hT (hQ t ht) k i
  dsimp only at hstep; rwa [div_self (hT k), one_mul] at hstep

end SmoothQLearningDerivation

/-! ### 5. Multiplicative Boltzmann recursion and EWA learning (`appendix_v2.tex:79-123`) -/

section MultiplicativeAndEWA

/-- Multiplicative Boltzmann step equation: updating Q-values from `Q` to `Q_next` multiplies each
action's probability by `exp ((Q_next i - Q i) / T)` up to normalization. -/
theorem gibbsWeight_step_multiplicative {A : Type*} [Fintype A] [Nonempty A]
    (T : ℝ) (Q Q_next : A → ℝ) (i : A) :
    gibbsWeight T Q_next i =
      (gibbsWeight T Q i * Real.exp ((Q_next i - Q i) / T)) /
        ∑ j : A, gibbsWeight T Q j * Real.exp ((Q_next j - Q j) / T) := by
  let Z := ∑ k : A, Real.exp (Q k / T)
  have hZ : Z ≠ 0 := (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  have hterm : ∀ j : A,
      gibbsWeight T Q j * Real.exp ((Q_next j - Q j) / T) = Z⁻¹ * Real.exp (Q_next j / T) :=
    fun j ↦ by
      have hexp : Real.exp (Q j / T) * Real.exp ((Q_next j - Q j) / T) = Real.exp (Q_next j / T) :=
        by rw [← Real.exp_add]; congr 1; ring
      rw [gibbsWeight_def, div_eq_mul_inv, mul_right_comm, hexp, mul_comm]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (inv_ne_zero hZ), gibbsWeight_def]

/-- Power-weighted Boltzmann recursion under one Q-learning step
`Q_next j = α * r_next j + (1 - α) * Q j`: the updated Boltzmann distribution is proportional to
`(gibbsWeight T Q i) ^ (1 - α) * exp (α * r_next i / T)`. -/
theorem gibbsWeight_qValue_rpow {A : Type*} [Fintype A] [Nonempty A]
    (T α : ℝ) (Q r_next : A → ℝ) (i : A) :
    gibbsWeight T (fun j ↦ α * r_next j + (1 - α) * Q j) i =
      ((gibbsWeight T Q i) ^ (1 - α) * Real.exp (α * r_next i / T)) /
        ∑ j : A, (gibbsWeight T Q j) ^ (1 - α) * Real.exp (α * r_next j / T) := by
  let Z := ∑ k : A, Real.exp (Q k / T)
  have hZpos : 0 < Z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZrpow : (Z ^ (1 - α))⁻¹ ≠ 0 := inv_ne_zero (Real.rpow_pos_of_pos hZpos (1 - α)).ne'
  have hterm : ∀ j : A,
      (gibbsWeight T Q j) ^ (1 - α) * Real.exp (α * r_next j / T) =
        (Z ^ (1 - α))⁻¹ * Real.exp ((α * r_next j + (1 - α) * Q j) / T) := fun j ↦ by
    have hrpow : (Real.exp (Q j / T)) ^ (1 - α) = Real.exp ((Q j / T) * (1 - α)) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _) (1 - α), Real.log_exp]
    have hexp : Real.exp ((Q j / T) * (1 - α)) * Real.exp (α * r_next j / T) =
        Real.exp ((α * r_next j + (1 - α) * Q j) / T) := by rw [← Real.exp_add]; congr 1; ring
    rw [gibbsWeight_def, Real.div_rpow (Real.exp_pos _).le hZpos.le (1 - α), hrpow,
      div_eq_mul_inv, mul_right_comm, hexp, mul_comm]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hZrpow, gibbsWeight_def]

/-- Discrete log-probability increment corresponding to the power-weighted Boltzmann update:
$\ln x_i(t + 1) - \ln x_i(t) = (\alpha / T) r_i(t + 1) - \alpha \ln x_i(t) - \ln C$. -/
theorem log_gibbsWeight_qValue_sub_log {A : Type*} [Fintype A] [Nonempty A]
    (T α : ℝ) (Q r_next : A → ℝ) (i : A) :
    let x := gibbsWeight T Q
    let x_next := gibbsWeight T (fun j ↦ α * r_next j + (1 - α) * Q j)
    let C := ∑ j : A, (x j) ^ (1 - α) * Real.exp (α * r_next j / T)
    Real.log (x_next i) - Real.log (x i) =
      (α / T) * r_next i - α * Real.log (x i) - Real.log C := by
  intro x x_next C
  have hxpos : ∀ j : A, 0 < x j := gibbsWeight_pos T Q
  have hterm_pos : ∀ j : A, 0 < (x j) ^ (1 - α) * Real.exp (α * r_next j / T) := fun j ↦
    mul_pos (Real.rpow_pos_of_pos (hxpos j) (1 - α)) (Real.exp_pos _)
  obtain ⟨j₀⟩ := ‹Nonempty A›
  have hCpos : 0 < C :=
    Finset.sum_pos' (fun j _ ↦ (hterm_pos j).le) ⟨j₀, Finset.mem_univ j₀, hterm_pos j₀⟩
  have hrpow := gibbsWeight_qValue_rpow T α Q r_next i
  change x_next i = ((x i) ^ (1 - α) * Real.exp (α * r_next i / T)) / C at hrpow
  rw [hrpow, Real.log_div (hterm_pos i).ne' hCpos.ne',
    Real.log_mul (Real.rpow_pos_of_pos (hxpos i) (1 - α)).ne' (Real.exp_pos _).ne',
    Real.log_rpow (hxpos i), Real.log_exp]
  ring

/-- Simplex-normalization step in the alternative Q-learning derivation: if a probability
distribution `x` and tangent velocity `x'` (`∑ j, x' j = 0`) satisfy the log-rate ansatz
`x' i = (α / T) * x i * (r i - T * log (x i) - (T / α) * logC)` with `α ≠ 0` and `T ≠ 0`, then
`(T / α) * logC = ∑ j, x j * r j - T * ∑ j, x j * log (x j)` and `x'` equals the unrescaled smooth
Q-learning rate. -/
theorem qlearning_deriv_of_log_rate_ansatz {A : Type*} [Fintype A]
    {α T logC : ℝ} (hα : α ≠ 0) (hT : T ≠ 0) {x x' r : A → ℝ}
    (hx : IsProbDist x) (hsum_deriv : ∑ j : A, x' j = 0)
    (hansatz : ∀ i : A,
      x' i = (α / T) * x i * (r i - T * Real.log (x i) - (T / α) * logC)) :
    (T / α) * logC = (∑ j : A, x j * r j) - T * ∑ j : A, x j * Real.log (x j) ∧
      ∀ i : A, x' i = (α / T) * x i *
        (r i - ∑ j : A, x j * r j - T * (Real.log (x i) - ∑ j : A, x j * Real.log (x j))) := by
  have hsum : ∑ j : A, x' j =
      (α / T) * ((∑ j : A, x j * r j) - T * (∑ j : A, x j * Real.log (x j)) - (T / α) * logC) := by
    have hexp : ∀ j : A, x' j =
        (α / T) * ((x j * r j - T * (x j * Real.log (x j))) - x j * ((T / α) * logC)) :=
      fun j ↦ by rw [hansatz j]; ring
    simp_rw [hexp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hx.sum_eq_one, one_mul]
  rw [hsum_deriv] at hsum
  have hzero := (mul_eq_zero.mp hsum.symm).resolve_left (div_ne_zero hα hT)
  have hC : (T / α) * logC =
      (∑ j : A, x j * r j) - T * ∑ j : A, x j * Real.log (x j) := by linarith
  exact ⟨hC, fun i ↦ by rw [hansatz i, hC]; ring⟩

/-- One-step Experience Weighted Attraction (EWA) experience weight update
$N_{t+1} = \rho N_t + 1$. -/
def ewaExperienceStep (ρ N : ℝ) : ℝ := ρ * N + 1

/-- Definitional equality for `ewaExperienceStep`. -/
theorem ewaExperienceStep_def : ewaExperienceStep = fun ρ N ↦ ρ * N + 1 := by rfl

@[simp, grind =]
theorem ewaExperienceStep_apply (ρ N : ℝ) : ewaExperienceStep ρ N = ρ * N + 1 := by rfl

/-- At `ρ = 0`, `ewaExperienceStep 0 N = 1` for every prior experience weight `N`. -/
theorem ewaExperienceStep_zero_rho (N : ℝ) : ewaExperienceStep 0 N = 1 := by
  simp [ewaExperienceStep_apply]

/-- One-step EWA attraction update:
$Q_i(t + 1) = ((1 - \alpha) N_t Q_i(t) + (\delta + (1 - \delta) I(i, s_t)) r_i(t)) / N_{t+1}$
with $N_{t+1} = \rho N_t + 1$. -/
noncomputable def ewaAttractionStep {A : Type*} [DecidableEq A]
    (α δ ρ N : ℝ) (Q r : A → ℝ) (s : A) (i : A) : ℝ :=
  ((1 - α) * N * Q i + (δ + (1 - δ) * (if i = s then (1 : ℝ) else 0)) * r i) /
    ewaExperienceStep ρ N

/-- Definitional equality for `ewaAttractionStep`. -/
theorem ewaAttractionStep_def {A : Type*} [DecidableEq A]
    (α δ ρ N : ℝ) (Q r : A → ℝ) (s : A) :
    ewaAttractionStep α δ ρ N Q r s = fun i ↦
      ((1 - α) * N * Q i + (δ + (1 - δ) * (if i = s then (1 : ℝ) else 0)) * r i) /
        ewaExperienceStep ρ N := by rfl

@[simp, grind =]
theorem ewaAttractionStep_apply {A : Type*} [DecidableEq A]
    (α δ ρ N : ℝ) (Q r : A → ℝ) (s i : A) :
    ewaAttractionStep α δ ρ N Q r s i =
      ((1 - α) * N * Q i + (δ + (1 - δ) * (if i = s then (1 : ℝ) else 0)) * r i) /
        ewaExperienceStep ρ N := by rfl

/-- At `ρ = 0` and unit experience `N = 1`, `ewaAttractionStep` simplifies to the piecewise
foregone-payoff rule `(1 - α) * Q i + if s = i then r i else δ * r i`. -/
theorem ewaAttractionStep_zero_rho_one {A : Type*} [DecidableEq A]
    (α δ : ℝ) (Q r : A → ℝ) (s i : A) :
    ewaAttractionStep α δ 0 1 Q r s i =
      (1 - α) * Q i + if s = i then r i else δ * r i := by
  by_cases hsi : s = i
  · subst hsi
    simp only [ewaAttractionStep_apply, ewaExperienceStep_zero_rho, ↓reduceIte, div_one]; ring
  · have his : i ≠ s := Ne.symm hsi
    simp only [ewaAttractionStep_apply, ewaExperienceStep_zero_rho, hsi, his, ↓reduceIte, div_one]
    ring

/-- At `ρ = 0`, `N = 1`, and full counterfactual payoff weight `δ = 1`, the EWA attraction update
reduces to `(1 - α) * Q i + r i`, matching Q-learning up to a constant factor `α` on rewards. -/
theorem ewaAttractionStep_zero_rho_one_delta_one {A : Type*} [DecidableEq A]
    (α : ℝ) (Q r : A → ℝ) (s i : A) :
    ewaAttractionStep α 1 0 1 Q r s i = (1 - α) * Q i + r i := by
  rw [ewaAttractionStep_zero_rho_one]
  by_cases hsi : s = i <;> simp [hsi]

/-- Rescaling rewards by `α` at `ρ = 0`, `N = 1`, and `δ = 1` recovers the exact Q-learning update
`Q i + α * (r i - Q i)` independent of the realized action `s`. -/
theorem ewaAttractionStep_smul_eq_qlearning_step {A : Type*} [DecidableEq A]
    (α : ℝ) (Q r : A → ℝ) (s i : A) :
    ewaAttractionStep α 1 0 1 Q (α • r) s i = Q i + α * (r i - Q i) := by
  rw [ewaAttractionStep_zero_rho_one_delta_one, Pi.smul_apply, smul_eq_mul]; ring

end MultiplicativeAndEWA

end Papers.arxiv_2106_12928

end
