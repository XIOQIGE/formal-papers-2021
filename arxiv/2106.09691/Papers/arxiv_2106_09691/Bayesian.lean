module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Gedda, Larisa Beilina, and Ruomu
   Tan, "Interactive Change Point Detection using optimisation approach and Bayesian statistics
   applied to real world applications", arXiv:2106.09691v1 (submitted 2021-06-17),
   https://arxiv.org/abs/2106.09691v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bayesian Change Point Detection and Fearnhead's Backward Recursion

This file formalizes the Bayesian change point framework of Section 2.3 of Gedda, Beilina, and Tan
(`arXiv:2106.09691v1`, submitted 2021-06-17), covering Bayes' formula and log-MAP equivalence,
marginal segment
likelihoods as parameter-space Bochner integrals, Fearnhead's backward recursion `Q_j^{(k)}(i)` and
`Q^{(k)}(1)`, conditional and joint change point posteriors, a geometric tail truncation bound, and
two formal counterexamples documenting indexing and prior omissions in the source display formulas.

## Main declarations

* `ChangePoint.bayes_formula_cond`, `ChangePoint.bayes_formula_real`: Bayes' formula in `ℝ≥0∞` and
  real-valued `Measure.real` form on a finite measure space.
* `ChangePoint.log_bayes_posterior`, `ChangePoint.isMaxOn_log_iff_isMaxOn`,
  `ChangePoint.isMaxOn_log_bayes_iff`, `ChangePoint.singleChangePointPosterior`,
  `ChangePoint.log_singleChangePointPosterior`,
  `ChangePoint.isMaxOn_log_singleChangePointPosterior_iff`: log-posterior identities and
  equivalence of MAP and log-MAP optimization, including the single-change-point posterior.
* `ChangePoint.segLikelihood`, `ChangePoint.segLikelihood_nonneg`,
  `ChangePoint.segLikelihood_eq_of_discrete`, `ChangePoint.segLikelihood_gaussianKernel_pos`:
  marginal segment likelihood `P(t, s)` over a parameter measure space, with discrete and
  continuous Gaussian-kernel specializations.
* `ChangePoint.backwardQRem`, `ChangePoint.backwardQ`, `ChangePoint.backwardQ0`,
  `ChangePoint.validChains`, `ChangePoint.chainWeightFrom`, `ChangePoint.chainWeight`,
  `ChangePoint.mem_validChains_iff`, `ChangePoint.backwardQRem_eq_sum_validChains`,
  `ChangePoint.backwardQ0_eq_sum_validChains`, `ChangePoint.backwardQRem_nonneg`,
  `ChangePoint.backwardQRem_pos`, `ChangePoint.backwardQ0_pos`: Fearnhead's backward recursion and
  its exact equivalence with the sum of unnormalized weights over all strictly increasing
  `k`-element change point chains.
* `ChangePoint.condPostFirst`, `ChangePoint.condPostNext`, `ChangePoint.condPostTailProd`,
  `ChangePoint.jointPostFactorized`, `ChangePoint.logCondPostTailSum`,
  `ChangePoint.logJointPostSum`, `ChangePoint.sum_condPostFirst_eq_one`,
  `ChangePoint.sum_condPostNext_eq_one`,
  `ChangePoint.jointPostFactorized_eq_chainWeight_div_backwardQ0`,
  `ChangePoint.sum_jointPost_eq_one`, `ChangePoint.log_jointPostFactorized_eq_sum_log`:
  conditional change point posteriors, exact normalization, telescoping joint posterior
  factorization, and log-posterior sum identity.
* `ChangePoint.truncation_tail_bound_le`, `ChangePoint.truncation_tail_bound`: quantitative
  relative tail error bounds under geometric decay of the recursion summands.
* `ChangePoint.erratum_Q1_missing_prior_breaks_normalization`,
  `ChangePoint.erratum_posteriour_tau_j_index_shift`: formal counterexamples showing normalization
  failure when the initial prior factor is omitted from `Q^{(k)}(1)` or when the denominator of the
  conditional posterior for `τ_j` is evaluated at `τ_{j-1}` instead of `τ_{j-1} + 1`.

## Source correspondence

Corresponds to Section 2.3 (Equations (2.14)–(2.22) and the backward-recursion truncation
criterion) of `arXiv:2106.09691v1` (submitted 2021-06-17).

## Formalization notes

Two display discrepancies in Section 2.3 of `arXiv:2106.09691v1` (submitted 2021-06-17) are
formally documented:
1. Equation (2.19) omits the initial prior factor `\pi_k(s)` from the sum defining `Q^{(k)}(1)`
   while Equation (2.21) retains `\pi_k(\tau_1)` in the numerator
   (`erratum_Q1_missing_prior_breaks_normalization`).
2. Equation (2.20) writes `Q_{j-1}^{(k)}(\tau_{j-1})` rather than `Q_{j-1}^{(k)}(\tau_{j-1} + 1)`
   in the denominator (`erratum_posteriour_tau_j_index_shift`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2106_09691

namespace ChangePoint

/-! ### 1. Bayes' Formula, Log-MAP Equivalence, and Single-Change-Point Posterior -/

section BayesFormula

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Bayes' theorem for conditional probabilities on a finite measure space: for measurable events
`A` and `B`, `μ[A | B] = μ[B | A] * μ A / μ B`. -/
theorem bayes_formula_cond (μ : Measure Ω) [IsFiniteMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ[A | B] = μ[B | A] * μ A / μ B := by
  rw [cond_eq_inv_mul_cond_mul hB hA μ, ENNReal.div_eq_inv_mul, mul_assoc]

/-- Real-valued Bayes' theorem using `Measure.real`: for measurable events `A` and `B` in a finite
measure space, `(μ[|B]).real A = (μ[|A]).real B * μ.real A / μ.real B`. -/
theorem bayes_formula_real (μ : Measure Ω) [IsFiniteMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (μ[|B]).real A = (μ[|A]).real B * μ.real A / μ.real B := by
  have hcond := bayes_formula_cond μ hA hB
  simp only [Measure.real, hcond, ENNReal.toReal_div, ENNReal.toReal_mul]

/-- Logarithmic expansion of a positive Bayes posterior ratio:
`log (p_ba * p_a / p_b) = log p_ba + log p_a - log p_b`. -/
theorem log_bayes_posterior {p_ba p_a p_b : ℝ}
    (hba : 0 < p_ba) (ha : 0 < p_a) (hb : 0 < p_b) :
    Real.log (p_ba * p_a / p_b) = Real.log p_ba + Real.log p_a - Real.log p_b := by
  rw [Real.log_div (mul_pos hba ha).ne' hb.ne', Real.log_mul hba.ne' ha.ne']

/-- Taking the natural logarithm preserves maximizers of any function that is strictly positive
on the candidate set `S`. -/
theorem isMaxOn_log_iff_isMaxOn {α : Type*} {f : α → ℝ} {S : Set α} {a₀ : α}
    (ha₀ : a₀ ∈ S) (hf : ∀ a ∈ S, 0 < f a) :
    IsMaxOn (fun a ↦ Real.log (f a)) S a₀ ↔ IsMaxOn f S a₀ :=
  ⟨fun h _ ha ↦ (Real.log_le_log_iff (hf _ ha) (hf a₀ ha₀)).mp (h ha),
   fun h _ ha ↦ Real.log_le_log (hf _ ha) (h ha)⟩

/-- Log-MAP equivalence for Bayes' formula: maximizing the posterior `p_ba a * p_a a / p_b` over
`S` is equivalent to maximizing `log (p_ba a) + log (p_a a)` after dropping the constant evidence
term `log p_b`. -/
theorem isMaxOn_log_bayes_iff {α : Type*} {p_ba p_a : α → ℝ} {p_b : ℝ} {S : Set α} {a₀ : α}
    (ha₀ : a₀ ∈ S) (hba : ∀ a ∈ S, 0 < p_ba a) (ha : ∀ a ∈ S, 0 < p_a a) (hb : 0 < p_b) :
    IsMaxOn (fun a ↦ Real.log (p_ba a) + Real.log (p_a a)) S a₀ ↔
      IsMaxOn (fun a ↦ p_ba a * p_a a / p_b) S a₀ := by
  rw [← isMaxOn_log_iff_isMaxOn ha₀ fun a h ↦ div_pos (mul_pos (hba a h) (ha a h)) hb]
  refine ⟨fun h a hmem ↦ ?_, fun h a hmem ↦ ?_⟩
  · change Real.log (p_ba a * p_a a / p_b) ≤ Real.log (p_ba a₀ * p_a a₀ / p_b)
    rw [log_bayes_posterior (hba a hmem) (ha a hmem) hb,
      log_bayes_posterior (hba a₀ ha₀) (ha a₀ ha₀) hb]
    linarith [show Real.log (p_ba a) + Real.log (p_a a) ≤
      Real.log (p_ba a₀) + Real.log (p_a a₀) from h hmem]
  · change Real.log (p_ba a) + Real.log (p_a a) ≤ Real.log (p_ba a₀) + Real.log (p_a a₀)
    have hle : Real.log (p_ba a * p_a a / p_b) ≤ Real.log (p_ba a₀ * p_a a₀ / p_b) := h hmem
    rw [log_bayes_posterior (hba a hmem) (ha a hmem) hb,
      log_bayes_posterior (hba a₀ ha₀) (ha a₀ ha₀) hb] at hle
    linarith

/-- Single-change-point posterior probability for a split at `τ` given pre-change segment
likelihood `likPre`, post-change segment likelihood `likPost`, prior `prior`, and data evidence
`evidence`. -/
@[expose] noncomputable def singleChangePointPosterior (likPre likPost prior : ℕ → ℝ)
    (evidence : ℝ) (τ : ℕ) : ℝ :=
  likPre τ * likPost τ * prior τ / evidence

/-- Definitional unfolding of `ChangePoint.singleChangePointPosterior`. -/
lemma singleChangePointPosterior_def (likPre likPost prior : ℕ → ℝ) (evidence : ℝ) (τ : ℕ) :
    singleChangePointPosterior likPre likPost prior evidence τ =
      likPre τ * likPost τ * prior τ / evidence := rfl

/-- Logarithmic expansion of the single-change-point posterior for positive factors. -/
theorem log_singleChangePointPosterior {likPre likPost prior : ℕ → ℝ} {evidence : ℝ} {τ : ℕ}
    (hPre : 0 < likPre τ) (hPost : 0 < likPost τ) (hPrior : 0 < prior τ) (hEv : 0 < evidence) :
    Real.log (singleChangePointPosterior likPre likPost prior evidence τ) =
      Real.log (likPre τ) + Real.log (likPost τ) + Real.log (prior τ) - Real.log evidence := by
  rw [singleChangePointPosterior_def, log_bayes_posterior (mul_pos hPre hPost) hPrior hEv,
    Real.log_mul hPre.ne' hPost.ne']

/-- Log-MAP equivalence for the single-change-point posterior: maximizing the posterior over `S` is
equivalent to maximizing `log (likPre τ) + log (likPost τ) + log (prior τ) - log evidence`. -/
theorem isMaxOn_log_singleChangePointPosterior_iff
    {likPre likPost prior : ℕ → ℝ} {evidence : ℝ} {S : Set ℕ} {τ₀ : ℕ}
    (hτ₀ : τ₀ ∈ S) (hPre : ∀ τ ∈ S, 0 < likPre τ) (hPost : ∀ τ ∈ S, 0 < likPost τ)
    (hPrior : ∀ τ ∈ S, 0 < prior τ) (hEv : 0 < evidence) :
    IsMaxOn (fun τ ↦ Real.log (likPre τ) + Real.log (likPost τ) + Real.log (prior τ) -
        Real.log evidence) S τ₀ ↔
      IsMaxOn (singleChangePointPosterior likPre likPost prior evidence) S τ₀ := by
  have hpos : ∀ τ ∈ S, 0 < singleChangePointPosterior likPre likPost prior evidence τ := fun τ hτ ↦
    div_pos (mul_pos (mul_pos (hPre τ hτ) (hPost τ hτ)) (hPrior τ hτ)) hEv
  rw [← isMaxOn_log_iff_isMaxOn hτ₀ hpos]
  refine ⟨fun h τ hτ ↦ ?_, fun h τ hτ ↦ ?_⟩
  · change Real.log (singleChangePointPosterior likPre likPost prior evidence τ) ≤
      Real.log (singleChangePointPosterior likPre likPost prior evidence τ₀)
    rw [log_singleChangePointPosterior (hPre τ hτ) (hPost τ hτ) (hPrior τ hτ) hEv,
      log_singleChangePointPosterior (hPre τ₀ hτ₀) (hPost τ₀ hτ₀) (hPrior τ₀ hτ₀) hEv]
    exact h hτ
  · change Real.log (likPre τ) + Real.log (likPost τ) + Real.log (prior τ) - Real.log evidence ≤
      Real.log (likPre τ₀) + Real.log (likPost τ₀) + Real.log (prior τ₀) - Real.log evidence
    have hle : Real.log (singleChangePointPosterior likPre likPost prior evidence τ) ≤
        Real.log (singleChangePointPosterior likPre likPost prior evidence τ₀) := h hτ
    rwa [log_singleChangePointPosterior (hPre τ hτ) (hPost τ hτ) (hPrior τ hτ) hEv,
      log_singleChangePointPosterior (hPre τ₀ hτ₀) (hPost τ₀ hτ₀) (hPrior τ₀ hτ₀) hEv] at hle

end BayesFormula

/-! ### 2. Marginal Segment Likelihood `P(t, s)` -/

section SegmentLikelihood

/-- Marginal likelihood `P(t, s)` of the segment `y_{t:s}` under observation density `f` and
parameter prior measure `π` on a measurable space `Θ`, defined by the Bochner integral
`∫ θ, (∏ i ∈ Icc t s, f (y i) θ) ∂π`. -/
@[expose] noncomputable def segLikelihood {Θ : Type*} [MeasurableSpace Θ]
    (f : ℝ → Θ → ℝ) (π : Measure Θ) (y : ℕ → ℝ) (t s : ℕ) : ℝ :=
  ∫ θ, (∏ i ∈ Finset.Icc t s, f (y i) θ) ∂π

/-- Definitional unfolding of `ChangePoint.segLikelihood`. -/
lemma segLikelihood_def {Θ : Type*} [MeasurableSpace Θ]
    (f : ℝ → Θ → ℝ) (π : Measure Θ) (y : ℕ → ℝ) (t s : ℕ) :
    segLikelihood f π y t s = ∫ θ, (∏ i ∈ Finset.Icc t s, f (y i) θ) ∂π := rfl

/-- The marginal segment likelihood is nonnegative whenever the observation density `f` is
nonnegative. -/
theorem segLikelihood_nonneg {Θ : Type*} [MeasurableSpace Θ]
    {f : ℝ → Θ → ℝ} (hf : ∀ x θ, 0 ≤ f x θ) (π : Measure Θ) (y : ℕ → ℝ) (t s : ℕ) :
    0 ≤ segLikelihood f π y t s :=
  integral_nonneg fun θ ↦ Finset.prod_nonneg fun i _ ↦ hf (y i) θ

/-- For a discrete prior measure `∑ j ∈ S, ENNReal.ofReal (w j) • Measure.dirac (θ₀ j)` with
nonnegative weights `w`, the marginal segment likelihood equals the weighted finite sum of segment
likelihoods at the support points `θ₀ j`. -/
theorem segLikelihood_eq_of_discrete {Θ ι : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (f : ℝ → Θ → ℝ) (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ j ∈ S, 0 ≤ w j) (θ₀ : ι → Θ) (y : ℕ → ℝ) (t s : ℕ) :
    segLikelihood f (∑ j ∈ S, ENNReal.ofReal (w j) • Measure.dirac (θ₀ j)) y t s =
      ∑ j ∈ S, w j * ∏ i ∈ Finset.Icc t s, f (y i) (θ₀ j) := by
  rw [segLikelihood_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw j hj), integral_dirac, smul_eq_mul]
  · intro j _
    exact Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top

/-- On the continuous Lebesgue parameter space `(ℝ, volume)` with Gaussian observation kernel
`f x θ = exp (-(x - θ)^2 / 2)`, the marginal segment likelihood `segLikelihood f volume y t s` is
strictly positive for every nonempty segment `t ≤ s`. -/
theorem segLikelihood_gaussianKernel_pos (y : ℕ → ℝ) {t s : ℕ} (hts : t ≤ s) :
    0 < segLikelihood (fun x θ ↦ Real.exp (-(x - θ) ^ 2 / 2)) volume y t s := by
  rw [segLikelihood_def]
  set S : Finset ℕ := Finset.Icc t s
  have hS : S.Nonempty := ⟨t, Finset.left_mem_Icc.mpr hts⟩
  have hm : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  set m : ℝ := (S.card : ℝ)
  set μ : ℝ := (∑ i ∈ S, y i) / m
  set C : ℝ := ∑ i ∈ S, (y i - μ) ^ 2
  have hprod : ∀ θ : ℝ,
      (∏ i ∈ S, Real.exp (-(y i - θ) ^ 2 / 2)) =
        Real.exp (-C / 2) * Real.exp (-(m / 2) * (θ - μ) ^ 2) := by
    intro θ
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    have hsum_dev : ∑ i ∈ S, (y i - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      change (∑ i ∈ S, y i) - m * ((∑ i ∈ S, y i) / m) = 0
      field_simp [hm.ne']; ring
    have hsq : ∑ i ∈ S, (y i - θ) ^ 2 = C + m * (θ - μ) ^ 2 := by
      have hterm : ∀ i ∈ S,
          (y i - θ) ^ 2 = (y i - μ) ^ 2 - 2 * (θ - μ) * (y i - μ) + (θ - μ) ^ 2 := fun _ _ ↦ by
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum_dev, mul_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_div, Finset.sum_neg_distrib, hsq]; ring
  simp_rw [hprod]
  rw [integral_const_mul,
    integral_sub_right_eq_self (μ := volume) (fun θ : ℝ ↦ Real.exp (-(m / 2) * θ ^ 2)) μ,
    integral_gaussian]
  positivity

end SegmentLikelihood

/-! ### 3. Fearnhead Backward Recursion `Q_j^{(k)}(i)`, `Q^{(k)}(1)`, and Valid Chains -/

section BackwardRecursion

/-- Fearnhead backward recursion indexed by the number `r` of remaining change points in
`[i, n - 1]`. At `r = 0`, it returns `P i n`; at `r + 1`, it sums
`P i s * backwardQRem P π_step n r (s + 1) * π_step i s` over `s ∈ Icc i (n - (r + 1))`. -/
@[expose] def backwardQRem (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n : ℕ) : ℕ → ℕ → ℝ
  | 0, i => P i n
  | r + 1, i =>
    ∑ s ∈ Finset.Icc i (n - (r + 1)), P i s * backwardQRem P π_step n r (s + 1) * π_step i s

@[simp, grind =]
lemma backwardQRem_zero (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n i : ℕ) :
    backwardQRem P π_step n 0 i = P i n := rfl

@[simp, grind =]
lemma backwardQRem_succ (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n r i : ℕ) :
    backwardQRem P π_step n (r + 1) i =
      ∑ s ∈ Finset.Icc i (n - (r + 1)),
        P i s * backwardQRem P π_step n r (s + 1) * π_step i s := rfl

/-- Fearnhead's backward quantity `Q_j^{(k)}(i)`, defined as `backwardQRem P π_step n (k - j) i`
for `k` total change points and current change point index `j`. -/
@[expose] def backwardQ (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n k j i : ℕ) : ℝ :=
  backwardQRem P π_step n (k - j) i

/-- Definitional unfolding of `ChangePoint.backwardQ`. -/
lemma backwardQ_def (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n k j i : ℕ) :
    backwardQ P π_step n k j i = backwardQRem P π_step n (k - j) i := rfl

@[simp, grind =]
lemma backwardQ_self (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n k i : ℕ) :
    backwardQ P π_step n k k i = P i n := by simp [backwardQ]

/-- Step recursion for `backwardQ` when `j < k`:
`Q_j^{(k)}(i) = ∑ s ∈ Icc i (n - (k - j)), P i s * Q_{j+1}^{(k)}(s + 1) * π_step i s`. -/
theorem backwardQ_step (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n : ℕ) {k j : ℕ} (hjk : j < k)
    (i : ℕ) :
    backwardQ P π_step n k j i =
      ∑ s ∈ Finset.Icc i (n - (k - j)),
        P i s * backwardQ P π_step n k (j + 1) (s + 1) * π_step i s := by
  have hsub : k - j = (k - (j + 1)) + 1 := by omega
  simp only [backwardQ_def, hsub, backwardQRem_succ]

/-- Initial backward normalizing constant `Q^{(k)}(1)` with initial change point prior `π_init` and
inter-change-point prior `π_step`. When `k = 0`, it returns `P 1 n`; otherwise it sums
`P 1 s * backwardQ P π_step n k 1 (s + 1) * π_init s` over `s ∈ Icc 1 (n - k)`. -/
@[expose] def backwardQ0 (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ :=
  if k = 0 then P 1 n
  else ∑ s ∈ Finset.Icc 1 (n - k), P 1 s * backwardQ P π_step n k 1 (s + 1) * π_init s

@[simp, grind =]
lemma backwardQ0_zero (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n : ℕ) :
    backwardQ0 P π_init π_step n 0 = P 1 n := by simp [backwardQ0]

/-- Value of `backwardQ0` when `k ≠ 0`. -/
lemma backwardQ0_of_ne_zero (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n : ℕ)
    {k : ℕ} (hk : k ≠ 0) :
    backwardQ0 P π_init π_step n k =
      ∑ s ∈ Finset.Icc 1 (n - k), P 1 s * backwardQ P π_step n k 1 (s + 1) * π_init s := by
  simp [backwardQ0, hk]

/-- The finite set of all strictly increasing `r`-element change point chains contained in the
discrete interval `[i, n - 1]`. -/
@[expose] def validChains (i n : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | r + 1 =>
    (Finset.Icc i (n - (r + 1))).biUnion fun s ↦ (validChains (s + 1) n r).image (s :: ·)

@[simp, grind =]
lemma validChains_zero (i n : ℕ) : validChains i n 0 = {[]} := rfl

@[simp, grind =]
lemma validChains_succ (i n r : ℕ) :
    validChains i n (r + 1) =
      (Finset.Icc i (n - (r + 1))).biUnion fun s ↦ (validChains (s + 1) n r).image (s :: ·) := rfl

/-- Unnormalized weight of a tail chain `L` starting from segment index `i`, multiplying each
segment likelihood and step prior and terminating with the final segment `P i n`. -/
@[expose] def chainWeightFrom (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n : ℕ) : ℕ → List ℕ → ℝ
  | i, [] => P i n
  | i, s :: rest => P i s * π_step i s * chainWeightFrom P π_step n (s + 1) rest

@[simp, grind =]
lemma chainWeightFrom_nil (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n i : ℕ) :
    chainWeightFrom P π_step n i [] = P i n := rfl

@[simp, grind =]
lemma chainWeightFrom_cons (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n i s : ℕ) (rest : List ℕ) :
    chainWeightFrom P π_step n i (s :: rest) =
      P i s * π_step i s * chainWeightFrom P π_step n (s + 1) rest := rfl

/-- Full unnormalized weight of a change point chain `L` starting at time index `1`, using `π_init`
for the first change point and `π_step` for all subsequent change points. -/
@[expose] def chainWeight (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n : ℕ) : List ℕ → ℝ
  | [] => P 1 n
  | s :: rest => P 1 s * π_init s * chainWeightFrom P π_step n (s + 1) rest

@[simp, grind =]
lemma chainWeight_nil (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n : ℕ) :
    chainWeight P π_init π_step n [] = P 1 n := rfl

@[simp, grind =]
lemma chainWeight_cons (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n s : ℕ)
    (rest : List ℕ) :
    chainWeight P π_init π_step n (s :: rest) =
      P 1 s * π_init s * chainWeightFrom P π_step n (s + 1) rest := rfl

private lemma head_add_length_le_of_pairwise_lt :
    ∀ (rest : List ℕ) {n s : ℕ},
      (s :: rest).Pairwise (· < ·) →
      (∀ t ∈ s :: rest, t < n) →
      s + (rest.length + 1) ≤ n
  | [], _, s, _, hlt => by
    have hs : s < _ := hlt s List.mem_cons_self
    simp only [List.length_nil]; omega
  | t :: tail, n, s, hpw, hlt => by
    have hpw_cons := List.pairwise_cons.mp hpw
    have hst : s < t := hpw_cons.1 t List.mem_cons_self
    have htail : t + (tail.length + 1) ≤ n :=
      head_add_length_le_of_pairwise_lt tail hpw_cons.2 fun u hu ↦
        hlt u (List.mem_cons_of_mem s hu)
    simp only [List.length_cons]; omega

/-- Characterization of `validChains i n r` for `1 ≤ i`: a list `L : List ℕ` lies in
`validChains i n r` if and only if `L` has length `r`, is strictly increasing, and all of its
entries lie in `[i, n - 1]`. -/
theorem mem_validChains_iff {i n r : ℕ} (hi : 1 ≤ i) {L : List ℕ} :
    L ∈ validChains i n r ↔
      L.length = r ∧ L.Pairwise (· < ·) ∧ ∀ s ∈ L, i ≤ s ∧ s < n := by
  induction r generalizing i L with
  | zero =>
    simp only [validChains_zero, Finset.mem_singleton]
    exact ⟨by rintro rfl; exact ⟨rfl, List.Pairwise.nil, fun _ h ↦ nomatch h⟩,
      fun ⟨hlen, _, _⟩ ↦ List.eq_nil_of_length_eq_zero hlen⟩
  | succ r ih =>
    simp only [validChains_succ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨s, ⟨his, hsn⟩, rest, hrest, rfl⟩
      rcases (ih (i := s + 1) (by omega) (L := rest)).mp hrest with ⟨hlen, hpw, hmem⟩
      refine ⟨by simp [hlen], List.pairwise_cons.mpr ⟨fun t ht ↦ Nat.lt_of_succ_le (hmem t ht).1,
        hpw⟩, fun t ht ↦ ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨his, by omega⟩
      · have hbound := hmem t ht'
        exact ⟨by omega, hbound.2⟩
    · rintro ⟨hlen, hpw, hmem⟩
      cases L with
      | nil => simp at hlen
      | cons s rest =>
        have hlen' : rest.length = r := by simpa using hlen
        have hpw_cons := List.pairwise_cons.mp hpw
        have hs_bound := hmem s List.mem_cons_self
        have hs_add : s + (r + 1) ≤ n := by
          rw [← hlen']
          exact head_add_length_le_of_pairwise_lt rest hpw fun t ht ↦ (hmem t ht).2
        refine ⟨s, ⟨hs_bound.1, by omega⟩, rest,
          (ih (i := s + 1) (by omega) (L := rest)).mpr ⟨hlen', hpw_cons.2, fun t ht ↦ ?_⟩, rfl⟩
        exact ⟨Nat.succ_le_of_lt (hpw_cons.1 t ht), (hmem t (List.mem_cons_of_mem s ht)).2⟩

private lemma disjoint_validChains_image {i n r : ℕ} :
    Set.PairwiseDisjoint (Finset.Icc i (n - (r + 1)) : Set ℕ)
      fun s ↦ (validChains (s + 1) n r).image (s :: ·) := by
  intro s₁ _ s₂ _ hne
  refine Finset.disjoint_left.mpr fun L hL₁ hL₂ ↦ ?_
  rcases Finset.mem_image.mp hL₁ with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp hL₂ with ⟨_, _, hEq⟩
  exact hne (List.cons.inj hEq).1.symm

/-- Fearnhead's backward recursion identity for `backwardQRem`: `backwardQRem P π_step n r i` equals
the sum of `chainWeightFrom P π_step n i L` over all `L ∈ validChains i n r`. -/
theorem backwardQRem_eq_sum_validChains (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n r i : ℕ) :
    backwardQRem P π_step n r i = ∑ L ∈ validChains i n r, chainWeightFrom P π_step n i L := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    rw [backwardQRem_succ, validChains_succ, Finset.sum_biUnion disjoint_validChains_image]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
    simp_rw [chainWeightFrom_cons, ← Finset.mul_sum, ← ih (s + 1)]
    ring

/-- Fearnhead's normalizing constant identity for `backwardQ0`: `backwardQ0 P π_init π_step n k`
equals the sum of `chainWeight P π_init π_step n L` over all `L ∈ validChains 1 n k`. -/
theorem backwardQ0_eq_sum_validChains (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ)
    (n k : ℕ) :
    backwardQ0 P π_init π_step n k = ∑ L ∈ validChains 1 n k, chainWeight P π_init π_step n L := by
  cases k with
  | zero => simp
  | succ r =>
    rw [backwardQ0_of_ne_zero P π_init π_step n (Nat.succ_ne_zero r), validChains_succ,
      Finset.sum_biUnion disjoint_validChains_image]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
    have hsub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
    simp_rw [chainWeight_cons, ← Finset.mul_sum, backwardQ_def, hsub,
      ← backwardQRem_eq_sum_validChains]
    ring

/-- Nonnegativity of `backwardQRem` whenever segment likelihoods and step priors are nonnegative.
-/
theorem backwardQRem_nonneg {P π_step : ℕ → ℕ → ℝ}
    (hP : ∀ t s, 0 ≤ P t s) (hπ : ∀ t s, 0 ≤ π_step t s) (n r i : ℕ) :
    0 ≤ backwardQRem P π_step n r i := by
  induction r generalizing i with
  | zero => exact hP i n
  | succ r ih =>
    rw [backwardQRem_succ]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (mul_nonneg (hP i s) (ih (s + 1))) (hπ i s)

/-- Strict positivity of `backwardQRem` whenever `P` and `π_step` are positive and `i + r ≤ n`. -/
theorem backwardQRem_pos {P π_step : ℕ → ℕ → ℝ}
    (hP : ∀ t s, 0 < P t s) (hπ : ∀ t s, 0 < π_step t s) {n r i : ℕ} (hir : i + r ≤ n) :
    0 < backwardQRem P π_step n r i := by
  induction r generalizing i with
  | zero => exact hP i n
  | succ r ih =>
    rw [backwardQRem_succ]
    refine Finset.sum_pos (fun s hs ↦ ?_) ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hs_le : s ≤ n - (r + 1) := (Finset.mem_Icc.mp hs).2
    exact mul_pos (mul_pos (hP i s) (ih (by omega))) (hπ i s)

/-- Strict positivity of `backwardQ0` whenever `P`, `π_init`, and `π_step` are positive and
`k < n`. -/
theorem backwardQ0_pos {P : ℕ → ℕ → ℝ} {π_init : ℕ → ℝ} {π_step : ℕ → ℕ → ℝ}
    (hP : ∀ t s, 0 < P t s) (hπ₀ : ∀ s, 0 < π_init s) (hπ : ∀ t s, 0 < π_step t s)
    {n k : ℕ} (hkn : k < n) :
    0 < backwardQ0 P π_init π_step n k := by
  cases k with
  | zero => rw [backwardQ0_zero]; exact hP 1 n
  | succ r =>
    rw [backwardQ0_of_ne_zero P π_init π_step n (Nat.succ_ne_zero r)]
    refine Finset.sum_pos (fun s hs ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hs_le : s ≤ n - (r + 1) := (Finset.mem_Icc.mp hs).2
    have hsub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
    rw [backwardQ_def, hsub]
    exact mul_pos (mul_pos (hP 1 s) (backwardQRem_pos hP hπ (by omega))) (hπ₀ s)

end BackwardRecursion

/-! ### 4. Conditional Posteriors and Joint Posterior Factorization -/

section ConditionalPosteriors

/-- Conditional posterior probability `Pr(τ_1 | y_{1:n}, k)` for the first change point `τ₁`. -/
@[expose] noncomputable def condPostFirst (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ)
    (n k τ₁ : ℕ) : ℝ :=
  P 1 τ₁ * backwardQ P π_step n k 1 (τ₁ + 1) * π_init τ₁ / backwardQ0 P π_init π_step n k

/-- Definitional unfolding of `ChangePoint.condPostFirst`. -/
lemma condPostFirst_def (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ)
    (n k τ₁ : ℕ) :
    condPostFirst P π_init π_step n k τ₁ =
      P 1 τ₁ * backwardQ P π_step n k 1 (τ₁ + 1) * π_init τ₁ /
        backwardQ0 P π_init π_step n k := rfl

/-- Conditional posterior probability `Pr(τ_j | τ_{j-1}, y_{1:n}, k)` for the `j`-th change point
`τ_curr` given the previous change point `τ_prev`. -/
@[expose] noncomputable def condPostNext (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ)
    (n k j τ_prev τ_curr : ℕ) : ℝ :=
  P (τ_prev + 1) τ_curr * backwardQ P π_step n k j (τ_curr + 1) *
      π_step (τ_prev + 1) τ_curr /
    backwardQ P π_step n k (j - 1) (τ_prev + 1)

/-- Definitional unfolding of `ChangePoint.condPostNext`. -/
lemma condPostNext_def (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ)
    (n k j τ_prev τ_curr : ℕ) :
    condPostNext P π_step n k j τ_prev τ_curr =
      P (τ_prev + 1) τ_curr * backwardQ P π_step n k j (τ_curr + 1) *
          π_step (τ_prev + 1) τ_curr /
        backwardQ P π_step n k (j - 1) (τ_prev + 1) := rfl

/-- Exact normalization of `condPostFirst`: for `1 ≤ k` and nonzero normalizing constant
`backwardQ0`, the conditional probabilities of `τ₁` over `Icc 1 (n - k)` sum to `1`. -/
theorem sum_condPostFirst_eq_one (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ)
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (hQ0 : backwardQ0 P π_init π_step n k ≠ 0) :
    ∑ τ₁ ∈ Finset.Icc 1 (n - k), condPostFirst P π_init π_step n k τ₁ = 1 := by
  simp_rw [condPostFirst_def]
  rw [← Finset.sum_div, ← backwardQ0_of_ne_zero P π_init π_step n (by omega), div_self hQ0]

/-- Exact normalization of `condPostNext`: for `2 ≤ j ≤ k` and nonzero denominator
`backwardQ P π_step n k (j - 1) (τ_prev + 1)`, the conditional probabilities of `τ_j` over
`Icc (τ_prev + 1) (n - (k - (j - 1)))` sum to `1`. -/
theorem sum_condPostNext_eq_one (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ)
    (n : ℕ) {k j : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) (τ_prev : ℕ)
    (hQ : backwardQ P π_step n k (j - 1) (τ_prev + 1) ≠ 0) :
    ∑ τ_j ∈ Finset.Icc (τ_prev + 1) (n - (k - (j - 1))),
      condPostNext P π_step n k j τ_prev τ_j = 1 := by
  simp_rw [condPostNext_def]
  rw [← Finset.sum_div]
  have hstep := backwardQ_step P π_step n (k := k) (j := j - 1) (by omega) (τ_prev + 1)
  have hj1 : j - 1 + 1 = j := by omega
  rw [hj1] at hstep
  rw [← hstep, div_self hQ]

/-- Recursive product of conditional posteriors `condPostNext` along the tail of a change point
chain, starting at change point index `j` after previous change point `τ_prev`. -/
@[expose] noncomputable def condPostTailProd (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n k : ℕ) :
    ℕ → ℕ → List ℕ → ℝ
  | _, _, [] => 1
  | j, τ_prev, τ_curr :: rest =>
    condPostNext P π_step n k j τ_prev τ_curr * condPostTailProd P π_step n k (j + 1) τ_curr rest

@[simp, grind =]
lemma condPostTailProd_nil (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n k j τ_prev : ℕ) :
    condPostTailProd P π_step n k j τ_prev [] = 1 := rfl

@[simp, grind =]
lemma condPostTailProd_cons (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n k j τ_prev τ_curr : ℕ)
    (rest : List ℕ) :
    condPostTailProd P π_step n k j τ_prev (τ_curr :: rest) =
      condPostNext P π_step n k j τ_prev τ_curr *
        condPostTailProd P π_step n k (j + 1) τ_curr rest := rfl

/-- Factorized joint posterior `Pr(τ_1, ..., τ_k | y_{1:n}, k)` formed by multiplying
`condPostFirst τ₁` by the sequential conditionals `condPostNext j τ_{j-1} τ_j` for `j = 2, ..., k`.
On the empty chain (`k = 0`), it returns `1`. -/
@[expose]
noncomputable def jointPostFactorized (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ)
    (n k : ℕ) : List ℕ → ℝ
  | [] => 1
  | τ₁ :: rest =>
    condPostFirst P π_init π_step n k τ₁ * condPostTailProd P π_step n k 2 τ₁ rest

@[simp, grind =]
lemma jointPostFactorized_nil (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ)
    (n k : ℕ) :
    jointPostFactorized P π_init π_step n k [] = 1 := rfl

@[simp, grind =]
lemma jointPostFactorized_cons (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ)
    (n k τ₁ : ℕ) (rest : List ℕ) :
    jointPostFactorized P π_init π_step n k (τ₁ :: rest) =
      condPostFirst P π_init π_step n k τ₁ * condPostTailProd P π_step n k 2 τ₁ rest := rfl

/-- Recursive sum of logarithms of conditional posteriors `condPostNext` along the tail of a change
point chain. -/
@[expose] noncomputable def logCondPostTailSum (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n k : ℕ) :
    ℕ → ℕ → List ℕ → ℝ
  | _, _, [] => 0
  | j, τ_prev, τ_curr :: rest =>
    Real.log (condPostNext P π_step n k j τ_prev τ_curr) +
      logCondPostTailSum P π_step n k (j + 1) τ_curr rest

@[simp, grind =]
lemma logCondPostTailSum_nil (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n k j τ_prev : ℕ) :
    logCondPostTailSum P π_step n k j τ_prev [] = 0 := rfl

@[simp, grind =]
lemma logCondPostTailSum_cons (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ) (n k j τ_prev τ_curr : ℕ)
    (rest : List ℕ) :
    logCondPostTailSum P π_step n k j τ_prev (τ_curr :: rest) =
      Real.log (condPostNext P π_step n k j τ_prev τ_curr) +
        logCondPostTailSum P π_step n k (j + 1) τ_curr rest := rfl

/-- Sum of log conditional posteriors for a change point chain `L`. -/
@[expose] noncomputable def logJointPostSum (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ)
    (n k : ℕ) : List ℕ → ℝ
  | [] => 0
  | τ₁ :: rest =>
    Real.log (condPostFirst P π_init π_step n k τ₁) +
      logCondPostTailSum P π_step n k 2 τ₁ rest

@[simp, grind =]
lemma logJointPostSum_nil (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ)
    (n k : ℕ) :
    logJointPostSum P π_init π_step n k [] = 0 := rfl

@[simp, grind =]
lemma logJointPostSum_cons (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ)
    (n k τ₁ : ℕ) (rest : List ℕ) :
    logJointPostSum P π_init π_step n k (τ₁ :: rest) =
      Real.log (condPostFirst P π_init π_step n k τ₁) +
        logCondPostTailSum P π_step n k 2 τ₁ rest := rfl

private lemma validChains_cons_destruct {i n s : ℕ} {rest : List ℕ}
    (hmem : (s :: rest) ∈ validChains i n (rest.length + 1)) (hi : 1 ≤ i) :
    i ≤ s ∧ s + 1 + rest.length ≤ n ∧ rest ∈ validChains (s + 1) n rest.length := by
  simp only [validChains_succ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hmem
  rcases hmem with ⟨s', ⟨his', hs'n⟩, rest', hrest', hEq⟩
  rcases List.cons.inj hEq with ⟨rfl, rfl⟩
  exact ⟨his', by omega, hrest'⟩

private lemma validChains_cons_len {i n k s : ℕ} {rest : List ℕ}
    (hmem : (s :: rest) ∈ validChains i n k) (hi : 1 ≤ i) : k = rest.length + 1 := by
  have hlen := ((mem_validChains_iff hi).mp hmem).1
  simpa using hlen.symm

private lemma condPostTailProd_eq_chainWeightFrom_div (P : ℕ → ℕ → ℝ) (π_step : ℕ → ℕ → ℝ)
    (n k : ℕ) :
    ∀ (rest : List ℕ) (j τ_prev : ℕ),
      2 ≤ j →
      j + rest.length = k + 1 →
      (∀ m i, 1 ≤ m → m ≤ k → i + (k - m) ≤ n → backwardQ P π_step n k m i ≠ 0) →
      rest ∈ validChains (τ_prev + 1) n rest.length →
      τ_prev + 1 ≤ n →
      condPostTailProd P π_step n k j τ_prev rest =
        chainWeightFrom P π_step n (τ_prev + 1) rest /
          backwardQ P π_step n k (j - 1) (τ_prev + 1)
  | [], j, τ_prev, hj, hlen, hQ, _, hle => by
    have hj_eq : j - 1 = k := by simp at hlen; omega
    rw [condPostTailProd_nil, chainWeightFrom_nil, hj_eq]
    have hne : backwardQ P π_step n k k (τ_prev + 1) ≠ 0 :=
      hQ k (τ_prev + 1) (by simp at hlen; omega) le_rfl (by omega)
    rw [backwardQ_self] at hne ⊢
    exact (div_self hne).symm
  | τ_curr :: rest, j, τ_prev, hj, hlen, hQ, hmem, _ => by
    rcases validChains_cons_destruct hmem (Nat.succ_pos _) with ⟨_, hcurr_le, hrest_mem⟩
    have hQcurr : backwardQ P π_step n k j (τ_curr + 1) ≠ 0 :=
      hQ j (τ_curr + 1) (by omega) (by simp at hlen; omega) (by simp at hlen; omega)
    have hih := condPostTailProd_eq_chainWeightFrom_div P π_step n k rest (j + 1) τ_curr
      (by omega) (by simp at hlen ⊢; omega) hQ hrest_mem (by omega)
    rw [Nat.add_sub_cancel] at hih
    rw [condPostTailProd_cons, hih, condPostNext_def, chainWeightFrom_cons]
    field_simp [hQcurr]

/-- Exact telescoping factorization of the joint posterior: for any valid `k`-chain
`L ∈ validChains 1 n k` with nonzero backward normalizing quantities, the product of conditional
posteriors `jointPostFactorized P π_init π_step n k L` equals the global posterior
`chainWeight P π_init π_step n L / backwardQ0 P π_init π_step n k`. -/
theorem jointPostFactorized_eq_chainWeight_div_backwardQ0 (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ)
    (π_step : ℕ → ℕ → ℝ) {n k : ℕ} {L : List ℕ} (hL : L ∈ validChains 1 n k)
    (hQ0 : backwardQ0 P π_init π_step n k ≠ 0)
    (hQ : ∀ m i, 1 ≤ m → m ≤ k → i + (k - m) ≤ n → backwardQ P π_step n k m i ≠ 0) :
    jointPostFactorized P π_init π_step n k L =
      chainWeight P π_init π_step n L / backwardQ0 P π_init π_step n k := by
  cases L with
  | nil =>
    have hk0 : k = 0 := by simpa using ((mem_validChains_iff le_rfl).mp hL).1.symm
    subst hk0
    rw [jointPostFactorized_nil, chainWeight_nil, backwardQ0_zero]
    rw [backwardQ0_zero] at hQ0
    exact (div_self hQ0).symm
  | cons τ₁ rest =>
    have hk : k = rest.length + 1 := validChains_cons_len hL le_rfl
    subst hk
    rcases validChains_cons_destruct hL le_rfl with ⟨_, hτ₁_le, hrest_mem⟩
    have hQ1 : backwardQ P π_step n (rest.length + 1) 1 (τ₁ + 1) ≠ 0 :=
      hQ 1 (τ₁ + 1) le_rfl (Nat.succ_pos _) (by omega)
    have htail := condPostTailProd_eq_chainWeightFrom_div P π_step n (rest.length + 1) rest 2 τ₁
      le_rfl (by omega) hQ hrest_mem (by omega)
    rw [jointPostFactorized_cons, htail, condPostFirst_def, chainWeight_cons]
    change _ / _ * (_ / backwardQ P π_step n (rest.length + 1) 1 (τ₁ + 1)) = _
    field_simp [hQ1, hQ0]

/-- Normalization of the factorized joint posterior over all valid `k`-element change point chains
in `[1, n - 1]`: the sum of `jointPostFactorized` over `validChains 1 n k` equals `1`. -/
theorem sum_jointPost_eq_one (P : ℕ → ℕ → ℝ) (π_init : ℕ → ℝ) (π_step : ℕ → ℕ → ℝ)
    {n k : ℕ} (hQ0 : backwardQ0 P π_init π_step n k ≠ 0)
    (hQ : ∀ m i, 1 ≤ m → m ≤ k → i + (k - m) ≤ n → backwardQ P π_step n k m i ≠ 0) :
    ∑ L ∈ validChains 1 n k, jointPostFactorized P π_init π_step n k L = 1 := by
  have hcongr : ∀ L ∈ validChains 1 n k,
      jointPostFactorized P π_init π_step n k L =
        chainWeight P π_init π_step n L / backwardQ0 P π_init π_step n k :=
    fun L hL ↦ jointPostFactorized_eq_chainWeight_div_backwardQ0 P π_init π_step hL hQ0 hQ
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div, ← backwardQ0_eq_sum_validChains,
    div_self hQ0]

private lemma condPostTailProd_pos_and_log {P π_step : ℕ → ℕ → ℝ} (n k : ℕ)
    (hP : ∀ t s, 0 < P t s) (hπ : ∀ t s, 0 < π_step t s) :
    ∀ (rest : List ℕ) (j τ_prev : ℕ),
      2 ≤ j →
      j + rest.length = k + 1 →
      rest ∈ validChains (τ_prev + 1) n rest.length →
      τ_prev + 1 ≤ n →
      0 < condPostTailProd P π_step n k j τ_prev rest ∧
        Real.log (condPostTailProd P π_step n k j τ_prev rest) =
          logCondPostTailSum P π_step n k j τ_prev rest
  | [], _, _, _, _, _, _ => by simp
  | τ_curr :: rest, j, τ_prev, hj, hlen, hmem, _ => by
    rcases validChains_cons_destruct hmem (Nat.succ_pos _) with ⟨hprev_le_curr, hcurr_le, hrest_mem⟩
    have hnext_pos : 0 < condPostNext P π_step n k j τ_prev τ_curr := by
      rw [condPostNext_def]
      refine div_pos (mul_pos (mul_pos (hP _ _) ?_) (hπ _ _)) ?_
      · exact backwardQRem_pos hP hπ (by simp at hlen; omega)
      · exact backwardQRem_pos hP hπ (by simp at hlen; omega)
    rcases condPostTailProd_pos_and_log n k hP hπ rest (j + 1) τ_curr
      (by omega) (by simp at hlen; omega) hrest_mem (by omega) with ⟨htail_pos, htail_log⟩
    refine ⟨mul_pos hnext_pos htail_pos, ?_⟩
    rw [condPostTailProd_cons, logCondPostTailSum_cons,
      Real.log_mul hnext_pos.ne' htail_pos.ne', htail_log]

/-- Log-posterior sum identity: for strictly positive segment likelihoods and priors, the natural
logarithm of the factorized joint posterior equals the sum of logarithms of the conditional
posteriors along any valid change point chain `L ∈ validChains 1 n k`. -/
theorem log_jointPostFactorized_eq_sum_log {P : ℕ → ℕ → ℝ} {π_init : ℕ → ℝ}
    {π_step : ℕ → ℕ → ℝ} (hP : ∀ t s, 0 < P t s) (hπ₀ : ∀ s, 0 < π_init s)
    (hπ : ∀ t s, 0 < π_step t s) {n k : ℕ} {L : List ℕ} (hL : L ∈ validChains 1 n k) :
    Real.log (jointPostFactorized P π_init π_step n k L) =
      logJointPostSum P π_init π_step n k L := by
  cases L with
  | nil => simp
  | cons τ₁ rest =>
    have hk : k = rest.length + 1 := validChains_cons_len hL le_rfl
    subst hk
    rcases validChains_cons_destruct hL le_rfl with ⟨hτ₁_ge, hτ₁_le, hrest_mem⟩
    have hfirst_pos : 0 < condPostFirst P π_init π_step n (rest.length + 1) τ₁ := by
      rw [condPostFirst_def]
      refine div_pos ?_ (backwardQ0_pos hP hπ₀ hπ (by omega))
      exact mul_pos (mul_pos (hP 1 τ₁) (backwardQRem_pos hP hπ (by omega))) (hπ₀ τ₁)
    rcases condPostTailProd_pos_and_log n (rest.length + 1) hP hπ rest 2 τ₁
      le_rfl (by omega) hrest_mem (by omega) with ⟨htail_pos, htail_log⟩
    rw [jointPostFactorized_cons, logJointPostSum_cons,
      Real.log_mul hfirst_pos.ne' htail_pos.ne', htail_log]

end ConditionalPosteriors

/-! ### 5. Geometric Tail Truncation Bound and Source Discrepancy Counterexamples -/

section TruncationAndErrata

private lemma geom_tail_le {a : ℕ → ℝ} {k m : ℕ} {r : ℝ}
    (hr₀ : 0 ≤ r) (hdecay : ∀ s, k ≤ s → s < m → a (s + 1) ≤ r * a s) :
    ∀ d, k + d ≤ m → a (k + d) ≤ r ^ d * a k
  | 0, _ => by simp
  | d + 1, hle => by
    calc
      a (k + (d + 1)) = a (k + d + 1) := by ring_nf
      _ ≤ r * a (k + d) := hdecay (k + d) (by omega) (by omega)
      _ ≤ r * (r ^ d * a k) :=
        mul_le_mul_of_nonneg_left (geom_tail_le hr₀ hdecay d (by omega)) hr₀
      _ = r ^ (d + 1) * a k := by ring

/-- Quantitative truncation error bound for backward-recursion sums (non-strict form for
`0 ≤ r < 1`): if the nonnegative summands `a` satisfy geometric decay `a (s + 1) ≤ r * a s` with
`0 ≤ r < 1` beyond `k ∈ [t, m]` and `a k / (∑ s ∈ Icc t k, a s) ≤ ε` (with positive prefix sum),
then the relative tail error of truncating `∑ s ∈ Icc t m, a s` at `k` is at most
`(r / (1 - r)) * ε`. -/
theorem truncation_tail_bound_le {a : ℕ → ℝ} {t k m : ℕ} {r ε : ℝ}
    (ha : ∀ s, 0 ≤ a s) (htk : t ≤ k) (hkm : k ≤ m)
    (hprefix : 0 < ∑ s ∈ Finset.Icc t k, a s)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hdecay : ∀ s, k ≤ s → s < m → a (s + 1) ≤ r * a s)
    (hstop : a k / (∑ s ∈ Finset.Icc t k, a s) ≤ ε) :
    (∑ s ∈ Finset.Icc (k + 1) m, a s) / (∑ s ∈ Finset.Icc t m, a s) ≤ (r / (1 - r)) * ε := by
  set S_pre : ℝ := ∑ s ∈ Finset.Icc t k, a s
  set S_tail : ℝ := ∑ s ∈ Finset.Icc (k + 1) m, a s
  set S_all : ℝ := ∑ s ∈ Finset.Icc t m, a s
  have hsplit : S_all = S_pre + S_tail := by
    have hunion : Finset.Icc t m = Finset.Icc t k ∪ Finset.Icc (k + 1) m := by
      ext s; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc t k) (Finset.Icc (k + 1) m) :=
      Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
        have h1 := (Finset.mem_Icc.mp hs₁).2; have h2 := (Finset.mem_Icc.mp hs₂).1; omega
    rw [show S_all = ∑ s ∈ Finset.Icc t m, a s from rfl, hunion, Finset.sum_union hdisj]
  have htail_nonneg : 0 ≤ S_tail := Finset.sum_nonneg fun s _ ↦ ha s
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have htail_le : S_tail ≤ (r / (1 - r)) * a k := by
    have hreindex : S_tail = ∑ d ∈ Finset.range (m - k), a (k + (d + 1)) := by
      refine Finset.sum_bij (fun s _ ↦ s - (k + 1))
        (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
        (fun s₁ hs₁ s₂ hs₂ h ↦ by
          have := Finset.mem_Icc.mp hs₁; have := Finset.mem_Icc.mp hs₂; omega)
        (fun d hd ↦ ⟨k + d + 1, Finset.mem_Icc.mpr ⟨by omega, by
          have := Finset.mem_range.mp hd; omega⟩, by omega⟩)
        (fun s hs ↦ by congr 1; have := Finset.mem_Icc.mp hs; omega)
    have hsum_le : ∑ d ∈ Finset.range (m - k), a (k + (d + 1)) ≤
        ∑ d ∈ Finset.range (m - k), (r ^ (d + 1) * a k) :=
      Finset.sum_le_sum fun d hd ↦
        geom_tail_le hr₀ hdecay (d + 1) (by have := Finset.mem_range.mp hd; omega)
    have hgeom_sum : ∑ d ∈ Finset.range (m - k), r ^ (d + 1) ≤ r / (1 - r) := by
      have hfactor : ∑ d ∈ Finset.range (m - k), r ^ (d + 1) =
          r * ∑ d ∈ Finset.range (m - k), r ^ d := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor, geom_sum_eq hr₁.ne]
      have hr_pow : 0 ≤ r ^ (m - k) := pow_nonneg hr₀ _
      have hrewrite : (r ^ (m - k) - 1) / (r - 1) = (1 - r ^ (m - k)) / (1 - r) := by
        field_simp [h1r.ne', sub_ne_zero.mpr hr₁.ne]; ring
      rw [hrewrite, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) h1r.le
    calc
      S_tail = ∑ d ∈ Finset.range (m - k), a (k + (d + 1)) := hreindex
      _ ≤ ∑ d ∈ Finset.range (m - k), (r ^ (d + 1) * a k) := hsum_le
      _ = (∑ d ∈ Finset.range (m - k), r ^ (d + 1)) * a k := (Finset.sum_mul _ _ _).symm
      _ ≤ (r / (1 - r)) * a k := mul_le_mul_of_nonneg_right hgeom_sum (ha k)
  calc
    S_tail / S_all ≤ S_tail / S_pre :=
      div_le_div_of_nonneg_left htail_nonneg hprefix (by linarith)
    _ ≤ ((r / (1 - r)) * a k) / S_pre :=
      div_le_div_of_nonneg_right htail_le hprefix.le
    _ = (r / (1 - r)) * (a k / S_pre) := by ring
    _ ≤ (r / (1 - r)) * ε := mul_le_mul_of_nonneg_left hstop (div_nonneg hr₀ h1r.le)

/-- Strict quantitative truncation error bound for backward-recursion sums: if the nonnegative
summands `a` satisfy geometric decay `a (s + 1) ≤ r * a s` with `0 < r < 1` beyond `k ∈ [t, m]`
and `a k / (∑ s ∈ Icc t k, a s) < ε` (with positive prefix sum), then the relative tail error of
truncating `∑ s ∈ Icc t m, a s` at `k` is strictly less than `(r / (1 - r)) * ε`. -/
theorem truncation_tail_bound {a : ℕ → ℝ} {t k m : ℕ} {r ε : ℝ}
    (ha : ∀ s, 0 ≤ a s) (htk : t ≤ k) (hkm : k ≤ m)
    (hprefix : 0 < ∑ s ∈ Finset.Icc t k, a s)
    (hr₀ : 0 < r) (hr₁ : r < 1)
    (hdecay : ∀ s, k ≤ s → s < m → a (s + 1) ≤ r * a s)
    (hstop : a k / (∑ s ∈ Finset.Icc t k, a s) < ε) :
    (∑ s ∈ Finset.Icc (k + 1) m, a s) / (∑ s ∈ Finset.Icc t m, a s) < (r / (1 - r)) * ε :=
  lt_of_le_of_lt (truncation_tail_bound_le ha htk hkm hprefix hr₀.le hr₁ hdecay le_rfl)
    (mul_lt_mul_of_pos_left hstop (div_pos hr₀ (sub_pos.mpr hr₁)))

/-- Counterexample showing that omitting the initial prior factor `π_k(s)` from the normalizing sum
while retaining the constant prior `1 / n` in the numerator yields single-change-point (`k = 1`)
posterior weights summing to `1 / n ≠ 1` for every `n ≥ 2` and all positive segment likelihoods
`P`. -/
theorem erratum_Q1_missing_prior_breaks_normalization {P : ℕ → ℕ → ℝ}
    (hP : ∀ t s, 0 < P t s) {n : ℕ} (hn : 2 ≤ n) :
    let Q1_unweighted : ℝ := ∑ s ∈ Finset.Icc 1 (n - 1), P 1 s * P (s + 1) n
    (∑ τ₁ ∈ Finset.Icc 1 (n - 1), (P 1 τ₁ * P (τ₁ + 1) n * (1 / (n : ℝ))) / Q1_unweighted) =
        1 / (n : ℝ) ∧
      (∑ τ₁ ∈ Finset.Icc 1 (n - 1), (P 1 τ₁ * P (τ₁ + 1) n * (1 / (n : ℝ))) / Q1_unweighted) ≠
        1 := by
  intro Q1_unweighted
  have hQ1_pos : 0 < Q1_unweighted := Finset.sum_pos
    (fun s _ ↦ mul_pos (hP 1 s) (hP (s + 1) n)) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hsum :
      (∑ τ₁ ∈ Finset.Icc 1 (n - 1), (P 1 τ₁ * P (τ₁ + 1) n * (1 / (n : ℝ))) / Q1_unweighted) =
        1 / (n : ℝ) := by
    rw [← Finset.sum_div, ← Finset.sum_mul]; field_simp [hQ1_pos.ne']; rfl
  refine ⟨hsum, ?_⟩
  rw [hsum]
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  intro hEq
  have h1 : (1 : ℝ) = (n : ℝ) := (div_eq_one_iff_eq (by linarith : (n : ℝ) ≠ 0)).mp hEq
  linarith

/-- Counterexample showing that evaluating the conditional posterior denominator at `τ_{j-1}`
rather than `τ_{j-1} + 1` breaks normalization: with `n = 4`, `k = 2`, `j = 2`, `τ₁ = 1`, positive
likelihoods `P t s = 1`, and constant step prior `π_step t s = 1 / 4`, the conditional ratios over
`τ₂ ∈ {2, 3}` sum to `2 / 3 < 1`. -/
theorem erratum_posteriour_tau_j_index_shift :
    let P : ℕ → ℕ → ℝ := fun _ _ ↦ 1
    let π_step : ℕ → ℕ → ℝ := fun _ _ ↦ 1 / 4
    (∑ τ₂ ∈ Finset.Icc 2 3,
      P 2 τ₂ * backwardQ P π_step 4 2 2 (τ₂ + 1) * π_step 2 τ₂ /
        backwardQ P π_step 4 2 1 1) = 2 / 3 ∧
      (∑ τ₂ ∈ Finset.Icc 2 3,
        P 2 τ₂ * backwardQ P π_step 4 2 2 (τ₂ + 1) * π_step 2 τ₂ /
          backwardQ P π_step 4 2 1 1) < 1 := by
  intro P π_step
  have hQ11 : backwardQ P π_step 4 2 1 1 = 3 / 4 := by
    simp [backwardQ, backwardQRem, P, π_step]; norm_num
  have hval :
      (∑ τ₂ ∈ Finset.Icc 2 3,
        P 2 τ₂ * backwardQ P π_step 4 2 2 (τ₂ + 1) * π_step 2 τ₂ /
          backwardQ P π_step 4 2 1 1) = 2 / 3 := by
    rw [hQ11]; simp [backwardQ, P, π_step]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end TruncationAndErrata

end ChangePoint

end Papers.arxiv_2106_09691
