module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Lanchier, Axel La Salle, "First and
   second moments of the size distribution of bond percolation clusters on regular graphs",
   arXiv:2111.01982, https://arxiv.org/abs/2111.01982. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import Mathlib.Probability.Distributions.Binomial

import TauCeti.Probability.Moments.ConvolutionPower

/-!
# Two-Stage Branching Process Moments

This module formalizes the two-stage Galton–Watson branching process $(X_n)_{n \ge 0}$ and the
exact first and second moments of its cumulative total progeny $\bar X_R = \sum_{n=0}^R X_n$ up
to generation $R$:

1. **Two-stage branching process on Ulam–Harris trees**:
   `Papers.arxiv_2111_01982.branchingMeasure` assigns root offspring law $\mathrm{Bin}(D, p)$
   and subsequent offspring law $\mathrm{Bin}(D - 1, p)$ on $\mathrm{List}\;\mathbb{N} \to
   \mathbb{N}$, with generation sizes `Papers.arxiv_2111_01982.branchingGen` and cumulative
   total progeny `Papers.arxiv_2111_01982.branchingTotalProgeny`.
2. **Binomial first and second moments**:
   `Papers.arxiv_2111_01982.integral_natCast_binomial` and
   `Papers.arxiv_2111_01982.integral_sq_binomial`.
3. **Exact first and second moments of total progeny**:
   moment integrability `Papers.arxiv_2111_01982.integrable_branchingTotalProgeny_pow`,
   finite-sum formulas `Papers.arxiv_2111_01982.integral_branchingTotalProgeny_sum` and
   `Papers.arxiv_2111_01982.integral_branchingTotalProgeny_sq_sum`, non-critical rational closed
   forms `Papers.arxiv_2111_01982.integral_branchingTotalProgeny` and
   `Papers.arxiv_2111_01982.integral_branchingTotalProgeny_sq` for $\nu = (D - 1) p \ne 1$, and
   critical closed forms `Papers.arxiv_2111_01982.integral_branchingTotalProgeny_of_nu_eq_one`
   and `Papers.arxiv_2111_01982.integral_branchingTotalProgeny_sq_of_nu_eq_one` for $\nu = 1$.

## Main declarations

- `Papers.arxiv_2111_01982.branchingMeasure`, `Papers.arxiv_2111_01982.branchingMeasure_def`,
  `Papers.arxiv_2111_01982.instIsProbabilityMeasureBranchingMeasure`: two-stage Galton–Watson
  product measure on $\mathrm{List}\;\mathbb{N} \to \mathbb{N}$.
- `Papers.arxiv_2111_01982.branchingGen`, `Papers.arxiv_2111_01982.branchingGen_def`,
  `Papers.arxiv_2111_01982.branchingGen_zero`,
  `Papers.arxiv_2111_01982.measurable_branchingGen`: generation-$n$ population size $X_n$.
- `Papers.arxiv_2111_01982.branchingTotalProgeny`,
  `Papers.arxiv_2111_01982.branchingTotalProgeny_def`,
  `Papers.arxiv_2111_01982.branchingTotalProgeny_eq_sum`,
  `Papers.arxiv_2111_01982.measurable_branchingTotalProgeny`: cumulative population size
  $\bar X_R$ up to generation $R$.
- `Papers.arxiv_2111_01982.integral_natCast_binomial`,
  `Papers.arxiv_2111_01982.integral_sq_binomial`: first and second moments of
  $\mathrm{Bin}(n, p)$.
- `Papers.arxiv_2111_01982.integrable_branchingTotalProgeny_pow`,
  `Papers.arxiv_2111_01982.integral_branchingTotalProgeny_sum`,
  `Papers.arxiv_2111_01982.integral_branchingTotalProgeny_sq_sum`,
  `Papers.arxiv_2111_01982.integral_branchingTotalProgeny`,
  `Papers.arxiv_2111_01982.integral_branchingTotalProgeny_sq`,
  `Papers.arxiv_2111_01982.integral_branchingTotalProgeny_of_nu_eq_one`,
  `Papers.arxiv_2111_01982.integral_branchingTotalProgeny_sq_of_nu_eq_one`: moment integrability,
  sum expansions, and closed-form first and second moments of $\bar X_R$.

## Source correspondence

- `lanchier_lasalle.tex` (`arXiv:2111.01982`),
  `\label{sec:branching}`:
  - Two-stage branching process $(X_n)$ and $\bar X_R$:
    `Papers.arxiv_2111_01982.branchingMeasure`, `Papers.arxiv_2111_01982.branchingGen`,
    `Papers.arxiv_2111_01982.branchingTotalProgeny`.
  - `\label{lem:branching-first}`:
    `Papers.arxiv_2111_01982.integral_branchingTotalProgeny_sum`,
    `Papers.arxiv_2111_01982.integral_branchingTotalProgeny`,
    `Papers.arxiv_2111_01982.integral_branchingTotalProgeny_of_nu_eq_one`.
  - `\label{lem:branching-second}`:
    `Papers.arxiv_2111_01982.integral_branchingTotalProgeny_sq_sum`,
    `Papers.arxiv_2111_01982.integral_branchingTotalProgeny_sq`,
    `Papers.arxiv_2111_01982.integral_branchingTotalProgeny_sq_of_nu_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2111_01982

/-! ### 1. Two-stage branching process definitions and measurability -/

section ProcessDefinitions

/-- Two-stage Galton–Watson probability measure on `List ℕ → ℕ` with root offspring law
$\mathrm{Bin}(D, p)$ and non-root offspring law $\mathrm{Bin}(D - 1, p)$. -/
def branchingMeasure (D : ℕ) (p : unitInterval) : Measure (List ℕ → ℕ) :=
  ProbabilityTheory.gwTwoStageTreeMeasure
    (ProbabilityTheory.binomial D p) (ProbabilityTheory.binomial (D - 1) p)

/-- Definitional unfolding of `Papers.arxiv_2111_01982.branchingMeasure`. -/
theorem branchingMeasure_def (D : ℕ) (p : unitInterval) :
    branchingMeasure D p = ProbabilityTheory.gwTwoStageTreeMeasure
      (ProbabilityTheory.binomial D p) (ProbabilityTheory.binomial (D - 1) p) := rfl

/-- `Papers.arxiv_2111_01982.branchingMeasure` is a probability measure on `List ℕ → ℕ`. -/
instance instIsProbabilityMeasureBranchingMeasure (D : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (branchingMeasure D p) := by
  rw [branchingMeasure_def]
  infer_instance

/-- Number of individuals $X_n(\omega)$ in generation $n$ of the branching process. -/
def branchingGen (ω : List ℕ → ℕ) (n : ℕ) : ℕ :=
  ProbabilityTheory.ulamHarrisGenSize ω n

/-- Definitional unfolding of `Papers.arxiv_2111_01982.branchingGen`. -/
theorem branchingGen_def (ω : List ℕ → ℕ) (n : ℕ) :
    branchingGen ω n = ProbabilityTheory.ulamHarrisGenSize ω n := rfl

/-- At generation $n = 0$, the population size $X_0(\omega)$ equals $1$. -/
@[simp, grind =]
theorem branchingGen_zero (ω : List ℕ → ℕ) : branchingGen ω 0 = 1 := rfl

/-- Product measurability of `Papers.arxiv_2111_01982.branchingGen` $(\cdot)\;n$ on
`List ℕ → ℕ`. -/
@[fun_prop]
theorem measurable_branchingGen (n : ℕ) :
    Measurable (fun ω : List ℕ → ℕ ↦ branchingGen ω n) :=
  ProbabilityTheory.measurable_ulamHarrisGenSize n

/-- Cumulative number of individuals $\bar X_R(\omega) = \sum_{n=0}^R X_n(\omega)$ up to
generation $R$. -/
def branchingTotalProgeny (ω : List ℕ → ℕ) (R : ℕ) : ℕ :=
  ProbabilityTheory.ulamHarrisBallSize ω R

/-- Definitional unfolding of `Papers.arxiv_2111_01982.branchingTotalProgeny`. -/
theorem branchingTotalProgeny_def (ω : List ℕ → ℕ) (R : ℕ) :
    branchingTotalProgeny ω R = ProbabilityTheory.ulamHarrisBallSize ω R := rfl

/-- Cumulative generation-sum expansion
$\bar X_R(\omega) = \sum_{n=0}^R X_n(\omega)$. -/
@[simp, grind =]
theorem branchingTotalProgeny_eq_sum (ω : List ℕ → ℕ) (R : ℕ) :
    branchingTotalProgeny ω R = ∑ n ∈ Finset.range (R + 1), branchingGen ω n :=
  ProbabilityTheory.ulamHarrisBallSize_eq_sum ω R

/-- Product measurability of `Papers.arxiv_2111_01982.branchingTotalProgeny` $(\cdot)\;R$ on
`List ℕ → ℕ`. -/
@[fun_prop]
theorem measurable_branchingTotalProgeny (R : ℕ) :
    Measurable (fun ω : List ℕ → ℕ ↦ branchingTotalProgeny ω R) :=
  ProbabilityTheory.measurable_ulamHarrisBallSize R

end ProcessDefinitions

/-! ### 2. Binomial first and second moments -/

section BinomialMoments

/-- First moment of the binomial distribution $\mathrm{Bin}(n, p)$:
$\int_{\mathbb{N}} k\,\mathrm{d}\mathrm{Bin}(n, p)(k) = n p$. -/
theorem integral_natCast_binomial (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, (k : ℝ) ∂ProbabilityTheory.binomial n p = (n : ℝ) * p := by
  rw [ProbabilityTheory.integral_binomial, ← n.range_succ_eq_Iic]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, smul_eq_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
    have hbin : ∑ k ∈ Finset.range (n + 1),
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (n.choose k : ℝ) = 1 := by
      rw [← add_pow (p : ℝ) (1 - (p : ℝ)) n]
      simp
    have hsum : ∑ k ∈ Finset.range (n + 1),
        ((n + 1).choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (n + 1 - (k + 1)) *
          ((k : ℝ) + 1) =
        (n + 1 : ℝ) * (p : ℝ) *
          ∑ k ∈ Finset.range (n + 1),
            (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (n.choose k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hchoose : ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
          (n + 1 : ℝ) * (n.choose k : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
      calc ((n + 1).choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
            (1 - (p : ℝ)) ^ (n + 1 - (k + 1)) * ((k : ℝ) + 1)
        _ = (((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1)) * (p : ℝ) ^ (k + 1) *
              (1 - (p : ℝ)) ^ (n - k) := by rw [Nat.add_sub_add_right]; ring
        _ = (n + 1 : ℝ) * (n.choose k : ℝ) * ((p : ℝ) * (p : ℝ) ^ k) *
              (1 - (p : ℝ)) ^ (n - k) := by rw [hchoose, pow_succ']
        _ = (n + 1 : ℝ) * (p : ℝ) *
              ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (n.choose k : ℝ)) := by ring
    rw [hsum, hbin, mul_one]

private lemma integral_falling_two_binomial (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂ProbabilityTheory.binomial n p =
      (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 := by
  rw [ProbabilityTheory.integral_binomial, ← n.range_succ_eq_Iic]
  rcases n with _ | _ | n
  · simp
  · simp [Finset.sum_range_succ]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, smul_eq_mul, mul_zero, add_zero, Nat.cast_one, zero_add,
      sub_self, Nat.cast_add]
    have hbin : ∑ k ∈ Finset.range (n + 1),
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (n.choose k : ℝ) = 1 := by
      rw [← add_pow (p : ℝ) (1 - (p : ℝ)) n]
      simp
    have hsum : ∑ k ∈ Finset.range (n + 1),
        ((n + 1 + 1).choose (k + 1 + 1) : ℝ) * (p : ℝ) ^ (k + 1 + 1) *
          (1 - (p : ℝ)) ^ (n + 1 + 1 - (k + 1 + 1)) *
          (((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1 - 1)) =
        (n + 1 + 1 : ℝ) * (n + 1 : ℝ) * (p : ℝ) ^ 2 *
          ∑ k ∈ Finset.range (n + 1),
            (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (n.choose k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : ((n + 1 + 1).choose (k + 1 + 1) : ℝ) * ((k : ℝ) + 1 + 1) =
          (n + 1 + 1 : ℝ) * ((n + 1).choose (k + 1) : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq (n + 1) (k + 1)).symm
      have h2 : ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
          (n + 1 : ℝ) * (n.choose k : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
      have hchoose : ((n + 1 + 1).choose (k + 1 + 1) : ℝ) *
          (((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1 - 1)) =
          (n + 1 + 1 : ℝ) * (n + 1 : ℝ) * (n.choose k : ℝ) := by
        calc ((n + 1 + 1).choose (k + 1 + 1) : ℝ) *
              (((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1 - 1))
          _ = (((n + 1 + 1).choose (k + 1 + 1) : ℝ) * ((k : ℝ) + 1 + 1)) *
                ((k : ℝ) + 1) := by ring
          _ = (n + 1 + 1 : ℝ) * (((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1)) := by
                rw [h1]; ring
          _ = (n + 1 + 1 : ℝ) * (n + 1 : ℝ) * (n.choose k : ℝ) := by
                rw [h2]; ring
      calc ((n + 1 + 1).choose (k + 1 + 1) : ℝ) * (p : ℝ) ^ (k + 1 + 1) *
            (1 - (p : ℝ)) ^ (n + 1 + 1 - (k + 1 + 1)) *
            (((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1 - 1))
        _ = (((n + 1 + 1).choose (k + 1 + 1) : ℝ) *
              (((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1 - 1))) *
              ((p : ℝ) ^ 2 * (p : ℝ) ^ k) * (1 - (p : ℝ)) ^ (n - k) := by
            rw [show n + 1 + 1 - (k + 1 + 1) = n - k by omega,
              show (p : ℝ) ^ (k + 1 + 1) = (p : ℝ) ^ 2 * (p : ℝ) ^ k by ring]
            ring
        _ = (n + 1 + 1 : ℝ) * (n + 1 : ℝ) * (p : ℝ) ^ 2 *
              ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (n.choose k : ℝ)) := by
            rw [hchoose]; ring
    rw [hsum, hbin, mul_one]
    ring

/-- Second moment of the binomial distribution $\mathrm{Bin}(n, p)$:
$\int_{\mathbb{N}} k^2\,\mathrm{d}\mathrm{Bin}(n, p)(k) = n p (1 - p) + (n p)^2$. -/
theorem integral_sq_binomial (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂ProbabilityTheory.binomial n p =
      (n : ℝ) * p * (1 - p) + ((n : ℝ) * p) ^ 2 := by
  have h1 := ProbabilityTheory.integrable_binomial (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1))
    (n := n) (p := p)
  have h2 := ProbabilityTheory.integrable_binomial (fun k : ℕ ↦ (k : ℝ)) (n := n) (p := p)
  rw [show (fun k : ℕ ↦ (k : ℝ) ^ 2) = fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) from
      funext fun k ↦ by ring,
    integral_add h1 h2, integral_falling_two_binomial, integral_natCast_binomial]
  ring

end BinomialMoments

/-! ### 3. Moment integrability and recursive moment formulas -/

section MomentRecursions

/-- Every power $( \bar X_R )^k$ of the cumulative total progeny up to generation $R$ is integrable
under `Papers.arxiv_2111_01982.branchingMeasure` $D\;p$. -/
theorem integrable_branchingTotalProgeny_pow (D : ℕ) (p : unitInterval) (R k : ℕ) :
    Integrable (fun ω ↦ (branchingTotalProgeny ω R : ℝ) ^ k) (branchingMeasure D p) := by
  have hae : ∀ᵐ ω ∂branchingMeasure D p, ∀ u : List ℕ, ω u ≤ D := by
    rw [ae_all_iff]
    intro u
    by_cases hu : u = []
    · subst hu
      have hlaw : HasLaw (fun ω : List ℕ → ℕ ↦ ω []) (ProbabilityTheory.binomial D p)
          (branchingMeasure D p) := by
        rw [branchingMeasure_def]
        exact (ProbabilityTheory.measurePreserving_eval_gwTwoStageTreeMeasure_nil _ _).hasLaw
      exact ProbabilityTheory.ae_le_of_hasLaw_binomial hlaw
    · have hlaw : HasLaw (fun ω : List ℕ → ℕ ↦ ω u) (ProbabilityTheory.binomial (D - 1) p)
          (branchingMeasure D p) := by
        rw [branchingMeasure_def]
        exact (ProbabilityTheory.measurePreserving_eval_gwTwoStageTreeMeasure_of_ne_nil
          _ _ hu).hasLaw
      filter_upwards [ProbabilityTheory.ae_le_of_hasLaw_binomial hlaw] with ω hω
      exact hω.trans (Nat.sub_le D 1)
  refine Integrable.of_bound
    ((measurable_from_top.comp (measurable_branchingTotalProgeny R)).pow_const
      k).aestronglyMeasurable
    ((ProbabilityTheory.ulamHarrisBallSize (fun _ ↦ D) R : ℝ) ^ k) ?_
  filter_upwards [hae] with ω hω
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) k), branchingTotalProgeny_def]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (ProbabilityTheory.ulamHarrisBallSize_mono hω R)) k

private lemma ulamHarrisBallSize_succ_eq_one_add_sum (ω : List ℕ → ℕ) (R : ℕ) :
    ProbabilityTheory.ulamHarrisBallSize ω (R + 1) =
      1 + ∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R := by
  rw [ProbabilityTheory.ulamHarrisBallSize_eq_sum, Finset.sum_range_succ',
    ProbabilityTheory.ulamHarrisGenSize_zero, add_comm]
  simp_rw [ProbabilityTheory.ulamHarrisGenSize_succ_eq_sum_ulamHarrisShift]
  rw [Finset.sum_comm]
  simp_rw [← ProbabilityTheory.ulamHarrisBallSize_eq_sum]

private lemma gwTwoStageTreeMeasure_map_sum_ulamHarrisBallSize (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] (R : ℕ) :
    (ProbabilityTheory.gwTwoStageTreeMeasure μ₀ μ).map
        (fun ω ↦ ∑ i ∈ Finset.range (ω []),
          ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R) =
      ProbabilityTheory.compoundRandomSumMeasure μ₀
        ((ProbabilityTheory.gwTreeMeasure μ).map
          (fun ω ↦ ProbabilityTheory.ulamHarrisBallSize ω R)) := by
  have h1 : Measurable (fun ω : List ℕ → ℕ ↦
      (ω [], fun i ↦ ProbabilityTheory.ulamHarrisShift [i] ω)) :=
    (measurable_pi_apply []).prodMk
      (measurable_pi_iff.mpr fun i ↦ ProbabilityTheory.measurable_ulamHarrisShift [i])
  have h2 : Measurable (fun (g : ℕ → List ℕ → ℕ) (i : ℕ) ↦
      ProbabilityTheory.ulamHarrisBallSize (g i) R) :=
    measurable_pi_iff.mpr fun i ↦
      (ProbabilityTheory.measurable_ulamHarrisBallSize R).comp (measurable_pi_apply i)
  have h3 : Measurable (fun z : ℕ × (ℕ → ℕ) ↦ ∑ i ∈ Finset.range z.1, z.2 i) :=
    measurable_from_prod_countable_right fun k ↦
      Finset.measurable_sum (Finset.range k) fun i _ ↦ measurable_pi_apply i
  rw [show (fun ω ↦ ∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R) =
      (fun z : ℕ × (ℕ → ℕ) ↦ ∑ i ∈ Finset.range z.1, z.2 i) ∘
        (Prod.map id (fun g i ↦ ProbabilityTheory.ulamHarrisBallSize (g i) R) ∘
          fun ω ↦ (ω [], fun i ↦ ProbabilityTheory.ulamHarrisShift [i] ω)) from rfl,
    ← Measure.map_map h3 ((measurable_id.prodMap h2).comp h1),
    ← Measure.map_map (measurable_id.prodMap h2) h1,
    ProbabilityTheory.gwTwoStageTreeMeasure_map_root_shift μ₀ μ,
    ← Measure.map_prod_map μ₀ _ measurable_id h2, Measure.map_id,
    Measure.infinitePi_map_pi (fun _ : ℕ ↦ ProbabilityTheory.gwTreeMeasure μ)
      (f := fun _ ω ↦ ProbabilityTheory.ulamHarrisBallSize ω R)
      (fun _ ↦ ProbabilityTheory.measurable_ulamHarrisBallSize R),
    Measure.map_sum_range_prod_infinitePi, ProbabilityTheory.compoundRandomSumMeasure_def]

private lemma gwTreeMeasure_map_sum_ulamHarrisBallSize (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (R : ℕ) :
    (ProbabilityTheory.gwTreeMeasure μ).map
        (fun ω ↦ ∑ i ∈ Finset.range (ω []),
          ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R) =
      ProbabilityTheory.compoundRandomSumMeasure μ
        ((ProbabilityTheory.gwTreeMeasure μ).map
          (fun ω ↦ ProbabilityTheory.ulamHarrisBallSize ω R)) := by
  simpa using gwTwoStageTreeMeasure_map_sum_ulamHarrisBallSize μ μ R

private lemma integrable_natCast_comp_of_integrable_sq {α : Type*} [MeasurableSpace α]
    {ν : Measure α} (f : α → ℕ) (hf : Measurable f)
    (h2 : Integrable (fun x ↦ (f x : ℝ) ^ 2) ν) : Integrable (fun x ↦ (f x : ℝ)) ν :=
  h2.mono' (measurable_from_top.comp hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      simpa [sq] using
        (Nat.cast_le (α := ℝ)).mpr (show f x ≤ f x * f x by cases f x <;> simp [Nat.mul_succ]))

private lemma integral_sub_mean_sq' (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) :
    ∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.offspringMean ν) ^ 2 ∂ν =
      (∫ k : ℕ, (k : ℝ) ^ 2 ∂ν) - (ProbabilityTheory.offspringMean ν) ^ 2 := by
  have h1 := integrable_natCast_comp_of_integrable_sq id measurable_id h2
  have hlin : Integrable (fun k : ℕ ↦ 2 * ProbabilityTheory.offspringMean ν * (k : ℝ)) ν :=
    h1.const_mul _
  have hsub : Integrable
      (fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * ProbabilityTheory.offspringMean ν * (k : ℝ)) ν :=
    h2.sub hlin
  rw [show (fun k : ℕ ↦ ((k : ℝ) - ProbabilityTheory.offspringMean ν) ^ 2) =
      fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * ProbabilityTheory.offspringMean ν * (k : ℝ) +
        (ProbabilityTheory.offspringMean ν) ^ 2 from funext fun k ↦ by ring,
    integral_add hsub (integrable_const _), integral_sub h2 hlin, integral_const_mul,
    integral_const, probReal_univ, one_smul, ← ProbabilityTheory.offspringMean_def]
  ring

private lemma measurable_sum_ulamHarrisBallSize (R : ℕ) :
    Measurable (fun ω : List ℕ → ℕ ↦ ∑ i ∈ Finset.range (ω []),
      ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R) := by
  rw [show (fun ω : List ℕ → ℕ ↦ ∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R) =
      (fun p : (List ℕ → ℕ) × ℕ ↦ ∑ i ∈ Finset.range p.2,
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] p.1) R) ∘
        (fun ω ↦ (ω, ω [])) from rfl]
  exact (measurable_from_prod_countable_left fun k ↦
    Finset.measurable_sum (Finset.range k) fun i _ ↦
      (ProbabilityTheory.measurable_ulamHarrisBallSize R).comp
        (ProbabilityTheory.measurable_ulamHarrisShift [i])).comp
    (measurable_id.prodMk (measurable_pi_apply []))

private lemma ulamHarrisBallSize_succ_sq_eq (R : ℕ) :
    (fun ω : List ℕ → ℕ ↦ (ProbabilityTheory.ulamHarrisBallSize ω (R + 1) : ℝ) ^ 2) =
      fun ω ↦ (((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ) ^ 2 + 2 * ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ)) + 1 :=
  funext fun ω ↦ by
    rw [ulamHarrisBallSize_succ_eq_one_add_sum, Nat.cast_add, Nat.cast_one]
    ring

private lemma integrable_sq_map_ulamHarrisBallSize (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (R : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2)
      ((ProbabilityTheory.gwTreeMeasure μ).map
        (fun ω ↦ ProbabilityTheory.ulamHarrisBallSize ω R)) := by
  induction R with
  | zero =>
    rw [show (fun ω ↦ ProbabilityTheory.ulamHarrisBallSize ω 0) = fun _ ↦ 1 from
        funext fun ω ↦ by simp [ProbabilityTheory.ulamHarrisBallSize_eq_sum],
      Measure.map_const, measure_univ, one_smul]
    exact integrable_dirac (by simp)
  | succ R ih =>
    have hcomp := ProbabilityTheory.integrable_sq_compoundRandomSumMeasure μ _ hμ2 ih
    rw [← gwTreeMeasure_map_sum_ulamHarrisBallSize μ R] at hcomp
    have hS2 : Integrable (fun ω ↦ ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ) ^ 2) (ProbabilityTheory.gwTreeMeasure μ) :=
      (integrable_map_measure (by fun_prop) (measurable_sum_ulamHarrisBallSize R).aemeasurable).mp
        hcomp
    have hS1 : Integrable (fun ω ↦ ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ)) (ProbabilityTheory.gwTreeMeasure μ) :=
      integrable_natCast_comp_of_integrable_sq _ (measurable_sum_ulamHarrisBallSize R) hS2
    refine (integrable_map_measure (by fun_prop)
      (ProbabilityTheory.measurable_ulamHarrisBallSize (R + 1)).aemeasurable).mpr ?_
    dsimp only [Function.comp_def]
    rw [ulamHarrisBallSize_succ_sq_eq]
    exact (hS2.add (hS1.const_mul 2)).add (integrable_const 1)

private lemma offspringMean_map_ulamHarrisBallSize (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (R : ℕ) :
    ProbabilityTheory.offspringMean ((ProbabilityTheory.gwTreeMeasure μ).map
        (fun ω ↦ ProbabilityTheory.ulamHarrisBallSize ω R)) =
      ∑ k ∈ Finset.range (R + 1), (ProbabilityTheory.offspringMean μ) ^ k := by
  have : ProbabilityTheory.HasFiniteOffspringMean μ :=
    ⟨inferInstance, integrable_natCast_comp_of_integrable_sq id measurable_id hμ2⟩
  induction R with
  | zero =>
    rw [show (fun ω ↦ ProbabilityTheory.ulamHarrisBallSize ω 0) = fun _ ↦ 1 from
        funext fun ω ↦ by simp [ProbabilityTheory.ulamHarrisBallSize_eq_sum],
      Measure.map_const, measure_univ, one_smul]
    simp
  | succ R ih =>
    have hmT : ProbabilityTheory.HasFiniteOffspringMean
        ((ProbabilityTheory.gwTreeMeasure μ).map
          (fun ω ↦ ProbabilityTheory.ulamHarrisBallSize ω R)) :=
      ⟨inferInstance, integrable_natCast_comp_of_integrable_sq id measurable_id
        (integrable_sq_map_ulamHarrisBallSize μ hμ2 R)⟩
    have hS : Integrable (fun ω ↦ ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ)) (ProbabilityTheory.gwTreeMeasure μ) := by
      refine (integrable_map_measure (by fun_prop)
        (measurable_sum_ulamHarrisBallSize R).aemeasurable).mp ?_
      rw [gwTreeMeasure_map_sum_ulamHarrisBallSize]
      exact (ProbabilityTheory.instHasFiniteOffspringMeanCompoundRandomSumMeasure
        μ _).integrable_natCast
    rw [ProbabilityTheory.offspringMean_def,
      integral_map (ProbabilityTheory.measurable_ulamHarrisBallSize (R + 1)).aemeasurable
        (by fun_prop),
      show (fun ω : List ℕ → ℕ ↦ (ProbabilityTheory.ulamHarrisBallSize ω (R + 1) : ℝ)) =
        fun ω ↦ 1 + ((∑ i ∈ Finset.range (ω []),
          ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
            ℝ) from funext fun ω ↦ by
        rw [ulamHarrisBallSize_succ_eq_one_add_sum, Nat.cast_add, Nat.cast_one],
      integral_add (integrable_const 1) hS, integral_const, probReal_univ, one_smul,
      ← integral_map (f := fun k : ℕ ↦ (k : ℝ))
        (measurable_sum_ulamHarrisBallSize R).aemeasurable (by fun_prop),
      gwTreeMeasure_map_sum_ulamHarrisBallSize, ← ProbabilityTheory.offspringMean_def,
      ProbabilityTheory.offspringMean_compoundRandomSumMeasure, ih, Finset.mul_sum]
    simp_rw [← pow_succ']
    rw [Finset.sum_range_succ' (fun k ↦ (ProbabilityTheory.offspringMean μ) ^ k), pow_zero,
      add_comm]

private lemma variance_map_ulamHarrisBallSize (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (R : ℕ) :
    ∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.offspringMean ((ProbabilityTheory.gwTreeMeasure μ).map
        (fun ω ↦ ProbabilityTheory.ulamHarrisBallSize ω R))) ^ 2
        ∂((ProbabilityTheory.gwTreeMeasure μ).map
          (fun ω ↦ ProbabilityTheory.ulamHarrisBallSize ω R)) =
      (∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.offspringMean μ) ^ 2 ∂μ) *
        ∑ j ∈ Finset.range R, (ProbabilityTheory.offspringMean μ) ^ j *
          (∑ k ∈ Finset.range (R - j), (ProbabilityTheory.offspringMean μ) ^ k) ^ 2 := by
  have : ProbabilityTheory.HasFiniteOffspringMean μ :=
    ⟨inferInstance, integrable_natCast_comp_of_integrable_sq id measurable_id hμ2⟩
  set m := ProbabilityTheory.offspringMean μ
  set v := ∫ k : ℕ, ((k : ℝ) - m) ^ 2 ∂μ
  induction R with
  | zero =>
    rw [show (fun ω ↦ ProbabilityTheory.ulamHarrisBallSize ω 0) = fun _ ↦ 1 from
        funext fun ω ↦ by simp [ProbabilityTheory.ulamHarrisBallSize_eq_sum],
      Measure.map_const, measure_univ, one_smul]
    simp
  | succ R ih =>
    let T_R := (ProbabilityTheory.gwTreeMeasure μ).map
      (fun ω ↦ ProbabilityTheory.ulamHarrisBallSize ω R)
    let T_succ := (ProbabilityTheory.gwTreeMeasure μ).map
      (fun ω ↦ ProbabilityTheory.ulamHarrisBallSize ω (R + 1))
    have h2_R := integrable_sq_map_ulamHarrisBallSize μ hμ2 R
    have h2_succ := integrable_sq_map_ulamHarrisBallSize μ hμ2 (R + 1)
    have hcomp2 := ProbabilityTheory.integrable_sq_compoundRandomSumMeasure μ T_R hμ2 h2_R
    rw [← gwTreeMeasure_map_sum_ulamHarrisBallSize μ R] at hcomp2
    have hS2 : Integrable (fun ω ↦ ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ) ^ 2) (ProbabilityTheory.gwTreeMeasure μ) :=
      (integrable_map_measure (by fun_prop) (measurable_sum_ulamHarrisBallSize R).aemeasurable).mp
        hcomp2
    have hS1 : Integrable (fun ω ↦ ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ)) (ProbabilityTheory.gwTreeMeasure μ) :=
      integrable_natCast_comp_of_integrable_sq _ (measurable_sum_ulamHarrisBallSize R) hS2
    have hS12 : Integrable (fun ω ↦ ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ) ^ 2 + 2 * ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ)) (ProbabilityTheory.gwTreeMeasure μ) :=
      hS2.add (hS1.const_mul 2)
    have hmean_R : ProbabilityTheory.offspringMean T_R = ∑ k ∈ Finset.range (R + 1), m ^ k :=
      offspringMean_map_ulamHarrisBallSize μ hμ2 R
    have hmean_succ : ProbabilityTheory.offspringMean T_succ =
        ∑ k ∈ Finset.range (R + 2), m ^ k :=
      offspringMean_map_ulamHarrisBallSize μ hμ2 (R + 1)
    have hES1 : ∫ ω, ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ) ∂ProbabilityTheory.gwTreeMeasure μ =
        m * ProbabilityTheory.offspringMean T_R := by
      have : ProbabilityTheory.HasFiniteOffspringMean T_R :=
        ⟨inferInstance, integrable_natCast_comp_of_integrable_sq id measurable_id h2_R⟩
      rw [← integral_map (f := fun k : ℕ ↦ (k : ℝ))
          (measurable_sum_ulamHarrisBallSize R).aemeasurable (by fun_prop),
        gwTreeMeasure_map_sum_ulamHarrisBallSize, ← ProbabilityTheory.offspringMean_def,
        ProbabilityTheory.offspringMean_compoundRandomSumMeasure]
    have hES2 : ∫ ω, ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ) ^ 2 ∂ProbabilityTheory.gwTreeMeasure μ =
        m * (∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.offspringMean T_R) ^ 2 ∂T_R) +
          (v + m ^ 2) * (ProbabilityTheory.offspringMean T_R) ^ 2 := by
      rw [← integral_map (f := fun k : ℕ ↦ (k : ℝ) ^ 2)
          (measurable_sum_ulamHarrisBallSize R).aemeasurable (by fun_prop),
        gwTreeMeasure_map_sum_ulamHarrisBallSize,
        ProbabilityTheory.integral_sq_compoundRandomSumMeasure μ T_R hμ2 h2_R]
      dsimp [m, v]
      rw [integral_sub_mean_sq' μ hμ2]
      ring
    have hET_succ : ∫ k : ℕ, (k : ℝ) ^ 2 ∂T_succ =
        m * (∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.offspringMean T_R) ^ 2 ∂T_R) +
          (v + m ^ 2) * (ProbabilityTheory.offspringMean T_R) ^ 2 +
          2 * (m * ProbabilityTheory.offspringMean T_R) + 1 := by
      rw [integral_map (f := fun k : ℕ ↦ (k : ℝ) ^ 2)
          (ProbabilityTheory.measurable_ulamHarrisBallSize (R + 1)).aemeasurable (by fun_prop),
        ulamHarrisBallSize_succ_sq_eq,
        integral_add hS12 (integrable_const 1), integral_add hS2 (hS1.const_mul 2),
        integral_const_mul, integral_const, probReal_univ, one_smul, hES2, hES1]
    have hA_rel : ProbabilityTheory.offspringMean T_succ =
        1 + m * ProbabilityTheory.offspringMean T_R := by
      rw [hmean_succ, hmean_R, Finset.mul_sum]
      simp_rw [← pow_succ']
      rw [Finset.sum_range_succ' (fun k ↦ m ^ k), pow_zero, add_comm]
    change ∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.offspringMean T_succ) ^ 2 ∂T_succ =
      v * ∑ j ∈ Finset.range (R + 1), m ^ j * (∑ k ∈ Finset.range (R + 1 - j), m ^ k) ^ 2
    rw [integral_sub_mean_sq' T_succ h2_succ, hET_succ, hA_rel]
    have hstep : m * (∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.offspringMean T_R) ^ 2 ∂T_R) +
        (v + m ^ 2) * (ProbabilityTheory.offspringMean T_R) ^ 2 +
        2 * (m * ProbabilityTheory.offspringMean T_R) + 1 -
        (1 + m * ProbabilityTheory.offspringMean T_R) ^ 2 =
        m * (∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.offspringMean T_R) ^ 2 ∂T_R) +
          v * (ProbabilityTheory.offspringMean T_R) ^ 2 := by ring
    have htail : m * (v * ∑ j ∈ Finset.range R, m ^ j * (∑ k ∈ Finset.range (R - j), m ^ k) ^ 2) =
        v * ∑ j ∈ Finset.range R, m ^ (j + 1) * (∑ k ∈ Finset.range (R - j), m ^ k) ^ 2 := by
      rw [← mul_assoc, mul_comm m v, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hstep, ih, hmean_R, htail, ← mul_add]
    congr 1
    have h0 : (∑ k ∈ Finset.range (R + 1), m ^ k) ^ 2 =
        m ^ 0 * (∑ k ∈ Finset.range (R + 1 - 0), m ^ k) ^ 2 := by simp
    have hsucc : ∑ j ∈ Finset.range R, m ^ (j + 1) * (∑ k ∈ Finset.range (R - j), m ^ k) ^ 2 =
        ∑ j ∈ Finset.range R,
          m ^ (j + 1) * (∑ k ∈ Finset.range (R + 1 - (j + 1)), m ^ k) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [Nat.reduceSubDiff]
    rw [hsucc, h0, ← Finset.sum_range_succ'
      (fun j ↦ m ^ j * (∑ k ∈ Finset.range (R + 1 - j), m ^ k) ^ 2)]

private lemma integral_ulamHarrisBallSize_gwTwoStageTreeMeasure (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (hμ₀1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ₀)
    (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (R : ℕ) :
    ∫ ω, (ProbabilityTheory.ulamHarrisBallSize ω R : ℝ)
        ∂ProbabilityTheory.gwTwoStageTreeMeasure μ₀ μ =
      1 + ProbabilityTheory.offspringMean μ₀ *
        ∑ k ∈ Finset.range R, (ProbabilityTheory.offspringMean μ) ^ k := by
  have : ProbabilityTheory.HasFiniteOffspringMean μ₀ := ⟨inferInstance, hμ₀1⟩
  have : ProbabilityTheory.HasFiniteOffspringMean μ :=
    ⟨inferInstance, integrable_natCast_comp_of_integrable_sq id measurable_id hμ2⟩
  cases R with
  | zero =>
    rw [show (fun ω : List ℕ → ℕ ↦ (ProbabilityTheory.ulamHarrisBallSize ω 0 : ℝ)) = fun _ ↦ 1 from
      funext fun ω ↦ by simp [ProbabilityTheory.ulamHarrisBallSize_eq_sum]]
    simp
  | succ R =>
    let T_R := (ProbabilityTheory.gwTreeMeasure μ).map
      (fun ω ↦ ProbabilityTheory.ulamHarrisBallSize ω R)
    have hmT : ProbabilityTheory.HasFiniteOffspringMean T_R :=
      ⟨inferInstance, integrable_natCast_comp_of_integrable_sq id measurable_id
        (integrable_sq_map_ulamHarrisBallSize μ hμ2 R)⟩
    have hS : Integrable (fun ω ↦ ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ)) (ProbabilityTheory.gwTwoStageTreeMeasure μ₀ μ) := by
      refine (integrable_map_measure (by fun_prop)
        (measurable_sum_ulamHarrisBallSize R).aemeasurable).mp ?_
      rw [gwTwoStageTreeMeasure_map_sum_ulamHarrisBallSize]
      exact (ProbabilityTheory.instHasFiniteOffspringMeanCompoundRandomSumMeasure
        μ₀ T_R).integrable_natCast
    rw [show (fun ω : List ℕ → ℕ ↦ (ProbabilityTheory.ulamHarrisBallSize ω (R + 1) : ℝ)) =
        fun ω ↦ 1 + ((∑ i ∈ Finset.range (ω []),
          ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
            ℝ) from funext fun ω ↦ by
        rw [ulamHarrisBallSize_succ_eq_one_add_sum, Nat.cast_add, Nat.cast_one],
      integral_add (integrable_const 1) hS, integral_const, probReal_univ, one_smul,
      ← integral_map (f := fun k : ℕ ↦ (k : ℝ))
        (measurable_sum_ulamHarrisBallSize R).aemeasurable (by fun_prop),
      gwTwoStageTreeMeasure_map_sum_ulamHarrisBallSize, ← ProbabilityTheory.offspringMean_def,
      ProbabilityTheory.offspringMean_compoundRandomSumMeasure,
      offspringMean_map_ulamHarrisBallSize μ hμ2 R]

private lemma integral_sq_ulamHarrisBallSize_gwTwoStageTreeMeasure (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (hμ₀2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ₀)
    (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (R : ℕ) :
    ∫ ω, (ProbabilityTheory.ulamHarrisBallSize ω R : ℝ) ^ 2
        ∂ProbabilityTheory.gwTwoStageTreeMeasure μ₀ μ =
      (1 + ProbabilityTheory.offspringMean μ₀ *
          ∑ k ∈ Finset.range R, (ProbabilityTheory.offspringMean μ) ^ k) ^ 2 +
        (∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.offspringMean μ₀) ^ 2 ∂μ₀) *
          (∑ k ∈ Finset.range R, (ProbabilityTheory.offspringMean μ) ^ k) ^ 2 +
        ProbabilityTheory.offspringMean μ₀ *
          (∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.offspringMean μ) ^ 2 ∂μ) *
          ∑ j ∈ Finset.range (R - 1), (ProbabilityTheory.offspringMean μ) ^ j *
            (∑ k ∈ Finset.range (R - 1 - j), (ProbabilityTheory.offspringMean μ) ^ k) ^ 2 := by
  have : ProbabilityTheory.HasFiniteOffspringMean μ₀ :=
    ⟨inferInstance, integrable_natCast_comp_of_integrable_sq id measurable_id hμ₀2⟩
  have : ProbabilityTheory.HasFiniteOffspringMean μ :=
    ⟨inferInstance, integrable_natCast_comp_of_integrable_sq id measurable_id hμ2⟩
  cases R with
  | zero =>
    rw [show (fun ω : List ℕ → ℕ ↦ (ProbabilityTheory.ulamHarrisBallSize ω 0 : ℝ) ^ 2) =
        fun _ ↦ 1 from funext fun ω ↦ by simp [ProbabilityTheory.ulamHarrisBallSize_eq_sum]]
    simp
  | succ R =>
    let T_R := (ProbabilityTheory.gwTreeMeasure μ).map
      (fun ω ↦ ProbabilityTheory.ulamHarrisBallSize ω R)
    have h2_R := integrable_sq_map_ulamHarrisBallSize μ hμ2 R
    have hcomp2 := ProbabilityTheory.integrable_sq_compoundRandomSumMeasure μ₀ T_R hμ₀2 h2_R
    rw [← gwTwoStageTreeMeasure_map_sum_ulamHarrisBallSize μ₀ μ R] at hcomp2
    have hS2 : Integrable (fun ω ↦ ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ) ^ 2) (ProbabilityTheory.gwTwoStageTreeMeasure μ₀ μ) :=
      (integrable_map_measure (by fun_prop) (measurable_sum_ulamHarrisBallSize R).aemeasurable).mp
        hcomp2
    have hS1 : Integrable (fun ω ↦ ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ)) (ProbabilityTheory.gwTwoStageTreeMeasure μ₀ μ) :=
      integrable_natCast_comp_of_integrable_sq _ (measurable_sum_ulamHarrisBallSize R) hS2
    have hS12 : Integrable (fun ω ↦ ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ) ^ 2 + 2 * ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ)) (ProbabilityTheory.gwTwoStageTreeMeasure μ₀ μ) :=
      hS2.add (hS1.const_mul 2)
    have hES1 : ∫ ω, ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ) ∂ProbabilityTheory.gwTwoStageTreeMeasure μ₀ μ =
        ProbabilityTheory.offspringMean μ₀ * ProbabilityTheory.offspringMean T_R := by
      have : ProbabilityTheory.HasFiniteOffspringMean T_R :=
        ⟨inferInstance, integrable_natCast_comp_of_integrable_sq id measurable_id h2_R⟩
      rw [← integral_map (f := fun k : ℕ ↦ (k : ℝ))
          (measurable_sum_ulamHarrisBallSize R).aemeasurable (by fun_prop),
        gwTwoStageTreeMeasure_map_sum_ulamHarrisBallSize, ← ProbabilityTheory.offspringMean_def,
        ProbabilityTheory.offspringMean_compoundRandomSumMeasure]
    have hES2 : ∫ ω, ((∑ i ∈ Finset.range (ω []),
        ProbabilityTheory.ulamHarrisBallSize (ProbabilityTheory.ulamHarrisShift [i] ω) R : ℕ) :
          ℝ) ^ 2 ∂ProbabilityTheory.gwTwoStageTreeMeasure μ₀ μ =
        ProbabilityTheory.offspringMean μ₀ *
          (∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.offspringMean T_R) ^ 2 ∂T_R) +
          ((∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.offspringMean μ₀) ^ 2 ∂μ₀) +
            (ProbabilityTheory.offspringMean μ₀) ^ 2) *
            (ProbabilityTheory.offspringMean T_R) ^ 2 := by
      rw [← integral_map (f := fun k : ℕ ↦ (k : ℝ) ^ 2)
          (measurable_sum_ulamHarrisBallSize R).aemeasurable (by fun_prop),
        gwTwoStageTreeMeasure_map_sum_ulamHarrisBallSize,
        ProbabilityTheory.integral_sq_compoundRandomSumMeasure μ₀ T_R hμ₀2 h2_R,
        integral_sub_mean_sq' μ₀ hμ₀2]
      ring
    rw [ulamHarrisBallSize_succ_sq_eq,
      integral_add hS12 (integrable_const 1), integral_add hS2 (hS1.const_mul 2),
      integral_const_mul, integral_const, probReal_univ, one_smul, hES2, hES1,
      variance_map_ulamHarrisBallSize μ hμ2 R, offspringMean_map_ulamHarrisBallSize μ hμ2 R]
    simp only [Nat.add_sub_cancel]
    ring

end MomentRecursions

/-! ### 4. First and second moments of total progeny -/

section TotalProgenyMoments

private lemma offspringMean_binomial (n : ℕ) (p : unitInterval) :
    ProbabilityTheory.offspringMean (ProbabilityTheory.binomial n p) = (n : ℝ) * p := by
  rw [ProbabilityTheory.offspringMean_def, integral_natCast_binomial]

private lemma variance_binomial (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.offspringMean (ProbabilityTheory.binomial n p)) ^ 2
        ∂ProbabilityTheory.binomial n p =
      (n : ℝ) * p * (1 - p) := by
  rw [integral_sub_mean_sq' _ (ProbabilityTheory.integrable_binomial _),
    integral_sq_binomial, offspringMean_binomial]
  ring

/-- Exact finite-sum expression for the first moment of $\bar X_R$ under
`Papers.arxiv_2111_01982.branchingMeasure` $D\;p$, valid for all $D, R \in \mathbb{N}$ and
$p \in [0, 1]$ (including $(D - 1) p = 1$). -/
theorem integral_branchingTotalProgeny_sum (D : ℕ) (p : unitInterval) (R : ℕ) :
    ∫ ω, (branchingTotalProgeny ω R : ℝ) ∂branchingMeasure D p =
      1 + (D : ℝ) * p * ∑ k ∈ Finset.range R, (((D : ℝ) - 1) * p) ^ k := by
  simp_rw [branchingTotalProgeny_def]
  rw [branchingMeasure_def,
    integral_ulamHarrisBallSize_gwTwoStageTreeMeasure _ _
      (ProbabilityTheory.integrable_binomial _) (ProbabilityTheory.integrable_binomial _) R,
    offspringMean_binomial, offspringMean_binomial]
  cases D with
  | zero => simp
  | succ D =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    simp_rw [add_sub_cancel_right]

/-- Exact finite-sum expression for the second moment of $\bar X_R$ under
`Papers.arxiv_2111_01982.branchingMeasure` $D\;p$, valid for all $D, R \in \mathbb{N}$ and
$p \in [0, 1]$ (including $(D - 1) p = 1$). -/
theorem integral_branchingTotalProgeny_sq_sum (D : ℕ) (p : unitInterval) (R : ℕ) :
    ∫ ω, (branchingTotalProgeny ω R : ℝ) ^ 2 ∂branchingMeasure D p =
      (1 + (D : ℝ) * p * ∑ k ∈ Finset.range R, (((D : ℝ) - 1) * p) ^ k) ^ 2 +
        (D : ℝ) * p * (1 - p) * ∑ j ∈ Finset.range R, (((D : ℝ) - 1) * p) ^ j *
          (∑ k ∈ Finset.range (R - j), (((D : ℝ) - 1) * p) ^ k) ^ 2 := by
  simp_rw [branchingTotalProgeny_def]
  rw [branchingMeasure_def,
    integral_sq_ulamHarrisBallSize_gwTwoStageTreeMeasure _ _
      (ProbabilityTheory.integrable_binomial _) (ProbabilityTheory.integrable_binomial _) R,
    variance_binomial, variance_binomial, offspringMean_binomial, offspringMean_binomial]
  cases D with
  | zero => simp
  | succ D =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    set ν : ℝ := (D : ℝ) * p
    set v₀ : ℝ := ((D : ℝ) + 1) * p * (1 - p)
    have hν : ν = ((D : ℝ) + 1 - 1) * p := by ring
    cases R with
    | zero => simp [hν]
    | succ R =>
      simp only [Nat.add_sub_cancel]
      have htail : ((D : ℝ) + 1) * p * (ν * (1 - p)) *
            ∑ j ∈ Finset.range R, ν ^ j * (∑ k ∈ Finset.range (R - j), ν ^ k) ^ 2 =
          v₀ * ∑ j ∈ Finset.range R,
            ν ^ (j + 1) * (∑ k ∈ Finset.range (R + 1 - (j + 1)), ν ^ k) ^ 2 := by
        have hprod : ((D : ℝ) + 1) * p * (ν * (1 - p)) = v₀ * ν := by
          dsimp [v₀]
          ring
        rw [hprod, mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Nat.reduceSubDiff]
        rw [pow_succ']
        ring
      have h0 : (∑ k ∈ Finset.range (R + 1), ν ^ k) ^ 2 =
          ν ^ 0 * (∑ k ∈ Finset.range (R + 1 - 0), ν ^ k) ^ 2 := by simp
      rw [htail, add_assoc, ← mul_add, add_comm ((∑ k ∈ Finset.range (R + 1), ν ^ k) ^ 2), h0,
        ← Finset.sum_range_succ'
          (fun j ↦ ν ^ j * (∑ k ∈ Finset.range (R + 1 - j), ν ^ k) ^ 2),
        ← hν]

private lemma one_sub_mul_sum_range_pow (ν : ℝ) (R : ℕ) :
    (1 - ν) * ∑ k ∈ Finset.range R, ν ^ k = 1 - ν ^ R := by
  induction R with
  | zero => simp
  | succ R ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma one_sub_cube_mul_double_sum_pow (ν : ℝ) (R : ℕ) :
    (1 - ν) ^ 3 *
        ∑ j ∈ Finset.range R, ν ^ j * (∑ k ∈ Finset.range (R - j), ν ^ k) ^ 2 =
      (1 - ν ^ R) * (1 + ν ^ (R + 1)) - 2 * (R : ℝ) * ν ^ R * (1 - ν) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ'
      (fun j ↦ ν ^ j * (∑ k ∈ Finset.range (R + 1 - j), ν ^ k) ^ 2)]
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.reduceSubDiff]
    have hshift : ∑ j ∈ Finset.range R, ν ^ (j + 1) * (∑ k ∈ Finset.range (R - j), ν ^ k) ^ 2 =
        ν * ∑ j ∈ Finset.range R, ν ^ j * (∑ k ∈ Finset.range (R - j), ν ^ k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hshift, mul_add,
      show (1 - ν) ^ 3 * (∑ k ∈ Finset.range (R + 1), ν ^ k) ^ 2 =
        (1 - ν) * ((1 - ν) * ∑ k ∈ Finset.range (R + 1), ν ^ k) ^ 2 by ring,
      one_sub_mul_sum_range_pow,
      show (1 - ν) ^ 3 *
          (ν * ∑ j ∈ Finset.range R, ν ^ j * (∑ k ∈ Finset.range (R - j), ν ^ k) ^ 2) =
        ν * ((1 - ν) ^ 3 *
          ∑ j ∈ Finset.range R, ν ^ j * (∑ k ∈ Finset.range (R - j), ν ^ k) ^ 2) by ring,
      ih]
    push_cast
    ring

/-- Closed-form rational expression for the first moment of $\bar X_R$ under
`Papers.arxiv_2111_01982.branchingMeasure` $D\;p$ when $\nu = (D - 1) p \ne 1$. -/
theorem integral_branchingTotalProgeny (D : ℕ) (p : unitInterval) (R : ℕ)
    (hν : ((D : ℝ) - 1) * p ≠ 1) :
    ∫ ω, (branchingTotalProgeny ω R : ℝ) ∂branchingMeasure D p =
      1 + (D : ℝ) * p *
        ((1 - (((D : ℝ) - 1) * p) ^ R) / (1 - ((D : ℝ) - 1) * p)) := by
  set ν : ℝ := ((D : ℝ) - 1) * p
  have hne : 1 - ν ≠ 0 := sub_ne_zero.mpr hν.symm
  rw [integral_branchingTotalProgeny_sum]
  have hsum : ∑ k ∈ Finset.range R, ν ^ k = (1 - ν ^ R) / (1 - ν) :=
    eq_div_of_mul_eq hne (by rw [mul_comm, one_sub_mul_sum_range_pow])
  rw [hsum]

/-- Closed-form rational expression for the second moment of $\bar X_R$ under
`Papers.arxiv_2111_01982.branchingMeasure` $D\;p$ when $\nu = (D - 1) p \ne 1$. -/
theorem integral_branchingTotalProgeny_sq (D : ℕ) (p : unitInterval) (R : ℕ)
    (hν : ((D : ℝ) - 1) * p ≠ 1) :
    ∫ ω, (branchingTotalProgeny ω R : ℝ) ^ 2 ∂branchingMeasure D p =
      (1 + (D : ℝ) * p *
          ((1 - (((D : ℝ) - 1) * p) ^ R) / (1 - ((D : ℝ) - 1) * p))) ^ 2 +
        (D : ℝ) * p * (1 - p) / (1 - ((D : ℝ) - 1) * p) ^ 2 *
          ((1 - (((D : ℝ) - 1) * p) ^ R) * (1 + (((D : ℝ) - 1) * p) ^ (R + 1)) /
            (1 - ((D : ℝ) - 1) * p) -
            2 * (R : ℝ) * (((D : ℝ) - 1) * p) ^ R) := by
  set ν : ℝ := ((D : ℝ) - 1) * p
  have hne : 1 - ν ≠ 0 := sub_ne_zero.mpr hν.symm
  rw [integral_branchingTotalProgeny_sq_sum]
  have hsum1 : ∑ k ∈ Finset.range R, ν ^ k = (1 - ν ^ R) / (1 - ν) :=
    eq_div_of_mul_eq hne (by rw [mul_comm, one_sub_mul_sum_range_pow])
  have hsum2 : ∑ j ∈ Finset.range R, ν ^ j * (∑ k ∈ Finset.range (R - j), ν ^ k) ^ 2 =
      ((1 - ν ^ R) * (1 + ν ^ (R + 1)) - 2 * (R : ℝ) * ν ^ R * (1 - ν)) / (1 - ν) ^ 3 :=
    eq_div_of_mul_eq (pow_ne_zero 3 hne) (by rw [mul_comm, one_sub_cube_mul_double_sum_pow])
  change (1 + (D : ℝ) * p * ∑ k ∈ Finset.range R, ν ^ k) ^ 2 +
      (D : ℝ) * p * (1 - p) * ∑ j ∈ Finset.range R, ν ^ j *
        (∑ k ∈ Finset.range (R - j), ν ^ k) ^ 2 =
    (1 + (D : ℝ) * p * ((1 - ν ^ R) / (1 - ν))) ^ 2 +
      (D : ℝ) * p * (1 - p) / (1 - ν) ^ 2 *
        ((1 - ν ^ R) * (1 + ν ^ (R + 1)) / (1 - ν) - 2 * (R : ℝ) * ν ^ R)
  rw [hsum1, hsum2]
  field_simp [hne]

/-- Critical closed-form expression for the first moment of $\bar X_R$ under
`Papers.arxiv_2111_01982.branchingMeasure` $D\;p$ when $(D - 1) p = 1$. -/
theorem integral_branchingTotalProgeny_of_nu_eq_one (D : ℕ) (p : unitInterval) (R : ℕ)
    (hν : ((D : ℝ) - 1) * p = 1) :
    ∫ ω, (branchingTotalProgeny ω R : ℝ) ∂branchingMeasure D p =
      1 + (D : ℝ) * p * (R : ℝ) := by
  rw [integral_branchingTotalProgeny_sum, hν]
  simp

private lemma six_mul_sum_range_sub_sq (R : ℕ) :
    6 * ∑ j ∈ Finset.range R, ((R - j : ℕ) : ℝ) ^ 2 =
      (R : ℝ) * ((R : ℝ) + 1) * (2 * (R : ℝ) + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ' (fun j ↦ ((R + 1 - j : ℕ) : ℝ) ^ 2)]
    simp only [Nat.sub_zero, Nat.reduceSubDiff]
    rw [mul_add, ih]
    push_cast
    ring

/-- Critical closed-form expression for the second moment of $\bar X_R$ under
`Papers.arxiv_2111_01982.branchingMeasure` $D\;p$ when $(D - 1) p = 1$. -/
theorem integral_branchingTotalProgeny_sq_of_nu_eq_one (D : ℕ) (p : unitInterval) (R : ℕ)
    (hν : ((D : ℝ) - 1) * p = 1) :
    ∫ ω, (branchingTotalProgeny ω R : ℝ) ^ 2 ∂branchingMeasure D p =
      (1 + (D : ℝ) * p * (R : ℝ)) ^ 2 +
        (D : ℝ) * p * (1 - p) * ((R : ℝ) * ((R : ℝ) + 1) * (2 * (R : ℝ) + 1) / 6) := by
  rw [integral_branchingTotalProgeny_sq_sum, hν]
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [show (∑ j ∈ Finset.range R, ((R - j : ℕ) : ℝ) ^ 2) =
      (R : ℝ) * ((R : ℝ) + 1) * (2 * (R : ℝ) + 1) / 6 from
    eq_div_of_mul_eq (by norm_num) (by rw [mul_comm]; exact six_mul_sum_range_sub_sq R)]

end TotalProgenyMoments

end Papers.arxiv_2111_01982

end

end
