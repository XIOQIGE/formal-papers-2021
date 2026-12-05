module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan T. R. Rosenman, Santiago Olivella,
   "Recalibration of Predictive Models as Approximate Probabilistic Updates", arXiv:2112.06674
   (v1), https://arxiv.org/abs/2112.06674. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2112_06674.LogitShift
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import PaperLib.Probability.Distributions.PoissonBinomialCond
import PaperLib.Probability.GeneratingFunction.HarperDarroch
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Posterior Recalibration Updates, Leave-One-Out Ratios, and Poisson–Binomial Bounds

This module formalizes Section 2, Section 3.1 (Equation (2), Equation (3), Footnote 1, Theorem 1,
and Theorem 2), Appendix B, and Appendix C of `arXiv:2112.06674v1`:

1. **Poisson–Binomial leave-one-out recursion and Wang's log-concavity**:
   - `leaveOneOutParams` and `poissonBinomialIntPMF`: leave-one-out Bernoulli parameter profiles
     $p_{\neq i}$ and the $\mathbb{Z}$-indexed Poisson–Binomial probability mass function.
   - `poissonBinomialIntPMF_recursion` and `poissonBinomialMeasure_real_singleton_recursion`:
     the adjoining-one-trial recursion (Footnote 1).
   - `poissonBinomialIntPMF_mul_le_mul`, `poissonBinomialIntPMF_logConcave`, and
     `poissonBinomialMeasure_leaveOneOut_logConcave`: Wang's log-concavity inequality for the
     Poisson–Binomial distribution.
2. **Posterior recalibration scores $p_i^\star$ and probability-space realization**:
   - `posteriorRatioXi` ($\xi_i$) and `posteriorScore` ($p_i^\star = p_i \xi_i$), connected to
     conditional probabilities of independent Bernoulli
     random variables $W_i \sim \mathrm{Bern}(p_i)$ both as a ratio of event probabilities
     (`measureReal_inter_bernoulli_sum_eq`, `condProb_bernoulli_given_sum_eq_posteriorScore`)
     and via Mathlib's conditional probability measure `ProbabilityTheory.cond`
     (`cond_bernoulli_given_sum_eq_posteriorScore`).
   - `sum_posteriorScore`: exact total preservation $\sum_{i \in \mathcal{V}} p_i^\star = D$.
   - `posteriorScore_le_posteriorScore_iff` and `posteriorScore_lt_posteriorScore_iff`: order
     preservation of exact posterior probabilities (Section 5).
3. **Individual logit shifts $\phi_i$ and bounds on $\alpha$ and $\phi_i$**:
   - `leaveOneOutRatioPhi` ($\phi_i$), `logitShiftUnit_leaveOneOutRatioPhi`
     ($f(p_i, \phi_i) = p_i^\star$), and `sum_logitShiftUnit_leaveOneOutRatioPhi`
     ($\sum_{i \in \mathcal{V}} f(p_i, \phi_i) = D$).
   - `bounds_on_alpha` (`\label{thm:boundsOnAlpha}`, Appendix B `\label{sec:prfThm1}`):
     $\min_i \phi_i \le \alpha \le \max_i \phi_i$.
   - `bounds_on_phi` (`\label{thm:boundsOnPhi}`, Appendix C `\label{sec:prfThm2}`):
     $\frac{\mathbb{P}(\sum_j W_j = D + 1)}{\mathbb{P}(\sum_j W_j = D)} \le \phi_i \le
     \frac{\mathbb{P}(\sum_j W_j = D)}{\mathbb{P}(\sum_j W_j = D - 1)}$.

## Main declarations

- `Papers.arxiv_2112_06674.leaveOneOutParams`
- `Papers.arxiv_2112_06674.poissonBinomialIntPMF`
- `Papers.arxiv_2112_06674.poissonBinomialIntPMF_recursion`
- `Papers.arxiv_2112_06674.poissonBinomialMeasure_real_singleton_recursion`
- `Papers.arxiv_2112_06674.poissonBinomialIntPMF_logConcave`
- `Papers.arxiv_2112_06674.posteriorRatioXi`
- `Papers.arxiv_2112_06674.posteriorScore`
- `Papers.arxiv_2112_06674.condProb_bernoulli_given_sum_eq_posteriorScore`
- `Papers.arxiv_2112_06674.cond_bernoulli_given_sum_eq_posteriorScore`
- `Papers.arxiv_2112_06674.sum_posteriorScore`
- `Papers.arxiv_2112_06674.leaveOneOutRatioPhi`
- `Papers.arxiv_2112_06674.logitShiftUnit_leaveOneOutRatioPhi`
- `Papers.arxiv_2112_06674.sum_logitShiftUnit_leaveOneOutRatioPhi`
- `Papers.arxiv_2112_06674.bounds_on_alpha`
- `Papers.arxiv_2112_06674.bounds_on_phi`

## Source correspondence

- `main.tex` (`arXiv:2112.06674v1`):
  - Section 2: `posteriorRatioXi`, `posteriorScore`,
    `measureReal_inter_bernoulli_sum_eq`, `condProb_bernoulli_given_sum_eq_posteriorScore`,
    `cond_bernoulli_given_sum_eq_posteriorScore`, `sum_posteriorScore`.
  - Section 3.1: `leaveOneOutRatioPhi`,
    `poissonBinomialMeasure_real_singleton_recursion`, `logitShiftUnit_leaveOneOutRatioPhi`,
    `sum_logitShiftUnit_leaveOneOutRatioPhi`, `bounds_on_alpha`, `bounds_on_phi`.
  - Section 5 (order preservation of posterior probabilities):
    `posteriorScore_le_posteriorScore_iff`, `posteriorScore_lt_posteriorScore_iff`.
  - Appendix B: `inf'_leaveOneOutRatioPhi_le_of_logitShiftSum_eq`,
    `le_sup'_leaveOneOutRatioPhi_of_logitShiftSum_eq`, `bounds_on_alpha`.
  - Appendix C:
    `poissonBinomialIntPMF_logConcave`, `poissonBinomialMeasure_leaveOneOut_logConcave`,
    `leaveOneOut_mul_full_sub_one_le`, `full_add_one_mul_leaveOneOut_sub_one_le`, `bounds_on_phi`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2112_06674

/-! ### 1. Leave-one-out parameter profiles -/

section LeaveOneOutProfile

variable {ι : Type*}

/-- The leave-one-out parameter profile $p_{\neq i} : \{j \in \iota \mid j \ne i\} \to [0, 1]$
obtained by omitting unit $i$. -/
def leaveOneOutParams (p : ι → unitInterval) (i : ι) : {j : ι // j ≠ i} → unitInterval :=
  fun j ↦ p j.1

/-- Unfolding formula for `leaveOneOutParams`. -/
lemma leaveOneOutParams_def (p : ι → unitInterval) (i : ι) :
    leaveOneOutParams p i = fun j : {j : ι // j ≠ i} ↦ p j.1 :=
  rfl

/-- Application of `leaveOneOutParams`. -/
@[simp, grind =]
lemma leaveOneOutParams_apply (p : ι → unitInterval) (i : ι) (j : {j : ι // j ≠ i}) :
    leaveOneOutParams p i j = p j.1 :=
  rfl

end LeaveOneOutProfile

/-! ### 2. Leave-one-out Poisson–Binomial recursion and Wang's log-concavity -/

section RecursionAndLogConcavity

/-- Strong two-index log-concavity predicate for a $\mathbb{Z}$-indexed sequence $a$:
for all $x \le y$ in $\mathbb{Z}$, $a(x - 1) a(y + 1) \le a(x) a(y)$. -/
private def IsStrongLogConcaveSeq (a : ℤ → ℝ) : Prop :=
  ∀ ⦃x y : ℤ⦄, x ≤ y → a (x - 1) * a (y + 1) ≤ a x * a y

private lemma isStrongLogConcaveSeq_ite_zero :
    IsStrongLogConcaveSeq (fun k : ℤ ↦ if k = 0 then (1 : ℝ) else 0) := by
  intro x y hxy
  by_cases hx : x - 1 = 0 <;> by_cases hy : y + 1 = 0
  · omega
  · simp [hy]
    split_ifs <;> norm_num
  · simp [hx]
    split_ifs <;> norm_num
  · simp [hx, hy]
    split_ifs <;> norm_num

private lemma IsStrongLogConcaveSeq.bernoulliStep {a : ℤ → ℝ} (ha : IsStrongLogConcaveSeq a)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsStrongLogConcaveSeq (fun k : ℤ ↦ q * a (k - 1) + (1 - q) * a k) := by
  intro x y hxy
  have h1 : a (x - 1) * a (y + 1) ≤ a x * a y := ha hxy
  have h2' : a (x - 2) * a y ≤ a (x - 1) * a (y - 1) := by
    have h2 := ha (by omega : x - 1 ≤ y - 1)
    have hx2 : x - 1 - 1 = x - 2 := by ring
    have hy0 : y - 1 + 1 = y := by ring
    rwa [hx2, hy0] at h2
  have h3 : a (x - 2) * a (y + 1) ≤ a x * a (y - 1) := by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · have h0 := ha (by omega : x - 1 ≤ x)
      have hx2 : x - 1 - 1 = x - 2 := by ring
      rw [hx2] at h0
      linarith
    · have ha1 := ha (by omega : x - 1 ≤ y)
      have hx2 : x - 1 - 1 = x - 2 := by ring
      rw [hx2] at ha1
      have ha2 := ha (by omega : x ≤ y - 1)
      have hy0 : y - 1 + 1 = y := by ring
      rw [hy0] at ha2
      exact ha1.trans ha2
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hsq1 : 0 ≤ (1 - q) ^ 2 := sq_nonneg (1 - q)
  have hsq2 : 0 ≤ q ^ 2 := sq_nonneg q
  have hmulq : 0 ≤ q * (1 - q) := mul_nonneg hq0 h1q
  dsimp only
  have hx2 : x - 1 - 1 = x - 2 := by ring
  have hy0 : y + 1 - 1 = y := by ring
  rw [hx2, hy0]
  nlinarith

private lemma coeff_bernoulliFactor_mul_zero (q : ℝ) (Q : ℝ[X]) :
    (bernoulliFactor q * Q).coeff 0 = (1 - q) * Q.coeff 0 := by
  rw [bernoulliFactor_def, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul,
    coeff_X_mul_zero, mul_zero, add_zero]

private lemma coeff_bernoulliFactor_mul_succ (q : ℝ) (Q : ℝ[X]) (d : ℕ) :
    (bernoulliFactor q * Q).coeff (d + 1) = q * Q.coeff d + (1 - q) * Q.coeff (d + 1) := by
  rw [bernoulliFactor_def, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul,
    coeff_X_mul, add_comm]

private def polyIntCoeff (P : ℝ[X]) (k : ℤ) : ℝ :=
  if 0 ≤ k then P.coeff k.toNat else 0

private lemma polyIntCoeff_one :
    polyIntCoeff 1 = fun k : ℤ ↦ if k = 0 then (1 : ℝ) else 0 := by
  funext k
  dsimp [polyIntCoeff]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hnot : ¬ 0 ≤ k := not_le.mpr hk
    have hne : k ≠ 0 := hk.ne
    simp [hnot, hne]
  · simp
  · lift k to ℕ using hk.le
    have hk_ne : k ≠ 0 := by omega
    simp [coeff_one, hk_ne]

private lemma polyIntCoeff_bernoulliFactor_mul (q : ℝ) (Q : ℝ[X]) (k : ℤ) :
    polyIntCoeff (bernoulliFactor q * Q) k =
      q * polyIntCoeff Q (k - 1) + (1 - q) * polyIntCoeff Q k := by
  dsimp [polyIntCoeff]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have h1 : ¬ 0 ≤ k := not_le.mpr hk
    have h2 : ¬ 0 ≤ k - 1 := by omega
    simp only [h1, h2, ↓reduceIte, mul_zero, add_zero]
  · have h1 : 0 ≤ (0 : ℤ) := le_rfl
    have h2 : ¬ 0 ≤ (0 : ℤ) - 1 := by omega
    simp only [h1, h2, ↓reduceIte, Int.toNat_zero, coeff_bernoulliFactor_mul_zero, mul_zero,
      zero_add]
  · lift k to ℕ using hk.le
    have hk1 : 1 ≤ k := by omega
    rcases Nat.exists_eq_add_of_le' hk1 with ⟨d, rfl⟩
    have h1 : 0 ≤ ((d + 1 : ℕ) : ℤ) := by positivity
    have h2 : 0 ≤ ((d + 1 : ℕ) : ℤ) - 1 := by omega
    have hsub : (((d + 1 : ℕ) : ℤ) - 1).toNat = d := by omega
    simp only [h1, h2, ↓reduceIte, Int.toNat_natCast, hsub, coeff_bernoulliFactor_mul_succ]

private lemma isStrongLogConcaveSeq_prod_bernoulliFactor {ι : Type*} (p : ι → unitInterval)
    (s : Finset ι) :
    IsStrongLogConcaveSeq (polyIntCoeff (∏ j ∈ s, bernoulliFactor (p j : ℝ))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, polyIntCoeff_one]
    exact isStrongLogConcaveSeq_ite_zero
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hstep : polyIntCoeff (bernoulliFactor (p i : ℝ) * ∏ j ∈ s, bernoulliFactor (p j : ℝ)) =
        fun k : ℤ ↦
          (p i : ℝ) * polyIntCoeff (∏ j ∈ s, bernoulliFactor (p j : ℝ)) (k - 1) +
            (1 - (p i : ℝ)) * polyIntCoeff (∏ j ∈ s, bernoulliFactor (p j : ℝ)) k :=
      funext (polyIntCoeff_bernoulliFactor_mul (p i : ℝ) _)
    rw [hstep]
    exact ih.bernoulliStep (p i).2.1 (p i).2.2

variable {ι : Type*} [Fintype ι]

/-- The $\mathbb{Z}$-indexed probability mass function of a Poisson–Binomial distribution with
parameter vector $p$, evaluating to `(poissonBinomialMeasure p).real {k.toNat}` for $k \ge 0$ and
$0$ for $k < 0$. -/
def poissonBinomialIntPMF (p : ι → unitInterval) (k : ℤ) : ℝ :=
  if 0 ≤ k then (TauCeti.Probability.poissonBinomialMeasure p).real {k.toNat} else 0

/-- Unfolding formula for `poissonBinomialIntPMF`. -/
lemma poissonBinomialIntPMF_def (p : ι → unitInterval) (k : ℤ) :
    poissonBinomialIntPMF p k =
      if 0 ≤ k then (TauCeti.Probability.poissonBinomialMeasure p).real {k.toNat} else 0 :=
  rfl

/-- At a nonnegative integer cast $(d : \mathbb{Z})$ with $d \in \mathbb{N}$,
`poissonBinomialIntPMF` coincides with the real singleton mass of `poissonBinomialMeasure`. -/
@[simp, grind =]
theorem poissonBinomialIntPMF_natCast (p : ι → unitInterval) (d : ℕ) :
    poissonBinomialIntPMF p (d : ℤ) =
      (TauCeti.Probability.poissonBinomialMeasure p).real {d} := by
  simp [poissonBinomialIntPMF_def]

/-- At any negative integer $k < 0$, `poissonBinomialIntPMF p k = 0`. -/
theorem poissonBinomialIntPMF_of_neg (p : ι → unitInterval) {k : ℤ} (hk : k < 0) :
    poissonBinomialIntPMF p k = 0 := by
  rw [poissonBinomialIntPMF_def, ite_eq_right (not_le.mpr hk)]

/-- `poissonBinomialIntPMF` is everywhere nonnegative. -/
theorem poissonBinomialIntPMF_nonneg (p : ι → unitInterval) (k : ℤ) :
    0 ≤ poissonBinomialIntPMF p k := by
  rw [poissonBinomialIntPMF_def]
  split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

private lemma coeff_prod_bernoulliFactor_eq_poissonBinomialMeasure (p : ι → unitInterval)
    (d : ℕ) :
    (∏ j : ι, bernoulliFactor (p j : ℝ)).coeff d =
      (TauCeti.Probability.poissonBinomialMeasure p).real {d} := by
  classical
  have hpoly : (∏ j : ι, bernoulliFactor (p j : ℝ)) =
      ∑ A : Finset ι,
        C ((∏ j ∈ A, (p j : ℝ)) * ∏ j ∈ Aᶜ, (1 - (p j : ℝ))) * X ^ A.card := by
    simp only [bernoulliFactor_def]
    have hcomm : (∏ j : ι, (C (1 - (p j : ℝ)) + C (p j : ℝ) * X)) =
        ∏ j : ι, (C (p j : ℝ) * X + C (1 - (p j : ℝ))) :=
      Finset.prod_congr rfl fun j _ ↦ add_comm _ _
    rw [hcomm, Fintype.prod_add]
    refine Fintype.sum_congr _ _ fun A ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod C, ← map_prod C,
      mul_right_comm, ← C_mul]
  rw [hpoly, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton,
    Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hcard : A.card = d
  · simp [hcard, TauCeti.Probability.poissonBinomialWeight_def, unitInterval.coe_symm_eq]
  · simp [hcard, Ne.symm hcard]

/-- Strong two-index log-concavity of the Poisson–Binomial distribution on $\mathbb{Z}$:
for all $x \le y$ in $\mathbb{Z}$,
$\mathbb{P}(S = x - 1)\,\mathbb{P}(S = y + 1) \le \mathbb{P}(S = x)\,\mathbb{P}(S = y)$. -/
theorem poissonBinomialIntPMF_mul_le_mul (p : ι → unitInterval) {x y : ℤ} (hxy : x ≤ y) :
    poissonBinomialIntPMF p (x - 1) * poissonBinomialIntPMF p (y + 1) ≤
      poissonBinomialIntPMF p x * poissonBinomialIntPMF p y := by
  have heq : poissonBinomialIntPMF p =
      polyIntCoeff (∏ j ∈ (Finset.univ : Finset ι), bernoulliFactor (p j : ℝ)) := by
    funext k
    dsimp [poissonBinomialIntPMF, polyIntCoeff]
    split_ifs with hk
    · exact (coeff_prod_bernoulliFactor_eq_poissonBinomialMeasure p k.toNat).symm
    · rfl
  rw [heq]
  exact isStrongLogConcaveSeq_prod_bernoulliFactor p Finset.univ hxy

/-- **Wang's log-concavity inequality for the Poisson–Binomial distribution on $\mathbb{Z}$
(Appendix C, Equation (6) `\label{eq:logConcave}`, line 340).**
For every $k \in \mathbb{Z}$,
$\mathbb{P}(S = k - 1)\,\mathbb{P}(S = k + 1) \le \mathbb{P}(S = k)^2$. -/
theorem poissonBinomialIntPMF_logConcave (p : ι → unitInterval) (k : ℤ) :
    poissonBinomialIntPMF p (k - 1) * poissonBinomialIntPMF p (k + 1) ≤
      poissonBinomialIntPMF p k ^ 2 := by
  rw [sq]
  exact poissonBinomialIntPMF_mul_le_mul p le_rfl

section DecidableLeaveOneOut

variable [DecidableEq ι]

private lemma prod_bernoulliFactor_eq_mul_leaveOneOut (p : ι → unitInterval) (i : ι) :
    (∏ j : ι, bernoulliFactor (p j : ℝ)) =
      bernoulliFactor (p i : ℝ) *
        ∏ j : {j : ι // j ≠ i}, bernoulliFactor (leaveOneOutParams p i j : ℝ) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j : ι ↦ bernoulliFactor (p j : ℝ))
    (Finset.mem_univ i)]
  congr 1
  exact Finset.prod_subtype (p := fun j ↦ j ≠ i) (Finset.univ.erase i)
    (fun _ ↦ by simp [Finset.mem_erase]) (fun j : ι ↦ bernoulliFactor (p j : ℝ))

/-- At count $0$, the Poisson–Binomial singleton probability factors out $1 - p_i$ times the
leave-one-out probability at $0$. -/
theorem poissonBinomialMeasure_real_singleton_zero_eq_leaveOneOut (p : ι → unitInterval) (i : ι) :
    (TauCeti.Probability.poissonBinomialMeasure p).real {0} =
      (1 - (p i : ℝ)) *
        (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {0} := by
  rw [← coeff_prod_bernoulliFactor_eq_poissonBinomialMeasure p 0,
    ← coeff_prod_bernoulliFactor_eq_poissonBinomialMeasure (leaveOneOutParams p i) 0,
    prod_bernoulliFactor_eq_mul_leaveOneOut p i, coeff_bernoulliFactor_mul_zero]

/-- **Adjoining-one-trial recursion for Poisson–Binomial probabilities (Footnote 1, line 116).**
For any $i \in \iota$ and $D \ge 1$,
$\mathbb{P}\left(\sum_{j \in \mathcal{V}} W_j = D\right) =
p_i \mathbb{P}\left(\sum_{j \neq i} W_j = D - 1\right) +
(1 - p_i) \mathbb{P}\left(\sum_{j \neq i} W_j = D\right)$. -/
theorem poissonBinomialMeasure_real_singleton_recursion (p : ι → unitInterval) (i : ι)
    {D : ℕ} (hD : 1 ≤ D) :
    (TauCeti.Probability.poissonBinomialMeasure p).real {D} =
      (p i : ℝ) *
        (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 1} +
      (1 - (p i : ℝ)) *
        (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D} := by
  rcases Nat.exists_eq_add_of_le' hD with ⟨d, rfl⟩
  rw [Nat.add_sub_cancel, ← coeff_prod_bernoulliFactor_eq_poissonBinomialMeasure p (d + 1),
    ← coeff_prod_bernoulliFactor_eq_poissonBinomialMeasure (leaveOneOutParams p i) d,
    ← coeff_prod_bernoulliFactor_eq_poissonBinomialMeasure (leaveOneOutParams p i) (d + 1),
    prod_bernoulliFactor_eq_mul_leaveOneOut p i, coeff_bernoulliFactor_mul_succ]

/-- **Integer-indexed adjoining-one-trial recursion (Footnote 1).**
Holds for every $k \in \mathbb{Z}$ (including $k \le 0$) without boundary restrictions. -/
theorem poissonBinomialIntPMF_recursion (p : ι → unitInterval) (i : ι) (k : ℤ) :
    poissonBinomialIntPMF p k =
      (p i : ℝ) * poissonBinomialIntPMF (leaveOneOutParams p i) (k - 1) +
        (1 - (p i : ℝ)) * poissonBinomialIntPMF (leaveOneOutParams p i) k := by
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · rw [poissonBinomialIntPMF_of_neg p hk_neg,
      poissonBinomialIntPMF_of_neg _ (by omega : k - 1 < 0),
      poissonBinomialIntPMF_of_neg _ hk_neg]
    ring
  · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, poissonBinomialIntPMF_natCast,
      poissonBinomialIntPMF_natCast,
      poissonBinomialIntPMF_of_neg _ (by omega : ((0 : ℕ) : ℤ) - 1 < 0),
      mul_zero, zero_add]
    exact poissonBinomialMeasure_real_singleton_zero_eq_leaveOneOut p i
  · lift k to ℕ using hk_pos.le
    have hk1 : 1 ≤ k := by omega
    have hsub : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    rw [poissonBinomialIntPMF_natCast, hsub, poissonBinomialIntPMF_natCast,
      poissonBinomialIntPMF_natCast]
    exact poissonBinomialMeasure_real_singleton_recursion p i hk1

/-- **Leave-one-out log-concavity on $\mathbb{Z}$ (Equation (6) `\label{eq:logConcave}`,
line 340).**
For any unit $i \in \iota$ and integer $D \in \mathbb{Z}$,
$\mathbb{P}(\sum_{j \neq i} W_j = D - 2)\,\mathbb{P}(\sum_{j \neq i} W_j = D) \le
\mathbb{P}(\sum_{j \neq i} W_j = D - 1)^2$. -/
theorem poissonBinomialIntPMF_leaveOneOut_logConcave (p : ι → unitInterval) (i : ι) (D : ℤ) :
    poissonBinomialIntPMF (leaveOneOutParams p i) (D - 2) *
        poissonBinomialIntPMF (leaveOneOutParams p i) D ≤
      poissonBinomialIntPMF (leaveOneOutParams p i) (D - 1) ^ 2 := by
  have h := poissonBinomialIntPMF_logConcave (leaveOneOutParams p i) (D - 1)
  have h1 : D - 1 - 1 = D - 2 := by ring
  have h2 : D - 1 + 1 = D := by ring
  rwa [h1, h2] at h

/-- **Leave-one-out log-concavity on $\mathbb{N}$ (Equation (6) `\label{eq:logConcave}`, line 340)**
for $D \ge 2$. -/
theorem poissonBinomialMeasure_leaveOneOut_logConcave (p : ι → unitInterval) (i : ι)
    {D : ℕ} (hD : 2 ≤ D) :
    (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 2} *
        (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D} ≤
      (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 1} ^ 2 := by
  have h := poissonBinomialIntPMF_leaveOneOut_logConcave p i (D : ℤ)
  have h2 : (D : ℤ) - 2 = ((D - 2 : ℕ) : ℤ) := by omega
  have h1 : (D : ℤ) - 1 = ((D - 1 : ℕ) : ℤ) := by omega
  rwa [h2, h1, poissonBinomialIntPMF_natCast, poissonBinomialIntPMF_natCast,
    poissonBinomialIntPMF_natCast] at h

/-- Shifted leave-one-out log-concavity on $\mathbb{N}$ at $D + 1$ for $D \ge 1$ (Appendix C,
line 358). -/
theorem poissonBinomialMeasure_leaveOneOut_logConcave_succ (p : ι → unitInterval) (i : ι)
    {D : ℕ} (hD : 1 ≤ D) :
    (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 1} *
        (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D + 1} ≤
      (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D} ^ 2 := by
  have h := poissonBinomialMeasure_leaveOneOut_logConcave p i (D := D + 1) (by omega)
  have hsub2 : D + 1 - 2 = D - 1 := by omega
  rwa [hsub2, Nat.add_sub_cancel] at h

end DecidableLeaveOneOut

end RecursionAndLogConcavity

/-! ### 3. Interior support positivity of Poisson–Binomial laws -/

section SupportPositivity

variable {ι : Type*} [Fintype ι]

/-- When every trial probability satisfies $0 < p_j < 1$, the Poisson–Binomial singleton probability
at $d \in \mathbb{N}$ is strictly positive if and only if $d \le |\iota|$. -/
theorem poissonBinomialMeasure_real_singleton_pos_iff {p : ι → unitInterval}
    (hp : ∀ j, (p j : ℝ) ∈ Ioo (0 : ℝ) 1) (d : ℕ) :
    0 < (TauCeti.Probability.poissonBinomialMeasure p).real {d} ↔ d ≤ Fintype.card ι := by
  classical
  have hne_iff := TauCeti.Probability.poissonBinomialMeasure_singleton_ne_zero_iff p d
  have h1_empty : (Finset.univ.filter fun j : ι ↦ p j = 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _ hj1
    have : (p j : ℝ) = 1 := by exact_mod_cast congrArg Subtype.val hj1
    exact (hp j).2.ne this
  have h0_univ : (Finset.univ.filter fun j : ι ↦ p j ≠ 0) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro j _ hj0
    have : (p j : ℝ) = 0 := by exact_mod_cast congrArg Subtype.val hj0
    exact (hp j).1.ne' this
  rw [h1_empty, h0_univ, Finset.card_empty, Finset.card_univ] at hne_iff
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨fun h ↦ (hne_iff.mp h.1.ne').2,
    fun hd ↦ ⟨pos_iff_ne_zero.mpr (hne_iff.mpr ⟨Nat.zero_le d, hd⟩), measure_lt_top _ _⟩⟩

/-- Under $0 < p_j < 1$, `(poissonBinomialMeasure p).real {d} > 0` for all $d \le |\iota|$. -/
theorem poissonBinomialMeasure_real_singleton_pos {p : ι → unitInterval}
    (hp : ∀ j, (p j : ℝ) ∈ Ioo (0 : ℝ) 1) {d : ℕ} (hd : d ≤ Fintype.card ι) :
    0 < (TauCeti.Probability.poissonBinomialMeasure p).real {d} :=
  (poissonBinomialMeasure_real_singleton_pos_iff hp d).mpr hd

/-- Under $0 < p_j < 1$, the leave-one-out Poisson–Binomial singleton mass at $d$ is strictly
positive whenever $d + 1 \le |\iota|$. -/
theorem poissonBinomialMeasure_leaveOneOut_real_singleton_pos [DecidableEq ι]
    {p : ι → unitInterval} (hp : ∀ j, (p j : ℝ) ∈ Ioo (0 : ℝ) 1) (i : ι) {d : ℕ}
    (hd : d + 1 ≤ Fintype.card ι) :
    0 < (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {d} := by
  have hcard : Fintype.card {j : ι // j ≠ i} = Fintype.card ι - 1 := by simp
  refine poissonBinomialMeasure_real_singleton_pos (fun j : {j : ι // j ≠ i} ↦ hp j.1) ?_
  rw [hcard]
  omega

end SupportPositivity

/-! ### 4. Section 2: Posterior update scores $p_i^\star$ and probability-space realization -/

section PosteriorUpdate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Poisson–Binomial probability ratio
$\xi_i = \mathbb{P}(\sum_{j \neq i} W_j = D - 1) / \mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D)$
from Equation (2) (`\label{eq:posterior}`, line 104), guarded at $D = 0$ so that $\xi_i = 0$ when
$D = 0$. -/
def posteriorRatioXi (p : ι → unitInterval) (D : ℕ) (i : ι) : ℝ :=
  if 1 ≤ D then
    (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 1} /
      (TauCeti.Probability.poissonBinomialMeasure p).real {D}
  else 0

/-- Unfolding formula for `posteriorRatioXi`. -/
lemma posteriorRatioXi_def (p : ι → unitInterval) (D : ℕ) (i : ι) :
    posteriorRatioXi p D i =
      if 1 ≤ D then
        (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 1} /
          (TauCeti.Probability.poissonBinomialMeasure p).real {D}
      else 0 :=
  rfl

/-- For $1 \le D$, `posteriorRatioXi p D i` equals the ratio of leave-one-out mass at $D - 1$ to
full Poisson–Binomial mass at $D$. -/
theorem posteriorRatioXi_of_one_le (p : ι → unitInterval) {D : ℕ} (hD : 1 ≤ D) (i : ι) :
    posteriorRatioXi p D i =
      (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 1} /
        (TauCeti.Probability.poissonBinomialMeasure p).real {D} := by
  rw [posteriorRatioXi_def, ite_eq_left hD]

/-- The exact posterior recalibrated score $p_i^\star = p_i \times \xi_i$ from Equation (2)
(`\label{eq:posterior}`, lines 98–103). -/
def posteriorScore (p : ι → unitInterval) (D : ℕ) (i : ι) : ℝ :=
  (p i : ℝ) * posteriorRatioXi p D i

/-- Unfolding formula for `posteriorScore`. -/
lemma posteriorScore_def (p : ι → unitInterval) (D : ℕ) (i : ι) :
    posteriorScore p D i = (p i : ℝ) * posteriorRatioXi p D i :=
  rfl

/-- Explicit ratio formula for `posteriorScore p D i` when $1 \le D$. -/
theorem posteriorScore_of_one_le (p : ι → unitInterval) {D : ℕ} (hD : 1 ≤ D) (i : ι) :
    posteriorScore p D i =
      (p i : ℝ) *
        (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 1} /
        (TauCeti.Probability.poissonBinomialMeasure p).real {D} := by
  rw [posteriorScore_def, posteriorRatioXi_of_one_le p hD i, mul_div_assoc]

/-- Joint probability identity on a probability space $(\Omega, P)$: for independent Bernoulli
random variables $W_j \sim \mathrm{Bern}(p_j)$ and $1 \le D$,
$\mathbb{P}\left(W_i = 1, \sum_{j \in \mathcal{V}} W_j = D\right) =
p_i \mathbb{P}\left(\sum_{j \neq i} W_j = D - 1\right)$. -/
theorem measureReal_inter_bernoulli_sum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ι → Ω → ℕ} {p : ι → unitInterval} (hindep : iIndepFun W P)
    (hW : ∀ j, HasLaw (W j) Ber((1 : ℕ), 0, p j) P) (i : ι) {D : ℕ} (hD : 1 ≤ D) :
    P.real {ω | W i ω = 1 ∧ ∑ j : ι, W j ω = D} =
      (p i : ℝ) *
        (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 1} := by
  let := hindep.isProbabilityMeasure
  let g : ℕ → ℝ := ({D} : Set ℕ).indicator 1
  have hint_eq := integral_mul_bernoulli_of_sum hindep hW i g
  have hWi_01 : ∀ᵐ ω ∂P, W i ω = 0 ∨ W i ω = 1 := by
    have hsupp : ∀ᵐ x ∂Ber((1 : ℕ), 0, p i), x = 0 ∨ x = 1 := by
      rw [ae_iff, bernoulliMeasure_def]
      simp
    exact (ae_map_iff (hW i).aemeasurable MeasurableSet.of_discrete).mp
      ((hW i).map_eq.symm ▸ hsupp)
  have hm_sum : AEMeasurable (fun ω ↦ ∑ j : ι, W j ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (hW j).aemeasurable
  have hnull_set : NullMeasurableSet {ω | W i ω = 1 ∧ ∑ j : ι, W j ω = D} P :=
    ((hW i).aemeasurable.nullMeasurable (MeasurableSet.singleton 1)).inter
      (hm_sum.nullMeasurable (MeasurableSet.singleton D))
  have hlhs : ∫ ω, g (∑ j : ι, W j ω) * (W i ω : ℝ) ∂P =
      P.real {ω | W i ω = 1 ∧ ∑ j : ι, W j ω = D} := by
    have hind : ∫ ω, ({ω | W i ω = 1 ∧ ∑ j : ι, W j ω = D} : Set Ω).indicator
        (fun _ ↦ (1 : ℝ)) ω ∂P =
        P.real {ω | W i ω = 1 ∧ ∑ j : ι, W j ω = D} := by
      rw [integral_indicator₀ hnull_set, setIntegral_const, smul_eq_mul, mul_one]
    rw [← hind]
    refine integral_congr_ae ?_
    filter_upwards [hWi_01] with ω hω
    dsimp [g]
    rcases hω with h0 | h1
    · by_cases hsum : ∑ j : ι, W j ω = D <;> simp [h0, hsum]
    · by_cases hsum : ∑ j : ι, W j ω = D <;> simp [h1, hsum]
  rw [← hlhs, hint_eq]
  rw [poissonBinomialMeasure_real_singleton_eq_elemPoly]
  by_cases hD_le : D ≤ Fintype.card ι
  · have hmem : D ∈ Finset.Icc 1 (Fintype.card ι) := Finset.mem_Icc.mpr ⟨hD, hD_le⟩
    rw [Finset.sum_eq_single D]
    · simp [g]
    · intro s _ hsD
      simp [g, hsD]
    · intro hnot
      exact (hnot hmem).elim
  · have hlt : Fintype.card {j : ι // j ≠ i} < D - 1 := by
      have hcard : Fintype.card {j : ι // j ≠ i} = Fintype.card ι - 1 := by simp
      have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
      rw [hcard]
      omega
    rw [poissonBinomialElemPoly_eq_zero_of_card_lt hlt, mul_zero]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs_le : s ≤ Fintype.card ι := (Finset.mem_Icc.mp hs).2
    have hsD : s ≠ D := by omega
    simp [g, hsD]

/-- **Equation (2) (`\label{eq:posterior}`, lines 98–103): Posterior recalibration update as a
conditional probability.**
For independent Bernoulli random variables $W_j \sim \mathrm{Bern}(p_j)$ on $(\Omega, P)$ and
$1 \le D$, the conditional probability
$\mathbb{P}(W_i = 1, \sum_{j} W_j = D) / \mathbb{P}(\sum_{j} W_j = D)$
equals $p_i \times \xi_i = p_i^\star$. -/
theorem condProb_bernoulli_given_sum_eq_posteriorScore {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ι → Ω → ℕ} {p : ι → unitInterval} (hindep : iIndepFun W P)
    (hW : ∀ j, HasLaw (W j) Ber((1 : ℕ), 0, p j) P) (i : ι) {D : ℕ} (hD : 1 ≤ D) :
    P.real {ω | W i ω = 1 ∧ ∑ j : ι, W j ω = D} / P.real {ω | ∑ j : ι, W j ω = D} =
      posteriorScore p D i := by
  have hlaw := hindep.hasLaw_sum_poissonBinomialMeasure hW
  have hden : P.real {ω | ∑ j : ι, W j ω = D} =
      (TauCeti.Probability.poissonBinomialMeasure p).real {D} := by
    rw [measureReal_def, measureReal_def, ← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable (MeasurableSet.singleton D)]
    rfl
  rw [measureReal_inter_bernoulli_sum_eq hindep hW i hD, hden,
    posteriorScore_of_one_le p hD i]

/-- **Equation (2) (`\label{eq:posterior}`, lines 98–103) via Mathlib's conditional probability
measure `ProbabilityTheory.cond`.**
For independent Bernoulli random variables $W_j \sim \mathrm{Bern}(p_j)$ on $(\Omega, P)$ and
$1 \le D$, the conditional probability
$(P[\mid \{\sum_{j} W_j = D\}]).{\mathrm{real}}\,\{W_i = 1\}$ equals
$p_i \times \xi_i = p_i^\star$. -/
theorem cond_bernoulli_given_sum_eq_posteriorScore {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ι → Ω → ℕ} {p : ι → unitInterval} (hindep : iIndepFun W P)
    (hW : ∀ j, HasLaw (W j) Ber((1 : ℕ), 0, p j) P) (i : ι) {D : ℕ} (hD : 1 ≤ D) :
    (P[| {ω | ∑ j : ι, W j ω = D}]).real {ω | W i ω = 1} = posteriorScore p D i := by
  have hnull : NullMeasurableSet {ω | W i ω = 1} (P.restrict {ω | ∑ j : ι, W j ω = D}) :=
    ((hW i).aemeasurable.nullMeasurable (MeasurableSet.singleton 1)).mono_ac
      Measure.restrict_le_self.absolutelyContinuous
  rw [measureReal_def, ProbabilityTheory.cond, smul_apply,
    Measure.restrict_apply₀ hnull, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    inv_mul_eq_div, ← measureReal_def, ← measureReal_def]
  exact condProb_bernoulli_given_sum_eq_posteriorScore hindep hW i hD

/-- **Automatic sum-to-$D$ property of the posterior scores $p_i^\star$ (Section 2, line 88, and
Section 3.1, line 126).**
Whenever $\mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D) \ne 0$, the posterior recalibrated scores
sum to $D$: $\sum_{i \in \mathcal{V}} p_i^\star = D$. -/
theorem sum_posteriorScore (p : ι → unitInterval) (D : ℕ)
    (hpos : (TauCeti.Probability.poissonBinomialMeasure p).real {D} ≠ 0) :
    ∑ i : ι, posteriorScore p D i = (D : ℝ) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp [posteriorScore_def, posteriorRatioXi_def]
  · simp_rw [posteriorScore_of_one_le p hD]
    rw [← Finset.sum_div, div_eq_iff hpos]
    simp_rw [poissonBinomialMeasure_real_singleton_eq_elemPoly]
    dsimp only [leaveOneOutParams]
    have hsum_filter :
        ∑ i : ι, (p i : ℝ) *
            poissonBinomialElemPoly (D - 1) (fun j : {j : ι // j ≠ i} ↦ (p j.1 : ℝ)) =
          ∑ i : ι, ∑ A ∈ (Finset.univ.powersetCard D).filter (i ∈ ·),
            (∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦
        (sum_filter_mem_poissonBinomialElemPoly i hD (fun j ↦ (p j : ℝ))).symm
    rw [hsum_filter, poissonBinomialElemPoly_def]
    calc
      ∑ i : ι, ∑ A ∈ (Finset.univ.powersetCard D).filter (i ∈ ·),
          (∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ))
        = ∑ i : ι, ∑ A ∈ Finset.univ.powersetCard D,
            if i ∈ A then (∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_filter]
      _ = ∑ A ∈ Finset.univ.powersetCard D,
            ∑ i : ι, if i ∈ A then (∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ)) else 0 :=
          Finset.sum_comm
      _ = ∑ A ∈ Finset.univ.powersetCard D,
            (D : ℝ) * ((∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ))) := by
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          have hcard : A.card = D := (Finset.mem_powersetCard.mp hA).2
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, hcard, nsmul_eq_mul]
      _ = (D : ℝ) * ∑ A ∈ Finset.univ.powersetCard D,
            ((∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ))) := by
          rw [← Finset.mul_sum]

end PosteriorUpdate

/-! ### 5. Section 3.1: Leave-one-out ratios $\phi_i$, Equation (3), Theorem 1, and Theorem 2 -/

section LeaveOneOutRatioAndBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The leave-one-out Poisson–Binomial probability ratio
$\phi_i = \frac{\mathbb{P}(\sum_{j \neq i} W_j = D)}{\mathbb{P}(\sum_{j \neq i} W_j = D - 1)}$
from Section 3.1 (line 112). -/
def leaveOneOutRatioPhi (p : ι → unitInterval) (D : ℕ) (i : ι) : ℝ :=
  (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D} /
    (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 1}

/-- Unfolding formula for `leaveOneOutRatioPhi`. -/
lemma leaveOneOutRatioPhi_def (p : ι → unitInterval) (D : ℕ) (i : ι) :
    leaveOneOutRatioPhi p D i =
      (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D} /
        (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 1} :=
  rfl

/-- `leaveOneOutRatioPhi p D i` is always nonnegative. -/
theorem leaveOneOutRatioPhi_nonneg (p : ι → unitInterval) (D : ℕ) (i : ι) :
    0 ≤ leaveOneOutRatioPhi p D i :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- Under $0 < p_k < 1$ and $1 \le D < |\iota|$, every leave-one-out ratio $\phi_i$ is strictly
positive. -/
theorem leaveOneOutRatioPhi_pos {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D < Fintype.card ι)
    (i : ι) :
    0 < leaveOneOutRatioPhi p D i := by
  rw [leaveOneOutRatioPhi_def]
  exact div_pos
    (poissonBinomialMeasure_leaveOneOut_real_singleton_pos hp i hD2)
    (poissonBinomialMeasure_leaveOneOut_real_singleton_pos hp i (by omega))

/-- **Pointwise identity in Equation (3) (`\label{eq:indswing}`, lines 120–125).**
For each $i \in \mathcal{V}$, evaluating the single-unit logit shift $f(p_i, \cdot)$ at the
leave-one-out ratio $\phi_i$ produces the exact posterior probability $p_i^\star$:
$f(p_i, \phi_i) = \frac{1}{1 + \frac{1 - p_i}{p_i} \phi_i} = p_i^\star$. -/
theorem logitShiftUnit_leaveOneOutRatioPhi {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D ≤ Fintype.card ι)
    (i : ι) :
    logitShiftUnit (p i : ℝ) (leaveOneOutRatioPhi p D i) = posteriorScore p D i := by
  have hp0 : (p i : ℝ) ≠ 0 := (hp i).1.ne'
  have hden_sub : 0 <
      (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 1} :=
    poissonBinomialMeasure_leaveOneOut_real_singleton_pos hp i (by omega)
  have hrec := poissonBinomialMeasure_real_singleton_recursion p i hD1
  rw [logitShiftUnit_eq_div hp0, leaveOneOutRatioPhi_def, posteriorScore_of_one_le p hD1 i]
  have hcomb : (p i : ℝ) + (1 - (p i : ℝ)) *
      ((TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D} /
        (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 1}) =
      (TauCeti.Probability.poissonBinomialMeasure p).real {D} /
        (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 1} := by
    rw [hrec]
    field_simp [hden_sub.ne']
  rw [hcomb, div_div_eq_mul_div]

/-- **Aggregate identity in Equation (3) (`\label{eq:indswing}`, lines 120–127).**
Summing $f(p_i, \phi_i)$ across all $i \in \mathcal{V}$ equals $\sum_{i \in \mathcal{V}} p_i^\star$
and equals the observed vote total $D$. -/
theorem sum_logitShiftUnit_leaveOneOutRatioPhi {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D ≤ Fintype.card ι) :
    ∑ i : ι, logitShiftUnit (p i : ℝ) (leaveOneOutRatioPhi p D i) = (D : ℝ) := by
  have hcongr : ∑ i : ι, logitShiftUnit (p i : ℝ) (leaveOneOutRatioPhi p D i) =
      ∑ i : ι, posteriorScore p D i :=
    Finset.sum_congr rfl fun i _ ↦ logitShiftUnit_leaveOneOutRatioPhi hp hD1 hD2 i
  rw [hcongr]
  exact sum_posteriorScore p D (poissonBinomialMeasure_real_singleton_pos hp hD2).ne'

/-- Vector-form restatement of Equation (3) (`\label{eq:indswing}`, Appendix B line 334):
$g(\boldsymbol{p}, \boldsymbol{\phi}) = D$. -/
theorem logitShiftVecSum_leaveOneOutRatioPhi {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D ≤ Fintype.card ι) :
    logitShiftVecSum (fun i ↦ (p i : ℝ)) (leaveOneOutRatioPhi p D) = (D : ℝ) :=
  sum_logitShiftUnit_leaveOneOutRatioPhi hp hD1 hD2

/-- **Lower bound of Theorem 1 (`\label{thm:boundsOnAlpha}`, Appendix B `\label{sec:prfThm1}`).**
Any $\alpha \ge 0$ solving $h(\alpha) = D$ satisfies
$\min_{i \in \mathcal{V}} \phi_i \le \alpha$. -/
theorem inf'_leaveOneOutRatioPhi_le_of_logitShiftSum_eq [Nonempty ι] {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D ≤ Fintype.card ι)
    {α : ℝ} (hα : 0 ≤ α) (heq : logitShiftSum (fun i ↦ (p i : ℝ)) α = (D : ℝ)) :
    Finset.univ.inf' Finset.univ_nonempty (leaveOneOutRatioPhi p D) ≤ α := by
  by_contra! hlt
  have hle_all : ∀ i : ι, α ≤ leaveOneOutRatioPhi p D i := fun i ↦
    hlt.le.trans (Finset.inf'_le (leaveOneOutRatioPhi p D) (Finset.mem_univ i))
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hlt_i₀ : α < leaveOneOutRatioPhi p D i₀ :=
    hlt.trans_le (Finset.inf'_le (leaveOneOutRatioPhi p D) (Finset.mem_univ i₀))
  have hstrict := logitShiftVecSum_lt_of_le_of_lt hp (fun _ ↦ hα) hle_all hlt_i₀
  rw [logitShiftVecSum_const, heq, logitShiftVecSum_leaveOneOutRatioPhi hp hD1 hD2] at hstrict
  exact lt_irrefl (D : ℝ) hstrict

/-- **Upper bound of Theorem 1 (`\label{thm:boundsOnAlpha}`, Appendix B `\label{sec:prfThm1}`).**
Any $\alpha \in \mathbb{R}$ solving $h(\alpha) = D$ satisfies
$\alpha \le \max_{i \in \mathcal{V}} \phi_i$. -/
theorem le_sup'_leaveOneOutRatioPhi_of_logitShiftSum_eq [Nonempty ι] {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D ≤ Fintype.card ι)
    {α : ℝ} (heq : logitShiftSum (fun i ↦ (p i : ℝ)) α = (D : ℝ)) :
    α ≤ Finset.univ.sup' Finset.univ_nonempty (leaveOneOutRatioPhi p D) := by
  by_contra! hgt
  have hle_all : ∀ i : ι, leaveOneOutRatioPhi p D i ≤ α := fun i ↦
    (Finset.le_sup' (leaveOneOutRatioPhi p D) (Finset.mem_univ i)).trans hgt.le
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hlt_i₀ : leaveOneOutRatioPhi p D i₀ < α :=
    (Finset.le_sup' (leaveOneOutRatioPhi p D) (Finset.mem_univ i₀)).trans_lt hgt
  have hstrict := logitShiftVecSum_lt_of_le_of_lt hp
    (fun i ↦ leaveOneOutRatioPhi_nonneg p D i) hle_all hlt_i₀
  rw [logitShiftVecSum_const, heq, logitShiftVecSum_leaveOneOutRatioPhi hp hD1 hD2] at hstrict
  exact lt_irrefl (D : ℝ) hstrict

/-- **Theorem 1 (`\label{thm:boundsOnAlpha}`, lines 148–151, and Appendix B `\label{sec:prfThm1}`,
lines 332–335): Bounds on the logit-shift multiplier $\alpha$.**
The value of $\alpha$ solving Equation (1) (`\label{eq:basicSwing}`, $h(\alpha) = D$) lies between
the minimum and maximum of the individual leave-one-out ratios $\phi_i$:
$\min_i \frac{\mathbb{P}(\sum_{j \neq i} W_j = D)}{\mathbb{P}(\sum_{j \neq i} W_j = D - 1)} \le
\alpha \le
\max_i \frac{\mathbb{P}(\sum_{j \neq i} W_j = D)}{\mathbb{P}(\sum_{j \neq i} W_j = D - 1)}$. -/
theorem bounds_on_alpha [Nonempty ι] {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D < Fintype.card ι) :
    Finset.univ.inf' Finset.univ_nonempty (leaveOneOutRatioPhi p D) ≤
        logitShiftAlpha (fun i ↦ (p i : ℝ)) (D : ℝ) ∧
      logitShiftAlpha (fun i ↦ (p i : ℝ)) (D : ℝ) ≤
        Finset.univ.sup' Finset.univ_nonempty (leaveOneOutRatioPhi p D) := by
  have hD0_real : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hD1_real : (D : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hD2
  have hα_pos := (logitShiftAlpha_pos (fun i ↦ (p i : ℝ)) (D : ℝ)).le
  have hα_eq := logitShiftSum_logitShiftAlpha hp hD0_real hD1_real
  exact ⟨inf'_leaveOneOutRatioPhi_le_of_logitShiftSum_eq hp hD1 hD2.le hα_pos hα_eq,
    le_sup'_leaveOneOutRatioPhi_of_logitShiftSum_eq hp hD1 hD2.le hα_eq⟩

/-- **Cross-multiplied upper bound from Appendix C (Equation (7) `\label{bigIneq}` and line 355).**
For any $i \in \iota$ and $D \ge 1$,
$\mathbb{P}\left(\sum_{j \neq i} W_j = D\right)
\mathbb{P}\left(\sum_{j \in \mathcal{V}} W_j = D - 1\right) \le
\mathbb{P}\left(\sum_{j \in \mathcal{V}} W_j = D\right)
\mathbb{P}\left(\sum_{j \neq i} W_j = D - 1\right)$. -/
theorem leaveOneOut_mul_full_sub_one_le (p : ι → unitInterval) (i : ι) {D : ℕ} (hD : 1 ≤ D) :
    (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D} *
        (TauCeti.Probability.poissonBinomialMeasure p).real {D - 1} ≤
      (TauCeti.Probability.poissonBinomialMeasure p).real {D} *
        (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 1} := by
  have hlc := poissonBinomialIntPMF_leaveOneOut_logConcave p i (D : ℤ)
  have hrec1 := poissonBinomialIntPMF_recursion p i ((D : ℤ) - 1)
  have hrec2 := poissonBinomialIntPMF_recursion p i (D : ℤ)
  have hsub1 : (D : ℤ) - 1 - 1 = (D : ℤ) - 2 := by ring
  rw [hsub1] at hrec1
  have hp0 : 0 ≤ (p i : ℝ) := (p i).2.1
  have hbig :
      poissonBinomialIntPMF (leaveOneOutParams p i) (D : ℤ) *
          ((p i : ℝ) * poissonBinomialIntPMF (leaveOneOutParams p i) ((D : ℤ) - 2) +
            (1 - (p i : ℝ)) * poissonBinomialIntPMF (leaveOneOutParams p i) ((D : ℤ) - 1)) ≤
        ((p i : ℝ) * poissonBinomialIntPMF (leaveOneOutParams p i) ((D : ℤ) - 1) +
            (1 - (p i : ℝ)) * poissonBinomialIntPMF (leaveOneOutParams p i) (D : ℤ)) *
          poissonBinomialIntPMF (leaveOneOutParams p i) ((D : ℤ) - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hlc hp0]
  rw [← hrec1, ← hrec2] at hbig
  have hcast : (D : ℤ) - 1 = ((D - 1 : ℕ) : ℤ) := by omega
  rwa [hcast, poissonBinomialIntPMF_natCast, poissonBinomialIntPMF_natCast,
    poissonBinomialIntPMF_natCast, poissonBinomialIntPMF_natCast] at hbig

/-- **Cross-multiplied lower bound from Appendix C (line 358, incrementing $D$ by $1$).**
For any $i \in \iota$ and $D \ge 1$,
$\mathbb{P}\left(\sum_{j \in \mathcal{V}} W_j = D + 1\right)
\mathbb{P}\left(\sum_{j \neq i} W_j = D - 1\right) \le
\mathbb{P}\left(\sum_{j \neq i} W_j = D\right)
\mathbb{P}\left(\sum_{j \in \mathcal{V}} W_j = D\right)$. -/
theorem full_add_one_mul_leaveOneOut_sub_one_le (p : ι → unitInterval) (i : ι)
    {D : ℕ} (hD : 1 ≤ D) :
    (TauCeti.Probability.poissonBinomialMeasure p).real {D + 1} *
        (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 1} ≤
      (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D} *
        (TauCeti.Probability.poissonBinomialMeasure p).real {D} := by
  have hlc := poissonBinomialMeasure_leaveOneOut_logConcave_succ p i hD
  have hrec1 := poissonBinomialMeasure_real_singleton_recursion p i hD
  have hrec2 := poissonBinomialMeasure_real_singleton_recursion p i (D := D + 1) (by omega)
  rw [Nat.add_sub_cancel] at hrec2
  have h1p : 0 ≤ 1 - (p i : ℝ) := sub_nonneg.mpr (p i).2.2
  rw [hrec1, hrec2]
  nlinarith [mul_le_mul_of_nonneg_left hlc h1p]

/-- **Theorem 2 (`\label{thm:boundsOnPhi}`, lines 165–168, and Appendix C `\label{sec:prfThm2}`,
lines 337–359): Uniform bounds on the leave-one-out ratios $\phi_i$.**
For any choice of $i \in \mathcal{V}$ and $1 \le D \le |\mathcal{V}|$ (with $0 < p_k < 1$):
$\mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D + 1) / \mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D)
\le \mathbb{P}(\sum_{j \neq i} W_j = D) / \mathbb{P}(\sum_{j \neq i} W_j = D - 1) \le
\mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D) / \mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D - 1)$. -/
theorem bounds_on_phi {p : ι → unitInterval} (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1)
    {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D ≤ Fintype.card ι) (i : ι) :
    (TauCeti.Probability.poissonBinomialMeasure p).real {D + 1} /
        (TauCeti.Probability.poissonBinomialMeasure p).real {D} ≤
      leaveOneOutRatioPhi p D i ∧
    leaveOneOutRatioPhi p D i ≤
      (TauCeti.Probability.poissonBinomialMeasure p).real {D} /
        (TauCeti.Probability.poissonBinomialMeasure p).real {D - 1} := by
  have hfull_D : 0 < (TauCeti.Probability.poissonBinomialMeasure p).real {D} :=
    poissonBinomialMeasure_real_singleton_pos hp hD2
  have hfull_sub : 0 < (TauCeti.Probability.poissonBinomialMeasure p).real {D - 1} :=
    poissonBinomialMeasure_real_singleton_pos hp (by omega)
  have hleave_sub : 0 <
      (TauCeti.Probability.poissonBinomialMeasure (leaveOneOutParams p i)).real {D - 1} :=
    poissonBinomialMeasure_leaveOneOut_real_singleton_pos hp i (by omega)
  rw [leaveOneOutRatioPhi_def]
  refine ⟨(div_le_div_iff₀ hfull_D hleave_sub).mpr
    (full_add_one_mul_leaveOneOut_sub_one_le p i hD1),
    (div_le_div_iff₀ hleave_sub hfull_sub).mpr
    (leaveOneOut_mul_full_sub_one_le p i hD1)⟩

/-- Order preservation of the exact posterior recalibrated probabilities $p_i^\star$ (Section 5,
line 289): for $0 < p_k < 1$ and $1 \le D < |\iota|$, $p_i^\star \le p_j^\star \iff p_i \le p_j$. -/
theorem posteriorScore_le_posteriorScore_iff {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D < Fintype.card ι)
    (i j : ι) :
    posteriorScore p D i ≤ posteriorScore p D j ↔ (p i : ℝ) ≤ (p j : ℝ) := by
  by_cases hij : i = j
  · subst hij; simp
  · have hfull_D : 0 < (TauCeti.Probability.poissonBinomialMeasure p).real {D} :=
      poissonBinomialMeasure_real_singleton_pos hp hD2.le
    rw [posteriorScore_of_one_le p hD1 i, posteriorScore_of_one_le p hD1 j,
      div_le_div_iff_of_pos_right hfull_D]
    let p_ij : {k : ι // k ≠ i ∧ k ≠ j} → unitInterval := fun k ↦ p k.1
    have hpoly_i : (∏ k : {k : ι // k ≠ i}, bernoulliFactor (leaveOneOutParams p i k : ℝ)) =
        bernoulliFactor (p j : ℝ) *
          ∏ k : {k : ι // k ≠ i ∧ k ≠ j}, bernoulliFactor (p_ij k : ℝ) := by
      let j_sub : {k : ι // k ≠ i} := ⟨j, Ne.symm hij⟩
      rw [← Finset.mul_prod_erase Finset.univ
        (fun k : {k : ι // k ≠ i} ↦ bernoulliFactor (leaveOneOutParams p i k : ℝ))
        (Finset.mem_univ j_sub)]
      congr 1
      refine Finset.prod_bij (fun k hk ↦ (⟨k.1, ⟨k.2, ?_⟩⟩ : {k : ι // k ≠ i ∧ k ≠ j}))
        ?_ ?_ ?_ ?_
      · intro hkj
        exact (Finset.ne_of_mem_erase hk) (Subtype.ext hkj)
      · intro _ _; exact Finset.mem_univ _
      · rintro ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ _ h; cases h; rfl
      · rintro ⟨k, hki, hkj⟩ _
        exact ⟨⟨k, hki⟩, Finset.mem_erase.mpr
          ⟨fun h ↦ hkj (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
      · intro _ _; rfl
    have hpoly_j : (∏ k : {k : ι // k ≠ j}, bernoulliFactor (leaveOneOutParams p j k : ℝ)) =
        bernoulliFactor (p i : ℝ) *
          ∏ k : {k : ι // k ≠ i ∧ k ≠ j}, bernoulliFactor (p_ij k : ℝ) := by
      let i_sub : {k : ι // k ≠ j} := ⟨i, hij⟩
      rw [← Finset.mul_prod_erase Finset.univ
        (fun k : {k : ι // k ≠ j} ↦ bernoulliFactor (leaveOneOutParams p j k : ℝ))
        (Finset.mem_univ i_sub)]
      congr 1
      refine Finset.prod_bij (fun k hk ↦ (⟨k.1, ⟨?_, k.2⟩⟩ : {k : ι // k ≠ i ∧ k ≠ j}))
        ?_ ?_ ?_ ?_
      · intro hki
        exact (Finset.ne_of_mem_erase hk) (Subtype.ext hki)
      · intro _ _; exact Finset.mem_univ _
      · rintro ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ _ h; cases h; rfl
      · rintro ⟨k, hki, hkj⟩ _
        exact ⟨⟨k, hkj⟩, Finset.mem_erase.mpr
          ⟨fun h ↦ hki (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
      · intro _ _; rfl
    let Q := ∏ k : {k : ι // k ≠ i ∧ k ≠ j}, bernoulliFactor (p_ij k : ℝ)
    have hQ_pos : 0 < Q.coeff (D - 1) := by
      rw [coeff_prod_bernoulliFactor_eq_poissonBinomialMeasure p_ij (D - 1)]
      refine poissonBinomialMeasure_real_singleton_pos
        (fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ hp k.1) ?_
      have hcard : Fintype.card {k : ι // k ≠ i ∧ k ≠ j} = Fintype.card ι - 2 := by
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun k : ι ↦ k ≠ i ∧ k ≠ j) =
            (Finset.univ.erase i).erase j := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
        rw [hfilt,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
        omega
      rw [hcard]
      omega
    rw [← coeff_prod_bernoulliFactor_eq_poissonBinomialMeasure (leaveOneOutParams p i) (D - 1),
      ← coeff_prod_bernoulliFactor_eq_poissonBinomialMeasure (leaveOneOutParams p j) (D - 1),
      hpoly_i, hpoly_j]
    rcases eq_or_lt_of_le hD1 with hD_eq1 | hD_gt1
    · subst hD_eq1
      simp only [Nat.sub_self, coeff_bernoulliFactor_mul_zero]
      constructor <;> intro h <;> nlinarith [hQ_pos]
    · rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ D - 1) with ⟨d, hd⟩
      rw [hd, coeff_bernoulliFactor_mul_succ, coeff_bernoulliFactor_mul_succ, ← hd]
      constructor <;> intro h <;> nlinarith [hQ_pos]

/-- Strict order preservation of the exact posterior recalibrated probabilities $p_i^\star$
(Section 5, line 289): for $0 < p_k < 1$ and $1 \le D < |\iota|$,
$p_i^\star < p_j^\star \iff p_i < p_j$. -/
theorem posteriorScore_lt_posteriorScore_iff {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D < Fintype.card ι)
    (i j : ι) :
    posteriorScore p D i < posteriorScore p D j ↔ (p i : ℝ) < (p j : ℝ) := by
  rw [← not_le, posteriorScore_le_posteriorScore_iff hp hD1 hD2 j i, not_le]

end LeaveOneOutRatioAndBounds

end Papers.arxiv_2112_06674

end
