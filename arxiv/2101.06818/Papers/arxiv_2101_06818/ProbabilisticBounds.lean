module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arvind K. Saibaba,
   "Approximating monomials using Chebyshev polynomials", arXiv:2101.06818 (v1),
   https://arxiv.org/abs/2101.06818. Original paper copyright (c) 2021 Arvind K. Saibaba,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Binomial Partial-Sum Bound and Probabilistic Representations

This module formalizes the binomial partial-sum error bound $p_{n,k}$ from Section 1 and its
probabilistic upper-tail and Newman--Rivlin representations from Section 4 of Arvind K. Saibaba,
*Approximating monomials using Chebyshev polynomials* (`arXiv:2101.06818v1`).

For natural numbers $n, k \in \mathbb{N}$, the monomial approximation error bound is
$$p_{n,k} = 2^{1-n} \sum_{j = \lfloor (n+k)/2 \rfloor + 1}^{n} \binom{n}{j}.$$
Under a fair-coin binomial law $X \sim \mathrm{Bin}(n, 1/2)$ (realized, for instance, as the sum
of $n$ mutually independent $\{1, 0\}$-valued Bernoulli trials), $p_{n,k}$ equals twice the
upper-tail probability $\mathbb{P}(\lfloor (n+k)/2 \rfloor + 1 \le X \le n)$ and equals the
Newman--Rivlin probability $\mathbb{P}(|2X - n| > k)$ that the magnitude of the difference between
heads and tails exceeds $k$. All statements are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_06818.monomialApproxBound`: the normalized upper binomial partial sum
  $p_{n,k}$, together with basic algebraic and monotonicity properties
  (`Papers.arxiv_2101_06818.monomialApproxBound_def`,
  `Papers.arxiv_2101_06818.monomialApproxBound_eq_div_pow`,
  `Papers.arxiv_2101_06818.monomialApproxBound_of_le`,
  `Papers.arxiv_2101_06818.monomialApproxBound_nonneg`,
  `Papers.arxiv_2101_06818.monomialApproxBound_pos`,
  `Papers.arxiv_2101_06818.monomialApproxBound_le_one`,
  `Papers.arxiv_2101_06818.monomialApproxBound_anti`,
  `Papers.arxiv_2101_06818.monomialApproxBound_pred_self`).
- `Papers.arxiv_2101_06818.fairCoinProb`: the fair-coin parameter $1/2 \in [0, 1]$
  (`unitInterval`), together with `Papers.arxiv_2101_06818.fairCoinProb_def` and
  `Papers.arxiv_2101_06818.coe_fairCoinProb`.
- `Papers.arxiv_2101_06818.hasLaw_sum_range_binomial_of_bernoulli`,
  `Papers.arxiv_2101_06818.hasLaw_sum_range_map_cast_binomial_of_bernoulli`,
  `Papers.arxiv_2101_06818.hasLaw_eval_infinitePi_bernoulli`,
  `Papers.arxiv_2101_06818.iIndepFun_eval_infinitePi_bernoulli`: sums of $n$ independent
  $\{1, 0\}$-valued Bernoulli random variables follow the binomial distribution, inhabited on the
  canonical infinite product space $\mathbb{N} \to \mathbb{N}$.
- `Papers.arxiv_2101_06818.monomialApproxBound_eq_two_mul_prob_Icc`,
  `Papers.arxiv_2101_06818.two_mul_prob_Icc_le_two_mul_prob_ge`,
  `Papers.arxiv_2101_06818.monomialApproxBound_le_two_mul_prob_ge`,
  `Papers.arxiv_2101_06818.monomialApproxBound_eq_prob_abs_two_mul_sub_gt`,
  `Papers.arxiv_2101_06818.monomialApproxBound_eq_prob_abs_heads_sub_tails_gt`: binomial
  upper-tail and Newman--Rivlin heads-minus-tails probabilistic representations of $p_{n,k}$.

## Source correspondence

- `main.tex`, Section 1 (``, lines 46--48):
  definition of $p_{n,k}$ (`Papers.arxiv_2101_06818.monomialApproxBound`,
  `Papers.arxiv_2101_06818.monomialApproxBound_eq_div_pow`).
- `main.tex`, Section 4 (``, lines 111--118):
  Newman--Rivlin heads-minus-tails interpretation
  (`Papers.arxiv_2101_06818.monomialApproxBound_eq_prob_abs_two_mul_sub_gt`,
  `Papers.arxiv_2101_06818.monomialApproxBound_eq_prob_abs_heads_sub_tails_gt`),
  sum of independent Bernoulli trials
  (`Papers.arxiv_2101_06818.hasLaw_sum_range_binomial_of_bernoulli`), and upper-tail
  representation and relaxation
  (`Papers.arxiv_2101_06818.monomialApproxBound_eq_two_mul_prob_Icc`,
  `Papers.arxiv_2101_06818.two_mul_prob_Icc_le_two_mul_prob_ge`,
  `Papers.arxiv_2101_06818.monomialApproxBound_le_two_mul_prob_ge`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_06818

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### The Binomial Partial-Sum Bound `p_{n,k}` -/

/-- The normalized upper binomial partial sum
$p_{n,k} = 2^{1-n} \sum_{j = \lfloor (n+k)/2 \rfloor + 1}^{n} \binom{n}{j}$
bounding the uniform error of approximating $x^n$ on $[-1, 1]$ by polynomials of degree at most
$k$. -/
noncomputable def monomialApproxBound (n k : ℕ) : ℝ :=
  (2 : ℝ) ^ (1 - (n : ℤ)) * ∑ j ∈ Finset.Icc ((n + k) / 2 + 1) n, (n.choose j : ℝ)

/-- Unfolding equation for `Papers.arxiv_2101_06818.monomialApproxBound`. -/
theorem monomialApproxBound_def (n k : ℕ) :
    monomialApproxBound n k =
      (2 : ℝ) ^ (1 - (n : ℤ)) * ∑ j ∈ Finset.Icc ((n + k) / 2 + 1) n, (n.choose j : ℝ) := by
  rfl

/-- For $n \ge 1$, the prefactor $2^{1-n}$ in `monomialApproxBound` coincides with
$1 / 2^{n-1}$. -/
theorem monomialApproxBound_eq_div_pow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    monomialApproxBound n k =
      (1 / (2 : ℝ) ^ (n - 1)) * ∑ j ∈ Finset.Icc ((n + k) / 2 + 1) n, (n.choose j : ℝ) := by
  rw [monomialApproxBound_def]
  congr 1
  have hexp : (1 - (n : ℤ)) = -((n - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast, one_div]

/-- Whenever $n \le k$, the summation range in $p_{n,k}$ is empty and therefore
$p_{n,k} = 0$. -/
@[simp, grind =]
theorem monomialApproxBound_of_le {n k : ℕ} (h : n ≤ k) :
    monomialApproxBound n k = 0 := by
  rw [monomialApproxBound_def, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, mul_zero]

/-- The bound $p_{n,k}$ is nonnegative for all $n, k \in \mathbb{N}$. -/
theorem monomialApproxBound_nonneg (n k : ℕ) : 0 ≤ monomialApproxBound n k := by
  rw [monomialApproxBound_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  positivity

/-- Whenever $k < n$, the summation range in $p_{n,k}$ contains $j = n$ and therefore
$p_{n,k} > 0$. -/
theorem monomialApproxBound_pos {n k : ℕ} (hk : k < n) : 0 < monomialApproxBound n k := by
  rw [monomialApproxBound_def]
  refine mul_pos (by positivity) (Finset.sum_pos' (fun j _ ↦ by positivity) ⟨n, ?_, ?_⟩)
  · simp only [Finset.mem_Icc]
    omega
  · simp

/-- For every $n \ge 1$ and $k \in \mathbb{N}$, $p_{n,k} \le 1$. -/
theorem monomialApproxBound_le_one {n k : ℕ} (hn : 1 ≤ n) : monomialApproxBound n k ≤ 1 := by
  by_cases hnk : n ≤ k
  · rw [monomialApproxBound_of_le hnk]
    exact zero_le_one
  push Not at hnk
  let m := (n + k) / 2 + 1
  have h2m : n < 2 * m := by omega
  have hdisj : Disjoint (Finset.Icc m n) (Finset.image (fun j ↦ n - j) (Finset.Icc m n)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_image.mp hj2 with ⟨i, hi, rfl⟩
    simp only [Finset.mem_Icc] at hj1 hi
    omega
  have hsub :
      Finset.Icc m n ∪ Finset.image (fun j ↦ n - j) (Finset.Icc m n) ⊆ Finset.range (n + 1) := by
    intro j hj
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image, Finset.mem_range] at hj ⊢
    rcases hj with hj | ⟨i, hi, rfl⟩ <;> omega
  have hinj : Set.InjOn (fun j ↦ n - j) (Finset.Icc m n : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    dsimp only at hij
    omega
  have himg :
      ∑ j ∈ Finset.image (fun j ↦ n - j) (Finset.Icc m n), (n.choose j : ℝ) =
        ∑ j ∈ Finset.Icc m n, (n.choose j : ℝ) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [Nat.choose_symm hj.2]
  have htwo_sum : 2 * ∑ j ∈ Finset.Icc m n, (n.choose j : ℝ) ≤ (2 : ℝ) ^ n := by
    calc
      2 * ∑ j ∈ Finset.Icc m n, (n.choose j : ℝ)
        = ∑ j ∈ Finset.Icc m n, (n.choose j : ℝ) +
            ∑ j ∈ Finset.image (fun j ↦ n - j) (Finset.Icc m n), (n.choose j : ℝ) := by
          rw [himg, two_mul]
      _ = ∑ j ∈ Finset.Icc m n ∪ Finset.image (fun j ↦ n - j) (Finset.Icc m n),
            (n.choose j : ℝ) := (Finset.sum_union hdisj).symm
      _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (2 : ℝ) ^ n := by exact_mod_cast Nat.sum_range_choose n
  rw [monomialApproxBound_eq_div_pow hn]
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  rw [one_div, inv_mul_le_iff₀ hpos, mul_one]
  linarith

/-- For fixed $n \in \mathbb{N}$, the bound $k \mapsto p_{n,k}$ is antitone. -/
theorem monomialApproxBound_anti (n : ℕ) : Antitone (monomialApproxBound n) := by
  intro k₁ k₂ hk
  rw [monomialApproxBound_def, monomialApproxBound_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
  refine Finset.Icc_subset_Icc_left ?_
  omega

/-- At $k = n - 1$ for $n \ge 1$, the sum in $p_{n,n-1}$ reduces to the single term $j = n$,
giving $p_{n,n-1} = 2^{1-n}$. -/
theorem monomialApproxBound_pred_self {n : ℕ} (hn : 1 ≤ n) :
    monomialApproxBound n (n - 1) = (2 : ℝ) ^ (1 - (n : ℤ)) := by
  rw [monomialApproxBound_def]
  have hmid : (n + (n - 1)) / 2 + 1 = n := by omega
  rw [hmid, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, mul_one]

/-! ### Fair-Coin Parameter and Independent Bernoulli Trials -/

/-- The fair-coin success probability $1/2 \in [0, 1]$. -/
noncomputable def fairCoinProb : unitInterval :=
  ⟨1 / 2, by norm_num⟩

/-- Unfolding equation for `Papers.arxiv_2101_06818.fairCoinProb`. -/
theorem fairCoinProb_def : fairCoinProb = (⟨1 / 2, by norm_num⟩ : unitInterval) := by
  rfl

/-- Real coercion of `Papers.arxiv_2101_06818.fairCoinProb`. -/
@[simp, grind =]
theorem coe_fairCoinProb : (fairCoinProb : ℝ) = 1 / 2 := by
  rfl

private lemma binomial_real_singleton_fairCoinProb {n j : ℕ} (hj : j ≤ n) :
    (binomial n fairCoinProb).real {j} = (n.choose j : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
  rw [binomial_real_singleton, coe_fairCoinProb]
  have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by ring
  rw [h1, mul_assoc, ← pow_add, Nat.add_sub_of_le hj, one_div, inv_pow]

/-- On the canonical infinite product space $\mathbb{N} \to \alpha$ equipped with the infinite
product of Bernoulli laws $\mathrm{Ber}(a, b, p)$, each coordinate projection $i$ has law
$\mathrm{Ber}(a, b, p)$. -/
theorem hasLaw_eval_infinitePi_bernoulli {α : Type*} [MeasurableSpace α]
    (a b : α) (p : unitInterval) (i : ℕ) :
    HasLaw (fun ω : ℕ → α ↦ ω i) (bernoulliMeasure a b p)
      (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure a b p) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliMeasure a b p) i).hasLaw

/-- On the canonical infinite product space $\mathbb{N} \to \alpha$ equipped with the infinite
product of Bernoulli laws $\mathrm{Ber}(a, b, p)$, the coordinate projections form a mutually
independent sequence. -/
theorem iIndepFun_eval_infinitePi_bernoulli {α : Type*} [MeasurableSpace α]
    (a b : α) (p : unitInterval) :
    iIndepFun (fun (i : ℕ) (ω : ℕ → α) ↦ ω i)
      (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure a b p) :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliMeasure a b p) (X := fun _ x ↦ x)
    (fun _ ↦ measurable_id)

section BernoulliSum

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The sum $\sum_{i=0}^{n-1} X_i$ of $n$ mutually independent $\{1, 0\}$-valued Bernoulli random
variables with parameter $p \in [0, 1]$ follows the binomial distribution $\mathrm{Bin}(n, p)$. -/
theorem hasLaw_sum_range_binomial_of_bernoulli
    {X : ℕ → Ω → ℕ} {p : unitInterval} {n : ℕ}
    (hindep : iIndepFun X P)
    (hX : ∀ i < n, HasLaw (X i) (bernoulliMeasure 1 0 p) P) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) (binomial n p) P := by
  have hindep_fin : iIndepFun (fun j : Fin n ↦ X j.val) P :=
    hindep.precomp Fin.val_injective
  have hlaw_fin : ∀ j : Fin n, HasLaw (X j.val) (bernoulliMeasure 1 0 p) P :=
    fun j ↦ hX j.val j.isLt
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep_fin hlaw_fin
  rw [Fintype.card_fin] at hsum
  refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) n).symm

/-- Real-valued version of `hasLaw_sum_range_binomial_of_bernoulli`: the sum of $n$ mutually
independent $\{1, 0\}$-valued real Bernoulli random variables with parameter $p$ follows the real
binomial law $\mathrm{Bin}(\mathbb{R}, n, p)$. -/
theorem hasLaw_sum_range_map_cast_binomial_of_bernoulli
    {X : ℕ → Ω → ℝ} {p : unitInterval} {n : ℕ}
    (hindep : iIndepFun X P)
    (hX : ∀ i < n, HasLaw (X i) (bernoulliMeasure 1 0 p) P) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) ((binomial n p).map (Nat.cast : ℕ → ℝ)) P := by
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure 1 0 p
  have hY_nat : HasLaw (fun ω : ℕ → ℕ ↦ ∑ i ∈ Finset.range n, ω i) (binomial n p) P₀ :=
    hasLaw_sum_range_binomial_of_bernoulli (iIndepFun_eval_infinitePi_bernoulli 1 0 p)
      (fun i _ ↦ hasLaw_eval_infinitePi_bernoulli 1 0 p i)
  have hcast_bin : HasLaw (Nat.cast : ℕ → ℝ) ((binomial n p).map (Nat.cast : ℕ → ℝ))
      (binomial n p) := ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hY_real : HasLaw (fun ω : ℕ → ℕ ↦ ∑ i ∈ Finset.range n, (ω i : ℝ))
      ((binomial n p).map (Nat.cast : ℕ → ℝ)) P₀ := by
    simpa only [Function.comp_def, Nat.cast_sum] using hcast_bin.comp hY_nat
  have hindep_fin : iIndepFun (fun j : Fin n ↦ X j.val) P :=
    hindep.precomp Fin.val_injective
  have hindep_Y : iIndepFun (fun (j : Fin n) (ω : ℕ → ℕ) ↦ (ω j.val : ℝ)) P₀ :=
    ((iIndepFun_eval_infinitePi_bernoulli 1 0 p).precomp Fin.val_injective).comp
      (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hY_coord : ∀ j : Fin n,
      HasLaw (fun ω : ℕ → ℕ ↦ (ω j.val : ℝ)) (bernoulliMeasure (1 : ℝ) 0 p) P₀ := fun j ↦ by
    simpa only [Function.comp_def] using
      (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure p).comp
        (hasLaw_eval_infinitePi_bernoulli 1 0 p j.val)
  have hpi_X : HasLaw (fun ω (j : Fin n) ↦ X j.val ω)
      (Measure.pi fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p) P :=
    hindep_fin.hasLaw_pi (fun j ↦ hX j.val j.isLt)
  have hpi_Y : HasLaw (fun (ω : ℕ → ℕ) (j : Fin n) ↦ (ω j.val : ℝ))
      (Measure.pi fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p) P₀ :=
    hindep_Y.hasLaw_pi hY_coord
  have hident_tuple : IdentDistrib (fun (ω : ℕ → ℕ) (j : Fin n) ↦ (ω j.val : ℝ))
      (fun ω (j : Fin n) ↦ X j.val ω) P₀ P := hpi_Y.identDistrib hpi_X
  have hmeas_sum : Measurable (fun f : Fin n → ℝ ↦ ∑ j : Fin n, f j) :=
    Finset.measurable_sum Finset.univ (fun j _ ↦ measurable_pi_apply j)
  have hident_sum := hident_tuple.comp hmeas_sum
  have hlaw_fin : HasLaw (fun ω ↦ ∑ j : Fin n, X j.val ω)
      ((binomial n p).map (Nat.cast : ℕ → ℝ)) P := by
    refine hident_sum.hasLaw ?_
    refine hY_real.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact Fin.sum_univ_eq_sum_range (fun i ↦ (ω i : ℝ)) n
  refine hlaw_fin.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) n).symm

end BernoulliSum

/-! ### Probabilistic Interpretations of `p_{n,k}` -/

section ProbabilisticInterpretations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Upper-tail binomial representation of $p_{n,k}$**: if $X$ has law
$\mathrm{Bin}(n, 1/2)$ under $P$, then
$p_{n,k} = 2 \, P(\lfloor (n+k)/2 \rfloor + 1 \le X \le n)$. -/
theorem monomialApproxBound_eq_two_mul_prob_Icc {X : Ω → ℕ} {n : ℕ}
    (hX : HasLaw X (binomial n fairCoinProb) P) (k : ℕ) :
    monomialApproxBound n k =
      2 * P.real {ω | (n + k) / 2 + 1 ≤ X ω ∧ X ω ≤ n} := by
  let m := (n + k) / 2 + 1
  have hm_meas : MeasurableSet {x : ℕ | m ≤ x ∧ x ≤ n} := .of_discrete
  rw [hX.measureReal_eq hm_meas]
  have hset : {x : ℕ | m ≤ x ∧ x ≤ n} = (Finset.Icc m n : Set ℕ) := by
    ext x
    simp
  rw [hset, ← sum_measureReal_singleton]
  have hsum : ∑ j ∈ Finset.Icc m n, (binomial n fairCoinProb).real {j} =
      ((2 : ℝ) ^ n)⁻¹ * ∑ j ∈ Finset.Icc m n, (n.choose j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [binomial_real_singleton_fairCoinProb hj.2, mul_comm]
  rw [hsum, monomialApproxBound_def]
  have hzpow : 2 * ((2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ (1 - (n : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_one, zpow_neg, zpow_natCast]
  rw [← mul_assoc, hzpow]

/-- **Upper-tail event relaxation**: for any random variable $X : \Omega \to \mathbb{N}$ on a
probability space $(\Omega, P)$ and any $n, k \in \mathbb{N}$,
$2 \, P(\lfloor (n+k)/2 \rfloor + 1 \le X \le n) \le 2 \, P(X \ge (n+k)/2)$. -/
theorem two_mul_prob_Icc_le_two_mul_prob_ge [IsProbabilityMeasure P]
    (X : Ω → ℕ) (n k : ℕ) :
    2 * P.real {ω | (n + k) / 2 + 1 ≤ X ω ∧ X ω ≤ n} ≤
      2 * P.real {ω | ((n : ℝ) + (k : ℝ)) / 2 ≤ (X ω : ℝ)} := by
  refine mul_le_mul_of_nonneg_left (measureReal_mono (fun ω hω ↦ ?_) (by finiteness))
    (by positivity)
  change ((n : ℝ) + (k : ℝ)) / 2 ≤ (X ω : ℝ)
  have h1 : (n + k) / 2 + 1 ≤ X ω := hω.1
  have h2 : n + k ≤ 2 * X ω := by omega
  have h3 : (n : ℝ) + (k : ℝ) ≤ 2 * (X ω : ℝ) := by exact_mod_cast h2
  linarith

/-- Combining the exact upper-tail identity with event inclusion yields
$p_{n,k} \le 2 \, P(X \ge (n+k)/2)$ for $X \sim \mathrm{Bin}(n, 1/2)$. -/
theorem monomialApproxBound_le_two_mul_prob_ge {X : Ω → ℕ} {n : ℕ}
    (hX : HasLaw X (binomial n fairCoinProb) P) (k : ℕ) :
    monomialApproxBound n k ≤
      2 * P.real {ω | ((n : ℝ) + (k : ℝ)) / 2 ≤ (X ω : ℝ)} := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [monomialApproxBound_eq_two_mul_prob_Icc hX k]
  exact two_mul_prob_Icc_le_two_mul_prob_ge X n k

/-- **Newman--Rivlin symmetric tail identity**: if $X \sim \mathrm{Bin}(n, 1/2)$ counts the number
of heads in $n$ fair coin tosses, then $p_{n,k}$ equals the probability
$P(|2X - n| > k)$ that the magnitude of the difference between heads and tails exceeds $k$. -/
theorem monomialApproxBound_eq_prob_abs_two_mul_sub_gt {X : Ω → ℕ} {n : ℕ}
    (hX : HasLaw X (binomial n fairCoinProb) P) (k : ℕ) :
    monomialApproxBound n k =
      P.real {ω | (k : ℤ) < |2 * (X ω : ℤ) - (n : ℤ)|} := by
  let m := (n + k) / 2 + 1
  have hm_meas : MeasurableSet {x : ℕ | (k : ℤ) < |2 * (x : ℤ) - (n : ℤ)|} := .of_discrete
  rw [hX.measureReal_eq hm_meas]
  by_cases hnk : n ≤ k
  · rw [monomialApproxBound_of_le hnk]
    have hae : ∀ᵐ x ∂binomial n fairCoinProb, x ≤ n := ae_le_of_hasLaw_binomial HasLaw.id
    have hnull : (binomial n fairCoinProb) {x : ℕ | (k : ℤ) < |2 * (x : ℤ) - (n : ℤ)|} = 0 := by
      refine measure_mono_null (s := {x : ℕ | (k : ℤ) < |2 * (x : ℤ) - (n : ℤ)|})
        (t := {x : ℕ | ¬ x ≤ n}) (fun x hx hxn ↦ ?_) (mem_ae_iff.mp hae)
      have habs : (k : ℤ) < |2 * (x : ℤ) - (n : ℤ)| := hx
      rcases lt_abs.mp habs with hlt | hlt <;> omega
    simp [Measure.real, hnull]
  push Not at hnk
  let U : Finset ℕ := Finset.Icc m n
  let L : Finset ℕ := Finset.image (fun j ↦ n - j) U
  have hdisj : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro j hjL hjU
    rcases Finset.mem_image.mp hjL with ⟨i, hiU, rfl⟩
    simp only [U, Finset.mem_Icc] at hjU hiU
    omega
  have hae : ∀ᵐ x ∂binomial n fairCoinProb, x ≤ n := ae_le_of_hasLaw_binomial HasLaw.id
  have hcongr :
      ({x : ℕ | (k : ℤ) < |2 * (x : ℤ) - (n : ℤ)|} : Set ℕ) =ᵐ[binomial n fairCoinProb]
        ((L ∪ U : Finset ℕ) : Set ℕ) := by
    filter_upwards [hae] with x hx
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe,
      L, U, Finset.mem_image, Finset.mem_Icc, m]
    constructor
    · intro h
      have habs : (k : ℤ) < |2 * (x : ℤ) - (n : ℤ)| := h
      rcases lt_abs.mp habs with hlt | hlt
      · right
        omega
      · left
        refine ⟨n - x, ⟨?_, by omega⟩, by omega⟩
        omega
    · rintro (⟨i, ⟨hi1, hi2⟩, rfl⟩ | ⟨hx1, hx2⟩)
      · have hle : 2 * ((n - i : ℕ) : ℤ) - (n : ℤ) ≤ 0 := by omega
        rw [abs_of_nonpos hle]
        omega
      · have hge : 0 ≤ 2 * (x : ℤ) - (n : ℤ) := by omega
        rw [abs_of_nonneg hge]
        omega
  rw [measureReal_congr hcongr, ← sum_measureReal_singleton, Finset.sum_union hdisj]
  have hinj : Set.InjOn (fun j ↦ n - j) (U : Set ℕ) := by
    intro i hi j hj hij
    simp only [U, Finset.coe_Icc, Set.mem_Icc] at hi hj
    dsimp only at hij
    omega
  have hL_eq : ∑ j ∈ L, (binomial n fairCoinProb).real {j} =
      ∑ j ∈ U, (binomial n fairCoinProb).real {j} := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [U, Finset.mem_Icc] at hj
    rw [binomial_real_singleton_fairCoinProb (Nat.sub_le n j),
      binomial_real_singleton_fairCoinProb hj.2, Nat.choose_symm hj.2]
  rw [hL_eq, ← two_mul]
  have hU_eq : P.real {ω | m ≤ X ω ∧ X ω ≤ n} = ∑ j ∈ U, (binomial n fairCoinProb).real {j} := by
    have hm2 : MeasurableSet {x : ℕ | m ≤ x ∧ x ≤ n} := .of_discrete
    rw [hX.measureReal_eq hm2]
    have hset : {x : ℕ | m ≤ x ∧ x ≤ n} = (U : Set ℕ) := by
      ext x
      simp [U]
    rw [hset, ← sum_measureReal_singleton]
  rw [← hU_eq]
  exact monomialApproxBound_eq_two_mul_prob_Icc hX k

/-- **Explicit heads-minus-tails form of the Newman--Rivlin identity**: for $X \sim \mathrm{Bin}(n,
1/2)$ representing the number of heads in $n$ fair tosses (with $n - X$ tails almost surely),
$p_{n,k} = P(|X - (n - X)| > k)$. -/
theorem monomialApproxBound_eq_prob_abs_heads_sub_tails_gt {X : Ω → ℕ} {n : ℕ}
    (hX : HasLaw X (binomial n fairCoinProb) P) (k : ℕ) :
    monomialApproxBound n k =
      P.real {ω | (k : ℤ) < |(X ω : ℤ) - ((n - X ω : ℕ) : ℤ)|} := by
  rw [monomialApproxBound_eq_prob_abs_two_mul_sub_gt hX k]
  refine measureReal_congr ?_
  filter_upwards [ae_le_of_hasLaw_binomial hX] with ω hω
  simp only [Nat.cast_sub hω]
  have hlin : (X ω : ℤ) - ((n : ℤ) - (X ω : ℤ)) = 2 * (X ω : ℤ) - (n : ℤ) := by ring
  simp only [hlin]

end ProbabilisticInterpretations

end Papers.arxiv_2101_06818

end
