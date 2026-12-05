module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, "Bressoud's identities
   for even moduli. New companions and related positivity results", arXiv:2111.13994,
   https://arxiv.org/abs/2111.13994, DOI: https://doi.org/10.1016/j.disc.2022.113104. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.BressoudLimits
public import PaperLib.RingTheory.HabiroRing.QChuVandermonde
public import Papers.arxiv_2111_13994.Defs
public import Papers.arxiv_2111_13994.Transformations

/-!
# Doubly-Bounded Burge Refinements and Polynomial Refinements of Even-Moduli Identities

This module formalizes Section 5 (Part A) and equation `(1.6)` of Alexander Berkovich,
*Bressoud's identities for even moduli. New companions and related positivity results*,
`arXiv:2111.13994` (`main.tex`, lines `215–224` and `603–740`)
under standard Lean axioms.

## Main declarations

- **Burge's polynomial lemma, counterexamples, and sharp repairs**:
  `Papers.arxiv_2111_13994.not_burge_lemma_printed_exponent`,
  `Papers.arxiv_2111_13994.not_burge_lemma_onesided_unguarded`,
  `Papers.arxiv_2111_13994.burge_polynomial_lemma_range`,
  `Papers.arxiv_2111_13994.burge_polynomial_lemma_bilateral`.
- **Iterative Burge transformations**:
  `Papers.arxiv_2111_13994.theorem4_1_step`, `Papers.arxiv_2111_13994.doublyBoundedF`,
  `Papers.arxiv_2111_13994.doublyBoundedF_self_decomp_4_3`,
  `Papers.arxiv_2111_13994.doublyBoundedF_self_eq_pred`,
  `Papers.arxiv_2111_13994.sum_doublyBoundedF_eq_succ`,
  `Papers.arxiv_2111_13994.sum_doublyBoundedF_self_eq_succ`.
- **Doubly-bounded multi-sum refinements**:
  `Papers.arxiv_2111_13994.doublyBoundedF_zero_one_eq`,
  `Papers.arxiv_2111_13994.doublyBoundedF_one_one_eq`,
  `Papers.arxiv_2111_13994.lemma4_1_eq`, `Papers.arxiv_2111_13994.theorem4_4_i_eq_one`,
  `Papers.arxiv_2111_13994.theorem4_4_step_4_12`,
  `Papers.arxiv_2111_13994.theorem4_4_doublyBounded`.
- **Singly-bounded $M \to \infty$ limit `(1.6)` and parity-combined identity `(4.14c)`**:
  `Papers.arxiv_2111_13994.rhs_refinement_1_6_v_one_eq`,
  `Papers.arxiv_2111_13994.not_refinement_1_6_v_eq_one`,
  `Papers.arxiv_2111_13994.refinement_1_6`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_refinement_1_6`,
  `Papers.arxiv_2111_13994.combined_refinement_4_14c`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_combined_refinement_4_14c`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2111.13994`):
- `\eqref{1.6}` (`lines 215–224`, `727`): `Papers.arxiv_2111_13994.refinement_1_6`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_refinement_1_6`,
  `Papers.arxiv_2111_13994.rhs_refinement_1_6_v_one_eq`,
  `Papers.arxiv_2111_13994.not_refinement_1_6_v_eq_one`.
- `Lemma 5.1` (`\label{L5.1}`, `lines 608–615`):
  `Papers.arxiv_2111_13994.not_burge_lemma_printed_exponent`,
  `Papers.arxiv_2111_13994.not_burge_lemma_onesided_unguarded`,
  `Papers.arxiv_2111_13994.burge_polynomial_lemma_range`,
  `Papers.arxiv_2111_13994.burge_polynomial_lemma_bilateral`.
- `Theorem 5.2` (`\label{T4.1}`, `\eqref{4.1}`, `lines 619–626`):
  `Papers.arxiv_2111_13994.theorem4_1_step`.
- `Theorem 5.3` (`\label{T4.2}`, `\eqref{4.2}`–`\eqref{4.3}`, `lines 627–646`):
  `Papers.arxiv_2111_13994.doublyBoundedF_self_decomp_4_3`,
  `Papers.arxiv_2111_13994.doublyBoundedF_self_eq_pred`.
- `Theorem 5.4` (`\label{T4.3}`, `\eqref{4.4}`–`\eqref{4.6b}`, `lines 647–666`):
  `Papers.arxiv_2111_13994.doublyBoundedF`,
  `Papers.arxiv_2111_13994.sum_doublyBoundedF_eq_succ`,
  `Papers.arxiv_2111_13994.sum_doublyBoundedF_self_eq_succ`.
- `\eqref{4.7x}`–`\eqref{4.8y}` (`lines 667–676`):
  `Papers.arxiv_2111_13994.doublyBoundedF_zero_one_eq`,
  `Papers.arxiv_2111_13994.doublyBoundedF_one_one_eq`.
- `Lemma 5.5` (`\label{L4.1}`, `\eqref{4.9B}`, `lines 677–687`):
  `Papers.arxiv_2111_13994.lemma4_1_eq`.
- `\eqref{4.10}`, `Theorem 5.6` (`\label{T4.4}`, `\eqref{4.11h}`), and `\eqref{4.12}`
  (`lines 689–726`): `Papers.arxiv_2111_13994.theorem4_4_i_eq_one`,
  `Papers.arxiv_2111_13994.theorem4_4_step_4_12`,
  `Papers.arxiv_2111_13994.theorem4_4_doublyBounded`.
- `\eqref{4.14c}` (`lines 732–740`): `Papers.arxiv_2111_13994.combined_refinement_4_14c`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_combined_refinement_4_14c`.

## Formalization Notes

- In `Lemma 5.1` (`\label{L5.1}`, `lines 608–615`), the printed right-hand exponent
  $j^2 + (\alpha - \beta) j$ omits $-\alpha \beta$ (the correct exponent is
  $(j + \alpha)(j - \beta)$), and the one-sided summation $\sum_{i = 0}^M$ omits nonzero $i < 0$
  terms when $-(j + \alpha) < 0$ and $j - \beta < 0$ (both vanish at $\alpha = \beta = 0$ in
  `Theorem 5.2`). Counterexamples and sharp repairs are formalized in
  `Papers.arxiv_2111_13994.not_burge_lemma_printed_exponent`,
  `Papers.arxiv_2111_13994.not_burge_lemma_onesided_unguarded`,
  `Papers.arxiv_2111_13994.burge_polynomial_lemma_range`, and
  `Papers.arxiv_2111_13994.burge_polynomial_lemma_bilateral`.
- In `\eqref{1.6}` (`lines 215–222`), the standing hypothesis $v \ge 2$ of `\eqref{1.1}` and
  `Theorem 5.6` is omitted on line 215: at $v = 1, i = 1, L = 1$, the right-hand
  side evaluates to $1 - q$, failing coefficient nonnegativity and disagreeing with $1$. See
  `Papers.arxiv_2111_13994.rhs_refinement_1_6_v_one_eq` and
  `Papers.arxiv_2111_13994.not_refinement_1_6_v_eq_one`.
-/

public section

namespace Papers.arxiv_2111_13994

open QAnalogue QSeries
open scoped Polynomial

section BurgePolynomialLemma

/-- Counterexample in $\mathbb{Z}[X]$ at $(m_1, m_2, M, \alpha, \beta, j) = (2, 0, 0, 1, 1, 1)$
showing that the printed right-hand exponent $j^2 + (\alpha - \beta) j$ (omitting $-\alpha \beta$)
fails: the left-hand side equals $1$ whereas the printed right-hand side equals $X$. -/
theorem not_burge_lemma_printed_exponent :
    (∑ i ∈ Finset.range (0 + 1),
      (Polynomial.X : ℤ[X]) ^ (i * i + ((1 : ℤ) + 1).natAbs * i) *
        qBinomZ (Polynomial.X : ℤ[X]) (((2 + 0 + 0 : ℕ) : ℤ) - (i : ℤ)) ((0 : ℤ) - (i : ℤ)) *
        qBinomZ (Polynomial.X : ℤ[X]) (2 : ℤ) ((i : ℤ) + 1 + 1) *
        qBinomZ (Polynomial.X : ℤ[X]) (0 : ℤ) ((i : ℤ) - 1 + 1)) ≠
      (Polynomial.X : ℤ[X]) ^ ((1 : ℤ) * 1 + ((1 : ℤ) - 1) * 1).natAbs *
        qBinomZ (Polynomial.X : ℤ[X]) (((2 + 0 : ℕ) : ℤ) - 1 + 1) ((0 : ℤ) + 1 + 1) *
        qBinomZ (Polynomial.X : ℤ[X]) (((0 + 0 : ℕ) : ℤ) + 1 + 1) ((0 : ℤ) - 1 + 1) := by
  rw [Finset.range_one, Finset.sum_singleton]
  have h20 : qBinomZ (Polynomial.X : ℤ[X]) 2 0 = 1 := qBinomZ_zero_right _ (by omega)
  have h22 : qBinomZ (Polynomial.X : ℤ[X]) 2 2 = 1 := qBinomZ_self _ (by omega)
  have h00 : qBinomZ (Polynomial.X : ℤ[X]) 0 0 = 1 := qBinomZ_zero_right _ le_rfl
  norm_num [h20, h22, h00, show ((1 : ℤ) * 1).natAbs = 1 from rfl]
  exact fun h ↦ by simpa using congrArg (fun p : ℤ[X] ↦ p.coeff 0) h

/-- Counterexample over $\mathbb{Q}$ at $q = 2$ and
$(m_1, m_2, M, \alpha, \beta, j) = (0, 0, 1, 1, 1, 0)$ showing that restricting the sum to
$0 \le i \le M$ fails when $-(j + \alpha) < 0$ and $j - \beta < 0$: the one-sided sum misses the
$i = -1$ term and equals $0$, whereas the right-hand side equals $2^{-1} = 1 / 2$. -/
theorem not_burge_lemma_onesided_unguarded :
    (∑ i ∈ Finset.range (1 + 1),
      (2 : ℚ) ^ ((i : ℤ) * (i : ℤ) + ((1 : ℤ) + 1) * (i : ℤ)) *
        qBinomZ (2 : ℚ) (((0 + 0 + 1 : ℕ) : ℤ) - (i : ℤ)) ((1 : ℤ) - (i : ℤ)) *
        qBinomZ (2 : ℚ) (0 : ℤ) ((i : ℤ) + 0 + 1) *
        qBinomZ (2 : ℚ) (0 : ℤ) ((i : ℤ) - 0 + 1)) ≠
      (2 : ℚ) ^ (((0 : ℤ) + 1) * ((0 : ℤ) - 1)) *
        qBinomZ (2 : ℚ) (((0 + 1 : ℕ) : ℤ) - 0 + 1) ((1 : ℤ) + 0 + 1) *
        qBinomZ (2 : ℚ) (((0 + 1 : ℕ) : ℤ) + 0 + 1) ((1 : ℤ) - 0 + 1) := by
  rw [Finset.sum_eq_zero fun i _ ↦ by
    rw [qBinomZ_of_lt (2 : ℚ) (by omega : (0 : ℤ) < (i : ℤ) + 0 + 1), mul_zero, zero_mul]]
  norm_num [qBinomZ_self]

/-- Guarded one-sided Burge polynomial identity over any commutative semiring `A` when
$0 \le \alpha$, $0 \le \beta$, and $j + \alpha \le 0 \lor \beta \le j$. -/
theorem burge_polynomial_lemma_range {A : Type*} [CommSemiring A] (q : A) (m₁ m₂ M : ℕ)
    {α β : ℤ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {j : ℤ} (hj : j + α ≤ 0 ∨ β ≤ j) :
    ∑ i ∈ Finset.range (M + 1),
      q ^ (i * i + (α + β).natAbs * i) *
        qBinomZ q (((m₁ + m₂ + M : ℕ) : ℤ) - (i : ℤ)) ((M : ℤ) - (i : ℤ)) *
        qBinomZ q (m₁ : ℤ) ((i : ℤ) + j + α) * qBinomZ q (m₂ : ℤ) ((i : ℤ) - j + β) =
      q ^ ((j + α) * (j - β)).natAbs *
        qBinomZ q (((m₁ + M : ℕ) : ℤ) - j + β) ((M : ℤ) + j + α) *
        qBinomZ q (((m₂ + M : ℕ) : ℤ) + j + α) ((M : ℤ) - j + β) :=
  burge_sum_range q m₁ m₂ M hα hβ hj

/-- Unrestricted bilateral Laurent form of Burge's identity over any field `K` at nonzero $q$. -/
theorem burge_polynomial_lemma_bilateral {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (m₁ m₂ M : ℕ) (α β j : ℤ) :
    (∑ᶠ i : ℤ,
      q ^ (i * i + (α + β) * i) *
        qBinomZ q (((m₁ + m₂ + M : ℕ) : ℤ) - i) ((M : ℤ) - i) *
        qBinomZ q (m₁ : ℤ) (i + j + α) * qBinomZ q (m₂ : ℤ) (i - j + β)) =
      q ^ ((j + α) * (j - β)) *
        qBinomZ q (((m₁ + M : ℕ) : ℤ) - j + β) ((M : ℤ) + j + α) *
        qBinomZ q (((m₂ + M : ℕ) : ℤ) + j + α) ((M : ℤ) - j + β) := by
  let a : ℤ := min (-(j + α)) (j - β)
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc a (M : ℤ)) fun i hi ↦ by
    rw [Function.mem_support] at hi; by_contra hnot
    have hnot' : ¬ (a ≤ i ∧ i ≤ (M : ℤ)) := by simpa [Finset.mem_Icc] using hnot
    rcases lt_or_ge i a with hlt | hge
    · have ha1 : a ≤ -(j + α) := min_le_left _ _
      exact hi (by rw [qBinomZ_of_neg_right q _ (by omega : i + j + α < 0), mul_zero, zero_mul])
    · exact hi (by
        rw [qBinomZ_of_neg_right q _ (by omega : (M : ℤ) - i < 0), mul_zero, zero_mul, zero_mul])]
  exact burge_sum_bilateral hq m₁ m₂ M α β j a (min_le_left _ _) (min_le_right _ _)

end BurgePolynomialLemma

section DoublyBoundedTransformations

/-- Symmetric $\alpha = \beta = 0$ Burge transformation step over any commutative semiring `A` for
$L, M, b \in \mathbb{N}$, $1 \le a$, and $j \in \mathbb{Z}$. -/
theorem theorem4_1_step {A : Type*} [CommSemiring A] (q : A) (L M b : ℕ) {a : ℕ}
    (ha : 1 ≤ a) (j : ℤ) :
    ∑ i ∈ Finset.range (M + 1),
      q ^ (i * i) *
        qBinomZ q (2 * (L : ℤ) + (b : ℤ) + (M : ℤ) - (i : ℤ)) ((M : ℤ) - (i : ℤ)) *
        qBinomZ q ((L : ℤ) - ((a : ℤ) - 1) * j) ((L : ℤ) - (i : ℤ) - (a : ℤ) * j) *
        qBinomZ q ((L : ℤ) + (b : ℤ) + ((a : ℤ) - 1) * j)
          ((L : ℤ) + (b : ℤ) - (i : ℤ) + (a : ℤ) * j) =
      q ^ (j * j).natAbs *
        qBinomZ q ((L : ℤ) + (M : ℤ) - (a : ℤ) * j) ((L : ℤ) - ((a : ℤ) + 1) * j) *
        qBinomZ q ((L : ℤ) + (b : ℤ) + (M : ℤ) + (a : ℤ) * j)
          ((L : ℤ) + (b : ℤ) + ((a : ℤ) + 1) * j) := by
  by_cases hm1 : (L : ℤ) - ((a : ℤ) - 1) * j < 0
  · have hj_pos : 0 < j := by nlinarith
    rw [Finset.sum_eq_zero fun i _ ↦ by rw [qBinomZ_of_neg_left q hm1, mul_zero, zero_mul],
      qBinomZ_of_neg_right q _ (by nlinarith : (L : ℤ) - ((a : ℤ) + 1) * j < 0),
      mul_zero, zero_mul]
  · by_cases hm2 : (L : ℤ) + (b : ℤ) + ((a : ℤ) - 1) * j < 0
    · have hj_neg : j < 0 := by nlinarith
      rw [Finset.sum_eq_zero fun i _ ↦ by rw [qBinomZ_of_neg_left q hm2, mul_zero],
        qBinomZ_of_neg_right q _ (by nlinarith : (L : ℤ) + (b : ℤ) + ((a : ℤ) + 1) * j < 0),
        mul_zero]
    · push Not at hm1 hm2
      let m₁ : ℕ := ((L : ℤ) - ((a : ℤ) - 1) * j).toNat
      let m₂ : ℕ := ((L : ℤ) + (b : ℤ) + ((a : ℤ) - 1) * j).toNat
      have hm₁_eq : (m₁ : ℤ) = (L : ℤ) - ((a : ℤ) - 1) * j := Int.toNat_of_nonneg hm1
      have hm₂_eq : (m₂ : ℤ) = (L : ℤ) + (b : ℤ) + ((a : ℤ) - 1) * j := Int.toNat_of_nonneg hm2
      have hsum_top : ((m₁ + m₂ + M : ℕ) : ℤ) = 2 * (L : ℤ) + (b : ℤ) + (M : ℤ) := by omega
      trans ∑ i ∈ Finset.range (M + 1), q ^ (i * i) *
        qBinomZ q (((m₁ + m₂ + M : ℕ) : ℤ) - (i : ℤ)) ((M : ℤ) - (i : ℤ)) *
        qBinomZ q (m₁ : ℤ) ((i : ℤ) + j) * qBinomZ q (m₂ : ℤ) ((i : ℤ) - j)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsub1 : qBinomZ q ((L : ℤ) - ((a : ℤ) - 1) * j) ((L : ℤ) - (i : ℤ) - (a : ℤ) * j) =
            qBinomZ q (m₁ : ℤ) ((i : ℤ) + j) := by
          rw [← hm₁_eq, ← qBinomZ_sub_self q (m₁ : ℤ) ((i : ℤ) + j), hm₁_eq]; congr 1; ring
        have hsub2 : qBinomZ q ((L : ℤ) + (b : ℤ) + ((a : ℤ) - 1) * j)
            ((L : ℤ) + (b : ℤ) - (i : ℤ) + (a : ℤ) * j) = qBinomZ q (m₂ : ℤ) ((i : ℤ) - j) := by
          rw [← hm₂_eq, ← qBinomZ_sub_self q (m₂ : ℤ) ((i : ℤ) - j), hm₂_eq]; congr 1; ring
        rw [hsum_top, hsub1, hsub2]
      · rw [burge_sum_zero q m₁ m₂ M j]
        have hrhs1 : qBinomZ q (((m₁ + M : ℕ) : ℤ) - j) ((M : ℤ) + j) =
            qBinomZ q ((L : ℤ) + (M : ℤ) - (a : ℤ) * j) ((L : ℤ) - ((a : ℤ) + 1) * j) := by
          rw [← qBinomZ_sub_self q (((m₁ + M : ℕ) : ℤ) - j) ((M : ℤ) + j)]
          congr 1 <;> (push_cast; rw [hm₁_eq]; ring)
        have hrhs2 : qBinomZ q (((m₂ + M : ℕ) : ℤ) + j) ((M : ℤ) - j) =
            qBinomZ q ((L : ℤ) + (b : ℤ) + (M : ℤ) + (a : ℤ) * j)
              ((L : ℤ) + (b : ℤ) + ((a : ℤ) + 1) * j) := by
          rw [← qBinomZ_sub_self q (((m₂ + M : ℕ) : ℤ) + j) ((M : ℤ) - j)]
          congr 1 <;> (push_cast; rw [hm₂_eq]; ring)
        rw [hrhs1, hrhs2]

/-- Doubly-bounded alternating bilateral Gaussian $q$-binomial series $F_b(L, M, v)$ over any
commutative ring `A`, defined for integer bounds $L, M \in \mathbb{Z}$. -/
noncomputable def doublyBoundedF {A : Type*} [CommRing A] (q : A) (b : ℕ) (L M : ℤ)
    (v : ℕ) : A :=
  ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs *
    qBinomZ q (L + M - ((v : ℤ) - 1) * j) (L - (v : ℤ) * j) *
    qBinomZ q (L + (b : ℤ) + M + ((v : ℤ) - 1) * j) (L + (b : ℤ) + (v : ℤ) * j)

/-- Explicit unfolding of `doublyBoundedF`. -/
lemma doublyBoundedF_def {A : Type*} [CommRing A] (q : A) (b : ℕ) (L M : ℤ) (v : ℕ) :
    doublyBoundedF q b L M v = ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs *
      qBinomZ q (L + M - ((v : ℤ) - 1) * j) (L - (v : ℤ) * j) *
      qBinomZ q (L + (b : ℤ) + M + ((v : ℤ) - 1) * j) (L + (b : ℤ) + (v : ℤ) * j) := by rfl

private lemma support_doublyBounded_pair_subset_Icc {A : Type*} [Semiring A] (q : A)
    (g : ℤ → A) (u₁ u₂ : ℤ → ℤ) (b : ℕ) (L : ℤ) {v : ℕ} (hv : 1 ≤ v) {a c : ℤ}
    (ha : a ≤ -((L.natAbs + b : ℕ) : ℤ)) (hc : ((L.natAbs + b : ℕ) : ℤ) ≤ c) :
    Function.support (fun j : ℤ ↦ g j * qBinomZ q (u₁ j) (L - (v : ℤ) * j) *
      qBinomZ q (u₂ j) (L + (b : ℤ) + (v : ℤ) * j)) ⊆ (Finset.Icc a c : Set ℤ) := by
  intro j hj; rw [Function.mem_support] at hj; by_contra hnot
  have hnot' : ¬ (a ≤ j ∧ j ≤ c) := by simpa [Finset.mem_Icc] using hnot
  rcases lt_or_ge j a with hlt | hge
  · have hj_neg : j < 0 := by omega
    have hvj : (v : ℤ) * j ≤ j := by nlinarith
    exact hj (by
      rw [qBinomZ_of_neg_right q _ (by omega : L + (b : ℤ) + (v : ℤ) * j < 0), mul_zero])
  · have hj_pos : 0 < j := by omega
    have hvj : j ≤ (v : ℤ) * j := by nlinarith
    exact hj (by
      rw [qBinomZ_of_neg_right q _ (by omega : L - (v : ℤ) * j < 0), mul_zero, zero_mul])

/-- Finite support of the bilateral summand of `doublyBoundedF` for $1 \le v$. -/
theorem finite_support_doublyBoundedF_term {A : Type*} [CommRing A] (q : A) (b : ℕ) (L M : ℤ)
    {v : ℕ} (hv : 1 ≤ v) :
    (Function.support fun j : ℤ ↦ (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs *
      qBinomZ q (L + M - ((v : ℤ) - 1) * j) (L - (v : ℤ) * j) *
      qBinomZ q (L + (b : ℤ) + M + ((v : ℤ) - 1) * j) (L + (b : ℤ) + (v : ℤ) * j)).Finite :=
  (Finset.finite_toSet _).subset <|
    support_doublyBounded_pair_subset_Icc q _ _ _ b L hv le_rfl le_rfl

/-- Reduction of `doublyBoundedF q b L M v` for $1 \le v$ to any `Finset.Icc (-B) B` with
$|L| + b \le B$ (uniformly in $M$). -/
theorem doublyBoundedF_eq_sum_Icc {A : Type*} [CommRing A] (q : A) (b : ℕ) (L M : ℤ)
    {v : ℕ} (hv : 1 ≤ v) (B : ℕ) (hB : L.natAbs + b ≤ B) :
    doublyBoundedF q b L M v = ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs *
        qBinomZ q (L + M - ((v : ℤ) - 1) * j) (L - (v : ℤ) * j) *
        qBinomZ q (L + (b : ℤ) + M + ((v : ℤ) - 1) * j) (L + (b : ℤ) + (v : ℤ) * j) := by
  rw [doublyBoundedF_def]
  exact finsum_eq_sum_of_support_subset _
    (support_doublyBounded_pair_subset_Icc q _ _ _ b L hv (by omega) (by omega))

/-- Ring homomorphisms commute with `doublyBoundedF` for $1 \le v$. -/
lemma map_doublyBoundedF {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (q : A)
    (b : ℕ) (L M : ℤ) {v : ℕ} (hv : 1 ≤ v) :
    f (doublyBoundedF q b L M v) = doublyBoundedF (f q) b L M v := by
  rw [doublyBoundedF_eq_sum_Icc q b L M hv (L.natAbs + b) le_rfl,
    doublyBoundedF_eq_sum_Icc (f q) b L M hv (L.natAbs + b) le_rfl]
  simp [map_qBinomZ]

/-- Vanishing of `doublyBoundedF q b L M v` whenever $L < 0$ and $b \le v$. -/
lemma doublyBoundedF_eq_zero_of_neg {A : Type*} [CommRing A] (q : A) {b v : ℕ} (hb : b ≤ v)
    {L : ℤ} (hL : L < 0) (M : ℤ) : doublyBoundedF q b L M v = 0 := by
  rw [doublyBoundedF_def]
  refine finsum_eq_zero_of_forall_eq_zero fun j ↦ ?_
  rcases le_or_gt 0 j with hj | hj
  · have hvj : 0 ≤ (v : ℤ) * j := by positivity
    rw [qBinomZ_of_neg_right q _ (by omega : L - (v : ℤ) * j < 0), mul_zero, zero_mul]
  · have hvj : (v : ℤ) * j ≤ -(v : ℤ) := by nlinarith
    rw [qBinomZ_of_neg_right q _ (by omega : L + (b : ℤ) + (v : ℤ) * j < 0), mul_zero]

private lemma neg_one_pow_natAbs_neg_sub_one {A : Type*} [CommRing A] (j : ℤ) :
    (-1 : A) ^ (-j - 1).natAbs = -((-1 : A) ^ j.natAbs) := by
  rcases le_or_gt 0 j with hj | hj
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [show (-(n : ℤ) - 1).natAbs = n + 1 by omega, Int.natAbs_natCast, pow_succ]; ring
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -j - 1)
    rw [hn, Int.natAbs_natCast, show j.natAbs = n + 1 by omega, pow_succ]; ring

private lemma sum_Icc_eq_zero_of_neg_sub_one {A : Type*} [CommRing A] (B : ℕ) (g : ℤ → A)
    (hg : ∀ j : ℤ, g (-j - 1) = -g j) :
    ∑ j ∈ Finset.Icc (-(B : ℤ) - 1) (B : ℤ), g j = 0 := by
  have hunion : Finset.Icc (-(B : ℤ) - 1) (B : ℤ) =
      Finset.Icc (-(B : ℤ) - 1) (-1) ∪ Finset.Icc (0 : ℤ) (B : ℤ) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-(B : ℤ) - 1) (-1)) (Finset.Icc (0 : ℤ) (B : ℤ)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_Icc] at hj1 hj2; omega
  rw [hunion, Finset.sum_union hdisj]
  have hbij : ∑ j ∈ Finset.Icc (-(B : ℤ) - 1) (-1), g j =
      -∑ k ∈ Finset.Icc (0 : ℤ) (B : ℤ), g k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ -j - 1)
      (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨-k - 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega), by omega⟩)
      (fun j _ ↦ by simpa [show -(-j - 1) - 1 = j by omega] using hg (-j - 1))
  rw [hbij, neg_add_cancel]

/-- The $q$-Pascal decomposition of $F_v(L, M, v)$ into $F_{v - 1}(L, M, v)$ plus the residual
bilateral sum whose summand negates under $j \mapsto -j - 1$. -/
theorem doublyBoundedF_self_decomp_4_3 {A : Type*} [CommRing A] (q : A) {L M : ℤ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) {v : ℕ} (hv : 1 ≤ v) :
    doublyBoundedF q v L M v = doublyBoundedF q (v - 1) L M v + q ^ (L + (v : ℤ)).natAbs *
      ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j + (v : ℤ) * j).natAbs *
        qBinomZ q (L + M - ((v : ℤ) - 1) * j) (L - (v : ℤ) * j) *
        qBinomZ q (L + (v : ℤ) - 1 + M + ((v : ℤ) - 1) * j) (L + (v : ℤ) + (v : ℤ) * j) := by
  let B : ℕ := L.natAbs + v + 1
  rw [doublyBoundedF_eq_sum_Icc q v L M hv B (by omega),
    doublyBoundedF_eq_sum_Icc q (v - 1) L M hv B (by omega),
    finsum_eq_sum_of_support_subset _ (support_doublyBounded_pair_subset_Icc q _ _ _ v L hv
      (a := -(B : ℤ)) (c := (B : ℤ)) (by omega) (by omega)),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hne : L + (v : ℤ) + M + ((v : ℤ) - 1) * j ≠ 0 ∨ L + (v : ℤ) + (v : ℤ) * j ≠ 0 := by
    by_contra hboth; push Not at hboth; nlinarith
  rw [qBinomZ_recurrence q hne,
    show L + (v : ℤ) + M + ((v : ℤ) - 1) * j - 1 =
      L + (v : ℤ) - 1 + M + ((v : ℤ) - 1) * j by omega,
    show L + (v : ℤ) + (v : ℤ) * j - 1 = L + (v : ℤ) - 1 + (v : ℤ) * j by omega,
    show ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 by omega,
    show L + ((v : ℤ) - 1) + M + ((v : ℤ) - 1) * j =
      L + (v : ℤ) - 1 + M + ((v : ℤ) - 1) * j by ring,
    show L + ((v : ℤ) - 1) + (v : ℤ) * j = L + (v : ℤ) - 1 + (v : ℤ) * j by ring]
  by_cases hw_nonneg : 0 ≤ L + (v : ℤ) + (v : ℤ) * j
  · have htri : 0 ≤ j * (j + 1) := by
      have h1 := two_mul_triInt j; have h2 := triInt_nonneg j; omega
    have hexp_nn : 0 ≤ (v : ℤ) * j * j + (v : ℤ) * j := by
      rw [show (v : ℤ) * j * j + (v : ℤ) * j = (v : ℤ) * (j * (j + 1)) by ring]
      exact mul_nonneg (by positivity) htri
    have hpow : q ^ ((v : ℤ) * j * j).natAbs * q ^ (L + (v : ℤ) + (v : ℤ) * j).natAbs =
        q ^ (L + (v : ℤ)).natAbs * q ^ ((v : ℤ) * j * j + (v : ℤ) * j).natAbs := by
      rw [← pow_add, ← pow_add]; congr 1
      have hvjj : 0 ≤ (v : ℤ) * j * j := by nlinarith [mul_self_nonneg j]
      zify
      rw [abs_of_nonneg hvjj, abs_of_nonneg hw_nonneg, abs_of_nonneg (by omega : 0 ≤ L + (v : ℤ)),
        abs_of_nonneg hexp_nn]
      ring
    linear_combination ((-1 : A) ^ j.natAbs *
      qBinomZ q (L + M - ((v : ℤ) - 1) * j) (L - (v : ℤ) * j) *
      qBinomZ q (L + (v : ℤ) - 1 + M + ((v : ℤ) - 1) * j) (L + (v : ℤ) + (v : ℤ) * j)) * hpow
  · rw [qBinomZ_of_neg_right q _ (not_le.mp hw_nonneg)]; ring

/-- Shift invariance $F_v(L, M, v) = F_{v - 1}(L, M, v)$ for $0 \le L$, $0 \le M$, and $1 \le v$
over any commutative ring `A`. -/
theorem doublyBoundedF_self_eq_pred {A : Type*} [CommRing A] (q : A) {L M : ℤ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) {v : ℕ} (hv : 1 ≤ v) :
    doublyBoundedF q v L M v = doublyBoundedF q (v - 1) L M v := by
  rw [doublyBoundedF_self_decomp_4_3 q hL hM hv]
  let B : ℕ := L.natAbs + v
  have hzero : (∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j + (v : ℤ) * j).natAbs *
      qBinomZ q (L + M - ((v : ℤ) - 1) * j) (L - (v : ℤ) * j) *
      qBinomZ q (L + (v : ℤ) - 1 + M + ((v : ℤ) - 1) * j) (L + (v : ℤ) + (v : ℤ) * j)) = 0 := by
    rw [finsum_eq_sum_of_support_subset _ (support_doublyBounded_pair_subset_Icc q _ _ _ v L hv
      (a := -(B : ℤ) - 1) (c := (B : ℤ)) (by omega) (by omega))]
    refine sum_Icc_eq_zero_of_neg_sub_one B _ fun j ↦ ?_
    rw [neg_one_pow_natAbs_neg_sub_one,
      show (v : ℤ) * (-j - 1) * (-j - 1) + (v : ℤ) * (-j - 1) =
        (v : ℤ) * j * j + (v : ℤ) * j by ring,
      show L + M - ((v : ℤ) - 1) * (-j - 1) = L + (v : ℤ) - 1 + M + ((v : ℤ) - 1) * j by ring,
      show L - (v : ℤ) * (-j - 1) = L + (v : ℤ) + (v : ℤ) * j by ring,
      show L + (v : ℤ) - 1 + M + ((v : ℤ) - 1) * (-j - 1) = L + M - ((v : ℤ) - 1) * j by ring,
      show L + (v : ℤ) + (v : ℤ) * (-j - 1) = L - (v : ℤ) * j by ring]
    ring
  rw [hzero, mul_zero, add_zero]

/-- Primary level-raising transformation $v \mapsto v + 1$ for `doublyBoundedF` over any
commutative ring `A`. -/
theorem sum_doublyBoundedF_eq_succ {A : Type*} [CommRing A] (q : A) (b L M : ℕ)
    {v : ℕ} (hv : 1 ≤ v) :
    ∑ i ∈ Finset.range (M + 1),
      q ^ (i * i) * qBinomZ q (2 * (L : ℤ) + (b : ℤ) + (M : ℤ) - (i : ℤ)) ((M : ℤ) - (i : ℤ)) *
        doublyBoundedF q b ((L : ℤ) - (i : ℤ)) (i : ℤ) v =
      doublyBoundedF q b (L : ℤ) (M : ℤ) (v + 1) := by
  let B : ℕ := L + M + b
  trans ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
    ((-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs) *
      (q ^ (i * i) * qBinomZ q (2 * (L : ℤ) + (b : ℤ) + (M : ℤ) - (i : ℤ)) ((M : ℤ) - (i : ℤ)) *
        qBinomZ q ((L : ℤ) - ((v : ℤ) - 1) * j) ((L : ℤ) - (i : ℤ) - (v : ℤ) * j) *
        qBinomZ q ((L : ℤ) + (b : ℤ) + ((v : ℤ) - 1) * j)
          ((L : ℤ) + (b : ℤ) - (i : ℤ) + (v : ℤ) * j))
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [doublyBoundedF_eq_sum_Icc q b ((L : ℤ) - (i : ℤ)) (i : ℤ) hv B (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (L : ℤ) - (i : ℤ) + (i : ℤ) - ((v : ℤ) - 1) * j =
        (L : ℤ) - ((v : ℤ) - 1) * j by ring,
      show (L : ℤ) - (i : ℤ) + (b : ℤ) + (i : ℤ) + ((v : ℤ) - 1) * j =
        (L : ℤ) + (b : ℤ) + ((v : ℤ) - 1) * j by ring,
      show (L : ℤ) - (i : ℤ) + (b : ℤ) + (v : ℤ) * j =
        (L : ℤ) + (b : ℤ) - (i : ℤ) + (v : ℤ) * j by ring]
    ring
  · rw [Finset.sum_comm, doublyBoundedF_eq_sum_Icc q b (L : ℤ) (M : ℤ) (by omega) B (by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, theorem4_1_step q L M b hv j]
    have hpow : q ^ ((v : ℤ) * j * j).natAbs * q ^ (j * j).natAbs =
        q ^ (((v + 1 : ℕ) : ℤ) * j * j).natAbs := by
      rw [← pow_add]; congr 1
      have hjj : 0 ≤ j * j := mul_self_nonneg j
      have hvjj : 0 ≤ (v : ℤ) * j * j := by nlinarith
      have hv1jj : 0 ≤ ((v : ℤ) + 1) * j * j := by nlinarith
      zify; rw [abs_of_nonneg hvjj, abs_of_nonneg hjj, abs_of_nonneg hv1jj]; ring
    rw [show ((v + 1 : ℕ) : ℤ) - 1 = (v : ℤ) by omega,
      show (L : ℤ) - ((v + 1 : ℕ) : ℤ) * j = (L : ℤ) - ((v : ℤ) + 1) * j by push_cast; ring,
      show (L : ℤ) + (b : ℤ) + ((v + 1 : ℕ) : ℤ) * j =
        (L : ℤ) + (b : ℤ) + ((v : ℤ) + 1) * j by push_cast; ring]
    linear_combination ((-1 : A) ^ j.natAbs *
      qBinomZ q ((L : ℤ) + (M : ℤ) - (v : ℤ) * j) ((L : ℤ) - ((v : ℤ) + 1) * j) *
      qBinomZ q ((L : ℤ) + (b : ℤ) + (M : ℤ) + (v : ℤ) * j)
        ((L : ℤ) + (b : ℤ) + ((v : ℤ) + 1) * j)) * hpow

/-- Diagonal level-raising transformation $b = v \mapsto v + 1$ for `doublyBoundedF`. -/
theorem sum_doublyBoundedF_self_eq_succ {A : Type*} [CommRing A] (q : A) (L M : ℕ)
    {v : ℕ} (hv : 1 ≤ v) :
    ∑ i ∈ Finset.range (M + 1),
      q ^ (i * i) * qBinomZ q (2 * (L : ℤ) + (v : ℤ) + (M : ℤ) - (i : ℤ)) ((M : ℤ) - (i : ℤ)) *
        doublyBoundedF q v ((L : ℤ) - (i : ℤ)) (i : ℤ) v =
      doublyBoundedF q (v + 1) (L : ℤ) (M : ℤ) (v + 1) := by
  rw [sum_doublyBoundedF_eq_succ q v L M hv,
    doublyBoundedF_self_eq_pred q (Nat.cast_nonneg L) (Nat.cast_nonneg M) (by omega : 1 ≤ v + 1)]
  rfl

end DoublyBoundedTransformations

section DoublyBoundedMultiSum

/-- Burge's $v = 1, b = 0$ evaluation $F_0(L, M, 1) = \binom{L + M}{L}_{q^2}$ over any commutative
ring `A`. -/
theorem doublyBoundedF_zero_one_eq {A : Type*} [CommRing A] (q : A) (L M : ℕ) :
    doublyBoundedF q 0 (L : ℤ) (M : ℤ) 1 = qBinom (q ^ 2) (L + M) L := by
  rw [doublyBoundedF_eq_sum_Icc q 0 (L : ℤ) (M : ℤ) le_rfl (L + M) (by omega)]
  convert sum_neg_one_pow_mul_qBinomZ_sq_eq_qBinomZ_sq q L M (L + M)
    (Nat.le_add_right L M) (Nat.le_add_left M L) using 2 with j
  simp

/-- Shifted $v = 1, b = 1$ evaluation $F_1(L, M, 1) = \binom{L + M}{L}_{q^2}$ over any commutative
ring `A`. -/
theorem doublyBoundedF_one_one_eq {A : Type*} [CommRing A] (q : A) (L M : ℕ) :
    doublyBoundedF q 1 (L : ℤ) (M : ℤ) 1 = qBinom (q ^ 2) (L + M) L := by
  rw [doublyBoundedF_self_eq_pred q (Nat.cast_nonneg L) (Nat.cast_nonneg M) le_rfl]
  exact doublyBoundedF_zero_one_eq q L M

private lemma doublyBoundedF_sub_one_eq_qBinomZ_sq {A : Type*} [CommRing A] (q : A) {b : ℕ}
    (hb : b ≤ 1) (L n₁ : ℕ) :
    doublyBoundedF q b ((L : ℤ) - (n₁ : ℤ)) (n₁ : ℤ) 1 = qBinomZ (q ^ 2) (L : ℤ) (n₁ : ℤ) := by
  rcases le_or_gt n₁ L with hle | hgt
  · have hcast : (L : ℤ) - (n₁ : ℤ) = ((L - n₁ : ℕ) : ℤ) := by omega
    have hval : doublyBoundedF q b (((L - n₁ : ℕ) : ℤ)) (n₁ : ℤ) 1 =
        qBinom (q ^ 2) (L - n₁ + n₁) (L - n₁) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
      · exact doublyBoundedF_zero_one_eq q (L - n₁) n₁
      · exact doublyBoundedF_one_one_eq q (L - n₁) n₁
    rw [hcast, hval, Nat.sub_add_cancel hle, ← qBinomZ_natCast,
      ← qBinomZ_sub_self (q ^ 2) (L : ℤ) (n₁ : ℤ), hcast]
  · rw [doublyBoundedF_eq_zero_of_neg q hb (by omega : (L : ℤ) - (n₁ : ℤ) < 0),
      qBinomZ_of_lt (q ^ 2) (by omega : (L : ℤ) < (n₁ : ℤ))]

/-- Single-sum $v = 2$ base case for $1 \le i \le 2$ and $L, M \in \mathbb{N}$. -/
theorem lemma4_1_eq {A : Type*} [CommRing A] (q : A) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2)
    (L M : ℕ) :
    (∑ᶠ n₁ : ℕ, q ^ (n₁ ^ 2) *
      qBinomZ q (2 * (L : ℤ) + ((2 - i : ℕ) : ℤ) + (M : ℤ) - (n₁ : ℤ)) ((M : ℤ) - (n₁ : ℤ)) *
      qBinomZ (q ^ 2) (L : ℤ) (n₁ : ℤ)) = doublyBoundedF q (2 - i) (L : ℤ) (M : ℤ) 2 := by
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (M + 1)) fun n₁ hn₁ ↦ by
    rw [Function.mem_support] at hn₁; by_contra hnot
    have hgt : M < n₁ := by simpa [Finset.mem_range] using hnot
    exact hn₁ (by rw [qBinomZ_of_neg_right q _ (by omega : (M : ℤ) - (n₁ : ℤ) < 0),
      mul_zero, zero_mul])]
  trans ∑ n₁ ∈ Finset.range (M + 1), q ^ (n₁ * n₁) *
    qBinomZ q (2 * (L : ℤ) + ((2 - i : ℕ) : ℤ) + (M : ℤ) - (n₁ : ℤ)) ((M : ℤ) - (n₁ : ℤ)) *
    doublyBoundedF q (2 - i) ((L : ℤ) - (n₁ : ℤ)) (n₁ : ℤ) 1
  · refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [sq, doublyBoundedF_sub_one_eq_qBinomZ_sq q (by omega : 2 - i ≤ 1) L n₁]
  · rcases (by omega : i = 2 ∨ i = 1) with rfl | rfl
    · exact sum_doublyBoundedF_eq_succ q 0 L M le_rfl
    · simpa using (sum_doublyBoundedF_self_eq_succ q L M le_rfl).trans
        (doublyBoundedF_self_eq_pred q (Nat.cast_nonneg L) (Nat.cast_nonneg M) (by omega))

private lemma fodaQuanoProd_min_pred_eq {A : Type*} [CommSemiring A] {d : ℕ} (hd : 0 < d)
    (q : A) (Δ : ℕ) (L : ℤ) (n : Fin d → ℕ) :
    fodaQuanoProd q (min Δ (d - 1)) L n = fodaQuanoProd q (min Δ d) L n := by
  rw [fodaQuanoProd_of_pos hd, fodaQuanoProd_of_pos hd]; congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj := j.2; congr 1; omega

private lemma finsum_doublyBounded_cons_eq {A : Type*} [CommSemiring A] {d : ℕ} (hd : 0 < d)
    (q : A) (Δ L M : ℕ) :
    (∑ᶠ n : Fin (d + 1) → ℕ, q ^ quadTailExp n *
      qBinomZ q (2 * (L : ℤ) + (Δ : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ))
        ((M : ℤ) - ((∑ r, n r : ℕ) : ℤ)) * fodaQuanoProd q Δ (L : ℤ) n) =
      ∑ k ∈ Finset.range (M + 1), q ^ (k * k) *
        qBinomZ q (2 * (L : ℤ) + (Δ : ℤ) + (M : ℤ) - (k : ℤ)) ((M : ℤ) - (k : ℤ)) *
        (∑ᶠ n' : Fin d → ℕ, q ^ quadTailExp n' *
          qBinomZ q (2 * ((L : ℤ) - (k : ℤ)) + ((min Δ d : ℕ) : ℤ) + (k : ℤ) -
            ((∑ r, n' r : ℕ) : ℤ)) ((k : ℤ) - ((∑ r, n' r : ℕ) : ℤ)) *
          fodaQuanoProd q (min Δ d) ((L : ℤ) - (k : ℤ)) n') := by
  let lhsF (n : Fin (d + 1) → ℕ) : A := q ^ quadTailExp n *
    qBinomZ q (2 * (L : ℤ) + (Δ : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ))
      ((M : ℤ) - ((∑ r, n r : ℕ) : ℤ)) * fodaQuanoProd q Δ (L : ℤ) n
  let rhsF (k : ℕ) (n' : Fin d → ℕ) : A := q ^ (k * k) *
    qBinomZ q (2 * (L : ℤ) + (Δ : ℤ) + (M : ℤ) - (k : ℤ)) ((M : ℤ) - (k : ℤ)) *
    (q ^ quadTailExp n' * qBinomZ q (2 * ((L : ℤ) - (k : ℤ)) + ((min Δ d : ℕ) : ℤ) + (k : ℤ) -
        ((∑ r, n' r : ℕ) : ℤ)) ((k : ℤ) - ((∑ r, n' r : ℕ) : ℤ)) *
      fodaQuanoProd q (min Δ d) ((L : ℤ) - (k : ℤ)) n')
  change (∑ᶠ n : Fin (d + 1) → ℕ, lhsF n) = _
  rw [finsum_eq_sum_piFinset_of_gt_sum M lhsF (fun n hgt ↦ by
      dsimp only [lhsF]
      rw [qBinomZ_of_neg_right q _ (by omega : (M : ℤ) - ((∑ r, n r : ℕ) : ℤ) < 0),
        mul_zero, zero_mul]), sum_piFinset_cons, Finset.sum_comm]
  have hinner : ∀ n' ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (M + 1)),
      ∑ n₀ ∈ Finset.range (M + 1), lhsF (Fin.cons n₀ n') =
        ∑ k ∈ Finset.range (M + 1), rhsF k n' := by
    intro n' _
    set S : ℕ := ∑ r : Fin d, n' r
    have hsum_cons : ∀ n₀ : ℕ, ∑ r : Fin (d + 1), (Fin.cons n₀ n' : Fin (d + 1) → ℕ) r = n₀ + S :=
      fun n₀ ↦ by rw [Fin.sum_univ_succ]; rfl
    by_cases hSM : S ≤ M
    · have hlhs_sub : ∑ n₀ ∈ Finset.range (M + 1), lhsF (Fin.cons n₀ n') =
          ∑ n₀ ∈ Finset.range (M - S + 1), lhsF (Fin.cons n₀ n') := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun n₀ _ hnot ↦ ?_).symm
        have hgt : M - S < n₀ := by simpa [Finset.mem_range] using hnot
        dsimp only [lhsF]
        rw [hsum_cons, qBinomZ_of_neg_right q _ (by omega : (M : ℤ) - ((n₀ + S : ℕ) : ℤ) < 0),
          mul_zero, zero_mul]
      have hrhs_sub : ∑ k ∈ Finset.range (M + 1), rhsF k n' =
          ∑ k ∈ Finset.Ico S (M + 1), rhsF k n' := by
        refine (Finset.sum_subset
          (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) fun k hk hnot ↦ ?_).symm
        have hk_lt : k < S := by
          have := Finset.mem_range.mp hk; simp only [Finset.mem_Ico] at hnot; omega
        dsimp only [rhsF]
        rw [qBinomZ_of_neg_right q _ (by omega : (k : ℤ) - (S : ℤ) < 0),
          mul_zero, zero_mul, mul_zero]
      rw [hlhs_sub, hrhs_sub]
      refine Finset.sum_bij (fun n₀ _ ↦ n₀ + S)
        (fun n₀ hn₀ ↦ Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hn₀; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - S, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
          by have := Finset.mem_Ico.mp hk; omega⟩) (fun n₀ _ ↦ ?_)
      dsimp only [lhsF, rhsF]
      rw [quadTailExp_cons, hsum_cons, fodaQuanoProd_cons hd, fodaQuanoProd_min_pred_eq hd]
      have hS_eq : ∑ r : Fin d, n' r = S := rfl
      rw [hS_eq, show min (Δ : ℤ) (d : ℤ) = ((min Δ d : ℕ) : ℤ) by omega, pow_add, sq,
        show 2 * ((L : ℤ) - ((n₀ + S : ℕ) : ℤ)) + ((min Δ d : ℕ) : ℤ) + (n₀ : ℤ) =
          2 * ((L : ℤ) - ((n₀ + S : ℕ) : ℤ)) + ((min Δ d : ℕ) : ℤ) + ((n₀ + S : ℕ) : ℤ) -
            (S : ℤ) by omega, show (n₀ : ℤ) = ((n₀ + S : ℕ) : ℤ) - (S : ℤ) by omega]
      ring
    · have hgt : M < S := not_le.mp hSM
      rw [Finset.sum_eq_zero fun n₀ _ ↦ by
          dsimp only [lhsF]
          rw [hsum_cons, qBinomZ_of_neg_right q _ (by omega : (M : ℤ) - ((n₀ + S : ℕ) : ℤ) < 0),
            mul_zero, zero_mul],
        Finset.sum_eq_zero fun k hk ↦ by
          have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); dsimp only [rhsF]
          rw [qBinomZ_of_neg_right q _ (by omega : (k : ℤ) - (S : ℤ) < 0),
            mul_zero, zero_mul, mul_zero]]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp only [rhsF]; rw [← Finset.mul_sum]; congr 1
  exact (finsum_eq_sum_piFinset_of_gt_sum M _ fun n' hgt ↦ by
    rw [qBinomZ_of_neg_right q _ (by omega : (k : ℤ) - ((∑ r, n' r : ℕ) : ℤ) < 0),
      mul_zero, zero_mul]).symm

private lemma base_v_two_eq {A : Type*} [CommRing A] (q : A) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ 2) (L M : ℕ) :
    (∑ᶠ n : Fin 1 → ℕ, q ^ quadTailExp n *
      qBinomZ q (2 * (L : ℤ) + ((2 - i : ℕ) : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ))
        ((M : ℤ) - ((∑ r, n r : ℕ) : ℤ)) * fodaQuanoProd q (2 - i) (L : ℤ) n) =
      doublyBoundedF q (2 - i) (L : ℤ) (M : ℤ) 2 := by
  rw [finsum_eq_sum_piFinset_of_gt_sum M _ (fun n hgt ↦ by
      rw [qBinomZ_of_neg_right q _ (by omega : (M : ℤ) - ((∑ r, n r : ℕ) : ℤ) < 0),
        mul_zero, zero_mul]),
    sum_piFinset_one, ← lemma4_1_eq q hi1 hi2 L M,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (M + 1)) fun n₁ hn₁ ↦ by
      rw [Function.mem_support] at hn₁; by_contra hnot
      have hgt : M < n₁ := by simpa [Finset.mem_range] using hnot
      exact hn₁ (by rw [qBinomZ_of_neg_right q _ (by omega : (M : ℤ) - (n₁ : ℤ) < 0),
        mul_zero, zero_mul])]
  refine Finset.sum_congr rfl fun n₀ _ ↦ ?_
  simp [quadTailExp_one, fodaQuanoProd_one]

/-- Doubly-bounded multi-sum identity for the $i = 1$ family ($2 \le v$): the $(v - 1)$-fold sum
equals both $F_v(L, M, v)$ and $F_{v - 1}(L, M, v)$. -/
theorem theorem4_4_i_eq_one {A : Type*} [CommRing A] (q : A) {v : ℕ} (hv : 2 ≤ v) (L M : ℕ) :
    (∑ᶠ n : Fin (v - 1) → ℕ, q ^ quadTailExp n *
      qBinomZ q (2 * (L : ℤ) + ((v - 1 : ℕ) : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ))
        ((M : ℤ) - ((∑ r, n r : ℕ) : ℤ)) * fodaQuanoProd q (v - 1) (L : ℤ) n) =
      doublyBoundedF q v (L : ℤ) (M : ℤ) v ∧
    doublyBoundedF q v (L : ℤ) (M : ℤ) v = doublyBoundedF q (v - 1) (L : ℤ) (M : ℤ) v := by
  have hshift :
      doublyBoundedF q v (L : ℤ) (M : ℤ) v = doublyBoundedF q (v - 1) (L : ℤ) (M : ℤ) v :=
    doublyBoundedF_self_eq_pred q (Nat.cast_nonneg L) (Nat.cast_nonneg M) (by omega)
  refine ⟨?_, hshift⟩; rw [hshift]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, v = m + 2 := ⟨v - 2, by omega⟩
  clear hv hshift
  induction m generalizing L M with
  | zero => exact base_v_two_eq q le_rfl (by omega) L M
  | succ m ih =>
    have hd : 0 < m + 1 := Nat.succ_pos m
    change (∑ᶠ n : Fin ((m + 1) + 1) → ℕ, q ^ quadTailExp n *
      qBinomZ q (2 * (L : ℤ) + ((m + 2 : ℕ) : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ))
        ((M : ℤ) - ((∑ r, n r : ℕ) : ℤ)) * fodaQuanoProd q (m + 2) (L : ℤ) n) =
      doublyBoundedF q (m + 2) (L : ℤ) (M : ℤ) (m + 3)
    rw [finsum_doublyBounded_cons_eq hd q (m + 2) L M, show min (m + 2) (m + 1) = m + 1 by omega]
    refine (?_ : _ = doublyBoundedF q (m + 2 + 1) (L : ℤ) (M : ℤ) (m + 2 + 1)).trans
      (doublyBoundedF_self_eq_pred q (Nat.cast_nonneg L) (Nat.cast_nonneg M) (by omega))
    rw [← sum_doublyBoundedF_self_eq_succ q L M (by omega : 1 ≤ m + 2)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    rcases le_or_gt k L with hle | hgt
    · rw [show (L : ℤ) - (k : ℤ) = ((L - k : ℕ) : ℤ) by omega]
      exact (ih (L - k) k).trans (doublyBoundedF_self_eq_pred q
        (Nat.cast_nonneg (L - k)) (Nat.cast_nonneg k) (by omega : 1 ≤ m + 2)).symm
    · rw [finsum_eq_zero_of_forall_eq_zero fun n' ↦ by
          rw [fodaQuanoProd_eq_zero_of_lt_sum hd q (m + 1) ((L : ℤ) - (k : ℤ)) n' (by omega),
            mul_zero],
        doublyBoundedF_eq_zero_of_neg q le_rfl (by omega : (L : ℤ) - (k : ℤ) < 0)]

/-- Inductive step $(i, v) \mapsto (i + 1, v + 1)$ from level $v \ge 2$ to $v + 1$ for
$1 \le i \le v$. -/
theorem theorem4_4_step_4_12 {A : Type*} [CommRing A] (q : A) {v i : ℕ} (hv : 2 ≤ v)
    (hi2 : i ≤ v)
    (hprev : ∀ L' M' : ℕ, (∑ᶠ n' : Fin (v - 1) → ℕ, q ^ quadTailExp n' *
      qBinomZ q (2 * (L' : ℤ) + ((v - i : ℕ) : ℤ) + (M' : ℤ) - ((∑ r, n' r : ℕ) : ℤ))
        ((M' : ℤ) - ((∑ r, n' r : ℕ) : ℤ)) * fodaQuanoProd q (v - i) (L' : ℤ) n') =
      doublyBoundedF q (v - i) (L' : ℤ) (M' : ℤ) v)
    (hi1 : 1 ≤ i) (L M : ℕ) :
    (∑ᶠ n : Fin v → ℕ, q ^ quadTailExp n *
      qBinomZ q (2 * (L : ℤ) + ((v - i : ℕ) : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ))
        ((M : ℤ) - ((∑ r, n r : ℕ) : ℤ)) * fodaQuanoProd q (v - i) (L : ℤ) n) =
      doublyBoundedF q (v - i) (L : ℤ) (M : ℤ) (v + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, v = d + 1 := ⟨v - 1, by omega⟩
  have hd : 0 < d := by omega
  rw [finsum_doublyBounded_cons_eq hd q (d + 1 - i) L M,
    show min (d + 1 - i) d = d + 1 - i by omega,
    ← sum_doublyBoundedF_eq_succ q (d + 1 - i) L M (by omega : 1 ≤ d + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  rcases le_or_gt k L with hle | hgt
  · rw [show (L : ℤ) - (k : ℤ) = ((L - k : ℕ) : ℤ) by omega]
    simpa using hprev (L - k) k
  · rw [finsum_eq_zero_of_forall_eq_zero fun n' ↦ by
        rw [fodaQuanoProd_eq_zero_of_lt_sum hd q (d + 1 - i) ((L : ℤ) - (k : ℤ)) n' (by omega),
          mul_zero],
      doublyBoundedF_eq_zero_of_neg q (by omega : d + 1 - i ≤ d + 1)
        (by omega : (L : ℤ) - (k : ℤ) < 0)]

/-- Doubly-bounded Foda–Quano–Warnaar refinement over any commutative ring `A` for $2 \le v$,
$1 \le i \le v$, and $L, M \in \mathbb{N}$. -/
theorem theorem4_4_doublyBounded {A : Type*} [CommRing A] (q : A) {v i : ℕ} (hv : 2 ≤ v)
    (hi1 : 1 ≤ i) (hi2 : i ≤ v) (L M : ℕ) :
    (∑ᶠ n : Fin (v - 1) → ℕ, q ^ quadTailExp n *
      qBinomZ q (2 * (L : ℤ) + ((v - i : ℕ) : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ))
        ((M : ℤ) - ((∑ r, n r : ℕ) : ℤ)) * fodaQuanoProd q (v - i) (L : ℤ) n) =
      doublyBoundedF q (v - i) (L : ℤ) (M : ℤ) v := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, v = m + 2 := ⟨v - 2, by omega⟩
  clear hv
  induction m generalizing i L M with
  | zero => exact base_v_two_eq q hi1 hi2 L M
  | succ m ih =>
    rcases eq_or_lt_of_le hi1 with rfl | hi_gt
    · have h1 := theorem4_4_i_eq_one q (by omega : 2 ≤ m + 1 + 2) L M
      exact h1.1.trans h1.2
    · obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i = i' + 1 := ⟨i - 1, by omega⟩
      rw [show m + 1 + 2 - (i' + 1) = m + 2 - i' by omega]
      exact theorem4_4_step_4_12 q (by omega : 2 ≤ m + 2) (by omega : i' ≤ m + 2)
        (fun L' M' ↦ by apply ih <;> omega) (by omega : 1 ≤ i') L M

end DoublyBoundedMultiSum

section SinglyBoundedRefinements

/-- Explicit evaluation at $(v, i, L) = (1, 1, 1)$ in $\mathbb{Z}[X]$ of the bilateral right-hand
side of the singly-bounded refinement:
$\sum_{j \in \mathbb{Z}} (-1)^{|j|} X^{j^2} \binom{2}{1 - j}_X = 1 - X$. -/
theorem rhs_refinement_1_6_v_one_eq :
    (∑ᶠ j : ℤ, (-1 : ℤ[X]) ^ j.natAbs * (Polynomial.X : ℤ[X]) ^ ((1 : ℤ) * j * j).natAbs *
      qBinomZ (Polynomial.X : ℤ[X]) (2 * (1 : ℤ) + ((1 - 1 : ℕ) : ℤ)) ((1 : ℤ) - (1 : ℤ) * j)) =
      1 - Polynomial.X := by
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc (-1 : ℤ) 1) fun j hj ↦ by
    rw [Function.mem_support] at hj; by_contra hnot
    have hnot' : ¬ (-1 ≤ j ∧ j ≤ 1) := by simpa [Finset.mem_Icc] using hnot
    rcases lt_or_ge j (-1) with hlt | hge
    · exact hj (by rw [qBinomZ_of_lt _ (by omega), mul_zero])
    · exact hj (by rw [qBinomZ_of_neg_right _ _ (by omega), mul_zero])]
  rw [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h22 : qBinomZ (Polynomial.X : ℤ[X]) 2 2 = 1 := qBinomZ_self _ (by omega)
  have h21 : qBinomZ (Polynomial.X : ℤ[X]) 2 1 = 1 + Polynomial.X := by
    rw [qBinomZ_one_right _ (by omega)]; simp [qInt_succ]
  have h20 : qBinomZ (Polynomial.X : ℤ[X]) 2 0 = 1 := qBinomZ_zero_right _ (by omega)
  norm_num [h22, h21, h20]; ring

/-- Boundary disproof at $v = 1, i = 1, L = 1$ in $\mathbb{Z}[X]$: the bilateral right-hand side
equals $1 - X$, so it fails coefficient nonnegativity and disagrees with $1$. -/
theorem not_refinement_1_6_v_eq_one :
    ¬ (∑ᶠ j : ℤ, (-1 : ℤ[X]) ^ j.natAbs * (Polynomial.X : ℤ[X]) ^ ((1 : ℤ) * j * j).natAbs *
        qBinomZ (Polynomial.X : ℤ[X]) (2 * (1 : ℤ) + ((1 - 1 : ℕ) : ℤ))
          ((1 : ℤ) - (1 : ℤ) * j)).HasNonnegCoeffs ∧
      (∑ᶠ j : ℤ, (-1 : ℤ[X]) ^ j.natAbs * (Polynomial.X : ℤ[X]) ^ ((1 : ℤ) * j * j).natAbs *
        qBinomZ (Polynomial.X : ℤ[X]) (2 * (1 : ℤ) + ((1 - 1 : ℕ) : ℤ))
          ((1 : ℤ) - (1 : ℤ) * j)) ≠ 1 := by
  rw [rhs_refinement_1_6_v_one_eq]
  refine ⟨fun hnn ↦ ?_, fun heq ↦ by
    simpa [Polynomial.coeff_one] using congrArg (fun p : ℤ[X] ↦ p.coeff 1) heq⟩
  have hc : ((1 - Polynomial.X : ℤ[X])).coeff 1 = -1 := by simp [Polynomial.coeff_one]
  have h1 := hnn 1; change 0 ≤ ((1 - Polynomial.X : ℤ[X])).coeff 1 at h1; omega

private lemma refinement_1_6_complex {q : ℂ} (hq : ‖q‖ < 1) {v i : ℕ} (hv : 2 ≤ v)
    (hi1 : 1 ≤ i) (hi2 : i ≤ v) (L : ℕ) :
    (∑ n ∈ Fintype.piFinset (fun _ : Fin (v - 1) ↦ Finset.range (L + 1)),
      q ^ quadTailExp n * fodaQuanoProd q (v - i) (L : ℤ) n) =
      ∑ j ∈ Finset.Icc (-((L + (v - i) : ℕ) : ℤ)) ((L + (v - i) : ℕ) : ℤ),
        (-1 : ℂ) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs *
          qBinomZ q (2 * (L : ℤ) + ((v - i : ℕ) : ℤ)) ((L : ℤ) - (v : ℤ) * j) := by
  let b : ℕ := v - i
  let N : ℕ := 2 * L + b
  let B : ℕ := L + b
  let P : ℂ := TauCeti.qPochhammer q q N
  let Box := Fintype.piFinset (fun _ : Fin (v - 1) ↦ Finset.range (L + 1))
  let lhsM (M : ℕ) : ℂ := P * ∑ n ∈ Box, (q ^ quadTailExp n *
    qBinomZ q (2 * (L : ℤ) + (b : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ))
      ((M : ℤ) - ((∑ r, n r : ℕ) : ℤ))) * fodaQuanoProd q b (L : ℤ) n
  let rhsM (M : ℕ) : ℂ := P * ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
    (-1 : ℂ) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs *
      qBinomZ q ((L : ℤ) + (M : ℤ) - ((v : ℤ) - 1) * j) ((L : ℤ) - (v : ℤ) * j) *
      qBinomZ q ((L : ℤ) + (b : ℤ) + (M : ℤ) + ((v : ℤ) - 1) * j)
        ((L : ℤ) + (b : ℤ) + (v : ℤ) * j)
  have hd : 0 < v - 1 := by omega
  have hP_ne : P ≠ 0 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq N
  have hstep : ∀ M : ℕ, lhsM M = rhsM M := fun M ↦ by
    dsimp only [lhsM, rhsM]; congr 1
    rw [← finsum_mul_fodaQuanoProd_eq_sum hd q b L le_rfl,
      theorem4_4_doublyBounded q hv hi1 hi2 L M,
      doublyBoundedF_eq_sum_Icc q b (L : ℤ) (M : ℤ) (by omega) B (by omega)]
  have hlhs_lim : Filter.Tendsto lhsM Filter.atTop
      (nhds (∑ n ∈ Box, q ^ quadTailExp n * fodaQuanoProd q b (L : ℤ) n)) := by
    refine (tendsto_finsetSum Box (f := fun n (M : ℕ) ↦ P * ((q ^ quadTailExp n *
      qBinomZ q (2 * (L : ℤ) + (b : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ))
        ((M : ℤ) - ((∑ r, n r : ℕ) : ℤ))) * fodaQuanoProd q b (L : ℤ) n))
      fun n _ ↦ ?_).congr fun M ↦ (Finset.mul_sum _ _ _).symm
    have hqb_eq : ∀ M : ℕ,
        qBinomZ q (2 * (L : ℤ) + (b : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ))
          ((M : ℤ) - ((∑ r, n r : ℕ) : ℤ)) =
          qBinomZ q ((M : ℤ) + (2 * (L : ℤ) + (b : ℤ) - ((∑ r, n r : ℕ) : ℤ))) (N : ℤ) := by
      intro M
      rw [← qBinomZ_sub_self q (2 * (L : ℤ) + (b : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ))
        ((M : ℤ) - ((∑ r, n r : ℕ) : ℤ))]; congr 1 <;> omega
    have hlim1 := tendsto_qBinomZ_add_const_left_atTop hq
      (2 * (L : ℤ) + (b : ℤ) - ((∑ r, n r : ℕ) : ℤ)) (N : ℤ)
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at hlim1
    have hmul := (tendsto_const_nhds (x := P)).mul
      (((tendsto_const_nhds (x := q ^ quadTailExp n)).mul hlim1).mul
        (tendsto_const_nhds (x := fodaQuanoProd q b (L : ℤ) n)))
    rw [show P * ((q ^ quadTailExp n * P⁻¹) * fodaQuanoProd q b (L : ℤ) n) =
        (P * P⁻¹) * (q ^ quadTailExp n * fodaQuanoProd q b (L : ℤ) n) by ring,
      mul_inv_cancel₀ hP_ne, one_mul] at hmul
    exact hmul.congr fun M ↦ by rw [hqb_eq M]
  have hrhs_lim : Filter.Tendsto rhsM Filter.atTop
      (nhds (∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (-1 : ℂ) ^ j.natAbs *
        q ^ ((v : ℤ) * j * j).natAbs * qBinomZ q (N : ℤ) ((L : ℤ) - (v : ℤ) * j))) := by
    refine (tendsto_finsetSum (Finset.Icc (-(B : ℤ)) (B : ℤ)) (f := fun j (M : ℕ) ↦
      P * ((-1 : ℂ) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs *
        qBinomZ q ((M : ℤ) + ((L : ℤ) - ((v : ℤ) - 1) * j)) ((L : ℤ) - (v : ℤ) * j) *
        qBinomZ q ((M : ℤ) + ((L : ℤ) + (b : ℤ) + ((v : ℤ) - 1) * j))
          ((L : ℤ) + (b : ℤ) + (v : ℤ) * j))) fun j _ ↦ ?_).congr fun M ↦ ?_
    · set c₁ : ℤ := (L : ℤ) - (v : ℤ) * j
      set c₂ : ℤ := (L : ℤ) + (b : ℤ) + (v : ℤ) * j
      have hl1 := tendsto_qBinomZ_add_const_left_atTop hq ((L : ℤ) - ((v : ℤ) - 1) * j) c₁
      have hl2 := tendsto_qBinomZ_add_const_left_atTop hq
        ((L : ℤ) + (b : ℤ) + ((v : ℤ) - 1) * j) c₂
      have hmul := (tendsto_const_nhds (x := P)).mul
        (((tendsto_const_nhds (x := (-1 : ℂ) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs)).mul
          hl1).mul hl2)
      have hlim_eq : P * ((-1 : ℂ) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs *
          (if 0 ≤ c₁ then (TauCeti.qPochhammer q q c₁.toNat)⁻¹ else 0) *
          (if 0 ≤ c₂ then (TauCeti.qPochhammer q q c₂.toNat)⁻¹ else 0)) =
          (-1 : ℂ) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs * qBinomZ q (N : ℤ) c₁ := by
        by_cases hc1 : 0 ≤ c₁
        · by_cases hc2 : 0 ≤ c₂
          · simp only [hc1, hc2, ↓reduceIte]
            conv_rhs =>
              rw [show c₁ = (c₁.toNat : ℤ) from (Int.toNat_of_nonneg hc1).symm, qBinomZ_natCast,
                QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (by omega : c₁.toNat ≤ N),
                show N - c₁.toNat = c₂.toNat by omega, div_eq_mul_inv, mul_inv]
            dsimp only [P]; ring
          · simp only [hc1, hc2, ↓reduceIte, mul_zero]
            rw [qBinomZ_of_lt q (by omega : (N : ℤ) < c₁), mul_zero]
        · simp only [hc1, ↓reduceIte, mul_zero, zero_mul]
          rw [qBinomZ_of_neg_right q _ (not_le.mp hc1), mul_zero]
      rwa [hlim_eq] at hmul
    · dsimp only [rhsM]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (L : ℤ) + (M : ℤ) - ((v : ℤ) - 1) * j =
          (M : ℤ) + ((L : ℤ) - ((v : ℤ) - 1) * j) by ring,
        show (L : ℤ) + (b : ℤ) + (M : ℤ) + ((v : ℤ) - 1) * j =
          (M : ℤ) + ((L : ℤ) + (b : ℤ) + ((v : ℤ) - 1) * j) by ring]
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun M ↦ (hstep M).symm)

private lemma aeval_fodaQuanoProd_Z {B : Type*} [CommRing B] {d : ℕ} (x : B) (Δ : ℕ) (L : ℤ)
    (n : Fin d → ℕ) :
    Polynomial.aeval x (fodaQuanoProd (Polynomial.X : ℤ[X]) Δ L n) = fodaQuanoProd x Δ L n := by
  simpa using map_fodaQuanoProd (Polynomial.aeval x).toRingHom (Polynomial.X : ℤ[X]) Δ L n

private lemma aeval_qBinomZ_Z {B : Type*} [CommRing B] (x : B) (u w : ℤ) :
    Polynomial.aeval x (qBinomZ (Polynomial.X : ℤ[X]) u w) = qBinomZ x u w := by
  simpa using map_qBinomZ (Polynomial.aeval x).toRingHom (Polynomial.X : ℤ[X]) u w

/-- Singly-bounded polynomial refinement of Bressoud's even-moduli $i = v$ family over any
commutative ring `A` for $2 \le v$, $1 \le i \le v$, and $L \in \mathbb{N}$. -/
theorem refinement_1_6 {A : Type*} [CommRing A] (q : A) {v i : ℕ} (hv : 2 ≤ v)
    (hi1 : 1 ≤ i) (hi2 : i ≤ v) (L : ℕ) :
    (∑ᶠ n : Fin (v - 1) → ℕ, q ^ quadTailExp n * fodaQuanoProd q (v - i) (L : ℤ) n) =
      ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs *
        qBinomZ q (2 * (L : ℤ) + ((v - i : ℕ) : ℤ)) ((L : ℤ) - (v : ℤ) * j) := by
  have hd : 0 < v - 1 := by omega
  let B : ℕ := L + (v - i)
  have hpolyZ : (∑ n ∈ Fintype.piFinset (fun _ : Fin (v - 1) ↦ Finset.range (L + 1)),
      (Polynomial.X : ℤ[X]) ^ quadTailExp n *
        fodaQuanoProd (Polynomial.X : ℤ[X]) (v - i) (L : ℤ) n) =
      ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        (-1 : ℤ[X]) ^ j.natAbs * (Polynomial.X : ℤ[X]) ^ ((v : ℤ) * j * j).natAbs *
          qBinomZ (Polynomial.X : ℤ[X]) (2 * (L : ℤ) + ((v - i : ℕ) : ℤ))
            ((L : ℤ) - (v : ℤ) * j) := by
    refine eq_of_aeval_complex_norm_lt_one fun z hz ↦ ?_
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X,
      aeval_fodaQuanoProd_Z, aeval_qBinomZ_Z]
    exact refinement_1_6_complex hz hv hi1 hi2 L
  have hA := congrArg (Polynomial.aeval q) hpolyZ
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X,
    aeval_fodaQuanoProd_Z, aeval_qBinomZ_Z] at hA
  rw [finsum_mul_fodaQuanoProd_eq_sum hd q (v - i) L le_rfl, hA]
  refine (finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_).symm
  rw [Function.mem_support] at hj; by_contra hnot
  have hnot' : ¬ (-(B : ℤ) ≤ j ∧ j ≤ (B : ℤ)) := by simpa [Finset.mem_Icc] using hnot
  rcases lt_or_ge j (-(B : ℤ)) with hlt | hge
  · have hvj : (v : ℤ) * j ≤ j := by nlinarith
    exact hj (by rw [qBinomZ_of_lt q (by omega : 2 * (L : ℤ) + ((v - i : ℕ) : ℤ) <
      (L : ℤ) - (v : ℤ) * j), mul_zero])
  · have hj_pos : 0 < j := by omega
    have hvj : j ≤ (v : ℤ) * j := by nlinarith
    exact hj (by rw [qBinomZ_of_neg_right q _ (by omega : (L : ℤ) - (v : ℤ) * j < 0), mul_zero])

/-- Coefficient nonnegativity in $R[X]$ of the bilateral alternating Gaussian $q$-binomial sum
for $2 \le v$ and $1 \le i \le v$ over any ordered commutative ring `R`. -/
theorem hasNonnegCoeffs_refinement_1_6 (R : Type*) [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {v i : ℕ} (hv : 2 ≤ v) (hi1 : 1 ≤ i) (hi2 : i ≤ v) (L : ℕ) :
    (∑ᶠ j : ℤ, (-1 : R[X]) ^ j.natAbs * (Polynomial.X : R[X]) ^ ((v : ℤ) * j * j).natAbs *
      qBinomZ (Polynomial.X : R[X]) (2 * (L : ℤ) + ((v - i : ℕ) : ℤ))
        ((L : ℤ) - (v : ℤ) * j)).HasNonnegCoeffs := by
  have hd : 0 < v - 1 := by omega
  rw [← refinement_1_6 (Polynomial.X : R[X]) hv hi1 hi2 L,
    finsum_mul_fodaQuanoProd_eq_sum hd (Polynomial.X : R[X]) (v - i) L le_rfl]
  exact Polynomial.HasNonnegCoeffs.sum _ fun n _ ↦
    (Polynomial.hasNonnegCoeffs_X_pow _).mul (hasNonnegCoeffs_fodaQuanoProd R (v - i) (L : ℤ) n)

/-- Combined even/odd parity refinement unifying the $i = v$ and $i = v - 1$ specializations for
$2 \le v$ and $L \in \mathbb{N}$ over any commutative ring `A`. -/
theorem combined_refinement_4_14c {A : Type*} [CommRing A] (q : A) {v : ℕ} (hv : 2 ≤ v)
    (L : ℕ) :
    (∑ᶠ n : Fin (v - 1) → ℕ, q ^ quadTailExp n * combinedBressoudProd q (L : ℤ) n) =
      ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs *
        qBinomZ q (L : ℤ) (((L : ℤ) - 2 * (v : ℤ) * j) / 2) := by
  rcases Nat.even_or_odd L with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hcast : ((m + m : ℕ) : ℤ) = 2 * (m : ℤ) := by omega
    have hlhs : (∑ᶠ n : Fin (v - 1) → ℕ,
        q ^ quadTailExp n * combinedBressoudProd q ((m + m : ℕ) : ℤ) n) =
        ∑ᶠ n : Fin (v - 1) → ℕ, q ^ quadTailExp n * fodaQuanoProd q (v - v) (m : ℤ) n := by
      simp [hcast, combinedBressoudProd_even]
    rw [hlhs, refinement_1_6 q hv (by omega : 1 ≤ v) le_rfl m]
    refine finsum_congr fun j ↦ ?_
    let k : ℤ := (v : ℤ) * j
    have h2 : (m : ℤ) - k = (((m + m : ℕ) : ℤ) - 2 * k) / 2 := by omega
    rw [show 2 * (m : ℤ) + ((v - v : ℕ) : ℤ) = ((m + m : ℕ) : ℤ) by omega,
      (by simpa [k, mul_assoc] using h2 : (m : ℤ) - (v : ℤ) * j =
        (((m + m : ℕ) : ℤ) - 2 * (v : ℤ) * j) / 2)]
  · have hcast : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by omega
    have hlhs : (∑ᶠ n : Fin (v - 1) → ℕ,
        q ^ quadTailExp n * combinedBressoudProd q ((2 * m + 1 : ℕ) : ℤ) n) =
        ∑ᶠ n : Fin (v - 1) → ℕ, q ^ quadTailExp n * fodaQuanoProd q (v - (v - 1)) (m : ℤ) n := by
      simp [hcast, combinedBressoudProd_odd, show v - (v - 1) = 1 by omega]
    rw [hlhs, refinement_1_6 q hv (by omega : 1 ≤ v - 1) (by omega : v - 1 ≤ v) m]
    refine finsum_congr fun j ↦ ?_
    let k : ℤ := (v : ℤ) * j
    have h2 : (m : ℤ) - k = (((2 * m + 1 : ℕ) : ℤ) - 2 * k) / 2 := by omega
    rw [show 2 * (m : ℤ) + ((v - (v - 1) : ℕ) : ℤ) = ((2 * m + 1 : ℕ) : ℤ) by omega,
      (by simpa [k, mul_assoc] using h2 : (m : ℤ) - (v : ℤ) * j =
        (((2 * m + 1 : ℕ) : ℤ) - 2 * (v : ℤ) * j) / 2)]

/-- Coefficient nonnegativity in $R[X]$ of the parity-combined alternating Gaussian $q$-binomial
sum for $2 \le v$ and $L \in \mathbb{N}$ over any ordered commutative ring `R`. -/
theorem hasNonnegCoeffs_combined_refinement_4_14c (R : Type*) [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {v : ℕ} (hv : 2 ≤ v) (L : ℕ) :
    (∑ᶠ j : ℤ, (-1 : R[X]) ^ j.natAbs * (Polynomial.X : R[X]) ^ ((v : ℤ) * j * j).natAbs *
      qBinomZ (Polynomial.X : R[X]) (L : ℤ)
        (((L : ℤ) - 2 * (v : ℤ) * j) / 2)).HasNonnegCoeffs := by
  have hd : 0 < v - 1 := by omega
  rw [← combined_refinement_4_14c (Polynomial.X : R[X]) hv L]
  have heq : (∑ᶠ n : Fin (v - 1) → ℕ, (Polynomial.X : R[X]) ^ quadTailExp n *
      combinedBressoudProd (Polynomial.X : R[X]) (L : ℤ) n) =
      ∑ n ∈ Fintype.piFinset (fun _ : Fin (v - 1) ↦ Finset.range (L + 1)),
        (Polynomial.X : R[X]) ^ quadTailExp n *
          combinedBressoudProd (Polynomial.X : R[X]) (L : ℤ) n := by
    rcases Nat.even_or_odd L with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp only [show ((m + m : ℕ) : ℤ) = 2 * (m : ℤ) by omega, combinedBressoudProd_even]
      exact finsum_mul_fodaQuanoProd_eq_sum hd (Polynomial.X : R[X]) 0 m (by omega) _
    · simp only [show ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 by omega, combinedBressoudProd_odd]
      exact finsum_mul_fodaQuanoProd_eq_sum hd (Polynomial.X : R[X]) 1 m (by omega) _
  rw [heq]
  exact Polynomial.HasNonnegCoeffs.sum _ fun n _ ↦
    (Polynomial.hasNonnegCoeffs_X_pow _).mul (hasNonnegCoeffs_combinedBressoudProd R (L : ℤ) n)

end SinglyBoundedRefinements

end Papers.arxiv_2111_13994
