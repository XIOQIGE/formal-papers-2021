module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Galamo Monkam, "The generalization of
   Schr\"oder's theorem (1871): The multinomial theorem for formal power series under
   composition", arXiv:2103.02427 (v1), https://arxiv.org/abs/2103.02427. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02427.Defs
public import Papers.arxiv_2103_02427.SimplexCombinatorics
public import Papers.arxiv_2103_02427.SmallDegreeIterates
public import Papers.arxiv_2103_02427.CompositionMultinomial
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Applications of Composition Multinomiality, Chain Counting, and General Schr\"oder's Theorem

This module formalizes Sections 8 and 9 of `arXiv:2103.02427v1`, recovering $f_3^{(n)}$,
$f_4^{(n)}$, and $f_5^{(n)}$ directly from Theorem 7.1.1 (`CompositionMultinomial.lean`), proving
Proposition 8.3.1 (chain cardinality $2^{k-2} - 1$, polynomiality, and counterexamples to the
literal monomial wording), proving General Schr\"oder's Theorem (Theorem 9.1.1), specializing it
to $f_5^{(n)}$ (Section 9.2) with counterexamples to display typos, and checking non-vacuity via
independent step-by-step iteration on non-degenerate power series.

## Main declarations

* `Papers.arxiv_2103_02427.sec81_coeff_three_compIter`,
  `Papers.arxiv_2103_02427.sec81_coeff_four_compIter_expanded`,
  `Papers.arxiv_2103_02427.sec82_coeff_five_compIter_expanded`: recovery of small-degree iterates
  from Theorem 7.1.1 (matching Corollaries 4.1.1(c), 4.2.1, and 4.2.2).
* `Papers.arxiv_2103_02427.decreasingChains_card` and
  `Papers.arxiv_2103_02427.prop831_chain_count_total`: Proposition 8.3.1 chain count
  $\sum_{\alpha=2}^{k-1} \binom{k-2}{\alpha-1} = 2^{k-2} - 1$.
* `Papers.arxiv_2103_02427.prop831_chainLeadTerm_poly` and
  `Papers.arxiv_2103_02427.prop831_counterexample`: polynomial structure of $B_{\alpha, k}$ and
  counterexamples to the literal monomial wording.
* `Papers.arxiv_2103_02427.schroder_general_theorem`: General Schr\"oder's Theorem
  (Theorem 9.1.1).
* `Papers.arxiv_2103_02427.sec92_schroder_five` and
  `Papers.arxiv_2103_02427.sec92_display_typo_counterexamples`: Section 9.2 derivation of
  $f_5^{(n)}$ under $a_1 = 1$ and display-typo counterexamples.
* `Papers.arxiv_2103_02427.nonvacuity_multinomial_witness`: independent verification of
  Theorem 7.1.1 and Theorem 9.1.1 against direct recursive composition on non-degenerate series.

## Source correspondence

* `main.tex` (`arXiv:2103.02427v1`):
  - Sections 8.1 and 8.2 (`main.tex:616-712`): recovering $f_3^{(n)}, f_4^{(n)}, f_5^{(n)}$ from
    Theorem ``.
  - Section 8.3, Proposition (`main.tex:789-792`): chain count $2^{k-2} - 1$ and polynomial form.
  - Section 9.1, Theorem `` (`main.tex:833-843`, proof `main.tex:845-886`): General
    Schr\"oder's Theorem.
  - Section 9.2 (`main.tex:889-927`): computation of $f_5^{(n)}$ under $a_1 = 1$.

## Formalization Notes

* Section 8.2 (`main.tex:689`) prints $a_1^{j_{3 i_1}}$ for $a_1^{3 i_1}$ in the $j_1 = 4$ summand
  of $A_{2,5}$; Corollary 4.2.2 (`main.tex:302`) has the correct exponent $3 i_1$.
* Proposition 8.3.1 (`main.tex:789-791`) states that the $B_{\alpha, k}$ together form a sum of
  $2^{k-2} - 1$ summands $a_1^{n_1} \cdots a_{k-1}^{n_{k-1}}$; while there are indeed $2^{k-2} - 1$
  chains and each $B_{\alpha,k}(j)$ is a non-constant integer polynomial with zero constant term,
  individual $B_{\alpha,k}(j)$ have multinomial coefficients greater than $1$ and multiple
  monomials (`prop831_counterexample`).
* Section 9.2 displays contain three typographical errors (`sec92_display_typo_counterexamples`):
  `main.tex:902` and `927` omit $a_3$ in $5 a_2^2 a_3$, `main.tex:916` prints $a_{j_3}^{[2]}$ for
  $a_{j_3}^{[1]}$, and `main.tex:917` prints $a_3^{[1]}$ for $a_3^{[2]}$.
-/

public section

namespace Papers.arxiv_2103_02427

open PowerSeries
open scoped BigOperators Nat

section ApplicationsAndProp831

private lemma sum_Ico_two_three {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∑ x ∈ Finset.Ico 2 3, F x = F 2 := by
  rw [show Finset.Ico 2 3 = {2} by decide, Finset.sum_singleton]

private lemma sum_Ico_two_four {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∑ x ∈ Finset.Ico 2 4, F x = F 2 + F 3 := by
  rw [show Finset.Ico 2 4 = {2, 3} by decide, Finset.sum_pair (by decide)]

private lemma sum_Ico_two_five {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∑ x ∈ Finset.Ico 2 5, F x = F 2 + F 3 + F 4 := by
  rw [show Finset.Ico 2 5 = {2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), ← add_assoc]

/-- Section 8.1 (`main.tex:634-646`): $A_{2, 3}$ derived directly from Theorem 7.1.1. -/
theorem sec81_compMultinomial_two_three {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (n : ℕ) :
    compMultinomialTerm f n 2 3 =
      2 * (coeff 1 f) ^ (n - 1) * (coeff 2 f) ^ 2 *
        ∑ i₀ ∈ Finset.range (n - 1),
          (coeff 1 f) ^ (2 * i₀) * ∑ i₁ ∈ Finset.range (n - i₀ - 1), (coeff 1 f) ^ i₁ := by
  rw [(rem712_explicit_terms f n 3).1, sum_Ico_two_three, coeff_three_pow_two hf]
  simp only [Nat.reduceSub, one_mul]
  by_cases hn2 : 2 ≤ n
  · rw [show (coeff 1 f) ^ (n - 2) * coeff 2 f * (2 * coeff 1 f * coeff 2 f) =
        2 * ((coeff 1 f) ^ (n - 2) * coeff 1 f) * (coeff 2 f) ^ 2 by ring,
      ← pow_succ, show n - 2 + 1 = n - 1 by omega]
  · simp [show n - 1 = 0 by omega]

/-- Section 8.1 (`main.tex:631-646`): recovery of $f_3^{(n)}$ (Corollary 4.1.1(c)) from
Theorem 7.1.1. -/
theorem sec81_coeff_three_compIter {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {n : ℕ} (hn : 1 ≤ n) :
    coeff 3 (compIter f n) =
      coeff 3 f * (coeff 1 f) ^ (n - 1) * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (2 * i) +
      2 * (coeff 1 f) ^ (n - 1) * (coeff 2 f) ^ 2 *
        ∑ i₀ ∈ Finset.range (n - 1),
          (coeff 1 f) ^ (2 * i₀) * ∑ i₁ ∈ Finset.range (n - i₀ - 1), (coeff 1 f) ^ i₁ := by
  rw [(compIter_coeff_eq_multinomial hf).2.2 3 n le_rfl hn, sum_Ico_two_three,
    sec81_compMultinomial_two_three hf n]

/-- Section 8.1 (`main.tex:656-660`): explicit formula for $A_{2, 4}$. -/
theorem sec81_compMultinomial_two_four {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (n : ℕ) :
    compMultinomialTerm f n 2 4 =
      ((coeff 1 f) ^ (n - 2) * coeff 2 f * (2 * coeff 1 f * coeff 3 f + (coeff 2 f) ^ 2)) *
        (∑ i₀ ∈ Finset.range (n - 1),
          (coeff 1 f) ^ (3 * i₀) * ∑ i₁ ∈ Finset.range (n - i₀ - 1), (coeff 1 f) ^ i₁) +
      (3 * (coeff 1 f) ^ (n - 1) * coeff 1 f * coeff 2 f * coeff 3 f) *
        (∑ i₀ ∈ Finset.range (n - 1),
          (coeff 1 f) ^ (3 * i₀) *
            ∑ i₁ ∈ Finset.range (n - i₀ - 1), (coeff 1 f) ^ (2 * i₁)) := by
  rw [(rem712_explicit_terms f n 4).1, sum_Ico_two_four, coeff_four_pow_two hf,
    coeff_four_pow_three hf]
  simp only [Nat.reduceSub, one_mul]
  congr 1
  by_cases hn2 : 2 ≤ n
  · have hpow : (coeff 1 f) ^ (n - 2) * (coeff 1 f) ^ 2 = (coeff 1 f) ^ (n - 1) * coeff 1 f := by
      rw [← pow_add, ← pow_succ, show n - 2 + 2 = n - 1 + 1 by omega]
    rw [show (coeff 1 f) ^ (n - 2) * coeff 3 f * (3 * (coeff 1 f) ^ 2 * coeff 2 f) =
        3 * ((coeff 1 f) ^ (n - 2) * (coeff 1 f) ^ 2) * coeff 2 f * coeff 3 f by ring, hpow]
    ring
  · simp [show n - 1 = 0 by omega]

/-- Section 8.1 (`main.tex:664-669`): explicit formula for $A_{3, 4}$. -/
theorem sec81_compMultinomial_three_four {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (n : ℕ) :
    compMultinomialTerm f n 3 4 =
      6 * (coeff 1 f) ^ n * (coeff 2 f) ^ 3 *
        ∑ i₀ ∈ Finset.range (n - 2),
          (coeff 1 f) ^ (3 * i₀) *
            ∑ i₁ ∈ Finset.range (n - i₀ - 2),
              (coeff 1 f) ^ (2 * i₁) *
                ∑ i₂ ∈ Finset.range (n - i₀ - i₁ - 2), (coeff 1 f) ^ i₂ := by
  rw [(rem712_explicit_terms f n 4).2.1, sum_Ico_two_four, Finset.Ico_self, Finset.sum_empty,
    zero_add, sum_Ico_two_three, coeff_three_pow_two hf, coeff_four_pow_three hf]
  simp only [Nat.reduceSub, one_mul]
  by_cases hn3 : 3 ≤ n
  · have hpow : (coeff 1 f) ^ (n - 3) * coeff 1 f * (coeff 1 f) ^ 2 = (coeff 1 f) ^ n := by
      rw [← pow_succ, ← pow_add, show n - 3 + 1 + 2 = n by omega]
    rw [show (coeff 1 f) ^ (n - 3) * coeff 2 f * (2 * coeff 1 f * coeff 2 f) *
        (3 * (coeff 1 f) ^ 2 * coeff 2 f) =
        6 * ((coeff 1 f) ^ (n - 3) * coeff 1 f * (coeff 1 f) ^ 2) * (coeff 2 f) ^ 3 by ring, hpow]
  · simp [show n - 2 = 0 by omega]

/-- Section 8.1 (`main.tex:651`): $f_4^{(n)}$ decomposition into $A_{2,4} + A_{3,4}$ from
Theorem 7.1.1. -/
theorem sec81_coeff_four_compIter {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {n : ℕ} (hn : 1 ≤ n) :
    coeff 4 (compIter f n) =
      coeff 4 f * (coeff 1 f) ^ (n - 1) * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (3 * i) +
      compMultinomialTerm f n 2 4 + compMultinomialTerm f n 3 4 := by
  rw [(compIter_coeff_eq_multinomial hf).2.2 4 n (by omega) hn, sum_Ico_two_four]
  ring

/-- Section 8.1 (`main.tex:651-670`): full expanded recovery of Corollary 4.2.1 (`f_4^{(n)}`)
directly from Theorem 7.1.1 (`sec81_coeff_four_compIter`, `sec81_compMultinomial_two_four`,
`sec81_compMultinomial_three_four`). -/
theorem sec81_coeff_four_compIter_expanded {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {n : ℕ} (hn : 1 ≤ n) :
    coeff 4 (compIter f n) =
      (coeff 1 f) ^ (n - 1) * coeff 4 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (3 * i) +
        (coeff 1 f) ^ (n - 1) * coeff 2 f * coeff 3 f *
          (3 * coeff 1 f * ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (3 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (2 * i₁) +
            2 * ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (3 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁) +
        (coeff 2 f) ^ 3 * (coeff 1 f) ^ (n - 2) *
          (∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (3 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ +
            6 * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range (n - 2), (coeff 1 f) ^ (3 * i) *
              ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (2 * i₁) *
                ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) := by
  rw [sec81_coeff_four_compIter hf hn, sec81_compMultinomial_two_four hf n,
    sec81_compMultinomial_three_four hf n]
  let S₁ : R := ∑ i₀ ∈ Finset.range (n - 1),
      (coeff 1 f) ^ (3 * i₀) * ∑ i₁ ∈ Finset.range (n - i₀ - 1), (coeff 1 f) ^ i₁
  let S₃ : R := ∑ i₀ ∈ Finset.range (n - 2),
      (coeff 1 f) ^ (3 * i₀) * ∑ i₁ ∈ Finset.range (n - i₀ - 2),
        (coeff 1 f) ^ (2 * i₁) * ∑ i₂ ∈ Finset.range (n - i₀ - i₁ - 2), (coeff 1 f) ^ i₂
  have hp1 : (coeff 1 f) ^ (n - 2) * coeff 1 f * S₁ = (coeff 1 f) ^ (n - 1) * S₁ := by
    by_cases hn2 : 2 ≤ n
    · rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    · simp [S₁, show n - 1 = 0 by omega]
  have hp2 : (coeff 1 f) ^ (n - 2) * (coeff 1 f) ^ 2 * S₃ = (coeff 1 f) ^ n * S₃ := by
    by_cases hn2 : 2 ≤ n
    · rw [← pow_add, show n - 2 + 2 = n by omega]
    · simp [S₃, show n - 2 = 0 by omega]
  change _ = _
  calc
    _ = coeff 4 f * (coeff 1 f) ^ (n - 1) * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (3 * i) +
          2 * coeff 2 f * coeff 3 f * ((coeff 1 f) ^ (n - 2) * coeff 1 f * S₁) +
          (coeff 2 f) ^ 3 * (coeff 1 f) ^ (n - 2) * S₁ +
          3 * (coeff 1 f) ^ (n - 1) * coeff 1 f * coeff 2 f * coeff 3 f *
            ∑ i₀ ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (3 * i₀) * ∑ i₁ ∈ Finset.range (n - i₀ - 1), (coeff 1 f) ^ (2 * i₁) +
          6 * (coeff 2 f) ^ 3 * ((coeff 1 f) ^ n * S₃) := by dsimp [S₁, S₃]; ring
    _ = coeff 4 f * (coeff 1 f) ^ (n - 1) * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (3 * i) +
          2 * coeff 2 f * coeff 3 f * ((coeff 1 f) ^ (n - 1) * S₁) +
          (coeff 2 f) ^ 3 * (coeff 1 f) ^ (n - 2) * S₁ +
          3 * (coeff 1 f) ^ (n - 1) * coeff 1 f * coeff 2 f * coeff 3 f *
            ∑ i₀ ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (3 * i₀) * ∑ i₁ ∈ Finset.range (n - i₀ - 1), (coeff 1 f) ^ (2 * i₁) +
          6 * (coeff 2 f) ^ 3 * ((coeff 1 f) ^ (n - 2) * (coeff 1 f) ^ 2 * S₃) := by
      rw [hp1, ← hp2]
    _ = _ := by dsimp [S₁, S₃]; ring

/-- Section 8.2 (`main.tex:686-690`): explicit formula for $A_{2, 5}$. -/
theorem sec82_compMultinomial_two_five {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    compMultinomialTerm f n 2 5 =
      ((coeff 1 f) ^ (n - 2) * coeff 2 f * coeff 5 (f ^ 2)) *
        (∑ i₀ ∈ Finset.range (n - 1),
          (coeff 1 f) ^ (4 * i₀) * ∑ i₁ ∈ Finset.range (n - i₀ - 1), (coeff 1 f) ^ i₁) +
      ((coeff 1 f) ^ (n - 2) * coeff 3 f * coeff 5 (f ^ 3)) *
        (∑ i₀ ∈ Finset.range (n - 1),
          (coeff 1 f) ^ (4 * i₀) * ∑ i₁ ∈ Finset.range (n - i₀ - 1), (coeff 1 f) ^ (2 * i₁)) +
      ((coeff 1 f) ^ (n - 2) * coeff 4 f * coeff 5 (f ^ 4)) *
        (∑ i₀ ∈ Finset.range (n - 1),
          (coeff 1 f) ^ (4 * i₀) *
            ∑ i₁ ∈ Finset.range (n - i₀ - 1), (coeff 1 f) ^ (3 * i₁)) := by
  rw [(rem712_explicit_terms f n 5).1, sum_Ico_two_five]
  simp only [Nat.reduceSub, one_mul]

/-- Section 8.2 (`main.tex:697-703`): explicit formula for $A_{3, 5}$. -/
theorem sec82_compMultinomial_three_five {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    compMultinomialTerm f n 3 5 =
      ((coeff 1 f) ^ (n - 3) * coeff 2 f * coeff 3 (f ^ 2) * coeff 5 (f ^ 3)) *
        (∑ i₀ ∈ Finset.range (n - 2),
          (coeff 1 f) ^ (4 * i₀) *
            ∑ i₁ ∈ Finset.range (n - i₀ - 2),
              (coeff 1 f) ^ (2 * i₁) *
                ∑ i₂ ∈ Finset.range (n - i₀ - i₁ - 2), (coeff 1 f) ^ i₂) +
      ((coeff 1 f) ^ (n - 3) * coeff 2 f * coeff 4 (f ^ 2) * coeff 5 (f ^ 4)) *
        (∑ i₀ ∈ Finset.range (n - 2),
          (coeff 1 f) ^ (4 * i₀) *
            ∑ i₁ ∈ Finset.range (n - i₀ - 2),
              (coeff 1 f) ^ (3 * i₁) *
                ∑ i₂ ∈ Finset.range (n - i₀ - i₁ - 2), (coeff 1 f) ^ i₂) +
      ((coeff 1 f) ^ (n - 3) * coeff 3 f * coeff 4 (f ^ 3) * coeff 5 (f ^ 4)) *
        (∑ i₀ ∈ Finset.range (n - 2),
          (coeff 1 f) ^ (4 * i₀) *
            ∑ i₁ ∈ Finset.range (n - i₀ - 2),
              (coeff 1 f) ^ (3 * i₁) *
                ∑ i₂ ∈ Finset.range (n - i₀ - i₁ - 2), (coeff 1 f) ^ (2 * i₂)) := by
  rw [(rem712_explicit_terms f n 5).2.1, sum_Ico_two_five, Finset.Ico_self, Finset.sum_empty,
    zero_add, sum_Ico_two_three, sum_Ico_two_four]
  simp only [Nat.reduceSub, one_mul, add_assoc]

/-- Section 8.2 (`main.tex:707-711`): explicit formula for $A_{4, 5}$. -/
theorem sec82_compMultinomial_four_five {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    compMultinomialTerm f n 4 5 =
      ((coeff 1 f) ^ (n - 4) * coeff 2 f * coeff 3 (f ^ 2) * coeff 4 (f ^ 3) * coeff 5 (f ^ 4)) *
        ∑ i₀ ∈ Finset.range (n - 3),
          (coeff 1 f) ^ (4 * i₀) *
            ∑ i₁ ∈ Finset.range (n - i₀ - 3),
              (coeff 1 f) ^ (3 * i₁) *
                ∑ i₂ ∈ Finset.range (n - i₀ - i₁ - 3),
                  (coeff 1 f) ^ (2 * i₂) *
                    ∑ i₃ ∈ Finset.range (n - i₀ - i₁ - i₂ - 3), (coeff 1 f) ^ i₃ := by
  rw [(rem712_explicit_terms f n 5).2.2, sum_Ico_two_five, Finset.Ico_self, Finset.sum_empty,
    zero_add, sum_Ico_two_three, Finset.Ico_self, Finset.sum_empty, zero_add, sum_Ico_two_four,
    Finset.Ico_self, Finset.sum_empty, zero_add, sum_Ico_two_three]
  simp only [Nat.reduceSub, one_mul]

/-- Section 8.2 (`main.tex:679`): $f_5^{(n)}$ decomposition into $A_{2,5} + A_{3,5} + A_{4,5}$
from Theorem 7.1.1. -/
theorem sec82_coeff_five_compIter {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {n : ℕ} (hn : 1 ≤ n) :
    coeff 5 (compIter f n) =
      coeff 5 f * (coeff 1 f) ^ (n - 1) * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (4 * i) +
      compMultinomialTerm f n 2 5 + compMultinomialTerm f n 3 5 + compMultinomialTerm f n 4 5 := by
  rw [(compIter_coeff_eq_multinomial hf).2.2 5 n (by omega) hn, sum_Ico_two_five]
  ring

/-- Section 8.2 (`main.tex:672-712`): full expanded recovery of Corollary 4.2.2 (`f_5^{(n)}`)
directly from Theorem 7.1.1 (`sec82_coeff_five_compIter` and `sec82_compMultinomial_*_five`). -/
theorem sec82_coeff_five_compIter_expanded {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {n : ℕ} (hn : 1 ≤ n) :
    coeff 5 (compIter f n) =
      (coeff 1 f) ^ (n - 1) * coeff 5 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (4 * i) +
        (coeff 1 f) ^ (n - 1) * coeff 2 f * coeff 4 f *
          (2 * ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ +
            4 * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (3 * i₁)) +
        (coeff 1 f) ^ (n - 2) * coeff 3 f *
          (3 * (coeff 1 f) ^ 2 * coeff 3 f * ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (2 * i₁) +
            (coeff 2 f) ^ 2 *
              (2 * ∑ i ∈ Finset.range (n - 1),
                  (coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ +
                4 * (coeff 1 f) ^ 3 * ∑ i ∈ Finset.range (n - 2), (coeff 1 f) ^ (4 * i) *
                  (3 * coeff 1 f * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (3 * i₁) *
                      ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ (2 * i₂) +
                    2 * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (3 * i₁) *
                      ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) +
                6 * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range (n - 2), (coeff 1 f) ^ (4 * i) *
                  ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (2 * i₁) *
                    ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂ +
                3 * coeff 1 f * ∑ i ∈ Finset.range (n - 1),
                  (coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 1),
                    (coeff 1 f) ^ (2 * i₁))) +
        (coeff 1 f) ^ (n - 2) * (coeff 2 f) ^ 4 *
          (∑ i ∈ Finset.range (n - 2), (coeff 1 f) ^ (4 * i) *
              (4 * (coeff 1 f) ^ 2 * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (3 * i₁) *
                  ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂ +
                6 * coeff 1 f * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (2 * i₁) *
                  ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) +
            24 * (coeff 1 f) ^ 4 * ∑ i ∈ Finset.range (n - 3), (coeff 1 f) ^ (4 * i) *
              ∑ i₁ ∈ Finset.range (n - i - 3), (coeff 1 f) ^ (3 * i₁) *
                ∑ i₂ ∈ Finset.range (n - i - i₁ - 3), (coeff 1 f) ^ (2 * i₂) *
                  ∑ i₃ ∈ Finset.range (n - i - i₁ - i₂ - 3), (coeff 1 f) ^ i₃) := by
  rw [sec82_coeff_five_compIter hf hn, sec82_compMultinomial_two_five,
    sec82_compMultinomial_three_five, sec82_compMultinomial_four_five,
    coeff_five_pow_two hf, coeff_five_pow_three hf, coeff_five_pow_four hf,
    coeff_three_pow_two hf, coeff_four_pow_two hf, coeff_four_pow_three hf]
  have h1 : ∀ S : ℕ → R,
      (coeff 1 f) ^ (n - 2) * coeff 1 f * ∑ i ∈ Finset.range (n - 1), S i =
        (coeff 1 f) ^ (n - 1) * ∑ i ∈ Finset.range (n - 1), S i := fun S ↦ by
    by_cases hn2 : 2 ≤ n
    · rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    · simp [show n - 1 = 0 by omega]
  have h1_3 : ∀ S : ℕ → R,
      (coeff 1 f) ^ (n - 2) * (coeff 1 f) ^ 3 * ∑ i ∈ Finset.range (n - 1), S i =
        (coeff 1 f) ^ (n - 1) * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range (n - 1), S i := fun S ↦ by
    by_cases hn2 : 2 ≤ n
    · rw [← pow_add, ← pow_add, show n - 2 + 3 = n - 1 + 2 by omega]
    · simp [show n - 1 = 0 by omega]
  have h2_add : ∀ m : ℕ, ∀ S : ℕ → R,
      (coeff 1 f) ^ (n - 3) * (coeff 1 f) ^ (m + 1) * ∑ i ∈ Finset.range (n - 2), S i =
        (coeff 1 f) ^ (n - 2) * (coeff 1 f) ^ m * ∑ i ∈ Finset.range (n - 2), S i := fun m S ↦ by
    by_cases hn3 : 3 ≤ n
    · rw [← pow_add, ← pow_add, show n - 3 + (m + 1) = n - 2 + m by omega]
    · simp [show n - 2 = 0 by omega]
  have h3_add : ∀ S : ℕ → R,
      (coeff 1 f) ^ (n - 4) * (coeff 1 f) ^ 6 * ∑ i ∈ Finset.range (n - 3), S i =
        (coeff 1 f) ^ (n - 2) * (coeff 1 f) ^ 4 * ∑ i ∈ Finset.range (n - 3), S i := fun S ↦ by
    by_cases hn4 : 4 ≤ n
    · rw [← pow_add, ← pow_add, show n - 4 + 6 = n - 2 + 4 by omega]
    · simp [show n - 3 = 0 by omega]
  let S41 : ℕ → R := fun i₀ ↦
    (coeff 1 f) ^ (4 * i₀) * ∑ i₁ ∈ Finset.range (n - i₀ - 1), (coeff 1 f) ^ i₁
  let S43 : ℕ → R := fun i₀ ↦
    (coeff 1 f) ^ (4 * i₀) * ∑ i₁ ∈ Finset.range (n - i₀ - 1), (coeff 1 f) ^ (3 * i₁)
  let S421 : ℕ → R := fun i₀ ↦
    (coeff 1 f) ^ (4 * i₀) * ∑ i₁ ∈ Finset.range (n - i₀ - 2),
      (coeff 1 f) ^ (2 * i₁) * ∑ i₂ ∈ Finset.range (n - i₀ - i₁ - 2), (coeff 1 f) ^ i₂
  let S431 : ℕ → R := fun i₀ ↦
    (coeff 1 f) ^ (4 * i₀) * ∑ i₁ ∈ Finset.range (n - i₀ - 2),
      (coeff 1 f) ^ (3 * i₁) * ∑ i₂ ∈ Finset.range (n - i₀ - i₁ - 2), (coeff 1 f) ^ i₂
  let S432 : ℕ → R := fun i₀ ↦
    (coeff 1 f) ^ (4 * i₀) * ∑ i₁ ∈ Finset.range (n - i₀ - 2),
      (coeff 1 f) ^ (3 * i₁) * ∑ i₂ ∈ Finset.range (n - i₀ - i₁ - 2), (coeff 1 f) ^ (2 * i₂)
  let S4321 : ℕ → R := fun i₀ ↦
    (coeff 1 f) ^ (4 * i₀) * ∑ i₁ ∈ Finset.range (n - i₀ - 3),
      (coeff 1 f) ^ (3 * i₁) * ∑ i₂ ∈ Finset.range (n - i₀ - i₁ - 3),
        (coeff 1 f) ^ (2 * i₂) * ∑ i₃ ∈ Finset.range (n - i₀ - i₁ - i₂ - 3), (coeff 1 f) ^ i₃
  have e1 := h1 S41
  have e2 := h1_3 S43
  have e3 := h2_add 2 S421
  have e4 := h2_add 1 S421
  have e5 := h2_add 3 S431
  have e6 := h2_add 2 S431
  have e7 := h2_add 4 S432
  have e8 := h3_add S4321
  simp only [Nat.reduceAdd, pow_one] at e3 e4 e5 e6 e7
  have hsum_combine :
      6 * coeff 1 f * ∑ i ∈ Finset.range (n - 2), S421 i +
        4 * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range (n - 2), S431 i =
        ∑ i ∈ Finset.range (n - 2), (coeff 1 f) ^ (4 * i) *
          (4 * (coeff 1 f) ^ 2 * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (3 * i₁) *
              ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂ +
            6 * coeff 1 f * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (2 * i₁) *
              ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [S421, S431]; ring
  have hsum_combine2 :
      3 * coeff 1 f * ∑ i ∈ Finset.range (n - 2), S432 i +
        2 * ∑ i ∈ Finset.range (n - 2), S431 i =
        ∑ i ∈ Finset.range (n - 2), (coeff 1 f) ^ (4 * i) *
          (3 * coeff 1 f * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (3 * i₁) *
              ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ (2 * i₂) +
            2 * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (3 * i₁) *
              ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [S431, S432]; ring
  change _ = _
  rw [← hsum_combine, ← hsum_combine2]
  calc
    _ = 2 * coeff 2 f * coeff 4 f *
          ((coeff 1 f) ^ (n - 2) * coeff 1 f * ∑ i ∈ Finset.range (n - 1), S41 i) +
        4 * coeff 2 f * coeff 4 f *
          ((coeff 1 f) ^ (n - 2) * (coeff 1 f) ^ 3 * ∑ i ∈ Finset.range (n - 1), S43 i) +
        6 * coeff 3 f * (coeff 2 f) ^ 2 *
          ((coeff 1 f) ^ (n - 3) * (coeff 1 f) ^ 3 * ∑ i ∈ Finset.range (n - 2), S421 i) +
        6 * (coeff 2 f) ^ 4 *
          ((coeff 1 f) ^ (n - 3) * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range (n - 2), S421 i) +
        8 * coeff 3 f * (coeff 2 f) ^ 2 *
          ((coeff 1 f) ^ (n - 3) * (coeff 1 f) ^ 4 * ∑ i ∈ Finset.range (n - 2), S431 i) +
        4 * (coeff 2 f) ^ 4 *
          ((coeff 1 f) ^ (n - 3) * (coeff 1 f) ^ 3 * ∑ i ∈ Finset.range (n - 2), S431 i) +
        12 * coeff 3 f * (coeff 2 f) ^ 2 *
          ((coeff 1 f) ^ (n - 3) * (coeff 1 f) ^ 5 * ∑ i ∈ Finset.range (n - 2), S432 i) +
        24 * (coeff 2 f) ^ 4 *
          ((coeff 1 f) ^ (n - 4) * (coeff 1 f) ^ 6 * ∑ i ∈ Finset.range (n - 3), S4321 i) +
        (coeff 5 f * (coeff 1 f) ^ (n - 1) * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (4 * i) +
          2 * (coeff 1 f) ^ (n - 2) * (coeff 2 f) ^ 2 * coeff 3 f *
            ∑ i ∈ Finset.range (n - 1), S41 i +
          (3 * (coeff 1 f) ^ (n - 2) * (coeff 1 f) ^ 2 * (coeff 3 f) ^ 2 +
            3 * (coeff 1 f) ^ (n - 2) * coeff 1 f * coeff 3 f * (coeff 2 f) ^ 2) *
              ∑ i ∈ Finset.range (n - 1), (coeff 1 f) ^ (4 * i) *
                ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (2 * i₁)) := by
        dsimp [S41, S43, S421, S431, S432, S4321]; ring
    _ = _ := by
        rw [e1, e2, e3, e4, e5, e6, e7, e8]
        dsimp [S41, S43, S421, S431, S432, S4321]; ring

/-- Proposition 8.3.1 (`main.tex:789-792`): for $2 \le \alpha \le k - 1$, the number of strictly
decreasing chains in `decreasingChains α k` is $\binom{k - 2}{\alpha - 1}$. -/
theorem decreasingChains_card {α k : ℕ} (hα : 2 ≤ α) (hαk : α ≤ k - 1) :
    (decreasingChains α k).card = (k - 2).choose (α - 1) := by
  have hk2 : 3 ≤ k := by omega
  let rev (m : Fin (α - 1)) : Fin (α - 1) := ⟨(α - 1) - 1 - m.1, by omega⟩
  have hrev_inv : ∀ m : Fin (α - 1), rev (rev m) = m := fun m ↦ Fin.ext (by dsimp [rev]; omega)
  have hrev_anti : StrictAnti rev := fun a b hab ↦ by
    change (α - 1) - 1 - b.1 < (α - 1) - 1 - a.1; omega
  have hbij : (decreasingChains α k).card =
      ((Finset.Icc 2 (k - 1)).powersetCard (α - 1)).card := by
    refine Finset.card_bij
      (fun j _ ↦ Finset.univ.image (fun m : Fin (α - 1) ↦ j ⟨m.1 + 1, by omega⟩)) ?_ ?_ ?_
    · intro j hj
      rw [mem_decreasingChains_iff α k (by omega) j] at hj
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
        exact hj.mem_Icc (by change 1 ≤ m.1 + 1; omega)
      · rw [Finset.card_image_of_injective _ (fun m₁ m₂ hm ↦ by
          have := congrArg Fin.val (hj.strictAnti.injective hm); ext; dsimp only at this; omega),
          Finset.card_fin]
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [mem_decreasingChains_iff α k (by omega) j₁] at hj₁
      rw [mem_decreasingChains_iff α k (by omega) j₂] at hj₂
      let f₁ : Fin (α - 1) → ℕ := fun m ↦ j₁ ⟨(rev m).1 + 1, by omega⟩
      let f₂ : Fin (α - 1) → ℕ := fun m ↦ j₂ ⟨(rev m).1 + 1, by omega⟩
      have hmono : ∀ {j : Fin α → ℕ}, IsStrictDecrChain k α j →
          StrictMono (fun m : Fin (α - 1) ↦ j ⟨(rev m).1 + 1, by omega⟩) :=
        fun hj a b hab ↦ hj.strictAnti (Nat.add_lt_add_right (hrev_anti hab) 1)
      have hrg : ∀ j : Fin α → ℕ,
          Set.range (fun m : Fin (α - 1) ↦ j ⟨(rev m).1 + 1, by omega⟩) =
            ↑(Finset.univ.image (fun m : Fin (α - 1) ↦ j ⟨m.1 + 1, by omega⟩)) := fun j ↦ by
        ext x
        simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨m, hm⟩ ↦ ⟨rev m, hm⟩, fun ⟨m, hm⟩ ↦
          ⟨rev m, (congrArg j (Fin.ext (by dsimp [rev]; omega))).trans hm⟩⟩
      have hfeq : f₁ = f₂ := ((hmono hj₁).range_inj_of_wellFoundedLT (hmono hj₂)).mp
        (by rw [hrg j₁, hrg j₂, heq])
      ext m
      rcases Nat.eq_zero_or_pos m.1 with hm0 | hmpos
      · rw [show m = ⟨0, by omega⟩ from Fin.ext hm0, hj₁.head (by omega), hj₂.head (by omega)]
      · have hval := congrFun hfeq (rev ⟨m.1 - 1, by omega⟩)
        dsimp only [f₁, f₂] at hval
        exact (congrArg j₁ (Fin.ext (by dsimp [rev]; omega))).symm.trans
          (hval.trans (congrArg j₂ (Fin.ext (by dsimp [rev]; omega))))
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      let e := s.orderEmbOfFin hs.2
      let j : Fin α → ℕ := fun m ↦ if hm : m.1 = 0 then k else e (rev ⟨m.1 - 1, by omega⟩)
      have hj_mem : j ∈ decreasingChains α k := by
        rw [mem_decreasingChains_iff α k (by omega) j, isStrictDecrChain_iff]
        refine ⟨fun _ ↦ by simp [j], fun a b hab ↦ ?_, fun m ↦ ?_⟩
        · change j b < j a
          by_cases ha : a.1 = 0
          · have hb : b.1 ≠ 0 := by omega
            simp only [j, ha, ↓reduceDIte, hb]
            have hle : e (rev ⟨b.1 - 1, by omega⟩) ≤ k - 1 :=
              (Finset.mem_Icc.mp (hs.1 (s.orderEmbOfFin_mem hs.2 _))).2
            omega
          · have hb : b.1 ≠ 0 := by omega
            simp only [j, ha, ↓reduceDIte, hb]
            exact e.strictMono (hrev_anti (by change a.1 - 1 < b.1 - 1; omega))
        · by_cases hm : m.1 = 0
          · simp only [j, hm, ↓reduceDIte]; omega
          · simp only [j, hm, ↓reduceDIte]
            exact (Finset.mem_Icc.mp (hs.1 (s.orderEmbOfFin_mem hs.2 _))).1
      refine ⟨j, hj_mem, ?_⟩
      ext x; rw [Finset.mem_image]
      constructor
      · rintro ⟨m, _, rfl⟩
        simp only [j, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
        exact s.orderEmbOfFin_mem hs.2 _
      · intro hx
        rcases (Finset.range_orderEmbOfFin s hs.2 ▸ hx : x ∈ Set.range e) with ⟨r, rfl⟩
        refine ⟨rev r, Finset.mem_univ _, ?_⟩
        simp only [j, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
        exact congrArg e (hrev_inv r)
  rw [hbij, Finset.card_powersetCard, Nat.card_Icc, show k - 1 + 1 - 2 = k - 2 by omega]

/-- Total number of strictly decreasing chains in Proposition 8.3.1 (`main.tex:789-792`):
$$\sum_{\alpha = 2}^{k - 1} \binom{k - 2}{\alpha - 1} = 2^{k - 2} - 1 \quad (k \ge 2).$$ -/
theorem prop831_chain_count_total {k : ℕ} (hk : 2 ≤ k) :
    ∑ α ∈ Finset.Ico 2 k, (decreasingChains α k).card = 2 ^ (k - 2) - 1 := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · simp
  have hcongr :
      ∑ α ∈ Finset.Ico 2 k, (decreasingChains α k).card =
        ∑ α ∈ Finset.Ico 2 k, (k - 2).choose (α - 1) :=
    Finset.sum_congr rfl fun α hα ↦
      decreasingChains_card (Finset.mem_Ico.mp hα).1 (by have := (Finset.mem_Ico.mp hα).2; omega)
  have hshift :
      ∑ α ∈ Finset.Ico 2 k, (k - 2).choose (α - 1) =
        ∑ r ∈ Finset.Ico 1 (k - 1), (k - 2).choose r :=
    Finset.sum_bij' (fun α _ ↦ α - 1) (fun r _ ↦ r + 1)
      (fun _ hα ↦ by rw [Finset.mem_Ico] at hα ⊢; omega)
      (fun _ hr ↦ by rw [Finset.mem_Ico] at hr ⊢; omega)
      (fun _ hα ↦ by rw [Finset.mem_Ico] at hα; omega) (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
  rw [hcongr, hshift]
  have hfull := Nat.sum_range_choose (k - 2)
  rw [Finset.range_eq_Ico, show k - 2 + 1 = k - 1 by omega,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k - 1), Nat.choose_zero_right,
    Nat.zero_add] at hfull
  have hpow : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  omega

private lemma eval_ones_multinomialMvPoly_pos {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    0 < MvPolynomial.eval (fun _ : Fin (k - i + 1) ↦ (1 : ℤ)) (multinomialMvPoly i k) := by
  let g : ℤ⟦X⟧ := ∑ r ∈ Finset.range k, (X : ℤ⟦X⟧) ^ (r + 1)
  have hg_zero : g ∈ zeroConstSeries ℤ := by
    rw [mem_zeroConstSeries_iff]
    simp only [g, map_sum, map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero _),
      Finset.sum_const_zero]
  have hg_coeff : ∀ m : ℕ, coeff m g = if 1 ≤ m ∧ m ≤ k then 1 else 0 := fun m ↦ by
    simp only [g, map_sum, coeff_X_pow]
    by_cases hm : 1 ≤ m ∧ m ≤ k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), Finset.sum_eq_single (m - 1)]
      · exact ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)
      · intro r _ hr; exact ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hr)
      · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
      exact Finset.sum_eq_zero fun r hr ↦
        ite_eq_right_iff.mpr (fun h ↦ absurd ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩ hm)
  have heval := coeff_pow_eq_eval_multinomialMvPoly (i := i) (k := k) hg_zero hi hik
  have hcast : MvPolynomial.eval (fun _ : Fin (k - i + 1) ↦ (1 : ℤ)) (multinomialMvPoly i k) =
      coeff k (g ^ i) := by
    rw [heval]
    have hvar : (fun j : Fin (k - i + 1) ↦ coeff (j.1 + 1) g) = fun _ ↦ (1 : ℤ) := by
      ext j
      rw [hg_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Nat.succ_pos _, by omega⟩ h)]
    rw [hvar]
    symm
    change MvPolynomial.eval (fun _ ↦ (1 : ℤ))
        (MvPolynomial.map (Int.castRingHom ℤ) (multinomialMvPoly i k)) =
      MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (multinomialMvPoly i k)
    have hid : Int.castRingHom ℤ = RingHom.id ℤ := by ext x; simp
    rw [hid, MvPolynomial.map_id]
  rw [hcast]
  have hpos : ∀ a b : ℕ, (∀ m, 0 ≤ coeff m (g ^ a)) ∧
      (1 ≤ a → a ≤ b → b ≤ k → 1 ≤ coeff b (g ^ a)) := by
    intro a
    induction a with
    | zero =>
      intro b
      refine ⟨fun m ↦ ?_, fun h1 _ _ ↦ by omega⟩
      rw [pow_zero, coeff_one]; split_ifs <;> norm_num
    | succ a ih =>
      intro b
      have hnn : ∀ m, ∀ p ∈ Finset.antidiagonal m, (0 : ℤ) ≤ coeff p.1 (g ^ a) * coeff p.2 g :=
        fun _ p _ ↦ mul_nonneg ((ih p.1).1 p.1) (by rw [hg_coeff]; split_ifs <;> norm_num)
      refine ⟨fun m ↦ by rw [pow_succ, coeff_mul]; exact Finset.sum_nonneg (hnn m),
        fun _ hab hbk ↦ ?_⟩
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · rw [pow_one, hg_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, hbk⟩ h)]
      · rw [pow_succ, coeff_mul]
        have hmem : (b - 1, 1) ∈ Finset.antidiagonal b := Finset.mem_antidiagonal.mpr (by omega)
        have hle1 : 1 ≤ coeff (b - 1) (g ^ a) * coeff 1 g := by
          have hg1 : coeff 1 g = 1 := by
            rw [hg_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨le_rfl, by omega⟩ h)]
          rw [hg1, mul_one]; exact (ih (b - 1)).2 ha (by omega) (by omega)
        exact le_trans hle1 (Finset.single_le_sum (hnn b) hmem)
  exact lt_of_lt_of_le zero_lt_one ((hpos i k).2 hi hik le_rfl)

/-- Proposition 8.3.1 (polynomial form): for $2 \le \alpha \le k - 1$, each
`chainLeadTerm f n α j` ($B_{\alpha, k}(j)$) is a non-constant universal integer polynomial in
$(a_1, \dots, a_{k-1})$ with zero constant term. -/
theorem prop831_chainLeadTerm_poly {n α k : ℕ} (hα : 2 ≤ α) (hαk : α ≤ k - 1)
    {j : Fin α → ℕ} (hj : j ∈ decreasingChains α k) :
    ∃ P : MvPolynomial (Fin (k - 1)) ℤ,
      MvPolynomial.eval (fun _ : Fin (k - 1) ↦ (0 : ℤ)) P = 0 ∧
      0 < MvPolynomial.eval (fun _ : Fin (k - 1) ↦ (1 : ℤ)) P ∧
      ∀ {R : Type*} [CommRing R] {f : R⟦X⟧}, f ∈ zeroConstSeries R →
        chainLeadTerm f n α j =
          MvPolynomial.eval (fun d : Fin (k - 1) ↦ coeff (d.1 + 1) f)
            (MvPolynomial.map (Int.castRingHom R) P) := by
  have hj' : IsStrictDecrChain k α j := (mem_decreasingChains_iff α k (by omega) j).mp hj
  have hlast_ge : 2 ≤ j ⟨α - 1, by omega⟩ := hj'.two_le ⟨α - 1, by omega⟩
  have hlast_le : j ⟨α - 1, by omega⟩ ≤ k - (α - 1) := hj'.upper_bound ⟨α - 1, by omega⟩
  have hlast_lt : j ⟨α - 1, by omega⟩ - 1 < k - α + 1 := by omega
  refine ⟨MvPolynomial.rename (Fin.castLE (by omega : k - α + 1 ≤ k - 1))
    (chainLeadTermMvPoly n α k j), ?_, ?_, fun hf ↦ ?_⟩
  · rw [MvPolynomial.eval_rename, chainLeadTermMvPoly_def]
    split_ifs with hpos
    · simp only [map_mul, map_pow, Function.comp_apply, MvPolynomial.eval_X, mul_zero, zero_mul]
    · omega
  · rw [MvPolynomial.eval_rename, chainLeadTermMvPoly_def]
    split_ifs with hpos
    · simp only [map_mul, map_pow, map_prod, Function.comp_apply, MvPolynomial.eval_X, one_pow,
        one_mul]
      refine Finset.prod_pos fun m _ ↦ ?_
      have hgap : j ⟨m.1, by omega⟩ - j ⟨m.1 + 1, by omega⟩ ≤ k - α := by
        simpa using decreasingChain_gap_le hj' (by omega : 1 ≤ m.1 + 1) (by omega : m.1 + 1 < α)
      have hgap1 : j ⟨m.1, by omega⟩ - j ⟨m.1 + 1, by omega⟩ + 1 ≤ k - α + 1 := by omega
      split_ifs with hgap'
      · rw [MvPolynomial.eval_rename]
        have hge1 : 1 ≤ j ⟨m.1 + 1, by omega⟩ :=
          le_trans (by omega) (hj'.two_le ⟨m.1 + 1, by omega⟩)
        have hle : j ⟨m.1 + 1, by omega⟩ ≤ j ⟨m.1, by omega⟩ :=
          Nat.le_of_lt (hj'.strictAnti (by simp [Fin.lt_def]))
        exact eval_ones_multinomialMvPoly_pos hge1 hle
      · exact absurd hgap1 hgap'
    · omega
  · rw [chainLeadTerm_eq_eval_mvPoly hf hα hαk hj, MvPolynomial.map_rename,
      MvPolynomial.eval_rename]
    rfl

/-- Counterexamples to the literal wording of Proposition 8.3.1 (`main.tex:789-791`):
1. At $k = 3$, $n = 2$: $\sum_{j \in C_{2,3}} B_{2,3}(j) = 2 a_1 a_2^2$ has coefficient $2 \neq 1$
   (on $f = X + X^2 \in \mathbb{X}(\mathbb{Q})$ with $a_1 = 1 \neq 0$, it evaluates to $2 \neq 1$).
2. At $k = 4$, $n = 3$: $\sum_{\alpha = 2}^3 \sum_{j \in C_{\alpha,4}} B_{\alpha,4}(j)$ has $4$
   distinct monomials in $\mathbb{Z}[a_1, a_2, a_3]$ rather than $2^{4-2} - 1 = 3$. -/
theorem prop831_counterexample :
    (∀ {R : Type*} [CommRing R] {f : R⟦X⟧}, f ∈ zeroConstSeries R →
      ∑ j ∈ decreasingChains 2 3, chainLeadTerm f 2 2 j =
        2 * coeff 1 f * (coeff 2 f) ^ 2) ∧
    (let f : ℚ⟦X⟧ := X + X ^ 2;
      f ∈ zeroConstSeries ℚ ∧ coeff 1 f = 1 ∧
        ∑ j ∈ decreasingChains 2 3, chainLeadTerm f 2 2 j = (2 : ℚ) ∧
        ∑ j ∈ decreasingChains 2 3, chainLeadTerm f 2 2 j ≠ (1 : ℚ)) ∧
    (∀ {R : Type*} [CommRing R] {f : R⟦X⟧}, f ∈ zeroConstSeries R →
      ∑ α ∈ Finset.Ico 2 4, ∑ j ∈ decreasingChains α 4, chainLeadTerm f 3 α j =
        6 * (coeff 1 f) ^ 3 * (coeff 2 f) ^ 3 + coeff 1 f * (coeff 2 f) ^ 3 +
          3 * (coeff 1 f) ^ 3 * coeff 2 f * coeff 3 f +
          2 * (coeff 1 f) ^ 2 * coeff 2 f * coeff 3 f) ∧
    ((6 * (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ 3 * (MvPolynomial.X 1) ^ 3 +
      MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 3 +
      3 * (MvPolynomial.X 0) ^ 3 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      2 * (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 2).support.card = 4 ∧
      (4 : ℕ) ≠ 2 ^ (4 - 2) - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ f hf
    rw [sum_decreasingChains_two, sum_Ico_two_three, chainLeadTerm_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [coeff_three_pow_two hf]
    simp only [Nat.sub_self, pow_zero, one_mul]
    ring
  · intro f
    have hf : f ∈ zeroConstSeries ℚ := by simp [f]
    have ha1 : coeff 1 f = 1 := by simp [f, coeff_X]
    have ha2 : coeff 2 f = 1 := by simp [f, coeff_X]
    have hval : ∑ j ∈ decreasingChains 2 3, chainLeadTerm f 2 2 j = (2 : ℚ) := by
      rw [sum_decreasingChains_two, sum_Ico_two_three, chainLeadTerm_two]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [coeff_three_pow_two hf, ha1, ha2]
      norm_num
    refine ⟨hf, ha1, hval, ?_⟩
    rw [hval]
    norm_num
  · intro R _ f hf
    rw [sum_Ico_two_four, sum_decreasingChains_two, sum_Ico_two_four, sum_decreasingChains_three,
      sum_Ico_two_four, Finset.Ico_self, Finset.sum_empty, zero_add, sum_Ico_two_three,
      chainLeadTerm_two, chainLeadTerm_two, chainLeadTerm_three]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_fin_one]
    change (coeff 1 f) ^ (3 - 2) * coeff 2 f * coeff 4 (f ^ 2) +
        (coeff 1 f) ^ (3 - 2) * coeff 3 f * coeff 4 (f ^ 3) +
        (coeff 1 f) ^ (3 - 3) * coeff 2 f * coeff 3 (f ^ 2) * coeff 4 (f ^ 3) = _
    rw [coeff_four_pow_two hf, coeff_four_pow_three hf, coeff_three_pow_two hf]
    simp only [Nat.reduceSub, pow_zero, pow_one, one_mul]
    ring
  · refine ⟨?_, by decide⟩
    let d₁ : Fin 3 →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 1 3
    let d₂ : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 3
    let d₃ : Fin 3 →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 1 1 + Finsupp.single 2 1
    let d₄ : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1
    let P : MvPolynomial (Fin 3) ℤ :=
      MvPolynomial.monomial d₁ 6 + MvPolynomial.monomial d₂ 1 +
        MvPolynomial.monomial d₃ 3 + MvPolynomial.monomial d₄ 2
    have hpoly :
        (6 * (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ 3 * (MvPolynomial.X 1) ^ 3 +
          MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 3 +
          3 * (MvPolynomial.X 0) ^ 3 * MvPolynomial.X 1 * MvPolynomial.X 2 +
          2 * (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 2) = P := by
      have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) =
          MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
      have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℤ) =
          MvPolynomial.monomial (Finsupp.single 1 1) 1 := rfl
      have hX2 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) =
          MvPolynomial.monomial (Finsupp.single 2 1) 1 := rfl
      rw [show (6 : MvPolynomial (Fin 3) ℤ) = MvPolynomial.C 6 from rfl,
        show (3 : MvPolynomial (Fin 3) ℤ) = MvPolynomial.C 3 from rfl,
        show (2 : MvPolynomial (Fin 3) ℤ) = MvPolynomial.C 2 from rfl,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, hX0, hX1, hX2]
      simp only [MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      rfl
    have h12 : d₁ ≠ d₂ := fun h ↦ by have := congrArg (· 0) h; simp [d₁, d₂] at this
    have h13 : d₁ ≠ d₃ := fun h ↦ by have := congrArg (· 2) h; simp [d₁, d₃] at this
    have h14 : d₁ ≠ d₄ := fun h ↦ by have := congrArg (· 2) h; simp [d₁, d₄] at this
    have h23 : d₂ ≠ d₃ := fun h ↦ by have := congrArg (· 2) h; simp [d₂, d₃] at this
    have h24 : d₂ ≠ d₄ := fun h ↦ by have := congrArg (· 2) h; simp [d₂, d₄] at this
    have h34 : d₃ ≠ d₄ := fun h ↦ by have := congrArg (· 0) h; simp [d₃, d₄] at this
    have hsup : P.support = {d₁, d₂, d₃, d₄} := by
      refine Finset.Subset.antisymm ?_ fun d hd ↦ ?_
      · exact Finset.Subset.trans MvPolynomial.support_add (Finset.union_subset
          (Finset.Subset.trans MvPolynomial.support_add (Finset.union_subset
            (Finset.Subset.trans MvPolynomial.support_add (Finset.union_subset
              (Finset.Subset.trans MvPolynomial.support_monomial_subset (by simp))
              (Finset.Subset.trans MvPolynomial.support_monomial_subset (by simp))))
            (Finset.Subset.trans MvPolynomial.support_monomial_subset (by simp))))
          (Finset.Subset.trans MvPolynomial.support_monomial_subset (by simp)))
      · simp only [P, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial,
          AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl <;>
          simp [h12, h13, h14, h23, h24, h34, h12.symm, h13.symm, h14.symm,
            h23.symm, h24.symm, h34.symm]
    rw [hpoly, hsup, Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]

end ApplicationsAndProp831

section SchroderTheorem91And92

/-- Theorem 9.1.1 (``, `main.tex:833-843`, General Schr\"oder's Theorem):
for $f \in \mathbb{X}(R)$ with $a_1 = 1$ and every $n \in \mathbb{N}$:
- if $k = 1$, $f_1^{(n)} = 1$;
- if $k = 2$, $f_2^{(n)} = a_2 \binom{n}{1}$;
- if $k \ge 3$,
  $f_k^{(n)} = a_k \binom{n}{1} +
    \sum_{\alpha = 2}^{k - 1} \binom{n}{\alpha}
      \sum_{j \in C_{\alpha, k}} a_k^{[j_1]} a_{j_1}^{[j_2]} \cdots a_{j_{\alpha - 1}}^{[1]}$. -/
theorem schroder_general_theorem {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (ha₁ : coeff 1 f = 1) :
    (∀ n : ℕ, coeff 1 (compIter f n) = 1) ∧
    (∀ n : ℕ, coeff 2 (compIter f n) = coeff 2 f * (n.choose 1 : R)) ∧
    (∀ k n : ℕ, 3 ≤ k →
      coeff k (compIter f n) =
        coeff k f * (n.choose 1 : R) +
          ∑ α ∈ Finset.Ico 2 k,
            (n.choose α : R) * ∑ j ∈ decreasingChains α k, schroderChainProd f α j) := by
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun k n hk ↦ ?_⟩
  · rw [(compIter_coeff_eq_multinomial hf).1 n, ha₁, one_pow]
  · rw [(compIter_coeff_eq_multinomial hf).2.1 n, ha₁, one_pow, mul_one]
    simp [Nat.choose_one_right]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [compIter_zero, coeff_X, ite_eq_right_iff.mpr (by omega)]
      simp only [Nat.choose_one_right, Nat.cast_zero, mul_zero, zero_add]
      exact (Finset.sum_eq_zero fun α hα ↦ by
        rw [Nat.choose_eq_zero_of_lt (by have := (Finset.mem_Ico.mp hα).1; omega),
          Nat.cast_zero, zero_mul]).symm
    · rw [(compIter_coeff_eq_multinomial hf).2.2 k n hk hn, ha₁, one_pow, mul_one]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      congr 1
      · rw [Nat.choose_one_right]
      · refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [compMultinomialTerm_def]
        have hterm : ∀ j ∈ decreasingChains α k,
            chainLeadTerm f n α j *
              nestedRangeSum
                (fun i : Fin α → ℕ ↦ ∏ m : Fin α, (coeff 1 f) ^ ((j m - 1) * i m)) n =
              (n.choose α : R) * schroderChainProd f α j := fun j _ ↦ by
          rw [chainLeadTerm_eq_pow_mul_schroderChainProd, ha₁, one_pow, one_mul,
            show (fun i : Fin α → ℕ ↦ ∏ m : Fin α, (1 : R) ^ ((j m - 1) * i m)) =
              fun _ ↦ (1 : R) from funext fun _ ↦ by simp, nestedRangeSum_const_one, mul_comm]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

private lemma sum_schroderChainProd_two_five {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (ha₁ : coeff 1 f = 1) :
    ∑ j ∈ decreasingChains 2 5, schroderChainProd f 2 j =
      5 * (coeff 2 f) ^ 2 * coeff 3 f + 6 * coeff 2 f * coeff 4 f + 3 * (coeff 3 f) ^ 2 := by
  rw [sum_decreasingChains_two, sum_Ico_two_five, schroderChainProd_two, schroderChainProd_two,
    schroderChainProd_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [coeff_five_pow_two hf, coeff_five_pow_three hf, coeff_five_pow_four hf, ha₁]
  ring

/-- Section 9.2 (`main.tex:897-927`): explicit specialization of Theorem 9.1.1 at $k = 5$
when $a_1 = 1$, recovering the Theorem 6.1.1 formula (`schroder_small_degrees`). -/
theorem sec92_schroder_five {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (ha₁ : coeff 1 f = 1) (n : ℕ) :
    coeff 5 (compIter f n) =
      coeff 5 f * (n.choose 1 : R) +
      (n.choose 2 : R) *
        (5 * (coeff 2 f) ^ 2 * coeff 3 f + 6 * coeff 2 f * coeff 4 f + 3 * (coeff 3 f) ^ 2) +
      (n.choose 3 : R) * (10 * (coeff 2 f) ^ 4 + 26 * (coeff 2 f) ^ 2 * coeff 3 f) +
      24 * (n.choose 4 : R) * (coeff 2 f) ^ 4 := by
  rw [(schroder_general_theorem hf ha₁).2.2 5 n (by omega), sum_Ico_two_five,
    sum_schroderChainProd_two_five hf ha₁]
  have h3 : ∑ j ∈ decreasingChains 3 5, schroderChainProd f 3 j =
      10 * (coeff 2 f) ^ 4 + 26 * (coeff 2 f) ^ 2 * coeff 3 f := by
    rw [sum_decreasingChains_three, sum_Ico_two_five, Finset.Ico_self, Finset.sum_empty,
      zero_add, sum_Ico_two_three, sum_Ico_two_four, schroderChainProd_three,
      schroderChainProd_three, schroderChainProd_three]
    change coeff 2 f * coeff 3 (f ^ 2) * coeff 5 (f ^ 3) +
      (coeff 2 f * coeff 4 (f ^ 2) * coeff 5 (f ^ 4) +
        coeff 3 f * coeff 4 (f ^ 3) * coeff 5 (f ^ 4)) = _
    rw [coeff_three_pow_two hf, coeff_four_pow_two hf, coeff_four_pow_three hf,
      coeff_five_pow_three hf, coeff_five_pow_four hf, ha₁]
    ring
  have h4 : ∑ j ∈ decreasingChains 4 5, schroderChainProd f 4 j = 24 * (coeff 2 f) ^ 4 := by
    rw [sum_decreasingChains_four, sum_Ico_two_five, Finset.Ico_self, Finset.sum_empty,
      zero_add, sum_Ico_two_three, Finset.Ico_self, Finset.sum_empty, zero_add, sum_Ico_two_four,
      Finset.Ico_self, Finset.sum_empty, zero_add, sum_Ico_two_three, schroderChainProd_four]
    change coeff 2 f * coeff 3 (f ^ 2) * coeff 4 (f ^ 3) * coeff 5 (f ^ 4) = _
    rw [coeff_three_pow_two hf, coeff_four_pow_three hf, coeff_five_pow_four hf, ha₁]
    ring
  rw [h3, h4]
  ring

/-- Counterexamples to the three typographical errors in Section 9.2 displays (`main.tex:902,
916, 917, 927`) on $f = X + 2 X^2 + 3 X^3 \in \mathbb{X}(\mathbb{Q})$ at $n = 4$. -/
theorem sec92_display_typo_counterexamples :
    let f : ℚ⟦X⟧ := X + C 2 * X ^ 2 + C 3 * X ^ 3
    (f ∈ zeroConstSeries ℚ ∧ coeff 1 f = 1) ∧
    (∑ j ∈ decreasingChains 2 5, schroderChainProd f 2 j = (87 : ℚ) ∧
      (5 * (coeff 2 f) ^ 2 + 6 * coeff 2 f * coeff 4 f + 3 * (coeff 3 f) ^ 2 : ℚ) = 47 ∧
      coeff 5 (compIter f 4) ≠
        coeff 5 f * ((4 : ℕ).choose 1 : ℚ) +
          ((4 : ℕ).choose 2 : ℚ) *
            (5 * (coeff 2 f) ^ 2 + 6 * coeff 2 f * coeff 4 f + 3 * (coeff 3 f) ^ 2) +
          ((4 : ℕ).choose 3 : ℚ) * (10 * (coeff 2 f) ^ 4 + 26 * (coeff 2 f) ^ 2 * coeff 3 f) +
          ((4 : ℕ).choose 4 : ℚ) * (24 * (coeff 2 f) ^ 4)) ∧
    (coeff 5 (f ^ 4) * coeff 4 (f ^ 3) * coeff 3 (f ^ 2) * coeff 2 (f ^ 2) = (192 : ℚ) ∧
      coeff 5 (f ^ 4) * coeff 4 (f ^ 3) * coeff 3 (f ^ 2) * coeff 2 (f ^ 1) = 384) ∧
    (coeff 5 (f ^ 4) * coeff 4 (f ^ 3) * coeff 3 (f ^ 1) * coeff 2 (f ^ 1) = (288 : ℚ) ∧
      coeff 5 (f ^ 4) * coeff 4 (f ^ 3) * coeff 3 (f ^ 2) * coeff 2 (f ^ 1) = 384) := by
  intro f
  have hf : f ∈ zeroConstSeries ℚ := by simp [f]
  have ha₁ : coeff 1 f = 1 := by simp [f, coeff_X]
  have ha₂ : coeff 2 f = 2 := by simp [f, coeff_X]
  have ha₃ : coeff 3 f = 3 := by simp [f, coeff_X]
  have ha₄ : coeff 4 f = 0 := by simp [f, coeff_X]
  have ha₅ : coeff 5 f = 0 := by simp [f, coeff_X]
  refine ⟨⟨hf, ha₁⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [sum_schroderChainProd_two_five hf ha₁, ha₂, ha₃, ha₄]; norm_num
  · rw [ha₂, ha₃, ha₄]; norm_num
  · rw [sec92_schroder_five hf ha₁ 4, ha₂, ha₃, ha₄, ha₅]
    have hc : (4 : ℕ).choose 1 = 4 ∧ (4 : ℕ).choose 2 = 6 ∧
        (4 : ℕ).choose 3 = 4 ∧ (4 : ℕ).choose 4 = 1 := by decide
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; norm_num
  · rw [coeff_five_pow_four hf, coeff_four_pow_three hf, coeff_three_pow_two hf,
      coeff_pow_self hf 2, ha₁, ha₂]; norm_num
  · rw [coeff_five_pow_four hf, coeff_four_pow_three hf, coeff_three_pow_two hf,
      coeff_pow_one_eq, ha₁, ha₂]; norm_num
  · rw [coeff_five_pow_four hf, coeff_four_pow_three hf, coeff_pow_one_eq, coeff_pow_one_eq,
      ha₁, ha₂, ha₃]; norm_num
  · rw [coeff_five_pow_four hf, coeff_four_pow_three hf, coeff_three_pow_two hf,
      coeff_pow_one_eq, ha₁, ha₂]; norm_num

/-- Joint non-vacuity witness on non-degenerate formal power series over $\mathbb{Q}$:
for $f = 2 X + 3 X^2 + 5 X^3 + 7 X^4 + 11 X^5$ ($a_1 \neq 0, 1$), direct `compIter_succ` +
`coeff_subst_zeroConst` computation agrees with Theorem 7.1.1 and Theorem 5.0.1 at $n = 3$
($[X^4]f^{(3)} = 9934$, $[X^5]f^{(3)} = 105900$); for $f' = X + 2 X^2 + 3 X^3 + 5 X^4 + 7 X^5$
($a_1 = 1$), direct computation agrees with Theorem 9.1.1 and Theorem 6.1.1 at $n = 4, k = 5$
($[X^5]f'^{(4)} = 3182$). -/
theorem nonvacuity_multinomial_witness :
    let f : ℚ⟦X⟧ := C 2 * X + C 3 * X ^ 2 + C 5 * X ^ 3 + C 7 * X ^ 4 + C 11 * X ^ 5
    let f' : ℚ⟦X⟧ := X + C 2 * X ^ 2 + C 3 * X ^ 3 + C 5 * X ^ 4 + C 7 * X ^ 5
    f ∈ zeroConstSeries ℚ ∧ coeff 1 f ≠ 0 ∧ coeff 1 f ≠ 1 ∧
      coeff 4 (compIter f 3) = 9934 ∧
      coeff 4 f * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range 3, (coeff 1 f) ^ (3 * i) +
          ∑ α ∈ Finset.Ico 2 4, compMultinomialTerm f 3 α 4 = 9934 ∧
      coeff 5 (compIter f 3) = 105900 ∧
      coeff 5 f * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range 3, (coeff 1 f) ^ (4 * i) +
          ∑ α ∈ Finset.Ico 2 5, compMultinomialTerm f 3 α 5 = 105900 ∧
      f' ∈ zeroConstSeries ℚ ∧ coeff 1 f' = 1 ∧
      coeff 5 (compIter f' 4) = 3182 ∧
      coeff 5 f' * ((4 : ℕ).choose 1 : ℚ) +
          ∑ α ∈ Finset.Ico 2 5,
            ((4 : ℕ).choose α : ℚ) * ∑ j ∈ decreasingChains α 5, schroderChainProd f' α j =
        3182 := by
  intro f f'
  have hf : f ∈ zeroConstSeries ℚ := by simp [f]
  have hf' : f' ∈ zeroConstSeries ℚ := by simp [f']
  have hCX : ∀ (c : ℚ) (n : ℕ), coeff n (C c * X) = if n = 1 then c else 0 := fun c n ↦ by
    rw [coeff_C_mul, coeff_X]; split_ifs <;> simp
  have ha : coeff 1 f = 2 ∧ coeff 2 f = 3 ∧ coeff 3 f = 5 ∧ coeff 4 f = 7 ∧ coeff 5 f = 11 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · simp only [f, map_add, hCX, coeff_C_mul_X_pow]; norm_num
  have hb : coeff 1 f' = 1 ∧ coeff 2 f' = 2 ∧ coeff 3 f' = 3 ∧ coeff 4 f' = 5 ∧ coeff 5 f' = 7 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · simp only [f', map_add, coeff_X, coeff_C_mul_X_pow]; norm_num
  -- Independent direct step-by-step calculation of `coeff 4 (compIter f 3)` from `compIter_succ`
  have hf_pows : coeff 2 (f ^ 2) = 4 ∧ coeff 3 (f ^ 2) = 12 ∧ coeff 4 (f ^ 2) = 29 ∧
      coeff 3 (f ^ 3) = 8 ∧ coeff 4 (f ^ 3) = 36 ∧ coeff 4 (f ^ 4) = 16 := by
    rw [coeff_pow_self hf 2, coeff_three_pow_two hf, coeff_four_pow_two hf,
      coeff_pow_self hf 3, coeff_four_pow_three hf, coeff_pow_self hf 4,
      ha.1, ha.2.1, ha.2.2.1]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hf_it2 : coeff 1 (compIter f 2) = 4 ∧ coeff 2 (compIter f 2) = 18 ∧
      coeff 3 (compIter f 2) = 86 ∧ coeff 4 (compIter f 2) = 393 := by
    have h1m := compIter_mem_zeroConstSeries hf 1
    have hc1 := coeff_subst_zeroConst h1m hf 1
    have hc2 := coeff_subst_zeroConst h1m hf 2
    have hc3 := coeff_subst_zeroConst h1m hf 3
    have hc4 := coeff_subst_zeroConst h1m hf 4
    rw [← compIter_succ, compIter_one f hf] at hc1 hc2 hc3 hc4
    rw [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton] at hc1
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at hc2
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at hc3
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hc4
    simp only [coeff_pow_one_eq, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, hf_pows.1, hf_pows.2.1,
      hf_pows.2.2.1, hf_pows.2.2.2.1, hf_pows.2.2.2.2.1, hf_pows.2.2.2.2.2] at hc1 hc2 hc3 hc4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h4_direct : coeff 4 (compIter f 3) = 9934 := by
    rw [compIter_succ, coeff_subst_zeroConst (compIter_mem_zeroConstSeries hf 2) hf 4,
      show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), coeff_pow_one_eq,
      hf_it2.1, hf_it2.2.1, hf_it2.2.2.1, hf_it2.2.2.2,
      ha.2.2.2.1, hf_pows.2.2.1, hf_pows.2.2.2.2.1, hf_pows.2.2.2.2.2]
    norm_num
  have h5_direct : coeff 5 (compIter f 3) = 105900 := by
    rw [(thm_5_0_1 hf 3).2.2.2.2, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2]
    norm_num [Finset.sum_range_succ]
  -- Independent direct step-by-step calculation of `coeff 5 (compIter f' 4)` from `compIter_succ`
  have hfp_pows : coeff 2 (f' ^ 2) = 1 ∧ coeff 3 (f' ^ 2) = 4 ∧ coeff 4 (f' ^ 2) = 10 ∧
      coeff 5 (f' ^ 2) = 22 ∧ coeff 3 (f' ^ 3) = 1 ∧ coeff 4 (f' ^ 3) = 6 ∧
      coeff 5 (f' ^ 3) = 21 ∧ coeff 4 (f' ^ 4) = 1 ∧ coeff 5 (f' ^ 4) = 8 ∧
      coeff 5 (f' ^ 5) = 1 := by
    rw [coeff_pow_self hf' 2, coeff_three_pow_two hf', coeff_four_pow_two hf',
      coeff_five_pow_two hf', coeff_pow_self hf' 3, coeff_four_pow_three hf',
      coeff_five_pow_three hf', coeff_pow_self hf' 4, coeff_five_pow_four hf',
      coeff_pow_self hf' 5, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hI5 : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  have hfp_it2 : coeff 1 (compIter f' 2) = 1 ∧ coeff 2 (compIter f' 2) = 4 ∧
      coeff 3 (compIter f' 2) = 14 ∧ coeff 4 (compIter f' 2) = 48 ∧
      coeff 5 (compIter f' 2) = 161 := by
    have h1m := compIter_mem_zeroConstSeries hf' 1
    have hc1 := coeff_subst_zeroConst h1m hf' 1
    have hc2 := coeff_subst_zeroConst h1m hf' 2
    have hc3 := coeff_subst_zeroConst h1m hf' 3
    have hc4 := coeff_subst_zeroConst h1m hf' 4
    have hc5 := coeff_subst_zeroConst h1m hf' 5
    rw [← compIter_succ, compIter_one f' hf'] at hc1 hc2 hc3 hc4 hc5
    rw [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton] at hc1
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at hc2
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at hc3
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hc4
    rw [hI5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hc5
    simp only [coeff_pow_one_eq, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2,
      hfp_pows.1, hfp_pows.2.1, hfp_pows.2.2.1, hfp_pows.2.2.2.1,
      hfp_pows.2.2.2.2.1, hfp_pows.2.2.2.2.2.1, hfp_pows.2.2.2.2.2.2.1,
      hfp_pows.2.2.2.2.2.2.2.1, hfp_pows.2.2.2.2.2.2.2.2.1,
      hfp_pows.2.2.2.2.2.2.2.2.2] at hc1 hc2 hc3 hc4 hc5
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hfp_it3 : coeff 1 (compIter f' 3) = 1 ∧ coeff 2 (compIter f' 3) = 6 ∧
      coeff 3 (compIter f' 3) = 33 ∧ coeff 4 (compIter f' 3) = 177 ∧
      coeff 5 (compIter f' 3) = 934 := by
    have h2m := compIter_mem_zeroConstSeries hf' 2
    have hc1 := coeff_subst_zeroConst h2m hf' 1
    have hc2 := coeff_subst_zeroConst h2m hf' 2
    have hc3 := coeff_subst_zeroConst h2m hf' 3
    have hc4 := coeff_subst_zeroConst h2m hf' 4
    have hc5 := coeff_subst_zeroConst h2m hf' 5
    rw [← compIter_succ] at hc1 hc2 hc3 hc4 hc5
    rw [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton] at hc1
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at hc2
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at hc3
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hc4
    rw [hI5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hc5
    simp only [coeff_pow_one_eq, hfp_it2.1, hfp_it2.2.1, hfp_it2.2.2.1, hfp_it2.2.2.2.1,
      hfp_it2.2.2.2.2, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2,
      hfp_pows.1, hfp_pows.2.1, hfp_pows.2.2.1, hfp_pows.2.2.2.1,
      hfp_pows.2.2.2.2.1, hfp_pows.2.2.2.2.2.1, hfp_pows.2.2.2.2.2.2.1,
      hfp_pows.2.2.2.2.2.2.2.1, hfp_pows.2.2.2.2.2.2.2.2.1,
      hfp_pows.2.2.2.2.2.2.2.2.2] at hc1 hc2 hc3 hc4 hc5
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have h5_fp_direct : coeff 5 (compIter f' 4) = 3182 := by
    rw [compIter_succ, coeff_subst_zeroConst (compIter_mem_zeroConstSeries hf' 3) hf' 5,
      hI5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), coeff_pow_one_eq,
      hfp_it3.1, hfp_it3.2.1, hfp_it3.2.2.1, hfp_it3.2.2.2.1, hfp_it3.2.2.2.2,
      hb.2.2.2.2, hfp_pows.2.2.2.1, hfp_pows.2.2.2.2.2.2.1,
      hfp_pows.2.2.2.2.2.2.2.2.1, hfp_pows.2.2.2.2.2.2.2.2.2]
    norm_num
  have h4_thm : coeff 4 f * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range 3, (coeff 1 f) ^ (3 * i) +
      ∑ α ∈ Finset.Ico 2 4, compMultinomialTerm f 3 α 4 = 9934 := by
    rw [sum_Ico_two_four, sec81_compMultinomial_two_four hf 3,
      sec81_compMultinomial_three_four hf 3, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1]
    norm_num [Finset.sum_range_succ]
  have h5_thm : coeff 5 f * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range 3, (coeff 1 f) ^ (4 * i) +
      ∑ α ∈ Finset.Ico 2 5, compMultinomialTerm f 3 α 5 = 105900 := by
    rw [sum_Ico_two_five, sec82_compMultinomial_two_five f 3, sec82_compMultinomial_three_five f 3,
      sec82_compMultinomial_four_five f 3, coeff_five_pow_two hf, coeff_five_pow_three hf,
      coeff_five_pow_four hf, coeff_three_pow_two hf, coeff_four_pow_two hf,
      coeff_four_pow_three hf, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2]
    norm_num [Finset.sum_range_succ]
  have h5_sch : coeff 5 f' * ((4 : ℕ).choose 1 : ℚ) +
      ∑ α ∈ Finset.Ico 2 5,
        ((4 : ℕ).choose α : ℚ) * ∑ j ∈ decreasingChains α 5, schroderChainProd f' α j = 3182 := by
    rw [← (schroder_general_theorem hf' hb.1).2.2 5 4 (by omega), sec92_schroder_five hf' hb.1 4,
      hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2]
    have hc : (4 : ℕ).choose 1 = 4 ∧ (4 : ℕ).choose 2 = 6 ∧
        (4 : ℕ).choose 3 = 4 ∧ (4 : ℕ).choose 4 = 1 := by decide
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; norm_num
  refine ⟨hf, by rw [ha.1]; norm_num, by rw [ha.1]; norm_num,
    h4_direct, h4_thm, h5_direct, h5_thm, hf', hb.1, h5_fp_direct, h5_sch⟩

end SchroderTheorem91And92

end Papers.arxiv_2103_02427
