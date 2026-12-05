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
public import Papers.arxiv_2103_02427.RecursiveLemma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Small-Degree Compositional Iterates and Specialization to Schr\"oder's Theorem

This module formalizes Sections 4, 5, and 6.1 of `arXiv:2103.02427v1`, computing explicit closed
forms for the coefficients $f_k^{(n)} = [X^k](f^{(n)})$ for $1 \le k \le 5$ via the Main
Recursive Lemma (`RecursiveLemma.lean`) and proving their specialization to Schr\"oder's theorem
when $a_1 = 1$ via the combinatorial lemma (`SimplexCombinatorics.lean`).

## Main declarations

* `Papers.arxiv_2103_02427.coeff_two_compIter`,
  `Papers.arxiv_2103_02427.coeff_three_compIter`,
  `Papers.arxiv_2103_02427.cor411_coeff_one_two_three`:
  Corollary 4.1.1 (``), explicit formulas for $f_1^{(n)}, f_2^{(n)}, f_3^{(n)}$.
* `Papers.arxiv_2103_02427.coeff_four_compIter`,
  `Papers.arxiv_2103_02427.coeff_four_compIter_field`:
  Corollary 4.2.1 (``), explicit formula for $f_4^{(n)}$.
* `Papers.arxiv_2103_02427.coeff_five_compIter`,
  `Papers.arxiv_2103_02427.coeff_five_compIter_field`:
  Corollary 4.2.2 (``), explicit formula for $f_5^{(n)}$.
* `Papers.arxiv_2103_02427.thm_5_0_1`, `Papers.arxiv_2103_02427.thm_5_0_1_field`:
  Theorem 5.0.1 (``), bundled formulas for $f_k^{(n)}$ ($1 \le k \le 5$).
* `Papers.arxiv_2103_02427.cor612_coeff_one_eq_one_equiv`,
  `Papers.arxiv_2103_02427.cor612_thm501_iff_schroder`:
  Corollary 6.1.2, specialization and equivalence of Theorems 5.0.1 and 6.1.1 at $a_1 = 1$.
* `Papers.arxiv_2103_02427.schroder_small_degrees`:
  Theorem 6.1.1 (``), Schr\"oder's theorem for $1 \le k \le 5$.

## Source correspondence

* `main.tex` (`arXiv:2103.02427v1`):
  - Section 4.1, Corollary 4.1.1 (``, `main.tex:255-270`).
  - Section 4.2, Corollaries 4.2.1 (``, `main.tex:275-284`) and 4.2.2
    (``, `main.tex:296-314`).
  - Section 5, Theorem 5.0.1 (``, `main.tex:320-334`).
  - Section 6.1, Theorem 6.1.1 (``, `main.tex:455-472`) and Corollary 6.1.2
    (`main.tex:474-534`).

## Formalization Notes

None in Sections 4, 5, and 6.1 beyond the notational convention that the informal $a_1^{n-2}$
factors in Corollaries 4.2.1 and 4.2.2 represent `a_1 ^ ((n : ℤ) - 2)` over a field when
$a_1 \neq 0$ and $n \ge 1$ (equivalently `a_1 ^ (n - 2)` over any commutative ring since the
accompanying inner sums vanish for $n \le 1$).
-/

public section

namespace Papers.arxiv_2103_02427

open PowerSeries
open scoped BigOperators Nat

section Helpers

private lemma sum_range_trunc {R : Type*} [AddCommMonoid R] {p q : ℕ} (hpq : p ≤ q)
    {g : ℕ → R} (hg : ∀ i, p ≤ i → i < q → g i = 0) :
    ∑ i ∈ Finset.range q, g i = ∑ i ∈ Finset.range p, g i := by
  symm
  refine Finset.sum_subset (Finset.range_mono hpq) fun i hiq hip ↦ ?_
  exact hg i (by simpa using hip) (Finset.mem_range.mp hiq)

private lemma pow_shift_sub_one {R : Type*} [CommSemiring R] (a : R) {k n i : ℕ}
    (hk : 1 ≤ k) (hi : i < n - 1) :
    a ^ (k * i) * a ^ (n - i - 2) = a ^ (n - 2) * a ^ ((k - 1) * i) := by
  rw [← pow_add, ← pow_add]
  congr 1
  have hki : (k - 1) * i + i = k * i := by
    rw [Nat.sub_mul, one_mul]
    have hle : i ≤ k * i := Nat.le_mul_of_pos_left i hk
    omega
  omega

private lemma pow_shift_sub_one_mul_one {R : Type*} [CommSemiring R] (a : R) {k n i : ℕ}
    (hk : 1 ≤ k) (hi : i < n - 1) :
    a ^ (k * i) * a ^ (n - i - 2) * a = a ^ (n - 1) * a ^ ((k - 1) * i) := by
  calc
    a ^ (k * i) * a ^ (n - i - 2) * a = a ^ (n - 2) * a * a ^ ((k - 1) * i) := by
      rw [pow_shift_sub_one a hk hi]; ring
    _ = a ^ (n - 1) * a ^ ((k - 1) * i) := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]

private lemma pow_shift_sub_two_add {R : Type*} [CommSemiring R] (a : R) {k n i m : ℕ}
    (hk : 1 ≤ k) (hi : i < n - 2) :
    a ^ (k * i) * a ^ (n - i - 3) * a ^ (m + 1) = a ^ (n - 2) * a ^ m * a ^ ((k - 1) * i) := by
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  have hki : (k - 1) * i + i = k * i := by
    rw [Nat.sub_mul, one_mul]
    have hle : i ≤ k * i := Nat.le_mul_of_pos_left i hk
    omega
  omega

private lemma iterLeadFactor_coeff {R : Type*} [CommSemiring R] (a₁ ak : R) (k n : ℕ) :
    ak * iterLeadFactor a₁ k n =
      a₁ ^ (n - 1) * ak * ∑ i ∈ Finset.range n, a₁ ^ ((k - 1) * i) := by
  rw [iterLeadFactor_def]
  have hsum : ∑ i ∈ Finset.range n, a₁ ^ (i * (k - 1)) =
      ∑ i ∈ Finset.range n, a₁ ^ ((k - 1) * i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  rw [hsum]; ring

end Helpers

section SmallDegreeCorollaries

/-- Corollary 4.1.1(b) (``, `main.tex:265`): for $f \in \mathbb{X}(R)$ and all
$n \in \mathbb{N}$,
$$f_2^{(n)} = a_1^{n-1} a_2 \sum_{i=0}^{n-1} a_1^i.$$ -/
theorem coeff_two_compIter {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (n : ℕ) :
    coeff 2 (compIter f n) =
      (coeff 1 f) ^ (n - 1) * coeff 2 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [compIter_zero, coeff_X]
  · rw [coeff_compIter_eq_recursive hf le_rfl hn, iterPolyTerm_two, add_zero,
      iterLeadFactor_coeff]
    simp

/-- Corollary 4.1.1(c) (``, `main.tex:266`): for $f \in \mathbb{X}(R)$ and all
$n \in \mathbb{N}$,
$$f_3^{(n)} = a_1^{n-1} a_3 \sum_{i=0}^{n-1} a_1^{2i} + 2 a_1^{n-1} a_2^2 \sum_{i=0}^{n-2}
  a_1^{2i} \sum_{i_1=0}^{n-i-2} a_1^{i_1}.$$ -/
theorem coeff_three_compIter {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (n : ℕ) :
    coeff 3 (compIter f n) =
      (coeff 1 f) ^ (n - 1) * coeff 3 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (2 * i) +
        2 * (coeff 1 f) ^ (n - 1) * (coeff 2 f) ^ 2 *
          ∑ i ∈ Finset.range (n - 1),
            (coeff 1 f) ^ (2 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [compIter_zero, coeff_X]
  · rw [coeff_compIter_eq_recursive hf (by omega : 2 ≤ 3) hn, iterLeadFactor_coeff,
      iterPolyTerm_def]
    simp only [show (3 : ℕ) - 1 = 2 by rfl]
    congr 1
    rw [show Finset.Ico 2 3 = {2} by decide]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < n - 1 := Finset.mem_range.mp hi
    rw [Finset.sum_singleton, coeff_three_pow_two hf, coeff_two_compIter hf (n - i - 1)]
    have hpow := pow_shift_sub_one_mul_one (coeff 1 f) (by omega : 1 ≤ 3) hi'
    simp only [show (3 : ℕ) - 1 = 2 by rfl] at hpow
    rw [show n - i - 1 - 1 = n - i - 2 by omega]
    calc
      _ = 2 * ((coeff 1 f) ^ (3 * i) * (coeff 1 f) ^ (n - i - 2) * coeff 1 f) *
            (coeff 2 f) ^ 2 * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ := by ring
      _ = _ := by rw [hpow]; ring

/-- Corollary 4.1.1 (``, `main.tex:255-270`): closed forms of $f_1^{(n)}, f_2^{(n)},
f_3^{(n)}$ for $f \in \mathbb{X}(R)$ and $n \in \mathbb{N}$. -/
theorem cor411_coeff_one_two_three {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (n : ℕ) :
    coeff 1 (compIter f n) = (coeff 1 f) ^ n ∧
      coeff 2 (compIter f n) =
        (coeff 1 f) ^ (n - 1) * coeff 2 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ i ∧
      coeff 3 (compIter f n) =
        (coeff 1 f) ^ (n - 1) * coeff 3 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (2 * i) +
          2 * (coeff 1 f) ^ (n - 1) * (coeff 2 f) ^ 2 *
            ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (2 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ :=
  ⟨coeff_one_compIter hf n, coeff_two_compIter hf n, coeff_three_compIter hf n⟩

private lemma iterPolyTerm_four_j2 {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (n : ℕ) :
    ∑ i ∈ Finset.range (n - 1),
        (coeff 1 f) ^ (4 * i) * (coeff 2 (compIter f (n - i - 1)) * coeff 4 (f ^ 2)) =
      (coeff 1 f) ^ (n - 1) * coeff 2 f * coeff 3 f * (2 * ∑ i ∈ Finset.range (n - 1),
          (coeff 1 f) ^ (3 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁) +
        (coeff 2 f) ^ 3 * (coeff 1 f) ^ (n - 2) * ∑ i ∈ Finset.range (n - 1),
          (coeff 1 f) ^ (3 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < n - 1 := Finset.mem_range.mp hi
  rw [coeff_four_pow_two hf, coeff_two_compIter hf (n - i - 1)]
  have hp1 := pow_shift_sub_one_mul_one (coeff 1 f) (by omega : 1 ≤ 4) hi'
  have hp2 := pow_shift_sub_one (coeff 1 f) (by omega : 1 ≤ 4) hi'
  simp only [show (4 : ℕ) - 1 = 3 by rfl] at hp1 hp2
  rw [show n - i - 1 - 1 = n - i - 2 by omega]
  calc
    _ = 2 * ((coeff 1 f) ^ (4 * i) * (coeff 1 f) ^ (n - i - 2) * coeff 1 f) * coeff 2 f *
          coeff 3 f * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ +
          (coeff 2 f) ^ 3 * ((coeff 1 f) ^ (4 * i) * (coeff 1 f) ^ (n - i - 2)) *
            ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ := by ring
    _ = _ := by rw [hp1, hp2]; ring

private lemma iterPolyTerm_four_j3 {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (n : ℕ) :
    ∑ i ∈ Finset.range (n - 1),
        (coeff 1 f) ^ (4 * i) * (coeff 3 (compIter f (n - i - 1)) * coeff 4 (f ^ 3)) =
      (coeff 1 f) ^ (n - 1) * coeff 2 f * coeff 3 f * (3 * coeff 1 f * ∑ i ∈ Finset.range (n - 1),
          (coeff 1 f) ^ (3 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (2 * i₁)) +
        (coeff 2 f) ^ 3 * (coeff 1 f) ^ (n - 2) * (6 * (coeff 1 f) ^ 2 *
          ∑ i ∈ Finset.range (n - 2), (coeff 1 f) ^ (3 * i) * ∑ i₁ ∈ Finset.range (n - i - 2),
            (coeff 1 f) ^ (2 * i₁) * ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) := by
  have hcongr : ∀ i ∈ Finset.range (n - 1),
      (coeff 1 f) ^ (4 * i) * (coeff 3 (compIter f (n - i - 1)) * coeff 4 (f ^ 3)) =
        (coeff 1 f) ^ (n - 1) * coeff 2 f * coeff 3 f * (3 * coeff 1 f *
            ((coeff 1 f) ^ (3 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (2 * i₁))) +
          (coeff 2 f) ^ 3 * (coeff 1 f) ^ (n - 2) * (6 * (coeff 1 f) ^ 2 *
            ((coeff 1 f) ^ (3 * i) * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (2 * i₁) *
              ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂)) := by
    intro i hi
    have hi' : i < n - 1 := Finset.mem_range.mp hi
    rw [coeff_four_pow_three hf, coeff_three_compIter hf (n - i - 1)]
    have hp1 := pow_shift_sub_one_mul_one (coeff 1 f) (by omega : 1 ≤ 4) hi'
    have hp2 := pow_shift_sub_one (coeff 1 f) (by omega : 1 ≤ 4) hi'
    simp only [show (4 : ℕ) - 1 = 3 by rfl] at hp1 hp2
    rw [show n - i - 1 - 1 = n - i - 2 by omega]
    simp_rw [show ∀ i₁, n - i - 1 - i₁ - 1 = n - i - i₁ - 2 by intro; omega]
    calc
      _ = 3 * ((coeff 1 f) ^ (4 * i) * (coeff 1 f) ^ (n - i - 2) * coeff 1 f) * coeff 1 f *
            coeff 2 f * coeff 3 f *
              (∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (2 * i₁)) +
          6 * ((coeff 1 f) ^ (4 * i) * (coeff 1 f) ^ (n - i - 2)) * (coeff 1 f) ^ 2 *
            (coeff 2 f) ^ 3 * (∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (2 * i₁) *
              ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) := by ring
      _ = _ := by rw [hp1, hp2]; ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]
  conv_lhs =>
    arg 2
    rw [sum_range_trunc (by omega : n - 2 ≤ n - 1) fun i _ _ ↦ by
      simp [show n - i - 2 = 0 by omega]]
  simp only [← Finset.mul_sum]

/-- Corollary 4.2.1 (``, `main.tex:275-284`, commutative-ring form): for
$f \in \mathbb{X}(R)$ and all $n \in \mathbb{N}$, exact closed form of $f_4^{(n)}$. -/
theorem coeff_four_compIter {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (n : ℕ) :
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
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [compIter_zero, coeff_X]
  · rw [coeff_compIter_eq_recursive hf (by omega : 2 ≤ 4) hn, iterLeadFactor_coeff,
      iterPolyTerm_def]
    simp only [show (4 : ℕ) - 1 = 3 by rfl]
    have hpoly :
        ∑ i ∈ Finset.range (n - 1), (coeff 1 f) ^ (4 * i) *
            ∑ j ∈ Finset.Ico 2 4, coeff j (compIter f (n - i - 1)) * coeff 4 (f ^ j) =
          ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (4 * i) * (coeff 2 (compIter f (n - i - 1)) * coeff 4 (f ^ 2)) +
            ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (4 * i) * (coeff 3 (compIter f (n - i - 1)) * coeff 4 (f ^ 3)) := by
      rw [show Finset.Ico 2 4 = {2, 3} by decide, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_pair (by decide)]; ring
    rw [hpoly, iterPolyTerm_four_j2 hf n, iterPolyTerm_four_j3 hf n]
    ring

/-- Corollary 4.2.1 (``, `main.tex:275-284`, field `zpow` form): over a field $K$,
for $f \in \mathbb{X}(K)$ with $a_1 \neq 0$ and $n \ge 1$, exact closed form of $f_4^{(n)}$
with the factor $a_1^{n-2}$ as an integer power. -/
theorem coeff_four_compIter_field {K : Type*} [Field K] {f : K⟦X⟧}
    (hf : f ∈ zeroConstSeries K) (ha₁ : coeff 1 f ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    coeff 4 (compIter f n) =
      (coeff 1 f) ^ (n - 1) * coeff 4 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (3 * i) +
        (coeff 1 f) ^ (n - 1) * coeff 2 f * coeff 3 f *
          (3 * coeff 1 f * ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (3 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (2 * i₁) +
            2 * ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (3 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁) +
        (coeff 2 f) ^ 3 * (coeff 1 f) ^ ((n : ℤ) - 2) *
          (∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (3 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ +
            6 * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range (n - 2), (coeff 1 f) ^ (3 * i) *
              ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (2 * i₁) *
                ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) := by
  rw [coeff_four_compIter hf n]
  by_cases hn2 : 2 ≤ n
  · rw [show ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast]
  · obtain rfl : n = 1 := by omega
    apply mul_left_cancel₀ ha₁
    simp

private lemma iterPolyTerm_five_j2 {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (n : ℕ) :
    ∑ i ∈ Finset.range (n - 1),
        (coeff 1 f) ^ (5 * i) * (coeff 2 (compIter f (n - i - 1)) * coeff 5 (f ^ 2)) =
      (coeff 1 f) ^ (n - 1) * coeff 2 f * coeff 4 f * (2 * ∑ i ∈ Finset.range (n - 1),
          (coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁) +
        (coeff 1 f) ^ (n - 2) * coeff 3 f * (coeff 2 f) ^ 2 * (2 * ∑ i ∈ Finset.range (n - 1),
          (coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < n - 1 := Finset.mem_range.mp hi
  rw [coeff_five_pow_two hf, coeff_two_compIter hf (n - i - 1)]
  have hp1 := pow_shift_sub_one_mul_one (coeff 1 f) (by omega : 1 ≤ 5) hi'
  have hp2 := pow_shift_sub_one (coeff 1 f) (by omega : 1 ≤ 5) hi'
  simp only [show (5 : ℕ) - 1 = 4 by rfl] at hp1 hp2
  rw [show n - i - 1 - 1 = n - i - 2 by omega]
  calc
    _ = 2 * ((coeff 1 f) ^ (5 * i) * (coeff 1 f) ^ (n - i - 2) * coeff 1 f) * coeff 2 f *
          coeff 4 f * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ +
        2 * ((coeff 1 f) ^ (5 * i) * (coeff 1 f) ^ (n - i - 2)) * coeff 3 f *
          (coeff 2 f) ^ 2 * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ := by ring
    _ = _ := by rw [hp1, hp2]; ring

private lemma iterPolyTerm_five_j3 {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (n : ℕ) :
    ∑ i ∈ Finset.range (n - 1),
        (coeff 1 f) ^ (5 * i) * (coeff 3 (compIter f (n - i - 1)) * coeff 5 (f ^ 3)) =
      (coeff 1 f) ^ (n - 2) * coeff 3 f *
          (3 * (coeff 1 f) ^ 2 * coeff 3 f * ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (2 * i₁) +
            (coeff 2 f) ^ 2 * (6 * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range (n - 2),
                (coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 2),
                  (coeff 1 f) ^ (2 * i₁) * ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂ +
              3 * coeff 1 f * ∑ i ∈ Finset.range (n - 1),
                (coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (2 * i₁))) +
        (coeff 1 f) ^ (n - 2) * (coeff 2 f) ^ 4 * (6 * coeff 1 f * ∑ i ∈ Finset.range (n - 2),
          (coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (2 * i₁) *
            ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) := by
  have hcongr : ∀ i ∈ Finset.range (n - 1),
      (coeff 1 f) ^ (5 * i) * (coeff 3 (compIter f (n - i - 1)) * coeff 5 (f ^ 3)) =
        ((coeff 1 f) ^ (n - 2) * (3 * (coeff 1 f) ^ 2 * (coeff 3 f) ^ 2 +
            3 * coeff 1 f * coeff 3 f * (coeff 2 f) ^ 2) *
          ((coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (2 * i₁))) +
        ((coeff 1 f) ^ (n - 2) * (6 * (coeff 1 f) ^ 2 * coeff 3 f * (coeff 2 f) ^ 2 +
            6 * coeff 1 f * (coeff 2 f) ^ 4) *
          ((coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (2 * i₁) *
            ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂)) := by
    intro i hi
    have hi' : i < n - 1 := Finset.mem_range.mp hi
    rw [coeff_five_pow_three hf, coeff_three_compIter hf (n - i - 1)]
    have hp := pow_shift_sub_one (coeff 1 f) (by omega : 1 ≤ 5) hi'
    simp only [show (5 : ℕ) - 1 = 4 by rfl] at hp
    rw [show n - i - 1 - 1 = n - i - 2 by omega]
    simp_rw [show ∀ i₁, n - i - 1 - i₁ - 1 = n - i - i₁ - 2 by intro; omega]
    calc
      _ = ((coeff 1 f) ^ (5 * i) * (coeff 1 f) ^ (n - i - 2)) *
            ((3 * (coeff 1 f) ^ 2 * (coeff 3 f) ^ 2 +
                3 * coeff 1 f * coeff 3 f * (coeff 2 f) ^ 2) *
              ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (2 * i₁) +
            (6 * (coeff 1 f) ^ 2 * coeff 3 f * (coeff 2 f) ^ 2 +
                6 * coeff 1 f * (coeff 2 f) ^ 4) *
              ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (2 * i₁) *
                ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) := by ring
      _ = _ := by rw [hp]; ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]
  conv_lhs =>
    arg 2
    rw [sum_range_trunc (by omega : n - 2 ≤ n - 1) fun i _ _ ↦ by
      simp [show n - i - 2 = 0 by omega]]
  simp only [← Finset.mul_sum]; ring

private lemma iterPolyTerm_five_j4 {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (n : ℕ) :
    ∑ i ∈ Finset.range (n - 1),
        (coeff 1 f) ^ (5 * i) * (coeff 4 (compIter f (n - i - 1)) * coeff 5 (f ^ 4)) =
      (coeff 1 f) ^ (n - 1) * coeff 2 f * coeff 4 f * (4 * (coeff 1 f) ^ 2 *
          ∑ i ∈ Finset.range (n - 1), (coeff 1 f) ^ (4 * i) *
            ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (3 * i₁)) +
        (coeff 1 f) ^ (n - 2) * coeff 3 f * (coeff 2 f) ^ 2 * (4 * (coeff 1 f) ^ 3 *
          ∑ i ∈ Finset.range (n - 2), (coeff 1 f) ^ (4 * i) *
            (3 * coeff 1 f * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (3 * i₁) *
                ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ (2 * i₂) +
              2 * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (3 * i₁) *
                ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂)) +
        (coeff 1 f) ^ (n - 2) * (coeff 2 f) ^ 4 * (4 * (coeff 1 f) ^ 2 *
            ∑ i ∈ Finset.range (n - 2), (coeff 1 f) ^ (4 * i) *
              ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (3 * i₁) *
                ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂ +
          24 * (coeff 1 f) ^ 4 * ∑ i ∈ Finset.range (n - 3), (coeff 1 f) ^ (4 * i) *
            ∑ i₁ ∈ Finset.range (n - i - 3), (coeff 1 f) ^ (3 * i₁) *
              ∑ i₂ ∈ Finset.range (n - i - i₁ - 3), (coeff 1 f) ^ (2 * i₂) *
                ∑ i₃ ∈ Finset.range (n - i - i₁ - i₂ - 3), (coeff 1 f) ^ i₃) := by
  let S1 (i : ℕ) := ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (3 * i₁)
  let S2 (i : ℕ) := ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (3 * i₁) *
    ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ (2 * i₂)
  let S3 (i : ℕ) := ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (3 * i₁) *
    ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂
  let S4 (i : ℕ) := ∑ i₁ ∈ Finset.range (n - i - 3), (coeff 1 f) ^ (3 * i₁) *
    ∑ i₂ ∈ Finset.range (n - i - i₁ - 3), (coeff 1 f) ^ (2 * i₂) *
      ∑ i₃ ∈ Finset.range (n - i - i₁ - i₂ - 3), (coeff 1 f) ^ i₃
  have hcongr : ∀ i ∈ Finset.range (n - 1),
      (coeff 1 f) ^ (5 * i) * (coeff 4 (compIter f (n - i - 1)) * coeff 5 (f ^ 4)) =
        ((coeff 1 f) ^ (n - 1) * coeff 2 f * coeff 4 f * (4 * (coeff 1 f) ^ 2) *
            ((coeff 1 f) ^ (4 * i) * S1 i) +
          (coeff 1 f) ^ (n - 2) * coeff 3 f * (coeff 2 f) ^ 2 * (4 * (coeff 1 f) ^ 3) *
            ((coeff 1 f) ^ (4 * i) * (3 * coeff 1 f * S2 i + 2 * S3 i))) +
        ((coeff 1 f) ^ (n - 2) * (coeff 2 f) ^ 4 * (4 * (coeff 1 f) ^ 2) *
            ((coeff 1 f) ^ (4 * i) * S3 i) +
          (coeff 1 f) ^ (n - 2) * (coeff 2 f) ^ 4 * (24 * (coeff 1 f) ^ 4) *
            ((coeff 1 f) ^ (4 * i) * S4 i)) := by
    intro i hi
    have hi' : i < n - 1 := Finset.mem_range.mp hi
    rw [coeff_five_pow_four hf, coeff_four_compIter hf (n - i - 1)]
    have hp1 := pow_shift_sub_one_mul_one (coeff 1 f) (by omega : 1 ≤ 5) hi'
    have hp2 := pow_shift_sub_one (coeff 1 f) (by omega : 1 ≤ 5) hi'
    simp only [show (5 : ℕ) - 1 = 4 by rfl] at hp1 hp2
    rw [show n - i - 1 - 1 = n - i - 2 by omega, show n - i - 1 - 2 = n - i - 3 by omega]
    simp_rw [show ∀ i₁, n - i - 1 - i₁ - 1 = n - i - i₁ - 2 by intro; omega,
      show ∀ i₁, n - i - 1 - i₁ - 2 = n - i - i₁ - 3 by intro; omega,
      show ∀ i₁ i₂, n - i - 1 - i₁ - i₂ - 2 = n - i - i₁ - i₂ - 3 by intro _ _; omega]
    change _ = _
    have hp3 : (coeff 1 f) ^ (5 * i) * (coeff 1 f) ^ (n - i - 3) * (coeff 1 f) ^ 3 * S3 i =
        (coeff 1 f) ^ (n - 2) * (coeff 1 f) ^ 2 * (coeff 1 f) ^ (4 * i) * S3 i := by
      by_cases hi2 : i < n - 2
      · have h := pow_shift_sub_two_add (coeff 1 f) (m := 2) (by omega : 1 ≤ 5) hi2
        simpa [show (5 : ℕ) - 1 = 4 by rfl] using congrArg (· * S3 i) h
      · simp [S3, show n - i - 2 = 0 by omega]
    have hp4 : (coeff 1 f) ^ (5 * i) * (coeff 1 f) ^ (n - i - 3) * (coeff 1 f) ^ 5 * S4 i =
        (coeff 1 f) ^ (n - 2) * (coeff 1 f) ^ 4 * (coeff 1 f) ^ (4 * i) * S4 i := by
      by_cases hi3 : i < n - 3
      · have h := pow_shift_sub_two_add (coeff 1 f) (m := 4)
          (by omega : 1 ≤ 5) (by omega : i < n - 2)
        simpa [show (5 : ℕ) - 1 = 4 by rfl] using congrArg (· * S4 i) h
      · simp [S4, show n - i - 3 = 0 by omega]
    calc
      _ = 4 * ((coeff 1 f) ^ (5 * i) * (coeff 1 f) ^ (n - i - 2) * coeff 1 f) * (coeff 1 f) ^ 2 *
            coeff 2 f * coeff 4 f * S1 i +
          4 * ((coeff 1 f) ^ (5 * i) * (coeff 1 f) ^ (n - i - 2)) * (coeff 1 f) ^ 3 *
            coeff 3 f * (coeff 2 f) ^ 2 * (3 * coeff 1 f * S2 i + 2 * S3 i) +
          (4 * ((coeff 1 f) ^ (5 * i) * (coeff 1 f) ^ (n - i - 3) * (coeff 1 f) ^ 3 * S3 i) *
              (coeff 2 f) ^ 4 +
            24 * ((coeff 1 f) ^ (5 * i) * (coeff 1 f) ^ (n - i - 3) * (coeff 1 f) ^ 5 * S4 i) *
              (coeff 2 f) ^ 4) := by ring
      _ = _ := by rw [hp1, hp2, hp3, hp4]; ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  conv_lhs =>
    arg 1; arg 2
    rw [sum_range_trunc (by omega : n - 2 ≤ n - 1) fun i _ _ ↦ by
      simp [S2, S3, show n - i - 2 = 0 by omega]]
  conv_lhs =>
    arg 2; arg 1
    rw [sum_range_trunc (by omega : n - 2 ≤ n - 1) fun i _ _ ↦ by
      simp [S3, show n - i - 2 = 0 by omega]]
  conv_lhs =>
    arg 2; arg 2
    rw [sum_range_trunc (by omega : n - 3 ≤ n - 1) fun i _ _ ↦ by
      simp [S4, show n - i - 3 = 0 by omega]]
  simp only [← Finset.mul_sum]; ring

/-- Corollary 4.2.2 (``, `main.tex:296-314`, commutative-ring form): for
$f \in \mathbb{X}(R)$ and all $n \in \mathbb{N}$, exact closed form of $f_5^{(n)}$. -/
theorem coeff_five_compIter {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (n : ℕ) :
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
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [compIter_zero, coeff_X]
  · rw [coeff_compIter_eq_recursive hf (by omega : 2 ≤ 5) hn, iterLeadFactor_coeff,
      iterPolyTerm_def]
    simp only [show (5 : ℕ) - 1 = 4 by rfl]
    have hpoly :
        ∑ i ∈ Finset.range (n - 1), (coeff 1 f) ^ (5 * i) *
            ∑ j ∈ Finset.Ico 2 5, coeff j (compIter f (n - i - 1)) * coeff 5 (f ^ j) =
          ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (5 * i) * (coeff 2 (compIter f (n - i - 1)) * coeff 5 (f ^ 2)) +
            ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (5 * i) * (coeff 3 (compIter f (n - i - 1)) * coeff 5 (f ^ 3)) +
            ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (5 * i) * (coeff 4 (compIter f (n - i - 1)) * coeff 5 (f ^ 4)) := by
      rw [show Finset.Ico 2 5 = {2, 3, 4} by decide, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
    rw [hpoly, iterPolyTerm_five_j2 hf n, iterPolyTerm_five_j3 hf n, iterPolyTerm_five_j4 hf n]
    have hsum_combine :
        6 * coeff 1 f * ∑ i ∈ Finset.range (n - 2), (coeff 1 f) ^ (4 * i) *
            ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (2 * i₁) *
              ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂ +
          4 * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range (n - 2), (coeff 1 f) ^ (4 * i) *
            ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (3 * i₁) *
              ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂ =
          ∑ i ∈ Finset.range (n - 2), (coeff 1 f) ^ (4 * i) *
            (4 * (coeff 1 f) ^ 2 * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (3 * i₁) *
                ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂ +
              6 * coeff 1 f * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (2 * i₁) *
                ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← hsum_combine]; ring

/-- Corollary 4.2.2 (``, `main.tex:296-314`, field `zpow` form): over a field $K$,
for $f \in \mathbb{X}(K)$ with $a_1 \neq 0$ and $n \ge 1$, exact closed form of $f_5^{(n)}$
with the factor $a_1^{n-2}$ as an integer power. -/
theorem coeff_five_compIter_field {K : Type*} [Field K] {f : K⟦X⟧}
    (hf : f ∈ zeroConstSeries K) (ha₁ : coeff 1 f ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    coeff 5 (compIter f n) =
      (coeff 1 f) ^ (n - 1) * coeff 5 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (4 * i) +
        (coeff 1 f) ^ (n - 1) * coeff 2 f * coeff 4 f *
          (2 * ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ +
            4 * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (3 * i₁)) +
        (coeff 1 f) ^ ((n : ℤ) - 2) * coeff 3 f *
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
        (coeff 1 f) ^ ((n : ℤ) - 2) * (coeff 2 f) ^ 4 *
          (∑ i ∈ Finset.range (n - 2), (coeff 1 f) ^ (4 * i) *
              (4 * (coeff 1 f) ^ 2 * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (3 * i₁) *
                  ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂ +
                6 * coeff 1 f * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (2 * i₁) *
                  ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) +
            24 * (coeff 1 f) ^ 4 * ∑ i ∈ Finset.range (n - 3), (coeff 1 f) ^ (4 * i) *
              ∑ i₁ ∈ Finset.range (n - i - 3), (coeff 1 f) ^ (3 * i₁) *
                ∑ i₂ ∈ Finset.range (n - i - i₁ - 3), (coeff 1 f) ^ (2 * i₂) *
                  ∑ i₃ ∈ Finset.range (n - i - i₁ - i₂ - 3), (coeff 1 f) ^ i₃) := by
  rw [coeff_five_compIter hf n]
  by_cases hn2 : 2 ≤ n
  · rw [show ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast]
  · obtain rfl : n = 1 := by omega
    apply mul_left_cancel₀ ha₁
    simp

end SmallDegreeCorollaries

section TheoremFiveZeroOne

/-- Theorem 5.0.1 (``, `main.tex:320-334`, commutative-ring form): bundled closed forms
for $f_1^{(n)}, \dots, f_5^{(n)}$ for $f \in \mathbb{X}(R)$ and all $n \in \mathbb{N}$. -/
theorem thm_5_0_1 {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (n : ℕ) :
    coeff 1 (compIter f n) = (coeff 1 f) ^ n ∧
      coeff 2 (compIter f n) =
        (coeff 1 f) ^ (n - 1) * coeff 2 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ i ∧
      coeff 3 (compIter f n) =
        (coeff 1 f) ^ (n - 1) * coeff 3 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (2 * i) +
          2 * (coeff 1 f) ^ (n - 1) * (coeff 2 f) ^ 2 *
            ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (2 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ ∧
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
                  ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) ∧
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
                    ∑ i₃ ∈ Finset.range (n - i - i₁ - i₂ - 3), (coeff 1 f) ^ i₃) :=
  ⟨coeff_one_compIter hf n, coeff_two_compIter hf n, coeff_three_compIter hf n,
    coeff_four_compIter hf n, coeff_five_compIter hf n⟩

/-- Theorem 5.0.1 (``, `main.tex:320-334`, field `zpow` form): over a field $K$ with
$a_1 \neq 0$ and $n \ge 1$, bundled closed forms for $f_1^{(n)}, \dots, f_5^{(n)}$. -/
theorem thm_5_0_1_field {K : Type*} [Field K] {f : K⟦X⟧}
    (hf : f ∈ zeroConstSeries K) (ha₁ : coeff 1 f ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    coeff 1 (compIter f n) = (coeff 1 f) ^ n ∧
      coeff 2 (compIter f n) =
        (coeff 1 f) ^ (n - 1) * coeff 2 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ i ∧
      coeff 3 (compIter f n) =
        (coeff 1 f) ^ (n - 1) * coeff 3 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (2 * i) +
          2 * (coeff 1 f) ^ (n - 1) * (coeff 2 f) ^ 2 *
            ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (2 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ ∧
      coeff 4 (compIter f n) =
        (coeff 1 f) ^ (n - 1) * coeff 4 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (3 * i) +
          (coeff 1 f) ^ (n - 1) * coeff 2 f * coeff 3 f *
            (3 * coeff 1 f * ∑ i ∈ Finset.range (n - 1),
                (coeff 1 f) ^ (3 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (2 * i₁) +
              2 * ∑ i ∈ Finset.range (n - 1),
                (coeff 1 f) ^ (3 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁) +
          (coeff 2 f) ^ 3 * (coeff 1 f) ^ ((n : ℤ) - 2) *
            (∑ i ∈ Finset.range (n - 1),
                (coeff 1 f) ^ (3 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ +
              6 * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range (n - 2), (coeff 1 f) ^ (3 * i) *
                ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (2 * i₁) *
                  ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) ∧
      coeff 5 (compIter f n) =
        (coeff 1 f) ^ (n - 1) * coeff 5 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (4 * i) +
          (coeff 1 f) ^ (n - 1) * coeff 2 f * coeff 4 f *
            (2 * ∑ i ∈ Finset.range (n - 1),
                (coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ +
              4 * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range (n - 1),
                (coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (3 * i₁)) +
          (coeff 1 f) ^ ((n : ℤ) - 2) * coeff 3 f *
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
          (coeff 1 f) ^ ((n : ℤ) - 2) * (coeff 2 f) ^ 4 *
            (∑ i ∈ Finset.range (n - 2), (coeff 1 f) ^ (4 * i) *
                (4 * (coeff 1 f) ^ 2 * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (3 * i₁) *
                    ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂ +
                  6 * coeff 1 f * ∑ i₁ ∈ Finset.range (n - i - 2), (coeff 1 f) ^ (2 * i₁) *
                    ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) +
              24 * (coeff 1 f) ^ 4 * ∑ i ∈ Finset.range (n - 3), (coeff 1 f) ^ (4 * i) *
                ∑ i₁ ∈ Finset.range (n - i - 3), (coeff 1 f) ^ (3 * i₁) *
                  ∑ i₂ ∈ Finset.range (n - i - i₁ - 3), (coeff 1 f) ^ (2 * i₂) *
                    ∑ i₃ ∈ Finset.range (n - i - i₁ - i₂ - 3), (coeff 1 f) ^ i₃) :=
  ⟨coeff_one_compIter hf n, coeff_two_compIter hf n, coeff_three_compIter hf n,
    coeff_four_compIter_field hf ha₁ hn, coeff_five_compIter_field hf ha₁ hn⟩

end TheoremFiveZeroOne

section SchroderSmallDegrees

/-- Specialization of Lemma 6.0.1 (``) at $\alpha = 1$:
$\sum_{i=0}^{n-1} 1 = \binom{n}{1}$. -/
lemma nestedRangeSum_one_const_one {R : Type*} [Semiring R] (n : ℕ) :
    (∑ _i ∈ Finset.range n, (1 : R)) = (n.choose 1 : R) := by
  have h := nestedRangeSum_const_one (R := R) 1 n
  rwa [nestedRangeSum_one] at h

/-- Specialization of Lemma 6.0.1 (``) at $\alpha = 2$:
$\sum_{i=0}^{n-2} \sum_{i_1=0}^{n-i-2} 1 = \binom{n}{2}$. -/
lemma nestedRangeSum_two_const_one {R : Type*} [Semiring R] (n : ℕ) :
    (∑ i ∈ Finset.range (n - 1), ∑ _i₁ ∈ Finset.range (n - i - 1), (1 : R)) = (n.choose 2 : R) := by
  have h := nestedRangeSum_const_one (R := R) 2 n
  rw [nestedRangeSum_succ] at h
  simp only [nestedRangeSum_one] at h
  exact h

/-- Specialization of Lemma 6.0.1 (``) at $\alpha = 3$:
$\sum_{i=0}^{n-3} \sum_{i_1=0}^{n-i-3} \sum_{i_2=0}^{n-i-i_1-3} 1 = \binom{n}{3}$. -/
lemma nestedRangeSum_three_const_one {R : Type*} [Semiring R] (n : ℕ) :
    (∑ i ∈ Finset.range (n - 2), ∑ i₁ ∈ Finset.range (n - i - 2),
        ∑ _i₂ ∈ Finset.range (n - i - i₁ - 2), (1 : R)) = (n.choose 3 : R) := by
  have h := nestedRangeSum_const_one (R := R) 3 n
  rw [nestedRangeSum_succ] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h
  rw [nestedRangeSum_succ, show n - i - 1 - 1 = n - i - 2 by omega]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [nestedRangeSum_one, show n - i - 1 - i₁ - 1 = n - i - i₁ - 2 by omega]

/-- Specialization of Lemma 6.0.1 (``) at $\alpha = 4$:
$\sum_{i=0}^{n-4} \sum_{i_1=0}^{n-i-4} \sum_{i_2=0}^{n-i-i_1-4}
  \sum_{i_3=0}^{n-i-i_1-i_2-4} 1 = \binom{n}{4}$. -/
lemma nestedRangeSum_four_const_one {R : Type*} [Semiring R] (n : ℕ) :
    (∑ i ∈ Finset.range (n - 3), ∑ i₁ ∈ Finset.range (n - i - 3),
        ∑ i₂ ∈ Finset.range (n - i - i₁ - 3),
          ∑ _i₃ ∈ Finset.range (n - i - i₁ - i₂ - 3), (1 : R)) = (n.choose 4 : R) := by
  have h := nestedRangeSum_const_one (R := R) 4 n
  rw [nestedRangeSum_succ] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h
  rw [nestedRangeSum_const_one (R := R) 3 (n - i - 1),
    ← nestedRangeSum_three_const_one (R := R) (n - i - 1),
    show n - i - 1 - 2 = n - i - 3 by omega]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [show n - i - 1 - i₁ - 2 = n - i - i₁ - 3 by omega]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [show n - i - 1 - i₁ - i₂ - 2 = n - i - i₁ - i₂ - 3 by omega]

/-- Corollary 6.1.2 (`main.tex:474-534`): when $a_1 = 1$, each of the five right-hand-side
expressions in Theorem 5.0.1 simplifies term-by-term to the corresponding formula in
Theorem 6.1.1 for all $n \in \mathbb{N}$. -/
theorem cor612_coeff_one_eq_one_equiv {R : Type*} [CommRing R] {f : R⟦X⟧}
    (ha₁ : coeff 1 f = 1) (n : ℕ) :
    (coeff 1 f) ^ n = 1 ∧
      (coeff 1 f) ^ (n - 1) * coeff 2 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ i =
        (n.choose 1 : R) * coeff 2 f ∧
      (coeff 1 f) ^ (n - 1) * coeff 3 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (2 * i) +
          2 * (coeff 1 f) ^ (n - 1) * (coeff 2 f) ^ 2 *
            ∑ i ∈ Finset.range (n - 1),
              (coeff 1 f) ^ (2 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ =
        2 * (n.choose 2 : R) * (coeff 2 f) ^ 2 + (n.choose 1 : R) * coeff 3 f ∧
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
                  ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) =
        coeff 4 f * (n.choose 1 : R) +
          (5 * coeff 2 f * coeff 3 f + (coeff 2 f) ^ 3) * (n.choose 2 : R) +
          6 * (coeff 2 f) ^ 3 * (n.choose 3 : R) ∧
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
                    ∑ i₃ ∈ Finset.range (n - i - i₁ - i₂ - 3), (coeff 1 f) ^ i₃) =
        coeff 5 f * (n.choose 1 : R) +
          (n.choose 2 : R) *
            (5 * (coeff 2 f) ^ 2 * coeff 3 f + 6 * coeff 2 f * coeff 4 f + 3 * (coeff 3 f) ^ 2) +
          (n.choose 3 : R) * (10 * (coeff 2 f) ^ 4 + 26 * (coeff 2 f) ^ 2 * coeff 3 f) +
          24 * (n.choose 4 : R) * (coeff 2 f) ^ 4 := by
  rw [ha₁]
  simp only [one_pow, one_mul, mul_one]
  have h1 := nestedRangeSum_one_const_one (R := R) n
  have h2 := nestedRangeSum_two_const_one (R := R) n
  have h3 := nestedRangeSum_three_const_one (R := R) n
  have h4 := nestedRangeSum_four_const_one (R := R) n
  have h3_lin : ∀ a b : R,
      (∑ i ∈ Finset.range (n - 2),
          (a * ∑ i₁ ∈ Finset.range (n - i - 2), ∑ _i₂ ∈ Finset.range (n - i - i₁ - 2), (1 : R) +
            b * ∑ i₁ ∈ Finset.range (n - i - 2),
              ∑ _i₂ ∈ Finset.range (n - i - i₁ - 2), (1 : R))) = (a + b) * (n.choose 3 : R) :=
    fun a b ↦ by
      rw [← h3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, h3, h4, h3_lin 3 2, h3_lin 4 6]
  exact ⟨trivial, by ring, by ring, by ring, by ring⟩

/-- Theorem 6.1.1 (``, `main.tex:455-472`, Schr\"oder's theorem for $1 \le k \le 5$):
when $f \in \mathbb{X}(R)$ satisfies $a_1 = 1$, for all $n \in \mathbb{N}$:
- $f_1^{(n)} = 1$,
- $f_2^{(n)} = \binom{n}{1} a_2$,
- $f_3^{(n)} = 2 \binom{n}{2} a_2^2 + \binom{n}{1} a_3$,
- $f_4^{(n)} = a_4 \binom{n}{1} + (5 a_2 a_3 + a_2^3) \binom{n}{2} + 6 a_2^3 \binom{n}{3}$,
- $f_5^{(n)} = a_5 \binom{n}{1} + \binom{n}{2}(5 a_2^2 a_3 + 6 a_2 a_4 + 3 a_3^2) +
  \binom{n}{3}(10 a_2^4 + 26 a_2^2 a_3) + 24 \binom{n}{4} a_2^4$. -/
theorem schroder_small_degrees {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (ha₁ : coeff 1 f = 1) (n : ℕ) :
    coeff 1 (compIter f n) = 1 ∧
      coeff 2 (compIter f n) = (n.choose 1 : R) * coeff 2 f ∧
      coeff 3 (compIter f n) =
        2 * (n.choose 2 : R) * (coeff 2 f) ^ 2 + (n.choose 1 : R) * coeff 3 f ∧
      coeff 4 (compIter f n) =
        coeff 4 f * (n.choose 1 : R) +
          (5 * coeff 2 f * coeff 3 f + (coeff 2 f) ^ 3) * (n.choose 2 : R) +
          6 * (coeff 2 f) ^ 3 * (n.choose 3 : R) ∧
      coeff 5 (compIter f n) =
        coeff 5 f * (n.choose 1 : R) +
          (n.choose 2 : R) *
            (5 * (coeff 2 f) ^ 2 * coeff 3 f + 6 * coeff 2 f * coeff 4 f + 3 * (coeff 3 f) ^ 2) +
          (n.choose 3 : R) * (10 * (coeff 2 f) ^ 4 + 26 * (coeff 2 f) ^ 2 * coeff 3 f) +
          24 * (n.choose 4 : R) * (coeff 2 f) ^ 4 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := thm_5_0_1 hf n
  obtain ⟨e1, e2, e3, e4, e5⟩ := cor612_coeff_one_eq_one_equiv ha₁ n
  exact ⟨h1.trans e1, h2.trans e2, h3.trans e3, h4.trans e4, h5.trans e5⟩

/-- Corollary 6.1.2 (`main.tex:474-476`, equivalence form): when $a_1 = 1$, the conclusions of
Theorem 5.0.1 and Theorem 6.1.1 are equivalent for every $n \in \mathbb{N}$. -/
theorem cor612_thm501_iff_schroder {R : Type*} [CommRing R] {f : R⟦X⟧}
    (ha₁ : coeff 1 f = 1) (n : ℕ) :
    (coeff 1 (compIter f n) = (coeff 1 f) ^ n ∧
        coeff 2 (compIter f n) =
          (coeff 1 f) ^ (n - 1) * coeff 2 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ i ∧
        coeff 3 (compIter f n) =
          (coeff 1 f) ^ (n - 1) * coeff 3 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (2 * i) +
            2 * (coeff 1 f) ^ (n - 1) * (coeff 2 f) ^ 2 *
              ∑ i ∈ Finset.range (n - 1),
                (coeff 1 f) ^ (2 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ ∧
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
                    ∑ i₂ ∈ Finset.range (n - i - i₁ - 2), (coeff 1 f) ^ i₂) ∧
        coeff 5 (compIter f n) =
          (coeff 1 f) ^ (n - 1) * coeff 5 f * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (4 * i) +
            (coeff 1 f) ^ (n - 1) * coeff 2 f * coeff 4 f *
              (2 * ∑ i ∈ Finset.range (n - 1),
                  (coeff 1 f) ^ (4 * i) * ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ i₁ +
                4 * (coeff 1 f) ^ 2 * ∑ i ∈ Finset.range (n - 1), (coeff 1 f) ^ (4 * i) *
                  ∑ i₁ ∈ Finset.range (n - i - 1), (coeff 1 f) ^ (3 * i₁)) +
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
                      ∑ i₃ ∈ Finset.range (n - i - i₁ - i₂ - 3), (coeff 1 f) ^ i₃)) ↔
      (coeff 1 (compIter f n) = 1 ∧
        coeff 2 (compIter f n) = (n.choose 1 : R) * coeff 2 f ∧
        coeff 3 (compIter f n) =
          2 * (n.choose 2 : R) * (coeff 2 f) ^ 2 + (n.choose 1 : R) * coeff 3 f ∧
        coeff 4 (compIter f n) =
          coeff 4 f * (n.choose 1 : R) +
            (5 * coeff 2 f * coeff 3 f + (coeff 2 f) ^ 3) * (n.choose 2 : R) +
            6 * (coeff 2 f) ^ 3 * (n.choose 3 : R) ∧
        coeff 5 (compIter f n) =
          coeff 5 f * (n.choose 1 : R) +
            (n.choose 2 : R) *
              (5 * (coeff 2 f) ^ 2 * coeff 3 f + 6 * coeff 2 f * coeff 4 f + 3 * (coeff 3 f) ^ 2) +
            (n.choose 3 : R) * (10 * (coeff 2 f) ^ 4 + 26 * (coeff 2 f) ^ 2 * coeff 3 f) +
            24 * (n.choose 4 : R) * (coeff 2 f) ^ 4) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := cor612_coeff_one_eq_one_equiv ha₁ n
  rw [e1, e2, e3, e4, e5]

end SchroderSmallDegrees

end Papers.arxiv_2103_02427
