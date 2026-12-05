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
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Main Recursive Lemma, Muckenhoupt's Lemma, and Cohen's Lemma

This module formalizes the recursive decomposition of the coefficients $f_k^{(n)}$ of iterated
formal power series composition for $f \in \mathbb{X}(R)$, along with the polynomiality of the
remainder $P_k^{(n)}$, the closed forms of the leading multiplier $C_{k,n}$ (Remark 3.1.2),
Muckenhoupt's Lemma (Lemma 2.4.1), and Cohen's Lemma (Lemma 2.4.2).

## Main declarations

* `Papers.arxiv_2103_02427.coeff_one_compIter`: $[X^1](f^{(n)}) = a_1^n$ for all $n$.
* `Papers.arxiv_2103_02427.iterLeadFactor`: leading multiplier
  $C_{k,n} = a_1^{n-1} \sum_{i=0}^{n-1} a_1^{i(k-1)}$.
* `Papers.arxiv_2103_02427.iterPolyTerm`: recursive remainder $P_k^{(n)}$.
* `Papers.arxiv_2103_02427.coeff_compIter_step`: one-step recurrence $(L_s)$.
* `Papers.arxiv_2103_02427.coeff_compIter_eq_recursive`: Main Recursive Lemma (Lemma 3.1.1).
* `Papers.arxiv_2103_02427.coeffCompIterMvPoly`,
  `Papers.arxiv_2103_02427.iterPolyTermMvPoly`: universal integer polynomials for
  $[X^k](f^{(n)})$ and $P_k^{(n)}$.
* `Papers.arxiv_2103_02427.muckenhoupt_lemma`: Muckenhoupt's Lemma (Lemma 2.4.1).
* `Papers.arxiv_2103_02427.cohen_lemma`: Cohen's Lemma (Lemma 2.4.2).

## Source correspondence

* `main.tex` (`arXiv:2103.02427v1`):
  - Section 2.4, Lemma `` (`main.tex:177-180`): Muckenhoupt's Lemma (using the paper's
    standing assumption $a_1 \neq 0$ from `main.tex:78, 100`).
  - Section 2.4, Lemma `` (`main.tex:183-190`): Cohen's Lemma.
  - Section 3.1, Lemma `` (`main.tex:198-205`, proof `main.tex:224-251`): Main
    Recursive Lemma.
  - Section 3.1, Remark (`main.tex:206-222`): polynomiality of $P_k^{(n)}$ and closed-form
    cases for $C_{k,n}$.

## Formalization Notes

* Lemma `` (`main.tex:198-205`) and Lemma `` (`main.tex:183-190`) are stated
  for all $k \ge 1$, but both fail at $k = 1$ (counterexamples formalized in
  `recursiveFormula_counterexample_k_one`, `recursiveFormula_counterexample_k_one_rat`,
  `cohen_counterexample_k_one`, and `cohen_counterexample_k_one_rat`); the valid range is
  $k \ge 2$.
* Remark 3.1.2 (`main.tex:211-220`) omits the factor $a_1^{n-1}$ in the third branch of $C_{k,n}$
  and omits the case $a_1 \neq 1$ with $a_1^{k-1} = 1$ (`remark312_missing_factor_counterexample`,
  `remark312_minus_one_counterexample`).
-/

public section

namespace Papers.arxiv_2103_02427

open PowerSeries
open scoped BigOperators

section RecursiveLemma

/-- Coefficient of $X$ in the $n$-fold iterate $f^{(n)}$ for $f \in \mathbb{X}(R)$:
$[X^1](f^{(n)}) = a_1^n$ for all $n \in \mathbb{N}$. -/
theorem coeff_one_compIter {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (n : ℕ) :
    coeff 1 (compIter f n) = (coeff 1 f) ^ n := by
  induction n with
  | zero => simp [compIter_zero]
  | succ n ih =>
    rw [compIter_succ, coeff_subst_zeroConst (compIter_mem_zeroConstSeries hf n) hf 1,
      Finset.Icc_self, Finset.sum_singleton, coeff_pow_one_eq, ih, pow_succ]

/-- The leading multiplier $C_{k,n} = a_1^{n-1} \sum_{i=0}^{n-1} a_1^{i(k-1)}$ in Lemma 3.1.1. -/
def iterLeadFactor {R : Type*} [Semiring R] (a₁ : R) (k n : ℕ) : R :=
  a₁ ^ (n - 1) * ∑ i ∈ Finset.range n, a₁ ^ (i * (k - 1))

lemma iterLeadFactor_def {R : Type*} [Semiring R] (a₁ : R) (k n : ℕ) :
    iterLeadFactor a₁ k n = a₁ ^ (n - 1) * ∑ i ∈ Finset.range n, a₁ ^ (i * (k - 1)) := by
  simp only [iterLeadFactor]

@[simp]
lemma iterLeadFactor_zero {R : Type*} [Semiring R] (a₁ : R) (k : ℕ) :
    iterLeadFactor a₁ k 0 = 0 := by
  simp [iterLeadFactor_def]

@[simp]
lemma iterLeadFactor_one {R : Type*} [Semiring R] (a₁ : R) (k : ℕ) :
    iterLeadFactor a₁ k 1 = 1 := by
  simp [iterLeadFactor_def]

private lemma iterLeadFactor_step {R : Type*} [CommSemiring R] (a₁ : R)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    a₁ ^ k * iterLeadFactor a₁ k n + a₁ ^ n = iterLeadFactor a₁ k (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [iterLeadFactor_def, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ' (fun i ↦ a₁ ^ (i * (k - 1))) (m + 1), zero_mul, pow_zero]
  have hpow : a₁ ^ k * a₁ ^ m = a₁ ^ (m + 1) * a₁ ^ (k - 1) := by
    rw [← pow_add, ← pow_add, show k + m = (m + 1) + (k - 1) by omega]
  rw [← mul_assoc, hpow, mul_assoc, Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      a₁ ^ (k - 1) * a₁ ^ (i * (k - 1)) = a₁ ^ ((i + 1) * (k - 1)) := fun i _ ↦ by
    rw [← pow_add, show (k - 1) + i * (k - 1) = (i + 1) * (k - 1) by ring]
  rw [Finset.sum_congr rfl hterm]
  ring

/-- The polynomial remainder $P_k^{(n)} = \sum_{i=0}^{n-2} a_1^{ki} \sum_{j=2}^{k-1}
f_j^{(n-i-1)} a_k^{[j]}$ in Lemma 3.1.1. -/
noncomputable def iterPolyTerm {R : Type*} [CommRing R] (f : R⟦X⟧) (k n : ℕ) : R :=
  ∑ i ∈ Finset.range (n - 1),
    (coeff 1 f) ^ (k * i) *
      ∑ j ∈ Finset.Ico 2 k, coeff j (compIter f (n - i - 1)) * coeff k (f ^ j)

lemma iterPolyTerm_def {R : Type*} [CommRing R] (f : R⟦X⟧) (k n : ℕ) :
    iterPolyTerm f k n =
      ∑ i ∈ Finset.range (n - 1),
        (coeff 1 f) ^ (k * i) *
          ∑ j ∈ Finset.Ico 2 k, coeff j (compIter f (n - i - 1)) * coeff k (f ^ j) := by
  simp only [iterPolyTerm]

@[simp]
lemma iterPolyTerm_zero {R : Type*} [CommRing R] (f : R⟦X⟧) (k : ℕ) :
    iterPolyTerm f k 0 = 0 := by
  simp [iterPolyTerm_def]

@[simp]
lemma iterPolyTerm_one {R : Type*} [CommRing R] (f : R⟦X⟧) (k : ℕ) :
    iterPolyTerm f k 1 = 0 := by
  simp [iterPolyTerm_def]

@[simp]
lemma iterPolyTerm_two {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    iterPolyTerm f 2 n = 0 := by
  simp [iterPolyTerm_def]

lemma iterPolyTerm_of_le_two {R : Type*} [CommRing R] (f : R⟦X⟧)
    {k : ℕ} (hk : k ≤ 2) (n : ℕ) :
    iterPolyTerm f k n = 0 := by
  simp [iterPolyTerm_def, Finset.Ico_eq_empty_of_le hk]

private lemma iterPolyTerm_step {R : Type*} [CommRing R] (f : R⟦X⟧)
    {k n : ℕ} (hn : 1 ≤ n) :
    (coeff 1 f) ^ k * iterPolyTerm f k n +
        ∑ j ∈ Finset.Ico 2 k, coeff j (compIter f n) * coeff k (f ^ j) =
      iterPolyTerm f k (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [iterPolyTerm_def, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ'
    (fun i ↦ (coeff 1 f) ^ (k * i) *
      ∑ j ∈ Finset.Ico 2 k, coeff j (compIter f (m + 1 + 1 - i - 1)) * coeff k (f ^ j)) m]
  simp only [Nat.sub_zero, Nat.add_sub_cancel, mul_zero, pow_zero, one_mul]
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← pow_add, show k + k * i = k * (i + 1) by ring,
    show m + 1 + 1 - (i + 1) - 1 = m + 1 - i - 1 by omega]

/-- One-step recurrence $(L_s)$ (`main.tex:230`):
$f_k^{(s+1)} - a_1^k f_k^{(s)} = \sum_{j=1}^{k-1} f_j^{(s)} a_k^{[j]}$ for $k \ge 1$. -/
theorem coeff_compIter_step {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    coeff k (compIter f (s + 1)) - (coeff 1 f) ^ k * coeff k (compIter f s) =
      ∑ j ∈ Finset.Ico 1 k, coeff j (compIter f s) * coeff k (f ^ j) := by
  have hIcc : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [compIter_succ, coeff_subst_zeroConst (compIter_mem_zeroConstSeries hf s) hf k,
    hIcc, Finset.sum_Ico_succ_top hk, coeff_pow_self hf k]
  ring

/-- Main Recursive Lemma (Lemma 3.1.1, ``): for $f \in \mathbb{X}(R)$, $k \ge 2$,
and $n \ge 1$,
$$f_k^{(n)} = a_k C_{k,n} + P_k^{(n)}.$$ -/
theorem coeff_compIter_eq_recursive {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    coeff k (compIter f n) =
      coeff k f * iterLeadFactor (coeff 1 f) k n + iterPolyTerm f k n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [compIter_one f hf, iterLeadFactor_one, iterPolyTerm_one, mul_one, add_zero]
  | succ s hs ih =>
    have hstep := coeff_compIter_step hf (by omega : 1 ≤ k) s
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k), coeff_pow_one_eq,
      coeff_one_compIter hf s] at hstep
    rw [show (1 + 1 : ℕ) = 2 by rfl] at hstep
    have hnext : coeff k (compIter f (s + 1)) =
        (coeff 1 f) ^ k * coeff k (compIter f s) + (coeff 1 f) ^ s * coeff k f +
          ∑ j ∈ Finset.Ico 2 k, coeff j (compIter f s) * coeff k (f ^ j) := by
      rw [add_assoc, ← hstep]
      ring
    rw [hnext, ih]
    calc
      (coeff 1 f) ^ k * (coeff k f * iterLeadFactor (coeff 1 f) k s + iterPolyTerm f k s) +
          (coeff 1 f) ^ s * coeff k f +
          ∑ j ∈ Finset.Ico 2 k, coeff j (compIter f s) * coeff k (f ^ j)
        = coeff k f * ((coeff 1 f) ^ k * iterLeadFactor (coeff 1 f) k s + (coeff 1 f) ^ s) +
            ((coeff 1 f) ^ k * iterPolyTerm f k s +
              ∑ j ∈ Finset.Ico 2 k, coeff j (compIter f s) * coeff k (f ^ j)) := by ring
      _ = coeff k f * iterLeadFactor (coeff 1 f) k (s + 1) + iterPolyTerm f k (s + 1) := by
        rw [iterLeadFactor_step _ (by omega) hs, iterPolyTerm_step _ hs]

/-- Counterexample showing Lemma 3.1.1 fails at $k = 1$: for $f = X$ over $\mathbb{Z}$ and
$n = 2$, $f_1^{(2)} = 1 \neq 2 = a_1 C_{1,2} + P_1^{(2)}$. -/
theorem recursiveFormula_counterexample_k_one :
    let f : ℤ⟦X⟧ := X
    coeff 1 (compIter f 2) = 1 ∧
      coeff 1 f * iterLeadFactor (coeff 1 f) 1 2 + iterPolyTerm f 1 2 = 2 ∧
      coeff 1 (compIter f 2) ≠
        coeff 1 f * iterLeadFactor (coeff 1 f) 1 2 + iterPolyTerm f 1 2 := by
  intro f
  have h1 : coeff 1 (compIter f 2) = 1 := by
    rw [coeff_one_compIter X_mem_zeroConstSeries 2]
    simp
  have h2 : coeff 1 f * iterLeadFactor (coeff 1 f) 1 2 + iterPolyTerm f 1 2 = 2 := by
    rw [iterLeadFactor_def, iterPolyTerm_of_le_two f (by omega) 2]
    dsimp only [f]
    simp
  refine ⟨h1, h2, ?_⟩
  omega

/-- Rational counterexample showing Lemma 3.1.1 fails at $k = 1$. -/
theorem recursiveFormula_counterexample_k_one_rat :
    let f : ℚ⟦X⟧ := X
    coeff 1 (compIter f 2) = 1 ∧
      coeff 1 f * iterLeadFactor (coeff 1 f) 1 2 + iterPolyTerm f 1 2 = 2 ∧
      coeff 1 (compIter f 2) ≠
        coeff 1 f * iterLeadFactor (coeff 1 f) 1 2 + iterPolyTerm f 1 2 := by
  intro f
  have h1 : coeff 1 (compIter f 2) = 1 := by
    rw [coeff_one_compIter X_mem_zeroConstSeries 2]
    simp
  have h2 : coeff 1 f * iterLeadFactor (coeff 1 f) 1 2 + iterPolyTerm f 1 2 = 2 := by
    rw [iterLeadFactor_def, iterPolyTerm_of_le_two f (by omega) 2]
    dsimp only [f]
    norm_num [Finset.sum_range_succ]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

end RecursiveLemma

section PolynomialityAndRemark312

private noncomputable def iterPolyTermMvPolyFrom
    (k n : ℕ) (hk : 2 ≤ k)
    (sub : ∀ j < k, ℕ → MvPolynomial (Fin j) ℤ) :
    MvPolynomial (Fin (k - 1)) ℤ :=
  ∑ i ∈ Finset.range (n - 1),
    (MvPolynomial.X ⟨0, by omega⟩) ^ (k * i) *
      ∑ j ∈ (Finset.Ico 2 k).attach,
        have hj : j.1 < k := (Finset.mem_Ico.mp j.2).2
        have hj2 : 2 ≤ j.1 := (Finset.mem_Ico.mp j.2).1
        MvPolynomial.rename (Fin.castLE (by omega : j.1 ≤ k - 1))
          (sub j.1 hj (n - i - 1)) *
        MvPolynomial.rename (Fin.castLE (by omega : k - j.1 + 1 ≤ k - 1))
          (multinomialMvPoly j.1 k)

/-- Universal integer multivariate polynomial in $(a_1, \dots, a_k)$ expressing $[X^k](f^{(n)})$
for $f \in \mathbb{X}(R)$. -/
noncomputable def coeffCompIterMvPoly : (k n : ℕ) → MvPolynomial (Fin k) ℤ
  | 0, _ => 0
  | 1, n => (MvPolynomial.X 0) ^ n
  | k + 2, 0 => 0
  | k + 2, n + 1 =>
    (MvPolynomial.X ⟨k + 1, by omega⟩) *
      ((MvPolynomial.X ⟨0, by omega⟩) ^ n *
        ∑ i ∈ Finset.range (n + 1), (MvPolynomial.X ⟨0, by omega⟩) ^ (i * (k + 1))) +
    MvPolynomial.rename (Fin.castLE (by omega : (k + 2) - 1 ≤ k + 2))
      (iterPolyTermMvPolyFrom (k + 2) (n + 1) (by omega)
        (fun j _ m ↦ coeffCompIterMvPoly j m))
termination_by k _ => k
decreasing_by
  omega

/-- Universal integer multivariate polynomial in $(a_1, \dots, a_{k-1})$ expressing the
remainder $P_k^{(n)}$ in Lemma 3.1.1 and Cohen's Lemma (``). -/
noncomputable def iterPolyTermMvPoly (k n : ℕ) : MvPolynomial (Fin (k - 1)) ℤ :=
  if hk : 2 ≤ k then
    iterPolyTermMvPolyFrom k n hk (fun j _ m ↦ coeffCompIterMvPoly j m)
  else 0

private lemma iterPolyTermMvPoly_of_two_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    iterPolyTermMvPoly k n =
      iterPolyTermMvPolyFrom k n hk (fun j _ m ↦ coeffCompIterMvPoly j m) := by
  simp [iterPolyTermMvPoly, hk]

@[simp]
lemma iterPolyTermMvPoly_zero (k : ℕ) : iterPolyTermMvPoly k 0 = 0 := by
  by_cases hk : 2 ≤ k
  · simp [iterPolyTermMvPoly, hk, iterPolyTermMvPolyFrom]
  · simp [iterPolyTermMvPoly, hk]

@[simp]
lemma iterPolyTermMvPoly_one (k : ℕ) : iterPolyTermMvPoly k 1 = 0 := by
  by_cases hk : 2 ≤ k
  · simp [iterPolyTermMvPoly, hk, iterPolyTermMvPolyFrom]
  · simp [iterPolyTermMvPoly, hk]

private lemma coeffCompIterMvPoly_succ_succ (k n : ℕ) :
    coeffCompIterMvPoly (k + 2) (n + 1) =
      (MvPolynomial.X ⟨k + 1, by omega⟩) *
        ((MvPolynomial.X ⟨0, by omega⟩) ^ n *
          ∑ i ∈ Finset.range (n + 1), (MvPolynomial.X ⟨0, by omega⟩) ^ (i * (k + 1))) +
      MvPolynomial.rename (Fin.castLE (by omega : (k + 2) - 1 ≤ k + 2))
        (iterPolyTermMvPoly (k + 2) (n + 1)) := by
  rw [coeffCompIterMvPoly, iterPolyTermMvPoly_of_two_le (by omega)]

private lemma eval_iterPolyTermMvPoly_of_ih {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (ih : ∀ j < k, ∀ m,
      coeff j (compIter f m) =
        MvPolynomial.eval (fun d : Fin j ↦ coeff (d.1 + 1) f)
          (MvPolynomial.map (Int.castRingHom R) (coeffCompIterMvPoly j m))) :
    iterPolyTerm f k n =
      MvPolynomial.eval (fun d : Fin (k - 1) ↦ coeff (d.1 + 1) f)
        (MvPolynomial.map (Int.castRingHom R) (iterPolyTermMvPoly k n)) := by
  rw [iterPolyTerm_def, iterPolyTermMvPoly_of_two_le hk, iterPolyTermMvPolyFrom]
  simp only [map_sum, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_rename,
    MvPolynomial.eval_X, MvPolynomial.eval_rename]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [← Finset.sum_attach (Finset.Ico 2 k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_lt : j.1 < k := (Finset.mem_Ico.mp j.2).2
  have hj_ge : 2 ≤ j.1 := (Finset.mem_Ico.mp j.2).1
  rw [ih j.1 hj_lt (n - i - 1), coeff_pow_eq_eval_multinomialMvPoly hf
    (by omega : 1 ≤ j.1) (by omega : j.1 ≤ k)]
  rfl

/-- For every $k, n \in \mathbb{N}$ and $f \in \mathbb{X}(R)$, $[X^k](f^{(n)})$ is the
evaluation of `coeffCompIterMvPoly k n` at $(a_1, \dots, a_k)$. -/
theorem coeffCompIter_eq_eval_mvPoly {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (k n : ℕ) :
    coeff k (compIter f n) =
      MvPolynomial.eval (fun j : Fin k ↦ coeff (j.1 + 1) f)
        (MvPolynomial.map (Int.castRingHom R) (coeffCompIterMvPoly k n)) := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    match k with
    | 0 =>
      rw [coeff_zero_eq_constantCoeff, (mem_zeroConstSeries_iff _).mp
        (compIter_mem_zeroConstSeries hf n), coeffCompIterMvPoly, map_zero, map_zero]
    | 1 =>
      rw [coeff_one_compIter hf n, coeffCompIterMvPoly, map_pow, MvPolynomial.map_X,
        MvPolynomial.eval_pow, MvPolynomial.eval_X]
      rfl
    | k' + 2 =>
      match n with
      | 0 =>
        rw [compIter_zero, coeff_X, ite_eq_right_iff.mpr (by omega), coeffCompIterMvPoly,
          map_zero, map_zero]
      | n' + 1 =>
        rw [coeff_compIter_eq_recursive hf (by omega : 2 ≤ k' + 2) (by omega : 1 ≤ n' + 1),
          eval_iterPolyTermMvPoly_of_ih hf (by omega : 2 ≤ k' + 2) (n' + 1) ih,
          coeffCompIterMvPoly_succ_succ, iterLeadFactor_def]
        simp only [map_add, map_mul, map_pow, map_sum, MvPolynomial.map_X,
          MvPolynomial.map_rename, MvPolynomial.eval_X, MvPolynomial.eval_rename,
          Nat.add_sub_cancel]
        rfl

/-- Polynomiality of $P_k^{(n)}$: for $f \in \mathbb{X}(R)$ and $k \ge 2$,
$P_k^{(n)}$ is the evaluation of `iterPolyTermMvPoly k n` at $(a_1, \dots, a_{k-1})$. -/
theorem iterPolyTerm_eq_eval_mvPoly {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    iterPolyTerm f k n =
      MvPolynomial.eval (fun j : Fin (k - 1) ↦ coeff (j.1 + 1) f)
        (MvPolynomial.map (Int.castRingHom R) (iterPolyTermMvPoly k n)) :=
  eval_iterPolyTermMvPoly_of_ih hf hk n fun j _ m ↦ coeffCompIter_eq_eval_mvPoly hf j m

/-- Every term of `iterPolyTermMvPoly k n` involves at least one variable $a_j$ with
$j \ge 2$, so evaluating at $(x_1, 0, \dots, 0)$ yields $0$. -/
theorem iterPolyTermMvPoly_eval_zero_tail (k n : ℕ) (x₁ : ℤ) :
    MvPolynomial.eval (fun j : Fin (k - 1) ↦ if j.1 = 0 then x₁ else 0)
      (iterPolyTermMvPoly k n) = 0 := by
  by_cases hk : 2 ≤ k
  · let f : ℤ⟦X⟧ := C x₁ * X
    have hf : f ∈ zeroConstSeries ℤ := by
      simp [f]
    have hcoeff : (fun j : Fin (k - 1) ↦ if j.1 = 0 then x₁ else 0) =
        fun j : Fin (k - 1) ↦ coeff (j.1 + 1) f := by
      ext j
      dsimp only [f]
      rw [← pow_one (X : ℤ⟦X⟧), coeff_C_mul_X_pow]
      by_cases hj : j.1 = 0
      · simp [hj]
      · simp [hj]
    have hid : MvPolynomial.map (Int.castRingHom ℤ) (iterPolyTermMvPoly k n) =
        iterPolyTermMvPoly k n := by
      have hring : Int.castRingHom ℤ = RingHom.id ℤ := by ext; simp
      rw [hring, MvPolynomial.map_id]
    rw [hcoeff, ← hid, ← iterPolyTerm_eq_eval_mvPoly hf hk n, iterPolyTerm_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < k := (Finset.mem_Ico.mp hj).2
    have hpow : f ^ j = C (x₁ ^ j) * X ^ j := by
      simp [f, mul_pow, map_pow]
    rw [hpow, coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]
  · simp [iterPolyTermMvPoly, hk]

/-- Closed form for $C_{k,n}$ when $a_1^{k-1} = 1$: $C_{k,n} = n \cdot a_1^{n-1}$. -/
theorem iterLeadFactor_eq_of_pow_eq_one {R : Type*} [Semiring R] {a₁ : R} {k : ℕ}
    (ha : a₁ ^ (k - 1) = 1) (n : ℕ) :
    iterLeadFactor a₁ k n = (n : R) * a₁ ^ (n - 1) := by
  rw [iterLeadFactor_def]
  have hterm : ∀ i ∈ Finset.range n, a₁ ^ (i * (k - 1)) = 1 := fun i _ ↦ by
    rw [mul_comm, pow_mul, ha, one_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, Nat.cast_comm]

/-- Closed form for $C_{k,n}$ when $a_1 = 1$: $C_{k,n} = n$. -/
theorem iterLeadFactor_one_eq {R : Type*} [Semiring R] (k n : ℕ) :
    iterLeadFactor (1 : R) k n = (n : R) := by
  rw [iterLeadFactor_eq_of_pow_eq_one (one_pow _) n, one_pow, mul_one]

/-- Closed form for $C_{k,n}$ over a field when $a_1^{k-1} \neq 1$:
$C_{k,n} = a_1^{n-1} \frac{a_1^{(k-1)n} - 1}{a_1^{k-1} - 1}$. -/
theorem iterLeadFactor_eq_of_pow_ne_one {K : Type*} [Field K] {a₁ : K} {k : ℕ}
    (ha : a₁ ^ (k - 1) ≠ 1) (n : ℕ) :
    iterLeadFactor a₁ k n =
      a₁ ^ (n - 1) * (a₁ ^ ((k - 1) * n) - 1) / (a₁ ^ (k - 1) - 1) := by
  rw [iterLeadFactor_def]
  have hsum : ∑ i ∈ Finset.range n, a₁ ^ (i * (k - 1)) =
      (a₁ ^ ((k - 1) * n) - 1) / (a₁ ^ (k - 1) - 1) := by
    have hrewrite : ∑ i ∈ Finset.range n, a₁ ^ (i * (k - 1)) =
        ∑ i ∈ Finset.range n, (a₁ ^ (k - 1)) ^ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, pow_mul]
    rw [hrewrite, pow_mul]
    exact eq_div_of_mul_eq (sub_ne_zero.mpr ha) (geom_sum_mul (a₁ ^ (k - 1)) n)
  rw [hsum, mul_div_assoc']

/-- If $a_1^{k-1} \neq 1$ and $a_1^{(k-1)n} = 1$, then $C_{k,n} = 0$. -/
theorem iterLeadFactor_eq_zero_of_pow_mul_eq_one {K : Type*} [Field K] {a₁ : K} {k n : ℕ}
    (ha : a₁ ^ (k - 1) ≠ 1) (han : a₁ ^ ((k - 1) * n) = 1) :
    iterLeadFactor a₁ k n = 0 := by
  rw [iterLeadFactor_eq_of_pow_ne_one ha n, han, sub_self, mul_zero, zero_div]

/-- If $n \ge 1$, $a_1 \neq 0$, and $a_1^{(k-1)n} \neq 1$, then $C_{k,n} \neq 0$. -/
theorem iterLeadFactor_ne_zero_of_pow_mul_ne_one {K : Type*} [Field K] {a₁ : K} {k n : ℕ}
    (_hn : 1 ≤ n) (ha0 : a₁ ≠ 0) (han : a₁ ^ ((k - 1) * n) ≠ 1) :
    iterLeadFactor a₁ k n ≠ 0 := by
  have ha : a₁ ^ (k - 1) ≠ 1 := by
    intro h
    apply han
    rw [pow_mul, h, one_pow]
  rw [iterLeadFactor_eq_of_pow_ne_one ha n]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ ha0) (sub_ne_zero.mpr han))
    (sub_ne_zero.mpr ha)

/-- Counterexample showing Remark 3.1.2 omits the factor $a_1^{n-1}$: at $a_1 = 2$, $k = 2$,
$n = 2$, $C_{2,2} = 6 \neq 3 = (2^{(2-1)\cdot 2} - 1)/(2^{2-1} - 1)$. -/
theorem remark312_missing_factor_counterexample :
    (2 : ℚ) ^ ((2 - 1) * 2) ≠ 1 ∧
      iterLeadFactor (2 : ℚ) 2 2 = 6 ∧
      ((2 : ℚ) ^ ((2 - 1) * 2) - 1) / ((2 : ℚ) ^ (2 - 1) - 1) = 3 ∧
      iterLeadFactor (2 : ℚ) 2 2 ≠
        ((2 : ℚ) ^ ((2 - 1) * 2) - 1) / ((2 : ℚ) ^ (2 - 1) - 1) := by
  norm_num [iterLeadFactor_def, Finset.sum_range_succ]

/-- Counterexample showing Remark 3.1.2 omits the case $a_1 \neq 1$, $a_1^{k-1} = 1$: at
$a_1 = -1$, $k = 3$, $n = 2$, $C_{3,2} = -2 \neq 2, 0$. -/
theorem remark312_minus_one_counterexample :
    (-1 : ℚ) ≠ 1 ∧ (-1 : ℚ) ^ (3 - 1) = 1 ∧ (-1 : ℚ) ^ ((3 - 1) * 2) = 1 ∧
      iterLeadFactor (-1 : ℚ) 3 2 = -2 ∧
      iterLeadFactor (-1 : ℚ) 3 2 ≠ (2 : ℚ) ∧
      iterLeadFactor (-1 : ℚ) 3 2 ≠ 0 := by
  norm_num [iterLeadFactor_def, Finset.sum_range_succ]

end PolynomialityAndRemark312

section MuckenhouptAndCohen

/-- Ring-level identity underlying Muckenhoupt's Lemma (Lemma 2.4.1, ``): over any
commutative ring, $(a_1^2 - a_1) f_2^{(n)} = a_2 (a_1^{2n} - a_1^n)$ for $n \ge 1$. -/
theorem muckenhoupt_coeff_two_mul {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {n : ℕ} (hn : 1 ≤ n) :
    ((coeff 1 f) ^ 2 - coeff 1 f) * coeff 2 (compIter f n) =
      coeff 2 f * ((coeff 1 f) ^ (2 * n) - (coeff 1 f) ^ n) := by
  rw [coeff_compIter_eq_recursive hf le_rfl hn, iterPolyTerm_two, add_zero, iterLeadFactor_def]
  have hgeom : (coeff 1 f - 1) * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (i * (2 - 1)) =
      (coeff 1 f) ^ n - 1 := by
    simp only [Nat.sub_one, Nat.pred_succ, mul_one]
    rw [mul_comm, geom_sum_mul]
  have hpow : coeff 1 f * (coeff 1 f) ^ (n - 1) = (coeff 1 f) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hpow2 : (coeff 1 f) ^ n * (coeff 1 f) ^ n = (coeff 1 f) ^ (2 * n) := by
    rw [← pow_add, two_mul]
  calc
    ((coeff 1 f) ^ 2 - coeff 1 f) *
        (coeff 2 f * ((coeff 1 f) ^ (n - 1) * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (i * (2 - 1))))
      = coeff 2 f * ((coeff 1 f * (coeff 1 f) ^ (n - 1)) *
          ((coeff 1 f - 1) * ∑ i ∈ Finset.range n, (coeff 1 f) ^ (i * (2 - 1)))) := by ring
    _ = coeff 2 f * ((coeff 1 f) ^ n * ((coeff 1 f) ^ n - 1)) := by rw [hpow, hgeom]
    _ = coeff 2 f * ((coeff 1 f) ^ (2 * n) - (coeff 1 f) ^ n) := by rw [mul_sub, mul_one, hpow2]

/-- Muckenhoupt's Lemma (Lemma 2.4.1, ``): over a field $K$, if $f \in \mathbb{X}(K)$
has $a_1 \neq 0$ and $a_1 \neq 1$, then for $n \ge 1$, $f_1^{(n)} = a_1^n$ and
$f_2^{(n)} = a_2 (a_1^{2n} - a_1^n) / (a_1^2 - a_1)$. -/
theorem muckenhoupt_lemma {K : Type*} [Field K] {f : K⟦X⟧}
    (hf : f ∈ zeroConstSeries K) (ha0 : coeff 1 f ≠ 0) (ha1 : coeff 1 f ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    coeff 1 (compIter f n) = (coeff 1 f) ^ n ∧
      coeff 2 (compIter f n) =
        coeff 2 f * ((coeff 1 f) ^ (2 * n) - (coeff 1 f) ^ n) /
          ((coeff 1 f) ^ 2 - coeff 1 f) := by
  refine ⟨coeff_one_compIter hf n, ?_⟩
  have hden : (coeff 1 f) ^ 2 - coeff 1 f ≠ 0 := by
    rw [show (coeff 1 f) ^ 2 - coeff 1 f = coeff 1 f * (coeff 1 f - 1) by ring]
    exact mul_ne_zero ha0 (sub_ne_zero.mpr ha1)
  rw [eq_div_iff hden, mul_comm]
  exact muckenhoupt_coeff_two_mul hf hn

/-- Explicit form of Cohen's Lemma (Lemma 2.4.2, ``): for $k \ge 2$ and $n \ge 1$,
$f_k^{(n)} = a_k a_1^{n-1} \sum_{i=0}^{n-1} a_1^{(k-1)i} + P_k^{(n)}(a_1, \dots, a_{k-1})$. -/
theorem cohen_lemma_explicit {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    coeff k (compIter f n) =
      coeff k f * (coeff 1 f) ^ (n - 1) *
        (∑ i ∈ Finset.range n, (coeff 1 f) ^ ((k - 1) * i)) +
      MvPolynomial.eval (fun j : Fin (k - 1) ↦ coeff (j.1 + 1) f)
        (MvPolynomial.map (Int.castRingHom R) (iterPolyTermMvPoly k n)) := by
  rw [coeff_compIter_eq_recursive hf hk hn, iterPolyTerm_eq_eval_mvPoly hf hk n,
    iterLeadFactor_def]
  simp only [mul_assoc, mul_comm _ (k - 1)]

/-- Cohen's Lemma (Lemma 2.4.2, ``): for $k \ge 2$ and $n \ge 1$, there exists a
universal integer polynomial $P \in \mathbb{Z}[x_1, \dots, x_{k-1}]$ vanishing on
$(x_1, 0, \dots, 0)$ such that for every commutative ring $R$ and $f \in \mathbb{X}(R)$,
$f_k^{(n)} = a_k a_1^{n-1} \sum_{i=0}^{n-1} a_1^{(k-1)i} + P(a_1, \dots, a_{k-1})$. -/
theorem cohen_lemma {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∃ P : MvPolynomial (Fin (k - 1)) ℤ,
      (∀ x₁ : ℤ,
        MvPolynomial.eval (fun j : Fin (k - 1) ↦ if j.1 = 0 then x₁ else 0) P = 0) ∧
      ∀ {R : Type*} [CommRing R] {f : R⟦X⟧}, f ∈ zeroConstSeries R →
        coeff k (compIter f n) =
          coeff k f * (coeff 1 f) ^ (n - 1) *
            (∑ i ∈ Finset.range n, (coeff 1 f) ^ ((k - 1) * i)) +
          MvPolynomial.eval (fun j : Fin (k - 1) ↦ coeff (j.1 + 1) f)
            (MvPolynomial.map (Int.castRingHom R) P) :=
  ⟨iterPolyTermMvPoly k n, fun x₁ ↦ iterPolyTermMvPoly_eval_zero_tail k n x₁,
    fun hf ↦ cohen_lemma_explicit hf hk hn⟩

/-- Counterexample showing Cohen's Lemma (Lemma 2.4.2) fails at $k = 1$, $n = 2$ for every
$P \in \mathbb{Z}[\emptyset]$, witnessed by $f = X$ and $f = 2X$. -/
theorem cohen_counterexample_k_one :
    ¬ ∃ P : MvPolynomial (Fin (1 - 1)) ℤ,
      ∀ {f : ℤ⟦X⟧}, f ∈ zeroConstSeries ℤ → coeff 1 f ≠ 0 →
        coeff 1 (compIter f 2) =
          coeff 1 f * (coeff 1 f) ^ (2 - 1) *
            (∑ i ∈ Finset.range 2, (coeff 1 f) ^ ((1 - 1) * i)) +
          MvPolynomial.eval (fun j : Fin (1 - 1) ↦ coeff (j.1 + 1) f) P := by
  rintro ⟨P, hP⟩
  let f₁ : ℤ⟦X⟧ := X
  let f₂ : ℤ⟦X⟧ := C 2 * X
  have hf₁ : f₁ ∈ zeroConstSeries ℤ := X_mem_zeroConstSeries
  have hf₂ : f₂ ∈ zeroConstSeries ℤ := by simp [f₂]
  have hc₁ : coeff 1 f₁ = 1 := by simp [f₁]
  have hc₂ : coeff 1 f₂ = 2 := by
    dsimp only [f₂]
    rw [← pow_one (X : ℤ⟦X⟧), coeff_C_mul_X_pow]
    simp
  have h1 := hP hf₁ (by simp [hc₁])
  have h2 := hP hf₂ (by simp [hc₂])
  rw [coeff_one_compIter hf₁ 2, hc₁] at h1
  rw [coeff_one_compIter hf₂ 2, hc₂] at h2
  have hfun : (fun j : Fin (1 - 1) ↦ coeff (j.1 + 1) f₁) =
      fun j : Fin (1 - 1) ↦ coeff (j.1 + 1) f₂ :=
    funext fun j ↦ j.elim0
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h1 h2
  rw [hfun] at h1
  omega

/-- Rational-field counterexample showing Cohen's Lemma (Lemma 2.4.2) fails at $k = 1$, $n = 2$
for every $P \in \mathbb{Z}[\emptyset]$, witnessed over $\mathbb{Q}$ by $f = X$ and
$f = 2X$. -/
theorem cohen_counterexample_k_one_rat :
    ¬ ∃ P : MvPolynomial (Fin (1 - 1)) ℤ,
      ∀ {f : ℚ⟦X⟧}, f ∈ zeroConstSeries ℚ → coeff 1 f ≠ 0 →
        coeff 1 (compIter f 2) =
          coeff 1 f * (coeff 1 f) ^ (2 - 1) *
            (∑ i ∈ Finset.range 2, (coeff 1 f) ^ ((1 - 1) * i)) +
          MvPolynomial.eval (fun j : Fin (1 - 1) ↦ coeff (j.1 + 1) f)
            (MvPolynomial.map (Int.castRingHom ℚ) P) := by
  rintro ⟨P, hP⟩
  let f₁ : ℚ⟦X⟧ := X
  let f₂ : ℚ⟦X⟧ := C 2 * X
  have hf₁ : f₁ ∈ zeroConstSeries ℚ := X_mem_zeroConstSeries
  have hf₂ : f₂ ∈ zeroConstSeries ℚ := by simp [f₂]
  have hc₁ : coeff 1 f₁ = 1 := by simp [f₁]
  have hc₂ : coeff 1 f₂ = 2 := by
    dsimp only [f₂]
    rw [← pow_one (X : ℚ⟦X⟧), coeff_C_mul_X_pow]
    simp
  have h1 := hP hf₁ (by simp [hc₁])
  have h2 := hP hf₂ (by simp [hc₂])
  rw [coeff_one_compIter hf₁ 2, hc₁] at h1
  rw [coeff_one_compIter hf₂ 2, hc₂] at h2
  have hfun : (fun j : Fin (1 - 1) ↦ coeff (j.1 + 1) f₁) =
      fun j : Fin (1 - 1) ↦ coeff (j.1 + 1) f₂ :=
    funext fun j ↦ j.elim0
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h1 h2
  rw [hfun] at h1
  norm_num at h1 h2
  linarith

end MuckenhouptAndCohen

end Papers.arxiv_2103_02427
