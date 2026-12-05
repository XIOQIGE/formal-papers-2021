module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Zhang, "Three supercongruences for
   Apéry numbers or Franel numbers", arXiv:2103.05830, https://arxiv.org/abs/2103.05830. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import PaperLib.NumberTheory.Supercongruence.Wolstenholme
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Apéry Numbers, Apéry Polynomials, Franel Numbers, and Telescoping Identities

This module formalizes the combinatorial sequences, polynomials, congruence predicates, and
weighted summation identities from Sections 1 and 3 of Yong Zhang, *Three supercongruences for
Apéry numbers or Franel numbers* (`arXiv:2103.05830`):

1. **Apéry numbers, Apéry polynomials, and Franel numbers**
   (`Papers.«arxiv-2103.05830».aperyNumber`, `Papers.«arxiv-2103.05830».aperyPoly`,
   `Papers.«arxiv-2103.05830».franelNumber`):
   both binomial representations of $A_n$ and $A_n(x)$, small-index evaluations, positivity, and
   specialization $A_n(1) = A_n$.
2. **Bernoulli recurrence and Dwork-type congruence predicate**
   (`Papers.«arxiv-2103.05830».sum_choose_mul_bernoulli_eq_zero`,
   `Papers.«arxiv-2103.05830».IsDworkCongruence`,
   `Papers.«arxiv-2103.05830».exists_isDworkCongruence_and_not_isDworkCongruence`):
   verification of the defining recurrence $\sum_{k=0}^{n-1} \binom{n}{k} B_k = 0$ ($n \ge 2$) for
   Mathlib's `bernoulli`, together with the Atkin--Swinnerton-Dyer / Dwork congruence predicate
   $a_{np} \equiv \gamma a_n \pmod{p^{k \nu_p(n)}}$.
3. **Z.-W. Sun's Apéry polynomial identity and modulo-$n$ congruence**
   (`Papers.«arxiv-2103.05830».one_div_mul_sum_aperyPoly_aeval_eq`,
   `Papers.«arxiv-2103.05830».one_div_mul_sum_aperyPoly_aeval_eq_div`,
   `Papers.«arxiv-2103.05830».sum_aperyPoly_eval_eq`,
   `Papers.«arxiv-2103.05830».sum_two_mul_add_one_mul_aperyPoly_modEq_zero`):
   creative telescoping of $\sum_{k=0}^{n-1} (2k+1) A_k(x)$ and divisibility by $n$.
4. **Guo and Zeng's cubic-weighted Apéry identity and modulo-$n^3$ congruence**
   (`Papers.«arxiv-2103.05830».sum_cube_mul_aperyNumber_eq`,
   `Papers.«arxiv-2103.05830».sum_cube_mul_aperyNumber_eq_div`,
   `Papers.«arxiv-2103.05830».sum_cube_mul_aperyNumber_intCast_eq`,
   `Papers.«arxiv-2103.05830».dvd_sum_add_choose_sq_mul_sub_one_choose_sq`,
   `Papers.«arxiv-2103.05830».sum_cube_mul_aperyNumber_modEq_zero`):
   creative telescoping of $\sum_{k=0}^{n-1} (2k+1)^3 A_k$, divisibility of
   $\sum_{k=0}^{n-1} \binom{n+k}{k}^2 \binom{n-1}{k}^2$ by $n$, and divisibility of
   $\sum_{k=0}^{n-1} (2k+1)^3 A_k$ by $n^3$.
5. **V. J. W. Guo's Franel identity and modulo-$n^2$ congruence**
   (`Papers.«arxiv-2103.05830».franelNumber_recurrence`,
   `Papers.«arxiv-2103.05830».three_mul_sum_choose_cube_mul_sq_sub_eq`,
   `Papers.«arxiv-2103.05830».sum_three_mul_add_two_franelNumber_eq`,
   `Papers.«arxiv-2103.05830».neg_one_pow_div_sq_mul_sum_franelNumber_eq`,
   `Papers.«arxiv-2103.05830».sum_three_mul_add_two_franelNumber_modEq_zero`):
   Franel's second-order recurrence via a discrete Wilf--Zeilberger certificate, Guo's alternating
   Franel summation identity, and divisibility by $n^2$.

## Main declarations

* `Papers.«arxiv-2103.05830».aperyNumber`, `Papers.«arxiv-2103.05830».choose_mul_add_choose_eq`,
  `Papers.«arxiv-2103.05830».aperyNumber_eq_sum_choose_two_mul`
* `Papers.«arxiv-2103.05830».aperyPoly`,
  `Papers.«arxiv-2103.05830».aperyPoly_eq_sum_choose_two_mul`,
  `Papers.«arxiv-2103.05830».aperyPoly_eval`,
  `Papers.«arxiv-2103.05830».aperyPoly_eval_eq_sum_choose_two_mul`,
  `Papers.«arxiv-2103.05830».aperyPoly_eval_one`, `Papers.«arxiv-2103.05830».aperyPoly_aeval`,
  `Papers.«arxiv-2103.05830».aperyPoly_aeval_one`
* `Papers.«arxiv-2103.05830».franelNumber`, `Papers.«arxiv-2103.05830».franelNumber_pos`,
  `Papers.«arxiv-2103.05830».franelNumber_recurrence`
* `Papers.«arxiv-2103.05830».sum_choose_mul_bernoulli_eq_zero`,
  `Papers.«arxiv-2103.05830».IsDworkCongruence`,
  `Papers.«arxiv-2103.05830».exists_isDworkCongruence_and_not_isDworkCongruence`
* `Papers.«arxiv-2103.05830».sum_aperyPoly_eval_eq`,
  `Papers.«arxiv-2103.05830».one_div_mul_sum_aperyPoly_aeval_eq`,
  `Papers.«arxiv-2103.05830».one_div_mul_sum_aperyPoly_aeval_eq_div`,
  `Papers.«arxiv-2103.05830».sum_two_mul_add_one_mul_aperyNumber_eq`,
  `Papers.«arxiv-2103.05830».one_div_mul_sum_aperyNumber_eq_div`,
  `Papers.«arxiv-2103.05830».sum_two_mul_add_one_mul_aperyPoly_modEq_zero`,
  `Papers.«arxiv-2103.05830».sum_two_mul_add_one_mul_aperyNumber_modEq_zero`
* `Papers.«arxiv-2103.05830».sum_cube_mul_aperyNumber_intCast_eq`,
  `Papers.«arxiv-2103.05830».sum_cube_mul_aperyNumber_eq`,
  `Papers.«arxiv-2103.05830».sum_cube_mul_aperyNumber_eq_div`,
  `Papers.«arxiv-2103.05830».dvd_sum_add_choose_sq_mul_sub_one_choose_sq`,
  `Papers.«arxiv-2103.05830».sum_cube_mul_aperyNumber_modEq_zero`
* `Papers.«arxiv-2103.05830».three_mul_sum_choose_cube_mul_sq_sub_eq`,
  `Papers.«arxiv-2103.05830».sum_three_mul_add_two_franelNumber_eq`,
  `Papers.«arxiv-2103.05830».neg_one_pow_div_sq_mul_sum_franelNumber_eq`,
  `Papers.«arxiv-2103.05830».sum_three_mul_add_two_franelNumber_modEq_zero`

## Source correspondence

* `main.tex` (`arXiv:2103.05830`), Section 1 (lines 62, 88--95):
  `Papers.«arxiv-2103.05830».aperyNumber`, `Papers.«arxiv-2103.05830».choose_mul_add_choose_eq`,
  `Papers.«arxiv-2103.05830».aperyNumber_eq_sum_choose_two_mul`,
  `Papers.«arxiv-2103.05830».aperyPoly`,
  `Papers.«arxiv-2103.05830».aperyPoly_eval_eq_sum_choose_two_mul`,
  `Papers.«arxiv-2103.05830».aperyPoly_eval_one`,
  `Papers.«arxiv-2103.05830».sum_two_mul_add_one_mul_aperyPoly_modEq_zero`.
* `main.tex` (`arXiv:2103.05830`), Section 1 (line 99):
  `bernoulli_zero`, `Papers.«arxiv-2103.05830».sum_choose_mul_bernoulli_eq_zero`.
* `main.tex` (`arXiv:2103.05830`), Section 1 (line 102):
  `Papers.«arxiv-2103.05830».sum_cube_mul_aperyNumber_modEq_zero`.
* `main.tex` (`arXiv:2103.05830`), Section 1 (lines 123--126):
  `Papers.«arxiv-2103.05830».IsDworkCongruence`.
* `main.tex` (`arXiv:2103.05830`), Section 1 (lines 129--131):
  `Papers.«arxiv-2103.05830».franelNumber`,
  `Papers.«arxiv-2103.05830».sum_three_mul_add_two_franelNumber_modEq_zero`.
* `main.tex` (`arXiv:2103.05830`), Section 3, `\label{fangc16}`
  (lines 246--250): `Papers.«arxiv-2103.05830».one_div_mul_sum_aperyPoly_aeval_eq`,
  `Papers.«arxiv-2103.05830».one_div_mul_sum_aperyPoly_aeval_eq_div`,
  `Papers.«arxiv-2103.05830».sum_aperyPoly_eval_eq`,
  `Papers.«arxiv-2103.05830».one_div_mul_sum_aperyNumber_eq_div`.
* `main.tex` (`arXiv:2103.05830`), Section 3, `\label{fangc32}`
  (lines 324--326): `Papers.«arxiv-2103.05830».sum_cube_mul_aperyNumber_eq`,
  `Papers.«arxiv-2103.05830».sum_cube_mul_aperyNumber_eq_div`,
  `Papers.«arxiv-2103.05830».sum_cube_mul_aperyNumber_intCast_eq`.
* `main.tex` (`arXiv:2103.05830`), Section 3, `\label{fangc7}`
  (lines 391--393): `Papers.«arxiv-2103.05830».neg_one_pow_div_sq_mul_sum_franelNumber_eq`,
  `Papers.«arxiv-2103.05830».sum_three_mul_add_two_franelNumber_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05830

open NumberTheory

/-! ### 1. Apéry Numbers, Apéry Polynomials, and Franel Numbers -/

/-- The $n$-th Apéry number $A_n = \sum_{k=0}^n \binom{n}{k}^2 \binom{n+k}{k}^2$. -/
def aperyNumber (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 * ((n + k).choose k) ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2103.05830».aperyNumber`. -/
theorem aperyNumber_def (n : ℕ) :
    aperyNumber n = ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 * ((n + k).choose k) ^ 2 :=
  rfl

@[simp, grind =]
theorem aperyNumber_zero : aperyNumber 0 = 1 := by
  simp [aperyNumber_def]

/-- Evaluation $A_1 = 5$. -/
theorem aperyNumber_one : aperyNumber 1 = 5 := by
  decide

/-- Evaluation $A_2 = 73$. -/
theorem aperyNumber_two : aperyNumber 2 = 73 := by
  decide

/-- Every Apéry number $A_n$ is strictly positive. -/
theorem aperyNumber_pos (n : ℕ) : 0 < aperyNumber n := by
  rw [aperyNumber_def, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_pow, add_zero, mul_one]
  omega

/-- Binomial rearrangement $\binom{n}{k} \binom{n+k}{k} = \binom{n+k}{2k} \binom{2k}{k}$ for all
$n, k \in \mathbb{N}$. -/
theorem choose_mul_add_choose_eq (n k : ℕ) :
    n.choose k * (n + k).choose k = (n + k).choose (2 * k) * (2 * k).choose k := by
  rcases lt_or_ge n k with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt, zero_mul,
      Nat.choose_eq_zero_of_lt (show n + k < 2 * k by omega), zero_mul]
  · have hFacPos : 0 < k.factorial * k.factorial * (n - k).factorial :=
      Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k))
        (Nat.factorial_pos (n - k))
    apply Nat.eq_of_mul_eq_mul_right hFacPos
    have h1 : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hle
    have h2 : (n + k).choose k * k.factorial * n.factorial = (n + k).factorial := by
      simpa [Nat.add_sub_cancel] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
    have h3 : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
      simpa [show 2 * k - k = k by omega] using
        Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    have h4 : (n + k).choose (2 * k) * (2 * k).factorial * (n - k).factorial =
        (n + k).factorial := by
      simpa [show n + k - 2 * k = n - k by omega] using
        Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ n + k by omega)
    calc n.choose k * (n + k).choose k * (k.factorial * k.factorial * (n - k).factorial)
        = (n + k).choose k * k.factorial * (n.choose k * k.factorial * (n - k).factorial) := by
            ring
      _ = (n + k).choose k * k.factorial * n.factorial := by rw [h1]
      _ = (n + k).factorial := h2
      _ = (n + k).choose (2 * k) * (2 * k).factorial * (n - k).factorial := h4.symm
      _ = (n + k).choose (2 * k) * ((2 * k).choose k * k.factorial * k.factorial) *
            (n - k).factorial := by rw [h3]
      _ = (n + k).choose (2 * k) * (2 * k).choose k *
            (k.factorial * k.factorial * (n - k).factorial) := by ring

/-- Second binomial representation of the Apéry numbers:
$$A_n = \sum_{k=0}^n \binom{n+k}{2k}^2 \binom{2k}{k}^2.$$ -/
theorem aperyNumber_eq_sum_choose_two_mul (n : ℕ) :
    aperyNumber n = ∑ k ∈ Finset.range (n + 1), ((n + k).choose (2 * k)) ^ 2 *
      ((2 * k).choose k) ^ 2 := by
  rw [aperyNumber_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_pow, choose_mul_add_choose_eq, mul_pow]

/-- Z.-W. Sun's $n$-th Apéry polynomial
$A_n(X) = \sum_{k=0}^n \binom{n}{k}^2 \binom{n+k}{k}^2 X^k \in \mathbb{Z}[X]$. -/
noncomputable def aperyPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (((n.choose k) ^ 2 * ((n + k).choose k) ^ 2 : ℕ) : ℤ) * Polynomial.X ^ k

/-- Definitional unfolding of `Papers.«arxiv-2103.05830».aperyPoly`. -/
theorem aperyPoly_def (n : ℕ) :
    aperyPoly n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (((n.choose k) ^ 2 * ((n + k).choose k) ^ 2 : ℕ) : ℤ) * Polynomial.X ^ k :=
  rfl

@[simp, grind =]
theorem aperyPoly_zero : aperyPoly 0 = 1 := by
  simp [aperyPoly_def]

/-- Second binomial representation of the Apéry polynomial $A_n(X)$ in $\mathbb{Z}[X]$:
$$A_n(X) = \sum_{k=0}^n \binom{n+k}{2k}^2 \binom{2k}{k}^2 X^k.$$ -/
theorem aperyPoly_eq_sum_choose_two_mul (n : ℕ) :
    aperyPoly n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((((n + k).choose (2 * k)) ^ 2 * ((2 * k).choose k) ^ 2 : ℕ) : ℤ) *
        Polynomial.X ^ k := by
  rw [aperyPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_pow, choose_mul_add_choose_eq, mul_pow]

/-- Algebra evaluation of `aperyPoly n` at $x$ in any commutative ring $R$. -/
theorem aperyPoly_aeval {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    Polynomial.aeval x (aperyPoly n) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : R) ^ 2) * (((n + k).choose k : R) ^ 2) * x ^ k := by
  rw [aperyPoly_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Nat.cast_mul, Nat.cast_pow, mul_assoc]

/-- Evaluation of the Apéry polynomial $A_n(x)$ at $x \in \mathbb{Z}$. -/
theorem aperyPoly_eval (n : ℕ) (x : ℤ) :
    (aperyPoly n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℤ) ^ 2) * (((n + k).choose k : ℤ) ^ 2) * x ^ k := by
  change (Polynomial.evalRingHom x) (aperyPoly n) = _
  rw [aperyPoly_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Nat.cast_mul, Nat.cast_pow, mul_assoc]

/-- Second binomial evaluation formula for $A_n(x)$ at $x \in \mathbb{Z}$:
$$A_n(x) = \sum_{k=0}^n \binom{n+k}{2k}^2 \binom{2k}{k}^2 x^k.$$ -/
theorem aperyPoly_eval_eq_sum_choose_two_mul (n : ℕ) (x : ℤ) :
    (aperyPoly n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (((n + k).choose (2 * k) : ℤ) ^ 2) * (((2 * k).choose k : ℤ) ^ 2) * x ^ k := by
  change (Polynomial.evalRingHom x) (aperyPoly n) = _
  rw [aperyPoly_eq_sum_choose_two_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Nat.cast_mul, Nat.cast_pow, mul_assoc]

/-- Specialization $A_n(1) = A_n$ in $\mathbb{Z}$. -/
@[simp, grind =]
theorem aperyPoly_eval_one (n : ℕ) : (aperyPoly n).eval 1 = (aperyNumber n : ℤ) := by
  rw [aperyPoly_eval, aperyNumber_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Nat.cast_mul, Nat.cast_pow]

/-- Specialization $A_n(1) = A_n$ under `Polynomial.aeval` in any commutative ring $R$. -/
@[simp, grind =]
theorem aperyPoly_aeval_one {R : Type*} [CommRing R] (n : ℕ) :
    Polynomial.aeval (1 : R) (aperyPoly n) = (aperyNumber n : R) := by
  rw [aperyPoly_aeval, aperyNumber_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Nat.cast_mul, Nat.cast_pow]

/-- The $n$-th Franel number $f_n = \sum_{k=0}^n \binom{n}{k}^3$. -/
def franelNumber (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 3

/-- Definitional unfolding of `Papers.«arxiv-2103.05830».franelNumber`. -/
theorem franelNumber_def (n : ℕ) :
    franelNumber n = ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 3 :=
  rfl

@[simp, grind =]
theorem franelNumber_zero : franelNumber 0 = 1 := by
  simp [franelNumber_def]

/-- Evaluation $f_1 = 2$. -/
theorem franelNumber_one : franelNumber 1 = 2 := by
  decide

/-- Evaluation $f_2 = 10$. -/
theorem franelNumber_two : franelNumber 2 = 10 := by
  decide

/-- Every Franel number $f_n$ is strictly positive. -/
theorem franelNumber_pos (n : ℕ) : 0 < franelNumber n := by
  rw [franelNumber_def, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_pow]
  omega

/-! ### 2. Bernoulli Recurrence Characterization and Dwork-Type Congruences -/

/-- Defining homogeneous recurrence $\sum_{k=0}^{n-1} \binom{n}{k} B_k = 0$ for the Bernoulli
numbers `bernoulli : ℕ → ℚ` when $n \ge 2$ (alongside `bernoulli_zero : bernoulli 0 = 1`). -/
theorem sum_choose_mul_bernoulli_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range n, (n.choose k : ℚ) * bernoulli k = 0 := by
  have hne : n ≠ 1 := by omega
  simp [sum_bernoulli, hne]

/-- Dwork / Atkin--Swinnerton-Dyer type congruence predicate for an integer sequence
$a : \mathbb{N} \to \mathbb{Z}$ with prime parameter $p$, valuation multiplier $k$, and eigenvalue
factor $\gamma \in \mathbb{Z}$:
$$a_{n p} \equiv \gamma a_n \pmod{p^{k \nu_p(n)}} \qquad (\forall n \ge 1).$$ -/
def IsDworkCongruence (p k : ℕ) (γ : ℤ) (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → a (n * p) ≡ γ * a n [ZMOD ((p : ℤ) ^ (k * padicValNat p n))]

/-- Definitional unfolding of `Papers.«arxiv-2103.05830».IsDworkCongruence`. -/
theorem isDworkCongruence_def (p k : ℕ) (γ : ℤ) (a : ℕ → ℤ) :
    IsDworkCongruence p k γ a =
      ∀ n : ℕ, 1 ≤ n → a (n * p) ≡ γ * a n [ZMOD ((p : ℤ) ^ (k * padicValNat p n))] :=
  rfl

@[simp, grind =]
theorem isDworkCongruence_iff {p k : ℕ} {γ : ℤ} {a : ℕ → ℤ} :
    IsDworkCongruence p k γ a ↔
      ∀ n : ℕ, 1 ≤ n → a (n * p) ≡ γ * a n [ZMOD ((p : ℤ) ^ (k * padicValNat p n))] :=
  Iff.rfl

/-- Non-vacuity and non-triviality of `IsDworkCongruence`: for every prime $p$ and $k \ge 1$,
the sequence $a_n = n^k (1 + n)$ satisfies `IsDworkCongruence p k (p ^ k) a` without satisfying
strict equality $a_{n p} = p^k a_n$, whereas $b_n = [n = p]$ fails `IsDworkCongruence p k 1 b`. -/
theorem exists_isDworkCongruence_and_not_isDworkCongruence {p k : ℕ} [hp : Fact p.Prime]
    (hk : 1 ≤ k) :
    (∃ a : ℕ → ℤ, (∃ n : ℕ, 1 ≤ n ∧ a (n * p) ≠ (p : ℤ) ^ k * a n) ∧
      IsDworkCongruence p k ((p : ℤ) ^ k) a) ∧
      (∃ b : ℕ → ℤ, ¬ IsDworkCongruence p k 1 b) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  refine ⟨⟨fun n ↦ (n : ℤ) ^ k * (1 + (n : ℤ)), ⟨⟨1, le_rfl, ?_⟩, ?_⟩⟩,
    ⟨fun n ↦ if n = p then 1 else 0, ?_⟩⟩
  · intro hEq
    norm_num at hEq
    rcases hEq with h1 | ⟨rfl, _⟩ <;> omega
  · rw [isDworkCongruence_iff]
    intro n _
    rw [Int.modEq_iff_dvd]
    have hDvdNat : p ^ padicValNat p n ∣ n := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd p n
    have hDvdZ : (p : ℤ) ^ (k * padicValNat p n) ∣ (n : ℤ) ^ k := by
      have hPowNat : (p ^ padicValNat p n) ^ k ∣ n ^ k := pow_dvd_pow_of_dvd hDvdNat k
      rw [← pow_mul, mul_comm] at hPowNat
      exact_mod_cast hPowNat
    refine dvd_trans hDvdZ ⟨(p : ℤ) ^ k * (n : ℤ) * (1 - (p : ℤ)), ?_⟩
    push_cast
    ring
  · rw [isDworkCongruence_iff]
    intro hAll
    have hAtP := hAll p (by omega)
    have hNe : p * p ≠ p := by nlinarith
    have hValP : padicValNat p p = 1 := by
      rw [Nat.padicValNat_def]
      exact Nat.multiplicity_self hp.out.one_lt
    simp only [hNe, ↓reduceIte, hValP, mul_one, Int.modEq_iff_dvd] at hAtP
    have hUnit : (p : ℤ) ^ k ∣ 1 := by simpa using hAtP
    have hLe1 : p ^ k ≤ 1 := Nat.le_of_dvd one_pos (by exact_mod_cast hUnit)
    have hGe2 : 2 ≤ p ^ k := le_trans hp2 (Nat.le_self_pow (by omega) p)
    omega

/-! ### 3. Shared Binomial Absorption Helpers -/

private lemma succ_mul_choose_succ_intCast (n j : ℕ) :
    ((j + 1 : ℕ) : ℤ) * (n.choose (j + 1) : ℤ) = ((n : ℤ) - (j : ℤ)) * (n.choose j : ℤ) := by
  rcases lt_or_ge n (j + 1) with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt2
    · simp
    · rw [Nat.choose_eq_zero_of_lt hlt2, Nat.cast_zero, mul_zero]
  · have hNat : (j + 1) * n.choose (j + 1) = (n - j) * n.choose j := by
      have hPos : 0 < j.factorial * (n - (j + 1)).factorial :=
        Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (n - (j + 1)))
      apply Nat.eq_of_mul_eq_mul_right hPos
      have h1 := Nat.choose_mul_factorial_mul_factorial hle
      have h2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ n by omega)
      have hSub : n - j = (n - (j + 1)) + 1 := by omega
      calc (j + 1) * n.choose (j + 1) * (j.factorial * (n - (j + 1)).factorial)
          = n.choose (j + 1) * ((j + 1) * j.factorial) * (n - (j + 1)).factorial := by ring
        _ = n.choose (j + 1) * (j + 1).factorial * (n - (j + 1)).factorial := by
              rw [← Nat.factorial_succ]
        _ = n.factorial := h1
        _ = n.choose j * j.factorial * (n - j).factorial := h2.symm
        _ = n.choose j * j.factorial * ((n - (j + 1) + 1) * (n - (j + 1)).factorial) := by
              rw [hSub, Nat.factorial_succ]
        _ = (n - j) * n.choose j * (j.factorial * (n - (j + 1)).factorial) := by
              rw [← hSub]; ring
    have hZ := congrArg (Nat.cast : ℕ → ℤ) hNat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at hZ
    exact hZ

private lemma mul_sub_one_choose_intCast {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (m : ℤ) * ((m - 1).choose k : ℤ) = ((m : ℤ) - (k : ℤ)) * (m.choose k : ℤ) := by
  rcases m with _ | m'
  · omega
  · have hStep := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq m' k)
    rw [Nat.cast_mul, Nat.cast_mul] at hStep
    rw [Nat.add_sub_cancel, hStep, mul_comm _ ((k + 1 : ℕ) : ℤ),
      succ_mul_choose_succ_intCast (m' + 1) k]

private lemma succ_mul_add_choose_succ_intCast (m k : ℕ) :
    ((k + 1 : ℕ) : ℤ) * ((m + k).choose (k + 1) : ℤ) = (m : ℤ) * ((m + k).choose k : ℤ) := by
  rw [succ_mul_choose_succ_intCast (m + k) k]
  push_cast
  ring

private lemma succ_mul_succ_add_choose_intCast (m k : ℕ) :
    ((m + 1 : ℕ) : ℤ) * ((m + 1 + k).choose k : ℤ) =
      ((m + k + 1 : ℕ) : ℤ) * ((m + k).choose k : ℤ) := by
  have h1 := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq (m + k) k)
  rw [Nat.cast_mul, Nat.cast_mul, mul_comm _ ((k + 1 : ℕ) : ℤ),
    show m + k + 1 = (m + 1) + k by omega, succ_mul_add_choose_succ_intCast (m + 1) k] at h1
  simpa [show m + 1 + k = m + k + 1 by omega] using h1.symm

private lemma mul_sub_one_choose_mul_add_choose_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    n * (n - 1).choose k * (n + k).choose k =
      (2 * k + 1) * (n + k).choose (2 * k + 1) * (2 * k).choose k := by
  rcases lt_or_ge (n - 1) k with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt, mul_zero, zero_mul,
      Nat.choose_eq_zero_of_lt (show n + k < 2 * k + 1 by omega), mul_zero, zero_mul]
  · have hPos : 0 < k.factorial * k.factorial * (n - 1 - k).factorial :=
      Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k))
        (Nat.factorial_pos (n - 1 - k))
    apply Nat.eq_of_mul_eq_mul_right hPos
    have h1 : (n - 1).choose k * k.factorial * (n - 1 - k).factorial = (n - 1).factorial :=
      Nat.choose_mul_factorial_mul_factorial hle
    have h2 : n * (n - 1).factorial = n.factorial := by
      rcases n with _ | n'
      · omega
      · simpa using (Nat.factorial_succ n').symm
    have h3 : (n + k).choose k * k.factorial * n.factorial = (n + k).factorial := by
      simpa [Nat.add_sub_cancel] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
    have h4 : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
      simpa [show 2 * k - k = k by omega] using
        Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    have h5 : (n + k).choose (2 * k + 1) * (2 * k + 1).factorial * (n - 1 - k).factorial =
        (n + k).factorial := by
      simpa [show n + k - (2 * k + 1) = n - 1 - k by omega] using
        Nat.choose_mul_factorial_mul_factorial (show 2 * k + 1 ≤ n + k by omega)
    calc n * (n - 1).choose k * (n + k).choose k *
            (k.factorial * k.factorial * (n - 1 - k).factorial)
        = (n + k).choose k * k.factorial *
            (n * ((n - 1).choose k * k.factorial * (n - 1 - k).factorial)) := by ring
      _ = (n + k).choose k * k.factorial * n.factorial := by rw [h1, h2]
      _ = (n + k).factorial := h3
      _ = (n + k).choose (2 * k + 1) * (2 * k + 1).factorial * (n - 1 - k).factorial := h5.symm
      _ = (n + k).choose (2 * k + 1) * ((2 * k + 1) * (2 * k).factorial) *
            (n - 1 - k).factorial := by rw [Nat.factorial_succ]
      _ = (n + k).choose (2 * k + 1) *
            ((2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial)) *
            (n - 1 - k).factorial := by rw [h4]
      _ = (2 * k + 1) * (n + k).choose (2 * k + 1) * (2 * k).choose k *
            (k.factorial * k.factorial * (n - 1 - k).factorial) := by ring

/-! ### 4. Z.-W. Sun's Apéry Polynomial Identity (`\label{fangc16}`) and Congruence -/

private def sunCert (m k : ℕ) : ℤ :=
  (m : ℤ) ^ 2 * (((m - 1).choose k : ℤ) ^ 2) * (((m + k).choose k : ℤ) ^ 2)

private lemma sunCert_succ_sub (m k : ℕ) :
    sunCert (m + 1) k - sunCert m k =
      (2 * k + 1 : ℤ) * (2 * m + 1 : ℤ) * ((m.choose k : ℤ) ^ 2) *
        (((m + k).choose k : ℤ) ^ 2) := by
  rcases m with _ | m'
  · rcases k with _ | k'
    · simp [sunCert]
    · simp [sunCert, Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ k')]
  · dsimp only [sunCert]
    rw [show m' + 1 + 1 - 1 = m' + 1 by omega]
    have hL : (((m' + 1 + 1 : ℕ) : ℤ) ^ 2) * (((m' + 1).choose k : ℤ) ^ 2) *
          (((m' + 1 + 1 + k).choose k : ℤ) ^ 2) =
        (((m' + 1).choose k : ℤ) ^ 2) *
          ((((m' + 1 + 1 : ℕ) : ℤ) * ((m' + 1 + 1 + k).choose k : ℤ)) ^ 2) := by ring
    have hR : (((m' + 1 : ℕ) : ℤ) ^ 2) * (((m' + 1 - 1).choose k : ℤ) ^ 2) *
          (((m' + 1 + k).choose k : ℤ) ^ 2) =
        ((((m' + 1 : ℕ) : ℤ) * ((m' + 1 - 1).choose k : ℤ)) ^ 2) *
          (((m' + 1 + k).choose k : ℤ) ^ 2) := by ring
    rw [hL, hR, succ_mul_succ_add_choose_intCast (m' + 1) k,
      mul_sub_one_choose_intCast (Nat.succ_pos m') k]
    push_cast
    ring

private lemma sun_coeff_sum_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∑ m ∈ Finset.range n,
        (2 * m + 1 : ℤ) * ((m.choose k : ℤ) ^ 2) * (((m + k).choose k : ℤ) ^ 2) =
      (n : ℤ) * ((n - 1).choose k : ℤ) * ((n + k).choose k : ℤ) *
        ((n + k).choose (2 * k + 1) : ℤ) * ((2 * k).choose k : ℤ) := by
  have hTel : ∑ m ∈ Finset.range n, (sunCert (m + 1) k - sunCert m k) =
      sunCert n k - sunCert 0 k :=
    Finset.sum_range_sub (fun m ↦ sunCert m k) n
  have h0 : sunCert 0 k = 0 := by simp [sunCert]
  have hFactor : ∑ m ∈ Finset.range n, (sunCert (m + 1) k - sunCert m k) =
      (2 * k + 1 : ℤ) * ∑ m ∈ Finset.range n,
        (2 * m + 1 : ℤ) * ((m.choose k : ℤ) ^ 2) * (((m + k).choose k : ℤ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sunCert_succ_sub]
    ring
  rw [hFactor, h0, sub_zero] at hTel
  have hBinomZ : (n : ℤ) * ((n - 1).choose k : ℤ) * ((n + k).choose k : ℤ) =
      (2 * k + 1 : ℤ) * ((n + k).choose (2 * k + 1) : ℤ) * ((2 * k).choose k : ℤ) := by
    exact_mod_cast mul_sub_one_choose_mul_add_choose_eq hn k
  have hSunN : sunCert n k =
      (2 * k + 1 : ℤ) * ((n : ℤ) * ((n - 1).choose k : ℤ) * ((n + k).choose k : ℤ) *
        ((n + k).choose (2 * k + 1) : ℤ) * ((2 * k).choose k : ℤ)) := by
    calc sunCert n k
        = ((n : ℤ) * ((n - 1).choose k : ℤ) * ((n + k).choose k : ℤ)) *
            ((n : ℤ) * ((n - 1).choose k : ℤ) * ((n + k).choose k : ℤ)) := by
              dsimp only [sunCert]; ring
      _ = ((2 * k + 1 : ℤ) * ((n + k).choose (2 * k + 1) : ℤ) * ((2 * k).choose k : ℤ)) *
            ((n : ℤ) * ((n - 1).choose k : ℤ) * ((n + k).choose k : ℤ)) := by
              rw [← hBinomZ]
      _ = (2 * k + 1 : ℤ) * ((n : ℤ) * ((n - 1).choose k : ℤ) * ((n + k).choose k : ℤ) *
            ((n + k).choose (2 * k + 1) : ℤ) * ((2 * k).choose k : ℤ)) := by ring
  rw [hSunN] at hTel
  exact mul_left_cancel₀ (by positivity : (2 * k + 1 : ℤ) ≠ 0) hTel

/-- Cleared integer form of Z.-W. Sun's Apéry polynomial summation identity: for every $n \ge 1$
and $x \in \mathbb{Z}$,
$$\sum_{k=0}^{n-1} (2k + 1) A_k(x) =
  n \sum_{k=0}^{n-1} \binom{n-1}{k} \binom{n+k}{k} \binom{n+k}{2k+1} \binom{2k}{k} x^k.$$ -/
theorem sum_aperyPoly_eval_eq {n : ℕ} (hn : 1 ≤ n) (x : ℤ) :
    ∑ k ∈ Finset.range n, (2 * k + 1 : ℤ) * (aperyPoly k).eval x =
      (n : ℤ) * ∑ k ∈ Finset.range n,
        ((n - 1).choose k : ℤ) * ((n + k).choose k : ℤ) *
          ((n + k).choose (2 * k + 1) : ℤ) * ((2 * k).choose k : ℤ) * x ^ k := by
  have hExtend : ∀ m ∈ Finset.range n,
      (aperyPoly m).eval x =
        ∑ j ∈ Finset.range n,
          ((m.choose j : ℤ) ^ 2) * (((m + j).choose j : ℤ) ^ 2) * x ^ j := by
    intro m hm
    have hmLe : m + 1 ≤ n := by have := Finset.mem_range.mp hm; omega
    rw [aperyPoly_eval]
    refine Finset.sum_subset (Finset.range_mono hmLe) fun j _ hjNot ↦ ?_
    have hjGt : m < j := by simp only [Finset.mem_range, not_lt] at hjNot; omega
    simp [Nat.choose_eq_zero_of_lt hjGt]
  calc ∑ m ∈ Finset.range n, (2 * m + 1 : ℤ) * (aperyPoly m).eval x
      = ∑ m ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (2 * m + 1 : ℤ) * ((m.choose j : ℤ) ^ 2) *
            (((m + j).choose j : ℤ) ^ 2) * x ^ j := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [hExtend m hm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j ∈ Finset.range n,
          (∑ m ∈ Finset.range n,
            (2 * m + 1 : ℤ) * ((m.choose j : ℤ) ^ 2) * (((m + j).choose j : ℤ) ^ 2)) * x ^ j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = (n : ℤ) * ∑ j ∈ Finset.range n,
          ((n - 1).choose j : ℤ) * ((n + j).choose j : ℤ) *
            ((n + j).choose (2 * j + 1) : ℤ) * ((2 * j).choose j : ℤ) * x ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sun_coeff_sum_eq hn j]
          ring

/-- First equality of Z.-W. Sun's Apéry polynomial identity over $\mathbb{Q}$: for $n \ge 1$ and
$x \in \mathbb{Q}$,
$$\frac{1}{n} \sum_{k=0}^{n-1} (2k + 1) A_k(x) =
  \sum_{k=0}^{n-1} \binom{n-1}{k} \binom{n+k}{k} \binom{n+k}{2k+1} \binom{2k}{k} x^k.$$ -/
theorem one_div_mul_sum_aperyPoly_aeval_eq {n : ℕ} (hn : 1 ≤ n) (x : ℚ) :
    (1 / (n : ℚ)) * ∑ k ∈ Finset.range n,
        ((2 * k + 1 : ℕ) : ℚ) * Polynomial.aeval x (aperyPoly k) =
      ∑ k ∈ Finset.range n,
        ((n - 1).choose k : ℚ) * ((n + k).choose k : ℚ) *
          ((n + k).choose (2 * k + 1) : ℚ) * ((2 * k).choose k : ℚ) * x ^ k := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hExtend : ∀ m ∈ Finset.range n,
      Polynomial.aeval x (aperyPoly m) =
        ∑ j ∈ Finset.range n,
          ((m.choose j : ℚ) ^ 2) * (((m + j).choose j : ℚ) ^ 2) * x ^ j := by
    intro m hm
    have hmLe : m + 1 ≤ n := by have := Finset.mem_range.mp hm; omega
    rw [aperyPoly_aeval]
    refine Finset.sum_subset (Finset.range_mono hmLe) fun j _ hjNot ↦ ?_
    have hjGt : m < j := by simp only [Finset.mem_range, not_lt] at hjNot; omega
    simp [Nat.choose_eq_zero_of_lt hjGt]
  have hSumEq : ∑ m ∈ Finset.range n,
        ((2 * m + 1 : ℕ) : ℚ) * Polynomial.aeval x (aperyPoly m) =
      (n : ℚ) * ∑ j ∈ Finset.range n,
        ((n - 1).choose j : ℚ) * ((n + j).choose j : ℚ) *
          ((n + j).choose (2 * j + 1) : ℚ) * ((2 * j).choose j : ℚ) * x ^ j := by
    calc ∑ m ∈ Finset.range n, ((2 * m + 1 : ℕ) : ℚ) * Polynomial.aeval x (aperyPoly m)
        = ∑ m ∈ Finset.range n, ∑ j ∈ Finset.range n,
            ((2 * m + 1 : ℕ) : ℚ) * ((m.choose j : ℚ) ^ 2) *
              (((m + j).choose j : ℚ) ^ 2) * x ^ j := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [hExtend m hm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j ∈ Finset.range n,
            (∑ m ∈ Finset.range n,
              ((2 * m + 1 : ℕ) : ℚ) * ((m.choose j : ℚ) ^ 2) *
                (((m + j).choose j : ℚ) ^ 2)) * x ^ j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ = (n : ℚ) * ∑ j ∈ Finset.range n,
            ((n - 1).choose j : ℚ) * ((n + j).choose j : ℚ) *
              ((n + j).choose (2 * j + 1) : ℚ) * ((2 * j).choose j : ℚ) * x ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hCoeffQ : ∑ m ∈ Finset.range n,
                  ((2 * m + 1 : ℕ) : ℚ) * ((m.choose j : ℚ) ^ 2) *
                    (((m + j).choose j : ℚ) ^ 2) =
                (n : ℚ) * ((n - 1).choose j : ℚ) * ((n + j).choose j : ℚ) *
                  ((n + j).choose (2 * j + 1) : ℚ) * ((2 * j).choose j : ℚ) := by
              have hZ := congrArg (Int.cast : ℤ → ℚ) (sun_coeff_sum_eq hn j)
              simpa [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast]
                using hZ
            rw [hCoeffQ]
            ring
  rw [hSumEq]
  field_simp [hn0]

/-- Second equality of Z.-W. Sun's Apéry polynomial identity over $\mathbb{Q}$: for $n \ge 1$ and
$x \in \mathbb{Q}$,
$$\frac{1}{n} \sum_{k=0}^{n-1} (2k + 1) A_k(x) =
  \sum_{k=0}^{n-1} \frac{n}{2k + 1} \binom{n-1}{k}^2 \binom{n+k}{k}^2 x^k.$$ -/
theorem one_div_mul_sum_aperyPoly_aeval_eq_div {n : ℕ} (hn : 1 ≤ n) (x : ℚ) :
    (1 / (n : ℚ)) * ∑ k ∈ Finset.range n,
        ((2 * k + 1 : ℕ) : ℚ) * Polynomial.aeval x (aperyPoly k) =
      ∑ k ∈ Finset.range n,
        ((n : ℚ) / (2 * k + 1 : ℚ)) * (((n - 1).choose k : ℚ) ^ 2) *
          (((n + k).choose k : ℚ) ^ 2) * x ^ k := by
  rw [one_div_mul_sum_aperyPoly_aeval_eq hn x]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk0 : (2 * k + 1 : ℚ) ≠ 0 := by positivity
  have hBinomQ : (n : ℚ) * ((n - 1).choose k : ℚ) * ((n + k).choose k : ℚ) =
      (2 * k + 1 : ℚ) * ((n + k).choose (2 * k + 1) : ℚ) * ((2 * k).choose k : ℚ) := by
    exact_mod_cast mul_sub_one_choose_mul_add_choose_eq hn k
  apply mul_left_cancel₀ hk0
  have hRHS : (2 * k + 1 : ℚ) * (((n : ℚ) / (2 * k + 1 : ℚ)) *
        (((n - 1).choose k : ℚ) ^ 2) * (((n + k).choose k : ℚ) ^ 2) * x ^ k) =
      ((n : ℚ) * ((n - 1).choose k : ℚ) * ((n + k).choose k : ℚ)) *
        (((n - 1).choose k : ℚ) * ((n + k).choose k : ℚ) * x ^ k) := by
    field_simp [hk0]
  rw [hRHS, hBinomQ]
  ring

/-- Specialization of Z.-W. Sun's cleared identity at $x = 1$ for Apéry numbers:
$$\sum_{k=0}^{n-1} (2k + 1) A_k =
  n \sum_{k=0}^{n-1} \binom{n-1}{k} \binom{n+k}{k} \binom{n+k}{2k+1} \binom{2k}{k}.$$ -/
theorem sum_two_mul_add_one_mul_aperyNumber_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, (2 * k + 1 : ℤ) * (aperyNumber k : ℤ) =
      (n : ℤ) * ∑ k ∈ Finset.range n,
        ((n - 1).choose k : ℤ) * ((n + k).choose k : ℤ) *
          ((n + k).choose (2 * k + 1) : ℤ) * ((2 * k).choose k : ℤ) := by
  simpa using sum_aperyPoly_eval_eq hn 1

/-- Specialization of Z.-W. Sun's rational identity at $x = 1$ for Apéry numbers:
$$\frac{1}{n} \sum_{k=0}^{n-1} (2k + 1) A_k =
  \sum_{k=0}^{n-1} \frac{n}{2k + 1} \binom{n-1}{k}^2 \binom{n+k}{k}^2.$$ -/
theorem one_div_mul_sum_aperyNumber_eq_div {n : ℕ} (hn : 1 ≤ n) :
    (1 / (n : ℚ)) * ∑ k ∈ Finset.range n, ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ) =
      ∑ k ∈ Finset.range n,
        ((n : ℚ) / (2 * k + 1 : ℚ)) * (((n - 1).choose k : ℚ) ^ 2) *
          (((n + k).choose k : ℚ) ^ 2) := by
  simpa using one_div_mul_sum_aperyPoly_aeval_eq_div hn 1

/-- Z.-W. Sun's divisibility congruence for Apéry polynomials: for every $n \ge 1$ and
$x \in \mathbb{Z}$, $\sum_{k=0}^{n-1} (2k + 1) A_k(x) \equiv 0 \pmod{n}$. -/
theorem sum_two_mul_add_one_mul_aperyPoly_modEq_zero {n : ℕ} (hn : 1 ≤ n) (x : ℤ) :
    (∑ k ∈ Finset.range n, (2 * k + 1 : ℤ) * (aperyPoly k).eval x) ≡ 0 [ZMOD (n : ℤ)] := by
  rw [sum_aperyPoly_eval_eq hn x, Int.modEq_zero_iff_dvd]
  exact dvd_mul_right (n : ℤ) _

/-- Z.-W. Sun's divisibility congruence for Apéry numbers: for every $n \ge 1$,
$\sum_{k=0}^{n-1} (2k + 1) A_k \equiv 0 \pmod{n}$. -/
theorem sum_two_mul_add_one_mul_aperyNumber_modEq_zero {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, (2 * k + 1 : ℤ) * (aperyNumber k : ℤ)) ≡ 0 [ZMOD (n : ℤ)] := by
  simpa using sum_two_mul_add_one_mul_aperyPoly_modEq_zero hn 1

/-! ### 5. Guo and Zeng's Cubic-Weighted Apéry Identity (`\label{fangc32}`) and $n^3$-Congruence -/

private def guoZengCert (m k : ℕ) : ℤ :=
  (m : ℤ) ^ 2 * ((m + k).choose k : ℤ) * (((m - 1).choose k : ℤ) ^ 2) *
    (2 * (m : ℤ) * ((m + k).choose (k + 1) : ℤ) - ((m + k).choose k : ℤ))

private lemma mul_guoZengCert_eq (m k : ℕ) :
    ((k + 1 : ℕ) : ℤ) * guoZengCert m k =
      (m : ℤ) ^ 2 * (((m - 1).choose k : ℤ) ^ 2) * (((m + k).choose k : ℤ) ^ 2) *
        (2 * (m : ℤ) ^ 2 - ((k + 1 : ℕ) : ℤ)) := by
  dsimp only [guoZengCert]
  have hStep := succ_mul_add_choose_succ_intCast m k
  calc ((k + 1 : ℕ) : ℤ) *
        ((m : ℤ) ^ 2 * ((m + k).choose k : ℤ) * (((m - 1).choose k : ℤ) ^ 2) *
          (2 * (m : ℤ) * ((m + k).choose (k + 1) : ℤ) - ((m + k).choose k : ℤ)))
      = (m : ℤ) ^ 2 * ((m + k).choose k : ℤ) * (((m - 1).choose k : ℤ) ^ 2) *
          (2 * (m : ℤ) * (((k + 1 : ℕ) : ℤ) * ((m + k).choose (k + 1) : ℤ)) -
            ((k + 1 : ℕ) : ℤ) * ((m + k).choose k : ℤ)) := by ring
    _ = (m : ℤ) ^ 2 * ((m + k).choose k : ℤ) * (((m - 1).choose k : ℤ) ^ 2) *
          (2 * (m : ℤ) * ((m : ℤ) * ((m + k).choose k : ℤ)) -
            ((k + 1 : ℕ) : ℤ) * ((m + k).choose k : ℤ)) := by rw [hStep]
    _ = (m : ℤ) ^ 2 * (((m - 1).choose k : ℤ) ^ 2) * (((m + k).choose k : ℤ) ^ 2) *
          (2 * (m : ℤ) ^ 2 - ((k + 1 : ℕ) : ℤ)) := by ring

private lemma guoZengCert_succ_sub {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    guoZengCert (m + 1) k - guoZengCert m k =
      (2 * m + 1 : ℤ) ^ 3 * ((m.choose k : ℤ) ^ 2) * (((m + k).choose k : ℤ) ^ 2) := by
  have hk0 : ((k + 1 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  apply mul_left_cancel₀ hk0
  rw [mul_sub, mul_guoZengCert_eq (m + 1) k, mul_guoZengCert_eq m k, Nat.add_sub_cancel]
  have hL : (((m + 1 : ℕ) : ℤ) ^ 2) * ((m.choose k : ℤ) ^ 2) *
        (((m + 1 + k).choose k : ℤ) ^ 2) =
      ((m.choose k : ℤ) ^ 2) *
        ((((m + 1 : ℕ) : ℤ) * ((m + 1 + k).choose k : ℤ)) ^ 2) := by ring
  have hR : ((m : ℤ) ^ 2) * (((m - 1).choose k : ℤ) ^ 2) * (((m + k).choose k : ℤ) ^ 2) =
      (((m : ℤ) * ((m - 1).choose k : ℤ)) ^ 2) * (((m + k).choose k : ℤ) ^ 2) := by ring
  rw [hL, hR, succ_mul_succ_add_choose_intCast m k, mul_sub_one_choose_intCast hm k]
  push_cast
  ring

private lemma guoZeng_coeff_sum_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∑ m ∈ Finset.range n,
        (2 * m + 1 : ℤ) ^ 3 * ((m.choose k : ℤ) ^ 2) * (((m + k).choose k : ℤ) ^ 2) =
      guoZengCert n k := by
  rcases n with _ | n'
  · omega
  · rw [Finset.sum_range_succ']
    have hTel : ∑ j ∈ Finset.range n',
          (2 * (j + 1 : ℕ) + 1 : ℤ) ^ 3 * (((j + 1).choose k : ℤ) ^ 2) *
            (((j + 1 + k).choose k : ℤ) ^ 2) =
        guoZengCert (n' + 1) k - guoZengCert 1 k := by
      have hSub := Finset.sum_range_sub (fun j ↦ guoZengCert (j + 1) k) n'
      rw [← hSub]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa [Nat.cast_add, Nat.cast_one] using (guoZengCert_succ_sub (Nat.succ_pos j) k).symm
    have hBase : guoZengCert 1 k =
        (2 * (0 : ℕ) + 1 : ℤ) ^ 3 * (((0 : ℕ).choose k : ℤ) ^ 2) *
          (((0 + k).choose k : ℤ) ^ 2) := by
      rcases k with _ | k'
      · simp [guoZengCert]
      · simp [guoZengCert]
    rw [hTel, hBase]
    ring

/-- Integer form of Guo and Zeng's cubic-weighted Apéry identity: for every $n \ge 1$,
$$\sum_{k=0}^{n-1} (2k + 1)^3 A_k =
  n^2 \sum_{k=0}^{n-1} \binom{n+k}{k} \binom{n-1}{k}^2
    \!\left(2n \binom{n+k}{k+1} - \binom{n+k}{k}\right).$$ -/
theorem sum_cube_mul_aperyNumber_intCast_eq {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, (2 * k + 1 : ℤ) ^ 3 * (aperyNumber k : ℤ)) =
      (n : ℤ) ^ 2 * ∑ k ∈ Finset.range n,
        ((n + k).choose k : ℤ) * (((n - 1).choose k : ℤ) ^ 2) *
          (2 * (n : ℤ) * ((n + k).choose (k + 1) : ℤ) - ((n + k).choose k : ℤ)) := by
  have hExtend : ∀ m ∈ Finset.range n,
      (aperyNumber m : ℤ) =
        ∑ k ∈ Finset.range n, ((m.choose k : ℤ) ^ 2) * (((m + k).choose k : ℤ) ^ 2) := by
    intro m hm
    have hmLe : m + 1 ≤ n := by have := Finset.mem_range.mp hm; omega
    rw [aperyNumber_def, Nat.cast_sum]
    simp only [Nat.cast_mul, Nat.cast_pow]
    refine Finset.sum_subset (Finset.range_mono hmLe) fun k _ hkNot ↦ ?_
    have hkGt : m < k := by simp only [Finset.mem_range, not_lt] at hkNot; omega
    simp [Nat.choose_eq_zero_of_lt hkGt]
  calc ∑ m ∈ Finset.range n, (2 * m + 1 : ℤ) ^ 3 * (aperyNumber m : ℤ)
      = ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range n,
          (2 * m + 1 : ℤ) ^ 3 * ((m.choose k : ℤ) ^ 2) * (((m + k).choose k : ℤ) ^ 2) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [hExtend m hm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k ∈ Finset.range n, guoZengCert n k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ guoZeng_coeff_sum_eq hn k
    _ = (n : ℤ) ^ 2 * ∑ k ∈ Finset.range n,
          ((n + k).choose k : ℤ) * (((n - 1).choose k : ℤ) ^ 2) *
            (2 * (n : ℤ) * ((n + k).choose (k + 1) : ℤ) - ((n + k).choose k : ℤ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [guoZengCert]; ring

/-- First equality of Guo and Zeng's cubic-weighted Apéry identity over $\mathbb{Q}$: for every
$n \ge 1$,
$$\sum_{k=0}^{n-1} (2k + 1)^3 A_k =
  n^2 \sum_{k=0}^{n-1} \binom{n+k}{k} \binom{n-1}{k}^2
    \!\left(2n \binom{n+k}{k+1} - \binom{n+k}{k}\right).$$ -/
theorem sum_cube_mul_aperyNumber_eq {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, ((2 * k + 1 : ℕ) : ℚ) ^ 3 * (aperyNumber k : ℚ)) =
      (n : ℚ) ^ 2 * ∑ k ∈ Finset.range n,
        ((n + k).choose k : ℚ) * (((n - 1).choose k : ℚ) ^ 2) *
          (2 * (n : ℚ) * ((n + k).choose (k + 1) : ℚ) - ((n + k).choose k : ℚ)) := by
  have hQ := congrArg (Int.cast : ℤ → ℚ) (sum_cube_mul_aperyNumber_intCast_eq hn)
  simpa [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast]
    using hQ

/-- Second equality of Guo and Zeng's cubic-weighted Apéry identity over $\mathbb{Q}$: for every
$n \ge 1$,
$$\sum_{k=0}^{n-1} (2k + 1)^3 A_k =
  n^2 \sum_{k=0}^{n-1} \binom{n+k}{k}^2 \binom{n-1}{k}^2 \!\left(\frac{2n^2}{k + 1} - 1\right).$$ -/
theorem sum_cube_mul_aperyNumber_eq_div {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, ((2 * k + 1 : ℕ) : ℚ) ^ 3 * (aperyNumber k : ℚ)) =
      (n : ℚ) ^ 2 * ∑ k ∈ Finset.range n,
        (((n + k).choose k : ℚ) ^ 2) * (((n - 1).choose k : ℚ) ^ 2) *
          (2 * (n : ℚ) ^ 2 / ((k + 1 : ℕ) : ℚ) - 1) := by
  rw [sum_cube_mul_aperyNumber_eq hn]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hAbsorb : ((k + 1 : ℕ) : ℚ) * ((n + k).choose (k + 1) : ℚ) =
      (n : ℚ) * ((n + k).choose k : ℚ) := by
    exact_mod_cast succ_mul_add_choose_succ_intCast n k
  apply mul_left_cancel₀ hk0
  calc ((k + 1 : ℕ) : ℚ) * (((n + k).choose k : ℚ) * (((n - 1).choose k : ℚ) ^ 2) *
        (2 * (n : ℚ) * ((n + k).choose (k + 1) : ℚ) - ((n + k).choose k : ℚ)))
      = ((n + k).choose k : ℚ) * (((n - 1).choose k : ℚ) ^ 2) *
          (2 * (n : ℚ) * (((k + 1 : ℕ) : ℚ) * ((n + k).choose (k + 1) : ℚ)) -
            ((k + 1 : ℕ) : ℚ) * ((n + k).choose k : ℚ)) := by ring
    _ = ((n + k).choose k : ℚ) * (((n - 1).choose k : ℚ) ^ 2) *
          (2 * (n : ℚ) * ((n : ℚ) * ((n + k).choose k : ℚ)) -
            ((k + 1 : ℕ) : ℚ) * ((n + k).choose k : ℚ)) := by rw [hAbsorb]
    _ = ((k + 1 : ℕ) : ℚ) * ((((n + k).choose k : ℚ) ^ 2) * (((n - 1).choose k : ℚ) ^ 2) *
          (2 * (n : ℚ) ^ 2 / ((k + 1 : ℕ) : ℚ) - 1)) := by
          field_simp [hk0]

private def prodSqTerm (N k : ℕ) : ℚ :=
  (∏ j ∈ Finset.range k, (1 - (N : ℚ) ^ 2 * (((j + 1 : ℕ) : ℚ) ^ 2)⁻¹)) ^ 2

private lemma prodSqTerm_eq_choose_sq {N k : ℕ} (hk : k < N) :
    prodSqTerm N k = ((((N + k).choose k) ^ 2 * ((N - 1).choose k) ^ 2 : ℕ) : ℚ) := by
  have hProd : (((N + k).choose k : ℕ) : ℚ) * (((N - 1).choose k : ℕ) : ℚ) =
      (-1 : ℚ) ^ k * ∏ j ∈ Finset.range k, (1 - (N : ℚ) ^ 2 * (((j + 1 : ℕ) : ℚ) ^ 2)⁻¹) := by
    rw [choose_add_eq_prod_range N k, choose_sub_one_eq_neg_one_pow_mul_prod hk,
      mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  have hSq := congrArg (fun z : ℚ ↦ z ^ 2) hProd
  rw [mul_pow ((-1 : ℚ) ^ k), ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul]
    at hSq
  rw [prodSqTerm, ← hSq]
  push_cast
  ring

private lemma prodSqTerm_mul_eq {p : ℕ} (hp : p.Prime) (M k : ℕ) :
    prodSqTerm (p * M) k =
      prodSqTerm M (k / p) *
        (∏ j ∈ (Finset.range k).filter (fun j ↦ ¬ p ∣ j + 1),
          (1 - ((p * M : ℕ) : ℚ) ^ 2 * (((j + 1 : ℕ) : ℚ) ^ 2)⁻¹)) ^ 2 := by
  induction k with
  | zero =>
    simp [prodSqTerm]
  | succ k ih =>
    have hStepL : prodSqTerm (p * M) (k + 1) =
        prodSqTerm (p * M) k *
          (1 - ((p * M : ℕ) : ℚ) ^ 2 * (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹) ^ 2 := by
      simp only [prodSqTerm, Finset.prod_range_succ, mul_pow]
    rw [hStepL, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases hDvd : p ∣ k + 1
    · obtain ⟨q, hq⟩ := hDvd
      rcases q with _ | q'
      · omega
      · have hDivSucc : (k + 1) / p = q' + 1 := by
          rw [hq, Nat.mul_div_right _ hp.pos]
        have hkEq : k = (p - 1) + p * q' := by
          have hp1 : 1 ≤ p := hp.one_lt.le
          have hMul : p * (q' + 1) = p + p * q' := by ring
          omega
        have hDivK : k / p = q' := by
          rw [hkEq, Nat.add_mul_div_left _ _ hp.pos,
            Nat.div_eq_zero_iff.mpr (Or.inr (Nat.sub_lt hp.pos one_pos)), zero_add]
        have hk1Eq : k + 1 = p * (k / p + 1) := by rw [hq, hDivK]
        have hFactorEq :
            (1 - ((p * M : ℕ) : ℚ) ^ 2 * (((k + 1 : ℕ) : ℚ) ^ 2)⁻¹) ^ 2 =
              (1 - (M : ℚ) ^ 2 * (((k / p + 1 : ℕ) : ℚ) ^ 2)⁻¹) ^ 2 := by
          have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have hqQ : ((k / p + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          rw [hk1Eq]
          push_cast
          field_simp [hpQ, hqQ]
        have hStepR : prodSqTerm M (q' + 1) =
            prodSqTerm M q' * (1 - (M : ℚ) ^ 2 * (((q' + 1 : ℕ) : ℚ) ^ 2)⁻¹) ^ 2 := by
          simp only [prodSqTerm, Finset.prod_range_succ, mul_pow]
        have hNot : ¬ ¬ p ∣ k + 1 := not_not.mpr ⟨q' + 1, hq⟩
        simp only [hNot, ↓reduceIte, hDivSucc, hStepR]
        rw [hFactorEq, hDivK]
        ring
    · have hDivEq : (k + 1) / p = k / p := by
        have hDivMod : p * (k / p) + k % p = k := Nat.div_add_mod k p
        have hModLt : k % p < p := Nat.mod_lt k hp.pos
        have hNeP : k % p + 1 ≠ p := fun hEqP ↦ by
          apply hDvd
          refine ⟨k / p + 1, ?_⟩
          have hMul : p * (k / p + 1) = p * (k / p) + p := by ring
          omega
        have hRemLt : k % p + 1 < p := by omega
        have hk1Decomp : k + 1 = (k % p + 1) + p * (k / p) := by omega
        rw [hk1Decomp, Nat.add_mul_div_left _ _ hp.pos,
          Nat.div_eq_zero_iff.mpr (Or.inr hRemLt), zero_add]
      have hkNotMem : k ∉ (Finset.range k).filter (fun j ↦ ¬ p ∣ j + 1) := by
        simp [Finset.mem_filter]
      simp only [hDvd, not_false_eq_true, ↓reduceIte, hDivEq, Finset.prod_insert hkNotMem]
      ring

private lemma modEq_choose_sq_mul_prime_pow {p r m k : ℕ} (hp : p.Prime)
    (hk : k < p ^ (r + 1) * m) :
    (((p ^ (r + 1) * m + k).choose k) ^ 2 * ((p ^ (r + 1) * m - 1).choose k) ^ 2 : ℤ) ≡
      (((p ^ r * m + k / p).choose (k / p)) ^ 2 *
        ((p ^ r * m - 1).choose (k / p)) ^ 2 : ℤ) [ZMOD ((p : ℤ) ^ (2 * r + 2))] := by
  have hkDivLt : k / p < p ^ r * m := by
    rw [Nat.div_lt_iff_lt_mul hp.pos]
    simpa [pow_succ', mul_assoc, mul_left_comm, mul_comm] using hk
  rw [← Nat.cast_pow, ← Rat.qModEq_intCast_iff]
  have hCastL :
      (((((p ^ (r + 1) * m + k).choose k) ^ 2 *
        ((p ^ (r + 1) * m - 1).choose k) ^ 2 : ℤ) : ℚ)) =
        prodSqTerm (p ^ (r + 1) * m) k := by
    rw [prodSqTerm_eq_choose_sq hk]
    push_cast
    rfl
  have hCastR :
      (((((p ^ r * m + k / p).choose (k / p)) ^ 2 *
        ((p ^ r * m - 1).choose (k / p)) ^ 2 : ℤ) : ℚ)) =
        prodSqTerm (p ^ r * m) (k / p) := by
    rw [prodSqTerm_eq_choose_sq hkDivLt]
    push_cast
    rfl
  rw [hCastL, hCastR, show p ^ (r + 1) * m = p * (p ^ r * m) by rw [pow_succ']; ring,
    prodSqTerm_mul_eq hp (p ^ r * m) k]
  set s := (Finset.range k).filter (fun j ↦ ¬ p ∣ j + 1)
  set g : ℕ → ℚ := fun j ↦
    1 - ((p * (p ^ r * m) : ℕ) : ℚ) ^ 2 * (((j + 1 : ℕ) : ℚ) ^ 2)⁻¹
  have hgMod : ∀ j ∈ s, Rat.QModEq (p ^ (2 * r + 2)) (g j) 1 := by
    intro j hj
    have hNotDvd : ¬ p ∣ j + 1 := (Finset.mem_filter.mp hj).2
    have hCop : ((j + 1) ^ 2).Coprime p :=
      ((hp.coprime_iff_not_dvd.mpr hNotDvd).symm).pow_left 2
    have hxInt : Rat.IsModIntegral p (-(((m ^ 2 : ℕ) : ℚ) / (((j + 1) ^ 2 : ℕ) : ℚ))) :=
      ((Rat.isModIntegral_natCast p (m ^ 2)).div_natCast
        (pow_ne_zero 2 (Nat.succ_ne_zero j)) hCop).neg
    have hZero := Rat.qModEq_mul_prime_pow_zero hxInt (le_refl (2 * r + 2))
    have hAdd := (Rat.QModEq.refl (p ^ (2 * r + 2)) (1 : ℚ)).add hZero
    refine hAdd.congr ?_ (add_zero 1)
    dsimp only [g]
    rw [show 2 * r + 2 = 2 * (r + 1) by omega, pow_mul (p : ℚ) 2 (r + 1),
      show (p : ℚ) ^ 2 = ((p ^ 2 : ℕ) : ℚ) by push_cast; rfl]
    push_cast
    ring
  have hgInt : ∀ j ∈ s, Rat.IsModIntegral (p ^ (2 * r + 2)) (g j) := fun j hj ↦
    (hgMod j hj).isModIntegral_left (Rat.isModIntegral_one _)
  have hProdMod : Rat.QModEq (p ^ (2 * r + 2)) (∏ j ∈ s, g j) 1 :=
    (Rat.QModEq.prod s hgInt hgMod).congr rfl Finset.prod_const_one
  have hProdInt : Rat.IsModIntegral (p ^ (2 * r + 2)) (∏ j ∈ s, g j) :=
    hProdMod.isModIntegral_left (Rat.isModIntegral_one _)
  have hSqMod : Rat.QModEq (p ^ (2 * r + 2)) ((∏ j ∈ s, g j) ^ 2) 1 :=
    (hProdMod.pow hProdInt 2).congr rfl (one_pow 2)
  have hBaseInt : Rat.IsModIntegral (p ^ (2 * r + 2)) (prodSqTerm (p ^ r * m) (k / p)) := by
    rw [prodSqTerm_eq_choose_sq hkDivLt]
    exact Rat.isModIntegral_natCast _ _
  exact (hSqMod.mul_left hBaseInt).congr rfl (mul_one _)

private lemma sum_range_mul_div {p : ℕ} (hp : 0 < p) (L : ℕ) (g : ℕ → ℤ) :
    ∑ k ∈ Finset.range (p * L), g (k / p) = (p : ℤ) * ∑ l ∈ Finset.range L, g l := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    have hConst : ∀ i ∈ Finset.range p, g ((p * L + i) / p) = g L := by
      intro i hi
      have hiLt : i < p := Finset.mem_range.mp hi
      rw [add_comm (p * L) i, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_zero_iff.mpr (Or.inr hiLt), zero_add]
    rw [Finset.sum_congr rfl hConst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private def binomSqSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, ((n + k).choose k) ^ 2 * ((n - 1).choose k) ^ 2

private lemma pow_dvd_binomSqSum_pow_mul {p : ℕ} (hp : p.Prime) :
    ∀ (r m : ℕ), 1 ≤ m → p ^ r ∣ binomSqSum (p ^ r * m)
  | 0, m, _ => one_dvd _
  | r + 1, m, hm => by
    have hIH : ((p ^ r : ℕ) : ℤ) ∣ (binomSqSum (p ^ r * m) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_binomSqSum_pow_mul hp r m hm)
    have hSumMod : (binomSqSum (p ^ (r + 1) * m) : ℤ) ≡
        (p : ℤ) * (binomSqSum (p ^ r * m) : ℤ) [ZMOD ((p : ℤ) ^ (2 * r + 2))] := by
      have hL : (binomSqSum (p ^ (r + 1) * m) : ℤ) =
          ∑ k ∈ Finset.range (p ^ (r + 1) * m),
            (((p ^ (r + 1) * m + k).choose k) ^ 2 *
              ((p ^ (r + 1) * m - 1).choose k) ^ 2 : ℤ) := by
        simp [binomSqSum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      have hR : (p : ℤ) * (binomSqSum (p ^ r * m) : ℤ) =
          ∑ k ∈ Finset.range (p ^ (r + 1) * m),
            (((p ^ r * m + k / p).choose (k / p)) ^ 2 *
              ((p ^ r * m - 1).choose (k / p)) ^ 2 : ℤ) := by
        rw [show p ^ (r + 1) * m = p * (p ^ r * m) by rw [pow_succ']; ring,
          sum_range_mul_div hp.pos (p ^ r * m) (fun l ↦
            (((p ^ r * m + l).choose l) ^ 2 * ((p ^ r * m - 1).choose l) ^ 2 : ℤ))]
        simp [binomSqSum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      rw [hL, hR, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun k hk ↦
        Int.modEq_iff_dvd.mp (modEq_choose_sq_mul_prime_pow hp (Finset.mem_range.mp hk))
    have hModWeak : (binomSqSum (p ^ (r + 1) * m) : ℤ) ≡
        (p : ℤ) * (binomSqSum (p ^ r * m) : ℤ) [ZMOD ((p : ℤ) ^ (r + 1))] :=
      hSumMod.of_dvd (pow_dvd_pow (p : ℤ) (by omega))
    have hDvdR : (p : ℤ) ^ (r + 1) ∣ (p : ℤ) * (binomSqSum (p ^ r * m) : ℤ) := by
      rw [pow_succ']
      exact mul_dvd_mul_left (p : ℤ) (by simpa [Nat.cast_pow] using hIH)
    have hSubDvd : (p : ℤ) ^ (r + 1) ∣
        (p : ℤ) * (binomSqSum (p ^ r * m) : ℤ) - (binomSqSum (p ^ (r + 1) * m) : ℤ) :=
      Int.modEq_iff_dvd.mp hModWeak
    have hDvdL : (p : ℤ) ^ (r + 1) ∣ (binomSqSum (p ^ (r + 1) * m) : ℤ) := by
      simpa using dvd_sub hDvdR hSubDvd
    exact Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_pow] using hDvdL)

private lemma exists_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ d : ℕ, 1 ≤ d → ∃ r d' : ℕ, d = p ^ r * d' ∧ ¬ p ∣ d' := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd1
    by_cases hpd : p ∣ d
    · obtain ⟨q, rfl⟩ := hpd
      have hp2 : 2 ≤ p := hp.two_le
      have hq1 : 1 ≤ q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp at hd1
        · omega
      have hqLt : q < p * q := by nlinarith
      obtain ⟨r, d', hqEq, hNot⟩ := ih q hqLt hq1
      exact ⟨r + 1, d', by rw [hqEq, pow_succ']; ring, hNot⟩
    · exact ⟨0, d, by simp, hpd⟩

/-- Divisibility identity $n \mid \sum_{k=0}^{n-1} \binom{n+k}{k}^2 \binom{n-1}{k}^2$ for every
$n \ge 1$. -/
theorem dvd_sum_add_choose_sq_mul_sub_one_choose_sq {n : ℕ} (hn : 1 ≤ n) :
    n ∣ ∑ k ∈ Finset.range n, ((n + k).choose k) ^ 2 * ((n - 1).choose k) ^ 2 := by
  change n ∣ binomSqSum n
  suffices hAll : ∀ d : ℕ, 1 ≤ d → d ∣ n → d ∣ binomSqSum n from hAll n hn (dvd_refl n)
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd1 hdn
    rcases eq_or_lt_of_le hd1 with rfl | hd2
    · exact one_dvd _
    · set p := d.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpDvd : p ∣ d := Nat.minFac_dvd d
      obtain ⟨r, d', hdEq, hNotDvd⟩ := exists_pow_mul_not_dvd hp d (by omega)
      have hr0 : r ≠ 0 := by
        rintro rfl
        simp only [pow_zero, one_mul] at hdEq
        exact hNotDvd (hdEq ▸ hpDvd)
      have hprGe2 : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow hr0 p)
      have hd'1 : 1 ≤ d' := by
        rcases eq_or_ne d' 0 with rfl | hd'0
        · simp at hdEq; omega
        · omega
      have hd'Lt : d' < d := by nlinarith
      have hd'DvdN : d' ∣ n := dvd_trans ⟨p ^ r, by rw [hdEq, mul_comm]⟩ hdn
      have hd'DvdS : d' ∣ binomSqSum n := ih d' hd'Lt hd'1 hd'DvdN
      have hprDvdN : p ^ r ∣ n := dvd_trans ⟨d', hdEq⟩ hdn
      obtain ⟨m, hmEq⟩ := hprDvdN
      have hm1 : 1 ≤ m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp at hmEq; omega
        · omega
      have hprDvdS : p ^ r ∣ binomSqSum n := hmEq ▸ pow_dvd_binomSqSum_pow_mul hp r m hm1
      have hCop : (p ^ r).Coprime d' := (hp.coprime_iff_not_dvd.mpr hNotDvd).pow_left r
      exact hdEq ▸ hCop.mul_dvd_of_dvd_of_dvd hprDvdS hd'DvdS

/-- Guo and Zeng's cubic-weighted Apéry congruence: for every $n \ge 1$,
$$\sum_{k=0}^{n-1} (2k + 1)^3 A_k \equiv 0 \pmod{n^3}.$$ -/
theorem sum_cube_mul_aperyNumber_modEq_zero {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, (2 * k + 1 : ℤ) ^ 3 * (aperyNumber k : ℤ)) ≡
      0 [ZMOD ((n : ℤ) ^ 3)] := by
  rw [sum_cube_mul_aperyNumber_intCast_eq hn, Int.modEq_zero_iff_dvd]
  have hSplit :
      (n : ℤ) ^ 2 * (∑ k ∈ Finset.range n,
          ((n + k).choose k : ℤ) * (((n - 1).choose k : ℤ) ^ 2) *
            (2 * (n : ℤ) * ((n + k).choose (k + 1) : ℤ) - ((n + k).choose k : ℤ))) =
        (n : ℤ) ^ 3 * (2 * ∑ k ∈ Finset.range n,
          ((n + k).choose k : ℤ) * (((n - 1).choose k : ℤ) ^ 2) *
            ((n + k).choose (k + 1) : ℤ)) -
        (n : ℤ) ^ 2 * (binomSqSum n : ℤ) := by
    simp only [binomSqSum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hSplit]
  obtain ⟨q, hq⟩ := dvd_sum_add_choose_sq_mul_sub_one_choose_sq hn
  change binomSqSum n = n * q at hq
  refine dvd_sub (dvd_mul_right ((n : ℤ) ^ 3) _) ⟨(q : ℤ), ?_⟩
  rw [hq]
  push_cast
  ring

/-! ### 6. V. J. W. Guo's Franel Identity (`\label{fangc7}`) and $n^2$-Congruence -/

private def franelWZPoly (n k : ℕ) : ℤ :=
  -4 - 22 * (n : ℤ) + 12 * (k : ℤ) - 32 * (n : ℤ) ^ 2 + 39 * (n : ℤ) * (k : ℤ) -
    12 * (k : ℤ) ^ 2 - 14 * (n : ℤ) ^ 3 + 27 * (n : ℤ) ^ 2 * (k : ℤ) -
    18 * (n : ℤ) * (k : ℤ) ^ 2 + 4 * (k : ℤ) ^ 3

private def franelWZCert (n k : ℕ) : ℤ :=
  if k = 0 then 0 else ((n.choose (k - 1) : ℤ) ^ 3) * franelWZPoly n k

private lemma franelWZCert_succ_sub {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    franelWZCert n (k + 1) - franelWZCert n k =
      (n : ℤ) * (((n + 1 : ℕ) : ℤ) ^ 2 * (((n + 1).choose k : ℤ) ^ 3) -
        (7 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 2) * ((n.choose k : ℤ) ^ 3) -
        8 * (n : ℤ) ^ 2 * (((n - 1).choose k : ℤ) ^ 3)) := by
  rcases k with _ | j
  · simp only [franelWZCert, Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, one_pow, one_mul, sub_zero, franelWZPoly]
    push_cast
    ring
  · have hj0 : ((j + 1 : ℕ) : ℤ) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
    apply mul_left_cancel₀ hj0
    simp only [franelWZCert, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hAbs1 : ((j + 1 : ℕ) : ℤ) * (n.choose (j + 1) : ℤ) =
        ((n : ℤ) - (j : ℤ)) * (n.choose j : ℤ) :=
      succ_mul_choose_succ_intCast n j
    have hAbs2 : ((j + 1 : ℕ) : ℤ) * ((n + 1).choose (j + 1) : ℤ) =
        ((n + 1 : ℕ) : ℤ) * (n.choose j : ℤ) := by
      have hZ := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq n j)
      push_cast at hZ ⊢
      linarith
    have hAbs3 : ((j + 1 : ℕ) : ℤ) * (n : ℤ) * ((n - 1).choose (j + 1) : ℤ) =
        ((n : ℤ) - ((j + 1 : ℕ) : ℤ)) * ((n : ℤ) - (j : ℤ)) * (n.choose j : ℤ) := by
      calc ((j + 1 : ℕ) : ℤ) * (n : ℤ) * ((n - 1).choose (j + 1) : ℤ)
          = ((j + 1 : ℕ) : ℤ) * ((n : ℤ) * ((n - 1).choose (j + 1) : ℤ)) := by ring
        _ = ((j + 1 : ℕ) : ℤ) * (((n : ℤ) - ((j + 1 : ℕ) : ℤ)) * (n.choose (j + 1) : ℤ)) := by
              rw [mul_sub_one_choose_intCast hn (j + 1)]
        _ = ((n : ℤ) - ((j + 1 : ℕ) : ℤ)) * (((j + 1 : ℕ) : ℤ) * (n.choose (j + 1) : ℤ)) := by ring
        _ = ((n : ℤ) - ((j + 1 : ℕ) : ℤ)) * ((n : ℤ) - (j : ℤ)) * (n.choose j : ℤ) := by
              rw [hAbs1]; ring
    have hL : ((j + 1 : ℕ) : ℤ) ^ 3 *
          (((n.choose (j + 1) : ℤ) ^ 3) * franelWZPoly n (j + 1 + 1) -
            ((n.choose j : ℤ) ^ 3) * franelWZPoly n (j + 1)) =
        (((n : ℤ) - (j : ℤ)) * (n.choose j : ℤ)) ^ 3 * franelWZPoly n (j + 1 + 1) -
          ((j + 1 : ℕ) : ℤ) ^ 3 * ((n.choose j : ℤ) ^ 3) * franelWZPoly n (j + 1) := by
      calc ((j + 1 : ℕ) : ℤ) ^ 3 *
            (((n.choose (j + 1) : ℤ) ^ 3) * franelWZPoly n (j + 1 + 1) -
              ((n.choose j : ℤ) ^ 3) * franelWZPoly n (j + 1))
          = (((j + 1 : ℕ) : ℤ) * (n.choose (j + 1) : ℤ)) ^ 3 * franelWZPoly n (j + 1 + 1) -
              ((j + 1 : ℕ) : ℤ) ^ 3 * ((n.choose j : ℤ) ^ 3) * franelWZPoly n (j + 1) := by ring
        _ = (((n : ℤ) - (j : ℤ)) * (n.choose j : ℤ)) ^ 3 * franelWZPoly n (j + 1 + 1) -
              ((j + 1 : ℕ) : ℤ) ^ 3 * ((n.choose j : ℤ) ^ 3) * franelWZPoly n (j + 1) := by
              rw [hAbs1]
    have hR : ((j + 1 : ℕ) : ℤ) ^ 3 *
          ((n : ℤ) * (((n + 1 : ℕ) : ℤ) ^ 2 * (((n + 1).choose (j + 1) : ℤ) ^ 3) -
            (7 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 2) * ((n.choose (j + 1) : ℤ) ^ 3) -
            8 * (n : ℤ) ^ 2 * (((n - 1).choose (j + 1) : ℤ) ^ 3))) =
        (n : ℤ) * ((n + 1 : ℕ) : ℤ) ^ 2 * (((n + 1 : ℕ) : ℤ) * (n.choose j : ℤ)) ^ 3 -
          (n : ℤ) * (7 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 2) *
            (((n : ℤ) - (j : ℤ)) * (n.choose j : ℤ)) ^ 3 -
          8 * (((n : ℤ) - ((j + 1 : ℕ) : ℤ)) * ((n : ℤ) - (j : ℤ)) * (n.choose j : ℤ)) ^ 3 := by
      calc ((j + 1 : ℕ) : ℤ) ^ 3 *
            ((n : ℤ) * (((n + 1 : ℕ) : ℤ) ^ 2 * (((n + 1).choose (j + 1) : ℤ) ^ 3) -
              (7 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 2) * ((n.choose (j + 1) : ℤ) ^ 3) -
              8 * (n : ℤ) ^ 2 * (((n - 1).choose (j + 1) : ℤ) ^ 3)))
          = (n : ℤ) * ((n + 1 : ℕ) : ℤ) ^ 2 *
              (((j + 1 : ℕ) : ℤ) * ((n + 1).choose (j + 1) : ℤ)) ^ 3 -
            (n : ℤ) * (7 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 2) *
              (((j + 1 : ℕ) : ℤ) * (n.choose (j + 1) : ℤ)) ^ 3 -
            8 * (((j + 1 : ℕ) : ℤ) * (n : ℤ) * ((n - 1).choose (j + 1) : ℤ)) ^ 3 := by ring
        _ = (n : ℤ) * ((n + 1 : ℕ) : ℤ) ^ 2 * (((n + 1 : ℕ) : ℤ) * (n.choose j : ℤ)) ^ 3 -
              (n : ℤ) * (7 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 2) *
                (((n : ℤ) - (j : ℤ)) * (n.choose j : ℤ)) ^ 3 -
              8 * (((n : ℤ) - ((j + 1 : ℕ) : ℤ)) * ((n : ℤ) - (j : ℤ)) * (n.choose j : ℤ)) ^ 3 := by
              rw [hAbs2, hAbs1, hAbs3]
    rw [hL, hR]
    dsimp only [franelWZPoly]
    push_cast
    ring

/-- Franel's second-order recurrence for the Franel numbers: for every $n \ge 1$,
$$(n + 1)^2 f_{n + 1} = (7n^2 + 7n + 2) f_n + 8n^2 f_{n - 1}.$$ -/
theorem franelNumber_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (n + 1) ^ 2 * franelNumber (n + 1) =
      (7 * n ^ 2 + 7 * n + 2) * franelNumber n + 8 * n ^ 2 * franelNumber (n - 1) := by
  apply Int.ofNat_inj.mp
  have hnZ0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ hnZ0
  have hTel := Finset.sum_range_sub (fun k ↦ franelWZCert n k) (n + 2)
  have hEnd0 : franelWZCert n 0 = 0 := rfl
  have hEndTop : franelWZCert n (n + 2) = 0 := by simp [franelWZCert]
  rw [hEndTop, hEnd0, sub_zero] at hTel
  have hSumR : ∑ k ∈ Finset.range (n + 2), (franelWZCert n (k + 1) - franelWZCert n k) =
      (n : ℤ) * (((n + 1 : ℕ) : ℤ) ^ 2 * (franelNumber (n + 1) : ℤ) -
        (7 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 2) * (franelNumber n : ℤ) -
        8 * (n : ℤ) ^ 2 * (franelNumber (n - 1) : ℤ)) := by
    have h1 : ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℤ) ^ 3 =
        (franelNumber (n + 1) : ℤ) := by
      simp [franelNumber_def, Nat.cast_sum, Nat.cast_pow]
    have h2 : ∑ k ∈ Finset.range (n + 2), (n.choose k : ℤ) ^ 3 = (franelNumber n : ℤ) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
        franelNumber_def, Nat.cast_sum]
      simp [Nat.cast_pow]
    have h3 : ∑ k ∈ Finset.range (n + 2), ((n - 1).choose k : ℤ) ^ 3 =
        (franelNumber (n - 1) : ℤ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Nat.choose_eq_zero_of_lt (show n - 1 < n + 1 by omega),
        Nat.choose_eq_zero_of_lt (show n - 1 < n by omega),
        franelNumber_def, show n - 1 + 1 = n by omega, Nat.cast_sum]
      simp [Nat.cast_pow]
    calc ∑ k ∈ Finset.range (n + 2), (franelWZCert n (k + 1) - franelWZCert n k)
        = (n : ℤ) * (((n + 1 : ℕ) : ℤ) ^ 2 *
              (∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℤ) ^ 3) -
            (7 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 2) *
              (∑ k ∈ Finset.range (n + 2), (n.choose k : ℤ) ^ 3) -
            8 * (n : ℤ) ^ 2 *
              (∑ k ∈ Finset.range (n + 2), ((n - 1).choose k : ℤ) ^ 3)) := by
          simp_rw [franelWZCert_succ_sub hn, ← Finset.mul_sum, Finset.sum_sub_distrib,
            ← Finset.mul_sum]
      _ = (n : ℤ) * (((n + 1 : ℕ) : ℤ) ^ 2 * (franelNumber (n + 1) : ℤ) -
            (7 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 2) * (franelNumber n : ℤ) -
            8 * (n : ℤ) ^ 2 * (franelNumber (n - 1) : ℤ)) := by
          rw [h1, h2, h3]
  rw [hSumR] at hTel
  push_cast at hTel ⊢
  linear_combination hTel

/-- Second-moment Franel identity: for every $n \ge 1$,
$$3 \sum_{k=0}^n \binom{n}{k}^3 (n^2 - 4k^2) = n^2 f_n - 8 n^2 f_{n - 1}.$$ -/
theorem three_mul_sum_choose_cube_mul_sq_sub_eq {n : ℕ} (hn : 1 ≤ n) :
    3 * (∑ k ∈ Finset.range (n + 1), ((n.choose k : ℤ) ^ 3) * ((n : ℤ) ^ 2 - 4 * (k : ℤ) ^ 2)) =
      (n : ℤ) ^ 2 * (franelNumber n : ℤ) - 8 * (n : ℤ) ^ 2 * (franelNumber (n - 1) : ℤ) := by
  have hnZ0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ hnZ0
  have hF : ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℤ) ^ 3) = (franelNumber n : ℤ) := by
    simp [franelNumber_def, Nat.cast_sum, Nat.cast_pow]
  have hM1 : 2 * (∑ k ∈ Finset.range (n + 1), (k : ℤ) * ((n.choose k : ℤ) ^ 3)) =
      (n : ℤ) * (franelNumber n : ℤ) := by
    have hRefl : ∑ k ∈ Finset.range (n + 1), ((n : ℤ) - (k : ℤ)) * ((n.choose k : ℤ) ^ 3) =
        ∑ k ∈ Finset.range (n + 1), (k : ℤ) * ((n.choose k : ℤ) ^ 3) := by
      conv_rhs =>
        rw [← Finset.sum_range_reflect (fun k ↦ (k : ℤ) * ((n.choose k : ℤ) ^ 3)) (n + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkLe : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm hkLe, Nat.cast_sub hkLe]
    have hAdd : ∑ k ∈ Finset.range (n + 1),
          ((k : ℤ) * ((n.choose k : ℤ) ^ 3) +
            ((n : ℤ) - (k : ℤ)) * ((n.choose k : ℤ) ^ 3)) =
        (n : ℤ) * (franelNumber n : ℤ) := by
      rw [← hF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_add_distrib, hRefl] at hAdd
    linarith
  have hM3 : ∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ 3 * ((n.choose k : ℤ) ^ 3) =
      (n : ℤ) ^ 3 * (franelNumber (n - 1) : ℤ) := by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_pow (by decide), zero_mul, add_zero]
    have hF1 : (n : ℤ) ^ 3 * (franelNumber (n - 1) : ℤ) =
        ∑ j ∈ Finset.range n, (n : ℤ) ^ 3 * (((n - 1).choose j : ℤ) ^ 3) := by
      rw [← Finset.mul_sum, franelNumber_def, show n - 1 + 1 = n by omega, Nat.cast_sum]
      simp [Nat.cast_pow]
    rw [hF1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hStepNat : (j + 1) * n.choose (j + 1) = n * (n - 1).choose j := by
      rcases n with _ | n'
      · omega
      · simpa [mul_comm] using (Nat.add_one_mul_choose_eq n' j).symm
    have hStepZ : ((j + 1 : ℕ) : ℤ) * (n.choose (j + 1) : ℤ) =
        (n : ℤ) * ((n - 1).choose j : ℤ) := by exact_mod_cast hStepNat
    calc ((j + 1 : ℕ) : ℤ) ^ 3 * ((n.choose (j + 1) : ℤ) ^ 3)
        = (((j + 1 : ℕ) : ℤ) * (n.choose (j + 1) : ℤ)) ^ 3 := by ring
      _ = ((n : ℤ) * ((n - 1).choose j : ℤ)) ^ 3 := by rw [hStepZ]
      _ = (n : ℤ) ^ 3 * (((n - 1).choose j : ℤ) ^ 3) := by ring
  have hM3Refl : ∑ k ∈ Finset.range (n + 1),
        ((n : ℤ) - (k : ℤ)) ^ 3 * ((n.choose k : ℤ) ^ 3) =
      (n : ℤ) ^ 3 * (franelNumber (n - 1) : ℤ) := by
    rw [← hM3]
    conv_rhs =>
      rw [← Finset.sum_range_reflect (fun k ↦ (k : ℤ) ^ 3 * ((n.choose k : ℤ) ^ 3)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkLe : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm hkLe, Nat.cast_sub hkLe]
  have hM2 : 6 * (n : ℤ) * (∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ 2 * ((n.choose k : ℤ) ^ 3)) =
      (n : ℤ) ^ 3 * (franelNumber n : ℤ) + 4 * (n : ℤ) ^ 3 * (franelNumber (n - 1) : ℤ) := by
    have hExpand : 2 * ∑ k ∈ Finset.range (n + 1),
          (((n : ℤ) - (k : ℤ)) ^ 3 * ((n.choose k : ℤ) ^ 3) +
            (k : ℤ) ^ 3 * ((n.choose k : ℤ) ^ 3)) =
        2 * (n : ℤ) ^ 3 * (∑ k ∈ Finset.range (n + 1), ((n.choose k : ℤ) ^ 3)) -
          3 * (n : ℤ) ^ 2 * (2 * ∑ k ∈ Finset.range (n + 1), (k : ℤ) * ((n.choose k : ℤ) ^ 3)) +
          6 * (n : ℤ) * (∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ 2 * ((n.choose k : ℤ) ^ 3)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_add_distrib, hM3Refl, hM3, hF, hM1] at hExpand
    linarith
  have hTarget : (n : ℤ) * (3 * ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℤ) ^ 3) * ((n : ℤ) ^ 2 - 4 * (k : ℤ) ^ 2)) =
      3 * (n : ℤ) ^ 3 * (∑ k ∈ Finset.range (n + 1), ((n.choose k : ℤ) ^ 3)) -
        2 * (6 * (n : ℤ) *
          ∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ 2 * ((n.choose k : ℤ) ^ 3)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hTarget, hF, hM2]
  ring

/-- Cleared integer form of V. J. W. Guo's alternating Franel summation identity: for all
$n \in \mathbb{N}$,
$$\sum_{k=0}^{n-1} (3k + 2) (-1)^k f_k =
  (-1)^n \sum_{k=0}^n \binom{n}{k}^3 (n^2 - 4k^2).$$ -/
theorem sum_three_mul_add_two_franelNumber_eq (n : ℕ) :
    (∑ k ∈ Finset.range n, (3 * k + 2 : ℤ) * (-1 : ℤ) ^ k * (franelNumber k : ℤ)) =
      (-1 : ℤ) ^ n * ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℤ) ^ 3) * ((n : ℤ) ^ 2 - 4 * (k : ℤ) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | m
    · simp [Finset.sum_range_succ, franelNumber_zero]
    · rw [Finset.sum_range_succ, ih]
      apply mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0)
      have hMomN := three_mul_sum_choose_cube_mul_sq_sub_eq (n := m + 1) (by omega)
      have hMomSucc := three_mul_sum_choose_cube_mul_sq_sub_eq (n := m + 1 + 1) (by omega)
      rw [Nat.add_sub_cancel] at hMomSucc
      have hRecZ : ((m + 1 + 1 : ℕ) : ℤ) ^ 2 * (franelNumber (m + 1 + 1) : ℤ) =
          (7 * ((m + 1 : ℕ) : ℤ) ^ 2 + 7 * ((m + 1 : ℕ) : ℤ) + 2) *
              (franelNumber (m + 1) : ℤ) +
            8 * ((m + 1 : ℕ) : ℤ) ^ 2 * (franelNumber (m + 1 - 1) : ℤ) := by
        exact_mod_cast franelNumber_recurrence (n := m + 1) (by omega)
      calc 3 * ((-1 : ℤ) ^ (m + 1) *
                (∑ k ∈ Finset.range (m + 1 + 1),
                  (((m + 1).choose k : ℤ) ^ 3) * (((m + 1 : ℕ) : ℤ) ^ 2 - 4 * (k : ℤ) ^ 2)) +
              (3 * ((m + 1 : ℕ) : ℤ) + 2) * (-1 : ℤ) ^ (m + 1) * (franelNumber (m + 1) : ℤ))
          = (-1 : ℤ) ^ (m + 1) *
                (3 * ∑ k ∈ Finset.range (m + 1 + 1),
                  (((m + 1).choose k : ℤ) ^ 3) * (((m + 1 : ℕ) : ℤ) ^ 2 - 4 * (k : ℤ) ^ 2)) +
              3 * (3 * ((m + 1 : ℕ) : ℤ) + 2) * (-1 : ℤ) ^ (m + 1) *
                (franelNumber (m + 1) : ℤ) := by ring
        _ = (-1 : ℤ) ^ (m + 1) *
                (((m + 1 : ℕ) : ℤ) ^ 2 * (franelNumber (m + 1) : ℤ) -
                  8 * ((m + 1 : ℕ) : ℤ) ^ 2 * (franelNumber (m + 1 - 1) : ℤ)) +
              3 * (3 * ((m + 1 : ℕ) : ℤ) + 2) * (-1 : ℤ) ^ (m + 1) *
                (franelNumber (m + 1) : ℤ) := by rw [hMomN]
        _ = (-1 : ℤ) ^ (m + 1 + 1) *
              (((7 * ((m + 1 : ℕ) : ℤ) ^ 2 + 7 * ((m + 1 : ℕ) : ℤ) + 2) *
                    (franelNumber (m + 1) : ℤ) +
                  8 * ((m + 1 : ℕ) : ℤ) ^ 2 * (franelNumber (m + 1 - 1) : ℤ)) -
                8 * ((m + 1 + 1 : ℕ) : ℤ) ^ 2 * (franelNumber (m + 1) : ℤ)) := by
              rw [pow_succ (-1 : ℤ) (m + 1)]
              push_cast
              ring
        _ = (-1 : ℤ) ^ (m + 1 + 1) *
              (((m + 1 + 1 : ℕ) : ℤ) ^ 2 * (franelNumber (m + 1 + 1) : ℤ) -
                8 * ((m + 1 + 1 : ℕ) : ℤ) ^ 2 * (franelNumber (m + 1) : ℤ)) := by rw [← hRecZ]
        _ = (-1 : ℤ) ^ (m + 1 + 1) *
              (3 * ∑ k ∈ Finset.range (m + 1 + 1 + 1),
                (((m + 1 + 1).choose k : ℤ) ^ 3) *
                  (((m + 1 + 1 : ℕ) : ℤ) ^ 2 - 4 * (k : ℤ) ^ 2)) := by
              rw [← hMomSucc]
        _ = 3 * ((-1 : ℤ) ^ (m + 1 + 1) *
              ∑ k ∈ Finset.range (m + 1 + 1 + 1),
                (((m + 1 + 1).choose k : ℤ) ^ 3) *
                  (((m + 1 + 1 : ℕ) : ℤ) ^ 2 - 4 * (k : ℤ) ^ 2)) := by
              ring

/-- V. J. W. Guo's rational alternating Franel summation identity: for $n \ge 1$,
$$\frac{(-1)^n}{n^2} \sum_{k=0}^{n-1} (3k + 2) (-1)^k f_k =
  n \sum_{k=1}^n \binom{n-1}{k-1}^3 \frac{n^2 - 4k^2}{k^3} + 1.$$ -/
theorem neg_one_pow_div_sq_mul_sum_franelNumber_eq {n : ℕ} (hn : 1 ≤ n) :
    ((-1 : ℚ) ^ n / (n : ℚ) ^ 2) *
        ∑ k ∈ Finset.range n, ((3 * k + 2 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (franelNumber k : ℚ) =
      (n : ℚ) * (∑ k ∈ Finset.Icc 1 n,
        (((n - 1).choose (k - 1) : ℚ) ^ 3) *
          (((n : ℚ) ^ 2 - 4 * (k : ℚ) ^ 2) / (k : ℚ) ^ 3)) + 1 := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hZ := congrArg (Int.cast : ℤ → ℚ) (sum_three_mul_add_two_franelNumber_eq n)
  have hQ : (∑ k ∈ Finset.range n,
        ((3 * k + 2 : ℕ) : ℚ) * (-1 : ℚ) ^ k * (franelNumber k : ℚ)) =
      (-1 : ℚ) ^ n * ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℚ) ^ 3) * ((n : ℚ) ^ 2 - 4 * (k : ℚ) ^ 2) := by
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_pow,
      Int.cast_natCast] using hZ
  have hRangeEq : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0NotMem : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  have hSplit : ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℚ) ^ 3) * ((n : ℚ) ^ 2 - 4 * (k : ℚ) ^ 2) =
      (n : ℚ) ^ 2 + (n : ℚ) ^ 3 * ∑ k ∈ Finset.Icc 1 n,
        (((n - 1).choose (k - 1) : ℚ) ^ 3) *
          (((n : ℚ) ^ 2 - 4 * (k : ℚ) ^ 2) / (k : ℚ) ^ 3) := by
    rw [hRangeEq, Finset.sum_insert h0NotMem]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, Nat.cast_zero, zero_pow two_ne_zero,
      mul_zero, sub_zero, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hAbsNat : k * n.choose k = n * (n - 1).choose (k - 1) := by
      rcases n with _ | n'
      · omega
      · rcases k with _ | k'
        · omega
        · simpa [mul_comm] using (Nat.add_one_mul_choose_eq n' k').symm
    have hAbsQ : (k : ℚ) * (n.choose k : ℚ) = (n : ℚ) * ((n - 1).choose (k - 1) : ℚ) := by
      exact_mod_cast hAbsNat
    apply mul_left_cancel₀ (pow_ne_zero 3 hk0)
    calc (k : ℚ) ^ 3 * (((n.choose k : ℚ) ^ 3) * ((n : ℚ) ^ 2 - 4 * (k : ℚ) ^ 2))
        = ((k : ℚ) * (n.choose k : ℚ)) ^ 3 * ((n : ℚ) ^ 2 - 4 * (k : ℚ) ^ 2) := by ring
      _ = ((n : ℚ) * ((n - 1).choose (k - 1) : ℚ)) ^ 3 * ((n : ℚ) ^ 2 - 4 * (k : ℚ) ^ 2) := by
            rw [hAbsQ]
      _ = (k : ℚ) ^ 3 * ((n : ℚ) ^ 3 * ((((n - 1).choose (k - 1) : ℚ) ^ 3) *
            (((n : ℚ) ^ 2 - 4 * (k : ℚ) ^ 2) / (k : ℚ) ^ 3))) := by
            field_simp [hk0]
  have hSignSq : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hQ, hSplit]
  calc ((-1 : ℚ) ^ n / (n : ℚ) ^ 2) *
        ((-1 : ℚ) ^ n *
          ((n : ℚ) ^ 2 + (n : ℚ) ^ 3 * ∑ k ∈ Finset.Icc 1 n,
            (((n - 1).choose (k - 1) : ℚ) ^ 3) *
              (((n : ℚ) ^ 2 - 4 * (k : ℚ) ^ 2) / (k : ℚ) ^ 3)))
      = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) *
          (((n : ℚ) ^ 2 + (n : ℚ) ^ 3 * ∑ k ∈ Finset.Icc 1 n,
            (((n - 1).choose (k - 1) : ℚ) ^ 3) *
              (((n : ℚ) ^ 2 - 4 * (k : ℚ) ^ 2) / (k : ℚ) ^ 3)) / (n : ℚ) ^ 2) := by ring
    _ = (n : ℚ) * (∑ k ∈ Finset.Icc 1 n,
          (((n - 1).choose (k - 1) : ℚ) ^ 3) *
            (((n : ℚ) ^ 2 - 4 * (k : ℚ) ^ 2) / (k : ℚ) ^ 3)) + 1 := by
          rw [hSignSq, one_mul]
          field_simp [hn0]
          ring

/-- V. J. W. Guo's alternating Franel divisibility congruence: for every $n \ge 1$,
$$\sum_{k=0}^{n-1} (3k + 2) (-1)^k f_k \equiv 0 \pmod{n^2}.$$ -/
theorem sum_three_mul_add_two_franelNumber_modEq_zero {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, (3 * k + 2 : ℤ) * (-1 : ℤ) ^ k * (franelNumber k : ℤ)) ≡
      0 [ZMOD ((n : ℤ) ^ 2)] := by
  rw [sum_three_mul_add_two_franelNumber_eq n, Int.modEq_zero_iff_dvd]
  refine dvd_mul_of_dvd_right (Finset.dvd_sum fun k _ ↦ ?_) _
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hAbsNat : k * n.choose k = n * (n - 1).choose (k - 1) := by
      rcases n with _ | n'
      · omega
      · rcases k with _ | k'
        · omega
        · simpa [mul_comm] using (Nat.add_one_mul_choose_eq n' k').symm
    have hAbsZ : (k : ℤ) * (n.choose k : ℤ) = (n : ℤ) * ((n - 1).choose (k - 1) : ℤ) := by
      exact_mod_cast hAbsNat
    refine ⟨(n.choose k : ℤ) ^ 3 - 4 * (n.choose k : ℤ) * (((n - 1).choose (k - 1) : ℤ) ^ 2), ?_⟩
    calc ((n.choose k : ℤ) ^ 3) * ((n : ℤ) ^ 2 - 4 * (k : ℤ) ^ 2)
        = (n : ℤ) ^ 2 * ((n.choose k : ℤ) ^ 3) -
            4 * (n.choose k : ℤ) * ((k : ℤ) * (n.choose k : ℤ)) ^ 2 := by ring
      _ = (n : ℤ) ^ 2 *
            ((n.choose k : ℤ) ^ 3 -
              4 * (n.choose k : ℤ) * (((n - 1).choose (k - 1) : ℤ) ^ 2)) := by
            rw [hAbsZ]; ring

end Papers.arxiv_2103_05830
