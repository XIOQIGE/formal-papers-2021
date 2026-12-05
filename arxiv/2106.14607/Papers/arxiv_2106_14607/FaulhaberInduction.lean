module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Zielinski, "Faulhaber's Formula, Odd
   Bernoulli Numbers, and the Method of Partial Sums", arXiv:2106.14607 (v1),
   https://arxiv.org/abs/2106.14607. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14607.BernoulliRecurrence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Faulhaber's Formula and Vanishing of Odd Bernoulli Numbers via Partial Sums

This module formalizes the bidirectional equivalence between the vanishing of odd Bernoulli
numbers $B_{2m+1} = 0$ ($m \ge 1$) and Faulhaber's polynomial representations of even and odd
power sums in terms of $S_1(n) = \frac{n(n+1)}{2}$. In particular, it implements Zielinski's
inductive proof of the converse using the method of partial sums and the quadratic coupling
identities.

## Main declarations

* `Papers.arxiv_2106_14607.IsEvenFaulhaberPoly`: predicate stating that $F \in \mathbb{Q}[X]$
  has degree $m - 1$ and satisfies $S_{2m}(n) = S_2(n) F(S_1(n))$ for all $n \in \mathbb{N}$.
* `Papers.arxiv_2106_14607.IsOddFaulhaberPoly`: predicate stating that $F \in \mathbb{Q}[X]$
  has degree $m - 1$ and satisfies $S_{2m+1}(n) = (S_1(n))^2 F(S_1(n))$ for all $n \in \mathbb{N}$.
* `Papers.arxiv_2106_14607.bernoulli_odd_eq_zero_of_odd_faulhaber`: proof that any odd
  Faulhaber representation forces $B_{2m+1} = 0$.
* `Papers.arxiv_2106_14607.faulhaber_even_eval_zero_div_six`: proof that the constant term $c_m$
  of an even Faulhaber polynomial for $S_{2m+2}$ satisfies $c_m / 6 = B_{2m+2}$.
* `Papers.arxiv_2106_14607.faulhaber_of_odd_bernoulli_eq_zero`: Zielinski's inductive derivation
  of Faulhaber's formulas from the vanishing of odd Bernoulli numbers (`Proposition 2`).
* `Papers.arxiv_2106_14607.faulhaber_formula`: unconditional existence of Faulhaber polynomials
  for all $m \ge 1$.
* `Papers.arxiv_2106_14607.zielinski_cereceda_iff`: the equivalence between $B_{2m+1} = 0$ and
  Faulhaber's formulas for even and odd power sums (`Theorem 1`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2106.14607v1`):
* Faulhaber representations `(4)` and `(5)`: `main.tex:113-121`.
* Vanishing of $B_{2m+1}$ from `(5)`: `main.tex:150-156`.
* Equivalence of $B_{2m+1} = 0$ and Faulhaber's formula: `Theorem 1` (`main.tex:180-190`).
* Inductive proof of the converse via partial sums: `Proposition 2` and displays `(9)`–`(14)`
  (`main.tex:271-381`).

## Formalization Notes

None.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2106_14607

/-- A polynomial $F \in \mathbb{Q}[X]$ is an *even Faulhaber polynomial* of index $m \ge 1$ if
$\deg F = m - 1$ and $S_{2m}(n) = S_2(n) F(S_1(n))$ for all $n \in \mathbb{N}$. -/
@[expose] def IsEvenFaulhaberPoly (m : ℕ) (F : ℚ[X]) : Prop :=
  F.natDegree = m - 1 ∧
    ∀ n : ℕ, powerSum (2 * m) n = powerSum 2 n * F.eval (powerSum 1 n)

/-- A polynomial $F \in \mathbb{Q}[X]$ is an *odd Faulhaber polynomial* of index $m \ge 1$ if
$\deg F = m - 1$ and $S_{2m+1}(n) = (S_1(n))^2 F(S_1(n))$ for all $n \in \mathbb{N}$. -/
@[expose] def IsOddFaulhaberPoly (m : ℕ) (F : ℚ[X]) : Prop :=
  F.natDegree = m - 1 ∧
    ∀ n : ℕ, powerSum (2 * m + 1) n = (powerSum 1 n) ^ 2 * F.eval (powerSum 1 n)

private lemma coeff_zero_powerSumPoly (m : ℕ) : (powerSumPoly m).coeff 0 = 0 := by
  have heval : (powerSumPoly m).eval 0 = 0 := by
    rw [eval_powerSumPoly]
    simp only [mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < m + 1 := mem_range.mp hj
    have hpow : (0 : ℚ) ^ (m + 1 - j) = 0 := zero_pow (by omega)
    simp [hpow]
  simpa [Polynomial.coeff_zero_eq_eval_zero] using heval

private lemma coeff_one_powerSumPoly (m : ℕ) :
    (powerSumPoly m).coeff 1 = (-1 : ℚ) ^ m * _root_.bernoulli m := by
  rw [powerSumPoly_def, Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hsingle :
      (∑ j ∈ range (m + 1),
        (C ((-1 : ℚ) ^ j * ((m + 1).choose j : ℚ) * _root_.bernoulli j) *
          X ^ (m + 1 - j)).coeff 1) =
      (C ((-1 : ℚ) ^ m * ((m + 1).choose m : ℚ) * _root_.bernoulli m) *
        X ^ (m + 1 - m)).coeff 1 := by
    refine Finset.sum_eq_single m (fun j hj hne ↦ ?_) (fun hnot ↦ ?_)
    · have hj_lt : j < m + 1 := mem_range.mp hj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right (fun h ↦ absurd h (by omega)), mul_zero]
    · exfalso
      exact hnot (mem_range.mpr (Nat.lt_succ_self m))
  rw [hsingle, show m + 1 - m = 1 by omega, pow_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_one, mul_one]
  have hchoose : (m + 1).choose m = m + 1 := by
    rw [← Nat.choose_symm (Nat.le_succ m), show m + 1 - m = 1 by omega, Nat.choose_one_right]
  rw [hchoose]
  push_cast
  have hm_ne : ((m : ℚ) + 1) ≠ 0 := by positivity
  field_simp

private lemma coeff_one_powerSumPoly_one_sq_mul (R : ℚ[X]) :
    ((powerSumPoly 1) ^ 2 * R).coeff 1 = 0 := by
  have hc0 : (powerSumPoly 1).coeff 0 = 0 := coeff_zero_powerSumPoly 1
  have hsq0 : ((powerSumPoly 1) ^ 2).coeff 0 = 0 := by
    rw [sq, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [hc0]
  have hsq1 : ((powerSumPoly 1) ^ 2).coeff 1 = 0 := by
    rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [hc0]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp [hsq0, hsq1]

/-- **Necessity of odd Bernoulli vanishing**: if $S_{2m+1}(n) = (S_1(n))^2 F(S_1(n))$ for some
polynomial $F \in \mathbb{Q}[X]$ and all $n \in \mathbb{N}$, then comparing the linear coefficients
in $n$ yields $B_{2m+1} = 0$. -/
theorem bernoulli_odd_eq_zero_of_odd_faulhaber (m : ℕ)
    (hF : ∃ F : ℚ[X], ∀ n : ℕ,
      powerSum (2 * m + 1) n = (powerSum 1 n) ^ 2 * F.eval (powerSum 1 n)) :
    _root_.bernoulli (2 * m + 1) = 0 := by
  obtain ⟨F, hF⟩ := hF
  have hpoly : powerSumPoly (2 * m + 1) = (powerSumPoly 1) ^ 2 * F.comp (powerSumPoly 1) := by
    apply poly_eq_of_eval_natCast_eq
    intro n
    rw [eval_natCast_powerSumPoly, hF n]
    simp only [eval_mul, eval_pow, eval_comp, eval_natCast_powerSumPoly]
  have hcoeff := congr_arg (fun p : ℚ[X] ↦ p.coeff 1) hpoly
  rw [coeff_one_powerSumPoly, coeff_one_powerSumPoly_one_sq_mul] at hcoeff
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  rw [hodd.neg_one_pow, neg_one_mul, neg_eq_zero] at hcoeff
  exact hcoeff

private lemma coeff_one_powerSumPoly_two : (powerSumPoly 2).coeff 1 = 1 / 6 := by
  rw [coeff_one_powerSumPoly, _root_.bernoulli_two]
  norm_num

/-- **Constant-term identification for even Faulhaber polynomials**: if $F \in \mathbb{Q}[X]$
satisfies $S_{2m+2}(n) = S_2(n) F(S_1(n))$ for all $n \in \mathbb{N}$, then the constant term
$c_m = F(0)$ satisfies $c_m / 6 = B_{2m+2}$. -/
theorem faulhaber_even_eval_zero_div_six (m : ℕ) (F : ℚ[X])
    (hF : ∀ n : ℕ, powerSum (2 * m + 2) n = powerSum 2 n * F.eval (powerSum 1 n)) :
    F.eval 0 / 6 = _root_.bernoulli (2 * m + 2) := by
  have hpoly : powerSumPoly (2 * m + 2) = powerSumPoly 2 * F.comp (powerSumPoly 1) := by
    apply poly_eq_of_eval_natCast_eq
    intro n
    rw [eval_natCast_powerSumPoly, hF n]
    simp only [eval_mul, eval_comp, eval_natCast_powerSumPoly]
  have hcoeff := congr_arg (fun p : ℚ[X] ↦ p.coeff 1) hpoly
  rw [coeff_one_powerSumPoly, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_powerSumPoly,
    coeff_one_powerSumPoly_two] at hcoeff
  have heven : Even (2 * m + 2) := ⟨m + 1, by ring⟩
  have hr0 : (F.comp (powerSumPoly 1)).coeff 0 = F.eval 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_powerSumPoly]
  rw [heven.neg_one_pow, one_mul, hr0] at hcoeff
  linarith

private lemma natDegree_sum_le_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (hf a (mem_insert_self a s))
        (ih fun i hi ↦ hf i (mem_insert_of_mem hi)))

private lemma sum_Icc_even_of_odd_zero (m : ℕ) (f : ℕ → ℚ)
    (hodd : ∀ j : ℕ, j < m → f (2 * j + 1) = 0) :
    (∑ r ∈ Icc 1 (2 * m), f r) = ∑ j ∈ Icc 1 m, f (2 * j) := by
  induction m with
  | zero => simp
  | succ k ihk =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * k + 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * k + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      hodd k (Nat.lt_succ_self k), add_zero,
      ihk (fun j hj ↦ hodd j (Nat.lt_succ_of_lt hj)),
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega]

private lemma sum_Icc_two_odd_of_even_zero (m : ℕ) (f : ℕ → ℚ)
    (heven : ∀ j : ℕ, 1 ≤ j → j ≤ m → f (2 * j) = 0) :
    (∑ r ∈ Icc 2 (2 * m + 1), f r) = ∑ j ∈ Icc 1 m, f (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ k ihk =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
      Finset.sum_Icc_succ_top (by omega : 2 ≤ 2 * k + 3),
      Finset.sum_Icc_succ_top (by omega : 2 ≤ 2 * k + 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      heven (k + 1) (by omega) (le_refl (k + 1)), add_zero,
      ihk (fun j hj1 hjk ↦ heven j hj1 (Nat.le_succ_of_le hjk))]

private lemma faulhaber_inductive_step (m : ℕ) (hm : 1 ≤ m)
    (hOdd : ∀ k : ℕ, 1 ≤ k → _root_.bernoulli (2 * k + 1) = 0)
    (ih : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      (∃ F₂ : ℚ[X], IsEvenFaulhaberPoly j F₂) ∧ (∃ F₃ : ℚ[X], IsOddFaulhaberPoly j F₃)) :
    (∃ F₂ : ℚ[X], IsEvenFaulhaberPoly (m + 1) F₂) ∧
      (∃ F₃ : ℚ[X], IsOddFaulhaberPoly (m + 1) F₃) := by
  classical
  let F₂_ih (j : ℕ) : ℚ[X] :=
    if hj : 1 ≤ j ∧ j ≤ m then Classical.choose (ih j hj.1 hj.2).1 else 0
  have hF₂_ih_deg : ∀ j : ℕ, 1 ≤ j → j ≤ m → (F₂_ih j).natDegree = j - 1 := by
    intro j hj1 hjm
    have hspec := Classical.choose_spec (ih j hj1 hjm).1
    dsimp only [F₂_ih]
    simp only [hj1, hjm, and_self, ↓reduceDIte]
    exact hspec.1
  have hF₂_ih_eq : ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ n : ℕ,
      powerSum (2 * j) n = powerSum 2 n * (F₂_ih j).eval (powerSum 1 n) := by
    intro j hj1 hjm n
    have hspec := Classical.choose_spec (ih j hj1 hjm).1
    dsimp only [F₂_ih]
    simp only [hj1, hjm, and_self, ↓reduceDIte]
    exact hspec.2 n
  let F₃_ih (j : ℕ) : ℚ[X] :=
    if hj : 1 ≤ j ∧ j ≤ m then Classical.choose (ih j hj.1 hj.2).2 else 0
  have hF₃_ih_deg : ∀ j : ℕ, 1 ≤ j → j ≤ m → (F₃_ih j).natDegree = j - 1 := by
    intro j hj1 hjm
    have hspec := Classical.choose_spec (ih j hj1 hjm).2
    dsimp only [F₃_ih]
    simp only [hj1, hjm, and_self, ↓reduceDIte]
    exact hspec.1
  have hF₃_ih_eq : ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ n : ℕ,
      powerSum (2 * j + 1) n = (powerSum 1 n) ^ 2 * (F₃_ih j).eval (powerSum 1 n) := by
    intro j hj1 hjm n
    have hspec := Classical.choose_spec (ih j hj1 hjm).2
    dsimp only [F₃_ih]
    simp only [hj1, hjm, and_self, ↓reduceDIte]
    exact hspec.2 n
  -- Step 1: Construct the even Faulhaber polynomial for `2 * (m + 1) = 2 * m + 2`.
  let F_even_tail : ℚ[X] :=
    ∑ j ∈ Icc 1 m,
      C (((2 * m + 2).choose (2 * j) : ℚ) * _root_.bernoulli (2 * m + 2 - 2 * j)) * F₂_ih j
  have hF_even_tail_deg : F_even_tail.natDegree ≤ m - 1 := by
    refine natDegree_sum_le_of_forall _ _ (m - 1) fun j hj ↦ ?_
    have hj_bounds := mem_Icc.mp hj
    exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (by rw [hF₂_ih_deg j hj_bounds.1 hj_bounds.2]; omega)
  have hsum_even_tail : ∀ n : ℕ,
      (∑ r ∈ Icc 1 (2 * m),
        (((2 * m + 2).choose r : ℚ) * _root_.bernoulli (2 * m + 2 - r)) * powerSum r n) =
      powerSum 2 n * F_even_tail.eval (powerSum 1 n) := by
    intro n
    have hsplit_parity :
        (∑ r ∈ Icc 1 (2 * m),
          (((2 * m + 2).choose r : ℚ) * _root_.bernoulli (2 * m + 2 - r)) * powerSum r n) =
        ∑ j ∈ Icc 1 m,
          (((2 * m + 2).choose (2 * j) : ℚ) * _root_.bernoulli (2 * m + 2 - 2 * j)) *
            powerSum (2 * j) n := by
      refine sum_Icc_even_of_odd_zero m _ fun j hj ↦ ?_
      have hidx : 2 * m + 2 - (2 * j + 1) = 2 * (m - j) + 1 := by omega
      rw [hidx, hOdd (m - j) (by omega)]
      ring
    rw [hsplit_parity, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_bounds := mem_Icc.mp hj
    rw [hF₂_ih_eq j hj_bounds.1 hj_bounds.2 n]
    simp only [eval_mul, eval_C]
    ring
  let G_odd_m : ℚ[X] := F₃_ih m
  have hG_odd_deg : G_odd_m.natDegree = m - 1 := hF₃_ih_deg m hm (le_refl m)
  have hG_odd_ne : G_odd_m ≠ 0 := by
    intro hzero
    have h1 := hF₃_ih_eq m hm (le_refl m) 1
    change powerSum (2 * m + 1) 1 = (powerSum 1 1) ^ 2 * G_odd_m.eval (powerSum 1 1) at h1
    rw [hzero] at h1
    simp [powerSum_def] at h1
  let H_even : ℚ[X] :=
    C (1 / (2 * (m : ℚ) + 3)) *
      (C (2 * (m : ℚ) + 2) * C (3 / 2 : ℚ) * X * G_odd_m - F_even_tail)
  have hH_even_deg : H_even.natDegree = m + 1 - 1 := by
    have hlead_ne : C (2 * (m : ℚ) + 2) * C (3 / 2 : ℚ) * X ≠ 0 := by
      have hc : (2 * (m : ℚ) + 2) * (3 / 2 : ℚ) ≠ 0 := by positivity
      rw [← map_mul]
      exact mul_ne_zero (C_ne_zero.mpr hc) X_ne_zero
    have hlead_deg : (C (2 * (m : ℚ) + 2) * C (3 / 2 : ℚ) * X * G_odd_m).natDegree = m := by
      rw [Polynomial.natDegree_mul hlead_ne hG_odd_ne, ← map_mul,
        Polynomial.natDegree_C_mul_X _ (by positivity), hG_odd_deg]
      omega
    have hdiff_deg :
        (C (2 * (m : ℚ) + 2) * C (3 / 2 : ℚ) * X * G_odd_m - F_even_tail).natDegree = m := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)]
      exact hlead_deg
    have hc_ne : (1 / (2 * (m : ℚ) + 3)) ≠ 0 := by positivity
    rw [Polynomial.natDegree_C_mul hc_ne, hdiff_deg]
    omega
  have hH_even_eq : ∀ n : ℕ,
      powerSum (2 * (m + 1)) n = powerSum 2 n * H_even.eval (powerSum 1 n) := by
    intro n
    have hrec := powerSum_recurrence_even_add_two m n
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, hrec, hsum_even_tail n,
      hF₃_ih_eq m hm (le_refl m) n]
    change (1 / (2 * (m : ℚ) + 3)) *
      ((2 * (m : ℚ) + 2) * ((n : ℚ) + 1 / 2) *
        ((powerSum 1 n) ^ 2 * G_odd_m.eval (powerSum 1 n)) -
        powerSum 2 n * F_even_tail.eval (powerSum 1 n)) =
      powerSum 2 n * H_even.eval (powerSum 1 n)
    have hlemma1 :
        ((n : ℚ) + 1 / 2) * (powerSum 1 n) ^ 2 = (3 / 2 : ℚ) * powerSum 1 n * powerSum 2 n := by
      have h := add_half_mul_powerSum_one_sq n
      rw [← powerSum_one_left n] at h
      linarith
    have hrearr :
        ((n : ℚ) + 1 / 2) * ((powerSum 1 n) ^ 2 * G_odd_m.eval (powerSum 1 n)) =
        powerSum 2 n * ((3 / 2 : ℚ) * powerSum 1 n * G_odd_m.eval (powerSum 1 n)) := by
      calc
        ((n : ℚ) + 1 / 2) * ((powerSum 1 n) ^ 2 * G_odd_m.eval (powerSum 1 n))
          = (((n : ℚ) + 1 / 2) * (powerSum 1 n) ^ 2) * G_odd_m.eval (powerSum 1 n) := by ring
        _ = ((3 / 2 : ℚ) * powerSum 1 n * powerSum 2 n) * G_odd_m.eval (powerSum 1 n) := by
              rw [hlemma1]
        _ = powerSum 2 n * ((3 / 2 : ℚ) * powerSum 1 n * G_odd_m.eval (powerSum 1 n)) := by ring
    rw [mul_assoc (2 * (m : ℚ) + 2), hrearr]
    simp only [H_even, eval_mul, eval_sub, eval_C, eval_X]
    ring
  -- Step 2: Construct the odd Faulhaber polynomial for `2 * (m + 1) + 1 = 2 * m + 3`.
  let F_odd_tail : ℚ[X] :=
    ∑ j ∈ Icc 1 m,
      C (((2 * m + 3).choose (2 * j + 1) : ℚ) * _root_.bernoulli (2 * m + 2 - 2 * j)) * F₃_ih j
  have hF_odd_tail_deg : F_odd_tail.natDegree ≤ m - 1 := by
    refine natDegree_sum_le_of_forall _ _ (m - 1) fun j hj ↦ ?_
    have hj_bounds := mem_Icc.mp hj
    exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (by rw [hF₃_ih_deg j hj_bounds.1 hj_bounds.2]; omega)
  have hsum_odd_tail : ∀ n : ℕ,
      (∑ r ∈ Icc 1 (2 * m + 1),
        (((2 * m + 3).choose r : ℚ) * _root_.bernoulli (2 * m + 3 - r)) * powerSum r n) =
      ((2 * (m : ℚ) + 3) * _root_.bernoulli (2 * m + 2)) * powerSum 1 n +
        (powerSum 1 n) ^ 2 * F_odd_tail.eval (powerSum 1 n) := by
    intro n
    have hsplit_one :
        (∑ r ∈ Icc 1 (2 * m + 1),
          (((2 * m + 3).choose r : ℚ) * _root_.bernoulli (2 * m + 3 - r)) * powerSum r n) =
        ((2 * (m : ℚ) + 3) * _root_.bernoulli (2 * m + 2)) * powerSum 1 n +
          ∑ r ∈ Icc 2 (2 * m + 1),
            (((2 * m + 3).choose r : ℚ) * _root_.bernoulli (2 * m + 3 - r)) * powerSum r n := by
      have h1 : Icc 1 (2 * m + 1) = insert 1 (Icc 2 (2 * m + 1)) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      rw [h1, Finset.sum_insert (by simp), Nat.choose_one_right,
        show 2 * m + 3 - 1 = 2 * m + 2 by omega]
      push_cast
      ring
    have hsplit_parity :
        (∑ r ∈ Icc 2 (2 * m + 1),
          (((2 * m + 3).choose r : ℚ) * _root_.bernoulli (2 * m + 3 - r)) * powerSum r n) =
        ∑ j ∈ Icc 1 m,
          (((2 * m + 3).choose (2 * j + 1) : ℚ) * _root_.bernoulli (2 * m + 2 - 2 * j)) *
            powerSum (2 * j + 1) n := by
      rw [sum_Icc_two_odd_of_even_zero m
        (fun r ↦ (((2 * m + 3).choose r : ℚ) * _root_.bernoulli (2 * m + 3 - r)) * powerSum r n)
        (fun j hj1 hjm ↦ by
          have hidx : 2 * m + 3 - (2 * j) = 2 * (m + 1 - j) + 1 := by omega
          rw [hidx, hOdd (m + 1 - j) (by omega)]
          ring)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show 2 * m + 3 - (2 * j + 1) = 2 * m + 2 - 2 * j by omega]
    rw [hsplit_one, hsplit_parity, eval_finsetSum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_bounds := mem_Icc.mp hj
    rw [hF₃_ih_eq j hj_bounds.1 hj_bounds.2 n]
    simp only [eval_mul, eval_C]
    ring
  let G_even_quot : ℚ[X] := H_even.divX
  let c_m : ℚ := H_even.coeff 0
  have hH_decomp : H_even = G_even_quot * X + C c_m :=
    (Polynomial.divX_mul_X_add H_even).symm
  have hcm_div_six : c_m / 6 = _root_.bernoulli (2 * m + 2) := by
    have hev0 : H_even.eval 0 = c_m := by simp [c_m, Polynomial.coeff_zero_eq_eval_zero]
    rw [← hev0]
    exact faulhaber_even_eval_zero_div_six m H_even (fun n ↦ by
      simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using hH_even_eq n)
  have hG_quot_deg : G_even_quot.natDegree = m - 1 := by
    have hdeg1 : H_even.natDegree = m := by omega
    have h1 := congr_arg Polynomial.natDegree hH_decomp
    rw [hdeg1] at h1
    by_cases hG0 : G_even_quot = 0
    · simp [hG0] at h1
      omega
    · have hlt : (C c_m).natDegree < (G_even_quot * X).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_mul_X hG0]
        omega
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
        Polynomial.natDegree_mul_X hG0] at h1
      omega
  have hG_quot_ne : G_even_quot ≠ 0 := by
    intro hG0
    have hdeg1 : H_even.natDegree = m := by omega
    rw [hH_decomp, hG0, zero_mul, zero_add, Polynomial.natDegree_C] at hdeg1
    omega
  let H_odd : ℚ[X] :=
    C (1 / (2 * (m : ℚ) + 4)) *
      (C (2 * (m : ℚ) + 3) *
        ((C (4 / 3 : ℚ) * X + C (1 / 6 : ℚ)) * G_even_quot + C ((4 / 3 : ℚ) * c_m)) -
        F_odd_tail)
  have hH_odd_deg : H_odd.natDegree = m + 1 - 1 := by
    have hlin_deg : (C (4 / 3 : ℚ) * X + C (1 / 6 : ℚ)).natDegree = 1 := by
      compute_degree!
    have hlin_ne : C (4 / 3 : ℚ) * X + C (1 / 6 : ℚ) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hlin_deg
      omega
    have hprod_deg :
        ((C (4 / 3 : ℚ) * X + C (1 / 6 : ℚ)) * G_even_quot).natDegree = m := by
      rw [Polynomial.natDegree_mul hlin_ne hG_quot_ne, hlin_deg, hG_quot_deg]
      omega
    have hlt_const :
        (C ((4 / 3 : ℚ) * c_m)).natDegree <
          ((C (4 / 3 : ℚ) * X + C (1 / 6 : ℚ)) * G_even_quot).natDegree := by
      rw [Polynomial.natDegree_C, hprod_deg]
      omega
    have hinner_deg :
        ((C (4 / 3 : ℚ) * X + C (1 / 6 : ℚ)) * G_even_quot + C ((4 / 3 : ℚ) * c_m)).natDegree =
          m := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_const]
      exact hprod_deg
    have hscaled_deg :
        (C (2 * (m : ℚ) + 3) *
          ((C (4 / 3 : ℚ) * X + C (1 / 6 : ℚ)) * G_even_quot + C ((4 / 3 : ℚ) * c_m))).natDegree =
        m := by
      rw [Polynomial.natDegree_C_mul (by positivity), hinner_deg]
    have hdiff_deg :
        (C (2 * (m : ℚ) + 3) *
          ((C (4 / 3 : ℚ) * X + C (1 / 6 : ℚ)) * G_even_quot + C ((4 / 3 : ℚ) * c_m)) -
          F_odd_tail).natDegree = m := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)]
      exact hscaled_deg
    rw [Polynomial.natDegree_C_mul (by positivity), hdiff_deg]
    omega
  have hH_odd_eq : ∀ n : ℕ,
      powerSum (2 * (m + 1) + 1) n = (powerSum 1 n) ^ 2 * H_odd.eval (powerSum 1 n) := by
    intro n
    have hrec := powerSum_recurrence_odd_add_three m n
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, hrec, hsum_odd_tail n]
    have heven_n : powerSum (2 * m + 2) n =
        powerSum 2 n * (G_even_quot.eval (powerSum 1 n) * powerSum 1 n + c_m) := by
      have h0 := hH_even_eq n
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, hH_decomp] at h0
      simpa [eval_add, eval_mul, eval_X, eval_C] using h0
    have hlemma2 :
        ((n : ℚ) + 1 / 2) * powerSum 2 n =
        ((4 / 3 : ℚ) * powerSum 1 n + 1 / 6) * powerSum 1 n := by
      have h := add_half_mul_powerSum_two n
      rw [← powerSum_one_left n] at h
      exact h
    have hlead_odd :
        ((n : ℚ) + 1 / 2) * powerSum (2 * m + 2) n =
        (powerSum 1 n) ^ 2 *
          (((4 / 3 : ℚ) * powerSum 1 n + 1 / 6) * G_even_quot.eval (powerSum 1 n) +
            (4 / 3 : ℚ) * c_m) +
          (c_m / 6) * powerSum 1 n := by
      rw [heven_n]
      calc
        ((n : ℚ) + 1 / 2) * (powerSum 2 n * (G_even_quot.eval (powerSum 1 n) * powerSum 1 n + c_m))
          = (((n : ℚ) + 1 / 2) * powerSum 2 n) *
              (G_even_quot.eval (powerSum 1 n) * powerSum 1 n + c_m) := by ring
        _ = (((4 / 3 : ℚ) * powerSum 1 n + 1 / 6) * powerSum 1 n) *
              (G_even_quot.eval (powerSum 1 n) * powerSum 1 n + c_m) := by rw [hlemma2]
        _ = (powerSum 1 n) ^ 2 *
              (((4 / 3 : ℚ) * powerSum 1 n + 1 / 6) * G_even_quot.eval (powerSum 1 n) +
                (4 / 3 : ℚ) * c_m) +
              (c_m / 6) * powerSum 1 n := by ring
    rw [mul_assoc (2 * (m : ℚ) + 3), hlead_odd, hcm_div_six]
    simp only [H_odd, eval_mul, eval_sub, eval_add, eval_C, eval_X]
    ring
  exact ⟨⟨H_even, hH_even_deg, hH_even_eq⟩, ⟨H_odd, hH_odd_deg, hH_odd_eq⟩⟩

/-- **Proposition 2 (Zielinski's inductive derivation)**: assuming that all odd Bernoulli numbers
$B_{2k+1}$ ($k \ge 1$) vanish, Faulhaber's polynomial representations in $S_1(n) = \frac{n(n+1)}{2}$
exist for all $m \ge 1$ by mathematical induction and the method of partial sums. -/
theorem faulhaber_of_odd_bernoulli_eq_zero
    (hOdd : ∀ k : ℕ, 1 ≤ k → _root_.bernoulli (2 * k + 1) = 0)
    {m : ℕ} (hm : 1 ≤ m) :
    (∃ F₂ : ℚ[X], IsEvenFaulhaberPoly m F₂) ∧ (∃ F₃ : ℚ[X], IsOddFaulhaberPoly m F₃) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      have _ := hOdd 1 (le_refl 1)
      refine ⟨⟨1, by simp, fun n ↦ by simp⟩, ⟨1, by simp, fun n ↦ ?_⟩⟩
      rw [powerSum_three_left, powerSum_one_left]
      simp
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      exact faulhaber_inductive_step m' (by omega) hOdd
        (fun j hj1 hjm ↦ ih j (by omega) hj1)

/-- **Faulhaber's formula** (unconditional): for every $m \ge 1$, there exist polynomials
$F_{2m}, F_{2m+1} \in \mathbb{Q}[X]$ of degree $m - 1$ such that
$S_{2m}(n) = S_2(n) F_{2m}(S_1(n))$ and $S_{2m+1}(n) = (S_1(n))^2 F_{2m+1}(S_1(n))$ for all
$n \in \mathbb{N}$. -/
theorem faulhaber_formula {m : ℕ} (hm : 1 ≤ m) :
    (∃ F₂ : ℚ[X], IsEvenFaulhaberPoly m F₂) ∧ (∃ F₃ : ℚ[X], IsOddFaulhaberPoly m F₃) :=
  faulhaber_of_odd_bernoulli_eq_zero
    (fun k hk ↦ _root_.bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)) hm

/-- **Theorem 1 (Zielinski–Cereceda equivalence)**: for every positive integer $m \ge 1$,
$$B_{2m+1} = 0 \iff
  \begin{cases}
    S_{2m}(n) = S_2(n) F_{2m}(S_1(n)), \\
    S_{2m+1}(n) = (S_1(n))^2 F_{2m+1}(S_1(n)),
  \end{cases}$$
where $F_{2m}, F_{2m+1} \in \mathbb{Q}[X]$ are polynomials of degree $m - 1$ in
$S_1(n) = \frac{n(n+1)}{2}$. -/
theorem zielinski_cereceda_iff {m : ℕ} (hm : 1 ≤ m) :
    _root_.bernoulli (2 * m + 1) = 0 ↔
      (∃ F₂ : ℚ[X], IsEvenFaulhaberPoly m F₂) ∧ (∃ F₃ : ℚ[X], IsOddFaulhaberPoly m F₃) :=
  ⟨fun _ ↦ faulhaber_formula hm,
   fun ⟨_, ⟨F₃, _, hF₃⟩⟩ ↦ bernoulli_odd_eq_zero_of_odd_faulhaber m ⟨F₃, hF₃⟩⟩

end Papers.arxiv_2106_14607
