module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enno Diekema, "The orthogonal Shmaliy
   polynomials are Hahn polynomials", arXiv:2106.15455 (v1), https://arxiv.org/abs/2106.15455.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

/-!
# Thomae Transformations for Terminating ${}_3F_2(1)$ and ${}_2F_1(z)$ Hypergeometric Series

This module formalizes the seven classical Thomae transformation formulas `(A.1)`–`(A.7)` from
Appendix A of Enno Diekema, *"The orthogonal Shmaliy polynomials are Hahn polynomials"*
(`arXiv:2106.15455v1`), over an arbitrary field `K` of characteristic zero, together with
terminating ${}_2F_1(-n, a; c; z)$ Pfaff and reversal transformations used in Sections 3 and 4:

- `Papers.«arxiv-2106.15455».terminating3F2One`: the terminating unit-argument series
  ${}_3F_2(-n, a, b; c, d; 1)$ built on `Hypergeometric.terminatingGeneralized`.
- `Papers.«arxiv-2106.15455».terminating2F1`: the terminating Gauss polynomial
  ${}_2F_1(-n, a; c; z)$ built on `Hypergeometric.terminatingGeneralized`.
- `Papers.«arxiv-2106.15455».thomae_A1` through `Papers.«arxiv-2106.15455».thomae_A7`:
  the seven Thomae transformations of terminating ${}_3F_2(-n, a, b; c, d; 1)$ series,
  including Sheppard's transformation (`thomae_A6`) and sum reversal (`thomae_A4`).
- `Papers.«arxiv-2106.15455».terminating2F1_pfaff` and
  `Papers.«arxiv-2106.15455».terminating2F1_reversal`: Pfaff and sum-reversal identities for
  terminating ${}_2F_1(-n, a; c; z)$ polynomials.

## Main declarations

* `Papers.«arxiv-2106.15455».terminating3F2One`: terminating ${}_3F_2(-n, a, b; c, d; 1)$.
* `Papers.«arxiv-2106.15455».terminating2F1`: terminating ${}_2F_1(-n, a; c; z)$.
* `Papers.«arxiv-2106.15455».thomae_A1` – `Papers.«arxiv-2106.15455».thomae_A7`:
  the seven Thomae transformations of Appendix A.
* `Papers.«arxiv-2106.15455».terminating2F1_pfaff`,
  `Papers.«arxiv-2106.15455».terminating2F1_reversal`: terminating ${}_2F_1$ transformations.

## Source correspondence

Source file: `Ufir.tex` (`arXiv:2106.15455v1`, Appendix A):
* `\label{A1}`: `Papers.«arxiv-2106.15455».thomae_A1`.
* `\label{A2}`: `Papers.«arxiv-2106.15455».thomae_A2`.
* `\label{A3}`: `Papers.«arxiv-2106.15455».thomae_A3`.
* `\label{A4}`: `Papers.«arxiv-2106.15455».thomae_A4`.
* `\label{A5}`: `Papers.«arxiv-2106.15455».thomae_A5`.
* `\label{A6}`: `Papers.«arxiv-2106.15455».thomae_A6`.
* `\label{A7}`: `Papers.«arxiv-2106.15455».thomae_A7`.

## Formalization notes

* In Appendix A `(A.2)` (`\label{A2}`), the LaTeX brace placement
  `\dfrac{(a)_n(c+d-a-b)_n}{(c)_n}(d)_n` places `(d)_n` outside the denominator; `thomae_A2` uses
  the mathematically standard denominator `(c)_n * (d)_n`.
* In Appendix A `(A.5)` (`\label{A5}`), the upper parameter `a + b - c - d - n` omits `+ 1`;
  `thomae_A5` uses the balanced-shifted parameter `a + b - c - d - n + 1` (see
  `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2106_15455

open Finset Polynomial Hypergeometric
open scoped Nat

section Definition

variable {K : Type*} [Field K]

/-- The terminating unit-argument hypergeometric series ${}_3F_2(-n, a, b; c, d; 1)$ over `K`. -/
noncomputable def terminating3F2One (n : ℕ) (a b c d : K) : K :=
  terminatingGeneralized n ![-(n : K), a, b] ![c, d] 1

/-- Definitional expansion of `terminating3F2One`. -/
theorem terminating3F2One_def (n : ℕ) (a b c d : K) :
    terminating3F2One n a b c d = terminatingGeneralized n ![-(n : K), a, b] ![c, d] 1 := rfl

/-- Explicit finite-sum expansion of `terminating3F2One`. -/
theorem terminating3F2One_eq_sum (n : ℕ) (a b c d : K) :
    terminating3F2One n a b c d =
      ∑ k ∈ range (n + 1),
        ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval a *
          (ascPochhammer K k).eval b) /
        ((k.factorial : K) * (ascPochhammer K k).eval c * (ascPochhammer K k).eval d) := by
  rw [terminating3F2One_def, terminatingGeneralized_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, mul_assoc]

/-- Initial value `terminating3F2One 0 a b c d = 1`. -/
@[simp, grind =]
theorem terminating3F2One_zero (a b c d : K) : terminating3F2One 0 a b c d = 1 :=
  terminatingGeneralized_zero _ _ 1

/-- Symmetry of `terminating3F2One` under swapping the upper parameters `a` and `b`. -/
theorem terminating3F2One_swap_upper (n : ℕ) (a b c d : K) :
    terminating3F2One n a b c d = terminating3F2One n b a c d := by
  rw [terminating3F2One_def, terminating3F2One_def]
  have hswap : (![-(n : K), b, a] : Fin 3 → K) = ![-(n : K), a, b] ∘ Equiv.swap 1 2 := by
    funext i; fin_cases i <;> rfl
  rw [hswap, terminatingGeneralized_comp_perm_upper]

/-- Symmetry of `terminating3F2One` under swapping the lower parameters `c` and `d`. -/
theorem terminating3F2One_swap_lower (n : ℕ) (a b c d : K) :
    terminating3F2One n a b c d = terminating3F2One n a b d c := by
  rw [terminating3F2One_def, terminating3F2One_def]
  have hswap : (![d, c] : Fin 2 → K) = ![c, d] ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> rfl
  rw [hswap, terminatingGeneralized_comp_perm_lower]

/-- Over a topological field, `terminating3F2One n a b c d` equals the infinite series
`Hypergeometric.generalized ![-(n : K), a, b] ![c, d] 1`. -/
theorem terminating3F2One_eq_generalized [TopologicalSpace K]
    (n : ℕ) (a b c d : K) :
    terminating3F2One n a b c d = generalized ![-(n : K), a, b] ![c, d] 1 :=
  terminatingGeneralized_eq_generalized _ 1 (m := n) (i₀ := 0) rfl

/-- The terminating Gauss hypergeometric polynomial ${}_2F_1(-n, a; c; z)$ over `K`. -/
noncomputable def terminating2F1 (n : ℕ) (a c z : K) : K :=
  terminatingGeneralized n ![-(n : K), a] ![c] z

/-- Definitional expansion of `terminating2F1`. -/
theorem terminating2F1_def (n : ℕ) (a c z : K) :
    terminating2F1 n a c z = terminatingGeneralized n ![-(n : K), a] ![c] z := rfl

/-- Explicit finite-sum expansion of `terminating2F1`. -/
theorem terminating2F1_eq_sum (n : ℕ) (a c z : K) :
    terminating2F1 n a c z =
      ∑ k ∈ range (n + 1),
        (((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval a) /
          ((k.factorial : K) * (ascPochhammer K k).eval c)) * z ^ k := by
  rw [terminating2F1_def, terminatingGeneralized_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Initial value `terminating2F1 0 a c z = 1`. -/
@[simp, grind =]
theorem terminating2F1_zero (a c z : K) : terminating2F1 0 a c z = 1 :=
  terminatingGeneralized_zero _ _ z

/-- Origin value `terminating2F1 n a c 0 = 1`. -/
@[simp, grind =]
theorem terminating2F1_zero_arg (n : ℕ) (a c : K) : terminating2F1 n a c 0 = 1 :=
  terminatingGeneralized_zero_arg n _ _

/-- Over a topological field, `terminating2F1 n a c z` agrees with `ordinaryHypergeometric`. -/
theorem terminating2F1_eq_ordinaryHypergeometric [TopologicalSpace K] [IsTopologicalRing K]
    (n : ℕ) (a c z : K) :
    terminating2F1 n a c z = ordinaryHypergeometric (-(n : K)) a c z := by
  rw [terminating2F1_def, terminatingGeneralized_eq_generalized _ z (m := n) (i₀ := 0) rfl,
    generalized_two_one_eq_ordinaryHypergeometric]

end Definition

section Helpers

private lemma ascPochhammer_eval_neg_natCast_eq {R : Type*} [CommRing R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) = (-1 : R) ^ k * (n.choose k : R) * (k.factorial : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

private lemma ascPochhammer_eval_split {R : Type*} [CommSemiring R] {k n : ℕ} (hkn : k ≤ n)
    (a : R) :
    (ascPochhammer R n).eval a =
      (ascPochhammer R k).eval a * (ascPochhammer R (n - k)).eval (a + k) := by
  conv_lhs => rw [← Nat.add_sub_of_le hkn, ascPochhammer_eval_add]

private lemma ascPochhammer_eval_one_sub_sub_nat_mul {R : Type*} [CommRing R]
    {k n : ℕ} (hkn : k ≤ n) (u : R) :
    (ascPochhammer R k).eval (1 - u - n) * (ascPochhammer R (n - k)).eval u =
      (-1 : R) ^ k * (ascPochhammer R n).eval u := by
  have h1 := ascPochhammer_eval_one_sub_sub_nat k (u + ((n - k : ℕ) : R))
  rw [show 1 - (u + ((n - k : ℕ) : R)) - (k : R) = 1 - u - n by rw [Nat.cast_sub hkn]; ring] at h1
  rw [h1, mul_comm _ ((ascPochhammer R (n - k)).eval u), ← mul_assoc, mul_comm _ ((-1 : R) ^ k),
    mul_assoc, ← ascPochhammer_eval_add (n - k) k u, Nat.sub_add_cancel hkn]

private lemma ascPochhammer_eval_eq_neg_one_pow_mul {R : Type*} [CommRing R]
    {k n : ℕ} (hkn : k ≤ n) (u : R) :
    (ascPochhammer R n).eval u =
      (-1 : R) ^ k * ((ascPochhammer R k).eval (1 - u - n) * (ascPochhammer R (n - k)).eval u) := by
  rw [ascPochhammer_eval_one_sub_sub_nat_mul hkn u, ← mul_assoc, ← mul_pow]; simp

private lemma ascPochhammer_eval_one_sub_sub_nat_ne_zero {K : Type*} [Field K]
    {k n : ℕ} {u : K} (hkn : k ≤ n) (hu : (ascPochhammer K n).eval u ≠ 0) :
    (ascPochhammer K k).eval (1 - u - n) ≠ 0 :=
  left_ne_zero_of_mul
    ((ascPochhammer_eval_one_sub_sub_nat_mul hkn u).symm ▸
      mul_ne_zero (pow_ne_zero k (by norm_num)) hu)

private lemma ascPochhammer_eval_one_sub_sub_nat_all_ne_zero {K : Type*} [Field K]
    {n : ℕ} {u : K} (hu : (ascPochhammer K n).eval u ≠ 0) :
    (ascPochhammer K n).eval (1 - u - n) ≠ 0 := by
  rw [ascPochhammer_eval_one_sub_sub_nat]
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) hu

private lemma neg_one_pow_sq {R : Type*} [CommRing R] (k : ℕ) : ((-1 : R) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma sum_range_triangle_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → M) :
    ∑ k ∈ range (n + 1), ∑ j ∈ range (k + 1), F j k =
      ∑ j ∈ range (n + 1), ∑ m ∈ range (n - j + 1), F j (j + m) := by
  have h1 : ∀ k ∈ range (n + 1),
      ∑ j ∈ range (k + 1), F j k = ∑ j ∈ range (n + 1), if j ≤ k then F j k else 0 := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [← sum_filter]; congr 1; ext j; simp only [mem_filter, mem_range]; omega
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← sum_filter]
  refine sum_bij (fun k _ ↦ k - j) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    simp only [mem_filter, mem_range] at hk₁ hk₂
    omega
  · intro m hm
    rw [mem_range] at hm
    refine ⟨j + m, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    omega
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    congr 1; omega

end Helpers

section Thomae

variable {K : Type*} [Field K] [CharZero K]

/-- **Thomae reversal transformation `(A.4)` (`\label{A4}`)**: reversing the summation order `k
↦ n - k` in
${}_3F_2(-n, a, b; c, d; 1)$ when `(a)_n, (b)_n, (c)_n, (d)_n ≠ 0`. -/
theorem thomae_A4 (n : ℕ) (a b c d : K)
    (ha : (ascPochhammer K n).eval a ≠ 0) (hb : (ascPochhammer K n).eval b ≠ 0)
    (hc : (ascPochhammer K n).eval c ≠ 0) (hd : (ascPochhammer K n).eval d ≠ 0) :
    terminating3F2One n a b c d =
      (-1 : K) ^ n * (((ascPochhammer K n).eval a * (ascPochhammer K n).eval b) /
        ((ascPochhammer K n).eval c * (ascPochhammer K n).eval d)) *
      terminating3F2One n (1 - c - n) (1 - d - n) (1 - a - n) (1 - b - n) := by
  rw [terminating3F2One_eq_sum, terminating3F2One_eq_sum, ← sum_range_reflect]
  rw [mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub]
  have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfnk : ((n - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hneg_nk := ascPochhammer_eval_neg_natCast_eq (R := K) n (n - k)
  have hneg_k := ascPochhammer_eval_neg_natCast_eq (R := K) n k
  have hchoose : (n.choose (n - k) : K) = (n.choose k : K) := by
    exact_mod_cast Nat.choose_symm hkn
  have hcnk : (ascPochhammer K (n - k)).eval c ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le (Nat.sub_le n k) hc
  have hdnk : (ascPochhammer K (n - k)).eval d ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le (Nat.sub_le n k) hd
  have h1ak : (ascPochhammer K k).eval (1 - a - n) ≠ 0 :=
    ascPochhammer_eval_one_sub_sub_nat_ne_zero hkn ha
  have h1bk : (ascPochhammer K k).eval (1 - b - n) ≠ 0 :=
    ascPochhammer_eval_one_sub_sub_nat_ne_zero hkn hb
  have h1ck : (ascPochhammer K k).eval (1 - c - n) ≠ 0 :=
    ascPochhammer_eval_one_sub_sub_nat_ne_zero hkn hc
  have h1dk : (ascPochhammer K k).eval (1 - d - n) ≠ 0 :=
    ascPochhammer_eval_one_sub_sub_nat_ne_zero hkn hd
  have ha_eq := ascPochhammer_eval_eq_neg_one_pow_mul hkn a
  have hb_eq := ascPochhammer_eval_eq_neg_one_pow_mul hkn b
  have hc_eq := ascPochhammer_eval_eq_neg_one_pow_mul hkn c
  have hd_eq := ascPochhammer_eval_eq_neg_one_pow_mul hkn d
  have hpow : (-1 : K) ^ (n - k) = (-1 : K) ^ n * (-1 : K) ^ k := by
    have : (-1 : K) ^ n = (-1 : K) ^ (n - k) * (-1 : K) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    calc (-1 : K) ^ (n - k) = (-1 : K) ^ (n - k) * ((-1 : K) ^ k) ^ 2 := by
            rw [neg_one_pow_sq, mul_one]
      _ = ((-1 : K) ^ (n - k) * (-1 : K) ^ k) * (-1 : K) ^ k := by ring
      _ = (-1 : K) ^ n * (-1 : K) ^ k := by rw [← this]
  rw [hneg_nk, hneg_k, hchoose, hpow, ha_eq, hb_eq, hc_eq, hd_eq]
  field_simp [hfk, hfnk, hcnk, hdnk, h1ak, h1bk, h1ck, h1dk]

/-- **Sheppard's transformation `(A.6)` (`\label{A6}`)**:
${}_3F_2(-n, a, b; c, d; 1) = \frac{(c - a)_n}{(c)_n} {}_3F_2(-n, a, d - b; d, a - c - n + 1; 1)$
when `(c)_n, (d)_n, (a - c - n + 1)_n ≠ 0`. -/
theorem thomae_A6 (n : ℕ) (a b c d : K)
    (hc : (ascPochhammer K n).eval c ≠ 0) (hd : (ascPochhammer K n).eval d ≠ 0)
    (hac : (ascPochhammer K n).eval (a - c - n + 1) ≠ 0) :
    terminating3F2One n a b c d =
      ((ascPochhammer K n).eval (c - a) / (ascPochhammer K n).eval c) *
        terminating3F2One n a (d - b) d (a - c - n + 1) := by
  have hca_eq : (ascPochhammer K n).eval (c - a) =
      (-1 : K) ^ n * (ascPochhammer K n).eval (a - c - n + 1) := by
    simpa only [show 1 - (a - c - (n : K) + 1) - (n : K) = c - a by ring] using
      ascPochhammer_eval_one_sub_sub_nat n (a - c - n + 1)
  rw [terminating3F2One_eq_sum, terminating3F2One_eq_sum, mul_sum]
  have hexpand : ∀ k ∈ range (n + 1),
      ((ascPochhammer K n).eval (c - a) / (ascPochhammer K n).eval c) *
        (((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval a *
          (ascPochhammer K k).eval (d - b)) /
        ((k.factorial : K) * (ascPochhammer K k).eval d *
          (ascPochhammer K k).eval (a - c - n + 1))) =
      ∑ j ∈ range (k + 1),
        (-1 : K) ^ (n + k + j) * (n.choose j : K) * ((n - j).choose (k - j) : K) *
        ((ascPochhammer K n).eval (a - c - n + 1) / (ascPochhammer K n).eval c) *
        ((ascPochhammer K k).eval a * (ascPochhammer K j).eval b) /
        ((ascPochhammer K j).eval d * (ascPochhammer K k).eval (a - c - n + 1)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hdk : (ascPochhammer K k).eval d ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkn hd
    have hack : (ascPochhammer K k).eval (a - c - n + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le hkn hac
    have hneg_k := ascPochhammer_eval_neg_natCast_eq (R := K) n k
    have hdb : (ascPochhammer K k).eval (d - b) =
        ∑ j ∈ range (k + 1), (k.choose j : K) * (-1 : K) ^ j *
          (ascPochhammer K j).eval b * (ascPochhammer K (k - j)).eval (d + j) := by
      simpa only [sub_sub_cancel] using (sum_choose_neg_one_pow_ascPochhammer (d - b) d k).symm
    rw [hca_eq, hneg_k, hdb, mul_sum, sum_div, mul_sum]
    refine sum_congr (M := K) rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hdj : (ascPochhammer K j).eval d ≠ 0 := ascPochhammer_eval_ne_zero_of_le hjk hdk
    have hd_tail : (ascPochhammer K (k - j)).eval (d + j) ≠ 0 :=
      ascPochhammer_eval_shift_ne_zero_of_le hjk hdk
    have hcomb : (n.choose k : K) * (k.choose j : K) =
        (n.choose j : K) * ((n - j).choose (k - j) : K) := by
      simpa only [Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → K) (Nat.choose_mul (n := n) (k := k) (s := j) hjk)
    have hdsplit : (ascPochhammer K k).eval d =
        (ascPochhammer K j).eval d * (ascPochhammer K (k - j)).eval (d + j) :=
      ascPochhammer_eval_split hjk d
    have hpow : (-1 : K) ^ n * (-1 : K) ^ k * (-1 : K) ^ j = (-1 : K) ^ (n + k + j) := by
      rw [pow_add, pow_add]
    rw [hdsplit]
    field_simp [hfk, hdj, hd_tail, hack, hc]
    calc (-1 : K) ^ n * (-1 : K) ^ k * (n.choose k : K) * (ascPochhammer K k).eval a *
            (k.choose j : K) * (-1 : K) ^ j * (ascPochhammer K j).eval b
        = (-1 : K) ^ (n + k + j) *
            ((n.choose j : K) * ((n - j).choose (k - j) : K)) *
            (ascPochhammer K k).eval a * (ascPochhammer K j).eval b := by
          calc (-1 : K) ^ n * (-1 : K) ^ k * (n.choose k : K) * (ascPochhammer K k).eval a *
                  (k.choose j : K) * (-1 : K) ^ j * (ascPochhammer K j).eval b
              = ((-1 : K) ^ n * (-1 : K) ^ k * (-1 : K) ^ j) *
                  ((n.choose k : K) * (k.choose j : K)) *
                  (ascPochhammer K k).eval a * (ascPochhammer K j).eval b := by ring
            _ = _ := by rw [hpow, hcomb]
      _ = _ := by ring
  have hswap := sum_range_triangle_swap (M := K) n (fun j k ↦
    (-1 : K) ^ (n + k + j) * (n.choose j : K) * ((n - j).choose (k - j) : K) *
      ((ascPochhammer K n).eval (a - c - n + 1) / (ascPochhammer K n).eval c) *
      ((ascPochhammer K k).eval a * (ascPochhammer K j).eval b) /
      ((ascPochhammer K j).eval d * (ascPochhammer K k).eval (a - c - n + 1)))
  rw [sum_congr rfl hexpand, hswap]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hfj : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hcj : (ascPochhammer K j).eval c ≠ 0 := ascPochhammer_eval_ne_zero_of_le hjn hc
  have hdj : (ascPochhammer K j).eval d ≠ 0 := ascPochhammer_eval_ne_zero_of_le hjn hd
  have hacj : (ascPochhammer K j).eval (a - c - n + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le hjn hac
  have hac_tail : (ascPochhammer K (n - j)).eval (a - c - n + 1 + j) ≠ 0 :=
    ascPochhammer_eval_shift_ne_zero_of_le hjn hac
  have hcnj : (ascPochhammer K (n - j)).eval (c + j) ≠ 0 :=
    ascPochhammer_eval_shift_ne_zero_of_le hjn hc
  have hinner :
      ∑ m ∈ range (n - j + 1),
        (-1 : K) ^ (n + (j + m) + j) * (n.choose j : K) * ((n - j).choose (j + m - j) : K) *
          ((ascPochhammer K n).eval (a - c - n + 1) / (ascPochhammer K n).eval c) *
          ((ascPochhammer K (j + m)).eval a * (ascPochhammer K j).eval b) /
          ((ascPochhammer K j).eval d * (ascPochhammer K (j + m)).eval (a - c - n + 1)) =
      ((-1 : K) ^ n * (n.choose j : K) *
          ((ascPochhammer K n).eval (a - c - n + 1) / (ascPochhammer K n).eval c) *
          ((ascPochhammer K j).eval a * (ascPochhammer K j).eval b) /
          ((ascPochhammer K j).eval d * (ascPochhammer K j).eval (a - c - n + 1))) *
        ∑ m ∈ range (n - j + 1),
          (((ascPochhammer K m).eval (-((n - j : ℕ) : K)) * (ascPochhammer K m).eval (a + j)) /
            ((m.factorial : K) * (ascPochhammer K m).eval (a - c - n + 1 + j))) := by
    rw [mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmnj : m ≤ n - j := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hfm : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hacm : (ascPochhammer K m).eval (a - c - n + 1 + j) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le hmnj hac_tail
    have hneg_m := ascPochhammer_eval_neg_natCast_eq (R := K) (n - j) m
    have hpow_m : (-1 : K) ^ (n + (j + m) + j) = (-1 : K) ^ n * (-1 : K) ^ m := by
      calc (-1 : K) ^ (n + (j + m) + j)
          = (-1 : K) ^ n * (((-1 : K) ^ j) ^ 2 * (-1 : K) ^ m) := by
            rw [pow_add, pow_add, pow_add]; ring
        _ = (-1 : K) ^ n * (-1 : K) ^ m := by rw [neg_one_pow_sq, one_mul]
    rw [Nat.add_sub_cancel_left, hneg_m, ascPochhammer_eval_add j m a,
      ascPochhammer_eval_add j m (a - c - n + 1)]
    field_simp [hfm, hacm, hdj, hacj, hc]
    calc (-1 : K) ^ (n + (j + m) + j) * (n.choose j : K) * ((n - j).choose m : K) *
            (ascPochhammer K j).eval a * (ascPochhammer K m).eval (a + j) *
            (ascPochhammer K j).eval b
        = ((-1 : K) ^ n * (-1 : K) ^ m) * (n.choose j : K) * ((n - j).choose m : K) *
            (ascPochhammer K j).eval a * (ascPochhammer K m).eval (a + j) *
            (ascPochhammer K j).eval b := by rw [hpow_m]
      _ = _ := by ring
  have hinner_simp :
      ∑ m ∈ range (n - j + 1),
        (((ascPochhammer K m).eval (-((n - j : ℕ) : K)) * (ascPochhammer K m).eval (a + j)) /
          ((m.factorial : K) * (ascPochhammer K m).eval (a - c - n + 1 + j))) =
      ((-1 : K) ^ (n - j) * (ascPochhammer K (n - j)).eval (c + j)) /
        (ascPochhammer K (n - j)).eval (a - c - n + 1 + j) := by
    have hrefl : (ascPochhammer K (n - j)).eval (1 - (c + (j : K)) - ((n - j : ℕ) : K)) =
        (-1 : K) ^ (n - j) * (ascPochhammer K (n - j)).eval (c + j) :=
      ascPochhammer_eval_one_sub_sub_nat (n - j) (c + j)
    rw [eq_div_iff hac_tail, sum_mul]
    have hsum :
        ∑ m ∈ range (n - j + 1),
          (((ascPochhammer K m).eval (-((n - j : ℕ) : K)) * (ascPochhammer K m).eval (a + j)) /
            ((m.factorial : K) * (ascPochhammer K m).eval (a - c - n + 1 + j))) *
          (ascPochhammer K (n - j)).eval (a - c - n + 1 + j) =
        ∑ m ∈ range (n - j + 1),
          ((n - j).choose m : K) * (-1 : K) ^ m *
            (ascPochhammer K m).eval (a + j) *
            (ascPochhammer K (n - j - m)).eval (a - c - n + 1 + j + m) := by
      refine sum_congr rfl fun m hm ↦ ?_
      have hmnj : m ≤ n - j := Nat.lt_succ_iff.mp (mem_range.mp hm)
      have hfm : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hacm : (ascPochhammer K m).eval (a - c - n + 1 + j) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_le hmnj hac_tail
      have hneg_m := ascPochhammer_eval_neg_natCast_eq (R := K) (n - j) m
      rw [hneg_m, ascPochhammer_eval_split hmnj (a - c - n + 1 + j)]
      field_simp [hfm, hacm]
    rw [hsum]
    have halt := sum_choose_neg_one_pow_ascPochhammer
      (1 - (c + (j : K)) - ((n - j : ℕ) : K)) (a - c - n + 1 + j) (n - j)
    rw [show (a - c - (n : K) + 1 + (j : K)) - (1 - (c + (j : K)) - ((n - j : ℕ) : K)) =
        a + (j : K) by rw [Nat.cast_sub hjn]; ring] at halt
    rw [halt, hrefl]
  rw [hinner, hinner_simp]
  have hneg_j := ascPochhammer_eval_neg_natCast_eq (R := K) n j
  rw [hneg_j, ascPochhammer_eval_split hjn c, ascPochhammer_eval_split hjn (a - c - n + 1)]
  field_simp [hfj, hcj, hdj, hacj, hac_tail, hcnj, hc]
  symm
  have h1 : (-1 : K) ^ n = (-1 : K) ^ (n - j) * (-1 : K) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjn]
  calc (n.choose j : K) * (ascPochhammer K j).eval a * (ascPochhammer K j).eval b *
          (-1 : K) ^ n * (-1 : K) ^ (n - j)
      = (n.choose j : K) * (ascPochhammer K j).eval a * (ascPochhammer K j).eval b *
          (((-1 : K) ^ (n - j)) ^ 2 * (-1 : K) ^ j) := by rw [h1]; ring
    _ = _ := by rw [neg_one_pow_sq]; ring

/-- **Thomae transformation `(A.1)` (`\label{A1}`)**: iterating Sheppard's transformation
`(A.6)` twice. -/
theorem thomae_A1 (n : ℕ) (a b c d : K)
    (hc : (ascPochhammer K n).eval c ≠ 0) (hd : (ascPochhammer K n).eval d ≠ 0)
    (hac : (ascPochhammer K n).eval (a - c - n + 1) ≠ 0)
    (had : (ascPochhammer K n).eval (a - d - n + 1) ≠ 0) :
    terminating3F2One n a b c d =
      (((ascPochhammer K n).eval (c - a) * (ascPochhammer K n).eval (d - a)) /
        ((ascPochhammer K n).eval c * (ascPochhammer K n).eval d)) *
      terminating3F2One n a (a + b - c - d - n + 1) (a - c - n + 1) (a - d - n + 1) := by
  rw [thomae_A6 n a b c d hc hd hac, thomae_A6 n a (d - b) d (a - c - n + 1) hd hac had]
  have hparam : (a - c - (n : K) + 1) - (d - b) = a + b - c - d - n + 1 := by ring
  rw [hparam]; ring

/-- **Thomae transformation `(A.7)` (`\label{A7}`)**: applying `(A.6)` twice with swapped
arguments. -/
theorem thomae_A7 (n : ℕ) (a b c d : K)
    (hb : (ascPochhammer K n).eval b ≠ 0)
    (hc : (ascPochhammer K n).eval c ≠ 0) (hd : (ascPochhammer K n).eval d ≠ 0)
    (hac : (ascPochhammer K n).eval (a - c - n + 1) ≠ 0) :
    terminating3F2One n a b c d =
      (((ascPochhammer K n).eval (c - a) * (ascPochhammer K n).eval b) /
        ((ascPochhammer K n).eval c * (ascPochhammer K n).eval d)) *
      terminating3F2One n (d - b) (1 - c - n) (1 - b - n) (a - c - n + 1) := by
  have h1b : (ascPochhammer K n).eval (1 - b - n) ≠ 0 :=
    ascPochhammer_eval_one_sub_sub_nat_all_ne_zero hb
  rw [thomae_A6 n a b c d hc hd hac, terminating3F2One_swap_upper n a (d - b)]
  rw [thomae_A6 n (d - b) a d (a - c - n + 1) hd hac (by
    simpa only [show (d - b) - d - (n : K) + 1 = 1 - b - n by ring] using h1b)]
  have hparam1 : d - (d - b) = b := by ring
  have hparam2 : (a - c - (n : K) + 1) - a = 1 - c - n := by ring
  have hparam3 : (d - b) - d - (n : K) + 1 = 1 - b - n := by ring
  rw [hparam1, hparam2, hparam3, terminating3F2One_swap_lower]
  ring

/-- **Thomae transformation `(A.2)` (`\label{A2}`)**: applying reversal `(A.4)` to `(A.1)`. -/
theorem thomae_A2 (n : ℕ) (a b c d : K)
    (ha : (ascPochhammer K n).eval a ≠ 0)
    (hc : (ascPochhammer K n).eval c ≠ 0) (hd : (ascPochhammer K n).eval d ≠ 0)
    (hca : (ascPochhammer K n).eval (c - a) ≠ 0)
    (hda : (ascPochhammer K n).eval (d - a) ≠ 0)
    (hcdab : (ascPochhammer K n).eval (c + d - a - b) ≠ 0) :
    terminating3F2One n a b c d =
      (((ascPochhammer K n).eval a * (ascPochhammer K n).eval (c + d - a - b)) /
        ((ascPochhammer K n).eval c * (ascPochhammer K n).eval d)) *
      terminating3F2One n (c - a) (d - a) (1 - a - n) (c + d - a - b) := by
  have hac : (ascPochhammer K n).eval (a - c - n + 1) ≠ 0 := by
    simpa only [show 1 - (c - a) - (n : K) = a - c - n + 1 by ring] using
      ascPochhammer_eval_one_sub_sub_nat_all_ne_zero hca
  have had : (ascPochhammer K n).eval (a - d - n + 1) ≠ 0 := by
    simpa only [show 1 - (d - a) - (n : K) = a - d - n + 1 by ring] using
      ascPochhammer_eval_one_sub_sub_nat_all_ne_zero hda
  have habcd : (ascPochhammer K n).eval (a + b - c - d - n + 1) ≠ 0 := by
    simpa only [show 1 - (c + d - a - b) - (n : K) = a + b - c - d - n + 1 by ring] using
      ascPochhammer_eval_one_sub_sub_nat_all_ne_zero hcdab
  have hca_eq : (ascPochhammer K n).eval (c - a) =
      (-1 : K) ^ n * (ascPochhammer K n).eval (a - c - n + 1) := by
    simpa only [show 1 - (a - c - (n : K) + 1) - (n : K) = c - a by ring] using
      ascPochhammer_eval_one_sub_sub_nat n (a - c - n + 1)
  have hda_eq : (ascPochhammer K n).eval (d - a) =
      (-1 : K) ^ n * (ascPochhammer K n).eval (a - d - n + 1) := by
    simpa only [show 1 - (a - d - (n : K) + 1) - (n : K) = d - a by ring] using
      ascPochhammer_eval_one_sub_sub_nat n (a - d - n + 1)
  have hcdab_eq : (ascPochhammer K n).eval (c + d - a - b) =
      (-1 : K) ^ n * (ascPochhammer K n).eval (a + b - c - d - n + 1) := by
    simpa only [show 1 - (a + b - c - d - (n : K) + 1) - (n : K) = c + d - a - b by ring] using
      ascPochhammer_eval_one_sub_sub_nat n (a + b - c - d - n + 1)
  rw [thomae_A1 n a b c d hc hd hac had,
    thomae_A4 n a (a + b - c - d - n + 1) (a - c - n + 1) (a - d - n + 1) ha habcd hac had]
  have hp1 : 1 - (a - c - (n : K) + 1) - (n : K) = c - a := by ring
  have hp2 : 1 - (a - d - (n : K) + 1) - (n : K) = d - a := by ring
  have hp3 : 1 - (a + b - c - d - (n : K) + 1) - (n : K) = c + d - a - b := by ring
  rw [hp1, hp2, hp3, hca_eq, hda_eq, hcdab_eq]
  field_simp [hc, hd, hac, had]
  rw [neg_one_pow_sq]
  ring

/-- **Thomae transformation `(A.3)` (`\label{A3}`)**: applying Sheppard's transformation `(A.6)`
to `(A.2)`. -/
theorem thomae_A3 (n : ℕ) (a b c d : K)
    (ha : (ascPochhammer K n).eval a ≠ 0)
    (hc : (ascPochhammer K n).eval c ≠ 0) (hd : (ascPochhammer K n).eval d ≠ 0)
    (hca : (ascPochhammer K n).eval (c - a) ≠ 0)
    (hda : (ascPochhammer K n).eval (d - a) ≠ 0)
    (hcdab : (ascPochhammer K n).eval (c + d - a - b) ≠ 0) :
    terminating3F2One n a b c d =
      ((ascPochhammer K n).eval (c + d - a - b) / (ascPochhammer K n).eval c) *
        terminating3F2One n (d - a) (d - b) d (c + d - a - b) := by
  have h1a : (ascPochhammer K n).eval (1 - a - n) ≠ 0 :=
    ascPochhammer_eval_one_sub_sub_nat_all_ne_zero ha
  have h1a_eq : (ascPochhammer K n).eval (1 - a - n) =
      (-1 : K) ^ n * (ascPochhammer K n).eval a :=
    ascPochhammer_eval_one_sub_sub_nat n a
  have h1d_eq : (ascPochhammer K n).eval (1 - d - n) =
      (-1 : K) ^ n * (ascPochhammer K n).eval d :=
    ascPochhammer_eval_one_sub_sub_nat n d
  rw [thomae_A2 n a b c d ha hc hd hca hda hcdab,
    terminating3F2One_swap_upper n (c - a) (d - a)]
  rw [thomae_A6 n (d - a) (c - a) (1 - a - n) (c + d - a - b) h1a hcdab (by
    simpa only [show (d - a) - (1 - a - (n : K)) - (n : K) + 1 = d by ring] using hd)]
  have hp1 : (1 - a - (n : K)) - (d - a) = 1 - d - n := by ring
  have hp2 : (c + d - a - b) - (c - a) = d - b := by ring
  have hp3 : (d - a) - (1 - a - (n : K)) - (n : K) + 1 = d := by ring
  rw [hp1, hp2, hp3, terminating3F2One_swap_lower, h1d_eq, h1a_eq]
  field_simp [ha, hc, hd]

/-- **Thomae transformation `(A.5)` (`\label{A5}`)**: derived from `(A.7)` and `(A.6)` (with
restored `+ 1` shift in
the upper parameter `a + b - c - d - n + 1`). -/
theorem thomae_A5 (n : ℕ) (a b c d : K)
    (ha : (ascPochhammer K n).eval a ≠ 0)
    (hc : (ascPochhammer K n).eval c ≠ 0) (hd : (ascPochhammer K n).eval d ≠ 0)
    (had : (ascPochhammer K n).eval (a - d - n + 1) ≠ 0)
    (hbd : (ascPochhammer K n).eval (b - d - n + 1) ≠ 0) :
    terminating3F2One n a b c d =
      (-1 : K) ^ n * (((ascPochhammer K n).eval (d - a) * (ascPochhammer K n).eval (d - b)) /
        ((ascPochhammer K n).eval c * (ascPochhammer K n).eval d)) *
      terminating3F2One n (1 - d - n) (a + b - c - d - n + 1)
        (a - d - n + 1) (b - d - n + 1) := by
  have h1a : (ascPochhammer K n).eval (1 - a - n) ≠ 0 :=
    ascPochhammer_eval_one_sub_sub_nat_all_ne_zero ha
  have hda : (ascPochhammer K n).eval (d - a) =
      (-1 : K) ^ n * (ascPochhammer K n).eval (a - d - n + 1) := by
    simpa only [show 1 - (a - d - (n : K) + 1) - (n : K) = d - a by ring] using
      ascPochhammer_eval_one_sub_sub_nat n (a - d - n + 1)
  have h1a_eq : (ascPochhammer K n).eval (1 - a - n) =
      (-1 : K) ^ n * (ascPochhammer K n).eval a :=
    ascPochhammer_eval_one_sub_sub_nat n a
  rw [terminating3F2One_swap_upper n a b c d, terminating3F2One_swap_lower n b a c d,
    thomae_A7 n b a d c ha hd hc hbd, terminating3F2One_swap_upper n (c - a) (1 - d - n)]
  rw [thomae_A6 n (1 - d - n) (c - a) (1 - a - n) (b - d - n + 1) h1a hbd (by
    simpa only [show (1 - d - (n : K)) - (1 - a - (n : K)) - (n : K) + 1 = a - d - n + 1 by ring]
      using had)]
  have hparam1 : (1 - a - (n : K)) - (1 - d - (n : K)) = d - a := by ring
  have hparam2 : (b - d - (n : K) + 1) - (c - a) = a + b - c - d - n + 1 := by ring
  have hparam3 : (1 - d - (n : K)) - (1 - a - (n : K)) - (n : K) + 1 = a - d - n + 1 := by ring
  rw [hparam1, hparam2, hparam3, terminating3F2One_swap_lower, hda, h1a_eq]
  field_simp [ha, hc, hd, had]
  rw [neg_one_pow_sq]
  ring

end Thomae

section Terminating2F1

variable {K : Type*} [Field K] [CharZero K]

/-- **Terminating Pfaff transformation**:
${}_2F_1(-n, a; c; z) = (1 - z)^n {}_2F_1(-n, c - a; c; \frac{z}{z - 1})$ for $z \ne 1$ and
`(c)_n ≠ 0`. -/
theorem terminating2F1_pfaff (n : ℕ) (a c z : K) (hz : z ≠ 1)
    (hc : (ascPochhammer K n).eval c ≠ 0) :
    terminating2F1 n a c z =
      (1 - z) ^ n * terminating2F1 n (c - a) c (z / (z - 1)) := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [terminating2F1_eq_sum, terminating2F1_eq_sum, mul_sum]
  have hexpand : ∀ k ∈ range (n + 1),
      (1 - z) ^ n *
        ((((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (c - a)) /
          ((k.factorial : K) * (ascPochhammer K k).eval c)) * (z / (z - 1)) ^ k) =
      ∑ m ∈ range (n - k + 1),
        (-1 : K) ^ m * (n.choose k : K) * ((n - k).choose m : K) *
        ((ascPochhammer K k).eval (c - a) / (ascPochhammer K k).eval c) * z ^ (k + m) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hck : (ascPochhammer K k).eval c ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkn hc
    have hneg_k := ascPochhammer_eval_neg_natCast_eq (R := K) n k
    have h1z_pow : (1 - z) ^ n * (z / (z - 1)) ^ k =
        (-1 : K) ^ k * (1 - z) ^ (n - k) * z ^ k := by
      have h1z_eq : 1 - z = -(z - 1) := by ring
      have hpow_z1 : (z - 1) ^ n = (z - 1) ^ k * (z - 1) ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      calc (1 - z) ^ n * (z / (z - 1)) ^ k
          = (-(z - 1)) ^ n * (z ^ k / (z - 1) ^ k) := by rw [h1z_eq, div_pow]
        _ = (-1 : K) ^ n * (z - 1) ^ n * z ^ k / (z - 1) ^ k := by rw [neg_pow]; ring
        _ = (-1 : K) ^ n * (z - 1) ^ (n - k) * z ^ k := by
            rw [hpow_z1]; field_simp [hz1]
        _ = ((-1 : K) ^ k * (-1 : K) ^ (n - k)) * (z - 1) ^ (n - k) * z ^ k := by
            rw [← pow_add, Nat.add_sub_of_le hkn]
        _ = (-1 : K) ^ k * (1 - z) ^ (n - k) * z ^ k := by
            have hneg_1z : (-(z - 1)) ^ (n - k) = (1 - z) ^ (n - k) := by congr 1; ring
            rw [← hneg_1z, neg_pow (z - 1) (n - k)]; ring
    have hbinom : (1 - z) ^ (n - k) =
        ∑ m ∈ range (n - k + 1), ((n - k).choose m : K) * (-1 : K) ^ m * z ^ m := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [one_pow, mul_one, neg_pow]
      ring
    rw [hneg_k]
    calc (1 - z) ^ n *
            ((-1 : K) ^ k * (n.choose k : K) * (k.factorial : K) *
              (ascPochhammer K k).eval (c - a) /
              ((k.factorial : K) * (ascPochhammer K k).eval c) * (z / (z - 1)) ^ k)
        = (-1 : K) ^ k * ((n.choose k : K) * (ascPochhammer K k).eval (c - a) /
            (ascPochhammer K k).eval c) * ((1 - z) ^ n * (z / (z - 1)) ^ k) := by
          field_simp [hfk, hck]
      _ = (-1 : K) ^ k * ((n.choose k : K) * (ascPochhammer K k).eval (c - a) /
            (ascPochhammer K k).eval c) *
          ((-1 : K) ^ k * (1 - z) ^ (n - k) * z ^ k) := by
          rw [h1z_pow]
      _ = (-1 : K) ^ k * ((n.choose k : K) * (ascPochhammer K k).eval (c - a) /
            (ascPochhammer K k).eval c) *
          ((-1 : K) ^ k *
            (∑ m ∈ range (n - k + 1), ((n - k).choose m : K) * (-1 : K) ^ m * z ^ m) *
            z ^ k) := by
          rw [hbinom]
      _ = ∑ m ∈ range (n - k + 1),
            (-1 : K) ^ m * (n.choose k : K) * ((n - k).choose m : K) *
            ((ascPochhammer K k).eval (c - a) / (ascPochhammer K k).eval c) * z ^ (k + m) := by
          rw [mul_sum, sum_mul, mul_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          calc (-1 : K) ^ k * ((n.choose k : K) * (ascPochhammer K k).eval (c - a) /
                  (ascPochhammer K k).eval c) *
                ((-1 : K) ^ k * (((n - k).choose m : K) * (-1 : K) ^ m * z ^ m) * z ^ k)
              = ((-1 : K) ^ k) ^ 2 * ((-1 : K) ^ m * (n.choose k : K) * ((n - k).choose m : K) *
                  ((ascPochhammer K k).eval (c - a) / (ascPochhammer K k).eval c) *
                  (z ^ m * z ^ k)) := by ring
            _ = _ := by rw [neg_one_pow_sq, ← pow_add, Nat.add_comm m k]; ring
  have hswap := sum_range_triangle_swap (M := K) n (fun k r ↦
    (-1 : K) ^ (r - k) * (n.choose k : K) * ((n - k).choose (r - k) : K) *
      ((ascPochhammer K k).eval (c - a) / (ascPochhammer K k).eval c) * z ^ r)
  have hswap' :
      ∑ k ∈ range (n + 1), ∑ m ∈ range (n - k + 1),
        (-1 : K) ^ m * (n.choose k : K) * ((n - k).choose m : K) *
        ((ascPochhammer K k).eval (c - a) / (ascPochhammer K k).eval c) * z ^ (k + m) =
      ∑ r ∈ range (n + 1), ∑ k ∈ range (r + 1),
        (-1 : K) ^ (r - k) * (n.choose k : K) * ((n - k).choose (r - k) : K) *
        ((ascPochhammer K k).eval (c - a) / (ascPochhammer K k).eval c) * z ^ r := by
    simpa only [Nat.add_sub_cancel_left] using hswap.symm
  rw [sum_congr rfl hexpand, hswap']
  refine sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hfr : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hcr : (ascPochhammer K r).eval c ≠ 0 := ascPochhammer_eval_ne_zero_of_le hrn hc
  have hneg_r := ascPochhammer_eval_neg_natCast_eq (R := K) n r
  have hinner :
      ∑ k ∈ range (r + 1),
        (-1 : K) ^ (r - k) * (n.choose k : K) * ((n - k).choose (r - k) : K) *
        ((ascPochhammer K k).eval (c - a) / (ascPochhammer K k).eval c) * z ^ r =
      ((-1 : K) ^ r * (n.choose r : K) * z ^ r / (ascPochhammer K r).eval c) *
        ∑ k ∈ range (r + 1),
          (r.choose k : K) * (-1 : K) ^ k *
          (ascPochhammer K k).eval (c - a) * (ascPochhammer K (r - k)).eval (c + k) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hck : (ascPochhammer K k).eval c ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkr hcr
    have hcrk : (ascPochhammer K (r - k)).eval (c + k) ≠ 0 :=
      ascPochhammer_eval_shift_ne_zero_of_le hkr hcr
    have hcomb : (n.choose k : K) * ((n - k).choose (r - k) : K) =
        (n.choose r : K) * (r.choose k : K) := by
      simpa only [Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → K) (Nat.choose_mul (n := n) (k := r) (s := k) hkr).symm
    have hpow : (-1 : K) ^ (r - k) = (-1 : K) ^ r * (-1 : K) ^ k := by
      have : (-1 : K) ^ r = (-1 : K) ^ (r - k) * (-1 : K) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkr]
      calc (-1 : K) ^ (r - k) = (-1 : K) ^ (r - k) * ((-1 : K) ^ k) ^ 2 := by
              rw [neg_one_pow_sq, mul_one]
        _ = ((-1 : K) ^ (r - k) * (-1 : K) ^ k) * (-1 : K) ^ k := by ring
        _ = (-1 : K) ^ r * (-1 : K) ^ k := by rw [← this]
    rw [ascPochhammer_eval_split hkr c]
    field_simp [hck, hcr, hcrk]
    calc (-1 : K) ^ (r - k) * (n.choose k : K) * ((n - k).choose (r - k) : K) *
            (ascPochhammer K k).eval (c - a) * z ^ r
        = ((-1 : K) ^ r * (-1 : K) ^ k) * ((n.choose k : K) * ((n - k).choose (r - k) : K)) *
            (ascPochhammer K k).eval (c - a) * z ^ r := by rw [hpow]; ring
      _ = ((-1 : K) ^ r * (-1 : K) ^ k) * ((n.choose r : K) * (r.choose k : K)) *
            (ascPochhammer K k).eval (c - a) * z ^ r := by rw [hcomb]
      _ = _ := by ring
  rw [hinner, sum_choose_neg_one_pow_ascPochhammer a c r, hneg_r]
  field_simp [hfr, hcr]

/-- **Terminating ${}_2F_1$ reversal transformation**:
${}_2F_1(-n, a; c; z) = \frac{(a)_n}{(c)_n} (-z)^n {}_2F_1(-n, 1 - c - n; 1 - a - n; z^{-1})$
for $z \ne 0$, `(a)_n ≠ 0`, and `(c)_n ≠ 0`. -/
theorem terminating2F1_reversal (n : ℕ) (a c z : K) (hz : z ≠ 0)
    (ha : (ascPochhammer K n).eval a ≠ 0)
    (hc : (ascPochhammer K n).eval c ≠ 0) :
    terminating2F1 n a c z =
      ((ascPochhammer K n).eval a / (ascPochhammer K n).eval c) * (-z) ^ n *
        terminating2F1 n (1 - c - n) (1 - a - n) z⁻¹ := by
  rw [terminating2F1_eq_sum, terminating2F1_eq_sum, ← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub]
  have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfnk : ((n - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hneg_nk := ascPochhammer_eval_neg_natCast_eq (R := K) n (n - k)
  have hneg_k := ascPochhammer_eval_neg_natCast_eq (R := K) n k
  have hchoose : (n.choose (n - k) : K) = (n.choose k : K) := by
    exact_mod_cast Nat.choose_symm hkn
  have hcnk : (ascPochhammer K (n - k)).eval c ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le (Nat.sub_le n k) hc
  have h1ak : (ascPochhammer K k).eval (1 - a - n) ≠ 0 :=
    ascPochhammer_eval_one_sub_sub_nat_ne_zero hkn ha
  have h1ck : (ascPochhammer K k).eval (1 - c - n) ≠ 0 :=
    ascPochhammer_eval_one_sub_sub_nat_ne_zero hkn hc
  have ha_eq := ascPochhammer_eval_eq_neg_one_pow_mul hkn a
  have hc_eq := ascPochhammer_eval_eq_neg_one_pow_mul hkn c
  have hpow : (-1 : K) ^ (n - k) * z ^ (n - k) = (-z) ^ n * (-1 : K) ^ k * (z⁻¹) ^ k := by
    have h1 : (-1 : K) ^ n = (-1 : K) ^ (n - k) * (-1 : K) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    have hz1 : z ^ n = z ^ (n - k) * z ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    calc (-1 : K) ^ (n - k) * z ^ (n - k)
        = (-1 : K) ^ (n - k) * z ^ (n - k) * (((-1 : K) ^ k) ^ 2 * (z * z⁻¹) ^ k) := by
          rw [neg_one_pow_sq, mul_inv_cancel₀ hz, one_pow, mul_one, mul_one]
      _ = ((-1 : K) ^ (n - k) * (-1 : K) ^ k) * (z ^ (n - k) * z ^ k) *
            (-1 : K) ^ k * (z⁻¹) ^ k := by
          rw [mul_pow]; ring
      _ = (-1 : K) ^ n * z ^ n * (-1 : K) ^ k * (z⁻¹) ^ k := by rw [← h1, ← hz1]
      _ = (-z) ^ n * (-1 : K) ^ k * (z⁻¹) ^ k := by rw [neg_pow z n]
  rw [hneg_nk, hneg_k, hchoose, ha_eq, hc_eq]
  field_simp [hfk, hfnk, hcnk, h1ak, h1ck, hc]
  calc (-1 : K) ^ (n - k) * (n.choose k : K) * (ascPochhammer K (n - k)).eval a * z ^ (n - k)
      = (n.choose k : K) * (ascPochhammer K (n - k)).eval a *
          ((-1 : K) ^ (n - k) * z ^ (n - k)) := by ring
    _ = (n.choose k : K) * (ascPochhammer K (n - k)).eval a *
          ((-z) ^ n * (-1 : K) ^ k * (z⁻¹) ^ k) := by rw [hpow]
    _ = _ := by simp only [one_div]; ring

end Terminating2F1

end Papers.arxiv_2106_15455
