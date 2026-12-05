module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hyunseok Lee,
   Seongho Park, "Some new properties on degenerate Bell polynomials", arXiv:2108.06260,
   https://arxiv.org/abs/2108.06260. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06260.DegenerateStirling

/-!
# Degenerate Absolute Stirling Numbers of the First Kind

Algebraic and analytic theory of Kim's degenerate absolute Stirling numbers of the first kind
$\genfrac{[}{]}{0pt}{}{n}{k}_\lambda$, sign relation with $S_{1, \lambda}(n, k)$, rising-factorial
basis expansions, triangular recurrence, classical $\lambda \to 0$ limits, and `[Nontrivial]`
integer separation witnesses.

## Main declarations

- `Papers.arxiv_2108_06260.degAbsStirlingFirst`,
  `Papers.arxiv_2108_06260.neg_one_pow_mul_degStirlingFirst_eq_degAbsStirlingFirst`,
  `Papers.arxiv_2108_06260.degStirlingFirst_eq_neg_one_pow_mul_degAbsStirlingFirst`:
  degenerate absolute Stirling numbers $\genfrac{[}{]}{0pt}{}{n}{k}_\lambda$ and sign relation.
- `Papers.arxiv_2108_06260.ascPochhammer_eq_sum_degAbsStirlingFirst`,
  `Papers.arxiv_2108_06260.ascPochhammer_eval_eq_sum_degAbsStirlingFirst`,
  `Papers.arxiv_2108_06260.ascPochhammer_eval_eq_sum_signed_degStirlingFirst`: rising-factorial
  expansions in $A[X]$ and $A$.
- `Papers.arxiv_2108_06260.degAbsStirlingFirst_succ_succ`,
  `Papers.arxiv_2108_06260.degAbsStirlingFirst_succ_eq_ite`: triangular recurrence.
- `Papers.arxiv_2108_06260.tendsto_degStirlingSecond_zero`,
  `Papers.arxiv_2108_06260.tendsto_degStirlingFirst_zero`,
  `Papers.arxiv_2108_06260.tendsto_degAbsStirlingFirst_zero`: classical $\lambda \to 0$ limits on
  $\mathbb{R}$.
- `Papers.arxiv_2108_06260.exists_degStirling_int_witness`: `[Nontrivial]` non-vacuity and
  separation witness on $\mathbb{Z}$.

## Source correspondence

Source file: `main.tex`:

- Equation `(9)` (`main.tex:120--129`): `degAbsStirlingFirst`,
  `ascPochhammer_eq_sum_degAbsStirlingFirst`, `ascPochhammer_eval_eq_sum_degAbsStirlingFirst`.
- Equation `(56)` (`main.tex:506--509`):
  `neg_one_pow_mul_degStirlingFirst_eq_degAbsStirlingFirst`,
  `degStirlingFirst_eq_neg_one_pow_mul_degAbsStirlingFirst`.
- Equation `(58)` (`main.tex:517--520`): `ascPochhammer_eval_eq_sum_signed_degStirlingFirst`.
- Equation `(61)` and recurrence (`main.tex:531--542`): `degAbsStirlingFirst_succ_succ`,
  `degAbsStirlingFirst_succ_eq_ite`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Finset Polynomial Filter
open scoped Topology

namespace Papers.arxiv_2108_06260

private theorem descPochhammer_comp_neg_X (A : Type*) [CommRing A] (n : ℕ) :
    (descPochhammer A n).comp (-X) = (-1 : A) ^ n • ascPochhammer A n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, mul_comp, sub_comp, X_comp, natCast_comp, ih,
      ascPochhammer_succ_right, smul_eq_C_mul, smul_eq_C_mul, pow_succ, map_mul, map_neg,
      map_one, ← C_eq_natCast]
    ring

section DegAbsStirling

variable {A : Type*} [CommRing A]

/-- Degenerate absolute Stirling numbers of the first kind
$\genfrac{[}{]}{0pt}{}{n}{k}_\lambda = \sum_{j=0}^n (-1)^{j - k} \genfrac{[}{]}{0pt}{}{n}{j}
S_2(j, k) \lambda^{j - k}$ over any commutative ring $A$. -/
def degAbsStirlingFirst (lam : A) (n k : ℕ) : A :=
  ∑ j ∈ Finset.range (n + 1),
    (-1 : A) ^ (j - k) * (Nat.stirlingFirst n j : A) * (Nat.stirlingSecond j k : A) *
      lam ^ (j - k)

/-- Unfolding identity for `degAbsStirlingFirst`. -/
theorem degAbsStirlingFirst_def (lam : A) (n k : ℕ) :
    degAbsStirlingFirst lam n k =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : A) ^ (j - k) * (Nat.stirlingFirst n j : A) * (Nat.stirlingSecond j k : A) *
          lam ^ (j - k) := rfl

/-- Base value $\genfrac{[}{]}{0pt}{}{0}{0}_\lambda = 1$. -/
theorem degAbsStirlingFirst_zero_zero (lam : A) : degAbsStirlingFirst lam 0 0 = 1 := by
  simp [degAbsStirlingFirst_def]

@[simp, grind =] theorem degAbsStirlingFirst_zero_succ (lam : A) (k : ℕ) :
    degAbsStirlingFirst lam 0 (k + 1) = 0 := by simp [degAbsStirlingFirst_def]

@[simp, grind =] theorem degAbsStirlingFirst_succ_zero (lam : A) (n : ℕ) :
    degAbsStirlingFirst lam (n + 1) 0 = 0 := by
  rw [degAbsStirlingFirst_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  cases j <;> simp

/-- Upper-triangular vanishing $\genfrac{[}{]}{0pt}{}{n}{k}_\lambda = 0$ for $n < k$. -/
theorem degAbsStirlingFirst_eq_zero_of_lt (lam : A) {n k : ℕ} (h : n < k) :
    degAbsStirlingFirst lam n k = 0 := by
  rw [degAbsStirlingFirst_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hlt : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) h
  rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]

@[simp, grind =] theorem degAbsStirlingFirst_self (lam : A) (n : ℕ) :
    degAbsStirlingFirst lam n n = 1 := by
  rw [degAbsStirlingFirst_def, Finset.sum_range_succ, Nat.stirlingFirst_self,
    Nat.stirlingSecond_self]
  simp only [Nat.cast_one, mul_one, Nat.sub_self, pow_zero]
  have hzero : ∑ j ∈ Finset.range n,
      (-1 : A) ^ (j - n) * (Nat.stirlingFirst n j : A) * (Nat.stirlingSecond j n : A) *
        lam ^ (j - n) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero, mul_zero,
        zero_mul]
  rw [hzero, zero_add]

@[simp, grind =] theorem degAbsStirlingFirst_zero_left (n k : ℕ) :
    degAbsStirlingFirst (0 : A) n k = (Nat.stirlingFirst n k : A) := by
  by_cases hkn : n < k
  · rw [degAbsStirlingFirst_eq_zero_of_lt _ hkn, Nat.stirlingFirst_eq_zero_of_lt hkn,
      Nat.cast_zero]
  · rw [degAbsStirlingFirst_def, Finset.sum_eq_single k]
    · simp [Nat.stirlingSecond_self]
    · intro j _ hjk
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
      · exact (hjk rfl).elim
      · rw [zero_pow (by omega), mul_zero]
    · intro hk
      exact (hk (Finset.mem_range.mpr (by omega))).elim

/-- Ring homomorphisms preserve `degAbsStirlingFirst`. -/
@[simp] theorem degAbsStirlingFirst_map {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n k : ℕ) :
    f (degAbsStirlingFirst lam n k) = degAbsStirlingFirst (f lam) n k := by
  simp [degAbsStirlingFirst_def]

/-- Sign identity
$(-1)^{n - k} S_{1, \lambda}(n, k) = \genfrac{[}{]}{0pt}{}{n}{k}_\lambda$ over any commutative
ring $A$. -/
theorem neg_one_pow_mul_degStirlingFirst_eq_degAbsStirlingFirst (lam : A) (n k : ℕ) :
    (-1 : A) ^ (n - k) * degStirlingFirst lam n k = degAbsStirlingFirst lam n k := by
  by_cases hnk : n < k
  · rw [degStirlingFirst_eq_zero_of_lt lam hnk, mul_zero, degAbsStirlingFirst_eq_zero_of_lt lam hnk]
  · rw [degStirlingFirst_def, degAbsStirlingFirst_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjk : j < k
    · rw [Nat.stirlingSecond_eq_zero_of_lt hjk]; simp
    · have hkj : k ≤ j := not_lt.mp hjk
      rw [Nat.signedStirlingFirst_def, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast]
      have hsign : (-1 : A) ^ (n - k) * (-1 : A) ^ (n - j) = (-1 : A) ^ (j - k) := by
        rw [← pow_add]
        have hsum : n - k + (n - j) = 2 * (n - j) + (j - k) := by omega
        rw [hsum, pow_add, pow_mul, show (-1 : A) ^ 2 = 1 by ring, one_pow, one_mul]
      calc
        (-1 : A) ^ (n - k) * (((-1 : A) ^ (n - j) * (Nat.stirlingFirst n j : A)) *
            (Nat.stirlingSecond j k : A) * lam ^ (j - k))
            = ((-1 : A) ^ (n - k) * (-1 : A) ^ (n - j)) * (Nat.stirlingFirst n j : A) *
                (Nat.stirlingSecond j k : A) * lam ^ (j - k) := by ring
        _ = (-1 : A) ^ (j - k) * (Nat.stirlingFirst n j : A) * (Nat.stirlingSecond j k : A) *
              lam ^ (j - k) := by rw [hsign]

/-- Dual sign identity
$S_{1, \lambda}(n, k) = (-1)^{n - k} \genfrac{[}{]}{0pt}{}{n}{k}_\lambda$ over any commutative
ring $A$. -/
theorem degStirlingFirst_eq_neg_one_pow_mul_degAbsStirlingFirst (lam : A) (n k : ℕ) :
    degStirlingFirst lam n k = (-1 : A) ^ (n - k) * degAbsStirlingFirst lam n k := by
  rw [← neg_one_pow_mul_degStirlingFirst_eq_degAbsStirlingFirst, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul, show (-1 : A) ^ 2 = 1 by ring, one_pow, one_mul]

/-- Polynomial basis expansion
$\langle X \rangle_n = \sum_{k=0}^n \genfrac{[}{]}{0pt}{}{n}{k}_\lambda
\langle X \rangle_{k, \lambda}$ in $A[X]$. -/
theorem ascPochhammer_eq_sum_degAbsStirlingFirst (lam : A) (n : ℕ) :
    ascPochhammer A n =
      ∑ k ∈ Finset.range (n + 1), C (degAbsStirlingFirst lam n k) * degAscPochhammer A lam k := by
  have h := congrArg (fun p : A[X] ↦ (-1 : A) ^ n • p.comp (-X))
    (descPochhammer_eq_sum_degStirlingFirst lam n)
  have hleft : (-1 : A) ^ n • (descPochhammer A n).comp (-X) = ascPochhammer A n := by
    rw [descPochhammer_comp_neg_X, smul_smul, ← pow_add, ← two_mul, pow_mul,
      show (-1 : A) ^ 2 = 1 by ring, one_pow, one_smul]
  rw [hleft, Polynomial.sum_comp, Finset.smul_sum] at h
  refine h.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_comp, C_comp, degDescPochhammer_comp_neg_X, smul_eq_C_mul, smul_eq_C_mul,
    ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  congr 2
  have hsign : (-1 : A) ^ n * (degStirlingFirst lam n k * (-1 : A) ^ k) =
      (-1 : A) ^ (n - k) * degStirlingFirst lam n k := by
    have hsplit : (-1 : A) ^ n = (-1 : A) ^ (n - k) * (-1 : A) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    calc
      (-1 : A) ^ n * (degStirlingFirst lam n k * (-1 : A) ^ k)
          = (-1 : A) ^ (n - k) * degStirlingFirst lam n k * ((-1 : A) ^ k * (-1 : A) ^ k) := by
            rw [hsplit]; ring
      _ = (-1 : A) ^ (n - k) * degStirlingFirst lam n k := by
            rw [← pow_add, ← two_mul, pow_mul, show (-1 : A) ^ 2 = 1 by ring, one_pow, mul_one]
  rw [mul_assoc ((-1 : A) ^ n), hsign, neg_one_pow_mul_degStirlingFirst_eq_degAbsStirlingFirst]

/-- Value basis expansion
$\langle x \rangle_n = \sum_{k=0}^n \genfrac{[}{]}{0pt}{}{n}{k}_\lambda
\langle x \rangle_{k, \lambda}$ over any commutative ring $A$. -/
theorem ascPochhammer_eval_eq_sum_degAbsStirlingFirst (lam x : A) (n : ℕ) :
    (ascPochhammer A n).eval x =
      ∑ k ∈ Finset.range (n + 1), degAbsStirlingFirst lam n k * degAscFactorial lam x k := by
  have h := congrArg (Polynomial.eval x) (ascPochhammer_eq_sum_degAbsStirlingFirst lam n)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    eval_degAscPochhammer] at h
  exact h

/-- Signed Stirling-first rising-factorial expansion
$\langle x \rangle_n = \sum_{k=0}^n (-1)^{n - k} S_{1, \lambda}(n, k)
\langle x \rangle_{k, \lambda}$ over any commutative ring $A$. -/
theorem ascPochhammer_eval_eq_sum_signed_degStirlingFirst (lam x : A) (n : ℕ) :
    (ascPochhammer A n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : A) ^ (n - k) * degStirlingFirst lam n k * degAscFactorial lam x k := by
  rw [ascPochhammer_eval_eq_sum_degAbsStirlingFirst]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [neg_one_pow_mul_degStirlingFirst_eq_degAbsStirlingFirst]

/-- Triangular recurrence
$\genfrac{[}{]}{0pt}{}{n + 1}{k + 1}_\lambda = \genfrac{[}{]}{0pt}{}{n}{k}_\lambda +
(n - (k + 1)\lambda) \genfrac{[}{]}{0pt}{}{n}{k + 1}_\lambda$ over any commutative ring $A$. -/
theorem degAbsStirlingFirst_succ_succ (lam : A) (n k : ℕ) :
    degAbsStirlingFirst lam (n + 1) (k + 1) =
      degAbsStirlingFirst lam n k +
        ((n : A) - ((k + 1 : ℕ) : A) * lam) * degAbsStirlingFirst lam n (k + 1) := by
  rw [← neg_one_pow_mul_degStirlingFirst_eq_degAbsStirlingFirst,
    ← neg_one_pow_mul_degStirlingFirst_eq_degAbsStirlingFirst,
    ← neg_one_pow_mul_degStirlingFirst_eq_degAbsStirlingFirst,
    Nat.succ_sub_succ_eq_sub, degStirlingFirst_succ_succ]
  by_cases hnk : n < k + 1
  · simp [degStirlingFirst_eq_zero_of_lt lam hnk]
  · have hkn : k + 1 ≤ n := not_lt.mp hnk
    have hpow : (-1 : A) ^ (n - k) = -((-1 : A) ^ (n - (k + 1))) := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]
      ring
    rw [mul_add, hpow]
    ring

/-- Unified recurrence
$\genfrac{[}{]}{0pt}{}{n + 1}{k}_\lambda = \genfrac{[}{]}{0pt}{}{n}{k - 1}_\lambda +
(n - k\lambda) \genfrac{[}{]}{0pt}{}{n}{k}_\lambda$ for all $k \in \mathbb{N}$. -/
theorem degAbsStirlingFirst_succ_eq_ite (lam : A) (n k : ℕ) :
    degAbsStirlingFirst lam (n + 1) k =
      (if k = 0 then 0 else degAbsStirlingFirst lam n (k - 1)) +
        ((n : A) - (k : A) * lam) * degAbsStirlingFirst lam n k := by
  cases k with
  | zero => cases n <;> simp
  | succ k => simpa using degAbsStirlingFirst_succ_succ lam n k

@[simp] theorem degAbsStirlingFirst_one_left (n k : ℕ) :
    degAbsStirlingFirst (1 : A) n k = if n = k then 1 else 0 := by
  rw [← neg_one_pow_mul_degStirlingFirst_eq_degAbsStirlingFirst, degStirlingFirst_one_left]
  split_ifs with h
  · subst h; simp
  · simp

end DegAbsStirling

/-! ### Classical limits and `[Nontrivial]` integer witness -/

/-- Classical limit $\lim_{\lambda \to 0} S_{2, \lambda}(n, k) = S_2(n, k)$ on $\mathbb{R}$. -/
theorem tendsto_degStirlingSecond_zero (n k : ℕ) :
    Tendsto (fun lam : ℝ ↦ degStirlingSecond lam n k) (𝓝 0)
      (𝓝 (Nat.stirlingSecond n k : ℝ)) := by
  have hc : Continuous (fun lam : ℝ ↦ degStirlingSecond lam n k) := by
    simp only [degStirlingSecond_def, degenerateStirlingFirst_def]
    fun_prop
  simpa [degStirlingSecond_zero_left] using hc.tendsto 0

/-- Classical limit $\lim_{\lambda \to 0} S_{1, \lambda}(n, k) = s(n, k)$ on $\mathbb{R}$. -/
theorem tendsto_degStirlingFirst_zero (n k : ℕ) :
    Tendsto (fun lam : ℝ ↦ degStirlingFirst lam n k) (𝓝 0)
      (𝓝 (Nat.signedStirlingFirst n k : ℝ)) := by
  have hc : Continuous (fun lam : ℝ ↦ degStirlingFirst lam n k) := by
    simp only [degStirlingFirst_def]
    fun_prop
  simpa [degStirlingFirst_zero_left] using hc.tendsto 0

/-- Classical limit
$\lim_{\lambda \to 0} \genfrac{[}{]}{0pt}{}{n}{k}_\lambda = \genfrac{[}{]}{0pt}{}{n}{k}$ on
$\mathbb{R}$. -/
theorem tendsto_degAbsStirlingFirst_zero (n k : ℕ) :
    Tendsto (fun lam : ℝ ↦ degAbsStirlingFirst lam n k) (𝓝 0)
      (𝓝 (Nat.stirlingFirst n k : ℝ)) := by
  have hc : Continuous (fun lam : ℝ ↦ degAbsStirlingFirst lam n k) := by
    simp only [degAbsStirlingFirst_def]
    fun_prop
  simpa [degAbsStirlingFirst_zero_left] using hc.tendsto 0

/-- `[Nontrivial]` non-vacuity and separation witness on $\mathbb{Z}$ for `degStirlingSecond`,
`degStirlingFirst`, and `degAbsStirlingFirst`. -/
theorem exists_degStirling_int_witness :
    Nontrivial ℤ ∧
      degStirlingSecond (2 : ℤ) 3 2 = -3 ∧
      degStirlingSecond (0 : ℤ) 3 2 = 3 ∧
      degStirlingFirst (2 : ℤ) 3 2 = 3 ∧
      degStirlingFirst (0 : ℤ) 3 2 = -3 ∧
      degAbsStirlingFirst (2 : ℤ) 3 2 = -3 ∧
      degAbsStirlingFirst (0 : ℤ) 3 2 = 3 := by
  have hs2_2 : degStirlingSecond (2 : ℤ) 3 2 = -3 := by
    rw [degStirlingSecond_succ_succ (2 : ℤ) 2 1, degStirlingSecond_succ_succ (2 : ℤ) 1 0]
    simp
  have hs2_0 : degStirlingSecond (0 : ℤ) 3 2 = 3 := by
    rw [degStirlingSecond_zero_left]; decide
  have hs1_2 : degStirlingFirst (2 : ℤ) 3 2 = 3 := by
    rw [degStirlingFirst_succ_succ (2 : ℤ) 2 1, degStirlingFirst_succ_succ (2 : ℤ) 1 0]
    simp
  have hs1_0 : degStirlingFirst (0 : ℤ) 3 2 = -3 := by
    rw [degStirlingFirst_zero_left]
    simp [Nat.signedStirlingFirst_def, Nat.stirlingFirst]
  have hsa_2 : degAbsStirlingFirst (2 : ℤ) 3 2 = -3 := by
    rw [← neg_one_pow_mul_degStirlingFirst_eq_degAbsStirlingFirst, hs1_2]
    norm_num
  have hsa_0 : degAbsStirlingFirst (0 : ℤ) 3 2 = 3 := by
    rw [degAbsStirlingFirst_zero_left]; decide
  exact ⟨inferInstance, hs2_2, hs2_0, hs1_2, hs1_0, hsa_2, hsa_0⟩

end Papers.arxiv_2108_06260
