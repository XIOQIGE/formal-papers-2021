module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
public import Papers.arxiv_2110_10796.CircleArithmeticTails

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Squarefree Second-Moment Asymptotic and Tail Bounds for $r_2$

Establishes the squarefree mean-square asymptotic and the corresponding tail estimates for the
sum-of-two-squares function `sumTwoSquares` ($r_2$) used in Section 4 (``,
``, ``) of `arXiv:2110.10796v1`:

1. **Dirichlet convolution factorization**: writing $r_2(n) = 4 a(n)$ for $n \ge 1$ with
   $a = \chi_{-4} * \zeta$ and $g = a * a$, factors $f_{\mathrm{sf}}(n) = \mu^2(n) a(n)^2$ as
   $h_{\mathrm{sf}} * g$, where $h_{\mathrm{sf}}$ is supported on prime powers $p^e$ with $e \le 5$
   and satisfies $h_{\mathrm{sf}}(p) = 0$ for every odd prime $p$.
2. **Convergence and positivity of the Euler product**: proves absolute convergence of
   $\sum_{d=1}^\infty |h_{\mathrm{sf}}(d)| d^{-3/4}$ and strict positivity of
   $\sum_{d=1}^\infty h_{\mathrm{sf}}(d) / d$ via `EulerProduct.eulerProduct`.
3. **Squarefree mean-square asymptotic (``)**: derives
   $\sum_{1 \le n \le x} g(n) = \frac{\pi^2}{16} x \log x + O(x)$ from the Gauss circle error via
   discrete Abel summation, and applies Tannery's dominated convergence theorem to obtain
   $\sum_{1 \le m \le Y} \mu^2(m) r_2(m)^2 \sim \mathfrak{h}\, Y \log Y$ with $\mathfrak{h} > 0$.
4. **Two-sided tail comparability (``–``)**: proves summability of
   $\sum_{m \ge 1} \mu^2(m) r_2(m)^2 / m^2$ and two-sided bounds of order $\log \ell / \ell$ for
   all sufficiently large $\ell$.

## Main declarations

* `Papers.arxiv_2110_10796.exists_tendsto_sum_moebiusSq_sumTwoSquares_sq`:
  the squarefree mean-square asymptotic $\sum_{1 \le m \le Y} \mu^2(m) r_2(m)^2 \sim
  \mathfrak{h} Y \log Y$ with $\mathfrak{h} > 0$ (``).
* `Papers.arxiv_2110_10796.summable_moebiusSq_mul_sumTwoSquares_sq_div_sq`:
  summability of $\sum_{m=1}^\infty \mu^2(m) r_2(m)^2 / m^2$.
* `Papers.arxiv_2110_10796.exists_tsum_tail_moebiusSq_sumTwoSquares_sq_div_sq_bounds`:
  two-sided tail bounds of order $\log \ell / \ell$ for $\sum_{m \ge \ell} \mu^2(m) r_2(m)^2 / m^2$
  (``–``).

## Source correspondence

Formalizes Section 4 (``, ``, ``) of
`main.tex` (`arXiv:2110.10796v1`).

## Formalization Notes

None.
-/

public section

open Filter
open scoped ArithmeticFunction.zeta Topology

namespace Papers.arxiv_2110_10796

/-! ### 1. Multiplicative Factorization of $\mu^2 \cdot a^2$ -/

private lemma kroneckerSym_neg_four_nat (n : ℕ) :
    TauCeti.kroneckerSym (-4) n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  have hmod : TauCeti.kroneckerSym (-4) (n : ℤ) =
      TauCeti.kroneckerSym (-4) (((n % 4 : ℕ) : ℤ)) :=
    TauCeti.kroneckerSym_mod_right' (Or.inl (by decide)) (by rw [Int.emod_neg, Int.emod_neg]; omega)
  rw [hmod, show n % 2 = (n % 4) % 2 by omega]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases h : n % 4
  · rw [Nat.cast_zero, TauCeti.kroneckerSym_zero_right]; norm_num
  · rw [Nat.cast_one, TauCeti.kroneckerSym_one_right]; norm_num
  · rw [TauCeti.kroneckerSym_eq_zero_iff.mpr (by decide)]; norm_num
  · have heq : TauCeti.kroneckerSym (-4) ((3 : ℕ) : ℤ) = TauCeti.kroneckerSym (-4) (-1) :=
      TauCeti.kroneckerSym_mod_right' (Or.inl (by decide)) (by decide)
    rw [heq, TauCeti.kroneckerSym_neg_one_right]; norm_num

private def chiFour : ArithmeticFunction ℤ where
  toFun n := TauCeti.kroneckerSym (-4) n
  map_zero' := by simp

private lemma chiFour_isMultiplicative : chiFour.IsMultiplicative :=
  ⟨by simp [chiFour], fun {_ _} _ ↦ by
    simp [chiFour, Nat.cast_mul, TauCeti.kroneckerSym_mul_right_of_ne_neg_one
      (by decide : (-4 : ℤ) ≠ -1)]⟩

private def aFun : ArithmeticFunction ℤ := chiFour * (ζ : ArithmeticFunction ℤ)

private lemma aFun_isMultiplicative : aFun.IsMultiplicative :=
  chiFour_isMultiplicative.mul ArithmeticFunction.isMultiplicative_zeta.natCast

private lemma aFun_apply (n : ℕ) : aFun n = ∑ d ∈ n.divisors, TauCeti.kroneckerSym (-4) d := by
  rw [aFun, ArithmeticFunction.coe_mul_zeta_apply]; rfl

private lemma four_mul_aFun_eq {n : ℕ} (hn : 1 ≤ n) : 4 * aFun n = (sumTwoSquares n : ℤ) := by
  rw [aFun_apply, sumTwoSquares_eq_four_mul_sum_kronecker hn]

private lemma aFun_nonneg (n : ℕ) : 0 ≤ aFun n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [aFun]
  · have := four_mul_aFun_eq (Nat.pos_of_ne_zero hn); omega

private lemma aFun_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    aFun (p ^ e) =
      if p = 2 then 1 else if p % 4 = 1 then (e : ℤ) + 1 else if e % 2 = 0 then 1 else 0 := by
  rw [aFun_apply, Nat.sum_divisors_prime_pow hp]
  have hterm : ∀ i ∈ Finset.range (e + 1),
      TauCeti.kroneckerSym (-4) ((p ^ i : ℕ) : ℤ) = (TauCeti.kroneckerSym (-4) (p : ℤ)) ^ i :=
    fun i _ ↦ by rw [Nat.cast_pow, TauCeti.kroneckerSym_pow_right]
  rw [Finset.sum_congr rfl hterm, kroneckerSym_neg_four_nat]
  rcases hp.eq_two_or_odd with rfl | hodd
  · simp only [↓reduceIte, Nat.mod_self]
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ zero_pow hi)
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos e)) h)]
    simp
  · have hp2 : p ≠ 2 := by omega
    have h2 : p % 2 ≠ 0 := by omega
    simp only [hp2, ↓reduceIte, h2]
    by_cases h1 : p % 4 = 1
    · simp [h1, Finset.sum_const, Finset.card_range]
    · simp only [h1, ↓reduceIte]
      have hsum : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i =
          if k % 2 = 0 then 1 else 0 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          by_cases hk : k % 2 = 0
          · have hk1 : (k + 1) % 2 ≠ 0 := by omega
            have hpow : (-1 : ℤ) ^ (k + 1) = -1 := Odd.neg_one_pow ⟨k / 2, by omega⟩
            simp [hk, hk1, hpow]
          · have hk1 : (k + 1) % 2 = 0 := by omega
            have hpow : (-1 : ℤ) ^ (k + 1) = 1 := Even.neg_one_pow ⟨(k + 1) / 2, by omega⟩
            simp [hk, hk1, hpow]
      exact hsum e

private def gFun : ArithmeticFunction ℤ := aFun * aFun

private lemma gFun_isMultiplicative : gFun.IsMultiplicative :=
  aFun_isMultiplicative.mul aFun_isMultiplicative

private lemma gFun_nonneg (n : ℕ) : 0 ≤ gFun n := by
  rw [gFun, ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (aFun_nonneg _) (aFun_nonneg _)

private lemma mul_apply_prime_pow (f₁ f₂ : ArithmeticFunction ℤ) {p e : ℕ} (hp : p.Prime) :
    (f₁ * f₂) (p ^ e) = ∑ j ∈ Finset.range (e + 1), f₁ (p ^ j) * f₂ (p ^ (e - j)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun a b ↦ f₁ a * f₂ b,
    Nat.sum_divisors_prime_pow hp]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hp.pos]

private lemma six_mul_sum_range_succ_mul (e : ℕ) :
    6 * ∑ i ∈ Finset.range (e + 1), ((i : ℤ) + 1) * ((e - i : ℕ) + 1 : ℤ) =
      ((e : ℤ) + 1) * ((e : ℤ) + 2) * ((e : ℤ) + 3) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.sub_self]
    have hshift : ∑ i ∈ Finset.range (e + 1), ((i : ℤ) + 1) * (((e + 1 - i : ℕ) : ℤ) + 1) =
        ∑ i ∈ Finset.range (e + 1), (((i : ℤ) + 1) * (((e - i : ℕ) : ℤ) + 1) + ((i : ℤ) + 1)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi' : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show e + 1 - i = (e - i) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
    have htri : 2 * ∑ i ∈ Finset.range (e + 1), ((i : ℤ) + 1) = ((e : ℤ) + 1) * ((e : ℤ) + 2) := by
      clear ih hshift
      induction e with
      | zero => simp
      | succ k ihk => rw [Finset.sum_range_succ, mul_add, ihk]; push_cast; ring
    rw [hshift, Finset.sum_add_distrib]
    push_cast at ih htri ⊢; linarith

private lemma gFun_prime_pow_two (e : ℕ) : gFun (2 ^ e) = (e : ℤ) + 1 := by
  rw [gFun, mul_apply_prime_pow _ _ Nat.prime_two]
  simp [aFun_prime_pow Nat.prime_two]

private lemma six_mul_gFun_prime_pow_mod_one {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (e : ℕ) :
    6 * gFun (p ^ e) = ((e : ℤ) + 1) * ((e : ℤ) + 2) * ((e : ℤ) + 3) := by
  have hp2 : p ≠ 2 := by omega
  rw [gFun, mul_apply_prime_pow _ _ hp]
  have hcongr : ∑ j ∈ Finset.range (e + 1), aFun (p ^ j) * aFun (p ^ (e - j)) =
      ∑ j ∈ Finset.range (e + 1), ((j : ℤ) + 1) * (((e - j : ℕ) : ℤ) + 1) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [aFun_prime_pow hp j, aFun_prime_pow hp (e - j)]; simp [hp2, hp1]
  rw [hcongr]
  exact six_mul_sum_range_succ_mul e

private lemma sum_range_even_mul (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1),
      (if j % 2 = 0 then (1 : ℤ) else 0) * (if (2 * m - j) % 2 = 0 then (1 : ℤ) else 0) =
      (m : ℤ) + 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hterm : ∑ j ∈ Finset.range (2 * m + 1),
        (if j % 2 = 0 then (1 : ℤ) else 0) * (if (2 * (m + 1) - j) % 2 = 0 then 1 else 0) =
        ∑ j ∈ Finset.range (2 * m + 1),
        (if j % 2 = 0 then (1 : ℤ) else 0) * (if (2 * m - j) % 2 = 0 then 1 else 0) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj' : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show (2 * (m + 1) - j) % 2 = (2 * m - j) % 2 by omega]
    have h2 : (2 * m + 1 + 1) % 2 = 0 := by omega
    have h3 : (2 * (m + 1) - (2 * m + 1 + 1)) % 2 = 0 := by omega
    rw [hterm, ih]; simp [h2, h3]

private lemma gFun_prime_pow_mod_three {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp1 : p % 4 ≠ 1)
    (e : ℕ) : gFun (p ^ e) = if e % 2 = 0 then ((e / 2 : ℕ) : ℤ) + 1 else 0 := by
  rw [gFun, mul_apply_prime_pow _ _ hp]
  have hcongr : ∑ j ∈ Finset.range (e + 1), aFun (p ^ j) * aFun (p ^ (e - j)) =
      ∑ j ∈ Finset.range (e + 1),
        (if j % 2 = 0 then (1 : ℤ) else 0) * (if (e - j) % 2 = 0 then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [aFun_prime_pow hp j, aFun_prime_pow hp (e - j)]; simp [hp2, hp1]
  rw [hcongr]
  by_cases he : e % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, e = 2 * m := ⟨e / 2, by omega⟩
    simp only [he, ↓reduceIte, Nat.mul_div_right m (by norm_num : 0 < 2)]
    exact sum_range_even_mul m
  · simp only [he, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hje : j % 2 = 0
    · have : (e - j) % 2 ≠ 0 := by omega
      simp [this]
    · simp [hje]

private def hLocal (p : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => if p = 2 then -1 else 0
  | 2 => if p = 2 then -1 else if p % 4 = 1 then -10 else -2
  | 3 => if p = 2 then 1 else if p % 4 = 1 then 20 else 0
  | 4 => if p = 2 then 0 else if p % 4 = 1 then -15 else 1
  | 5 => if p = 2 then 0 else if p % 4 = 1 then 4 else 0
  | _ + 6 => 0

private lemma hLocal_zero (p : ℕ) : hLocal p 0 = 1 := rfl

private lemma hLocal_eq_zero_of_ge_six (p : ℕ) {e : ℕ} (he : 6 ≤ e) : hLocal p e = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he; rfl

private def hFun : ArithmeticFunction ℤ where
  toFun n := if n = 0 then 0 else n.factorization.prod hLocal
  map_zero' := rfl

private lemma hFun_isMultiplicative : hFun.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [hFun], fun {m n} hm hn hcop ↦ ?_⟩
  have hdisj : Disjoint m.factorization.support n.factorization.support := by
    rw [Finset.disjoint_left]
    intro p hpm hpn
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hpm hpn
    exact hpm.1.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm.2.1 hpn.2.1)
  simp only [hFun, ArithmeticFunction.coe_mk, mul_ne_zero hm hn, hm, hn, ↓reduceIte,
    Nat.factorization_mul hm hn, Finsupp.prod_add_index_of_disjoint hdisj]

private lemma hFun_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : hFun (p ^ e) = hLocal p e := by
  rcases eq_or_ne e 0 with rfl | he
  · simp [hFun, hLocal_zero]
  · simp only [hFun, ArithmeticFunction.coe_mk, pow_ne_zero e hp.ne_zero, ↓reduceIte,
      hp.factorization_pow, Finsupp.prod_single_index (hLocal_zero p)]

private def fSf : ArithmeticFunction ℤ :=
  (ArithmeticFunction.moebiusSq : ArithmeticFunction ℤ).pmul (aFun.pmul aFun)

private lemma fSf_apply (n : ℕ) : fSf n = (ArithmeticFunction.moebiusSq n : ℤ) * aFun n ^ 2 := by
  simp [fSf, sq]

private lemma fSf_isMultiplicative : fSf.IsMultiplicative := by
  refine ⟨by simp [fSf_apply, aFun_isMultiplicative.map_one], fun {m n} hcop ↦ ?_⟩
  simp only [fSf_apply, ArithmeticFunction.isMultiplicative_moebiusSq.map_mul_of_coprime hcop,
    aFun_isMultiplicative.map_mul_of_coprime hcop, Nat.cast_mul]
  ring

private lemma fSf_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    fSf (p ^ e) = if e = 0 then 1 else if e = 1 then aFun p ^ 2 else 0 := by
  rw [fSf_apply]
  rcases e with _ | _ | e
  · simp [aFun_isMultiplicative.map_one]
  · simp [ArithmeticFunction.moebiusSq_apply_of_squarefree hp.squarefree]
  · have hnsq : ¬ Squarefree (p ^ (e + 2)) := by
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]; omega
    simp [ArithmeticFunction.moebiusSq_apply_of_not_squarefree hnsq]

private lemma hFun_mul_gFun_eq_fSf : hFun * gFun = fSf := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (hFun_isMultiplicative.mul gFun_isMultiplicative) _ fSf_isMultiplicative]
  intro p e hp
  rw [mul_apply_prime_pow _ _ hp, fSf_prime_pow hp]
  have hterm : ∑ j ∈ Finset.range (e + 1), hFun (p ^ j) * gFun (p ^ (e - j)) =
      ∑ j ∈ Finset.range (e + 1), hLocal p j * gFun (p ^ (e - j)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hFun_prime_pow hp j]
  rw [hterm]
  have hcut : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 6), hLocal p j * gFun (p ^ (k + 5 - j)) =
      ∑ j ∈ Finset.range 6, hLocal p j * gFun (p ^ (k + 5 - j)) := fun k ↦
    (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ by
      rw [hLocal_eq_zero_of_ge_six p (by simp at hj; omega), zero_mul]).symm
  rcases hp.eq_two_or_odd with rfl | hodd
  · have ha2 : aFun 2 = 1 := by simpa using aFun_prime_pow Nat.prime_two 1
    rcases e with _ | _ | _ | _ | _ | k
    · simp [gFun_isMultiplicative.map_one, hLocal]
    · simp [Finset.sum_range_succ, gFun_prime_pow_two, hLocal, ha2]
    · simp [Finset.sum_range_succ, gFun_prime_pow_two, hLocal]
    · simp [Finset.sum_range_succ, gFun_prime_pow_two, hLocal]
    · simp [Finset.sum_range_succ, gFun_prime_pow_two, hLocal]
    · rw [hcut k]
      have hne0 : k + 5 ≠ 0 := by omega
      have hne1 : k + 5 ≠ 1 := by omega
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hLocal,
        hne0, hne1, ↓reduceIte, zero_mul, add_zero, one_mul, neg_one_mul, Nat.sub_zero,
        gFun_prime_pow_two]
      rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
        show k + 5 - 3 = k + 2 by omega]
      push_cast; ring
  · have hp2 : p ≠ 2 := by omega
    by_cases hp1 : p % 4 = 1
    · have ha1 : aFun p = 2 := by simpa [hp2, hp1] using aFun_prime_pow hp 1
      have hg6 := six_mul_gFun_prime_pow_mod_one hp hp1
      have h0 : gFun 1 = 1 := by have := hg6 0; simpa using (by omega : gFun (p ^ 0) = 1)
      have h1 : gFun p = 4 := by have := hg6 1; simpa using (by omega : gFun (p ^ 1) = 4)
      have h2 : gFun (p ^ 2) = 10 := by have := hg6 2; omega
      have h3 : gFun (p ^ 3) = 20 := by have := hg6 3; omega
      have h4 : gFun (p ^ 4) = 35 := by have := hg6 4; omega
      rcases e with _ | _ | _ | _ | _ | k
      · simp [hLocal, h0]
      · simp [Finset.sum_range_succ, hLocal, hp2, ha1, h1]
      · simp [Finset.sum_range_succ, hLocal, hp2, hp1, h0, h2]
      · simp [Finset.sum_range_succ, hLocal, hp2, hp1, h0, h1, h3]
      · simp [Finset.sum_range_succ, hLocal, hp2, hp1, h0, h1, h2, h4]
      · rw [hcut k]
        have hne0 : k + 5 ≠ 0 := by omega
        have hne1 : k + 5 ≠ 1 := by omega
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hLocal,
          hp2, hp1, hne0, hne1, ↓reduceIte, zero_mul, add_zero, one_mul, Nat.sub_zero]
        rw [show k + 5 - 2 = k + 3 by omega, show k + 5 - 3 = k + 2 by omega,
          show k + 5 - 4 = k + 1 by omega, show k + 5 - 5 = k by omega]
        have he5 := hg6 (k + 5); have he3 := hg6 (k + 3); have he2 := hg6 (k + 2)
        have he1 := hg6 (k + 1); have he0 := hg6 k
        push_cast at he5 he3 he2 he1 he0; linarith
    · have ha3 : aFun p = 0 := by simpa [hp2, hp1] using aFun_prime_pow hp 1
      rcases e with _ | _ | _ | _ | _ | k
      · simp [gFun_isMultiplicative.map_one, hLocal]
      · simp [Finset.sum_range_succ, gFun_prime_pow_mod_three hp hp2 hp1, hLocal, hp2, ha3]
      · simp [Finset.sum_range_succ, gFun_prime_pow_mod_three hp hp2 hp1, hLocal, hp2, hp1]
      · simp [Finset.sum_range_succ, gFun_prime_pow_mod_three hp hp2 hp1, hLocal, hp2, hp1]
      · simp [Finset.sum_range_succ, gFun_prime_pow_mod_three hp hp2 hp1, hLocal, hp2, hp1]
      · rw [hcut k]
        have hne0 : k + 5 ≠ 0 := by omega
        have hne1 : k + 5 ≠ 1 := by omega
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hLocal,
          hp2, hp1, hne0, hne1, ↓reduceIte, zero_mul, add_zero, one_mul, Nat.sub_zero,
          gFun_prime_pow_mod_three hp hp2 hp1]
        rw [show k + 5 - 2 = k + 3 by omega, show k + 5 - 4 = k + 1 by omega]
        by_cases hk : (k + 1) % 2 = 0
        · have h5 : (k + 5) % 2 = 0 := by omega
          have h3 : (k + 3) % 2 = 0 := by omega
          have hd5 : (k + 5) / 2 = (k + 1) / 2 + 2 := by omega
          have hd3 : (k + 3) / 2 = (k + 1) / 2 + 1 := by omega
          simp only [h5, h3, hk, ↓reduceIte, hd5, hd3]; push_cast; ring
        · have h5 : (k + 5) % 2 ≠ 0 := by omega
          have h3 : (k + 3) % 2 ≠ 0 := by omega
          simp [h5, h3, hk]

/-! ### 2. Summability and Euler-Product Positivity for $h_{\mathrm{sf}}$ -/

private lemma tsum_prime_pow_hFun_div_rpow_le {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, |(hFun (p ^ e) : ℝ)| / ((p ^ e : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤
      (if p = 2 then (4 : ℝ) else 1) * Real.exp (80 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
  have hfin : ∑' e : ℕ, |(hFun (p ^ e) : ℝ)| / ((p ^ e : ℕ) : ℝ) ^ (3 / 4 : ℝ) =
      ∑ e ∈ Finset.range 6, |(hLocal p e : ℝ)| / ((p ^ e : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
    rw [tsum_eq_sum (s := Finset.range 6) fun e he ↦ by
      rw [hFun_prime_pow hp e, hLocal_eq_zero_of_ge_six p (by simp at he; omega)]; simp]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [hFun_prime_pow hp e]
  rw [hfin]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (80 / (p : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.one_le_exp (by positivity)
  by_cases hp2 : p = 2
  · subst hp2; simp only [↓reduceIte]
    have hle4 : ∑ e ∈ Finset.range 6, |(hLocal 2 e : ℝ)| / ((2 ^ e : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ 4 :=
      (Finset.sum_le_sum fun e _ ↦ div_le_self (abs_nonneg _)
        (Real.one_le_rpow (by exact_mod_cast Nat.one_le_pow e 2 (by norm_num))
          (by norm_num))).trans_eq (by simp [Finset.sum_range_succ, hLocal]; norm_num)
    nlinarith
  · simp only [hp2, ↓reduceIte, one_mul]
    have hb : ∀ e : ℕ, 2 ≤ e →
        |(hLocal p e : ℝ)| / ((p ^ e : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ 20 / (p : ℝ) ^ (3 / 2 : ℝ) := by
      intro e he
      have hpow : (p : ℝ) ^ (3 / 2 : ℝ) ≤ ((p ^ e : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
        have hsq : (p : ℝ) ^ (3 / 2 : ℝ) = ((p ^ 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le]; norm_num
        rw [hsq]
        exact Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast Nat.pow_le_pow_right hp.pos he) (by norm_num)
      have habs : |(hLocal p e : ℝ)| ≤ 20 := by
        rcases e with _ | _ | _ | _ | _ | _ | e
        · simp [hLocal]
        · simp [hLocal, hp2]
        · simp only [hLocal, hp2, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [hLocal, hp2, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [hLocal, hp2, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [hLocal, hp2, ↓reduceIte]; split_ifs <;> norm_num
        · simp [hLocal]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hpow).trans
        (div_le_div_of_nonneg_right habs (by positivity))
    have hsum_le : ∑ e ∈ Finset.range 6, |(hLocal p e : ℝ)| / ((p ^ e : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤
        1 + 80 / (p : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty]
      have h0 : |(hLocal p 0 : ℝ)| / ((p ^ 0 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = 1 := by simp [hLocal]
      have h1 : |(hLocal p 1 : ℝ)| / ((p ^ 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = 0 := by simp [hLocal, hp2]
      rw [h0, h1, show (80 : ℝ) / (p : ℝ) ^ (3 / 2 : ℝ) =
        4 * (20 / (p : ℝ) ^ (3 / 2 : ℝ)) by ring]
      linarith [hb 2 le_rfl, hb 3 (by omega), hb 4 (by omega), hb 5 (by omega)]
    exact hsum_le.trans (by linarith [Real.add_one_le_exp (80 / (p : ℝ) ^ (3 / 2 : ℝ))])

private lemma summable_abs_hFun_div_rpow :
    Summable fun d : ℕ ↦ |(hFun d : ℝ)| / (d : ℝ) ^ (3 / 4 : ℝ) := by
  let u : ℕ → ℝ := fun d ↦ |(hFun d : ℝ)| / (d : ℝ) ^ (3 / 4 : ℝ)
  have hu0 : u 0 = 0 := by simp [u, hFun]
  have hu1 : u 1 = 1 := by simp [u, hFun_isMultiplicative.map_one]
  have hu_nn : ∀ d, 0 ≤ u d := fun d ↦
    div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hu_mul : ∀ {m n : ℕ}, m.Coprime n → u (m * n) = u m * u n := fun {m n} hcop ↦ by
    dsimp [u]
    rw [hFun_isMultiplicative.map_mul_of_coprime hcop, Int.cast_mul, abs_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), mul_div_mul_comm]
  have hpser : Summable fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ) := by
    simpa [one_div] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  let M : ℝ := 4 * Real.exp (80 * ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ))
  refine summable_of_sum_range_le (c := M) hu_nn fun N ↦ ?_
  have hsum_p : ∀ {p : ℕ}, p.Prime → Summable fun e : ℕ ↦ ‖u (p ^ e)‖ := fun {p} hp ↦
    summable_of_ne_finset_zero (s := Finset.range 6) fun e he ↦ by
      simp [u, hFun_prime_pow hp e, hLocal_eq_zero_of_ge_six p (by simp at he; omega)]
  have hsm :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hu1 hu_mul hsum_p N
  have hrange_le : ∑ d ∈ Finset.range N, u d ≤ ∑' m : N.smoothNumbers, u m := by
    have hIco : ∑ d ∈ Finset.range N, u d = ∑ d ∈ Finset.Ico 1 N, u d := by
      rcases N with _ | N
      · simp
      · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), hu0, zero_add]
    rw [hIco]
    let S : Finset N.smoothNumbers :=
      (Finset.Ico 1 N).attach.map ⟨fun x ↦ ⟨x.1, Nat.mem_smoothNumbers_of_lt
        (Finset.mem_Ico.mp x.2).1 (Finset.mem_Ico.mp x.2).2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hS : ∑ d ∈ Finset.Ico 1 N, u d = ∑ m ∈ S, u m := by
      rw [Finset.sum_map]
      exact (Finset.sum_attach (Finset.Ico 1 N) u).symm
    rw [hS]
    exact hsm.2.summable.sum_le_tsum S fun m _ ↦ hu_nn m
  have hprod_le : ∏ p ∈ N.primesBelow, ∑' e : ℕ, u (p ^ e) ≤ M := by
    calc ∏ p ∈ N.primesBelow, ∑' e : ℕ, u (p ^ e)
        ≤ ∏ p ∈ N.primesBelow,
            (if p = 2 then (4 : ℝ) else 1) * Real.exp (80 / (p : ℝ) ^ (3 / 2 : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ hu_nn _) fun p hp ↦
            tsum_prime_pow_hFun_div_rpow_le (Nat.prime_of_mem_primesBelow hp)
      _ = (∏ p ∈ N.primesBelow, if p = 2 then (4 : ℝ) else 1) *
            Real.exp (∑ p ∈ N.primesBelow, 80 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [Finset.prod_mul_distrib, Real.exp_sum]
      _ ≤ 4 * Real.exp (80 * ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ)) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
          · by_cases h2 : 2 ∈ N.primesBelow
            · rw [Finset.prod_ite_eq' N.primesBelow 2 (fun _ ↦ (4 : ℝ)), ite_eq_left h2]
            · rw [Finset.prod_ite_eq' N.primesBelow 2 (fun _ ↦ (4 : ℝ)), ite_eq_right h2]
              norm_num
          · have hpull : ∑ p ∈ N.primesBelow, 80 / (p : ℝ) ^ (3 / 2 : ℝ) =
                80 * ∑ p ∈ N.primesBelow, (1 : ℝ) / (p : ℝ) ^ (3 / 2 : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hpull]
            exact mul_le_mul_of_nonneg_left
              (hpser.sum_le_tsum _ fun _ _ ↦ by positivity) (by norm_num)
  exact hrange_le.trans (hsm.2.tsum_eq.trans_le hprod_le)

private lemma summable_abs_hFun_div : Summable fun d : ℕ ↦ |(hFun d : ℝ) / (d : ℝ)| := by
  refine summable_abs_hFun_div_rpow.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun d ↦ ?_
  rcases eq_or_ne d 0 with rfl | hd
  · simp [hFun]
  · simp only [abs_div, Nat.abs_cast]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd
    have hrpow : (d : ℝ) ^ (3 / 4 : ℝ) ≤ (d : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)).trans_eq (Real.rpow_one _)
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hrpow

private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h3 : (1 : ℝ) ≤ (1 - t) * Real.exp (2 * t) :=
    (by nlinarith : (1 : ℝ) ≤ (1 - t) * (1 + 2 * t)).trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * t)]) (by linarith))
  calc Real.exp (-2 * t) = 1 * (Real.exp (2 * t))⁻¹ := by
        rw [one_mul, ← Real.exp_neg]; congr 1; ring
    _ ≤ ((1 - t) * Real.exp (2 * t)) * (Real.exp (2 * t))⁻¹ :=
        mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = 1 - t := mul_inv_cancel_right₀ (Real.exp_pos _).ne' _

private lemma tsum_hFun_div_pos : 0 < ∑' d : ℕ, (hFun d : ℝ) / (d : ℝ) := by
  let v : ℕ → ℝ := fun d ↦ (hFun d : ℝ) / (d : ℝ)
  have hv0 : v 0 = 0 := by simp [v, hFun]
  have hv1 : v 1 = 1 := by simp [v, hFun_isMultiplicative.map_one]
  have hv_mul : ∀ {m n : ℕ}, m.Coprime n → v (m * n) = v m * v n := fun {m n} hcop ↦ by
    dsimp [v]
    rw [hFun_isMultiplicative.map_mul_of_coprime hcop, Int.cast_mul, Nat.cast_mul, mul_div_mul_comm]
  have hv_sum : Summable fun d : ℕ ↦ ‖v d‖ :=
    summable_abs_hFun_div.congr fun d ↦ (Real.norm_eq_abs _).symm
  have htend := EulerProduct.eulerProduct hv1 hv_mul hv_sum hv0
  have hfactor : ∀ {p : ℕ}, p.Prime →
      ∑' e : ℕ, v (p ^ e) = ∑ e ∈ Finset.range 6, (hLocal p e : ℝ) / (p : ℝ) ^ e := fun {p} hp ↦ by
    rw [tsum_eq_sum (s := Finset.range 6) fun e he ↦ by
      simp [v, hFun_prime_pow hp e, hLocal_eq_zero_of_ge_six p (by simp at he; omega)]]
    exact Finset.sum_congr rfl fun e _ ↦ by simp [v, hFun_prime_pow hp e]
  have hE2 : ∑' e : ℕ, v (2 ^ e) = 3 / 8 := by
    rw [hfactor Nat.prime_two]; simp [Finset.sum_range_succ, hLocal]; norm_num
  have hE3 : ∑' e : ℕ, v (3 ^ e) = 64 / 81 := by
    rw [hfactor Nat.prime_three]; simp [Finset.sum_range_succ, hLocal]; norm_num
  have hE_ge5 : ∀ {p : ℕ}, p.Prime → 5 ≤ p →
      Real.exp (-20 / (p : ℝ) ^ 2) ≤ ∑' e : ℕ, v (p ^ e) := fun {p} hp hp5 ↦ by
    rw [hfactor hp]
    have hp_real : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    have hp_pos : (0 : ℝ) < p := by linarith
    have hp2 : p ≠ 2 := by omega
    have h10 : 1 - 10 / (p : ℝ) ^ 2 ≤ ∑ e ∈ Finset.range 6, (hLocal p e : ℝ) / (p : ℝ) ^ e := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      by_cases hp1 : p % 4 = 1
      · simp only [hLocal, hp2, hp1, ↓reduceIte]
        have hrem : 0 ≤ (20 * (p : ℝ) ^ 2 - 15 * (p : ℝ) + 4) / (p : ℝ) ^ 5 :=
          div_nonneg (by nlinarith) (by positivity)
        have heq : (1 : ℝ) - 10 / (p : ℝ) ^ 2 +
            (20 * (p : ℝ) ^ 2 - 15 * (p : ℝ) + 4) / (p : ℝ) ^ 5 =
            1 / (p : ℝ) ^ 0 + (0 : ℝ) / (p : ℝ) ^ 1 + (-10 : ℝ) / (p : ℝ) ^ 2 +
              (20 : ℝ) / (p : ℝ) ^ 3 + (-15 : ℝ) / (p : ℝ) ^ 4 + (4 : ℝ) / (p : ℝ) ^ 5 := by
          field_simp; ring
        push_cast; linarith
      · simp only [hLocal, hp2, hp1, ↓reduceIte]
        have hrem : 0 ≤ (8 * (p : ℝ) ^ 2 + 1) / (p : ℝ) ^ 4 := by positivity
        have heq : (1 : ℝ) - 10 / (p : ℝ) ^ 2 + (8 * (p : ℝ) ^ 2 + 1) / (p : ℝ) ^ 4 =
            1 / (p : ℝ) ^ 0 + (0 : ℝ) / (p : ℝ) ^ 1 + (-2 : ℝ) / (p : ℝ) ^ 2 +
              (0 : ℝ) / (p : ℝ) ^ 3 + (1 : ℝ) / (p : ℝ) ^ 4 + (0 : ℝ) / (p : ℝ) ^ 5 := by
          field_simp; ring
        push_cast; linarith
    have ht1 : 10 / (p : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact (exp_neg_two_mul_le_one_sub (by positivity) ht1).trans' (by
      rw [show -20 / (p : ℝ) ^ 2 = -2 * (10 / (p : ℝ) ^ 2) by ring]) |>.trans h10
  have hpser2 : Summable fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2 := by
    simp [one_div]
  let c : ℝ := (8 / 27 : ℝ) * Real.exp (-20 * ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2)
  have hge : ∀ᶠ n : ℕ in atTop, c ≤ ∏ p ∈ n.primesBelow, ∑' e : ℕ, v (p ^ e) := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    let S5 : Finset ℕ := n.primesBelow.filter (5 ≤ ·)
    have hpart : n.primesBelow = insert 2 (insert 3 S5) := by
      ext p; simp only [S5, Finset.mem_insert, Finset.mem_filter, Nat.mem_primesBelow]
      constructor
      · rintro ⟨hpn, hpp⟩
        rcases eq_or_ne p 2 with rfl | hp2; · exact Or.inl rfl
        rcases eq_or_ne p 3 with rfl | hp3; · exact Or.inr (Or.inl rfl)
        have hp5 : 5 ≤ p := by
          have := hpp.two_le; by_contra hlt
          have hp4 : p = 4 := by omega
          subst hp4; exact absurd hpp (by decide)
        exact Or.inr (Or.inr ⟨⟨hpn, hpp⟩, hp5⟩)
      · rintro (rfl | rfl | ⟨h, _⟩)
        · exact ⟨by omega, Nat.prime_two⟩
        · exact ⟨by omega, Nat.prime_three⟩
        · exact h
    rw [hpart, Finset.prod_insert (by simp [S5]), Finset.prod_insert (by simp [S5]), hE2, hE3]
    have hS5 : Real.exp (-20 * ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2) ≤
        ∏ p ∈ S5, ∑' e : ℕ, v (p ^ e) := by
      calc Real.exp (-20 * ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2)
          ≤ Real.exp (-20 * ∑ p ∈ S5, (1 : ℝ) / (p : ℝ) ^ 2) :=
            Real.exp_le_exp.mpr (by linarith [hpser2.sum_le_tsum S5 fun _ _ ↦ by positivity])
        _ = ∏ p ∈ S5, Real.exp (-20 / (p : ℝ) ^ 2) := by
            rw [← Real.exp_sum, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∏ p ∈ S5, ∑' e : ℕ, v (p ^ e) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun p hp ↦ by
              rcases Finset.mem_filter.mp hp with ⟨hp', hp5⟩
              exact hE_ge5 (Nat.prime_of_mem_primesBelow hp') hp5
    calc c = (3 / 8 : ℝ) * ((64 / 81 : ℝ) * Real.exp (-20 * ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2)) := by
          dsimp [c]; ring
      _ ≤ (3 / 8 : ℝ) * ((64 / 81 : ℝ) * ∏ p ∈ S5, ∑' e : ℕ, v (p ^ e)) := by gcongr
  exact (by positivity : 0 < c).trans_le (ge_of_tendsto htend hge)

/-! ### 3. Discrete Abel Summation and Asymptotic for $G(x) = \sum_{n \le x} (a * a)(n)$ -/

private noncomputable def aSum (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (aFun n : ℝ)
private noncomputable def gSum (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (gFun n : ℝ)

private lemma gSum_nonneg (x : ℝ) : 0 ≤ gSum x :=
  Finset.sum_nonneg fun n _ ↦ by exact_mod_cast gFun_nonneg n

private lemma sum_sumTwoSquares_eq_one_add_four_aSum (x : ℝ) :
    ∑ m ∈ Finset.Icc 0 ⌊x⌋₊, (sumTwoSquares m : ℝ) = 1 + 4 * aSum x := by
  have hIoc : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by ext m; simp; omega
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), hIoc, sumTwoSquares_zero, Nat.cast_one,
    aSum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun m hm ↦ by
    exact_mod_cast (four_mul_aFun_eq (Finset.mem_Icc.mp hm).1).symm

private lemma aSum_le_nine_div_four {x : ℝ} (hx : 0 ≤ x) : aSum x ≤ (9 / 4 : ℝ) * x := by
  by_cases hx1 : x < 1
  · simp only [aSum, Nat.floor_eq_zero.mpr hx1, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0),
      Finset.sum_empty]
    positivity
  · push Not at hx1
    have h9 := sum_sumTwoSquares_le hx1
    rw [sum_sumTwoSquares_eq_one_add_four_aSum] at h9; linarith

private lemma exists_abs_aSum_sub_pi_div_four :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x → |aSum x - (Real.pi / 4) * x| ≤ C * (Real.sqrt x + 1) := by
  obtain ⟨C₀, hC₀, hgauss⟩ := exists_abs_sum_sumTwoSquares_sub_pi_mul_le
  refine ⟨(C₀ + 1) / 4, by positivity, fun x hx ↦ ?_⟩
  have h1 := hgauss x hx
  rw [sum_sumTwoSquares_eq_one_add_four_aSum] at h1
  have h4 : |4 * (aSum x - (Real.pi / 4) * x)| ≤ (C₀ + 1) * (Real.sqrt x + 1) := by
    rw [show 4 * (aSum x - (Real.pi / 4) * x) = (1 + 4 * aSum x - Real.pi * x) - 1 by ring]
    have htri := abs_sub (1 + 4 * aSum x - Real.pi * x) 1
    rw [abs_one] at htri; nlinarith [Real.sqrt_nonneg x]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4; linarith

private lemma sum_Icc_mul_eq_abel (c w : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, c d * w d =
      (∑ j ∈ Finset.Icc 1 N, c j) * w N +
        ∑ d ∈ Finset.Icc 1 (N - 1), (∑ j ∈ Finset.Icc 1 d, c j) * (w d - w (d + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
      have htop : ∑ d ∈ Finset.Icc 1 N, (∑ j ∈ Finset.Icc 1 d, c j) * (w d - w (d + 1)) =
          (∑ d ∈ Finset.Icc 1 (N - 1), (∑ j ∈ Finset.Icc 1 d, c j) * (w d - w (d + 1))) +
          (∑ j ∈ Finset.Icc 1 N, c j) * (w N - w (N + 1)) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [Finset.sum_Icc_succ_top (by omega), show N - 1 + 1 = N by omega]
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega),
        Nat.add_sub_cancel, htop]
      ring

private lemma sum_Icc_aFun_div_sqrt_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (aFun d : ℝ) / Real.sqrt (d : ℝ) ≤ (9 / 2 : ℝ) * Real.sqrt (N : ℝ) := by
  have hrw : ∑ d ∈ Finset.Icc 1 N, (aFun d : ℝ) / Real.sqrt (d : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, (aFun d : ℝ) * (1 / Real.sqrt (d : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrw, sum_Icc_mul_eq_abel]
  have hbd1 : (∑ j ∈ Finset.Icc 1 N, (aFun j : ℝ)) * (1 / Real.sqrt (N : ℝ)) ≤
      (9 / 4 : ℝ) * Real.sqrt (N : ℝ) := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hA : ∑ j ∈ Finset.Icc 1 N, (aFun j : ℝ) ≤ (9 / 4 : ℝ) * (N : ℝ) := by
        simpa [aSum, Nat.floor_natCast] using aSum_le_nine_div_four (Nat.cast_nonneg N)
      have hsq : 0 < Real.sqrt (N : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
      calc (∑ j ∈ Finset.Icc 1 N, (aFun j : ℝ)) * (1 / Real.sqrt (N : ℝ))
          ≤ ((9 / 4 : ℝ) * (N : ℝ)) * (1 / Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hA (by positivity)
        _ = (9 / 4 : ℝ) * Real.sqrt (N : ℝ) := by
            field_simp [hsq.ne']; rw [Real.sq_sqrt (Nat.cast_nonneg N)]
  have htele : ∑ d ∈ Finset.Icc 1 (N - 1), (Real.sqrt ((d + 1 : ℕ) : ℝ) - Real.sqrt (d : ℝ)) ≤
      Real.sqrt (N : ℝ) := by
    have heq : ∀ m : ℕ, 1 ≤ m →
        ∑ d ∈ Finset.Icc 1 (m - 1), (Real.sqrt ((d + 1 : ℕ) : ℝ) - Real.sqrt (d : ℝ)) =
          Real.sqrt (m : ℝ) - 1 := fun m hm1 ↦ by
      induction m, hm1 using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Nat.add_sub_cancel]
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [Finset.sum_Icc_succ_top (by omega), show k - 1 + 1 = k by omega, ih]; ring
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · linarith [heq N (Nat.pos_of_ne_zero hN)]
  have hbd2 : ∑ d ∈ Finset.Icc 1 (N - 1), (∑ j ∈ Finset.Icc 1 d, (aFun j : ℝ)) *
      (1 / Real.sqrt (d : ℝ) - 1 / Real.sqrt ((d + 1 : ℕ) : ℝ)) ≤
      (9 / 4 : ℝ) * Real.sqrt (N : ℝ) := by
    calc ∑ d ∈ Finset.Icc 1 (N - 1), (∑ j ∈ Finset.Icc 1 d, (aFun j : ℝ)) *
            (1 / Real.sqrt (d : ℝ) - 1 / Real.sqrt ((d + 1 : ℕ) : ℝ))
        ≤ ∑ d ∈ Finset.Icc 1 (N - 1),
            (9 / 4 : ℝ) * (Real.sqrt ((d + 1 : ℕ) : ℝ) - Real.sqrt (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd1)
          have hsd1 : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ) :=
            Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
          have hle : Real.sqrt (d : ℝ) ≤ Real.sqrt ((d + 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ d)
          have hdiff : 0 ≤ 1 / Real.sqrt (d : ℝ) - 1 / Real.sqrt ((d + 1 : ℕ) : ℝ) := by
            linarith [one_div_le_one_div_of_le hsd hle]
          have hA : ∑ j ∈ Finset.Icc 1 d, (aFun j : ℝ) ≤ (9 / 4 : ℝ) * (d : ℝ) := by
            simpa [aSum, Nat.floor_natCast] using aSum_le_nine_div_four (Nat.cast_nonneg d)
          have hstep : (d : ℝ) * (1 / Real.sqrt (d : ℝ) - 1 / Real.sqrt ((d + 1 : ℕ) : ℝ)) ≤
              Real.sqrt ((d + 1 : ℕ) : ℝ) - Real.sqrt (d : ℝ) := by
            have heq : (d : ℝ) * (1 / Real.sqrt (d : ℝ) - 1 / Real.sqrt ((d + 1 : ℕ) : ℝ)) =
                (Real.sqrt (d : ℝ) / Real.sqrt ((d + 1 : ℕ) : ℝ)) *
                  (Real.sqrt ((d + 1 : ℕ) : ℝ) - Real.sqrt (d : ℝ)) := by
              field_simp [hsd.ne', hsd1.ne']; rw [Real.sq_sqrt (Nat.cast_nonneg d)]
            rw [heq]; nlinarith [(div_le_one hsd1).mpr hle]
          have h1 := mul_le_mul_of_nonneg_right hA hdiff
          linarith
      _ = (9 / 4 : ℝ) * ∑ d ∈ Finset.Icc 1 (N - 1),
            (Real.sqrt ((d + 1 : ℕ) : ℝ) - Real.sqrt (d : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (9 / 4 : ℝ) * Real.sqrt (N : ℝ) := mul_le_mul_of_nonneg_left htele (by norm_num)
  linarith

private lemma abs_harmonic_sub_one_sub_log_le {N : ℕ} (hN : 1 ≤ N) :
    |(∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) - 1) - Real.log (N : ℝ)| ≤ 1 := by
  have hup : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hk1_pos.ne']; ring
      linarith
  have hlo : ∀ n : ℕ, 1 ≤ n →
      Real.log ((n + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, Nat.reduceAdd,
        Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hk2_pos : (0 : ℝ) < (k + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
      rw [Real.log_div hk2_pos.ne' hk1_pos.ne'] at h1
      have h2 : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk1_pos.ne']; ring
      linarith
  have hlog_mono : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hN) (by exact_mod_cast Nat.le_succ N)
  exact abs_le.mpr ⟨by linarith [hlo N hN], by linarith [hup N hN]⟩

private lemma exists_abs_sum_aFun_div_sub_pi_div_four_log :
    ∃ K > 0, ∀ N : ℕ, 1 ≤ N →
      |∑ d ∈ Finset.Icc 1 N, (aFun d : ℝ) / (d : ℝ) - (Real.pi / 4) * Real.log (N : ℝ)| ≤ K := by
  obtain ⟨C_A, hCA, hAerr⟩ := exists_abs_aSum_sub_pi_div_four
  have hpser : Summable fun d : ℕ ↦ (1 : ℝ) / (d : ℝ) ^ (3 / 2 : ℝ) := by
    simpa [one_div] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  let S32 : ℝ := ∑' d : ℕ, (1 : ℝ) / (d : ℝ) ^ (3 / 2 : ℝ)
  refine ⟨9 / 4 + Real.pi / 4 + 2 * C_A * S32, by
    have : 0 ≤ S32 := tsum_nonneg fun _ ↦ by positivity
    positivity, fun N hN ↦ ?_⟩
  have hrw : ∑ d ∈ Finset.Icc 1 N, (aFun d : ℝ) / (d : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, (aFun d : ℝ) * (1 / (d : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrw, sum_Icc_mul_eq_abel]
  let X : ℝ := (∑ j ∈ Finset.Icc 1 N, (aFun j : ℝ)) * (1 / (N : ℝ))
  let Y : ℝ := (Real.pi / 4) * (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) - 1) -
    (Real.pi / 4) * Real.log (N : ℝ)
  let Z : ℝ := ∑ d ∈ Finset.Icc 1 (N - 1),
    (aSum d - (Real.pi / 4) * (d : ℝ)) * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ))
  have hmain : ∑ d ∈ Finset.Icc 1 (N - 1),
      ((Real.pi / 4) * (d : ℝ)) * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) =
      (Real.pi / 4) * (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) - 1) := by
    have hstep : ∀ d ∈ Finset.Icc 1 (N - 1),
        ((Real.pi / 4) * (d : ℝ)) * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) =
          (Real.pi / 4) * ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := fun d hd ↦ by
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
      have hd10 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hd0, hd10]; ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    congr 1
    have hshift : ∑ d ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / ((d + 1 : ℕ) : ℝ) =
        ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / (k : ℝ) :=
      Finset.sum_nbij' (fun d ↦ d + 1) (fun k ↦ k - 1)
        (fun d hd ↦ by rw [Finset.mem_Icc] at hd ⊢; omega)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ ↦ by omega) (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ rfl)
    have hIoc1 : Finset.Ioc 1 N = Finset.Icc 2 N := by ext k; simp; omega
    rw [hshift, ← Finset.add_sum_Ioc_eq_sum_Icc hN, hIoc1]; simp
  have hdecomp : X + ∑ d ∈ Finset.Icc 1 (N - 1),
      (∑ j ∈ Finset.Icc 1 d, (aFun j : ℝ)) * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) -
      (Real.pi / 4) * Real.log (N : ℝ) = (X + Y) + Z := by
    have hsplit : ∑ d ∈ Finset.Icc 1 (N - 1),
        (∑ j ∈ Finset.Icc 1 d, (aFun j : ℝ)) * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) =
        (Real.pi / 4) * (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) - 1) + Z := by
      rw [← hmain, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [show ∑ j ∈ Finset.Icc 1 d, (aFun j : ℝ) = aSum d by simp [aSum, Nat.floor_natCast]]; ring
    rw [hsplit]; dsimp [Y]; ring
  have hX : |X| ≤ 9 / 4 := by
    have hnn : 0 ≤ X :=
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by exact_mod_cast aFun_nonneg _) (by positivity)
    rw [abs_of_nonneg hnn]
    have hA : ∑ j ∈ Finset.Icc 1 N, (aFun j : ℝ) ≤ (9 / 4 : ℝ) * (N : ℝ) := by
      simpa [aSum, Nat.floor_natCast] using aSum_le_nine_div_four (Nat.cast_nonneg N)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact (mul_le_mul_of_nonneg_right hA (by positivity)).trans_eq (by field_simp [hNpos.ne'])
  have hY : |Y| ≤ Real.pi / 4 := by
    dsimp [Y]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]
    exact (mul_le_mul_of_nonneg_left (abs_harmonic_sub_one_sub_log_le hN) (by positivity)).trans_eq
      (mul_one _)
  have hZ : |Z| ≤ 2 * C_A * S32 := by
    calc |Z| ≤ ∑ d ∈ Finset.Icc 1 (N - 1),
            |(aSum d - (Real.pi / 4) * (d : ℝ)) * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 (N - 1), 2 * C_A * ((1 : ℝ) / (d : ℝ) ^ (3 / 2 : ℝ)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
          have hdiff_eq : 1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ) =
              1 / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hd_pos.ne', (by positivity : (d : ℝ) + 1 ≠ 0)]; ring
          have hdiff_le : 1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ) ≤ 1 / (d : ℝ) ^ 2 := by
            rw [hdiff_eq]; exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
          have hdiff_nn : 0 ≤ 1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ) := by rw [hdiff_eq]; positivity
          have hsq1 : Real.sqrt (d : ℝ) + 1 ≤ 2 * Real.sqrt (d : ℝ) := by
            have : 1 ≤ Real.sqrt (d : ℝ) := by
              simpa using Real.sqrt_le_sqrt (by exact_mod_cast hd1 : (1 : ℝ) ≤ d)
            linarith
          have hpow32 : Real.sqrt (d : ℝ) / (d : ℝ) ^ 2 = (1 : ℝ) / (d : ℝ) ^ (3 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_sub hd_pos,
              show (1 / 2 : ℝ) - (2 : ℕ) = -(3 / 2 : ℝ) by push_cast; norm_num,
              Real.rpow_neg hd_pos.le, one_div]
          rw [abs_mul, abs_of_nonneg hdiff_nn]
          calc |aSum d - (Real.pi / 4) * (d : ℝ)| * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ))
              ≤ (C_A * (Real.sqrt (d : ℝ) + 1)) * (1 / (d : ℝ) ^ 2) :=
                mul_le_mul (hAerr d (Nat.cast_nonneg d)) hdiff_le hdiff_nn (by positivity)
            _ ≤ (C_A * (2 * Real.sqrt (d : ℝ))) * (1 / (d : ℝ) ^ 2) := by gcongr
            _ = 2 * C_A * ((1 : ℝ) / (d : ℝ) ^ (3 / 2 : ℝ)) := by rw [← hpow32]; ring
      _ = 2 * C_A * ∑ d ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (d : ℝ) ^ (3 / 2 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * C_A * S32 :=
          mul_le_mul_of_nonneg_left (hpser.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)
  change |X + _ - _| ≤ _
  rw [hdecomp]
  linarith [abs_add_le (X + Y) Z, abs_add_le X Y]

private lemma sum_Icc_mul_arith_eq (f₁ f₂ : ArithmeticFunction ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((f₁ * f₂) n : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, (f₁ d : ℝ) * ∑ b ∈ Finset.Icc 1 (N / d), (f₂ b : ℝ) := by
  have h1 : ∑ n ∈ Finset.Icc 1 N, ((f₁ * f₂) n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (f₁ d : ℝ) * (f₂ (n / d) : ℝ) :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun a b ↦ f₁ a * f₂ b]
      push_cast; rfl
  rw [h1, ← Finset.sum_sigma (f := fun p : Σ _n : ℕ, ℕ ↦ (f₁ p.2 : ℝ) * (f₂ (p.1 / p.2) : ℝ))]
  have h2 : ∑ d ∈ Finset.Icc 1 N, (f₁ d : ℝ) * ∑ b ∈ Finset.Icc 1 (N / d), (f₂ b : ℝ) =
      ∑ q ∈ (Finset.Icc 1 N).sigma (fun d ↦ Finset.Icc 1 (N / d)), (f₁ q.1 : ℝ) * (f₂ q.2 : ℝ) := by
    rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun d _ ↦ Finset.mul_sum _ _ _
  rw [h2]
  refine Finset.sum_nbij' (fun p : Σ _n : ℕ, ℕ ↦ (⟨p.2, p.1 / p.2⟩ : Σ _d : ℕ, ℕ))
    (fun q : Σ _d : ℕ, ℕ ↦ (⟨q.1 * q.2, q.1⟩ : Σ _n : ℕ, ℕ)) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    rcases Nat.mem_divisors.mp hd with ⟨hdn, _⟩
    have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hd_le : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) hdn
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le.trans hnN⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le hd_pos, Nat.div_le_div_right hnN⟩⟩
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hd, hb⟩
    rcases Finset.mem_Icc.mp hd with ⟨hd1, _⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbN⟩
    have hmul_pos : 1 ≤ q.1 * q.2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hmul_pos,
      (Nat.mul_le_mul_left q.1 hbN).trans (Nat.mul_div_le N q.1)⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right q.1 q.2, Nat.ne_of_gt hmul_pos⟩⟩
  · intro p hp
    exact Sigma.ext (Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp).2).1)
      (heq_of_eq rfl)
  · intro q hq
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2
      (Finset.mem_Icc.mp (Finset.mem_sigma.mp hq).1).1))

private lemma gSum_eq_sum_aFun_mul_aSum (x : ℝ) :
    gSum x = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (aFun d : ℝ) * aSum (x / (d : ℝ)) := by
  rw [gSum, gFun, sum_Icc_mul_arith_eq]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [aSum, Nat.floor_div_natCast]

private lemma exists_gSum_le :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x → gSum x ≤ C * x * (1 + max 0 (Real.log x)) := by
  obtain ⟨C₁, hC₁, hlog⟩ := exists_sum_sumTwoSquares_div_le_log
  refine ⟨(9 / 16 : ℝ) * C₁, by positivity, fun x hx ↦ ?_⟩
  by_cases hx1 : x < 1
  · simp only [gSum, Nat.floor_eq_zero.mpr hx1, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0),
      Finset.sum_empty]
    have : 0 ≤ max 0 (Real.log x) := le_max_left _ _
    positivity
  · push Not at hx1
    have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx1)
    rw [gSum_eq_sum_aFun_mul_aSum]
    calc ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (aFun d : ℝ) * aSum (x / (d : ℝ))
        ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (aFun d : ℝ) * ((9 / 4 : ℝ) * (x / (d : ℝ))) :=
          Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left
            (aSum_le_nine_div_four (by positivity)) (by exact_mod_cast aFun_nonneg d)
      _ = (9 / 16 : ℝ) * x * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (sumTwoSquares d : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have h4 : (sumTwoSquares d : ℝ) = 4 * (aFun d : ℝ) := by
            exact_mod_cast (four_mul_aFun_eq (Finset.mem_Icc.mp hd).1).symm
          rw [h4]; ring
      _ ≤ (9 / 16 : ℝ) * x * (C₁ * (1 + Real.log (⌊x⌋₊ : ℝ))) :=
          mul_le_mul_of_nonneg_left (hlog ⌊x⌋₊ hfl1) (by positivity)
      _ ≤ (9 / 16 : ℝ) * C₁ * x * (1 + max 0 (Real.log x)) := by
          have hlog_le : Real.log (⌊x⌋₊ : ℝ) ≤ max 0 (Real.log x) :=
            (Real.log_le_log (Nat.cast_pos.mpr hfl1) (Nat.floor_le hx)).trans (le_max_right _ _)
          have : (9 / 16 : ℝ) * x * (C₁ * (1 + Real.log (⌊x⌋₊ : ℝ))) =
              (9 / 16 : ℝ) * C₁ * x * (1 + Real.log (⌊x⌋₊ : ℝ)) := by ring
          rw [this]; gcongr

private lemma exists_abs_gSum_sub_main :
    ∃ K > 0, ∀ x : ℝ, 2 ≤ x → |gSum x - (Real.pi ^ 2 / 16) * x * Real.log x| ≤ K * x := by
  obtain ⟨C_A, hCA, hAerr⟩ := exists_abs_aSum_sub_pi_div_four
  obtain ⟨K₁, hK₁, hharm⟩ := exists_abs_sum_aFun_div_sub_pi_div_four_log
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(27 / 4 : ℝ) * C_A + (Real.pi / 4) * K₁ + (Real.pi ^ 2 / 16) * Real.log 2, by positivity,
    fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hfl_pos : (0 : ℝ) < ⌊x⌋₊ := Nat.cast_pos.mpr hfl1
  have h1 : |gSum x - (Real.pi / 4) * x * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (aFun d : ℝ) / (d : ℝ)| ≤
      (27 / 4 : ℝ) * C_A * x := by
    rw [gSum_eq_sum_aFun_mul_aSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
            ((aFun d : ℝ) * aSum (x / (d : ℝ)) - (Real.pi / 4) * x * ((aFun d : ℝ) / (d : ℝ)))|
        ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
            |(aFun d : ℝ) * (aSum (x / (d : ℝ)) - (Real.pi / 4) * (x / (d : ℝ)))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by ring_nf)
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (aFun d : ℝ) * (C_A * (Real.sqrt (x / (d : ℝ)) + 1)) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (by exact_mod_cast aFun_nonneg d)]
          exact mul_le_mul_of_nonneg_left (hAerr (x / (d : ℝ)) (by positivity))
            (by exact_mod_cast aFun_nonneg d)
      _ = C_A * (Real.sqrt x * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (aFun d : ℝ) / Real.sqrt (d : ℝ) +
            aSum x) := by
          rw [aSum, Finset.mul_sum (s := Finset.Icc 1 ⌊x⌋₊) (a := Real.sqrt x),
            ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ ↦ by rw [Real.sqrt_div hx0]; ring
      _ ≤ C_A * (Real.sqrt x * ((9 / 2 : ℝ) * Real.sqrt x) + (9 / 4 : ℝ) * x) := by
          have hs := (sum_Icc_aFun_div_sqrt_le ⌊x⌋₊).trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfl_le) (by norm_num))
          have ha := aSum_le_nine_div_four hx0
          gcongr
      _ = (27 / 4 : ℝ) * C_A * x := by
          have : Real.sqrt x * ((9 / 2 : ℝ) * Real.sqrt x) =
              (9 / 2 : ℝ) * (Real.sqrt x * Real.sqrt x) := by ring
          rw [this, Real.mul_self_sqrt hx0]; ring
  have h2 : |(Real.pi / 4) * x * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (aFun d : ℝ) / (d : ℝ) -
      (Real.pi ^ 2 / 16) * x * Real.log (⌊x⌋₊ : ℝ)| ≤ (Real.pi / 4) * K₁ * x := by
    rw [show (Real.pi / 4) * x * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (aFun d : ℝ) / (d : ℝ) -
        (Real.pi ^ 2 / 16) * x * Real.log (⌊x⌋₊ : ℝ) =
        ((Real.pi / 4) * x) * (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (aFun d : ℝ) / (d : ℝ) -
          (Real.pi / 4) * Real.log (⌊x⌋₊ : ℝ)) by ring,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (Real.pi / 4) * x)]
    exact (mul_le_mul_of_nonneg_left (hharm ⌊x⌋₊ hfl1) (by positivity)).trans_eq (by ring)
  have h3 : |(Real.pi ^ 2 / 16) * x * Real.log (⌊x⌋₊ : ℝ) -
      (Real.pi ^ 2 / 16) * x * Real.log x| ≤ (Real.pi ^ 2 / 16) * Real.log 2 * x := by
    have hlog_diff : 0 ≤ Real.log x - Real.log (⌊x⌋₊ : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log hfl_pos hfl_le)
    have hlog_le : Real.log x - Real.log (⌊x⌋₊ : ℝ) ≤ Real.log 2 := by
      rw [← Real.log_div (by linarith) hfl_pos.ne']
      refine Real.log_le_log (div_pos (by linarith) hfl_pos) ((div_le_iff₀ hfl_pos).mpr ?_)
      have hge2 : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
      linarith [Nat.lt_floor_add_one x]
    rw [show (Real.pi ^ 2 / 16) * x * Real.log (⌊x⌋₊ : ℝ) - (Real.pi ^ 2 / 16) * x * Real.log x =
        -((Real.pi ^ 2 / 16) * x * (Real.log x - Real.log (⌊x⌋₊ : ℝ))) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hlog_diff)]
    exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq (by ring)
  have h12 := abs_sub_le (gSum x)
    ((Real.pi / 4) * x * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (aFun d : ℝ) / (d : ℝ))
    ((Real.pi ^ 2 / 16) * x * Real.log (⌊x⌋₊ : ℝ))
  have h23 := abs_sub_le (gSum x) ((Real.pi ^ 2 / 16) * x * Real.log (⌊x⌋₊ : ℝ))
    ((Real.pi ^ 2 / 16) * x * Real.log x)
  linarith

/-! ### 4. Squarefree Second-Moment Asymptotic (``) -/

private lemma sum_fSf_eq_tsum_hFun_mul_gSum (Y : ℝ) :
    ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (fSf m : ℝ) = ∑' d : ℕ, (hFun d : ℝ) * gSum (Y / (d : ℝ)) := by
  have hconv : ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (fSf m : ℝ) =
      ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (hFun d : ℝ) * gSum (Y / (d : ℝ)) := by
    rw [← hFun_mul_gFun_eq_fSf, sum_Icc_mul_arith_eq]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [gSum, Nat.floor_div_natCast]
  rw [hconv]
  symm
  refine tsum_eq_sum fun d hd ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hd
  rcases hd with hd0 | hdgt
  · have : d = 0 := by omega
    subst this; simp [hFun]
  · have hlt : Y / (d : ℝ) < 1 := by
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      rw [div_lt_one hdpos]
      have h2 : (⌊Y⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hdgt
      linarith [Nat.lt_floor_add_one Y]
    simp [gSum, Nat.floor_eq_zero.mpr hlt]

/-- **Squarefree second-moment asymptotic** (``):
there exists a positive constant $\mathfrak{h} > 0$ such that
$\sum_{1 \le m \le Y} \mu^2(m) r_2(m)^2 \sim \mathfrak{h}\, Y \log Y$ as $Y \to \infty$. -/
theorem exists_tendsto_sum_moebiusSq_sumTwoSquares_sq :
    ∃ h : ℝ, 0 < h ∧ Filter.Tendsto
      (fun Y : ℝ ↦
        (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊,
          (ArithmeticFunction.moebiusSq m : ℝ) * (sumTwoSquares m : ℝ) ^ 2) /
          (Y * Real.log Y))
      Filter.atTop (nhds h) := by
  obtain ⟨C_G, hCG, hgSum_le⟩ := exists_gSum_le
  obtain ⟨K_G, hKG, hgSum_asymp⟩ := exists_abs_gSum_sub_main
  let cSf : ℝ := ∑' d : ℕ, (hFun d : ℝ) / (d : ℝ)
  have hcSf_pos : 0 < cSf := tsum_hFun_div_pos
  refine ⟨Real.pi ^ 2 * cSf, by positivity, ?_⟩
  let term : ℝ → ℕ → ℝ := fun Y d ↦ (hFun d : ℝ) * gSum (Y / (d : ℝ)) / (Y * Real.log Y)
  let limTerm : ℕ → ℝ := fun d ↦ (Real.pi ^ 2 / 16) * ((hFun d : ℝ) / (d : ℝ))
  let bound : ℕ → ℝ := fun d ↦ (2 * C_G) * |(hFun d : ℝ) / (d : ℝ)|
  have hpt : ∀ d : ℕ, Tendsto (fun Y : ℝ ↦ term Y d) atTop (nhds (limTerm d)) := fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd
    · simp only [term, limTerm, hFun, ArithmeticFunction.coe_mk, ↓reduceIte, Int.cast_zero,
        zero_mul, zero_div, mul_zero]
      exact tendsto_const_nhds
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      let B : ℝ := |(hFun d : ℝ)| * (K_G + (Real.pi ^ 2 / 16) * Real.log (d : ℝ)) / (d : ℝ)
      have hlog_inv : Tendsto (fun Y : ℝ ↦ B / Real.log Y) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
      refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ hlog_inv)
      filter_upwards [eventually_ge_atTop (max (Real.exp 1) (2 * (d : ℝ)))] with Y hY
      have hYe : Real.exp 1 ≤ Y := (le_max_left _ _).trans hY
      have hY_pos : 0 < Y := (Real.exp_pos 1).trans_le hYe
      have hlogY_ge1 : 1 ≤ Real.log Y := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hYe
      have hYd_ge2 : 2 ≤ Y / (d : ℝ) := (le_div_iff₀ hd_pos).mpr ((le_max_right _ _).trans hY)
      have hden_pos : 0 < Y * Real.log Y := mul_pos hY_pos (by linarith)
      have hlogd_nn : 0 ≤ Real.log (d : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hd)
      have hnum : |gSum (Y / (d : ℝ)) - (Real.pi ^ 2 / 16) * (Y / (d : ℝ)) * Real.log Y| ≤
          (K_G + (Real.pi ^ 2 / 16) * Real.log (d : ℝ)) * (Y / (d : ℝ)) := by
        have hG := hgSum_asymp (Y / (d : ℝ)) hYd_ge2
        rw [Real.log_div hY_pos.ne' hd_pos.ne'] at hG
        have habs : |(Real.pi ^ 2 / 16) * (Y / (d : ℝ)) * Real.log (d : ℝ)| =
            (Real.pi ^ 2 / 16) * (Y / (d : ℝ)) * Real.log (d : ℝ) := abs_of_nonneg (by positivity)
        have htri := abs_sub (gSum (Y / (d : ℝ)) -
            (Real.pi ^ 2 / 16) * (Y / (d : ℝ)) * (Real.log Y - Real.log (d : ℝ)))
          ((Real.pi ^ 2 / 16) * (Y / (d : ℝ)) * Real.log (d : ℝ))
        rw [show gSum (Y / (d : ℝ)) - (Real.pi ^ 2 / 16) * (Y / (d : ℝ)) * Real.log Y =
            (gSum (Y / (d : ℝ)) -
              (Real.pi ^ 2 / 16) * (Y / (d : ℝ)) * (Real.log Y - Real.log (d : ℝ))) -
            (Real.pi ^ 2 / 16) * (Y / (d : ℝ)) * Real.log (d : ℝ) by ring]
        linarith
      have hdiff_eq : term Y d - limTerm d =
          (hFun d : ℝ) * (gSum (Y / (d : ℝ)) - (Real.pi ^ 2 / 16) * (Y / (d : ℝ)) * Real.log Y) /
            (Y * Real.log Y) := by
        dsimp [term, limTerm]; field_simp [hd_pos.ne', hY_pos.ne', (by linarith : Real.log Y ≠ 0)]
      rw [Real.norm_eq_abs, hdiff_eq, abs_div, abs_mul, abs_of_pos hden_pos]
      calc |(hFun d : ℝ)| * |gSum (Y / (d : ℝ)) - (Real.pi ^ 2 / 16) * (Y / (d : ℝ)) * Real.log Y| /
            (Y * Real.log Y)
          ≤ |(hFun d : ℝ)| * ((K_G + (Real.pi ^ 2 / 16) * Real.log (d : ℝ)) * (Y / (d : ℝ))) /
            (Y * Real.log Y) := by gcongr
        _ = B / Real.log Y := by
            dsimp [B]; field_simp [hd_pos.ne', hY_pos.ne', (by linarith : Real.log Y ≠ 0)]
  have hdom : ∀ᶠ Y : ℝ in atTop, ∀ d : ℕ, ‖term Y d‖ ≤ bound d := by
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with Y hY d
    rcases eq_or_ne d 0 with rfl | hd
    · simp [term, bound, hFun]
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd
      have hd_pos : (0 : ℝ) < d := by linarith
      have hY_pos : 0 < Y := (Real.exp_pos 1).trans_le hY
      have hlogY_ge1 : 1 ≤ Real.log Y := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hY
      have hden_pos : 0 < Y * Real.log Y := mul_pos hY_pos (by linarith)
      have hlog_le : 1 + max 0 (Real.log (Y / (d : ℝ))) ≤ 2 * Real.log Y := by
        have h1 : Real.log (Y / (d : ℝ)) ≤ Real.log Y :=
          Real.log_le_log (div_pos hY_pos hd_pos) (div_le_self hY_pos.le hd1)
        linarith [max_le (by linarith : (0 : ℝ) ≤ Real.log Y) h1]
      rw [Real.norm_eq_abs]; dsimp [term, bound]
      rw [abs_div, abs_mul, abs_of_nonneg (gSum_nonneg _), abs_of_pos hden_pos, abs_div,
        abs_of_pos hd_pos]
      calc |(hFun d : ℝ)| * gSum (Y / (d : ℝ)) / (Y * Real.log Y)
          ≤ |(hFun d : ℝ)| * (C_G * (Y / (d : ℝ)) * (1 + max 0 (Real.log (Y / (d : ℝ))))) /
            (Y * Real.log Y) := by gcongr; exact hgSum_le (Y / (d : ℝ)) (by positivity)
        _ ≤ |(hFun d : ℝ)| * (C_G * (Y / (d : ℝ)) * (2 * Real.log Y)) / (Y * Real.log Y) := by
            gcongr
        _ = 2 * C_G * (|(hFun d : ℝ)| / (d : ℝ)) := by
            field_simp [hd_pos.ne', hY_pos.ne', (by linarith : Real.log Y ≠ 0)]
  have h16 := (tendsto_tsum_of_dominated_convergence (summable_abs_hFun_div.mul_left (2 * C_G))
    hpt hdom).const_mul (16 : ℝ)
  rw [show 16 * ∑' d : ℕ, limTerm d = Real.pi ^ 2 * cSf by
    simp only [limTerm, tsum_mul_left, cSf]; ring] at h16
  refine h16.congr' ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with Y _
  have h16f : ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊,
      (ArithmeticFunction.moebiusSq m : ℝ) * (sumTwoSquares m : ℝ) ^ 2 =
      16 * ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (fSf m : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have h4 : (sumTwoSquares m : ℝ) = 4 * (aFun m : ℝ) := by
      exact_mod_cast (four_mul_aFun_eq (Finset.mem_Icc.mp hm).1).symm
    rw [h4, fSf_apply]; push_cast; ring
  rw [h16f, sum_fSf_eq_tsum_hFun_mul_gSum Y, mul_div_assoc, tsum_div_const]

/-! ### 5. Summability and Two-Sided Tail Bounds (``–``) -/

/-- Summability of the squarefree weighted series
$\sum_{m=1}^\infty \mu^2(m) r_2(m)^2 / m^2$. -/
theorem summable_moebiusSq_mul_sumTwoSquares_sq_div_sq :
    Summable fun m : ℕ ↦
      (ArithmeticFunction.moebiusSq (m + 1) : ℝ) * (sumTwoSquares (m + 1) : ℝ) ^ 2 /
        ((m + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨_, _, hsum, _⟩ := exists_tsum_tail_sumTwoSquares_sq_div_sq
  refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  have hmu : (ArithmeticFunction.moebiusSq (m + 1) : ℝ) ≤ 1 := by
    rw [ArithmeticFunction.moebiusSq_apply]; split_ifs <;> norm_num
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hmu (sq_nonneg _)).trans_eq (one_mul _)) (sq_nonneg _)

/-- Two-sided tail comparability (``–``):
there exist constants $c_1, c_2 > 0$ and $L_0 \ge 2$ such that for all $\ell \ge L_0$,
$c_1 \frac{\log \ell}{\ell} \le \sum_{m \ge \ell} \mu^2(m) \frac{r_2(m)^2}{m^2}
\le c_2 \frac{\log \ell}{\ell}$. -/
theorem exists_tsum_tail_moebiusSq_sumTwoSquares_sq_div_sq_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ ℓ : ℕ, L₀ ≤ ℓ →
      c₁ * Real.log (ℓ : ℝ) / (ℓ : ℝ) ≤
        (∑' m : ℕ, if ℓ ≤ m + 1 then
          (ArithmeticFunction.moebiusSq (m + 1) : ℝ) * (sumTwoSquares (m + 1) : ℝ) ^ 2 /
            ((m + 1 : ℕ) : ℝ) ^ 2 else 0) ∧
      (∑' m : ℕ, if ℓ ≤ m + 1 then
        (ArithmeticFunction.moebiusSq (m + 1) : ℝ) * (sumTwoSquares (m + 1) : ℝ) ^ 2 /
          ((m + 1 : ℕ) : ℝ) ^ 2 else 0) ≤
        c₂ * Real.log (ℓ : ℝ) / (ℓ : ℝ) := by
  obtain ⟨h, hh, htend⟩ := exists_tendsto_sum_moebiusSq_sumTwoSquares_sq
  obtain ⟨C, hC, hsum_full, htail_up⟩ := exists_tsum_tail_sumTwoSquares_sq_div_sq
  obtain ⟨Y₀, hY₀⟩ := Metric.tendsto_atTop.mp htend (h / 4) (by positivity)
  let w : ℕ → ℝ := fun k ↦ (ArithmeticFunction.moebiusSq k : ℝ) * (sumTwoSquares k : ℝ) ^ 2
  refine ⟨7 * h / 64, 6 * C, by positivity, by positivity, max 3 (⌈Y₀⌉₊ + 2), by omega,
    fun ℓ hℓ ↦ ?_⟩
  have hℓ3 : 3 ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hlogℓ_gt1 : 1 < Real.log (ℓ : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le (by exact_mod_cast hℓ3))
  have htail_sum : Summable fun m : ℕ ↦
      if ℓ ≤ m + 1 then w (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 2 else 0 :=
    summable_moebiusSq_mul_sumTwoSquares_sq_div_sq.of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
  constructor
  · have hY₀_sub : Y₀ ≤ ((ℓ - 1 : ℕ) : ℝ) :=
      (Nat.le_ceil Y₀).trans (by
        have := (le_max_right 3 (⌈Y₀⌉₊ + 2)).trans hℓ; exact_mod_cast (by omega : ⌈Y₀⌉₊ ≤ ℓ - 1))
    have hlo_blk := hY₀ ((4 * ℓ : ℕ) : ℝ)
      (hY₀_sub.trans (by exact_mod_cast (by omega : ℓ - 1 ≤ 4 * ℓ)))
    have hhi_blk := hY₀ ((ℓ - 1 : ℕ) : ℝ) hY₀_sub
    rw [Real.dist_eq, abs_lt, Nat.floor_natCast] at hlo_blk hhi_blk
    have h4ℓ_pos : (0 : ℝ) < (4 * ℓ : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlog4_le : Real.log (ℓ : ℝ) ≤ Real.log ((4 * ℓ : ℕ) : ℝ) :=
      Real.log_le_log hℓ_pos (by exact_mod_cast (by omega : ℓ ≤ 4 * ℓ))
    have hS4 : 3 * h * (ℓ : ℝ) * Real.log (ℓ : ℝ) ≤ ∑ m ∈ Finset.Icc 1 (4 * ℓ), w m := by
      have h1 : 3 * h / 4 < (∑ m ∈ Finset.Icc 1 (4 * ℓ), w m) /
          (((4 * ℓ : ℕ) : ℝ) * Real.log ((4 * ℓ : ℕ) : ℝ)) := by
        dsimp only [w]; linarith [hlo_blk.1]
      have h2 := (lt_div_iff₀ (mul_pos h4ℓ_pos (by linarith))).mp h1
      have hprod4 : (ℓ : ℝ) * Real.log (ℓ : ℝ) ≤ (ℓ : ℝ) * Real.log ((4 * ℓ : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog4_le hℓ_pos.le
      rw [show ((4 * ℓ : ℕ) : ℝ) = 4 * (ℓ : ℝ) by push_cast; ring] at h2 hprod4
      linarith [mul_le_mul_of_nonneg_left hprod4 (by positivity : 0 ≤ 3 * h)]
    have hℓm1_pos : (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogm1_pos : 0 < Real.log ((ℓ - 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ - 1))
    have hSm1 : ∑ m ∈ Finset.Icc 1 (ℓ - 1), w m ≤ (5 * h / 4) * (ℓ : ℝ) * Real.log (ℓ : ℝ) := by
      have h1 : (∑ m ∈ Finset.Icc 1 (ℓ - 1), w m) /
          (((ℓ - 1 : ℕ) : ℝ) * Real.log ((ℓ - 1 : ℕ) : ℝ)) < 5 * h / 4 := by
        dsimp only [w]; linarith [hhi_blk.2]
      have h2 := (div_lt_iff₀ (mul_pos hℓm1_pos hlogm1_pos)).mp h1
      have hle_cast : ((ℓ - 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Nat.sub_le ℓ 1
      have hprod : ((ℓ - 1 : ℕ) : ℝ) * Real.log ((ℓ - 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) * Real.log (ℓ : ℝ) :=
        mul_le_mul hle_cast (Real.log_le_log hℓm1_pos hle_cast) hlogm1_pos.le hℓ_pos.le
      linarith [mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 5 * h / 4)]
    have hdiff : (7 * h / 4) * (ℓ : ℝ) * Real.log (ℓ : ℝ) ≤ ∑ m ∈ Finset.Icc ℓ (4 * ℓ), w m := by
      have hdisj : Disjoint (Finset.Icc 1 (ℓ - 1)) (Finset.Icc ℓ (4 * ℓ)) :=
        Finset.disjoint_left.mpr fun m h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
      have hunion : Finset.Icc 1 (ℓ - 1) ∪ Finset.Icc ℓ (4 * ℓ) = Finset.Icc 1 (4 * ℓ) := by
        ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      linarith [Finset.sum_union hdisj (f := w) |>.symm.trans (by rw [hunion])]
    have hbij : ∑ k ∈ Finset.Icc ℓ (4 * ℓ), w k / (k : ℝ) ^ 2 =
        ∑ m ∈ Finset.Ico (ℓ - 1) (4 * ℓ),
          if ℓ ≤ m + 1 then w (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 2 else 0 :=
      Finset.sum_nbij' (fun k ↦ k - 1) (fun m ↦ m + 1)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega)
        (fun m hm ↦ by rw [Finset.mem_Ico] at hm; rw [Finset.mem_Icc]; omega)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by omega)
        (fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          simp [show k - 1 + 1 = k by omega, hk.1])
    calc 7 * h / 64 * Real.log (ℓ : ℝ) / (ℓ : ℝ)
        = ((7 * h / 4) * (ℓ : ℝ) * Real.log (ℓ : ℝ)) / ((4 * ℓ : ℕ) : ℝ) ^ 2 := by
          push_cast; field_simp [hℓ_pos.ne']; ring
      _ ≤ (∑ k ∈ Finset.Icc ℓ (4 * ℓ), w k) / ((4 * ℓ : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hdiff (sq_nonneg _)
      _ = ∑ k ∈ Finset.Icc ℓ (4 * ℓ), w k / ((4 * ℓ : ℕ) : ℝ) ^ 2 := Finset.sum_div _ _ _
      _ ≤ ∑ k ∈ Finset.Icc ℓ (4 * ℓ), w k / (k : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hk_pos.le (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2) 2)
      _ ≤ ∑' m : ℕ, if ℓ ≤ m + 1 then w (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 2 else 0 := by
          rw [hbij]; exact htail_sum.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity
  · let M : ℕ := ℓ - 1
    have hM1 : 1 ≤ M := by omega
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have htail_full_sum : Summable fun m : ℕ ↦
        if M < m + 1 then (sumTwoSquares (m + 1) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2 else 0 :=
      hsum_full.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
    have hpt_le : ∀ m : ℕ,
        (if ℓ ≤ m + 1 then w (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 2 else 0) ≤
        (if M < m + 1 then (sumTwoSquares (m + 1) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2 else 0) :=
      fun m ↦ by
        simp only [show ℓ ≤ m + 1 ↔ M < m + 1 by omega]
        split_ifs
        · have hmu : (ArithmeticFunction.moebiusSq (m + 1) : ℝ) ≤ 1 := by
            rw [ArithmeticFunction.moebiusSq_apply]; split_ifs <;> norm_num
          exact div_le_div_of_nonneg_right
            ((mul_le_mul_of_nonneg_right hmu (sq_nonneg _)).trans_eq (one_mul _)) (sq_nonneg _)
        · exact le_rfl
    have hMinv : (M : ℝ)⁻¹ ≤ 2 / (ℓ : ℝ) := by
      have h2M : (ℓ : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : ℓ ≤ 2 * M)
      rw [inv_eq_one_div, div_le_div_iff₀ hM_pos hℓ_pos]; linarith
    have hlog2M : 1 + Real.log (2 * (M : ℝ)) ≤ 3 * Real.log (ℓ : ℝ) := by
      have h2M_le : 2 * (M : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
        have hM_le : (M : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Nat.sub_le ℓ 1
        have hℓ3_r : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
        nlinarith
      have h1 : Real.log (2 * (M : ℝ)) ≤ 2 * Real.log (ℓ : ℝ) :=
        (Real.log_le_log (by positivity) h2M_le).trans_eq (by rw [Real.log_pow]; norm_num)
      linarith
    calc ∑' m : ℕ, (if ℓ ≤ m + 1 then w (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 2 else 0)
        ≤ ∑' m : ℕ, (if M < m + 1 then
            (sumTwoSquares (m + 1) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2 else 0) :=
          htail_sum.tsum_le_tsum hpt_le htail_full_sum
      _ ≤ C * (M : ℝ)⁻¹ * (1 + Real.log (2 * (M : ℝ))) := htail_up M hM1
      _ ≤ C * (2 / (ℓ : ℝ)) * (3 * Real.log (ℓ : ℝ)) := by
          have : 0 ≤ 1 + Real.log (2 * (M : ℝ)) := by
            have : (1 : ℝ) ≤ 2 * (M : ℝ) := by linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM1]
            linarith [Real.log_nonneg this]
          gcongr
      _ = 6 * C * Real.log (ℓ : ℝ) / (ℓ : ℝ) := by ring

end Papers.arxiv_2110_10796
