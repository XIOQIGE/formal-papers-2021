module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He-Xia Ni, "Some $q$-congruences involving
   central $q$-binomial coefficients", arXiv:2110.10361, https://arxiv.org/abs/2110.10361.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10361.FirstIdentities

import Mathlib.FieldTheory.Finite.Basic

/-!
# Corollaries 1.1 and 1.2: Cyclotomic $q$-Congruences and Modulo-$p$ Specializations

This module formalizes Corollary 1.1 (equations `` and ``) and Corollary 1.2
(equations `` and ``) from He-Xia Ni's paper *Some $q$-congruences involving
central $q$-binomial coefficients* (`arXiv:2110.10361`). Corollary 1.1 is proved over arbitrary
commutative rings `R` by reducing Theorem 1.1 modulo $\Phi_n(q)$ via Lemma 2.2 in `RatFunc ℚ`,
lifting to `ℤ` via monicity of $\Phi_n$, and base-changing along `ℤ → R`. Corollary 1.2 follows by
specializing $n = p^a$ and $q \to 1$ modulo an odd prime $p$.

## Main declarations

- `Papers.arxiv_2110_10361.exponent_qb6_eq`: divisibility by $4$ and rational-exponent
  identity for the $q$-exponent in Corollary 1.1, eq. ``.
- `Papers.arxiv_2110_10361.corollary_1_1_first`: first $q$-congruence of Corollary 1.1
  (``, eq. ``).
- `Papers.arxiv_2110_10361.corollary_1_1_second`: second $q$-congruence of Corollary 1.1
  (``, eq. ``).
- `Papers.arxiv_2110_10361.corollary_1_2_first`: first modulo-$p$ congruence of Corollary 1.2
  (``, eq. ``).
- `Papers.arxiv_2110_10361.corollary_1_2_second`: second modulo-$p$ congruence of Corollary 1.2
  (``, eq. ``).

## Source correspondence

- `main.tex` (`arXiv:2110.10361`):
  - Corollary 1.1 (``, eqs. `` and ``, lines 174–189;
    proof lines 375–395): `exponent_qb6_eq`, `corollary_1_1_first`, `corollary_1_1_second`.
  - Corollary 1.2 (``, eqs. `` and ``, lines 193–205):
    `corollary_1_2_first`, `corollary_1_2_second`.

## Formalization Notes

None for Corollaries 1.1 and 1.2.
-/

public section

namespace Papers.arxiv_2110_10361

open scoped Polynomial LaurentPolynomial

section Helpers

private noncomputable def mapLaurentInt (R : Type*) [CommRing R] : ℤ[T;T⁻¹] →+* R[T;T⁻¹] :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (Int.castRingHom R))
    ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
      by rw [← LaurentPolynomial.T_add]; simp,
      by rw [← LaurentPolynomial.T_add]; simp⟩

private lemma mapLaurentInt_T (R : Type*) [CommRing R] (k : ℤ) :
    mapLaurentInt R (LaurentPolynomial.T k) = LaurentPolynomial.T k := by
  unfold mapLaurentInt
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · rw [LaurentPolynomial.eval₂_T_n]
    change (LaurentPolynomial.T (1 : ℤ) : R[T;T⁻¹]) ^ m = LaurentPolynomial.T (m : ℤ)
    rw [LaurentPolynomial.T_pow, mul_one]
  · rw [LaurentPolynomial.eval₂_T_neg_n]
    change (LaurentPolynomial.T (-1 : ℤ) : R[T;T⁻¹]) ^ m = LaurentPolynomial.T (-(m : ℤ))
    rw [LaurentPolynomial.T_pow, mul_neg_one]

private lemma mapLaurentInt_toLaurent (R : Type*) [CommRing R] (p : ℤ[X]) :
    mapLaurentInt R p.toLaurent = (p.map (Int.castRingHom R)).toLaurent := by
  unfold mapLaurentInt
  rw [LaurentPolynomial.eval₂_toLaurent]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, Polynomial.map_add, map_add, hp, hq]
  | monomial m a =>
    rw [Polynomial.eval₂_monomial, Polynomial.map_monomial, Polynomial.toLaurent_C_mul_T]
    change LaurentPolynomial.C (a : R) * (LaurentPolynomial.T (1 : ℤ) : R[T;T⁻¹]) ^ m =
      LaurentPolynomial.C (Int.castRingHom R a) * LaurentPolynomial.T (m : ℤ)
    rw [LaurentPolynomial.T_pow, mul_one]
    rfl

private lemma ratFuncModEq_qBinom_two_mul_zero {n m : ℕ} (hn : 1 < n) (hm1 : 1 ≤ m)
    (hmn : m < n) :
    RatFuncModEq n (QAnalogue.qBinom (RatFunc.X : RatFunc ℚ) (2 * n) m) 0 := by
  have hndvd : ¬ (n ∣ m) := fun hdvd ↦ by
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hdvd := lemma_qBinom_mul_mod_cyclotomic ℤ hn 2 m
  simp only [hndvd, ite_false, sub_zero] at hdvd
  have hmod := ratFuncModEq_of_poly_dvd (P := QAnalogue.polyQBinom ℤ (2 * n) m) (Q := 0)
    (by simpa using hdvd)
  rw [QAnalogue.map_polyQBinom, QAnalogue.polyQBinom_def, QAnalogue.map_qBinom,
    RatFunc.algebraMap_X, Polynomial.map_zero, map_zero] at hmod
  exact hmod

private lemma isCoprime_denom_div_one_add_X_pow {n : ℕ} (hn : 0 < n) (P : ℚ[X]) :
    IsCoprime
      (algebraMap ℚ[X] (RatFunc ℚ) P /
        (1 + (RatFunc.X : RatFunc ℚ) ^ n)).denom
      (Polynomial.cyclotomic n ℚ) := by
  have hQ0 : (1 + (Polynomial.X : ℚ[X]) ^ n) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : ℚ[X] ↦ p.coeff n) h
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_zero] at hc
    split_ifs at hc with h0
    · omega
    · simp at hc
  have heq : algebraMap ℚ[X] (RatFunc ℚ) P / (1 + (RatFunc.X : RatFunc ℚ) ^ n) =
      algebraMap ℚ[X] (RatFunc ℚ) P /
        algebraMap ℚ[X] (RatFunc ℚ) (1 + Polynomial.X ^ n) := by
    simp [RatFunc.algebraMap_X]
  have hden_dvd := (RatFunc.denom_dvd hQ0).mpr ⟨P, heq⟩
  exact (isCoprime_one_add_X_pow_cyclotomic hn).of_isCoprime_of_dvd_left hden_dvd

private lemma cyclotomic_dvd_of_ratFuncModEq {n : ℕ} {P Q : ℤ[X]}
    (h : RatFuncModEq n
      (algebraMap ℚ[X] (RatFunc ℚ) (P.map (Int.castRingHom ℚ)))
      (algebraMap ℚ[X] (RatFunc ℚ) (Q.map (Int.castRingHom ℚ)))) :
    Polynomial.cyclotomic n ℤ ∣ P - Q := by
  rw [ratFuncModEq_iff] at h
  have hdvdQ : Polynomial.cyclotomic n ℚ ∣ (P - Q).map (Int.castRingHom ℚ) := by
    have hnum := h.2
    rw [← map_sub, ← Polynomial.map_sub, RatFunc.num_algebraMap] at hnum
    exact hnum
  have hmonicZ : (Polynomial.cyclotomic n ℤ).Monic := Polynomial.cyclotomic.monic n ℤ
  have hmonicQ : (Polynomial.cyclotomic n ℚ).Monic := Polynomial.cyclotomic.monic n ℚ
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hmonicZ]
  have hmap0 : ((P - Q) %ₘ Polynomial.cyclotomic n ℤ).map (Int.castRingHom ℚ) = 0 := by
    rw [Polynomial.map_modByMonic (Int.castRingHom ℚ) hmonicZ, Polynomial.map_cyclotomic]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hmonicQ).mpr hdvdQ
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hmap0)

end Helpers

section Corollary1_1

/-- Integrality and rational-exponent equivalence for the $q$-exponent in `corollary_1_1_first`:
when $1 \le n$, $d < n$, and $n \not\equiv d \pmod 2$, we have $4 \mid (n - 1)^2 - d^2$ and
$\lfloor 3 ((n - 1)^2 - d^2) / 4 \rfloor - 1 = 3 (n - 1)^2 / 4 - 3 d^2 / 4 - 1$ in $\mathbb{Q}$. -/
theorem exponent_qb6_eq {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) (hpar : n % 2 ≠ d % 2) :
    4 ∣ (n - 1) ^ 2 - d ^ 2 ∧
      (((3 * ((n - 1) ^ 2 - d ^ 2) / 4 : ℕ) - 1 : ℤ) : ℚ) =
        3 * ((n - 1 : ℚ) ^ 2) / 4 - 3 * (d : ℚ) ^ 2 / 4 - 1 := by
  set m := (n - 1 - d) / 2
  have hn1 : n - 1 = d + 2 * m := by omega
  have hsq : (n - 1) ^ 2 - d ^ 2 = 4 * (d * m + m ^ 2) := by
    rw [hn1, show (d + 2 * m) ^ 2 = d ^ 2 + 4 * (d * m + m ^ 2) by ring,
      Nat.add_sub_cancel_left]
  refine ⟨⟨d * m + m ^ 2, hsq⟩, ?_⟩
  have hdiv : 3 * ((n - 1) ^ 2 - d ^ 2) / 4 = 3 * (d * m + m ^ 2) := by
    rw [hsq, show 3 * (4 * (d * m + m ^ 2)) = (3 * (d * m + m ^ 2)) * 4 by ring,
      Nat.mul_div_cancel _ (by decide)]
  have hn_rat : (n : ℚ) - 1 = (d : ℚ) + 2 * (m : ℚ) := by
    have hcast := congrArg (Nat.cast (R := ℚ)) hn1
    rw [Nat.cast_sub hn] at hcast
    simpa [Nat.cast_add, Nat.cast_mul] using hcast
  rw [hdiv, hn_rat]
  push_cast
  ring

private noncomputable def lhsCorFirstPoly (R : Type*) [CommRing R] (n d : ℕ) : R[X] :=
  ∑ k ∈ Finset.range n,
    Polynomial.X ^ k * QAnalogue.polyQBinom R (2 * k) (k + d) *
      QAnalogue.qPochhammer (-(Polynomial.X ^ (k + 1))) Polynomial.X (n - 1 - k)

private noncomputable def rhsCorFirstLaurent (R : Type*) [CommRing R] (n d : ℕ) : R[T;T⁻¹] :=
  if n % 2 = d % 2 then (0 : R[T;T⁻¹])
  else if n % 4 = (d + 1) % 4 then
    LaurentPolynomial.T ((3 * ((n - 1) ^ 2 - d ^ 2) / 4 : ℕ) - 1 : ℤ)
  else
    -LaurentPolynomial.T ((3 * ((n - 1) ^ 2 - d ^ 2) / 4 : ℕ) - 1 : ℤ)

private lemma map_lhsCorFirstPoly (R : Type*) [CommRing R] (n d : ℕ) :
    (lhsCorFirstPoly ℤ n d).map (Int.castRingHom R) = lhsCorFirstPoly R n d := by
  unfold lhsCorFirstPoly
  rw [← Polynomial.coe_mapRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, map_pow, QAnalogue.map_qPochhammer, map_neg, map_pow]
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_X, QAnalogue.map_polyQBinom]

private lemma laurentToRatFunc_lhsCorFirstPoly (n d : ℕ) :
    laurentToRatFunc (lhsCorFirstPoly ℤ n d).toLaurent =
      ∑ k ∈ Finset.range n,
        (RatFunc.X : RatFunc ℚ) ^ k * QAnalogue.qBinom RatFunc.X (2 * k) (k + d) *
          QAnalogue.qPochhammer (-(RatFunc.X ^ (k + 1))) RatFunc.X (n - 1 - k) := by
  rw [laurentToRatFunc_toLaurent, map_lhsCorFirstPoly]
  unfold lhsCorFirstPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, map_pow, QAnalogue.polyQBinom_def, QAnalogue.map_qBinom,
    QAnalogue.map_qPochhammer, map_neg, map_pow, RatFunc.algebraMap_X]

private noncomputable def termQb17 (n d k : ℕ) : RatFunc ℚ :=
  (-1 : RatFunc ℚ) ^ ((n - d - k) / 2) *
    (RatFunc.X : RatFunc ℚ) ^ (3 * ((n - k) ^ 2 - d ^ 2) / 4 + (n - k)) *
    (((1 - RatFunc.X ^ k) * (1 + RatFunc.X ^ (n + 1 - k))) /
      ((1 - RatFunc.X ^ (2 * n + 1 - k)) * (1 + RatFunc.X ^ n))) *
    QAnalogue.qBinom RatFunc.X (2 * n) k

private lemma ratFuncModEq_termQb17_zero_of_ne_one {n d k : ℕ} (hn : 1 < n)
    (hk_le : k ≤ n - d) (hk_ne : k ≠ 1) :
    RatFuncModEq n (termQb17 n d k) 0 := by
  rcases k with _ | _ | k'
  · unfold termQb17
    rw [pow_zero, sub_self, zero_mul, zero_div, mul_zero, zero_mul]
    exact ratFuncModEq_refl n 0
  · exact absurd rfl hk_ne
  · set m := k' + 2
    have hm1 : 1 ≤ m := by omega
    have hmn : m ≤ n := by omega
    have hsub : 2 * n + 1 - m = 2 * n - m + 1 := by omega
    have hrewrite : termQb17 n d m =
        (algebraMap ℚ[X] (RatFunc ℚ)
            ((-1 : ℚ[X]) ^ ((n - d - m) / 2) *
              Polynomial.X ^ (3 * ((n - m) ^ 2 - d ^ 2) / 4 + (n - m)) *
              (1 + Polynomial.X ^ (n + 1 - m))) /
            (1 + (RatFunc.X : RatFunc ℚ) ^ n)) *
          QAnalogue.qBinom RatFunc.X (2 * n) (m - 1) := by
      unfold termQb17
      rw [hsub, ← div_mul_div_comm,
        ← one_sub_pow_div_mul_qBinom_X (K := ℚ) (n := 2 * n) (k := m) hm1 (by omega)]
      simp only [map_mul, map_pow, map_neg, map_one, map_add, RatFunc.algebraMap_X]
      ring
    rw [hrewrite]
    have hcop := isCoprime_denom_div_one_add_X_pow (by omega : 0 < n)
      ((-1 : ℚ[X]) ^ ((n - d - m) / 2) *
        Polynomial.X ^ (3 * ((n - m) ^ 2 - d ^ 2) / 4 + (n - m)) *
        (1 + Polynomial.X ^ (n + 1 - m)))
    have hqb := ratFuncModEq_qBinom_two_mul_zero hn (by omega : 1 ≤ m - 1) (by omega : m - 1 < n)
    simpa only [mul_zero] using ratFuncModEq_mul_left hcop hqb

private lemma ratFuncModEq_termQb17_one {n d : ℕ} (hn : 1 < n) (hd : d < n)
    (hpar : n % 2 ≠ d % 2) :
    RatFuncModEq n (termQb17 n d 1) (laurentToRatFunc (rhsCorFirstLaurent ℤ n d)) := by
  have h1 : termQb17 n d 1 =
      (-1 : RatFunc ℚ) ^ ((n - d - 1) / 2) *
        (RatFunc.X : RatFunc ℚ) ^ (3 * ((n - 1) ^ 2 - d ^ 2) / 4 + (n - 1)) := by
    unfold termQb17
    have hnen : 1 + (RatFunc.X : RatFunc ℚ) ^ n ≠ 0 := one_add_X_pow_ne_zero (by omega)
    rw [show n + 1 - 1 = n by omega, mul_div_mul_right _ _ hnen,
      show 2 * n + 1 - 1 = 2 * n - 1 + 1 by omega, mul_assoc,
      one_sub_pow_div_mul_qBinom_X (K := ℚ) (n := 2 * n) (k := 1) le_rfl (by omega),
      Nat.sub_self, QAnalogue.qBinom_zero_right, mul_one]
  rw [h1]
  set E : ℕ := 3 * ((n - 1) ^ 2 - d ^ 2) / 4
  have hexp : ((RatFunc.X : RatFunc ℚ) ^ (E + (n - 1))) =
      (RatFunc.X : RatFunc ℚ) ^ n * (RatFunc.X : RatFunc ℚ) ^ ((E : ℤ) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast ((RatFunc.X : RatFunc ℚ)) n,
      ← zpow_add₀ ratFunc_X_ne_zero]
    congr 1
    omega
  have hXmod : RatFuncModEq n ((RatFunc.X : RatFunc ℚ) ^ (E + (n - 1)))
      ((RatFunc.X : RatFunc ℚ) ^ ((E : ℤ) - 1)) := by
    rw [hexp]
    simpa only [one_mul] using ratFuncModEq_mul_right
      (isCoprime_denom_X_zpow_cyclotomic (by omega) ((E : ℤ) - 1))
      (ratFuncModEq_X_pow_one (by omega))
  have hs_cop : IsCoprime ((-1 : RatFunc ℚ) ^ ((n - d - 1) / 2)).denom
      (Polynomial.cyclotomic n ℚ) := by
    have hs_alg : (-1 : RatFunc ℚ) ^ ((n - d - 1) / 2) =
        algebraMap ℚ[X] (RatFunc ℚ) ((-1 : ℚ[X]) ^ ((n - d - 1) / 2)) := by
      simp
    rw [hs_alg, RatFunc.denom_algebraMap]
    exact isCoprime_one_left
  have hmul := ratFuncModEq_mul_left hs_cop hXmod
  have hrhs : (-1 : RatFunc ℚ) ^ ((n - d - 1) / 2) * (RatFunc.X : RatFunc ℚ) ^ ((E : ℤ) - 1) =
      laurentToRatFunc (rhsCorFirstLaurent ℤ n d) := by
    unfold rhsCorFirstLaurent
    simp only [hpar, ite_false]
    by_cases h4 : n % 4 = (d + 1) % 4
    · simp only [h4, ite_true, laurentToRatFunc_T]
      have hev : Even ((n - d - 1) / 2) := ⟨(n - d - 1) / 4, by omega⟩
      rw [hev.neg_one_pow, one_mul]
    · simp only [h4, ite_false, map_neg, laurentToRatFunc_T]
      have hodd : Odd ((n - d - 1) / 2) := ⟨(n - d - 3) / 4, by omega⟩
      rw [hodd.neg_one_pow, neg_one_mul]
  rwa [hrhs] at hmul

private lemma corollary_1_1_first_int {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) :
    (Polynomial.cyclotomic n ℤ).toLaurent ∣
      (lhsCorFirstPoly ℤ n d).toLaurent - rhsCorFirstLaurent ℤ n d := by
  rcases eq_or_lt_of_le hn with rfl | hn1
  · obtain rfl : d = 0 := by omega
    rw [Polynomial.cyclotomic_one]
    have hlhs : (lhsCorFirstPoly ℤ 1 0).toLaurent = 1 := by
      unfold lhsCorFirstPoly
      simp
    have hrhs : rhsCorFirstLaurent ℤ 1 0 = LaurentPolynomial.T (-1 : ℤ) := by
      unfold rhsCorFirstLaurent
      simp
    rw [hlhs, hrhs]
    refine ⟨LaurentPolynomial.T (-1 : ℤ), ?_⟩
    simp only [map_sub, map_one, Polynomial.toLaurent_X]
    rw [sub_mul, one_mul, ← LaurentPolynomial.T_add]
    simp
  · refine cyclotomic_toLaurent_dvd_of_ratFuncModEq ?_
    rw [laurentToRatFunc_lhsCorFirstPoly, theorem_1_1_first hn hd]
    set S := (Finset.range (n - d + 1)).filter (fun k ↦ k % 2 = (n - d) % 2)
    change RatFuncModEq n (∑ k ∈ S, termQb17 n d k) (laurentToRatFunc (rhsCorFirstLaurent ℤ n d))
    by_cases hpar : n % 2 = d % 2
    · have hrhs0 : laurentToRatFunc (rhsCorFirstLaurent ℤ n d) = 0 := by
        unfold rhsCorFirstLaurent
        simp only [hpar, ite_true, map_zero]
      rw [hrhs0]
      have hsum := ratFuncModEq_sum (s := S) (n := n) (f := termQb17 n d) (g := fun _ ↦ 0)
        fun k hk ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hk
          exact ratFuncModEq_termQb17_zero_of_ne_one hn1 (by omega) (by omega)
      simpa using hsum
    · have h1_mem : 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        omega
      rw [← Finset.add_sum_erase S (termQb17 n d) h1_mem]
      have hrest : RatFuncModEq n (∑ k ∈ S.erase 1, termQb17 n d k) 0 := by
        have hsum := ratFuncModEq_sum (s := S.erase 1) (n := n) (f := termQb17 n d)
          (g := fun _ ↦ 0) fun k hk ↦ by
            have hk_ne : k ≠ 1 := (Finset.mem_erase.mp hk).1
            have hk_S : k ∈ S := (Finset.mem_erase.mp hk).2
            rw [Finset.mem_filter, Finset.mem_range] at hk_S
            exact ratFuncModEq_termQb17_zero_of_ne_one hn1 (by omega) hk_ne
        simpa using hsum
      simpa only [add_zero] using
        ratFuncModEq_add (ratFuncModEq_termQb17_one hn1 hd hpar) hrest

/-- First cyclotomic central $q$-binomial congruence: for $n \ge 1$ and $0 \le d < n$, modulo
$\Phi_n(T)$ in $R[T; T^{-1}]$ over any commutative ring `R`,
$$\sum_{k=0}^{n-1} T^k \binom{2k}{k+d}_T (-T^{k+1}; T)_{n-1-k}
  \equiv \begin{cases}
    0 & \text{if } n \equiv d \pmod 2, \\
    T^{3((n-1)^2 - d^2)/4 - 1} & \text{if } n \equiv d + 1 \pmod 4, \\
    -T^{3((n-1)^2 - d^2)/4 - 1} & \text{if } n \equiv d - 1 \pmod 4.
  \end{cases}$$ -/
theorem corollary_1_1_first (R : Type*) [CommRing R] {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) :
    (Polynomial.cyclotomic n R).toLaurent ∣
      (∑ k ∈ Finset.range n,
          Polynomial.X ^ k * QAnalogue.polyQBinom R (2 * k) (k + d) *
            QAnalogue.qPochhammer (-(Polynomial.X ^ (k + 1)))
              Polynomial.X (n - 1 - k)).toLaurent -
        if n % 2 = d % 2 then (0 : R[T;T⁻¹])
        else if n % 4 = (d + 1) % 4 then
          LaurentPolynomial.T ((3 * ((n - 1) ^ 2 - d ^ 2) / 4 : ℕ) - 1 : ℤ)
        else
          -LaurentPolynomial.T ((3 * ((n - 1) ^ 2 - d ^ 2) / 4 : ℕ) - 1 : ℤ) := by
  have hdvd := map_dvd (mapLaurentInt R) (corollary_1_1_first_int hn hd)
  rw [map_sub, mapLaurentInt_toLaurent, Polynomial.map_cyclotomic, mapLaurentInt_toLaurent,
    map_lhsCorFirstPoly] at hdvd
  have hrhs : mapLaurentInt R (rhsCorFirstLaurent ℤ n d) = rhsCorFirstLaurent R n d := by
    unfold rhsCorFirstLaurent
    split_ifs
    · exact map_zero _
    · exact mapLaurentInt_T R _
    · rw [map_neg, mapLaurentInt_T]
  rw [hrhs] at hdvd
  exact hdvd

private noncomputable def lhsCorSecondPoly (R : Type*) [CommRing R] (n d : ℕ) : R[X] :=
  ∑ k ∈ Finset.range n,
    Polynomial.X ^ k * QAnalogue.polyQBinom R (2 * k) (k + d) *
      QAnalogue.qPochhammer (-(Polynomial.X ^ (k + 1))) Polynomial.X (n - 1 - k) ^ 2

private noncomputable def rhsCorSecondPoly (R : Type*) [CommRing R] (n d : ℕ) : R[X] :=
  ∑ k ∈ Finset.Icc (d + 1) n,
    (Polynomial.X : R[X]) ^ (n.choose 2 + k.choose 2 - d ^ 2)

private lemma map_lhsCorSecondPoly (R : Type*) [CommRing R] (n d : ℕ) :
    (lhsCorSecondPoly ℤ n d).map (Int.castRingHom R) = lhsCorSecondPoly R n d := by
  unfold lhsCorSecondPoly
  rw [← Polynomial.coe_mapRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow, QAnalogue.map_qPochhammer, map_neg, map_pow]
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_X, QAnalogue.map_polyQBinom]

private lemma map_rhsCorSecondPoly (R : Type*) [CommRing R] (n d : ℕ) :
    (rhsCorSecondPoly ℤ n d).map (Int.castRingHom R) = rhsCorSecondPoly R n d := by
  unfold rhsCorSecondPoly
  rw [← Polynomial.coe_mapRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_pow]
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_X]

private lemma corollary_1_1_second_int {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) :
    Polynomial.cyclotomic n ℤ ∣ lhsCorSecondPoly ℤ n d - rhsCorSecondPoly ℤ n d := by
  rcases eq_or_lt_of_le hn with rfl | hn1
  · obtain rfl : d = 0 := by omega
    have hlhs : lhsCorSecondPoly ℤ 1 0 = 1 := by
      unfold lhsCorSecondPoly; simp
    have hrhs : rhsCorSecondPoly ℤ 1 0 = 1 := by
      unfold rhsCorSecondPoly; simp
    rw [hlhs, hrhs, sub_self]
    exact dvd_zero _
  · refine cyclotomic_dvd_of_ratFuncModEq ?_
    rw [map_lhsCorSecondPoly, map_rhsCorSecondPoly]
    have hlhs_rf : algebraMap ℚ[X] (RatFunc ℚ) (lhsCorSecondPoly ℚ n d) =
        ∑ k ∈ Finset.range n,
          (RatFunc.X : RatFunc ℚ) ^ k * QAnalogue.qBinom RatFunc.X (2 * k) (k + d) *
            QAnalogue.qPochhammer (-(RatFunc.X ^ (k + 1))) RatFunc.X (n - 1 - k) ^ 2 := by
      unfold lhsCorSecondPoly
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_mul, map_pow, map_pow, QAnalogue.polyQBinom_def, QAnalogue.map_qBinom,
        QAnalogue.map_qPochhammer, map_neg, map_pow, RatFunc.algebraMap_X]
    have hrhs_rf : algebraMap ℚ[X] (RatFunc ℚ) (rhsCorSecondPoly ℚ n d) =
        ∑ k ∈ Finset.Icc (d + 1) n,
          (RatFunc.X : RatFunc ℚ) ^ (n.choose 2 + k.choose 2 - d ^ 2) := by
      unfold rhsCorSecondPoly
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_pow, RatFunc.algebraMap_X]
    rw [hlhs_rf, hrhs_rf, theorem_1_1_second hn hd]
    refine ratFuncModEq_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Finset.sum_Icc_succ_top (by omega : k + 1 ≤ n + 1)]
    have htop : (RatFunc.X : RatFunc ℚ) ^ ((n + 1 - 1).choose 2 + k.choose 2 - d ^ 2) *
          ((1 + RatFunc.X ^ (n + 1 - 1)) / (1 + RatFunc.X ^ n)) *
          QAnalogue.qBinom RatFunc.X (2 * n) (n + 1 - (n + 1)) =
        (RatFunc.X : RatFunc ℚ) ^ (n.choose 2 + k.choose 2 - d ^ 2) := by
      have hnen : 1 + (RatFunc.X : RatFunc ℚ) ^ n ≠ 0 := one_add_X_pow_ne_zero (by omega)
      rw [Nat.add_sub_cancel, Nat.sub_self, QAnalogue.qBinom_zero_right, mul_one,
        div_self hnen, mul_one]
    rw [htop]
    have hinit : RatFuncModEq n
        (∑ j ∈ Finset.Icc (k + 1) n,
          (RatFunc.X : RatFunc ℚ) ^ ((j - 1).choose 2 + k.choose 2 - d ^ 2) *
            ((1 + RatFunc.X ^ (j - 1)) / (1 + RatFunc.X ^ n)) *
            QAnalogue.qBinom RatFunc.X (2 * n) (n + 1 - j)) 0 := by
      refine ratFuncModEq_trans (ratFuncModEq_sum (g := fun _ ↦ 0) fun j hj ↦ ?_)
        (by rw [Finset.sum_const_zero]; exact ratFuncModEq_refl n 0)
      rw [Finset.mem_Icc] at hj
      have hrew : (RatFunc.X : RatFunc ℚ) ^ ((j - 1).choose 2 + k.choose 2 - d ^ 2) *
            ((1 + RatFunc.X ^ (j - 1)) / (1 + RatFunc.X ^ n)) =
          algebraMap ℚ[X] (RatFunc ℚ)
            (Polynomial.X ^ ((j - 1).choose 2 + k.choose 2 - d ^ 2) *
              (1 + Polynomial.X ^ (j - 1))) /
            (1 + (RatFunc.X : RatFunc ℚ) ^ n) := by
        simp only [map_mul, map_pow, map_add, map_one, RatFunc.algebraMap_X]
        ring
      rw [hrew]
      have hcop := isCoprime_denom_div_one_add_X_pow (by omega : 0 < n)
        (Polynomial.X ^ ((j - 1).choose 2 + k.choose 2 - d ^ 2) *
          (1 + Polynomial.X ^ (j - 1)))
      have hqb := ratFuncModEq_qBinom_two_mul_zero hn1
        (by omega : 1 ≤ n + 1 - j) (by omega : n + 1 - j < n)
      simpa only [mul_zero] using ratFuncModEq_mul_left hcop hqb
    simpa only [zero_add] using
      ratFuncModEq_add hinit
        (ratFuncModEq_refl n ((RatFunc.X : RatFunc ℚ) ^ (n.choose 2 + k.choose 2 - d ^ 2)))

/-- Second cyclotomic central $q$-binomial congruence: for $n \ge 1$ and $0 \le d < n$, modulo
$\Phi_n(X)$ in $R[X]$ over any commutative ring `R`,
$$\sum_{k=0}^{n-1} X^k \binom{2k}{k+d}_X (-X^{k+1}; X)_{n-1-k}^2
  \equiv \sum_{k=d+1}^{n} X^{\binom{n}{2} + \binom{k}{2} - d^2}.$$ -/
theorem corollary_1_1_second (R : Type*) [CommRing R] {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) :
    Polynomial.cyclotomic n R ∣
      (∑ k ∈ Finset.range n,
          Polynomial.X ^ k * QAnalogue.polyQBinom R (2 * k) (k + d) *
            QAnalogue.qPochhammer (-(Polynomial.X ^ (k + 1))) Polynomial.X (n - 1 - k) ^ 2) -
        ∑ k ∈ Finset.Icc (d + 1) n,
          (Polynomial.X : R[X]) ^ (n.choose 2 + k.choose 2 - d ^ 2) := by
  have hdvd := map_dvd (Polynomial.mapRingHom (Int.castRingHom R))
    (corollary_1_1_second_int hn hd)
  rw [Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_cyclotomic,
    map_lhsCorSecondPoly, map_rhsCorSecondPoly] at hdvd
  unfold lhsCorSecondPoly rhsCorSecondPoly at hdvd
  exact hdvd

end Corollary1_1

section Corollary1_2

private lemma eval_one_qPochhammer_neg_X_pow (r m : ℕ) :
    (QAnalogue.qPochhammer (-(Polynomial.X ^ r)) (Polynomial.X : ℤ[X]) m).eval 1 =
      (2 : ℤ) ^ m := by
  rw [← Polynomial.coe_evalRingHom, QAnalogue.map_qPochhammer]
  simp only [Polynomial.coe_evalRingHom, map_neg, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, QAnalogue.qPochhammer_def, mul_one, sub_neg_eq_add]
  norm_num

private lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : (p : ℤ) ∣ (2 : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h2)
  have hdvd_nat : p ∣ 2 := Int.ofNat_dvd.mp hdvd
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd_nat
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨m, hm⟩ := hp_odd
  omega

private lemma sub_one_dvd_pow_sub_one (p a : ℕ) (hp : 1 ≤ p) : p - 1 ∣ p ^ a - 1 := by
  induction a with
  | zero => simp
  | succ k ih =>
    have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp
    have hsplit : p ^ (k + 1) - 1 = p * (p ^ k - 1) + (p - 1) := by
      rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
      have hple : p ≤ p * p ^ k := le_mul_of_one_le_right (by omega) hpos
      omega
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_right ih p) (dvd_refl _)

private lemma two_pow_prime_pow_sub_one_eq_one {p a : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    (2 : ZMod p) ^ (p ^ a - 1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := sub_one_dvd_pow_sub_one p a hp.one_le
  rw [hq, pow_mul, ZMod.pow_card_sub_one_eq_one (two_ne_zero_zmod hp hp_odd), one_pow]

private lemma two_pow_sub_eq_inv {p a k : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hk : k < p ^ a) :
    (2 : ZMod p) ^ (p ^ a - 1 - k) = ((2 : ZMod p) ^ k)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have h2k_ne : (2 : ZMod p) ^ k ≠ 0 := pow_ne_zero k (two_ne_zero_zmod hp hp_odd)
  refine mul_left_cancel₀ h2k_ne ?_
  rw [← pow_add, show k + (p ^ a - 1 - k) = p ^ a - 1 by omega,
    two_pow_prime_pow_sub_one_eq_one hp hp_odd, mul_inv_cancel₀ h2k_ne]

private lemma four_pow_sub_eq_inv {p a k : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hk : k < p ^ a) :
    (4 : ZMod p) ^ (p ^ a - 1 - k) = ((4 : ZMod p) ^ k)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have h4 : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
  rw [h4, ← pow_mul, mul_comm 2, pow_mul, two_pow_sub_eq_inv hp hp_odd hk, inv_pow, ← pow_mul,
    mul_comm k, pow_mul]

/-- First modulo-$p$ central binomial congruence: for any odd prime $p$, integer $a \ge 1$, and
$0 \le d < p^a$, in $\mathbb{Z} / p \mathbb{Z}$,
$$\sum_{k=0}^{p^a - 1} \binom{2k}{k+d} \frac{1}{2^k}
  = \begin{cases}
    0 & \text{if } p^a \equiv d \pmod 2, \\
    1 & \text{if } p^a \equiv d + 1 \pmod 4, \\
    -1 & \text{if } p^a \equiv d - 1 \pmod 4.
  \end{cases}$$ -/
theorem corollary_1_2_first {p a d : ℕ} (hp : p.Prime) (hp_odd : Odd p) (ha : 1 ≤ a)
    (hd : d < p ^ a) :
    ∑ k ∈ Finset.range (p ^ a),
        (((2 * k).choose (k + d) : ℕ) : ZMod p) * ((2 : ZMod p) ^ k)⁻¹ =
      if p ^ a % 2 = d % 2 then (0 : ZMod p)
      else if p ^ a % 4 = (d + 1) % 4 then (1 : ZMod p)
      else (-1 : ZMod p) := by
  have hdvd_L := corollary_1_1_first ℤ (Nat.one_le_pow a p hp.pos) hd
  have hdvd_Z := dvd_evalOneLaurent_sub_of_cyclotomic_dvd hp ha hdvd_L
  have hmod0 : ((evalOneLaurent (lhsCorFirstPoly ℤ (p ^ a) d).toLaurent -
      evalOneLaurent (rhsCorFirstLaurent ℤ (p ^ a) d) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_Z
  have heq : (evalOneLaurent (lhsCorFirstPoly ℤ (p ^ a) d).toLaurent : ZMod p) =
      (evalOneLaurent (rhsCorFirstLaurent ℤ (p ^ a) d) : ZMod p) := by
    rw [Int.cast_sub] at hmod0
    exact sub_eq_zero.mp hmod0
  have hlhs : (evalOneLaurent (lhsCorFirstPoly ℤ (p ^ a) d).toLaurent : ZMod p) =
      ∑ k ∈ Finset.range (p ^ a),
        (((2 * k).choose (k + d) : ℕ) : ZMod p) * ((2 : ZMod p) ^ k)⁻¹ := by
    rw [evalOneLaurent_toLaurent]
    unfold lhsCorFirstPoly
    rw [← Polynomial.coe_evalRingHom, map_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp only [Polynomial.coe_evalRingHom]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, one_mul, QAnalogue.polyQBinom_eval_one, eval_one_qPochhammer_neg_X_pow]
    push_cast
    rw [two_pow_sub_eq_inv hp hp_odd hk]
  have hrhs : (evalOneLaurent (rhsCorFirstLaurent ℤ (p ^ a) d) : ZMod p) =
      if p ^ a % 2 = d % 2 then (0 : ZMod p)
      else if p ^ a % 4 = (d + 1) % 4 then (1 : ZMod p)
      else (-1 : ZMod p) := by
    unfold rhsCorFirstLaurent
    split_ifs
    · simp
    · simp
    · simp
  rw [← hlhs, ← hrhs]
  exact heq

/-- Second modulo-$p$ central binomial congruence: for any odd prime $p$, integer $a \ge 1$, and
$0 \le d < p^a$, in $\mathbb{Z} / p \mathbb{Z}$,
$$\sum_{k=0}^{p^a - 1} \binom{2k}{k+d} \frac{1}{4^k} = -d.$$ -/
theorem corollary_1_2_second {p a d : ℕ} (hp : p.Prime) (hp_odd : Odd p) (ha : 1 ≤ a)
    (hd : d < p ^ a) :
    ∑ k ∈ Finset.range (p ^ a),
        (((2 * k).choose (k + d) : ℕ) : ZMod p) * ((4 : ZMod p) ^ k)⁻¹ =
      -(d : ZMod p) := by
  have hdvd_poly := corollary_1_1_second ℤ (Nat.one_le_pow a p hp.pos) hd
  have hdvd_L : (Polynomial.cyclotomic (p ^ a) ℤ).toLaurent ∣
      (lhsCorSecondPoly ℤ (p ^ a) d).toLaurent - (rhsCorSecondPoly ℤ (p ^ a) d).toLaurent := by
    rw [← map_sub]
    exact map_dvd Polynomial.toLaurent hdvd_poly
  have hdvd_Z := dvd_evalOneLaurent_sub_of_cyclotomic_dvd hp ha hdvd_L
  have hmod0 : ((evalOneLaurent (lhsCorSecondPoly ℤ (p ^ a) d).toLaurent -
      evalOneLaurent (rhsCorSecondPoly ℤ (p ^ a) d).toLaurent : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_Z
  have heq : (evalOneLaurent (lhsCorSecondPoly ℤ (p ^ a) d).toLaurent : ZMod p) =
      (evalOneLaurent (rhsCorSecondPoly ℤ (p ^ a) d).toLaurent : ZMod p) := by
    rw [Int.cast_sub] at hmod0
    exact sub_eq_zero.mp hmod0
  have hlhs : (evalOneLaurent (lhsCorSecondPoly ℤ (p ^ a) d).toLaurent : ZMod p) =
      ∑ k ∈ Finset.range (p ^ a),
        (((2 * k).choose (k + d) : ℕ) : ZMod p) * ((4 : ZMod p) ^ k)⁻¹ := by
    rw [evalOneLaurent_toLaurent]
    unfold lhsCorSecondPoly
    rw [← Polynomial.coe_evalRingHom, map_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp only [Polynomial.coe_evalRingHom]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, one_mul, QAnalogue.polyQBinom_eval_one,
      eval_one_qPochhammer_neg_X_pow, ← pow_mul, mul_comm _ 2, pow_mul]
    norm_num only
    push_cast
    rw [four_pow_sub_eq_inv hp hp_odd hk]
  have hrhs : (evalOneLaurent (rhsCorSecondPoly ℤ (p ^ a) d).toLaurent : ZMod p) =
      -(d : ZMod p) := by
    rw [evalOneLaurent_toLaurent]
    unfold rhsCorSecondPoly
    rw [← Polynomial.coe_evalRingHom, map_sum]
    have hones : (∑ k ∈ Finset.Icc (d + 1) (p ^ a),
        (Polynomial.evalRingHom 1)
          ((Polynomial.X : ℤ[X]) ^ ((p ^ a).choose 2 + k.choose 2 - d ^ 2))) =
        ((p ^ a - d : ℕ) : ℤ) := by
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
        Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      congr 1
      omega
    rw [hones, Int.cast_natCast, Nat.cast_sub hd.le, Nat.cast_pow, ZMod.natCast_self,
      zero_pow (by omega : a ≠ 0), zero_sub]
  rw [← hlhs, ← hrhs]
  exact heq

end Corollary1_2

end Papers.arxiv_2110_10361
