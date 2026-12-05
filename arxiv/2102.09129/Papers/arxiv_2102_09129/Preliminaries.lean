module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Minimally Intersective
   Polynomials with Arbitrarily Many Quadratic Factors", arXiv:2102.09129,
   https://arxiv.org/abs/2102.09129. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.IntersectivePolynomial
public import PaperLib.NumberTheory.Divisor.SquarefreeCore
public import PaperLib.NumberTheory.Sieve.SquarefreeProgression
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Preliminaries for Minimally Intersective Products of Quadratic Factors

This module formalizes Section 2 (together with the Hensel square-lifting facts noted in
Section 1) of Bhawesh Mishra, *"Minimally Intersective Polynomials with Arbitrarily Many
Quadratic Factors"* (`arXiv:2102.09129`).

## Main declarations

* `exists_dvd_sq_sub_two_pow_of_modEq_eight`,
  `exists_dvd_sq_sub_prime_pow_of_legendreSym_eq_one`,
  `exists_dvd_sq_sub_prime_pow_iff_legendreSym_eq_one`: Hensel lifting of quadratic residues modulo
  $2^k$ (when $a \equiv 1 \pmod 8$) and modulo odd prime powers $p^k$ (when $(a/p) = 1$).
* `prod_isSquare_iff_forall_eq_sqfreeCore`, `prod_Icc_isSquare_iff_forall_eq_sqfreeCore`:
  square-free core criterion for a product of square-free natural numbers to be a square.
* `not_dvd_sq_sub_sq_of_legendreSym_ne_one`: non-solvability of $x^2 \equiv a \pmod{p^2}$ for
  square-free $a$ with $(a/p) \neq 1$.
* `prime_pow_add_dvd_mul_imp`, `not_dvd_prod_sq_sub_pow`: prime-power divisibility splitting and
  prime-power obstruction $p^{km} \nmid \prod_{i=1}^m (x^2 - a_i)$ when $p^k \nmid x^2 - a_i$ for
  every $i$.
* `not_isSquare_subprod_of_gt_sqfreeCore`: non-squareness of nonempty subproducts under strict
  square-free core growth.
* `QuadraticProductIntersectiveCond`, `not_isIntersective_prod_X_sq_sub_of_no_odd_square`,
  `isIntersective_prod_X_sq_sub_iff`: bidirectional characterization of intersectivity for
  products $\prod_{i \in s} (X^2 - a_i)$ of quadratic factors over square-free integers
  $a_i \neq 1$.
* `squarefree_modEq_hasPosAsymptoticDensity`,
  `proposition_two_literal_formula_counterexample`: Prachar's theorem on the positive asymptotic
  density of square-free integers in arithmetic progressions and an explicit witness showing the
  omission of the modulus factor $1/a$ in the paper's literal formula.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2102_09129

open PaperLib

/-! ### Section 1: Hensel Square Lifting Modulo Prime Powers -/

/-- If $a \equiv 1 \pmod{8}$, then $x^2 \equiv a \pmod{2^k}$ is solvable in $\mathbb{Z}$ for
every $k \ge 1$. -/
theorem exists_dvd_sq_sub_two_pow_of_modEq_eight {a : ℤ} (ha : (8 : ℤ) ∣ a - 1) {k : ℕ}
    (hk : 1 ≤ k) : ∃ x : ℤ, ((2 ^ k : ℕ) : ℤ) ∣ x ^ 2 - a := by
  have hge3 : ∀ m : ℕ, 3 ≤ m → ∃ x : ℤ, ((2 ^ m : ℕ) : ℤ) ∣ x ^ 2 - a := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      refine ⟨1, ?_⟩
      rcases ha with ⟨c, hc⟩
      exact ⟨-c, by norm_num; linarith⟩
    | succ m hm ih =>
      obtain ⟨x, c, hc⟩ := ih
      have h8_dvd_pow : (8 : ℤ) ∣ ((2 ^ m : ℕ) : ℤ) := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        push_cast
        rw [pow_add]
        exact ⟨(2 : ℤ) ^ d, by norm_num⟩
      have hx_odd : ¬ (2 : ℤ) ∣ x := by
        rintro ⟨y, rfl⟩
        have h4a : (4 : ℤ) ∣ a := by
          have h1 : (4 : ℤ) ∣ (2 * y) ^ 2 - a :=
            dvd_trans (by norm_num : (4 : ℤ) ∣ 8) (h8_dvd_pow.trans ⟨c, hc⟩)
          have h2 : (4 : ℤ) ∣ (2 * y) ^ 2 := ⟨y ^ 2, by ring⟩
          simpa using dvd_sub h2 h1
        have h4_1 : (4 : ℤ) ∣ 1 := by
          have h1 : (4 : ℤ) ∣ a - 1 := dvd_trans (by norm_num : (4 : ℤ) ∣ 8) ha
          simpa using dvd_sub h4a h1
        omega
      by_cases hc2 : (2 : ℤ) ∣ c
      · rcases hc2 with ⟨d, rfl⟩
        refine ⟨x, ⟨d, ?_⟩⟩
        rw [hc]
        push_cast
        rw [pow_succ]
        ring
      · refine ⟨x + ((2 ^ (m - 1) : ℕ) : ℤ), ?_⟩
        have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
        have h2m : 2 * (m - 1) = (m + 1) + (m - 3) := by omega
        have hsum_even : (2 : ℤ) ∣ c + x := by omega
        rcases hsum_even with ⟨d, hd⟩
        refine ⟨d + ((2 ^ (m - 3) : ℕ) : ℤ), ?_⟩
        have hpow_m : ((2 ^ m : ℕ) : ℤ) = 2 * ((2 ^ (m - 1) : ℕ) : ℤ) := by
          conv_lhs => rw [← hm1, pow_succ]
          push_cast
          ring
        have hpow_sq : ((2 ^ (m - 1) : ℕ) : ℤ) ^ 2 =
            ((2 ^ (m + 1) : ℕ) : ℤ) * ((2 ^ (m - 3) : ℕ) : ℤ) := by
          rw [← Nat.cast_pow, ← pow_mul, mul_comm (m - 1) 2, h2m, pow_add, Nat.cast_mul]
        calc (x + ((2 ^ (m - 1) : ℕ) : ℤ)) ^ 2 - a
          _ = (x ^ 2 - a) + 2 * ((2 ^ (m - 1) : ℕ) : ℤ) * x +
              ((2 ^ (m - 1) : ℕ) : ℤ) ^ 2 := by ring
          _ = ((2 ^ m : ℕ) : ℤ) * (c + x) + ((2 ^ (m - 1) : ℕ) : ℤ) ^ 2 := by
              rw [hc, ← hpow_m]; ring
          _ = ((2 ^ m : ℕ) : ℤ) * (2 * d) +
              ((2 ^ (m + 1) : ℕ) : ℤ) * ((2 ^ (m - 3) : ℕ) : ℤ) := by
              rw [hd, hpow_sq]
          _ = ((2 ^ (m + 1) : ℕ) : ℤ) * (d + ((2 ^ (m - 3) : ℕ) : ℤ)) := by
              rw [pow_succ, Nat.cast_mul]; ring
  rcases le_or_gt 3 k with hk3 | hk_lt3
  · exact hge3 k hk3
  · obtain ⟨x, c, hc⟩ := hge3 3 le_rfl
    have hk_le3 : k ≤ 3 := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk_le3
    rw [hd, pow_add, Nat.cast_mul] at hc
    exact ⟨x, ⟨((2 ^ d : ℕ) : ℤ) * c, by linarith⟩⟩

/-- Hensel square lifting for odd primes: if $p \neq 2$ is prime and $(a / p) = 1$, then
$x^2 \equiv a \pmod{p^k}$ is solvable in $\mathbb{Z}$ for every $k \ge 1$. -/
theorem exists_dvd_sq_sub_prime_pow_of_legendreSym_eq_one {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) {a : ℤ} (hleg : legendreSym p a = 1) :
    ∃ x : ℤ, ((p ^ k : ℕ) : ℤ) ∣ x ^ 2 - a := by
  have hp : p.Prime := Fact.out
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [(legendreSym.eq_zero_iff p a).mpr h0] at hleg
    norm_num at hleg
  obtain ⟨u, hu⟩ := (legendreSym.eq_one_iff p ha0).mp hleg
  obtain ⟨x₀, rfl⟩ := ZMod.intCast_surjective u
  have hx₀_dvd : (p : ℤ) ∣ x₀ ^ 2 - a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← sq] at hu
    exact sub_eq_zero.mpr hu.symm
  induction k, hk using Nat.le_induction with
  | base => exact ⟨x₀, by simpa using hx₀_dvd⟩
  | succ m hm ih =>
    obtain ⟨x, c, hc⟩ := ih
    have hpx : ¬ (p : ℤ) ∣ x := by
      intro hpx
      have hpm_dvd : (p : ℤ) ∣ ((p ^ m : ℕ) : ℤ) :=
        Int.ofNat_dvd.mpr (dvd_pow_self p (by omega))
      have hpa : (p : ℤ) ∣ a := by
        simpa using dvd_sub (dvd_pow hpx two_ne_zero) (hpm_dvd.trans ⟨c, hc⟩)
      exact ha0 ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr hpa)
    have hcop_nat : Nat.Coprime (2 * x.natAbs) p := by
      refine Nat.Coprime.mul_left ?_ ?_
      · exact (Nat.coprime_two_right.mpr (hp.odd_of_ne_two hp2)).symm
      · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        exact fun h ↦ hpx (Int.natCast_dvd.mpr h)
    have hcop_int : IsCoprime (2 * x) (p : ℤ) := by
      have hc' : IsCoprime ((2 * x.natAbs : ℕ) : ℤ) (p : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr hcop_nat
      rcases Int.natAbs_eq x with hx_eq | hx_eq
      · rw [hx_eq]
        simpa [Nat.cast_mul] using hc'
      · rw [hx_eq]
        have hneg : IsCoprime (-((2 * x.natAbs : ℕ) : ℤ)) (p : ℤ) := hc'.neg_left
        convert hneg using 1
        push_cast
        ring
    obtain ⟨r, s, hrs⟩ := hcop_int
    set t : ℤ := -c * r
    refine ⟨x + t * ((p ^ m : ℕ) : ℤ), ⟨c * s + t ^ 2 * ((p ^ (m - 1) : ℕ) : ℤ), ?_⟩⟩
    have h2m : 2 * m = (m + 1) + (m - 1) := by omega
    have hpow_sq : ((p ^ m : ℕ) : ℤ) ^ 2 =
        ((p ^ (m + 1) : ℕ) : ℤ) * ((p ^ (m - 1) : ℕ) : ℤ) := by
      rw [← Nat.cast_pow, ← pow_mul, mul_comm m 2, h2m, pow_add, Nat.cast_mul]
    calc (x + t * ((p ^ m : ℕ) : ℤ)) ^ 2 - a
      _ = (x ^ 2 - a) + 2 * x * t * ((p ^ m : ℕ) : ℤ) +
          t ^ 2 * ((p ^ m : ℕ) : ℤ) ^ 2 := by ring
      _ = ((p ^ m : ℕ) : ℤ) * (c * (r * (2 * x) + s * (p : ℤ))) +
          2 * x * (-c * r) * ((p ^ m : ℕ) : ℤ) +
          t ^ 2 * ((p ^ (m + 1) : ℕ) : ℤ) * ((p ^ (m - 1) : ℕ) : ℤ) := by
          rw [hc, hrs, mul_one, hpow_sq]; ring
      _ = ((p ^ (m + 1) : ℕ) : ℤ) * (c * s + t ^ 2 * ((p ^ (m - 1) : ℕ) : ℤ)) := by
          push_cast; rw [pow_succ]; ring

/-- Bidirectional Hensel square lifting for odd primes: for an odd prime $p$, $k \ge 1$, and
$a \in \mathbb{Z}$ with $p \nmid a$, the congruence $x^2 \equiv a \pmod{p^k}$ is solvable in
$\mathbb{Z}$ if and only if $(a / p) = 1$. -/
theorem exists_dvd_sq_sub_prime_pow_iff_legendreSym_eq_one {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) {a : ℤ} (hpa : ¬ (p : ℤ) ∣ a) :
    (∃ x : ℤ, ((p ^ k : ℕ) : ℤ) ∣ x ^ 2 - a) ↔ legendreSym p a = 1 := by
  constructor
  · rintro ⟨x, hx⟩
    have hp_dvd_pk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr (dvd_pow_self p (by omega))
    have hp_dvd : (p : ℤ) ∣ x ^ 2 - a := hp_dvd_pk.trans hx
    have ha0 : (a : ZMod p) ≠ 0 := by
      rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmod : ((x : ZMod p)) ^ 2 = (a : ZMod p) := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 - a) p).mpr hp_dvd
      push_cast at hz
      exact sub_eq_zero.mp hz
    exact (legendreSym.eq_one_iff p ha0).mpr ⟨(x : ZMod p), by simpa [sq] using hmod.symm⟩
  · exact exists_dvd_sq_sub_prime_pow_of_legendreSym_eq_one hp2 hk

/-! ### Section 2: Lemmas 1–4 -/

/-- **Lemma 1** (general finite-set form): a product $\prod_{i \in s} a_i$ of square-free natural
numbers is a square if and only if each $a_j$ equals the square-free core of
$\prod_{i \in s \setminus \{j\}} a_i$. -/
theorem prod_isSquare_iff_forall_eq_sqfreeCore {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℕ) (hsq : ∀ i ∈ s, Squarefree (a i)) :
    IsSquare (∏ i ∈ s, a i) ↔ ∀ j ∈ s, a j = Nat.sqfreeCore (∏ i ∈ s.erase j, a i) := by
  constructor
  · rintro ⟨r, hr⟩ j hj
    rw [← sq] at hr
    set P : ℕ := ∏ i ∈ s.erase j, a i
    have hmul : a j * P = r ^ 2 := by
      rw [Finset.mul_prod_erase s a hj, hr]
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦
      (hsq i (Finset.mem_of_mem_erase hi)).ne_zero
    set b : ℕ := Nat.sqfreeRoot P
    set c : ℕ := Nat.sqfreeCore P
    have hb0 : b ≠ 0 := (Nat.sqfreeRoot_pos (Nat.pos_of_ne_zero hP0)).ne'
    have hbc : b ^ 2 * c = P := Nat.sqfreeRoot_sq_mul_sqfreeCore P
    have hc_sq : Squarefree c := Nat.squarefree_sqfreeCore P
    have hb_dvd_r : b ∣ r := by
      rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← hmul, ← hbc]
      exact ⟨a j * c, by ring⟩
    rcases hb_dvd_r with ⟨d, rfl⟩
    have hd_sq : d ^ 2 = a j * c := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero hb0) 2)
      calc b ^ 2 * d ^ 2 = (b * d) ^ 2 := by ring
        _ = a j * (b ^ 2 * c) := by rw [← hmul, hbc]
        _ = b ^ 2 * (a j * c) := by ring
    apply Nat.eq_of_factorization_eq (hsq j hj).ne_zero hc_sq.ne_zero
    intro p
    have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hd_sq
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Nat.factorization_mul (hsq j hj).ne_zero hc_sq.ne_zero, Finsupp.coe_add, Pi.add_apply]
      at hfac
    have h1 := (hsq j hj).natFactorization_le_one p
    have h2 := hc_sq.natFactorization_le_one p
    omega
  · intro hall
    rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact ⟨1, by simp⟩
    · set P : ℕ := ∏ i ∈ s.erase j, a i
      refine ⟨Nat.sqfreeRoot P * Nat.sqfreeCore P, ?_⟩
      calc ∏ i ∈ s, a i
        _ = a j * P := (Finset.mul_prod_erase s a hj).symm
        _ = Nat.sqfreeCore P * ((Nat.sqfreeRoot P) ^ 2 * Nat.sqfreeCore P) := by
            rw [hall j hj, Nat.sqfreeRoot_sq_mul_sqfreeCore]
        _ = (Nat.sqfreeRoot P * Nat.sqfreeCore P) * (Nat.sqfreeRoot P * Nat.sqfreeCore P) := by
            ring

/-- **Lemma 1** (`Finset.Icc 1 n` specialization): for square-free natural numbers
$a_1, \dots, a_n$, $\prod_{i=1}^n a_i$ is a square if and only if
$a_j = \mathrm{sqfreeCore}(\prod_{i \neq j} a_i)$ for every $1 \le j \le n$. -/
theorem prod_Icc_isSquare_iff_forall_eq_sqfreeCore {n : ℕ} (a : ℕ → ℕ)
    (hsq : ∀ i ∈ Finset.Icc 1 n, Squarefree (a i)) :
    IsSquare (∏ i ∈ Finset.Icc 1 n, a i) ↔
      ∀ j ∈ Finset.Icc 1 n, a j = Nat.sqfreeCore (∏ i ∈ (Finset.Icc 1 n).erase j, a i) :=
  prod_isSquare_iff_forall_eq_sqfreeCore (Finset.Icc 1 n) a hsq

/-- **Lemma 2**: if $p$ is a prime, $a \in \mathbb{Z}$ is square-free, and $(a / p) \neq 1$,
then $p^2 \nmid x^2 - a$ for every $x \in \mathbb{Z}$. -/
theorem not_dvd_sq_sub_sq_of_legendreSym_ne_one {p : ℕ} [Fact p.Prime]
    {a : ℤ} (ha : Squarefree a) (hleg : legendreSym p a ≠ 1) (x : ℤ) :
    ¬ (((p ^ 2 : ℕ) : ℤ) ∣ x ^ 2 - a) := by
  intro hdvd
  have hp : p.Prime := Fact.out
  have hp_dvd : (p : ℤ) ∣ x ^ 2 - a :=
    (Int.ofNat_dvd.mpr (dvd_pow_self p two_ne_zero)).trans hdvd
  by_cases hpa : (p : ℤ) ∣ a
  · have hpx2 : (p : ℤ) ∣ x ^ 2 := by
      simpa using dvd_add hp_dvd hpa
    have hpx : (p : ℤ) ∣ x :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hpx2
    have hp2x2 : ((p ^ 2 : ℕ) : ℤ) ∣ x ^ 2 := by
      push_cast
      exact pow_dvd_pow_of_dvd hpx 2
    have hp2a : (p : ℤ) * (p : ℤ) ∣ a := by
      have hsub := dvd_sub hp2x2 hdvd
      push_cast at hsub
      simpa [sq] using hsub
    have hunit : IsUnit (p : ℤ) := ha (p : ℤ) hp2a
    rcases Int.isUnit_iff.mp hunit with h1 | h1 <;> have := hp.two_le <;> omega
  · have ha0 : (a : ZMod p) ≠ 0 := by
      rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmod : ((x : ZMod p)) ^ 2 = (a : ZMod p) := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 - a) p).mpr hp_dvd
      push_cast at hz
      exact sub_eq_zero.mp hz
    exact hleg
      ((legendreSym.eq_one_iff p ha0).mpr ⟨(x : ZMod p), by simpa [sq] using hmod.symm⟩)

/-- Prime-power divisibility splitting: if a prime power $p^{a+b}$ divides a product $u v$ in
$\mathbb{Z}$, then either $p^a \mid u$ or $p^b \mid v$. -/
theorem prime_pow_add_dvd_mul_imp {p a b : ℕ} {u v : ℤ} (hp : p.Prime)
    (hdvd : ((p ^ (a + b) : ℕ) : ℤ) ∣ u * v) :
    ((p ^ a : ℕ) : ℤ) ∣ u ∨ ((p ^ b : ℕ) : ℤ) ∣ v := by
  by_cases hu : u = 0
  · subst hu; exact Or.inl (dvd_zero _)
  by_cases hv : v = 0
  · subst hv; exact Or.inr (dvd_zero _)
  have hu0 : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu
  have hv0 : v.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hv
  have hdvd_nat : p ^ (a + b) ∣ u.natAbs * v.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp hdvd
  have hfac :=
    (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) (mul_ne_zero hu0 hv0)).mpr hdvd_nat p
  simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    hp.factorization_self, mul_one, Nat.factorization_mul hu0 hv0,
    Finsupp.coe_add, Pi.add_apply] at hfac
  have hcases : a ≤ u.natAbs.factorization p ∨ b ≤ v.natAbs.factorization p := by omega
  rcases hcases with ha_le | hb_le
  · left
    exact Int.ofNat_dvd_left.mpr
      ((Nat.factorization_le_iff_dvd (pow_ne_zero a hp.ne_zero) hu0).mp fun q ↦ by
        by_cases hqp : q = p
        · subst hqp; simpa [Nat.factorization_pow, hp.factorization_self] using ha_le
        · simp [Nat.factorization_pow, hp.factorization, Ne.symm hqp])
  · right
    exact Int.ofNat_dvd_left.mpr
      ((Nat.factorization_le_iff_dvd (pow_ne_zero b hp.ne_zero) hv0).mp fun q ↦ by
        by_cases hqp : q = p
        · subst hqp; simpa [Nat.factorization_pow, hp.factorization_self] using hb_le
        · simp [Nat.factorization_pow, hp.factorization, Ne.symm hqp])

/-- **Lemma 3**: if $s$ is a nonempty finite index set and $p^k \nmid x^2 - a_i$ for every
$i \in s$, then $p^{k |s|} \nmid \prod_{i \in s} (x^2 - a_i)$ for every $x \in \mathbb{Z}$. -/
theorem not_dvd_prod_sq_sub_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {p k : ℕ}
    (hp : p.Prime) (a : ι → ℤ)
    (hnot : ∀ i ∈ s, ∀ x : ℤ, ¬ (((p ^ k : ℕ) : ℤ) ∣ x ^ 2 - a i)) (x : ℤ) :
    ¬ (((p ^ (k * s.card) : ℕ) : ℤ) ∣ ∏ i ∈ s, (x ^ 2 - a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert i s' hi ih =>
    rcases s'.eq_empty_or_nonempty with rfl | hs'
    · simpa using hnot i (Finset.mem_singleton_self i) x
    · rw [Finset.card_insert_of_notMem hi, Nat.mul_succ, Nat.add_comm,
        Finset.prod_insert hi]
      intro hdvd
      rcases prime_pow_add_dvd_mul_imp hp hdvd with h1 | h2
      · exact hnot i (Finset.mem_insert_self i s') x h1
      · exact ih hs' (fun j hj y ↦ hnot j (Finset.mem_insert_of_mem hj) y) h2

/-- **Lemma 4**: if $a_1, \dots, a_k$ are square-free natural numbers such that
$a_m > \mathrm{sqfreeCore}(\prod_{j \in T \setminus \{m\}} a_j)$ for every $1 \le m \le k$ and
$T \subseteq \{1, \dots, m\}$, then $\prod_{j \in S} a_j$ is not a square for any nonempty
$S \subseteq \{1, \dots, k\}$. -/
theorem not_isSquare_subprod_of_gt_sqfreeCore {k : ℕ} (a : ℕ → ℕ)
    (hsq : ∀ i ∈ Finset.Icc 1 k, Squarefree (a i))
    (hgt : ∀ m ∈ Finset.Icc 1 k, ∀ T ⊆ Finset.Icc 1 m,
      Nat.sqfreeCore (∏ j ∈ T.erase m, a j) < a m)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 k) (hSne : S.Nonempty) :
    ¬ IsSquare (∏ j ∈ S, a j) := by
  intro hsq_prod
  have hall :=
    (prod_isSquare_iff_forall_eq_sqfreeCore S a (fun i hi ↦ hsq i (hS hi))).mp hsq_prod
  set m : ℕ := S.max' hSne
  have hmS : m ∈ S := Finset.max'_mem S hSne
  have hmIcc : m ∈ Finset.Icc 1 k := hS hmS
  have hS_sub : S ⊆ Finset.Icc 1 m := fun j hj ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hj)).1, Finset.le_max' S j hj⟩
  have hlt := hgt m hmIcc S hS_sub
  have heq := hall m hmS
  omega

/-! ### Section 3: Proposition 1 (Bidirectional Intersectivity Criterion) -/

/-- Necessary and sufficient arithmetic condition (**Proposition 1**) for a product
$\prod_{i \in s} (X^2 - a_i)$ of quadratic polynomials over square-free integers $a_i \neq 1$ to
be intersective:
1. There exists $T \subseteq s$ of odd cardinality such that $\prod_{j \in T} a_j$ is a square and
   for every $j \in T$ and every odd prime $p \mid a_j$, some $i \in s \setminus \{j\}$ has
   $(a_i / p) = 1$;
2. At least one $a_i$ has the form $8m + 1$ with $m \in \mathbb{Z} \setminus \{0\}$. -/
def QuadraticProductIntersectiveCond {ι : Type*} (s : Finset ι) (a : ι → ℤ) : Prop :=
  (∃ T ⊆ s, Odd T.card ∧ IsSquare (∏ j ∈ T, a j) ∧
    ∀ j ∈ T, ∀ p : ℕ, ∀ hp : p.Prime, p ≠ 2 → (p : ℤ) ∣ a j →
      ∃ i ∈ s, i ≠ j ∧ @legendreSym p ⟨hp⟩ (a i) = 1) ∧
  (∃ i ∈ s, ∃ m : ℤ, m ≠ 0 ∧ a i = 8 * m + 1)

/-- Definitional unfolding of `QuadraticProductIntersectiveCond`. -/
theorem quadraticProductIntersectiveCond_def {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    QuadraticProductIntersectiveCond s a =
      ((∃ T ⊆ s, Odd T.card ∧ IsSquare (∏ j ∈ T, a j) ∧
        ∀ j ∈ T, ∀ p : ℕ, ∀ hp : p.Prime, p ≠ 2 → (p : ℤ) ∣ a j →
          ∃ i ∈ s, i ≠ j ∧ @legendreSym p ⟨hp⟩ (a i) = 1) ∧
      (∃ i ∈ s, ∃ m : ℤ, m ≠ 0 ∧ a i = 8 * m + 1)) := rfl

/-- Characterization of `QuadraticProductIntersectiveCond`. -/
@[simp, grind =]
theorem quadraticProductIntersectiveCond_iff {ι : Type*} {s : Finset ι} {a : ι → ℤ} :
    QuadraticProductIntersectiveCond s a ↔
      (∃ T ⊆ s, Odd T.card ∧ IsSquare (∏ j ∈ T, a j) ∧
        ∀ j ∈ T, ∀ p : ℕ, ∀ hp : p.Prime, p ≠ 2 → (p : ℤ) ∣ a j →
          ∃ i ∈ s, i ≠ j ∧ @legendreSym p ⟨hp⟩ (a i) = 1) ∧
      (∃ i ∈ s, ∃ m : ℤ, m ≠ 0 ∧ a i = 8 * m + 1) := Iff.rfl

private lemma legendreSym_prod {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι) (f : ι → ℤ) :
    legendreSym p (∏ i ∈ s, f i) = ∏ i ∈ s, legendreSym p (f i) :=
  map_prod (legendreSym.hom p) f s

private def signZMod2 (x : ZMod 2) : ℤ :=
  if x = 0 then 1 else -1

private lemma signZMod2_zero : signZMod2 0 = 1 := rfl

private lemma signZMod2_one : signZMod2 1 = -1 := rfl

private lemma signZMod2_add (x y : ZMod 2) :
    signZMod2 (x + y) = signZMod2 x * signZMod2 y := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma signZMod2_mul (x : ZMod 2) (n : ℕ) :
    signZMod2 (x * (n : ZMod 2)) = (signZMod2 x) ^ n := by
  induction n with
  | zero => simp [signZMod2_zero]
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, signZMod2_add, ih, pow_succ]

private lemma signZMod2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    signZMod2 (∑ i ∈ s, f i) = ∏ i ∈ s, signZMod2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signZMod2_zero]
  | insert i s' hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, signZMod2_add, ih]

private lemma isSquare_int_iff_pos_and_isSquare_natAbs {z : ℤ} (hz : z ≠ 0) :
    IsSquare z ↔ 0 < z ∧ IsSquare z.natAbs := by
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨mul_self_pos.mpr (by rintro rfl; exact hz rfl), ⟨r.natAbs, ?_⟩⟩
    rw [Int.natAbs_mul]
  · rintro ⟨hpos, ⟨r, hr⟩⟩
    refine ⟨(r : ℤ), ?_⟩
    have hcast : ((z.natAbs : ℕ) : ℤ) = ((r * r : ℕ) : ℤ) := congrArg Nat.cast hr
    rw [Int.natAbs_of_nonneg hpos.le, Nat.cast_mul] at hcast
    exact hcast

private lemma finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) :
    (∑ x ∈ s, f x) b = ∑ x ∈ s, f x b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma isSquare_nat_iff_even_factorization {n : ℕ} (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p : ℕ, Even (n.factorization p) := by
  constructor
  · rintro ⟨r, rfl⟩ p
    have hr0 : r ≠ 0 := by rintro rfl; exact hn rfl
    rw [Nat.factorization_mul hr0 hr0, Finsupp.coe_add, Pi.add_apply, ← two_mul]
    exact even_two_mul _
  · intro hev
    let r : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
    refine ⟨r, ?_⟩
    have hr0 : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    apply Nat.eq_of_factorization_eq hn (mul_ne_zero hr0 hr0)
    intro p
    rw [Nat.factorization_mul hr0 hr0, Finsupp.coe_add, Pi.add_apply, ← two_mul]
    have hfac_r : r.factorization p = n.factorization p / 2 := by
      dsimp only [r]
      rw [Nat.factorization_prod fun q hq ↦
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero, finsupp_finset_sum_apply]
      have hterm : ∀ q ∈ n.primeFactors,
          (q ^ (n.factorization q / 2)).factorization p =
            if q = p then n.factorization p / 2 else 0 := fun q hq ↦ by
        rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          (Nat.prime_of_mem_primeFactors hq).factorization]
        simp only [Finsupp.single_apply]
        split_ifs with hqp
        · subst hqp; simp [mul_comm]
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · have h0 : n.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        simp [h0]
    rw [hfac_r]
    exact (Nat.two_mul_div_two_of_even (hev p)).symm

private lemma sign_prod_eq_one_iff_even_neg {ι : Type*} (s : Finset ι) (a : ι → ℤ)
    (hne0 : ∀ i ∈ s, a i ≠ 0) :
    0 < ∏ i ∈ s, a i ↔ Even (∑ i ∈ s, if a i < 0 then (1 : ℕ) else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s' hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hi0 : a i ≠ 0 := hne0 i (Finset.mem_insert_self i s')
    have hs0 : ∀ j ∈ s', a j ≠ 0 := fun j hj ↦ hne0 j (Finset.mem_insert_of_mem hj)
    have hprod0 : ∏ j ∈ s', a j ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    have hih := ih hs0
    by_cases hneg : a i < 0
    · simp only [hneg, ↓reduceIte]
      rw [add_comm, Nat.even_add_one, ← hih]
      constructor
      · intro hpos
        by_contra hle
        exact absurd hpos (not_lt_of_gt (mul_neg_of_neg_of_pos hneg hle))
      · intro hnotpos
        have hlt : ∏ j ∈ s', a j < 0 := lt_of_le_of_ne (not_lt.mp hnotpos) hprod0
        exact mul_pos_of_neg_of_neg hneg hlt
    · simp only [hneg, ↓reduceIte, zero_add]
      rw [← hih]
      have hpos_i : 0 < a i := lt_of_le_of_ne (not_lt.mp hneg) hi0.symm
      exact ⟨fun h ↦ pos_of_mul_pos_right h hpos_i.le, fun h ↦ mul_pos hpos_i h⟩

private lemma int_factorization_eq {z : ℤ} (hz0 : z ≠ 0) (P : Finset ℕ) (h2P : 2 ∉ P)
    (hP : ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ z → p ∈ P) :
    z = (if z < 0 then (-1 : ℤ) else 1) * (2 : ℤ) ^ (z.natAbs.factorization 2) *
      ∏ p ∈ P, (p : ℤ) ^ (z.natAbs.factorization p) := by
  have hnat0 : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz0
  have hpf_sub : z.natAbs.primeFactors ⊆ insert 2 P := by
    intro p hp
    rw [Finset.mem_insert]
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · refine Or.inr (hP p (Nat.prime_of_mem_primeFactors hp) hp2 ?_)
      exact Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hprod_nat : z.natAbs = 2 ^ (z.natAbs.factorization 2) *
      ∏ p ∈ P, p ^ (z.natAbs.factorization p) := by
    have hfac : ∏ p ∈ z.natAbs.primeFactors, p ^ z.natAbs.factorization p = z.natAbs :=
      Nat.prod_factorization_pow_eq_self hnat0
    have hzero : ∀ p ∈ insert 2 P, p ∉ z.natAbs.primeFactors →
        p ^ (z.natAbs.factorization p) = 1 := by
      intro p _ hp_not
      have h0 : z.natAbs.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [h0, pow_zero]
    conv_lhs => rw [← hfac]
    rw [Finset.prod_subset hpf_sub hzero, Finset.prod_insert h2P]
  have hcast : ((z.natAbs : ℕ) : ℤ) = (2 : ℤ) ^ (z.natAbs.factorization 2) *
      ∏ p ∈ P, (p : ℤ) ^ (z.natAbs.factorization p) := by
    exact_mod_cast hprod_nat
  by_cases hneg : z < 0
  · simp only [hneg, ↓reduceIte]
    calc z = -(z.natAbs : ℤ) := by omega
      _ = -((2 : ℤ) ^ (z.natAbs.factorization 2) *
            ∏ p ∈ P, (p : ℤ) ^ (z.natAbs.factorization p)) := by rw [hcast]
      _ = -1 * (2 : ℤ) ^ z.natAbs.factorization 2 *
            ∏ p ∈ P, (p : ℤ) ^ z.natAbs.factorization p := by ring
  · simp only [hneg, ↓reduceIte]
    calc z = (z.natAbs : ℤ) := by omega
      _ = (2 : ℤ) ^ (z.natAbs.factorization 2) *
            ∏ p ∈ P, (p : ℤ) ^ (z.natAbs.factorization p) := hcast
      _ = 1 * (2 : ℤ) ^ z.natAbs.factorization 2 *
            ∏ p ∈ P, (p : ℤ) ^ z.natAbs.factorization p := by ring

private lemma exists_coprime_modEq_finset (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (r8 : ℕ) (hr8 : Nat.Coprime r8 8) (u : ∀ p ∈ P, ℕ)
    (hu : ∀ p (hp : p ∈ P), Nat.Coprime (u p hp) p) :
    ∃ R M : ℕ, 8 ∣ M ∧ M ≠ 0 ∧ Nat.Coprime R M ∧ R ≡ r8 [MOD 8] ∧
      (∀ p ∈ P, p ∣ M) ∧ (∀ r : ℕ, r.Prime → r ∣ M → r = 2 ∨ r ∈ P) ∧
      ∀ p (hp : p ∈ P), R ≡ u p hp [MOD p] := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨r8, 8, dvd_rfl, by decide, hr8, Nat.ModEq.rfl,
      fun p hp ↦ by simp at hp, fun r hr hrd ↦ Or.inl ?_, fun p hp ↦ by simp at hp⟩
    have hrd' : r ∣ 2 ^ 3 := by simpa using hrd
    exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hrd')
  | insert q P' hq_not ih =>
    have hP' : ∀ p ∈ P', p.Prime ∧ p ≠ 2 := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    obtain ⟨R', M', h8M', hM'0, hcop', hR8', hdiv', hprimes', hRp'⟩ :=
      ih hP' (fun p hp ↦ u p (Finset.mem_insert_of_mem hp))
        (fun p hp ↦ hu p (Finset.mem_insert_of_mem hp))
    obtain ⟨hq_prime, hq2⟩ := hP q (Finset.mem_insert_self q P')
    have hcop_Mq : Nat.Coprime M' q := by
      rw [Nat.coprime_comm, hq_prime.coprime_iff_not_dvd]
      intro hqM'
      rcases hprimes' q hq_prime hqM' with h2 | hmem
      · exact hq2 h2
      · exact hq_not hmem
    let crt := Nat.chineseRemainder hcop_Mq R' (u q (Finset.mem_insert_self q P'))
    refine ⟨crt.1, M' * q, dvd_mul_of_dvd_left h8M' q, mul_ne_zero hM'0 hq_prime.ne_zero,
      ?_, ?_, ?_, ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.Coprime] at hcop' ⊢
        rw [crt.2.1.gcd_eq, hcop']
      · rw [Nat.Coprime, crt.2.2.gcd_eq]
        exact hu q (Finset.mem_insert_self q P')
    · exact (crt.2.1.of_dvd h8M').trans hR8'
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact dvd_mul_left p M'
      · exact dvd_mul_of_dvd_left (hdiv' p hp') q
    · intro r hr hrd
      rcases hr.dvd_mul.mp hrd with hrM' | hrq
      · rcases hprimes' r hr hrM' with h2 | hmem
        · exact Or.inl h2
        · exact Or.inr (Finset.mem_insert_of_mem hmem)
      · rw [(Nat.prime_dvd_prime_iff_eq hr hq_prime).mp hrq]
        exact Or.inr (Finset.mem_insert_self q P')
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact crt.2.2
      · exact (crt.2.1.of_dvd (hdiv' p hp')).trans (hRp' p hp')

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma exists_odd_prime_legendreSym_spec (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (c₂ c₃ : ZMod 2) (d : P → ZMod 2) :
    ∃ q : ℕ, ∃ hq : q.Prime, q ≠ 2 ∧ q ∉ P ∧
      @legendreSym q ⟨hq⟩ (-1) = signZMod2 c₂ ∧
      @legendreSym q ⟨hq⟩ 2 = signZMod2 c₃ ∧
      ∀ p : P, @legendreSym q ⟨hq⟩ (p.1 : ℤ) = signZMod2 (d p) := by
  let r8 : ℕ :=
    if c₂ = 0 then (if c₃ = 0 then 1 else 5) else (if c₃ = 0 then 7 else 3)
  have hr8_cop : Nat.Coprime r8 8 := by
    dsimp only [r8]
    rcases zmod2_cases c₂ with rfl | rfl <;> rcases zmod2_cases c₃ with rfl | rfl <;> decide
  have hr8_mod4 : r8 % 4 = if c₂ = 0 then 1 else 3 := by
    dsimp only [r8]
    rcases zmod2_cases c₂ with rfl | rfl <;> rcases zmod2_cases c₃ with rfl | rfl <;> decide
  have hr8_mod8 : r8 % 8 =
      if c₂ = 0 then (if c₃ = 0 then 1 else 5) else (if c₃ = 0 then 7 else 3) := by
    dsimp only [r8]
    rcases zmod2_cases c₂ with rfl | rfl <;> rcases zmod2_cases c₃ with rfl | rfl <;> decide
  have hu_ex : ∀ p (hp : p ∈ P), ∃ u : ℕ, Nat.Coprime u p ∧
      @legendreSym p ⟨(hP p hp).1⟩ (u : ℤ) =
        signZMod2 (d ⟨p, hp⟩) * (-1) ^ ((p / 2) * (r8 / 2)) := by
    intro p hp
    obtain ⟨hp_prime, _⟩ := hP p hp
    have : Fact p.Prime := ⟨hp_prime⟩
    have hrchar : ringChar (ZMod p) ≠ 2 := by
      rwa [ZMod.ringChar_zmod_n]
    obtain ⟨u_unit, hu_neg⟩ := quadraticChar_exists_neg_one' (F := ZMod p) hrchar
    let targetSign : ℤ := signZMod2 (d ⟨p, hp⟩) * (-1) ^ ((p / 2) * (r8 / 2))
    have htarget_cases : targetSign = 1 ∨ targetSign = -1 := by
      dsimp only [targetSign, signZMod2]
      rcases Nat.even_or_odd ((p / 2) * (r8 / 2)) with hev | hodd
      · rw [hev.neg_one_pow, mul_one]
        split_ifs <;> simp
      · rw [hodd.neg_one_pow, mul_neg_one]
        split_ifs <;> simp
    rcases htarget_cases with h1 | hm1
    · refine ⟨1, Nat.coprime_one_left p, ?_⟩
      calc legendreSym p (1 : ℤ) = 1 := legendreSym.at_one p
        _ = targetSign := h1.symm
    · refine ⟨(u_unit : ZMod p).val, ZMod.val_coe_unit_coprime u_unit, ?_⟩
      have hu_val : legendreSym p ((u_unit : ZMod p).val : ℤ) = -1 := by
        rw [legendreSym]
        have hcast_u : (((u_unit : ZMod p).val : ℤ) : ZMod p) = (u_unit : ZMod p) := by
          exact_mod_cast ZMod.natCast_zmod_val (u_unit : ZMod p)
        rw [hcast_u]
        exact hu_neg
      exact hu_val.trans hm1.symm
  choose u hu_cop hu_leg using hu_ex
  obtain ⟨R, M, h8M, hM0, hcop_RM, hR8, hdiv_M, _, hRp⟩ :=
    exists_coprime_modEq_finset P hP r8 hr8_cop u hu_cop
  let bound : ℕ := max 2 (P.sup id)
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ := Nat.forall_exists_prime_gt_and_modEq bound hM0 hcop_RM
  have hq2 : q ≠ 2 := by
    have : 2 < q := lt_of_le_of_lt (le_max_left 2 _) hq_gt
    omega
  have hq_notP : q ∉ P := by
    intro hmem
    have hle : q ≤ P.sup id := Finset.le_sup (f := id) hmem
    have hlt : P.sup id < q := lt_of_le_of_lt (le_max_right 2 _) hq_gt
    omega
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_mod8 : q % 8 = r8 % 8 := (hq_mod.of_dvd h8M).trans hR8
  have hq_mod4 : q % 4 = r8 % 4 :=
    ((hq_mod.of_dvd (dvd_trans (by decide : 4 ∣ 8) h8M)).trans (hR8.of_dvd (by decide : 4 ∣ 8)))
  rw [hr8_mod4] at hq_mod4
  rw [hr8_mod8] at hq_mod8
  refine ⟨q, hq_prime, hq2, hq_notP, ?_, ?_, ?_⟩
  · rcases zmod2_cases c₂ with rfl | rfl
    · simp only [↓reduceIte] at hq_mod4
      rw [signZMod2_zero]
      have hsq1 : IsSquare (-1 : ZMod q) := by
        rw [ZMod.exists_sq_eq_neg_one_iff (p := q), hq_mod4]
        decide
      have hne0 : ((-1 : ℤ) : ZMod q) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (-1) q).mp h0
        have hdvd1 : q ∣ 1 := by simpa using Int.natAbs_dvd_natAbs.mpr hdvd
        exact absurd (Nat.le_of_dvd Nat.one_pos hdvd1) (by have := hq_prime.two_le; omega)
      exact (legendreSym.eq_one_iff q hne0).mpr (by simpa using hsq1)
    · simp only [one_ne_zero, ↓reduceIte] at hq_mod4
      rw [signZMod2_one]
      have hnsq1 : ¬ IsSquare (-1 : ZMod q) := by
        rw [ZMod.exists_sq_eq_neg_one_iff (p := q)]
        rw [hq_mod4]
        decide
      exact (legendreSym.eq_neg_one_iff q).mpr (by simpa using hnsq1)
  · rcases zmod2_cases c₃ with rfl | rfl
    · simp only [↓reduceIte] at hq_mod8
      have hq8 : q % 8 = 1 ∨ q % 8 = 7 := by
        rcases zmod2_cases c₂ with rfl | rfl <;>
          simp only [↓reduceIte, one_ne_zero] at hq_mod8 <;> omega
      rw [signZMod2_zero]
      have hsq2 : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff (p := q) hq2).mpr hq8
      have hne0 : ((2 : ℤ) : ZMod q) ≠ 0 := by
        intro h0
        have hdvd : q ∣ 2 := Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 q).mp h0)
        have := Nat.le_of_dvd (by decide) hdvd
        omega
      exact (legendreSym.eq_one_iff q hne0).mpr (by simpa using hsq2)
    · simp only [one_ne_zero, ↓reduceIte] at hq_mod8
      have hq8_not : ¬ (q % 8 = 1 ∨ q % 8 = 7) := by
        rcases zmod2_cases c₂ with rfl | rfl <;>
          simp only [↓reduceIte, one_ne_zero] at hq_mod8 <;> omega
      rw [signZMod2_one]
      have hnsq2 : ¬ IsSquare (2 : ZMod q) := by
        rw [ZMod.exists_sq_eq_two_iff (p := q) hq2]
        exact hq8_not
      exact (legendreSym.eq_neg_one_iff q).mpr (by simpa using hnsq2)
  · intro p
    obtain ⟨hp_prime, hp2⟩ := hP p.1 p.2
    have : Fact p.1.Prime := ⟨hp_prime⟩
    have hq_mod_p : q ≡ u p.1 p.2 [MOD p.1] :=
      (hq_mod.of_dvd (hdiv_M p.1 p.2)).trans (hRp p.1 p.2)
    have hleg_pq : @legendreSym p.1 ⟨hp_prime⟩ (q : ℤ) =
        signZMod2 (d p) * (-1) ^ ((p.1 / 2) * (r8 / 2)) := by
      have hcast_eq : ((q : ℤ) : ZMod p.1) = ((u p.1 p.2 : ℤ) : ZMod p.1) := by
        exact_mod_cast (ZMod.natCast_eq_natCast_iff q (u p.1 p.2) p.1).mpr hq_mod_p
      have h0 := hu_leg p.1 p.2
      simp only [Subtype.coe_eta] at h0
      rw [legendreSym] at h0 ⊢
      rw [hcast_eq]
      exact h0
    have hpar_exp : ((-1 : ℤ) ^ ((p.1 / 2) * (q / 2))) = (-1 : ℤ) ^ ((p.1 / 2) * (r8 / 2)) := by
      have hq2_mod : (q / 2) % 2 = (r8 / 2) % 2 := by
        rcases zmod2_cases c₂ with rfl | rfl <;> rcases zmod2_cases c₃ with rfl | rfl <;>
          simp only [r8, ↓reduceIte, one_ne_zero] at hq_mod8 ⊢ <;> omega
      have hmod2 : ((p.1 / 2) * (q / 2)) % 2 = ((p.1 / 2) * (r8 / 2)) % 2 := by
        rw [Nat.mul_mod, hq2_mod, ← Nat.mul_mod]
      rcases Nat.even_or_odd ((p.1 / 2) * (q / 2)) with hev | hodd
      · have hev' : Even ((p.1 / 2) * (r8 / 2)) := by
          rw [Nat.even_iff] at hev ⊢; omega
        rw [hev.neg_one_pow, hev'.neg_one_pow]
      · have hodd' : Odd ((p.1 / 2) * (r8 / 2)) := by
          rw [Nat.odd_iff] at hodd ⊢; omega
        rw [hodd.neg_one_pow, hodd'.neg_one_pow]
    rw [legendreSym.quadratic_reciprocity' hp2 hq2, hpar_exp, hleg_pq]
    calc (-1 : ℤ) ^ (p.1 / 2 * (r8 / 2)) * (signZMod2 (d p) * (-1) ^ (p.1 / 2 * (r8 / 2)))
      _ = signZMod2 (d p) * (-1 : ℤ) ^ (2 * (p.1 / 2 * (r8 / 2))) := by
          rw [two_mul, pow_add]; ring
      _ = signZMod2 (d p) := by
          rw [(even_two_mul _).neg_one_pow, mul_one]

private lemma zmod2_vec_decomp {P : Type*} [Fintype P] [DecidableEq P]
    (x₁ x₂ x₃ : ZMod 2) (y : P → ZMod 2) :
    (x₁, x₂, x₃, y) =
      x₁ • ((1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2), (0 : P → ZMod 2)) +
      x₂ • ((0 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2), (0 : P → ZMod 2)) +
      x₃ • ((0 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2), (0 : P → ZMod 2)) +
      ∑ p : P, y p • ((0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2), Pi.single p (1 : ZMod 2)) := by
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

private lemma exists_zmod2_weights_of_not_odd_square {ι : Type*} (s : Finset ι)
    (a : ι → ℤ) (hne0 : ∀ i ∈ s, a i ≠ 0) (P : Finset ℕ)
    (hP_dvd : ∀ i ∈ s, ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ a i → p ∈ P)
    (hno_sq : ∀ T ⊆ s, Odd T.card → ¬ IsSquare (∏ j ∈ T, a j)) :
    ∃ (c₂ c₃ : ZMod 2) (d : P → ZMod 2), ∀ i ∈ s,
      c₂ * (if a i < 0 then (1 : ZMod 2) else 0) +
        c₃ * ((a i).natAbs.factorization 2 : ZMod 2) +
        ∑ p : P, d p * ((a i).natAbs.factorization p.1 : ZMod 2) = 1 := by
  classical
  let V := ZMod 2 × ZMod 2 × ZMod 2 × (P → ZMod 2)
  let v : ι → V := fun i ↦
    ((1 : ZMod 2),
     (if a i < 0 then (1 : ZMod 2) else 0),
     ((a i).natAbs.factorization 2 : ZMod 2),
     fun p : P ↦ ((a i).natAbs.factorization p.1 : ZMod 2))
  let target : V := ((1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2), (0 : P → ZMod 2))
  let W : Submodule (ZMod 2) V := Submodule.span (ZMod 2) (v '' (s : Set ι))
  have htarget_not : target ∉ W := by
    intro hmem
    rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
    obtain ⟨c, hcsupp, hsum_eq⟩ := hmem
    let T : Finset ι := s.filter (fun i ↦ c i = 1)
    have hT_sub : T ⊆ s := Finset.filter_subset _ _
    have hsum_T : ∑ i ∈ T, v i = target := by
      rw [← hsum_eq, Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset c hcsupp (fun i a ↦ a • v i) (fun _ _ ↦ zero_smul _ _),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases zmod2_cases (c i) with h0 | h1
      · simp [h0]
      · simp [h1]
    have hc1 : (∑ i ∈ T, (1 : ZMod 2)) = 1 := by
      have h := congrArg Prod.fst hsum_T
      rwa [Prod.fst_sum] at h
    have hc2 : (∑ i ∈ T, if a i < 0 then (1 : ZMod 2) else 0) = 0 := by
      have h := congrArg (fun x : V ↦ x.2.1) hsum_T
      rwa [Prod.snd_sum, Prod.fst_sum] at h
    have hc3 : (∑ i ∈ T, ((a i).natAbs.factorization 2 : ZMod 2)) = 0 := by
      have h := congrArg (fun x : V ↦ x.2.2.1) hsum_T
      rwa [Prod.snd_sum, Prod.snd_sum, Prod.fst_sum] at h
    have hc4 : ∀ p : P, (∑ i ∈ T, ((a i).natAbs.factorization p.1 : ZMod 2)) = 0 := by
      intro p
      have h := congrFun (congrArg (fun x : V ↦ x.2.2.2) hsum_T) p
      rwa [Prod.snd_sum, Prod.snd_sum, Prod.snd_sum, Finset.sum_apply] at h
    have hT_odd : Odd T.card := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hc1
      rw [Nat.odd_iff]
      have h2dvd : ¬ (2 ∣ T.card) := by
        intro h2
        have hz : (T.card : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff T.card 2).mpr h2
        rw [hc1] at hz
        norm_num at hz
      omega
    have hT_prod0 : ∏ j ∈ T, a j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
      hne0 j (hT_sub hj)
    have hT_pos : 0 < ∏ j ∈ T, a j := by
      rw [sign_prod_eq_one_iff_even_neg T a (fun j hj ↦ hne0 j (hT_sub hj)), Nat.even_iff]
      have hcast_sum : ((∑ i ∈ T, if a i < 0 then (1 : ℕ) else 0 : ℕ) : ZMod 2) = 0 := by
        push_cast
        simpa [apply_ite (Nat.cast : ℕ → ZMod 2)] using hc2
      have h2dvd := (ZMod.natCast_eq_zero_iff _ 2).mp hcast_sum
      omega
    have hT_abs_sq : IsSquare (∏ j ∈ T, (a j).natAbs) := by
      have habs0 : ∏ j ∈ T, (a j).natAbs ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
        Int.natAbs_ne_zero.mpr (hne0 j (hT_sub hj))
      rw [isSquare_nat_iff_even_factorization habs0]
      intro p
      rw [Nat.factorization_prod fun j hj ↦
        Int.natAbs_ne_zero.mpr (hne0 j (hT_sub hj)), finsupp_finset_sum_apply]
      by_cases hp_prime : p.Prime
      · by_cases hp2 : p = 2
        · subst hp2
          rw [Nat.even_iff]
          have hcast2 : ((∑ j ∈ T, (a j).natAbs.factorization 2 : ℕ) : ZMod 2) = 0 := by
            push_cast; exact hc3
          have h2dvd := (ZMod.natCast_eq_zero_iff _ 2).mp hcast2
          omega
        · by_cases hpP : p ∈ P
          · rw [Nat.even_iff]
            have hcastp : ((∑ j ∈ T, (a j).natAbs.factorization p : ℕ) : ZMod 2) = 0 := by
              push_cast; exact hc4 ⟨p, hpP⟩
            have h2dvd := (ZMod.natCast_eq_zero_iff _ 2).mp hcastp
            omega
          · have hzero : ∀ j ∈ T, (a j).natAbs.factorization p = 0 := by
              intro j hj
              refine Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ ?_
              exact hpP (hP_dvd j (hT_sub hj) p hp_prime hp2 (Int.natCast_dvd.mpr hdvd))
            simp [Finset.sum_eq_zero hzero]
      · have hzero : ∀ j ∈ T, (a j).natAbs.factorization p = 0 := fun j _ ↦
          Finsupp.notMem_support_iff.mp fun hm ↦
            hp_prime (Nat.prime_of_mem_primeFactors (Nat.support_factorization _ ▸ hm))
        simp [Finset.sum_eq_zero hzero]
    have hT_sq : IsSquare (∏ j ∈ T, a j) := by
      rw [isSquare_int_iff_pos_and_isSquare_natAbs hT_prod0]
      refine ⟨hT_pos, ?_⟩
      have habs_prod : (∏ j ∈ T, a j).natAbs = ∏ j ∈ T, (a j).natAbs := by
        clear hT_odd hT_pos hT_abs_sq hT_prod0
        induction T using Finset.induction_on with
        | empty => simp
        | insert i T' hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, Int.natAbs_mul, ih]
      rwa [habs_prod]
    exact hno_sq T hT_sub hT_odd hT_sq
  obtain ⟨φ, hφ_target, hφ_W⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem htarget_not inferInstance
  have hφ_target_one : φ target = 1 := by
    rcases zmod2_cases (φ target) with h0 | h1
    · exact (hφ_target h0).elim
    · exact h1
  let c₂ : ZMod 2 := φ ((0 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2), (0 : P → ZMod 2))
  let c₃ : ZMod 2 := φ ((0 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2), (0 : P → ZMod 2))
  let d : P → ZMod 2 := fun p ↦
    φ ((0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2), Pi.single p (1 : ZMod 2))
  refine ⟨c₂, c₃, d, fun i hi ↦ ?_⟩
  have hvi_mem : v i ∈ W := Submodule.subset_span ⟨i, hi, rfl⟩
  have hφ_zero : φ (v i) = 0 := by
    have hm : φ (v i) ∈ W.map φ := Submodule.mem_map_of_mem hvi_mem
    rwa [hφ_W, Submodule.mem_bot] at hm
  have hdecomp := zmod2_vec_decomp (1 : ZMod 2)
    (if a i < 0 then (1 : ZMod 2) else 0)
    ((a i).natAbs.factorization 2 : ZMod 2)
    (fun p : P ↦ ((a i).natAbs.factorization p.1 : ZMod 2))
  have hlin :
      (1 : ZMod 2) +
        (c₂ * (if a i < 0 then (1 : ZMod 2) else 0) +
          c₃ * ((a i).natAbs.factorization 2 : ZMod 2) +
          ∑ p : P, d p * ((a i).natAbs.factorization p.1 : ZMod 2)) = 0 := by
    have h0 : φ (v i) =
        (1 : ZMod 2) * φ target +
        (if a i < 0 then (1 : ZMod 2) else 0) * c₂ +
        ((a i).natAbs.factorization 2 : ZMod 2) * c₃ +
        ∑ p : P, ((a i).natAbs.factorization p.1 : ZMod 2) * d p := by
      change φ ((1 : ZMod 2), _, _, _) = _
      rw [hdecomp]
      simp only [map_add, map_sum, map_smul, smul_eq_mul, target, c₂, c₃, d]
    rw [hφ_zero, hφ_target_one, one_mul] at h0
    have hsum_comm :
        (∑ p : P, d p * ((a i).natAbs.factorization p.1 : ZMod 2)) =
          ∑ p : P, ((a i).natAbs.factorization p.1 : ZMod 2) * d p :=
      Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    rw [hsum_comm]
    calc (1 : ZMod 2) +
          (c₂ * (if a i < 0 then (1 : ZMod 2) else 0) +
            c₃ * ((a i).natAbs.factorization 2 : ZMod 2) +
            ∑ p : P, ((a i).natAbs.factorization p.1 : ZMod 2) * d p)
      _ = 1 + (if a i < 0 then (1 : ZMod 2) else 0) * c₂ +
            ((a i).natAbs.factorization 2 : ZMod 2) * c₃ +
            ∑ p : P, ((a i).natAbs.factorization p.1 : ZMod 2) * d p := by ring
      _ = 0 := h0.symm
  set w : ZMod 2 :=
    c₂ * (if a i < 0 then (1 : ZMod 2) else 0) +
      c₃ * ((a i).natAbs.factorization 2 : ZMod 2) +
      ∑ p : P, d p * ((a i).natAbs.factorization p.1 : ZMod 2)
  rcases zmod2_cases w with hw0 | hw1
  · rw [hw0] at hlin; norm_num at hlin
  · exact hw1

/-- If $s$ is a nonempty finite index set and $a_i \neq 0$ for all $i \in s$ such that no
odd-cardinality subset $T \subseteq s$ has a square product $\prod_{j \in T} a_j$, then
$\prod_{i \in s} (X^2 - a_i)$ is not intersective. -/
theorem not_isIntersective_prod_X_sq_sub_of_no_odd_square {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (a : ι → ℤ) (hne0 : ∀ i ∈ s, a i ≠ 0)
    (hno_sq : ∀ T ⊆ s, Odd T.card → ¬ IsSquare (∏ j ∈ T, a j)) :
    ¬ (∏ i ∈ s, (Polynomial.X ^ 2 - Polynomial.C (a i))).IsIntersective := by
  classical
  intro hf
  have hpp :=
    Polynomial.isEverywhereModSolvable_iff_forall_prime_pow.mp hf.isEverywhereModSolvable
  let Nprod : ℕ := ∏ i ∈ s, (a i).natAbs
  have hN0 : Nprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦
    Int.natAbs_ne_zero.mpr (hne0 i hi)
  let P : Finset ℕ := Nprod.primeFactors.erase 2
  have h2P : 2 ∉ P := Finset.notMem_erase 2 _
  have hP_spec : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp),
      (Finset.mem_erase.mp hp).1⟩
  have hP_dvd : ∀ i ∈ s, ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ a i → p ∈ P := by
    intro i hi p hp hp2 hpai
    rw [Finset.mem_erase]
    refine ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, ?_, hN0⟩⟩
    exact dvd_trans (Int.natCast_dvd.mp hpai)
      (Finset.dvd_prod_of_mem (fun j ↦ (a j).natAbs) hi)
  obtain ⟨c₂, c₃, d, hweights⟩ := exists_zmod2_weights_of_not_odd_square s a
    hne0 P hP_dvd hno_sq
  obtain ⟨q, hq_prime, hq2, _, hq_neg1, hq_2, hq_p⟩ :=
    exists_odd_prime_legendreSym_spec P hP_spec c₂ c₃ d
  have : Fact q.Prime := ⟨hq_prime⟩
  have hleg_pow : ∀ (z : ℤ) (k : ℕ), legendreSym q (z ^ k) = (legendreSym q z) ^ k :=
    fun z k ↦ map_pow (legendreSym.hom q) z k
  have hleg_neg1 : ∀ i ∈ s, legendreSym q (a i) = -1 := by
    intro i hi
    have hfac_ai := int_factorization_eq (hne0 i hi) P h2P (hP_dvd i hi)
    have hleg_fac : legendreSym q (a i) =
        legendreSym q (if a i < 0 then (-1 : ℤ) else 1) *
          (legendreSym q 2) ^ ((a i).natAbs.factorization 2) *
          ∏ p : P, (legendreSym q (p.1 : ℤ)) ^ ((a i).natAbs.factorization p.1) := by
      conv_lhs => rw [hfac_ai]
      rw [legendreSym.mul, legendreSym.mul, hleg_pow, legendreSym_prod]
      congr 1
      rw [← Finset.prod_coe_sort P]
      exact Finset.prod_congr rfl fun p _ ↦ hleg_pow (p.1 : ℤ) _
    have hsgn_term : legendreSym q (if a i < 0 then (-1 : ℤ) else 1) =
        signZMod2 (c₂ * (if a i < 0 then (1 : ZMod 2) else 0)) := by
      by_cases hneg : a i < 0
      · simp [hneg, hq_neg1]
      · simp [hneg, signZMod2_zero]
    rw [hleg_fac, hsgn_term, hq_2, ← signZMod2_mul]
    have hprod_p :
        (∏ p : P, (legendreSym q (p.1 : ℤ)) ^ ((a i).natAbs.factorization p.1)) =
          signZMod2 (∑ p : P, d p * ((a i).natAbs.factorization p.1 : ZMod 2)) := by
      rw [signZMod2_sum]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [hq_p p, ← signZMod2_mul]
    rw [hprod_p, ← signZMod2_add, ← signZMod2_add, hweights i hi, signZMod2_one]
  have hnot_q : ∀ i ∈ s, ∀ x : ℤ, ¬ (((q ^ 1 : ℕ) : ℤ) ∣ x ^ 2 - a i) := by
    intro i hi x hdvd
    rw [pow_one] at hdvd
    have hmod0 : ((x ^ 2 - a i : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 - a i) q).mpr hdvd
    push_cast at hmod0
    have hsq_mod : IsSquare ((a i : ℤ) : ZMod q) :=
      ⟨(x : ZMod q), by simpa [sq] using (sub_eq_zero.mp hmod0).symm⟩
    have hneg1 := hleg_neg1 i hi
    have haq0 : ((a i : ℤ) : ZMod q) ≠ 0 := by
      intro h0
      rw [(legendreSym.eq_zero_iff q (a i)).mpr h0] at hneg1
      norm_num at hneg1
    have h1 := (legendreSym.eq_one_iff q haq0).mpr hsq_mod
    rw [h1] at hneg1
    norm_num at hneg1
  obtain ⟨x, hx⟩ := hpp q (1 * s.card) hq_prime (by have := hs.card_pos; omega)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hx
  exact not_dvd_prod_sq_sub_pow s hs hq_prime a hnot_q x hx

/-- **Proposition 1** (bidirectional characterization): for a nonempty finite set $s$ and
square-free integers $\{a_i\}_{i \in s}$ with $a_i \neq 1$, the polynomial
$f(X) = \prod_{i \in s} (X^2 - a_i)$ is intersective if and only if
`QuadraticProductIntersectiveCond s a` holds. -/
theorem isIntersective_prod_X_sq_sub_iff {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℤ) (hsq : ∀ i ∈ s, Squarefree (a i))
    (hne1 : ∀ i ∈ s, a i ≠ 1) :
    (∏ i ∈ s, (Polynomial.X ^ 2 - Polynomial.C (a i))).IsIntersective ↔
      QuadraticProductIntersectiveCond s a := by
  classical
  let f : Polynomial ℤ := ∏ i ∈ s, (Polynomial.X ^ 2 - Polynomial.C (a i))
  have heval : ∀ x : ℤ, f.eval x = ∏ i ∈ s, (x ^ 2 - a i) := by
    intro x
    simp [f, Polynomial.eval_prod]
  have hfactor_dvd : ∀ i ∈ s, ∀ x : ℤ, (x ^ 2 - a i) ∣ f.eval x := by
    intro i hi x
    rw [heval]
    exact Finset.dvd_prod_of_mem (fun j ↦ x ^ 2 - a j) hi
  constructor
  · intro hf
    have hf_mod : f.IsEverywhereModSolvable := hf.isEverywhereModSolvable
    have hpp := Polynomial.isEverywhereModSolvable_iff_forall_prime_pow.mp hf_mod
    refine ⟨?_, ?_⟩
    · have h1b_all : ∀ j ∈ s, ∀ p : ℕ, ∀ hp : p.Prime, p ≠ 2 → (p : ℤ) ∣ a j →
          ∃ i ∈ s, i ≠ j ∧ @legendreSym p ⟨hp⟩ (a i) = 1 := by
        intro j hj p hp hp2 hpaj
        by_contra hno
        push Not at hno
        have : Fact p.Prime := ⟨hp⟩
        have hleg_ne : ∀ i ∈ s, legendreSym p (a i) ≠ 1 := by
          intro i hi
          rcases eq_or_ne i j with rfl | hij
          · have h0 : ((a i : ℤ) : ZMod p) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd (a i) p).mpr hpaj
            rw [(legendreSym.eq_zero_iff p (a i)).mpr h0]
            norm_num
          · exact hno i hi hij
        have hnot2 : ∀ i ∈ s, ∀ x : ℤ, ¬ (((p ^ 2 : ℕ) : ℤ) ∣ x ^ 2 - a i) :=
          fun i hi x ↦ not_dvd_sq_sub_sq_of_legendreSym_ne_one (hsq i hi) (hleg_ne i hi) x
        obtain ⟨x, hx⟩ := hpp p (2 * s.card) hp (by have := hs.card_pos; omega)
        rw [heval] at hx
        exact not_dvd_prod_sq_sub_pow s hs hp a hnot2 x hx
      by_contra hno_T
      have hno_sq : ∀ T ⊆ s, Odd T.card → ¬ IsSquare (∏ j ∈ T, a j) :=
        fun T hT hTodd hTsq ↦
          hno_T ⟨T, hT, hTodd, hTsq, fun j hj p hp hp2 hpaj ↦ h1b_all j (hT hj) p hp hp2 hpaj⟩
      exact not_isIntersective_prod_X_sq_sub_of_no_odd_square s hs a
        (fun i hi ↦ (hsq i hi).ne_zero) hno_sq hf
    · by_contra hno8
      push Not at hno8
      have hnot8 : ∀ i ∈ s, ∀ x : ℤ, ¬ (((2 ^ 3 : ℕ) : ℤ) ∣ x ^ 2 - a i) := by
        intro i hi x hdvd
        norm_num at hdvd
        have hmod8 : (x ^ 2 - a i) % 8 = 0 := Int.emod_eq_zero_of_dvd hdvd
        have h4_ndvd : ¬ ((4 : ℤ) ∣ a i) := by
          intro h4
          have h22 : (2 : ℤ) * (2 : ℤ) ∣ a i := by simpa using h4
          have hunit := hsq i hi (2 : ℤ) h22
          rcases Int.isUnit_iff.mp hunit with h1 | h1 <;> omega
        have hai_mod : a i % 8 = 1 := by
          have hx_sq : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by simp [Int.mul_emod, sq]
          have h4_mod : a i % 4 ≠ 0 := fun h0 ↦ h4_ndvd (Int.dvd_of_emod_eq_zero h0)
          set r : ℤ := x % 8
          have hr_lo : 0 ≤ r := Int.emod_nonneg x (by norm_num)
          have hr_hi : r < 8 := Int.emod_lt_of_pos x (by norm_num)
          interval_cases r <;> norm_num at hx_sq <;> omega
        have hdiv_eq : a i = 8 * (a i / 8) + 1 := by omega
        have hm0 : a i / 8 ≠ 0 := fun h0 ↦ hne1 i hi (by omega)
        exact hno8 i hi (a i / 8) hm0 hdiv_eq
      obtain ⟨x, hx⟩ := hpp 2 (3 * s.card) Nat.prime_two (by have := hs.card_pos; omega)
      rw [heval] at hx
      exact not_dvd_prod_sq_sub_pow s hs Nat.prime_two a hnot8 x hx
  · rintro ⟨⟨T, hTs, hTodd, hTsq, h1b⟩, ⟨i₈, hi₈, m, _, hai₈⟩⟩
    have hdeg_pos : 1 ≤ f.natDegree := by
      have hmon : ∀ i ∈ s, (Polynomial.X ^ 2 - Polynomial.C (a i)).Monic :=
        fun i _ ↦ Polynomial.monic_X_pow_sub_C _ two_ne_zero
      have hdeg_eq : f.natDegree = ∑ i ∈ s, (Polynomial.X ^ 2 - Polynomial.C (a i)).natDegree :=
        Polynomial.natDegree_prod_of_monic (h := fun i hi ↦ hmon i hi)
      have hdeg2 : ∀ i ∈ s, (Polynomial.X ^ 2 - Polynomial.C (a i)).natDegree = 2 :=
        fun i _ ↦ Polynomial.natDegree_X_pow_sub_C (a := a i)
      rw [hdeg_eq, Finset.sum_congr rfl hdeg2, Finset.sum_const, smul_eq_mul]
      have := hs.card_pos
      omega
    rw [Polynomial.isIntersective_iff_isEverywhereModSolvable hdeg_pos,
      Polynomial.isEverywhereModSolvable_iff_forall_prime_pow]
    intro p k hp hk
    by_cases hp2 : p = 2
    · subst hp2
      have h8 : (8 : ℤ) ∣ a i₈ - 1 := ⟨m, by linarith⟩
      obtain ⟨x, hx⟩ := exists_dvd_sq_sub_two_pow_of_modEq_eight h8 hk
      exact ⟨x, hx.trans (hfactor_dvd i₈ hi₈ x)⟩
    · have : Fact p.Prime := ⟨hp⟩
      by_cases hex1 : ∃ i ∈ s, legendreSym p (a i) = 1
      · obtain ⟨i, hi, hleg⟩ := hex1
        obtain ⟨x, hx⟩ := exists_dvd_sq_sub_prime_pow_of_legendreSym_eq_one hp2 hk hleg
        exact ⟨x, hx.trans (hfactor_dvd i hi x)⟩
      · push Not at hex1
        exfalso
        have hT_neg1 : ∀ j ∈ T, legendreSym p (a j) = -1 := by
          intro j hj
          have hp_ndvd : ¬ (p : ℤ) ∣ a j := by
            intro hpaj
            obtain ⟨i, hi, _, hleg1⟩ := h1b j hj p hp hp2 hpaj
            exact hex1 i hi hleg1
          have ha0 : ((a j : ℤ) : ZMod p) ≠ 0 := by
            rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
          rcases legendreSym.eq_one_or_neg_one p ha0 with h1 | hm1
          · exact (hex1 j (hTs hj) h1).elim
          · exact hm1
        have hprod_leg : legendreSym p (∏ j ∈ T, a j) = -1 := by
          rw [legendreSym_prod, Finset.prod_congr rfl hT_neg1, Finset.prod_const, hTodd.neg_one_pow]
        rcases hTsq with ⟨r, hr⟩
        have hsq_leg : legendreSym p (∏ j ∈ T, a j) = (legendreSym p r) ^ 2 := by
          rw [hr, legendreSym.mul, sq]
        rw [hsq_leg] at hprod_leg
        nlinarith [sq_nonneg (legendreSym p r)]

/-! ### Section 4: Proposition 2 (Square-Free Integers in Arithmetic Progressions) -/

/-- **Proposition 2** (Prachar's theorem): for $a, b \in \mathbb{N}$ with $a \neq 0$ and
$\gcd(a, b)$ square-free, the set $\{n \in \mathbb{N} \mid \mathrm{Squarefree}(n) \land
n \equiv b \pmod{a}\}$ has strictly positive asymptotic natural density
`Nat.squarefreeProgressionDensity a b`. -/
theorem squarefree_modEq_hasPosAsymptoticDensity {a b : ℕ} (ha : a ≠ 0)
    (hb : Squarefree (Nat.gcd a b)) :
    0 < Nat.squarefreeProgressionDensity a b ∧
      ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Squarefree n ∧ n ≡ b [MOD a]}
        (Nat.squarefreeProgressionDensity a b) :=
  ⟨Nat.squarefreeProgressionDensity_pos ha hb,
    ProbabilityTheory.hasAsymptoticDensity_setOf_squarefree_modEq ha b⟩

/-- Explicit witness at $(a, b) = (2, 1)$ showing that the literal formula
$\frac{6}{\pi^2} \prod_{p \mid a} (1 - p^{-2})^{-1}$ printed in Proposition 2 of
`arXiv:2102.09129` omits the modulus factor $1/a$ (giving $8/\pi^2$ instead of the true
density $4/\pi^2$ of odd square-free natural numbers). -/
theorem proposition_two_literal_formula_counterexample :
    Squarefree (Nat.gcd 2 1) ∧
      ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Squarefree n ∧ n ≡ 1 [MOD 2]}
        (4 / Real.pi ^ 2) ∧
      (6 / Real.pi ^ 2) * (∏ p ∈ (2 : ℕ).primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) ≠
        4 / Real.pi ^ 2 ∧
      ¬ ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Squarefree n ∧ n ≡ 1 [MOD 2]}
        ((6 / Real.pi ^ 2) * (∏ p ∈ (2 : ℕ).primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹)) := by
  have hne :
      (6 / Real.pi ^ 2) * (∏ p ∈ (2 : ℕ).primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) ≠
        4 / Real.pi ^ 2 := by
    rw [Nat.prime_two.primeFactors, Finset.prod_singleton]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    intro h
    field_simp at h
    norm_num at h
  refine ⟨?_, Nat.hasAsymptoticDensity_setOf_squarefree_modEq_two_one, hne,
    fun h ↦ hne (h.unique Nat.hasAsymptoticDensity_setOf_squarefree_modEq_two_one)⟩
  rw [show Nat.gcd 2 1 = 1 by decide]
  exact squarefree_one

end Papers.arxiv_2102_09129
