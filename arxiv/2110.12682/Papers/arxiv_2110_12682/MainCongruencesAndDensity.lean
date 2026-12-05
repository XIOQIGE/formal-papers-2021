module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Chen, Rong Chen, "Congruence modulo
   4 for Andrews' integer partition with even parts below odd parts", arXiv:2110.12682,
   https://arxiv.org/abs/2110.12682. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12682.Partitions
public import Papers.arxiv_2110_12682.ThetaQuadraticSeries
public import Papers.arxiv_2110_12682.ProgressionPrimePower
public import Papers.arxiv_2110_12682.RecurrenceAndParity

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Ramanujan-Type Congruences Modulo 4 and Asymptotic Density 1

This module completes the formalization of Dandan Chen and Rong Chen (`arXiv:2110.12682`),
proving the main arithmetic-progression congruences modulo $4$ (Theorem 1.1 and Example 1.2) and
establishing that $\overline{\mathcal{EO}}(n) \equiv 0 \pmod 4$ holds with natural density $1$
(Lemma 4.3 and Theorem 1.3).

## Main declarations

* `Papers.arxiv_2110_12682.eoBarCount_progression_mod_four_eq_zero` and
  `Papers.arxiv_2110_12682.eoBarInt_progression_mod_four_eq_zero`: **Theorem 1.1**, proving
  $$\overline{\mathcal{EO}}\!\left(p_1^2 \cdots p_{k+1}^2 n +
    \frac{p_1^2 \cdots p_k^2 p_{k+1}(3j + p_{k+1}) - 1}{3}\right) \equiv 0 \pmod 4$$
  for all primes $p_1, \dots, p_{k+1} \ge 5$ and $p_{k+1} \nmid j$ whenever either
  $p_{k+1} \not\equiv 7, 13 \pmod{24}$ or $\left(\frac{3j}{p_{k+1}}\right) = -1$.
* `Papers.arxiv_2110_12682.eoBarCount_twentyFive_mul_add_three_mod_four`,
  `Papers.arxiv_2110_12682.eoBarCount_twentyFive_mul_add_thirteen_mod_four`,
  `Papers.arxiv_2110_12682.eoBarCount_twentyFive_mul_add_eighteen_mod_four`,
  `Papers.arxiv_2110_12682.eoBarCount_twentyFive_mul_add_twentyThree_mod_four`,
  `Papers.arxiv_2110_12682.eoBarCount_fortyNine_mul_add_twentyThree_mod_four`,
  `Papers.arxiv_2110_12682.eoBarCount_fortyNine_mul_add_thirty_mod_four`, and
  `Papers.arxiv_2110_12682.eoBarCount_fortyNine_mul_add_fortyFour_mod_four`: **Example 1.2**,
  specializing Theorem 1.1 to $k = 0$ and $p_1 \in \{5, 7\}$.
* `Papers.arxiv_2110_12682.card_eoBarCount_odd_le_sqrt` and
  `eventually_card_eoBarCount_mod_four_eq_two_le`: **Lemma 4.3**, bounding $\#\{n \le N :
  \overline{\mathcal{EO}}(n) \equiv 1 \pmod 2\} \le
  \sqrt{6N + 1}$ and $\#\{n \le N : \overline{\mathcal{EO}}(n) \equiv 2 \pmod 4\} \le
  \frac{c \pi^2}{3} \frac{N}{\log N}$ for any $c > 1$ and sufficiently large $N$.
* `Papers.arxiv_2110_12682.tendsto_card_eoBarCount_mod_four_eq_zero_div` and
  `tendsto_card_Icc_one_eoBarCount_mod_four_eq_zero_div`: **Theorem 1.3**, proving
  $$\lim_{N \to \infty} \frac{\#\{n \le N : \overline{\mathcal{EO}}(n) \equiv 0 \pmod 4\}}{N} = 1.$$

## Source correspondence

* Section 1, Theorem 1.1 (`\label{thm-EO-bar-mod4-0}`, `main.tex` lines 187–197), Example 1.2
  (`main.tex` lines 199–212), and Theorem 1.3 (`\label{thm-lim-mod4-0}`, `main.tex` lines 218–222).
* Section 4, proof of Theorem 1.1 (`main.tex` lines 492–516), Lemma 4.3 (`\label{lem-limit}`,
  `main.tex` lines 522–572), and proof of Theorem 1.3 (`main.tex` lines 574–589).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_12682

open Finset Filter Topology
open scoped NumberTheorySymbols

/-! ### Arithmetic helpers for Theorem 1.1 -/

section TheoremOneOne

private lemma prime_sq_emod_three {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : p ^ 2 % 3 = 1 := by
  have hp3 : p % 3 ≠ 0 := fun h ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hlt : p % 3 < 3 := Nat.mod_lt p (by decide)
  have hcases : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hcases with h | h <;> simp [sq, Nat.mul_mod, h]

private lemma prod_sq_emod_three {k : ℕ} (p : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) :
    (∏ i : Fin k, p i ^ 2) % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Nat.mul_mod,
      ih (fun i ↦ p i.castSucc) (fun i ↦ hp i.castSucc),
      prime_sq_emod_three (hp (Fin.last k)).1 (hp (Fin.last k)).2]

private lemma three_dvd_progression_numer {k : ℕ} (p : Fin (k + 1) → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) (j : ℤ) :
    (3 : ℤ) ∣
      (∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) *
        (3 * j + (p (Fin.last k) : ℤ)) - 1 := by
  have hprod : ((∏ i : Fin k, p i.castSucc ^ 2 : ℕ) : ℤ) % 3 = 1 := by
    exact_mod_cast prod_sq_emod_three (fun i ↦ p i.castSucc) (fun i ↦ hp i.castSucc)
  have hq : ((p (Fin.last k) ^ 2 : ℕ) : ℤ) % 3 = 1 := by
    exact_mod_cast prime_sq_emod_three (hp (Fin.last k)).1 (hp (Fin.last k)).2
  have hcast :
      (∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) *
        (3 * j + (p (Fin.last k) : ℤ)) - 1 =
      3 * ((∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) * j) +
        (((∏ i : Fin k, p i.castSucc ^ 2 : ℕ) : ℤ) * ((p (Fin.last k) ^ 2 : ℕ) : ℤ) - 1) := by
    push_cast; ring
  rw [hcast]
  refine dvd_add (dvd_mul_right 3 _) ?_
  set A : ℤ := ((∏ i : Fin k, p i.castSucc ^ 2 : ℕ) : ℤ)
  set B : ℤ := ((p (Fin.last k) ^ 2 : ℕ) : ℤ)
  have hAB : A * B - 1 = (A - 1) * B + (B - 1) := by ring
  rw [hAB]
  exact dvd_add (dvd_mul_of_dvd_left (by omega) B) (by omega)

private lemma six_mul_progression_offset_add_two {k : ℕ} (p : Fin (k + 1) → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) (n j : ℤ) :
    6 * ((∏ i : Fin (k + 1), (p i : ℤ) ^ 2) * n +
        ((∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) *
          (3 * j + (p (Fin.last k) : ℤ)) - 1) / 3) + 2 =
      2 * (∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) *
        (3 * (p (Fin.last k) : ℤ) * n + 3 * j + (p (Fin.last k) : ℤ)) := by
  have hdvd := three_dvd_progression_numer p hp j
  have hdiv :
      3 * (((∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) *
        (3 * j + (p (Fin.last k) : ℤ)) - 1) / 3) =
      (∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) *
        (3 * j + (p (Fin.last k) : ℤ)) - 1 :=
    Int.mul_ediv_cancel' hdvd
  have hprod_split :
      (∏ i : Fin (k + 1), (p i : ℤ) ^ 2) =
      (∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) ^ 2 :=
    Fin.prod_univ_castSucc _
  calc 6 * ((∏ i : Fin (k + 1), (p i : ℤ) ^ 2) * n +
          ((∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) *
            (3 * j + (p (Fin.last k) : ℤ)) - 1) / 3) + 2
      = 6 * ((∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) ^ 2 * n) +
          2 * (3 * (((∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) *
            (3 * j + (p (Fin.last k) : ℤ)) - 1) / 3)) + 2 := by
        rw [hprod_split]; ring
    _ = 6 * ((∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) ^ 2 * n) +
          2 * ((∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) *
            (3 * j + (p (Fin.last k) : ℤ)) - 1) + 2 := by
        rw [hdiv]
    _ = 2 * (∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) *
          (3 * (p (Fin.last k) : ℤ) * n + 3 * j + (p (Fin.last k) : ℤ)) := by
        ring

private lemma emod_twentyFour_of_emod_eight_of_emod_six {q : ℕ}
    (hq8 : q % 8 = 5 ∨ q % 8 = 7) (hq6 : q % 6 = 1) :
    q % 24 = 7 ∨ q % 24 = 13 := by
  omega

/-- **Theorem 1.1** (`\label{thm-EO-bar-mod4-0}`, `main.tex` lines 187–197), integer-argument
formulation on `eoBarInt`: for all $k \in \mathbb{N}$, $n, j \in \mathbb{Z}$, primes
$p_1, \dots, p_{k+1} \ge 5$, and $p_{k+1} \nmid j$, if either
$p_{k+1} \not\equiv 7, 13 \pmod{24}$ or $\left(\frac{3j}{p_{k+1}}\right) = -1$, then
$$\overline{\mathcal{EO}}\!\left(p_1^2 \cdots p_{k+1}^2 n +
  \frac{p_1^2 \cdots p_k^2 p_{k+1}(3j + p_{k+1}) - 1}{3}\right) \equiv 0 \pmod 4.$$ -/
theorem eoBarInt_progression_mod_four_eq_zero (k : ℕ) (n j : ℤ) (p : Fin (k + 1) → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) (hj : ¬ ((p (Fin.last k) : ℤ) ∣ j))
    (hcond : ¬ (p (Fin.last k) % 24 = 7 ∨ p (Fin.last k) % 24 = 13) ∨
      @legendreSym (p (Fin.last k)) ⟨(hp (Fin.last k)).1⟩ (3 * j) = -1) :
    eoBarInt
      ((∏ i : Fin (k + 1), (p i : ℤ) ^ 2) * n +
        ((∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) *
          (3 * j + (p (Fin.last k) : ℤ)) - 1) / 3)
      % 4 = 0 := by
  set M : ℤ := (∏ i : Fin (k + 1), (p i : ℤ) ^ 2) * n +
    ((∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) *
      (3 * j + (p (Fin.last k) : ℤ)) - 1) / 3
  rcases lt_or_ge M 0 with hM_neg | hM_nonneg
  · simp [hM_neg]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hM_nonneg
    rw [hm, eoBarInt_natCast]
    suffices hgoal : eoBarCount m % 4 = 0 by exact_mod_cast hgoal
    set q := p (Fin.last k)
    obtain ⟨hq, hq5⟩ := hp (Fin.last k)
    let _ : Fact q.Prime := ⟨hq⟩
    set P₀ := ∏ i : Fin k, p i.castSucc
    have hP₀_pos : 0 < P₀ := Finset.prod_pos fun i _ ↦ (hp i.castSucc).1.pos
    have hP₀_cast : (∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) = (P₀ : ℤ) ^ 2 := by
      dsimp only [P₀]; push_cast; exact Finset.prod_pow _ _ _
    have h6M_int :
        6 * (m : ℤ) + 2 =
        2 * (P₀ : ℤ) ^ 2 * (q : ℤ) * (3 * (q : ℤ) * n + 3 * j + (q : ℤ)) := by
      have h1 := six_mul_progression_offset_add_two p hp n j
      have hM_def :
          (m : ℤ) =
          (∏ i : Fin (k + 1), (p i : ℤ) ^ 2) * n +
            ((∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) *
              (3 * j + (p (Fin.last k) : ℤ)) - 1) / 3 := hm.symm
      rw [hM_def, h1, hP₀_cast]
    have hR_pos_int : 0 < 3 * (q : ℤ) * n + 3 * j + (q : ℤ) := by
      have hleft : (0 : ℤ) < 6 * (m : ℤ) + 2 := by omega
      have hpref : (0 : ℤ) < 2 * (P₀ : ℤ) ^ 2 * (q : ℤ) := by positivity
      nlinarith
    set R : ℕ := (3 * (q : ℤ) * n + 3 * j + (q : ℤ)).toNat
    have hR_eq : (R : ℤ) = 3 * (q : ℤ) * n + 3 * j + (q : ℤ) :=
      Int.toNat_of_nonneg hR_pos_int.le
    set N := 2 * P₀ ^ 2 * q * R
    have h6M2 : 6 * m + 2 = N := by
      apply Int.ofNat.inj
      change ((6 * m + 2 : ℕ) : ℤ) = (N : ℤ)
      dsimp only [N]
      push_cast
      rw [h6M_int, hR_eq]
    have hbridge : eoBarCount m % 4 = eoACoeff N % 4 := by
      rw [← h6M2]
      exact eoBarCount_modEq_eoACoeff m
    rw [hbridge]
    by_cases hN12 : N % 12 = 2
    · have hq_ne2 : q ≠ 2 := by omega
      have hq_ne3 : q ≠ 3 := by omega
      have hq_ndvd_R : ¬ q ∣ R := by
        intro hdvd
        apply hj
        have hdvd_int : (q : ℤ) ∣ (R : ℤ) := Int.ofNat_dvd.mpr hdvd
        rw [hR_eq] at hdvd_int
        have hdvd_3j : (q : ℤ) ∣ 3 * j := by
          have hsum : 3 * (q : ℤ) * n + 3 * j + (q : ℤ) =
              (q : ℤ) * (3 * n + 1) + 3 * j := by ring
          rw [hsum] at hdvd_int
          exact (Int.dvd_add_right ⟨3 * n + 1, rfl⟩).mp hdvd_int
        have hcop_q3 : IsCoprime (q : ℤ) 3 :=
          Nat.isCoprime_iff_coprime.mpr (hq.coprime_iff_not_dvd.mpr fun h ↦
            hq_ne3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h))
        exact hcop_q3.dvd_of_dvd_mul_left hdvd_3j
      have hR_ne0 : R ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero] at hR_eq
        omega
      have hN_ne0 : N ≠ 0 := by
        dsimp only [N]
        have : 0 < P₀ ^ 2 := pow_pos hP₀_pos 2
        have : 0 < q := hq.pos
        have : 0 < R := Nat.pos_of_ne_zero hR_ne0
        positivity
      set e := P₀.factorization q
      have hN_val : N.factorization q = 2 * e + 1 := by
        dsimp only [N]
        rw [Nat.factorization_mul (by positivity) hR_ne0,
          Nat.factorization_mul (by positivity) hq.ne_zero,
          Nat.factorization_mul (by decide) (pow_ne_zero 2 hP₀_pos.ne'),
          Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          hq.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq
            Nat.prime_two).mp h)),
          Nat.factorization_eq_zero_of_not_dvd hq_ndvd_R]
        dsimp only [e]
        omega
      have heven_A : Even (eoACoeff N) := by
        rw [← Nat.not_odd_iff_even, odd_eoACoeff_iff hN12]
        rintro ⟨m', hm6, hN_eq⟩
        have hm'_ne0 : m' ≠ 0 := by rintro rfl; simp [hN_eq] at hN_ne0
        have hval_even : N.factorization q = 2 * m'.factorization q := by
          rw [hN_eq, Nat.factorization_mul (by decide) (pow_ne_zero 2 hm'_ne0),
            Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
            Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq
              Nat.prime_two).mp h)),
            zero_add]
        omega
      have hnot2 : eoACoeff N % 4 ≠ 2 := by
        intro hmod2
        obtain ⟨r, m', α, hr, hr8, hm6r, hN_eq⟩ := (eoACoeff_mod_four_eq_two_iff hN12).mp hmod2
        have hm'_ne0 : m' ≠ 0 := by rintro rfl; simp [hN_eq] at hN_ne0
        have hr_pos : 0 < r := hr.pos
        have hr_eq_q : r = q := by
          by_contra hrq
          have hval_even : N.factorization q = 2 * m'.factorization q := by
            rw [hN_eq, Nat.factorization_mul (by positivity) (pow_ne_zero 2 hm'_ne0),
              Nat.factorization_mul (by decide) (pow_ne_zero _ hr.ne_zero),
              Nat.factorization_pow, Nat.factorization_pow,
              Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
              smul_eq_mul, smul_eq_mul,
              Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq
                Nat.prime_two).mp h)),
              Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hrq ((Nat.prime_dvd_prime_iff_eq hq
                hr).mp h).symm),
              zero_add, mul_zero, zero_add]
          omega
        subst hr_eq_q
        have hq6 : q % 6 = 1 := by
          have hm6 : Nat.Coprime m' 6 := Nat.Coprime.coprime_mul_right_right hm6r
          have h2m12 : (2 * m' ^ 2) % 12 = 2 := by
            have hm2 : ¬ 2 ∣ m' := Nat.prime_two.coprime_iff_not_dvd.mp
              (Nat.Coprime.coprime_mul_right_right (show Nat.Coprime m' (2 * 3) from hm6)).symm
            have hm3 : ¬ 3 ∣ m' := Nat.prime_three.coprime_iff_not_dvd.mp
              (Nat.Coprime.coprime_mul_left_right (show Nat.Coprime m' (2 * 3) from hm6)).symm
            have hm12 : m' % 12 = 1 ∨ m' % 12 = 5 ∨ m' % 12 = 7 ∨ m' % 12 = 11 := by omega
            rcases hm12 with h | h | h | h <;> simp [sq, Nat.mul_mod, h]
          have hq_sq12 : q ^ 2 % 12 = 1 := by
            have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq_ne2)
            have hq_mod3 : q % 3 ≠ 0 := fun h ↦
              hq_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
                (Nat.dvd_of_mod_eq_zero h)).symm
            have hq12 : q % 12 = 1 ∨ q % 12 = 5 ∨ q % 12 = 7 ∨ q % 12 = 11 := by omega
            rcases hq12 with h | h | h | h <;> simp [sq, Nat.mul_mod, h]
          have hq4a12 : q ^ (4 * α) % 12 = 1 := by
            rw [show 4 * α = 2 * (2 * α) by ring, pow_mul, Nat.pow_mod, hq_sq12, one_pow]; decide
          have hN_rew : N = q ^ (4 * α) * ((2 * m' ^ 2) * q) := by
            rw [hN_eq, pow_succ]; ring
          rw [hN_rew, Nat.mul_mod, hq4a12, one_mul, Nat.mod_mod, Nat.mul_mod, h2m12] at hN12
          rw [Nat.mul_mod] at hN12; omega
        rcases hcond with hnot24 | hleg
        · exact hnot24 (emod_twentyFour_of_emod_eight_of_emod_six hr8 hq6)
        · have hval_r : N.factorization q = 4 * α + 1 := by
            rw [hN_eq, Nat.factorization_mul (by positivity) (pow_ne_zero 2 hm'_ne0),
              Nat.factorization_mul (by decide) (pow_ne_zero _ hq.ne_zero),
              Nat.factorization_pow, Nat.factorization_pow,
              Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
              smul_eq_mul, smul_eq_mul,
              Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq
                Nat.prime_two).mp h)),
              hq.factorization_self,
              Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp
                (Nat.Coprime.coprime_mul_left_right hm6r).symm),
              zero_add, mul_one, mul_zero, add_zero]
          have he_eq : e = 2 * α := by omega
          obtain ⟨e', P₁, hq_ndvd_P₁, hP₀_eq⟩ :=
            Nat.exists_eq_pow_mul_and_not_dvd hP₀_pos.ne' q hq.ne_one
          have hP₁_ne0 : P₁ ≠ 0 := by rintro rfl; simp [hP₀_eq] at hP₀_pos
          have he'_eq : e' = e := by
            have hval_P₀ : P₀.factorization q = e' := by
              rw [hP₀_eq, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hP₁_ne0,
                Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
                hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hq_ndvd_P₁,
                mul_one, add_zero]
            dsimp only [e]; exact hval_P₀.symm
          have hcancel : P₁ ^ 2 * R = m' ^ 2 := by
            have hleft : N = (2 * q ^ (4 * α + 1)) * (P₁ ^ 2 * R) := by
              dsimp only [N]
              rw [hP₀_eq, he'_eq, show 4 * α + 1 = 2 * e + 1 by omega, pow_add, pow_mul]
              ring
            have hright : N = (2 * q ^ (4 * α + 1)) * m' ^ 2 := by
              rw [hN_eq]
            exact Nat.eq_of_mul_eq_mul_left (by positivity) (hleft.symm.trans hright)
          have hP₁_zmod : (P₁ : ZMod q) ≠ 0 := by
            intro h0
            exact hq_ndvd_P₁ ((ZMod.natCast_eq_zero_iff P₁ q).mp h0)
          have h3j_sq : ((3 * j : ℤ) : ZMod q) =
              ((m' : ZMod q) * (P₁ : ZMod q)⁻¹) ^ 2 := by
            have hcast := congrArg (fun x : ℕ ↦ (x : ZMod q)) hcancel
            have hR_zmod :
                (R : ZMod q) = ((3 * (q : ℤ) * n + 3 * j + (q : ℤ) : ℤ) : ZMod q) := by
              rw [← Int.cast_natCast, hR_eq]
            push_cast at hcast
            rw [hR_zmod] at hcast
            push_cast at hcast
            have hq0 : (q : ZMod q) = 0 := ZMod.natCast_self q
            rw [hq0] at hcast
            simp only [mul_zero, zero_mul, zero_add, add_zero] at hcast
            calc ((3 * j : ℤ) : ZMod q)
                = (3 : ZMod q) * (j : ZMod q) := by push_cast; rfl
              _ = (P₁ : ZMod q) ^ 2 * ((3 : ZMod q) * (j : ZMod q)) * ((P₁ : ZMod q)⁻¹) ^ 2 := by
                  rw [mul_comm ((P₁ : ZMod q) ^ 2), mul_assoc, ← mul_pow,
                    mul_inv_cancel₀ hP₁_zmod, one_pow, mul_one]
              _ = (m' : ZMod q) ^ 2 * ((P₁ : ZMod q)⁻¹) ^ 2 := by rw [hcast]
              _ = ((m' : ZMod q) * (P₁ : ZMod q)⁻¹) ^ 2 := by ring
          have h3j_ne0 : ((3 * j : ℤ) : ZMod q) ≠ 0 := by
            rw [Int.cast_mul, Int.cast_ofNat]
            refine mul_ne_zero ?_ ?_
            · intro h0
              have hd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h0)
              have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd3; omega
            · intro h0
              exact hj ((ZMod.intCast_zmod_eq_zero_iff_dvd j q).mp h0)
          have hleg1 : @legendreSym q ⟨hq⟩ (3 * j) = 1 :=
            (legendreSym.eq_one_iff q h3j_ne0).mpr ⟨(m' : ZMod q) * (P₁ : ZMod q)⁻¹, by
              rw [sq] at h3j_sq; exact h3j_sq⟩
          rw [hleg1] at hleg
          norm_num at hleg
      obtain ⟨t, ht⟩ := heven_A
      omega
    · rw [eoACoeff_eq_zero_of_emod_twelve_ne_two hN12]

/-- **Theorem 1.1** (`\label{thm-EO-bar-mod4-0}`, `main.tex` lines 187–197), natural-number
formulation: for all $k, n \in \mathbb{N}$, primes $p_1, \dots, p_{k+1} \ge 5$, and
$j \in \mathbb{N}$ with $p_{k+1} \nmid j$, if either $p_{k+1} \not\equiv 7, 13 \pmod{24}$ or
$\left(\frac{3j}{p_{k+1}}\right) = -1$, then
$$\overline{\mathcal{EO}}\!\left(p_1^2 \cdots p_{k+1}^2 n +
  \frac{p_1^2 \cdots p_k^2 p_{k+1}(3j + p_{k+1}) - 1}{3}\right) \equiv 0 \pmod 4.$$ -/
theorem eoBarCount_progression_mod_four_eq_zero (k n j : ℕ) (p : Fin (k + 1) → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i) (hj : ¬ p (Fin.last k) ∣ j)
    (hcond : ¬ (p (Fin.last k) % 24 = 7 ∨ p (Fin.last k) % 24 = 13) ∨
      @legendreSym (p (Fin.last k)) ⟨(hp (Fin.last k)).1⟩ (3 * (j : ℤ)) = -1) :
    eoBarCount
      ((∏ i : Fin (k + 1), p i ^ 2) * n +
        ((∏ i : Fin k, p i.castSucc ^ 2) * p (Fin.last k) * (3 * j + p (Fin.last k)) - 1) / 3)
      % 4 = 0 := by
  have hj_int : ¬ ((p (Fin.last k) : ℤ) ∣ (j : ℤ)) := fun h ↦ hj (Int.ofNat_dvd.mp h)
  have h := eoBarInt_progression_mod_four_eq_zero k (n : ℤ) (j : ℤ) p hp hj_int hcond
  have h1 : 1 ≤ (∏ i : Fin k, p i.castSucc ^ 2) * p (Fin.last k) *
      (3 * j + p (Fin.last k)) := by
    have : 0 < ∏ i : Fin k, p i.castSucc ^ 2 :=
      Finset.prod_pos fun i _ ↦ pow_pos (hp i.castSucc).1.pos 2
    have : 0 < p (Fin.last k) := (hp (Fin.last k)).1.pos
    have : 0 < 3 * j + p (Fin.last k) := by omega
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcast :
      (∏ i : Fin (k + 1), (p i : ℤ) ^ 2) * (n : ℤ) +
        ((∏ i : Fin k, (p i.castSucc : ℤ) ^ 2) * (p (Fin.last k) : ℤ) *
          (3 * (j : ℤ) + (p (Fin.last k) : ℤ)) - 1) / 3 =
      (((∏ i : Fin (k + 1), p i ^ 2) * n +
        ((∏ i : Fin k, p i.castSucc ^ 2) * p (Fin.last k) *
          (3 * j + p (Fin.last k)) - 1) / 3 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Int.natCast_ediv, Nat.cast_sub h1]
    push_cast; rfl
  rw [hcast, eoBarInt_natCast] at h
  exact_mod_cast h

/-! ### Example 1.2 (`main.tex` lines 199–212) -/

/-- **Example 1.2(a)**: $\overline{\mathcal{EO}}(25n + 3) \equiv 0 \pmod 4$ for all
$n \in \mathbb{N}$. -/
theorem eoBarCount_twentyFive_mul_add_three_mod_four (n : ℕ) :
    eoBarCount (25 * n + 3) % 4 = 0 := by
  have h := eoBarInt_progression_mod_four_eq_zero 0 (n : ℤ) (-1) ![5]
    (fun i ↦ by fin_cases i; exact ⟨by decide, by decide⟩)
    (by decide) (Or.inl (by decide))
  have harg :
      (∏ i : Fin 1, ((![5] : Fin 1 → ℕ) i : ℤ) ^ 2) * (n : ℤ) +
        ((∏ i : Fin 0, ((![5] : Fin 1 → ℕ) i.castSucc : ℤ) ^ 2) *
          ((![5] : Fin 1 → ℕ) (Fin.last 0) : ℤ) *
          (3 * (-1 : ℤ) + ((![5] : Fin 1 → ℕ) (Fin.last 0) : ℤ)) - 1) / 3 =
      ((25 * n + 3 : ℕ) : ℤ) := by
    simp
  rw [harg, eoBarInt_natCast] at h
  exact_mod_cast h

/-- **Example 1.2(b)**: $\overline{\mathcal{EO}}(25n + 13) \equiv 0 \pmod 4$ for all
$n \in \mathbb{N}$. -/
theorem eoBarCount_twentyFive_mul_add_thirteen_mod_four (n : ℕ) :
    eoBarCount (25 * n + 13) % 4 = 0 := by
  have h := eoBarCount_progression_mod_four_eq_zero 0 n 1 ![5]
    (fun i ↦ by fin_cases i; exact ⟨by decide, by decide⟩)
    (by decide) (Or.inl (by decide))
  simpa using h

/-- **Example 1.2(c)**: $\overline{\mathcal{EO}}(25n + 18) \equiv 0 \pmod 4$ for all
$n \in \mathbb{N}$. -/
theorem eoBarCount_twentyFive_mul_add_eighteen_mod_four (n : ℕ) :
    eoBarCount (25 * n + 18) % 4 = 0 := by
  have h := eoBarCount_progression_mod_four_eq_zero 0 n 2 ![5]
    (fun i ↦ by fin_cases i; exact ⟨by decide, by decide⟩)
    (by decide) (Or.inl (by decide))
  simpa using h

/-- **Example 1.2(d)**: $\overline{\mathcal{EO}}(25n + 23) \equiv 0 \pmod 4$ for all
$n \in \mathbb{N}$. -/
theorem eoBarCount_twentyFive_mul_add_twentyThree_mod_four (n : ℕ) :
    eoBarCount (25 * n + 23) % 4 = 0 := by
  have h := eoBarCount_progression_mod_four_eq_zero 0 n 3 ![5]
    (fun i ↦ by fin_cases i; exact ⟨by decide, by decide⟩)
    (by decide) (Or.inl (by decide))
  simpa using h

/-- **Example 1.2(e)**: $\overline{\mathcal{EO}}(49n + 23) \equiv 0 \pmod 4$ for all
$n \in \mathbb{N}$. -/
theorem eoBarCount_fortyNine_mul_add_twentyThree_mod_four (n : ℕ) :
    eoBarCount (49 * n + 23) % 4 = 0 := by
  have h := eoBarCount_progression_mod_four_eq_zero 0 n 1 ![7]
    (fun i ↦ by fin_cases i; exact ⟨by decide, by decide⟩)
    (by decide) (Or.inr (by decide))
  simpa using h

/-- **Example 1.2(f)**: $\overline{\mathcal{EO}}(49n + 30) \equiv 0 \pmod 4$ for all
$n \in \mathbb{N}$. -/
theorem eoBarCount_fortyNine_mul_add_thirty_mod_four (n : ℕ) :
    eoBarCount (49 * n + 30) % 4 = 0 := by
  have h := eoBarCount_progression_mod_four_eq_zero 0 n 2 ![7]
    (fun i ↦ by fin_cases i; exact ⟨by decide, by decide⟩)
    (by decide) (Or.inr (by decide))
  simpa using h

/-- **Example 1.2(g)**: $\overline{\mathcal{EO}}(49n + 44) \equiv 0 \pmod 4$ for all
$n \in \mathbb{N}$. -/
theorem eoBarCount_fortyNine_mul_add_fortyFour_mod_four (n : ℕ) :
    eoBarCount (49 * n + 44) % 4 = 0 := by
  have h := eoBarCount_progression_mod_four_eq_zero 0 n 4 ![7]
    (fun i ↦ by fin_cases i; exact ⟨by decide, by decide⟩)
    (by decide) (Or.inr (by decide))
  simpa using h

end TheoremOneOne

/-! ### Lemma 4.3 and Theorem 1.3 -/

section AsymptoticDensity

private lemma card_eoBarCount_odd_le_nat_sqrt (N : ℕ) :
    ((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 2 = 1)).card ≤ Nat.sqrt (6 * N + 1) := by
  have hsub :
      ((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 2 = 1)).card ≤
        ((Finset.Icc 1 (Nat.sqrt (6 * N + 1))).card) := by
    refine Finset.card_le_card_of_injOn (fun n ↦ Nat.sqrt (6 * (n / 2) + 1)) ?_ ?_
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨_, hnN⟩, hodd⟩ := hn
      have hn_even : n % 2 = 0 := by
        by_contra hne
        obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        rw [eoBarCount_odd] at hodd
        simp at hodd
      have hk_le : n / 2 ≤ N := by omega
      have h1 : 1 ≤ Nat.sqrt (6 * (n / 2) + 1) :=
        Nat.le_sqrt.mpr (by omega)
      have h2 : Nat.sqrt (6 * (n / 2) + 1) ≤ Nat.sqrt (6 * N + 1) :=
        Nat.sqrt_le_sqrt (by omega)
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      dsimp only at heq
      have hev₁ : n₁ % 2 = 0 := by
        by_contra hne
        obtain ⟨k, rfl⟩ : ∃ k, n₁ = 2 * k + 1 := ⟨n₁ / 2, by omega⟩
        rw [eoBarCount_odd] at hn₁; simp at hn₁
      have hev₂ : n₂ % 2 = 0 := by
        by_contra hne
        obtain ⟨k, rfl⟩ : ∃ k, n₂ = 2 * k + 1 := ⟨n₂ / 2, by omega⟩
        rw [eoBarCount_odd] at hn₂; simp at hn₂
      have hmod₁ : eoACoeff (12 * (n₁ / 2) + 2) % 2 = 1 := by
        have h1 := eoBarCount_modEq_eoACoeff n₁
        rw [show 6 * n₁ + 2 = 12 * (n₁ / 2) + 2 by omega] at h1
        rw [Nat.ModEq] at h1; omega
      have hmod₂ : eoACoeff (12 * (n₂ / 2) + 2) % 2 = 1 := by
        have h2 := eoBarCount_modEq_eoACoeff n₂
        rw [show 6 * n₂ + 2 = 12 * (n₂ / 2) + 2 by omega] at h2
        rw [Nat.ModEq] at h2; omega
      obtain ⟨m₁, _, hm₁⟩ := (odd_eoACoeff_iff (by omega : (12 * (n₁ / 2) + 2) % 12 = 2)).mp
        (Nat.odd_iff.mpr hmod₁)
      obtain ⟨m₂, _, hm₂⟩ := (odd_eoACoeff_iff (by omega : (12 * (n₂ / 2) + 2) % 12 = 2)).mp
        (Nat.odd_iff.mpr hmod₂)
      have hsq₁ : 6 * (n₁ / 2) + 1 = m₁ * m₁ := by linarith [show m₁ ^ 2 = m₁ * m₁ by ring]
      have hsq₂ : 6 * (n₂ / 2) + 1 = m₂ * m₂ := by linarith [show m₂ ^ 2 = m₂ * m₂ by ring]
      rw [hsq₁, Nat.sqrt_eq, hsq₂, Nat.sqrt_eq] at heq
      subst heq
      omega
  simpa using hsub

/-- **Lemma 4.3(i)** (`\label{lem-limit}`, `main.tex` line 526): for every $N \in \mathbb{N}$,
$$\#\{n \le N : \overline{\mathcal{EO}}(n) \equiv 1 \pmod 2\} \le \sqrt{6N + 1}.$$ -/
theorem card_eoBarCount_odd_le_sqrt (N : ℕ) :
    (((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 2 = 1)).card : ℝ) ≤
      Real.sqrt (6 * (N : ℝ) + 1) := by
  have h1 : (((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 2 = 1)).card : ℝ) ≤
      (Nat.sqrt (6 * N + 1) : ℝ) := by
    exact_mod_cast card_eoBarCount_odd_le_nat_sqrt N
  have h2 : (Nat.sqrt (6 * N + 1) : ℝ) ≤ Real.sqrt (6 * (N : ℝ) + 1) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    have hsq : Nat.sqrt (6 * N + 1) ^ 2 ≤ 6 * N + 1 := by
      simpa only [sq] using Nat.sqrt_le (6 * N + 1)
    exact_mod_cast hsq
  exact h1.trans h2

private lemma card_eoBarCount_mod_four_eq_two_le_apPrimePowerCount (N : ℕ) :
    ((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 4 = 2)).card ≤ apPrimePowerCount 6 1 N := by
  rw [apPrimePowerCount_def]
  refine Finset.card_le_card_of_injOn (fun n ↦ n / 2) ?_ ?_
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨_, hnN⟩, hmod4⟩ := hn
    have hn_even : n % 2 = 0 := by
      by_contra hne
      obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      rw [eoBarCount_odd] at hmod4; simp at hmod4
    have hA : eoACoeff (12 * (n / 2) + 2) % 4 = 2 := by
      have h1 := eoBarCount_modEq_eoACoeff n
      rw [show 6 * n + 2 = 12 * (n / 2) + 2 by omega] at h1
      rw [Nat.ModEq] at h1; omega
    obtain ⟨p, m, α, hp, _, hm6p, heq⟩ :=
      (eoACoeff_mod_four_eq_two_iff (by omega : (12 * (n / 2) + 2) % 12 = 2)).mp hA
    have hpm : ¬ p ∣ m :=
      hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_mul_left_right hm6p).symm
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by dsimp only; omega⟩, ⟨m, p, α, hp, hpm, ?_⟩⟩)
    have : 2 * (6 * (n / 2) + 1) = 2 * (m ^ 2 * p ^ (4 * α + 1)) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) this
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
    dsimp only at heq
    have hev₁ : n₁ % 2 = 0 := by
      by_contra hne
      obtain ⟨k, rfl⟩ : ∃ k, n₁ = 2 * k + 1 := ⟨n₁ / 2, by omega⟩
      rw [eoBarCount_odd] at hn₁; simp at hn₁
    have hev₂ : n₂ % 2 = 0 := by
      by_contra hne
      obtain ⟨k, rfl⟩ : ∃ k, n₂ = 2 * k + 1 := ⟨n₂ / 2, by omega⟩
      rw [eoBarCount_odd] at hn₂; simp at hn₂
    omega

/-- **Lemma 4.3(ii)** (`\label{lem-limit}`, `main.tex` lines 527–528): for every constant $c > 1$,
for all sufficiently large $N$,
$$\#\{n \le N : \overline{\mathcal{EO}}(n) \equiv 2 \pmod 4\} \le
  \frac{c \pi^2}{3} \frac{N}{\log N}.$$ -/
theorem eventually_card_eoBarCount_mod_four_eq_two_le {c : ℝ} (hc : 1 < c) :
    ∀ᶠ N : ℕ in atTop,
      (((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 4 = 2)).card : ℝ) ≤
        c * Real.pi ^ 2 / 3 * ((N : ℝ) / Real.log (N : ℝ)) := by
  refine (eventually_apPrimePowerCount_six_one_le hc).mono fun N hN ↦ ?_
  have hle : (((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 4 = 2)).card : ℝ) ≤
      (apPrimePowerCount 6 1 N : ℝ) := by
    exact_mod_cast card_eoBarCount_mod_four_eq_two_le_apPrimePowerCount N
  exact hle.trans hN

private lemma card_Icc_one_eoBarCount_mod_four_eq_zero_add (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n ↦ eoBarCount n % 4 = 0)).card +
      ((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 2 = 1)).card +
      ((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 4 = 2)).card = N + 1 := by
  have h0_eq :
      ((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 4 = 0)).card =
      ((Finset.Icc 1 N).filter (fun n ↦ eoBarCount n % 4 = 0)).card := by
    have hsplit : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.filter_insert]
    simp
  rw [← h0_eq]
  have hpart1 :
      ((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 4 = 0)).card +
        ((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 4 = 2)).card =
      ((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 2 = 0)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext n
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        have hlt : eoBarCount n % 4 < 4 := Nat.mod_lt _ (by decide)
        have : eoBarCount n % 4 = 0 ∨ eoBarCount n % 4 = 2 := by omega
        rcases this with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, h⟩
    · rw [Finset.disjoint_filter]
      intro _ _ h1 h2; omega
  have hpart2 :
      ((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 2 = 0)).card +
        ((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 2 = 1)).card = N + 1 := by
    have h := Finset.card_filter_add_card_filter_not
      (fun n ↦ eoBarCount n % 2 = 0) (s := Finset.Icc 0 N)
    have hneg :
        (Finset.Icc 0 N).filter (fun n ↦ ¬ eoBarCount n % 2 = 0) =
        (Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 2 = 1) := by
      ext n
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      have hlt : eoBarCount n % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    rw [hneg, Nat.card_Icc] at h
    simp only [tsub_zero] at h
    exact h
  linarith

private lemma tendsto_sqrt_six_mul_add_one_div :
    Tendsto (fun N : ℕ ↦ Real.sqrt (6 * (N : ℝ) + 1) / (N : ℝ)) atTop (𝓝 0) := by
  have h_rpow : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have h_nat : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    h_rpow.comp tendsto_natCast_atTop_atTop
  have h_mul : Tendsto (fun N : ℕ ↦ Real.sqrt 7 * (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using h_nat.const_mul (Real.sqrt 7)
  refine squeeze_zero_norm' ?_ h_mul
  refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_of_nonneg (by positivity)]
  have h61 : Real.sqrt (6 * (N : ℝ) + 1) ≤ Real.sqrt 7 * Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN])
  have hsq : Real.sqrt (N : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_sub hNp]
    norm_num
  calc Real.sqrt (6 * (N : ℝ) + 1) / (N : ℝ)
      ≤ (Real.sqrt 7 * Real.sqrt (N : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right h61 hNp.le
    _ = Real.sqrt 7 * (Real.sqrt (N : ℝ) / (N : ℝ)) := by ring
    _ = Real.sqrt 7 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hsq]

private lemma tendsto_const_div_log_nat :
    Tendsto (fun N : ℕ ↦ (2 * Real.pi ^ 2 / 3) / Real.log (N : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop hlog

/-- **Theorem 1.3** (`\label{thm-lim-mod4-0}`, `main.tex` lines 218–222), over $1 \le n \le N$:
$$\lim_{N \to \infty} \frac{\#\{1 \le n \le N : \overline{\mathcal{EO}}(n) \equiv 0 \pmod 4\}}{N}
  = 1.$$ -/
theorem tendsto_card_Icc_one_eoBarCount_mod_four_eq_zero_div :
    Tendsto (fun N : ℕ ↦
      (((Finset.Icc 1 N).filter (fun n ↦ eoBarCount n % 4 = 0)).card : ℝ) / (N : ℝ))
      atTop (𝓝 1) := by
  have h_lower : ∀ᶠ N : ℕ in atTop,
      1 - (Real.sqrt (6 * (N : ℝ) + 1) / (N : ℝ) +
        (2 * Real.pi ^ 2 / 3) / Real.log (N : ℝ)) ≤
      (((Finset.Icc 1 N).filter (fun n ↦ eoBarCount n % 4 = 0)).card : ℝ) / (N : ℝ) := by
    refine ((eventually_card_eoBarCount_mod_four_eq_two_le (by norm_num : (1 : ℝ) < 2)).and
      (eventually_atTop.mpr ⟨2, fun _ h ↦ h⟩)).mono fun N ⟨h2, hN2⟩ ↦ ?_
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have h1 := card_eoBarCount_odd_le_sqrt N
    have htot :
        (((Finset.Icc 1 N).filter (fun n ↦ eoBarCount n % 4 = 0)).card : ℝ) +
          (((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 2 = 1)).card : ℝ) +
          (((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 4 = 2)).card : ℝ) = (N : ℝ) + 1 := by
      exact_mod_cast card_Icc_one_eoBarCount_mod_four_eq_zero_add N
    have hdiv2 :
        (2 * Real.pi ^ 2 / 3 * ((N : ℝ) / Real.log (N : ℝ))) / (N : ℝ) =
        (2 * Real.pi ^ 2 / 3) / Real.log (N : ℝ) := by
      field_simp [hNp.ne', hlogN.ne']
    have h_num :
        (N : ℝ) - (Real.sqrt (6 * (N : ℝ) + 1) +
          2 * Real.pi ^ 2 / 3 * ((N : ℝ) / Real.log (N : ℝ))) ≤
        (((Finset.Icc 1 N).filter (fun n ↦ eoBarCount n % 4 = 0)).card : ℝ) := by
      linarith
    calc 1 - (Real.sqrt (6 * (N : ℝ) + 1) / (N : ℝ) +
            (2 * Real.pi ^ 2 / 3) / Real.log (N : ℝ))
        = ((N : ℝ) - (Real.sqrt (6 * (N : ℝ) + 1) +
            2 * Real.pi ^ 2 / 3 * ((N : ℝ) / Real.log (N : ℝ)))) / (N : ℝ) := by
          rw [← hdiv2]; field_simp [hNp.ne']
      _ ≤ (((Finset.Icc 1 N).filter (fun n ↦ eoBarCount n % 4 = 0)).card : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right h_num hNp.le
  have h_upper : ∀ᶠ N : ℕ in atTop,
      (((Finset.Icc 1 N).filter (fun n ↦ eoBarCount n % 4 = 0)).card : ℝ) / (N : ℝ) ≤ 1 := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hcard : (((Finset.Icc 1 N).filter (fun n ↦ eoBarCount n % 4 = 0)).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega)
    exact (div_le_one hNp).mpr hcard
  have h_lim_lower :
      Tendsto (fun N : ℕ ↦
        1 - (Real.sqrt (6 * (N : ℝ) + 1) / (N : ℝ) +
          (2 * Real.pi ^ 2 / 3) / Real.log (N : ℝ)))
        atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_sqrt_six_mul_add_one_div.add tendsto_const_div_log_nat)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lim_lower tendsto_const_nhds h_lower h_upper

/-- **Theorem 1.3** (`\label{thm-lim-mod4-0}`, `main.tex` lines 218–222), over $0 \le n \le N$:
$$\lim_{N \to \infty} \frac{\#\{0 \le n \le N : \overline{\mathcal{EO}}(n) \equiv 0 \pmod 4\}}{N}
  = 1.$$ -/
theorem tendsto_card_eoBarCount_mod_four_eq_zero_div :
    Tendsto (fun N : ℕ ↦
      (((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 4 = 0)).card : ℝ) / (N : ℝ))
      atTop (𝓝 1) := by
  refine Filter.Tendsto.congr (fun N ↦ ?_) tendsto_card_Icc_one_eoBarCount_mod_four_eq_zero_div
  have hcard :
      ((Finset.Icc 0 N).filter (fun n ↦ eoBarCount n % 4 = 0)).card =
      ((Finset.Icc 1 N).filter (fun n ↦ eoBarCount n % 4 = 0)).card := by
    have hsplit : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.filter_insert]
    simp
  rw [hcard]

end AsymptoticDensity

end Papers.arxiv_2110_12682
