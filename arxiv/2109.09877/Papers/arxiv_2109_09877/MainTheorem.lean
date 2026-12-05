module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guo-Shuai Mao, Zhi-Wei Sun, "Proof of a
   conjectural supercongruence modulo $p^5$", arXiv:2109.09877,
   https://arxiv.org/abs/2109.09877. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09877.QuadraticKernelSums
public import Papers.arxiv_2109_09877.WZCongruences

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Lemma 3.9 and Theorem 1.1: Supercongruence Modulo $p^5$

This module completes the formalization of Guo-Shuai Mao and Zhi-Wei Sun,
*Proof of a conjectural supercongruence modulo $p^5$* (`arXiv:2109.09877v1`), in Lean with
standard axioms:

1. **Repaired Lemma 3.9 (`sum_wzG_half_succ_modEq`)**: combines the modulo-$p^5$
   kernel reduction (`sum_wzG_half_succ_modEq_kernel_expansion`), the seven kernel-sum evaluations
   of Lemmas 3.2–3.8 (`sum_kernel_modEq_cube` through
   `sum_kernel_mul_altHarmonicSum_two_modEq`), the central-binomial prefactor simplification
   (`wzG_prefactor_mul_congr_modEq`, `wzG_prefactor_mul_modEq`), and $4^{p-1} = (1 + p q_p(2))^2$
   to establish
   $$\sum_{k=1}^{(p-1)/2} G\!\left(\frac{p+1}{2}, k\right)
     \equiv (-1)^{(p-1)/2} p^2 \left(q_p(2) - p\, q_p(2)^2 + p^2 q_p(2)^3
       + \frac{7}{8} p^2 B_{p-3}\right) \pmod{p^5}$$
   for every prime $p > 3$ (correcting the printed typographical exponent $p^3 B_{p-3}$ inside
   $p^2(\cdots)$ on line 487 of `main.tex`).
2. **Main Supercongruence (`sum_wzF_zero_half_modEq_pow_five`, `supercongruence_modEq_pow_five`,
   Theorem 1.1)**: substitutes Lemma 3.1
   (`wzF_half_pred_diag_modEq`) and repaired Lemma 3.9 (`sum_wzG_half_succ_modEq`) into the
   telescoping WZ identity (`sum_wzF_zero_half_odd`) to prove
   $$\sum_{n=0}^{(p-1)/2} \frac{6n + 1}{256^n} \binom{2n}{n}^3
     \equiv p (-1)^{(p-1)/2} + (-1)^{(p-1)/2} \frac{7}{24} p^4 B_{p-3} \pmod{p^5}$$
   for every prime $p > 3$.
3. **Van Hamme's Modulo-$p^4$ Congruence and Sun's Conjecture 22 at $m = 1$
   (`van_hamme_supercongruence_modEq_pow_four`, `sun_conj22_m_eq_one_modEq`)**: deduces Eq.
   `(1.1)` and the $m = 1$ case of Z.-W. Sun's Conjecture 22 directly from Theorem 1.1,
   together with concrete intended-domain instantiations at $p = 5$ and $p = 7$.

## Main declarations

- `Papers.arxiv_2109_09877.sum_wzG_half_succ_modEq`
- `Papers.arxiv_2109_09877.sum_wzF_zero_half_modEq_pow_five`
- `Papers.arxiv_2109_09877.supercongruence_modEq_pow_five`
- `Papers.arxiv_2109_09877.van_hamme_supercongruence_modEq_pow_four`
- `Papers.arxiv_2109_09877.sun_conj22_m_eq_one_modEq`
- `Papers.arxiv_2109_09877.theorem_1_1_instance_five`
- `Papers.arxiv_2109_09877.theorem_1_1_instance_seven`

## Source correspondence

- `main.tex`, Section 3, Lemma 3.9 (`\label{G13}`, lines 484–533):
  `sum_wzG_half_succ_modEq`.
- `main.tex`, Section 1 & Section 3, Theorem 1.1 (`\label{Thsun1}`, lines 147–151 & 536–540):
  `sum_wzF_zero_half_modEq_pow_five`,
  `supercongruence_modEq_pow_five`.
- `main.tex`, Section 1, Eq. `(1.1)` (`\label{p^4}`, lines 123–125)
  and Sun's Conjecture 22 at $m = 1$ (lines 139–145):
  `van_hamme_supercongruence_modEq_pow_four`, `sun_conj22_m_eq_one_modEq`.

## Formalization Notes

- In `arXiv:2109.09877v1`, Section 3, Lemma 3.9 (`\label{G13}`, `main.tex` line 487), the
  printed right-hand side writes $(-1)^{(p-1)/2} p^2 (q_p(2) - p q_p(2)^2 + p^2 q_p(2)^3 +
  \frac{7}{8} p^3 B_{p-3})$ modulo $p^5$; the exponent of $p$ on the Bernoulli term inside
  $p^2(\cdots)$ is $p^2$ (giving $\frac{7}{8} p^4 B_{p-3}$ overall), as derived on line 530 and
  used in the proof of Theorem 1.1 on line 538. `sum_wzG_half_succ_modEq` formalizes this
  repaired statement (paired with the $p = 5$ counterexample
  `not_sum_wzG_half_succ_modEq_printed_five` in `WZCongruences.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2109_09877

/-! ### Prime Integrality Helpers -/

private lemma five_le_of_three_lt_prime' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : 5 ≤ p := by
  have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide : ¬ Nat.Prime 4)
  omega

private lemma coprime_of_pos_lt_prime'' {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    k.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hkp)).symm

private lemma coprime_two_three_pow'' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (i j m : ℕ) :
    (2 ^ i * 3 ^ j).Coprime (p ^ m) :=
  (((coprime_of_pos_lt_prime'' hp (by decide) (by omega)).pow_left i).mul_left
    ((coprime_of_pos_lt_prime'' hp (by decide) hp3).pow_left j)).pow_right m

private lemma isModIntegral_div_two_three' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (m : ℕ)
    (a : ℤ) (i j : ℕ) {q : ℚ}
    (hq : q = (a : ℚ) / ((2 ^ i * 3 ^ j : ℕ) : ℚ) := by norm_num) :
    Rat.IsModIntegral (p ^ m) q :=
  ((Rat.isModIntegral_intCast (p ^ m) a).div_natCast
    (mul_ne_zero (pow_ne_zero i two_ne_zero) (pow_ne_zero j (by decide)))
    (coprime_two_three_pow'' hp hp3 i j m)).congr hq.symm

private lemma isModIntegral_frac'' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (a : ℤ) (i j : ℕ)
    {q : ℚ} (hq : q = (a : ℚ) / ((2 ^ i * 3 ^ j : ℕ) : ℚ) := by norm_num) :
    Rat.IsModIntegral p q := by
  simpa using isModIntegral_div_two_three' hp hp3 1 a i j hq

private lemma isModIntegral_fq2'' {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (m : ℕ) :
    Rat.IsModIntegral (p ^ m) (NumberTheory.fermatQuotientRat p 2) := by
  let : Fact p.Prime := ⟨hp⟩
  have hZMod : ((2 : ZMod p)) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one (by
    intro h0
    have hDvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
    have := Nat.le_of_dvd (by omega) hDvd
    omega)
  have hFermat : (p : ℤ) ∣ (2 : ℤ) ^ (p - 1) - 1 := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    push_cast
    rw [hZMod, sub_self]
  obtain ⟨q, hq⟩ := hFermat
  have hEq : NumberTheory.fermatQuotientRat p 2 = (q : ℚ) := by
    rw [NumberTheory.fermatQuotientRat_def]
    have hQCast : (((2 : ℤ) : ℚ) ^ (p - 1) - 1) = (p : ℚ) * (q : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) hq
      push_cast at this ⊢
      exact this
    rw [hQCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  rw [hEq]
  exact Rat.isModIntegral_intCast (p ^ m) q

private lemma isModIntegral_bernoulli_p3'' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.IsModIntegral p (bernoulli (p - 3)) :=
  have := five_le_of_three_lt_prime' hp hp3
  isModIntegral_bernoulli_of_lt hp (by omega)

private lemma four_pow_pred_eq_fermatQuotient {p : ℕ} (hp0 : p ≠ 0) :
    (4 : ℚ) ^ (p - 1) =
      1 + 2 * (p : ℚ) * NumberTheory.fermatQuotientRat p 2 +
        (p : ℚ) ^ 2 * NumberTheory.fermatQuotientRat p 2 ^ 2 := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  have h2 : (2 : ℚ) ^ (p - 1) = 1 + (p : ℚ) * NumberTheory.fermatQuotientRat p 2 := by
    rw [NumberTheory.fermatQuotientRat_def]
    push_cast
    field_simp [hpQ]
    ring
  rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul, h2]
  ring

/-! ### Repaired Lemma 3.9: Half-Interval Sum of $G((p + 1)/2, k)$ Modulo $p^5$ -/

/-- **Lemma 3.9** of Mao and Sun (`arXiv:2109.09877v1`, repaired Bernoulli
exponent): for every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} G\!\left(\frac{p+1}{2}, k\right)
  \equiv (-1)^{(p-1)/2} p^2 \left(q_p(2) - p\, q_p(2)^2 + p^2 q_p(2)^3
    + \frac{7}{8} p^2 B_{p-3}\right) \pmod{p^5}.$$ -/
theorem sum_wzG_half_succ_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 5)
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), wzG ((p + 1) / 2) k)
      ((-1 : ℚ) ^ ((p - 1) / 2) * (p : ℚ) ^ 2 *
        (NumberTheory.fermatQuotientRat p 2 -
          (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2 +
          (p : ℚ) ^ 2 * NumberTheory.fermatQuotientRat p 2 ^ 3 +
          (7 / 8 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 3))) := by
  set n : ℕ := (p - 1) / 2
  set q : ℚ := NumberTheory.fermatQuotientRat p 2
  set B : ℚ := bernoulli (p - 3)
  let Kern : ℕ → ℚ := fun k ↦
    ((p : ℚ) / 2 - (k : ℚ)) / (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ))
  have hSplit :
      (∑ k ∈ Finset.Icc 1 n,
        Kern k *
          (1 + (3 * (p : ℚ) / 2) * harmonic k - (p : ℚ) * harmonic (2 * k) +
            (9 * (p : ℚ) ^ 2 / 8) * harmonic k ^ 2 -
            (3 * (p : ℚ) ^ 2 / 2) * harmonic k * harmonic (2 * k) +
            ((p : ℚ) ^ 2 / 2) * harmonic (2 * k) ^ 2 -
            ((p : ℚ) ^ 2 / 2) * (altHarmonicSum [2] (2 * k) - altHarmonicSum [2] k / 4))) =
      (∑ k ∈ Finset.Icc 1 n, Kern k) +
        (3 * (p : ℚ) / 2) * (∑ k ∈ Finset.Icc 1 n, Kern k * harmonic k) -
        (p : ℚ) * (∑ k ∈ Finset.Icc 1 n, Kern k * harmonic (2 * k)) +
        (9 * (p : ℚ) ^ 2 / 8) * (∑ k ∈ Finset.Icc 1 n, Kern k * harmonic k ^ 2) -
        (3 * (p : ℚ) ^ 2 / 2) * (∑ k ∈ Finset.Icc 1 n, Kern k * (harmonic k * harmonic (2 * k))) +
        ((p : ℚ) ^ 2 / 2) * (∑ k ∈ Finset.Icc 1 n, Kern k * harmonic (2 * k) ^ 2) -
        ((p : ℚ) ^ 2 / 2) * (∑ k ∈ Finset.Icc 1 n, Kern k * altHarmonicSum [2] (2 * k)) +
        ((p : ℚ) ^ 2 / 8) * (∑ k ∈ Finset.Icc 1 n, Kern k * altHarmonicSum [2] k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hS0 : Rat.QModEq (p ^ 3) (∑ k ∈ Finset.Icc 1 n, Kern k)
      ((1 / 2 : ℚ) * q - ((p : ℚ) / 4) * q ^ 2 - 2 * (p : ℚ) * q +
        (1 / 6 : ℚ) * (p : ℚ) ^ 2 * q ^ 3 + 4 * (p : ℚ) ^ 2 * q +
        (p : ℚ) ^ 2 * q ^ 2 + (7 / 48 : ℚ) * (p : ℚ) ^ 2 * B) :=
    sum_kernel_modEq_cube hp hp3
  have hS1 : Rat.QModEq (p ^ 3) ((3 * (p : ℚ) / 2) * ∑ k ∈ Finset.Icc 1 n, Kern k * harmonic k)
      ((3 * (p : ℚ) / 2) * (2 * q - q ^ 2 - 6 * (p : ℚ) * q + 2 * (p : ℚ) * q ^ 2 +
        (p : ℚ) * q ^ 3 + (7 / 12 : ℚ) * (p : ℚ) * B)) := by
    have h1 : Rat.QModEq (p ^ 2) (∑ k ∈ Finset.Icc 1 n, Kern k * harmonic k)
        (2 * q - q ^ 2 - 6 * (p : ℚ) * q + 2 * (p : ℚ) * q ^ 2 +
          (p : ℚ) * q ^ 3 + (7 / 12 : ℚ) * (p : ℚ) * B) := by
      refine (sum_kernel_mul_harmonic_modEq_sq hp hp3).congr ?_ rfl
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Kern]
      rw [div_mul_eq_mul_div]
    have hLift := h1.mul_prime_pow_modulus (p := p) (k := 1) (m := 2) (by decide)
    rw [show 1 + 2 = 3 by rfl] at hLift
    exact (hLift.mul_left (isModIntegral_div_two_three' hp hp3 3 3 1 0 (q := 3 / 2))).congr
      (by ring) (by dsimp only [q, B]; ring)
  have hS2 : Rat.QModEq (p ^ 3) ((p : ℚ) * ∑ k ∈ Finset.Icc 1 n, Kern k * harmonic (2 * k))
      ((p : ℚ) * (q - (1 / 4 : ℚ) * q ^ 2 - 3 * (p : ℚ) * q +
        ((p : ℚ) / 2) * q ^ 2 + ((p : ℚ) / 4) * q ^ 3 + (13 / 32 : ℚ) * (p : ℚ) * B)) := by
    have h1 : Rat.QModEq (p ^ 2) (∑ k ∈ Finset.Icc 1 n, Kern k * harmonic (2 * k))
        (q - (1 / 4 : ℚ) * q ^ 2 - 3 * (p : ℚ) * q +
          ((p : ℚ) / 2) * q ^ 2 + ((p : ℚ) / 4) * q ^ 3 + (13 / 32 : ℚ) * (p : ℚ) * B) := by
      refine (sum_kernel_mul_harmonic_two_mul_modEq_sq hp hp3).congr ?_ rfl
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Kern]
      rw [div_mul_eq_mul_div]
    have hLift := h1.mul_prime_pow_modulus (p := p) (k := 1) (m := 2) (by decide)
    rw [show 1 + 2 = 3 by rfl, pow_one] at hLift
    exact hLift
  have hS3 : Rat.QModEq (p ^ 3)
      ((9 * (p : ℚ) ^ 2 / 8) * ∑ k ∈ Finset.Icc 1 n, Kern k * harmonic k ^ 2)
      ((9 * (p : ℚ) ^ 2 / 8) * (4 * q - 6 * q ^ 2 + 2 * q ^ 3 + (1 / 8 : ℚ) * B)) := by
    have h1 : Rat.QModEq (p ^ 1) (∑ k ∈ Finset.Icc 1 n, Kern k * harmonic k ^ 2)
        (4 * q - 6 * q ^ 2 + 2 * q ^ 3 + (1 / 8 : ℚ) * B) := by
      rw [pow_one]
      refine (sum_kernel_mul_harmonic_sq_modEq hp hp3).congr ?_ rfl
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Kern]
      rw [div_mul_eq_mul_div]
    have hLift := h1.mul_prime_pow_modulus (p := p) (k := 2) (m := 1) (le_refl 1)
    rw [show 2 + 1 = 3 by rfl] at hLift
    exact (hLift.mul_left (isModIntegral_div_two_three' hp hp3 3 9 3 0 (q := 9 / 8))).congr
      (by ring) (by dsimp only [q, B]; ring)
  have hS4 : Rat.QModEq (p ^ 3)
      ((3 * (p : ℚ) ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 n, Kern k * (harmonic k * harmonic (2 * k)))
      ((3 * (p : ℚ) ^ 2 / 2) * (2 * q - (5 / 2 : ℚ) * q ^ 2 + (1 / 2 : ℚ) * q ^ 3 +
        (5 / 16 : ℚ) * B)) := by
    have h1 : Rat.QModEq (p ^ 1) (∑ k ∈ Finset.Icc 1 n, Kern k * (harmonic k * harmonic (2 * k)))
        (2 * q - (5 / 2 : ℚ) * q ^ 2 + (1 / 2 : ℚ) * q ^ 3 + (5 / 16 : ℚ) * B) := by
      rw [pow_one]
      refine (sum_kernel_mul_harmonic_mul_harmonic_two_mul_modEq hp hp3).congr ?_ rfl
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Kern]
      rw [div_mul_eq_mul_div]
    have hLift := h1.mul_prime_pow_modulus (p := p) (k := 2) (m := 1) (le_refl 1)
    rw [show 2 + 1 = 3 by rfl] at hLift
    exact (hLift.mul_left (isModIntegral_div_two_three' hp hp3 3 3 1 0 (q := 3 / 2))).congr
      (by ring) (by dsimp only [q, B]; ring)
  have hS5 : Rat.QModEq (p ^ 3)
      (((p : ℚ) ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 n, Kern k * harmonic (2 * k) ^ 2)
      (((p : ℚ) ^ 2 / 2) * (q - q ^ 2 + (1 / 6 : ℚ) * q ^ 3 + (1 / 3 : ℚ) * B)) := by
    have h1 : Rat.QModEq (p ^ 1) (∑ k ∈ Finset.Icc 1 n, Kern k * harmonic (2 * k) ^ 2)
        (q - q ^ 2 + (1 / 6 : ℚ) * q ^ 3 + (1 / 3 : ℚ) * B) := by
      rw [pow_one]
      refine (sum_kernel_mul_harmonic_two_mul_sq_modEq hp hp3).congr ?_ rfl
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Kern]
      rw [div_mul_eq_mul_div]
    have hLift := h1.mul_prime_pow_modulus (p := p) (k := 2) (m := 1) (le_refl 1)
    rw [show 2 + 1 = 3 by rfl] at hLift
    exact (hLift.mul_left (isModIntegral_div_two_three' hp hp3 3 1 1 0 (q := 1 / 2))).congr
      (by ring) (by dsimp only [q, B]; ring)
  have hS6 : Rat.QModEq (p ^ 3)
      (((p : ℚ) ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 n, Kern k * altHarmonicSum [2] (2 * k))
      (((p : ℚ) ^ 2 / 2) * (q - (3 / 16 : ℚ) * B)) := by
    have h1 : Rat.QModEq (p ^ 1) (∑ k ∈ Finset.Icc 1 n, Kern k * altHarmonicSum [2] (2 * k))
        (q - (3 / 16 : ℚ) * B) := by
      rw [pow_one]
      refine (sum_kernel_mul_altHarmonicSum_two_two_mul_modEq hp hp3).congr ?_ rfl
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Kern]
      rw [div_mul_eq_mul_div]
    have hLift := h1.mul_prime_pow_modulus (p := p) (k := 2) (m := 1) (le_refl 1)
    rw [show 2 + 1 = 3 by rfl] at hLift
    exact (hLift.mul_left (isModIntegral_div_two_three' hp hp3 3 1 1 0 (q := 1 / 2))).congr
      (by ring) (by dsimp only [q, B]; ring)
  have hS7 : Rat.QModEq (p ^ 3)
      (((p : ℚ) ^ 2 / 8) * ∑ k ∈ Finset.Icc 1 n, Kern k * altHarmonicSum [2] k)
      (((p : ℚ) ^ 2 / 8) * (4 * q - (7 / 8 : ℚ) * B)) := by
    have h1 : Rat.QModEq (p ^ 1) (∑ k ∈ Finset.Icc 1 n, Kern k * altHarmonicSum [2] k)
        (4 * q - (7 / 8 : ℚ) * B) := by
      rw [pow_one]
      refine (sum_kernel_mul_altHarmonicSum_two_modEq hp hp3).congr ?_ rfl
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Kern]
      rw [div_mul_eq_mul_div]
    have hLift := h1.mul_prime_pow_modulus (p := p) (k := 2) (m := 1) (le_refl 1)
    rw [show 2 + 1 = 3 by rfl] at hLift
    exact (hLift.mul_left (isModIntegral_div_two_three' hp hp3 3 1 3 0 (q := 1 / 8))).congr
      (by ring) (by dsimp only [q, B]; ring)
  set S : ℚ :=
    (1 / 2 : ℚ) * q - (3 / 2 : ℚ) * (p : ℚ) * q ^ 2 + 3 * (p : ℚ) ^ 2 * q ^ 3 +
      (7 / 16 : ℚ) * (p : ℚ) ^ 2 * B
  have hInnerMod : Rat.QModEq (p ^ 3)
      (∑ k ∈ Finset.Icc 1 n,
        Kern k *
          (1 + (3 * (p : ℚ) / 2) * harmonic k - (p : ℚ) * harmonic (2 * k) +
            (9 * (p : ℚ) ^ 2 / 8) * harmonic k ^ 2 -
            (3 * (p : ℚ) ^ 2 / 2) * harmonic k * harmonic (2 * k) +
            ((p : ℚ) ^ 2 / 2) * harmonic (2 * k) ^ 2 -
            ((p : ℚ) ^ 2 / 2) * (altHarmonicSum [2] (2 * k) - altHarmonicSum [2] k / 4)))
      S := by
    rw [hSplit]
    exact (((((((hS0.add hS1).sub hS2).add hS3).sub hS4).add hS5).sub hS6).add hS7).congr
      rfl (by dsimp only [S]; ring)
  have hSIntP : Rat.IsModIntegral p S := by
    have hqP := isModIntegral_fq2'' hp (by omega) 1
    rw [pow_one] at hqP
    have hBP := isModIntegral_bernoulli_p3'' hp hp3
    have hpP := Rat.isModIntegral_natCast p p
    exact ((((isModIntegral_frac'' hp hp3 1 1 0).mul hqP).sub
      (((isModIntegral_frac'' hp hp3 3 1 0).mul hpP).mul (hqP.pow 2))).add
      (((Rat.isModIntegral_natCast p 3).mul (hpP.pow 2)).mul (hqP.pow 3))).add
      (((isModIntegral_frac'' hp hp3 7 4 0).mul (hpP.pow 2)).mul hBP)
  have hPref1 := wzG_prefactor_mul_congr_modEq hp hp3 hInnerMod
  have hPref2 := wzG_prefactor_mul_modEq hp hp3 hSIntP
  have hExp1 : Rat.QModEq (p ^ 5)
      (∑ k ∈ Finset.Icc 1 n, wzG ((p + 1) / 2) k)
      (2 * (-1 : ℚ) ^ n * (p : ℚ) ^ 2 * (4 : ℚ) ^ (p - 1) * S) :=
    ((sum_wzG_half_succ_modEq_kernel_expansion hp hp3).trans hPref1).trans hPref2
  set T : ℚ :=
    q - (p : ℚ) * q ^ 2 + (p : ℚ) ^ 2 * q ^ 3 + (7 / 8 : ℚ) * (p : ℚ) ^ 2 * B
  set rem : ℚ :=
    (9 : ℚ) * q ^ 4 + 6 * (p : ℚ) * q ^ 5 +
      (7 / 4 : ℚ) * q * B + (7 / 8 : ℚ) * (p : ℚ) * q ^ 2 * B
  have hqP := isModIntegral_fq2'' hp (by omega) 1
  rw [pow_one] at hqP
  have hBP := isModIntegral_bernoulli_p3'' hp hp3
  have hpP := Rat.isModIntegral_natCast p p
  have hRemInt : Rat.IsModIntegral p rem :=
    (((((Rat.isModIntegral_natCast p 9).mul (hqP.pow 4)).add
      (((Rat.isModIntegral_natCast p 6).mul hpP).mul (hqP.pow 5))).add
      (((isModIntegral_frac'' hp hp3 7 2 0).mul hqP).mul hBP)).add
      ((((isModIntegral_frac'' hp hp3 7 3 0).mul hpP).mul (hqP.pow 2)).mul hBP))
  have hPoly : 2 * (4 : ℚ) ^ (p - 1) * S = T + (p : ℚ) ^ 3 * rem := by
    rw [four_pow_pred_eq_fermatQuotient hp.ne_zero]
    dsimp only [S, T, rem, q, B]
    ring
  have hMod3 : Rat.QModEq (p ^ 3) (2 * (4 : ℚ) ^ (p - 1) * S) T :=
    ((Rat.QModEq.refl (p ^ 3) T).add
      (Rat.qModEq_mul_prime_pow_zero hRemInt (le_refl 3))).congr
      (by rw [hPoly]) (add_zero T)
  have hLift5 := (hMod3.mul_prime_pow_modulus (p := p) (k := 2) (m := 3) (by omega)).mul_left
    ((Rat.isModIntegral_one (p ^ (2 + 3))).neg.pow n)
  rw [show 2 + 3 = 5 by rfl] at hLift5
  exact hExp1.trans (hLift5.congr
    (by ring) (by dsimp only [n, T, q, B]; ring))

/-! ### Theorem 1.1 and Corollaries -/

private lemma finset_range_succ_eq_Icc_zero (m : ℕ) :
    Finset.range (m + 1) = Finset.Icc 0 m := by
  ext x
  simp

/-- Wilf–Zeilberger form of **Theorem 1.1** (`\label{Thsun1}`,
`main.tex` line 538): for every prime $p > 3$,
$$\sum_{n=0}^{(p-1)/2} F(n, 0)
  \equiv p (-1)^{(p-1)/2} + (-1)^{(p-1)/2} \frac{7}{24} p^4 B_{p-3} \pmod{p^5}.$$ -/
theorem sum_wzF_zero_half_modEq_pow_five {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 5)
      (∑ n ∈ Finset.range ((p - 1) / 2 + 1), wzF n 0)
      ((p : ℚ) * (-1 : ℚ) ^ ((p - 1) / 2) +
        (-1 : ℚ) ^ ((p - 1) / 2) * (7 / 24 : ℚ) * (p : ℚ) ^ 4 * bernoulli (p - 3)) := by
  rw [finset_range_succ_eq_Icc_zero, sum_wzF_zero_eq_diag_add_sum_wzG ((p - 1) / 2)]
  exact ((wzF_half_pred_diag_modEq hp hp3).add (sum_wzG_half_succ_modEq hp hp3)).congr
    (by
      have hHalf : (p - 1) / 2 + 1 = (p + 1) / 2 := by omega
      rw [hHalf])
    (by ring)

/-- **Theorem 1.1** of Mao and Sun (`arXiv:2109.09877v1`,
`main.tex` lines 147–151): for every prime $p > 3$,
$$\sum_{n=0}^{(p-1)/2} \frac{6n + 1}{256^n} \binom{2n}{n}^3
  \equiv p (-1)^{(p-1)/2} + (-1)^{(p-1)/2} \frac{7}{24} p^4 B_{p-3} \pmod{p^5}.$$ -/
theorem supercongruence_modEq_pow_five {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 5)
      (∑ n ∈ Finset.range ((p - 1) / 2 + 1),
        (((6 * n + 1 : ℕ) : ℚ) / (256 : ℚ) ^ n) * (((2 * n).choose n : ℕ) : ℚ) ^ 3)
      ((p : ℚ) * (-1 : ℚ) ^ ((p - 1) / 2) +
        (-1 : ℚ) ^ ((p - 1) / 2) * (7 / 24 : ℚ) * (p : ℚ) ^ 4 * bernoulli (p - 3)) := by
  have hSumEq :
      (∑ n ∈ Finset.range ((p - 1) / 2 + 1), wzF n 0) =
        ∑ n ∈ Finset.range ((p - 1) / 2 + 1),
          (((6 * n + 1 : ℕ) : ℚ) / (256 : ℚ) ^ n) * (((2 * n).choose n : ℕ) : ℚ) ^ 3 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [wzF_zero_right]
    push_cast
    rfl
  exact (sum_wzF_zero_half_modEq_pow_five hp hp3).congr hSumEq rfl

/-- Van Hamme's modulo-$p^4$ supercongruence (`arXiv:2109.09877v1`, Eq. `(1.1)`,
`main.tex` lines 123–125), obtained immediately by reducing Theorem 1.1 modulo $p^4$: for every
prime $p > 3$,
$$\sum_{n=0}^{(p-1)/2} \frac{6n + 1}{256^n} \binom{2n}{n}^3
  \equiv (-1)^{(p-1)/2} p \pmod{p^4}.$$ -/
theorem van_hamme_supercongruence_modEq_pow_four {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 4)
      (∑ n ∈ Finset.range ((p - 1) / 2 + 1),
        (((6 * n + 1 : ℕ) : ℚ) / (256 : ℚ) ^ n) * (((2 * n).choose n : ℕ) : ℚ) ^ 3)
      ((-1 : ℚ) ^ ((p - 1) / 2) * (p : ℚ)) := by
  have hMod4 := (supercongruence_modEq_pow_five hp hp3).of_dvd
    (Nat.pow_dvd_pow p (by decide : 4 ≤ 5))
  have hBInt : Rat.IsModIntegral p (bernoulli (p - 3)) := isModIntegral_bernoulli_p3'' hp hp3
  have hNegInt : Rat.IsModIntegral p ((-1 : ℚ) ^ ((p - 1) / 2)) :=
    (Rat.isModIntegral_one p).neg.pow ((p - 1) / 2)
  have hTailInt :
      Rat.IsModIntegral p ((-1 : ℚ) ^ ((p - 1) / 2) * (7 / 24 : ℚ) * bernoulli (p - 3)) :=
    (hNegInt.mul (isModIntegral_frac'' hp hp3 7 3 1)).mul hBInt
  have hZ := Rat.qModEq_mul_prime_pow_zero hTailInt (le_refl 4)
  exact hMod4.trans (((Rat.QModEq.refl (p ^ 4) ((-1 : ℚ) ^ ((p - 1) / 2) * (p : ℚ))).add hZ).congr
    (by ring) (add_zero _))

/-- Confirmation of Z.-W. Sun's Conjecture 22 (`arXiv:2109.09877v1`, `main.tex` lines 139–145) in
the case $m = 1$: for every prime $p > 3$,
$$\frac{16^{1 - 1}}{(p \cdot 1)^4 \binom{1 - 1}{(1 - 1)/2}^3}
  \left(\sum_{n=0}^{(p \cdot 1 - 1)/2} \frac{6n + 1}{256^n} \binom{2n}{n}^3
    - (-1)^{(p-1)/2} p \sum_{r=0}^{(1 - 1)/2} \frac{6r + 1}{256^r} \binom{2r}{r}^3\right)
  \equiv (-1)^{(p-1)/2} \frac{7}{24} B_{p-3} \pmod{p}.$$ -/
theorem sun_conj22_m_eq_one_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (((16 : ℚ) ^ (1 - 1 : ℕ) /
          (((p * 1 : ℕ) : ℚ) ^ 4 * (((1 - 1).choose ((1 - 1) / 2) : ℕ) : ℚ) ^ 3)) *
        ((∑ n ∈ Finset.range ((p * 1 - 1) / 2 + 1),
            (((6 * n + 1 : ℕ) : ℚ) / (256 : ℚ) ^ n) * (((2 * n).choose n : ℕ) : ℚ) ^ 3) -
          (-1 : ℚ) ^ ((p - 1) / 2) * (p : ℚ) *
            ∑ r ∈ Finset.range ((1 - 1) / 2 + 1),
              (((6 * r + 1 : ℕ) : ℚ) / (256 : ℚ) ^ r) * (((2 * r).choose r : ℕ) : ℚ) ^ 3))
      ((-1 : ℚ) ^ ((p - 1) / 2) * (7 / 24 : ℚ) * bernoulli (p - 3)) := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hM1 :
      (((16 : ℚ) ^ (1 - 1 : ℕ) /
          (((p * 1 : ℕ) : ℚ) ^ 4 * (((1 - 1).choose ((1 - 1) / 2) : ℕ) : ℚ) ^ 3)) *
        ((∑ n ∈ Finset.range ((p * 1 - 1) / 2 + 1),
            (((6 * n + 1 : ℕ) : ℚ) / (256 : ℚ) ^ n) * (((2 * n).choose n : ℕ) : ℚ) ^ 3) -
          (-1 : ℚ) ^ ((p - 1) / 2) * (p : ℚ) *
            ∑ r ∈ Finset.range ((1 - 1) / 2 + 1),
              (((6 * r + 1 : ℕ) : ℚ) / (256 : ℚ) ^ r) * (((2 * r).choose r : ℕ) : ℚ) ^ 3)) =
      ((∑ n ∈ Finset.range ((p - 1) / 2 + 1),
          (((6 * n + 1 : ℕ) : ℚ) / (256 : ℚ) ^ n) * (((2 * n).choose n : ℕ) : ℚ) ^ 3) -
        (p : ℚ) * (-1 : ℚ) ^ ((p - 1) / 2)) / (p : ℚ) ^ 4 := by
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.zero_div, Finset.range_one,
      Finset.sum_singleton, Nat.mul_zero, Nat.zero_add, Nat.choose_zero_right, Nat.cast_one,
      one_pow, div_one]
    field_simp [hpQ]
  rw [hM1]
  have hDiff : Rat.QModEq (p ^ 5)
      ((∑ n ∈ Finset.range ((p - 1) / 2 + 1),
          (((6 * n + 1 : ℕ) : ℚ) / (256 : ℚ) ^ n) * (((2 * n).choose n : ℕ) : ℚ) ^ 3) -
        (p : ℚ) * (-1 : ℚ) ^ ((p - 1) / 2))
      ((p : ℚ) ^ 4 * ((-1 : ℚ) ^ ((p - 1) / 2) * (7 / 24 : ℚ) * bernoulli (p - 3))) :=
    ((supercongruence_modEq_pow_five hp hp3).sub
      (Rat.QModEq.refl (p ^ 5) ((p : ℚ) * (-1 : ℚ) ^ ((p - 1) / 2)))).congr
      rfl (by ring)
  set D := (∑ n ∈ Finset.range ((p - 1) / 2 + 1),
      (((6 * n + 1 : ℕ) : ℚ) / (256 : ℚ) ^ n) * (((2 * n).choose n : ℕ) : ℚ) ^ 3) -
    (p : ℚ) * (-1 : ℚ) ^ ((p - 1) / 2)
  set C := (-1 : ℚ) ^ ((p - 1) / 2) * (7 / 24 : ℚ) * bernoulli (p - 3)
  set d := D - (p : ℚ) ^ 4 * C
  obtain ⟨k, hk⟩ := hDiff.2
  change d.num = ((p ^ 5 : ℕ) : ℤ) * k at hk
  have hNumQ : (d.num : ℚ) = (p : ℚ) ^ 5 * (k : ℚ) := by exact_mod_cast hk
  have hCop1 : d.den.Coprime p := hDiff.1.coprime_dvd_right (dvd_pow_self p (by decide : 5 ≠ 0))
  have hEq : D / (p : ℚ) ^ 4 - C = (((p : ℤ) * k : ℤ) : ℚ) / (d.den : ℚ) := by
    have hSub : D / (p : ℚ) ^ 4 - C = d / (p : ℚ) ^ 4 := by
      dsimp only [d]; field_simp [hpQ]
    set b : ℕ := d.den
    have hb : (d.den : ℚ) = (b : ℚ) := rfl
    clear_value d
    rw [hSub, ← Rat.num_div_den d, hNumQ, hb, div_div,
      show (b : ℚ) * (p : ℚ) ^ 4 = (p : ℚ) ^ 4 * (b : ℚ) by ring, ← div_div,
      show (p : ℚ) ^ 5 * (k : ℚ) = (p : ℚ) ^ 4 * ((p : ℚ) * (k : ℚ)) by ring,
      mul_div_cancel_left₀ _ (pow_ne_zero 4 hpQ)]
    push_cast
    rfl
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div d.den_ne_zero hCop1 hEq
  exact ⟨hPair.1, hPair.2 ⟨k, rfl⟩⟩

/-! ### Intended-Domain Non-Vacuity Instantiations ($p = 5$ and $p = 7$) -/

/-- Non-vacuity check on the intended prime domain at $p = 5$: confirms that `Nat.Prime 5` and
`3 < 5` hold and that Theorem 1.1 yields an explicit congruence modulo $5^5$. -/
theorem theorem_1_1_instance_five :
    Nat.Prime 5 ∧ 3 < 5 ∧
      Rat.QModEq (5 ^ 5)
        (∑ n ∈ Finset.range ((5 - 1) / 2 + 1),
          (((6 * n + 1 : ℕ) : ℚ) / (256 : ℚ) ^ n) * (((2 * n).choose n : ℕ) : ℚ) ^ 3)
        ((5 : ℚ) * (-1 : ℚ) ^ ((5 - 1) / 2) +
          (-1 : ℚ) ^ ((5 - 1) / 2) * (7 / 24 : ℚ) * (5 : ℚ) ^ 4 * bernoulli (5 - 3)) :=
  ⟨by decide, by decide, supercongruence_modEq_pow_five (by decide) (by decide)⟩

/-- Non-vacuity check on the intended prime domain at $p = 7$: confirms that `Nat.Prime 7` and
`3 < 7` hold and that Theorem 1.1 yields an explicit congruence modulo $7^5$. -/
theorem theorem_1_1_instance_seven :
    Nat.Prime 7 ∧ 3 < 7 ∧
      Rat.QModEq (7 ^ 5)
        (∑ n ∈ Finset.range ((7 - 1) / 2 + 1),
          (((6 * n + 1 : ℕ) : ℚ) / (256 : ℚ) ^ n) * (((2 * n).choose n : ℕ) : ℚ) ^ 3)
        ((7 : ℚ) * (-1 : ℚ) ^ ((7 - 1) / 2) +
          (-1 : ℚ) ^ ((7 - 1) / 2) * (7 / 24 : ℚ) * (7 : ℚ) ^ 4 * bernoulli (7 - 3)) :=
  ⟨by decide, by decide, supercongruence_modEq_pow_five (by decide) (by decide)⟩

end Papers.arxiv_2109_09877
