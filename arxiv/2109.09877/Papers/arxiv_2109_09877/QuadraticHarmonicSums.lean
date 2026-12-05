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

public import Papers.arxiv_2109_09877.HarmonicKernelSums

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Quadratic Harmonic Sums and Coupled Modulo-$p$ System

This module establishes the auxiliary harmonic and quadratic-harmonic division congruences modulo
$p$ and solves the coupled $2 \times 2$ modulo-$p$ linear system for
$\sum_{k=0}^{(p-3)/2} H_k^2 / (2k + 1)$ and $\sum_{k=1}^{(p-1)/2} H_k H_{2k} / k$ required in
Lemmas 3.5–3.8 of Guo-Shuai Mao and Zhi-Wei Sun, *Proof of a conjectural supercongruence modulo
$p^5$* (`arXiv:2109.09877v1`), proved under standard Lean axioms:

1. **Even-index squared and divided harmonic sums modulo $p$**
   (`sum_harmonic_two_mul_sq_div_modEq`, `sum_harmonic_two_mul_div_sq_modEq`,
   `sum_harmonic_two_mul_mul_sub_two_div_modEq`): evaluates $\sum_{k=1}^{(p-1)/2} H_{2k}^2 / k$,
   $\sum_{k=1}^{(p-1)/2} H_{2k} / k^2$, and $\sum_{k=1}^{(p-1)/2} H_{2k} H_{2k-2} / k$ modulo $p$.
2. **Half-interval divided and squared harmonic sums modulo $p$**
   (`sum_harmonic_div_sq_modEq`, `sum_harmonic_sq_div_modEq`): evaluates
   $\sum_{k=1}^{(p-1)/2} H_k / k^2$ and $\sum_{k=1}^{(p-1)/2} H_k^2 / k$ modulo $p$.
3. **Coupled $2 \times 2$ modulo-$p$ system** (`sum_harmonic_sq_div_two_mul_add_one_modEq`,
   `sum_harmonic_mul_two_mul_div_modEq`): combines half-interval reflection $k = (p - 1)/2 - j$
   with triangular summation by parts to evaluate $\sum_{k=0}^{(p-3)/2} H_k^2 / (2k + 1)$ and
   $\sum_{k=1}^{(p-1)/2} H_k H_{2k} / k$ modulo $p$.

## Main declarations

- `Papers.arxiv_2109_09877.sum_harmonic_two_mul_mul_sub_two_div_modEq`
- `Papers.arxiv_2109_09877.sum_harmonic_div_sq_modEq`
- `Papers.arxiv_2109_09877.sum_harmonic_sq_div_modEq`
- `Papers.arxiv_2109_09877.sum_harmonic_sq_div_two_mul_add_one_modEq`
- `Papers.arxiv_2109_09877.sum_harmonic_mul_two_mul_div_modEq`

## Source correspondence

- `main.tex`, Section 3, proof of Lemma 3.5 (`\label{Lemhk2}`,
  lines 391–408): `sum_harmonic_sq_div_two_mul_add_one_modEq`.
- `main.tex`, Section 3, proof of Lemma 3.6 (`\label{Lemhkh2k}`,
  lines 415–425): `sum_harmonic_two_mul_mul_sub_two_div_modEq`,
  `sum_harmonic_mul_two_mul_div_modEq`.
- `main.tex`, Section 3, proof of Lemma 3.7 (`\label{Lemh2k2}`,
  lines 440–447): `sum_harmonic_two_mul_div_sq_modEq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_09877

/-! ### Arithmetic, Reflection, and Integrality Helpers -/

private lemma five_le_prime_three_lt {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : 5 ≤ p := by
  have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide : ¬ Nat.Prime 4)
  omega

private lemma coprime_pos_lt_prime {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    k.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hkp)).symm

private lemma coprime_two_three_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (i j : ℕ) :
    (2 ^ i * 3 ^ j).Coprime p :=
  ((coprime_pos_lt_prime hp (by decide) (by omega)).pow_left i).mul_left
    ((coprime_pos_lt_prime hp (by decide) hp3).pow_left j)

private lemma isModIntegral_frac {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (a : ℤ) (i j : ℕ)
    (q : ℚ) (hq : q = (a : ℚ) / ((2 ^ i * 3 ^ j : ℕ) : ℚ) := by norm_num) :
    Rat.IsModIntegral p q :=
  ((Rat.isModIntegral_intCast p a).div_natCast
    (mul_ne_zero (pow_ne_zero i two_ne_zero) (pow_ne_zero j (by decide)))
    (coprime_two_three_p hp hp3 i j)).congr hq.symm

private lemma qModEq_cancel_two_three_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (b i j : ℕ)
    (hb : b = 2 ^ i * 3 ^ j := by norm_num) {x y : ℚ}
    (h : Rat.QModEq p ((b : ℚ) * x) ((b : ℚ) * y)) :
    Rat.QModEq p x y := by
  have hb0 : (b : ℚ) ≠ 0 := by
    subst hb; exact_mod_cast mul_ne_zero (pow_ne_zero i two_ne_zero) (pow_ne_zero j (by decide))
  have hInv := isModIntegral_frac hp hp3 1 i j ((1 : ℚ) / (b : ℚ)) (by subst hb; rfl)
  exact (h.mul_left hInv).congr (by field_simp [hb0]) (by field_simp [hb0])

private lemma qModEq_mul_int_p {p : ℕ} (c : ℤ) {x y : ℚ} (h : Rat.QModEq p x y) :
    Rat.QModEq p ((c : ℚ) * x) ((c : ℚ) * y) :=
  h.mul_left (Rat.isModIntegral_intCast p c)

private lemma isModIntegral_fq2 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.IsModIntegral p (NumberTheory.fermatQuotientRat p 2) := by
  let : Fact p.Prime := ⟨hp⟩
  have hMod := (NumberTheory.fermatQuotientRat_two_modEq_harmonic (by omega : 2 < p)).of_dvd
    (dvd_pow_self p two_ne_zero)
  have hHn := NumberTheory.isModIntegral_harmonic_of_lt hp (by omega : (p - 1) / 2 < p)
  exact hMod.isModIntegral_left
    (((isModIntegral_frac hp hp3 (-1) 1 0 (-(1 / 2))).mul hHn).add
      (((isModIntegral_frac hp hp3 1 3 0 (1 / 8)).mul (Rat.isModIntegral_natCast p p)).mul
        (hHn.pow 2)))

private lemma isModIntegral_bernoulli_p3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.IsModIntegral p (bernoulli (p - 3)) :=
  have := five_le_prime_three_lt hp hp3
  isModIntegral_bernoulli_of_lt hp (by omega)

private lemma isModIntegral_inv_lt_p {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    Rat.IsModIntegral p ((1 : ℚ) / (k : ℚ)) :=
  (Rat.isModIntegral_one p).div_natCast (by omega) (coprime_pos_lt_prime hp hk0 hkp)

private lemma isModIntegral_inv_odd_p {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hj1 : 1 ≤ j)
    (hjn : j ≤ (p - 1) / 2) :
    Rat.IsModIntegral p ((1 : ℚ) / (2 * (j : ℚ) - 1)) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  rw [show 2 * (j : ℚ) - 1 = ((2 * j - 1 : ℕ) : ℚ) by rw [Nat.cast_sub (by omega)]; push_cast; rfl]
  exact isModIntegral_inv_lt_p hp (by omega) (by omega)

private lemma two_mul_sub_one_ne_zero' {j : ℕ} (hj1 : 1 ≤ j) : 2 * (j : ℚ) - 1 ≠ 0 := by
  have : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj1
  linarith

private lemma qModEq_prime_inv_sub_pow' {p j : ℕ} (hp : p.Prime) (hj0 : 0 < j) (hjp : j < p)
    (m : ℕ) :
    Rat.QModEq p ((((p - j : ℕ) : ℚ) ^ m)⁻¹) ((-1 : ℚ) ^ m * (((j : ℚ) ^ m)⁻¹)) := by
  have hBase : Rat.QModEq p (((p - j : ℕ) : ℚ)⁻¹) (-((j : ℚ)⁻¹)) := by
    set D : ℕ := (p - j) * j
    have hDiff : (((p - j : ℕ) : ℚ)⁻¹) - (-((j : ℚ)⁻¹)) = ((p : ℤ) : ℚ) / (D : ℚ) := by
      have hpjQ : ((p - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsum : ((p - j : ℕ) : ℚ) + (j : ℚ) = (p : ℚ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : j ≤ p)
      dsimp only [D]; push_cast; field_simp [hpjQ, hjQ]; linear_combination hsum
    have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div (mul_ne_zero (by omega) (by omega))
      ((coprime_pos_lt_prime hp (by omega) (by omega)).mul_left
        (coprime_pos_lt_prime hp hj0 hjp)) hDiff
    exact ⟨hPair.1, hPair.2 (dvd_refl _)⟩
  have hIntL : Rat.IsModIntegral p (((p - j : ℕ) : ℚ)⁻¹) :=
    (isModIntegral_inv_lt_p hp (by omega) (by omega)).congr (one_div _)
  exact (hBase.pow hIntL m).congr (inv_pow _ m) (by rw [neg_eq_neg_one_mul, mul_pow, inv_pow])

private lemma sum_Icc_reindex_half' {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ k ∈ Finset.Icc 1 n, f k) = ∑ j ∈ Finset.Icc 1 n, f (n + 1 - j) :=
  Finset.sum_bij (fun k _ ↦ n + 1 - k)
    (fun k hk ↦ by have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun a ha b hb hab ↦ by
      have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
    (fun j hj ↦ by
      have := Finset.mem_Icc.mp hj
      exact ⟨n + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun k hk ↦ by have := Finset.mem_Icc.mp hk; rw [show n + 1 - (n + 1 - k) = k by omega])

private lemma Icc_succ_right' {a n : ℕ} (han : a ≤ n + 1) :
    Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma sum_Icc_one_eq_sum_range' (n : ℕ) (f : ℕ → ℚ) :
    (∑ k ∈ Finset.Icc 1 n, f k) = ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Icc_succ_right' (by omega), Finset.sum_insert (by simp), Finset.sum_range_succ, ih,
      add_comm]

private lemma altHarmonicSum_natCast_singleton' {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    altHarmonicSum [(m : ℤ)] n = ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) ^ m)⁻¹ := by
  rw [altHarmonicSum_singleton, Int.sign_eq_one_of_pos (Nat.cast_pos.mpr hm), Int.natAbs_natCast]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [one_div]

/-! ### Base Modulo-$p$ Congruences for Harmonic and Alternating Sums -/

private lemma harmonic_half_modEq_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (harmonic ((p - 1) / 2)) (-2 * NumberTheory.fermatQuotientRat p 2) := by
  have h3 := (altHarmonicSum_singleton_half_prime_one hp hp3).of_dvd
    (Nat.pow_dvd_pow p (by decide : 1 ≤ 3))
  rw [pow_one, altHarmonicSum_one_eq_harmonic] at h3
  set q := NumberTheory.fermatQuotientRat p 2
  set r := q ^ 2 - (2 / 3 : ℚ) * (p : ℚ) * q ^ 3 - (7 / 12 : ℚ) * (p : ℚ) * bernoulli (p - 3)
  have hrInt : Rat.IsModIntegral p r :=
    (((isModIntegral_fq2 hp hp3).pow 2).sub
      (((isModIntegral_frac hp hp3 2 0 1 (2 / 3)).mul (Rat.isModIntegral_natCast p p)).mul
        ((isModIntegral_fq2 hp hp3).pow 3))).sub
      (((isModIntegral_frac hp hp3 7 2 1 (7 / 12)).mul (Rat.isModIntegral_natCast p p)).mul
        (isModIntegral_bernoulli_p3 hp hp3))
  have hZ := Rat.qModEq_mul_prime_pow_zero hrInt (le_refl 1)
  rw [pow_one] at hZ
  exact h3.trans (((Rat.QModEq.refl p (-2 * q)).add hZ).congr
    (by dsimp only [q, r]; ring) (add_zero _))

private lemma harmonic_pred_modEq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (harmonic (p - 1)) 0 := by
  let : Fact p.Prime := ⟨hp⟩
  exact (NumberTheory.wolstenholme_harmonic_pred_prime_modEq_zero
    (five_le_prime_three_lt hp hp3)).of_dvd (dvd_pow_self p two_ne_zero)

private lemma two_mul_odd_inv_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (2 * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (2 * (k : ℚ) - 1))
      (2 * NumberTheory.fermatQuotientRat p 2) := by
  have h := (lehmer_odd_sum_eq_fermatQuotient hp hp3).neg
  rw [← neg_mul, neg_neg] at h
  set q := NumberTheory.fermatQuotientRat p 2
  have hZ := Rat.qModEq_mul_prime_pow_zero ((isModIntegral_fq2 hp hp3).pow 2).neg (le_refl 1)
  rw [pow_one] at hZ
  exact ((h.of_dvd (dvd_pow_self p two_ne_zero)).trans
    (((Rat.QModEq.refl p (2 * q)).add hZ).congr (by ring) (add_zero _)))

private lemma odd_inv_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (2 * (k : ℚ) - 1))
      (NumberTheory.fermatQuotientRat p 2) := by
  have h := two_mul_odd_inv_modEq hp hp3
  have h2 : Rat.QModEq p ((2 : ℕ) * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (2 * (k : ℚ) - 1))
      ((2 : ℕ) * NumberTheory.fermatQuotientRat p 2) := by simpa using h
  exact qModEq_cancel_two_three_p hp hp3 2 1 0 (by norm_num) h2

private lemma sum_harmonic_div_modEq_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic k / (k : ℚ))
      (2 * NumberTheory.fermatQuotientRat p 2 ^ 2) := by
  set n := (p - 1) / 2
  set q := NumberTheory.fermatQuotientRat p 2
  have hId : (∑ k ∈ Finset.Icc 1 n, harmonic k / (k : ℚ)) =
      (1 / 2 : ℚ) * harmonic n ^ 2 + (1 / 2 : ℚ) * altHarmonicSum [2] n := by
    rw [sum_harmonic_div]; have h2 := two_mul_altHarmonicSum_one_one n; linarith
  rw [hId]
  let : Fact p.Prime := ⟨hp⟩
  have hHInt : Rat.IsModIntegral p (harmonic n) :=
    NumberTheory.isModIntegral_harmonic_of_lt (k := n) hp (by omega)
  have hSq := (harmonic_half_modEq_p hp hp3).pow hHInt 2
  have hQ2 : Rat.QModEq p (altHarmonicSum [2] n) 0 := by
    rw [altHarmonicSum_two_eq_quadraticHarmonic]
    exact NumberTheory.quadraticHarmonic_half_pred_prime_modEq_zero
      (five_le_prime_three_lt hp hp3)
  have hHalf := isModIntegral_frac hp hp3 1 1 0 (1 / 2)
  exact ((hSq.mul_left hHalf).add (hQ2.mul_left hHalf)).congr rfl (by dsimp only [q]; ring)

private lemma sum_harmonic_two_mul_div_modEq_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k) / (k : ℚ))
      (NumberTheory.fermatQuotientRat p 2 ^ 2) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hp1 : 2 * ((p - 1) / 2) = p - 1 := by omega
  rw [sum_harmonic_two_mul_div, hp1]
  have hp5 := five_le_prime_three_lt hp hp3
  have h11 : Rat.QModEq p (altHarmonicSum [1, 1] (p - 1)) 0 := by
    have h2 := (altHarmonicSum_replicate_pred_prime_even (a := 1) (r := 2) (by decide)
      (by decide) ⟨1, rfl⟩ hp (by omega)).of_dvd (dvd_pow_self p two_ne_zero)
    set r := -(1 / ((2 + 1 : ℕ) : ℚ)) * bernoulli (p - 1 * 2 - 1)
    have hrInt : Rat.IsModIntegral p r :=
      (isModIntegral_frac hp hp3 (-1) 0 1 (-(1 / 3))).mul
        (isModIntegral_bernoulli_of_lt hp (by omega))
    have hZ := Rat.qModEq_mul_prime_pow_zero hrInt (le_refl 1)
    rw [pow_one] at hZ
    exact h2.trans (hZ.congr (by dsimp only [r]; push_cast; ring) rfl)
  have h1m1 : Rat.QModEq p (altHarmonicSum [1, -1] (p - 1))
      (NumberTheory.fermatQuotientRat p 2 ^ 2) := by
    have h2 := (altHarmonicSum_one_neg_one_pred_prime hp hp3).of_dvd (dvd_pow_self p two_ne_zero)
    set q := NumberTheory.fermatQuotientRat p 2
    set r := -(q ^ 3) - (13 / 24 : ℚ) * bernoulli (p - 3)
    have hrInt : Rat.IsModIntegral p r :=
      ((isModIntegral_fq2 hp hp3).pow 3).neg.sub
        ((isModIntegral_frac hp hp3 13 3 1 (13 / 24)).mul (isModIntegral_bernoulli_p3 hp hp3))
    have hZ := Rat.qModEq_mul_prime_pow_zero hrInt (le_refl 1)
    rw [pow_one] at hZ
    exact h2.trans (((Rat.QModEq.refl p (q ^ 2)).add hZ).congr
      (by dsimp only [q, r]; ring) (add_zero _))
  have h2 : Rat.QModEq p (altHarmonicSum [2] ((p - 1) / 2)) 0 := by
    let : Fact p.Prime := ⟨hp⟩
    rw [altHarmonicSum_two_eq_quadraticHarmonic]
    exact NumberTheory.quadraticHarmonic_half_pred_prime_modEq_zero hp5
  exact ((h11.add h1m1).add (h2.mul_left (isModIntegral_frac hp hp3 1 1 0 (1 / 2)))).congr
    rfl (by ring)

private lemma altHarmonicSum_three_pred_modEq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [3] (p - 1)) 0 := by
  have hEq : altHarmonicSum [3] (p - 1) = ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ℚ) ^ 3)⁻¹ := by
    simpa using altHarmonicSum_natCast_singleton' (m := 3) (by decide) (p - 1)
  have hRefl : altHarmonicSum [3] (p - 1) =
      ∑ k ∈ Finset.Icc 1 (p - 1), (((p - k : ℕ) : ℚ) ^ 3)⁻¹ := by
    rw [hEq]; symm
    refine Finset.sum_bij (fun k _ ↦ p - k)
      (fun k hk ↦ by have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun a ha b hb hab ↦ by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun b hb ↦ by
        have := Finset.mem_Icc.mp hb
        exact ⟨p - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  have hNeg : Rat.QModEq p (altHarmonicSum [3] (p - 1)) (-altHarmonicSum [3] (p - 1)) := by
    refine (Rat.QModEq.sum (Finset.Icc 1 (p - 1))
      (f := fun k ↦ (((p - k : ℕ) : ℚ) ^ 3)⁻¹) (g := fun k ↦ -(((k : ℚ) ^ 3)⁻¹))
      fun k hk ↦ ?_).congr hRefl.symm (by rw [hEq, Finset.sum_neg_distrib])
    obtain ⟨hk1, hkp1⟩ := Finset.mem_Icc.mp hk
    exact (qModEq_prime_inv_sub_pow' hp hk1 (by omega) 3).congr rfl (by norm_num)
  have hTwo : Rat.QModEq p ((2 : ℕ) * altHarmonicSum [3] (p - 1)) ((2 : ℕ) * 0) :=
    (hNeg.add (Rat.QModEq.refl p _)).congr (by push_cast; ring) (by push_cast; ring)
  simpa using qModEq_cancel_two_three_p hp hp3 2 1 0 (by norm_num) hTwo

private lemma altHarmonicSum_three_half_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [3] ((p - 1) / 2)) (-2 * bernoulli (p - 3)) := by
  have hp5 := five_le_prime_three_lt hp hp3
  have hEq : altHarmonicSum [3] ((p - 1) / 2) =
      ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), ((k : ℚ) ^ 3)⁻¹ := by
    simpa using altHarmonicSum_natCast_singleton' (m := 3) (by decide) ((p - 1) / 2)
  rw [hEq]
  exact (sum_inv_pow_half_prime_odd (a := 3) (by decide) ⟨1, by decide⟩ hp (by omega)).congr rfl
    (by push_cast; ring)

private lemma altHarmonicSum_neg_three_pred_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [-3] (p - 1)) (-(1 / 2 : ℚ) * bernoulli (p - 3)) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hp1 : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hId : altHarmonicSum [-3] (p - 1) =
      (1 / 4 : ℚ) * altHarmonicSum [3] ((p - 1) / 2) - altHarmonicSum [3] (p - 1) := by
    conv_lhs => rw [hp1]; rw [altHarmonicSum_neg_three_two_mul, ← hp1]
  rw [hId]
  exact (((altHarmonicSum_three_half_modEq hp hp3).mul_left
    (isModIntegral_frac hp hp3 1 2 0 (1 / 4))).sub
    (altHarmonicSum_three_pred_modEq_zero hp hp3)).congr rfl (by ring)

private lemma altHarmonicSum_one_one_one_pred_modEq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [1, 1, 1] (p - 1)) 0 := by
  have hH1_0 := harmonic_pred_modEq_zero hp hp3
  have hH1Int := NumberTheory.isModIntegral_harmonic_of_lt (k := p - 1) hp
    (by have := hp.pos; omega)
  have hH2Int := isModIntegral_altHarmonicSum_of_lt (n := p - 1) hp
    (by have := hp.pos; omega) [2]
  have hCube0 : Rat.QModEq p (harmonic (p - 1) ^ 3) 0 :=
    (hH1_0.pow hH1Int 3).congr rfl (by norm_num)
  have hProd0 : Rat.QModEq p (3 * harmonic (p - 1) * altHarmonicSum [2] (p - 1)) 0 :=
    ((qModEq_mul_int_p 3 hH1_0).mul_right hH2Int).congr (by push_cast; ring) (by ring)
  have hH3_0 : Rat.QModEq p (2 * altHarmonicSum [3] (p - 1)) 0 :=
    (qModEq_mul_int_p 2 (altHarmonicSum_three_pred_modEq_zero hp hp3)).congr
      (by push_cast; rfl) (by ring)
  have hSix : Rat.QModEq p ((6 : ℕ) * altHarmonicSum [1, 1, 1] (p - 1)) ((6 : ℕ) * 0) :=
    ((hCube0.sub hProd0).add hH3_0).congr
      (by push_cast; exact (six_mul_altHarmonicSum_one_one_one (p - 1)).symm) (by push_cast; ring)
  simpa using qModEq_cancel_two_three_p hp hp3 6 1 1 (by norm_num) hSix

/-! ### Auxiliary Harmonic and Squared-Harmonic Sums Modulo $p$ -/

private lemma sum_harmonic_two_mul_sq_div_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k) ^ 2 / (k : ℚ))
      (-(2 / 3 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 +
        (2 / 3 : ℚ) * bernoulli (p - 3)) := by
  have hp5 := five_le_prime_three_lt hp hp3
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hp1 : 2 * ((p - 1) / 2) = p - 1 := by omega
  rw [sum_harmonic_two_mul_sq_div, hp1]
  have h21 := (altHarmonicSum_pair_pred_prime (a := 2) (b := 1) (by decide) (by decide) hp
    (by omega)).congr rfl (by
      rw [show p - 2 - 1 = p - 3 by omega, show (2 : ℕ) + 1 = 3 by decide,
        show Nat.choose 3 2 = 3 by decide])
  have h12 := (altHarmonicSum_pair_pred_prime (a := 1) (b := 2) (by decide) (by decide) hp
    (by omega)).congr rfl (by
      rw [show p - 1 - 2 = p - 3 by omega, show (1 : ℕ) + 2 = 3 by decide,
        show Nat.choose 3 1 = 3 by decide])
  have h111 := qModEq_mul_int_p 2 (altHarmonicSum_one_one_one_pred_modEq_zero hp hp3)
  have h11m1 := qModEq_mul_int_p 2 (altHarmonicSum_one_one_neg_one_pred_prime hp hp3)
  have h12' := qModEq_mul_int_p 2 h12
  have h1m2' := qModEq_mul_int_p 2 (altHarmonicSum_one_neg_two_pred_prime hp hp3)
  exact (((((((h111.add h11m1).add h21).add
    (altHarmonicSum_two_neg_one_pred_prime hp hp3)).add h12').add h1m2').add
    (altHarmonicSum_three_pred_modEq_zero hp hp3)).add
    (altHarmonicSum_neg_three_pred_modEq hp hp3)).congr (by push_cast; ring) (by push_cast; ring)

/-- For every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{H_{2k}}{k^2} \equiv \frac{3}{2} B_{p-3} \pmod{p}.$$ -/
theorem sum_harmonic_two_mul_div_sq_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k) / ((k : ℚ) ^ 2))
      ((3 / 2 : ℚ) * bernoulli (p - 3)) := by
  have hp5 := five_le_prime_three_lt hp hp3
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hp1 : 2 * ((p - 1) / 2) = p - 1 := by omega
  rw [sum_harmonic_two_mul_div_sq, hp1]
  have h12 := (altHarmonicSum_pair_pred_prime (a := 1) (b := 2) (by decide) (by decide) hp
    (by omega)).congr rfl (by
      rw [show p - 1 - 2 = p - 3 by omega, show (1 : ℕ) + 2 = 3 by decide,
        show Nat.choose 3 1 = 3 by decide])
  exact ((((h12.add (altHarmonicSum_one_neg_two_pred_prime hp hp3)).add
    (altHarmonicSum_three_pred_modEq_zero hp hp3)).add
    (altHarmonicSum_neg_three_pred_modEq hp hp3)).mul_left
    (Rat.isModIntegral_natCast p 2)).congr (by push_cast; ring) (by push_cast; ring)

private lemma sum_harmonic_div_sq (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, harmonic k / ((k : ℚ) ^ 2)) =
      altHarmonicSum [1, 2] n + altHarmonicSum [3] n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h12 : altHarmonicSum [1, 2] (n + 1) =
        altHarmonicSum [1, 2] n + harmonic n / (((n + 1 : ℕ) : ℚ) ^ 2) := by
      have h := altHarmonicSum_succ_append_singleton [1] 2 n
      simpa [altHarmonicSum_one_eq_harmonic, div_eq_mul_inv, Int.sign] using h
    have h3 : altHarmonicSum [3] (n + 1) =
        altHarmonicSum [3] n + 1 / (((n + 1 : ℕ) : ℚ) ^ 3) := by
      have h := altHarmonicSum_succ_append_singleton [] 3 n
      simpa [altHarmonicSum_nil, Int.sign, div_eq_mul_inv] using h
    rw [Icc_succ_right' (by omega), Finset.sum_insert (by simp), ih, h12, h3, harmonic_succ]
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [one_div, add_div, show ((n + 1 : ℕ) : ℚ)⁻¹ / ((n + 1 : ℕ) : ℚ) ^ 2 =
      1 / ((n + 1 : ℕ) : ℚ) ^ 3 by field_simp [hn1]]
    ring

/-- For every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{H_k}{k^2} \equiv -\frac{1}{2} B_{p-3} \pmod{p}.$$ -/
theorem sum_harmonic_div_sq_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic k / ((k : ℚ) ^ 2))
      (-(1 / 2 : ℚ) * bernoulli (p - 3)) := by
  rw [sum_harmonic_div_sq]
  have h12 := (altHarmonicSum_pair_half_prime_odd (a := 1) (b := 2) (by decide) (by decide)
    (by decide : Odd (1 + 2)) hp hp3).congr rfl (by
      rw [show (1 : ℕ) + 2 = 3 by decide, show Nat.choose 3 1 = 3 by decide])
  rw [show p - 1 - 2 = p - 3 by omega] at h12
  exact (h12.add (altHarmonicSum_three_half_modEq hp hp3)).congr rfl (by ring)

private lemma sum_harmonic_sq_div_eq (n : ℕ) :
    3 * (∑ k ∈ Finset.Icc 1 n, harmonic k ^ 2 / (k : ℚ)) =
      harmonic n ^ 3 + 3 * (∑ k ∈ Finset.Icc 1 n, harmonic k / ((k : ℚ) ^ 2)) -
        altHarmonicSum [3] n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h3 : altHarmonicSum [3] (n + 1) =
        altHarmonicSum [3] n + 1 / (((n + 1 : ℕ) : ℚ) ^ 3) := by
      have h := altHarmonicSum_succ_append_singleton [] 3 n
      simpa [altHarmonicSum_nil, Int.sign, div_eq_mul_inv] using h
    rw [Icc_succ_right' (by omega), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      mul_add, mul_add, ih, h3, harmonic_succ]
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [one_div]
    field_simp [hn1]
    ring

/-- For every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{H_k^2}{k} \equiv
  -\frac{8}{3} q_p(2)^3 + \frac{1}{6} B_{p-3} \pmod{p}.$$ -/
theorem sum_harmonic_sq_div_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic k ^ 2 / (k : ℚ))
      (-(8 / 3 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 +
        (1 / 6 : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  set q := NumberTheory.fermatQuotientRat p 2
  let : Fact p.Prime := ⟨hp⟩
  have hHInt : Rat.IsModIntegral p (harmonic n) :=
    NumberTheory.isModIntegral_harmonic_of_lt (k := n) hp (by omega)
  have hCube := (harmonic_half_modEq_p hp hp3).pow hHInt 3
  have h3 := ((hCube.add (qModEq_mul_int_p 3 (sum_harmonic_div_sq_modEq hp hp3))).sub
    (altHarmonicSum_three_half_modEq hp hp3)).congr
    (by push_cast; exact (sum_harmonic_sq_div_eq n).symm) rfl
  exact qModEq_cancel_two_three_p hp hp3 3 0 1 (by norm_num)
    (h3.congr (by push_cast; rfl) (by dsimp only [q]; push_cast; ring))

private lemma sum_inv_mul_two_mul_sub_one_sq_modEq_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1) ^ 2))
      (-4 * NumberTheory.fermatQuotientRat p 2) := by
  set n := (p - 1) / 2
  have hSplit : (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1) ^ 2)) =
      2 * (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (2 * (k : ℚ) - 1) ^ 2) -
        ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have huQ := two_mul_sub_one_ne_zero' hk1
    field_simp [hkQ, huQ]; ring
  have hOddSq : Rat.QModEq p (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (2 * (k : ℚ) - 1) ^ 2) 0 := by
    obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
    have hp1 : 2 * n = p - 1 := by omega
    rw [sum_inv_two_mul_sub_one_sq, hp1]
    let : Fact p.Prime := ⟨hp⟩
    have h1 : Rat.QModEq p (altHarmonicSum [2] (p - 1)) 0 := by
      rw [altHarmonicSum_two_eq_quadraticHarmonic]
      exact NumberTheory.quadraticHarmonic_pred_prime_modEq_zero
        (five_le_prime_three_lt hp hp3)
    have h2 : Rat.QModEq p (altHarmonicSum [2] n) 0 := by
      rw [altHarmonicSum_two_eq_quadraticHarmonic]
      exact NumberTheory.quadraticHarmonic_half_pred_prime_modEq_zero
        (five_le_prime_three_lt hp hp3)
    exact (h1.sub (h2.mul_left (isModIntegral_frac hp hp3 1 2 0 (1 / 4)))).congr rfl (by ring)
  rw [hSplit]
  exact ((qModEq_mul_int_p 2 hOddSq).sub
    (sum_inv_mul_two_mul_sub_one_modEq hp hp3)).congr (by push_cast; rfl)
    (by push_cast; ring)

private lemma sum_harmonic_two_mul_div_mul_odd_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k) / ((k : ℚ) * (2 * (k : ℚ) - 1)))
      (4 * NumberTheory.fermatQuotientRat p 2 -
        2 * NumberTheory.fermatQuotientRat p 2 ^ 2) := by
  set n := (p - 1) / 2
  have hEq : (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k) / ((k : ℚ) * (2 * (k : ℚ) - 1))) =
      (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k - 2) / ((k : ℚ) * (2 * (k : ℚ) - 1))) +
        (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1) ^ 2)) +
        (1 / 2 : ℚ) * (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / ((k : ℚ) ^ 2 * (2 * (k : ℚ) - 1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have huQ := two_mul_sub_one_ne_zero' hk1
    have hStep1 : harmonic (2 * k - 1) = harmonic (2 * k - 2) + 1 / (2 * (k : ℚ) - 1) := by
      have h := harmonic_succ (2 * k - 2)
      rw [show (2 * k - 2) + 1 = 2 * k - 1 by omega, show ((2 * k - 1 : ℕ) : ℚ) =
        2 * (k : ℚ) - 1 by rw [Nat.cast_sub (by omega)]; push_cast; rfl] at h
      simpa [one_div] using h
    have hStep2 : harmonic (2 * k) = harmonic (2 * k - 1) + 1 / (2 * (k : ℚ)) := by
      have h := harmonic_succ (2 * k - 1)
      rw [show (2 * k - 1) + 1 = 2 * k by omega] at h
      simpa [one_div, Nat.cast_mul, Nat.cast_ofNat] using h
    rw [hStep2, hStep1]; field_simp [hkQ, huQ]
  rw [hEq]
  exact (((sum_harmonic_two_mul_sub_two_div_mul_modEq hp hp3).add
    (sum_inv_mul_two_mul_sub_one_sq_modEq_p hp hp3)).add
    ((sum_inv_sq_mul_two_mul_sub_one_modEq hp hp3).mul_left
      (isModIntegral_frac hp hp3 1 1 0 (1 / 2)))).congr rfl (by ring)

/-- For every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{H_{2k} H_{2k-2}}{k} \equiv
  -4 q_p(2) + 2 q_p(2)^2 - \frac{2}{3} q_p(2)^3 - \frac{1}{12} B_{p-3} \pmod{p}.$$ -/
theorem sum_harmonic_two_mul_mul_sub_two_div_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k) * harmonic (2 * k - 2) / (k : ℚ))
      (-4 * NumberTheory.fermatQuotientRat p 2 +
        2 * NumberTheory.fermatQuotientRat p 2 ^ 2 -
        (2 / 3 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 -
        (1 / 12 : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  have hEq : (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k) * harmonic (2 * k - 2) / (k : ℚ)) =
      (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k) ^ 2 / (k : ℚ)) -
        (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k) / ((k : ℚ) * (2 * (k : ℚ) - 1))) -
        (1 / 2 : ℚ) * (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k) / ((k : ℚ) ^ 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have huQ := two_mul_sub_one_ne_zero' hk1
    have hStep1 : harmonic (2 * k - 1) = harmonic (2 * k - 2) + 1 / (2 * (k : ℚ) - 1) := by
      have h := harmonic_succ (2 * k - 2)
      rw [show (2 * k - 2) + 1 = 2 * k - 1 by omega, show ((2 * k - 1 : ℕ) : ℚ) =
        2 * (k : ℚ) - 1 by rw [Nat.cast_sub (by omega)]; push_cast; rfl] at h
      simpa [one_div] using h
    have hStep2 : harmonic (2 * k) = harmonic (2 * k - 1) + 1 / (2 * (k : ℚ)) := by
      have h := harmonic_succ (2 * k - 1)
      rw [show (2 * k - 1) + 1 = 2 * k by omega] at h
      simpa [one_div, Nat.cast_mul, Nat.cast_ofNat] using h
    rw [hStep2, hStep1]; field_simp [hkQ, huQ]; ring
  rw [hEq]
  exact (((sum_harmonic_two_mul_sq_div_modEq hp hp3).sub
    (sum_harmonic_two_mul_div_mul_odd_modEq hp hp3)).sub
    ((sum_harmonic_two_mul_div_sq_modEq hp hp3).mul_left
      (isModIntegral_frac hp hp3 1 1 0 (1 / 2)))).congr rfl (by ring)

/-! ### Coupled $2 \times 2$ Modulo-$p$ System for Quadratic Harmonic Sums -/

private lemma harmonic_half_sub_modEq {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hj1 : 1 ≤ j)
    (hjn : j ≤ (p - 1) / 2) :
    Rat.QModEq p (harmonic ((p - 1) / 2 - j))
      (-2 * NumberTheory.fermatQuotientRat p 2 + 2 * harmonic (2 * j) - harmonic j) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  set n := (p - 1) / 2
  have hn : n = h := by omega
  have hTail : harmonic n - harmonic (n - j) =
      ∑ i ∈ Finset.Icc 1 j, (2 : ℚ) / ((p - (2 * i - 1) : ℕ) : ℚ) := by
    clear_value n
    induction j with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · have hEq : p - (2 * 1 - 1) = 2 * n := by omega
        have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [zero_add, Finset.Icc_self, Finset.sum_singleton, hEq, Nat.cast_mul, Nat.cast_ofNat]
        conv_lhs =>
          rw [show n = (n - 1) + 1 by omega]
          rw [harmonic_succ, show (n - 1) + 1 = n by omega]
        field_simp [hnQ]; ring
      · have ih' := ih (by omega) (by omega)
        have hSub : n - m = (n - (m + 1)) + 1 := by omega
        have hTerm : (((n - m : ℕ) : ℚ))⁻¹ = (2 : ℚ) / ((p - (2 * (m + 1) - 1) : ℕ) : ℚ) := by
          have hEq : p - (2 * (m + 1) - 1) = 2 * (n - m) := by omega
          have hnQ : ((n - m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [hEq, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hnQ]
        rw [Icc_succ_right' (by omega), Finset.sum_insert (by simp), ← ih', ← hTerm]
        conv_rhs => rw [hSub, harmonic_succ]
        ring
  have hEq : harmonic (n - j) =
      harmonic n + ∑ i ∈ Finset.Icc 1 j, 2 * (-(((p - (2 * i - 1) : ℕ) : ℚ)⁻¹)) := by
    have hNeg : (∑ i ∈ Finset.Icc 1 j, 2 * (-(((p - (2 * i - 1) : ℕ) : ℚ)⁻¹))) =
        -(∑ i ∈ Finset.Icc 1 j, (2 : ℚ) / ((p - (2 * i - 1) : ℕ) : ℚ)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hNeg, ← hTail]; ring
  have hSum : Rat.QModEq p
      (∑ i ∈ Finset.Icc 1 j, 2 * (-(((p - (2 * i - 1) : ℕ) : ℚ)⁻¹)))
      (2 * harmonic (2 * j) - harmonic j) := by
    have hTerm : ∀ i ∈ Finset.Icc 1 j,
        Rat.QModEq p (2 * (-(((p - (2 * i - 1) : ℕ) : ℚ)⁻¹)))
          ((2 : ℚ) / (2 * (i : ℚ) - 1)) := fun i hi ↦ by
      have hiI := Finset.mem_Icc.mp hi
      have hInv := qModEq_prime_inv_sub_pow' hp (j := 2 * i - 1) (by omega) (by omega) 1
      simp only [pow_one, neg_one_mul] at hInv
      have huQ : ((2 * i - 1 : ℕ) : ℚ) = 2 * (i : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [huQ] at hInv
      exact (hInv.neg.mul_left (Rat.isModIntegral_natCast p 2)).congr (by ring) (by ring)
    refine (Rat.QModEq.sum (Finset.Icc 1 j) hTerm).congr rfl ?_
    rw [show (∑ i ∈ Finset.Icc 1 j, (2 : ℚ) / (2 * (i : ℚ) - 1)) =
        2 * ∑ i ∈ Finset.Icc 1 j, (1 : ℚ) / (2 * (i : ℚ) - 1) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring, sum_inv_two_mul_sub_one]
    ring
  rw [hEq]
  exact ((harmonic_half_modEq_p hp hp3).add hSum).congr rfl (by ring)

private lemma system_eq_one {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      ((∑ k ∈ Finset.range ((p - 1) / 2), harmonic k ^ 2 / (2 * (k : ℚ) + 1)) -
        2 * (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic k * harmonic (2 * k) / (k : ℚ)))
      ((20 / 3 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 -
        (17 / 12 : ℚ) * bernoulli (p - 3)) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  set n := (p - 1) / 2
  set q := NumberTheory.fermatQuotientRat p 2
  set B := bernoulli (p - 3)
  let : Fact p.Prime := ⟨hp⟩
  have hReidx : (∑ k ∈ Finset.range n, harmonic k ^ 2 / (2 * (k : ℚ) + 1)) =
      ∑ j ∈ Finset.Icc 1 n, harmonic (n - j) ^ 2 * (((p - 2 * j : ℕ) : ℚ)⁻¹) := by
    have hShift : (∑ k ∈ Finset.range n, harmonic k ^ 2 / (2 * (k : ℚ) + 1)) =
        ∑ m ∈ Finset.Icc 1 n, harmonic (m - 1) ^ 2 / (2 * ((m - 1 : ℕ) : ℚ) + 1) := by
      rw [sum_Icc_one_eq_sum_range']
      refine Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hShift, sum_Icc_reindex_half' n]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjI := Finset.mem_Icc.mp hj
    rw [show n + 1 - j - 1 = n - j by omega, div_eq_mul_inv]
    congr 2
    exact_mod_cast (by omega : 2 * (n - j) + 1 = p - 2 * j)
  have hTerm : ∀ j ∈ Finset.Icc 1 n,
      Rat.QModEq p (harmonic (n - j) ^ 2 * (((p - 2 * j : ℕ) : ℚ)⁻¹))
        ((-2 * q ^ 2 + 4 * q * harmonic (2 * j) - 2 * q * harmonic j -
          2 * (harmonic (2 * j) ^ 2) + 2 * (harmonic j * harmonic (2 * j)) -
          (1 / 2 : ℚ) * harmonic j ^ 2) / (j : ℚ)) := by
    intro j hj
    have hjI := Finset.mem_Icc.mp hj
    have hHInt : Rat.IsModIntegral p (harmonic (n - j)) :=
      NumberTheory.isModIntegral_harmonic_of_lt hp (by omega)
    have hSq := (harmonic_half_sub_modEq hp hp3 hjI.1 hjI.2).pow hHInt 2
    have hInv := qModEq_prime_inv_sub_pow' hp (j := 2 * j) (by omega) (by omega) 1
    simp only [pow_one, neg_one_mul] at hInv
    push_cast at hInv
    have hRInt : Rat.IsModIntegral p ((-2 * q + 2 * harmonic (2 * j) - harmonic j) ^ 2) :=
      ((((Rat.isModIntegral_intCast p (-2)).mul (isModIntegral_fq2 hp hp3)).add
        ((Rat.isModIntegral_natCast p 2).mul
          (NumberTheory.isModIntegral_harmonic_of_lt hp (by omega)))).sub
        (NumberTheory.isModIntegral_harmonic_of_lt hp (by omega))).pow 2
    have hInvInt : Rat.IsModIntegral p (((p - 2 * j : ℕ) : ℚ)⁻¹) :=
      (isModIntegral_inv_lt_p hp (k := p - 2 * j) (by omega) (by omega)).congr (one_div _)
    refine ((hSq.mul_right hInvInt).trans (hInv.mul_left hRInt)).congr rfl ?_
    have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [q]
    field_simp [hjQ]
    ring
  have hXMod : Rat.QModEq p (∑ k ∈ Finset.range n, harmonic k ^ 2 / (2 * (k : ℚ) + 1))
      (-2 * q ^ 2 * harmonic n +
        4 * q * (∑ j ∈ Finset.Icc 1 n, harmonic (2 * j) / (j : ℚ)) -
        2 * q * (∑ j ∈ Finset.Icc 1 n, harmonic j / (j : ℚ)) -
        2 * (∑ j ∈ Finset.Icc 1 n, harmonic (2 * j) ^ 2 / (j : ℚ)) +
        2 * (∑ j ∈ Finset.Icc 1 n, harmonic j * harmonic (2 * j) / (j : ℚ)) -
        (1 / 2 : ℚ) * (∑ j ∈ Finset.Icc 1 n, harmonic j ^ 2 / (j : ℚ))) := by
    rw [hReidx]
    refine (Rat.QModEq.sum (Finset.Icc 1 n) hTerm).congr rfl ?_
    simp only [sub_div, add_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      mul_div_assoc, ← Finset.mul_sum]
    have h1 : (∑ x ∈ Finset.Icc 1 n, (1 : ℚ) / (x : ℚ)) = harmonic n := by
      have h := altHarmonicSum_singleton 1 n; rw [altHarmonicSum_one_eq_harmonic] at h
      simpa using h.symm
    have hQ : (∑ i ∈ Finset.Icc 1 n, q ^ 2 / (i : ℚ)) = q ^ 2 * harmonic n := by
      rw [← h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hQ]; ring
  have hT1 := (harmonic_half_modEq_p hp hp3).mul_left
    (((Rat.isModIntegral_intCast p (-2)).mul ((isModIntegral_fq2 hp hp3).pow 2)))
  have hT2 := (sum_harmonic_two_mul_div_modEq_p hp hp3).mul_left
    ((Rat.isModIntegral_natCast p 4).mul (isModIntegral_fq2 hp hp3))
  have hT3 := (sum_harmonic_div_modEq_p hp hp3).mul_left
    ((Rat.isModIntegral_natCast p 2).mul (isModIntegral_fq2 hp hp3))
  have hT4 := qModEq_mul_int_p 2 (sum_harmonic_two_mul_sq_div_modEq hp hp3)
  have hT6 := (sum_harmonic_sq_div_modEq hp hp3).mul_left (isModIntegral_frac hp hp3 1 1 0 (1 / 2))
  have hComb := (((((hT1.add hT2).sub hT3).sub hT4).add
    (Rat.QModEq.refl p (2 * ∑ j ∈ Finset.Icc 1 n, harmonic j * harmonic (2 * j) / (j : ℚ)))).sub
    hT6)
  exact ((hXMod.trans hComb).sub
    (Rat.QModEq.refl p (2 * ∑ k ∈ Finset.Icc 1 n, harmonic k * harmonic (2 * k) / (k : ℚ)))).congr
    rfl (by dsimp only [q, B]; push_cast; ring)

private lemma altHarmonicSum_two_half_sub_modEq {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hk1 : 1 ≤ k) (hkn : k ≤ (p - 1) / 2) :
    Rat.QModEq p (altHarmonicSum [2] ((p - 1) / 2 - k))
      (-4 * altHarmonicSum [2] (2 * k) + altHarmonicSum [2] k) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  set n := (p - 1) / 2
  have hn : n = h := by omega
  have hDiff : altHarmonicSum [2] n - altHarmonicSum [2] (n - k) =
      ∑ i ∈ Finset.Icc 1 k, (4 : ℚ) / ((p - (2 * i - 1) : ℕ) : ℚ) ^ 2 := by
    clear_value n
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · have hEq : p - (2 * 1 - 1) = 2 * n := by omega
        have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [zero_add, Finset.Icc_self, Finset.sum_singleton, hEq, Nat.cast_mul, Nat.cast_ofNat]
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        simp only [altHarmonicSum_two_eq_quadraticHarmonic, NumberTheory.quadraticHarmonic_succ]
        rw [show (n - 1) + 1 = n by omega]
        field_simp [hnQ]; ring
      · have ih' := ih (by omega) (by omega)
        have hSub : n - m = (n - (m + 1)) + 1 := by omega
        have hTerm : (((n - m : ℕ) : ℚ) ^ 2)⁻¹ =
            (4 : ℚ) / ((p - (2 * (m + 1) - 1) : ℕ) : ℚ) ^ 2 := by
          have hEq : p - (2 * (m + 1) - 1) = 2 * (n - m) := by omega
          have hnQ : ((n - m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [hEq, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hnQ]; norm_num
        rw [Icc_succ_right' (by omega), Finset.sum_insert (by simp), ← ih', ← hTerm]
        conv_rhs => rw [hSub]
        simp only [altHarmonicSum_two_eq_quadraticHarmonic, NumberTheory.quadraticHarmonic_succ]
        ring
  have hEq : altHarmonicSum [2] (n - k) =
      altHarmonicSum [2] n + ∑ i ∈ Finset.Icc 1 k, 4 * (-(((p - (2 * i - 1) : ℕ) : ℚ) ^ 2)⁻¹) := by
    have hNeg : (∑ i ∈ Finset.Icc 1 k, 4 * (-(((p - (2 * i - 1) : ℕ) : ℚ) ^ 2)⁻¹)) =
        -(∑ i ∈ Finset.Icc 1 k, (4 : ℚ) / ((p - (2 * i - 1) : ℕ) : ℚ) ^ 2) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hNeg, ← hDiff]; ring
  have hSum : Rat.QModEq p
      (∑ i ∈ Finset.Icc 1 k, 4 * (-(((p - (2 * i - 1) : ℕ) : ℚ) ^ 2)⁻¹))
      (-4 * altHarmonicSum [2] (2 * k) + altHarmonicSum [2] k) := by
    have hTerm : ∀ i ∈ Finset.Icc 1 k,
        Rat.QModEq p (4 * (-(((p - (2 * i - 1) : ℕ) : ℚ) ^ 2)⁻¹))
          (-((4 : ℚ) / (2 * (i : ℚ) - 1) ^ 2)) := fun i hi ↦ by
      have hiI := Finset.mem_Icc.mp hi
      have hInv := qModEq_prime_inv_sub_pow' hp (j := 2 * i - 1) (by omega) (by omega) 2
      have huQ : ((2 * i - 1 : ℕ) : ℚ) = 2 * (i : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [huQ] at hInv
      exact (hInv.neg.mul_left (Rat.isModIntegral_natCast p 4)).congr (by ring) (by norm_num; ring)
    refine (Rat.QModEq.sum (Finset.Icc 1 k) hTerm).congr rfl ?_
    rw [show (∑ i ∈ Finset.Icc 1 k, -((4 : ℚ) / (2 * (i : ℚ) - 1) ^ 2)) =
        -4 * ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (2 * (i : ℚ) - 1) ^ 2 by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring,
      sum_inv_two_mul_sub_one_sq]
    ring
  have hQ0 : Rat.QModEq p (altHarmonicSum [2] n) 0 := by
    let : Fact p.Prime := ⟨hp⟩
    rw [altHarmonicSum_two_eq_quadraticHarmonic]
    exact NumberTheory.quadraticHarmonic_half_pred_prime_modEq_zero
      (five_le_prime_three_lt hp hp3)
  rw [hEq]
  exact (hQ0.add hSum).congr rfl (zero_add _)

private lemma altHarmonicSum_two_two_mul_step_eq {k : ℕ} (hk1 : 1 ≤ k) :
    altHarmonicSum [2] (2 * k) =
      altHarmonicSum [2] (2 * k - 2) + 1 / (2 * (k : ℚ) - 1) ^ 2 + 1 / (2 * (k : ℚ)) ^ 2 := by
  have hStep1 : altHarmonicSum [2] (2 * k - 1) =
      altHarmonicSum [2] (2 * k - 2) + 1 / (2 * (k : ℚ) - 1) ^ 2 := by
    have h := altHarmonicSum_succ_append_singleton [] 2 (2 * k - 2)
    rw [show (2 * k - 2) + 1 = 2 * k - 1 by omega, show ((2 * k - 1 : ℕ) : ℚ) =
      2 * (k : ℚ) - 1 by rw [Nat.cast_sub (by omega)]; push_cast; rfl] at h
    simpa [altHarmonicSum_nil, Int.sign, div_eq_mul_inv] using h
  have hStep2 : altHarmonicSum [2] (2 * k) =
      altHarmonicSum [2] (2 * k - 1) + 1 / (2 * (k : ℚ)) ^ 2 := by
    have h := altHarmonicSum_succ_append_singleton [] 2 (2 * k - 1)
    rw [show (2 * k - 1) + 1 = 2 * k by omega] at h
    simpa [altHarmonicSum_nil, Int.sign, div_eq_mul_inv, Nat.cast_mul, Nat.cast_ofNat] using h
  rw [hStep2, hStep1]

private lemma sum_altHarmonicSum_two_two_mul_div_modEq_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), altHarmonicSum [2] (2 * k) / (k : ℚ))
      (-(5 / 4 : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  have hEq : (∑ k ∈ Finset.Icc 1 n, altHarmonicSum [2] (2 * k) / (k : ℚ)) =
      (∑ k ∈ Finset.Icc 1 n, altHarmonicSum [2] (2 * k - 2) / (k : ℚ)) +
        (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1) ^ 2)) +
        (1 / 4 : ℚ) * altHarmonicSum [3] n := by
    rw [show altHarmonicSum [3] n = ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) ^ 3)⁻¹ by
          simpa using altHarmonicSum_natCast_singleton' (m := 3) (by decide) n,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have huQ := two_mul_sub_one_ne_zero' hk1
    rw [altHarmonicSum_two_two_mul_step_eq hk1]; field_simp [hkQ, huQ]; ring
  rw [hEq]
  exact (((sum_altHarmonicSum_two_two_mul_sub_two_div_modEq hp hp3).add
    (sum_inv_mul_two_mul_sub_one_sq_modEq_p hp hp3)).add
    ((altHarmonicSum_three_half_modEq hp hp3).mul_left
      (isModIntegral_frac hp hp3 1 2 0 (1 / 4)))).congr rfl (by ring)

private lemma sum_altHarmonicSum_two_pred_div_odd (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, altHarmonicSum [2] (j - 1) / (2 * (j : ℚ) - 1)) =
      (∑ k ∈ Finset.Icc 1 n, altHarmonicSum [2] (n - k) / ((2 * (n + 1 - k : ℕ) - 1 : ℕ) : ℚ)) := by
  rw [sum_Icc_reindex_half' n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkI := Finset.mem_Icc.mp hk
  rw [show n + 1 - k - 1 = n - k by omega]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * (n + 1 - k))]
  push_cast
  ring

private lemma sum_altHarmonicSum_two_pred_div_odd_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ j ∈ Finset.Icc 1 ((p - 1) / 2), altHarmonicSum [2] (j - 1) / (2 * (j : ℚ) - 1))
      (-(7 / 4 : ℚ) * bernoulli (p - 3)) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  set n := (p - 1) / 2
  rw [sum_altHarmonicSum_two_pred_div_odd]
  have hTerm : ∀ k ∈ Finset.Icc 1 n,
      Rat.QModEq p (altHarmonicSum [2] (n - k) / ((2 * (n + 1 - k : ℕ) - 1 : ℕ) : ℚ))
        (2 * (altHarmonicSum [2] (2 * k) / (k : ℚ)) -
          (1 / 2 : ℚ) * (altHarmonicSum [2] k / (k : ℚ))) := by
    intro k hk
    have hkI := Finset.mem_Icc.mp hk
    have hDenEq : 2 * (n + 1 - k) - 1 = p - 2 * k := by omega
    rw [hDenEq, div_eq_mul_inv]
    have hInv := qModEq_prime_inv_sub_pow' hp (j := 2 * k) (by omega) (by omega) 1
    simp only [pow_one, neg_one_mul] at hInv
    push_cast at hInv
    have hRInt : Rat.IsModIntegral p (-4 * altHarmonicSum [2] (2 * k) + altHarmonicSum [2] k) :=
      ((Rat.isModIntegral_intCast p (-4)).mul
        (isModIntegral_altHarmonicSum_of_lt hp (by omega) [2])).add
        (isModIntegral_altHarmonicSum_of_lt hp (by omega) [2])
    have hInvInt : Rat.IsModIntegral p (((p - 2 * k : ℕ) : ℚ)⁻¹) :=
      (isModIntegral_inv_lt_p hp (k := p - 2 * k) (by omega) (by omega)).congr (one_div _)
    refine (((altHarmonicSum_two_half_sub_modEq hp hp3 hkI.1 hkI.2).mul_right hInvInt).trans
      (hInv.mul_left hRInt)).congr rfl ?_
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hkQ]; ring
  have hSum : Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 n, altHarmonicSum [2] (n - k) / ((2 * (n + 1 - k : ℕ) - 1 : ℕ) : ℚ))
      (2 * (∑ k ∈ Finset.Icc 1 n, altHarmonicSum [2] (2 * k) / (k : ℚ)) -
        (1 / 2 : ℚ) * (∑ k ∈ Finset.Icc 1 n, altHarmonicSum [2] k / (k : ℚ))) :=
    (Rat.QModEq.sum (Finset.Icc 1 n) hTerm).congr rfl
      (by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  exact hSum.trans (((qModEq_mul_int_p 2 (sum_altHarmonicSum_two_two_mul_div_modEq_p hp hp3)).sub
    ((sum_altHarmonicSum_two_div_modEq hp hp3).mul_left
      (isModIntegral_frac hp hp3 1 1 0 (1 / 2)))).congr (by push_cast; rfl)
    (by push_cast; ring))

private lemma sum_harmonic_mul_two_mul_eq (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, harmonic k * harmonic (2 * k) / (k : ℚ)) =
      (∑ j ∈ Finset.Icc 1 n, (1 : ℚ) / (2 * (j : ℚ) - 1)) *
        (∑ k ∈ Finset.Icc 1 n, harmonic k / (k : ℚ)) -
      (1 / 2 : ℚ) * (∑ k ∈ Finset.range n, harmonic k ^ 2 / (2 * (k : ℚ) + 1)) -
      (1 / 2 : ℚ) * (∑ j ∈ Finset.Icc 1 n, altHarmonicSum [2] (j - 1) / (2 * (j : ℚ) - 1)) +
      (1 / 2 : ℚ) * (∑ k ∈ Finset.Icc 1 n, harmonic k ^ 2 / (k : ℚ)) := by
  have hSplit : ∀ k ∈ Finset.Icc 1 n,
      harmonic k * harmonic (2 * k) / (k : ℚ) =
        (∑ j ∈ Finset.Icc 1 k, (harmonic k / (k : ℚ)) * ((1 : ℚ) / (2 * (j : ℚ) - 1))) +
          (1 / 2 : ℚ) * (harmonic k ^ 2 / (k : ℚ)) := by
    intro k _
    rw [← Finset.mul_sum, sum_inv_two_mul_sub_one]
    ring
  rw [Finset.sum_congr rfl hSplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hSwap : (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k,
      (harmonic k / (k : ℚ)) * ((1 : ℚ) / (2 * (j : ℚ) - 1))) =
      ∑ j ∈ Finset.Icc 1 n, ((1 : ℚ) / (2 * (j : ℚ) - 1)) *
        ((∑ k ∈ Finset.Icc 1 n, harmonic k / (k : ℚ)) -
          ∑ k ∈ Finset.Icc 1 (j - 1), harmonic k / (k : ℚ)) := by
    have hTri : ∀ m : ℕ,
        (∑ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 k,
          (harmonic k / (k : ℚ)) * ((1 : ℚ) / (2 * (j : ℚ) - 1))) =
        ∑ j ∈ Finset.Icc 1 m, ((1 : ℚ) / (2 * (j : ℚ) - 1)) *
          ((∑ k ∈ Finset.Icc 1 m, harmonic k / (k : ℚ)) -
            ∑ k ∈ Finset.Icc 1 (j - 1), harmonic k / (k : ℚ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
        conv_rhs => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
        have hLast :
            ((1 : ℚ) / (2 * ((m + 1 : ℕ) : ℚ) - 1)) *
              ((∑ k ∈ Finset.Icc 1 (m + 1), harmonic k / (k : ℚ)) -
                ∑ k ∈ Finset.Icc 1 (m + 1 - 1), harmonic k / (k : ℚ)) =
            (harmonic (m + 1) / ((m + 1 : ℕ) : ℚ)) *
              ((1 : ℚ) / (2 * ((m + 1 : ℕ) : ℚ) - 1)) := by
          rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m),
            add_sub_cancel_left]
          ring
        have hTail : ∀ j ∈ Finset.Icc 1 m,
            ((1 : ℚ) / (2 * (j : ℚ) - 1)) *
              ((∑ k ∈ Finset.Icc 1 (m + 1), harmonic k / (k : ℚ)) -
                ∑ k ∈ Finset.Icc 1 (j - 1), harmonic k / (k : ℚ)) =
            ((1 : ℚ) / (2 * (j : ℚ) - 1)) *
              ((∑ k ∈ Finset.Icc 1 m, harmonic k / (k : ℚ)) -
                ∑ k ∈ Finset.Icc 1 (j - 1), harmonic k / (k : ℚ)) +
              (harmonic (m + 1) / ((m + 1 : ℕ) : ℚ)) * ((1 : ℚ) / (2 * (j : ℚ) - 1)) := by
          intro j _
          rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
          ring
        rw [hLast, Finset.sum_congr rfl hTail, Finset.sum_add_distrib,
          Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
        ring
    exact hTri n
  rw [hSwap]
  have hSub : ∀ j ∈ Finset.Icc 1 n,
      ((1 : ℚ) / (2 * (j : ℚ) - 1)) *
        ((∑ k ∈ Finset.Icc 1 n, harmonic k / (k : ℚ)) -
          ∑ k ∈ Finset.Icc 1 (j - 1), harmonic k / (k : ℚ)) =
      ((1 : ℚ) / (2 * (j : ℚ) - 1)) * (∑ k ∈ Finset.Icc 1 n, harmonic k / (k : ℚ)) -
        (1 / 2 : ℚ) * (harmonic (j - 1) ^ 2 / (2 * (j : ℚ) - 1)) -
        (1 / 2 : ℚ) * (altHarmonicSum [2] (j - 1) / (2 * (j : ℚ) - 1)) := by
    intro j _
    rw [sum_harmonic_div n, sum_harmonic_div (j - 1)]
    have h2 := two_mul_altHarmonicSum_one_one (j - 1)
    have hDiff : (altHarmonicSum [1, 1] n + altHarmonicSum [2] n) -
        (altHarmonicSum [1, 1] (j - 1) + altHarmonicSum [2] (j - 1)) =
        (altHarmonicSum [1, 1] n + altHarmonicSum [2] n) -
          (1 / 2 : ℚ) * harmonic (j - 1) ^ 2 - (1 / 2 : ℚ) * altHarmonicSum [2] (j - 1) := by
      linarith
    rw [hDiff]; ring
  rw [Finset.sum_congr rfl hSub, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  congr 1
  rw [sum_Icc_one_eq_sum_range' n (fun j ↦ harmonic (j - 1) ^ 2 / (2 * (j : ℚ) - 1))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.add_sub_cancel]; push_cast; ring

private lemma system_eq_two {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      ((∑ k ∈ Finset.range ((p - 1) / 2), harmonic k ^ 2 / (2 * (k : ℚ) + 1)) +
        2 * (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic k * harmonic (2 * k) / (k : ℚ)))
      ((4 / 3 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 +
        (23 / 12 : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  set q := NumberTheory.fermatQuotientRat p 2
  have hOddInt : Rat.IsModIntegral p
      (∑ j ∈ Finset.Icc 1 n, (1 : ℚ) / (2 * (j : ℚ) - 1)) :=
    Rat.isModIntegral_sum _ _ fun j hj ↦ by
      have hjI := Finset.mem_Icc.mp hj
      exact isModIntegral_inv_odd_p hp hp3 hjI.1 hjI.2
  have hProd := (odd_inv_modEq hp hp3).mul hOddInt
    ((Rat.isModIntegral_natCast p 2).mul ((isModIntegral_fq2 hp hp3).pow 2))
    (sum_harmonic_div_modEq_p hp hp3)
  have hY := (hProd.sub (Rat.QModEq.refl p
    ((1 / 2 : ℚ) * ∑ k ∈ Finset.range n, harmonic k ^ 2 / (2 * (k : ℚ) + 1)))).sub
    ((sum_altHarmonicSum_two_pred_div_odd_modEq hp hp3).mul_left
      (isModIntegral_frac hp hp3 1 1 0 (1 / 2))) |>.add
    ((sum_harmonic_sq_div_modEq hp hp3).mul_left (isModIntegral_frac hp hp3 1 1 0 (1 / 2)))
  have hY' := hY.congr (sum_harmonic_mul_two_mul_eq n).symm rfl
  exact ((qModEq_mul_int_p 2 hY').add
    (Rat.QModEq.refl p (∑ k ∈ Finset.range n, harmonic k ^ 2 / (2 * (k : ℚ) + 1)))).congr
    (by ring) (by dsimp only [q]; ring)

/-- For every prime $p > 3$,
$$\sum_{k=0}^{(p-3)/2} \frac{H_k^2}{2k + 1} \equiv 4 q_p(2)^3 + \frac{1}{4} B_{p-3} \pmod{p}.$$ -/
theorem sum_harmonic_sq_div_two_mul_add_one_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.range ((p - 1) / 2), harmonic k ^ 2 / (2 * (k : ℚ) + 1))
      (4 * NumberTheory.fermatQuotientRat p 2 ^ 3 + (1 / 4 : ℚ) * bernoulli (p - 3)) := by
  refine qModEq_cancel_two_three_p hp hp3 2 1 0 (by norm_num) ?_
  exact ((system_eq_one hp hp3).add (system_eq_two hp hp3)).congr
    (by push_cast; ring) (by push_cast; ring)

/-- For every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{H_k H_{2k}}{k} \equiv
  -\frac{4}{3} q_p(2)^3 + \frac{5}{6} B_{p-3} \pmod{p}.$$ -/
theorem sum_harmonic_mul_two_mul_div_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic k * harmonic (2 * k) / (k : ℚ))
      (-(4 / 3 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 +
        (5 / 6 : ℚ) * bernoulli (p - 3)) := by
  refine qModEq_cancel_two_three_p hp hp3 4 2 0 (by norm_num) ?_
  exact ((system_eq_two hp hp3).sub (system_eq_one hp hp3)).congr
    (by push_cast; ring) (by push_cast; ring)

end Papers.arxiv_2109_09877
