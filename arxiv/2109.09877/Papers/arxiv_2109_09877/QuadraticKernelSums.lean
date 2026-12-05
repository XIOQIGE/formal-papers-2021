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

public import Papers.arxiv_2109_09877.QuadraticHarmonicSums

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic and Second-Order Harmonic Kernel Sums Modulo $p$

This module formalizes Lemmas 3.5–3.8 of Guo-Shuai Mao and Zhi-Wei Sun,
*Proof of a conjectural supercongruence modulo $p^5$* (`arXiv:2109.09877v1`), evaluating the
five quadratic and second-order harmonic kernel sums over $1 \le k \le (p - 1)/2$ modulo $p$
for every prime $p > 3$ under standard Lean axioms:

1. **Pure quadratic harmonic kernel sum (`sum_kernel_mul_harmonic_sq_modEq`, Lemma 3.5)**:
   evaluates $\sum_{k=1}^{(p-1)/2} \frac{(p/2 - k) H_k^2}{(p + 1 - 2k)(p + 2k)} \pmod{p}$.
2. **Mixed harmonic kernel sum (`sum_kernel_mul_harmonic_mul_harmonic_two_mul_modEq`, Lemma 3.6)**:
   evaluates $\sum_{k=1}^{(p-1)/2} \frac{(p/2 - k) H_k H_{2k}}{(p + 1 - 2k)(p + 2k)} \pmod{p}$.
3. **Doubled-index quadratic harmonic kernel sum (`sum_kernel_mul_harmonic_two_mul_sq_modEq`,
   Lemma 3.7)**:
   evaluates $\sum_{k=1}^{(p-1)/2} \frac{(p/2 - k) H_{2k}^2}{(p + 1 - 2k)(p + 2k)} \pmod{p}$.
4. **Second-order harmonic kernel sums (`sum_kernel_mul_altHarmonicSum_two_two_mul_modEq`,
   `sum_kernel_mul_altHarmonicSum_two_modEq`, `sum_kernel_mul_altHarmonicSum_two_pair_modEq`,
   Lemma 3.8)**:
   evaluates the kernel sums weighted by $H(2; 2k)$ and $H(2; k)$ modulo $p$.

## Main declarations

- `Papers.arxiv_2109_09877.sum_kernel_mul_harmonic_sq_modEq`
- `Papers.arxiv_2109_09877.sum_kernel_mul_harmonic_mul_harmonic_two_mul_modEq`
- `Papers.arxiv_2109_09877.sum_kernel_mul_harmonic_two_mul_sq_modEq`
- `Papers.arxiv_2109_09877.sum_kernel_mul_altHarmonicSum_two_two_mul_modEq`
- `Papers.arxiv_2109_09877.sum_kernel_mul_altHarmonicSum_two_modEq`
- `Papers.arxiv_2109_09877.sum_kernel_mul_altHarmonicSum_two_pair_modEq`

## Source correspondence

- `main.tex`, Section 3 (`\label{Lemhk2}`, lines 386–408):
  `sum_kernel_mul_harmonic_sq_modEq`.
- `main.tex`, Section 3 (`\label{Lemhkh2k}`, lines 410–433):
  `sum_kernel_mul_harmonic_mul_harmonic_two_mul_modEq`.
- `main.tex`, Section 3 (`\label{Lemh2k2}`, lines 435–455):
  `sum_kernel_mul_harmonic_two_mul_sq_modEq`.
- `main.tex`, Section 3 (`\label{Lemh2kk}`, lines 456–483):
  `sum_kernel_mul_altHarmonicSum_two_two_mul_modEq`,
  `sum_kernel_mul_altHarmonicSum_two_modEq`,
  `sum_kernel_mul_altHarmonicSum_two_pair_modEq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_09877

/-! ### Arithmetic, Reflection, and Integrality Helpers -/

private lemma five_le_prime_three_lt' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : 5 ≤ p := by
  have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide : ¬ Nat.Prime 4)
  omega

private lemma coprime_pos_lt_prime' {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    k.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hkp)).symm

private lemma coprime_two_three_p' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (i j : ℕ) :
    (2 ^ i * 3 ^ j).Coprime p :=
  ((coprime_pos_lt_prime' hp (by decide) (by omega)).pow_left i).mul_left
    ((coprime_pos_lt_prime' hp (by decide) hp3).pow_left j)

private lemma isModIntegral_frac' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (a : ℤ) (i j : ℕ)
    (q : ℚ) (hq : q = (a : ℚ) / ((2 ^ i * 3 ^ j : ℕ) : ℚ) := by norm_num) :
    Rat.IsModIntegral p q :=
  ((Rat.isModIntegral_intCast p a).div_natCast
    (mul_ne_zero (pow_ne_zero i two_ne_zero) (pow_ne_zero j (by decide)))
    (coprime_two_three_p' hp hp3 i j)).congr hq.symm

private lemma qModEq_mul_int_p' {p : ℕ} (c : ℤ) {x y : ℚ} (h : Rat.QModEq p x y) :
    Rat.QModEq p ((c : ℚ) * x) ((c : ℚ) * y) :=
  h.mul_left (Rat.isModIntegral_intCast p c)

private lemma isModIntegral_fq2' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.IsModIntegral p (NumberTheory.fermatQuotientRat p 2) := by
  let : Fact p.Prime := ⟨hp⟩
  have hMod := (NumberTheory.fermatQuotientRat_two_modEq_harmonic (by omega : 2 < p)).of_dvd
    (dvd_pow_self p two_ne_zero)
  have hHn := NumberTheory.isModIntegral_harmonic_of_lt hp (by omega : (p - 1) / 2 < p)
  exact hMod.isModIntegral_left
    (((isModIntegral_frac' hp hp3 (-1) 1 0 (-(1 / 2))).mul hHn).add
      (((isModIntegral_frac' hp hp3 1 3 0 (1 / 8)).mul (Rat.isModIntegral_natCast p p)).mul
        (hHn.pow 2)))

private lemma isModIntegral_inv_lt_p' {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    Rat.IsModIntegral p ((1 : ℚ) / (k : ℚ)) :=
  (Rat.isModIntegral_one p).div_natCast (by omega) (coprime_pos_lt_prime' hp hk0 hkp)

private lemma two_mul_sub_one_ne_zero'' {j : ℕ} (hj1 : 1 ≤ j) : 2 * (j : ℚ) - 1 ≠ 0 := by
  have : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj1
  linarith

private lemma qModEq_prime_inv_sub_pow'' {p j : ℕ} (hp : p.Prime) (hj0 : 0 < j) (hjp : j < p)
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
      ((coprime_pos_lt_prime' hp (by omega) (by omega)).mul_left
        (coprime_pos_lt_prime' hp hj0 hjp)) hDiff
    exact ⟨hPair.1, hPair.2 (dvd_refl _)⟩
  have hIntL : Rat.IsModIntegral p (((p - j : ℕ) : ℚ)⁻¹) :=
    (isModIntegral_inv_lt_p' hp (by omega) (by omega)).congr (one_div _)
  exact (hBase.pow hIntL m).congr (inv_pow _ m) (by rw [neg_eq_neg_one_mul, mul_pow, inv_pow])

private lemma sum_Icc_reindex_half'' {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ k ∈ Finset.Icc 1 n, f k) = ∑ j ∈ Finset.Icc 1 n, f (n + 1 - j) :=
  Finset.sum_bij (fun k _ ↦ n + 1 - k)
    (fun k hk ↦ by have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun a ha b hb hab ↦ by
      have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
    (fun j hj ↦ by
      have := Finset.mem_Icc.mp hj
      exact ⟨n + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun k hk ↦ by have := Finset.mem_Icc.mp hk; rw [show n + 1 - (n + 1 - k) = k by omega])

private lemma Icc_succ_right'' {a n : ℕ} (han : a ≤ n + 1) :
    Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma altHarmonicSum_natCast_singleton'' {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    altHarmonicSum [(m : ℤ)] n = ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) ^ m)⁻¹ := by
  rw [altHarmonicSum_singleton, Int.sign_eq_one_of_pos (Nat.cast_pos.mpr hm), Int.natAbs_natCast]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [one_div]

private lemma harmonic_half_modEq_p' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (harmonic ((p - 1) / 2)) (-2 * NumberTheory.fermatQuotientRat p 2) := by
  have h3 := (altHarmonicSum_singleton_half_prime_one hp hp3).of_dvd
    (Nat.pow_dvd_pow p (by decide : 1 ≤ 3))
  rw [pow_one, altHarmonicSum_one_eq_harmonic] at h3
  set q := NumberTheory.fermatQuotientRat p 2
  set r := q ^ 2 - (2 / 3 : ℚ) * (p : ℚ) * q ^ 3 - (7 / 12 : ℚ) * (p : ℚ) * bernoulli (p - 3)
  have hBInt : Rat.IsModIntegral p (bernoulli (p - 3)) :=
    have := five_le_prime_three_lt' hp hp3
    isModIntegral_bernoulli_of_lt hp (by omega)
  have hrInt : Rat.IsModIntegral p r :=
    (((isModIntegral_fq2' hp hp3).pow 2).sub
      (((isModIntegral_frac' hp hp3 2 0 1 (2 / 3)).mul (Rat.isModIntegral_natCast p p)).mul
        ((isModIntegral_fq2' hp hp3).pow 3))).sub
      (((isModIntegral_frac' hp hp3 7 2 1 (7 / 12)).mul (Rat.isModIntegral_natCast p p)).mul
        hBInt)
  have hZ := Rat.qModEq_mul_prime_pow_zero hrInt (le_refl 1)
  rw [pow_one] at hZ
  exact h3.trans (((Rat.QModEq.refl p (-2 * q)).add hZ).congr
    (by dsimp only [q, r]; ring) (add_zero _))

private lemma harmonic_pred_modEq_zero' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (harmonic (p - 1)) 0 := by
  let : Fact p.Prime := ⟨hp⟩
  exact (NumberTheory.wolstenholme_harmonic_pred_prime_modEq_zero
    (five_le_prime_three_lt' hp hp3)).of_dvd (dvd_pow_self p two_ne_zero)

private lemma sum_harmonic_div_modEq_p' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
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
  have hSq := (harmonic_half_modEq_p' hp hp3).pow hHInt 2
  have hQ2 : Rat.QModEq p (altHarmonicSum [2] n) 0 := by
    rw [altHarmonicSum_two_eq_quadraticHarmonic]
    exact NumberTheory.quadraticHarmonic_half_pred_prime_modEq_zero
      (five_le_prime_three_lt' hp hp3)
  have hHalf := isModIntegral_frac' hp hp3 1 1 0 (1 / 2)
  exact ((hSq.mul_left hHalf).add (hQ2.mul_left hHalf)).congr rfl (by dsimp only [q]; ring)

private lemma altHarmonicSum_three_half_modEq' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [3] ((p - 1) / 2)) (-2 * bernoulli (p - 3)) := by
  have hp5 := five_le_prime_three_lt' hp hp3
  have hEq : altHarmonicSum [3] ((p - 1) / 2) =
      ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), ((k : ℚ) ^ 3)⁻¹ := by
    simpa using altHarmonicSum_natCast_singleton'' (m := 3) (by decide) ((p - 1) / 2)
  rw [hEq]
  exact (sum_inv_pow_half_prime_odd (a := 3) (by decide) ⟨1, by decide⟩ hp (by omega)).congr rfl
    (by push_cast; ring)

private lemma harmonic_half_sub_modEq' {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hj1 : 1 ≤ j)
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
        rw [Icc_succ_right'' (by omega), Finset.sum_insert (by simp), ← ih', ← hTerm]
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
      have hInv := qModEq_prime_inv_sub_pow'' hp (j := 2 * i - 1) (by omega) (by omega) 1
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
  exact ((harmonic_half_modEq_p' hp hp3).add hSum).congr rfl (by ring)

private lemma altHarmonicSum_two_half_sub_modEq' {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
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
        have hnSub : n = (n - 1) + 1 := by omega
        conv_lhs => arg 1; rw [hnSub]
        simp only [altHarmonicSum_two_eq_quadraticHarmonic, NumberTheory.quadraticHarmonic_succ]
        rw [← hnSub]
        field_simp [hnQ]; ring
      · have ih' := ih (by omega) (by omega)
        have hSub : n - m = (n - (m + 1)) + 1 := by omega
        have hTerm : (((n - m : ℕ) : ℚ) ^ 2)⁻¹ =
            (4 : ℚ) / ((p - (2 * (m + 1) - 1) : ℕ) : ℚ) ^ 2 := by
          have hEq : p - (2 * (m + 1) - 1) = 2 * (n - m) := by omega
          have hnQ : ((n - m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [hEq, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hnQ]; norm_num
        rw [Icc_succ_right'' (by omega), Finset.sum_insert (by simp), ← ih', ← hTerm]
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
      have hInv := qModEq_prime_inv_sub_pow'' hp (j := 2 * i - 1) (by omega) (by omega) 2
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
      (five_le_prime_three_lt' hp hp3)
  rw [hEq]
  exact (hQ0.add hSum).congr rfl (zero_add _)

private lemma altHarmonicSum_two_two_mul_step_eq' {k : ℕ} (hk1 : 1 ≤ k) :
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

private lemma sum_inv_mul_two_mul_sub_one_sq_modEq_p' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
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
    have huQ := two_mul_sub_one_ne_zero'' hk1
    field_simp [hkQ, huQ]; ring
  have hOddSq : Rat.QModEq p (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (2 * (k : ℚ) - 1) ^ 2) 0 := by
    obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
    have hp1 : 2 * n = p - 1 := by omega
    rw [sum_inv_two_mul_sub_one_sq, hp1]
    let : Fact p.Prime := ⟨hp⟩
    have h1 : Rat.QModEq p (altHarmonicSum [2] (p - 1)) 0 := by
      rw [altHarmonicSum_two_eq_quadraticHarmonic]
      exact NumberTheory.quadraticHarmonic_pred_prime_modEq_zero
        (five_le_prime_three_lt' hp hp3)
    have h2 : Rat.QModEq p (altHarmonicSum [2] n) 0 := by
      rw [altHarmonicSum_two_eq_quadraticHarmonic]
      exact NumberTheory.quadraticHarmonic_half_pred_prime_modEq_zero
        (five_le_prime_three_lt' hp hp3)
    exact (h1.sub (h2.mul_left (isModIntegral_frac' hp hp3 1 2 0 (1 / 4)))).congr rfl (by ring)
  rw [hSplit]
  exact ((qModEq_mul_int_p' 2 hOddSq).sub
    (sum_inv_mul_two_mul_sub_one_modEq hp hp3)).congr (by push_cast; rfl)
    (by push_cast; ring)

private lemma sum_altHarmonicSum_two_two_mul_div_modEq_p' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), altHarmonicSum [2] (2 * k) / (k : ℚ))
      (-(5 / 4 : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  have hEq : (∑ k ∈ Finset.Icc 1 n, altHarmonicSum [2] (2 * k) / (k : ℚ)) =
      (∑ k ∈ Finset.Icc 1 n, altHarmonicSum [2] (2 * k - 2) / (k : ℚ)) +
        (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1) ^ 2)) +
        (1 / 4 : ℚ) * altHarmonicSum [3] n := by
    rw [show altHarmonicSum [3] n = ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) ^ 3)⁻¹ by
          simpa using altHarmonicSum_natCast_singleton'' (m := 3) (by decide) n,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have huQ := two_mul_sub_one_ne_zero'' hk1
    rw [altHarmonicSum_two_two_mul_step_eq' hk1]; field_simp [hkQ, huQ]; ring
  rw [hEq]
  exact (((sum_altHarmonicSum_two_two_mul_sub_two_div_modEq hp hp3).add
    (sum_inv_mul_two_mul_sub_one_sq_modEq_p' hp hp3)).add
    ((altHarmonicSum_three_half_modEq' hp hp3).mul_left
      (isModIntegral_frac' hp hp3 1 2 0 (1 / 4)))).congr rfl (by ring)

/-! ### Reflection Identities and Remaining Auxiliary Sums Modulo $p$ -/

private lemma harmonic_two_mul_step_eq {k : ℕ} (hk1 : 1 ≤ k) :
    harmonic (2 * k) = harmonic (2 * k - 2) + 1 / (2 * (k : ℚ) - 1) + 1 / (2 * (k : ℚ)) := by
  have hStep1 : harmonic (2 * k - 1) = harmonic (2 * k - 2) + 1 / (2 * (k : ℚ) - 1) := by
    have h := harmonic_succ (2 * k - 2)
    rw [show (2 * k - 2) + 1 = 2 * k - 1 by omega, show ((2 * k - 1 : ℕ) : ℚ) =
      2 * (k : ℚ) - 1 by rw [Nat.cast_sub (by omega)]; push_cast; rfl] at h
    simpa [one_div] using h
  have hStep2 : harmonic (2 * k) = harmonic (2 * k - 1) + 1 / (2 * (k : ℚ)) := by
    have h := harmonic_succ (2 * k - 1)
    rw [show (2 * k - 1) + 1 = 2 * k by omega] at h
    simpa [one_div, Nat.cast_mul, Nat.cast_ofNat] using h
  rw [hStep2, hStep1]

private lemma harmonic_half_add_one_sub_modEq {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hj1 : 1 ≤ j)
    (hjn : j ≤ (p - 1) / 2) :
    Rat.QModEq p (harmonic ((p - 1) / 2 + 1 - j))
      (-2 * NumberTheory.fermatQuotientRat p 2 + 2 * harmonic (2 * j - 2) - harmonic j +
        1 / (j : ℚ)) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  set n := (p - 1) / 2
  have hSucc : harmonic (n + 1 - j) =
      harmonic (n - j) + (2 : ℚ) * (((p - (2 * j - 1) : ℕ) : ℚ)⁻¹) := by
    have hSub : n + 1 - j = (n - j) + 1 := by omega
    have hSubEq : n - j + 1 = n + 1 - j := by omega
    have hEq : p - (2 * j - 1) = 2 * (n + 1 - j) := by omega
    conv_lhs => rw [hSub, harmonic_succ]
    congr 1
    rw [hEq, hSubEq, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have hInv : Rat.QModEq p ((2 : ℚ) * (((p - (2 * j - 1) : ℕ) : ℚ)⁻¹))
      (-((2 : ℚ) / (2 * (j : ℚ) - 1))) := by
    have hBase := qModEq_prime_inv_sub_pow'' hp (j := 2 * j - 1) (by omega) (by omega) 1
    simp only [pow_one, neg_one_mul] at hBase
    have huQ : ((2 * j - 1 : ℕ) : ℚ) = 2 * (j : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [huQ] at hBase
    exact (hBase.mul_left (Rat.isModIntegral_natCast p 2)).congr (by push_cast; rfl)
      (by push_cast; ring)
  rw [hSucc]
  refine ((harmonic_half_sub_modEq' hp hp3 hj1 hjn).add hInv).congr rfl ?_
  have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have huQ := two_mul_sub_one_ne_zero'' hj1
  rw [harmonic_two_mul_step_eq hj1]
  field_simp [hjQ, huQ]; ring

private lemma harmonic_pred_sub_modEq_p {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : m < p) :
    Rat.QModEq p (harmonic (p - 1 - m)) (harmonic m) := by
  have hTail : harmonic (p - 1) - harmonic (p - 1 - m) =
      ∑ i ∈ Finset.Icc 1 m, ((p - i : ℕ) : ℚ)⁻¹ := by
    induction m with
    | zero => simp
    | succ r ih =>
      have hSub : p - 1 - r = (p - 1 - (r + 1)) + 1 := by omega
      have hSub2 : p - 1 - r = p - (r + 1) := by omega
      rw [Icc_succ_right'' (by omega), Finset.sum_insert (by simp), ← ih (by omega), ← hSub2]
      conv_rhs => rw [hSub, harmonic_succ]
      ring
  have hEq : harmonic (p - 1 - m) =
      harmonic (p - 1) + ∑ i ∈ Finset.Icc 1 m, (-(((p - i : ℕ) : ℚ)⁻¹)) := by
    rw [Finset.sum_neg_distrib, ← hTail]; ring
  have hSum : Rat.QModEq p
      (∑ i ∈ Finset.Icc 1 m, (-(((p - i : ℕ) : ℚ)⁻¹))) (harmonic m) := by
    have hTerm : ∀ i ∈ Finset.Icc 1 m,
        Rat.QModEq p (-(((p - i : ℕ) : ℚ)⁻¹)) ((1 : ℚ) / (i : ℚ)) := fun i hi ↦ by
      have hiI := Finset.mem_Icc.mp hi
      have hInv := qModEq_prime_inv_sub_pow'' hp (j := i) hiI.1 (by omega) 1
      simp only [pow_one, neg_one_mul] at hInv
      exact hInv.neg.congr rfl (by simp [one_div])
    refine (Rat.QModEq.sum _ hTerm).congr rfl ?_
    have h1 := altHarmonicSum_singleton 1 m
    rw [altHarmonicSum_one_eq_harmonic] at h1; simpa using h1.symm
  rw [hEq]
  exact ((harmonic_pred_modEq_zero' hp hp3).add hSum).congr rfl (zero_add _)

private lemma harmonic_two_mul_half_add_one_sub_modEq {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hj1 : 1 ≤ j) (hjn : j ≤ (p - 1) / 2) :
    Rat.QModEq p (harmonic (2 * ((p - 1) / 2 + 1 - j))) (harmonic (2 * j - 2)) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hn : (p - 1) / 2 = h := by omega
  rw [show 2 * ((p - 1) / 2 + 1 - j) = p - 1 - (2 * j - 2) by omega]
  exact harmonic_pred_sub_modEq_p hp hp3 (by omega)

private lemma altHarmonicSum_two_pred_sub_modEq {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hm : m < p) :
    Rat.QModEq p (altHarmonicSum [2] (p - 1 - m)) (-altHarmonicSum [2] m) := by
  have hTail : altHarmonicSum [2] (p - 1) - altHarmonicSum [2] (p - 1 - m) =
      ∑ i ∈ Finset.Icc 1 m, (((p - i : ℕ) : ℚ) ^ 2)⁻¹ := by
    induction m with
    | zero => simp
    | succ r ih =>
      have hSub : p - 1 - r = (p - 1 - (r + 1)) + 1 := by omega
      have hSub2 : p - 1 - r = p - (r + 1) := by omega
      rw [Icc_succ_right'' (by omega), Finset.sum_insert (by simp), ← ih (by omega), ← hSub2]
      conv_rhs => rw [hSub]
      simp only [altHarmonicSum_two_eq_quadraticHarmonic, NumberTheory.quadraticHarmonic_succ]
      ring
  have hEq : altHarmonicSum [2] (p - 1 - m) =
      altHarmonicSum [2] (p - 1) + ∑ i ∈ Finset.Icc 1 m, (-(((p - i : ℕ) : ℚ) ^ 2)⁻¹) := by
    rw [Finset.sum_neg_distrib, ← hTail]; ring
  have hSum : Rat.QModEq p
      (∑ i ∈ Finset.Icc 1 m, (-(((p - i : ℕ) : ℚ) ^ 2)⁻¹))
      (-altHarmonicSum [2] m) := by
    have hTerm : ∀ i ∈ Finset.Icc 1 m,
        Rat.QModEq p (-(((p - i : ℕ) : ℚ) ^ 2)⁻¹) (-(((i : ℚ) ^ 2)⁻¹)) := fun i hi ↦ by
      have hiI := Finset.mem_Icc.mp hi
      have hInv := qModEq_prime_inv_sub_pow'' hp (j := i) hiI.1 (by omega) 2
      simp only [neg_one_sq, one_mul] at hInv
      exact hInv.neg
    refine (Rat.QModEq.sum _ hTerm).congr rfl ?_
    rw [Finset.sum_neg_distrib]
    congr 1
    simpa using (altHarmonicSum_natCast_singleton'' (m := 2) (by decide) m).symm
  have hQ0 : Rat.QModEq p (altHarmonicSum [2] (p - 1)) 0 := by
    let : Fact p.Prime := ⟨hp⟩
    rw [altHarmonicSum_two_eq_quadraticHarmonic]
    exact NumberTheory.quadraticHarmonic_pred_prime_modEq_zero (five_le_prime_three_lt' hp hp3)
  rw [hEq]
  exact (hQ0.add hSum).congr rfl (zero_add _)

private lemma altHarmonicSum_two_half_add_one_sub_modEq {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hj1 : 1 ≤ j) (hjn : j ≤ (p - 1) / 2) :
    Rat.QModEq p (altHarmonicSum [2] ((p - 1) / 2 + 1 - j))
      (-4 * altHarmonicSum [2] (2 * j) + altHarmonicSum [2] j +
        4 / (2 * (j : ℚ) - 1) ^ 2) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  set n := (p - 1) / 2
  have hSucc : altHarmonicSum [2] (n + 1 - j) =
      altHarmonicSum [2] (n - j) + (4 : ℚ) * (((p - (2 * j - 1) : ℕ) : ℚ) ^ 2)⁻¹ := by
    have hSub : n + 1 - j = (n - j) + 1 := by omega
    have hSubEq : n - j + 1 = n + 1 - j := by omega
    have hEq : p - (2 * j - 1) = 2 * (n + 1 - j) := by omega
    conv_lhs => rw [hSub]
    simp only [altHarmonicSum_two_eq_quadraticHarmonic, NumberTheory.quadraticHarmonic_succ]
    congr 1
    rw [hEq, hSubEq, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    field_simp; norm_num
  have hInv : Rat.QModEq p ((4 : ℚ) * (((p - (2 * j - 1) : ℕ) : ℚ) ^ 2)⁻¹)
      (4 / (2 * (j : ℚ) - 1) ^ 2) := by
    have hBase := qModEq_prime_inv_sub_pow'' hp (j := 2 * j - 1) (by omega) (by omega) 2
    have huQ : ((2 * j - 1 : ℕ) : ℚ) = 2 * (j : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [huQ] at hBase
    exact (hBase.mul_left (Rat.isModIntegral_natCast p 4)).congr (by push_cast; rfl)
      (by push_cast; norm_num; ring)
  rw [hSucc]
  refine ((altHarmonicSum_two_half_sub_modEq' hp hp3 hj1 hjn).add hInv).congr rfl ?_
  have hjSub : j = (j - 1) + 1 := by omega
  have hjEq : (j - 1) + 1 = j := by omega
  have hJ : altHarmonicSum [2] j = altHarmonicSum [2] (j - 1) + 1 / (j : ℚ) ^ 2 := by
    conv_lhs => rw [hjSub]
    simp only [altHarmonicSum_two_eq_quadraticHarmonic, NumberTheory.quadraticHarmonic_succ]
    rw [hjEq]; ring
  rw [altHarmonicSum_two_two_mul_step_eq' hj1, hJ]

private lemma div_mul_two_mul_sub_one_eq {k : ℕ} (hk1 : 1 ≤ k) (a : ℚ) :
    a / ((k : ℚ) * (2 * (k : ℚ) - 1)) =
      2 * (a / (2 * (k : ℚ) - 1)) - a / (k : ℚ) := by
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have huQ := two_mul_sub_one_ne_zero'' hk1
  rw [← mul_div_assoc, div_sub_div _ _ huQ hkQ]
  congr 1 <;> ring

private lemma sum_harmonic_div_mul_odd_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic k / ((k : ℚ) * (2 * (k : ℚ) - 1)))
      (8 * NumberTheory.fermatQuotientRat p 2 -
        6 * NumberTheory.fermatQuotientRat p 2 ^ 2) := by
  set n := (p - 1) / 2
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hSplit : (∑ k ∈ Finset.Icc 1 n, harmonic k / ((k : ℚ) * (2 * (k : ℚ) - 1))) =
      2 * (∑ k ∈ Finset.Icc 1 n, harmonic k / (2 * (k : ℚ) - 1)) -
        ∑ k ∈ Finset.Icc 1 n, harmonic k / (k : ℚ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk ↦
      div_mul_two_mul_sub_one_eq (Finset.mem_Icc.mp hk).1 (harmonic k)
  rw [hSplit]
  have hReidx : (2 * ∑ k ∈ Finset.Icc 1 n, harmonic k / (2 * (k : ℚ) - 1)) =
      ∑ j ∈ Finset.Icc 1 n, 2 * harmonic (n + 1 - j) * (((p - 2 * j : ℕ) : ℚ)⁻¹) := by
    rw [Finset.mul_sum, sum_Icc_reindex_half'' n]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjI := Finset.mem_Icc.mp hj
    have hNat : 2 * (n + 1 - j) = p - 2 * j + 1 := by omega
    have hCast : (2 : ℚ) * ((n + 1 - j : ℕ) : ℚ) = ((p - 2 * j : ℕ) : ℚ) + 1 := by
      exact_mod_cast hNat
    have hSub : 2 * ((n + 1 - j : ℕ) : ℚ) - 1 = ((p - 2 * j : ℕ) : ℚ) := by linarith
    rw [hSub, div_eq_mul_inv]; ring
  have hFirst : Rat.QModEq p (2 * ∑ k ∈ Finset.Icc 1 n, harmonic k / (2 * (k : ℚ) - 1))
      (-(∑ j ∈ Finset.Icc 1 n, harmonic (n + 1 - j) / (j : ℚ))) := by
    rw [hReidx, ← Finset.sum_neg_distrib]
    refine Rat.QModEq.sum (Finset.Icc 1 n) fun j hj ↦ ?_
    have hjI := Finset.mem_Icc.mp hj
    have hInv := qModEq_prime_inv_sub_pow'' hp (j := 2 * j) (by omega) (by omega) 1
    simp only [pow_one, neg_one_mul] at hInv
    push_cast at hInv
    let : Fact p.Prime := ⟨hp⟩
    have hHInt : Rat.IsModIntegral p (2 * harmonic (n + 1 - j)) :=
      (Rat.isModIntegral_natCast p 2).mul
        (NumberTheory.isModIntegral_harmonic_of_lt hp (by omega))
    refine (hInv.mul_left hHInt).congr rfl ?_
    have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hjQ]
  exact ((hFirst.trans (sum_harmonic_half_add_one_sub_div_modEq hp hp3).neg).sub
    (sum_harmonic_div_modEq_p' hp hp3)).congr rfl (by ring)

private lemma sum_harmonic_two_mul_sub_two_div_sq_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k - 2) / ((k : ℚ) ^ 2))
      (-8 * NumberTheory.fermatQuotientRat p 2 + (5 / 2 : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  have hEq : (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k - 2) / ((k : ℚ) ^ 2)) =
      (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k) / ((k : ℚ) ^ 2)) -
        (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / ((k : ℚ) ^ 2 * (2 * (k : ℚ) - 1))) -
        (1 / 2 : ℚ) * altHarmonicSum [3] n := by
    rw [show altHarmonicSum [3] n = ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) ^ 3)⁻¹ by
          simpa using altHarmonicSum_natCast_singleton'' (m := 3) (by decide) n,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have huQ := two_mul_sub_one_ne_zero'' hk1
    rw [harmonic_two_mul_step_eq hk1]; field_simp [hkQ, huQ]; ring
  rw [hEq]
  exact (((sum_harmonic_two_mul_div_sq_modEq hp hp3).sub
    (sum_inv_sq_mul_two_mul_sub_one_modEq hp hp3)).sub
    ((altHarmonicSum_three_half_modEq' hp hp3).mul_left
      (isModIntegral_frac' hp hp3 1 1 0 (1 / 2)))).congr rfl (by ring)

private lemma sum_harmonic_two_mul_sub_two_sq_div_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k - 2) ^ 2 / (k : ℚ))
      (-4 * NumberTheory.fermatQuotientRat p 2 +
        4 * NumberTheory.fermatQuotientRat p 2 ^ 2 -
        (2 / 3 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 -
        (4 / 3 : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  have hEq : (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k - 2) ^ 2 / (k : ℚ)) =
      (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k) ^ 2 / (k : ℚ)) -
        2 * (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k) / ((k : ℚ) * (2 * (k : ℚ) - 1))) -
        (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k) / ((k : ℚ) ^ 2)) +
        (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1) ^ 2)) +
        (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / ((k : ℚ) ^ 2 * (2 * (k : ℚ) - 1))) +
        (1 / 4 : ℚ) * altHarmonicSum [3] n := by
    rw [show altHarmonicSum [3] n = ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) ^ 3)⁻¹ by
          simpa using altHarmonicSum_natCast_singleton'' (m := 3) (by decide) n,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have huQ := two_mul_sub_one_ne_zero'' hk1
    have hSub : harmonic (2 * k - 2) =
        harmonic (2 * k) - 1 / (2 * (k : ℚ) - 1) - 1 / (2 * (k : ℚ)) := by
      have := harmonic_two_mul_step_eq hk1; linarith
    rw [hSub]; field_simp [hkQ, huQ]; ring
  rw [hEq]
  exact ((((((sum_harmonic_two_mul_sq_div_modEq' hp hp3).sub
    (qModEq_mul_int_p' 2 (sum_harmonic_two_mul_div_mul_odd_modEq' hp hp3))).sub
    (sum_harmonic_two_mul_div_sq_modEq hp hp3)).add
    (sum_inv_mul_two_mul_sub_one_sq_modEq_p' hp hp3)).add
    (sum_inv_sq_mul_two_mul_sub_one_modEq hp hp3)).add
    ((altHarmonicSum_three_half_modEq' hp hp3).mul_left
      (isModIntegral_frac' hp hp3 1 2 0 (1 / 4)))).congr
    (by push_cast; rfl) (by push_cast; ring)
where
  sum_harmonic_two_mul_div_mul_odd_modEq' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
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
      have huQ := two_mul_sub_one_ne_zero'' hk1
      rw [harmonic_two_mul_step_eq hk1]; field_simp [hkQ, huQ]
    rw [hEq]
    exact (((sum_harmonic_two_mul_sub_two_div_mul_modEq hp hp3).add
      (sum_inv_mul_two_mul_sub_one_sq_modEq_p' hp hp3)).add
      ((sum_inv_sq_mul_two_mul_sub_one_modEq hp hp3).mul_left
        (isModIntegral_frac' hp hp3 1 1 0 (1 / 2)))).congr rfl (by ring)
  sum_harmonic_two_mul_sq_div_modEq' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
      Rat.QModEq p
        (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k) ^ 2 / (k : ℚ))
        (-(2 / 3 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 +
          (2 / 3 : ℚ) * bernoulli (p - 3)) := by
    have hId : (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k) ^ 2 / (k : ℚ)) =
        (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k) * harmonic (2 * k - 2) / (k : ℚ)) +
          (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k) / ((k : ℚ) * (2 * (k : ℚ) - 1))) +
          (1 / 2 : ℚ) *
            (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k) / ((k : ℚ) ^ 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have huQ := two_mul_sub_one_ne_zero'' hk1
      rw [harmonic_two_mul_step_eq hk1]; field_simp [hkQ, huQ]
    rw [hId]
    exact (((sum_harmonic_two_mul_mul_sub_two_div_modEq hp hp3).add
      (sum_harmonic_two_mul_div_mul_odd_modEq' hp hp3)).add
      ((sum_harmonic_two_mul_div_sq_modEq hp hp3).mul_left
        (isModIntegral_frac' hp hp3 1 1 0 (1 / 2)))).congr rfl (by ring)

private lemma sum_harmonic_mul_harmonic_two_mul_sub_two_div_modEq {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic k * harmonic (2 * k - 2) / (k : ℚ))
      (-8 * NumberTheory.fermatQuotientRat p 2 +
        6 * NumberTheory.fermatQuotientRat p 2 ^ 2 -
        (4 / 3 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 +
        (13 / 12 : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  have hEq : (∑ k ∈ Finset.Icc 1 n, harmonic k * harmonic (2 * k - 2) / (k : ℚ)) =
      (∑ k ∈ Finset.Icc 1 n, harmonic k * harmonic (2 * k) / (k : ℚ)) -
        (∑ k ∈ Finset.Icc 1 n, harmonic k / ((k : ℚ) * (2 * (k : ℚ) - 1))) -
        (1 / 2 : ℚ) * (∑ k ∈ Finset.Icc 1 n, harmonic k / ((k : ℚ) ^ 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have huQ := two_mul_sub_one_ne_zero'' hk1
    have hSub : harmonic (2 * k - 2) =
        harmonic (2 * k) - 1 / (2 * (k : ℚ) - 1) - 1 / (2 * (k : ℚ)) := by
      have := harmonic_two_mul_step_eq hk1; linarith
    rw [hSub]; field_simp [hkQ, huQ]
  rw [hEq]
  exact (((sum_harmonic_mul_two_mul_div_modEq hp hp3).sub
    (sum_harmonic_div_mul_odd_modEq hp hp3)).sub
    ((sum_harmonic_div_sq_modEq hp hp3).mul_left
      (isModIntegral_frac' hp hp3 1 1 0 (1 / 2)))).congr rfl (by ring)

/-! ### Lemmas 3.5–3.8: Quadratic and Second-Order Kernel Sums Modulo $p$ -/

/-- **Lemma 3.5** of Mao and Sun (`arXiv:2109.09877v1`): for every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{(p/2 - k) H_k^2}{(p + 1 - 2k)(p + 2k)} \equiv
  4 q_p(2) - 6 q_p(2)^2 + 2 q_p(2)^3 + \frac{1}{8} B_{p-3} \pmod{p}.$$ -/
theorem sum_kernel_mul_harmonic_sq_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        (((p : ℚ) / 2 - (k : ℚ)) * harmonic k ^ 2) /
          (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      (4 * NumberTheory.fermatQuotientRat p 2 -
        6 * NumberTheory.fermatQuotientRat p 2 ^ 2 +
        2 * NumberTheory.fermatQuotientRat p 2 ^ 3 +
        (1 / 8 : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  set q := NumberTheory.fermatQuotientRat p 2
  let : Fact p.Prime := ⟨hp⟩
  have hKernel := sum_kernel_mul_modEq hp hp3 (fun k ↦ harmonic k ^ 2) fun k hk ↦
    (NumberTheory.isModIntegral_harmonic_of_lt (k := k) hp
      (by have := (Finset.mem_Icc.mp hk).2; omega)).pow 2
  have hTerm : ∀ j ∈ Finset.Icc 1 n,
      Rat.QModEq p (harmonic (n + 1 - j) ^ 2 / (j : ℚ))
        (4 * q ^ 2 * ((1 : ℚ) / (j : ℚ)) -
          8 * q * (harmonic (2 * j - 2) / (j : ℚ)) +
          4 * q * (harmonic j / (j : ℚ)) +
          4 * (harmonic (2 * j - 2) ^ 2 / (j : ℚ)) -
          4 * (harmonic j * harmonic (2 * j - 2) / (j : ℚ)) +
          (harmonic j ^ 2 / (j : ℚ)) -
          4 * q * ((1 : ℚ) / ((j : ℚ) ^ 2)) +
          4 * (harmonic (2 * j - 2) / ((j : ℚ) ^ 2)) -
          2 * (harmonic j / ((j : ℚ) ^ 2)) +
          ((1 : ℚ) / ((j : ℚ) ^ 3))) := by
    intro j hj
    have hjI := Finset.mem_Icc.mp hj
    have hHInt : Rat.IsModIntegral p (harmonic (n + 1 - j)) :=
      NumberTheory.isModIntegral_harmonic_of_lt hp (by omega)
    have hSq := (harmonic_half_add_one_sub_modEq hp hp3 hjI.1 hjI.2).pow hHInt 2
    refine (hSq.mul_right (isModIntegral_inv_lt_p' hp hjI.1 (by omega))).congr
      (mul_one_div _ _) ?_
    have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [q]; field_simp [hjQ]; ring
  have hSum : Rat.QModEq p (∑ j ∈ Finset.Icc 1 n, harmonic (n + 1 - j) ^ 2 / (j : ℚ))
      (4 * q ^ 2 * harmonic n -
        8 * q * (∑ j ∈ Finset.Icc 1 n, harmonic (2 * j - 2) / (j : ℚ)) +
        4 * q * (∑ j ∈ Finset.Icc 1 n, harmonic j / (j : ℚ)) +
        4 * (∑ j ∈ Finset.Icc 1 n, harmonic (2 * j - 2) ^ 2 / (j : ℚ)) -
        4 * (∑ j ∈ Finset.Icc 1 n, harmonic j * harmonic (2 * j - 2) / (j : ℚ)) +
        (∑ j ∈ Finset.Icc 1 n, harmonic j ^ 2 / (j : ℚ)) -
        4 * q * altHarmonicSum [2] n +
        4 * (∑ j ∈ Finset.Icc 1 n, harmonic (2 * j - 2) / ((j : ℚ) ^ 2)) -
        2 * (∑ j ∈ Finset.Icc 1 n, harmonic j / ((j : ℚ) ^ 2)) +
        altHarmonicSum [3] n) := by
    refine (Rat.QModEq.sum (Finset.Icc 1 n) hTerm).congr rfl ?_
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib]
    rw [show (∑ j ∈ Finset.Icc 1 n, (1 : ℚ) / (j : ℚ)) = harmonic n by
          have h := altHarmonicSum_singleton 1 n; rw [altHarmonicSum_one_eq_harmonic] at h
          simpa using h.symm,
      show (∑ j ∈ Finset.Icc 1 n, (1 : ℚ) / ((j : ℚ) ^ 2)) = altHarmonicSum [2] n by
          simpa [one_div] using (altHarmonicSum_natCast_singleton'' (m := 2) (by decide) n).symm,
      show (∑ j ∈ Finset.Icc 1 n, (1 : ℚ) / ((j : ℚ) ^ 3)) = altHarmonicSum [3] n by
          simpa [one_div] using (altHarmonicSum_natCast_singleton'' (m := 3) (by decide) n).symm]
  have hQInt := isModIntegral_fq2' hp hp3
  have hT1 := (harmonic_half_modEq_p' hp hp3).mul_left
    ((Rat.isModIntegral_natCast p 4).mul (hQInt.pow 2))
  have hT2 := (sum_harmonic_two_mul_sub_two_div_modEq hp hp3).mul_left
    ((Rat.isModIntegral_natCast p 8).mul hQInt)
  have hT3 := (sum_harmonic_div_modEq_p' hp hp3).mul_left
    ((Rat.isModIntegral_natCast p 4).mul hQInt)
  have hT4 := qModEq_mul_int_p' 4 (sum_harmonic_two_mul_sub_two_sq_div_modEq hp hp3)
  have hT5 := qModEq_mul_int_p' 4 (sum_harmonic_mul_harmonic_two_mul_sub_two_div_modEq hp hp3)
  have hT7 : Rat.QModEq p (4 * q * altHarmonicSum [2] n) 0 := by
    have h0 : Rat.QModEq p (altHarmonicSum [2] n) 0 := by
      rw [altHarmonicSum_two_eq_quadraticHarmonic]
      exact NumberTheory.quadraticHarmonic_half_pred_prime_modEq_zero
        (five_le_prime_three_lt' hp hp3)
    exact (h0.mul_left ((Rat.isModIntegral_natCast p 4).mul hQInt)).congr rfl (mul_zero _)
  have hT8 := qModEq_mul_int_p' 4 (sum_harmonic_two_mul_sub_two_div_sq_modEq hp hp3)
  have hT9 := qModEq_mul_int_p' 2 (sum_harmonic_div_sq_modEq hp hp3)
  have hComb := (((((((((hT1.sub hT2).add hT3).add hT4).sub hT5).add
    (sum_harmonic_sq_div_modEq hp hp3)).sub hT7).add hT8).sub hT9).add
    (altHarmonicSum_three_half_modEq' hp hp3))
  exact (hKernel.trans ((hSum.trans hComb).mul_left
    (isModIntegral_frac' hp hp3 1 2 0 (1 / 4)).neg)).congr rfl
    (by dsimp only [q]; push_cast; ring)

/-- **Lemma 3.6** of Mao and Sun (`arXiv:2109.09877v1`): for every prime
$p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{(p/2 - k) H_k H_{2k}}{(p + 1 - 2k)(p + 2k)} \equiv
  2 q_p(2) - \frac{5}{2} q_p(2)^2 + \frac{1}{2} q_p(2)^3 + \frac{5}{16} B_{p-3} \pmod{p}.$$ -/
theorem sum_kernel_mul_harmonic_mul_harmonic_two_mul_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        (((p : ℚ) / 2 - (k : ℚ)) * (harmonic k * harmonic (2 * k))) /
          (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      (2 * NumberTheory.fermatQuotientRat p 2 -
        (5 / 2 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2 +
        (1 / 2 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 +
        (5 / 16 : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  set q := NumberTheory.fermatQuotientRat p 2
  let : Fact p.Prime := ⟨hp⟩
  have hKernel := sum_kernel_mul_modEq hp hp3 (fun k ↦ harmonic k * harmonic (2 * k)) fun k hk ↦
    (NumberTheory.isModIntegral_harmonic_of_lt (k := k) hp
      (by have := (Finset.mem_Icc.mp hk).2; omega)).mul
      (NumberTheory.isModIntegral_harmonic_of_lt (k := 2 * k) hp
        (by have := (Finset.mem_Icc.mp hk).2; omega))
  have hTerm : ∀ j ∈ Finset.Icc 1 n,
      Rat.QModEq p (harmonic (n + 1 - j) * harmonic (2 * (n + 1 - j)) / (j : ℚ))
        (-2 * q * (harmonic (2 * j - 2) / (j : ℚ)) +
          2 * (harmonic (2 * j - 2) ^ 2 / (j : ℚ)) -
          (harmonic j * harmonic (2 * j - 2) / (j : ℚ)) +
          (harmonic (2 * j - 2) / ((j : ℚ) ^ 2))) := by
    intro j hj
    have hjI := Finset.mem_Icc.mp hj
    have hHInt : Rat.IsModIntegral p (harmonic (n + 1 - j)) :=
      NumberTheory.isModIntegral_harmonic_of_lt hp (by omega)
    have hRInt : Rat.IsModIntegral p (harmonic (2 * j - 2)) :=
      NumberTheory.isModIntegral_harmonic_of_lt hp (by omega)
    have hProd := (harmonic_half_add_one_sub_modEq hp hp3 hjI.1 hjI.2).mul hHInt hRInt
      (harmonic_two_mul_half_add_one_sub_modEq hp hp3 hjI.1 hjI.2)
    refine (hProd.mul_right (isModIntegral_inv_lt_p' hp hjI.1 (by omega))).congr
      (mul_one_div _ _) ?_
    have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [q]; field_simp [hjQ]
  have hSum : Rat.QModEq p
      (∑ j ∈ Finset.Icc 1 n, harmonic (n + 1 - j) * harmonic (2 * (n + 1 - j)) / (j : ℚ))
      (-2 * q * (∑ j ∈ Finset.Icc 1 n, harmonic (2 * j - 2) / (j : ℚ)) +
        2 * (∑ j ∈ Finset.Icc 1 n, harmonic (2 * j - 2) ^ 2 / (j : ℚ)) -
        (∑ j ∈ Finset.Icc 1 n, harmonic j * harmonic (2 * j - 2) / (j : ℚ)) +
        (∑ j ∈ Finset.Icc 1 n, harmonic (2 * j - 2) / ((j : ℚ) ^ 2))) := by
    refine (Rat.QModEq.sum (Finset.Icc 1 n) hTerm).congr rfl ?_
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib]
  have hT1 := (sum_harmonic_two_mul_sub_two_div_modEq hp hp3).mul_left
    ((Rat.isModIntegral_intCast p (-2)).mul (isModIntegral_fq2' hp hp3))
  have hT2 := qModEq_mul_int_p' 2 (sum_harmonic_two_mul_sub_two_sq_div_modEq hp hp3)
  have hComb := ((hT1.add hT2).sub
    (sum_harmonic_mul_harmonic_two_mul_sub_two_div_modEq hp hp3)).add
    (sum_harmonic_two_mul_sub_two_div_sq_modEq hp hp3)
  exact (hKernel.trans ((hSum.trans hComb).mul_left
    (isModIntegral_frac' hp hp3 1 2 0 (1 / 4)).neg)).congr rfl
    (by dsimp only [q]; push_cast; ring)

/-- **Lemma 3.7** of Mao and Sun (`arXiv:2109.09877v1`): for every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{(p/2 - k) H_{2k}^2}{(p + 1 - 2k)(p + 2k)} \equiv
  q_p(2) - q_p(2)^2 + \frac{1}{6} q_p(2)^3 + \frac{1}{3} B_{p-3} \pmod{p}.$$ -/
theorem sum_kernel_mul_harmonic_two_mul_sq_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        (((p : ℚ) / 2 - (k : ℚ)) * harmonic (2 * k) ^ 2) /
          (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      (NumberTheory.fermatQuotientRat p 2 -
        NumberTheory.fermatQuotientRat p 2 ^ 2 +
        (1 / 6 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 +
        (1 / 3 : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  let : Fact p.Prime := ⟨hp⟩
  have hKernel := sum_kernel_mul_modEq hp hp3 (fun k ↦ harmonic (2 * k) ^ 2) fun k hk ↦
    (NumberTheory.isModIntegral_harmonic_of_lt (k := 2 * k) hp
      (by have := (Finset.mem_Icc.mp hk).2; omega)).pow 2
  have hSum : Rat.QModEq p
      (∑ j ∈ Finset.Icc 1 n, harmonic (2 * (n + 1 - j)) ^ 2 / (j : ℚ))
      (∑ j ∈ Finset.Icc 1 n, harmonic (2 * j - 2) ^ 2 / (j : ℚ)) := by
    refine Rat.QModEq.sum (Finset.Icc 1 n) fun j hj ↦ ?_
    have hjI := Finset.mem_Icc.mp hj
    have hHInt : Rat.IsModIntegral p (harmonic (2 * (n + 1 - j))) :=
      NumberTheory.isModIntegral_harmonic_of_lt hp (by omega)
    have hSq := (harmonic_two_mul_half_add_one_sub_modEq hp hp3 hjI.1 hjI.2).pow hHInt 2
    exact (hSq.mul_right (isModIntegral_inv_lt_p' hp hjI.1 (by omega))).congr
      (mul_one_div _ _) (mul_one_div _ _)
  exact (hKernel.trans ((hSum.trans (sum_harmonic_two_mul_sub_two_sq_div_modEq hp hp3)).mul_left
    (isModIntegral_frac' hp hp3 1 2 0 (1 / 4)).neg)).congr rfl (by ring)

/-- First part of **Lemma 3.8** of Mao and Sun (`arXiv:2109.09877v1`): for every
prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{(p/2 - k) H(2; 2k)}{(p + 1 - 2k)(p + 2k)} \equiv
  q_p(2) - \frac{3}{16} B_{p-3} \pmod{p}.$$ -/
theorem sum_kernel_mul_altHarmonicSum_two_two_mul_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        (((p : ℚ) / 2 - (k : ℚ)) * altHarmonicSum [2] (2 * k)) /
          (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      (NumberTheory.fermatQuotientRat p 2 - (3 / 16 : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hKernel := sum_kernel_mul_modEq hp hp3 (fun k ↦ altHarmonicSum [2] (2 * k)) fun k hk ↦
    isModIntegral_altHarmonicSum_of_lt hp (by have := (Finset.mem_Icc.mp hk).2; omega) [2]
  have hSum : Rat.QModEq p
      (∑ j ∈ Finset.Icc 1 n, altHarmonicSum [2] (2 * (n + 1 - j)) / (j : ℚ))
      (-(∑ j ∈ Finset.Icc 1 n, altHarmonicSum [2] (2 * j - 2) / (j : ℚ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Rat.QModEq.sum (Finset.Icc 1 n) fun j hj ↦ ?_
    have hjI := Finset.mem_Icc.mp hj
    have hEq : 2 * (n + 1 - j) = p - 1 - (2 * j - 2) := by omega
    have hRef := (altHarmonicSum_two_pred_sub_modEq hp hp3 (m := 2 * j - 2) (by omega)).congr
      (by rw [← hEq]) rfl
    exact (hRef.mul_right (isModIntegral_inv_lt_p' hp hjI.1 (by omega))).congr
      (mul_one_div _ _) (by ring)
  exact (hKernel.trans
    ((hSum.trans (sum_altHarmonicSum_two_two_mul_sub_two_div_modEq hp hp3).neg).mul_left
      (isModIntegral_frac' hp hp3 1 2 0 (1 / 4)).neg)).congr rfl (by ring)

/-- Second part of **Lemma 3.8** of Mao and Sun (`arXiv:2109.09877v1`): for every
prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{(p/2 - k) H(2; k)}{(p + 1 - 2k)(p + 2k)} \equiv
  4 q_p(2) - \frac{7}{8} B_{p-3} \pmod{p}.$$ -/
theorem sum_kernel_mul_altHarmonicSum_two_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        (((p : ℚ) / 2 - (k : ℚ)) * altHarmonicSum [2] k) /
          (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      (4 * NumberTheory.fermatQuotientRat p 2 - (7 / 8 : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  have hKernel := sum_kernel_mul_modEq hp hp3 (fun k ↦ altHarmonicSum [2] k) fun k hk ↦
    isModIntegral_altHarmonicSum_of_lt hp (by have := (Finset.mem_Icc.mp hk).2; omega) [2]
  have hTerm : ∀ j ∈ Finset.Icc 1 n,
      Rat.QModEq p (altHarmonicSum [2] (n + 1 - j) / (j : ℚ))
        (-4 * (altHarmonicSum [2] (2 * j) / (j : ℚ)) +
          (altHarmonicSum [2] j / (j : ℚ)) +
          4 * ((1 : ℚ) / ((j : ℚ) * (2 * (j : ℚ) - 1) ^ 2))) := by
    intro j hj
    have hjI := Finset.mem_Icc.mp hj
    refine ((altHarmonicSum_two_half_add_one_sub_modEq hp hp3 hjI.1 hjI.2).mul_right
      (isModIntegral_inv_lt_p' hp hjI.1 (by omega))).congr (mul_one_div _ _) ?_
    have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have huQ := two_mul_sub_one_ne_zero'' hjI.1
    field_simp [hjQ, huQ]
  have hSum : Rat.QModEq p
      (∑ j ∈ Finset.Icc 1 n, altHarmonicSum [2] (n + 1 - j) / (j : ℚ))
      (-4 * (∑ j ∈ Finset.Icc 1 n, altHarmonicSum [2] (2 * j) / (j : ℚ)) +
        (∑ j ∈ Finset.Icc 1 n, altHarmonicSum [2] j / (j : ℚ)) +
        4 * (∑ j ∈ Finset.Icc 1 n, (1 : ℚ) / ((j : ℚ) * (2 * (j : ℚ) - 1) ^ 2))) := by
    refine (Rat.QModEq.sum (Finset.Icc 1 n) hTerm).congr rfl ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hComb := ((qModEq_mul_int_p' (-4) (sum_altHarmonicSum_two_two_mul_div_modEq_p' hp hp3)).add
    (sum_altHarmonicSum_two_div_modEq hp hp3)).add
    (qModEq_mul_int_p' 4 (sum_inv_mul_two_mul_sub_one_sq_modEq_p' hp hp3))
  exact (hKernel.trans ((hSum.trans hComb).mul_left
    (isModIntegral_frac' hp hp3 1 2 0 (1 / 4)).neg)).congr rfl
    (by push_cast; ring)

/-- Combined statement of **Lemma 3.8** of Mao and Sun (`arXiv:2109.09877v1`):
for every prime $p > 3$, both the $H(2; 2k)$ and $H(2; k)$ kernel sums satisfy their modulo-$p$
evaluations simultaneously. -/
theorem sum_kernel_mul_altHarmonicSum_two_pair_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        (((p : ℚ) / 2 - (k : ℚ)) * altHarmonicSum [2] (2 * k)) /
          (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      (NumberTheory.fermatQuotientRat p 2 - (3 / 16 : ℚ) * bernoulli (p - 3)) ∧
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        (((p : ℚ) / 2 - (k : ℚ)) * altHarmonicSum [2] k) /
          (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      (4 * NumberTheory.fermatQuotientRat p 2 - (7 / 8 : ℚ) * bernoulli (p - 3)) :=
  ⟨sum_kernel_mul_altHarmonicSum_two_two_mul_modEq hp hp3,
    sum_kernel_mul_altHarmonicSum_two_modEq hp hp3⟩

end Papers.arxiv_2109_09877
