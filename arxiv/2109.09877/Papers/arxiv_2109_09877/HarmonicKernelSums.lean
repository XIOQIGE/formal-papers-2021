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

public import Papers.arxiv_2109_09877.AlternatingLemmas
public import Papers.arxiv_2109_09877.PowerSumLemmas

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic Kernel Sums Modulo $p$, $p^2$, and $p^3$

This module establishes the kernel-weighted reciprocal, harmonic, and quadratic-harmonic sum
congruences over $1 \le k \le (p - 1)/2$ required in Mao and Sun's proof of their modulo-$p^5$
supercongruence (`arXiv:2109.09877`) under standard Lean axioms, for every prime $p > 3$:

1. **Pure kernel sum modulo $p^3$** (`sum_kernel_modEq_cube`): expanding the rational kernel
   $\frac{p/2 - k}{(p + 1 - 2k)(p + 2k)}$ via $j = (p + 1)/2 - k$ to evaluate its half-interval
   sum modulo $p^3$ in terms of $q_p(2)$ and $B_{p-3}$.
2. **Linear harmonic kernel sums modulo $p^2$** (`sum_kernel_mul_harmonic_modEq_sq`,
   `sum_kernel_mul_harmonic_two_mul_modEq_sq`): evaluating the kernel sums weighted by $H_k$ and
   $H_{2k}$ modulo $p^2$ via truncated shifted-harmonic congruences modulo $p^2$.
3. **Modulo-$p$ kernel reduction and harmonic division helpers** (`sum_kernel_mul_modEq`,
   `sum_harmonic_half_add_one_sub_div_modEq`, `sum_harmonic_two_mul_sub_two_div_mul_modEq`,
   `sum_harmonic_two_mul_sub_two_div_modEq`, `sum_altHarmonicSum_two_two_mul_sub_two_div_modEq`,
   `sum_altHarmonicSum_two_div_modEq`, `sum_inv_mul_two_mul_sub_one_modEq`,
   `sum_inv_sq_mul_two_mul_sub_one_modEq`): shared modulo-$p$ sum congruences used for the
   quadratic and second-order harmonic kernel sums.

## Main declarations

- `Papers.arxiv_2109_09877.sum_kernel_modEq_cube`
- `Papers.arxiv_2109_09877.sum_kernel_mul_harmonic_modEq_sq`
- `Papers.arxiv_2109_09877.sum_kernel_mul_harmonic_two_mul_modEq_sq`
- `Papers.arxiv_2109_09877.sum_kernel_mul_modEq`
- `Papers.arxiv_2109_09877.sum_harmonic_half_add_one_sub_div_modEq`
- `Papers.arxiv_2109_09877.sum_harmonic_two_mul_sub_two_div_mul_modEq`
- `Papers.arxiv_2109_09877.sum_harmonic_two_mul_sub_two_div_modEq`
- `Papers.arxiv_2109_09877.sum_altHarmonicSum_two_two_mul_sub_two_div_modEq`
- `Papers.arxiv_2109_09877.sum_altHarmonicSum_two_div_modEq`
- `Papers.arxiv_2109_09877.sum_inv_mul_two_mul_sub_one_modEq`
- `Papers.arxiv_2109_09877.sum_inv_sq_mul_two_mul_sub_one_modEq`

## Source correspondence

- `main.tex`, Section 3:
  `sum_kernel_modEq_cube`.
- `main.tex`, Section 3:
  `sum_kernel_mul_harmonic_modEq_sq`, `sum_harmonic_half_add_one_sub_div_modEq`.
- `main.tex`, Section 3:
  `sum_kernel_mul_harmonic_two_mul_modEq_sq`, `sum_harmonic_two_mul_sub_two_div_mul_modEq`,
  `sum_harmonic_two_mul_sub_two_div_modEq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_09877

/-! ### Arithmetic, Integrality, Reindexing, and Kernel-Expansion Helpers -/

private lemma five_le_of_prime_gt_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : 5 ≤ p := by
  have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide : ¬ Nat.Prime 4)
  omega

private lemma coprime_of_pos_lt_prime {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    k.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hkp)).symm

private lemma coprime_two_three_pow {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (i j m : ℕ) :
    (2 ^ i * 3 ^ j).Coprime (p ^ m) :=
  (((coprime_of_pos_lt_prime hp (by decide) (by omega)).pow_left i).mul_left
    ((coprime_of_pos_lt_prime hp (by decide) hp3).pow_left j)).pow_right m

private lemma isModIntegral_div_two_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (m : ℕ)
    (a : ℤ) (i j : ℕ) (q : ℚ) (hq : q = (a : ℚ) / ((2 ^ i * 3 ^ j : ℕ) : ℚ) := by norm_num) :
    Rat.IsModIntegral (p ^ m) q :=
  ((Rat.isModIntegral_intCast (p ^ m) a).div_natCast
    (mul_ne_zero (pow_ne_zero i two_ne_zero) (pow_ne_zero j (by decide)))
    (coprime_two_three_pow hp hp3 i j m)).congr hq.symm

private lemma isModIntegral_frac_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (a : ℤ) (i j : ℕ)
    (q : ℚ) (hq : q = (a : ℚ) / ((2 ^ i * 3 ^ j : ℕ) : ℚ) := by norm_num) :
    Rat.IsModIntegral p q := by
  simpa using isModIntegral_div_two_three hp hp3 1 a i j q hq

private lemma qModEq_cancel_two_three {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (b i j : ℕ)
    (hb : b = 2 ^ i * 3 ^ j := by norm_num) {x y : ℚ}
    (h : Rat.QModEq (p ^ m) ((b : ℚ) * x) ((b : ℚ) * y)) :
    Rat.QModEq (p ^ m) x y := by
  have hb0 : (b : ℚ) ≠ 0 := by
    subst hb; exact_mod_cast mul_ne_zero (pow_ne_zero i two_ne_zero) (pow_ne_zero j (by decide))
  have hInv := isModIntegral_div_two_three hp hp3 m 1 i j ((1 : ℚ) / (b : ℚ)) (by subst hb; rfl)
  exact (h.mul_left hInv).congr (by field_simp [hb0]) (by field_simp [hb0])

private lemma qModEq_mul_int {M : ℕ} (c : ℤ) {x y : ℚ} (h : Rat.QModEq M x y) :
    Rat.QModEq M ((c : ℚ) * x) ((c : ℚ) * y) :=
  h.mul_left (Rat.isModIntegral_intCast M c)

private lemma qModEq_mul_prime_pow_drop {p m n : ℕ} (hmn : m ≤ n) {a : ℚ} (b r : ℚ)
    (h : Rat.QModEq (p ^ n) a (b + (p : ℚ) ^ m * r)) (hr : Rat.IsModIntegral p r) :
    Rat.QModEq (p ^ m) a b :=
  (h.of_dvd (Nat.pow_dvd_pow p hmn)).trans
    (((Rat.QModEq.refl (p ^ m) b).add
      (Rat.qModEq_mul_prime_pow_zero hr (le_refl m))).congr rfl (add_zero b))

private lemma qModEq_drop_prime_mul {p : ℕ} {a : ℚ} (b r : ℚ)
    (h : Rat.QModEq (p ^ 2) a (b + (p : ℚ) * r)) (hr : Rat.IsModIntegral p r) :
    Rat.QModEq p a b := by
  have hZ : Rat.QModEq p ((p : ℚ) * r) 0 := by
    simpa [pow_one] using Rat.qModEq_mul_prime_pow_zero hr (le_refl 1)
  exact (h.of_dvd (dvd_pow_self p two_ne_zero)).trans
    (((Rat.QModEq.refl p b).add hZ).congr rfl (add_zero b))

private lemma qModEq_mul_prime_pow_lift {p k : ℕ} {x y : ℚ} (h : Rat.QModEq p x y) :
    Rat.QModEq (p ^ (k + 1)) ((p : ℚ) ^ k * x) ((p : ℚ) ^ k * y) := by
  have h1 : Rat.QModEq (p ^ 1) x y := by rwa [pow_one]
  exact h1.mul_prime_pow_modulus (k := k) (le_refl 1)

private lemma isModIntegral_fermatQuotientRat_two {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.IsModIntegral p (NumberTheory.fermatQuotientRat p 2) := by
  let : Fact p.Prime := ⟨hp⟩
  have hMod := (NumberTheory.fermatQuotientRat_two_modEq_harmonic (by omega : 2 < p)).of_dvd
    (dvd_pow_self p two_ne_zero)
  have hHn := NumberTheory.isModIntegral_harmonic_of_lt hp (by omega : (p - 1) / 2 < p)
  exact hMod.isModIntegral_left
    (((isModIntegral_frac_p hp hp3 (-1) 1 0 (-(1 / 2))).mul hHn).add
      (((isModIntegral_frac_p hp hp3 1 3 0 (1 / 8)).mul (Rat.isModIntegral_natCast p p)).mul
        (hHn.pow 2)))

private lemma isModIntegral_bernoulli_sub_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.IsModIntegral p (bernoulli (p - 3)) :=
  have := five_le_of_prime_gt_three hp hp3
  isModIntegral_bernoulli_of_lt hp (by omega)

private lemma isModIntegral_inv_of_pos_lt_prime {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k)
    (hkp : k < p) :
    Rat.IsModIntegral p ((1 : ℚ) / (k : ℚ)) :=
  (Rat.isModIntegral_one p).div_natCast (by omega) (coprime_of_pos_lt_prime hp hk0 hkp)

private lemma isModIntegral_inv_odd_sub_one {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hj1 : 1 ≤ j)
    (hjn : j ≤ (p - 1) / 2) :
    Rat.IsModIntegral p ((1 : ℚ) / (2 * (j : ℚ) - 1)) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  rw [show 2 * (j : ℚ) - 1 = ((2 * j - 1 : ℕ) : ℚ) by rw [Nat.cast_sub (by omega)]; push_cast; rfl]
  exact isModIntegral_inv_of_pos_lt_prime hp (by omega) (by omega)

private lemma isModIntegral_inv_between_prime {p m : ℕ} (hp : p.Prime) (hm1 : p < m)
    (hm2 : m < 2 * p) :
    Rat.IsModIntegral p ((1 : ℚ) / (m : ℚ)) := by
  have hmCop : m.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun ⟨q, hq⟩ ↦ by
      have hp0 : 0 < p := hp.pos
      have hq2 : 2 ≤ q := by nlinarith
      have h2p : 2 * p ≤ p * q := by rw [mul_comm 2 p]; exact Nat.mul_le_mul_left p hq2
      omega).symm
  exact (Rat.isModIntegral_one p).div_natCast (by omega) hmCop

private lemma two_mul_sub_one_ne_zero {j : ℕ} (hj1 : 1 ≤ j) : 2 * (j : ℚ) - 1 ≠ 0 := by
  have : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj1
  linarith

private lemma isModIntegral_inv_mul_odd {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hk1 : 1 ≤ k)
    (hkn : k ≤ (p - 1) / 2) :
    Rat.IsModIntegral p ((1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1))) := by
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2kQ := two_mul_sub_one_ne_zero hk1
  rw [show (1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1)) =
      ((1 : ℚ) / (k : ℚ)) * ((1 : ℚ) / (2 * (k : ℚ) - 1)) by field_simp [hkQ, h2kQ]]
  exact (isModIntegral_inv_of_pos_lt_prime hp hk1 (by omega)).mul
    (isModIntegral_inv_odd_sub_one hp hp3 hk1 hkn)

private lemma qModEq_prime_inv_sub_pow {p j : ℕ} (hp : p.Prime) (hj0 : 0 < j) (hjp : j < p)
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
      ((coprime_of_pos_lt_prime hp (by omega) (by omega)).mul_left
        (coprime_of_pos_lt_prime hp hj0 hjp)) hDiff
    exact ⟨hPair.1, hPair.2 (dvd_refl _)⟩
  have hIntL : Rat.IsModIntegral p (((p - j : ℕ) : ℚ)⁻¹) :=
    (isModIntegral_inv_of_pos_lt_prime hp (by omega) (by omega)).congr (one_div _)
  exact (hBase.pow hIntL m).congr (inv_pow _ m) (by rw [neg_eq_neg_one_mul, mul_pow, inv_pow])

private lemma neg_inv_natCast_sub_eq {p u : ℕ} (hup : u < p) (hu0 : 0 < u) :
    -(((p - u : ℕ) : ℚ)⁻¹) =
      (u : ℚ)⁻¹ + (p : ℚ) / (u : ℚ) ^ 2 -
        (p : ℚ) ^ 2 / ((u : ℚ) ^ 2 * ((p - u : ℕ) : ℚ)) := by
  have huQ : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpuQ : ((p - u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpu : ((p - u : ℕ) : ℚ) = (p : ℚ) - (u : ℚ) := by rw [Nat.cast_sub (by omega)]
  rw [hpu]
  have hpu0 : (p : ℚ) - (u : ℚ) ≠ 0 := by rw [← hpu]; exact hpuQ
  field_simp [huQ, hpu0]; ring

private lemma sum_Icc_reindex_half {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ k ∈ Finset.Icc 1 n, f k) = ∑ j ∈ Finset.Icc 1 n, f (n + 1 - j) :=
  Finset.sum_bij (fun k _ ↦ n + 1 - k)
    (fun k hk ↦ by have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun a ha b hb hab ↦ by
      have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
    (fun j hj ↦ by
      have := Finset.mem_Icc.mp hj
      exact ⟨n + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun k hk ↦ by have := Finset.mem_Icc.mp hk; rw [show n + 1 - (n + 1 - k) = k by omega])

private lemma Icc_succ_right {a n : ℕ} (han : a ≤ n + 1) :
    Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma kernel_reindex_eq_cube {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hj1 : 1 ≤ j)
    (hjn : j ≤ (p - 1) / 2) :
    ((p : ℚ) / 2 - (((p - 1) / 2 + 1 - j : ℕ) : ℚ)) /
        (((p + 1 - 2 * ((p - 1) / 2 + 1 - j) : ℕ) : ℚ) *
          ((p + 2 * ((p - 1) / 2 + 1 - j) : ℕ) : ℚ)) =
      -(1 / 4 : ℚ) / (j : ℚ) - (p : ℚ) / (2 * (j : ℚ) * (2 * (j : ℚ) - 1)) -
        (p : ℚ) ^ 2 / ((j : ℚ) * (2 * (j : ℚ) - 1) ^ 2) +
        (p : ℚ) ^ 3 * (2 / ((j : ℚ) * (2 * (j : ℚ) - 1) ^ 2 *
          ((p + 2 * ((p - 1) / 2 + 1 - j) : ℕ) : ℚ))) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  set k := (p - 1) / 2 + 1 - j
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ (p - 1) / 2 := by omega
  have hMid : (p : ℚ) / 2 - (k : ℚ) = (2 * (j : ℚ) - 1) / 2 := by
    have hEq : (k : ℚ) + (j : ℚ) = ((p - 1) / 2 + 1 : ℕ) := by exact_mod_cast (by omega : k + j = _)
    have hpQ : (p : ℚ) = 2 * ((p - 1) / 2 : ℕ) + 1 := by
      exact_mod_cast (by omega : p = 2 * ((p - 1) / 2) + 1)
    push_cast at hEq; linarith
  have hDen1 : ((p + 1 - 2 * k : ℕ) : ℚ) = 2 * (j : ℚ) := by
    exact_mod_cast (by omega : p + 1 - 2 * k = 2 * j)
  have hDen2 : ((p + 2 * k : ℕ) : ℚ) = 2 * (p : ℚ) - (2 * (j : ℚ) - 1) := by
    have hEqQ : ((p + 2 * k : ℕ) : ℚ) + ((2 * j - 1 : ℕ) : ℚ) = 2 * (p : ℚ) := by
      exact_mod_cast (by omega : p + 2 * k + (2 * j - 1) = 2 * p)
    have hjSub : ((2 * j - 1 : ℕ) : ℚ) = 2 * (j : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    linarith
  have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have huQ := two_mul_sub_one_ne_zero hj1
  have hpkQ : ((p + 2 * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change ((p : ℚ) / 2 - (k : ℚ)) / (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)) = _
  rw [hMid, hDen1, hDen2]
  have hDen2' : 2 * (p : ℚ) - (2 * (j : ℚ) - 1) ≠ 0 := by rw [← hDen2]; exact hpkQ
  field_simp [hjQ, huQ, hDen2']; ring

private lemma kernel_reindex_modEq_cube {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hj1 : 1 ≤ j)
    (hjn : j ≤ (p - 1) / 2) :
    let k := (p - 1) / 2 + 1 - j
    Rat.QModEq (p ^ 3)
      (((p : ℚ) / 2 - (k : ℚ)) / (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      (-(1 / 4 : ℚ) / (j : ℚ) - (p : ℚ) / (2 * (j : ℚ) * (2 * (j : ℚ) - 1)) -
        (p : ℚ) ^ 2 / ((j : ℚ) * (2 * (j : ℚ) - 1) ^ 2)) := by
  dsimp only
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  set k := (p - 1) / 2 + 1 - j
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ (p - 1) / 2 := by omega
  have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have huQ := two_mul_sub_one_ne_zero hj1
  have hpkQ : ((p + 2 * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hRemInt : Rat.IsModIntegral p
      (2 / ((j : ℚ) * (2 * (j : ℚ) - 1) ^ 2 * ((p + 2 * k : ℕ) : ℚ))) := by
    rw [show 2 / ((j : ℚ) * (2 * (j : ℚ) - 1) ^ 2 * ((p + 2 * k : ℕ) : ℚ)) =
      2 * ((1 : ℚ) / (j : ℚ)) * ((1 : ℚ) / (2 * (j : ℚ) - 1)) ^ 2 *
        ((1 : ℚ) / ((p + 2 * k : ℕ) : ℚ)) by field_simp [hjQ, huQ, hpkQ]]
    exact (((Rat.isModIntegral_natCast p 2).mul
      (isModIntegral_inv_of_pos_lt_prime hp hj1 (by omega))).mul
      ((isModIntegral_inv_odd_sub_one hp hp3 hj1 hjn).pow 2)).mul
      (isModIntegral_inv_between_prime (m := p + 2 * k) hp (by omega) (by omega))
  change Rat.QModEq (p ^ 3)
    (((p : ℚ) / 2 - (((p - 1) / 2 + 1 - j : ℕ) : ℚ)) /
      (((p + 1 - 2 * ((p - 1) / 2 + 1 - j) : ℕ) : ℚ) *
        ((p + 2 * ((p - 1) / 2 + 1 - j) : ℕ) : ℚ))) _
  rw [kernel_reindex_eq_cube hp hp3 hj1 hjn]
  exact ((Rat.QModEq.refl (p ^ 3) _).add
    (Rat.qModEq_mul_prime_pow_zero hRemInt (le_refl 3))).congr rfl (add_zero _)

private lemma kernel_reindex_modEq_sq {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hj1 : 1 ≤ j)
    (hjn : j ≤ (p - 1) / 2) :
    let k := (p - 1) / 2 + 1 - j
    Rat.QModEq (p ^ 2)
      (((p : ℚ) / 2 - (k : ℚ)) / (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      (-(1 / 4 : ℚ) / (j : ℚ) - (p : ℚ) / (2 * (j : ℚ) * (2 * (j : ℚ) - 1))) := by
  dsimp only
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have huQ := two_mul_sub_one_ne_zero hj1
  have hTailInt : Rat.IsModIntegral p (-((1 : ℚ) / ((j : ℚ) * (2 * (j : ℚ) - 1) ^ 2))) := by
    rw [show -((1 : ℚ) / ((j : ℚ) * (2 * (j : ℚ) - 1) ^ 2)) =
      -((1 : ℚ) / (j : ℚ)) * ((1 : ℚ) / (2 * (j : ℚ) - 1)) ^ 2 by field_simp [hjQ, huQ]]
    exact (isModIntegral_inv_of_pos_lt_prime hp hj1 (by omega)).neg.mul
      ((isModIntegral_inv_odd_sub_one hp hp3 hj1 hjn).pow 2)
  have hMod3 := kernel_reindex_modEq_cube hp hp3 hj1 hjn
  dsimp only at hMod3
  exact qModEq_mul_prime_pow_drop (by decide : 2 ≤ 3) _ _ (hMod3.congr rfl (by ring)) hTailInt

private lemma kernel_reindex_modEq {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hj1 : 1 ≤ j)
    (hjn : j ≤ (p - 1) / 2) :
    let k := (p - 1) / 2 + 1 - j
    Rat.QModEq p
      (((p : ℚ) / 2 - (k : ℚ)) / (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      (-(1 / 4 : ℚ) / (j : ℚ)) := by
  dsimp only
  have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have huQ := two_mul_sub_one_ne_zero hj1
  have hTailInt : Rat.IsModIntegral p (-((1 : ℚ) / (2 * (j : ℚ) * (2 * (j : ℚ) - 1)))) := by
    rw [show -((1 : ℚ) / (2 * (j : ℚ) * (2 * (j : ℚ) - 1))) =
      -((1 / 2 : ℚ) * ((1 : ℚ) / ((j : ℚ) * (2 * (j : ℚ) - 1)))) by field_simp [hjQ, huQ]]
    exact ((isModIntegral_frac_p hp hp3 1 1 0 (1 / 2)).mul
      (isModIntegral_inv_mul_odd hp hp3 hj1 hjn)).neg
  have hMod2 := kernel_reindex_modEq_sq hp hp3 hj1 hjn
  dsimp only at hMod2
  exact qModEq_drop_prime_mul _ _ (hMod2.congr rfl (by ring)) hTailInt

private lemma kernel_modEq {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hk1 : 1 ≤ k)
    (hkn : k ≤ (p - 1) / 2) :
    Rat.QModEq p
      (((p : ℚ) / 2 - (k : ℚ)) / (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      ((1 / 2 : ℚ) / (2 * (k : ℚ) - 1)) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have h2k1Ne := two_mul_sub_one_ne_zero hk1
  have hDen1Ne : ((p + 1 - 2 * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDen2Ne : ((p + 2 * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSub1 : ((p + 1 - 2 * k : ℕ) : ℚ) = (p : ℚ) + 1 - 2 * (k : ℚ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hSub2 : ((p + 2 * k : ℕ) : ℚ) = (p : ℚ) + 2 * (k : ℚ) := by push_cast; rfl
  have hDiff : ((p : ℚ) / 2 - (k : ℚ)) / (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)) =
      (1 / 2 : ℚ) / (2 * (k : ℚ) - 1) +
        (p : ℚ) ^ 1 * ((2 * (k : ℚ) - 2 - (p : ℚ)) /
          (2 * ((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ) * (2 * (k : ℚ) - 1))) := by
    rw [hSub1, hSub2]
    have hD1 : (p : ℚ) + 1 - 2 * (k : ℚ) ≠ 0 := by rw [← hSub1]; exact hDen1Ne
    have hD2 : (p : ℚ) + 2 * (k : ℚ) ≠ 0 := by rw [← hSub2]; exact hDen2Ne
    field_simp [h2k1Ne, hD1, hD2]; ring
  have hRemInt : Rat.IsModIntegral p ((2 * (k : ℚ) - 2 - (p : ℚ)) /
      (2 * ((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ) * (2 * (k : ℚ) - 1))) := by
    rw [show (2 * (k : ℚ) - 2 - (p : ℚ)) /
        (2 * ((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ) * (2 * (k : ℚ) - 1)) =
      (2 * (k : ℚ) - 2 - (p : ℚ)) * (1 / 2 : ℚ) * ((1 : ℚ) / ((p + 1 - 2 * k : ℕ) : ℚ)) *
        ((1 : ℚ) / ((p + 2 * k : ℕ) : ℚ)) * ((1 : ℚ) / (2 * (k : ℚ) - 1)) by
      field_simp [h2k1Ne, hDen1Ne, hDen2Ne]]
    have hNum : Rat.IsModIntegral p (2 * (k : ℚ) - 2 - (p : ℚ)) :=
      (((Rat.isModIntegral_natCast p 2).mul (Rat.isModIntegral_natCast p k)).sub
        (Rat.isModIntegral_natCast p 2)).sub (Rat.isModIntegral_natCast p p)
    exact (((hNum.mul (isModIntegral_frac_p hp hp3 1 1 0 (1 / 2))).mul
      (isModIntegral_inv_of_pos_lt_prime hp (by omega) (by omega))).mul
      (isModIntegral_inv_between_prime hp (by omega) (by omega))).mul
      (isModIntegral_inv_odd_sub_one hp hp3 hk1 hkn)
  rw [hDiff]
  have hZ := Rat.qModEq_mul_prime_pow_zero hRemInt (le_refl 1)
  rw [pow_one] at hZ
  exact ((Rat.QModEq.refl p _).add hZ).congr rfl (add_zero _)

/-! ### Reciprocal, Harmonic, and Alternating Sum Preliminaries -/

private lemma sum_Icc_one_div_eq_harmonic (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ)) = harmonic n := by
  have h := altHarmonicSum_singleton 1 n
  rw [altHarmonicSum_one_eq_harmonic] at h; simpa using h.symm

private lemma altHarmonicSum_natCast_singleton {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    altHarmonicSum [(m : ℤ)] n = ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) ^ m)⁻¹ := by
  rw [altHarmonicSum_singleton, Int.sign_eq_one_of_pos (Nat.cast_pos.mpr hm), Int.natAbs_natCast]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [one_div]

private lemma harmonic_half_modEq_cube {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 3) (harmonic ((p - 1) / 2))
      (-2 * NumberTheory.fermatQuotientRat p 2 +
        (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2 -
        (2 / 3 : ℚ) * (p : ℚ) ^ 2 * NumberTheory.fermatQuotientRat p 2 ^ 3 -
        (7 / 12 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 3)) := by
  rw [← altHarmonicSum_one_eq_harmonic]
  exact altHarmonicSum_singleton_half_prime_one hp hp3

private lemma harmonic_half_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2) (harmonic ((p - 1) / 2))
      (-2 * NumberTheory.fermatQuotientRat p 2 +
        (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2) := by
  let : Fact p.Prime := ⟨hp⟩
  exact NumberTheory.harmonic_half_pred_prime_modEq_fermatQuotient (by omega : 2 < p)

private lemma harmonic_half_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (harmonic ((p - 1) / 2)) (-2 * NumberTheory.fermatQuotientRat p 2) :=
  qModEq_drop_prime_mul (-2 * NumberTheory.fermatQuotientRat p 2)
    (NumberTheory.fermatQuotientRat p 2 ^ 2)
    ((harmonic_half_modEq_sq hp hp3).congr rfl (by ring))
    ((isModIntegral_fermatQuotientRat_two hp hp3).pow 2)

private lemma harmonic_pred_prime_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2) (harmonic (p - 1)) 0 := by
  let : Fact p.Prime := ⟨hp⟩
  exact NumberTheory.wolstenholme_harmonic_pred_prime_modEq_zero (five_le_of_prime_gt_three hp hp3)

private lemma harmonic_pred_prime_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (harmonic (p - 1)) 0 :=
  (harmonic_pred_prime_modEq_sq hp hp3).of_dvd (dvd_pow_self p two_ne_zero)

private lemma two_mul_sum_odd_inv_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2)
      (2 * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (2 * (k : ℚ) - 1))
      (2 * NumberTheory.fermatQuotientRat p 2 -
        (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2) := by
  have h := (lehmer_odd_sum_eq_fermatQuotient hp hp3).neg
  rw [← neg_mul, neg_neg] at h
  exact h.congr rfl (by ring)

private lemma two_mul_sum_odd_inv_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (2 * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (2 * (k : ℚ) - 1))
      (2 * NumberTheory.fermatQuotientRat p 2) :=
  qModEq_drop_prime_mul (2 * NumberTheory.fermatQuotientRat p 2)
    (-(NumberTheory.fermatQuotientRat p 2 ^ 2))
    ((two_mul_sum_odd_inv_modEq_sq hp hp3).congr rfl (by ring))
    ((isModIntegral_fermatQuotientRat_two hp hp3).pow 2).neg

private lemma altHarmonicSum_two_pred_prime_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2) (altHarmonicSum [2] (p - 1))
      ((2 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  have hp5 := five_le_of_prime_gt_three hp hp3
  have hEq := altHarmonicSum_natCast_singleton (m := 2) (by decide) (p - 1)
  simp only [Nat.cast_ofNat] at hEq
  rw [hEq]
  exact (sum_inv_pow_pred_prime_even (a := 2) (by decide) ⟨1, rfl⟩ hp (by omega)).congr rfl
    (by rw [show p - 2 - 1 = p - 3 by omega]; push_cast; ring)

private lemma altHarmonicSum_two_pred_prime_modEq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [2] (p - 1)) 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [altHarmonicSum_two_eq_quadraticHarmonic]
  exact NumberTheory.quadraticHarmonic_pred_prime_modEq_zero (five_le_of_prime_gt_three hp hp3)

private lemma altHarmonicSum_two_half_prime_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2) (altHarmonicSum [2] ((p - 1) / 2))
      ((7 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  have hp5 := five_le_of_prime_gt_three hp hp3
  have hEq := altHarmonicSum_natCast_singleton (m := 2) (by decide) ((p - 1) / 2)
  simp only [Nat.cast_ofNat] at hEq
  rw [hEq]
  exact (sum_inv_pow_half_prime_even (a := 2) (by decide) ⟨1, rfl⟩ hp (by omega)).congr rfl
    (by rw [show p - 2 - 1 = p - 3 by omega]; push_cast; ring)

private lemma altHarmonicSum_two_half_prime_modEq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [2] ((p - 1) / 2)) 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [altHarmonicSum_two_eq_quadraticHarmonic]
  exact NumberTheory.quadraticHarmonic_half_pred_prime_modEq_zero
    (five_le_of_prime_gt_three hp hp3)

private lemma altHarmonicSum_three_pred_prime_modEq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [3] (p - 1)) 0 := by
  have hEq : altHarmonicSum [3] (p - 1) = ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ℚ) ^ 3)⁻¹ := by
    simpa using altHarmonicSum_natCast_singleton (m := 3) (by decide) (p - 1)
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
    exact (qModEq_prime_inv_sub_pow hp hk1 (by omega) 3).congr rfl (by norm_num)
  have hTwo : Rat.QModEq (p ^ 1) ((2 : ℕ) * altHarmonicSum [3] (p - 1)) ((2 : ℕ) * 0) := by
    rw [pow_one]
    exact (hNeg.add (Rat.QModEq.refl p _)).congr (by push_cast; ring) (by push_cast; ring)
  simpa using qModEq_cancel_two_three hp hp3 2 1 0 (by norm_num) hTwo

private lemma altHarmonicSum_three_half_prime_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [3] ((p - 1) / 2)) (-2 * bernoulli (p - 3)) := by
  have hp5 := five_le_of_prime_gt_three hp hp3
  have hEq : altHarmonicSum [3] ((p - 1) / 2) =
      ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), ((k : ℚ) ^ 3)⁻¹ := by
    simpa using altHarmonicSum_natCast_singleton (m := 3) (by decide) ((p - 1) / 2)
  rw [hEq]
  exact (sum_inv_pow_half_prime_odd (a := 3) (by decide) ⟨1, by decide⟩ hp (by omega)).congr rfl
    (by push_cast; ring)

private lemma altHarmonicSum_neg_three_pred_prime_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [-3] (p - 1)) (-(1 / 2 : ℚ) * bernoulli (p - 3)) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hp1 : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hId : altHarmonicSum [-3] (p - 1) =
      (1 / 4 : ℚ) * altHarmonicSum [3] ((p - 1) / 2) - altHarmonicSum [3] (p - 1) := by
    conv_lhs => rw [hp1]; rw [altHarmonicSum_neg_three_two_mul, ← hp1]
  rw [hId]
  exact (((altHarmonicSum_three_half_prime_modEq hp hp3).mul_left
    (isModIntegral_frac_p hp hp3 1 2 0 (1 / 4))).sub
    (altHarmonicSum_three_pred_prime_modEq_zero hp hp3)).congr rfl (by ring)

private lemma altHarmonicSum_one_one_pred_prime_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2) (altHarmonicSum [1, 1] (p - 1))
      (-(1 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  have hH1Int : Rat.IsModIntegral (p ^ 2) (harmonic (p - 1)) :=
    (NumberTheory.isModIntegral_harmonic_of_lt (k := p - 1) hp
      (by have := hp.pos; omega)).pow_right 2
  have hSq0 : Rat.QModEq (p ^ 2) (harmonic (p - 1) ^ 2) 0 :=
    ((harmonic_pred_prime_modEq_sq hp hp3).pow hH1Int 2).congr rfl (by norm_num)
  have hTwoMul : Rat.QModEq (p ^ 2) ((2 : ℕ) * altHarmonicSum [1, 1] (p - 1))
      ((2 : ℕ) * (-(1 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3))) :=
    (hSq0.sub (altHarmonicSum_two_pred_prime_modEq_sq hp hp3)).congr
      (by push_cast; exact (two_mul_altHarmonicSum_one_one (p - 1)).symm) (by push_cast; ring)
  exact qModEq_cancel_two_three hp hp3 2 1 0 (by norm_num) hTwoMul

private lemma altHarmonicSum_one_one_one_pred_prime_modEq_zero {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [1, 1, 1] (p - 1)) 0 := by
  have hH1_0 := harmonic_pred_prime_modEq hp hp3
  have hH1Int := NumberTheory.isModIntegral_harmonic_of_lt (k := p - 1) hp
    (by have := hp.pos; omega)
  have hH2Int := isModIntegral_altHarmonicSum_of_lt (n := p - 1) hp
    (by have := hp.pos; omega) [2]
  have hCube0 : Rat.QModEq p (harmonic (p - 1) ^ 3) 0 :=
    (hH1_0.pow hH1Int 3).congr rfl (by norm_num)
  have hProd0 : Rat.QModEq p (3 * harmonic (p - 1) * altHarmonicSum [2] (p - 1)) 0 :=
    ((qModEq_mul_int 3 hH1_0).mul_right hH2Int).congr (by push_cast; ring) (by ring)
  have hH3_0 : Rat.QModEq p (2 * altHarmonicSum [3] (p - 1)) 0 :=
    (qModEq_mul_int 2 (altHarmonicSum_three_pred_prime_modEq_zero hp hp3)).congr
      (by push_cast; rfl) (by ring)
  have hSix : Rat.QModEq (p ^ 1) ((6 : ℕ) * altHarmonicSum [1, 1, 1] (p - 1)) ((6 : ℕ) * 0) := by
    rw [pow_one]
    exact ((hCube0.sub hProd0).add hH3_0).congr
      (by push_cast; exact (six_mul_altHarmonicSum_one_one_one (p - 1)).symm) (by push_cast; ring)
  simpa using qModEq_cancel_two_three hp hp3 6 1 1 (by norm_num) hSix

private lemma sum_inv_mul_two_mul_sub_one_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1)))
      (4 * NumberTheory.fermatQuotientRat p 2 -
        2 * (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2) := by
  have hEq : (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1))) =
      2 * (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (2 * (k : ℚ) - 1)) -
        ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (k : ℚ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2kQ := two_mul_sub_one_ne_zero hk1
    rw [mul_one_div, div_sub_div _ _ h2kQ hkQ]; congr 1 <;> ring
  rw [hEq]
  have hHar := (harmonic_half_modEq_sq hp hp3).congr (sum_Icc_one_div_eq_harmonic _).symm rfl
  exact ((two_mul_sum_odd_inv_modEq_sq hp hp3).sub hHar).congr rfl (by ring)

/-- For every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{1}{k(2k - 1)} \equiv 4 q_p(2) \pmod{p}.$$ -/
theorem sum_inv_mul_two_mul_sub_one_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1)))
      (4 * NumberTheory.fermatQuotientRat p 2) :=
  qModEq_drop_prime_mul (4 * NumberTheory.fermatQuotientRat p 2)
    (-2 * NumberTheory.fermatQuotientRat p 2 ^ 2)
    ((sum_inv_mul_two_mul_sub_one_modEq_sq hp hp3).congr rfl (by ring))
    (((Rat.isModIntegral_intCast p (-2)).congr (by norm_num)).mul
      ((isModIntegral_fermatQuotientRat_two hp hp3).pow 2))

private lemma sum_inv_two_mul_sub_one_sq_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (2 * (k : ℚ) - 1) ^ 2) 0 := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hp1 : 2 * ((p - 1) / 2) = p - 1 := by omega
  rw [sum_inv_two_mul_sub_one_sq, hp1]
  exact ((altHarmonicSum_two_pred_prime_modEq_zero hp hp3).sub
    ((altHarmonicSum_two_half_prime_modEq_zero hp hp3).mul_left
      (isModIntegral_frac_p hp hp3 1 2 0 (1 / 4)))).congr rfl (by ring)

private lemma sum_inv_mul_two_mul_sub_one_sq_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1) ^ 2))
      (-4 * NumberTheory.fermatQuotientRat p 2) := by
  have hEq : (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1) ^ 2)) =
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (k : ℚ)) -
        2 * (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (2 * (k : ℚ) - 1)) +
        2 * (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (2 * (k : ℚ) - 1) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2kQ := two_mul_sub_one_ne_zero hk1
    have h2kSq : (2 * (k : ℚ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 h2kQ
    apply mul_right_cancel₀ (mul_ne_zero hkQ h2kSq)
    rw [add_mul, sub_mul, div_mul_cancel₀ _ (mul_ne_zero hkQ h2kSq)]
    have h1 : (1 : ℚ) / (k : ℚ) * ((k : ℚ) * (2 * (k : ℚ) - 1) ^ 2) = (2 * (k : ℚ) - 1) ^ 2 := by
      field_simp [hkQ]
    have h2 : 2 * ((1 : ℚ) / (2 * (k : ℚ) - 1)) * ((k : ℚ) * (2 * (k : ℚ) - 1) ^ 2) =
        2 * (k : ℚ) * (2 * (k : ℚ) - 1) := by
      have := one_div_mul_cancel h2kQ; linear_combination 2 * (k : ℚ) * (2 * (k : ℚ) - 1) * this
    have h3 : 2 * ((1 : ℚ) / (2 * (k : ℚ) - 1) ^ 2) * ((k : ℚ) * (2 * (k : ℚ) - 1) ^ 2) =
        2 * (k : ℚ) := by
      have := one_div_mul_cancel h2kSq; linear_combination 2 * (k : ℚ) * this
    rw [h1, h2, h3]; ring
  rw [hEq]
  have hHar := (harmonic_half_modEq hp hp3).congr (sum_Icc_one_div_eq_harmonic _).symm rfl
  exact ((hHar.sub (two_mul_sum_odd_inv_modEq hp hp3)).add
    ((sum_inv_two_mul_sub_one_sq_modEq hp hp3).mul_left (Rat.isModIntegral_natCast p 2))).congr
    (by ring) (by ring)

/-- For every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{1}{k^2(2k - 1)} \equiv 8 q_p(2) \pmod{p}.$$ -/
theorem sum_inv_sq_mul_two_mul_sub_one_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((k : ℚ) ^ 2 * (2 * (k : ℚ) - 1)))
      (8 * NumberTheory.fermatQuotientRat p 2) := by
  have hEq : (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((k : ℚ) ^ 2 * (2 * (k : ℚ) - 1))) =
      2 * (2 * (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (2 * (k : ℚ) - 1)) -
        harmonic ((p - 1) / 2) - (1 / 2 : ℚ) * altHarmonicSum [2] ((p - 1) / 2)) := by
    rw [← sum_Icc_one_div_eq_harmonic, show altHarmonicSum [2] ((p - 1) / 2) =
        ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), ((k : ℚ) ^ 2)⁻¹ by
      simpa using altHarmonicSum_natCast_singleton (m := 2) (by decide) ((p - 1) / 2)]
    rw [mul_sub, mul_sub]; simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2kQ := two_mul_sub_one_ne_zero hk1
    have hkSq : (k : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hkQ
    apply mul_right_cancel₀ (mul_ne_zero hkSq h2kQ)
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ (mul_ne_zero hkSq h2kQ)]
    have h1 : 2 * (2 * ((1 : ℚ) / (2 * (k : ℚ) - 1))) * ((k : ℚ) ^ 2 * (2 * (k : ℚ) - 1)) =
        4 * (k : ℚ) ^ 2 := by
      have := one_div_mul_cancel h2kQ; linear_combination 4 * (k : ℚ) ^ 2 * this
    have h2 : 2 * ((1 : ℚ) / (k : ℚ)) * ((k : ℚ) ^ 2 * (2 * (k : ℚ) - 1)) =
        2 * (k : ℚ) * (2 * (k : ℚ) - 1) := by field_simp [hkQ]
    have h3 : 2 * ((1 / 2 : ℚ) * ((k : ℚ) ^ 2)⁻¹) * ((k : ℚ) ^ 2 * (2 * (k : ℚ) - 1)) =
        2 * (k : ℚ) - 1 := by
      have := inv_mul_cancel₀ hkSq; linear_combination (2 * (k : ℚ) - 1) * this
    rw [h1, h2, h3]; ring
  rw [hEq]
  have hInner := ((two_mul_sum_odd_inv_modEq hp hp3).sub (harmonic_half_modEq hp hp3)).sub
    ((altHarmonicSum_two_half_prime_modEq_zero hp hp3).mul_left
      (isModIntegral_frac_p hp hp3 1 1 0 (1 / 2)))
  exact (hInner.mul_left (Rat.isModIntegral_natCast p 2)).congr rfl (by ring)

private lemma sum_inv_mul_p_add_one_sub_two_mul {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        (2 : ℚ) / ((k : ℚ) * ((p + 1 - 2 * k : ℕ) : ℚ))) =
      (4 / ((p : ℚ) + 1)) * harmonic ((p - 1) / 2) := by
  obtain ⟨n, hn⟩ := hp.odd_of_ne_two (by omega)
  have hHalf : (p - 1) / 2 = n := by omega
  have hpEq : (p : ℚ) + 1 = 2 * ((n + 1 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : p + 1 = 2 * (n + 1))
  have hn1Q : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hHalf, hpEq, ← sum_Icc_one_div_eq_harmonic]
  have hSplit : (∑ k ∈ Finset.Icc 1 n, (2 : ℚ) / ((k : ℚ) * ((p + 1 - 2 * k : ℕ) : ℚ))) =
      (1 / ((n + 1 : ℕ) : ℚ)) *
        ((∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ)) +
          ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / ((n + 1 - k : ℕ) : ℚ)) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnkQ : ((n + 1 - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hSub : ((p + 1 - 2 * k : ℕ) : ℚ) = 2 * ((n + 1 - k : ℕ) : ℚ) := by
      exact_mod_cast (by omega : p + 1 - 2 * k = 2 * (n + 1 - k))
    have hAdd : (k : ℚ) + ((n + 1 - k : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : k + (n + 1 - k) = n + 1)
    rw [hSub]; field_simp [hkQ, hnkQ, hn1Q]; rw [← hAdd]; ring
  rw [hSplit, ← sum_Icc_reindex_half n (fun m ↦ (1 : ℚ) / (m : ℚ))]
  field_simp [hn1Q]; ring

/-! ### Lemma 3.2: Pure Kernel Sum Modulo $p^3$ -/

/-- For every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{p/2 - k}{(p + 1 - 2k)(p + 2k)} \equiv
  \frac{1}{2} q_p(2) - \frac{p}{4} q_p(2)^2 - 2 p q_p(2) + \frac{1}{6} p^2 q_p(2)^3
  + 4 p^2 q_p(2) + p^2 q_p(2)^2 + \frac{7}{48} p^2 B_{p-3} \pmod{p^3}.$$ -/
theorem sum_kernel_modEq_cube {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 3)
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        ((p : ℚ) / 2 - (k : ℚ)) / (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      ((1 / 2 : ℚ) * NumberTheory.fermatQuotientRat p 2 -
        ((p : ℚ) / 4) * NumberTheory.fermatQuotientRat p 2 ^ 2 -
        2 * (p : ℚ) * NumberTheory.fermatQuotientRat p 2 +
        (1 / 6 : ℚ) * (p : ℚ) ^ 2 * NumberTheory.fermatQuotientRat p 2 ^ 3 +
        4 * (p : ℚ) ^ 2 * NumberTheory.fermatQuotientRat p 2 +
        (p : ℚ) ^ 2 * NumberTheory.fermatQuotientRat p 2 ^ 2 +
        (7 / 48 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  set q := NumberTheory.fermatQuotientRat p 2
  set B := bernoulli (p - 3)
  rw [sum_Icc_reindex_half n]
  have hKernel : Rat.QModEq (p ^ 3)
      (∑ j ∈ Finset.Icc 1 n,
        ((p : ℚ) / 2 - ((n + 1 - j : ℕ) : ℚ)) /
          (((p + 1 - 2 * (n + 1 - j) : ℕ) : ℚ) * ((p + 2 * (n + 1 - j) : ℕ) : ℚ)))
      (-(1 / 4 : ℚ) * harmonic n -
        ((p : ℚ) / 2) * ∑ j ∈ Finset.Icc 1 n, (1 : ℚ) / ((j : ℚ) * (2 * (j : ℚ) - 1)) -
        (p : ℚ) ^ 2 * ∑ j ∈ Finset.Icc 1 n, (1 : ℚ) / ((j : ℚ) * (2 * (j : ℚ) - 1) ^ 2)) := by
    have hSum := Rat.QModEq.sum (Finset.Icc 1 n) fun j hj ↦ by
      have hjI := Finset.mem_Icc.mp hj
      have h := kernel_reindex_modEq_cube hp hp3 hjI.1 hjI.2
      dsimp only at h; exact h
    refine hSum.trans (Rat.QModEq.refl (p ^ 3) _ |>.congr rfl ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← sum_Icc_one_div_eq_harmonic n,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
      · exact Finset.sum_congr rfl fun j hk ↦ by
          have hj1 := (Finset.mem_Icc.mp hk).1
          have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have huQ := two_mul_sub_one_ne_zero hj1
          field_simp [hjQ, huQ]
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hP1 := (harmonic_half_modEq_cube hp hp3).mul_left
    (isModIntegral_div_two_three hp hp3 3 1 2 0 (1 / 4)).neg
  have hP2 := ((sum_inv_mul_two_mul_sub_one_modEq_sq hp hp3).mul_prime_pow_modulus
    (k := 1) (m := 2) (by decide)).mul_left (isModIntegral_div_two_three hp hp3 3 1 1 0 (1 / 2))
  have hP3 := qModEq_mul_prime_pow_lift (p := p) (k := 2)
    (sum_inv_mul_two_mul_sub_one_sq_modEq hp hp3)
  exact hKernel.trans (((hP1.sub hP2).sub hP3).congr (by ring) (by dsimp only [q, B]; ring))

/-! ### Harmonic Division Sums and Lemmas 3.3–3.4 Modulo $p^2$ -/

private lemma sum_div_mul_two_mul_sub_one_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (f g : ℕ → ℚ)
    (hfg : ∀ j ∈ Finset.Icc 1 ((p - 1) / 2),
      Rat.QModEq p (f ((p - 1) / 2 + 1 - j)) (g j))
    (hg : ∀ j ∈ Finset.Icc 1 ((p - 1) / 2), Rat.IsModIntegral p (g j)) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), f k / ((k : ℚ) * (2 * (k : ℚ) - 1)))
      (-(∑ j ∈ Finset.Icc 1 ((p - 1) / 2), g j / (j : ℚ)) -
        ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), f k / (k : ℚ)) := by
  set n := (p - 1) / 2
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hSplit : (∑ k ∈ Finset.Icc 1 n, f k / ((k : ℚ) * (2 * (k : ℚ) - 1))) =
      2 * (∑ k ∈ Finset.Icc 1 n, f k / (2 * (k : ℚ) - 1)) -
        ∑ k ∈ Finset.Icc 1 n, f k / (k : ℚ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2kQ := two_mul_sub_one_ne_zero hk1
    have hPart : (1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1)) =
        2 / (2 * (k : ℚ) - 1) - 1 / (k : ℚ) := by
      rw [div_sub_div _ _ h2kQ hkQ]; congr 1 <;> ring
    have hMul := congrArg (f k * ·) hPart
    ring_nf at hMul ⊢; exact hMul
  rw [hSplit]
  have hReidx : (2 * ∑ k ∈ Finset.Icc 1 n, f k / (2 * (k : ℚ) - 1)) =
      ∑ j ∈ Finset.Icc 1 n, 2 * f (n + 1 - j) * ((p - 2 * j : ℕ) : ℚ)⁻¹ := by
    rw [Finset.mul_sum, sum_Icc_reindex_half n]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjI := Finset.mem_Icc.mp hj
    have hAdd : ((p - 2 * j : ℕ) : ℚ) + 1 = 2 * ((n + 1 - j : ℕ) : ℚ) := by
      exact_mod_cast (by omega : p - 2 * j + 1 = 2 * (n + 1 - j))
    have hSubQ : 2 * ((n + 1 - j : ℕ) : ℚ) - 1 = ((p - 2 * j : ℕ) : ℚ) := by linarith
    rw [hSubQ]; ring
  have hFirst : Rat.QModEq p (2 * ∑ k ∈ Finset.Icc 1 n, f k / (2 * (k : ℚ) - 1))
      (-(∑ j ∈ Finset.Icc 1 n, g j / (j : ℚ))) := by
    rw [hReidx, ← Finset.sum_neg_distrib]
    refine Rat.QModEq.sum (Finset.Icc 1 n) fun j hj ↦ ?_
    have hjI := Finset.mem_Icc.mp hj
    have hF : Rat.QModEq p (2 * f (n + 1 - j)) (2 * g j) :=
      (hfg j hj).mul_left (Rat.isModIntegral_natCast p 2)
    have hInv : Rat.QModEq p (((p - 2 * j : ℕ) : ℚ)⁻¹) (-((2 * (j : ℚ))⁻¹)) := by
      have hBase := qModEq_prime_inv_sub_pow hp (j := 2 * j) (by omega) (by omega) 1
      simp only [pow_one, neg_one_mul] at hBase
      push_cast at hBase; exact hBase
    have hG2Int : Rat.IsModIntegral p (2 * g j) :=
      (Rat.isModIntegral_natCast p 2).mul (hg j hj)
    have hInvInt : Rat.IsModIntegral p (((p - 2 * j : ℕ) : ℚ)⁻¹) :=
      (isModIntegral_inv_of_pos_lt_prime hp (k := p - 2 * j) (by omega) (by omega)).congr
        (one_div _)
    refine ((hF.mul_right hInvInt).trans (hInv.mul_left hG2Int)).congr (by ring) ?_
    have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hjQ]
  exact hFirst.sub (Rat.QModEq.refl p _)

private lemma sum_kernel_mul_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (w : ℕ → ℚ)
    (hw : ∀ k ∈ Finset.Icc 1 ((p - 1) / 2), Rat.IsModIntegral (p ^ 2) (w k)) :
    Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        (((p : ℚ) / 2 - (k : ℚ)) * w k) /
          (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      (-(1 / 4 : ℚ) * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), w ((p - 1) / 2 + 1 - j) / (j : ℚ) -
        ((p : ℚ) / 2) * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2),
          w ((p - 1) / 2 + 1 - j) / ((j : ℚ) * (2 * (j : ℚ) - 1))) := by
  rw [sum_Icc_reindex_half ((p - 1) / 2)]
  have hTerm : ∀ j ∈ Finset.Icc 1 ((p - 1) / 2),
      Rat.QModEq (p ^ 2)
        (((p : ℚ) / 2 - (((p - 1) / 2 + 1 - j : ℕ) : ℚ)) * w ((p - 1) / 2 + 1 - j) /
          (((p + 1 - 2 * ((p - 1) / 2 + 1 - j) : ℕ) : ℚ) *
            ((p + 2 * ((p - 1) / 2 + 1 - j) : ℕ) : ℚ)))
        (-(1 / 4 : ℚ) * (w ((p - 1) / 2 + 1 - j) / (j : ℚ)) -
          ((p : ℚ) / 2) * (w ((p - 1) / 2 + 1 - j) / ((j : ℚ) * (2 * (j : ℚ) - 1)))) := by
    intro j hj
    have hjI := Finset.mem_Icc.mp hj
    have hK := kernel_reindex_modEq_sq hp hp3 hjI.1 hjI.2
    dsimp only at hK
    have hwJ := hw ((p - 1) / 2 + 1 - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have huQ := two_mul_sub_one_ne_zero hjI.1
    refine (hK.mul_right hwJ).congr (div_mul_eq_mul_div _ _ _) ?_
    field_simp [hjQ, huQ]
  refine (Rat.QModEq.sum (Finset.Icc 1 ((p - 1) / 2)) hTerm).congr rfl ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Modulo-$p$ reduction of a kernel-weighted sum over $1 \le k \le (p - 1)/2$ for any $p$-integral
weight sequence `w`:
$$\sum_{k=1}^{(p-1)/2} \frac{(p/2 - k) w_k}{(p + 1 - 2k)(p + 2k)}
  \equiv -\frac{1}{4} \sum_{j=1}^{(p-1)/2} \frac{w_{(p+1)/2 - j}}{j} \pmod{p}.$$ -/
theorem sum_kernel_mul_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (w : ℕ → ℚ)
    (hw : ∀ k ∈ Finset.Icc 1 ((p - 1) / 2), Rat.IsModIntegral p (w k)) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        (((p : ℚ) / 2 - (k : ℚ)) * w k) /
          (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      (-(1 / 4 : ℚ) * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), w ((p - 1) / 2 + 1 - j) / (j : ℚ)) := by
  rw [sum_Icc_reindex_half ((p - 1) / 2)]
  have hTerm : ∀ j ∈ Finset.Icc 1 ((p - 1) / 2),
      Rat.QModEq p
        (((p : ℚ) / 2 - (((p - 1) / 2 + 1 - j : ℕ) : ℚ)) * w ((p - 1) / 2 + 1 - j) /
          (((p + 1 - 2 * ((p - 1) / 2 + 1 - j) : ℕ) : ℚ) *
            ((p + 2 * ((p - 1) / 2 + 1 - j) : ℕ) : ℚ)))
        (-(1 / 4 : ℚ) * (w ((p - 1) / 2 + 1 - j) / (j : ℚ))) := by
    intro j hj
    have hjI := Finset.mem_Icc.mp hj
    have hK := kernel_reindex_modEq hp hp3 hjI.1 hjI.2
    dsimp only at hK
    have hwJ := hw ((p - 1) / 2 + 1 - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact (hK.mul_right hwJ).congr (div_mul_eq_mul_div _ _ _) (by ring)
  refine (Rat.QModEq.sum (Finset.Icc 1 ((p - 1) / 2)) hTerm).congr rfl ?_
  rw [← Finset.mul_sum]

private lemma sum_harmonic_two_mul_div_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k) / (k : ℚ))
      (NumberTheory.fermatQuotientRat p 2 ^ 2 -
        (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 +
        (7 / 24 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hp1 : 2 * ((p - 1) / 2) = p - 1 := by omega
  rw [sum_harmonic_two_mul_div, hp1]
  exact (((altHarmonicSum_one_one_pred_prime_modEq_sq hp hp3).add
    (altHarmonicSum_one_neg_one_pred_prime hp hp3)).add
    ((altHarmonicSum_two_half_prime_modEq_sq hp hp3).mul_left
      (isModIntegral_div_two_three hp hp3 2 1 1 0 (1 / 2)))).congr rfl (by ring)

private lemma sum_harmonic_two_mul_div_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k) / (k : ℚ))
      (NumberTheory.fermatQuotientRat p 2 ^ 2) := by
  set q := NumberTheory.fermatQuotientRat p 2
  exact qModEq_drop_prime_mul (q ^ 2) (-(q ^ 3) + (7 / 24 : ℚ) * bernoulli (p - 3))
    ((sum_harmonic_two_mul_div_modEq_sq hp hp3).congr rfl (by dsimp only [q]; ring))
    (((isModIntegral_fermatQuotientRat_two hp hp3).pow 3).neg.add
      ((isModIntegral_frac_p hp hp3 7 3 1 (7 / 24)).mul
        (isModIntegral_bernoulli_sub_three hp hp3)))

private lemma sum_harmonic_div_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic k / (k : ℚ))
      (2 * NumberTheory.fermatQuotientRat p 2 ^ 2 -
        2 * (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 +
        (7 / 6 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  set q := NumberTheory.fermatQuotientRat p 2
  have hId : (∑ k ∈ Finset.Icc 1 n, harmonic k / (k : ℚ)) =
      (1 / 2 : ℚ) * harmonic n ^ 2 + (1 / 2 : ℚ) * altHarmonicSum [2] n := by
    rw [sum_harmonic_div]; have h2 := two_mul_altHarmonicSum_one_one n; linarith
  rw [hId]
  have hHInt : Rat.IsModIntegral (p ^ 2) (harmonic n) :=
    (NumberTheory.isModIntegral_harmonic_of_lt (k := n) hp (by omega)).pow_right 2
  have hSq := (harmonic_half_modEq_sq hp hp3).pow hHInt 2
  have hTail0 : Rat.QModEq (p ^ 2) ((p : ℚ) ^ 2 * q ^ 4) 0 :=
    Rat.qModEq_mul_prime_pow_zero ((isModIntegral_fermatQuotientRat_two hp hp3).pow 4) (le_refl 2)
  have hSq' : Rat.QModEq (p ^ 2) (harmonic n ^ 2) (4 * q ^ 2 - 4 * (p : ℚ) * q ^ 3) :=
    (hSq.congr rfl (by dsimp only [q])).trans
      (((Rat.QModEq.refl (p ^ 2) (4 * q ^ 2 - 4 * (p : ℚ) * q ^ 3)).add hTail0).congr
        (by ring) (by ring))
  have hHalf := isModIntegral_div_two_three hp hp3 2 1 1 0 (1 / 2)
  exact ((hSq'.mul_left hHalf).add
    ((altHarmonicSum_two_half_prime_modEq_sq hp hp3).mul_left hHalf)).congr rfl
    (by dsimp only [q]; ring)

private lemma sum_harmonic_div_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic k / (k : ℚ))
      (2 * NumberTheory.fermatQuotientRat p 2 ^ 2) := by
  set q := NumberTheory.fermatQuotientRat p 2
  exact qModEq_drop_prime_mul (2 * q ^ 2) (-2 * q ^ 3 + (7 / 6 : ℚ) * bernoulli (p - 3))
    ((sum_harmonic_div_modEq_sq hp hp3).congr rfl (by dsimp only [q]; ring))
    ((((Rat.isModIntegral_intCast p (-2)).congr (by norm_num)).mul
      ((isModIntegral_fermatQuotientRat_two hp hp3).pow 3)).add
      ((isModIntegral_frac_p hp hp3 7 1 1 (7 / 6)).mul
        (isModIntegral_bernoulli_sub_three hp hp3)))

private lemma sum_altHarmonicSum_two_two_mul_div_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), altHarmonicSum [2] (2 * k) / (k : ℚ))
      (-(5 / 4 : ℚ) * bernoulli (p - 3)) := by
  have hp5 := five_le_of_prime_gt_three hp hp3
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hp1 : 2 * ((p - 1) / 2) = p - 1 := by omega
  rw [sum_altHarmonicSum_two_two_mul_div, hp1]
  have h1 := (altHarmonicSum_pair_pred_prime (a := 2) (b := 1) (by decide) (by decide) hp
    (by omega)).congr rfl (by
      rw [show p - 2 - 1 = p - 3 by omega, show (2 : ℕ) + 1 = 3 by decide,
        show Nat.choose 3 2 = 3 by decide])
  exact (((h1.add (altHarmonicSum_two_neg_one_pred_prime hp hp3)).add
    (altHarmonicSum_three_pred_prime_modEq_zero hp hp3)).add
    (altHarmonicSum_neg_three_pred_prime_modEq hp hp3)).congr rfl (by ring)

private lemma sum_altHarmonicSum_two_div (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, altHarmonicSum [2] k / (k : ℚ)) =
      altHarmonicSum [2, 1] n + altHarmonicSum [3] n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h21 : altHarmonicSum [2, 1] (n + 1) =
        altHarmonicSum [2, 1] n + altHarmonicSum [2] n / ((n + 1 : ℕ) : ℚ) := by
      have h := altHarmonicSum_succ_append_singleton [2] 1 n
      simpa [div_eq_mul_inv] using h
    have h3 : altHarmonicSum [3] (n + 1) =
        altHarmonicSum [3] n + 1 / (((n + 1 : ℕ) : ℚ) ^ 3) := by
      have h := altHarmonicSum_succ_append_singleton [] 3 n
      simpa [altHarmonicSum_nil, Int.sign, div_eq_mul_inv] using h
    have h2 : altHarmonicSum [2] (n + 1) =
        altHarmonicSum [2] n + 1 / (((n + 1 : ℕ) : ℚ) ^ 2) := by
      simp [div_eq_mul_inv]
    rw [Icc_succ_right (by omega), Finset.sum_insert (by simp), ih, h21, h3, h2]
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [add_div, show (1 : ℚ) / ((n + 1 : ℕ) : ℚ) ^ 2 / ((n + 1 : ℕ) : ℚ) =
      1 / ((n + 1 : ℕ) : ℚ) ^ 3 by field_simp [hn1]]
    ring

/-- For every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{H(2; k)}{k} \equiv -\frac{3}{2} B_{p-3} \pmod{p}.$$ -/
theorem sum_altHarmonicSum_two_div_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), altHarmonicSum [2] k / (k : ℚ))
      (-(3 / 2 : ℚ) * bernoulli (p - 3)) := by
  rw [sum_altHarmonicSum_two_div]
  have h1 := (altHarmonicSum_pair_half_prime_odd (a := 2) (b := 1) (by decide) (by decide)
    (by decide : Odd (2 + 1)) hp hp3).congr rfl (by
      rw [show (2 : ℕ) + 1 = 3 by decide, show Nat.choose 3 2 = 3 by decide])
  rw [show p - 2 - 1 = p - 3 by omega] at h1
  exact (h1.add (altHarmonicSum_three_half_prime_modEq hp hp3)).congr rfl (by ring)

private lemma harmonic_half_sub_tail_eq (p k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ (p - 1) / 2)
    (hpOdd : p % 2 = 1) :
    harmonic ((p - 1) / 2) - harmonic ((p - 1) / 2 + 1 - k) =
      ∑ i ∈ Finset.Icc 1 (k - 1), (2 : ℚ) / ((p + 1 - 2 * i : ℕ) : ℚ) := by
  set n := (p - 1) / 2
  have hp2 : p = 2 * n + 1 := by omega
  clear_value n
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have ih' := ih (by omega) (by omega)
      have hm1 : m = (m - 1) + 1 := by omega
      have hSub : n + 1 - m = (n + 1 - (m + 1)) + 1 := by omega
      have hTerm : (((n + 1 - m : ℕ) : ℚ))⁻¹ = (2 : ℚ) / ((p + 1 - 2 * m : ℕ) : ℚ) := by
        have hEq : p + 1 - 2 * m = 2 * (n + 1 - m) := by omega
        have hnQ : ((n + 1 - m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hEq, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hnQ]
      rw [Nat.add_sub_cancel]
      conv_rhs => rw [hm1, Icc_succ_right (by omega), Finset.sum_insert (by simp)]
      rw [← hm1, ← ih', ← hTerm]
      conv_rhs => rw [hSub, harmonic_succ]
      ring

private lemma harmonic_half_add_one_sub_modEq_sq {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hk1 : 1 ≤ k) (hkn : k ≤ (p - 1) / 2) :
    Rat.QModEq (p ^ 2) (harmonic ((p - 1) / 2 + 1 - k))
      ((2 : ℚ) / ((p + 1 - 2 * k : ℕ) : ℚ) +
        2 * (p : ℚ) * altHarmonicSum [2] (2 * k) -
        ((p : ℚ) / 2) * altHarmonicSum [2] k +
        harmonic ((p - 1) / 2) + 2 * harmonic (2 * k) - harmonic k) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hBase := harmonic_half_sub_tail_eq p k hk1 hkn (by omega)
  have hTail : harmonic ((p - 1) / 2 + 1 - k) =
      harmonic ((p - 1) / 2) + (2 : ℚ) / ((p + 1 - 2 * k : ℕ) : ℚ) -
        ∑ i ∈ Finset.Icc 1 k, (2 : ℚ) / ((p + 1 - 2 * i : ℕ) : ℚ) := by
    have hkSub : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hkSub, Icc_succ_right (by omega), Finset.sum_insert (by simp)]
    rw [← hkSub, ← hBase]; ring
  have hSumMod : Rat.QModEq (p ^ 2)
      (-∑ i ∈ Finset.Icc 1 k, (2 : ℚ) / ((p + 1 - 2 * i : ℕ) : ℚ))
      (2 * harmonic (2 * k) - harmonic k + 2 * (p : ℚ) * altHarmonicSum [2] (2 * k) -
        ((p : ℚ) / 2) * altHarmonicSum [2] k) := by
    have hNegSum : (-∑ i ∈ Finset.Icc 1 k, (2 : ℚ) / ((p + 1 - 2 * i : ℕ) : ℚ)) =
        ∑ i ∈ Finset.Icc 1 k, 2 * (-(((p - (2 * i - 1) : ℕ) : ℚ)⁻¹)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiI := Finset.mem_Icc.mp hi
      rw [show p + 1 - 2 * i = p - (2 * i - 1) by omega]; ring
    have hTerm : ∀ i ∈ Finset.Icc 1 k,
        Rat.QModEq (p ^ 2) (2 * (-(((p - (2 * i - 1) : ℕ) : ℚ)⁻¹)))
          (2 / (2 * (i : ℚ) - 1) + 2 * (p : ℚ) / (2 * (i : ℚ) - 1) ^ 2) := fun i hi ↦ by
      have hiI := Finset.mem_Icc.mp hi
      have hUi : 2 * i - 1 < p := by omega
      have huQ : ((2 * i - 1 : ℕ) : ℚ) = 2 * (i : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [neg_inv_natCast_sub_eq hUi (by omega), huQ]
      have hRemInt : Rat.IsModIntegral p
          (-((2 : ℚ) / ((2 * (i : ℚ) - 1) ^ 2 * ((p - (2 * i - 1) : ℕ) : ℚ)))) := by
        have h1 := two_mul_sub_one_ne_zero hiI.1
        have h2 : ((p - (2 * i - 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [show -((2 : ℚ) / ((2 * (i : ℚ) - 1) ^ 2 * ((p - (2 * i - 1) : ℕ) : ℚ))) =
          -2 * ((1 : ℚ) / (2 * (i : ℚ) - 1)) ^ 2 * ((1 : ℚ) / ((p - (2 * i - 1) : ℕ) : ℚ))
          by field_simp [h1, h2]]
        exact ((Rat.isModIntegral_intCast p (-2)).mul
          ((isModIntegral_inv_odd_sub_one hp hp3 hiI.1 (by omega)).pow 2)).mul
          (isModIntegral_inv_of_pos_lt_prime hp (k := p - (2 * i - 1)) (by omega) (by omega))
      have hZ := Rat.qModEq_mul_prime_pow_zero hRemInt (le_refl 2)
      rw [show 2 * ((2 * (i : ℚ) - 1)⁻¹ + (p : ℚ) / (2 * (i : ℚ) - 1) ^ 2 -
          (p : ℚ) ^ 2 / ((2 * (i : ℚ) - 1) ^ 2 * ((p - (2 * i - 1) : ℕ) : ℚ))) =
          2 / (2 * (i : ℚ) - 1) + 2 * (p : ℚ) / (2 * (i : ℚ) - 1) ^ 2 +
            (p : ℚ) ^ 2 * (-((2 : ℚ) / ((2 * (i : ℚ) - 1) ^ 2 *
              ((p - (2 * i - 1) : ℕ) : ℚ)))) by ring]
      exact ((Rat.QModEq.refl (p ^ 2) _).add hZ).congr rfl (add_zero _)
    refine ((Rat.QModEq.sum (Finset.Icc 1 k) hTerm).congr hNegSum.symm rfl).congr rfl ?_
    rw [Finset.sum_add_distrib]
    have h1 : (∑ i ∈ Finset.Icc 1 k, (2 : ℚ) / (2 * (i : ℚ) - 1)) =
        2 * harmonic (2 * k) - harmonic k := by
      rw [show (∑ i ∈ Finset.Icc 1 k, (2 : ℚ) / (2 * (i : ℚ) - 1)) =
          2 * ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (2 * (i : ℚ) - 1) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring, sum_inv_two_mul_sub_one]
      ring
    have h2 : (∑ i ∈ Finset.Icc 1 k, 2 * (p : ℚ) / (2 * (i : ℚ) - 1) ^ 2) =
        2 * (p : ℚ) * altHarmonicSum [2] (2 * k) - ((p : ℚ) / 2) * altHarmonicSum [2] k := by
      have hSq := congrArg (fun z : ℚ ↦ 2 * (p : ℚ) * z) (sum_inv_two_mul_sub_one_sq k)
      rw [Finset.mul_sum] at hSq
      calc (∑ i ∈ Finset.Icc 1 k, 2 * (p : ℚ) / (2 * (i : ℚ) - 1) ^ 2)
          = ∑ i ∈ Finset.Icc 1 k, 2 * (p : ℚ) * ((1 : ℚ) / (2 * (i : ℚ) - 1) ^ 2) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 2 * (p : ℚ) * (altHarmonicSum [2] (2 * k) - (1 / 4 : ℚ) * altHarmonicSum [2] k) :=
              hSq
        _ = 2 * (p : ℚ) * altHarmonicSum [2] (2 * k) - ((p : ℚ) / 2) * altHarmonicSum [2] k := by
              ring
    rw [h1, h2]; ring
  rw [hTail, sub_eq_add_neg]
  exact ((Rat.QModEq.refl (p ^ 2) _).add hSumMod).congr rfl (by ring)

private lemma four_div_prime_add_one_modEq_sq (p : ℕ) :
    Rat.QModEq (p ^ 2) ((4 : ℚ) / ((p : ℚ) + 1)) (4 - 4 * (p : ℚ)) := by
  have hp1Ne : (p : ℚ) + 1 ≠ 0 := by positivity
  have hp1Cop : (p + 1).Coprime p := by
    rw [Nat.coprime_comm, add_comm p 1]
    exact Nat.coprime_add_self_right.mpr (Nat.coprime_one_right p)
  have hDiff : (4 : ℚ) / ((p : ℚ) + 1) =
      4 - 4 * (p : ℚ) + (p : ℚ) ^ 2 * ((4 : ℚ) / ((p : ℚ) + 1)) := by
    field_simp [hp1Ne]; ring
  have hInt : Rat.IsModIntegral p ((4 : ℚ) / ((p : ℚ) + 1)) := by
    rw [show (4 : ℚ) / ((p : ℚ) + 1) = (4 : ℚ) / ((p + 1 : ℕ) : ℚ) by push_cast; rfl]
    exact (Rat.isModIntegral_natCast p 4).div_natCast (by omega) hp1Cop
  rw [hDiff]
  exact ((Rat.QModEq.refl (p ^ 2) _).add
    (Rat.qModEq_mul_prime_pow_zero hInt (le_refl 2))).congr rfl (add_zero _)

private lemma sum_harmonic_half_add_one_sub_div_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic ((p - 1) / 2 + 1 - k) / (k : ℚ))
      (-8 * NumberTheory.fermatQuotientRat p 2 +
        4 * NumberTheory.fermatQuotientRat p 2 ^ 2 +
        4 * (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2 +
        8 * (p : ℚ) * NumberTheory.fermatQuotientRat p 2 -
        4 * (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 -
        (7 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  set q := NumberTheory.fermatQuotientRat p 2
  have hStep1 : Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.Icc 1 n, harmonic (n + 1 - k) / (k : ℚ))
      ((∑ k ∈ Finset.Icc 1 n, (2 : ℚ) / ((k : ℚ) * ((p + 1 - 2 * k : ℕ) : ℚ))) +
        2 * (p : ℚ) * (∑ k ∈ Finset.Icc 1 n, altHarmonicSum [2] (2 * k) / (k : ℚ)) -
        ((p : ℚ) / 2) * (∑ k ∈ Finset.Icc 1 n, altHarmonicSum [2] k / (k : ℚ)) +
        harmonic n * harmonic n +
        2 * (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k) / (k : ℚ)) -
        ∑ k ∈ Finset.Icc 1 n, harmonic k / (k : ℚ)) := by
    have hSum := Rat.QModEq.sum (Finset.Icc 1 n) fun k hk ↦ by
      have hkI := Finset.mem_Icc.mp hk
      exact (harmonic_half_add_one_sub_modEq_sq hp hp3 hkI.1 hkI.2).mul_right
        ((isModIntegral_inv_of_pos_lt_prime hp hkI.1 (by omega)).pow_right 2)
    refine hSum.congr (Finset.sum_congr rfl fun k _ ↦ by ring) ?_
    have hTerm : ∀ k ∈ Finset.Icc 1 n,
        (2 / ((p + 1 - 2 * k : ℕ) : ℚ) + 2 * (p : ℚ) * altHarmonicSum [2] (2 * k) -
          (p : ℚ) / 2 * altHarmonicSum [2] k + harmonic n + 2 * harmonic (2 * k) -
          harmonic k) * ((1 : ℚ) / (k : ℚ)) =
        (2 : ℚ) / ((k : ℚ) * ((p + 1 - 2 * k : ℕ) : ℚ)) +
          2 * (p : ℚ) * (altHarmonicSum [2] (2 * k) / (k : ℚ)) -
          ((p : ℚ) / 2) * (altHarmonicSum [2] k / (k : ℚ)) +
          harmonic n * ((1 : ℚ) / (k : ℚ)) + 2 * (harmonic (2 * k) / (k : ℚ)) -
          harmonic k / (k : ℚ) := fun k hk ↦ by
      have hkI := Finset.mem_Icc.mp hk
      have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpQ : ((p + 1 - 2 * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hkQ, hpQ]
    rw [Finset.sum_congr rfl hTerm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_Icc_one_div_eq_harmonic n]
  have hHnInt : Rat.IsModIntegral (p ^ 2) (harmonic n) :=
    (NumberTheory.isModIntegral_harmonic_of_lt (k := n) hp (by omega)).pow_right 2
  have hInvHarm : Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.Icc 1 n, (2 : ℚ) / ((k : ℚ) * ((p + 1 - 2 * k : ℕ) : ℚ)))
      (-8 * q + 8 * (p : ℚ) * q + 4 * (p : ℚ) * q ^ 2) := by
    rw [sum_inv_mul_p_add_one_sub_two_mul hp hp3]
    have hFInt : Rat.IsModIntegral (p ^ 2) (4 - 4 * (p : ℚ)) :=
      (Rat.isModIntegral_natCast (p ^ 2) 4).sub
        ((Rat.isModIntegral_natCast (p ^ 2) 4).mul (Rat.isModIntegral_natCast (p ^ 2) p))
    have hProd := ((four_div_prime_add_one_modEq_sq p).mul_right hHnInt).trans
      ((harmonic_half_modEq_sq hp hp3).mul_left hFInt)
    have hTail : Rat.QModEq (p ^ 2) ((p : ℚ) ^ 2 * (-4 * q ^ 2)) 0 :=
      Rat.qModEq_mul_prime_pow_zero
        (((Rat.isModIntegral_intCast p (-4)).congr (by norm_num)).mul
          ((isModIntegral_fermatQuotientRat_two hp hp3).pow 2)) (le_refl 2)
    exact (hProd.congr rfl (by dsimp only [q])).trans
      (((Rat.QModEq.refl (p ^ 2) (-8 * q + 8 * (p : ℚ) * q + 4 * (p : ℚ) * q ^ 2)).add
        hTail).congr (by ring) (by ring))
  have hT2 := (qModEq_mul_prime_pow_lift (p := p) (k := 1)
    (sum_altHarmonicSum_two_two_mul_div_modEq hp hp3)).mul_left
    (Rat.isModIntegral_natCast (p ^ 2) 2)
  have hT3 := (qModEq_mul_prime_pow_lift (p := p) (k := 1)
    (sum_altHarmonicSum_two_div_modEq hp hp3)).mul_left
    (isModIntegral_div_two_three hp hp3 2 1 1 0 (1 / 2))
  have hT4 := (harmonic_half_modEq_sq hp hp3).pow hHnInt 2
  have hQ4 : Rat.QModEq (p ^ 2) ((p : ℚ) ^ 2 * q ^ 4) 0 :=
    Rat.qModEq_mul_prime_pow_zero ((isModIntegral_fermatQuotientRat_two hp hp3).pow 4) (le_refl 2)
  have hT4' : Rat.QModEq (p ^ 2) (harmonic n * harmonic n) (4 * q ^ 2 - 4 * (p : ℚ) * q ^ 3) :=
    (hT4.congr (by ring) (by dsimp only [q])).trans
      (((Rat.QModEq.refl (p ^ 2) (4 * q ^ 2 - 4 * (p : ℚ) * q ^ 3)).add hQ4).congr
        (by ring) (by ring))
  have hT5 := (sum_harmonic_two_mul_div_modEq_sq hp hp3).mul_left
    (Rat.isModIntegral_natCast (p ^ 2) 2)
  have hT6 := sum_harmonic_div_modEq_sq hp hp3
  exact hStep1.trans ((((((hInvHarm.add hT2).sub hT3).add hT4').add hT5).sub hT6).congr
    (by dsimp only [n]; ring) (by dsimp only [q]; ring))

/-- For every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{H_{(p+1)/2 - k}}{k} \equiv -8 q_p(2) + 4 q_p(2)^2 \pmod{p}.$$ -/
theorem sum_harmonic_half_add_one_sub_div_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic ((p - 1) / 2 + 1 - k) / (k : ℚ))
      (-8 * NumberTheory.fermatQuotientRat p 2 +
        4 * NumberTheory.fermatQuotientRat p 2 ^ 2) := by
  set q := NumberTheory.fermatQuotientRat p 2
  have hQInt := isModIntegral_fermatQuotientRat_two hp hp3
  have hRemInt : Rat.IsModIntegral p
      (4 * q ^ 2 + 8 * q - 4 * q ^ 3 - (7 / 3 : ℚ) * bernoulli (p - 3)) :=
    ((((Rat.isModIntegral_natCast p 4).mul (hQInt.pow 2)).add
      ((Rat.isModIntegral_natCast p 8).mul hQInt)).sub
      ((Rat.isModIntegral_natCast p 4).mul (hQInt.pow 3))).sub
      ((isModIntegral_frac_p hp hp3 7 0 1 (7 / 3)).mul
        (isModIntegral_bernoulli_sub_three hp hp3))
  exact qModEq_drop_prime_mul (-8 * q + 4 * q ^ 2)
    (4 * q ^ 2 + 8 * q - 4 * q ^ 3 - (7 / 3 : ℚ) * bernoulli (p - 3))
    ((sum_harmonic_half_add_one_sub_div_modEq_sq hp hp3).congr rfl (by dsimp only [q]; ring))
    hRemInt

private lemma sum_harmonic_half_add_one_sub_div_mul_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        harmonic ((p - 1) / 2 + 1 - k) / ((k : ℚ) * (2 * (k : ℚ) - 1)))
      (8 * NumberTheory.fermatQuotientRat p 2 -
        6 * NumberTheory.fermatQuotientRat p 2 ^ 2) := by
  set n := (p - 1) / 2
  have hMod := sum_div_mul_two_mul_sub_one_modEq hp hp3
    (fun k ↦ harmonic (n + 1 - k)) (fun j ↦ harmonic j)
    (fun j hj ↦ by
      have hjI := Finset.mem_Icc.mp hj
      rw [show n + 1 - (n + 1 - j) = j by omega])
    (fun j hj ↦ by
      have hjI := Finset.mem_Icc.mp hj
      exact NumberTheory.isModIntegral_harmonic_of_lt (k := j) hp (by omega))
  exact hMod.trans (((sum_harmonic_div_modEq hp hp3).neg.sub
    (sum_harmonic_half_add_one_sub_div_modEq hp hp3)).congr rfl (by ring))

/-- For every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{(p/2 - k) H_k}{(p + 1 - 2k)(p + 2k)} \equiv
  2 q_p(2) - q_p(2)^2 - 6 p q_p(2) + 2 p q_p(2)^2 + p q_p(2)^3
  + \frac{7}{12} p B_{p-3} \pmod{p^2}.$$ -/
theorem sum_kernel_mul_harmonic_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        (((p : ℚ) / 2 - (k : ℚ)) * harmonic k) /
          (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      (2 * NumberTheory.fermatQuotientRat p 2 -
        NumberTheory.fermatQuotientRat p 2 ^ 2 -
        6 * (p : ℚ) * NumberTheory.fermatQuotientRat p 2 +
        2 * (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2 +
        (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 +
        (7 / 12 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  have hKernel := sum_kernel_mul_modEq_sq hp hp3 harmonic fun k hk ↦
    (NumberTheory.isModIntegral_harmonic_of_lt (k := k) hp
      (by have := (Finset.mem_Icc.mp hk).2; omega)).pow_right 2
  have hP1 := (sum_harmonic_half_add_one_sub_div_modEq_sq hp hp3).mul_left
    (isModIntegral_div_two_three hp hp3 2 1 2 0 (1 / 4)).neg
  have hP2 := (qModEq_mul_prime_pow_lift (p := p) (k := 1)
    (sum_harmonic_half_add_one_sub_div_mul_modEq hp hp3)).mul_left
    (isModIntegral_div_two_three hp hp3 2 1 1 0 (1 / 2))
  have hP2' : Rat.QModEq (p ^ 2)
      (((p : ℚ) / 2) * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2),
        harmonic ((p - 1) / 2 + 1 - j) / ((j : ℚ) * (2 * (j : ℚ) - 1)))
      ((1 / 2 : ℚ) * ((p : ℚ) ^ 1 * (8 * NumberTheory.fermatQuotientRat p 2 -
        6 * NumberTheory.fermatQuotientRat p 2 ^ 2))) :=
    hP2.congr (by rw [← mul_assoc, mul_comm (1 / 2 : ℚ) ((p : ℚ) ^ 1), pow_one,
      ← mul_div_assoc, mul_one]) rfl
  exact hKernel.trans ((hP1.sub hP2').congr (by ring) (by ring))

private lemma harmonic_pred_sub_tail_eq (p m : ℕ) (hm : m ≤ p - 1) :
    harmonic (p - 1) - harmonic (p - 1 - m) =
      ∑ i ∈ Finset.Icc 1 m, ((p - i : ℕ) : ℚ)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hSub : p - 1 - m = (p - 1 - (m + 1)) + 1 := by omega
    have hSub2 : p - 1 - m = p - (m + 1) := by omega
    rw [Icc_succ_right (by omega), Finset.sum_insert (by simp), ← ih (by omega), ← hSub2]
    conv_rhs => rw [hSub, harmonic_succ]
    ring

private lemma harmonic_pred_sub_modEq_sq {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : m < p) :
    Rat.QModEq (p ^ 2) (harmonic (p - 1 - m))
      (harmonic m + (p : ℚ) * altHarmonicSum [2] m) := by
  have hTail := harmonic_pred_sub_tail_eq p m (by omega)
  have hEq : harmonic (p - 1 - m) =
      harmonic (p - 1) + ∑ i ∈ Finset.Icc 1 m, (-(((p - i : ℕ) : ℚ)⁻¹)) := by
    rw [Finset.sum_neg_distrib, ← hTail]; ring
  have hSum : Rat.QModEq (p ^ 2)
      (∑ i ∈ Finset.Icc 1 m, (-(((p - i : ℕ) : ℚ)⁻¹)))
      (harmonic m + (p : ℚ) * altHarmonicSum [2] m) := by
    have hTerm : ∀ i ∈ Finset.Icc 1 m,
        Rat.QModEq (p ^ 2) (-(((p - i : ℕ) : ℚ)⁻¹))
          ((1 : ℚ) / (i : ℚ) + (p : ℚ) * ((i : ℚ) ^ 2)⁻¹) := fun i hi ↦ by
      have hiI := Finset.mem_Icc.mp hi
      rw [neg_inv_natCast_sub_eq (by omega) hiI.1]
      have hiQ : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpiQ : ((p - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hRemInt : Rat.IsModIntegral p
          (-((1 : ℚ) / ((i : ℚ) ^ 2 * ((p - i : ℕ) : ℚ)))) := by
        rw [show -((1 : ℚ) / ((i : ℚ) ^ 2 * ((p - i : ℕ) : ℚ))) =
          -(((1 : ℚ) / (i : ℚ)) ^ 2 * ((1 : ℚ) / ((p - i : ℕ) : ℚ))) by field_simp [hiQ, hpiQ]]
        exact (((isModIntegral_inv_of_pos_lt_prime hp hiI.1 (by omega)).pow 2).mul
          (isModIntegral_inv_of_pos_lt_prime hp (k := p - i) (by omega) (by omega))).neg
      have hZ := Rat.qModEq_mul_prime_pow_zero hRemInt (le_refl 2)
      rw [show (i : ℚ)⁻¹ + (p : ℚ) / (i : ℚ) ^ 2 -
          (p : ℚ) ^ 2 / ((i : ℚ) ^ 2 * ((p - i : ℕ) : ℚ)) =
          (1 : ℚ) / (i : ℚ) + (p : ℚ) * ((i : ℚ) ^ 2)⁻¹ +
            (p : ℚ) ^ 2 * (-((1 : ℚ) / ((i : ℚ) ^ 2 * ((p - i : ℕ) : ℚ)))) by
          field_simp [hiQ, hpiQ]; ring]
      exact ((Rat.QModEq.refl (p ^ 2) _).add hZ).congr rfl (add_zero _)
    refine (Rat.QModEq.sum (Finset.Icc 1 m) hTerm).congr rfl ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_Icc_one_div_eq_harmonic m,
      show altHarmonicSum [2] m = ∑ i ∈ Finset.Icc 1 m, ((i : ℚ) ^ 2)⁻¹ by
        simpa using altHarmonicSum_natCast_singleton (m := 2) (by decide) m]
  rw [hEq]
  exact ((harmonic_pred_prime_modEq_sq hp hp3).add hSum).congr rfl (zero_add _)

private lemma harmonic_pred_sub_modEq {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : m < p) :
    Rat.QModEq p (harmonic (p - 1 - m)) (harmonic m) :=
  qModEq_drop_prime_mul (harmonic m) (altHarmonicSum [2] m)
    (harmonic_pred_sub_modEq_sq hp hp3 hm) (isModIntegral_altHarmonicSum_of_lt hp hm [2])

/-- For every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{H(2; 2k - 2)}{k} \equiv 4 q_p(2) - \frac{3}{4} B_{p-3} \pmod{p}.$$ -/
theorem sum_altHarmonicSum_two_two_mul_sub_two_div_modEq {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), altHarmonicSum [2] (2 * k - 2) / (k : ℚ))
      (4 * NumberTheory.fermatQuotientRat p 2 - (3 / 4 : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  have hEq : (∑ k ∈ Finset.Icc 1 n, altHarmonicSum [2] (2 * k - 2) / (k : ℚ)) =
      (∑ k ∈ Finset.Icc 1 n, altHarmonicSum [2] (2 * k) / (k : ℚ)) -
        (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1) ^ 2)) -
        (1 / 4 : ℚ) * altHarmonicSum [3] n := by
    rw [show altHarmonicSum [3] n = ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) ^ 3)⁻¹ by
      simpa using altHarmonicSum_natCast_singleton (m := 3) (by decide) n,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have huQ := two_mul_sub_one_ne_zero hk1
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
    rw [hStep2, hStep1]; field_simp [hkQ, huQ]; ring
  rw [hEq]
  exact (((sum_altHarmonicSum_two_two_mul_div_modEq hp hp3).sub
    (sum_inv_mul_two_mul_sub_one_sq_modEq hp hp3)).sub
    ((altHarmonicSum_three_half_prime_modEq hp hp3).mul_left
      (isModIntegral_frac_p hp hp3 1 2 0 (1 / 4)))).congr rfl (by ring)

private lemma sum_harmonic_two_mul_sub_two_div_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k - 2) / (k : ℚ))
      (NumberTheory.fermatQuotientRat p 2 ^ 2 -
        4 * NumberTheory.fermatQuotientRat p 2 +
        2 * (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2 -
        (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 -
        (7 / 8 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  have hEq : (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k - 2) / (k : ℚ)) =
      (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k) / (k : ℚ)) -
        (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / ((k : ℚ) * (2 * (k : ℚ) - 1))) -
        (1 / 2 : ℚ) * altHarmonicSum [2] n := by
    rw [show altHarmonicSum [2] n = ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) ^ 2)⁻¹ by
      simpa using altHarmonicSum_natCast_singleton (m := 2) (by decide) n,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have huQ := two_mul_sub_one_ne_zero hk1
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
  exact (((sum_harmonic_two_mul_div_modEq_sq hp hp3).sub
    (sum_inv_mul_two_mul_sub_one_modEq_sq hp hp3)).sub
    ((altHarmonicSum_two_half_prime_modEq_sq hp hp3).mul_left
      (isModIntegral_div_two_three hp hp3 2 1 1 0 (1 / 2)))).congr rfl (by ring)

/-- For every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{H_{2k - 2}}{k} \equiv q_p(2)^2 - 4 q_p(2) \pmod{p}.$$ -/
theorem sum_harmonic_two_mul_sub_two_div_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k - 2) / (k : ℚ))
      (NumberTheory.fermatQuotientRat p 2 ^ 2 - 4 * NumberTheory.fermatQuotientRat p 2) := by
  set q := NumberTheory.fermatQuotientRat p 2
  have hQInt := isModIntegral_fermatQuotientRat_two hp hp3
  exact qModEq_drop_prime_mul (q ^ 2 - 4 * q)
    (2 * q ^ 2 - q ^ 3 - (7 / 8 : ℚ) * bernoulli (p - 3))
    ((sum_harmonic_two_mul_sub_two_div_modEq_sq hp hp3).congr rfl (by dsimp only [q]; ring))
    ((((Rat.isModIntegral_natCast p 2).mul (hQInt.pow 2)).sub (hQInt.pow 3)).sub
      ((isModIntegral_frac_p hp hp3 7 3 0 (7 / 8)).mul
        (isModIntegral_bernoulli_sub_three hp hp3)))

private lemma sum_harmonic_p_add_one_sub_two_mul_div_modEq_sq {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (p + 1 - 2 * k) / (k : ℚ))
      (NumberTheory.fermatQuotientRat p 2 ^ 2 -
        4 * NumberTheory.fermatQuotientRat p 2 +
        4 * (p : ℚ) * NumberTheory.fermatQuotientRat p 2 +
        2 * (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2 -
        (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 -
        (13 / 8 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hSum : Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.Icc 1 n, harmonic (p + 1 - 2 * k) / (k : ℚ))
      ((p : ℚ) * ∑ k ∈ Finset.Icc 1 n, altHarmonicSum [2] (2 * k - 2) / (k : ℚ) +
        ∑ k ∈ Finset.Icc 1 n, harmonic (2 * k - 2) / (k : ℚ)) := by
    have hTerm : ∀ k ∈ Finset.Icc 1 n,
        Rat.QModEq (p ^ 2) (harmonic (p + 1 - 2 * k) * ((1 : ℚ) / (k : ℚ)))
          ((harmonic (2 * k - 2) + (p : ℚ) * altHarmonicSum [2] (2 * k - 2)) *
            ((1 : ℚ) / (k : ℚ))) := by
      intro k hk
      have hkI := Finset.mem_Icc.mp hk
      have hSub : p + 1 - 2 * k = p - 1 - (2 * k - 2) := by omega
      have hMod := harmonic_pred_sub_modEq_sq hp hp3 (m := 2 * k - 2) (by omega)
      rw [← hSub] at hMod
      exact hMod.mul_right ((isModIntegral_inv_of_pos_lt_prime hp hkI.1 (by omega)).pow_right 2)
    refine (Rat.QModEq.sum (Finset.Icc 1 n) hTerm).congr
      (Finset.sum_congr rfl fun k _ ↦ by ring) ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hP1 := qModEq_mul_prime_pow_lift (p := p) (k := 1)
    (sum_altHarmonicSum_two_two_mul_sub_two_div_modEq hp hp3)
  exact hSum.trans ((hP1.add (sum_harmonic_two_mul_sub_two_div_modEq_sq hp hp3)).congr
    (by ring) (by ring))

/-- For every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{H_{2k - 2}}{k(2k - 1)} \equiv 4 q_p(2) - 2 q_p(2)^2 \pmod{p}.$$ -/
theorem sum_harmonic_two_mul_sub_two_div_mul_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), harmonic (2 * k - 2) / ((k : ℚ) * (2 * (k : ℚ) - 1)))
      (4 * NumberTheory.fermatQuotientRat p 2 -
        2 * NumberTheory.fermatQuotientRat p 2 ^ 2) := by
  set n := (p - 1) / 2
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hMod := sum_div_mul_two_mul_sub_one_modEq hp hp3
    (fun k ↦ harmonic (2 * k - 2)) (fun j ↦ harmonic (2 * j))
    (fun j hj ↦ by
      have hjI := Finset.mem_Icc.mp hj
      rw [show 2 * (n + 1 - j) - 2 = p - 1 - 2 * j by omega]
      exact harmonic_pred_sub_modEq hp hp3 (m := 2 * j) (by omega))
    (fun j hj ↦ by
      have hjI := Finset.mem_Icc.mp hj
      exact NumberTheory.isModIntegral_harmonic_of_lt (k := 2 * j) hp (by omega))
  exact hMod.trans (((sum_harmonic_two_mul_div_modEq hp hp3).neg.sub
    (sum_harmonic_two_mul_sub_two_div_modEq hp hp3)).congr rfl (by ring))

private lemma sum_harmonic_p_add_one_sub_two_mul_div_mul_modEq {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) :
    Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        harmonic (p + 1 - 2 * k) / ((k : ℚ) * (2 * (k : ℚ) - 1)))
      (4 * NumberTheory.fermatQuotientRat p 2 -
        2 * NumberTheory.fermatQuotientRat p 2 ^ 2) := by
  set n := (p - 1) / 2
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hCong : Rat.QModEq p
      (∑ k ∈ Finset.Icc 1 n, harmonic (p + 1 - 2 * k) / ((k : ℚ) * (2 * (k : ℚ) - 1)))
      (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k - 2) / ((k : ℚ) * (2 * (k : ℚ) - 1))) := by
    refine Rat.QModEq.sum (Finset.Icc 1 n) fun k hk ↦ ?_
    have hkI := Finset.mem_Icc.mp hk
    have hSub : p + 1 - 2 * k = p - 1 - (2 * k - 2) := by omega
    have hH := (harmonic_pred_sub_modEq hp hp3 (m := 2 * k - 2) (by omega)).congr
      (by rw [← hSub]) rfl
    exact (hH.mul_right (isModIntegral_inv_mul_odd hp hp3 hkI.1 hkI.2)).congr (by ring) (by ring)
  exact hCong.trans (sum_harmonic_two_mul_sub_two_div_mul_modEq hp hp3)

/-- For every prime $p > 3$,
$$\sum_{k=1}^{(p-1)/2} \frac{(p/2 - k) H_{2k}}{(p + 1 - 2k)(p + 2k)} \equiv
  q_p(2) - \frac{1}{4} q_p(2)^2 - 3 p q_p(2) + \frac{p}{2} q_p(2)^2
  + \frac{p}{4} q_p(2)^3 + \frac{13}{32} p B_{p-3} \pmod{p^2}.$$ -/
theorem sum_kernel_mul_harmonic_two_mul_modEq_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
        (((p : ℚ) / 2 - (k : ℚ)) * harmonic (2 * k)) /
          (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      (NumberTheory.fermatQuotientRat p 2 -
        (1 / 4 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2 -
        3 * (p : ℚ) * NumberTheory.fermatQuotientRat p 2 +
        ((p : ℚ) / 2) * NumberTheory.fermatQuotientRat p 2 ^ 2 +
        ((p : ℚ) / 4) * NumberTheory.fermatQuotientRat p 2 ^ 3 +
        (13 / 32 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  set n := (p - 1) / 2
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hKernel := sum_kernel_mul_modEq_sq hp hp3 (fun k ↦ harmonic (2 * k)) fun k hk ↦
    (NumberTheory.isModIntegral_harmonic_of_lt (k := 2 * k) hp
      (by have := (Finset.mem_Icc.mp hk).2; omega)).pow_right 2
  have hS1 : (∑ j ∈ Finset.Icc 1 n, harmonic (2 * (n + 1 - j)) / (j : ℚ)) =
      ∑ j ∈ Finset.Icc 1 n, harmonic (p + 1 - 2 * j) / (j : ℚ) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have := Finset.mem_Icc.mp hj; rw [show 2 * (n + 1 - j) = p + 1 - 2 * j by omega]
  have hS2 : (∑ j ∈ Finset.Icc 1 n,
        harmonic (2 * (n + 1 - j)) / ((j : ℚ) * (2 * (j : ℚ) - 1))) =
      ∑ j ∈ Finset.Icc 1 n, harmonic (p + 1 - 2 * j) / ((j : ℚ) * (2 * (j : ℚ) - 1)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have := Finset.mem_Icc.mp hj; rw [show 2 * (n + 1 - j) = p + 1 - 2 * j by omega]
  have hKernel' : Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.Icc 1 n,
        (((p : ℚ) / 2 - (k : ℚ)) * harmonic (2 * k)) /
          (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ)))
      (-(1 / 4 : ℚ) * ∑ j ∈ Finset.Icc 1 n, harmonic (p + 1 - 2 * j) / (j : ℚ) -
        ((p : ℚ) / 2) * ∑ j ∈ Finset.Icc 1 n,
          harmonic (p + 1 - 2 * j) / ((j : ℚ) * (2 * (j : ℚ) - 1))) := by
    refine hKernel.congr rfl ?_
    dsimp only [n] at hS1 hS2; rw [hS1, hS2]
  have hP1 := (sum_harmonic_p_add_one_sub_two_mul_div_modEq_sq hp hp3).mul_left
    (isModIntegral_div_two_three hp hp3 2 1 2 0 (1 / 4)).neg
  have hP2 := (qModEq_mul_prime_pow_lift (p := p) (k := 1)
    (sum_harmonic_p_add_one_sub_two_mul_div_mul_modEq hp hp3)).mul_left
    (isModIntegral_div_two_three hp hp3 2 1 1 0 (1 / 2))
  have hP2' : Rat.QModEq (p ^ 2)
      (((p : ℚ) / 2) * ∑ j ∈ Finset.Icc 1 n,
        harmonic (p + 1 - 2 * j) / ((j : ℚ) * (2 * (j : ℚ) - 1)))
      ((1 / 2 : ℚ) * ((p : ℚ) ^ 1 * (4 * NumberTheory.fermatQuotientRat p 2 -
        2 * NumberTheory.fermatQuotientRat p 2 ^ 2))) :=
    hP2.congr (by rw [← mul_assoc, mul_comm (1 / 2 : ℚ) ((p : ℚ) ^ 1), pow_one,
      ← mul_div_assoc, mul_one]) rfl
  exact hKernel'.trans ((hP1.sub hP2').congr (by ring) (by ring))

end Papers.arxiv_2109_09877
