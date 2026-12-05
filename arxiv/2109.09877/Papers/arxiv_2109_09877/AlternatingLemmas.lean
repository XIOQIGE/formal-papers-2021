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

public import Papers.arxiv_2109_09877.AlternatingHarmonic
public import Papers.arxiv_2109_09877.BernoulliPowerSum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Glaisher, Carlitz, Sun, and Tauraso--Zhao Alternating Harmonic Congruences

This module establishes the binomial supercongruences modulo $p^4$ of Glaisher and Carlitz together
with the half-interval harmonic congruences and alternating multiple harmonic congruences of Z.-H.
Sun, Tauraso, and Tauraso--Zhao required for Mao and Sun's modulo-$p^5$ supercongruence
(`arXiv:2109.09877`), proved unconditionally under standard Lean axioms:

1. **Glaisher's binomial congruence modulo $p^4$** (`glaisher_choose_modEq`): expanding
   $\binom{2p-1}{p-1} = \prod_{k=1}^{p-1} (1 + p/k)$ modulo $p^4$ via $H(1; p-1) \pmod{p^3}$,
   $H(1, 1; p-1) \pmod{p^2}$, and $H(1, 1, 1; p-1) \pmod p$, plus $\binom{3p}{p} \pmod{p^4}$.
2. **Weight-$3$ alternating multiple harmonic congruences modulo $p$**
   (`altHarmonicSum_one_neg_two_pred_prime`, `altHarmonicSum_neg_one_two_pred_prime`,
   `altHarmonicSum_two_neg_one_pred_prime`, `altHarmonicSum_neg_two_one_pred_prime`): combining
   dyadic parity formulas for $H(-2; p-1)$ and $H(-3; p-1)$ with order-reversing index reflection
   $(k_1, k_2) \mapsto (p - k_2, p - k_1)$ and depth-$(1, 1)$ stuffle relations.
3. **Vandermonde binomial system modulo $p^4$ for $2^p$, $2^{2p}$, and $2^{3p}$**
   (`altHarmonicSum_one_one_neg_one_pred_prime`, `altHarmonicSum_tauraso_congruences`,
   `altHarmonicSum_one_neg_one_pred_prime`, `altHarmonicSum_singleton_half_prime_one`,
   `altHarmonicSum_singleton_half_prime_odd`, `altHarmonicSum_singleton_half_prime_even`,
   `altHarmonicSum_singleton_half_prime`): solving simultaneously for $H(1, 1, -1; p-1) \pmod p$,
   $H(1, -1; p-1) \pmod{p^2}$, and $H(1; (p-1)/2) \pmod{p^3}$.
4. **Carlitz's central binomial congruence modulo $p^4$** (`carlitz_central_choose_modEq`):
   proving $(-1)^{(p-1)/2} \binom{p-1}{(p-1)/2} \equiv 4^{p-1} + \frac{p^3}{12} B_{p-3} \pmod{p^4}$
   for every odd prime $p$ (including $p = 3$).

## Main declarations

- `Papers.arxiv_2109_09877.glaisher_choose_modEq`
- `Papers.arxiv_2109_09877.carlitz_central_choose_modEq`
- `Papers.arxiv_2109_09877.altHarmonicSum_singleton_half_prime_one`,
  `Papers.arxiv_2109_09877.altHarmonicSum_singleton_half_prime_odd`,
  `Papers.arxiv_2109_09877.altHarmonicSum_singleton_half_prime_even`,
  `Papers.arxiv_2109_09877.altHarmonicSum_singleton_half_prime`
- `Papers.arxiv_2109_09877.altHarmonicSum_one_neg_two_pred_prime`,
  `Papers.arxiv_2109_09877.altHarmonicSum_neg_one_two_pred_prime`,
  `Papers.arxiv_2109_09877.altHarmonicSum_two_neg_one_pred_prime`,
  `Papers.arxiv_2109_09877.altHarmonicSum_neg_two_one_pred_prime`,
  `Papers.arxiv_2109_09877.altHarmonicSum_one_one_neg_one_pred_prime`,
  `Papers.arxiv_2109_09877.altHarmonicSum_tauraso_congruences`
- `Papers.arxiv_2109_09877.altHarmonicSum_one_neg_one_pred_prime`

## Source correspondence

- `main.tex`, Section 2:
  `glaisher_choose_modEq`.
- `main.tex`, Section 2:
  `carlitz_central_choose_modEq`.
- `main.tex`, Section 2:
  `altHarmonicSum_singleton_half_prime_one`, `altHarmonicSum_singleton_half_prime_odd`,
  `altHarmonicSum_singleton_half_prime_even`, `altHarmonicSum_singleton_half_prime`.
- `main.tex`, Section 2:
  `altHarmonicSum_one_neg_two_pred_prime`, `altHarmonicSum_neg_one_two_pred_prime`,
  `altHarmonicSum_two_neg_one_pred_prime`, `altHarmonicSum_neg_two_one_pred_prime`,
  `altHarmonicSum_one_one_neg_one_pred_prime`, `altHarmonicSum_tauraso_congruences`.
- `main.tex`, Section 2:
  `altHarmonicSum_one_neg_one_pred_prime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_09877

/-! ### Prime Integrality, Unit Cancellation, and Finite-Product Helpers -/

private lemma five_le_of_three_lt_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : 5 ≤ p := by
  have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide : ¬ Nat.Prime 4)
  omega

private lemma coprime_of_pos_lt_prime {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    k.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hkp)).symm

private lemma coprime_two_three_pow {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (i j m : ℕ) :
    (2 ^ i * 3 ^ j).Coprime (p ^ m) := by
  have h2 : (2 : ℕ).Coprime p := coprime_of_pos_lt_prime hp (by decide) (by omega)
  have h3 : (3 : ℕ).Coprime p := coprime_of_pos_lt_prime hp (by decide) hp3
  exact ((h2.pow_left i).mul_left (h3.pow_left j)).pow_right m

private lemma isModIntegral_div_two_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (m : ℕ)
    (a : ℤ) (i j : ℕ) {q : ℚ}
    (hq : q = (a : ℚ) / ((2 ^ i * 3 ^ j : ℕ) : ℚ) := by norm_num) :
    Rat.IsModIntegral (p ^ m) q := by
  have hb0 : 2 ^ i * 3 ^ j ≠ 0 :=
    mul_ne_zero (pow_ne_zero i two_ne_zero) (pow_ne_zero j (by decide))
  exact ((Rat.isModIntegral_intCast (p ^ m) a).div_natCast hb0
    (coprime_two_three_pow hp hp3 i j m)).congr hq.symm

private lemma isModIntegral_frac_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (a : ℤ) (i j : ℕ)
    {q : ℚ} (hq : q = (a : ℚ) / ((2 ^ i * 3 ^ j : ℕ) : ℚ) := by norm_num) :
    Rat.IsModIntegral p q := by
  simpa using isModIntegral_div_two_three hp hp3 1 a i j hq

private lemma qModEq_mul_int {M : ℕ} (c : ℤ) {x y : ℚ} (h : Rat.QModEq M x y) :
    Rat.QModEq M ((c : ℚ) * x) ((c : ℚ) * y) :=
  h.mul_left (Rat.isModIntegral_intCast M c)

private lemma qModEq_cancel_two_three {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (b i j : ℕ)
    (hb : b = 2 ^ i * 3 ^ j := by norm_num) {x y : ℚ}
    (h : Rat.QModEq (p ^ m) ((b : ℚ) * x) ((b : ℚ) * y)) :
    Rat.QModEq (p ^ m) x y := by
  have hb0 : (b : ℚ) ≠ 0 := by
    subst hb
    exact_mod_cast mul_ne_zero (pow_ne_zero i two_ne_zero) (pow_ne_zero j (by decide))
  have hInv : Rat.IsModIntegral (p ^ m) ((1 : ℚ) / (b : ℚ)) :=
    isModIntegral_div_two_three hp hp3 m 1 i j (by subst hb; rfl)
  exact (h.mul_left hInv).congr (by field_simp [hb0]) (by field_simp [hb0])

private lemma qModEq_cancel_prime_pow {p k m : ℕ} (hp0 : p ≠ 0) (hm : 1 ≤ m) {x y : ℚ}
    (hx : Rat.IsModIntegral (p ^ m) x) (hy : Rat.IsModIntegral (p ^ m) y)
    (h : Rat.QModEq (p ^ (k + m)) ((p : ℚ) ^ k * x) ((p : ℚ) ^ k * y)) :
    Rat.QModEq (p ^ m) x y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    have hpow : p ^ (k + 1 + m) = p * p ^ (k + m) := by
      rw [show k + 1 + m = (k + m) + 1 by omega, pow_succ']
    have hxP : Rat.IsModIntegral p x := (Rat.isModIntegral_pow_iff hm).mp hx
    have hyP : Rat.IsModIntegral p y := (Rat.isModIntegral_pow_iff hm).mp hy
    have hIntPX : Rat.IsModIntegral (p ^ (k + m)) ((p : ℚ) ^ k * x) :=
      ((Rat.isModIntegral_natCast _ p).pow k).mul (hxP.pow_right (k + m))
    have hIntPY : Rat.IsModIntegral (p ^ (k + m)) ((p : ℚ) ^ k * y) :=
      ((Rat.isModIntegral_natCast _ p).pow k).mul (hyP.pow_right (k + m))
    exact Rat.QModEq.cancel_natCast_modulus hp0 hIntPX hIntPY
      ((hpow ▸ h).congr (by rw [pow_succ']; ring) (by rw [pow_succ']; ring))

private lemma qModEq_drop_prime_pow {p m n : ℕ} (hmn : m ≤ n) {a : ℚ} (b r : ℚ)
    (h : Rat.QModEq (p ^ n) a (b + (p : ℚ) ^ m * r)) (hr : Rat.IsModIntegral p r) :
    Rat.QModEq (p ^ m) a b :=
  (h.of_dvd (Nat.pow_dvd_pow p hmn)).trans
    (((Rat.QModEq.refl (p ^ m) b).add
      (Rat.qModEq_mul_prime_pow_zero hr (le_refl m))).congr rfl (add_zero b))

private lemma isModIntegral_fermatQuotientRat_two {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    Rat.IsModIntegral p (NumberTheory.fermatQuotientRat p 2) := by
  let : Fact p.Prime := ⟨hp⟩
  have hMod := (NumberTheory.fermatQuotientRat_two_modEq_harmonic hp2).of_dvd
    (dvd_pow_self p two_ne_zero)
  have hCop2 : (2 : ℕ).Coprime p := coprime_of_pos_lt_prime hp (by decide) hp2
  have hHn : Rat.IsModIntegral p (harmonic ((p - 1) / 2)) :=
    NumberTheory.isModIntegral_harmonic_of_lt hp (by omega)
  have hHalf : Rat.IsModIntegral p (-(1 / 2 : ℚ)) :=
    (Rat.isModIntegral_div_two_pow (M := p) (k := 1) (-1) hCop2).congr (by norm_num)
  have hEighth : Rat.IsModIntegral p (1 / 8 : ℚ) :=
    (Rat.isModIntegral_div_two_pow (M := p) (k := 3) 1 hCop2).congr (by norm_num)
  exact hMod.isModIntegral_left
    ((hHalf.mul hHn).add ((hEighth.mul (Rat.isModIntegral_natCast p p)).mul (hHn.pow 2)))

private lemma two_pow_pred_eq_fermatQuotient {p : ℕ} (hp0 : p ≠ 0) :
    (2 : ℚ) ^ (p - 1) = 1 + (p : ℚ) * NumberTheory.fermatQuotientRat p 2 := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  rw [NumberTheory.fermatQuotientRat_def]; push_cast; field_simp [hpQ]; ring

private lemma two_pow_prime_eq_fermatQuotient {p : ℕ} (hp : p.Prime) :
    (2 : ℚ) ^ p = 2 * (1 + (p : ℚ) * NumberTheory.fermatQuotientRat p 2) := by
  conv_lhs => rw [show p = (p - 1) + 1 by have := hp.one_le; omega, pow_succ']
  rw [two_pow_pred_eq_fermatQuotient hp.ne_zero]

private lemma prod_Icc_one_eq_prod_range {α : Type*} [CommMonoid α] (m : ℕ) (f : ℕ → α) :
    (∏ k ∈ Finset.Icc 1 m, f k) = ∏ i ∈ Finset.range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIns : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIns, Finset.prod_insert (by simp), ih, Finset.prod_range_succ, mul_comm]

private lemma sum_Icc_one_eq_sum_range_rat (m : ℕ) (f : ℕ → ℚ) :
    (∑ k ∈ Finset.Icc 1 m, f k) = ∑ i ∈ Finset.range m, f (i + 1) := by
  simpa using congrArg Multiplicative.toAdd
    (prod_Icc_one_eq_prod_range (α := Multiplicative ℚ) m (fun k ↦ Multiplicative.ofAdd (f k)))

private lemma altHarmonicSum_pos_singleton_eq_sum_inv_pow {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    altHarmonicSum [(a : ℤ)] n = ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) ^ a)⁻¹ := by
  rw [altHarmonicSum_singleton, Int.sign_eq_one_of_pos (Nat.cast_pos.mpr ha), Int.natAbs_natCast]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [one_div]

private lemma altHarmonicSum_neg_singleton_eq_sum {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    altHarmonicSum [-(m : ℤ)] n = ∑ k ∈ Finset.Icc 1 n, ((-1 : ℚ) ^ k) / ((k : ℚ) ^ m) := by
  have hSign : (-(m : ℤ)).sign = -1 := by
    rw [Int.sign_neg, Int.sign_eq_one_of_pos (Nat.cast_pos.mpr hm)]
  rw [altHarmonicSum_singleton, hSign, Int.natAbs_neg, Int.natAbs_natCast]; push_cast; rfl

private lemma altHarmonicSum_pos_neg_pair_eq_sum {a m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    altHarmonicSum [(a : ℤ), -(m : ℤ)] n =
      ∑ k ∈ Finset.Icc 1 n,
        altHarmonicSum [(a : ℤ)] (k - 1) * (((-1 : ℚ) ^ k) / ((k : ℚ) ^ m)) := by
  have hSign : (-(m : ℤ)).sign = -1 := by
    rw [Int.sign_neg, Int.sign_eq_one_of_pos (Nat.cast_pos.mpr hm)]
  rw [altHarmonicSum_pair, hSign, Int.natAbs_neg, Int.natAbs_natCast]; push_cast; rfl

private lemma qModEq_prime_inv_sub {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    Rat.QModEq p (((p - k : ℕ) : ℚ)⁻¹) (-((k : ℚ)⁻¹)) := by
  set D : ℕ := (p - k) * k
  have hD0 : D ≠ 0 := mul_ne_zero (by omega) (by omega)
  have hDC : D.Coprime p :=
    (coprime_of_pos_lt_prime hp (by omega) (by omega)).mul_left (coprime_of_pos_lt_prime hp hk0 hkp)
  have hDiff : (((p - k : ℕ) : ℚ)⁻¹) - (-((k : ℚ)⁻¹)) = ((p : ℤ) : ℚ) / (D : ℚ) := by
    have hpkQ : ((p - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : ((p - k : ℕ) : ℚ) + (k : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : k ≤ p)
    dsimp only [D]; push_cast; field_simp [hpkQ, hkQ]; linear_combination hsum
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div hD0 hDC hDiff
  exact ⟨hPair.1, hPair.2 (dvd_refl _)⟩

private lemma choose_mul_prime_center {c p : ℕ} (hp0 : p ≠ 0) (hc : 1 ≤ c) :
    (((c * p).choose p : ℕ) : ℚ) = (c : ℚ) * (((c * p - 1).choose (p - 1) : ℕ) : ℚ) := by
  have hcp : 1 ≤ c * p := Nat.mul_pos hc (Nat.pos_of_ne_zero hp0)
  have hNat : c * p * (c * p - 1).choose (p - 1) = (c * p).choose p * p := by
    have h := Nat.add_one_mul_choose_eq (c * p - 1) (p - 1)
    rwa [Nat.sub_add_cancel hcp, Nat.sub_add_cancel (Nat.pos_of_ne_zero hp0)] at h
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp0 : (p : ℚ) ≠ 0)
  have hQ : (((c * p).choose p : ℕ) : ℚ) * (p : ℚ) =
      ((c * p : ℕ) : ℚ) * (((c * p - 1).choose (p - 1) : ℕ) : ℚ) := by exact_mod_cast hNat.symm
  rw [hQ, Nat.cast_mul]; ring

/-! ### Full-Interval Elementary Symmetric Sums and Glaisher's Congruence -/

private lemma altHarmonicSum_one_pred_prime_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 3) (altHarmonicSum [1] (p - 1))
      (-(1 / 3 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 3)) := by
  have hEq := altHarmonicSum_pos_singleton_eq_sum_inv_pow (le_refl 1) (p - 1)
  simp only [Nat.cast_one] at hEq
  rw [hEq]
  exact (sum_inv_pow_pred_prime_odd (a := 1) (le_refl 1) odd_one hp (by omega)).congr rfl
    (by rw [show p - 1 - 2 = p - 3 by omega]; push_cast; ring)

private lemma altHarmonicSum_two_pred_prime_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2) (altHarmonicSum [2] (p - 1))
      ((2 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  have hp5 := five_le_of_three_lt_prime hp hp3
  have hEq := altHarmonicSum_pos_singleton_eq_sum_inv_pow (a := 2) (by decide) (p - 1)
  simp only [Nat.cast_ofNat] at hEq
  rw [hEq]
  exact (sum_inv_pow_pred_prime_even (a := 2) (by decide) ⟨1, rfl⟩ hp (by omega)).congr rfl
    (by rw [show p - 2 - 1 = p - 3 by omega]; push_cast; ring)

private lemma altHarmonicSum_three_pred_prime_modEq_zero {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    Rat.QModEq p (altHarmonicSum [3] (p - 1)) 0 := by
  have hEq : altHarmonicSum [3] (p - 1) = ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ℚ) ^ 3)⁻¹ := by
    simpa using altHarmonicSum_pos_singleton_eq_sum_inv_pow (a := 3) (by decide) (p - 1)
  have hRefl : altHarmonicSum [3] (p - 1) =
      ∑ k ∈ Finset.Icc 1 (p - 1), (((p - k : ℕ) : ℚ) ^ 3)⁻¹ := by
    rw [hEq]
    symm
    refine Finset.sum_bij (fun k _ ↦ p - k) (fun k hk ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun b hb ↦ ⟨p - b, ?_, ?_⟩) (fun k _ ↦ rfl)
    · have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
    · have := Finset.mem_Icc.mp hb; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have := Finset.mem_Icc.mp hb; omega
  have hNeg : Rat.QModEq p (altHarmonicSum [3] (p - 1)) (-altHarmonicSum [3] (p - 1)) := by
    refine (Rat.QModEq.sum (Finset.Icc 1 (p - 1))
      (f := fun k ↦ (((p - k : ℕ) : ℚ) ^ 3)⁻¹) (g := fun k ↦ -(((k : ℚ) ^ 3)⁻¹))
      fun k hk ↦ ?_).congr hRefl.symm (by rw [hEq, Finset.sum_neg_distrib])
    obtain ⟨hk1, hkp1⟩ := Finset.mem_Icc.mp hk
    have hkp : k < p := by have := hp.pos; omega
    have hIntL : Rat.IsModIntegral p (((p - k : ℕ) : ℚ)⁻¹) :=
      ((Rat.isModIntegral_one p).div_natCast (by omega)
        (coprime_of_pos_lt_prime hp (by omega) (by omega))).congr (one_div _)
    exact ((qModEq_prime_inv_sub hp hk1 hkp).pow hIntL 3).congr (inv_pow _ 3)
      (by rw [neg_pow, inv_pow]; norm_num)
  have hTwo : Rat.QModEq p (2 * altHarmonicSum [3] (p - 1)) 0 :=
    (hNeg.add (Rat.QModEq.refl p _)).congr (by ring) (by ring)
  have hHalf : Rat.IsModIntegral p ((1 : ℚ) / 2) :=
    (Rat.isModIntegral_one p).div_natCast two_ne_zero (coprime_of_pos_lt_prime hp (by decide) hp2)
  exact (hTwo.mul_left hHalf).congr (by ring) (by ring)

private lemma altHarmonicSum_one_one_pred_prime_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2) (altHarmonicSum [1, 1] (p - 1))
      (-(1 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  have hp5 := five_le_of_three_lt_prime hp hp3
  let : Fact p.Prime := ⟨hp⟩
  have hH1_0 := NumberTheory.wolstenholme_harmonic_pred_prime_modEq_zero hp5
  have hH1Int : Rat.IsModIntegral (p ^ 2) (harmonic (p - 1)) :=
    (NumberTheory.isModIntegral_harmonic_of_lt hp (by omega)).pow_right 2
  have hSq0 : Rat.QModEq (p ^ 2) (harmonic (p - 1) ^ 2) 0 :=
    (hH1_0.pow hH1Int 2).congr rfl (by norm_num)
  have hTwoMul : Rat.QModEq (p ^ 2) ((2 : ℕ) * altHarmonicSum [1, 1] (p - 1))
      ((2 : ℕ) * (-(1 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3))) :=
    (hSq0.sub (altHarmonicSum_two_pred_prime_modEq hp hp3)).congr
      (by push_cast; exact (two_mul_altHarmonicSum_one_one (p - 1)).symm) (by push_cast; ring)
  exact qModEq_cancel_two_three hp hp3 2 1 0 (by norm_num) hTwoMul

private lemma altHarmonicSum_one_one_one_pred_prime_modEq_zero {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [1, 1, 1] (p - 1)) 0 := by
  have hp5 := five_le_of_three_lt_prime hp hp3
  let : Fact p.Prime := ⟨hp⟩
  have hH1_0 : Rat.QModEq p (harmonic (p - 1)) 0 :=
    (NumberTheory.wolstenholme_harmonic_pred_prime_modEq_zero hp5).of_dvd
      (dvd_pow_self p two_ne_zero)
  have hH1Int : Rat.IsModIntegral p (harmonic (p - 1)) :=
    NumberTheory.isModIntegral_harmonic_of_lt hp (by omega)
  have hH2Int : Rat.IsModIntegral p (altHarmonicSum [2] (p - 1)) :=
    isModIntegral_altHarmonicSum_of_lt hp (by omega) [2]
  have hCube0 : Rat.QModEq p (harmonic (p - 1) ^ 3) 0 :=
    (hH1_0.pow hH1Int 3).congr rfl (by norm_num)
  have hProd0 : Rat.QModEq p (3 * harmonic (p - 1) * altHarmonicSum [2] (p - 1)) 0 :=
    ((qModEq_mul_int 3 hH1_0).mul_right hH2Int).congr (by push_cast; ring) (by ring)
  have hH3_0 : Rat.QModEq p (2 * altHarmonicSum [3] (p - 1)) 0 :=
    (qModEq_mul_int 2 (altHarmonicSum_three_pred_prime_modEq_zero hp (by omega))).congr
      (by push_cast; rfl) (by ring)
  have hSix : Rat.QModEq (p ^ 1) ((6 : ℕ) * altHarmonicSum [1, 1, 1] (p - 1)) ((6 : ℕ) * 0) := by
    rw [pow_one]
    exact ((hCube0.sub hProd0).add hH3_0).congr
      (by push_cast; exact (six_mul_altHarmonicSum_one_one_one (p - 1)).symm) (by push_cast; ring)
  simpa using qModEq_cancel_two_three hp hp3 6 1 1 (by norm_num) hSix

private lemma prod_one_add_mul_prime_pred_modEq_pow_four {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (c : ℚ) (hc : Rat.IsModIntegral p c) :
    Rat.QModEq (p ^ 4)
      (∏ k ∈ Finset.Icc 1 (p - 1), (1 + c * (p : ℚ) / (k : ℚ)))
      (1 - ((c + c ^ 2) / 3) * (p : ℚ) ^ 3 * bernoulli (p - 3)) := by
  have hLt : p - 1 < p := by have := hp.pos; omega
  refine (qModEq_prod_one_add_mul_prime_pow_four hp hLt c hc).trans ?_
  have hc4 : Rat.IsModIntegral (p ^ 4) c := hc.pow_right 4
  have h1 := ((altHarmonicSum_one_pred_prime_modEq hp hp3).mul_prime_pow_modulus
    (k := 1) (m := 3) (by omega)).mul_left hc4
  have h2 := ((altHarmonicSum_one_one_pred_prime_modEq hp hp3).mul_prime_pow_modulus
    (k := 2) (m := 2) (by omega)).mul_left (hc4.pow 2)
  have h3_1 : Rat.QModEq (p ^ 1) (altHarmonicSum [1, 1, 1] (p - 1)) 0 := by
    rw [pow_one]; exact altHarmonicSum_one_one_one_pred_prime_modEq_zero hp hp3
  have h3 := (h3_1.mul_prime_pow_modulus (k := 3) (m := 1) (le_refl 1)).mul_left (hc4.pow 3)
  exact ((((Rat.QModEq.refl (p ^ 4) 1).add h1).add h2).add h3).congr (by ring) (by ring)

/-- **Glaisher's binomial supercongruence modulo $p^4$**: for every prime $p > 3$,
$$\binom{2p - 1}{p - 1} \equiv 1 - \frac{2}{3} p^3 B_{p - 3} \pmod{p^4}.$$ -/
theorem glaisher_choose_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 4) (((2 * p - 1).choose (p - 1) : ℕ) : ℚ)
      (1 - (2 / 3 : ℚ) * (p : ℚ) ^ 3 * bernoulli (p - 3)) := by
  have hChoose : (((2 * p - 1).choose (p - 1) : ℕ) : ℚ) =
      ∏ k ∈ Finset.Icc 1 (p - 1), (1 + 1 * (p : ℚ) / (k : ℚ)) := by
    rw [show 2 * p - 1 = p + (p - 1) by have := hp.pos; omega,
      NumberTheory.choose_add_eq_prod_range p (p - 1), prod_Icc_one_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hChoose]
  exact (prod_one_add_mul_prime_pred_modEq_pow_four hp hp3 1 (Rat.isModIntegral_one p)).congr
    rfl (by ring)

private lemma choose_three_mul_prime_modEq_pow_four {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 4) (((3 * p).choose p : ℕ) : ℚ)
      (3 - 6 * (p : ℚ) ^ 3 * bernoulli (p - 3)) := by
  have hEq : (((3 * p).choose p : ℕ) : ℚ) =
      ((3 : ℤ) : ℚ) * ∏ k ∈ Finset.Icc 1 (p - 1), (1 + 2 * (p : ℚ) / (k : ℚ)) := by
    rw [choose_mul_prime_center hp.ne_zero (by decide : 1 ≤ 3),
      show 3 * p - 1 = 2 * p + (p - 1) by have := hp.pos; omega,
      NumberTheory.choose_add_eq_prod_range (2 * p) (p - 1), prod_Icc_one_eq_prod_range]
    push_cast
    exact congrArg (3 * ·) (Finset.prod_congr rfl fun i _ ↦ by ring)
  rw [hEq]
  exact (qModEq_mul_int 3 (prod_one_add_mul_prime_pred_modEq_pow_four hp hp3 2
    ((Rat.isModIntegral_natCast p 2).congr (by norm_num)))).congr rfl (by push_cast; ring)

/-! ### Weight-3 Alternating Multiple Harmonic Sums Modulo $p$ -/

private lemma altHarmonicSum_two_half_prime_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2) (altHarmonicSum [2] ((p - 1) / 2))
      ((7 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  have hp5 := five_le_of_three_lt_prime hp hp3
  have hEq := altHarmonicSum_pos_singleton_eq_sum_inv_pow (a := 2) (by decide) ((p - 1) / 2)
  simp only [Nat.cast_ofNat] at hEq
  rw [hEq]
  exact (sum_inv_pow_half_prime_even (a := 2) (by decide) ⟨1, rfl⟩ hp (by omega)).congr rfl
    (by rw [show p - 2 - 1 = p - 3 by omega]; push_cast; ring)

private lemma altHarmonicSum_three_half_prime_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [3] ((p - 1) / 2)) (-2 * bernoulli (p - 3)) := by
  have hp5 := five_le_of_three_lt_prime hp hp3
  have hEq := altHarmonicSum_pos_singleton_eq_sum_inv_pow (a := 3) (by decide) ((p - 1) / 2)
  simp only [Nat.cast_ofNat] at hEq
  rw [hEq]
  exact (sum_inv_pow_half_prime_odd (a := 3) (by decide) ⟨1, by decide⟩ hp (by omega)).congr rfl
    (by push_cast; ring)

private lemma altHarmonicSum_neg_two_pred_prime_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2) (altHarmonicSum [-2] (p - 1))
      ((1 / 2 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hp1 : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hId : altHarmonicSum [-2] (p - 1) =
      (1 / 2 : ℚ) * altHarmonicSum [2] ((p - 1) / 2) - altHarmonicSum [2] (p - 1) := by
    conv_lhs => rw [hp1]; rw [altHarmonicSum_neg_two_two_mul, ← hp1]
  rw [hId]
  have hHalfInt : Rat.IsModIntegral (p ^ 2) (1 / 2 : ℚ) :=
    isModIntegral_div_two_three hp hp3 2 1 1 0
  exact (((altHarmonicSum_two_half_prime_modEq hp hp3).mul_left hHalfInt).sub
    (altHarmonicSum_two_pred_prime_modEq hp hp3)).congr rfl (by ring)

private lemma altHarmonicSum_neg_three_pred_prime_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [-3] (p - 1)) (-(1 / 2 : ℚ) * bernoulli (p - 3)) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hp1 : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hId : altHarmonicSum [-3] (p - 1) =
      (1 / 4 : ℚ) * altHarmonicSum [3] ((p - 1) / 2) - altHarmonicSum [3] (p - 1) := by
    conv_lhs => rw [hp1]; rw [altHarmonicSum_neg_three_two_mul, ← hp1]
  rw [hId]
  have hQuarterInt : Rat.IsModIntegral p (1 / 4 : ℚ) := isModIntegral_frac_p hp hp3 1 2 0
  exact (((altHarmonicSum_three_half_prime_modEq hp hp3).mul_left hQuarterInt).sub
    (altHarmonicSum_three_pred_prime_modEq_zero hp (by omega))).congr rfl (by ring)

private lemma sum_Icc_pair_reflect (p : ℕ) (g₁ g₂ : ℕ → ℚ) :
    (∑ k₂ ∈ Finset.Icc 1 (p - 1), (∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), g₁ k₁) * g₂ k₂) =
      ∑ k₂ ∈ Finset.Icc 1 (p - 1),
        (∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), g₂ (p - k₁)) * g₁ (p - k₂) := by
  let T : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 (p - 1)) ×ˢ (Finset.Icc 1 (p - 1))).filter fun x ↦ x.1 < x.2
  have hToTri : ∀ f₁ f₂ : ℕ → ℚ,
      (∑ k₂ ∈ Finset.Icc 1 (p - 1), (∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), f₁ k₁) * f₂ k₂) =
        ∑ x ∈ T, f₁ x.1 * f₂ x.2 := fun f₁ f₂ ↦ by
    dsimp only [T]
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]
    have hFilter : (Finset.Icc 1 (p - 1)).filter (· < k₂) = Finset.Icc 1 (k₂ - 1) := by
      ext k₁; simp only [Finset.mem_filter, Finset.mem_Icc]
      have := Finset.mem_Icc.mp hk₂; omega
    rw [hFilter]
  rw [hToTri g₁ g₂, hToTri (fun k ↦ g₂ (p - k)) (fun k ↦ g₁ (p - k))]
  refine Finset.sum_bij (fun x _ ↦ (p - x.2, p - x.1)) (fun x hx ↦ ?_) (fun a ha b hb hab ↦ ?_)
    (fun y hy ↦ ⟨(p - y.2, p - y.1), ?_, ?_⟩) (fun x hx ↦ ?_)
  · simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx ⊢; omega
  · simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ha hb
    ext <;> simp only [Prod.mk.injEq] at hab <;> omega
  · simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hy ⊢; omega
  · simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hy
    ext <;> dsimp only <;> omega
  · simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    dsimp only; rw [show p - (p - x.2) = x.2 by omega, show p - (p - x.1) = x.1 by omega, mul_comm]

private lemma altHarmonic_term_reflect_modEq {p k : ℕ} {c : ℤ} (hp : p.Prime) (hp2 : 2 < p)
    (hc : c ≠ 0) (hk1 : 1 ≤ k) (hkp1 : k ≤ p - 1) :
    Rat.QModEq p (((c.sign : ℚ) ^ (p - k)) / (((p - k : ℕ) : ℚ) ^ c.natAbs))
      ((c.sign : ℚ) * (-1 : ℚ) ^ c.natAbs * (((c.sign : ℚ) ^ k) / ((k : ℚ) ^ c.natAbs))) := by
  have hkp : k < p := by have := hp.pos; omega
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two (by omega)
  have hSignPow : (c.sign : ℚ) ^ (p - k) = (c.sign : ℚ) * (c.sign : ℚ) ^ k := by
    have hSignCases : c.sign = 1 ∨ c.sign = -1 := by
      rcases lt_trichotomy c 0 with hlt | rfl | hgt
      · exact Or.inr (Int.sign_eq_neg_one_of_neg hlt)
      · exact absurd rfl hc
      · exact Or.inl (Int.sign_eq_one_of_pos hgt)
    rcases hSignCases with hs | hs
    · rw [hs]; simp
    · rw [hs]; push_cast
      have hProd : (-1 : ℚ) ^ (p - k) * (-1 : ℚ) ^ k = -1 := by
        rw [← pow_add, show p - k + k = p by omega, hr, pow_add, pow_mul, neg_one_sq, one_pow,
          pow_one, one_mul]
      have hSqK : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
        rw [← pow_add, show k + k = 2 * k by omega, pow_mul, neg_one_sq, one_pow]
      calc (-1 : ℚ) ^ (p - k)
          = (-1 : ℚ) ^ (p - k) * ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) := by rw [hSqK, mul_one]
        _ = ((-1 : ℚ) ^ (p - k) * (-1 : ℚ) ^ k) * (-1 : ℚ) ^ k := by ring
        _ = -1 * (-1 : ℚ) ^ k := by rw [hProd]
  have hIntSub : Rat.IsModIntegral p (((p - k : ℕ) : ℚ)⁻¹) :=
    ((Rat.isModIntegral_one p).div_natCast (by omega)
      (coprime_of_pos_lt_prime hp (by omega) (by omega))).congr (one_div _)
  have hDenPow : Rat.QModEq p ((((p - k : ℕ) : ℚ) ^ c.natAbs)⁻¹)
      ((-1 : ℚ) ^ c.natAbs * (((k : ℚ) ^ c.natAbs)⁻¹)) :=
    ((qModEq_prime_inv_sub hp hk1 hkp).pow hIntSub c.natAbs).congr (inv_pow _ _)
      (by rw [show -((k : ℚ)⁻¹) = (-1 : ℚ) * (k : ℚ)⁻¹ by ring, mul_pow, inv_pow])
  have hNumInt : Rat.IsModIntegral p ((c.sign : ℚ) * (c.sign : ℚ) ^ k) :=
    (Rat.isModIntegral_intCast p c.sign).mul ((Rat.isModIntegral_intCast p c.sign).pow k)
  exact (hDenPow.mul_left hNumInt).congr (by rw [hSignPow, div_eq_mul_inv])
    (by rw [div_eq_mul_inv]; ring)

private lemma altHarmonicSum_pair_reflect_modEq {p : ℕ} {a b : ℤ} (hp : p.Prime) (hp2 : 2 < p)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    Rat.QModEq p (altHarmonicSum [a, b] (p - 1))
      ((a.sign : ℚ) * (b.sign : ℚ) * (-1 : ℚ) ^ (a.natAbs + b.natAbs) *
        altHarmonicSum [b, a] (p - 1)) := by
  let t : ℤ → ℕ → ℚ := fun c k ↦ ((c.sign : ℚ) ^ k) / ((k : ℚ) ^ c.natAbs)
  have hPairExpand : ∀ c d : ℤ, altHarmonicSum [c, d] (p - 1) =
      ∑ k₂ ∈ Finset.Icc 1 (p - 1), (∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), t c k₁) * t d k₂ := fun c d ↦ by
    rw [altHarmonicSum_pair]; exact Finset.sum_congr rfl fun k₂ _ ↦ by rw [altHarmonicSum_singleton]
  rw [hPairExpand a b, sum_Icc_pair_reflect p (t a) (t b), hPairExpand b a, Finset.mul_sum]
  refine Rat.QModEq.sum _ fun k₂ hk₂ ↦ ?_
  obtain ⟨hk₂1, hk₂p⟩ := Finset.mem_Icc.mp hk₂
  have htInt : ∀ c : ℤ, ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → Rat.IsModIntegral p (t c k) :=
    fun c k hk1 hkp1 ↦ (((Rat.isModIntegral_intCast p c.sign).pow k).div_natCast
      (pow_ne_zero _ (by omega))
      ((coprime_of_pos_lt_prime hp hk1 (by have := hp.pos; omega)).pow_left c.natAbs)).congr
      (by dsimp only [t]; push_cast; rfl)
  have hInnerMod : Rat.QModEq p (∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), t b (p - k₁))
      ((b.sign : ℚ) * (-1 : ℚ) ^ b.natAbs * ∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), t b k₁) := by
    rw [Finset.mul_sum]
    exact Rat.QModEq.sum _ fun k₁ hk₁ ↦ altHarmonic_term_reflect_modEq hp hp2 hb
      (Finset.mem_Icc.mp hk₁).1 (by have := (Finset.mem_Icc.mp hk₁).2; omega)
  have hOuterMod := altHarmonic_term_reflect_modEq hp hp2 ha hk₂1 hk₂p
  have hIntInnerL : Rat.IsModIntegral p (∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), t b (p - k₁)) :=
    Rat.isModIntegral_sum _ _ fun k₁ hk₁ ↦ by
      have := Finset.mem_Icc.mp hk₁; exact htInt b (p - k₁) (by omega) (by omega)
  have hIntOuterR : Rat.IsModIntegral p ((a.sign : ℚ) * (-1 : ℚ) ^ a.natAbs * t a k₂) :=
    ((Rat.isModIntegral_intCast p a.sign).mul ((Rat.isModIntegral_one p).neg.pow a.natAbs)).mul
      (htInt a k₂ hk₂1 hk₂p)
  exact (Rat.QModEq.mul hIntInnerL hIntOuterR hInnerMod hOuterMod).congr rfl (by rw [pow_add]; ring)

private lemma altHarmonicSum_one_neg_two_reflect_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [1, -2] (p - 1)) (altHarmonicSum [-2, 1] (p - 1)) :=
  (altHarmonicSum_pair_reflect_modEq hp (by omega) (a := 1) (b := -2) (by decide) (by decide)).congr
    rfl (by rw [show (1 : ℤ).sign = 1 from rfl, show (-2 : ℤ).sign = -1 from rfl]; norm_num)

private lemma altHarmonicSum_two_neg_one_reflect_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [2, -1] (p - 1)) (altHarmonicSum [-1, 2] (p - 1)) :=
  (altHarmonicSum_pair_reflect_modEq hp (by omega) (a := 2) (b := -1) (by decide) (by decide)).congr
    rfl (by rw [show (2 : ℤ).sign = 1 from rfl, show (-1 : ℤ).sign = -1 from rfl]; norm_num)

/-- Alternating multiple harmonic congruence modulo $p$ at index $(1, -2)$: for any prime $p > 3$,
$$H(1, -2; p - 1) \equiv \frac{1}{4} B_{p - 3} \pmod p.$$ -/
theorem altHarmonicSum_one_neg_two_pred_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [1, -2] (p - 1)) ((1 / 4 : ℚ) * bernoulli (p - 3)) := by
  have hp5 := five_le_of_three_lt_prime hp hp3
  let : Fact p.Prime := ⟨hp⟩
  have hStuffle := altHarmonicSum_singleton_mul_singleton (a := 1) (b := -2)
    (by decide) (by decide) (p - 1)
  rw [show (1 : ℤ).sign = 1 from rfl, show (-2 : ℤ).sign = -1 from rfl] at hStuffle
  norm_num at hStuffle
  have hH1_0 : Rat.QModEq p (harmonic (p - 1)) 0 :=
    (NumberTheory.wolstenholme_harmonic_pred_prime_modEq_zero hp5).of_dvd
      (dvd_pow_self p two_ne_zero)
  have hLHS0 : Rat.QModEq p (harmonic (p - 1) * altHarmonicSum [-2] (p - 1)) 0 :=
    (hH1_0.mul_right (isModIntegral_altHarmonicSum_of_lt hp (by omega) [-2])).congr rfl (zero_mul _)
  have hRHS := ((Rat.QModEq.refl p (altHarmonicSum [1, -2] (p - 1))).add
    (altHarmonicSum_one_neg_two_reflect_modEq hp hp3).symm).add
    (altHarmonicSum_neg_three_pred_prime_modEq hp hp3)
  have hZero := (hRHS.congr hStuffle.symm rfl).symm.trans hLHS0
  have hTwo : Rat.QModEq (p ^ 1) ((2 : ℕ) * altHarmonicSum [1, -2] (p - 1))
      ((2 : ℕ) * ((1 / 4 : ℚ) * bernoulli (p - 3))) := by
    rw [pow_one]
    exact (hZero.add (Rat.QModEq.refl p ((1 / 2 : ℚ) * bernoulli (p - 3)))).congr
      (by push_cast; ring) (by push_cast; ring)
  simpa using qModEq_cancel_two_three hp hp3 2 1 0 (by norm_num) hTwo

/-- Alternating multiple harmonic congruence modulo $p$ at index $(-2, 1)$: for any prime $p > 3$,
$$H(-2, 1; p - 1) \equiv \frac{1}{4} B_{p - 3} \pmod p.$$ -/
theorem altHarmonicSum_neg_two_one_pred_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [-2, 1] (p - 1)) ((1 / 4 : ℚ) * bernoulli (p - 3)) :=
  (altHarmonicSum_one_neg_two_reflect_modEq hp hp3).symm.trans
    (altHarmonicSum_one_neg_two_pred_prime hp hp3)

/-- Alternating multiple harmonic congruence modulo $p$ at index $(-1, 2)$: for any prime $p > 3$,
$$H(-1, 2; p - 1) \equiv \frac{1}{4} B_{p - 3} \pmod p.$$ -/
theorem altHarmonicSum_neg_one_two_pred_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [-1, 2] (p - 1)) ((1 / 4 : ℚ) * bernoulli (p - 3)) := by
  have hp5 := five_le_of_three_lt_prime hp hp3
  let : Fact p.Prime := ⟨hp⟩
  have hStuffle := altHarmonicSum_singleton_mul_singleton (a := -1) (b := 2)
    (by decide) (by decide) (p - 1)
  rw [show (-1 : ℤ).sign = -1 from rfl, show (2 : ℤ).sign = 1 from rfl] at hStuffle
  norm_num [altHarmonicSum_two_eq_quadraticHarmonic] at hStuffle
  have hLHS0 : Rat.QModEq p
      (altHarmonicSum [-1] (p - 1) * NumberTheory.quadraticHarmonic (p - 1)) 0 :=
    ((NumberTheory.quadraticHarmonic_pred_prime_modEq_zero hp5).mul_left
      (isModIntegral_altHarmonicSum_of_lt hp (by omega) [-1])).congr rfl (mul_zero _)
  have hRHS := ((Rat.QModEq.refl p (altHarmonicSum [-1, 2] (p - 1))).add
    (altHarmonicSum_two_neg_one_reflect_modEq hp hp3)).add
    (altHarmonicSum_neg_three_pred_prime_modEq hp hp3)
  have hZero := (hRHS.congr hStuffle.symm rfl).symm.trans hLHS0
  have hTwo : Rat.QModEq (p ^ 1) ((2 : ℕ) * altHarmonicSum [-1, 2] (p - 1))
      ((2 : ℕ) * ((1 / 4 : ℚ) * bernoulli (p - 3))) := by
    rw [pow_one]
    exact (hZero.add (Rat.QModEq.refl p ((1 / 2 : ℚ) * bernoulli (p - 3)))).congr
      (by push_cast; ring) (by push_cast; ring)
  simpa using qModEq_cancel_two_three hp hp3 2 1 0 (by norm_num) hTwo

/-- Alternating multiple harmonic congruence modulo $p$ at index $(2, -1)$: for any prime $p > 3$,
$$H(2, -1; p - 1) \equiv \frac{1}{4} B_{p - 3} \pmod p.$$ -/
theorem altHarmonicSum_two_neg_one_pred_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [2, -1] (p - 1)) ((1 / 4 : ℚ) * bernoulli (p - 3)) :=
  (altHarmonicSum_two_neg_one_reflect_modEq hp hp3).trans
    (altHarmonicSum_neg_one_two_pred_prime hp hp3)

/-! ### Vandermonde Binomial System Modulo $p^4$ ($2^p$, $2^{2p}$, $2^{3p}$) -/

private lemma choose_mul_prime_eq_prod {p m k : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    (((m * p).choose k : ℕ) : ℚ) =
      (p : ℚ) * (-(m : ℚ) * (((-1 : ℚ) ^ k) / (k : ℚ))) *
        ∏ j ∈ Finset.Icc 1 (k - 1), (1 + (-(m : ℚ)) * (p : ℚ) / (j : ℚ)) := by
  have hkMp : k - 1 < m * p := by have := Nat.le_mul_of_pos_left p hm; omega
  have hNat : (m * p) * (m * p - 1).choose (k - 1) = (m * p).choose k * k := by
    have h := Nat.add_one_mul_choose_eq (m * p - 1) (k - 1)
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hk1] at h
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hStep : (((m * p).choose k : ℕ) : ℚ) =
      ((m * p : ℕ) : ℚ) / (k : ℚ) * (((m * p - 1).choose (k - 1) : ℕ) : ℚ) := by
    apply mul_right_cancel₀ hkQ
    have hQ : (((m * p).choose k : ℕ) : ℚ) * (k : ℚ) =
        ((m * p : ℕ) : ℚ) * (((m * p - 1).choose (k - 1) : ℕ) : ℚ) := by exact_mod_cast hNat.symm
    rw [hQ]; field_simp [hkQ]
  have hSign : (-1 : ℚ) ^ (k - 1) = -((-1 : ℚ) ^ k) := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  rw [hStep, NumberTheory.choose_sub_one_eq_neg_one_pow_mul_prod hkMp, hSign,
    prod_Icc_one_eq_prod_range]
  have hProd : (∏ i ∈ Finset.range (k - 1), (1 - ((m * p : ℕ) : ℚ) * ((i + 1 : ℕ) : ℚ)⁻¹)) =
      ∏ i ∈ Finset.range (k - 1), (1 + (-(m : ℚ)) * (p : ℚ) / ((i + 1 : ℕ) : ℚ)) :=
    Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
  rw [hProd, Nat.cast_mul]; ring

private lemma sum_choose_mul_prime_modEq_pow_four {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    Rat.QModEq (p ^ 4)
      (∑ k ∈ Finset.Icc 1 (p - 1), (((m * p).choose k : ℕ) : ℚ))
      (-(m : ℚ) * (p : ℚ) * altHarmonicSum [-1] (p - 1) +
        (m : ℚ) ^ 2 * (p : ℚ) ^ 2 * altHarmonicSum [1, -1] (p - 1) -
        (m : ℚ) ^ 3 * (p : ℚ) ^ 3 * altHarmonicSum [1, 1, -1] (p - 1)) := by
  have hTermMod : ∀ k ∈ Finset.Icc 1 (p - 1),
      Rat.QModEq (p ^ 4) (((m * p).choose k : ℕ) : ℚ)
        (-(m : ℚ) * (p : ℚ) * (((-1 : ℚ) ^ k) / (k : ℚ)) +
          (m : ℚ) ^ 2 * (p : ℚ) ^ 2 * (altHarmonicSum [1] (k - 1) * (((-1 : ℚ) ^ k) / (k : ℚ))) -
          (m : ℚ) ^ 3 * (p : ℚ) ^ 3 *
            (altHarmonicSum [1, 1] (k - 1) * (((-1 : ℚ) ^ k) / (k : ℚ)))) := by
    intro k hk
    obtain ⟨hk1, hkp1⟩ := Finset.mem_Icc.mp hk
    rw [choose_mul_prime_eq_prod hm hk1 hkp1, mul_assoc]
    have hProd := qModEq_prod_one_add_mul_prime_pow_three (m := k - 1) hp
      (by have := hp.pos; omega) (-(m : ℚ)) (Rat.isModIntegral_natCast p m).neg
    have hCopK : k.Coprime (p ^ 3) :=
      (coprime_of_pos_lt_prime hp hk1 (by have := hp.pos; omega)).pow_right 3
    have hCoefInt : Rat.IsModIntegral (p ^ 3) (-(m : ℚ) * (((-1 : ℚ) ^ k) / (k : ℚ))) :=
      (Rat.isModIntegral_natCast (p ^ 3) m).neg.mul
        (((Rat.isModIntegral_one (p ^ 3)).neg.pow k).div_natCast (by omega) hCopK)
    exact ((hProd.mul_left hCoefInt).mul_prime_pow_modulus (k := 1) (m := 3) (by omega)).congr
      (by ring) (by ring)
  refine (Rat.QModEq.sum _ hTermMod).congr rfl ?_
  have hS1 := altHarmonicSum_neg_singleton_eq_sum (m := 1) (le_refl 1) (p - 1)
  have hS2 := altHarmonicSum_pos_neg_pair_eq_sum (a := 1) (m := 1) (le_refl 1) (p - 1)
  have hS3 : altHarmonicSum [1, 1, -1] (p - 1) =
      ∑ k ∈ Finset.Icc 1 (p - 1),
        altHarmonicSum [1, 1] (k - 1) * (((-1 : ℚ) ^ k) / (k : ℚ)) := by
    simpa using altHarmonicSum_triple 1 1 (-1) (p - 1)
  simp only [Nat.cast_one, pow_one] at hS1 hS2
  rw [hS1, hS2, hS3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]

private lemma vandermonde_eq_one {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 3) (2 * NumberTheory.fermatQuotientRat p 2)
      (-altHarmonicSum [-1] (p - 1) + (p : ℚ) * altHarmonicSum [1, -1] (p - 1) -
        (p : ℚ) ^ 2 * altHarmonicSum [1, 1, -1] (p - 1)) := by
  set q := NumberTheory.fermatQuotientRat p 2
  set S₁ := altHarmonicSum [-1] (p - 1)
  set S₂ := altHarmonicSum [1, -1] (p - 1)
  set S₃ := altHarmonicSum [1, 1, -1] (p - 1)
  have h2pSplit : (2 : ℚ) ^ p = 2 + ∑ k ∈ Finset.Icc 1 (p - 1), ((p.choose k : ℕ) : ℚ) := by
    rcases hpPos : p with _ | m
    · exact absurd hpPos hp.ne_zero
    · have hBin := congrArg (Nat.cast : ℕ → ℚ) (Nat.sum_range_choose (m + 1)).symm
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum, Finset.sum_range_succ, Nat.choose_self,
        Nat.cast_one, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one] at hBin
      rw [Nat.add_sub_cancel, hBin, sum_Icc_one_eq_sum_range_rat]; ring
  have hSum1 := sum_choose_mul_prime_modEq_pow_four (p := p) (m := 1) hp (le_refl 1)
  simp only [one_mul, Nat.cast_one, one_pow] at hSum1
  have hMod4 : Rat.QModEq (p ^ (1 + 3)) ((p : ℚ) ^ 1 * (2 * q))
      ((p : ℚ) ^ 1 * (-S₁ + (p : ℚ) * S₂ - (p : ℚ) ^ 2 * S₃)) :=
    (((Rat.QModEq.refl (p ^ 4) 2).add hSum1).sub (Rat.QModEq.refl (p ^ 4) 2)).congr
      (by rw [← h2pSplit, two_pow_prime_eq_fermatQuotient hp]; ring) (by ring)
  have hLt : p - 1 < p := by have := hp.pos; omega
  have hIntL : Rat.IsModIntegral (p ^ 3) (2 * q) :=
    ((Rat.isModIntegral_natCast (p ^ 3) 2).congr (by norm_num)).mul
      ((isModIntegral_fermatQuotientRat_two hp (by omega)).pow_right 3)
  have hIntR : Rat.IsModIntegral (p ^ 3) (-S₁ + (p : ℚ) * S₂ - (p : ℚ) ^ 2 * S₃) :=
    ((isModIntegral_pow_altHarmonicSum_of_lt hp hLt 3 [-1]).neg.add
      ((Rat.isModIntegral_natCast (p ^ 3) p).mul
        (isModIntegral_pow_altHarmonicSum_of_lt hp hLt 3 [1, -1]))).sub
      (((Rat.isModIntegral_natCast (p ^ 3) p).pow 2).mul
        (isModIntegral_pow_altHarmonicSum_of_lt hp hLt 3 [1, 1, -1]))
  exact qModEq_cancel_prime_pow hp.ne_zero (by decide) hIntL hIntR hMod4

private lemma vandermonde_eq_two_reduced {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2)
      (altHarmonicSum [1, -1] (p - 1) - 3 * (p : ℚ) * altHarmonicSum [1, 1, -1] (p - 1))
      (NumberTheory.fermatQuotientRat p 2 ^ 2 + (1 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  set q := NumberTheory.fermatQuotientRat p 2
  set S₁ := altHarmonicSum [-1] (p - 1)
  set S₂ := altHarmonicSum [1, -1] (p - 1)
  set S₃ := altHarmonicSum [1, 1, -1] (p - 1)
  have hChooseCenter : (((2 * p).choose p : ℕ) : ℚ) =
      ((2 : ℤ) : ℚ) * (((2 * p - 1).choose (p - 1) : ℕ) : ℚ) := by
    simpa using choose_mul_prime_center hp.ne_zero (by decide : 1 ≤ 2)
  have hSplit2p : ((2 : ℚ) ^ (2 * p)) =
      2 + (((2 * p).choose p : ℕ) : ℚ) +
        ((2 : ℤ) : ℚ) * ∑ k ∈ Finset.Icc 1 (p - 1), (((2 * p).choose k : ℕ) : ℚ) := by
    rw [NumberTheory.two_pow_two_mul_eq_add_choose_sum hp.one_le, sum_Icc_one_eq_sum_range_rat]
    push_cast; rfl
  have hLHS2p : ((2 : ℚ) ^ (2 * p)) = 4 + 8 * (p : ℚ) * q + 4 * (p : ℚ) ^ 2 * q ^ 2 := by
    rw [pow_mul', two_pow_prime_eq_fermatQuotient hp]; dsimp only [q]; ring
  have hGl2 := (qModEq_mul_int 2 (glaisher_choose_modEq hp hp3)).congr hChooseCenter.symm rfl
  have hSum2 := qModEq_mul_int 2
    (sum_choose_mul_prime_modEq_pow_four (p := p) (m := 2) hp (by decide))
  have hEq2Raw : Rat.QModEq (p ^ 4)
      (4 + 8 * (p : ℚ) * q + 4 * (p : ℚ) ^ 2 * q ^ 2)
      (4 - (4 / 3 : ℚ) * (p : ℚ) ^ 3 * bernoulli (p - 3) - 4 * (p : ℚ) * S₁ +
        8 * (p : ℚ) ^ 2 * S₂ - 16 * (p : ℚ) ^ 3 * S₃) :=
    (((Rat.QModEq.refl (p ^ 4) 2).add hGl2).add hSum2).congr
      (hSplit2p.symm.trans hLHS2p) (by dsimp only [S₁, S₂, S₃]; push_cast; ring)
  have hE1Scaled : Rat.QModEq (p ^ 4)
      (8 * (p : ℚ) * q)
      (-4 * (p : ℚ) * S₁ + 4 * (p : ℚ) ^ 2 * S₂ - 4 * (p : ℚ) ^ 3 * S₃) :=
    (qModEq_mul_int 4 ((vandermonde_eq_one hp hp3).mul_prime_pow_modulus
      (k := 1) (m := 3) (by omega))).congr
      (by dsimp only [q]; push_cast; ring) (by dsimp only [S₁, S₂, S₃]; push_cast; ring)
  have hComb4 : Rat.QModEq (p ^ 4)
      ((4 : ℕ) * ((p : ℚ) ^ 2 * (S₂ - 3 * (p : ℚ) * S₃)))
      ((4 : ℕ) * ((p : ℚ) ^ 2 * (q ^ 2 + (1 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3)))) := by
    have hDiff := (hEq2Raw.symm.sub (Rat.QModEq.refl (p ^ 4) 4)).sub hE1Scaled.symm
    exact (hDiff.add (Rat.QModEq.refl (p ^ 4)
      ((4 / 3 : ℚ) * (p : ℚ) ^ 3 * bernoulli (p - 3)))).congr
      (by push_cast; ring) (by push_cast; ring)
  have hCancel4 : Rat.QModEq (p ^ (2 + 2))
      ((p : ℚ) ^ 2 * (S₂ - 3 * (p : ℚ) * S₃))
      ((p : ℚ) ^ 2 * (q ^ 2 + (1 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3))) :=
    qModEq_cancel_two_three hp hp3 4 2 0 (by norm_num) hComb4
  have hLt : p - 1 < p := by have := hp.pos; omega
  have hIntL : Rat.IsModIntegral (p ^ 2) (S₂ - 3 * (p : ℚ) * S₃) :=
    (isModIntegral_pow_altHarmonicSum_of_lt hp hLt 2 [1, -1]).sub
      ((((Rat.isModIntegral_natCast (p ^ 2) 3).congr (by norm_num)).mul
        (Rat.isModIntegral_natCast (p ^ 2) p)).mul
        (isModIntegral_pow_altHarmonicSum_of_lt hp hLt 2 [1, 1, -1]))
  have hqSq2 : Rat.IsModIntegral (p ^ 2) (q ^ 2) :=
    ((isModIntegral_fermatQuotientRat_two hp (by omega)).pow 2).pow_right 2
  have hpB2 : Rat.IsModIntegral (p ^ 2) ((p : ℚ) * bernoulli (p - 3)) :=
    (isModIntegral_prime_mul_bernoulli hp (p - 3)).pow_right 2
  have hIntR : Rat.IsModIntegral (p ^ 2) (q ^ 2 + (1 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3)) :=
    (hqSq2.add ((isModIntegral_div_two_three hp hp3 2 1 0 1 (q := 1 / 3)).mul hpB2)).congr
      (by ring)
  exact qModEq_cancel_prime_pow hp.ne_zero (by decide) hIntL hIntR hCancel4

private lemma two_pow_three_mul_eq_choose_sum {p : ℕ} (hp1 : 1 ≤ p) :
    ((2 : ℚ) ^ (3 * p)) =
      2 + 2 * (((3 * p).choose p : ℕ) : ℚ) +
        2 * (∑ k ∈ Finset.Icc 1 (p - 1), (((3 * p).choose k : ℕ) : ℚ)) +
        ∑ k ∈ Finset.Icc 1 (p - 1), (((3 * p).choose (p + k) : ℕ) : ℚ) := by
  rcases p with _ | m
  · omega
  · have hBin := congrArg (Nat.cast : ℕ → ℚ) (Nat.sum_range_choose (3 * (m + 1))).symm
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum,
      show 3 * (m + 1) + 1 = (m + 1) + (m + 1) + ((m + 1) + 1) by omega,
      Finset.sum_range_add, Finset.sum_range_add] at hBin
    rw [Nat.add_sub_cancel, hBin]
    have hPart1 : (∑ x ∈ Finset.range (m + 1), (((3 * (m + 1)).choose x : ℕ) : ℚ)) =
        1 + ∑ k ∈ Finset.Icc 1 m, (((3 * (m + 1)).choose k : ℕ) : ℚ) := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one,
        ← sum_Icc_one_eq_sum_range_rat m (fun k ↦ (((3 * (m + 1)).choose k : ℕ) : ℚ)), add_comm]
    have hPart2 : (∑ x ∈ Finset.range (m + 1), (((3 * (m + 1)).choose (m + 1 + x) : ℕ) : ℚ)) =
        (((3 * (m + 1)).choose (m + 1) : ℕ) : ℚ) +
          ∑ k ∈ Finset.Icc 1 m, (((3 * (m + 1)).choose (m + 1 + k) : ℕ) : ℚ) := by
      rw [Finset.sum_range_succ', add_zero,
        ← sum_Icc_one_eq_sum_range_rat m (fun k ↦ (((3 * (m + 1)).choose (m + 1 + k) : ℕ) : ℚ)),
        add_comm]
    have hPart3 : (∑ x ∈ Finset.range (m + 1 + 1),
          (((3 * (m + 1)).choose (m + 1 + (m + 1) + x) : ℕ) : ℚ)) =
        (((3 * (m + 1)).choose (m + 1) : ℕ) : ℚ) +
          (∑ k ∈ Finset.Icc 1 m, (((3 * (m + 1)).choose k : ℕ) : ℚ)) + 1 := by
      rw [Finset.sum_range_succ,
        show m + 1 + (m + 1) + (m + 1) = 3 * (m + 1) by omega, Nat.choose_self, Nat.cast_one]
      congr 1
      rw [Finset.sum_range_succ', add_zero]
      have hSymm0 : (3 * (m + 1)).choose (m + 1 + (m + 1)) = (3 * (m + 1)).choose (m + 1) := by
        rw [← Nat.choose_symm (by omega), show 3 * (m + 1) - (m + 1 + (m + 1)) = m + 1 by omega]
      rw [hSymm0, add_comm,
        sum_Icc_one_eq_sum_range_rat m (fun k ↦ (((3 * (m + 1)).choose k : ℕ) : ℚ)),
        ← Finset.sum_range_reflect]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiLt : i < m := Finset.mem_range.mp hi
      have hSym := Nat.choose_symm (n := 3 * (m + 1)) (k := i + 1) (by omega)
      rw [show 3 * (m + 1) - (i + 1) = m + 1 + (m + 1) + (m - 1 - i + 1) by omega] at hSym
      exact_mod_cast hSym
    rw [hPart1, hPart2, hPart3]; ring

private lemma choose_three_mul_add_mul_prod {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) :
    (((3 * p).choose (p + k) : ℕ) : ℚ) * (∏ i ∈ Finset.Icc 1 k, (1 + (p : ℚ) / (i : ℚ))) =
      (((3 * p).choose p : ℕ) : ℚ) * (-1 : ℚ) ^ (k - 1) * (2 * (p : ℚ) / (k : ℚ)) *
        (∏ i ∈ Finset.Icc 1 (k - 1), (1 - 2 * (p : ℚ) / (i : ℚ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk1
  induction m with
  | zero =>
    rw [Nat.sub_self, show Finset.Icc 1 1 = {1} from rfl, show Finset.Icc 1 0 = ∅ from rfl,
      Finset.prod_singleton, Finset.prod_empty]
    have hNat := Nat.choose_succ_right_eq (3 * p) p
    rw [show 3 * p - p = 2 * p by omega] at hNat
    have hQ : (((3 * p).choose (p + 1) : ℕ) : ℚ) * ((p + 1 : ℕ) : ℚ) =
        (((3 * p).choose p : ℕ) : ℚ) * ((2 * p : ℕ) : ℚ) := by exact_mod_cast hNat
    push_cast at hQ ⊢; linear_combination hQ
  | succ m ih =>
    have hInsK2 : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hInsK1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm2Q : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hm1Q : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hm2Q
    rw [hInsK2, Finset.prod_insert (by simp)]
    have hFactorL : (1 + (p : ℚ) / ((m + 2 : ℕ) : ℚ)) * ((m + 2 : ℕ) : ℚ) =
        ((p + m + 2 : ℕ) : ℚ) := by push_cast; field_simp [hm2Q]; ring
    have hNat := Nat.choose_succ_right_eq (3 * p) (p + (m + 1))
    rw [show 3 * p - (p + (m + 1)) = 2 * p - (m + 1) by omega] at hNat
    have hStepChoose : (((3 * p).choose (p + (m + 2)) : ℕ) : ℚ) * ((p + m + 2 : ℕ) : ℚ) =
        (((3 * p).choose (p + (m + 1)) : ℕ) : ℚ) * (2 * (p : ℚ) - ((m + 1 : ℕ) : ℚ)) := by
      have hQ : (((3 * p).choose (p + (m + 1) + 1) : ℕ) : ℚ) * ((p + (m + 1) + 1 : ℕ) : ℚ) =
          (((3 * p).choose (p + (m + 1)) : ℕ) : ℚ) * ((2 * p - (m + 1) : ℕ) : ℚ) := by
        exact_mod_cast hNat
      have hSub : ((2 * p - (m + 1) : ℕ) : ℚ) = 2 * (p : ℚ) - ((m + 1 : ℕ) : ℚ) := by
        have hEqQ : ((2 * p - (m + 1) : ℕ) : ℚ) + ((m + 1 : ℕ) : ℚ) = ((2 * p : ℕ) : ℚ) := by
          exact_mod_cast (show 2 * p - (m + 1) + (m + 1) = 2 * p by omega)
        rw [Nat.cast_mul, Nat.cast_ofNat] at hEqQ; linarith
      simpa [Nat.add_assoc, hSub] using hQ
    calc (((3 * p).choose (p + (m + 2)) : ℕ) : ℚ) *
            ((1 + (p : ℚ) / ((m + 2 : ℕ) : ℚ)) * ∏ x ∈ Finset.Icc 1 (m + 1),
              (1 + (p : ℚ) / (x : ℚ))) * ((m + 2 : ℕ) : ℚ)
        = ((((3 * p).choose (p + (m + 2)) : ℕ) : ℚ) *
            ((1 + (p : ℚ) / ((m + 2 : ℕ) : ℚ)) * ((m + 2 : ℕ) : ℚ))) *
            ∏ x ∈ Finset.Icc 1 (m + 1), (1 + (p : ℚ) / (x : ℚ)) := by ring
      _ = ((((3 * p).choose (p + (m + 1)) : ℕ) : ℚ) *
            ∏ x ∈ Finset.Icc 1 (m + 1), (1 + (p : ℚ) / (x : ℚ))) *
            (2 * (p : ℚ) - ((m + 1 : ℕ) : ℚ)) := by rw [hFactorL, hStepChoose]; ring
      _ = (((3 * p).choose p : ℕ) : ℚ) * (-1 : ℚ) ^ (m + 1 - 1) *
            (2 * (p : ℚ) / ((m + 1 : ℕ) : ℚ)) *
            (∏ i ∈ Finset.Icc 1 (m + 1 - 1), (1 - 2 * (p : ℚ) / (i : ℚ))) *
            (2 * (p : ℚ) - ((m + 1 : ℕ) : ℚ)) := by rw [ih (by omega)]
      _ = (((3 * p).choose p : ℕ) : ℚ) * (-1 : ℚ) ^ (m + 2 - 1) *
            (2 * (p : ℚ) / ((m + 2 : ℕ) : ℚ)) *
            (∏ i ∈ Finset.Icc 1 (m + 2 - 1), (1 - 2 * (p : ℚ) / (i : ℚ))) *
            ((m + 2 : ℕ) : ℚ) := by
          rw [show m + 1 - 1 = m from rfl, show m + 2 - 1 = m + 1 from rfl,
            hInsK1, Finset.prod_insert (by simp), pow_succ]
          field_simp [hm1Q, hm2Q]; ring

private lemma inv_prod_one_add_prime_div_modEq_pow_three {p k : ℕ} (hp : p.Prime)
    (hk : k ≤ p - 1) :
    Rat.IsModIntegral p ((∏ i ∈ Finset.Icc 1 k, (1 + (p : ℚ) / (i : ℚ)))⁻¹) ∧
      Rat.QModEq (p ^ 3) ((∏ i ∈ Finset.Icc 1 k, (1 + (p : ℚ) / (i : ℚ)))⁻¹)
        (1 - (p : ℚ) * altHarmonicSum [1] k +
          (p : ℚ) ^ 2 * (altHarmonicSum [1] k ^ 2 - altHarmonicSum [1, 1] k)) := by
  set D : ℚ := ∏ i ∈ Finset.Icc 1 k, (1 + (p : ℚ) / (i : ℚ))
  have hDNe : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ by have := (Finset.mem_Icc.mp hi).1; positivity
  have hInvInt : Rat.IsModIntegral p (D⁻¹) := by
    dsimp only [D]; rw [← Finset.prod_inv_distrib]
    refine Rat.isModIntegral_prod _ _ fun i hi ↦ ?_
    obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
    have hip : i < p := by have := hp.pos; omega
    have hCopPI : (p + i).Coprime p :=
      (hp.coprime_iff_not_dvd.mpr fun hd ↦
        Nat.not_dvd_of_pos_of_lt hi1 hip ((Nat.dvd_add_right (dvd_refl p)).mp hd)).symm
    have hEqInv : (1 + (p : ℚ) / (i : ℚ))⁻¹ = (i : ℚ) / ((p + i : ℕ) : ℚ) := by
      have hiQ : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpiQ : ((p + i : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast; field_simp [hiQ, hpiQ]; ring
    exact ((Rat.isModIntegral_natCast p i).div_natCast (by omega) hCopPI).congr hEqInv.symm
  refine ⟨hInvInt, ?_⟩
  have hkLt : k < p := by have := hp.pos; omega
  set H₁ := altHarmonicSum [1] k
  set H₁₁ := altHarmonicSum [1, 1] k
  set R := 1 - (p : ℚ) * H₁ + (p : ℚ) ^ 2 * (H₁ ^ 2 - H₁₁)
  have hH₁Int : Rat.IsModIntegral p H₁ := isModIntegral_altHarmonicSum_of_lt hp hkLt [1]
  have hH₁₁Int : Rat.IsModIntegral p H₁₁ := isModIntegral_altHarmonicSum_of_lt hp hkLt [1, 1]
  have hRInt : Rat.IsModIntegral (p ^ 3) R :=
    (((Rat.isModIntegral_one p).sub ((Rat.isModIntegral_natCast p p).mul hH₁Int)).add
      (((Rat.isModIntegral_natCast p p).pow 2).mul ((hH₁Int.pow 2).sub hH₁₁Int))).pow_right 3
  have hDMod : Rat.QModEq (p ^ 3) D (1 + (p : ℚ) * H₁ + (p : ℚ) ^ 2 * H₁₁) :=
    (qModEq_prod_one_add_mul_prime_pow_three hp hkLt 1 (Rat.isModIntegral_one p)).congr
      (Finset.prod_congr rfl fun i _ ↦ by ring) (by dsimp only [H₁, H₁₁]; ring)
  have hRemInt : Rat.IsModIntegral p
      (H₁ ^ 3 - 2 * H₁ * H₁₁ + (p : ℚ) * H₁₁ * (H₁ ^ 2 - H₁₁)) :=
    (((hH₁Int.pow 3).sub
      ((((Rat.isModIntegral_natCast p 2).congr (by norm_num)).mul hH₁Int).mul hH₁₁Int)).add
      (((Rat.isModIntegral_natCast p p).mul hH₁₁Int).mul ((hH₁Int.pow 2).sub hH₁₁Int)))
  have hDR : Rat.QModEq (p ^ 3) (D * R) 1 :=
    (hDMod.mul_right hRInt).trans
      ((Rat.qModEq_mul_prime_pow_zero hRemInt (le_refl 3)).add
        (Rat.QModEq.refl (p ^ 3) 1) |>.congr (by dsimp only [R]; ring) (zero_add 1))
  exact ((hDR.mul_left (hInvInt.pow_right 3)).congr
    (by rw [← mul_assoc, inv_mul_cancel₀ hDNe, one_mul]) (mul_one _)).symm

private lemma sum_choose_three_mul_add_modEq_pow_four {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 4)
      (∑ k ∈ Finset.Icc 1 (p - 1), (((3 * p).choose (p + k) : ℕ) : ℚ))
      (-6 * (p : ℚ) *
        (altHarmonicSum [-1] (p - 1) -
          (p : ℚ) * (3 * altHarmonicSum [1, -1] (p - 1) + altHarmonicSum [-2] (p - 1)) +
          (p : ℚ) ^ 2 * (9 * altHarmonicSum [1, 1, -1] (p - 1) +
            3 * altHarmonicSum [2, -1] (p - 1) +
            3 * altHarmonicSum [1, -2] (p - 1) +
            altHarmonicSum [-3] (p - 1)))) := by
  have hCenter3 : Rat.QModEq (p ^ 3) (((3 * p).choose p : ℕ) : ℚ) 3 :=
    qModEq_drop_prime_pow (by decide : 3 ≤ 4) 3 (-6 * bernoulli (p - 3))
      ((choose_three_mul_prime_modEq_pow_four hp hp3).congr rfl (by ring))
      (((Rat.isModIntegral_intCast p (-6)).congr (by norm_num)).mul
        (isModIntegral_bernoulli_of_lt hp (by omega)))
  have hTermMod : ∀ k ∈ Finset.Icc 1 (p - 1),
      Rat.QModEq (p ^ 4) (((3 * p).choose (p + k) : ℕ) : ℚ)
        (-6 * (p : ℚ) * (((-1 : ℚ) ^ k) / (k : ℚ) -
          (p : ℚ) * (3 * (altHarmonicSum [1] (k - 1) * (((-1 : ℚ) ^ k) / (k : ℚ))) +
            (((-1 : ℚ) ^ k) / ((k : ℚ) ^ 2))) +
          (p : ℚ) ^ 2 * (9 * (altHarmonicSum [1, 1] (k - 1) * (((-1 : ℚ) ^ k) / (k : ℚ))) +
            3 * (altHarmonicSum [2] (k - 1) * (((-1 : ℚ) ^ k) / (k : ℚ))) +
            3 * (altHarmonicSum [1] (k - 1) * (((-1 : ℚ) ^ k) / ((k : ℚ) ^ 2))) +
            (((-1 : ℚ) ^ k) / ((k : ℚ) ^ 3))))) := by
    intro k hk
    obtain ⟨hk1, hkp1⟩ := Finset.mem_Icc.mp hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    set D : ℚ := ∏ i ∈ Finset.Icc 1 (j + 1), (1 + (p : ℚ) / (i : ℚ))
    set N : ℚ := ∏ i ∈ Finset.Icc 1 j, (1 + (-2 : ℚ) * (p : ℚ) / (i : ℚ))
    have hDNe : D ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ by have := (Finset.mem_Icc.mp hi).1; positivity
    have hExact : (((3 * p).choose (p + (j + 1)) : ℕ) : ℚ) =
        (p : ℚ) * (-2 * (((3 * p).choose p : ℕ) : ℚ) *
          (((-1 : ℚ) ^ (j + 1)) / ((j + 1 : ℕ) : ℚ)) * N * D⁻¹) := by
      apply mul_right_cancel₀ hDNe
      have hId := choose_three_mul_add_mul_prod (p := p) (k := j + 1) (Nat.succ_pos j) (by omega)
      simp only [Nat.add_sub_cancel] at hId
      have hSign : (-1 : ℚ) ^ j = -((-1 : ℚ) ^ (j + 1)) := by rw [pow_succ]; ring
      have hNEq : (∏ i ∈ Finset.Icc 1 j, (1 - 2 * (p : ℚ) / (i : ℚ))) = N :=
        Finset.prod_congr rfl fun i _ ↦ by ring
      rw [hSign, hNEq] at hId
      calc (((3 * p).choose (p + (j + 1)) : ℕ) : ℚ) * D
          = (((3 * p).choose p : ℕ) : ℚ) * -((-1 : ℚ) ^ (j + 1)) *
              (2 * (p : ℚ) / ((j + 1 : ℕ) : ℚ)) * N := hId
        _ = (p : ℚ) * (-2 * (((3 * p).choose p : ℕ) : ℚ) *
              (((-1 : ℚ) ^ (j + 1)) / ((j + 1 : ℕ) : ℚ)) * N * (D⁻¹ * D)) := by
            rw [inv_mul_cancel₀ hDNe]; ring
        _ = (p : ℚ) * (-2 * (((3 * p).choose p : ℕ) : ℚ) *
              (((-1 : ℚ) ^ (j + 1)) / ((j + 1 : ℕ) : ℚ)) * N * D⁻¹) * D := by ring
    obtain ⟨hDInvIntP, hDInvMod⟩ := inv_prod_one_add_prime_div_modEq_pow_three hp hkp1
    have hjLt : j < p := by have := hp.pos; omega
    have hNMod : Rat.QModEq (p ^ 3) N
        (1 - 2 * (p : ℚ) * altHarmonicSum [1] j + 4 * (p : ℚ) ^ 2 * altHarmonicSum [1, 1] j) :=
      (qModEq_prod_one_add_mul_prime_pow_three (m := j) hp hjLt (-2)
        ((Rat.isModIntegral_intCast p (-2)).congr (by norm_num))).congr rfl (by ring)
    have hNInt : Rat.IsModIntegral (p ^ 3) N :=
      Rat.isModIntegral_prod _ _ fun i hi ↦ by
        obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
        exact (Rat.isModIntegral_one (p ^ 3)).add
          ((((Rat.isModIntegral_intCast (p ^ 3) (-2)).congr (by norm_num)).mul
            (Rat.isModIntegral_natCast (p ^ 3) p)).div_natCast (by omega)
            ((coprime_of_pos_lt_prime hp hi1 (by omega)).pow_right 3))
    set h₁ := altHarmonicSum [1] j
    set h₂ := altHarmonicSum [2] j
    set h₁₁ := altHarmonicSum [1, 1] j
    set u : ℚ := (((j + 1 : ℕ) : ℚ))⁻¹
    have hH1Step : altHarmonicSum [1] (j + 1) = h₁ + u := by
      simp only [altHarmonicSum_one_eq_harmonic, harmonic_succ, h₁, u]
    have hH11Step : altHarmonicSum [1, 1] (j + 1) = h₁₁ + h₁ * u := by
      simpa [h₁, h₁₁, u, one_div] using altHarmonicSum_succ_append_singleton [1] 1 j
    have hSqId : h₁ ^ 2 = 2 * h₁₁ + h₂ := by
      have h2 := two_mul_altHarmonicSum_one_one j
      rw [← altHarmonicSum_one_eq_harmonic] at h2
      linarith
    have hDInvExpand : 1 - (p : ℚ) * altHarmonicSum [1] (j + 1) +
        (p : ℚ) ^ 2 * (altHarmonicSum [1] (j + 1) ^ 2 - altHarmonicSum [1, 1] (j + 1)) =
        1 - (p : ℚ) * (h₁ + u) + (p : ℚ) ^ 2 * (h₁₁ + h₂ + h₁ * u + u ^ 2) := by
      rw [hH1Step, hH11Step]; linear_combination (p : ℚ) ^ 2 * hSqId
    rw [hDInvExpand] at hDInvMod
    have hNDMod0 := Rat.QModEq.mul hNInt (hDInvMod.isModIntegral_right (hDInvIntP.pow_right 3))
      hNMod hDInvMod
    have hh₁P : Rat.IsModIntegral p h₁ := isModIntegral_altHarmonicSum_of_lt hp hjLt [1]
    have hh₂P : Rat.IsModIntegral p h₂ := isModIntegral_altHarmonicSum_of_lt hp hjLt [2]
    have hh₁₁P : Rat.IsModIntegral p h₁₁ := isModIntegral_altHarmonicSum_of_lt hp hjLt [1, 1]
    have huP : Rat.IsModIntegral p u :=
      ((Rat.isModIntegral_one p).div_natCast (by omega)
        (coprime_of_pos_lt_prime hp (Nat.succ_pos j) (by omega))).congr (one_div _)
    set tailP : ℚ :=
      -2 * h₁ * (h₁₁ + h₂ + h₁ * u + u ^ 2) - 4 * h₁₁ * (h₁ + u) +
        4 * (p : ℚ) * h₁₁ * (h₁₁ + h₂ + h₁ * u + u ^ 2)
    have hTailInt : Rat.IsModIntegral p tailP := by
      have hQuad : Rat.IsModIntegral p (h₁₁ + h₂ + h₁ * u + u ^ 2) :=
        ((hh₁₁P.add hh₂P).add (hh₁P.mul huP)).add (huP.pow 2)
      exact ((((((Rat.isModIntegral_intCast p (-2)).congr (by norm_num)).mul hh₁P).mul hQuad).sub
        ((((Rat.isModIntegral_natCast p 4).congr (by norm_num)).mul hh₁₁P).mul
          (hh₁P.add huP)))).add
        (((((Rat.isModIntegral_natCast p 4).congr (by norm_num)).mul
          (Rat.isModIntegral_natCast p p)).mul hh₁₁P).mul hQuad)
    have hNDPolyId : (1 - 2 * (p : ℚ) * h₁ + 4 * (p : ℚ) ^ 2 * h₁₁) *
        (1 - (p : ℚ) * (h₁ + u) + (p : ℚ) ^ 2 * (h₁₁ + h₂ + h₁ * u + u ^ 2)) =
        (1 - (p : ℚ) * (3 * h₁ + u) +
          (p : ℚ) ^ 2 * (9 * h₁₁ + 3 * h₂ + 3 * h₁ * u + u ^ 2)) +
          (p : ℚ) ^ 3 * tailP := by
      dsimp only [tailP]; linear_combination 2 * (p : ℚ) ^ 2 * hSqId
    have hNDMod : Rat.QModEq (p ^ 3) (N * D⁻¹)
        (1 - (p : ℚ) * (3 * h₁ + u) +
          (p : ℚ) ^ 2 * (9 * h₁₁ + 3 * h₂ + 3 * h₁ * u + u ^ 2)) :=
      (hNDMod0.congr rfl hNDPolyId).trans
        (((Rat.QModEq.refl (p ^ 3)
          (1 - (p : ℚ) * (3 * h₁ + u) +
            (p : ℚ) ^ 2 * (9 * h₁₁ + 3 * h₂ + 3 * h₁ * u + u ^ 2))).add
          (Rat.qModEq_mul_prime_pow_zero hTailInt (le_refl 3))).congr rfl (add_zero _))
    have hAltUInt : Rat.IsModIntegral (p ^ 3) (((-1 : ℚ) ^ (j + 1)) / ((j + 1 : ℕ) : ℚ)) :=
      (((Rat.isModIntegral_one p).neg.pow (j + 1)).mul huP).congr (div_eq_mul_inv _ _).symm
        |>.pow_right 3
    have hPrefMod : Rat.QModEq (p ^ 3)
        (-2 * (((3 * p).choose p : ℕ) : ℚ) * (((-1 : ℚ) ^ (j + 1)) / ((j + 1 : ℕ) : ℚ)))
        (-6 * (((-1 : ℚ) ^ (j + 1)) / ((j + 1 : ℕ) : ℚ))) :=
      ((qModEq_mul_int (-2) hCenter3).mul_right hAltUInt).congr (by push_cast; ring)
        (by push_cast; ring)
    have hPrefInt := hPrefMod.isModIntegral_left
      (((Rat.isModIntegral_intCast (p ^ 3) (-6)).congr (by norm_num)).mul hAltUInt)
    have hFull3 := Rat.QModEq.mul hPrefInt
      (hNDMod.isModIntegral_right (hNInt.mul (hDInvIntP.pow_right 3))) hPrefMod hNDMod
    exact (hFull3.mul_prime_pow_modulus (k := 1) (m := 3) (by omega)).congr
      (by rw [hExact]; ring)
      (by simp only [Nat.add_sub_cancel]; dsimp only [h₁, h₂, h₁₁, u]
          simp only [div_eq_mul_inv, inv_pow]; ring)
  refine (Rat.QModEq.sum _ hTermMod).congr rfl ?_
  have hS1 := altHarmonicSum_neg_singleton_eq_sum (m := 1) (le_refl 1) (p - 1)
  have hS2 := altHarmonicSum_pos_neg_pair_eq_sum (a := 1) (m := 1) (le_refl 1) (p - 1)
  have hSm2 := altHarmonicSum_neg_singleton_eq_sum (m := 2) (by decide) (p - 1)
  have hS3 : altHarmonicSum [1, 1, -1] (p - 1) =
      ∑ k ∈ Finset.Icc 1 (p - 1),
        altHarmonicSum [1, 1] (k - 1) * (((-1 : ℚ) ^ k) / (k : ℚ)) := by
    simpa using altHarmonicSum_triple 1 1 (-1) (p - 1)
  have hS2m1 := altHarmonicSum_pos_neg_pair_eq_sum (a := 2) (m := 1) (le_refl 1) (p - 1)
  have hS1m2 := altHarmonicSum_pos_neg_pair_eq_sum (a := 1) (m := 2) (by decide) (p - 1)
  have hSm3 := altHarmonicSum_neg_singleton_eq_sum (m := 3) (by decide) (p - 1)
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_one] at hS1 hS2 hSm2 hS2m1 hS1m2 hSm3
  rw [hS1, hS2, hSm2, hS3, hS2m1, hS1m2, hSm3]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- **Tauraso's depth-$3$ alternating multiple harmonic congruence modulo $p$**: for any prime
$p > 3$,
$$H(1, 1, -1; p - 1) \equiv -\frac{1}{3} q_p(2)^3 - \frac{7}{24} B_{p - 3} \pmod p.$$ -/
theorem altHarmonicSum_one_one_neg_one_pred_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [1, 1, -1] (p - 1))
      (-(1 / 3 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 -
        (7 / 24 : ℚ) * bernoulli (p - 3)) := by
  set q := NumberTheory.fermatQuotientRat p 2
  set B := bernoulli (p - 3)
  set S₁ := altHarmonicSum [-1] (p - 1)
  set S₂ := altHarmonicSum [1, -1] (p - 1)
  set S₃ := altHarmonicSum [1, 1, -1] (p - 1)
  have hLHS3p : ((2 : ℚ) ^ (3 * p)) =
      8 + 24 * (p : ℚ) * q + 24 * (p : ℚ) ^ 2 * q ^ 2 + 8 * (p : ℚ) ^ 3 * q ^ 3 := by
    rw [pow_mul', two_pow_prime_eq_fermatQuotient hp]; dsimp only [q]; ring
  have hChoose3 := qModEq_mul_int 2 (choose_three_mul_prime_modEq_pow_four hp hp3)
  have hLower3 := qModEq_mul_int 2
    (sum_choose_mul_prime_modEq_pow_four (p := p) (m := 3) hp (by decide))
  have hNeg2Scaled := qModEq_mul_int 6
    ((altHarmonicSum_neg_two_pred_prime_modEq hp hp3).mul_prime_pow_modulus
      (k := 2) (m := 2) (by omega))
  have hWt3Mod1 : Rat.QModEq (p ^ 1)
      (3 * altHarmonicSum [2, -1] (p - 1) + 3 * altHarmonicSum [1, -2] (p - 1) +
        altHarmonicSum [-3] (p - 1)) B := by
    rw [pow_one]
    exact (((qModEq_mul_int 3 (altHarmonicSum_two_neg_one_pred_prime hp hp3)).add
      (qModEq_mul_int 3 (altHarmonicSum_one_neg_two_pred_prime hp hp3))).add
      (altHarmonicSum_neg_three_pred_prime_modEq hp hp3)).congr
      (by push_cast; rfl) (by dsimp only [B]; push_cast; ring)
  have hWt3Scaled := qModEq_mul_int (-6)
    (hWt3Mod1.mul_prime_pow_modulus (k := 3) (m := 1) (le_refl 1))
  have hMidClean : Rat.QModEq (p ^ 4)
      (∑ k ∈ Finset.Icc 1 (p - 1), (((3 * p).choose (p + k) : ℕ) : ℚ))
      (-6 * (p : ℚ) * S₁ + 18 * (p : ℚ) ^ 2 * S₂ - 54 * (p : ℚ) ^ 3 * S₃ -
        3 * (p : ℚ) ^ 3 * B) :=
    (sum_choose_three_mul_add_modEq_pow_four hp hp3).trans
      ((((Rat.QModEq.refl (p ^ 4)
        (-6 * (p : ℚ) * S₁ + 18 * (p : ℚ) ^ 2 * S₂ - 54 * (p : ℚ) ^ 3 * S₃)).add
        hNeg2Scaled).add hWt3Scaled).congr
        (by dsimp only [S₁, S₂, S₃]; push_cast; ring) (by dsimp only [B]; push_cast; ring))
  have hEq3 : Rat.QModEq (p ^ 4)
      (8 + 24 * (p : ℚ) * q + 24 * (p : ℚ) ^ 2 * q ^ 2 + 8 * (p : ℚ) ^ 3 * q ^ 3)
      (8 - 15 * (p : ℚ) ^ 3 * B - 12 * (p : ℚ) * S₁ + 36 * (p : ℚ) ^ 2 * S₂ -
        108 * (p : ℚ) ^ 3 * S₃) :=
    ((((Rat.QModEq.refl (p ^ 4) 2).add hChoose3).add hLower3).add hMidClean).congr
      ((two_pow_three_mul_eq_choose_sum hp.one_le).symm.trans hLHS3p)
      (by dsimp only [S₁, S₂, S₃, B]; push_cast; ring)
  have hE1_12 : Rat.QModEq (p ^ 4)
      (24 * (p : ℚ) * q)
      (-12 * (p : ℚ) * S₁ + 12 * (p : ℚ) ^ 2 * S₂ - 12 * (p : ℚ) ^ 3 * S₃) :=
    (qModEq_mul_int 12 ((vandermonde_eq_one hp hp3).mul_prime_pow_modulus
      (k := 1) (m := 3) (by omega))).congr
      (by dsimp only [q]; push_cast; ring) (by dsimp only [S₁, S₂, S₃]; push_cast; ring)
  have hE2_24 : Rat.QModEq (p ^ 4)
      (24 * (p : ℚ) ^ 2 * S₂ - 72 * (p : ℚ) ^ 3 * S₃)
      (24 * (p : ℚ) ^ 2 * q ^ 2 + 8 * (p : ℚ) ^ 3 * B) :=
    (qModEq_mul_int 24 ((vandermonde_eq_two_reduced hp hp3).mul_prime_pow_modulus
      (k := 2) (m := 2) (by omega))).congr
      (by dsimp only [S₂, S₃]; push_cast; ring) (by dsimp only [q, B]; push_cast; ring)
  have hComb4 : Rat.QModEq (p ^ 4)
      ((24 : ℕ) * ((p : ℚ) ^ 3 * S₃))
      ((24 : ℕ) * ((p : ℚ) ^ 3 * (-(1 / 3 : ℚ) * q ^ 3 - (7 / 24 : ℚ) * B))) := by
    have hStep := (((hEq3.symm.sub (Rat.QModEq.refl (p ^ 4) 8)).sub hE1_12.symm).sub hE2_24).neg
    exact (hStep.sub (Rat.QModEq.refl (p ^ 4) (15 * (p : ℚ) ^ 3 * B))).congr
      (by push_cast; ring) (by push_cast; ring)
  have hCancel24 : Rat.QModEq (p ^ (3 + 1)) ((p : ℚ) ^ 3 * S₃)
      ((p : ℚ) ^ 3 * (-(1 / 3 : ℚ) * q ^ 3 - (7 / 24 : ℚ) * B)) :=
    qModEq_cancel_two_three hp hp3 24 3 1 (by norm_num) hComb4
  have hIntL : Rat.IsModIntegral (p ^ 1) S₃ := by
    rw [pow_one]; exact isModIntegral_altHarmonicSum_of_lt hp (by have := hp.pos; omega) [1, 1, -1]
  have hIntR : Rat.IsModIntegral (p ^ 1) (-(1 / 3 : ℚ) * q ^ 3 - (7 / 24 : ℚ) * B) := by
    rw [pow_one]
    exact ((isModIntegral_frac_p hp hp3 (-1) 0 1).mul
      ((isModIntegral_fermatQuotientRat_two hp (by omega)).pow 3)).sub
      ((isModIntegral_frac_p hp hp3 7 3 1).mul (isModIntegral_bernoulli_of_lt hp (by omega)))
  simpa using qModEq_cancel_prime_pow hp.ne_zero (le_refl 1) hIntL hIntR hCancel24

/-- Combined weight-$3$ alternating multiple harmonic congruences modulo $p$ for primes $p > 3$:
$$H(1, -2; p - 1) \equiv H(-1, 2; p - 1) \equiv H(2, -1; p - 1) \equiv H(-2, 1; p - 1)
  \equiv \frac{1}{4} B_{p - 3} \pmod p$$
and
$$H(1, 1, -1; p - 1) \equiv -\frac{1}{3} q_p(2)^3 - \frac{7}{24} B_{p - 3} \pmod p.$$ -/
theorem altHarmonicSum_tauraso_congruences {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq p (altHarmonicSum [1, -2] (p - 1)) ((1 / 4 : ℚ) * bernoulli (p - 3)) ∧
    Rat.QModEq p (altHarmonicSum [-1, 2] (p - 1)) ((1 / 4 : ℚ) * bernoulli (p - 3)) ∧
    Rat.QModEq p (altHarmonicSum [2, -1] (p - 1)) ((1 / 4 : ℚ) * bernoulli (p - 3)) ∧
    Rat.QModEq p (altHarmonicSum [-2, 1] (p - 1)) ((1 / 4 : ℚ) * bernoulli (p - 3)) ∧
    Rat.QModEq p (altHarmonicSum [1, 1, -1] (p - 1))
      (-(1 / 3 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 -
        (7 / 24 : ℚ) * bernoulli (p - 3)) :=
  ⟨altHarmonicSum_one_neg_two_pred_prime hp hp3,
   altHarmonicSum_neg_one_two_pred_prime hp hp3,
   altHarmonicSum_two_neg_one_pred_prime hp hp3,
   altHarmonicSum_neg_two_one_pred_prime hp hp3,
   altHarmonicSum_one_one_neg_one_pred_prime hp hp3⟩

/-! ### Tauraso--Zhao Congruence and Half-Interval Harmonic Congruences -/

/-- **Tauraso--Zhao alternating multiple harmonic congruence modulo $p^2$**: for any prime $p > 3$,
$$H(1, -1; p - 1) \equiv q_p(2)^2 - p\, q_p(2)^3 - \frac{13}{24} p\, B_{p - 3} \pmod{p^2}.$$ -/
theorem altHarmonicSum_one_neg_one_pred_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2) (altHarmonicSum [1, -1] (p - 1))
      (NumberTheory.fermatQuotientRat p 2 ^ 2 -
        (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 -
        (13 / 24 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  have hS3_1 : Rat.QModEq (p ^ 1) (altHarmonicSum [1, 1, -1] (p - 1))
      (-(1 / 3 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 -
        (7 / 24 : ℚ) * bernoulli (p - 3)) := by
    rw [pow_one]; exact altHarmonicSum_one_one_neg_one_pred_prime hp hp3
  have hS3Scaled := qModEq_mul_int 3 (hS3_1.mul_prime_pow_modulus (k := 1) (m := 1) (le_refl 1))
  exact ((vandermonde_eq_two_reduced hp hp3).add hS3Scaled).congr
    (by push_cast; ring) (by push_cast; ring)

/-- **Sun's half-interval harmonic congruence modulo $p^3$**: for any prime $p > 3$,
$$H\!\left(1; \frac{p - 1}{2}\right)
  \equiv -2 q_p(2) + p\, q_p(2)^2 - \frac{2}{3} p^2 q_p(2)^3 - \frac{7}{12} p^2 B_{p - 3}
  \pmod{p^3}.$$ -/
theorem altHarmonicSum_singleton_half_prime_one {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 3) (altHarmonicSum [1] ((p - 1) / 2))
      (-2 * NumberTheory.fermatQuotientRat p 2 +
        (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2 -
        (2 / 3 : ℚ) * (p : ℚ) ^ 2 * NumberTheory.fermatQuotientRat p 2 ^ 3 -
        (7 / 12 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 3)) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hp1 : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hHalfDecomp : altHarmonicSum [1] ((p - 1) / 2) =
      altHarmonicSum [1] (p - 1) + altHarmonicSum [-1] (p - 1) := by
    have hPar := altHarmonicSum_neg_one_two_mul ((p - 1) / 2)
    rw [← hp1] at hPar; simp only [altHarmonicSum_one_eq_harmonic]; linarith
  have hS2Scaled := (altHarmonicSum_one_neg_one_pred_prime hp hp3).mul_prime_pow_modulus
    (k := 1) (m := 2) (by omega)
  have hS3_1 : Rat.QModEq (p ^ 1) (altHarmonicSum [1, 1, -1] (p - 1))
      (-(1 / 3 : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 3 -
        (7 / 24 : ℚ) * bernoulli (p - 3)) := by
    rw [pow_one]; exact altHarmonicSum_one_one_neg_one_pred_prime hp hp3
  have hS3Scaled := hS3_1.mul_prime_pow_modulus (k := 2) (m := 1) (le_refl 1)
  have hS1Mod : Rat.QModEq (p ^ 3) (altHarmonicSum [-1] (p - 1))
      (-2 * NumberTheory.fermatQuotientRat p 2 +
        (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2 -
        (2 / 3 : ℚ) * (p : ℚ) ^ 2 * NumberTheory.fermatQuotientRat p 2 ^ 3 -
        (1 / 4 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 3)) :=
    (((vandermonde_eq_one hp hp3).neg.symm.add hS2Scaled).sub hS3Scaled).congr (by ring) (by ring)
  rw [hHalfDecomp]
  exact ((altHarmonicSum_one_pred_prime_modEq hp hp3).add hS1Mod).congr rfl (by ring)

/-- **Sun's half-interval odd-weight reciprocal power-sum congruence modulo $p$**: for any odd
integer $a > 1$ and prime $p > a + 2$,
$$H\!\left(a; \frac{p - 1}{2}\right) \equiv -\frac{2^a - 2}{a} B_{p - a} \pmod p.$$ -/
theorem altHarmonicSum_singleton_half_prime_odd {a p : ℕ} (ha : 1 < a) (hOdd : Odd a)
    (hp : p.Prime) (hp_gt : a + 2 < p) :
    Rat.QModEq p (altHarmonicSum [(a : ℤ)] ((p - 1) / 2))
      (-(((2 : ℚ) ^ a - 2) / (a : ℚ)) * bernoulli (p - a)) := by
  rw [altHarmonicSum_pos_singleton_eq_sum_inv_pow (by omega) ((p - 1) / 2)]
  exact sum_inv_pow_half_prime_odd ha hOdd hp (by omega)

/-- **Sun's half-interval even-weight reciprocal power-sum congruence modulo $p^2$**: for any even
integer $a \ge 1$ and prime $p > a + 2$,
$$H\!\left(a; \frac{p - 1}{2}\right)
  \equiv \frac{a (2^{a + 1} - 1)}{2 (a + 1)} p\, B_{p - a - 1} \pmod{p^2}.$$ -/
theorem altHarmonicSum_singleton_half_prime_even {a p : ℕ} (ha : 1 ≤ a) (hEven : Even a)
    (hp : p.Prime) (hp_gt : a + 2 < p) :
    Rat.QModEq (p ^ 2) (altHarmonicSum [(a : ℤ)] ((p - 1) / 2))
      ((((a : ℚ) * ((2 : ℚ) ^ (a + 1) - 1)) / (2 * ((a + 1 : ℕ) : ℚ))) *
        (p : ℚ) * bernoulli (p - a - 1)) := by
  rw [altHarmonicSum_pos_singleton_eq_sum_inv_pow ha ((p - 1) / 2)]
  exact sum_inv_pow_half_prime_even ha hEven hp hp_gt

/-- **Sun's complete half-interval singleton harmonic congruences** across $a = 1$, odd $a > 1$,
and even $a \ge 1$ for primes $p > a + 2$. -/
theorem altHarmonicSum_singleton_half_prime {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hp_gt : a + 2 < p) :
    (a = 1 →
      Rat.QModEq (p ^ 3) (altHarmonicSum [(a : ℤ)] ((p - 1) / 2))
        (-2 * NumberTheory.fermatQuotientRat p 2 +
          (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2 -
          (2 / 3 : ℚ) * (p : ℚ) ^ 2 * NumberTheory.fermatQuotientRat p 2 ^ 3 -
          (7 / 12 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 3))) ∧
    (1 < a → Odd a →
      Rat.QModEq p (altHarmonicSum [(a : ℤ)] ((p - 1) / 2))
        (-(((2 : ℚ) ^ a - 2) / (a : ℚ)) * bernoulli (p - a))) ∧
    (Even a →
      Rat.QModEq (p ^ 2) (altHarmonicSum [(a : ℤ)] ((p - 1) / 2))
        ((((a : ℚ) * ((2 : ℚ) ^ (a + 1) - 1)) / (2 * ((a + 1 : ℕ) : ℚ))) *
          (p : ℚ) * bernoulli (p - a - 1))) :=
  ⟨fun ha1 ↦ by subst ha1; simpa using altHarmonicSum_singleton_half_prime_one hp (by omega),
   fun ha1 hOdd ↦ altHarmonicSum_singleton_half_prime_odd ha1 hOdd hp hp_gt,
   fun hEven ↦ altHarmonicSum_singleton_half_prime_even ha hEven hp hp_gt⟩

/-! ### Carlitz's Central Binomial Congruence Modulo $p^4$ -/

/-- **Carlitz's central binomial supercongruence modulo $p^4$**: for every odd prime $p$,
$$(-1)^{(p - 1)/2} \binom{p - 1}{(p - 1)/2}
  \equiv 4^{p - 1} + \frac{p^3}{12} B_{p - 3} \pmod{p^4}.$$ -/
theorem carlitz_central_choose_modEq {p : ℕ} (hp : p.Prime) (hOdd : Odd p) :
    Rat.QModEq (p ^ 4)
      ((-1 : ℚ) ^ ((p - 1) / 2) * (((p - 1).choose ((p - 1) / 2) : ℕ) : ℚ))
      ((4 : ℚ) ^ (p - 1) + ((p : ℚ) ^ 3 / 12) * bernoulli (p - 3)) := by
  have hp2 : 2 < p := by obtain ⟨k, hk⟩ := hOdd; have := hp.two_le; omega
  rcases eq_or_ne p 3 with rfl | hpNe3
  · have hChoose : (3 - 1).choose ((3 - 1) / 2) = 2 := by decide
    rw [hChoose]; norm_num [bernoulli_zero, Rat.qModEq_iff]
  · have hp3 : 3 < p := lt_of_le_of_ne (by omega) (Ne.symm hpNe3)
    set n := (p - 1) / 2
    set q := NumberTheory.fermatQuotientRat p 2
    set B := bernoulli (p - 3)
    have hnLt : n < p := by have := hp.pos; omega
    have hProdEq : (-1 : ℚ) ^ n * (((p - 1).choose n : ℕ) : ℚ) =
        ∏ k ∈ Finset.Icc 1 n, (1 + (-1 : ℚ) * (p : ℚ) / (k : ℚ)) := by
      rw [NumberTheory.choose_sub_one_eq_neg_one_pow_mul_prod hnLt, ← mul_assoc, ← pow_add,
        show n + n = 2 * n by omega, pow_mul, neg_one_sq, one_pow, one_mul,
        prod_Icc_one_eq_prod_range]
      exact Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hProdEq]
    refine (qModEq_prod_one_add_mul_prime_pow_four hp hnLt (-1)
      (Rat.isModIntegral_one p).neg).trans ?_
    have hqIntP : Rat.IsModIntegral p q := isModIntegral_fermatQuotientRat_two hp hp2
    have hBIntP : Rat.IsModIntegral p B := isModIntegral_bernoulli_of_lt hp (by omega)
    have hH1_3 := altHarmonicSum_singleton_half_prime_one hp hp3
    have hH1_2 : Rat.QModEq (p ^ 2) (harmonic n) (-2 * q + (p : ℚ) * q ^ 2) :=
      qModEq_drop_prime_pow (by decide : 2 ≤ 3) (-2 * q + (p : ℚ) * q ^ 2)
        (-(2 / 3 : ℚ) * q ^ 3 - (7 / 12 : ℚ) * B)
        (hH1_3.congr (altHarmonicSum_one_eq_harmonic n) (by dsimp only [q, B]; ring))
        (((isModIntegral_frac_p hp hp3 (-2) 0 1 (q := -(2 / 3))).mul (hqIntP.pow 3)).sub
          ((isModIntegral_frac_p hp hp3 7 2 1 (q := 7 / 12)).mul hBIntP))
    have hH1_1 : Rat.QModEq p (harmonic n) (-2 * q) := by
      have h1 := qModEq_drop_prime_pow (by decide : 1 ≤ 2) (-2 * q) (q ^ 2)
        (hH1_2.congr rfl (by ring)) (hqIntP.pow 2)
      rwa [pow_one] at h1
    have hHnInt2 : Rat.IsModIntegral (p ^ 2) (harmonic n) :=
      (NumberTheory.isModIntegral_harmonic_of_lt hp hnLt).pow_right 2
    have hH1Sq_2 : Rat.QModEq (p ^ 2) (harmonic n ^ 2) (4 * q ^ 2 - 4 * (p : ℚ) * q ^ 3) :=
      qModEq_drop_prime_pow (le_refl 2) (4 * q ^ 2 - 4 * (p : ℚ) * q ^ 3) (q ^ 4)
        ((hH1_2.pow hHnInt2 2).congr rfl (by ring)) (hqIntP.pow 4)
    have hH11_2 : Rat.QModEq (p ^ 2) (altHarmonicSum [1, 1] n)
        (2 * q ^ 2 - 2 * (p : ℚ) * q ^ 3 - (7 / 6 : ℚ) * (p : ℚ) * B) := by
      have hTwoMul : Rat.QModEq (p ^ 2) ((2 : ℕ) * altHarmonicSum [1, 1] n)
          ((2 : ℕ) * (2 * q ^ 2 - 2 * (p : ℚ) * q ^ 3 - (7 / 6 : ℚ) * (p : ℚ) * B)) :=
        (hH1Sq_2.sub (altHarmonicSum_two_half_prime_modEq hp hp3)).congr
          (by push_cast; exact (two_mul_altHarmonicSum_one_one n).symm)
          (by dsimp only [q, B]; push_cast; ring)
      exact qModEq_cancel_two_three hp hp3 2 1 0 (by norm_num) hTwoMul
    have hH111_1 : Rat.QModEq (p ^ 1) (altHarmonicSum [1, 1, 1] n)
        (-(4 / 3 : ℚ) * q ^ 3 - (2 / 3 : ℚ) * B) := by
      have hHnInt1 : Rat.IsModIntegral p (harmonic n) :=
        NumberTheory.isModIntegral_harmonic_of_lt hp hnLt
      have hCube := (hH1_1.pow hHnInt1 3).congr rfl (by ring : (-2 * q) ^ 3 = -8 * q ^ 3)
      have hH2_1 : Rat.QModEq p (altHarmonicSum [2] n) 0 := by
        have h1 := qModEq_drop_prime_pow (by decide : 1 ≤ 2) 0 ((7 / 3 : ℚ) * B)
          ((altHarmonicSum_two_half_prime_modEq hp hp3).congr rfl (by dsimp only [B]; ring))
          ((isModIntegral_frac_p hp hp3 7 0 1 (q := 7 / 3)).mul hBIntP)
        rwa [pow_one] at h1
      have hProd0 : Rat.QModEq p (3 * harmonic n * altHarmonicSum [2] n) 0 :=
        (hH2_1.mul_left
          (((Rat.isModIntegral_natCast p 3).congr (by norm_num)).mul hHnInt1)).congr rfl
          (mul_zero _)
      have hH3 := qModEq_mul_int 2 (altHarmonicSum_three_half_prime_modEq hp hp3)
      have hSix : Rat.QModEq (p ^ 1) ((6 : ℕ) * altHarmonicSum [1, 1, 1] n)
          ((6 : ℕ) * (-(4 / 3 : ℚ) * q ^ 3 - (2 / 3 : ℚ) * B)) := by
        rw [pow_one]
        exact ((hCube.sub hProd0).add hH3).congr
          (by push_cast; exact (six_mul_altHarmonicSum_one_one_one n).symm)
          (by dsimp only [B]; push_cast; ring)
      exact qModEq_cancel_two_three hp hp3 6 1 1 (by norm_num) hSix
    have h4Pow : (4 : ℚ) ^ (p - 1) = 1 + 2 * (p : ℚ) * q + (p : ℚ) ^ 2 * q ^ 2 := by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul,
        two_pow_pred_eq_fermatQuotient hp.ne_zero]
      dsimp only [q]; ring
    have t1 := (hH1_3.mul_prime_pow_modulus (k := 1) (m := 3) (by omega)).neg
    have t2 := hH11_2.mul_prime_pow_modulus (k := 2) (m := 2) (by omega)
    have t3 := (hH111_1.mul_prime_pow_modulus (k := 3) (m := 1) (le_refl 1)).neg
    exact ((((Rat.QModEq.refl (p ^ 4) 1).add t1).add t2).add t3).congr
      (by dsimp only [n]; ring) (by rw [h4Pow]; dsimp only [q, B]; ring)

end Papers.arxiv_2109_09877
