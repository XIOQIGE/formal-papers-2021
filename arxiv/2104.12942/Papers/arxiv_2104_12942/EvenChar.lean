module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqiang Wang, Dabin Zheng, "Several
   classes of PcN power functions over finite fields", arXiv:2104.12942 (v1),
   https://arxiv.org/abs/2104.12942. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12942.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.PadicValNat

import PaperLib.FieldTheory.Finite.PowerGcd
import Mathlib.Algebra.CharP.Two
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# $\mathrm{PcN}$ Power Functions over Finite Fields of Even Characteristic

This module formalizes Section 3 of Wang and Zheng (`arXiv:2104.12942v1`), establishing:

1. **Inverse-exponent $\mathrm{PcN}$ equivalence**:
   - `isPcN_pow_inv_iff_of_ne_zero` and `isPcN_pow_inv_iff_of_zero`: for positive exponents
     $d, d'$ with $d d' \equiv 1 \pmod{|K| - 1}$, $x^d$ is $c$-$\mathrm{PcN}$ over $K$ if and only
     if $x^{d'}$ is $(c^{-1})^{d'}$-$\mathrm{PcN}$ (for $c \neq 0$) or $0$-$\mathrm{PcN}$ (for
     $c = 0$).
   - `isPcN_pow_inv_of_zero_or_pm_one`: when $c \in \{0, 1, -1\}$, $c^d = c$ and $x^d$ is
     $c$-$\mathrm{PcN}$ if and only if $x^{d'}$ is $c^d$-$\mathrm{PcN}$.
   - `isPcN_pow_inv_of_gold`: over $\mathbb{F}_{2^m}$, for Gold-Frobenius exponents
     $d = 2^j (2^k + 1)$ with $v_2(m) \le v_2(k)$ and
     $c \in \mathbb{F}_{2^{\gcd(k, m)}} \setminus \{1\}$, the inverse exponent $d'$ is both
     $c^d$-$\mathrm{PcN}$ and $c$-$\mathrm{PcN}$.
2. **Gold function $\mathrm{PcN}$ characterization over $\mathbb{F}_{2^m}$**:
   - `gold_isPcN_iff`: $F(x) = x^{2^k + 1}$ over $\mathbb{F}_{2^m}$ is $c$-$\mathrm{PcN}$ if and
     only if $v_2(m) \le v_2(k)$ and $c \in \mathbb{F}_{2^{\gcd(k, m)}} \setminus \{1\}$.
3. **Frobenius and inverse-exponent families of $\mathrm{PcN}$ monomials**:
   - `evenChar_isPcN_of_frobenius`, `evenChar_isPcN_of_gold_frobenius`,
     `evenChar_isPcN_of_gold_frobenius_inv`, `IsEvenCharPcNExponentCondition`, and
     `evenChar_isPcN_of_condition`.
4. **Benchmark over $\mathbb{F}_{2^6}$ and open classification conjecture**:
   - `evenChar_example_m6`: verification for $m = 6$ and the $17$ exponents
     $d \in \{1, 2, 4, 8, 10, 13, 16, 17, 19, 20, 26, 32, 34, 38, 40, 41, 52\}$.
   - `EvenCharPcNConjecture`, `evenCharPcNConjecture_def`, and `evenChar_isPcN_of_conjecture_rhs`:
     canonical statement of the open necessity-and-sufficiency conjecture for $\mathrm{PcN}$
     monomials over $\mathbb{F}_{2^m}$, together with the unconditional sufficiency direction.

## Main declarations

- `isPcN_pow_inv_iff_of_ne_zero`, `isPcN_pow_inv_iff_of_zero`,
  `isPcN_pow_inv_of_zero_or_pm_one`, `isPcN_pow_inv_of_gold`
- `gold_isPcN_iff`
- `evenChar_isPcN_of_frobenius`, `evenChar_isPcN_of_gold_frobenius`,
  `evenChar_isPcN_of_gold_frobenius_inv`, `IsEvenCharPcNExponentCondition`,
  `evenChar_isPcN_of_condition`
- `evenChar_example_m6`, `EvenCharPcNConjecture`, `evenCharPcNConjecture_def`,
  `evenChar_isPcN_of_conjecture_rhs`

## Source correspondence

- `main.tex` (Section 3, `arXiv:2104.12942v1`):
  - Lemma 8: `isPcN_pow_inv_iff_of_ne_zero`, `isPcN_pow_inv_iff_of_zero`,
    `isPcN_pow_inv_of_zero_or_pm_one`, `isPcN_pow_inv_of_gold`.
  - Theorem 9: `gold_isPcN_iff`.
  - Corollary 11: `evenChar_isPcN_of_frobenius`,
    `evenChar_isPcN_of_gold_frobenius`, `evenChar_isPcN_of_gold_frobenius_inv`,
    `IsEvenCharPcNExponentCondition`, `evenChar_isPcN_of_condition`.
  - Example 12: `evenChar_example_m6`.
  - Conjecture 13: `EvenCharPcNConjecture`, `evenCharPcNConjecture_def`,
    `evenChar_isPcN_of_conjecture_rhs`.

## Formalization Notes

None in this module (see `Papers/arxiv_2104_12942/Errata.lean` for paper-level errata items).
-/

public section

namespace Papers.arxiv_2104_12942

/-!
### 1. Inverse-exponent $\mathrm{PcN}$ equivalence
-/

section InverseExponent

private lemma natCard_sub_one_pos {K : Type*} [Field K] [Finite K] : 0 < Nat.card K - 1 := by
  let _ : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  have hcard : 1 < Fintype.card K := Fintype.one_lt_card
  omega

private lemma natCard_units_eq_natCard_sub_one {K : Type*} [Field K] [Finite K] :
    Nat.card Kˣ = Nat.card K - 1 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]

private lemma pow_mul_eq_self_of_modEq_one {K : Type*} [Field K] [Finite K] {d d' : ℕ}
    (hd : 0 < d) (hd' : 0 < d') (hinv : d * d' ≡ 1 [MOD Nat.card K - 1]) (x : K) :
    x ^ (d * d') = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_pow (Nat.mul_pos hd hd').ne'
  · let u : Kˣ := Units.mk0 x hx
    have hord_dvd : orderOf u ∣ Nat.card K - 1 :=
      natCard_units_eq_natCard_sub_one (K := K) ▸ orderOf_dvd_natCard u
    have hmod_ord : d * d' ≡ 1 [MOD orderOf u] := Nat.ModEq.of_dvd hord_dvd hinv
    have hu : u ^ (d * d') = u := by
      simpa only [pow_one] using pow_eq_pow_iff_modEq.mpr hmod_ord
    exact (Units.val_pow_eq_pow_val u (d * d')).symm.trans (congrArg Units.val hu)

private lemma pow_pow_eq_self_of_modEq_one {K : Type*} [Field K] [Finite K] {d d' : ℕ}
    (hd : 0 < d) (hd' : 0 < d') (hinv : d * d' ≡ 1 [MOD Nat.card K - 1]) (x : K) :
    (x ^ d) ^ d' = x := by
  rw [← pow_mul]
  exact pow_mul_eq_self_of_modEq_one hd hd' hinv x

private lemma cDiffCount_pow_inv_eq_of_ne_zero {K : Type*} [Field K] [Finite K] {c : K}
    (hc : c ≠ 0) {d d' : ℕ} (hd : 0 < d) (hd' : 0 < d')
    (hinv : d * d' ≡ 1 [MOD Nat.card K - 1]) (a b : K) :
    cDiffCount K c (fun x ↦ x ^ d) a b = cDiffCount K (c⁻¹ ^ d') (fun y ↦ y ^ d') b a := by
  have hinv' : d' * d ≡ 1 [MOD Nat.card K - 1] := by simpa only [mul_comm] using hinv
  refine cDiffCount_congr_equiv
    { toFun := fun ⟨x, hx⟩ ↦ ⟨c * x ^ d, ?_⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨(c⁻¹ * y) ^ d', ?_⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext ?_
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext ?_ }
  · simp only [cDeriv_apply] at hx ⊢
    have hpow : (x + a) ^ d = c * x ^ d + b := sub_eq_iff_eq_add'.mp hx
    have hpow' : x + a = (c * x ^ d + b) ^ d' := by
      rw [← pow_pow_eq_self_of_modEq_one hd hd' hinv (x + a), hpow]
    have hx_eq : (c⁻¹ * (c * x ^ d)) ^ d' = x := by
      rw [inv_mul_cancel_left₀ hc, pow_pow_eq_self_of_modEq_one hd hd' hinv x]
    rw [← mul_pow, hx_eq]
    exact sub_eq_of_eq_add' hpow'.symm
  · simp only [cDeriv_apply] at hy ⊢
    have hpow' : (y + b) ^ d' = (c⁻¹ * y) ^ d' + a := by
      rw [← mul_pow] at hy
      exact sub_eq_iff_eq_add'.mp hy
    have hpow : y + b = ((c⁻¹ * y) ^ d' + a) ^ d := by
      rw [← pow_pow_eq_self_of_modEq_one hd' hd hinv' (y + b), hpow']
    have hy_eq : c * ((c⁻¹ * y) ^ d') ^ d = y := by
      rw [pow_pow_eq_self_of_modEq_one hd' hd hinv' (c⁻¹ * y), mul_inv_cancel_left₀ hc]
    rw [hy_eq]
    exact sub_eq_of_eq_add' hpow.symm
  · dsimp only
    rw [inv_mul_cancel_left₀ hc, pow_pow_eq_self_of_modEq_one hd hd' hinv x]
  · dsimp only
    rw [pow_pow_eq_self_of_modEq_one hd' hd hinv' (c⁻¹ * y), mul_inv_cancel_left₀ hc]

private lemma inv_pow_eq_one_iff_of_modEq_one {K : Type*} [Field K] [Finite K] {c : K}
    {d d' : ℕ} (hd : 0 < d) (hd' : 0 < d') (hinv : d * d' ≡ 1 [MOD Nat.card K - 1]) :
    c⁻¹ ^ d' = 1 ↔ c = 1 := by
  have hinv' : d' * d ≡ 1 [MOD Nat.card K - 1] := by simpa only [mul_comm] using hinv
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ by simp [h1]⟩
  have hinv1 : c⁻¹ = 1 := by
    calc c⁻¹ = (c⁻¹ ^ d') ^ d := (pow_pow_eq_self_of_modEq_one hd' hd hinv' c⁻¹).symm
      _ = 1 ^ d := by rw [h1]
      _ = 1 := one_pow d
  exact inv_eq_one.mp hinv1

/-- For a nonzero multiplier $c \neq 0$ and positive exponents $d, d'$ with
$d d' \equiv 1 \pmod{|K| - 1}$, $x^d$ is $c$-$\mathrm{PcN}$ over $K$ if and only if $x^{d'}$ is
$(c^{-1})^{d'}$-$\mathrm{PcN}$. -/
theorem isPcN_pow_inv_iff_of_ne_zero {K : Type*} [Field K] [Finite K] {c : K} (hc : c ≠ 0)
    {d d' : ℕ} (hd : 0 < d) (hd' : 0 < d') (hinv : d * d' ≡ 1 [MOD Nat.card K - 1]) :
    IsPcN K c (fun x ↦ x ^ d) ↔ IsPcN K (c⁻¹ ^ d') (fun x ↦ x ^ d') := by
  have hc1_iff : c⁻¹ ^ d' = 1 ↔ c = 1 := inv_pow_eq_one_iff_of_modEq_one hd hd' hinv
  rw [isPcN_iff_forall_le_one, isPcN_iff_forall_le_one]
  refine ⟨fun h b a hb ↦ ?_, fun h a b ha ↦ ?_⟩
  · rcases eq_or_ne a 0 with rfl | ha0
    · by_cases hc1 : c = 1
      · subst hc1
        rw [← cDiffCount_pow_inv_eq_of_ne_zero one_ne_zero hd hd' hinv 0 b, cDiffCount_def]
        have hemp : IsEmpty { x : K // cDeriv K 1 (fun x ↦ x ^ d) 0 x = b } := by
          refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
          simp only [cDeriv_apply, add_zero, one_mul, sub_self] at hx
          exact hb (hc1_iff.mpr rfl) hx.symm
        rw [Nat.card_eq_zero.mpr (Or.inl hemp)]
        exact Nat.zero_le 1
      · rw [← cDiffCount_pow_inv_eq_of_ne_zero hc hd hd' hinv 0 b]
        exact h 0 b fun h1 ↦ absurd h1 hc1
    · rw [← cDiffCount_pow_inv_eq_of_ne_zero hc hd hd' hinv a b]
      exact h a b fun _ ↦ ha0
  · rcases eq_or_ne b 0 with rfl | hb0
    · by_cases hc'1 : c⁻¹ ^ d' = 1
      · have hc1 : c = 1 := hc1_iff.mp hc'1
        rw [cDiffCount_pow_inv_eq_of_ne_zero hc hd hd' hinv a 0, cDiffCount_def]
        have hemp : IsEmpty { y : K // cDeriv K (c⁻¹ ^ d') (fun y ↦ y ^ d') 0 y = a } := by
          refine ⟨fun ⟨y, hy⟩ ↦ ?_⟩
          rw [hc'1] at hy
          simp only [cDeriv_apply, add_zero, one_mul, sub_self] at hy
          exact ha hc1 hy.symm
        rw [Nat.card_eq_zero.mpr (Or.inl hemp)]
        exact Nat.zero_le 1
      · rw [cDiffCount_pow_inv_eq_of_ne_zero hc hd hd' hinv a 0]
        exact h 0 a fun h1 ↦ absurd h1 hc'1
    · rw [cDiffCount_pow_inv_eq_of_ne_zero hc hd hd' hinv a b]
      exact h b a fun _ ↦ hb0

private lemma isPcN_zero_pow_iff_isCoprime {K : Type*} [Field K] [Finite K] {d : ℕ}
    (hd : 0 < d) :
    IsPcN K 0 (fun x ↦ x ^ d) ↔ Nat.Coprime d (Nat.card K - 1) := by
  rw [isPcN_pow_iff_of_ne_one zero_ne_one hd]
  have hfn : cDeriv K 0 (fun x ↦ x ^ d) 1 = (fun y : K ↦ y ^ d) ∘ (fun x : K ↦ x + 1) := by
    ext x
    simp [cDeriv_apply]
  have hadd1 : Function.Bijective (fun x : K ↦ x + 1) := (Equiv.addRight (1 : K)).bijective
  rw [hfn, hadd1.of_comp_iff, FiniteField.bijective_pow_iff_isCoprime hd]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩

/-- For $c = 0$ and positive exponents $d, d'$ with $d d' \equiv 1 \pmod{|K| - 1}$, $x^d$ is
$0$-$\mathrm{PcN}$ over $K$ if and only if $x^{d'}$ is $0$-$\mathrm{PcN}$. -/
theorem isPcN_pow_inv_iff_of_zero {K : Type*} [Field K] [Finite K] {d d' : ℕ}
    (hd : 0 < d) (hd' : 0 < d') (hinv : d * d' ≡ 1 [MOD Nat.card K - 1]) :
    IsPcN K 0 (fun x ↦ x ^ d) ↔ IsPcN K 0 (fun x ↦ x ^ d') := by
  have hinv' : d' * d ≡ 1 [MOD Nat.card K - 1] := by simpa only [mul_comm] using hinv
  have hcop : Nat.Coprime d (Nat.card K - 1) :=
    (exists_mul_modEq_one_iff_isCoprime natCard_sub_one_pos).mp ⟨d', hd', hinv⟩
  have hcop' : Nat.Coprime d' (Nat.card K - 1) :=
    (exists_mul_modEq_one_iff_isCoprime natCard_sub_one_pos).mp ⟨d, hd, hinv'⟩
  rw [isPcN_zero_pow_iff_isCoprime hd, isPcN_zero_pow_iff_isCoprime hd']
  exact iff_of_true hcop hcop'

private lemma neg_one_pow_eq_neg_one_of_modEq_one {K : Type*} [Field K] [Finite K] {d d' : ℕ}
    (hd : 0 < d) (hd' : 0 < d') (hinv : d * d' ≡ 1 [MOD Nat.card K - 1]) :
    (-1 : K) ^ d = -1 := by
  by_cases hneg1 : (-1 : K) = 1
  · rw [hneg1, one_pow]
  · let u : Kˣ := Units.mk0 (-1 : K) (neg_ne_zero.mpr one_ne_zero)
    have hu_ne : u ≠ 1 := fun h1 ↦ hneg1 (congrArg Units.val h1)
    have hu_sq : u ^ 2 = 1 := Units.ext (by simp [u])
    have hord2 : orderOf u = 2 := by
      have hdvd2 : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one hu_sq
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
      · exact absurd (orderOf_eq_one_iff.mp h1) hu_ne
      · exact h2
    have h2_dvd : 2 ∣ Nat.card K - 1 := by
      rw [← hord2, ← natCard_units_eq_natCard_sub_one (K := K)]
      exact orderOf_dvd_natCard u
    have hmod2 : d * d' ≡ 1 [MOD 2] := Nat.ModEq.of_dvd h2_dvd hinv
    have hodd_mul : Odd (d * d') := Nat.odd_iff.mpr hmod2
    have hodd_d : Odd d := (Nat.odd_mul.mp hodd_mul).1
    have _ := hd
    have _ := hd'
    exact hodd_d.neg_one_pow

/-- When $c \in \{0, 1, -1\}$ and $d, d' > 0$ satisfy $d d' \equiv 1 \pmod{|K| - 1}$, we have
$c^d = c$ and $x^d$ is $c$-$\mathrm{PcN}$ if and only if $x^{d'}$ is $c^d$-$\mathrm{PcN}$. -/
theorem isPcN_pow_inv_of_zero_or_pm_one {K : Type*} [Field K] [Finite K] {c : K}
    (hc : c = 0 ∨ c = 1 ∨ c = -1) {d d' : ℕ} (hd : 0 < d) (hd' : 0 < d')
    (hinv : d * d' ≡ 1 [MOD Nat.card K - 1]) :
    (IsPcN K c (fun x ↦ x ^ d) ↔ IsPcN K (c ^ d) (fun x ↦ x ^ d')) ∧ c ^ d = c := by
  have hinv' : d' * d ≡ 1 [MOD Nat.card K - 1] := by simpa only [mul_comm] using hinv
  rcases hc with rfl | rfl | rfl
  · rw [zero_pow hd.ne']
    exact ⟨isPcN_pow_inv_iff_of_zero hd hd' hinv, rfl⟩
  · rw [one_pow]
    have hiff := isPcN_pow_inv_iff_of_ne_zero (one_ne_zero : (1 : K) ≠ 0) hd hd' hinv
    rw [inv_one, one_pow] at hiff
    exact ⟨hiff, rfl⟩
  · have hpow_d : (-1 : K) ^ d = -1 := neg_one_pow_eq_neg_one_of_modEq_one hd hd' hinv
    have hpow_d' : (-1 : K) ^ d' = -1 := neg_one_pow_eq_neg_one_of_modEq_one hd' hd hinv'
    have hiff :=
      isPcN_pow_inv_iff_of_ne_zero (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) hd hd' hinv
    rw [inv_neg, inv_one, hpow_d'] at hiff
    rw [hpow_d]
    exact ⟨hiff, rfl⟩

end InverseExponent

/-!
### 2. Gold function $\mathrm{PcN}$ characterization over $\mathbb{F}_{2^m}$
-/

section GoldCharacterization

private lemma charP_two_of_natCard_eq_two_pow {K : Type*} [Field K] [Finite K] {m : ℕ}
    (hK : Nat.card K = 2 ^ m) : CharP K 2 := by
  let _ : Fintype K := Fintype.ofFinite K
  have hprime : Nat.Prime (ringChar K) :=
    (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right
      (CharP.ringChar_ne_zero_of_finite K)
  obtain ⟨n, _, hn⟩ := FiniteField.card K (ringChar K)
  have hcard : (ringChar K) ^ (n : ℕ) = 2 ^ m := by
    rw [← hn, ← Nat.card_eq_fintype_card, hK]
  have hdvd : ringChar K ∣ 2 ^ m := ⟨(ringChar K) ^ ((n : ℕ) - 1), by
    rw [← pow_succ', Nat.sub_add_cancel n.pos, hcard]⟩
  have h2 : ringChar K = 2 :=
    (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow hdvd)
  exact ringChar.eq_iff.mp h2

private lemma pow_two_pow_eq_self {K : Type*} [Field K] [Finite K] {m : ℕ}
    (hK : Nat.card K = 2 ^ m) (x : K) : x ^ (2 ^ m) = x := by
  let _ : Fintype K := Fintype.ofFinite K
  rw [← hK, Nat.card_eq_fintype_card]
  exact _root_.FiniteField.pow_card x

private lemma add_pow_two_pow {K : Type*} [CommRing K] [CharP K 2] (x y : K) (k : ℕ) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsq : (x ^ (2 ^ k) + y ^ (2 ^ k)) ^ 2 = (x ^ (2 ^ k)) ^ 2 + (y ^ (2 ^ k)) ^ 2 := by
      calc (x ^ (2 ^ k) + y ^ (2 ^ k)) ^ 2
          = (x ^ (2 ^ k)) ^ 2 + (y ^ (2 ^ k)) ^ 2 + 2 * x ^ (2 ^ k) * y ^ (2 ^ k) := by ring
        _ = (x ^ (2 ^ k)) ^ 2 + (y ^ (2 ^ k)) ^ 2 + 0 * x ^ (2 ^ k) * y ^ (2 ^ k) := by
            rw [CharTwo.two_eq_zero (R := K)]
        _ = (x ^ (2 ^ k)) ^ 2 + (y ^ (2 ^ k)) ^ 2 := by ring
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, hsq]

private lemma pow_two_pow_mul_eq_self {K : Type*} [Monoid K] {c : K} {g : ℕ}
    (hc : c ^ (2 ^ g) = c) (q : ℕ) : c ^ (2 ^ (g * q)) = c := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, hc]

private lemma pow_two_pow_gcd_eq_self_iff {K : Type*} [Field K] [Finite K] {m : ℕ}
    (hK : Nat.card K = 2 ^ m) (k : ℕ) (c : K) :
    c ^ (2 ^ Nat.gcd k m) = c ↔ c ^ (2 ^ k) = c := by
  set g := Nat.gcd k m
  refine ⟨fun hg ↦ ?_, fun hk_fix ↦ ?_⟩
  · obtain ⟨q, hq⟩ := Nat.gcd_dvd_left k m
    rw [hq]
    exact pow_two_pow_mul_eq_self hg q
  · rcases eq_or_ne c 0 with rfl | hc0
    · exact zero_pow (pow_pos (by decide : 0 < 2) g).ne'
    · let u : Kˣ := Units.mk0 c hc0
      have hu_k : u ^ (2 ^ k - 1) = 1 := by
        apply mul_right_cancel (b := u)
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow k 2 (by decide)), one_mul]
        exact Units.ext (by simp [u, hk_fix])
      have hu_m : u ^ (2 ^ m - 1) = 1 := by
        apply mul_right_cancel (b := u)
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow m 2 (by decide)), one_mul]
        exact Units.ext (by simp [u, pow_two_pow_eq_self hK c])
      have hord_dvd : orderOf u ∣ Nat.gcd (2 ^ k - 1) (2 ^ m - 1) :=
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu_k) (orderOf_dvd_of_pow_eq_one hu_m)
      rw [Nat.pow_sub_one_gcd_pow_sub_one 2 k m] at hord_dvd
      have hu_g : u ^ (2 ^ g - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
      have hu_g' : u ^ (2 ^ g) = u := by
        calc u ^ (2 ^ g) = u ^ (2 ^ g - 1 + 1) := by
              rw [Nat.sub_add_cancel (Nat.one_le_pow g 2 (by decide))]
          _ = u ^ (2 ^ g - 1) * u := pow_succ u (2 ^ g - 1)
          _ = u := by rw [hu_g, one_mul]
      exact (Units.val_pow_eq_pow_val u (2 ^ g)).symm.trans (congrArg Units.val hu_g')

private lemma gold_cDeriv_shift_eq {K : Type*} [Field K] [CharP K 2] {k : ℕ} {c β : K}
    (hc1_ne : c + 1 ≠ 0) (hβ : β ^ (2 ^ k) = (c + 1)⁻¹) (y : K) :
    cDeriv K c (fun x ↦ x ^ (2 ^ k + 1)) 1 (y + β) =
      ((c + 1) * y + β / β ^ (2 ^ k) + 1) * y ^ (2 ^ k) + (β ^ (2 ^ k) + 1) := by
  have hβ_mul : (c + 1) * β ^ (2 ^ k) = 1 := by
    rw [hβ, mul_inv_cancel₀ hc1_ne]
  have hβ_div : β / β ^ (2 ^ k) = (c + 1) * β := by
    rw [hβ, div_inv_eq_mul, mul_comm]
  have hp1 : (y + β + 1) ^ (2 ^ k) = y ^ (2 ^ k) + β ^ (2 ^ k) + 1 := by
    rw [add_pow_two_pow, add_pow_two_pow, one_pow]
  have hp2 : (y + β) ^ (2 ^ k) = y ^ (2 ^ k) + β ^ (2 ^ k) :=
    add_pow_two_pow y β k
  simp only [cDeriv_apply, pow_succ, hp1, hp2, CharTwo.sub_eq_add]
  have hexp :
      (y ^ (2 ^ k) + β ^ (2 ^ k) + 1) * (y + β + 1) + c * ((y ^ (2 ^ k) + β ^ (2 ^ k)) * (y + β)) =
        ((c + 1) * y + (c + 1) * β + 1) * y ^ (2 ^ k) +
          (((c + 1) * β ^ (2 ^ k) + 1) * y + (c + 1) * β ^ (2 ^ k) * β + β ^ (2 ^ k) + β + 1) := by
    ring
  rw [hexp, hβ_div, hβ_mul]
  have hzero1 : (1 + 1 : K) * y = 0 := by rw [CharTwo.add_self_eq_zero, zero_mul]
  have hzero2 : 1 * β + β ^ (2 ^ k) + β + 1 = β ^ (2 ^ k) + 1 := by
    calc 1 * β + β ^ (2 ^ k) + β + 1 = (β + β) + (β ^ (2 ^ k) + 1) := by ring
      _ = β ^ (2 ^ k) + 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
  rw [hzero1, zero_add, hzero2]

/-- Characterization of $\mathrm{PcN}$ Gold monomials over $\mathbb{F}_{2^m}$: for $m, k > 0$ and
$|K| = 2^m$, $F(x) = x^{2^k + 1}$ is $c$-$\mathrm{PcN}$ over $K$ if and only if
$v_2(m) \le v_2(k)$ and $c \in \mathbb{F}_{2^{\gcd(k, m)}} \setminus \{1\}$. -/
theorem gold_isPcN_iff {K : Type*} [Field K] [Finite K] {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hK : Nat.card K = 2 ^ m) (c : K) :
    IsPcN K c (fun x ↦ x ^ (2 ^ k + 1)) ↔
      padicValNat 2 m ≤ padicValNat 2 k ∧ c ^ (2 ^ Nat.gcd k m) = c ∧ c ≠ 1 := by
  have : CharP K 2 := charP_two_of_natCard_eq_two_pow hK
  have hg_pos : 0 < Nat.gcd k m := Nat.gcd_pos_of_pos_left m hk
  have hcop_gold_iff :
      Nat.Coprime (2 ^ k + 1) (2 ^ m - 1) ↔ padicValNat 2 m ≤ padicValNat 2 k := by
    rw [Nat.Coprime, gcd_two_pow_add_one_two_pow_sub_one hk hm]
    split_ifs with hle
    · exact iff_of_true rfl hle
    · refine ⟨fun h1 ↦ False.elim ?_, fun hle' ↦ absurd hle' hle⟩
      have hpos : 0 < 2 ^ Nat.gcd k m := pow_pos (by decide : 0 < 2) (Nat.gcd k m)
      omega
  rcases eq_or_ne c 1 with rfl | hc1
  · exact ⟨fun h ↦ absurd h (not_isPcN_one_of_charTwo _), fun ⟨_, _, hne⟩ ↦ absurd rfl hne⟩
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [isPcN_zero_pow_iff_isCoprime (by positivity : 0 < 2 ^ k + 1), hK, hcop_gold_iff]
    refine ⟨fun hval ↦ ⟨hval, zero_pow (pow_pos (by decide : 0 < 2) _).ne', hc1⟩,
      fun ⟨hval, _, _⟩ ↦ hval⟩
  · have hc1_ne : c + 1 ≠ 0 := by
      intro h0
      have hsum : c + (c + 1) = c + 0 := congrArg (c + ·) h0
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero] at hsum
      exact hc1 hsum.symm
    have hcop_2k : Nat.Coprime (2 ^ k) (Nat.card K - 1) := by
      rw [hK]
      have hodd : Odd (2 ^ m - 1) := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        rw [ht, pow_succ']
        exact ⟨2 ^ t - 1, by have := Nat.one_le_pow t 2 (by decide); omega⟩
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd.not_two_dvd_nat).pow_left k
    obtain ⟨β, hβ⟩ :=
      (FiniteField.surjective_pow_iff_isCoprime (K := K) (pow_pos (by decide : 0 < 2) k)).mpr
        hcop_2k (c + 1)⁻¹
    dsimp only at hβ
    have hβ_ne : β ≠ 0 := by
      intro h0
      rw [h0, zero_pow (pow_pos (by decide : 0 < 2) k).ne'] at hβ
      exact inv_ne_zero hc1_ne hβ.symm
    have hinj_2k : Function.Injective (fun x : K ↦ x ^ (2 ^ k)) :=
      (FiniteField.injective_pow_iff_isCoprime (pow_pos (by decide : 0 < 2) k)).mpr hcop_2k
    have hshift_bij : Function.Bijective (fun x : K ↦ x + β) := (Equiv.addRight β).bijective
    rw [isPcN_pow_iff_of_ne_one hc1 (by positivity : 0 < 2 ^ k + 1), hK]
    have hcomp_bij :
        Function.Bijective (cDeriv K c (fun x ↦ x ^ (2 ^ k + 1)) 1) ↔
          Function.Bijective
            (fun y : K ↦ ((c + 1) * y + β / β ^ (2 ^ k) + 1) * y ^ (2 ^ k) +
              (β ^ (2 ^ k) + 1)) := by
      have heq :
          cDeriv K c (fun x ↦ x ^ (2 ^ k + 1)) 1 ∘ (fun y : K ↦ y + β) =
            fun y : K ↦ ((c + 1) * y + β / β ^ (2 ^ k) + 1) * y ^ (2 ^ k) +
              (β ^ (2 ^ k) + 1) := by
        ext y
        exact gold_cDeriv_shift_eq hc1_ne hβ y
      rw [← heq, hshift_bij.of_comp_iff]
    rw [hcomp_bij, hcop_gold_iff]
    refine ⟨fun ⟨hcop, hbij⟩ ↦ ?_, fun ⟨hval, hc_fix, _⟩ ↦ ?_⟩
    · refine ⟨hcop, ?_, hc1⟩
      have hbij0 :
          Function.Bijective
            (fun y : K ↦ ((c + 1) * y + β / β ^ (2 ^ k) + 1) * y ^ (2 ^ k)) := by
        have heq0 :
            (fun y : K ↦ ((c + 1) * y + β / β ^ (2 ^ k) + 1) * y ^ (2 ^ k) +
              (β ^ (2 ^ k) + 1)) =
              (Equiv.addRight (β ^ (2 ^ k) + 1)) ∘
                (fun y : K ↦ ((c + 1) * y + β / β ^ (2 ^ k) + 1) * y ^ (2 ^ k)) := by
          ext y
          simp
        rw [heq0, (Equiv.addRight (β ^ (2 ^ k) + 1)).bijective.of_comp_iff'] at hbij
        exact hbij
      have hcoeff0 : β / β ^ (2 ^ k) + 1 = 0 := by
        by_contra hne
        let y₀ : K := (β / β ^ (2 ^ k) + 1) / (c + 1)
        have hy₀_ne : y₀ ≠ 0 := div_ne_zero hne hc1_ne
        have hy₀_root : ((c + 1) * y₀ + β / β ^ (2 ^ k) + 1) * y₀ ^ (2 ^ k) = 0 := by
          have hlin : (c + 1) * y₀ + β / β ^ (2 ^ k) + 1 = 0 := by
            dsimp only [y₀]
            rw [add_assoc ((c + 1) * _), mul_div_cancel₀ _ hc1_ne, CharTwo.add_self_eq_zero]
          rw [hlin, zero_mul]
        have hzero_root :
            ((c + 1) * (0 : K) + β / β ^ (2 ^ k) + 1) * (0 : K) ^ (2 ^ k) = 0 := by
          rw [zero_pow (pow_pos (by decide : 0 < 2) k).ne', mul_zero]
        exact hy₀_ne (hbij0.1 (hy₀_root.trans hzero_root.symm))
      have hβ_eq : β ^ (2 ^ k) = β := by
        have hdiv1 : β / β ^ (2 ^ k) = 1 := by
          have hsum : β / β ^ (2 ^ k) + (β / β ^ (2 ^ k) + 1) = 1 := by
            rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
          rw [hcoeff0, add_zero] at hsum
          exact hsum
        exact (div_eq_one_iff_eq (pow_ne_zero (2 ^ k) hβ_ne)).mp hdiv1 |>.symm
      have hc1_fix : (c + 1) ^ (2 ^ k) = c + 1 := by
        have hinv_eq : (c + 1)⁻¹ = β := hβ.symm.trans hβ_eq
        calc (c + 1) ^ (2 ^ k) = ((c + 1)⁻¹)⁻¹ ^ (2 ^ k) := by rw [inv_inv]
          _ = (((c + 1)⁻¹) ^ (2 ^ k))⁻¹ := inv_pow _ _
          _ = (β ^ (2 ^ k))⁻¹ := by rw [hinv_eq]
          _ = β⁻¹ := by rw [hβ_eq]
          _ = c + 1 := by rw [← hinv_eq, inv_inv]
      rw [add_pow_two_pow, one_pow] at hc1_fix
      have hck_fix : c ^ (2 ^ k) = c := add_right_cancel hc1_fix
      exact (pow_two_pow_gcd_eq_self_iff hK k c).mpr hck_fix
    · have hck_fix : c ^ (2 ^ k) = c := (pow_two_pow_gcd_eq_self_iff hK k c).mp hc_fix
      have hc1_fix : (c + 1) ^ (2 ^ k) = c + 1 := by
        rw [add_pow_two_pow, hck_fix, one_pow]
      have hβ_eq : β ^ (2 ^ k) = β := by
        apply hinj_2k
        dsimp only
        rw [hβ, inv_pow, hc1_fix]
      have hcoeff0 : β / β ^ (2 ^ k) + 1 = 0 := by
        rw [hβ_eq, div_self hβ_ne, CharTwo.add_self_eq_zero]
      have hgold_bij : Function.Bijective (fun y : K ↦ y ^ (2 ^ k + 1)) := by
        rw [FiniteField.bijective_pow_iff_isCoprime (by positivity : 0 < 2 ^ k + 1), hK]
        exact hcop_gold_iff.mpr hval
      have hlin_bij :
          Function.Bijective (fun z : K ↦ (c + 1) * z + (β ^ (2 ^ k) + 1)) :=
        ((Equiv.mulLeft₀ (c + 1) hc1_ne).trans (Equiv.addRight (β ^ (2 ^ k) + 1))).bijective
      have hform :
          (fun y : K ↦ ((c + 1) * y + β / β ^ (2 ^ k) + 1) * y ^ (2 ^ k) +
            (β ^ (2 ^ k) + 1)) =
            (fun z : K ↦ (c + 1) * z + (β ^ (2 ^ k) + 1)) ∘ (fun y : K ↦ y ^ (2 ^ k + 1)) := by
        ext y
        rw [add_assoc ((c + 1) * y), hcoeff0, add_zero, Function.comp_apply, pow_succ', ← mul_assoc]
      rw [hform]
      exact ⟨hval, hlin_bij.comp hgold_bij⟩

end GoldCharacterization

/-!
### 3. Frobenius and inverse-exponent families of $\mathrm{PcN}$ monomials
-/

section EvenCharFamilies

private lemma ringChar_eq_two_of_natCard_eq_two_pow {K : Type*} [Field K] [Finite K] {m : ℕ}
    (hK : Nat.card K = 2 ^ m) : ringChar K = 2 := by
  have : CharP K 2 := charP_two_of_natCard_eq_two_pow hK
  exact ringChar.eq K 2

/-- For $|K| = 2^m$ ($m > 0$), $0 \le j < m$, and $c \neq 1$, the Frobenius power function
$F(x) = x^{2^j}$ is $c$-$\mathrm{PcN}$ over $K$. -/
theorem evenChar_isPcN_of_frobenius {K : Type*} [Field K] [Finite K] {m j : ℕ}
    (_hm : 0 < m) (hK : Nat.card K = 2 ^ m) (_hj : j < m) {c : K} (hc : c ≠ 1) :
    IsPcN K c (fun x ↦ x ^ (2 ^ j)) := by
  have hrc : ringChar K = 2 := ringChar_eq_two_of_natCard_eq_two_pow hK
  have hfn : (fun x : K ↦ x ^ (2 ^ j)) = (fun x : K ↦ x ^ (1 * ringChar K ^ j)) := by
    simp [hrc]
  rw [hfn, isPcN_pow_mul_ringChar_pow_iff, isPcN_iff_forall_bijective hc]
  intro a
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  have hderiv : cDeriv K c (fun x ↦ x ^ 1) a =
      (Equiv.mulLeft₀ (1 - c) h1c).trans (Equiv.addRight a) := by
    ext x
    simp only [cDeriv_apply, pow_one, Equiv.trans_apply, Equiv.mulLeft₀_apply,
      Equiv.coe_addRight]
    ring
  rw [hderiv]
  exact Equiv.bijective _

private lemma evenChar_isPcN_of_gold_frobenius_aux {K : Type*} [Field K] [Finite K] {m j k : ℕ}
    (hm : 0 < m) (hK : Nat.card K = 2 ^ m) (hk : 0 < k)
    (hval : padicValNat 2 m ≤ padicValNat 2 k) {c : K}
    (hc_fix : c ^ (2 ^ Nat.gcd k m) = c) (hc1 : c ≠ 1) :
    IsPcN K c (fun x ↦ x ^ (2 ^ j * (2 ^ k + 1))) := by
  have hrc : ringChar K = 2 := ringChar_eq_two_of_natCard_eq_two_pow hK
  have hfn :
      (fun x : K ↦ x ^ (2 ^ j * (2 ^ k + 1))) =
        (fun x : K ↦ x ^ ((2 ^ k + 1) * ringChar K ^ j)) := by
    simp [hrc, mul_comm]
  rw [hfn, isPcN_pow_mul_ringChar_pow_iff]
  exact (gold_isPcN_iff hm hk hK c).mpr ⟨hval, hc_fix, hc1⟩

/-- Over $\mathbb{F}_{2^m}$, for $0 \le j < m$, $k > 0$ with $v_2(m) \le v_2(k)$, and
$c \in \mathbb{F}_{2^{\gcd(k, m)}} \setminus \{1\}$, $F(x) = x^{2^j (2^k + 1)}$ is
$c$-$\mathrm{PcN}$. -/
theorem evenChar_isPcN_of_gold_frobenius {K : Type*} [Field K] [Finite K] {m j k : ℕ}
    (hm : 0 < m) (hK : Nat.card K = 2 ^ m) (_hj : j < m) (hk : 0 < k)
    (hval : padicValNat 2 m ≤ padicValNat 2 k) {c : K}
    (hc_fix : c ^ (2 ^ Nat.gcd k m) = c) (hc1 : c ≠ 1) :
    IsPcN K c (fun x ↦ x ^ (2 ^ j * (2 ^ k + 1))) :=
  evenChar_isPcN_of_gold_frobenius_aux hm hK hk hval hc_fix hc1

/-- Over $\mathbb{F}_{2^m}$, for $d = 2^j (2^k + 1)$ with $v_2(m) \le v_2(k)$, positive modular
inverse $d' > 0$ satisfying $d d' \equiv 1 \pmod{2^m - 1}$, and
$c \in \mathbb{F}_{2^{\gcd(k, m)}} \setminus \{1\}$, $x^{d'}$ is both $c^d$-$\mathrm{PcN}$ and
$c$-$\mathrm{PcN}$. -/
theorem isPcN_pow_inv_of_gold {K : Type*} [Field K] [Finite K] {m k j d d' : ℕ}
    (hK : Nat.card K = 2 ^ m) (hm : 0 < m) (hk : 0 < k)
    (hval : padicValNat 2 m ≤ padicValNat 2 k) (hd_eq : d = 2 ^ j * (2 ^ k + 1))
    (hd' : 0 < d') (hinv : d * d' ≡ 1 [MOD 2 ^ m - 1]) {c : K}
    (hc_fix : c ^ (2 ^ Nat.gcd k m) = c) (hc1 : c ≠ 1) :
    IsPcN K (c ^ d) (fun x ↦ x ^ d') ∧ IsPcN K c (fun x ↦ x ^ d') := by
  have hd : 0 < d := by
    rw [hd_eq]
    exact Nat.mul_pos (pow_pos (by decide : 0 < 2) j) (Nat.succ_pos _)
  have hinv_K : d * d' ≡ 1 [MOD Nat.card K - 1] := by
    rw [hK]
    exact hinv
  have h_of_sub : ∀ y : K, y ^ (2 ^ Nat.gcd k m) = y → y ≠ 1 → IsPcN K y (fun x ↦ x ^ d') := by
    intro y hy_fix hy1
    rcases eq_or_ne y 0 with rfl | hy0
    · have hpcn_d : IsPcN K 0 (fun x ↦ x ^ d) := by
        rw [hd_eq]
        exact evenChar_isPcN_of_gold_frobenius_aux hm hK hk hval hy_fix hy1
      exact (isPcN_pow_inv_iff_of_zero hd hd' hinv_K).mp hpcn_d
    · let c₀ : K := y⁻¹ ^ d
      have hc₀_ne : c₀ ≠ 0 := pow_ne_zero d (inv_ne_zero hy0)
      have hc₀_fix : c₀ ^ (2 ^ Nat.gcd k m) = c₀ := by
        dsimp only [c₀]
        rw [← pow_mul, mul_comm d, pow_mul, inv_pow, hy_fix]
      have hc₀1 : c₀ ≠ 1 := by
        intro h1
        dsimp only [c₀] at h1
        have hy_inv1 : y⁻¹ = 1 := by
          calc y⁻¹ = (y⁻¹ ^ d) ^ d' := (pow_pow_eq_self_of_modEq_one hd hd' hinv_K y⁻¹).symm
            _ = 1 ^ d' := by rw [h1]
            _ = 1 := one_pow d'
        exact hy1 (inv_eq_one.mp hy_inv1)
      have hpcn_d : IsPcN K c₀ (fun x ↦ x ^ d) := by
        rw [hd_eq]
        exact evenChar_isPcN_of_gold_frobenius_aux hm hK hk hval hc₀_fix hc₀1
      have hc₀_inv : c₀⁻¹ ^ d' = y := by
        dsimp only [c₀]
        rw [← inv_pow, inv_inv, pow_pow_eq_self_of_modEq_one hd hd' hinv_K y]
      rw [← hc₀_inv]
      exact (isPcN_pow_inv_iff_of_ne_zero hc₀_ne hd hd' hinv_K).mp hpcn_d
  have hcd_fix : (c ^ d) ^ (2 ^ Nat.gcd k m) = c ^ d := by
    rw [← pow_mul, mul_comm d, pow_mul, hc_fix]
  have hcd1 : c ^ d ≠ 1 := by
    intro h1
    have hc_eq1 : c = 1 := by
      calc c = (c ^ d) ^ d' := (pow_pow_eq_self_of_modEq_one hd hd' hinv_K c).symm
        _ = 1 ^ d' := by rw [h1]
        _ = 1 := one_pow d'
    exact hc1 hc_eq1
  exact ⟨h_of_sub (c ^ d) hcd_fix hcd1, h_of_sub c hc_fix hc1⟩

/-- Over $\mathbb{F}_{2^m}$, for $0 \le j < m$, $k > 0$ with $v_2(m) \le v_2(k)$, $d' > 0$ with
$2^j (2^k + 1) d' \equiv 1 \pmod{2^m - 1}$, and $c \in \mathbb{F}_{2^{\gcd(k, m)}} \setminus \{1\}$,
$F(x) = x^{d'}$ is $c$-$\mathrm{PcN}$. -/
theorem evenChar_isPcN_of_gold_frobenius_inv {K : Type*} [Field K] [Finite K] {m j k d' : ℕ}
    (hm : 0 < m) (hK : Nat.card K = 2 ^ m) (_hj : j < m) (hk : 0 < k)
    (hval : padicValNat 2 m ≤ padicValNat 2 k) (hd' : 0 < d')
    (hinv : 2 ^ j * (2 ^ k + 1) * d' ≡ 1 [MOD 2 ^ m - 1]) {c : K}
    (hc_fix : c ^ (2 ^ Nat.gcd k m) = c) (hc1 : c ≠ 1) :
    IsPcN K c (fun x ↦ x ^ d') :=
  (isPcN_pow_inv_of_gold hK hm hk hval rfl hd' hinv hc_fix hc1).2

/-- The sufficient exponent-and-multiplier condition of Corollary 11 for $F(x) = x^d$ to be
$c$-$\mathrm{PcN}$ over $\mathbb{F}_{2^m}$: either $d = 2^j$ ($0 \le j < m$) with $c \neq 1$, or
$d = 2^j (2^k + 1)$ or its positive modular inverse modulo $2^m - 1$ for some $0 \le j < m$ and
$k > 0$ with $v_2(m) \le v_2(k)$ and $c \in \mathbb{F}_{2^{\gcd(k, m)}} \setminus \{1\}$. -/
@[expose, nolint defsWithUnderscore]
def IsEvenCharPcNExponentCondition (K : Type*) [Field K] (m d : ℕ) (c : K) : Prop :=
  (∃ j < m, d = 2 ^ j ∧ c ≠ 1) ∨
    (∃ (j k : ℕ), j < m ∧ 0 < k ∧ padicValNat 2 m ≤ padicValNat 2 k ∧
      c ^ (2 ^ Nat.gcd k m) = c ∧ c ≠ 1 ∧
      (d = 2 ^ j * (2 ^ k + 1) ∨ (0 < d ∧ 2 ^ j * (2 ^ k + 1) * d ≡ 1 [MOD 2 ^ m - 1])))

/-- Definitional unfolding of `IsEvenCharPcNExponentCondition`. -/
theorem isEvenCharPcNExponentCondition_def (K : Type*) [Field K] (m d : ℕ) (c : K) :
    IsEvenCharPcNExponentCondition K m d c =
      ((∃ j < m, d = 2 ^ j ∧ c ≠ 1) ∨
        (∃ (j k : ℕ), j < m ∧ 0 < k ∧ padicValNat 2 m ≤ padicValNat 2 k ∧
          c ^ (2 ^ Nat.gcd k m) = c ∧ c ≠ 1 ∧
          (d = 2 ^ j * (2 ^ k + 1) ∨ (0 < d ∧ 2 ^ j * (2 ^ k + 1) * d ≡ 1 [MOD 2 ^ m - 1])))) :=
  rfl

/-- Sufficiency of the two-family exponent condition for $F(x) = x^d$ to be $c$-$\mathrm{PcN}$
over $\mathbb{F}_{2^m}$. -/
theorem evenChar_isPcN_of_condition {K : Type*} [Field K] [Finite K] {m d : ℕ}
    (hm : 0 < m) (hK : Nat.card K = 2 ^ m) {c : K}
    (hcond : IsEvenCharPcNExponentCondition K m d c) :
    IsPcN K c (fun x ↦ x ^ d) := by
  rcases hcond with ⟨j, hj, rfl, hc1⟩ | ⟨j, k, hj, hk, hval, hc_fix, hc1, hcase⟩
  · exact evenChar_isPcN_of_frobenius hm hK hj hc1
  · rcases hcase with rfl | ⟨hd_pos, hinv⟩
    · exact evenChar_isPcN_of_gold_frobenius hm hK hj hk hval hc_fix hc1
    · exact evenChar_isPcN_of_gold_frobenius_inv hm hK hj hk hval hd_pos hinv hc_fix hc1

end EvenCharFamilies

/-!
### 4. Benchmark over $\mathbb{F}_{2^6}$ and open classification conjecture
-/

section ExampleAndConjecture

private lemma padicValNat_two_eq_of_dvd_of_not_dvd {n v : ℕ} (hn : 0 < n) (hdvd : 2 ^ v ∣ n)
    (hnot : ¬ 2 ^ (v + 1) ∣ n) : padicValNat 2 n = v := by
  rw [Nat.padicValNat_def]
  rw [Nat.pow_dvd_iff_le_multiplicity (by decide) hn.ne'] at hdvd hnot
  omega

private lemma padicValNat_two_six : padicValNat 2 6 = 1 :=
  padicValNat_two_eq_of_dvd_of_not_dvd (by decide) (by decide) (by decide)

private lemma padicValNat_two_two : padicValNat 2 2 = 1 :=
  padicValNat_two_eq_of_dvd_of_not_dvd (by decide) (by decide) (by decide)

private lemma padicValNat_two_four : padicValNat 2 4 = 2 :=
  padicValNat_two_eq_of_dvd_of_not_dvd (by decide) (by decide) (by decide)

/-- Verification over $\mathbb{F}_{2^6}$ for the $17$ exponents
$d \in \{1, 2, 4, 8, 10, 13, 16, 17, 19, 20, 26, 32, 34, 38, 40, 41, 52\}$: $F(x) = x^d$ is
$c$-$\mathrm{PcN}$ whenever $c \neq 1$ (for $d \in \{1, 2, 4, 8, 16, 32\}$) or
$c \in \mathbb{F}_4 \setminus \{1\}$ (for the remaining $11$ exponents). -/
theorem evenChar_example_m6 {K : Type*} [Field K] [Finite K] (hK : Nat.card K = 2 ^ 6)
    {d : ℕ}
    (hd : d ∈ ({1, 2, 4, 8, 10, 13, 16, 17, 19, 20, 26, 32, 34, 38, 40, 41, 52} : Set ℕ))
    {c : K}
    (hc : if d ∈ ({1, 2, 4, 8, 16, 32} : Set ℕ) then c ≠ 1 else c ^ 4 = c ∧ c ≠ 1) :
    IsPcN K c (fun x ↦ x ^ d) := by
  refine evenChar_isPcN_of_condition (by decide : 0 < 6) hK ?_
  have hv6 : padicValNat 2 6 = 1 := padicValNat_two_six
  have hv2 : padicValNat 2 2 = 1 := padicValNat_two_two
  have hv4 : padicValNat 2 4 = 2 := padicValNat_two_four
  have hg2 : Nat.gcd 2 6 = 2 := by decide
  have hg4 : Nat.gcd 4 6 = 2 := by decide
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd hc
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  · left; exact ⟨0, by decide, by decide, by simpa using hc⟩
  · left; exact ⟨1, by decide, by decide, by simpa using hc⟩
  · left; exact ⟨2, by decide, by decide, by simpa using hc⟩
  · left; exact ⟨3, by decide, by decide, by simpa using hc⟩
  · obtain ⟨hc4, hc1⟩ := by simpa using hc
    right
    exact ⟨1, 2, by decide, by decide, by omega, by simpa [hg2] using hc4, hc1, Or.inl (by decide)⟩
  · obtain ⟨hc4, hc1⟩ := by simpa using hc
    right
    exact ⟨1, 4, by decide, by decide, by omega, by simpa [hg4] using hc4, hc1,
      Or.inr ⟨by decide, by decide⟩⟩
  · left; exact ⟨4, by decide, by decide, by simpa using hc⟩
  · obtain ⟨hc4, hc1⟩ := by simpa using hc
    right
    exact ⟨0, 4, by decide, by decide, by omega, by simpa [hg4] using hc4, hc1, Or.inl (by decide)⟩
  · obtain ⟨hc4, hc1⟩ := by simpa using hc
    right
    exact ⟨1, 2, by decide, by decide, by omega, by simpa [hg2] using hc4, hc1,
      Or.inr ⟨by decide, by decide⟩⟩
  · obtain ⟨hc4, hc1⟩ := by simpa using hc
    right
    exact ⟨2, 2, by decide, by decide, by omega, by simpa [hg2] using hc4, hc1, Or.inl (by decide)⟩
  · obtain ⟨hc4, hc1⟩ := by simpa using hc
    right
    exact ⟨0, 4, by decide, by decide, by omega, by simpa [hg4] using hc4, hc1,
      Or.inr ⟨by decide, by decide⟩⟩
  · left; exact ⟨5, by decide, by decide, by simpa using hc⟩
  · obtain ⟨hc4, hc1⟩ := by simpa using hc
    right
    exact ⟨1, 4, by decide, by decide, by omega, by simpa [hg4] using hc4, hc1, Or.inl (by decide)⟩
  · obtain ⟨hc4, hc1⟩ := by simpa using hc
    right
    exact ⟨0, 2, by decide, by decide, by omega, by simpa [hg2] using hc4, hc1,
      Or.inr ⟨by decide, by decide⟩⟩
  · obtain ⟨hc4, hc1⟩ := by simpa using hc
    right
    exact ⟨3, 2, by decide, by decide, by omega, by simpa [hg2] using hc4, hc1, Or.inl (by decide)⟩
  · obtain ⟨hc4, hc1⟩ := by simpa using hc
    right
    exact ⟨2, 2, by decide, by decide, by omega, by simpa [hg2] using hc4, hc1,
      Or.inr ⟨by decide, by decide⟩⟩
  · obtain ⟨hc4, hc1⟩ := by simpa using hc
    right
    exact ⟨3, 2, by decide, by decide, by omega, by simpa [hg2] using hc4, hc1,
      Or.inr ⟨by decide, by decide⟩⟩

/-- **Wang–Zheng $\mathrm{PcN}$ monomial conjecture over $\mathbb{F}_{2^m}$** (Conjecture 13 of
Wang and Zheng, *Several classes of PcN power functions over finite fields*, `arXiv:2104.12942v1`,
2021): for every finite field $K$ of order $2^m$ ($m > 0$), exponent $0 < d < 2^m$, and
$c \in K$, $F(x) = x^d$ is $c$-$\mathrm{PcN}$ over $K$ if and only if either $d = 2^j$
($0 \le j < m$) with $c \neq 1$, or $d = 2^j (2^k + 1)$ or its multiplicative inverse modulo
$2^m - 1$ for some $0 \le j < m$ and $k > 0$ with $v_2(m) \le v_2(k)$ and
$c \in \mathbb{F}_{2^{\gcd(k, m)}} \setminus \{1\}$. -/
@[expose, nolint defsWithUnderscore]
def EvenCharPcNConjecture.{u} : Prop :=
  ∀ (K : Type u) [Field K] [Finite K] (m d : ℕ) (c : K),
    0 < m → Nat.card K = 2 ^ m → 0 < d → d < 2 ^ m →
    (IsPcN K c (fun x ↦ x ^ d) ↔ IsEvenCharPcNExponentCondition K m d c)

/-- Definitional unfolding of `EvenCharPcNConjecture`. -/
theorem evenCharPcNConjecture_def.{u} :
    EvenCharPcNConjecture.{u} =
      ∀ (K : Type u) [Field K] [Finite K] (m d : ℕ) (c : K),
        0 < m → Nat.card K = 2 ^ m → 0 < d → d < 2 ^ m →
        (IsPcN K c (fun x ↦ x ^ d) ↔ IsEvenCharPcNExponentCondition K m d c) :=
  rfl

/-- Unconditional sufficiency direction of `EvenCharPcNConjecture`: any pair $(d, c)$ satisfying
`IsEvenCharPcNExponentCondition` yields a $c$-$\mathrm{PcN}$ monomial $F(x) = x^d$ over
$\mathbb{F}_{2^m}$. -/
theorem evenChar_isPcN_of_conjecture_rhs {K : Type*} [Field K] [Finite K] {m d : ℕ}
    (hm : 0 < m) (hK : Nat.card K = 2 ^ m) {c : K}
    (hcond : IsEvenCharPcNExponentCondition K m d c) :
    IsPcN K c (fun x ↦ x ^ d) :=
  evenChar_isPcN_of_condition hm hK hcond

end ExampleAndConjecture

end Papers.arxiv_2104_12942
