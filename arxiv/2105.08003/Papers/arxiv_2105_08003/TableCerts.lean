module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Winterhof, Zibi Xiao, "Binary
   Sequences Derived From Differences of Consecutive Primitive Roots", arXiv:2105.08003,
   https://arxiv.org/abs/2105.08003, DOI: https://doi.org/10.1109/tit.2021.3088143. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08003.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Verified Kernel Certificates for Primality, Orders, and Primitive-Root Periods

This module implements verified, structurally recursive boolean and natural-number evaluators
used to certify the numeric entries in Section 4 Tables 1 and 2 of Winterhof and Xiao's paper
(`main.tex`, `arXiv:2105.08003`):

* Fuel-bounded modular exponentiation (`modPowFuel`, `modPow`).
* Trial-division binary-tree primality certificates (`noOddDivTree`, `isPrimeCert`) and
  single-factor Pocklington primality (`prime_of_pocklington`).
* Smallest prime divisor certificates (`checkRangeTree`, `minFac_two_pow_sub_one_eq`,
  `minFac_eq_of_eq_mul_prime`, `not_mersenne_prime_of_cert`).
* Prime-power factorization certificates for `Nat.totient`, `orderOf (2 : ZMod T)`,
  `primRootPeriod p`, `primRootDensity p`, and non-constancy of `primRootDiffSeq p`
  (`exists_primRootDiffSeq_ne_of_cert`).
* Backtracking totient enumeration (`allCandPrimesTree`, `totientBacktrack`,
  `le_limit_of_totient_cert`) certifying that a prime `p` is maximal with `primRootPeriod p = T`.

All proofs in this module hold under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2105.08003`), §4 (lines 358–401).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_08003

open Finset

/-! ### 1. Modular exponentiation, primality, and Pocklington certificates -/

/-- Fuel-bounded modular exponentiation `a ^ e % m` by repeated squaring. -/
@[expose] def modPowFuel (a e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e == 0 then 1 % m
    else
      let half := modPowFuel ((a * a) % m) (e / 2) m fuel
      if e % 2 == 0 then half else (half * a) % m

/-- Modular exponentiation `a ^ e % m` with fuel `200` (for exponents `< 2 ^ 200`). -/
@[expose] def modPow (a e m : ℕ) : ℕ :=
  modPowFuel a e m 200

theorem modPowFuel_eq (a e m fuel : ℕ) (he : e < 2 ^ fuel) :
    modPowFuel a e m fuel = a ^ e % m := by
  induction fuel generalizing a e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [modPowFuel]
  | succ fuel ih =>
    unfold modPowFuel
    by_cases he0 : e = 0
    · subst he0
      simp
    · have he_beq : (e == 0) = false := beq_false_of_ne he0
      have hdiv : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ'] at he
        omega
      have ih_half := ih ((a * a) % m) (e / 2) hdiv
      have hsq : (a * a % m) ^ (e / 2) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      simp only [he_beq, Bool.false_eq_true, ↓reduceIte]
      by_cases hpar : e % 2 = 0
      · have hpar_beq : (e % 2 == 0) = true := beq_iff_eq.mpr hpar
        simp only [hpar_beq, ↓reduceIte]
        rw [ih_half, hsq, show 2 * (e / 2) = e by omega]
      · have hpar_beq : (e % 2 == 0) = false := beq_false_of_ne hpar
        simp only [hpar_beq, Bool.false_eq_true, ↓reduceIte]
        rw [ih_half, hsq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ,
          show 2 * (e / 2) + 1 = e by omega]

theorem modPow_eq {a e m : ℕ} (he : e < 2 ^ 200) :
    modPow a e m = a ^ e % m :=
  modPowFuel_eq a e m 200 he

/-- Structurally recursive Euclidean GCD evaluator for kernel `rfl` certificates. -/
@[expose] def gcdFuel (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 => if b == 0 then a else gcdFuel b (a % b) fuel

theorem gcd_eq_one_of_gcdFuel {a b fuel : ℕ} (h : gcdFuel a b fuel = 1) :
    Nat.gcd a b = 1 := by
  induction fuel generalizing a b with
  | zero => simp [gcdFuel] at h
  | succ fuel ih =>
    unfold gcdFuel at h
    by_cases hb : b = 0
    · have hb_beq : (b == 0) = true := beq_iff_eq.mpr hb
      simp only [hb_beq, ↓reduceIte] at h
      subst hb h
      simp
    · have hb_beq : (b == 0) = false := beq_false_of_ne hb
      simp only [hb_beq, Bool.false_eq_true, ↓reduceIte] at h
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      exact ih h

theorem zmod_pow_eq_one_of_modPow {a e m : ℕ} (hm : 2 ≤ m) (he : e < 2 ^ 200)
    (h : modPow a e m = 1) : (a : ZMod m) ^ e = 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [modPow_eq he] at h
  apply ZMod.val_injective
  have h1 : (1 : ZMod m) = ((1 : ℕ) : ZMod m) := Nat.cast_one.symm
  rw [← Nat.cast_pow, ZMod.val_natCast, h, h1, ZMod.val_natCast,
    show 1 % m = 1 from Nat.mod_eq_of_lt (by omega)]

theorem zmod_pow_ne_one_of_modPow {a e m : ℕ} (hm : 2 ≤ m) (he : e < 2 ^ 200)
    (h : modPow a e m ≠ 1) : (a : ZMod m) ^ e ≠ 1 := by
  intro heq
  apply h
  rw [modPow_eq he]
  have h1 : (1 : ZMod m) = ((1 : ℕ) : ZMod m) := Nat.cast_one.symm
  have hval := congrArg ZMod.val heq
  rw [← Nat.cast_pow, ZMod.val_natCast, h1, ZMod.val_natCast,
    show 1 % m = 1 from Nat.mod_eq_of_lt (by omega)] at hval
  exact hval

theorem dvd_two_pow_sub_one_of_modPow {T q : ℕ} (hT : T < 2 ^ 200)
    (h : modPow 2 T q = 1) : q ∣ 2 ^ T - 1 := by
  rw [modPow_eq hT] at h
  have hdiv := (Nat.div_add_mod (2 ^ T) q).symm
  rw [h] at hdiv
  have hge : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  exact ⟨2 ^ T / q, by omega⟩

/-- Exact value of `Nat.log 2 (2 ^ T - 1)` for `0 < T`. -/
theorem natLog_two_pow_sub_one {T : ℕ} (hT : 0 < T) :
    Nat.log 2 (2 ^ T - 1) = T - 1 := by
  have hpow : 2 ^ T = 2 * 2 ^ (T - 1) := by
    conv_lhs => rw [show T = (T - 1) + 1 by omega, pow_succ']
  have hge : 1 ≤ 2 ^ (T - 1) := Nat.one_le_two_pow
  have h1 : 2 ^ (T - 1) ≤ 2 ^ T - 1 := by omega
  have hne0 : 2 ^ T - 1 ≠ 0 := by omega
  have h2 : 2 ^ T - 1 < 2 ^ T := by omega
  have ha := Nat.le_log_of_pow_le (by norm_num) h1
  have hb := Nat.log_lt_of_lt_pow hne0 h2
  omega

/-- Binary tree search verifying no odd integer `2 * k + 1` (`lo ≤ k < lo + 2 ^ depth`)
with `(2 * k + 1) ^ 2 ≤ n` divides `n`. -/
@[expose] def noOddDivTree (n : ℕ) : ℕ → ℕ → Bool
  | 0, lo =>
    let d := 2 * lo + 1
    if n < d * d then true else n % d != 0
  | depth + 1, lo =>
    let d := 2 * lo + 1
    if n < d * d then true
    else noOddDivTree n depth lo && noOddDivTree n depth (lo + 2 ^ depth)

/-- Boolean trial-division primality certificate up to odd index `1 + 2 ^ depth`. -/
@[expose] def isPrimeCert (depth n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else noOddDivTree n depth 1

private lemma noOddDivTree_true {n depth lo : ℕ}
    (h : noOddDivTree n depth lo = true) {k : ℕ}
    (hk1 : lo ≤ k) (hk2 : k < lo + 2 ^ depth) (hsq : (2 * k + 1) ^ 2 ≤ n) :
    ¬ (2 * k + 1 ∣ n) := by
  induction depth generalizing lo with
  | zero =>
    unfold noOddDivTree at h
    have hkeq : k = lo := by omega
    subst hkeq
    have hge : ¬ (n < (2 * k + 1) * (2 * k + 1)) := by nlinarith
    simp only [hge, ↓reduceIte, bne_iff_ne, ne_eq] at h
    exact fun hdvd ↦ h (Nat.dvd_iff_mod_eq_zero.mp hdvd)
  | succ depth ih =>
    unfold noOddDivTree at h
    have hge : ¬ (n < (2 * lo + 1) * (2 * lo + 1)) := by
      have : (2 * lo + 1) * (2 * lo + 1) ≤ (2 * k + 1) ^ 2 := by nlinarith
      omega
    simp only [hge, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hsplit : k < lo + 2 ^ depth
    · exact ih h.1 hk1 hsplit
    · have hk_hi : k < (lo + 2 ^ depth) + 2 ^ depth := by
        rw [Nat.pow_succ'] at hk2
        omega
      exact ih h.2 (by omega) hk_hi

private lemma noOddDivTree_false_imp {n depth lo : ℕ} (hlo : 1 ≤ lo)
    (h : noOddDivTree n depth lo = false) :
    ∃ k, lo ≤ k ∧ 2 * k + 1 ∣ n ∧ (2 * k + 1) ^ 2 ≤ n := by
  induction depth generalizing lo with
  | zero =>
    unfold noOddDivTree at h
    by_cases hlt : n < (2 * lo + 1) * (2 * lo + 1)
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte] at h
      have hmod : n % (2 * lo + 1) = 0 := by
        by_cases hm : n % (2 * lo + 1) = 0
        · exact hm
        · have : (n % (2 * lo + 1) != 0) = true := bne_iff_ne.mpr hm
          rw [this] at h
          cases h
      exact ⟨lo, le_rfl, Nat.dvd_of_mod_eq_zero hmod, by nlinarith⟩
  | succ depth ih =>
    unfold noOddDivTree at h
    by_cases hlt : n < (2 * lo + 1) * (2 * lo + 1)
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte, Bool.and_eq_false_iff] at h
      rcases h with h1 | h2
      · exact ih hlo h1
      · obtain ⟨k, hk1, hkdvd, hksq⟩ := ih (Nat.le_add_right_of_le hlo) h2
        exact ⟨k, le_trans (Nat.le_add_right lo (2 ^ depth)) hk1, hkdvd, hksq⟩

theorem prime_of_isPrimeCert {depth n : ℕ} (h : isPrimeCert depth n = true)
    (hbound : n < (2 * (1 + 2 ^ depth) + 1) ^ 2) : n.Prime := by
  unfold isPrimeCert at h
  by_cases hn2 : n < 2
  · simp [hn2] at h
  · by_cases hneq : n = 2
    · exact hneq ▸ Nat.prime_two
    · by_cases hpar : n % 2 = 0
      · have hneq_b : (n == 2) = false := beq_false_of_ne hneq
        have hpar_b : (n % 2 == 0) = true := beq_iff_eq.mpr hpar
        simp [hn2, hneq_b, hpar_b] at h
      · have hneq_b : (n == 2) = false := beq_false_of_ne hneq
        have hpar_b : (n % 2 == 0) = false := beq_false_of_ne hpar
        simp only [hn2, ↓reduceIte, hneq_b, Bool.false_eq_true, hpar_b] at h
        by_contra hnot
        set r := n.minFac
        have hr_prime : r.Prime := Nat.minFac_prime (by omega)
        have hr_dvd : r ∣ n := Nat.minFac_dvd n
        have hr_sq : r ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
        have hr_ne2 : r ≠ 2 := fun h2 ↦ hpar (Nat.dvd_iff_mod_eq_zero.mp (h2 ▸ hr_dvd))
        obtain ⟨k, hk_eq⟩ := hr_prime.odd_of_ne_two hr_ne2
        have hk_ge1 : 1 ≤ k := by have := hr_prime.two_le; omega
        have hsq_lt : (2 * k + 1) ^ 2 < (2 * (1 + 2 ^ depth) + 1) ^ 2 := by
          rw [← hk_eq]
          exact lt_of_le_of_lt hr_sq hbound
        have hk_lt : k < 1 + 2 ^ depth := by
          by_contra hle
          push Not at hle
          have : (2 * (1 + 2 ^ depth) + 1) ^ 2 ≤ (2 * k + 1) ^ 2 :=
            Nat.pow_le_pow_left (by omega) 2
          omega
        exact noOddDivTree_true h hk_ge1 hk_lt (hk_eq ▸ hr_sq) (hk_eq ▸ hr_dvd)

theorem isPrimeCert_of_prime {depth n : ℕ} (hn : n.Prime) : isPrimeCert depth n = true := by
  by_contra hfalse
  have hf : isPrimeCert depth n = false := Bool.eq_false_iff.mpr hfalse
  unfold isPrimeCert at hf
  have hn2 : ¬ (n < 2) := by have := hn.two_le; omega
  by_cases hneq : n = 2
  · subst hneq
    simp at hf
  · have hpar : n % 2 ≠ 0 := fun h0 ↦
      hneq ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hn).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hneq_b : (n == 2) = false := beq_false_of_ne hneq
    have hpar_b : (n % 2 == 0) = false := beq_false_of_ne hpar
    simp only [hn2, ↓reduceIte, hneq_b, Bool.false_eq_true, hpar_b] at hf
    obtain ⟨k, hk1, hkdvd, hksq⟩ := noOddDivTree_false_imp le_rfl hf
    have hd_lt : 2 * k + 1 < n := by nlinarith
    exact absurd ((hn.eq_one_or_self_of_dvd (2 * k + 1) hkdvd).resolve_left (by omega))
      (by omega)

theorem not_prime_of_isPrimeCert_eq_false {depth n : ℕ} (h : isPrimeCert depth n = false) :
    ¬ n.Prime :=
  fun hp ↦ absurd (isPrimeCert_of_prime hp) (by rw [h]; decide)

theorem prime_of_pocklington {n q a : ℕ} (hn : 2 ≤ n) (hq_prime : q.Prime)
    (hq_dvd : q ∣ n - 1) (hsq : n < (q + 1) ^ 2) (he : n - 1 < 2 ^ 200)
    (h1 : modPow a (n - 1) n = 1) (h2 : 1 < modPow a ((n - 1) / q) n)
    (h3 : Nat.gcd (modPow a ((n - 1) / q) n - 1) n = 1) : n.Prime := by
  by_contra hnot
  set r := n.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ n := Nat.minFac_dvd n
  have hr_sq : r ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  have : Fact r.Prime := ⟨hr_prime⟩
  have hmod1 : (a : ZMod r) ^ (n - 1) = 1 := by
    have h1' := zmod_pow_eq_one_of_modPow hn he h1
    have hmapped := congrArg (ZMod.castHom hr_dvd (ZMod r)) h1'
    simpa [map_pow, map_natCast, map_one] using hmapped
  have ha_ne0 : (a : ZMod r) ≠ 0 := by
    intro ha0
    have hn1_pos : n - 1 ≠ 0 := by
      have := hq_prime.two_le
      have := Nat.le_of_dvd (by omega) hq_dvd
      omega
    rw [ha0, zero_pow hn1_pos] at hmod1
    exact zero_ne_one hmod1
  have hpow_ne1 : (a : ZMod r) ^ ((n - 1) / q) ≠ 1 := by
    intro hp1
    have hdiv_lt : (n - 1) / q < 2 ^ 200 := lt_of_le_of_lt (Nat.div_le_self _ _) he
    rw [modPow_eq hdiv_lt] at h2 h3
    set m := a ^ ((n - 1) / q) % n
    have hrm : r ∣ m - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hcast_m : (m : ZMod r) = (a : ZMod r) ^ ((n - 1) / q) := by
        have hm_eq : a ^ ((n - 1) / q) = n * (a ^ ((n - 1) / q) / n) + m :=
          (Nat.div_add_mod _ _).symm
        have hrn : (n : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff n r).mpr hr_dvd
        have h1' : ((a ^ ((n - 1) / q) : ℕ) : ZMod r) = (m : ZMod r) := by
          conv_lhs => rw [hm_eq]
          simp [hrn]
        simpa using h1'.symm
      rw [Nat.cast_sub (by omega), hcast_m, hp1, Nat.cast_one, sub_self]
    have hrgcd : r ∣ Nat.gcd (m - 1) n := Nat.dvd_gcd hrm hr_dvd
    rw [h3, Nat.dvd_one] at hrgcd
    exact absurd hrgcd hr_prime.ne_one
  set d := orderOf (a : ZMod r)
  have hd_dvd : d ∣ n - 1 := orderOf_dvd_of_pow_eq_one hmod1
  have hd_ndvd : ¬ d ∣ (n - 1) / q := fun hdiv ↦ hpow_ne1 (orderOf_dvd_iff_pow_eq_one.mp hdiv)
  have hq_dvd_d : q ∣ d := by
    by_contra hqnd
    have hcop : Nat.Coprime d q := (hq_prime.coprime_iff_not_dvd.mpr hqnd).symm
    obtain ⟨k, hk⟩ := hq_dvd
    have hk_eq : (n - 1) / q = k := by
      rw [hk, Nat.mul_div_cancel_left _ hq_prime.pos]
    rw [hk] at hd_dvd
    exact hd_ndvd (hk_eq ▸ hcop.dvd_of_dvd_mul_left hd_dvd)
  have hd_dvd_r : d ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  have hr2 : 2 ≤ r := hr_prime.two_le
  have hle_sub : q ≤ r - 1 := Nat.le_of_dvd (by omega) (hq_dvd_d.trans hd_dvd_r)
  have hr_ge : q + 1 ≤ r := by omega
  nlinarith [hr_sq, hsq]

/-! ### 2. Smallest prime divisor and factorization certificates -/

/-- Binary tree search checking `n % (step * k + 1) ≠ 0` for
`lo ≤ k < min limit (lo + 2 ^ depth)`. -/
@[expose] def checkRangeTree (n step limit : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if limit ≤ lo then true else n % (step * lo + 1) != 0
  | depth + 1, lo =>
    if limit ≤ lo then true
    else checkRangeTree n step limit depth lo &&
      checkRangeTree n step limit depth (lo + 2 ^ depth)

private lemma checkRangeTree_true {n step limit depth lo : ℕ}
    (h : checkRangeTree n step limit depth lo = true) {k : ℕ}
    (hk1 : lo ≤ k) (hk2 : k < lo + 2 ^ depth) (hk3 : k < limit) :
    ¬ (step * k + 1 ∣ n) := by
  induction depth generalizing lo with
  | zero =>
    unfold checkRangeTree at h
    have hkeq : k = lo := by omega
    subst hkeq
    have hlt : ¬ (limit ≤ k) := by omega
    simp only [hlt, ↓reduceIte, bne_iff_ne, ne_eq] at h
    exact fun hdvd ↦ h (Nat.dvd_iff_mod_eq_zero.mp hdvd)
  | succ depth ih =>
    unfold checkRangeTree at h
    have hlt : ¬ (limit ≤ lo) := by omega
    simp only [hlt, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hsplit : k < lo + 2 ^ depth
    · exact ih h.1 hk1 hsplit
    · have hk_hi : k < (lo + 2 ^ depth) + 2 ^ depth := by
        rw [Nat.pow_succ'] at hk2
        omega
      exact ih h.2 (by omega) hk_hi

theorem minFac_two_pow_sub_one_eq {T q kq depth : ℕ} (hT : T.Prime) (hT2 : 2 < T)
    (hq_prime : q.Prime) (hq_dvd : q ∣ 2 ^ T - 1) (hq_eq : q = 2 * T * kq + 1)
    (htree : checkRangeTree (2 ^ T - 1) (2 * T) kq depth 1 = true)
    (hcov : kq ≤ 1 + 2 ^ depth) :
    (2 ^ T - 1).minFac = q := by
  have hM_gt1 : 1 < 2 ^ T - 1 := by
    have : 2 ^ 3 ≤ 2 ^ T := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  set r := (2 ^ T - 1).minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ 2 ^ T - 1 := Nat.minFac_dvd (2 ^ T - 1)
  have hr_le : r ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd
  have hT_odd : Odd T := hT.odd_of_ne_two (by omega)
  have hq_le : q ≤ r := by
    by_contra hlt
    push Not at hlt
    have hr_ne2 : r ≠ 2 := by
      intro hr2
      have h2dvd : 2 ∣ 2 ^ T - 1 := hr2 ▸ hr_dvd
      have hge1 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
      have heven : 2 ∣ 2 ^ T := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ 1 := by
        have := Nat.dvd_sub heven h2dvd
        rwa [Nat.sub_sub_self hge1] at this
      omega
    have hr_odd : Odd r := hr_prime.odd_of_ne_two hr_ne2
    have : Fact r.Prime := ⟨hr_prime⟩
    have hpow : (2 : ZMod r) ^ T = 1 := by
      have h1 : 2 ^ T ≡ 1 [MOD r] := by
        rw [Nat.ModEq]
        have h2T : 2 ^ T = (2 ^ T - 1) + 1 :=
          (Nat.sub_add_cancel (Nat.one_le_two_pow (n := T))).symm
        have hr2 : 2 ≤ r := hr_prime.two_le
        rw [h2T, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hr_dvd, zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      simpa using (ZMod.natCast_eq_natCast_iff _ _ r).mpr h1
    have h2ne1 : (2 : ZMod r) ≠ 1 := by
      intro h21
      have h10 : ((1 : ℕ) : ZMod r) = 0 := calc
        ((1 : ℕ) : ZMod r) = (2 : ZMod r) - 1 := by norm_num
        _ = 1 - 1 := by rw [h21]
        _ = 0 := sub_self 1
      have hrdvd1 : r ∣ 1 := (ZMod.natCast_eq_zero_iff 1 r).mp h10
      have hle1 : r ≤ 1 := Nat.le_of_dvd one_pos hrdvd1
      have hr2 : 2 ≤ r := hr_prime.two_le
      omega
    have h2ne0 : (2 : ZMod r) ≠ 0 := by
      intro h20
      have hrdvd2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h20)
      exact hr_ne2 ((Nat.prime_dvd_prime_iff_eq hr_prime Nat.prime_two).mp hrdvd2)
    have hord_ne1 : orderOf (2 : ZMod r) ≠ 1 := by
      intro ho1
      rw [orderOf_eq_one_iff] at ho1
      exact h2ne1 ho1
    have hord_eq_T : orderOf (2 : ZMod r) = T :=
      (hT.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow)).resolve_left hord_ne1
    have hT_dvd_r : T ∣ r - 1 := by
      rw [← hord_eq_T]
      exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne0)
    have h2_dvd_r : 2 ∣ r - 1 := by
      obtain ⟨m, hm⟩ := hr_odd
      exact ⟨m, by omega⟩
    obtain ⟨k, hk⟩ := (Nat.coprime_two_left.mpr hT_odd).mul_dvd_of_dvd_of_dvd h2_dvd_r hT_dvd_r
    have hr3 : 3 ≤ r := by
      have := hr_prime.two_le
      omega
    have hr_eq : r = 2 * T * k + 1 := by omega
    have hk_ge1 : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk0', mul_zero, zero_add] at hr_eq
      omega
    have hk_lt : k < kq := by
      rw [hr_eq, hq_eq] at hlt
      nlinarith [hlt]
    exact checkRangeTree_true htree hk_ge1 (by omega) hk_lt (hr_eq ▸ hr_dvd)
  exact le_antisymm hr_le hq_le

theorem minFac_eq_of_eq_mul_prime {n q rem : ℕ} (hn : n = q * rem) (hq : q.Prime)
    (hrem : rem.Prime) (hle : q ≤ rem) : n.minFac = q := by
  have hn1 : 1 < n := by
    have := hq.two_le
    have := hrem.two_le
    nlinarith
  set r := n.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ n := Nat.minFac_dvd n
  have hr_le : r ≤ q := Nat.minFac_le_of_dvd hq.two_le (hn ▸ dvd_mul_right q rem)
  have hq_le : q ≤ r := by
    rw [hn] at hr_dvd
    rcases hr_prime.dvd_mul.mp hr_dvd with hrq | hrrem
    · exact ((Nat.prime_dvd_prime_iff_eq hr_prime hq).mp hrq) ▸ le_rfl
    · exact hle.trans ((Nat.prime_dvd_prime_iff_eq hr_prime hrem).mp hrrem ▸ le_rfl)
  exact le_antisymm hr_le hq_le

/-- Product `∏ (q ^ e)` of a prime-power list `[(q₁, e₁), ...]`. -/
@[expose] def prodFacs : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * prodFacs rest

/-- Checks that every `(q, e)` in `facs` has prime `q < 67158025` and `0 < e`. -/
@[expose] def allPrimesFacs : List (ℕ × ℕ) → Bool
  | [] => true
  | (q, e) :: rest =>
    (if q < 67158025 then isPrimeCert 12 q else false) && (e != 0) && allPrimesFacs rest

/-- Checks that first coordinates in a prime-power list are pairwise distinct. -/
@[expose] def allNodupBool : List (ℕ × ℕ) → Bool
  | [] => true
  | (q, _) :: rest => !(rest.any (fun x ↦ x.1 == q)) && allNodupBool rest

/-- Euler totient formula `∏ (q - 1) * q ^ (e - 1)` for a factorization list. -/
@[expose] def totientFacs : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => (q - 1) * q ^ (e - 1) * totientFacs rest

private lemma mem_facs_prop {facs : List (ℕ × ℕ)} (hp : allPrimesFacs facs = true)
    {x : ℕ × ℕ} (hx : x ∈ facs) : x.1.Prime ∧ 0 < x.2 := by
  induction facs with
  | nil => simp at hx
  | cons hd tl ih =>
    unfold allPrimesFacs at hp
    simp only [Bool.and_eq_true] at hp
    rcases hp with ⟨⟨hp_q, hp_e⟩, hp_tl⟩
    rw [List.mem_cons] at hx
    rcases hx with rfl | htl
    · refine ⟨?_, ?_⟩
      · by_cases hlt : x.1 < 67158025
        · simp only [hlt, ↓reduceIte] at hp_q
          exact prime_of_isPrimeCert hp_q (by norm_num [hlt])
        · simp [hlt] at hp_q
      · simp only [bne_iff_ne, ne_eq] at hp_e
        omega
    · exact ih hp_tl htl

private lemma mem_facs_dvd_prod {facs : List (ℕ × ℕ)} (hp : allPrimesFacs facs = true)
    {x : ℕ × ℕ} (hx : x ∈ facs) : x.1 ∣ prodFacs facs := by
  induction facs with
  | nil => simp at hx
  | cons hd tl ih =>
    unfold allPrimesFacs at hp
    simp only [Bool.and_eq_true] at hp
    unfold prodFacs
    rw [List.mem_cons] at hx
    rcases hx with rfl | htl
    · have he : 0 < x.2 := by
        simp only [bne_iff_ne, ne_eq] at hp
        omega
      exact dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _
    · exact dvd_mul_of_dvd_right (ih hp.2 htl) _

private lemma prodFacs_pos {facs : List (ℕ × ℕ)} (hp : allPrimesFacs facs = true) :
    0 < prodFacs facs := by
  induction facs with
  | nil => simp [prodFacs]
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩
    have hhd := mem_facs_prop hp List.mem_cons_self
    unfold allPrimesFacs at hp
    simp only [Bool.and_eq_true] at hp
    unfold prodFacs
    exact Nat.mul_pos (Nat.pow_pos hhd.1.pos) (ih hp.2)

theorem prime_dvd_mem_of_prodFacs {facs : List (ℕ × ℕ)} (hp : allPrimesFacs facs = true)
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ prodFacs facs) :
    ∃ e : ℕ, (r, e) ∈ facs := by
  induction facs with
  | nil =>
    unfold prodFacs at hdvd
    rw [Nat.dvd_one] at hdvd
    exact absurd hdvd hr.ne_one
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩
    have hq_prime : q.Prime := (mem_facs_prop hp List.mem_cons_self).1
    unfold allPrimesFacs at hp
    simp only [Bool.and_eq_true] at hp
    unfold prodFacs at hdvd
    rcases hr.dvd_mul.mp hdvd with hq | htl
    · have hqr : r ∣ q := hr.dvd_of_dvd_pow hq
      have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq_prime).mp hqr
      exact ⟨e, hrq ▸ List.mem_cons_self⟩
    · obtain ⟨e', he'⟩ := ih hp.2 htl
      exact ⟨e', List.mem_cons_of_mem _ he'⟩

theorem totient_eq_of_prodFacs {facs : List (ℕ × ℕ)} (hp : allPrimesFacs facs = true)
    (hnd : allNodupBool facs = true) :
    Nat.totient (prodFacs facs) = totientFacs facs := by
  induction facs with
  | nil => simp [prodFacs, totientFacs]
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩
    have hhd := mem_facs_prop hp List.mem_cons_self
    unfold allPrimesFacs at hp
    unfold allNodupBool at hnd
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hp hnd
    have hndvd : ¬ q ∣ prodFacs tl := by
      intro hdvd
      obtain ⟨e', he'⟩ := prime_dvd_mem_of_prodFacs hp.2 hhd.1 hdvd
      exact hnd.1 _ he' rfl
    have hcop : Nat.Coprime (q ^ e) (prodFacs tl) :=
      (hhd.1.coprime_iff_not_dvd.mpr hndvd).pow_left e
    unfold prodFacs totientFacs
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hhd.1 hhd.2,
      ih hp.2 hnd.2, mul_comm (q ^ (e - 1)) (q - 1)]

theorem orderOf_two_eq_of_cert {T ord : ℕ} (ordFacs : List (ℕ × ℕ)) (hT2 : 2 ≤ T)
    (hfac : ord = prodFacs ordFacs) (hp : allPrimesFacs ordFacs = true)
    (hord_lt : ord < 2 ^ 200) (hpow : modPow 2 ord T = 1)
    (hdivs : ordFacs.all (fun x ↦ modPow 2 (ord / x.1) T != 1) = true) :
    orderOf (2 : ZMod T) = ord := by
  refine orderOf_eq_of_pow_and_pow_div_prime (zmod_pow_eq_one_of_modPow hT2 hord_lt hpow)
    fun q hq hqdvd ↦ ?_
  rw [hfac] at hqdvd
  obtain ⟨e, he⟩ := prime_dvd_mem_of_prodFacs hp hq hqdvd
  rw [List.all_eq_true] at hdivs
  have hne : modPow 2 (ord / q) T ≠ 1 := by
    have h1 := hdivs (q, e) he
    simpa [bne_iff_ne] using h1
  exact zmod_pow_ne_one_of_modPow hT2 (lt_of_le_of_lt (Nat.div_le_self _ _) hord_lt) hne

theorem primRootPeriod_eq_of_cert {p T : ℕ} (facs : List (ℕ × ℕ))
    (hsub : p - 1 = prodFacs facs) (hp : allPrimesFacs facs = true)
    (hnd : allNodupBool facs = true) (hT : T = totientFacs facs - 1) :
    primRootPeriod p = T := by
  rw [primRootPeriod_def, hsub, totient_eq_of_prodFacs hp hnd, hT]

theorem primRootDensity_eq_of_cert {p tot : ℕ} (facs : List (ℕ × ℕ))
    (hsub : p - 1 = prodFacs facs) (hp : allPrimesFacs facs = true)
    (hnd : allNodupBool facs = true) (htot : tot = totientFacs facs) :
    primRootDensity p = (tot : ℝ) / (p : ℝ) := by
  rw [primRootDensity_def, hsub, totient_eq_of_prodFacs hp hnd, ← htot]

theorem not_mersenne_prime_of_cert {T q : ℕ} (hq : q.Prime) (hdvd : q ∣ 2 ^ T - 1)
    (hlt : q < 2 ^ T - 1) : ¬ (2 ^ T - 1).Prime :=
  Nat.not_prime_of_dvd_of_lt hdvd hq.two_le hlt

/-! ### 3. Consecutive primitive-root non-constancy and totient backtracking certificates -/

/-- Boolean check that `g` is a primitive root modulo `p` given a factorization `facs` of
`m = p - 1`. -/
@[expose] def isPrimRootBool (p m : ℕ) (facs : List (ℕ × ℕ)) (g : ℕ) : Bool :=
  if g < p then
    (g % p != 0) && facs.all (fun x ↦ modPow g (m / x.1) p != 1)
  else false

/-- Checks that none of `start, start + 1, ..., start + len - 1` is a primitive root mod `p`. -/
@[expose] def noPrimRootFrom (p m : ℕ) (facs : List (ℕ × ℕ)) (start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => !isPrimRootBool p m facs start && noPrimRootFrom p m facs (start + 1) len

private lemma mem_primRootVals_of_bool {p m : ℕ} [Fact p.Prime] {facs : List (ℕ × ℕ)}
    {g : ℕ} (hm : m = p - 1) (hfac : m = prodFacs facs) (hp : allPrimesFacs facs = true)
    (hm_lt : m < 2 ^ 200) (hg : isPrimRootBool p m facs g = true) :
    g ∈ primRootVals p := by
  unfold isPrimRootBool at hg
  by_cases hgp : g < p
  · simp only [hgp, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hg
    have hg0 : (g : ZMod p) ≠ 0 := by
      intro h0
      exact hg.1 (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff g p).mp h0))
    rw [mem_primRootVals_iff]
    refine ⟨hgp, IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
    refine orderOf_eq_of_pow_and_pow_div_prime (ZMod.pow_card_sub_one_eq_one hg0)
      fun q hq hqdvd ↦ ?_
    rw [← hm, hfac] at hqdvd
    obtain ⟨e, he⟩ := prime_dvd_mem_of_prodFacs hp hq hqdvd
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hne : modPow g (m / q) p ≠ 1 := hg.2 (q, e) he
    rw [← hm]
    exact zmod_pow_ne_one_of_modPow hp2 (lt_of_le_of_lt (Nat.div_le_self _ _) hm_lt) hne
  · simp [hgp] at hg

private lemma notMem_primRootVals_of_bool_false {p m : ℕ} [Fact p.Prime] {facs : List (ℕ × ℕ)}
    {x : ℕ} (hm : m = p - 1) (hfac : m = prodFacs facs) (hp : allPrimesFacs facs = true)
    (hm_lt : m < 2 ^ 200) (hx0 : 0 < x) (hxp : x < p)
    (hfalse : isPrimRootBool p m facs x = false) :
    x ∉ primRootVals p := by
  unfold isPrimRootBool at hfalse
  have hx_mod : x % p ≠ 0 := by
    rw [Nat.mod_eq_of_lt hxp]
    omega
  have hx_beq : (x % p != 0) = true := bne_iff_ne.mpr hx_mod
  simp only [hxp, ↓reduceIte, hx_beq, Bool.true_and, List.all_eq_false] at hfalse
  obtain ⟨⟨q, e⟩, hmem, hpow_eq⟩ := hfalse
  have hpow1_nat : modPow x (m / q) p = 1 := by
    by_contra hne
    have : (modPow x (m / q) p != 1) = true := bne_iff_ne.mpr hne
    rw [this] at hpow_eq
    exact absurd rfl hpow_eq
  have hq_prop := mem_facs_prop hp hmem
  have hq_dvd : q ∣ m := hfac ▸ mem_facs_dvd_prod hp hmem
  have hm_pos : 0 < m := by
    rw [hfac]
    exact prodFacs_pos hp
  have hk_pos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm_pos hq_dvd) hq_prop.1.pos
  have hk_lt : m / q < p - 1 := by
    rw [← hm]
    exact Nat.div_lt_self hm_pos hq_prop.1.one_lt
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpow1 : (x : ZMod p) ^ (m / q) = 1 :=
    zmod_pow_eq_one_of_modPow hp2 (lt_of_le_of_lt (Nat.div_le_self _ _) hm_lt) hpow1_nat
  intro hxmem
  have hprim := (mem_primRootVals_iff.mp hxmem).2
  have hle := Nat.le_of_dvd hk_pos (hprim.dvd_of_pow_eq_one (m / q) hpow1)
  omega

private lemma noPrimRootFrom_true {p m : ℕ} [Fact p.Prime] {facs : List (ℕ × ℕ)}
    {start len : ℕ} (hm : m = p - 1) (hfac : m = prodFacs facs)
    (hp : allPrimesFacs facs = true) (hm_lt : m < 2 ^ 200)
    (hstart : 0 < start) (hend : start + len < p)
    (h : noPrimRootFrom p m facs start len = true) :
    ∀ x, start ≤ x → x < start + len → x ∉ primRootVals p := by
  induction len generalizing start with
  | zero =>
    intro x hx1 hx2
    omega
  | succ len ih =>
    unfold noPrimRootFrom at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    intro x hx1 hx2
    rcases eq_or_lt_of_le hx1 with rfl | hgt
    · exact notMem_primRootVals_of_bool_false hm hfac hp hm_lt hstart (by omega) h.1
    · exact ih (by omega) (by omega) h.2 x (by omega) (by omega)

private lemma exists_primRootDiffSeq_eq_of_consecutive_cert {p a b : ℕ} [Fact p.Prime]
    (hab : a < b) (ha : a ∈ primRootVals p) (hb : b ∈ primRootVals p)
    (hmid : ∀ x, a < x → x < b → x ∉ primRootVals p) :
    ∃ n < primRootPeriod p, primRootDiffSeq p n = ((a + b : ℕ) : ZMod 2) := by
  obtain ⟨i, hi⟩ := mem_primRootVals_iff_exists_orderedPrimRoot.mp ha
  obtain ⟨j, hj⟩ := mem_primRootVals_iff_exists_orderedPrimRoot.mp hb
  have hij : i < j := (orderedPrimRoot p).lt_iff_lt.mp (by rw [hi, hj]; exact hab)
  have hj_eq : j.1 = i.1 + 1 := by
    by_contra hne
    have hlt_mid : i.1 + 1 < j.1 := by omega
    let k : Fin (Nat.totient (p - 1)) := ⟨i.1 + 1, Nat.lt_trans hlt_mid j.2⟩
    have hak : a < orderedPrimRoot p k := by
      rw [← hi]
      exact (orderedPrimRoot p).strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hkb : orderedPrimRoot p k < b := by
      rw [← hj]
      exact (orderedPrimRoot p).strictMono (Fin.mk_lt_mk.mpr hlt_mid)
    exact hmid (orderedPrimRoot p k) hak hkb (orderedPrimRoot_mem_primRootVals p k)
  have hiT : i.1 < primRootPeriod p := by
    have := j.2
    rw [primRootPeriod_def]
    omega
  refine ⟨i.1, hiT, ?_⟩
  rw [primRootDiffSeq_apply_of_lt hiT]
  have hi_fin : (⟨i.1, by rw [primRootPeriod_def] at hiT; omega⟩ :
      Fin (Nat.totient (p - 1))) = i := Fin.ext rfl
  have hj_fin : (⟨i.1 + 1, by rw [primRootPeriod_def] at hiT; omega⟩ :
      Fin (Nat.totient (p - 1))) = j := Fin.ext hj_eq.symm
  rw [hi_fin, hj_fin, hi, hj]

theorem exists_primRootDiffSeq_ne_of_cert {p m a₁ b₁ a₂ b₂ : ℕ} [Fact p.Prime]
    (facs : List (ℕ × ℕ)) (hm : m = p - 1) (hfac : m = prodFacs facs)
    (hp : allPrimesFacs facs = true) (hm_lt : m < 2 ^ 200)
    (ha₁b₁ : a₁ < b₁) (ha₂b₂ : a₂ < b₂)
    (ha₁ : isPrimRootBool p m facs a₁ = true) (hb₁ : isPrimRootBool p m facs b₁ = true)
    (hmid₁ : noPrimRootFrom p m facs (a₁ + 1) (b₁ - a₁ - 1) = true)
    (ha₂ : isPrimRootBool p m facs a₂ = true) (hb₂ : isPrimRootBool p m facs b₂ = true)
    (hmid₂ : noPrimRootFrom p m facs (a₂ + 1) (b₂ - a₂ - 1) = true)
    (hpar : (a₁ + b₁) % 2 ≠ (a₂ + b₂) % 2) :
    ∃ i j, primRootDiffSeq p i ≠ primRootDiffSeq p j := by
  have ha₁_mem := mem_primRootVals_of_bool hm hfac hp hm_lt ha₁
  have hb₁_mem := mem_primRootVals_of_bool hm hfac hp hm_lt hb₁
  have ha₂_mem := mem_primRootVals_of_bool hm hfac hp hm_lt ha₂
  have hb₂_mem := mem_primRootVals_of_bool hm hfac hp hm_lt hb₂
  have hb₁_lt : b₁ < p := (mem_primRootVals_iff.mp hb₁_mem).1
  have hb₂_lt : b₂ < p := (mem_primRootVals_iff.mp hb₂_mem).1
  obtain ⟨i, _, hi⟩ := exists_primRootDiffSeq_eq_of_consecutive_cert ha₁b₁ ha₁_mem hb₁_mem
    (fun x hx1 hx2 ↦ noPrimRootFrom_true hm hfac hp hm_lt (by omega)
      (by omega) hmid₁ x (by omega) (by omega))
  obtain ⟨j, _, hj⟩ := exists_primRootDiffSeq_eq_of_consecutive_cert ha₂b₂ ha₂_mem hb₂_mem
    (fun x hx1 hx2 ↦ noPrimRootFrom_true hm hfac hp hm_lt (by omega)
      (by omega) hmid₂ x (by omega) (by omega))
  refine ⟨i, j, fun hij ↦ hpar ?_⟩
  rw [hi, hj] at hij
  have hval := congrArg ZMod.val hij
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  exact hval

/-- Binary tree verifying that every prime `q` with `(q - 1) ∣ m` (for `q - 1 ≤ m`) belongs
to `cands`. -/
@[expose] def allCandPrimesTree (m primeDepth : ℕ) (cands : List ℕ) : ℕ → ℕ → Bool
  | 0, lo =>
    if m < lo then true
    else if m % lo == 0 then !isPrimeCert primeDepth (lo + 1) || cands.contains (lo + 1)
    else true
  | treeDepth + 1, lo =>
    if m < lo then true
    else allCandPrimesTree m primeDepth cands treeDepth lo &&
      allCandPrimesTree m primeDepth cands treeDepth (lo + 2 ^ treeDepth)

/-- Checks pairwise distinctness of a list of natural numbers. -/
@[expose] def listNodupBool : List ℕ → Bool
  | [] => true
  | q :: rest => !(rest.contains q) && listNodupBool rest

/-- Recursively enumerates all powers `q ^ (k + 1)` with `(q - 1) * q ^ k ∣ remT` and
invokes `cont` on the residual totient and accumulated `m`. -/
@[expose] def powBranch (cont : ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, remT, accM =>
    cont remT accM &&
      if remT % q == 0 then powBranch cont q fuel (remT / q) (accM * q) else true

/-- Backtracking certificate over candidate primes `qs` verifying that every prime `p'` with
`φ(p' - 1) = target` satisfies `p' ≤ limit`. -/
@[expose] def totientBacktrack (limit primeDepth fuel : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], remT, accM =>
    if remT == 1 then decide (accM + 1 ≤ limit) || !isPrimeCert primeDepth (accM + 1)
    else true
  | q :: rest, remT, accM =>
    totientBacktrack limit primeDepth fuel rest remT accM &&
      if remT % (q - 1) == 0 then
        powBranch (totientBacktrack limit primeDepth fuel rest) q fuel
          (remT / (q - 1)) (accM * q)
      else true

private lemma allCandPrimesTree_true {m treeDepth primeDepth lo : ℕ} {cands : List ℕ}
    (h : allCandPrimesTree m primeDepth cands treeDepth lo = true) {d : ℕ}
    (hd1 : lo ≤ d) (hd2 : d < lo + 2 ^ treeDepth) (hdm : d ≤ m) (hdvd : d ∣ m)
    (hp : (d + 1).Prime) : d + 1 ∈ cands := by
  induction treeDepth generalizing lo with
  | zero =>
    unfold allCandPrimesTree at h
    have hdeq : d = lo := by omega
    subst hdeq
    have hnot : ¬ (m < d) := by omega
    have hmod : (m % d == 0) = true := beq_iff_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hdvd)
    simp only [hnot, ↓reduceIte, hmod, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with hfalse | hmem
    · exact absurd (isPrimeCert_of_prime hp) (by rw [hfalse]; decide)
    · simpa using hmem
  | succ treeDepth ih =>
    unfold allCandPrimesTree at h
    have hnot : ¬ (m < lo) := by omega
    simp only [hnot, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hsplit : d < lo + 2 ^ treeDepth
    · exact ih h.1 hd1 hsplit
    · have hd_hi : d < (lo + 2 ^ treeDepth) + 2 ^ treeDepth := by
        rw [Nat.pow_succ'] at hd2
        omega
      exact ih h.2 (by omega) hd_hi

private lemma exists_pow_mul_not_dvd {m q : ℕ} (hm : 0 < m) (hq : 2 ≤ q) :
    ∃ e m', 0 < m' ∧ ¬ q ∣ m' ∧ m = q ^ e * m' := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hdvd : q ∣ m
    · have hdiv_pos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm hdvd) (by omega)
      have hdiv_lt : m / q < m := Nat.div_lt_self hm (by omega)
      obtain ⟨e, m', hm', hndvd, heq⟩ := ih (m / q) hdiv_lt hdiv_pos
      refine ⟨e + 1, m', hm', hndvd, ?_⟩
      calc m = q * (m / q) := (Nat.mul_div_cancel' hdvd).symm
        _ = q * (q ^ e * m') := by rw [heq]
        _ = q ^ (e + 1) * m' := by rw [pow_succ', mul_assoc]
    · exact ⟨0, m, hm, hdvd, by simp⟩

private lemma powBranch_ok {cont : ℕ → ℕ → Bool} {q fuel remT accM k t' : ℕ}
    (h : powBranch cont q fuel remT accM = true) (hq : 2 ≤ q) (hrem_pos : 0 < remT)
    (hrem_lt : remT < 2 ^ fuel) (heq : remT = q ^ k * t') :
    cont t' (accM * q ^ k) = true := by
  induction k generalizing fuel remT accM with
  | zero =>
    have hf : 0 < fuel := by
      by_contra h0
      have hf0 : fuel = 0 := by omega
      rw [hf0, pow_zero] at hrem_lt
      omega
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
    unfold powBranch at h
    simp only [Bool.and_eq_true] at h
    simp only [pow_zero, one_mul, mul_one] at heq ⊢
    exact heq ▸ h.1
  | succ k ih =>
    have hf : 0 < fuel := by
      by_contra h0
      have hf0 : fuel = 0 := by omega
      rw [hf0, pow_zero] at hrem_lt
      omega
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
    unfold powBranch at h
    have hqdvd : q ∣ remT := ⟨q ^ k * t', by rw [heq, pow_succ', mul_assoc]⟩
    have hmod : (remT % q == 0) = true := beq_iff_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hqdvd)
    simp only [Bool.and_eq_true, hmod, ↓reduceIte] at h
    have hdiv_eq : remT / q = q ^ k * t' := by
      rw [heq, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    have ht'_pos : 0 < t' := by
      by_contra ht0
      have ht0' : t' = 0 := by omega
      rw [ht0', mul_zero] at heq
      omega
    have hdiv_pos : 0 < remT / q := by
      rw [hdiv_eq]
      exact Nat.mul_pos (Nat.pow_pos (by omega)) ht'_pos
    have hdiv_lt : remT / q < 2 ^ fuel' := by
      have h2le : 2 * (remT / q) ≤ remT := by
        calc 2 * (remT / q) ≤ q * (remT / q) := Nat.mul_le_mul_right _ hq
          _ = remT := Nat.mul_div_cancel' hqdvd
      rw [Nat.pow_succ'] at hrem_lt
      omega
    have ih_res := ih h.2 hdiv_pos hdiv_lt hdiv_eq
    rwa [mul_assoc, ← pow_succ'] at ih_res

private lemma totientBacktrack_ok {limit primeDepth fuel : ℕ}
    {qs : List ℕ} {remT accM m : ℕ}
    (hbt : totientBacktrack limit primeDepth fuel qs remT accM = true)
    (hqs_p : ∀ q ∈ qs, q.Prime) (hqs_nd : listNodupBool qs = true)
    (hm_pos : 0 < m) (hm_pf : ∀ q : ℕ, q.Prime → q ∣ m → q ∈ qs)
    (hrem : remT = Nat.totient m) (hrem_lt : remT < 2 ^ fuel)
    (hp_prime : (accM * m + 1).Prime) :
    accM * m + 1 ≤ limit := by
  induction qs generalizing remT accM m with
  | nil =>
    have hm1 : m = 1 := by
      by_contra hne
      set r := m.minFac
      have hrp : r.Prime := Nat.minFac_prime (by omega)
      have hrd : r ∣ m := Nat.minFac_dvd m
      exact absurd (hm_pf r hrp hrd) (by simp)
    subst hm1
    have hrem1 : remT = 1 := by simpa using hrem
    unfold totientBacktrack at hbt
    have hbeq : (remT == 1) = true := beq_iff_eq.mpr hrem1
    simp only [hbeq, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbt
    rcases hbt with hle | hfalse
    · simpa using hle
    · have hp_cert : isPrimeCert primeDepth (accM * 1 + 1) = true :=
        isPrimeCert_of_prime hp_prime
      simp only [mul_one] at hp_cert
      exact absurd hp_cert (by rw [hfalse]; decide)
  | cons q rest ih =>
    have hq_prime : q.Prime := hqs_p q List.mem_cons_self
    unfold listNodupBool at hqs_nd
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
      decide_eq_false_iff_not] at hqs_nd
    obtain ⟨e, m', hm'_pos, hndvd, hm_eq⟩ := exists_pow_mul_not_dvd hm_pos hq_prime.two_le
    have hm'_pf : ∀ r : ℕ, r.Prime → r ∣ m' → r ∈ rest := by
      intro r hrp hrd
      have hrd_m : r ∣ m := hrd.trans ⟨q ^ e, by rw [hm_eq, mul_comm]⟩
      have hrmem := hm_pf r hrp hrd_m
      rw [List.mem_cons] at hrmem
      rcases hrmem with rfl | hmem_rest
      · exact absurd hrd hndvd
      · exact hmem_rest
    have hcop : Nat.Coprime (q ^ e) m' :=
      (hq_prime.coprime_iff_not_dvd.mpr hndvd).pow_left e
    unfold totientBacktrack at hbt
    simp only [Bool.and_eq_true] at hbt
    rcases e with _ | k
    · have hm_eq' : m = m' := by simpa using hm_eq
      subst hm_eq'
      exact ih hbt.1 (fun r hr ↦ hqs_p r (List.mem_cons_of_mem _ hr)) hqs_nd.2
        hm'_pos hm'_pf hrem hrem_lt hp_prime
    · have htot_eq : remT = q ^ k * (q - 1) * Nat.totient m' := by
        rw [hrem, hm_eq, Nat.totient_mul hcop,
          Nat.totient_prime_pow hq_prime (Nat.succ_pos k), Nat.succ_sub_one, mul_assoc]
      have hq1_pos : 0 < q - 1 := by have := hq_prime.two_le; omega
      have hq1_dvd : q - 1 ∣ remT := ⟨q ^ k * Nat.totient m', by rw [htot_eq]; ring⟩
      have hmod : (remT % (q - 1) == 0) = true :=
        beq_iff_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hq1_dvd)
      simp only [hmod, ↓reduceIte] at hbt
      have hdiv_eq : remT / (q - 1) = q ^ k * Nat.totient m' := by
        have : remT = (q - 1) * (q ^ k * Nat.totient m') := by rw [htot_eq]; ring
        rw [this, Nat.mul_div_cancel_left _ hq1_pos]
      have hdiv_pos : 0 < remT / (q - 1) := by
        rw [hdiv_eq]
        exact Nat.mul_pos (Nat.pow_pos hq_prime.pos) (Nat.totient_pos.mpr hm'_pos)
      have hdiv_lt : remT / (q - 1) < 2 ^ fuel :=
        lt_of_le_of_lt (Nat.div_le_self _ _) hrem_lt
      have hcont := powBranch_ok hbt.2 hq_prime.two_le hdiv_pos hdiv_lt hdiv_eq
      have hm_assoc : (accM * q) * q ^ k * m' = accM * m := by
        rw [hm_eq, pow_succ']
        ring
      have hp_prime' : ((accM * q) * q ^ k * m' + 1).Prime := hm_assoc.symm ▸ hp_prime
      have htot_le : Nat.totient m' ≤ remT := by
        rw [htot_eq]
        exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos hq_prime.pos) hq1_pos)
      have hle := ih hcont (fun r hr ↦ hqs_p r (List.mem_cons_of_mem _ hr)) hqs_nd.2
        hm'_pos hm'_pf rfl (lt_of_le_of_lt htot_le hrem_lt) hp_prime'
      rwa [hm_assoc] at hle

theorem le_limit_of_totient_cert {T limit treeDepth primeDepth fuel : ℕ}
    {cands : List ℕ} (hT : 0 < T) (hcov : T + 1 < 1 + 2 ^ treeDepth)
    (hfuel : T + 1 < 2 ^ fuel)
    (hcands_tree : allCandPrimesTree (T + 1) primeDepth cands treeDepth 1 = true)
    (hcands_primes : cands.all (fun q ↦ if q < 67158025 then isPrimeCert 12 q else false) = true)
    (hcands_nodup : listNodupBool cands = true)
    (hbt : totientBacktrack limit primeDepth fuel cands (T + 1) 1 = true)
    {p' : ℕ} (hp' : p'.Prime) (hper : primRootPeriod p' = T) :
    p' ≤ limit := by
  have hp'3 : 3 ≤ p' := by
    rcases eq_or_ne p' 2 with rfl | hne
    · simp [primRootPeriod_def] at hper
      omega
    · have := hp'.two_le
      omega
  have hm_pos : 0 < p' - 1 := by omega
  have htot : Nat.totient (p' - 1) = T + 1 := by
    have hpos : 0 < Nat.totient (p' - 1) := Nat.totient_pos.mpr hm_pos
    rw [primRootPeriod_def] at hper
    omega
  have hcands_p : ∀ q ∈ cands, q.Prime := by
    intro q hq
    rw [List.all_eq_true] at hcands_primes
    have hq_cert := hcands_primes q hq
    by_cases hlt : q < 67158025
    · simp only [hlt, ↓reduceIte] at hq_cert
      exact prime_of_isPrimeCert hq_cert (by norm_num [hlt])
    · simp [hlt] at hq_cert
  have hm_pf : ∀ q : ℕ, q.Prime → q ∣ p' - 1 → q ∈ cands := by
    intro q hq hqdvd
    have hq1_dvd : q - 1 ∣ T + 1 := by
      rw [← htot, ← Nat.totient_prime hq]
      exact Nat.totient_dvd_of_dvd hqdvd
    have hq1_ge : 1 ≤ q - 1 := by have := hq.two_le; omega
    have hq1_le : q - 1 ≤ T + 1 := Nat.le_of_dvd (by omega) hq1_dvd
    have hmem := allCandPrimesTree_true hcands_tree hq1_ge (by omega) hq1_le hq1_dvd
      (by rwa [Nat.sub_add_cancel hq.one_le])
    rwa [Nat.sub_add_cancel hq.one_le] at hmem
  have hp'_eq : 1 * (p' - 1) + 1 = p' := by omega
  exact hp'_eq ▸ totientBacktrack_ok hbt hcands_p hcands_nodup hm_pos hm_pf htot.symm hfuel
    (hp'_eq.symm ▸ hp')

end Papers.arxiv_2105_08003
