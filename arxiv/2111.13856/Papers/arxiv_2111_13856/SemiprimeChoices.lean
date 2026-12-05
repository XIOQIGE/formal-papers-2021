module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. D. Davis, "Benchmarks for quantum
   computers from Shor's algorithm", arXiv:2111.13856, https://arxiv.org/abs/2111.13856.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.ZMod.CRTUnits
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_2111_13856.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Semiprime Unit Group, Order-Valuation Counts, and Choices L and L̄ (`arXiv:2111.13856`, §4.1–4.2)

This module formalizes Sections 4.1 and 4.2 (``), Leander's conditional
probability (`eq:Leander`), Table 3 (``), and the 75% / 50% / 100% success bounds
of E. D. Davis, *Benchmarks for quantum computers from Shor's algorithm* (`arXiv:2111.13856`).
Sections 4.3–4.4 (Table 1, `s_k`, and Carmichael order/register-size bounds) live in
`Papers.arxiv_2111_13856.JacobiOrders`.

## Main definitions

- `Papers.arxiv_2111_13856.shorFactorCandidate`: `f_b = gcd(b^(r/2) - 1, N)` (`main.tex:55`).
- `Papers.arxiv_2111_13856.shorFactorSucceeds`: `Even (orderOf b) ∧ b^(r/2) ≠ -1`.
- `Papers.arxiv_2111_13856.isChoiceL`, `Papers.arxiv_2111_13856.isChoiceLBar`:
  Choice L (`J(b | N) = -1`) and Choice L̄ (`¬ IsSquare b ∧ J(b | N) = 1`).
- `Papers.arxiv_2111_13856.powerSignTest`: `s_k = (-1) ^ ((N - 1) / 2 ^ k)` (`main.tex:712`).

## Main results

- `Papers.arxiv_2111_13856.orderOf_eq_lcm_unitsChineseRemainder`: `r = lcm(r_p, r_q)` (`eq:rlcm`).
- `Papers.arxiv_2111_13856.shorFactorSucceeds_iff_padicValNat_ne` &
  `Papers.arxiv_2111_13856.shorFactorSucceeds_iff_candidate_prime`: failure iff
  `v₂(r_p) = v₂(r_q)` (`main.tex:562-565`).
- `Papers.arxiv_2111_13856.orderOf_gen_pow`, `orderOf_gen_pow_two_mul`,
  `card_units_padicValNat_orderOf_zero`, & `card_units_padicValNat_orderOf_eq`: generator-power
  order formulas and distribution of 2-adic valuations of element orders in `(ZMod h)ˣ`
  (`eq:orderGENERAL`, `eq:orderEVEN`, `main.tex:573-590`).
- `Papers.arxiv_2111_13856.card_fail_odd_odd`, `card_fail_odd_even`, `card_fail_even_odd`,
  `card_fail_even_even_ne_one`: all four cells of Table 3 (``).
-/

public section

namespace Papers.arxiv_2111_13856

open Finset ZMod

/-- Candidate factor `f_b = gcd((b^(r/2) - 1).val, N)` from Shor's algorithm (`main.tex:55`). -/
noncomputable def shorFactorCandidate (N : ℕ) (b : (ZMod N)ˣ) : ℕ :=
  Nat.gcd ((((b ^ (orderOf b / 2) : (ZMod N)ˣ) : ZMod N) - 1).val) N

/-- Explicit formula for `shorFactorCandidate`. -/
theorem shorFactorCandidate_eq (N : ℕ) (b : (ZMod N)ˣ) :
    shorFactorCandidate N b =
      Nat.gcd ((((b ^ (orderOf b / 2) : (ZMod N)ˣ) : ZMod N) - 1).val) N := by
  rfl

/-- Success predicate for Shor's post-processing step: the order `r` of `b` is even and
`b ^ (r / 2) ≠ -1` in `(ZMod N)ˣ` (`main.tex:123-124`). -/
def shorFactorSucceeds (p q : ℕ) (b : (ZMod (p * q))ˣ) : Prop :=
  Even (orderOf b) ∧ b ^ (orderOf b / 2) ≠ -1

/-- Choice L: Jacobi symbol `(b / N) = -1` (`main.tex:121`). -/
def isChoiceL (p q : ℕ) (b : (ZMod (p * q))ˣ) : Prop :=
  jacobiSym (((b : ZMod (p * q)).val : ℕ) : ℤ) (p * q) = -1

/-- Equivalence unfolding `isChoiceL`. -/
theorem isChoiceL_iff_jacobiSym (p q : ℕ) (b : (ZMod (p * q))ˣ) :
    isChoiceL p q b ↔ jacobiSym (((b : ZMod (p * q)).val : ℕ) : ℤ) (p * q) = -1 := by
  rfl

/-- Choice L̄: `b` is a quadratic non-residue modulo `N` with Jacobi symbol `(b / N) = +1`
(`main.tex:138-139`). -/
def isChoiceLBar (p q : ℕ) (b : (ZMod (p * q))ˣ) : Prop :=
  ¬ IsSquare b ∧ jacobiSym (((b : ZMod (p * q)).val : ℕ) : ℤ) (p * q) = 1

/-- Equivalence unfolding `isChoiceLBar`. -/
theorem isChoiceLBar_iff_not_isSquare_and_jacobiSym (p q : ℕ) (b : (ZMod (p * q))ˣ) :
    isChoiceLBar p q b ↔
      ¬ IsSquare b ∧ jacobiSym (((b : ZMod (p * q)).val : ℕ) : ℤ) (p * q) = 1 := by
  rfl

/-- Sign test `s_k = (-1) ^ ((N - 1) / 2 ^ k)` (`main.tex:712`). -/
def powerSignTest (N k : ℕ) : ℤ :=
  (-1 : ℤ) ^ ((N - 1) / 2 ^ k)

/-- Explicit formula for `powerSignTest`. -/
theorem powerSignTest_eq (N k : ℕ) : powerSignTest N k = (-1 : ℤ) ^ ((N - 1) / 2 ^ k) := by
  rfl

private theorem factorization_two_eq_padicValNat (r : ℕ) :
    r.factorization 2 = padicValNat 2 r := by
  rw [Nat.factorization_def r Nat.prime_two, Nat.padicValNat_def]

/-- `padicValNat 2 1 = 0`. -/
theorem padicValNat_two_one : padicValNat 2 1 = 0 := by
  rw [← factorization_two_eq_padicValNat]
  simp

/-- `padicValNat 2 2 = 1`. -/
theorem padicValNat_two_self : padicValNat 2 2 = 1 := by
  rw [← factorization_two_eq_padicValNat]
  exact Nat.prime_two.factorization_self

/-- `padicValNat 2 (2 ^ k) = k`. -/
theorem padicValNat_two_pow (k : ℕ) : padicValNat 2 (2 ^ k) = k := by
  rw [← factorization_two_eq_padicValNat, Nat.prime_two.factorization_pow]
  simp

/-- `padicValNat 2 m = 0` when `¬ 2 ∣ m`. -/
theorem padicValNat_two_eq_zero_of_not_dvd {m : ℕ} (hm : ¬ 2 ∣ m) : padicValNat 2 m = 0 := by
  rw [← factorization_two_eq_padicValNat]
  exact Nat.factorization_eq_zero_of_not_dvd hm

/-- `padicValNat 2 (a * b) = padicValNat 2 a + padicValNat 2 b` for nonzero `a, b`. -/
theorem padicValNat_two_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 2 (a * b) = padicValNat 2 a + padicValNat 2 b := by
  rw [← factorization_two_eq_padicValNat, ← factorization_two_eq_padicValNat,
    ← factorization_two_eq_padicValNat, Nat.factorization_mul ha hb]
  rfl

/-- `1 ≤ padicValNat 2 m ↔ 2 ∣ m` for nonzero `m`. -/
theorem one_le_padicValNat_two_iff {m : ℕ} (hm : m ≠ 0) :
    1 ≤ padicValNat 2 m ↔ 2 ∣ m := by
  rw [← factorization_two_eq_padicValNat]
  exact (Nat.prime_two.dvd_iff_one_le_factorization hm).symm

/-- `padicValNat 2 a ≤ padicValNat 2 b` when `a ∣ b` and `a, b ≠ 0`. -/
theorem padicValNat_two_le_of_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b) :
    padicValNat 2 a ≤ padicValNat 2 b := by
  rw [← factorization_two_eq_padicValNat, ← factorization_two_eq_padicValNat]
  exact (Nat.factorization_le_iff_dvd ha hb).mpr h 2

/-- `padicValNat 2 (Nat.lcm a b) = max (padicValNat 2 a) (padicValNat 2 b)` for `a, b ≠ 0`. -/
theorem padicValNat_two_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 2 (Nat.lcm a b) = max (padicValNat 2 a) (padicValNat 2 b) := by
  rw [← factorization_two_eq_padicValNat, ← factorization_two_eq_padicValNat,
    ← factorization_two_eq_padicValNat]
  rw [Nat.factorization_lcm ha hb]
  rfl

/-- Helper: `oddPart (Nat.lcm a b) = Nat.lcm (oddPart a) (oddPart b)` for `a, b > 0`. -/
theorem oddPart_lcm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    oddPart (Nat.lcm a b) = Nat.lcm (oddPart a) (oddPart b) := by
  have hfac_a := oddPart_mul_pow_padicValNat a
  have hfac_b := oddPart_mul_pow_padicValNat b
  have hlcm_pos : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
  have hfac_l := oddPart_mul_pow_padicValNat (Nat.lcm a b)
  rw [padicValNat_two_lcm ha.ne' hb.ne'] at hfac_l
  have hodd_l : Odd (Nat.lcm (oddPart a) (oddPart b)) := by
    rw [Nat.odd_iff]
    have hca : Nat.Coprime 2 (oddPart a) := by
      rw [oddPart_eq]; exact Nat.coprime_ordCompl Nat.prime_two ha.ne'
    have hcb : Nat.Coprime 2 (oddPart b) := by
      rw [oddPart_eq]; exact Nat.coprime_ordCompl Nat.prime_two hb.ne'
    have hnd : ¬ 2 ∣ Nat.lcm (oddPart a) (oddPart b) := by
      intro hd
      rcases Nat.prime_two.dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul _ _)) with h1 | h2
      · have : 2 ∣ Nat.gcd 2 (oddPart a) := Nat.dvd_gcd dvd_rfl h1
        rw [hca.gcd_eq_one] at this; omega
      · have : 2 ∣ Nat.gcd 2 (oddPart b) := Nat.dvd_gcd dvd_rfl h2
        rw [hcb.gcd_eq_one] at this; omega
    omega
  -- Verify `lcm(a, b) = lcm(oddPart a, oddPart b) * 2 ^ max(v2 a, v2 b)`.
  have hlcm_eq : Nat.lcm a b =
      Nat.lcm (oddPart a) (oddPart b) * 2 ^ max (padicValNat 2 a) (padicValNat 2 b) := by
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd
      · conv_lhs => rw [← hfac_a]
        exact Nat.mul_dvd_mul (Nat.dvd_lcm_left _ _) (pow_dvd_pow 2 (le_max_left _ _))
      · conv_lhs => rw [← hfac_b]
        exact Nat.mul_dvd_mul (Nat.dvd_lcm_right _ _) (pow_dvd_pow 2 (le_max_right _ _))
    · have hcop : Nat.Coprime (Nat.lcm (oddPart a) (oddPart b))
          (2 ^ max (padicValNat 2 a) (padicValNat 2 b)) := by
        apply Nat.Coprime.pow_right
        rcases hodd_l with ⟨t, ht⟩
        rw [Nat.coprime_two_right, Nat.odd_iff]
        omega
      refine hcop.mul_dvd_of_dvd_of_dvd ?_ ?_
      · exact Nat.lcm_dvd ((oddPart_dvd a).trans (Nat.dvd_lcm_left a b))
          ((oddPart_dvd b).trans (Nat.dvd_lcm_right a b))
      · rcases le_total (padicValNat 2 a) (padicValNat 2 b) with hle | hle
        · rw [max_eq_right hle]
          have hd : 2 ^ padicValNat 2 b ∣ b := ⟨oddPart b, by rw [mul_comm]; exact hfac_b.symm⟩
          exact hd.trans (Nat.dvd_lcm_right a b)
        · rw [max_eq_left hle]
          have hd : 2 ^ padicValNat 2 a ∣ a := ⟨oddPart a, by rw [mul_comm]; exact hfac_a.symm⟩
          exact hd.trans (Nat.dvd_lcm_left a b)
  have hmul : oddPart (Nat.lcm a b) * 2 ^ max (padicValNat 2 a) (padicValNat 2 b) =
      Nat.lcm (oddPart a) (oddPart b) * 2 ^ max (padicValNat 2 a) (padicValNat 2 b) :=
    hfac_l.trans hlcm_eq
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul

/-- Section 4.1 (`eq:rlcm`, `main.tex:560`): the order of `b ∈ (ZMod (p * q))ˣ` equals
`lcm (orderOf b_p) (orderOf b_q)` under `ZMod.unitsChineseRemainder`. -/
theorem orderOf_eq_lcm_unitsChineseRemainder {p q : ℕ} (hcop : p.Coprime q)
    (b : (ZMod (p * q))ˣ) :
    orderOf b =
      Nat.lcm (orderOf (ZMod.unitsChineseRemainder hcop b).1)
        (orderOf (ZMod.unitsChineseRemainder hcop b).2) := by
  rw [← (ZMod.unitsChineseRemainder hcop).orderOf_eq b, Prod.orderOf]

/-- Section 4.4 (`main.tex:723`): `r = 2 ^ max(l_p, l_q) * lcm(r_po, r_qo)`. -/
theorem orderOf_eq_two_pow_max_mul_lcm_oddPart {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (b : (ZMod (p * q))ˣ) :
    let hcop := (Nat.coprime_primes hp hq).mpr hpq
    let bp := (ZMod.unitsChineseRemainder hcop b).1
    let bq := (ZMod.unitsChineseRemainder hcop b).2
    orderOf b =
      2 ^ max (padicValNat 2 (orderOf bp)) (padicValNat 2 (orderOf bq)) *
        Nat.lcm (oddPart (orderOf bp)) (oddPart (orderOf bq)) := by
  intro hcop bp bq
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hrp_pos : 0 < orderOf bp := orderOf_pos bp
  have hrq_pos : 0 < orderOf bq := orderOf_pos bq
  have hfac := oddPart_mul_pow_padicValNat (orderOf b)
  rw [orderOf_eq_lcm_unitsChineseRemainder hcop b] at hfac ⊢
  rw [padicValNat_two_lcm hrp_pos.ne' hrq_pos.ne', oddPart_lcm hrp_pos hrq_pos, mul_comm] at hfac
  exact hfac.symm

/-- Helper: in a finite cyclic group `(ZMod h)ˣ` for a prime `h`, if `u ^ 2 = 1` then `u = 1` or
`u = -1`. -/
private theorem units_zmod_sq_eq_one_iff {h : ℕ} [Fact h.Prime] (u : (ZMod h)ˣ) :
    u ^ 2 = 1 ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro hsq
    have hval : (u : ZMod h) ^ 2 = 1 := by
      have := congrArg Units.val hsq
      simpa using this
    have hfac : ((u : ZMod h) - 1) * ((u : ZMod h) + 1) = 0 := by linear_combination hval
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; ext; exact sub_eq_zero.mp h1
    · right; ext; exact eq_neg_of_add_eq_zero_left h2
  · rintro (rfl | rfl) <;> simp

/-- Helper: for an odd prime `h`, `(1 : (ZMod h)ˣ) ≠ -1`. -/
private theorem units_zmod_one_ne_neg_one {h : ℕ} (hp : h.Prime) (h2 : h ≠ 2) :
    (1 : (ZMod h)ˣ) ≠ -1 := by
  intro heq
  have hv : (1 : ZMod h) = -1 := congrArg Units.val heq
  have h2z : (2 : ZMod h) = 0 := by linear_combination hv
  have hdvd : h ∣ 2 := (ZMod.natCast_eq_zero_iff 2 h).mp h2z
  have hle : h ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ h := hp.two_le
  omega

/-- Childs–van Dam Lemma 2 (`main.tex:562-565`): `shorFactorSucceeds p q b` holds iff the 2-adic
valuations of `orderOf b_p` and `orderOf b_q` are distinct. -/
theorem shorFactorSucceeds_iff_padicValNat_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (b : (ZMod (p * q))ˣ) :
    shorFactorSucceeds p q b ↔
      padicValNat 2
        (orderOf (ZMod.unitsChineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) b).1) ≠
      padicValNat 2
        (orderOf (ZMod.unitsChineseRemainder ((Nat.coprime_primes hp hq).mpr hpq) b).2) := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  set e := ZMod.unitsChineseRemainder hcop
  set bp := (e b).1
  set bq := (e b).2
  set rp := orderOf bp
  set rq := orderOf bq
  set r := orderOf b
  have hrp_pos : 0 < rp := orderOf_pos bp
  have hrq_pos : 0 < rq := orderOf_pos bq
  have hr_pos : 0 < r := orderOf_pos b
  have hr_eq : r = Nat.lcm rp rq := orderOf_eq_lcm_unitsChineseRemainder hcop b
  have hvr : padicValNat 2 r = max (padicValNat 2 rp) (padicValNat 2 rq) := by
    rw [hr_eq, padicValNat_two_lcm hrp_pos.ne' hrq_pos.ne']
  have heven_iff : Even r ↔ 1 ≤ padicValNat 2 r := by
    rw [even_iff_two_dvd, one_le_padicValNat_two_iff hr_pos.ne']
  -- When `r` is even, `bp^(r/2) = 1 ↔ padicValNat 2 rp < padicValNat 2 r`.
  have hbp_one_iff : Even r → (bp ^ (r / 2) = 1 ↔ padicValNat 2 rp < padicValNat 2 r) := by
    intro hev
    rw [orderOf_dvd_iff_pow_eq_one.symm]
    have h2r : 2 * (r / 2) = r := Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
    have hr2_pos : 0 < r / 2 := by omega
    have hvr2 : padicValNat 2 (r / 2) + 1 = padicValNat 2 r := by
      have h1 : padicValNat 2 r = padicValNat 2 (2 * (r / 2)) := by rw [h2r]
      rw [h1, padicValNat_two_mul (by norm_num) hr2_pos.ne', padicValNat_two_self]
      omega
    constructor
    · intro hdvd
      have hle : padicValNat 2 rp ≤ padicValNat 2 (r / 2) :=
        padicValNat_two_le_of_dvd hrp_pos.ne' hr2_pos.ne' hdvd
      omega
    · intro hlt
      have hodd_dvd : oddPart rp ∣ oddPart (r / 2) := by
        have hodd_r : oddPart (r / 2) = oddPart r := by
          have := congrArg oddPart h2r
          rw [show (2 : ℕ) = 2 ^ 1 by norm_num, oddPart_two_pow_mul] at this
          exact this
        rw [hodd_r, hr_eq, oddPart_lcm hrp_pos hrq_pos]
        exact Nat.dvd_lcm_left _ _
      have hpow_dvd : 2 ^ padicValNat 2 rp ∣ 2 ^ padicValNat 2 (r / 2) :=
        pow_dvd_pow 2 (by omega)
      change rp ∣ r / 2
      rw [← oddPart_mul_pow_padicValNat rp, ← oddPart_mul_pow_padicValNat (r / 2)]
      exact Nat.mul_dvd_mul hodd_dvd hpow_dvd
  have hbq_one_iff : Even r → (bq ^ (r / 2) = 1 ↔ padicValNat 2 rq < padicValNat 2 r) := by
    intro hev
    rw [orderOf_dvd_iff_pow_eq_one.symm]
    have h2r : 2 * (r / 2) = r := Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
    have hr2_pos : 0 < r / 2 := by omega
    have hvr2 : padicValNat 2 (r / 2) + 1 = padicValNat 2 r := by
      have h1 : padicValNat 2 r = padicValNat 2 (2 * (r / 2)) := by rw [h2r]
      rw [h1, padicValNat_two_mul (by norm_num) hr2_pos.ne', padicValNat_two_self]
      omega
    constructor
    · intro hdvd
      have hle : padicValNat 2 rq ≤ padicValNat 2 (r / 2) :=
        padicValNat_two_le_of_dvd hrq_pos.ne' hr2_pos.ne' hdvd
      omega
    · intro hlt
      have hodd_dvd : oddPart rq ∣ oddPart (r / 2) := by
        have hodd_r : oddPart (r / 2) = oddPart r := by
          have := congrArg oddPart h2r
          rw [show (2 : ℕ) = 2 ^ 1 by norm_num, oddPart_two_pow_mul] at this
          exact this
        rw [hodd_r, hr_eq, oddPart_lcm hrp_pos hrq_pos]
        exact Nat.dvd_lcm_right _ _
      have hpow_dvd : 2 ^ padicValNat 2 rq ∣ 2 ^ padicValNat 2 (r / 2) :=
        pow_dvd_pow 2 (by omega)
      change rq ∣ r / 2
      rw [← oddPart_mul_pow_padicValNat rq, ← oddPart_mul_pow_padicValNat (r / 2)]
      exact Nat.mul_dvd_mul hodd_dvd hpow_dvd
  -- Map `b^(r/2) = -1` through `e`: `(bp^(r/2), bq^(r/2)) = (-1, -1)`.
  have hneg_iff : b ^ (r / 2) = -1 ↔ bp ^ (r / 2) = -1 ∧ bq ^ (r / 2) = -1 := by
    have he_neg : e (-1) = (-1, -1) := by
      ext <;> simp [e, ZMod.coe_unitsChineseRemainder_fst, ZMod.coe_unitsChineseRemainder_snd]
    constructor
    · intro h
      have h' := congrArg e h
      rw [map_pow, he_neg] at h'
      exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
    · rintro ⟨h1, h2⟩
      apply e.injective
      rw [map_pow, he_neg]
      exact Prod.ext h1 h2
  have hsq_p : Even r → (bp ^ (r / 2)) ^ 2 = 1 := by
    intro hev
    rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp hev)]
    have h1 : (e (b ^ r)).1 = (e 1).1 := congrArg (fun x ↦ (e x).1) (pow_orderOf_eq_one b)
    rw [map_pow, map_one] at h1
    exact h1
  have hsq_q : Even r → (bq ^ (r / 2)) ^ 2 = 1 := by
    intro hev
    rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp hev)]
    have h1 : (e (b ^ r)).2 = (e 1).2 := congrArg (fun x ↦ (e x).2) (pow_orderOf_eq_one b)
    rw [map_pow, map_one] at h1
    exact h1
  unfold shorFactorSucceeds
  constructor
  · rintro ⟨hev, hne⟩ heq
    have hlt_p : ¬ padicValNat 2 rp < padicValNat 2 r := by omega
    have hlt_q : ¬ padicValNat 2 rq < padicValNat 2 r := by omega
    have hp_ne1 : bp ^ (r / 2) ≠ 1 := mt (hbp_one_iff hev).mp hlt_p
    have hq_ne1 : bq ^ (r / 2) ≠ 1 := mt (hbq_one_iff hev).mp hlt_q
    have hp_neg : bp ^ (r / 2) = -1 :=
      ((units_zmod_sq_eq_one_iff _).mp (hsq_p hev)).resolve_left hp_ne1
    have hq_neg : bq ^ (r / 2) = -1 :=
      ((units_zmod_sq_eq_one_iff _).mp (hsq_q hev)).resolve_left hq_ne1
    exact hne (hneg_iff.mpr ⟨hp_neg, hq_neg⟩)
  · intro hne
    have hev : Even r := heven_iff.mpr (by omega)
    refine ⟨hev, fun hneg ↦ ?_⟩
    rcases hneg_iff.mp hneg with ⟨hp_neg, hq_neg⟩
    have hp_ne1 : bp ^ (r / 2) ≠ 1 := by rw [hp_neg]; exact (units_zmod_one_ne_neg_one hp hp2).symm
    have hq_ne1 : bq ^ (r / 2) ≠ 1 := by rw [hq_neg]; exact (units_zmod_one_ne_neg_one hq hq2).symm
    have h1 := mt (hbp_one_iff hev).mpr hp_ne1
    have h2 := mt (hbq_one_iff hev).mpr hq_ne1
    omega

/-- Equivalence between `shorFactorSucceeds` and `f_b = gcd(b^(r/2) - 1, pq)` being a prime
factor `p` or `q` (`main.tex:55-56, 123-124`). -/
theorem shorFactorSucceeds_iff_candidate_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (b : (ZMod (p * q))ˣ) :
    shorFactorSucceeds p q b ↔
      Even (orderOf b) ∧
        (shorFactorCandidate (p * q) b = p ∨ shorFactorCandidate (p * q) b = q) := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  set e := ZMod.unitsChineseRemainder hcop
  set r := orderOf b
  set u := b ^ (r / 2)
  set d := shorFactorCandidate (p * q) b
  have hd_dvd : d ∣ p * q := Nat.gcd_dvd_right _ _
  have hp_dvd_iff : p ∣ d ↔ (e u).1 = 1 := by
    rw [show d = Nat.gcd (((u : ZMod (p * q)) - 1).val) (p * q) from rfl,
      Nat.dvd_gcd_iff, and_iff_left (dvd_mul_right p q),
      ← ZMod.natCast_eq_zero_iff]
    have hcast : ((((u : ZMod (p * q)) - 1).val : ℕ) : ZMod p) =
        ((e u).1 : ZMod p) - 1 := by
      have h1 : (((u : ZMod (p * q)) - 1 : ZMod (p * q)).val : ZMod p) =
          ZMod.castHom (dvd_mul_right p q) (ZMod p) ((u : ZMod (p * q)) - 1) := by
        have h2 := ZMod.natCast_zmod_val ((u : ZMod (p * q)) - 1)
        have := congrArg (ZMod.castHom (dvd_mul_right p q) (ZMod p)) h2
        rw [map_natCast] at this
        exact this
      rw [h1, map_sub, map_one]
      congr 1
      have hfst := ZMod.coe_unitsChineseRemainder_fst hcop u
      rw [hfst]
      have hu_val := ZMod.natCast_zmod_val (u : ZMod (p * q))
      conv_lhs => rw [← hu_val]
      conv_rhs => rw [← hu_val]
      rw [map_natCast, map_natCast]
      rfl
    rw [hcast, sub_eq_zero, Units.ext_iff, Units.val_one]
  have hq_dvd_iff : q ∣ d ↔ (e u).2 = 1 := by
    rw [show d = Nat.gcd (((u : ZMod (p * q)) - 1).val) (p * q) from rfl,
      Nat.dvd_gcd_iff, and_iff_left (dvd_mul_left q p),
      ← ZMod.natCast_eq_zero_iff]
    have hcast : ((((u : ZMod (p * q)) - 1).val : ℕ) : ZMod q) =
        ((e u).2 : ZMod q) - 1 := by
      have h1 : (((u : ZMod (p * q)) - 1 : ZMod (p * q)).val : ZMod q) =
          ZMod.castHom (dvd_mul_left q p) (ZMod q) ((u : ZMod (p * q)) - 1) := by
        have h2 := ZMod.natCast_zmod_val ((u : ZMod (p * q)) - 1)
        have := congrArg (ZMod.castHom (dvd_mul_left q p) (ZMod q)) h2
        rw [map_natCast] at this
        exact this
      rw [h1, map_sub, map_one]
      congr 1
      have hsnd := ZMod.coe_unitsChineseRemainder_snd hcop u
      rw [hsnd]
      have hu_val := ZMod.natCast_zmod_val (u : ZMod (p * q))
      conv_lhs => rw [← hu_val]
      conv_rhs => rw [← hu_val]
      rw [map_natCast, map_natCast]
      rfl
    rw [hcast, sub_eq_zero, Units.ext_iff, Units.val_one]
  -- Divisors of `p * q` are `{1, p, q, p * q}`.
  have hdiv_cases : d = 1 ∨ d = p ∨ d = q ∨ d = p * q := by
    rcases Nat.dvd_mul.mp hd_dvd with ⟨a, b', ha, hb', hab⟩
    rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hb' with rfl | rfl <;> simp [← hab]
  unfold shorFactorSucceeds
  refine and_congr_right fun hev ↦ ?_
  have hu_ne1 : u ≠ 1 := by
    intro h1
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
    have hr_pos : 0 < r := orderOf_pos b
    have hlt : r / 2 < r := Nat.div_lt_self hr_pos (by norm_num)
    have h2 : 0 < r / 2 := by
      rcases hev with ⟨t, ht⟩
      omega
    exact absurd (Nat.le_of_dvd h2 hdvd) (not_le.mpr hlt)
  have hu_sq : u ^ 2 = 1 := by
    change (b ^ (r / 2)) ^ 2 = 1
    rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp hev)]
    exact pow_orderOf_eq_one b
  have hp_sq : (e u).1 ^ 2 = 1 := by
    have := congrArg (fun x ↦ (e x).1) hu_sq; simpa using this
  have hq_sq : (e u).2 ^ 2 = 1 := by
    have := congrArg (fun x ↦ (e x).2) hu_sq; simpa using this
  have hnot_both : ¬ ((e u).1 = 1 ∧ (e u).2 = 1) := by
    rintro ⟨h1, h2⟩
    apply hu_ne1
    apply e.injective
    rw [map_one]
    exact Prod.ext h1 h2
  have he_neg : u = -1 ↔ (e u).1 = -1 ∧ (e u).2 = -1 := by
    have hneg : e (-1) = (-1, -1) := by
      ext <;> simp [e, ZMod.coe_unitsChineseRemainder_fst, ZMod.coe_unitsChineseRemainder_snd]
    constructor
    · intro h; have h' := congrArg e h; rw [hneg] at h'
      exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
    · rintro ⟨h1, h2⟩; apply e.injective; rw [hneg]; exact Prod.ext h1 h2
  constructor
  · intro hne
    rcases (units_zmod_sq_eq_one_iff (e u).1).mp hp_sq with hp1 | hpn1 <;>
      rcases (units_zmod_sq_eq_one_iff (e u).2).mp hq_sq with hq1 | hqn1
    · exact absurd ⟨hp1, hq1⟩ hnot_both
    · left
      have hpd : p ∣ d := hp_dvd_iff.mpr hp1
      have hndq : ¬ q ∣ d := by
        rw [hq_dvd_iff, hqn1]; exact (units_zmod_one_ne_neg_one hq hq2).symm
      rcases hdiv_cases with hd | hd | hd | hd
      · rw [hd] at hpd; exact absurd hpd (Nat.Prime.not_dvd_one hp)
      · exact hd
      · rw [hd] at hndq; exact absurd dvd_rfl hndq
      · rw [hd] at hndq; exact absurd (dvd_mul_left q p) hndq
    · right
      have hqd : q ∣ d := hq_dvd_iff.mpr hq1
      have hndp : ¬ p ∣ d := by
        rw [hp_dvd_iff, hpn1]; exact (units_zmod_one_ne_neg_one hp hp2).symm
      rcases hdiv_cases with hd | hd | hd | hd
      · rw [hd] at hqd; exact absurd hqd (Nat.Prime.not_dvd_one hq)
      · rw [hd] at hndp; exact absurd dvd_rfl hndp
      · exact hd
      · rw [hd] at hndp; exact absurd (dvd_mul_right p q) hndp
    · exact absurd (he_neg.mpr ⟨hpn1, hqn1⟩) hne
  · rintro (hdp | hdq) hneg
    · rcases he_neg.mp hneg with ⟨hpn1, _⟩
      have : (e u).1 = 1 := hp_dvd_iff.mp (hdp ▸ dvd_rfl)
      rw [hpn1] at this
      exact (units_zmod_one_ne_neg_one hp hp2).symm this
    · rcases he_neg.mp hneg with ⟨_, hqn1⟩
      have : (e u).2 = 1 := hq_dvd_iff.mp (hdq ▸ dvd_rfl)
      rw [hqn1] at this
      exact (units_zmod_one_ne_neg_one hq hq2).symm this

/-- Order of a power of a generator in `(ZMod h)ˣ` (`eq:orderGENERAL`, `main.tex:573`). -/
theorem orderOf_gen_pow {h : ℕ} [Fact h.Prime] {g : (ZMod h)ˣ}
    (hg : orderOf g = h - 1) (k : ℕ) :
    orderOf (g ^ k) = (h - 1) / Nat.gcd (h - 1) k := by
  rw [orderOf_pow, hg]

/-- Even-power order formula (`eq:orderEVEN`, `main.tex:581`) for an odd prime `h = 2^c d + 1`. -/
theorem orderOf_gen_pow_two_mul {h : ℕ} [Fact h.Prime] (h2 : h ≠ 2) {g : (ZMod h)ˣ}
    (hg : orderOf g = h - 1) (j : ℕ) :
    orderOf (g ^ (2 * j)) = ((h - 1) / 2) / Nat.gcd ((h - 1) / 2) j := by
  have hev : 2 ∣ h - 1 := by
    have hodd := (Fact.out : h.Prime).eq_two_or_odd.resolve_left h2
    omega
  rcases hev with ⟨m, hm⟩
  rw [orderOf_gen_pow hg, hm, Nat.mul_div_cancel_left m (by norm_num),
    Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ (by norm_num)]

/-- Existence of a generator of `(ZMod h)ˣ` of order `h - 1` for any prime `h`. -/
private theorem exists_generator_zmod_units (h : ℕ) [Fact h.Prime] :
    ∃ g : (ZMod h)ˣ, orderOf g = h - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod h)ˣ)
  refine ⟨g, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]

/-- Exponent map `k ↦ g ^ k.val` from `ZMod (h - 1)` to `(ZMod h)ˣ` is bijective when
`orderOf g = h - 1`. -/
private theorem zmod_pow_gen_bijective {h : ℕ} [Fact h.Prime] {g : (ZMod h)ˣ}
    (hg : orderOf g = h - 1) [NeZero (h - 1)] :
    Function.Bijective (fun k : ZMod (h - 1) ↦ g ^ k.val) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ ?_, by
    rw [ZMod.card, ZMod.card_units]⟩
  have hmod := (pow_eq_pow_iff_modEq (x := g)).mp hab
  rw [hg, Nat.ModEq, Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at hmod
  exact ZMod.val_injective (h - 1) hmod

/-- Additive 2-adic valuation identity for powers of a generator `g` of `(ZMod h)ˣ`:
`v₂(orderOf (g ^ k)) + v₂(gcd (h - 1) k) = v₂(h - 1)`. -/
private theorem padicValNat_two_orderOf_gen_pow {h : ℕ} [Fact h.Prime] {g : (ZMod h)ˣ}
    (hg : orderOf g = h - 1) (k : ℕ) :
    padicValNat 2 (orderOf (g ^ k)) + padicValNat 2 (Nat.gcd (h - 1) k) =
      padicValNat 2 (h - 1) := by
  have hhp : h.Prime := Fact.out
  have hm_pos : 0 < h - 1 := by have := hhp.two_le; omega
  rw [orderOf_gen_pow hg]
  have hdvd : Nat.gcd (h - 1) k ∣ h - 1 := Nat.gcd_dvd_left _ _
  have hgcd_pos : 0 < Nat.gcd (h - 1) k := Nat.gcd_pos_of_pos_left k hm_pos
  have hdiv_pos : 0 < (h - 1) / Nat.gcd (h - 1) k :=
    Nat.div_pos (Nat.le_of_dvd hm_pos hdvd) hgcd_pos
  rw [← padicValNat_two_mul hdiv_pos.ne' hgcd_pos.ne', Nat.div_mul_cancel hdvd]

/-- For an odd prime `h` and `u : (ZMod h)ˣ`, `u` is a quadratic residue iff
`padicValNat 2 (orderOf u) < padicValNat 2 (h - 1)` (`main.tex:589-590, 656`). -/
theorem isSquare_units_iff_padicValNat_orderOf_lt {h : ℕ} [Fact h.Prime] (h2 : h ≠ 2)
    (u : (ZMod h)ˣ) :
    IsSquare u ↔ padicValNat 2 (orderOf u) < padicValNat 2 (h - 1) := by
  obtain ⟨g, hg⟩ := exists_generator_zmod_units h
  have hhp : h.Prime := Fact.out
  have hm_pos : 0 < h - 1 := by have := hhp.two_le; omega
  have hc_pos : 1 ≤ padicValNat 2 (h - 1) := by
    have hev : 2 ∣ h - 1 := by have := hhp.eq_two_or_odd.resolve_left h2; omega
    exact (one_le_padicValNat_two_iff hm_pos.ne').mpr hev
  -- Write `u = g ^ k` for some `k ∈ range (h - 1)`.
  have hmem : ∃ k : ℕ, k < h - 1 ∧ g ^ k = u := by
    have : NeZero (h - 1) := ⟨hm_pos.ne'⟩
    obtain ⟨k, hk⟩ := (zmod_pow_gen_bijective hg).2 u
    exact ⟨k.val, k.val_lt, hk⟩
  rcases hmem with ⟨k, hk_lt, rfl⟩
  -- `IsSquare (g ^ k) ↔ Even k`.
  have hsq_iff : IsSquare (g ^ k) ↔ Even k := by
    constructor
    · rintro ⟨v, hv⟩
      have : NeZero (h - 1) := ⟨hm_pos.ne'⟩
      obtain ⟨m, hm⟩ := (zmod_pow_gen_bijective hg).2 v
      rw [← hm, ← pow_add] at hv
      have hmod := (pow_eq_pow_iff_modEq (x := g)).mp hv
      rw [hg] at hmod
      have hev_h : 2 ∣ h - 1 := by have := hhp.eq_two_or_odd.resolve_left h2; omega
      have h2k : k ≡ m.val + m.val [MOD 2] := hmod.of_dvd hev_h
      rw [Nat.ModEq, ← two_mul, Nat.mul_mod_right] at h2k
      exact Nat.even_iff.mpr h2k
    · rintro ⟨m, rfl⟩
      exact ⟨g ^ m, by rw [pow_add]⟩
  -- `padicValNat 2 (orderOf (g ^ k)) < padicValNat 2 (h - 1) ↔ Even k`.
  have hval_iff : padicValNat 2 (orderOf (g ^ k)) < padicValNat 2 (h - 1) ↔ Even k := by
    have hgcd_pos : 0 < Nat.gcd (h - 1) k := Nat.gcd_pos_of_pos_left k hm_pos
    have hv_add := padicValNat_two_orderOf_gen_pow hg k
    have h2_dvd_gcd : 2 ∣ Nat.gcd (h - 1) k ↔ Even k := by
      have hev_h : 2 ∣ h - 1 := by have := hhp.eq_two_or_odd.resolve_left h2; omega
      rw [Nat.dvd_gcd_iff, and_iff_right hev_h, even_iff_two_dvd]
    have hv_gcd_pos : 1 ≤ padicValNat 2 (Nat.gcd (h - 1) k) ↔ 2 ∣ Nat.gcd (h - 1) k :=
      one_le_padicValNat_two_iff hgcd_pos.ne'
    rw [← h2_dvd_gcd, ← hv_gcd_pos]
    omega
  exact hsq_iff.trans hval_iff.symm

/-- For every unit `u : (ZMod h)ˣ`, `v₂(orderOf u) ≤ v₂(h - 1)`. -/
theorem padicValNat_orderOf_le {h : ℕ} [Fact h.Prime] (u : (ZMod h)ˣ) :
    padicValNat 2 (orderOf u) ≤ padicValNat 2 (h - 1) := by
  have hhp : h.Prime := Fact.out
  have hm_pos : 0 < h - 1 := by have := hhp.two_le; omega
  have hdvd : orderOf u ∣ h - 1 := by
    have h1 := orderOf_dvd_card (x := u)
    rwa [ZMod.card_units] at h1
  exact padicValNat_two_le_of_dvd (orderOf_pos u).ne' hm_pos.ne' hdvd

/-- A unit `u : (ZMod h)ˣ` is a quadratic non-residue iff `v₂(orderOf u) = v₂(h - 1)`
(`main.tex:590`). -/
theorem not_isSquare_units_iff_padicValNat_orderOf_eq {h : ℕ} [Fact h.Prime] (h2 : h ≠ 2)
    (u : (ZMod h)ˣ) :
    ¬ IsSquare u ↔ padicValNat 2 (orderOf u) = padicValNat 2 (h - 1) := by
  rw [isSquare_units_iff_padicValNat_orderOf_lt h2]
  have hle := padicValNat_orderOf_le u
  omega

/-- Helper: `2 ^ e ∣ m ↔ e ≤ padicValNat 2 m` for positive `m`. -/
private theorem two_pow_dvd_iff_le_padicValNat {m e : ℕ} (hm : m ≠ 0) :
    2 ^ e ∣ m ↔ e ≤ padicValNat 2 m := by
  rw [← factorization_two_eq_padicValNat, Nat.prime_two.pow_dvd_iff_le_factorization hm]

/-- Helper: `padicValNat 2 (orderOf (g ^ k)) = 0 ↔ 2 ^ padicValNat 2 (h - 1) ∣ k`. -/
private theorem padicValNat_orderOf_gen_pow_eq_zero_iff {h : ℕ} [Fact h.Prime] {g : (ZMod h)ˣ}
    (hg : orderOf g = h - 1) (k : ℕ) :
    padicValNat 2 (orderOf (g ^ k)) = 0 ↔ 2 ^ padicValNat 2 (h - 1) ∣ k := by
  have hhp : h.Prime := Fact.out
  have hm_pos : 0 < h - 1 := by have := hhp.two_le; omega
  set c := padicValNat 2 (h - 1)
  have hgcd_pos : 0 < Nat.gcd (h - 1) k := Nat.gcd_pos_of_pos_left k hm_pos
  have hv_add : padicValNat 2 (orderOf (g ^ k)) + padicValNat 2 (Nat.gcd (h - 1) k) = c :=
    padicValNat_two_orderOf_gen_pow hg k
  have h2c_h : 2 ^ c ∣ h - 1 := (two_pow_dvd_iff_le_padicValNat hm_pos.ne').mpr le_rfl
  constructor
  · intro h0
    have hge : c ≤ padicValNat 2 (Nat.gcd (h - 1) k) := by omega
    have h2c_gcd : 2 ^ c ∣ Nat.gcd (h - 1) k :=
      (two_pow_dvd_iff_le_padicValNat hgcd_pos.ne').mpr hge
    exact h2c_gcd.trans (Nat.gcd_dvd_right _ _)
  · intro h2c_k
    have h2c_gcd : 2 ^ c ∣ Nat.gcd (h - 1) k := Nat.dvd_gcd h2c_h h2c_k
    have hge : c ≤ padicValNat 2 (Nat.gcd (h - 1) k) :=
      (two_pow_dvd_iff_le_padicValNat hgcd_pos.ne').mp h2c_gcd
    omega

/-- Helper: for `1 ≤ l ≤ c`, `v₂(orderOf (g ^ k)) = l ↔ 2^(c - l) ∣ k ∧ ¬ 2^(c - l + 1) ∣ k`. -/
private theorem padicValNat_orderOf_gen_pow_eq_iff {h : ℕ} [Fact h.Prime] {g : (ZMod h)ˣ}
    (hg : orderOf g = h - 1) {l : ℕ} (hl1 : 1 ≤ l) (hlc : l ≤ padicValNat 2 (h - 1)) (k : ℕ) :
    padicValNat 2 (orderOf (g ^ k)) = l ↔
      2 ^ (padicValNat 2 (h - 1) - l) ∣ k ∧ ¬ 2 ^ (padicValNat 2 (h - 1) - l + 1) ∣ k := by
  have hhp : h.Prime := Fact.out
  have hm_pos : 0 < h - 1 := by have := hhp.two_le; omega
  set c := padicValNat 2 (h - 1)
  have hgcd_pos : 0 < Nat.gcd (h - 1) k := Nat.gcd_pos_of_pos_left k hm_pos
  have hv_add : padicValNat 2 (orderOf (g ^ k)) + padicValNat 2 (Nat.gcd (h - 1) k) = c :=
    padicValNat_two_orderOf_gen_pow hg k
  have h2_le_h : 2 ^ (c - l + 1) ∣ h - 1 :=
    (two_pow_dvd_iff_le_padicValNat hm_pos.ne').mpr (by omega)
  have h2_le_h' : 2 ^ (c - l) ∣ h - 1 :=
    (two_pow_dvd_iff_le_padicValNat hm_pos.ne').mpr (by omega)
  constructor
  · intro hl
    have hvg : padicValNat 2 (Nat.gcd (h - 1) k) = c - l := by omega
    refine ⟨((two_pow_dvd_iff_le_padicValNat hgcd_pos.ne').mpr (by omega)).trans
      (Nat.gcd_dvd_right _ _), ?_⟩
    intro hdiv_next
    have hgcd_next : 2 ^ (c - l + 1) ∣ Nat.gcd (h - 1) k := Nat.dvd_gcd h2_le_h hdiv_next
    have hge := (two_pow_dvd_iff_le_padicValNat hgcd_pos.ne').mp hgcd_next
    omega
  · rintro ⟨hd1, hnd2⟩
    have hgcd1 : 2 ^ (c - l) ∣ Nat.gcd (h - 1) k := Nat.dvd_gcd h2_le_h' hd1
    have hge := (two_pow_dvd_iff_le_padicValNat hgcd_pos.ne').mp hgcd1
    have hlt : padicValNat 2 (Nat.gcd (h - 1) k) < c - l + 1 := by
      by_contra hnot
      have hgcd2 : 2 ^ (c - l + 1) ∣ Nat.gcd (h - 1) k :=
        (two_pow_dvd_iff_le_padicValNat hgcd_pos.ne').mpr (by omega)
      exact hnd2 (hgcd2.trans (Nat.gcd_dvd_right _ _))
    omega

/-- Exact count of elements in `(ZMod h)ˣ` with odd order (`v₂(orderOf u) = 0`) is
`d = oddPart (h - 1)` (`main.tex:587`). -/
theorem card_units_padicValNat_orderOf_zero {h : ℕ} [Fact h.Prime] :
    (Finset.univ.filter fun u : (ZMod h)ˣ ↦ padicValNat 2 (orderOf u) = 0).card =
      oddPart (h - 1) := by
  obtain ⟨g, hg⟩ := exists_generator_zmod_units h
  have hhp : h.Prime := Fact.out
  have hm_pos : 0 < h - 1 := by have := hhp.two_le; omega
  set c := padicValNat 2 (h - 1)
  set d := oddPart (h - 1)
  have hfac : d * 2 ^ c = h - 1 := oddPart_mul_pow_padicValNat (h - 1)
  have : NeZero (h - 1) := ⟨hm_pos.ne'⟩
  have hbij_all := zmod_pow_gen_bijective hg
  symm
  rw [← Finset.card_range d]
  refine Finset.card_bij (fun j _ ↦ g ^ (2 ^ c * j)) ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (padicValNat_orderOf_gen_pow_eq_zero_iff hg _).mpr (dvd_mul_right _ _)
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    have hlt₁ : 2 ^ c * j₁ < h - 1 := by
      rw [← hfac, mul_comm]; exact Nat.mul_lt_mul_of_pos_right hj₁ (by positivity)
    have hlt₂ : 2 ^ c * j₂ < h - 1 := by
      rw [← hfac, mul_comm]; exact Nat.mul_lt_mul_of_pos_right hj₂ (by positivity)
    have hmod := (pow_eq_pow_iff_modEq (x := g)).mp heq
    rw [hg, Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmod
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨k, rfl⟩ := hbij_all.2 u
    have hdiv : 2 ^ c ∣ k.val := (padicValNat_orderOf_gen_pow_eq_zero_iff hg k.val).mp hu
    rcases hdiv with ⟨j, hj⟩
    refine ⟨j, Finset.mem_range.mpr ?_, by rw [← hj]⟩
    have hk_lt : 2 ^ c * j < d * 2 ^ c := by rw [← hj, hfac]; exact k.val_lt
    rw [mul_comm d (2 ^ c)] at hk_lt
    exact Nat.lt_of_mul_lt_mul_left hk_lt

/-- Exact count of elements in `(ZMod h)ˣ` with `v₂(orderOf u) = l` for `1 ≤ l ≤ c` is
`2 ^ (l - 1) * oddPart (h - 1)` (`main.tex:585-586`). -/
theorem card_units_padicValNat_orderOf_eq {h : ℕ} [Fact h.Prime] {l : ℕ}
    (hl1 : 1 ≤ l) (hlc : l ≤ padicValNat 2 (h - 1)) :
    (Finset.univ.filter fun u : (ZMod h)ˣ ↦ padicValNat 2 (orderOf u) = l).card =
      2 ^ (l - 1) * oddPart (h - 1) := by
  obtain ⟨g, hg⟩ := exists_generator_zmod_units h
  have hhp : h.Prime := Fact.out
  have hm_pos : 0 < h - 1 := by have := hhp.two_le; omega
  set c := padicValNat 2 (h - 1)
  set d := oddPart (h - 1)
  have hfac : d * 2 ^ c = h - 1 := oddPart_mul_pow_padicValNat (h - 1)
  have : NeZero (h - 1) := ⟨hm_pos.ne'⟩
  have hbij_all := zmod_pow_gen_bijective hg
  have hpow_split : 2 ^ (c - l) * (2 * (2 ^ (l - 1) * d)) = h - 1 := by
    rw [← hfac]
    have h2 : 2 ^ (c - l) * (2 * 2 ^ (l - 1)) = 2 ^ c := by
      rw [← pow_succ', show l - 1 + 1 = l by omega, ← pow_add, show c - l + l = c by omega]
    calc
      2 ^ (c - l) * (2 * (2 ^ (l - 1) * d)) = d * (2 ^ (c - l) * (2 * 2 ^ (l - 1))) := by ring
      _ = d * 2 ^ c := by rw [h2]
  symm
  rw [← Finset.card_range (2 ^ (l - 1) * d)]
  refine Finset.card_bij (fun j _ ↦ g ^ (2 ^ (c - l) * (2 * j + 1))) ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine (padicValNat_orderOf_gen_pow_eq_iff hg hl1 hlc _).mpr ⟨dvd_mul_right _ _, ?_⟩
    rw [pow_succ, mul_dvd_mul_iff_left (by positivity : 2 ^ (c - l) ≠ 0)]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    have hlt₁ : 2 ^ (c - l) * (2 * j₁ + 1) < h - 1 := by
      rw [← hpow_split]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    have hlt₂ : 2 ^ (c - l) * (2 * j₂ + 1) < h - 1 := by
      rw [← hpow_split]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    have hmod := (pow_eq_pow_iff_modEq (x := g)).mp heq
    rw [hg, Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
    have h1 := Nat.eq_of_mul_eq_mul_left (by positivity) hmod
    omega
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨k, rfl⟩ := hbij_all.2 u
    obtain ⟨⟨m, hm⟩, hnd⟩ := (padicValNat_orderOf_gen_pow_eq_iff hg hl1 hlc k.val).mp hu
    have hodd_m : ¬ 2 ∣ m := by
      intro ⟨t, ht⟩
      apply hnd
      refine ⟨t, ?_⟩
      rw [hm, ht, pow_succ]; ring
    refine ⟨m / 2, Finset.mem_range.mpr ?_, ?_⟩
    · have hk_lt : 2 ^ (c - l) * m < 2 ^ (c - l) * (2 * (2 ^ (l - 1) * d)) := by
        rw [← hm, hpow_split]; exact k.val_lt
      have hm_lt := Nat.lt_of_mul_lt_mul_left hk_lt
      omega
    · have hm_eq : 2 * (m / 2) + 1 = m := by omega
      rw [hm_eq, ← hm]

/-! ### Table 3 (`tb:qc4`): Counting failing pairs in the four square/non-square cosets -/

/-- Helper: cardinality of pairs `(u, v)` with equal 2-adic order valuations `l ∈ S`. -/
private theorem card_prod_padicValNat_eq_sum {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (S : Finset ℕ) :
    (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
      padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2) ∧
        padicValNat 2 (orderOf x.1) ∈ S).card =
      ∑ l ∈ S,
        (Finset.univ.filter fun u : (ZMod p)ˣ ↦ padicValNat 2 (orderOf u) = l).card *
        (Finset.univ.filter fun v : (ZMod q)ˣ ↦ padicValNat 2 (orderOf v) = l).card := by
  have hpart :
      (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
        padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2) ∧
          padicValNat 2 (orderOf x.1) ∈ S) =
      S.biUnion fun l ↦
        (Finset.univ.filter fun u : (ZMod p)ˣ ↦ padicValNat 2 (orderOf u) = l) ×ˢ
        (Finset.univ.filter fun v : (ZMod q)ˣ ↦ padicValNat 2 (orderOf v) = l) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product]
    constructor
    · rintro ⟨heq, hmem⟩; exact ⟨_, hmem, rfl, heq.symm⟩
    · rintro ⟨l, hmem, rfl, hv⟩; exact ⟨hv.symm, hmem⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun l _ ↦ Finset.card_product _ _
  · intro l₁ _ l₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.1.symm.trans h2.1)

/-- Table 3 (`tb:qc4`), bottom-right cell (`k_p` odd, `k_q` odd): failing pairs equal
`4^(c_q - 1) * d_p * d_q * δ_{c_p, c_q}` (`main.tex:604-607, 624`). -/
theorem card_fail_odd_odd {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
      ¬ IsSquare x.1 ∧ ¬ IsSquare x.2 ∧
        padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)).card =
      if padicValNat 2 (p - 1) = padicValNat 2 (q - 1) then
        4 ^ (padicValNat 2 (q - 1) - 1) * oddPart (p - 1) * oddPart (q - 1)
      else 0 := by
  have hhp : p.Prime := Fact.out
  have hhq : q.Prime := Fact.out
  set cp := padicValNat 2 (p - 1)
  set cq := padicValNat 2 (q - 1)
  have hcp1 : 1 ≤ cp := by
    have hev : 2 ∣ p - 1 := by have := hhp.eq_two_or_odd.resolve_left hp2; omega
    have hm : 0 < p - 1 := by have := hhp.two_le; omega
    exact (one_le_padicValNat_two_iff hm.ne').mpr hev
  have hcq1 : 1 ≤ cq := by
    have hev : 2 ∣ q - 1 := by have := hhq.eq_two_or_odd.resolve_left hq2; omega
    have hm : 0 < q - 1 := by have := hhq.two_le; omega
    exact (one_le_padicValNat_two_iff hm.ne').mpr hev
  split_ifs with heq
  · have hfilt :
        (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
          ¬ IsSquare x.1 ∧ ¬ IsSquare x.2 ∧
            padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)) =
        (Finset.univ.filter fun u : (ZMod p)ˣ ↦ padicValNat 2 (orderOf u) = cp) ×ˢ
        (Finset.univ.filter fun v : (ZMod q)ˣ ↦ padicValNat 2 (orderOf v) = cq) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        not_isSquare_units_iff_padicValNat_orderOf_eq hp2,
        not_isSquare_units_iff_padicValNat_orderOf_eq hq2]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h1.trans (heq.trans h2.symm)⟩⟩
    rw [hfilt, Finset.card_product, card_units_padicValNat_orderOf_eq hcp1 le_rfl,
      card_units_padicValNat_orderOf_eq hcq1 le_rfl, heq]
    have h4 : 2 ^ (cq - 1) * 2 ^ (cq - 1) = 4 ^ (cq - 1) := by
      rw [← mul_pow]; norm_num
    calc
      2 ^ (cq - 1) * oddPart (p - 1) * (2 ^ (cq - 1) * oddPart (q - 1))
        = (2 ^ (cq - 1) * 2 ^ (cq - 1)) * oddPart (p - 1) * oddPart (q - 1) := by ring
      _ = 4 ^ (cq - 1) * oddPart (p - 1) * oddPart (q - 1) := by rw [h4]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨u, v⟩ _
    simp only [not_isSquare_units_iff_padicValNat_orderOf_eq hp2,
      not_isSquare_units_iff_padicValNat_orderOf_eq hq2]
    rintro ⟨h1, h2, h3⟩
    exact heq (h1.symm.trans (h3.trans h2))

/-- Table 3 (`tb:qc4`), bottom-left cell (`k_p` odd, `k_q` even): `0` failing pairs when `c_q ≤ c_p`
(`main.tex:609, 624`). -/
theorem card_fail_odd_even {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) :
    (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
      ¬ IsSquare x.1 ∧ IsSquare x.2 ∧
        padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨u, v⟩ _
  simp only [not_isSquare_units_iff_padicValNat_orderOf_eq hp2,
    isSquare_units_iff_padicValNat_orderOf_lt hq2]
  rintro ⟨h1, h2, h3⟩
  omega

/-- Table 3 (`tb:qc4`), top-right cell (`k_p` even, `k_q` odd): failing pairs equal
`4^(c_q - 1) * d_p * d_q * (1 - δ_{c_p, c_q})` when `c_q ≤ c_p` (`main.tex:622`). -/
theorem card_fail_even_odd {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) :
    (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
      IsSquare x.1 ∧ ¬ IsSquare x.2 ∧
        padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)).card =
      if padicValNat 2 (p - 1) = padicValNat 2 (q - 1) then 0
      else 4 ^ (padicValNat 2 (q - 1) - 1) * oddPart (p - 1) * oddPart (q - 1) := by
  have hhq : q.Prime := Fact.out
  set cp := padicValNat 2 (p - 1)
  set cq := padicValNat 2 (q - 1)
  have hcq1 : 1 ≤ cq := by
    have hev : 2 ∣ q - 1 := by have := hhq.eq_two_or_odd.resolve_left hq2; omega
    have hm : 0 < q - 1 := by have := hhq.two_le; omega
    exact (one_le_padicValNat_two_iff hm.ne').mpr hev
  split_ifs with heq
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨u, v⟩ _
    simp only [isSquare_units_iff_padicValNat_orderOf_lt hp2,
      not_isSquare_units_iff_padicValNat_orderOf_eq hq2]
    rintro ⟨h1, h2, h3⟩
    omega
  · have hlt : cq < cp := by omega
    have hfilt :
        (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
          IsSquare x.1 ∧ ¬ IsSquare x.2 ∧
            padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)) =
        (Finset.univ.filter fun u : (ZMod p)ˣ ↦ padicValNat 2 (orderOf u) = cq) ×ˢ
        (Finset.univ.filter fun v : (ZMod q)ˣ ↦ padicValNat 2 (orderOf v) = cq) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        isSquare_units_iff_padicValNat_orderOf_lt hp2,
        not_isSquare_units_iff_padicValNat_orderOf_eq hq2]
      exact ⟨fun ⟨_, h2, h3⟩ ↦ ⟨h3.trans h2, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ hlt, h2, h1.trans h2.symm⟩⟩
    rw [hfilt, Finset.card_product, card_units_padicValNat_orderOf_eq hcq1 hc,
      card_units_padicValNat_orderOf_eq hcq1 le_rfl]
    have h4 : 2 ^ (cq - 1) * 2 ^ (cq - 1) = 4 ^ (cq - 1) := by
      rw [← mul_pow]; norm_num
    calc
      2 ^ (cq - 1) * oddPart (p - 1) * (2 ^ (cq - 1) * oddPart (q - 1))
        = (2 ^ (cq - 1) * 2 ^ (cq - 1)) * oddPart (p - 1) * oddPart (q - 1) := by ring
      _ = 4 ^ (cq - 1) * oddPart (p - 1) * oddPart (q - 1) := by rw [h4]

/-- Geometric sum helper: `3 * ∑ j ∈ range n, 4 ^ j + 1 = 4 ^ n`. -/
private theorem three_mul_sum_four_pow (n : ℕ) :
    3 * (∑ j ∈ Finset.range n, 4 ^ j) + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    omega

/-- Table 3 (`tb:qc4`), top-left cell including `(1, 1)` (`k_p` even, `k_q` even):
`3 * card = S + 2 * d_p * d_q`, where `S = 4^(c_q - 1) * d_p * d_q`. -/
theorem three_mul_card_fail_even_even {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) :
    3 * (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
      IsSquare x.1 ∧ IsSquare x.2 ∧
        padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)).card =
      4 ^ (padicValNat 2 (q - 1) - 1) * oddPart (p - 1) * oddPart (q - 1) +
        2 * oddPart (p - 1) * oddPart (q - 1) := by
  have hhq : q.Prime := Fact.out
  set cp := padicValNat 2 (p - 1)
  set cq := padicValNat 2 (q - 1)
  have hcq1 : 1 ≤ cq := by
    have hev : 2 ∣ q - 1 := by have := hhq.eq_two_or_odd.resolve_left hq2; omega
    have hm : 0 < q - 1 := by have := hhq.two_le; omega
    exact (one_le_padicValNat_two_iff hm.ne').mpr hev
  have hfilt :
      (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
        IsSquare x.1 ∧ IsSquare x.2 ∧
          padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)) =
      (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
        padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2) ∧
          padicValNat 2 (orderOf x.1) ∈ Finset.range cq) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      isSquare_units_iff_padicValNat_orderOf_lt hp2,
      isSquare_units_iff_padicValNat_orderOf_lt hq2]
    omega
  rw [hfilt, card_prod_padicValNat_eq_sum]
  have hrange : Finset.range cq = insert 0 (Finset.Ico 1 cq) := by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), card_units_padicValNat_orderOf_zero,
    card_units_padicValNat_orderOf_zero]
  have hIco_sum :
      ∑ l ∈ Finset.Ico 1 cq,
        (Finset.univ.filter fun u : (ZMod p)ˣ ↦ padicValNat 2 (orderOf u) = l).card *
        (Finset.univ.filter fun v : (ZMod q)ˣ ↦ padicValNat 2 (orderOf v) = l).card =
      (∑ j ∈ Finset.range (cq - 1), 4 ^ j) * (oddPart (p - 1) * oddPart (q - 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun l _ ↦ l - 1) (fun l hl ↦ ?_) (fun l₁ hl₁ l₂ hl₂ h ↦ ?_)
      (fun j hj ↦ ⟨j + 1, ?_, by omega⟩) (fun l hl ↦ ?_)
    · simp only [Finset.mem_Ico, Finset.mem_range] at hl ⊢; omega
    · simp only [Finset.mem_Ico] at hl₁ hl₂; omega
    · simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
    · simp only [Finset.mem_Ico] at hl
      rw [card_units_padicValNat_orderOf_eq hl.1 (by omega),
        card_units_padicValNat_orderOf_eq hl.1 (by omega)]
      have h4 : 2 ^ (l - 1) * 2 ^ (l - 1) = 4 ^ (l - 1) := by rw [← mul_pow]; norm_num
      calc
        2 ^ (l - 1) * oddPart (p - 1) * (2 ^ (l - 1) * oddPart (q - 1))
          = (2 ^ (l - 1) * 2 ^ (l - 1)) * (oddPart (p - 1) * oddPart (q - 1)) := by ring
        _ = 4 ^ (l - 1) * (oddPart (p - 1) * oddPart (q - 1)) := by rw [h4]
  rw [hIco_sum]
  have hgeom := three_mul_sum_four_pow (cq - 1)
  calc
    3 * (oddPart (p - 1) * oddPart (q - 1) +
        (∑ j ∈ Finset.range (cq - 1), 4 ^ j) * (oddPart (p - 1) * oddPart (q - 1)))
      = (3 * (∑ j ∈ Finset.range (cq - 1), 4 ^ j) + 1 + 2) *
          (oddPart (p - 1) * oddPart (q - 1)) := by ring
    _ = (4 ^ (cq - 1) + 2) * (oddPart (p - 1) * oddPart (q - 1)) := by rw [hgeom]
    _ = 4 ^ (cq - 1) * oddPart (p - 1) * oddPart (q - 1) +
          2 * oddPart (p - 1) * oddPart (q - 1) := by ring

/-- Table 3 (`tb:qc4`), top-left cell excluding `(1, 1)` (`k_p` even, `k_q` even, `b ≠ 1`):
`card = (1/3) S + (2/3) d_p d_q - 1` (`main.tex:610-611, 622`). -/
theorem card_fail_even_even_ne_one {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hc : padicValNat 2 (q - 1) ≤ padicValNat 2 (p - 1)) :
    ((Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
      IsSquare x.1 ∧ IsSquare x.2 ∧ x ≠ (1, 1) ∧
        padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)).card : ℝ) =
      (1 / 3 : ℝ) * (4 ^ (padicValNat 2 (q - 1) - 1) * oddPart (p - 1) * oddPart (q - 1) : ℕ) +
      (2 / 3 : ℝ) * (oddPart (p - 1) * oddPart (q - 1) : ℕ) - 1 := by
  set A := Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
    IsSquare x.1 ∧ IsSquare x.2 ∧ padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)
  have h1mem : ((1 : (ZMod p)ˣ), (1 : (ZMod q)ˣ)) ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨1, by simp⟩, ⟨1, by simp⟩, by simp⟩
  have herase :
      (Finset.univ.filter fun x : (ZMod p)ˣ × (ZMod q)ˣ ↦
        IsSquare x.1 ∧ IsSquare x.2 ∧ x ≠ (1, 1) ∧
          padicValNat 2 (orderOf x.1) = padicValNat 2 (orderOf x.2)) =
      A.erase (1, 1) := by
    ext x
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    tauto
  rw [herase, Finset.card_erase_of_mem h1mem]
  have hpos : 1 ≤ A.card := Finset.one_le_card.mpr ⟨(1, 1), h1mem⟩
  have h3 := three_mul_card_fail_even_even hp2 hq2 hc
  have h3R : (3 : ℝ) * (A.card : ℝ) =
      ((4 ^ (padicValNat 2 (q - 1) - 1) * oddPart (p - 1) * oddPart (q - 1) : ℕ) : ℝ) +
      2 * ((oddPart (p - 1) * oddPart (q - 1) : ℕ) : ℝ) := by
    have hnat : 3 * A.card =
        4 ^ (padicValNat 2 (q - 1) - 1) * oddPart (p - 1) * oddPart (q - 1) +
        2 * (oddPart (p - 1) * oddPart (q - 1)) := by
      rw [h3]; ring
    exact_mod_cast hnat
  rw [Nat.cast_sub hpos, Nat.cast_one]
  linarith

end Papers.arxiv_2111_13856
