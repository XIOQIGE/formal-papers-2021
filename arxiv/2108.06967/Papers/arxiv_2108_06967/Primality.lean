module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Roman'kov, "Multiparty secret
   sharing based on hidden multipliers", arXiv:2108.06967, https://arxiv.org/abs/2108.06967.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.ZMod.CRTUnits
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.NumberTheory.Primality.Witness
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primality Criteria and Prescribed-Order Subgroups (Section 2)

Formalization of Section 2 (`sec:2`, `main.tex:81-176`) of Vitaly Roman'kov,
*Multiparty secret sharing based on hidden multipliers* (`arXiv:2108.06967`).

## Main definitions

* `Papers.arxiv_2108_06967.IsPocklingtonWitness`: witness predicate
  `a ^ (n - 1) ≡ 1 [ZMOD n] ∧ Int.gcd (a ^ r - 1) n = 1` from Proposition 1 (`pro:1`).

## Main results

* `Papers.arxiv_2108_06967.pocklington_prime`: Proposition 1 (`pro:1`, `main.tex:85-97`),
  part 1 (Pocklington's primality test for `n = 1 + r * q` with `r < q`).
* `Papers.arxiv_2108_06967.maurer_prime`: Maurer's extended step bound (`main.tex:105-127`,
  `r < 4 * q + 4`, covering `q ≤ r ≤ 4 * q + 2` for odd prime `q` and even positive `r`).
* `Papers.arxiv_2108_06967.pocklington_witness_card` and
  `Papers.arxiv_2108_06967.pocklington_witness_prob`: Proposition 1 (`pro:1`), part 2 — exact
  count `r * (q - 1)` and uniform probability `(q - 1) / q` on `{1, ..., n - 1}`.
* `Papers.arxiv_2108_06967.maurer_bad_base_card`,
  `Papers.arxiv_2108_06967.maurer_bad_base_prob`, and
  `Papers.arxiv_2108_06967.maurer_quadratic_growth`: Maurer's interval `{2, ..., n - 2}` failure
  count `r - 2`, failure probability `(r - 2) / (n - 3) < 1 / q`, and quadratic growth `q ^ 2 < n`
  (`main.tex:131-148`).
* `Papers.arxiv_2108_06967.orderOf_generator_pow_div`,
  `Papers.arxiv_2108_06967.exists_cyclic_subgroups_zmod_units`,
  `Papers.arxiv_2108_06967.coprime_sub_one_of_dvd`,
  `Papers.arxiv_2108_06967.coprime_add_one_of_dvd`, and
  `Papers.arxiv_2108_06967.zmod_units_mul_equiv_prod`: construction of cyclic subgroups of
  prescribed orders in `(ZMod p)ˣ` and CRT extension to `(ZMod (p * q))ˣ` (`main.tex:168-175`).
-/

public section

namespace Papers.arxiv_2108_06967

/-- The Pocklington / Maurer witness predicate from Proposition 1 (`pro:1`, `main.tex:92`):
`a ^ (n - 1) ≡ 1 [ZMOD n]` and `gcd(a ^ r - 1, n) = 1`. -/
def IsPocklingtonWitness (n r : ℕ) (a : ℤ) : Prop :=
  a ^ (n - 1) ≡ 1 [ZMOD (n : ℤ)] ∧ Int.gcd (a ^ r - 1) n = 1

instance instDecidableIsPocklingtonWitness (n r : ℕ) (a : ℤ) :
    Decidable (IsPocklingtonWitness n r a) :=
  inferInstanceAs (Decidable (a ^ (n - 1) ≡ 1 [ZMOD (n : ℤ)] ∧ Int.gcd (a ^ r - 1) n = 1))

private lemma prime_dvd_sub_one_of_pocklingtonWitness {n r q p : ℕ} {a : ℤ}
    (hn : n = 1 + r * q) (hq : q.Prime) (hp : p.Prime) (hpn : p ∣ n)
    (hw : IsPocklingtonWitness n r a) : q ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn_sub : n - 1 = r * q := by omega
  -- Cast `a ^ (n - 1) ≡ 1 [ZMOD n]` to `ZMod p`.
  have hpow_zmod : (a : ZMod p) ^ (r * q) = 1 := by
    have h1 : a ^ (r * q) ≡ 1 [ZMOD (n : ℤ)] := hn_sub ▸ hw.1
    have h2 : (p : ℤ) ∣ a ^ (r * q) - 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpn) h1.symm.dvd
    have h3 : ((a ^ (r * q) - 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h2
    push_cast at h3
    exact sub_eq_zero.mp h3
  -- Since `gcd(a ^ r - 1, n) = 1` and `p ∣ n`, `p` does not divide `a ^ r - 1`.
  have hr_ne : (a : ZMod p) ^ r ≠ 1 := by
    intro heq
    have hsub : ((a ^ r - 1 : ℤ) : ZMod p) = 0 := by
      push_cast
      exact sub_eq_zero.mpr heq
    have hp_dvd_sub : (p : ℤ) ∣ a ^ r - 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hsub
    have hp_dvd_gcd : p ∣ Int.gcd (a ^ r - 1) n :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hp_dvd_sub) hpn
    rw [hw.2] at hp_dvd_gcd
    exact hp.not_dvd_one hp_dvd_gcd
  -- Therefore `(a : ZMod p) ≠ 0`, so it lifts to `(ZMod p)ˣ`.
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h0
    have h0' : (a : ZMod p) ^ (r * q) = 0 := by
      rw [h0, zero_pow (by
        intro hrq0
        have hr0 : r = 0 := (mul_eq_zero.mp hrq0).resolve_right hq.ne_zero
        simp only [hr0, pow_zero, ne_eq, not_true_eq_false] at hr_ne)]
    rw [hpow_zmod] at h0'
    exact one_ne_zero h0'
  set u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha_ne
  have hu_pow : u ^ (r * q) = 1 := by
    ext
    simpa only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using hpow_zmod
  have hu_r : u ^ r ≠ 1 := by
    intro h
    apply hr_ne
    have hv := congrArg Units.val h
    simpa only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using hv
  have hdvd_rq : orderOf u ∣ r * q := orderOf_dvd_of_pow_eq_one hu_pow
  have hndvd_r : ¬ orderOf u ∣ r := fun h ↦ hu_r (orderOf_dvd_iff_pow_eq_one.mp h)
  have hq_dvd_ord : q ∣ orderOf u := by
    by_contra hq_ndvd
    have hcop : Nat.Coprime (orderOf u) q := (hq.coprime_iff_not_dvd.mpr hq_ndvd).symm
    exact hndvd_r (hcop.dvd_of_dvd_mul_right hdvd_rq)
  -- Also `orderOf u ∣ p - 1` by Fermat's Little Theorem in `(ZMod p)ˣ`.
  have hord_dvd_p : orderOf u ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.units_pow_card_sub_one_eq_one p u)
  exact dvd_trans hq_dvd_ord hord_dvd_p

/-- Proposition 1 (`pro:1`, `main.tex:85-97`), part 1 (Pocklington's primality criterion):
if `n = 1 + r * q` with `q` prime, `0 < r < q`, and there exists `a : ℤ` satisfying
`a ^ (n - 1) ≡ 1 [ZMOD n]` and `gcd(a ^ r - 1, n) = 1`, then `n` is prime. -/
theorem pocklington_prime {n r q : ℕ} {a : ℤ}
    (hn : n = 1 + r * q) (hq : q.Prime) (hr_pos : 0 < r) (hrq : r < q)
    (hw : IsPocklingtonWitness n r a) : n.Prime := by
  have hn_ne_one : n ≠ 1 := by
    have := hq.two_le
    nlinarith
  by_contra hnp
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn_ne_one
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hq_dvd : q ∣ p - 1 := prime_dvd_sub_one_of_pocklingtonWitness hn hq hp hpn hw
  have hp_gt : q < p := by
    have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hle : q ≤ p - 1 := Nat.le_of_dvd hpos hq_dvd
    omega
  have hp_sq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hq2 : 2 ≤ q := hq.two_le
  nlinarith

/-- Maurer's step primality criterion (`main.tex:105-127`): for an odd prime `q`, an even positive
integer `r < 4 * q + 4` (in particular, `q ≤ r ≤ 4 * q + 2`), and `n = 1 + r * q`, the existence
of a Pocklington witness `a : ℤ` implies that `n` is prime. -/
theorem maurer_prime {n r q : ℕ} {a : ℤ}
    (hn : n = 1 + r * q) (hq : q.Prime) (hq_odd : Odd q)
    (hr_even : Even r) (hr_pos : 0 < r) (hr_bound : r < 4 * q + 4)
    (hw : IsPocklingtonWitness n r a) : n.Prime := by
  have hn_ne_one : n ≠ 1 := by
    have := hq.two_le
    nlinarith
  have hn_odd : Odd n := by
    rcases hr_even with ⟨k, rfl⟩
    refine ⟨k * q, ?_⟩
    rw [hn]
    ring
  by_contra hnp
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn_ne_one
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hq_dvd : q ∣ p - 1 := prime_dvd_sub_one_of_pocklingtonWitness hn hq hp hpn hw
  have hp_odd : Odd p := hn_odd.of_dvd_nat hpn
  have h2_dvd : 2 ∣ p - 1 := by
    rcases hp_odd with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have hcop2q : Nat.Coprime 2 q := by
    have h2_ndvd : ¬ 2 ∣ q := by
      rcases hq_odd with ⟨m, rfl⟩
      omega
    exact Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd
  have h2q_dvd : 2 * q ∣ p - 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2_dvd hq_dvd
  have hp_ge : 2 * q + 1 ≤ p := by
    have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hle : 2 * q ≤ p - 1 := Nat.le_of_dvd hpos h2q_dvd
    omega
  have hp_sq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hr_le2 : r ≤ 4 * q + 2 := by
    rcases hr_even with ⟨k, rfl⟩
    omega
  have hq2 : 2 ≤ q := hq.two_le
  nlinarith

private lemma isPocklingtonWitness_iff_pow_ne_one_of_prime {n r a : ℕ}
    (hn : n.Prime) (ha1 : 1 ≤ a) (han : a ≤ n - 1) :
    IsPocklingtonWitness n r (a : ℤ) ↔ (a : ZMod n) ^ r ≠ 1 := by
  have : Fact n.Prime := ⟨hn⟩
  have ha_ne : (a : ZMod n) ≠ 0 := by
    intro h0
    have hdvd : n ∣ a := (ZMod.natCast_eq_zero_iff a n).mp h0
    have hle : n ≤ a := Nat.le_of_dvd (by omega) hdvd
    omega
  have hfermat : ((a : ℤ) ^ (n - 1)) ≡ 1 [ZMOD (n : ℤ)] := by
    have hu : (Units.mk0 (a : ZMod n) ha_ne) ^ (n - 1) = 1 :=
      ZMod.units_pow_card_sub_one_eq_one n _
    have hval : (a : ZMod n) ^ (n - 1) = 1 := by
      have := congrArg Units.val hu
      simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using this
    have hsub : (((a : ℤ) ^ (n - 1) - 1 : ℤ) : ZMod n) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hval
    have hdvd : (n : ℤ) ∣ (a : ℤ) ^ (n - 1) - 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hsub
    exact (Int.modEq_iff_dvd.mpr hdvd).symm
  constructor
  · rintro ⟨_, hcop⟩ heq
    have hsub : (((a : ℤ) ^ r - 1 : ℤ) : ZMod n) = 0 := by
      push_cast
      exact sub_eq_zero.mpr heq
    have hdvd : (n : ℤ) ∣ (a : ℤ) ^ r - 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hsub
    have hng : n ∣ Int.gcd ((a : ℤ) ^ r - 1) n :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hdvd) dvd_rfl
    rw [hcop] at hng
    exact hn.not_dvd_one hng
  · intro hne
    refine ⟨hfermat, ?_⟩
    have hndvd : ¬ (n : ℤ) ∣ (a : ℤ) ^ r - 1 := by
      intro hdvd
      have hsub : (((a : ℤ) ^ r - 1 : ℤ) : ZMod n) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr hdvd
      push_cast at hsub
      exact hne (sub_eq_zero.mp hsub)
    have hndvd_nat : ¬ n ∣ ((a : ℤ) ^ r - 1).natAbs := by
      intro h
      exact hndvd (Int.natCast_dvd.mpr h)
    have hcop_nat : Nat.Coprime n ((a : ℤ) ^ r - 1).natAbs :=
      hn.coprime_iff_not_dvd.mpr hndvd_nat
    exact hcop_nat.symm

private lemma card_pow_eq_one_Icc_of_prime {n r q : ℕ}
    (hn : n.Prime) (heq : n = 1 + r * q) (hr : 0 < r) :
    ((Finset.Icc 1 (n - 1)).filter (fun a : ℕ ↦ (a : ZMod n) ^ r = 1)).card = r := by
  classical
  have : Fact n.Prime := ⟨hn⟩
  have : NeZero r := ⟨hr.ne'⟩
  -- Build a bijection between `{a ∈ Icc 1 (n - 1) | (a : ZMod n) ^ r = 1}` and
  -- `rootsOfUnity r (ZMod n)`.
  have hcard_roots : Nat.card (rootsOfUnity r (ZMod n)) = r := by
    have : IsCyclic (ZMod n)ˣ := ZMod.isCyclic_units_prime hn
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod n)ˣ)
    have hord_g : orderOf g = n - 1 := by
      have hcard_zpow : Nat.card (Subgroup.zpowers g) = Nat.card (ZMod n)ˣ := by
        have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr (fun x _ ↦ hg x)
        rw [htop, Subgroup.card_top]
      rw [Nat.card_zpowers, Nat.card_eq_fintype_card, ZMod.card_units] at hcard_zpow
      exact hcard_zpow
    have hord_gq : orderOf (g ^ q) = r := by
      have hr_dvd : r ∣ orderOf g := by
        rw [hord_g]
        exact ⟨q, by omega⟩
      have hdiv : orderOf g / r = q := by
        rw [hord_g]
        have : n - 1 = r * q := by omega
        rw [this, Nat.mul_div_right q hr]
      rw [← hdiv]
      exact orderOf_pow_orderOf_div (by rw [hord_g]; have := hn.two_le; omega) hr_dvd
    have hprim : IsPrimitiveRoot ((g ^ q : (ZMod n)ˣ) : ZMod n) r := by
      have hord_val : orderOf ((g ^ q : (ZMod n)ˣ) : ZMod n) = r := by
        rw [orderOf_units, hord_gq]
      rw [← hord_val]
      exact IsPrimitiveRoot.orderOf _
    exact hprim.card_rootsOfUnity
  have hcard_units :
      ((Finset.univ : Finset (ZMod n)ˣ).filter (fun u ↦ u ^ r = 1)).card = r := by
    calc ((Finset.univ : Finset (ZMod n)ˣ).filter (fun u ↦ u ^ r = 1)).card
        = Fintype.card (rootsOfUnity r (ZMod n)) :=
          (Fintype.card_of_subtype _ (fun u ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_rootsOfUnity',
              Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one])).symm
      _ = Nat.card (rootsOfUnity r (ZMod n)) := (Nat.card_eq_fintype_card).symm
      _ = r := hcard_roots
  trans ((Finset.univ : Finset (ZMod n)ˣ).filter (fun u ↦ u ^ r = 1)).card
  swap
  · exact hcard_units
  refine Finset.card_bij
    (fun a ha ↦ Units.mk0 (a : ZMod n) (by
      have hmem := (Finset.mem_filter.mp ha).1
      have h1 : 1 ≤ a := (Finset.mem_Icc.mp hmem).1
      have h2 : a ≤ n - 1 := (Finset.mem_Icc.mp hmem).2
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff a n).mp h0
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega))
    (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq_u ↦ ?_) (fun u hu ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
      (Finset.mem_filter.mp ha).2
  · have hval := congrArg (fun u : (ZMod n)ˣ ↦ (u : ZMod n).val) heq_u
    simp only [Units.val_mk0] at hval
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha₁).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂).1
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact hval
  · refine ⟨(u : ZMod n).val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc, ZMod.natCast_zmod_val]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hne0 : (u : ZMod n) ≠ 0 := u.ne_zero
        have hv0 : (u : ZMod n).val ≠ 0 := by
          intro h0
          apply hne0
          rw [← ZMod.natCast_zmod_val (u : ZMod n), h0, Nat.cast_zero]
        omega
      · have hlt := ZMod.val_lt (u : ZMod n)
        omega
      · have hu1 := (Finset.mem_filter.mp hu).2
        have := congrArg Units.val hu1
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using this
    · ext
      simp only [Units.val_mk0, ZMod.natCast_zmod_val]

/-- Proposition 1 (`pro:1`, `main.tex:94-95`), part 2 (exact count): when `n = 1 + r * q` is prime
with `0 < r`, exactly `r * (q - 1)` integers `a ∈ {1, ..., n - 1}` satisfy
`IsPocklingtonWitness n r a`. -/
theorem pocklington_witness_card {n r q : ℕ}
    (hn : n.Prime) (heq : n = 1 + r * q) (hr : 0 < r) :
    ((Finset.Icc 1 (n - 1)).filter (fun a : ℕ ↦ IsPocklingtonWitness n r (a : ℤ))).card =
      r * (q - 1) := by
  have hfilt :
      (Finset.Icc 1 (n - 1)).filter (fun a : ℕ ↦ IsPocklingtonWitness n r (a : ℤ)) =
        (Finset.Icc 1 (n - 1)).filter (fun a : ℕ ↦ (a : ZMod n) ^ r ≠ 1) := by
    refine Finset.filter_congr (fun a ha ↦ ?_)
    have h1 := (Finset.mem_Icc.mp ha).1
    have h2 := (Finset.mem_Icc.mp ha).2
    exact isPocklingtonWitness_iff_pow_ne_one_of_prime hn h1 h2
  rw [hfilt]
  have hsum :
      ((Finset.Icc 1 (n - 1)).filter (fun a : ℕ ↦ (a : ZMod n) ^ r = 1)).card +
      ((Finset.Icc 1 (n - 1)).filter (fun a : ℕ ↦ (a : ZMod n) ^ r ≠ 1)).card =
      (Finset.Icc 1 (n - 1)).card :=
    Finset.card_filter_add_card_filter_not (fun a : ℕ ↦ (a : ZMod n) ^ r = 1)
  have hbad := card_pow_eq_one_Icc_of_prime hn heq hr
  have htot : (Finset.Icc 1 (n - 1)).card = r * q := by
    rw [Nat.card_Icc]
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · have : n = 1 := by omega
        exact absurd this hn.ne_one
      · exact h
    omega
  rw [hbad, htot] at hsum
  have hq_ge : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · have : n = 1 := by omega
      exact absurd this hn.ne_one
    · exact h
  have hmul : r + r * (q - 1) = r * q := by
    calc r + r * (q - 1) = r * 1 + r * (q - 1) := by ring
      _ = r * (1 + (q - 1)) := by rw [← mul_add]
      _ = r * q := by rw [Nat.add_sub_of_le hq_ge]
  omega

/-- Proposition 1 (`pro:1`, `main.tex:94-95`), part 2 (probability): when `n = 1 + r * q` is prime
with `0 < r` and `0 < q`, the uniform probability over `a ∈ {1, ..., n - 1}` of satisfying
`IsPocklingtonWitness n r a` equals `(q - 1) / q`. -/
theorem pocklington_witness_prob {n r q : ℕ}
    (hn : n.Prime) (heq : n = 1 + r * q) (hr : 0 < r) (hq : 0 < q) :
    (((Finset.Icc 1 (n - 1)).filter
        (fun a : ℕ ↦ IsPocklingtonWitness n r (a : ℤ))).card : ℚ) /
      ((Finset.Icc 1 (n - 1)).card : ℚ) = ((q : ℚ) - 1) / (q : ℚ) := by
  rw [pocklington_witness_card hn heq hr]
  have htot : (Finset.Icc 1 (n - 1)).card = r * q := by
    rw [Nat.card_Icc]
    omega
  rw [htot]
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hq_sub : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := Nat.cast_sub hq
  push_cast [hq_sub]
  field_simp

/-- Maurer's bad-base count on `1 < a < n - 1` (`main.tex:138-141`): when `n = 1 + r * q` is prime
with `r` even and positive and `2 ≤ q`, exactly `r - 2` integers `a ∈ {2, ..., n - 2}` satisfy
`(a : ZMod n) ^ r = 1`. -/
theorem maurer_bad_base_card {n r q : ℕ}
    (hn : n.Prime) (heq : n = 1 + r * q) (hr_even : Even r) (hr : 0 < r) (hq : 2 ≤ q) :
    ((Finset.Ioo 1 (n - 1)).filter (fun a : ℕ ↦ (a : ZMod n) ^ r = 1)).card = r - 2 := by
  have hr2 : 2 ≤ r := by
    rcases hr_even with ⟨k, rfl⟩
    omega
  have hn5 : 5 ≤ n := by nlinarith
  let badIcc := (Finset.Icc 1 (n - 1)).filter (fun a : ℕ ↦ (a : ZMod n) ^ r = 1)
  let badIoo := (Finset.Ioo 1 (n - 1)).filter (fun a : ℕ ↦ (a : ZMod n) ^ r = 1)
  have h1_mem : 1 ∈ badIcc := by
    simp only [badIcc, Finset.mem_filter, Finset.mem_Icc, Nat.cast_one, one_pow, and_true]
    omega
  have hn1_mem : n - 1 ∈ badIcc := by
    simp only [badIcc, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, le_rfl⟩, ?_⟩
    have hcast : ((n - 1 : ℕ) : ZMod n) = -1 := by
      have h1 : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
        calc ((n - 1 : ℕ) : ZMod n) + 1
            = ((n - 1 + 1 : ℕ) : ZMod n) := by push_cast; rfl
          _ = (n : ZMod n) := by rw [Nat.sub_add_cancel (by omega)]
          _ = 0 := ZMod.natCast_self n
      exact eq_neg_of_add_eq_zero_left h1
    rw [hcast, hr_even.neg_one_pow]
  have hdecomp : badIcc = insert 1 (insert (n - 1) badIoo) := by
    ext a
    simp only [badIcc, badIoo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpow⟩
      by_cases ha1 : a = 1
      · exact Or.inl ha1
      · by_cases han : a = n - 1
        · exact Or.inr (Or.inl han)
        · exact Or.inr (Or.inr ⟨⟨by omega, by omega⟩, hpow⟩)
    · rintro (rfl | rfl | ⟨⟨h1, h2⟩, hpow⟩)
      · exact ⟨⟨le_rfl, by omega⟩, by simp only [Nat.cast_one, one_pow]⟩
      · exact (Finset.mem_filter.mp hn1_mem) |> fun ⟨hIcc, hp⟩ ↦ ⟨Finset.mem_Icc.mp hIcc, hp⟩
      · exact ⟨⟨by omega, by omega⟩, hpow⟩
  have h1_not : 1 ∉ insert (n - 1) badIoo := by
    simp only [badIoo, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioo]
    omega
  have hn1_not : n - 1 ∉ badIoo := by
    simp only [badIoo, Finset.mem_filter, Finset.mem_Ioo]
    omega
  have hcard_icc : badIcc.card = r := card_pow_eq_one_Icc_of_prime hn heq hr
  rw [hdecomp, Finset.card_insert_of_notMem h1_not,
    Finset.card_insert_of_notMem hn1_not] at hcard_icc
  change badIoo.card = r - 2
  omega

/-- Maurer's bad-base probability bound on `1 < a < n - 1` (`main.tex:141-143`): when
`n = 1 + r * q` is prime with `r` even and positive and `2 ≤ q`, the proportion of bad bases
in `Finset.Ioo 1 (n - 1)` is `(r - 2) / (n - 3)` and is strictly less than `1 / q`. -/
theorem maurer_bad_base_prob {n r q : ℕ}
    (hn : n.Prime) (heq : n = 1 + r * q) (hr_even : Even r) (hr : 0 < r) (hq : 2 ≤ q) :
    (((Finset.Ioo 1 (n - 1)).filter (fun a : ℕ ↦ (a : ZMod n) ^ r = 1)).card : ℚ) /
      ((Finset.Ioo 1 (n - 1)).card : ℚ) = ((r : ℚ) - 2) / ((n : ℚ) - 3) ∧
    ((r : ℚ) - 2) / ((n : ℚ) - 3) < 1 / (q : ℚ) := by
  have hr2 : 2 ≤ r := by
    rcases hr_even with ⟨k, rfl⟩
    omega
  have hn5 : 5 ≤ n := by nlinarith
  have hioo : (Finset.Ioo 1 (n - 1)).card = n - 3 := by
    rw [Nat.card_Ioo]
    omega
  refine ⟨?_, ?_⟩
  · rw [maurer_bad_base_card hn heq hr_even hr hq, hioo,
      Nat.cast_sub hr2, Nat.cast_sub (by omega : 3 ≤ n)]
    norm_num
  · have hn3_pos : (0 : ℚ) < (n : ℚ) - 3 := by
      have : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn5
      linarith
    have hq_pos : (0 : ℚ) < (q : ℚ) := by
      have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      linarith
    rw [div_lt_div_iff₀ hn3_pos hq_pos]
    have hne_q : (n : ℚ) = 1 + (r : ℚ) * (q : ℚ) := by exact_mod_cast heq
    have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    nlinarith

/-- Quadratic growth in Maurer's recursive prime generation (`main.tex:145-148`):
if `q ≤ r` and `n = q * r + 1`, then `q ^ 2 < n`. -/
theorem maurer_quadratic_growth {n r q : ℕ} (hqr : q ≤ r) (hn : n = q * r + 1) :
    q ^ 2 < n := by
  nlinarith

/-- Constructing an element of exact prescribed order `m` from a generator `g` of finite positive
order `r` (`main.tex:171`): if `orderOf g = r`, `0 < r`, and `m ∣ r`, then
`orderOf (g ^ (r / m)) = m` and `Subgroup.zpowers (g ^ (r / m))` has cardinality `m`. -/
theorem orderOf_generator_pow_div {G : Type*} [Group G] {g : G} {r m : ℕ}
    (hg : orderOf g = r) (hr_pos : 0 < r) (hm_dvd : m ∣ r) :
    orderOf (g ^ (r / m)) = m ∧ Nat.card (Subgroup.zpowers (g ^ (r / m))) = m := by
  have hr_ne : orderOf g ≠ 0 := by rw [hg]; exact hr_pos.ne'
  have hord : orderOf (g ^ (r / m)) = m := by
    rw [← hg]
    exact orderOf_pow_orderOf_div hr_ne (hg ▸ hm_dvd)
  exact ⟨hord, by rw [Nat.card_zpowers, hord]⟩

/-- Existence of cyclic subgroups of prescribed orders in `(ZMod p)ˣ` (`main.tex:168-172`):
given a prime `p` with `p - 1 = d * (∏ i, t i) * r'`, there exist a generator `g` of `(ZMod p)ˣ`
and elements `f = g ^ ((p - 1) / d)` and `u i = g ^ ((p - 1) / t i)` generating cyclic subgroups
of exact orders `d` and `t i`. -/
theorem exists_cyclic_subgroups_zmod_units {ι : Type*} [Fintype ι]
    {p d r' : ℕ} {t : ι → ℕ}
    (hp : p.Prime) (hfac : p - 1 = d * (∏ i, t i) * r') :
    ∃ (g f : (ZMod p)ˣ) (u : ι → (ZMod p)ˣ),
      orderOf g = p - 1 ∧
      f = g ^ ((p - 1) / d) ∧
      (∀ i, u i = g ^ ((p - 1) / t i)) ∧
      orderOf f = d ∧
      Nat.card (Subgroup.zpowers f) = d ∧
      (∀ i, orderOf (u i) = t i ∧ Nat.card (Subgroup.zpowers (u i)) = t i) := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr (fun x _ ↦ hg x)
    have hcard : Nat.card (Subgroup.zpowers g) = Nat.card (ZMod p)ˣ := by
      rw [htop, Subgroup.card_top]
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card, ZMod.card_units] at hcard
    exact hcard
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hd_dvd : d ∣ p - 1 := ⟨(∏ i, t i) * r', by rw [hfac]; ring⟩
  have htdvd : ∀ i, t i ∣ p - 1 := fun i ↦ by
    have hi : t i ∣ ∏ j, t j := Finset.dvd_prod_of_mem t (Finset.mem_univ i)
    exact dvd_trans hi ⟨d * r', by rw [hfac]; ring⟩
  refine ⟨g, g ^ ((p - 1) / d), fun i ↦ g ^ ((p - 1) / t i), hord_g, rfl, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · exact (orderOf_generator_pow_div hord_g hp1_pos hd_dvd).1
  · exact (orderOf_generator_pow_div hord_g hp1_pos hd_dvd).2
  · intro i
    exact orderOf_generator_pow_div hord_g hp1_pos (htdvd i)

/-- The parameter choice `d = t - 1` (`main.tex:168, 216`) is coprime to `t` and hence to every
divisor `tᵢ ∣ t`. -/
theorem coprime_sub_one_of_dvd {t ti : ℕ} (ht : 1 ≤ t) (hdvd : ti ∣ t) :
    Nat.Coprime (t - 1) ti := by
  have hcop : Nat.Coprime (t - 1) t := by
    rw [show t = (t - 1) + 1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact hcop.coprime_dvd_right hdvd

/-- The parameter choice `d = t + 1` (`main.tex:216`) is coprime to `t` and hence to every
divisor `tᵢ ∣ t`. -/
theorem coprime_add_one_of_dvd {t ti : ℕ} (hdvd : ti ∣ t) :
    Nat.Coprime (t + 1) ti := by
  have hcop : Nat.Coprime (t + 1) t := by
    rw [Nat.coprime_comm]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact hcop.coprime_dvd_right hdvd

/-- Chinese Remainder Theorem decomposition of `(ZMod (p * q))ˣ` for coprime `p, q`
(in particular distinct primes, `main.tex:175`), reusing `ZMod.unitsChineseRemainder` from
`CslibFrontier`. -/
noncomputable abbrev zmodUnitsMulEquivProd {p q : ℕ} (hcop : Nat.Coprime p q) :
    (ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ :=
  ZMod.unitsChineseRemainder hcop

/-- Element orders in `(ZMod (p * q))ˣ` equal the `lcm` of the component orders in
`(ZMod p)ˣ` and `(ZMod q)ˣ` (`main.tex:175`). -/
theorem orderOf_zmodUnitsMulEquivProd {p q : ℕ} (hcop : Nat.Coprime p q) (x : (ZMod (p * q))ˣ) :
    orderOf x = Nat.lcm (orderOf (zmodUnitsMulEquivProd hcop x).1)
      (orderOf (zmodUnitsMulEquivProd hcop x).2) := by
  rw [← (zmodUnitsMulEquivProd hcop).orderOf_eq x, Prod.orderOf]

/-- First-component residue of `zmodUnitsMulEquivProd`. -/
theorem zmodUnitsMulEquivProd_fst_val {p q : ℕ} (hcop : Nat.Coprime p q)
    (x : (ZMod (p * q))ˣ) :
    ((zmodUnitsMulEquivProd hcop x).1 : ZMod p) =
      ZMod.castHom (dvd_mul_right p q) (ZMod p) (x : ZMod (p * q)) := by
  rw [zmodUnitsMulEquivProd, ZMod.coe_unitsChineseRemainder_fst, ZMod.chineseRemainder_apply]

/-- Second-component residue of `zmodUnitsMulEquivProd`. -/
theorem zmodUnitsMulEquivProd_snd_val {p q : ℕ} (hcop : Nat.Coprime p q)
    (x : (ZMod (p * q))ˣ) :
    ((zmodUnitsMulEquivProd hcop x).2 : ZMod q) =
      ZMod.castHom (dvd_mul_left q p) (ZMod q) (x : ZMod (p * q)) := by
  rw [zmodUnitsMulEquivProd, ZMod.coe_unitsChineseRemainder_snd, ZMod.chineseRemainder_apply]

end Papers.arxiv_2108_06967
