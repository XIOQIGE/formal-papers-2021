module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Onnis, "On the 2-adic valuation of
   (a^b-c^d)", arXiv:2108.13471, https://arxiv.org/abs/2108.13471. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.Topology.Instances.ENat
public import TauCeti.NumberTheory.Padics.PrincipalUnits

import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2108_13471.ValuationBounds
import TauCeti.NumberTheory.Padics.DyadicUnits
import TauCeti.NumberTheory.Padics.ExpLog
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# 2-Adic Limits, Asymptotic Stabilization, and Logarithmic Approximations

This module formalizes Section 5 of Luca Onnis, *On the 2-adic valuation of ($a^b-c^d$)*
(`arXiv:2108.13471`), under standard Lean axioms. It establishes the asymptotic stabilization of
`v₂(a ^ b - c ^ d)` to `v₂(a ^ b - 1)` along dyadic towers `d = 2 ^ d₁ * k`, proves the author's
conjectured exact formula for `v₂(a ^ b - c ^ d)` when `v₂(a ^ b - c ^ d) ≤ v₂(d) + 1`, analyzes
`v₂(15 ^ n - 5 ^ (2 ^ m))`, constructs the dyadic Iwasawa logarithm on `ℤ_[2]ˣ` via
`NormedSpace.log`, proves 2-adic valuation divergence along `ℕ` approaching
`d * log₂(c) / log₂(a) ∈ ℤ_[2]`, and verifies both `v₂(15 ^ 202034 - 5 ^ 8) = 26` and the exact
2-adic truncation identity `(8 * log₂(5) / log₂(15)).appr m = 202034` for `18 ≤ m ≤ 22`.

## Main declarations

* `emultiplicity_zero_eq_top`, `emultiplicity_two_pow_sub_one_eq_sum_of_even`,
  `emultiplicity_two_pow_sub_one_eq_of_odd`, `emultiplicity_two_pow_sub_one_even_and_odd`:
  `v_p(0) = ⊤` and parity-split formulas for `v₂(a ^ b - 1)`.
* `tendsto_emultiplicity_two_pow_mul_atTop`, `tendsto_multiplicity_two_pow_mul_atTop`,
  `eventually_emultiplicity_pow_sub_pow_two_pow_mul_eq`,
  `eventually_multiplicity_pow_sub_pow_two_pow_mul_eq`,
  `tendsto_emultiplicity_pow_sub_pow_two_pow_mul`: dyadic tower divergence `v₂(2 ^ d₁ * k) → ∞`
  and stabilization / convergence `v₂(a ^ b - c ^ (2 ^ d₁ * k)) → v₂(a ^ b - 1)`.
* `emultiplicity_pow_sub_pow_eq_of_le_add_one`, `multiplicity_pow_sub_pow_eq_of_le_add_one`,
  `not_emultiplicity_pow_sub_pow_eq_of_odd_d`: unconditional proof of the author's conjecture
  `v₂(a ^ b - c ^ d) = v₂(b) + max(v₂(a + 1), v₂(a - 1))` when `v₂(a ^ b - c ^ d) ≤ v₂(d) + 1`
  for odd `a, c` and even `b, d`, finite specialization, and counterexample for odd `d`.
* `emultiplicity_fifteen_pow_sub_five_pow_two_pow`,
  `multiplicity_fifteen_pow_sub_five_pow_two_pow`, `tendsto_fifteen_pow_sub_five_pow_two_pow`,
  `fifteen_pow_sub_five_pow_two_pow_eight`, `not_forall_even_fifteen_pow_sub_five_pow_two_pow`:
  stabilization and limit behavior of `v₂(15 ^ n - 5 ^ (2 ^ m))` for even `n`.
* `oddIntToUnits`, `coe_oddIntToUnits`, `dyadicIwasawaLog`, `dyadicIwasawaLog_def`,
  `dyadicIwasawaLog_one`, `dyadicIwasawaLog_neg`, `dyadicIwasawaLog_neg_one`,
  `dyadicIwasawaLog_mul`, `dyadicIwasawaLog_inv`, `dyadicIwasawaLog_pow`,
  `dyadicIwasawaLog_eq_log_of_mem_unitsPrincipal_two`,
  `dyadicIwasawaLog_eq_log_neg_of_notMem_unitsPrincipal_two`, `norm_dyadicIwasawaLog`: canonical
  dyadic units and 2-adic Iwasawa logarithm on `ℤ_[2]ˣ`.
* `neBot_comap_natCast_nhds`, `existsUnique_padicInt_mul_dyadicIwasawaLog_eq`,
  `two_dvd_padicInt_of_mul_dyadicIwasawaLog_eq`, `norm_pow_sub_pow_eq_of_mul_dyadicIwasawaLog_eq`,
  `tendsto_emultiplicity_pow_sub_pow_comap_nhds`: density of `ℕ` in `ℤ_[2]`, existence and
  uniqueness of the even 2-adic ratio `β = d * log₂(c) / log₂(a)`, ultrametric norm identity, and
  divergence `v₂(a ^ n - c ^ d) → ⊤` as `n → β` in `ℤ_[2]`.
* `eightLogFiveDivLogFifteen`, `coe_eightLogFiveDivLogFifteen`,
  `coe_eightLogFiveDivLogFifteen_eq_div_log`, `eightLogFiveDivLogFifteen_spec`,
  `norm_eightLogFiveDivLogFifteen`, `two_dvd_eightLogFiveDivLogFifteen`,
  `tendsto_fifteen_pow_sub_five_pow_eight`, `tendsto_multiplicity_fifteen_pow_sub_five_pow_eight`,
  `two_adic_expansion_sum_eq`, `emultiplicity_fifteen_pow_202034_sub_five_pow_eight`,
  `multiplicity_fifteen_pow_202034_sub_five_pow_eight`,
  `norm_eightLogFiveDivLogFifteen_sub_202034`, `appr_eightLogFiveDivLogFifteen_of_Icc`,
  `appr_eightLogFiveDivLogFifteen_eighteen`: `8 * log₂(5) / log₂(15) ∈ ℤ_[2]`, divergence of
  `v₂(15 ^ n - 5 ^ 8)`, `v₂(15 ^ 202034 - 5 ^ 8) = 26`, and exact truncation `202034`.

## Source correspondence

* Section 5.1 (`main.tex` lines 530–592): `emultiplicity_zero_eq_top` through
  `not_forall_even_fifteen_pow_sub_five_pow_two_pow`.
* Section 5.2 (`main.tex` lines 593–626): `oddIntToUnits` through
  `appr_eightLogFiveDivLogFifteen_eighteen`.

## Formalization Notes

* In Section 5.1 (`main.tex` line 537), `\lim_{v_2(d)\to 0}` is written immediately before lines
  545–546 explain that the intended regime is `v_2(d) \to +\infty` (either `d = 0` or
  `d = 2^{d_1} k` as `d_1 \to +\infty`).
* In Section 5.1 (`main.tex` lines 547–554), the conjectured identity writes `"for even p"` (for
  even `b`) and leaves the standing parities `a, c` odd and `d` even from Sections 2–3 implicit;
  `emultiplicity_pow_sub_pow_eq_of_le_add_one` proves it unconditionally in Lean with standard
  axioms under those parities, while `not_emultiplicity_pow_sub_pow_eq_of_odd_d` shows odd `d`
  fails at `(3, 2, 3, 1)`.
-/

public section

namespace Papers.arxiv_2108_13471

/-! ### Private helpers -/

private lemma finiteMultiplicity_two_int {n : ℤ} (hn : n ≠ 0) :
    FiniteMultiplicity (2 : ℤ) n :=
  Int.finiteMultiplicity_iff.mpr ⟨by decide, hn⟩

private lemma coe_multiplicity_two_eq {n : ℤ} (hn : n ≠ 0) :
    (multiplicity (2 : ℤ) n : ℕ∞) = emultiplicity (2 : ℤ) n :=
  (finiteMultiplicity_two_int hn).emultiplicity_eq_multiplicity.symm

private lemma two_le_max_emultiplicity_add_sub_one {c : ℤ} (hc : Odd c) :
    2 ≤ max (emultiplicity (2 : ℤ) (c + 1)) (emultiplicity (2 : ℤ) (c - 1)) := by
  rcases max_choice (emultiplicity (2 : ℤ) (c + 1)) (emultiplicity (2 : ℤ) (c - 1)) with h | h
  · rw [h]; exact (four_dvd_add_one_and_emultiplicity_sub_one_of_max_eq hc h).2.1
  · rw [h]; exact (four_dvd_sub_one_and_emultiplicity_add_one_of_max_eq hc h).2.1

private lemma add_two_le_emultiplicity_pow_two_pow_mul_sub_one {c : ℤ} (hc : Odd c) {d₁ : ℕ}
    (hd₁ : 1 ≤ d₁) (k : ℕ) :
    ((d₁ + 2 : ℕ) : ℕ∞) ≤ emultiplicity (2 : ℤ) (c ^ (2 ^ d₁ * k) - 1) := by
  have heven : Even (2 ^ d₁ * k) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hd₁
    exact ⟨2 ^ j * k, by ring⟩
  rw [emultiplicity_two_pow_sub_one_of_even hc heven]
  have hd1_le : (d₁ : ℕ∞) ≤ emultiplicity (2 : ℤ) ((2 ^ d₁ * k : ℕ) : ℤ) :=
    le_emultiplicity_of_pow_dvd ⟨k, by push_cast; ring⟩
  calc
    ((d₁ + 2 : ℕ) : ℕ∞) = (2 : ℕ∞) + d₁ := by push_cast; rw [add_comm]
    _ ≤ _ := add_le_add (two_le_max_emultiplicity_add_sub_one hc) hd1_le

private lemma emultiplicity_two_pow_nat (m : ℕ) :
    emultiplicity (2 : ℤ) ((2 ^ m : ℕ) : ℤ) = m := by
  refine emultiplicity_eq_of_dvd_of_not_dvd ⟨1, by push_cast; ring⟩ fun hdvd => ?_
  have hle := Nat.le_of_dvd (pow_pos (by decide) m) (by exact_mod_cast hdvd : 2 ^ (m + 1) ∣ 2 ^ m)
  have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self m)
  omega

private lemma emultiplicity_fifteen_pow_sub_one_of_even {n : ℕ} (hn : Even n) :
    emultiplicity (2 : ℤ) ((15 : ℤ) ^ n - 1) = emultiplicity (2 : ℤ) n + 4 := by
  have h16 : emultiplicity (2 : ℤ) ((15 : ℤ) + 1) = (4 : ℕ) :=
    emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have h14 : emultiplicity (2 : ℤ) ((15 : ℤ) - 1) = (1 : ℕ) :=
    emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  rw [emultiplicity_two_pow_sub_one_of_even (Int.odd_iff.mpr rfl) hn, h16, h14, add_comm,
    Nat.cast_ofNat, Nat.cast_one, max_eq_left (by decide : (1 : ℕ∞) ≤ 4)]

private lemma emultiplicity_five_pow_two_pow_sub_one (m : ℕ) :
    emultiplicity (2 : ℤ) ((5 : ℤ) ^ (2 ^ m) - 1) = (m : ℕ∞) + 2 := by
  rcases m with _ | m
  · simpa using (emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide) :
      emultiplicity (2 : ℤ) ((5 : ℤ) ^ 1 - 1) = (2 : ℕ))
  · have h6 : emultiplicity (2 : ℤ) ((5 : ℤ) + 1) = (1 : ℕ) :=
      emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    have h4 : emultiplicity (2 : ℤ) ((5 : ℤ) - 1) = (2 : ℕ) :=
      emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    rw [emultiplicity_two_pow_sub_one_of_even (Int.odd_iff.mpr rfl) ⟨2 ^ m, by ring⟩, h6, h4,
      emultiplicity_two_pow_nat (m + 1), add_comm, Nat.cast_one, Nat.cast_ofNat,
      max_eq_right (by decide : (1 : ℕ∞) ≤ 2)]

/-! ### Section 5.1: Extended valuation at `0`, `v₂(a ^ b - 1)`, and dyadic tower limits -/

/-- For any natural number `p`, the extended `p`-adic valuation of `0 : ℤ` is `⊤`. -/
theorem emultiplicity_zero_eq_top (p : ℕ) :
    emultiplicity (p : ℤ) (0 : ℤ) = ⊤ :=
  emultiplicity_zero_right (p : ℤ)

/-- For an odd integer `a` and an even natural exponent `b`,
`v₂(a ^ b - 1) = v₂(a - 1) + v₂(a + 1) + v₂(b) - 1` in `ℕ∞`. -/
theorem emultiplicity_two_pow_sub_one_eq_sum_of_even {a : ℤ} (ha : Odd a) {b : ℕ} (hb : Even b) :
    emultiplicity (2 : ℤ) (a ^ b - 1) =
      emultiplicity (2 : ℤ) (a - 1) + emultiplicity (2 : ℤ) (a + 1) +
        emultiplicity (2 : ℤ) b - 1 := by
  simpa using emultiplicity_two_pow_sub_pow_of_even ha odd_one hb

/-- For an odd integer `a` and an odd natural exponent `b`, `v₂(a ^ b - 1) = v₂(a - 1)` in `ℕ∞`. -/
theorem emultiplicity_two_pow_sub_one_eq_of_odd {a : ℤ} (ha : Odd a) {b : ℕ} (hb : Odd b) :
    emultiplicity (2 : ℤ) (a ^ b - 1) = emultiplicity (2 : ℤ) (a - 1) := by
  simpa using emultiplicity_two_pow_sub_pow_of_odd ha odd_one hb

/-- Combined even- and odd-exponent formulas for `v₂(a ^ b - 1)` when `a` is odd. -/
theorem emultiplicity_two_pow_sub_one_even_and_odd {a : ℤ} (ha : Odd a) (b : ℕ) :
    (Even b →
      emultiplicity (2 : ℤ) (a ^ b - 1) =
        emultiplicity (2 : ℤ) (a - 1) + emultiplicity (2 : ℤ) (a + 1) +
          emultiplicity (2 : ℤ) b - 1) ∧
    (Odd b → emultiplicity (2 : ℤ) (a ^ b - 1) = emultiplicity (2 : ℤ) (a - 1)) :=
  ⟨fun hb => emultiplicity_two_pow_sub_one_eq_sum_of_even ha hb,
    fun hb => emultiplicity_two_pow_sub_one_eq_of_odd ha hb⟩

/-- Along any dyadic sequence `d = 2 ^ d₁ * k` (including `k = 0`), the extended 2-adic valuation
`v₂(2 ^ d₁ * k)` converges to `⊤` in `ℕ∞` as `d₁ → ∞`. -/
theorem tendsto_emultiplicity_two_pow_mul_atTop (k : ℕ) :
    Filter.Tendsto (fun d₁ : ℕ ↦ emultiplicity (2 : ℤ) ((2 ^ d₁ * k : ℕ) : ℤ))
      Filter.atTop (nhds (⊤ : ℕ∞)) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro n
  filter_upwards [Filter.eventually_ge_atTop (n + 1)] with d₁ hd₁
  have hdvd : (2 : ℤ) ^ (n + 1) ∣ ((2 ^ d₁ * k : ℕ) : ℤ) :=
    (pow_dvd_pow (2 : ℤ) hd₁).trans ⟨k, by push_cast; ring⟩
  exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)).trans_le
    (le_emultiplicity_of_pow_dvd hdvd)

/-- For a nonzero natural multiplier `k`, the finite 2-adic valuation `multiplicity 2 (2 ^ d₁ * k)`
diverges to `Filter.atTop` as `d₁ → ∞`. -/
theorem tendsto_multiplicity_two_pow_mul_atTop {k : ℕ} (hk : k ≠ 0) :
    Filter.Tendsto (fun d₁ : ℕ ↦ multiplicity (2 : ℤ) ((2 ^ d₁ * k : ℕ) : ℤ))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro n
  refine ⟨n, fun d₁ hd₁ => ?_⟩
  have hne : ((2 ^ d₁ * k : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero d₁ (by decide)) hk)
  exact (finiteMultiplicity_two_int hne).le_multiplicity_of_pow_dvd
    ((pow_dvd_pow (2 : ℤ) hd₁).trans ⟨k, by push_cast; ring⟩)

/-- When `a ^ b ≠ 1` and `c` is odd, `v₂(a ^ b - c ^ (2 ^ d₁ * k))` eventually stabilizes to the
exact constant value `v₂(a ^ b - 1)` as `d₁ → ∞`. -/
theorem eventually_emultiplicity_pow_sub_pow_two_pow_mul_eq {a c : ℤ} (hc : Odd c) {b : ℕ}
    (ha1 : a ^ b ≠ 1) (k : ℕ) :
    ∀ᶠ d₁ : ℕ in Filter.atTop,
      emultiplicity (2 : ℤ) (a ^ b - c ^ (2 ^ d₁ * k)) = emultiplicity (2 : ℤ) (a ^ b - 1) := by
  have hfin : emultiplicity (2 : ℤ) (a ^ b - 1) ≠ ⊤ :=
    finiteMultiplicity_iff_emultiplicity_ne_top.mp
      (finiteMultiplicity_two_int (sub_ne_zero.mpr ha1))
  lift emultiplicity (2 : ℤ) (a ^ b - 1) to ℕ using hfin with m hm
  filter_upwards [Filter.eventually_ge_atTop (m + 1)] with d₁ hd₁
  have hcd := add_two_le_emultiplicity_pow_two_pow_mul_sub_one hc ((Nat.succ_pos m).trans_le hd₁) k
  have hlt : emultiplicity (2 : ℤ) (a ^ b - 1) < emultiplicity (2 : ℤ) (c ^ (2 ^ d₁ * k) - 1) := by
    rw [← hm]; exact (ENat.natCast_lt_natCast.mpr (by omega : m < d₁ + 2)).trans_le hcd
  have hsub : a ^ b - c ^ (2 ^ d₁ * k) = (a ^ b - 1) + -(c ^ (2 ^ d₁ * k) - 1) := by ring
  rw [hsub, emultiplicity_add_eq_min (by rw [emultiplicity_neg]; exact hlt.ne),
    emultiplicity_neg, min_eq_left hlt.le, hm]

/-- Finite `ℕ`-valued eventual stabilization of `multiplicity 2 (a ^ b - c ^ (2 ^ d₁ * k))` to
`multiplicity 2 (a ^ b - 1)` when `a ^ b ≠ 1` and `c` is odd. -/
theorem eventually_multiplicity_pow_sub_pow_two_pow_mul_eq {a c : ℤ} (hc : Odd c) {b : ℕ}
    (ha1 : a ^ b ≠ 1) (k : ℕ) :
    ∀ᶠ d₁ : ℕ in Filter.atTop,
      multiplicity (2 : ℤ) (a ^ b - c ^ (2 ^ d₁ * k)) = multiplicity (2 : ℤ) (a ^ b - 1) :=
  (eventually_emultiplicity_pow_sub_pow_two_pow_mul_eq hc ha1 k).mono
    fun _ => multiplicity_eq_of_emultiplicity_eq

/-- Unconditional order-topological convergence in `ℕ∞`: for any integer `a`, any odd integer `c`,
and any natural numbers `b, k`, `v₂(a ^ b - c ^ (2 ^ d₁ * k))` converges to `v₂(a ^ b - 1)` as
`d₁ → ∞` (covering both eventual stabilization when `a ^ b ≠ 1` and divergence to `⊤ = v₂(0)` when
`a ^ b = 1`). -/
theorem tendsto_emultiplicity_pow_sub_pow_two_pow_mul {a c : ℤ} (hc : Odd c) (b k : ℕ) :
    Filter.Tendsto (fun d₁ : ℕ ↦ emultiplicity (2 : ℤ) (a ^ b - c ^ (2 ^ d₁ * k)))
      Filter.atTop (nhds (emultiplicity (2 : ℤ) (a ^ b - 1))) := by
  by_cases ha1 : a ^ b = 1
  · rw [ha1, sub_self, emultiplicity_zero_right, ENat.tendsto_nhds_top_iff_natCast_lt]
    intro n
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with d₁ hd₁
    rw [show (1 : ℤ) - c ^ (2 ^ d₁ * k) = -(c ^ (2 ^ d₁ * k) - 1) by ring, emultiplicity_neg]
    exact (ENat.natCast_lt_natCast.mpr (by omega : n < d₁ + 2)).trans_le
      (add_two_le_emultiplicity_pow_two_pow_mul_sub_one hc ((Nat.succ_pos n).trans_le hd₁) k)
  · exact tendsto_const_nhds.congr'
      ((eventually_emultiplicity_pow_sub_pow_two_pow_mul_eq hc ha1 k).mono fun _ h => h.symm)

/-! ### Section 5.1: Proof of the conjectured exact valuation formula -/

/-- For odd integers `a, c` and even natural exponents `b, d`, if
`v₂(a ^ b - c ^ d) ≤ v₂(d) + 1`, then `v₂(a ^ b - c ^ d) = v₂(b) + max(v₂(a + 1), v₂(a - 1))`
unconditionally in `ℕ∞`. -/
theorem emultiplicity_pow_sub_pow_eq_of_le_add_one {a c : ℤ} (ha : Odd a) (hc : Odd c)
    {b d : ℕ} (hb : Even b) (hd : Even d)
    (h : emultiplicity (2 : ℤ) (a ^ b - c ^ d) ≤ emultiplicity (2 : ℤ) d + 1) :
    emultiplicity (2 : ℤ) (a ^ b - c ^ d) =
      emultiplicity (2 : ℤ) b +
        max (emultiplicity (2 : ℤ) (a + 1)) (emultiplicity (2 : ℤ) (a - 1)) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [pow_zero, emultiplicity_two_pow_sub_one_of_even ha hb, add_comm]
  · have hfin := finiteMultiplicity_iff_emultiplicity_ne_top.mp
      (finiteMultiplicity_two_int (Nat.cast_ne_zero.mpr hd0))
    lift emultiplicity (2 : ℤ) (d : ℤ) to ℕ using hfin with vd hvd
    have hcd : ((vd + 2 : ℕ) : ℕ∞) ≤ emultiplicity (2 : ℤ) (c ^ d - 1) := by
      rw [emultiplicity_two_pow_sub_one_of_even hc hd, ← hvd]
      exact (show ((vd + 2 : ℕ) : ℕ∞) = (2 : ℕ∞) + vd by push_cast; rw [add_comm]).trans_le
        (add_le_add (two_le_max_emultiplicity_add_sub_one hc) le_rfl)
    have hlt := h.trans_lt ((ENat.natCast_lt_natCast.mpr (by omega : vd + 1 < vd + 2)).trans_le hcd)
    have heq : emultiplicity (2 : ℤ) (a ^ b - 1) = emultiplicity (2 : ℤ) (a ^ b - c ^ d) := by
      rw [show a ^ b - 1 = (a ^ b - c ^ d) + (c ^ d - 1) by ring,
        emultiplicity_add_eq_min hlt.ne, min_eq_left hlt.le]
    rw [← heq, emultiplicity_two_pow_sub_one_of_even ha hb, add_comm]

/-- Finite `ℕ`-valued specialization: for odd integers `a, c` and even natural exponents `b, d`
with `d ≠ 0` and `a ^ b ≠ c ^ d`, if `multiplicity 2 (a ^ b - c ^ d) ≤ multiplicity 2 d + 1`, then
`multiplicity 2 (a ^ b - c ^ d) = multiplicity 2 b + max (multiplicity 2 (a + 1))
(multiplicity 2 (a - 1))`. -/
theorem multiplicity_pow_sub_pow_eq_of_le_add_one {a c : ℤ} (ha : Odd a) (hc : Odd c)
    {b d : ℕ} (hb : Even b) (hd : Even d) (hd0 : d ≠ 0) (hne : a ^ b ≠ c ^ d)
    (h : multiplicity (2 : ℤ) (a ^ b - c ^ d) ≤ multiplicity (2 : ℤ) d + 1) :
    multiplicity (2 : ℤ) (a ^ b - c ^ d) =
      multiplicity (2 : ℤ) b +
        max (multiplicity (2 : ℤ) (a + 1)) (multiplicity (2 : ℤ) (a - 1)) := by
  have hsub0 : a ^ b - c ^ d ≠ 0 := sub_ne_zero.mpr hne
  have he : emultiplicity (2 : ℤ) (a ^ b - c ^ d) ≤ emultiplicity (2 : ℤ) d + 1 := by
    rw [← coe_multiplicity_two_eq hsub0, ← coe_multiplicity_two_eq (Nat.cast_ne_zero.mpr hd0),
      ← ENat.natCast_one, ← ENat.natCast_add]
    exact ENat.natCast_le_natCast.mpr h
  have hres := emultiplicity_pow_sub_pow_eq_of_le_add_one ha hc hb hd he
  rw [← coe_multiplicity_two_eq hsub0] at hres
  obtain ⟨hb_lt, hmax_lt⟩ := ENat.add_lt_top.mp (hres ▸ ENat.natCast_lt_top _)
  have hbZ : (b : ℤ) ≠ 0 := fun h0 => by simp [h0] at hb_lt
  have ha_add0 : a + 1 ≠ 0 := fun h0 => by
    have := (le_max_left _ _).trans_lt hmax_lt; simp [h0] at this
  have ha_sub0 : a - 1 ≠ 0 := fun h0 => by
    have := (le_max_right _ _).trans_lt hmax_lt; simp [h0] at this
  rw [← coe_multiplicity_two_eq hbZ, ← coe_multiplicity_two_eq ha_add0,
    ← coe_multiplicity_two_eq ha_sub0,
    show max (multiplicity (2 : ℤ) (a + 1) : ℕ∞) (multiplicity (2 : ℤ) (a - 1) : ℕ∞) =
      ((max (multiplicity (2 : ℤ) (a + 1)) (multiplicity (2 : ℤ) (a - 1)) : ℕ) : ℕ∞) by
      rcases le_total (multiplicity (2 : ℤ) (a + 1)) (multiplicity (2 : ℤ) (a - 1)) with
        hle | hle <;> simp [hle], ← ENat.natCast_add] at hres
  exact ENat.natCast_inj.mp hres

/-- Counterexample showing that the standing assumption `Even d` is essential in
`emultiplicity_pow_sub_pow_eq_of_le_add_one`: at `(a, b, c, d) = (3, 2, 3, 1)`, `a` and `c` are
odd, `b` is even, `d` is odd, and `v₂(3 ^ 2 - 3 ^ 1) = 1 ≤ 1 = v₂(1) + 1`, whereas
`v₂(2) + max(v₂(3 + 1), v₂(3 - 1)) = 3 ≠ 1`. -/
theorem not_emultiplicity_pow_sub_pow_eq_of_odd_d :
    Odd (3 : ℤ) ∧ Even (2 : ℕ) ∧ Odd (1 : ℕ) ∧
      emultiplicity (2 : ℤ) ((3 : ℤ) ^ 2 - (3 : ℤ) ^ 1) ≤ emultiplicity (2 : ℤ) (1 : ℕ) + 1 ∧
      emultiplicity (2 : ℤ) ((3 : ℤ) ^ 2 - (3 : ℤ) ^ 1) ≠
        emultiplicity (2 : ℤ) (2 : ℕ) +
          max (emultiplicity (2 : ℤ) ((3 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((3 : ℤ) - 1)) := by
  have hv (z : ℤ) (k : ℕ) (h1 : (2 : ℤ) ^ k ∣ z) (h2 : ¬(2 : ℤ) ^ (k + 1) ∣ z) :
      emultiplicity (2 : ℤ) z = k := emultiplicity_eq_of_dvd_of_not_dvd h1 h2
  rw [hv _ 1 (by decide) (by decide), hv ((1 : ℕ) : ℤ) 0 (by decide) (by decide),
    hv ((2 : ℕ) : ℤ) 1 (by decide) (by decide), hv _ 2 (by decide) (by decide),
    hv _ 1 (by decide) (by decide)]
  exact ⟨⟨1, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩, by decide, by decide⟩

/-! ### Section 5.1: Asymptotic family `v₂(15 ^ n - 5 ^ (2 ^ m))` -/

/-- For any even natural number `n` and natural `m` with `v₂(n) + 3 ≤ m`,
`v₂(15 ^ n - 5 ^ (2 ^ m)) = v₂(n) + 4`. -/
theorem emultiplicity_fifteen_pow_sub_five_pow_two_pow {n m : ℕ} (hn : Even n)
    (hm : emultiplicity (2 : ℤ) n + 3 ≤ m) :
    emultiplicity (2 : ℤ) ((15 : ℤ) ^ n - (5 : ℤ) ^ (2 ^ m)) = emultiplicity (2 : ℤ) n + 4 := by
  have hn_lt := (ENat.add_lt_top.mp (hm.trans_lt (ENat.natCast_lt_top m))).1
  lift emultiplicity (2 : ℤ) (n : ℤ) to ℕ using hn_lt.ne with vn hvn
  have hvn_le : vn + 3 ≤ m := ENat.natCast_le_natCast.mp (by simpa using hm)
  have h15 := emultiplicity_fifteen_pow_sub_one_of_even hn
  have h5 := emultiplicity_five_pow_two_pow_sub_one m
  have hlt :
      emultiplicity (2 : ℤ) ((15 : ℤ) ^ n - 1) <
        emultiplicity (2 : ℤ) ((5 : ℤ) ^ (2 ^ m) - 1) := by
    rw [h15, h5, ← hvn]; exact_mod_cast (by omega : vn + 4 < m + 2)
  have hsub : (15 : ℤ) ^ n - (5 : ℤ) ^ (2 ^ m) =
      ((15 : ℤ) ^ n - 1) + -((5 : ℤ) ^ (2 ^ m) - 1) := by ring
  rw [hsub, emultiplicity_add_eq_min (by rw [emultiplicity_neg]; exact hlt.ne),
    emultiplicity_neg, min_eq_left hlt.le, h15, hvn]

/-- Finite `ℕ`-valued formula `multiplicity 2 (15 ^ n - 5 ^ (2 ^ m)) = multiplicity 2 n + 4` for a
nonzero even natural `n` and `multiplicity 2 n + 3 ≤ m`. -/
theorem multiplicity_fifteen_pow_sub_five_pow_two_pow {n m : ℕ} (hn : Even n) (hn0 : n ≠ 0)
    (hm : multiplicity (2 : ℤ) n + 3 ≤ m) :
    multiplicity (2 : ℤ) ((15 : ℤ) ^ n - (5 : ℤ) ^ (2 ^ m)) = multiplicity (2 : ℤ) n + 4 := by
  have hnZ : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hem : emultiplicity (2 : ℤ) n + 3 ≤ m := by
    rw [← coe_multiplicity_two_eq hnZ]; exact_mod_cast hm
  have hres := emultiplicity_fifteen_pow_sub_five_pow_two_pow hn hem
  rw [← coe_multiplicity_two_eq hnZ] at hres
  exact multiplicity_eq_of_emultiplicity_eq_some (by exact_mod_cast hres)

/-- For every even natural number `n` (including `n = 0`), `v₂(15 ^ n - 5 ^ (2 ^ m))` converges in
`ℕ∞` to `v₂(n) + 4` as `m → ∞`. -/
theorem tendsto_fifteen_pow_sub_five_pow_two_pow {n : ℕ} (hn : Even n) :
    Filter.Tendsto (fun m : ℕ ↦ emultiplicity (2 : ℤ) ((15 : ℤ) ^ n - (5 : ℤ) ^ (2 ^ m)))
      Filter.atTop (nhds (emultiplicity (2 : ℤ) n + 4)) := by
  rw [← emultiplicity_fifteen_pow_sub_one_of_even hn]
  simpa using tendsto_emultiplicity_pow_sub_pow_two_pow_mul (a := 15) (Int.odd_iff.mpr rfl) n 1

/-- At `m = 8`, for every even natural number `n` with `1 ≤ n ≤ 50`,
`multiplicity 2 (15 ^ n - 5 ^ (2 ^ 8)) = multiplicity 2 n + 4`. -/
theorem fifteen_pow_sub_five_pow_two_pow_eight {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n)
    (hn50 : n ≤ 50) :
    multiplicity (2 : ℤ) ((15 : ℤ) ^ n - (5 : ℤ) ^ (2 ^ 8)) = multiplicity (2 : ℤ) n + 4 := by
  have hv_le : multiplicity (2 : ℤ) n ≤ 5 := by
    by_contra hgt
    have hdvdZ : (2 : ℤ) ^ 6 ∣ (n : ℤ) :=
      (pow_dvd_pow (2 : ℤ) (by omega : 6 ≤ multiplicity (2 : ℤ) n)).trans
        (pow_multiplicity_dvd (2 : ℤ) (n : ℤ))
    have hle64 := Nat.le_of_dvd (by omega) (by exact_mod_cast hdvdZ : 64 ∣ n)
    omega
  exact multiplicity_fifteen_pow_sub_five_pow_two_pow hn (by omega) (by omega)

/-- For any fixed `m : ℕ`, the identity `v₂(15 ^ n - 5 ^ (2 ^ m)) = v₂(n) + 4` does not hold
uniformly for all positive even integers `n`: at `n = 2 ^ (m + 1)` the valuation equals `m + 2`
rather than `m + 5`. -/
theorem not_forall_even_fifteen_pow_sub_five_pow_two_pow (m : ℕ) :
    ¬ ∀ n : ℕ, Even n → n ≠ 0 →
      emultiplicity (2 : ℤ) ((15 : ℤ) ^ n - (5 : ℤ) ^ (2 ^ m)) = emultiplicity (2 : ℤ) n + 4 := by
  intro h
  have hn_even : Even (2 ^ (m + 1)) := ⟨2 ^ m, by ring⟩
  have hspec := h (2 ^ (m + 1)) hn_even (pow_ne_zero (m + 1) (by decide))
  have h15 : emultiplicity (2 : ℤ) ((15 : ℤ) ^ (2 ^ (m + 1)) - 1) = ((m + 5 : ℕ) : ℕ∞) := by
    rw [emultiplicity_fifteen_pow_sub_one_of_even hn_even, emultiplicity_two_pow_nat (m + 1)]
    push_cast; ring
  have h5 : emultiplicity (2 : ℤ) ((5 : ℤ) ^ (2 ^ m) - 1) = ((m + 2 : ℕ) : ℕ∞) := by
    rw [emultiplicity_five_pow_two_pow_sub_one m]; push_cast; rfl
  have hgt :
      emultiplicity (2 : ℤ) ((5 : ℤ) ^ (2 ^ m) - 1) <
        emultiplicity (2 : ℤ) ((15 : ℤ) ^ (2 ^ (m + 1)) - 1) := by
    rw [h5, h15]; exact ENat.natCast_lt_natCast.mpr (by omega)
  have hsub : (15 : ℤ) ^ (2 ^ (m + 1)) - (5 : ℤ) ^ (2 ^ m) =
      ((15 : ℤ) ^ (2 ^ (m + 1)) - 1) - ((5 : ℤ) ^ (2 ^ m) - 1) := by ring
  rw [hsub, emultiplicity_sub_of_gt hgt, h5, emultiplicity_two_pow_nat (m + 1)] at hspec
  have hnat : m + 2 = m + 1 + 4 := ENat.natCast_inj.mp (by exact_mod_cast hspec)
  omega

/-! ### Section 5.2: Dyadic Iwasawa logarithm and 2-adic exponent approximations -/

/-- Every odd integer `a` is coprime to `2`, hence defines a canonical unit in `ℤ_[2]ˣ`. -/
noncomputable def oddIntToUnits {a : ℤ} (ha : Odd a) : ℤ_[2]ˣ :=
  ((PadicInt.isUnit_intCast_iff (p := 2) (z := a)).mpr
    (by rw [Nat.cast_ofNat, ← even_iff_two_dvd, Int.not_even_iff_odd]; exact ha)).unit

/-- Coercing `oddIntToUnits ha` to `ℤ_[2]` recovers `(a : ℤ_[2])`. -/
@[simp, grind =]
theorem coe_oddIntToUnits {a : ℤ} (ha : Odd a) :
    ((oddIntToUnits ha : ℤ_[2]ˣ) : ℤ_[2]) = (a : ℤ_[2]) := by
  rw [oddIntToUnits, IsUnit.unit_spec]

private lemma norm_sq_sub_one_le_two_inv_sq (u : ℤ_[2]ˣ) :
    ‖(((u : ℤ_[2]) : ℚ_[2]) ^ 2) - 1‖ ≤ (2 : ℝ) ^ (-(2 : ℤ)) := by
  have hmem2 : u ^ 2 ∈ TauCeti.unitsPrincipal 2 2 :=
    TauCeti.unitsPrincipal_antitone 2 (by decide : 2 ≤ 3)
      (TauCeti.sq_mem_unitsPrincipal_succ_of_mem_unitsPlusMinus
        (TauCeti.unitsPlusMinus_two ▸ Subgroup.mem_top u))
  simpa [PadicInt.norm_def] using TauCeti.mem_unitsPrincipal_iff_norm.mp hmem2

private lemma norm_coe_sub_one_le_of_mem_unitsPrincipal_two {u : ℤ_[2]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal 2 2) :
    ‖((u : ℤ_[2]) : ℚ_[2]) - 1‖ ≤ (2 : ℝ) ^ (-(2 : ℤ)) := by
  simpa [PadicInt.norm_def] using TauCeti.mem_unitsPrincipal_iff_norm.mp hu

/-- The canonical 2-adic Iwasawa logarithm on `ℤ_[2]ˣ`, defined via `NormedSpace.log` as
`log (u ^ 2) / 2` in `ℚ_[2]`. Since `u ^ 2 ∈ 1 + 8ℤ_[2] ⊆ 1 + 4ℤ_[2]` for every `u : ℤ_[2]ˣ`, it is
a group homomorphism trivial on `{±1}` that agrees with `NormedSpace.log` on `1 + 4ℤ_[2]`. -/
noncomputable def dyadicIwasawaLog (u : ℤ_[2]ˣ) : ℚ_[2] :=
  NormedSpace.log (((u : ℤ_[2]) : ℚ_[2]) ^ 2) / 2

/-- Defining formula for `dyadicIwasawaLog`. -/
theorem dyadicIwasawaLog_def (u : ℤ_[2]ˣ) :
    dyadicIwasawaLog u = NormedSpace.log (((u : ℤ_[2]) : ℚ_[2]) ^ 2) / 2 := by
  rfl

/-- `dyadicIwasawaLog` vanishes at `1`. -/
@[simp, grind =]
theorem dyadicIwasawaLog_one : dyadicIwasawaLog 1 = 0 := by
  simp [dyadicIwasawaLog]

/-- `dyadicIwasawaLog` is invariant under negation (`-1` is 2-torsion in `ℤ_[2]ˣ`). -/
@[simp, grind =]
theorem dyadicIwasawaLog_neg (u : ℤ_[2]ˣ) : dyadicIwasawaLog (-u) = dyadicIwasawaLog u := by
  simp [dyadicIwasawaLog]

/-- `dyadicIwasawaLog` vanishes at `-1`. -/
@[grind =]
theorem dyadicIwasawaLog_neg_one : dyadicIwasawaLog (-1) = 0 := by
  rw [dyadicIwasawaLog_neg, dyadicIwasawaLog_one]

/-- `dyadicIwasawaLog` converts multiplication in `ℤ_[2]ˣ` into addition in `ℚ_[2]`. -/
@[simp, grind =]
theorem dyadicIwasawaLog_mul (u v : ℤ_[2]ˣ) :
    dyadicIwasawaLog (u * v) = dyadicIwasawaLog u + dyadicIwasawaLog v := by
  have hmul : (((u * v : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) ^ 2 =
      (((u : ℤ_[2]) : ℚ_[2]) ^ 2) * (((v : ℤ_[2]) : ℚ_[2]) ^ 2) := by push_cast; ring
  rw [dyadicIwasawaLog, hmul,
    Padic.log_mul (i := 2) (by decide) (norm_sq_sub_one_le_two_inv_sq u)
      (norm_sq_sub_one_le_two_inv_sq v),
    add_div, ← dyadicIwasawaLog, ← dyadicIwasawaLog]

/-- `dyadicIwasawaLog` negates under inversion in `ℤ_[2]ˣ`. -/
@[simp, grind =]
theorem dyadicIwasawaLog_inv (u : ℤ_[2]ˣ) :
    dyadicIwasawaLog u⁻¹ = -dyadicIwasawaLog u :=
  eq_neg_of_add_eq_zero_left (by rw [← dyadicIwasawaLog_mul, inv_mul_cancel, dyadicIwasawaLog_one])

/-- `dyadicIwasawaLog` pulls out natural exponents as scalar multiples in `ℚ_[2]`. -/
@[simp, grind =]
theorem dyadicIwasawaLog_pow (u : ℤ_[2]ˣ) (n : ℕ) :
    dyadicIwasawaLog (u ^ n) = (n : ℚ_[2]) * dyadicIwasawaLog u := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, dyadicIwasawaLog_mul, ih, Nat.cast_add, Nat.cast_one, add_one_mul]

/-- On the principal unit group `1 + 4ℤ_[2]` (`TauCeti.unitsPrincipal 2 2`), `dyadicIwasawaLog`
agrees with `NormedSpace.log`. -/
theorem dyadicIwasawaLog_eq_log_of_mem_unitsPrincipal_two {u : ℤ_[2]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal 2 2) :
    dyadicIwasawaLog u = NormedSpace.log ((u : ℤ_[2]) : ℚ_[2]) := by
  have hnorm := norm_coe_sub_one_le_of_mem_unitsPrincipal_two hu
  rw [dyadicIwasawaLog, sq, Padic.log_mul (i := 2) (by decide) hnorm hnorm, ← two_mul,
    mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℚ_[2]) ≠ 0)]

/-- Outside `1 + 4ℤ_[2]`, `u ≡ -1 (mod 4)` so `-u ∈ 1 + 4ℤ_[2]` and `dyadicIwasawaLog u` equals
`NormedSpace.log (-(u : ℚ_[2]))`. -/
theorem dyadicIwasawaLog_eq_log_neg_of_notMem_unitsPrincipal_two {u : ℤ_[2]ˣ}
    (hu : u ∉ TauCeti.unitsPrincipal 2 2) :
    dyadicIwasawaLog u = NormedSpace.log (-((u : ℤ_[2]) : ℚ_[2])) := by
  rw [← dyadicIwasawaLog_neg,
    dyadicIwasawaLog_eq_log_of_mem_unitsPrincipal_two
      (TauCeti.neg_mem_unitsPrincipal_two_two_iff.mpr hu)]
  simp

/-- Ultrametric norm formula for `dyadicIwasawaLog`: `‖dyadicIwasawaLog u‖ = 2 * ‖u ^ 2 - 1‖`. -/
theorem norm_dyadicIwasawaLog (u : ℤ_[2]ˣ) :
    ‖dyadicIwasawaLog u‖ = 2 * ‖(((u : ℤ_[2]) : ℚ_[2]) ^ 2) - 1‖ := by
  have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
  rw [dyadicIwasawaLog, norm_div,
    Padic.norm_log (i := 2) (by decide) (norm_sq_sub_one_le_two_inv_sq u),
    hnorm2, div_inv_eq_mul, mul_comm]

private lemma norm_intCast_padic_eq_of_emultiplicity_eq {z : ℤ} {k : ℕ}
    (hz : emultiplicity (2 : ℤ) z = k) :
    ‖(z : ℚ_[2])‖ = (2 : ℝ) ^ (-(k : ℤ)) := by
  obtain ⟨hdvd, hndvd⟩ := emultiplicity_eq_coe.mp hz
  have hz0 : (z : ℤ_[2]) ≠ 0 := fun h0 =>
    hndvd (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _)
  have hdvd_p := (PadicInt.pow_p_dvd_int_iff (p := 2) k z).mpr hdvd
  have hndvd_p := (PadicInt.pow_p_dvd_int_iff (p := 2) (k + 1) z).not.mpr hndvd
  have hle := (PadicInt.mem_span_pow_iff_le_valuation (z : ℤ_[2]) hz0 k).mp
    (Ideal.mem_span_singleton.mpr hdvd_p)
  have hlt : ¬(k + 1 ≤ (z : ℤ_[2]).valuation) := fun hge =>
    hndvd_p (Ideal.mem_span_singleton.mp
      ((PadicInt.mem_span_pow_iff_le_valuation (z : ℤ_[2]) hz0 (k + 1)).mpr hge))
  rw [← PadicInt.coe_intCast, ← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation hz0,
    show (z : ℤ_[2]).valuation = k by omega]
  norm_num

private lemma pow_even_mem_unitsPrincipal_two (u : ℤ_[2]ˣ) {n : ℕ} (hn : Even n) :
    u ^ n ∈ TauCeti.unitsPrincipal 2 2 := by
  obtain ⟨k, rfl⟩ := hn
  have hsq : u ^ 2 ∈ TauCeti.unitsPrincipal 2 2 :=
    TauCeti.unitsPrincipal_antitone 2 (by decide : 2 ≤ 3)
      (TauCeti.sq_mem_unitsPrincipal_succ_of_mem_unitsPlusMinus
        (TauCeti.unitsPlusMinus_two ▸ Subgroup.mem_top u))
  rw [show k + k = 2 * k by ring, pow_mul]
  exact (TauCeti.unitsPrincipal 2 2).pow_mem hsq k

private lemma norm_mul_dyadicIwasawaLog_even (u : ℤ_[2]ˣ) {d : ℕ} (hd : Even d) :
    ‖(d : ℚ_[2]) * dyadicIwasawaLog u‖ = ‖(((u : ℤ_[2]) : ℚ_[2]) ^ d) - 1‖ := by
  have hmem := pow_even_mem_unitsPrincipal_two u hd
  have hlog : (d : ℚ_[2]) * dyadicIwasawaLog u =
      NormedSpace.log ((((u ^ d : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2])) := by
    rw [← dyadicIwasawaLog_pow, dyadicIwasawaLog_eq_log_of_mem_unitsPrincipal_two hmem]
  rw [hlog,
    Padic.norm_log (i := 2) (by decide) (norm_coe_sub_one_le_of_mem_unitsPrincipal_two hmem)]
  simp

private lemma dyadicIwasawaLog_oddIntToUnits_ne_zero {a : ℤ} (ha : Odd a) (ha1 : a ≠ 1)
    (han1 : a ≠ -1) :
    dyadicIwasawaLog (oddIntToUnits ha) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_dyadicIwasawaLog, coe_oddIntToUnits, PadicInt.coe_intCast]
  refine mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr fun hsq => ?_)
  rcases sq_eq_one_iff.mp (sub_eq_zero.mp (by exact_mod_cast hsq : a ^ 2 - 1 = 0)) with rfl | rfl
  · exact ha1 rfl
  · exact han1 rfl

/-- The filter `Filter.comap (Nat.cast : ℕ → ℤ_[2]) (nhds β)` of natural numbers approaching any
2-adic integer `β : ℤ_[2]` is non-empty (`Filter.NeBot`), witnessed by the truncations `β.appr k`.
-/
theorem neBot_comap_natCast_nhds (β : ℤ_[2]) :
    (Filter.comap (Nat.cast : ℕ → ℤ_[2]) (nhds β)).NeBot := by
  have hmap : Filter.map β.appr Filter.atTop ≤
      Filter.comap (Nat.cast : ℕ → ℤ_[2]) (nhds β) := by
    rw [← Filter.tendsto_iff_comap]; exact PadicInt.tendsto_appr β
  exact Filter.neBot_of_le hmap

private lemma norm_pow_sub_one_le_of_emultiplicity_le {a c : ℤ} (ha1 : a ≠ 1) (han1 : a ≠ -1)
    {d : ℕ} (hcond : emultiplicity (2 : ℤ) (a ^ 2 - 1) ≤ emultiplicity (2 : ℤ) (c ^ d - 1)) :
    ‖((c ^ d - 1 : ℤ) : ℚ_[2])‖ ≤ ‖((a ^ 2 - 1 : ℤ) : ℚ_[2])‖ := by
  have ha2_ne : a ^ 2 - 1 ≠ 0 := fun h0 => by
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h0) with rfl | rfl <;> contradiction
  have ha2_fin := finiteMultiplicity_iff_emultiplicity_ne_top.mp (finiteMultiplicity_two_int ha2_ne)
  lift emultiplicity (2 : ℤ) (a ^ 2 - 1) to ℕ using ha2_fin with va hva
  have hnorm_a2 := norm_intCast_padic_eq_of_emultiplicity_eq hva.symm
  by_cases hcd0 : c ^ d - 1 = 0
  · simp [hcd0]
  · have hcd_fin := finiteMultiplicity_iff_emultiplicity_ne_top.mp (finiteMultiplicity_two_int hcd0)
    lift emultiplicity (2 : ℤ) (c ^ d - 1) to ℕ using hcd_fin with vc hvc
    rw [hnorm_a2, norm_intCast_padic_eq_of_emultiplicity_eq hvc.symm]
    exact zpow_le_zpow_right₀ (by norm_num)
      (neg_le_neg (Int.ofNat_le.mpr (ENat.natCast_le_natCast.mp hcond)))

/-- For odd integers `a, c` with `a ≠ ±1` and an even exponent `d` satisfying
`v₂(a ^ 2 - 1) ≤ v₂(c ^ d - 1)`, there exists a unique 2-adic integer `β : ℤ_[2]` such that
`β * dyadicIwasawaLog a = d * dyadicIwasawaLog c` in `ℚ_[2]`. -/
theorem existsUnique_padicInt_mul_dyadicIwasawaLog_eq {a c : ℤ} (ha : Odd a) (hc : Odd c)
    (ha1 : a ≠ 1) (han1 : a ≠ -1) {d : ℕ} (hd : Even d)
    (hcond : emultiplicity (2 : ℤ) (a ^ 2 - 1) ≤ emultiplicity (2 : ℤ) (c ^ d - 1)) :
    ∃! β : ℤ_[2],
      (β : ℚ_[2]) * dyadicIwasawaLog (oddIntToUnits ha) =
        (d : ℚ_[2]) * dyadicIwasawaLog (oddIntToUnits hc) := by
  have hlog_ne := dyadicIwasawaLog_oddIntToUnits_ne_zero ha ha1 han1
  have hnorm_cd_le := norm_pow_sub_one_le_of_emultiplicity_le ha1 han1 hcond
  have hdiv_le :
      ‖((d : ℚ_[2]) * dyadicIwasawaLog (oddIntToUnits hc)) /
          dyadicIwasawaLog (oddIntToUnits ha)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hlog_ne),
      norm_mul_dyadicIwasawaLog_even (oddIntToUnits hc) hd, norm_dyadicIwasawaLog,
      coe_oddIntToUnits, coe_oddIntToUnits, PadicInt.coe_intCast, PadicInt.coe_intCast,
      show (c : ℚ_[2]) ^ d - 1 = ((c ^ d - 1 : ℤ) : ℚ_[2]) by push_cast; rfl,
      show (a : ℚ_[2]) ^ 2 - 1 = ((a ^ 2 - 1 : ℤ) : ℚ_[2]) by push_cast; rfl]
    linarith [norm_nonneg ((a ^ 2 - 1 : ℤ) : ℚ_[2])]
  refine ⟨Padic.lift _ hdiv_le, ?_, fun β' hβ' => ?_⟩
  · change ((Padic.lift _ hdiv_le : ℤ_[2]) : ℚ_[2]) * dyadicIwasawaLog (oddIntToUnits ha) =
      (d : ℚ_[2]) * dyadicIwasawaLog (oddIntToUnits hc)
    rw [PadicInt.coe_lift]; exact div_mul_cancel₀ _ hlog_ne
  · ext; rw [PadicInt.coe_lift]; exact (eq_div_iff hlog_ne).mpr hβ'

/-- Whenever `v₂(a ^ 2 - 1) ≤ v₂(c ^ d - 1)` for odd `a, c` (`a ≠ ±1`) and even `d`, any `β : ℤ_[2]`
satisfying `β * dyadicIwasawaLog a = d * dyadicIwasawaLog c` is an even 2-adic integer (`2 ∣ β`). -/
theorem two_dvd_padicInt_of_mul_dyadicIwasawaLog_eq {a c : ℤ} (ha : Odd a) (hc : Odd c)
    (ha1 : a ≠ 1) (han1 : a ≠ -1) {d : ℕ} (hd : Even d)
    (hcond : emultiplicity (2 : ℤ) (a ^ 2 - 1) ≤ emultiplicity (2 : ℤ) (c ^ d - 1))
    {β : ℤ_[2]}
    (hβ : (β : ℚ_[2]) * dyadicIwasawaLog (oddIntToUnits ha) =
      (d : ℚ_[2]) * dyadicIwasawaLog (oddIntToUnits hc)) :
    (2 : ℤ_[2]) ∣ β := by
  have ha2_ne : a ^ 2 - 1 ≠ 0 := fun h0 => by
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h0) with rfl | rfl <;> contradiction
  have hnorm_cd_le := norm_pow_sub_one_le_of_emultiplicity_le ha1 han1 hcond
  have hnorm_eq := congrArg norm hβ
  rw [norm_mul, PadicInt.norm_coe, norm_mul_dyadicIwasawaLog_even (oddIntToUnits hc) hd,
    norm_dyadicIwasawaLog, coe_oddIntToUnits, coe_oddIntToUnits, PadicInt.coe_intCast,
    PadicInt.coe_intCast, show (c : ℚ_[2]) ^ d - 1 = ((c ^ d - 1 : ℤ) : ℚ_[2]) by push_cast; rfl,
    show (a : ℚ_[2]) ^ 2 - 1 = ((a ^ 2 - 1 : ℤ) : ℚ_[2]) by push_cast; rfl] at hnorm_eq
  have hpos : 0 < ‖((a ^ 2 - 1 : ℤ) : ℚ_[2])‖ := norm_pos_iff.mpr (Int.cast_ne_zero.mpr ha2_ne)
  exact (PadicInt.norm_lt_one_iff_dvd (p := 2) β).mp (by nlinarith)

/-- Exact ultrametric norm identity for even exponents `n`: whenever
`β * dyadicIwasawaLog a = d * dyadicIwasawaLog c` for odd `a, c` and even `d`,
`‖(a ^ n - c ^ d : ℚ_[2])‖ = ‖(n : ℤ_[2]) - β‖ * ‖dyadicIwasawaLog a‖`. -/
theorem norm_pow_sub_pow_eq_of_mul_dyadicIwasawaLog_eq {a c : ℤ} (ha : Odd a) (hc : Odd c)
    {d : ℕ} (hd : Even d) {β : ℤ_[2]}
    (hβ : (β : ℚ_[2]) * dyadicIwasawaLog (oddIntToUnits ha) =
      (d : ℚ_[2]) * dyadicIwasawaLog (oddIntToUnits hc))
    {n : ℕ} (hn : Even n) :
    ‖((a ^ n - c ^ d : ℤ) : ℚ_[2])‖ =
      ‖(n : ℤ_[2]) - β‖ * ‖dyadicIwasawaLog (oddIntToUnits ha)‖ := by
  let ua := oddIntToUnits ha
  let uc := oddIntToUnits hc
  let q : ℤ_[2]ˣ := ua ^ n * (uc ^ d)⁻¹
  have hq_mem : q ∈ TauCeti.unitsPrincipal 2 2 :=
    (TauCeti.unitsPrincipal 2 2).mul_mem (pow_even_mem_unitsPrincipal_two ua hn)
      ((TauCeti.unitsPrincipal 2 2).inv_mem (pow_even_mem_unitsPrincipal_two uc hd))
  have hlog_q : NormedSpace.log (((q : ℤ_[2]) : ℚ_[2])) =
      (((n : ℤ_[2]) - β : ℤ_[2]) : ℚ_[2]) * dyadicIwasawaLog ua := by
    rw [← dyadicIwasawaLog_eq_log_of_mem_unitsPrincipal_two hq_mem]
    change dyadicIwasawaLog (ua ^ n * (uc ^ d)⁻¹) =
      (((n : ℤ_[2]) - β : ℤ_[2]) : ℚ_[2]) * dyadicIwasawaLog ua
    rw [dyadicIwasawaLog_mul, dyadicIwasawaLog_inv, dyadicIwasawaLog_pow, dyadicIwasawaLog_pow,
      ← hβ, PadicInt.coe_sub, PadicInt.coe_natCast]
    ring
  have hnorm_log :=
    Padic.norm_log (i := 2) (by decide) (norm_coe_sub_one_le_of_mem_unitsPrincipal_two hq_mem)
  have hsub_mul :
      ((((q : ℤ_[2]) : ℚ_[2])) - 1) * (((uc ^ d : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) =
        ((a ^ n - c ^ d : ℤ) : ℚ_[2]) := by
    have hq_mul : q * uc ^ d = ua ^ n := inv_mul_cancel_right (ua ^ n) (uc ^ d)
    have hval := congrArg (fun u : ℤ_[2]ˣ ↦ ((u : ℤ_[2]) : ℚ_[2])) hq_mul
    rw [sub_mul, show (((q : ℤ_[2]) : ℚ_[2])) * (((uc ^ d : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) =
      (((ua ^ n : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) by simpa only [Units.val_mul, PadicInt.coe_mul]
        using hval, one_mul]
    simp [ua, uc]
  calc
    ‖((a ^ n - c ^ d : ℤ) : ℚ_[2])‖ =
        ‖((((q : ℤ_[2]) : ℚ_[2])) - 1) * (((uc ^ d : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2])‖ := by
      rw [hsub_mul]
    _ = ‖(((q : ℤ_[2]) : ℚ_[2])) - 1‖ := by
      rw [norm_mul, PadicInt.norm_coe, PadicInt.norm_units, mul_one]
    _ = ‖NormedSpace.log (((q : ℤ_[2]) : ℚ_[2]))‖ := hnorm_log.symm
    _ = ‖(n : ℤ_[2]) - β‖ * ‖dyadicIwasawaLog ua‖ := by rw [hlog_q, norm_mul, PadicInt.norm_coe]

/-- General 2-adic valuation limit theorem: for odd integers `a, c`, even `d`, and an even 2-adic
integer `β : ℤ_[2]` (`2 ∣ β`) satisfying `β * dyadicIwasawaLog a = d * dyadicIwasawaLog c`,
`v₂(a ^ n - c ^ d) → ⊤` in `ℕ∞` as `n : ℕ` approaches `β` in `ℤ_[2]`. -/
theorem tendsto_emultiplicity_pow_sub_pow_comap_nhds {a c : ℤ} (ha : Odd a) (hc : Odd c)
    {d : ℕ} (hd : Even d) {β : ℤ_[2]} (hβ2 : (2 : ℤ_[2]) ∣ β)
    (hβ : (β : ℚ_[2]) * dyadicIwasawaLog (oddIntToUnits ha) =
      (d : ℚ_[2]) * dyadicIwasawaLog (oddIntToUnits hc)) :
    Filter.Tendsto (fun n : ℕ ↦ emultiplicity (2 : ℤ) (a ^ n - c ^ d))
      (Filter.comap (Nat.cast : ℕ → ℤ_[2]) (nhds β)) (nhds (⊤ : ℕ∞)) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro k
  let r : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
  refine ⟨Metric.ball β r, Metric.ball_mem_nhds β (by positivity), fun n hn => ?_⟩
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hn
  have hr_lt_one : r < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
  have hβ_lt : ‖β‖ < 1 := (PadicInt.norm_lt_one_iff_dvd (p := 2) β).mpr hβ2
  have hn_norm_lt : ‖(n : ℤ_[2])‖ < 1 := by
    rw [show (n : ℤ_[2]) = ((n : ℤ_[2]) - β) + β by ring]
    exact (PadicInt.nonarchimedean _ _).trans_lt (max_lt (hn.trans hr_lt_one) hβ_lt)
  have hn_even : Even n := by
    have hdvd2 : ((2 : ℕ) : ℤ_[2]) ^ 1 ∣ (n : ℤ_[2]) := by
      simpa using (PadicInt.norm_lt_one_iff_dvd (p := 2) (n : ℤ_[2])).mp hn_norm_lt
    exact even_iff_two_dvd.mpr ((PadicInt.pow_p_dvd_natCast_iff (p := 2) 1 n).mp hdvd2)
  have hlog_le : ‖dyadicIwasawaLog (oddIntToUnits ha)‖ ≤ 1 := by
    rw [norm_dyadicIwasawaLog]
    exact (mul_le_mul_of_nonneg_left (norm_sq_sub_one_le_two_inv_sq (oddIntToUnits ha))
      (by positivity)).trans (by norm_num)
  have hdiff_le : ‖((a ^ n - c ^ d : ℤ) : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    rw [Nat.cast_ofNat, PadicInt.norm_def, PadicInt.coe_intCast,
      norm_pow_sub_pow_eq_of_mul_dyadicIwasawaLog_eq ha hc hd hβ hn_even]
    exact (mul_le_of_le_one_right (norm_nonneg _) hlog_le).trans hn.le
  have hdvd_p := Ideal.mem_span_singleton.mp
    ((PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) _ (k + 1)).mp hdiff_le)
  exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k)).trans_le
    (le_emultiplicity_of_pow_dvd
      ((PadicInt.pow_p_dvd_int_iff (p := 2) (k + 1) (a ^ n - c ^ d)).mp hdvd_p))

/-! ### Section 5.2: Concrete 2-adic limit for `v₂(15 ^ n - 5 ^ 8)` and truncation `202034` -/

private lemma norm_dyadicIwasawaLog_oddIntToUnits {a : ℤ} (ha : Odd a) {k : ℕ}
    (hk : emultiplicity (2 : ℤ) (a ^ 2 - 1) = k) :
    ‖dyadicIwasawaLog (oddIntToUnits ha)‖ = 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [norm_dyadicIwasawaLog, coe_oddIntToUnits, PadicInt.coe_intCast,
    show (a : ℚ_[2]) ^ 2 - 1 = ((a ^ 2 - 1 : ℤ) : ℚ_[2]) by push_cast; rfl,
    norm_intCast_padic_eq_of_emultiplicity_eq hk]

private lemma norm_dyadicIwasawaLog_five :
    ‖dyadicIwasawaLog (oddIntToUnits (Int.odd_iff.mpr rfl : Odd (5 : ℤ)))‖ =
      (2 : ℝ) ^ (-(2 : ℤ)) := by
  rw [norm_dyadicIwasawaLog_oddIntToUnits _
    (emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide) :
      emultiplicity (2 : ℤ) ((5 : ℤ) ^ 2 - 1) = (3 : ℕ))]
  norm_num

private lemma norm_dyadicIwasawaLog_fifteen :
    ‖dyadicIwasawaLog (oddIntToUnits (Int.odd_iff.mpr rfl : Odd (15 : ℤ)))‖ =
      (2 : ℝ) ^ (-(4 : ℤ)) := by
  rw [norm_dyadicIwasawaLog_oddIntToUnits _
    (emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide) :
      emultiplicity (2 : ℤ) ((15 : ℤ) ^ 2 - 1) = (5 : ℕ))]
  norm_num

private lemma norm_eight_log_five_div_log_fifteen :
    ‖8 * dyadicIwasawaLog (oddIntToUnits (Int.odd_iff.mpr rfl : Odd (5 : ℤ))) /
        dyadicIwasawaLog (oddIntToUnits (Int.odd_iff.mpr rfl : Odd (15 : ℤ)))‖ =
      (2 : ℝ) ^ (-(1 : ℤ)) := by
  have hnorm8 : ‖(8 : ℚ_[2])‖ = (2 : ℝ) ^ (-(3 : ℤ)) := by
    rw [show (8 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) ^ 3 by norm_num, Padic.norm_p_pow]; norm_num
  rw [norm_div, norm_mul, hnorm8, norm_dyadicIwasawaLog_five, norm_dyadicIwasawaLog_fifteen]
  norm_num

/-- The 2-adic integer `8 * log₂(5) / log₂(15) ∈ ℤ_[2]`, defined via `dyadicIwasawaLog` on the
odd dyadic units `5` and `15`. -/
noncomputable def eightLogFiveDivLogFifteen : ℤ_[2] :=
  Padic.lift
    (8 * dyadicIwasawaLog (oddIntToUnits (Int.odd_iff.mpr rfl : Odd (5 : ℤ))) /
      dyadicIwasawaLog (oddIntToUnits (Int.odd_iff.mpr rfl : Odd (15 : ℤ))))
    (by rw [norm_eight_log_five_div_log_fifteen]; norm_num)

/-- Coercing `eightLogFiveDivLogFifteen` to `ℚ_[2]` yields `8 * dyadicIwasawaLog 5 /
dyadicIwasawaLog 15`. -/
@[simp, grind =]
theorem coe_eightLogFiveDivLogFifteen :
    (eightLogFiveDivLogFifteen : ℚ_[2]) =
      8 * dyadicIwasawaLog (oddIntToUnits (Int.odd_iff.mpr rfl : Odd (5 : ℤ))) /
        dyadicIwasawaLog (oddIntToUnits (Int.odd_iff.mpr rfl : Odd (15 : ℤ))) := by
  rw [eightLogFiveDivLogFifteen, PadicInt.coe_lift]

/-- Direct expression of `eightLogFiveDivLogFifteen` in terms of `NormedSpace.log` on `ℚ_[2]`:
`(eightLogFiveDivLogFifteen : ℚ_[2]) = 8 * log 5 / log (-15)` (since `5 ≡ 1 (mod 4)` and
`-15 = 1 - 16 ≡ 1 (mod 4)`). -/
theorem coe_eightLogFiveDivLogFifteen_eq_div_log :
    (eightLogFiveDivLogFifteen : ℚ_[2]) =
      8 * NormedSpace.log (5 : ℚ_[2]) / NormedSpace.log (-15 : ℚ_[2]) := by
  have h5_mem : oddIntToUnits (Int.odd_iff.mpr rfl : Odd (5 : ℤ)) ∈
      TauCeti.unitsPrincipal 2 2 := by
    rw [TauCeti.mem_unitsPrincipal_iff, coe_oddIntToUnits]; exact ⟨1, by norm_num⟩
  have h15_nmem : oddIntToUnits (Int.odd_iff.mpr rfl : Odd (15 : ℤ)) ∉
      TauCeti.unitsPrincipal 2 2 := by
    rw [TauCeti.mem_unitsPrincipal_iff, coe_oddIntToUnits,
      show (((15 : ℤ) : ℤ_[2]) - 1) = ((14 : ℤ) : ℤ_[2]) by norm_num,
      PadicInt.pow_p_dvd_int_iff (p := 2)]
    decide
  rw [coe_eightLogFiveDivLogFifteen,
    dyadicIwasawaLog_eq_log_of_mem_unitsPrincipal_two h5_mem,
    dyadicIwasawaLog_eq_log_neg_of_notMem_unitsPrincipal_two h15_nmem,
    coe_oddIntToUnits, coe_oddIntToUnits]
  norm_cast

/-- Defining linear relation `eightLogFiveDivLogFifteen * log₂(15) = 8 * log₂(5)` in `ℚ_[2]`. -/
theorem eightLogFiveDivLogFifteen_spec :
    (eightLogFiveDivLogFifteen : ℚ_[2]) *
        dyadicIwasawaLog (oddIntToUnits (Int.odd_iff.mpr rfl : Odd (15 : ℤ))) =
      ((8 : ℕ) : ℚ_[2]) *
        dyadicIwasawaLog (oddIntToUnits (Int.odd_iff.mpr rfl : Odd (5 : ℤ))) := by
  rw [coe_eightLogFiveDivLogFifteen, Nat.cast_ofNat]
  exact div_mul_cancel₀ _
    (dyadicIwasawaLog_oddIntToUnits_ne_zero (Int.odd_iff.mpr rfl) (by decide) (by decide))

/-- Exact 2-adic norm `‖eightLogFiveDivLogFifteen‖ = 2⁻¹`. -/
theorem norm_eightLogFiveDivLogFifteen :
    ‖eightLogFiveDivLogFifteen‖ = (2 : ℝ) ^ (-(1 : ℤ)) := by
  rw [PadicInt.norm_def, coe_eightLogFiveDivLogFifteen, norm_eight_log_five_div_log_fifteen]

/-- `eightLogFiveDivLogFifteen` is divisible by `2` in `ℤ_[2]` (its 2-adic norm is `2⁻¹`). -/
theorem two_dvd_eightLogFiveDivLogFifteen :
    (2 : ℤ_[2]) ∣ eightLogFiveDivLogFifteen := by
  refine (PadicInt.norm_lt_one_iff_dvd (p := 2) eightLogFiveDivLogFifteen).mp ?_
  rw [norm_eightLogFiveDivLogFifteen]
  norm_num

/-- As `n : ℕ` approaches `8 * log₂(5) / log₂(15) ∈ ℤ_[2]` in the 2-adic topology,
`v₂(15 ^ n - 5 ^ 8) → ⊤` in `ℕ∞`. -/
theorem tendsto_fifteen_pow_sub_five_pow_eight :
    Filter.Tendsto (fun n : ℕ ↦ emultiplicity (2 : ℤ) ((15 : ℤ) ^ n - (5 : ℤ) ^ 8))
      (Filter.comap (Nat.cast : ℕ → ℤ_[2]) (nhds eightLogFiveDivLogFifteen)) (nhds (⊤ : ℕ∞)) :=
  tendsto_emultiplicity_pow_sub_pow_comap_nhds
    (Int.odd_iff.mpr rfl) (Int.odd_iff.mpr rfl) ⟨4, rfl⟩
    two_dvd_eightLogFiveDivLogFifteen eightLogFiveDivLogFifteen_spec

private lemma fifteen_pow_ne_five_pow_eight (n : ℕ) :
    (15 : ℤ) ^ n ≠ (5 : ℤ) ^ 8 := by
  rcases n with _ | k
  · decide
  · intro heq
    have hdvd3 : (3 : ℤ) ∣ (15 : ℤ) ^ (k + 1) := ⟨(15 : ℤ) ^ k * 5, by rw [pow_succ]; ring⟩
    rw [heq] at hdvd3
    exact (by decide : ¬((3 : ℤ) ∣ (5 : ℤ) ^ 8)) hdvd3

/-- Finite `ℕ`-valued 2-adic limit: as `n : ℕ` approaches `8 * log₂(5) / log₂(15) ∈ ℤ_[2]`,
`multiplicity 2 (15 ^ n - 5 ^ 8)` diverges to `Filter.atTop`. -/
theorem tendsto_multiplicity_fifteen_pow_sub_five_pow_eight :
    Filter.Tendsto (fun n : ℕ ↦ multiplicity (2 : ℤ) ((15 : ℤ) ^ n - (5 : ℤ) ^ 8))
      (Filter.comap (Nat.cast : ℕ → ℤ_[2]) (nhds eightLogFiveDivLogFifteen)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro m
  filter_upwards [(ENat.tendsto_nhds_top_iff_natCast_lt.mp
    tendsto_fifteen_pow_sub_five_pow_eight) m] with n hn
  rw [← coe_multiplicity_two_eq (sub_ne_zero.mpr (fifteen_pow_ne_five_pow_eight n))] at hn
  exact (ENat.natCast_lt_natCast.mp hn).le

/-- Evaluation of the 8-term binary sum `2 + 2 ^ 4 + 2 ^ 5 + 2 ^ 8 + 2 ^ 10 + 2 ^ 12 + 2 ^ 16 +
2 ^ 17 = 202034`. -/
theorem two_adic_expansion_sum_eq :
    (2 + 2 ^ 4 + 2 ^ 5 + 2 ^ 8 + 2 ^ 10 + 2 ^ 12 + 2 ^ 16 + 2 ^ 17 : ℕ) = 202034 := by
  norm_num

private lemma pow_two_pow_succ_modEq {m x : ℤ} {k : ℕ} {a r : ℤ}
    (hx : x ^ (2 ^ k) ≡ a [ZMOD m]) (hr : a * a ≡ r [ZMOD m]) :
    x ^ (2 ^ (k + 1)) ≡ r [ZMOD m] := by
  rw [pow_succ, pow_mul, sq]; exact (hx.mul hx).trans hr

private lemma pow_add_modEq {m x : ℤ} {u v : ℕ} {a b r : ℤ}
    (hu : x ^ u ≡ a [ZMOD m]) (hv : x ^ v ≡ b [ZMOD m]) (hr : a * b ≡ r [ZMOD m]) :
    x ^ (u + v) ≡ r [ZMOD m] := by
  rw [pow_add]; exact (hu.mul hv).trans hr

private lemma fifteen_pow_202034_sub_five_pow_eight_modEq :
    (15 : ℤ) ^ 202034 - (5 : ℤ) ^ 8 ≡ 67108864 [ZMOD 134217728] := by
  have s0 : (15 : ℤ) ^ (2 ^ 0) ≡ 15 [ZMOD 134217728] := by rfl
  have s1 := pow_two_pow_succ_modEq s0 (r := 225) (by decide)
  have s2 := pow_two_pow_succ_modEq s1 (r := 50625) (by decide)
  have s3 := pow_two_pow_succ_modEq s2 (r := 12753793) (by decide)
  have s4 := pow_two_pow_succ_modEq s3 (r := 100235009) (by decide)
  have s5 := pow_two_pow_succ_modEq s4 (r := 21229057) (by decide)
  have s6 := pow_two_pow_succ_modEq s5 (r := 63691777) (by decide)
  have s7 := pow_two_pow_succ_modEq s6 (r := 78100481) (by decide)
  have s8 := pow_two_pow_succ_modEq s7 (r := 93286401) (by decide)
  have s9 := pow_two_pow_succ_modEq s8 (r := 69132289) (by decide)
  have s10 := pow_two_pow_succ_modEq s9 (r := 71155713) (by decide)
  have s11 := pow_two_pow_succ_modEq s10 (r := 8093697) (by decide)
  have s12 := pow_two_pow_succ_modEq s11 (r := 16187393) (by decide)
  have s13 := pow_two_pow_succ_modEq s12 (r := 32374785) (by decide)
  have s14 := pow_two_pow_succ_modEq s13 (r := 64749569) (by decide)
  have s15 := pow_two_pow_succ_modEq s14 (r := 129499137) (by decide)
  have s16 := pow_two_pow_succ_modEq s15 (r := 124780545) (by decide)
  have s17 := pow_two_pow_succ_modEq s16 (r := 115343361) (by decide)
  have p4 := pow_add_modEq s1 s4 (r := 4298721) (by decide)
  have p5 := pow_add_modEq p4 s5 (r := 72861153) (by decide)
  have p8 := pow_add_modEq p5 s8 (r := 10040801) (by decide)
  have p10 := pow_add_modEq p8 s10 (r := 60749281) (by decide)
  have p12 := pow_add_modEq p10 s12 (r := 129365473) (by decide)
  have p16 := pow_add_modEq p12 s16 (r := 19264993) (by decide)
  have p17 : (15 : ℤ) ^ 202034 ≡ 67499489 [ZMOD 134217728] := by
    rw [← two_adic_expansion_sum_eq, show (2 : ℕ) = 2 ^ 1 from rfl]
    exact pow_add_modEq p16 s17 (r := 67499489) (by decide)
  exact (p17.sub (by decide : (5 : ℤ) ^ 8 ≡ 390625 [ZMOD 134217728])).trans (by decide)

/-- Exact extended 2-adic valuation `v₂(15 ^ 202034 - 5 ^ 8) = 26`. -/
theorem emultiplicity_fifteen_pow_202034_sub_five_pow_eight :
    emultiplicity (2 : ℤ) ((15 : ℤ) ^ 202034 - (5 : ℤ) ^ 8) = 26 := by
  have hmod := fifteen_pow_202034_sub_five_pow_eight_modEq
  generalize (15 : ℤ) ^ 202034 - (5 : ℤ) ^ 8 = X at hmod ⊢
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have heq : X = (2 : ℤ) ^ 26 * (1 + 2 * q) := by
    rw [show (2 : ℤ) ^ 26 = 67108864 by norm_num]; omega
  rw [← Nat.cast_ofNat (n := 26)]
  refine emultiplicity_eq_of_dvd_of_not_dvd ⟨1 + 2 * q, heq⟩ fun ⟨r, hr⟩ => ?_
  have hcancel : 1 + 2 * q = 2 * r := by
    rw [heq, show (2 : ℤ) ^ (26 + 1) = (2 : ℤ) ^ 26 * 2 by ring, mul_assoc] at hr
    exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ 26 ≠ 0) hr
  omega

/-- Finite `ℕ`-valued 2-adic valuation `multiplicity 2 (15 ^ 202034 - 5 ^ 8) = 26`. -/
theorem multiplicity_fifteen_pow_202034_sub_five_pow_eight :
    multiplicity (2 : ℤ) ((15 : ℤ) ^ 202034 - (5 : ℤ) ^ 8) = 26 :=
  multiplicity_eq_of_emultiplicity_eq_some
    (by exact_mod_cast emultiplicity_fifteen_pow_202034_sub_five_pow_eight)

/-- Exact 2-adic distance between `eightLogFiveDivLogFifteen` and `202034`: since
`v₂(15 ^ 202034 - 5 ^ 8) = 26` and `‖log₂(15)‖ = 2 ^ (-4)`, the ultrametric logarithm isometry
yields `‖eightLogFiveDivLogFifteen - 202034‖ = 2 ^ (-22)`. -/
theorem norm_eightLogFiveDivLogFifteen_sub_202034 :
    ‖eightLogFiveDivLogFifteen - (202034 : ℤ_[2])‖ = (2 : ℝ) ^ (-(22 : ℤ)) := by
  have hnorm_diff := norm_intCast_padic_eq_of_emultiplicity_eq
    emultiplicity_fifteen_pow_202034_sub_five_pow_eight
  have hiso := norm_pow_sub_pow_eq_of_mul_dyadicIwasawaLog_eq
    (Int.odd_iff.mpr rfl : Odd (15 : ℤ)) (Int.odd_iff.mpr rfl : Odd (5 : ℤ))
    (d := 8) ⟨4, rfl⟩ eightLogFiveDivLogFifteen_spec (n := 202034) ⟨101017, by decide⟩
  rw [hnorm_diff, norm_dyadicIwasawaLog_fifteen, Nat.cast_ofNat, norm_sub_rev] at hiso
  exact mul_right_cancel₀ (by positivity : (2 : ℝ) ^ (-(4 : ℤ)) ≠ 0)
    (hiso.symm.trans (by norm_num))

/-- For every truncation level `m` with `18 ≤ m ≤ 22`, the canonical 2-adic truncation of
`8 * log₂(5) / log₂(15) ∈ ℤ_[2]` modulo `2 ^ m` is `202034` (confirming that the 9th nonzero binary
term is `2 ^ 22`). -/
theorem appr_eightLogFiveDivLogFifteen_of_Icc {m : ℕ} (hm18 : 18 ≤ m) (hm22 : m ≤ 22) :
    eightLogFiveDivLogFifteen.appr m = 202034 := by
  have hlt : 202034 < 2 ^ m :=
    (by norm_num : 202034 < 2 ^ 18).trans_le (Nat.pow_le_pow_right (by decide) hm18)
  rw [PadicInt.appr_eq_iff_norm_sub_le _ hlt, Nat.cast_ofNat (n := 202034),
    Nat.cast_ofNat (n := 2), norm_eightLogFiveDivLogFifteen_sub_202034]
  exact zpow_le_zpow_right₀ (by norm_num) (neg_le_neg (Int.ofNat_le.mpr hm22))

/-- The truncation of `8 * log₂(5) / log₂(15) ∈ ℤ_[2]` modulo `2 ^ 18` equals the 8-term binary
expansion `2 + 2 ^ 4 + 2 ^ 5 + 2 ^ 8 + 2 ^ 10 + 2 ^ 12 + 2 ^ 16 + 2 ^ 17`. -/
theorem appr_eightLogFiveDivLogFifteen_eighteen :
    eightLogFiveDivLogFifteen.appr 18 =
      2 + 2 ^ 4 + 2 ^ 5 + 2 ^ 8 + 2 ^ 10 + 2 ^ 12 + 2 ^ 16 + 2 ^ 17 := by
  rw [two_adic_expansion_sum_eq]
  exact appr_eightLogFiveDivLogFifteen_of_Icc (by decide) (by decide)

end Papers.arxiv_2108_13471
