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
public import Mathlib.RingTheory.Multiplicity

import Mathlib.Tactic.Ring
import Papers.arxiv_2108_13471.ValuationBounds

/-!
# Dyadic Periodicity and Worked Examples for `v₂(a ^ n - c ^ d)`

This module formalizes Section 4 of Luca Onnis, *On the 2-adic valuation of ($a^b-c^d$)*
(`arXiv:2108.13471`), under standard Lean axioms. We establish the general dyadic periodicity
law governing `v₂(a ^ n - z)` along arithmetic progressions of period `2 ^ x` whenever the initial
valuation is strictly bounded by `max(v₂(a + 1), v₂(a - 1)) + x`, and instantiate the general
valuation theorems and periodic residue-class tables on all three concrete families treated in the
paper: `(a, c, d) = (255, 1023, 2)`, `(6145, 255, 64)`, and `(1537, 13, 32)`.

## Main declarations

* `emultiplicity_two_pow_sub_eq_of_lt`, `multiplicity_two_pow_sub_eq_of_lt`: general dyadic
  periodicity law `v₂(a ^ (n + 2 ^ x * k) - z) = m` for odd `a`, `1 ≤ x`, and
  `v₂(a ^ n - z) = m < max(v₂(a + 1), v₂(a - 1)) + x`.
* `example1_condition`, `example1_even`, `example1_odd`: verification of the regime inequality and
  parity-split valuation bounds for `255 ^ n - 1023 ^ 2`.
* `example1_table_one_add_two_mul`, `example1_table_two_add_four_mul`,
  `example1_table_four_add_eight_mul`, `example1_table_sixteen_mul`,
  `example1_table_twentyfour_add_thirtytwo_mul`, `example1_table_forty_add_sixtyfour_mul`: exact
  2-adic valuations across all six periodic families for `255 ^ n - 1023 ^ 2`.
* `example2_condition`, `example2_even`, `example2_odd`: verification of the regime inequality and
  parity-split valuation bounds for `6145 ^ n - 255 ^ 64`.
* `example2_table_one_add_two_mul`, `example2_table_two_add_four_mul`,
  `example2_table_four_add_eight_mul`, `example2_table_sixteen_mul`,
  `example2_table_twentyfour_add_thirtytwo_mul`, `example2_table_eight_add_sixtyfour_mul`: exact
  2-adic valuations across all six periodic families for `6145 ^ n - 255 ^ 64`.
* `example3_condition`, `example3_even`, `example3_odd`, `example3_all`: verification of the
  complementary regime inequality (away from the odd-exponent tie locus) and constant exact 2-adic
  valuation `v₂(1537 ^ n - 13 ^ 32) = 7` for all `n : ℕ`.

## Source correspondence

* Dyadic periodicity remarks (`main.tex` lines 453, 504–508):
  `emultiplicity_two_pow_sub_eq_of_lt`, `multiplicity_two_pow_sub_eq_of_lt`.
* Section 4.1 (Example 1 and Table 4.1, `main.tex` lines 427–469): `example1_condition`,
  `example1_even`, `example1_odd`, `example1_table_one_add_two_mul`,
  `example1_table_two_add_four_mul`, `example1_table_four_add_eight_mul`,
  `example1_table_sixteen_mul`, `example1_table_twentyfour_add_thirtytwo_mul`,
  `example1_table_forty_add_sixtyfour_mul`.
* Section 4.2 (Example 2 and Table 4.2, `main.tex` lines 470–508): `example2_condition`,
  `example2_even`, `example2_odd`, `example2_table_one_add_two_mul`,
  `example2_table_two_add_four_mul`, `example2_table_four_add_eight_mul`,
  `example2_table_sixteen_mul`, `example2_table_twentyfour_add_thirtytwo_mul`,
  `example2_table_eight_add_sixtyfour_mul`.
* Section 4.3 (Example 3, `main.tex` lines 509–528): `example3_condition`, `example3_even`,
  `example3_odd`, `example3_all`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_13471

/-! ### Private modular and valuation helpers -/

private lemma coe_multiplicity_two_eq_of_ne {z : ℤ} (hz : z ≠ 0) :
    (multiplicity (2 : ℤ) z : ℕ∞) = emultiplicity (2 : ℤ) z :=
  coe_multiplicity_eq_emultiplicity Nat.prime_two hz

private lemma emultiplicity_two_eq_of_modEq {z : ℤ} {m : ℕ}
    (hmod : z ≡ (2 : ℤ) ^ m [ZMOD (2 : ℤ) ^ (m + 1)]) :
    emultiplicity (2 : ℤ) z = m := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hz : z = (2 : ℤ) ^ m * (2 * q + 1) := by
    calc
      z = z - (2 : ℤ) ^ m + (2 : ℤ) ^ m := by ring
      _ = (2 : ℤ) ^ (m + 1) * q + (2 : ℤ) ^ m := by rw [hq]
      _ = (2 : ℤ) ^ m * (2 * q + 1) := by ring
  refine emultiplicity_eq_of_dvd_of_not_dvd ⟨2 * q + 1, hz⟩ ?_
  rintro ⟨r, hr⟩
  have hmul : (2 : ℤ) ^ m * (2 * q + 1) = (2 : ℤ) ^ m * (2 * r) := by
    calc
      (2 : ℤ) ^ m * (2 * q + 1) = z := hz.symm
      _ = (2 : ℤ) ^ (m + 1) * r := hr
      _ = (2 : ℤ) ^ m * (2 * r) := by ring
  have hcancel := mul_left_cancel₀ (pow_ne_zero m (by decide : (2 : ℤ) ≠ 0)) hmul
  omega

private lemma pow_modEq_one_add_mul_of_dvd_sq {x d m : ℤ}
    (hx : x ≡ 1 + d [ZMOD m]) (hd : m ∣ d ^ 2) (r : ℕ) :
    x ^ r ≡ 1 + (r : ℤ) * d [ZMOD m] := by
  induction r with
  | zero => simp [Int.ModEq.refl]
  | succ r ih =>
    have hmul : x ^ (r + 1) ≡ (1 + (r : ℤ) * d) * (1 + d) [ZMOD m] := by
      rw [pow_succ]
      exact ih.mul hx
    refine hmul.trans ?_
    rw [Int.modEq_iff_dvd]
    obtain ⟨q, hq⟩ := hd
    refine ⟨-(r : ℤ) * q, ?_⟩
    calc
      1 + ((r + 1 : ℕ) : ℤ) * d - (1 + (r : ℤ) * d) * (1 + d)
        = -(r : ℤ) * d ^ 2 := by push_cast; ring
      _ = -(r : ℤ) * (m * q) := by rw [hq]
      _ = m * (-(r : ℤ) * q) := by ring

/-! ### General dyadic periodicity law -/

/-- If an odd integer `a` satisfies `v₂(a ^ n - z) = m` with
`m < max(v₂(a + 1), v₂(a - 1)) + x` for `1 ≤ x`, then shifting the exponent `n` by any multiple of
`2 ^ x` preserves the extended 2-adic valuation `m`. -/
theorem emultiplicity_two_pow_sub_eq_of_lt {a z : ℤ} (ha : Odd a) {n x k m : ℕ} (hx : 1 ≤ x)
    (hm : emultiplicity (2 : ℤ) (a ^ n - z) = m)
    (hlt : (m : ℕ∞) < max (emultiplicity (2 : ℤ) (a + 1)) (emultiplicity (2 : ℤ) (a - 1)) + x) :
    emultiplicity (2 : ℤ) (a ^ (n + 2 ^ x * k) - z) = m := by
  have heven : Even (2 ^ x * k) := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hx
    exact ⟨2 ^ u * k, by ring⟩
  have hx_le : (x : ℕ∞) ≤ emultiplicity (2 : ℤ) (2 ^ x * k : ℕ) :=
    le_emultiplicity_of_pow_dvd ⟨k, by push_cast; ring⟩
  have hpow1 :
      max (emultiplicity (2 : ℤ) (a + 1)) (emultiplicity (2 : ℤ) (a - 1)) + x ≤
        emultiplicity (2 : ℤ) (a ^ (2 ^ x * k) - 1) := by
    rw [emultiplicity_two_pow_sub_one_of_even ha heven]
    exact add_le_add le_rfl hx_le
  have hterm1 :
      emultiplicity (2 : ℤ) (a ^ (2 ^ x * k) - 1) ≤
        emultiplicity (2 : ℤ) (a ^ n * (a ^ (2 ^ x * k) - 1)) := by
    have hmul :
        emultiplicity (2 : ℤ) (a ^ n * (a ^ (2 ^ x * k) - 1)) =
          emultiplicity (2 : ℤ) (a ^ n) + emultiplicity (2 : ℤ) (a ^ (2 ^ x * k) - 1) :=
      emultiplicity_mul_of_prime Nat.prime_two _ _
    rw [hmul]
    exact le_add_self
  have hstrict :
      emultiplicity (2 : ℤ) (a ^ n - z) <
        emultiplicity (2 : ℤ) (a ^ n * (a ^ (2 ^ x * k) - 1)) := by
    rw [hm]
    exact hlt.trans_le (hpow1.trans hterm1)
  have hsplit : a ^ (n + 2 ^ x * k) - z = a ^ n * (a ^ (2 ^ x * k) - 1) + (a ^ n - z) := by
    rw [pow_add]
    ring
  rw [hsplit, emultiplicity_add_eq_min hstrict.ne', min_eq_right hstrict.le, hm]

/-- Finite `ℕ`-valued dyadic periodicity law: for an odd integer `a` with `a ≠ 1` and `a ≠ -1`,
`1 ≤ x`, and `a ^ n - z ≠ 0`, if `v₂(a ^ n - z) = m < max(v₂(a + 1), v₂(a - 1)) + x`, then
`v₂(a ^ (n + 2 ^ x * k) - z) = m` for every `k : ℕ`. -/
theorem multiplicity_two_pow_sub_eq_of_lt {a z : ℤ} (ha : Odd a) (ha1 : a ≠ 1) (ha_neg1 : a ≠ -1)
    {n x k m : ℕ} (hx : 1 ≤ x) (hanz : a ^ n - z ≠ 0)
    (hm : multiplicity (2 : ℤ) (a ^ n - z) = m)
    (hlt : m < max (multiplicity (2 : ℤ) (a + 1)) (multiplicity (2 : ℤ) (a - 1)) + x) :
    multiplicity (2 : ℤ) (a ^ (n + 2 ^ x * k) - z) = m := by
  have hem : emultiplicity (2 : ℤ) (a ^ n - z) = m := by
    rw [← coe_multiplicity_two_eq_of_ne hanz, hm]
  have hmax_coe :
      ((max (multiplicity (2 : ℤ) (a + 1)) (multiplicity (2 : ℤ) (a - 1)) + x : ℕ) : ℕ∞) =
        max (emultiplicity (2 : ℤ) (a + 1)) (emultiplicity (2 : ℤ) (a - 1)) + x := by
    rw [ENat.natCast_add]
    congr 1
    rcases le_total (multiplicity (2 : ℤ) (a + 1)) (multiplicity (2 : ℤ) (a - 1)) with h | h
    · have h' : (multiplicity (2 : ℤ) (a + 1) : ℕ∞) ≤ (multiplicity (2 : ℤ) (a - 1) : ℕ∞) :=
        ENat.natCast_le_natCast.mpr h
      rw [max_eq_right h, ← coe_multiplicity_two_eq_of_ne (by omega : a + 1 ≠ 0),
        ← coe_multiplicity_two_eq_of_ne (by omega : a - 1 ≠ 0), max_eq_right h']
    · have h' : (multiplicity (2 : ℤ) (a - 1) : ℕ∞) ≤ (multiplicity (2 : ℤ) (a + 1) : ℕ∞) :=
        ENat.natCast_le_natCast.mpr h
      rw [max_eq_left h, ← coe_multiplicity_two_eq_of_ne (by omega : a + 1 ≠ 0),
        ← coe_multiplicity_two_eq_of_ne (by omega : a - 1 ≠ 0), max_eq_left h']
  have hlt' :
      (m : ℕ∞) < max (emultiplicity (2 : ℤ) (a + 1)) (emultiplicity (2 : ℤ) (a - 1)) + x := by
    rw [← hmax_coe]
    exact ENat.natCast_lt_natCast.mpr hlt
  exact multiplicity_eq_of_emultiplicity_eq_some
    (emultiplicity_two_pow_sub_eq_of_lt ha hx hem hlt')

private lemma periodic_row_pair {a z : ℤ} (ha : Odd a)
    {v : ℕ} (hv : max (emultiplicity (2 : ℤ) (a + 1)) (emultiplicity (2 : ℤ) (a - 1)) = v)
    {n x m : ℕ} (hx : 1 ≤ x) (hlt : m < v + x)
    (hmod : a ^ n - z ≡ (2 : ℤ) ^ m [ZMOD (2 : ℤ) ^ (m + 1)]) (k : ℕ) :
    emultiplicity (2 : ℤ) (a ^ (n + 2 ^ x * k) - z) = m ∧
      multiplicity (2 : ℤ) (a ^ (n + 2 ^ x * k) - z) = m := by
  have hm : emultiplicity (2 : ℤ) (a ^ n - z) = m := emultiplicity_two_eq_of_modEq hmod
  have hlt' :
      (m : ℕ∞) < max (emultiplicity (2 : ℤ) (a + 1)) (emultiplicity (2 : ℤ) (a - 1)) + x := by
    rw [hv, ← ENat.natCast_add]
    exact ENat.natCast_lt_natCast.mpr hlt
  have hem := emultiplicity_two_pow_sub_eq_of_lt ha hx hm hlt' (k := k)
  exact ⟨hem, multiplicity_eq_of_emultiplicity_eq_some hem⟩

/-! ### Section 4.1: Worked family `255 ^ n - 1023 ^ 2` -/

private lemma emultiplicity_256 : emultiplicity (2 : ℤ) ((255 : ℤ) + 1) = (8 : ℕ) :=
  emultiplicity_two_eq_of_modEq (by decide)

private lemma emultiplicity_254 : emultiplicity (2 : ℤ) ((255 : ℤ) - 1) = (1 : ℕ) :=
  emultiplicity_two_eq_of_modEq (by decide)

private lemma emultiplicity_1024 : emultiplicity (2 : ℤ) ((1023 : ℤ) + 1) = (10 : ℕ) :=
  emultiplicity_two_eq_of_modEq (by decide)

private lemma emultiplicity_1022 : emultiplicity (2 : ℤ) ((1023 : ℤ) - 1) = (1 : ℕ) :=
  emultiplicity_two_eq_of_modEq (by decide)

private lemma emultiplicity_nat_2 : emultiplicity (2 : ℤ) (2 : ℕ) = (1 : ℕ) :=
  emultiplicity_two_eq_of_modEq (by decide)

private lemma example1_max_a :
    max (emultiplicity (2 : ℤ) ((255 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((255 : ℤ) - 1)) =
      (8 : ℕ) := by
  rw [emultiplicity_256, emultiplicity_254]
  decide

private lemma example1_pow_ne (n : ℕ) : (255 : ℤ) ^ n ≠ (1023 : ℤ) ^ 2 := by
  cases n with
  | zero => decide
  | succ k =>
    intro heq
    have h0 : (255 : ℤ) ^ (k + 1) ≡ 0 [ZMOD 5] := by
      have hb : (255 : ℤ) ≡ 0 [ZMOD 5] := by decide
      simpa using hb.pow (k + 1)
    have h4 : (1023 : ℤ) ^ 2 ≡ 4 [ZMOD 5] := by decide
    rw [← heq] at h4
    exact absurd (h0.symm.trans h4) (by decide)

private lemma example1_even_pow_sub_modEq (r : ℕ) :
    (255 : ℤ) ^ (2 * r) - (1023 : ℤ) ^ 2 ≡ 512 * (4 - (r : ℤ)) [ZMOD (2 : ℤ) ^ 16] := by
  have h255_sq : ((255 : ℤ) ^ 2) ^ r ≡ 1 + (r : ℤ) * (-512) [ZMOD (2 : ℤ) ^ 16] :=
    pow_modEq_one_add_mul_of_dvd_sq (by decide) ⟨4, by decide⟩ r
  have h1023_sq : (1023 : ℤ) ^ 2 ≡ 1 - 2048 [ZMOD (2 : ℤ) ^ 16] := by decide
  rw [pow_mul]
  exact (h255_sq.sub h1023_sq).trans (by rw [Int.modEq_iff_dvd]; exact ⟨0, by ring⟩)

private lemma example1_even_row {r x m : ℕ} (hx : 1 ≤ x) (hlt : m < 8 + x) (hm16 : m + 1 ≤ 16)
    (hlin : (512 : ℤ) * (4 - (r : ℤ)) ≡ (2 : ℤ) ^ m [ZMOD (2 : ℤ) ^ (m + 1)]) (k : ℕ) :
    emultiplicity (2 : ℤ) ((255 : ℤ) ^ (2 * r + 2 ^ x * k) - (1023 : ℤ) ^ 2) = m ∧
      multiplicity (2 : ℤ) ((255 : ℤ) ^ (2 * r + 2 ^ x * k) - (1023 : ℤ) ^ 2) = m := by
  have hmod := ((example1_even_pow_sub_modEq r).of_dvd (pow_dvd_pow (2 : ℤ) hm16)).trans hlin
  exact periodic_row_pair ⟨127, rfl⟩ example1_max_a hx hlt hmod k

/-- Regime inequality `max(v₂(255 + 1), v₂(255 - 1)) + 1 ≤ max(v₂(1023 + 1), v₂(1023 - 1)) + v₂(2)`
(`8 + 1 ≤ 10 + 1`) for the family `255 ^ n - 1023 ^ 2`. -/
theorem example1_condition :
    max (emultiplicity (2 : ℤ) ((255 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((255 : ℤ) - 1)) + 1 ≤
      max (emultiplicity (2 : ℤ) ((1023 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((1023 : ℤ) - 1)) +
        emultiplicity (2 : ℤ) (2 : ℕ) := by
  rw [emultiplicity_256, emultiplicity_254, emultiplicity_1024, emultiplicity_1022,
    emultiplicity_nat_2]
  decide

/-- For every even natural exponent `n`, the 2-adic valuation of `255 ^ n - 1023 ^ 2` is at least
`9` in both `ℕ∞` and `ℕ`. -/
theorem example1_even {n : ℕ} (hn : Even n) :
    (9 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((255 : ℤ) ^ n - (1023 : ℤ) ^ 2) ∧
      9 ≤ multiplicity (2 : ℤ) ((255 : ℤ) ^ n - (1023 : ℤ) ^ 2) := by
  have hem :
      max (emultiplicity (2 : ℤ) ((255 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((255 : ℤ) - 1)) + 1 ≤
        emultiplicity (2 : ℤ) ((255 : ℤ) ^ n - (1023 : ℤ) ^ 2) :=
    theorem1_of_even (a := 255) (b := n) (c := 1023) (d := 2)
      ⟨127, rfl⟩ hn ⟨511, rfl⟩ ⟨1, rfl⟩ example1_condition
  rw [example1_max_a] at hem
  have h9 : (9 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((255 : ℤ) ^ n - (1023 : ℤ) ^ 2) := hem
  have hne : (255 : ℤ) ^ n - (1023 : ℤ) ^ 2 ≠ 0 := sub_ne_zero.mpr (example1_pow_ne n)
  refine ⟨h9, ?_⟩
  have h9' : ((9 : ℕ) : ℕ∞) ≤ (multiplicity (2 : ℤ) ((255 : ℤ) ^ n - (1023 : ℤ) ^ 2) : ℕ∞) := by
    rwa [coe_multiplicity_two_eq_of_ne hne]
  exact ENat.natCast_le_natCast.mp h9'

/-- For every odd natural exponent `n`, the exact 2-adic valuation of `255 ^ n - 1023 ^ 2` is `1`
in both `ℕ∞` and `ℕ`. -/
theorem example1_odd {n : ℕ} (hn : Odd n) :
    emultiplicity (2 : ℤ) ((255 : ℤ) ^ n - (1023 : ℤ) ^ 2) = 1 ∧
      multiplicity (2 : ℤ) ((255 : ℤ) ^ n - (1023 : ℤ) ^ 2) = 1 := by
  have hem :
      emultiplicity (2 : ℤ) ((255 : ℤ) ^ n - (1023 : ℤ) ^ 2) =
        min (emultiplicity (2 : ℤ) ((255 : ℤ) - 1))
          (max (emultiplicity (2 : ℤ) ((1023 : ℤ) + 1))
              (emultiplicity (2 : ℤ) ((1023 : ℤ) - 1)) +
            emultiplicity (2 : ℤ) (2 : ℕ)) :=
    theorem1_of_odd (a := 255) (b := n) (c := 1023) (d := 2)
      ⟨127, rfl⟩ hn ⟨511, rfl⟩ ⟨1, rfl⟩ example1_condition
  rw [emultiplicity_254, emultiplicity_1024, emultiplicity_1022, emultiplicity_nat_2] at hem
  have hem1 : emultiplicity (2 : ℤ) ((255 : ℤ) ^ n - (1023 : ℤ) ^ 2) = (1 : ℕ) :=
    hem.trans (by decide)
  exact ⟨hem1, multiplicity_eq_of_emultiplicity_eq_some hem1⟩

/-- Along the progression `n = 1 + 2 * k`, `255 ^ n - 1023 ^ 2` has exact 2-adic valuation `1`. -/
theorem example1_table_one_add_two_mul (k : ℕ) :
    emultiplicity (2 : ℤ) ((255 : ℤ) ^ (1 + 2 * k) - (1023 : ℤ) ^ 2) = 1 ∧
      multiplicity (2 : ℤ) ((255 : ℤ) ^ (1 + 2 * k) - (1023 : ℤ) ^ 2) = 1 :=
  example1_odd ⟨k, by omega⟩

/-- Along the progression `n = 2 + 4 * k`, `255 ^ n - 1023 ^ 2` has exact 2-adic valuation `9`. -/
theorem example1_table_two_add_four_mul (k : ℕ) :
    emultiplicity (2 : ℤ) ((255 : ℤ) ^ (2 + 4 * k) - (1023 : ℤ) ^ 2) = 9 ∧
      multiplicity (2 : ℤ) ((255 : ℤ) ^ (2 + 4 * k) - (1023 : ℤ) ^ 2) = 9 :=
  example1_even_row (r := 1) (x := 2) (m := 9) (by decide) (by decide) (by decide) (by decide) k

/-- Along the progression `n = 4 + 8 * k`, `255 ^ n - 1023 ^ 2` has exact 2-adic valuation `10`. -/
theorem example1_table_four_add_eight_mul (k : ℕ) :
    emultiplicity (2 : ℤ) ((255 : ℤ) ^ (4 + 8 * k) - (1023 : ℤ) ^ 2) = 10 ∧
      multiplicity (2 : ℤ) ((255 : ℤ) ^ (4 + 8 * k) - (1023 : ℤ) ^ 2) = 10 :=
  example1_even_row (r := 2) (x := 3) (m := 10) (by decide) (by decide) (by decide) (by decide) k

/-- Along the progression `n = 16 * k`, `255 ^ n - 1023 ^ 2` has exact 2-adic valuation `11`. -/
theorem example1_table_sixteen_mul (k : ℕ) :
    emultiplicity (2 : ℤ) ((255 : ℤ) ^ (16 * k) - (1023 : ℤ) ^ 2) = 11 ∧
      multiplicity (2 : ℤ) ((255 : ℤ) ^ (16 * k) - (1023 : ℤ) ^ 2) = 11 := by
  simpa using
    example1_even_row (r := 0) (x := 4) (m := 11) (by decide) (by decide) (by decide) (by decide) k

/-- Along the progression `n = 24 + 32 * k`, `255 ^ n - 1023 ^ 2` has exact 2-adic valuation
`12`. -/
theorem example1_table_twentyfour_add_thirtytwo_mul (k : ℕ) :
    emultiplicity (2 : ℤ) ((255 : ℤ) ^ (24 + 32 * k) - (1023 : ℤ) ^ 2) = 12 ∧
      multiplicity (2 : ℤ) ((255 : ℤ) ^ (24 + 32 * k) - (1023 : ℤ) ^ 2) = 12 :=
  example1_even_row (r := 12) (x := 5) (m := 12) (by decide) (by decide) (by decide) (by decide) k

/-- Along the progression `n = 40 + 64 * k`, `255 ^ n - 1023 ^ 2` has exact 2-adic valuation
`13`. -/
theorem example1_table_forty_add_sixtyfour_mul (k : ℕ) :
    emultiplicity (2 : ℤ) ((255 : ℤ) ^ (40 + 64 * k) - (1023 : ℤ) ^ 2) = 13 ∧
      multiplicity (2 : ℤ) ((255 : ℤ) ^ (40 + 64 * k) - (1023 : ℤ) ^ 2) = 13 :=
  example1_even_row (r := 20) (x := 6) (m := 13) (by decide) (by decide) (by decide) (by decide) k

/-! ### Section 4.2: Worked family `6145 ^ n - 255 ^ 64` -/

private lemma emultiplicity_6146 : emultiplicity (2 : ℤ) ((6145 : ℤ) + 1) = (1 : ℕ) :=
  emultiplicity_two_eq_of_modEq (by decide)

private lemma emultiplicity_6144 : emultiplicity (2 : ℤ) ((6145 : ℤ) - 1) = (11 : ℕ) :=
  emultiplicity_two_eq_of_modEq (by decide)

private lemma emultiplicity_nat_64 : emultiplicity (2 : ℤ) (64 : ℕ) = (6 : ℕ) :=
  emultiplicity_two_eq_of_modEq (by decide)

private lemma example2_max_a :
    max (emultiplicity (2 : ℤ) ((6145 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((6145 : ℤ) - 1)) =
      (11 : ℕ) := by
  rw [emultiplicity_6146, emultiplicity_6144]
  decide

private lemma example2_pow_ne (n : ℕ) : (6145 : ℤ) ^ n ≠ (255 : ℤ) ^ 64 := by
  intro heq
  have h1 : (6145 : ℤ) ^ n ≡ 1 [ZMOD 3] := by
    have hb : (6145 : ℤ) ≡ 1 [ZMOD 3] := by decide
    simpa using hb.pow n
  have h0 : (255 : ℤ) ^ 64 ≡ 0 [ZMOD 3] := by
    have hb : (255 : ℤ) ≡ 0 [ZMOD 3] := by decide
    simpa using hb.pow 64
  rw [← heq] at h0
  exact absurd (h1.symm.trans h0) (by decide)

private lemma example2_pow_sub_modEq (n : ℕ) :
    (6145 : ℤ) ^ n - (255 : ℤ) ^ 64 ≡ 2048 * (3 * (n : ℤ) + 8) [ZMOD (2 : ℤ) ^ 17] := by
  have h6145 : (6145 : ℤ) ^ n ≡ 1 + (n : ℤ) * 6144 [ZMOD (2 : ℤ) ^ 17] :=
    pow_modEq_one_add_mul_of_dvd_sq (by decide) ⟨288, by decide⟩ n
  have h255_sq32 : ((255 : ℤ) ^ 2) ^ 32 ≡ 1 + (32 : ℤ) * 65024 [ZMOD (2 : ℤ) ^ 17] :=
    pow_modEq_one_add_mul_of_dvd_sq (by decide) ⟨32258, by decide⟩ 32
  have h255_64 : (255 : ℤ) ^ 64 ≡ 1 - 16384 [ZMOD (2 : ℤ) ^ 17] := by
    have hpow : (255 : ℤ) ^ 64 = ((255 : ℤ) ^ 2) ^ 32 := by rw [← pow_mul]
    rw [hpow]
    exact h255_sq32.trans (by decide)
  exact (h6145.sub h255_64).trans (by rw [Int.modEq_iff_dvd]; exact ⟨0, by ring⟩)

private lemma example2_row {n x m : ℕ} (hx : 1 ≤ x) (hlt : m < 11 + x) (hm17 : m + 1 ≤ 17)
    (hlin : (2048 : ℤ) * (3 * (n : ℤ) + 8) ≡ (2 : ℤ) ^ m [ZMOD (2 : ℤ) ^ (m + 1)]) (k : ℕ) :
    emultiplicity (2 : ℤ) ((6145 : ℤ) ^ (n + 2 ^ x * k) - (255 : ℤ) ^ 64) = m ∧
      multiplicity (2 : ℤ) ((6145 : ℤ) ^ (n + 2 ^ x * k) - (255 : ℤ) ^ 64) = m := by
  have hmod := ((example2_pow_sub_modEq n).of_dvd (pow_dvd_pow (2 : ℤ) hm17)).trans hlin
  exact periodic_row_pair ⟨3072, rfl⟩ example2_max_a hx hlt hmod k

/-- Regime inequality `max(v₂(6145 + 1), v₂(6145 - 1)) + 1 ≤ max(v₂(255 + 1), v₂(255 - 1)) + v₂(64)`
(`11 + 1 ≤ 8 + 6`) for the family `6145 ^ n - 255 ^ 64`. -/
theorem example2_condition :
    max (emultiplicity (2 : ℤ) ((6145 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((6145 : ℤ) - 1)) + 1 ≤
      max (emultiplicity (2 : ℤ) ((255 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((255 : ℤ) - 1)) +
        emultiplicity (2 : ℤ) (64 : ℕ) := by
  rw [emultiplicity_6146, emultiplicity_6144, emultiplicity_256, emultiplicity_254,
    emultiplicity_nat_64]
  decide

/-- For every even natural exponent `n`, the 2-adic valuation of `6145 ^ n - 255 ^ 64` is at least
`12` in both `ℕ∞` and `ℕ`. -/
theorem example2_even {n : ℕ} (hn : Even n) :
    (12 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((6145 : ℤ) ^ n - (255 : ℤ) ^ 64) ∧
      12 ≤ multiplicity (2 : ℤ) ((6145 : ℤ) ^ n - (255 : ℤ) ^ 64) := by
  have hem :
      max (emultiplicity (2 : ℤ) ((6145 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((6145 : ℤ) - 1)) + 1 ≤
        emultiplicity (2 : ℤ) ((6145 : ℤ) ^ n - (255 : ℤ) ^ 64) :=
    theorem1_of_even (a := 6145) (b := n) (c := 255) (d := 64)
      ⟨3072, rfl⟩ hn ⟨127, rfl⟩ ⟨32, rfl⟩ example2_condition
  rw [example2_max_a] at hem
  have h12 : (12 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((6145 : ℤ) ^ n - (255 : ℤ) ^ 64) := hem
  have hne : (6145 : ℤ) ^ n - (255 : ℤ) ^ 64 ≠ 0 := sub_ne_zero.mpr (example2_pow_ne n)
  refine ⟨h12, ?_⟩
  have h12' : ((12 : ℕ) : ℕ∞) ≤ (multiplicity (2 : ℤ) ((6145 : ℤ) ^ n - (255 : ℤ) ^ 64) : ℕ∞) := by
    rwa [coe_multiplicity_two_eq_of_ne hne]
  exact ENat.natCast_le_natCast.mp h12'

/-- For every odd natural exponent `n`, the exact 2-adic valuation of `6145 ^ n - 255 ^ 64` is `11`
in both `ℕ∞` and `ℕ`. -/
theorem example2_odd {n : ℕ} (hn : Odd n) :
    emultiplicity (2 : ℤ) ((6145 : ℤ) ^ n - (255 : ℤ) ^ 64) = 11 ∧
      multiplicity (2 : ℤ) ((6145 : ℤ) ^ n - (255 : ℤ) ^ 64) = 11 := by
  have hem :
      emultiplicity (2 : ℤ) ((6145 : ℤ) ^ n - (255 : ℤ) ^ 64) =
        min (emultiplicity (2 : ℤ) ((6145 : ℤ) - 1))
          (max (emultiplicity (2 : ℤ) ((255 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((255 : ℤ) - 1)) +
            emultiplicity (2 : ℤ) (64 : ℕ)) :=
    theorem1_of_odd (a := 6145) (b := n) (c := 255) (d := 64)
      ⟨3072, rfl⟩ hn ⟨127, rfl⟩ ⟨32, rfl⟩ example2_condition
  rw [emultiplicity_6144, emultiplicity_256, emultiplicity_254, emultiplicity_nat_64] at hem
  have hem11 : emultiplicity (2 : ℤ) ((6145 : ℤ) ^ n - (255 : ℤ) ^ 64) = (11 : ℕ) :=
    hem.trans (by decide)
  exact ⟨hem11, multiplicity_eq_of_emultiplicity_eq_some hem11⟩

/-- Along the progression `n = 1 + 2 * k`, `6145 ^ n - 255 ^ 64` has exact 2-adic valuation `11`. -/
theorem example2_table_one_add_two_mul (k : ℕ) :
    emultiplicity (2 : ℤ) ((6145 : ℤ) ^ (1 + 2 * k) - (255 : ℤ) ^ 64) = 11 ∧
      multiplicity (2 : ℤ) ((6145 : ℤ) ^ (1 + 2 * k) - (255 : ℤ) ^ 64) = 11 :=
  example2_odd ⟨k, by omega⟩

/-- Along the progression `n = 2 + 4 * k`, `6145 ^ n - 255 ^ 64` has exact 2-adic valuation `12`. -/
theorem example2_table_two_add_four_mul (k : ℕ) :
    emultiplicity (2 : ℤ) ((6145 : ℤ) ^ (2 + 4 * k) - (255 : ℤ) ^ 64) = 12 ∧
      multiplicity (2 : ℤ) ((6145 : ℤ) ^ (2 + 4 * k) - (255 : ℤ) ^ 64) = 12 :=
  example2_row (n := 2) (x := 2) (m := 12) (by decide) (by decide) (by decide) (by decide) k

/-- Along the progression `n = 4 + 8 * k`, `6145 ^ n - 255 ^ 64` has exact 2-adic valuation `13`. -/
theorem example2_table_four_add_eight_mul (k : ℕ) :
    emultiplicity (2 : ℤ) ((6145 : ℤ) ^ (4 + 8 * k) - (255 : ℤ) ^ 64) = 13 ∧
      multiplicity (2 : ℤ) ((6145 : ℤ) ^ (4 + 8 * k) - (255 : ℤ) ^ 64) = 13 :=
  example2_row (n := 4) (x := 3) (m := 13) (by decide) (by decide) (by decide) (by decide) k

/-- Along the progression `n = 16 * k`, `6145 ^ n - 255 ^ 64` has exact 2-adic valuation `14`. -/
theorem example2_table_sixteen_mul (k : ℕ) :
    emultiplicity (2 : ℤ) ((6145 : ℤ) ^ (16 * k) - (255 : ℤ) ^ 64) = 14 ∧
      multiplicity (2 : ℤ) ((6145 : ℤ) ^ (16 * k) - (255 : ℤ) ^ 64) = 14 := by
  simpa using
    example2_row (n := 0) (x := 4) (m := 14) (by decide) (by decide) (by decide) (by decide) k

/-- Along the progression `n = 24 + 32 * k`, `6145 ^ n - 255 ^ 64` has exact 2-adic valuation
`15`. -/
theorem example2_table_twentyfour_add_thirtytwo_mul (k : ℕ) :
    emultiplicity (2 : ℤ) ((6145 : ℤ) ^ (24 + 32 * k) - (255 : ℤ) ^ 64) = 15 ∧
      multiplicity (2 : ℤ) ((6145 : ℤ) ^ (24 + 32 * k) - (255 : ℤ) ^ 64) = 15 :=
  example2_row (n := 24) (x := 5) (m := 15) (by decide) (by decide) (by decide) (by decide) k

/-- Along the progression `n = 8 + 64 * k`, `6145 ^ n - 255 ^ 64` has exact 2-adic valuation
`16`. -/
theorem example2_table_eight_add_sixtyfour_mul (k : ℕ) :
    emultiplicity (2 : ℤ) ((6145 : ℤ) ^ (8 + 64 * k) - (255 : ℤ) ^ 64) = 16 ∧
      multiplicity (2 : ℤ) ((6145 : ℤ) ^ (8 + 64 * k) - (255 : ℤ) ^ 64) = 16 :=
  example2_row (n := 8) (x := 6) (m := 16) (by decide) (by decide) (by decide) (by decide) k

/-! ### Section 4.3: Worked family `1537 ^ n - 13 ^ 32` -/

private lemma emultiplicity_14 : emultiplicity (2 : ℤ) ((13 : ℤ) + 1) = (1 : ℕ) :=
  emultiplicity_two_eq_of_modEq (by decide)

private lemma emultiplicity_12 : emultiplicity (2 : ℤ) ((13 : ℤ) - 1) = (2 : ℕ) :=
  emultiplicity_two_eq_of_modEq (by decide)

private lemma emultiplicity_nat_32 : emultiplicity (2 : ℤ) (32 : ℕ) = (5 : ℕ) :=
  emultiplicity_two_eq_of_modEq (by decide)

private lemma emultiplicity_1538 : emultiplicity (2 : ℤ) ((1537 : ℤ) + 1) = (1 : ℕ) :=
  emultiplicity_two_eq_of_modEq (by decide)

private lemma emultiplicity_1536 : emultiplicity (2 : ℤ) ((1537 : ℤ) - 1) = (9 : ℕ) :=
  emultiplicity_two_eq_of_modEq (by decide)

private lemma example3_rhs_val :
    max (emultiplicity (2 : ℤ) ((13 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((13 : ℤ) - 1)) +
      emultiplicity (2 : ℤ) (32 : ℕ) = (7 : ℕ) := by
  rw [emultiplicity_14, emultiplicity_12, emultiplicity_nat_32]
  decide

/-- Complementary regime inequality `max(v₂(13 + 1), v₂(13 - 1)) + v₂(32) <
max(v₂(1537 + 1), v₂(1537 - 1)) + 1` (`7 < 10`) together with non-tie condition
`v₂(1537 - 1) ≠ max(v₂(13 + 1), v₂(13 - 1)) + v₂(32)` (`9 ≠ 7`) for `1537 ^ n - 13 ^ 32`. -/
theorem example3_condition :
    max (emultiplicity (2 : ℤ) ((13 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((13 : ℤ) - 1)) +
        emultiplicity (2 : ℤ) (32 : ℕ) <
      max (emultiplicity (2 : ℤ) ((1537 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((1537 : ℤ) - 1)) + 1 ∧
      emultiplicity (2 : ℤ) ((1537 : ℤ) - 1) ≠
        max (emultiplicity (2 : ℤ) ((13 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((13 : ℤ) - 1)) +
          emultiplicity (2 : ℤ) (32 : ℕ) := by
  rw [example3_rhs_val, emultiplicity_1538, emultiplicity_1536]
  decide

/-- For every even natural exponent `n`, the exact 2-adic valuation of `1537 ^ n - 13 ^ 32` is `7`
in both `ℕ∞` and `ℕ`. -/
theorem example3_even {n : ℕ} (hn : Even n) :
    emultiplicity (2 : ℤ) ((1537 : ℤ) ^ n - (13 : ℤ) ^ 32) = 7 ∧
      multiplicity (2 : ℤ) ((1537 : ℤ) ^ n - (13 : ℤ) ^ 32) = 7 := by
  have hem :
      emultiplicity (2 : ℤ) ((1537 : ℤ) ^ n - (13 : ℤ) ^ 32) =
        max (emultiplicity (2 : ℤ) ((13 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((13 : ℤ) - 1)) +
          emultiplicity (2 : ℤ) (32 : ℕ) :=
    theorem2_of_even (a := 1537) (b := n) (c := 13) (d := 32)
      ⟨768, rfl⟩ hn ⟨6, rfl⟩ ⟨16, rfl⟩ example3_condition.1
  have hem7 : emultiplicity (2 : ℤ) ((1537 : ℤ) ^ n - (13 : ℤ) ^ 32) = (7 : ℕ) :=
    hem.trans example3_rhs_val
  exact ⟨hem7, multiplicity_eq_of_emultiplicity_eq_some hem7⟩

/-- For every odd natural exponent `n`, the exact 2-adic valuation of `1537 ^ n - 13 ^ 32` is `7`
in both `ℕ∞` and `ℕ`. -/
theorem example3_odd {n : ℕ} (hn : Odd n) :
    emultiplicity (2 : ℤ) ((1537 : ℤ) ^ n - (13 : ℤ) ^ 32) = 7 ∧
      multiplicity (2 : ℤ) ((1537 : ℤ) ^ n - (13 : ℤ) ^ 32) = 7 := by
  have hem :
      emultiplicity (2 : ℤ) ((1537 : ℤ) ^ n - (13 : ℤ) ^ 32) =
        min (emultiplicity (2 : ℤ) ((1537 : ℤ) - 1))
          (max (emultiplicity (2 : ℤ) ((13 : ℤ) + 1)) (emultiplicity (2 : ℤ) ((13 : ℤ) - 1)) +
            emultiplicity (2 : ℤ) (32 : ℕ)) :=
    emultiplicity_pow_sub_pow_of_odd_of_ne (a := 1537) (b := n) (c := 13) (d := 32)
      ⟨768, rfl⟩ hn ⟨6, rfl⟩ ⟨16, rfl⟩ example3_condition.2
  rw [emultiplicity_1536, example3_rhs_val] at hem
  have hem7 : emultiplicity (2 : ℤ) ((1537 : ℤ) ^ n - (13 : ℤ) ^ 32) = (7 : ℕ) :=
    hem.trans (by decide)
  exact ⟨hem7, multiplicity_eq_of_emultiplicity_eq_some hem7⟩

/-- For every natural exponent `n`, the exact 2-adic valuation of `1537 ^ n - 13 ^ 32` is `7` in
both `ℕ∞` and `ℕ`. -/
theorem example3_all (n : ℕ) :
    emultiplicity (2 : ℤ) ((1537 : ℤ) ^ n - (13 : ℤ) ^ 32) = 7 ∧
      multiplicity (2 : ℤ) ((1537 : ℤ) ^ n - (13 : ℤ) ^ 32) = 7 := by
  rcases Nat.even_or_odd n with hn | hn
  · exact example3_even hn
  · exact example3_odd hn

end Papers.arxiv_2108_13471
