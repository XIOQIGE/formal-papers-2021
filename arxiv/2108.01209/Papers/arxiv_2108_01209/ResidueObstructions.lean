module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Vázquez-Ávila, "On ($1,C_4$)
   one-factorization and two orthogonal ($2,C_4$) one-factorization of complete graphs",
   arXiv:2108.01209, https://arxiv.org/abs/2108.01209. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic

import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum
import PaperLib.NumberTheory.LegendreSymbol.Stepanov
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Quadratic-Residue Obstructions and Horton Starter Parameter Sets over Finite Fields

This module formalizes, in Lean with standard axioms, the finite-field quadratic-reciprocity
obstructions, cyclotomic root existence and non-existence criteria, and character-sum / Stepanov
nonemptiness theorems underlying Horton strong-starter one-factorizations in `arXiv:2108.01209v1`.

## Main declarations

* `Papers.arxiv_2108_01209.not_isSquare_neg_one_of_card_mod_four_eq_three`,
  `Papers.arxiv_2108_01209.not_isSquare_two_of_card_mod_eight_eq_three`,
  `Papers.arxiv_2108_01209.isSquare_neg_two_of_card_mod_eight_eq_three`,
  `Papers.arxiv_2108_01209.isSquare_three_of_card_mod_twelve_eq_eleven`,
  `Papers.arxiv_2108_01209.not_isSquare_three_of_card_mod_twelve_eq_seven`: quadratic
  reciprocity special values for $-1$, $2$, $-2$, and $3$ in a finite field $F$.
* `Papers.arxiv_2108_01209.sq_sub_add_one_ne_zero_of_card_mod_twelve_eq_eleven`: non-vanishing
  of $\beta^2 - \beta + 1$ on non-squares when $|F| \equiv 11 \pmod{12}$.
* `Papers.arxiv_2108_01209.exists_nonSquare_sq_sub_add_one_eq_zero`: existence of a non-square
  $\beta \neq -1$ satisfying $\beta^2 - \beta + 1 = 0$ when $|F| \equiv 3 \pmod{4}$ and
  $|F| \equiv 1 \pmod{3}$.
* `Papers.arxiv_2108_01209.hortonM1Set`, `Papers.arxiv_2108_01209.hortonM2Set`,
  `Papers.arxiv_2108_01209.hortonM3Set`: Horton starter parameter sets in $F$, together with the
  multiplicative inversion law $\beta \mapsto \beta^{-1}$ and equivalence
  `(hortonM2Set F).Nonempty ↔ (hortonM1Set F).Nonempty` when $|F| \equiv 3 \pmod{8}$.
* `Papers.arxiv_2108_01209.hortonM1Set_zmod_eleven_eq_empty`,
  `Papers.arxiv_2108_01209.hortonM2Set_zmod_eleven_eq_empty`,
  `Papers.arxiv_2108_01209.hortonM3Set_zmod_eleven_eq_empty`: emptiness of all three parameter
  sets at $q = 11$.
* `Papers.arxiv_2108_01209.hortonM1Set_nonempty`,
  `Papers.arxiv_2108_01209.hortonM2Set_nonempty`,
  `Papers.arxiv_2108_01209.hortonM3Set_nonempty`,
  `Papers.arxiv_2108_01209.fifty_nine_le_card_iff_card_ne_eleven`: sharp nonemptiness of all
  three Horton parameter sets for every finite field $F$ with $|F| \equiv 11 \pmod{24}$ and
  $|F| \ge 59$ (equivalently $|F| \neq 11$).

## Source correspondence

* Section 2, Lemma 2.3 —
  `sq_sub_add_one_ne_zero_of_card_mod_twelve_eq_eleven`.
* Section 2, remark before Theorem 2.4 (line 165) —
  `exists_nonSquare_sq_sub_add_one_eq_zero`,
  `exists_nonSquare_sq_sub_add_one_eq_zero_of_card_mod_twelve_eq_seven`.
* Section 2, Example 1 and Example 2 — concrete witnesses on `ZMod 19` and `ZMod 59`.
* Section 2, Lemma 2.6 — `hortonM1Set`,
  `hortonM1Set_zmod_eleven_eq_empty`, `hortonM1Set_nonempty`.
* Section 3, Lemma 3.2 and Theorem 3.3 —
  `hortonM2Set`, `hortonM3Set`, `hortonM2Set_eq_of_card_mod_eight_eq_three`,
  `hortonM2Set_zmod_eleven_eq_empty`, `hortonM3Set_zmod_eleven_eq_empty`,
  `hortonM2Set_nonempty`, `hortonM3Set_nonempty`.

## Formalization Notes

* In `arXiv:2108.01209v1`, Lemma 2.6 (line 283) and the proof of Theorem 3.3 (line 363) assert
  nonemptiness of `hortonM1Set F` and `hortonM2Set F` for all prime powers $q \equiv 3 \pmod{8}$
  with $q \equiv -1 \pmod{12}$ ($q \equiv 11 \pmod{24}$). At $q = 11$, both sets (as well as the
  companion set `hortonM3Set (ZMod 11)`) are empty (`hortonM1Set_zmod_eleven_eq_empty`,
  `hortonM2Set_zmod_eleven_eq_empty`, `hortonM3Set_zmod_eleven_eq_empty`); nonemptiness holds
  sharply for every finite field with $|F| \equiv 11 \pmod{24}$ and $|F| \ge 59$ (equivalently
  $|F| \neq 11$).
* In Section 2, line 165, the existence of $\beta \in \mathrm{NQR}(q) \setminus \{-1\}$ satisfying
  $\beta^2 - \beta + 1 = 0$ for $q \equiv 1 \pmod{3}$ ($q \ge 7$) implicitly relies on the
  standing Section 2 congruence $q \equiv 3 \pmod{4}$: when $q \equiv 1 \pmod{12}$ (for example
  $q = 13$), every root of $\beta^2 - \beta + 1 = 0$ is a square
  (`not_exists_nonSquare_sq_sub_add_one_eq_zero_of_card_mod_twelve_eq_one`).
-/

@[expose] public section

namespace Papers.arxiv_2108_01209

open Polynomial

/-! ### Characteristic, square multiplicativity, and quadratic reciprocity special values -/

section SquareMultiplicativity

/-- Every non-square element in a field is nonzero. -/
theorem ne_zero_of_not_isSquare {K : Type*} [Field K] {a : K} (ha : ¬ IsSquare a) : a ≠ 0 :=
  fun h0 ↦ ha (h0 ▸ IsSquare.zero)

/-- In a finite field, the product of two non-squares is a square. -/
theorem isSquare_mul_of_not_isSquare {K : Type*} [Field K] [Finite K] {a b : K}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) := by
  classical
  let _ := Fintype.ofFinite K
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero (ne_zero_of_not_isSquare ha)
      (ne_zero_of_not_isSquare hb)),
    map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr ha,
    quadraticChar_neg_one_iff_not_isSquare.mpr hb]
  norm_num

/-- In a finite field, the product of a nonzero square and a non-square is a non-square. -/
theorem not_isSquare_mul_of_isSquare_of_not_isSquare {K : Type*} [Field K] [Finite K] {a b : K}
    (ha0 : a ≠ 0) (ha : IsSquare a) (hb : ¬ IsSquare b) : ¬ IsSquare (a * b) := by
  classical
  let _ := Fintype.ofFinite K
  rw [← quadraticChar_neg_one_iff_not_isSquare, map_mul,
    (quadraticChar_one_iff_isSquare ha0).mpr ha,
    quadraticChar_neg_one_iff_not_isSquare.mpr hb, one_mul]

/-- In a finite field, the product of a non-square and a nonzero square is a non-square. -/
theorem not_isSquare_mul_of_not_isSquare_of_isSquare {K : Type*} [Field K] [Finite K] {a b : K}
    (ha : ¬ IsSquare a) (hb0 : b ≠ 0) (hb : IsSquare b) : ¬ IsSquare (a * b) :=
  mul_comm a b ▸ not_isSquare_mul_of_isSquare_of_not_isSquare hb0 hb ha

end SquareMultiplicativity

section SpecialValues

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {F : Type*} [Field F] [Fintype F]

/-- If `|F|` is odd, then `ringChar F ≠ 2`. -/
theorem ringChar_ne_two_of_card_mod_two_eq_one (hq : Fintype.card F % 2 = 1) :
    ringChar F ≠ 2 := fun h2 ↦ by
  have heven := FiniteField.even_card_of_char_two h2; omega

private lemma two_ne_zero_of_card_mod_two_eq_one (hq : Fintype.card F % 2 = 1) : (2 : F) ≠ 0 :=
  Ring.two_ne_zero (ringChar_ne_two_of_card_mod_two_eq_one hq)

/-- If `|F|` is not divisible by `3`, then `ringChar F ≠ 3`. -/
theorem ringChar_ne_three_of_card_mod_three_ne_zero (hq : Fintype.card F % 3 ≠ 0) :
    ringChar F ≠ 3 := fun h3 ↦ by
  obtain ⟨n, _, hcard⟩ := FiniteField.card F (ringChar F)
  have hdvd : 3 ∣ Fintype.card F := by
    rw [hcard, h3]
    exact dvd_pow_self 3 n.ne_zero
  omega

/-- If `|F|` is not divisible by `3`, then `(3 : F) ≠ 0`. -/
theorem three_ne_zero_of_card_mod_three_ne_zero (hq : Fintype.card F % 3 ≠ 0) : (3 : F) ≠ 0 := by
  have hchar3 := ringChar_ne_three_of_card_mod_three_ne_zero hq
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  intro h0
  have hdvd : ringChar F ∣ 3 := (CharP.cast_eq_zero_iff F (ringChar F) 3).mp (by simpa using h0)
  have hle : ringChar F ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  have hdvd3 : ∀ q ≤ 3, q.Prime → q ∣ 3 → q = 3 := by decide
  exact hchar3 (hdvd3 (ringChar F) hle hp hdvd)

/-- Over a finite field `F` with `|F| ≡ 3 (mod 4)`, `-1` is not a square in `F`. -/
theorem not_isSquare_neg_one_of_card_mod_four_eq_three (hq : Fintype.card F % 4 = 3) :
    ¬ IsSquare (-1 : F) := by
  rw [FiniteField.isSquare_neg_one_iff, not_not]; exact hq

/-- Over a finite field `F` with `|F| ≡ 3 (mod 4)`, `β ^ 2 + 1 ≠ 0` for every `β : F`. -/
theorem sq_add_one_ne_zero_of_card_mod_four_eq_three (hq : Fintype.card F % 4 = 3) (β : F) :
    β ^ 2 + 1 ≠ 0 :=
  fun h0 ↦ not_isSquare_neg_one_of_card_mod_four_eq_three hq ⟨β, by linear_combination -h0⟩

/-- Over a finite field `F` with `|F| ≡ 3 (mod 8)`, `2` is not a square in `F`. -/
theorem not_isSquare_two_of_card_mod_eight_eq_three (hq : Fintype.card F % 8 = 3) :
    ¬ IsSquare (2 : F) := by
  rw [FiniteField.isSquare_two_iff]; exact fun h ↦ h.1 hq

/-- Over a finite field `F` with `|F| ≡ 3 (mod 8)`, `-2` is a square in `F`. -/
theorem isSquare_neg_two_of_card_mod_eight_eq_three (hq : Fintype.card F % 8 = 3) :
    IsSquare (-2 : F) := by
  rw [FiniteField.isSquare_neg_two_iff]; omega

/-- Over a finite field `F` with `|F| ≡ 3 (mod 8)`, `2⁻¹ - 1` is a square in `F`. -/
theorem isSquare_inv_two_sub_one_of_card_mod_eight_eq_three (hq : Fintype.card F % 8 = 3) :
    IsSquare ((2 : F)⁻¹ - 1) := by
  have h1 : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_of_card_mod_two_eq_one (by omega))
  have hid : (2 : F)⁻¹ - 1 = (-2 : F) * (2⁻¹ * 2⁻¹) := by linear_combination (2⁻¹ + 1) * h1
  exact hid ▸ (isSquare_neg_two_of_card_mod_eight_eq_three hq).mul ⟨2⁻¹, rfl⟩

/-- Over a finite field `F` with `|F| ≡ 11 (mod 12)`, `3` is a square in `F`. -/
theorem isSquare_three_of_card_mod_twelve_eq_eleven (hq : Fintype.card F % 12 = 11) :
    IsSquare (3 : F) := by
  have hchar2 : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_two_eq_one (by omega)
  have hq4 : Fintype.card F % 4 = 3 := by omega
  have hq3 : Fintype.card F % 3 = 2 := by omega
  have hcast : (3 : F) = ((3 : ℕ) : F) := by norm_num
  rw [hcast, FiniteField.isSquare_odd_prime_iff hchar2 (by decide),
    ZMod.χ₄_nat_three_mod_four hq4, ← ZMod.natCast_mod (Fintype.card F) 3, hq3]
  decide

/-- Over a finite field `F` with `|F| ≡ 11 (mod 12)`, `-3` is not a square in `F`. -/
theorem not_isSquare_neg_three_of_card_mod_twelve_eq_eleven (hq : Fintype.card F % 12 = 11) :
    ¬ IsSquare (-3 : F) := by
  have hneg3 : (-3 : F) = 3 * (-1) := by ring
  rw [hneg3]
  exact not_isSquare_mul_of_isSquare_of_not_isSquare
    (three_ne_zero_of_card_mod_three_ne_zero (by omega))
    (isSquare_three_of_card_mod_twelve_eq_eleven hq)
    (not_isSquare_neg_one_of_card_mod_four_eq_three (by omega))

/-- Over a finite field `F` with `|F| ≡ 7 (mod 12)`, `3` is not a square in `F`. -/
theorem not_isSquare_three_of_card_mod_twelve_eq_seven (hq : Fintype.card F % 12 = 7) :
    ¬ IsSquare (3 : F) := by
  have hchar2 : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_two_eq_one (by omega)
  have hq4 : Fintype.card F % 4 = 3 := by omega
  have hq3 : Fintype.card F % 3 = 1 := by omega
  have hcast : (3 : F) = ((3 : ℕ) : F) := by norm_num
  rw [hcast, FiniteField.isSquare_odd_prime_iff hchar2 (by decide),
    ZMod.χ₄_nat_three_mod_four hq4, ← ZMod.natCast_mod (Fintype.card F) 3, hq3]
  decide

/-- Over a finite field `F` with `|F| ≡ 7 (mod 12)`, `-3` is a square in `F`. -/
theorem isSquare_neg_three_of_card_mod_twelve_eq_seven (hq : Fintype.card F % 12 = 7) :
    IsSquare (-3 : F) := by
  have hneg3 : (-3 : F) = (-1 : F) * 3 := by ring
  rw [hneg3]
  exact isSquare_mul_of_not_isSquare
    (not_isSquare_neg_one_of_card_mod_four_eq_three (by omega))
    (not_isSquare_three_of_card_mod_twelve_eq_seven hq)

/-- Over a finite field `F` with `|F| ≡ 1 (mod 12)`, `3` is a square in `F`. -/
theorem isSquare_three_of_card_mod_twelve_eq_one (hq : Fintype.card F % 12 = 1) :
    IsSquare (3 : F) := by
  have hchar2 : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_two_eq_one (by omega)
  have hq4 : Fintype.card F % 4 = 1 := by omega
  have hq3 : Fintype.card F % 3 = 1 := by omega
  have hcast : (3 : F) = ((3 : ℕ) : F) := by norm_num
  rw [hcast, FiniteField.isSquare_odd_prime_iff hchar2 (by decide),
    ZMod.χ₄_nat_one_mod_four hq4, ← ZMod.natCast_mod (Fintype.card F) 3, hq3]
  decide

end SpecialValues

/-! ### Cyclotomic quadratic `β ^ 2 - β + 1` and residue obstructions -/

section CyclotomicQuadratic

variable {F : Type*} [Field F] [Fintype F]

/-- In any commutative ring, `β ^ 2 - β + 1 = 0` implies `(β + 1) ^ 2 = 3 * β`. -/
theorem add_one_sq_eq_three_mul_of_sq_sub_add_one_eq_zero {R : Type*} [CommRing R] {β : R}
    (hβ : β ^ 2 - β + 1 = 0) : (β + 1) ^ 2 = 3 * β := by
  linear_combination hβ

/-- Over a finite field `F` with `|F| ≡ 11 (mod 12)`, `β ^ 2 - β + 1 ≠ 0` for every non-square
`β : F`. -/
theorem sq_sub_add_one_ne_zero_of_card_mod_twelve_eq_eleven (hq : Fintype.card F % 12 = 11)
    {β : F} (hβ : ¬ IsSquare β) : β ^ 2 - β + 1 ≠ 0 := fun h0 ↦
  not_isSquare_mul_of_isSquare_of_not_isSquare
    (three_ne_zero_of_card_mod_three_ne_zero (by omega))
    (isSquare_three_of_card_mod_twelve_eq_eleven hq) hβ ⟨β + 1, by linear_combination -h0⟩

/-- Over a finite field `F` with `|F| ≡ 3 (mod 4)` and `|F| ≡ 1 (mod 3)`, every root `β : F` of
`β ^ 2 - β + 1 = 0` is a non-square different from `-1`. -/
theorem not_isSquare_and_ne_neg_one_of_sq_sub_add_one_eq_zero
    (hq4 : Fintype.card F % 4 = 3) (hq3 : Fintype.card F % 3 = 1) {β : F}
    (hβ : β ^ 2 - β + 1 = 0) : ¬ IsSquare β ∧ β ≠ -1 := by
  have h3_ne : (3 : F) ≠ 0 := three_ne_zero_of_card_mod_three_ne_zero (by omega)
  have hβ0 : β ≠ 0 := by rintro rfl; norm_num at hβ
  have hsq_id : (β + 1) * (β + 1) = 3 * β := by linear_combination hβ
  have hne_neg1 : β ≠ -1 := fun hneg ↦ by
    have hadd0 : β + 1 = 0 := by linear_combination hneg
    rw [hadd0, mul_zero] at hsq_id
    exact mul_ne_zero h3_ne hβ0 hsq_id.symm
  refine ⟨?_, hne_neg1⟩
  rintro ⟨u, rfl⟩
  have hu0 : u ≠ 0 := fun hu ↦ hβ0 (by simp [hu])
  have h3_sq : IsSquare (3 : F) := ⟨(u * u + 1) * u⁻¹, by
    have hu2 : (u * u) * (u⁻¹ * u⁻¹) = 1 := by
      calc (u * u) * (u⁻¹ * u⁻¹) = (u * u⁻¹) * (u * u⁻¹) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hu0, one_mul]
    calc (3 : F) = (3 * (u * u)) * (u⁻¹ * u⁻¹) := by linear_combination -3 * hu2
      _ = ((u * u + 1) * (u * u + 1)) * (u⁻¹ * u⁻¹) := by rw [← hsq_id]
      _ = ((u * u + 1) * u⁻¹) * ((u * u + 1) * u⁻¹) := by ring⟩
  exact not_isSquare_three_of_card_mod_twelve_eq_seven (by omega) h3_sq

/-- Over a finite field `F` with `|F| ≡ 3 (mod 4)` and `|F| ≡ 1 (mod 3)`, there exists `β : F`
such that `¬ IsSquare β`, `β ≠ -1`, and `β ^ 2 - β + 1 = 0`. -/
theorem exists_nonSquare_sq_sub_add_one_eq_zero
    (hq4 : Fintype.card F % 4 = 3) (hq3 : Fintype.card F % 3 = 1) :
    ∃ β : F, ¬ IsSquare β ∧ β ≠ -1 ∧ β ^ 2 - β + 1 = 0 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_two_eq_one (by omega)
  have h4 : (4 : F) ≠ 0 := by
    have h4eq : (4 : F) = 2 * 2 := by norm_num
    exact h4eq ▸ mul_ne_zero h2 h2
  obtain ⟨s, hs⟩ := isSquare_neg_three_of_card_mod_twelve_eq_seven (F := F) (by omega)
  let β : F := (1 + s) * 2⁻¹
  have h2β : 2 * β = 1 + s := by
    calc 2 * ((1 + s) * 2⁻¹) = (1 + s) * (2 * 2⁻¹) := by ring
      _ = 1 + s := by rw [mul_inv_cancel₀ h2, mul_one]
  have hβ_root : β ^ 2 - β + 1 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left h4
    calc 4 * (β ^ 2 - β + 1) = (2 * β) ^ 2 - 2 * (2 * β) + 4 := by ring
      _ = (1 + s) ^ 2 - 2 * (1 + s) + 4 := by rw [h2β]
      _ = s * s + 3 := by ring
      _ = -3 + 3 := by rw [← hs]
      _ = 0 := by ring
  obtain ⟨hnsq, hne_neg1⟩ :=
    not_isSquare_and_ne_neg_one_of_sq_sub_add_one_eq_zero hq4 hq3 hβ_root
  exact ⟨β, hnsq, hne_neg1, hβ_root⟩

/-- Over a finite field `F` with `|F| ≡ 7 (mod 12)`, there exists `β : F` such that
`¬ IsSquare β`, `β ≠ -1`, and `β ^ 2 - β + 1 = 0`. -/
theorem exists_nonSquare_sq_sub_add_one_eq_zero_of_card_mod_twelve_eq_seven
    (hq : Fintype.card F % 12 = 7) :
    ∃ β : F, ¬ IsSquare β ∧ β ≠ -1 ∧ β ^ 2 - β + 1 = 0 :=
  exists_nonSquare_sq_sub_add_one_eq_zero (by omega) (by omega)

/-- Over a finite field `F` with `|F| ≡ 1 (mod 12)`, no non-square `β : F` satisfies
`β ^ 2 - β + 1 = 0`. -/
theorem not_exists_nonSquare_sq_sub_add_one_eq_zero_of_card_mod_twelve_eq_one
    (hq : Fintype.card F % 12 = 1) :
    ¬ ∃ β : F, ¬ IsSquare β ∧ β ^ 2 - β + 1 = 0 := by
  rintro ⟨β, hβ_nsq, hβ_root⟩
  exact not_isSquare_mul_of_isSquare_of_not_isSquare
    (three_ne_zero_of_card_mod_three_ne_zero (by omega))
    (isSquare_three_of_card_mod_twelve_eq_one hq) hβ_nsq
    ⟨β + 1, by linear_combination -hβ_root⟩

end CyclotomicQuadratic

/-! ### Horton starter parameter sets, inversion symmetry, and `ZMod 11` counterexamples -/

section HortonParameterSets

/-- Parameter set for the single Horton one-factorization construction over a field `F`, consisting
of non-squares `β ≠ -1` such that `β - 1` is a non-square and `β ^ 2 + 1` is a square. -/
def hortonM1Set (F : Type*) [Field F] : Set F :=
  {β : F | ¬ IsSquare β ∧ β ≠ -1 ∧ ¬ IsSquare (β - 1) ∧ IsSquare (β ^ 2 + 1)}

/-- Defining set-comprehension expansion of `hortonM1Set`. -/
theorem hortonM1Set_def (F : Type*) [Field F] :
    hortonM1Set F =
      {β : F | ¬ IsSquare β ∧ β ≠ -1 ∧ ¬ IsSquare (β - 1) ∧ IsSquare (β ^ 2 + 1)} :=
  rfl

/-- Membership characterization for `hortonM1Set`. -/
@[simp, grind =]
theorem mem_hortonM1Set {F : Type*} [Field F] {β : F} :
    β ∈ hortonM1Set F ↔
      ¬ IsSquare β ∧ β ≠ -1 ∧ ¬ IsSquare (β - 1) ∧ IsSquare (β ^ 2 + 1) :=
  Iff.rfl

/-- Parameter set for the orthogonal Horton one-factorization pair over a field `F`, consisting of
non-squares `β ∉ {-1, 2, 2⁻¹}` such that both `β - 1` and `β + 1` are non-squares and `β ^ 2 + 1`
is a square. -/
def hortonM2Set (F : Type*) [Field F] : Set F :=
  {β : F | ¬ IsSquare β ∧ β ≠ -1 ∧ β ≠ 2 ∧ β ≠ 2⁻¹ ∧
    ¬ IsSquare (β - 1) ∧ ¬ IsSquare (β + 1) ∧ IsSquare (β ^ 2 + 1)}

/-- Defining set-comprehension expansion of `hortonM2Set`. -/
theorem hortonM2Set_def (F : Type*) [Field F] :
    hortonM2Set F =
      {β : F | ¬ IsSquare β ∧ β ≠ -1 ∧ β ≠ 2 ∧ β ≠ 2⁻¹ ∧
        ¬ IsSquare (β - 1) ∧ ¬ IsSquare (β + 1) ∧ IsSquare (β ^ 2 + 1)} :=
  rfl

/-- Membership characterization for `hortonM2Set`. -/
@[simp, grind =]
theorem mem_hortonM2Set {F : Type*} [Field F] {β : F} :
    β ∈ hortonM2Set F ↔
      ¬ IsSquare β ∧ β ≠ -1 ∧ β ≠ 2 ∧ β ≠ 2⁻¹ ∧
        ¬ IsSquare (β - 1) ∧ ¬ IsSquare (β + 1) ∧ IsSquare (β ^ 2 + 1) :=
  Iff.rfl

/-- Companion parameter set for the orthogonal Horton one-factorization pair over a field `F`,
consisting of non-squares `β ∉ {-1, 2, 2⁻¹, 0, 1}` such that `β - 1` is a square, `β + 1` is a
non-square, and `β ^ 2 + 1` is a square. -/
def hortonM3Set (F : Type*) [Field F] : Set F :=
  {β : F | ¬ IsSquare β ∧ β ≠ -1 ∧ β ≠ 2 ∧ β ≠ 2⁻¹ ∧ β ≠ 0 ∧ β ≠ 1 ∧
    IsSquare (β - 1) ∧ ¬ IsSquare (β + 1) ∧ IsSquare (β ^ 2 + 1)}

/-- Defining set-comprehension expansion of `hortonM3Set`. -/
theorem hortonM3Set_def (F : Type*) [Field F] :
    hortonM3Set F =
      {β : F | ¬ IsSquare β ∧ β ≠ -1 ∧ β ≠ 2 ∧ β ≠ 2⁻¹ ∧ β ≠ 0 ∧ β ≠ 1 ∧
        IsSquare (β - 1) ∧ ¬ IsSquare (β + 1) ∧ IsSquare (β ^ 2 + 1)} :=
  rfl

/-- Membership characterization for `hortonM3Set`. -/
@[simp, grind =]
theorem mem_hortonM3Set {F : Type*} [Field F] {β : F} :
    β ∈ hortonM3Set F ↔
      ¬ IsSquare β ∧ β ≠ -1 ∧ β ≠ 2 ∧ β ≠ 2⁻¹ ∧ β ≠ 0 ∧ β ≠ 1 ∧
        IsSquare (β - 1) ∧ ¬ IsSquare (β + 1) ∧ IsSquare (β ^ 2 + 1) :=
  Iff.rfl

/-- Every element of `hortonM2Set F` belongs to `hortonM1Set F`. -/
theorem hortonM2Set_subset_hortonM1Set (F : Type*) [Field F] :
    hortonM2Set F ⊆ hortonM1Set F :=
  fun _ hβ ↦ ⟨hβ.1, hβ.2.1, hβ.2.2.2.2.1, hβ.2.2.2.2.2.2⟩

/-- Every element of `hortonM1Set F` is nonzero. -/
theorem ne_zero_of_mem_hortonM1Set {F : Type*} [Field F] {β : F} (hβ : β ∈ hortonM1Set F) :
    β ≠ 0 :=
  ne_zero_of_not_isSquare hβ.1

/-- Every element of `hortonM1Set F` is different from `1`. -/
theorem ne_one_of_mem_hortonM1Set {F : Type*} [Field F] {β : F} (hβ : β ∈ hortonM1Set F) :
    β ≠ 1 := by rintro rfl; exact hβ.2.2.1 (by simp)

/-- Every element of `hortonM1Set F` is different from `2`, since `2 - 1 = 1` is a square. -/
theorem ne_two_of_mem_hortonM1Set {F : Type*} [Field F] {β : F} (hβ : β ∈ hortonM1Set F) :
    β ≠ 2 := by rintro rfl; exact hβ.2.2.1 ⟨1, by ring⟩

section FiniteFieldProps

variable {F : Type*} [Field F] [Fintype F]

/-- Over a finite field `F` with `|F| ≡ 3 (mod 8)`, no non-square equals `-2`. -/
theorem ne_neg_two_of_not_isSquare_of_card_mod_eight_eq_three (hq : Fintype.card F % 8 = 3)
    {β : F} (hβ : ¬ IsSquare β) : β ≠ -2 := by
  rintro rfl; exact hβ (isSquare_neg_two_of_card_mod_eight_eq_three hq)

/-- Over a finite field `F` with `|F| ≡ 3 (mod 8)`, every `β ∈ hortonM1Set F` satisfies
`β ≠ 2⁻¹`. -/
theorem ne_inv_two_of_mem_hortonM1Set (hq : Fintype.card F % 8 = 3) {β : F}
    (hβ : β ∈ hortonM1Set F) : β ≠ 2⁻¹ := by
  rintro rfl; exact hβ.2.2.1 (isSquare_inv_two_sub_one_of_card_mod_eight_eq_three hq)

/-- Over a finite field `F` with `|F| ≡ 3 (mod 8)`, every `β ∈ hortonM1Set F` satisfies
`β ≠ -2`. -/
theorem ne_neg_two_of_mem_hortonM1Set (hq : Fintype.card F % 8 = 3) {β : F}
    (hβ : β ∈ hortonM1Set F) : β ≠ -2 :=
  ne_neg_two_of_not_isSquare_of_card_mod_eight_eq_three hq hβ.1

/-- Over a finite field `F` with `|F| ≡ 3 (mod 8)`, every `β ∈ hortonM2Set F` satisfies
`β ≠ -2`. -/
theorem ne_neg_two_of_mem_hortonM2Set (hq : Fintype.card F % 8 = 3) {β : F}
    (hβ : β ∈ hortonM2Set F) : β ≠ -2 :=
  ne_neg_two_of_not_isSquare_of_card_mod_eight_eq_three hq hβ.1

/-- Over a finite field `F` with `|F| ≡ 3 (mod 8)`, every `β ∈ hortonM3Set F` satisfies
`β ≠ -2`. -/
theorem ne_neg_two_of_mem_hortonM3Set (hq : Fintype.card F % 8 = 3) {β : F}
    (hβ : β ∈ hortonM3Set F) : β ≠ -2 :=
  ne_neg_two_of_not_isSquare_of_card_mod_eight_eq_three hq hβ.1

/-- Over a finite field `F` with `|F| ≡ 3 (mod 8)`, excluding `{2, 2⁻¹}` and excluding `{-2, 2}`
define the exact same set `hortonM2Set F`. -/
theorem hortonM2Set_eq_of_card_mod_eight_eq_three (hq : Fintype.card F % 8 = 3) :
    hortonM2Set F =
      {β : F | ¬ IsSquare β ∧ β ≠ -2 ∧ β ≠ -1 ∧ β ≠ 2 ∧
        ¬ IsSquare (β - 1) ∧ ¬ IsSquare (β + 1) ∧ IsSquare (β ^ 2 + 1)} := by
  ext β
  simp only [mem_hortonM2Set, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨h.1, ne_neg_two_of_not_isSquare_of_card_mod_eight_eq_three hq h.1,
      h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩, fun h ↦ ?_⟩
  have hM1 : β ∈ hortonM1Set F := ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, ne_inv_two_of_mem_hortonM1Set hq hM1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Over a finite field `F` with `|F| ≡ 3 (mod 4)`, `hortonM1Set F` is closed under multiplicative
inversion `β ↦ β⁻¹`. -/
theorem inv_mem_hortonM1Set (hq : Fintype.card F % 4 = 3) {β : F}
    (hβ : β ∈ hortonM1Set F) : β⁻¹ ∈ hortonM1Set F := by
  have hβ0 : β ≠ 0 := ne_zero_of_mem_hortonM1Set hβ
  have hinv_nsq : ¬ IsSquare β⁻¹ := by rw [isSquare_inv]; exact hβ.1
  have hinv_ne_neg1 : β⁻¹ ≠ -1 := fun h ↦ hβ.2.1 (by rw [← inv_inv β, h]; norm_num)
  have hsub_id : β⁻¹ - 1 = ((-1 : F) * (β - 1)) * β⁻¹ := by
    calc β⁻¹ - 1 = β⁻¹ - β * β⁻¹ := by rw [mul_inv_cancel₀ hβ0]
      _ = ((-1 : F) * (β - 1)) * β⁻¹ := by ring
  have hmul_sq : IsSquare ((-1 : F) * (β - 1)) :=
    isSquare_mul_of_not_isSquare (not_isSquare_neg_one_of_card_mod_four_eq_three hq) hβ.2.2.1
  have hmul_ne : (-1 : F) * (β - 1) ≠ 0 :=
    mul_ne_zero (by norm_num) (ne_zero_of_not_isSquare hβ.2.2.1)
  have hsq1_id : (β⁻¹) ^ 2 + 1 = (β ^ 2 + 1) * (β⁻¹ * β⁻¹) := by
    calc (β⁻¹) ^ 2 + 1 = (β⁻¹) ^ 2 + (β * β⁻¹) ^ 2 := by rw [mul_inv_cancel₀ hβ0, one_pow]
      _ = (β ^ 2 + 1) * (β⁻¹ * β⁻¹) := by ring
  exact ⟨hinv_nsq, hinv_ne_neg1,
    hsub_id ▸ not_isSquare_mul_of_isSquare_of_not_isSquare hmul_ne hmul_sq hinv_nsq,
    hsq1_id ▸ hβ.2.2.2.mul ⟨β⁻¹, rfl⟩⟩

/-- Over a finite field `F` with `|F| ≡ 3 (mod 8)`, for every `β ∈ hortonM1Set F`, either
`β ∈ hortonM2Set F` or `β⁻¹ ∈ hortonM2Set F`. -/
theorem mem_hortonM2Set_or_inv_mem_hortonM2Set (hq : Fintype.card F % 8 = 3) {β : F}
    (hβ : β ∈ hortonM1Set F) : β ∈ hortonM2Set F ∨ β⁻¹ ∈ hortonM2Set F := by
  by_cases hadd : IsSquare (β + 1)
  · right
    have hinvM1 : β⁻¹ ∈ hortonM1Set F := inv_mem_hortonM1Set (by omega) hβ
    have hβ0 : β ≠ 0 := ne_zero_of_mem_hortonM1Set hβ
    have hadd_ne : β + 1 ≠ 0 := fun h0 ↦ hβ.2.1 (by linear_combination h0)
    have hadd_inv : β⁻¹ + 1 = (β + 1) * β⁻¹ := by
      calc β⁻¹ + 1 = β⁻¹ + β * β⁻¹ := by rw [mul_inv_cancel₀ hβ0]
        _ = (β + 1) * β⁻¹ := by ring
    exact ⟨hinvM1.1, hinvM1.2.1, ne_two_of_mem_hortonM1Set hinvM1,
      ne_inv_two_of_mem_hortonM1Set hq hinvM1, hinvM1.2.2.1,
      hadd_inv ▸ not_isSquare_mul_of_isSquare_of_not_isSquare hadd_ne hadd hinvM1.1,
      hinvM1.2.2.2⟩
  · exact Or.inl ⟨hβ.1, hβ.2.1, ne_two_of_mem_hortonM1Set hβ,
      ne_inv_two_of_mem_hortonM1Set hq hβ, hβ.2.2.1, hadd, hβ.2.2.2⟩

/-- Over a finite field `F` with `|F| ≡ 3 (mod 8)`, `hortonM2Set F` is nonempty if and only if
`hortonM1Set F` is nonempty. -/
theorem hortonM2Set_nonempty_iff_hortonM1Set_nonempty (hq : Fintype.card F % 8 = 3) :
    (hortonM2Set F).Nonempty ↔ (hortonM1Set F).Nonempty :=
  ⟨Set.Nonempty.mono (hortonM2Set_subset_hortonM1Set F), fun ⟨_, hβ⟩ ↦
    (mem_hortonM2Set_or_inv_mem_hortonM2Set hq hβ).elim (⟨_, ·⟩) (⟨_, ·⟩)⟩

/-- Over a finite field `F` with `|F| ≡ 3 (mod 4)`, any non-square `β ∉ {-1, 1, 2, 2⁻¹}` with
`IsSquare (β - 1)` and `IsSquare (β ^ 2 + 1)` satisfies `β ∈ hortonM3Set F` or
`β⁻¹ ∈ hortonM3Set F`. -/
theorem mem_hortonM3Set_or_inv_mem_hortonM3Set (hq : Fintype.card F % 4 = 3) {β : F}
    (hnsq : ¬ IsSquare β) (hneg1 : β ≠ -1) (hne1 : β ≠ 1) (hne2 : β ≠ 2) (hne_inv2 : β ≠ 2⁻¹)
    (hsub1 : IsSquare (β - 1)) (hsq1 : IsSquare (β ^ 2 + 1)) :
    β ∈ hortonM3Set F ∨ β⁻¹ ∈ hortonM3Set F := by
  have hβ0 : β ≠ 0 := ne_zero_of_not_isSquare hnsq
  by_cases hadd : IsSquare (β + 1)
  · right
    have hinv_nsq : ¬ IsSquare β⁻¹ := by rwa [isSquare_inv]
    have hinv_neg1 : β⁻¹ ≠ -1 := fun h ↦ hneg1 (by rw [← inv_inv β, h]; norm_num)
    have hinv_ne2 : β⁻¹ ≠ 2 := fun h ↦ hne_inv2 (by rw [← inv_inv β, h])
    have hinv_ne_inv2 : β⁻¹ ≠ 2⁻¹ := fun h ↦ hne2 (by rw [← inv_inv β, h, inv_inv])
    have hinv_ne1 : β⁻¹ ≠ 1 := fun h ↦ hne1 (by rw [← inv_inv β, h, inv_one])
    have hsub_id : β⁻¹ - 1 = (β - 1) * ((-1 : F) * β⁻¹) := by
      calc β⁻¹ - 1 = β⁻¹ - β * β⁻¹ := by rw [mul_inv_cancel₀ hβ0]
        _ = (β - 1) * ((-1 : F) * β⁻¹) := by ring
    have hadd_ne : β + 1 ≠ 0 := fun h0 ↦ hneg1 (by linear_combination h0)
    have hadd_id : β⁻¹ + 1 = (β + 1) * β⁻¹ := by
      calc β⁻¹ + 1 = β⁻¹ + β * β⁻¹ := by rw [mul_inv_cancel₀ hβ0]
        _ = (β + 1) * β⁻¹ := by ring
    have hsq1_id : (β⁻¹) ^ 2 + 1 = (β ^ 2 + 1) * (β⁻¹ * β⁻¹) := by
      calc (β⁻¹) ^ 2 + 1 = (β⁻¹) ^ 2 + (β * β⁻¹) ^ 2 := by rw [mul_inv_cancel₀ hβ0, one_pow]
        _ = (β ^ 2 + 1) * (β⁻¹ * β⁻¹) := by ring
    exact ⟨hinv_nsq, hinv_neg1, hinv_ne2, hinv_ne_inv2, inv_ne_zero hβ0, hinv_ne1,
      hsub_id ▸ hsub1.mul (isSquare_mul_of_not_isSquare
        (not_isSquare_neg_one_of_card_mod_four_eq_three hq) hinv_nsq),
      hadd_id ▸ not_isSquare_mul_of_isSquare_of_not_isSquare hadd_ne hadd hinv_nsq,
      hsq1_id ▸ hsq1.mul ⟨β⁻¹, rfl⟩⟩
  · exact Or.inl ⟨hnsq, hneg1, hne2, hne_inv2, hβ0, hne1, hsub1, hadd, hsq1⟩

end FiniteFieldProps

section RingEquivTransport

private lemma isSquare_ringEquiv_iff {E F : Type*} [Field E] [Field F] (e : E ≃+* F) (x : E) :
    IsSquare (e x) ↔ IsSquare x :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, e.injective (by rw [map_mul, e.apply_symm_apply, ← hy])⟩,
    fun ⟨u, hu⟩ ↦ ⟨e u, by rw [hu, map_mul]⟩⟩

private lemma map_eq_neg_one_iff {E F : Type*} [Field E] [Field F] (e : E ≃+* F) (β : E) :
    e β = -1 ↔ β = -1 := by rw [← map_one e, ← map_neg, e.injective.eq_iff]

private lemma map_eq_two_iff {E F : Type*} [Field E] [Field F] (e : E ≃+* F) (β : E) :
    e β = 2 ↔ β = 2 := by rw [← map_ofNat e 2, e.injective.eq_iff]

private lemma map_eq_inv_two_iff {E F : Type*} [Field E] [Field F] (e : E ≃+* F) (β : E) :
    e β = 2⁻¹ ↔ β = 2⁻¹ := by rw [← map_ofNat e 2, ← map_inv₀, e.injective.eq_iff]

private lemma isSquare_map_sub_one_iff {E F : Type*} [Field E] [Field F] (e : E ≃+* F) (β : E) :
    IsSquare (e β - 1) ↔ IsSquare (β - 1) := by
  rw [← map_one e, ← map_sub, isSquare_ringEquiv_iff]

private lemma isSquare_map_add_one_iff {E F : Type*} [Field E] [Field F] (e : E ≃+* F) (β : E) :
    IsSquare (e β + 1) ↔ IsSquare (β + 1) := by
  rw [← map_one e, ← map_add, isSquare_ringEquiv_iff]

private lemma isSquare_map_sq_add_one_iff {E F : Type*} [Field E] [Field F] (e : E ≃+* F)
    (β : E) : IsSquare ((e β) ^ 2 + 1) ↔ IsSquare (β ^ 2 + 1) := by
  rw [← map_pow, ← map_one e, ← map_add, isSquare_ringEquiv_iff]

/-- Any ring isomorphism between fields preserves membership in `hortonM1Set`. -/
theorem map_mem_hortonM1Set_iff {E F : Type*} [Field E] [Field F] (e : E ≃+* F) (β : E) :
    e β ∈ hortonM1Set F ↔ β ∈ hortonM1Set E := by
  simp only [mem_hortonM1Set, ne_eq, isSquare_ringEquiv_iff, map_eq_neg_one_iff,
    isSquare_map_sub_one_iff, isSquare_map_sq_add_one_iff]

/-- Any ring isomorphism between fields preserves membership in `hortonM2Set`. -/
theorem map_mem_hortonM2Set_iff {E F : Type*} [Field E] [Field F] (e : E ≃+* F) (β : E) :
    e β ∈ hortonM2Set F ↔ β ∈ hortonM2Set E := by
  simp only [mem_hortonM2Set, ne_eq, isSquare_ringEquiv_iff, map_eq_neg_one_iff,
    map_eq_two_iff, map_eq_inv_two_iff, isSquare_map_sub_one_iff, isSquare_map_add_one_iff,
    isSquare_map_sq_add_one_iff]

/-- Any ring isomorphism between fields preserves membership in `hortonM3Set`. -/
theorem map_mem_hortonM3Set_iff {E F : Type*} [Field E] [Field F] (e : E ≃+* F) (β : E) :
    e β ∈ hortonM3Set F ↔ β ∈ hortonM3Set E := by
  have h0 : e β = 0 ↔ β = 0 := map_eq_zero_iff e e.injective
  have h1 : e β = 1 ↔ β = 1 := by rw [← map_one e, e.injective.eq_iff]
  simp only [mem_hortonM3Set, ne_eq, isSquare_ringEquiv_iff, map_eq_neg_one_iff,
    map_eq_two_iff, map_eq_inv_two_iff, h0, h1, isSquare_map_sub_one_iff,
    isSquare_map_add_one_iff, isSquare_map_sq_add_one_iff]

end RingEquivTransport

section ZModElevenCounterexamples

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- At `q = 11`, the Horton parameter set `hortonM1Set (ZMod 11)` is empty. -/
theorem hortonM1Set_zmod_eleven_eq_empty : hortonM1Set (ZMod 11) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [mem_hortonM1Set, IsSquare]
  decide

/-- At `q = 11`, the orthogonal Horton parameter set `hortonM2Set (ZMod 11)` is empty. -/
theorem hortonM2Set_zmod_eleven_eq_empty : hortonM2Set (ZMod 11) = ∅ :=
  Set.eq_empty_of_subset (hortonM2Set_subset_hortonM1Set (ZMod 11)) hortonM1Set_zmod_eleven_eq_empty

/-- At `q = 11`, the companion Horton parameter set `hortonM3Set (ZMod 11)` is empty. -/
theorem hortonM3Set_zmod_eleven_eq_empty : hortonM3Set (ZMod 11) = ∅ := by
  have hinv2 : (2 : ZMod 11)⁻¹ = 6 := inv_eq_of_mul_eq_one_right (by decide)
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [mem_hortonM3Set, hinv2, IsSquare]
  decide

end ZModElevenCounterexamples

end HortonParameterSets

/-! ### Character-sum identities and Stepanov nonemptiness for `|F| ≥ 445` -/

section StepanovLargeFields

private noncomputable def hortonCubicPoly (F : Type*) [Field F] : F[X] :=
  (X - C 1) * (X ^ 2 + C 1)

private lemma hortonCubicPoly_eval {F : Type*} [Field F] (b : F) :
    (hortonCubicPoly F).eval b = (b - 1) * (b ^ 2 + 1) := by simp [hortonCubicPoly]

private lemma hortonCubicPoly_monic {F : Type*} [Field F] : (hortonCubicPoly F).Monic :=
  (monic_X_sub_C (1 : F)).mul (monic_X_pow_add_C 1 (by decide))

private lemma hortonCubicPoly_natDegree {F : Type*} [Field F] :
    (hortonCubicPoly F).natDegree = 3 := by
  rw [hortonCubicPoly, (monic_X_sub_C (1 : F)).natDegree_mul (monic_X_pow_add_C 1 (by decide)),
    natDegree_X_sub_C, natDegree_X_pow_add_C]

private lemma hortonCubicPoly_not_isSquare {F : Type*} [Field F] :
    ¬ IsSquare (hortonCubicPoly F) :=
  Polynomial.not_isSquare_of_odd_natDegree (by rw [hortonCubicPoly_natDegree]; decide)

section CharacterSums

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma sum_quadraticChar_add_const (hchar2 : ringChar F ≠ 2) (c : F) :
    (∑ b : F, quadraticChar F (b + c)) = 0 :=
  (Equiv.sum_comp (Equiv.addRight c) (fun b ↦ quadraticChar F b)).trans
    (quadraticChar_sum_zero hchar2)

private lemma sum_quadraticChar_mul_add_const (hchar2 : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    (∑ b : F, quadraticChar F (b * (b + c))) = -1 := by
  have hrew : ∀ b : F, b * (b + c) = b * (1 * b + c) := fun b ↦ by ring
  simp_rw [hrew]
  rw [FiniteField.sum_quadraticChar_mul_linear_of_ne_zero hchar2 1 hc, map_one]

private lemma sum_quadraticChar_sq_add_one (hchar2 : ringChar F ≠ 2) :
    (∑ b : F, quadraticChar F (b ^ 2 + 1)) = -1 := by
  have hcomp := TauCeti.sum_comp_mul_sq hchar2 (one_ne_zero (α := F))
    (fun u : F ↦ quadraticChar F (u + 1))
  simp only [one_mul, zsmul_eq_mul, Int.cast_id] at hcomp
  rw [hcomp]
  have hterm : ∀ u : F,
      (1 + quadraticChar F u) * quadraticChar F (u + 1) =
        quadraticChar F (u + 1) + quadraticChar F (u * (u + 1)) := fun u ↦ by
    rw [add_mul, one_mul, ← map_mul]
  simp_rw [hterm, Finset.sum_add_distrib, sum_quadraticChar_add_const hchar2 1,
    sum_quadraticChar_mul_add_const hchar2 one_ne_zero, zero_add]

private lemma sum_quadraticChar_mul_sq_add_one (hq4 : Fintype.card F % 4 = 3) :
    (∑ b : F, quadraticChar F (b * (b ^ 2 + 1))) = 0 :=
  quadraticChar_sum_comp_eq_zero_of_odd
    (not_isSquare_neg_one_of_card_mod_four_eq_three hq4) (fun b ↦ by ring)

private lemma sum_quadraticChar_quartic_eq (hq4 : Fintype.card F % 4 = 3) :
    (∑ b : F, quadraticChar F (b * (b - 1) * (b ^ 2 + 1))) =
      -(∑ b : F, quadraticChar F ((b - 1) * (b ^ 2 + 1))) - 1 := by
  rw [← Equiv.sum_comp (Equiv.inv F) (fun b : F ↦ quadraticChar F (b * (b - 1) * (b ^ 2 + 1)))]
  have hneg1 : quadraticChar F (-1) = -1 :=
    FiniteField.quadraticChar_neg_one_of_card_mod_four_eq_three hq4
  have hterm : ∀ u : F,
      quadraticChar F (u⁻¹ * (u⁻¹ - 1) * ((u⁻¹) ^ 2 + 1)) =
        -quadraticChar F ((u - 1) * (u ^ 2 + 1)) - if u = 0 then 1 else 0 := fun u ↦ by
    by_cases hu : u = 0
    · subst hu; simp [hneg1]
    · have hu_inv2 : (u⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hu)
      have hid : u⁻¹ * (u⁻¹ - 1) * ((u⁻¹) ^ 2 + 1) =
          (-1 : F) * ((u - 1) * (u ^ 2 + 1)) * ((u⁻¹) ^ 2) ^ 2 := by
        have h1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
        symm
        calc (-1 : F) * ((u - 1) * (u ^ 2 + 1)) * ((u⁻¹) ^ 2) ^ 2
            = u⁻¹ * (u⁻¹ - u * u⁻¹) * ((u⁻¹) ^ 2 + (u * u⁻¹) ^ 2) := by ring
          _ = u⁻¹ * (u⁻¹ - 1) * ((u⁻¹) ^ 2 + 1) := by rw [h1, one_pow]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim), sub_zero, hid, map_mul,
        quadraticChar_sq_one' hu_inv2, mul_one, map_mul, hneg1, neg_one_mul]
  simp only [Equiv.inv_apply]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private def hortonWeight1 (b : F) : ℤ :=
  (1 - quadraticChar F b) * (1 - quadraticChar F (b - 1)) * (1 + quadraticChar F (b ^ 2 + 1))

private def hortonWeight3 (b : F) : ℤ :=
  (1 - quadraticChar F b) * (1 + quadraticChar F (b - 1)) * (1 + quadraticChar F (b ^ 2 + 1))

private lemma hortonWeight3_le_eight (b : F) : hortonWeight3 b ≤ 8 := by
  dsimp [hortonWeight3]
  have := FiniteField.neg_one_le_quadraticChar b
  have := FiniteField.quadraticChar_le_one b
  have := FiniteField.neg_one_le_quadraticChar (b - 1)
  have := FiniteField.quadraticChar_le_one (b - 1)
  have := FiniteField.neg_one_le_quadraticChar (b ^ 2 + 1)
  have := FiniteField.quadraticChar_le_one (b ^ 2 + 1)
  have h12 : (1 - quadraticChar F b) * (1 + quadraticChar F (b - 1)) ≤ 4 := by nlinarith
  have h12_nn : 0 ≤ (1 - quadraticChar F b) * (1 + quadraticChar F (b - 1)) := by nlinarith
  nlinarith

private lemma sum_hortonWeight1_eq (hq4 : Fintype.card F % 4 = 3) :
    (∑ b : F, hortonWeight1 b) =
      (Fintype.card F : ℤ) - 3 - 2 * ∑ b : F, quadraticChar F ((b - 1) * (b ^ 2 + 1)) := by
  have hchar2 : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_two_eq_one (by omega)
  have hsub1 : (∑ b : F, quadraticChar F (b - 1)) = 0 := by
    simp_rw [sub_eq_add_neg]; exact sum_quadraticChar_add_const hchar2 (-1)
  have hmul_sub1 : (∑ b : F, quadraticChar F (b * (b - 1))) = -1 := by
    simp_rw [sub_eq_add_neg]
    exact sum_quadraticChar_mul_add_const hchar2 (neg_ne_zero.mpr (one_ne_zero (α := F)))
  have hexp : ∀ b : F, hortonWeight1 b =
      1 - quadraticChar F b - quadraticChar F (b - 1) + quadraticChar F (b * (b - 1)) +
        quadraticChar F (b ^ 2 + 1) - quadraticChar F (b * (b ^ 2 + 1)) -
        quadraticChar F ((b - 1) * (b ^ 2 + 1)) +
        quadraticChar F (b * (b - 1) * (b ^ 2 + 1)) := fun b ↦ by
    dsimp [hortonWeight1]; simp only [map_mul]; ring
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, quadraticChar_sum_zero hchar2, hsub1, hmul_sub1,
    sum_quadraticChar_sq_add_one hchar2, sum_quadraticChar_mul_sq_add_one hq4,
    sum_quadraticChar_quartic_eq hq4]
  ring

private lemma sum_hortonWeight3_eq (hq4 : Fintype.card F % 4 = 3) :
    (∑ b : F, hortonWeight3 b) =
      (Fintype.card F : ℤ) + 1 + 2 * ∑ b : F, quadraticChar F ((b - 1) * (b ^ 2 + 1)) := by
  have hchar2 : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_two_eq_one (by omega)
  have hsub1 : (∑ b : F, quadraticChar F (b - 1)) = 0 := by
    simp_rw [sub_eq_add_neg]; exact sum_quadraticChar_add_const hchar2 (-1)
  have hmul_sub1 : (∑ b : F, quadraticChar F (b * (b - 1))) = -1 := by
    simp_rw [sub_eq_add_neg]
    exact sum_quadraticChar_mul_add_const hchar2 (neg_ne_zero.mpr (one_ne_zero (α := F)))
  have hexp : ∀ b : F, hortonWeight3 b =
      1 - quadraticChar F b + quadraticChar F (b - 1) - quadraticChar F (b * (b - 1)) +
        quadraticChar F (b ^ 2 + 1) - quadraticChar F (b * (b ^ 2 + 1)) +
        quadraticChar F ((b - 1) * (b ^ 2 + 1)) -
        quadraticChar F (b * (b - 1) * (b ^ 2 + 1)) := fun b ↦ by
    dsimp [hortonWeight3]; simp only [map_mul]; ring
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, quadraticChar_sum_zero hchar2, hsub1, hmul_sub1,
    sum_quadraticChar_sq_add_one hchar2, sum_quadraticChar_mul_sq_add_one hq4,
    sum_quadraticChar_quartic_eq hq4]
  ring

private lemma hortonWeight1_zero (hq4 : Fintype.card F % 4 = 3) :
    hortonWeight1 (0 : F) = 4 := by
  dsimp [hortonWeight1]
  rw [quadraticChar_zero, zero_sub,
    FiniteField.quadraticChar_neg_one_of_card_mod_four_eq_three hq4]
  simp

private lemma mem_hortonM1Set_of_hortonWeight1_ne_zero (hq8 : Fintype.card F % 8 = 3)
    {b : F} (hb0 : b ≠ 0) (hw : hortonWeight1 b ≠ 0) : b ∈ hortonM1Set F := by
  dsimp [hortonWeight1] at hw
  have h12 := left_ne_zero_of_mul hw
  have h1 := left_ne_zero_of_mul h12
  have h2 := right_ne_zero_of_mul h12
  have h3 := right_ne_zero_of_mul hw
  have hb_nsq : ¬ IsSquare b := by
    rw [← quadraticChar_neg_one_iff_not_isSquare]
    rcases quadraticChar_dichotomy hb0 with h | h <;> omega
  have hb_ne1 : b - 1 ≠ 0 := fun hsub0 ↦ hb_nsq (sub_eq_zero.mp hsub0 ▸ IsSquare.one)
  have hb_sub_nsq : ¬ IsSquare (b - 1) := by
    rw [← quadraticChar_neg_one_iff_not_isSquare]
    rcases quadraticChar_dichotomy hb_ne1 with h | h <;> omega
  have hb_sq1_ne : b ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_card_mod_four_eq_three (by omega) b
  have hb_sq1 : IsSquare (b ^ 2 + 1) := by
    rw [← quadraticChar_one_iff_isSquare hb_sq1_ne]
    rcases quadraticChar_dichotomy hb_sq1_ne with h | h <;> omega
  have hb_ne_neg1 : b ≠ -1 := by
    rintro rfl
    have htwo : ((-1 : F) ^ 2 + 1) = 2 := by ring
    exact not_isSquare_two_of_card_mod_eight_eq_three hq8 (htwo ▸ hb_sq1)
  exact ⟨hb_nsq, hb_ne_neg1, hb_sub_nsq, hb_sq1⟩

private lemma hortonM3Set_nonempty_of_hortonWeight3_ne_zero (hq8 : Fintype.card F % 8 = 3)
    {b : F} (hb2 : b ≠ 2) (hbinv2 : b ≠ 2⁻¹) (hw : hortonWeight3 b ≠ 0) :
    (hortonM3Set F).Nonempty := by
  dsimp [hortonWeight3] at hw
  have h12 := left_ne_zero_of_mul hw
  have h1 := left_ne_zero_of_mul h12
  have h2 := right_ne_zero_of_mul h12
  have h3 := right_ne_zero_of_mul hw
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_sub, FiniteField.quadraticChar_neg_one_of_card_mod_four_eq_three (by omega)] at h2
    norm_num at h2
  have hb_nsq : ¬ IsSquare b := by
    rw [← quadraticChar_neg_one_iff_not_isSquare]
    rcases quadraticChar_dichotomy hb0 with h | h <;> omega
  have hb_ne1 : b ≠ 1 := fun h ↦ hb_nsq (h ▸ IsSquare.one)
  have hb_sub1 : IsSquare (b - 1) := by
    rw [← quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hb_ne1)]
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr hb_ne1) with h | h <;> omega
  have hb_sq1_ne : b ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_card_mod_four_eq_three (by omega) b
  have hb_sq1 : IsSquare (b ^ 2 + 1) := by
    rw [← quadraticChar_one_iff_isSquare hb_sq1_ne]
    rcases quadraticChar_dichotomy hb_sq1_ne with h | h <;> omega
  have hb_ne_neg1 : b ≠ -1 := by
    rintro rfl
    have htwo : ((-1 : F) ^ 2 + 1) = 2 := by ring
    exact not_isSquare_two_of_card_mod_eight_eq_three hq8 (htwo ▸ hb_sq1)
  exact (mem_hortonM3Set_or_inv_mem_hortonM3Set (by omega) hb_nsq hb_ne_neg1 hb_ne1 hb2 hbinv2
    hb_sub1 hb_sq1).elim (⟨b, ·⟩) (⟨b⁻¹, ·⟩)

private lemma hortonCubicPoly_partition_and_sum (hq4 : Fintype.card F % 4 = 3) :
    let S_pos := Finset.univ.filter (fun b : F ↦ quadraticChar F ((hortonCubicPoly F).eval b) = 1)
    let S_neg := Finset.univ.filter (fun b : F ↦ quadraticChar F ((hortonCubicPoly F).eval b) = -1)
    S_pos.card + S_neg.card + 1 = Fintype.card F ∧
      (∑ b : F, quadraticChar F ((b - 1) * (b ^ 2 + 1))) = (S_pos.card : ℤ) - (S_neg.card : ℤ) := by
  intro S_pos S_neg
  let S_zero := Finset.univ.filter (fun b : F ↦ quadraticChar F ((hortonCubicPoly F).eval b) = 0)
  have hS_zero : S_zero = {1} := by
    ext b
    simp only [S_zero, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      quadraticChar_eq_zero_iff, hortonCubicPoly_eval, mul_eq_zero,
      sq_add_one_ne_zero_of_card_mod_four_eq_three hq4 b, or_false, sub_eq_zero]
  have hd1 : Disjoint S_pos S_neg := Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega
  have hd2 : Disjoint (S_pos ∪ S_neg) S_zero := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega,
      Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega⟩
  have huniv : S_pos ∪ S_neg ∪ S_zero = Finset.univ := by
    ext b
    simp only [S_pos, S_neg, S_zero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases quadraticChar_isQuadratic F ((hortonCubicPoly F).eval b) with h | h | h <;> simp [h]
  have hcard : S_pos.card + S_neg.card + 1 = Fintype.card F := by
    calc S_pos.card + S_neg.card + 1
        = (S_pos ∪ S_neg).card + S_zero.card := by
          rw [Finset.card_union_of_disjoint hd1, hS_zero, Finset.card_singleton]
      _ = Fintype.card F := by rw [← Finset.card_union_of_disjoint hd2, huniv, Finset.card_univ]
  refine ⟨hcard, ?_⟩
  have hsum_eval :
      (∑ b : F, quadraticChar F ((b - 1) * (b ^ 2 + 1))) =
        ∑ b ∈ S_pos ∪ S_neg ∪ S_zero, quadraticChar F ((hortonCubicPoly F).eval b) := by
    rw [huniv]; exact Finset.sum_congr rfl fun b _ ↦ by rw [hortonCubicPoly_eval]
  have hpos_sum : (∑ b ∈ S_pos, quadraticChar F ((hortonCubicPoly F).eval b)) = S_pos.card := by
    rw [Finset.sum_congr rfl fun b hb ↦ (Finset.mem_filter.mp hb).2, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hneg_sum : (∑ b ∈ S_neg, quadraticChar F ((hortonCubicPoly F).eval b)) = -S_neg.card := by
    rw [Finset.sum_congr rfl fun b hb ↦ (Finset.mem_filter.mp hb).2, Finset.sum_const,
      nsmul_eq_mul, mul_neg, mul_one]
  have hzero_sum : (∑ b ∈ S_zero, quadraticChar F ((hortonCubicPoly F).eval b)) = 0 := by
    rw [Finset.sum_congr rfl fun b hb ↦ (Finset.mem_filter.mp hb).2, Finset.sum_const_zero]
  rw [hsum_eval, Finset.sum_union hd2, Finset.sum_union hd1, hpos_sum, hneg_sum, hzero_sum]
  ring

private lemma stepanov_hortonCubic_bound (hq4 : Fintype.card F % 4 = 3)
    (hlarge : 445 ≤ Fintype.card F) {ε : ℤ} (hε : ε ≠ 0) :
    5 * (Finset.univ.filter (fun b : F ↦ quadraticChar F ((hortonCubicPoly F).eval b) = ε)).card ≤
      2 * Fintype.card F + ((Fintype.card F - 1) / 2) * 3 + 91 := by
  have hchar2 : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_two_eq_one (by omega)
  have hstep := Polynomial.stepanov_card_mul_le_of_forall_quadraticChar_eq hchar2
    (f := hortonCubicPoly F) hortonCubicPoly_monic hortonCubicPoly_not_isSquare
    (L := 3) (K := 91) (M := 5) (by decide) (by decide) (by omega)
    (by rw [hortonCubicPoly_natDegree]; decide)
    (by rw [hortonCubicPoly_natDegree]; omega) hε
  rwa [hortonCubicPoly_natDegree] at hstep

end CharacterSums

/-- Over any finite field `F` with `|F| ≡ 3 (mod 8)` and `445 ≤ |F|`, `hortonM1Set F` is
nonempty. -/
theorem hortonM1Set_nonempty_of_four_hundred_forty_five_le {F : Type*} [Field F] [Fintype F]
    (hq8 : Fintype.card F % 8 = 3) (hlarge : 445 ≤ Fintype.card F) :
    (hortonM1Set F).Nonempty := by
  classical
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hq4 : Fintype.card F % 4 = 3 := by omega
  have hW1_sum : (∑ b : F, hortonWeight1 b) = 4 := by
    rw [Finset.sum_eq_single (0 : F)]
    · exact hortonWeight1_zero hq4
    · intro b _ hb0
      by_contra hne
      have hmem := mem_hortonM1Set_of_hortonWeight1_ne_zero hq8 hb0 hne
      rw [hemp] at hmem; exact hmem
    · exact fun h ↦ (h (Finset.mem_univ 0)).elim
  have hW1_eq := sum_hortonWeight1_eq hq4
  obtain ⟨hpart, hS7⟩ := hortonCubicPoly_partition_and_sum hq4
  have hstep := stepanov_hortonCubic_bound hq4 hlarge (ε := 1) (by decide)
  omega

/-- Over any finite field `F` with `|F| ≡ 3 (mod 8)` and `445 ≤ |F|`, `hortonM2Set F` is
nonempty. -/
theorem hortonM2Set_nonempty_of_four_hundred_forty_five_le {F : Type*} [Field F] [Fintype F]
    (hq8 : Fintype.card F % 8 = 3) (hlarge : 445 ≤ Fintype.card F) :
    (hortonM2Set F).Nonempty :=
  (hortonM2Set_nonempty_iff_hortonM1Set_nonempty hq8).mpr
    (hortonM1Set_nonempty_of_four_hundred_forty_five_le hq8 hlarge)

/-- Over any finite field `F` with `|F| ≡ 3 (mod 8)` and `445 ≤ |F|`, `hortonM3Set F` is
nonempty. -/
theorem hortonM3Set_nonempty_of_four_hundred_forty_five_le {F : Type*} [Field F] [Fintype F]
    (hq8 : Fintype.card F % 8 = 3) (hlarge : 445 ≤ Fintype.card F) :
    (hortonM3Set F).Nonempty := by
  classical
  by_contra hemp
  have hq4 : Fintype.card F % 4 = 3 := by omega
  let E : Finset F := {2, 2⁻¹}
  have hW3_zero : ∀ b : F, b ∉ E → hortonWeight3 b = 0 := fun b hbE ↦ by
    simp only [E, Finset.mem_insert, Finset.mem_singleton, not_or] at hbE
    by_contra hne
    exact hemp (hortonM3Set_nonempty_of_hortonWeight3_ne_zero hq8 hbE.1 hbE.2 hne)
  have hW3_le_16 : (∑ b : F, hortonWeight3 b) ≤ 16 := by
    have hsub : (∑ b : F, hortonWeight3 b) = ∑ b ∈ E, hortonWeight3 b :=
      (Finset.sum_subset (Finset.subset_univ E) (fun b _ hbE ↦ hW3_zero b hbE)).symm
    have hcardE : E.card ≤ 2 := (Finset.card_insert_le (2 : F) {2⁻¹}).trans (by simp)
    calc (∑ b : F, hortonWeight3 b)
        = ∑ b ∈ E, hortonWeight3 b := hsub
      _ ≤ ∑ _b ∈ E, (8 : ℤ) := Finset.sum_le_sum fun b _ ↦ hortonWeight3_le_eight b
      _ = 8 * (E.card : ℤ) := by simp [mul_comm]
      _ ≤ 16 := by omega
  have hW3_eq := sum_hortonWeight3_eq hq4
  obtain ⟨hpart, hS7⟩ := hortonCubicPoly_partition_and_sum hq4
  have hstep := stepanov_hortonCubic_bound hq4 hlarge (ε := -1) (by decide)
  omega

end StepanovLargeFields

/-! ### Prime-power classification below `445` and sharp `|F| ≥ 59` nonemptiness -/

section SharpThreshold

private def ZModEulerM2 (p m b : ℕ) : Prop :=
  let x : ZMod p := b
  x ^ m = -1 ∧ x ≠ -1 ∧ x ≠ 2 ∧ (2 : ZMod p) * x ≠ 1 ∧
    (x - 1) ^ m = -1 ∧ (x + 1) ^ m = -1 ∧ (x ^ 2 + 1) ^ m = 1

private instance instDecidableZModEulerM2 (p m b : ℕ) :
    Decidable (ZModEulerM2 p m b) := by
  unfold ZModEulerM2; infer_instance

private def ZModEulerM3 (p m b : ℕ) : Prop :=
  let x : ZMod p := b
  x ^ m = -1 ∧ x ≠ -1 ∧ x ≠ 2 ∧ (2 : ZMod p) * x ≠ 1 ∧ x ≠ 1 ∧
    (x - 1) ^ m = 1 ∧ (x + 1) ^ m = -1 ∧ (x ^ 2 + 1) ^ m = 1

private instance instDecidableZModEulerM3 (p m b : ℕ) :
    Decidable (ZModEulerM3 p m b) := by
  unfold ZModEulerM3; infer_instance

private lemma not_prime_of_mul_eq {a b n : ℕ} (ha : 1 < a) (hb : 1 < b) (hab : a * b = n) :
    ¬ n.Prime :=
  fun hn ↦ by cases hn.eq_one_or_self_of_dvd a ⟨b, hab.symm⟩ <;> nlinarith

private lemma zmod_not_isSquare_of_pow_eq_neg_one (p m : ℕ) [Fact p.Prime]
    (hp : p = 2 * m + 1) (hm : 1 ≤ m) {x : ZMod p} (hx : x ^ m = -1) :
    ¬ IsSquare x := by
  rintro ⟨u, rfl⟩
  have hu0 : u ≠ 0 := by
    rintro rfl; rw [mul_zero, zero_pow (by omega)] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  have hpow : (u * u) ^ m = 1 := by
    calc (u * u) ^ m = u ^ (2 * m) := by rw [← sq, ← pow_mul]
      _ = u ^ (p - 1) := by congr 1; omega
      _ = 1 := ZMod.pow_card_sub_one_eq_one hu0
  rw [hpow] at hx
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by linear_combination hx
  have hple : p ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
  omega

private lemma zmod_isSquare_of_pow_eq_one (p m : ℕ) [Fact p.Prime]
    (hp : p = 2 * m + 1) (hm : 1 ≤ m) {x : ZMod p} (hx : x ^ m = 1) :
    IsSquare x := by
  have hx0 : x ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hx; exact zero_ne_one hx
  have hchar2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  rw [FiniteField.isSquare_iff hchar2 hx0, ZMod.card]
  have hdiv : p / 2 = m := by omega
  rwa [hdiv]

private lemma zmod_mem_hortonM2Set_of_euler (p m : ℕ) [Fact p.Prime]
    (hp : p = 2 * m + 1) (hm : 1 ≤ m) (b : ℕ) (h : ZModEulerM2 p m b) :
    (b : ZMod p) ∈ hortonM2Set (ZMod p) := by
  have h2 : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have hple : p ≤ 2 :=
      Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
    omega
  exact ⟨zmod_not_isSquare_of_pow_eq_neg_one p m hp hm h.1, h.2.1, h.2.2.1,
    fun hinv ↦ h.2.2.2.1 (by rw [hinv, mul_inv_cancel₀ h2]),
    zmod_not_isSquare_of_pow_eq_neg_one p m hp hm h.2.2.2.2.1,
    zmod_not_isSquare_of_pow_eq_neg_one p m hp hm h.2.2.2.2.2.1,
    zmod_isSquare_of_pow_eq_one p m hp hm h.2.2.2.2.2.2⟩

private lemma zmod_mem_hortonM3Set_of_euler (p m : ℕ) [Fact p.Prime]
    (hp : p = 2 * m + 1) (hm : 1 ≤ m) (b : ℕ) (h : ZModEulerM3 p m b) :
    (b : ZMod p) ∈ hortonM3Set (ZMod p) := by
  have h2 : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have hple : p ≤ 2 :=
      Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
    omega
  have hnsq : ¬ IsSquare (b : ZMod p) := zmod_not_isSquare_of_pow_eq_neg_one p m hp hm h.1
  exact ⟨hnsq, h.2.1, h.2.2.1, fun hinv ↦ h.2.2.2.1 (by rw [hinv, mul_inv_cancel₀ h2]),
    ne_zero_of_not_isSquare hnsq, h.2.2.2.2.1,
    zmod_isSquare_of_pow_eq_one p m hp hm h.2.2.2.2.2.1,
    zmod_not_isSquare_of_pow_eq_neg_one p m hp hm h.2.2.2.2.2.2.1,
    zmod_isSquare_of_pow_eq_one p m hp hm h.2.2.2.2.2.2.2⟩

private lemma zmod_both_nonempty_of_euler (p m : ℕ) [Fact p.Prime]
    (hp : p = 2 * m + 1) (hm : 1 ≤ m) (b₂ b₃ : ℕ)
    (h₂ : ZModEulerM2 p m b₂) (h₃ : ZModEulerM3 p m b₃) :
    (hortonM2Set (ZMod p)).Nonempty ∧ (hortonM3Set (ZMod p)).Nonempty :=
  ⟨⟨b₂, zmod_mem_hortonM2Set_of_euler p m hp hm b₂ h₂⟩,
    ⟨b₃, zmod_mem_hortonM3Set_of_euler p m hp hm b₃ h₃⟩⟩

private lemma zmod_prime_hortonM2Set_and_hortonM3Set_nonempty {p : ℕ} (hp : p.Prime)
    (hp24 : p % 24 = 11) (hp59 : 59 ≤ p) (hp445 : p < 445) :
    have : Fact p.Prime := ⟨hp⟩
    (hortonM2Set (ZMod p)).Nonempty ∧ (hortonM3Set (ZMod p)).Nonempty := by
  have : Fact p.Prime := ⟨hp⟩
  have hcases :
      p = 59 ∨ p = 83 ∨ p = 107 ∨ p = 131 ∨ p = 155 ∨ p = 179 ∨ p = 203 ∨ p = 227 ∨
        p = 251 ∨ p = 275 ∨ p = 299 ∨ p = 323 ∨ p = 347 ∨ p = 371 ∨ p = 395 ∨
        p = 419 ∨ p = 443 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact zmod_both_nonempty_of_euler 59 29 rfl (by decide) 32 54 (by decide) (by decide)
  · exact zmod_both_nonempty_of_euler 83 41 rfl (by decide) 14 5 (by decide) (by decide)
  · exact zmod_both_nonempty_of_euler 107 53 rfl (by decide) 6 17 (by decide) (by decide)
  · exact zmod_both_nonempty_of_euler 131 65 rfl (by decide) 18 17 (by decide) (by decide)
  · exact absurd hp (not_prime_of_mul_eq (a := 5) (b := 31) (by decide) (by decide) rfl)
  · exact zmod_both_nonempty_of_euler 179 89 rfl (by decide) 33 10 (by decide) (by decide)
  · exact absurd hp (not_prime_of_mul_eq (a := 7) (b := 29) (by decide) (by decide) rfl)
  · exact zmod_both_nonempty_of_euler 227 113 rfl (by decide) 55 5 (by decide) (by decide)
  · exact zmod_both_nonempty_of_euler 251 125 rfl (by decide) 33 10 (by decide) (by decide)
  · exact absurd hp (not_prime_of_mul_eq (a := 5) (b := 55) (by decide) (by decide) rfl)
  · exact absurd hp (not_prime_of_mul_eq (a := 13) (b := 23) (by decide) (by decide) rfl)
  · exact absurd hp (not_prime_of_mul_eq (a := 17) (b := 19) (by decide) (by decide) rfl)
  · exact zmod_both_nonempty_of_euler 347 173 rfl (by decide) 18 17 (by decide) (by decide)
  · exact absurd hp (not_prime_of_mul_eq (a := 7) (b := 53) (by decide) (by decide) rfl)
  · exact absurd hp (not_prime_of_mul_eq (a := 5) (b := 79) (by decide) (by decide) rfl)
  · exact zmod_both_nonempty_of_euler 419 209 rfl (by decide) 18 30 (by decide) (by decide)
  · exact zmod_both_nonempty_of_euler 443 221 rfl (by decide) 6 18 (by decide) (by decide)

private lemma exp_eq_one_of_prime_pow_mod_twenty_four_lt {p k : ℕ} (hp : p.Prime)
    (hk1 : 1 ≤ k) (hmod : p ^ k % 24 = 11) (hlt : p ^ k < 445) : k = 1 := by
  have hk_odd : k % 2 = 1 := by
    by_contra heven
    have h2 : k = 2 * (k / 2) := by omega
    have hsq8 : ∀ r < 8, r ^ 2 % 8 ≠ 3 := by decide
    have hmod8 : (p ^ (k / 2)) ^ 2 % 8 = 3 := by
      have hp8 : p ^ k % 8 = 3 := by omega
      rwa [h2, pow_mul'] at hp8
    rw [Nat.pow_mod] at hmod8
    exact hsq8 (p ^ (k / 2) % 8) (Nat.mod_lt _ (by decide)) hmod8
  by_contra hk_ne1
  have hk3 : 3 ≤ k := by omega
  by_cases hp11 : 11 ≤ p
  · have h1 : 1331 ≤ p ^ 3 := (by decide : 1331 = 11 ^ 3) ▸ Nat.pow_le_pow_left hp11 3
    have h2 : p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk3
    omega
  · have hlt11 : ∀ q < 11, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by decide
    rcases hlt11 p (by omega) hp with rfl | rfl | rfl | rfl
    · have hdvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      omega
    · have hdvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      omega
    · by_cases hk5 : 5 ≤ k
      · have h5 : 3125 ≤ 5 ^ k := (by decide : 3125 = 5 ^ 5) ▸ Nat.pow_le_pow_right (by decide) hk5
        omega
      · obtain rfl : k = 3 := by omega
        norm_num at hmod
    · by_cases hk5 : 5 ≤ k
      · have h7 : 16807 ≤ 7 ^ k :=
          (by decide : 16807 = 7 ^ 5) ▸ Nat.pow_le_pow_right (by decide) hk5
        omega
      · obtain rfl : k = 3 := by omega
        norm_num at hmod

private noncomputable def zmodRingEquivOfCardEqRingChar (F : Type*) [Field F] [Fintype F]
    (hcard : Fintype.card F = ringChar F) : ZMod (ringChar F) ≃+* F := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  let f : ZMod (ringChar F) →+* F := ZMod.castHom dvd_rfl F
  exact RingEquiv.ofBijective f
    (f.injective.bijective_of_nat_card_le (by simp [Nat.card_eq_fintype_card, ZMod.card, hcard]))

private lemma ringChar_eq_eleven_of_card_eq_eleven {F : Type*} [Field F] [Fintype F]
    (h11 : Fintype.card F = 11) : ringChar F = 11 := by
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hn1 : (n : ℕ) = 1 := exp_eq_one_of_prime_pow_mod_twenty_four_lt hp n.pos
    (by omega) (by omega)
  rw [h11, hn1, pow_one] at hcard
  exact hcard.symm

private noncomputable def zmodElevenRingEquivOfCardEqEleven (F : Type*) [Field F] [Fintype F]
    (h11 : Fintype.card F = 11) : ZMod 11 ≃+* F := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : CharP F 11 := ringChar.of_eq (ringChar_eq_eleven_of_card_eq_eleven h11)
  let f : ZMod 11 →+* F := ZMod.castHom dvd_rfl F
  exact RingEquiv.ofBijective f
    (f.injective.bijective_of_nat_card_le (by simp [Nat.card_eq_fintype_card, ZMod.card, h11]))

variable {F : Type*} [Field F] [Fintype F]

/-- Over any finite field `F` with `|F| ≡ 11 (mod 24)`, `59 ≤ |F|` holds if and only if
`|F| ≠ 11`. -/
theorem fifty_nine_le_card_iff_card_ne_eleven (hq : Fintype.card F % 24 = 11) :
    59 ≤ Fintype.card F ↔ Fintype.card F ≠ 11 := by
  refine ⟨by omega, fun hne ↦ ?_⟩
  by_contra hlt
  have h11_or_35 : Fintype.card F = 11 ∨ Fintype.card F = 35 := by omega
  rcases h11_or_35 with h11 | h35
  · exact hne h11
  · obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
    rw [h35] at hcard
    have hdvd : ringChar F ∣ 35 := hcard ▸ dvd_pow_self (ringChar F) n.ne_zero
    have hle : ringChar F ≤ 35 := Nat.le_of_dvd (by decide) hdvd
    have hdvd35 : ∀ q ≤ 35, q.Prime → q ∣ 35 → q = 5 ∨ q = 7 := by decide
    rcases hdvd35 (ringChar F) hle hp hdvd with h5 | h7
    · rw [h5] at hcard
      by_cases hn3 : 3 ≤ (n : ℕ)
      · have hpow : 125 ≤ 5 ^ (n : ℕ) :=
          (by decide : 125 = 5 ^ 3) ▸ Nat.pow_le_pow_right (by decide) hn3
        omega
      · have hn12 : (n : ℕ) = 1 ∨ (n : ℕ) = 2 := by have := n.pos; omega
        rcases hn12 with hn | hn <;> rw [hn] at hcard <;> norm_num at hcard
    · rw [h7] at hcard
      by_cases hn2 : 2 ≤ (n : ℕ)
      · have hpow : 49 ≤ 7 ^ (n : ℕ) :=
          (by decide : 49 = 7 ^ 2) ▸ Nat.pow_le_pow_right (by decide) hn2
        omega
      · have hn1 : (n : ℕ) = 1 := by have := n.pos; omega
        rw [hn1] at hcard; norm_num at hcard

/-- Over any finite field `F` with `|F| ≡ 11 (mod 24)` and `59 ≤ |F|`, `hortonM2Set F` is
nonempty. -/
theorem hortonM2Set_nonempty_of_card_mod_twenty_four_eq_eleven
    (hq : Fintype.card F % 24 = 11) (h59 : 59 ≤ Fintype.card F) :
    (hortonM2Set F).Nonempty := by
  by_cases hlarge : 445 ≤ Fintype.card F
  · exact hortonM2Set_nonempty_of_four_hundred_forty_five_le (by omega) hlarge
  · push Not at hlarge
    obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
    have hn1 : (n : ℕ) = 1 := exp_eq_one_of_prime_pow_mod_twenty_four_lt hp n.pos
      (hcard ▸ hq) (hcard ▸ hlarge)
    have hcard_p : Fintype.card F = ringChar F := by rw [hcard, hn1, pow_one]
    have : Fact (ringChar F).Prime := ⟨hp⟩
    obtain ⟨⟨b, hb⟩, _⟩ := zmod_prime_hortonM2Set_and_hortonM3Set_nonempty hp
      (hcard_p ▸ hq) (hcard_p ▸ h59) (hcard_p ▸ hlarge)
    let e := zmodRingEquivOfCardEqRingChar F hcard_p
    exact ⟨e b, (map_mem_hortonM2Set_iff e b).mpr hb⟩

/-- Over any finite field `F` with `|F| ≡ 11 (mod 24)` and `59 ≤ |F|`, `hortonM1Set F` is
nonempty. -/
theorem hortonM1Set_nonempty_of_card_mod_twenty_four_eq_eleven
    (hq : Fintype.card F % 24 = 11) (h59 : 59 ≤ Fintype.card F) :
    (hortonM1Set F).Nonempty :=
  (hortonM2Set_nonempty_of_card_mod_twenty_four_eq_eleven hq h59).mono
    (hortonM2Set_subset_hortonM1Set F)

/-- Over any finite field `F` with `|F| ≡ 11 (mod 24)` and `59 ≤ |F|`, `hortonM3Set F` is
nonempty. -/
theorem hortonM3Set_nonempty_of_card_mod_twenty_four_eq_eleven
    (hq : Fintype.card F % 24 = 11) (h59 : 59 ≤ Fintype.card F) :
    (hortonM3Set F).Nonempty := by
  by_cases hlarge : 445 ≤ Fintype.card F
  · exact hortonM3Set_nonempty_of_four_hundred_forty_five_le (by omega) hlarge
  · push Not at hlarge
    obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
    have hn1 : (n : ℕ) = 1 := exp_eq_one_of_prime_pow_mod_twenty_four_lt hp n.pos
      (hcard ▸ hq) (hcard ▸ hlarge)
    have hcard_p : Fintype.card F = ringChar F := by rw [hcard, hn1, pow_one]
    have : Fact (ringChar F).Prime := ⟨hp⟩
    obtain ⟨_, ⟨b, hb⟩⟩ := zmod_prime_hortonM2Set_and_hortonM3Set_nonempty hp
      (hcard_p ▸ hq) (hcard_p ▸ h59) (hcard_p ▸ hlarge)
    let e := zmodRingEquivOfCardEqRingChar F hcard_p
    exact ⟨e b, (map_mem_hortonM3Set_iff e b).mpr hb⟩

/-- Over any finite field `F` with `|F| ≡ 3 (mod 8)`, `|F| ≡ 11 (mod 12)`, and `59 ≤ |F|`,
`hortonM1Set F` is nonempty. -/
theorem hortonM1Set_nonempty (hq8 : Fintype.card F % 8 = 3) (hq12 : Fintype.card F % 12 = 11)
    (h59 : 59 ≤ Fintype.card F) : (hortonM1Set F).Nonempty :=
  hortonM1Set_nonempty_of_card_mod_twenty_four_eq_eleven (by omega) h59

/-- Over any finite field `F` with `|F| ≡ 3 (mod 8)`, `|F| ≡ 11 (mod 12)`, and `59 ≤ |F|`,
`hortonM2Set F` is nonempty. -/
theorem hortonM2Set_nonempty (hq8 : Fintype.card F % 8 = 3) (hq12 : Fintype.card F % 12 = 11)
    (h59 : 59 ≤ Fintype.card F) : (hortonM2Set F).Nonempty :=
  hortonM2Set_nonempty_of_card_mod_twenty_four_eq_eleven (by omega) h59

/-- Over any finite field `F` with `|F| ≡ 3 (mod 8)`, `|F| ≡ 11 (mod 12)`, and `59 ≤ |F|`,
`hortonM3Set F` is nonempty. -/
theorem hortonM3Set_nonempty (hq8 : Fintype.card F % 8 = 3) (hq12 : Fintype.card F % 12 = 11)
    (h59 : 59 ≤ Fintype.card F) : (hortonM3Set F).Nonempty :=
  hortonM3Set_nonempty_of_card_mod_twenty_four_eq_eleven (by omega) h59

/-- Over any finite field `F` with `|F| ≡ 11 (mod 24)`, `hortonM1Set F` is nonempty if and only
if `|F| ≠ 11`. -/
theorem hortonM1Set_nonempty_iff_card_ne_eleven (hq : Fintype.card F % 24 = 11) :
    (hortonM1Set F).Nonempty ↔ Fintype.card F ≠ 11 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨fun ⟨β, hβ⟩ h11 ↦ ?_, fun hne ↦
    hortonM1Set_nonempty_of_card_mod_twenty_four_eq_eleven hq
      ((fifty_nine_le_card_iff_card_ne_eleven hq).mpr hne)⟩
  let e : ZMod 11 ≃+* F := zmodElevenRingEquivOfCardEqEleven F h11
  have hmem : e.symm β ∈ hortonM1Set (ZMod 11) := (map_mem_hortonM1Set_iff e.symm β).mpr hβ
  rw [hortonM1Set_zmod_eleven_eq_empty] at hmem
  exact hmem

/-- Over any finite field `F` with `|F| ≡ 11 (mod 24)`, `hortonM2Set F` is nonempty if and only
if `|F| ≠ 11`. -/
theorem hortonM2Set_nonempty_iff_card_ne_eleven (hq : Fintype.card F % 24 = 11) :
    (hortonM2Set F).Nonempty ↔ Fintype.card F ≠ 11 := by
  rw [hortonM2Set_nonempty_iff_hortonM1Set_nonempty (by omega),
    hortonM1Set_nonempty_iff_card_ne_eleven hq]

/-- Over any finite field `F` with `|F| ≡ 11 (mod 24)`, `hortonM3Set F` is nonempty if and only
if `|F| ≠ 11`. -/
theorem hortonM3Set_nonempty_iff_card_ne_eleven (hq : Fintype.card F % 24 = 11) :
    (hortonM3Set F).Nonempty ↔ Fintype.card F ≠ 11 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨fun ⟨β, hβ⟩ h11 ↦ ?_, fun hne ↦
    hortonM3Set_nonempty_of_card_mod_twenty_four_eq_eleven hq
      ((fifty_nine_le_card_iff_card_ne_eleven hq).mpr hne)⟩
  let e : ZMod 11 ≃+* F := zmodElevenRingEquivOfCardEqEleven F h11
  have hmem : e.symm β ∈ hortonM3Set (ZMod 11) := (map_mem_hortonM3Set_iff e.symm β).mpr hβ
  rw [hortonM3Set_zmod_eleven_eq_empty] at hmem
  exact hmem

end SharpThreshold

/-! ### Concrete non-vacuity witnesses -/

section NonVacuity

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 59) := ⟨by decide⟩

/-- Explicit witness `8 : ZMod 19` (`19 ≡ 3 (mod 8)`, `19 ≡ 7 (mod 12)`): `8` is a non-square
different from `-1` satisfying `8 ^ 2 - 8 + 1 = 0`. -/
theorem eight_zmod_nineteen_sq_sub_add_one_eq_zero :
    ¬ IsSquare (8 : ZMod 19) ∧ (8 : ZMod 19) ≠ -1 ∧ (8 : ZMod 19) ^ 2 - 8 + 1 = 0 :=
  ⟨zmod_not_isSquare_of_pow_eq_neg_one 19 9 rfl (by decide) (x := 8) (by decide),
    by decide, by decide⟩

/-- Explicit witness `32 : ZMod 59` (`59 ≡ 11 (mod 24)`) belonging to `hortonM2Set (ZMod 59)`
(and hence to `hortonM1Set (ZMod 59)`). -/
theorem thirty_two_mem_hortonM2Set_zmod_fifty_nine :
    (32 : ZMod 59) ∈ hortonM2Set (ZMod 59) := by
  simpa using zmod_mem_hortonM2Set_of_euler 59 29 rfl (by decide) 32 (by decide)

/-- Explicit witness `54 : ZMod 59` (`59 ≡ 11 (mod 24)`) belonging to `hortonM3Set (ZMod 59)`. -/
theorem fifty_four_mem_hortonM3Set_zmod_fifty_nine :
    (54 : ZMod 59) ∈ hortonM3Set (ZMod 59) := by
  simpa using zmod_mem_hortonM3Set_of_euler 59 29 rfl (by decide) 54 (by decide)

/-- Concrete non-vacuity check instantiating `exists_nonSquare_sq_sub_add_one_eq_zero` on `ZMod 19`,
the non-existence counterpart on `ZMod 13`, and `hortonM1Set_nonempty`, `hortonM2Set_nonempty`, and
`hortonM3Set_nonempty` on `ZMod 59`. -/
example :
    (∃ β : ZMod 19, ¬ IsSquare β ∧ β ≠ -1 ∧ β ^ 2 - β + 1 = 0) ∧
    (¬ ∃ β : ZMod 13, ¬ IsSquare β ∧ β ^ 2 - β + 1 = 0) ∧
    (hortonM1Set (ZMod 59)).Nonempty ∧
    (hortonM2Set (ZMod 59)).Nonempty ∧
    (hortonM3Set (ZMod 59)).Nonempty :=
  ⟨exists_nonSquare_sq_sub_add_one_eq_zero (by rw [ZMod.card]) (by rw [ZMod.card]),
    not_exists_nonSquare_sq_sub_add_one_eq_zero_of_card_mod_twelve_eq_one (by rw [ZMod.card]),
    hortonM1Set_nonempty (by rw [ZMod.card]) (by rw [ZMod.card]) (by rw [ZMod.card]),
    hortonM2Set_nonempty (by rw [ZMod.card]) (by rw [ZMod.card]) (by rw [ZMod.card]),
    hortonM3Set_nonempty (by rw [ZMod.card]) (by rw [ZMod.card]) (by rw [ZMod.card])⟩

end NonVacuity

end Papers.arxiv_2108_01209

end
