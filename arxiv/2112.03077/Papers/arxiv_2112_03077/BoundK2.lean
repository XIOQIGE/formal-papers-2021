module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hajime Kaneko and Thomas Stoll, "Products of integers with few nonzero digits", arXiv:2112.03077,
https://arxiv.org/abs/2112.03077. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_03077.BinaryCarry

import Mathlib.Algebra.BigOperators.Fin

/-!
# Upper Bound for Odd Binary Products of Hamming Weight Two (`arXiv:2112.03077`)

This module formalizes Section 3, Theorem 1, and the Section 1
square-case remark (`L122`) of Hajime Kaneko and Thomas Stoll's *Products of integers with few
nonzero digits* (`main.tex`, `arXiv:2112.03077`).

## Main declarations

* Off-origin index set and product-expansion identities:
  `NumberTheory.FewNonzeroDigits.offOriginFin`, `NumberTheory.FewNonzeroDigits.offOriginFin_def`,
  `NumberTheory.FewNonzeroDigits.mem_offOriginFin`,
  `NumberTheory.FewNonzeroDigits.offOriginFin_eq_erase_mk`,
  `NumberTheory.FewNonzeroDigits.offOriginFin_eq_erase`,
  `NumberTheory.FewNonzeroDigits.card_offOriginFin`,
  `NumberTheory.FewNonzeroDigits.popcount_sub_one_of_odd`,
  `NumberTheory.FewNonzeroDigits.eq_two_pow_add_one_of_odd_of_popcount_eq_two`,
  `NumberTheory.FewNonzeroDigits.mul_eq_one_add_sum_offOriginFin`,
  `NumberTheory.FewNonzeroDigits.mul_sub_one_eq_sum_offOriginFin`,
  `NumberTheory.FewNonzeroDigits.popcount_sum_offOriginFin_eq_one`.
* Exponent matching, carry bounds, and Theorem 1:
  `NumberTheory.FewNonzeroDigits.bitExp_one_eq_of_popcount_mul_eq_two`,
  `NumberTheory.FewNonzeroDigits.bitExp_last_sum_sub_bitExp_one_bounds`,
  `NumberTheory.FewNonzeroDigits.bitExp_last_sum_sub_two_bitExp_one_bounds`,
  `NumberTheory.FewNonzeroDigits.bitExp_one_le_of_popcount_mul_eq_two`,
  `NumberTheory.FewNonzeroDigits.bitExp_last_add_bitExp_last_le_of_popcount_mul_eq_two`,
  `NumberTheory.FewNonzeroDigits.popcount_mul_eq_two_lt`.
* Section 1 square-case characterization (`L122`) and non-vacuity witnesses:
  `NumberTheory.FewNonzeroDigits.eq_three_of_odd_of_popcount_sq_eq_two`,
  `NumberTheory.FewNonzeroDigits.popcount_mul_eq_two_witness_three_three`,
  `NumberTheory.FewNonzeroDigits.popcount_mul_eq_two_witness_three_eleven`.

## Source correspondence

* `main.tex` (`arXiv:2112.03077`):
  * Section 1 (`L122`, $s(a^2)=2 \implies a=3$) — `eq_three_of_odd_of_popcount_sq_eq_two`
  * Section 2, Theorem (L140–146) — `popcount_mul_eq_two_lt`
  * Section 3, product expansion of $a b - 1$ over $\Lambda$ (L205–214) —
    `offOriginFin`, `offOriginFin_eq_erase`, `card_offOriginFin`,
    `eq_two_pow_add_one_of_odd_of_popcount_eq_two`, `mul_eq_one_add_sum_offOriginFin`,
    `mul_sub_one_eq_sum_offOriginFin`, `popcount_sum_offOriginFin_eq_one`
  * Section 3, $a_1 = b_1$ (L209) — `bitExp_one_eq_of_popcount_mul_eq_two`
  * Section 3, Eq. (L217–219) —
    `bitExp_last_sum_sub_bitExp_one_bounds`
  * Section 3, Eq. (L221–223) —
    `bitExp_last_sum_sub_two_bitExp_one_bounds`
  * Section 3, intermediate bounds and conclusion (L224–241) —
    `bitExp_one_le_of_popcount_mul_eq_two`, `bitExp_last_add_bitExp_last_le_of_popcount_mul_eq_two`,
    `popcount_mul_eq_two_lt`

## Formalization Notes

None.
-/

public section

namespace NumberTheory.FewNonzeroDigits

/-! ### Off-origin index set and binary product expansion -/

/-- The off-origin index set `{(i, j) ∈ Fin ℓ × Fin m | (i, j) ≠ (0, 0)}`. -/
def offOriginFin (ℓ m : ℕ) : Finset (Fin ℓ × Fin m) :=
  ((Finset.univ : Finset (Fin ℓ)) ×ˢ (Finset.univ : Finset (Fin m))).filter
    fun p ↦ p.1.1 ≠ 0 ∨ p.2.1 ≠ 0

/-- Definitional expansion of `offOriginFin`. -/
theorem offOriginFin_def (ℓ m : ℕ) :
    offOriginFin ℓ m =
      ((Finset.univ : Finset (Fin ℓ)) ×ˢ (Finset.univ : Finset (Fin m))).filter
        fun p ↦ p.1.1 ≠ 0 ∨ p.2.1 ≠ 0 := by
  rfl

/-- Membership characterization for `offOriginFin`. -/
@[simp, grind =]
theorem mem_offOriginFin {ℓ m : ℕ} {p : Fin ℓ × Fin m} :
    p ∈ offOriginFin ℓ m ↔ p.1.1 ≠ 0 ∨ p.2.1 ≠ 0 := by
  simp [offOriginFin_def]

/-- For positive `ℓ` and `m`, `offOriginFin ℓ m` equals the complement of `(⟨0, hℓ⟩, ⟨0, hm⟩)` in
`(Finset.univ : Finset (Fin ℓ)) ×ˢ (Finset.univ : Finset (Fin m))`. -/
theorem offOriginFin_eq_erase_mk {ℓ m : ℕ} (hℓ : 0 < ℓ) (hm : 0 < m) :
    offOriginFin ℓ m =
      ((Finset.univ : Finset (Fin ℓ)) ×ˢ (Finset.univ : Finset (Fin m))).erase
        (⟨0, hℓ⟩, ⟨0, hm⟩) := by
  ext ⟨i, j⟩
  simp only [mem_offOriginFin, Finset.mem_erase, Finset.mem_product, Finset.mem_univ, and_self,
    and_true, ne_eq, Prod.mk.injEq, Fin.ext_iff]
  tauto

/-- When `[NeZero ℓ]` and `[NeZero m]`, `offOriginFin ℓ m` equals
`((Finset.univ : Finset (Fin ℓ)) ×ˢ (Finset.univ : Finset (Fin m))).erase (0, 0)`. -/
theorem offOriginFin_eq_erase (ℓ m : ℕ) [NeZero ℓ] [NeZero m] :
    offOriginFin ℓ m =
      ((Finset.univ : Finset (Fin ℓ)) ×ˢ (Finset.univ : Finset (Fin m))).erase (0, 0) := by
  ext ⟨i, j⟩
  simp only [mem_offOriginFin, Finset.mem_erase, Finset.mem_product, Finset.mem_univ, and_self,
    and_true, ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]
  tauto

/-- For positive `ℓ` and `m`, the cardinality of `offOriginFin ℓ m` is `ℓ * m - 1`. -/
theorem card_offOriginFin {ℓ m : ℕ} (hℓ : 0 < ℓ) (hm : 0 < m) :
    (offOriginFin ℓ m).card = ℓ * m - 1 := by
  rw [offOriginFin_eq_erase_mk hℓ hm,
    Finset.card_erase_of_mem (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩),
    Finset.card_product, Finset.card_fin, Finset.card_fin]

/-- For an odd natural number `n`, subtracting `1` reduces its binary Hamming weight by `1`. -/
theorem popcount_sub_one_of_odd {n : ℕ} (hn : Odd n) : (n - 1).popcount + 1 = n.popcount := by
  obtain ⟨k, rfl⟩ := hn
  rw [Nat.add_sub_cancel, Nat.popcount_two_mul, Nat.popcount_two_mul_add_one]

/-- Every odd natural number `n` with `n.popcount = 2` equals `2 ^ x + 1` for some `0 < x`. -/
theorem eq_two_pow_add_one_of_odd_of_popcount_eq_two {n : ℕ} (hn : Odd n)
    (hpop : n.popcount = 2) : ∃ x : ℕ, 0 < x ∧ n = 2 ^ x + 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [Nat.popcount_two_mul_add_one] at hpop
  have hk : k.popcount = 1 := by omega
  obtain ⟨j, rfl⟩ := Nat.popcount_eq_one_iff.mp hk
  refine ⟨j + 1, Nat.succ_pos j, ?_⟩
  rw [pow_succ']

/-- Binary product expansion of `a * b` for odd `a, b` around the origin term `1`. -/
theorem mul_eq_one_add_sum_offOriginFin {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    a * b = 1 +
      ∑ p ∈ offOriginFin a.popcount b.popcount, 2 ^ (bitExp a p.1 + bitExp b p.2) := by
  have ha0 : 0 < a.popcount := Nat.popcount_pos_iff.mpr ha.pos
  have hb0 : 0 < b.popcount := Nat.popcount_pos_iff.mpr hb.pos
  have hmul : a * b =
      ∑ p ∈ (Finset.univ : Finset (Fin a.popcount)) ×ˢ (Finset.univ : Finset (Fin b.popcount)),
        2 ^ (bitExp a p.1 + bitExp b p.2) := by
    calc
      a * b = (∑ i : Fin a.popcount, 2 ^ bitExp a i) *
          (∑ j : Fin b.popcount, 2 ^ bitExp b j) := by
            rw [sum_two_pow_bitExp a, sum_two_pow_bitExp b]
      _ = ∑ i : Fin a.popcount, ∑ j : Fin b.popcount, 2 ^ (bitExp a i + bitExp b j) := by
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_add]
      _ = ∑ p ∈ (Finset.univ : Finset (Fin a.popcount)) ×ˢ
            (Finset.univ : Finset (Fin b.popcount)),
          2 ^ (bitExp a p.1 + bitExp b p.2) := by
            rw [← Finset.sum_product']
  let z : Fin a.popcount × Fin b.popcount := (⟨0, ha0⟩, ⟨0, hb0⟩)
  have hz : 2 ^ (bitExp a z.1 + bitExp b z.2) = 1 := by
    simp only [z, bitExp_zero_of_odd ha, bitExp_zero_of_odd hb, add_zero, pow_zero]
  have hzmem : z ∈ (Finset.univ : Finset (Fin a.popcount)) ×ˢ
      (Finset.univ : Finset (Fin b.popcount)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  rw [hmul, ← Finset.add_sum_erase _ _ hzmem, hz, ← offOriginFin_eq_erase_mk ha0 hb0]

/-- Expansion of `a * b - 1` into the off-origin sum
`∑ p ∈ offOriginFin a.popcount b.popcount, 2 ^ (bitExp a p.1 + bitExp b p.2)` for odd `a, b`. -/
theorem mul_sub_one_eq_sum_offOriginFin {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    a * b - 1 =
      ∑ p ∈ offOriginFin a.popcount b.popcount, 2 ^ (bitExp a p.1 + bitExp b p.2) := by
  have h := mul_eq_one_add_sum_offOriginFin ha hb
  omega

/-- If `a` and `b` are odd and `(a * b).popcount = 2`, then the off-origin sum of `a * b - 1` has
binary Hamming weight `1`. -/
theorem popcount_sum_offOriginFin_eq_one {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (hab : (a * b).popcount = 2) :
    (∑ p ∈ offOriginFin a.popcount b.popcount,
      2 ^ (bitExp a p.1 + bitExp b p.2)).popcount = 1 := by
  rw [← mul_sub_one_eq_sum_offOriginFin ha hb]
  have hpop := popcount_sub_one_of_odd (ha.mul hb)
  omega

/-! ### Exponent matching, carry bounds, and Theorem `k = 2` -/

private lemma not_bitExp_one_lt_of_popcount_mul_eq_two {a b : ℕ} (ha_odd : Odd a)
    (hb_odd : Odd b) (ha2 : 2 ≤ a.popcount) (hb2 : 2 ≤ b.popcount)
    (hab : (a * b).popcount = 2) :
    ¬ bitExp a ⟨1, by omega⟩ < bitExp b ⟨1, by omega⟩ := by
  intro hlt
  set Λ := offOriginFin a.popcount b.popcount
  let c : Fin a.popcount × Fin b.popcount → ℕ := fun p ↦ bitExp a p.1 + bitExp b p.2
  have ha0 : 0 < a.popcount := by omega
  have hb0 : 0 < b.popcount := by omega
  have hcard : 2 ≤ Λ.card := by
    rw [card_offOriginFin ha0 hb0]
    have h4 : 4 ≤ a.popcount * b.popcount := Nat.mul_le_mul ha2 hb2
    omega
  have hsum : (∑ p ∈ Λ, 2 ^ c p).popcount = 1 :=
    popcount_sum_offOriginFin_eq_one ha_odd hb_odd hab
  let p₁ : Fin a.popcount × Fin b.popcount := (⟨1, by omega⟩, ⟨0, hb0⟩)
  have hp₁ : p₁ ∈ Λ := by
    rw [mem_offOriginFin]
    exact Or.inl Nat.one_ne_zero
  have hcp₁ : c p₁ = bitExp a ⟨1, by omega⟩ := by
    simp only [c, p₁, bitExp_zero_of_odd hb_odd, add_zero]
  have hlt_other : ∀ p ∈ Λ, p ≠ p₁ → c p₁ < c p := by
    intro ⟨i, j⟩ hp hne
    rw [mem_offOriginFin] at hp
    by_cases hj : j.1 = 0
    · have hi0 : i.1 ≠ 0 := by
        rcases hp with h | h
        · exact h
        · exact absurd hj h
      have hi_ne1 : i.1 ≠ 1 := by
        intro hi1
        apply hne
        ext <;> simp [p₁, hi1, hj]
      have h1i : (⟨1, by omega⟩ : Fin a.popcount) < i := by
        change 1 < i.1
        omega
      have hbi : bitExp a ⟨1, by omega⟩ < bitExp a i := bitExp_strictMono a h1i
      rw [hcp₁]
      change bitExp a ⟨1, by omega⟩ < bitExp a i + bitExp b j
      omega
    · have h1j : (⟨1, by omega⟩ : Fin b.popcount) ≤ j := by
        change 1 ≤ j.1
        omega
      have hbj : bitExp b ⟨1, by omega⟩ ≤ bitExp b j := bitExp_mono b h1j
      rw [hcp₁]
      change bitExp a ⟨1, by omega⟩ < bitExp a i + bitExp b j
      omega
  have hmin : ∀ p ∈ Λ, c p₁ ≤ c p := by
    intro p hp
    by_cases hpeq : p = p₁
    · rw [hpeq]
    · exact (hlt_other p hp hpeq).le
  obtain ⟨p', hp', hp'ne, hcp'⟩ :=
    exists_ne_eq_of_isMin_popcount_sum_two_pow_eq_one c hcard hsum hp₁ hmin
  have hlt' := hlt_other p' hp' hp'ne
  omega

/-- If `a` and `b` are odd with `2 ≤ a.popcount`, `2 ≤ b.popcount`, and `(a * b).popcount = 2`,
then their smallest nonzero `1`-bit exponents agree: `bitExp a ⟨1, _⟩ = bitExp b ⟨1, _⟩`. -/
theorem bitExp_one_eq_of_popcount_mul_eq_two {a b : ℕ} (ha_odd : Odd a) (hb_odd : Odd b)
    (ha2 : 2 ≤ a.popcount) (hb2 : 2 ≤ b.popcount) (hab : (a * b).popcount = 2) :
    bitExp a ⟨1, by omega⟩ = bitExp b ⟨1, by omega⟩ := by
  have h1 := not_bitExp_one_lt_of_popcount_mul_eq_two ha_odd hb_odd ha2 hb2 hab
  have hab' : (b * a).popcount = 2 := by rwa [mul_comm]
  have h2 := not_bitExp_one_lt_of_popcount_mul_eq_two hb_odd ha_odd hb2 ha2 hab'
  omega

private lemma bitExp_sum_le_add_sub_three {a b : ℕ} (ha_odd : Odd a) (hb_odd : Odd b)
    (ha2 : 2 ≤ a.popcount) (hb2 : 2 ≤ b.popcount) (hab : (a * b).popcount = 2)
    {p q : Fin a.popcount × Fin b.popcount}
    (hp : p ∈ offOriginFin a.popcount b.popcount)
    (hq : q ∈ offOriginFin a.popcount b.popcount) :
    bitExp a p.1 + bitExp b p.2 ≤
      bitExp a q.1 + bitExp b q.2 + (a.popcount * b.popcount - 3) := by
  have ha0 : 0 < a.popcount := by omega
  have hb0 : 0 < b.popcount := by omega
  have hcard_eq : (offOriginFin a.popcount b.popcount).card = a.popcount * b.popcount - 1 :=
    card_offOriginFin ha0 hb0
  have h4 : 4 ≤ a.popcount * b.popcount := Nat.mul_le_mul ha2 hb2
  have hcard : 2 ≤ (offOriginFin a.popcount b.popcount).card := by omega
  have hsum := popcount_sum_offOriginFin_eq_one ha_odd hb_odd hab
  have hle := le_add_card_sub_two_of_popcount_sum_two_pow_eq_one
    (fun r : Fin a.popcount × Fin b.popcount ↦ bitExp a r.1 + bitExp b r.2) hsum hp hq hcard
  rw [hcard_eq] at hle
  omega

/-- Bounds relating the highest exponent sum `bitExp a last + bitExp b last` and the first
nonzero bit exponent `bitExp a ⟨1, _⟩` when `a, b` are odd with `2 ≤ a.popcount`,
`2 ≤ b.popcount`, and `(a * b).popcount = 2`. -/
theorem bitExp_last_sum_sub_bitExp_one_bounds {a b : ℕ} (ha_odd : Odd a) (hb_odd : Odd b)
    (ha2 : 2 ≤ a.popcount) (hb2 : 2 ≤ b.popcount) (hab : (a * b).popcount = 2) :
    bitExp a ⟨1, by omega⟩ <
        bitExp a ⟨a.popcount - 1, by omega⟩ + bitExp b ⟨b.popcount - 1, by omega⟩ ∧
      bitExp a ⟨a.popcount - 1, by omega⟩ + bitExp b ⟨b.popcount - 1, by omega⟩ ≤
        bitExp a ⟨1, by omega⟩ + (a.popcount * b.popcount - 3) := by
  have hb0 : 0 < b.popcount := by omega
  let pTop : Fin a.popcount × Fin b.popcount :=
    (⟨a.popcount - 1, by omega⟩, ⟨b.popcount - 1, by omega⟩)
  let pOne : Fin a.popcount × Fin b.popcount := (⟨1, by omega⟩, ⟨0, hb0⟩)
  have hpTop : pTop ∈ offOriginFin a.popcount b.popcount := by
    rw [mem_offOriginFin]
    exact Or.inl (by simp [pTop]; omega)
  have hpOne : pOne ∈ offOriginFin a.popcount b.popcount := by
    rw [mem_offOriginFin]
    exact Or.inl Nat.one_ne_zero
  have hupper := bitExp_sum_le_add_sub_three ha_odd hb_odd ha2 hb2 hab hpTop hpOne
  simp only [pTop, pOne, bitExp_zero_of_odd hb_odd, add_zero] at hupper
  have ha_le : bitExp a ⟨1, by omega⟩ ≤ bitExp a ⟨a.popcount - 1, by omega⟩ :=
    bitExp_mono a (show (⟨1, by omega⟩ : Fin a.popcount) ≤ ⟨a.popcount - 1, by omega⟩ by
      change 1 ≤ a.popcount - 1; omega)
  have hb_pos : 0 < bitExp b ⟨b.popcount - 1, by omega⟩ :=
    bitExp_pos_of_odd_of_pos hb_odd ⟨b.popcount - 1, by omega⟩ (by simp; omega)
  exact ⟨by omega, hupper⟩

/-- Bounds relating the highest exponent sum `bitExp a last + bitExp b last` and
`2 * bitExp a ⟨1, _⟩` when `a, b` are odd with `2 ≤ a.popcount`, `2 ≤ b.popcount`, and
`(a * b).popcount = 2`. -/
theorem bitExp_last_sum_sub_two_bitExp_one_bounds {a b : ℕ} (ha_odd : Odd a) (hb_odd : Odd b)
    (ha2 : 2 ≤ a.popcount) (hb2 : 2 ≤ b.popcount) (hab : (a * b).popcount = 2) :
    2 * bitExp a ⟨1, by omega⟩ ≤
        bitExp a ⟨a.popcount - 1, by omega⟩ + bitExp b ⟨b.popcount - 1, by omega⟩ ∧
      bitExp a ⟨a.popcount - 1, by omega⟩ + bitExp b ⟨b.popcount - 1, by omega⟩ ≤
        2 * bitExp a ⟨1, by omega⟩ + (a.popcount * b.popcount - 3) := by
  let pTop : Fin a.popcount × Fin b.popcount :=
    (⟨a.popcount - 1, by omega⟩, ⟨b.popcount - 1, by omega⟩)
  let pPair : Fin a.popcount × Fin b.popcount := (⟨1, by omega⟩, ⟨1, by omega⟩)
  have hpTop : pTop ∈ offOriginFin a.popcount b.popcount := by
    rw [mem_offOriginFin]
    exact Or.inl (by simp [pTop]; omega)
  have hpPair : pPair ∈ offOriginFin a.popcount b.popcount := by
    rw [mem_offOriginFin]
    exact Or.inl Nat.one_ne_zero
  have hupper := bitExp_sum_le_add_sub_three ha_odd hb_odd ha2 hb2 hab hpTop hpPair
  have heq := bitExp_one_eq_of_popcount_mul_eq_two ha_odd hb_odd ha2 hb2 hab
  simp only [pTop, pPair, ← heq] at hupper
  have ha_le : bitExp a ⟨1, by omega⟩ ≤ bitExp a ⟨a.popcount - 1, by omega⟩ :=
    bitExp_mono a (show (⟨1, by omega⟩ : Fin a.popcount) ≤ ⟨a.popcount - 1, by omega⟩ by
      change 1 ≤ a.popcount - 1; omega)
  have hb_le : bitExp b ⟨1, by omega⟩ ≤ bitExp b ⟨b.popcount - 1, by omega⟩ :=
    bitExp_mono b (show (⟨1, by omega⟩ : Fin b.popcount) ≤ ⟨b.popcount - 1, by omega⟩ by
      change 1 ≤ b.popcount - 1; omega)
  exact ⟨by omega, by omega⟩

/-- Upper bound `bitExp a ⟨1, _⟩ ≤ a.popcount * b.popcount - 3` for odd `a, b` with
`2 ≤ a.popcount`, `2 ≤ b.popcount`, and `(a * b).popcount = 2`. -/
theorem bitExp_one_le_of_popcount_mul_eq_two {a b : ℕ} (ha_odd : Odd a) (hb_odd : Odd b)
    (ha2 : 2 ≤ a.popcount) (hb2 : 2 ≤ b.popcount) (hab : (a * b).popcount = 2) :
    bitExp a ⟨1, by omega⟩ ≤ a.popcount * b.popcount - 3 := by
  have h21 := (bitExp_last_sum_sub_bitExp_one_bounds ha_odd hb_odd ha2 hb2 hab).2
  have h22 := (bitExp_last_sum_sub_two_bitExp_one_bounds ha_odd hb_odd ha2 hb2 hab).1
  omega

/-- Upper bound `bitExp a last + bitExp b last ≤ 2 * a.popcount * b.popcount - 6` for odd `a, b`
with `2 ≤ a.popcount`, `2 ≤ b.popcount`, and `(a * b).popcount = 2`. -/
theorem bitExp_last_add_bitExp_last_le_of_popcount_mul_eq_two {a b : ℕ} (ha_odd : Odd a)
    (hb_odd : Odd b) (ha2 : 2 ≤ a.popcount) (hb2 : 2 ≤ b.popcount) (hab : (a * b).popcount = 2) :
    bitExp a ⟨a.popcount - 1, by omega⟩ + bitExp b ⟨b.popcount - 1, by omega⟩ ≤
      2 * a.popcount * b.popcount - 6 := by
  have h21 := (bitExp_last_sum_sub_bitExp_one_bounds ha_odd hb_odd ha2 hb2 hab).2
  have ha1 := bitExp_one_le_of_popcount_mul_eq_two ha_odd hb_odd ha2 hb2 hab
  have h4 : 4 ≤ a.popcount * b.popcount := Nat.mul_le_mul ha2 hb2
  have hmul : 2 * a.popcount * b.popcount = 2 * (a.popcount * b.popcount) := mul_assoc 2 _ _
  omega

/-- If `ℓ, m ≥ 2` and `a, b` are odd natural numbers with `a.popcount = ℓ`, `b.popcount = m`, and
`(a * b).popcount = 2`, then `a * b < 2 ^ (2 * ℓ * m - 4)`. -/
theorem popcount_mul_eq_two_lt {ℓ m a b : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m)
    (ha_odd : Odd a) (hb_odd : Odd b) (ha : a.popcount = ℓ) (hb : b.popcount = m)
    (hab : (a * b).popcount = 2) :
    a * b < 2 ^ (2 * ℓ * m - 4) := by
  subst ha
  subst hb
  have ha_lt : a < 2 ^ (1 + bitExp a ⟨a.popcount - 1, by omega⟩) :=
    lt_two_pow_one_add_bitExp_last (by omega)
  have hb_lt : b < 2 ^ (1 + bitExp b ⟨b.popcount - 1, by omega⟩) :=
    lt_two_pow_one_add_bitExp_last (by omega)
  have hmul_lt : a * b <
      2 ^ (1 + bitExp a ⟨a.popcount - 1, by omega⟩) *
        2 ^ (1 + bitExp b ⟨b.popcount - 1, by omega⟩) :=
    Nat.mul_lt_mul_of_lt_of_lt ha_lt hb_lt
  have htop := bitExp_last_add_bitExp_last_le_of_popcount_mul_eq_two ha_odd hb_odd hℓ hm hab
  have h4 : 4 ≤ a.popcount * b.popcount := Nat.mul_le_mul hℓ hm
  have hmul : 2 * a.popcount * b.popcount = 2 * (a.popcount * b.popcount) := mul_assoc 2 _ _
  have hexp :
      (1 + bitExp a ⟨a.popcount - 1, by omega⟩) + (1 + bitExp b ⟨b.popcount - 1, by omega⟩) ≤
        2 * a.popcount * b.popcount - 4 := by
    omega
  calc
    a * b < 2 ^ (1 + bitExp a ⟨a.popcount - 1, by omega⟩) *
        2 ^ (1 + bitExp b ⟨b.popcount - 1, by omega⟩) := hmul_lt
    _ = 2 ^ ((1 + bitExp a ⟨a.popcount - 1, by omega⟩) +
        (1 + bitExp b ⟨b.popcount - 1, by omega⟩)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (2 * a.popcount * b.popcount - 4) := Nat.pow_le_pow_right (by omega) hexp

/-! ### Square case and non-vacuity witnesses -/

/-- The only odd natural number `a` whose square has binary Hamming weight `2` is `a = 3`. -/
theorem eq_three_of_odd_of_popcount_sq_eq_two {a : ℕ} (ha : Odd a)
    (hsq : (a * a).popcount = 2) : a = 3 := by
  obtain ⟨x, -, haa⟩ := eq_two_pow_add_one_of_odd_of_popcount_eq_two (ha.mul ha) hsq
  have hdiff : (a - 1) * (a + 1) = 2 ^ x := by
    have h1a : 1 ≤ a := ha.pos
    have h1aa : 1 ≤ a * a := (ha.mul ha).pos
    have hmul : (a - 1) * (a + 1) = a * a - 1 := by
      zify [h1a, h1aa]
      ring
    omega
  obtain ⟨u, -, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨a + 1, hdiff.symm⟩
  obtain ⟨v, -, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨a - 1, by rw [mul_comm, hdiff]⟩
  have huv : 2 ^ u + 2 = 2 ^ v := by
    have h1a : 1 ≤ a := ha.pos
    omega
  rcases (by omega : u = 0 ∨ u = 1 ∨ 2 ≤ u) with rfl | rfl | hu2
  · have hv3 : 2 ^ v = 3 := by simpa using huv.symm
    rcases (by omega : v = 0 ∨ v = 1 ∨ 2 ≤ v) with rfl | rfl | hv2
    · simp at hv3
    · simp at hv3
    · have h4 : 2 ^ 2 ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv2
      omega
  · have hv4 : 2 ^ v = 4 := by simpa using huv.symm
    omega
  · have hlt : 2 ^ u < 2 ^ v := by omega
    have huv_lt : u < v := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    have hdvd_u : 4 ∣ 2 ^ u := by
      simpa using Nat.pow_dvd_pow 2 hu2
    have hdvd_v : 4 ∣ 2 ^ v := by
      simpa using Nat.pow_dvd_pow 2 (show 2 ≤ v by omega)
    have hdvd_two : 4 ∣ 2 := by
      have hsum : 4 ∣ 2 ^ u + 2 := huv ▸ hdvd_v
      exact (Nat.dvd_add_right hdvd_u).mp hsum
    exact absurd hdvd_two (by decide)

/-- Non-vacuity witness at `(a = 3, b = 3, ℓ = 2, m = 2)` for the `s(ab) = 2` bound. -/
theorem popcount_mul_eq_two_witness_three_three :
    Odd 3 ∧ (3 : ℕ).popcount = 2 ∧ (3 * 3).popcount = 2 ∧ 3 * 3 < 2 ^ (2 * 2 * 2 - 4) := by
  have hodd : Odd 3 := ⟨1, rfl⟩
  have h3 : (3 : ℕ).popcount = 2 := by
    rw [show (3 : ℕ) = 1 + 2 ^ 1 * 1 by norm_num, popcount_add_mul_two_pow_eq (by norm_num),
      Nat.popcount_one]
  have h9 : (3 * 3).popcount = 2 := by
    rw [show (3 : ℕ) * 3 = 1 + 2 ^ 3 * 1 by norm_num, popcount_add_mul_two_pow_eq (by norm_num),
      Nat.popcount_one]
  have hlt : 3 * 3 < 2 ^ (2 * 2 * 2 - 4) :=
    popcount_mul_eq_two_lt (by omega) (by omega) hodd hodd h3 h3 h9
  exact ⟨hodd, h3, h9, hlt⟩

/-- Non-vacuity witness at `(a = 3, b = 11, ℓ = 2, m = 3)` for the `s(ab) = 2` bound. -/
theorem popcount_mul_eq_two_witness_three_eleven :
    Odd 3 ∧ Odd 11 ∧ (3 : ℕ).popcount = 2 ∧ (11 : ℕ).popcount = 3 ∧
      (3 * 11).popcount = 2 ∧ 3 * 11 < 2 ^ (2 * 2 * 3 - 4) := by
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have hodd11 : Odd 11 := ⟨5, rfl⟩
  have h3 : (3 : ℕ).popcount = 2 := by
    rw [show (3 : ℕ) = 1 + 2 ^ 1 * 1 by norm_num, popcount_add_mul_two_pow_eq (by norm_num),
      Nat.popcount_one]
  have h11 : (11 : ℕ).popcount = 3 := by
    rw [show (11 : ℕ) = 3 + 2 ^ 3 * 1 by norm_num, popcount_add_mul_two_pow_eq (by norm_num),
      h3, Nat.popcount_one]
  have h33 : (3 * 11).popcount = 2 := by
    rw [show (3 : ℕ) * 11 = 1 + 2 ^ 5 * 1 by norm_num, popcount_add_mul_two_pow_eq (by norm_num),
      Nat.popcount_one]
  have hlt : 3 * 11 < 2 ^ (2 * 2 * 3 - 4) :=
    popcount_mul_eq_two_lt (by omega) (by omega) hodd3 hodd11 h3 h11 h33
  exact ⟨hodd3, hodd11, h3, h11, h33, hlt⟩

end NumberTheory.FewNonzeroDigits
