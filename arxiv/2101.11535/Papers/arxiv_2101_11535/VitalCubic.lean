module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijing Zheng, Haibin Kan, Yanjun Li, Jie
   Peng, Deng Tang, "Constructing New APN Functions Through Relative Trace Functions",
   arXiv:2101.11535v1, https://arxiv.org/abs/2101.11535v1, DOI:
   https://doi.org/10.1109/tit.2022.3186899. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.CubicEquations

import Papers.arxiv_2101_11535.Preliminaries

/-!
# Vital Cubic Equations Without Roots over Characteristic-2 Quadratic Extensions

Formalization of Theorem 3.10 and its Appendix elimination proofs
(`arXiv:2101.11535v1`): for `Odd m`, `Nat.card E = 2 ^ (2 * m)`, `x ≠ 0, 1`, and
`¬ IsCube (x + x ^ 2)`, the cubic polynomial `A * y ^ 3 + B * y ^ 2 + B ^ (2 ^ m) * y + A ^ (2 ^ m)`
has no roots in `E` for both parameter pairs `(vitalAOne m x, vitalBOne x)` and
`(vitalATwo m x, vitalBTwo x)`, together with a non-vacuity witness on `GaloisField 2 6`.

## Main declarations

- `vitalAOne`, `vitalAOne_def`, `vitalAOne_apply`, `vitalAOne_ne_zero`
- `vitalBOne`, `vitalBOne_def`, `vitalBOne_apply`
- `vitalATwo`, `vitalATwo_def`, `vitalATwo_apply`, `vitalATwo_ne_zero`
- `vitalBTwo`, `vitalBTwo_def`, `vitalBTwo_apply`
- `vital_no_roots_1`, `vital_no_roots_2`, `vital_no_roots`
- `exists_vital_nonCube_galoisField_two_six`

## Source correspondence

- `main.tex` (`arXiv:2101.11535v1`):
  - Section 3.2, Theorem 3.10 and equation `(12)` (lines 590–613): `vitalAOne`, `vitalBOne`,
    `vitalATwo`, `vitalBTwo`, `vital_no_roots_1`, `vital_no_roots_2`, `vital_no_roots`.
  - Appendix, Sections A.1 and A.2 (lines 914–1105): elimination proofs of `vital_no_roots_1`
    and `vital_no_roots_2` via `Williams.roots_X_pow_three_add_X_add_C_eq_zero_iff_of_natCard`.
-/

public section

namespace Papers.arxiv_2101_11535

open Polynomial FiniteField

private lemma pos_of_card_two_pow_two_mul {E : Type*} [Field E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) : 0 < m := by
  have hfin : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have hlt : 1 < Nat.card E := Finite.one_lt_card; rw [hE] at hlt
  by_contra hm0; rw [Nat.eq_zero_of_not_pos hm0, mul_zero, pow_zero] at hlt; omega

private lemma pow_two_pow_sq_eq_self {E : Type*} [Field E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (x : E) : (x ^ (2 ^ m)) ^ (2 ^ m) = x := by
  rw [← pow_mul, ← pow_add, ← two_mul, pow_two_pow_mul_two_eq_self hE]

private lemma add_pow_two_pow {R : Type*} [CommSemiring R] [CharP R 2] (a : ℕ) (x y : R) :
    (x + y) ^ (2 ^ a) = x ^ (2 ^ a) + y ^ (2 ^ a) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, CharTwo.add_sq]

private lemma not_mem_subFieldHalf_of_add_sq_not_cube {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {x : E}
    (hc : ¬ IsCube (x + x ^ 2)) : x ∉ subFieldHalf E m := fun hx ↦
  hc (isCube_of_mem_subFieldHalf hodd hE
    ((subFieldHalf E m).add_mem hx (by rw [pow_two]; exact (subFieldHalf E m).mul_mem hx hx)))

private lemma add_sq_ne_zero_of_ne {E : Type*} [Field E] [CharP E 2] {x : E}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) : x + x ^ 2 ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp (by linear_combination h : x * (x + 1) = 0) with rfl | h1
  · exact hx0 rfl
  · exact hx1 (CharTwo.add_eq_zero.mp h1)

section VitalCubic

/-- First-case cubic coefficient `A₁(x) = (c ^ 2 / c ^ (2 * 2 ^ m)) * (h + c + c ^ 2)`. -/
@[expose]
def vitalAOne {E : Type*} [Field E] (m : ℕ) (x : E) : E :=
  (x + x ^ 2) ^ 2 / (x + x ^ 2) ^ (2 * 2 ^ m) *
    ((x + x ^ (2 ^ m)) + (x + x ^ 2) + (x + x ^ 2) ^ 2)
/-- Function-level unfolding of `vitalAOne`. -/
theorem vitalAOne_def {E : Type*} [Field E] (m : ℕ) :
    (vitalAOne m : E → E) = fun x ↦ (x + x ^ 2) ^ 2 / (x + x ^ 2) ^ (2 * 2 ^ m) *
      ((x + x ^ (2 ^ m)) + (x + x ^ 2) + (x + x ^ 2) ^ 2) := rfl
/-- Pointwise evaluation of `vitalAOne`. -/
@[simp, grind =] theorem vitalAOne_apply {E : Type*} [Field E] (m : ℕ) (x : E) :
    vitalAOne m x = (x + x ^ 2) ^ 2 / (x + x ^ 2) ^ (2 * 2 ^ m) *
      ((x + x ^ (2 ^ m)) + (x + x ^ 2) + (x + x ^ 2) ^ 2) := rfl

/-- First-case quadratic coefficient `B₁(x) = c + c ^ 2` where `c = x + x ^ 2`. -/
@[expose]
def vitalBOne {E : Type*} [CommRing E] (x : E) : E := (x + x ^ 2) + (x + x ^ 2) ^ 2
/-- Function-level unfolding of `vitalBOne`. -/
theorem vitalBOne_def {E : Type*} [CommRing E] :
    (vitalBOne : E → E) = fun x ↦ (x + x ^ 2) + (x + x ^ 2) ^ 2 := rfl
/-- Pointwise evaluation of `vitalBOne`. -/
@[simp, grind =] theorem vitalBOne_apply {E : Type*} [CommRing E] (x : E) :
    vitalBOne x = (x + x ^ 2) + (x + x ^ 2) ^ 2 := rfl

/-- Second-case cubic coefficient `A₂(x) = (h + c + c ^ 2) / c ^ (2 ^ m)`. -/
@[expose]
def vitalATwo {E : Type*} [Field E] (m : ℕ) (x : E) : E :=
  ((x + x ^ (2 ^ m)) + (x + x ^ 2) + (x + x ^ 2) ^ 2) / (x + x ^ 2) ^ (2 ^ m)
/-- Function-level unfolding of `vitalATwo`. -/
theorem vitalATwo_def {E : Type*} [Field E] (m : ℕ) :
    (vitalATwo m : E → E) = fun x ↦
      ((x + x ^ (2 ^ m)) + (x + x ^ 2) + (x + x ^ 2) ^ 2) / (x + x ^ 2) ^ (2 ^ m) := rfl
/-- Pointwise evaluation of `vitalATwo`. -/
@[simp, grind =] theorem vitalATwo_apply {E : Type*} [Field E] (m : ℕ) (x : E) :
    vitalATwo m x =
      ((x + x ^ (2 ^ m)) + (x + x ^ 2) + (x + x ^ 2) ^ 2) / (x + x ^ 2) ^ (2 ^ m) := rfl

/-- Second-case quadratic coefficient `B₂(x) = 1 + c` where `c = x + x ^ 2`. -/
@[expose]
def vitalBTwo {E : Type*} [CommRing E] (x : E) : E := 1 + (x + x ^ 2)
/-- Function-level unfolding of `vitalBTwo`. -/
theorem vitalBTwo_def {E : Type*} [CommRing E] :
    (vitalBTwo : E → E) = fun x ↦ 1 + (x + x ^ 2) := rfl
/-- Pointwise evaluation of `vitalBTwo`. -/
@[simp, grind =] theorem vitalBTwo_apply {E : Type*} [CommRing E] (x : E) :
    vitalBTwo x = 1 + (x + x ^ 2) := rfl

private lemma vitalAOne_eq_of_charTwo {E : Type*} [Field E] [CharP E 2] (m : ℕ) (x : E) :
    vitalAOne m x = (x + x ^ 2) ^ 2 / ((x + x ^ 2) ^ (2 ^ m)) ^ 2 * (x ^ (2 ^ m) + x ^ 4) := by
  rw [vitalAOne_apply, CharTwo.add_sq, mul_comm 2 (2 ^ m), pow_mul]; grind

private lemma vitalAOne_pow_eq {E : Type*} [Field E] [CharP E 2] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (x : E) :
    (vitalAOne m x) ^ (2 ^ m) =
      ((x + x ^ 2) ^ (2 ^ m)) ^ 2 / (x + x ^ 2) ^ 2 * (x + (x ^ (2 ^ m)) ^ 4) := by
  rw [vitalAOne_eq_of_charTwo, mul_pow, div_pow,
    show ((x + x ^ 2) ^ 2) ^ (2 ^ m) = ((x + x ^ 2) ^ (2 ^ m)) ^ 2 by
      rw [← pow_mul, mul_comm 2 (2 ^ m), pow_mul],
    show (((x + x ^ 2) ^ (2 ^ m)) ^ 2) ^ (2 ^ m) = (x + x ^ 2) ^ 2 by
      rw [← pow_mul, mul_comm 2 (2 ^ m), pow_mul, pow_two_pow_sq_eq_self hE],
    show (x ^ (2 ^ m) + x ^ 4) ^ (2 ^ m) = x + (x ^ (2 ^ m)) ^ 4 by
      rw [add_pow_two_pow, pow_two_pow_sq_eq_self hE, ← pow_mul, mul_comm 4 (2 ^ m), pow_mul]]

private lemma vitalATwo_eq_of_charTwo {E : Type*} [Field E] [CharP E 2] (m : ℕ) (x : E) :
    vitalATwo m x = (x ^ (2 ^ m) + x ^ 4) / (x + x ^ 2) ^ (2 ^ m) := by
  rw [vitalATwo_apply, CharTwo.add_sq]; grind

private lemma vitalATwo_pow_eq {E : Type*} [Field E] [CharP E 2] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (x : E) :
    (vitalATwo m x) ^ (2 ^ m) = (x + (x ^ (2 ^ m)) ^ 4) / (x + x ^ 2) := by
  rw [vitalATwo_eq_of_charTwo, div_pow, add_pow_two_pow, pow_two_pow_sq_eq_self hE,
    pow_two_pow_sq_eq_self hE,
    show (x ^ 4) ^ (2 ^ m) = (x ^ (2 ^ m)) ^ 4 by rw [← pow_mul, mul_comm 4 (2 ^ m), pow_mul]]

private lemma vital_denom_ne_zero {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {x : E}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hc : ¬ IsCube (x + x ^ 2)) :
    (x + x ^ (2 ^ m)) + (x + x ^ 2) + (x + x ^ 2) ^ 2 ≠ 0 := by
  have hfin : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hfinK : Finite (subFieldHalf E m) := Subtype.finite
  have hquad : Algebra.IsQuadraticExtension (subFieldHalf E m) E :=
    isQuadraticExtension_subFieldHalf hE
  have hsum : (x + x ^ (2 ^ m)) + (x + x ^ 2) + (x + x ^ 2) ^ 2 = x ^ (2 ^ m) + x ^ 4 := by
    rw [CharTwo.add_sq]; grind
  intro h0; rw [hsum] at h0
  have hdiv : (x ^ Nat.card (subFieldHalf E m) + x ^ 4) / (x + x ^ 2) ∈
      Set.range (algebraMap (subFieldHalf E m) E) := by
    rw [natCard_subFieldHalf hE, h0, zero_div]; exact ⟨0, map_zero _⟩
  exact hc (bhk_isCube_add_sq_of_div_mem (subFieldHalf E m)
    (natCard_subFieldHalf hE) hodd hx0 hx1 hdiv)

/-- Nonvanishing of `vitalAOne m x` when `Odd m`, `Nat.card E = 2 ^ (2 * m)`, `x ≠ 0, 1`, and
`¬ IsCube (x + x ^ 2)`. -/
theorem vitalAOne_ne_zero {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {x : E}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hc : ¬ IsCube (x + x ^ 2)) : vitalAOne m x ≠ 0 := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hc0 : x + x ^ 2 ≠ 0 := add_sq_ne_zero_of_ne hx0 hx1; rw [vitalAOne_apply]
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ hc0) (pow_ne_zero _ hc0))
    (vital_denom_ne_zero hodd hE hx0 hx1 hc)

/-- Nonvanishing of `vitalATwo m x` when `Odd m`, `Nat.card E = 2 ^ (2 * m)`, `x ≠ 0, 1`, and
`¬ IsCube (x + x ^ 2)`. -/
theorem vitalATwo_ne_zero {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {x : E}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hc : ¬ IsCube (x + x ^ 2)) : vitalATwo m x ≠ 0 := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  rw [vitalATwo_apply]
  exact div_ne_zero (vital_denom_ne_zero hodd hE hx0 hx1 hc)
    (pow_ne_zero _ (add_sq_ne_zero_of_ne hx0 hx1))

private lemma mul_pow_add_sq_ne_zero {E : Type*} [Field E] [CharP E 2] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) {A B : E} (hB : B ≠ 0)
    (hAB : A ^ (2 ^ m + 1) + B ^ (2 ^ m + 1) ≠ 0) : A * B ^ (2 ^ m) + B ^ 2 ≠ 0 := by
  intro h0; have h1 : A * B ^ (2 ^ m) = B ^ 2 := CharTwo.add_eq_zero.mp h0
  have h2 : A ^ (2 ^ m) * B = B ^ (2 * 2 ^ m) := by
    have hp := congrArg (fun t : E ↦ t ^ (2 ^ m)) h1
    rwa [mul_pow, pow_two_pow_sq_eq_self hE, ← pow_mul] at hp
  have h3 : (A ^ (2 ^ m + 1) + B ^ (2 ^ m + 1)) * B ^ (2 ^ m + 1) = 0 := by
    have hexp : A ^ (2 ^ m + 1) * B ^ (2 ^ m + 1) = B ^ (2 * (2 ^ m + 1)) := by
      calc A ^ (2 ^ m + 1) * B ^ (2 ^ m + 1)
          = (A * B ^ (2 ^ m)) * (A ^ (2 ^ m) * B) := by rw [pow_succ, pow_succ]; ring
        _ = B ^ 2 * B ^ (2 * 2 ^ m) := by rw [h1, h2]
        _ = B ^ (2 * (2 ^ m + 1)) := by rw [← pow_add]; congr 1; omega
    calc (A ^ (2 ^ m + 1) + B ^ (2 ^ m + 1)) * B ^ (2 ^ m + 1)
        = A ^ (2 ^ m + 1) * B ^ (2 ^ m + 1) + B ^ (2 ^ m + 1) * B ^ (2 ^ m + 1) := by ring
      _ = B ^ (2 * (2 ^ m + 1)) + B ^ (2 * (2 ^ m + 1)) := by rw [hexp, ← pow_add, ← two_mul]
      _ = 0 := CharTwo.add_self_eq_zero _
  exact hAB ((mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ hB))

private lemma vital_aux_ident1 {E : Type*} [CommRing E] [CharP E 2] {A Aq B Bq M : E}
    (hM : M ^ 2 + (A * (A * Aq + B * Bq)) * M +
      A ^ 2 * (Aq * B ^ 3 + A * Bq ^ 3 + Bq ^ 2 * B ^ 2) = 0) :
    (B ^ 3 + M) * (A * (A * Aq + B * Bq)) + (B ^ 3 + M) ^ 2 = (A * Bq + B ^ 2) ^ 3 := by grind

private lemma vital_aux_ident2 {E : Type*} [CommRing E] [CharP E 2] {A Aq B Bq E0sq y : E}
    (hy : A * y ^ 3 + B * y ^ 2 + Bq * y + Aq = 0) (hE0 : E0sq = A * Bq + B ^ 2) :
    (A * y + B) ^ 3 + E0sq * (A * y + B) + A * (A * Aq + B * Bq) = 0 := by grind

private lemma vital_no_roots_aux {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) {A B M : E} (hA : A ≠ 0)
    (hE0sq : A * B ^ (2 ^ m) + B ^ 2 ≠ 0)
    (hD : A * (A ^ (2 ^ m + 1) + B ^ (2 ^ m + 1)) ≠ 0)
    (hM : M ^ 2 + (A * (A ^ (2 ^ m + 1) + B ^ (2 ^ m + 1))) * M +
      A ^ 2 * (A ^ (2 ^ m) * B ^ 3 + A * B ^ (3 * 2 ^ m) + B ^ (2 * 2 ^ m + 2)) = 0)
    (hnc : ¬ IsCube (B ^ 3 + M)) :
    ∀ y : E, A * y ^ 3 + B * y ^ 2 + B ^ (2 ^ m) * y + A ^ (2 ^ m) ≠ 0 := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hfin : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have hm : 0 < m := pos_of_card_two_pow_two_mul hE
  let D : E := A * (A ^ (2 ^ m + 1) + B ^ (2 ^ m + 1)); have hD0 : D ≠ 0 := hD
  let E0 : E := ((A * B ^ (2 ^ m) + B ^ 2) / A ^ 2) ^ (2 ^ (2 * m - 1))
  have hE0_sq : E0 ^ 2 = (A * B ^ (2 ^ m) + B ^ 2) / A ^ 2 := by
    dsimp only [E0]; rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega),
      pow_two_pow_mul_two_eq_self hE]
  have hE0_ne : E0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hE0_sq; exact div_ne_zero hE0sq (pow_ne_zero 2 hA) hE0_sq.symm
  let a : E := (A ^ (2 ^ m + 1) + B ^ (2 ^ m + 1)) / (A ^ 2 * E0 ^ 3)
  have ha0 : a ≠ 0 := div_ne_zero (right_ne_zero_of_mul hD0)
    (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 3 hE0_ne))
  have ha_sq : a ^ 2 = D ^ 2 / (A * B ^ (2 ^ m) + B ^ 2) ^ 3 := by
    dsimp only [a, D]; rw [div_pow, mul_pow, ← pow_mul, ← pow_mul,
      show E0 ^ (3 * 2) = (E0 ^ 2) ^ 3 by ring, hE0_sq]; field_simp [hA, hE0sq]
  let v : E := (B ^ 3 + M) / D
  have hv_eq : v + v ^ 2 = a⁻¹ ^ 2 := by
    dsimp only [v]; rw [inv_pow, ha_sq, inv_div]
    have hM' : M ^ 2 + (A * (A * A ^ (2 ^ m) + B * B ^ (2 ^ m))) * M +
        A ^ 2 * (A ^ (2 ^ m) * B ^ 3 + A * (B ^ (2 ^ m)) ^ 3 + (B ^ (2 ^ m)) ^ 2 * B ^ 2) = 0 := by
      have h1 : A ^ (2 ^ m + 1) = A * A ^ (2 ^ m) := pow_succ' _ _
      have h2 : B ^ (2 ^ m + 1) = B * B ^ (2 ^ m) := pow_succ' _ _
      have h3 : B ^ (3 * 2 ^ m) = (B ^ (2 ^ m)) ^ 3 := by rw [mul_comm, pow_mul]
      have h4 : B ^ (2 * 2 ^ m + 2) = (B ^ (2 ^ m)) ^ 2 * B ^ 2 := by
        rw [pow_add, mul_comm 2 (2 ^ m), pow_mul]
      rwa [h1, h2, h3, h4] at hM
    have hid := vital_aux_ident1 hM'; rw [← pow_succ', ← pow_succ'] at hid
    field_simp [hD0]; dsimp only [D]; linear_combination hid
  have htr : Algebra.trace (ZMod 2) E (a⁻¹ ^ 2) = 0 := by
    rw [FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub, Nat.card_zmod]
    exact ⟨v, by rw [CharTwo.sub_eq_add, add_comm]; exact hv_eq⟩
  let t₁ : E := a * v
  have ht₁_eq : t₁ ^ 2 + a * t₁ + 1 = 0 := by
    dsimp only [t₁]
    have hmul := congrArg (fun t : E ↦ a ^ 2 * t) hv_eq
    rw [mul_add, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 ha0)] at hmul
    calc (a * v) ^ 2 + a * (a * v) + 1 = a ^ 2 * v + a ^ 2 * v ^ 2 + 1 := by ring
      _ = 1 + 1 := by rw [hmul]
      _ = 0 := CharTwo.add_self_eq_zero 1
  have ht₁_sq : t₁ ^ 2 = (B ^ 3 + M) ^ 2 / (A * B ^ (2 ^ m) + B ^ 2) ^ 3 := by
    dsimp only [t₁, v]; rw [mul_pow, ha_sq, div_pow]; field_simp [hD0, hE0sq]
  have ht₁_nc : ¬ IsCube t₁ := fun hc ↦ hnc ((isCube_sq_iff (B ^ 3 + M)).mp (by
    have hmul : (B ^ 3 + M) ^ 2 = t₁ ^ 2 * (A * B ^ (2 ^ m) + B ^ 2) ^ 3 := by
      rw [ht₁_sq, div_mul_cancel₀ _ (pow_ne_zero 3 hE0sq)]
    rw [hmul]; exact (hc.pow 2).mul (isCube_iff.mpr ⟨A * B ^ (2 ^ m) + B ^ 2, rfl⟩)))
  have hroots : (X ^ 3 + X + C a : E[X]).roots = 0 :=
    (FiniteField.Williams.roots_X_pow_three_add_X_add_C_eq_zero_iff_of_natCard hE hm ha0).mpr
      ⟨htr, t₁, ht₁_eq, ht₁_nc⟩
  intro y hy; let z : E := (y + B / A) / E0
  have hz_eq : z ^ 3 + z + a = 0 := by
    have hE0' : A ^ 2 * E0 ^ 2 = A * B ^ (2 ^ m) + B ^ 2 := by
      rw [hE0_sq, mul_div_cancel₀ _ (pow_ne_zero 2 hA)]
    have hid := vital_aux_ident2 hy hE0'
    have hmul : A ^ 3 * E0 ^ 3 * (z ^ 3 + z + a) = 0 := by
      dsimp only [z, a]
      rw [show A ^ (2 ^ m + 1) = A * A ^ (2 ^ m) from pow_succ' _ _,
        show B ^ (2 ^ m + 1) = B * B ^ (2 ^ m) from pow_succ' _ _]
      field_simp [hA, hE0_ne]; linear_combination hid
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 3 hA) (pow_ne_zero 3 hE0_ne))
  have hdeg : (X ^ 3 + X + C a : E[X]).natDegree = 3 := by compute_degree!
  have hne0 : (X ^ 3 + X + C a : E[X]) ≠ 0 :=
    ne_zero_of_natDegree_gt (by rw [hdeg]; exact Nat.zero_lt_succ 2)
  have hmem : z ∈ (X ^ 3 + X + C a : E[X]).roots := by
    rw [mem_roots hne0, IsRoot.def]; simpa only [eval_add, eval_pow, eval_X, eval_C] using hz_eq
  rw [hroots] at hmem; exact Multiset.notMem_zero z hmem

private lemma not_isCube_vital_quot {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {x : E}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hc : ¬ IsCube (x + x ^ 2)) (k : E) (hk : IsCube k)
    (hk0 : k ≠ 0) : ¬ IsCube (k / ((x + x ^ 2) * (x + x ^ 2) ^ (2 ^ m)) * (x + x ^ 2) ^ 2) := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hc0 : x + x ^ 2 ≠ 0 := add_sq_ne_zero_of_ne hx0 hx1
  have hccq0 : (x + x ^ 2) * (x + x ^ 2) ^ (2 ^ m) ≠ 0 := mul_ne_zero hc0 (pow_ne_zero _ hc0)
  have hccq_mem : (x + x ^ 2) * (x + x ^ 2) ^ (2 ^ m) ∈ subFieldHalf E m := by
    rw [mem_subFieldHalf, mul_pow, pow_two_pow_sq_eq_self hE, mul_comm]
  have hfac_cube : IsCube (k / ((x + x ^ 2) * (x + x ^ 2) ^ (2 ^ m))) :=
    hk.div (isCube_of_mem_subFieldHalf hodd hE hccq_mem)
  have hfac0 : k / ((x + x ^ 2) * (x + x ^ 2) ^ (2 ^ m)) ≠ 0 := div_ne_zero hk0 hccq0
  intro hprod
  exact hc ((isCube_sq_iff (x + x ^ 2)).mp
    (by simpa only [mul_div_cancel_left₀ _ hfac0] using hprod.div hfac_cube))

/-- Nonexistence of roots in `E` for the first cubic polynomial: when `Odd m`,
`Nat.card E = 2 ^ (2 * m)`, `x ≠ 0, 1`, and `¬ IsCube (x + x ^ 2)`,
`vitalAOne m x * y ^ 3 + vitalBOne x * y ^ 2 + vitalBOne x ^ (2 ^ m) * y +
vitalAOne m x ^ (2 ^ m) ≠ 0` for all `y : E`. -/
theorem vital_no_roots_1 {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {x : E}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hc : ¬ IsCube (x + x ^ 2)) :
    ∀ y : E, vitalAOne m x * y ^ 3 + vitalBOne x * y ^ 2 + vitalBOne x ^ (2 ^ m) * y +
      vitalAOne m x ^ (2 ^ m) ≠ 0 := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  set q := 2 ^ m; set yx := x ^ q; set h := x + yx; set c := x + x ^ 2
  set cq := yx + yx ^ 2; set r := x * yx
  have hcq_eq : c ^ q = cq := by
    dsimp only [c, cq, yx]; rw [add_pow_two_pow, ← pow_mul, mul_comm 2 q, pow_mul]
  have hc0 : c ≠ 0 := add_sq_ne_zero_of_ne hx0 hx1; have hcq0 : cq ≠ 0 := hcq_eq ▸ pow_ne_zero q hc0
  have hh0 : h ≠ 0 := by
    dsimp only [h, yx, q]; rw [← relTraceHalf_apply]
    exact relTraceHalf_eq_zero_iff_mem_subFieldHalf.not.mpr
      (not_mem_subFieldHalf_of_add_sq_not_cube hodd hE hc)
  have hA1 : vitalAOne m x ≠ 0 := vitalAOne_ne_zero hodd hE hx0 hx1 hc
  have hB1 : vitalBOne x ≠ 0 := by
    rw [vitalBOne_apply]; intro h0
    rcases mul_eq_zero.mp (by dsimp only [c] at h0 ⊢; linear_combination h0 : c * (c + 1) = 0) with
      hc_z | hc_1
    · exact hc0 hc_z
    · have hc1 : c = 1 := CharTwo.add_eq_zero.mp hc_1; exact hc (hc1 ▸ IsCube.one)
  have hA1_eq : vitalAOne m x = c ^ 2 / cq ^ 2 * (yx + x ^ 4) := by
    rw [vitalAOne_eq_of_charTwo, hcq_eq]
  have hA1q_eq : (vitalAOne m x) ^ q = cq ^ 2 / c ^ 2 * (x + yx ^ 4) := by
    rw [vitalAOne_pow_eq hE, hcq_eq]
  have hB1q_eq : (vitalBOne x) ^ q = cq + cq ^ 2 := by
    rw [vitalBOne_apply, add_pow_two_pow]
    have hcdef : x + x ^ 2 = c := rfl; rw [hcdef, ← pow_mul, mul_comm 2 q, pow_mul, hcq_eq]
  have hsum_eq : (vitalAOne m x) ^ (q + 1) + (vitalBOne x) ^ (q + 1) = h ^ 5 := by
    rw [pow_succ', pow_succ', hA1q_eq, hA1_eq, hB1q_eq, vitalBOne_apply]
    have hcdef : x + x ^ 2 = c := rfl; rw [hcdef]; field_simp [hc0, hcq0]; grind
  have hD1 : vitalAOne m x * ((vitalAOne m x) ^ (q + 1) + (vitalBOne x) ^ (q + 1)) ≠ 0 := by
    rw [hsum_eq]; exact mul_ne_zero hA1 (pow_ne_zero 5 hh0)
  have hE0sq : vitalAOne m x * (vitalBOne x) ^ q + (vitalBOne x) ^ 2 ≠ 0 :=
    mul_pow_add_sq_ne_zero hE hB1 (hsum_eq ▸ pow_ne_zero 5 hh0)
  let M : E := vitalAOne m x * (h ^ 2 * (r + r ^ 2) + r + r ^ 4 + h * r ^ 2)
  have hM : M ^ 2 + (vitalAOne m x * ((vitalAOne m x) ^ (q + 1) + (vitalBOne x) ^ (q + 1))) * M +
      (vitalAOne m x) ^ 2 * ((vitalAOne m x) ^ q * (vitalBOne x) ^ 3 +
        vitalAOne m x * (vitalBOne x) ^ (3 * q) + (vitalBOne x) ^ (2 * q + 2)) = 0 := by
    dsimp only [M]
    rw [hsum_eq, show (vitalBOne x) ^ (3 * q) = ((vitalBOne x) ^ q) ^ 3 by rw [mul_comm, pow_mul],
      show (vitalBOne x) ^ (2 * q + 2) = ((vitalBOne x) ^ q) ^ 2 * (vitalBOne x) ^ 2 by
        rw [pow_add, mul_comm 2 q, pow_mul], hA1q_eq, hA1_eq, hB1q_eq, vitalBOne_apply]
    have hcdef : x + x ^ 2 = c := rfl; rw [hcdef]; field_simp [hc0, hcq0]; grind
  have hB3M : (vitalBOne x) ^ 3 + M = ((c * h) ^ 3 / (c * cq)) * c ^ 2 := by
    dsimp only [M]; rw [hA1_eq, vitalBOne_apply]
    have hcdef : x + x ^ 2 = c := rfl; rw [hcdef]; field_simp [hc0, hcq0]; grind
  have hnc : ¬ IsCube ((vitalBOne x) ^ 3 + M) := by
    rw [hB3M, ← hcq_eq]; exact not_isCube_vital_quot hodd hE hx0 hx1 hc ((c * h) ^ 3)
      (isCube_iff.mpr ⟨c * h, rfl⟩) (pow_ne_zero 3 (mul_ne_zero hc0 hh0))
  exact vital_no_roots_aux hE hA1 hE0sq hD1 hM hnc

/-- Nonexistence of roots in `E` for the second cubic polynomial: when `Odd m`,
`Nat.card E = 2 ^ (2 * m)`, `x ≠ 0, 1`, and `¬ IsCube (x + x ^ 2)`,
`vitalATwo m x * y ^ 3 + vitalBTwo x * y ^ 2 + vitalBTwo x ^ (2 ^ m) * y +
vitalATwo m x ^ (2 ^ m) ≠ 0` for all `y : E`. -/
theorem vital_no_roots_2 {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {x : E}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hc : ¬ IsCube (x + x ^ 2)) :
    ∀ y : E, vitalATwo m x * y ^ 3 + vitalBTwo x * y ^ 2 + vitalBTwo x ^ (2 ^ m) * y +
      vitalATwo m x ^ (2 ^ m) ≠ 0 := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  set q := 2 ^ m; set yx := x ^ q; set h := x + yx; set c := x + x ^ 2
  set cq := yx + yx ^ 2; set r := x * yx
  have hcq_eq : c ^ q = cq := by
    dsimp only [c, cq, yx]; rw [add_pow_two_pow, ← pow_mul, mul_comm 2 q, pow_mul]
  have hc0 : c ≠ 0 := add_sq_ne_zero_of_ne hx0 hx1; have hcq0 : cq ≠ 0 := hcq_eq ▸ pow_ne_zero q hc0
  have hh0 : h ≠ 0 := by
    dsimp only [h, yx, q]; rw [← relTraceHalf_apply]
    exact relTraceHalf_eq_zero_iff_mem_subFieldHalf.not.mpr
      (not_mem_subFieldHalf_of_add_sq_not_cube hodd hE hc)
  have hA2 : vitalATwo m x ≠ 0 := vitalATwo_ne_zero hodd hE hx0 hx1 hc
  have hB2 : vitalBTwo x ≠ 0 := by
    rw [vitalBTwo_apply]; intro h0
    have hc1 : c = 1 := (CharTwo.add_eq_zero.mp h0).symm; exact hc (hc1 ▸ IsCube.one)
  have hA2_eq : vitalATwo m x = (yx + x ^ 4) / cq := by rw [vitalATwo_eq_of_charTwo, hcq_eq]
  have hA2q_eq : (vitalATwo m x) ^ q = (x + yx ^ 4) / c := vitalATwo_pow_eq hE x
  have hB2q_eq : (vitalBTwo x) ^ q = 1 + cq := by
    rw [vitalBTwo_apply, add_pow_two_pow, one_pow]
    have hcdef : x + x ^ 2 = c := rfl; rw [hcdef, hcq_eq]
  have hsum_eq : (vitalATwo m x) ^ (q + 1) + (vitalBTwo x) ^ (q + 1) = h ^ 5 / (c * cq) := by
    rw [pow_succ', pow_succ', hA2q_eq, hA2_eq, hB2q_eq, vitalBTwo_apply]
    have hcdef : x + x ^ 2 = c := rfl; rw [hcdef]; field_simp [hc0, hcq0]; grind
  have hD2 : vitalATwo m x * ((vitalATwo m x) ^ (q + 1) + (vitalBTwo x) ^ (q + 1)) ≠ 0 := by
    rw [hsum_eq]; exact mul_ne_zero hA2 (div_ne_zero (pow_ne_zero 5 hh0) (mul_ne_zero hc0 hcq0))
  have hE0sq : vitalATwo m x * (vitalBTwo x) ^ q + (vitalBTwo x) ^ 2 ≠ 0 :=
    mul_pow_add_sq_ne_zero hE hB2
      (hsum_eq ▸ div_ne_zero (pow_ne_zero 5 hh0) (mul_ne_zero hc0 hcq0))
  let M : E := vitalATwo m x * ((h ^ 2 * (r + r ^ 2) + r + r ^ 4 + h * r ^ 2) / (c * cq))
  have hM : M ^ 2 + (vitalATwo m x * ((vitalATwo m x) ^ (q + 1) + (vitalBTwo x) ^ (q + 1))) * M +
      (vitalATwo m x) ^ 2 * ((vitalATwo m x) ^ q * (vitalBTwo x) ^ 3 +
        vitalATwo m x * (vitalBTwo x) ^ (3 * q) + (vitalBTwo x) ^ (2 * q + 2)) = 0 := by
    dsimp only [M]
    rw [hsum_eq, show (vitalBTwo x) ^ (3 * q) = ((vitalBTwo x) ^ q) ^ 3 by rw [mul_comm, pow_mul],
      show (vitalBTwo x) ^ (2 * q + 2) = ((vitalBTwo x) ^ q) ^ 2 * (vitalBTwo x) ^ 2 by
        rw [pow_add, mul_comm 2 q, pow_mul], hA2q_eq, hA2_eq, hB2q_eq, vitalBTwo_apply]
    have hcdef : x + x ^ 2 = c := rfl; rw [hcdef]; field_simp [hc0, hcq0]; grind
  have hB3M : (vitalBTwo x) ^ 3 + M = (h ^ 3 / (c * cq)) * c ^ 2 := by
    dsimp only [M]; rw [hA2_eq, vitalBTwo_apply]
    have hcdef : x + x ^ 2 = c := rfl; rw [hcdef]; field_simp [hc0, hcq0]; grind
  have hnc : ¬ IsCube ((vitalBTwo x) ^ 3 + M) := by
    rw [hB3M, ← hcq_eq]; exact not_isCube_vital_quot hodd hE hx0 hx1 hc (h ^ 3)
      (isCube_iff.mpr ⟨h, rfl⟩) (pow_ne_zero 3 hh0)
  exact vital_no_roots_aux hE hA2 hE0sq hD2 hM hnc

/-- Bundled root-freeness over `E` for both cubic coefficient families
`(vitalAOne m x, vitalBOne x)` and `(vitalATwo m x, vitalBTwo x)` when `Odd m`,
`Nat.card E = 2 ^ (2 * m)`, `x ≠ 0, 1`, and `¬ IsCube (x + x ^ 2)`. -/
theorem vital_no_roots {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {x A B : E}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hc : ¬ IsCube (x + x ^ 2))
    (hAB : (A = vitalAOne m x ∧ B = vitalBOne x) ∨ (A = vitalATwo m x ∧ B = vitalBTwo x)) :
    ∀ y : E, A * y ^ 3 + B * y ^ 2 + B ^ (2 ^ m) * y + A ^ (2 ^ m) ≠ 0 := by
  rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact vital_no_roots_1 hodd hE hx0 hx1 hc
  · exact vital_no_roots_2 hodd hE hx0 hx1 hc

/-- Joint non-vacuity witness on `GaloisField 2 6`: there exists `x ≠ 0, 1` such that
`¬ IsCube (x + x ^ 2)`. -/
theorem exists_vital_nonCube_galoisField_two_six :
    ∃ x : GaloisField 2 6, x ≠ 0 ∧ x ≠ 1 ∧ ¬ IsCube (x + x ^ 2) := by
  classical
  let E := GaloisField 2 6
  have hcard : Nat.card E = 64 := by simpa using GaloisField.card 2 6 (by decide)
  let _ := Fintype.ofFinite E
  have hfc : Fintype.card E = 64 := Nat.card_eq_fintype_card.symm.trans hcard
  let f : E → E := fun x ↦ x + x ^ 2
  have hfib : ∀ b ∈ Finset.univ.image f, (Finset.univ.filter fun x : E ↦ f x = b).card ≤ 2 := by
    intro b _; let q : E[X] := X ^ 2 + X + C b
    have hdeg : q.natDegree = 2 := by dsimp only [q]; compute_degree!
    have hq0 : q ≠ 0 := ne_zero_of_natDegree_gt (by rw [hdeg]; exact Nat.zero_lt_succ 1)
    have hsub : (Finset.univ.filter fun x : E ↦ f x = b) ⊆ q.roots.toFinset := fun x hx ↦ by
      rw [Multiset.mem_toFinset, mem_roots hq0, IsRoot.def]
      simp only [q, eval_add, eval_pow, eval_X, eval_C, ← (Finset.mem_filter.mp hx).2]
      rw [add_comm (x ^ 2) x, CharTwo.add_self_eq_zero]
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' q).trans hdeg.le))
  have himg_ge : 32 ≤ (Finset.univ.image f).card := by
    have hle := Finset.card_le_mul_card_image (Finset.univ : Finset E) 2 hfib
    rw [Finset.card_univ, hfc] at hle; omega
  let S_cubes : Finset E := Finset.univ.image (fun y : E ↦ y ^ 3)
  have hcube_le : S_cubes.card ≤ 22 := by
    let p : E[X] := X ^ 22 - X
    have hp0 : p ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (by decide)
    have hdeg : p.natDegree ≤ 22 := by dsimp only [p]; compute_degree!
    have hsub : S_cubes ⊆ p.roots.toFinset := fun z hz ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def]
      have h64 : y ^ 64 = y := by simpa [hfc] using FiniteField.pow_card y
      have h66 : (y ^ 3) ^ 22 = y ^ 3 := by
        rw [← pow_mul, show 3 * 22 = 64 + 2 by decide, pow_add, h64]; ring
      simp only [p, eval_sub, eval_pow, eval_X, h66, sub_self]
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hdeg))
  obtain ⟨c, hc_img, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by omega : S_cubes.card < (Finset.univ.image f).card)
  obtain ⟨x, _, hfx⟩ := Finset.mem_image.mp hc_img
  have hnc : ¬ IsCube (x + x ^ 2) := fun ⟨y, hy⟩ ↦
    hc_not (hfx ▸ Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩)
  exact ⟨x, by rintro rfl; rw [zero_pow two_ne_zero, add_zero] at hnc; exact hnc IsCube.zero,
    by rintro rfl; rw [one_pow, CharTwo.add_self_eq_zero] at hnc; exact hnc IsCube.zero, hnc⟩

end VitalCubic

end Papers.arxiv_2101_11535
