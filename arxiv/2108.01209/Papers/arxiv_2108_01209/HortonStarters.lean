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

public import Papers.arxiv_2108_01209.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Horton Starters, Mullin–Nemeth Starters, Uniformity, and Cyclotomic Numbers

This module develops quadratic residues and non-residues in finite fields of odd characteristic,
Horton's strong starters $S_\beta$, the Mullin–Nemeth strong starters, uniformity of the induced
$1$-factorizations (`hortonFactor_isUniform`), and the quadratic cyclotomic numbers of order $2$
(Table VII.8.50 formulas).

## Main declarations

* `Papers.arxiv_2108_01209.qrSet`, `Papers.arxiv_2108_01209.nqrSet`: quadratic residues and
  non-residues in a field $F$.
* `Papers.arxiv_2108_01209.hortonStarter`,
  `Papers.arxiv_2108_01209.hortonStarter_isStrongStarter`,
  `Papers.arxiv_2108_01209.hortonStarter_orthogonal`: Horton's strong starter $S_\beta$ and
  orthogonality of distinct $S_{\beta_1}, S_{\beta_2}$.
* `Papers.arxiv_2108_01209.mullinNemethStarter`,
  `Papers.arxiv_2108_01209.mullinNemethStarter_eq_hortonStarter`,
  `Papers.arxiv_2108_01209.mullinNemethStarter_isStrongStarter`: Mullin–Nemeth starter and its
  coincidence with $S_r$.
* `Papers.arxiv_2108_01209.hortonFactor_union_iso`,
  `Papers.arxiv_2108_01209.hortonFactor_isUniform`: uniformity of the $1$-factorization induced
  by $S_\beta$.
* `Papers.arxiv_2108_01209.quadCoset`, `Papers.arxiv_2108_01209.quadCyclotomicNumber`,
  `Papers.arxiv_2108_01209.quadCyclotomicNumber_mod_four_eq_three`,
  `Papers.arxiv_2108_01209.quadCyclotomicNumber_mod_four_eq_one`: cyclotomic numbers of order
  $2$ (Remark 1 / Table VII.8.50).

## Source correspondence

* Section 1 (`main.tex` lines 102–122): `hortonStarter_isStrongStarter` (Proposition 1.2),
  `hortonStarter_orthogonal` (Theorem 1.3).
* Section 2 (`main.tex` lines 137–162 & 274–281): `mullinNemethStarter_eq_hortonStarter`,
  `hortonFactor_union_iso` / `hortonFactor_isUniform` (Theorem 2.1), and
  `quadCyclotomicNumber_mod_four_eq_three` / `quadCyclotomicNumber_mod_four_eq_one` (Remark 1).
-/

@[expose] public section

namespace Papers.arxiv_2108_01209

open SimpleGraph

/-! ### 1. Quadratic Residues and Non-Residues -/

section HortonStarters

/-- The set of quadratic residues `QR(F) = {x ∈ F | x ≠ 0 ∧ IsSquare x}`. -/
def qrSet (F : Type*) [Field F] : Set F := {x : F | x ≠ 0 ∧ IsSquare x}

/-- The set of quadratic non-residues `NQR(F) = {x ∈ F | ¬ IsSquare x}`. -/
def nqrSet (F : Type*) [Field F] : Set F := {x : F | ¬ IsSquare x}

section ResidueLemmas

variable {F : Type*} [Field F]

@[simp, grind =] theorem mem_qrSet_iff {x : F} : x ∈ qrSet F ↔ x ≠ 0 ∧ IsSquare x := Iff.rfl
@[simp, grind =] theorem mem_nqrSet_iff {x : F} : x ∈ nqrSet F ↔ ¬ IsSquare x := Iff.rfl

theorem nqrSet_ne_zero {x : F} (hx : x ∈ nqrSet F) : x ≠ 0 := by rintro rfl; exact hx IsSquare.zero
theorem qrSet_ne_zero {x : F} (hx : x ∈ qrSet F) : x ≠ 0 := hx.1
theorem one_mem_qrSet : (1 : F) ∈ qrSet F := ⟨one_ne_zero, IsSquare.one⟩

theorem disjoint_qrSet_nqrSet : Disjoint (qrSet F) (nqrSet F) :=
  Set.disjoint_left.mpr fun _ hx hnx ↦ hnx hx.2

theorem qrSet_union_nqrSet : qrSet F ∪ nqrSet F = {0}ᶜ := by
  ext x; simp only [Set.mem_union, mem_qrSet_iff, mem_nqrSet_iff, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  by_cases hx : x = 0
  · subst hx; simp [IsSquare.zero]
  · simp [hx, em]

theorem qrSet_mul_qrSet {x y : F} (hx : x ∈ qrSet F) (hy : y ∈ qrSet F) : x * y ∈ qrSet F :=
  ⟨mul_ne_zero hx.1 hy.1, hx.2.mul hy.2⟩

theorem qrSet_mul_nqrSet {x y : F} (hx : x ∈ qrSet F) (hy : y ∈ nqrSet F) : x * y ∈ nqrSet F := by
  intro hsq; apply hy; rcases hx.2 with ⟨r, hr⟩; rcases hsq with ⟨s, hs⟩
  refine ⟨s * r⁻¹, ?_⟩
  have h1 : (s * r⁻¹) * (s * r⁻¹) = y := by
    calc (s * r⁻¹) * (s * r⁻¹) = (s * s) * (r * r)⁻¹ := by ring
      _ = (x * y) * x⁻¹ := by rw [← hs, ← hr]
      _ = y := by rw [mul_comm x y, mul_assoc, mul_inv_cancel₀ hx.1, mul_one]
  exact h1.symm

theorem nqrSet_mul_qrSet {x y : F} (hx : x ∈ nqrSet F) (hy : y ∈ qrSet F) : x * y ∈ nqrSet F := by
  rw [mul_comm]; exact qrSet_mul_nqrSet hy hx

theorem qrSet_inv {x : F} (hx : x ∈ qrSet F) : x⁻¹ ∈ qrSet F := by
  rcases hx.2 with ⟨r, rfl⟩; exact ⟨inv_ne_zero hx.1, ⟨r⁻¹, by ring⟩⟩

theorem nqrSet_inv {x : F} (hx : x ∈ nqrSet F) : x⁻¹ ∈ nqrSet F := by
  intro ⟨r, hr⟩; apply hx; refine ⟨r⁻¹, ?_⟩
  have hxinv : x = (x⁻¹)⁻¹ := (inv_inv x).symm; rw [hxinv, hr]; ring

theorem qrSet_div_qrSet {x y : F} (hx : x ∈ qrSet F) (hy : y ∈ qrSet F) : x / y ∈ qrSet F := by
  rw [div_eq_mul_inv]; exact qrSet_mul_qrSet hx (qrSet_inv hy)

theorem nqrSet_mul_nqrSet [Finite F] {x y : F} (hx : x ∈ nqrSet F) (hy : y ∈ nqrSet F) :
    x * y ∈ qrSet F := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have hne : x * y ≠ 0 := mul_ne_zero (nqrSet_ne_zero hx) (nqrSet_ne_zero hy)
  refine ⟨hne, (quadraticChar_one_iff_isSquare hne).mp ?_⟩
  rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hx,
    quadraticChar_neg_one_iff_not_isSquare.mpr hy]
  norm_num

theorem nqrSet_div_nqrSet [Finite F] {x y : F} (hx : x ∈ nqrSet F) (hy : y ∈ nqrSet F) :
    x / y ∈ qrSet F := by
  rw [div_eq_mul_inv]; exact nqrSet_mul_nqrSet hx (nqrSet_inv hy)

theorem qrSet_div_nqrSet {x y : F} (hx : x ∈ qrSet F) (hy : y ∈ nqrSet F) : x / y ∈ nqrSet F := by
  rw [div_eq_mul_inv]; exact qrSet_mul_nqrSet hx (nqrSet_inv hy)

theorem nqrSet_div_qrSet {x y : F} (hx : x ∈ nqrSet F) (hy : y ∈ qrSet F) : x / y ∈ nqrSet F := by
  rw [div_eq_mul_inv]; exact nqrSet_mul_qrSet hx (qrSet_inv hy)

theorem neg_one_mem_nqrSet_iff [Fintype F] : (-1 : F) ∈ nqrSet F ↔ Fintype.card F % 4 = 3 := by
  rw [mem_nqrSet_iff, FiniteField.isSquare_neg_one_iff, not_not]

theorem ringChar_ne_two_of_card_mod_four_eq_three [Fintype F]
    (hq4 : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := fun h2 ↦ by
  have heven := FiniteField.even_card_of_char_two h2; omega

theorem neg_mem_qrSet_iff [Fintype F] (hq4 : Fintype.card F % 4 = 3) {x : F} :
    -x ∈ qrSet F ↔ x ∈ nqrSet F := by
  have hm1 : (-1 : F) ∈ nqrSet F := neg_one_mem_nqrSet_iff.mpr hq4
  exact ⟨fun hx ↦ (show x = (-1) * (-x) by ring) ▸ nqrSet_mul_qrSet hm1 hx,
    fun hx ↦ (show -x = (-1) * x by ring) ▸ nqrSet_mul_nqrSet hm1 hx⟩

theorem neg_mem_nqrSet_iff [Fintype F] (hq4 : Fintype.card F % 4 = 3) {x : F} :
    -x ∈ nqrSet F ↔ x ∈ qrSet F := by simpa using (neg_mem_qrSet_iff hq4 (x := -x)).symm

/-- For a finite field `F` of odd characteristic, `|QR(F)| = (|F| - 1) / 2` and
`|NQR(F)| = (|F| - 1) / 2`. -/
theorem ncard_qrSet_eq [Fintype F] (hF : ringChar F ≠ 2) :
    (qrSet F).ncard = (Fintype.card F - 1) / 2 := by
  classical
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare hF
  have hg_mem : g ∈ nqrSet F := hg
  have hg0 : g ≠ 0 := nqrSet_ne_zero hg_mem
  have him : (fun x ↦ x * g) '' qrSet F = nqrSet F := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact qrSet_mul_nqrSet hx hg_mem
    · intro hy; exact ⟨y / g, nqrSet_div_nqrSet hy hg_mem, div_mul_cancel₀ y hg0⟩
  have hcard_eq : (qrSet F).ncard = (nqrSet F).ncard := by
    rw [← him, Set.ncard_image_of_injective _ (mul_left_injective₀ hg0)]
  have hunion := Set.ncard_union_eq disjoint_qrSet_nqrSet
    (Set.toFinite (qrSet F)) (Set.toFinite (nqrSet F))
  rw [qrSet_union_nqrSet, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card,
    ← hcard_eq] at hunion
  omega

theorem ncard_nqrSet_eq [Fintype F] (hF : ringChar F ≠ 2) :
    (nqrSet F).ncard = (Fintype.card F - 1) / 2 := by
  classical
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare hF
  have hg_mem : g ∈ nqrSet F := hg
  have hg0 : g ≠ 0 := nqrSet_ne_zero hg_mem
  have him : (fun x ↦ x * g) '' qrSet F = nqrSet F := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact qrSet_mul_nqrSet hx hg_mem
    · intro hy; exact ⟨y / g, nqrSet_div_nqrSet hy hg_mem, div_mul_cancel₀ y hg0⟩
  rw [← him, Set.ncard_image_of_injective _ (mul_left_injective₀ hg0), ncard_qrSet_eq hF]

end ResidueLemmas

/-! ### 2. Horton Starters, Orthogonality, and Mullin–Nemeth Starters -/

/-- Horton's starter `S_β = {{x, x * β} : x ∈ QR(F)}` in a finite field `F`. -/
def hortonStarter {F : Type*} [Field F] (β : F) : Set (Sym2 F) :=
  {e | ∃ x ∈ qrSet F, e = s(x, x * β)}

theorem mem_hortonStarter_iff {F : Type*} [Field F] {β : F} {e : Sym2 F} :
    e ∈ hortonStarter β ↔ ∃ x ∈ qrSet F, e = s(x, x * β) := Iff.rfl

/-- Negation of Horton's starter for `q ≡ 3 (mod 4)` equals `{{y, y * β} : y ∈ NQR(F)}`. -/
theorem negStarter_hortonStarter {F : Type*} [Field F] [Fintype F] (hq4 : Fintype.card F % 4 = 3)
    (β : F) : negStarter (hortonStarter β) = {e | ∃ y ∈ nqrSet F, e = s(y, y * β)} := by
  ext e; rw [mem_negStarter_iff]; constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨-x, (neg_mem_nqrSet_iff hq4).mpr hx, ?_⟩
    simpa [Sym2.map_map, neg_mul] using congrArg (Sym2.map Neg.neg) he
  · rintro ⟨y, hy, rfl⟩
    exact ⟨-y, (neg_mem_qrSet_iff hq4).mpr hy, by simp [neg_mul]⟩

/-- **Proposition 1.2 (Horton)**: If `|F| ≡ 3 (mod 4)`, `|F| ≠ 3`, and `β ∈ NQR(F) \ {-1}`,
then `hortonStarter β` is a strong starter for `F`. -/
theorem hortonStarter_isStrongStarter {F : Type*} [Field F] [Fintype F]
    (hq4 : Fintype.card F % 4 = 3) (_hq3 : Fintype.card F ≠ 3) {β : F}
    (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1) : IsStrongStarter (hortonStarter β) := by
  have hβ0 : β ≠ 0 := nqrSet_ne_zero hβ
  have hβ_ne1 : β ≠ 1 := fun h ↦ hβ (h ▸ IsSquare.one)
  have h1sub : (1 : F) - β ≠ 0 := sub_ne_zero.mpr hβ_ne1.symm
  have h1add : (1 : F) + β ≠ 0 := fun h ↦ hβ1 (eq_neg_of_add_eq_zero_right h)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro e ⟨x, hx, rfl⟩
    exact ⟨fun h ↦ hβ_ne1 (mul_left_cancel₀ hx.1 (by simpa using (Sym2.mk_isDiag_iff.mp h).symm)),
      by simp only [Sym2.mem_iff, not_or]; exact ⟨hx.1.symm, fun h ↦ mul_ne_zero hx.1 hβ0 h.symm⟩⟩
  · rintro e₁ ⟨x₁, hx₁, rfl⟩ e₂ ⟨x₂, hx₂, rfl⟩ hne z hz₁ hz₂
    have hnx₁ := qrSet_mul_nqrSet hx₁ hβ; have hnx₂ := qrSet_mul_nqrSet hx₂ hβ
    rw [Sym2.mem_iff] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with hz2 | hz2
    · exact hne (by rw [hz2])
    · exact Set.disjoint_left.mp disjoint_qrSet_nqrSet hx₁ (hz2 ▸ hnx₂)
    · exact Set.disjoint_left.mp disjoint_qrSet_nqrSet hx₂ (hz2.symm ▸ hnx₁)
    · exact hne (by rw [mul_right_cancel₀ hβ0 hz2])
  · intro z hz
    have hmem : z ∈ qrSet F ∪ nqrSet F := by rw [qrSet_union_nqrSet]; exact hz
    rcases hmem with hzqr | hznqr
    · exact ⟨s(z, z * β), ⟨z, hzqr, rfl⟩, Sym2.mem_mk_left _ _⟩
    · refine ⟨s(z * β⁻¹, (z * β⁻¹) * β), ⟨z * β⁻¹, nqrSet_mul_nqrSet hznqr (nqrSet_inv hβ), rfl⟩,
        ?_⟩
      rw [mul_assoc, inv_mul_cancel₀ hβ0, mul_one]; exact Sym2.mem_mk_right _ _
  · intro d hd; set q := d / (1 - β)
    have hq0 : q ≠ 0 := div_ne_zero hd h1sub
    have hqmem : q ∈ qrSet F ∪ nqrSet F := by rw [qrSet_union_nqrSet]; exact hq0
    have huniq_aux : ∀ {x : F}, x ∈ qrSet F → ∀ u v : F,
        s(x, x * β) = s(u, v) → u - v = d → x = q ∨ x = -q := by
      intro x _ u v heq huv
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (eq_div_of_mul_eq h1sub (by linear_combination huv))
      · exact Or.inr (neg_eq_iff_eq_neg.mp (eq_div_of_mul_eq h1sub (by linear_combination huv)))
    rcases hqmem with hqqr | hqnqr
    · refine ⟨s(q, q * β), ⟨⟨q, hqqr, rfl⟩, q, q * β, rfl,
        by calc q - q * β = q * (1 - β) := by ring
          _ = d := div_mul_cancel₀ d h1sub⟩, ?_⟩
      rintro e' ⟨⟨x, hxqr, rfl⟩, u, v, heq, huv⟩
      rcases huniq_aux hxqr u v heq huv with rfl | hneg
      · rfl
      · exact False.elim (Set.disjoint_left.mp disjoint_qrSet_nqrSet (hneg ▸ hxqr)
          ((neg_mem_nqrSet_iff hq4).mpr hqqr))
    · refine ⟨s(-q, (-q) * β), ⟨⟨-q, (neg_mem_qrSet_iff hq4).mpr hqnqr, rfl⟩,
        (-q) * β, -q, Sym2.eq_swap,
        by calc (-q) * β - (-q) = q * (1 - β) := by ring
          _ = d := div_mul_cancel₀ d h1sub⟩, ?_⟩
      rintro e' ⟨⟨x, hxqr, rfl⟩, u, v, heq, huv⟩
      rcases huniq_aux hxqr u v heq huv with rfl | rfl
      · exact False.elim (Set.disjoint_left.mp disjoint_qrSet_nqrSet hxqr hqnqr)
      · rfl
  · rintro e ⟨x, hx, rfl⟩; rw [pairSum_mk, show x + x * β = x * (1 + β) by ring]
    exact mul_ne_zero hx.1 h1add
  · rintro e₁ ⟨x₁, _, rfl⟩ e₂ ⟨x₂, _, rfl⟩ hsum
    have hx : x₁ = x₂ := mul_right_cancel₀ h1add
      (by simpa [pairSum_mk, mul_add, add_mul] using hsum)
    rw [hx]

section PartnerFormulas

variable {F : Type*} [Field F] [Fintype F]

/-- Explicit partner formula in `hortonStarter β` for `x ∈ QR(F)`. -/
theorem hortonStarter_partner_of_mem_qrSet (hq4 : Fintype.card F % 4 = 3)
    (hq3 : Fintype.card F ≠ 3) {β : F} (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1)
    {x : F} (hx : x ∈ qrSet F) :
    (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.partner x = x * β :=
  ((hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.mk_mem_iff_partner.mp ⟨x, hx, rfl⟩).2

/-- Explicit partner formula in `hortonStarter β` for `x ∈ NQR(F)`. -/
theorem hortonStarter_partner_of_mem_nqrSet (hq4 : Fintype.card F % 4 = 3)
    (hq3 : Fintype.card F ≠ 3) {β : F} (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1)
    {x : F} (hx : x ∈ nqrSet F) :
    (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.partner x = x * β⁻¹ := by
  have hmem : s(x, x * β⁻¹) ∈ hortonStarter β := by
    refine ⟨x * β⁻¹, nqrSet_mul_nqrSet hx (nqrSet_inv hβ), ?_⟩
    rw [Sym2.eq_swap, mul_assoc, inv_mul_cancel₀ (nqrSet_ne_zero hβ), mul_one]
  exact ((hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.mk_mem_iff_partner.mp hmem).2

/-- Explicit partner formula in `-hortonStarter β` for `y ∈ NQR(F)`. -/
theorem negHortonStarter_partner_of_mem_nqrSet (hq4 : Fintype.card F % 4 = 3)
    (hq3 : Fintype.card F ≠ 3) {β : F} (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1)
    {y : F} (hy : y ∈ nqrSet F) :
    (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.negStarter.partner y = y * β := by
  rw [IsGroupStarter.partner_negStarter (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1,
    hortonStarter_partner_of_mem_qrSet hq4 hq3 hβ hβ1 ((neg_mem_qrSet_iff hq4).mpr hy)]
  ring

/-- Explicit partner formula in `-hortonStarter β` for `y ∈ QR(F)`. -/
theorem negHortonStarter_partner_of_mem_qrSet (hq4 : Fintype.card F % 4 = 3)
    (hq3 : Fintype.card F ≠ 3) {β : F} (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1)
    {y : F} (hy : y ∈ qrSet F) :
    (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.negStarter.partner y = y * β⁻¹ := by
  rw [IsGroupStarter.partner_negStarter (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1,
    hortonStarter_partner_of_mem_nqrSet hq4 hq3 hβ hβ1 ((neg_mem_nqrSet_iff hq4).mpr hy)]
  ring

end PartnerFormulas

/-- **Theorem 1.3 (Horton)**: Let `|F| ≡ 3 (mod 4)` with `|F| ≠ 3`, and let
`β₁, β₂ ∈ NQR(F) \ {-1}` be distinct. Then `hortonStarter β₁` and `hortonStarter β₂` are
orthogonal starters. -/
theorem hortonStarter_orthogonal {F : Type*} [Field F] [Fintype F]
    (hq4 : Fintype.card F % 4 = 3) (hq3 : Fintype.card F ≠ 3) {β₁ β₂ : F}
    (hβ₁ : β₁ ∈ nqrSet F) (hβ₁1 : β₁ ≠ -1) (hβ₂ : β₂ ∈ nqrSet F) (hβ₂1 : β₂ ≠ -1)
    (hne : β₁ ≠ β₂) :
    AreOrthogonalStarters (hortonStarter β₁) (hortonStarter β₂) := by
  have hS₁ := (hortonStarter_isStrongStarter hq4 hq3 hβ₁ hβ₁1).1
  have hS₂ := (hortonStarter_isStrongStarter hq4 hq3 hβ₂ hβ₂1).1
  have h1sub1 : (1 : F) - β₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hβ₁ (h ▸ IsSquare.one))
  have h1sub2 : (1 : F) - β₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hβ₂ (h ▸ IsSquare.one))
  have h2sub1 : β₂ - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hβ₂ (h.symm ▸ IsSquare.one))
  have hratio_mem : (1 - β₁) / (1 - β₂) ∈ qrSet F ∪ nqrSet F := by
    rw [qrSet_union_nqrSet]; exact div_ne_zero h1sub1 h1sub2
  have hex_c : ∃ c : F, c ≠ 0 ∧ ∀ ⦃x₀ u₀ x y u v : F⦄,
      x₀ ∈ qrSet F → u₀ ∈ qrSet F → s(x, y) = s(x₀, x₀ * β₁) → s(u, v) = s(u₀, u₀ * β₂) →
      x - y = u - v → u - x = x₀ * c := by
    have hcore : ∀ ⦃x₀ u₀ x' y' u' v' : F⦄, x₀ ∈ qrSet F → u₀ ∈ qrSet F →
        x' = x₀ → y' = x₀ * β₁ → s(u', v') = s(u₀, u₀ * β₂) → x' - y' = u' - v' →
        ((1 - β₁) / (1 - β₂) ∈ qrSet F → u' - x' = x₀ * ((β₂ - β₁) / (1 - β₂))) ∧
        ((1 - β₁) / (1 - β₂) ∈ nqrSet F → u' - x' = x₀ * ((1 - β₁ * β₂) / (β₂ - 1))) := by
      intro x₀ u₀ x' y' u' v' hx₀ hu₀ hx' hy' heu' hdiff'
      have hdiff0 : x₀ - x₀ * β₁ = u' - v' := by rwa [hx', hy'] at hdiff'
      rcases Sym2.eq_iff.mp heu' with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
      · have heq : x₀ * (1 - β₁) = u₀ * (1 - β₂) := by
          have h1 : x₀ - x₀ * β₁ = u₀ - u₀ * β₂ := by rwa [hu', hv'] at hdiff0
          linear_combination h1
        have hqr : (1 - β₁) / (1 - β₂) ∈ qrSet F := by
          have hr : (1 - β₁) / (1 - β₂) = u₀ / x₀ := by
            rw [div_eq_div_iff h1sub2 hx₀.1]; linear_combination heq
          rw [hr]; exact qrSet_div_qrSet hu₀ hx₀
        refine ⟨fun _ ↦ ?_, fun hnq ↦ False.elim (disjoint_qrSet_nqrSet.notMem_of_mem_left hqr hnq)⟩
        have hu₀eq : u₀ = x₀ * ((1 - β₁) / (1 - β₂)) := by
          rw [← mul_div_assoc, eq_div_iff h1sub2]; linear_combination -heq
        rw [hx', hu', hu₀eq]; field_simp [h1sub2]; ring
      · have heq : x₀ * (1 - β₁) = u₀ * (β₂ - 1) := by
          have h1 : x₀ - x₀ * β₁ = u₀ * β₂ - u₀ := by rwa [hu', hv'] at hdiff0
          linear_combination h1
        have hqr : (1 - β₁) / (β₂ - 1) ∈ qrSet F := by
          have hr : (1 - β₁) / (β₂ - 1) = u₀ / x₀ := by
            rw [div_eq_div_iff h2sub1 hx₀.1]; linear_combination heq
          rw [hr]; exact qrSet_div_qrSet hu₀ hx₀
        have hnq : (1 - β₁) / (1 - β₂) ∈ nqrSet F := by
          have hneg : (1 - β₁) / (1 - β₂) = -((1 - β₁) / (β₂ - 1)) := by
            field_simp [h1sub2, h2sub1]; ring
          rw [hneg]; exact (neg_mem_nqrSet_iff hq4).mpr hqr
        refine ⟨fun hq ↦ False.elim (Set.disjoint_left.mp disjoint_qrSet_nqrSet hq hnq), fun _ ↦ ?_⟩
        have hu₀eq : u₀ = x₀ * ((1 - β₁) / (β₂ - 1)) := by
          rw [← mul_div_assoc, eq_div_iff h2sub1]; linear_combination -heq
        rw [hx', hu', hu₀eq]; field_simp [h2sub1]; ring
    rcases hratio_mem with hqr | hnq
    · refine ⟨(β₂ - β₁) / (1 - β₂), div_ne_zero (sub_ne_zero.mpr hne.symm) h1sub2, ?_⟩
      intro x₀ u₀ x y u v hx₀ hu₀ hex heu hdiff
      rcases Sym2.eq_iff.mp hex with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
      · exact (hcore hx₀ hu₀ hx' hy' heu hdiff).1 hqr
      · calc u - x = v - y := by linear_combination -hdiff
          _ = x₀ * ((β₂ - β₁) / (1 - β₂)) :=
            (hcore hx₀ hu₀ hy' hx' (by rwa [Sym2.eq_swap] at heu)
              (by linear_combination -hdiff)).1 hqr
    · have hprod_ne : 1 - β₁ * β₂ ≠ 0 := by
        intro h1
        have hβ2inv : β₂ = β₁⁻¹ := eq_inv_of_mul_eq_one_right (by linear_combination -h1)
        have hβ1_0 := nqrSet_ne_zero hβ₁
        have hβ1_ne1 : β₁ - 1 ≠ 0 := fun h ↦ hβ₁ (by rw [sub_eq_zero.mp h]; exact IsSquare.one)
        have heq : (1 - β₁) / (1 - β₂) = -β₁ := by
          rw [hβ2inv, show 1 - β₁⁻¹ = (β₁ - 1) / β₁ by field_simp [hβ1_0]]
          field_simp [hβ1_0, hβ1_ne1]; ring
        exact Set.disjoint_left.mp disjoint_qrSet_nqrSet
          (heq ▸ (neg_mem_qrSet_iff hq4).mpr hβ₁) hnq
      refine ⟨(1 - β₁ * β₂) / (β₂ - 1), div_ne_zero hprod_ne h2sub1, ?_⟩
      intro x₀ u₀ x y u v hx₀ hu₀ hex heu hdiff
      rcases Sym2.eq_iff.mp hex with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
      · exact (hcore hx₀ hu₀ hx' hy' heu hdiff).2 hnq
      · calc u - x = v - y := by linear_combination -hdiff
          _ = x₀ * ((1 - β₁ * β₂) / (β₂ - 1)) :=
            (hcore hx₀ hu₀ hy' hx' (by rwa [Sym2.eq_swap] at heu)
              (by linear_combination -hdiff)).2 hnq
  obtain ⟨c, hc0, hc⟩ := hex_c
  refine ⟨hS₁, hS₂, ?_, ?_⟩
  · rintro x y u v ⟨x₀, hx₀, hex⟩ ⟨u₀, hu₀, heu⟩ hdiff heq
    exact (mul_ne_zero hx₀.1 hc0) (by rw [← hc hx₀ hu₀ hex heu hdiff, heq, sub_self])
  · rintro x₁ y₁ u₁ v₁ x₂ y₂ u₂ v₂ ⟨x₀₁, hx₀₁, hex₁⟩ ⟨u₀₁, hu₀₁, heu₁⟩ hd₁
      ⟨x₀₂, hx₀₂, hex₂⟩ ⟨u₀₂, hu₀₂, heu₂⟩ hd₂ hsh
    rw [hc hx₀₁ hu₀₁ hex₁ heu₁ hd₁, hc hx₀₂ hu₀₂ hex₂ heu₂ hd₂] at hsh
    rw [hex₁, hex₂, mul_right_cancel₀ hc0 hsh]

/-- The **Mullin–Nemeth starter** `{{r^(2j), r^(2j+1)} : 0 ≤ j < (|F| - 1)/2}` for a primitive
element `r : Fˣ` of a finite field `F`. -/
def mullinNemethStarter (F : Type*) [Field F] [Fintype F] (r : Fˣ) : Set (Sym2 F) :=
  {e | ∃ j : ℕ, j < (Fintype.card F - 1) / 2 ∧ e = s((r : F) ^ (2 * j), (r : F) ^ (2 * j + 1))}

/-- When `r` generates `Fˣ` in a finite field of odd characteristic, `mullinNemethStarter F r`
coincides with `hortonStarter (r : F)`. -/
theorem mullinNemethStarter_eq_hortonStarter {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {r : Fˣ} (hr : ∀ z : Fˣ, z ∈ Subgroup.zpowers r) :
    mullinNemethStarter F r = hortonStarter (r : F) := by
  classical
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  set t := (Fintype.card F - 1) / 2
  have h2t : 2 * t = Fintype.card F - 1 := by omega
  have htpos : 0 < t := by have h1 := Fintype.one_lt_card (α := F); omega
  ext e; constructor
  · rintro ⟨j, _, rfl⟩
    refine ⟨(r : F) ^ (2 * j), ⟨pow_ne_zero _ (Units.ne_zero r),
      ⟨(r : F) ^ j, by rw [← pow_two, ← pow_mul, mul_comm j 2]⟩⟩, ?_⟩
    rw [pow_succ]
  · rintro ⟨x, ⟨hx0, ⟨y, hy⟩⟩, rfl⟩
    have hy0 : y ≠ 0 := by rintro rfl; apply hx0; rw [hy, mul_zero]
    obtain ⟨n, hn⟩ := hr (Units.mk0 y hy0)
    have hord : orderOf r = Fintype.card F - 1 := by
      rw [← Fintype.card_units, ← Nat.card_eq_fintype_card,
        orderOf_eq_card_of_forall_mem_zpowers hr]
    have hpos : 0 < Fintype.card F - 1 := by omega
    have hnn : 0 ≤ n % ((Fintype.card F - 1 : ℕ) : ℤ) :=
      Int.emod_nonneg n (Int.natCast_ne_zero.mpr hpos.ne')
    let m := Int.toNat (n % ((Fintype.card F - 1 : ℕ) : ℤ))
    have hm : r ^ m = Units.mk0 y hy0 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn, ← hord, zpow_mod_orderOf]; exact hn
    let j := m % t
    refine ⟨j, Nat.mod_lt m htpos, ?_⟩
    have hpow_m : (r : F) ^ (2 * m) = x := by
      calc (r : F) ^ (2 * m) = ((r : F) ^ m) * ((r : F) ^ m) := by rw [two_mul, pow_add]
        _ = y * y := by have := congrArg Units.val hm; dsimp at this; rw [this]
        _ = x := hy.symm
    have hpow_2t : (r : F) ^ (2 * t) = 1 := by
      rw [h2t]; exact FiniteField.pow_card_sub_one_eq_one (r : F) (Units.ne_zero r)
    have hpow_j : (r : F) ^ (2 * j) = x := by
      rw [← hpow_m]
      have hdiv : m = t * (m / t) + j := (Nat.div_add_mod m t).symm
      have h2m : 2 * j + 2 * t * (m / t) = 2 * m := by
        calc 2 * j + 2 * t * (m / t) = 2 * (t * (m / t) + j) := by ring
          _ = 2 * m := by rw [← hdiv]
      calc (r : F) ^ (2 * j) = (r : F) ^ (2 * j) * ((r : F) ^ (2 * t)) ^ (m / t) := by
            rw [hpow_2t, one_pow, mul_one]
        _ = (r : F) ^ (2 * j + 2 * t * (m / t)) := by rw [← pow_mul, ← pow_add]
        _ = (r : F) ^ (2 * m) := by rw [h2m]
    rw [pow_succ, hpow_j]

/-- For `|F| ≡ 3 (mod 4)` and `3 < |F|`, the Mullin–Nemeth starter for any primitive root `r : Fˣ`
is a strong starter. -/
theorem mullinNemethStarter_isStrongStarter {F : Type*} [Field F] [Fintype F]
    (hq4 : Fintype.card F % 4 = 3) (hq3 : 3 < Fintype.card F) {r : Fˣ}
    (hr : ∀ z : Fˣ, z ∈ Subgroup.zpowers r) :
    IsStrongStarter (mullinNemethStarter F r) := by
  classical
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_three hq4
  rw [mullinNemethStarter_eq_hortonStarter hF hr]
  have hrnqr : (r : F) ∈ nqrSet F := by
    intro ⟨w, hw⟩
    obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare hF
    obtain ⟨n, hn⟩ := hr (Units.mk0 g (nqrSet_ne_zero hg))
    apply hg
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    have hrw : r = Units.mk0 w hw0 * Units.mk0 w hw0 := Units.ext (by simpa using hw)
    have hzsq : IsSquare ((r : Fˣ) ^ n) := by
      rw [hrw, ← zpow_two, ← zpow_mul, mul_comm, zpow_mul, zpow_two]
      exact IsSquare.mul_self _
    rcases hzsq with ⟨u, hu⟩
    refine ⟨(u : F), ?_⟩
    have := congrArg Units.val (hn.symm.trans hu)
    simpa using this
  have hrne1 : (r : F) ≠ -1 := by
    intro hneg
    have hpow2 : r ^ 2 = 1 := by rw [Units.ext (by simpa using hneg : (r : F) = (-1 : Fˣ))]; simp
    have hord_le : orderOf r ≤ 2 := orderOf_le_of_pow_eq_one (by decide) hpow2
    have hord_eq : orderOf r = Fintype.card F - 1 := by
      rw [← Fintype.card_units, ← Nat.card_eq_fintype_card,
        orderOf_eq_card_of_forall_mem_zpowers hr]
    omega
  exact hortonStarter_isStrongStarter hq4 (by omega) hrnqr hrne1

/-! ### 3. Uniformity of Horton Factorizations and Cyclotomic Numbers -/

/-- Multiplication by any quadratic residue `u ∈ QR(F)` as an equivalence of `Option F`. -/
def optionMulEquiv {F : Type*} [Field F] {u : F} (hu : u ≠ 0) : Option F ≃ Option F where
  toFun := Option.map (· * u)
  invFun := Option.map (· * u⁻¹)
  left_inv x := by cases x <;> simp [mul_assoc, mul_inv_cancel₀ hu]
  right_inv x := by cases x <;> simp [mul_assoc, inv_mul_cancel₀ hu]

@[simp] theorem optionMulEquiv_none {F : Type*} [Field F] {u : F} (hu : u ≠ 0) :
    optionMulEquiv hu none = none := rfl

@[simp] theorem optionMulEquiv_some {F : Type*} [Field F] {u : F} (hu : u ≠ 0) (x : F) :
    optionMulEquiv hu (some x) = some (x * u) := rfl

private theorem hortonFactor_map_mul {F : Type*} [Field F] [Fintype F]
    (hq4 : Fintype.card F % 4 = 3) (hq3 : Fintype.card F ≠ 3) {β : F}
    (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1) {u : F} (hu : u ∈ qrSet F) (γ : F) :
    ((hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factor γ).map
        (optionMulEquiv hu.1).toEmbedding =
      (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factor (γ * u) := by
  classical
  set hS := (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1
  have hpartner_mul : ∀ {v : F} (hv : v ∈ qrSet F) (x : F) (hx : x ≠ 0),
      hS.partner (x * v) = hS.partner x * v := by
    intro v hv x hx
    rcases hS.mem_partner hx with ⟨z, hzqr, heq⟩
    have hmem : s(x * v, hS.partner x * v) ∈ hortonStarter β := by
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨z * v, qrSet_mul_qrSet hzqr hv, ?_⟩
        rw [h2, h1, mul_right_comm z β v]
      · refine ⟨z * v, qrSet_mul_qrSet hzqr hv, ?_⟩
        rw [h2, h1, Sym2.eq_swap, mul_right_comm z β v]
    exact (hS.mk_mem_iff_partner.mp hmem).2
  ext a b; rw [map_adj]; constructor
  · rintro ⟨a₀, b₀, hab, rfl, rfl⟩
    rw [IsGroupStarter.factor_adj] at hab ⊢
    rcases a₀ with _ | x
    · rw [IsGroupStarter.factorPartner_none] at hab; rw [← hab]; simp
    · by_cases hx : x = γ
      · subst hx; rw [IsGroupStarter.factorPartner_some_self] at hab; rw [← hab]; simp
      · have hxu : x * u ≠ γ * u := fun h ↦ hx (mul_right_cancel₀ hu.1 h)
        rw [IsGroupStarter.factorPartner_some_of_ne _ hx] at hab
        change hS.factorPartner (γ * u) (some (x * u)) = optionMulEquiv hu.1 b₀
        rw [← hab, optionMulEquiv_some, IsGroupStarter.factorPartner_some_of_ne _ hxu,
          Option.some.injEq, show x * u - γ * u = (x - γ) * u by ring,
          hpartner_mul hu (x - γ) (sub_ne_zero.mpr hx)]
        ring
  · intro hab
    refine ⟨(optionMulEquiv hu.1).symm a, (optionMulEquiv hu.1).symm b, ?_,
      (optionMulEquiv hu.1).apply_symm_apply a, (optionMulEquiv hu.1).apply_symm_apply b⟩
    rw [IsGroupStarter.factor_adj] at hab ⊢
    rcases a with _ | x
    · rw [IsGroupStarter.factorPartner_none] at hab; rw [← hab]
      simp [optionMulEquiv, mul_assoc, mul_inv_cancel₀ hu.1]
    · by_cases hxu : x = γ * u
      · subst hxu; rw [IsGroupStarter.factorPartner_some_self] at hab; rw [← hab]
        simp [optionMulEquiv, mul_assoc, mul_inv_cancel₀ hu.1]
      · have hxi : x * u⁻¹ ≠ γ :=
          fun h ↦ hxu (by rw [← h, mul_assoc, inv_mul_cancel₀ hu.1, mul_one])
        rw [IsGroupStarter.factorPartner_some_of_ne _ hxu] at hab
        simp only [optionMulEquiv, Equiv.coe_fn_symm_mk, Option.map_some]
        rw [← hab, IsGroupStarter.factorPartner_some_of_ne _ hxi, Option.map_some,
          Option.some.injEq, show x * u⁻¹ - γ = (x - γ * u) * u⁻¹ by
            rw [sub_mul, mul_assoc, mul_inv_cancel₀ hu.1, mul_one],
          hpartner_mul (qrSet_inv hu) (x - γ * u) (sub_ne_zero.mpr hxu),
          add_mul, mul_assoc, mul_inv_cancel₀ hu.1, mul_one]

/-- **Theorem 2.1 (Uniformity of `S_β` factorization)**: Let `|F| ≡ 3 (mod 4)` with `|F| ≠ 3`,
`y ∈ QR(F)`, and `β ∈ NQR(F) \ {-1}`. For any distinct `g, h ∈ F`, the union `F_g ⊔ F_h` is
isomorphic to `F_0 ⊔ F_y`. -/
theorem hortonFactor_union_iso {F : Type*} [Field F] [Fintype F]
    (hq4 : Fintype.card F % 4 = 3) (hq3 : Fintype.card F ≠ 3) {β y g h : F}
    (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1) (hy : y ∈ qrSet F) (hgh : g ≠ h) :
    Nonempty (((hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factor g ⊔
      (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factor h) ≃g
      ((hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factor 0 ⊔
      (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factor y)) := by
  classical
  set hS := (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1
  have hshift_eq : ∀ a b : F,
      (hS.factor a).map (optionAddEquiv b).toEmbedding = hS.factor (a + b) := fun a b ↦ by
    rw [hS.factor_eq_map_zero a, hS.factor_eq_map_zero (a + b), map_map]
    congr 1; ext v; cases v <;> simp [add_assoc]
  have hd0 : h - g ≠ 0 := sub_ne_zero.mpr hgh.symm
  have hdmem : h - g ∈ qrSet F ∪ nqrSet F := by rw [qrSet_union_nqrSet]; exact hd0
  have mk_iso : ∀ (γ₁ γ₂ γ₃ γ₄ : F) (e : Option F ≃ Option F),
      (hS.factor γ₁).map e.toEmbedding = hS.factor γ₃ →
      (hS.factor γ₂).map e.toEmbedding = hS.factor γ₄ →
      ((hS.factor γ₁ ⊔ hS.factor γ₂) ≃g (hS.factor γ₃ ⊔ hS.factor γ₄)) :=
    fun γ₁ γ₂ γ₃ γ₄ e he₁ he₂ ↦ ⟨e, fun {u v} ↦ by
      have hadj : ∀ (G : SimpleGraph (Option F)) (a b : Option F),
          (G.map e.toEmbedding).Adj (e a) (e b) ↔ G.Adj a b := fun G a b ↦ by
        rw [map_adj]; exact ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦
          e.injective hx ▸ e.injective hy ▸ hxy, fun h ↦ ⟨a, b, h, rfl, rfl⟩⟩
      rw [sup_adj, sup_adj, ← he₁, ← he₂, hadj, hadj]⟩
  rcases hdmem with hdqr | hdnqr
  · let u := y / (h - g)
    have hu := qrSet_div_qrSet hy hdqr
    exact ⟨(mk_iso g h 0 (h - g) (optionAddEquiv (-g))
      (by rw [hshift_eq, add_neg_cancel]) (by rw [hshift_eq]; congr 1; ring)).trans
      (mk_iso 0 (h - g) 0 y (optionMulEquiv hu.1)
        (by rw [hortonFactor_map_mul hq4 hq3 hβ hβ1 hu 0, zero_mul])
        (by rw [hortonFactor_map_mul hq4 hq3 hβ hβ1 hu (h - g), mul_comm (h - g),
          div_mul_cancel₀ y hd0]))⟩
  · have hndqr : g - h ∈ qrSet F :=
      (show g - h = -(h - g) by ring) ▸ (neg_mem_qrSet_iff hq4).mpr hdnqr
    let u := y / (g - h)
    have hu := qrSet_div_qrSet hy hndqr
    exact ⟨((mk_iso g h (g - h) 0 (optionAddEquiv (-h))
      (by rw [hshift_eq]; congr 1; ring) (by rw [hshift_eq, add_neg_cancel])).trans
      ⟨Equiv.refl _, fun {u v} ↦ by rw [sup_comm]; rfl⟩).trans
      (mk_iso 0 (g - h) 0 y (optionMulEquiv hu.1)
        (by rw [hortonFactor_map_mul hq4 hq3 hβ hβ1 hu 0, zero_mul])
        (by rw [hortonFactor_map_mul hq4 hq3 hβ hβ1 hu (g - h), mul_comm (g - h),
          div_mul_cancel₀ y (sub_ne_zero.mpr hgh)]))⟩

/-- The `1`-factorization induced by Horton's starter `S_β` is uniform for any `|F| ≡ 3 (mod 4)`,
`|F| ≠ 3`, and `β ∈ NQR(F) \ {-1}`. -/
theorem hortonFactor_isUniform {F : Type*} [Field F] [Fintype F]
    (hq4 : Fintype.card F % 4 = 3) (hq3 : Fintype.card F ≠ 3) {β : F}
    (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1) :
    IsUniformOneFactorization (⊤ : SimpleGraph (Option F))
      (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factor := by
  refine ⟨(hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.isKFactorization_factor, ?_⟩
  intro g h k m hgh hkm
  obtain ⟨φ₁⟩ := hortonFactor_union_iso hq4 hq3 hβ hβ1 one_mem_qrSet hgh
  obtain ⟨φ₂⟩ := hortonFactor_union_iso hq4 hq3 hβ hβ1 one_mem_qrSet hkm
  exact ⟨φ₁.trans φ₂.symm⟩

/-- Cosets of `QR(F)` in `Fˣ`: `quadCoset F 0 = qrSet F` and `quadCoset F 1 = nqrSet F`. -/
def quadCoset (F : Type*) [Field F] : Fin 2 → Set F
  | 0 => qrSet F
  | 1 => nqrSet F

@[simp, grind =] theorem quadCoset_zero (F : Type*) [Field F] : quadCoset F 0 = qrSet F := rfl
@[simp, grind =] theorem quadCoset_one (F : Type*) [Field F] : quadCoset F 1 = nqrSet F := rfl

/-- The quadratic cyclotomic number `(i, j) = |{x ∈ C_i : x + 1 ∈ C_j}|` of order `2` in a finite
field `F`. -/
noncomputable def quadCyclotomicNumber (F : Type*) [Field F] [Fintype F] (i j : Fin 2) : ℕ :=
  let _ := Classical.decPred fun x : F ↦ x ∈ quadCoset F i ∧ x + 1 ∈ quadCoset F j
  (Finset.univ.filter fun x : F ↦ x ∈ quadCoset F i ∧ x + 1 ∈ quadCoset F j).card

/-- Characterization of `quadCyclotomicNumber` as a `Set.ncard` cardinality. -/
theorem quadCyclotomicNumber_def (F : Type*) [Field F] [Fintype F] (i j : Fin 2) :
    quadCyclotomicNumber F i j =
      {x : F | x ∈ quadCoset F i ∧ x + 1 ∈ quadCoset F j}.ncard := by
  classical
  rw [quadCyclotomicNumber, Set.ncard_eq_toFinset_card']
  congr 1; ext x; simp

private theorem four_mul_quadCyclotomicNumber_eq {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (i j : Fin 2) :
    4 * (quadCyclotomicNumber F i j : ℤ) =
      ((Fintype.card F : ℤ) - 1) - 1 - (if j = 0 then 1 else -1) -
        (if i = 0 then 1 else -1) *
          (by classical exact quadraticChar F (-1)) -
        (if i = 0 then 1 else -1) * (if j = 0 then 1 else -1) := by
  classical
  let ε : Fin 2 → ℤ := fun k ↦ if k = 0 then 1 else -1
  let χ := quadraticChar F
  have hmem_iff : ∀ (k : Fin 2) (x : F), x ∈ quadCoset F k ↔ χ x = ε k := by
    intro k x; fin_cases k
    · change (x ≠ 0 ∧ IsSquare x) ↔ χ x = 1
      refine ⟨fun ⟨hx0, hsq⟩ ↦ (quadraticChar_one_iff_isSquare hx0).mpr hsq, fun hx1 ↦ ?_⟩
      have hx0 : x ≠ 0 := by rintro rfl; simp [χ] at hx1
      exact ⟨hx0, (quadraticChar_one_iff_isSquare hx0).mp hx1⟩
    · change ¬IsSquare x ↔ χ x = if (1 : Fin 2) = 0 then (1 : ℤ) else -1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [ite_eq_right h10]; exact quadraticChar_neg_one_iff_not_isSquare.symm
  have hterm : ∀ x : F,
      (1 + ε i * χ x) * (1 + ε j * χ (x + 1)) =
        (if x ∈ quadCoset F i ∧ x + 1 ∈ quadCoset F j then (4 : ℤ) else 0) +
        (if x = 0 then 1 + ε j else 0) +
        (if x = -1 then 1 + ε i * χ (-1) else 0) := by
    intro x
    have hεi : ε i = 1 ∨ ε i = -1 := by fin_cases i <;> simp [ε]
    have hεj : ε j = 1 ∨ ε j = -1 := by fin_cases j <;> simp [ε]
    by_cases hx0 : x = 0
    · subst hx0
      have hm : ¬ ((0 : F) ∈ quadCoset F i ∧ (0 + 1 : F) ∈ quadCoset F j) := by
        rintro ⟨hi, _⟩; have h0 := (hmem_iff i 0).mp hi; simp only [MulChar.map_zero, χ] at h0
        rcases hεi with h | h <;> rw [h] at h0 <;> cases h0
      have hm1 : (0 : F) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
      rw [ite_eq_right hm, ite_eq_left rfl, ite_eq_right hm1]; simp [χ]
    · by_cases hx1 : x = -1
      · subst hx1; have hx10 : (-1 : F) + 1 = 0 := by ring
        have hm : ¬ ((-1 : F) ∈ quadCoset F i ∧ (-1 + 1 : F) ∈ quadCoset F j) := by
          rintro ⟨_, hj⟩; have h0 := (hmem_iff j _).mp hj
          rw [hx10] at h0; simp only [MulChar.map_zero, χ] at h0
          rcases hεj with h | h <;> rw [h] at h0 <;> cases h0
        rw [ite_eq_right hm, ite_eq_right hx0, ite_eq_left rfl]; simp [hx10, χ]
      · have hxp0 : x + 1 ≠ 0 := fun h ↦ hx1 (eq_neg_of_add_eq_zero_left h)
        rcases quadraticChar_dichotomy hx0 with hcx | hcx <;>
          rcases quadraticChar_dichotomy hxp0 with hcxp | hcxp <;>
          rcases hεi with hi | hi <;> rcases hεj with hj | hj <;>
          simp [hmem_iff, hx0, hx1, hi, hj, hcx, hcxp, χ]
  have hsum1 :
      ∑ x : F, (1 + ε i * χ x) * (1 + ε j * χ (x + 1)) =
        4 * (quadCyclotomicNumber F i j : ℤ) + (1 + ε j) + (1 + ε i * χ (-1)) := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hcard_set :
        ∑ x : F, (if x ∈ quadCoset F i ∧ x + 1 ∈ quadCoset F j then (4 : ℤ) else 0) =
          4 * (quadCyclotomicNumber F i j : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, quadCyclotomicNumber_def,
        Set.ncard_eq_toFinset_card']
      have hcard_eq : (Finset.filter (fun x ↦ x ∈ quadCoset F i ∧ x + 1 ∈ quadCoset F j)
            Finset.univ).card =
          ({x : F | x ∈ quadCoset F i ∧ x + 1 ∈ quadCoset F j} : Set F).toFinset.card := by
        congr 1; ext x; simp
      rw [hcard_eq]
    rw [hcard_set]
  have hsum2 :
      ∑ x : F, (1 + ε i * χ x) * (1 + ε j * χ (x + 1)) =
        (Fintype.card F : ℤ) - ε i * ε j := by
    have hexp : ∀ x : F, (1 + ε i * χ x) * (1 + ε j * χ (x + 1)) =
        1 + ε i * χ x + ε j * χ (x + 1) + (ε i * ε j) * χ (x * (x + 1)) := fun x ↦ by
      rw [map_mul]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum]
    have hs1 : ∑ x : F, χ x = 0 := quadraticChar_sum_zero hF
    have hs2 : ∑ x : F, χ (x + 1) = 0 := by
      change ∑ x : F, χ ((Equiv.addRight (1 : F)) x) = 0
      rw [Equiv.sum_comp (Equiv.addRight (1 : F)) (fun y ↦ χ y)]
      exact quadraticChar_sum_zero hF
    have hs3 : ∑ x : F, χ (x * (x + 1)) = -1 := by
      simpa only [one_mul, MulChar.map_one] using
        FiniteField.sum_quadraticChar_mul_linear_of_ne_zero hF (1 : F) one_ne_zero
    rw [hs1, hs2, hs3]; ring
  linarith

/-- **Remark 1 (Table VII.8.50, `f` odd / `|F| ≡ 3 (mod 4)`)**:
Let `f = (|F| - 1) / 2` be odd (`|F| ≡ 3 (mod 4)`). Then
`(0, 0) = (f - 1) / 2`, `(0, 1) = (f + 1) / 2`, `(1, 0) = (f - 1) / 2`, and
`(1, 1) = (f - 1) / 2`. -/
theorem quadCyclotomicNumber_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    (hq4 : Fintype.card F % 4 = 3) :
    let f := (Fintype.card F - 1) / 2
    quadCyclotomicNumber F 0 0 = (f - 1) / 2 ∧
    quadCyclotomicNumber F 0 1 = (f + 1) / 2 ∧
    quadCyclotomicNumber F 1 0 = (f - 1) / 2 ∧
    quadCyclotomicNumber F 1 1 = (f - 1) / 2 := by
  classical
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_three hq4
  have hchi : quadraticChar F (-1) = -1 :=
    FiniteField.quadraticChar_neg_one_of_card_mod_four_eq_three hq4
  have h00 := four_mul_quadCyclotomicNumber_eq hF 0 0
  have h01 := four_mul_quadCyclotomicNumber_eq hF 0 1
  have h10 := four_mul_quadCyclotomicNumber_eq hF 1 0
  have h11 := four_mul_quadCyclotomicNumber_eq hF 1 1
  have h1ne0 : ¬((1 : Fin 2) = 0) := by decide
  simp only [↓reduceIte, h1ne0, hchi] at h00 h01 h10 h11
  dsimp only
  have h3le : 3 ≤ Fintype.card F := by have := Fintype.one_lt_card (α := F); omega
  set k := Fintype.card F / 4
  have hk : Fintype.card F = 4 * k + 3 := by omega
  rw [hk] at h00 h01 h10 h11 ⊢
  have hf_eq : (4 * k + 3 - 1) / 2 = 2 * k + 1 := by omega
  rw [hf_eq]
  push_cast at h00 h01 h10 h11
  have h00' : quadCyclotomicNumber F 0 0 = k := by
    have : (quadCyclotomicNumber F 0 0 : ℤ) = (k : ℤ) := by linarith
    exact Int.ofNat.inj this
  have h01' : quadCyclotomicNumber F 0 1 = k + 1 := by
    have : (quadCyclotomicNumber F 0 1 : ℤ) = (k : ℤ) + 1 := by linarith
    exact Int.ofNat.inj this
  have h10' : quadCyclotomicNumber F 1 0 = k := by
    have : (quadCyclotomicNumber F 1 0 : ℤ) = (k : ℤ) := by linarith
    exact Int.ofNat.inj this
  have h11' : quadCyclotomicNumber F 1 1 = k := by
    have : (quadCyclotomicNumber F 1 1 : ℤ) = (k : ℤ) := by linarith
    exact Int.ofNat.inj this
  omega

/-- **Remark 1 (Table VII.8.50, `f` even / `|F| ≡ 1 (mod 4)`)**:
Let `f = (|F| - 1) / 2` be even (`|F| ≡ 1 (mod 4)`). Then
`(0, 0) = (f - 2) / 2`, `(0, 1) = f / 2`, `(1, 0) = f / 2`, and `(1, 1) = f / 2`. -/
theorem quadCyclotomicNumber_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    (hq4 : Fintype.card F % 4 = 1) :
    let f := (Fintype.card F - 1) / 2
    quadCyclotomicNumber F 0 0 = (f - 2) / 2 ∧
    quadCyclotomicNumber F 0 1 = f / 2 ∧
    quadCyclotomicNumber F 1 0 = f / 2 ∧
    quadCyclotomicNumber F 1 1 = f / 2 := by
  classical
  have hF : ringChar F ≠ 2 := fun h2 ↦ by have := FiniteField.even_card_of_char_two h2; omega
  have hchi : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  have h00 := four_mul_quadCyclotomicNumber_eq hF 0 0
  have h01 := four_mul_quadCyclotomicNumber_eq hF 0 1
  have h10 := four_mul_quadCyclotomicNumber_eq hF 1 0
  have h11 := four_mul_quadCyclotomicNumber_eq hF 1 1
  have h1ne0 : ¬((1 : Fin 2) = 0) := by decide
  simp only [↓reduceIte, h1ne0, hchi] at h00 h01 h10 h11
  dsimp only
  have h5le : 5 ≤ Fintype.card F := by have := Fintype.one_lt_card (α := F); omega
  set k := Fintype.card F / 4
  have hk : Fintype.card F = 4 * k + 1 := by omega
  have hk1 : 1 ≤ k := by omega
  rw [hk] at h00 h01 h10 h11 ⊢
  have hf_eq : (4 * k + 1 - 1) / 2 = 2 * k := by omega
  rw [hf_eq]
  push_cast at h00 h01 h10 h11
  have h00' : quadCyclotomicNumber F 0 0 = k - 1 := by
    have h4 : 4 * (quadCyclotomicNumber F 0 0 : ℤ) = 4 * ((k : ℤ) - 1) := by linarith
    have h1 : (quadCyclotomicNumber F 0 0 : ℤ) = (k : ℤ) - 1 := by linarith
    have h2 : ((quadCyclotomicNumber F 0 0 : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hk1]; exact h1
    exact Int.ofNat.inj h2
  have h01' : quadCyclotomicNumber F 0 1 = k := by
    have : (quadCyclotomicNumber F 0 1 : ℤ) = (k : ℤ) := by linarith
    exact Int.ofNat.inj this
  have h10' : quadCyclotomicNumber F 1 0 = k := by
    have : (quadCyclotomicNumber F 1 0 : ℤ) = (k : ℤ) := by linarith
    exact Int.ofNat.inj this
  have h11' : quadCyclotomicNumber F 1 1 = k := by
    have : (quadCyclotomicNumber F 1 1 : ℤ) = (k : ℤ) := by linarith
    exact Int.ofNat.inj this
  omega

end HortonStarters

/-! ### 4. Concrete Non-Vacuity Benchmarks -/

section Witnesses

private theorem zmod7_not_sq_three (y : ZMod 7) : (3 : ZMod 7) ≠ y * y := by
  fin_cases y <;> decide

private theorem zmod7_not_sq_five (y : ZMod 7) : (5 : ZMod 7) ≠ y * y := by
  fin_cases y <;> decide

/-- Non-vacuity benchmark on `ZMod 7`: `β = 3 ∈ NQR(7) \ {-1}` gives a strong starter
`hortonStarter (3 : ZMod 7)`, orthogonal to `-hortonStarter 3`, orthogonal to `hortonStarter 5`,
inducing a uniform `1`-factorization of `K₈`. -/
theorem witness_horton_zmod_seven :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    IsStrongStarter (hortonStarter (3 : ZMod 7)) ∧
    AreOrthogonalStarters (hortonStarter (3 : ZMod 7)) (negStarter (hortonStarter (3 : ZMod 7))) ∧
    AreOrthogonalStarters (hortonStarter (3 : ZMod 7)) (hortonStarter (5 : ZMod 7)) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hq4 : Fintype.card (ZMod 7) % 4 = 3 := by rw [ZMod.card]
  have hq3 : Fintype.card (ZMod 7) ≠ 3 := by rw [ZMod.card]; decide
  have h3nqr : (3 : ZMod 7) ∈ nqrSet (ZMod 7) := fun ⟨y, hy⟩ ↦ zmod7_not_sq_three y hy
  have h5nqr : (5 : ZMod 7) ∈ nqrSet (ZMod 7) := fun ⟨y, hy⟩ ↦ zmod7_not_sq_five y hy
  have hS3 := hortonStarter_isStrongStarter hq4 hq3 h3nqr (by decide)
  exact ⟨hS3, hS3.areOrthogonalStarters_negStarter,
    hortonStarter_orthogonal hq4 hq3 h3nqr (by decide) h5nqr (by decide) (by decide)⟩

end Witnesses

end Papers.arxiv_2108_01209
