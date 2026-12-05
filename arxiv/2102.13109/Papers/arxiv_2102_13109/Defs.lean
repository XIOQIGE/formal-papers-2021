module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Monotone and cone preserving mappings on posets",
arXiv:2102.13109 (staged LaTeX source dated 2021-02-25), https://arxiv.org/abs/2102.13109.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Definitions and Concrete Posets for `arXiv:2102.13109`

Foundational definitions, filter-lattice carrier characterizations, and finite concrete posets
from Ivan Chajda and Helmut Länger, *Monotone and cone preserving mappings on posets*
(`main.tex`, `arXiv:2102.13109`):

1. **Cones and two-element point-modification maps**: lower and upper cones `lowerCone` (`L(A)`),
   `upperCone` (`U(A)`), strict cones `strictLowerCone` (`L*(a)`), `strictUpperCone` (`U*(a)`),
   and the two-element update map `twoElemMap` (`f_{ab}`).
2. **Filter lattice**: carrier identities for `(UpperSet P)ᵒᵈ`, representing the complete lattice
   $(\mathrm{Fil}\,\mathbf{P}, \subseteq)$ of upper sets under inclusion directly on Mathlib's
   canonical type.
3. **Five-element diamond-topped poset (`Fig1El`)**: concrete 5-element poset with
   `a, b < c, d < top`, `a ∥ b`, `c ∥ d`, together with the maps `fig1UcpMap` and `fig1NonUcpMap`.
4. **Six-element double-diamond poset (`Fig3El`)**: concrete 6-element poset with
   `zero < a, b < c, d < one`, `a ∥ b`, `c ∥ d`, together with the map `fig3Map`.

## Main declarations

- **Cones and two-element map**: `Papers.arxiv_2102_13109.lowerCone`,
  `Papers.arxiv_2102_13109.lowerCone_def`, `Papers.arxiv_2102_13109.mem_lowerCone_iff`,
  `Papers.arxiv_2102_13109.lowerCone_singleton_eq_Iic`,
  `Papers.arxiv_2102_13109.lowerCone_pair_eq_inter_Iic`,
  `Papers.arxiv_2102_13109.upperCone`, `Papers.arxiv_2102_13109.upperCone_def`,
  `Papers.arxiv_2102_13109.mem_upperCone_iff`,
  `Papers.arxiv_2102_13109.upperCone_singleton_eq_Ici`,
  `Papers.arxiv_2102_13109.upperCone_pair_eq_inter_Ici`,
  `Papers.arxiv_2102_13109.strictLowerCone`, `Papers.arxiv_2102_13109.strictLowerCone_def`,
  `Papers.arxiv_2102_13109.mem_strictLowerCone_iff`,
  `Papers.arxiv_2102_13109.strictLowerCone_eq_Iio`,
  `Papers.arxiv_2102_13109.strictUpperCone`, `Papers.arxiv_2102_13109.strictUpperCone_def`,
  `Papers.arxiv_2102_13109.mem_strictUpperCone_iff`,
  `Papers.arxiv_2102_13109.strictUpperCone_eq_Ioi`,
  `Papers.arxiv_2102_13109.twoElemMap`, `Papers.arxiv_2102_13109.twoElemMap_def`,
  `Papers.arxiv_2102_13109.twoElemMap_apply_self`,
  `Papers.arxiv_2102_13109.twoElemMap_apply_of_ne`,
  `Papers.arxiv_2102_13109.twoElemMap_apply_eq_ite`.
- **Filter lattice carrier lemmas**: `Papers.arxiv_2102_13109.filLattice_le_iff`,
  `Papers.arxiv_2102_13109.filLattice_bot_coe`,
  `Papers.arxiv_2102_13109.filLattice_top_coe`, `Papers.arxiv_2102_13109.filLattice_iSup_coe`,
  `Papers.arxiv_2102_13109.filLattice_iInf_coe`,
  `Papers.arxiv_2102_13109.filLattice_sSup_coe`,
  `Papers.arxiv_2102_13109.filLattice_sInf_coe`.
- **Example 2.4 (`Fig. 1`) poset and maps**: `Papers.arxiv_2102_13109.Fig1El`,
  `Papers.arxiv_2102_13109.Fig1El.equivFin5`, `Papers.arxiv_2102_13109.Fig1El.instFintype`,
  `Papers.arxiv_2102_13109.Fig1El.rank`, `Papers.arxiv_2102_13109.Fig1El.instPartialOrder`,
  `Papers.arxiv_2102_13109.Fig1El.instDecidableLE`,
  `Papers.arxiv_2102_13109.Fig1El.instDecidableLT`, `Papers.arxiv_2102_13109.fig1UcpMap`,
  `Papers.arxiv_2102_13109.fig1NonUcpMap`,
  `Papers.arxiv_2102_13109.fig1NonUcpMap_eq_twoElemMap`.
- **Example 5.5 (`Fig. 3`) poset and map**: `Papers.arxiv_2102_13109.Fig3El`,
  `Papers.arxiv_2102_13109.Fig3El.equivFin6`, `Papers.arxiv_2102_13109.Fig3El.instFintype`,
  `Papers.arxiv_2102_13109.Fig3El.rank`, `Papers.arxiv_2102_13109.Fig3El.instPartialOrder`,
  `Papers.arxiv_2102_13109.Fig3El.instDecidableLE`,
  `Papers.arxiv_2102_13109.Fig3El.instDecidableLT`, `Papers.arxiv_2102_13109.fig3Map`.

## Source correspondence

- `main.tex`:
  - Section 2 (lines 72–77): `lowerCone`, `upperCone`, `strictLowerCone`, `strictUpperCone`.
  - Section 2, Remark 2.1 (lines 79–86): `filLattice_le_iff`, `filLattice_bot_coe`,
    `filLattice_top_coe`, `filLattice_iSup_coe`, `filLattice_iInf_coe`, `filLattice_sSup_coe`,
    `filLattice_sInf_coe`.
  - Section 2, Example 2.4 / Fig. 1 (lines 151–201): `Fig1El`, `fig1UcpMap`, `fig1NonUcpMap`.
  - Section 3 (lines 218–226): `twoElemMap`.
  - Section 5, Example 5.5 / Fig. 3 (lines 567–610): `Fig3El`, `fig3Map`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_13109

/-! ### Cones and two-element point-modification maps -/

section ConesAndTwoElemMap

/-- The lower cone $\{x \in P \mid \forall a \in A,\; x \le a\}$ of a subset `A : Set P` in an
ordered type `(P, ≤)`. -/
def lowerCone {P : Type*} [LE P] (A : Set P) : Set P :=
  lowerBounds A

/-- Definitional unfolding of `lowerCone`. -/
theorem lowerCone_def {P : Type*} [LE P] (A : Set P) :
    lowerCone A = lowerBounds A := by
  rfl

/-- Membership characterization of `lowerCone`. -/
@[simp, grind =]
theorem mem_lowerCone_iff {P : Type*} [LE P] {A : Set P} {x : P} :
    x ∈ lowerCone A ↔ ∀ a ∈ A, x ≤ a :=
  ⟨fun h _ ha ↦ h ha, fun h _ ha ↦ h _ ha⟩

/-- The principal lower cone `lowerCone {a}` coincides with `Set.Iic a`. -/
theorem lowerCone_singleton_eq_Iic {P : Type*} [Preorder P] (a : P) :
    lowerCone ({a} : Set P) = Set.Iic a :=
  lowerBounds_singleton

/-- The binary lower cone `lowerCone {a, b}` coincides with `Set.Iic a ∩ Set.Iic b`. -/
theorem lowerCone_pair_eq_inter_Iic {P : Type*} [Preorder P] (a b : P) :
    lowerCone ({a, b} : Set P) = Set.Iic a ∩ Set.Iic b := by
  ext x
  simp

/-- The upper cone $\{x \in P \mid \forall a \in A,\; a \le x\}$ of a subset `A : Set P` in an
ordered type `(P, ≤)`. -/
def upperCone {P : Type*} [LE P] (A : Set P) : Set P :=
  upperBounds A

/-- Definitional unfolding of `upperCone`. -/
theorem upperCone_def {P : Type*} [LE P] (A : Set P) :
    upperCone A = upperBounds A := by
  rfl

/-- Membership characterization of `upperCone`. -/
@[simp, grind =]
theorem mem_upperCone_iff {P : Type*} [LE P] {A : Set P} {x : P} :
    x ∈ upperCone A ↔ ∀ a ∈ A, a ≤ x :=
  ⟨fun h _ ha ↦ h ha, fun h _ ha ↦ h _ ha⟩

/-- The principal upper cone `upperCone {a}` coincides with `Set.Ici a`. -/
theorem upperCone_singleton_eq_Ici {P : Type*} [Preorder P] (a : P) :
    upperCone ({a} : Set P) = Set.Ici a :=
  upperBounds_singleton

/-- The binary upper cone `upperCone {a, b}` coincides with `Set.Ici a ∩ Set.Ici b`. -/
theorem upperCone_pair_eq_inter_Ici {P : Type*} [Preorder P] (a b : P) :
    upperCone ({a, b} : Set P) = Set.Ici a ∩ Set.Ici b := by
  ext x
  simp

/-- The strict lower cone `lowerCone {a} \ {a}` of an element `a : P`. -/
def strictLowerCone {P : Type*} [LE P] (a : P) : Set P :=
  lowerCone {a} \ {a}

/-- Definitional unfolding of `strictLowerCone`. -/
theorem strictLowerCone_def {P : Type*} [LE P] (a : P) :
    strictLowerCone a = lowerCone {a} \ {a} := by
  rfl

/-- Membership characterization of `strictLowerCone`. -/
@[simp, grind =]
theorem mem_strictLowerCone_iff {P : Type*} [LE P] {a x : P} :
    x ∈ strictLowerCone a ↔ x ≤ a ∧ x ≠ a := by
  simp [strictLowerCone_def]

/-- In a partial order, `strictLowerCone a` coincides with `Set.Iio a`. -/
theorem strictLowerCone_eq_Iio {P : Type*} [PartialOrder P] (a : P) :
    strictLowerCone a = Set.Iio a := by
  ext x
  simp [lt_iff_le_and_ne]

/-- The strict upper cone `upperCone {a} \ {a}` of an element `a : P`. -/
def strictUpperCone {P : Type*} [LE P] (a : P) : Set P :=
  upperCone {a} \ {a}

/-- Definitional unfolding of `strictUpperCone`. -/
theorem strictUpperCone_def {P : Type*} [LE P] (a : P) :
    strictUpperCone a = upperCone {a} \ {a} := by
  rfl

/-- Membership characterization of `strictUpperCone`. -/
@[simp, grind =]
theorem mem_strictUpperCone_iff {P : Type*} [LE P] {a x : P} :
    x ∈ strictUpperCone a ↔ a ≤ x ∧ x ≠ a := by
  simp [strictUpperCone_def]

/-- In a partial order, `strictUpperCone a` coincides with `Set.Ioi a`. -/
theorem strictUpperCone_eq_Ioi {P : Type*} [PartialOrder P] (a : P) :
    strictUpperCone a = Set.Ioi a := by
  ext x
  simp [lt_iff_le_and_ne, ne_comm]

/-- The endomap on `P` sending `a` to `b` and fixing every `x ≠ a`. -/
noncomputable def twoElemMap {P : Type*} (a b : P) : P → P :=
  @Function.update P (fun _ ↦ P) (Classical.decEq P) id a b

/-- Definitional unfolding of `twoElemMap`. -/
theorem twoElemMap_def {P : Type*} (a b : P) :
    twoElemMap a b = @Function.update P (fun _ ↦ P) (Classical.decEq P) id a b := by
  rfl

/-- Evaluation of `twoElemMap a b` at `a`. -/
@[simp, grind =]
theorem twoElemMap_apply_self {P : Type*} (a b : P) :
    twoElemMap a b a = b :=
  @Function.update_self P (fun _ ↦ P) (Classical.decEq P) a b id

/-- Evaluation of `twoElemMap a b` away from `a`. -/
@[simp, grind =]
theorem twoElemMap_apply_of_ne {P : Type*} {a b x : P} (h : x ≠ a) :
    twoElemMap a b x = x :=
  @Function.update_of_ne P (fun _ ↦ P) (Classical.decEq P) x a h b id

/-- Conditional formula for `twoElemMap a b x` when equality on `P` is decidable. -/
theorem twoElemMap_apply_eq_ite {P : Type*} [DecidableEq P] (a b x : P) :
    twoElemMap a b x = if x = a then b else x := by
  by_cases h : x = a
  · simp [h]
  · simp [h]

end ConesAndTwoElemMap

/-! ### Filter lattice carrier identities -/

section FilterLattice

variable {P : Type*} [LE P]

/-- In `(UpperSet P)ᵒᵈ`, the order coincides with subset inclusion of underlying upper sets. -/
theorem filLattice_le_iff {F G : (UpperSet P)ᵒᵈ} :
    F ≤ G ↔
      ((OrderDual.ofDual F : UpperSet P) : Set P) ⊆
        ((OrderDual.ofDual G : UpperSet P) : Set P) :=
  Iff.rfl

/-- In `(UpperSet P)ᵒᵈ`, the bottom element has underlying set `∅`. -/
theorem filLattice_bot_coe :
    ((OrderDual.ofDual (⊥ : (UpperSet P)ᵒᵈ) : UpperSet P) : Set P) = ∅ :=
  rfl

/-- In `(UpperSet P)ᵒᵈ`, the top element has underlying set `Set.univ`. -/
theorem filLattice_top_coe :
    ((OrderDual.ofDual (⊤ : (UpperSet P)ᵒᵈ) : UpperSet P) : Set P) = Set.univ :=
  rfl

/-- In `(UpperSet P)ᵒᵈ`, indexed suprema have carrier equal to the set-theoretic union of
carriers. -/
theorem filLattice_iSup_coe {ι : Sort*} (F : ι → (UpperSet P)ᵒᵈ) :
    ((OrderDual.ofDual (⨆ i, F i : (UpperSet P)ᵒᵈ) : UpperSet P) : Set P) =
      ⋃ i, ((OrderDual.ofDual (F i) : UpperSet P) : Set P) := by
  simp

/-- In `(UpperSet P)ᵒᵈ`, indexed infima have carrier equal to the set-theoretic intersection of
carriers. -/
theorem filLattice_iInf_coe {ι : Sort*} (F : ι → (UpperSet P)ᵒᵈ) :
    ((OrderDual.ofDual (⨅ i, F i : (UpperSet P)ᵒᵈ) : UpperSet P) : Set P) =
      ⋂ i, ((OrderDual.ofDual (F i) : UpperSet P) : Set P) := by
  simp

/-- In `(UpperSet P)ᵒᵈ`, set suprema have carrier equal to the set-theoretic union of carriers. -/
theorem filLattice_sSup_coe (S : Set (UpperSet P)ᵒᵈ) :
    ((OrderDual.ofDual (sSup S : (UpperSet P)ᵒᵈ) : UpperSet P) : Set P) =
      ⋃ F ∈ S, ((OrderDual.ofDual F : UpperSet P) : Set P) := by
  ext x
  simp

/-- In `(UpperSet P)ᵒᵈ`, set infima have carrier equal to the set-theoretic intersection of
carriers. -/
theorem filLattice_sInf_coe (S : Set (UpperSet P)ᵒᵈ) :
    ((OrderDual.ofDual (sInf S : (UpperSet P)ᵒᵈ) : UpperSet P) : Set P) =
      ⋂ F ∈ S, ((OrderDual.ofDual F : UpperSet P) : Set P) := by
  ext x
  simp

end FilterLattice

/-! ### Five-element poset with two minimal and two intermediate elements -/

/-- Elements of the five-element poset with minimal elements `a, b`, intermediate elements
`c, d`, and top element `top` (`a, b < c, d < top`, `a ∥ b`, `c ∥ d`). -/
inductive Fig1El
  /-- First minimal element `a`. -/
  | a
  /-- Second minimal element `b`. -/
  | b
  /-- First intermediate element `c`. -/
  | c
  /-- Second intermediate element `d`. -/
  | d
  /-- Greatest element `1`. -/
  | top
  deriving DecidableEq

namespace Fig1El

/-- Explicit bijection between `Fig1El` and `Fin 5`. -/
def equivFin5 : Fig1El ≃ Fin 5 where
  toFun
    | .a => 0
    | .b => 1
    | .c => 2
    | .d => 3
    | .top => 4
  invFun
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .b
    | ⟨2, _⟩ => .c
    | ⟨3, _⟩ => .d
    | ⟨4, _⟩ => .top
  left_inv x := by cases x <;> rfl
  right_inv
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
    | ⟨_ + 5, hn⟩ => absurd hn (by omega)

@[simp] theorem equivFin5_a : equivFin5 .a = 0 := by rfl
@[simp] theorem equivFin5_b : equivFin5 .b = 1 := by rfl
@[simp] theorem equivFin5_c : equivFin5 .c = 2 := by rfl
@[simp] theorem equivFin5_d : equivFin5 .d = 3 := by rfl
@[simp] theorem equivFin5_top : equivFin5 .top = 4 := by rfl

@[simp] theorem equivFin5_symm_zero : equivFin5.symm 0 = .a := by rfl
@[simp] theorem equivFin5_symm_one : equivFin5.symm 1 = .b := by rfl
@[simp] theorem equivFin5_symm_two : equivFin5.symm 2 = .c := by rfl
@[simp] theorem equivFin5_symm_three : equivFin5.symm 3 = .d := by rfl
@[simp] theorem equivFin5_symm_four : equivFin5.symm 4 = .top := by rfl

/-- `Fig1El` is a finite type of cardinality `5`. -/
instance instFintype : Fintype Fig1El :=
  Fintype.ofEquiv (Fin 5) equivFin5.symm

/-- Layer rank on `Fig1El` (`a, b ↦ 0`, `c, d ↦ 1`, `top ↦ 2`). -/
@[expose] def rank : Fig1El → ℕ
  | .a | .b => 0
  | .c | .d => 1
  | .top => 2

@[simp] theorem rank_a : rank .a = 0 := rfl
@[simp] theorem rank_b : rank .b = 0 := rfl
@[simp] theorem rank_c : rank .c = 1 := rfl
@[simp] theorem rank_d : rank .d = 1 := rfl
@[simp] theorem rank_top : rank .top = 2 := rfl

/-- Partial order on `Fig1El` satisfying `a, b < c, d < top`, `a ∥ b`, and `c ∥ d`. -/
instance instPartialOrder : PartialOrder Fig1El where
  le x y := x = y ∨ x.rank < y.rank
  lt x y := x.rank < y.rank
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (Nat.lt_trans hxy hyz)
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | hyx)
      · exact Nat.lt_irrefl _ h
      · exact Nat.lt_asymm h hyx
    · rintro ⟨rfl | h, hnyx⟩
      · exact absurd (Or.inl rfl) hnyx
      · exact h
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exact absurd hyx (Nat.lt_asymm hxy)

/-- Decidability of `≤` on `Fig1El`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig1El → Fig1El → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ x.rank < y.rank))

/-- Decidability of `<` on `Fig1El`. -/
instance instDecidableLT : DecidableRel (· < · : Fig1El → Fig1El → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.rank < y.rank))

@[simp]
theorem le_iff {x y : Fig1El} : x ≤ y ↔ x = y ∨ x.rank < y.rank :=
  Iff.rfl

@[simp]
theorem lt_iff {x y : Fig1El} : x < y ↔ x.rank < y.rank :=
  Iff.rfl

/-- `a < c` in `Fig1El`. -/
theorem a_lt_c : Fig1El.a < Fig1El.c := by decide

/-- `a < d` in `Fig1El`. -/
theorem a_lt_d : Fig1El.a < Fig1El.d := by decide

/-- `b < c` in `Fig1El`. -/
theorem b_lt_c : Fig1El.b < Fig1El.c := by decide

/-- `b < d` in `Fig1El`. -/
theorem b_lt_d : Fig1El.b < Fig1El.d := by decide

/-- `c < top` in `Fig1El`. -/
theorem c_lt_top : Fig1El.c < Fig1El.top := by decide

/-- `d < top` in `Fig1El`. -/
theorem d_lt_top : Fig1El.d < Fig1El.top := by decide

/-- `a` and `b` are incomparable in `Fig1El`. -/
theorem incomp_a_b : ¬ Fig1El.a ≤ Fig1El.b ∧ ¬ Fig1El.b ≤ Fig1El.a := by decide

/-- `c` and `d` are incomparable in `Fig1El`. -/
theorem incomp_c_d : ¬ Fig1El.c ≤ Fig1El.d ∧ ¬ Fig1El.d ≤ Fig1El.c := by decide

end Fig1El

/-- The upper-cone-preserving endomap on `Fig1El` sending `{a, b, c}` to `c` and `{d, top}` to
`top`. -/
@[expose] def fig1UcpMap : Fig1El → Fig1El
  | .a | .b | .c => .c
  | .d | .top => .top

@[simp] theorem fig1UcpMap_a : fig1UcpMap .a = .c := rfl
@[simp] theorem fig1UcpMap_b : fig1UcpMap .b = .c := rfl
@[simp] theorem fig1UcpMap_c : fig1UcpMap .c = .c := rfl
@[simp] theorem fig1UcpMap_d : fig1UcpMap .d = .top := rfl
@[simp] theorem fig1UcpMap_top : fig1UcpMap .top = .top := rfl

/-- The monotone endomap on `Fig1El` sending `a` to `b` and fixing all other elements (failing
upper cone preservation). -/
@[expose] def fig1NonUcpMap : Fig1El → Fig1El
  | .a => .b
  | .b => .b
  | .c => .c
  | .d => .d
  | .top => .top

@[simp] theorem fig1NonUcpMap_a : fig1NonUcpMap .a = .b := rfl
@[simp] theorem fig1NonUcpMap_b : fig1NonUcpMap .b = .b := rfl
@[simp] theorem fig1NonUcpMap_c : fig1NonUcpMap .c = .c := rfl
@[simp] theorem fig1NonUcpMap_d : fig1NonUcpMap .d = .d := rfl
@[simp] theorem fig1NonUcpMap_top : fig1NonUcpMap .top = .top := rfl

/-- `fig1NonUcpMap` coincides with `twoElemMap Fig1El.a Fig1El.b`. -/
theorem fig1NonUcpMap_eq_twoElemMap :
    fig1NonUcpMap = twoElemMap Fig1El.a Fig1El.b := by
  ext x
  cases x <;> simp

/-! ### Six-element poset with bottom, two pairs of incomparable elements, and top -/

/-- Elements of the six-element poset with bottom `zero`, lower incomparable pair `a, b`, upper
incomparable pair `c, d`, and top `one` (`zero < a, b < c, d < one`, `a ∥ b`, `c ∥ d`). -/
inductive Fig3El
  /-- Least element `0`. -/
  | zero
  /-- First lower intermediate element `a`. -/
  | a
  /-- Second lower intermediate element `b`. -/
  | b
  /-- First upper intermediate element `c`. -/
  | c
  /-- Second upper intermediate element `d`. -/
  | d
  /-- Greatest element `1`. -/
  | one
  deriving DecidableEq

namespace Fig3El

/-- Explicit bijection between `Fig3El` and `Fin 6`. -/
def equivFin6 : Fig3El ≃ Fin 6 where
  toFun
    | .zero => 0
    | .a => 1
    | .b => 2
    | .c => 3
    | .d => 4
    | .one => 5
  invFun
    | ⟨0, _⟩ => .zero
    | ⟨1, _⟩ => .a
    | ⟨2, _⟩ => .b
    | ⟨3, _⟩ => .c
    | ⟨4, _⟩ => .d
    | ⟨5, _⟩ => .one
  left_inv x := by cases x <;> rfl
  right_inv
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
    | ⟨_ + 6, hn⟩ => absurd hn (by omega)

@[simp] theorem equivFin6_zero : equivFin6 .zero = 0 := by rfl
@[simp] theorem equivFin6_a : equivFin6 .a = 1 := by rfl
@[simp] theorem equivFin6_b : equivFin6 .b = 2 := by rfl
@[simp] theorem equivFin6_c : equivFin6 .c = 3 := by rfl
@[simp] theorem equivFin6_d : equivFin6 .d = 4 := by rfl
@[simp] theorem equivFin6_one : equivFin6 .one = 5 := by rfl

@[simp] theorem equivFin6_symm_zero : equivFin6.symm 0 = .zero := by rfl
@[simp] theorem equivFin6_symm_one : equivFin6.symm 1 = .a := by rfl
@[simp] theorem equivFin6_symm_two : equivFin6.symm 2 = .b := by rfl
@[simp] theorem equivFin6_symm_three : equivFin6.symm 3 = .c := by rfl
@[simp] theorem equivFin6_symm_four : equivFin6.symm 4 = .d := by rfl
@[simp] theorem equivFin6_symm_five : equivFin6.symm 5 = .one := by rfl

/-- `Fig3El` is a finite type of cardinality `6`. -/
instance instFintype : Fintype Fig3El :=
  Fintype.ofEquiv (Fin 6) equivFin6.symm

/-- Layer rank on `Fig3El` (`zero ↦ 0`, `a, b ↦ 1`, `c, d ↦ 2`, `one ↦ 3`). -/
@[expose] def rank : Fig3El → ℕ
  | .zero => 0
  | .a | .b => 1
  | .c | .d => 2
  | .one => 3

@[simp] theorem rank_zero : rank .zero = 0 := rfl
@[simp] theorem rank_a : rank .a = 1 := rfl
@[simp] theorem rank_b : rank .b = 1 := rfl
@[simp] theorem rank_c : rank .c = 2 := rfl
@[simp] theorem rank_d : rank .d = 2 := rfl
@[simp] theorem rank_one : rank .one = 3 := rfl

/-- Partial order on `Fig3El` satisfying `zero < a, b < c, d < one`, `a ∥ b`, and `c ∥ d`. -/
instance instPartialOrder : PartialOrder Fig3El where
  le x y := x = y ∨ x.rank < y.rank
  lt x y := x.rank < y.rank
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (Nat.lt_trans hxy hyz)
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | hyx)
      · exact Nat.lt_irrefl _ h
      · exact Nat.lt_asymm h hyx
    · rintro ⟨rfl | h, hnyx⟩
      · exact absurd (Or.inl rfl) hnyx
      · exact h
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exact absurd hyx (Nat.lt_asymm hxy)

/-- Decidability of `≤` on `Fig3El`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig3El → Fig3El → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ x.rank < y.rank))

/-- Decidability of `<` on `Fig3El`. -/
instance instDecidableLT : DecidableRel (· < · : Fig3El → Fig3El → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.rank < y.rank))

@[simp]
theorem le_iff {x y : Fig3El} : x ≤ y ↔ x = y ∨ x.rank < y.rank :=
  Iff.rfl

@[simp]
theorem lt_iff {x y : Fig3El} : x < y ↔ x.rank < y.rank :=
  Iff.rfl

/-- `zero < a` in `Fig3El`. -/
theorem zero_lt_a : Fig3El.zero < Fig3El.a := by decide

/-- `zero < b` in `Fig3El`. -/
theorem zero_lt_b : Fig3El.zero < Fig3El.b := by decide

/-- `a < c` in `Fig3El`. -/
theorem a_lt_c : Fig3El.a < Fig3El.c := by decide

/-- `a < d` in `Fig3El`. -/
theorem a_lt_d : Fig3El.a < Fig3El.d := by decide

/-- `b < c` in `Fig3El`. -/
theorem b_lt_c : Fig3El.b < Fig3El.c := by decide

/-- `b < d` in `Fig3El`. -/
theorem b_lt_d : Fig3El.b < Fig3El.d := by decide

/-- `c < one` in `Fig3El`. -/
theorem c_lt_one : Fig3El.c < Fig3El.one := by decide

/-- `d < one` in `Fig3El`. -/
theorem d_lt_one : Fig3El.d < Fig3El.one := by decide

/-- `a` and `b` are incomparable in `Fig3El`. -/
theorem incomp_a_b : ¬ Fig3El.a ≤ Fig3El.b ∧ ¬ Fig3El.b ≤ Fig3El.a := by decide

/-- `c` and `d` are incomparable in `Fig3El`. -/
theorem incomp_c_d : ¬ Fig3El.c ≤ Fig3El.d ∧ ¬ Fig3El.d ≤ Fig3El.c := by decide

end Fig3El

/-- The strongly monotone endomap on `Fig3El` collapsing `{a, b}` to `a` and `{c, d}` to `c`
while fixing `zero` and `one`. -/
@[expose] def fig3Map : Fig3El → Fig3El
  | .zero => .zero
  | .a => .a
  | .b => .a
  | .c => .c
  | .d => .c
  | .one => .one

@[simp] theorem fig3Map_zero : fig3Map .zero = .zero := rfl
@[simp] theorem fig3Map_a : fig3Map .a = .a := rfl
@[simp] theorem fig3Map_b : fig3Map .b = .a := rfl
@[simp] theorem fig3Map_c : fig3Map .c = .c := rfl
@[simp] theorem fig3Map_d : fig3Map .d = .c := rfl
@[simp] theorem fig3Map_one : fig3Map .one = .one := rfl

end Papers.arxiv_2102_13109
