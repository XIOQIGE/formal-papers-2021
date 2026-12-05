module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Monotone and cone preserving mappings on posets",
arXiv:2102.13109 (staged LaTeX source dated 2021-02-25), https://arxiv.org/abs/2102.13109.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Hom.ConePreserving.Basic
public import Mathlib.Order.Cover
public import Mathlib.SetTheory.Cardinal.Order
public import Papers.arxiv_2102_13109.Defs

/-!
# Cone-Preserving Mappings and Two-Element Point Maps (`arXiv:2102.13109`, §§2–3)

This module formalizes Sections 2 and 3 of Ivan Chajda and Helmut Länger,
*Monotone and cone preserving mappings on posets* (`main.tex`,
`arXiv:2102.13109`):

1. **Filter lattice and elementary cone-preservation properties (§2)**: complete-lattice carrier
   formulas on `(UpperSet P)ᵒᵈ` (`filLattice_completeLattice_properties`); forward inclusions of
   lower and upper cones under monotone maps (`monotone_image_cones_pair`,
   `monotone_iff_image_upperCone_singleton`, `monotone_image_lowerCone_and_upperCone`);
   characterization of upward-directed posets with maximal elements via constant
   upper-cone-preserving maps (`isDirectedOrder_and_isMax_iff_isUpperConePreserving_const`);
   monotonicity, filter preservation, and singleton collapse when all monotone maps preserve upper
   cones (`isUpperConePreserving_monotone_and_image_filter`,
   `subsingleton_of_forall_monotone_isUpperConePreserving`,
   `card_eq_one_of_forall_monotone_isUpperConePreserving`); concrete five-element separation
   witnesses on `Fig1El` (`isUpperConePreserving_fig1UcpMap`, `monotone_fig1UcpMap`,
   `monotone_fig1NonUcpMap`, `strictMono_fig1NonUcpMap`, `fig1NonUcpMap_image_upperCone_ne`,
   `not_isUpperConePreserving_fig1NonUcpMap`); and upper cone preservation for injective maps
   preserving principal filters (`isUpperConePreserving_of_injective_image_principalFilter`).
2. **Mappings determined by two elements (§3)**: exact characterizations of when the point-update
   map `twoElemMap a b` (`a ≠ b`) is strictly monotone (`strictMono_twoElemMap_iff`), upper cone
   preserving (`isUpperConePreserving_twoElemMap_iff`), or strictly upper cone preserving
   (`isStrictlyUpperConePreserving_twoElemMap_iff`,
   `cardinal_lowerCone_singleton_le_two_iff_subsingleton_strictLowerCone`,
   `isStrictlyUpperConePreserving_twoElemMap_iff_natCard`); the covering consequence `a ⋖ b` of
   `strictUpperCone a = upperCone {b}` (`covBy_of_strictUpperCone_eq_upperCone`); and construction
   of strictly monotone non-upper-cone-preserving maps from incomparable pairs with dominated
   strict cones (`exists_strictMono_not_isUpperConePreserving_of_incomp`,
   `fig1_exists_incomp_pair`, `exists_strictMono_not_isUpperConePreserving_fig1El`).

## Main declarations

- **Section 2 — Elementary concepts and results**:
  `Papers.arxiv_2102_13109.filLattice_completeLattice_properties`,
  `Papers.arxiv_2102_13109.monotone_image_cones_pair`,
  `Papers.arxiv_2102_13109.isDirectedOrder_and_isMax_iff_isUpperConePreserving_const`,
  `Papers.arxiv_2102_13109.monotone_iff_image_upperCone_singleton`,
  `Papers.arxiv_2102_13109.isUpperConePreserving_monotone_and_image_filter`,
  `Papers.arxiv_2102_13109.subsingleton_of_forall_monotone_isUpperConePreserving`,
  `Papers.arxiv_2102_13109.card_eq_one_of_forall_monotone_isUpperConePreserving`,
  `Papers.arxiv_2102_13109.monotone_image_lowerCone_and_upperCone`,
  `Papers.arxiv_2102_13109.isUpperConePreserving_fig1UcpMap`,
  `Papers.arxiv_2102_13109.monotone_fig1UcpMap`,
  `Papers.arxiv_2102_13109.strictMono_fig1NonUcpMap`,
  `Papers.arxiv_2102_13109.monotone_fig1NonUcpMap`,
  `Papers.arxiv_2102_13109.fig1NonUcpMap_image_upperCone_ne`,
  `Papers.arxiv_2102_13109.not_isUpperConePreserving_fig1NonUcpMap`,
  `Papers.arxiv_2102_13109.isUpperConePreserving_of_injective_image_principalFilter`.
- **Section 3 — Mappings determined by two elements**:
  `Papers.arxiv_2102_13109.strictMono_twoElemMap_iff`,
  `Papers.arxiv_2102_13109.isUpperConePreserving_twoElemMap_iff`,
  `Papers.arxiv_2102_13109.covBy_of_strictUpperCone_eq_upperCone`,
  `Papers.arxiv_2102_13109.exists_strictMono_not_isUpperConePreserving_of_incomp`,
  `Papers.arxiv_2102_13109.fig1_exists_incomp_pair`,
  `Papers.arxiv_2102_13109.exists_strictMono_not_isUpperConePreserving_fig1El`,
  `Papers.arxiv_2102_13109.cardinal_lowerCone_singleton_le_two_iff_subsingleton_strictLowerCone`,
  `Papers.arxiv_2102_13109.isStrictlyUpperConePreserving_twoElemMap_iff`,
  `Papers.arxiv_2102_13109.isStrictlyUpperConePreserving_twoElemMap_iff_natCard`,
  `Papers.arxiv_2102_13109.isUpperConePreserving_twoElemMap_fin3_zero_one`,
  `Papers.arxiv_2102_13109.isStrictlyUpperConePreserving_twoElemMap_fin3_one_two`,
  `Papers.arxiv_2102_13109.not_isUpperConePreserving_twoElemMap_fin3_one_two`.

## Source correspondence

- `main.tex`:
  - Section 2, Remark 2.1 (lines 79–86): `filLattice_completeLattice_properties`.
  - Section 2, observation (line 96): `monotone_image_cones_pair`.
  - Section 2, Lemma 2.2 (``, lines 104–119):
    `isDirectedOrder_and_isMax_iff_isUpperConePreserving_const`.
  - Section 2, Lemma 2.3 (``, lines 123–149):
    `monotone_iff_image_upperCone_singleton` (part (i)),
    `isUpperConePreserving_monotone_and_image_filter` (part (ii)),
    `subsingleton_of_forall_monotone_isUpperConePreserving` and
    `card_eq_one_of_forall_monotone_isUpperConePreserving` (part (iii)),
    `monotone_image_lowerCone_and_upperCone` (part (iv)).
  - Section 2, Example 2.4 / Fig. 1 (lines 151–201): `isUpperConePreserving_fig1UcpMap`,
    `monotone_fig1UcpMap`, `strictMono_fig1NonUcpMap`, `monotone_fig1NonUcpMap`,
    `fig1NonUcpMap_image_upperCone_ne`, `not_isUpperConePreserving_fig1NonUcpMap`.
  - Section 2, Proposition 2.5 (lines 205–214):
    `isUpperConePreserving_of_injective_image_principalFilter`.
  - Section 3, Proposition 3.1 (``, lines 230–241): `strictMono_twoElemMap_iff`.
  - Section 3, Theorem 3.2 (``, lines 245–273):
    `isUpperConePreserving_twoElemMap_iff`.
  - Section 3, covering remark (line 275): `covBy_of_strictUpperCone_eq_upperCone`.
  - Section 3, Remark 3.3 (lines 279–285):
    `exists_strictMono_not_isUpperConePreserving_of_incomp`, `fig1_exists_incomp_pair`,
    `exists_strictMono_not_isUpperConePreserving_fig1El`.
  - Section 3, Theorem 3.4 (lines 289–321):
    `cardinal_lowerCone_singleton_le_two_iff_subsingleton_strictLowerCone`,
    `isStrictlyUpperConePreserving_twoElemMap_iff`,
    `isStrictlyUpperConePreserving_twoElemMap_iff_natCard`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_13109

open PaperLib.Order

/-! ### Elementary concepts and results on cone-preserving mappings -/

section ElementaryResults

/-- On any partial order `P`, the complete lattice `(UpperSet P)ᵒᵈ` of filters has order
coinciding with subset inclusion of underlying upper sets, bottom carrier `∅`, top carrier
`Set.univ`, indexed supremum carrier equal to the set-theoretic union of carriers, and indexed
infimum carrier equal to the set-theoretic intersection of carriers. -/
theorem filLattice_completeLattice_properties {P : Type*} [PartialOrder P] {ι : Sort*}
    (F : ι → (UpperSet P)ᵒᵈ) :
    (∀ A B : (UpperSet P)ᵒᵈ,
      A ≤ B ↔
        ((OrderDual.ofDual A : UpperSet P) : Set P) ⊆
          ((OrderDual.ofDual B : UpperSet P) : Set P)) ∧
      ((OrderDual.ofDual (⊥ : (UpperSet P)ᵒᵈ) : UpperSet P) : Set P) = ∅ ∧
      ((OrderDual.ofDual (⊤ : (UpperSet P)ᵒᵈ) : UpperSet P) : Set P) = Set.univ ∧
      ((OrderDual.ofDual (⨆ i, F i : (UpperSet P)ᵒᵈ) : UpperSet P) : Set P) =
        ⋃ i, ((OrderDual.ofDual (F i) : UpperSet P) : Set P) ∧
      ((OrderDual.ofDual (⨅ i, F i : (UpperSet P)ᵒᵈ) : UpperSet P) : Set P) =
        ⋂ i, ((OrderDual.ofDual (F i) : UpperSet P) : Set P) :=
  ⟨fun _ _ ↦ filLattice_le_iff, filLattice_bot_coe, filLattice_top_coe, filLattice_iSup_coe F,
    filLattice_iInf_coe F⟩

/-- A monotone self-map `f : P → P` on a poset maps binary lower cones into binary lower cones
(`f '' lowerCone {x, y} ⊆ lowerCone {f x, f y}`) and binary upper cones into binary upper cones
(`f '' upperCone {x, y} ⊆ upperCone {f x, f y}`). -/
theorem monotone_image_cones_pair {P : Type*} [PartialOrder P] {f : P → P} {x y : P}
    (hf : Monotone f) :
    f '' lowerCone {x, y} ⊆ lowerCone {f x, f y} ∧
      f '' upperCone {x, y} ⊆ upperCone {f x, f y} := by
  rw [lowerCone_def, lowerCone_def, upperCone_def, upperCone_def]
  exact ⟨Monotone.image_lowerBounds_pair_subset hf x y,
    Monotone.image_upperBounds_pair_subset hf x y⟩

/-- A poset `P` is upward directed and `a : P` is maximal in `P` if and only if the constant map
`Function.const P a` is upper cone preserving. -/
theorem isDirectedOrder_and_isMax_iff_isUpperConePreserving_const {P : Type*} [PartialOrder P]
    (a : P) :
    IsDirectedOrder P ∧ IsMax a ↔ IsUpperConePreserving (Function.const P a) :=
  isUpperConePreserving_const_iff

/-- A self-map `f : P → P` on a poset is monotone if and only if
`f '' upperCone {x} ⊆ upperCone {f x}` for every `x : P`. -/
theorem monotone_iff_image_upperCone_singleton {P : Type*} [PartialOrder P] {f : P → P} :
    Monotone f ↔ ∀ x : P, f '' upperCone {x} ⊆ upperCone {f x} := by
  simp_rw [upperCone_singleton_eq_Ici]
  exact monotone_iff_image_Ici_subset

/-- Every upper-cone-preserving self-map `f : P → P` on a poset is monotone and sends every upper
set (filter) `F : Set P` to an upper set `f '' F`. -/
theorem isUpperConePreserving_monotone_and_image_filter {P : Type*} [PartialOrder P] {f : P → P}
    (hf : IsUpperConePreserving f) :
    Monotone f ∧ ∀ F : Set P, IsUpperSet F → IsUpperSet (f '' F) :=
  ⟨hf.monotone, fun _ hF ↦ hf.image_isUpperSet hF⟩

/-- If every monotone self-map on a poset `P` is upper cone preserving, then `P` is a
subsingleton. -/
theorem subsingleton_of_forall_monotone_isUpperConePreserving {P : Type*} [PartialOrder P]
    (h : ∀ f : P → P, Monotone f → IsUpperConePreserving f) : Subsingleton P :=
  Subsingleton.of_forall_monotone_isUpperConePreserving h

/-- If every monotone self-map on a nonempty poset `P` is upper cone preserving, then
`Nat.card P = 1`. -/
theorem card_eq_one_of_forall_monotone_isUpperConePreserving {P : Type*} [PartialOrder P]
    [Nonempty P] (h : ∀ f : P → P, Monotone f → IsUpperConePreserving f) : Nat.card P = 1 :=
  Nat.card_eq_one_of_forall_monotone_isUpperConePreserving h

/-- A monotone self-map `f : P → P` on a poset sends `lowerCone A` into `lowerCone (f '' A)` and
`upperCone A` into `upperCone (f '' A)` for every subset `A : Set P`. -/
theorem monotone_image_lowerCone_and_upperCone {P : Type*} [PartialOrder P] {f : P → P}
    {A : Set P} (hf : Monotone f) :
    f '' lowerCone A ⊆ lowerCone (f '' A) ∧ f '' upperCone A ⊆ upperCone (f '' A) := by
  rw [lowerCone_def, lowerCone_def, upperCone_def, upperCone_def]
  exact ⟨Monotone.image_lowerBounds_subset hf A, Monotone.image_upperBounds_subset hf A⟩

/-- Every injective self-map `f : P → P` on a poset satisfying
`f '' upperCone {x} = upperCone {f x}` for all `x : P` is upper cone preserving. -/
theorem isUpperConePreserving_of_injective_image_principalFilter {P : Type*} [PartialOrder P]
    {f : P → P} (hinj : Function.Injective f)
    (hfilt : ∀ x : P, f '' upperCone {x} = upperCone {f x}) :
    IsUpperConePreserving f := by
  apply isUpperConePreserving_of_injective_image_Ici hinj
  intro x
  simpa only [upperCone_singleton_eq_Ici] using hfilt x

end ElementaryResults

/-! ### Five-element poset witnesses (`Fig1El`) -/

section Fig1Example

private lemma exists_fig1El {p : Fig1El → Prop} :
    (∃ w, p w) ↔ p .a ∨ p .b ∨ p .c ∨ p .d ∨ p .top :=
  ⟨by rintro ⟨w, hw⟩; cases w <;> simp [hw],
   by rintro (h | h | h | h | h) <;> exact ⟨_, h⟩⟩

/-- The endomap `fig1UcpMap` on the five-element poset `Fig1El` sending `{a, b, c}` to `c` and
`{d, top}` to `top` is upper cone preserving. -/
theorem isUpperConePreserving_fig1UcpMap : IsUpperConePreserving fig1UcpMap := by
  rw [isUpperConePreserving_iff]
  intro x y
  simp_rw [← upperCone_def]
  ext z
  simp only [Set.mem_image, mem_upperCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, exists_fig1El]
  cases x <;> cases y <;> cases z <;> decide

/-- The endomap `fig1UcpMap` on `Fig1El` is monotone. -/
theorem monotone_fig1UcpMap : Monotone fig1UcpMap :=
  isUpperConePreserving_fig1UcpMap.monotone

/-- The endomap `fig1NonUcpMap` on `Fig1El` sending `a` to `b` and fixing all other elements is
strictly monotone. -/
theorem strictMono_fig1NonUcpMap : StrictMono fig1NonUcpMap := by
  intro x y hxy
  cases x <;> cases y <;> simp_all

/-- The endomap `fig1NonUcpMap` on `Fig1El` is monotone. -/
theorem monotone_fig1NonUcpMap : Monotone fig1NonUcpMap :=
  strictMono_fig1NonUcpMap.monotone

/-- On `Fig1El`, the image of `upperCone {a, b}` under `fig1NonUcpMap` does not equal
`upperCone {fig1NonUcpMap a, fig1NonUcpMap b}`, because `b` lies in the right-hand cone
`upperCone {b, b}` but not in `fig1NonUcpMap '' upperCone {a, b}`. -/
theorem fig1NonUcpMap_image_upperCone_ne :
    fig1NonUcpMap '' upperCone {Fig1El.a, Fig1El.b} ≠
      upperCone {fig1NonUcpMap Fig1El.a, fig1NonUcpMap Fig1El.b} := by
  intro h
  have hb_mem : Fig1El.b ∈ upperCone {fig1NonUcpMap Fig1El.a, fig1NonUcpMap Fig1El.b} := by
    simp
  rw [← h] at hb_mem
  obtain ⟨w, hw_cone, hw_eq⟩ := hb_mem
  rw [mem_upperCone_iff] at hw_cone
  cases w <;> simp_all

/-- The monotone endomap `fig1NonUcpMap` on `Fig1El` is not upper cone preserving. -/
theorem not_isUpperConePreserving_fig1NonUcpMap : ¬ IsUpperConePreserving fig1NonUcpMap := by
  rw [isUpperConePreserving_iff]
  intro h
  apply fig1NonUcpMap_image_upperCone_ne
  rw [upperCone_def, upperCone_def]
  exact h Fig1El.a Fig1El.b

end Fig1Example

/-! ### Mappings determined by two elements -/

section TwoElemMap

/-- For distinct elements `a ≠ b` in a poset `P`, `twoElemMap a b` is strictly monotone if and
only if `a` and `b` are incomparable (`¬ a ≤ b ∧ ¬ b ≤ a`), `strictLowerCone a ⊆ strictLowerCone b`,
and `strictUpperCone a ⊆ strictUpperCone b`. -/
theorem strictMono_twoElemMap_iff {P : Type*} [PartialOrder P] {a b : P} (hab : a ≠ b) :
    StrictMono (twoElemMap a b) ↔
      (¬ a ≤ b ∧ ¬ b ≤ a) ∧
        strictLowerCone a ⊆ strictLowerCone b ∧
        strictUpperCone a ⊆ strictUpperCone b := by
  simp_rw [strictLowerCone_eq_Iio, strictUpperCone_eq_Ioi]
  constructor
  · intro hf
    refine ⟨⟨fun hab_le ↦ ?_, fun hba_le ↦ ?_⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hlt : twoElemMap a b a < twoElemMap a b b := hf (lt_of_le_of_ne hab_le hab)
      rw [twoElemMap_apply_self, twoElemMap_apply_of_ne hab.symm] at hlt
      exact lt_irrefl b hlt
    · have hlt : twoElemMap a b b < twoElemMap a b a := hf (lt_of_le_of_ne hba_le hab.symm)
      rw [twoElemMap_apply_self, twoElemMap_apply_of_ne hab.symm] at hlt
      exact lt_irrefl b hlt
    · have hxlt : x < a := hx
      have hlt : twoElemMap a b x < twoElemMap a b a := hf hxlt
      rwa [twoElemMap_apply_of_ne (ne_of_lt hxlt), twoElemMap_apply_self] at hlt
    · have hxgt : a < x := hx
      have hlt : twoElemMap a b a < twoElemMap a b x := hf hxgt
      rwa [twoElemMap_apply_self, twoElemMap_apply_of_ne (ne_of_gt hxgt)] at hlt
  · rintro ⟨-, hL, hU⟩ x y hxy
    by_cases hxa : x = a
    · subst hxa
      have hy : b < y := hU hxy
      rw [twoElemMap_apply_self, twoElemMap_apply_of_ne (ne_of_gt hxy)]
      exact hy
    · rw [twoElemMap_apply_of_ne hxa]
      by_cases hya : y = a
      · subst hya
        rw [twoElemMap_apply_self]
        exact hL hxy
      · rwa [twoElemMap_apply_of_ne hya]

private lemma notMem_range_twoElemMap {P : Type*} {a b : P} (hab : a ≠ b) :
    a ∉ Set.range (twoElemMap a b) := by
  rintro ⟨x, hx⟩
  by_cases hxa : x = a
  · subst hxa
    rw [twoElemMap_apply_self] at hx
    exact hab hx.symm
  · rw [twoElemMap_apply_of_ne hxa] at hx
    exact hxa hx

private lemma image_twoElemMap_eq_self_of_notMem {P : Type*} {a b : P} {s : Set P}
    (ha : a ∉ s) : twoElemMap a b '' s = s := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hwa : w ≠ a := fun h ↦ ha (h ▸ hw)
    rwa [twoElemMap_apply_of_ne hwa]
  · intro hz
    have hza : z ≠ a := fun h ↦ ha (h ▸ hz)
    exact ⟨z, hz, twoElemMap_apply_of_ne hza⟩

private lemma lt_and_strictUpperCone_eq_of_isStrictlyUpperConePreserving {P : Type*}
    [PartialOrder P] {a b : P} (hab : a ≠ b)
    (hf : IsStrictlyUpperConePreserving (twoElemMap a b)) :
    a < b ∧ strictUpperCone a = upperCone {b} := by
  have hnba : ¬ b ≤ a := by
    intro hba
    have ha_mem : a ∈ upperBounds {twoElemMap a b a, twoElemMap a b b} := by
      rw [twoElemMap_apply_self, twoElemMap_apply_of_ne hab.symm]
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;> exact hba
    rw [← hf.image_upperBounds_pair hab] at ha_mem
    obtain ⟨w, _, hw⟩ := ha_mem
    exact notMem_range_twoElemMap hab ⟨w, hw⟩
  have hab_lt : a < b := by
    have hb_mem : b ∈ upperBounds {twoElemMap a b a, twoElemMap a b b} := by
      rw [twoElemMap_apply_self, twoElemMap_apply_of_ne hab.symm]
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;> exact le_rfl
    rw [← hf.image_upperBounds_pair hab] at hb_mem
    obtain ⟨z, hz, hfz⟩ := hb_mem
    have hza : z ≠ a := by
      rintro rfl
      exact hnba (hz (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [twoElemMap_apply_of_ne hza] at hfz
    subst hfz
    exact lt_of_le_of_ne (hz (Set.mem_insert _ _)) hab
  refine ⟨hab_lt, ?_⟩
  rw [strictUpperCone_eq_Ioi, upperCone_singleton_eq_Ici]
  ext c
  simp only [Set.mem_Ioi, Set.mem_Ici]
  constructor
  · intro hac
    have hac_ne : a ≠ c := ne_of_lt hac
    have hc_mem : c ∈ twoElemMap a b '' upperBounds {a, c} := by
      refine ⟨c, ?_, twoElemMap_apply_of_ne hac_ne.symm⟩
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact le_of_lt hac
      · exact le_rfl
    rw [hf.image_upperBounds_pair hac_ne, twoElemMap_apply_self,
      twoElemMap_apply_of_ne hac_ne.symm] at hc_mem
    exact hc_mem (Set.mem_insert _ _)
  · exact fun hbc ↦ lt_of_lt_of_le hab_lt hbc

private lemma lt_of_strictUpperCone_eq_upperCone {P : Type*} [PartialOrder P] {a b : P}
    (hU : strictUpperCone a = upperCone {b}) : a < b := by
  have hb : b ∈ upperCone {b} := by simp
  rw [← hU, strictUpperCone_eq_Ioi] at hb
  exact hb

private lemma image_twoElemMap_upperBounds_left {P : Type*} [PartialOrder P] {a b : P}
    (hU : strictUpperCone a = upperCone {b}) (y : P) :
    twoElemMap a b '' upperBounds {a, y} = upperBounds {twoElemMap a b a, twoElemMap a b y} := by
  have hab_lt : a < b := lt_of_strictUpperCone_eq_upperCone hU
  have hIoi : Set.Ioi a = Set.Ici b := by
    rwa [strictUpperCone_eq_Ioi, upperCone_singleton_eq_Ici] at hU
  have haa : twoElemMap a b '' upperBounds {a, a} = upperBounds {b, b} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have haw : a ≤ w := hw (Set.mem_insert _ _)
      by_cases hwa : w = a
      · subst hwa
        rw [twoElemMap_apply_self]
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl <;> exact le_rfl
      · rw [twoElemMap_apply_of_ne hwa]
        have hbw : b ≤ w := by
          have hw_gt : w ∈ Set.Ioi a := lt_of_le_of_ne haw (Ne.symm hwa)
          rwa [hIoi] at hw_gt
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl <;> exact hbw
    · intro hz
      have hbz : b ≤ z := hz (Set.mem_insert _ _)
      have haz : a < z := lt_of_lt_of_le hab_lt hbz
      refine ⟨z, ?_, twoElemMap_apply_of_ne (ne_of_gt haz)⟩
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl <;> exact le_of_lt haz
  rw [twoElemMap_apply_self]
  by_cases hya : y = a
  · subst hya
    rwa [twoElemMap_apply_self]
  · rw [twoElemMap_apply_of_ne hya]
    by_cases hyle : y ≤ a
    · have h1 : upperBounds ({a, y} : Set P) = upperBounds {a, a} := by
        ext z
        simp only [← upperCone_def, mem_upperCone_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, and_self]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_trans hyle h⟩⟩
      have h2 : upperBounds ({b, y} : Set P) = upperBounds {b, b} := by
        have hyb : y ≤ b := le_trans hyle (le_of_lt hab_lt)
        ext z
        simp only [← upperCone_def, mem_upperCone_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, and_self]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_trans hyb h⟩⟩
      rw [h1, h2]
      exact haa
    · have ha_notMem : a ∉ upperBounds ({a, y} : Set P) :=
        fun ha ↦ hyle (ha (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [image_twoElemMap_eq_self_of_notMem ha_notMem]
      ext z
      simp only [← upperCone_def, mem_upperCone_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      constructor
      · rintro ⟨haz, hyz⟩
        have hza : z ≠ a := fun h ↦ hyle (h ▸ hyz)
        have hbz : b ≤ z := by
          have hz_gt : z ∈ Set.Ioi a := lt_of_le_of_ne haz (Ne.symm hza)
          rwa [hIoi] at hz_gt
        exact ⟨hbz, hyz⟩
      · rintro ⟨hbz, hyz⟩
        exact ⟨le_trans (le_of_lt hab_lt) hbz, hyz⟩

/-- For distinct elements `a ≠ b` in a poset `P`, `twoElemMap a b` is upper cone preserving if and
only if `a` is minimal in `P` and `strictUpperCone a = upperCone {b}`. -/
theorem isUpperConePreserving_twoElemMap_iff {P : Type*} [PartialOrder P] {a b : P}
    (hab : a ≠ b) :
    IsUpperConePreserving (twoElemMap a b) ↔
      IsMin a ∧ strictUpperCone a = upperCone {b} := by
  constructor
  · intro hf
    refine ⟨fun c hca ↦ ?_,
      (lt_and_strictUpperCone_eq_of_isStrictlyUpperConePreserving hab
        hf.isStrictlyUpperConePreserving).2⟩
    by_cases hca_eq : c = a
    · exact hca_eq ▸ le_rfl
    · exfalso
      have ha_mem : a ∈ upperBounds {twoElemMap a b c, twoElemMap a b c} := by
        rw [twoElemMap_apply_of_ne hca_eq]
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl <;> exact hca
      rw [← hf.image_upperBounds_pair c c] at ha_mem
      obtain ⟨w, _, hw⟩ := ha_mem
      exact notMem_range_twoElemMap hab ⟨w, hw⟩
  · rintro ⟨hmin, hU⟩
    rw [isUpperConePreserving_iff]
    intro x y
    by_cases hxa : x = a
    · rw [hxa]
      exact image_twoElemMap_upperBounds_left hU y
    · by_cases hya : y = a
      · rw [hya, Set.pair_comm x a, Set.pair_comm (twoElemMap a b x) (twoElemMap a b a)]
        exact image_twoElemMap_upperBounds_left hU x
      · rw [twoElemMap_apply_of_ne hxa, twoElemMap_apply_of_ne hya]
        apply image_twoElemMap_eq_self_of_notMem
        intro ha_mem
        have hxa_le : x ≤ a := ha_mem (Set.mem_insert _ _)
        exact hxa (le_antisymm hxa_le (hmin hxa_le))

/-- In any poset `P`, if `strictUpperCone a = upperCone {b}`, then `b` covers `a` (`a ⋖ b`). -/
theorem covBy_of_strictUpperCone_eq_upperCone {P : Type*} [PartialOrder P] {a b : P}
    (h : strictUpperCone a = upperCone {b}) : a ⋖ b := by
  refine ⟨lt_of_strictUpperCone_eq_upperCone h, fun c hac hcb ↦ ?_⟩
  have hc : c ∈ strictUpperCone a := by
    rwa [strictUpperCone_eq_Ioi]
  rw [h, mem_upperCone_iff] at hc
  exact not_le_of_gt hcb (hc b (Set.mem_singleton b))

/-- If a poset `P` contains incomparable elements `a` and `b` satisfying
`strictLowerCone a ⊆ strictLowerCone b` and `strictUpperCone a ⊆ strictUpperCone b`, then there
exists a strictly monotone self-map on `P` that is not upper cone preserving. -/
theorem exists_strictMono_not_isUpperConePreserving_of_incomp {P : Type*} [PartialOrder P]
    (h : ∃ a b : P,
      (¬ a ≤ b ∧ ¬ b ≤ a) ∧
        strictLowerCone a ⊆ strictLowerCone b ∧
        strictUpperCone a ⊆ strictUpperCone b) :
    ∃ f : P → P, StrictMono f ∧ ¬ IsUpperConePreserving f := by
  obtain ⟨a, b, hincomp, hL, hU⟩ := h
  have hab : a ≠ b := fun heq ↦ hincomp.1 (heq ▸ le_rfl)
  refine ⟨twoElemMap a b, (strictMono_twoElemMap_iff hab).mpr ⟨hincomp, hL, hU⟩, fun hucp ↦ ?_⟩
  have hcov : a ⋖ b :=
    covBy_of_strictUpperCone_eq_upperCone ((isUpperConePreserving_twoElemMap_iff hab).mp hucp).2
  exact hincomp.1 hcov.le

/-- The five-element poset `Fig1El` contains an incomparable pair `(x, y)` satisfying
`strictLowerCone x ⊆ strictLowerCone y` and `strictUpperCone x ⊆ strictUpperCone y`. -/
theorem fig1_exists_incomp_pair :
    ∃ x y : Fig1El,
      (¬ x ≤ y ∧ ¬ y ≤ x) ∧
        strictLowerCone x ⊆ strictLowerCone y ∧
        strictUpperCone x ⊆ strictUpperCone y := by
  refine ⟨Fig1El.a, Fig1El.b, Fig1El.incomp_a_b, ?_, ?_⟩
  · intro x hx
    rw [mem_strictLowerCone_iff] at hx ⊢
    cases x <;> simp_all
  · intro x hx
    rw [mem_strictUpperCone_iff] at hx ⊢
    cases x <;> simp_all

/-- Application of the incomparable-pair criterion to `Fig1El`: there exists a strictly monotone
self-map on `Fig1El` that is not upper cone preserving. -/
theorem exists_strictMono_not_isUpperConePreserving_fig1El :
    ∃ f : Fig1El → Fig1El, StrictMono f ∧ ¬ IsUpperConePreserving f :=
  exists_strictMono_not_isUpperConePreserving_of_incomp fig1_exists_incomp_pair

private lemma lowerCone_singleton_eq_insert_strictLowerCone {P : Type*} [Preorder P] (a : P) :
    lowerCone {a} = insert a (strictLowerCone a) := by
  ext x
  simp only [mem_lowerCone_iff, Set.mem_singleton_iff, forall_eq, Set.mem_insert_iff,
    mem_strictLowerCone_iff]
  constructor
  · intro hxa
    by_cases h : x = a
    · exact Or.inl h
    · exact Or.inr ⟨hxa, h⟩
  · rintro (rfl | ⟨hxa, _⟩)
    · exact le_rfl
    · exact hxa

/-- For any element `a` of a poset `P`, `Cardinal.mk (lowerCone {a}) ≤ 2` holds if and only if
`strictLowerCone a` has at most one element (`Subsingleton (strictLowerCone a)`). -/
theorem cardinal_lowerCone_singleton_le_two_iff_subsingleton_strictLowerCone
    {P : Type*} [PartialOrder P] (a : P) :
    Cardinal.mk (lowerCone {a}) ≤ 2 ↔ Subsingleton (strictLowerCone a) := by
  have hnotMem : a ∉ strictLowerCone a := by simp
  rw [lowerCone_singleton_eq_insert_strictLowerCone a, Cardinal.mk_insert hnotMem,
    ← Cardinal.le_one_iff_subsingleton]
  constructor
  · intro h
    have hle2 : Cardinal.mk (strictLowerCone a) ≤ (2 : ℕ) :=
      (self_le_add_right _ 1).trans (by simpa using h)
    obtain ⟨m, _, hm⟩ := Cardinal.exists_nat_eq_of_le_nat hle2
    rw [hm] at h ⊢
    norm_cast at h ⊢
    omega
  · intro h
    calc
      Cardinal.mk (strictLowerCone a) + 1 ≤ 1 + 1 := add_le_add_left h 1
      _ = 2 := one_add_one_eq_two

/-- For distinct elements `a ≠ b` in a poset `P`, `twoElemMap a b` is strictly upper cone
preserving if and only if `Cardinal.mk (lowerCone {a}) ≤ 2` and
`strictUpperCone a = upperCone {b}`. -/
theorem isStrictlyUpperConePreserving_twoElemMap_iff {P : Type*} [PartialOrder P] {a b : P}
    (hab : a ≠ b) :
    IsStrictlyUpperConePreserving (twoElemMap a b) ↔
      Cardinal.mk (lowerCone {a}) ≤ 2 ∧ strictUpperCone a = upperCone {b} := by
  rw [cardinal_lowerCone_singleton_le_two_iff_subsingleton_strictLowerCone]
  constructor
  · intro hf
    refine ⟨⟨fun ⟨d, hd⟩ ⟨e, he⟩ ↦ Subtype.ext ?_⟩,
      (lt_and_strictUpperCone_eq_of_isStrictlyUpperConePreserving hab hf).2⟩
    by_contra hde
    rw [mem_strictLowerCone_iff] at hd he
    have ha_mem : a ∈ upperBounds {twoElemMap a b d, twoElemMap a b e} := by
      rw [twoElemMap_apply_of_ne hd.2, twoElemMap_apply_of_ne he.2]
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hd.1
      · exact he.1
    rw [← hf.image_upperBounds_pair hde] at ha_mem
    obtain ⟨w, _, hw⟩ := ha_mem
    exact notMem_range_twoElemMap hab ⟨w, hw⟩
  · rintro ⟨hsub, hU⟩
    rw [isStrictlyUpperConePreserving_iff]
    intro x y hxy
    by_cases hxa : x = a
    · rw [hxa]
      exact image_twoElemMap_upperBounds_left hU y
    · by_cases hya : y = a
      · rw [hya, Set.pair_comm x a, Set.pair_comm (twoElemMap a b x) (twoElemMap a b a)]
        exact image_twoElemMap_upperBounds_left hU x
      · rw [twoElemMap_apply_of_ne hxa, twoElemMap_apply_of_ne hya]
        apply image_twoElemMap_eq_self_of_notMem
        intro ha_mem
        have hx_slc : x ∈ strictLowerCone a :=
          mem_strictLowerCone_iff.mpr ⟨ha_mem (Set.mem_insert _ _), hxa⟩
        have hy_slc : y ∈ strictLowerCone a :=
          mem_strictLowerCone_iff.mpr
            ⟨ha_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _)), hya⟩
        have heq : (⟨x, hx_slc⟩ : strictLowerCone a) = ⟨y, hy_slc⟩ := Subsingleton.elim _ _
        exact hxy (congrArg Subtype.val heq)

/-- In a finite poset `P`, `twoElemMap a b` (`a ≠ b`) is strictly upper cone preserving if and
only if `Nat.card (lowerCone {a}) ≤ 2` and `strictUpperCone a = upperCone {b}`. -/
theorem isStrictlyUpperConePreserving_twoElemMap_iff_natCard {P : Type*} [PartialOrder P]
    [Finite P] {a b : P} (hab : a ≠ b) :
    IsStrictlyUpperConePreserving (twoElemMap a b) ↔
      Nat.card (lowerCone {a}) ≤ 2 ∧ strictUpperCone a = upperCone {b} := by
  rw [isStrictlyUpperConePreserving_twoElemMap_iff hab, ← Nat.cast_card]
  exact and_congr_left' (by norm_cast)

/-- Concrete positive witness on `Fin 3`: `twoElemMap 0 1` is upper cone preserving. -/
theorem isUpperConePreserving_twoElemMap_fin3_zero_one :
    IsUpperConePreserving (twoElemMap (0 : Fin 3) 1) := by
  rw [isUpperConePreserving_twoElemMap_iff (by decide)]
  refine ⟨fun x _ ↦ Fin.zero_le x, ?_⟩
  have h0 : (0 : Fin 3).val = 0 := rfl
  have h1 : (1 : Fin 3).val = 1 := rfl
  ext x
  simp only [mem_strictUpperCone_iff, mem_upperCone_iff, Set.forall_mem_singleton,
    Fin.le_def, ne_eq, Fin.ext_iff, h0, h1]
  omega

/-- Concrete separation witness on `Fin 3`: `twoElemMap 1 2` is strictly upper cone preserving
(since `lowerCone {1} = {0, 1}` has cardinality `2` and `strictUpperCone 1 = upperCone {2}`). -/
theorem isStrictlyUpperConePreserving_twoElemMap_fin3_one_two :
    IsStrictlyUpperConePreserving (twoElemMap (1 : Fin 3) 2) := by
  rw [isStrictlyUpperConePreserving_twoElemMap_iff (by decide),
    cardinal_lowerCone_singleton_le_two_iff_subsingleton_strictLowerCone]
  have h1 : (1 : Fin 3).val = 1 := rfl
  have h2 : (2 : Fin 3).val = 2 := rfl
  refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩, ?_⟩
  · dsimp only
    simp only [mem_strictLowerCone_iff, Fin.le_def, ne_eq, Fin.ext_iff, h1] at hx hy
    exact Fin.ext (by omega)
  · ext x
    simp only [mem_strictUpperCone_iff, mem_upperCone_iff, Set.forall_mem_singleton,
      Fin.le_def, ne_eq, Fin.ext_iff, h1, h2]
    omega

/-- Concrete separation witness on `Fin 3`: `twoElemMap 1 2` is not upper cone preserving because
`1` is not minimal in `Fin 3`. -/
theorem not_isUpperConePreserving_twoElemMap_fin3_one_two :
    ¬ IsUpperConePreserving (twoElemMap (1 : Fin 3) 2) := by
  rw [isUpperConePreserving_twoElemMap_iff (by decide)]
  rintro ⟨hmin, -⟩
  have hle : (1 : Fin 3) ≤ 0 := hmin (Fin.zero_le _)
  exact (by decide : ¬ (1 : Fin 3) ≤ 0) hle

end TwoElemMap

end Papers.arxiv_2102_13109
