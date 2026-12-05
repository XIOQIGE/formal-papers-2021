module

/- Source paper attribution (adapted work):
   Adapted from: Mosarof Sarkar and Shubh N. Singh, "On certain semigroups of transformations with
   an invariant set", Asian-European Journal of Mathematics 2022, arXiv:2107.00726
   (publication date 2021-07-01), https://arxiv.org/abs/2107.00726.
   Copyright (c) 2021-2022 Mosarof Sarkar and Shubh N. Singh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.GroupTheory.Semigroup.InvariantTransformation

/-!
# Invariant-Set Regularity and Pre-Inverses (`arXiv:2107.00726`, Sections 1–3)

Formalization of Sections 1–2 and the regularity/pre-inverse results of Section 3 (Lemma 3.1,
Theorem 3.2, Proposition 3.3, Lemma 3.11, and Proposition 3.12) of Mosarof Sarkar and Shubh N.
Singh, *On certain semigroups of transformations with an invariant set* (*Asian-European Journal
of Mathematics* 2022, `arXiv:2107.00726`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2107_00726.submonoid_inclusion_chain`,
  `Papers.arxiv_2107_00726.surjectiveInvariantEndOp_univ_eq_surjectiveEndOp`,
  `Papers.arxiv_2107_00726.bijectiveInvariantEndOp_eq_surjectiveInvariantEndOp_iff`,
  `Papers.arxiv_2107_00726.isUnit_invariantEndOp_mem_bijective`,
  `Papers.arxiv_2107_00726.isUnit_surjectiveInvariantEndOp_mem_units_bijective`:
  submonoid inclusions, specialization $Y = X$, finite-$Y$ collapse, and unit containment.
- `Papers.arxiv_2107_00726.transversal_injective_iff_sdiff_empty`,
  `Papers.arxiv_2107_00726.surjective_iff_sdiff_range_empty`,
  `Papers.arxiv_2107_00726.transversal_bijective_iff_sdiff_empty`,
  `Papers.arxiv_2107_00726.transversal_card_sdiff_ne_of_injective_not_surjective`:
  kernel-transversal and range-complement characterizations (Lemma 3.1).
- `Papers.arxiv_2107_00726.mem_regularSet_surjectiveInvariantEndOp_iff`,
  `Papers.arxiv_2107_00726.regularSet_surjectiveInvariantEndOp_eq`,
  `Papers.arxiv_2107_00726.isRegular_surjectiveInvariantEndOp_iff`,
  `Papers.arxiv_2107_00726.natDivTwo_not_mem_regularSet_surjectiveInvariantEndOp`:
  regularity of $\overline{\Omega}(X, Y)$ (`reg` equals $\overline{S}(X, Y)$, global regularity iff
  $Y$ is finite, and non-regularity witness on `ℕ`).
- `Papers.arxiv_2107_00726.preInverseSet_subset_bijectiveInvariantEndOp`,
  `Papers.arxiv_2107_00726.preInverseSet_subset_fixingEndOp`,
  `Papers.arxiv_2107_00726.isRegular_fixingEndOp_thm`:
  pre-inverse stability in $\overline{T}(X, Y)$ and regularity of $\mathrm{Fix}(X, Y)$.

## Source correspondence

- `main.tex` (`arXiv:2107.00726`):
  - Section 1 & Section 2 (lines 92–170): `Semigroup.invariantEndOp`,
    `Semigroup.surjectiveInvariantEndOp`, `Semigroup.bijectiveInvariantEndOp`,
    `Semigroup.fixingEndOp`, `submonoid_inclusion_chain`,
    `surjectiveInvariantEndOp_univ_eq_surjectiveEndOp`,
    `bijectiveInvariantEndOp_eq_surjectiveInvariantEndOp_iff`,
    `isUnit_invariantEndOp_mem_bijective`,
    `isUnit_surjectiveInvariantEndOp_mem_units_bijective`
  - Lemma 3.1 (``, lines 202–211):
    `transversal_injective_iff_sdiff_empty`, `surjective_iff_sdiff_range_empty`,
    `transversal_bijective_iff_sdiff_empty`,
    `transversal_card_sdiff_ne_of_injective_not_surjective`
  - Theorem 3.2 (``, lines 221–228):
    `mem_regularSet_surjectiveInvariantEndOp_iff`, `regularSet_surjectiveInvariantEndOp_eq`
  - Proposition 3.3 (``, lines 235–237):
    `isRegular_surjectiveInvariantEndOp_iff`
  - Definition 3.10 (unlabelled, lines 340–344): `Semigroup.preInverseSet`,
    `Semigroup.mem_preInverseSet_iff`
  - Lemma 3.11 (``, lines 348–365):
    `preInverseSet_subset_bijectiveInvariantEndOp`, `preInverseSet_subset_fixingEndOp`
  - Proposition 3.12 (unlabelled, lines 374–380): `isRegular_fixingEndOp_thm`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00726

open Semigroup

section Preliminaries

/-- Inclusion chain $\mathrm{Fix}(X, Y) \le \overline{S}(X, Y) \le \overline{\Omega}(X, Y) \le
\overline{T}(X, Y)$ of invariant-set transformation submonoids of `(Function.End X)ᵐᵒᵖ`. -/
theorem submonoid_inclusion_chain (X : Type*) (Y : Set X) :
    fixingEndOp X Y ≤ bijectiveInvariantEndOp X Y ∧
      bijectiveInvariantEndOp X Y ≤ surjectiveInvariantEndOp X Y ∧
      surjectiveInvariantEndOp X Y ≤ invariantEndOp X Y :=
  ⟨fixingEndOp_le_bijectiveInvariantEndOp X Y,
   bijectiveInvariantEndOp_le_surjectiveInvariantEndOp X Y,
   surjectiveInvariantEndOp_le_invariantEndOp X Y⟩

/-- Specialization at `Y = Set.univ`: `surjectiveInvariantEndOp X Set.univ` coincides with the
surjective transformation monoid `surjectiveEndOp X`. -/
theorem surjectiveInvariantEndOp_univ_eq_surjectiveEndOp (X : Type*) :
    surjectiveInvariantEndOp X Set.univ = surjectiveEndOp X := by
  ext α
  rw [mem_surjectiveInvariantEndOp_iff, mem_surjectiveEndOp_iff]
  let αf : X → X := α.unop
  change αf '' Set.univ = Set.univ ↔ Function.Surjective αf
  rw [Set.image_univ, Set.range_eq_univ]

/-- The submonoids `bijectiveInvariantEndOp X Y` ($\overline{S}(X, Y)$) and
`surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$) are equal iff `Y` is finite. -/
theorem bijectiveInvariantEndOp_eq_surjectiveInvariantEndOp_iff (X : Type*) (Y : Set X) :
    bijectiveInvariantEndOp X Y = surjectiveInvariantEndOp X Y ↔ Y.Finite :=
  bijectiveInvariantEndOp_eq_surjectiveInvariantEndOp_iff_finite

/-- Every unit of `invariantEndOp X Y` ($\overline{T}(X, Y)$) maps `Y` bijectively onto `Y`,
hence belongs to `bijectiveInvariantEndOp X Y` ($\overline{S}(X, Y)$). -/
theorem isUnit_invariantEndOp_mem_bijective {X : Type*} {Y : Set X} {α : invariantEndOp X Y}
    (hα : IsUnit α) : α.1 ∈ bijectiveInvariantEndOp X Y :=
  (isUnit_invariantEndOp_iff.mp hα).2

/-- Every unit of `surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$) restricts to a
bijection on `Y` and is a unit in `bijectiveInvariantEndOp X Y` ($\overline{S}(X, Y)$). -/
theorem isUnit_surjectiveInvariantEndOp_mem_units_bijective {X : Type*} {Y : Set X}
    {α : surjectiveInvariantEndOp X Y} (hα : IsUnit α) :
    ∃ β : bijectiveInvariantEndOp X Y, β.1 = α.1 ∧ IsUnit β := by
  have hbij : Function.Bijective α.1.unop := isUnit_surjectiveInvariantEndOp_iff.mp hα
  have hmem : α.1 ∈ bijectiveInvariantEndOp X Y :=
    ⟨surjectiveInvariantEndOp_le_invariantEndOp X Y α.2, hbij.1.injOn,
     fun y hy ↦ by rw [← α.2] at hy; exact hy⟩
  exact ⟨⟨α.1, hmem⟩, rfl, isUnit_bijectiveInvariantEndOp_iff.mpr hbij⟩

end Preliminaries

section TransversalLemma

/-- Lemma 3.1(i): a map `f : X → X` with kernel transversal `T` is injective iff
`Set.univ \ T = ∅`. -/
theorem transversal_injective_iff_sdiff_empty {X : Type*} {f : X → X} {T : Set X}
    (hT : (Setoid.ker f).IsTransversal T) : Function.Injective f ↔ Set.univ \ T = ∅ := by
  rw [Set.sdiff_eq_empty, Set.univ_subset_iff, Set.eq_univ_iff_forall]
  have hT' := Setoid.isTransversal_iff_existsUnique_rel.mp hT
  refine ⟨fun hinj x ↦ ?_, fun hTu x₁ x₂ hfx ↦ ?_⟩
  · obtain ⟨z, hxz, hzT⟩ := (hT' x).exists
    exact hinj hxz ▸ hzT
  · exact (hT' x₂).unique ⟨hfx, hTu x₁⟩ ⟨rfl, hTu x₂⟩

/-- Lemma 3.1(ii): a map `f : X → X` is surjective iff `Set.univ \ Set.range f = ∅`. -/
theorem surjective_iff_sdiff_range_empty {X : Type*} {f : X → X} :
    Function.Surjective f ↔ Set.univ \ Set.range f = ∅ := by
  rw [← Set.range_eq_univ, Set.sdiff_eq_empty, Set.univ_subset_iff]

/-- Lemma 3.1(iii): a map `f : X → X` with kernel transversal `T` is bijective iff both
`Set.univ \ T = ∅` and `Set.univ \ Set.range f = ∅`. -/
theorem transversal_bijective_iff_sdiff_empty {X : Type*} {f : X → X} {T : Set X}
    (hT : (Setoid.ker f).IsTransversal T) :
    Function.Bijective f ↔ Set.univ \ T = ∅ ∧ Set.univ \ Set.range f = ∅ :=
  and_congr (transversal_injective_iff_sdiff_empty hT) surjective_iff_sdiff_range_empty

/-- Lemma 3.1(iv): if `f : X → X` is injective and not surjective and `T` is a transversal of
`Setoid.ker f`, then `Set.univ \ T` and `Set.univ \ Set.range f` have distinct cardinalities. -/
theorem transversal_card_sdiff_ne_of_injective_not_surjective {X : Type*} {f : X → X} {T : Set X}
    (hT : (Setoid.ker f).IsTransversal T) (hinj : Function.Injective f)
    (hnsurj : ¬ Function.Surjective f) :
    Cardinal.mk ↥(Set.univ \ T) ≠ Cardinal.mk ↥(Set.univ \ Set.range f) := by
  have hT_emp : Set.univ \ T = ∅ := (transversal_injective_iff_sdiff_empty hT).mp hinj
  have hR_nemp : (Set.univ \ Set.range f).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (mt surjective_iff_sdiff_range_empty.mpr hnsurj)
  have hcard_T : Cardinal.mk ↥(Set.univ \ T) = 0 := by
    rw [hT_emp]
    exact Cardinal.mk_eq_zero _
  have hcard_R : Cardinal.mk ↥(Set.univ \ Set.range f) ≠ 0 := by
    have : Nonempty ↥(Set.univ \ Set.range f) := hR_nemp.to_subtype
    exact Cardinal.mk_ne_zero _
  rw [hcard_T]
  exact hcard_R.symm

end TransversalLemma

section RegularityAndPreInverses

/-- Theorem 3.2 (elementwise): an element `α` of `surjectiveInvariantEndOp X Y`
($\overline{\Omega}(X, Y)$) belongs to `Semigroup.regularSet` iff `α.1 ∈ bijectiveInvariantEndOp X
Y` ($\overline{S}(X, Y)$). -/
theorem mem_regularSet_surjectiveInvariantEndOp_iff {X : Type*} {Y : Set X}
    {α : surjectiveInvariantEndOp X Y} :
    α ∈ Semigroup.regularSet (surjectiveInvariantEndOp X Y) ↔
      α.1 ∈ bijectiveInvariantEndOp X Y := by
  rw [mem_regularSet_iff]
  refine ⟨fun ⟨β, hβ⟩ ↦ ?_, fun hbij ↦ ?_⟩
  · let rα : Y → Y := (surjectiveInvariantEndOp.restrictHom α).1.unop
    let rβ : Y → Y := (surjectiveInvariantEndOp.restrictHom β).1.unop
    have hr : ∀ y : Y, rα (rβ (rα y)) = rα y := fun y ↦
      Subtype.ext (congrArg (fun γ : surjectiveInvariantEndOp X Y ↦ γ.1.unop y.1) hβ.eq)
    have hT : (Setoid.ker rα).IsTransversal (Set.range (rβ ∘ rα)) :=
      Setoid.isTransversal_range_comp_of_isInnerInverse hr
    have hrange : Set.range (rβ ∘ rα) = Set.univ := Set.range_eq_univ.mpr
      ((surjectiveInvariantEndOp.restrictHom β).2.comp
        (surjectiveInvariantEndOp.restrictHom α).2)
    have hinj : Function.Injective rα :=
      (transversal_injective_iff_sdiff_empty hT).mpr (by rw [hrange, Set.sdiff_self])
    refine ⟨surjectiveInvariantEndOp_le_invariantEndOp X Y α.2,
      fun x₁ hx₁ x₂ hx₂ hx ↦ ?_, fun y hy ↦ by rw [← α.2] at hy; exact hy⟩
    exact congrArg Subtype.val (@hinj ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ (Subtype.ext hx))
  · obtain ⟨β, hβ⟩ := isRegular_bijectiveInvariantEndOp X Y ⟨α.1, hbij⟩
    have hval : α.1 * β.1 * α.1 = α.1 := by
      simpa only [Submonoid.coe_mul] using congrArg Subtype.val hβ.eq
    exact ⟨⟨β.1, bijectiveInvariantEndOp_le_surjectiveInvariantEndOp X Y β.2⟩, Subtype.ext hval⟩

/-- Theorem 3.2: the set of von Neumann regular elements of `surjectiveInvariantEndOp X Y`
($\overline{\Omega}(X, Y)$) equals `(bijectiveInvariantEndOp X Y : Set (Function.End X)ᵐᵒᵖ)`
($\overline{S}(X, Y)$) under canonical inclusion into `(Function.End X)ᵐᵒᵖ`. -/
theorem regularSet_surjectiveInvariantEndOp_eq (X : Type*) (Y : Set X) :
    Subtype.val '' Semigroup.regularSet (surjectiveInvariantEndOp X Y) =
      (bijectiveInvariantEndOp X Y : Set (Function.End X)ᵐᵒᵖ) := by
  ext α
  refine ⟨?_, fun hα ↦ ?_⟩
  · rintro ⟨β, hβ, rfl⟩
    exact mem_regularSet_surjectiveInvariantEndOp_iff.mp hβ
  · refine ⟨⟨α, bijectiveInvariantEndOp_le_surjectiveInvariantEndOp X Y hα⟩, ?_, rfl⟩
    exact mem_regularSet_surjectiveInvariantEndOp_iff.mpr hα

/-- Proposition 3.3: the semigroup `surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$) is
von Neumann regular if and only if `Y` is finite. -/
theorem isRegular_surjectiveInvariantEndOp_iff (X : Type*) (Y : Set X) :
    IsRegular (surjectiveInvariantEndOp X Y) ↔ Y.Finite := by
  rw [← bijectiveInvariantEndOp_eq_surjectiveInvariantEndOp_iff]
  refine ⟨fun hreg ↦ le_antisymm (bijectiveInvariantEndOp_le_surjectiveInvariantEndOp X Y)
      (fun α hα ↦ mem_regularSet_surjectiveInvariantEndOp_iff.mp
        (mem_regularSet_iff.mpr (hreg ⟨α, hα⟩))),
    fun hEq α ↦ ?_⟩
  have hmem : α.1 ∈ bijectiveInvariantEndOp X Y := by rw [hEq]; exact α.2
  exact mem_regularSet_iff.mp (mem_regularSet_surjectiveInvariantEndOp_iff.mpr hmem)

/-- Concrete witness on `ℕ` with `Y = {n : ℕ | 0 < n}` showing that
`surjectiveInvariantEndOp ℕ Y` contains non-regular elements (`∉ Semigroup.regularSet`). -/
theorem natDivTwo_not_mem_regularSet_surjectiveInvariantEndOp :
    ∃ α : surjectiveInvariantEndOp ℕ {n : ℕ | 0 < n},
      α ∉ Semigroup.regularSet (surjectiveInvariantEndOp ℕ {n : ℕ | 0 < n}) := by
  let Y : Set ℕ := {n : ℕ | 0 < n}
  let f : ℕ → ℕ := fun n ↦ if n ≤ 1 then 1 else n / 2 + 1
  have hf_img : f '' Y = Y := by
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, -, rfl⟩
      by_cases hx : x ≤ 1 <;> simp [f, Y, hx]
    · have hypos : 0 < y := hy
      by_cases hy1 : y = 1
      · subst hy1
        exact ⟨1, by simp [Y], by simp [f]⟩
      · refine ⟨2 * (y - 1), by simp only [Y, Set.mem_ofPred_eq]; omega, ?_⟩
        have hle : ¬ (2 * (y - 1) ≤ 1) := by omega
        simp only [f, hle, ↓reduceIte]
        omega
  refine ⟨mkSurjectiveInvariantEndOp f hf_img, fun hreg ↦ ?_⟩
  have hbij : Set.BijOn f Y Y :=
    mem_regularSet_surjectiveInvariantEndOp_iff.mp hreg
  have hf23 : f 2 = f 3 := by simp [f]
  have h23 := hbij.injOn (by simp [Y]) (by simp [Y]) hf23
  omega

/-- Lemma 3.11(i): every pre-inverse in `invariantEndOp X Y` ($\overline{T}(X, Y)$) of an
element of `bijectiveInvariantEndOp X Y` ($\overline{S}(X, Y)$) belongs to
`bijectiveInvariantEndOp X Y`. -/
theorem preInverseSet_subset_bijectiveInvariantEndOp {X : Type*} {Y : Set X}
    {α : invariantEndOp X Y} (hα : α.1 ∈ bijectiveInvariantEndOp X Y) :
    Subtype.val '' Semigroup.preInverseSet α ⊆
      (bijectiveInvariantEndOp X Y : Set (Function.End X)ᵐᵒᵖ) := by
  rintro _ ⟨β, hβ, rfl⟩
  have hbijα : Set.BijOn α.1.unop Y Y := hα
  let eα : Y ≃ Y := hbijα.equiv α.1.unop
  let rβ : Y → Y := (invariantEndOp.restrictHom β).unop
  have hr : ∀ y : Y, rβ y = eα.symm y := fun y ↦ by
    have h1 : α.1.unop (β.1.unop (α.1.unop (eα.symm y).1)) = α.1.unop (eα.symm y).1 :=
      congrArg (fun γ : invariantEndOp X Y ↦ γ.1.unop (eα.symm y).1) hβ
    have h2 : eα (rβ (eα (eα.symm y))) = eα (eα.symm y) := Subtype.ext h1
    nth_rw 1 [eα.apply_symm_apply] at h2
    exact eα.injective h2
  refine ⟨β.2, fun x₁ hx₁ x₂ hx₂ hx ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 : (rβ ⟨x₁, hx₁⟩).1 = (rβ ⟨x₂, hx₂⟩).1 := hx
    have h2 : eα.symm ⟨x₁, hx₁⟩ = eα.symm ⟨x₂, hx₂⟩ := by
      rw [← hr ⟨x₁, hx₁⟩, ← hr ⟨x₂, hx₂⟩]
      exact Subtype.ext h1
    exact congrArg Subtype.val (eα.symm.injective h2)
  · refine ⟨(eα ⟨y, hy⟩).1, (eα ⟨y, hy⟩).2, ?_⟩
    change (rβ (eα ⟨y, hy⟩)).1 = y
    rw [hr, eα.symm_apply_apply]

/-- Lemma 3.11(ii): every pre-inverse in `invariantEndOp X Y` ($\overline{T}(X, Y)$) of an
element of `fixingEndOp X Y` ($\mathrm{Fix}(X, Y)$) belongs to `fixingEndOp X Y`. -/
theorem preInverseSet_subset_fixingEndOp {X : Type*} {Y : Set X}
    {α : invariantEndOp X Y} (hα : α.1 ∈ fixingEndOp X Y) :
    Subtype.val '' Semigroup.preInverseSet α ⊆
      (fixingEndOp X Y : Set (Function.End X)ᵐᵒᵖ) := by
  rintro _ ⟨β, hβ, rfl⟩ y hy
  have h1 : α.1.unop (β.1.unop (α.1.unop y)) = α.1.unop y :=
    congrArg (fun γ : invariantEndOp X Y ↦ γ.1.unop y) hβ
  have hαy : α.1.unop y = y := hα hy
  have hαβy : α.1.unop (β.1.unop y) = β.1.unop y := hα (β.2 hy)
  change (β.1.unop : X → X) y = y
  rwa [hαy, hαβy] at h1

/-- Proposition 3.12: the semigroup `fixingEndOp X Y` ($\mathrm{Fix}(X, Y)$) is von Neumann
regular for every `X` and `Y` (proved from Laysirikul's regularity of $\overline{S}(X, Y)$ via
`preInverseSet_subset_fixingEndOp`). -/
theorem isRegular_fixingEndOp_thm (X : Type*) (Y : Set X) : IsRegular (fixingEndOp X Y) :=
  fun α ↦ by
    let αS : bijectiveInvariantEndOp X Y :=
      ⟨α.1, fixingEndOp_le_bijectiveInvariantEndOp X Y α.2⟩
    obtain ⟨β, hβ⟩ := isRegular_bijectiveInvariantEndOp X Y αS
    let αT : invariantEndOp X Y := ⟨α.1, bijectiveInvariantEndOp_le_invariantEndOp X Y αS.2⟩
    let βT : invariantEndOp X Y := ⟨β.1, bijectiveInvariantEndOp_le_invariantEndOp X Y β.2⟩
    have hval : α.1 * β.1 * α.1 = α.1 := by
      simpa only [Submonoid.coe_mul] using congrArg Subtype.val hβ.eq
    have hpre : βT ∈ preInverseSet αT := Subtype.ext hval
    have hβ_fix : β.1 ∈ fixingEndOp X Y :=
      preInverseSet_subset_fixingEndOp (α := αT) α.2 ⟨βT, hpre, rfl⟩
    exact ⟨⟨β.1, hβ_fix⟩, Subtype.ext hval⟩

end RegularityAndPreInverses

end Papers.arxiv_2107_00726
