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

public import Papers.arxiv_2107_00726.Regularity

/-!
# Unit-Regularity of Invariant-Set Transformation Semigroups (`arXiv:2107.00726`, Section 3)

Formalization of the unit-regularity results of Section 3 (Theorems 3.4, 3.5, 3.8, 3.9,
Corollary 3.6, Lemma 3.7, and Proposition 3.13) of Mosarof Sarkar and Shubh N. Singh, *On certain
semigroups of transformations with an invariant set* (*Asian-European Journal of Mathematics* 2022,
`arXiv:2107.00726`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2107_00726.mem_unitRegularSet_bijectiveInvariantEndOp_iff`,
  `Papers.arxiv_2107_00726.unitRegularSet_surjectiveInvariantEndOp_eq`,
  `Papers.arxiv_2107_00726.mem_unitRegularSet_surjectiveInvariantEndOp_iff`:
  elementwise unit-regularity in $\overline{S}(X, Y)$ and $\overline{\Omega}(X, Y)$ and equality
  $\mathrm{ureg}(\overline{\Omega}(X, Y)) = \mathrm{ureg}(\overline{S}(X, Y))$.
- `Papers.arxiv_2107_00726.exists_fixingEndOp_not_mem_unitRegularSet`,
  `Papers.arxiv_2107_00726.isUnitRegular_bijectiveInvariantEndOp_iff`,
  `Papers.arxiv_2107_00726.isUnitRegular_surjectiveInvariantEndOp_iff`,
  `Papers.arxiv_2107_00726.isUnitRegular_fixingEndOp_iff`:
  global unit-regularity characterizations for $\overline{S}(X, Y)$, $\overline{\Omega}(X, Y)$,
  and $\mathrm{Fix}(X, Y)$.
- `Papers.arxiv_2107_00726.intendedDomain_natPos_regularity_and_unitRegularity`,
  `Papers.arxiv_2107_00726.intendedDomain_natZero_regular_not_unitRegular`:
  concrete non-vacuity and separation checks on `ℕ`.

## Source correspondence

- `main.tex` (`arXiv:2107.00726`):
  - Theorem 3.4 (``, lines 242–259):
    `mem_unitRegularSet_bijectiveInvariantEndOp_iff`
  - Theorem 3.5 (``, lines 265–271):
    `unitRegularSet_surjectiveInvariantEndOp_eq`
  - Corollary 3.6 (``, lines 276–278):
    `mem_unitRegularSet_surjectiveInvariantEndOp_iff`
  - Lemma 3.7 (``, lines 282–296):
    `exists_fixingEndOp_not_mem_unitRegularSet`
  - Theorem 3.8 (``, lines 301–316):
    `isUnitRegular_bijectiveInvariantEndOp_iff`
  - Theorem 3.9 (unlabelled, lines 326–335):
    `isUnitRegular_surjectiveInvariantEndOp_iff`
  - Proposition 3.13 (unlabelled, lines 387–397): `isUnitRegular_fixingEndOp_iff`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00726

open Semigroup

section UnitRegularity

/-- Theorem 3.4: an element `α` of `bijectiveInvariantEndOp X Y` ($\overline{S}(X, Y)$) is
unit-regular iff `Setoid.ker α.1.unop` admits a transversal `T` with `Y ⊆ T` and
`#(univ \ T) = #(univ \ range α.1.unop)`. -/
theorem mem_unitRegularSet_bijectiveInvariantEndOp_iff {X : Type*} {Y : Set X}
    {α : bijectiveInvariantEndOp X Y} :
    α ∈ Monoid.unitRegularSet (bijectiveInvariantEndOp X Y) ↔
      ∃ T : Set X, (Setoid.ker α.1.unop).IsTransversal T ∧ Y ⊆ T ∧
        Cardinal.mk ↥(Set.univ \ T) = Cardinal.mk ↥(Set.univ \ Set.range α.1.unop) := by
  classical
  rw [Monoid.mem_unitRegularSet_iff, Monoid.isUnitRegularElem_iff_exists_isUnit]
  let αf : X → X := α.1.unop
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv_unit, hv_eq⟩
    have hv_bij : Function.Bijective v.1.unop := isUnit_bijectiveInvariantEndOp_iff.mp hv_unit
    have had : ∀ x : X, αf (v.1.unop (αf x)) = αf x := fun x ↦
      congrArg (fun γ : bijectiveInvariantEndOp X Y ↦ γ.1.unop x) hv_eq
    let T : Set X := v.1.unop '' Set.range αf
    have hT : (Setoid.ker αf).IsTransversal T :=
      Setoid.isTransversal_iff_existsUnique_rel.mpr fun x ↦ by
        refine ⟨v.1.unop (αf x), ⟨had x, ⟨αf x, ⟨x, rfl⟩, rfl⟩⟩, ?_⟩
        rintro z ⟨hxz, _, ⟨x', rfl⟩, rfl⟩
        exact congrArg v.1.unop (hxz.symm.trans (had x')).symm
    have hYT : Y ⊆ T := fun y hy ↦ by
      obtain ⟨w, hwY, hwy⟩ := v.2.surjOn hy
      obtain ⟨z, _, hzw⟩ := α.2.surjOn hwY
      exact ⟨w, ⟨z, hzw⟩, hwy⟩
    have hcompl_bij : Set.BijOn v.1.unop (Set.univ \ Set.range αf) (Set.univ \ T) := by
      refine ⟨fun y hy ↦ ⟨Set.mem_univ _, fun ⟨w, hw, hwu⟩ ↦ hy.2 (hv_bij.1 hwu ▸ hw)⟩,
        hv_bij.1.injOn, fun z hz ↦ ?_⟩
      obtain ⟨y, rfl⟩ := hv_bij.2 z
      exact ⟨y, ⟨Set.mem_univ y, fun hy ↦ hz.2 ⟨y, hy, rfl⟩⟩, rfl⟩
    exact ⟨T, hT, hYT, Cardinal.mk_congr hcompl_bij.equiv.symm⟩
  · rintro ⟨T, hT, hYT, hcard⟩
    let e₁ : ↥(Set.range αf) ≃ ↥T := hT.bijOn_range.equiv.symm
    obtain ⟨e₂⟩ := Cardinal.eq.mp hcard.symm
    let u : X → X := fun y ↦
      if hy : y ∈ Set.range αf then (e₁ ⟨y, hy⟩).1 else (e₂ ⟨y, Set.mem_univ y, hy⟩).1
    let u_inv : X → X := fun z ↦
      if hz : z ∈ T then (e₁.symm ⟨z, hz⟩).1 else (e₂.symm ⟨z, Set.mem_univ z, hz⟩).1
    have hu_bij : Function.Bijective u := by
      refine Function.bijective_iff_has_inverse.mpr ⟨u_inv, fun y ↦ ?_, fun z ↦ ?_⟩
      · by_cases hy : y ∈ Set.range αf
        · have huy : u y = (e₁ ⟨y, hy⟩).1 := by simp only [u, dite_eq_left hy]
          rw [huy]
          simp only [u_inv, (e₁ ⟨y, hy⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have huy : u y = (e₂ ⟨y, Set.mem_univ y, hy⟩).1 := by simp only [u, hy, ↓reduceDIte]
          have hnotT : (e₂ ⟨y, Set.mem_univ y, hy⟩).1 ∉ T := (e₂ ⟨y, Set.mem_univ y, hy⟩).2.2
          rw [huy]
          simp only [u_inv, hnotT, ↓reduceDIte]
          exact congrArg Subtype.val (e₂.symm_apply_apply ⟨y, Set.mem_univ y, hy⟩)
      · by_cases hz : z ∈ T
        · have hinv : u_inv z = (e₁.symm ⟨z, hz⟩).1 := by simp only [u_inv, dite_eq_left hz]
          rw [hinv]
          simp only [u, (e₁.symm ⟨z, hz⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hinv : u_inv z = (e₂.symm ⟨z, Set.mem_univ z, hz⟩).1 := by
            simp only [u_inv, hz, ↓reduceDIte]
          have hnotR : (e₂.symm ⟨z, Set.mem_univ z, hz⟩).1 ∉ Set.range αf :=
            (e₂.symm ⟨z, Set.mem_univ z, hz⟩).2.2
          rw [hinv]
          simp only [u, hnotR, ↓reduceDIte]
          exact congrArg Subtype.val (e₂.apply_symm_apply ⟨z, Set.mem_univ z, hz⟩)
    have hu_bijY : Set.BijOn u Y Y := by
      have hu_val : ∀ x ∈ Y, u (αf x) = x := fun x hx ↦ by
        have hxR : αf x ∈ Set.range αf := ⟨x, rfl⟩
        simp only [u, dite_eq_left hxR]
        have hback : e₁.symm ⟨x, hYT hx⟩ = ⟨αf x, hxR⟩ := Subtype.ext rfl
        have hfwd : e₁ ⟨αf x, hxR⟩ = ⟨x, hYT hx⟩ := e₁.eq_symm_apply.mp hback.symm
        exact congrArg Subtype.val hfwd
      refine ⟨fun y hy ↦ ?_, hu_bij.1.injOn, fun x hx ↦ ⟨αf x, α.2.mapsTo hx, hu_val x hx⟩⟩
      obtain ⟨x, hx, rfl⟩ := α.2.surjOn hy
      rw [hu_val x hx]
      exact hx
    let v : bijectiveInvariantEndOp X Y := mkBijectiveInvariantEndOp u hu_bijY
    refine ⟨v, isUnit_bijectiveInvariantEndOp_iff.mpr hu_bij,
      bijectiveInvariantEndOp_ext fun x ↦ ?_⟩
    change αf (u (αf x)) = αf x
    have hxR : αf x ∈ Set.range αf := ⟨x, rfl⟩
    simp only [u, dite_eq_left hxR]
    exact congrArg Subtype.val (hT.bijOn_range.equiv.apply_symm_apply ⟨αf x, hxR⟩)

/-- Theorem 3.5: the sets of unit-regular elements of `surjectiveInvariantEndOp X Y`
($\overline{\Omega}(X, Y)$) and `bijectiveInvariantEndOp X Y` ($\overline{S}(X, Y)$) coincide
under canonical inclusion into `(Function.End X)ᵐᵒᵖ`. -/
theorem unitRegularSet_surjectiveInvariantEndOp_eq (X : Type*) (Y : Set X) :
    Subtype.val '' Monoid.unitRegularSet (surjectiveInvariantEndOp X Y) =
      Subtype.val '' Monoid.unitRegularSet (bijectiveInvariantEndOp X Y) := by
  ext α
  refine ⟨?_, ?_⟩
  · rintro ⟨β, hβ, rfl⟩
    obtain ⟨u, hu_unit, hu_eq⟩ := Monoid.isUnitRegularElem_iff_exists_isUnit.mp hβ
    have hbijβ : β.1 ∈ bijectiveInvariantEndOp X Y :=
      mem_regularSet_surjectiveInvariantEndOp_iff.mp
        (mem_regularSet_iff.mpr ⟨u, hu_eq⟩)
    obtain ⟨uS, huS_eq, huS_unit⟩ := isUnit_surjectiveInvariantEndOp_mem_units_bijective hu_unit
    have hval : β.1 * uS.1 * β.1 = β.1 := by
      rw [huS_eq]
      simpa only [Submonoid.coe_mul] using congrArg Subtype.val hu_eq
    refine ⟨⟨β.1, hbijβ⟩, Monoid.mem_unitRegularSet_iff.mpr
      (Monoid.isUnitRegularElem_iff_exists_isUnit.mpr ⟨uS, huS_unit, Subtype.ext hval⟩), rfl⟩
  · rintro ⟨β, hβ, rfl⟩
    obtain ⟨u, hu_unit, hu_eq⟩ := Monoid.isUnitRegularElem_iff_exists_isUnit.mp hβ
    have hu_mem : u.1 ∈ surjectiveInvariantEndOp X Y :=
      bijectiveInvariantEndOp_le_surjectiveInvariantEndOp X Y u.2
    have hu_unitO : IsUnit (⟨u.1, hu_mem⟩ : surjectiveInvariantEndOp X Y) :=
      isUnit_surjectiveInvariantEndOp_iff.mpr (isUnit_bijectiveInvariantEndOp_iff.mp hu_unit)
    have hval : β.1 * u.1 * β.1 = β.1 := by
      simpa only [Submonoid.coe_mul] using congrArg Subtype.val hu_eq
    refine ⟨⟨β.1, bijectiveInvariantEndOp_le_surjectiveInvariantEndOp X Y β.2⟩,
      Monoid.mem_unitRegularSet_iff.mpr (Monoid.isUnitRegularElem_iff_exists_isUnit.mpr
        ⟨⟨u.1, hu_mem⟩, hu_unitO, Subtype.ext hval⟩), rfl⟩

/-- Corollary 3.6: an element `α` of `surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$)
is unit-regular iff `Setoid.ker α.1.unop` admits a transversal `T` with `Y ⊆ T` and
`#(univ \ T) = #(univ \ range α.1.unop)`. -/
theorem mem_unitRegularSet_surjectiveInvariantEndOp_iff {X : Type*} {Y : Set X}
    {α : surjectiveInvariantEndOp X Y} :
    α ∈ Monoid.unitRegularSet (surjectiveInvariantEndOp X Y) ↔
      ∃ T : Set X, (Setoid.ker α.1.unop).IsTransversal T ∧ Y ⊆ T ∧
        Cardinal.mk ↥(Set.univ \ T) = Cardinal.mk ↥(Set.univ \ Set.range α.1.unop) := by
  refine ⟨fun hα ↦ ?_, fun ⟨T, hT, hYT, hcard⟩ ↦ ?_⟩
  · have hmem : α.1 ∈ Subtype.val '' Monoid.unitRegularSet (bijectiveInvariantEndOp X Y) := by
      rw [← unitRegularSet_surjectiveInvariantEndOp_eq X Y]
      exact ⟨α, hα, rfl⟩
    rcases hmem with ⟨β, hβ, hβα⟩
    obtain ⟨T, hT, hYT, hcard⟩ := mem_unitRegularSet_bijectiveInvariantEndOp_iff.mp hβ
    exact ⟨T, hβα ▸ hT, hYT, hβα ▸ hcard⟩
  · have hbij : α.1 ∈ bijectiveInvariantEndOp X Y :=
      ⟨surjectiveInvariantEndOp_le_invariantEndOp X Y α.2,
        fun x₁ hx₁ x₂ hx₂ hx ↦
          (Setoid.isTransversal_iff_existsUnique_rel.mp hT x₂).unique
            ⟨hx, hYT hx₁⟩ ⟨rfl, hYT hx₂⟩,
        fun y hy ↦ by rw [← α.2] at hy; exact hy⟩
    have hβ : (⟨α.1, hbij⟩ : bijectiveInvariantEndOp X Y) ∈
        Monoid.unitRegularSet (bijectiveInvariantEndOp X Y) :=
      mem_unitRegularSet_bijectiveInvariantEndOp_iff.mpr ⟨T, hT, hYT, hcard⟩
    have hmem : α.1 ∈ Subtype.val '' Monoid.unitRegularSet (surjectiveInvariantEndOp X Y) := by
      rw [unitRegularSet_surjectiveInvariantEndOp_eq X Y]
      exact ⟨⟨α.1, hbij⟩, hβ, rfl⟩
    rcases hmem with ⟨γ, hγ, hγα⟩
    exact Subtype.ext hγα ▸ hγ

/-- Lemma 3.7: if `X \ Y` is infinite, there exists an element of `fixingEndOp X Y`
($\mathrm{Fix}(X, Y)$) that is not unit-regular in `bijectiveInvariantEndOp X Y`
($\overline{S}(X, Y)$). -/
theorem exists_fixingEndOp_not_mem_unitRegularSet {X : Type*} {Y : Set X}
    (hXY : (Set.univ \ Y).Infinite) :
    ∃ α : fixingEndOp X Y,
      (⟨α.1, fixingEndOp_le_bijectiveInvariantEndOp X Y α.2⟩ : bijectiveInvariantEndOp X Y) ∉
        Monoid.unitRegularSet (bijectiveInvariantEndOp X Y) := by
  classical
  have : Infinite ↥(Set.univ \ Y) := Set.infinite_coe_iff.mpr hXY
  let ι : ℕ ↪ ↥(Set.univ \ Y) := Infinite.natEmbedding ↥(Set.univ \ Y)
  let σ : ↥(Set.univ \ Y) → ↥(Set.univ \ Y) := fun c ↦
    if hc : c ∈ Set.range ι then ι (Classical.choose hc + 1) else c
  have hσ_inj : Function.Injective σ := fun c₁ c₂ hc ↦ by
    by_cases h₁ : c₁ ∈ Set.range ι <;> by_cases h₂ : c₂ ∈ Set.range ι
    · simp only [σ, h₁, h₂, ↓reduceDIte] at hc
      rw [← Classical.choose_spec h₁, ← Classical.choose_spec h₂, Nat.succ.inj (ι.injective hc)]
    · simp only [σ, h₁, h₂, ↓reduceDIte] at hc
      exact False.elim (h₂ (hc ▸ ⟨Classical.choose h₁ + 1, rfl⟩))
    · simp only [σ, h₁, h₂, ↓reduceDIte] at hc
      exact False.elim (h₁ (hc.symm ▸ ⟨Classical.choose h₂ + 1, rfl⟩))
    · simpa only [σ, h₁, h₂, ↓reduceDIte] using hc
  have hσ_nsurj : ¬ Function.Surjective σ := fun hsurj ↦ by
    obtain ⟨c, hc⟩ := hsurj (ι 0)
    by_cases hcr : c ∈ Set.range ι
    · simp only [σ, hcr, ↓reduceDIte] at hc
      exact Nat.succ_ne_zero _ (ι.injective hc)
    · simp only [σ, hcr, ↓reduceDIte] at hc
      exact hcr (hc ▸ ⟨0, rfl⟩)
  let f : X → X := fun x ↦ if hx : x ∈ Y then x else (σ ⟨x, Set.mem_univ x, hx⟩).1
  have hf_fix : Set.EqOn f id Y := fun y hy ↦ by simp only [f, dite_eq_left hy]; rfl
  have hf_inj : Function.Injective f := fun x₁ x₂ hx ↦ by
    by_cases hx₁ : x₁ ∈ Y <;> by_cases hx₂ : x₂ ∈ Y
    · simpa only [f, dite_eq_left hx₁, dite_eq_left hx₂] using hx
    · simp only [f, dite_eq_left hx₁, hx₂, ↓reduceDIte] at hx
      exact False.elim ((σ ⟨x₂, Set.mem_univ x₂, hx₂⟩).2.2 (hx ▸ hx₁))
    · simp only [f, hx₁, dite_eq_left hx₂, ↓reduceDIte] at hx
      exact False.elim ((σ ⟨x₁, Set.mem_univ x₁, hx₁⟩).2.2 (hx.symm ▸ hx₂))
    · simp only [f, hx₁, hx₂, ↓reduceDIte] at hx
      exact congrArg Subtype.val (hσ_inj (Subtype.ext hx))
  have hf_nsurj : ¬ Function.Surjective f := fun hsurj ↦ hσ_nsurj fun c ↦ by
    obtain ⟨x, hx⟩ := hsurj c.1
    by_cases hxY : x ∈ Y
    · simp only [f, dite_eq_left hxY] at hx
      exact False.elim (c.2.2 (hx ▸ hxY))
    · simp only [f, hxY, ↓reduceDIte] at hx
      exact ⟨⟨x, Set.mem_univ x, hxY⟩, Subtype.ext hx⟩
  refine ⟨mkFixingEndOp f hf_fix, fun hureg ↦ ?_⟩
  obtain ⟨T, hT, _, hcard⟩ := mem_unitRegularSet_bijectiveInvariantEndOp_iff.mp hureg
  have hT' : (Setoid.ker f).IsTransversal T := hT
  have hcard' : Cardinal.mk ↥(Set.univ \ T) = Cardinal.mk ↥(Set.univ \ Set.range f) := hcard
  exact transversal_card_sdiff_ne_of_injective_not_surjective hT' hf_inj hf_nsurj hcard'

private noncomputable def subtypeOrComplDiffEquiv {X : Type*} (A B : Set X) (hAB : A ⊆ B) :
    ↥(Set.univ \ A) ≃ ↥(B \ A) ⊕ ↥(Set.univ \ B) := by
  classical
  exact
    { toFun := fun ⟨x, _, hxA⟩ ↦
        if hxB : x ∈ B then Sum.inl ⟨x, hxB, hxA⟩ else Sum.inr ⟨x, Set.mem_univ x, hxB⟩
      invFun := Sum.elim (fun ⟨x, _, hxA⟩ ↦ ⟨x, Set.mem_univ x, hxA⟩)
        (fun ⟨x, _, hxB⟩ ↦ ⟨x, Set.mem_univ x, fun hxA ↦ hxB (hAB hxA)⟩)
      left_inv := fun ⟨x, _, hxA⟩ ↦ by by_cases hxB : x ∈ B <;> simp [hxB]
      right_inv := by
        rintro (⟨x, hxB, hxA⟩ | ⟨x, _, hxB⟩)
        · simp [hxB]
        · simp [hxB] }

/-- Theorem 3.8: the monoid `bijectiveInvariantEndOp X Y` ($\overline{S}(X, Y)$) is
unit-regular if and only if `X \ Y` is finite. -/
theorem isUnitRegular_bijectiveInvariantEndOp_iff (X : Type*) (Y : Set X) :
    Monoid.IsUnitRegular (bijectiveInvariantEndOp X Y) ↔ (Set.univ \ Y).Finite := by
  classical
  refine ⟨fun hreg ↦ ?_, fun hfin α ↦ ?_⟩
  · by_contra hnotfin
    obtain ⟨α, hα⟩ := exists_fixingEndOp_not_mem_unitRegularSet hnotfin
    exact hα (Monoid.mem_unitRegularSet_iff.mpr
      (hreg ⟨α.1, fixingEndOp_le_bijectiveInvariantEndOp X Y α.2⟩))
  · let αf : X → X := α.1.unop
    let eY : Y ≃ Y := bijectiveInvariantEndOp.restrictEquiv α
    let r : ↥(Set.range αf) → X := fun ⟨y, hy⟩ ↦
      if hyY : y ∈ Y then (eY.symm ⟨y, hyY⟩).1 else Classical.choose hy
    have hr_spec : ∀ z : ↥(Set.range αf), αf (r z) = z.1 := fun ⟨y, hy⟩ ↦ by
      by_cases hyY : y ∈ Y
      · simp only [r, dite_eq_left hyY]
        exact congrArg Subtype.val (eY.apply_symm_apply ⟨y, hyY⟩)
      · simp only [r, hyY, ↓reduceDIte]
        exact Classical.choose_spec hy
    let T : Set X := Set.range r
    have hT : (Setoid.ker αf).IsTransversal T :=
      Setoid.isTransversal_iff_existsUnique_rel.mpr fun x ↦ by
        refine ⟨r ⟨αf x, ⟨x, rfl⟩⟩,
          ⟨hr_spec ⟨αf x, ⟨x, rfl⟩⟩, ⟨⟨αf x, ⟨x, rfl⟩⟩, rfl⟩⟩, ?_⟩
        rintro z ⟨hxz, w, rfl⟩
        have hw : w = ⟨αf x, ⟨x, rfl⟩⟩ := Subtype.ext ((hr_spec w).symm.trans hxz)
        rw [hw]
    have hYT : Y ⊆ T := fun x hx ↦ by
      refine ⟨⟨αf x, ⟨x, rfl⟩⟩, ?_⟩
      have hαxY : αf x ∈ Y := α.2.mapsTo hx
      simp only [r, dite_eq_left hαxY]
      exact congrArg Subtype.val (eY.symm_apply_apply ⟨x, hx⟩)
    have hR : Y ⊆ Set.range αf := fun y hy ↦ by
      obtain ⟨x, _, rfl⟩ := α.2.surjOn hy
      exact ⟨x, rfl⟩
    have hTY_bij : Set.BijOn αf (T \ Y) (Set.range αf \ Y) := by
      refine ⟨fun x ⟨hxT, hxnY⟩ ↦ ⟨⟨x, rfl⟩, fun hαxY ↦ hxnY ?_⟩,
        hT.bijOn_range.injOn.mono Set.sdiff_subset, fun y ⟨hyR, hynY⟩ ↦ ?_⟩
      · obtain ⟨⟨z, hz⟩, rfl⟩ := hxT
        have hzY : z ∈ Y := by rwa [hr_spec ⟨z, hz⟩] at hαxY
        simp only [r, dite_eq_left hzY]
        exact (eY.symm ⟨z, hzY⟩).2
      · refine ⟨r ⟨y, hyR⟩, ⟨⟨⟨y, hyR⟩, rfl⟩, fun hrY ↦ hynY ?_⟩, hr_spec ⟨y, hyR⟩⟩
        have hmem : αf (r ⟨y, hyR⟩) ∈ Y := α.2.mapsTo hrY
        rwa [hr_spec ⟨y, hyR⟩] at hmem
    have : Finite ↥(Set.univ \ Y) := Set.finite_coe_iff.mpr hfin
    have hTY_sub : T \ Y ⊆ Set.univ \ Y := fun x ⟨_, hx⟩ ↦ ⟨Set.mem_univ x, hx⟩
    have hRY_sub : Set.range αf \ Y ⊆ Set.univ \ Y := fun x ⟨_, hx⟩ ↦ ⟨Set.mem_univ x, hx⟩
    have : Finite ↥(T \ Y) := Finite.Set.subset (Set.univ \ Y) hTY_sub
    have : Finite ↥(Set.range αf \ Y) := Finite.Set.subset (Set.univ \ Y) hRY_sub
    have : Finite ↥(Set.univ \ T) :=
      Finite.Set.subset (Set.univ \ Y) fun _ ⟨_, hx⟩ ↦ ⟨Set.mem_univ _, fun hy ↦ hx (hYT hy)⟩
    have : Finite ↥(Set.univ \ Set.range αf) :=
      Finite.Set.subset (Set.univ \ Y) fun _ ⟨_, hx⟩ ↦ ⟨Set.mem_univ _, fun hy ↦ hx (hR hy)⟩
    cases nonempty_fintype ↥(Set.univ \ Y)
    cases nonempty_fintype ↥(T \ Y)
    cases nonempty_fintype ↥(Set.range αf \ Y)
    cases nonempty_fintype ↥(Set.univ \ T)
    cases nonempty_fintype ↥(Set.univ \ Set.range αf)
    have hcard_diff : Fintype.card ↥(T \ Y) = Fintype.card ↥(Set.range αf \ Y) :=
      Fintype.card_congr hTY_bij.equiv
    have hsum_T : Fintype.card ↥(T \ Y) + Fintype.card ↥(Set.univ \ T) =
        Fintype.card ↥(Set.univ \ Y) := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (subtypeOrComplDiffEquiv Y T hYT).symm
    have hsum_R : Fintype.card ↥(Set.range αf \ Y) + Fintype.card ↥(Set.univ \ Set.range αf) =
        Fintype.card ↥(Set.univ \ Y) := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (subtypeOrComplDiffEquiv Y (Set.range αf) hR).symm
    have hcompl_card : Fintype.card ↥(Set.univ \ T) =
        Fintype.card ↥(Set.univ \ Set.range αf) :=
      Nat.add_left_cancel (by rw [hcard_diff] at hsum_T; exact hsum_T.trans hsum_R.symm)
    exact Monoid.mem_unitRegularSet_iff.mp (mem_unitRegularSet_bijectiveInvariantEndOp_iff.mpr
      ⟨T, hT, hYT, Cardinal.mk_congr (Fintype.equivOfCardEq hcompl_card)⟩)

/-- Theorem 3.9: the monoid `surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$) is
unit-regular if and only if `X` is finite. -/
theorem isUnitRegular_surjectiveInvariantEndOp_iff (X : Type*) (Y : Set X) :
    Monoid.IsUnitRegular (surjectiveInvariantEndOp X Y) ↔ Finite X := by
  refine ⟨fun hreg ↦ ?_, fun hfin α ↦ ?_⟩
  · have hY_fin : Y.Finite :=
      (isRegular_surjectiveInvariantEndOp_iff X Y).mp hreg.isRegular
    have hEq : bijectiveInvariantEndOp X Y = surjectiveInvariantEndOp X Y :=
      (bijectiveInvariantEndOp_eq_surjectiveInvariantEndOp_iff X Y).mpr hY_fin
    have hS_ureg : Monoid.IsUnitRegular (bijectiveInvariantEndOp X Y) := fun α ↦ by
      have hα_mem : α.1 ∈ Subtype.val '' Monoid.unitRegularSet (surjectiveInvariantEndOp X Y) :=
        ⟨⟨α.1, hEq ▸ α.2⟩, Monoid.mem_unitRegularSet_iff.mpr (hreg ⟨α.1, hEq ▸ α.2⟩), rfl⟩
      rw [unitRegularSet_surjectiveInvariantEndOp_eq X Y] at hα_mem
      rcases hα_mem with ⟨β, hβ, hβα⟩
      exact Subtype.ext hβα ▸ Monoid.mem_unitRegularSet_iff.mp hβ
    have hcompl_fin : (Set.univ \ Y).Finite :=
      (isUnitRegular_bijectiveInvariantEndOp_iff X Y).mp hS_ureg
    have hcompl_fin' : Yᶜ.Finite := Set.compl_eq_univ_sdiff Y ▸ hcompl_fin
    have huniv_fin : (Set.univ : Set X).Finite :=
      Set.union_compl_self Y ▸ (hY_fin.union hcompl_fin')
    exact Set.finite_univ_iff.mp huniv_fin
  · have hY_fin : Y.Finite := Set.toFinite Y
    have hcompl_fin : (Set.univ \ Y).Finite := Set.toFinite _
    have hbij : α.1 ∈ bijectiveInvariantEndOp X Y := by
      rw [(bijectiveInvariantEndOp_eq_surjectiveInvariantEndOp_iff X Y).mpr hY_fin]
      exact α.2
    have hβ_u : (⟨α.1, hbij⟩ : bijectiveInvariantEndOp X Y) ∈
        Monoid.unitRegularSet (bijectiveInvariantEndOp X Y) :=
      Monoid.mem_unitRegularSet_iff.mpr
        ((isUnitRegular_bijectiveInvariantEndOp_iff X Y).mpr hcompl_fin ⟨α.1, hbij⟩)
    have hmem : α.1 ∈ Subtype.val '' Monoid.unitRegularSet (surjectiveInvariantEndOp X Y) := by
      rw [unitRegularSet_surjectiveInvariantEndOp_eq X Y]
      exact ⟨⟨α.1, hbij⟩, hβ_u, rfl⟩
    rcases hmem with ⟨γ, hγ, hγα⟩
    exact Monoid.mem_unitRegularSet_iff.mp (Subtype.ext hγα ▸ hγ)

/-- Proposition 3.13: the monoid `fixingEndOp X Y` ($\mathrm{Fix}(X, Y)$) is unit-regular if and
only if `X \ Y` is finite (proved via Lemma 3.7, Theorem 3.8, and
`preInverseSet_subset_fixingEndOp`). -/
theorem isUnitRegular_fixingEndOp_iff (X : Type*) (Y : Set X) :
    Monoid.IsUnitRegular (fixingEndOp X Y) ↔ (Set.univ \ Y).Finite := by
  refine ⟨fun hreg ↦ ?_, fun hfin α ↦ ?_⟩
  · by_contra hnotfin
    obtain ⟨α, hα⟩ := exists_fixingEndOp_not_mem_unitRegularSet hnotfin
    exact hα (Monoid.mem_unitRegularSet_iff.mpr
      ((hreg α).map (Submonoid.inclusion (fixingEndOp_le_bijectiveInvariantEndOp X Y))))
  · let αS : bijectiveInvariantEndOp X Y :=
      ⟨α.1, fixingEndOp_le_bijectiveInvariantEndOp X Y α.2⟩
    obtain ⟨u, hu_unit, hu_eq⟩ := Monoid.isUnitRegularElem_iff_exists_isUnit.mp
      ((isUnitRegular_bijectiveInvariantEndOp_iff X Y).mpr hfin αS)
    let αT : invariantEndOp X Y := ⟨α.1, bijectiveInvariantEndOp_le_invariantEndOp X Y αS.2⟩
    let uT : invariantEndOp X Y := ⟨u.1, bijectiveInvariantEndOp_le_invariantEndOp X Y u.2⟩
    have hval : α.1 * u.1 * α.1 = α.1 := by
      simpa only [Submonoid.coe_mul] using congrArg Subtype.val hu_eq
    have hpre : uT ∈ preInverseSet αT := Subtype.ext hval
    have hu_fix : u.1 ∈ fixingEndOp X Y :=
      preInverseSet_subset_fixingEndOp (α := αT) α.2 ⟨uT, hpre, rfl⟩
    have hu_bij : Function.Bijective u.1.unop := isUnit_bijectiveInvariantEndOp_iff.mp hu_unit
    exact Monoid.isUnitRegularElem_iff_exists_isUnit.mpr
      ⟨⟨u.1, hu_fix⟩, isUnit_fixingEndOp_iff.mpr hu_bij, Subtype.ext hval⟩

end UnitRegularity

section IntendedDomainWitnesses

/-- Concrete intended-domain witness on `ℕ` with invariant subset `Y = {n : ℕ | 0 < n}` (`Y`
infinite, `X \ Y = {0}` finite): $\overline{S}$ and $\mathrm{Fix}$ are both regular and
unit-regular, whereas $\overline{\Omega}$ is neither regular nor unit-regular. -/
theorem intendedDomain_natPos_regularity_and_unitRegularity :
    let Y : Set ℕ := {n : ℕ | 0 < n}
    Y.Infinite ∧ (Set.univ \ Y).Finite ∧
      IsRegular (bijectiveInvariantEndOp ℕ Y) ∧ IsRegular (fixingEndOp ℕ Y) ∧
      Monoid.IsUnitRegular (bijectiveInvariantEndOp ℕ Y) ∧
      Monoid.IsUnitRegular (fixingEndOp ℕ Y) ∧
      ¬ IsRegular (surjectiveInvariantEndOp ℕ Y) ∧
      ¬ Monoid.IsUnitRegular (surjectiveInvariantEndOp ℕ Y) := by
  let Y : Set ℕ := {n : ℕ | 0 < n}
  have hY_inf : Y.Infinite := Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ n + 1) (fun _ _ h ↦ Nat.succ.inj h) fun n ↦ by simp [Y]
  have hcompl_eq : Set.univ \ Y = {0} := by
    ext n
    simp [Y]
  have hcompl_fin : (Set.univ \ Y).Finite := by
    rw [hcompl_eq]
    exact Set.finite_singleton 0
  have hnotreg : ¬ IsRegular (surjectiveInvariantEndOp ℕ Y) := by
    rw [isRegular_surjectiveInvariantEndOp_iff]
    exact hY_inf
  have hnotureg : ¬ Monoid.IsUnitRegular (surjectiveInvariantEndOp ℕ Y) := by
    rw [isUnitRegular_surjectiveInvariantEndOp_iff]
    exact not_finite_iff_infinite.mpr inferInstance
  exact ⟨hY_inf, hcompl_fin, isRegular_bijectiveInvariantEndOp ℕ Y, isRegular_fixingEndOp_thm ℕ Y,
    (isUnitRegular_bijectiveInvariantEndOp_iff ℕ Y).mpr hcompl_fin,
    (isUnitRegular_fixingEndOp_iff ℕ Y).mpr hcompl_fin, hnotreg, hnotureg⟩

/-- Concrete intended-domain witness on `ℕ` with invariant subset `Y = {0}` (`Y` finite, `X \ Y`
infinite): $\overline{\Omega} = \overline{S}$ is regular while $\overline{\Omega}$, $\overline{S}$,
and $\mathrm{Fix}$ all fail unit-regularity. -/
theorem intendedDomain_natZero_regular_not_unitRegular :
    let Y : Set ℕ := {0}
    Y.Finite ∧ (Set.univ \ Y).Infinite ∧
      IsRegular (surjectiveInvariantEndOp ℕ Y) ∧
      ¬ Monoid.IsUnitRegular (surjectiveInvariantEndOp ℕ Y) ∧
      ¬ Monoid.IsUnitRegular (bijectiveInvariantEndOp ℕ Y) ∧
      ¬ Monoid.IsUnitRegular (fixingEndOp ℕ Y) := by
  let Y : Set ℕ := {0}
  have hY_fin : Y.Finite := Set.finite_singleton 0
  have hcompl_inf : (Set.univ \ Y).Infinite := Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ n + 1) (fun _ _ h ↦ Nat.succ.inj h) fun n ↦ by simp [Y]
  exact ⟨hY_fin, hcompl_inf, (isRegular_surjectiveInvariantEndOp_iff ℕ Y).mpr hY_fin,
    mt (isUnitRegular_surjectiveInvariantEndOp_iff ℕ Y).mp
      (not_finite_iff_infinite.mpr inferInstance),
    mt (isUnitRegular_bijectiveInvariantEndOp_iff ℕ Y).mp hcompl_inf,
    mt (isUnitRegular_fixingEndOp_iff ℕ Y).mp hcompl_inf⟩

end IntendedDomainWitnesses

end Papers.arxiv_2107_00726
