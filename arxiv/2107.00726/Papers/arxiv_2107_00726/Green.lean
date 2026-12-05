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

public import PaperLib.GroupTheory.Semigroup.InvariantGreen

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Green's Relations $\mathcal{L}, \mathcal{R}, \mathcal{H}, \mathcal{D}$ on
  $\overline{\Omega}(X, Y)$ (`arXiv:2107.00726`, Section 4)

Formalization of the characterizations of Green's relations $\le_{\mathcal{L}}$, $\mathcal{L}$,
$\le_{\mathcal{R}}$, $\mathcal{R}$, $\mathcal{H}$, and $\mathcal{D}$ on
`Semigroup.surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$) from Section 4 of Mosarof
Sarkar and Shubh N. Singh, *On certain semigroups of transformations with an invariant set*
(*Asian-European Journal of Mathematics* 2022, `arXiv:2107.00726`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2107_00726.exists_mul_eq_surjectiveInvariantEndOp_iff`,
  `Papers.arxiv_2107_00726.greenL_surjectiveInvariantEndOp_iff`: characterizations of left
  divisibility and $\mathcal{L}$ on $\overline{\Omega}(X, Y)$ (Lemma 4.1, Theorem 4.2).
- `Papers.arxiv_2107_00726.fiberPartitionOn_eq_iff_mutual_refinement`,
  `Papers.arxiv_2107_00726.exists_eq_mul_surjectiveInvariantEndOp_iff`,
  `Papers.arxiv_2107_00726.greenR_surjectiveInvariantEndOp_iff`,
  `Papers.arxiv_2107_00726.greenH_surjectiveInvariantEndOp_iff`: partition refinement and
  characterizations of right divisibility, $\mathcal{R}$, and $\mathcal{H}$ (Definition 4.3,
  Lemma 4.4, Theorems 4.5 and 4.6).
- `Papers.arxiv_2107_00726.greenL_restrictHom`,
  `Papers.arxiv_2107_00726.greenR_restrictHom`,
  `Papers.arxiv_2107_00726.greenD_restrictHom`,
  `Papers.arxiv_2107_00726.greenD_surjectiveInvariantEndOp_iff`: restriction preservation onto
  $\Omega(Y)$ and characterization of $\mathcal{D}$ (Lemma 4.7, Theorem 4.8).

## Source correspondence

- `main.tex` (`arXiv:2107.00726`):
  - Lemma 4.1 (``, lines 415–451):
    `exists_mul_eq_surjectiveInvariantEndOp_iff`
  - Theorem 4.2 (``, lines 454–460): `greenL_surjectiveInvariantEndOp_iff`
  - Definition 4.3 (``, lines 468–475): `Semigroup.PartitionRefines`,
    `Semigroup.fiberPartitionOn`, `Semigroup.fiberPartition`,
    `fiberPartitionOn_eq_iff_mutual_refinement`
  - Lemma 4.4 (``, lines 483–496):
    `exists_eq_mul_surjectiveInvariantEndOp_iff`
  - Theorem 4.5 (``, lines 499–506): `greenR_surjectiveInvariantEndOp_iff`
  - Theorem 4.6 (unlabelled, lines 510–512): `greenH_surjectiveInvariantEndOp_iff`
  - Lemma 4.7 (``, lines 515–540): `greenL_restrictHom`,
    `greenR_restrictHom`, `greenD_restrictHom`
  - Theorem 4.8 (``, lines 545–573): `greenD_surjectiveInvariantEndOp_iff`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00726

open Semigroup

section GreenLRH

private lemma image_eq_self_of_surjectiveEndOp {X : Type*} {Y : Set X} (γ : surjectiveEndOp Y)
    {h : X → X} (hh : ∀ x : X, ∀ hx : x ∈ Y, h x = (γ.1.unop ⟨x, hx⟩).1) : h '' Y = Y := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [hh x hx]
    exact (γ.1.unop ⟨x, hx⟩).2
  · obtain ⟨⟨x, hx⟩, hxy⟩ := γ.2 ⟨y, hy⟩
    exact ⟨x, hx, (hh x hx).trans (congrArg Subtype.val hxy)⟩

/-- Lemma 4.1: in `surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$), `∃ γ, γ * β = α`
holds iff `Set.range α.1.unop ⊆ Set.range β.1.unop` and every fiber of `restrictHom α` has
cardinality at least that of the corresponding fiber of `restrictHom β`. -/
theorem exists_mul_eq_surjectiveInvariantEndOp_iff {X : Type*} {Y : Set X}
    {α β : surjectiveInvariantEndOp X Y} :
    (∃ γ : surjectiveInvariantEndOp X Y, γ * β = α) ↔
      Set.range α.1.unop ⊆ Set.range β.1.unop ∧
        ∀ y : Y,
          Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom β).1.unop ⁻¹' {y}) ≤
            Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom α).1.unop ⁻¹' {y}) := by
  classical
  let ι : surjectiveInvariantEndOp X Y →* invariantEndOp X Y :=
    Submonoid.inclusion (surjectiveInvariantEndOp_le_invariantEndOp X Y)
  let αf : X → X := α.1.unop
  let βf : X → X := β.1.unop
  refine ⟨?_, fun ⟨hrange, hcard⟩ ↦ ?_⟩
  · rintro ⟨γ, hγ⟩
    have hL_T : GreenLLE (ι α) (ι β) := greenLLE_monoid_iff.mpr ⟨ι γ, congrArg ι hγ⟩
    have hL_Y : GreenLLE (surjectiveInvariantEndOp.restrictHom α)
        (surjectiveInvariantEndOp.restrictHom β) :=
      greenLLE_monoid_iff.mpr
        ⟨surjectiveInvariantEndOp.restrictHom γ,
          (map_mul surjectiveInvariantEndOp.restrictHom γ β).symm.trans
            (congrArg surjectiveInvariantEndOp.restrictHom hγ)⟩
    exact ⟨(invariantEndOp_greenLLE_iff.mp hL_T).1, surjectiveEndOp_greenLLE_iff.mp hL_Y⟩
  · obtain ⟨γ, hγ⟩ := greenLLE_monoid_iff.mp (surjectiveEndOp_greenLLE_iff.mpr hcard)
    let h : X → X := fun x ↦
      if hx : x ∈ Y then (γ.1.unop ⟨x, hx⟩).1 else Classical.choose (hrange ⟨x, rfl⟩)
    have hh_img : h '' Y = Y :=
      image_eq_self_of_surjectiveEndOp γ fun x hx ↦ by simp only [h, dite_eq_left hx]
    refine ⟨mkSurjectiveInvariantEndOp h hh_img, surjectiveInvariantEndOp_ext fun x ↦ ?_⟩
    change βf (h x) = αf x
    by_cases hx : x ∈ Y
    · simp only [h, dite_eq_left hx]
      exact congrArg (fun η : surjectiveEndOp Y ↦ (η.1.unop ⟨x, hx⟩).1) hγ
    · simp only [h, hx, ↓reduceDIte]
      exact Classical.choose_spec (hrange ⟨x, rfl⟩)

/-- Theorem 4.2: Green's $\mathcal{L}$-relation on `surjectiveInvariantEndOp X Y`
($\overline{\Omega}(X, Y)$) holds iff `Set.range α.1.unop = Set.range β.1.unop` and `restrictHom α`,
`restrictHom β` have equipotent fibers at every point of `Y`. -/
theorem greenL_surjectiveInvariantEndOp_iff {X : Type*} {Y : Set X}
    {α β : surjectiveInvariantEndOp X Y} :
    GreenL α β ↔
      Set.range α.1.unop = Set.range β.1.unop ∧
        ∀ y : Y,
          Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom α).1.unop ⁻¹' {y}) =
            Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom β).1.unop ⁻¹' {y}) := by
  rw [greenL_iff, greenLLE_monoid_iff, greenLLE_monoid_iff,
    exists_mul_eq_surjectiveInvariantEndOp_iff, exists_mul_eq_surjectiveInvariantEndOp_iff]
  refine ⟨fun ⟨⟨hr1, hc1⟩, ⟨hr2, hc2⟩⟩ ↦ ⟨Set.Subset.antisymm hr1 hr2,
      fun y ↦ le_antisymm (hc2 y) (hc1 y)⟩,
    fun ⟨hr, hc⟩ ↦ ⟨⟨hr.le, fun y ↦ (hc y).ge⟩, ⟨hr.ge, fun y ↦ (hc y).le⟩⟩⟩

/-- Definition 4.3: mutual block refinement between fiber partition subcollections
`fiberPartitionOn f A` and `fiberPartitionOn g B` coincides with set equality. -/
theorem fiberPartitionOn_eq_iff_mutual_refinement {X : Type*} {f g : X → X} {A B : Set X} :
    fiberPartitionOn f A = fiberPartitionOn g B ↔
      PartitionRefines (fiberPartitionOn f A) (fiberPartitionOn g B) ∧
        PartitionRefines (fiberPartitionOn g B) (fiberPartitionOn f A) :=
  fiberPartitionOn_eq_iff_refines

/-- Lemma 4.4: in `surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$), `∃ γ, β * γ = α`
holds iff `fiberPartition β.1.unop` refines `fiberPartition α.1.unop` and
`fiberPartitionOn β.1.unop Y` refines `fiberPartitionOn α.1.unop Y`. -/
theorem exists_eq_mul_surjectiveInvariantEndOp_iff {X : Type*} {Y : Set X}
    {α β : surjectiveInvariantEndOp X Y} :
    (∃ γ : surjectiveInvariantEndOp X Y, β * γ = α) ↔
      PartitionRefines (fiberPartition β.1.unop) (fiberPartition α.1.unop) ∧
        PartitionRefines (fiberPartitionOn β.1.unop Y) (fiberPartitionOn α.1.unop Y) := by
  let ι : surjectiveInvariantEndOp X Y →* invariantEndOp X Y :=
    Submonoid.inclusion (surjectiveInvariantEndOp_le_invariantEndOp X Y)
  refine ⟨fun ⟨γ, hγ⟩ ↦
      invariantEndOp_greenRLE_iff.mp
        (greenRLE_monoid_iff.mpr ⟨ι γ, (map_mul ι β γ).symm.trans (congrArg ι hγ)⟩),
    fun href ↦ ?_⟩
  obtain ⟨γ, hγ⟩ :=
    greenRLE_monoid_iff.mp ((invariantEndOp_greenRLE_iff (α := ι α) (β := ι β)).mpr href)
  have hcomp : ∀ x : X, γ.1.unop (β.1.unop x) = α.1.unop x := fun x ↦
    congrArg (fun η : invariantEndOp X Y ↦ η.1.unop x) hγ
  have hγ_img : γ.1.unop '' Y = Y := by
    calc γ.1.unop '' Y = γ.1.unop '' (β.1.unop '' Y) := by rw [β.2]
      _ = (γ.1.unop ∘ β.1.unop) '' Y := (Set.image_comp _ _ _).symm
      _ = α.1.unop '' Y := Set.image_congr fun x _ ↦ hcomp x
      _ = Y := α.2
  have hval : (β * mkSurjectiveInvariantEndOp γ.1.unop hγ_img : surjectiveInvariantEndOp X Y).1 =
      α.1 := congrArg (fun η : invariantEndOp X Y ↦ η.1) hγ
  exact ⟨mkSurjectiveInvariantEndOp γ.1.unop hγ_img, Subtype.ext hval⟩

/-- Theorem 4.5: Green's $\mathcal{R}$-relation on `surjectiveInvariantEndOp X Y`
($\overline{\Omega}(X, Y)$) holds iff `fiberPartition α.1.unop = fiberPartition β.1.unop` and
`fiberPartitionOn α.1.unop Y = fiberPartitionOn β.1.unop Y`. -/
theorem greenR_surjectiveInvariantEndOp_iff {X : Type*} {Y : Set X}
    {α β : surjectiveInvariantEndOp X Y} :
    GreenR α β ↔
      fiberPartition α.1.unop = fiberPartition β.1.unop ∧
        fiberPartitionOn α.1.unop Y = fiberPartitionOn β.1.unop Y := by
  rw [greenR_iff, greenRLE_monoid_iff, greenRLE_monoid_iff,
    exists_eq_mul_surjectiveInvariantEndOp_iff, exists_eq_mul_surjectiveInvariantEndOp_iff,
    fiberPartition_eq_iff_refines (f := α.1.unop) (g := β.1.unop),
    fiberPartitionOn_eq_iff_mutual_refinement (f := α.1.unop) (g := β.1.unop)]
  tauto

/-- Theorem 4.6: Green's $\mathcal{H}$-relation on `surjectiveInvariantEndOp X Y`
($\overline{\Omega}(X, Y)$) holds iff `α` and `β` have equal ranges, equal full and $Y$-fiber
partitions, and equipotent `restrictHom` fibers at every point of `Y`. -/
theorem greenH_surjectiveInvariantEndOp_iff {X : Type*} {Y : Set X}
    {α β : surjectiveInvariantEndOp X Y} :
    GreenH α β ↔
      Set.range α.1.unop = Set.range β.1.unop ∧
        fiberPartition α.1.unop = fiberPartition β.1.unop ∧
          fiberPartitionOn α.1.unop Y = fiberPartitionOn β.1.unop Y ∧
            ∀ y : Y,
              Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom α).1.unop ⁻¹' {y}) =
                Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom β).1.unop ⁻¹' {y}) := by
  rw [greenH_iff, greenL_surjectiveInvariantEndOp_iff, greenR_surjectiveInvariantEndOp_iff]
  tauto

end GreenLRH

section GreenDAndRestriction

private lemma image_eq_self_of_perm {X : Type*} {Y : Set X} (π : Equiv.Perm Y) {h : X → X}
    (hh : ∀ y : X, ∀ hy : y ∈ Y, h y = (π ⟨y, hy⟩).1) : h '' Y = Y := by
  ext z
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    rw [hh y hy]
    exact (π ⟨y, hy⟩).2
  · exact ⟨(π.symm ⟨z, hz⟩).1, (π.symm ⟨z, hz⟩).2,
      (hh _ _).trans (congrArg Subtype.val (π.apply_symm_apply ⟨z, hz⟩))⟩

/-- Lemma 4.7(i): restriction to `Y` preserves Green's $\mathcal{L}$-relation from
`surjectiveInvariantEndOp X Y` to `surjectiveEndOp Y`. -/
theorem greenL_restrictHom {X : Type*} {Y : Set X} {α β : surjectiveInvariantEndOp X Y}
    (hL : GreenL α β) :
    GreenL (surjectiveInvariantEndOp.restrictHom α) (surjectiveInvariantEndOp.restrictHom β) := by
  obtain ⟨h1, h2⟩ := greenL_iff.mp hL
  obtain ⟨u, hu⟩ := greenLLE_monoid_iff.mp h1
  obtain ⟨v, hv⟩ := greenLLE_monoid_iff.mp h2
  refine greenL_iff.mpr
    ⟨greenLLE_monoid_iff.mpr ⟨surjectiveInvariantEndOp.restrictHom u,
        (map_mul surjectiveInvariantEndOp.restrictHom u β).symm.trans
          (congrArg surjectiveInvariantEndOp.restrictHom hu)⟩,
     greenLLE_monoid_iff.mpr ⟨surjectiveInvariantEndOp.restrictHom v,
        (map_mul surjectiveInvariantEndOp.restrictHom v α).symm.trans
          (congrArg surjectiveInvariantEndOp.restrictHom hv)⟩⟩

/-- Lemma 4.7(ii): restriction to `Y` preserves Green's $\mathcal{R}$-relation from
`surjectiveInvariantEndOp X Y` to `surjectiveEndOp Y`. -/
theorem greenR_restrictHom {X : Type*} {Y : Set X} {α β : surjectiveInvariantEndOp X Y}
    (hR : GreenR α β) :
    GreenR (surjectiveInvariantEndOp.restrictHom α) (surjectiveInvariantEndOp.restrictHom β) := by
  obtain ⟨h1, h2⟩ := greenR_iff.mp hR
  obtain ⟨u, hu⟩ := greenRLE_monoid_iff.mp h1
  obtain ⟨v, hv⟩ := greenRLE_monoid_iff.mp h2
  refine greenR_iff.mpr
    ⟨greenRLE_monoid_iff.mpr ⟨surjectiveInvariantEndOp.restrictHom u,
        (map_mul surjectiveInvariantEndOp.restrictHom β u).symm.trans
          (congrArg surjectiveInvariantEndOp.restrictHom hu)⟩,
     greenRLE_monoid_iff.mpr ⟨surjectiveInvariantEndOp.restrictHom v,
        (map_mul surjectiveInvariantEndOp.restrictHom α v).symm.trans
          (congrArg surjectiveInvariantEndOp.restrictHom hv)⟩⟩

/-- Lemma 4.7(iii): restriction to `Y` preserves Green's $\mathcal{D}$-relation from
`surjectiveInvariantEndOp X Y` to `surjectiveEndOp Y`. -/
theorem greenD_restrictHom {X : Type*} {Y : Set X} {α β : surjectiveInvariantEndOp X Y}
    (hD : GreenD α β) :
    GreenD (surjectiveInvariantEndOp.restrictHom α) (surjectiveInvariantEndOp.restrictHom β) := by
  obtain ⟨γ, hL, hR⟩ := greenD_iff.mp hD
  exact greenD_iff.mpr
    ⟨surjectiveInvariantEndOp.restrictHom γ, greenL_restrictHom hL, greenR_restrictHom hR⟩

/-- Theorem 4.8: Green's $\mathcal{D}$-relation on `surjectiveInvariantEndOp X Y`
($\overline{\Omega}(X, Y)$) holds iff `Set.range α.1.unop \ Y` and `Set.range β.1.unop \ Y` have
equal cardinality and a permutation of `Y` matches fiber cardinalities of `restrictHom α` and
`restrictHom β`. -/
theorem greenD_surjectiveInvariantEndOp_iff {X : Type*} {Y : Set X}
    {α β : surjectiveInvariantEndOp X Y} :
    GreenD α β ↔
      Cardinal.mk ↥(Set.range α.1.unop \ Y) = Cardinal.mk ↥(Set.range β.1.unop \ Y) ∧
        ∃ π : Equiv.Perm Y,
          ∀ y : Y,
            Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom α).1.unop ⁻¹' {y}) =
              Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom β).1.unop ⁻¹' {π y}) := by
  classical
  let ι : surjectiveInvariantEndOp X Y →* invariantEndOp X Y :=
    Submonoid.inclusion (surjectiveInvariantEndOp_le_invariantEndOp X Y)
  refine ⟨fun hD ↦ ⟨invariantEndOp_greenD_card_sdiff (hD.map ι.toMulHom),
      surjectiveEndOp_greenD_iff.mp (greenD_restrictHom hD)⟩,
    fun ⟨hcard, π, hπ⟩ ↦ ?_⟩
  obtain ⟨θ⟩ := Cardinal.eq.mp hcard.symm
  let αf : X → X := α.1.unop
  let βf : X → X := β.1.unop
  let τ : X → X := fun z ↦
    if hz : z ∈ Y then (π.symm ⟨z, hz⟩).1
    else if hzR : z ∈ Set.range βf \ Y then (θ ⟨z, hzR⟩).1 else z
  have hτ_img : τ '' Y = Y :=
    image_eq_self_of_perm π.symm fun y hy ↦ by simp only [τ, dite_eq_left hy]
  let τOp : surjectiveInvariantEndOp X Y := mkSurjectiveInvariantEndOp τ hτ_img
  let h : surjectiveInvariantEndOp X Y := β * τOp
  have hrange : Set.range αf = Set.range h.1.unop := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      by_cases hzY : αf x ∈ Y
      · obtain ⟨y, _, hyEq⟩ := h.2.symm ▸ hzY
        exact ⟨y, hyEq⟩
      · let z₀ := θ.symm ⟨αf x, ⟨x, rfl⟩, hzY⟩
        obtain ⟨w, hwEq⟩ := z₀.2.1
        have hwNY : z₀.1 ∉ Y := z₀.2.2
        refine ⟨w, ?_⟩
        change τ (βf w) = αf x
        have hβR : βf w ∈ Set.range βf \ Y := ⟨⟨w, rfl⟩, fun hmem ↦ hwNY (hwEq ▸ hmem)⟩
        simp only [τ, hβR.2, ↓reduceDIte, dite_eq_left hβR]
        have hsub : (⟨βf w, hβR⟩ : ↥(Set.range βf \ Y)) = z₀ := Subtype.ext hwEq
        rw [hsub, show θ z₀ = ⟨αf x, ⟨x, rfl⟩, hzY⟩ from θ.apply_symm_apply _]
    · rintro ⟨x, rfl⟩
      change τ (βf x) ∈ Set.range αf
      by_cases hβx : βf x ∈ Y
      · simp only [τ, dite_eq_left hβx]
        have hαimg : αf '' Y = Y := α.2
        have hmem : (π.symm ⟨βf x, hβx⟩).1 ∈ αf '' Y := hαimg.symm ▸ (π.symm ⟨βf x, hβx⟩).2
        obtain ⟨y, _, hyEq⟩ := hmem
        exact ⟨y, hyEq⟩
      · have hβR : βf x ∈ Set.range βf \ Y := ⟨⟨x, rfl⟩, hβx⟩
        simp only [τ, hβx, ↓reduceDIte, dite_eq_left hβR]
        exact (θ ⟨βf x, hβR⟩).2.1
  have hL : GreenL α h := greenL_surjectiveInvariantEndOp_iff.mpr ⟨hrange, fun y ↦ by
    have hpre : (surjectiveInvariantEndOp.restrictHom h).1.unop ⁻¹' {y} =
        (surjectiveInvariantEndOp.restrictHom β).1.unop ⁻¹' {π y} := by
      ext z
      have hβz : βf z.1 ∈ Y := (surjectiveInvariantEndOp_le_invariantEndOp X Y β.2) z.2
      have hhz : ((surjectiveInvariantEndOp.restrictHom h).1.unop z).1 =
          (π.symm ⟨βf z.1, hβz⟩).1 := by
        change τ (βf z.1) = (π.symm ⟨βf z.1, hβz⟩).1
        simp only [τ, dite_eq_left hβz]
      constructor
      · intro hzy
        apply Subtype.ext
        have h1 : π.symm ⟨βf z.1, hβz⟩ = y :=
          Subtype.ext (hhz.symm.trans (congrArg Subtype.val hzy))
        exact congrArg Subtype.val (π.symm_apply_eq.mp h1)
      · intro hzy
        apply Subtype.ext
        have h1 : ⟨βf z.1, hβz⟩ = π y := Subtype.ext (congrArg Subtype.val hzy)
        exact hhz.trans (congrArg Subtype.val (π.symm_apply_eq.mpr h1))
    rw [hpre]
    exact hπ y⟩
  have hτ_inj : ∀ x₁ x₂ : X, τ (βf x₁) = τ (βf x₂) ↔ βf x₁ = βf x₂ := fun x₁ x₂ ↦ by
    refine ⟨fun heq ↦ ?_, fun hEq ↦ congrArg τ hEq⟩
    by_cases hx₁ : βf x₁ ∈ Y <;> by_cases hx₂ : βf x₂ ∈ Y
    · simp only [τ, dite_eq_left hx₁, dite_eq_left hx₂] at heq
      exact congrArg Subtype.val (π.symm.injective (Subtype.ext heq))
    · have hx₂R : βf x₂ ∈ Set.range βf \ Y := ⟨⟨x₂, rfl⟩, hx₂⟩
      simp only [τ, dite_eq_left hx₁, hx₂, ↓reduceDIte, dite_eq_left hx₂R] at heq
      exact False.elim ((θ ⟨βf x₂, hx₂R⟩).2.2 (heq ▸ (π.symm ⟨βf x₁, hx₁⟩).2))
    · have hx₁R : βf x₁ ∈ Set.range βf \ Y := ⟨⟨x₁, rfl⟩, hx₁⟩
      simp only [τ, hx₁, ↓reduceDIte, dite_eq_left hx₁R, dite_eq_left hx₂] at heq
      exact False.elim ((θ ⟨βf x₁, hx₁R⟩).2.2 (heq.symm ▸ (π.symm ⟨βf x₂, hx₂⟩).2))
    · have hx₁R : βf x₁ ∈ Set.range βf \ Y := ⟨⟨x₁, rfl⟩, hx₁⟩
      have hx₂R : βf x₂ ∈ Set.range βf \ Y := ⟨⟨x₂, rfl⟩, hx₂⟩
      simp only [τ, hx₁, hx₂, ↓reduceDIte, dite_eq_left hx₁R, dite_eq_left hx₂R] at heq
      exact congrArg Subtype.val (θ.injective (Subtype.ext heq))
  let hFun : X → X := h.1.unop
  have hpart : fiberPartition h.1.unop = fiberPartition β.1.unop := by
    change fiberPartition hFun = fiberPartition βf
    ext S
    rw [mem_fiberPartition_iff, mem_fiberPartition_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨βf x, ⟨x, rfl⟩, Set.ext fun z ↦ ?_⟩
      change τ (βf z) = τ (βf x) ↔ βf z = βf x
      exact hτ_inj z x
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨hFun x, ⟨x, rfl⟩, Set.ext fun z ↦ ?_⟩
      change βf z = βf x ↔ τ (βf z) = τ (βf x)
      exact (hτ_inj z x).symm
  have hpartY : fiberPartitionOn h.1.unop Y = fiberPartitionOn β.1.unop Y := by
    change fiberPartitionOn hFun Y = fiberPartitionOn βf Y
    ext S
    rw [mem_fiberPartitionOn_iff, mem_fiberPartitionOn_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨⟨x, hx⟩, hy⟩, rfl⟩
      have hx' : τ (βf x) = y := hx
      have hβxY : βf x ∈ Y := by
        by_contra hnotY
        have hβR : βf x ∈ Set.range βf \ Y := ⟨⟨x, rfl⟩, hnotY⟩
        have hτ_val : τ (βf x) = (θ ⟨βf x, hβR⟩).1 := by
          simp only [τ, hnotY, ↓reduceDIte, dite_eq_left hβR]
        exact (θ ⟨βf x, hβR⟩).2.2 (hτ_val ▸ hx'.symm ▸ hy)
      refine ⟨βf x, ⟨⟨x, rfl⟩, hβxY⟩, Set.ext fun z ↦ ?_⟩
      change τ (βf z) = y ↔ βf z = βf x
      rw [← hx']
      exact hτ_inj z x
    · rintro ⟨y, ⟨⟨x, hx⟩, hy⟩, rfl⟩
      have hβx : βf x = y := hx
      have hβxY : βf x ∈ Y := hβx.symm ▸ hy
      have hτ_mem : τ (βf x) ∈ Y := by
        simp only [τ, dite_eq_left hβxY]
        exact (π.symm ⟨βf x, hβxY⟩).2
      refine ⟨τ (βf x), ⟨⟨x, rfl⟩, hτ_mem⟩, Set.ext fun z ↦ ?_⟩
      change βf z = y ↔ τ (βf z) = τ (βf x)
      rw [← hβx]
      exact (hτ_inj z x).symm
  have hR : GreenR h β := greenR_surjectiveInvariantEndOp_iff.mpr ⟨hpart, hpartY⟩
  exact greenD_iff.mpr ⟨h, hL, hR⟩

end GreenDAndRestriction

end Papers.arxiv_2107_00726
