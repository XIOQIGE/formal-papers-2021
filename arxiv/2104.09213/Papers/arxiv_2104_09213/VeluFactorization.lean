/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karameris, "A computational proof of the
   existence of the Dual Isogeny", arXiv:2104.09213, https://arxiv.org/abs/2104.09213. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Perfect
public import Papers.arxiv_2104_09213.Normalized
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Basic

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Map
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Naturality
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Coordinates
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Equation

/-!
# Vélu Coset-Sum Factorization and Isogeny Factorization Propositions

Formalizes Section 2 (`Dual_Iso.tex:60-87`) of Markos Karameris, *"A computational proof of the
existence of the Dual Isogeny"*, `arXiv:2104.09213`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_09213.veluImageSubgroup`: image of a finite subgroup `Φ` under the Vélu
  isogeny `veluIsogeny W Φ'`.
* `Papers.arxiv_2104_09213.fieldPullback_veluIsogeny_veluX` and
  `Papers.arxiv_2104_09213.fieldPullback_veluIsogeny_veluY`: Karameris's exact coset-sum
  identities pulling back the Vélu coordinates of `Φ / Φ'` along `veluIsogeny W Φ'`.
* `Papers.arxiv_2104_09213.veluCurve_veluImageSubgroup` and
  `Papers.arxiv_2104_09213.veluIsogeny_comp_veluIsogeny`: explicit Vélu factorization for
  nested finite subgroups `Φ' ≤ Φ`.
* `Papers.arxiv_2104_09213.geometricKer`: geometric kernel of an isogeny over
  `SeparableClosure F`.
* `Papers.arxiv_2104_09213.existsUnique_comp_eq_of_isNormalized`: Proposition 2 (``,
  `Dual_Iso.tex:62-72`) over an arbitrary field `F`, proved via Karameris's Vélu coset-sum
  factorization over `SeparableClosure F` and Galois descent (with rational-kernel versions
  `existsUnique_comp_eq_of_isNormalized_of_card_ker` and
  `existsUnique_comp_eq_of_isNormalized_of_isSepClosed`).
* `Papers.arxiv_2104_09213.existsUnique_comp_eq_of_isSeparable`: separable case of Proposition 1
  (``, `Dual_Iso.tex:80-83`) over an arbitrary field `F`.
* `Papers.arxiv_2104_09213.exists_iterateRelativeFrobeniusIsogeny_comp_isSeparable_eq`:
  left-Frobenius factorization `ψ = π^r ∘ ψ_sep` over a perfect field (`Dual_Iso.tex:84-86`).
* `Papers.arxiv_2104_09213.existsUnique_comp_eq`: full Proposition 1
  (`Dual_Iso.tex:47-49, 84-87`) over an arbitrary perfect field `F` (with rational-kernel corollary
  `existsUnique_comp_eq_of_isSepClosed`).

## Source correspondence

* Section 2 Proposition (``, `Dual_Iso.tex:62-72`):
  `fieldPullback_veluIsogeny_veluX`, `fieldPullback_veluIsogeny_veluY`,
  `veluCurve_veluImageSubgroup`, `veluIsogeny_comp_veluIsogeny`,
  `existsUnique_comp_eq_of_isNormalized_of_card_ker`,
  `existsUnique_comp_eq_of_isNormalized_of_isSepClosed`,
  `existsUnique_comp_eq_of_isNormalized`, `pointMap_zero_and_surjective_of_comp_eq`.
* Section 2 proof of separable Proposition 1 (`Dual_Iso.tex:80-83`):
  `existsUnique_comp_eq_of_isSeparable`.
* Section 2 Remark (`Dual_Iso.tex:84-87`):
  `exists_iterateRelativeFrobeniusIsogeny_comp_isSeparable_eq`, `existsUnique_comp_eq`,
  `existsUnique_comp_eq_of_isSepClosed`.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny

namespace Papers.arxiv_2104_09213

section VeluCosetSum

variable {F : Type*} [Field F] [DecidableEq F]

/-- Translation commutes with `fieldPullback` of any separable isogeny over an arbitrary field `F`,
proved by descending from `AlgebraicClosure F` via injectivity of `FunctionField.map`. -/
private theorem translation_fieldPullback_pointMap
    {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁ W₂)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField]
    (P : W₁.Point) (z : W₂.FunctionField) :
    φ.fieldPullback
        (Affine.translation W₂ (Affine.Point.equivBaseChangeSelf W₂ ((Hom.ofIsogeny φ).pointMap P))
          z) =
      Affine.translation W₁ (Affine.Point.equivBaseChangeSelf W₁ P) (φ.fieldPullback z) := by
  classical
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  have : Algebra.IsSeparable (φ.map ι).fieldPullback.fieldRange (W₁.map ι).FunctionField :=
    Isogeny.isSeparable_map φ ι
  apply (Affine.FunctionField.map W₁ ι).injective
  rw [← Isogeny.map_fieldPullback_map φ ι,
    Affine.FunctionField.map_translation W₂ ι ((Hom.ofIsogeny φ).pointMap P) z,
    ← Hom.pointMap_map (Hom.ofIsogeny φ) ι P,
    Hom.ofIsogeny_map φ ι,
    Hom.pointMap_ofIsogeny_eq_toPointHom (φ.map ι),
    ← Isogeny.translation_fieldPullback (φ.map ι) (P.mapAlong ι ι.injective),
    Isogeny.map_fieldPullback_map φ ι,
    ← Affine.FunctionField.map_translation W₁ ι P (φ.fieldPullback z)]

/-- The image subgroup `H = φ(Φ)` on `veluCurve W Φ'` of a subgroup `Φ` of `W(F)` under
`φ = veluIsogeny W Φ'`. -/
noncomputable def veluImageSubgroup (W : WeierstrassCurve F) [W.IsElliptic]
    (Φ' Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ'] :
    AddSubgroup ((Affine.veluCurve W.toAffine Φ')⁄F).toAffine.Point :=
  let φ := Affine.veluIsogeny W.toAffine Φ'
  let e := Affine.Point.equivBaseChangeSelf W.toAffine
  let e₁ := Affine.Point.equivBaseChangeSelf (Affine.veluCurve W.toAffine Φ').toAffine
  Φ.map (e₁.toAddMonoidHom.comp ((Hom.ofIsogeny φ).pointMapHom.comp e.symm.toAddMonoidHom))

theorem veluImageSubgroup_def (W : WeierstrassCurve F) [W.IsElliptic]
    (Φ' Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ'] :
    veluImageSubgroup W Φ' Φ =
      Φ.map ((Affine.Point.equivBaseChangeSelf
        (Affine.veluCurve W.toAffine Φ').toAffine).toAddMonoidHom.comp
        ((Hom.ofIsogeny (Affine.veluIsogeny W.toAffine Φ')).pointMapHom.comp
          (Affine.Point.equivBaseChangeSelf W.toAffine).symm.toAddMonoidHom)) := by
  simp only [veluImageSubgroup]

@[simp]
theorem mem_veluImageSubgroup_iff (W : WeierstrassCurve F) [W.IsElliptic]
    (Φ' Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ']
    (Q : ((Affine.veluCurve W.toAffine Φ')⁄F).toAffine.Point) :
    Q ∈ veluImageSubgroup W Φ' Φ ↔
      ∃ P ∈ Φ,
        Affine.Point.equivBaseChangeSelf (Affine.veluCurve W.toAffine Φ').toAffine
          ((Hom.ofIsogeny (Affine.veluIsogeny W.toAffine Φ')).pointMap
            ((Affine.Point.equivBaseChangeSelf W.toAffine).symm P)) = Q := by
  simp [veluImageSubgroup_def, AddSubgroup.mem_map]

instance instFiniteVeluImageSubgroup (W : WeierstrassCurve F) [W.IsElliptic]
    (Φ' Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ'] [Finite Φ] :
    Finite (veluImageSubgroup W Φ' Φ) := by
  rw [veluImageSubgroup_def]
  have hΦ : Set.Finite (Φ : Set (W⁄F).toAffine.Point) := Set.toFinite _
  exact (hΦ.image _).to_subtype

private lemma xCoord_equivBaseChangeSelf_symm (W : WeierstrassCurve.Affine F)
    (P : (W⁄F).toAffine.Point) :
    ((Affine.Point.equivBaseChangeSelf W).symm P).xCoord = P.xCoord := by
  simp

private lemma yCoord_equivBaseChangeSelf_symm (W : WeierstrassCurve.Affine F)
    (P : (W⁄F).toAffine.Point) :
    ((Affine.Point.equivBaseChangeSelf W).symm P).yCoord = P.yCoord := by
  simp

private lemma veluImage_xCoord_eq_sum (W : WeierstrassCurve F) [W.IsElliptic]
    {Φ' : AddSubgroup (W⁄F).toAffine.Point} [Fintype Φ']
    (g : (W⁄F).toAffine.Point) :
    (Affine.Point.equivBaseChangeSelf (Affine.veluCurve W.toAffine Φ').toAffine
      ((Hom.ofIsogeny (Affine.veluIsogeny W.toAffine Φ')).pointMap
        ((Affine.Point.equivBaseChangeSelf W.toAffine).symm g))).xCoord =
      (∑ Q : Φ', (g + Q.1).xCoord) - ∑ Q : Φ', Q.1.xCoord := by
  set φ := Affine.veluIsogeny W.toAffine Φ'
  set e := Affine.Point.equivBaseChangeSelf W.toAffine
  set e₁ := Affine.Point.equivBaseChangeSelf (Affine.veluCurve W.toAffine Φ').toAffine
  by_cases hg : g ∈ Φ'
  · have hzero : (Hom.ofIsogeny φ).pointMap (e.symm g) = 0 := by
      rw [TauCeti.VeluPointMap.pointMap_velu_eq_zero_iff Φ' φ
        (Affine.fieldPullback_veluIsogeny_genericX W.toAffine Φ')]
      simpa [e] using hg
    rw [hzero, map_zero, Affine.Point.xCoord_zero]
    have hshift : (∑ Q : Φ', (g + Q.1).xCoord) = ∑ Q : Φ', Q.1.xCoord :=
      Fintype.sum_equiv (Equiv.addLeft (⟨g, hg⟩ : Φ')) _ _ fun Q ↦ rfl
    rw [hshift, sub_self]
  · have hg' : e (e.symm g) ∉ Φ' := by simpa [e] using hg
    have hcoords := TauCeti.VeluPointMap.pointMap_velu_coords Φ' φ
      (Affine.fieldPullback_veluIsogeny_genericX W.toAffine Φ')
      (Affine.fieldPullback_veluIsogeny_genericY W.toAffine Φ') hg'
    rw [TauCeti.VeluPointMap.xCoord_equivBaseChangeSelf, hcoords.2.1, Finset.sum_sub_distrib,
      Subsingleton.elim (Fintype.ofFinite Φ') ‹Fintype Φ'›]
    congr 1
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [← map_add, xCoord_equivBaseChangeSelf_symm]

private lemma veluImage_yCoord_eq_sum (W : WeierstrassCurve F) [W.IsElliptic]
    {Φ' : AddSubgroup (W⁄F).toAffine.Point} [Fintype Φ']
    (g : (W⁄F).toAffine.Point) :
    (Affine.Point.equivBaseChangeSelf (Affine.veluCurve W.toAffine Φ').toAffine
      ((Hom.ofIsogeny (Affine.veluIsogeny W.toAffine Φ')).pointMap
        ((Affine.Point.equivBaseChangeSelf W.toAffine).symm g))).yCoord =
      (∑ Q : Φ', (g + Q.1).yCoord) - ∑ Q : Φ', Q.1.yCoord := by
  set φ := Affine.veluIsogeny W.toAffine Φ'
  set e := Affine.Point.equivBaseChangeSelf W.toAffine
  set e₁ := Affine.Point.equivBaseChangeSelf (Affine.veluCurve W.toAffine Φ').toAffine
  by_cases hg : g ∈ Φ'
  · have hzero : (Hom.ofIsogeny φ).pointMap (e.symm g) = 0 := by
      rw [TauCeti.VeluPointMap.pointMap_velu_eq_zero_iff Φ' φ
        (Affine.fieldPullback_veluIsogeny_genericX W.toAffine Φ')]
      simpa [e] using hg
    rw [hzero, map_zero, Affine.Point.yCoord_zero]
    have hshift : (∑ Q : Φ', (g + Q.1).yCoord) = ∑ Q : Φ', Q.1.yCoord :=
      Fintype.sum_equiv (Equiv.addLeft (⟨g, hg⟩ : Φ')) _ _ fun Q ↦ rfl
    rw [hshift, sub_self]
  · have hg' : e (e.symm g) ∉ Φ' := by simpa [e] using hg
    have hcoords := TauCeti.VeluPointMap.pointMap_velu_coords Φ' φ
      (Affine.fieldPullback_veluIsogeny_genericX W.toAffine Φ')
      (Affine.fieldPullback_veluIsogeny_genericY W.toAffine Φ') hg'
    rw [TauCeti.VeluPointMap.yCoord_equivBaseChangeSelf, hcoords.2.2, Finset.sum_sub_distrib,
      Subsingleton.elim (Fintype.ofFinite Φ') ‹Fintype Φ'›]
    congr 1
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [← map_add, yCoord_equivBaseChangeSelf_symm]

/-- Bijection `H × Φ' ≃ Φ` induced by choosing coset representatives `s : H → Φ` of the
surjection `Φ → H = φ(Φ)` with kernel `Φ'`. -/
private theorem veluCosetEquiv (W : WeierstrassCurve F) [W.IsElliptic]
    {Φ' Φ : AddSubgroup (W⁄F).toAffine.Point} [Finite Φ'] (hsub : Φ' ≤ Φ) :
    let H := veluImageSubgroup W Φ' Φ
    ∃ s : H → Φ,
      (∀ h : H,
        Affine.Point.equivBaseChangeSelf (Affine.veluCurve W.toAffine Φ').toAffine
          ((Hom.ofIsogeny (Affine.veluIsogeny W.toAffine Φ')).pointMap
            ((Affine.Point.equivBaseChangeSelf W.toAffine).symm (s h).1)) = h.1) ∧
      Function.Bijective (fun p : H × Φ' ↦ (⟨(s p.1).1 + p.2.1,
        Φ.add_mem (s p.1).2 (hsub p.2.2)⟩ : Φ)) := by
  set φ := Affine.veluIsogeny W.toAffine Φ'
  set e := Affine.Point.equivBaseChangeSelf W.toAffine
  set e₁ := Affine.Point.equivBaseChangeSelf (Affine.veluCurve W.toAffine Φ').toAffine
  set f : (W⁄F).toAffine.Point →+ ((Affine.veluCurve W.toAffine Φ')⁄F).toAffine.Point :=
    e₁.toAddMonoidHom.comp ((Hom.ofIsogeny φ).pointMapHom.comp e.symm.toAddMonoidHom)
  have hf_apply : ∀ P, f P = e₁ ((Hom.ofIsogeny φ).pointMap (e.symm P)) := fun P ↦ by
    simp [f, Hom.pointMapHom_apply]
  have hf_zero : ∀ P, f P = 0 ↔ P ∈ Φ' := fun P ↦ by
    rw [hf_apply, map_eq_zero_iff _ e₁.injective,
      TauCeti.VeluPointMap.pointMap_velu_eq_zero_iff Φ' φ
        (Affine.fieldPullback_veluIsogeny_genericX W.toAffine Φ'), e.apply_symm_apply]
  have hrep : ∀ h : veluImageSubgroup W Φ' Φ, ∃ g : Φ, f g.1 = h.1 := fun h ↦ by
    obtain ⟨P, hP, hPQ⟩ := (mem_veluImageSubgroup_iff W Φ' Φ h.1).mp h.2
    exact ⟨⟨P, hP⟩, (hf_apply P).trans hPQ⟩
  choose s hs using hrep
  refine ⟨s, fun h ↦ (hf_apply _).symm.trans (hs h), ?_, ?_⟩
  · intro ⟨h₁, Q₁⟩ ⟨h₂, Q₂⟩ heq
    have hval : (s h₁).1 + Q₁.1 = (s h₂).1 + Q₂.1 := congrArg Subtype.val heq
    have hf_eq : h₁.1 = h₂.1 := by
      have := congrArg f hval
      rw [map_add, map_add, hs h₁, hs h₂, (hf_zero Q₁.1).mpr Q₁.2,
        (hf_zero Q₂.1).mpr Q₂.2, add_zero, add_zero] at this
      exact this
    have hh : h₁ = h₂ := Subtype.ext hf_eq
    subst hh
    have hQ : Q₁ = Q₂ := Subtype.ext (add_left_cancel hval)
    rw [hQ]
  · intro P
    have hmem : f P.1 ∈ veluImageSubgroup W Φ' Φ :=
      (mem_veluImageSubgroup_iff W Φ' Φ (f P.1)).mpr ⟨P.1, P.2, (hf_apply P.1).symm⟩
    let h : veluImageSubgroup W Φ' Φ := ⟨f P.1, hmem⟩
    have hdiff : P.1 - (s h).1 ∈ Φ' := by
      rw [← hf_zero, map_sub, hs h]
      exact sub_self (f P.1)
    refine ⟨(h, ⟨P.1 - (s h).1, hdiff⟩), Subtype.ext ?_⟩
    simp [add_sub_cancel]

/-- **Vélu Coset-Sum Identity for `veluX`** (`Dual_Iso.tex:66-68`): pulling back the Vélu
`x`-coordinate for the quotient image subgroup `H = φ(Φ)` along `φ = veluIsogeny W Φ'` recovers
`W.veluX Φ`. -/
theorem fieldPullback_veluIsogeny_veluX (W : WeierstrassCurve F) [W.IsElliptic]
    {Φ' Φ : AddSubgroup (W⁄F).toAffine.Point} [Finite Φ'] [Finite Φ] (hsub : Φ' ≤ Φ) :
    (Affine.veluIsogeny W.toAffine Φ').fieldPullback
        ((Affine.veluCurve W.toAffine Φ').toAffine.veluX (veluImageSubgroup W Φ' Φ)) =
      W.toAffine.veluX Φ := by
  set W₁ := Affine.veluCurve W.toAffine Φ'
  set φ := Affine.veluIsogeny W.toAffine Φ'
  set H := veluImageSubgroup W Φ' Φ
  set e := Affine.Point.equivBaseChangeSelf W.toAffine
  let _ := Fintype.ofFinite Φ'
  let _ := Fintype.ofFinite Φ
  let _ := Fintype.ofFinite H
  obtain ⟨s, hs, hbij⟩ := veluCosetEquiv W hsub
  let eqv := Equiv.ofBijective _ hbij
  rw [Affine.veluX_def, map_sub, map_sum, AlgHom.commutes, map_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ h : H,
      φ.fieldPullback (Affine.translation W₁.toAffine h.1 W₁.toAffine.genericX) -
          algebraMap F W.toAffine.FunctionField h.1.xCoord =
        (∑ Q : Φ', Affine.translation W.toAffine ((s h).1 + Q.1) W.toAffine.genericX) -
          algebraMap F W.toAffine.FunctionField (∑ Q : Φ', ((s h).1 + Q.1).xCoord) := fun h ↦ by
    have htr : φ.fieldPullback (Affine.translation W₁.toAffine h.1 W₁.toAffine.genericX) =
        (∑ Q : Φ', Affine.translation W.toAffine ((s h).1 + Q.1) W.toAffine.genericX) -
          algebraMap F W.toAffine.FunctionField (∑ Q : Φ', Q.1.xCoord) := by
      rw [← hs h, translation_fieldPullback_pointMap φ (e.symm (s h).1) W₁.toAffine.genericX,
        e.apply_symm_apply, Affine.fieldPullback_veluIsogeny_genericX, Affine.veluX_def,
        map_sub, map_sum, AlgEquiv.commutes]
      congr 1
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      rw [add_comm (s h).1 Q.1, Affine.translation_add, AlgEquiv.trans_apply]
    have hx : h.1.xCoord =
        (∑ Q : Φ', ((s h).1 + Q.1).xCoord) - ∑ Q : Φ', Q.1.xCoord := by
      rw [← hs h]
      exact veluImage_xCoord_eq_sum W (s h).1
    rw [htr, hx, map_sub]
    ring
  refine (Finset.sum_congr rfl fun h _ ↦ hterm h).trans ?_
  rw [Finset.sum_sub_distrib, ← map_sum, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type', Affine.veluX_def]
  congr 1
  · exact Fintype.sum_equiv eqv _ _ fun _ ↦ rfl
  · congr 1
    exact Fintype.sum_equiv eqv _ _ fun _ ↦ rfl

/-- **Vélu Coset-Sum Identity for `veluY`** (`Dual_Iso.tex:66-68`): pulling back the Vélu
`y`-coordinate for the quotient image subgroup `H = φ(Φ)` along `φ = veluIsogeny W Φ'` recovers
`W.veluY Φ`. -/
theorem fieldPullback_veluIsogeny_veluY (W : WeierstrassCurve F) [W.IsElliptic]
    {Φ' Φ : AddSubgroup (W⁄F).toAffine.Point} [Finite Φ'] [Finite Φ] (hsub : Φ' ≤ Φ) :
    (Affine.veluIsogeny W.toAffine Φ').fieldPullback
        ((Affine.veluCurve W.toAffine Φ').toAffine.veluY (veluImageSubgroup W Φ' Φ)) =
      W.toAffine.veluY Φ := by
  set W₁ := Affine.veluCurve W.toAffine Φ'
  set φ := Affine.veluIsogeny W.toAffine Φ'
  set H := veluImageSubgroup W Φ' Φ
  set e := Affine.Point.equivBaseChangeSelf W.toAffine
  let _ := Fintype.ofFinite Φ'
  let _ := Fintype.ofFinite Φ
  let _ := Fintype.ofFinite H
  obtain ⟨s, hs, hbij⟩ := veluCosetEquiv W hsub
  let eqv := Equiv.ofBijective _ hbij
  rw [Affine.veluY_def, map_sub, map_sum, AlgHom.commutes, map_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ h : H,
      φ.fieldPullback (Affine.translation W₁.toAffine h.1 W₁.toAffine.genericY) -
          algebraMap F W.toAffine.FunctionField h.1.yCoord =
        (∑ Q : Φ', Affine.translation W.toAffine ((s h).1 + Q.1) W.toAffine.genericY) -
          algebraMap F W.toAffine.FunctionField (∑ Q : Φ', ((s h).1 + Q.1).yCoord) := fun h ↦ by
    have htr : φ.fieldPullback (Affine.translation W₁.toAffine h.1 W₁.toAffine.genericY) =
        (∑ Q : Φ', Affine.translation W.toAffine ((s h).1 + Q.1) W.toAffine.genericY) -
          algebraMap F W.toAffine.FunctionField (∑ Q : Φ', Q.1.yCoord) := by
      rw [← hs h, translation_fieldPullback_pointMap φ (e.symm (s h).1) W₁.toAffine.genericY,
        e.apply_symm_apply, Affine.fieldPullback_veluIsogeny_genericY, Affine.veluY_def,
        map_sub, map_sum, AlgEquiv.commutes]
      congr 1
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      rw [add_comm (s h).1 Q.1, Affine.translation_add, AlgEquiv.trans_apply]
    have hy : h.1.yCoord =
        (∑ Q : Φ', ((s h).1 + Q.1).yCoord) - ∑ Q : Φ', Q.1.yCoord := by
      rw [← hs h]
      exact veluImage_yCoord_eq_sum W (s h).1
    rw [htr, hy, map_sub]
    ring
  refine (Finset.sum_congr rfl fun h _ ↦ hterm h).trans ?_
  rw [Finset.sum_sub_distrib, ← map_sum, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type', Affine.veluY_def]
  congr 1
  · exact Fintype.sum_equiv eqv _ _ fun _ ↦ rfl
  · congr 1
    exact Fintype.sum_equiv eqv _ _ fun _ ↦ rfl

/-- The iterated Vélu quotient curve `(W / Φ') / φ(Φ)` equals `W / Φ` identically. -/
theorem veluCurve_veluImageSubgroup (W : WeierstrassCurve F) [W.IsElliptic]
    {Φ' Φ : AddSubgroup (W⁄F).toAffine.Point} [Finite Φ'] [Finite Φ] (hsub : Φ' ≤ Φ) :
    Affine.veluCurve (Affine.veluCurve W.toAffine Φ').toAffine (veluImageSubgroup W Φ' Φ) =
      Affine.veluCurve W.toAffine Φ := by
  apply Affine.eq_veluCurve_of_equation W.toAffine Φ
  have heq := Affine.equation_veluX_veluY (Affine.veluCurve W.toAffine Φ').toAffine
    (veluImageSubgroup W Φ' Φ)
  rw [Affine.equation_iff] at heq ⊢
  have hmap := congrArg (Affine.veluIsogeny W.toAffine Φ').fieldPullback heq
  simp only [map_add, map_mul, map_pow, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, AlgHom.commutes,
    fieldPullback_veluIsogeny_veluX W hsub, fieldPullback_veluIsogeny_veluY W hsub] at hmap ⊢
  exact hmap

/-- **Explicit Vélu Factorization**: for finite subgroups `Φ' ≤ Φ`, composing `veluIsogeny W Φ'`
with `veluIsogeny (W / Φ') (φ(Φ))` recovers `veluIsogeny W Φ`. -/
theorem veluIsogeny_comp_veluIsogeny (W : WeierstrassCurve F) [W.IsElliptic]
    {Φ' Φ : AddSubgroup (W⁄F).toAffine.Point} [Finite Φ'] [Finite Φ] (hsub : Φ' ≤ Φ) :
    (variableChangeIsogeny 1
        (by rw [one_smul, veluCurve_veluImageSubgroup W hsub])).comp
      ((Affine.veluIsogeny (Affine.veluCurve W.toAffine Φ').toAffine
          (veluImageSubgroup W Φ' Φ)).comp
        (Affine.veluIsogeny W.toAffine Φ')) =
      Affine.veluIsogeny W.toAffine Φ := by
  set W₁ := Affine.veluCurve W.toAffine Φ'
  set H := veluImageSubgroup W Φ' Φ
  have hcurve : Affine.veluCurve W₁.toAffine H = Affine.veluCurve W.toAffine Φ :=
    veluCurve_veluImageSubgroup W hsub
  have h1 : (1 : VariableChange F) • (Affine.veluCurve W₁.toAffine H).toAffine =
      (Affine.veluCurve W.toAffine Φ).toAffine := by rw [one_smul, hcurve]
  have h1_X : ((variableChangeIsogeny 1 h1).comp (Affine.veluIsogeny W₁.toAffine H)).fieldPullback
      (Affine.veluCurve W.toAffine Φ).toAffine.genericX = W₁.toAffine.veluX H := by
    have haux : ∀ (V : WeierstrassCurve F) (hV : Affine.veluCurve W₁.toAffine H = V),
        ((variableChangeIsogeny 1 (by rw [one_smul, hV])).comp
            (Affine.veluIsogeny W₁.toAffine H)).fieldPullback V.toAffine.genericX =
          W₁.toAffine.veluX H := by
      rintro V rfl
      rw [variableChangeIsogeny_one, id_comp, Affine.fieldPullback_veluIsogeny_genericX]
    exact haux _ hcurve
  have h1_Y : ((variableChangeIsogeny 1 h1).comp (Affine.veluIsogeny W₁.toAffine H)).fieldPullback
      (Affine.veluCurve W.toAffine Φ).toAffine.genericY = W₁.toAffine.veluY H := by
    have haux : ∀ (V : WeierstrassCurve F) (hV : Affine.veluCurve W₁.toAffine H = V),
        ((variableChangeIsogeny 1 (by rw [one_smul, hV])).comp
            (Affine.veluIsogeny W₁.toAffine H)).fieldPullback V.toAffine.genericY =
          W₁.toAffine.veluY H := by
      rintro V rfl
      rw [variableChangeIsogeny_one, id_comp, Affine.fieldPullback_veluIsogeny_genericY]
    exact haux _ hcurve
  apply Isogeny.eq_of_pullback_coords rfl
  · rw [← Isogeny.fieldPullback_algebraMap, ← Isogeny.fieldPullback_algebraMap,
      ← AdjoinRoot.mk_C, ← Affine.genericX_def, ← Isogeny.comp_assoc, Isogeny.comp_fieldPullback,
      AlgHom.comp_apply, h1_X, fieldPullback_veluIsogeny_veluX W hsub,
      Affine.fieldPullback_veluIsogeny_genericX]
  · rw [← Isogeny.fieldPullback_algebraMap, ← Isogeny.fieldPullback_algebraMap,
      ← AdjoinRoot.mk_X, ← Affine.genericY_def, ← Isogeny.comp_assoc, Isogeny.comp_fieldPullback,
      AlgHom.comp_apply, h1_Y, fieldPullback_veluIsogeny_veluY W hsub,
      Affine.fieldPullback_veluIsogeny_genericY]

end VeluCosetSum

section NormalizedFactorization

variable {F : Type*} [Field F]

/-- The geometric kernel of an isogeny `φ : W₁ → W₂`, defined as the set of points over
`SeparableClosure F` in the kernel of `φ.baseChange (SeparableClosure F)`. -/
noncomputable def geometricKer {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    Set ((W₁⁄(SeparableClosure F))⁄(SeparableClosure F)).toAffine.Point :=
  let _ := Classical.decEq (SeparableClosure F)
  ((φ.baseChange (SeparableClosure F)).ker : Set _)

theorem mem_geometricKer_iff {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) [d : DecidableEq (SeparableClosure F)]
    {P : ((W₁⁄(SeparableClosure F))⁄(SeparableClosure F)).toAffine.Point} :
    P ∈ geometricKer φ ↔ P ∈ (φ.baseChange (SeparableClosure F)).ker := by
  have hsub : Classical.decEq (SeparableClosure F) = d := Subsingleton.elim _ _
  change P ∈ (let _ := Classical.decEq (SeparableClosure F)
    ((φ.baseChange (SeparableClosure F)).ker : Set _)) ↔ _
  cases hsub
  rfl

private lemma isNormalized_map {K : Type*} [Field K]
    {W₁ W₂ : WeierstrassCurve.Affine F} (φ : Isogeny W₁ W₂) (f : F →+* K)
    (hφ : IsNormalized φ) : IsNormalized (φ.map f) := by
  rw [isNormalized_iff] at hφ ⊢
  simpa only [map_one, one_smul] using
    Isogeny.map_pullbackDifferential_invariantDifferential_eq_smul φ f (c := 1)
      (by rw [one_smul]; exact hφ)

/-- Galois descent of a factoring isogeny from `SeparableClosure F` down to `F`. -/
private theorem existsUnique_comp_eq_of_separableClosure
    {W W₁ W₂ : WeierstrassCurve F}
    {φ : Isogeny W.toAffine W₁.toAffine} {ψ : Isogeny W.toAffine W₂.toAffine}
    (hK : ∃ χK : Isogeny (W₁⁄(SeparableClosure F)).toAffine (W₂⁄(SeparableClosure F)).toAffine,
      χK.comp (φ.baseChange (SeparableClosure F)) = ψ.baseChange (SeparableClosure F)) :
    ∃! χ : Isogeny W₁.toAffine W₂.toAffine, χ.comp φ = ψ := by
  obtain ⟨χK, hχK⟩ := hK
  have hfixed : ∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F,
      χK.galoisConj W₁ W₂ σ = χK := fun σ ↦ by
    apply (Isogeny.comp_right_inj (φ := φ.baseChange (SeparableClosure F))).mp
    calc (χK.galoisConj W₁ W₂ σ).comp (φ.baseChange (SeparableClosure F))
      _ = (χK.galoisConj W₁ W₂ σ).comp
            ((φ.baseChange (SeparableClosure F)).galoisConj W W₁ σ) := by
          rw [Isogeny.galoisConj_map_algebraMap]
      _ = (χK.comp (φ.baseChange (SeparableClosure F))).galoisConj W W₂ σ :=
          (Isogeny.galoisConj_comp W W₁ W₂ χK (φ.baseChange (SeparableClosure F)) σ).symm
      _ = (ψ.baseChange (SeparableClosure F)).galoisConj W W₂ σ := by rw [hχK]
      _ = ψ.baseChange (SeparableClosure F) := Isogeny.galoisConj_map_algebraMap W W₂ ψ σ
      _ = χK.comp (φ.baseChange (SeparableClosure F)) := hχK.symm
  obtain ⟨χ, hχ_map, _⟩ := (Isogeny.existsUnique_map_eq_iff_galoisFixed W₁ W₂ χK).mpr hfixed
  have hcomp : χ.comp φ = ψ := by
    obtain ⟨α, _, huniq⟩ :=
      (Isogeny.existsUnique_map_eq_iff_galoisFixed W W₂ (ψ.baseChange (SeparableClosure F))).mpr
        (Isogeny.galoisConj_map_algebraMap W W₂ ψ)
    have h1 : χ.comp φ = α := huniq (χ.comp φ) (by
      change (χ.comp φ).map (algebraMap F (SeparableClosure F)) =
        ψ.baseChange (SeparableClosure F)
      rw [Isogeny.comp_map, hχ_map]
      exact hχK)
    exact h1.trans (huniq ψ rfl).symm
  exact ⟨χ, hcomp, fun χ' hcomp' ↦ Isogeny.comp_right_inj.mp (hcomp'.trans hcomp.symm)⟩

/-- **Proposition 2 (rational-kernel Vélu form)** (``, `Dual_Iso.tex:62-72`): for
normalized isogenies `φ : W → W₁` and `ψ : W → W₂` with `Nat.card φ.ker = φ.degree`,
`Nat.card ψ.ker = ψ.degree`, and `φ.ker ≤ ψ.ker`, there exists a unique isogeny `χ : W₁ → W₂`
with `χ ∘ φ = ψ`, and `χ` is normalized. Proved via
`existsUnique_normalized_variableChange_veluIsogeny` and `veluIsogeny_comp_veluIsogeny`. -/
theorem existsUnique_comp_eq_of_isNormalized_of_card_ker [DecidableEq F]
    {W W₁ W₂ : WeierstrassCurve F} [W.IsElliptic] [W₁.IsElliptic] [W₂.IsElliptic]
    {φ : Isogeny W.toAffine W₁.toAffine} {ψ : Isogeny W.toAffine W₂.toAffine}
    (hφ_norm : IsNormalized φ) (hψ_norm : IsNormalized ψ)
    (hφ_card : Nat.card φ.ker = φ.degree) (hψ_card : Nat.card ψ.ker = ψ.degree)
    (hker : φ.ker ≤ ψ.ker) :
    ∃! χ : Isogeny W₁.toAffine W₂.toAffine, χ.comp φ = ψ ∧ IsNormalized χ := by
  obtain ⟨C₁, ⟨_, hC₁, hφ_eq⟩, _⟩ :=
    existsUnique_normalized_variableChange_veluIsogeny φ hφ_card hφ_norm
  obtain ⟨C₂, ⟨_, hC₂, hψ_eq⟩, _⟩ :=
    existsUnique_normalized_variableChange_veluIsogeny ψ hψ_card hψ_norm
  have hC₁inv : C₁⁻¹ • W₁.toAffine = (Affine.veluCurve W.toAffine φ.ker).toAffine :=
    inv_smul_eq_iff.mpr hC₁.symm
  have h1 : (1 : VariableChange F) •
      (Affine.veluCurve (Affine.veluCurve W.toAffine φ.ker).toAffine
        (veluImageSubgroup W φ.ker ψ.ker)).toAffine =
      (Affine.veluCurve W.toAffine ψ.ker).toAffine := by
    rw [one_smul, veluCurve_veluImageSubgroup W hker]
  let χ : Isogeny W₁.toAffine W₂.toAffine :=
    (variableChangeIsogeny C₂ hC₂).comp
      ((variableChangeIsogeny 1 h1).comp
        ((Affine.veluIsogeny (Affine.veluCurve W.toAffine φ.ker).toAffine
            (veluImageSubgroup W φ.ker ψ.ker)).comp
          (variableChangeIsogeny C₁⁻¹ hC₁inv)))
  have hcomp : χ.comp φ = ψ := by
    calc χ.comp φ
      _ = (variableChangeIsogeny C₂ hC₂).comp
            ((variableChangeIsogeny 1 h1).comp
              ((Affine.veluIsogeny (Affine.veluCurve W.toAffine φ.ker).toAffine
                  (veluImageSubgroup W φ.ker ψ.ker)).comp
                (((variableChangeIsogeny C₁⁻¹ hC₁inv).comp
                  (variableChangeIsogeny C₁ hC₁)).comp
                  (Affine.veluIsogeny W.toAffine φ.ker)))) := by
          conv_lhs => rw [← hφ_eq]
          simp only [χ, Isogeny.comp_assoc]
      _ = (variableChangeIsogeny C₂ hC₂).comp
            ((variableChangeIsogeny 1 h1).comp
              ((Affine.veluIsogeny (Affine.veluCurve W.toAffine φ.ker).toAffine
                  (veluImageSubgroup W φ.ker ψ.ker)).comp
                (Affine.veluIsogeny W.toAffine φ.ker))) := by
          rw [variableChangeIsogeny_inv_comp, Isogeny.id_comp]
      _ = (variableChangeIsogeny C₂ hC₂).comp (Affine.veluIsogeny W.toAffine ψ.ker) := by
          rw [veluIsogeny_comp_veluIsogeny W hker]
      _ = ψ := hψ_eq
  have hχ_norm : IsNormalized χ := isNormalized_of_comp_left (hcomp.symm ▸ hψ_norm) hφ_norm
  refine ⟨χ, ⟨hcomp, hχ_norm⟩, fun χ' ⟨hcomp', _⟩ ↦ ?_⟩
  exact Isogeny.comp_right_inj.mp (hcomp'.trans hcomp.symm)

/-- Corollary of Proposition 2 (``, `Dual_Iso.tex:62-72`) over a separably closed field:
normalized isogenies are automatically separable with `Nat.card ker = degree`. -/
theorem existsUnique_comp_eq_of_isNormalized_of_isSepClosed [IsSepClosed F] [DecidableEq F]
    {W W₁ W₂ : WeierstrassCurve F} [W.IsElliptic] [W₁.IsElliptic] [W₂.IsElliptic]
    {φ : Isogeny W.toAffine W₁.toAffine} {ψ : Isogeny W.toAffine W₂.toAffine}
    (hφ_norm : IsNormalized φ) (hψ_norm : IsNormalized ψ)
    (hker : φ.ker ≤ ψ.ker) :
    ∃! χ : Isogeny W₁.toAffine W₂.toAffine, χ.comp φ = ψ ∧ IsNormalized χ := by
  have := isSeparable_of_isNormalized hφ_norm
  have := isSeparable_of_isNormalized hψ_norm
  exact existsUnique_comp_eq_of_isNormalized_of_card_ker hφ_norm hψ_norm
    (Isogeny.card_ker_eq_degree φ) (Isogeny.card_ker_eq_degree ψ) hker

/-- **Proposition 2** (``, `Dual_Iso.tex:62-72`) over an arbitrary field `F`: for
normalized isogenies `φ : W → W₁` and `ψ : W → W₂` with `geometricKer φ ≤ geometricKer ψ`, there
exists a unique isogeny `χ : W₁ → W₂` over `F` with `χ ∘ φ = ψ`, and `χ` is normalized. Proved via
Karameris's Vélu coset-sum factorization over `SeparableClosure F` and Galois descent. -/
theorem existsUnique_comp_eq_of_isNormalized
    {W W₁ W₂ : WeierstrassCurve F} [W.IsElliptic] [W₁.IsElliptic] [W₂.IsElliptic]
    {φ : Isogeny W.toAffine W₁.toAffine} {ψ : Isogeny W.toAffine W₂.toAffine}
    (hφ_norm : IsNormalized φ) (hψ_norm : IsNormalized ψ)
    (hker : geometricKer φ ≤ geometricKer ψ) :
    ∃! χ : Isogeny W₁.toAffine W₂.toAffine, χ.comp φ = ψ ∧ IsNormalized χ := by
  classical
  let ι : F →+* SeparableClosure F := algebraMap F (SeparableClosure F)
  have hkerK : (φ.baseChange (SeparableClosure F)).ker ≤
      (ψ.baseChange (SeparableClosure F)).ker := fun P hP ↦
    (mem_geometricKer_iff ψ).mp (hker ((mem_geometricKer_iff φ).mpr hP))
  obtain ⟨χK, ⟨hχK, _⟩, _⟩ := existsUnique_comp_eq_of_isNormalized_of_isSepClosed
    (isNormalized_map φ ι hφ_norm) (isNormalized_map ψ ι hψ_norm) hkerK
  obtain ⟨χ, hcomp, huniq⟩ := existsUnique_comp_eq_of_separableClosure ⟨χK, hχK⟩
  exact ⟨χ, ⟨hcomp, isNormalized_of_comp_left (hcomp.symm ▸ hψ_norm) hφ_norm⟩,
    fun χ' ⟨hcomp', _⟩ ↦ huniq χ' hcomp'⟩

/-- Remark at `Dual_Iso.tex:69-71`: any factor `χ` with `χ ∘ φ = ψ` maps `0` to `0`, and is
surjective on `F`-points whenever `ψ` is surjective on `F`-points. -/
theorem pointMap_zero_and_surjective_of_comp_eq [DecidableEq F]
    {W W₁ W₂ : WeierstrassCurve.Affine F} [W.IsElliptic] [W₁.IsElliptic] [W₂.IsElliptic]
    {φ : Isogeny W W₁} {ψ : Isogeny W W₂} {χ : Isogeny W₁ W₂} (hcomp : χ.comp φ = ψ) :
    (Hom.ofIsogeny χ).pointMap 0 = 0 ∧
      (Function.Surjective (Hom.ofIsogeny ψ).pointMap →
        Function.Surjective (Hom.ofIsogeny χ).pointMap) := by
  refine ⟨Hom.pointMap_zero _, fun hsurj Q ↦ ?_⟩
  obtain ⟨P, hP⟩ := hsurj Q
  refine ⟨(Hom.ofIsogeny φ).pointMap P, ?_⟩
  rw [← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny, hcomp, hP]

end NormalizedFactorization

section SeparableFactorization

variable {F : Type*} [Field F]

private lemma ker_variableChangeIsogeny_comp [DecidableEq F]
    {W₁ W₂ W₃ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
    (C : VariableChange F) (hC : C • W₂ = W₃) (φ : Isogeny W₁ W₂) :
    ((variableChangeIsogeny C hC).comp φ).ker = φ.ker := by
  apply le_antisymm
  · have hCinv : C⁻¹ • W₃ = W₂ := by rw [← hC, inv_smul_smul]
    have hle := Isogeny.ker_le_ker_comp (variableChangeIsogeny C⁻¹ hCinv)
      ((variableChangeIsogeny C hC).comp φ)
    rwa [← Isogeny.comp_assoc, variableChangeIsogeny_inv_comp, Isogeny.id_comp] at hle
  · exact Isogeny.ker_le_ker_comp (variableChangeIsogeny C hC) φ

/-- Post-composing by a variable-change isomorphism preserves `geometricKer`. -/
theorem geometricKer_variableChangeIsogeny_comp
    {W₁ W₂ W₃ : WeierstrassCurve F} [W₁.IsElliptic]
    (C : VariableChange F) (hC : C • W₂.toAffine = W₃.toAffine)
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    geometricKer ((variableChangeIsogeny C hC).comp φ) = geometricKer φ := by
  classical
  let ι : F →+* SeparableClosure F := algebraMap F (SeparableClosure F)
  have hker : (((variableChangeIsogeny C hC).comp φ).map ι).ker = (φ.map ι).ker := by
    rw [Isogeny.comp_map]
    apply le_antisymm
    · have hCinv : C⁻¹ • W₃.toAffine = W₂.toAffine := by rw [← hC, inv_smul_smul]
      have hle := Isogeny.ker_le_ker_comp ((variableChangeIsogeny C⁻¹ hCinv).map ι)
        (((variableChangeIsogeny C hC).map ι).comp (φ.map ι))
      rwa [← Isogeny.comp_assoc, ← Isogeny.comp_map (variableChangeIsogeny C⁻¹ hCinv),
        variableChangeIsogeny_inv_comp, Isogeny.id_map, Isogeny.id_comp] at hle
    · exact Isogeny.ker_le_ker_comp ((variableChangeIsogeny C hC).map ι) (φ.map ι)
  ext P
  rw [mem_geometricKer_iff, mem_geometricKer_iff]
  change P ∈ (((variableChangeIsogeny C hC).comp φ).map ι).ker ↔ P ∈ (φ.map ι).ker
  rw [hker]

/-- **Proposition 1 for separable isogenies** (`Dual_Iso.tex:80-83`) over an arbitrary field `F`:
proved by normalizing `φ` and `ψ` via `exists_variableChangeIsogeny_comp_isNormalized`, applying
`existsUnique_comp_eq_of_isNormalized`, and conjugating by the normalizing variable changes. -/
theorem existsUnique_comp_eq_of_isSeparable
    {W W₁ W₂ : WeierstrassCurve F} [W.IsElliptic] [W₁.IsElliptic] [W₂.IsElliptic]
    {φ : Isogeny W.toAffine W₁.toAffine} {ψ : Isogeny W.toAffine W₂.toAffine}
    (hφ_sep : Algebra.IsSeparable φ.fieldPullback.fieldRange W.toAffine.FunctionField)
    (hψ_sep : Algebra.IsSeparable ψ.fieldPullback.fieldRange W.toAffine.FunctionField)
    (hker : geometricKer φ ≤ geometricKer ψ) :
    ∃! χ : Isogeny W₁.toAffine W₂.toAffine, χ.comp φ = ψ := by
  obtain ⟨C₁, hφ_norm⟩ := exists_variableChangeIsogeny_comp_isNormalized φ hφ_sep
  obtain ⟨C₂, hψ_norm⟩ := exists_variableChangeIsogeny_comp_isNormalized ψ hψ_sep
  let iφ : Isogeny W₁.toAffine (C₁ • W₁).toAffine := variableChangeIsogeny C₁ rfl
  let iψ : Isogeny W₂.toAffine (C₂ • W₂).toAffine := variableChangeIsogeny C₂ rfl
  have hC₂inv : C₂⁻¹ • (C₂ • W₂).toAffine = W₂.toAffine := by
    change C₂⁻¹ • (C₂ • W₂.toAffine) = W₂.toAffine
    rw [inv_smul_smul]
  let iψinv : Isogeny (C₂ • W₂).toAffine W₂.toAffine := variableChangeIsogeny C₂⁻¹ hC₂inv
  have hker₁ : geometricKer (iφ.comp φ) = geometricKer φ :=
    geometricKer_variableChangeIsogeny_comp C₁ rfl φ
  have hker₂ : geometricKer (iψ.comp ψ) = geometricKer ψ :=
    geometricKer_variableChangeIsogeny_comp C₂ rfl ψ
  obtain ⟨χ₀, ⟨hχ₀_comp, _⟩, _⟩ := existsUnique_comp_eq_of_isNormalized hφ_norm hψ_norm
    (by rwa [hker₁, hker₂])
  let χ : Isogeny W₁.toAffine W₂.toAffine := iψinv.comp (χ₀.comp iφ)
  have hcomp : χ.comp φ = ψ := by
    calc χ.comp φ
      _ = iψinv.comp (χ₀.comp (iφ.comp φ)) := by simp only [χ, Isogeny.comp_assoc]
      _ = iψinv.comp (iψ.comp ψ) := by rw [hχ₀_comp]
      _ = (iψinv.comp iψ).comp ψ := (Isogeny.comp_assoc _ _ _).symm
      _ = ψ := by rw [variableChangeIsogeny_inv_comp, Isogeny.id_comp]
  exact ⟨χ, hcomp, fun χ' hcomp' ↦ Isogeny.comp_right_inj.mp (hcomp'.trans hcomp.symm)⟩

end SeparableFactorization

section InseparableFactorization

variable {F : Type*} [Field F]

private lemma ringEquiv_pow_toRingHom_frobeniusEquiv (p : ℕ) [ExpChar F p] [PerfectField F]
    (r : ℕ) :
    (((frobeniusEquiv F p) ^ r : F ≃+* F) : F →+* F) = iterateFrobenius F p r := by
  induction r with
  | zero =>
    ext x
    simp [iterateFrobenius_zero]
  | succ n ih =>
    ext x
    rw [pow_succ']
    change (frobeniusEquiv F p) (((frobeniusEquiv F p) ^ n : F ≃+* F) x) =
      iterateFrobenius F p (n + 1) x
    rw [frobeniusEquiv_apply,
      show (((frobeniusEquiv F p) ^ n : F ≃+* F) x) = iterateFrobenius F p n x from
        RingHom.congr_fun ih x, iterateFrobenius_def, iterateFrobenius_def, frobenius_def,
      ← pow_mul, ← pow_succ]

private lemma map_variableChangeIsogeny_one {U V : WeierstrassCurve.Affine F}
    (h : (1 : VariableChange F) • U = V) (f : F →+* F) :
    (variableChangeIsogeny 1 h).map f =
      variableChangeIsogeny 1 (by rw [one_smul, show U = V by simpa using h]) := by
  have hUV : U = V := by simpa using h
  subst hUV
  rw [variableChangeIsogeny_one, Isogeny.id_map, variableChangeIsogeny_one]

private lemma variableChangeIsogeny_one_comp_map_comp_variableChangeIsogeny_one
    {U V : WeierstrassCurve.Affine F} {k : F →+* F} (hk : k = RingHom.id F)
    (α : Isogeny U V)
    (hU : (1 : VariableChange F) • U = U.map k)
    (hV : (1 : VariableChange F) • V.map k = V) :
    (variableChangeIsogeny 1 hV).comp ((α.map k).comp (variableChangeIsogeny 1 hU)) = α := by
  subst hk
  have hU1 : variableChangeIsogeny 1 hU = Isogeny.id U := variableChangeIsogeny_one hU
  have hV1 : variableChangeIsogeny 1 hV = Isogeny.id V := variableChangeIsogeny_one hV
  have hα : α.map (RingHom.id F) = α := Isogeny.map_id α
  calc (variableChangeIsogeny 1 hV).comp ((α.map (RingHom.id F)).comp (variableChangeIsogeny 1 hU))
    _ = (Isogeny.id V).comp (α.comp (Isogeny.id U)) :=
        congrArg₂ Isogeny.comp hV1 (congrArg₂ Isogeny.comp hα hU1)
    _ = α := by rw [Isogeny.id_comp, Isogeny.comp_id]

private lemma ker_iterateRelativeFrobeniusIsogeny_comp {K : Type*} [Field K] [DecidableEq K]
    (p : ℕ) [ExpChar K p] (r : ℕ)
    {U V : WeierstrassCurve.Affine K} [U.IsElliptic] (ψ : Isogeny U V) :
    ((iterateRelativeFrobeniusIsogeny p V r).comp ψ).ker = ψ.ker := by
  apply le_antisymm
  · intro P hP
    rw [Isogeny.mem_ker_iff] at hP ⊢
    rintro _ ⟨u, rfl⟩
    have hpow_mem : (ψ.fieldPullback u) ^ p ^ r ∈
        ((iterateRelativeFrobeniusIsogeny p V r).comp ψ).fieldPullback.fieldRange := by
      refine ⟨Affine.FunctionField.map V (iterateFrobenius K p r) u, ?_⟩
      simp only [Isogeny.comp_fieldPullback, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.comp_apply, fieldPullback_iterateRelativeFrobeniusIsogeny_map, map_pow]
    have hfix := hP _ hpow_mem
    rw [map_pow] at hfix
    have : ExpChar U.FunctionField p := expChar_of_injective_ringHom
      (algebraMap K U.FunctionField).injective p
    exact iterateFrobenius_inj U.FunctionField p r hfix
  · exact Isogeny.ker_le_ker_comp (iterateRelativeFrobeniusIsogeny p V r) ψ

private lemma ker_map_iterateRelativeFrobeniusIsogeny_comp {K : Type*} [Field K] [DecidableEq K]
    (p : ℕ) [ExpChar F p] (r : ℕ) (f : F →+* K)
    {U V : WeierstrassCurve.Affine F} [U.IsElliptic] (ψ : Isogeny U V) :
    (((iterateRelativeFrobeniusIsogeny p V r).comp ψ).map f).ker = (ψ.map f).ker := by
  let _ : ExpChar K p := expChar_of_injective_ringHom f.injective p
  have haux : ∀ (W' : WeierstrassCurve.Affine K) (e : (V.map (iterateFrobenius F p r)).map f = W')
      (α : Isogeny (V.map f) W'),
      (e ▸ (iterateRelativeFrobeniusIsogeny p V r).map f) = α →
      (((iterateRelativeFrobeniusIsogeny p V r).map f).comp (ψ.map f)).ker =
        (α.comp (ψ.map f)).ker := by
    rintro W' rfl α rfl
    rfl
  rw [Isogeny.comp_map,
    haux ((V.map f).map (iterateFrobenius K p r))
      (congrArg V.map (f.iterateFrobenius_comm p r))
      (iterateRelativeFrobeniusIsogeny p (V.map f) r) (iterateRelativeFrobeniusIsogeny_map p V r f)]
  exact ker_iterateRelativeFrobeniusIsogeny_comp p r (ψ.map f)

/-- **Remark on inseparable `ψ` over a perfect field** (`Dual_Iso.tex:84-86`): over a perfect
field of exponential characteristic `p`, every isogeny `ψ : W₁ → W₂` factors on the left through
an iterated relative Frobenius isogeny as `ψ = π^r ∘ ψ_sep` with `ψ_sep` separable and
`geometricKer ψ_sep = geometricKer ψ`. -/
theorem exists_iterateRelativeFrobeniusIsogeny_comp_isSeparable_eq
    (p : ℕ) [ExpChar F p] [PerfectField F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (ψ : Isogeny W₁.toAffine W₂.toAffine) :
    ∃ (r : ℕ) (W₂' : WeierstrassCurve F) (_ : W₂'.IsElliptic)
      (hW : W₂'.toAffine.map (iterateFrobenius F p r) = W₂.toAffine)
      (ψ_sep : Isogeny W₁.toAffine W₂'.toAffine),
      Algebra.IsSeparable ψ_sep.fieldPullback.fieldRange W₁.toAffine.FunctionField ∧
      (variableChangeIsogeny 1 (by simpa using hW)).comp
          ((iterateRelativeFrobeniusIsogeny p W₂'.toAffine r).comp ψ_sep) = ψ ∧
      geometricKer ψ_sep = geometricKer ψ := by
  obtain ⟨r, ψ_right, hsep_right, hcomp_right⟩ :=
    exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq p ψ
  let σ : F ≃+* F := (frobeniusEquiv F p) ^ r
  have hσ : (σ : F →+* F) = iterateFrobenius F p r :=
    ringEquiv_pow_toRingHom_frobeniusEquiv p r
  let σinv : F →+* F := (σ.symm : F →+* F)
  have hcomp_id₁ : σinv.comp (iterateFrobenius F p r) = RingHom.id F := by
    rw [← hσ]
    ext x
    exact σ.symm_apply_apply x
  have hcomp_id₂ : (iterateFrobenius F p r).comp σinv = RingHom.id F := by
    rw [← hσ]
    ext x
    exact σ.apply_symm_apply x
  let W₂' : WeierstrassCurve F := W₂.map σinv
  have hEll : W₂'.IsElliptic := inferInstance
  have hW₁ : (W₁.toAffine.map (iterateFrobenius F p r)).map σinv = W₁.toAffine := by
    change W₁.toAffine.map (σinv.comp (iterateFrobenius F p r)) = W₁.toAffine
    rw [hcomp_id₁]
    rfl
  have hW₂ : W₂'.toAffine.map (iterateFrobenius F p r) = W₂.toAffine := by
    change W₂.toAffine.map ((iterateFrobenius F p r).comp σinv) = W₂.toAffine
    rw [hcomp_id₂]
    rfl
  have : Algebra.IsSeparable (ψ_right.map σinv).fieldPullback.fieldRange
      ((W₁.toAffine.map (iterateFrobenius F p r)).map σinv).FunctionField :=
    Isogeny.isSeparable_map ψ_right σinv
  have h1₁ : (1 : VariableChange F) • W₁.toAffine =
      (W₁.toAffine.map (iterateFrobenius F p r)).map σinv := by rw [one_smul, hW₁]
  let ψ_sep : Isogeny W₁.toAffine W₂'.toAffine :=
    (ψ_right.map σinv).comp (variableChangeIsogeny 1 h1₁)
  have hsep : Algebra.IsSeparable ψ_sep.fieldPullback.fieldRange W₁.toAffine.FunctionField := by
    have haux : ∀ (U : WeierstrassCurve.Affine F) (h : (1 : VariableChange F) • W₁.toAffine = U)
        (α : Isogeny U W₂'.toAffine)
        [Algebra.IsSeparable α.fieldPullback.fieldRange U.FunctionField],
        Algebra.IsSeparable (α.comp (variableChangeIsogeny 1 h)).fieldPullback.fieldRange
          W₁.toAffine.FunctionField := by
      intro U h α hα
      have hU : W₁.toAffine = U := by simpa using h
      subst hU
      rw [variableChangeIsogeny_one, Isogeny.comp_id]
      exact hα
    exact haux _ h1₁ (ψ_right.map σinv)
  have hmap_ψ_sep :
      (variableChangeIsogeny 1 (by simpa using hW₂)).comp
        (ψ_sep.map (iterateFrobenius F p r)) = ψ_right := by
    rw [show ψ_sep = (ψ_right.map σinv).comp (variableChangeIsogeny 1 h1₁) from rfl,
      Isogeny.comp_map, Isogeny.map_map, map_variableChangeIsogeny_one]
    exact variableChangeIsogeny_one_comp_map_comp_variableChangeIsogeny_one hcomp_id₂ ψ_right _ _
  have hcomp : (variableChangeIsogeny 1 (by simpa using hW₂)).comp
      ((iterateRelativeFrobeniusIsogeny p W₂'.toAffine r).comp ψ_sep) = ψ := by
    rw [iterateRelativeFrobeniusIsogeny_comp p ψ_sep r, ← Isogeny.comp_assoc,
      hmap_ψ_sep, hcomp_right]
  have hker : geometricKer ψ_sep = geometricKer ψ := by
    classical
    let ι : F →+* SeparableClosure F := algebraMap F (SeparableClosure F)
    have hker1 : geometricKer ((variableChangeIsogeny 1 (by simpa using hW₂)).comp
        ((iterateRelativeFrobeniusIsogeny p W₂'.toAffine r).comp ψ_sep)) =
        geometricKer ((iterateRelativeFrobeniusIsogeny p W₂'.toAffine r).comp ψ_sep) :=
      geometricKer_variableChangeIsogeny_comp (W₁ := W₁)
        (W₂ := W₂'.map (iterateFrobenius F p r)) (W₃ := W₂) 1 (by simpa using hW₂) _
    rw [← hcomp, hker1]
    ext P
    rw [mem_geometricKer_iff, mem_geometricKer_iff]
    change P ∈ (ψ_sep.map ι).ker ↔
      P ∈ (((iterateRelativeFrobeniusIsogeny p W₂'.toAffine r).comp ψ_sep).map ι).ker
    rw [ker_map_iterateRelativeFrobeniusIsogeny_comp p r ι ψ_sep]
  exact ⟨r, W₂', hEll, hW₂, ψ_sep, hsep, hcomp, hker⟩

/-- **Full Proposition 1** (``, `Dual_Iso.tex:47-49, 84-87`) over an arbitrary perfect
field `F`: if `φ : W → W₁` is separable and `ψ : W → W₂` is any isogeny with
`geometricKer φ ≤ geometricKer ψ`, then there exists a unique isogeny `χ : W₁ → W₂` over `F`
such that `χ ∘ φ = ψ`. -/
theorem existsUnique_comp_eq [PerfectField F]
    {W W₁ W₂ : WeierstrassCurve F} [W.IsElliptic] [W₁.IsElliptic] [W₂.IsElliptic]
    {φ : Isogeny W.toAffine W₁.toAffine} {ψ : Isogeny W.toAffine W₂.toAffine}
    (hφ_sep : Algebra.IsSeparable φ.fieldPullback.fieldRange W.toAffine.FunctionField)
    (hker : geometricKer φ ≤ geometricKer ψ) :
    ∃! χ : Isogeny W₁.toAffine W₂.toAffine, χ.comp φ = ψ := by
  obtain ⟨p, hp⟩ := ExpChar.exists F
  obtain ⟨r, W₂', hEll', hW, ψ_sep, hψ_sep, hcomp_ψ, hker_ψ⟩ :=
    exists_iterateRelativeFrobeniusIsogeny_comp_isSeparable_eq p ψ
  have := hEll'
  obtain ⟨χ₀, hχ₀, _⟩ := existsUnique_comp_eq_of_isSeparable hφ_sep hψ_sep (hker_ψ.symm ▸ hker)
  let χ : Isogeny W₁.toAffine W₂.toAffine :=
    (variableChangeIsogeny 1 (by simpa using hW)).comp
      ((iterateRelativeFrobeniusIsogeny p W₂'.toAffine r).comp χ₀)
  have hcomp : χ.comp φ = ψ := by
    calc χ.comp φ
      _ = (variableChangeIsogeny 1 (by simpa using hW)).comp
            ((iterateRelativeFrobeniusIsogeny p W₂'.toAffine r).comp (χ₀.comp φ)) := by
          simp only [χ, Isogeny.comp_assoc]
      _ = ψ := by rw [hχ₀, hcomp_ψ]
  exact ⟨χ, hcomp, fun χ' hcomp' ↦ Isogeny.comp_right_inj.mp (hcomp'.trans hcomp.symm)⟩

/-- Corollary of Proposition 1 (``) over a separably closed perfect field in terms of
`F`-rational kernels `φ.ker ≤ ψ.ker`. -/
theorem existsUnique_comp_eq_of_isSepClosed [PerfectField F] [IsSepClosed F] [DecidableEq F]
    {W W₁ W₂ : WeierstrassCurve F} [W.IsElliptic] [W₁.IsElliptic] [W₂.IsElliptic]
    {φ : Isogeny W.toAffine W₁.toAffine} {ψ : Isogeny W.toAffine W₂.toAffine}
    (hφ_sep : Algebra.IsSeparable φ.fieldPullback.fieldRange W.toAffine.FunctionField)
    (hker : φ.ker ≤ ψ.ker) :
    ∃! χ : Isogeny W₁.toAffine W₂.toAffine, χ.comp φ = ψ := by
  obtain ⟨p, hp⟩ := ExpChar.exists F
  obtain ⟨r, W₂', hEll', hW, ψ_sep, hψ_sep, hcomp_ψ, _⟩ :=
    exists_iterateRelativeFrobeniusIsogeny_comp_isSeparable_eq p ψ
  have := hEll'
  have hker_ψ : ψ_sep.ker = ψ.ker := by
    rw [← hcomp_ψ, ker_variableChangeIsogeny_comp, ker_iterateRelativeFrobeniusIsogeny_comp]
  obtain ⟨C₁, hφ_norm⟩ := exists_variableChangeIsogeny_comp_isNormalized φ hφ_sep
  obtain ⟨C₂, hψ_norm⟩ := exists_variableChangeIsogeny_comp_isNormalized ψ_sep hψ_sep
  let iφ : Isogeny W₁.toAffine (C₁ • W₁).toAffine := variableChangeIsogeny C₁ rfl
  let iψ : Isogeny W₂'.toAffine (C₂ • W₂').toAffine := variableChangeIsogeny C₂ rfl
  have hC₂inv : C₂⁻¹ • (C₂ • W₂').toAffine = W₂'.toAffine := by
    change C₂⁻¹ • (C₂ • W₂'.toAffine) = W₂'.toAffine
    rw [inv_smul_smul]
  let iψinv : Isogeny (C₂ • W₂').toAffine W₂'.toAffine := variableChangeIsogeny C₂⁻¹ hC₂inv
  have hker' : (iφ.comp φ).ker ≤ (iψ.comp ψ_sep).ker := by
    rw [ker_variableChangeIsogeny_comp, ker_variableChangeIsogeny_comp, hker_ψ]
    exact hker
  obtain ⟨χ₀, ⟨hχ₀_comp, _⟩, _⟩ :=
    existsUnique_comp_eq_of_isNormalized_of_isSepClosed hφ_norm hψ_norm hker'
  let χ_sep : Isogeny W₁.toAffine W₂'.toAffine := iψinv.comp (χ₀.comp iφ)
  have hχ_sep : χ_sep.comp φ = ψ_sep := by
    calc χ_sep.comp φ
      _ = iψinv.comp (χ₀.comp (iφ.comp φ)) := by simp only [χ_sep, Isogeny.comp_assoc]
      _ = iψinv.comp (iψ.comp ψ_sep) := by rw [hχ₀_comp]
      _ = (iψinv.comp iψ).comp ψ_sep := (Isogeny.comp_assoc _ _ _).symm
      _ = ψ_sep := by rw [variableChangeIsogeny_inv_comp, Isogeny.id_comp]
  let χ : Isogeny W₁.toAffine W₂.toAffine :=
    (variableChangeIsogeny 1 (by simpa using hW)).comp
      ((iterateRelativeFrobeniusIsogeny p W₂'.toAffine r).comp χ_sep)
  have hcomp : χ.comp φ = ψ := by
    calc χ.comp φ
      _ = (variableChangeIsogeny 1 (by simpa using hW)).comp
            ((iterateRelativeFrobeniusIsogeny p W₂'.toAffine r).comp (χ_sep.comp φ)) := by
          simp only [χ, Isogeny.comp_assoc]
      _ = ψ := by rw [hχ_sep, hcomp_ψ]
  exact ⟨χ, hcomp, fun χ' hcomp' ↦ Isogeny.comp_right_inj.mp (hcomp'.trans hcomp.symm)⟩

end InseparableFactorization

end Papers.arxiv_2104_09213
