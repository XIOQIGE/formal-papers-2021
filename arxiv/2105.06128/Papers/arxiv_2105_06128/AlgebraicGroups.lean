module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Ardakov, Peter Schneider, "The
   Bernstein center in natural characteristic", arXiv:2105.06128,
   https://arxiv.org/abs/2105.06128. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Papers.arxiv_2105_06128.AlgebraicGroupCentralizers
public import Papers.arxiv_2105_06128.TwistedActions

import PaperLib.AlgebraicGeometry.GroupScheme.OpenSubgroupLattice
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.Group.Cartier
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.Topology.Algebra.PointTopology.Basic

/-!
# Bernstein Centers of Connected Smooth Algebraic Groups over Local Fields

This module completes the formalization of Section 6 of Ardakov and Schneider, *The Bernstein
center in natural characteristic* (`arXiv:2105.06128`), specializing the general theorem to
`G = G(F)` for connected smooth algebraic groups over a nonarchimedean local field `F`, semisimple
algebraic groups, and concrete `ℚ_[p]`-rational point witnesses (`SL₂` and `𝔾ₘ`) over `ZMod p`. All
results are proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.06128».locallyProP_points`: every smooth group scheme over `Spec F` has a
  locally pro-`p` group of `F`-points for `p = TauCeti.residueChar F`.
* `Papers.«arxiv-2105.06128».pointsCompletedCenterEquivBernsteinCenter`,
  `Papers.«arxiv-2105.06128».pointsCenterBernsteinEquivBernsteinCenter`,
  `Papers.«arxiv-2105.06128».openCentralizer_bernsteinCenter_points`:
  Theorem `thm:open-cent` (`HasNoProperOpenCentralizers G(F)`, `k̂[Z(G(F))] ≃ₐ[k] 𝔷(G(F))`,
  and `𝔷(Z(G(F))) ≃ₐ[k] 𝔷(G(F))`), plus the characteristic-zero Cartier affine specialization
  `openCentralizer_bernsteinCenter_points_of_charZero`.
* `Papers.«arxiv-2105.06128».semisimpleGroupAlgebraEquivBernsteinCenter`: Corollary
  `cor:semisimple` identifying `k[Z(G(F))] ≃ₐ[k] 𝔷(G(F))` for semisimple affine group schemes.
* `Papers.«arxiv-2105.06128».pointsContinuousMulEquivUnits`,
  `Papers.«arxiv-2105.06128».multiplicativeGroupScheme_bernsteinCenter_equiv`,
  `Papers.«arxiv-2105.06128».slTwo_padic_bernsteinCenter_witness`,
  `Papers.«arxiv-2105.06128».multiplicativeGroupScheme_padic_bernsteinCenter_witness`: concrete
  intended-domain witnesses on `SL₂(ℚ_[p])` and `𝔾ₘ(ℚ_[p])` over `ZMod p`.

## Source correspondence

* `main.tex`:
  * Section 6 (line 689): locally pro-`p` property (`locallyProP_points`) and Cartier's
    characteristic-zero smoothness theorem (`openCentralizer_bernsteinCenter_points_of_charZero`).
  * Section 6 (`thm:open-cent`): `hasNoProperOpenCentralizers_points`,
    `pointsCompletedCenterEquivBernsteinCenter`, `pointsCenterBernsteinEquivBernsteinCenter`,
    `openCentralizer_bernsteinCenter_points`.
  * Section 6 (`cor:semisimple`): `semisimpleGroupAlgebraEquivBernsteinCenter`,
    `semisimpleGroupAlgebraEquivBernsteinCenter_single_app_apply`.

-/

public section

open CategoryTheory AlgebraicGeometry Topology Limits ValuativeRel
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology CategoryTheory.MonObj

universe u v

namespace Papers.arxiv_2105_06128

/-! ### 1. Connected Smooth Algebraic Groups (`thm:open-cent`) -/

section ConnectedSmoothGroups

/-- For any smooth group scheme `G` over `Spec F` (for a nonarchimedean local field `F`), the
topological group `G(F)` admits a compact open pro-`p` subgroup for `p = TauCeti.residueChar F`. -/
theorem locallyProP_points {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : Grp (Over (Spec (.of F)))) [Smooth G.X.hom] :
    ∃ U : OpenSubgroup (TauCeti.SchemePointTopology.Points (R := F) G.X.hom),
      IsCompact (U : Set (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)) ∧
        TauCeti.IsProP (TauCeti.residueChar F) U :=
  exists_compact_open_isProP_subgroup G

/-- **Theorem `thm:open-cent` (part 1)**: for a connected smooth algebraic group `G` over a
nonarchimedean local field `F`, the group `G(F)` contains no proper open centralizers. -/
theorem hasNoProperOpenCentralizers_points {F : Type v} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (G : Grp (Over (Spec (.of F))))
    [ConnectedSpace G.X.left] [Smooth G.X.hom] :
    HasNoProperOpenCentralizers (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :=
  noProperOpenCentralizers_points G

/-- **Theorem `thm:open-cent` (part 2)**: for a connected smooth algebraic group `G` over `F` of
residue characteristic `p` and a commutative ring `k` of characteristic `p`, the natural map
`Φ : k̂[Z(G(F))] →ₐ[k] 𝔷(G(F))` is a `k`-algebra isomorphism. -/
noncomputable def pointsCompletedCenterEquivBernsteinCenter {k : Type u} {F : Type v}
    [CommRing k] [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharP k (TauCeti.residueChar F)] (G : Grp (Over (Spec (.of F))))
    [ConnectedSpace G.X.left] [Smooth G.X.hom] :
    completedAbelianGroupAlgebra k
        (Subgroup.center (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)) ≃ₐ[k]
      bernsteinCenter k (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :=
  have _ : LocallyCompactSpace (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :=
    locallyCompactSpace_points G.X.hom
  have _ : TotallyDisconnectedSpace (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :=
    totallyDisconnectedSpace_points_of_isSeparated G.X.hom
  have _ : Fact (TauCeti.residueChar F).Prime := TauCeti.fact_prime_residueChar F
  phiAlgEquiv k (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)
    (locallyProP_points G) (hasNoProperOpenCentralizers_points G)

@[simp] theorem pointsCompletedCenterEquivBernsteinCenter_of_app_apply
    {k : Type u} {F : Type v} [CommRing k] [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharP k (TauCeti.residueChar F)]
    (G : Grp (Over (Spec (.of F)))) [ConnectedSpace G.X.left] [Smooth G.X.hom]
    (z : Subgroup.center (TauCeti.SchemePointTopology.Points (R := F) G.X.hom))
    (V : ModG k (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)) (v : V.obj.V) :
    ((pointsCompletedCenterEquivBernsteinCenter G
        (completedAbelianGroupAlgebra.of z)).app V).hom.hom v =
      V.obj.ρ (z : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) v := by
  have _ : LocallyCompactSpace (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :=
    locallyCompactSpace_points G.X.hom
  have _ : TotallyDisconnectedSpace (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :=
    totallyDisconnectedSpace_points_of_isSeparated G.X.hom
  unfold pointsCompletedCenterEquivBernsteinCenter
  rw [phiAlgEquiv_apply, phiAlgHom_app, phiObj_of_apply]

/-- **Theorem `thm:open-cent` (part 3)**: under the same hypotheses, the canonical map
`𝔷(Z(G(F))) →ₐ[k] 𝔷(G(F))` is a `k`-algebra isomorphism. -/
noncomputable def pointsCenterBernsteinEquivBernsteinCenter {k : Type u} {F : Type v}
    [CommRing k] [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharP k (TauCeti.residueChar F)] (G : Grp (Over (Spec (.of F))))
    [ConnectedSpace G.X.left] [Smooth G.X.hom] :
    bernsteinCenter k
        (Subgroup.center (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)) ≃ₐ[k]
      bernsteinCenter k (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :=
  have _ : LocallyCompactSpace (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :=
    locallyCompactSpace_points G.X.hom
  have _ : TotallyDisconnectedSpace (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :=
    totallyDisconnectedSpace_points_of_isSeparated G.X.hom
  have _ : Fact (TauCeti.residueChar F).Prime := TauCeti.fact_prime_residueChar F
  centerToBernsteinCenterAlgEquiv k (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)
    (locallyProP_points G) (hasNoProperOpenCentralizers_points G)

/-- **Theorem `thm:open-cent`**: for a connected smooth algebraic group `G` over a nonarchimedean
local field `F` of residue characteristic `p` and a commutative ring `k` of characteristic `p`,
`G(F)` has no proper open centralizers and `k̂[Z(G(F))] ≃ₐ[k] 𝔷(Z(G(F))) ≃ₐ[k] 𝔷(G(F))`. -/
theorem openCentralizer_bernsteinCenter_points {k : Type u} {F : Type v}
    [CommRing k] [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharP k (TauCeti.residueChar F)] (G : Grp (Over (Spec (.of F))))
    [ConnectedSpace G.X.left] [Smooth G.X.hom] :
    HasNoProperOpenCentralizers (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) ∧
      Nonempty (completedAbelianGroupAlgebra k
        (Subgroup.center (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)) ≃ₐ[k]
        bernsteinCenter k (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)) ∧
      Nonempty (bernsteinCenter k
        (Subgroup.center (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)) ≃ₐ[k]
        bernsteinCenter k (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)) :=
  ⟨hasNoProperOpenCentralizers_points G,
    ⟨pointsCompletedCenterEquivBernsteinCenter G⟩,
    ⟨pointsCenterBernsteinEquivBernsteinCenter G⟩⟩

/-- Cartier's characteristic-zero specialization of `thm:open-cent`: when `CharZero F`, smoothness
of an affine group scheme `G` locally of finite type over `Spec F` holds automatically by
`TauCeti.AlgebraicGeometry.smooth_of_grpObj_of_charZero`. -/
theorem openCentralizer_bernsteinCenter_points_of_charZero {k : Type u} {F : Type v}
    [CommRing k] [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharP k (TauCeti.residueChar F)]
    (G : Grp (Over (Spec (.of F)))) [IsAffine G.X.left] [ConnectedSpace G.X.left]
    [LocallyOfFiniteType G.X.hom] :
    HasNoProperOpenCentralizers (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) ∧
      Nonempty (completedAbelianGroupAlgebra k
        (Subgroup.center (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)) ≃ₐ[k]
        bernsteinCenter k (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)) ∧
      Nonempty (bernsteinCenter k
        (Subgroup.center (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)) ≃ₐ[k]
        bernsteinCenter k (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)) :=
  have _ : Smooth G.X.hom := TauCeti.AlgebraicGeometry.smooth_of_grpObj_of_charZero G.X
  openCentralizer_bernsteinCenter_points G

end ConnectedSmoothGroups

/-! ### 2. Semisimple Algebraic Groups (`cor:semisimple`) -/

section SemisimpleGroups

/-- **Corollary `cor:semisimple`**: if `G` is a semisimple affine group scheme over a
nonarchimedean local field `F` of residue characteristic `p` and `k` has characteristic `p`, then
the Bernstein center of `Mod(G(F))` is isomorphic as a `k`-algebra to the ordinary group algebra
`k[Z(G(F))]`. -/
noncomputable def semisimpleGroupAlgebraEquivBernsteinCenter {k : Type u} {F : Type v}
    [CommRing k] [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharP k (TauCeti.residueChar F)] (G : TauCeti.SemisimpleAffineGroupSchemeCat F) :
    MonoidAlgebra k (Subgroup.center
        (TauCeti.SchemePointTopology.Points (R := F) G.obj.obj.obj.X.hom)) ≃ₐ[k]
      bernsteinCenter k (TauCeti.SchemePointTopology.Points (R := F) G.obj.obj.obj.X.hom) :=
  have _ : ConnectedSpace G.obj.obj.obj.X.left := connectedSpace_semisimpleAffineGroupScheme G
  have _ : Finite (Subgroup.center
      (TauCeti.SchemePointTopology.Points (R := F) G.obj.obj.obj.X.hom)) :=
    finite_center_points_semisimple G
  have _ : T2Space (Subgroup.center
      (TauCeti.SchemePointTopology.Points (R := F) G.obj.obj.obj.X.hom)) :=
    have _ : T2Space (TauCeti.SchemePointTopology.Points (R := F) G.obj.obj.obj.X.hom) :=
      t2Space_points_of_isSeparated _
    inferInstance
  (completedAbelianGroupAlgebraEquivOfFinite k _).trans
    (pointsCompletedCenterEquivBernsteinCenter G.obj.obj.obj)

@[simp] theorem semisimpleGroupAlgebraEquivBernsteinCenter_single_app_apply
    {k : Type u} {F : Type v} [CommRing k] [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharP k (TauCeti.residueChar F)]
    (G : TauCeti.SemisimpleAffineGroupSchemeCat F)
    (V : ModG k (TauCeti.SchemePointTopology.Points (R := F) G.obj.obj.obj.X.hom))
    (z : Subgroup.center (TauCeti.SchemePointTopology.Points (R := F) G.obj.obj.obj.X.hom))
    (c : k) (v : V.obj.V) :
    ((semisimpleGroupAlgebraEquivBernsteinCenter G (MonoidAlgebra.single z c)).app V).hom.hom v =
      c • V.obj.ρ (z : TauCeti.SchemePointTopology.Points (R := F) G.obj.obj.obj.X.hom) v := by
  have _ : ConnectedSpace G.obj.obj.obj.X.left := connectedSpace_semisimpleAffineGroupScheme G
  have _ : Finite (Subgroup.center
      (TauCeti.SchemePointTopology.Points (R := F) G.obj.obj.obj.X.hom)) :=
    finite_center_points_semisimple G
  have _ : T2Space (Subgroup.center
      (TauCeti.SchemePointTopology.Points (R := F) G.obj.obj.obj.X.hom)) :=
    have _ : T2Space (TauCeti.SchemePointTopology.Points (R := F) G.obj.obj.obj.X.hom) :=
      t2Space_points_of_isSeparated _
    inferInstance
  dsimp only [semisimpleGroupAlgebraEquivBernsteinCenter, AlgEquiv.trans_apply]
  rw [completedAbelianGroupAlgebraEquivOfFinite_apply,
    completedAbelianGroupAlgebra.ofGroupAlgebra_single, map_smul]
  change ((c • (pointsCompletedCenterEquivBernsteinCenter G.obj.obj.obj
      (completedAbelianGroupAlgebra.of z))).app V).hom.hom v = _
  have hsmul : (c • (pointsCompletedCenterEquivBernsteinCenter G.obj.obj.obj
      (completedAbelianGroupAlgebra.of z))).app V =
      c • ((pointsCompletedCenterEquivBernsteinCenter G.obj.obj.obj
        (completedAbelianGroupAlgebra.of z)).app V) := by
    rw [Algebra.smul_def, CatCenter.mul_app]
    change (c • 𝟙 V) ≫ _ = _
    rw [Linear.smul_comp, Category.id_comp]
  rw [hsmul]
  change c • ((pointsCompletedCenterEquivBernsteinCenter G.obj.obj.obj
      (completedAbelianGroupAlgebra.of z)).app V).hom.hom v = _
  rw [pointsCompletedCenterEquivBernsteinCenter_of_app_apply]

end SemisimpleGroups

/-! ### 3. Topological Identification of `𝔾ₘ(F) ≃ₜ* Fˣ` and Concrete `ℚ_[p]` Witnesses -/

section ConcreteWitnesses

private lemma multiplicativeGroupScheme_X_hom (F : Type v) [Field F] :
    (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom =
      eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left F
        TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup) ≫
        Spec.algebraMap F (MonoidAlgebra F
          TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup) := by
  let H := TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup
  let hdef := TauCeti.DiagonalizableGroup.groupScheme_def F H
  let f : TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F ⟶
      (AlgebraicGeometry.hopfSpec (CommRingCat.of F)).obj
        (Opposite.op (TauCeti.DiagonalizableGroup.coordinateRing F H).obj) :=
    eqToHom hdef
  have hw := f.hom.hom.w
  have hleft : f.hom.hom.left =
      eqToHom (congrArg (fun K : Grp (Over (Spec (.of F))) ↦ K.X.left) hdef) :=
    TauCeti.DiagonalizableGroup.eqToHom_hom_hom_left hdef
  rw [← hw, hleft, TauCeti.hopfSpec_obj_X_hom F _, ← Category.assoc, eqToHom_trans]

private lemma multiplicativeGroupScheme_hi (F : Type v) [Field F] :
    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left F
        TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup).symm ≫
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom =
    Spec.algebraMap F (CommAlgCat.of F (MonoidAlgebra F
      TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup)) := by
  rw [multiplicativeGroupScheme_X_hom, ← Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp]

private lemma multiplicativeGroupSchemeChart_surjective (F : Type v) [Field F] :
    Function.Surjective (TauCeti.SchemePointTopology.chartPoint (R := F)
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom
      (CommAlgCat.of F (MonoidAlgebra F
        TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup))
      (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left F
        TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup).symm)
      (multiplicativeGroupScheme_hi F)) := fun x ↦ by
  let G := TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F
  let H := TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup
  let p := pointsMulEquivAsOver G x
  let f := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := F) (A := F) H p
  refine ⟨f.ofConv, Subtype.ext ?_⟩
  rw [TauCeti.SchemePointTopology.chartPoint_val]
  have hp_left : p.left = x.val := pointsMulEquivAsOver_apply_left G x
  have hcomp :=
    TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp (R := F) (A := F) H p
  rw [TauCeti.CommHopfAlgCat.mapMulEquiv_left] at hcomp
  have hcomp' : x.val ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left F H) =
      Spec.map (CommRingCat.ofHom f.ofConv.toRingHom) :=
    (congrArg (fun (k : Spec (.of F) ⟶ G.X.left) ↦
      k ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left F H)) hp_left.symm).trans
      hcomp
  change Spec.map (CommRingCat.ofHom f.ofConv.toRingHom) ≫
      eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left F H).symm = x.val
  rw [← hcomp', Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private noncomputable def multiplicativeGroupSchemeChartHomeomorph (F : Type v) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    (MonoidAlgebra F TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup →ₐ[F] F) ≃ₜ
      TauCeti.SchemePointTopology.Points (R := F)
        (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom :=
  (TauCeti.SchemePointTopology.isOpenEmbedding_chartPoint (R := F)
    (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom
    (CommAlgCat.of F (MonoidAlgebra F
      TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup))
    (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left F
      TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup).symm)
    (multiplicativeGroupScheme_hi F)).toIsEmbedding.toHomeomorphOfSurjective
    (multiplicativeGroupSchemeChart_surjective F)

private lemma multiplicativeGroupSchemeChartHomeomorph_val (F : Type v) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (φ : MonoidAlgebra F TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup →ₐ[F] F) :
    (multiplicativeGroupSchemeChartHomeomorph F φ).val =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left F
          TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup).symm := by
  unfold multiplicativeGroupSchemeChartHomeomorph
  change (TauCeti.SchemePointTopology.chartPoint (R := F) _
    (CommAlgCat.of F (MonoidAlgebra F
      TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup))
    _ (multiplicativeGroupScheme_hi F) φ).val = _
  exact TauCeti.SchemePointTopology.chartPoint_val _
    (CommAlgCat.of F (MonoidAlgebra F
      TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup))
    _ (multiplicativeGroupScheme_hi F) φ

/-- Topological group isomorphism identifying `𝔾ₘ(F)` (in the scheme-point topology) with `Fˣ`
for any nonarchimedean local field `F`. -/
noncomputable def pointsContinuousMulEquivUnits (F : Type v) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    TauCeti.SchemePointTopology.Points (R := F)
        (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom ≃ₜ* Fˣ := by
  let G := TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F
  let H := TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup
  let hChart := multiplicativeGroupSchemeChartHomeomorph F
  let gen : MonoidAlgebra F H :=
    MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd (1 : ℤ))) 1
  have hchart_eval : ∀ φ : MonoidAlgebra F H →ₐ[F] F,
      ((pointsMulEquivUnits F (hChart φ) : Fˣ) : F) = φ gen := fun φ ↦ by
    let p := pointsMulEquivAsOver G (hChart φ)
    have hp_eq : p = (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := F) (A := F)
        H).symm (WithConv.toConv φ) := by
      apply Over.OverMorphism.ext
      rw [TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_symm_apply_left,
        pointsMulEquivAsOver_apply_left]
      exact multiplicativeGroupSchemeChartHomeomorph_val F φ
    have hmul := TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv_apply
      (R := F) (A := F) p
    have hcoe := congrArg Units.val hmul
    rw [pointsMulEquivUnits_apply]
    conv_rhs at hcoe =>
      rw [TauCeti.DiagonalizableGroup.schemePointsMulEquiv_apply_coe, hp_eq,
        MulEquiv.apply_symm_apply]
    exact hcoe
  have hcont_val : Continuous (fun x : TauCeti.SchemePointTopology.Points (R := F) G.X.hom ↦
      ((pointsMulEquivUnits F x : Fˣ) : F)) := by
    rw [← hChart.comp_continuous_iff']
    refine (TauCeti.PointTopology.continuous_eval gen).congr fun φ ↦ (hchart_eval φ).symm
  have hcont_inv_val : Continuous (fun x : TauCeti.SchemePointTopology.Points (R := F) G.X.hom ↦
      (((pointsMulEquivUnits F x)⁻¹ : Fˣ) : F)) := by
    have heq : (fun x : TauCeti.SchemePointTopology.Points (R := F) G.X.hom ↦
        (((pointsMulEquivUnits F x)⁻¹ : Fˣ) : F)) =
        (fun x ↦ ((pointsMulEquivUnits F x : Fˣ) : F)) ∘ (·⁻¹) := by
      ext x
      simp only [Function.comp_apply, map_inv]
    rw [heq]
    exact hcont_val.comp continuous_inv
  have hcont_to : Continuous (pointsMulEquivUnits F) :=
    Units.continuous_iff.mpr ⟨hcont_val, hcont_inv_val⟩
  have hcont_symm : Continuous (pointsMulEquivUnits F).symm := by
    rw [← hChart.symm.comp_continuous_iff]
    rw [TauCeti.PointTopology.continuous_iff]
    intro a
    dsimp only [Function.comp_apply]
    have hsingle (g : H) : Continuous (fun u : Fˣ ↦
        hChart.symm ((pointsMulEquivUnits F).symm u) (MonoidAlgebra.single g 1)) := by
      have heq : (fun u : Fˣ ↦
          hChart.symm ((pointsMulEquivUnits F).symm u) (MonoidAlgebra.single g 1)) =
          fun u : Fˣ ↦ ((u ^ g.down.toAdd : Fˣ) : F) := by
        ext u
        let x := (pointsMulEquivUnits F).symm u
        let φ := hChart.symm x
        let p := pointsMulEquivAsOver G x
        have hφ : hChart φ = x := hChart.apply_symm_apply x
        have hx_unit : TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
            (R := F) (A := F) p = u := by
          rw [← pointsMulEquivUnits_apply x]
          exact (pointsMulEquivUnits F).apply_symm_apply u
        have hp_eq : p = (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := F) (A := F)
            H).symm (WithConv.toConv φ) := by
          apply Over.OverMorphism.ext
          rw [TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_symm_apply_left,
            pointsMulEquivAsOver_apply_left, ← hφ]
          exact multiplicativeGroupSchemeChartHomeomorph_val F φ
        have h1 := TauCeti.DiagonalizableGroup.schemePointsMulEquiv_apply_coe
          (R := F) (A := F) H p g
        have h2 := congrArg Units.val
          (TauCeti.DiagonalizableGroup.schemePointsMulEquiv_multiplicativeCharacterGroup_apply
            (R := F) (A := F) p g.down)
        have hgd : ULift.up g.down = g := by cases g; rfl
        rw [hgd, hx_unit, h1, hp_eq, MulEquiv.apply_symm_apply] at h2
        exact h2
      rw [heq]
      have _ : ContinuousMul F := inferInstance
      exact Units.continuous_val.comp (continuous_zpow g.down.toAdd)
    induction a using MonoidAlgebra.induction_linear with
    | zero => simpa only [map_zero] using continuous_const
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [map_add]
      exact ha₁.add ha₂
    | single g c =>
      have hsm : (fun u : Fˣ ↦ hChart.symm ((pointsMulEquivUnits F).symm u)
          (MonoidAlgebra.single g c)) =
          fun u : Fˣ ↦ c * hChart.symm ((pointsMulEquivUnits F).symm u)
            (MonoidAlgebra.single g 1) := by
        ext u
        have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : F) := by
          simp [MonoidAlgebra.smul_single]
        rw [hsc, AlgHom.map_smul_of_tower, smul_eq_mul]
      rw [hsm]
      exact continuous_const.mul (hsingle g)
  exact
    { toMulEquiv := pointsMulEquivUnits F
      continuous_toFun := hcont_to
      continuous_invFun := hcont_symm }

private noncomputable def centerPointsContinuousMulEquivUnits (F : Type v) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    Subgroup.center (TauCeti.SchemePointTopology.Points (R := F)
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom) ≃ₜ* Fˣ :=
  let e := pointsContinuousMulEquivUnits F
  have hcomm : ∀ x y : TauCeti.SchemePointTopology.Points (R := F)
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom, x * y = y * x :=
    fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm])
  { toFun := fun z ↦ e z.1
    invFun := fun u ↦ ⟨e.symm u, Subgroup.mem_center_iff.mpr fun x ↦ hcomm x (e.symm u)⟩
    left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.1)
    right_inv := fun u ↦ e.apply_symm_apply u
    map_mul' := fun z₁ z₂ ↦ e.map_mul z₁.1 z₂.1
    continuous_toFun := e.continuous_toFun.comp continuous_subtype_val
    continuous_invFun := e.continuous_invFun.subtype_mk _ }

/-- Explicit Bernstein center isomorphism `𝔷(𝔾ₘ(F)) ≃ₐ[k] k[T, T⁻¹][[𝒪[F]ˣ]]` combining
`thm:open-cent` with the local-field unit decomposition from Section 3. -/
noncomputable def multiplicativeGroupScheme_bernsteinCenter_equiv {k : Type u} {F : Type v}
    [CommRing k] [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharP k (TauCeti.residueChar F)] {π : 𝒪[F]} (hπ : Irreducible π) :
    bernsteinCenter k (TauCeti.SchemePointTopology.Points (R := F)
        (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom) ≃ₐ[k]
      TauCeti.completedGroupAlgebra (LaurentPolynomial k) 𝒪[F]ˣ :=
  have _ : ConnectedSpace (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.left :=
    connectedSpace_multiplicativeGroupScheme F
  have _ : Smooth (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom :=
    smooth_multiplicativeGroupScheme F
  let e1 := (pointsCompletedCenterEquivBernsteinCenter (k := k)
    (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F)).symm
  let e2 := completedAbelianGroupAlgebra.domCongr k (centerPointsContinuousMulEquivUnits F)
  let e3 := completedAbelianGroupAlgebraLocalFieldUnitsEquiv (F := F) k hπ
  (e1.trans e2).trans e3

/-- Explicit `ZMod p`-algebra isomorphism `ZMod p [Z(SL₂(ℚ_[p]))] ≃ₐ[ZMod p] 𝔷(SL₂(ℚ_[p]))`. -/
noncomputable def slTwo_padic_bernsteinCenter_equiv (p : ℕ) [Fact p.Prime] :
    MonoidAlgebra (ZMod p) (Subgroup.center (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
        (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom)) ≃ₐ[ZMod p]
      bernsteinCenter (ZMod p) (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
        (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom) :=
  have hp : TauCeti.residueChar ℚ_[p] = p := (TauCeti.mixed_char_realization_padic p).2.2.1
  have _ : CharP (ZMod p) (TauCeti.residueChar ℚ_[p]) := by rw [hp]; infer_instance
  semisimpleGroupAlgebraEquivBernsteinCenter (k := ZMod p) (TauCeti.slSemisimpleObj ℚ_[p] 2)

/-- Concrete non-commutative semisimple witness on `SL₂(ℚ_[p])` over `ZMod p`: `SL₂(ℚ_[p])` is
non-commutative, has no proper open centralizers, has center of cardinality `2` (generated by `-1`),
and satisfies `ZMod p [Z(SL₂(ℚ_[p]))] ≃ₐ[ZMod p] 𝔷(SL₂(ℚ_[p]))` with the explicit evaluation rule on
smooth representations. -/
theorem slTwo_padic_bernsteinCenter_witness (p : ℕ) [Fact p.Prime] :
    HasNoProperOpenCentralizers (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
        (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom) ∧
      (∃ x y : TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom, x * y ≠ y * x) ∧
      Nat.card (Subgroup.center (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom)) = 2 ∧
      (∃ z : Subgroup.center (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom), z ≠ 1 ∧
        ∀ (V : ModG (ZMod p) (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
            (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom)) (v : V.obj.V),
          ((slTwo_padic_bernsteinCenter_equiv p (MonoidAlgebra.single z 1)).app V).hom.hom v =
            V.obj.ρ (z : TauCeti.SchemePointTopology.Points (R := ℚ_[p])
              (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom) v) ∧
      Nonempty (MonoidAlgebra (ZMod p) (Subgroup.center
          (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
            (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom)) ≃ₐ[ZMod p]
        bernsteinCenter (ZMod p) (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom)) := by
  have hp : TauCeti.residueChar ℚ_[p] = p := (TauCeti.mixed_char_realization_padic p).2.2.1
  have _ : CharP (ZMod p) (TauCeti.residueChar ℚ_[p]) := by rw [hp]; infer_instance
  have hcw := slTwo_padic_centralizer_witness p
  let SL₂Pts := TauCeti.SchemePointTopology.Points (R := ℚ_[p])
    (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom
  let e : SL₂Pts ≃* Matrix.SpecialLinearGroup (Fin 2) ℚ_[p] := pointsMulEquivSpecialLinear ℚ_[p] 2
  let eZ : Subgroup.center SL₂Pts ≃*
      Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℚ_[p]) :=
    { toFun := fun z ↦ ⟨e z.1, Subgroup.mem_center_iff.mpr fun M ↦ by
        have hz := Subgroup.mem_center_iff.mp z.2 (e.symm M)
        simpa [map_mul] using congrArg e hz⟩
      invFun := fun M ↦ ⟨e.symm M.1, Subgroup.mem_center_iff.mpr fun x ↦ by
        have hM := Subgroup.mem_center_iff.mp M.2 (e x)
        simpa [map_mul] using congrArg e.symm hM⟩
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun M ↦ Subtype.ext (e.apply_symm_apply M.1)
      map_mul' := fun z₁ z₂ ↦ Subtype.ext (e.map_mul z₁.1 z₂.1) }
  have hneg_ne_one : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℚ_[p]) ≠ 1 := by
    intro h
    have h00 := congrArg
      (fun M : Matrix.SpecialLinearGroup (Fin 2) ℚ_[p] ↦ (M : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0)
      h
    have h00' : (-1 : ℚ_[p]) = 1 := by simpa using h00
    exact absurd (neg_eq_iff_add_eq_zero.mp h00') (by norm_num)
  have hcard : Nat.card (Subgroup.center SL₂Pts) = 2 := by
    rw [Nat.card_congr eZ.toEquiv]
    exact Matrix.SpecialLinearGroup.card_center_eq_two hneg_ne_one
  let zNeg : Subgroup.center SL₂Pts := eZ.symm
    ⟨-1, (Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one (R := ℚ_[p])).mpr
      (Or.inr rfl)⟩
  have hzNeg_ne : zNeg ≠ 1 := fun h ↦ hneg_ne_one <| by
    have h1 := congrArg (fun z : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℚ_[p]) ↦ z.1)
      (eZ.symm_apply_eq.mp h)
    simpa [map_one] using h1
  refine ⟨hcw.2.2.2.2.1, hcw.2.2.2.2.2.2, hcard, ⟨zNeg, hzNeg_ne, fun V v ↦ ?_⟩,
    ⟨slTwo_padic_bernsteinCenter_equiv p⟩⟩
  dsimp only [slTwo_padic_bernsteinCenter_equiv]
  rw [semisimpleGroupAlgebraEquivBernsteinCenter_single_app_apply, one_smul]

/-- Concrete infinite-center witness on `𝔾ₘ(ℚ_[p])` over `ZMod p`: `𝔾ₘ(ℚ_[p])` has no proper
open centralizers, infinite center, and `𝔷(𝔾ₘ(ℚ_[p])) ≃ₐ[ZMod p] ZMod p [T, T⁻¹][[𝒪[ℚ_[p]]ˣ]]`. -/
theorem multiplicativeGroupScheme_padic_bernsteinCenter_witness (p : ℕ) [Fact p.Prime] :
    HasNoProperOpenCentralizers (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
        (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ_[p]).X.hom) ∧
      Infinite (Subgroup.center (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
        (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ_[p]).X.hom)) ∧
      Nonempty (bernsteinCenter (ZMod p) (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ_[p]).X.hom) ≃ₐ[ZMod p]
        TauCeti.completedGroupAlgebra (LaurentPolynomial (ZMod p)) 𝒪[ℚ_[p]]ˣ) := by
  have hp : TauCeti.residueChar ℚ_[p] = p := (TauCeti.mixed_char_realization_padic p).2.2.1
  have _ : CharP (ZMod p) (TauCeti.residueChar ℚ_[p]) := by rw [hp]; infer_instance
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := ℚ_[p])
  obtain ⟨π, hπ, _⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := ℚ_[p]) ϖ).mp hϖ
  have hmw := multiplicativeGroupScheme_padic_sharpness_witness p
  exact ⟨hmw.2.2.2.2.1, hmw.2.2.2.2.2,
    ⟨multiplicativeGroupScheme_bernsteinCenter_equiv (k := ZMod p) hπ⟩⟩

end ConcreteWitnesses

end Papers.arxiv_2105_06128
