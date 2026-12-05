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

public import PaperLib.AlgebraicGeometry.AffineGroupScheme.ReductiveTaxonomy
public import PaperLib.NumberTheory.LocalField.Classification
public import Papers.arxiv_2105_06128.GroupSchemePoints

import PaperLib.AlgebraicGeometry.GroupScheme.IdentityComponent.Construction
import PaperLib.AlgebraicGeometry.GroupScheme.OpenSubgroupLattice
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Algebra.AlgebraicGroup.Center.Basic
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.Finite
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# Centralizers and Centers of Connected Smooth Algebraic Groups over Local Fields

This module formalizes the geometric centralizer and semisimple-center results of Ardakov and
Schneider for connected smooth algebraic groups over a nonarchimedean local field `F`, together
with concrete `ℚ_[p]`-rational point witnesses on `SL₂` and `𝔾ₘ`, proved in Lean with standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.06128».irreducibleSpace_of_smooth_of_connectedSpace`,
  `Papers.«arxiv-2105.06128».isReduced_of_smooth_of_connectedSpace`: connected smooth schemes
  over `Spec F` are irreducible and reduced.
* `Papers.«arxiv-2105.06128».mulLeftOver`, `Papers.«arxiv-2105.06128».mulRightOver`: scheme-level
  left and right translations on `G.X` by an `F`-rational point.
* `Papers.«arxiv-2105.06128».noProperOpenCentralizers_points`: for any connected smooth group
  scheme `G` over `Spec F`, the topological group `G(F)` has no proper open centralizers.
* `Papers.«arxiv-2105.06128».mulLeftOver_eq_mulRightOver_of_mem_center_points`: every element of
  the abstract center of `G(F)` induces equal left and right translation morphisms on `G.X`.
* `Papers.«arxiv-2105.06128».finite_center_points_semisimple`: for any semisimple affine group
  scheme `G` over `F`, the center `Z(G(F))` is finite.
* `Papers.«arxiv-2105.06128».slTwo_padic_centralizer_witness` and
  `Papers.«arxiv-2105.06128».multiplicativeGroupScheme_padic_sharpness_witness`: concrete
  intended-domain witnesses on `SL₂(ℚ_[p])` (non-commutative with finite center) and `𝔾ₘ(ℚ_[p])`
  (connected, smooth, no proper open centralizers, yet infinite center).

## Source correspondence

* `main.tex`:
  * Section 6, `thm:open-cent` first assertion (`noProperOpenCentralizers_points`,
    `centralizer_eq_top_of_isOpen_points`).
  * Section 6, `cor:semisimple` finiteness engine (`finite_algHom_self_of_moduleFinite`,
    `mulLeftOver_eq_mulRightOver_of_mem_center_points`, `finite_center_points_semisimple`).

-/

public section

open CategoryTheory AlgebraicGeometry Topology Limits MonoidalCategory Opposite
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology CategoryTheory.MonObj
  TensorProduct

universe u

namespace Papers.arxiv_2105_06128

/-! ### 1. Irreducibility and reducedness of connected smooth schemes over a field -/

section ConnectedSmoothScheme

/-- Every connected scheme `X` smooth over `Spec F` for a field `F` is an integral scheme. -/
theorem isIntegral_of_smooth_of_connectedSpace {F : Type u} [Field F] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of F)) [Smooth f] [ConnectedSpace X] :
    IsIntegral X := by
  have _ : TauCeti.AlgebraicGeometry.IsRegular X :=
    TauCeti.AlgebraicGeometry.IsRegular.of_smooth f
  exact TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk X

/-- Every connected scheme `X` smooth over `Spec F` for a field `F` is irreducible. -/
theorem irreducibleSpace_of_smooth_of_connectedSpace {F : Type u} [Field F] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of F)) [Smooth f] [ConnectedSpace X] :
    IrreducibleSpace X := by
  have _ : IsIntegral X := isIntegral_of_smooth_of_connectedSpace f
  infer_instance

/-- Every connected scheme `X` smooth over `Spec F` for a field `F` is reduced. -/
theorem isReduced_of_smooth_of_connectedSpace {F : Type u} [Field F] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of F)) [Smooth f] [ConnectedSpace X] :
    IsReduced X := by
  have _ : IsIntegral X := isIntegral_of_smooth_of_connectedSpace f
  infer_instance

end ConnectedSmoothScheme

/-! ### 2. Left and right translations and absence of proper open centralizers -/

section OpenCentralizers

/-- Left translation `x ↦ y * x` on the underlying `Spec F`-scheme `G.X` by an `F`-rational point
`y` of `G`. -/
noncomputable def mulLeftOver {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F))))
    (y : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :
    G.X ⟶ G.X :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.toUnit G.X ≫ pointsEquivOverHom G y) (𝟙 G.X) ≫ μ[G.X]

/-- Explicit definition of `mulLeftOver`. -/
theorem mulLeftOver_def {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F))))
    (y : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :
    mulLeftOver G y =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.toUnit G.X ≫ pointsEquivOverHom G y) (𝟙 G.X) ≫ μ[G.X] := by
  rfl

/-- Right translation `x ↦ x * y` on the underlying `Spec F`-scheme `G.X` by an `F`-rational point
`y` of `G`. -/
noncomputable def mulRightOver {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F))))
    (y : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :
    G.X ⟶ G.X :=
  CartesianMonoidalCategory.lift
    (𝟙 G.X) (CartesianMonoidalCategory.toUnit G.X ≫ pointsEquivOverHom G y) ≫ μ[G.X]

/-- Explicit definition of `mulRightOver`. -/
theorem mulRightOver_def {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F))))
    (y : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :
    mulRightOver G y =
      CartesianMonoidalCategory.lift
        (𝟙 G.X) (CartesianMonoidalCategory.toUnit G.X ≫ pointsEquivOverHom G y) ≫ μ[G.X] := by
  rfl

/-- Precomposing a `Z`-valued point `f : Z ⟶ G.X` with `mulLeftOver G y` multiplies `f` on the
left by the base-changed point `toUnit Z ≫ pointsEquivOverHom G y`. -/
theorem comp_mulLeftOver {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F))))
    (y : TauCeti.SchemePointTopology.Points (R := F) G.X.hom)
    {Z : Over (Spec (.of F))} (f : Z ⟶ G.X) :
    f ≫ mulLeftOver G y =
      (CartesianMonoidalCategory.toUnit Z ≫ pointsEquivOverHom G y) * f := by
  rw [mulLeftOver_def, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
    ← Category.assoc f, Subsingleton.elim (f ≫ CartesianMonoidalCategory.toUnit G.X)
      (CartesianMonoidalCategory.toUnit Z), Category.comp_id]
  rfl

/-- Precomposing a `Z`-valued point `f : Z ⟶ G.X` with `mulRightOver G y` multiplies `f` on the
right by the base-changed point `toUnit Z ≫ pointsEquivOverHom G y`. -/
theorem comp_mulRightOver {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F))))
    (y : TauCeti.SchemePointTopology.Points (R := F) G.X.hom)
    {Z : Over (Spec (.of F))} (f : Z ⟶ G.X) :
    f ≫ mulRightOver G y =
      f * (CartesianMonoidalCategory.toUnit Z ≫ pointsEquivOverHom G y) := by
  rw [mulRightOver_def, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
    Category.comp_id, ← Category.assoc f,
    Subsingleton.elim (f ≫ CartesianMonoidalCategory.toUnit G.X)
      (CartesianMonoidalCategory.toUnit Z)]
  rfl

/-- On `F`-rational points in `Over (Spec (.of F))`, `mulLeftOver G y` acts as `x ↦ y * x`. -/
@[simp]
theorem pointsEquivOverHom_comp_mulLeftOver {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F))))
    (y x : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :
    pointsEquivOverHom G x ≫ mulLeftOver G y = pointsEquivOverHom G (y * x) := by
  rw [comp_mulLeftOver, Subsingleton.elim (CartesianMonoidalCategory.toUnit _) (𝟙 _),
    Category.id_comp]
  rfl

/-- On `F`-rational points in `Over (Spec (.of F))`, `mulRightOver G y` acts as `x ↦ x * y`. -/
@[simp]
theorem pointsEquivOverHom_comp_mulRightOver {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F))))
    (y x : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :
    pointsEquivOverHom G x ≫ mulRightOver G y = pointsEquivOverHom G (x * y) := by
  rw [comp_mulRightOver, Subsingleton.elim (CartesianMonoidalCategory.toUnit _) (𝟙 _),
    Category.id_comp]
  rfl

/-- The scheme-theoretic centralizer equalizer of `mulLeftOver G y` and `mulRightOver G y` in
`Over (Spec (.of F))`. -/
private noncomputable abbrev centralizerEqOver {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F))))
    (y : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :
    Over (Spec (.of F)) :=
  equalizer (mulLeftOver G y) (mulRightOver G y)

/-- The closed immersion from the scheme-theoretic centralizer of `y` into `G.X.left`. -/
private noncomputable abbrev centralizerEqι {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F))))
    (y : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :
    (centralizerEqOver G y).left ⟶ G.X.left :=
  (equalizer.ι (mulLeftOver G y) (mulRightOver G y)).left

/-- The Zariski open complement of the centralizer of `y` inside `G.X.left`. -/
private noncomputable def nonCommutingOpens {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F))))
    (y : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :
    G.X.left.Opens :=
  ⟨(Set.range (centralizerEqι G y))ᶜ,
    (centralizerEqι G y).isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- An `F`-point `x` of `G` maps the closed point of `Spec F` into the image of `centralizerEqι G y`
if and only if `y * x = x * y`. -/
private lemma closedPoint_mem_range_centralizerEqι_iff {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F))))
    (y x : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :
    x.val (IsLocalRing.closedPoint F) ∈ Set.range (centralizerEqι G y) ↔ y * x = x * y := by
  constructor
  · rintro ⟨e₀, he₀⟩
    let p : pullback x.val (centralizerEqι G y) ⟶ Spec (.of F) :=
      pullback.fst x.val (centralizerEqι G y)
    have hp_surj : Surjective p := by
      refine ⟨fun z ↦ ?_⟩
      obtain ⟨w, hw, -⟩ :=
        @Scheme.Pullback.exists_preimage_pullback _ _ _ x.val (centralizerEqι G y)
          (IsLocalRing.closedPoint F) e₀ he₀.symm
      exact ⟨w, hw.trans (Subsingleton.elim _ z)⟩
    have hp_iso : IsIso p := isIso_of_isClosedImmersion_of_surjective p
    let l : Spec (.of F) ⟶ (centralizerEqOver G y).left :=
      inv p ≫ pullback.snd x.val (centralizerEqι G y)
    have hl_fac : l ≫ centralizerEqι G y = x.val := by
      dsimp only [l]
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, IsIso.inv_hom_id,
        Category.id_comp]
    let lOver : 𝟙_ (Over (Spec (.of F))) ⟶ centralizerEqOver G y :=
      Over.homMk l (by
        rw [← (equalizer.ι (mulLeftOver G y) (mulRightOver G y)).w, ← Category.assoc, hl_fac]
        exact (pointsEquivOverHom G x).w)
    have hlOver_fac :
        lOver ≫ equalizer.ι (mulLeftOver G y) (mulRightOver G y) = pointsEquivOverHom G x := by
      ext1
      exact hl_fac
    have hcomm :
        pointsEquivOverHom G x ≫ mulLeftOver G y =
          pointsEquivOverHom G x ≫ mulRightOver G y := by
      rw [← hlOver_fac, Category.assoc, equalizer.condition, Category.assoc]
    rw [pointsEquivOverHom_comp_mulLeftOver, pointsEquivOverHom_comp_mulRightOver] at hcomm
    exact (pointsEquivOverHom G).injective hcomm
  · intro hcomm
    have heq :
        pointsEquivOverHom G x ≫ mulLeftOver G y =
          pointsEquivOverHom G x ≫ mulRightOver G y := by
      rw [pointsEquivOverHom_comp_mulLeftOver, pointsEquivOverHom_comp_mulRightOver, hcomm]
    let liftOver : 𝟙_ (Over (Spec (.of F))) ⟶ centralizerEqOver G y :=
      equalizer.lift (pointsEquivOverHom G x) heq
    have hfac : liftOver.left ≫ centralizerEqι G y = x.val :=
      congrArg Over.Hom.left (equalizer.lift_ι (pointsEquivOverHom G x) heq)
    refine ⟨liftOver.left (IsLocalRing.closedPoint F), ?_⟩
    exact congrArg (· (IsLocalRing.closedPoint F)) hfac

/-- An `F`-point `x` of `G` lands in `nonCommutingOpens G y` if and only if `y * x ≠ x * y`. -/
private lemma closedPoint_mem_nonCommutingOpens_iff {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F))))
    (y x : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :
    x.val (IsLocalRing.closedPoint F) ∈ nonCommutingOpens G y ↔ y * x ≠ x * y := by
  change x.val (IsLocalRing.closedPoint F) ∈ (Set.range (centralizerEqι G y))ᶜ ↔ y * x ≠ x * y
  rw [Set.mem_compl_iff, closedPoint_mem_range_centralizerEqι_iff]

/-- Over a nonarchimedean local field `F`, the topological group `G(F)` of `F`-rational points of a
connected smooth group scheme `G` over `Spec F` has no proper open centralizers: every element `y`
whose centralizer in `G(F)` is open lies in the center of `G(F)`. -/
theorem noProperOpenCentralizers_points
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : Grp (Over (Spec (.of F)))) [ConnectedSpace G.X.left] [Smooth G.X.hom]
    (y : TauCeti.SchemePointTopology.Points (R := F) G.X.hom)
    (hy : IsOpen (Subgroup.centralizer ({y} : Set _) :
      Set (TauCeti.SchemePointTopology.Points (R := F) G.X.hom))) :
    y ∈ Subgroup.center (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) := by
  by_contra hy_not_center
  rw [Subgroup.mem_center_iff] at hy_not_center
  push Not at hy_not_center
  obtain ⟨x₀, hx₀⟩ := hy_not_center
  have hx₀_ne : y * x₀ ≠ x₀ * y := fun h ↦ hx₀ h.symm
  have _ : IrreducibleSpace G.X.left := irreducibleSpace_of_smooth_of_connectedSpace G.X.hom
  let Y : G.X.left.Opens := nonCommutingOpens G y
  have hY_ne : (Y : Set G.X.left).Nonempty :=
    ⟨x₀.val (IsLocalRing.closedPoint F), (closedPoint_mem_nonCommutingOpens_iff G y x₀).mpr hx₀_ne⟩
  have hY_dense : Dense (Y : Set G.X.left) := Y.isOpen.dense hY_ne
  have hpts_dense :
      Dense {x : TauCeti.SchemePointTopology.Points (R := F) G.X.hom |
        x.val (IsLocalRing.closedPoint F) ∈ Y} :=
    dense_points_of_smooth_of_dense_opens G.X.hom Y hY_dense
  have h1_mem :
      (1 : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) ∈
        (Subgroup.centralizer ({y} : Set _) :
          Set (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)) :=
    Subgroup.one_mem _
  obtain ⟨x, hx_cent, hx_Y⟩ := hpts_dense.inter_open_nonempty
    (Subgroup.centralizer ({y} : Set _) :
      Set (TauCeti.SchemePointTopology.Points (R := F) G.X.hom))
    hy ⟨1, h1_mem⟩
  have hx_comm : y * x = x * y := Subgroup.mem_centralizer_iff.mp hx_cent y rfl
  exact ((closedPoint_mem_nonCommutingOpens_iff G y x).mp hx_Y) hx_comm

/-- Equivalent subgroup formulation of `noProperOpenCentralizers_points`: if the centralizer of `y`
in `G(F)` is open, then it is the whole group `G(F)`. -/
theorem centralizer_eq_top_of_isOpen_points
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : Grp (Over (Spec (.of F)))) [ConnectedSpace G.X.left] [Smooth G.X.hom]
    (y : TauCeti.SchemePointTopology.Points (R := F) G.X.hom)
    (hy : IsOpen (Subgroup.centralizer ({y} : Set _) :
      Set (TauCeti.SchemePointTopology.Points (R := F) G.X.hom))) :
    Subgroup.centralizer ({y} : Set _) = ⊤ := by
  have hyc := Subgroup.mem_center_iff.mp (noProperOpenCentralizers_points G y hy)
  rw [eq_top_iff]
  intro x _
  exact Subgroup.mem_centralizer_iff.mpr fun g hg ↦ by
    rcases Set.mem_singleton_iff.mp hg with rfl
    exact (hyc x).symm

end OpenCentralizers

/-! ### 3. Scheme-theoretic centrality and finiteness of `Z(G(F))` for semisimple groups -/

section SemisimpleCenter

/-- For any field `F` and finite-dimensional commutative `F`-algebra `A`, the set of `F`-algebra
homomorphisms `A →ₐ[F] F` is finite. -/
theorem finite_algHom_self_of_moduleFinite (F : Type u) (A : Type*) [Field F] [CommRing A]
    [Algebra F A] [Module.Finite F A] :
    Finite (A →ₐ[F] F) :=
  (linearIndependent_algHom_toLinearMap F A F).finite

/-- Over a nonarchimedean local field `F`, any element `z` in the abstract center of `G(F)` for a
connected smooth group scheme `G` over `Spec F` induces equal left and right translation morphisms
`mulLeftOver G z = mulRightOver G z` on `G.X`. -/
theorem mulLeftOver_eq_mulRightOver_of_mem_center_points
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : Grp (Over (Spec (.of F)))) [ConnectedSpace G.X.left] [Smooth G.X.hom]
    {z : TauCeti.SchemePointTopology.Points (R := F) G.X.hom}
    (hz : z ∈ Subgroup.center (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)) :
    mulLeftOver G z = mulRightOver G z := by
  have _ : IrreducibleSpace G.X.left := irreducibleSpace_of_smooth_of_connectedSpace G.X.hom
  have _ : IsReduced G.X.left := isReduced_of_smooth_of_connectedSpace G.X.hom
  let Y : G.X.left.Opens := nonCommutingOpens G z
  have hY_empty : (Y : Set G.X.left) = ∅ := by
    by_contra hY_ne
    have hY_nonempty : (Y : Set G.X.left).Nonempty := Set.nonempty_iff_ne_empty.mpr hY_ne
    have hpts_dense :
        Dense {x : TauCeti.SchemePointTopology.Points (R := F) G.X.hom |
          x.val (IsLocalRing.closedPoint F) ∈ Y} :=
      dense_points_of_smooth_of_dense_opens G.X.hom Y (Y.isOpen.dense hY_nonempty)
    obtain ⟨x, -, hx_Y⟩ := hpts_dense.inter_open_nonempty Set.univ isOpen_univ
      ⟨(1 : TauCeti.SchemePointTopology.Points (R := F) G.X.hom), Set.mem_univ _⟩
    have hcomm : z * x = x * z := (Subgroup.mem_center_iff.mp hz x).symm
    exact ((closedPoint_mem_nonCommutingOpens_iff G z x).mp hx_Y) hcomm
  have hsurj : Surjective (centralizerEqι G z) := by
    refine ⟨fun w ↦ ?_⟩
    by_contra hw
    have hwY : w ∈ (Y : Set G.X.left) := hw
    rw [hY_empty] at hwY
    exact hwY
  have _ : IsIso (centralizerEqι G z) :=
    isIso_of_isClosedImmersion_of_surjective (centralizerEqι G z)
  have hcond_left :
      centralizerEqι G z ≫ (mulLeftOver G z).left =
        centralizerEqι G z ≫ (mulRightOver G z).left :=
    congrArg Over.Hom.left (equalizer.condition (mulLeftOver G z) (mulRightOver G z))
  ext1
  exact (cancel_epi (centralizerEqι G z)).mp hcond_left

/-- Every central `F`-rational point `z ∈ Z(G(F))` of a connected smooth group scheme `G` over a
nonarchimedean local field `F` commutes after base change with all `Z`-valued points `f : Z ⟶ G.X`
in `Over (Spec (.of F))`. -/
theorem commute_baseChange_of_mem_center_points
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : Grp (Over (Spec (.of F)))) [ConnectedSpace G.X.left] [Smooth G.X.hom]
    {z : TauCeti.SchemePointTopology.Points (R := F) G.X.hom}
    (hz : z ∈ Subgroup.center (TauCeti.SchemePointTopology.Points (R := F) G.X.hom))
    {Z : Over (Spec (.of F))} (f : Z ⟶ G.X) :
    Commute (CartesianMonoidalCategory.toUnit Z ≫ pointsEquivOverHom G z) f := by
  rw [commute_iff_eq, ← comp_mulLeftOver, ← comp_mulRightOver,
    mulLeftOver_eq_mulRightOver_of_mem_center_points G hz]

/-- Every semisimple affine group scheme over a field `K` has connected underlying scheme. -/
theorem connectedSpace_semisimpleAffineGroupScheme {K : Type u} [Field K]
    (G : TauCeti.SemisimpleAffineGroupSchemeCat K) :
    ConnectedSpace G.obj.obj.obj.X.left :=
  (TauCeti.GroupScheme.connectedSpace_iff_geometricallyConnected G.obj.obj.obj).mpr inferInstance

private lemma spec_algebraMap_id_eq (K : Type u) [CommRing K] :
    Spec.algebraMap K K = 𝟙 (Spec (.of K)) := by
  have hid : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := by
    ext x
    rfl
  rw [Spec.algebraMap, hid, Spec.map_id]

/-- Canonical isomorphism `(Spec (.of F)).asOver (Spec (.of F)) ≅ 𝟙_ (Over (Spec (.of F)))`. -/
private noncomputable def asOverSelfIsoTensorUnit (F : Type u) [Field F] :
    (Spec (CommRingCat.of F)).asOver (Spec (CommRingCat.of F)) ≅
      𝟙_ (Over (Spec (CommRingCat.of F))) := by
  let u : (Spec (CommRingCat.of F)).asOver (Spec (CommRingCat.of F)) ⟶
      𝟙_ (Over (Spec (CommRingCat.of F))) :=
    CartesianMonoidalCategory.toUnit _
  have _ : IsIso ((Over.forget (Spec (.of F))).map u) := by
    simp only [u, Over.forget_map, Over.toUnit_left, OverClass.asOver_hom,
      specOverSpec_over, spec_algebraMap_id_eq]
    exact IsIso.id (Spec (.of F))
  have _ : IsIso u := isIso_of_reflects_iso u (Over.forget (Spec (.of F)))
  exact asIso u

/-- Group isomorphism identifying `Points (R := F) G.X.hom` with `Over`-morphisms from
`(Spec (.of F)).asOver (Spec (.of F))` to `G.X`. -/
noncomputable def pointsMulEquivAsOver {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F)))) :
    TauCeti.SchemePointTopology.Points (R := F) G.X.hom ≃*
      ((Spec (CommRingCat.of F)).asOver (Spec (CommRingCat.of F)) ⟶ G.X) where
  toFun x := (asOverSelfIsoTensorUnit F).hom ≫ pointsEquivOverHom G x
  invFun f := (pointsEquivOverHom G).symm ((asOverSelfIsoTensorUnit F).inv ≫ f)
  left_inv x := by simp
  right_inv f := by simp
  map_mul' x y := by
    have hmul :
        pointsEquivOverHom G (x * y) =
          pointsEquivOverHom G x * pointsEquivOverHom G y := rfl
    rw [hmul, MonObj.comp_mul]

@[simp]
theorem pointsMulEquivAsOver_apply_left {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F))))
    (x : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :
    (pointsMulEquivAsOver G x).left = x.val := by
  unfold pointsMulEquivAsOver
  have hid : (asOverSelfIsoTensorUnit F).hom.left = 𝟙 (Spec (.of F)) := by
    simp only [asOverSelfIsoTensorUnit, asIso_hom, Over.toUnit_left, OverClass.asOver_hom,
      specOverSpec_over, spec_algebraMap_id_eq]
    rfl
  exact (congrArg (fun (f : Spec (.of F) ⟶ Spec (.of F)) ↦ f ≫ x.val) hid).trans
    (Category.id_comp x.val)

private lemma exists_semisimple_coord_hopf_iso {F : Type u} [Field F]
    (G : TauCeti.SemisimpleAffineGroupSchemeCat F) :
    ∃ H : TauCeti.FiniteTypeCommHopfAlgCat F,
      TauCeti.semisimpleCommHopfAlgProperty F H ∧
        Nonempty ((hopfSpec (.of F)).obj (op H.obj) ≅ G.obj.obj.obj) := by
  let E := TauCeti.finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat F
  let H : TauCeti.FiniteTypeCommHopfAlgCat F := (E.inverse.obj G.obj).unop
  refine ⟨H, (TauCeti.semisimpleAffineGroupSchemeProperty_iff F G.obj).mp G.property, ⟨?_⟩⟩
  exact ((TauCeti.finiteTypeAffineGroupSchemeProperty (.of F)).ι ⋙
    (TauCeti.affineGroupSchemeProperty (.of F)).ι).mapIso
      ((TauCeti.finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat.functorObjIso F
        (op H)).symm ≪≫ E.counitIso.app G.obj)

private lemma isCentralPoint_of_commute_baseChange {F : Type u} [Field F]
    (H₀ : CommHopfAlgCat.{u} F) {G₁ : Grp (Over (Spec (.of F)))}
    (eGrp : (hopfSpec (.of F)).obj (op H₀) ≅ G₁)
    (z : TauCeti.SchemePointTopology.Points (R := F) G₁.X.hom)
    (hcomm : ∀ {Z : Over (Spec (.of F))} (f : Z ⟶ G₁.X),
      Commute (CartesianMonoidalCategory.toUnit Z ≫ pointsEquivOverHom G₁ z) f) :
    TauCeti.HopfAlgebra.IsCentralPoint
      ((TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation H₀ F rfl).symm
        (pointsMulEquivAsOver G₁ z ≫ eGrp.inv.hom.hom)) := by
  rw [TauCeti.HopfAlgebra.isCentralPoint_iff_commute_includeRight]
  let G₀ : Grp (Over (Spec (.of F))) := (hopfSpec (.of F)).obj (op H₀)
  let B : Type u := F ⊗[F] H₀
  let φ : F →ₐ[F] B := Algebra.TensorProduct.includeLeft
  let hB : WithConv (H₀ →ₐ[F] B) := WithConv.toConv Algebra.TensorProduct.includeRight
  let SB : Over (Spec (.of F)) := (Spec (.of B)).asOver (Spec (.of F))
  let πφ : SB ⟶ (Spec (.of F)).asOver (Spec (.of F)) :=
    (Spec.map (CommRingCat.ofHom φ.toRingHom)).asOver (Spec (.of F))
  let f₀ : SB ⟶ G₀.X := TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation H₀ B rfl hB
  let p₀ : (Spec (.of F)).asOver (Spec (.of F)) ⟶ G₀.X :=
    pointsMulEquivAsOver G₁ z ≫ eGrp.inv.hom.hom
  have hmapVal :
      (TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation H₀ B rfl).symm (πφ ≫ p₀) =
        φ.mapValue
          ((TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation H₀ F rfl).symm p₀) := by
    rw [TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation_mapValue H₀ φ rfl p₀,
      TauCeti.HopfAlgebra.mapPoints_apply, CommAlgCat.hom_ofHom, ← AlgHom.mapValue_apply]
  have hcomm_SB : Commute (πφ ≫ p₀) f₀ := by
    have hpz :
        πφ ≫ pointsMulEquivAsOver G₁ z =
          CartesianMonoidalCategory.toUnit SB ≫ pointsEquivOverHom G₁ z := by
      change πφ ≫ (asOverSelfIsoTensorUnit F).hom ≫ pointsEquivOverHom G₁ z = _
      rw [← Category.assoc,
        Subsingleton.elim (πφ ≫ (asOverSelfIsoTensorUnit F).hom)
          (CartesianMonoidalCategory.toUnit SB)]
    have hcomm₁ :
        Commute (πφ ≫ pointsMulEquivAsOver G₁ z) (f₀ ≫ eGrp.hom.hom.hom) := by
      rw [hpz]
      exact hcomm (f₀ ≫ eGrp.hom.hom.hom)
    have hiso_inv : f₀ ≫ eGrp.hom.hom.hom ≫ eGrp.inv.hom.hom = f₀ := by
      have hid : eGrp.hom.hom.hom ≫ eGrp.inv.hom.hom = 𝟙 G₀.X :=
        congrArg (fun k ↦ k.hom.hom) eGrp.hom_inv_id
      rw [hid, Category.comp_id]
    have hmul_eq := congrArg (· ≫ eGrp.inv.hom.hom) hcomm₁.eq
    rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc, Category.assoc, hiso_inv] at hmul_eq
    exact hmul_eq
  let eB := (TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation H₀ B rfl).symm
  have hcomm_hopf : Commute (eB (πφ ≫ p₀)) (eB f₀) := by
    change eB (πφ ≫ p₀) * eB f₀ = eB f₀ * eB (πφ ≫ p₀)
    rw [← map_mul, ← map_mul, hcomm_SB.eq]
  have hf₀_eq : eB f₀ = hB :=
    (TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation H₀ B rfl).symm_apply_apply hB
  rwa [hmapVal, hf₀_eq] at hcomm_hopf

/-- **Finiteness of the center of `G(F)` for semisimple algebraic groups**: for any semisimple
affine group scheme `G` over a nonarchimedean local field `F`, the center `Z(G(F))` of the group of
`F`-rational points is finite. -/
theorem finite_center_points_semisimple
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : TauCeti.SemisimpleAffineGroupSchemeCat F) :
    Finite (Subgroup.center (TauCeti.SchemePointTopology.Points (R := F) G.obj.obj.obj.X.hom)) := by
  have _ : ConnectedSpace G.obj.obj.obj.X.left := connectedSpace_semisimpleAffineGroupScheme G
  obtain ⟨H, hH, ⟨eGrp⟩⟩ := exists_semisimple_coord_hopf_iso G
  let H₀ : CommHopfAlgCat.{u} F := H.obj
  have _ : Module.Finite F (TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra H₀) :=
    TauCeti.semisimpleCommHopfAlgProperty.moduleFinite_centerCoordinate hH
  have _ : Finite (TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra H₀ →ₐ[F] F) :=
    finite_algHom_self_of_moduleFinite F
      (TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra H₀)
  let toHopfPt :
      TauCeti.SchemePointTopology.Points (R := F) G.obj.obj.obj.X.hom →
        WithConv (H₀ →ₐ[F] F) :=
    fun x ↦
      (TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation H₀ F rfl).symm
        (pointsMulEquivAsOver G.obj.obj.obj x ≫ eGrp.inv.hom.hom)
  have htoHopfPt_inj : Function.Injective toHopfPt := by
    intro x y hxy
    have hcomp := (TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation H₀ F rfl).symm.injective hxy
    have _ : IsIso eGrp.inv.hom.hom :=
      inferInstanceAs (IsIso ((Grp.forget _).map eGrp.inv))
    have hpt := (cancel_mono eGrp.inv.hom.hom).mp hcomp
    exact (pointsMulEquivAsOver G.obj.obj.obj).injective hpt
  let toCenterHom :
      Subgroup.center (TauCeti.SchemePointTopology.Points (R := F) G.obj.obj.obj.X.hom) →
        (TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra H₀ →ₐ[F] F) :=
    fun z ↦
      Ideal.Quotient.liftₐ (TauCeti.CommHopfAlgCat.centerDefiningIdeal H₀).toIdeal
        (toHopfPt z.1).ofConv (fun x hx ↦ by
          have hc : TauCeti.HopfAlgebra.IsCentralPoint (toHopfPt z.1) :=
            isCentralPoint_of_commute_baseChange H₀ eGrp z.1
              (fun f ↦ commute_baseChange_of_mem_center_points G.obj.obj.obj z.2 f)
          have hmem :
              toHopfPt z.1 ∈
                TauCeti.CommHopfAlgCat.centerPointsSubgroup H₀ (CommAlgCat.of F F) :=
            (TauCeti.CommHopfAlgCat.mem_centerPointsSubgroup_iff H₀ (CommAlgCat.of F F)
              (toHopfPt z.1)).mpr hc
          exact (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff H₀
            (TauCeti.CommHopfAlgCat.centerDefiningIdeal H₀) (CommAlgCat.of F F)
            (toHopfPt z.1)).mp hmem x (TauCeti.HopfIdeal.mem_toIdeal.mp hx))
  refine Finite.of_injective toCenterHom fun z₁ z₂ hz ↦ ?_
  apply Subtype.ext
  apply htoHopfPt_inj
  apply WithConv.ofConv_injective
  ext x
  exact congrArg (fun f : TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra H₀ →ₐ[F] F ↦
    f (Ideal.Quotient.mkₐ F (TauCeti.CommHopfAlgCat.centerDefiningIdeal H₀).toIdeal x)) hz

end SemisimpleCenter

/-! ### 4. Concrete `ℚ_[p]`-point witnesses on `SL₂` and `𝔾ₘ` -/

section PadicWitnesses

/-- Group isomorphism between `F`-rational points of `SL_n` (`slSemisimpleObj F n`) and
`Matrix.SpecialLinearGroup (Fin n) F`. -/
noncomputable def pointsMulEquivSpecialLinear (F : Type u) [Field F] (n : ℕ) :
    TauCeti.SchemePointTopology.Points (R := F)
      (TauCeti.slSemisimpleObj F n).obj.obj.obj.X.hom ≃*
        Matrix.SpecialLinearGroup (Fin n) F :=
  (pointsMulEquivAsOver (TauCeti.slSemisimpleObj F n).obj.obj.obj).trans
    (TauCeti.SpecialLinear.schemePointsMulEquiv n F)

/-- Group isomorphism between `F`-rational points of `𝔾ₘ` (`multiplicativeGroupScheme F`) and
`Fˣ`. -/
noncomputable def pointsMulEquivUnits (F : Type u) [Field F] :
    TauCeti.SchemePointTopology.Points (R := F)
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom ≃* Fˣ :=
  (pointsMulEquivAsOver (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F)).trans
    (TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := F) (A := F))

@[simp]
theorem pointsMulEquivUnits_apply {F : Type u} [Field F]
    (x : TauCeti.SchemePointTopology.Points (R := F)
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom) :
    pointsMulEquivUnits F x =
      TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := F) (A := F)
        (pointsMulEquivAsOver (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F) x) := by
  unfold pointsMulEquivUnits
  rfl

/-- Over any field `K`, the structural morphism of `𝔾ₘ` (`multiplicativeGroupScheme K`) is
smooth. -/
theorem smooth_multiplicativeGroupScheme (K : Type u) [Field K] :
    Smooth (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X.hom := by
  have hsm := TauCeti.smooth_of_torusAffineGroupSchemeProperty K
    (TauCeti.AffineGroupSchemeCat.multiplicativeFiniteTypeObj K)
    (TauCeti.torusAffineGroupSchemeProperty_multiplicativeFiniteTypeObj K)
  rwa [TauCeti.DiagonalizableGroup.finiteTypeGroupScheme_obj_obj] at hsm

/-- Over any field `K`, the structural morphism of `𝔾ₘ` (`multiplicativeGroupScheme K`) is
geometrically connected. -/
theorem geometricallyConnected_multiplicativeGroupScheme (K : Type u) [Field K] :
    GeometricallyConnected (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X.hom := by
  have hconn := TauCeti.geometricallyConnected_of_torusAffineGroupSchemeProperty K
    (TauCeti.AffineGroupSchemeCat.multiplicativeFiniteTypeObj K)
    (TauCeti.torusAffineGroupSchemeProperty_multiplicativeFiniteTypeObj K)
  rwa [TauCeti.DiagonalizableGroup.finiteTypeGroupScheme_obj_obj] at hconn

/-- Over any field `K`, the underlying scheme of `𝔾ₘ` (`multiplicativeGroupScheme K`) is
connected. -/
theorem connectedSpace_multiplicativeGroupScheme (K : Type u) [Field K] :
    ConnectedSpace (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X.left :=
  (TauCeti.GroupScheme.connectedSpace_iff_geometricallyConnected
    (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K)).mpr
      (geometricallyConnected_multiplicativeGroupScheme K)

/-- Over any field `F`, the group of `F`-rational points of `SL₂` is non-commutative. -/
theorem exists_mul_ne_mul_points_slTwo (F : Type u) [Field F] :
    ∃ x y : TauCeti.SchemePointTopology.Points (R := F)
        (TauCeti.slSemisimpleObj F 2).obj.obj.obj.X.hom,
      x * y ≠ y * x := by
  let A : Matrix (Fin 2) (Fin 2) F := !![1, 1; 0, 1]
  let B : Matrix (Fin 2) (Fin 2) F := !![1, 0; 1, 1]
  have hA : A.det = 1 := by simp [A, Matrix.det_fin_two]
  have hB : B.det = 1 := by simp [B, Matrix.det_fin_two]
  let sA : Matrix.SpecialLinearGroup (Fin 2) F := ⟨A, hA⟩
  let sB : Matrix.SpecialLinearGroup (Fin 2) F := ⟨B, hB⟩
  have hne_mat : sA * sB ≠ sB * sA := by
    intro heq
    have hmul :
        ((sA * sB : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
          ((sB * sA : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) :=
      congrArg Subtype.val heq
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hmul
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 0) hmul
    simp [sA, sB, A, B] at h00
  let e := pointsMulEquivSpecialLinear F 2
  refine ⟨e.symm sA, e.symm sB, fun hcomm ↦ hne_mat ?_⟩
  simpa only [map_mul, MulEquiv.apply_symm_apply] using congrArg e hcomm

/-- Over any characteristic-zero field `F` and prime `p`, the center of `𝔾ₘ(F)` is infinite,
witnessed by the powers of `p` in `Fˣ` under `pointsMulEquivUnits F`. -/
private lemma infinite_center_points_multiplicativeGroupScheme_of_charZero
    (p : ℕ) [Fact p.Prime] (F : Type u) [Field F] [CharZero F] :
    Infinite (Subgroup.center (TauCeti.SchemePointTopology.Points (R := F)
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom)) := by
  let hp_prime : p.Prime := Fact.out
  let u : Fˣ := Units.mk0 (p : F) (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
  let e := pointsMulEquivUnits F
  have hcomm_all (a b : TauCeti.SchemePointTopology.Points (R := F)
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom) :
      a * b = b * a :=
    e.injective (by rw [map_mul, map_mul, mul_comm])
  let powPt : ℕ → Subgroup.center (TauCeti.SchemePointTopology.Points (R := F)
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom) :=
    fun n ↦ ⟨e.symm (u ^ n), Subgroup.mem_center_iff.mpr fun x ↦ hcomm_all x _⟩
  refine Infinite.of_injective powPt fun m n hmn ↦ ?_
  have hsymm : e.symm (u ^ m) = e.symm (u ^ n) := congrArg Subtype.val hmn
  have hu : u ^ m = u ^ n := e.symm.injective hsymm
  have hval : ((u ^ m : Fˣ) : F) = ((u ^ n : Fˣ) : F) := congrArg Units.val hu
  simp only [Units.val_pow_eq_pow_val, u, Units.val_mk0, ← Nat.cast_pow, Nat.cast_inj] at hval
  exact Nat.pow_right_injective hp_prime.two_le hval

/-- General local-field centralizer and finiteness witness on `SL₂(F)`. -/
private lemma slTwo_mixedChar_localField_witness
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {p : ℕ} (hp : TauCeti.residueChar F = p) :
    ConnectedSpace (TauCeti.slSemisimpleObj F 2).obj.obj.obj.X.left ∧
      Smooth (TauCeti.slSemisimpleObj F 2).obj.obj.obj.X.hom ∧
      (LocallyCompactSpace (TauCeti.SchemePointTopology.Points (R := F)
          (TauCeti.slSemisimpleObj F 2).obj.obj.obj.X.hom) ∧
        TotallyDisconnectedSpace (TauCeti.SchemePointTopology.Points (R := F)
          (TauCeti.slSemisimpleObj F 2).obj.obj.obj.X.hom) ∧
        T2Space (TauCeti.SchemePointTopology.Points (R := F)
          (TauCeti.slSemisimpleObj F 2).obj.obj.obj.X.hom)) ∧
      (∃ U : OpenSubgroup (TauCeti.SchemePointTopology.Points (R := F)
          (TauCeti.slSemisimpleObj F 2).obj.obj.obj.X.hom),
        IsCompact (U : Set (TauCeti.SchemePointTopology.Points (R := F)
          (TauCeti.slSemisimpleObj F 2).obj.obj.obj.X.hom)) ∧
          TauCeti.IsProP p U) ∧
      (∀ y : TauCeti.SchemePointTopology.Points (R := F)
          (TauCeti.slSemisimpleObj F 2).obj.obj.obj.X.hom,
        IsOpen (Subgroup.centralizer ({y} : Set _) :
          Set (TauCeti.SchemePointTopology.Points (R := F)
            (TauCeti.slSemisimpleObj F 2).obj.obj.obj.X.hom)) →
          y ∈ Subgroup.center (TauCeti.SchemePointTopology.Points (R := F)
            (TauCeti.slSemisimpleObj F 2).obj.obj.obj.X.hom)) ∧
      Finite (Subgroup.center (TauCeti.SchemePointTopology.Points (R := F)
        (TauCeti.slSemisimpleObj F 2).obj.obj.obj.X.hom)) ∧
      ∃ x y : TauCeti.SchemePointTopology.Points (R := F)
        (TauCeti.slSemisimpleObj F 2).obj.obj.obj.X.hom, x * y ≠ y * x := by
  have _ : ConnectedSpace (TauCeti.slSemisimpleObj F 2).obj.obj.obj.X.left :=
    connectedSpace_semisimpleAffineGroupScheme (TauCeti.slSemisimpleObj F 2)
  obtain ⟨U, hUcpt, hUproP⟩ :=
    exists_compact_open_isProP_subgroup (TauCeti.slSemisimpleObj F 2).obj.obj.obj
  rw [hp] at hUproP
  exact ⟨inferInstance, inferInstance,
    ⟨locallyCompactSpace_points _,
      totallyDisconnectedSpace_points_of_isSeparated _,
      t2Space_points_of_isSeparated _⟩,
    ⟨U, hUcpt, hUproP⟩,
    fun y hy ↦ noProperOpenCentralizers_points _ y hy,
    finite_center_points_semisimple (TauCeti.slSemisimpleObj F 2),
    exists_mul_ne_mul_points_slTwo F⟩

/-- General mixed-characteristic local-field sharpness witness on `𝔾ₘ(F)`. -/
private lemma multiplicativeGroupScheme_mixedChar_localField_witness
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (p : ℕ) [Fact p.Prime] (hp : TauCeti.residueChar F = p) :
    ConnectedSpace (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.left ∧
      Smooth (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom ∧
      (LocallyCompactSpace (TauCeti.SchemePointTopology.Points (R := F)
          (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom) ∧
        TotallyDisconnectedSpace (TauCeti.SchemePointTopology.Points (R := F)
          (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom) ∧
        T2Space (TauCeti.SchemePointTopology.Points (R := F)
          (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom)) ∧
      (∃ U : OpenSubgroup (TauCeti.SchemePointTopology.Points (R := F)
          (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom),
        IsCompact (U : Set (TauCeti.SchemePointTopology.Points (R := F)
          (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom)) ∧
          TauCeti.IsProP p U) ∧
      (∀ y : TauCeti.SchemePointTopology.Points (R := F)
          (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom,
        IsOpen (Subgroup.centralizer ({y} : Set _) :
          Set (TauCeti.SchemePointTopology.Points (R := F)
            (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom)) →
          y ∈ Subgroup.center (TauCeti.SchemePointTopology.Points (R := F)
            (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom)) ∧
      Infinite (Subgroup.center (TauCeti.SchemePointTopology.Points (R := F)
        (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom)) := by
  have _ : ConnectedSpace (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.left :=
    connectedSpace_multiplicativeGroupScheme F
  have _ : Smooth (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F).X.hom :=
    smooth_multiplicativeGroupScheme F
  obtain ⟨U, hUcpt, hUproP⟩ :=
    exists_compact_open_isProP_subgroup (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme F)
  rw [hp] at hUproP
  exact ⟨inferInstance, inferInstance,
    ⟨locallyCompactSpace_points _,
      totallyDisconnectedSpace_points_of_isSeparated _,
      t2Space_points_of_isSeparated _⟩,
    ⟨U, hUcpt, hUproP⟩,
    fun y hy ↦ noProperOpenCentralizers_points _ y hy,
    infinite_center_points_multiplicativeGroupScheme_of_charZero p F⟩

/-- For every prime `p`, the `ℚ_[p]`-points of `SL₂` form a non-commutative locally profinite and
locally pro-`p` topological group with no proper open centralizers and finite center. -/
theorem slTwo_padic_centralizer_witness (p : ℕ) [Fact p.Prime] :
    ConnectedSpace (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.left ∧
      Smooth (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom ∧
      (LocallyCompactSpace (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom) ∧
        TotallyDisconnectedSpace (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom) ∧
        T2Space (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom)) ∧
      (∃ U : OpenSubgroup (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom),
        IsCompact (U : Set (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom)) ∧
          TauCeti.IsProP p U) ∧
      (∀ y : TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom,
        IsOpen (Subgroup.centralizer ({y} : Set _) :
          Set (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
            (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom)) →
          y ∈ Subgroup.center (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
            (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom)) ∧
      Finite (Subgroup.center (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
        (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom)) ∧
      ∃ x y : TauCeti.SchemePointTopology.Points (R := ℚ_[p])
        (TauCeti.slSemisimpleObj ℚ_[p] 2).obj.obj.obj.X.hom, x * y ≠ y * x :=
  slTwo_mixedChar_localField_witness (TauCeti.mixed_char_realization_padic p).2.2.1

/-- For every prime `p`, the center of `𝔾ₘ(ℚ_[p])` is infinite, witnessed by the powers of `p` in
`ℚ_[p]ˣ` under `pointsMulEquivUnits ℚ_[p]`. -/
theorem infinite_center_points_multiplicativeGroupScheme_padic (p : ℕ) [Fact p.Prime] :
    Infinite (Subgroup.center (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ_[p]).X.hom)) :=
  infinite_center_points_multiplicativeGroupScheme_of_charZero p ℚ_[p]

/-- Sharpness witness on `𝔾ₘ / ℚ_[p]`: `multiplicativeGroupScheme ℚ_[p]` is connected and smooth,
its `ℚ_[p]`-points form a locally profinite and locally pro-`p` group with no proper open
centralizers, yet its center `Z(𝔾ₘ(ℚ_[p]))` is infinite (demonstrating that semisimplicity cannot
be omitted in `finite_center_points_semisimple`). -/
theorem multiplicativeGroupScheme_padic_sharpness_witness (p : ℕ) [Fact p.Prime] :
    ConnectedSpace (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ_[p]).X.left ∧
      Smooth (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ_[p]).X.hom ∧
      (LocallyCompactSpace (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ_[p]).X.hom) ∧
        TotallyDisconnectedSpace (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ_[p]).X.hom) ∧
        T2Space (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ_[p]).X.hom)) ∧
      (∃ U : OpenSubgroup (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ_[p]).X.hom),
        IsCompact (U : Set (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ_[p]).X.hom)) ∧
          TauCeti.IsProP p U) ∧
      (∀ y : TauCeti.SchemePointTopology.Points (R := ℚ_[p])
          (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ_[p]).X.hom,
        IsOpen (Subgroup.centralizer ({y} : Set _) :
          Set (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
            (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ_[p]).X.hom)) →
          y ∈ Subgroup.center (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
            (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ_[p]).X.hom)) ∧
      Infinite (Subgroup.center (TauCeti.SchemePointTopology.Points (R := ℚ_[p])
        (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℚ_[p]).X.hom)) :=
  multiplicativeGroupScheme_mixedChar_localField_witness p
    (TauCeti.mixed_char_realization_padic p).2.2.1

end PadicWitnesses

end Papers.arxiv_2105_06128
