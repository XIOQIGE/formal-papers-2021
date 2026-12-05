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

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Papers.arxiv_2105_06128.SubmersiveIFT
public import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
public import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.NormedField
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Charts
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality
public import TauCeti.Topology.Algebra.PointTopology.Separation

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import TauCeti.NumberTheory.LocalField.Topology

/-!
# Smooth Point Density and Point-Space Topology

This module formalizes Proposition `prop:density` of Ardakov and Schneider together with
the topological properties of rational points of schemes over a nonarchimedean local field `F`,
proved unconditionally in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.06128».instIsOpenUnitsOfIsNonarchimedeanLocalField`: a nonarchimedean local
  field has open units and continuous inversion on units.
* `Papers.«arxiv-2105.06128».locallyCompactSpace_points`: the space of `F`-points of any scheme
  locally of finite type over `Spec F` is locally compact.
* `Papers.«arxiv-2105.06128».t2Space_points_of_isSeparated`: the space of `F`-points of a
  separated scheme over `Spec F` is Hausdorff.
* `Papers.«arxiv-2105.06128».totallyDisconnectedSpace_points_of_isSeparated`: the space of
  `F`-points of a separated scheme locally of finite type over `Spec F` is totally disconnected.
* `Papers.«arxiv-2105.06128».dense_points_of_smooth_of_dense_opens`: Zariski-dense open subsets of
  a smooth `F`-scheme have valuation-dense sets of `F`-points.

## Source correspondence

* `main.tex`:
  * Section 6, `prop:density` (`dense_points_of_smooth_of_dense_opens`,
    `dense_range_map_of_smooth_of_dense`).
  * Section 6, point-space prerequisites (`locallyCompactSpace_points`,
    `t2Space_points_of_isSeparated`, `totallyDisconnectedSpace_points_of_isSeparated`).

-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Topology Limits
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology CategoryTheory.MonObj
  TensorProduct

universe u

namespace Papers.arxiv_2105_06128

section LocalFieldTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A nonarchimedean local field has continuous inversion on nonzero elements. -/
scoped instance instContinuousInv₀OfIsNonarchimedeanLocalField : ContinuousInv₀ F := by
  let nf := TauCeti.normalizedNormedField F
  have htop : TauCeti.normalizedNormedFieldTopology F = ‹TopologicalSpace F› :=
    TauCeti.normalizedNormedField_topology_eq F
  rw [← htop]
  exact @NormedDivisionRing.to_continuousInv₀ F nf.toNormedDivisionRing

/-- A nonarchimedean local field has open units with continuous inversion on the units. -/
scoped instance instIsOpenUnitsOfIsNonarchimedeanLocalField : IsOpenUnits F :=
  inferInstance

end LocalFieldTopology

section PointSpaceProperties

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Every point of a scheme locally of finite type over `Spec F` has an affine open chart whose
algebra is of finite type over `F`. -/
lemma exists_chartPoint_finiteType {X : Scheme.{u}} (f : X ⟶ Spec (.of F))
    [LocallyOfFiniteType f] (x : TauCeti.SchemePointTopology.Points (R := F) f) :
    ∃ (A : CommAlgCat.{u} F) (i : Spec (.of A) ⟶ X) (hi : i ≫ f = Spec.algebraMap F A)
      (_ : IsOpenImmersion i),
      Algebra.FiniteType F A ∧ x ∈ Set.range (TauCeti.SchemePointTopology.chartPoint f A i hi) := by
  obtain ⟨A, i, hi, hii, hx⟩ := TauCeti.SchemePointTopology.exists_mem_range_chartPoint f x
  have hlt : LocallyOfFiniteType (Spec.algebraMap F A) := by
    rw [← hi]
    infer_instance
  have hft : Algebra.FiniteType F A := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hlt
    simpa [RingHom.finiteType_algebraMap] using hlt
  exact ⟨A, i, hi, hii, hft, hx⟩

/-- The `F`-points of a scheme locally of finite type over `Spec F` form a locally compact space. -/
theorem locallyCompactSpace_points {X : Scheme.{u}} (f : X ⟶ Spec (.of F))
    [LocallyOfFiniteType f] :
    LocallyCompactSpace (TauCeti.SchemePointTopology.Points (R := F) f) := by
  refine ⟨fun {x n} hn ↦ ?_⟩
  obtain ⟨A, i, hi, hii, hft, a, ha⟩ := exists_chartPoint_finiteType f x
  have hlc : LocallyCompactSpace (A →ₐ[F] F) :=
    TauCeti.PointTopology.locallyCompactSpace_of_finiteType
  have hemb := TauCeti.SchemePointTopology.isOpenEmbedding_chartPoint (R := F) f A i hi
  have hn' : TauCeti.SchemePointTopology.chartPoint f A i hi ⁻¹' n ∈ 𝓝 a := by
    rw [← ha] at hn
    exact hemb.continuous.continuousAt.preimage_mem_nhds hn
  obtain ⟨K, hKnhds, hKsub, hKcpt⟩ := local_compact_nhds hn'
  refine ⟨TauCeti.SchemePointTopology.chartPoint f A i hi '' K, ?_, ?_, hKcpt.image hemb.continuous⟩
  · rw [← ha]
    exact hemb.isOpenMap.image_mem_nhds hKnhds
  · rintro _ ⟨y, hy, rfl⟩
    exact hKsub hy

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Two `F`-points of a scheme over `Spec F` that send the closed point of `Spec F` to the same
point of `X` are equal. -/
private lemma eq_of_closedPoint_eq {X : Scheme.{u}} {f : X ⟶ Spec (.of F)}
    {x₁ x₂ : TauCeti.SchemePointTopology.Points (R := F) f}
    (h : x₁.val (IsLocalRing.closedPoint F) = x₂.val (IsLocalRing.closedPoint F)) :
    x₁ = x₂ := by
  obtain ⟨A, i, hi, hii, a₁, ha₁⟩ := TauCeti.SchemePointTopology.exists_mem_range_chartPoint f x₁
  have hx₂ : x₂ ∈ Set.range (TauCeti.SchemePointTopology.chartPoint f A i hi) := by
    rw [TauCeti.SchemePointTopology.mem_range_chartPoint_iff_closedPoint]
    rw [← h]
    exact (TauCeti.SchemePointTopology.mem_range_chartPoint_iff_closedPoint f A i hi x₁).mp
      ⟨a₁, ha₁⟩
  obtain ⟨a₂, ha₂⟩ := hx₂
  rw [← ha₁, ← ha₂]
  congr 1
  have hker : RingHom.ker a₁.toRingHom = RingHom.ker a₂.toRingHom := by
    have hp : (TauCeti.SchemePointTopology.chartPoint f A i hi a₁).val
        (IsLocalRing.closedPoint F) =
        (TauCeti.SchemePointTopology.chartPoint f A i hi a₂).val
        (IsLocalRing.closedPoint F) := by
      rw [ha₁, ha₂, h]
    simp only [TauCeti.SchemePointTopology.chartPoint_val] at hp
    have hinj : Function.Injective i := i.isOpenEmbedding.injective
    have hp' := hinj hp
    change PrimeSpectrum.comap (CommRingCat.ofHom a₁.toRingHom).hom (IsLocalRing.closedPoint F) =
      PrimeSpectrum.comap (CommRingCat.ofHom a₂.toRingHom).hom (IsLocalRing.closedPoint F) at hp'
    have hp'' := congrArg PrimeSpectrum.asIdeal hp'
    simpa [IsLocalRing.closedPoint, Ideal.comap, RingHom.ker,
      IsLocalRing.maximalIdeal_eq_bot] using hp''
  ext r
  have hr : r - algebraMap F A (a₁ r) ∈ RingHom.ker a₁.toRingHom := by
    simp [RingHom.mem_ker]
  rw [hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
    AlgHom.commutes, sub_eq_zero] at hr
  exact hr.symm

private lemma continuous_tensorLift {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
    [Algebra F A₁] [Algebra F A₂] (h : A₁ ⊗[F] A₂) :
    Continuous (fun p : (A₁ →ₐ[F] F) × (A₂ →ₐ[F] F) ↦
      Algebra.TensorProduct.lift p.1 p.2 (fun _ _ ↦ mul_comm _ _) h) := by
  induction h using TensorProduct.inductionOn with
  | tmul x y =>
    have heq : (fun p : (A₁ →ₐ[F] F) × (A₂ →ₐ[F] F) ↦
        Algebra.TensorProduct.lift p.1 p.2 (fun _ _ ↦ mul_comm _ _) (x ⊗ₜ[F] y)) =
        fun p ↦ p.1 x * p.2 y := by
      ext p
      exact Algebra.TensorProduct.lift_tmul _ _ _ x y
    rw [heq]
    exact ((TauCeti.PointTopology.continuous_eval x).comp continuous_fst).mul
      ((TauCeti.PointTopology.continuous_eval y).comp continuous_snd)
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy

/-- The `F`-points of a separated scheme over `Spec F` form a Hausdorff space. -/
theorem t2Space_points_of_isSeparated {X : Scheme.{u}} (f : X ⟶ Spec (.of F))
    [IsSeparated f] :
    T2Space (TauCeti.SchemePointTopology.Points (R := F) f) := by
  refine ⟨fun {x₁ x₂} hne ↦ ?_⟩
  obtain ⟨A₁, i₁, hi₁, _, a₁, ha₁⟩ := TauCeti.SchemePointTopology.exists_mem_range_chartPoint f x₁
  obtain ⟨A₂, i₂, hi₂, _, a₂, ha₂⟩ := TauCeti.SchemePointTopology.exists_mem_range_chartPoint f x₂
  let T := A₁ ⊗[F] A₂
  let Z : Scheme.{u} := Spec (.of T)
  let q₁ : Z ⟶ Spec (.of A₁) :=
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)
  let q₂ : Z ⟶ Spec (.of A₂) :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := F) (A := A₁)
      (B := A₂)).toRingHom)
  have hcomm : (q₁ ≫ i₁) ≫ f = (q₂ ≫ i₂) ≫ f := by
    rw [Category.assoc, hi₁, Category.assoc, hi₂, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    exact (Algebra.TensorProduct.includeLeft (R := F) (A := A₁) (B := A₂)).commutes r |>.trans
      ((Algebra.TensorProduct.includeRight (R := F) (A := A₁) (B := A₂)).commutes r).symm
  let ψ : Z ⟶ pullback f f := pullback.lift (q₁ ≫ i₁) (q₂ ≫ i₂) hcomm
  let Δ : X ⟶ pullback f f := pullback.diagonal f
  have hcl : IsClosedImmersion (pullback.snd Δ ψ) := inferInstance
  let S : Set Z := Set.range (pullback.snd Δ ψ)
  have hSclosed : IsClosed S := hcl.isClosedEmbedding.isClosed_range
  let mkPt : (A₁ →ₐ[F] F) × (A₂ →ₐ[F] F) → (Spec (.of F) ⟶ Z) := fun p ↦
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.lift p.1 p.2 (fun _ _ ↦ mul_comm _ _)).toRingHom)
  have hmkPt_q₁ (p : (A₁ →ₐ[F] F) × (A₂ →ₐ[F] F)) :
      mkPt p ≫ q₁ ≫ i₁ = (TauCeti.SchemePointTopology.chartPoint f A₁ i₁ hi₁ p.1).val := by
    rw [TauCeti.SchemePointTopology.chartPoint_val, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext a
    exact (Algebra.TensorProduct.lift_tmul p.1 p.2 (fun _ _ ↦ mul_comm _ _) a 1).trans
      (by simp)
  have hmkPt_q₂ (p : (A₁ →ₐ[F] F) × (A₂ →ₐ[F] F)) :
      mkPt p ≫ q₂ ≫ i₂ = (TauCeti.SchemePointTopology.chartPoint f A₂ i₂ hi₂ p.2).val := by
    rw [TauCeti.SchemePointTopology.chartPoint_val, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext a
    exact (Algebra.TensorProduct.lift_tmul p.1 p.2 (fun _ _ ↦ mul_comm _ _) 1 a).trans
      (by simp)
  let pt : Spec (.of F) := IsLocalRing.closedPoint F
  have hp0_notMem : mkPt (a₁, a₂) pt ∉ S := by
    rintro ⟨w, hw⟩
    have h1 : x₁.val pt = pullback.fst Δ ψ w := by
      rw [← ha₁, ← hmkPt_q₁ (a₁, a₂)]
      have hψ1 : q₁ ≫ i₁ = ψ ≫ pullback.fst f f := (pullback.lift_fst _ _ hcomm).symm
      rw [hψ1, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← hw]
      have hfst : pullback.snd Δ ψ ≫ ψ ≫ pullback.fst f f = pullback.fst Δ ψ := by
        rw [← Category.assoc, ← pullback.condition, Category.assoc, pullback.diagonal_fst,
          Category.comp_id]
      exact congrArg (· w) hfst
    have h2 : x₂.val pt = pullback.fst Δ ψ w := by
      rw [← ha₂, ← hmkPt_q₂ (a₁, a₂)]
      have hψ2 : q₂ ≫ i₂ = ψ ≫ pullback.snd f f := (pullback.lift_snd _ _ hcomm).symm
      rw [hψ2, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← hw]
      have hsnd : pullback.snd Δ ψ ≫ ψ ≫ pullback.snd f f = pullback.fst Δ ψ := by
        rw [← Category.assoc, ← pullback.condition, Category.assoc, pullback.diagonal_snd,
          Category.comp_id]
      exact congrArg (· w) hsnd
    exact hne (eq_of_closedPoint_eq (h1.trans h2.symm))
  obtain ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, hh0, hhsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp0_notMem hSclosed.isOpen_compl
  let U₁₂ : Set ((A₁ →ₐ[F] F) × (A₂ →ₐ[F] F)) :=
    {p | Algebra.TensorProduct.lift p.1 p.2 (fun _ _ ↦ mul_comm _ _) h ≠ 0}
  have hU₁₂_open : IsOpen U₁₂ :=
    (isClosed_singleton (x := (0 : F))).isOpen_compl.preimage (continuous_tensorLift h)
  have ha₁₂ : (a₁, a₂) ∈ U₁₂ := by
    change Algebra.TensorProduct.lift a₁ a₂ (fun _ _ ↦ mul_comm _ _) h ≠ 0
    have hh0' : h ∉ (PrimeSpectrum.comap (Algebra.TensorProduct.lift a₁ a₂
        (fun _ _ ↦ mul_comm _ _)).toRingHom (IsLocalRing.closedPoint F)).asIdeal := hh0
    simpa [IsLocalRing.closedPoint, Ideal.comap, IsLocalRing.maximalIdeal_eq_bot] using hh0'
  obtain ⟨V₁, V₂, hV₁_open, hV₂_open, haV₁, haV₂, hVsub⟩ :=
    isOpen_prod_iff.mp hU₁₂_open a₁ a₂ ha₁₂
  have hemb₁ := TauCeti.SchemePointTopology.isOpenEmbedding_chartPoint (R := F) f A₁ i₁ hi₁
  have hemb₂ := TauCeti.SchemePointTopology.isOpenEmbedding_chartPoint (R := F) f A₂ i₂ hi₂
  refine ⟨TauCeti.SchemePointTopology.chartPoint f A₁ i₁ hi₁ '' V₁,
    TauCeti.SchemePointTopology.chartPoint f A₂ i₂ hi₂ '' V₂,
    hemb₁.isOpenMap V₁ hV₁_open, hemb₂.isOpenMap V₂ hV₂_open,
    ⟨a₁, haV₁, ha₁⟩, ⟨a₂, haV₂, ha₂⟩, Set.disjoint_iff.mpr ?_⟩
  rintro z ⟨⟨y₁, hy₁, hz₁⟩, ⟨y₂, hy₂, hz₂⟩⟩
  have hlift_eq : mkPt (y₁, y₂) ≫ ψ = z.val ≫ Δ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hmkPt_q₁, hz₁, Category.assoc,
        pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, hmkPt_q₂, hz₂, Category.assoc,
        pullback.diagonal_snd, Category.comp_id]
  let liftPt : Spec (.of F) ⟶ pullback Δ ψ :=
    pullback.lift z.val (mkPt (y₁, y₂)) hlift_eq.symm
  have hmemS : mkPt (y₁, y₂) pt ∈ S := by
    refine ⟨liftPt pt, ?_⟩
    exact congrArg (· pt) (pullback.lift_snd z.val (mkPt (y₁, y₂)) hlift_eq.symm)
  have hnot : h ∈ (PrimeSpectrum.comap (Algebra.TensorProduct.lift y₁ y₂
      (fun _ _ ↦ mul_comm _ _)).toRingHom (IsLocalRing.closedPoint F)).asIdeal := by
    by_contra hmem
    exact hhsub hmem hmemS
  have hy₁₂ : (y₁, y₂) ∈ U₁₂ := hVsub ⟨hy₁, hy₂⟩
  apply hy₁₂
  change Algebra.TensorProduct.lift y₁ y₂ (fun _ _ ↦ mul_comm _ _) h = 0
  simpa [IsLocalRing.closedPoint, Ideal.comap, IsLocalRing.maximalIdeal_eq_bot] using hnot

/-- Inside the points of a finite-type `F`-algebra, every point has a compact open neighbourhood
avoiding any given finite-type-distinct point (in fact any second point). -/
private lemma exists_isCompact_isOpen_mem_notMem {A : Type u} [CommRing A] [Algebra F A]
    [Algebra.FiniteType F A] (a : A →ₐ[F] F) (p : Option (A →ₐ[F] F)) (hp : ∀ b ∈ p, b ≠ a) :
    ∃ K : Set (A →ₐ[F] F), IsCompact K ∧ IsOpen K ∧ a ∈ K ∧ ∀ b ∈ p, b ∉ K := by
  obtain ⟨gset, hgset⟩ := Algebra.FiniteType.out (R := F) (A := A)
  have htop : TauCeti.normalizedNormedFieldTopology F = ‹TopologicalSpace F› :=
    TauCeti.normalizedNormedField_topology_eq F
  let nf := TauCeti.normalizedNontriviallyNormedField F
  have hultra : @IsUltrametricDist F nf.toPseudoMetricSpace.toDist :=
    TauCeti.normalizedNormedField_isUltrametricDist F
  have hproper : @ProperSpace F nf.toPseudoMetricSpace := by
    have hlc : @WeaklyLocallyCompactSpace F (TauCeti.normalizedNormedFieldTopology F) := by
      rw [htop]
      infer_instance
    exact @ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F nf hlc
  have hr : ∃ r : ℝ, 0 < r ∧ ∀ b ∈ p, ∃ g ∈ gset, r < @dist F nf.toDist (b g) (a g) := by
    cases p with
    | none => exact ⟨1, one_pos, fun _ h ↦ by cases h⟩
    | some b =>
      have hne : b ≠ a := hp b rfl
      have hex : ∃ g ∈ gset, b g ≠ a g := by
        by_contra hcon
        push Not at hcon
        apply hne
        ext x
        have hx : x ∈ Algebra.adjoin F (gset : Set A) := by rw [hgset]; exact Algebra.mem_top
        induction hx using Algebra.adjoin_induction with
        | mem g hg => exact hcon g hg
        | algebraMap r => simp
        | add _ _ _ _ hx hy => simp [hx, hy]
        | mul _ _ _ _ hx hy => simp [hx, hy]
      obtain ⟨g₀, hg₀, hbg₀⟩ := hex
      have hdpos : 0 < @dist F nf.toDist (b g₀) (a g₀) :=
        @dist_pos F nf.toMetricSpace |>.mpr hbg₀
      exact ⟨@dist F nf.toDist (b g₀) (a g₀) / 2, half_pos hdpos,
        fun b' hb' ↦ ⟨g₀, hg₀, by cases hb'; exact half_lt_self hdpos⟩⟩
  obtain ⟨r, hrpos, hrsep⟩ := hr
  let K : Set (A →ₐ[F] F) := {z | ∀ g ∈ gset, @dist F nf.toDist (z g) (a g) ≤ r}
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · let ev : (A →ₐ[F] F) → (gset → F) := fun z g ↦ z g.1
    have hemb : IsClosedEmbedding ev :=
      TauCeti.PointTopology.isClosedEmbedding_eval_generators (a := ((↑) : gset → A))
        (by simpa using hgset)
    have hbox : IsCompact (Set.pi Set.univ fun g : gset ↦
        {w : F | @dist F nf.toDist w (a g.1) ≤ r}) := by
      refine isCompact_univ_pi fun g ↦ ?_
      have hc : @IsCompact F (TauCeti.normalizedNormedFieldTopology F)
          (@Metric.closedBall F nf.toPseudoMetricSpace (a g.1) r) :=
        @isCompact_closedBall F nf.toPseudoMetricSpace hproper (a g.1) r
      rwa [htop] at hc
    have himg : ev '' K = Set.range ev ∩
        Set.pi Set.univ fun g : gset ↦ {w : F | @dist F nf.toDist w (a g.1) ≤ r} := by
      ext v
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, rfl⟩, fun g _ ↦ hz g.1 g.2⟩
      · rintro ⟨⟨z, rfl⟩, hv⟩
        exact ⟨z, fun g hg ↦ hv ⟨g, hg⟩ trivial, rfl⟩
    rw [hemb.isCompact_iff, himg]
    exact hbox.inter_left hemb.isClosed_range
  · have hball (g : A) : IsOpen {z : A →ₐ[F] F | @dist F nf.toDist (z g) (a g) ≤ r} := by
      have ho : @IsOpen F (TauCeti.normalizedNormedFieldTopology F)
          (@Metric.closedBall F nf.toPseudoMetricSpace (a g) r) :=
        @IsUltrametricDist.isOpen_closedBall F nf.toPseudoMetricSpace hultra (a g) r hrpos.ne'
      rw [htop] at ho
      exact ho.preimage (TauCeti.PointTopology.continuous_eval g)
    have hKeq : K = ⋂ g ∈ gset, {z : A →ₐ[F] F | @dist F nf.toDist (z g) (a g) ≤ r} := by
      ext z; simp [K]
    rw [hKeq]
    exact isOpen_biInter_finset fun g _ ↦ hball g
  · intro g _
    rw [@dist_self F nf.toPseudoMetricSpace]
    exact hrpos.le
  · intro b hb hbK
    obtain ⟨g₀, hg₀, hlt⟩ := hrsep b hb
    exact hlt.not_ge (hbK g₀ hg₀)

/-- The `F`-points of a separated scheme locally of finite type over `Spec F` form a totally
disconnected space. -/
theorem totallyDisconnectedSpace_points_of_isSeparated {X : Scheme.{u}} (f : X ⟶ Spec (.of F))
    [LocallyOfFiniteType f] [IsSeparated f] :
    TotallyDisconnectedSpace (TauCeti.SchemePointTopology.Points (R := F) f) := by
  have ht2 : T2Space (TauCeti.SchemePointTopology.Points (R := F) f) :=
    t2Space_points_of_isSeparated f
  refine ⟨fun s _ hs x hx y hy ↦ ?_⟩
  by_contra hne
  obtain ⟨A, i, hi, hii, hft, a, ha⟩ := exists_chartPoint_finiteType f x
  have hemb := TauCeti.SchemePointTopology.isOpenEmbedding_chartPoint (R := F) f A i hi
  classical
  let p : Option (A →ₐ[F] F) :=
    if h : y ∈ Set.range (TauCeti.SchemePointTopology.chartPoint f A i hi) then
      some h.choose
    else none
  have hp : ∀ b ∈ p, b ≠ a := by
    intro b hb heq
    dsimp [p] at hb
    split_ifs at hb with hyr
    · cases hb
      apply hne
      rw [← ha, ← hyr.choose_spec, heq]
    · cases hb
  obtain ⟨K, hKcpt, hKopen, haK, hpK⟩ := exists_isCompact_isOpen_mem_notMem a p hp
  let K' := TauCeti.SchemePointTopology.chartPoint f A i hi '' K
  have hK'_clopen : IsClopen K' :=
    ⟨(hKcpt.image hemb.continuous).isClosed, hemb.isOpenMap K hKopen⟩
  have hxK' : x ∈ K' := ⟨a, haK, ha⟩
  have hyK' : y ∉ K' := by
    rintro ⟨b, hbK, hby⟩
    have hyr : y ∈ Set.range (TauCeti.SchemePointTopology.chartPoint f A i hi) := ⟨b, hby⟩
    have hbeq : b = hyr.choose :=
      TauCeti.SchemePointTopology.chartPoint_injective f A i hi (hby.trans hyr.choose_spec.symm)
    apply hpK hyr.choose
    · simp [p, hyr]
    · exact hbeq ▸ hbK
  obtain ⟨z, _, hz1, hz2⟩ := hs K' K'ᶜ hK'_clopen.isOpen hK'_clopen.isClosed.isOpen_compl
    (fun z _ ↦ em (z ∈ K')) ⟨x, hx, hxK'⟩ ⟨y, hy, hyK'⟩
  exact hz2 hz1

end PointSpaceProperties

section SmoothPointDensity

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Every regular ring is reduced. -/
private lemma isReduced_of_isRegularRing {B : Type u} [CommRing B] [_root_.IsRegularRing B] :
    IsReduced B := by
  refine ⟨fun b ⟨n, hn⟩ ↦ ?_⟩
  by_contra hb0
  let I : Ideal B :=
    { carrier := {r : B | r * b = 0}
      zero_mem' := zero_mul b
      add_mem' := fun hx hy ↦ by dsimp at hx hy ⊢; rw [add_mul, hx, hy, add_zero]
      smul_mem' := fun c _ hx ↦ by dsimp at hx ⊢; rw [mul_assoc, hx, mul_zero] }
  have hItop : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : B) ∈ I := htop ▸ Submodule.mem_top
    exact hb0 (by simpa [I] using h1)
  obtain ⟨q, hqm, hIq⟩ := Ideal.exists_le_maximal I hItop
  have _ : q.IsPrime := hqm.isPrime
  have hdom : IsDomain (Localization.AtPrime q) := inferInstance
  have hnil : (algebraMap B (Localization.AtPrime q) b) ^ n = 0 := by
    rw [← map_pow, hn, map_zero]
  have hzero : algebraMap B (Localization.AtPrime q) b = 0 := eq_zero_of_pow_eq_zero hnil
  rw [IsLocalization.map_eq_zero_iff q.primeCompl] at hzero
  obtain ⟨⟨s, hsq⟩, hsb⟩ := hzero
  exact hsq (hIq hsb)

/-- In a Noetherian reduced ring `B`, if the localization at a prime `q` is an integral domain,
then some localization `Localization.Away g` with `g ∉ q` is an integral domain. -/
private lemma exists_notMem_isDomain_localization_away {B : Type u} [CommRing B]
    [IsNoetherianRing B] [IsReduced B] (q : Ideal B) [hq_prime : q.IsPrime]
    (hq : IsDomain (Localization.AtPrime q)) :
    ∃ g : B, g ∉ q ∧ IsDomain (Localization.Away g) := by
  classical
  obtain ⟨m, hm_min, hm_le⟩ := Ideal.exists_minimalPrimes_le (J := q) bot_le
  have hm_prime : m.IsPrime := hm_min.isPrime
  let p₀ : Ideal B := (⊥ : Ideal (Localization.AtPrime q)).under B
  have hp₀_prime : p₀.IsPrime := Ideal.IsPrime.under B (⊥ : Ideal (Localization.AtPrime q))
  change m ∈ minimalPrimes B at hm_min
  rw [minimalPrimes_eq_minimals] at hm_min
  have hm_uniq : ∀ m' ∈ minimalPrimes B, m' ≤ q → m' = m := by
    intro m' hm'_min hm'_le
    rw [minimalPrimes_eq_minimals] at hm'_min
    have hm'_prime : m'.IsPrime := hm'_min.prop
    have hp₀_le (p : Ideal B) (hp_prime : p.IsPrime) (hp_le : p ≤ q) : p₀ ≤ p := by
      intro x hx
      change algebraMap B (Localization.AtPrime q) x ∈ (⊥ : Ideal (Localization.AtPrime q)) at hx
      rw [Ideal.mem_bot, IsLocalization.map_eq_zero_iff q.primeCompl] at hx
      obtain ⟨⟨s, hsq⟩, hsx⟩ := hx
      have hsx' : s * x ∈ p := hsx ▸ p.zero_mem
      exact (hp_prime.mem_or_mem hsx').resolve_left (fun hs ↦ hsq (hp_le hs))
    have h1 : m' = p₀ :=
      hm'_min.eq_of_le hp₀_prime (hp₀_le m' hm'_prime hm'_le) |>.symm
    have h2 : m = p₀ :=
      hm_min.eq_of_le hp₀_prime (hp₀_le m hm_prime hm_le) |>.symm
    exact h1.trans h2.symm
  have hfin : (minimalPrimes B).Finite := minimalPrimes.finite_of_isNoetherianRing B
  let S : Finset (Ideal B) := hfin.toFinset.erase m
  have ha_ex (m' : {p : Ideal B // p ∈ S}) : ∃ a : B, a ∈ m'.1 ∧ a ∉ q := by
    have hm'_mem : m'.1 ∈ minimalPrimes B := hfin.mem_toFinset.mp (Finset.mem_erase.mp m'.2).2
    have hm'_ne : m'.1 ≠ m := (Finset.mem_erase.mp m'.2).1
    by_contra hcon
    push Not at hcon
    exact hm'_ne (hm_uniq m'.1 hm'_mem hcon)
  choose a ha_mem ha_nmem using ha_ex
  let g : B := ∏ m' ∈ S.attach, a m'
  have hg_nmem : g ∉ q := by
    change g ∈ (q.primeCompl : Set B)
    exact Submonoid.prod_mem q.primeCompl fun m' _ ↦ ha_nmem m'
  refine ⟨g, hg_nmem, ?_⟩
  have hred : IsReduced (Localization.Away g) := by
    refine ⟨fun x ⟨n, hn⟩ ↦ ?_⟩
    obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hsurj⟩ := IsLocalization.surj (Submonoid.powers g) x
    have hpow : (x * algebraMap B (Localization.Away g) (g ^ k)) ^ n = 0 := by
      rw [mul_pow, hn, zero_mul]
    rw [hsurj, ← map_pow] at hpow
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers g)] at hpow
    obtain ⟨⟨_, r, rfl⟩, hr⟩ := hpow
    have hnil : (g ^ r * b) ^ n = 0 := by
      rcases n with _ | n
      · exfalso
        have h10 : (1 : Localization.Away g) = 0 := by simpa using hn
        rw [← map_one (algebraMap B (Localization.Away g)),
          ← map_zero (algebraMap B (Localization.Away g)),
          IsLocalization.eq_iff_exists (Submonoid.powers g)] at h10
        obtain ⟨⟨_, m0, rfl⟩, hm0⟩ := h10
        simp only [mul_one, mul_zero] at hm0
        exact hg_nmem (hq_prime.mem_of_pow_mem m0 (hm0 ▸ q.zero_mem))
      · calc (g ^ r * b) ^ (n + 1) = (g ^ r) ^ n * (g ^ r * b ^ (n + 1)) := by ring
          _ = 0 := by rw [hr, mul_zero]
    have hgb0 : g ^ r * b = 0 := IsReduced.eq_zero _ ⟨n, hnil⟩
    have hx0 : x * algebraMap B (Localization.Away g) (g ^ (k + r)) = 0 := by
      calc x * algebraMap B (Localization.Away g) (g ^ (k + r)) =
            (x * algebraMap B _ (g ^ k)) * algebraMap B _ (g ^ r) := by
              rw [pow_add, map_mul, mul_assoc]
        _ = algebraMap B _ (b * g ^ r) := by rw [hsurj, map_mul]
        _ = 0 := by rw [mul_comm, hgb0, map_zero]
    have hunit : IsUnit (algebraMap B (Localization.Away g) (g ^ (k + r))) := by
      simpa [map_pow] using (IsLocalization.Away.algebraMap_isUnit g).pow (k + r)
    exact hunit.mul_left_eq_zero.mp hx0
  have hdisj : Disjoint (Submonoid.powers g : Set B) m := by
    rw [Ideal.disjoint_powers_iff_notMem_of_isPrime]
    exact fun hgm ↦ hg_nmem (hm_le hgm)
  have hm_map_prime : (m.map (algebraMap B (Localization.Away g))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) _ m hm_prime hdisj
  have hmap_bot : m.map (algebraMap B (Localization.Away g)) = ⊥ := by
    rw [← Ideal.zero_eq_bot, ← nilradical_eq_zero, nilradical_eq_sInf]
    refine le_antisymm (le_sInf fun P hP ↦ ?_) (sInf_le hm_map_prime)
    have hPprime : P.IsPrime := hP
    have hu_prime : (P.under B).IsPrime := Ideal.IsPrime.under B P
    obtain ⟨m', hm'_min, hm'_le⟩ := Ideal.exists_minimalPrimes_le (J := P.under B) bot_le
    have hg_not_under : g ∉ P.under B := by
      intro hgP
      have hunit : IsUnit (algebraMap B (Localization.Away g) g) :=
        IsLocalization.Away.algebraMap_isUnit g
      exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P hgP hunit)
    have hm'_eq : m' = m := by
      by_contra hne
      have hm'_S : m' ∈ S := Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr hm'_min⟩
      have hdvd : a ⟨m', hm'_S⟩ ∣ g := Finset.dvd_prod_of_mem _ (Finset.mem_attach _ ⟨m', hm'_S⟩)
      rcases hdvd with ⟨c, hc⟩
      exact hg_not_under (hm'_le (hc ▸ m'.mul_mem_right c (ha_mem ⟨m', hm'_S⟩)))
    rw [hm'_eq] at hm'_le
    exact Ideal.map_le_iff_le_comap.mpr hm'_le
  rw [hmap_bot] at hm_map_prime
  have hnt : Nontrivial (Localization.Away g) :=
    ⟨⟨1, 0, fun h10 ↦ hm_map_prime.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using h10))⟩⟩
  have hnz : NoZeroDivisors (Localization.Away g) :=
    ⟨fun hxy ↦ (hm_map_prime.mem_or_mem (Ideal.mem_bot.mpr hxy)).imp
      Ideal.mem_bot.mp Ideal.mem_bot.mp⟩
  exact NoZeroDivisors.to_isDomain _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Given a submersive presentation `P` of `B` over `F`, `B` is étale over the polynomial ring
in the complementary variables `τ = {j : κ // j ∉ Set.range P.map}`. -/
private lemma etale_mvPolynomial_of_submersivePresentation
    {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} [Finite σ] (P : Algebra.SubmersivePresentation F B κ σ) :
    let τ := {j : κ // j ∉ Set.range P.map}
    let _ : Algebra (MvPolynomial τ F) B :=
      (MvPolynomial.aeval (R := F) fun u : τ ↦ P.val u.1).toRingHom.toAlgebra
    Algebra.Etale (MvPolynomial τ F) B := by
  classical
  let τ := {j : κ // j ∉ Set.range P.map}
  let φ : MvPolynomial τ F →ₐ[F] B := MvPolynomial.aeval (R := F) fun u : τ ↦ P.val u.1
  let _ : Algebra (MvPolynomial τ F) B := φ.toRingHom.toAlgebra
  have _ : IsScalarTower F (MvPolynomial τ F) B :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let e₀ : σ ⊕ τ ≃ κ :=
    ((Equiv.ofInjective P.map P.map_inj).sumCongr (Equiv.refl τ)).trans
      (Equiv.Set.sumCompl (Set.range P.map))
  let e : MvPolynomial σ (MvPolynomial τ F) ≃ₐ[F] P.Ring :=
    (MvPolynomial.sumAlgEquiv F σ τ).symm.trans (MvPolynomial.renameEquiv F e₀)
  have he_C_X (u : τ) : e (MvPolynomial.C (MvPolynomial.X u)) = MvPolynomial.X u.1 := by
    rw [AlgEquiv.trans_apply, MvPolynomial.sumAlgEquiv_symm_C_X, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_X]
    rfl
  have H : (MvPolynomial.aeval (R := MvPolynomial τ F) fun s : σ ↦
        algebraMap P.Ring B (e (MvPolynomial.X s))).toRingHom =
      (algebraMap P.Ring B).comp e.toRingHom := by
    ext x
    · simp [e, IsScalarTower.algebraMap_eq F (MvPolynomial τ F) B]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
      change algebraMap (MvPolynomial τ F) B (MvPolynomial.X x) =
        algebraMap P.Ring B (e (MvPolynomial.C (MvPolynomial.X x)))
      rw [he_C_X]
      change φ (MvPolynomial.X x) = algebraMap P.Ring B (MvPolynomial.X x.1)
      simp [φ, Algebra.Generators.algebraMap_eq]
    · simp
  let P' : Algebra.PreSubmersivePresentation (MvPolynomial τ F) B σ σ :=
    { toGenerators := Algebra.Generators.ofSurjective
        (fun s ↦ algebraMap P.Ring B (e (MvPolynomial.X s))) (by
          convert P.algebraMap_surjective.comp e.surjective
          exact congrArg DFunLike.coe H)
      relation := e.symm ∘ P.relation
      span_range_relation_eq_ker := by
        rw [Set.range_comp, ← AlgEquiv.coe_toRingEquiv e.symm, AlgEquiv.symm_toRingEquiv,
          ← Ideal.map_span, P.span_range_relation_eq_ker, Ideal.map_symm]
        exact (congrArg RingHom.ker H).symm
      map := id
      map_inj := Function.injective_id }
  let P'' : Algebra.SubmersivePresentation (MvPolynomial τ F) B σ σ :=
    { toPreSubmersivePresentation := P'
      jacobian_isUnit := by
        cases nonempty_fintype σ
        convert P.jacobian_isUnit using 1
        rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
          Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
          RingHom.map_det, RingHom.map_det]
        congr 1
        ext s j
        trans algebraMap P.Ring B (e ((e.symm (P.relation j)).pderiv s))
        · simp only [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, P',
            Algebra.Generators.ofSurjective, RingHom.mapMatrix_apply, Matrix.map_apply]
          change (MvPolynomial.aeval (R := MvPolynomial τ F) fun s ↦
              algebraMap P.Ring B (e (MvPolynomial.X s))).toRingHom
            ((e.symm (P.relation j)).pderiv s) =
            ((algebraMap P.Ring B).comp e.toRingHom) ((e.symm (P.relation j)).pderiv s)
          exact congrArg (fun f : _ →+* B ↦ f _) H
        · suffices hpd : e ((e.symm (P.relation j)).pderiv s) =
              (P.relation j).pderiv (P.map s) by
            simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, hpd,
              Algebra.Generators.algebraMap_eq]
          have hmap : e₀ (Sum.inl s) = P.map s := rfl
          have hsum (q : MvPolynomial (σ ⊕ τ) F) :
              (MvPolynomial.sumAlgEquiv F σ τ).symm
                ((MvPolynomial.sumAlgEquiv F σ τ q).pderiv s) =
              q.pderiv (Sum.inl s) := by
            rw [MvPolynomial.pderiv_sumAlgEquiv, AlgEquiv.symm_apply_apply]
          simp only [e, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
            AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm]
          rw [hsum]
          have hr : (MvPolynomial.renameEquiv F e₀).symm (P.relation j) =
              MvPolynomial.rename e₀.symm (P.relation j) := rfl
          have hmap' : Sum.inl s = e₀.symm (P.map s) := by
            rw [← hmap, Equiv.symm_apply_apply]
          rw [hr, hmap', MvPolynomial.pderiv_rename e₀.symm.injective, MvPolynomial.rename_rename,
            Equiv.self_comp_symm, MvPolynomial.rename_id]
          rfl }
  exact Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mpr
    ⟨σ, σ, inferInstance, inferInstance, P'', by simp [Algebra.Presentation.dimension]⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- For any nonzero element `f₀` of an integral domain `B` étale over `R₀ = MvPolynomial τ F`,
there exists a nonzero `c₀ : MvPolynomial τ F` whose image in `B` is divisible by `f₀`. -/
private lemma exists_aeval_mul_eq_zero_of_etale_domain
    {B : Type u} [CommRing B] [IsDomain B] [Algebra F B]
    {τ : Type} (v : τ → B)
    (het : let _ : Algebra (MvPolynomial τ F) B :=
        (MvPolynomial.aeval (R := F) v).toRingHom.toAlgebra
      Algebra.Etale (MvPolynomial τ F) B)
    {f₀ : B} (hf₀ : f₀ ≠ 0) :
    ∃ c₀ : MvPolynomial τ F, c₀ ≠ 0 ∧ ∃ b : B, MvPolynomial.aeval (R := F) v c₀ = f₀ * b := by
  classical
  let R₀ := MvPolynomial τ F
  let φ : R₀ →ₐ[F] B := MvPolynomial.aeval (R := F) v
  let _ : Algebra R₀ B := φ.toRingHom.toAlgebra
  have _ : Algebra.Etale R₀ B := het
  have _ : Module.Flat R₀ B := inferInstance
  have hφ_inj : Function.Injective (algebraMap R₀ B) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hr0
    have hmul_inj : Function.Injective (LinearMap.mul R₀ R₀ r) :=
      fun x y hxy ↦ mul_left_cancel₀ hr0 (by simpa using hxy)
    have hlten := Module.Flat.lTensor_preserves_injective_linearMap (M := B) (LinearMap.mul R₀ R₀ r)
      hmul_inj
    have heq0 : (LinearMap.mul R₀ R₀ r).lTensor B ((1 : B) ⊗ₜ[R₀] (1 : R₀)) =
        (LinearMap.mul R₀ R₀ r).lTensor B 0 := by
      simp only [map_zero, LinearMap.lTensor_tmul, LinearMap.mul_apply', mul_one]
      calc (1 : B) ⊗ₜ[R₀] r = (1 : B) ⊗ₜ[R₀] (r • (1 : R₀)) := by simp
        _ = (r • (1 : B)) ⊗ₜ[R₀] (1 : R₀) := (TensorProduct.smul_tmul r (1 : B) (1 : R₀)).symm
        _ = 0 := by rw [Algebra.smul_def, mul_one, hr, TensorProduct.zero_tmul]
    have h10 := congrArg (TensorProduct.rid R₀ B) (hlten heq0)
    simp only [map_zero, TensorProduct.rid_tmul, one_smul] at h10
    exact one_ne_zero h10
  let K := FractionRing R₀
  have _ : Algebra.Etale K (K ⊗[R₀] B) := inferInstance
  have hfin : Module.Finite K (K ⊗[R₀] B) :=
    Algebra.FormallyUnramified.finite_of_free K (K ⊗[R₀] B)
  have _ : Algebra.IsIntegral K (K ⊗[R₀] B) := Algebra.IsIntegral.of_finite K (K ⊗[R₀] B)
  have hint : IsIntegral K ((1 : K) ⊗ₜ[R₀] f₀) :=
    Algebra.IsIntegral.isIntegral ((1 : K) ⊗ₜ[R₀] f₀)
  obtain ⟨p, hp_monic, hp_eval⟩ := hint
  let s : Finset ℕ := Finset.range (p.natDegree + 1)
  obtain ⟨d, hd_int⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R₀) s
    (fun k ↦ p.coeff k)
  let q : Polynomial R₀ := ∑ k ∈ s.attach, Polynomial.monomial k.1 (hd_int k.1 k.2).choose
  have hq_map : q.map (algebraMap R₀ K) = Polynomial.C (algebraMap R₀ K (d : R₀)) * p := by
    ext k
    simp only [q, Polynomial.coeff_map, Polynomial.coeff_C_mul]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hk : k ∈ s
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · rw [Finsupp.single_eq_same, ← Algebra.smul_def]
        exact (hd_int k hk).choose_spec
      · rintro ⟨j, hj⟩ _ hne
        have hjk : j ≠ k := fun h ↦ hne (Subtype.ext h)
        simp [hjk]
      · intro hmem
        exact (hmem (Finset.mem_attach _ ⟨k, hk⟩)).elim
    · rw [Finset.sum_eq_zero]
      · have hgt : p.natDegree < k := by simpa [s, Finset.mem_range, not_lt] using hk
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      · rintro ⟨j, hj⟩ _
        have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
        simp [hjk]
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hmp : Polynomial.C (algebraMap R₀ K (d : R₀)) * p = 0 := by
      rw [← hq_map, hq0, Polynomial.map_zero]
    have hd0 : algebraMap R₀ K (d : R₀) ≠ 0 := by
      rw [map_ne_zero_iff _ (IsFractionRing.injective R₀ K)]
      exact nonZeroDivisors.ne_zero d.2
    have hC0 : Polynomial.C (algebraMap R₀ K (d : R₀)) ≠ 0 := by simp [hd0]
    rcases mul_eq_zero.mp hmp with hC | hp0
    · exact hC0 hC
    · exact hp_monic.ne_zero hp0
  have hq_eval : Polynomial.aeval f₀ q = 0 := by
    let incR : B →ₗ[R₀] (K ⊗[R₀] B) :=
      { toFun := fun b ↦ (1 : K) ⊗ₜ[R₀] b
        map_add' := fun b₁ b₂ ↦ TensorProduct.tmul_add _ _ _
        map_smul' := fun r b ↦ by
          simp only [RingHom.id_apply]
          rw [TensorProduct.tmul_smul] }
    have hinc_inj : Function.Injective incR := by
      let r1 : (R₀ ⊗[R₀] B) ≃ₗ[R₀] B := TensorProduct.lid R₀ B
      have hflat := Module.Flat.rTensor_preserves_injective_linearMap (M := B)
        (Algebra.linearMap R₀ K) (IsFractionRing.injective R₀ K)
      intro b₁ b₂ hb
      have h1 : (Algebra.linearMap R₀ K).rTensor B (1 ⊗ₜ[R₀] b₁) =
          (Algebra.linearMap R₀ K).rTensor B (1 ⊗ₜ[R₀] b₂) := by
        simpa [incR] using hb
      have h2 := hflat h1
      simpa [r1] using congrArg r1 h2
    apply hinc_inj
    have hleft : incR (Polynomial.aeval f₀ q) =
        Algebra.TensorProduct.includeRight (R := R₀) (A := K) (B := B)
          (Polynomial.aeval f₀ q) := rfl
    have hright : incR 0 = (0 : K ⊗[R₀] B) := by simp [incR]
    rw [hleft, hright, Polynomial.aeval_def]
    change (Algebra.TensorProduct.includeRight (R := R₀) (A := K) (B := B)).toRingHom
      (Polynomial.eval₂ (algebraMap R₀ B) f₀ q) = 0
    rw [Polynomial.hom_eval₂]
    have hmap_comp :
        (Algebra.TensorProduct.includeRight (R := R₀) (A := K) (B := B)).toRingHom.comp
          (algebraMap R₀ B) = (algebraMap K (K ⊗[R₀] B)).comp (algebraMap R₀ K) :=
      RingHom.ext fun r ↦ by simp [Algebra.TensorProduct.algebraMap_apply]
    rw [hmap_comp, ← Polynomial.eval₂_map, hq_map, Polynomial.eval₂_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
      hp_eval, mul_zero]
  have hdesc : ∀ (n : ℕ) (g : Polynomial R₀), g.natDegree ≤ n → g ≠ 0 →
      Polynomial.aeval f₀ g = 0 →
      ∃ c₀ : R₀, c₀ ≠ 0 ∧ ∃ b : B, φ c₀ = f₀ * b := by
    intro n
    induction n with
    | zero =>
      intro g hdeg hg0 hgeval
      have h0 : g.coeff 0 ≠ 0 := by
        intro hc
        apply hg0
        rw [Polynomial.eq_C_of_natDegree_le_zero hdeg, hc, map_zero]
      refine ⟨g.coeff 0, h0, 0, ?_⟩
      rw [Polynomial.eq_C_of_natDegree_le_zero hdeg, Polynomial.aeval_C] at hgeval
      rw [mul_zero]
      exact hgeval
    | succ n ih =>
      intro g hdeg hg0 hgeval
      by_cases hc0 : g.coeff 0 = 0
      · have hdiv : g = Polynomial.X * g.divX := by
          simpa [hc0] using (Polynomial.X_mul_divX_add g).symm
        have hdiv0 : g.divX ≠ 0 := by
          intro hd0
          apply hg0
          rw [hdiv, hd0, mul_zero]
        have hdeg' : g.divX.natDegree ≤ n := by
          have hmul : g.natDegree = g.divX.natDegree + 1 := by
            conv_lhs => rw [hdiv]
            exact Polynomial.natDegree_X_mul hdiv0
          omega
        have hev' : Polynomial.aeval f₀ g.divX = 0 := by
          rw [hdiv, map_mul, Polynomial.aeval_X] at hgeval
          exact (mul_eq_zero.mp hgeval).resolve_left hf₀
        exact ih g.divX hdeg' hdiv0 hev'
      · refine ⟨g.coeff 0, hc0, -Polynomial.aeval f₀ g.divX, ?_⟩
        have hsplit : Polynomial.C (g.coeff 0) + Polynomial.X * g.divX = g := by
          rw [add_comm]
          exact Polynomial.X_mul_divX_add g
        have hev := congrArg (Polynomial.aeval f₀) hsplit
        rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hgeval] at hev
        change algebraMap R₀ B (g.coeff 0) + f₀ * Polynomial.aeval f₀ g.divX = 0 at hev
        calc φ (g.coeff 0) = algebraMap R₀ B (g.coeff 0) := rfl
          _ = -(f₀ * Polynomial.aeval f₀ g.divX) := eq_neg_of_add_eq_zero_left hev
          _ = f₀ * (-Polynomial.aeval f₀ g.divX) := by ring
  exact hdesc q.natDegree q le_rfl hq_ne hq_eval

/-- **Density of smooth rational points** (`prop:density` of Ardakov–Schneider): if `f : X ⟶ Spec F`
is smooth over a nonarchimedean local field `F`, then every Zariski-dense open subset `Y` of `X`
has a dense set of `F`-points in the valuation topology on `Points (R := F) f`. -/
theorem dense_points_of_smooth_of_dense_opens
    {X : Scheme.{u}} (f : X ⟶ Spec (.of F)) [Smooth f]
    (Y : X.Opens) (hY : Dense (Y : Set X)) :
    Dense {x : TauCeti.SchemePointTopology.Points (R := F) f |
      x.val (IsLocalRing.closedPoint F) ∈ Y} := by
  classical
  rw [dense_iff_inter_open]
  intro W hWopen ⟨x, hxW⟩
  let p : X := x.val (IsLocalRing.closedPoint F)
  obtain ⟨U, hU, V, hV, hpV, e, hsm⟩ :=
    (Smooth.iff_forall_exists_isStandardSmooth f).mp ‹_› p
  have hU_top : U = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hfp : f p ∈ U := e hpV
    have hsub : Subsingleton (Spec (.of F)) := inferInstance
    rwa [hsub.elim z (f p)]
  subst hU_top
  let B₀ := Γ(X, V)
  let α₀ : F →+* B₀ := ((Scheme.ΓSpecIso (.of F)).inv ≫ f.appLE ⊤ V e).hom
  let _ : Algebra F B₀ := α₀.toAlgebra
  have hsm_alg : Algebra.IsStandardSmooth F B₀ := by
    change α₀.IsStandardSmooth
    exact hsm.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv
      (Scheme.ΓSpecIso (.of F)).symm.commRingCatIsoToRingEquiv).isStandardSmooth
  have _ : Algebra.Smooth F B₀ := inferInstance
  have _ : _root_.IsRegularRing B₀ := TauCeti.IsRegularRing.of_smooth (R := F) (S := B₀)
  have _ : IsNoetherianRing B₀ := Algebra.FiniteType.isNoetherianRing F B₀
  have _ : IsReduced B₀ := isReduced_of_isRegularRing
  let i₀ : Spec (.of B₀) ⟶ X := hV.fromSpec
  have hi₀ : i₀ ≫ f = Spec.algebraMap F B₀ := by
    have hspec := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec (.of F))) hV e
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at hspec
    exact hspec.symm
  have hx_range : x ∈ Set.range (TauCeti.SchemePointTopology.chartPoint f
      (CommAlgCat.of F B₀) i₀ hi₀) := by
    rw [TauCeti.SchemePointTopology.mem_range_chartPoint_iff_closedPoint]
    simpa [i₀, hV.range_fromSpec] using hpV
  obtain ⟨x₀, hx₀⟩ := hx_range
  let q : Ideal B₀ := RingHom.ker x₀.toRingHom
  have hq_prime : q.IsPrime := by
    have : IsDomain (B₀ ⧸ q) := (RingHom.kerLift_injective x₀.toRingHom).isDomain _
    exact (Ideal.Quotient.isDomain_iff_prime q).mp this
  have _ : IsRegularLocalRing (Localization.AtPrime q) := inferInstance
  have hq_dom : IsDomain (Localization.AtPrime q) := inferInstance
  obtain ⟨g, hgq, hdom⟩ := exists_notMem_isDomain_localization_away q hq_dom
  let B := Localization.Away g
  have _ : Algebra.IsStandardSmooth B₀ B := Algebra.IsStandardSmooth.localization_away g
  have hsm_B : Algebra.IsStandardSmooth F B := Algebra.IsStandardSmooth.trans F B₀ B
  let j : Spec (.of B) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap B₀ B)) ≫ i₀
  have hj_open : IsOpenImmersion j := by
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₀ B))) :=
      AlgebraicGeometry.IsOpenImmersion.of_isLocalization g
    infer_instance
  have hj : j ≫ f = Spec.algebraMap F B := by
    rw [Category.assoc, hi₀, ← Spec.map_comp]
    rfl
  have hgx₀ : IsUnit (x₀ g) :=
    Ne.isUnit (fun h0 ↦ hgq (by simpa [q, RingHom.mem_ker] using h0))
  let x₀' : B →ₐ[F] F :=
    IsLocalization.liftAlgHom (M := Submonoid.powers g) (S := B) (f := x₀) (by
      rintro ⟨_, n, rfl⟩
      simpa using hgx₀.pow n)
  have hx₀' : TauCeti.SchemePointTopology.chartPoint f (CommAlgCat.of F B) j hj x₀' = x := by
    rw [← hx₀]
    apply Subtype.ext
    rw [TauCeti.SchemePointTopology.chartPoint_val, TauCeti.SchemePointTopology.chartPoint_val,
      ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext b
    exact IsLocalization.lift_eq _ b
  have hjY_ne : (j ⁻¹ᵁ Y : Set (Spec (.of B))).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hdisj : Disjoint (Y : Set X) (Set.range j) := by
      rw [Set.disjoint_left]
      rintro _ hy ⟨z, rfl⟩
      have hz : z ∈ (j ⁻¹ᵁ Y : Set (Spec (.of B))) := hy
      rw [hne] at hz
      exact hz
    have hrange_ne : (Set.range j).Nonempty := by
      refine ⟨x.val (IsLocalRing.closedPoint F), ?_⟩
      rw [← hx₀', TauCeti.SchemePointTopology.chartPoint_val]
      exact ⟨_, rfl⟩
    have hrange_open : IsOpen (Set.range j) := j.isOpenEmbedding.isOpen_range
    obtain ⟨w, hw⟩ := hY.inter_open_nonempty _ hrange_open hrange_ne
    exact hdisj.notMem_of_mem_left hw.2 hw.1
  obtain ⟨zY, hzY⟩ := hjY_ne
  obtain ⟨_, ⟨_, ⟨f₀, rfl⟩, rfl⟩, hzf₀, hf₀_sub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hzY (j ⁻¹ᵁ Y).isOpen
  have hf₀_ne : f₀ ≠ 0 := by
    intro hf0
    have hz' : zY ∈ PrimeSpectrum.basicOpen f₀ := hzf₀
    rw [hf0, PrimeSpectrum.basicOpen_zero] at hz'
    exact hz'
  obtain ⟨κ, σ, _, _, ⟨P⟩⟩ := hsm_B.out
  let τ := {k : κ // k ∉ Set.range P.map}
  have het : let _ : Algebra (MvPolynomial τ F) B :=
      (MvPolynomial.aeval (R := F) fun u : τ ↦ P.val u.1).toRingHom.toAlgebra
      Algebra.Etale (MvPolynomial τ F) B :=
    etale_mvPolynomial_of_submersivePresentation P
  obtain ⟨c₀, hc₀_ne, b_mul, hc₀_eq⟩ :=
    exists_aeval_mul_eq_zero_of_etale_domain (fun u : τ ↦ P.val u.1) het hf₀_ne
  have htop : TauCeti.normalizedNormedFieldTopology F = ‹TopologicalSpace F› :=
    TauCeti.normalizedNormedField_topology_eq F
  let nf := TauCeti.normalizedNontriviallyNormedField F
  have hcomp : @CompleteSpace F nf.toUniformSpace := TauCeti.normalizedNormedField_completeSpace F
  let hemb := TauCeti.SchemePointTopology.isOpenEmbedding_chartPoint (R := F) f
    (CommAlgCat.of F B) j hj
  let W' : Set (B →ₐ[F] F) :=
    TauCeti.SchemePointTopology.chartPoint f (CommAlgCat.of F B) j hj ⁻¹' W
  have hW'_open : IsOpen W' := hWopen.preimage hemb.continuous
  have hx₀'_W' : x₀' ∈ W' := by
    change TauCeti.SchemePointTopology.chartPoint f (CommAlgCat.of F B) j hj x₀' ∈ W
    rw [hx₀']
    exact hxW
  have hW'_open_nf : @IsOpen (B →ₐ[F] F)
      (@TauCeti.PointTopology.topology F B F _ _ _ _ _ nf.toUniformSpace.toTopologicalSpace)
      W' := by
    convert hW'_open
    exact htop
  obtain ⟨y', hy'W', hy'c0⟩ := @exists_chart_lift_in_open F nf hcomp B _ _ κ σ _ _ P x₀'
    W' hW'_open_nf hx₀'_W' c₀ hc₀_ne
  have hy'f₀ : y' f₀ ≠ 0 := by
    intro hf0_zero
    apply hy'c0
    rw [hc₀_eq, map_mul, hf0_zero, zero_mul]
  refine ⟨TauCeti.SchemePointTopology.chartPoint f (CommAlgCat.of F B) j hj y', hy'W', ?_⟩
  have hmem_basic : PrimeSpectrum.comap y'.toRingHom (IsLocalRing.closedPoint F) ∈
      PrimeSpectrum.basicOpen f₀ := by
    rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    change (y' : B →+* F) f₀ ∉ IsLocalRing.maximalIdeal F
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    exact hy'f₀
  have hmem_pre := hf₀_sub hmem_basic
  dsimp only [Set.mem_ofPred_eq]
  rw [TauCeti.SchemePointTopology.chartPoint_val]
  change j (Spec.map (CommRingCat.ofHom y'.toRingHom) (IsLocalRing.closedPoint F)) ∈ Y
  exact hmem_pre

/-- Equivalent `TauCeti.SchemePointTopology.map` form of `dense_points_of_smooth_of_dense_opens`. -/
theorem dense_range_map_of_smooth_of_dense
    {X : Scheme.{u}} (f : X ⟶ Spec (.of F)) [Smooth f]
    (Y : X.Opens) (hY : Dense (Y : Set X)) :
    Dense (Set.range (TauCeti.SchemePointTopology.map (R := F) Y.ι (rfl : Y.ι ≫ f = Y.ι ≫ f))) := by
  have hset : Set.range (TauCeti.SchemePointTopology.map (R := F) Y.ι
      (rfl : Y.ι ≫ f = Y.ι ≫ f)) =
      {x : TauCeti.SchemePointTopology.Points (R := F) f |
        x.val (IsLocalRing.closedPoint F) ∈ Y} := by
    ext x
    simpa using TauCeti.SchemePointTopology.mem_range_map_iff_closedPoint Y.ι rfl x
  rw [hset]
  exact dense_points_of_smooth_of_dense_opens f Y hY

end SmoothPointDensity

end Papers.arxiv_2105_06128
