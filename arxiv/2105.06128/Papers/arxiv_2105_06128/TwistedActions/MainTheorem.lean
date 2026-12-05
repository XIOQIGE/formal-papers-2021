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

public import Papers.arxiv_2105_06128.BernsteinCenter.CenterAction
public import Papers.arxiv_2105_06128.TwistedActions.Bridge
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map

import TauCeti.Topology.Algebra.Group.Profinite.Basic
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic

/-!
# The Main Bernstein Center Isomorphism in Natural Characteristic

This module completes Section 6 (part 1) and Section 1 (Introduction) of Ardakov and Schneider,
*The Bernstein center in natural characteristic* (`arXiv:2105.06128`), establishing the
`k[[Z(U)]]$-equivariance of `Res^U_{Z(U)}`, the commutative diagram `lem:DiagComm`, the
bi-equivariant endomorphism isomorphism `prop:Main`, the main Bernstein center isomorphism
`k̂[Z(G)] ≃ₐ[k] 𝔷(G)` (`thm:Main`, `thm:MainIntro`), and the central comparison isomorphism
`𝔷(Z(G)) ≃ₐ[k] 𝔷(G)` (`cor:Main`, Intro Corollary), all proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.06128».resClosedSubgroup_completedGroupAlgebraLeftAct`: `k[[H]]`-linearity of
  restriction `C^∞(K, k) →ₗ[k] C^∞(H, k)` to a closed subgroup `H ≤ K`.
* `Papers.«arxiv-2105.06128».resIndPsi`, `Papers.«arxiv-2105.06128».resIndPsi_apply`,
  `Papers.«arxiv-2105.06128».resIndPsi_frobIota`, `Papers.«arxiv-2105.06128».resIndPsi_phiInd`:
  the restriction morphism `ψ : ind_{U_ℓ}^{G_ℓ}(C^∞(U, k)) →ₗ[k] ind_{Z(U)_ℓ}^{Z_ℓ}(C^∞(Z(U), k))`
  making diagram `f:ResFI` commute and commuting with `k̂[Z(G)]`.
* `Papers.«arxiv-2105.06128».omegaUProj_phiIndBiAlgHom_eq_omegaZProj_phiIndZAlgEquiv`:
  commutativity of diagram `f:GtoZ` (`lem:DiagComm`).
* `Papers.«arxiv-2105.06128».phiIndBiAlgEquiv`, `Papers.«arxiv-2105.06128».phiBiRegularAlgEquiv`:
  isomorphism `Φ_C : k̂[Z(G)] ≃ₐ[k] End_{Mod(G × G)}(C)` (`prop:Main`).
* `Papers.«arxiv-2105.06128».phiAlgEquiv`: main isomorphism `Φ : k̂[Z(G)] ≃ₐ[k] 𝔷(G)`
  (`thm:Main`, `thm:MainIntro`).
* `Papers.«arxiv-2105.06128».centerToBernsteinCenterAlgEquiv`: central Bernstein center
  isomorphism `𝔷(Z(G)) ≃ₐ[k] 𝔷(G)` (`cor:Main`).

## Source correspondence

* `main.tex`:
  * Section 1: `phiAlgEquiv` (`thm:MainIntro`), `centerToBernsteinCenterAlgEquiv` (Intro
    Corollary).
  * Section 6: `resIndPsi` (`f:ResFI`, `f:ResRes`),
    `omegaUProj_phiIndBiAlgHom_eq_omegaZProj_phiIndZAlgEquiv` (`lem:DiagComm`),
    `phiIndBiAlgEquiv` / `phiBiRegularAlgEquiv` (`prop:Main`), `phiAlgEquiv` (`thm:Main`),
    `centerToBernsteinCenterAlgEquiv` (`cor:Main`).

-/

public section

open CategoryTheory
open scoped Pointwise Topology

universe u v w

namespace Papers.arxiv_2105_06128

/-! ### 1. Restriction Equivariance for `k[[H]]` and Congruence for `C^∞(K, k)` -/

section ProfiniteRestrictionAndCongr

private lemma resClosedSubgroup_completedGroupAlgebraLeftAct_of_mem_span
    {k : Type u} [CommRing k] {K : Type v} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [TotallyDisconnectedSpace K]
    (H : Subgroup K) (hH : IsClosed (H : Set K)) [CompactSpace H]
    (f : SmoothCompactlySupported K k) {μ₀ : TauCeti.completedGroupAlgebra k H}
    (hμ₀ : μ₀ ∈ Submodule.span k (Set.range (TauCeti.completedGroupAlgebra.of k H))) :
    resClosedSubgroup k H hH
        (completedGroupAlgebraLeftAct k K
          (TauCeti.completedGroupAlgebra.map k H.subtype continuous_subtype_val μ₀) f) =
      completedGroupAlgebraLeftAct k H μ₀ (resClosedSubgroup k H hH f) := by
  induction hμ₀ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    have hmap :
        TauCeti.completedGroupAlgebra.map k H.subtype continuous_subtype_val
            (TauCeti.completedGroupAlgebra.of k H h) =
          TauCeti.completedGroupAlgebra.of k K (h : K) :=
      TauCeti.completedGroupAlgebra.map_of k H.subtype
        (continuous_subtype_val : Continuous H.subtype) h
    rw [hmap, completedGroupAlgebraLeftAct_of, completedGroupAlgebraLeftAct_of]
    refine SmoothCompactlySupported.ext fun y ↦ ?_
    rw [resClosedSubgroup_apply, leftRegularRep_apply, leftRegularRep_apply,
      resClosedSubgroup_apply]
    rfl
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul c x _ hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- Restriction `Res^K_H : C^∞(K, k) →ₗ[k] C^∞(H, k)` to a closed subgroup `H ≤ K` of a
profinite group `K` is `k[[H]]`-equivariant. -/
theorem resClosedSubgroup_completedGroupAlgebraLeftAct
    {k : Type u} [CommRing k] {K : Type v} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [TotallyDisconnectedSpace K]
    (H : Subgroup K) (hH : IsClosed (H : Set K)) [CompactSpace H]
    (μ : TauCeti.completedGroupAlgebra k H) (f : SmoothCompactlySupported K k) :
    resClosedSubgroup k H hH
        (completedGroupAlgebraLeftAct k K
          (TauCeti.completedGroupAlgebra.map k H.subtype continuous_subtype_val μ) f) =
      completedGroupAlgebraLeftAct k H μ (resClosedSubgroup k H hH f) := by
  let ι : H →* K := H.subtype
  have hι : Continuous ι := continuous_subtype_val
  obtain ⟨Nsub, hNnorm, hNopen, _, hfix⟩ :=
    Representation.IsSmooth.exists_open_normal_fixing_span_orbit
      (isSmooth_leftRegularRep (k := k) (G := K)) f
  let N : OpenNormalSubgroup K := { toSubgroup := Nsub, isOpen' := hNopen, isNormal' := hNnorm }
  let HN : OpenNormalSubgroup H := N.comap ι hι
  have hfN : ∀ n : N, leftRegularRep k K n f = f := fun n ↦
    hfix n.1 n.2 f (Submodule.subset_span ⟨1, by simp⟩)
  have hresN : ∀ n : HN,
      leftRegularRep k H n (resClosedSubgroup k H hH f) = resClosedSubgroup k H hH f := fun n ↦
    SmoothCompactlySupported.ext fun y ↦ by
      have hfn := congrArg (fun φ : SmoothCompactlySupported K k ↦ φ (y : K)) (hfN ⟨n.1.1, n.2⟩)
      simpa [leftRegularRep_apply, resClosedSubgroup_apply] using hfn
  obtain ⟨μ₀, hμ₀_span, hμ₀_proj⟩ :=
    TauCeti.completedGroupAlgebra.exists_mem_span_range_of_proj_eq (R := k) (Γ := H) μ HN
  have hproj_map :
      TauCeti.completedGroupAlgebra.proj k K N (TauCeti.completedGroupAlgebra.map k ι hι μ₀) =
        TauCeti.completedGroupAlgebra.proj k K N (TauCeti.completedGroupAlgebra.map k ι hι μ) := by
    rw [TauCeti.completedGroupAlgebra.proj_map, TauCeti.completedGroupAlgebra.proj_map, hμ₀_proj]
  change resClosedSubgroup k H hH
      (completedGroupAlgebraLeftAct k K (TauCeti.completedGroupAlgebra.map k ι hι μ) f) =
    completedGroupAlgebraLeftAct k H μ (resClosedSubgroup k H hH f)
  rw [← completedGroupAlgebraLeftAct_eq_of_proj_eq k K N hfN hproj_map,
    ← completedGroupAlgebraLeftAct_eq_of_proj_eq k H HN hresN hμ₀_proj]
  exact resClosedSubgroup_completedGroupAlgebraLeftAct_of_mem_span H hH f hμ₀_span

/-- Transport `SmoothCompactlySupported K₂ k ≃ₗ[k] SmoothCompactlySupported K₁ k` along a
homeomorphism `e : K₁ ≃ₜ K₂` when `K₁`, `K₂` are compact. -/
def smoothCompactlySupportedDomCongr (k : Type u) [CommRing k] {K₁ K₂ : Type*}
    [TopologicalSpace K₁] [TopologicalSpace K₂] [CompactSpace K₁] [CompactSpace K₂]
    (e : K₁ ≃ₜ K₂) :
    SmoothCompactlySupported K₂ k ≃ₗ[k] SmoothCompactlySupported K₁ k where
  toFun f :=
    { toFun := f ∘ e
      isLocallyConstant' := f.isLocallyConstant.comp_continuous e.continuous
      hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
  invFun g :=
    { toFun := g ∘ e.symm
      isLocallyConstant' := g.isLocallyConstant.comp_continuous e.symm.continuous
      hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
  left_inv _ := SmoothCompactlySupported.ext fun y ↦ by simp
  right_inv _ := SmoothCompactlySupported.ext fun x ↦ by simp
  map_add' _ _ := SmoothCompactlySupported.ext fun _ ↦ rfl
  map_smul' _ _ := SmoothCompactlySupported.ext fun _ ↦ rfl

@[simp] theorem smoothCompactlySupportedDomCongr_apply {k : Type u} [CommRing k] {K₁ K₂ : Type*}
    [TopologicalSpace K₁] [TopologicalSpace K₂] [CompactSpace K₁] [CompactSpace K₂]
    (e : K₁ ≃ₜ K₂) (f : SmoothCompactlySupported K₂ k) (x : K₁) :
    smoothCompactlySupportedDomCongr k e f x = f (e x) := (rfl)

private lemma smoothCompactlySupportedDomCongr_completedGroupAlgebraLeftAct_of_mem_span
    {k : Type u} [CommRing k] {K₁ K₂ : Type*} [Group K₁] [TopologicalSpace K₁]
    [IsTopologicalGroup K₁] [CompactSpace K₁] [TotallyDisconnectedSpace K₁]
    [Group K₂] [TopologicalSpace K₂] [IsTopologicalGroup K₂] [CompactSpace K₂]
    [TotallyDisconnectedSpace K₂] (e : K₁ ≃ₜ* K₂) (f : SmoothCompactlySupported K₂ k)
    {μ₀ : TauCeti.completedGroupAlgebra k K₂}
    (hμ₀ : μ₀ ∈ Submodule.span k (Set.range (TauCeti.completedGroupAlgebra.of k K₂))) :
    smoothCompactlySupportedDomCongr k e.toHomeomorph (completedGroupAlgebraLeftAct k K₂ μ₀ f) =
      completedGroupAlgebraLeftAct k K₁ (TauCeti.completedGroupAlgebra.domCongr k e.symm μ₀)
        (smoothCompactlySupportedDomCongr k e.toHomeomorph f) := by
  induction hμ₀ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    rw [TauCeti.completedGroupAlgebra.domCongr_of, completedGroupAlgebraLeftAct_of,
      completedGroupAlgebraLeftAct_of]
    exact SmoothCompactlySupported.ext fun x ↦ by
      simp [leftRegularRep_apply, map_inv, map_mul]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul c x _ hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- Compatibility of `completedGroupAlgebraLeftAct` with a topological group isomorphism
`e : K₁ ≃ₜ* K₂`. -/
theorem smoothCompactlySupportedDomCongr_completedGroupAlgebraLeftAct
    {k : Type u} [CommRing k] {K₁ K₂ : Type*} [Group K₁] [TopologicalSpace K₁]
    [IsTopologicalGroup K₁] [CompactSpace K₁] [TotallyDisconnectedSpace K₁] [Group K₂]
    [TopologicalSpace K₂] [IsTopologicalGroup K₂] [CompactSpace K₂] [TotallyDisconnectedSpace K₂]
    (e : K₁ ≃ₜ* K₂) (μ : TauCeti.completedGroupAlgebra k K₂)
    (f : SmoothCompactlySupported K₂ k) :
    smoothCompactlySupportedDomCongr k e.toHomeomorph (completedGroupAlgebraLeftAct k K₂ μ f) =
      completedGroupAlgebraLeftAct k K₁ (TauCeti.completedGroupAlgebra.domCongr k e.symm μ)
        (smoothCompactlySupportedDomCongr k e.toHomeomorph f) := by
  obtain ⟨N₂sub, hN₂norm, hN₂open, _, hfix₂⟩ :=
    Representation.IsSmooth.exists_open_normal_fixing_span_orbit
      (isSmooth_leftRegularRep (k := k) (G := K₂)) f
  let N₂ : OpenNormalSubgroup K₂ :=
    { toSubgroup := N₂sub, isOpen' := hN₂open, isNormal' := hN₂norm }
  let N₁ : OpenNormalSubgroup K₁ := N₂.comap e.toMonoidHom e.continuous
  let M₂ : OpenNormalSubgroup K₂ := N₁.comap (e.symm : K₂ →* K₁) (map_continuous e.symm)
  have hM₂_eq : M₂ = N₂ := OpenNormalSubgroup.ext <| Set.ext fun y ↦ by
    change e (e.symm y) ∈ N₂ ↔ y ∈ N₂
    simp
  have hfM₂ : ∀ n : M₂, leftRegularRep k K₂ n f = f := fun n ↦ by
    have hn₂ : (n : K₂) ∈ N₂sub := by
      change (n : K₂) ∈ N₂
      rw [← hM₂_eq]
      exact n.2
    exact hfix₂ n.1 hn₂ f (Submodule.subset_span ⟨1, by simp⟩)
  have hfN₁ : ∀ n : N₁,
      leftRegularRep k K₁ n (smoothCompactlySupportedDomCongr k e.toHomeomorph f) =
        smoothCompactlySupportedDomCongr k e.toHomeomorph f := fun n ↦
    SmoothCompactlySupported.ext fun x ↦ by
      have hfx := congrArg (fun φ : SmoothCompactlySupported K₂ k ↦ φ (e x))
        (hfix₂ (e n.1) n.2 f (Submodule.subset_span ⟨1, by simp⟩))
      simpa [leftRegularRep_apply, map_inv, map_mul] using hfx
  obtain ⟨μ₀, hμ₀_span, hμ₀_proj⟩ :=
    TauCeti.completedGroupAlgebra.exists_mem_span_range_of_proj_eq (R := k) (Γ := K₂) μ M₂
  have hproj_dom :
      TauCeti.completedGroupAlgebra.proj k K₁ N₁
          (TauCeti.completedGroupAlgebra.domCongr k e.symm μ₀) =
        TauCeti.completedGroupAlgebra.proj k K₁ N₁
          (TauCeti.completedGroupAlgebra.domCongr k e.symm μ) := by
    rw [TauCeti.completedGroupAlgebra.coe_domCongr,
      TauCeti.completedGroupAlgebra.proj_map_of_le (R := k) (f := (e.symm : K₂ →* K₁))
        (hf := map_continuous e.symm) M₂ N₁ le_rfl,
      TauCeti.completedGroupAlgebra.proj_map_of_le (R := k) (f := (e.symm : K₂ →* K₁))
        (hf := map_continuous e.symm) M₂ N₁ le_rfl,
      hμ₀_proj]
  rw [← completedGroupAlgebraLeftAct_eq_of_proj_eq k K₂ M₂ hfM₂ hμ₀_proj,
    ← completedGroupAlgebraLeftAct_eq_of_proj_eq k K₁ N₁ hfN₁ hproj_dom]
  exact smoothCompactlySupportedDomCongr_completedGroupAlgebraLeftAct_of_mem_span e f hμ₀_span

end ProfiniteRestrictionAndCongr

/-! ### 2. Restriction `ψ : C →ₗ[k] C_Z` and Commutative `Z` Simplification -/

section CenterOpenSubgroupDef
variable {G : Type v} [Group G] [TopologicalSpace G]

/-- The open subgroup `Z(G) ∩ U` viewed as an open subgroup of `Subgroup.center G`. -/
def centerOpenSubgroup (U : OpenSubgroup G) : OpenSubgroup (Subgroup.center G) :=
  U.comap (Subgroup.center G).subtype continuous_subtype_val

@[simp] theorem mem_centerOpenSubgroup (U : OpenSubgroup G) (z : Subgroup.center G) :
    z ∈ centerOpenSubgroup U ↔ (z : G) ∈ U := Iff.rfl

end CenterOpenSubgroupDef

section CenterOpenSubgroupSetup
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem isCompact_centerOpenSubgroup [T2Space G] (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) :
    IsCompact (centerOpenSubgroup U : Set (Subgroup.center G)) := by
  have hcomp : IsCompact ((Subgroup.center G : Set G) ∩ (U : Set G)) :=
    hU.inter_left isClosed_center
  have heq : (Subtype.val : Subgroup.center G → G) ⁻¹'
      ((Subgroup.center G : Set G) ∩ (U : Set G)) =
      (centerOpenSubgroup U : Set (Subgroup.center G)) := by
    ext z; simp [mem_centerOpenSubgroup]
  rw [← heq]
  exact isClosed_center.isClosedEmbedding_subtypeVal.isCompact_preimage hcomp

private lemma mem_center_of_mem_centerOpenSubgroup (hcent : HasNoProperOpenCentralizers G)
    (U : OpenSubgroup G) (z : centerOpenSubgroup U) :
    (⟨(z : G), (mem_centerOpenSubgroup U z.1).mp z.2⟩ : U) ∈ Subgroup.center U := by
  rw [center_openSubgroup_eq_comap hcent U, Subgroup.mem_comap]
  exact z.1.2

private lemma mem_center_of_mem_center_openSubgroup (hcent : HasNoProperOpenCentralizers G)
    (U : OpenSubgroup G) (z : Subgroup.center U) : (z : G) ∈ Subgroup.center G := by
  let u : U := z.1
  have hu : u ∈ Subgroup.center U := z.2
  rw [center_openSubgroup_eq_comap hcent U, Subgroup.mem_comap] at hu
  exact hu

/-- Under `HasNoProperOpenCentralizers G`, `Z(G) ∩ U` is canonically isomorphic as a topological
group to `Z(U) = Subgroup.center U` (`rem:centers`). -/
def centerOpenSubgroupEquivCenter (hcent : HasNoProperOpenCentralizers G) (U : OpenSubgroup G) :
    centerOpenSubgroup U ≃ₜ* Subgroup.center U where
  toFun z :=
    ⟨⟨(z : G), (mem_centerOpenSubgroup U z.1).mp z.2⟩,
      mem_center_of_mem_centerOpenSubgroup hcent U z⟩
  invFun z := ⟨⟨(z : G), mem_center_of_mem_center_openSubgroup hcent U z⟩, z.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Restriction `Res^U_{Z(G) ∩ U} : C^∞(U, k) →ₗ[k] C^∞(Z(G) ∩ U, k)`. -/
def resUtoCenterOpen (k : Type u) [CommRing k] [T2Space G] (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) :
    SmoothCompactlySupported U k →ₗ[k] SmoothCompactlySupported (centerOpenSubgroup U) k where
  toFun f :=
    have _ : CompactSpace (centerOpenSubgroup U) :=
      isCompact_iff_compactSpace.mp (isCompact_centerOpenSubgroup U hU)
    { toFun := fun y ↦ f ⟨(y : G), (mem_centerOpenSubgroup U y.1).mp y.2⟩
      isLocallyConstant' := f.isLocallyConstant.comp_continuous
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
  map_add' _ _ := SmoothCompactlySupported.ext fun _ ↦ rfl
  map_smul' _ _ := SmoothCompactlySupported.ext fun _ ↦ rfl

@[simp] theorem resUtoCenterOpen_apply (k : Type u) [CommRing k] [T2Space G] (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) (f : SmoothCompactlySupported U k) (y : centerOpenSubgroup U) :
    resUtoCenterOpen k U hU f y = f ⟨(y : G), (mem_centerOpenSubgroup U y.1).mp y.2⟩ := (rfl)

end CenterOpenSubgroupSetup

section DiagramSetup
variable {k : Type u} [CommRing k] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

theorem resUtoCenterOpen_eq_domCongr_resClosedSubgroup [T2Space G]
    (hcent : HasNoProperOpenCentralizers G) (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    [CompactSpace (centerOpenSubgroup U)] [CompactSpace (Subgroup.center U)]
    (f : SmoothCompactlySupported U k) :
    resUtoCenterOpen k U hU f =
      smoothCompactlySupportedDomCongr k (centerOpenSubgroupEquivCenter hcent U).toHomeomorph
        (resClosedSubgroup k (Subgroup.center U) isClosed_center f) :=
  SmoothCompactlySupported.ext fun y ↦ by
    rw [resUtoCenterOpen_apply, smoothCompactlySupportedDomCongr_apply, resClosedSubgroup_apply]
    rfl

section LocallyProfinite
variable [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

theorem resUtoCenterOpen_surjective (hcent : HasNoProperOpenCentralizers G)
    (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    Function.Surjective (resUtoCenterOpen k U hU) := by
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have _ : CompactSpace (centerOpenSubgroup U) :=
    isCompact_iff_compactSpace.mp (isCompact_centerOpenSubgroup U hU)
  have _ : CompactSpace (Subgroup.center U) :=
    isCompact_iff_compactSpace.mp isClosed_center.isCompact
  intro g
  obtain ⟨f, hf⟩ := resClosedSubgroup_surjective (k := k) (Subgroup.center U) isClosed_center
    ((smoothCompactlySupportedDomCongr k
      (centerOpenSubgroupEquivCenter hcent U).toHomeomorph).symm g)
  refine ⟨f, ?_⟩
  rw [resUtoCenterOpen_eq_domCongr_resClosedSubgroup hcent U hU f, hf, LinearEquiv.apply_symm_apply]

variable (k G)
/-- The restriction morphism
`ψ : ind_{U_ℓ}^{G_ℓ}(C^∞(U, k)) →ₗ[k] ind_{Z(U)_ℓ}^{Z_ℓ}(C^∞(Z(U), k))` making `f:ResFI`
commute. -/
noncomputable def resIndPsi (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    indLeftSubmodule U (leftRegularRep k U) →ₗ[k]
      indLeftSubmodule (centerOpenSubgroup U) (leftRegularRep k (centerOpenSubgroup U)) :=
  (transIndLinearEquiv k (Subgroup.center G) (centerOpenSubgroup U)
      (isCompact_centerOpenSubgroup U hU)).symm.toLinearMap.comp
    ((resCenter k G).comp (transIndLinearEquiv k G U hU).toLinearMap)

variable {k G}
omit [LocallyCompactSpace G] in
/-- Explicit evaluation formula `ψ(q)(z)(y) = q(z)(y)` (`f:ResRes`). -/
@[simp] theorem resIndPsi_apply (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (q : indLeftSubmodule U (leftRegularRep k U)) (z : Subgroup.center G)
    (y : centerOpenSubgroup U) :
    (resIndPsi k G U hU q : Subgroup.center G → SmoothCompactlySupported (centerOpenSubgroup U) k)
        z y =
      (q : G → SmoothCompactlySupported U k) (z : G)
        ⟨(y : G), (mem_centerOpenSubgroup U y.1).mp y.2⟩ := by
  dsimp only [resIndPsi, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [transIndLinearEquiv_symm_apply, resCenter_apply, transIndLinearEquiv_apply,
    Subgroup.coe_mul,
    indLeftSubmodule_apply_mul_right q (z : G) ⟨(y : G), (mem_centerOpenSubgroup U y.1).mp y.2⟩,
    leftRegularRep_apply, inv_inv, mul_one]

/-- Commutativity of the left square of `f:ResFI`: `ψ ∘ ι^G = ι^Z ∘ Res^U_{Z(U)}`. -/
theorem resIndPsi_frobIota (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (f : SmoothCompactlySupported U k) :
    resIndPsi k G U hU (frobIota k G U f) =
      frobIota k (Subgroup.center G) (centerOpenSubgroup U) (resUtoCenterOpen k U hU f) := by
  apply Subtype.ext; funext z; apply SmoothCompactlySupported.ext; intro y
  rw [resIndPsi_apply]
  by_cases hz : z ∈ centerOpenSubgroup U
  · have hzU : (z : G) ∈ U := (mem_centerOpenSubgroup U z).mp hz
    rw [frobIota_apply_of_mem U f hzU, frobIota_apply_of_mem (centerOpenSubgroup U) _ hz,
      leftRegularRep_apply, leftRegularRep_apply, inv_inv, inv_inv]
    rfl
  · have hzU : (z : G) ∉ U := hz
    rw [frobIota_apply_of_notMem U f hzU, frobIota_apply_of_notMem (centerOpenSubgroup U) _ hz]
    rfl

variable (k G)
/-- Conjugate action `Φ_C : k̂[Z(G)] →ₐ[k] End_{Mod(G)}(ind_{U_ℓ}^{G_ℓ}(C^∞(U, k)))`. -/
noncomputable def phiIndObj (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    completedAbelianGroupAlgebra k (Subgroup.center G) →ₐ[k]
      CategoryTheory.End (indLeftObj k G U (ccSmoothLeftObj k U)) where
  toFun x := End.of <|
    (transIndIso k G U hU).hom ≫ (phiObj k G (ccSmoothLeftObj k G) x).asHom ≫
      (transIndIso k G U hU).inv
  map_one' := End.ext <| by
    change (transIndIso k G U hU).hom ≫ (phiObj k G (ccSmoothLeftObj k G) 1).asHom ≫
      (transIndIso k G U hU).inv = 𝟙 _
    rw [map_one, End.one_asHom, Category.id_comp, Iso.hom_inv_id]
  map_mul' x y := End.ext <| by
    change (transIndIso k G U hU).hom ≫ (phiObj k G (ccSmoothLeftObj k G) (x * y)).asHom ≫
      (transIndIso k G U hU).inv = _
    rw [map_mul, End.mul_asHom, End.mul_asHom]
    dsimp only
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  map_zero' := End.ext <| by
    change (transIndIso k G U hU).hom ≫ (phiObj k G (ccSmoothLeftObj k G) 0).asHom ≫
      (transIndIso k G U hU).inv = 0
    rw [map_zero]; simp
  map_add' x y := End.ext <| by
    change (transIndIso k G U hU).hom ≫ (phiObj k G (ccSmoothLeftObj k G) (x + y)).asHom ≫
      (transIndIso k G U hU).inv = _
    rw [map_add]; simp
  commutes' c := End.ext <| by
    change (transIndIso k G U hU).hom ≫
      (phiObj k G (ccSmoothLeftObj k G) (algebraMap k _ c)).asHom ≫
      (transIndIso k G U hU).inv =
      (algebraMap k (CategoryTheory.End (indLeftObj k G U (ccSmoothLeftObj k U))) c).asHom
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp

/-- Conjugate isomorphism `k̂[Z] ≃ₐ[k] End_{Mod(Z)}(ind_{K_ℓ}^{Z_ℓ}(C^∞(K, k)))` for a commutative
locally profinite group `Z`. -/
noncomputable def phiIndZAlgEquiv (Z : Type v) [CommGroup Z] [TopologicalSpace Z]
    [IsTopologicalGroup Z] [LocallyCompactSpace Z] [TotallyDisconnectedSpace Z]
    (K : OpenSubgroup Z) (hK : IsCompact (K : Set Z)) :
    completedAbelianGroupAlgebra k Z ≃ₐ[k]
      CategoryTheory.End (indLeftObj k Z K (ccSmoothLeftObj k K)) :=
  (phiCommEndEquiv k Z).trans
    { toFun := fun β ↦
        End.of ((transIndIso k Z K hK).hom ≫ β.asHom ≫ (transIndIso k Z K hK).inv)
      invFun := fun γ ↦
        End.of ((transIndIso k Z K hK).inv ≫ γ.asHom ≫ (transIndIso k Z K hK).hom)
      left_inv := fun β ↦ End.ext <| by
        dsimp only
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
      right_inv := fun γ ↦ End.ext <| by
        dsimp only
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
      map_mul' := fun β₁ β₂ ↦ End.ext <| by
        change (transIndIso k Z K hK).hom ≫ (β₁ * β₂).asHom ≫ (transIndIso k Z K hK).inv = _
        rw [End.mul_asHom, End.mul_asHom]
        dsimp only
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      map_add' := fun β₁ β₂ ↦ End.ext <| by simp
      commutes' := fun c ↦ End.ext <| by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        simp }

/-- Conjugate bi-equivariant homomorphism `k̂[Z(G)] →ₐ[k] End_{Mod(G × G)}(C)`. -/
noncomputable def phiIndBiAlgHom (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    completedAbelianGroupAlgebra k (Subgroup.center G) →ₐ[k]
      CategoryTheory.End (indLeftBiObj k G U hU) where
  toFun x := End.of <|
    (transIndBiIso k G U hU).hom ≫ (phiBiRegularAlgHom k G x).asHom ≫
      (transIndBiIso k G U hU).inv
  map_one' := End.ext <| by
    change (transIndBiIso k G U hU).hom ≫ (phiBiRegularAlgHom k G 1).asHom ≫
      (transIndBiIso k G U hU).inv = 𝟙 _
    rw [map_one, End.one_asHom, Category.id_comp, Iso.hom_inv_id]
  map_mul' x y := End.ext <| by
    change (transIndBiIso k G U hU).hom ≫ (phiBiRegularAlgHom k G (x * y)).asHom ≫
      (transIndBiIso k G U hU).inv = _
    rw [map_mul, End.mul_asHom, End.mul_asHom]
    dsimp only
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  map_zero' := End.ext <| by
    change (transIndBiIso k G U hU).hom ≫ (phiBiRegularAlgHom k G 0).asHom ≫
      (transIndBiIso k G U hU).inv = 0
    rw [map_zero]; simp
  map_add' x y := End.ext <| by
    change (transIndBiIso k G U hU).hom ≫ (phiBiRegularAlgHom k G (x + y)).asHom ≫
      (transIndBiIso k G U hU).inv = _
    rw [map_add]; simp
  commutes' c := End.ext <| by
    change (transIndBiIso k G U hU).hom ≫ (phiBiRegularAlgHom k G (algebraMap k _ c)).asHom ≫
      (transIndBiIso k G U hU).inv =
      (algebraMap k (CategoryTheory.End (indLeftBiObj k G U hU)) c).asHom
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp

variable {k G}
theorem restrictGUtoLeft_endBiToEndGU_phiIndBiAlgHom (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) (x : completedAbelianGroupAlgebra k (Subgroup.center G)) :
    restrictGUtoLeft k G hU (endBiToEndGU k G U hU (phiIndBiAlgHom k G U hU x)) =
      phiIndObj k G U hU x := by
  refine End.ext <| Rep.Smooth.hom_ext_apply fun φ ↦ Subtype.ext <| funext fun g ↦
    SmoothCompactlySupported.ext fun u ↦ ?_
  rw [restrictGUtoLeft_apply_apply, endBiToEndGU_apply_apply]
  change ((transIndBiIso k G U hU).inv.hom.hom
      ((phiBiRegularAlgHom k G x).asHom.hom.hom ((transIndBiIso k G U hU).hom.hom.hom φ)) :
        G → SmoothCompactlySupported U k) g u =
    ((transIndIso k G U hU).inv.hom.hom
      ((phiObj k G (ccSmoothLeftObj k G) x).asHom.hom.hom ((transIndIso k G U hU).hom.hom.hom φ)) :
        G → SmoothCompactlySupported U k) g u
  have hhom : (transIndBiIso k G U hU).hom.hom.hom φ = (transIndIso k G U hU).hom.hom.hom φ :=
    SmoothCompactlySupported.ext fun y ↦ by rw [transIndBiIso_hom_apply, transIndIso_hom_apply]
  rw [transIndBiIso_inv_apply, transIndIso_inv_apply, phiBiRegularAlgHom_apply_apply, hhom]

theorem phiIndBiAlgHom_injective (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    Function.Injective (phiIndBiAlgHom k G U hU) := fun x y hxy ↦ by
  apply phiBiRegularAlgHom_injective k G
  refine End.ext <| Rep.Smooth.hom_ext_apply fun F ↦ ?_
  have h := congrArg (fun α : CategoryTheory.End (indLeftBiObj k G U hU) ↦
    ((transIndBiIso k G U hU).inv ≫ α.asHom ≫ (transIndBiIso k G U hU).hom).hom.hom F) hxy
  simpa [phiIndBiAlgHom] using h

/-- `k̂[Z(G)]`-equivariance of `ψ` (`lem:ResSurj`, `lem:DiagComm`). -/
theorem resIndPsi_phiInd (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (x : completedAbelianGroupAlgebra k (Subgroup.center G))
    (q : indLeftSubmodule U (leftRegularRep k U)) :
    resIndPsi k G U hU ((phiIndObj k G U hU x).asHom.hom.hom q) =
      (phiIndZAlgEquiv k (Subgroup.center G) (centerOpenSubgroup U)
        (isCompact_centerOpenSubgroup U hU) x).asHom.hom.hom (resIndPsi k G U hU q) := by
  apply Subtype.ext; funext z; apply SmoothCompactlySupported.ext; intro y
  rw [resIndPsi_apply]
  have hL : ((phiIndObj k G U hU x).asHom.hom.hom q : G → SmoothCompactlySupported U k)
      (z : G) ⟨(y : G), (mem_centerOpenSubgroup U y.1).mp y.2⟩ =
      ((phiObj k G (ccSmoothLeftObj k G) x).asHom.hom.hom
        ((transIndIso k G U hU).hom.hom.hom q)) ((z : G) * (y : G)) := by
    change ((transIndIso k G U hU).inv.hom.hom
        ((phiObj k G (ccSmoothLeftObj k G) x).asHom.hom.hom
          ((transIndIso k G U hU).hom.hom.hom q)) :
          G → SmoothCompactlySupported U k)
        (z : G) ⟨(y : G), (mem_centerOpenSubgroup U y.1).mp y.2⟩ = _
    rw [transIndIso_inv_apply]
  have hR : ((phiIndZAlgEquiv k (Subgroup.center G) (centerOpenSubgroup U)
      (isCompact_centerOpenSubgroup U hU) x).asHom.hom.hom (resIndPsi k G U hU q) :
        Subgroup.center G → SmoothCompactlySupported (centerOpenSubgroup U) k) z y =
      ((phiCommEndEquiv k (Subgroup.center G) x).asHom.hom.hom
        ((transIndIso k (Subgroup.center G) (centerOpenSubgroup U)
          (isCompact_centerOpenSubgroup U hU)).hom.hom.hom (resIndPsi k G U hU q))) (z * y.1) := by
    change ((transIndIso k (Subgroup.center G) (centerOpenSubgroup U)
        (isCompact_centerOpenSubgroup U hU)).inv.hom.hom
        ((phiCommEndEquiv k (Subgroup.center G) x).asHom.hom.hom
          ((transIndIso k (Subgroup.center G) (centerOpenSubgroup U)
            (isCompact_centerOpenSubgroup U hU)).hom.hom.hom (resIndPsi k G U hU q))) :
          Subgroup.center G → SmoothCompactlySupported (centerOpenSubgroup U) k) z y = _
    rw [transIndIso_inv_apply]
  have hres_eq : (transIndIso k (Subgroup.center G) (centerOpenSubgroup U)
      (isCompact_centerOpenSubgroup U hU)).hom.hom.hom (resIndPsi k G U hU q) =
      resCenter k G ((transIndIso k G U hU).hom.hom.hom q) :=
    SmoothCompactlySupported.ext fun w ↦ by
      rw [transIndIso_hom_apply, resIndPsi_apply, resCenter_apply, transIndIso_hom_apply]
      rfl
  rw [hL, hR, hres_eq, ← resCenter_phiObj x ((transIndIso k G U hU).hom.hom.hom q), resCenter_apply]
  rfl

/-! ### 3. Commutative Universal Map `Ω_{Z(U)}` and Diagram `lem:DiagComm` -/

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
/-- A central coset transversal `Z_rep ⊆ Z(G)` for `Z(G) ∩ U` in `Z(G)` pulls back to a double
coset transversal for `centerOpenSubgroup U` in `Subgroup.center G`. -/
theorem isDoubleCosetTransversal_centerOpenSubgroup (U : OpenSubgroup G) (Z_rep : Set G)
    (hZ_sub : Z_rep ⊆ (Subgroup.center G : Set G))
    (hZ_uniq : ∀ z : Subgroup.center G, ∃! z' : Z_rep,
      (z : G) ∈ (U : Set G) * ({(z' : G)} : Set G) * (U : Set G)) :
    IsDoubleCosetTransversal (centerOpenSubgroup U).toSubgroup
      (Subtype.val ⁻¹' Z_rep : Set (Subgroup.center G)) := by
  rw [isDoubleCosetTransversal_iff]
  intro z
  obtain ⟨z', hz'_mem, hz'_uniq⟩ := hZ_uniq z
  obtain ⟨u₁, hu₁, u₂, hu₂, hz'_eq⟩ := mem_doubleCoset_iff.mp hz'_mem
  have hcomm : u₁ * (z' : G) * u₂ = (z' : G) * (u₁ * u₂) := by
    rw [Subgroup.mem_center_iff.mp (hZ_sub z'.2) u₁, mul_assoc]
  have hu₁₂_Z : u₁ * u₂ ∈ Subgroup.center G := by
    have heq : u₁ * u₂ = (z' : G)⁻¹ * (z : G) := by
      rw [← (by rw [← hcomm, hz'_eq] : (z' : G) * (u₁ * u₂) = (z : G))]; group
    rw [heq]
    exact (Subgroup.center G).mul_mem ((Subgroup.center G).inv_mem (hZ_sub z'.2)) z.2
  let v₂ : Subgroup.center G := ⟨u₁ * u₂, hu₁₂_Z⟩
  have hv₂_mem : v₂ ∈ centerOpenSubgroup U := U.mul_mem hu₁ hu₂
  refine ⟨⟨⟨(z' : G), hZ_sub z'.2⟩, z'.2⟩,
    mem_doubleCoset_iff.mpr ⟨1, (centerOpenSubgroup U).one_mem, v₂, hv₂_mem,
      Subtype.ext (by simp [v₂, ← hcomm, hz'_eq])⟩, ?_⟩
  rintro ⟨w, hw⟩ hzw
  obtain ⟨a₁, ha₁, a₂, ha₂, hzw_eq⟩ := mem_doubleCoset_iff.mp hzw
  have hw_eq := hz'_uniq ⟨w.1, hw⟩
    (mem_doubleCoset_iff.mpr ⟨a₁, ha₁, a₂, ha₂, congrArg Subtype.val hzw_eq⟩)
  exact Subtype.ext (Subtype.ext (congrArg (fun a : Z_rep ↦ (a : G)) hw_eq))

/-- On a commutative locally profinite group `Z`, the right action `indRightAction` equals the left
action `indLeftRep` of the inverse. -/
theorem indRightAction_eq_indLeftRep_inv {Z : Type v} [CommGroup Z] [TopologicalSpace Z]
    [IsTopologicalGroup Z] (K : OpenSubgroup Z) (hK : IsCompact (K : Set Z)) (h : Z)
    (φ : indLeftSubmodule K (leftRegularRep k K)) :
    indRightAction k Z K hK h φ = indLeftRep K (leftRegularRep k K) h⁻¹ φ := by
  apply Subtype.ext; funext x; apply SmoothCompactlySupported.ext; intro u
  rw [coe_indRightAction_apply, coe_indLeftRep_apply, inv_inv]
  have hmul : x * (u : Z) * h = (h * x) * (u : Z) := by ac_rfl
  rw [hmul, indLeftSubmodule_apply_mul_right φ (h * x) u, leftRegularRep_apply, inv_inv, mul_one]

/-- On a commutative locally profinite group `Z`, every `Z_ℓ`-equivariant endomorphism of
`ind_{K_ℓ}^{Z_ℓ}(C^∞(K, k))` is automatically `(Z × K)`-equivariant. -/
noncomputable def endIndLeftEquivEndIndGUOfComm (Z : Type v) [CommGroup Z] [TopologicalSpace Z]
    [IsTopologicalGroup Z] [LocallyCompactSpace Z] [TotallyDisconnectedSpace Z]
    (K : OpenSubgroup Z) (hK : IsCompact (K : Set Z)) :
    CategoryTheory.End (indLeftObj k Z K (ccSmoothLeftObj k K)) ≃ₐ[k]
      CategoryTheory.End (indLeftGUObj k Z K hK) where
  toFun β := End.of <| ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := β.asHom.hom.hom.toLinearMap
      isIntertwining' := fun p ↦ LinearMap.ext fun φ ↦ by
        have hp : indLeftGURep k Z K hK p φ =
            indLeftRep K (leftRegularRep k K) (p.1 * (p.2 : Z)⁻¹) φ := by
          apply Subtype.ext; funext x; apply SmoothCompactlySupported.ext; intro u
          rw [coe_indLeftGURep_apply, coe_indLeftRep_apply]
          have hmul : p.1⁻¹ * x * (u : Z) * (p.2 : Z) = ((p.1 * (p.2 : Z)⁻¹)⁻¹ * x) * (u : Z) := by
            rw [mul_inv, inv_inv]
            ac_rfl
          rw [hmul, indLeftSubmodule_apply_mul_right φ ((p.1 * (p.2 : Z)⁻¹)⁻¹ * x) u,
            leftRegularRep_apply, inv_inv, mul_one]
        change β.asHom.hom.hom (indLeftGURep k Z K hK p φ) =
          indLeftGURep k Z K hK p (β.asHom.hom.hom φ)
        rw [hp, Rep.hom_comm_apply β.asHom.hom (p.1 * (p.2 : Z)⁻¹) φ]
        symm
        change indLeftGURep k Z K hK p (β.asHom.hom.hom φ) = _
        apply Subtype.ext; funext x; apply SmoothCompactlySupported.ext; intro u
        rw [coe_indLeftGURep_apply, coe_indLeftRep_apply]
        have hmul : p.1⁻¹ * x * (u : Z) * (p.2 : Z) = ((p.1 * (p.2 : Z)⁻¹)⁻¹ * x) * (u : Z) := by
          rw [mul_inv, inv_inv]
          ac_rfl
        rw [hmul, indLeftSubmodule_apply_mul_right (β.asHom.hom.hom φ)
          ((p.1 * (p.2 : Z)⁻¹)⁻¹ * x) u, leftRegularRep_apply, inv_inv, mul_one] }
  invFun := restrictGUtoLeft k Z hK
  left_inv β := End.ext <| Rep.Smooth.hom_ext_apply fun _ ↦ rfl
  right_inv α := End.ext <| Rep.Smooth.hom_ext_apply fun _ ↦ rfl
  map_mul' _ _ := End.ext <| Rep.Smooth.hom_ext_apply fun _ ↦ rfl
  map_add' _ _ := End.ext <| Rep.Smooth.hom_ext_apply fun _ ↦ rfl
  commutes' c := End.ext <| Rep.Smooth.hom_ext_apply fun φ ↦ by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; rfl

theorem mem_twistedCompletedSubmodule_of_comm {Z : Type v} [CommGroup Z] [TopologicalSpace Z]
    [IsTopologicalGroup Z] (K : OpenSubgroup Z) (z : Z) (μ : TauCeti.completedGroupAlgebra k K) :
    μ ∈ twistedCompletedSubmodule k K z := by
  rw [mem_twistedCompletedSubmodule_iff]
  intro u
  have hconj : conjHom K z u = u.1 := Subtype.ext (by
    rw [coe_conjHom_apply K z u, mul_comm z⁻¹ (u.1 : Z), mul_assoc, inv_mul_cancel, mul_one])
  rw [hconj, mul_comm]

/-- The projection `Ω_{Z(U)} : End_{Mod(Z)}(C_Z) →ₗ[k] (Z_rep → k[[Z(U)]])` in diagram
`f:GtoZ`. -/
noncomputable def omegaZProj (hcent : HasNoProperOpenCentralizers G)
    (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (Z_rep : Set G) (hZ_sub : Z_rep ⊆ (Subgroup.center G : Set G))
    (hZ_uniq : ∀ z : Subgroup.center G, ∃! z' : Z_rep,
      (z : G) ∈ (U : Set G) * ({(z' : G)} : Set G) * (U : Set G)) :
    CategoryTheory.End (indLeftObj k (Subgroup.center G) (centerOpenSubgroup U)
        (ccSmoothLeftObj k (centerOpenSubgroup U))) →ₗ[k]
      (Z_rep → TauCeti.completedGroupAlgebra k (Subgroup.center U)) :=
  let Z := Subgroup.center G
  let ZU := centerOpenSubgroup U
  let hZU := isCompact_centerOpenSubgroup U hU
  let hZ_rep := isDoubleCosetTransversal_centerOpenSubgroup U Z_rep hZ_sub hZ_uniq
  let eZU := centerOpenSubgroupEquivCenter hcent U
  let idx : Z_rep → (Subtype.val ⁻¹' Z_rep : Set Z) := fun z ↦ ⟨⟨z.1, hZ_sub z.2⟩, z.2⟩
  { toFun := fun β z ↦
      TauCeti.completedGroupAlgebra.domCongr k eZU
        (omegaUMap k Z ZU hZU (Subtype.val ⁻¹' Z_rep) hZ_rep
          (endIndLeftEquivEndIndGUOfComm Z ZU hZU β) (idx z)).1
    map_add' := fun β₁ β₂ ↦ funext fun z ↦ by simp [map_add]
    map_smul' := fun c β ↦ funext fun z ↦ by simp [map_smul] }

@[simp] theorem omegaZProj_apply (hcent : HasNoProperOpenCentralizers G)
    (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (Z_rep : Set G) (hZ_sub : Z_rep ⊆ (Subgroup.center G : Set G))
    (hZ_uniq : ∀ z : Subgroup.center G, ∃! z' : Z_rep,
      (z : G) ∈ (U : Set G) * ({(z' : G)} : Set G) * (U : Set G))
    (β : CategoryTheory.End (indLeftObj k (Subgroup.center G) (centerOpenSubgroup U)
      (ccSmoothLeftObj k (centerOpenSubgroup U))))
    (z : Z_rep) :
    omegaZProj (k := k) hcent U hU Z_rep hZ_sub hZ_uniq β z =
      TauCeti.completedGroupAlgebra.domCongr k (centerOpenSubgroupEquivCenter hcent U)
        (omegaUMap k (Subgroup.center G) (centerOpenSubgroup U)
          (isCompact_centerOpenSubgroup U hU) (Subtype.val ⁻¹' Z_rep)
          (isDoubleCosetTransversal_centerOpenSubgroup U Z_rep hZ_sub hZ_uniq)
          (endIndLeftEquivEndIndGUOfComm (Subgroup.center G) (centerOpenSubgroup U)
            (isCompact_centerOpenSubgroup U hU) β) ⟨⟨z.1, hZ_sub z.2⟩, z.2⟩).1 := by
  unfold omegaZProj
  rfl

theorem omegaZProj_injective (hcent : HasNoProperOpenCentralizers G)
    (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (Z_rep : Set G) (hZ_sub : Z_rep ⊆ (Subgroup.center G : Set G))
    (hZ_uniq : ∀ z : Subgroup.center G, ∃! z' : Z_rep,
      (z : G) ∈ (U : Set G) * ({(z' : G)} : Set G) * (U : Set G)) :
    Function.Injective (omegaZProj (k := k) hcent U hU Z_rep hZ_sub hZ_uniq) := by
  let Z := Subgroup.center G
  let ZU := centerOpenSubgroup U
  let hZU := isCompact_centerOpenSubgroup U hU
  let hZ_rep := isDoubleCosetTransversal_centerOpenSubgroup U Z_rep hZ_sub hZ_uniq
  let eZU := centerOpenSubgroupEquivCenter hcent U
  intro β₁ β₂ hβ
  apply (endIndLeftEquivEndIndGUOfComm Z ZU hZU).injective
  apply omegaUMap_injective k Z ZU hZU (Subtype.val ⁻¹' Z_rep) hZ_rep
  funext ⟨w, hw⟩
  apply Subtype.ext
  apply (TauCeti.completedGroupAlgebra.domCongr k eZU).injective
  have hpt := congrFun hβ ⟨w.1, hw⟩
  exact hpt

theorem mem_range_omegaZProj_iff (hcent : HasNoProperOpenCentralizers G)
    (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) [CompactSpace (Subgroup.center U)]
    (Z_rep : Set G) (hZ_sub : Z_rep ⊆ (Subgroup.center G : Set G))
    (hZ_uniq : ∀ z : Subgroup.center G, ∃! z' : Z_rep,
      (z : G) ∈ (U : Set G) * ({(z' : G)} : Set G) * (U : Set G))
    (lam : Z_rep → TauCeti.completedGroupAlgebra k (Subgroup.center U)) :
    lam ∈ Set.range (omegaZProj (k := k) hcent U hU Z_rep hZ_sub hZ_uniq) ↔
      ∀ f : SmoothCompactlySupported (Subgroup.center U) k,
        {z : Z_rep | completedGroupAlgebraLeftAct k (Subgroup.center U) (lam z) f ≠ 0}.Finite := by
  let Z := Subgroup.center G
  let ZU := centerOpenSubgroup U
  let hZU := isCompact_centerOpenSubgroup U hU
  have _ : CompactSpace ZU := isCompact_iff_compactSpace.mp hZU
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU
  let hZ_rep := isDoubleCosetTransversal_centerOpenSubgroup U Z_rep hZ_sub hZ_uniq
  let eZU := centerOpenSubgroupEquivCenter hcent U
  let idx : Z_rep ≃ (Subtype.val ⁻¹' Z_rep : Set Z) :=
    { toFun := fun z ↦ ⟨⟨z.1, hZ_sub z.2⟩, z.2⟩
      invFun := fun z ↦ ⟨z.1.1, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨fun ⟨β, hβ⟩ f ↦ ?_, fun hfin ↦ ?_⟩
  · subst hβ
    have hfin_ZU := (mem_range_omegaUMap_iff k Z ZU hZU (Subtype.val ⁻¹' Z_rep) hZ_rep _).mp
      ⟨endIndLeftEquivEndIndGUOfComm Z ZU hZU β, rfl⟩
      (smoothCompactlySupportedDomCongr k eZU.toHomeomorph f)
    refine (hfin_ZU.preimage idx.injective.injOn).subset fun z hz ↦ ?_
    change completedGroupAlgebraLeftAct k ZU _ _ ≠ 0
    have hdom : TauCeti.completedGroupAlgebra.domCongr k eZU.symm
        (omegaZProj (k := k) hcent U hU Z_rep hZ_sub hZ_uniq β z) =
        (omegaUMap k Z ZU hZU (Subtype.val ⁻¹' Z_rep) hZ_rep
          (endIndLeftEquivEndIndGUOfComm Z ZU hZU β) (idx z)).1 := by
      rw [omegaZProj_apply, ← TauCeti.completedGroupAlgebra.domCongr_symm,
        AlgEquiv.symm_apply_apply]
      rfl
    have hact := smoothCompactlySupportedDomCongr_completedGroupAlgebraLeftAct eZU
      (omegaZProj (k := k) hcent U hU Z_rep hZ_sub hZ_uniq β z) f
    rw [hdom] at hact
    intro h0
    exact hz ((smoothCompactlySupportedDomCongr k eZU.toHomeomorph).injective
      ((hact.trans h0).trans (map_zero _).symm))
  · let μ : ∀ w : (Subtype.val ⁻¹' Z_rep : Set Z), twistedCompletedSubmodule k ZU w.1 :=
      fun w ↦ ⟨(TauCeti.completedGroupAlgebra.domCongr k eZU).symm (lam (idx.symm w)),
        mem_twistedCompletedSubmodule_of_comm ZU w.1 _⟩
    have hfin_μ : ∀ g : SmoothCompactlySupported ZU k,
        {w : (Subtype.val ⁻¹' Z_rep : Set Z) |
          completedGroupAlgebraLeftAct k ZU (μ w).1 g ≠ 0}.Finite := fun g ↦ by
      let f := (smoothCompactlySupportedDomCongr k eZU.toHomeomorph).symm g
      refine ((hfin f).image idx).subset fun w hw ↦ ?_
      have hact := smoothCompactlySupportedDomCongr_completedGroupAlgebraLeftAct eZU
        (lam (idx.symm w)) f
      rw [LinearEquiv.apply_symm_apply] at hact
      refine ⟨idx.symm w, fun h0 ↦ hw ?_, idx.apply_symm_apply w⟩
      have hsym : (TauCeti.completedGroupAlgebra.domCongr k eZU).symm (lam (idx.symm w)) =
          TauCeti.completedGroupAlgebra.domCongr k eZU.symm (lam (idx.symm w)) := by
        rw [TauCeti.completedGroupAlgebra.domCongr_symm]
      change completedGroupAlgebraLeftAct k ZU
        ((TauCeti.completedGroupAlgebra.domCongr k eZU).symm (lam (idx.symm w))) g = 0
      rw [hsym, ← hact, h0, map_zero]
    obtain ⟨αZ, hαZ⟩ :=
      (mem_range_omegaUMap_iff k Z ZU hZU (Subtype.val ⁻¹' Z_rep) hZ_rep μ).mpr hfin_μ
    refine ⟨(endIndLeftEquivEndIndGUOfComm Z ZU hZU).symm αZ, funext fun z ↦ ?_⟩
    change TauCeti.completedGroupAlgebra.domCongr k eZU
        (omegaUMap k Z ZU hZU (Subtype.val ⁻¹' Z_rep) hZ_rep
          (endIndLeftEquivEndIndGUOfComm Z ZU hZU
            ((endIndLeftEquivEndIndGUOfComm Z ZU hZU).symm αZ)) (idx z)).1 = lam z
    rw [(endIndLeftEquivEndIndGUOfComm Z ZU hZU).apply_symm_apply αZ]
    have hpt := congrArg Subtype.val (congrFun hαZ (idx z))
    rw [hpt]
    exact (TauCeti.completedGroupAlgebra.domCongr k eZU).apply_symm_apply _

/-- The projection `Ω_U : End_{Mod(G × U)}(C) →ₗ[k] (Z_rep → k[[Z(U)]])` induced by `prop-Ard2`
(`f:GtoZ`). -/
noncomputable def omegaUProj {p : ℕ} [Fact p.Prime] [CharP k p]
    (hcent : HasNoProperOpenCentralizers G) (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (hUpro : TauCeti.IsProP p U) (Z_rep W : Set G)
    (hZ_sub : Z_rep ⊆ (Subgroup.center G : Set G)) (hZW : Z_rep ⊆ W)
    (hW : IsDoubleCosetTransversal U.toSubgroup W) :
    CategoryTheory.End (indLeftGUObj k G U hU) →ₗ[k]
      (Z_rep → TauCeti.completedGroupAlgebra k (Subgroup.center U)) :=
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU
  { toFun := fun α z ↦
      (centerToTwistedCompletedEquiv k hcent U hUpro (hZ_sub z.2)).symm
        (omegaUMap k G U hU W hW α ⟨z.1, hZW z.2⟩)
    map_add' := fun α₁ α₂ ↦ funext fun z ↦ by
      rw [map_add, Pi.add_apply, map_add, Pi.add_apply]
    map_smul' := fun c α ↦ funext fun z ↦ by
      rw [map_smul, Pi.smul_apply, map_smul, Pi.smul_apply, RingHom.id_apply] }

theorem omegaUProj_injective {p : ℕ} [Fact p.Prime] [CharP k p]
    (hcent : HasNoProperOpenCentralizers G) (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (hUpro : TauCeti.IsProP p U) (Z_rep W : Set G)
    (hZ_sub : Z_rep ⊆ (Subgroup.center G : Set G)) (hZW : Z_rep ⊆ W)
    (hW : IsDoubleCosetTransversal U.toSubgroup W)
    (hWZ : ∀ w ∈ W, w ∈ (Subgroup.center G : Set G) * (U : Set G) ↔ w ∈ Z_rep) :
    Function.Injective (omegaUProj (k := k) hcent U hU hUpro Z_rep W hZ_sub hZW hW) := by
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU
  rw [injective_iff_map_eq_zero]
  intro α hα
  apply omegaUMap_injective k G U hU W hW
  rw [map_zero]
  funext ⟨w, hw⟩
  by_cases hwZ : w ∈ Z_rep
  · have hz := congrFun hα ⟨w, hwZ⟩
    change (centerToTwistedCompletedEquiv k hcent U hUpro (hZ_sub hwZ)).symm
        (omegaUMap k G U hU W hW α ⟨w, hw⟩) = 0 at hz
    exact (centerToTwistedCompletedEquiv k hcent U hUpro (hZ_sub hwZ)).symm.injective
      (hz.trans (map_zero _).symm)
  · have hw_not : w ∉ (Subgroup.center G : Set G) * (U : Set G) := fun hmem ↦
      hwZ ((hWZ w hw).mp hmem)
    have hbot := twistedCompletedSubmodule_eq_bot_of_not_mem_center_mul k hcent U hUpro hw_not
    have hmem : (omegaUMap k G U hU W hW α ⟨w, hw⟩).1 ∈ (⊥ : Submodule k _) := by
      rw [← hbot]; exact (omegaUMap k G U hU W hW α ⟨w, hw⟩).2
    exact Subtype.ext ((Submodule.mem_bot k).mp hmem)

theorem omegaUProj_mem_range_omegaZProj {p : ℕ} [Fact p.Prime] [CharP k p]
    (hcent : HasNoProperOpenCentralizers G) (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (hUpro : TauCeti.IsProP p U) (Z_rep W : Set G)
    (hZ_sub : Z_rep ⊆ (Subgroup.center G : Set G)) (hZW : Z_rep ⊆ W)
    (hW : IsDoubleCosetTransversal U.toSubgroup W)
    (hZ_uniq : ∀ z : Subgroup.center G, ∃! z' : Z_rep,
      (z : G) ∈ (U : Set G) * ({(z' : G)} : Set G) * (U : Set G))
    (α : CategoryTheory.End (indLeftGUObj k G U hU)) :
    omegaUProj (k := k) hcent U hU hUpro Z_rep W hZ_sub hZW hW α ∈
      Set.range (omegaZProj (k := k) hcent U hU Z_rep hZ_sub hZ_uniq) := by
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have _ : CompactSpace (Subgroup.center U) :=
    isCompact_iff_compactSpace.mp isClosed_center.isCompact
  rw [mem_range_omegaZProj_iff]
  intro f
  obtain ⟨h, hh⟩ := resClosedSubgroup_surjective (k := k) (Subgroup.center U) isClosed_center f
  have hfin_W := (mem_range_omegaUMap_iff k G U hU W hW
    (omegaUMap k G U hU W hW α)).mp ⟨α, rfl⟩ h
  let incl : Z_rep → W := fun z ↦ ⟨z.1, hZW z.2⟩
  have hincl_inj : Function.Injective incl := fun _ _ hz ↦
    Subtype.ext (congrArg (fun x : W ↦ (x : G)) hz)
  refine (hfin_W.preimage hincl_inj.injOn).subset fun z hz ↦ ?_
  intro h0
  apply hz
  change completedGroupAlgebraLeftAct k (Subgroup.center U)
    ((centerToTwistedCompletedEquiv k hcent U hUpro (hZ_sub z.2)).symm
      (omegaUMap k G U hU W hW α (incl z))) f = 0
  rw [← hh, ← resClosedSubgroup_completedGroupAlgebraLeftAct (Subgroup.center U) isClosed_center]
  have hcoe : TauCeti.completedGroupAlgebra.map k (Subgroup.center U).subtype continuous_subtype_val
      ((centerToTwistedCompletedEquiv k hcent U hUpro (hZ_sub z.2)).symm
        (omegaUMap k G U hU W hW α (incl z))) =
      (omegaUMap k G U hU W hW α (incl z)).1 := by
    rw [← coe_centerToTwistedCompletedEquiv_apply k hcent U hUpro (hZ_sub z.2),
      LinearEquiv.apply_symm_apply]
  change resClosedSubgroup k (Subgroup.center U) isClosed_center
      (completedGroupAlgebraLeftAct k U (TauCeti.completedGroupAlgebra.map k
        (Subgroup.center U).subtype continuous_subtype_val _) h) = 0
  rw [hcoe, h0, map_zero]

/-- **Lemma `lem:DiagComm`**: the diagram `f:GtoZ` commutes:
`Ω_U(Phi_C(x)) = Ω_{Z(U)}(Phi_{C_Z}(x))` for every `x ∈ k̂[Z(G)]`. -/
theorem omegaUProj_phiIndBiAlgHom_eq_omegaZProj_phiIndZAlgEquiv
    {p : ℕ} [Fact p.Prime] [CharP k p]
    (hcent : HasNoProperOpenCentralizers G) (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (hUpro : TauCeti.IsProP p U) (Z_rep W : Set G)
    (hZ_sub : Z_rep ⊆ (Subgroup.center G : Set G)) (hZW : Z_rep ⊆ W)
    (hW : IsDoubleCosetTransversal U.toSubgroup W)
    (hZ_uniq : ∀ z : Subgroup.center G, ∃! z' : Z_rep,
      (z : G) ∈ (U : Set G) * ({(z' : G)} : Set G) * (U : Set G))
    (x : completedAbelianGroupAlgebra k (Subgroup.center G)) :
    omegaUProj (k := k) hcent U hU hUpro Z_rep W hZ_sub hZW hW
        (endBiToEndGU k G U hU (phiIndBiAlgHom k G U hU x)) =
      omegaZProj (k := k) hcent U hU Z_rep hZ_sub hZ_uniq
        (phiIndZAlgEquiv k (Subgroup.center G) (centerOpenSubgroup U)
          (isCompact_centerOpenSubgroup U hU) x) := by
  let Z := Subgroup.center G
  let ZU := centerOpenSubgroup U
  let hZU := isCompact_centerOpenSubgroup U hU
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have _ : CompactSpace ZU := isCompact_iff_compactSpace.mp hZU
  have _ : CompactSpace (Subgroup.center U) :=
    isCompact_iff_compactSpace.mp isClosed_center.isCompact
  let hZ_rep := isDoubleCosetTransversal_centerOpenSubgroup U Z_rep hZ_sub hZ_uniq
  let eZU := centerOpenSubgroupEquivCenter hcent U
  funext z
  apply (completedGroupAlgebraEquivEndRight k (Subgroup.center U)).injective
  refine End.ext <| Rep.Smooth.hom_ext_apply fun h ↦ ?_
  rw [completedGroupAlgebraEquivEndRight_apply_apply,
    completedGroupAlgebraEquivEndRight_apply_apply]
  obtain ⟨f, hf⟩ := resClosedSubgroup_surjective (k := k) (Subgroup.center U) isClosed_center h
  apply (smoothCompactlySupportedDomCongr k eZU.toHomeomorph).injective
  let αGU := endBiToEndGU k G U hU (phiIndBiAlgHom k G U hU x)
  let β := phiIndZAlgEquiv k Z ZU hZU x
  have hLHS : smoothCompactlySupportedDomCongr k eZU.toHomeomorph
      (completedGroupAlgebraLeftAct k (Subgroup.center U) (omegaUProj (k := k) hcent U hU hUpro
        Z_rep W hZ_sub hZW hW αGU z) h) =
      resUtoCenterOpen k U hU ((completedGroupAlgebraLeftAct k U
        (omegaUMap k G U hU W hW αGU ⟨z.1, hZW z.2⟩).1) f) := by
    rw [← hf, ← resClosedSubgroup_completedGroupAlgebraLeftAct (Subgroup.center U) isClosed_center]
    have hcoe :
        TauCeti.completedGroupAlgebra.map k (Subgroup.center U).subtype continuous_subtype_val
        ((centerToTwistedCompletedEquiv k hcent U hUpro (hZ_sub z.2)).symm
          (omegaUMap k G U hU W hW αGU ⟨z.1, hZW z.2⟩)) =
        (omegaUMap k G U hU W hW αGU ⟨z.1, hZW z.2⟩).1 := by
      rw [← coe_centerToTwistedCompletedEquiv_apply k hcent U hUpro (hZ_sub z.2),
        LinearEquiv.apply_symm_apply]
    change smoothCompactlySupportedDomCongr k eZU.toHomeomorph
        (resClosedSubgroup k (Subgroup.center U) isClosed_center (completedGroupAlgebraLeftAct k U
          (TauCeti.completedGroupAlgebra.map k (Subgroup.center U).subtype continuous_subtype_val
            ((centerToTwistedCompletedEquiv k hcent U hUpro (hZ_sub z.2)).symm
              (omegaUMap k G U hU W hW αGU ⟨z.1, hZW z.2⟩))) f)) = _
    rw [hcoe]
    exact (resUtoCenterOpen_eq_domCongr_resClosedSubgroup hcent U hU _).symm
  have hRHS : smoothCompactlySupportedDomCongr k eZU.toHomeomorph
      (completedGroupAlgebraLeftAct k (Subgroup.center U) (omegaZProj (k := k) hcent U hU Z_rep
        hZ_sub hZ_uniq β z) h) =
      completedGroupAlgebraLeftAct k ZU
        (omegaUMap k Z ZU hZU (Subtype.val ⁻¹' Z_rep) hZ_rep
          (endIndLeftEquivEndIndGUOfComm Z ZU hZU β) ⟨⟨z.1, hZ_sub z.2⟩, z.2⟩).1
        (resUtoCenterOpen k U hU f) := by
    have hact := smoothCompactlySupportedDomCongr_completedGroupAlgebraLeftAct eZU
      (omegaZProj (k := k) hcent U hU Z_rep hZ_sub hZ_uniq β z) h
    have hdom : TauCeti.completedGroupAlgebra.domCongr k eZU.symm
        (omegaZProj (k := k) hcent U hU Z_rep hZ_sub hZ_uniq β z) =
        (omegaUMap k Z ZU hZU (Subtype.val ⁻¹' Z_rep) hZ_rep
          (endIndLeftEquivEndIndGUOfComm Z ZU hZU β) ⟨⟨z.1, hZ_sub z.2⟩, z.2⟩).1 := by
      rw [omegaZProj_apply, ← TauCeti.completedGroupAlgebra.domCongr_symm,
        AlgEquiv.symm_apply_apply]
    rw [hact, hdom, ← hf]
    exact congrArg (completedGroupAlgebraLeftAct k ZU _)
      (resUtoCenterOpen_eq_domCongr_resClosedSubgroup hcent U hU f).symm
  rw [hLHS, hRHS]
  rw [completedGroupAlgebraLeftAct_omegaUMap U hU W hW αGU ⟨z.1, hZW z.2⟩ f,
    completedGroupAlgebraLeftAct_omegaUMap ZU hZU (Subtype.val ⁻¹' Z_rep) hZ_rep
      (endIndLeftEquivEndIndGUOfComm Z ZU hZU β) ⟨⟨z.1, hZ_sub z.2⟩, z.2⟩
      (resUtoCenterOpen k U hU f)]
  apply SmoothCompactlySupported.ext; intro y
  rw [resUtoCenterOpen_apply]
  have h1 : (αGU.asHom.hom.hom (frobIota k G U f) : G → SmoothCompactlySupported U k) z.1 =
      ((phiIndObj k G U hU x).asHom.hom.hom (frobIota k G U f) : G → SmoothCompactlySupported U k)
        z.1 := by
    have heq := congrArg (fun γ : CategoryTheory.End (indLeftObj k G U (ccSmoothLeftObj k U)) ↦
      (γ.asHom.hom.hom (frobIota k G U f) : G → SmoothCompactlySupported U k) z.1)
      (restrictGUtoLeft_endBiToEndGU_phiIndBiAlgHom U hU x)
    exact heq
  have h2 : (((endIndLeftEquivEndIndGUOfComm Z ZU hZU β).asHom.hom.hom
      (frobIota k Z ZU (resUtoCenterOpen k U hU f)) :
        Z → SmoothCompactlySupported ZU k) ⟨z.1, hZ_sub z.2⟩) =
      ((β.asHom.hom.hom (frobIota k Z ZU (resUtoCenterOpen k U hU f)) :
        Z → SmoothCompactlySupported ZU k) ⟨z.1, hZ_sub z.2⟩) := rfl
  rw [h1, h2, ← resIndPsi_frobIota U hU f, ← resIndPsi_phiInd U hU x (frobIota k G U f),
    resIndPsi_apply]

/-! ### 4. Main Theorems (`prop:Main`, `thm:Main`, `thm:MainIntro`, `cor:Main`) -/

section MainTheorems

variable (k G)
/-- Surjectivity of `Φ_C : k̂[Z(G)] →ₐ[k] End_{Mod(G × G)}(ind_{U_ℓ}^{G_ℓ}(C^∞(U, k)))`. -/
theorem phiIndBiAlgHom_surjective {p : ℕ} [Fact p.Prime] [CharP k p]
    (hcent : HasNoProperOpenCentralizers G) (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (hUpro : TauCeti.IsProP p U) :
    Function.Surjective (phiIndBiAlgHom k G U hU) := by
  intro αBi
  obtain ⟨Z_rep, W, hZ_sub, hZW, hW, hWZ, hZ_uniq⟩ := exists_doubleCosetTransversal_center U
  let αGU := endBiToEndGU k G U hU αBi
  obtain ⟨β, hβ⟩ := omegaUProj_mem_range_omegaZProj (k := k) hcent U hU hUpro Z_rep W hZ_sub hZW
    hW hZ_uniq αGU
  let x := (phiIndZAlgEquiv k (Subgroup.center G) (centerOpenSubgroup U)
    (isCompact_centerOpenSubgroup U hU)).symm β
  refine ⟨x, endBiToEndGU_injective k G U hU <|
    omegaUProj_injective (k := k) hcent U hU hUpro Z_rep W hZ_sub hZW hW hWZ ?_⟩
  rw [omegaUProj_phiIndBiAlgHom_eq_omegaZProj_phiIndZAlgEquiv hcent U hU hUpro Z_rep W hZ_sub hZW
    hW hZ_uniq x, AlgEquiv.apply_symm_apply, hβ]

/-- **Proposition `prop:Main` (`ind`-model)**:
`Φ_C : k̂[Z(G)] ≃ₐ[k] End_{Mod(G × G)}(ind_{U_ℓ}^{G_ℓ}(C^∞(U, k)))` is an isomorphism. -/
noncomputable def phiIndBiAlgEquiv {p : ℕ} [Fact p.Prime] [CharP k p]
    (hcent : HasNoProperOpenCentralizers G) (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (hUpro : TauCeti.IsProP p U) :
    completedAbelianGroupAlgebra k (Subgroup.center G) ≃ₐ[k]
      CategoryTheory.End (indLeftBiObj k G U hU) :=
  AlgEquiv.ofBijective (phiIndBiAlgHom k G U hU)
    ⟨phiIndBiAlgHom_injective U hU, phiIndBiAlgHom_surjective k G hcent U hU hUpro⟩

@[simp] theorem phiIndBiAlgEquiv_toAlgHom {p : ℕ} [Fact p.Prime] [CharP k p]
    (hcent : HasNoProperOpenCentralizers G) (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (hUpro : TauCeti.IsProP p U) :
    (phiIndBiAlgEquiv k G hcent U hU hUpro).toAlgHom = phiIndBiAlgHom k G U hU := (rfl)

/-- Surjectivity of `Φ_{C_c^∞(G, k)} : k̂[Z(G)] →ₐ[k] End_{Mod(G × G)}(C_c^∞(G, k))`. -/
theorem phiBiRegularAlgHom_surjective {p : ℕ} [Fact p.Prime] [CharP k p]
    (hpro : ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ TauCeti.IsProP p U)
    (hcent : HasNoProperOpenCentralizers G) :
    Function.Surjective (phiBiRegularAlgHom k G) := by
  obtain ⟨U, hU, hUpro⟩ := hpro
  intro S
  let SInd : CategoryTheory.End (indLeftBiObj k G U hU) :=
    End.of ((transIndBiIso k G U hU).hom ≫ S.asHom ≫ (transIndBiIso k G U hU).inv)
  obtain ⟨x, hx⟩ := phiIndBiAlgHom_surjective k G hcent U hU hUpro SInd
  refine ⟨x, End.ext <| Rep.Smooth.hom_ext_apply fun F ↦ ?_⟩
  have h := congrArg (fun α : CategoryTheory.End (indLeftBiObj k G U hU) ↦
    ((transIndBiIso k G U hU).inv ≫ α.asHom ≫ (transIndBiIso k G U hU).hom).hom.hom F) hx
  simpa [phiIndBiAlgHom, SInd] using h

/-- **Proposition `prop:Main` (`C_c^∞(G, k)`-model)**:
`Φ_C : k̂[Z(G)] ≃ₐ[k] End_{Mod(G × G)}(C_c^∞(G, k))` is an isomorphism. -/
noncomputable def phiBiRegularAlgEquiv {p : ℕ} [Fact p.Prime] [CharP k p]
    (hpro : ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ TauCeti.IsProP p U)
    (hcent : HasNoProperOpenCentralizers G) :
    completedAbelianGroupAlgebra k (Subgroup.center G) ≃ₐ[k]
      CategoryTheory.End (ccSmoothBiObj k G) :=
  AlgEquiv.ofBijective (phiBiRegularAlgHom k G)
    ⟨phiBiRegularAlgHom_injective k G, phiBiRegularAlgHom_surjective k G hpro hcent⟩

@[simp] theorem phiBiRegularAlgEquiv_toAlgHom {p : ℕ} [Fact p.Prime] [CharP k p]
    (hpro : ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ TauCeti.IsProP p U)
    (hcent : HasNoProperOpenCentralizers G) :
    (phiBiRegularAlgEquiv k G hpro hcent).toAlgHom = phiBiRegularAlgHom k G := (rfl)

/-- Surjectivity of `Φ : k̂[Z(G)] →ₐ[k] 𝔷(G)` (`thm:Main`). -/
theorem phiAlgHom_surjective {p : ℕ} [Fact p.Prime] [CharP k p]
    (hpro : ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ TauCeti.IsProP p U)
    (hcent : HasNoProperOpenCentralizers G) :
    Function.Surjective (phiAlgHom k G) := fun z ↦ by
  obtain ⟨x, hx⟩ := phiBiRegularAlgHom_surjective k G hpro hcent
    (bernsteinCenterEquivEndBiRegular k G z)
  exact ⟨x, (bernsteinCenterEquivEndBiRegular k G).injective
    ((bernsteinCenterEquivEndBiRegular_phiAlgHom x).trans hx)⟩

/-- **Theorem `thm:Main` / `thm:MainIntro`**: Let `G` be a locally profinite, locally pro-`p`
group with no proper open centralizers, and let `k` have characteristic `p`. Then
`Φ : k̂[Z(G)] ≃ₐ[k] 𝔷(G)` is an isomorphism of `k`-algebras. -/
noncomputable def phiAlgEquiv {p : ℕ} [Fact p.Prime] [CharP k p]
    (hpro : ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ TauCeti.IsProP p U)
    (hcent : HasNoProperOpenCentralizers G) :
    completedAbelianGroupAlgebra k (Subgroup.center G) ≃ₐ[k] bernsteinCenter k G :=
  AlgEquiv.ofBijective (phiAlgHom k G)
    ⟨phiAlgHom_injective k G, phiAlgHom_surjective k G hpro hcent⟩

@[simp] theorem phiAlgEquiv_toAlgHom {p : ℕ} [Fact p.Prime] [CharP k p]
    (hpro : ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ TauCeti.IsProP p U)
    (hcent : HasNoProperOpenCentralizers G) :
    (phiAlgEquiv k G hpro hcent).toAlgHom = phiAlgHom k G := (rfl)

@[simp] theorem phiAlgEquiv_apply {p : ℕ} [Fact p.Prime] [CharP k p]
    (hpro : ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ TauCeti.IsProP p U)
    (hcent : HasNoProperOpenCentralizers G)
    (x : completedAbelianGroupAlgebra k (Subgroup.center G)) :
    phiAlgEquiv k G hpro hcent x = phiAlgHom k G x := (rfl)

/-- **Corollary `cor:Main` and Introduction Corollary**: Under the hypotheses of `thm:Main`, the
canonical homomorphism `𝔷(Z(G)) ≃ₐ[k] 𝔷(G)` (`Φ ∘ Φ_Z⁻¹`) is an isomorphism of `k`-algebras. -/
noncomputable def centerToBernsteinCenterAlgEquiv {p : ℕ} [Fact p.Prime] [CharP k p]
    (hpro : ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ TauCeti.IsProP p U)
    (hcent : HasNoProperOpenCentralizers G) :
    bernsteinCenter k (Subgroup.center G) ≃ₐ[k] bernsteinCenter k G :=
  (phiCommAlgEquiv k (Subgroup.center G)).symm.trans (phiAlgEquiv k G hpro hcent)

@[simp] theorem centerToBernsteinCenterAlgEquiv_toAlgHom {p : ℕ} [Fact p.Prime] [CharP k p]
    (hpro : ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ TauCeti.IsProP p U)
    (hcent : HasNoProperOpenCentralizers G) :
    (centerToBernsteinCenterAlgEquiv k G hpro hcent).toAlgHom =
      centerToBernsteinCenterAlgHom k G := by
  ext z
  simp [centerToBernsteinCenterAlgEquiv]

@[simp] theorem centerToBernsteinCenterAlgEquiv_apply {p : ℕ} [Fact p.Prime] [CharP k p]
    (hpro : ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ TauCeti.IsProP p U)
    (hcent : HasNoProperOpenCentralizers G)
    (z : bernsteinCenter k (Subgroup.center G)) :
    centerToBernsteinCenterAlgEquiv k G hpro hcent z =
      centerToBernsteinCenterAlgHom k G z := by
  simp [centerToBernsteinCenterAlgEquiv]

end MainTheorems
end LocallyProfinite
end DiagramSetup

end Papers.arxiv_2105_06128
