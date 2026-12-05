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

public import PaperLib.RepresentationTheory.SmoothAdmissible.CompactInduction.OpenSubgroup
public import Papers.arxiv_2105_06128.Positselski.SmoothFunctions

/-!
# Left Compact Smooth Induction, Transitivity, and First Frobenius Reciprocity

This module formalizes parts (A) and (B) of Section 4 of Ardakov and Schneider, *The Bernstein
center in natural characteristic* (`arXiv:2105.06128`), proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.06128».resModG`, `Papers.«arxiv-2105.06128».resModGMap`: restriction of
  smooth representations to open subgroups.
* `Papers.«arxiv-2105.06128».indLeftSubmodule`, `Papers.«arxiv-2105.06128».indLeftRep`,
  `Papers.«arxiv-2105.06128».indLeftObj`, `Papers.«arxiv-2105.06128».indLeftEquivCompactSmoothInd`:
  left compact smooth induction `ind_{U_ℓ}^{G_ℓ}(W)` from an open subgroup `U ≤ G`.
* `Papers.«arxiv-2105.06128».transIndIso`, `Papers.«arxiv-2105.06128».indRightAction`,
  `Papers.«arxiv-2105.06128».indLeftBiObj`, `Papers.«arxiv-2105.06128».indLeftGUObj`,
  `Papers.«arxiv-2105.06128».transIndBiIso`, `Papers.«arxiv-2105.06128».endBiToEndGU`:
  transitivity of induction and transported `G_r`- and `U_r`-actions.
* `Papers.«arxiv-2105.06128».frobIota`, `Papers.«arxiv-2105.06128».frobRecFirstEquiv`:
  first Frobenius reciprocity and preservation of `U_r`-equivariance.

## Source correspondence

* `main.tex`:
  * Section 4: `indLeftObj`, `transIndIso` (`f:trans-ind`), `indRightAction` (`f:Gr`, `f:Ur`),
    `frobIota`, `frobRecFirstEquiv` (`f:frob-rec`).

## Formalization notes

None.
-/

public section

open CategoryTheory
open scoped Pointwise Topology

universe u v w

namespace Papers.arxiv_2105_06128

/-! ### 1. Open Subgroup Instances, Restriction, and Left Compact Induction -/

section OpenSubgroupPrelims
variable {G : Type v} [Group G] [TopologicalSpace G]

/-- Every open subgroup of a topological group is a topological group under the subspace
topology. -/
scoped instance isTopologicalGroup_openSubgroup [IsTopologicalGroup G] (U : OpenSubgroup G) :
    IsTopologicalGroup U :=
  (inferInstance : IsTopologicalGroup U.toSubgroup)

/-- Every open subgroup of a locally compact group is locally compact. -/
scoped instance locallyCompactSpace_openSubgroup [LocallyCompactSpace G] (U : OpenSubgroup G) :
    LocallyCompactSpace U :=
  U.isOpen.locallyCompactSpace

/-- Pullback of a smooth representation along a continuous group homomorphism is smooth. -/
theorem isSmooth_comp_of_continuous {k : Type u} [CommRing k] {H : Type*} [Group H]
    [TopologicalSpace H] {M : Type*} [AddCommGroup M] [Module k M] {ρ : Representation k G M}
    (hρ : ρ.IsSmooth) (f : H →* G) (hf : Continuous f) :
    Representation.IsSmooth (ρ.comp f) := by
  rw [Representation.isSmooth_iff] at hρ ⊢
  intro m; obtain ⟨K, hK⟩ := hρ m; exact ⟨K.comap f hf, fun h hh ↦ hK (f h) hh⟩

/-- Restriction of an object of `ModG k G` to an open subgroup `U : OpenSubgroup G`. -/
abbrev resModG {k : Type u} [CommRing k] (U : OpenSubgroup G) (V : ModG k G) :
    ModG k U :=
  ⟨Rep.of (V.obj.ρ.comp U.toSubgroup.subtype),
    isSmooth_comp_of_continuous V.property U.toSubgroup.subtype continuous_subtype_val⟩

/-- Action of restriction to `U : OpenSubgroup G` on morphisms in `ModG k G`. -/
def resModGMap {k : Type u} [CommRing k] (U : OpenSubgroup G) {V W : ModG k G} (φ : V ⟶ W) :
    resModG U V ⟶ resModG U W :=
  ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := φ.hom.hom.toLinearMap
      isIntertwining' := fun u ↦ LinearMap.ext fun v ↦ Rep.hom_comm_apply φ.hom (u : G) v }

@[simp] theorem resModGMap_apply {k : Type u} [CommRing k] (U : OpenSubgroup G)
    {V W : ModG k G} (φ : V ⟶ W) (v : V.obj.V) :
    (resModGMap U φ).hom.hom v = φ.hom.hom v := by rfl

end OpenSubgroupPrelims

section LeftCompactInduction
variable {k : Type u} [CommRing k] {G : Type v} [Group G] [TopologicalSpace G]

/-- The `k`-submodule `ind_{U_ℓ}^{G_ℓ}(W)` of functions `φ : G → W` transforming on the right by
`φ (g * u) = σ u⁻¹ (φ g)` for `u : U` and supported on finitely many left cosets in `G / U`. -/
@[expose] def indLeftSubmodule (U : OpenSubgroup G) {W : Type*} [AddCommGroup W] [Module k W]
    (σ : Representation k U W) : Submodule k (G → W) where
  carrier := {φ : G → W | (∀ (g : G) (u : U), φ (g * (u : G)) = σ u⁻¹ (φ g)) ∧
    (QuotientGroup.mk (s := U.toSubgroup) '' Function.support φ).Finite}
  zero_mem' := ⟨fun _ _ ↦ by simp, by simp⟩
  add_mem' {φ₁ φ₂} h₁ h₂ :=
    ⟨fun g u ↦ by simp [Pi.add_apply, h₁.1 g u, h₂.1 g u],
      (h₁.2.union h₂.2).subset (by
        rw [← Set.image_union]; exact Set.image_mono (Function.support_add φ₁ φ₂))⟩
  smul_mem' _ _ h :=
    ⟨fun g u ↦ by simp [Pi.smul_apply, h.1 g u],
      h.2.subset (Set.image_mono fun _ hg h0 ↦ hg (by simp [h0]))⟩

theorem indLeftSubmodule_def (U : OpenSubgroup G) {W : Type*} [AddCommGroup W] [Module k W]
    (σ : Representation k U W) :
    (indLeftSubmodule U σ : Set (G → W)) =
      {φ : G → W | (∀ (g : G) (u : U), φ (g * (u : G)) = σ u⁻¹ (φ g)) ∧
        (QuotientGroup.mk (s := U.toSubgroup) '' Function.support φ).Finite} := by rfl

@[simp, grind =] theorem mem_indLeftSubmodule_iff {U : OpenSubgroup G} {W : Type*}
    [AddCommGroup W] [Module k W] {σ : Representation k U W} {φ : G → W} :
    φ ∈ indLeftSubmodule U σ ↔
      (∀ (g : G) (u : U), φ (g * (u : G)) = σ u⁻¹ (φ g)) ∧
        (QuotientGroup.mk (s := U.toSubgroup) '' Function.support φ).Finite := by rfl

theorem indLeftSubmodule_apply_mul_right {U : OpenSubgroup G} {W : Type*} [AddCommGroup W]
    [Module k W] {σ : Representation k U W} (φ : indLeftSubmodule U σ) (g : G) (u : U) :
    (φ : G → W) (g * (u : G)) = σ u⁻¹ ((φ : G → W) g) :=
  (mem_indLeftSubmodule_iff.mp φ.2).1 g u

theorem indLeftSubmodule_finite_coset_support {U : OpenSubgroup G} {W : Type*} [AddCommGroup W]
    [Module k W] {σ : Representation k U W} (φ : indLeftSubmodule U σ) :
    (QuotientGroup.mk (s := U.toSubgroup) '' Function.support (φ : G → W)).Finite :=
  (mem_indLeftSubmodule_iff.mp φ.2).2

private def mulLeftQuot (H : Subgroup G) (x : G) : G ⧸ H → G ⧸ H :=
  Quotient.lift (fun y ↦ QuotientGroup.mk (x * y)) fun _ _ hab ↦
    Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
      simpa [mul_assoc] using QuotientGroup.leftRel_apply.mp hab

private theorem leftTranslate_mem_indLeftSubmodule (U : OpenSubgroup G) {W : Type*}
    [AddCommGroup W] [Module k W] (σ : Representation k U W) (x : G)
    (φ : indLeftSubmodule U σ) : (fun g ↦ (φ : G → W) (x⁻¹ * g)) ∈ indLeftSubmodule U σ := by
  rw [mem_indLeftSubmodule_iff]
  refine ⟨fun g u ↦ by rw [← mul_assoc]; exact indLeftSubmodule_apply_mul_right φ (x⁻¹ * g) u, ?_⟩
  refine ((indLeftSubmodule_finite_coset_support φ).image (mulLeftQuot U.toSubgroup x)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨QuotientGroup.mk (x⁻¹ * g), ⟨x⁻¹ * g, hg, rfl⟩,
    by simp [mulLeftQuot, mul_inv_cancel_left]⟩

/-- The left `G_ℓ`-action `(x • φ) g = φ (x⁻¹ * g)` on `indLeftSubmodule U σ`. -/
def indLeftRep (U : OpenSubgroup G) {W : Type*} [AddCommGroup W] [Module k W]
    (σ : Representation k U W) : Representation k G (indLeftSubmodule U σ) where
  toFun x :=
    { toFun := fun φ ↦ ⟨fun g ↦ φ.1 (x⁻¹ * g), leftTranslate_mem_indLeftSubmodule U σ x φ⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  map_one' := LinearMap.ext fun φ ↦ Subtype.ext (funext fun g ↦ by
    change φ.1 ((1 : G)⁻¹ * g) = φ.1 g; rw [inv_one, one_mul])
  map_mul' x y := LinearMap.ext fun φ ↦ Subtype.ext (funext fun g ↦ by
    change φ.1 ((x * y)⁻¹ * g) = φ.1 (y⁻¹ * (x⁻¹ * g)); rw [mul_inv_rev, mul_assoc])

theorem indLeftRep_def (U : OpenSubgroup G) {W : Type*} [AddCommGroup W] [Module k W]
    (σ : Representation k U W) (x : G) (φ : indLeftSubmodule U σ) :
    ((indLeftRep U σ x φ : indLeftSubmodule U σ) : G → W) = fun g ↦ (φ : G → W) (x⁻¹ * g) := by rfl

@[simp, grind =] theorem coe_indLeftRep_apply (U : OpenSubgroup G) {W : Type*} [AddCommGroup W]
    [Module k W] (σ : Representation k U W) (x : G) (φ : indLeftSubmodule U σ) (g : G) :
    (indLeftRep U σ x φ : G → W) g = (φ : G → W) (x⁻¹ * g) := by rfl

private def leftCosetToRightCoset (H : Subgroup G) :
    G ⧸ H → Quotient (QuotientGroup.rightRel H) :=
  Quotient.lift (fun g ↦ Quotient.mk (QuotientGroup.rightRel H) g⁻¹) fun _ _ hab ↦
    Quotient.sound (QuotientGroup.rightRel_apply.mpr
      (by simpa using H.inv_mem (QuotientGroup.leftRel_apply.mp hab)))

private def rightCosetToLeftCoset (H : Subgroup G) :
    Quotient (QuotientGroup.rightRel H) → G ⧸ H :=
  Quotient.lift (fun g ↦ QuotientGroup.mk g⁻¹) fun _ _ hab ↦
    Quotient.sound (QuotientGroup.leftRel_apply.mpr
      (by simpa using H.inv_mem (QuotientGroup.rightRel_apply.mp hab)))

/-- Equivalence `(indLeftRep U σ).Equiv (Representation.compactSmoothInd U.toSubgroup σ)` induced
by group inversion `φ ↦ fun g ↦ φ g⁻¹`. -/
def indLeftEquivCompactSmoothInd [IsTopologicalGroup G] (U : OpenSubgroup G) {W : Type*}
    [AddCommGroup W] [Module k W] {σ : Representation k U W} (hσ : σ.IsSmooth) :
    (indLeftRep U σ).Equiv (Representation.compactSmoothInd U.toSubgroup σ) where
  toLinearEquiv :=
    { toFun := fun φ ↦ ⟨fun g ↦ φ.1 g⁻¹, by
        have hL : ∀ (u : U.toSubgroup) (g : G), φ.1 ((u : G) * g)⁻¹ = σ u (φ.1 g⁻¹) := fun u g ↦ by
          rw [mul_inv_rev]; simpa using indLeftSubmodule_apply_mul_right φ g⁻¹ u⁻¹
        refine (Representation.mem_compactSmoothIndSubmodule_open_iff U hσ hL).mpr ?_
        refine ((indLeftSubmodule_finite_coset_support φ).image
          (leftCosetToRightCoset U.toSubgroup)).subset ?_
        rintro _ ⟨g, hg, rfl⟩
        exact ⟨QuotientGroup.mk g⁻¹, ⟨g⁻¹, hg, rfl⟩, by simp [leftCosetToRightCoset]⟩⟩
      invFun := fun ψ ↦ ⟨fun g ↦ ψ.1 g⁻¹, mem_indLeftSubmodule_iff.mpr ⟨fun g u ↦ by
        rw [mul_inv_rev]; exact Representation.compactSmoothIndSubmodule_apply_mul_left ψ u⁻¹ g⁻¹,
        by
          refine ((Representation.finite_image_rightCoset_support U ψ).image
            (rightCosetToLeftCoset U.toSubgroup)).subset ?_
          rintro _ ⟨g, hg, rfl⟩
          exact ⟨Quotient.mk _ g⁻¹, ⟨g⁻¹, hg, rfl⟩, by simp [rightCosetToLeftCoset]⟩⟩⟩
      left_inv := fun φ ↦ Subtype.ext (funext fun g ↦ by change φ.1 g⁻¹⁻¹ = φ.1 g; rw [inv_inv])
      right_inv := fun ψ ↦ Subtype.ext (funext fun g ↦ by change ψ.1 g⁻¹⁻¹ = ψ.1 g; rw [inv_inv])
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  isIntertwining' x := LinearMap.ext fun φ ↦ Subtype.ext (funext fun g ↦ by
    change (indLeftRep U σ x φ : G → W) g⁻¹ = φ.1 (g * x)⁻¹; rw [coe_indLeftRep_apply, mul_inv_rev])

@[simp, grind =] theorem coe_indLeftEquivCompactSmoothInd_apply [IsTopologicalGroup G]
    (U : OpenSubgroup G) {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k U W}
    (hσ : σ.IsSmooth) (φ : indLeftSubmodule U σ) (g : G) :
    (indLeftEquivCompactSmoothInd U hσ φ : G → W) g = (φ : G → W) g⁻¹ := by rfl

@[simp, grind =] theorem coe_indLeftEquivCompactSmoothInd_symm_apply [IsTopologicalGroup G]
    (U : OpenSubgroup G) {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k U W}
    (hσ : σ.IsSmooth) (ψ : Representation.compactSmoothIndSubmodule U.toSubgroup σ) (g : G) :
    ((indLeftEquivCompactSmoothInd U hσ).symm ψ : G → W) g = (ψ : G → W) g⁻¹ := by rfl

/-- Smoothness of `indLeftRep U σ` when `σ` is smooth. -/
theorem isSmooth_indLeftRep [IsTopologicalGroup G] (U : OpenSubgroup G) {W : Type*}
    [AddCommGroup W] [Module k W] {σ : Representation k U W} (hσ : σ.IsSmooth) :
    (indLeftRep U σ).IsSmooth :=
  (Representation.isSmooth_compactSmoothInd U.toSubgroup σ).of_injective
    (indLeftEquivCompactSmoothInd U hσ).toIntertwiningMap
    (indLeftEquivCompactSmoothInd U hσ).injective

variable (k G) in
/-- Left compact smooth induction `ind_{U_ℓ}^{G_ℓ}(W)` bundled as an object of `ModG k G`. -/
abbrev indLeftObj [IsTopologicalGroup G] (U : OpenSubgroup G) (W : ModG k U) :
    ModG k G :=
  ⟨Rep.of (indLeftRep U W.obj.ρ), isSmooth_indLeftRep U W.property⟩

end LeftCompactInduction

/-! ### 2. Transitivity of Induction and Transported `G_r`-Action -/

section TransitivityOfInduction
variable (k : Type u) (G : Type v) [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

private theorem isLocallyConstant_eval_one (U : OpenSubgroup G)
    (φ : indLeftSubmodule U (leftRegularRep k U)) :
    IsLocallyConstant (fun g : G ↦ φ.1 g 1) := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro x
  obtain ⟨O, hOopen, h1O, hconst⟩ := (φ.1 x).isLocallyConstant.exists_open (1 : U)
  have hxO : (Homeomorph.mulLeft x) '' (Subtype.val '' O) ∈ 𝓝 x :=
    ((Homeomorph.mulLeft x).isOpenMap _ (U.isOpen.isOpenMap_subtype_val O hOopen)).mem_nhds
      ⟨1, ⟨1, h1O, rfl⟩, mul_one x⟩
  refine Filter.mem_of_superset hxO ?_
  rintro _ ⟨_, ⟨u, huO, rfl⟩, rfl⟩
  change φ.1 (x * (u : G)) 1 = φ.1 x 1
  rw [indLeftSubmodule_apply_mul_right φ x u, leftRegularRep_apply, inv_inv, mul_one]
  exact hconst u huO

private theorem hasCompactSupport_eval_one (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (φ : indLeftSubmodule U (leftRegularRep k U)) :
    HasCompactSupport (fun g : G ↦ φ.1 g 1) := by
  classical
  have hlc := isLocallyConstant_eval_one k G U φ
  have hfin := indLeftSubmodule_finite_coset_support φ
  rw [HasCompactSupport, SmoothCompactlySupported.tsupport_eq_support_of_isLocallyConstant hlc]
  let s : Finset G := hfin.toFinset.image Quotient.out
  refine (s.finite_toSet.isCompact_biUnion fun x _ ↦ hU.smul x).of_isClosed_subset
    (SmoothCompactlySupported.isClosed_support_of_isLocallyConstant hlc) fun g hg ↦ ?_
  have hg_supp : g ∈ Function.support φ.1 := fun h0 ↦ hg (by simp [h0])
  let q : G ⧸ U.toSubgroup := QuotientGroup.mk g
  exact Set.mem_iUnion₂.mpr ⟨q.out,
    Finset.mem_image_of_mem Quotient.out (hfin.mem_toFinset.mpr ⟨g, hg_supp, rfl⟩),
    q.out⁻¹ * g, QuotientGroup.eq.mp (QuotientGroup.out_eq' q), mul_inv_cancel_left q.out g⟩

/-- Underlying `k`-linear equivalence of transitivity of induction
`ind_{U_ℓ}^{G_ℓ}(C^∞(U, k)) ≃ₗ[k] C_c^∞(G, k)` given by `φ ↦ (g ↦ φ g 1)`. -/
def transIndLinearEquiv (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    indLeftSubmodule U (leftRegularRep k U) ≃ₗ[k] SmoothCompactlySupported G k where
  toFun φ :=
    { toFun := fun g ↦ φ.1 g 1
      isLocallyConstant' := isLocallyConstant_eval_one k G U φ
      hasCompactSupport' := hasCompactSupport_eval_one k G U hU φ }
  invFun F :=
    have : CompactSpace U := isCompact_iff_compactSpace.mp hU
    ⟨fun g ↦
      { toFun := fun u ↦ F (g * (u : G))
        isLocallyConstant' := F.isLocallyConstant.comp_continuous
          (continuous_const.mul continuous_subtype_val)
        hasCompactSupport' := HasCompactSupport.of_compactSpace _ },
      mem_indLeftSubmodule_iff.mpr
        ⟨fun g u ↦ SmoothCompactlySupported.ext fun v ↦ by
          change F (g * (u : G) * (v : G)) = F (g * (((u⁻¹)⁻¹ * v : U) : G))
          rw [inv_inv, Subgroup.coe_mul, mul_assoc],
          by
            have hcomp : IsCompact (QuotientGroup.mk '' Function.support F :
                Set (G ⧸ U.toSubgroup)) :=
              F.isCompact_support.image QuotientGroup.continuous_mk
            have : DiscreteTopology (G ⧸ U.toSubgroup) :=
              QuotientGroup.discreteTopology_iff.mpr U.isOpen
            refine hcomp.finite_of_discrete.subset ?_
            rintro _ ⟨g, hg, rfl⟩
            have hex : ∃ u : U, F (g * (u : G)) ≠ 0 := by
              by_contra hall; push Not at hall; exact hg (SmoothCompactlySupported.ext hall)
            obtain ⟨u, hu⟩ := hex
            exact ⟨g * (u : G), hu, QuotientGroup.eq.mpr (by simp [mul_assoc, U.inv_mem u.2])⟩⟩⟩
  left_inv φ := Subtype.ext <| funext fun g ↦ SmoothCompactlySupported.ext fun u ↦ by
    change φ.1 (g * (u : G)) 1 = φ.1 g u
    rw [indLeftSubmodule_apply_mul_right φ g u, leftRegularRep_apply, inv_inv, mul_one]
  right_inv F := SmoothCompactlySupported.ext fun g ↦ by
    change F (g * ((1 : U) : G)) = F g; rw [OneMemClass.coe_one, mul_one]
  map_add' _ _ := SmoothCompactlySupported.ext fun _ ↦ rfl
  map_smul' _ _ := SmoothCompactlySupported.ext fun _ ↦ rfl

variable {k G} in
@[simp, grind =] theorem transIndLinearEquiv_apply (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) (φ : indLeftSubmodule U (leftRegularRep k U)) (g : G) :
    transIndLinearEquiv k G U hU φ g = (φ : G → SmoothCompactlySupported U k) g 1 := by rfl

variable {k G} in
@[simp, grind =] theorem transIndLinearEquiv_symm_apply (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) (F : SmoothCompactlySupported G k) (g : G) (u : U) :
    ((transIndLinearEquiv k G U hU).symm F : G → SmoothCompactlySupported U k) g u =
      F (g * (u : G)) := by rfl

/-- The transported `G_r`-action on `ind_{U_ℓ}^{G_ℓ}(C^∞(U, k))` given by
`(h • φ) g u = φ (g * u * h) 1`. -/
def indRightAction (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    Representation k G (indLeftSubmodule U (leftRegularRep k U)) where
  toFun h := (transIndLinearEquiv k G U hU).symm.toLinearMap.comp
    ((rightRegularRep k G h).comp (transIndLinearEquiv k G U hU).toLinearMap)
  map_one' := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_one, one_apply_eq_self,
      LinearEquiv.symm_apply_apply]
  map_mul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_mul, mul_apply_eq_comp,
      LinearEquiv.apply_symm_apply]

variable {k G} in
@[simp, grind =] theorem coe_indRightAction_apply (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) (h : G) (φ : indLeftSubmodule U (leftRegularRep k U))
    (g : G) (u : U) :
    (indRightAction k G U hU h φ : G → SmoothCompactlySupported U k) g u =
      (φ : G → SmoothCompactlySupported U k) (g * (u : G) * h) 1 := by simp [indRightAction]

variable {k G} in
theorem indLeftRep_comm_indRightAction (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (x h : G) (φ : indLeftSubmodule U (leftRegularRep k U)) :
    indLeftRep U (leftRegularRep k U) x (indRightAction k G U hU h φ) =
      indRightAction k G U hU h (indLeftRep U (leftRegularRep k U) x φ) := by
  apply Subtype.ext; ext g u; simp [mul_assoc]

variable {k G} in
/-- For `v : U`, the transported `G_r`-action of `(v : G)` acts pointwise on values via
`rightRegularRep k U v`. -/
@[simp] theorem coe_indRightAction_of_mem (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (v : U) (φ : indLeftSubmodule U (leftRegularRep k U)) (g : G) :
    (indRightAction k G U hU (v : G) φ : G → SmoothCompactlySupported U k) g =
      rightRegularRep k U v ((φ : G → SmoothCompactlySupported U k) g) := by
  ext u; rw [coe_indRightAction_apply, rightRegularRep_apply]
  have hmul : g * (u : G) * (v : G) = g * ((u * v : U) : G) := by simp [mul_assoc]
  rw [hmul, indLeftSubmodule_apply_mul_right φ g (u * v), leftRegularRep_apply, inv_inv, mul_one]

/-- The combined `(G × G)`-representation on `ind_{U_ℓ}^{G_ℓ}(C^∞(U, k))`. -/
@[expose] def indLeftBiRep (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    Representation k (G × G) (indLeftSubmodule U (leftRegularRep k U)) where
  toFun p := (indLeftRep U (leftRegularRep k U) p.1).comp (indRightAction k G U hU p.2)
  map_one' := by ext φ g u; simp
  map_mul' p₁ p₂ := LinearMap.ext fun φ ↦ by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Module.End.mul_eq_comp]; ext g u
    simp [mul_assoc]

variable {k G} in
@[simp, grind =] theorem coe_indLeftBiRep_apply (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (p : G × G) (φ : indLeftSubmodule U (leftRegularRep k U)) (g : G) (u : U) :
    (indLeftBiRep k G U hU p φ : G → SmoothCompactlySupported U k) g u =
      (φ : G → SmoothCompactlySupported U k) (p.1⁻¹ * g * (u : G) * p.2) 1 := by simp [indLeftBiRep]

/-- Equivalence `(indLeftBiRep k G U hU).Equiv (biRegularRep k G)`. -/
def transIndBiEquiv (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    (indLeftBiRep k G U hU).Equiv (biRegularRep k G) where
  toLinearEquiv := transIndLinearEquiv k G U hU
  isIntertwining' _ := LinearMap.ext fun _ ↦ SmoothCompactlySupported.ext fun _ ↦ by simp

/-- The `(G × U)`-representation on `ind_{U_ℓ}^{G_ℓ}(C^∞(U, k))` obtained by restricting the
right factor to `U`. -/
@[expose] def indLeftGURep (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    Representation k (G × U) (indLeftSubmodule U (leftRegularRep k U)) :=
  (indLeftBiRep k G U hU).comp ((MonoidHom.id G).prodMap U.toSubgroup.subtype)

variable {k G} in
@[simp] theorem coe_indLeftGURep_apply (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (p : G × U) (φ : indLeftSubmodule U (leftRegularRep k U)) (g : G) (u : U) :
    (indLeftGURep k G U hU p φ : G → SmoothCompactlySupported U k) g u =
      (φ : G → SmoothCompactlySupported U k) (p.1⁻¹ * g * (u : G) * (p.2 : G)) 1 := by
  change (indLeftBiRep k G U hU (p.1, (p.2 : G)) φ : G → SmoothCompactlySupported U k) g u = _
  rw [coe_indLeftBiRep_apply]

variable [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- Transitivity of induction `ind_{U_ℓ}^{G_ℓ}(C^∞(U, k)) ≅ C_c^∞(G, k)` in `ModG k G`. -/
def transIndIso (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    indLeftObj k G U (ccSmoothLeftObj k U) ≅ ccSmoothLeftObj k G where
  hom := ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := (transIndLinearEquiv k G U hU).toLinearMap
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦
        SmoothCompactlySupported.ext fun _ ↦ by simp }
  inv := ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := (transIndLinearEquiv k G U hU).symm.toLinearMap
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦
        SmoothCompactlySupported.ext fun _ ↦ by simp [mul_assoc] }
  hom_inv_id := Rep.Smooth.hom_ext_apply fun φ ↦ (transIndLinearEquiv k G U hU).symm_apply_apply φ
  inv_hom_id := Rep.Smooth.hom_ext_apply fun F ↦ (transIndLinearEquiv k G U hU).apply_symm_apply F

variable {k G} in
@[simp, grind =] theorem transIndIso_hom_apply (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (φ : indLeftSubmodule U (leftRegularRep k U)) (g : G) :
    (transIndIso k G U hU).hom.hom.hom φ g = (φ : G → SmoothCompactlySupported U k) g 1 := by
  simp [transIndIso]

variable {k G} in
@[simp, grind =] theorem transIndIso_inv_apply (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (F : SmoothCompactlySupported G k) (g : G) (u : U) :
    ((transIndIso k G U hU).inv.hom.hom F : G → SmoothCompactlySupported U k) g u =
      F (g * (u : G)) := by simp [transIndIso]

variable {k G} in
theorem indLeft_ccSmooth_apply_eq_transIndIso (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (φ : indLeftSubmodule U (leftRegularRep k U)) (g : G) (u : U) :
    (φ : G → SmoothCompactlySupported U k) g u =
      (transIndIso k G U hU).hom.hom.hom φ (g * (u : G)) := by
  rw [transIndIso_hom_apply, indLeftSubmodule_apply_mul_right φ g u, leftRegularRep_apply,
    inv_inv, mul_one]

theorem isSmooth_indLeftBiRep (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    (indLeftBiRep k G U hU).IsSmooth :=
  isSmooth_biRegularRep.of_injective (transIndBiEquiv k G U hU).toIntertwiningMap
    (transIndBiEquiv k G U hU).injective

/-- `ind_{U_ℓ}^{G_ℓ}(C^∞(U, k))` equipped with the `(G × G)`-action as an object of
`ModG k (G × G)`. -/
abbrev indLeftBiObj (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) : ModG k (G × G) :=
  ⟨Rep.of (indLeftBiRep k G U hU), isSmooth_indLeftBiRep k G U hU⟩

/-- Transitivity of induction `indLeftBiObj k G U hU ≅ ccSmoothBiObj k G` in `ModG k (G × G)`. -/
def transIndBiIso (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    indLeftBiObj k G U hU ≅ ccSmoothBiObj k G where
  hom := ObjectProperty.homMk <| Rep.ofHom (transIndBiEquiv k G U hU).toIntertwiningMap
  inv := ObjectProperty.homMk <| Rep.ofHom (transIndBiEquiv k G U hU).symm.toIntertwiningMap
  hom_inv_id := Rep.Smooth.hom_ext_apply fun φ ↦
    (transIndLinearEquiv k G U hU).symm_apply_apply φ
  inv_hom_id := Rep.Smooth.hom_ext_apply fun F ↦
    (transIndLinearEquiv k G U hU).apply_symm_apply F

variable {k G} in
@[simp] theorem transIndBiIso_hom_apply (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (φ : indLeftSubmodule U (leftRegularRep k U)) (g : G) :
    (transIndBiIso k G U hU).hom.hom.hom φ g = (φ : G → SmoothCompactlySupported U k) g 1 := by
  rfl

variable {k G} in
@[simp] theorem transIndBiIso_inv_apply (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (F : SmoothCompactlySupported G k) (g : G) (u : U) :
    ((transIndBiIso k G U hU).inv.hom.hom F : G → SmoothCompactlySupported U k) g u =
      F (g * (u : G)) := by
  rfl

theorem isSmooth_indLeftGURep (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    (indLeftGURep k G U hU).IsSmooth :=
  isSmooth_comp_of_continuous (isSmooth_indLeftBiRep k G U hU)
    ((MonoidHom.id G).prodMap U.toSubgroup.subtype)
    (continuous_id.prodMap continuous_subtype_val)

/-- `ind_{U_ℓ}^{G_ℓ}(C^∞(U, k))` viewed as an object of `ModG k (G × U)`. -/
abbrev indLeftGUObj (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) : ModG k (G × U) :=
  ⟨Rep.of (indLeftGURep k G U hU), isSmooth_indLeftGURep k G U hU⟩

/-- Injective `k`-algebra restriction `End_{Mod(G × G)}(C) →ₐ[k] End_{Mod(G × U)}(C)`. -/
@[expose] def endBiToEndGU (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    CategoryTheory.End (indLeftBiObj k G U hU) →ₐ[k]
      CategoryTheory.End (indLeftGUObj k G U hU) where
  toFun α := End.of <| ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := α.asHom.hom.hom.toLinearMap
      isIntertwining' := fun p ↦ LinearMap.ext fun φ ↦
        Rep.hom_comm_apply α.asHom.hom (p.1, (p.2 : G)) φ }
  map_one' := by ext φ; rfl
  map_mul' _ _ := by ext φ; rfl
  map_zero' := by ext φ; rfl
  map_add' _ _ := by ext φ; rfl
  commutes' _ := by ext φ; rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; rfl

variable {k G} in
@[simp] theorem endBiToEndGU_apply_apply (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (α : CategoryTheory.End (indLeftBiObj k G U hU))
    (φ : indLeftSubmodule U (leftRegularRep k U)) :
    (endBiToEndGU k G U hU α).asHom.hom.hom φ = α.asHom.hom.hom φ := rfl

theorem endBiToEndGU_injective (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    Function.Injective (endBiToEndGU k G U hU) := fun _ _ h ↦
  End.ext <| Rep.Smooth.hom_ext_apply fun φ ↦
    congrArg (fun β : CategoryTheory.End (indLeftGUObj k G U hU) ↦ β.asHom.hom.hom φ) h

end TransitivityOfInduction

/-! ### 3. First Frobenius Reciprocity -/

section FirstFrobeniusReciprocity
variable (k : Type u) (G : Type v) [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- General extension-by-zero `U_ℓ`-equivariant embedding `W → ind_{U_ℓ}^{G_ℓ}(W)` sending `w` to
`g ↦ σ g⁻¹ w` on `U` and `0` outside `U`. -/
noncomputable def frobIotaGen (U : OpenSubgroup G) {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k U W} (hσ : σ.IsSmooth) :
    Representation.IntertwiningMap σ ((indLeftRep U σ).comp U.toSubgroup.subtype) :=
  (((indLeftEquivCompactSmoothInd U hσ).symm.toIntertwiningMap).res U.toSubgroup.subtype).comp
    (Representation.compactSmoothIndSingle U hσ)

private theorem frobIotaGen_eq (U : OpenSubgroup G) {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k U W} (hσ : σ.IsSmooth) (w : W) :
    frobIotaGen k G U hσ w =
      (indLeftEquivCompactSmoothInd U hσ).symm (Representation.compactSmoothIndSingle U hσ w) :=
  Subtype.ext <| funext fun g ↦ by
    change ((((indLeftEquivCompactSmoothInd U hσ).symm.toIntertwiningMap).res
      U.toSubgroup.subtype) (Representation.compactSmoothIndSingle U hσ w) : G → W) g = _
    rw [Representation.IntertwiningMap.coe_res]
    rfl

variable {k G} in
theorem frobIotaGen_apply (U : OpenSubgroup G) {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k U W} (hσ : σ.IsSmooth) (w : W) (g : G) [Decidable (g ∈ U)] :
    (frobIotaGen k G U hσ w : G → W) g = if hg : g ∈ U then σ ⟨g, hg⟩⁻¹ w else 0 := by
  classical
  have h1 : (frobIotaGen k G U hσ w : G → W) g =
      ((indLeftEquivCompactSmoothInd U hσ).symm
        (Representation.compactSmoothIndSingle U hσ w) : G → W) g :=
    congrArg (fun φ : indLeftSubmodule U σ ↦ (φ : G → W) g) (frobIotaGen_eq k G U hσ w)
  rw [h1, coe_indLeftEquivCompactSmoothInd_symm_apply, Representation.compactSmoothIndSingle_def]
  by_cases hg : g ∈ U
  · have hginv : g⁻¹ ∈ U := U.inv_mem hg
    have hinveq : (⟨g⁻¹, hginv⟩ : U) = (⟨g, hg⟩ : U)⁻¹ := Subtype.ext rfl
    simp [hg, hginv, hinveq]
  · have hginv : g⁻¹ ∉ U := fun h ↦ hg (inv_inv g ▸ U.inv_mem h)
    simp [hg, hginv]

variable {k G} in
theorem frobIotaGen_apply_of_mem (U : OpenSubgroup G) {W : Type*} [AddCommGroup W]
    [Module k W] {σ : Representation k U W} (hσ : σ.IsSmooth) (w : W) {g : G} (hg : g ∈ U) :
    (frobIotaGen k G U hσ w : G → W) g = σ ⟨g, hg⟩⁻¹ w := by
  classical rw [frobIotaGen_apply, dite_eq_left_of_eq_true (eq_true hg)]

variable {k G} in
theorem frobIotaGen_apply_of_notMem (U : OpenSubgroup G) {W : Type*} [AddCommGroup W]
    [Module k W] {σ : Representation k U W} (hσ : σ.IsSmooth) (w : W) {g : G} (hg : g ∉ U) :
    (frobIotaGen k G U hσ w : G → W) g = 0 := by
  classical rw [frobIotaGen_apply, dite_eq_right_of_eq_false (eq_false hg)]

variable {k G} in
@[simp] theorem frobIotaGen_apply_one (U : OpenSubgroup G) {W : Type*} [AddCommGroup W]
    [Module k W] {σ : Representation k U W} (hσ : σ.IsSmooth) (w : W) :
    (frobIotaGen k G U hσ w : G → W) 1 = w := by
  rw [frobIotaGen_apply_of_mem U hσ w U.one_mem]
  change σ (1 : U)⁻¹ w = w; rw [inv_one, map_one, one_apply_eq_self]

/-- General First Frobenius Reciprocity in `ModG`:
`(indLeftObj k G U W ⟶ V) ≃ₗ[k] (W ⟶ resModG U V)` via precomposition with `frobIotaGen`. -/
noncomputable def frobRecFirstGenEquiv (U : OpenSubgroup G) (W : ModG k U) (V : ModG k G) :
    (indLeftObj k G U W ⟶ V) ≃ₗ[k] (W ⟶ resModG U V) where
  toFun α := (ObjectProperty.homMk (Rep.ofHom (frobIotaGen k G U W.property)) :
    W ⟶ resModG U (indLeftObj k G U W)) ≫ resModGMap U α
  invFun β := ObjectProperty.homMk <| Rep.ofHom <|
    ((Representation.compactSmoothIndFrobeniusEquiv U W.property V.obj.ρ).symm β.hom.hom).comp
      (indLeftEquivCompactSmoothInd U W.property).toIntertwiningMap
  left_inv α := by
    let e := indLeftEquivCompactSmoothInd U W.property
    let Ψ : Representation.IntertwiningMap
        (Representation.compactSmoothInd U.toSubgroup W.obj.ρ) V.obj.ρ :=
      α.hom.hom.comp e.symm.toIntertwiningMap
    have hΨ : ((ObjectProperty.homMk (Rep.ofHom (frobIotaGen k G U W.property)) :
        W ⟶ resModG U (indLeftObj k G U W)) ≫ resModGMap U α).hom.hom =
        Representation.compactSmoothIndFrobeniusEquiv U W.property V.obj.ρ Ψ := by
      ext w
      change α.hom.hom (frobIotaGen k G U W.property w) =
        Representation.compactSmoothIndFrobeniusEquiv U W.property V.obj.ρ Ψ w
      rw [frobIotaGen_eq, Representation.compactSmoothIndFrobeniusEquiv_apply]
      rfl
    refine Rep.Smooth.hom_ext_apply fun φ ↦ ?_
    change (((Representation.compactSmoothIndFrobeniusEquiv U W.property V.obj.ρ).symm
      (((ObjectProperty.homMk (Rep.ofHom (frobIotaGen k G U W.property)) :
        W ⟶ resModG U (indLeftObj k G U W)) ≫ resModGMap U α).hom.hom)).comp
      e.toIntertwiningMap) φ = α.hom.hom φ
    rw [hΨ, LinearEquiv.symm_apply_apply]
    change α.hom.hom (e.symm (e φ)) = α.hom.hom φ; rw [e.symm_apply_apply]
  right_inv β := Rep.Smooth.hom_ext_apply fun w ↦ by
    change ((Representation.compactSmoothIndFrobeniusEquiv U W.property V.obj.ρ).symm β.hom.hom)
      (indLeftEquivCompactSmoothInd U W.property (frobIotaGen k G U W.property w)) = β.hom.hom w
    have hew : indLeftEquivCompactSmoothInd U W.property (frobIotaGen k G U W.property w) =
        Representation.compactSmoothIndSingle U W.property w := by
      rw [frobIotaGen_eq]
      exact (indLeftEquivCompactSmoothInd U W.property).apply_symm_apply _
    rw [hew, Representation.compactSmoothIndFrobeniusEquiv_symm_apply_single]
  map_add' α₁ α₂ := Rep.Smooth.hom_ext_apply fun _ ↦ by
    have hadd : resModGMap U (α₁ + α₂) = resModGMap U α₁ + resModGMap U α₂ :=
      Rep.Smooth.hom_ext_apply fun _ ↦ rfl
    rw [hadd, Preadditive.comp_add]
  map_smul' c α := Rep.Smooth.hom_ext_apply fun _ ↦ by
    have hsmul : resModGMap U (c • α) = c • resModGMap U α :=
      Rep.Smooth.hom_ext_apply fun _ ↦ rfl
    rw [hsmul, Linear.comp_smul, RingHom.id_apply]

variable {k G} in
@[simp] theorem frobRecFirstGenEquiv_apply_apply (U : OpenSubgroup G) (W : ModG k U)
    (V : ModG k G) (α : indLeftObj k G U W ⟶ V) (w : W.obj.V) :
    (frobRecFirstGenEquiv k G U W V α).hom.hom w =
      α.hom.hom (frobIotaGen k G U W.property w) := by
  dsimp [frobRecFirstGenEquiv]; rfl

variable [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- The `U_ℓ`-equivariant Frobenius embedding `ι : C^∞(U, k) →ₗ[k] ind_{U_ℓ}^{G_ℓ}(C^∞(U, k))`
given by `ι(f)(g) = leftRegularRep k U ⟨g, hg⟩⁻¹ f` if `g ∈ U` and `0` otherwise. -/
noncomputable def frobIota (U : OpenSubgroup G) :
    SmoothCompactlySupported U k →ₗ[k] indLeftSubmodule U (leftRegularRep k U) :=
  (frobIotaGen k G U (isSmooth_leftRegularRep (k := k) (G := U))).toLinearMap

/-- `frobIota` bundled as a morphism `ccSmoothLeftObj k U ⟶ resModG U (indLeftObj ...)` in
`ModG k U`. -/
noncomputable def frobIotaHom (U : OpenSubgroup G) :
    ccSmoothLeftObj k U ⟶ resModG U (indLeftObj k G U (ccSmoothLeftObj k U)) :=
  ObjectProperty.homMk <| Rep.ofHom (frobIotaGen k G U isSmooth_leftRegularRep)

variable {k G} in
theorem frobIota_apply (U : OpenSubgroup G) (f : SmoothCompactlySupported U k) (g : G)
    [Decidable (g ∈ U)] :
    (frobIota k G U f : G → SmoothCompactlySupported U k) g =
      if hg : g ∈ U then leftRegularRep k U ⟨g, hg⟩⁻¹ f else 0 := by
  simpa [frobIota] using frobIotaGen_apply U isSmooth_leftRegularRep f g

variable {k G} in
theorem frobIota_apply_of_mem (U : OpenSubgroup G) (f : SmoothCompactlySupported U k)
    {g : G} (hg : g ∈ U) :
    (frobIota k G U f : G → SmoothCompactlySupported U k) g = leftRegularRep k U ⟨g, hg⟩⁻¹ f := by
  simpa [frobIota] using frobIotaGen_apply_of_mem U isSmooth_leftRegularRep f hg

variable {k G} in
theorem frobIota_apply_of_notMem (U : OpenSubgroup G) (f : SmoothCompactlySupported U k)
    {g : G} (hg : g ∉ U) :
    (frobIota k G U f : G → SmoothCompactlySupported U k) g = 0 := by
  simpa [frobIota] using frobIotaGen_apply_of_notMem U isSmooth_leftRegularRep f hg

variable {k G} in
@[simp] theorem frobIota_apply_one (U : OpenSubgroup G) (f : SmoothCompactlySupported U k) :
    (frobIota k G U f : G → SmoothCompactlySupported U k) 1 = f :=
  frobIotaGen_apply_one U isSmooth_leftRegularRep f

variable {k G} in
theorem frobIota_leftRegularRep (U : OpenSubgroup G) (u : U) (f : SmoothCompactlySupported U k) :
    frobIota k G U (leftRegularRep k U u f) =
      indLeftRep U (leftRegularRep k U) (u : G) (frobIota k G U f) := by
  have h := Representation.IntertwiningMap.isIntertwining _ _
    (frobIotaGen k G U isSmooth_leftRegularRep) u f
  exact h

variable {k G} in
/-- `U_r`-equivariance of `frobIota`: `ι(^{v_r} f) = v_r(ι(f))` for all `v : U`. -/
theorem frobIota_rightRegularRep (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (v : U)
    (f : SmoothCompactlySupported U k) :
    frobIota k G U (rightRegularRep k U v f) =
      indRightAction k G U hU (v : G) (frobIota k G U f) := by
  apply Subtype.ext; ext g u
  have hval := congrArg (fun ψ : SmoothCompactlySupported U k ↦ ψ u)
    (coe_indRightAction_of_mem U hU v (frobIota k G U f) g)
  rw [hval]
  by_cases hg : g ∈ U
  · rw [frobIota_apply_of_mem U _ hg, frobIota_apply_of_mem U f hg,
      leftRegularRep_comm_rightRegularRep]
  · rw [frobIota_apply_of_notMem U _ hg, frobIota_apply_of_notMem U f hg, map_zero]

/-- First Frobenius Reciprocity isomorphism
`End_{Mod(G_ℓ)}(ind_{U_ℓ}^{G_ℓ}(C^∞(U, k))) ≃ₗ[k]
Hom_{Mod(U_ℓ)}(C^∞(U, k), ind_{U_ℓ}^{G_ℓ}(C^∞(U, k)))` given by `α ↦ α ∘ ι`. -/
noncomputable def frobRecFirstEquiv (U : OpenSubgroup G) :
    CategoryTheory.End (indLeftObj k G U (ccSmoothLeftObj k U)) ≃ₗ[k]
      (ccSmoothLeftObj k U ⟶ resModG U (indLeftObj k G U (ccSmoothLeftObj k U))) where
  toFun α := frobRecFirstGenEquiv k G U (ccSmoothLeftObj k U)
    (indLeftObj k G U (ccSmoothLeftObj k U)) α.asHom
  invFun β := End.of ((frobRecFirstGenEquiv k G U (ccSmoothLeftObj k U)
    (indLeftObj k G U (ccSmoothLeftObj k U))).symm β)
  left_inv α := End.ext <| (frobRecFirstGenEquiv k G U (ccSmoothLeftObj k U)
    (indLeftObj k G U (ccSmoothLeftObj k U))).symm_apply_apply α.asHom
  right_inv β := (frobRecFirstGenEquiv k G U (ccSmoothLeftObj k U)
    (indLeftObj k G U (ccSmoothLeftObj k U))).apply_symm_apply β
  map_add' α₁ α₂ := map_add (frobRecFirstGenEquiv k G U _ _) α₁.asHom α₂.asHom
  map_smul' c α := map_smul (frobRecFirstGenEquiv k G U _ _) c α.asHom

variable {k G} in
@[simp, grind =] theorem frobRecFirstEquiv_apply_apply (U : OpenSubgroup G)
    (α : CategoryTheory.End (indLeftObj k G U (ccSmoothLeftObj k U)))
    (f : SmoothCompactlySupported U k) :
    (frobRecFirstEquiv k G U α).hom.hom f = α.asHom.hom.hom (frobIota k G U f) := by rfl

variable {k G} in
/-- `frobRecFirstEquiv` preserves `U_r`-equivariance in both directions. -/
theorem frobRecFirstEquiv_comm_right_iff (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (α : CategoryTheory.End (indLeftObj k G U (ccSmoothLeftObj k U))) (v : U) :
    (∀ φ, α.asHom.hom.hom (indRightAction k G U hU (v : G) φ) =
        indRightAction k G U hU (v : G) (α.asHom.hom.hom φ)) ↔
      (∀ f, (frobRecFirstEquiv k G U α).hom.hom (rightRegularRep k U v f) =
        indRightAction k G U hU (v : G) ((frobRecFirstEquiv k G U α).hom.hom f)) := by
  refine ⟨fun h f ↦ ?_, fun h φ ↦ ?_⟩
  · rw [frobRecFirstEquiv_apply_apply, frobIota_rightRegularRep U hU v f, h,
      frobRecFirstEquiv_apply_apply]
  · let rv : CategoryTheory.End (indLeftObj k G U (ccSmoothLeftObj k U)) :=
      End.of <| ObjectProperty.homMk <| Rep.ofHom
        { toLinearMap := indRightAction k G U hU (v : G)
          isIntertwining' := fun x ↦ LinearMap.ext fun ψ ↦
            (indLeftRep_comm_indRightAction U hU x (v : G) ψ).symm }
    have heq : α * rv = rv * α := (frobRecFirstEquiv k G U).injective <|
      Rep.Smooth.hom_ext_apply fun f ↦ by
        rw [frobRecFirstEquiv_apply_apply, frobRecFirstEquiv_apply_apply]
        change α.asHom.hom.hom (indRightAction k G U hU (v : G) (frobIota k G U f)) =
          indRightAction k G U hU (v : G) (α.asHom.hom.hom (frobIota k G U f))
        rw [← frobIota_rightRegularRep U hU v f]
        have hf := h f
        rwa [frobRecFirstEquiv_apply_apply, frobRecFirstEquiv_apply_apply] at hf
    exact congrArg (fun γ : CategoryTheory.End (indLeftObj k G U (ccSmoothLeftObj k U)) ↦
      γ.asHom.hom.hom φ) heq

end FirstFrobeniusReciprocity

end Papers.arxiv_2105_06128
