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

public import PaperLib.CategoryTheory.Preadditive.CatCenter
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Papers.arxiv_2105_06128.Positselski.SmoothFunctions

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Positselski's Theorem and the Bi-equivariant Bernstein Center

This module formalizes Section 2 (first part) and the Appendix (Positselski's Theorem) of Ardakov
and Schneider, *The Bernstein center in natural characteristic* (`arXiv:2105.06128`), proved in Lean
with standard Lean axioms.

It defines `bernsteinCenter k G` (`𝔷(G)`), `forgetfulEndAlgebra k G` (`𝔄(G)`), and `thetaAlgHom`
(`Θ`), proves the mutual centralizer and coset-extension lemmas, and establishes `thetaAlgEquiv`
(`prop:Pos`) and `bernsteinCenterEquivEndBiRegular` (`cor:B`).

## Source correspondence

* `main.tex`:
  * Section 2 (first part): `bernsteinCenter`, `forgetfulEndAlgebra`, `thetaAlgHom`,
    `thetaAlgEquiv` (`prop:Pos`), `bernsteinCenterEquivEndBiRegular` (`cor:B`).
  * Section 7 (Appendix): `thetaAlgHom_injective`, `end_ccSmoothLeft_comm_end_ccSmoothRight`
    (`lem:A1`), `exists_end_ccSmoothLeft_restricts_coset` (`lem:A2`), `positselskiExtend`
    (Steps 1–6), `thetaAlgHom_surjective`.

-/
public section

open CategoryTheory
open scoped Pointwise Topology

universe u v w

namespace Papers.arxiv_2105_06128

/-! ### 5. The Bernstein Center `𝔷(G)`, `𝔄(G)`, and the Map `Θ` -/

section BernsteinAndForgetful
variable (k : Type u) (G : Type v) [CommRing k] [Group G] [TopologicalSpace G]

/-- The Bernstein center `𝔷(G) = CatCenter (ModG k G)` of the abelian category `ModG k G`. -/
abbrev bernsteinCenter : Type (max u v + 1) := CategoryTheory.CatCenter (ModG k G)

/-- The forgetful functor `ModG k G ⥤ ModuleCat.{max u v} k`. -/
@[expose] def forgetToModuleCat : ModG k G ⥤ ModuleCat.{max u v} k where
  obj V := ModuleCat.of k V.obj.V
  map f := ModuleCat.ofHom f.hom.hom.toLinearMap
  map_id _ := ModuleCat.hom_ext rfl; map_comp _ _ := ModuleCat.hom_ext rfl

instance : (forgetToModuleCat k G).Faithful where
  map_injective h := Rep.Smooth.hom_ext_apply fun v ↦
    congrArg (fun φ : ModuleCat.of k _ ⟶ ModuleCat.of k _ ↦ φ v) h
instance : (forgetToModuleCat k G).Additive where map_add := ModuleCat.hom_ext rfl
instance : (forgetToModuleCat k G).Linear k where map_smul _ _ := ModuleCat.hom_ext rfl

/-- The `k`-algebra `𝔄(G) = End(forgetToModuleCat k G)` of natural `k`-linear endomorphisms of
the forgetful functor `ModG k G ⥤ ModuleCat k`. -/
abbrev forgetfulEndAlgebra : Type (max u v + 1) :=
  CategoryTheory.End (forgetToModuleCat k G)

/-- The canonical injective `k`-algebra embedding `𝔷(G) ↪ 𝔄(G)`. -/
@[expose] def bernsteinCenterToForgetfulEnd :
    bernsteinCenter k G →ₐ[k] forgetfulEndAlgebra k G where
  toFun z := End.of
    { app := fun V ↦ (forgetToModuleCat k G).map (z.app V)
      naturality := fun {_V _W} f ↦ by
        rw [← Functor.map_comp, ← Functor.map_comp]; congr 1; exact z.asHom.naturality f }
  map_one' := by ext V x; rfl
  map_mul' _ _ := by ext V x; rfl
  map_zero' := by ext V x; rfl
  map_add' _ _ := by ext V x; rfl
  commutes' c := by
    ext V x; rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; rfl

theorem bernsteinCenterToForgetfulEnd_injective :
    Function.Injective (bernsteinCenterToForgetfulEnd k G) := fun z₁ z₂ h ↦
  CatCenter.ext z₁ z₂ fun V ↦ Rep.Smooth.hom_ext_apply fun v ↦
    congrArg (fun T : forgetfulEndAlgebra k G ↦ (T.asHom.app V).hom v) h

/-- The `G`-action of a fixed `g : G` as an element of `𝔄(G)`. -/
@[expose] def groupActionForgetfulEnd (g : G) : forgetfulEndAlgebra k G :=
  End.of
    { app := fun V ↦ ModuleCat.ofHom (V.obj.ρ g)
      naturality := fun {_V _W} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun v ↦
        (Rep.hom_comm_apply f.hom g v).symm }

theorem mem_range_bernsteinCenterToForgetfulEnd_iff (T : forgetfulEndAlgebra k G) :
    T ∈ Set.range (bernsteinCenterToForgetfulEnd k G) ↔
      ∀ g : G, T * groupActionForgetfulEnd k G g = groupActionForgetfulEnd k G g * T := by
  refine ⟨fun ⟨z, hz⟩ g ↦ ?_, fun hcomm ↦ ?_⟩
  · subst hz; ext V v
    change (z.app V).hom.hom (V.obj.ρ g v) = V.obj.ρ g ((z.app V).hom.hom v)
    exact (Rep.hom_comm_apply (z.app V).hom g v)
  · let z : bernsteinCenter k G := End.of
      { app := fun V ↦ ObjectProperty.homMk <| Rep.ofHom
          { toLinearMap := (T.asHom.app V).hom
            isIntertwining' := fun g ↦ LinearMap.ext fun v ↦
              congrArg (fun S : forgetfulEndAlgebra k G ↦ (S.asHom.app V).hom v) (hcomm g) }
        naturality := fun {V W} f ↦ Rep.Smooth.hom_ext_apply fun v ↦
          congrArg (fun φ : ModuleCat.of k V.obj.V ⟶ ModuleCat.of k W.obj.V ↦ φ v)
            (T.asHom.naturality f) }
    exact ⟨z, by ext V v; rfl⟩

section Theta
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- The canonical `k`-algebra homomorphism `Θ : 𝔄(G) → End_{Mod(G_r)}(C_c^∞(G, k))` evaluating
a natural endomorphism at `ccSmoothLeftObj k G`. -/
@[expose] def thetaAlgHom :
    forgetfulEndAlgebra k G →ₐ[k] CategoryTheory.End (ccSmoothRightObj k G) where
  toFun T := End.of <| ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := (T.asHom.app (ccSmoothLeftObj k G)).hom
      isIntertwining' := fun g ↦ LinearMap.ext fun F ↦ congrArg
        (fun φ : ModuleCat.of k (SmoothCompactlySupported G k) ⟶
            ModuleCat.of k (SmoothCompactlySupported G k) ↦ φ F)
        (T.asHom.naturality (rightTranslateHom k G g)) }
  map_one' := by ext F; rfl
  map_mul' _ _ := by ext F; rfl
  map_zero' := by ext F; rfl
  map_add' _ _ := by ext F; rfl
  commutes' c := by ext F; rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; rfl

@[simp] theorem thetaAlgHom_apply_apply (T : forgetfulEndAlgebra k G)
    (F : SmoothCompactlySupported G k) :
    (thetaAlgHom k G T).asHom.hom.hom F = (T.asHom.app (ccSmoothLeftObj k G)).hom F := rfl
@[simp] theorem thetaAlgHom_groupActionForgetfulEnd (g : G) :
    thetaAlgHom k G (groupActionForgetfulEnd k G g) = End.of (leftTranslateHom k G g) := by
  ext F; rfl

/-- Injectivity of `Θ : 𝔄(G) → End_{Mod(G_r)}(C_c^∞(G, k))`. -/
theorem thetaAlgHom_injective : Function.Injective (thetaAlgHom k G) := by
  rw [injective_iff_map_eq_zero]; intro T hT
  have hTcc : (T.asHom.app (ccSmoothLeftObj k G)).hom = 0 := by
    ext F; exact congrArg (fun S : CategoryTheory.End (ccSmoothRightObj k G) ↦ S.asHom.hom.hom F) hT
  ext V v
  obtain ⟨U, hUc, φ, hφv⟩ := exists_compact_openSubgroup_frobenius k G V v
  let cU : (ccCosetObj k G U).obj.V :=
    ⟨charFunLeftCoset k 1 U hUc, charFunLeftCoset_mem_ccCosetSubrep 1 U hUc⟩
  have hTcoset : (T.asHom.app (ccCosetObj k G U)).hom cU = 0 := by
    apply Subtype.ext
    have hnat := congrArg
      (fun ψ : (forgetToModuleCat k G).obj (ccCosetObj k G U) ⟶
          (forgetToModuleCat k G).obj (ccSmoothLeftObj k G) ↦ ψ.hom cU)
      (T.asHom.naturality (ccCosetSubtype k G U))
    change (T.asHom.app (ccSmoothLeftObj k G)).hom ((ccCosetSubtype k G U).hom.hom cU) =
      (ccCosetSubtype k G U).hom.hom ((T.asHom.app (ccCosetObj k G U)).hom cU) at hnat
    have h0 : (T.asHom.app (ccSmoothLeftObj k G)).hom ((ccCosetSubtype k G U).hom.hom cU) = 0 :=
      congrArg (fun L : SmoothCompactlySupported G k →ₗ[k] SmoothCompactlySupported G k ↦
        L ((ccCosetSubtype k G U).hom.hom cU)) hTcc
    rw [h0] at hnat
    change 0 = (ccCosetSubrep k G U).subtype ((T.asHom.app (ccCosetObj k G U)).hom cU) at hnat
    rw [Subrepresentation.coe_subtype] at hnat; exact hnat.symm
  have hnatV := congrArg
    (fun ψ : (forgetToModuleCat k G).obj (ccCosetObj k G U) ⟶ (forgetToModuleCat k G).obj V ↦
      ψ.hom cU) (T.asHom.naturality φ)
  change (T.asHom.app V).hom (φ.hom.hom cU) =
    φ.hom.hom ((T.asHom.app (ccCosetObj k G U)).hom cU) at hnatV
  have hT0 : (T.asHom.app V).hom (φ.hom.hom cU) = 0 :=
    hnatV.trans ((congrArg φ.hom.hom hTcoset).trans (map_zero φ.hom.hom))
  exact (congrArg (fun w : V.obj.V ↦ (T.asHom.app V).hom w) hφv.symm).trans hT0
end Theta
end BernsteinAndForgetful

/-! ### 6. Appendix: Positselski's Theorem (`lem:A1`, `lem:A2`, Steps 1–6, `prop:Pos`, `cor:B`) -/

section PositselskiTheorem
variable {k : Type u} {G : Type v} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

section LemmaA1
private def conjCompactOpen (U : OpenSubgroup G) (x : G) : OpenSubgroup G :=
  U.comap (MulAut.conj x⁻¹ : G →* G) (IsTopologicalGroup.continuous_conj x⁻¹)
private lemma mem_conjCompactOpen {U : OpenSubgroup G} {x y : G} :
    y ∈ conjCompactOpen U x ↔ x⁻¹ * y * x ∈ U := by
  change (MulAut.conj x⁻¹) y ∈ U ↔ _; simp
private theorem isCompact_conjCompactOpen {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    (x : G) : IsCompact ((conjCompactOpen U x : OpenSubgroup G) : Set G) := by
  have heq : (conjCompactOpen U x : Set G) = (fun u : G ↦ x * u * x⁻¹) '' (U : Set G) := by
    ext y; simp only [SetLike.mem_coe, mem_conjCompactOpen, Set.mem_image]
    exact ⟨fun hy ↦ ⟨x⁻¹ * y * x, hy, by group⟩, fun ⟨u, hu, hy⟩ ↦ by subst hy; simpa [mul_assoc]⟩
  rw [heq]; exact hU.image ((continuous_const.mul continuous_id).mul continuous_const)

variable [TotallyDisconnectedSpace G]
private theorem leftRegularRep_charFun_eq (x : G) (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) :
    leftRegularRep k G x (SmoothCompactlySupported.charFun k (U : Set G) U.isOpen hU) =
      charFunLeftCoset k x U hU := by
  rw [← charFunLeftCoset_one, leftRegularRep_charFunLeftCoset, mul_one]
private theorem rightRegularRep_charFunLeftCoset_conj_eq (h x : G) (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) :
    rightRegularRep k G x⁻¹ (charFunLeftCoset k h (conjCompactOpen U x)
        (isCompact_conjCompactOpen hU x)) = charFunLeftCoset k (h * x) U hU := by
  classical
  ext y
  rw [rightRegularRep_apply, charFunLeftCoset_apply, charFunLeftCoset_apply]
  simp only [mem_conjCompactOpen, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
private theorem rightRegularRep_mul_inv_charFunLeftCoset_conj_eq (h x g : G) (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) :
    rightRegularRep k G (x * g)⁻¹ (charFunLeftCoset k h (conjCompactOpen U x)
        (isCompact_conjCompactOpen hU x)) =
      leftRegularRep k G (h * x) (charFunRightCoset k U hU g) := by
  classical
  ext y
  rw [rightRegularRep_apply, charFunLeftCoset_apply, leftRegularRep_apply, charFunRightCoset_apply]
  simp only [mem_conjCompactOpen, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

variable [LocallyCompactSpace G]
/-- **Lemma A.1**: Every `G_ℓ`-equivariant endomorphism of `C_c^∞(G, k)` commutes with every
`G_r`-equivariant endomorphism of `C_c^∞(G, k)`. -/
theorem end_ccSmoothLeft_comm_end_ccSmoothRight
    (α : CategoryTheory.End (ccSmoothLeftObj k G))
    (β : CategoryTheory.End (ccSmoothRightObj k G)) :
    β.asHom.hom.hom.toLinearMap.comp α.asHom.hom.hom.toLinearMap =
      α.asHom.hom.hom.toLinearMap.comp β.asHom.hom.hom.toLinearMap := by
  have hα : ∀ g : G, ∀ F, α.asHom.hom.hom (leftRegularRep k G g F) =
      leftRegularRep k G g (α.asHom.hom.hom F) := fun g F ↦ Rep.hom_comm_apply α.asHom.hom g F
  have hβ : ∀ g : G, ∀ F, β.asHom.hom.hom (rightRegularRep k G g F) =
      rightRegularRep k G g (β.asHom.hom.hom F) := fun g F ↦ Rep.hom_comm_apply β.asHom.hom g F
  refine LinearMap.ext fun F ↦ ?_; dsimp only [LinearMap.comp_apply]
  obtain ⟨U, hUc, hFU⟩ := exists_compact_openSubgroup_rightInv F
  obtain ⟨s, _, hs⟩ := exists_finset_sum_charFunLeftCoset U hUc F hFU
  rw [hs, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [map_smul, map_smul, map_smul, map_smul]; congr 1
  let cU := SmoothCompactlySupported.charFun k (U : Set G) U.isOpen hUc
  have hαU_inv : ∀ u ∈ U, leftRegularRep k G u (α.asHom.hom.hom cU) = α.asHom.hom.hom cU := by
    intro u hu; rw [← hα u cU]; congr 1
    classical
    ext y; dsimp only [cU]
    rw [leftRegularRep_apply, SmoothCompactlySupported.charFun_apply,
      SmoothCompactlySupported.charFun_apply]
    have heq : u⁻¹ * y ∈ U ↔ y ∈ U :=
      ⟨fun h ↦ by simpa using U.mul_mem hu h, fun h ↦ U.mul_mem (U.inv_mem hu) h⟩
    simp only [SetLike.mem_coe, heq]
  obtain ⟨s₁, hs₁⟩ := exists_finset_sum_charFunRightCoset U hUc (α.asHom.hom.hom cU) hαU_inv
  let Ux := conjCompactOpen U x
  have hUxc : IsCompact (Ux : Set G) := isCompact_conjCompactOpen hUc x
  let cUx := SmoothCompactlySupported.charFun k (Ux : Set G) Ux.isOpen hUxc
  have hβUx_inv : β.asHom.hom.hom cUx ∈ ccCosetSubrep k G Ux := fun u hu ↦ by
    classical
    rw [← hβ u cUx]; congr 1; ext y; dsimp only [cUx]
    rw [rightRegularRep_apply, SmoothCompactlySupported.charFun_apply,
      SmoothCompactlySupported.charFun_apply]
    have heq : y * u ∈ Ux ↔ y ∈ Ux :=
      ⟨fun h ↦ by simpa using Ux.mul_mem h (Ux.inv_mem hu), fun h ↦ Ux.mul_mem h hu⟩
    simp only [SetLike.mem_coe, heq]
  obtain ⟨s₂, _, hs₂⟩ := exists_finset_sum_charFunLeftCoset Ux hUxc (β.asHom.hom.hom cUx) hβUx_inv
  have hcharL : ∀ g : G, leftRegularRep k G x (charFunRightCoset k U hUc g) =
      rightRegularRep k G (x * g)⁻¹ cUx := fun g ↦ by
    have h0 := rightRegularRep_mul_inv_charFunLeftCoset_conj_eq (k := k) 1 x g U hUc
    rw [one_mul, charFunLeftCoset_one] at h0; exact h0.symm
  have hconj1 : rightRegularRep k G x⁻¹ cUx = charFunLeftCoset k x U hUc := by
    have h0 := rightRegularRep_charFunLeftCoset_conj_eq (k := k) 1 x U hUc
    rwa [one_mul, charFunLeftCoset_one] at h0
  have hLHS : β.asHom.hom.hom (α.asHom.hom.hom (charFunLeftCoset k x U hUc)) =
      ∑ g ∈ s₁, ∑ h ∈ s₂, ((α.asHom.hom.hom cU) g * (β.asHom.hom.hom cUx) h) •
        leftRegularRep k G (h * x) (charFunRightCoset k U hUc g) := by
    rw [← leftRegularRep_charFun_eq x U hUc, hα x cU]; conv_lhs => rw [hs₁]
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_smul, map_smul, hcharL g, hβ (x * g)⁻¹ cUx]; conv_lhs => rw [hs₂]
    rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [map_smul, smul_smul, rightRegularRep_mul_inv_charFunLeftCoset_conj_eq h x g U hUc]
  have hRHS : α.asHom.hom.hom (β.asHom.hom.hom (charFunLeftCoset k x U hUc)) =
      ∑ g ∈ s₁, ∑ h ∈ s₂, ((α.asHom.hom.hom cU) g * (β.asHom.hom.hom cUx) h) •
        leftRegularRep k G (h * x) (charFunRightCoset k U hUc g) := by
    rw [← hconj1, hβ x⁻¹ cUx]; conv_lhs => rw [hs₂]
    rw [map_sum, map_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [map_smul, map_smul, rightRegularRep_charFunLeftCoset_conj_eq h x U hUc,
      ← leftRegularRep_charFun_eq (h * x) U hUc, hα (h * x) cU]
    conv_lhs => rw [hs₁]
    rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_smul, smul_smul, mul_comm ((α.asHom.hom.hom cU) g)]
  exact hLHS.trans hRHS.symm

variable (k G)
/-- Subalgebra of `Module.End k (SmoothCompactlySupported G k)` of `G_ℓ`-equivariant maps. -/
def leftEquivariantEndSubalgebra : Subalgebra k (Module.End k (SmoothCompactlySupported G k)) where
  carrier := {α | ∀ g : G, ∀ F, α (leftRegularRep k G g F) = leftRegularRep k G g (α F)}
  mul_mem' {α₁ α₂} h₁ h₂ g F := by simp [h₁ g, h₂ g]
  one_mem' _ _ := rfl
  add_mem' {α₁ α₂} h₁ h₂ g F := by simp [h₁ g, h₂ g, map_add]
  zero_mem' g _ := by simp
  algebraMap_mem' c g F := by simp [Algebra.algebraMap_eq_smul_one]

/-- Subalgebra of `Module.End k (SmoothCompactlySupported G k)` of `G_r`-equivariant maps. -/
def rightEquivariantEndSubalgebra : Subalgebra k (Module.End k (SmoothCompactlySupported G k)) where
  carrier := {β | ∀ g : G, ∀ F, β (rightRegularRep k G g F) = rightRegularRep k G g (β F)}
  mul_mem' {β₁ β₂} h₁ h₂ g F := by simp [h₁ g, h₂ g]
  one_mem' _ _ := rfl
  add_mem' {β₁ β₂} h₁ h₂ g F := by simp [h₁ g, h₂ g, map_add]
  zero_mem' g _ := by simp
  algebraMap_mem' c g F := by simp [Algebra.algebraMap_eq_smul_one]

variable {k G}
/-- **Lemma A.1** (mutual centralizer form): inside `End_k(C_c^∞(G, k))`, the centralizer of
`End_{Mod(G_ℓ)}(C_c^∞(G, k))` equals `End_{Mod(G_r)}(C_c^∞(G, k))`. -/
theorem centralizer_leftEquivariantEndSubalgebra :
    Subalgebra.centralizer k (leftEquivariantEndSubalgebra k G :
        Set (Module.End k (SmoothCompactlySupported G k))) = rightEquivariantEndSubalgebra k G := by
  ext β; rw [Subalgebra.mem_centralizer_iff]; constructor
  · intro h g F
    have hr : (rightRegularRep k G g : Module.End k (SmoothCompactlySupported G k)) ∈
        leftEquivariantEndSubalgebra k G := fun x F' ↦
      (leftRegularRep_comm_rightRegularRep x g F').symm
    exact (congrArg (fun f : Module.End k (SmoothCompactlySupported G k) ↦ f F) (h _ hr)).symm
  · intro h α hα
    let α' : CategoryTheory.End (ccSmoothLeftObj k G) := End.of <| ObjectProperty.homMk <|
      Rep.ofHom { toLinearMap := α, isIntertwining' := fun g ↦ LinearMap.ext fun F ↦ hα g F }
    let β' : CategoryTheory.End (ccSmoothRightObj k G) := End.of <| ObjectProperty.homMk <|
      Rep.ofHom { toLinearMap := β, isIntertwining' := fun g ↦ LinearMap.ext fun F ↦ h g F }
    exact (end_ccSmoothLeft_comm_end_ccSmoothRight α' β').symm

/-- **Lemma A.1** (mutual centralizer form): inside `End_k(C_c^∞(G, k))`, the centralizer of
`End_{Mod(G_r)}(C_c^∞(G, k))` equals `End_{Mod(G_ℓ)}(C_c^∞(G, k))`. -/
theorem centralizer_rightEquivariantEndSubalgebra :
    Subalgebra.centralizer k (rightEquivariantEndSubalgebra k G :
        Set (Module.End k (SmoothCompactlySupported G k))) = leftEquivariantEndSubalgebra k G := by
  ext α; rw [Subalgebra.mem_centralizer_iff]; constructor
  · intro h g F
    have hl : (leftRegularRep k G g : Module.End k (SmoothCompactlySupported G k)) ∈
        rightEquivariantEndSubalgebra k G := fun x F' ↦ leftRegularRep_comm_rightRegularRep g x F'
    exact (congrArg (fun f : Module.End k (SmoothCompactlySupported G k) ↦ f F) (h _ hl)).symm
  · intro h β hβ
    let α' : CategoryTheory.End (ccSmoothLeftObj k G) := End.of <| ObjectProperty.homMk <|
      Rep.ofHom { toLinearMap := α, isIntertwining' := fun g ↦ LinearMap.ext fun F ↦ h g F }
    let β' : CategoryTheory.End (ccSmoothRightObj k G) := End.of <| ObjectProperty.homMk <|
      Rep.ofHom { toLinearMap := β, isIntertwining' := fun g ↦ LinearMap.ext fun F ↦ hβ g F }
    exact end_ccSmoothLeft_comm_end_ccSmoothRight α' β'
end LemmaA1

section LemmaA2
variable [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
/-- **Lemma A.2**: For any compact open subgroups `U₁, U₂ ≤ G`, every morphism
`ρ : C_c(G/U₁, k) ⟶ C_c(G/U₂, k)` in `ModG k G` extends to a `G_ℓ`-equivariant endomorphism
`ρ̃ : C_c^∞(G, k) ⟶ C_c^∞(G, k)`. -/
theorem exists_end_ccSmoothLeft_restricts_coset {U₁ U₂ : OpenSubgroup G}
    (hU₁ : IsCompact (U₁ : Set G)) (_hU₂ : IsCompact (U₂ : Set G))
    (ρ : ccCosetObj k G U₁ ⟶ ccCosetObj k G U₂) :
    ∃ ρtilde : ccSmoothLeftObj k G ⟶ ccSmoothLeftObj k G,
      ccCosetSubtype k G U₁ ≫ ρtilde = ρ ≫ ccCosetSubtype k G U₂ := by
  let cU₁ : (ccCosetObj k G U₁).obj.V :=
    ⟨charFunLeftCoset k 1 U₁ hU₁, charFunLeftCoset_mem_ccCosetSubrep 1 U₁ hU₁⟩
  let w : SmoothCompactlySupported G k := (ρ.hom.hom cU₁).1
  have hw_inv : ∀ u ∈ U₁, leftRegularRep k G u w = w := fun u hu ↦ by
    have hinter := Rep.hom_comm_apply ρ.hom u cU₁
    have hcu : (ccCosetObj k G U₁).obj.ρ u cU₁ = cU₁ := Subtype.ext <| by
      classical
      change leftRegularRep k G u (charFunLeftCoset k 1 U₁ hU₁) = charFunLeftCoset k 1 U₁ hU₁
      rw [leftRegularRep_charFunLeftCoset, mul_one]; ext y
      rw [charFunLeftCoset_apply, charFunLeftCoset_apply, inv_one, one_mul]
      have heq : u⁻¹ * y ∈ U₁ ↔ y ∈ U₁ :=
        ⟨fun h ↦ by simpa using U₁.mul_mem hu h, fun h ↦ U₁.mul_mem (U₁.inv_mem hu) h⟩
      simp only [heq]
    exact congrArg Subtype.val (hinter.symm.trans (congrArg ρ.hom.hom hcu))
  obtain ⟨s, hs⟩ := exists_finset_sum_charFunRightCoset U₁ hU₁ w hw_inv
  let ρtildeLin : SmoothCompactlySupported G k →ₗ[k] SmoothCompactlySupported G k :=
    ∑ g ∈ s, w g • rightRegularRep k G g⁻¹
  let ρtilde : ccSmoothLeftObj k G ⟶ ccSmoothLeftObj k G := ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := ρtildeLin
      isIntertwining' := fun x ↦ LinearMap.ext fun F ↦ by
        simp only [ρtildeLin, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
          LinearMap.smul_apply, map_sum, map_smul]
        exact Finset.sum_congr rfl fun g _ ↦ by
          congr 1; exact (leftRegularRep_comm_rightRegularRep x g⁻¹ F).symm }
  refine ⟨ρtilde, Rep.Smooth.hom_ext_apply fun F ↦ ?_⟩
  obtain ⟨t, _, ht⟩ := exists_finset_sum_charFunLeftCoset U₁ hU₁ F.1 F.2
  let fchar : G → (ccCosetObj k G U₁).obj.V := fun x ↦
    ⟨charFunLeftCoset k x U₁ hU₁, charFunLeftCoset_mem_ccCosetSubrep x U₁ hU₁⟩
  have hF_eq : F = ∑ x ∈ t, F.1 x • fchar x := Subtype.ext <| by
    rw [ccCosetObj_coe_finset_sum_smul]; exact ht
  rw [hF_eq, map_sum, map_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, map_smul]; congr 1
  have hfx : fchar x = (ccCosetObj k G U₁).obj.ρ x cU₁ := Subtype.ext <| by
    change charFunLeftCoset k x U₁ hU₁ = leftRegularRep k G x (charFunLeftCoset k 1 U₁ hU₁)
    rw [leftRegularRep_charFunLeftCoset, mul_one]
  change ρtilde.hom.hom ((ccCosetSubtype k G U₁).hom.hom (fchar x)) =
    (ccCosetSubtype k G U₂).hom.hom (ρ.hom.hom (fchar x))
  rw [hfx]
  have h1 := Rep.hom_comm_apply (ccCosetSubtype k G U₁).hom x cU₁
  have h2 := Rep.hom_comm_apply ρ.hom x cU₁
  have h3 := Rep.hom_comm_apply (ccCosetSubtype k G U₂).hom x (ρ.hom.hom cU₁)
  change (ccCosetSubtype k G U₁).hom.hom (((ccCosetObj k G U₁).obj.ρ x) cU₁) =
    leftRegularRep k G x ((ccCosetSubtype k G U₁).hom.hom cU₁) at h1
  change ρ.hom.hom (((ccCosetObj k G U₁).obj.ρ x) cU₁) =
    (ccCosetObj k G U₂).obj.ρ x (ρ.hom.hom cU₁) at h2
  change (ccCosetSubtype k G U₂).hom.hom (((ccCosetObj k G U₂).obj.ρ x) (ρ.hom.hom cU₁)) =
    leftRegularRep k G x ((ccCosetSubtype k G U₂).hom.hom (ρ.hom.hom cU₁)) at h3
  rw [h1, h2, h3, Rep.hom_comm_apply ρtilde.hom x ((ccCosetSubtype k G U₁).hom.hom cU₁)]
  congr 1
  have hsub1 : (ccCosetSubtype k G U₁).hom.hom cU₁ = cU₁.1 := by
    change (ccCosetSubrep k G U₁).subtype cU₁ = _; rw [Subrepresentation.coe_subtype]
  have hsub2 : (ccCosetSubtype k G U₂).hom.hom (ρ.hom.hom cU₁) = w := by
    change (ccCosetSubrep k G U₂).subtype (ρ.hom.hom cU₁) = _; rw [Subrepresentation.coe_subtype]
  rw [hsub1, hsub2]; change ρtildeLin cU₁.1 = w
  simp only [ρtildeLin, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
  conv_rhs => rw [hs]
  refine Finset.sum_congr rfl fun g _ ↦ congrArg (w g • ·) ?_
  classical
  ext y
  change (charFunLeftCoset k 1 U₁ hU₁) (y * g⁻¹) = charFunRightCoset k U₁ hU₁ g y
  rw [charFunLeftCoset_apply, charFunRightCoset_apply, inv_one, one_mul]
end LemmaA2

section PositselskiSteps
variable [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
private noncomputable def cosetResEnd (T : CategoryTheory.End (ccSmoothRightObj k G))
    (U : OpenSubgroup G) : (ccCosetObj k G U).obj.V →ₗ[k] (ccCosetObj k G U).obj.V where
  toFun F := ⟨T.asHom.hom.hom F.1, fun u hu ↦ by
    have hinter := Rep.hom_comm_apply T.asHom.hom u F.1
    change T.asHom.hom.hom (rightRegularRep k G u F.1) = rightRegularRep k G u (T.asHom.hom.hom F.1)
      at hinter
    rw [← hinter, F.2 u hu]⟩
  map_add' _ _ := Subtype.ext (map_add T.asHom.hom.hom _ _)
  map_smul' c _ := Subtype.ext (map_smul T.asHom.hom.hom c _)

private theorem cosetResEnd_comm_cosetHom (T : CategoryTheory.End (ccSmoothRightObj k G))
    {U₁ U₂ : OpenSubgroup G} (hU₁ : IsCompact (U₁ : Set G)) (hU₂ : IsCompact (U₂ : Set G))
    (ρ : ccCosetObj k G U₁ ⟶ ccCosetObj k G U₂) :
    (cosetResEnd T U₂).comp ρ.hom.hom.toLinearMap =
      ρ.hom.hom.toLinearMap.comp (cosetResEnd T U₁) := by
  obtain ⟨ρtilde, hρ⟩ := exists_end_ccSmoothLeft_restricts_coset hU₁ hU₂ ρ
  have hcomm := end_ccSmoothLeft_comm_end_ccSmoothRight (End.of ρtilde) T
  refine LinearMap.ext fun F ↦ Subtype.ext ?_
  have hsub : ∀ {W : OpenSubgroup G} (x : (ccCosetObj k G W).obj.V),
      (ccCosetSubtype k G W).hom.hom x = x.1 := fun {W} x ↦ by
    change (ccCosetSubrep k G W).subtype x = x.1; rw [Subrepresentation.coe_subtype]
  have h1 : (ρ.hom.hom F).1 = ρtilde.hom.hom F.1 := by
    have := congrArg (fun ψ : ccCosetObj k G U₁ ⟶ ccSmoothLeftObj k G ↦ ψ.hom.hom F) hρ.symm
    change (ccCosetSubtype k G U₂).hom.hom (ρ.hom.hom F) =
      ρtilde.hom.hom ((ccCosetSubtype k G U₁).hom.hom F) at this
    rwa [hsub, hsub] at this
  have h2 : (ρ.hom.hom (cosetResEnd T U₁ F)).1 = ρtilde.hom.hom (T.asHom.hom.hom F.1) := by
    have := congrArg (fun ψ : ccCosetObj k G U₁ ⟶ ccSmoothLeftObj k G ↦
      ψ.hom.hom (cosetResEnd T U₁ F)) hρ.symm
    change (ccCosetSubtype k G U₂).hom.hom (ρ.hom.hom (cosetResEnd T U₁ F)) =
      ρtilde.hom.hom ((ccCosetSubtype k G U₁).hom.hom (cosetResEnd T U₁ F)) at this
    rwa [hsub, hsub] at this
  change T.asHom.hom.hom (ρ.hom.hom F).1 = (ρ.hom.hom (cosetResEnd T U₁ F)).1
  rw [h1, h2]; exact LinearMap.congr_fun hcomm F.1

private theorem cosetResEnd_comm_ccSmoothLeftHom (T : CategoryTheory.End (ccSmoothRightObj k G))
    {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    (φ : ccCosetObj k G U ⟶ ccSmoothLeftObj k G) :
    T.asHom.hom.hom.toLinearMap.comp φ.hom.hom.toLinearMap =
      φ.hom.hom.toLinearMap.comp (cosetResEnd T U) := by
  let cU : (ccCosetObj k G U).obj.V :=
    ⟨charFunLeftCoset k 1 U hU, charFunLeftCoset_mem_ccCosetSubrep 1 U hU⟩
  obtain ⟨W, hWc, hW⟩ := exists_compact_openSubgroup_rightInv (φ.hom.hom cU)
  have hmemW : ∀ F : (ccCosetObj k G U).obj.V, φ.hom.hom F ∈ ccCosetSubrep k G W := fun F ↦ by
    obtain ⟨s, _, hs⟩ := exists_finset_sum_charFunLeftCoset U hU F.1 F.2
    let fchar : G → (ccCosetObj k G U).obj.V := fun x ↦
      ⟨charFunLeftCoset k x U hU, charFunLeftCoset_mem_ccCosetSubrep x U hU⟩
    have hF_eq : F = ∑ x ∈ s, F.1 x • fchar x := Subtype.ext <| by
      rw [ccCosetObj_coe_finset_sum_smul]; exact hs
    rw [hF_eq, map_sum]; refine (ccCosetSubrep k G W).toSubmodule.sum_mem fun x _ ↦ ?_
    rw [map_smul]; refine (ccCosetSubrep k G W).toSubmodule.smul_mem (F.1 x) ?_
    have hfx : fchar x = (ccCosetObj k G U).obj.ρ x cU := Subtype.ext <| by
      change charFunLeftCoset k x U hU = leftRegularRep k G x (charFunLeftCoset k 1 U hU)
      rw [leftRegularRep_charFunLeftCoset, mul_one]
    rw [hfx]
    have hcomm := Rep.hom_comm_apply φ.hom x cU
    change φ.hom.hom (((ccCosetObj k G U).obj.ρ x) cU) = leftRegularRep k G x (φ.hom.hom cU)
      at hcomm
    rw [hcomm]; exact (ccCosetSubrep k G W).apply_mem_toSubmodule x hW
  let φ' : ccCosetObj k G U ⟶ ccCosetObj k G W :=
    ObjectProperty.homMk <| Rep.ofHom
      { toLinearMap :=
          { toFun := fun F ↦ ⟨φ.hom.hom F, hmemW F⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add φ.hom.hom _ _)
            map_smul' := fun c _ ↦ Subtype.ext (map_smul φ.hom.hom c _) }
        isIntertwining' := fun g ↦ LinearMap.ext fun F ↦ Subtype.ext <| by
          change φ.hom.hom ((ccCosetObj k G U).obj.ρ g F) = leftRegularRep k G g (φ.hom.hom F)
          exact Rep.hom_comm_apply φ.hom g F }
  refine LinearMap.ext fun F ↦ ?_
  exact congrArg Subtype.val (LinearMap.congr_fun (cosetResEnd_comm_cosetHom T hU hWc φ') F)

private noncomputable abbrev ccCosetDirectSumObj {ι : Type (max u v)} (U : ι → OpenSubgroup G) :
    ModG k G :=
  ⟨Rep.of (Representation.directSum (V := fun i ↦ (ccCosetObj k G (U i)).obj.V)
      fun i ↦ (ccCosetObj k G (U i)).obj.ρ),
    Representation.isSmooth_directSum_iff.mpr fun i ↦ (ccCosetObj k G (U i)).property⟩

private noncomputable def ccCosetDirectSumInj {ι : Type (max u v)} [DecidableEq ι]
    (U : ι → OpenSubgroup G) (i : ι) : ccCosetObj k G (U i) ⟶ ccCosetDirectSumObj U :=
  ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := DirectSum.lof k ι (fun j ↦ (ccCosetObj k G (U j)).obj.V) i
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
        refine DirectSum.ext_component k fun j ↦ ?_
        change (DirectSum.lof k ι (fun j' ↦ (ccCosetObj k G (U j')).obj.V) i
            ((ccCosetObj k G (U i)).obj.ρ g x)) j =
          ((Representation.directSum (V := fun j' ↦ (ccCosetObj k G (U j')).obj.V)
              fun j' ↦ (ccCosetObj k G (U j')).obj.ρ) g
            (DirectSum.lof k ι (fun j' ↦ (ccCosetObj k G (U j')).obj.V) i x)) j
        rw [Representation.directSum_apply, DirectSum.lmap_apply]
        change (DirectSum.of (fun j' ↦ (ccCosetObj k G (U j')).obj.V) i
            ((ccCosetObj k G (U i)).obj.ρ g x)) j =
          (ccCosetObj k G (U j)).obj.ρ g
            ((DirectSum.of (fun j' ↦ (ccCosetObj k G (U j')).obj.V) i x) j)
        by_cases h : i = j
        · subst h
          have h1 : (DirectSum.of (fun j' ↦ (ccCosetObj k G (U j')).obj.V) i
              ((ccCosetObj k G (U i)).obj.ρ g x)) i = (ccCosetObj k G (U i)).obj.ρ g x :=
            DirectSum.of_eq_same i _
          have h2 : (DirectSum.of (fun j' ↦ (ccCosetObj k G (U j')).obj.V) i x) i = x :=
            DirectSum.of_eq_same i _
          rw [h1, h2]
        · have h1 : (DirectSum.of (fun j' ↦ (ccCosetObj k G (U j')).obj.V) i
              ((ccCosetObj k G (U i)).obj.ρ g x)) j = 0 :=
            DirectSum.of_eq_of_ne i j _ (Ne.symm h)
          have h2 : (DirectSum.of (fun j' ↦ (ccCosetObj k G (U j')).obj.V) i x) j = 0 :=
            DirectSum.of_eq_of_ne i j _ (Ne.symm h)
          rw [h1, h2, map_zero] }

private noncomputable def ccCosetDirectSumProj {ι : Type (max u v)}
    (U : ι → OpenSubgroup G) (i : ι) : ccCosetDirectSumObj U ⟶ ccCosetObj k G (U i) :=
  ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := DirectSum.component k ι (fun j ↦ (ccCosetObj k G (U j)).obj.V) i
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
        change DirectSum.component k ι (fun j ↦ (ccCosetObj k G (U j)).obj.V) i
            ((Representation.directSum (V := fun j ↦ (ccCosetObj k G (U j)).obj.V)
                fun j ↦ (ccCosetObj k G (U j)).obj.ρ) g x) =
          (ccCosetObj k G (U i)).obj.ρ g
            (DirectSum.component k ι (fun j ↦ (ccCosetObj k G (U j)).obj.V) i x)
        rw [Representation.directSum_apply]; rfl }

private noncomputable def ccCosetDirectSumDesc {ι : Type (max u v)} [DecidableEq ι]
    (U : ι → OpenSubgroup G) {V : ModG k G} (f : ∀ i, ccCosetObj k G (U i) ⟶ V) :
    ccCosetDirectSumObj U ⟶ V :=
  ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := DirectSum.toModule k ι V.obj.V fun i ↦ (f i).hom.hom.toLinearMap
      isIntertwining' := fun g ↦ DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply]
        rw [Representation.directSum_apply, DirectSum.lmap_lof, DirectSum.toModule_lof,
          DirectSum.toModule_lof]
        exact Rep.hom_comm_apply (f i).hom g x }

private theorem ccCosetDirectSum_hom_ext {ι : Type (max u v)} [DecidableEq ι]
    (U : ι → OpenSubgroup G) {V : ModG k G} {f g : ccCosetDirectSumObj (k := k) (G := G) U ⟶ V}
    (h : ∀ i, ccCosetDirectSumInj U i ≫ f = ccCosetDirectSumInj U i ≫ g) : f = g := by
  refine Rep.Smooth.hom_ext_apply fun y ↦ ?_
  have hlin : f.hom.hom.toLinearMap = g.hom.hom.toLinearMap := by
    refine DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun x ↦ ?_
    exact congrArg (fun ψ : ccCosetObj k G (U i) ⟶ V ↦ ψ.hom.hom x) (h i)
  exact LinearMap.congr_fun hlin y

private theorem ccCosetDirectSumInj_comp_desc {ι : Type (max u v)} [DecidableEq ι]
    (U : ι → OpenSubgroup G) {V : ModG k G} (f : ∀ i, ccCosetObj k G (U i) ⟶ V) (i : ι) :
    ccCosetDirectSumInj U i ≫ ccCosetDirectSumDesc U f = f i := by
  refine Rep.Smooth.hom_ext_apply fun m ↦ ?_
  change DirectSum.toModule k ι V.obj.V (fun j ↦ (f j).hom.hom.toLinearMap)
      (DirectSum.lof k ι (fun j ↦ (ccCosetObj k G (U j)).obj.V) i m) = (f i).hom.hom m
  rw [DirectSum.toModule_lof]; rfl

private noncomputable def directSumResEnd (T : CategoryTheory.End (ccSmoothRightObj k G))
    {ι : Type (max u v)} (U : ι → OpenSubgroup G) :
    (ccCosetDirectSumObj (k := k) (G := G) U).obj.V →ₗ[k]
      (ccCosetDirectSumObj (k := k) (G := G) U).obj.V :=
  DirectSum.lmap fun i ↦ cosetResEnd T (U i)

private theorem directSumResEnd_comm_hom (T : CategoryTheory.End (ccSmoothRightObj k G))
    {ι₁ ι₂ : Type (max u v)} {U₁ : ι₁ → OpenSubgroup G} {U₂ : ι₂ → OpenSubgroup G}
    (hU₁ : ∀ i, IsCompact (U₁ i : Set G)) (hU₂ : ∀ j, IsCompact (U₂ j : Set G))
    (γ : ccCosetDirectSumObj (k := k) (G := G) U₁ ⟶ ccCosetDirectSumObj (k := k) (G := G) U₂) :
    (directSumResEnd T U₂).comp γ.hom.hom.toLinearMap =
      γ.hom.hom.toLinearMap.comp (directSumResEnd T U₁) := by
  classical
  refine DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun x ↦ ?_
  refine DirectSum.ext_component k fun j ↦ ?_
  let γij : ccCosetObj k G (U₁ i) ⟶ ccCosetObj k G (U₂ j) :=
    ccCosetDirectSumInj U₁ i ≫ γ ≫ ccCosetDirectSumProj U₂ j
  have hx := LinearMap.congr_fun (cosetResEnd_comm_cosetHom T (hU₁ i) (hU₂ j) γij) x
  have h1 : (DirectSum.component k ι₂ (fun j' ↦ (ccCosetObj k G (U₂ j')).obj.V) j)
      (((directSumResEnd T U₂).comp γ.hom.hom.toLinearMap)
        ((DirectSum.lof k ι₁ (fun i' ↦ (ccCosetObj k G (U₁ i')).obj.V) i) x)) =
      cosetResEnd T (U₂ j) (γij.hom.hom x) := by
    change (directSumResEnd T U₂ (γ.hom.hom
      (DirectSum.lof k ι₁ (fun i' ↦ (ccCosetObj k G (U₁ i')).obj.V) i x))) j =
      cosetResEnd T (U₂ j) ((γ.hom.hom
        (DirectSum.lof k ι₁ (fun i' ↦ (ccCosetObj k G (U₁ i')).obj.V) i x)) j)
    exact DirectSum.lmap_apply _ _ j
  have h2 : (DirectSum.component k ι₂ (fun j' ↦ (ccCosetObj k G (U₂ j')).obj.V) j)
      ((γ.hom.hom.toLinearMap.comp (directSumResEnd T U₁))
        ((DirectSum.lof k ι₁ (fun i' ↦ (ccCosetObj k G (U₁ i')).obj.V) i) x)) =
      γij.hom.hom (cosetResEnd T (U₁ i) x) := by
    change (γ.hom.hom (directSumResEnd T U₁
      (DirectSum.lof k ι₁ (fun i' ↦ (ccCosetObj k G (U₁ i')).obj.V) i x))) j =
      (γ.hom.hom (DirectSum.lof k ι₁ (fun i' ↦ (ccCosetObj k G (U₁ i')).obj.V) i
        (cosetResEnd T (U₁ i) x))) j
    rw [directSumResEnd, DirectSum.lmap_lof]
  exact h1.trans (hx.trans h2.symm)

private structure CanonicalSurj (V : ModG k G) where
  ι : Type (max u v)
  U : ι → OpenSubgroup G
  hU : ∀ i, IsCompact (U i : Set G)
  β : ccCosetDirectSumObj (k := k) (G := G) U ⟶ V
  hβ : Function.Surjective β.hom.hom

private noncomputable def canonicalSurjOf (V : ModG k G) : CanonicalSurj (k := k) (G := G) V := by
  classical
  let U : V.obj.V → OpenSubgroup G := fun v ↦ (exists_compact_openSubgroup_frobenius k G V v).choose
  have hU : ∀ v, IsCompact (U v : Set G) := fun v ↦
    (exists_compact_openSubgroup_frobenius k G V v).choose_spec.choose
  let φ : ∀ v, ccCosetObj k G (U v) ⟶ V := fun v ↦
    (exists_compact_openSubgroup_frobenius k G V v).choose_spec.choose_spec.choose
  have hφ : ∀ v, (φ v).hom.hom
      ⟨charFunLeftCoset k 1 (U v) (hU v), charFunLeftCoset_mem_ccCosetSubrep 1 (U v) (hU v)⟩ = v :=
    fun v ↦ (exists_compact_openSubgroup_frobenius k G V v).choose_spec.choose_spec.choose_spec
  refine ⟨V.obj.V, U, hU, ccCosetDirectSumDesc U φ, fun v ↦ ?_⟩
  let e : (ccCosetObj k G (U v)).obj.V :=
    ⟨charFunLeftCoset k 1 (U v) (hU v), charFunLeftCoset_mem_ccCosetSubrep 1 (U v) (hU v)⟩
  refine ⟨DirectSum.lof k V.obj.V (fun i ↦ (ccCosetObj k G (U i)).obj.V) v e, ?_⟩
  change DirectSum.toModule k V.obj.V V.obj.V (fun w ↦ (φ w).hom.hom.toLinearMap)
    (DirectSum.lof k V.obj.V (fun i ↦ (ccCosetObj k G (U i)).obj.V) v e) = v
  rw [DirectSum.toModule_lof]; exact hφ v

private theorem directSumResEnd_maps_ker (T : CategoryTheory.End (ccSmoothRightObj k G))
    {V : ModG k G} (S : CanonicalSurj (k := k) (G := G) V) :
    LinearMap.ker S.β.hom.hom.toLinearMap ≤
      LinearMap.ker (S.β.hom.hom.toLinearMap.comp (directSumResEnd T S.U)) := by
  let K : ModG k G := Rep.Smooth.ofSubrepresentation (ccCosetDirectSumObj S.U) S.β.hom.hom.ker
  let SK := canonicalSurjOf (k := k) (G := G) K
  let incl : K ⟶ ccCosetDirectSumObj (k := k) (G := G) S.U :=
    ObjectProperty.homMk (Rep.ofHom S.β.hom.hom.ker.subtype)
  have hcomm := directSumResEnd_comm_hom T SK.hU S.hU (SK.β ≫ incl)
  intro x hx; obtain ⟨y, hy⟩ := SK.hβ ⟨x, hx⟩
  have hy' : (SK.β ≫ incl).hom.hom y = x := by
    change S.β.hom.hom.ker.subtype (SK.β.hom.hom y) = x
    rw [Subrepresentation.coe_subtype]; exact congrArg Subtype.val hy
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← hy']
  change S.β.hom.hom (directSumResEnd T S.U ((SK.β ≫ incl).hom.hom.toLinearMap y)) = 0
  have hstep := LinearMap.congr_fun hcomm y
  dsimp only [LinearMap.comp_apply] at hstep; rw [hstep]
  change S.β.hom.hom (S.β.hom.hom.ker.subtype (SK.β.hom.hom (directSumResEnd T SK.U y))) = 0
  rw [Subrepresentation.coe_subtype]; exact (SK.β.hom.hom (directSumResEnd T SK.U y)).2

private noncomputable def inducedEndOnTarget (T : CategoryTheory.End (ccSmoothRightObj k G))
    {V : ModG k G} (S : CanonicalSurj (k := k) (G := G) V) : V.obj.V →ₗ[k] V.obj.V :=
  S.β.hom.hom.toLinearMap.liftOfSurjective S.hβ
    ⟨S.β.hom.hom.toLinearMap.comp (directSumResEnd T S.U), directSumResEnd_maps_ker T S⟩

private theorem inducedEndOnTarget_comp (T : CategoryTheory.End (ccSmoothRightObj k G))
    {V : ModG k G} (S : CanonicalSurj (k := k) (G := G) V) :
    (inducedEndOnTarget T S).comp S.β.hom.hom.toLinearMap =
      S.β.hom.hom.toLinearMap.comp (directSumResEnd T S.U) :=
  LinearMap.ext fun _ ↦ LinearMap.equivOfSurjective_apply _ (directSumResEnd_maps_ker T S)

private theorem inducedEndOnTarget_eq_of_factor (T : CategoryTheory.End (ccSmoothRightObj k G))
    {V : ModG k G} (S₁ S₂ : CanonicalSurj (k := k) (G := G) V)
    (γ : ccCosetDirectSumObj (k := k) (G := G) S₁.U ⟶ ccCosetDirectSumObj (k := k) (G := G) S₂.U)
    (hγ : γ ≫ S₂.β = S₁.β) : inducedEndOnTarget T S₁ = inducedEndOnTarget T S₂ := by
  ext v; obtain ⟨x, hx⟩ := S₁.hβ v; rw [← hx]
  have hx1 := LinearMap.congr_fun (inducedEndOnTarget_comp T S₁) x
  have hβ1 : S₁.β.hom.hom x = S₂.β.hom.hom (γ.hom.hom x) :=
    congrArg (fun ψ : ccCosetDirectSumObj S₁.U ⟶ V ↦ ψ.hom.hom x) hγ.symm
  have hx2 := LinearMap.congr_fun (inducedEndOnTarget_comp T S₂) (γ.hom.hom x)
  have hcomm := LinearMap.congr_fun (directSumResEnd_comm_hom T S₁.hU S₂.hU γ) x
  calc inducedEndOnTarget T S₁ (S₁.β.hom.hom x)
      = S₁.β.hom.hom (directSumResEnd T S₁.U x) := hx1
    _ = S₂.β.hom.hom (γ.hom.hom (directSumResEnd T S₁.U x)) :=
        congrArg (fun ψ : ccCosetDirectSumObj S₁.U ⟶ V ↦ ψ.hom.hom _) hγ.symm
    _ = S₂.β.hom.hom (directSumResEnd T S₂.U (γ.hom.hom x)) := congrArg S₂.β.hom.hom hcomm.symm
    _ = inducedEndOnTarget T S₂ (S₂.β.hom.hom (γ.hom.hom x)) := hx2.symm
    _ = inducedEndOnTarget T S₂ (S₁.β.hom.hom x) := by rw [← hβ1]

private noncomputable def directSumInl {ι₁ ι₂ : Type (max u v)} [DecidableEq ι₁] [DecidableEq ι₂]
    (U₁ : ι₁ → OpenSubgroup G) (U₂ : ι₂ → OpenSubgroup G) :
    ccCosetDirectSumObj (k := k) (G := G) U₁ ⟶
      ccCosetDirectSumObj (k := k) (G := G) (Sum.elim U₁ U₂) :=
  ccCosetDirectSumDesc U₁ fun i ↦ ccCosetDirectSumInj (Sum.elim U₁ U₂) (Sum.inl i)
private noncomputable def directSumInr {ι₁ ι₂ : Type (max u v)} [DecidableEq ι₁] [DecidableEq ι₂]
    (U₁ : ι₁ → OpenSubgroup G) (U₂ : ι₂ → OpenSubgroup G) :
    ccCosetDirectSumObj (k := k) (G := G) U₂ ⟶
      ccCosetDirectSumObj (k := k) (G := G) (Sum.elim U₁ U₂) :=
  ccCosetDirectSumDesc U₂ fun j ↦ ccCosetDirectSumInj (Sum.elim U₁ U₂) (Sum.inr j)

private theorem directSumInl_comp_desc {ι₁ ι₂ : Type (max u v)} [DecidableEq ι₁] [DecidableEq ι₂]
    (U₁ : ι₁ → OpenSubgroup G) (U₂ : ι₂ → OpenSubgroup G) {V : ModG k G}
    (f : ∀ p : ι₁ ⊕ ι₂, ccCosetObj k G (Sum.elim U₁ U₂ p) ⟶ V) :
    directSumInl U₁ U₂ ≫ ccCosetDirectSumDesc (Sum.elim U₁ U₂) f =
      ccCosetDirectSumDesc U₁ (fun i ↦ f (Sum.inl i)) := by
  refine ccCosetDirectSum_hom_ext U₁ fun i ↦ Rep.Smooth.hom_ext_apply fun m ↦ ?_
  have h1 : (ccCosetDirectSumInj U₁ i ≫ directSumInl U₁ U₂).hom.hom m =
      (ccCosetDirectSumInj (Sum.elim U₁ U₂) (Sum.inl i)).hom.hom m := by
    change DirectSum.toModule k ι₁ (ccCosetDirectSumObj (Sum.elim U₁ U₂)).obj.V
        (fun i' ↦ (ccCosetDirectSumInj (Sum.elim U₁ U₂) (Sum.inl i')).hom.hom.toLinearMap)
        (DirectSum.lof k ι₁ (fun i' ↦ (ccCosetObj k G (U₁ i')).obj.V) i m) =
      (ccCosetDirectSumInj (Sum.elim U₁ U₂) (Sum.inl i)).hom.hom m
    exact DirectSum.toModule_lof (R := k) (ι := ι₁)
      (M := fun i' ↦ (ccCosetObj k G (U₁ i')).obj.V)
      (N := (ccCosetDirectSumObj (k := k) (G := G) (Sum.elim U₁ U₂)).obj.V)
      (φ := fun i' ↦ (ccCosetDirectSumInj (Sum.elim U₁ U₂) (Sum.inl i')).hom.hom.toLinearMap) i m
  have h2 : (ccCosetDirectSumInj U₁ i ≫ ccCosetDirectSumDesc U₁
      (fun i' ↦ f (Sum.inl i'))).hom.hom m = (f (Sum.inl i)).hom.hom m := by
    change DirectSum.toModule k ι₁ V.obj.V (fun i' ↦ (f (Sum.inl i')).hom.hom.toLinearMap)
        (DirectSum.lof k ι₁ (fun i' ↦ (ccCosetObj k G (U₁ i')).obj.V) i m) =
      (f (Sum.inl i)).hom.hom m
    exact DirectSum.toModule_lof (R := k) (ι := ι₁)
      (M := fun i' ↦ (ccCosetObj k G (U₁ i')).obj.V) (N := V.obj.V)
      (φ := fun i' ↦ (f (Sum.inl i')).hom.hom.toLinearMap) i m
  have h3 : (ccCosetDirectSumInj (Sum.elim U₁ U₂) (Sum.inl i) ≫
      ccCosetDirectSumDesc (Sum.elim U₁ U₂) f).hom.hom m = (f (Sum.inl i)).hom.hom m := by
    change DirectSum.toModule k (ι₁ ⊕ ι₂) V.obj.V (fun p ↦ (f p).hom.hom.toLinearMap)
        (DirectSum.lof k (ι₁ ⊕ ι₂) (fun p ↦ (ccCosetObj k G (Sum.elim U₁ U₂ p)).obj.V)
          (Sum.inl i) m) = (f (Sum.inl i)).hom.hom m
    exact DirectSum.toModule_lof (R := k) (ι := ι₁ ⊕ ι₂)
      (M := fun p ↦ (ccCosetObj k G (Sum.elim U₁ U₂ p)).obj.V) (N := V.obj.V)
      (φ := fun p ↦ (f p).hom.hom.toLinearMap) (Sum.inl i) m
  change (ccCosetDirectSumDesc (Sum.elim U₁ U₂) f).hom.hom
      ((ccCosetDirectSumInj U₁ i ≫ directSumInl U₁ U₂).hom.hom m) =
    (ccCosetDirectSumInj U₁ i ≫ ccCosetDirectSumDesc U₁ (fun i' ↦ f (Sum.inl i'))).hom.hom m
  rw [h1, h2]
  exact h3

private theorem directSumInr_comp_desc {ι₁ ι₂ : Type (max u v)} [DecidableEq ι₁] [DecidableEq ι₂]
    (U₁ : ι₁ → OpenSubgroup G) (U₂ : ι₂ → OpenSubgroup G) {V : ModG k G}
    (f : ∀ p : ι₁ ⊕ ι₂, ccCosetObj k G (Sum.elim U₁ U₂ p) ⟶ V) :
    directSumInr U₁ U₂ ≫ ccCosetDirectSumDesc (Sum.elim U₁ U₂) f =
      ccCosetDirectSumDesc U₂ (fun j ↦ f (Sum.inr j)) := by
  refine ccCosetDirectSum_hom_ext U₂ fun j ↦ Rep.Smooth.hom_ext_apply fun m ↦ ?_
  have h1 : (ccCosetDirectSumInj U₂ j ≫ directSumInr U₁ U₂).hom.hom m =
      (ccCosetDirectSumInj (Sum.elim U₁ U₂) (Sum.inr j)).hom.hom m := by
    change DirectSum.toModule k ι₂ (ccCosetDirectSumObj (Sum.elim U₁ U₂)).obj.V
        (fun j' ↦ (ccCosetDirectSumInj (Sum.elim U₁ U₂) (Sum.inr j')).hom.hom.toLinearMap)
        (DirectSum.lof k ι₂ (fun j' ↦ (ccCosetObj k G (U₂ j')).obj.V) j m) =
      (ccCosetDirectSumInj (Sum.elim U₁ U₂) (Sum.inr j)).hom.hom m
    exact DirectSum.toModule_lof (R := k) (ι := ι₂)
      (M := fun j' ↦ (ccCosetObj k G (U₂ j')).obj.V)
      (N := (ccCosetDirectSumObj (k := k) (G := G) (Sum.elim U₁ U₂)).obj.V)
      (φ := fun j' ↦ (ccCosetDirectSumInj (Sum.elim U₁ U₂) (Sum.inr j')).hom.hom.toLinearMap) j m
  have h2 : (ccCosetDirectSumInj U₂ j ≫ ccCosetDirectSumDesc U₂
      (fun j' ↦ f (Sum.inr j'))).hom.hom m = (f (Sum.inr j)).hom.hom m := by
    change DirectSum.toModule k ι₂ V.obj.V (fun j' ↦ (f (Sum.inr j')).hom.hom.toLinearMap)
        (DirectSum.lof k ι₂ (fun j' ↦ (ccCosetObj k G (U₂ j')).obj.V) j m) =
      (f (Sum.inr j)).hom.hom m
    exact DirectSum.toModule_lof (R := k) (ι := ι₂)
      (M := fun j' ↦ (ccCosetObj k G (U₂ j')).obj.V) (N := V.obj.V)
      (φ := fun j' ↦ (f (Sum.inr j')).hom.hom.toLinearMap) j m
  have h3 : (ccCosetDirectSumInj (Sum.elim U₁ U₂) (Sum.inr j) ≫
      ccCosetDirectSumDesc (Sum.elim U₁ U₂) f).hom.hom m = (f (Sum.inr j)).hom.hom m := by
    change DirectSum.toModule k (ι₁ ⊕ ι₂) V.obj.V (fun p ↦ (f p).hom.hom.toLinearMap)
        (DirectSum.lof k (ι₁ ⊕ ι₂) (fun p ↦ (ccCosetObj k G (Sum.elim U₁ U₂ p)).obj.V)
          (Sum.inr j) m) = (f (Sum.inr j)).hom.hom m
    exact DirectSum.toModule_lof (R := k) (ι := ι₁ ⊕ ι₂)
      (M := fun p ↦ (ccCosetObj k G (Sum.elim U₁ U₂ p)).obj.V) (N := V.obj.V)
      (φ := fun p ↦ (f p).hom.hom.toLinearMap) (Sum.inr j) m
  change (ccCosetDirectSumDesc (Sum.elim U₁ U₂) f).hom.hom
      ((ccCosetDirectSumInj U₂ j ≫ directSumInr U₁ U₂).hom.hom m) =
    (ccCosetDirectSumInj U₂ j ≫ ccCosetDirectSumDesc U₂ (fun j' ↦ f (Sum.inr j'))).hom.hom m
  rw [h1, h2]
  exact h3

private theorem desc_inj_eq {ι : Type (max u v)} [DecidableEq ι] (U : ι → OpenSubgroup G)
    {V : ModG k G} (β : ccCosetDirectSumObj (k := k) (G := G) U ⟶ V) :
    ccCosetDirectSumDesc U (fun i ↦ ccCosetDirectSumInj U i ≫ β) = β :=
  ccCosetDirectSum_hom_ext U fun i ↦ ccCosetDirectSumInj_comp_desc U _ i

private theorem inducedEndOnTarget_eq (T : CategoryTheory.End (ccSmoothRightObj k G))
    {V : ModG k G} (S₁ S₂ : CanonicalSurj (k := k) (G := G) V) :
    inducedEndOnTarget T S₁ = inducedEndOnTarget T S₂ := by
  classical
  let U := Sum.elim S₁.U S₂.U
  let β₁₂ : ccCosetDirectSumObj (k := k) (G := G) U ⟶ V := ccCosetDirectSumDesc U fun p ↦
    match p with
    | Sum.inl i => ccCosetDirectSumInj S₁.U i ≫ S₁.β
    | Sum.inr j => ccCosetDirectSumInj S₂.U j ≫ S₂.β
  have hinl : directSumInl S₁.U S₂.U ≫ β₁₂ = S₁.β :=
    (directSumInl_comp_desc S₁.U S₂.U _).trans (desc_inj_eq S₁.U S₁.β)
  have hinr : directSumInr S₁.U S₂.U ≫ β₁₂ = S₂.β :=
    (directSumInr_comp_desc S₁.U S₂.U _).trans (desc_inj_eq S₂.U S₂.β)
  have hβ₁₂ : Function.Surjective β₁₂.hom.hom := fun v ↦ by
    obtain ⟨x, hx⟩ := S₁.hβ v
    exact ⟨(directSumInl S₁.U S₂.U).hom.hom x,
      (congrArg (fun ψ : ccCosetDirectSumObj S₁.U ⟶ V ↦ ψ.hom.hom x) hinl).trans hx⟩
  let S₁₂ : CanonicalSurj (k := k) (G := G) V :=
    ⟨S₁.ι ⊕ S₂.ι, U, Sum.rec S₁.hU S₂.hU, β₁₂, hβ₁₂⟩
  exact (inducedEndOnTarget_eq_of_factor T S₁ S₁₂ (directSumInl S₁.U S₂.U) hinl).trans
    (inducedEndOnTarget_eq_of_factor T S₂ S₁₂ (directSumInr S₁.U S₂.U) hinr).symm

/-- Steps 1–6: Given `T ∈ End_{Mod(G_r)}(C_c^∞(G, k))`, construct its extension `(T_V)_V ∈ 𝔄(G)`.
-/
noncomputable def positselskiExtend (T : CategoryTheory.End (ccSmoothRightObj k G)) :
    forgetfulEndAlgebra k G :=
  End.of
    { app := fun V ↦ ModuleCat.ofHom (inducedEndOnTarget T (canonicalSurjOf V))
      naturality := fun {V₁ V₂} γ ↦ ModuleCat.hom_ext <| by
        classical
        let S₁ := canonicalSurjOf (k := k) (G := G) V₁
        let S₂ := canonicalSurjOf (k := k) (G := G) V₂
        let U := Sum.elim S₁.U S₂.U
        let β₁₂ : ccCosetDirectSumObj (k := k) (G := G) U ⟶ V₂ :=
          ccCosetDirectSumDesc U fun p ↦ match p with
            | Sum.inl i => ccCosetDirectSumInj S₁.U i ≫ S₁.β ≫ γ
            | Sum.inr j => ccCosetDirectSumInj S₂.U j ≫ S₂.β
        let inl := directSumInl (k := k) (G := G) S₁.U S₂.U
        let inr := directSumInr (k := k) (G := G) S₁.U S₂.U
        have hinl : inl ≫ β₁₂ = S₁.β ≫ γ :=
          (directSumInl_comp_desc S₁.U S₂.U _).trans (desc_inj_eq S₁.U (S₁.β ≫ γ))
        have hinr : inr ≫ β₁₂ = S₂.β :=
          (directSumInr_comp_desc S₁.U S₂.U _).trans (desc_inj_eq S₂.U S₂.β)
        have hβ₁₂ : Function.Surjective β₁₂.hom.hom := fun v₂ ↦ by
          obtain ⟨x₂, hx₂⟩ := S₂.hβ v₂
          exact ⟨inr.hom.hom x₂,
            (congrArg (fun ψ : ccCosetDirectSumObj S₂.U ⟶ V₂ ↦ ψ.hom.hom x₂) hinr).trans hx₂⟩
        let S₁₂ : CanonicalSurj (k := k) (G := G) V₂ :=
          { ι := S₁.ι ⊕ S₂.ι
            U := U
            hU := fun p ↦ match p with | Sum.inl i => S₁.hU i | Sum.inr j => S₂.hU j
            β := β₁₂
            hβ := hβ₁₂ }
        have hS₂_eq : inducedEndOnTarget T S₂ = inducedEndOnTarget T S₁₂ :=
          inducedEndOnTarget_eq T S₂ S₁₂
        refine LinearMap.ext fun v₁ ↦ ?_
        obtain ⟨x₁, hx₁⟩ := S₁.hβ v₁
        change inducedEndOnTarget T S₂ (γ.hom.hom v₁) = γ.hom.hom (inducedEndOnTarget T S₁ v₁)
        rw [← hx₁, hS₂_eq]
        have h1 := LinearMap.congr_fun (inducedEndOnTarget_comp T S₁) x₁
        have h2 := LinearMap.congr_fun (inducedEndOnTarget_comp T S₁₂) (inl.hom.hom x₁)
        have hcomm := LinearMap.congr_fun (directSumResEnd_comm_hom T S₁.hU S₁₂.hU inl) x₁
        have hγx1 : γ.hom.hom (S₁.β.hom.hom x₁) = S₁₂.β.hom.hom (inl.hom.hom x₁) :=
          congrArg (fun ψ : ccCosetDirectSumObj S₁.U ⟶ V₂ ↦ ψ.hom.hom x₁) hinl.symm
        symm
        calc γ.hom.hom (inducedEndOnTarget T S₁ (S₁.β.hom.hom x₁))
            = γ.hom.hom (S₁.β.hom.hom (directSumResEnd T S₁.U x₁)) := congrArg γ.hom.hom h1
          _ = S₁₂.β.hom.hom (inl.hom.hom (directSumResEnd T S₁.U x₁)) :=
              congrArg (fun ψ : ccCosetDirectSumObj S₁.U ⟶ V₂ ↦ ψ.hom.hom _) hinl.symm
          _ = S₁₂.β.hom.hom (directSumResEnd T S₁₂.U (inl.hom.hom x₁)) :=
              congrArg S₁₂.β.hom.hom hcomm.symm
          _ = inducedEndOnTarget T S₁₂ (S₁₂.β.hom.hom (inl.hom.hom x₁)) := h2.symm
          _ = inducedEndOnTarget T S₁₂ (γ.hom.hom (S₁.β.hom.hom x₁)) := by rw [← hγx1] }

theorem thetaAlgHom_positselskiExtend (T : CategoryTheory.End (ccSmoothRightObj k G)) :
    thetaAlgHom k G (positselskiExtend T) = T := by
  refine End.ext (Rep.Smooth.hom_ext_apply fun F ↦ ?_)
  obtain ⟨x, hx⟩ := (canonicalSurjOf (k := k) (G := G) (ccSmoothLeftObj k G)).hβ F
  rw [thetaAlgHom_apply_apply]
  change (ModuleCat.ofHom (inducedEndOnTarget T
      (canonicalSurjOf (k := k) (G := G) (ccSmoothLeftObj k G)))).hom F = T.asHom.hom.hom F
  rw [ModuleCat.hom_ofHom, ← hx]
  have h1 := LinearMap.congr_fun
    (inducedEndOnTarget_comp T (canonicalSurjOf (k := k) (G := G) (ccSmoothLeftObj k G))) x
  have hcompat : T.asHom.hom.hom.toLinearMap.comp
        (canonicalSurjOf (k := k) (G := G) (ccSmoothLeftObj k G)).β.hom.hom.toLinearMap =
      (canonicalSurjOf (k := k) (G := G) (ccSmoothLeftObj k G)).β.hom.hom.toLinearMap.comp
        (directSumResEnd T (canonicalSurjOf (k := k) (G := G) (ccSmoothLeftObj k G)).U) := by
    classical
    refine DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun y ↦ ?_
    have hcomm := LinearMap.congr_fun
      (cosetResEnd_comm_ccSmoothLeftHom T
        ((canonicalSurjOf (k := k) (G := G) (ccSmoothLeftObj k G)).hU i)
        (ccCosetDirectSumInj _ i ≫
          (canonicalSurjOf (k := k) (G := G) (ccSmoothLeftObj k G)).β)) y
    change T.asHom.hom.hom ((canonicalSurjOf (k := k) (G := G) (ccSmoothLeftObj k G)).β.hom.hom
        (DirectSum.lof k _ _ i y)) =
      (canonicalSurjOf (k := k) (G := G) (ccSmoothLeftObj k G)).β.hom.hom
        (directSumResEnd T (canonicalSurjOf (k := k) (G := G) (ccSmoothLeftObj k G)).U
          (DirectSum.lof k _ _ i y))
    rw [directSumResEnd, DirectSum.lmap_lof]
    exact hcomm
  exact h1.trans (LinearMap.congr_fun hcompat x).symm

/-- Surjectivity of `Θ : 𝔄(G) → End_{Mod(G_r)}(C_c^∞(G, k))`. -/
theorem thetaAlgHom_surjective : Function.Surjective (thetaAlgHom k G) := fun T ↦
  ⟨positselskiExtend T, thetaAlgHom_positselskiExtend T⟩

variable (k G)
/-- **Positselski's Theorem (`prop:Pos`)**: `Θ : 𝔄(G) ≃ₐ[k] End_{Mod(G_r)}(C_c^∞(G, k))` is an
isomorphism of `k`-algebras. -/
@[expose] noncomputable def thetaAlgEquiv :
    forgetfulEndAlgebra k G ≃ₐ[k] CategoryTheory.End (ccSmoothRightObj k G) :=
  AlgEquiv.ofBijective (thetaAlgHom k G) ⟨thetaAlgHom_injective k G, thetaAlgHom_surjective⟩
@[simp] theorem thetaAlgEquiv_toAlgHom : (thetaAlgEquiv k G).toAlgHom = thetaAlgHom k G := rfl

/-- Subalgebra of `End_{Mod(G_r)}(C_c^∞(G, k))` consisting of operators commuting with `G_ℓ`. -/
@[expose] def biEquivSubalgebra :
    Subalgebra k (CategoryTheory.End (ccSmoothRightObj k G)) where
  carrier :=
    {T | ∀ g : G, T * End.of (leftTranslateHom k G g) = End.of (leftTranslateHom k G g) * T}
  mul_mem' {T₁ T₂} h₁ h₂ g := by rw [mul_assoc, h₂ g, ← mul_assoc, h₁ g, mul_assoc]
  one_mem' g := by simp
  add_mem' {T₁ T₂} h₁ h₂ g := by simp [add_mul, mul_add, h₁ g, h₂ g]
  zero_mem' g := by simp
  algebraMap_mem' c g := by simp [Algebra.algebraMap_eq_smul_one]

/-- Algebra isomorphism identifying `End_{Mod(G × G)}(C_c^∞(G, k))` with `biEquivSubalgebra`. -/
@[expose] def endBiRegularEquiv :
    CategoryTheory.End (ccSmoothBiObj k G) ≃ₐ[k] biEquivSubalgebra k G where
  toFun S :=
    ⟨End.of <| ObjectProperty.homMk <| Rep.ofHom
      { toLinearMap := S.asHom.hom.hom.toLinearMap
        isIntertwining' := fun g ↦ LinearMap.ext fun F ↦ by
          have h := Rep.hom_comm_apply S.asHom.hom (1, g) F
          change S.asHom.hom.hom (biRegularRep k G (1, g) F) =
            biRegularRep k G (1, g) (S.asHom.hom.hom F) at h
          simpa [biRegularRep_inr] using h },
      fun g ↦ by
        ext F x
        have h := Rep.hom_comm_apply S.asHom.hom (g, 1) F
        change S.asHom.hom.hom (biRegularRep k G (g, 1) F) =
          biRegularRep k G (g, 1) (S.asHom.hom.hom F) at h
        rw [biRegularRep_inl, biRegularRep_inl] at h
        exact congrArg (fun φ : SmoothCompactlySupported G k ↦ φ x) h⟩
  invFun T := End.of <| ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := T.1.asHom.hom.hom.toLinearMap
      isIntertwining' := fun p ↦ LinearMap.ext fun F ↦ by
        have hp : p = (p.1, (1 : G)) * ((1 : G), p.2) := by ext <;> simp
        have h1 : ∀ F', T.1.asHom.hom.hom (leftRegularRep k G p.1 F') =
            leftRegularRep k G p.1 (T.1.asHom.hom.hom F') := fun F' ↦
          congrArg (fun S : CategoryTheory.End (ccSmoothRightObj k G) ↦ S.asHom.hom.hom F')
            (T.2 p.1)
        have h2 : ∀ F', T.1.asHom.hom.hom (rightRegularRep k G p.2 F') =
            rightRegularRep k G p.2 (T.1.asHom.hom.hom F') := fun F' ↦
          Rep.hom_comm_apply T.1.asHom.hom p.2 F'
        change T.1.asHom.hom.hom (biRegularRep k G p F) = biRegularRep k G p (T.1.asHom.hom.hom F)
        rw [hp, map_mul]
        change T.1.asHom.hom.hom (biRegularRep k G (p.1, 1) (biRegularRep k G (1, p.2) F)) =
          biRegularRep k G (p.1, 1) (biRegularRep k G (1, p.2) (T.1.asHom.hom.hom F))
        simp only [biRegularRep_inl, biRegularRep_inr, h1, h2] }
  left_inv S := by ext F; rfl
  right_inv T := Subtype.ext (by ext F; rfl)
  map_mul' _ _ := Subtype.ext (by ext F; rfl)
  map_add' _ _ := Subtype.ext (by ext F; rfl)
  commutes' _ := Subtype.ext (by ext F; rfl)

/-- **Corollary `cor:B`**: The Bernstein center `𝔷(G)` is canonically `k`-algebra isomorphic to
`End_{Mod(G × G)}(C_c^∞(G, k))`. -/
@[expose] noncomputable def bernsteinCenterEquivEndBiRegular :
    bernsteinCenter k G ≃ₐ[k] CategoryTheory.End (ccSmoothBiObj k G) :=
  let sub : Subalgebra k (forgetfulEndAlgebra k G) := (bernsteinCenterToForgetfulEnd k G).range
  let e1 : bernsteinCenter k G ≃ₐ[k] sub :=
    AlgEquiv.ofInjective (bernsteinCenterToForgetfulEnd k G)
      (bernsteinCenterToForgetfulEnd_injective k G)
  let e2 : sub ≃ₐ[k] biEquivSubalgebra k G :=
    { toFun := fun ⟨T, hT⟩ ↦ ⟨thetaAlgEquiv k G T, fun g ↦ by
        have hcomm := (mem_range_bernsteinCenterToForgetfulEnd_iff k G T).mp hT g
        have h := congrArg (thetaAlgEquiv k G) hcomm
        change thetaAlgEquiv k G (T * groupActionForgetfulEnd k G g) =
          thetaAlgEquiv k G (groupActionForgetfulEnd k G g * T) at h
        rw [map_mul, map_mul] at h
        have hact : thetaAlgEquiv k G (groupActionForgetfulEnd k G g) =
            End.of (leftTranslateHom k G g) :=
          thetaAlgHom_groupActionForgetfulEnd k G g
        rwa [hact] at h⟩
      invFun := fun ⟨T', hT'⟩ ↦ ⟨(thetaAlgEquiv k G).symm T',
        (mem_range_bernsteinCenterToForgetfulEnd_iff k G
          ((thetaAlgEquiv k G).symm T')).mpr fun g ↦ by
            apply (thetaAlgEquiv k G).injective
            rw [map_mul, map_mul]
            have hact : thetaAlgEquiv k G (groupActionForgetfulEnd k G g) =
                End.of (leftTranslateHom k G g) :=
              thetaAlgHom_groupActionForgetfulEnd k G g
            rw [hact, (thetaAlgEquiv k G).apply_symm_apply T']
            exact hT' g⟩
      left_inv := fun ⟨T, _⟩ ↦ Subtype.ext ((thetaAlgEquiv k G).symm_apply_apply T)
      right_inv := fun ⟨T', _⟩ ↦ Subtype.ext ((thetaAlgEquiv k G).apply_symm_apply T')
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul (thetaAlgEquiv k G) _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add (thetaAlgEquiv k G) _ _)
      commutes' := fun c ↦ Subtype.ext (AlgEquiv.commutes (thetaAlgEquiv k G) c) }
  (e1.trans e2).trans (endBiRegularEquiv k G).symm

@[simp] theorem bernsteinCenterEquivEndBiRegular_apply_apply (z : bernsteinCenter k G)
    (F : SmoothCompactlySupported G k) :
    (bernsteinCenterEquivEndBiRegular k G z).asHom.hom.hom F =
      (z.app (ccSmoothLeftObj k G)).hom.hom F := rfl
end PositselskiSteps
end PositselskiTheorem

/-! ### 7. Domain-Authentic Benchmark Witness -/

section BenchmarkWitness
/-- Benchmark witness on the discrete finite group `Multiplicative (ZMod 2)` over `ℚ`:
`ccSmoothBiObj`, `bernsteinCenter`, and `End (ccSmoothBiObj)` are nontrivial and canonically
isomorphic via `bernsteinCenterEquivEndBiRegular`. -/
theorem bernsteinCenter_zmod2_nontrivial :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    have : IsTopologicalGroup (Multiplicative (ZMod 2)) := ⟨⟩
    Nontrivial (bernsteinCenter ℚ (Multiplicative (ZMod 2))) ∧
      Nontrivial (CategoryTheory.End (ccSmoothBiObj ℚ (Multiplicative (ZMod 2)))) := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  have : IsTopologicalGroup (Multiplicative (ZMod 2)) := ⟨⟩
  have h10 : (1 : CategoryTheory.End (ccSmoothBiObj ℚ (Multiplicative (ZMod 2)))) ≠ 0 := by
    intro h
    let F : SmoothCompactlySupported (Multiplicative (ZMod 2)) ℚ :=
      SmoothCompactlySupported.charFun ℚ Set.univ isOpen_univ isCompact_univ
    have hF := congrArg (fun S : CategoryTheory.End (ccSmoothBiObj ℚ (Multiplicative (ZMod 2))) ↦
      S.asHom.hom.hom F (Multiplicative.ofAdd 0)) h
    change F (Multiplicative.ofAdd 0) = 0 at hF
    rw [SmoothCompactlySupported.charFun_apply] at hF
    split_ifs at hF
    · exact one_ne_zero hF
    · exact absurd (Set.mem_univ _) ‹_›
  have hntEnd : Nontrivial (CategoryTheory.End (ccSmoothBiObj ℚ (Multiplicative (ZMod 2)))) :=
    ⟨⟨1, 0, h10⟩⟩
  exact ⟨(bernsteinCenterEquivEndBiRegular ℚ (Multiplicative (ZMod 2))).toEquiv.nontrivial, hntEnd⟩
end BenchmarkWitness

end Papers.arxiv_2105_06128
