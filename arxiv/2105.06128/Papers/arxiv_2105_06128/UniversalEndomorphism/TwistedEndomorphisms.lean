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

public import Papers.arxiv_2105_06128.UniversalEndomorphism.OmegaMap

/-!
# The Universal Endomorphism Map `Ω_U` and Twisted Submodules `k[[U]]_w`

This module formalizes the twisted completed group ring submodules `k[[U]]_w` and the universal
endomorphism embedding `Ω_U` from the end of Section 4 of Ardakov and Schneider, *The Bernstein
center in natural characteristic* (`arXiv:2105.06128`), proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.06128».twistedCompletedSubmodule`: the twisted `k`-submodule `k[[U]]_w`.
* `Papers.«arxiv-2105.06128».ccSmoothUwUObj`, `Papers.«arxiv-2105.06128».conjTwistBiObj`,
  `Papers.«arxiv-2105.06128».twistedCompletedEquivHom`: identification of `k[[U]]_w` with
  `(U_w × U)`-equivariant homomorphisms `C^∞(U, k) → w_* C^∞(U, k)`.
* `Papers.«arxiv-2105.06128».restrictGUtoLeft`, `Papers.«arxiv-2105.06128».omegaUMap`,
  `Papers.«arxiv-2105.06128».omegaUMap_injective`,
  `Papers.«arxiv-2105.06128».mem_range_omegaUMap_iff`: the universal map `Ω_U`, its
  injectivity, and its exact finite-support image characterization.

## Source correspondence

* `main.tex`:
  * Section 4: `twistedCompletedSubmodule` (`f:twisted0`, `f:twisted`),
    `omegaUMap` (`f:OmegaU`), `mem_range_omegaUMap_iff` (`f:imOmegaU`).

## Formalization notes

None.
-/

public section

open CategoryTheory
open scoped Pointwise Topology DirectSum

universe u v w

namespace Papers.arxiv_2105_06128

section TwistedSubmoduleAndOmegaU

/-- The twisted `k`-submodule `k[[U]]_w` of `completedGroupAlgebra k U` consisting of all `λ`
satisfying `λ * of u = of (w⁻¹ * u * w) * λ` for every `u ∈ U_w`. -/
def twistedCompletedSubmodule (k : Type u) [CommRing k] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (U : OpenSubgroup G) (w : G) :
    Submodule k (TauCeti.completedGroupAlgebra k U) where
  carrier := {lam : TauCeti.completedGroupAlgebra k U | ∀ u : conjInterOpenSubgroup U w,
    lam * TauCeti.completedGroupAlgebra.of k U u.1 =
      TauCeti.completedGroupAlgebra.of k U (conjHom U w u) * lam}
  zero_mem' _ := by simp
  add_mem' {a b} ha hb u := by rw [add_mul, mul_add, ha u, hb u]
  smul_mem' c a ha u := by rw [Algebra.smul_mul_assoc, ha u, Algebra.mul_smul_comm]

@[simp, grind =] theorem mem_twistedCompletedSubmodule_iff {k : Type u} [CommRing k] {G : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (U : OpenSubgroup G) (w : G)
    (lam : TauCeti.completedGroupAlgebra k U) :
    lam ∈ twistedCompletedSubmodule k U w ↔ ∀ u : conjInterOpenSubgroup U w,
      lam * TauCeti.completedGroupAlgebra.of k U u.1 =
        TauCeti.completedGroupAlgebra.of k U (conjHom U w u) * lam := by rfl

variable (k : Type u) (G : Type v) [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- Untwisted `(U_w × U)`-object `C^∞(U, k)` in `ModG k (conjInterOpenSubgroup U w × U)`. -/
abbrev ccSmoothUwUObj (U : OpenSubgroup G) (w : G) :
    ModG k (conjInterOpenSubgroup U w × U) :=
  ⟨Rep.of ((biRegularRep k U).comp
      ((conjInterOpenSubgroup U w).toSubgroup.subtype.prodMap (MonoidHom.id U))),
    isSmooth_comp_of_continuous isSmooth_biRegularRep _
      (continuous_subtype_val.prodMap continuous_id)⟩

/-- Twisted `(U_w × U)`-object `w_* C^∞(U, k)` in `ModG k (conjInterOpenSubgroup U w × U)`. -/
abbrev conjTwistBiObj (U : OpenSubgroup G) (w : G) :
    ModG k (conjInterOpenSubgroup U w × U) :=
  ⟨Rep.of ((biRegularRep k U).comp ((conjHom U w).prodMap (MonoidHom.id U))),
    isSmooth_comp_of_continuous isSmooth_biRegularRep _
      ((continuous_conjHom U w).prodMap continuous_id)⟩

omit [LocallyCompactSpace G] in
private theorem completedGroupAlgebraEquivEndRight_eq_iff (U : OpenSubgroup G) [CompactSpace U]
    (a b : TauCeti.completedGroupAlgebra k U) :
    a = b ↔ ∀ f : SmoothCompactlySupported U k,
      completedGroupAlgebraLeftAct k U a f = completedGroupAlgebraLeftAct k U b f := by
  refine ⟨fun h _ ↦ by rw [h], fun h ↦ ?_⟩
  apply (completedGroupAlgebraEquivEndRight k U).injective
  refine End.ext <| Rep.Smooth.hom_ext_apply fun f ↦ ?_
  rw [completedGroupAlgebraEquivEndRight_apply_apply,
    completedGroupAlgebraEquivEndRight_apply_apply, h f]

/-- Isomorphism identifying `twistedCompletedSubmodule k U w` (`k[[U]]_w`) with
`Hom_{Mod(U_w × U)}(C^∞(U, k), w_* C^∞(U, k))` via `completedGroupAlgebraEquivEndRight k U`. -/
noncomputable def twistedCompletedEquivHom (U : OpenSubgroup G) [CompactSpace U] (w : G) :
    twistedCompletedSubmodule k U w ≃ₗ[k] (ccSmoothUwUObj k G U w ⟶ conjTwistBiObj k G U w) where
  toFun lam := ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := completedGroupAlgebraLeftAct k U lam.1
      isIntertwining' := fun p ↦ LinearMap.ext fun f ↦ by
        have hp : biRegularRep k U (p.1.1, p.2) f =
            rightRegularRep k U p.2 (leftRegularRep k U p.1.1 f) := by ext y; simp [mul_assoc]
        have hp' : biRegularRep k U (conjHom U w p.1, p.2)
            (completedGroupAlgebraLeftAct k U lam.1 f) =
            rightRegularRep k U p.2 (leftRegularRep k U (conjHom U w p.1)
              (completedGroupAlgebraLeftAct k U lam.1 f)) := by ext y; simp [mul_assoc]
        change completedGroupAlgebraLeftAct k U lam.1 (biRegularRep k U (p.1.1, p.2) f) =
          biRegularRep k U (conjHom U w p.1, p.2) (completedGroupAlgebraLeftAct k U lam.1 f)
        rw [hp, hp', completedGroupAlgebraLeftAct_comm_rightRegularRep]
        congr 1
        have hrel := (mem_twistedCompletedSubmodule_iff U w lam.1).mp lam.2 p.1
        have heval := congrArg
          (fun μ : TauCeti.completedGroupAlgebra k U ↦ completedGroupAlgebraLeftAct k U μ f) hrel
        simpa [map_mul, mul_apply_eq_comp] using heval }
  invFun β :=
    let βr : CategoryTheory.End (ccSmoothRightObj k U) :=
      End.of <| ObjectProperty.homMk <| Rep.ofHom
        { toLinearMap := β.hom.hom.toLinearMap
          isIntertwining' := fun v ↦ LinearMap.ext fun f ↦ by
            have h := Rep.hom_comm_apply β.hom (1, v) f
            have hL : (ccSmoothUwUObj k G U w).obj.ρ (1, v) f = rightRegularRep k U v f := by
              ext y
              change biRegularRep k U (((1 : conjInterOpenSubgroup U w) : U), v) f y =
                rightRegularRep k U v f y
              simp
            have hR : (conjTwistBiObj k G U w).obj.ρ (1, v) (β.hom.hom f) =
                rightRegularRep k U v (β.hom.hom f) := by
              ext y
              change biRegularRep k U (conjHom U w 1, v) (β.hom.hom f) y =
                rightRegularRep k U v (β.hom.hom f) y
              simp
            rwa [hL, hR] at h }
    ⟨(completedGroupAlgebraEquivEndRight k U).symm βr,
      (mem_twistedCompletedSubmodule_iff U w _).mpr fun u ↦ by
        rw [completedGroupAlgebraEquivEndRight_eq_iff k G U]
        intro f
        rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
          completedGroupAlgebraLeftAct_of, completedGroupAlgebraLeftAct_of]
        have hβr : ∀ φ : SmoothCompactlySupported U k,
            completedGroupAlgebraLeftAct k U
              ((completedGroupAlgebraEquivEndRight k U).symm βr) φ = β.hom.hom φ := fun φ ↦ by
          have h := congrArg
            (fun γ : CategoryTheory.End (ccSmoothRightObj k U) ↦ γ.asHom.hom.hom φ)
            ((completedGroupAlgebraEquivEndRight k U).apply_symm_apply βr)
          rw [completedGroupAlgebraEquivEndRight_apply_apply] at h
          exact h
        rw [hβr (leftRegularRep k U u.1 f), hβr f]
        have h := Rep.hom_comm_apply β.hom (u, 1) f
        have hL : (ccSmoothUwUObj k G U w).obj.ρ (u, 1) f = leftRegularRep k U u.1 f := by
          ext y
          change biRegularRep k U (u.1, 1) f y = leftRegularRep k U u.1 f y
          simp
        have hR : (conjTwistBiObj k G U w).obj.ρ (u, 1) (β.hom.hom f) =
            leftRegularRep k U (conjHom U w u) (β.hom.hom f) := by
          ext y
          change biRegularRep k U (conjHom U w u, 1) (β.hom.hom f) y =
            leftRegularRep k U (conjHom U w u) (β.hom.hom f) y
          simp
        rwa [hL, hR] at h⟩
  left_inv lam := Subtype.ext <| by
    rw [completedGroupAlgebraEquivEndRight_eq_iff k G U]
    intro f
    let βr : CategoryTheory.End (ccSmoothRightObj k U) :=
      End.of <| ObjectProperty.homMk <| Rep.ofHom
        { toLinearMap := completedGroupAlgebraLeftAct k U lam.1
          isIntertwining' := fun v ↦ LinearMap.ext fun f' ↦
            completedGroupAlgebraLeftAct_comm_rightRegularRep k U lam.1 v f' }
    have h := congrArg (fun γ : CategoryTheory.End (ccSmoothRightObj k U) ↦ γ.asHom.hom.hom f)
      ((completedGroupAlgebraEquivEndRight k U).apply_symm_apply βr)
    rw [completedGroupAlgebraEquivEndRight_apply_apply] at h
    exact h
  right_inv β := Rep.Smooth.hom_ext_apply fun f ↦ by
    let βr : CategoryTheory.End (ccSmoothRightObj k U) :=
      End.of <| ObjectProperty.homMk <| Rep.ofHom
        { toLinearMap := β.hom.hom.toLinearMap
          isIntertwining' := fun v ↦ LinearMap.ext fun f' ↦ by
            have h := Rep.hom_comm_apply β.hom (1, v) f'
            have hL : (ccSmoothUwUObj k G U w).obj.ρ (1, v) f' = rightRegularRep k U v f' := by
              ext y
              change biRegularRep k U (((1 : conjInterOpenSubgroup U w) : U), v) f' y =
                rightRegularRep k U v f' y
              simp
            have hR : (conjTwistBiObj k G U w).obj.ρ (1, v) (β.hom.hom f') =
                rightRegularRep k U v (β.hom.hom f') := by
              ext y
              change biRegularRep k U (conjHom U w 1, v) (β.hom.hom f') y =
                rightRegularRep k U v (β.hom.hom f') y
              simp
            rwa [hL, hR] at h }
    have h := congrArg (fun γ : CategoryTheory.End (ccSmoothRightObj k U) ↦ γ.asHom.hom.hom f)
      ((completedGroupAlgebraEquivEndRight k U).apply_symm_apply βr)
    rw [completedGroupAlgebraEquivEndRight_apply_apply] at h
    exact h
  map_add' a b := Rep.Smooth.hom_ext_apply fun f ↦
    congrArg (fun T : Module.End k (SmoothCompactlySupported U k) ↦ T f)
      (map_add (completedGroupAlgebraLeftAct k U) a.1 b.1)
  map_smul' c a := Rep.Smooth.hom_ext_apply fun f ↦ by
    rw [RingHom.id_apply]
    exact congrArg (fun T : Module.End k (SmoothCompactlySupported U k) ↦ T f)
      (map_smul (completedGroupAlgebraLeftAct k U) c a.1)

/-- Restriction of a `(G × U)`-equivariant endomorphism of `indLeftGUObj k G U hU` to a
`G`-equivariant endomorphism of `indLeftObj k G U (ccSmoothLeftObj k U)`. -/
@[expose] noncomputable def restrictGUtoLeft {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    (α : CategoryTheory.End (indLeftGUObj k G U hU)) :
    CategoryTheory.End (indLeftObj k G U (ccSmoothLeftObj k U)) :=
  End.of <| ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := α.asHom.hom.hom.toLinearMap
      isIntertwining' := fun g ↦ LinearMap.ext fun φ ↦ by
        have h := Rep.hom_comm_apply α.asHom.hom (g, 1) φ
        have h1 : ∀ ψ : indLeftSubmodule U (leftRegularRep k U),
            indLeftGURep k G U hU (g, 1) ψ = indLeftRep U (leftRegularRep k U) g ψ :=
          fun ψ ↦ Subtype.ext <| funext fun g' ↦ SmoothCompactlySupported.ext fun u ↦ by
            rw [coe_indLeftGURep_apply, coe_indLeftRep_apply, OneMemClass.coe_one, mul_one,
              indLeftSubmodule_apply_mul_right, leftRegularRep_apply, inv_inv, mul_one]
        change α.asHom.hom.hom (indLeftRep U _ g φ) = indLeftRep U _ g (α.asHom.hom.hom φ)
        rw [← h1 φ, ← h1 (α.asHom.hom.hom φ)]; exact h }

@[simp] theorem restrictGUtoLeft_apply_apply {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    (α : CategoryTheory.End (indLeftGUObj k G U hU))
    (φ : indLeftSubmodule U (leftRegularRep k U)) :
    (restrictGUtoLeft k G hU α).asHom.hom.hom φ = α.asHom.hom.hom φ := rfl

private theorem twistedCompletedEquivHom_symm_apply_apply (U : OpenSubgroup G) [CompactSpace U]
    (w : G) (β : ccSmoothUwUObj k G U w ⟶ conjTwistBiObj k G U w)
    (f : SmoothCompactlySupported U k) :
    completedGroupAlgebraLeftAct k U
      ((twistedCompletedEquivHom k G U w).symm β).1 f = β.hom.hom f :=
  congrArg (fun η : ccSmoothUwUObj k G U w ⟶ conjTwistBiObj k G U w ↦ η.hom.hom f)
    ((twistedCompletedEquivHom k G U w).apply_symm_apply β)

private noncomputable def omegaUToBiHom (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (W : Set G) (hW : IsDoubleCosetTransversal U.toSubgroup W)
    (α : CategoryTheory.End (indLeftGUObj k G U hU)) (x : W) :
    ccSmoothUwUObj k G U x.1 ⟶ conjTwistBiObj k G U x.1 :=
  let αl := restrictGUtoLeft k G hU α
  ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := (omegaMap k G U hU W hW αl x).hom.hom.toLinearMap
      isIntertwining' := fun p ↦ LinearMap.ext fun f ↦ by
        have hright : ∀ (v : U) (φ : indLeftSubmodule U (leftRegularRep k U)),
            αl.asHom.hom.hom (indRightAction k G U hU (v : G) φ) =
              indRightAction k G U hU (v : G) (αl.asHom.hom.hom φ) := fun v φ ↦ by
          have h := Rep.hom_comm_apply α.asHom.hom (1, v) φ
          have h1 : ∀ ψ : indLeftSubmodule U (leftRegularRep k U),
              indLeftGURep k G U hU (1, v) ψ = indRightAction k G U hU (v : G) ψ :=
            fun ψ ↦ Subtype.ext <| funext fun g' ↦ SmoothCompactlySupported.ext fun u ↦ by
              rw [coe_indLeftGURep_apply, coe_indRightAction_apply, inv_one, one_mul]
          change α.asHom.hom.hom (indRightAction k G U hU (v : G) φ) =
            indRightAction k G U hU (v : G) (α.asHom.hom.hom φ)
          rw [← h1 φ, ← h1 (α.asHom.hom.hom φ)]; exact h
        have hvr := (omegaMap_comm_right_iff U hU W hW αl p.2).mp (hright p.2) x
        have hvl := Rep.hom_comm_apply (omegaMap k G U hU W hW αl x).hom p.1
          (rightRegularRep k U p.2 f)
        have hp1 : biRegularRep k U (p.1.1, p.2) f =
            leftRegularRep k U p.1.1 (rightRegularRep k U p.2 f) := by ext y; simp [mul_assoc]
        have hp2 : biRegularRep k U (conjHom U x.1 p.1, p.2)
            ((omegaMap k G U hU W hW αl x).hom.hom f) =
            leftRegularRep k U (conjHom U x.1 p.1)
              (rightRegularRep k U p.2 ((omegaMap k G U hU W hW αl x).hom.hom f)) := by
          ext y; simp [mul_assoc]
        change (omegaMap k G U hU W hW αl x).hom.hom (biRegularRep k U (p.1.1, p.2) f) =
          biRegularRep k U (conjHom U x.1 p.1, p.2) ((omegaMap k G U hU W hW αl x).hom.hom f)
        rw [hp1, hp2, ← hvr f]; exact hvl }

private theorem omegaUToBiHom_apply (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (W : Set G)
    (hW : IsDoubleCosetTransversal U.toSubgroup W)
    (α : CategoryTheory.End (indLeftGUObj k G U hU)) (x : W)
    (f : SmoothCompactlySupported U k) :
    (omegaUToBiHom k G U hU W hW α x).hom.hom f =
      (α.asHom.hom.hom (frobIota k G U f) : G → SmoothCompactlySupported U k) x.1 := by
  change (omegaMap k G U hU W hW (restrictGUtoLeft k G hU α) x).hom.hom f = _
  rw [omegaMap_apply_apply, restrictGUtoLeft_apply_apply]

/-- The universal endomorphism ring map
`Ω_U : End_{Mod(G × U)}(ind_{U_ℓ}^{G_ℓ}(C^∞(U, k))) →ₗ[k] ∏_{x : W} k[[U]]_x`. -/
noncomputable def omegaUMap (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (W : Set G)
    (hW : IsDoubleCosetTransversal U.toSubgroup W) :
    CategoryTheory.End (indLeftGUObj k G U hU) →ₗ[k] ∀ x : W, twistedCompletedSubmodule k U x.1 :=
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp hU
  { toFun := fun α x ↦
      (twistedCompletedEquivHom k G U x.1).symm (omegaUToBiHom k G U hU W hW α x)
    map_add' := fun α₁ α₂ ↦ funext fun x ↦ Subtype.ext <| by
      rw [completedGroupAlgebraEquivEndRight_eq_iff k G U]
      intro f
      change completedGroupAlgebraLeftAct k U
          ((twistedCompletedEquivHom k G U x.1).symm
            (omegaUToBiHom k G U hU W hW (α₁ + α₂) x)).1 f =
        completedGroupAlgebraLeftAct k U
          (((twistedCompletedEquivHom k G U x.1).symm (omegaUToBiHom k G U hU W hW α₁ x) +
            (twistedCompletedEquivHom k G U x.1).symm (omegaUToBiHom k G U hU W hW α₂ x)) :
            twistedCompletedSubmodule k U x.1).1 f
      rw [Submodule.coe_add, map_add, LinearMap.add_apply,
        twistedCompletedEquivHom_symm_apply_apply,
        twistedCompletedEquivHom_symm_apply_apply,
        twistedCompletedEquivHom_symm_apply_apply,
        omegaUToBiHom_apply, omegaUToBiHom_apply, omegaUToBiHom_apply]
      rfl
    map_smul' := fun c α ↦ funext fun x ↦ Subtype.ext <| by
      rw [RingHom.id_apply, completedGroupAlgebraEquivEndRight_eq_iff k G U]
      intro f
      change completedGroupAlgebraLeftAct k U
          ((twistedCompletedEquivHom k G U x.1).symm
            (omegaUToBiHom k G U hU W hW (c • α) x)).1 f =
        completedGroupAlgebraLeftAct k U
          ((c • (twistedCompletedEquivHom k G U x.1).symm (omegaUToBiHom k G U hU W hW α x)) :
            twistedCompletedSubmodule k U x.1).1 f
      rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply,
        twistedCompletedEquivHom_symm_apply_apply,
        twistedCompletedEquivHom_symm_apply_apply,
        omegaUToBiHom_apply, omegaUToBiHom_apply]
      rfl }

variable {k G} in
@[simp, grind =] theorem completedGroupAlgebraLeftAct_omegaUMap (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) [CompactSpace U] (W : Set G)
    (hW : IsDoubleCosetTransversal U.toSubgroup W)
    (α : CategoryTheory.End (indLeftGUObj k G U hU)) (x : W)
    (f : SmoothCompactlySupported U k) :
    completedGroupAlgebraLeftAct k U (omegaUMap k G U hU W hW α x).1 f =
      (α.asHom.hom.hom (frobIota k G U f) : G → SmoothCompactlySupported U k) x.1 := by
  have h1 : @twistedCompletedEquivHom k G _ _ _ _ _ _ U (isCompact_iff_compactSpace.mp hU) x.1 =
      twistedCompletedEquivHom k G U x.1 := by congr
  change completedGroupAlgebraLeftAct k U
    ((@twistedCompletedEquivHom k G _ _ _ _ _ _ U
      (isCompact_iff_compactSpace.mp hU) x.1).symm (omegaUToBiHom k G U hU W hW α x)).1 f = _
  rw [h1, twistedCompletedEquivHom_symm_apply_apply, omegaUToBiHom_apply]

variable {k G} in
theorem completedGroupAlgebraEquivEndRight_omegaUMap (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) [CompactSpace U] (W : Set G)
    (hW : IsDoubleCosetTransversal U.toSubgroup W)
    (α : CategoryTheory.End (indLeftGUObj k G U hU)) (x : W)
    (f : SmoothCompactlySupported U k) :
    (completedGroupAlgebraEquivEndRight k U (omegaUMap k G U hU W hW α x).1).asHom.hom.hom f =
      (omegaMap k G U hU W hW (restrictGUtoLeft k G hU α) x).hom.hom f := by
  rw [completedGroupAlgebraEquivEndRight_apply_apply,
    completedGroupAlgebraLeftAct_omegaUMap U hU W hW α x f, omegaMap_apply_apply,
    restrictGUtoLeft_apply_apply]

/-- Injectivity of `Ω_U`. -/
theorem omegaUMap_injective (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (W : Set G)
    (hW : IsDoubleCosetTransversal U.toSubgroup W) :
    Function.Injective (omegaUMap k G U hU W hW) := by
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp hU
  rw [injective_iff_map_eq_zero]; intro α hα
  have h1 : restrictGUtoLeft k G hU α = 0 := by
    apply omegaMap_injective k G U hU W hW
    funext x; refine Rep.Smooth.hom_ext_apply fun f ↦ ?_
    rw [omegaMap_apply_apply]
    have hx := completedGroupAlgebraLeftAct_omegaUMap U hU W hW α x f
    rw [congrFun hα x] at hx
    rw [restrictGUtoLeft_apply_apply, ← hx]
    have h0L : completedGroupAlgebraLeftAct k U
        ((0 : ∀ y : W, twistedCompletedSubmodule k U y.1) x).1 f = 0 := by
      change completedGroupAlgebraLeftAct k U (0 : TauCeti.completedGroupAlgebra k U) f = 0
      rw [map_zero]; rfl
    have h0R : ((0 : CategoryTheory.End (indLeftObj k G U (ccSmoothLeftObj k U))).asHom.hom.hom
        (frobIota k G U f) : G → SmoothCompactlySupported U k) x.1 = 0 := by
      change ((0 : indLeftSubmodule U (leftRegularRep k U)) : G → SmoothCompactlySupported U k)
        x.1 = 0
      rfl
    have h0R' : (omegaMap k G U hU W hW 0 x).hom.hom f = 0 := by
      rw [omegaMap_apply_apply, h0R]
    rw [h0L, h0R']
  exact End.ext <| Rep.Smooth.hom_ext_apply fun φ ↦
    (congrArg (fun γ : CategoryTheory.End (indLeftObj k G U (ccSmoothLeftObj k U)) ↦
      γ.asHom.hom.hom φ) h1 : α.asHom.hom.hom φ = 0)

/-- Exact image characterization of `Ω_U`: a family `(λ_x)_{x ∈ W}` with
`λ_x ∈ k[[U]]_x` lies in `Set.range (omegaUMap ...)` if and only if for every `f ∈ C^∞(U, k)`,
`completedGroupAlgebraLeftAct k U λ_x.1 f = 0` for all but finitely many `x ∈ W`. -/
theorem mem_range_omegaUMap_iff (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    [CompactSpace U] (W : Set G) (hW : IsDoubleCosetTransversal U.toSubgroup W)
    (lam : ∀ x : W, twistedCompletedSubmodule k U x.1) :
    lam ∈ Set.range (omegaUMap k G U hU W hW) ↔
      ∀ f : SmoothCompactlySupported U k,
        {x : W | completedGroupAlgebraLeftAct k U (lam x).1 f ≠ 0}.Finite := by
  refine ⟨fun ⟨α, hα⟩ f ↦ ?_, fun hfin ↦ ?_⟩
  · subst hα
    simp_rw [completedGroupAlgebraLeftAct_omegaUMap]
    have hmem := (mem_range_omegaMap_iff k G U hU W hW
      (omegaMap k G U hU W hW (restrictGUtoLeft k G hU α))).mp ⟨_, rfl⟩ f
    refine hmem.subset fun x hx ↦ ?_
    change (omegaMap k G U hU W hW (restrictGUtoLeft k G hU α) x).hom.hom f ≠ 0
    rw [omegaMap_apply_apply, restrictGUtoLeft_apply_apply]
    exact hx
  · let ω : ∀ x : W, resModG (conjInterOpenSubgroup U x.1) (ccSmoothLeftObj k U) ⟶
        conjTwistObj U x.1 (ccSmoothLeftObj k U) := fun x ↦
      ObjectProperty.homMk <| Rep.ofHom
        { toLinearMap := completedGroupAlgebraLeftAct k U (lam x).1
          isIntertwining' := fun u ↦ LinearMap.ext fun f ↦ by
            have htw := (mem_twistedCompletedSubmodule_iff U x.1 (lam x).1).mp (lam x).2 u
            have heval := congrArg
              (fun μ : TauCeti.completedGroupAlgebra k U ↦
                completedGroupAlgebraLeftAct k U μ f) htw
            change completedGroupAlgebraLeftAct k U (lam x).1 (leftRegularRep k U u.1 f) =
              leftRegularRep k U (conjHom U x.1 u) (completedGroupAlgebraLeftAct k U (lam x).1 f)
            simpa [map_mul, mul_apply_eq_comp] using heval }
    have hω_fin : ∀ f : SmoothCompactlySupported U k,
        {x : W | (ω x).hom.hom f ≠ 0}.Finite := fun f ↦ hfin f
    obtain ⟨αl, hαl⟩ := (mem_range_omegaMap_iff k G U hU W hW ω).mpr hω_fin
    have hcomm_U : ∀ (v : U) (φ : indLeftSubmodule U (leftRegularRep k U)),
        αl.asHom.hom.hom (indRightAction k G U hU (v : G) φ) =
          indRightAction k G U hU (v : G) (αl.asHom.hom.hom φ) := fun v ↦
      (omegaMap_comm_right_iff U hU W hW αl v).mpr fun x f ↦ by
        have h1 : ∀ g : SmoothCompactlySupported U k,
            (omegaMap k G U hU W hW αl x).hom.hom g =
              completedGroupAlgebraLeftAct k U (lam x).1 g := fun g ↦ by
          rw [hαl]; rfl
        rw [h1 (rightRegularRep k U v f), h1 f]
        exact completedGroupAlgebraLeftAct_comm_rightRegularRep k U (lam x).1 v f
    let α : CategoryTheory.End (indLeftGUObj k G U hU) :=
      End.of <| ObjectProperty.homMk <| Rep.ofHom
        { toLinearMap := αl.asHom.hom.hom.toLinearMap
          isIntertwining' := fun p ↦ LinearMap.ext fun φ ↦ by
            have hp : indLeftGURep k G U hU p φ =
                indLeftRep U (leftRegularRep k U) p.1
                  (indRightAction k G U hU (p.2 : G) φ) := by
              apply Subtype.ext; ext g u
              rw [coe_indLeftGURep_apply, coe_indLeftRep_apply, coe_indRightAction_apply]
            have h1 := Rep.hom_comm_apply αl.asHom.hom p.1
              (indRightAction k G U hU (p.2 : G) φ)
            have h2 := hcomm_U p.2 φ
            change αl.asHom.hom.hom (indLeftGURep k G U hU p φ) =
              indLeftGURep k G U hU p (αl.asHom.hom.hom φ)
            rw [hp, h1, h2]
            apply Subtype.ext; ext g u
            rw [coe_indLeftGURep_apply]
            change (indLeftRep U (leftRegularRep k U) p.1
              (indRightAction k G U hU (p.2 : G) (αl.asHom.hom.hom φ)) :
                G → SmoothCompactlySupported U k) g u = _
            rw [coe_indLeftRep_apply, coe_indRightAction_apply] }
    refine ⟨α, funext fun x ↦ Subtype.ext <|
      (completedGroupAlgebraEquivEndRight k U).injective <|
      End.ext <| Rep.Smooth.hom_ext_apply fun f ↦ ?_⟩
    rw [completedGroupAlgebraEquivEndRight_apply_apply,
      completedGroupAlgebraEquivEndRight_apply_apply,
      completedGroupAlgebraLeftAct_omegaUMap U hU W hW α x f]
    have hαl_pt : (omegaMap k G U hU W hW αl x).hom.hom f =
        completedGroupAlgebraLeftAct k U (lam x).1 f := by
      rw [hαl]; rfl
    rw [omegaMap_apply_apply] at hαl_pt
    exact hαl_pt

end TwistedSubmoduleAndOmegaU

end Papers.arxiv_2105_06128
