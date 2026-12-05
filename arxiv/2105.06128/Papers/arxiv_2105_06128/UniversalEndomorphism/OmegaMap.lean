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

public import Papers.arxiv_2105_06128.UniversalEndomorphism.Mackey
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic

import TauCeti.Topology.Algebra.Group.Profinite.Basic

/-!
# The Map Ω and Completed Group Ring Endomorphisms

This module formalizes the universal map `Ω` and the profinite isomorphism
`k[[K]] ≃ₐ[k] End_{Mod(K_r)}(C^∞(K, k))` from Section 4 of Ardakov and Schneider, *The Bernstein
center in natural characteristic* (`arXiv:2105.06128`), proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.06128».omegaMap`, `Papers.«arxiv-2105.06128».omegaMap_injective`,
  `Papers.«arxiv-2105.06128».mem_range_omegaMap_iff`,
  `Papers.«arxiv-2105.06128».omegaMap_comm_right_iff`: the embedding `Ω` on
  `End_{Mod(G_ℓ)}(ind_{U_ℓ}^{G_ℓ}(C^∞(U, k)))` and its image characterization.
* `Papers.«arxiv-2105.06128».completedGroupAlgebraLeftAct`,
  `Papers.«arxiv-2105.06128».completedGroupAlgebraEquivEndRight`: action of `k[[K]]` on
  `C^∞(K, k)` and identification `k[[K]] ≃ₐ[k] End_{Mod(K_r)}(C^∞(K, k))`.

## Source correspondence

* `main.tex`:
  * Section 4: `omegaMap` (`f:mapchain`, `f:Omega`, `f:imOmega`),
    `completedGroupAlgebraEquivEndRight`.

## Formalization notes

None.
-/

public section

open CategoryTheory
open scoped Pointwise Topology DirectSum

universe u v w

namespace Papers.arxiv_2105_06128

section OmegaAndCompletedGroupRing

section OmegaMap
variable (k : Type u) (G : Type v) [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

private noncomputable def directSumComponentHom (U : OpenSubgroup G) (W : Set G) (x : W) :
    mackeyObj k G U W ⟶
      indLeftObj k U (conjInterOpenSubgroup U x.1) (conjTwistObj U x.1 (ccSmoothLeftObj k U)) :=
  ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := DirectSum.component k W
        (fun x' : W ↦ indLeftSubmodule (conjInterOpenSubgroup U x'.1)
          (conjTwistRep U x'.1 (leftRegularRep k U))) x
      isIntertwining' := fun u₀ ↦ LinearMap.ext fun Ψ ↦ by
        classical
        change DirectSum.component k W
            (fun x' : W ↦ indLeftSubmodule (conjInterOpenSubgroup U x'.1)
              (conjTwistRep U x'.1 (leftRegularRep k U))) x
            (Representation.directSum
              (fun x' : W ↦ indLeftRep (conjInterOpenSubgroup U x'.1)
                (conjTwistRep U x'.1 (leftRegularRep k U))) u₀ Ψ) =
          indLeftRep (conjInterOpenSubgroup U x.1)
            (conjTwistRep U x.1 (leftRegularRep k U)) u₀
            (DirectSum.component k W
              (fun x' : W ↦ indLeftSubmodule (conjInterOpenSubgroup U x'.1)
                (conjTwistRep U x'.1 (leftRegularRep k U))) x Ψ)
        rw [Representation.directSum_apply, ← DirectSum.apply_eq_component,
          ← DirectSum.apply_eq_component, DirectSum.lmap_apply] }

@[simp] private theorem directSumComponentHom_apply (U : OpenSubgroup G) (W : Set G) (x : W)
    (Ψ : (mackeyObj k G U W).obj.V) :
    (directSumComponentHom k G U W x).hom.hom Ψ = Ψ x := by rfl

/-- The `k`-linear map `Ω` sending `α ∈ End_{Mod(G_ℓ)}(ind_{U_ℓ}^{G_ℓ}(C^∞(U, k)))` to the family
`x ↦ (f ↦ (α (ι f)) x)` in `∏_{x : W} Hom_{Mod((U_x)_ℓ)}(C^∞(U, k), x_* C^∞(U, k))`. -/
noncomputable def omegaMap (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (W : Set G)
    (hW : IsDoubleCosetTransversal U.toSubgroup W) :
    CategoryTheory.End (indLeftObj k G U (ccSmoothLeftObj k U)) →ₗ[k]
      ∀ x : W, (resModG (conjInterOpenSubgroup U x.1) (ccSmoothLeftObj k U) ⟶
        conjTwistObj U x.1 (ccSmoothLeftObj k U)) where
  toFun α x :=
    frobRecSecondEquiv hU (conjInterOpenSubgroup U x.1) (ccSmoothLeftObj k U)
      (conjTwistObj U x.1 (ccSmoothLeftObj k U))
      (frobRecFirstEquiv k G U α ≫ (mackeyIso k G U W hW).hom ≫ directSumComponentHom k G U W x)
  map_add' _ _ := funext fun _ ↦ by simp [Preadditive.add_comp]
  map_smul' _ _ := funext fun _ ↦ by simp [Linear.smul_comp]

private theorem omegaMap_eq_frobRecSecondEquiv (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (W : Set G) (hW : IsDoubleCosetTransversal U.toSubgroup W)
    (α : CategoryTheory.End (indLeftObj k G U (ccSmoothLeftObj k U))) (x : W) :
    omegaMap k G U hU W hW α x =
      frobRecSecondEquiv hU (conjInterOpenSubgroup U x.1) (ccSmoothLeftObj k U)
        (conjTwistObj U x.1 (ccSmoothLeftObj k U))
        (frobRecFirstEquiv k G U α ≫ (mackeyIso k G U W hW).hom ≫
          directSumComponentHom k G U W x) := rfl

variable {k G} in
@[simp, grind =] theorem omegaMap_apply_apply (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (W : Set G) (hW : IsDoubleCosetTransversal U.toSubgroup W)
    (α : CategoryTheory.End (indLeftObj k G U (ccSmoothLeftObj k U))) (x : W)
    (f : SmoothCompactlySupported U k) :
    (omegaMap k G U hU W hW α x).hom.hom f =
      (α.asHom.hom.hom (frobIota k G U f) : G → SmoothCompactlySupported U k) x.1 := by
  rw [omegaMap_eq_frobRecSecondEquiv, frobRecSecondEquiv_apply_apply]
  have hcomp : ((frobRecFirstEquiv k G U α ≫ (mackeyIso k G U W hW).hom ≫
      directSumComponentHom k G U W x).hom.hom f : U → SmoothCompactlySupported U k) 1 =
      (mackeyLinearEquiv U (leftRegularRep k U) W hW
        ((frobRecFirstEquiv k G U α).hom.hom f) x : U → SmoothCompactlySupported U k) 1 := by
    change ((directSumComponentHom k G U W x).hom.hom
      ((mackeyIso k G U W hW).hom.hom.hom ((frobRecFirstEquiv k G U α).hom.hom f)) :
        U → SmoothCompactlySupported U k) 1 = _
    rw [directSumComponentHom_apply, mackeyIso_hom_apply]
  rw [hcomp, coe_mackeyLinearEquiv_apply, frobRecFirstEquiv_apply_apply,
    OneMemClass.coe_one, one_mul]

/-- Injectivity of `Ω`. -/
theorem omegaMap_injective (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (W : Set G)
    (hW : IsDoubleCosetTransversal U.toSubgroup W) :
    Function.Injective (omegaMap k G U hU W hW) := by
  rw [injective_iff_map_eq_zero]; intro α hα
  apply (frobRecFirstEquiv k G U).injective; rw [map_zero]
  refine Rep.Smooth.hom_ext_apply fun f ↦ ?_
  apply (mackeyLinearEquiv U (leftRegularRep k U) W hW).injective
  have hf0 : (0 : ccSmoothLeftObj k U ⟶
      resModG U (indLeftObj k G U (ccSmoothLeftObj k U))).hom.hom f = 0 := rfl
  rw [hf0, map_zero]
  refine DFinsupp.ext fun x ↦ ?_
  have hx0 : frobRecFirstEquiv k G U α ≫ (mackeyIso k G U W hW).hom ≫
      directSumComponentHom k G U W x = 0 :=
    (frobRecSecondEquiv hU (conjInterOpenSubgroup U x.1) (ccSmoothLeftObj k U)
      (conjTwistObj U x.1 (ccSmoothLeftObj k U))).injective
      (by simpa [omegaMap] using congrFun hα x)
  have hev := congrArg (fun η : ccSmoothLeftObj k U ⟶ _ ↦ η.hom.hom f) hx0
  change (directSumComponentHom k G U W x).hom.hom
      ((mackeyIso k G U W hW).hom.hom.hom ((frobRecFirstEquiv k G U α).hom.hom f)) = 0 at hev
  rwa [directSumComponentHom_apply, mackeyIso_hom_apply] at hev

/-- Exact image characterization of `Ω`: a family `(ω_x)_{x ∈ W}` lies in `Set.range (omegaMap ...)`
if and only if for every `f ∈ C^∞(U, k)`, `{x : W | ω_x f ≠ 0}` is finite. -/
theorem mem_range_omegaMap_iff (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (W : Set G)
    (hW : IsDoubleCosetTransversal U.toSubgroup W)
    (ω : ∀ x : W, (resModG (conjInterOpenSubgroup U x.1) (ccSmoothLeftObj k U) ⟶
      conjTwistObj U x.1 (ccSmoothLeftObj k U))) :
    ω ∈ Set.range (omegaMap k G U hU W hW) ↔
      ∀ f : SmoothCompactlySupported U k, {x : W | (ω x).hom.hom f ≠ 0}.Finite := by
  classical
  refine ⟨fun ⟨α, hα⟩ f ↦ ?_, fun hfin ↦ ?_⟩
  · subst hα
    refine (mackeyLinearEquiv U (leftRegularRep k U) W hW
      (α.asHom.hom.hom (frobIota k G U f))).support.finite_toSet.subset fun x hx ↦ ?_
    rw [Finset.mem_coe, DFinsupp.mem_support_toFun]; intro h0; apply hx
    rw [omegaMap_apply_apply]
    have h1 := congrArg (fun ψ : indLeftSubmodule (conjInterOpenSubgroup U x.1)
      (conjTwistRep U x.1 (leftRegularRep k U)) ↦ (ψ : U → SmoothCompactlySupported U k) 1) h0
    simpa [coe_mackeyLinearEquiv_apply] using h1
  · have : CompactSpace U := isCompact_iff_compactSpace.mp hU
    let β : ∀ x : W, ccSmoothLeftObj k U ⟶
        indLeftObj k U (conjInterOpenSubgroup U x.1) (conjTwistObj U x.1 (ccSmoothLeftObj k U)) :=
      fun x ↦ (frobRecSecondEquiv hU (conjInterOpenSubgroup U x.1) (ccSmoothLeftObj k U)
        (conjTwistObj U x.1 (ccSmoothLeftObj k U))).symm (ω x)
    have hβfin : ∀ f : SmoothCompactlySupported U k,
        ({x : W | (β x).hom.hom f ≠ 0}).Finite := fun f ↦ by
      obtain ⟨N, hN⟩ := Representation.isSmooth_iff.mp
        (isSmooth_leftRegularRep (k := k) (G := U)) f
      have : DiscreteTopology (U ⧸ N.toSubgroup) :=
        QuotientGroup.discreteTopology_iff.mpr N.isOpen
      have : Finite (U ⧸ N.toSubgroup) :=
        Set.finite_univ_iff.mp
          (isCompact_univ : IsCompact (Set.univ : Set (U ⧸ N.toSubgroup))).finite_of_discrete
      refine (Set.finite_iUnion fun q : U ⧸ N.toSubgroup ↦
        hfin (leftRegularRep k U q.out f)).subset fun x hx ↦ ?_
      have hex : ∃ u : U, ((β x).hom.hom f : U → SmoothCompactlySupported U k) u ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 : (β x).hom.hom f = 0 := Subtype.ext (funext hall)
        exact hx h0
      obtain ⟨u, hu⟩ := hex
      let q : U ⧸ N.toSubgroup := QuotientGroup.mk u⁻¹
      have hrel : q.out⁻¹ * u⁻¹ ∈ N := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
      have hfeq : leftRegularRep k U u⁻¹ f = leftRegularRep k U q.out f := by
        calc
          leftRegularRep k U u⁻¹ f = leftRegularRep k U (q.out * (q.out⁻¹ * u⁻¹)) f := by
            rw [mul_inv_cancel_left]
          _ = leftRegularRep k U q.out (leftRegularRep k U (q.out⁻¹ * u⁻¹) f) := by
            rw [map_mul, mul_apply_eq_comp]
          _ = leftRegularRep k U q.out f := by rw [hN _ hrel]
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      change (ω x).hom.hom (leftRegularRep k U q.out f) ≠ 0
      rw [← hfeq, ← coe_frobRecSecondEquiv_symm_apply hU (conjInterOpenSubgroup U x.1)
        (ccSmoothLeftObj k U) (conjTwistObj U x.1 (ccSmoothLeftObj k U)) (ω x) f u]
      exact hu
    let bfun : SmoothCompactlySupported U k →
        ⨁ x : W, indLeftSubmodule (conjInterOpenSubgroup U x.1)
          (conjTwistRep U x.1 (leftRegularRep k U)) :=
      fun f ↦ DFinsupp.mk (hβfin f).toFinset fun x ↦ (β x.1).hom.hom f
    have hbfun_apply : ∀ (f : SmoothCompactlySupported U k) (x : W), bfun f x = (β x).hom.hom f :=
      fun f x ↦ by
        dsimp only [bfun]; rw [DFinsupp.mk_apply]; split_ifs with hm; · rfl
        · symm; simpa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hm
    let B : ccSmoothLeftObj k U ⟶ mackeyObj k G U W :=
      ObjectProperty.homMk <| Rep.ofHom
        { toLinearMap :=
            { toFun := bfun
              map_add' := fun f₁ f₂ ↦ DFinsupp.ext fun x ↦ by
                rw [DFinsupp.coe_add, Pi.add_apply, hbfun_apply, hbfun_apply, hbfun_apply]
                exact map_add (β x).hom.hom.toLinearMap f₁ f₂
              map_smul' := fun c f ↦ DFinsupp.ext fun x ↦ by
                rw [RingHom.id_apply, DFinsupp.coe_smul, Pi.smul_apply, hbfun_apply, hbfun_apply]
                exact map_smul (β x).hom.hom.toLinearMap c f }
          isIntertwining' := fun u₀ ↦ LinearMap.ext fun f ↦ DFinsupp.ext fun x ↦ by
            change bfun (leftRegularRep k U u₀ f) x =
              (Representation.directSum _ u₀ (bfun f)) x
            rw [hbfun_apply, Representation.directSum_apply, DirectSum.lmap_apply, hbfun_apply]
            exact Rep.hom_comm_apply (β x).hom u₀ f }
    let α := (frobRecFirstEquiv k G U).symm (B ≫ (mackeyIso k G U W hW).inv)
    refine ⟨α, funext fun x ↦ ?_⟩
    have hcomp : frobRecFirstEquiv k G U α ≫ (mackeyIso k G U W hW).hom ≫
        directSumComponentHom k G U W x = β x := by
      have hα : frobRecFirstEquiv k G U α = B ≫ (mackeyIso k G U W hW).inv :=
        (frobRecFirstEquiv k G U).apply_symm_apply _
      rw [hα, Category.assoc, ← Category.assoc (mackeyIso k G U W hW).inv, Iso.inv_hom_id,
        Category.id_comp]
      refine Rep.Smooth.hom_ext_apply fun f ↦ ?_
      exact hbfun_apply f x
    change frobRecSecondEquiv hU _ _ _ (frobRecFirstEquiv k G U α ≫
      (mackeyIso k G U W hW).hom ≫ directSumComponentHom k G U W x) = ω x
    rw [hcomp]; exact (frobRecSecondEquiv hU _ _ _).apply_symm_apply (ω x)

variable {k G} in
/-- `omegaMap` preserves `U_r`-equivariance in both directions. -/
theorem omegaMap_comm_right_iff (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (W : Set G)
    (hW : IsDoubleCosetTransversal U.toSubgroup W)
    (α : CategoryTheory.End (indLeftObj k G U (ccSmoothLeftObj k U))) (v : U) :
    (∀ φ, α.asHom.hom.hom (indRightAction k G U hU (v : G) φ) =
        indRightAction k G U hU (v : G) (α.asHom.hom.hom φ)) ↔
      ∀ x : W, ∀ f, (omegaMap k G U hU W hW α x).hom.hom (rightRegularRep k U v f) =
        rightRegularRep k U v ((omegaMap k G U hU W hW α x).hom.hom f) := by
  rw [frobRecFirstEquiv_comm_right_iff U hU α v]
  refine ⟨fun h x f ↦ ?_, fun h f ↦ ?_⟩
  · rw [omegaMap_apply_apply, omegaMap_apply_apply, ← frobRecFirstEquiv_apply_apply,
      ← frobRecFirstEquiv_apply_apply, h f, coe_indRightAction_of_mem]
  · apply (mackeyLinearEquiv U (leftRegularRep k U) W hW).injective
    rw [mackeyLinearEquiv_indRightAction U hU W hW v]
    classical
    refine DFinsupp.ext fun x ↦ ?_
    let βx := frobRecFirstEquiv k G U α ≫ (mackeyIso k G U W hW).hom ≫
      directSumComponentHom k G U W x
    have hβx := (frobRecSecondEquiv_comm_right_iff U hU x.1 βx v).mpr (h x) f
    have hβx_eq (g : SmoothCompactlySupported U k) :
        βx.hom.hom g = (mackeyLinearEquiv U (leftRegularRep k U) W hW)
          ((frobRecFirstEquiv k G U α).hom.hom g) x := by
      change (directSumComponentHom k G U W x).hom.hom
        ((mackeyIso k G U W hW).hom.hom.hom ((frobRecFirstEquiv k G U α).hom.hom g)) = _
      rw [directSumComponentHom_apply, mackeyIso_hom_apply]
    rw [hβx_eq (rightRegularRep k U v f), hβx_eq f] at hβx
    rw [hβx, Representation.directSum_apply, DirectSum.lmap_apply]

end OmegaMap

section CompletedGroupAlgebraAction
variable (k : Type u) (K : Type v) [CommRing k] [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [TotallyDisconnectedSpace K]

private noncomputable abbrev leftInvSubmodule (N : OpenNormalSubgroup K) :
    Submodule k (SmoothCompactlySupported K k) :=
  Representation.invariants ((leftRegularRep k K).comp N.toSubgroup.subtype)

omit [CompactSpace K] [TotallyDisconnectedSpace K] in
private theorem leftRegularRep_mem_leftInvSubmodule (N : OpenNormalSubgroup K) (g : K)
    (f : leftInvSubmodule k K N) :
    leftRegularRep k K g f.1 ∈ leftInvSubmodule k K N := by
  rw [Representation.mem_invariants]
  intro n
  have hconj : g⁻¹ * (n : K) * g ∈ N.toSubgroup := N.isNormal'.conj_mem' (n : K) n.2 g
  have hfix : leftRegularRep k K (g⁻¹ * (n : K) * g) f.1 = f.1 :=
    (Representation.mem_invariants _ _).mp f.2 ⟨g⁻¹ * (n : K) * g, hconj⟩
  change leftRegularRep k K (n : K) (leftRegularRep k K g f.1) = leftRegularRep k K g f.1
  calc
    leftRegularRep k K (n : K) (leftRegularRep k K g f.1) =
        leftRegularRep k K (g * (g⁻¹ * (n : K) * g)) f.1 := by
      rw [← mul_apply_eq_comp, ← map_mul]; congr 2; group
    _ = leftRegularRep k K g (leftRegularRep k K (g⁻¹ * (n : K) * g) f.1) := by
      rw [map_mul, mul_apply_eq_comp]
    _ = leftRegularRep k K g f.1 := by rw [hfix]

private def quotLeftRep (N : OpenNormalSubgroup K) :
    Representation k (K ⧸ N.toSubgroup) (leftInvSubmodule k K N) where
  toFun q :=
    { toFun := fun f ↦ Quotient.liftOn' q
        (fun g ↦ ⟨leftRegularRep k K g f.1, leftRegularRep_mem_leftInvSubmodule k K N g f⟩)
        fun g₁ g₂ hrel ↦ Subtype.ext <| by
          have hm : g₁⁻¹ * g₂ ∈ N.toSubgroup := QuotientGroup.leftRel_apply.mp hrel
          have hfix : leftRegularRep k K (g₁⁻¹ * g₂) f.1 = f.1 :=
            (Representation.mem_invariants _ _).mp f.2 ⟨g₁⁻¹ * g₂, hm⟩
          have hcalc : leftRegularRep k K g₂ f.1 = leftRegularRep k K g₁ f.1 := calc
            leftRegularRep k K g₂ f.1 = leftRegularRep k K (g₁ * (g₁⁻¹ * g₂)) f.1 := by
              rw [mul_inv_cancel_left]
            _ = leftRegularRep k K g₁ (leftRegularRep k K (g₁⁻¹ * g₂) f.1) := by
              rw [map_mul, mul_apply_eq_comp]
            _ = leftRegularRep k K g₁ f.1 := by rw [hfix]
          exact hcalc.symm
      map_add' := fun f₁ f₂ ↦ by
        induction q using Quotient.inductionOn' with
        | h g => exact Subtype.ext (map_add _ f₁.1 f₂.1)
      map_smul' := fun c f ↦ by
        induction q using Quotient.inductionOn' with
        | h g => exact Subtype.ext (map_smul _ c f.1) }
  map_one' := LinearMap.ext fun f ↦ Subtype.ext (by change leftRegularRep k K 1 f.1 = f.1; simp)
  map_mul' q₁ q₂ := LinearMap.ext fun f ↦ by
    induction q₁ using Quotient.inductionOn' with | h g₁ => ?_
    induction q₂ using Quotient.inductionOn' with | h g₂ => ?_
    exact Subtype.ext (by change leftRegularRep k K (g₁ * g₂) f.1 = _; simp [map_mul])

private noncomputable def actOnLeftInv (N : OpenNormalSubgroup K) :
    TauCeti.completedGroupAlgebra k K →ₐ[k] Module.End k (leftInvSubmodule k K N) :=
  (quotLeftRep k K N).asAlgebraHom.comp (TauCeti.completedGroupAlgebra.proj k K N)

omit [CompactSpace K] [TotallyDisconnectedSpace K] in
private theorem actOnLeftInv_compat {N₁ N₂ : OpenNormalSubgroup K} (h : N₁ ≤ N₂)
    (lam : TauCeti.completedGroupAlgebra k K) (f : SmoothCompactlySupported K k)
    (hf₁ : f ∈ leftInvSubmodule k K N₁) (hf₂ : f ∈ leftInvSubmodule k K N₂) :
    (actOnLeftInv k K N₂ lam ⟨f, hf₂⟩).1 = (actOnLeftInv k K N₁ lam ⟨f, hf₁⟩).1 := by
  suffices ∀ a : MonoidAlgebra k (K ⧸ N₁.toSubgroup),
      ((quotLeftRep k K N₂).asAlgebraHom
        (MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE h) a) ⟨f, hf₂⟩).1 =
      ((quotLeftRep k K N₁).asAlgebraHom a ⟨f, hf₁⟩).1 by
    change ((quotLeftRep k K N₂).asAlgebraHom
      (TauCeti.completedGroupAlgebra.proj k K N₂ lam) ⟨f, hf₂⟩).1 = _
    rw [← TauCeti.completedGroupAlgebra.mapDomain_mapOfLE_proj h lam]
    exact this (TauCeti.completedGroupAlgebra.proj k K N₁ lam)
  intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y ihx ihy =>
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add]
    exact congrArg₂ (· + ·) ihx ihy
  | single q₁ c =>
    rw [MonoidAlgebra.mapDomain_single]
    induction q₁ using Quotient.inductionOn' with | h g => ?_
    change ((quotLeftRep k K N₂).asAlgebraHom
      (MonoidAlgebra.single (TauCeti.QuotientGroup.mapOfLE h (g : K ⧸ N₁.toSubgroup)) c)
        ⟨f, hf₂⟩).1 = _
    rw [TauCeti.QuotientGroup.mapOfLE_mk, Representation.asAlgebraHom_single,
      Representation.asAlgebraHom_single]
    rfl

omit [CompactSpace K] [TotallyDisconnectedSpace K] in
private theorem actOnLeftInv_indep (N₁ N₂ : OpenNormalSubgroup K)
    (lam : TauCeti.completedGroupAlgebra k K) (f : SmoothCompactlySupported K k)
    (hf₁ : f ∈ leftInvSubmodule k K N₁) (hf₂ : f ∈ leftInvSubmodule k K N₂) :
    (actOnLeftInv k K N₁ lam ⟨f, hf₁⟩).1 = (actOnLeftInv k K N₂ lam ⟨f, hf₂⟩).1 := by
  let N : OpenNormalSubgroup K :=
    { toSubgroup := N₁.toSubgroup ⊓ N₂.toSubgroup
      isOpen' := N₁.isOpen.inter N₂.isOpen
      isNormal' := Subgroup.normal_inf_normal N₁.toSubgroup N₂.toSubgroup }
  have hfN : f ∈ leftInvSubmodule k K N :=
    (Representation.mem_invariants _ _).mpr fun n ↦
      (Representation.mem_invariants _ _).mp hf₁ ⟨n.1, n.2.1⟩
  have h1 : N ≤ N₁ := fun _ hx ↦ hx.1
  have h2 : N ≤ N₂ := fun _ hx ↦ hx.2
  rw [actOnLeftInv_compat k K h1 lam f hfN hf₁, actOnLeftInv_compat k K h2 lam f hfN hf₂]

private theorem exists_openNormal_leftInv (f : SmoothCompactlySupported K k) :
    ∃ N : OpenNormalSubgroup K, f ∈ leftInvSubmodule k K N := by
  obtain ⟨N, hNnorm, hNopen, _, hfix⟩ :=
    Representation.IsSmooth.exists_open_normal_fixing_span_orbit
      (isSmooth_leftRegularRep (k := k) (G := K)) f
  refine ⟨{ toSubgroup := N, isOpen' := hNopen, isNormal' := hNnorm },
    (Representation.mem_invariants _ _).mpr fun n ↦ hfix n.1 n.2 f ?_⟩
  exact Submodule.subset_span ⟨1, by simp⟩

/-- Canonical `k`-algebra action of `completedGroupAlgebra k K` (`k[[K]]`) on `C^∞(K, k)`
extending `leftRegularRep k K`. -/
noncomputable def completedGroupAlgebraLeftAct :
    TauCeti.completedGroupAlgebra k K →ₐ[k] Module.End k (SmoothCompactlySupported K k) where
  toFun lam :=
    { toFun := fun f ↦
        (actOnLeftInv k K (exists_openNormal_leftInv k K f).choose lam
          ⟨f, (exists_openNormal_leftInv k K f).choose_spec⟩).1
      map_add' := fun f₁ f₂ ↦ by
        let N₁ := (exists_openNormal_leftInv k K f₁).choose
        let N₂ := (exists_openNormal_leftInv k K f₂).choose
        let N : OpenNormalSubgroup K :=
          { toSubgroup := N₁.toSubgroup ⊓ N₂.toSubgroup
            isOpen' := N₁.isOpen.inter N₂.isOpen
            isNormal' := Subgroup.normal_inf_normal N₁.toSubgroup N₂.toSubgroup }
        have hf₁ : f₁ ∈ leftInvSubmodule k K N :=
          (Representation.mem_invariants _ _).mpr fun n ↦
            (Representation.mem_invariants _ _).mp
              (exists_openNormal_leftInv k K f₁).choose_spec ⟨n.1, n.2.1⟩
        have hf₂ : f₂ ∈ leftInvSubmodule k K N :=
          (Representation.mem_invariants _ _).mpr fun n ↦
            (Representation.mem_invariants _ _).mp
              (exists_openNormal_leftInv k K f₂).choose_spec ⟨n.1, n.2.2⟩
        rw [actOnLeftInv_indep k K _ N lam (f₁ + f₂) _ (Submodule.add_mem _ hf₁ hf₂),
          actOnLeftInv_indep k K _ N lam f₁ _ hf₁, actOnLeftInv_indep k K _ N lam f₂ _ hf₂]
        exact congrArg Subtype.val (map_add (actOnLeftInv k K N lam) ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩)
      map_smul' := fun c f ↦ by
        let N := (exists_openNormal_leftInv k K f).choose
        have hf : f ∈ leftInvSubmodule k K N := (exists_openNormal_leftInv k K f).choose_spec
        rw [RingHom.id_apply, actOnLeftInv_indep k K _ N lam (c • f) _ (Submodule.smul_mem _ c hf)]
        exact congrArg Subtype.val (map_smul (actOnLeftInv k K N lam) c ⟨f, hf⟩) }
  map_one' := LinearMap.ext fun f ↦ by
    change (actOnLeftInv k K _ 1 ⟨f, _⟩).1 = f; rw [map_one]; rfl
  map_mul' lam₁ lam₂ := LinearMap.ext fun f ↦ by
    let N := (exists_openNormal_leftInv k K f).choose
    have hf : f ∈ leftInvSubmodule k K N := (exists_openNormal_leftInv k K f).choose_spec
    let g := actOnLeftInv k K N lam₂ ⟨f, hf⟩
    change (actOnLeftInv k K N (lam₁ * lam₂) ⟨f, hf⟩).1 =
      (actOnLeftInv k K _ lam₁ ⟨g.1, _⟩).1
    rw [actOnLeftInv_indep k K _ N lam₁ g.1 _ g.2, map_mul]; rfl
  map_zero' := LinearMap.ext fun f ↦ by
    change (actOnLeftInv k K _ 0 ⟨f, _⟩).1 = 0; rw [map_zero]; rfl
  map_add' lam₁ lam₂ := LinearMap.ext fun f ↦ by
    change (actOnLeftInv k K _ (lam₁ + lam₂) ⟨f, _⟩).1 = _; rw [map_add]; rfl
  commutes' c := LinearMap.ext fun f ↦ by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change (actOnLeftInv k K _ (c • 1) ⟨f, _⟩).1 = c • f
    rw [map_smul, map_one]; rfl

private theorem completedGroupAlgebraLeftAct_eq_actOnLeftInv
    (lam : TauCeti.completedGroupAlgebra k K) (N : OpenNormalSubgroup K)
    (f : SmoothCompactlySupported K k) (hf : f ∈ leftInvSubmodule k K N) :
    completedGroupAlgebraLeftAct k K lam f = (actOnLeftInv k K N lam ⟨f, hf⟩).1 :=
  actOnLeftInv_indep k K _ N lam f _ hf

@[simp] theorem completedGroupAlgebraLeftAct_of (u : K) (f : SmoothCompactlySupported K k) :
    completedGroupAlgebraLeftAct k K (TauCeti.completedGroupAlgebra.of k K u) f =
      leftRegularRep k K u f := by
  obtain ⟨N, hf⟩ := exists_openNormal_leftInv k K f
  rw [completedGroupAlgebraLeftAct_eq_actOnLeftInv k K _ N f hf]
  change ((quotLeftRep k K N).asAlgebraHom
    (TauCeti.completedGroupAlgebra.proj k K N (TauCeti.completedGroupAlgebra.of k K u))
    ⟨f, hf⟩).1 = _
  rw [TauCeti.completedGroupAlgebra.proj_of, Representation.asAlgebraHom_single, one_smul]
  rfl

/-- If `f` is left `N`-invariant and `proj k K N lam = 0`, then `lam` kills `f`. -/
theorem completedGroupAlgebraLeftAct_eq_zero_of_proj_eq_zero
    (lam : TauCeti.completedGroupAlgebra k K) (N : OpenNormalSubgroup K)
    (f : SmoothCompactlySupported K k) (hf : ∀ n : N, leftRegularRep k K n f = f)
    (hlam : TauCeti.completedGroupAlgebra.proj k K N lam = 0) :
    completedGroupAlgebraLeftAct k K lam f = 0 := by
  have hf' : f ∈ leftInvSubmodule k K N := (Representation.mem_invariants _ _).mpr hf
  rw [completedGroupAlgebraLeftAct_eq_actOnLeftInv k K lam N f hf']
  change ((quotLeftRep k K N).asAlgebraHom
    (TauCeti.completedGroupAlgebra.proj k K N lam) ⟨f, hf'⟩).1 = 0
  rw [hlam, map_zero]
  rfl

/-- If `f` is left `N`-invariant and `lam₁`, `lam₂` agree at level `N`, they act identically on
`f`. -/
theorem completedGroupAlgebraLeftAct_eq_of_proj_eq
    {lam₁ lam₂ : TauCeti.completedGroupAlgebra k K} (N : OpenNormalSubgroup K)
    {f : SmoothCompactlySupported K k} (hf : ∀ n : N, leftRegularRep k K n f = f)
    (hlam : TauCeti.completedGroupAlgebra.proj k K N lam₁ =
      TauCeti.completedGroupAlgebra.proj k K N lam₂) :
    completedGroupAlgebraLeftAct k K lam₁ f = completedGroupAlgebraLeftAct k K lam₂ f := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
  exact completedGroupAlgebraLeftAct_eq_zero_of_proj_eq_zero k K (lam₁ - lam₂) N f hf
    (by rw [map_sub, hlam, sub_self])

theorem completedGroupAlgebraLeftAct_comm_rightRegularRep
    (lam : TauCeti.completedGroupAlgebra k K) (v : K) (f : SmoothCompactlySupported K k) :
    completedGroupAlgebraLeftAct k K lam (rightRegularRep k K v f) =
      rightRegularRep k K v (completedGroupAlgebraLeftAct k K lam f) := by
  obtain ⟨N, hf⟩ := exists_openNormal_leftInv k K f
  have hrf : rightRegularRep k K v f ∈ leftInvSubmodule k K N :=
    (Representation.mem_invariants _ _).mpr fun n ↦ by
      have hn := (Representation.mem_invariants _ _).mp hf n
      change leftRegularRep k K (n : K) f = f at hn
      change leftRegularRep k K (n : K) (rightRegularRep k K v f) = rightRegularRep k K v f
      rw [leftRegularRep_comm_rightRegularRep, hn]
  rw [completedGroupAlgebraLeftAct_eq_actOnLeftInv k K lam N _ hrf,
    completedGroupAlgebraLeftAct_eq_actOnLeftInv k K lam N f hf]
  suffices ∀ a : MonoidAlgebra k (K ⧸ N.toSubgroup),
      ((quotLeftRep k K N).asAlgebraHom a ⟨rightRegularRep k K v f, hrf⟩).1 =
        rightRegularRep k K v (((quotLeftRep k K N).asAlgebraHom a ⟨f, hf⟩).1) from
    this (TauCeti.completedGroupAlgebra.proj k K N lam)
  intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [map_add, ihx, ihy]
  | single q c =>
    induction q using Quotient.inductionOn' with | h g => ?_
    have hL : ((quotLeftRep k K N).asAlgebraHom
        (MonoidAlgebra.single (QuotientGroup.mk g) c) ⟨rightRegularRep k K v f, hrf⟩).1 =
        c • leftRegularRep k K g (rightRegularRep k K v f) := by
      rw [Representation.asAlgebraHom_single]; rfl
    have hR : ((quotLeftRep k K N).asAlgebraHom
        (MonoidAlgebra.single (QuotientGroup.mk g) c) ⟨f, hf⟩).1 =
        c • leftRegularRep k K g f := by
      rw [Representation.asAlgebraHom_single]; rfl
    rw [hL, hR, map_smul, leftRegularRep_comm_rightRegularRep]

private noncomputable def completedGroupAlgebraToEndRight :
    TauCeti.completedGroupAlgebra k K →ₐ[k] CategoryTheory.End (ccSmoothRightObj k K) where
  toFun lam := End.of <| ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := completedGroupAlgebraLeftAct k K lam
      isIntertwining' := fun v ↦ LinearMap.ext fun f ↦
        completedGroupAlgebraLeftAct_comm_rightRegularRep k K lam v f }
  map_one' := by ext f; simp
  map_mul' _ _ := by ext f; simp [End.mul_asHom]
  map_zero' := by ext f; simp
  map_add' lam₁ lam₂ := End.ext <| Rep.Smooth.hom_ext_apply fun f ↦
    congrArg (fun T : Module.End k (SmoothCompactlySupported K k) ↦ T f)
      (map_add (completedGroupAlgebraLeftAct k K) lam₁ lam₂)
  commutes' c := End.ext <| Rep.Smooth.hom_ext_apply fun f ↦ by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change completedGroupAlgebraLeftAct k K (c • 1) f = c • f
    rw [map_smul, map_one]; rfl

private noncomputable def normalCharFun (N : OpenNormalSubgroup K) :
    SmoothCompactlySupported K k :=
  charFunLeftCoset k (1 : K) N.toOpenSubgroup N.toOpenSubgroup.isClosed.isCompact

private theorem normalCharFun_mem_leftInv (N : OpenNormalSubgroup K) :
    normalCharFun k K N ∈ leftInvSubmodule k K N := by
  rw [Representation.mem_invariants]; intro n
  ext y; classical
  change leftRegularRep k K (n : K) (charFunLeftCoset k 1 N.toOpenSubgroup _) y =
    charFunLeftCoset k 1 N.toOpenSubgroup _ y
  rw [leftRegularRep_charFunLeftCoset, mul_one,
    charFunLeftCoset_apply, charFunLeftCoset_apply, inv_one, one_mul]
  have heq : (n : K)⁻¹ * y ∈ N.toOpenSubgroup ↔ y ∈ N.toOpenSubgroup :=
    ⟨fun h ↦ by simpa using N.mul_mem n.2 h, fun h ↦ N.mul_mem (N.inv_mem n.2) h⟩
  simp only [heq]

private theorem leftRegularRep_normalCharFun_eq_right (N : OpenNormalSubgroup K) (x : K) :
    charFunLeftCoset k x N.toOpenSubgroup N.toOpenSubgroup.isClosed.isCompact =
      rightRegularRep k K x⁻¹ (normalCharFun k K N) := by
  ext y
  change charFunLeftCoset k x N.toOpenSubgroup _ y =
    normalCharFun k K N (y * x⁻¹)
  classical
  rw [charFunLeftCoset_apply x N.toOpenSubgroup N.toOpenSubgroup.isClosed.isCompact y]
  rw [normalCharFun,
    charFunLeftCoset_apply (1 : K) N.toOpenSubgroup N.toOpenSubgroup.isClosed.isCompact (y * x⁻¹)]
  rw [inv_one, one_mul]
  have heq : x⁻¹ * y ∈ N.toOpenSubgroup ↔ y * x⁻¹ ∈ N.toOpenSubgroup :=
    ⟨fun h ↦ by simpa [mul_assoc] using N.isNormal'.conj_mem (x⁻¹ * y) h x,
      fun h ↦ by simpa [mul_assoc] using N.isNormal'.conj_mem (y * x⁻¹) h x⁻¹⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (heq.mp h1))
  · exact False.elim (h1 (heq.mpr h2))
  · rfl

private theorem completedGroupAlgebraLeftAct_normalCharFun
    (lam : TauCeti.completedGroupAlgebra k K) (N : OpenNormalSubgroup K)
    (q : K ⧸ N.toSubgroup) :
    completedGroupAlgebraLeftAct k K lam (normalCharFun k K N) q.out =
      (TauCeti.completedGroupAlgebra.proj k K N lam).coeff q := by
  rw [completedGroupAlgebraLeftAct_eq_actOnLeftInv k K lam N _ (normalCharFun_mem_leftInv k K N)]
  suffices ∀ a : MonoidAlgebra k (K ⧸ N.toSubgroup),
      ((quotLeftRep k K N).asAlgebraHom a ⟨normalCharFun k K N,
        normalCharFun_mem_leftInv k K N⟩).1 q.out = a.coeff q from
    this (TauCeti.completedGroupAlgebra.proj k K N lam)
  intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [map_add, ihx, ihy]
  | single q' c =>
    classical
    induction q' using Quotient.inductionOn' with | h g => ?_
    rw [Representation.asAlgebraHom_single]
    change c * (leftRegularRep k K g (normalCharFun k K N) q.out) =
      (MonoidAlgebra.single (QuotientGroup.mk g) c).coeff q
    rw [normalCharFun, leftRegularRep_charFunLeftCoset, mul_one, charFunLeftCoset_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hmem : g⁻¹ * q.out ∈ N.toOpenSubgroup
    · have hq : QuotientGroup.mk g = q :=
        (QuotientGroup.eq.mpr hmem).trans (QuotientGroup.out_eq' q)
      simp [hmem, hq]
    · have hq : QuotientGroup.mk g ≠ q := fun heq ↦ hmem <|
        QuotientGroup.eq.mp (heq.trans (QuotientGroup.out_eq' q).symm)
      simp [hmem, hq]

private theorem endRight_normalCharFun_const (β : CategoryTheory.End (ccSmoothRightObj k K))
    (N : OpenNormalSubgroup K) {g₁ g₂ : K}
    (hq : (QuotientGroup.mk g₁ : K ⧸ N.toSubgroup) = QuotientGroup.mk g₂) :
    (β.asHom.hom.hom (normalCharFun k K N)) g₁ =
      (β.asHom.hom.hom (normalCharFun k K N)) g₂ := by
  have hn : g₁⁻¹ * g₂ ∈ N.toOpenSubgroup := QuotientGroup.eq.mp hq
  have hinv : rightRegularRep k K (g₁⁻¹ * g₂) (normalCharFun k K N) = normalCharFun k K N :=
    rightRegularRep_charFunLeftCoset_of_mem N.toOpenSubgroup _ hn 1
  have hcomm := Rep.hom_comm_apply β.asHom.hom (g₁⁻¹ * g₂) (normalCharFun k K N)
  change β.asHom.hom.hom (rightRegularRep k K (g₁⁻¹ * g₂) (normalCharFun k K N)) =
    rightRegularRep k K (g₁⁻¹ * g₂) (β.asHom.hom.hom (normalCharFun k K N)) at hcomm
  rw [hinv] at hcomm
  have heval := congrArg (fun φ : SmoothCompactlySupported K k ↦ φ g₁) hcomm
  simpa [rightRegularRep_apply, mul_inv_cancel_left] using heval

private theorem completedGroupAlgebraToEndRight_bijective :
    Function.Bijective (completedGroupAlgebraToEndRight k K) := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro lam hlam
    apply TauCeti.completedGroupAlgebra.ext; intro N
    rw [map_zero]; ext q
    rw [MonoidAlgebra.coeff_zero, ← completedGroupAlgebraLeftAct_normalCharFun k K lam N q]
    have h0 := congrArg
      (fun γ : CategoryTheory.End (ccSmoothRightObj k K) ↦
        γ.asHom.hom.hom (normalCharFun k K N) q.out) hlam
    exact h0
  · intro β
    classical
    have hfin : ∀ N : OpenNormalSubgroup K, Finite (K ⧸ N.toSubgroup) := fun N ↦ by
      have : DiscreteTopology (K ⧸ N.toSubgroup) :=
        QuotientGroup.discreteTopology_iff.mpr N.isOpen
      exact Set.finite_univ_iff.mp
        (isCompact_univ : IsCompact (Set.univ : Set (K ⧸ N.toSubgroup))).finite_of_discrete
    let x : ∀ N : OpenNormalSubgroup K, MonoidAlgebra k (K ⧸ N.toSubgroup) := fun N ↦
      let _ : Fintype (K ⧸ N.toSubgroup) := @Fintype.ofFinite _ (hfin N)
      ∑ q : K ⧸ N.toSubgroup,
        MonoidAlgebra.single q ((β.asHom.hom.hom (normalCharFun k K N)) q.out)
    have hx_coeff : ∀ (N : OpenNormalSubgroup K) (q : K ⧸ N.toSubgroup),
        (x N).coeff q = (β.asHom.hom.hom (normalCharFun k K N)) q.out := fun N q ↦ by
      let _ : Fintype (K ⧸ N.toSubgroup) := @Fintype.ofFinite _ (hfin N)
      change (∑ q' : K ⧸ N.toSubgroup,
        MonoidAlgebra.single q' ((β.asHom.hom.hom (normalCharFun k K N)) q'.out)).coeff q = _
      rw [MonoidAlgebra.coeff_sum]
      simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hx : ∀ ⦃N₁ N₂ : OpenNormalSubgroup K⦄ (h : N₁ ≤ N₂),
        MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE h) (x N₁) = x N₂ := by
      intro N₁ N₂ h
      let _ : Fintype (K ⧸ N₁.toSubgroup) := @Fintype.ofFinite _ (hfin N₁)
      ext q₂
      rw [hx_coeff N₂ q₂]
      induction q₂ using Quotient.inductionOn' with | h g => ?_
      rw [endRight_normalCharFun_const k K β N₂ (QuotientGroup.out_eq' (QuotientGroup.mk g))]
      have hmap_sum : (MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE h) (x N₁)).coeff
          (QuotientGroup.mk g) =
          ∑ q₁ ∈ Finset.univ.filter
              (fun q₁ ↦ TauCeti.QuotientGroup.mapOfLE h q₁ = QuotientGroup.mk g),
            (β.asHom.hom.hom (normalCharFun k K N₁)) q₁.out := by
        change (MonoidAlgebra.mapDomainRingHom k (TauCeti.QuotientGroup.mapOfLE h)
          (∑ q₁ : K ⧸ N₁.toSubgroup,
            MonoidAlgebra.single q₁ ((β.asHom.hom.hom (normalCharFun k K N₁)) q₁.out))).coeff
          (QuotientGroup.mk g) = _
        rw [map_sum]
        simp_rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
        rw [MonoidAlgebra.coeff_sum]
        simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_filter, eq_comm]
      rw [hmap_sum]
      let S := Finset.univ.filter
        (fun r : K ⧸ N₁.toSubgroup ↦ TauCeti.QuotientGroup.mapOfLE h r = 1)
      have hone : normalCharFun k K N₂ =
          ∑ r ∈ S, rightRegularRep k K r.out (normalCharFun k K N₁) := by
        ext y; rw [SmoothCompactlySupported.finset_sum_apply]
        rw [normalCharFun, charFunLeftCoset_apply, inv_one, one_mul]
        by_cases hy : y ∈ N₂.toOpenSubgroup
        · let r₀ : K ⧸ N₁.toSubgroup := QuotientGroup.mk y⁻¹
          have hr₀S : r₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only [r₀]
            rw [TauCeti.QuotientGroup.mapOfLE_mk]
            exact (QuotientGroup.eq.mpr (by simpa using N₂.inv_mem hy) :
              (QuotientGroup.mk y⁻¹ : K ⧸ N₂.toSubgroup) = QuotientGroup.mk 1)⟩
          rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hy)), Finset.sum_eq_single r₀]
          · rw [rightRegularRep_apply, normalCharFun, charFunLeftCoset_apply, inv_one, one_mul]
            have hmem : y * r₀.out ∈ N₁.toOpenSubgroup := by
              have hrel : r₀.out⁻¹ * y⁻¹ ∈ N₁.toSubgroup :=
                QuotientGroup.eq.mp (QuotientGroup.out_eq' r₀)
              simpa [mul_inv_rev] using N₁.inv_mem hrel
            simp [hmem]
          · intro r _ hne
            rw [rightRegularRep_apply, normalCharFun, charFunLeftCoset_apply, inv_one, one_mul]
            have hnot : y * r.out ∉ N₁.toOpenSubgroup := fun hm ↦ hne <|
              (QuotientGroup.out_eq' r).symm.trans
                (QuotientGroup.eq.mpr (by simpa [mul_inv_rev] using N₁.inv_mem hm))
            simp [hnot]
          · exact fun habs ↦ False.elim (habs hr₀S)
        · rw [ite_eq_right_iff.mpr (fun hy' ↦ False.elim (hy hy'))]
          symm; refine Finset.sum_eq_zero fun r hr ↦ ?_
          rw [rightRegularRep_apply, normalCharFun, charFunLeftCoset_apply, inv_one, one_mul]
          have hnot : y * r.out ∉ N₁.toOpenSubgroup := fun hm ↦ hy <| by
            have hrN₂ : r.out ∈ N₂.toSubgroup := by
              have h1 := (Finset.mem_filter.mp hr).2
              have h2 : TauCeti.QuotientGroup.mapOfLE h (QuotientGroup.mk r.out) = 1 := by
                rwa [QuotientGroup.out_eq' r]
              rw [TauCeti.QuotientGroup.mapOfLE_mk] at h2
              exact (by simpa using QuotientGroup.eq.mp (h2 : (QuotientGroup.mk r.out :
                K ⧸ N₂.toSubgroup) = QuotientGroup.mk 1))
            have hyr : y * r.out ∈ N₂.toSubgroup := h hm
            simpa using N₂.mul_mem hyr (N₂.inv_mem hrN₂)
          simp [hnot]
      have hβone : (β.asHom.hom.hom (normalCharFun k K N₂)) g =
          ∑ r ∈ S, (β.asHom.hom.hom (normalCharFun k K N₁)) (g * r.out) := by
        rw [hone, map_sum, SmoothCompactlySupported.finset_sum_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hcomm := Rep.hom_comm_apply β.asHom.hom r.out (normalCharFun k K N₁)
        change β.asHom.hom.hom (rightRegularRep k K r.out (normalCharFun k K N₁)) =
          rightRegularRep k K r.out (β.asHom.hom.hom (normalCharFun k K N₁)) at hcomm
        rw [hcomm, rightRegularRep_apply]
      rw [hβone]
      refine Finset.sum_bij (fun q₁ _ ↦ (QuotientGroup.mk g)⁻¹ * q₁) ?_ ?_ ?_ ?_
      · intro q₁ hq₁
        rw [Finset.mem_filter] at hq₁ ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [map_mul, map_inv, hq₁.2]
        have hinv : (TauCeti.QuotientGroup.mapOfLE h (QuotientGroup.mk g))⁻¹ *
            (QuotientGroup.mk g : K ⧸ N₂.toSubgroup) = 1 := by
          rw [TauCeti.QuotientGroup.mapOfLE_mk]; exact inv_mul_cancel _
        exact hinv
      · intro a₁ _ a₂ _ heq; exact mul_left_cancel heq
      · intro r hr
        refine ⟨QuotientGroup.mk g * r, ?_, inv_mul_cancel_left _ _⟩
        rw [Finset.mem_filter] at hr ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [map_mul, hr.2, TauCeti.QuotientGroup.mapOfLE_mk, mul_one]
      · intro q₁ _
        refine endRight_normalCharFun_const k K β N₁ ?_
        have hq₁_eq : (QuotientGroup.mk q₁.out : K ⧸ N₁.toSubgroup) =
            QuotientGroup.mk (g * ((QuotientGroup.mk g : K ⧸ N₁.toSubgroup)⁻¹ * q₁).out) := by
          change (QuotientGroup.mk q₁.out : K ⧸ N₁.toSubgroup) =
            QuotientGroup.mk g *
              QuotientGroup.mk ((QuotientGroup.mk g : K ⧸ N₁.toSubgroup)⁻¹ * q₁).out
          rw [QuotientGroup.out_eq', QuotientGroup.out_eq', mul_inv_cancel_left]
        exact hq₁_eq
    let lam := TauCeti.completedGroupAlgebra.mk k K x hx
    refine ⟨lam, End.ext <| Rep.Smooth.hom_ext_apply fun f ↦ ?_⟩
    obtain ⟨Nsub, hNnorm, hNopen, _, hfix⟩ :=
      Representation.IsSmooth.exists_open_normal_fixing_span_orbit
        (isSmooth_rightRegularRep (k := k) (G := K)) f
    let N : OpenNormalSubgroup K := { toSubgroup := Nsub, isOpen' := hNopen, isNormal' := hNnorm }
    have hfN : f ∈ ccCosetSubrep k K N.toOpenSubgroup := fun u hu ↦
      hfix u hu f (Submodule.subset_span ⟨1, by simp⟩)
    obtain ⟨s, _, hs⟩ := exists_finset_sum_charFunLeftCoset N.toOpenSubgroup
      N.toOpenSubgroup.isClosed.isCompact f hfN
    have hone_eq : (completedGroupAlgebraToEndRight k K lam).asHom.hom.hom (normalCharFun k K N) =
        β.asHom.hom.hom (normalCharFun k K N) := by
      ext y
      let q : K ⧸ N.toSubgroup := QuotientGroup.mk y
      have h1 := completedGroupAlgebraLeftAct_normalCharFun k K lam N q
      rw [TauCeti.completedGroupAlgebra.proj_mk, hx_coeff N q] at h1
      have hconst1 := endRight_normalCharFun_const k K
        (completedGroupAlgebraToEndRight k K lam) N (QuotientGroup.out_eq' q)
      have hconst2 := endRight_normalCharFun_const k K β N (QuotientGroup.out_eq' q)
      exact hconst1.symm.trans (h1.trans hconst2)
    rw [hs, map_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, map_smul]; congr 1
    rw [leftRegularRep_normalCharFun_eq_right k K N z]
    have hc1 := Rep.hom_comm_apply (completedGroupAlgebraToEndRight k K lam).asHom.hom z⁻¹
      (normalCharFun k K N)
    have hc2 := Rep.hom_comm_apply β.asHom.hom z⁻¹ (normalCharFun k K N)
    exact hc1.trans ((congrArg _ hone_eq).trans hc2.symm)

/-- Canonical `k`-algebra isomorphism `k[[K]] ≃ₐ[k] End_{Mod(K_r)}(C^∞(K, k))` for a profinite
group `K`. -/
noncomputable def completedGroupAlgebraEquivEndRight :
    TauCeti.completedGroupAlgebra k K ≃ₐ[k] CategoryTheory.End (ccSmoothRightObj k K) :=
  AlgEquiv.ofBijective (completedGroupAlgebraToEndRight k K)
    (completedGroupAlgebraToEndRight_bijective k K)

@[simp] theorem completedGroupAlgebraEquivEndRight_apply_apply
    (lam : TauCeti.completedGroupAlgebra k K) (f : SmoothCompactlySupported K k) :
    (completedGroupAlgebraEquivEndRight k K lam).asHom.hom.hom f =
      completedGroupAlgebraLeftAct k K lam f := by
  change (AlgEquiv.ofBijective (completedGroupAlgebraToEndRight k K)
    (completedGroupAlgebraToEndRight_bijective k K) lam).asHom.hom.hom f = _
  rw [AlgEquiv.ofBijective_apply]
  rfl

@[simp] theorem completedGroupAlgebraEquivEndRight_of (u : K) :
    completedGroupAlgebraEquivEndRight k K (TauCeti.completedGroupAlgebra.of k K u) =
      End.of (leftTranslateHom k K u) := by
  ext f
  rw [completedGroupAlgebraEquivEndRight_apply_apply, completedGroupAlgebraLeftAct_of]
  rfl

end CompletedGroupAlgebraAction

end OmegaAndCompletedGroupRing

end Papers.arxiv_2105_06128
