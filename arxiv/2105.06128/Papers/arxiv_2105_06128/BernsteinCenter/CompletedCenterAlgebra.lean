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

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2105_06128.Positselski.SmoothFunctions
public import TauCeti.GroupTheory.QuotientGroup.Map
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic

import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map

/-!
# Compact Open Subgroups and Completed Group Algebra of the Center

This module formalizes the compact open subgroup poset `Op_c(G)`, the completed abelian group
algebra `k̂[Z]`, its product decomposition `rem:hkZdesc`, and the local field unit example `Fˣ`
from Section 2 and the first half of Section 3 of Ardakov and Schneider, *The Bernstein center in
natural characteristic* (`arXiv:2105.06128`), proved unconditionally in Lean with standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2105.06128».CompactOpenSubgroup`: the poset and inf-semilattice `Op_c(G)` of
  compact open subgroups of a topological group `G`.
* `Papers.«arxiv-2105.06128».completedAbelianGroupAlgebra`: the completed group algebra
  `k̂[Z] = lim_{Z' ∈ Op_c(Z)} k[Z / Z']` of a commutative topological group `Z`.
* `Papers.«arxiv-2105.06128».completedAbelianGroupAlgebraEquivCompletedGroupAlgebraOfCompact`,
  `Papers.«arxiv-2105.06128».completedAbelianGroupAlgebraEquivOfFinite`: identifications with
  `TauCeti.completedGroupAlgebra` in the compact case and `MonoidAlgebra` in the finite case.
* `Papers.«arxiv-2105.06128».completedAbelianGroupAlgebra_decomp_equiv`,
  `Papers.«arxiv-2105.06128».completedAbelianGroupAlgebra_decomp_tensorEquiv`,
  `Papers.«arxiv-2105.06128».completedAbelianGroupAlgebraLocalFieldUnitsEquiv`: explicit
  descriptions for `Z = A × Z₀` (`rem:hkZdesc`) and `Z = Fˣ` over a nonarchimedean local
  field `F`.

## Source correspondence

* `main.tex`:
  * Section 2: `CompactOpenSubgroup` (`Op_c(G)`).
  * Section 3 (lines 142–159): `completedAbelianGroupAlgebra`, `rem:hkZdesc`, and the `Fˣ`
    example.

-/

public section

open ValuativeRel
open scoped Pointwise Topology TensorProduct

universe u v w

namespace Papers.arxiv_2105_06128

/-! ### 1. Compact Open Subgroups `Op_c(G)` -/

section CompactOpenSubgroup

/-- The type `Op_c(G)` of compact open subgroups of a topological group `G`. -/
structure CompactOpenSubgroup (G : Type v) [Group G] [TopologicalSpace G] where
  /-- Underlying open subgroup of `G`. -/
  toOpenSubgroup : OpenSubgroup G
  /-- Compactness of the underlying subset of `G`. -/
  isCompact' : IsCompact (toOpenSubgroup : Set G)

namespace CompactOpenSubgroup

section Basic
variable {G : Type v} [Group G] [TopologicalSpace G]

instance instCoeOutOpenSubgroup : CoeOut (CompactOpenSubgroup G) (OpenSubgroup G) :=
  ⟨CompactOpenSubgroup.toOpenSubgroup⟩

/-- Underlying subgroup of a compact open subgroup. -/
abbrev toSubgroup (U : CompactOpenSubgroup G) : Subgroup G := U.toOpenSubgroup.toSubgroup

instance instSetLike : SetLike (CompactOpenSubgroup G) G where
  coe U := (U.toOpenSubgroup : Set G)
  coe_injective U V h := by cases U; cases V; congr; exact SetLike.coe_injective h

instance instSubgroupClass : SubgroupClass (CompactOpenSubgroup G) G where
  mul_mem := fun {U} ↦ U.toOpenSubgroup.mul_mem'
  one_mem U := U.toOpenSubgroup.one_mem'
  inv_mem := fun {U} ↦ U.toOpenSubgroup.inv_mem'

instance instPartialOrder : PartialOrder (CompactOpenSubgroup G) :=
  .ofSetLike (CompactOpenSubgroup G)

@[simp] theorem coe_toOpenSubgroup (U : CompactOpenSubgroup G) :
    ((U : OpenSubgroup G) : Set G) = (U : Set G) := (rfl)
theorem coe_toSubgroup (U : CompactOpenSubgroup G) :
    (U.toSubgroup : Set G) = (U : Set G) := (rfl)
@[simp] theorem mem_toOpenSubgroup {U : CompactOpenSubgroup G} {g : G} :
    g ∈ (U : OpenSubgroup G) ↔ g ∈ U := Iff.rfl
theorem mem_toSubgroup {U : CompactOpenSubgroup G} {g : G} :
    g ∈ U.toSubgroup ↔ g ∈ U := Iff.rfl
@[simp] theorem mem_mk (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (g : G) :
    g ∈ (⟨U, hU⟩ : CompactOpenSubgroup G) ↔ g ∈ U := Iff.rfl

@[ext] theorem ext {U V : CompactOpenSubgroup G} (h : ∀ g : G, g ∈ U ↔ g ∈ V) : U = V :=
  SetLike.ext h

/-- The underlying subset of a compact open subgroup is open. -/
theorem isOpen (U : CompactOpenSubgroup G) : IsOpen (U : Set G) := U.toOpenSubgroup.isOpen

/-- The underlying subset of a compact open subgroup is compact. -/
theorem isCompact (U : CompactOpenSubgroup G) : IsCompact (U : Set G) := U.isCompact'

@[simp] theorem toOpenSubgroup_le_toOpenSubgroup {U V : CompactOpenSubgroup G} :
    (U : OpenSubgroup G) ≤ (V : OpenSubgroup G) ↔ U ≤ V := Iff.rfl
theorem toSubgroup_le_toSubgroup {U V : CompactOpenSubgroup G} :
    U.toSubgroup ≤ V.toSubgroup ↔ U ≤ V := Iff.rfl

instance instSemilatticeInf [T2Space G] : SemilatticeInf (CompactOpenSubgroup G) :=
  { instPartialOrder with
    inf := fun U V ↦
      { toOpenSubgroup := U.toOpenSubgroup ⊓ V.toOpenSubgroup
        isCompact' := U.isCompact.of_isClosed_subset
          (U.isCompact.isClosed.inter V.isCompact.isClosed) Set.inter_subset_left }
    inf_le_left := fun _ _ ↦ Set.inter_subset_left
    inf_le_right := fun _ _ ↦ Set.inter_subset_right
    le_inf := fun _ _ _ h₁ h₂ ↦ Set.subset_inter h₁ h₂ }

@[simp] theorem toOpenSubgroup_inf [T2Space G] (U V : CompactOpenSubgroup G) :
    ((U ⊓ V : CompactOpenSubgroup G) : OpenSubgroup G) =
      (U : OpenSubgroup G) ⊓ (V : OpenSubgroup G) := (rfl)
@[simp] theorem toSubgroup_inf [T2Space G] (U V : CompactOpenSubgroup G) :
    (U ⊓ V).toSubgroup = U.toSubgroup ⊓ V.toSubgroup := (rfl)
@[simp] theorem coe_inf [T2Space G] (U V : CompactOpenSubgroup G) :
    ((U ⊓ V : CompactOpenSubgroup G) : Set G) = (U : Set G) ∩ (V : Set G) := (rfl)
@[simp] theorem mem_inf [T2Space G] {U V : CompactOpenSubgroup G} {g : G} :
    g ∈ U ⊓ V ↔ g ∈ U ∧ g ∈ V := Iff.rfl

instance instNonempty [IsTopologicalGroup G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] : Nonempty (CompactOpenSubgroup G) :=
  let ⟨K, hKc, _⟩ := exists_compact_openSubgroup_subset_nhds_one
    (Filter.univ_mem : (Set.univ : Set G) ∈ 𝓝 (1 : G))
  ⟨⟨K, hKc⟩⟩

end Basic
end CompactOpenSubgroup
end CompactOpenSubgroup

/-! ### 2. Completed Abelian Group Algebra `k̂[Z]` -/

section CompletedAbelianGroupAlgebra

namespace completedAbelianGroupAlgebra

private def subalgebra (k : Type u) (Z : Type v) [CommRing k] [CommGroup Z]
    [TopologicalSpace Z] :
    Subalgebra k (∀ Z' : CompactOpenSubgroup Z, MonoidAlgebra k (Z ⧸ Z'.toSubgroup)) where
  carrier := {x | ∀ ⦃U V : CompactOpenSubgroup Z⦄ (hUV : U ≤ V),
    MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE hUV) (x U) = x V}
  mul_mem' {x y} hx hy _ _ hUV := by
    rw [Pi.mul_apply, Pi.mul_apply, MonoidAlgebra.mapDomain_mul, hx hUV, hy hUV]
  one_mem' _ _ _ := by rw [Pi.one_apply, Pi.one_apply, MonoidAlgebra.mapDomain_one]
  add_mem' {x y} hx hy _ _ hUV := by
    rw [Pi.add_apply, Pi.add_apply, MonoidAlgebra.mapDomain_add, hx hUV, hy hUV]
  zero_mem' _ _ _ := by rw [Pi.zero_apply, Pi.zero_apply, MonoidAlgebra.mapDomain_zero]
  algebraMap_mem' r _ _ _ := by
    simp only [Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.mapDomain_smul,
      MonoidAlgebra.mapDomain_one]

end completedAbelianGroupAlgebra

/-- The completed group algebra `k̂[Z] = lim_{Z' ∈ Op_c(Z)} k[Z / Z']` of a commutative
topological group `Z` over a commutative ring `k`. -/
def completedAbelianGroupAlgebra (k : Type u) (Z : Type v) [CommRing k] [CommGroup Z]
    [TopologicalSpace Z] : Type (max u v) :=
  completedAbelianGroupAlgebra.subalgebra k Z

namespace completedAbelianGroupAlgebra

section API
variable {k : Type u} {Z : Type v} [CommRing k] [CommGroup Z] [TopologicalSpace Z]

@[no_expose] noncomputable instance instCommRing :
    CommRing (completedAbelianGroupAlgebra k Z) :=
  inferInstanceAs (CommRing (subalgebra k Z))

@[no_expose] noncomputable instance instAlgebra :
    Algebra k (completedAbelianGroupAlgebra k Z) :=
  inferInstanceAs (Algebra k (subalgebra k Z))

/-- Canonical `k`-algebra projection `k̂[Z] →ₐ[k] k[Z / Z']` at `Z' : CompactOpenSubgroup Z`. -/
noncomputable def proj (Z' : CompactOpenSubgroup Z) :
    completedAbelianGroupAlgebra k Z →ₐ[k] MonoidAlgebra k (Z ⧸ Z'.toSubgroup) :=
  (Pi.evalAlgHom k (fun U : CompactOpenSubgroup Z ↦ MonoidAlgebra k (Z ⧸ U.toSubgroup)) Z').comp
    (subalgebra k Z).val

@[simp] theorem mapDomain_mapOfLE_proj {U V : CompactOpenSubgroup Z} (hUV : U ≤ V)
    (x : completedAbelianGroupAlgebra k Z) :
    MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE hUV) (proj U x) = proj V x :=
  x.2 hUV

@[ext] theorem ext {x y : completedAbelianGroupAlgebra k Z}
    (h : ∀ Z' : CompactOpenSubgroup Z, proj Z' x = proj Z' y) : x = y :=
  Subtype.ext (funext h)

/-- Construct an element of `k̂[Z]` from a compatible family in `k[Z / Z']`. -/
noncomputable def mk
    (x : ∀ Z' : CompactOpenSubgroup Z, MonoidAlgebra k (Z ⧸ Z'.toSubgroup))
    (hx : ∀ ⦃U V : CompactOpenSubgroup Z⦄ (hUV : U ≤ V),
      MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE hUV) (x U) = x V) :
    completedAbelianGroupAlgebra k Z := ⟨x, hx⟩

@[simp] theorem proj_mk
    (x : ∀ Z' : CompactOpenSubgroup Z, MonoidAlgebra k (Z ⧸ Z'.toSubgroup))
    (hx : ∀ ⦃U V : CompactOpenSubgroup Z⦄ (hUV : U ≤ V),
      MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE hUV) (x U) = x V)
    (Z' : CompactOpenSubgroup Z) : proj Z' (mk x hx) = x Z' := (rfl)

/-- Universal property of `k̂[Z]`: lift a compatible family of `k`-algebra homomorphisms. -/
noncomputable def lift {A : Type*} [Semiring A] [Algebra k A]
    (f : ∀ Z' : CompactOpenSubgroup Z, A →ₐ[k] MonoidAlgebra k (Z ⧸ Z'.toSubgroup))
    (hf : ∀ ⦃U V : CompactOpenSubgroup Z⦄ (hUV : U ≤ V) (a : A),
      MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE hUV) (f U a) = f V a) :
    A →ₐ[k] completedAbelianGroupAlgebra k Z where
  toFun a := mk (fun Z' ↦ f Z' a) fun _ _ hUV ↦ hf hUV a
  map_one' := ext fun _ ↦ by simp
  map_mul' _ _ := ext fun _ ↦ by simp
  map_zero' := ext fun _ ↦ by simp
  map_add' _ _ := ext fun _ ↦ by simp
  commutes' _ := ext fun _ ↦ by simp

@[simp] theorem proj_lift {A : Type*} [Semiring A] [Algebra k A]
    (f : ∀ Z' : CompactOpenSubgroup Z, A →ₐ[k] MonoidAlgebra k (Z ⧸ Z'.toSubgroup))
    (hf : ∀ ⦃U V : CompactOpenSubgroup Z⦄ (hUV : U ≤ V) (a : A),
      MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE hUV) (f U a) = f V a)
    (Z' : CompactOpenSubgroup Z) (a : A) : proj Z' (lift f hf a) = f Z' a := (rfl)

@[simp] theorem proj_comp_lift {A : Type*} [Semiring A] [Algebra k A]
    (f : ∀ Z' : CompactOpenSubgroup Z, A →ₐ[k] MonoidAlgebra k (Z ⧸ Z'.toSubgroup))
    (hf : ∀ ⦃U V : CompactOpenSubgroup Z⦄ (hUV : U ≤ V) (a : A),
      MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE hUV) (f U a) = f V a)
    (Z' : CompactOpenSubgroup Z) : (proj Z').comp (lift f hf) = f Z' :=
  AlgHom.ext fun a ↦ proj_lift f hf Z' a

theorem algHom_ext {A : Type*} [Semiring A] [Algebra k A]
    {g₁ g₂ : A →ₐ[k] completedAbelianGroupAlgebra k Z}
    (h : ∀ Z' : CompactOpenSubgroup Z, (proj Z').comp g₁ = (proj Z').comp g₂) : g₁ = g₂ :=
  AlgHom.ext fun a ↦ ext fun Z' ↦ AlgHom.congr_fun (h Z') a

/-- Group homomorphism `Z →* k̂[Z]` sending `z` to the compatible family of coset basis elements. -/
noncomputable def of : Z →* completedAbelianGroupAlgebra k Z where
  toFun z := mk (fun Z' ↦ MonoidAlgebra.of k (Z ⧸ Z'.toSubgroup) (z : Z ⧸ Z'.toSubgroup))
    fun _ _ hUV ↦ by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single,
        TauCeti.QuotientGroup.mapOfLE_mk]
  map_one' := ext fun _ ↦ by rw [map_one, proj_mk, QuotientGroup.mk_one, map_one]
  map_mul' _ _ := ext fun _ ↦ by rw [map_mul, proj_mk, proj_mk, proj_mk, QuotientGroup.mk_mul,
    map_mul]

@[simp] theorem proj_of (Z' : CompactOpenSubgroup Z) (z : Z) :
    proj Z' (of (k := k) z) = MonoidAlgebra.single (z : Z ⧸ Z'.toSubgroup) 1 := (rfl)

/-- Canonical `k`-algebra homomorphism `k[Z] →ₐ[k] k̂[Z]` induced by `of`. -/
noncomputable def ofGroupAlgebra : MonoidAlgebra k Z →ₐ[k] completedAbelianGroupAlgebra k Z :=
  MonoidAlgebra.lift k (completedAbelianGroupAlgebra k Z) Z of

@[simp] theorem ofGroupAlgebra_single (z : Z) (c : k) :
    ofGroupAlgebra (MonoidAlgebra.single z c) = c • of (k := k) z := by simp [ofGroupAlgebra]

@[simp] theorem proj_ofGroupAlgebra (Z' : CompactOpenSubgroup Z) (x : MonoidAlgebra k Z) :
    proj Z' (ofGroupAlgebra x) = MonoidAlgebra.mapDomain (QuotientGroup.mk' Z'.toSubgroup) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, MonoidAlgebra.mapDomain_add]
  | single z c => simp [ofGroupAlgebra_single, MonoidAlgebra.mapDomain_single]

end API

section DomCongr

private def comapEquiv {Z₁ : Type*} {Z₂ : Type*} [CommGroup Z₁] [TopologicalSpace Z₁]
    [CommGroup Z₂] [TopologicalSpace Z₂] (e : Z₁ ≃ₜ* Z₂) (U₂ : CompactOpenSubgroup Z₂) :
    CompactOpenSubgroup Z₁ where
  toOpenSubgroup := U₂.toOpenSubgroup.comap e.toMonoidHom e.continuous
  isCompact' := by
    rw [← e.toHomeomorph.isCompact_image]
    convert U₂.isCompact; ext z₂
    exact ⟨fun ⟨z₁, hz₁, heq⟩ ↦ heq ▸ hz₁, fun hz₂ ↦
      ⟨e.symm z₂, by change e (e.symm z₂) ∈ U₂; simpa using hz₂, e.apply_symm_apply z₂⟩⟩

private noncomputable def quotCongrEquiv {Z₁ : Type*} {Z₂ : Type*} [CommGroup Z₁]
    [TopologicalSpace Z₁] [CommGroup Z₂] [TopologicalSpace Z₂] (e : Z₁ ≃ₜ* Z₂)
    (U₂ : CompactOpenSubgroup Z₂) :
    Z₁ ⧸ (comapEquiv e U₂).toSubgroup ≃* Z₂ ⧸ U₂.toSubgroup :=
  QuotientGroup.congr (comapEquiv e U₂).toSubgroup U₂.toSubgroup e.toMulEquiv <| by
    ext z₂; simp only [Subgroup.mem_map]
    exact ⟨fun ⟨z₁, hz₁, heq⟩ ↦ heq ▸ hz₁, fun hz₂ ↦
      ⟨e.symm z₂, by change e (e.symm z₂) ∈ U₂; simpa using hz₂, e.apply_symm_apply z₂⟩⟩

private noncomputable def domCongrHom (k : Type u) [CommRing k] {Z₁ : Type*} {Z₂ : Type*}
    [CommGroup Z₁] [TopologicalSpace Z₁] [CommGroup Z₂] [TopologicalSpace Z₂] (e : Z₁ ≃ₜ* Z₂) :
    completedAbelianGroupAlgebra k Z₁ →ₐ[k] completedAbelianGroupAlgebra k Z₂ :=
  lift (fun U₂ ↦ (MonoidAlgebra.mapDomainAlgHom k k (quotCongrEquiv e U₂).toMonoidHom).comp
      (proj (comapEquiv e U₂)))
    fun U₂ V₂ hUV x ↦ by
      simp only [AlgHom.comp_apply, MonoidAlgebra.mapDomainAlgHom_apply]
      have hcomap : comapEquiv e U₂ ≤ comapEquiv e V₂ := fun _ hz ↦ hUV hz
      rw [← mapDomain_mapOfLE_proj hcomap x, MonoidAlgebra.mapDomain_mapDomain,
        MonoidAlgebra.mapDomain_mapDomain]
      congr 1; ext q; obtain ⟨z₁, rfl⟩ := QuotientGroup.mk_surjective q
      change TauCeti.QuotientGroup.mapOfLE hUV (quotCongrEquiv e U₂ z₁) =
        quotCongrEquiv e V₂ (TauCeti.QuotientGroup.mapOfLE hcomap z₁)
      rw [quotCongrEquiv, quotCongrEquiv, QuotientGroup.congr_mk, TauCeti.QuotientGroup.mapOfLE_mk,
        TauCeti.QuotientGroup.mapOfLE_mk, QuotientGroup.congr_mk]

private lemma domCongrHom_symm_comp (k : Type u) [CommRing k] {Z₁ : Type*} {Z₂ : Type*}
    [CommGroup Z₁] [TopologicalSpace Z₁] [CommGroup Z₂] [TopologicalSpace Z₂] (e : Z₁ ≃ₜ* Z₂) :
    (domCongrHom k e).comp (domCongrHom k e.symm) = AlgHom.id k _ :=
  algHom_ext fun U₂ ↦ AlgHom.ext fun y ↦ by
    have hU : comapEquiv e.symm (comapEquiv e U₂) ≤ U₂ := fun z₂ hz₂ ↦ by
      change e (e.symm z₂) ∈ U₂ at hz₂; rwa [e.apply_symm_apply] at hz₂
    simp only [domCongrHom, AlgHom.comp_apply, AlgHom.id_apply, proj_lift,
      MonoidAlgebra.mapDomainAlgHom_apply]
    rw [← mapDomain_mapOfLE_proj hU y, MonoidAlgebra.mapDomain_mapDomain]
    congr 1; ext q; obtain ⟨z₂, rfl⟩ := QuotientGroup.mk_surjective q
    change quotCongrEquiv e U₂ (quotCongrEquiv e.symm (comapEquiv e U₂) z₂) =
      TauCeti.QuotientGroup.mapOfLE hU z₂
    rw [quotCongrEquiv, quotCongrEquiv, QuotientGroup.congr_mk, QuotientGroup.congr_mk,
      TauCeti.QuotientGroup.mapOfLE_mk]
    exact congrArg QuotientGroup.mk (e.apply_symm_apply z₂)

/-- Transport `k̂[Z]` along a topological group isomorphism `Z₁ ≃ₜ* Z₂`. -/
noncomputable def domCongr (k : Type u) [CommRing k] {Z₁ : Type v} {Z₂ : Type w}
    [CommGroup Z₁] [TopologicalSpace Z₁] [CommGroup Z₂] [TopologicalSpace Z₂] (e : Z₁ ≃ₜ* Z₂) :
    completedAbelianGroupAlgebra k Z₁ ≃ₐ[k] completedAbelianGroupAlgebra k Z₂ :=
  AlgEquiv.ofAlgHom (domCongrHom k e) (domCongrHom k e.symm)
    (domCongrHom_symm_comp k e) (domCongrHom_symm_comp k e.symm)

theorem domCongr_symm (k : Type u) [CommRing k] {Z₁ : Type v} {Z₂ : Type w}
    [CommGroup Z₁] [TopologicalSpace Z₁] [CommGroup Z₂] [TopologicalSpace Z₂] (e : Z₁ ≃ₜ* Z₂) :
    (domCongr k e).symm = domCongr k e.symm :=
  AlgEquiv.ext fun x ↦ ext fun U ↦ by
    simp only [domCongr, AlgEquiv.ofAlgHom_symm_apply, AlgEquiv.ofAlgHom_apply, domCongrHom,
      proj_lift, AlgHom.comp_apply, MonoidAlgebra.mapDomainAlgHom_apply]

theorem domCongr_symm_apply (k : Type u) [CommRing k] {Z₁ : Type v} {Z₂ : Type w}
    [CommGroup Z₁] [TopologicalSpace Z₁] [CommGroup Z₂] [TopologicalSpace Z₂] (e : Z₁ ≃ₜ* Z₂)
    (x : completedAbelianGroupAlgebra k Z₂) :
    (domCongr k e).symm x = domCongr k e.symm x :=
  congrArg (fun f ↦ f x) (domCongr_symm k e)

@[simp] theorem domCongr_of (k : Type u) [CommRing k] {Z₁ : Type v} {Z₂ : Type w}
    [CommGroup Z₁] [TopologicalSpace Z₁] [CommGroup Z₂] [TopologicalSpace Z₂]
    (e : Z₁ ≃ₜ* Z₂) (z : Z₁) : domCongr k e (of z) = of (e z) :=
  ext fun _ ↦ by
    simp only [domCongr, domCongrHom, quotCongrEquiv, AlgEquiv.ofAlgHom_apply, proj_lift,
      AlgHom.comp_apply, MonoidAlgebra.mapDomainAlgHom_apply, proj_of,
      MonoidAlgebra.mapDomain_single, MulEquiv.coe_toMonoidHom, QuotientGroup.congr_mk]
    rfl

@[simp] theorem domCongr_symm_of (k : Type u) [CommRing k] {Z₁ : Type v} {Z₂ : Type w}
    [CommGroup Z₁] [TopologicalSpace Z₁] [CommGroup Z₂] [TopologicalSpace Z₂]
    (e : Z₁ ≃ₜ* Z₂) (z : Z₂) : (domCongr k e).symm (of z) = of (e.symm z) :=
  (domCongr k e).injective (by simp)

theorem proj_domCongr_eq_zero {k : Type u} [CommRing k] {Z₁ : Type v} {Z₂ : Type w}
    [CommGroup Z₁] [TopologicalSpace Z₁] [CommGroup Z₂] [TopologicalSpace Z₂]
    (e : Z₁ ≃ₜ* Z₂) {U₁ : CompactOpenSubgroup Z₁} {U₂ : CompactOpenSubgroup Z₂}
    (hU : ∀ z₁ : Z₁, e z₁ ∈ U₂ ↔ z₁ ∈ U₁) {x : completedAbelianGroupAlgebra k Z₁}
    (hx : proj U₁ x = 0) : proj U₂ (domCongr k e x) = 0 := by
  have hle : U₁ ≤ comapEquiv e U₂ := fun z₁ hz₁ ↦ (hU z₁).mpr hz₁
  simp only [domCongr, domCongrHom, AlgEquiv.ofAlgHom_apply, proj_lift, AlgHom.comp_apply,
    MonoidAlgebra.mapDomainAlgHom_apply]
  rw [← mapDomain_mapOfLE_proj hle x, hx, MonoidAlgebra.mapDomain_zero,
    MonoidAlgebra.mapDomain_zero]

theorem domCongr_ofGroupAlgebra {k : Type u} [CommRing k] {Z₁ : Type v} {Z₂ : Type w}
    [CommGroup Z₁] [TopologicalSpace Z₁] [CommGroup Z₂] [TopologicalSpace Z₂]
    (e : Z₁ ≃ₜ* Z₂) (x : MonoidAlgebra k Z₁) :
    domCongr k e (ofGroupAlgebra x) =
      ofGroupAlgebra (MonoidAlgebra.mapDomain e.toMonoidHom x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [map_add, MonoidAlgebra.mapDomain_add, h₁, h₂]
  | single z c =>
    rw [ofGroupAlgebra_single, map_smul, domCongr_of, MonoidAlgebra.mapDomain_single,
      ofGroupAlgebra_single]; rfl

end DomCongr
end completedAbelianGroupAlgebra

section CompactAndFiniteEquivs
variable (k : Type u) (Z : Type v) [CommRing k] [CommGroup Z] [TopologicalSpace Z]

/-- When `Z` is compact, every open subgroup is compact and normal, identifying
`completedAbelianGroupAlgebra k Z` with `TauCeti.completedGroupAlgebra k Z`. -/
noncomputable def completedAbelianGroupAlgebraEquivCompletedGroupAlgebraOfCompact
    [IsTopologicalGroup Z] [CompactSpace Z] :
    completedAbelianGroupAlgebra k Z ≃ₐ[k] TauCeti.completedGroupAlgebra k Z :=
  let toNormal : CompactOpenSubgroup Z → OpenNormalSubgroup Z := fun U ↦
    { toOpenSubgroup := U.toOpenSubgroup, isNormal' := inferInstance }
  let toCompact : OpenNormalSubgroup Z → CompactOpenSubgroup Z := fun U ↦
    { toOpenSubgroup := U.toOpenSubgroup, isCompact' := U.toOpenSubgroup.isClosed.isCompact }
  let fwd : completedAbelianGroupAlgebra k Z →ₐ[k] TauCeti.completedGroupAlgebra k Z :=
    TauCeti.completedGroupAlgebra.lift k Z (fun U ↦ completedAbelianGroupAlgebra.proj (toCompact U))
      fun U V hUV x ↦ completedAbelianGroupAlgebra.mapDomain_mapOfLE_proj
        (show toCompact U ≤ toCompact V from hUV) x
  let bwd : TauCeti.completedGroupAlgebra k Z →ₐ[k] completedAbelianGroupAlgebra k Z :=
    completedAbelianGroupAlgebra.lift (fun U ↦ TauCeti.completedGroupAlgebra.proj k Z (toNormal U))
      fun U V hUV y ↦ TauCeti.completedGroupAlgebra.mapDomain_mapOfLE_proj
        (show toNormal U ≤ toNormal V from hUV) y
  AlgEquiv.ofAlgHom fwd bwd
    (TauCeti.completedGroupAlgebra.algHom_ext fun _ ↦ AlgHom.ext fun _ ↦ by
      dsimp only [fwd, bwd, AlgHom.comp_apply, AlgHom.id_apply]
      rw [TauCeti.completedGroupAlgebra.proj_lift, completedAbelianGroupAlgebra.proj_lift])
    (completedAbelianGroupAlgebra.algHom_ext fun _ ↦ AlgHom.ext fun _ ↦ by
      dsimp only [fwd, bwd, AlgHom.comp_apply, AlgHom.id_apply]
      rw [completedAbelianGroupAlgebra.proj_lift, TauCeti.completedGroupAlgebra.proj_lift])

@[simp] theorem proj_completedAbelianGroupAlgebraEquivCompletedGroupAlgebraOfCompact
    [IsTopologicalGroup Z] [CompactSpace Z] (U : OpenNormalSubgroup Z)
    (x : completedAbelianGroupAlgebra k Z) :
    TauCeti.completedGroupAlgebra.proj k Z U
      (completedAbelianGroupAlgebraEquivCompletedGroupAlgebraOfCompact k Z x) =
      completedAbelianGroupAlgebra.proj ⟨U.toOpenSubgroup, U.toOpenSubgroup.isClosed.isCompact⟩ x :=
  by rw [completedAbelianGroupAlgebraEquivCompletedGroupAlgebraOfCompact, AlgEquiv.ofAlgHom_apply,
       TauCeti.completedGroupAlgebra.proj_lift]

/-- When `Z` is a finite Hausdorff group, `ofGroupAlgebra` is an isomorphism
`MonoidAlgebra k Z ≃ₐ[k] completedAbelianGroupAlgebra k Z`. -/
noncomputable def completedAbelianGroupAlgebraEquivOfFinite [Finite Z] [T2Space Z] :
    MonoidAlgebra k Z ≃ₐ[k] completedAbelianGroupAlgebra k Z := by
  have _ : DiscreteTopology Z := Finite.instDiscreteTopology
  let botCO : CompactOpenSubgroup Z :=
    { toOpenSubgroup := { (⊥ : Subgroup Z) with isOpen' := isOpen_discrete _ }
      isCompact' := Set.Finite.isCompact (Set.toFinite _) }
  have hbot_le : ∀ U : CompactOpenSubgroup Z, botCO ≤ U := fun U _ hx ↦ by
    change _ ∈ (⊥ : Subgroup Z) at hx; rw [Subgroup.mem_bot] at hx; subst hx; exact one_mem U
  refine AlgEquiv.ofBijective completedAbelianGroupAlgebra.ofGroupAlgebra ⟨fun x y hxy ↦ ?_,
    fun y ↦ ?_⟩
  · have hbot := congrArg (completedAbelianGroupAlgebra.proj botCO) hxy
    rw [completedAbelianGroupAlgebra.proj_ofGroupAlgebra,
      completedAbelianGroupAlgebra.proj_ofGroupAlgebra] at hbot
    exact MonoidAlgebra.mapDomain_injective
      ((MonoidHom.ker_eq_bot_iff _).mp (QuotientGroup.ker_mk' _)) hbot
  · let botLift : Z ⧸ botCO.toSubgroup →* Z :=
      QuotientGroup.lift botCO.toSubgroup (MonoidHom.id Z) fun z hz ↦
        Subgroup.mem_bot.mp (show z ∈ (⊥ : Subgroup Z) from hz)
    refine ⟨MonoidAlgebra.mapDomainAlgHom k k botLift
      (completedAbelianGroupAlgebra.proj botCO y), completedAbelianGroupAlgebra.ext fun U ↦ ?_⟩
    rw [completedAbelianGroupAlgebra.proj_ofGroupAlgebra, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_mapDomain]
    have hcomp : (QuotientGroup.mk' U.toSubgroup : Z → Z ⧸ U.toSubgroup) ∘ botLift =
        TauCeti.QuotientGroup.mapOfLE (hbot_le U) := by
      ext q; obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
      change QuotientGroup.mk' U.toSubgroup (botLift (QuotientGroup.mk z)) =
        TauCeti.QuotientGroup.mapOfLE (hbot_le U) (QuotientGroup.mk z)
      have hbl : botLift (QuotientGroup.mk z) = z := QuotientGroup.lift_mk' _ _ z
      rw [hbl, TauCeti.QuotientGroup.mapOfLE_mk]; rfl
    rw [hcomp, completedAbelianGroupAlgebra.mapDomain_mapOfLE_proj]

@[simp] theorem completedAbelianGroupAlgebraEquivOfFinite_apply [Finite Z] [T2Space Z]
    (x : MonoidAlgebra k Z) :
    completedAbelianGroupAlgebraEquivOfFinite k Z x =
      completedAbelianGroupAlgebra.ofGroupAlgebra x := (rfl)

end CompactAndFiniteEquivs
end CompletedAbelianGroupAlgebra

/-! ### 3. Direct-Product Decomposition `k̂[A × Z₀] ≃ k[A][[Z₀]]` (`rem:hkZdesc`) -/

section ProductDecomposition

/-- Canonical `k`-algebra structure on `(MonoidAlgebra k M)[[Γ]]`. -/
noncomputable scoped instance instAlgebraCompletedGroupAlgebraMonoidAlgebra
    (k : Type*) [CommRing k] (M : Type*) [CommGroup M] (Γ : Type*) [Group Γ]
    [TopologicalSpace Γ] :
    Algebra k (TauCeti.completedGroupAlgebra (MonoidAlgebra k M) Γ) where
  smul c x :=
    algebraMap (MonoidAlgebra k M) (TauCeti.completedGroupAlgebra (MonoidAlgebra k M) Γ)
      (algebraMap k (MonoidAlgebra k M) c) * x
  algebraMap :=
    (algebraMap (MonoidAlgebra k M) (TauCeti.completedGroupAlgebra (MonoidAlgebra k M) Γ)).comp
      (algebraMap k (MonoidAlgebra k M))
  commutes' c x := Algebra.commutes (algebraMap k (MonoidAlgebra k M) c) x
  smul_def' _ _ := rfl

scoped instance instIsScalarTowerCompletedGroupAlgebraMonoidAlgebra
    (k : Type*) [CommRing k] (M : Type*) [CommGroup M] (Γ : Type*) [Group Γ]
    [TopologicalSpace Γ] :
    IsScalarTower k (MonoidAlgebra k M) (TauCeti.completedGroupAlgebra (MonoidAlgebra k M) Γ) where
  smul_assoc c s x := by
    rw [Algebra.smul_def (c • s) x, Algebra.smul_def c s, map_mul, mul_assoc,
      ← Algebra.smul_def s x]
    rfl

/-- Canonical `k`-algebra structure on `(AddMonoidAlgebra k M)[[Γ]]`. -/
noncomputable scoped instance instAlgebraCompletedGroupAlgebraAddMonoidAlgebra
    (k : Type*) [CommRing k] (M : Type*) [AddCommGroup M] (Γ : Type*) [Group Γ]
    [TopologicalSpace Γ] :
    Algebra k (TauCeti.completedGroupAlgebra (AddMonoidAlgebra k M) Γ) where
  smul c x :=
    algebraMap (AddMonoidAlgebra k M) (TauCeti.completedGroupAlgebra (AddMonoidAlgebra k M) Γ)
      (algebraMap k (AddMonoidAlgebra k M) c) * x
  algebraMap :=
    (algebraMap (AddMonoidAlgebra k M)
        (TauCeti.completedGroupAlgebra (AddMonoidAlgebra k M) Γ)).comp
      (algebraMap k (AddMonoidAlgebra k M))
  commutes' c x := Algebra.commutes (algebraMap k (AddMonoidAlgebra k M) c) x
  smul_def' _ _ := rfl

scoped instance instIsScalarTowerCompletedGroupAlgebraAddMonoidAlgebra
    (k : Type*) [CommRing k] (M : Type*) [AddCommGroup M] (Γ : Type*) [Group Γ]
    [TopologicalSpace Γ] :
    IsScalarTower k (AddMonoidAlgebra k M)
      (TauCeti.completedGroupAlgebra (AddMonoidAlgebra k M) Γ) where
  smul_assoc c s x := by
    rw [Algebra.smul_def (c • s) x, Algebra.smul_def c s, map_mul, mul_assoc,
      ← Algebra.smul_def s x]
    rfl

private lemma mapAlgHom_mapDomain_comm {k S₁ S₂ : Type*} [CommRing k] [CommRing S₁] [CommRing S₂]
    [Algebra k S₁] [Algebra k S₂] {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (φ : S₁ →ₐ[k] S₂) (f : M₁ →* M₂) (x : MonoidAlgebra S₁ M₁) :
    MonoidAlgebra.mapAlgHom M₂ φ (MonoidAlgebra.mapDomain f x) =
      MonoidAlgebra.mapDomain f (MonoidAlgebra.mapAlgHom M₁ φ x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add, MonoidAlgebra.mapDomain_add, hx, hy]
  | single m s => simp [MonoidAlgebra.mapDomain_single]

private noncomputable def monoidAlgebraProdAlgEquiv (k : Type u) [CommRing k]
    (A : Type*) [CommGroup A] (Q : Type*) [CommGroup Q] :
    MonoidAlgebra k (A × Q) ≃ₐ[k] MonoidAlgebra (MonoidAlgebra k A) Q := by
  let pairHom : A × Q →* MonoidAlgebra (MonoidAlgebra k A) Q :=
    { toFun := fun p ↦ MonoidAlgebra.single p.2 (MonoidAlgebra.single p.1 1)
      map_one' := by simp [← MonoidAlgebra.one_def]
      map_mul' := fun p₁ p₂ ↦ by simp [MonoidAlgebra.single_mul_single] }
  let fwd : MonoidAlgebra k (A × Q) →ₐ[k] MonoidAlgebra (MonoidAlgebra k A) Q :=
    MonoidAlgebra.lift k (MonoidAlgebra (MonoidAlgebra k A) Q) (A × Q) pairHom
  let inlAlg : MonoidAlgebra k A →ₐ[k] MonoidAlgebra k (A × Q) :=
    MonoidAlgebra.mapDomainAlgHom k k (MonoidHom.inl A Q)
  let inrMon : Q →* MonoidAlgebra k (A × Q) :=
    (MonoidAlgebra.of k (A × Q)).comp (MonoidHom.inr A Q)
  let bwd : MonoidAlgebra (MonoidAlgebra k A) Q →ₐ[k] MonoidAlgebra k (A × Q) :=
    MonoidAlgebra.liftNCAlgHom inlAlg inrMon fun _ _ ↦ Commute.all _ _
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · refine AlgHom.ext fun y ↦ ?_
    dsimp only [AlgHom.comp_apply, AlgHom.id_apply]
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single q p =>
      induction p using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p₁ p₂ hp₁ hp₂ =>
        rw [MonoidAlgebra.single_add, map_add, map_add, hp₁, hp₂]
      | single a c =>
        have hbwd : bwd (MonoidAlgebra.single q (MonoidAlgebra.single a c)) =
            MonoidAlgebra.single (a, q) c := by
          change MonoidAlgebra.liftNC inlAlg.toRingHom.toAddMonoidHom inrMon
            (MonoidAlgebra.single q (MonoidAlgebra.single a c)) = _
          rw [MonoidAlgebra.liftNC_single]
          change inlAlg (MonoidAlgebra.single a c) * inrMon q = _
          simp [inlAlg, inrMon, MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single]
        rw [hbwd]
        simp [fwd, pairHom]
  · refine AlgHom.ext fun x ↦ ?_
    dsimp only [AlgHom.comp_apply, AlgHom.id_apply]
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single p c =>
      rcases p with ⟨a, q⟩
      have hfwd : fwd (MonoidAlgebra.single (a, q) c) =
          MonoidAlgebra.single q (MonoidAlgebra.single a c) := by
        simp [fwd, pairHom]
      rw [hfwd]
      change MonoidAlgebra.liftNC inlAlg.toRingHom.toAddMonoidHom inrMon
        (MonoidAlgebra.single q (MonoidAlgebra.single a c)) = _
      rw [MonoidAlgebra.liftNC_single]
      change inlAlg (MonoidAlgebra.single a c) * inrMon q = _
      simp [inlAlg, inrMon, MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single]

private theorem monoidAlgebraProdAlgEquiv_mapDomain {k : Type u} [CommRing k]
    {A : Type*} [CommGroup A] {Q₁ Q₂ : Type*} [CommGroup Q₁] [CommGroup Q₂]
    (f : Q₁ →* Q₂) (x : MonoidAlgebra k (A × Q₁)) :
    MonoidAlgebra.mapDomain f (monoidAlgebraProdAlgEquiv k A Q₁ x) =
      monoidAlgebraProdAlgEquiv k A Q₂
        (MonoidAlgebra.mapDomain ((MonoidHom.id A).prodMap f) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, map_add, h₁, h₂]
  | single p c =>
    rcases p with ⟨a, q⟩
    simp [monoidAlgebraProdAlgEquiv, MonoidAlgebra.mapDomain_single]

private noncomputable def subgroupProdMulEquiv {Z : Type v} [CommGroup Z]
    {A B : Subgroup Z} (hdisj : Disjoint A B) (hsup : A ⊔ B = ⊤) :
    A × B ≃* Z :=
  MulEquiv.ofBijective (A.subtype.coprod B.subtype) ⟨by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨a, b⟩ hab
    change (a : Z) * (b : Z) = 1 at hab
    have haB : (a : Z) ∈ B := by
      rw [eq_inv_of_mul_eq_one_left hab]; exact B.inv_mem b.2
    have ha1 : (a : Z) = 1 := Subgroup.mem_bot.mp (Disjoint.le_bot hdisj ⟨a.2, haB⟩)
    have hb1 : (b : Z) = 1 := by simpa [ha1] using hab
    exact Subgroup.mem_bot.mpr (Prod.ext (Subtype.ext ha1) (Subtype.ext hb1)),
    fun z ↦ by
      rcases Subgroup.mem_sup.mp (hsup ▸ Subgroup.mem_top z) with ⟨a, ha, b, hb, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩⟩

private theorem subgroupProdMulEquiv_symm_mul {Z : Type v} [CommGroup Z]
    {A B : Subgroup Z} (hdisj : Disjoint A B) (hsup : A ⊔ B = ⊤) (a : A) (b : B) :
    (subgroupProdMulEquiv hdisj hsup).symm ((a : Z) * (b : Z)) = (a, b) :=
  (subgroupProdMulEquiv hdisj hsup).injective <| by
    rw [MulEquiv.apply_symm_apply]; rfl

private noncomputable def decompQuotientMulEquiv {Z : Type v} [CommGroup Z]
    {A B : Subgroup Z} (hdisj : Disjoint A B) (hsup : A ⊔ B = ⊤) (N : Subgroup B) :
    Z ⧸ Subgroup.map B.subtype N ≃* A × (B ⧸ N) :=
  let eZ := subgroupProdMulEquiv hdisj hsup
  let pMap : A × B →* A × (B ⧸ N) := (MonoidHom.id A).prodMap (QuotientGroup.mk' N)
  let fwd : Z ⧸ Subgroup.map B.subtype N →* A × (B ⧸ N) :=
    QuotientGroup.lift (Subgroup.map B.subtype N) (pMap.comp eZ.symm.toMonoidHom) <| by
      rintro _ ⟨b, hb, rfl⟩
      have heq := subgroupProdMulEquiv_symm_mul hdisj hsup 1 b
      rw [OneMemClass.coe_one, one_mul] at heq
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
        MulEquiv.coe_toMonoidHom]
      rw [heq]
      refine Prod.ext rfl ?_
      change QuotientGroup.mk' N b = 1
      rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  let bwd : A × (B ⧸ N) →* Z ⧸ Subgroup.map B.subtype N :=
    ((QuotientGroup.mk' (Subgroup.map B.subtype N)).comp A.subtype).coprod
      (QuotientGroup.lift N ((QuotientGroup.mk' (Subgroup.map B.subtype N)).comp B.subtype) <|
        fun b hb ↦ by
          change QuotientGroup.mk' (Subgroup.map B.subtype N) (b : Z) = 1
          rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
          exact ⟨b, hb, rfl⟩)
  { toFun := fwd
    invFun := bwd
    left_inv := fun q ↦ by
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨⟨a, b⟩, rfl⟩ := eZ.surjective z
      have heZ : eZ (a, b) = (a : Z) * (b : Z) := rfl
      rw [heZ]
      change bwd (pMap (eZ.symm ((a : Z) * (b : Z)))) = _
      rw [subgroupProdMulEquiv_symm_mul]
      change bwd (a, QuotientGroup.mk b) = _
      simp [bwd, QuotientGroup.mk_mul]
    right_inv := fun ⟨a, qb⟩ ↦ by
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective qb
      have hbwd : bwd (a, QuotientGroup.mk b) = QuotientGroup.mk ((a : Z) * (b : Z)) := by
        simp [bwd, QuotientGroup.mk_mul]
      rw [hbwd]
      change pMap (eZ.symm ((a : Z) * (b : Z))) = _
      rw [subgroupProdMulEquiv_symm_mul]; rfl
    map_mul' := fwd.map_mul }

private theorem decompQuotientMulEquiv_mk_mul {Z : Type v} [CommGroup Z]
    {A B : Subgroup Z} (hdisj : Disjoint A B) (hsup : A ⊔ B = ⊤) (N : Subgroup B)
    (a : A) (b : B) :
    decompQuotientMulEquiv hdisj hsup N (QuotientGroup.mk ((a : Z) * (b : Z))) =
      (a, QuotientGroup.mk b) := by
  change (MonoidHom.id A).prodMap (QuotientGroup.mk' N)
      ((subgroupProdMulEquiv hdisj hsup).symm ((a : Z) * (b : Z))) = _
  rw [subgroupProdMulEquiv_symm_mul]; rfl

/-- Any subgroup of a topological group disjoint from an open subgroup carries the discrete
topology. -/
theorem discreteTopology_of_disjoint_openSubgroup {Z : Type v} [Group Z] [TopologicalSpace Z]
    [IsTopologicalGroup Z] {A : Subgroup Z} {U : OpenSubgroup Z}
    (hdisj : Disjoint A U.toSubgroup) :
    DiscreteTopology A := by
  rw [discreteTopology_iff_isOpen_singleton_one]
  have h1 : ({(1 : A)} : Set A) = Subtype.val ⁻¹' (U : Set Z) := by
    ext a; simp only [Set.mem_singleton_iff, Set.mem_preimage, SetLike.mem_coe]
    refine ⟨fun ha ↦ by subst ha; exact U.one_mem, fun haU ↦ Subtype.ext ?_⟩
    exact Subgroup.mem_bot.mp (Disjoint.le_bot hdisj ⟨a.2, haU⟩)
  rw [h1]
  exact U.isOpen.preimage continuous_subtype_val

private abbrev liftOpenNormalSubgroup {Z : Type v} [CommGroup Z] [TopologicalSpace Z]
    [IsTopologicalGroup Z] (Z₀ : CompactOpenSubgroup Z)
    (N : OpenNormalSubgroup Z₀.toSubgroup) : CompactOpenSubgroup Z :=
  have _ : CompactSpace Z₀.toSubgroup := isCompact_iff_compactSpace.mp Z₀.isCompact
  { toOpenSubgroup :=
      { Subgroup.map Z₀.toSubgroup.subtype N.toSubgroup with
        isOpen' := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
          continuous_subtype_val Subtype.val_injective Z₀.isOpen.isOpenMap_subtype_val).isOpenMap
          (N : Set Z₀.toSubgroup) N.toOpenSubgroup.isOpen }
    isCompact' := N.toOpenSubgroup.isClosed.isCompact.image continuous_subtype_val }

private def resOpenNormalSubgroup {Z : Type v} [CommGroup Z] [TopologicalSpace Z]
    (Z₀ : CompactOpenSubgroup Z) (U : CompactOpenSubgroup Z) :
    OpenNormalSubgroup Z₀.toSubgroup where
  toOpenSubgroup := U.toOpenSubgroup.comap Z₀.toSubgroup.subtype continuous_subtype_val
  isNormal' := inferInstance

private lemma liftOpenNormalSubgroup_mono {Z : Type v} [CommGroup Z] [TopologicalSpace Z]
    [IsTopologicalGroup Z] (Z₀ : CompactOpenSubgroup Z)
    {N₁ N₂ : OpenNormalSubgroup Z₀.toSubgroup} (hN : N₁ ≤ N₂) :
    liftOpenNormalSubgroup Z₀ N₁ ≤ liftOpenNormalSubgroup Z₀ N₂ := by
  rintro _ ⟨z₀, hz₀, rfl⟩; exact ⟨z₀, hN hz₀, rfl⟩

private lemma liftOpenNormalSubgroup_res_le {Z : Type v} [CommGroup Z] [TopologicalSpace Z]
    [IsTopologicalGroup Z] (Z₀ U : CompactOpenSubgroup Z) :
    liftOpenNormalSubgroup Z₀ (resOpenNormalSubgroup Z₀ U) ≤ U := by
  rintro _ ⟨z₀, hz₀, rfl⟩; exact hz₀

private noncomputable def decompLevelEquiv (k : Type u) [CommRing k]
    {Z : Type v} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    {A : Subgroup Z} {Z₀ : CompactOpenSubgroup Z}
    (hdisj : Disjoint A Z₀.toSubgroup) (hsup : A ⊔ Z₀.toSubgroup = ⊤)
    (N : OpenNormalSubgroup Z₀.toSubgroup) :
    MonoidAlgebra k (Z ⧸ (liftOpenNormalSubgroup Z₀ N).toSubgroup) ≃ₐ[k]
      MonoidAlgebra (MonoidAlgebra k A) (Z₀.toSubgroup ⧸ N.toSubgroup) :=
  (MonoidAlgebra.domCongr k k (decompQuotientMulEquiv hdisj hsup N.toSubgroup)).trans
    (monoidAlgebraProdAlgEquiv k A _)

private lemma decompLevelEquiv_naturality (k : Type u) [CommRing k]
    {Z : Type v} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    {A : Subgroup Z} {Z₀ : CompactOpenSubgroup Z}
    (hdisj : Disjoint A Z₀.toSubgroup) (hsup : A ⊔ Z₀.toSubgroup = ⊤)
    {N₁ N₂ : OpenNormalSubgroup Z₀.toSubgroup} (hN : N₁ ≤ N₂)
    (w : MonoidAlgebra k (Z ⧸ (liftOpenNormalSubgroup Z₀ N₁).toSubgroup)) :
    MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE hN)
        (decompLevelEquiv k hdisj hsup N₁ w) =
      decompLevelEquiv k hdisj hsup N₂
        (MonoidAlgebra.mapDomain
          (TauCeti.QuotientGroup.mapOfLE (liftOpenNormalSubgroup_mono Z₀ hN)) w) := by
  dsimp only [decompLevelEquiv, AlgEquiv.trans_apply]
  rw [monoidAlgebraProdAlgEquiv_mapDomain]
  congr 1
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, map_add, hu, hv]
  | single q c =>
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨⟨a, z₀⟩, rfl⟩ := (subgroupProdMulEquiv hdisj hsup).surjective z
    have heZ : subgroupProdMulEquiv hdisj hsup (a, z₀) = (a : Z) * (z₀ : Z) := rfl
    rw [heZ, MonoidAlgebra.domCongr_single, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.mapDomain_single, TauCeti.QuotientGroup.mapOfLE_mk,
      MonoidAlgebra.domCongr_single, decompQuotientMulEquiv_mk_mul,
      decompQuotientMulEquiv_mk_mul]
    simp [TauCeti.QuotientGroup.mapOfLE_mk]

/-- If `Z` decomposes as `A × Z₀` for a subgroup `A ≤ Z` and a compact open subgroup `Z₀ ≤ Z`
(`Disjoint A Z₀.toSubgroup` and `A ⊔ Z₀.toSubgroup = ⊤`), then `k̂[Z] ≃ₐ[k] k[A][[Z₀]]`. -/
noncomputable def completedAbelianGroupAlgebra_decomp_equiv (k : Type u) [CommRing k]
    {Z : Type v} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    (A : Subgroup Z) (Z₀ : CompactOpenSubgroup Z)
    (hdisj : Disjoint A Z₀.toSubgroup) (hsup : A ⊔ Z₀.toSubgroup = ⊤) :
    completedAbelianGroupAlgebra k Z ≃ₐ[k]
      TauCeti.completedGroupAlgebra (MonoidAlgebra k A) Z₀.toSubgroup :=
  let fwdFun : completedAbelianGroupAlgebra k Z →
      TauCeti.completedGroupAlgebra (MonoidAlgebra k A) Z₀.toSubgroup := fun x ↦
    TauCeti.completedGroupAlgebra.mk (MonoidAlgebra k A) Z₀.toSubgroup
      (fun N ↦ decompLevelEquiv k hdisj hsup N
        (completedAbelianGroupAlgebra.proj (liftOpenNormalSubgroup Z₀ N) x))
      fun _ _ hN ↦ by
        rw [decompLevelEquiv_naturality, completedAbelianGroupAlgebra.mapDomain_mapOfLE_proj]
  let fwd : completedAbelianGroupAlgebra k Z →ₐ[k]
      TauCeti.completedGroupAlgebra (MonoidAlgebra k A) Z₀.toSubgroup :=
    { toFun := fwdFun
      map_one' := TauCeti.completedGroupAlgebra.ext fun _ ↦ by simp [fwdFun]
      map_mul' := fun _ _ ↦ TauCeti.completedGroupAlgebra.ext fun _ ↦ by simp [fwdFun]
      map_zero' := TauCeti.completedGroupAlgebra.ext fun _ ↦ by simp [fwdFun]
      map_add' := fun _ _ ↦ TauCeti.completedGroupAlgebra.ext fun _ ↦ by simp [fwdFun]
      commutes' := fun c ↦ TauCeti.completedGroupAlgebra.ext fun N ↦ by
        have halg : algebraMap k (TauCeti.completedGroupAlgebra (MonoidAlgebra k A) Z₀.toSubgroup)
            c = algebraMap (MonoidAlgebra k A) _ (algebraMap k (MonoidAlgebra k A) c) := rfl
        dsimp only [fwdFun]
        rw [TauCeti.completedGroupAlgebra.proj_mk, AlgHom.commutes, AlgEquiv.commutes, halg,
          AlgHom.commutes]
        exact IsScalarTower.algebraMap_apply k (MonoidAlgebra k A) _ c }
  let bwd : TauCeti.completedGroupAlgebra (MonoidAlgebra k A) Z₀.toSubgroup →ₐ[k]
      completedAbelianGroupAlgebra k Z :=
    completedAbelianGroupAlgebra.lift
      (fun U ↦ (MonoidAlgebra.mapDomainAlgHom k k
          (TauCeti.QuotientGroup.mapOfLE (liftOpenNormalSubgroup_res_le Z₀ U))).comp
        ((decompLevelEquiv k hdisj hsup (resOpenNormalSubgroup Z₀ U)).symm.toAlgHom.comp
          ((TauCeti.completedGroupAlgebra.proj (MonoidAlgebra k A) Z₀.toSubgroup
            (resOpenNormalSubgroup Z₀ U)).restrictScalars k)))
      fun U V hUV y ↦ by
        simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
          MonoidAlgebra.mapDomainAlgHom_apply, AlgEquiv.coe_toAlgHom]
        have hres : resOpenNormalSubgroup Z₀ U ≤ resOpenNormalSubgroup Z₀ V := fun _ hz ↦ hUV hz
        rw [← TauCeti.completedGroupAlgebra.mapDomain_mapOfLE_proj hres y]
        set w := (decompLevelEquiv k hdisj hsup (resOpenNormalSubgroup Z₀ U)).symm
          (TauCeti.completedGroupAlgebra.proj (MonoidAlgebra k A) Z₀.toSubgroup
            (resOpenNormalSubgroup Z₀ U) y)
        have hw : (decompLevelEquiv k hdisj hsup (resOpenNormalSubgroup Z₀ V)).symm
            (MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE hres)
              (decompLevelEquiv k hdisj hsup (resOpenNormalSubgroup Z₀ U) w)) =
            MonoidAlgebra.mapDomain
              (TauCeti.QuotientGroup.mapOfLE (liftOpenNormalSubgroup_mono Z₀ hres)) w :=
          (decompLevelEquiv k hdisj hsup (resOpenNormalSubgroup Z₀ V)).injective
            (by rw [AlgEquiv.apply_symm_apply, decompLevelEquiv_naturality])
        have hproj : TauCeti.completedGroupAlgebra.proj (MonoidAlgebra k A) Z₀.toSubgroup
            (resOpenNormalSubgroup Z₀ U) y =
            decompLevelEquiv k hdisj hsup (resOpenNormalSubgroup Z₀ U) w :=
          (AlgEquiv.apply_symm_apply _ _).symm
        rw [hproj, hw, MonoidAlgebra.mapDomain_mapDomain, MonoidAlgebra.mapDomain_mapDomain]
        congr 1; ext q; obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
        simp [TauCeti.QuotientGroup.mapOfLE_mk]
  AlgEquiv.ofAlgHom fwd bwd
    (AlgHom.ext fun y ↦ TauCeti.completedGroupAlgebra.ext fun N ↦ by
      have hfwd : ∀ x, fwd x = fwdFun x := fun _ ↦ rfl
      rw [AlgHom.comp_apply, AlgHom.id_apply, hfwd]
      dsimp only [fwdFun]
      rw [TauCeti.completedGroupAlgebra.proj_mk, completedAbelianGroupAlgebra.proj_lift]
      simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
        MonoidAlgebra.mapDomainAlgHom_apply, AlgEquiv.coe_toAlgHom]
      have hres_lift : resOpenNormalSubgroup Z₀ (liftOpenNormalSubgroup Z₀ N) = N :=
        OpenNormalSubgroup.ext <| Set.ext fun z₀ ↦
          ⟨fun ⟨z₁, hz₁, heq⟩ ↦ Subtype.val_injective heq ▸ hz₁, fun hz₀ ↦ ⟨z₀, hz₀, rfl⟩⟩
      have hle1 : N ≤ resOpenNormalSubgroup Z₀ (liftOpenNormalSubgroup Z₀ N) :=
        le_of_eq hres_lift.symm
      rw [← TauCeti.completedGroupAlgebra.mapDomain_mapOfLE_proj hle1 y]
      set t := (decompLevelEquiv k hdisj hsup N).symm
        (TauCeti.completedGroupAlgebra.proj (MonoidAlgebra k A) Z₀.toSubgroup N y)
      have ht : (decompLevelEquiv k hdisj hsup
            (resOpenNormalSubgroup Z₀ (liftOpenNormalSubgroup Z₀ N))).symm
          (MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE hle1)
            (decompLevelEquiv k hdisj hsup N t)) =
          MonoidAlgebra.mapDomain
            (TauCeti.QuotientGroup.mapOfLE (liftOpenNormalSubgroup_mono Z₀ hle1)) t :=
        (decompLevelEquiv k hdisj hsup _).injective
          (by rw [AlgEquiv.apply_symm_apply, decompLevelEquiv_naturality])
      have hproj : TauCeti.completedGroupAlgebra.proj (MonoidAlgebra k A) Z₀.toSubgroup N y =
          decompLevelEquiv k hdisj hsup N t :=
        (AlgEquiv.apply_symm_apply _ _).symm
      rw [hproj, ht, MonoidAlgebra.mapDomain_mapDomain]
      have hid : (TauCeti.QuotientGroup.mapOfLE
            (liftOpenNormalSubgroup_res_le Z₀ (liftOpenNormalSubgroup Z₀ N)) : _ → _) ∘
          TauCeti.QuotientGroup.mapOfLE (liftOpenNormalSubgroup_mono Z₀ hle1) = id := by
        ext q; obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
        simp [TauCeti.QuotientGroup.mapOfLE_mk]
      rw [hid, MonoidAlgebra.mapDomain_id])
    (completedAbelianGroupAlgebra.algHom_ext fun U ↦ AlgHom.ext fun x ↦ by
      have hfwd : fwd x = fwdFun x := rfl
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply, hfwd,
        completedAbelianGroupAlgebra.proj_lift]
      simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
        MonoidAlgebra.mapDomainAlgHom_apply, AlgEquiv.coe_toAlgHom]
      dsimp only [fwdFun]
      rw [TauCeti.completedGroupAlgebra.proj_mk, AlgEquiv.symm_apply_apply]
      exact completedAbelianGroupAlgebra.mapDomain_mapOfLE_proj
        (liftOpenNormalSubgroup_res_le Z₀ U) x)

private lemma coeff_finset_sum {ι S M : Type*} [Semiring S] (s : Finset ι)
    (f : ι → MonoidAlgebra S M) (m : M) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi _ => simp [Finset.sum_insert hi]

private lemma coeff_single_apply {S M : Type*} [Semiring S] [DecidableEq M]
    (m m' : M) (s : S) :
    (MonoidAlgebra.single m s).coeff m' = if m = m' then s else 0 :=
  Finsupp.single_apply

private def coeffEvalLinearMap (k : Type u) [CommRing k] (A : Type*) (a : A) :
    MonoidAlgebra k A →ₗ[k] k where
  toFun s := s.coeff a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def extractCoeffLinearMap (k : Type u) [CommRing k] {A : Type*}
    [CommGroup A] (a : A) (Q : Type*) [CommGroup Q] :
    MonoidAlgebra (MonoidAlgebra k A) Q →ₗ[k] MonoidAlgebra k Q where
  toFun p := MonoidAlgebra.ofCoeff (Finsupp.mapRange.linearMap (coeffEvalLinearMap k A a) p.coeff)
  map_add' p₁ p₂ := MonoidAlgebra.ext (map_add _ p₁.coeff p₂.coeff)
  map_smul' c p := MonoidAlgebra.ext <| by
    have hsmul : (c • p).coeff = c • p.coeff := Finsupp.ext fun q ↦ by
      have h : c • p = algebraMap k (MonoidAlgebra k A) c • p :=
        (IsScalarTower.algebraMap_smul (MonoidAlgebra k A) c p).symm
      rw [h]
      change algebraMap k (MonoidAlgebra k A) c * p.coeff q = c • p.coeff q
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hsmul, map_smul]; rfl

private lemma extractCoeffLinearMap_single (k : Type u) [CommRing k] {A : Type*} [CommGroup A]
    (a : A) {Q : Type*} [CommGroup Q] (q : Q) (s : MonoidAlgebra k A) :
    extractCoeffLinearMap k a Q (MonoidAlgebra.single q s) =
      MonoidAlgebra.single q (s.coeff a) := by
  classical
  refine MonoidAlgebra.ext (Finsupp.ext fun q' ↦ ?_)
  change Finsupp.mapRange.linearMap (coeffEvalLinearMap k A a) (MonoidAlgebra.single q s).coeff q' =
    (MonoidAlgebra.single q (s.coeff a)).coeff q'
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, coeff_single_apply,
    coeff_single_apply]
  split_ifs <;> rfl

private lemma extractCoeffLinearMap_mapDomain (k : Type u) [CommRing k] {A : Type*} [CommGroup A]
    (a : A) {Q₁ Q₂ : Type*} [CommGroup Q₁] [CommGroup Q₂] (g : Q₁ →* Q₂)
    (p : MonoidAlgebra (MonoidAlgebra k A) Q₁) :
    MonoidAlgebra.mapDomain g (extractCoeffLinearMap k a Q₁ p) =
      extractCoeffLinearMap k a Q₂ (MonoidAlgebra.mapDomain g p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, map_add, hu, hv]
  | single q s =>
    rw [extractCoeffLinearMap_single, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.mapDomain_single, extractCoeffLinearMap_single]

private noncomputable def tensorCompletedGroupAlgebraEquivOfFinite (k : Type u) [CommRing k]
    (A : Type*) [CommGroup A] [Finite A] (Γ : Type*) [CommGroup Γ] [TopologicalSpace Γ] :
    TensorProduct k (MonoidAlgebra k A) (TauCeti.completedGroupAlgebra k Γ) ≃ₐ[k]
      TauCeti.completedGroupAlgebra (MonoidAlgebra k A) Γ := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let f₁ : MonoidAlgebra k A →ₐ[k] TauCeti.completedGroupAlgebra (MonoidAlgebra k A) Γ :=
    IsScalarTower.toAlgHom k (MonoidAlgebra k A) _
  let f₂Fun : TauCeti.completedGroupAlgebra k Γ →
      TauCeti.completedGroupAlgebra (MonoidAlgebra k A) Γ := fun y ↦
    TauCeti.completedGroupAlgebra.mk (MonoidAlgebra k A) Γ
      (fun N ↦ MonoidAlgebra.mapAlgHom (Γ ⧸ N.toSubgroup) (Algebra.ofId k (MonoidAlgebra k A))
        (TauCeti.completedGroupAlgebra.proj k Γ N y))
      fun _ _ hN ↦ by
        rw [← mapAlgHom_mapDomain_comm, TauCeti.completedGroupAlgebra.mapDomain_mapOfLE_proj]
  let f₂ : TauCeti.completedGroupAlgebra k Γ →ₐ[k]
      TauCeti.completedGroupAlgebra (MonoidAlgebra k A) Γ :=
    { toFun := f₂Fun
      map_one' := TauCeti.completedGroupAlgebra.ext fun _ ↦ by simp [f₂Fun]
      map_mul' := fun _ _ ↦ TauCeti.completedGroupAlgebra.ext fun _ ↦ by simp [f₂Fun]
      map_zero' := TauCeti.completedGroupAlgebra.ext fun _ ↦ by simp [f₂Fun]
      map_add' := fun _ _ ↦ TauCeti.completedGroupAlgebra.ext fun _ ↦ by simp [f₂Fun]
      commutes' := fun c ↦ TauCeti.completedGroupAlgebra.ext fun N ↦ by
        have halg : algebraMap k (TauCeti.completedGroupAlgebra (MonoidAlgebra k A) Γ) c =
            algebraMap (MonoidAlgebra k A) _ (algebraMap k (MonoidAlgebra k A) c) := rfl
        dsimp only [f₂Fun]
        rw [TauCeti.completedGroupAlgebra.proj_mk, AlgHom.commutes, AlgHom.commutes, halg,
          AlgHom.commutes]
        exact IsScalarTower.algebraMap_apply k (MonoidAlgebra k A) _ c }
  let fwd : TensorProduct k (MonoidAlgebra k A) (TauCeti.completedGroupAlgebra k Γ) →ₐ[k]
      TauCeti.completedGroupAlgebra (MonoidAlgebra k A) Γ :=
    Algebra.TensorProduct.productMap f₁ f₂
  let extractCompFun (a : A) :
      TauCeti.completedGroupAlgebra (MonoidAlgebra k A) Γ →
        TauCeti.completedGroupAlgebra k Γ := fun z ↦
    TauCeti.completedGroupAlgebra.mk k Γ
      (fun N ↦ extractCoeffLinearMap k a (Γ ⧸ N.toSubgroup)
        (TauCeti.completedGroupAlgebra.proj (MonoidAlgebra k A) Γ N z))
      fun _ _ hN ↦ by
        rw [extractCoeffLinearMap_mapDomain,
          TauCeti.completedGroupAlgebra.mapDomain_mapOfLE_proj]
  let extractComp (a : A) :
      TauCeti.completedGroupAlgebra (MonoidAlgebra k A) Γ →ₗ[k]
        TauCeti.completedGroupAlgebra k Γ :=
    { toFun := extractCompFun a
      map_add' := fun _ _ ↦ TauCeti.completedGroupAlgebra.ext fun _ ↦ by simp [extractCompFun]
      map_smul' := fun c z ↦ TauCeti.completedGroupAlgebra.ext fun N ↦ by
        dsimp only [extractCompFun]
        rw [RingHom.id_apply, map_smul, TauCeti.completedGroupAlgebra.proj_mk,
          TauCeti.completedGroupAlgebra.proj_mk,
          ← IsScalarTower.algebraMap_smul (MonoidAlgebra k A) c z, map_smul,
          IsScalarTower.algebraMap_smul, map_smul] }
  let bwdLin : TauCeti.completedGroupAlgebra (MonoidAlgebra k A) Γ →ₗ[k]
      TensorProduct k (MonoidAlgebra k A) (TauCeti.completedGroupAlgebra k Γ) :=
    ∑ a : A, (TensorProduct.mk k (MonoidAlgebra k A) (TauCeti.completedGroupAlgebra k Γ)
      (MonoidAlgebra.single a 1)).comp (extractComp a)
  refine AlgEquiv.ofBijective fwd ⟨?_, ?_⟩
  · have hextract_mul (b a₀ : A) (y : TauCeti.completedGroupAlgebra k Γ) :
        extractComp b (f₁ (MonoidAlgebra.single a₀ 1) * f₂ y) = if a₀ = b then y else 0 := by
      refine TauCeti.completedGroupAlgebra.ext fun N ↦ ?_
      have hex : ∀ w, extractComp b w = extractCompFun b w := fun _ ↦ rfl
      have hf₂ : f₂ y = f₂Fun y := rfl
      have hf₁ : TauCeti.completedGroupAlgebra.proj _ Γ N (f₁ (MonoidAlgebra.single a₀ 1)) =
          algebraMap (MonoidAlgebra k A) _ (MonoidAlgebra.single a₀ 1) :=
        AlgHom.commutes _ _
      rw [hex]; dsimp only [extractCompFun]
      rw [TauCeti.completedGroupAlgebra.proj_mk, map_mul, hf₁, hf₂]
      dsimp only [f₂Fun]
      rw [TauCeti.completedGroupAlgebra.proj_mk, Algebra.algebraMap_eq_smul_one]
      have hif : (if a₀ = b then TauCeti.completedGroupAlgebra.proj k Γ N y else 0) =
          (if a₀ = b then TauCeti.completedGroupAlgebra.proj k Γ N y else 0) := rfl
      split_ifs with hba
      · subst hba
        set py := TauCeti.completedGroupAlgebra.proj k Γ N y
        induction py using MonoidAlgebra.induction_linear with
        | zero => simp
        | add u v hu hv => rw [map_add, mul_add, map_add, hu, hv]
        | single q d =>
          simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.smul_single,
            extractCoeffLinearMap_single]
      · rw [map_zero]
        set py := TauCeti.completedGroupAlgebra.proj k Γ N y
        induction py using MonoidAlgebra.induction_linear with
        | zero => simp
        | add u v hu hv => rw [map_add, mul_add, map_add, hu, hv, add_zero]
        | single q d =>
          simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.smul_single,
            extractCoeffLinearMap_single, hba]
    have hleft : bwdLin.comp fwd.toLinearMap = LinearMap.id := by
      refine TensorProduct.ext' fun p y ↦ ?_
      induction p using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p₁ p₂ hp₁ hp₂ =>
        rw [TensorProduct.add_tmul, map_add, map_add, hp₁, hp₂]
      | single a₀ c =>
        have hsmul : MonoidAlgebra.single a₀ c ⊗ₜ[k] y =
            c • (MonoidAlgebra.single a₀ (1 : k) ⊗ₜ[k] y) := by
          symm
          rw [TensorProduct.smul_tmul', MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsmul, map_smul, map_smul]; congr 1
        simp only [bwdLin, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply,
          LinearMap.sum_apply, fwd, Algebra.TensorProduct.productMap_apply_tmul]
        rw [Finset.sum_eq_single a₀]
        · rw [hextract_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, TensorProduct.mk_apply]
        · intro b _ hba
          rw [hextract_mul, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hba, map_zero]
        · intro ha₀; exact False.elim (ha₀ (Finset.mem_univ a₀))
    intro t₁ t₂ ht
    have h₁ : bwdLin (fwd t₁) = t₁ := LinearMap.congr_fun hleft t₁
    have h₂ : bwdLin (fwd t₂) = t₂ := LinearMap.congr_fun hleft t₂
    rw [← h₁, ← h₂, ht]
  · intro z
    refine ⟨bwdLin z, TauCeti.completedGroupAlgebra.ext fun N ↦ ?_⟩
    simp only [bwdLin, LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.mk_apply, map_sum,
      fwd, Algebra.TensorProduct.productMap_apply_tmul, map_mul]
    refine MonoidAlgebra.ext (Finsupp.ext fun q ↦ ?_)
    rw [coeff_finset_sum]
    set pz := TauCeti.completedGroupAlgebra.proj (MonoidAlgebra k A) Γ N z
    have hterm : ∀ a : A, (TauCeti.completedGroupAlgebra.proj (MonoidAlgebra k A) Γ N
        (f₁ (MonoidAlgebra.single a 1)) *
        TauCeti.completedGroupAlgebra.proj (MonoidAlgebra k A) Γ N
          (f₂ (extractComp a z))).coeff q =
        MonoidAlgebra.single a ((pz.coeff q).coeff a) := by
      intro a
      have hf₁ : TauCeti.completedGroupAlgebra.proj _ Γ N (f₁ (MonoidAlgebra.single a 1)) =
          algebraMap (MonoidAlgebra k A) _ (MonoidAlgebra.single a 1) :=
        AlgHom.commutes _ _
      have hex : extractComp a z = extractCompFun a z := rfl
      have hf₂ : ∀ w, f₂ w = f₂Fun w := fun _ ↦ rfl
      rw [hf₁, hf₂, hex]
      dsimp only [f₂Fun, extractCompFun]
      rw [TauCeti.completedGroupAlgebra.proj_mk, TauCeti.completedGroupAlgebra.proj_mk,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      change MonoidAlgebra.single a (1 : k) *
          (MonoidAlgebra.mapAlgHom (Γ ⧸ N.toSubgroup) (Algebra.ofId k (MonoidAlgebra k A))
            (extractCoeffLinearMap k a (Γ ⧸ N.toSubgroup) pz)).coeff q = _
      have hmap : (MonoidAlgebra.mapAlgHom (Γ ⧸ N.toSubgroup) (Algebra.ofId k (MonoidAlgebra k A))
          (extractCoeffLinearMap k a (Γ ⧸ N.toSubgroup) pz)).coeff q =
          Algebra.ofId k (MonoidAlgebra k A) ((pz.coeff q).coeff a) := by
        induction pz using MonoidAlgebra.induction_linear with
        | zero => simp
        | add u v hu hv => simp [hu, hv]
        | single q₀ s =>
          rw [extractCoeffLinearMap_single, MonoidAlgebra.mapAlgHom_single, coeff_single_apply,
            coeff_single_apply]
          split_ifs <;> simp
      rw [hmap, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    simp_rw [hterm]
    refine MonoidAlgebra.ext (Finsupp.ext fun b ↦ ?_)
    rw [coeff_finset_sum, Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [hab]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))

/-- When the discrete subgroup `A` is finite and `Z = A × Z₀`,
`k̂[Z] ≃ₐ[k] k[A] ⊗[k] k[[Z₀]]`. -/
noncomputable def completedAbelianGroupAlgebra_decomp_tensorEquiv (k : Type u) [CommRing k]
    {Z : Type v} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    (A : Subgroup Z) [Finite A] (Z₀ : CompactOpenSubgroup Z)
    (hdisj : Disjoint A Z₀.toSubgroup) (hsup : A ⊔ Z₀.toSubgroup = ⊤) :
    completedAbelianGroupAlgebra k Z ≃ₐ[k]
      TensorProduct k (MonoidAlgebra k A) (TauCeti.completedGroupAlgebra k Z₀.toSubgroup) :=
  (completedAbelianGroupAlgebra_decomp_equiv k A Z₀ hdisj hsup).trans
    (tensorCompletedGroupAlgebraEquivOfFinite k A Z₀.toSubgroup).symm

end ProductDecomposition

/-! ### 4. Multiplicative Group `Fˣ` of a Nonarchimedean Local Field -/

section LocalFieldExample

section Setup
variable {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The multiplicative group `Fˣ` of a nonarchimedean local field is totally disconnected. -/
scoped instance totallyDisconnectedSpace_localField_units : TotallyDisconnectedSpace Fˣ := by
  refine ⟨fun s _ hs x hx y hy ↦ ?_⟩
  by_contra hxy
  have hne : x⁻¹ * y ≠ 1 := fun h ↦ hxy (inv_mul_eq_one.mp h)
  have hnot_bot : x⁻¹ * y ∉ (⊥ : Subgroup Fˣ) := by simp [hne]
  rw [← TauCeti.iInf_unitFiltration (K := F), Subgroup.mem_iInf] at hnot_bot
  push Not at hnot_bot
  obtain ⟨i, hi⟩ := hnot_bot
  let U : Set Fˣ := x • (TauCeti.unitFiltration F i : Set Fˣ)
  have hUopen : IsOpen U := (TauCeti.isOpen_unitFiltration i).smul x
  have hUclosed : IsClosed U := by
    have hcl : IsClosed (TauCeti.unitFiltration F i : Set Fˣ) :=
      (TauCeti.unitFiltration F i).isClosed_of_isOpen (TauCeti.isOpen_unitFiltration i)
    exact (Homeomorph.mulLeft x).isClosedMap _ hcl
  have hxU : x ∈ U := ⟨1, (TauCeti.unitFiltration F i).one_mem, mul_one x⟩
  have hyU : y ∉ U := by
    rintro ⟨u, hu, rfl⟩
    exact hi (by simpa using hu)
  rcases hs U Uᶜ hUopen hUclosed.isOpen_compl (fun z _ ↦ em (z ∈ U)) ⟨x, ⟨hx, hxU⟩⟩
    ⟨y, ⟨hy, hyU⟩⟩ with ⟨z, hz, hz₁, hz₂⟩
  exact hz₂ hz₁

/-- Unit in `Fˣ` attached to a uniformizer `π : 𝒪[F]`. -/
def localFieldUniformizerUnit {π : 𝒪[F]} (hπ : Irreducible π) : Fˣ :=
  Units.mk0 (π : F) fun h ↦ hπ.ne_zero (Subtype.ext h)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp] theorem coe_localFieldUniformizerUnit {π : 𝒪[F]} (hπ : Irreducible π) :
    ((localFieldUniformizerUnit hπ : Fˣ) : F) = (π : F) := (rfl)

/-- Discrete cyclic subgroup `A = π^ℤ ≤ Fˣ` generated by a uniformizer `π : 𝒪[F]`. -/
def localFieldUniformizerSubgroup {π : 𝒪[F]} (hπ : Irreducible π) : Subgroup Fˣ :=
  Subgroup.zpowers (localFieldUniformizerUnit hπ)

variable (F) in
/-- Compact open subgroup `Z₀ = 𝒪[F]ˣ ≤ Fˣ` of valuation-zero units of `F`. -/
noncomputable def localFieldUnitCompactOpenSubgroup : CompactOpenSubgroup Fˣ where
  toOpenSubgroup :=
    { toSubgroup := TauCeti.unitFiltration F 0
      isOpen' := TauCeti.isOpen_unitFiltration 0 }
  isCompact' := TauCeti.isCompact_unitFiltration 0

@[simp] theorem localFieldUnitCompactOpenSubgroup_toSubgroup :
    (localFieldUnitCompactOpenSubgroup F).toSubgroup = TauCeti.unitFiltration F 0 := (rfl)

theorem localFieldUnitCompactOpenSubgroup_eq_range :
    (localFieldUnitCompactOpenSubgroup F).toSubgroup =
      (Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F)).range := by
  ext x; constructor
  · intro hx
    exact ⟨TauCeti.unitFiltrationZeroEquivIntegerUnits ⟨x, hx⟩,
      Units.ext (TauCeti.coe_unitFiltrationZeroEquivIntegerUnits ⟨x, hx⟩)⟩
  · rintro ⟨u, rfl⟩
    rw [localFieldUnitCompactOpenSubgroup_toSubgroup, TauCeti.mem_unitFiltration_zero]
    have hmem : Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u ∈ TauCeti.unitFiltration F 0 := by
      have h := TauCeti.normalizedValuation_integerUnits u
      rwa [← MonoidHom.mem_ker, TauCeti.ker_normalizedValuation] at h
    exact (TauCeti.mem_unitFiltration_zero _).mp hmem

/-- Disjointness `π^ℤ ⊓ 𝒪[F]ˣ = ⊥` inside `Fˣ`. -/
theorem localFieldUniformizer_disjoint_units {π : 𝒪[F]} (hπ : Irreducible π) :
    Disjoint (localFieldUniformizerSubgroup hπ)
      (localFieldUnitCompactOpenSubgroup F).toSubgroup := by
  rw [Subgroup.disjoint_def]
  intro x hxA hxZ
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxA
  rw [localFieldUnitCompactOpenSubgroup_eq_range] at hxZ
  obtain ⟨u, hu⟩ := hxZ
  have hprod : TauCeti.unitsProdHom hπ (Multiplicative.ofAdd n, u⁻¹) = 1 := by
    rw [TauCeti.unitsProdHom_apply, toAdd_ofAdd, map_inv]
    change localFieldUniformizerUnit hπ ^ n * (Units.map _ u)⁻¹ = 1
    rw [hu, mul_inv_cancel]
  have h1 : (Multiplicative.ofAdd n, u⁻¹) = (1, 1) :=
    (TauCeti.unitsProdHom_bijective hπ).1 (hprod.trans (map_one _).symm)
  have hn : n = 0 := by simpa using congrArg (Multiplicative.toAdd ∘ Prod.fst) h1
  subst hn; simp

/-- Decomposition `π^ℤ ⊔ 𝒪[F]ˣ = ⊤` inside `Fˣ`. -/
theorem localFieldUniformizer_sup_units {π : 𝒪[F]} (hπ : Irreducible π) :
    localFieldUniformizerSubgroup hπ ⊔
      (localFieldUnitCompactOpenSubgroup F).toSubgroup = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨⟨m, u⟩, hmu⟩ := (TauCeti.unitsProdHom_bijective hπ).2 x
  rw [← hmu, TauCeti.unitsProdHom_apply]
  refine Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers _ m.toAdd) ?_
  rw [localFieldUnitCompactOpenSubgroup_eq_range]
  exact ⟨u, rfl⟩

/-- Discrete topology on `A = π^ℤ ≤ Fˣ`. -/
theorem discreteTopology_localFieldUniformizerSubgroup {π : 𝒪[F]} (hπ : Irreducible π) :
    DiscreteTopology (localFieldUniformizerSubgroup hπ) :=
  discreteTopology_of_disjoint_openSubgroup (localFieldUniformizer_disjoint_units hπ)

private noncomputable def unitFiltrationZeroContinuousMulEquiv :
    TauCeti.unitFiltration F 0 ≃ₜ* 𝒪[F]ˣ where
  toMulEquiv := TauCeti.unitFiltrationZeroEquivIntegerUnits
  continuous_toFun := by
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · rw [Topology.IsInducing.subtypeVal.continuous_iff]
      convert Units.continuous_val.comp continuous_subtype_val using 1
      ext x; exact TauCeti.coe_unitFiltrationZeroEquivIntegerUnits x
    · rw [Topology.IsInducing.subtypeVal.continuous_iff]
      have hinvF : Continuous (fun y : Fˣ ↦ ((y⁻¹ : Fˣ) : F)) :=
        MulOpposite.continuous_unop.comp
          (continuous_snd.comp (Units.isInducing_embedProduct (M := F)).continuous)
      convert hinvF.comp continuous_subtype_val using 1
      ext x
      simp only [Function.comp_apply]
      change (((TauCeti.unitFiltrationZeroEquivIntegerUnits x)⁻¹ : 𝒪[F]ˣ) : F) = _
      rw [← map_inv]
      exact TauCeti.coe_unitFiltrationZeroEquivIntegerUnits x⁻¹
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · convert continuous_subtype_val.comp Units.continuous_val using 1
      ext u; exact TauCeti.coe_unitFiltrationZeroEquivIntegerUnits_symm u
    · have hinv : Continuous (fun u : 𝒪[F]ˣ ↦ ((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F])) :=
        MulOpposite.continuous_unop.comp
          (continuous_snd.comp (Units.isInducing_embedProduct (M := 𝒪[F])).continuous)
      convert continuous_subtype_val.comp hinv using 1
      ext u
      simp only [Function.comp_apply]
      change ((((TauCeti.unitFiltrationZeroEquivIntegerUnits.symm u :
        TauCeti.unitFiltration F 0)⁻¹ : TauCeti.unitFiltration F 0) : Fˣ) : F) = _
      rw [← map_inv]
      exact TauCeti.coe_unitFiltrationZeroEquivIntegerUnits_symm u⁻¹

/-- Topological group isomorphism `(localFieldUnitCompactOpenSubgroup F).toSubgroup ≃ₜ* 𝒪[F]ˣ`. -/
noncomputable def localFieldUnitSubgroupContinuousMulEquiv :
    (localFieldUnitCompactOpenSubgroup F).toSubgroup ≃ₜ* 𝒪[F]ˣ :=
  unitFiltrationZeroContinuousMulEquiv

/-- Group isomorphism `Multiplicative ℤ ≃* localFieldUniformizerSubgroup hπ`. -/
noncomputable def localFieldUniformizerMulEquivInt {π : 𝒪[F]} (hπ : Irreducible π) :
    Multiplicative ℤ ≃* localFieldUniformizerSubgroup hπ :=
  MulEquiv.ofBijective
    ({ toFun := fun m ↦ ⟨localFieldUniformizerUnit hπ ^ m.toAdd, Subgroup.zpow_mem_zpowers _ _⟩
       map_one' := Subtype.ext (by simp)
       map_mul' := fun m₁ m₂ ↦ Subtype.ext (by simp [zpow_add]) } :
      Multiplicative ℤ →* localFieldUniformizerSubgroup hπ)
    ⟨fun m₁ m₂ hm ↦ by
      have hprod : TauCeti.unitsProdHom hπ (m₁, 1) = TauCeti.unitsProdHom hπ (m₂, 1) := by
        simp only [TauCeti.unitsProdHom_apply, map_one, mul_one]
        exact congrArg Subtype.val hm
      exact congrArg Prod.fst ((TauCeti.unitsProdHom_bijective hπ).1 hprod),
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        exact ⟨Multiplicative.ofAdd n, rfl⟩⟩

/-- Isomorphism `k[π^ℤ] ≃ₐ[k] k[T, T⁻¹]` with the Laurent polynomial ring. -/
noncomputable def monoidAlgebraLocalFieldUniformizerEquivLaurent (k : Type u) [CommRing k]
    {π : 𝒪[F]} (hπ : Irreducible π) :
    MonoidAlgebra k (localFieldUniformizerSubgroup hπ) ≃ₐ[k] LaurentPolynomial k :=
  (MonoidAlgebra.domCongr k k (localFieldUniformizerMulEquivInt hπ).symm).trans
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k ℤ).symm

/-- Base-ring congruence of `TauCeti.completedGroupAlgebra` between `MonoidAlgebra k M` and
`AddMonoidAlgebra k N` along a `k`-algebra isomorphism. -/
private noncomputable def completedGroupAlgebraMapBaseEquiv (k : Type u) [CommRing k]
    {M : Type*} [CommGroup M] {N : Type*} [AddCommGroup N]
    (e : MonoidAlgebra k M ≃ₐ[k] AddMonoidAlgebra k N)
    (Γ : Type*) [Group Γ] [TopologicalSpace Γ] :
    TauCeti.completedGroupAlgebra (MonoidAlgebra k M) Γ ≃ₐ[k]
      TauCeti.completedGroupAlgebra (AddMonoidAlgebra k N) Γ :=
  let fwdFun : TauCeti.completedGroupAlgebra (MonoidAlgebra k M) Γ →
      TauCeti.completedGroupAlgebra (AddMonoidAlgebra k N) Γ := fun x ↦
    TauCeti.completedGroupAlgebra.mk (AddMonoidAlgebra k N) Γ
      (fun U ↦ MonoidAlgebra.mapAlgHom (Γ ⧸ U.toSubgroup) e.toAlgHom
        (TauCeti.completedGroupAlgebra.proj (MonoidAlgebra k M) Γ U x))
      fun _ _ hUV ↦ by
        rw [← mapAlgHom_mapDomain_comm, TauCeti.completedGroupAlgebra.mapDomain_mapOfLE_proj]
  let bwdFun : TauCeti.completedGroupAlgebra (AddMonoidAlgebra k N) Γ →
      TauCeti.completedGroupAlgebra (MonoidAlgebra k M) Γ := fun y ↦
    TauCeti.completedGroupAlgebra.mk (MonoidAlgebra k M) Γ
      (fun U ↦ MonoidAlgebra.mapAlgHom (Γ ⧸ U.toSubgroup) e.symm.toAlgHom
        (TauCeti.completedGroupAlgebra.proj (AddMonoidAlgebra k N) Γ U y))
      fun _ _ hUV ↦ by
        rw [← mapAlgHom_mapDomain_comm, TauCeti.completedGroupAlgebra.mapDomain_mapOfLE_proj]
  { toFun := fwdFun
    invFun := bwdFun
    left_inv := fun x ↦ TauCeti.completedGroupAlgebra.ext fun U ↦ by
      simp only [fwdFun, bwdFun, TauCeti.completedGroupAlgebra.proj_mk]
      set px := TauCeti.completedGroupAlgebra.proj (MonoidAlgebra k M) Γ U x
      induction px using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => simp [hu, hv]
      | single q s => simp
    right_inv := fun y ↦ TauCeti.completedGroupAlgebra.ext fun U ↦ by
      simp only [fwdFun, bwdFun, TauCeti.completedGroupAlgebra.proj_mk]
      set py := TauCeti.completedGroupAlgebra.proj (AddMonoidAlgebra k N) Γ U y
      induction py using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => simp [hu, hv]
      | single q s => simp
    map_mul' := fun _ _ ↦ TauCeti.completedGroupAlgebra.ext fun _ ↦ by simp [fwdFun]
    map_add' := fun _ _ ↦ TauCeti.completedGroupAlgebra.ext fun _ ↦ by simp [fwdFun]
    commutes' := fun c ↦ TauCeti.completedGroupAlgebra.ext fun U ↦ by
      have halg₁ : algebraMap k (TauCeti.completedGroupAlgebra (MonoidAlgebra k M) Γ) c =
          algebraMap (MonoidAlgebra k M) _ (algebraMap k (MonoidAlgebra k M) c) := rfl
      have halg₂ : algebraMap k (TauCeti.completedGroupAlgebra (AddMonoidAlgebra k N) Γ) c =
          algebraMap (AddMonoidAlgebra k N) _ (algebraMap k (AddMonoidAlgebra k N) c) := rfl
      dsimp only [fwdFun]
      rw [TauCeti.completedGroupAlgebra.proj_mk, halg₁, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply k (MonoidAlgebra k M)
          (MonoidAlgebra (MonoidAlgebra k M) (Γ ⧸ U.toSubgroup)) c,
        AlgHom.commutes, halg₂, AlgHom.commutes]
      exact IsScalarTower.algebraMap_apply k (AddMonoidAlgebra k N) _ c }

/-- For any nonarchimedean local field `F` and uniformizer `π : 𝒪[F]`,
`k̂[Fˣ] ≃ₐ[k] k[T, T⁻¹][[𝒪[F]ˣ]]`. -/
noncomputable def completedAbelianGroupAlgebraLocalFieldUnitsEquiv (k : Type u) [CommRing k]
    {π : 𝒪[F]} (hπ : Irreducible π) :
    completedAbelianGroupAlgebra k Fˣ ≃ₐ[k]
      TauCeti.completedGroupAlgebra (LaurentPolynomial k) 𝒪[F]ˣ := by
  let e1 := completedAbelianGroupAlgebra_decomp_equiv k (localFieldUniformizerSubgroup hπ)
    (localFieldUnitCompactOpenSubgroup F)
    (localFieldUniformizer_disjoint_units hπ)
    (localFieldUniformizer_sup_units hπ)
  let e2 := completedGroupAlgebraMapBaseEquiv k
    (monoidAlgebraLocalFieldUniformizerEquivLaurent k hπ)
    (localFieldUnitCompactOpenSubgroup F).toSubgroup
  let e3 : TauCeti.completedGroupAlgebra (LaurentPolynomial k)
      (localFieldUnitCompactOpenSubgroup F).toSubgroup ≃ₐ[k]
      TauCeti.completedGroupAlgebra (LaurentPolynomial k) 𝒪[F]ˣ :=
    { TauCeti.completedGroupAlgebra.domCongr (LaurentPolynomial k)
        (localFieldUnitSubgroupContinuousMulEquiv (F := F)) with
      commutes' := fun c ↦
        (TauCeti.completedGroupAlgebra.domCongr (LaurentPolynomial k)
          (localFieldUnitSubgroupContinuousMulEquiv (F := F))).commutes
          (algebraMap k (LaurentPolynomial k) c) }
  exact (e1.trans e2).trans e3

end Setup

end LocalFieldExample

end Papers.arxiv_2105_06128
