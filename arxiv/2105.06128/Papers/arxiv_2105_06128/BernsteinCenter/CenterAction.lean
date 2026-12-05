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

public import Papers.arxiv_2105_06128.BernsteinCenter.CompletedCenterAlgebra
public import Papers.arxiv_2105_06128.Positselski

/-!
# Action of the Completed Center Algebra on Smooth Representations and Restriction to the Center

This module formalizes the second half of Section 3 (`lem:k[[ZG]]action`, `lem:PhiMap`,
`prop:Phi_C`, `prop:commutative`, `cor:Z-G`) and the restriction lemma in Section 6 (`lem:ResSurj`)
of Ardakov and Schneider, *The Bernstein center in natural characteristic* (`arXiv:2105.06128`),
proved unconditionally in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.06128».locallyCompactSpace_of_isClosed_subgroup`,
  `Papers.«arxiv-2105.06128».isClosed_center`,
  `Papers.«arxiv-2105.06128».CompactOpenSubgroup.comapClosed`: locally profinite structure on
  closed subgroups and `Z(G)`.
* `Papers.«arxiv-2105.06128».phiObj`, `Papers.«arxiv-2105.06128».phiAlgHom`,
  `Papers.«arxiv-2105.06128».phiBiRegularAlgHom`: natural action of `k̂[Z(G)]` on smooth
  representations and injective `k`-algebra homomorphisms into `𝔷(G)` and
  `End_{Mod(G × G)}(C_c^∞(G, k))`.
* `Papers.«arxiv-2105.06128».phiCommAlgEquiv`, `Papers.«arxiv-2105.06128».phiCommEndEquiv`,
  `Papers.«arxiv-2105.06128».centerToBernsteinCenterAlgHom`: calculation of `𝔷(Z)` for commutative
  locally profinite groups `Z` and injective map `𝔷(Z(G)) → 𝔷(G)`.
* `Papers.«arxiv-2105.06128».resClosedSubgroup`, `Papers.«arxiv-2105.06128».resCenter`,
  `Papers.«arxiv-2105.06128».resCenter_phiObj`: surjective restriction
  `Res^G_Z : C_c^∞(G, k) → C_c^∞(Z(G), k)` and its `k̂[Z(G)]`-equivariance.

## Source correspondence

* `main.tex`:
  * Section 3 (lines 161–215): `lem:k[[ZG]]action`, `lem:PhiMap`, `prop:Phi_C`,
    `prop:commutative`, `cor:Z-G`.
  * Section 6 (lines 609–610): `resClosedSubgroup_surjective`, `resCenter_surjective`,
    `resCenter_phiObj` (`lem:ResSurj`).

-/

public section

open CategoryTheory
open scoped Pointwise Topology

universe u v w

namespace Papers.arxiv_2105_06128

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

/-! ### 5. Center `Z(G)`, Smooth Action, and Homomorphism `Φ : k̂[Z(G)] → 𝔷(G)`
(`lem:k[[ZG]]action`, `lem:PhiMap`) -/

section CenterAction

section ClosedSubgroupAndCenter
variable {G : Type v} [Group G] [TopologicalSpace G]

/-- Commutative group instance on the center `Subgroup.center G` of a group `G`. -/
scoped instance instCommGroupCenter : CommGroup (Subgroup.center G) :=
  { (inferInstance : Group (Subgroup.center G)) with
    mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp a.2 b.1).symm }

/-- Any closed subgroup of a locally compact topological space is locally compact. -/
theorem locallyCompactSpace_of_isClosed_subgroup {H : Subgroup G} (hH : IsClosed (H : Set G))
    [LocallyCompactSpace G] : LocallyCompactSpace H :=
  hH.locallyCompactSpace

/-- The center `Subgroup.center G` of a Hausdorff topological group `G` is closed. -/
theorem isClosed_center [T2Space G] [IsTopologicalGroup G] :
    IsClosed (Subgroup.center G : Set G) := by
  have heq : (Subgroup.center G : Set G) = ⋂ g : G, {z : G | g * z = z * g} := by
    ext z; simp [Subgroup.mem_center_iff]
  rw [heq]
  exact isClosed_iInter fun g ↦
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

scoped instance locallyCompactSpace_center [T2Space G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] : LocallyCompactSpace (Subgroup.center G) :=
  locallyCompactSpace_of_isClosed_subgroup isClosed_center

/-- Restriction `U ∩ H` of a compact open subgroup `U ∈ Op_c(G)` to a closed subgroup `H ≤ G`. -/
def CompactOpenSubgroup.comapClosed (U : CompactOpenSubgroup G) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) : CompactOpenSubgroup H where
  toOpenSubgroup := U.toOpenSubgroup.comap H.subtype continuous_subtype_val
  isCompact' := by
    have hcomp : IsCompact ((H : Set G) ∩ (U : Set G)) := U.isCompact.inter_left hH
    have heq : (Subtype.val : H → G) ⁻¹' ((H : Set G) ∩ (U : Set G)) =
        (U.toOpenSubgroup.comap H.subtype continuous_subtype_val : Set H) := by
      ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe, Subtype.coe_prop,
        true_and]
      rfl
    rw [← heq]
    exact hH.isClosedEmbedding_subtypeVal.isCompact_preimage hcomp

@[simp] theorem CompactOpenSubgroup.mem_comapClosed (U : CompactOpenSubgroup G) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (x : H) : x ∈ U.comapClosed H hH ↔ (x : G) ∈ U :=
  Iff.rfl

/-- Every compact open subgroup of a closed subgroup `H ≤ G` of a locally profinite group contains
the intersection `H ∩ U` for some compact open subgroup `U ∈ Op_c(G)`. -/
theorem CompactOpenSubgroup.exists_comapClosed_le [IsTopologicalGroup G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G))
    (K : CompactOpenSubgroup H) :
    ∃ U : CompactOpenSubgroup G, U.comapClosed H hH ≤ K := by
  obtain ⟨O, hOopen, hOK⟩ := isOpen_induced_iff.mp K.isOpen
  have h1O : (1 : G) ∈ O := by
    have h1K : (1 : H) ∈ (K : Set H) := K.toOpenSubgroup.one_mem
    rw [← hOK] at h1K; exact h1K
  obtain ⟨U, hUc, hUO⟩ := exists_compact_openSubgroup_subset_nhds_one (hOopen.mem_nhds h1O)
  refine ⟨⟨U, hUc⟩, fun x hx ↦ ?_⟩
  change (x : G) ∈ U at hx
  have hxO : (x : G) ∈ O := hUO hx
  change x ∈ (K : Set H)
  rw [← hOK]; exact hxO

end ClosedSubgroupAndCenter

section PhiConstruction
variable {k : Type u} {G : Type v} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

private def fixedSubmodule (V : ModG k G) (H : CompactOpenSubgroup G) : Submodule k V.obj.V where
  carrier := {v | ∀ h ∈ H, V.obj.ρ h v = v}
  zero_mem' h _ := map_zero _
  add_mem' {v₁ v₂} hv₁ hv₂ h hh := by rw [map_add, hv₁ h hh, hv₂ h hh]
  smul_mem' c v hv h hh := by rw [map_smul, hv h hh]

private noncomputable def levelCenterAction (V : ModG k G) (H : CompactOpenSubgroup G) :
    MonoidAlgebra k (Subgroup.center G ⧸
      (H.comapClosed (Subgroup.center G) isClosed_center).toSubgroup) →ₐ[k]
        Module.End k (fixedSubmodule V H) :=
  let Z := Subgroup.center G
  let ZH := (H.comapClosed Z isClosed_center).toSubgroup
  let grpHom : Z →* Module.End k (fixedSubmodule V H) :=
    { toFun := fun z ↦
        { toFun := fun v ↦ ⟨V.obj.ρ (z : G) v.1, fun h hh ↦ by
            have hcomm : h * (z : G) = (z : G) * h := Subgroup.mem_center_iff.mp z.2 h
            calc V.obj.ρ h (V.obj.ρ (z : G) v.1)
                = (V.obj.ρ h * V.obj.ρ (z : G)) v.1 := rfl
              _ = V.obj.ρ (h * (z : G)) v.1 := by rw [← map_mul]
              _ = V.obj.ρ ((z : G) * h) v.1 := by rw [hcomm]
              _ = (V.obj.ρ (z : G) * V.obj.ρ h) v.1 := by rw [map_mul]
              _ = V.obj.ρ (z : G) (V.obj.ρ h v.1) := rfl
              _ = V.obj.ρ (z : G) v.1 := by rw [v.2 h hh]⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
      map_one' := LinearMap.ext fun v ↦ Subtype.ext <| by simp
      map_mul' := fun z₁ z₂ ↦ LinearMap.ext fun v ↦ Subtype.ext <| by
        change V.obj.ρ ((z₁ : G) * (z₂ : G)) v.1 = (V.obj.ρ (z₁ : G) * V.obj.ρ (z₂ : G)) v.1
        rw [map_mul] }
  let quotHom : Z ⧸ ZH →* Module.End k (fixedSubmodule V H) :=
    QuotientGroup.lift ZH grpHom fun z hz ↦ LinearMap.ext fun v ↦ Subtype.ext <| v.2 (z : G) hz
  MonoidAlgebra.lift k (Module.End k (fixedSubmodule V H)) (Z ⧸ ZH) quotHom

omit [LocallyCompactSpace G] in
private theorem levelCenterAction_single_coe (V : ModG k G) (H : CompactOpenSubgroup G)
    (z : Subgroup.center G) (c : k) (v : fixedSubmodule V H) :
    (levelCenterAction V H (MonoidAlgebra.single (QuotientGroup.mk z) c) v).1 =
      c • V.obj.ρ (z : G) v.1 := by
  dsimp only [levelCenterAction]
  rw [MonoidAlgebra.lift_single, LinearMap.smul_apply, Submodule.coe_smul]
  erw [QuotientGroup.lift_mk]
  rfl

omit [LocallyCompactSpace G] in
private theorem levelCenterAction_mapOfLE_coe (V : ModG k G) {J H : CompactOpenSubgroup G}
    (hJH : J ≤ H) (p : MonoidAlgebra k (Subgroup.center G ⧸
      (J.comapClosed (Subgroup.center G) isClosed_center).toSubgroup))
    (v : fixedSubmodule V H) :
    (levelCenterAction V J p ⟨v.1, fun j hj ↦ v.2 j (hJH hj)⟩).1 =
      (levelCenterAction V H (MonoidAlgebra.mapDomain
        (TauCeti.QuotientGroup.mapOfLE (show J.comapClosed (Subgroup.center G) isClosed_center ≤
          H.comapClosed (Subgroup.center G) isClosed_center from fun _ hx ↦ hJH hx)) p) v).1 := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ => simp [map_add, MonoidAlgebra.mapDomain_add, h₁, h₂]
  | single q c =>
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    rw [MonoidAlgebra.mapDomain_single, TauCeti.QuotientGroup.mapOfLE_mk,
      levelCenterAction_single_coe, levelCenterAction_single_coe]

private theorem exists_compactOpenSubgroup_fixing (V : ModG k G) (v : V.obj.V) :
    ∃ H : CompactOpenSubgroup G, ∀ h ∈ H, V.obj.ρ h v = v := by
  obtain ⟨U, hU⟩ := Representation.isSmooth_iff.mp V.property v
  obtain ⟨H, hHc, hHU⟩ := exists_compact_openSubgroup_le U
  exact ⟨⟨H, hHc⟩, fun h hh ↦ hU h (hHU hh)⟩

private noncomputable def phiAct (V : ModG k G)
    (x : completedAbelianGroupAlgebra k (Subgroup.center G)) (v : V.obj.V) : V.obj.V :=
  let H := (exists_compactOpenSubgroup_fixing V v).choose
  let hv : v ∈ fixedSubmodule V H := (exists_compactOpenSubgroup_fixing V v).choose_spec
  let ZH := H.comapClosed (Subgroup.center G) isClosed_center
  (levelCenterAction V H (completedAbelianGroupAlgebra.proj ZH x) ⟨v, hv⟩).1

private theorem phiAct_eq_of_mem_fixedSubmodule (V : ModG k G)
    (x : completedAbelianGroupAlgebra k (Subgroup.center G)) (H : CompactOpenSubgroup G)
    (v : fixedSubmodule V H) :
    phiAct V x v.1 = (levelCenterAction V H
      (completedAbelianGroupAlgebra.proj (H.comapClosed (Subgroup.center G) isClosed_center) x)
      v).1 := by
  dsimp only [phiAct]
  set H₀ := (exists_compactOpenSubgroup_fixing V v.1).choose
  set hv₀ : v.1 ∈ fixedSubmodule V H₀ := (exists_compactOpenSubgroup_fixing V v.1).choose_spec
  let J : CompactOpenSubgroup G := H₀ ⊓ H
  have hJH₀ : J ≤ H₀ := inf_le_left
  have hJH : J ≤ H := inf_le_right
  have h1 := levelCenterAction_mapOfLE_coe V hJH₀
    (completedAbelianGroupAlgebra.proj (J.comapClosed (Subgroup.center G) isClosed_center) x)
    ⟨v.1, hv₀⟩
  have h2 := levelCenterAction_mapOfLE_coe V hJH
    (completedAbelianGroupAlgebra.proj (J.comapClosed (Subgroup.center G) isClosed_center) x)
    v
  rw [completedAbelianGroupAlgebra.mapDomain_mapOfLE_proj] at h1 h2
  exact h1.symm.trans h2

private lemma phiAct_add (V : ModG k G)
    (x : completedAbelianGroupAlgebra k (Subgroup.center G)) (v₁ v₂ : V.obj.V) :
    phiAct V x (v₁ + v₂) = phiAct V x v₁ + phiAct V x v₂ := by
  obtain ⟨H₁, hv₁⟩ := exists_compactOpenSubgroup_fixing V v₁
  obtain ⟨H₂, hv₂⟩ := exists_compactOpenSubgroup_fixing V v₂
  let J : CompactOpenSubgroup G := H₁ ⊓ H₂
  have h1 : ∀ j ∈ J, V.obj.ρ j v₁ = v₁ := fun j hj ↦ hv₁ j hj.1
  have h2 : ∀ j ∈ J, V.obj.ρ j v₂ = v₂ := fun j hj ↦ hv₂ j hj.2
  let w₁ : fixedSubmodule V J := ⟨v₁, h1⟩
  let w₂ : fixedSubmodule V J := ⟨v₂, h2⟩
  change phiAct V x (w₁ + w₂).1 = phiAct V x w₁.1 + phiAct V x w₂.1
  rw [phiAct_eq_of_mem_fixedSubmodule V x J (w₁ + w₂),
    phiAct_eq_of_mem_fixedSubmodule V x J w₁,
    phiAct_eq_of_mem_fixedSubmodule V x J w₂, map_add, Submodule.coe_add]

private lemma phiAct_smul (V : ModG k G)
    (x : completedAbelianGroupAlgebra k (Subgroup.center G)) (c : k) (v : V.obj.V) :
    phiAct V x (c • v) = c • phiAct V x v := by
  obtain ⟨H, hv⟩ := exists_compactOpenSubgroup_fixing V v
  let w : fixedSubmodule V H := ⟨v, hv⟩
  have hcw : ∀ h ∈ H, V.obj.ρ h (c • v) = c • v := fun h hh ↦ by rw [map_smul, hv h hh]
  let wc : fixedSubmodule V H := ⟨c • v, hcw⟩
  have hwc : wc = c • w := Subtype.ext rfl
  change phiAct V x wc.1 = c • phiAct V x w.1
  rw [phiAct_eq_of_mem_fixedSubmodule V x H wc, phiAct_eq_of_mem_fixedSubmodule V x H w,
    hwc, map_smul, Submodule.coe_smul]

private lemma phiAct_rho (V : ModG k G)
    (x : completedAbelianGroupAlgebra k (Subgroup.center G)) (g : G) (v : V.obj.V) :
    phiAct V x (V.obj.ρ g v) = V.obj.ρ g (phiAct V x v) := by
  obtain ⟨H₁, hv₁⟩ := exists_compactOpenSubgroup_fixing V v
  obtain ⟨H₂, hv₂⟩ := exists_compactOpenSubgroup_fixing V (V.obj.ρ g v)
  let J : CompactOpenSubgroup G := H₁ ⊓ H₂
  let ZJ := J.comapClosed (Subgroup.center G) isClosed_center
  have hw1 : v ∈ fixedSubmodule V J := fun j hj ↦ hv₁ j hj.1
  have hw2 : V.obj.ρ g v ∈ fixedSubmodule V J := fun j hj ↦ hv₂ j hj.2
  rw [phiAct_eq_of_mem_fixedSubmodule V x J ⟨V.obj.ρ g v, hw2⟩,
    phiAct_eq_of_mem_fixedSubmodule V x J ⟨v, hw1⟩]
  set p := completedAbelianGroupAlgebra.proj ZJ x
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp₁, hp₂]
  | single q c =>
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    rw [levelCenterAction_single_coe, levelCenterAction_single_coe, map_smul]
    congr 1
    have hzg : (z : G) * g = g * (z : G) := (Subgroup.mem_center_iff.mp z.2 g).symm
    change (V.obj.ρ (z : G) * V.obj.ρ g) v = (V.obj.ρ g * V.obj.ρ (z : G)) v
    rw [← map_mul, hzg, map_mul]

variable (k G)
/-- Action of `k̂[Z(G)]` on any smooth representation `V : ModG k G` by `G`-equivariant
endomorphisms (`lem:k[[ZG]]action`). -/
noncomputable def phiObj (V : ModG k G) :
    completedAbelianGroupAlgebra k (Subgroup.center G) →ₐ[k] CategoryTheory.End V where
  toFun x := End.of <| ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap :=
        { toFun := phiAct V x
          map_add' := fun v₁ v₂ ↦ phiAct_add V x v₁ v₂
          map_smul' := fun c v ↦ phiAct_smul V x c v }
      isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ phiAct_rho V x g v }
  map_one' := End.ext <| Rep.Smooth.hom_ext_apply fun v ↦ by
    obtain ⟨H, hv⟩ := exists_compactOpenSubgroup_fixing V v
    change phiAct V 1 v = v
    rw [phiAct_eq_of_mem_fixedSubmodule V 1 H ⟨v, hv⟩, map_one, map_one]; rfl
  map_mul' x y := End.ext <| Rep.Smooth.hom_ext_apply fun v ↦ by
    obtain ⟨H, hv⟩ := exists_compactOpenSubgroup_fixing V v
    let ZH := H.comapClosed (Subgroup.center G) isClosed_center
    let w : fixedSubmodule V H := ⟨v, hv⟩
    let w' : fixedSubmodule V H :=
      levelCenterAction V H (completedAbelianGroupAlgebra.proj ZH y) w
    change phiAct V (x * y) v = phiAct V x (phiAct V y v)
    rw [phiAct_eq_of_mem_fixedSubmodule V (x * y) H w,
      phiAct_eq_of_mem_fixedSubmodule V y H w]
    change _ = phiAct V x w'.1
    rw [phiAct_eq_of_mem_fixedSubmodule V x H w', map_mul, map_mul, mul_apply_eq_comp]
  map_zero' := End.ext <| Rep.Smooth.hom_ext_apply fun v ↦ by
    obtain ⟨H, hv⟩ := exists_compactOpenSubgroup_fixing V v
    change phiAct V 0 v = 0
    rw [phiAct_eq_of_mem_fixedSubmodule V 0 H ⟨v, hv⟩, map_zero, map_zero]; rfl
  map_add' x y := End.ext <| Rep.Smooth.hom_ext_apply fun v ↦ by
    obtain ⟨H, hv⟩ := exists_compactOpenSubgroup_fixing V v
    let w : fixedSubmodule V H := ⟨v, hv⟩
    change phiAct V (x + y) v = phiAct V x v + phiAct V y v
    rw [phiAct_eq_of_mem_fixedSubmodule V (x + y) H w,
      phiAct_eq_of_mem_fixedSubmodule V x H w,
      phiAct_eq_of_mem_fixedSubmodule V y H w, map_add, map_add]; rfl
  commutes' c := End.ext <| Rep.Smooth.hom_ext_apply fun v ↦ by
    obtain ⟨H, hv⟩ := exists_compactOpenSubgroup_fixing V v
    let w : fixedSubmodule V H := ⟨v, hv⟩
    change phiAct V (algebraMap k _ c) v = c • v
    rw [phiAct_eq_of_mem_fixedSubmodule V (algebraMap k _ c) H w, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one]; rfl

variable {k G}
@[simp] theorem phiObj_of_toLinearMap (V : ModG k G) (z : Subgroup.center G) :
    (phiObj k G V (completedAbelianGroupAlgebra.of z)).asHom.hom.hom.toLinearMap =
      V.obj.ρ (z : G) := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨H, hv⟩ := exists_compactOpenSubgroup_fixing V v
  change phiAct V (completedAbelianGroupAlgebra.of z) v = V.obj.ρ (z : G) v
  rw [phiAct_eq_of_mem_fixedSubmodule V (completedAbelianGroupAlgebra.of z) H ⟨v, hv⟩,
    completedAbelianGroupAlgebra.proj_of, levelCenterAction_single_coe, one_smul]

@[simp] theorem phiObj_of_apply (V : ModG k G) (z : Subgroup.center G) (v : V.obj.V) :
    (phiObj k G V (completedAbelianGroupAlgebra.of z)).asHom.hom.hom v = V.obj.ρ (z : G) v :=
  LinearMap.congr_fun (phiObj_of_toLinearMap V z) v

theorem phiObj_naturality {V W : ModG k G} (f : V ⟶ W)
    (x : completedAbelianGroupAlgebra k (Subgroup.center G)) :
    (phiObj k G V x).asHom ≫ f = f ≫ (phiObj k G W x).asHom := by
  refine Rep.Smooth.hom_ext_apply fun v ↦ ?_
  obtain ⟨H, hv⟩ := exists_compactOpenSubgroup_fixing V v
  have hfv : ∀ h ∈ H, W.obj.ρ h (f.hom.hom v) = f.hom.hom v := fun h hh ↦ by
    rw [← Rep.hom_comm_apply f.hom h v, hv h hh]
  change f.hom.hom (phiAct V x v) = phiAct W x (f.hom.hom v)
  rw [phiAct_eq_of_mem_fixedSubmodule V x H ⟨v, hv⟩,
    phiAct_eq_of_mem_fixedSubmodule W x H ⟨f.hom.hom v, hfv⟩]
  set p := completedAbelianGroupAlgebra.proj (H.comapClosed (Subgroup.center G) isClosed_center) x
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, h₁, h₂]
  | single q c =>
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    rw [levelCenterAction_single_coe, levelCenterAction_single_coe, map_smul]
    congr 1
    exact Rep.hom_comm_apply f.hom (z : G) v

variable (k G)
/-- The canonical `k`-algebra homomorphism `Φ : k̂[Z(G)] →ₐ[k] 𝔷(G)` into the Bernstein center
(`lem:PhiMap`). -/
noncomputable def phiAlgHom :
    completedAbelianGroupAlgebra k (Subgroup.center G) →ₐ[k] bernsteinCenter k G where
  toFun x := End.of
    { app := fun V ↦ (phiObj k G V x).asHom
      naturality := fun {_V _W} f ↦ (phiObj_naturality f x).symm }
  map_one' := CatCenter.ext _ _ fun V ↦ by
    change (phiObj k G V 1).asHom = 𝟙 V
    rw [map_one]; rfl
  map_mul' x y := CatCenter.ext _ _ fun V ↦ by
    let αx : 𝟭 (ModG k G) ⟶ 𝟭 (ModG k G) :=
      { app := fun V ↦ (phiObj k G V x).asHom
        naturality := fun {_V _W} f ↦ (phiObj_naturality f x).symm }
    let αy : 𝟭 (ModG k G) ⟶ 𝟭 (ModG k G) :=
      { app := fun V ↦ (phiObj k G V y).asHom
        naturality := fun {_V _W} f ↦ (phiObj_naturality f y).symm }
    let αxy : 𝟭 (ModG k G) ⟶ 𝟭 (ModG k G) :=
      { app := fun V ↦ (phiObj k G V (x * y)).asHom
        naturality := fun {_V _W} f ↦ (phiObj_naturality f (x * y)).symm }
    change CatCenter.app (End.of αxy : bernsteinCenter k G) V =
      CatCenter.app (End.of αx * End.of αy : bernsteinCenter k G) V
    rw [CatCenter.mul_app']
    change (phiObj k G V (x * y)).asHom = (phiObj k G V y).asHom ≫ (phiObj k G V x).asHom
    rw [map_mul, End.mul_asHom]
  map_zero' := CatCenter.ext _ _ fun V ↦ by
    change (phiObj k G V 0).asHom = 0
    rw [map_zero]; rfl
  map_add' x y := CatCenter.ext _ _ fun V ↦ by
    change (phiObj k G V (x + y)).asHom = (phiObj k G V x).asHom + (phiObj k G V y).asHom
    rw [map_add]; rfl
  commutes' c := CatCenter.ext _ _ fun V ↦ by
    change (phiObj k G V (algebraMap k _ c)).asHom =
      ((algebraMap k (bernsteinCenter k G) c) : bernsteinCenter k G).app V
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

variable {k G}
@[simp] theorem phiAlgHom_app (x : completedAbelianGroupAlgebra k (Subgroup.center G))
    (V : ModG k G) :
    (phiAlgHom k G x).app V = (phiObj k G V x).asHom := (rfl)

end PhiConstruction
end CenterAction

/-! ### 6. Faithfulness and Bi-Equivariance on `C_c^∞(G, k)` (`prop:Phi_C`) -/

section PropPhiC
variable {k : Type u} {G : Type v} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

private lemma levelCenterAction_ccSmoothLeftObj_charFun_apply (U : CompactOpenSubgroup G)
    (q : MonoidAlgebra k (Subgroup.center G ⧸
      (U.comapClosed (Subgroup.center G) isClosed_center).toSubgroup))
    (z : Subgroup.center G) :
    let F₀ : SmoothCompactlySupported G k :=
      charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact
    let hF₀ : ∀ u ∈ U, (ccSmoothLeftObj k G).obj.ρ u F₀ = F₀ := fun u hu ↦ by
      change leftRegularRep k G u (charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact) =
        charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact
      rw [charFunLeftCoset_one, ← charFunRightCoset_one]
      exact leftRegularRep_charFunRightCoset_of_mem (k := k) U.toOpenSubgroup U.isCompact hu 1
    (levelCenterAction (ccSmoothLeftObj k G) U q ⟨F₀, hF₀⟩).1 (z : G) =
      q.coeff (QuotientGroup.mk z) := by
  classical
  intro F₀ hF₀
  induction q using MonoidAlgebra.induction_linear with
  | zero => simp
  | add q₁ q₂ hq₁ hq₂ =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, SmoothCompactlySupported.add_apply,
      hq₁, hq₂]
    rfl
  | single r c =>
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective r
    rw [levelCenterAction_single_coe, SmoothCompactlySupported.smul_apply]
    change c * leftRegularRep k G (w : G) (charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact)
        (z : G) =
      (MonoidAlgebra.single (QuotientGroup.mk w) c).coeff (QuotientGroup.mk z)
    rw [leftRegularRep_apply, charFunLeftCoset_apply, inv_one, one_mul, coeff_single_apply]
    have hmem : (w : G)⁻¹ * (z : G) ∈ U.toOpenSubgroup ↔ QuotientGroup.mk w =
        (QuotientGroup.mk z : Subgroup.center G ⧸
          (U.comapClosed (Subgroup.center G) isClosed_center).toSubgroup) := by
      rw [QuotientGroup.eq]
      change (w : G)⁻¹ * (z : G) ∈ U.toOpenSubgroup ↔
        ((w⁻¹ * z : Subgroup.center G) : G) ∈ U.toOpenSubgroup
      rfl
    rw [hmem]
    split_ifs <;> simp

variable (k G)
/-- Injectivity of `Φ_C : k̂[Z(G)] →ₐ[k] End_{Mod(G)}(C_c^∞(G, k))` (`prop:Phi_C` (1)). -/
theorem phiObj_ccSmoothLeftObj_injective :
    Function.Injective (phiObj k G (ccSmoothLeftObj k G)) := by
  have hinj0 : ∀ x : completedAbelianGroupAlgebra k (Subgroup.center G),
      phiObj k G (ccSmoothLeftObj k G) x = 0 → x = 0 := by
    intro x hx
    refine completedAbelianGroupAlgebra.ext fun K ↦ ?_
    obtain ⟨U, hUK⟩ :=
      CompactOpenSubgroup.exists_comapClosed_le (Subgroup.center G) isClosed_center K
    let ZU := U.comapClosed (Subgroup.center G) isClosed_center
    let F₀ : SmoothCompactlySupported G k :=
      charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact
    have hF₀ : ∀ u ∈ U, (ccSmoothLeftObj k G).obj.ρ u F₀ = F₀ := fun u hu ↦ by
      change leftRegularRep k G u (charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact) =
        charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact
      rw [charFunLeftCoset_one, ← charFunRightCoset_one]
      exact leftRegularRep_charFunRightCoset_of_mem (k := k) U.toOpenSubgroup U.isCompact hu 1
    have hprojZU : completedAbelianGroupAlgebra.proj ZU x = 0 := by
      refine MonoidAlgebra.ext (Finsupp.ext fun q ↦ ?_)
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
      have hact : (phiObj k G (ccSmoothLeftObj k G) x).asHom.hom.hom F₀ = 0 := by
        rw [hx]; rfl
      have hval := congrArg (fun F : SmoothCompactlySupported G k ↦ F (z : G)) hact
      change phiAct (ccSmoothLeftObj k G) x F₀ (z : G) = 0 at hval
      rw [phiAct_eq_of_mem_fixedSubmodule (ccSmoothLeftObj k G) x U ⟨F₀, hF₀⟩,
        levelCenterAction_ccSmoothLeftObj_charFun_apply] at hval
      exact hval
    rw [← completedAbelianGroupAlgebra.mapDomain_mapOfLE_proj hUK x, hprojZU,
      MonoidAlgebra.mapDomain_zero, map_zero]
  intro x y hxy
  exact sub_eq_zero.mp (hinj0 (x - y) (by rw [map_sub, hxy, sub_self]))

/-- Injectivity of `Φ : k̂[Z(G)] →ₐ[k] 𝔷(G)`. -/
theorem phiAlgHom_injective : Function.Injective (phiAlgHom k G) := fun _ _ hxy ↦
  phiObj_ccSmoothLeftObj_injective k G <| End.ext <|
    congrArg (fun z : bernsteinCenter k G ↦ z.app (ccSmoothLeftObj k G)) hxy

variable {k G}
/-- Every `Φ_C(x)` commutes with the right-regular action `G_r` (`prop:Phi_C` (2)). -/
theorem phiObj_ccSmoothLeftObj_comm_rightRegularRep
    (x : completedAbelianGroupAlgebra k (Subgroup.center G)) (g : G)
    (F : SmoothCompactlySupported G k) :
    (phiObj k G (ccSmoothLeftObj k G) x).asHom.hom.hom (rightRegularRep k G g F) =
      rightRegularRep k G g ((phiObj k G (ccSmoothLeftObj k G) x).asHom.hom.hom F) := by
  have hnat := (phiAlgHom k G x).asHom.naturality (rightTranslateHom k G g)
  exact congrArg (fun φ : ccSmoothLeftObj k G ⟶ ccSmoothLeftObj k G ↦ φ.hom.hom F) hnat

variable (k G)
/-- The induced injective `k`-algebra homomorphism
`k̂[Z(G)] →ₐ[k] End_{Mod(G × G)}(C_c^∞(G, k))` (`prop:Phi_C` (2)). -/
noncomputable def phiBiRegularAlgHom :
    completedAbelianGroupAlgebra k (Subgroup.center G) →ₐ[k]
      CategoryTheory.End (ccSmoothBiObj k G) :=
  (bernsteinCenterEquivEndBiRegular k G).toAlgHom.comp (phiAlgHom k G)

variable {k G}
@[simp] theorem bernsteinCenterEquivEndBiRegular_phiAlgHom
    (x : completedAbelianGroupAlgebra k (Subgroup.center G)) :
    bernsteinCenterEquivEndBiRegular k G (phiAlgHom k G x) = phiBiRegularAlgHom k G x :=
  (rfl)

@[simp] theorem phiBiRegularAlgHom_apply_apply
    (x : completedAbelianGroupAlgebra k (Subgroup.center G)) (F : SmoothCompactlySupported G k) :
    (phiBiRegularAlgHom k G x).asHom.hom.hom F =
      (phiObj k G (ccSmoothLeftObj k G) x).asHom.hom.hom F :=
  (rfl)

variable (k G)
/-- Injectivity of `Φ_{C, G × G} : k̂[Z(G)] →ₐ[k] End_{Mod(G × G)}(C_c^∞(G, k))`. -/
theorem phiBiRegularAlgHom_injective : Function.Injective (phiBiRegularAlgHom k G) :=
  (bernsteinCenterEquivEndBiRegular k G).injective.comp (phiAlgHom_injective k G)

end PropPhiC

/-! ### 7. Commutative Locally Profinite Groups and `𝔷(Z(G)) ↪ 𝔷(G)`
(`prop:commutative`, `cor:Z-G`) -/

section CommutativeBernsteinCenter

section CommutativeGroup
variable (k : Type u) [CommRing k] (Z : Type v) [CommGroup Z] [TopologicalSpace Z]

/-- Topological group isomorphism `Subgroup.center Z ≃ₜ* Z` for a commutative topological
group `Z`. -/
def centerEquivOfComm : Subgroup.center Z ≃ₜ* Z where
  toFun z := z.1
  invFun z := ⟨z, Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- Canonical isomorphism `k̂[Z(Z)] ≃ₐ[k] k̂[Z]` for a commutative topological group `Z`. -/
noncomputable def completedAbelianGroupAlgebraCenterEquiv :
    completedAbelianGroupAlgebra k (Subgroup.center Z) ≃ₐ[k] completedAbelianGroupAlgebra k Z :=
  completedAbelianGroupAlgebra.domCongr k (centerEquivOfComm Z)

theorem completedAbelianGroupAlgebraCenterEquiv_symm_apply
    (x : completedAbelianGroupAlgebra k Z) :
    (completedAbelianGroupAlgebraCenterEquiv k Z).symm x =
      completedAbelianGroupAlgebra.domCongr k (centerEquivOfComm Z).symm x :=
  completedAbelianGroupAlgebra.domCongr_symm_apply k (centerEquivOfComm Z) x

variable [IsTopologicalGroup Z] [LocallyCompactSpace Z] [TotallyDisconnectedSpace Z]

/-- The homomorphism `Φ : k̂[Z] →ₐ[k] 𝔷(Z)` for a commutative locally profinite group `Z`. -/
noncomputable def phiCommAlgHom : completedAbelianGroupAlgebra k Z →ₐ[k] bernsteinCenter k Z :=
  (phiAlgHom k Z).comp (completedAbelianGroupAlgebraCenterEquiv k Z).symm.toAlgHom

/-- The evaluation homomorphism `Φ_C : k̂[Z] →ₐ[k] End_{Mod(Z)}(C_c^∞(Z, k))`. -/
noncomputable def phiCommEndAlgHom :
    completedAbelianGroupAlgebra k Z →ₐ[k] CategoryTheory.End (ccSmoothLeftObj k Z) :=
  (phiObj k Z (ccSmoothLeftObj k Z)).comp
    (completedAbelianGroupAlgebraCenterEquiv k Z).symm.toAlgHom

theorem phiCommEndAlgHom_injective : Function.Injective (phiCommEndAlgHom k Z) :=
  (phiObj_ccSmoothLeftObj_injective k Z).comp
    (completedAbelianGroupAlgebraCenterEquiv k Z).symm.injective

@[simp] theorem phiCommEndAlgHom_of_apply (z : Z) (F : SmoothCompactlySupported Z k) :
    (phiCommEndAlgHom k Z (completedAbelianGroupAlgebra.of z)).asHom.hom.hom F =
      leftRegularRep k Z z F := by
  change (phiObj k Z (ccSmoothLeftObj k Z)
    ((completedAbelianGroupAlgebra.domCongr k (centerEquivOfComm Z)).symm
      (completedAbelianGroupAlgebra.of z))).asHom.hom.hom F = _
  rw [completedAbelianGroupAlgebra.domCongr_symm_of, phiObj_of_apply]; rfl

theorem phiCommEndAlgHom_surjective : Function.Surjective (phiCommEndAlgHom k Z) := by
  classical
  intro T
  let gFun (U : CompactOpenSubgroup Z) : SmoothCompactlySupported Z k :=
    T.asHom.hom.hom (charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact)
  have hgFun_inv (U : CompactOpenSubgroup Z) : gFun U ∈ ccCosetSubrep k Z U.toOpenSubgroup := by
    intro u hu
    have hcomm := Rep.hom_comm_apply T.asHom.hom u⁻¹
      (charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact)
    have hr_eq : ∀ φ : SmoothCompactlySupported Z k,
        rightRegularRep k Z u φ = leftRegularRep k Z u⁻¹ φ := fun φ ↦
      SmoothCompactlySupported.ext fun y ↦ by
        rw [rightRegularRep_apply, leftRegularRep_apply, inv_inv, mul_comm]
    rw [hr_eq, ← hcomm]; congr 1
    change leftRegularRep k Z u⁻¹ (charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact) =
      charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact
    rw [← hr_eq]
    exact rightRegularRep_charFunLeftCoset_of_mem (k := k) U.toOpenSubgroup U.isCompact hu 1
  have hcoset_sum (U : CompactOpenSubgroup Z) :
      ∃ p : MonoidAlgebra k (Z ⧸ U.toSubgroup),
        (∑ q ∈ p.coeff.support,
          p.coeff q • charFunLeftCoset k q.out U.toOpenSubgroup U.isCompact) = gFun U := by
    obtain ⟨s, _, hs⟩ := exists_finset_sum_charFunLeftCoset U.toOpenSubgroup U.isCompact
      (gFun U) (hgFun_inv U)
    let p : MonoidAlgebra k (Z ⧸ U.toSubgroup) :=
      ∑ z ∈ s, MonoidAlgebra.single (QuotientGroup.mk z) (gFun U z)
    refine ⟨p, SmoothCompactlySupported.ext fun y ↦ ?_⟩
    rw [SmoothCompactlySupported.finset_sum_apply]
    conv_rhs => rw [hs]
    rw [SmoothCompactlySupported.finset_sum_apply]
    let q0 : Z ⧸ U.toSubgroup := QuotientGroup.mk y
    have hsupp_term : ∀ q ∈ p.coeff.support,
        (p.coeff q • charFunLeftCoset k q.out U.toOpenSubgroup U.isCompact) y =
          if q = q0 then p.coeff q0 else 0 := fun q _ ↦ by
      rw [SmoothCompactlySupported.smul_apply, smul_eq_mul, charFunLeftCoset_apply]
      have hmemq : q.out⁻¹ * y ∈ U.toOpenSubgroup ↔ q = q0 := by
        change q.out⁻¹ * y ∈ U.toSubgroup ↔ q = q0
        have hout : QuotientGroup.mk q.out = q := QuotientGroup.out_eq' q
        calc q.out⁻¹ * y ∈ U.toSubgroup
            ↔ QuotientGroup.mk q.out = q0 := QuotientGroup.eq.symm
          _ ↔ q = q0 := by rw [hout]
      split_ifs with hq1 hq2 hq2
      · rw [hmemq.mp hq1, mul_one]
      · exact False.elim (hq2 (hmemq.mp hq1))
      · exact False.elim (hq1 (hmemq.mpr hq2))
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hsupp_term, Finset.sum_ite_eq']
    have hpq0 : p.coeff q0 = ∑ z ∈ s, if QuotientGroup.mk z = q0 then gFun U z else 0 := by
      simp only [p, coeff_finset_sum, coeff_single_apply]
    have hs_term : ∑ z ∈ s, (gFun U z • charFunLeftCoset k z U.toOpenSubgroup U.isCompact) y =
        ∑ z ∈ s, if QuotientGroup.mk z = q0 then gFun U z else 0 := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [SmoothCompactlySupported.smul_apply, smul_eq_mul, charFunLeftCoset_apply]
      have hmemz : z⁻¹ * y ∈ U.toOpenSubgroup ↔ QuotientGroup.mk z = q0 :=
        QuotientGroup.eq.symm
      split_ifs with hm hq hq
      · simp
      · exact False.elim (hq (hmemz.mp hm))
      · exact False.elim (hm (hmemz.mpr hq))
      · rw [mul_zero]
    rw [hs_term, ← hpq0]
    split_ifs with hmem
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
  choose p hp using hcoset_sum
  have hsingle_act (U : CompactOpenSubgroup Z) (q : Z ⧸ U.toSubgroup) (c : k) :
      (phiCommEndAlgHom k Z (completedAbelianGroupAlgebra.ofGroupAlgebra
        (MonoidAlgebra.single q.out c))).asHom.hom.hom
          (charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact) =
        c • charFunLeftCoset k q.out U.toOpenSubgroup U.isCompact := by
    rw [completedAbelianGroupAlgebra.ofGroupAlgebra_single, map_smul]
    change (c • phiCommEndAlgHom k Z (completedAbelianGroupAlgebra.of q.out)).asHom.hom.hom
        (charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact) =
      c • charFunLeftCoset k q.out U.toOpenSubgroup U.isCompact
    have hsm : (c • phiCommEndAlgHom k Z (completedAbelianGroupAlgebra.of q.out)).asHom.hom.hom
        (charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact) =
        c • (phiCommEndAlgHom k Z (completedAbelianGroupAlgebra.of q.out)).asHom.hom.hom
          (charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact) := rfl
    rw [hsm, phiCommEndAlgHom_of_apply, leftRegularRep_charFunLeftCoset, mul_one]
  have hp_lift_act (U : CompactOpenSubgroup Z) :
      let qLift : MonoidAlgebra k Z :=
        ∑ q ∈ (p U).coeff.support, MonoidAlgebra.single q.out ((p U).coeff q)
      (phiCommEndAlgHom k Z (completedAbelianGroupAlgebra.ofGroupAlgebra qLift)).asHom.hom.hom
        (charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact) = gFun U := by
    intro qLift
    simp only [qLift, map_sum]
    have hsum_act : ∀ φ : SmoothCompactlySupported Z k,
        (∑ q ∈ (p U).coeff.support,
          phiCommEndAlgHom k Z (completedAbelianGroupAlgebra.ofGroupAlgebra
            (MonoidAlgebra.single q.out ((p U).coeff q)))).asHom.hom.hom φ =
          ∑ q ∈ (p U).coeff.support,
            (phiCommEndAlgHom k Z (completedAbelianGroupAlgebra.ofGroupAlgebra
              (MonoidAlgebra.single q.out ((p U).coeff q)))).asHom.hom.hom φ := fun φ ↦ by
      induction (p U).coeff.support using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (phiCommEndAlgHom k Z _).asHom.hom.hom φ +
          (∑ q ∈ s, phiCommEndAlgHom k Z _).asHom.hom.hom φ = _
        rw [ih]
    rw [hsum_act]
    simp_rw [hsingle_act]
    exact hp U
  have hcompat : ∀ ⦃U V : CompactOpenSubgroup Z⦄ (hUV : U ≤ V),
      MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE hUV) (p U) = p V := by
    intro U V hUV
    let qU : MonoidAlgebra k Z :=
      ∑ q ∈ (p U).coeff.support, MonoidAlgebra.single q.out ((p U).coeff q)
    let qV : MonoidAlgebra k Z :=
      ∑ q ∈ (p V).coeff.support, MonoidAlgebra.single q.out ((p V).coeff q)
    have hqU_proj : completedAbelianGroupAlgebra.proj U
        (completedAbelianGroupAlgebra.ofGroupAlgebra qU) = p U := by
      rw [completedAbelianGroupAlgebra.proj_ofGroupAlgebra]
      refine MonoidAlgebra.ext (Finsupp.ext fun q ↦ ?_)
      have hqL : MonoidAlgebra.mapDomain (QuotientGroup.mk' U.toSubgroup) qU =
          ∑ r ∈ (p U).coeff.support,
            MonoidAlgebra.single (QuotientGroup.mk r.out) ((p U).coeff r) := by
        dsimp only [qU]
        rw [← MonoidAlgebra.mapDomainAlgHom_apply (R := k) (A := k), map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
        rfl
      rw [hqL, coeff_finset_sum]
      simp only [coeff_single_apply, QuotientGroup.out_eq', Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · exact (Finsupp.notMem_support_iff.mp hmem).symm
    have hqV_proj : completedAbelianGroupAlgebra.proj V
        (completedAbelianGroupAlgebra.ofGroupAlgebra qV) = p V := by
      rw [completedAbelianGroupAlgebra.proj_ofGroupAlgebra]
      refine MonoidAlgebra.ext (Finsupp.ext fun q ↦ ?_)
      have hqL : MonoidAlgebra.mapDomain (QuotientGroup.mk' V.toSubgroup) qV =
          ∑ r ∈ (p V).coeff.support,
            MonoidAlgebra.single (QuotientGroup.mk r.out) ((p V).coeff r) := by
        dsimp only [qV]
        rw [← MonoidAlgebra.mapDomainAlgHom_apply (R := k) (A := k), map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
        rfl
      rw [hqL, coeff_finset_sum]
      simp only [coeff_single_apply, QuotientGroup.out_eq', Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · exact (Finsupp.notMem_support_iff.mp hmem).symm
    have hcV_inv : charFunLeftCoset k 1 V.toOpenSubgroup V.isCompact ∈
        ccCosetSubrep k Z U.toOpenSubgroup := fun u hu ↦
      rightRegularRep_charFunLeftCoset_of_mem V.toOpenSubgroup V.isCompact (hUV hu) 1
    obtain ⟨s₀, _, hs₀⟩ := exists_finset_sum_charFunLeftCoset U.toOpenSubgroup U.isCompact
      (charFunLeftCoset k 1 V.toOpenSubgroup V.isCompact) hcV_inv
    have hqU_on_cV : (phiCommEndAlgHom k Z
          (completedAbelianGroupAlgebra.ofGroupAlgebra qU)).asHom.hom.hom
            (charFunLeftCoset k 1 V.toOpenSubgroup V.isCompact) = gFun V := by
      have hcomm (x : Z) : (phiCommEndAlgHom k Z
            (completedAbelianGroupAlgebra.ofGroupAlgebra qU)).asHom.hom.hom
              (charFunLeftCoset k x U.toOpenSubgroup U.isCompact) =
            leftRegularRep k Z x (gFun U) := by
        rw [← mul_one x, ← leftRegularRep_charFunLeftCoset]
        have hinter := Rep.hom_comm_apply
          (phiCommEndAlgHom k Z (completedAbelianGroupAlgebra.ofGroupAlgebra qU)).asHom.hom x
          (charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact)
        change _ = leftRegularRep k Z x _ at hinter
        rw [hinter, hp_lift_act U]
        congr 1; simp
      have hTcU_sum : gFun V = ∑ x ∈ s₀,
          (charFunLeftCoset k 1 V.toOpenSubgroup V.isCompact x) •
            leftRegularRep k Z x (gFun U) := by
        dsimp only [gFun]
        conv_lhs => rw [hs₀]
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_smul]; congr 1
        rw [← mul_one x, ← leftRegularRep_charFunLeftCoset]
        have hinterT := Rep.hom_comm_apply T.asHom.hom x
          (charFunLeftCoset k 1 U.toOpenSubgroup U.isCompact)
        change T.asHom.hom.hom (leftRegularRep k Z x _) =
          leftRegularRep k Z x (T.asHom.hom.hom _) at hinterT
        rw [hinterT, mul_one]
      rw [hTcU_sum]; conv_lhs => rw [hs₀]
      rw [map_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_smul, hcomm x]
    have heq_on_cV : (phiCommEndAlgHom k Z (completedAbelianGroupAlgebra.ofGroupAlgebra qU -
          completedAbelianGroupAlgebra.ofGroupAlgebra qV)).asHom.hom.hom
            (charFunLeftCoset k 1 V.toOpenSubgroup V.isCompact) = 0 := by
      rw [map_sub]
      change (phiCommEndAlgHom k Z _).asHom.hom.hom _ -
        (phiCommEndAlgHom k Z _).asHom.hom.hom _ = 0
      rw [hqU_on_cV, hp_lift_act V, sub_self]
    have hV_zero : completedAbelianGroupAlgebra.proj V
        (completedAbelianGroupAlgebra.ofGroupAlgebra (qU - qV)) = 0 := by
      refine MonoidAlgebra.ext (Finsupp.ext fun q ↦ ?_)
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
      let eZ := centerEquivOfComm Z
      let ZV := V.comapClosed (Subgroup.center Z) isClosed_center
      let d := (completedAbelianGroupAlgebraCenterEquiv k Z).symm
        (completedAbelianGroupAlgebra.ofGroupAlgebra (qU - qV))
      have hmemV : charFunLeftCoset k 1 V.toOpenSubgroup V.isCompact ∈
          fixedSubmodule (ccSmoothLeftObj k Z) V := fun v hv ↦ by
        change leftRegularRep k Z v (charFunLeftCoset k 1 V.toOpenSubgroup V.isCompact) = _
        rw [charFunLeftCoset_one, ← charFunRightCoset_one]
        exact leftRegularRep_charFunRightCoset_of_mem V.toOpenSubgroup V.isCompact hv 1
      have hval := congrArg (fun F : SmoothCompactlySupported Z k ↦ F (eZ.symm z : Z)) heq_on_cV
      have hphi_d : (phiCommEndAlgHom k Z (completedAbelianGroupAlgebra.ofGroupAlgebra qU -
            completedAbelianGroupAlgebra.ofGroupAlgebra qV)).asHom.hom.hom
              (charFunLeftCoset k 1 V.toOpenSubgroup V.isCompact) =
          (phiObj k Z (ccSmoothLeftObj k Z) d).asHom.hom.hom
            (charFunLeftCoset k 1 V.toOpenSubgroup V.isCompact) := by
        rw [← map_sub]
        rfl
      rw [hphi_d] at hval
      change phiAct (ccSmoothLeftObj k Z) d
        (charFunLeftCoset k 1 V.toOpenSubgroup V.isCompact) (eZ.symm z : Z) = 0 at hval
      rw [phiAct_eq_of_mem_fixedSubmodule (ccSmoothLeftObj k Z) d V ⟨_, hmemV⟩,
        levelCenterAction_ccSmoothLeftObj_charFun_apply] at hval
      have hd_eq : d = completedAbelianGroupAlgebra.ofGroupAlgebra
          (MonoidAlgebra.mapDomain eZ.symm.toMonoidHom (qU - qV)) := by
        dsimp only [d]
        rw [completedAbelianGroupAlgebraCenterEquiv_symm_apply]
        exact completedAbelianGroupAlgebra.domCongr_ofGroupAlgebra eZ.symm (qU - qV)
      have hz_eq : (completedAbelianGroupAlgebra.proj V
            (completedAbelianGroupAlgebra.ofGroupAlgebra (qU - qV))).coeff (QuotientGroup.mk z) =
          (completedAbelianGroupAlgebra.proj ZV d).coeff (QuotientGroup.mk (eZ.symm z)) := by
        rw [hd_eq, completedAbelianGroupAlgebra.proj_ofGroupAlgebra,
          completedAbelianGroupAlgebra.proj_ofGroupAlgebra]
        set qDiff := qU - qV
        induction qDiff using MonoidAlgebra.induction_linear with
        | zero => simp
        | add u₁ u₂ hu₁ hu₂ =>
          rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add,
            MonoidAlgebra.mapDomain_add]
          exact congrArg₂ (· + ·) hu₁ hu₂
        | single w c =>
          rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
            MonoidAlgebra.mapDomain_single, coeff_single_apply, coeff_single_apply]
          have hqeq : (QuotientGroup.mk' V.toSubgroup w = QuotientGroup.mk z) ↔
              (QuotientGroup.mk' ZV.toSubgroup (eZ.symm w) = QuotientGroup.mk (eZ.symm z)) := by
            change (QuotientGroup.mk w : Z ⧸ V.toSubgroup) = QuotientGroup.mk z ↔
              (QuotientGroup.mk (eZ.symm w) : Subgroup.center Z ⧸ ZV.toSubgroup) =
                QuotientGroup.mk (eZ.symm z)
            rw [QuotientGroup.eq, QuotientGroup.eq]
            rfl
          by_cases h1 : QuotientGroup.mk' V.toSubgroup w = QuotientGroup.mk z
          · have h2 : QuotientGroup.mk' ZV.toSubgroup (eZ.symm w) =
                QuotientGroup.mk (eZ.symm z) := hqeq.mp h1
            change (if QuotientGroup.mk' V.toSubgroup w = QuotientGroup.mk z then c else 0) =
              if QuotientGroup.mk' ZV.toSubgroup (eZ.symm w) =
                  QuotientGroup.mk (eZ.symm z) then c else 0
            rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
              ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          · have h2 : ¬ QuotientGroup.mk' ZV.toSubgroup (eZ.symm w) =
                QuotientGroup.mk (eZ.symm z) := fun h ↦ h1 (hqeq.mpr h)
            change (if QuotientGroup.mk' V.toSubgroup w = QuotientGroup.mk z then c else 0) =
              if QuotientGroup.mk' ZV.toSubgroup (eZ.symm w) =
                  QuotientGroup.mk (eZ.symm z) then c else 0
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      rw [hz_eq]; exact hval
    have hsub : completedAbelianGroupAlgebra.proj V
        (completedAbelianGroupAlgebra.ofGroupAlgebra qU) =
        completedAbelianGroupAlgebra.proj V
          (completedAbelianGroupAlgebra.ofGroupAlgebra qV) := by
      rw [map_sub] at hV_zero
      rw [map_sub, sub_eq_zero] at hV_zero
      exact hV_zero
    rw [hqV_proj] at hsub
    rw [← hsub, ← completedAbelianGroupAlgebra.mapDomain_mapOfLE_proj hUV, hqU_proj]
  let x := completedAbelianGroupAlgebra.mk p hcompat
  refine ⟨x, End.ext <| Rep.Smooth.hom_ext_apply fun F ↦ ?_⟩
  obtain ⟨U, hUc, hFU⟩ := exists_compact_openSubgroup_rightInv F
  let UC : CompactOpenSubgroup Z := ⟨U, hUc⟩
  obtain ⟨s, _, hs⟩ := exists_finset_sum_charFunLeftCoset U hUc F hFU
  have hFx_cU : (phiCommEndAlgHom k Z x).asHom.hom.hom
      (charFunLeftCoset k 1 U hUc) = gFun UC := by
    let qU : MonoidAlgebra k Z :=
      ∑ q ∈ (p UC).coeff.support, MonoidAlgebra.single q.out ((p UC).coeff q)
    have hqU_proj : completedAbelianGroupAlgebra.proj UC
        (completedAbelianGroupAlgebra.ofGroupAlgebra qU) = p UC := by
      rw [completedAbelianGroupAlgebra.proj_ofGroupAlgebra]
      refine MonoidAlgebra.ext (Finsupp.ext fun q ↦ ?_)
      have hqL : MonoidAlgebra.mapDomain (QuotientGroup.mk' UC.toSubgroup) qU =
          ∑ r ∈ (p UC).coeff.support,
            MonoidAlgebra.single (QuotientGroup.mk r.out) ((p UC).coeff r) := by
        dsimp only [qU]
        rw [← MonoidAlgebra.mapDomainAlgHom_apply (R := k) (A := k), map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
        rfl
      rw [hqL, coeff_finset_sum]
      simp only [coeff_single_apply, QuotientGroup.out_eq', Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · exact (Finsupp.notMem_support_iff.mp hmem).symm
    have hx_sub : completedAbelianGroupAlgebra.proj UC
        (x - completedAbelianGroupAlgebra.ofGroupAlgebra qU) = 0 := by
      rw [map_sub, completedAbelianGroupAlgebra.proj_mk, hqU_proj, sub_self]
    let eZ := centerEquivOfComm Z
    let ZU := UC.comapClosed (Subgroup.center Z) isClosed_center
    have hdx : (completedAbelianGroupAlgebraCenterEquiv k Z).symm
        (x - completedAbelianGroupAlgebra.ofGroupAlgebra qU) =
        (completedAbelianGroupAlgebra.domCongr k eZ.symm)
          (x - completedAbelianGroupAlgebra.ofGroupAlgebra qU) :=
      completedAbelianGroupAlgebraCenterEquiv_symm_apply k Z
        (x - completedAbelianGroupAlgebra.ofGroupAlgebra qU)
    have hprojZU_zero : completedAbelianGroupAlgebra.proj ZU
        ((completedAbelianGroupAlgebraCenterEquiv k Z).symm
          (x - completedAbelianGroupAlgebra.ofGroupAlgebra qU)) = 0 := by
      rw [hdx]
      exact completedAbelianGroupAlgebra.proj_domCongr_eq_zero eZ.symm (fun _ ↦ Iff.rfl) hx_sub
    have hmemU : charFunLeftCoset k 1 U hUc ∈
        fixedSubmodule (ccSmoothLeftObj k Z) UC := fun u hu ↦ by
      change leftRegularRep k Z u (charFunLeftCoset k 1 U hUc) = _
      rw [charFunLeftCoset_one, ← charFunRightCoset_one]
      exact leftRegularRep_charFunRightCoset_of_mem U hUc hu 1
    have hdiff_zero : (phiCommEndAlgHom k Z
        (x - completedAbelianGroupAlgebra.ofGroupAlgebra qU)).asHom.hom.hom
          (charFunLeftCoset k 1 U hUc) = 0 := by
      refine SmoothCompactlySupported.ext fun z ↦ ?_
      change phiAct (ccSmoothLeftObj k Z)
        ((completedAbelianGroupAlgebraCenterEquiv k Z).symm
          (x - completedAbelianGroupAlgebra.ofGroupAlgebra qU))
        (charFunLeftCoset k 1 U hUc) z = 0
      rw [phiAct_eq_of_mem_fixedSubmodule (ccSmoothLeftObj k Z) _ UC ⟨_, hmemU⟩, hprojZU_zero,
        map_zero]; rfl
    rw [map_sub] at hdiff_zero
    have heq := sub_eq_zero.mp hdiff_zero
    change (phiCommEndAlgHom k Z x).asHom.hom.hom (charFunLeftCoset k 1 U hUc) =
      (phiCommEndAlgHom k Z (completedAbelianGroupAlgebra.ofGroupAlgebra qU)).asHom.hom.hom
        (charFunLeftCoset k 1 U hUc) at heq
    rw [heq]; exact hp_lift_act UC
  rw [hs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul, map_smul]; congr 1
  rw [← mul_one g, ← leftRegularRep_charFunLeftCoset]
  have h1 := Rep.hom_comm_apply (phiCommEndAlgHom k Z x).asHom.hom g
    (charFunLeftCoset k 1 U hUc)
  have h2 := Rep.hom_comm_apply T.asHom.hom g (charFunLeftCoset k 1 U hUc)
  change (phiCommEndAlgHom k Z x).asHom.hom.hom (leftRegularRep k Z g _) =
    leftRegularRep k Z g ((phiCommEndAlgHom k Z x).asHom.hom.hom _) at h1
  change T.asHom.hom.hom (leftRegularRep k Z g _) = leftRegularRep k Z g (T.asHom.hom.hom _) at h2
  rw [h1, h2, hFx_cU]

/-- **Proposition `prop:commutative`**: for a commutative locally profinite group `Z`,
`Φ_C : k̂[Z] ≃ₐ[k] End_{Mod(Z)}(C_c^∞(Z, k))` is a `k`-algebra isomorphism. -/
noncomputable def phiCommEndEquiv :
    completedAbelianGroupAlgebra k Z ≃ₐ[k] CategoryTheory.End (ccSmoothLeftObj k Z) :=
  AlgEquiv.ofBijective (phiCommEndAlgHom k Z)
    ⟨phiCommEndAlgHom_injective k Z, phiCommEndAlgHom_surjective k Z⟩

@[simp] theorem phiCommEndEquiv_toAlgHom :
    (phiCommEndEquiv k Z).toAlgHom = phiCommEndAlgHom k Z := (rfl)

/-- **Proposition `prop:commutative`**: for a commutative locally profinite group `Z`,
`Φ : k̂[Z] ≃ₐ[k] 𝔷(Z)` is a `k`-algebra isomorphism. -/
noncomputable def phiCommAlgEquiv : completedAbelianGroupAlgebra k Z ≃ₐ[k] bernsteinCenter k Z := by
  have hbi : Function.Bijective (phiCommAlgHom k Z) := by
    let evalLeft : bernsteinCenter k Z →ₐ[k] CategoryTheory.End (ccSmoothLeftObj k Z) :=
      { toFun := fun w ↦ End.of (w.app (ccSmoothLeftObj k Z))
        map_one' := rfl
        map_mul' := fun w₁ w₂ ↦ End.ext (CatCenter.mul_app' w₁ w₂ _)
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have heval_inj : Function.Injective evalLeft := fun w₁ w₂ hw ↦
      (bernsteinCenterEquivEndBiRegular k Z).injective <| End.ext <|
        Rep.Smooth.hom_ext_apply fun F ↦ by
          have h1 : (bernsteinCenterEquivEndBiRegular k Z w₁).asHom.hom.hom F =
              (w₁.app (ccSmoothLeftObj k Z)).hom.hom F :=
            bernsteinCenterEquivEndBiRegular_apply_apply k Z w₁ F
          have h2 : (bernsteinCenterEquivEndBiRegular k Z w₂).asHom.hom.hom F =
              (w₂.app (ccSmoothLeftObj k Z)).hom.hom F :=
            bernsteinCenterEquivEndBiRegular_apply_apply k Z w₂ F
          rw [h1, h2]
          exact congrArg (fun S : CategoryTheory.End (ccSmoothLeftObj k Z) ↦ S.asHom.hom.hom F) hw
    have heval_phi (x : completedAbelianGroupAlgebra k Z) :
        evalLeft (phiCommAlgHom k Z x) = phiCommEndAlgHom k Z x := rfl
    have hinj : Function.Injective (phiCommAlgHom k Z) := fun x₁ x₂ hx ↦
      phiCommEndAlgHom_injective k Z (by rw [← heval_phi x₁, ← heval_phi x₂, hx])
    refine ⟨hinj, fun w ↦ ?_⟩
    obtain ⟨x, hx⟩ := phiCommEndAlgHom_surjective k Z (evalLeft w)
    exact ⟨x, heval_inj ((heval_phi x).trans hx)⟩
  exact AlgEquiv.ofBijective (phiCommAlgHom k Z) hbi

@[simp] theorem phiCommAlgEquiv_toAlgHom :
    (phiCommAlgEquiv k Z).toAlgHom = phiCommAlgHom k Z := (rfl)

@[simp] theorem phiCommAlgEquiv_apply (x : completedAbelianGroupAlgebra k Z) :
    phiCommAlgEquiv k Z x = phiCommAlgHom k Z x := (rfl)

end CommutativeGroup

section CenterToBernsteinCenter
variable (k : Type u) [CommRing k] (G : Type v) [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- The canonical `k`-algebra homomorphism `𝔷(Z(G)) →ₐ[k] 𝔷(G)` induced by `Φ` (`cor:Z-G`). -/
noncomputable def centerToBernsteinCenterAlgHom :
    bernsteinCenter k (Subgroup.center G) →ₐ[k] bernsteinCenter k G :=
  (phiAlgHom k G).comp (phiCommAlgEquiv k (Subgroup.center G)).symm.toAlgHom

theorem centerToBernsteinCenterAlgHom_def :
    centerToBernsteinCenterAlgHom k G =
      (phiAlgHom k G).comp (phiCommAlgEquiv k (Subgroup.center G)).symm.toAlgHom := (rfl)

@[simp] theorem centerToBernsteinCenterAlgHom_apply
    (z : bernsteinCenter k (Subgroup.center G)) :
    centerToBernsteinCenterAlgHom k G z =
      phiAlgHom k G ((phiCommAlgEquiv k (Subgroup.center G)).symm z) := (rfl)

/-- Injectivity of `𝔷(Z(G)) →ₐ[k] 𝔷(G)` (`cor:Z-G`). -/
theorem centerToBernsteinCenterAlgHom_injective :
    Function.Injective (centerToBernsteinCenterAlgHom k G) :=
  (phiAlgHom_injective k G).comp (phiCommAlgEquiv k (Subgroup.center G)).symm.injective

end CenterToBernsteinCenter

end CommutativeBernsteinCenter

/-! ### 8. Restriction from `G` to Closed Subgroups and `Z(G)` (`lem:ResSurj`) -/

section RestrictionSurjective
variable (k : Type u) [CommRing k] {G : Type v} [Group G] [TopologicalSpace G]

/-- Restriction of smooth compactly supported functions `Res^G_H : C_c^∞(G, k) →ₗ[k] C_c^∞(H, k)`
to a closed subgroup `H ≤ G`. -/
def resClosedSubgroup (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    SmoothCompactlySupported G k →ₗ[k] SmoothCompactlySupported H k where
  toFun F :=
    { toFun := fun h ↦ F (h : G)
      isLocallyConstant' := F.isLocallyConstant.comp_continuous continuous_subtype_val
      hasCompactSupport' :=
        F.hasCompactSupport.comp_isClosedEmbedding hH.isClosedEmbedding_subtypeVal }
  map_add' _ _ := SmoothCompactlySupported.ext fun _ ↦ rfl
  map_smul' _ _ := SmoothCompactlySupported.ext fun _ ↦ rfl

@[simp] theorem resClosedSubgroup_apply (H : Subgroup G) (hH : IsClosed (H : Set G))
    (F : SmoothCompactlySupported G k) (h : H) :
    resClosedSubgroup k H hH F h = F (h : G) := (rfl)

/-- Surjectivity of `Res^G_H : C_c^∞(G, k) →ₗ[k] C_c^∞(H, k)` for any closed subgroup `H ≤ G` of a
locally profinite group `G` (`lem:ResSurj`). -/
theorem resClosedSubgroup_surjective [IsTopologicalGroup G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    Function.Surjective (resClosedSubgroup k H hH) := by
  have _ : LocallyCompactSpace H := locallyCompactSpace_of_isClosed_subgroup hH
  intro f
  obtain ⟨K, hKc, hKf⟩ := exists_compact_openSubgroup_rightInv f
  obtain ⟨U₀, hU₀le⟩ := CompactOpenSubgroup.exists_comapClosed_le H hH ⟨K, hKc⟩
  let HU := U₀.comapClosed H hH
  have hfHU : f ∈ ccCosetSubrep k H HU.toOpenSubgroup := fun u hu ↦ hKf u (hU₀le hu)
  obtain ⟨s, _, hs⟩ := exists_finset_sum_charFunLeftCoset HU.toOpenSubgroup HU.isCompact f hfHU
  refine ⟨∑ h ∈ s, f h • charFunLeftCoset k (h : G) U₀.toOpenSubgroup U₀.isCompact,
    SmoothCompactlySupported.ext fun x ↦ ?_⟩
  rw [resClosedSubgroup_apply, SmoothCompactlySupported.finset_sum_apply]
  conv_rhs => rw [hs]
  rw [SmoothCompactlySupported.finset_sum_apply]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  classical
  rw [SmoothCompactlySupported.smul_apply, SmoothCompactlySupported.smul_apply, smul_eq_mul,
    smul_eq_mul, charFunLeftCoset_apply, charFunLeftCoset_apply]
  have hmem : (h : G)⁻¹ * (x : G) ∈ U₀.toOpenSubgroup ↔ h⁻¹ * x ∈ HU.toOpenSubgroup := Iff.rfl
  rw [hmem]

variable (G)
/-- Restriction `Res^G_Z : C_c^∞(G, k) →ₗ[k] C_c^∞(Z(G), k)` to the center `Z(G)`
(`lem:ResSurj`). -/
def resCenter [T2Space G] [IsTopologicalGroup G] :
    SmoothCompactlySupported G k →ₗ[k] SmoothCompactlySupported (Subgroup.center G) k :=
  resClosedSubgroup k (Subgroup.center G) isClosed_center

variable {k G}
@[simp] theorem resCenter_apply [T2Space G] [IsTopologicalGroup G]
    (F : SmoothCompactlySupported G k) (z : Subgroup.center G) :
    resCenter k G F z = F (z : G) := (rfl)

theorem resCenter_surjective [IsTopologicalGroup G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] : Function.Surjective (resCenter k G) :=
  resClosedSubgroup_surjective k (Subgroup.center G) isClosed_center

private lemma resCenter_phiObj_diff_left [IsTopologicalGroup G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (UC : CompactOpenSubgroup G)
    (F : SmoothCompactlySupported G k) (hF : F ∈ fixedSubmodule (ccSmoothLeftObj k G) UC)
    (d : completedAbelianGroupAlgebra k (Subgroup.center G))
    (hd : completedAbelianGroupAlgebra.proj (UC.comapClosed (Subgroup.center G) isClosed_center) d
      = 0) :
    (phiObj k G (ccSmoothLeftObj k G) d).asHom.hom.hom F = 0 := by
  refine SmoothCompactlySupported.ext fun g ↦ ?_
  change phiAct (ccSmoothLeftObj k G) d F g = 0
  rw [phiAct_eq_of_mem_fixedSubmodule (ccSmoothLeftObj k G) d UC ⟨F, hF⟩, hd, map_zero]
  rfl

private lemma resCenter_phiObj_diff_right [IsTopologicalGroup G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (ZU : CompactOpenSubgroup (Subgroup.center G))
    (f : SmoothCompactlySupported (Subgroup.center G) k)
    (hf : f ∈ fixedSubmodule (ccSmoothLeftObj k (Subgroup.center G)) ZU)
    (d : completedAbelianGroupAlgebra k (Subgroup.center G))
    (hd : completedAbelianGroupAlgebra.proj ZU d = 0) :
    (phiCommEndEquiv k (Subgroup.center G) d).asHom.hom.hom f = 0 := by
  refine SmoothCompactlySupported.ext fun z ↦ ?_
  let eZ := centerEquivOfComm (Subgroup.center G)
  let ZZU := ZU.comapClosed (Subgroup.center (Subgroup.center G)) isClosed_center
  have hdiff2 : completedAbelianGroupAlgebra.proj ZZU
      ((completedAbelianGroupAlgebraCenterEquiv k (Subgroup.center G)).symm d) = 0 := by
    rw [completedAbelianGroupAlgebraCenterEquiv_symm_apply]
    exact completedAbelianGroupAlgebra.proj_domCongr_eq_zero eZ.symm (fun _ ↦ Iff.rfl) hd
  change phiAct (ccSmoothLeftObj k (Subgroup.center G))
    ((completedAbelianGroupAlgebraCenterEquiv k (Subgroup.center G)).symm d) f z = 0
  rw [phiAct_eq_of_mem_fixedSubmodule (ccSmoothLeftObj k (Subgroup.center G)) _ ZU ⟨f, hf⟩,
    hdiff2, map_zero]
  rfl

private lemma resCenter_phiObj_proj_qLift
    (ZU : CompactOpenSubgroup (Subgroup.center G))
    (x : completedAbelianGroupAlgebra k (Subgroup.center G)) :
    let px := completedAbelianGroupAlgebra.proj ZU x
    let qLift : MonoidAlgebra k (Subgroup.center G) :=
      ∑ q ∈ px.coeff.support, MonoidAlgebra.single q.out (px.coeff q)
    completedAbelianGroupAlgebra.proj ZU
      (x - completedAbelianGroupAlgebra.ofGroupAlgebra qLift) = 0 := by
  classical
  intro px qLift
  rw [map_sub, completedAbelianGroupAlgebra.proj_ofGroupAlgebra]
  refine sub_eq_zero.mpr <| MonoidAlgebra.ext (Finsupp.ext fun q ↦ ?_)
  have hqL : MonoidAlgebra.mapDomain (QuotientGroup.mk' ZU.toSubgroup) qLift =
      ∑ r ∈ px.coeff.support, MonoidAlgebra.single (QuotientGroup.mk r.out) (px.coeff r) := by
    dsimp only [qLift]
    rw [← MonoidAlgebra.mapDomainAlgHom_apply (R := k) (A := k), map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
    rfl
  rw [hqL, coeff_finset_sum]
  simp only [coeff_single_apply, QuotientGroup.out_eq', Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact Finsupp.notMem_support_iff.mp hmem

private lemma resCenter_phiObj_qLift_eq [IsTopologicalGroup G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G]
    (F : SmoothCompactlySupported G k) (qLift : MonoidAlgebra k (Subgroup.center G)) :
    resCenter k G ((phiObj k G (ccSmoothLeftObj k G)
        (completedAbelianGroupAlgebra.ofGroupAlgebra qLift)).asHom.hom.hom F) =
      (phiCommEndEquiv k (Subgroup.center G)
        (completedAbelianGroupAlgebra.ofGroupAlgebra qLift)).asHom.hom.hom (resCenter k G F) := by
  classical
  refine SmoothCompactlySupported.ext fun z ↦ ?_
  induction qLift using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u₁ u₂ hu₁ hu₂ =>
    rw [map_add, map_add, map_add]
    have hL : (phiObj k G (ccSmoothLeftObj k G)
          (completedAbelianGroupAlgebra.ofGroupAlgebra u₁) +
        phiObj k G (ccSmoothLeftObj k G)
          (completedAbelianGroupAlgebra.ofGroupAlgebra u₂)).asHom.hom.hom F =
        (phiObj k G (ccSmoothLeftObj k G)
          (completedAbelianGroupAlgebra.ofGroupAlgebra u₁)).asHom.hom.hom F +
        (phiObj k G (ccSmoothLeftObj k G)
          (completedAbelianGroupAlgebra.ofGroupAlgebra u₂)).asHom.hom.hom F := rfl
    have hR : (phiCommEndEquiv k (Subgroup.center G)
          (completedAbelianGroupAlgebra.ofGroupAlgebra u₁) +
        phiCommEndEquiv k (Subgroup.center G)
          (completedAbelianGroupAlgebra.ofGroupAlgebra u₂)).asHom.hom.hom (resCenter k G F) =
        (phiCommEndEquiv k (Subgroup.center G)
          (completedAbelianGroupAlgebra.ofGroupAlgebra u₁)).asHom.hom.hom (resCenter k G F) +
        (phiCommEndEquiv k (Subgroup.center G)
          (completedAbelianGroupAlgebra.ofGroupAlgebra u₂)).asHom.hom.hom (resCenter k G F) := rfl
    rw [hL, map_add, hR, SmoothCompactlySupported.add_apply, SmoothCompactlySupported.add_apply,
      hu₁, hu₂]
  | single w c =>
    rw [completedAbelianGroupAlgebra.ofGroupAlgebra_single, map_smul, map_smul]
    change (resCenter k G (c • (phiObj k G (ccSmoothLeftObj k G)
        (completedAbelianGroupAlgebra.of w)).asHom.hom.hom F)) z =
      (c • (phiCommEndAlgHom k (Subgroup.center G)
        (completedAbelianGroupAlgebra.of w)).asHom.hom.hom (resCenter k G F)) z
    rw [map_smul, SmoothCompactlySupported.smul_apply, SmoothCompactlySupported.smul_apply,
      phiObj_of_apply, phiCommEndAlgHom_of_apply]
    rfl

/-- `k̂[Z(G)]`-equivariance of `Res^G_Z : C_c^∞(G, k) → C_c^∞(Z(G), k)` (`lem:ResSurj`). -/
theorem resCenter_phiObj [IsTopologicalGroup G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (x : completedAbelianGroupAlgebra k (Subgroup.center G))
    (F : SmoothCompactlySupported G k) :
    resCenter k G ((phiObj k G (ccSmoothLeftObj k G) x).asHom.hom.hom F) =
      (phiCommEndEquiv k (Subgroup.center G) x).asHom.hom.hom (resCenter k G F) := by
  classical
  obtain ⟨U, hUc, hFU⟩ := exists_compact_openSubgroup_leftInv F
  let UC : CompactOpenSubgroup G := ⟨U, hUc⟩
  let ZU := UC.comapClosed (Subgroup.center G) isClosed_center
  have hF_left : F ∈ fixedSubmodule (ccSmoothLeftObj k G) UC := fun u hu ↦ hFU u hu
  have hres_left : resCenter k G F ∈ fixedSubmodule (ccSmoothLeftObj k (Subgroup.center G)) ZU :=
    fun z hz ↦ SmoothCompactlySupported.ext fun w ↦ by
      change (resCenter k G F) (z⁻¹ * w) = (resCenter k G F) w
      rw [resCenter_apply, resCenter_apply]
      have hw := congrArg (fun φ : SmoothCompactlySupported G k ↦ φ (w : G)) (hFU (z : G) hz)
      simpa [leftRegularRep_apply] using hw
  let px := completedAbelianGroupAlgebra.proj ZU x
  let qLift : MonoidAlgebra k (Subgroup.center G) :=
    ∑ q ∈ px.coeff.support, MonoidAlgebra.single q.out (px.coeff q)
  have hdiff := resCenter_phiObj_proj_qLift (k := k) ZU x
  have hx1 : (phiObj k G (ccSmoothLeftObj k G) x).asHom.hom.hom F =
      (phiObj k G (ccSmoothLeftObj k G)
        (completedAbelianGroupAlgebra.ofGroupAlgebra qLift)).asHom.hom.hom F := by
    rw [← sub_eq_zero]
    have hd := resCenter_phiObj_diff_left UC F hF_left
      (x - completedAbelianGroupAlgebra.ofGroupAlgebra qLift) hdiff
    rw [map_sub] at hd
    exact hd
  have hx2 : (phiCommEndEquiv k (Subgroup.center G) x).asHom.hom.hom (resCenter k G F) =
      (phiCommEndEquiv k (Subgroup.center G)
        (completedAbelianGroupAlgebra.ofGroupAlgebra qLift)).asHom.hom.hom
          (resCenter k G F) := by
    rw [← sub_eq_zero]
    have hd := resCenter_phiObj_diff_right ZU (resCenter k G F) hres_left
      (x - completedAbelianGroupAlgebra.ofGroupAlgebra qLift) hdiff
    rw [map_sub] at hd
    exact hd
  rw [hx1, hx2]
  exact resCenter_phiObj_qLift_eq F qLift

end RestrictionSurjective

end Papers.arxiv_2105_06128
