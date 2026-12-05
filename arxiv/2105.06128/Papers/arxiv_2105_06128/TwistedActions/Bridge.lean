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

public import Papers.arxiv_2105_06128.ProfinitePermutation.ClosedDelta
public import Papers.arxiv_2105_06128.UniversalEndomorphism.TwistedEndomorphisms
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic

import Mathlib.Topology.Algebra.ClopenNhdofOne
import TauCeti.Topology.Algebra.Group.Profinite.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup

/-!
# Twisted Conjugation Actions on Completed Group Algebras

This module formalizes the first part of Section 6 of Ardakov and Schneider, *The Bernstein center
in natural characteristic* (`arXiv:2105.06128`), identifying `k[[U]]_w` with `U_w`-invariants of the
profinite permutation module on `U`, characterizing finite twisted orbits via open centralizers, and
computing `k[[U]]_w` under the assumption of no proper open centralizers. All results are proved in
Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.06128».TwistedConjSpace`: profinite space `U` equipped with the twisted
  conjugation action `(u, x) ↦ (w⁻¹ * u * w) * x * u⁻¹` of `U_w`.
* `Papers.«arxiv-2105.06128».twistedCompletedConj`,
  `Papers.«arxiv-2105.06128».completedGroupAlgebraEquivPermModule`,
  `Papers.«arxiv-2105.06128».twistedCompletedSubmoduleEquivPermModuleInvariants`: topological
  `U_w`-equivariant identification `k[[U]] ≃L[k] PermModule k U_w (TwistedConjSpace U w)` and
  `k[[U]]_w ≃L[k] PermModuleInvariants k U_w (TwistedConjSpace U w)`.
* `Papers.«arxiv-2105.06128».denseRange_twistedOrbitSum`: density of finite-orbit sums in
  `k[[U]]_w` for pro-`p` `U` in characteristic `p`.
* `Papers.«arxiv-2105.06128».HasNoProperOpenCentralizers`,
  `Papers.«arxiv-2105.06128».finite_twistedOrbit_iff_isOpen_centralizer`,
  `Papers.«arxiv-2105.06128».center_openSubgroup_eq_comap`,
  `Papers.«arxiv-2105.06128».mem_finiteOrbitPoints_twisted_iff`,
  `Papers.«arxiv-2105.06128».finiteOrbitPoints_twisted_eq_center`,
  `Papers.«arxiv-2105.06128».finiteOrbitPoints_twisted_eq_empty`: characterization of finite
  twisted orbits via open centralizers and computation of `Δ_{U_w}(U)`.
* `Papers.«arxiv-2105.06128».exists_doubleCosetTransversal_center`: existence of a double-coset
  transversal `W` extending a central coset transversal `Z_rep ⊆ Z(G)`.
* `Papers.«arxiv-2105.06128».twistedCompletedSubmodule_eq_bot_of_not_mem_center_mul`,
  `Papers.«arxiv-2105.06128».twistedCompletedSubmodule_eq_range_centerMap_of_mem_center`,
  `Papers.«arxiv-2105.06128».centerToTwistedCompletedEquiv`: explicit computation of `k[[U]]_w`.

## Source correspondence

* `main.tex` (Section 6):
  * `prop:Ard`: `denseRange_twistedOrbitSum`
  * `lem:centraliser`: `finite_twistedOrbit_iff_isOpen_centralizer`
  * `rem:centers`: `center_openSubgroup_eq_comap`
  * `prop:twistedDelta`: `mem_finiteOrbitPoints_twisted_iff`
  * `cor:CalcTwDelta`: `finiteOrbitPoints_twisted_eq_center`,
    `finiteOrbitPoints_twisted_eq_empty`
  * `prop-Ard2`: `twistedCompletedSubmodule_eq_bot_of_not_mem_center_mul`,
    `twistedCompletedSubmodule_eq_range_centerMap_of_mem_center`, `centerToTwistedCompletedEquiv`

-/

public section

open Topology Filter Set
open scoped Pointwise

universe u v

namespace Papers.arxiv_2105_06128

/-! ### 1. Twisted Conjugation Space `TwistedConjSpace` -/

section TwistedConjSpace

/-- The underlying space `U` equipped with the twisted conjugation action of `U_w`, where
`u • x = (w⁻¹ * u * w) * x * u⁻¹`. -/
@[ext]
structure TwistedConjSpace {G : Type v} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) (w : G) where
  /-- The underlying element of `U`. -/
  toU : U

namespace TwistedConjSpace
variable {G : Type v} [Group G] [TopologicalSpace G] (U : OpenSubgroup G) (w : G)

instance : TopologicalSpace (TwistedConjSpace U w) :=
  TopologicalSpace.induced TwistedConjSpace.toU inferInstance

/-- Canonical homeomorphism `TwistedConjSpace U w ≃ₜ U`. -/
@[expose] def equivU : TwistedConjSpace U w ≃ₜ U where
  toFun := TwistedConjSpace.toU
  invFun := TwistedConjSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp] theorem equivU_apply (x : TwistedConjSpace U w) : equivU U w x = x.toU := rfl

@[simp] theorem equivU_symm_apply (x : U) : (equivU U w).symm x = ⟨x⟩ := rfl

instance [CompactSpace U] : CompactSpace (TwistedConjSpace U w) := (equivU U w).symm.compactSpace

instance [T2Space U] : T2Space (TwistedConjSpace U w) := (equivU U w).isEmbedding.t2Space

instance [TotallyDisconnectedSpace U] : TotallyDisconnectedSpace (TwistedConjSpace U w) :=
  (equivU U w).symm.totallyDisconnectedSpace

instance [IsTopologicalGroup G] :
    MulAction (conjInterOpenSubgroup U w) (TwistedConjSpace U w) where
  smul u x := ⟨conjHom U w u * x.toU * (u : U)⁻¹⟩
  one_smul x := TwistedConjSpace.ext <| by
    change conjHom U w 1 * x.toU * ((1 : conjInterOpenSubgroup U w) : U)⁻¹ = x.toU
    simp
  mul_smul u₁ u₂ x := TwistedConjSpace.ext <| by
    change conjHom U w (u₁ * u₂) * x.toU * ((u₁ * u₂ : conjInterOpenSubgroup U w) : U)⁻¹ =
      conjHom U w u₁ * (conjHom U w u₂ * x.toU * (u₂ : U)⁻¹) * (u₁ : U)⁻¹
    simp [map_mul, mul_assoc]

@[simp] theorem smul_toU [IsTopologicalGroup G] (u : conjInterOpenSubgroup U w)
    (x : TwistedConjSpace U w) :
    (u • x).toU = conjHom U w u * x.toU * (u : U)⁻¹ := rfl

instance [IsTopologicalGroup G] :
    ContinuousSMul (conjInterOpenSubgroup U w) (TwistedConjSpace U w) where
  continuous_smul := continuous_induced_rng.mpr <|
    (((continuous_conjHom U w).comp continuous_fst).mul
      ((equivU U w).continuous.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst).inv

end TwistedConjSpace
end TwistedConjSpace

/-! ### 2. Twisted Conjugation on `k[[U]]` and Cofinal Coset Partitions -/

section TwistedCompletedAndBridge

/-- Twisted conjugation action of `U_w` on the completed group algebra `k[[U]]`, given by
`(u, λ) ↦ of (w⁻¹ * u * w) * λ * of u⁻¹`. -/
@[expose] noncomputable def twistedCompletedConj (k : Type u) [CommRing k] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (U : OpenSubgroup G) (w : G)
    (u : conjInterOpenSubgroup U w) (lam : TauCeti.completedGroupAlgebra k U) :
    TauCeti.completedGroupAlgebra k U :=
  TauCeti.completedGroupAlgebra.of k U (conjHom U w u) * lam *
    TauCeti.completedGroupAlgebra.of k U (u : U)⁻¹

theorem twistedCompletedConj_eq_self_iff {k : Type u} [CommRing k] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (U : OpenSubgroup G) (w : G)
    (u : conjInterOpenSubgroup U w) (lam : TauCeti.completedGroupAlgebra k U) :
    twistedCompletedConj k U w u lam = lam ↔
      lam * TauCeti.completedGroupAlgebra.of k U u.1 =
        TauCeti.completedGroupAlgebra.of k U (conjHom U w u) * lam := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [twistedCompletedConj, mul_assoc, ← map_mul] using
      (congrArg (· * TauCeti.completedGroupAlgebra.of k U u.1) h).symm
  · unfold twistedCompletedConj
    rw [← h, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem mem_twistedCompletedSubmodule_iff_twistedCompletedConj {k : Type u} [CommRing k]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (U : OpenSubgroup G)
    (w : G) (lam : TauCeti.completedGroupAlgebra k U) :
    lam ∈ twistedCompletedSubmodule k U w ↔
      ∀ u : conjInterOpenSubgroup U w, twistedCompletedConj k U w u lam = lam := by
  rw [mem_twistedCompletedSubmodule_iff]
  exact forall_congr' fun u ↦ (twistedCompletedConj_eq_self_iff U w u lam).symm

@[simp] theorem twistedCompletedConj_of {k : Type u} [CommRing k] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (U : OpenSubgroup G) (w : G)
    (u : conjInterOpenSubgroup U w) (x : U) :
    twistedCompletedConj k U w u (TauCeti.completedGroupAlgebra.of k U x) =
      TauCeti.completedGroupAlgebra.of k U (conjHom U w u * x * (u : U)⁻¹) := by
  simp [twistedCompletedConj, map_mul]

section CosetPartitions
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def cosetFiber (U : OpenSubgroup G) (w : G) (N : OpenNormalSubgroup U)
    (q : U ⧸ N.toSubgroup) : Set (TwistedConjSpace U w) :=
  {x | (QuotientGroup.mk x.toU : U ⧸ N.toSubgroup) = q}

private theorem finite_quotient_openNormalSubgroup (U : OpenSubgroup G) [CompactSpace U]
    (N : OpenNormalSubgroup U) : Finite (U ⧸ N.toSubgroup) := by
  have : DiscreteTopology (U ⧸ N.toSubgroup) := QuotientGroup.discreteTopology_iff.mpr N.isOpen
  exact Set.finite_univ_iff.mp
    (isCompact_univ : IsCompact (Set.univ : Set (U ⧸ N.toSubgroup))).finite_of_discrete

private theorem cosetFiber_smul (U : OpenSubgroup G) (w : G) (N : OpenNormalSubgroup U)
    (u : conjInterOpenSubgroup U w) (q : U ⧸ N.toSubgroup) :
    u • cosetFiber U w N q =
      cosetFiber U w N ((QuotientGroup.mk (conjHom U w u) : U ⧸ N.toSubgroup) * q *
        (QuotientGroup.mk u.1 : U ⧸ N.toSubgroup)⁻¹) := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change (QuotientGroup.mk ((u⁻¹ • y).toU) : U ⧸ N.toSubgroup) = q ↔
    (QuotientGroup.mk y.toU : U ⧸ N.toSubgroup) = _
  rw [TwistedConjSpace.smul_toU]
  have hmk : (QuotientGroup.mk
      (conjHom U w u⁻¹ * y.toU * ((u⁻¹ : conjInterOpenSubgroup U w) : U)⁻¹) :
      U ⧸ N.toSubgroup) =
      (QuotientGroup.mk (conjHom U w u) : U ⧸ N.toSubgroup)⁻¹ *
        (QuotientGroup.mk y.toU : U ⧸ N.toSubgroup) *
        (QuotientGroup.mk u.1 : U ⧸ N.toSubgroup) := by
    change QuotientGroup.mk' N.toSubgroup _ = _; simp [map_mul, map_inv, mul_assoc]
  rw [hmk]
  exact ⟨fun h ↦ by rw [← h]; group, fun h ↦ by rw [h]; group⟩

/-- The `U_w`-stable clopen partition of `TwistedConjSpace U w` into cosets of an open normal
subgroup `N` of `U`. -/
noncomputable def cosetStableOpenPartition (U : OpenSubgroup G) [CompactSpace U] (w : G)
    (N : OpenNormalSubgroup U) :
    StableOpenPartition (conjInterOpenSubgroup U w) (TwistedConjSpace U w) :=
  have hfin : (Set.range (cosetFiber U w N)).Finite :=
    @Set.finite_range _ _ (cosetFiber U w N) (finite_quotient_openNormalSubgroup U N)
  { parts := hfin.toFinset
    isClopen_mem := fun P hP ↦ by
      obtain ⟨q, rfl⟩ := hfin.mem_toFinset.mp hP
      have : DiscreteTopology (U ⧸ N.toSubgroup) := QuotientGroup.discreteTopology_iff.mpr N.isOpen
      exact (isClopen_discrete {q}).preimage
        (continuous_quot_mk.comp (TwistedConjSpace.equivU U w).continuous)
    nonempty_mem := fun P hP ↦ by
      obtain ⟨q, rfl⟩ := hfin.mem_toFinset.mp hP
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨⟨x⟩, rfl⟩
    pairwiseDisjoint := fun P₁ hP₁ P₂ hP₂ hne ↦ by
      obtain ⟨q₁, rfl⟩ := hfin.mem_toFinset.mp (Finset.mem_coe.mp hP₁)
      obtain ⟨q₂, rfl⟩ := hfin.mem_toFinset.mp (Finset.mem_coe.mp hP₂)
      exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (congrArg _ (hx₁.symm.trans hx₂))
    iUnion_eq_univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop, hfin.mem_toFinset]
      exact ⟨cosetFiber U w N (QuotientGroup.mk x.toU), ⟨_, rfl⟩, rfl⟩
    smul_mem' := fun u P hP ↦ by
      obtain ⟨q, rfl⟩ := hfin.mem_toFinset.mp hP
      change u • cosetFiber U w N q ∈ hfin.toFinset
      rw [hfin.mem_toFinset, cosetFiber_smul]; exact ⟨_, rfl⟩ }

private theorem cosetFiber_mem (U : OpenSubgroup G) [CompactSpace U] (w : G)
    (N : OpenNormalSubgroup U) (q : U ⧸ N.toSubgroup) :
    cosetFiber U w N q ∈ cosetStableOpenPartition U w N := by
  have hfin : (Set.range (cosetFiber U w N)).Finite :=
    @Set.finite_range _ _ (cosetFiber U w N) (finite_quotient_openNormalSubgroup U N)
  exact hfin.mem_toFinset.mpr ⟨q, rfl⟩

/-- Canonical bijection between the cells of `cosetStableOpenPartition U w N` and
`U ⧸ N.toSubgroup`. -/
noncomputable def cosetPartitionEquivQuot (U : OpenSubgroup G) [CompactSpace U] (w : G)
    (N : OpenNormalSubgroup U) :
    (cosetStableOpenPartition U w N : Type v) ≃ (U ⧸ N.toSubgroup) :=
  (Equiv.ofBijective
    (fun q : U ⧸ N.toSubgroup ↦ (⟨cosetFiber U w N q, cosetFiber_mem U w N q⟩ :
      cosetStableOpenPartition U w N))
    ⟨fun q₁ q₂ h ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
      have hx₁ : (⟨x⟩ : TwistedConjSpace U w) ∈ cosetFiber U w N (QuotientGroup.mk x) := rfl
      have heq : cosetFiber U w N (QuotientGroup.mk x) = cosetFiber U w N q₂ :=
        congrArg Subtype.val h
      have hx₂ : (⟨x⟩ : TwistedConjSpace U w) ∈ cosetFiber U w N q₂ := heq ▸ hx₁
      exact hx₁.symm.trans hx₂,
    fun p ↦ by
      have hfin : (Set.range (cosetFiber U w N)).Finite :=
        @Set.finite_range _ _ (cosetFiber U w N) (finite_quotient_openNormalSubgroup U N)
      obtain ⟨q, hq⟩ := hfin.mem_toFinset.mp p.2
      exact ⟨q, Subtype.ext hq⟩⟩).symm

@[simp] theorem mem_cosetPartitionEquivQuot_symm_iff (U : OpenSubgroup G) [CompactSpace U]
    (w : G) (N : OpenNormalSubgroup U) (q : U ⧸ N.toSubgroup) (x : TwistedConjSpace U w) :
    x ∈ ((cosetPartitionEquivQuot U w N).symm q : Set (TwistedConjSpace U w)) ↔
      (QuotientGroup.mk x.toU : U ⧸ N.toSubgroup) = q :=
  Iff.rfl

@[simp] theorem cosetPartitionEquivQuot_proj (U : OpenSubgroup G) [CompactSpace U] (w : G)
    (N : OpenNormalSubgroup U) (x : TwistedConjSpace U w) :
    cosetPartitionEquivQuot U w N ((cosetStableOpenPartition U w N).proj x) =
      QuotientGroup.mk x.toU := by
  apply (cosetPartitionEquivQuot U w N).symm.injective
  rw [Equiv.symm_apply_apply]
  exact StableOpenPartition.proj_eq_iff.mpr rfl

theorem cosetPartitionEquivQuot_smul (U : OpenSubgroup G) [CompactSpace U] (w : G)
    (N : OpenNormalSubgroup U) (u : conjInterOpenSubgroup U w)
    (p : cosetStableOpenPartition U w N) :
    cosetPartitionEquivQuot U w N (u • p) =
      (QuotientGroup.mk (conjHom U w u) : U ⧸ N.toSubgroup) *
        cosetPartitionEquivQuot U w N p * (QuotientGroup.mk u.1 : U ⧸ N.toSubgroup)⁻¹ := by
  obtain ⟨q, rfl⟩ := (cosetPartitionEquivQuot U w N).symm.surjective p
  rw [Equiv.apply_symm_apply]
  apply (cosetPartitionEquivQuot U w N).symm.injective
  rw [Equiv.symm_apply_apply]
  exact Subtype.ext (cosetFiber_smul U w N u q)

theorem cosetStableOpenPartition_antitone (U : OpenSubgroup G) [CompactSpace U] (w : G)
    {N₁ N₂ : OpenNormalSubgroup U} (h : N₁ ≤ N₂) :
    cosetStableOpenPartition U w N₂ ≤ cosetStableOpenPartition U w N₁ := by
  intro P hP
  obtain ⟨q₁, hq₁⟩ := (cosetPartitionEquivQuot U w N₁).symm.surjective ⟨P, hP⟩
  refine ⟨cosetFiber U w N₂ (TauCeti.QuotientGroup.mapOfLE h q₁),
    cosetFiber_mem U w N₂ _, fun x hx ↦ ?_⟩
  have hx' : x ∈ ((cosetPartitionEquivQuot U w N₁).symm q₁ : Set (TwistedConjSpace U w)) := by
    rwa [hq₁]
  change (QuotientGroup.mk x.toU : U ⧸ N₂.toSubgroup) = TauCeti.QuotientGroup.mapOfLE h q₁
  rw [← (mem_cosetPartitionEquivQuot_symm_iff U w N₁ q₁ x).mp hx',
    TauCeti.QuotientGroup.mapOfLE_mk]

theorem cosetPartitionEquivQuot_ofLE (U : OpenSubgroup G) [CompactSpace U] (w : G)
    {N₁ N₂ : OpenNormalSubgroup U} (h : N₁ ≤ N₂) (p : cosetStableOpenPartition U w N₁) :
    cosetPartitionEquivQuot U w N₂
        (StableOpenPartition.ofLE (cosetStableOpenPartition_antitone U w h) p) =
      TauCeti.QuotientGroup.mapOfLE h (cosetPartitionEquivQuot U w N₁ p) := by
  obtain ⟨x, hx⟩ := (cosetStableOpenPartition U w N₁).nonempty_mem p.1 p.2
  rw [← StableOpenPartition.proj_eq_iff.mpr hx, StableOpenPartition.ofLE_proj,
    cosetPartitionEquivQuot_proj, cosetPartitionEquivQuot_proj, TauCeti.QuotientGroup.mapOfLE_mk]

private def rightMulStabilizerOpen (U : OpenSubgroup G) [CompactSpace U] (S : Set U)
    (hS : IsClopen S) : OpenSubgroup U where
  carrier := {v : U | ∀ x : U, x * v ∈ S ↔ x ∈ S}
  one_mem' x := by rw [mul_one]
  mul_mem' {v₁ v₂} hv₁ hv₂ x := by rw [← mul_assoc, hv₂ (x * v₁), hv₁ x]
  inv_mem' {v} hv x := by rw [← hv (x * v⁻¹), inv_mul_cancel_right]
  isOpen' := by
    have hM : IsOpen {p : U × U | p.2 * p.1 ∈ S} :=
      hS.isOpen.preimage (continuous_snd.mul continuous_fst)
    obtain ⟨u, _, hu, -, h1u, hSv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton : IsCompact ({(1 : U)} : Set U)) hS.isClosed.isCompact hM
      fun p hp ↦ by rw [Set.mem_prod, Set.mem_singleton_iff] at hp; simpa [hp.1] using hp.2
    refine Subgroup.isOpen_of_one_mem_interior
      { carrier := {v : U | ∀ x : U, x * v ∈ S ↔ x ∈ S}
        one_mem' := fun x ↦ by rw [mul_one]
        mul_mem' := fun {v₁ v₂} hv₁ hv₂ x ↦ by rw [← mul_assoc, hv₂ (x * v₁), hv₁ x]
        inv_mem' := fun {v} hv x ↦ by rw [← hv (x * v⁻¹), inv_mul_cancel_right] }
      (mem_interior.mpr ⟨u ∩ u⁻¹, fun v hv x ↦ ⟨fun hx ↦ ?_, fun hx ↦
        huv (Set.mk_mem_prod hv.1 (hSv hx))⟩, hu.inter hu.inv,
        ⟨h1u rfl, by simpa using h1u rfl⟩⟩)
    have h1 := huv (Set.mk_mem_prod (by simpa using hv.2 : v⁻¹ ∈ u) (hSv hx))
    dsimp at h1; rwa [mul_inv_cancel_right] at h1

/-- Cofinality of coset partitions: every `U_w`-stable clopen partition of `TwistedConjSpace U w`
is refined by `cosetStableOpenPartition U w N` for some open normal subgroup `N` of `U`. -/
theorem exists_openNormalSubgroup_refines (U : OpenSubgroup G) [CompactSpace U] (w : G)
    (Q : StableOpenPartition (conjInterOpenSubgroup U w) (TwistedConjSpace U w)) :
    ∃ N : OpenNormalSubgroup U, Q ≤ cosetStableOpenPartition U w N := by
  classical
  let H_q (q : Q) : OpenSubgroup U := rightMulStabilizerOpen U
    ((TwistedConjSpace.equivU U w).symm ⁻¹' (q : Set (TwistedConjSpace U w)))
    ((Q.isClopen_mem q.1 q.2).preimage (TwistedConjSpace.equivU U w).symm.continuous)
  let H : OpenSubgroup U := OpenSubgroup.iInfOfFinite H_q
  obtain ⟨N, hNH⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    ⟨H.isClosed, H.isOpen⟩ H.one_mem
  refine ⟨N, fun P hP ↦ ?_⟩
  obtain ⟨q, hq⟩ := (cosetPartitionEquivQuot U w N).symm.surjective ⟨P, hP⟩
  obtain ⟨x₀, hx₀⟩ := (cosetStableOpenPartition U w N).nonempty_mem P hP
  refine ⟨(Q.proj x₀).1, (Q.proj x₀).2, fun x hx ↦ ?_⟩
  have hmk : (QuotientGroup.mk x.toU : U ⧸ N.toSubgroup) = QuotientGroup.mk x₀.toU := by
    have hx' : x ∈ ((cosetPartitionEquivQuot U w N).symm q : Set (TwistedConjSpace U w)) := by
      rwa [hq]
    have hx₀' : x₀ ∈ ((cosetPartitionEquivQuot U w N).symm q : Set (TwistedConjSpace U w)) := by
      rwa [hq]
    exact hx'.trans hx₀'.symm
  have hn : x₀.toU⁻¹ * x.toU ∈ H := hNH (QuotientGroup.eq.mp hmk.symm)
  have hiff := OpenSubgroup.iInfOfFinite_le H_q (Q.proj x₀) hn x₀.toU
  rw [mul_inv_cancel_left] at hiff
  exact hiff.mpr (Q.mem_proj x₀)

end CosetPartitions

section CompletedGroupAlgebraIso
variable (k : Type u) [CommRing k] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

private noncomputable def quotMapToFinsupp (U : OpenSubgroup G) [CompactSpace U] (w : G)
    (N : OpenNormalSubgroup U) :
    MonoidAlgebra k (U ⧸ N.toSubgroup) ≃ₗ[k] (cosetStableOpenPartition U w N →₀ k) :=
  (MonoidAlgebra.coeffLinearEquiv k).trans (Finsupp.domLCongr (cosetPartitionEquivQuot U w N).symm)

private theorem quotMapToFinsupp_apply (U : OpenSubgroup G) [CompactSpace U] (w : G)
    (N : OpenNormalSubgroup U) (a : MonoidAlgebra k (U ⧸ N.toSubgroup))
    (p : cosetStableOpenPartition U w N) :
    quotMapToFinsupp k U w N a p = a.coeff (cosetPartitionEquivQuot U w N p) := by
  simp [quotMapToFinsupp]

private theorem quotMapToFinsupp_single (U : OpenSubgroup G) [CompactSpace U] (w : G)
    (N : OpenNormalSubgroup U) (q : U ⧸ N.toSubgroup) (c : k) :
    quotMapToFinsupp k U w N (MonoidAlgebra.single q c) =
      Finsupp.single ((cosetPartitionEquivQuot U w N).symm q) c := by
  classical
  ext p
  rw [quotMapToFinsupp_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases h : p = (cosetPartitionEquivQuot U w N).symm q
  · subst h; simp
  · have hne : cosetPartitionEquivQuot U w N p ≠ q :=
      fun e ↦ h (e ▸ (Equiv.symm_apply_apply _ _).symm)
    rw [ite_eq_right_iff.mpr fun e ↦ absurd e.symm hne,
      ite_eq_right_iff.mpr fun e ↦ absurd e.symm h]

private theorem stableOpenPartition_ofLE_trans
    {Γ Y : Type*} [Group Γ] [TopologicalSpace Y] [MulAction Γ Y]
    {R Q P : StableOpenPartition Γ Y} (h₁ : R ≤ Q) (h₂ : Q ≤ P) (p : P) :
    StableOpenPartition.ofLE h₁ (StableOpenPartition.ofLE h₂ p) =
      StableOpenPartition.ofLE (h₁.trans h₂) p := by
  obtain ⟨y, hy⟩ := P.nonempty_mem p.1 p.2
  rw [← StableOpenPartition.proj_eq_iff.mpr hy, StableOpenPartition.ofLE_proj,
    StableOpenPartition.ofLE_proj, StableOpenPartition.ofLE_proj]

private theorem completedToPermModule_refine_eq (U : OpenSubgroup G) [CompactSpace U] (w : G)
    (lam : TauCeti.completedGroupAlgebra k U)
    {R : StableOpenPartition (conjInterOpenSubgroup U w) (TwistedConjSpace U w)}
    {N₀ N' : OpenNormalSubgroup U} (hR₀ : R ≤ cosetStableOpenPartition U w N₀) (hN' : N' ≤ N₀) :
    Finsupp.mapDomain
        (StableOpenPartition.ofLE (hR₀.trans (cosetStableOpenPartition_antitone U w hN')))
        (quotMapToFinsupp k U w N' (TauCeti.completedGroupAlgebra.proj k U N' lam)) =
      Finsupp.mapDomain (StableOpenPartition.ofLE hR₀)
        (quotMapToFinsupp k U w N₀ (TauCeti.completedGroupAlgebra.proj k U N₀ lam)) := by
  rw [← TauCeti.completedGroupAlgebra.mapDomain_mapOfLE_proj hN' lam]
  set a := TauCeti.completedGroupAlgebra.proj k U N' lam
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ =>
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add, Finsupp.mapDomain_add,
      Finsupp.mapDomain_add, ha₁, ha₂]
  | single q c =>
    rw [MonoidAlgebra.mapDomain_single, quotMapToFinsupp_single, quotMapToFinsupp_single,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    congr 1
    rw [← stableOpenPartition_ofLE_trans hR₀ (cosetStableOpenPartition_antitone U w hN')]
    congr 1
    apply (cosetPartitionEquivQuot U w N₀).injective
    rw [Equiv.apply_symm_apply, cosetPartitionEquivQuot_ofLE, Equiv.apply_symm_apply]

private noncomputable def permModuleToCompleted (U : OpenSubgroup G) [CompactSpace U] (w : G) :
    PermModule k (conjInterOpenSubgroup U w) (TwistedConjSpace U w) →ₗ[k]
      TauCeti.completedGroupAlgebra k U where
  toFun y := TauCeti.completedGroupAlgebra.mk k U
    (fun N ↦ (quotMapToFinsupp k U w N).symm (y.proj (cosetStableOpenPartition U w N)))
    (fun N₁ N₂ h ↦ by
      apply (quotMapToFinsupp k U w N₂).injective
      rw [LinearEquiv.apply_symm_apply, ← y.compat (cosetStableOpenPartition_antitone U w h)]
      set a := (quotMapToFinsupp k U w N₁).symm (y.proj (cosetStableOpenPartition U w N₁))
      have ha : y.proj (cosetStableOpenPartition U w N₁) = quotMapToFinsupp k U w N₁ a :=
        ((quotMapToFinsupp k U w N₁).apply_symm_apply _).symm
      rw [ha]
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a₁ a₂ ha₁ ha₂ =>
        rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, ha₁, ha₂]
      | single q c =>
        rw [MonoidAlgebra.mapDomain_single, quotMapToFinsupp_single, quotMapToFinsupp_single,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        congr 1
        apply (cosetPartitionEquivQuot U w N₂).injective
        rw [Equiv.apply_symm_apply, cosetPartitionEquivQuot_ofLE, Equiv.apply_symm_apply])
  map_add' _ _ := TauCeti.completedGroupAlgebra.ext fun _ ↦ by
    simp only [map_add, TauCeti.completedGroupAlgebra.proj_mk, DiscreteProjLimit.proj_add]
  map_smul' _ _ := TauCeti.completedGroupAlgebra.ext fun _ ↦ by
    simp only [RingHom.id_apply, map_smul, TauCeti.completedGroupAlgebra.proj_mk,
      DiscreteProjLimit.proj_smul]

private noncomputable def completedToPermModule (U : OpenSubgroup G) [CompactSpace U] (w : G) :
    TauCeti.completedGroupAlgebra k U →ₗ[k]
      PermModule k (conjInterOpenSubgroup U w) (TwistedConjSpace U w) where
  toFun lam :=
    { toFun := fun Q ↦
        let N := (exists_openNormalSubgroup_refines U w Q).choose
        let hQN := (exists_openNormalSubgroup_refines U w Q).choose_spec
        Finsupp.mapDomain (StableOpenPartition.ofLE hQN)
          (quotMapToFinsupp k U w N (TauCeti.completedGroupAlgebra.proj k U N lam))
      compat' := fun P Q hPQ ↦ by
        let NP := (exists_openNormalSubgroup_refines U w P).choose
        let hNP := (exists_openNormalSubgroup_refines U w P).choose_spec
        let NQ := (exists_openNormalSubgroup_refines U w Q).choose
        let hNQ := (exists_openNormalSubgroup_refines U w Q).choose_spec
        let N : OpenNormalSubgroup U := NP ⊓ NQ
        have hP_ref := completedToPermModule_refine_eq k U w lam hNP (inf_le_left : N ≤ NP)
        have hQ_ref := completedToPermModule_refine_eq k U w lam hNQ (inf_le_right : N ≤ NQ)
        dsimp only
        rw [← hP_ref, ← hQ_ref, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
        congr 1; funext p
        exact stableOpenPartition_ofLE_trans hPQ
          (hNQ.trans (cosetStableOpenPartition_antitone U w (inf_le_right : N ≤ NQ))) p }
  map_add' lam₁ lam₂ := DiscreteProjLimit.ext fun Q ↦ by
    change Finsupp.mapDomain _ (quotMapToFinsupp k U w _
        (TauCeti.completedGroupAlgebra.proj k U _ (lam₁ + lam₂))) =
      Finsupp.mapDomain _
          (quotMapToFinsupp k U w _ (TauCeti.completedGroupAlgebra.proj k U _ lam₁)) +
        Finsupp.mapDomain _
          (quotMapToFinsupp k U w _ (TauCeti.completedGroupAlgebra.proj k U _ lam₂))
    rw [map_add, map_add, Finsupp.mapDomain_add]
  map_smul' c lam := DiscreteProjLimit.ext fun Q ↦ by
    change Finsupp.mapDomain _ (quotMapToFinsupp k U w _
        (TauCeti.completedGroupAlgebra.proj k U _ (c • lam))) =
      c • Finsupp.mapDomain _
        (quotMapToFinsupp k U w _ (TauCeti.completedGroupAlgebra.proj k U _ lam))
    rw [map_smul, map_smul, Finsupp.mapDomain_smul]

private theorem completedToPermModule_proj_of_le (U : OpenSubgroup G) [CompactSpace U] (w : G)
    (lam : TauCeti.completedGroupAlgebra k U)
    (Q : StableOpenPartition (conjInterOpenSubgroup U w) (TwistedConjSpace U w))
    {N : OpenNormalSubgroup U} (hQN : Q ≤ cosetStableOpenPartition U w N) :
    (completedToPermModule k U w lam).proj Q =
      Finsupp.mapDomain (StableOpenPartition.ofLE hQN)
        (quotMapToFinsupp k U w N (TauCeti.completedGroupAlgebra.proj k U N lam)) := by
  let N₀ := (exists_openNormalSubgroup_refines U w Q).choose
  let hQN₀ := (exists_openNormalSubgroup_refines U w Q).choose_spec
  let M : OpenNormalSubgroup U := N₀ ⊓ N
  have h1 := completedToPermModule_refine_eq k U w lam hQN₀ (inf_le_left : M ≤ N₀)
  have h2 := completedToPermModule_refine_eq k U w lam hQN (inf_le_right : M ≤ N)
  change Finsupp.mapDomain (StableOpenPartition.ofLE hQN₀) _ = _
  rw [← h1, ← h2]

private theorem completedToPermModule_smul (U : OpenSubgroup G) [CompactSpace U] (w : G)
    (u : conjInterOpenSubgroup U w) (lam : TauCeti.completedGroupAlgebra k U) :
    completedToPermModule k U w (twistedCompletedConj k U w u lam) =
      u • completedToPermModule k U w lam := by
  refine DiscreteProjLimit.ext fun Q ↦ ?_
  obtain ⟨N, hQN⟩ := exists_openNormalSubgroup_refines U w Q
  rw [PermModule.proj_groupSMul, completedToPermModule_proj_of_le k U w _ Q hQN,
    completedToPermModule_proj_of_le k U w lam Q hQN]
  have hproj : TauCeti.completedGroupAlgebra.proj k U N (twistedCompletedConj k U w u lam) =
      MonoidAlgebra.single (QuotientGroup.mk (conjHom U w u) : U ⧸ N.toSubgroup) 1 *
        TauCeti.completedGroupAlgebra.proj k U N lam *
        MonoidAlgebra.single (QuotientGroup.mk (u : U)⁻¹ : U ⧸ N.toSubgroup) 1 := by
    simp [twistedCompletedConj, TauCeti.completedGroupAlgebra.proj_of]
  rw [hproj]
  set a := TauCeti.completedGroupAlgebra.proj k U N lam
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ =>
    rw [mul_add, add_mul, map_add, Finsupp.mapDomain_add, map_add, Finsupp.mapDomain_add,
      Finsupp.mapDomain_add, ha₁, ha₂]
  | single q c =>
    have hmul : MonoidAlgebra.single (QuotientGroup.mk (conjHom U w u) : U ⧸ N.toSubgroup) (1 : k) *
        MonoidAlgebra.single q c *
        MonoidAlgebra.single (QuotientGroup.mk (u : U)⁻¹ : U ⧸ N.toSubgroup) 1 =
        MonoidAlgebra.single ((QuotientGroup.mk (conjHom U w u) : U ⧸ N.toSubgroup) * q *
          (QuotientGroup.mk (u : U) : U ⧸ N.toSubgroup)⁻¹) c := by
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one]; rfl
    rw [hmul, quotMapToFinsupp_single, quotMapToFinsupp_single, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    congr 1
    have hsm : (cosetPartitionEquivQuot U w N).symm
        ((QuotientGroup.mk (conjHom U w u) : U ⧸ N.toSubgroup) * q *
          (QuotientGroup.mk (u : U) : U ⧸ N.toSubgroup)⁻¹) =
        u • (cosetPartitionEquivQuot U w N).symm q := by
      apply (cosetPartitionEquivQuot U w N).injective
      rw [Equiv.apply_symm_apply, cosetPartitionEquivQuot_smul, Equiv.apply_symm_apply]
    rw [hsm, StableOpenPartition.ofLE_smul]

/-- Linear equivalence `k[[U]] ≃ₗ[k] PermModule k U_w (TwistedConjSpace U w)` without topological
assumptions on `k`. -/
noncomputable def completedGroupAlgebraLinearEquivPermModule (U : OpenSubgroup G)
    [CompactSpace U] (w : G) :
    TauCeti.completedGroupAlgebra k U ≃ₗ[k]
      PermModule k (conjInterOpenSubgroup U w) (TwistedConjSpace U w) where
  __ := completedToPermModule k U w
  invFun := permModuleToCompleted k U w
  left_inv lam := TauCeti.completedGroupAlgebra.ext fun N ↦ by
    change TauCeti.completedGroupAlgebra.proj k U N
        (permModuleToCompleted k U w (completedToPermModule k U w lam)) = _
    dsimp only [permModuleToCompleted, LinearMap.coe_mk, AddHom.coe_mk]
    rw [TauCeti.completedGroupAlgebra.proj_mk,
      completedToPermModule_proj_of_le k U w lam _ le_rfl]
    have hrid : StableOpenPartition.ofLE (le_rfl : cosetStableOpenPartition U w N ≤
        cosetStableOpenPartition U w N) = id := by
      ext q; obtain ⟨x, hx⟩ := (cosetStableOpenPartition U w N).nonempty_mem q.1 q.2
      rw [← StableOpenPartition.proj_eq_iff.mpr hx, StableOpenPartition.ofLE_proj, id_eq]
    rw [hrid, Finsupp.mapDomain_id, LinearEquiv.symm_apply_apply]
  right_inv y := DiscreteProjLimit.ext fun Q ↦ by
    obtain ⟨N, hQN⟩ := exists_openNormalSubgroup_refines U w Q
    change (completedToPermModule k U w (permModuleToCompleted k U w y)).proj Q = y.proj Q
    rw [completedToPermModule_proj_of_le k U w _ Q hQN]
    dsimp only [permModuleToCompleted, LinearMap.coe_mk, AddHom.coe_mk]
    rw [TauCeti.completedGroupAlgebra.proj_mk, LinearEquiv.apply_symm_apply]
    exact y.compat hQN

theorem completedGroupAlgebraLinearEquivPermModule_smul (U : OpenSubgroup G) [CompactSpace U]
    (w : G) (u : conjInterOpenSubgroup U w) (lam : TauCeti.completedGroupAlgebra k U) :
    completedGroupAlgebraLinearEquivPermModule k U w (twistedCompletedConj k U w u lam) =
      u • completedGroupAlgebraLinearEquivPermModule k U w lam :=
  completedToPermModule_smul k U w u lam

theorem completedGroupAlgebraLinearEquivPermModule_of (U : OpenSubgroup G) [CompactSpace U]
    (w : G) (x : U) :
    completedGroupAlgebraLinearEquivPermModule k U w (TauCeti.completedGroupAlgebra.of k U x) =
      permModuleDiscreteMap k (conjInterOpenSubgroup U w) (TwistedConjSpace U w)
        (Finsupp.single ⟨x⟩ 1) := by
  refine DiscreteProjLimit.ext fun Q ↦ ?_
  obtain ⟨N, hQN⟩ := exists_openNormalSubgroup_refines U w Q
  change (completedToPermModule k U w (TauCeti.completedGroupAlgebra.of k U x)).proj Q = _
  rw [completedToPermModule_proj_of_le k U w _ Q hQN, TauCeti.completedGroupAlgebra.proj_of,
    quotMapToFinsupp_single, Finsupp.mapDomain_single, proj_permModuleDiscreteMap,
    Finsupp.mapDomain_single, ← cosetPartitionEquivQuot_proj U w N ⟨x⟩, Equiv.symm_apply_apply,
    StableOpenPartition.ofLE_proj]

/-- Topological `k`-linear `U_w`-equivariant isomorphism
`k[[U]] ≃L[k] PermModule k U_w (TwistedConjSpace U w)` when `k` carries the discrete topology. -/
noncomputable def completedGroupAlgebraEquivPermModule [TopologicalSpace k] [DiscreteTopology k]
    (U : OpenSubgroup G) [CompactSpace U] (w : G) :
    TauCeti.completedGroupAlgebra k U ≃L[k]
      PermModule k (conjInterOpenSubgroup U w) (TwistedConjSpace U w) where
  __ := completedGroupAlgebraLinearEquivPermModule k U w
  continuous_toFun := by
    refine DiscreteProjLimit.continuous_iff.mpr fun Q ↦ ?_
    obtain ⟨N, hQN⟩ := exists_openNormalSubgroup_refines U w Q
    have hfin : Finite (U ⧸ N.toSubgroup) := finite_quotient_openNormalSubgroup U N
    have hdisc : DiscreteTopology (U ⧸ N.toSubgroup → k) := inferInstance
    have hloc : IsLocallyConstant fun lam : TauCeti.completedGroupAlgebra k U ↦
        fun q : U ⧸ N.toSubgroup ↦ (TauCeti.completedGroupAlgebra.proj k U N lam).coeff q :=
      (IsLocallyConstant.iff_continuous _).mpr
        (continuous_pi fun q ↦ TauCeti.completedGroupAlgebra.continuous_coeff_proj k U N q)
    let g : (U ⧸ N.toSubgroup → k) → (Q →₀ k) := fun f ↦
      Finsupp.mapDomain (StableOpenPartition.ofLE hQN)
        (quotMapToFinsupp k U w N ((MonoidAlgebra.coeffLinearEquiv k).symm
          (Finsupp.equivFunOnFinite.symm f)))
    have heq : (fun lam : TauCeti.completedGroupAlgebra k U ↦
        (completedGroupAlgebraLinearEquivPermModule k U w lam).proj Q) =
        g ∘ (fun lam q ↦ (TauCeti.completedGroupAlgebra.proj k U N lam).coeff q) := by
      ext lam p
      change ((completedToPermModule k U w lam).proj Q) p = _
      rw [completedToPermModule_proj_of_le k U w lam Q hQN]
      refine congrArg (fun x ↦ Finsupp.mapDomain (StableOpenPartition.ofLE hQN)
        (quotMapToFinsupp k U w N x) p) ?_
      apply (MonoidAlgebra.coeffLinearEquiv k).injective
      rw [LinearEquiv.apply_symm_apply]; ext q; rfl
    change IsLocallyConstant (fun lam ↦
      (completedGroupAlgebraLinearEquivPermModule k U w lam).proj Q)
    rw [heq]; exact hloc.comp g
  continuous_invFun := by
    refine TauCeti.completedGroupAlgebra.continuous_iff.mpr fun N q ↦ ?_
    have hloc := DiscreteProjLimit.isLocallyConstant_proj (R := k)
      (D := fun Q : StableOpenPartition (conjInterOpenSubgroup U w) (TwistedConjSpace U w) ↦
        (Q : Type v)) (t := fun _ _ h ↦ Finsupp.lmapDomain k k (StableOpenPartition.ofLE h))
      (cosetStableOpenPartition U w N)
    let p₀ : cosetStableOpenPartition U w N := (cosetPartitionEquivQuot U w N).symm q
    have heq : (fun y : PermModule k (conjInterOpenSubgroup U w) (TwistedConjSpace U w) ↦
        (TauCeti.completedGroupAlgebra.proj k U N
          ((completedGroupAlgebraLinearEquivPermModule k U w).symm y)).coeff q) =
        (fun f : cosetStableOpenPartition U w N →₀ k ↦ f p₀) ∘
          (fun y ↦ y.proj (cosetStableOpenPartition U w N)) := by
      ext y
      change (TauCeti.completedGroupAlgebra.proj k U N (permModuleToCompleted k U w y)).coeff q =
        (y.proj (cosetStableOpenPartition U w N)) p₀
      have hproj : TauCeti.completedGroupAlgebra.proj k U N (permModuleToCompleted k U w y) =
          (quotMapToFinsupp k U w N).symm (y.proj (cosetStableOpenPartition U w N)) :=
        TauCeti.completedGroupAlgebra.proj_mk k U _ _ N
      rw [hproj]
      set f := y.proj (cosetStableOpenPartition U w N)
      have hf : f = quotMapToFinsupp k U w N ((quotMapToFinsupp k U w N).symm f) :=
        (LinearEquiv.apply_symm_apply _ f).symm
      conv_rhs => rw [hf, quotMapToFinsupp_apply]
      simp [p₀]
    change Continuous (fun y ↦ (TauCeti.completedGroupAlgebra.proj k U N
      ((completedGroupAlgebraLinearEquivPermModule k U w).symm y)).coeff q)
    rw [heq]; exact (hloc.comp _).continuous

@[simp] theorem completedGroupAlgebraEquivPermModule_apply [TopologicalSpace k]
    [DiscreteTopology k] (U : OpenSubgroup G) [CompactSpace U] (w : G)
    (lam : TauCeti.completedGroupAlgebra k U) :
    completedGroupAlgebraEquivPermModule k U w lam =
      completedGroupAlgebraLinearEquivPermModule k U w lam := by rfl

/-- Linear equivalence `k[[U]]_w ≃ₗ[k] PermModuleInvariants k U_w (TwistedConjSpace U w)`. -/
noncomputable def twistedCompletedSubmoduleEquivPermModuleInvariantsLin (U : OpenSubgroup G)
    [CompactSpace U] (w : G) :
    twistedCompletedSubmodule k U w ≃ₗ[k]
      PermModuleInvariants k (conjInterOpenSubgroup U w) (TwistedConjSpace U w) where
  toFun lam := ⟨completedGroupAlgebraLinearEquivPermModule k U w lam.1, fun u ↦ by
    rw [← completedGroupAlgebraLinearEquivPermModule_smul,
      (mem_twistedCompletedSubmodule_iff_twistedCompletedConj U w lam.1).mp lam.2 u]⟩
  invFun y := ⟨(completedGroupAlgebraLinearEquivPermModule k U w).symm y.1,
    (mem_twistedCompletedSubmodule_iff_twistedCompletedConj U w _).mpr fun u ↦ by
      apply (completedGroupAlgebraLinearEquivPermModule k U w).injective
      rw [completedGroupAlgebraLinearEquivPermModule_smul, LinearEquiv.apply_symm_apply, y.2 u]⟩
  left_inv _ := Subtype.ext ((completedGroupAlgebraLinearEquivPermModule k U w).symm_apply_apply _)
  right_inv _ := Subtype.ext ((completedGroupAlgebraLinearEquivPermModule k U w).apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Topological `k`-linear isomorphism
`k[[U]]_w ≃L[k] PermModuleInvariants k U_w (TwistedConjSpace U w)`. -/
noncomputable def twistedCompletedSubmoduleEquivPermModuleInvariants [TopologicalSpace k]
    [DiscreteTopology k] (U : OpenSubgroup G) [CompactSpace U] (w : G) :
    twistedCompletedSubmodule k U w ≃L[k]
      PermModuleInvariants k (conjInterOpenSubgroup U w) (TwistedConjSpace U w) where
  __ := twistedCompletedSubmoduleEquivPermModuleInvariantsLin k U w
  continuous_toFun :=
    ((completedGroupAlgebraEquivPermModule k U w).continuous.comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((completedGroupAlgebraEquivPermModule k U w).symm.continuous.comp
      continuous_subtype_val).subtype_mk _

/-- Orbit-sum map `k[U_w \ Δ_{U_w}(U)] →ₗ[k] k[[U]]_w`. -/
noncomputable def twistedOrbitSum (U : OpenSubgroup G) [CompactSpace U] (w : G) :
    (OrbitQuotient (conjInterOpenSubgroup U w)
        (finiteOrbitSet (conjInterOpenSubgroup U w) (TwistedConjSpace U w)) →₀ k) →ₗ[k]
      twistedCompletedSubmodule k U w :=
  (twistedCompletedSubmoduleEquivPermModuleInvariantsLin k U w).symm.toLinearMap.comp
    (orbitSumMap k (conjInterOpenSubgroup U w) (TwistedConjSpace U w))

theorem twistedOrbitSum_single_of_mem_finiteOrbitSet (U : OpenSubgroup G) [CompactSpace U]
    (w : G) (x : finiteOrbitSet (conjInterOpenSubgroup U w) (TwistedConjSpace U w))
    (htriv : ∀ u : conjInterOpenSubgroup U w, u • x = x) :
    (twistedOrbitSum k U w (Finsupp.single ⟦x⟧ 1)).1 =
      TauCeti.completedGroupAlgebra.of k U x.1.toU := by
  classical
  apply (completedGroupAlgebraLinearEquivPermModule k U w).injective
  rw [completedGroupAlgebraLinearEquivPermModule_of]
  change (twistedCompletedSubmoduleEquivPermModuleInvariantsLin k U w
      (twistedOrbitSum k U w (Finsupp.single ⟦x⟧ 1))).1 = _
  dsimp only [twistedOrbitSum, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.apply_symm_apply]
  refine DiscreteProjLimit.ext fun Q ↦ ?_
  rw [proj_orbitSumMap, proj_permModuleDiscreteMap, Finsupp.linearCombination_single, one_smul,
    Finsupp.mapDomain_single]
  have horb : orbitElementSum (R := k) (⟦x⟧ : OrbitQuotient (conjInterOpenSubgroup U w)
      (finiteOrbitSet (conjInterOpenSubgroup U w) (TwistedConjSpace U w)))
      (finiteOrbitSet_orbit_finite _) = Finsupp.single x 1 := by
    ext y
    rw [orbitElementSum_apply, Finsupp.single_apply, MulAction.orbitRel.Quotient.mem_orbit,
      Quotient.eq]
    have hmem : (∃ u : conjInterOpenSubgroup U w, u • x = y) ↔ x = y :=
      ⟨fun ⟨u, hu⟩ ↦ by rw [← hu, htriv u], fun h ↦ ⟨1, by rw [h, one_smul]⟩⟩
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (hmem.mp h1))
    · exact False.elim (h1 (hmem.mpr h2))
    · rfl
  rw [horb, Finsupp.mapDomain_single]

/-- Density of finite-orbit sums in `k[[U]]_w` for pro-`p` `U` in characteristic `p`. -/
theorem denseRange_twistedOrbitSum [TopologicalSpace k] [DiscreteTopology k]
    {p : ℕ} [Fact p.Prime] [CharP k p] [T2Space G] [TotallyDisconnectedSpace G]
    (U : OpenSubgroup G) [CompactSpace U] (hUpro : TauCeti.IsProP p U) (w : G) :
    DenseRange (twistedOrbitSum k U w) := by
  have : CompactSpace (conjInterOpenSubgroup U w) :=
    isCompact_iff_compactSpace.mp (conjInterOpenSubgroup U w).isClosed.isCompact
  have hUw_pro : TauCeti.IsProP p (conjInterOpenSubgroup U w) :=
    TauCeti.IsProP.subgroup hUpro (conjInterOpenSubgroup U w).toSubgroup
  have hdense := denseRange_orbitSumMap (R := k) (Γ := conjInterOpenSubgroup U w)
    (Y := TwistedConjSpace U w) hUw_pro
  have heq : ⇑(twistedOrbitSum k U w) =
      ⇑(twistedCompletedSubmoduleEquivPermModuleInvariants k U w).symm ∘
        ⇑(orbitSumMap k (conjInterOpenSubgroup U w) (TwistedConjSpace U w)) := rfl
  rw [heq]
  exact (twistedCompletedSubmoduleEquivPermModuleInvariants k U w).symm.surjective.denseRange.comp
    hdense (twistedCompletedSubmoduleEquivPermModuleInvariants k U w).symm.continuous

end CompletedGroupAlgebraIso
end TwistedCompletedAndBridge

/-! ### 3. Open Centralizers, Finite Twisted Orbits, and `k[[U]]_w` (`prop-Ard2`) -/

section OpenCentralizersAndPropArd2

/-- Hypothesis that `G` has no proper open centralizers: every element with open centralizer lies
in `Subgroup.center G`. -/
@[expose] def HasNoProperOpenCentralizers (G : Type v) [Group G] [TopologicalSpace G] : Prop :=
  ∀ g : G, IsOpen (Subgroup.centralizer ({g} : Set G) : Set G) → g ∈ Subgroup.center G

@[simp] theorem hasNoProperOpenCentralizers_iff {G : Type v} [Group G] [TopologicalSpace G] :
    HasNoProperOpenCentralizers G ↔
      ∀ g : G, IsOpen (Subgroup.centralizer ({g} : Set G) : Set G) → g ∈ Subgroup.center G :=
  Iff.rfl

section CentralizerAndDelta
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Characterization of finite `U_w`-orbits on `U` via openness of `C_G(w x)`. -/
theorem finite_twistedOrbit_iff_isOpen_centralizer [T2Space G]
    (U : OpenSubgroup G) [CompactSpace U] (w : G) (x : U) :
    (MulAction.orbit (conjInterOpenSubgroup U w) (⟨x⟩ : TwistedConjSpace U w)).Finite ↔
      IsOpen (Subgroup.centralizer ({w * (x : G)} : Set G) : Set G) := by
  let Γ := conjInterOpenSubgroup U w
  let S := MulAction.stabilizer Γ (⟨x⟩ : TwistedConjSpace U w)
  have : CompactSpace Γ :=
    isCompact_iff_compactSpace.mp (conjInterOpenSubgroup U w).isClosed.isCompact
  have hS_closed : IsClosed (S : Set Γ) := isClosed_singleton.preimage
    (continuous_id.smul (continuous_const : Continuous fun _ : Γ ↦ (⟨x⟩ : TwistedConjSpace U w)))
  have hS_eq : ∀ u : Γ, u ∈ S ↔ ((u : U) : G) ∈ Subgroup.centralizer ({w * (x : G)} : Set G) := by
    intro u
    rw [MulAction.mem_stabilizer_iff, TwistedConjSpace.ext_iff, TwistedConjSpace.smul_toU,
      Subtype.ext_iff, Subgroup.mem_centralizer_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
    change w⁻¹ * ((u : U) : G) * w * (x : G) * ((u : U) : G)⁻¹ = (x : G) ↔
      (w * (x : G)) * ((u : U) : G) = ((u : U) : G) * (w * (x : G))
    exact ⟨fun h ↦ by simpa [mul_assoc] using (congrArg (w * · * ((u : U) : G)) h).symm,
      fun h ↦ by simpa [mul_assoc] using (congrArg (w⁻¹ * · * ((u : U) : G)⁻¹) h).symm⟩
  let ι : Γ →* G := U.toSubgroup.subtype.comp (conjInterOpenSubgroup U w).toSubgroup.subtype
  have hι_open : IsOpenMap ι := U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.comp
    (conjInterOpenSubgroup U w).isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  constructor
  · intro hfin
    have hfin_orb : Finite (MulAction.orbit Γ (⟨x⟩ : TwistedConjSpace U w)) := hfin.to_subtype
    have : Finite (Γ ⧸ S) :=
      Finite.of_equiv (↥(MulAction.orbit Γ (⟨x⟩ : TwistedConjSpace U w)))
        (MulAction.orbitEquivQuotientStabilizer Γ (⟨x⟩ : TwistedConjSpace U w))
    have : S.FiniteIndex := S.finiteIndex_of_finite_quotient
    have hinf_eq : ((Subgroup.centralizer ({w * (x : G)} : Set G) ⊓ ι.range : Subgroup G) :
        Set G) = ι '' (S : Set Γ) := by
      ext g
      simp only [Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, MonoidHom.mem_range,
        Set.mem_image]
      exact ⟨fun ⟨hg, u, hu_eq⟩ ↦ ⟨u, (hS_eq u).mpr (by subst hu_eq; exact hg), hu_eq⟩,
        fun ⟨u, hu, hu_eq⟩ ↦ ⟨by subst hu_eq; exact (hS_eq u).mp hu, u, hu_eq⟩⟩
    exact Subgroup.isOpen_mono inf_le_left <| by
      rw [hinf_eq]; exact hι_open _ (S.isOpen_of_isClosed_of_finiteIndex hS_closed)
  · intro hopen
    have hS_open : IsOpen (S : Set Γ) := by
      have hpre : (S : Set Γ) = ι ⁻¹' (Subgroup.centralizer ({w * (x : G)} : Set G) : Set G) := by
        ext u; exact hS_eq u
      rw [hpre]; exact hopen.preimage (continuous_subtype_val.comp continuous_subtype_val)
    have : DiscreteTopology (Γ ⧸ S) := QuotientGroup.discreteTopology_iff.mpr hS_open
    have : Finite (Γ ⧸ S) := Set.finite_univ_iff.mp
      (isCompact_univ : IsCompact (Set.univ : Set (Γ ⧸ S))).finite_of_discrete
    have : Finite (MulAction.orbit Γ (⟨x⟩ : TwistedConjSpace U w)) :=
      Finite.of_equiv (Γ ⧸ S)
        (MulAction.orbitEquivQuotientStabilizer Γ (⟨x⟩ : TwistedConjSpace U w)).symm
    exact Set.toFinite _

/-- Identification `Z(U) = Z(G) ∩ U` for any open subgroup `U` when `G` has no proper open
centralizers. -/
theorem center_openSubgroup_eq_comap (hcent : HasNoProperOpenCentralizers G)
    (U : OpenSubgroup G) :
    Subgroup.center U = (Subgroup.center G).comap U.toSubgroup.subtype := by
  ext x
  rw [Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  refine ⟨fun hx g ↦ ?_, fun hx u ↦ Subtype.ext (hx u.1)⟩
  have hinf_eq : ((Subgroup.centralizer ({(x : G)} : Set G) ⊓ U.toSubgroup : Subgroup G) :
      Set G) = (U : Set G) := Set.inter_eq_right.mpr fun u hu ↦ by
    change u ∈ Subgroup.centralizer ({(x : G)} : Set G)
    rw [Subgroup.mem_centralizer_iff]
    intro _ hg; rw [Set.mem_singleton_iff.mp hg]
    exact (congrArg Subtype.val (hx ⟨u, hu⟩)).symm
  exact Subgroup.mem_center_iff.mp
    (hcent (x : G) (Subgroup.isOpen_mono inf_le_left (by rw [hinf_eq]; exact U.isOpen))) g

/-- Characterization of finite-orbit points `Δ_{U_w}(U)` when `G` has no proper open
centralizers. -/
theorem mem_finiteOrbitPoints_twisted_iff [T2Space G] (hcent : HasNoProperOpenCentralizers G)
    (U : OpenSubgroup G) [CompactSpace U] (w : G) (x : TwistedConjSpace U w) :
    x ∈ finiteOrbitPoints (conjInterOpenSubgroup U w) (TwistedConjSpace U w) ↔
      w * (x.toU : G) ∈ Subgroup.center G := by
  change (MulAction.orbit (conjInterOpenSubgroup U w) x).Finite ↔ _
  rw [show x = ⟨x.toU⟩ from rfl, finite_twistedOrbit_iff_isOpen_centralizer U w x.toU]
  refine ⟨fun hopen ↦ hcent _ hopen, fun hmem ↦ ?_⟩
  have htop : Subgroup.centralizer ({w * (x.toU : G)} : Set G) = ⊤ := eq_top_iff.mpr fun g _ ↦
    Subgroup.mem_centralizer_iff.mpr fun _ hg ↦
      (Set.mem_singleton_iff.mp hg ▸ (Subgroup.mem_center_iff.mp hmem g).symm)
  rw [htop]; exact isOpen_univ

/-- Computation of `Δ_{U_w}(U)` in the central case `w ∈ Z(G)`. -/
theorem finiteOrbitPoints_twisted_eq_center [T2Space G] (hcent : HasNoProperOpenCentralizers G)
    (U : OpenSubgroup G) [CompactSpace U] {w : G} (hw : w ∈ Subgroup.center G) :
    finiteOrbitPoints (conjInterOpenSubgroup U w) (TwistedConjSpace U w) =
      {x : TwistedConjSpace U w | (x.toU : G) ∈ Subgroup.center G} := by
  ext x
  rw [mem_finiteOrbitPoints_twisted_iff hcent U w x]
  exact ⟨fun hwx ↦ by simpa using (Subgroup.center G).mul_mem ((Subgroup.center G).inv_mem hw) hwx,
    fun hx ↦ (Subgroup.center G).mul_mem hw hx⟩

/-- Vanishing of `Δ_{U_w}(U)` when `w ∉ Z(G) * U`. -/
theorem finiteOrbitPoints_twisted_eq_empty [T2Space G] (hcent : HasNoProperOpenCentralizers G)
    (U : OpenSubgroup G) [CompactSpace U] {w : G}
    (hw : w ∉ (Subgroup.center G : Set G) * (U : Set G)) :
    finiteOrbitPoints (conjInterOpenSubgroup U w) (TwistedConjSpace U w) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_finiteOrbitPoints_twisted_iff hcent U w x] at hx
  exact hw ⟨w * (x.toU : G), hx, (x.toU : G)⁻¹, U.inv_mem x.toU.2, by simp [mul_assoc]⟩

omit [IsTopologicalGroup G] in
/-- Construction of a double-coset transversal `W` for `U` in `G` extending a coset transversal
`Z_rep ⊆ Z(G)` for `Z(G) ∩ U` in `Z(G)`. -/
theorem exists_doubleCosetTransversal_center (U : OpenSubgroup G) :
    ∃ (Z_rep W : Set G),
      Z_rep ⊆ (Subgroup.center G : Set G) ∧ Z_rep ⊆ W ∧ IsDoubleCosetTransversal U.toSubgroup W ∧
      (∀ w ∈ W, w ∈ (Subgroup.center G : Set G) * (U : Set G) ↔ w ∈ Z_rep) ∧
      (∀ z : Subgroup.center G, ∃! z' : Z_rep,
        (z : G) ∈ (U : Set G) * ({(z' : G)} : Set G) * (U : Set G)) := by
  let Z := Subgroup.center G
  let UZ : Subgroup Z := U.toSubgroup.comap Z.subtype
  let Z_rep : Set G := Subtype.val '' Set.range (Quotient.out : Z ⧸ UZ → Z)
  have hZ_sub : Z_rep ⊆ (Z : Set G) := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hZ_uniq : ∀ g ∈ (Z : Set G) * (U : Set G),
      ∃! z' : Z_rep, g ∈ (U : Set G) * ({(z' : G)} : Set G) * (U : Set G) := by
    rintro g ⟨zg, hzg, ug, hug, rfl⟩
    let q0 : Z ⧸ UZ := QuotientGroup.mk ⟨zg, hzg⟩
    have hq0_rel : q0.out⁻¹ * ⟨zg, hzg⟩ ∈ UZ := QuotientGroup.eq.mp (QuotientGroup.out_eq' q0)
    have hq0_mem : (q0.out : G)⁻¹ * zg ∈ U := hq0_rel
    refine ⟨⟨q0.out, q0.out, ⟨q0, rfl⟩, rfl⟩, mem_doubleCoset_iff.mpr ⟨1, U.one_mem,
      ((q0.out : G)⁻¹ * zg) * ug, U.mul_mem hq0_mem hug, by simp [mul_assoc]⟩, ?_⟩
    rintro ⟨_, ⟨z1, ⟨q1, rfl⟩, rfl⟩⟩ hmem
    obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := mem_doubleCoset_iff.mp hmem
    have hcomm : u₁ * (q1.out : G) * u₂ = (q1.out : G) * (u₁ * u₂) := by
      rw [Subgroup.mem_center_iff.mp q1.out.2 u₁, mul_assoc]
    have hmem_U : (q1.out : G)⁻¹ * zg ∈ U := by
      have : (q1.out : G)⁻¹ * zg = (u₁ * u₂) * ug⁻¹ := by
        rw [← (by rw [← hcomm, heq]; simp [mul_assoc] : (q1.out : G) * (u₁ * u₂) * ug⁻¹ = zg)]
        group
      rw [this]; exact U.mul_mem (U.mul_mem hu₁ hu₂) (U.inv_mem hug)
    have hq_eq : q1 = q0 := by rw [← QuotientGroup.out_eq' q1]; exact QuotientGroup.eq.mpr hmem_U
    exact Subtype.ext (by rw [hq_eq])
  let S : Setoid G :=
    { r := fun a b ↦ a ∈ (U : Set G) * ({b} : Set G) * (U : Set G)
      iseqv :=
        { refl := mem_self_doubleCoset U.toSubgroup
          symm := fun {a b} h ↦ by
            obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := mem_doubleCoset_iff.mp h
            exact mem_doubleCoset_iff.mpr ⟨u₁⁻¹, U.inv_mem hu₁, u₂⁻¹, U.inv_mem hu₂,
              by rw [← heq]; group⟩
          trans := fun {a b c} h₁ h₂ ↦ by
            obtain ⟨u₁, hu₁, u₂, hu₂, heq₁⟩ := mem_doubleCoset_iff.mp h₁
            obtain ⟨v₁, hv₁, v₂, hv₂, heq₂⟩ := mem_doubleCoset_iff.mp h₂
            exact mem_doubleCoset_iff.mpr ⟨u₁ * v₁, U.mul_mem hu₁ hv₁, v₂ * u₂,
              U.mul_mem hv₂ hu₂, by rw [← heq₁, ← heq₂]; group⟩ } }
  let W : Set G := Z_rep ∪
    {w : G | ¬ (∃ z ∈ Z_rep, w ∈ (U : Set G) * ({z} : Set G) * (U : Set G)) ∧
      w = (Quotient.mk S w).out}
  have hZW : Z_rep ⊆ W := Set.subset_union_left
  refine ⟨Z_rep, W, hZ_sub, hZW, isDoubleCosetTransversal_iff.mpr fun g ↦ ?_,
    fun w hw ↦ ⟨fun hmem ↦ ?_, fun hmem ↦ ⟨w, hZ_sub hmem, 1, U.one_mem, by simp⟩⟩,
    fun z ↦ hZ_uniq (z : G) ⟨(z : G), z.2, 1, U.one_mem, by simp⟩⟩
  · by_cases hex : ∃ z ∈ Z_rep, g ∈ (U : Set G) * ({z} : Set G) * (U : Set G)
    · obtain ⟨z, hz, hgz⟩ := hex
      refine ⟨⟨z, hZW hz⟩, hgz, ?_⟩
      rintro ⟨w, hw | hw⟩ hgw
      · have hwz := (hZ_uniq z ⟨z, hZ_sub hz, 1, U.one_mem, by simp⟩).unique
          (y₁ := ⟨w, hw⟩) (S.trans (S.symm hgz) hgw) (y₂ := ⟨z, hz⟩)
          (mem_self_doubleCoset U.toSubgroup z)
        exact Subtype.ext (congrArg (fun a : Z_rep ↦ (a : G)) hwz)
      · exact False.elim (hw.1 ⟨z, hz, S.trans (S.symm hgw) hgz⟩)
    · let w := (Quotient.mk S g).out
      have hgw : S.r w g := Quotient.exact (Quotient.out_eq (Quotient.mk S g))
      have hnot : ¬ (∃ z ∈ Z_rep, w ∈ (U : Set G) * ({z} : Set G) * (U : Set G)) :=
        fun ⟨z, hz, hwz⟩ ↦ hex ⟨z, hz, S.trans (S.symm hgw) hwz⟩
      have hw_out : w = (Quotient.mk S w).out := by rw [Quotient.out_eq (Quotient.mk S g)]
      refine ⟨⟨w, Or.inr ⟨hnot, hw_out⟩⟩, S.symm hgw, ?_⟩
      rintro ⟨w', hw' | hw'⟩ hgw'
      · exact False.elim (hex ⟨w', hw', hgw'⟩)
      · exact Subtype.ext (hw'.2.trans (congrArg Quotient.out (Quotient.sound (S.symm hgw'))))
  · rcases hw with hw | hw
    · exact hw
    · obtain ⟨z, hz, _⟩ := hZ_uniq w hmem; exact False.elim (hw.1 ⟨z.1, z.2, hz⟩)

end CentralizerAndDelta

section PropArd2
variable (k : Type u) [CommRing k] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- Non-central vanishing of `k[[U]]_w` (`w ∉ Z(G) U`). -/
theorem twistedCompletedSubmodule_eq_bot_of_not_mem_center_mul
    {p : ℕ} [Fact p.Prime] [CharP k p] [T2Space G] [TotallyDisconnectedSpace G]
    (hcent : HasNoProperOpenCentralizers G)
    (U : OpenSubgroup G) [CompactSpace U] (hUpro : TauCeti.IsProP p U)
    {w : G} (hw : w ∉ (Subgroup.center G : Set G) * (U : Set G)) :
    twistedCompletedSubmodule k U w = ⊥ := by
  have : CompactSpace (conjInterOpenSubgroup U w) :=
    isCompact_iff_compactSpace.mp (conjInterOpenSubgroup U w).isClosed.isCompact
  have hUw_pro : TauCeti.IsProP p (conjInterOpenSubgroup U w) :=
    TauCeti.IsProP.subgroup hUpro (conjInterOpenSubgroup U w).toSubgroup
  have hempty : finiteOrbitPoints (conjInterOpenSubgroup U w) (TwistedConjSpace U w) = ∅ :=
    finiteOrbitPoints_twisted_eq_empty hcent U hw
  have hclosed :
      IsClosed (finiteOrbitPoints (conjInterOpenSubgroup U w) (TwistedConjSpace U w)) := by
    rw [hempty]; exact isClosed_empty
  have : IsEmpty (finiteOrbitSet (conjInterOpenSubgroup U w) (TwistedConjSpace U w)) :=
    ⟨fun x ↦ by have hx := x.2; change x.1 ∈ finiteOrbitPoints _ _ at hx; rwa [hempty] at hx⟩
  have : Subsingleton (PermModuleInvariants k (conjInterOpenSubgroup U w)
      (finiteOrbitSet (conjInterOpenSubgroup U w) (TwistedConjSpace U w))) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  rw [Submodule.eq_bot_iff]; intro lam hlam
  have h0 : (⟨lam, hlam⟩ : twistedCompletedSubmodule k U w) = 0 :=
    (twistedCompletedSubmoduleEquivPermModuleInvariantsLin k U w).injective
      ((permModuleInvariantsEquivOfIsClosed k (conjInterOpenSubgroup U w)
        (TwistedConjSpace U w) hUw_pro hclosed).symm.injective (Subsingleton.elim _ _))
  exact congrArg Subtype.val h0

private theorem centerMap_mem_twistedCompletedSubmodule (U : OpenSubgroup G) {w : G}
    (hw : w ∈ Subgroup.center G) (μ : TauCeti.completedGroupAlgebra k (Subgroup.center U)) :
    TauCeti.completedGroupAlgebra.map k (Subgroup.center U).subtype continuous_subtype_val μ ∈
      twistedCompletedSubmodule k U w := by
  rw [mem_twistedCompletedSubmodule_iff]; intro u
  have hconj : conjHom U w u = u.1 := Subtype.ext <| by
    change w⁻¹ * ((u : U) : G) * w = ((u : U) : G)
    rw [mul_assoc, Subgroup.mem_center_iff.mp hw ((u : U) : G), ← mul_assoc,
      inv_mul_cancel, one_mul]
  rw [hconj]; apply TauCeti.completedGroupAlgebra.ext; intro N
  let ι : Subgroup.center U →* U := (Subgroup.center U).subtype
  have hι : Continuous ι := continuous_subtype_val
  change TauCeti.completedGroupAlgebra.proj k U N
      (TauCeti.completedGroupAlgebra.map k ι hι μ * TauCeti.completedGroupAlgebra.of k U u.1) =
    TauCeti.completedGroupAlgebra.proj k U N
      (TauCeti.completedGroupAlgebra.of k U u.1 * TauCeti.completedGroupAlgebra.map k ι hι μ)
  rw [map_mul, map_mul, TauCeti.completedGroupAlgebra.proj_map,
    TauCeti.completedGroupAlgebra.proj_of]
  set a := TauCeti.completedGroupAlgebra.proj k (Subgroup.center U) (N.comap ι hι) μ
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ => rw [MonoidAlgebra.mapDomain_add, add_mul, mul_add, ha₁, ha₂]
  | single q c =>
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    rw [MonoidAlgebra.mapDomain_single, QuotientGroup.map_mk, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, one_mul, mul_one]
    exact congrArg (MonoidAlgebra.single · c)
      (congrArg (QuotientGroup.mk' N.toSubgroup) (Subgroup.mem_center_iff.mp z.2 u.1).symm)

private theorem centerMap_injective (U : OpenSubgroup G) [CompactSpace U]
    [TotallyDisconnectedSpace U] :
    Function.Injective (TauCeti.completedGroupAlgebra.map k (Subgroup.center U).subtype
      continuous_subtype_val) := by
  rw [injective_iff_map_eq_zero]; intro μ hμ
  apply TauCeti.completedGroupAlgebra.ext; intro V
  obtain ⟨N, hNV⟩ := Subgroup.exists_openNormalSubgroup_comap_le (Subgroup.center U) V
  have hNV' : N.comap (Subgroup.center U).subtype continuous_subtype_val ≤ V := fun _ hz ↦ hNV hz
  have hprojN : TauCeti.completedGroupAlgebra.proj k U N (TauCeti.completedGroupAlgebra.map k
      (Subgroup.center U).subtype continuous_subtype_val μ) = 0 := by rw [hμ, map_zero]
  have hcomap0 := (TauCeti.completedGroupAlgebra.proj_map_eq_zero_iff k
    (Subgroup.center U).subtype continuous_subtype_val N μ).mp hprojN
  rw [← TauCeti.completedGroupAlgebra.mapDomain_mapOfLE_proj hNV' μ, hcomap0,
    MonoidAlgebra.mapDomain_zero, map_zero]

private theorem mem_range_centerMap_of_closure (U : OpenSubgroup G) [CompactSpace U]
    [TotallyDisconnectedSpace U] (lam : TauCeti.completedGroupAlgebra k U)
    (hclosure : let _ : TopologicalSpace k := ⊥
      lam ∈ closure (Set.range (TauCeti.completedGroupAlgebra.map k
        (Subgroup.center U).subtype continuous_subtype_val))) :
    lam ∈ Set.range (TauCeti.completedGroupAlgebra.map k (Subgroup.center U).subtype
      continuous_subtype_val) := by
  classical
  let _ : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let ι : Subgroup.center U →* U := (Subgroup.center U).subtype
  have hι : Continuous ι := continuous_subtype_val
  have hN_hit : ∀ N : OpenNormalSubgroup U,
      ∃ μ : TauCeti.completedGroupAlgebra k (Subgroup.center U),
        TauCeti.completedGroupAlgebra.proj k U N (TauCeti.completedGroupAlgebra.map k ι hι μ) =
          TauCeti.completedGroupAlgebra.proj k U N lam := fun N ↦ by
    have hfin : Finite (U ⧸ N.toSubgroup) := finite_quotient_openNormalSubgroup U N
    have hdisc : DiscreteTopology (U ⧸ N.toSubgroup → k) := inferInstance
    let U₀ : Set (TauCeti.completedGroupAlgebra k U) :=
      (fun x q ↦ (TauCeti.completedGroupAlgebra.proj k U N x).coeff q) ⁻¹'
        {fun q ↦ (TauCeti.completedGroupAlgebra.proj k U N lam).coeff q}
    have hU₀ : IsOpen U₀ := (isOpen_discrete _).preimage
      (continuous_pi fun q ↦ TauCeti.completedGroupAlgebra.continuous_coeff_proj k U N q)
    obtain ⟨_, hyU₀, μ, rfl⟩ := mem_closure_iff.mp hclosure U₀ hU₀ rfl
    exact ⟨μ, MonoidAlgebra.ext (Finsupp.ext fun q ↦ congrFun hyU₀ q)⟩
  choose μ_of hμ_of using hN_hit
  let a_of (N : OpenNormalSubgroup U) :=
    TauCeti.completedGroupAlgebra.proj k (Subgroup.center U) (N.comap ι hι) (μ_of N)
  have ha_uniq (N : OpenNormalSubgroup U) (b)
      (hb : MonoidAlgebra.mapDomain (QuotientGroup.map (N.comap ι hι).toSubgroup N.toSubgroup ι
        (N.toSubgroup_comap ι hι).le) b = TauCeti.completedGroupAlgebra.proj k U N lam) :
      b = a_of N :=
    MonoidAlgebra.mapDomain_injective
      ((injective_iff_map_eq_one
        (QuotientGroup.map (N.comap ι hι).toSubgroup N.toSubgroup ι
          (N.toSubgroup_comap ι hι).le)).mpr fun q hq ↦ by
        obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
        rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hq
        rw [QuotientGroup.eq_one_iff]
        exact hq)
      (by rw [hb, ← hμ_of N, TauCeti.completedGroupAlgebra.proj_map])
  have ha_compat {N₁ N₂ : OpenNormalSubgroup U} (hN : N₁ ≤ N₂) :
      MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE
        (show N₁.comap ι hι ≤ N₂.comap ι hι from fun _ hz ↦ hN hz)) (a_of N₁) = a_of N₂ := by
    apply ha_uniq N₂
    have hmap : QuotientGroup.map (N₂.comap ι hι).toSubgroup N₂.toSubgroup ι
        (N₂.toSubgroup_comap ι hι).le ∘ TauCeti.QuotientGroup.mapOfLE
          (show N₁.comap ι hι ≤ N₂.comap ι hι from fun _ hz ↦ hN hz) =
        TauCeti.QuotientGroup.mapOfLE hN ∘ QuotientGroup.map (N₁.comap ι hι).toSubgroup
          N₁.toSubgroup ι (N₁.toSubgroup_comap ι hι).le := by
      ext q; obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
      simp [QuotientGroup.map_mk, TauCeti.QuotientGroup.mapOfLE_mk]
    rw [MonoidAlgebra.mapDomain_mapDomain, hmap, ← MonoidAlgebra.mapDomain_mapDomain,
      ← TauCeti.completedGroupAlgebra.proj_map, hμ_of N₁,
      TauCeti.completedGroupAlgebra.mapDomain_mapOfLE_proj hN lam]
  let lift_x (V : OpenNormalSubgroup (Subgroup.center U)) :
      MonoidAlgebra k (Subgroup.center U ⧸ V.toSubgroup) :=
    let N := (Subgroup.exists_openNormalSubgroup_comap_le (Subgroup.center U) V).choose
    MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE
      (Subgroup.exists_openNormalSubgroup_comap_le (Subgroup.center U) V).choose_spec) (a_of N)
  have hlift_eq (V : OpenNormalSubgroup (Subgroup.center U)) (N : OpenNormalSubgroup U)
      (hNV : N.comap ι hι ≤ V) :
      lift_x V = MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE hNV) (a_of N) := by
    let N₀ := (Subgroup.exists_openNormalSubgroup_comap_le (Subgroup.center U) V).choose
    change MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE _) (a_of N₀) = _
    rw [← ha_compat (inf_le_left : N₀ ⊓ N ≤ N₀), ← ha_compat (inf_le_right : N₀ ⊓ N ≤ N),
      MonoidAlgebra.mapDomain_mapDomain, MonoidAlgebra.mapDomain_mapDomain]
    congr 1; ext q; obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    rw [Function.comp_apply, Function.comp_apply]
    erw [TauCeti.QuotientGroup.mapOfLE_mk, TauCeti.QuotientGroup.mapOfLE_mk,
      TauCeti.QuotientGroup.mapOfLE_mk, TauCeti.QuotientGroup.mapOfLE_mk]
  have hlift_compat : ∀ ⦃V₁ V₂ : OpenNormalSubgroup (Subgroup.center U)⦄ (hV : V₁ ≤ V₂),
      MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE hV) (lift_x V₁) = lift_x V₂ := by
    intro V₁ V₂ hV
    obtain ⟨N₁, hN₁⟩ := Subgroup.exists_openNormalSubgroup_comap_le (Subgroup.center U) V₁
    obtain ⟨N₂, hN₂⟩ := Subgroup.exists_openNormalSubgroup_comap_le (Subgroup.center U) V₂
    rw [hlift_eq V₁ (N₁ ⊓ N₂) fun _ hz ↦ hN₁ hz.1, hlift_eq V₂ (N₁ ⊓ N₂) fun _ hz ↦ hN₂ hz.2,
      MonoidAlgebra.mapDomain_mapDomain]
    congr 1; ext q; obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    simp [TauCeti.QuotientGroup.mapOfLE_mk]
  refine ⟨TauCeti.completedGroupAlgebra.mk k (Subgroup.center U) lift_x hlift_compat,
    TauCeti.completedGroupAlgebra.ext fun N ↦ ?_⟩
  change TauCeti.completedGroupAlgebra.proj k U N (TauCeti.completedGroupAlgebra.map k ι hι _) = _
  rw [TauCeti.completedGroupAlgebra.proj_map, TauCeti.completedGroupAlgebra.proj_mk,
    hlift_eq (N.comap ι hι) N le_rfl]
  have hid : TauCeti.QuotientGroup.mapOfLE (le_rfl : N.comap ι hι ≤ N.comap ι hι) =
      MonoidHom.id _ := MonoidHom.ext fun q ↦ by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q; simp
  rw [hid, MonoidHom.coe_id, MonoidAlgebra.mapDomain_id, ← hμ_of N,
    TauCeti.completedGroupAlgebra.proj_map]

/-- Central computation of `k[[U]]_w` (`w ∈ Z(G)`): `k[[U]]_w` equals the image of `k[[Z(U)]]`
under the inclusion `Z(U) ↪ U`. -/
theorem twistedCompletedSubmodule_eq_range_centerMap_of_mem_center
    {p : ℕ} [Fact p.Prime] [CharP k p] [T2Space G] [TotallyDisconnectedSpace G]
    (hcent : HasNoProperOpenCentralizers G)
    (U : OpenSubgroup G) [CompactSpace U] (hUpro : TauCeti.IsProP p U)
    {w : G} (hw : w ∈ Subgroup.center G) :
    (twistedCompletedSubmodule k U w : Set (TauCeti.completedGroupAlgebra k U)) =
      Set.range (TauCeti.completedGroupAlgebra.map k (Subgroup.center U).subtype
        continuous_subtype_val) := by
  refine Set.Subset.antisymm (fun lam hlam ↦ ?_) (fun _ ⟨μ, hμ⟩ ↦
    hμ ▸ centerMap_mem_twistedCompletedSubmodule k U hw μ)
  let _ : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let ι : Subgroup.center U →* U := (Subgroup.center U).subtype
  have hι : Continuous ι := continuous_subtype_val
  have hsub : Set.range (fun l ↦ (twistedOrbitSum k U w l).1) ⊆
      Set.range (TauCeti.completedGroupAlgebra.map k ι hι) := by
    rintro _ ⟨l, rfl⟩
    have horb_sum : (twistedOrbitSum k U w l).1 =
        l.sum fun o r ↦ r • (twistedOrbitSum k U w (Finsupp.single o 1)).1 := by
      classical
      have hl : l = ∑ o ∈ l.support, l o • Finsupp.single o (1 : k) := by
        conv_lhs => rw [← Finsupp.sum_single l, Finsupp.sum]
        exact Finset.sum_congr rfl fun o _ ↦ by simp
      conv_lhs => rw [hl, map_sum, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun o _ ↦ by rw [map_smul, SetLike.val_smul]
    change (twistedOrbitSum k U w l).1 ∈ Set.range (TauCeti.completedGroupAlgebra.map k ι hι)
    rw [horb_sum]
    refine Submodule.sum_mem ((TauCeti.completedGroupAlgebra.map k ι hι).toLinearMap.range)
      fun o _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective o
    have hxG : (x.1.toU : G) ∈ Subgroup.center G := by
      have hx := x.2
      change x.1 ∈ finiteOrbitPoints (conjInterOpenSubgroup U w) (TwistedConjSpace U w) at hx
      rwa [finiteOrbitPoints_twisted_eq_center hcent U hw] at hx
    have hxZ : x.1.toU ∈ Subgroup.center U := by
      rw [center_openSubgroup_eq_comap hcent U]; exact hxG
    have htriv : ∀ u : conjInterOpenSubgroup U w, u • x = x := fun u ↦ Subtype.ext <|
      TwistedConjSpace.ext <| Subtype.ext <| by
        change w⁻¹ * ((u : U) : G) * w * (x.1.toU : G) * ((u : U) : G)⁻¹ = (x.1.toU : G)
        have hwu : w⁻¹ * ((u : U) : G) * w = ((u : U) : G) := by
          rw [mul_assoc, Subgroup.mem_center_iff.mp hw ((u : U) : G), ← mul_assoc,
            inv_mul_cancel, one_mul]
        have hxu : ((u : U) : G) * (x.1.toU : G) * ((u : U) : G)⁻¹ = (x.1.toU : G) := by
          rw [Subgroup.mem_center_iff.mp hxG ((u : U) : G)]; group
        rw [hwu, hxu]
    rw [twistedOrbitSum_single_of_mem_finiteOrbitSet k U w x htriv]
    exact ⟨TauCeti.completedGroupAlgebra.of k (Subgroup.center U) ⟨x.1.toU, hxZ⟩,
      TauCeti.completedGroupAlgebra.map_of k ι hι _⟩
  have hmem_clos : lam ∈ closure (Set.range (fun l ↦ (twistedOrbitSum k U w l).1)) := by
    have hrange : (Set.range fun l ↦ (twistedOrbitSum k U w l).1) =
        Subtype.val '' Set.range (twistedOrbitSum k U w) := by ext z; simp
    rw [hrange]
    have hsub_clos : (⟨lam, hlam⟩ : twistedCompletedSubmodule k U w) ∈
        closure (Set.range (twistedOrbitSum k U w)) := by
      rw [(denseRange_twistedOrbitSum k U hUpro w).closure_range]; trivial
    exact image_closure_subset_closure_image continuous_subtype_val ⟨_, hsub_clos, rfl⟩
  exact mem_range_centerMap_of_closure k U lam (closure_mono hsub hmem_clos)

/-- Explicit `k`-linear isomorphism `k[[Z(U)]] ≃ₗ[k] k[[U]]_w` for `w ∈ Z(G)`. -/
noncomputable def centerToTwistedCompletedEquiv
    {p : ℕ} [Fact p.Prime] [CharP k p] [T2Space G] [TotallyDisconnectedSpace G]
    (hcent : HasNoProperOpenCentralizers G)
    (U : OpenSubgroup G) [CompactSpace U] (hUpro : TauCeti.IsProP p U)
    {w : G} (hw : w ∈ Subgroup.center G) :
    TauCeti.completedGroupAlgebra k (Subgroup.center U) ≃ₗ[k] twistedCompletedSubmodule k U w :=
  LinearEquiv.ofBijective
    { toFun := fun μ ↦
        ⟨TauCeti.completedGroupAlgebra.map k (Subgroup.center U).subtype continuous_subtype_val μ,
          centerMap_mem_twistedCompletedSubmodule k U hw μ⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    ⟨fun _ _ h ↦ centerMap_injective k U (congrArg Subtype.val h), fun ⟨lam, hlam⟩ ↦ by
      have hmem : lam ∈ Set.range (TauCeti.completedGroupAlgebra.map k (Subgroup.center U).subtype
          continuous_subtype_val) := by
        rw [← twistedCompletedSubmodule_eq_range_centerMap_of_mem_center k hcent U hUpro hw]
        exact hlam
      obtain ⟨μ, hμ⟩ := hmem; exact ⟨μ, Subtype.ext hμ⟩⟩

@[simp] theorem coe_centerToTwistedCompletedEquiv_apply
    {p : ℕ} [Fact p.Prime] [CharP k p] [T2Space G] [TotallyDisconnectedSpace G]
    (hcent : HasNoProperOpenCentralizers G)
    (U : OpenSubgroup G) [CompactSpace U] (hUpro : TauCeti.IsProP p U)
    {w : G} (hw : w ∈ Subgroup.center G) (μ : TauCeti.completedGroupAlgebra k (Subgroup.center U)) :
    (centerToTwistedCompletedEquiv k hcent U hUpro hw μ).1 =
      TauCeti.completedGroupAlgebra.map k (Subgroup.center U).subtype continuous_subtype_val μ := by
  dsimp [centerToTwistedCompletedEquiv]; rfl

end PropArd2
end OpenCentralizersAndPropArd2

end Papers.arxiv_2105_06128
