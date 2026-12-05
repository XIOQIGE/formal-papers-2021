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

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Papers.arxiv_2105_06128.ProfinitePermutation.Module
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic

import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.GroupTheory.PGroup
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Finite-Orbit Points, Weighted Transition Maps, and Density of Orbit Sums

Finite-orbit locus `Δ_Γ(Y)`, weighted transition maps `σ_{P,Q}`, the weighted projective limit
isomorphism with `R[[Y]]^Γ`, the current characterization, and density of orbit sums for pro-`p`
actions in characteristic `p`, proved in Lean with standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2105_06128

open Topology Filter Set
open scoped Pointwise

/-! ### Orbits, finite-orbit points, and orbit sums -/

section Orbits

/-- Set of `Γ`-orbits `Γ \ Y`. -/
abbrev OrbitQuotient (Γ Y : Type*) [Group Γ] [MulAction Γ Y] := MulAction.orbitRel.Quotient Γ Y

/-- Subset `Δ_Γ(Y)` of points of `Y` having finite `Γ`-orbit. -/
def finiteOrbitPoints (Γ Y : Type*) [Group Γ] [MulAction Γ Y] : Set Y :=
  {y : Y | (MulAction.orbit Γ y).Finite}

@[simp] theorem mem_finiteOrbitPoints {Γ Y : Type*} [Group Γ] [MulAction Γ Y] {y : Y} :
    y ∈ finiteOrbitPoints Γ Y ↔ (MulAction.orbit Γ y).Finite := Iff.rfl

/-- `Γ`-stable subset `Δ_Γ(Y)` packaged as a `SubMulAction Γ Y`. -/
def finiteOrbitSet (Γ Y : Type*) [Group Γ] [MulAction Γ Y] : SubMulAction Γ Y where
  carrier := finiteOrbitPoints Γ Y
  smul_mem' g y hy := by simpa [mem_finiteOrbitPoints, MulAction.orbit_smul] using hy

@[simp] theorem coe_finiteOrbitSet (Γ Y : Type*) [Group Γ] [MulAction Γ Y] :
    (finiteOrbitSet Γ Y : Set Y) = finiteOrbitPoints Γ Y := rfl
@[simp] theorem mem_finiteOrbitSet {Γ Y : Type*} [Group Γ] [MulAction Γ Y] {y : Y} :
    y ∈ finiteOrbitSet Γ Y ↔ y ∈ finiteOrbitPoints Γ Y := Iff.rfl

theorem finiteOrbitPoints_eq_iUnion_fixedPoints_openSubgroup {Γ Y : Type*} [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace Y] [T1Space Y]
    [MulAction Γ Y] [ContinuousSMul Γ Y] :
    finiteOrbitPoints Γ Y = ⋃ H : OpenSubgroup Γ, MulAction.fixedPoints H.toSubgroup Y := by
  ext y; simp only [mem_finiteOrbitPoints, Set.mem_iUnion, MulAction.mem_fixedPoints]
  refine ⟨fun hy ↦ ?_, fun ⟨H, hH⟩ ↦ ?_⟩
  · have : Finite (MulAction.orbit Γ y) := hy.to_subtype
    have : Finite (Γ ⧸ MulAction.stabilizer Γ y) :=
      Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer Γ y)
    have : (MulAction.stabilizer Γ y).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hcl := TauCeti.isClosed_stabilizer (continuous_id.smul continuous_const :
      Continuous fun g : Γ ↦ g • y)
    exact ⟨⟨MulAction.stabilizer Γ y, Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl⟩,
      fun h ↦ h.2⟩
  · have : (MulAction.stabilizer Γ y).FiniteIndex :=
      @Subgroup.finiteIndex_of_le _ _ H.toSubgroup _ H.finiteIndex_of_finite_quotient
        fun g hg ↦ hH ⟨g, hg⟩
    exact Set.finite_coe_iff.mp (Finite.of_equiv _
      (MulAction.orbitEquivQuotientStabilizer Γ y).symm)

theorem finiteOrbitPoints_eq_iUnion_fixedPoints_openNormalSubgroup {Γ Y : Type*} [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace Y] [T1Space Y]
    [MulAction Γ Y] [ContinuousSMul Γ Y] :
    finiteOrbitPoints Γ Y = ⋃ N : OpenNormalSubgroup Γ, MulAction.fixedPoints N.toSubgroup Y := by
  rw [finiteOrbitPoints_eq_iUnion_fixedPoints_openSubgroup]; ext y
  simp only [Set.mem_iUnion, MulAction.mem_fixedPoints]
  refine ⟨fun ⟨H, hH⟩ ↦ ?_, fun ⟨N, hN⟩ ↦ ⟨N.toOpenSubgroup, hN⟩⟩
  have : H.toSubgroup.FiniteIndex := H.finiteIndex_of_finite_quotient
  exact ⟨⟨⟨H.toSubgroup.normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (H.toSubgroup.normalCore_isClosed H.isClosed)⟩, Subgroup.normalCore_normal _⟩,
    fun n ↦ hH ⟨n.1, H.toSubgroup.normalCore_le n.2⟩⟩

/-- Submodule of `Γ`-fixed elements in `R[X]`. -/
def finsuppFixedPoints (R Γ X : Type*) [Semiring R] [Group Γ] [MulAction Γ X] :
    Submodule R (X →₀ R) where
  carrier := {f | ∀ g : Γ, Finsupp.mapDomain (fun x : X ↦ g • x) f = f}
  zero_mem' _ := Finsupp.mapDomain_zero
  add_mem' {f₁ f₂} h₁ h₂ g := by rw [Finsupp.mapDomain_add, h₁ g, h₂ g]
  smul_mem' r f hf g := by rw [Finsupp.mapDomain_smul, hf g]

@[simp] theorem mem_finsuppFixedPoints {R Γ X : Type*} [Semiring R] [Group Γ] [MulAction Γ X]
    {f : X →₀ R} :
    f ∈ finsuppFixedPoints R Γ X ↔ ∀ g : Γ, Finsupp.mapDomain (fun x : X ↦ g • x) f = f := Iff.rfl

theorem mem_finsuppFixedPoints_iff_forall {R Γ X : Type*} [Semiring R] [Group Γ] [MulAction Γ X]
    {f : X →₀ R} : f ∈ finsuppFixedPoints R Γ X ↔ ∀ (g : Γ) (x : X), f (g • x) = f x := by
  rw [mem_finsuppFixedPoints]
  refine ⟨fun hf g x ↦ (congrArg (fun u : X →₀ R ↦ u (g • x)) (hf g)).symm.trans
    (Finsupp.mapDomain_apply_of_injective (MulAction.injective g) f x),
    fun hf g ↦ Finsupp.ext fun x ↦ ?_⟩
  conv_lhs => rw [← smul_inv_smul g x]
  rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
  simpa [smul_inv_smul] using (hf g (g⁻¹ • x)).symm

/-- Characteristic indicator sum over a finite `Γ`-orbit `o` in `R[X]`. -/
noncomputable def orbitElementSum {R Γ X : Type*} [Semiring R] [Group Γ] [MulAction Γ X]
    (o : OrbitQuotient Γ X) (ho : (MulAction.orbitRel.Quotient.orbit o).Finite) : X →₀ R := by
  classical
  exact Finsupp.onFinset ho.toFinset
    (fun x ↦ if x ∈ MulAction.orbitRel.Quotient.orbit o then 1 else 0)
    fun x hx ↦ by
      rw [ho.mem_toFinset]
      by_contra hnx
      exact hx (ite_eq_right_iff.mpr fun h ↦ (hnx h).elim)

@[simp] theorem orbitElementSum_apply {R Γ X : Type*} [Semiring R] [Group Γ] [MulAction Γ X]
    (o : OrbitQuotient Γ X) (ho : (MulAction.orbitRel.Quotient.orbit o).Finite) (x : X) :
    orbitElementSum (R := R) o ho x =
      by classical exact if x ∈ MulAction.orbitRel.Quotient.orbit o then 1 else 0 := rfl

theorem orbitElementSum_mem_finsuppFixedPoints {R Γ X : Type*} [Semiring R] [Group Γ]
    [MulAction Γ X] (o : OrbitQuotient Γ X) (ho : (MulAction.orbitRel.Quotient.orbit o).Finite) :
    orbitElementSum (R := R) o ho ∈ finsuppFixedPoints R Γ X := by
  rw [mem_finsuppFixedPoints_iff_forall]; intro g x
  classical
  simp only [orbitElementSum_apply]
  have hmem : g • x ∈ MulAction.orbitRel.Quotient.orbit o ↔
      x ∈ MulAction.orbitRel.Quotient.orbit o := by
    induction o using Quotient.inductionOn' with | _ y =>
    simp only [MulAction.orbitRel.Quotient.orbit_mk, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨h, hh⟩ ↦ ⟨g⁻¹ * h, by rw [mul_smul, hh, inv_smul_smul]⟩,
      fun ⟨h, hh⟩ ↦ ⟨g * h, by rw [mul_smul, hh]⟩⟩
  simp [hmem]

theorem linearCombination_orbitElementSum_apply {R Γ X : Type*} [Semiring R] [Group Γ]
    [MulAction Γ X] (ho : ∀ o : OrbitQuotient Γ X, (MulAction.orbitRel.Quotient.orbit o).Finite)
    (l : OrbitQuotient Γ X →₀ R) (x : X) :
    (Finsupp.linearCombination R (fun o ↦ orbitElementSum (R := R) o (ho o)) l) x =
      l (Quotient.mk (MulAction.orbitRel Γ X) x) := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum,
    Finset.sum_eq_single (Quotient.mk (MulAction.orbitRel Γ X) x)]
  · simp [orbitElementSum_apply]
  · intro (o : OrbitQuotient Γ X) _ hne
    simp only [Finsupp.smul_apply, smul_eq_mul, orbitElementSum_apply]
    have hnot : x ∉ MulAction.orbitRel.Quotient.orbit o :=
      fun hx ↦ hne (MulAction.orbitRel.Quotient.mem_orbit.mp hx).symm
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, mul_zero]
  · intro hnot; simp [Finsupp.notMem_support_iff.mp hnot]

/-- `R`-linear isomorphism `R[Γ \ X] ≃ₗ[R] R[X]^Γ` for finite `Γ`-sets `X`. -/
noncomputable def finiteOrbitInvariantsEquiv (R Γ X : Type*) [Ring R] [Group Γ] [Finite X]
    [MulAction Γ X] : (OrbitQuotient Γ X →₀ R) ≃ₗ[R] finsuppFixedPoints R Γ X := by
  let v : OrbitQuotient Γ X → finsuppFixedPoints R Γ X := fun o ↦
    ⟨orbitElementSum o (Set.toFinite _), orbitElementSum_mem_finsuppFixedPoints o _⟩
  let φ : (OrbitQuotient Γ X →₀ R) →ₗ[R] finsuppFixedPoints R Γ X := Finsupp.linearCombination R v
  have hφ_apply (l : OrbitQuotient Γ X →₀ R) (x : X) :
      (φ l : X →₀ R) x = l (Quotient.mk (MulAction.orbitRel Γ X) x) := by
    have hcoe : (φ l : X →₀ R) =
        Finsupp.linearCombination R (fun o ↦ orbitElementSum o (Set.toFinite _)) l := by
      simp [φ, Finsupp.linearCombination_apply, Finsupp.sum, v]
    exact hcoe ▸ linearCombination_orbitElementSum_apply _ l x
  refine LinearEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro l hl; ext o; obtain ⟨x, rfl⟩ := Quotient.mk_surjective o
    simpa [hφ_apply] using congrArg (fun u : finsuppFixedPoints R Γ X ↦ (u : X →₀ R) x) hl
  · rintro ⟨f, hf⟩
    have hinv := mem_finsuppFixedPoints_iff_forall.mp hf
    let g : OrbitQuotient Γ X → R := fun o ↦ Quotient.liftOn' o f fun x₁ x₂ hrel ↦ by
      obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hrel)
      rw [← hγ]; exact hinv γ x₂
    have : Finite (OrbitQuotient Γ X) := Quotient.finite _
    let _ : Fintype (OrbitQuotient Γ X) := Fintype.ofFinite _
    refine ⟨Finsupp.equivFunOnFinite.symm g, Subtype.ext (Finsupp.ext fun x ↦ ?_)⟩
    rw [hφ_apply]; simp [g]

@[simp] theorem finiteOrbitInvariantsEquiv_apply_coeff {R Γ X : Type*} [Ring R] [Group Γ]
    [Finite X] [MulAction Γ X] (l : OrbitQuotient Γ X →₀ R) (x : X) :
    ((finiteOrbitInvariantsEquiv R Γ X l : finsuppFixedPoints R Γ X) : X →₀ R) x =
      l (Quotient.mk (MulAction.orbitRel Γ X) x) := by
  classical
  have hcoe : ((finiteOrbitInvariantsEquiv R Γ X l : finsuppFixedPoints R Γ X) : X →₀ R) =
      Finsupp.linearCombination R (fun o : OrbitQuotient Γ X ↦
        orbitElementSum o (Set.toFinite _)) l := by
    change ((Finsupp.linearCombination R (fun o : OrbitQuotient Γ X ↦
      (⟨orbitElementSum o (Set.toFinite _), orbitElementSum_mem_finsuppFixedPoints o _⟩ :
        finsuppFixedPoints R Γ X)) l : finsuppFixedPoints R Γ X) : X →₀ R) = _
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      Submodule.coe_sum]
    refine Finset.sum_congr rfl fun o _ ↦ rfl
  exact hcoe ▸ linearCombination_orbitElementSum_apply _ l x

@[simp] theorem finiteOrbitInvariantsEquiv_single {R Γ X : Type*} [Ring R] [Group Γ] [Finite X]
    [MulAction Γ X] (o : OrbitQuotient Γ X) :
    ((finiteOrbitInvariantsEquiv R Γ X (Finsupp.single o 1) : finsuppFixedPoints R Γ X) :
      X →₀ R) = orbitElementSum o (Set.toFinite _) := by
  classical
  ext x
  rw [finiteOrbitInvariantsEquiv_apply_coeff, orbitElementSum_apply, Finsupp.single_apply]
  by_cases hx : x ∈ MulAction.orbitRel.Quotient.orbit o
  · simp [(MulAction.orbitRel.Quotient.mem_orbit.mp hx).symm]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hx (MulAction.orbitRel.Quotient.mem_orbit.mpr h.symm)).elim]
    simp [hx]

theorem finiteOrbitSet_orbit_finite {Γ Y : Type*} [Group Γ] [MulAction Γ Y]
    (o : OrbitQuotient Γ (finiteOrbitSet Γ Y)) : (MulAction.orbitRel.Quotient.orbit o).Finite := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := Quotient.mk_surjective o
  rw [MulAction.orbitRel.Quotient.orbit_mk]
  exact (hy.preimage Subtype.val_injective.injOn).subset fun _ ⟨g, hg⟩ ↦
    ⟨g, congrArg Subtype.val hg⟩

/-- Single-orbit image in `R[[Y]]^Γ`. -/
noncomputable def orbitSumAtom (R Γ Y : Type*) [Ring R] [Group Γ] [TopologicalSpace Y]
    [MulAction Γ Y] (o : OrbitQuotient Γ (finiteOrbitSet Γ Y)) :
    PermModuleInvariants R Γ Y :=
  let f0 := orbitElementSum (R := R) o (finiteOrbitSet_orbit_finite o)
  ⟨permModuleDiscreteMap R Γ Y (Finsupp.mapDomain Subtype.val f0), fun g ↦ by
    rw [← permModuleDiscreteMap_smul]; congr 1
    rw [← Finsupp.mapDomain_comp]
    have hcomm : (fun y : Y ↦ g • y) ∘ (Subtype.val : finiteOrbitSet Γ Y → Y) =
        Subtype.val ∘ (fun y : finiteOrbitSet Γ Y ↦ g • y) := rfl
    rw [hcomm, Finsupp.mapDomain_comp]; congr 1
    exact orbitElementSum_mem_finsuppFixedPoints o _ g⟩

/-- Canonical `R`-linear orbit-sum map `υ_Y : R[Γ \ Δ_Γ(Y)] → R[[Y]]^Γ`. -/
noncomputable def orbitSumMap (R Γ Y : Type*) [Ring R] [Group Γ] [TopologicalSpace Y]
    [MulAction Γ Y] :
    (OrbitQuotient Γ (finiteOrbitSet Γ Y) →₀ R) →ₗ[R] PermModuleInvariants R Γ Y :=
  Finsupp.linearCombination R (orbitSumAtom R Γ Y)

theorem proj_orbitSumMap (R Γ Y : Type*) [Ring R] [Group Γ] [TopologicalSpace Y] [MulAction Γ Y]
    (Q : StableOpenPartition Γ Y) (l : OrbitQuotient Γ (finiteOrbitSet Γ Y) →₀ R) :
    (orbitSumMap R Γ Y l).1.proj Q =
      Finsupp.mapDomain (fun y : finiteOrbitSet Γ Y ↦ Q.proj y.1)
        (Finsupp.linearCombination R (fun o : OrbitQuotient Γ (finiteOrbitSet Γ Y) ↦
          orbitElementSum (R := R) o (finiteOrbitSet_orbit_finite o)) l) := by
  classical
  have hcoe : (orbitSumMap R Γ Y l : PermModule R Γ Y) =
      ∑ o ∈ l.support, l o • (orbitSumAtom R Γ Y o : PermModule R Γ Y) := by
    change (Finsupp.linearCombination R (orbitSumAtom R Γ Y) l : PermModule R Γ Y) = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum]
    rfl
  change (DiscreteProjLimit.projHom Q) (orbitSumMap R Γ Y l : PermModule R Γ Y) = _
  rw [hcoe, map_sum, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [map_smul]
  change l o • (orbitSumAtom R Γ Y o : PermModule R Γ Y).proj Q = _
  simp only [orbitSumAtom, proj_permModuleDiscreteMap, Finsupp.mapDomain_smul,
    ← Finsupp.mapDomain_comp]; rfl

/-- Expresses `(orbitSumMap R Γ Y l).1` as a finite sum over `l.support` of single-orbit
images. -/
theorem orbitSumMap_val_eq_sum (R Γ Y : Type*) [Ring R] [Group Γ] [TopologicalSpace Y]
    [MulAction Γ Y] (l : OrbitQuotient Γ (finiteOrbitSet Γ Y) →₀ R) :
    (orbitSumMap R Γ Y l).1 =
      l.sum fun o r ↦ r • (orbitSumMap R Γ Y (Finsupp.single o 1)).1 := by
  classical
  simp only [Finsupp.sum]
  have hl : l = ∑ o ∈ l.support, l o • Finsupp.single o (1 : R) := by
    conv_lhs => rw [← Finsupp.sum_single l, Finsupp.sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_; simp
  conv_lhs => rw [hl, map_sum]
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [map_smul]; rfl

theorem orbitSumMap_injective {R Γ Y : Type*} [Ring R] [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y] :
    Function.Injective (orbitSumMap R Γ Y) := by
  rw [injective_iff_map_eq_zero]; intro l hl
  have hdiscr : permModuleDiscreteMap R Γ Y (Finsupp.mapDomain Subtype.val
      (Finsupp.linearCombination R (fun o : OrbitQuotient Γ (finiteOrbitSet Γ Y) ↦
        orbitElementSum (R := R) o (finiteOrbitSet_orbit_finite o)) l)) = 0 := by
    refine DiscreteProjLimit.ext fun Q ↦ ?_
    have := congrArg (fun x : PermModuleInvariants R Γ Y ↦ x.1.proj Q) hl
    have h0 : (0 : PermModuleInvariants R Γ Y).1.proj Q = 0 := rfl
    rw [proj_orbitSumMap, h0] at this
    rw [proj_permModuleDiscreteMap, DiscreteProjLimit.proj_zero, ← Finsupp.mapDomain_comp]
    exact this
  have hf1 : Finsupp.mapDomain (Subtype.val : finiteOrbitSet Γ Y → Y)
      (Finsupp.linearCombination R (fun o : OrbitQuotient Γ (finiteOrbitSet Γ Y) ↦
        orbitElementSum (R := R) o (finiteOrbitSet_orbit_finite o)) l) = 0 :=
    permModuleDiscreteMap_injective (R := R) (Γ := Γ) (Y := Y)
      (hdiscr.trans (map_zero (permModuleDiscreteMap R Γ Y)).symm)
  have hf0 := Finsupp.mapDomain_injective Subtype.val_injective
    (hf1.trans Finsupp.mapDomain_zero.symm)
  ext o; obtain ⟨y, rfl⟩ := Quotient.mk_surjective o
  have hy0 := congrArg (fun u : finiteOrbitSet Γ Y →₀ R ↦ u y) hf0
  rwa [linearCombination_orbitElementSum_apply] at hy0

end Orbits

/-! ### Weighted transition maps `σ_{QR}`, `OrbitPermLimit`, and density of orbit sums -/

section LimitAndDensity

/-- Induced quotient map `Γ \ Q → Γ \ P` for `P ≤ Q`. -/
noncomputable def orbitQuotientMap {Γ Y : Type*} [Group Γ] [TopologicalSpace Y] [MulAction Γ Y]
    {P Q : StableOpenPartition Γ Y} (h : P ≤ Q) : OrbitQuotient Γ Q → OrbitQuotient Γ P :=
  Quotient.map' (StableOpenPartition.ofLE h) fun _ _ hrel ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hrel)
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
      ⟨g, (StableOpenPartition.ofLE_smul h g _).symm⟩)

@[simp] theorem orbitQuotientMap_mk {Γ Y : Type*} [Group Γ] [TopologicalSpace Y] [MulAction Γ Y]
    {P Q : StableOpenPartition Γ Y} (h : P ≤ Q) (q : Q) :
    orbitQuotientMap h (Quotient.mk (MulAction.orbitRel Γ Q) q) =
      Quotient.mk (MulAction.orbitRel Γ P) (StableOpenPartition.ofLE h q) := rfl
@[simp] theorem orbitQuotientMap_refl {Γ Y : Type*} [Group Γ] [TopologicalSpace Y] [MulAction Γ Y]
    {P : StableOpenPartition Γ Y} (c : OrbitQuotient Γ P) :
    orbitQuotientMap (le_refl P) c = c := by
  induction c using Quotient.inductionOn' with | _ p => simp
@[simp] theorem orbitQuotientMap_comp {Γ Y : Type*} [Group Γ] [TopologicalSpace Y] [MulAction Γ Y]
    {R P Q : StableOpenPartition Γ Y} (h₁ : R ≤ P) (h₂ : P ≤ Q) (c : OrbitQuotient Γ Q) :
    orbitQuotientMap h₁ (orbitQuotientMap h₂ c) = orbitQuotientMap (h₁.trans h₂) c := by
  induction c using Quotient.inductionOn' with | _ q => simp

theorem orbitQuotientMap_ncard_dvd {Γ Y : Type*} [Group Γ] [TopologicalSpace Y] [MulAction Γ Y]
    {P Q : StableOpenPartition Γ Y} (h : P ≤ Q) (C : OrbitQuotient Γ Q) :
    (MulAction.orbitRel.Quotient.orbit (orbitQuotientMap h C)).ncard ∣
      (MulAction.orbitRel.Quotient.orbit C).ncard := by
  induction C using Quotient.inductionOn' with | _ q =>
  simp only [orbitQuotientMap_mk, MulAction.orbitRel.Quotient.orbit_mk]
  rw [← MulAction.index_stabilizer, ← MulAction.index_stabilizer]
  exact Subgroup.index_dvd_of_le fun g hg ↦ by
    rw [MulAction.mem_stabilizer_iff] at hg ⊢; rw [← StableOpenPartition.ofLE_smul, hg]

theorem orbitQuotientMap_ncard_pos {Γ Y : Type*} [Group Γ] [TopologicalSpace Y] [MulAction Γ Y]
    {P : StableOpenPartition Γ Y} (C : OrbitQuotient Γ P) :
    0 < (MulAction.orbitRel.Quotient.orbit C).ncard := by
  induction C using Quotient.inductionOn' with | _ p =>
  rw [MulAction.orbitRel.Quotient.orbit_mk]
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨p, MulAction.mem_orbit_self p⟩

/-- Weighted transition map `σ_{P,Q} : R[Γ \ Q] →ₗ[R] R[Γ \ P]` compatible with
`R[Q]^Γ → R[P]^Γ`. -/
noncomputable def sigmaQR (R : Type*) [Ring R] {Γ Y : Type*} [Group Γ] [TopologicalSpace Y]
    [MulAction Γ Y] {P Q : StableOpenPartition Γ Y} (h : P ≤ Q) :
    (OrbitQuotient Γ Q →₀ R) →ₗ[R] (OrbitQuotient Γ P →₀ R) :=
  (finiteOrbitInvariantsEquiv R Γ P).symm.toLinearMap.comp <|
    (LinearMap.codRestrict (finsuppFixedPoints R Γ P)
      ((Finsupp.lmapDomain R R (StableOpenPartition.ofLE h)).comp
        (finsuppFixedPoints R Γ Q).subtype) fun ⟨f, hf⟩ g ↦ by
        simp only [LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply,
          Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
        have heq : (fun p : P ↦ g • p) ∘ StableOpenPartition.ofLE h =
            StableOpenPartition.ofLE h ∘ (fun q : Q ↦ g • q) :=
          funext fun q ↦ (StableOpenPartition.ofLE_smul h g q).symm
        change Finsupp.mapDomain ((fun p : P ↦ g • p) ∘ StableOpenPartition.ofLE h) f = _
        rw [heq, Finsupp.mapDomain_comp, hf g]).comp
      (finiteOrbitInvariantsEquiv R Γ Q).toLinearMap

theorem finiteOrbitInvariantsEquiv_comp_sigmaQR (R : Type*) [Ring R] {Γ Y : Type*} [Group Γ]
    [TopologicalSpace Y] [MulAction Γ Y] {P Q : StableOpenPartition Γ Y} (h : P ≤ Q)
    (l : OrbitQuotient Γ Q →₀ R) :
    ((finiteOrbitInvariantsEquiv R Γ P (sigmaQR R h l) : finsuppFixedPoints R Γ P) : P →₀ R) =
      Finsupp.mapDomain (StableOpenPartition.ofLE h)
        ((finiteOrbitInvariantsEquiv R Γ Q l : finsuppFixedPoints R Γ Q) : Q →₀ R) := by
  rw [sigmaQR, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

@[simp] theorem sigmaQR_refl (R : Type*) [Ring R] {Γ Y : Type*} [Group Γ] [TopologicalSpace Y]
    [MulAction Γ Y] {P : StableOpenPartition Γ Y} (l : OrbitQuotient Γ P →₀ R) :
    sigmaQR R (le_refl P) l = l := by
  apply (finiteOrbitInvariantsEquiv R Γ P).injective; ext p
  rw [finiteOrbitInvariantsEquiv_comp_sigmaQR]
  have : StableOpenPartition.ofLE (le_refl P) = id := funext OpenPartition.ofLE_refl
  rw [this, Finsupp.mapDomain_id]

theorem sigmaQR_comp (R : Type*) [Ring R] {Γ Y : Type*} [Group Γ] [TopologicalSpace Y]
    [MulAction Γ Y] {S P Q : StableOpenPartition Γ Y} (h₁ : S ≤ P) (h₂ : P ≤ Q)
    (l : OrbitQuotient Γ Q →₀ R) :
    sigmaQR R h₁ (sigmaQR R h₂ l) = sigmaQR R (h₁.trans h₂) l := by
  apply (finiteOrbitInvariantsEquiv R Γ S).injective; ext s
  rw [finiteOrbitInvariantsEquiv_comp_sigmaQR, finiteOrbitInvariantsEquiv_comp_sigmaQR,
    finiteOrbitInvariantsEquiv_comp_sigmaQR, ← Finsupp.mapDomain_comp]
  exact congrArg (fun g : Q → S ↦ Finsupp.mapDomain g _ s)
    (funext fun q ↦ OpenPartition.ofLE_ofLE h₁ h₂ q)

/-- Pushforward of an orbit-indicator sum along a `Γ`-equivariant map `π : X₁ → X₂`, scaled by
the ratio of orbit cardinalities. -/
theorem mapDomain_orbitElementSum_eq {R Γ X₁ X₂ : Type*} [Ring R] [Group Γ]
    [MulAction Γ X₁] [MulAction Γ X₂] (π : X₁ → X₂)
    (hsmul : ∀ (g : Γ) (x : X₁), π (g • x) = g • π x)
    (C : OrbitQuotient Γ X₁) (hC : (MulAction.orbitRel.Quotient.orbit C).Finite)
    (D : OrbitQuotient Γ X₂) (hD : (MulAction.orbitRel.Quotient.orbit D).Finite)
    (hmap : ∀ x : X₁, x ∈ MulAction.orbitRel.Quotient.orbit C →
      π x ∈ MulAction.orbitRel.Quotient.orbit D) :
    Finsupp.mapDomain π (orbitElementSum (R := R) C hC) =
      (((MulAction.orbitRel.Quotient.orbit C).ncard /
        (MulAction.orbitRel.Quotient.orbit D).ncard : ℕ) : R) • orbitElementSum (R := R) D hD := by
  classical
  have hDpos : 0 < (MulAction.orbitRel.Quotient.orbit D).ncard := (Set.ncard_pos hD).mpr <| by
    obtain ⟨x, hx⟩ : (MulAction.orbitRel.Quotient.orbit C).Nonempty := by
      induction C using Quotient.inductionOn' with | _ x => exact ⟨x, by simp⟩
    exact ⟨π x, hmap x hx⟩
  have hdvd : (MulAction.orbitRel.Quotient.orbit D).ncard ∣
      (MulAction.orbitRel.Quotient.orbit C).ncard := by
    induction C using Quotient.inductionOn' with | _ x₀ =>
    have hD_eq : D = Quotient.mk (MulAction.orbitRel Γ X₂) (π x₀) :=
      (MulAction.orbitRel.Quotient.mem_orbit.mp (hmap x₀ (by simp))).symm
    subst hD_eq
    rw [MulAction.orbitRel.Quotient.orbit_mk, MulAction.orbitRel.Quotient.orbit_mk,
      ← MulAction.index_stabilizer, ← MulAction.index_stabilizer]
    exact Subgroup.index_dvd_of_le fun g hg ↦ by
      rw [MulAction.mem_stabilizer_iff] at hg ⊢; rw [← hsmul, hg]
  let fNat : X₂ →₀ ℕ := Finsupp.mapDomain π (orbitElementSum (R := ℕ) C hC)
  have hfNat_inv : ∀ (g : Γ) (x₂ : X₂), fNat (g • x₂) = fNat x₂ := by
    rw [← mem_finsuppFixedPoints_iff_forall]; intro g; simp only [fNat, ← Finsupp.mapDomain_comp]
    have heq : (fun x ↦ g • x) ∘ π = π ∘ (fun x ↦ g • x) := funext fun x ↦ (hsmul g x).symm
    rw [heq, Finsupp.mapDomain_comp]; congr 1; exact orbitElementSum_mem_finsuppFixedPoints C hC g
  have hfNat_supp : ∀ x₂, x₂ ∉ MulAction.orbitRel.Quotient.orbit D → fNat x₂ = 0 := fun x₂ hx₂ ↦
    Finsupp.mapDomain_of_notMem_image_support fun ⟨x₁, hx₁, heq⟩ ↦ hx₂ <| heq ▸ hmap x₁ <| by
      simpa [orbitElementSum_apply] using Finsupp.mem_support_iff.mp hx₁
  obtain ⟨p₀, hp₀⟩ : (MulAction.orbitRel.Quotient.orbit D).Nonempty := by
    induction D using Quotient.inductionOn' with | _ p₀ => exact ⟨p₀, by simp⟩
  have hfNat_const : ∀ x₂ ∈ MulAction.orbitRel.Quotient.orbit D, fNat x₂ = fNat p₀ :=
    fun x₂ hx₂ ↦ by
      induction D using Quotient.inductionOn' with | _ p₁ =>
      obtain ⟨g₁, rfl⟩ := MulAction.mem_orbit_iff.mp hx₂
      obtain ⟨g₀, rfl⟩ := MulAction.mem_orbit_iff.mp hp₀
      rw [hfNat_inv g₁ p₁, hfNat_inv g₀ p₁]
  have hsum1 : fNat.sum (fun _ n ↦ n) = fNat p₀ * (MulAction.orbitRel.Quotient.orbit D).ncard := by
    have hsub : fNat.support ⊆ hD.toFinset := fun p hp ↦ by
      rw [hD.mem_toFinset]; by_contra hnp
      exact Finsupp.mem_support_iff.mp hp (hfNat_supp p hnp)
    rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ rfl),
      Finset.sum_congr rfl fun p hp ↦ hfNat_const p (hD.mem_toFinset.mp hp),
      Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card _ hD]
  have hsum2 : fNat.sum (fun _ n ↦ n) = (MulAction.orbitRel.Quotient.orbit C).ncard := by
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    have hsub : (orbitElementSum (R := ℕ) C hC).support = hC.toFinset := by
      ext q; simp [orbitElementSum_apply]
    have hsum_eq : (∑ q ∈ hC.toFinset, orbitElementSum (R := ℕ) C hC q) = ∑ _ ∈ hC.toFinset, 1 :=
      Finset.sum_congr rfl fun q hq ↦ by simp [orbitElementSum_apply, hC.mem_toFinset.mp hq]
    rw [Finsupp.sum, hsub, hsum_eq, Finset.sum_const, smul_eq_mul, mul_one,
      Set.ncard_eq_toFinset_card _ hC]
  have hfp₀ : fNat p₀ =
      (MulAction.orbitRel.Quotient.orbit C).ncard / (MulAction.orbitRel.Quotient.orbit D).ncard :=
    Nat.eq_of_mul_eq_mul_right hDpos (hsum1.symm.trans (hsum2.trans (Nat.div_mul_cancel hdvd).symm))
  have hfNat_eq : ∀ x₂, fNat x₂ = if x₂ ∈ MulAction.orbitRel.Quotient.orbit D then
      (MulAction.orbitRel.Quotient.orbit C).ncard /
        (MulAction.orbitRel.Quotient.orbit D).ncard else 0 := fun x₂ ↦ by
    split_ifs with h
    · exact (hfNat_const x₂ h).trans hfp₀
    · exact hfNat_supp x₂ h
  have hC_cast : orbitElementSum (R := R) C hC =
      (orbitElementSum (R := ℕ) C hC).mapRange Nat.cast Nat.cast_zero := by
    ext q; simp only [Finsupp.mapRange_apply, orbitElementSum_apply]; split_ifs <;> simp
  ext x₂
  rw [hC_cast, Finsupp.mapDomain_mapRange π (orbitElementSum (R := ℕ) C hC)
    Nat.cast Nat.cast_zero (fun _ _ ↦ Nat.cast_add _ _)]
  change (fNat x₂ : R) = (((MulAction.orbitRel.Quotient.orbit C).ncard /
    (MulAction.orbitRel.Quotient.orbit D).ncard : ℕ) : R) * orbitElementSum (R := R) D hD x₂
  rw [hfNat_eq, orbitElementSum_apply]; split_ifs <;> simp

theorem sigmaQR_single (R : Type*) [Ring R] {Γ Y : Type*} [Group Γ] [TopologicalSpace Y]
    [MulAction Γ Y] {P Q : StableOpenPartition Γ Y} (h : P ≤ Q) (C : OrbitQuotient Γ Q) :
    sigmaQR R h (Finsupp.single C 1) =
      Finsupp.single (orbitQuotientMap h C)
        (((MulAction.orbitRel.Quotient.orbit C).ncard /
          (MulAction.orbitRel.Quotient.orbit (orbitQuotientMap h C)).ncard : ℕ) : R) := by
  apply (finiteOrbitInvariantsEquiv R Γ P).injective; ext p
  rw [finiteOrbitInvariantsEquiv_comp_sigmaQR, finiteOrbitInvariantsEquiv_single]
  have hmap := mapDomain_orbitElementSum_eq (R := R) (StableOpenPartition.ofLE h)
    (StableOpenPartition.ofLE_smul h) C (Set.toFinite _) (orbitQuotientMap h C) (Set.toFinite _)
    fun q hq ↦ by rw [MulAction.orbitRel.Quotient.mem_orbit] at hq ⊢; rw [← hq]; rfl
  rw [hmap]
  classical
  simp only [Finsupp.smul_apply, smul_eq_mul, orbitElementSum_apply,
    finiteOrbitInvariantsEquiv_apply_coeff, Finsupp.single_apply]
  by_cases hp : p ∈ MulAction.orbitRel.Quotient.orbit (orbitQuotientMap h C)
  · simp [(MulAction.orbitRel.Quotient.mem_orbit.mp hp).symm]
  · have hne : orbitQuotientMap h C ≠ ⟦p⟧ := fun heq ↦
      hp (MulAction.orbitRel.Quotient.mem_orbit.mpr heq.symm)
    simp [hp, hne]

/-- Weighted projective limit `lim_Q R[Γ \ Q]` along the transition maps `sigmaQR`. -/
abbrev OrbitPermLimit (R : Type*) [Ring R] (Γ : Type*) [Group Γ] (Y : Type*)
    [TopologicalSpace Y] [MulAction Γ Y] :=
  DiscreteProjLimit R (fun Q : StableOpenPartition Γ Y ↦ OrbitQuotient Γ Q)
    (fun _ _ h ↦ sigmaQR R h)

/-- Forward `R`-linear map `OrbitPermLimit R Γ Y →ₗ[R] PermModuleInvariants R Γ Y`. -/
noncomputable def invariantsLimitToFun (R Γ Y : Type*) [Ring R] [Group Γ]
    [TopologicalSpace Y] [MulAction Γ Y] :
    OrbitPermLimit R Γ Y →ₗ[R] PermModuleInvariants R Γ Y where
  toFun x :=
    ⟨{ toFun := fun Q ↦ (finiteOrbitInvariantsEquiv R Γ Q (x.proj Q) : Q →₀ R)
       compat' := fun P Q h ↦ by
         simp only [Finsupp.lmapDomain_apply, ← finiteOrbitInvariantsEquiv_comp_sigmaQR,
           x.compat h] },
     fun g ↦ DiscreteProjLimit.ext fun Q ↦ by
       rw [PermModule.proj_groupSMul]
       exact (finiteOrbitInvariantsEquiv R Γ Q (x.proj Q)).2 g⟩
  map_add' _ _ := Subtype.ext (DiscreteProjLimit.ext fun Q ↦
    congrArg Subtype.val (map_add (finiteOrbitInvariantsEquiv R Γ Q) _ _))
  map_smul' _ _ := Subtype.ext (DiscreteProjLimit.ext fun Q ↦
    congrArg Subtype.val (map_smul (finiteOrbitInvariantsEquiv R Γ Q) _ _))

lemma proj_mem_finsuppFixedPoints {R Γ Y : Type*} [Ring R] [Group Γ] [TopologicalSpace Y]
    [MulAction Γ Y] (y : PermModuleInvariants R Γ Y) (Q : StableOpenPartition Γ Y) :
    y.1.proj Q ∈ finsuppFixedPoints R Γ Q := fun g ↦ by
  have hg := congrArg (DiscreteProjLimit.proj Q) (y.2 g)
  rw [PermModule.proj_groupSMul] at hg; exact hg

/-- Inverse `R`-linear map `PermModuleInvariants R Γ Y →ₗ[R] OrbitPermLimit R Γ Y`. -/
noncomputable def invariantsLimitInvFun (R Γ Y : Type*) [Ring R] [Group Γ]
    [TopologicalSpace Y] [MulAction Γ Y] :
    PermModuleInvariants R Γ Y →ₗ[R] OrbitPermLimit R Γ Y where
  toFun y :=
    { toFun := fun Q ↦ (finiteOrbitInvariantsEquiv R Γ Q).symm
        ⟨y.1.proj Q, proj_mem_finsuppFixedPoints y Q⟩
      compat' := fun P Q h ↦ by
        apply (finiteOrbitInvariantsEquiv R Γ P).injective; ext p
        have hQ : ((finiteOrbitInvariantsEquiv R Γ Q
            ((finiteOrbitInvariantsEquiv R Γ Q).symm
              ⟨y.1.proj Q, proj_mem_finsuppFixedPoints y Q⟩) :
              finsuppFixedPoints R Γ Q) : Q →₀ R) = y.1.proj Q :=
          congrArg Subtype.val ((finiteOrbitInvariantsEquiv R Γ Q).apply_symm_apply
            ⟨y.1.proj Q, proj_mem_finsuppFixedPoints y Q⟩)
        have hP : ((finiteOrbitInvariantsEquiv R Γ P
            ((finiteOrbitInvariantsEquiv R Γ P).symm
              ⟨y.1.proj P, proj_mem_finsuppFixedPoints y P⟩) :
              finsuppFixedPoints R Γ P) : P →₀ R) = y.1.proj P :=
          congrArg Subtype.val ((finiteOrbitInvariantsEquiv R Γ P).apply_symm_apply
            ⟨y.1.proj P, proj_mem_finsuppFixedPoints y P⟩)
        rw [finiteOrbitInvariantsEquiv_comp_sigmaQR, hQ, hP]
        have hc := y.1.compat h; simp only [Finsupp.lmapDomain_apply] at hc
        exact congrArg (fun u : P →₀ R ↦ u p) hc }
  map_add' x y := DiscreteProjLimit.ext fun Q ↦ by
    have hsum : (⟨(x + y).1.proj Q, proj_mem_finsuppFixedPoints (x + y) Q⟩ :
        finsuppFixedPoints R Γ Q) =
        ⟨x.1.proj Q, proj_mem_finsuppFixedPoints x Q⟩ +
          ⟨y.1.proj Q, proj_mem_finsuppFixedPoints y Q⟩ :=
      Subtype.ext (DiscreteProjLimit.proj_add Q x.1 y.1)
    change (finiteOrbitInvariantsEquiv R Γ Q).symm _ =
      (finiteOrbitInvariantsEquiv R Γ Q).symm _ + (finiteOrbitInvariantsEquiv R Γ Q).symm _
    rw [hsum, map_add]
  map_smul' r x := DiscreteProjLimit.ext fun Q ↦ by
    have hsm : (⟨(r • x).1.proj Q, proj_mem_finsuppFixedPoints (r • x) Q⟩ :
        finsuppFixedPoints R Γ Q) =
        r • ⟨x.1.proj Q, proj_mem_finsuppFixedPoints x Q⟩ :=
      Subtype.ext (DiscreteProjLimit.proj_smul Q r x.1)
    change (finiteOrbitInvariantsEquiv R Γ Q).symm _ =
      r • (finiteOrbitInvariantsEquiv R Γ Q).symm _
    rw [hsm, map_smul]

/-- Topological `R`-linear isomorphism `OrbitPermLimit R Γ Y ≃L[R] R[[Y]]^Γ`. -/
noncomputable def invariantsLimitEquiv (R Γ Y : Type*) [Ring R] [Group Γ] [TopologicalSpace Y]
    [MulAction Γ Y] : OrbitPermLimit R Γ Y ≃L[R] PermModuleInvariants R Γ Y :=
  let e : OrbitPermLimit R Γ Y ≃ₗ[R] PermModuleInvariants R Γ Y :=
    { __ := invariantsLimitToFun R Γ Y
      invFun := invariantsLimitInvFun R Γ Y
      left_inv := fun x ↦ DiscreteProjLimit.ext fun Q ↦
        (finiteOrbitInvariantsEquiv R Γ Q).symm_apply_apply (x.proj Q)
      right_inv := fun y ↦ Subtype.ext (DiscreteProjLimit.ext fun Q ↦
        congrArg Subtype.val ((finiteOrbitInvariantsEquiv R Γ Q).apply_symm_apply
          ⟨y.1.proj Q, proj_mem_finsuppFixedPoints y Q⟩)) }
  { __ := e
    continuous_toFun := by
      refine Continuous.subtype_mk (DiscreteProjLimit.continuous_iff.mpr fun Q ↦ ?_) _
      exact (DiscreteProjLimit.isLocallyConstant_proj (R := R)
        (D := fun P : StableOpenPartition Γ Y ↦ OrbitQuotient Γ P) Q).comp
          (fun l ↦ (finiteOrbitInvariantsEquiv R Γ Q l : Q →₀ R))
    continuous_invFun := by
      refine DiscreteProjLimit.continuous_iff.mpr fun Q ↦ ?_
      rw [IsLocallyConstant.iff_exists_open]; intro y
      refine ⟨Subtype.val ⁻¹' (DiscreteProjLimit.proj Q ⁻¹' {y.1.proj Q}),
        ((DiscreteProjLimit.isLocallyConstant_proj (R := R)
          (D := fun P : StableOpenPartition Γ Y ↦ (P : Type _)) Q).isOpen_fiber _).preimage
            continuous_subtype_val,
        rfl, fun z hz ↦ ?_⟩
      have hz' : z.1.proj Q = y.1.proj Q := hz
      change (finiteOrbitInvariantsEquiv R Γ Q).symm
          ⟨z.1.proj Q, proj_mem_finsuppFixedPoints z Q⟩ =
        (finiteOrbitInvariantsEquiv R Γ Q).symm
          ⟨y.1.proj Q, proj_mem_finsuppFixedPoints y Q⟩
      exact congrArg (finiteOrbitInvariantsEquiv R Γ Q).symm (Subtype.ext hz') }

@[simp] theorem proj_invariantsLimitEquiv {R Γ Y : Type*} [Ring R] [Group Γ] [TopologicalSpace Y]
    [MulAction Γ Y] (x : OrbitPermLimit R Γ Y) (Q : StableOpenPartition Γ Y) :
    (invariantsLimitEquiv R Γ Y x).1.proj Q =
      (finiteOrbitInvariantsEquiv R Γ Q (x.proj Q) : Q →₀ R) := rfl

theorem mem_orbitLimit_iff {p : ℕ} [Fact p.Prime] {R Γ Y : Type*} [Ring R] [CharP R p]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (hpro : TauCeti.IsProP p Γ) [TopologicalSpace Y] [CompactSpace Y] [MulAction Γ Y]
    [ContinuousSMul Γ Y] (x : ∀ Q : StableOpenPartition Γ Y, OrbitQuotient Γ Q →₀ R) :
    (∀ ⦃P Q : StableOpenPartition Γ Y⦄ (h : P ≤ Q), sigmaQR R h (x Q) = x P) ↔
      ∀ ⦃Q P : StableOpenPartition Γ Y⦄ (h : Q ≤ P) (C : OrbitQuotient Γ Q),
        x Q C = ∑ B ∈ by classical exact ((Fintype.ofFinite (OrbitQuotient Γ P)).elems.filter
          fun B ↦ orbitQuotientMap h B = C ∧
            (MulAction.orbitRel.Quotient.orbit B).ncard =
              (MulAction.orbitRel.Quotient.orbit C).ncard), x P B := by
  classical
  have hpow : ∀ (P : StableOpenPartition Γ Y) (B : OrbitQuotient Γ P),
      ∃ n : ℕ, (MulAction.orbitRel.Quotient.orbit B).ncard ∣ p ^ n := fun P B ↦ by
    induction B using Quotient.inductionOn' with | _ q =>
    rw [MulAction.orbitRel.Quotient.orbit_mk, ← MulAction.index_stabilizer]
    let K := TauCeti.openActionKernel Γ P
    have hKle : K.toSubgroup ≤ MulAction.stabilizer Γ q := fun g hg ↦
      TauCeti.openActionKernel_smul_eq_self Γ P ⟨g, hg⟩ q
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card (G := Γ ⧸ K.toSubgroup)).mp (TauCeti.isProP_iff.mp hpro K)
    exact ⟨n, (Subgroup.index_dvd_of_le hKle).trans (hn ▸ dvd_rfl)⟩
  have hsigma : ∀ {Q P : StableOpenPartition Γ Y} (h : Q ≤ P) (l : OrbitQuotient Γ P →₀ R)
      (C : OrbitQuotient Γ Q),
      sigmaQR R h l C = ∑ B ∈ ((Fintype.ofFinite (OrbitQuotient Γ P)).elems.filter
        fun B ↦ orbitQuotientMap h B = C ∧
          (MulAction.orbitRel.Quotient.orbit B).ncard =
            (MulAction.orbitRel.Quotient.orbit C).ncard), l B := by
    intro Q P h l C; let _ := Fintype.ofFinite (OrbitQuotient Γ P)
    have hl : l = ∑ B ∈ Finset.univ, l B • Finsupp.single B (1 : R) := by
      ext B; simp
    conv_lhs => rw [hl]
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    simp only [map_smul, sigmaQR_single, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hBC : orbitQuotientMap h B = C
    · rw [ite_eq_left_iff.mpr fun hne ↦ (hne hBC).elim]
      by_cases hcard : (MulAction.orbitRel.Quotient.orbit B).ncard =
          (MulAction.orbitRel.Quotient.orbit C).ncard
      · simp [hBC, hcard, Nat.div_self (orbitQuotientMap_ncard_pos _)]
      · have hnot : ¬ (orbitQuotientMap h B = C ∧
            (MulAction.orbitRel.Quotient.orbit B).ncard =
              (MulAction.orbitRel.Quotient.orbit C).ncard) := fun h' ↦ hcard h'.2
        rw [ite_eq_right_iff.mpr fun h' ↦ (hnot h').elim]
        have hdvd := hBC ▸ orbitQuotientMap_ncard_dvd h B
        obtain ⟨n, hn⟩ := hpow P B
        obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Fact.out).mp ((Nat.div_dvd_of_dvd hdvd).trans hn)
        have hm0 : m ≠ 0 := fun h0 ↦ hcard <| by
          have h1 : (MulAction.orbitRel.Quotient.orbit B).ncard /
              (MulAction.orbitRel.Quotient.orbit C).ncard = 1 := by simpa [h0] using hm
          rw [← Nat.div_mul_cancel hdvd, h1, one_mul]
        have hdvd_p : p ∣ (MulAction.orbitRel.Quotient.orbit B).ncard /
            (MulAction.orbitRel.Quotient.orbit (orbitQuotientMap h B)).ncard := by
          rw [hBC, hm]; exact dvd_pow_self p hm0
        rw [(CharP.cast_eq_zero_iff R p _).mpr hdvd_p, mul_zero]
    · simp [hBC]
  refine ⟨fun h Q P hQP C ↦ ?_,
    fun h Q P hQP ↦ Finsupp.ext fun C ↦ (hsigma hQP (x P) C).trans (h hQP C).symm⟩
  rw [← h hQP, hsigma hQP (x P) C]

/-- Discrete orbit-sum map into the weighted projective limit `OrbitPermLimit R Γ Y`. -/
noncomputable def orbitLimitDiscreteMap (R Γ Y : Type*) [Ring R] [Group Γ] [TopologicalSpace Y]
    [MulAction Γ Y] :
    (OrbitQuotient Γ (finiteOrbitSet Γ Y) →₀ R) →ₗ[R] OrbitPermLimit R Γ Y :=
  (invariantsLimitEquiv R Γ Y).symm.toLinearMap.comp (orbitSumMap R Γ Y)

@[simp] theorem orbitLimitDiscreteMap_apply {R Γ Y : Type*} [Ring R] [Group Γ] [TopologicalSpace Y]
    [MulAction Γ Y] (l : OrbitQuotient Γ (finiteOrbitSet Γ Y) →₀ R) :
    orbitLimitDiscreteMap R Γ Y l = (invariantsLimitEquiv R Γ Y).symm (orbitSumMap R Γ Y l) :=
  rfl

theorem denseRange_orbitLimitDiscreteMap {p : ℕ} [Fact p.Prime] {R Γ Y : Type*} [Ring R]
    [CharP R p] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (hpro : TauCeti.IsProP p Γ) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y] :
    DenseRange (orbitLimitDiscreteMap R Γ Y) := by
  classical
  refine DiscreteProjLimit.isDense_of_forall_proj_eq fun x R₀ ↦ ?_
  let mkOrb (y : finiteOrbitSet Γ Y) : OrbitQuotient Γ (finiteOrbitSet Γ Y) :=
    Quotient.mk (MulAction.orbitRel Γ _) y
  have hsingle : ∀ D₀ ∈ (x.proj R₀).support,
      ∃ yD : finiteOrbitSet Γ Y,
        (orbitLimitDiscreteMap R Γ Y (Finsupp.single (mkOrb yD) 1)).proj R₀ =
          Finsupp.single D₀ 1 := by
    intro D₀ hD₀; have hxD₀ : x.proj R₀ D₀ ≠ 0 := Finsupp.mem_support_iff.mp hD₀
    let I := {Q : StableOpenPartition Γ Y // R₀ ≤ Q}
    let S (Q : I) : Type _ :=
      {C : OrbitQuotient Γ Q.1 // orbitQuotientMap Q.2 C = D₀ ∧
        (MulAction.orbitRel.Quotient.orbit C).ncard =
          (MulAction.orbitRel.Quotient.orbit D₀).ncard}
    have hSne (Q : I) : Nonempty (S Q) := by
      have hcur := (mem_orbitLimit_iff hpro x.toFun).mp x.compat' Q.2 D₀
      by_contra! hemp
      have hfilt : ((Fintype.ofFinite (OrbitQuotient Γ Q.1)).elems.filter
          fun B ↦ orbitQuotientMap Q.2 B = D₀ ∧
            (MulAction.orbitRel.Quotient.orbit B).ncard =
              (MulAction.orbitRel.Quotient.orbit D₀).ncard) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun B _ hB ↦ hemp.false ⟨B, hB⟩
      rw [hfilt, Finset.sum_empty] at hcur; exact hxD₀ hcur
    let _ (Q : I) : TopologicalSpace (S Q) := ⊥
    have _ (Q : I) : DiscreteTopology (S Q) := ⟨rfl⟩
    have _ (Q : I) : Finite (S Q) := Subtype.finite
    have _ (Q : I) : CompactSpace (S Q) := Finite.compactSpace
    let mapS {Q₁ Q₂ : I} (h : Q₁.1 ≤ Q₂.1) (c : S Q₂) : S Q₁ :=
      ⟨orbitQuotientMap h c.1, by
        refine ⟨by rw [orbitQuotientMap_comp]; exact c.2.1, ?_⟩
        have hd1 := orbitQuotientMap_ncard_dvd h c.1
        have hd2 := orbitQuotientMap_ncard_dvd Q₁.2 (orbitQuotientMap h c.1)
        rw [orbitQuotientMap_comp, c.2.1] at hd2
        have hnc := c.2.2; rw [hnc] at hd1; exact Nat.dvd_antisymm hd1 hd2⟩
    let K (Q₀ : I) : Set (∀ Q : I, S Q) := {f | ∀ Q (h : Q.1 ≤ Q₀.1), mapS h (f Q₀) = f Q}
    have hK_dir : Directed (· ⊇ ·) K := fun Q₁ Q₂ ↦
      ⟨⟨Q₁.1 ⊔ Q₂.1, Q₁.2.trans le_sup_left⟩,
        fun f hf Q h ↦ Subtype.ext (by
          have h1 := congrArg Subtype.val (hf Q (h.trans le_sup_left))
          have h2 := congrArg Subtype.val (hf Q₁ le_sup_left)
          dsimp [mapS] at *; rw [← h1, ← h2, orbitQuotientMap_comp]),
        fun f hf Q h ↦ Subtype.ext (by
          have h1 := congrArg Subtype.val (hf Q (h.trans le_sup_right))
          have h2 := congrArg Subtype.val (hf Q₂ le_sup_right)
          dsimp [mapS] at *; rw [← h1, ← h2, orbitQuotientMap_comp])⟩
    have hK_ne (Q₀ : I) : (K Q₀).Nonempty := by
      let pick (Q : I) : S Q := Classical.choice (hSne Q)
      refine ⟨fun Q ↦ if h : Q.1 ≤ Q₀.1 then mapS h (pick Q₀) else pick Q, fun Q h ↦ ?_⟩
      dsimp only
      split_ifs with h1
      · exact Subtype.ext (by dsimp [mapS]; rw [orbitQuotientMap_comp])
      · exact (h1 (le_refl Q₀.1)).elim
    have hK_cl (Q₀ : I) : IsClosed (K Q₀) := by
      have hK_eq : K Q₀ = ⋂ (Q : I) (h : Q.1 ≤ Q₀.1), {f | mapS h (f Q₀) = f Q} := by ext; simp [K]
      rw [hK_eq]
      exact isClosed_iInter fun Q ↦ isClosed_iInter fun h ↦ isClosed_eq
        ((continuous_of_discreteTopology (f := mapS h)).comp (continuous_apply Q₀))
          (continuous_apply Q)
    have _ : Nonempty I := ⟨⟨R₀, le_rfl⟩⟩
    obtain ⟨C, hC⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      K hK_dir hK_ne (fun Q₀ ↦ (hK_cl Q₀).isCompact) hK_cl
    obtain ⟨P₀, hP₀⟩ : (MulAction.orbitRel.Quotient.orbit D₀).Nonempty := by
      induction D₀ using Quotient.inductionOn' with | _ p₀ => exact ⟨p₀, by simp⟩
    have hD_eq : D₀ = Quotient.mk (MulAction.orbitRel Γ R₀) P₀ :=
      (MulAction.orbitRel.Quotient.mem_orbit.mp hP₀).symm
    have hbij : ∀ Q : I, Set.BijOn (StableOpenPartition.ofLE Q.2)
        (MulAction.orbitRel.Quotient.orbit (C Q).1)
          (MulAction.orbitRel.Quotient.orbit D₀) := fun Q ↦ by
      let f_orb : (MulAction.orbitRel.Quotient.orbit (C Q).1) →
          (MulAction.orbitRel.Quotient.orbit D₀) := fun q ↦ ⟨StableOpenPartition.ofLE Q.2 q.1, by
        have h1 := (C Q).2.1; have hq := MulAction.orbitRel.Quotient.mem_orbit.mp q.2
        rw [MulAction.orbitRel.Quotient.mem_orbit]
        exact (congrArg (orbitQuotientMap Q.2) hq).trans h1⟩
      have hf_surj : Function.Surjective f_orb := by
        rintro ⟨p, hp⟩
        obtain ⟨q₀, hq₀⟩ : (MulAction.orbitRel.Quotient.orbit (C Q).1).Nonempty := by
          induction (C Q).1 using Quotient.inductionOn' with | _ q₀ => exact ⟨q₀, by simp⟩
        have hp0 : Quotient.mk (MulAction.orbitRel Γ R₀)
            (StableOpenPartition.ofLE Q.2 q₀) = D₀ := by
          rw [← (C Q).2.1, ← MulAction.orbitRel.Quotient.mem_orbit.mp hq₀]; rfl
        have hrel : MulAction.orbitRel Γ R₀ (StableOpenPartition.ofLE Q.2 q₀) p :=
          Quotient.exact (hp0.trans (MulAction.orbitRel.Quotient.mem_orbit.mp hp).symm)
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hrel)
        refine ⟨⟨g⁻¹ • q₀, MulAction.orbitRel.Quotient.mem_orbit.mpr
          ((Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g⁻¹, rfl⟩)).trans
            (MulAction.orbitRel.Quotient.mem_orbit.mp hq₀))⟩,
          Subtype.ext (by change StableOpenPartition.ofLE Q.2 (g⁻¹ • q₀) = p
                          rw [StableOpenPartition.ofLE_smul, inv_smul_eq_iff]; exact hg.symm)⟩
      have _ : Finite (MulAction.orbitRel.Quotient.orbit (C Q).1) := inferInstance
      have _ : Finite (MulAction.orbitRel.Quotient.orbit D₀) := inferInstance
      let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient.orbit (C Q).1)
      let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient.orbit D₀)
      have hcard : Fintype.card (MulAction.orbitRel.Quotient.orbit (C Q).1) =
          Fintype.card (MulAction.orbitRel.Quotient.orbit D₀) := by
        have hnc : Nat.card (MulAction.orbitRel.Quotient.orbit (C Q).1) =
            Nat.card (MulAction.orbitRel.Quotient.orbit D₀) := by
          simpa [Set.ncard_def] using (C Q).2.2
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hnc]
      have hf_bij := (Fintype.bijective_iff_surjective_and_card f_orb).mpr ⟨hf_surj, hcard⟩
      refine ⟨fun q hq ↦ (f_orb ⟨q, hq⟩).2, fun q₁ hq₁ q₂ hq₂ heq ↦ ?_, fun p hp ↦ ?_⟩
      · exact congrArg Subtype.val (hf_bij.1 (Subtype.ext heq : f_orb ⟨q₁, hq₁⟩ = f_orb ⟨q₂, hq₂⟩))
      · obtain ⟨⟨q, hq⟩, hfq⟩ := hf_bij.2 ⟨p, hp⟩; exact ⟨q, hq, congrArg Subtype.val hfq⟩
    have hP_ex : ∀ Q : I, ∃ q, q ∈ MulAction.orbitRel.Quotient.orbit (C Q).1 ∧
        StableOpenPartition.ofLE Q.2 q = P₀ := fun Q ↦ (hbij Q).surjOn hP₀
    have hP_uniq : ∀ Q : I, ∀ q₁ q₂, q₁ ∈ MulAction.orbitRel.Quotient.orbit (C Q).1 →
        q₂ ∈ MulAction.orbitRel.Quotient.orbit (C Q).1 →
        StableOpenPartition.ofLE Q.2 q₁ = P₀ → StableOpenPartition.ofLE Q.2 q₂ = P₀ → q₁ = q₂ :=
      fun Q q₁ q₂ hq₁ hq₂ h₁ h₂ ↦ (hbij Q).injOn hq₁ hq₂ (h₁.trans h₂.symm)
    let P_fn (Q : I) : Q.1 := Classical.choose (hP_ex Q)
    have hP_mem (Q : I) : P_fn Q ∈ MulAction.orbitRel.Quotient.orbit (C Q).1 :=
      (Classical.choose_spec (hP_ex Q)).1
    have hP_proj (Q : I) : StableOpenPartition.ofLE Q.2 (P_fn Q) = P₀ :=
      (Classical.choose_spec (hP_ex Q)).2
    have hP_compat : ∀ {Q₁ Q₂ : I} (h : Q₁.1 ≤ Q₂.1),
        StableOpenPartition.ofLE h (P_fn Q₂) = P_fn Q₁ := fun {Q₁ Q₂} h ↦ by
      refine hP_uniq Q₁ _ _ ?_ (hP_mem Q₁) ?_ (hP_proj Q₁)
      · have hC_eq : (C Q₁).1 = orbitQuotientMap h (C Q₂).1 := by
          have := Set.mem_iInter.mp hC Q₂ Q₁ h; exact (congrArg Subtype.val this).symm
        rw [hC_eq, MulAction.orbitRel.Quotient.mem_orbit]
        have hm2 := MulAction.orbitRel.Quotient.mem_orbit.mp (hP_mem Q₂)
        rw [← hm2]; rfl
      · change OpenPartition.ofLE Q₁.2 (OpenPartition.ofLE h (P_fn Q₂)) = P₀
        rw [OpenPartition.ofLE_ofLE]; exact hP_proj Q₂
    have hdir_P : Directed (· ⊇ ·) (fun Q : I ↦ (P_fn Q : Set Y)) := fun Q₁ Q₂ ↦
      ⟨⟨Q₁.1 ⊔ Q₂.1, Q₁.2.trans le_sup_left⟩,
        (OpenPartition.ofLE_eq_iff _).mp (hP_compat le_sup_left),
        (OpenPartition.ofLE_eq_iff _).mp (hP_compat le_sup_right)⟩
    obtain ⟨yD, hyD⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun Q : I ↦ (P_fn Q : Set Y)) hdir_P (fun Q ↦ Q.1.nonempty_mem _ (P_fn Q).2)
      (fun Q ↦ (Q.1.isClopen_mem _ (P_fn Q).2).isClosed.isCompact)
      (fun Q ↦ (Q.1.isClopen_mem _ (P_fn Q).2).isClosed)
    have hy_proj : ∀ Q : I, Q.1.proj yD = P_fn Q := fun Q ↦
      StableOpenPartition.proj_eq_iff.mpr (Set.mem_iInter.mp hyD Q)
    have hPR : R₀.proj yD = P₀ := by
      change R₀.toOpenPartition.proj yD = P₀
      rw [← OpenPartition.ofLE_proj (le_refl R₀)]
      change StableOpenPartition.ofLE (le_refl R₀) (R₀.proj yD) = P₀
      rw [hy_proj ⟨R₀, le_rfl⟩, hP_proj]
    have hstab : MulAction.stabilizer Γ yD = clopenStabilizer Γ (P₀ : Set Y) := by
      ext g; rw [MulAction.mem_stabilizer_iff, mem_clopenStabilizer_iff]
      refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
      · have := congrArg (fun z ↦ R₀.proj z) hg; rw [R₀.proj_smul, hPR] at this
        exact congrArg Subtype.val this
      · have hQ_fix : ∀ Q : I, g • P_fn Q = P_fn Q := fun Q ↦ by
          refine hP_uniq Q _ _ ?_ (hP_mem Q) ?_ (hP_proj Q)
          · rw [MulAction.orbitRel.Quotient.mem_orbit]
            exact (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)).trans
              (MulAction.orbitRel.Quotient.mem_orbit.mp (hP_mem Q))
          · rw [StableOpenPartition.ofLE_smul, hP_proj]; exact Subtype.ext hg
        refine (profiniteSetEquivLimitStableOpenPartition Γ Y).injective
          (Subtype.ext (funext fun Q ↦ ?_))
        let Q' : I := ⟨R₀ ⊔ Q, le_sup_left⟩
        have hgQ' : Q'.1.proj (g • yD) = Q'.1.proj yD := by
          rw [Q'.1.proj_smul, hy_proj Q', hQ_fix Q']
        have hQ := congrArg (StableOpenPartition.ofLE (le_sup_right : Q ≤ R₀ ⊔ Q)) hgQ'
        dsimp only [Q'] at hQ
        rw [StableOpenPartition.ofLE_proj, StableOpenPartition.ofLE_proj, Q.proj_smul] at hQ
        rw [profiniteSetEquivLimitStableOpenPartition_apply,
          profiniteSetEquivLimitStableOpenPartition_apply, Q.proj_smul]
        exact hQ
    have hyD_fin : yD ∈ finiteOrbitSet Γ Y := by
      rw [mem_finiteOrbitSet, finiteOrbitPoints_eq_iUnion_fixedPoints_openSubgroup, Set.mem_iUnion]
      refine ⟨clopenStabilizerOpen Γ P₀.1 (R₀.isClopen_mem P₀.1 P₀.2), fun h ↦ ?_⟩
      have hg_mem : (h : Γ) ∈ MulAction.stabilizer Γ yD := by rw [hstab]; exact h.2
      exact MulAction.mem_stabilizer_iff.mpr (MulAction.mem_stabilizer_iff.mp hg_mem)
    refine ⟨⟨yD, hyD_fin⟩, ?_⟩
    apply (finiteOrbitInvariantsEquiv R Γ R₀).injective; ext r₀
    have hmap := mapDomain_orbitElementSum_eq (R := R) (fun y : finiteOrbitSet Γ Y ↦ R₀.proj y.1)
      (fun g y ↦ R₀.proj_smul g y.1) (Quotient.mk (MulAction.orbitRel Γ _) ⟨yD, hyD_fin⟩)
      (finiteOrbitSet_orbit_finite _) D₀ (Set.toFinite _) fun y hy ↦ by
        rw [MulAction.orbitRel.Quotient.mem_orbit] at hy ⊢
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
          (MulAction.orbitRel_apply.mp (Quotient.exact hy))
        have hy_val : y.1 = g • yD := (congrArg Subtype.val hg).symm
        rw [hD_eq, ← hPR, hy_val, R₀.proj_smul]
        exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)
    have hcard_eq : (MulAction.orbitRel.Quotient.orbit
        (Quotient.mk (MulAction.orbitRel Γ _) (⟨yD, hyD_fin⟩ : finiteOrbitSet Γ Y))).ncard =
        (MulAction.orbitRel.Quotient.orbit D₀).ncard := by
      rw [hD_eq, MulAction.orbitRel.Quotient.orbit_mk, MulAction.orbitRel.Quotient.orbit_mk,
        ← MulAction.index_stabilizer, ← MulAction.index_stabilizer]
      have hstab_sub : MulAction.stabilizer Γ (⟨yD, hyD_fin⟩ : finiteOrbitSet Γ Y) =
          MulAction.stabilizer Γ yD := SubMulAction.stabilizer_of_subMul _
      have hstab_P₀ : MulAction.stabilizer Γ P₀ = clopenStabilizer Γ (P₀ : Set Y) := by
        ext g; simp [MulAction.mem_stabilizer_iff, Subtype.ext_iff]
      rw [hstab_sub, hstab_P₀, hstab]
    rw [hcard_eq, Nat.div_self (orbitQuotientMap_ncard_pos D₀), Nat.cast_one, one_smul] at hmap
    have hinv_eq : ((finiteOrbitInvariantsEquiv R Γ R₀)
        ((orbitLimitDiscreteMap R Γ Y (Finsupp.single
          (Quotient.mk (MulAction.orbitRel Γ _) ⟨yD, hyD_fin⟩) 1)).proj R₀) : R₀ →₀ R) =
        (orbitSumMap R Γ Y (Finsupp.single
          (Quotient.mk (MulAction.orbitRel Γ _) ⟨yD, hyD_fin⟩) 1)).1.proj R₀ := by
      rw [orbitLimitDiscreteMap_apply]
      have h1 := congrArg (fun u : PermModuleInvariants R Γ Y ↦ u.1.proj R₀)
        ((invariantsLimitEquiv R Γ Y).apply_symm_apply
          (orbitSumMap R Γ Y (Finsupp.single
            (Quotient.mk (MulAction.orbitRel Γ _) ⟨yD, hyD_fin⟩) 1)))
      exact (proj_invariantsLimitEquiv _ R₀).symm.trans h1
    have hproj1 := congrArg (fun f : R₀ →₀ R ↦ f r₀) hinv_eq
    rw [proj_orbitSumMap, Finsupp.linearCombination_single, one_smul, hmap,
      ← finiteOrbitInvariantsEquiv_single] at hproj1
    exact hproj1
  choose yD hyD using fun D₀ : {D₀ // D₀ ∈ (x.proj R₀).support} ↦ hsingle D₀.1 D₀.2
  let l : OrbitQuotient Γ (finiteOrbitSet Γ Y) →₀ R :=
    ∑ D₀ ∈ (x.proj R₀).support.attach, x.proj R₀ D₀.1 • Finsupp.single (mkOrb (yD D₀)) (1 : R)
  refine ⟨orbitLimitDiscreteMap R Γ Y l, Set.mem_range_self l, ?_⟩
  have hproj_sum : (orbitLimitDiscreteMap R Γ Y l).proj R₀ =
      ∑ D₀ ∈ (x.proj R₀).support.attach,
        x.proj R₀ D₀.1 •
          (orbitLimitDiscreteMap R Γ Y (Finsupp.single (mkOrb (yD D₀)) 1)).proj R₀ := by
    change (DiscreteProjLimit.projHom R₀) (orbitLimitDiscreteMap R Γ Y l) = _
    simp only [l, map_sum, map_smul]; rfl
  rw [hproj_sum]; ext D
  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  calc ∑ D₀ ∈ (x.proj R₀).support.attach,
        x.proj R₀ D₀.1 * (orbitLimitDiscreteMap R Γ Y (Finsupp.single (mkOrb (yD D₀)) 1)).proj R₀ D
      = ∑ D₀ ∈ (x.proj R₀).support.attach, x.proj R₀ D₀.1 * (Finsupp.single D₀.1 (1 : R)) D := by
        refine Finset.sum_congr rfl fun D₀ _ ↦ by rw [hyD D₀]
    _ = x.proj R₀ D := by
        by_cases hD : D ∈ (x.proj R₀).support
        · rw [Finset.sum_eq_single ⟨D, hD⟩]
          · simp
          · intro D₀ _ hne
            have hneD : D₀.1 ≠ D := fun heq ↦ hne (Subtype.ext heq)
            rw [Finsupp.single_eq_of_ne hneD.symm, mul_zero]
          · intro hnot; exact (hnot (Finset.mem_attach _ ⟨D, hD⟩)).elim
        · rw [Finset.sum_eq_zero fun D₀ _ ↦ ?_]
          · exact (Finsupp.notMem_support_iff.mp hD).symm
          · have hneD : D₀.1 ≠ D := fun heq ↦ hD (heq ▸ D₀.2)
            rw [Finsupp.single_eq_of_ne hneD.symm, mul_zero]

theorem denseRange_orbitSumMap {p : ℕ} [Fact p.Prime] {R Γ Y : Type*} [Ring R] [CharP R p]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (hpro : TauCeti.IsProP p Γ) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y] :
    DenseRange (orbitSumMap R Γ Y) := by
  have heq : ⇑(orbitSumMap R Γ Y) = (invariantsLimitEquiv R Γ Y) ∘ (orbitLimitDiscreteMap R Γ Y) :=
    funext fun l ↦ by
      change orbitSumMap R Γ Y l = invariantsLimitEquiv R Γ Y (orbitLimitDiscreteMap R Γ Y l)
      rw [orbitLimitDiscreteMap_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [heq]
  exact (invariantsLimitEquiv R Γ Y).surjective.denseRange.comp
    (denseRange_orbitLimitDiscreteMap hpro) (invariantsLimitEquiv R Γ Y).continuous

end LimitAndDensity

end Papers.arxiv_2105_06128
