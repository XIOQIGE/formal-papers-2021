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

public import Mathlib.Algebra.Ring.Action.Submonoid
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.LocallyConstant.Basic
public import Papers.arxiv_2105_06128.ProfinitePermutation.Partitions

import Mathlib.Data.Finsupp.SMul
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Separation.Regular
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Profinite Permutation Modules and Pushforward Embeddings

Projective limits of discrete modules, the profinite permutation module `R[[Y]]`, invariant
submodules `R[[Y]]^Γ`, density of discrete `R[Y]`, and closed pushforward embeddings along
`Γ`-equivariant closed embeddings, proved in Lean with standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2105_06128

open Topology Filter Set
open scoped Pointwise

/-! ### Projective limits of discrete modules and profinite permutation modules -/

section DiscreteProjLimit

/-- Projective limit `lim_i R[D i]` of discrete free `R`-modules along transition maps `t`. -/
structure DiscreteProjLimit (R : Type*) [Ring R] {ι : Type*} [Preorder ι] (D : ι → Type*)
    (t : ∀ ⦃i j : ι⦄, i ≤ j → (D j →₀ R) →ₗ[R] (D i →₀ R)) where
  /-- Family of levelwise elements in `D i →₀ R`. -/
  toFun : ∀ i : ι, (D i →₀ R)
  /-- Compatibility along the transition maps `t`. -/
  compat' : ∀ ⦃i j : ι⦄ (h : i ≤ j), t h (toFun j) = toFun i

namespace DiscreteProjLimit
variable {R : Type*} [Ring R] {ι : Type*} [Preorder ι] {D : ι → Type*}
  {t : ∀ ⦃i j : ι⦄, i ≤ j → (D j →₀ R) →ₗ[R] (D i →₀ R)}

/-- Projection at index `i`. -/
abbrev proj (i : ι) (x : DiscreteProjLimit R D t) : D i →₀ R := x.toFun i
@[ext] theorem ext {x y : DiscreteProjLimit R D t} (h : ∀ i, x.proj i = y.proj i) : x = y := by
  cases x; cases y; congr; exact funext h
theorem toFun_injective : Function.Injective (toFun (R := R) (D := D) (t := t)) :=
  fun _ _ h ↦ ext (congrFun h)
@[simp] theorem compat {i j : ι} (h : i ≤ j) (x : DiscreteProjLimit R D t) :
    t h (x.proj j) = x.proj i := x.compat' h

noncomputable instance : Zero (DiscreteProjLimit R D t) := ⟨⟨0, fun _ _ _ ↦ by simp⟩⟩
noncomputable instance : Add (DiscreteProjLimit R D t) :=
  ⟨fun x y ↦ ⟨x.toFun + y.toFun, fun _ _ h ↦ by simp [map_add, x.compat' h, y.compat' h]⟩⟩
noncomputable instance : Neg (DiscreteProjLimit R D t) :=
  ⟨fun x ↦ ⟨-x.toFun, fun _ _ h ↦ by simp [map_neg, x.compat' h]⟩⟩
noncomputable instance : Sub (DiscreteProjLimit R D t) :=
  ⟨fun x y ↦ ⟨x.toFun - y.toFun, fun _ _ h ↦ by simp [map_sub, x.compat' h, y.compat' h]⟩⟩
noncomputable instance : SMul ℕ (DiscreteProjLimit R D t) :=
  ⟨fun n x ↦ ⟨n • x.toFun, fun _ _ h ↦ by simp [map_nsmul, x.compat' h]⟩⟩
noncomputable instance : SMul ℤ (DiscreteProjLimit R D t) :=
  ⟨fun n x ↦ ⟨n • x.toFun, fun _ _ h ↦ by simp [map_zsmul, x.compat' h]⟩⟩
noncomputable instance : AddCommGroup (DiscreteProjLimit R D t) :=
  toFun_injective.addCommGroup toFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
noncomputable instance : SMul R (DiscreteProjLimit R D t) :=
  ⟨fun r x ↦ ⟨r • x.toFun, fun _ _ h ↦ by simp [map_smul, x.compat' h]⟩⟩
noncomputable instance : Module R (DiscreteProjLimit R D t) :=
  toFun_injective.module R
    { toFun := toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

@[simp] theorem proj_zero (i : ι) : proj i (0 : DiscreteProjLimit R D t) = 0 := rfl
@[simp] theorem proj_add (i : ι) (x y : DiscreteProjLimit R D t) :
    proj i (x + y) = proj i x + proj i y := rfl
@[simp] theorem proj_smul (i : ι) (r : R) (x : DiscreteProjLimit R D t) :
    proj i (r • x) = r • proj i x := rfl

/-- `R`-linear projection at index `i`. -/
noncomputable def projHom (i : ι) : DiscreteProjLimit R D t →ₗ[R] (D i →₀ R) where
  toFun := proj i; map_add' := proj_add i; map_smul' := proj_smul i

theorem subsingleton_of_isEmpty (h : ∀ i, IsEmpty (D i)) :
    Subsingleton (DiscreteProjLimit R D t) :=
  ⟨fun _ _ ↦ ext fun i ↦ @Subsingleton.elim _ (@Finsupp.instSubsingleton _ _ _ (h i)) _ _⟩

noncomputable instance : TopologicalSpace (DiscreteProjLimit R D t) :=
  TopologicalSpace.induced (fun x : DiscreteProjLimit R D t ↦ x.toFun)
    (@Pi.topologicalSpace ι (fun i ↦ D i →₀ R) (fun _ ↦ ⊥))

theorem isInducing_toFun : @IsInducing (DiscreteProjLimit R D t) (∀ i : ι, D i →₀ R) _
    (@Pi.topologicalSpace ι (fun i ↦ D i →₀ R) (fun _ ↦ ⊥)) toFun :=
  let _ : ∀ i : ι, TopologicalSpace (D i →₀ R) := fun _ ↦ ⊥; ⟨rfl⟩
theorem isEmbedding_toFun : @IsEmbedding (DiscreteProjLimit R D t) (∀ i : ι, D i →₀ R) _
    (@Pi.topologicalSpace ι (fun i ↦ D i →₀ R) (fun _ ↦ ⊥)) toFun :=
  let _ : ∀ i : ι, TopologicalSpace (D i →₀ R) := fun _ ↦ ⊥; ⟨isInducing_toFun, toFun_injective⟩

theorem isLocallyConstant_proj (i : ι) :
    IsLocallyConstant (proj i : DiscreteProjLimit R D t → D i →₀ R) := by
  let _ : ∀ j : ι, TopologicalSpace (D j →₀ R) := fun _ ↦ ⊥
  have _ : DiscreteTopology (D i →₀ R) := ⟨rfl⟩
  rw [IsLocallyConstant.iff_continuous]; exact (continuous_apply i).comp isInducing_toFun.continuous

theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → DiscreteProjLimit R D t} :
    Continuous f ↔ ∀ i : ι, IsLocallyConstant fun z ↦ proj i (f z) := by
  let _ : ∀ j : ι, TopologicalSpace (D j →₀ R) := fun _ ↦ ⊥
  have _ : ∀ j : ι, DiscreteTopology (D j →₀ R) := fun _ ↦ ⟨rfl⟩
  rw [isInducing_toFun.continuous_iff, continuous_pi_iff]
  exact forall_congr' fun i ↦ (IsLocallyConstant.iff_continuous _).symm

instance : T2Space (DiscreteProjLimit R D t) := by
  let _ : ∀ j : ι, TopologicalSpace (D j →₀ R) := fun _ ↦ ⊥
  have _ : ∀ j : ι, DiscreteTopology (D j →₀ R) := fun _ ↦ ⟨rfl⟩
  exact isEmbedding_toFun.t2Space

instance : TotallyDisconnectedSpace (DiscreteProjLimit R D t) := by
  let _ : ∀ j : ι, TopologicalSpace (D j →₀ R) := fun _ ↦ ⊥
  have _ : ∀ j : ι, DiscreteTopology (D j →₀ R) := fun _ ↦ ⟨rfl⟩
  exact ⟨isEmbedding_toFun.isTotallyDisconnected
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

instance : IsTopologicalAddGroup (DiscreteProjLimit R D t) := by
  let _ : ∀ j : ι, TopologicalSpace (D j →₀ R) := fun _ ↦ ⊥
  have _ : ∀ j : ι, DiscreteTopology (D j →₀ R) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ j : ι, IsTopologicalAddGroup (D j →₀ R) := fun _ ↦ inferInstance
  let f : DiscreteProjLimit R D t →+ (∀ i : ι, D i →₀ R) :=
    { toFun := toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact isInducing_toFun.isTopologicalAddGroup f

instance : ContinuousConstSMul R (DiscreteProjLimit R D t) where
  continuous_const_smul r := continuous_iff.mpr fun i ↦ by
    change IsLocallyConstant ((fun v : D i →₀ R ↦ r • v) ∘ proj i)
    exact (isLocallyConstant_proj i).comp _

instance [TopologicalSpace R] [DiscreteTopology R] :
    ContinuousSMul R (DiscreteProjLimit R D t) where
  continuous_smul := by
    rw [continuous_iff]; intro i; rw [IsLocallyConstant.iff_exists_open]; rintro ⟨r, x⟩
    refine ⟨{r} ×ˢ (proj i ⁻¹' {proj i x}),
      (isOpen_discrete {r}).prod ((isLocallyConstant_proj i).isOpen_fiber _), ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨r', x'⟩ ⟨hr', hx'⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage] at hr' hx'; simp [proj_smul, hr', hx']

theorem isDense_of_forall_proj_eq {S : Set (DiscreteProjLimit R D t)}
    (hS : ∀ (x : DiscreteProjLimit R D t) (i : ι), ∃ y ∈ S, y.proj i = x.proj i)
    [IsDirected ι (· ≤ ·)] [Nonempty ι] : Dense S := by
  refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun x ↦
    mem_closure_iff_nhds.mpr fun U hU ↦ ?_)
  let _ : ∀ j : ι, TopologicalSpace (D j →₀ R) := fun _ ↦ ⊥
  rw [isInducing_toFun.nhds_eq_comap, Filter.mem_comap] at hU
  rcases hU with ⟨V, hV, hVU⟩; rw [nhds_pi, Filter.mem_pi'] at hV; rcases hV with ⟨I, u, hu, huV⟩
  have hI : ∃ i₀ : ι, ∀ i ∈ I, i ≤ i₀ := by
    classical
    clear huV
    induction I using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary ι, fun _ h ↦ by simp at h⟩
    | @insert a s _ ih =>
      obtain ⟨i₁, hi₁⟩ := ih; obtain ⟨i₀, ha, hi⟩ := IsDirected.directed (r := (· ≤ ·)) a i₁
      exact ⟨i₀, fun j hj ↦
        (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ ha) fun h ↦ (hi₁ j h).trans hi⟩
  obtain ⟨i₀, hi₀⟩ := hI; obtain ⟨y, hyS, hy⟩ := hS x i₀
  refine ⟨y, hVU (huV fun i hi ↦ ?_), hyS⟩
  have hyi : y.proj i = x.proj i := by rw [← y.compat (hi₀ i hi), hy, x.compat (hi₀ i hi)]
  change y.proj i ∈ u i; rw [hyi]; exact mem_of_mem_nhds (hu i)

end DiscreteProjLimit
end DiscreteProjLimit

section PermModule

/-- The profinite permutation `R[Γ]`-module `R[[Y]]` over a profinite `Γ`-space `Y`. -/
abbrev PermModule (R : Type*) [Ring R] (Γ : Type*) [Group Γ] (Y : Type*)
    [TopologicalSpace Y] [MulAction Γ Y] :=
  DiscreteProjLimit R (fun Q : StableOpenPartition Γ Y ↦ (Q : Type _))
    (fun _ _ h ↦ Finsupp.lmapDomain R R (StableOpenPartition.ofLE h))

namespace PermModule
variable {R : Type*} [Ring R] {Γ : Type*} [Group Γ] {Y : Type*}
  [TopologicalSpace Y] [MulAction Γ Y]

noncomputable instance : DistribMulAction Γ (PermModule R Γ Y) where
  smul g x := ⟨fun Q ↦ Finsupp.mapDomain (fun q : Q ↦ g • q) (x.proj Q), fun P Q h ↦ by
    simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    have heq : (StableOpenPartition.ofLE h : Q → P) ∘ (fun q : Q ↦ g • q) =
        (fun p : P ↦ g • p) ∘ StableOpenPartition.ofLE h :=
      funext fun q ↦ StableOpenPartition.ofLE_smul h g q
    have hcomp := x.compat h; simp only [Finsupp.lmapDomain_apply] at hcomp
    rw [heq, Finsupp.mapDomain_comp, hcomp]⟩
  one_smul x := DiscreteProjLimit.ext fun Q ↦ by
    have : (fun q : Q ↦ (1 : Γ) • q) = id := funext (one_smul Γ)
    change Finsupp.mapDomain (fun q : Q ↦ (1 : Γ) • q) (x.proj Q) = x.proj Q
    rw [this, Finsupp.mapDomain_id]
  mul_smul g₁ g₂ x := DiscreteProjLimit.ext fun Q ↦ by
    have : (fun q : Q ↦ (g₁ * g₂) • q) = (fun q : Q ↦ g₁ • q) ∘ (fun q : Q ↦ g₂ • q) :=
      funext fun q ↦ mul_smul g₁ g₂ q
    change Finsupp.mapDomain _ (x.proj Q) = Finsupp.mapDomain _ (Finsupp.mapDomain _ (x.proj Q))
    rw [this, Finsupp.mapDomain_comp]
  smul_zero g := DiscreteProjLimit.ext fun Q ↦ by
    change Finsupp.mapDomain (fun q : Q ↦ g • q) (DiscreteProjLimit.proj Q (0 : PermModule R Γ Y)) =
      DiscreteProjLimit.proj Q (0 : PermModule R Γ Y)
    simp
  smul_add g x y := DiscreteProjLimit.ext fun Q ↦ by
    change Finsupp.mapDomain (fun q : Q ↦ g • q) (x.proj Q + y.proj Q) = _
    rw [Finsupp.mapDomain_add]; rfl

@[simp] theorem proj_groupSMul (Q : StableOpenPartition Γ Y) (g : Γ) (x : PermModule R Γ Y) :
    (g • x).proj Q = Finsupp.mapDomain (fun q : Q ↦ g • q) (x.proj Q) := rfl

noncomputable instance : SMulCommClass Γ R (PermModule R Γ Y) where
  smul_comm g r x := DiscreteProjLimit.ext fun Q ↦ by
    change Finsupp.mapDomain (fun q : Q ↦ g • q) (r • x.proj Q) = r • _
    rw [Finsupp.mapDomain_smul]; rfl

noncomputable instance [IsEmpty Y] : Subsingleton (PermModule R Γ Y) :=
  DiscreteProjLimit.subsingleton_of_isEmpty fun Q ↦
    ⟨fun q ↦ (Q.nonempty_mem q.1 q.2).elim fun z _ ↦ IsEmpty.false z⟩

instance [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Y] [ContinuousSMul Γ Y] :
    ContinuousSMul Γ (PermModule R Γ Y) where
  continuous_smul := by
    rw [DiscreteProjLimit.continuous_iff]; intro Q; rw [IsLocallyConstant.iff_exists_open]
    rintro ⟨g₀, x₀⟩
    have hK : IsOpen ((MulAction.toPermHom Γ Q).ker : Set Γ) := TauCeti.isOpen_ker_toPermHom Γ Q
    let U : Set Γ := (fun g : Γ ↦ g₀⁻¹ * g) ⁻¹' ((MulAction.toPermHom Γ Q).ker : Set Γ)
    refine ⟨U ×ˢ ((fun x : PermModule R Γ Y ↦ x.proj Q) ⁻¹' {x₀.proj Q}),
      (hK.preimage (continuous_const.mul continuous_id)).prod
        ((DiscreteProjLimit.isLocallyConstant_proj Q).isOpen_fiber _), ⟨by simp [U], rfl⟩, ?_⟩
    rintro ⟨g, x⟩ ⟨hg, hx⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
    have hq : ∀ q : Q, g • q = g₀ • q := fun q ↦ by
      have hact : (g₀⁻¹ * g) • q = q := Equiv.congr_fun (MonoidHom.mem_ker.mp hg) q
      rw [mul_smul, inv_smul_eq_iff] at hact; exact hact
    change Finsupp.mapDomain (fun q : Q ↦ g • q) (x.proj Q) =
      Finsupp.mapDomain (fun q : Q ↦ g₀ • q) (x₀.proj Q)
    rw [hx]; exact Finsupp.mapDomain_congr fun q _ ↦ hq q

end PermModule

/-- Submodule of `Γ`-fixed elements `R[[Y]]^Γ` inside `R[[Y]]`. -/
noncomputable def PermModuleInvariants (R : Type*) [Ring R] (Γ : Type*) [Group Γ] (Y : Type*)
    [TopologicalSpace Y] [MulAction Γ Y] : Submodule R (PermModule R Γ Y) where
  __ := FixedPoints.addSubgroup Γ (PermModule R Γ Y)
  smul_mem' r x hx g := by rw [smul_comm, hx g]

@[simp] theorem mem_permModuleInvariants {R Γ Y : Type*} [Ring R] [Group Γ] [TopologicalSpace Y]
    [MulAction Γ Y] {x : PermModule R Γ Y} :
    x ∈ PermModuleInvariants R Γ Y ↔ ∀ g : Γ, g • x = x := Iff.rfl

theorem isClosed_permModuleInvariants {R Γ Y : Type*} [Ring R] [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [TopologicalSpace Y] [CompactSpace Y] [MulAction Γ Y]
    [ContinuousSMul Γ Y] : IsClosed (PermModuleInvariants R Γ Y : Set (PermModule R Γ Y)) := by
  have hset : (PermModuleInvariants R Γ Y : Set (PermModule R Γ Y)) =
      ⋂ g : Γ, {x : PermModule R Γ Y | g • x = x} := by ext x; simp
  rw [hset]; exact isClosed_iInter fun g ↦ isClosed_eq (continuous_const_smul g) continuous_id

/-- Canonical `R`-linear injection `R[Y] → R[[Y]]` from discrete free `R`-combinations. -/
noncomputable def permModuleDiscreteMap (R : Type*) [Ring R] (Γ : Type*) [Group Γ] (Y : Type*)
    [TopologicalSpace Y] [MulAction Γ Y] : (Y →₀ R) →ₗ[R] PermModule R Γ Y where
  toFun f :=
    { toFun := fun Q ↦ Finsupp.mapDomain Q.proj f
      compat' := fun P Q h ↦ by
        simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
        congr 1; exact funext (OpenPartition.ofLE_proj h) }
  map_add' _ _ := DiscreteProjLimit.ext fun _ ↦ Finsupp.mapDomain_add
  map_smul' r _ := DiscreteProjLimit.ext fun _ ↦ Finsupp.mapDomain_smul r _

@[simp] theorem proj_permModuleDiscreteMap {R Γ Y : Type*} [Ring R] [Group Γ] [TopologicalSpace Y]
    [MulAction Γ Y] (Q : StableOpenPartition Γ Y) (f : Y →₀ R) :
    (permModuleDiscreteMap R Γ Y f).proj Q = Finsupp.mapDomain Q.proj f := rfl

theorem permModuleDiscreteMap_smul {R Γ Y : Type*} [Ring R] [Group Γ] [TopologicalSpace Y]
    [MulAction Γ Y] (g : Γ) (f : Y →₀ R) :
    permModuleDiscreteMap R Γ Y (Finsupp.mapDomain (fun y ↦ g • y) f) =
      g • permModuleDiscreteMap R Γ Y f := by
  refine DiscreteProjLimit.ext fun Q ↦ ?_
  rw [proj_permModuleDiscreteMap, PermModule.proj_groupSMul, proj_permModuleDiscreteMap,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1; exact funext (Q.proj_smul g)

theorem exists_stableOpenPartition_injOn_finset {Γ Y : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y] (s : Finset Y) :
    ∃ Q : StableOpenPartition Γ Y, Set.InjOn Q.proj (s : Set Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, by simp⟩
  | @insert a s has ih =>
    obtain ⟨Q₀, hQ₀⟩ := ih
    have hev : ∀ b ∈ s, ∃ Qb : StableOpenPartition Γ Y, Qb.proj a ≠ Qb.proj b := fun b hb ↦ by
      have hne : a ≠ b := fun heq ↦ has (heq ▸ hb)
      have hfib := (profiniteSetEquivLimitStableOpenPartition Γ Y).injective.ne hne
      by_contra! hall; exact hfib (Subtype.ext (funext fun Q ↦ hall Q))
    choose Qb hQb using hev
    let Q := Q₀ ⊔ s.attach.sup fun b ↦ Qb b.1 b.2
    refine ⟨Q, fun x hx y hy hxy ↦ ?_⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exfalso
      have h1 : Qb y hy ≤ Q := le_sup_right.trans'
        (Finset.le_sup (f := fun b : {b // b ∈ s} ↦ Qb b.1 b.2) (Finset.mem_attach _ ⟨y, hy⟩))
      have h2 := congrArg (StableOpenPartition.ofLE h1) hxy
      rw [StableOpenPartition.ofLE_proj, StableOpenPartition.ofLE_proj] at h2; exact hQb y hy h2
    · exfalso
      have h1 : Qb x hx ≤ Q := le_sup_right.trans'
        (Finset.le_sup (f := fun b : {b // b ∈ s} ↦ Qb b.1 b.2) (Finset.mem_attach _ ⟨x, hx⟩))
      have h2 := congrArg (StableOpenPartition.ofLE h1) hxy
      rw [StableOpenPartition.ofLE_proj, StableOpenPartition.ofLE_proj] at h2
      exact hQb x hx h2.symm
    · have h2 := congrArg (StableOpenPartition.ofLE (le_sup_left : Q₀ ≤ Q)) hxy
      rw [StableOpenPartition.ofLE_proj, StableOpenPartition.ofLE_proj] at h2; exact hQ₀ hx hy h2

theorem permModuleDiscreteMap_injective {R Γ Y : Type*} [Ring R] [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y] :
    Function.Injective (permModuleDiscreteMap R Γ Y) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  obtain ⟨Q, hQ⟩ := exists_stableOpenPartition_injOn_finset (Γ := Γ) f.support; ext y
  by_cases hy : y ∈ f.support
  · have := congrArg (fun x : PermModule R Γ Y ↦ x.proj Q (Q.proj y)) hf
    rw [proj_permModuleDiscreteMap, DiscreteProjLimit.proj_zero, Finsupp.coe_zero, Pi.zero_apply,
      Finsupp.mapDomain_apply' (f.support : Set Y) f Subset.rfl hQ hy] at this
    exact this
  · exact Finsupp.notMem_support_iff.mp hy

theorem denseRange_permModuleDiscreteMap {R Γ Y : Type*} [Ring R] [Group Γ] [TopologicalSpace Y]
    [MulAction Γ Y] : DenseRange (permModuleDiscreteMap R Γ Y) := by
  refine DiscreteProjLimit.isDense_of_forall_proj_eq fun x Q ↦ ?_
  let sec : Q → Y := fun q ↦ Classical.choose (Q.nonempty_mem q.1 q.2)
  have hsec : Q.proj ∘ sec = id := funext fun q ↦
    StableOpenPartition.proj_eq_iff.mpr (Classical.choose_spec (Q.nonempty_mem q.1 q.2))
  refine ⟨permModuleDiscreteMap R Γ Y (Finsupp.mapDomain sec (x.proj Q)), Set.mem_range_self _, ?_⟩
  rw [proj_permModuleDiscreteMap, ← Finsupp.mapDomain_comp, hsec, Finsupp.mapDomain_id]

section Pushforward
variable {R : Type*} [Ring R] {Γ : Type*} [Group Γ] {Y' Y : Type*}
  [TopologicalSpace Y'] [TopologicalSpace Y] [MulAction Γ Y'] [MulAction Γ Y]

/-- Pullback of a `Γ`-stable open partition of `Y` along a continuous `Γ`-equivariant map
`f : Y' → Y`. -/
noncomputable def StableOpenPartition.comap (f : Y' → Y) (hf : Continuous f)
    (hsmul : ∀ (g : Γ) (y' : Y'), f (g • y') = g • f y')
    (Q : StableOpenPartition Γ Y) : StableOpenPartition Γ Y' := by
  classical
  refine
    { parts := (Q.parts.image fun q ↦ f ⁻¹' q).filter Set.Nonempty
      isClopen_mem := fun _ hp ↦ by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
        exact (Q.isClopen_mem q hq).preimage hf
      nonempty_mem := fun _ hp ↦ (Finset.mem_filter.mp hp).2
      pairwiseDisjoint := fun _ hp₁ _ hp₂ hne ↦ by
        obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp
          (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1
        obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp
          (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1
        exact Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ hne (congrArg (f ⁻¹' ·)
          (congrArg Subtype.val (Q.toOpenPartition.eq_of_mem_inter
            (p₁ := ⟨q₁, hq₁⟩) (p₂ := ⟨q₂, hq₂⟩) hy₁ hy₂)))
      iUnion_eq_univ := by
        ext y'; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop, Finset.mem_filter,
          Finset.mem_image]
        exact ⟨f ⁻¹' (Q.proj (f y') : Set Y),
          ⟨⟨(Q.proj (f y') : Set Y), (Q.proj (f y')).2, rfl⟩, ⟨y', Q.mem_proj (f y')⟩⟩,
          Q.mem_proj (f y')⟩
      smul_mem' := fun g _ hp ↦ by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
        obtain ⟨y', hy'⟩ := (Finset.mem_filter.mp hp).2
        have himg : g • (f ⁻¹' q) = f ⁻¹' (g • q) := by
          ext z'; simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage]
          rw [hsmul g⁻¹ z', ← Set.mem_smul_set_iff_inv_smul_mem]
        rw [himg]
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g • q, Q.smul_mem g hq, rfl⟩,
          ⟨g • y', himg ▸ Set.smul_mem_smul_set hy'⟩⟩ }

theorem StableOpenPartition.comap_mono {f : Y' → Y} (hf : Continuous f)
    (hsmul : ∀ (g : Γ) (y' : Y'), f (g • y') = g • f y')
    {P Q : StableOpenPartition Γ Y} (h : P ≤ Q) :
    Q.comap f hf hsmul ≥ P.comap f hf hsmul := by
  classical
  intro p' hp'
  change p' ∈ (Q.parts.image fun q ↦ f ⁻¹' q).filter Set.Nonempty at hp'
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp').1
  obtain ⟨y', hy'⟩ := (Finset.mem_filter.mp hp').2
  obtain ⟨r, hr, hqr⟩ := h q hq; refine ⟨f ⁻¹' r, ?_, Set.preimage_mono hqr⟩
  change f ⁻¹' r ∈ (P.parts.image fun p ↦ f ⁻¹' p).filter Set.Nonempty
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r, hr, rfl⟩, ⟨y', hqr hy'⟩⟩

/-- Canonical map from cells of `Q.comap f` to cells of `Q`. -/
noncomputable def StableOpenPartition.comapProj (f : Y' → Y) (hf : Continuous f)
    (hsmul : ∀ (g : Γ) (y' : Y'), f (g • y') = g • f y')
    (Q : StableOpenPartition Γ Y) (p' : Q.comap f hf hsmul) : Q :=
  Q.proj (f (Classical.choose ((Q.comap f hf hsmul).nonempty_mem p'.1 p'.2)))

theorem StableOpenPartition.preimage_comapProj_eq (f : Y' → Y) (hf : Continuous f)
    (hsmul : ∀ (g : Γ) (y' : Y'), f (g • y') = g • f y')
    (Q : StableOpenPartition Γ Y) (p' : Q.comap f hf hsmul) :
    f ⁻¹' (Q.comapProj f hf hsmul p' : Set Y) = (p' : Set Y') := by
  classical
  have hp' := p'.2
  change p'.1 ∈ (Q.parts.image fun q ↦ f ⁻¹' q).filter Set.Nonempty at hp'
  obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp').1
  have hmem := Classical.choose_spec ((Q.comap f hf hsmul).nonempty_mem p'.1 p'.2)
  have hmem' : Classical.choose ((Q.comap f hf hsmul).nonempty_mem p'.1 p'.2) ∈ f ⁻¹' q := by
    rw [hqp]; exact hmem
  have hproj : Q.comapProj f hf hsmul p' = ⟨q, hq⟩ := StableOpenPartition.proj_eq_iff.mpr hmem'
  rw [hproj, hqp]

theorem StableOpenPartition.comapProj_injective (f : Y' → Y) (hf : Continuous f)
    (hsmul : ∀ (g : Γ) (y' : Y'), f (g • y') = g • f y') (Q : StableOpenPartition Γ Y) :
    Function.Injective (Q.comapProj f hf hsmul) := fun p₁ p₂ h ↦ Subtype.ext <| by
  rw [← Q.preimage_comapProj_eq f hf hsmul p₁, ← Q.preimage_comapProj_eq f hf hsmul p₂, h]

theorem StableOpenPartition.comapProj_proj (f : Y' → Y) (hf : Continuous f)
    (hsmul : ∀ (g : Γ) (y' : Y'), f (g • y') = g • f y')
    (Q : StableOpenPartition Γ Y) (y' : Y') :
    Q.comapProj f hf hsmul ((Q.comap f hf hsmul).proj y') = Q.proj (f y') := by
  have hy' := (Q.comap f hf hsmul).mem_proj y'
  rw [← Q.preimage_comapProj_eq f hf hsmul ((Q.comap f hf hsmul).proj y')] at hy'
  exact (StableOpenPartition.proj_eq_iff.mpr hy').symm

theorem StableOpenPartition.comapProj_smul (f : Y' → Y) (hf : Continuous f)
    (hsmul : ∀ (g : Γ) (y' : Y'), f (g • y') = g • f y')
    (Q : StableOpenPartition Γ Y) (g : Γ) (p' : Q.comap f hf hsmul) :
    Q.comapProj f hf hsmul (g • p') = g • Q.comapProj f hf hsmul p' := by
  obtain ⟨y', hy'⟩ := (Q.comap f hf hsmul).nonempty_mem p'.1 p'.2
  have h1 : (Q.comap f hf hsmul).proj y' = p' := StableOpenPartition.proj_eq_iff.mpr hy'
  have h2 : (Q.comap f hf hsmul).proj (g • y') = g • p' :=
    StableOpenPartition.proj_eq_iff.mpr (Set.smul_mem_smul_set hy')
  rw [← h2, Q.comapProj_proj, hsmul, Q.proj_smul, ← Q.comapProj_proj, h1]

theorem StableOpenPartition.comapProj_ofLE (f : Y' → Y) (hf : Continuous f)
    (hsmul : ∀ (g : Γ) (y' : Y'), f (g • y') = g • f y')
    {P Q : StableOpenPartition Γ Y} (h : P ≤ Q) (p' : Q.comap f hf hsmul) :
    P.comapProj f hf hsmul
        (StableOpenPartition.ofLE (StableOpenPartition.comap_mono hf hsmul h) p') =
      StableOpenPartition.ofLE h (Q.comapProj f hf hsmul p') := by
  obtain ⟨y', hy'⟩ := (Q.comap f hf hsmul).nonempty_mem p'.1 p'.2
  have hq : (Q.comap f hf hsmul).proj y' = p' := StableOpenPartition.proj_eq_iff.mpr hy'
  rw [← hq]; change P.comapProj f hf hsmul (OpenPartition.ofLE _
    ((Q.comap f hf hsmul).toOpenPartition.proj y')) =
      OpenPartition.ofLE h (Q.comapProj f hf hsmul ((Q.comap f hf hsmul).proj y'))
  rw [OpenPartition.ofLE_proj, P.comapProj_proj, Q.comapProj_proj, OpenPartition.ofLE_proj]

/-- Continuous `R[Γ]`-linear pushforward `R[[Y']] → R[[Y]]` induced by a continuous
`Γ`-equivariant map `f : Y' → Y`. -/
noncomputable def permModuleMap
    (f : Y' → Y) (hf : Continuous f) (hsmul : ∀ (g : Γ) (y' : Y'), f (g • y') = g • f y') :
    PermModule R Γ Y' →ₗ[R] PermModule R Γ Y where
  toFun x' :=
    { toFun := fun Q ↦ Finsupp.mapDomain (Q.comapProj f hf hsmul) (x'.proj (Q.comap f hf hsmul))
      compat' := fun P Q h ↦ by
        simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
        have hcomp : (StableOpenPartition.ofLE h : Q → P) ∘ Q.comapProj f hf hsmul =
            P.comapProj f hf hsmul ∘
              StableOpenPartition.ofLE (StableOpenPartition.comap_mono hf hsmul h) :=
          funext fun p' ↦ (StableOpenPartition.comapProj_ofLE f hf hsmul h p').symm
        have hc := x'.compat (StableOpenPartition.comap_mono hf hsmul h)
        simp only [Finsupp.lmapDomain_apply] at hc
        rw [hcomp, Finsupp.mapDomain_comp, hc] }
  map_add' _ _ := DiscreteProjLimit.ext fun _ ↦ Finsupp.mapDomain_add
  map_smul' r _ := DiscreteProjLimit.ext fun _ ↦ Finsupp.mapDomain_smul r _

@[simp] theorem proj_permModuleMap (f : Y' → Y) (hf : Continuous f)
    (hsmul : ∀ (g : Γ) (y' : Y'), f (g • y') = g • f y')
    (Q : StableOpenPartition Γ Y) (x' : PermModule R Γ Y') :
    (permModuleMap f hf hsmul x').proj Q =
      Finsupp.mapDomain (Q.comapProj f hf hsmul) (x'.proj (Q.comap f hf hsmul)) := rfl

theorem permModuleMap_smul (f : Y' → Y) (hf : Continuous f)
    (hsmul : ∀ (g : Γ) (y' : Y'), f (g • y') = g • f y') (g : Γ) (x' : PermModule R Γ Y') :
    permModuleMap (R := R) f hf hsmul (g • x') = g • permModuleMap (R := R) f hf hsmul x' := by
  refine DiscreteProjLimit.ext fun Q ↦ ?_
  simp only [proj_permModuleMap, PermModule.proj_groupSMul, ← Finsupp.mapDomain_comp]
  congr 1; exact funext (Q.comapProj_smul f hf hsmul g)

theorem continuous_permModuleMap (f : Y' → Y) (hf : Continuous f)
    (hsmul : ∀ (g : Γ) (y' : Y'), f (g • y') = g • f y') :
    Continuous (permModuleMap (R := R) f hf hsmul) :=
  DiscreteProjLimit.continuous_iff.mpr fun Q ↦
    (DiscreteProjLimit.isLocallyConstant_proj (R := R)
      (D := fun P : StableOpenPartition Γ Y' ↦ (P : Type _)) (Q.comap f hf hsmul)).comp
        (Finsupp.mapDomain (Q.comapProj f hf hsmul))

theorem permModuleMap_comp_discrete (f : Y' → Y) (hf : Continuous f)
    (hsmul : ∀ (g : Γ) (y' : Y'), f (g • y') = g • f y') (u : Y' →₀ R) :
    permModuleMap f hf hsmul (permModuleDiscreteMap R Γ Y' u) =
      permModuleDiscreteMap R Γ Y (Finsupp.mapDomain f u) := by
  refine DiscreteProjLimit.ext fun Q ↦ ?_
  rw [proj_permModuleMap, proj_permModuleDiscreteMap, proj_permModuleDiscreteMap,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1; exact funext (Q.comapProj_proj f hf hsmul)

private theorem exists_isClopen_subset_disjoint [CompactSpace Y]
    [T2Space Y] [TotallyDisconnectedSpace Y] {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) : ∃ U : Set Y, IsClopen U ∧ A ⊆ U ∧ Disjoint U B := by
  classical
  have hfor : ∀ a ∈ A, ∃ U : Set Y, IsClopen U ∧ a ∈ U ∧ Disjoint U B := fun a ha ↦ by
    obtain ⟨U, hUcl, hUa, hUsub⟩ := exists_isClopen_mem_of_isOpen (isOpen_compl_iff.mpr hB)
      (Set.disjoint_left.mp hAB ha)
    exact ⟨U, hUcl, hUa, Set.subset_compl_iff_disjoint_right.mp hUsub⟩
  choose U hUcl haU hUB using hfor
  obtain ⟨t, _, htfin, htcov⟩ := hA.isCompact.elim_finite_subcover_image
    (b := A) (c := fun a ↦ if ha : a ∈ A then U a ha else ∅)
    (fun a ha ↦ by split_ifs; exact (hUcl a ha).isOpen)
    (fun a ha ↦ Set.mem_biUnion ha (by split_ifs; exact haU a ha))
  refine ⟨⋃ a ∈ htfin.toFinset, if ha : a ∈ A then U a ha else ∅, ?_, ?_, ?_⟩
  · exact isClopen_biUnion_finset fun a _ ↦ by
      split_ifs with ha
      · exact hUcl a ha
      · exact isClopen_empty
  · intro a ha; obtain ⟨b, hb, hba⟩ := Set.mem_iUnion₂.mp (htcov ha)
    exact Set.mem_iUnion₂.mpr ⟨b, htfin.mem_toFinset.mpr hb, hba⟩
  · simp only [Set.disjoint_iUnion_left]; intro a _; split_ifs with hba
    · exact hUB a hba
    · exact Set.empty_disjoint B

theorem exists_comap_refines_of_isClosedEmbedding [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [ContinuousSMul Γ Y]
    {f : Y' → Y} (hf_emb : IsClosedEmbedding f)
    (hsmul : ∀ (g : Γ) (y' : Y'), f (g • y') = g • f y') (P' : StableOpenPartition Γ Y') :
    ∃ Q : StableOpenPartition Γ Y, P' ≤ Q.comap f hf_emb.continuous hsmul := by
  classical
  have hsep : ∀ p' : P', ∃ U : Set Y, IsClopen U ∧ f '' (p' : Set Y') ⊆ U ∧
      Disjoint U (f '' (p' : Set Y')ᶜ) := fun p' ↦
    exists_isClopen_subset_disjoint (hf_emb.isClosedMap _ (P'.isClopen_mem p'.1 p'.2).isClosed)
      (hf_emb.isClosedMap _ (P'.isClopen_mem p'.1 p'.2).compl.isClosed)
      (Set.disjoint_image_of_injective hf_emb.injective disjoint_compl_right)
  choose U hUcl hfU hUdisj using hsep
  let _ : Fintype P' := Fintype.ofFinite _
  let V : P' → Set Y := fun p' ↦ U p' \ ⋃ (q' : P') (_ : q' ≠ p'), U q'
  have hVcl (p' : P') : IsClopen (V p') := (hUcl p').diff
    (isClopen_iUnion_of_finite fun q' ↦ isClopen_iUnion_of_finite fun _ ↦ hUcl q')
  have hfV (p' : P') : f '' (p' : Set Y') ⊆ V p' := by
    rintro y ⟨y', hy', rfl⟩; refine ⟨hfU p' ⟨y', hy', rfl⟩, ?_⟩
    simp only [Set.mem_iUnion, exists_prop]
    rintro ⟨q', hne, hyU⟩
    exact Set.disjoint_left.mp (hUdisj q') hyU
      ⟨y', fun hyq ↦ hne (P'.toOpenPartition.eq_of_mem_inter hyq hy'), rfl⟩
  have hVdisj : Pairwise (fun p₁ p₂ ↦ Disjoint (V p₁) (V p₂)) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ hy₂.2 (Set.mem_iUnion₂.mpr ⟨_, hne, hy₁.1⟩)
  let W : Set Y := (⋃ p' : P', V p')ᶜ
  let P0 : OpenPartition Y :=
    { parts := (insert W (Finset.univ.image V)).filter Set.Nonempty
      isClopen_mem := fun _ hs ↦ by
        rcases Finset.mem_insert.mp (Finset.mem_filter.mp hs).1 with rfl | hs'
        · exact (isClopen_iUnion_of_finite hVcl).compl
        · obtain ⟨p', _, rfl⟩ := Finset.mem_image.mp hs'; exact hVcl p'
      nonempty_mem := fun _ hs ↦ (Finset.mem_filter.mp hs).2
      pairwiseDisjoint := fun _ hs₁ _ hs₂ hne ↦ by
        rcases Finset.mem_insert.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs₁)).1 with
          rfl | hs₁' <;>
          rcases Finset.mem_insert.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs₂)).1 with
            rfl | hs₂'
        · exact (hne rfl).elim
        · obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hs₂'
          exact Set.disjoint_left.mpr fun _ hyW hyV ↦ hyW (Set.mem_iUnion.mpr ⟨p₂, hyV⟩)
        · obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hs₁'
          exact Set.disjoint_left.mpr fun _ hyV hyW ↦ hyW (Set.mem_iUnion.mpr ⟨p₁, hyV⟩)
        · obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hs₁'
          obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hs₂'
          exact hVdisj fun h ↦ hne (congrArg V h)
      iUnion_eq_univ := by
        ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop, Finset.mem_filter,
          Finset.mem_insert, Finset.mem_image]
        by_cases h : ∃ p' : P', y ∈ V p'
        · obtain ⟨p', hp'⟩ := h; exact ⟨V p', ⟨Or.inr ⟨p', Finset.mem_univ _, rfl⟩, ⟨y, hp'⟩⟩, hp'⟩
        · exact ⟨W, ⟨Or.inl rfl, ⟨y, by simpa [W] using h⟩⟩, by simpa [W] using h⟩ }
  obtain ⟨Q, hQ⟩ := exists_stableOpenPartition_refines (Γ := Γ) P0
  refine ⟨Q, fun p hf_mem ↦ ?_⟩
  change p ∈ (Q.parts.image fun q ↦ f ⁻¹' q).filter Set.Nonempty at hf_mem
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hf_mem).1
  obtain ⟨y', hy'⟩ := (Finset.mem_filter.mp hf_mem).2; obtain ⟨s, hs, hqs⟩ := hQ q hq
  rcases Finset.mem_insert.mp (Finset.mem_filter.mp hs).1 with rfl | hs'
  · exact ((hqs hy') (Set.mem_iUnion.mpr ⟨P'.proj y', hfV _ ⟨y', P'.mem_proj y', rfl⟩⟩)).elim
  · obtain ⟨p', _, rfl⟩ := Finset.mem_image.mp hs'
    refine ⟨p'.1, p'.2, fun z' hz' ↦ ?_⟩; by_contra hzp
    exact Set.disjoint_left.mp
      (hVdisj (fun (heq : P'.proj z' = p') ↦ hzp (by rw [← heq]; exact P'.mem_proj z')))
      (hfV _ ⟨z', P'.mem_proj z', rfl⟩) (hqs hz')

theorem isClosedEmbedding_permModuleMap [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
    [ContinuousSMul Γ Y] {f : Y' → Y} (hf_emb : IsClosedEmbedding f)
    (hsmul : ∀ (g : Γ) (y' : Y'), f (g • y') = g • f y') :
    IsClosedEmbedding (permModuleMap (R := R) f hf_emb.continuous hsmul) := by
  let Φ := permModuleMap (R := R) f hf_emb.continuous hsmul
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro x' hx'
    refine DiscreteProjLimit.ext fun P' ↦ ?_
    obtain ⟨Q, hQ⟩ := exists_comap_refines_of_isClosedEmbedding hf_emb hsmul P'
    have hQ0 : x'.proj (Q.comap f hf_emb.continuous hsmul) = 0 :=
      Finsupp.mapDomain_injective (Q.comapProj_injective f hf_emb.continuous hsmul)
        (by simpa [Φ] using congrArg (fun x : PermModule R Γ Y ↦ x.proj Q) hx')
    have hc := x'.compat hQ; simp only [Finsupp.lmapDomain_apply, hQ0, Finsupp.mapDomain_zero] at hc
    exact hc.symm
  have hind : IsInducing Φ := by
    rw [isInducing_iff_nhds]
    refine fun x' ↦ le_antisymm
      (continuous_permModuleMap f hf_emb.continuous hsmul).continuousAt.le_comap fun s hs ↦ ?_
    let _ : ∀ P : StableOpenPartition Γ Y', TopologicalSpace (P →₀ R) := fun _ ↦ ⊥
    rw [DiscreteProjLimit.isInducing_toFun.nhds_eq_comap, Filter.mem_comap] at hs
    rcases hs with ⟨t, ht, hts⟩; rw [nhds_pi, Filter.mem_pi'] at ht; rcases ht with ⟨I, u, hu, hut⟩
    let P' : StableOpenPartition Γ Y' := I.sup id
    obtain ⟨Q, hQ⟩ := exists_comap_refines_of_isClosedEmbedding hf_emb hsmul P'
    refine Filter.mem_comap.mpr ⟨DiscreteProjLimit.proj Q ⁻¹' {DiscreteProjLimit.proj Q (Φ x')},
      ((DiscreteProjLimit.isLocallyConstant_proj Q).isOpen_fiber _).mem_nhds rfl, fun z' hz' ↦ ?_⟩
    have hzQ : z'.proj (Q.comap f hf_emb.continuous hsmul) =
        x'.proj (Q.comap f hf_emb.continuous hsmul) :=
      Finsupp.mapDomain_injective (Q.comapProj_injective f hf_emb.continuous hsmul) hz'
    have hzP' : z'.proj P' = x'.proj P' := by
      have h1 := z'.compat hQ; have h2 := x'.compat hQ
      simp only [Finsupp.lmapDomain_apply] at h1 h2; rw [← h1, hzQ, h2]
    refine hts (hut fun R' hR' ↦ ?_)
    have hR'z : z'.proj R' = x'.proj R' := by
      have hle : R' ≤ P' := Finset.le_sup (f := fun Q : StableOpenPartition Γ Y' ↦ Q) hR'
      have h1 := z'.compat hle; have h2 := x'.compat hle
      simp only [Finsupp.lmapDomain_apply] at h1 h2; rw [← h1, hzP', h2]
    change z'.proj R' ∈ u R'; rw [hR'z]; exact mem_of_mem_nhds (hu R')
  have hclosed : IsClosed (Set.range Φ) := by
    let S : Set (PermModule R Γ Y) := {x | ∀ (Q : StableOpenPartition Γ Y) (q : Q),
      ¬ (f ⁻¹' (q : Set Y)).Nonempty → x.proj Q q = 0}
    have hS : Set.range Φ = S := by
      ext x; refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨x', rfl⟩ Q q hne
        refine Finsupp.mapDomain_of_notMem_range _ q ?_
        rintro ⟨p', rfl⟩
        exact hne (Q.preimage_comapProj_eq f hf_emb.continuous hsmul p' ▸
          (Q.comap f hf_emb.continuous hsmul).nonempty_mem p'.1 p'.2)
      · have hsupp (Q : StableOpenPartition Γ Y) :
            ↑(x.proj Q).support ⊆ Set.range (Q.comapProj f hf_emb.continuous hsmul) := by
          intro q hq; rw [Finset.mem_coe, Finsupp.mem_support_iff] at hq
          by_contra hnr
          exact hq (hx Q q fun ⟨y', hy'⟩ ↦ hnr ⟨(Q.comap f hf_emb.continuous hsmul).proj y', by
            rw [Q.comapProj_proj]; exact StableOpenPartition.proj_eq_iff.mpr hy'⟩)
        let u (Q : StableOpenPartition Γ Y) : Q.comap f hf_emb.continuous hsmul →₀ R :=
          Finsupp.comapDomain (Q.comapProj f hf_emb.continuous hsmul) (x.proj Q)
            (Q.comapProj_injective f hf_emb.continuous hsmul).injOn
        have hu_map (Q : StableOpenPartition Γ Y) :
            Finsupp.mapDomain (Q.comapProj f hf_emb.continuous hsmul) (u Q) = x.proj Q := by
          simpa [Finsupp.embDomain_eq_mapDomain] using Finsupp.embDomain_comapDomain
            (f := ⟨Q.comapProj f hf_emb.continuous hsmul,
              Q.comapProj_injective f hf_emb.continuous hsmul⟩) (hsupp Q)
        have hu_compat {P Q : StableOpenPartition Γ Y} (h : P ≤ Q) :
            Finsupp.mapDomain (StableOpenPartition.ofLE
              (StableOpenPartition.comap_mono hf_emb.continuous hsmul h)) (u Q) = u P := by
          refine Finsupp.mapDomain_injective (P.comapProj_injective f hf_emb.continuous hsmul) ?_
          rw [← Finsupp.mapDomain_comp]
          have hcomp : P.comapProj f hf_emb.continuous hsmul ∘ StableOpenPartition.ofLE
              (StableOpenPartition.comap_mono hf_emb.continuous hsmul h) =
              StableOpenPartition.ofLE h ∘ Q.comapProj f hf_emb.continuous hsmul :=
            funext (StableOpenPartition.comapProj_ofLE f hf_emb.continuous hsmul h)
          have hc := x.compat h; simp only [Finsupp.lmapDomain_apply] at hc
          rw [hcomp, Finsupp.mapDomain_comp, hu_map, hu_map, hc]
        have hcompat_fn : ∀ (P' : StableOpenPartition Γ Y') (Q₁ Q₂ : StableOpenPartition Γ Y)
            (h₁ : P' ≤ Q₁.comap f hf_emb.continuous hsmul)
            (h₂ : P' ≤ Q₂.comap f hf_emb.continuous hsmul),
            Finsupp.mapDomain (StableOpenPartition.ofLE h₁) (u Q₁) =
              Finsupp.mapDomain (StableOpenPartition.ofLE h₂) (u Q₂) := fun P' Q₁ Q₂ h₁ h₂ ↦ by
          rw [← hu_compat (le_sup_left : Q₁ ≤ Q₁ ⊔ Q₂),
            ← hu_compat (le_sup_right : Q₂ ≤ Q₁ ⊔ Q₂),
            ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
          congr 1; exact funext fun p' ↦ by simp
        let pickQ (P' : StableOpenPartition Γ Y') :=
          exists_comap_refines_of_isClosedEmbedding hf_emb hsmul P'
        let x' : PermModule R Γ Y' :=
          { toFun := fun P' ↦
              Finsupp.mapDomain (StableOpenPartition.ofLE (Classical.choose_spec (pickQ P')))
                (u (Classical.choose (pickQ P')))
            compat' := fun P' R' hPR ↦ by
              simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
              have hcomp : (StableOpenPartition.ofLE hPR : R' → P') ∘
                  StableOpenPartition.ofLE (Classical.choose_spec (pickQ R')) =
                  StableOpenPartition.ofLE (hPR.trans (Classical.choose_spec (pickQ R'))) :=
                funext fun q' ↦ by simp
              rw [hcomp]; exact hcompat_fn P' _ _ (hPR.trans (Classical.choose_spec (pickQ R'))) _ }
        refine ⟨x', DiscreteProjLimit.ext fun Q ↦ ?_⟩
        change Finsupp.mapDomain (Q.comapProj f hf_emb.continuous hsmul)
          (x'.proj (Q.comap f hf_emb.continuous hsmul)) = x.proj Q
        have hx'Q : x'.proj (Q.comap f hf_emb.continuous hsmul) = u Q :=
          (hcompat_fn (Q.comap f hf_emb.continuous hsmul) _ Q _ (le_refl _)).trans (by simp)
        rw [hx'Q, hu_map]
    rw [hS]
    have hS_eq : S = ⋂ (Q : StableOpenPartition Γ Y) (q : Q) (_ : ¬ (f ⁻¹' (q : Set Y)).Nonempty),
        (fun x : PermModule R Γ Y ↦ x.proj Q q) ⁻¹' {0} := by ext x; simp [S]
    rw [hS_eq]
    refine isClosed_iInter fun Q ↦ isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦ ?_
    let _ : TopologicalSpace R := ⊥
    have _ : DiscreteTopology R := ⟨rfl⟩
    exact ((DiscreteProjLimit.isLocallyConstant_proj (R := R)
      (D := fun P : StableOpenPartition Γ Y ↦ (P : Type _)) Q).comp
        (fun v : Q →₀ R ↦ v q)).isClosed_fiber 0
  exact ⟨⟨hind, hinj⟩, hclosed⟩

theorem permModuleMap_injective [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
    [ContinuousSMul Γ Y] {f : Y' → Y} (hf_emb : IsClosedEmbedding f)
    (hsmul : ∀ (g : Γ) (y' : Y'), f (g • y') = g • f y') :
    Function.Injective (permModuleMap (R := R) f hf_emb.continuous hsmul) :=
  (isClosedEmbedding_permModuleMap hf_emb hsmul).injective

end Pushforward
end PermModule

end Papers.arxiv_2105_06128
