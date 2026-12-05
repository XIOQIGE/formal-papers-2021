module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Ju Lee, Hyung-Joon Tag, "Diameter two
   properties in some vector-valued function spaces", arXiv:2103.04012,
   https://arxiv.org/abs/2103.04012. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.MackeyTopology
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Compatible Dual-Pair Topologies and Vector-Valued Continuous Maps

We formalize locally convex Hausdorff topologies `τ` on a complex Banach space `X` compatible with
either the dual pair `(X, X*)` or `(X, Z)` for a Banach predual `Z` (`X ≃ₗᵢ[ℂ] Z*`), establish
their topological vector space, Hausdorff, topology-comparison (`norm ≤ μ ≤ τ ≤ σ`), and
compact-norm-boundedness properties, analyze the `τ`-continuous dual `(X, τ)*` as a norm-closed
`1`-norming submodule of `StrongDual ℂ X`, and prove that `C(K, (X, τ))`
(`CompatibleContinuousMap`) equipped with the supremum norm is a complex Banach space.

## Main declarations

* `Papers.arxiv_2103_04012.IsCompatibleDualPair`: locally convex topology compatible with
  `(X, X*)` or `(X, Z)` (`X ≃ₗᵢ[ℂ] StrongDual ℂ Z`).
* `Papers.arxiv_2103_04012.compatibleDualSubmodule`,
  `Papers.arxiv_2103_04012.CompatibleDual`: the norm-closed `1`-norming dual partner `(X, τ)*`
  inside `StrongDual ℂ X`.
* `Papers.arxiv_2103_04012.TopWith`, `Papers.arxiv_2103_04012.toTopWith`: type synonym
  endowing `X` with `τ`.
* `Papers.arxiv_2103_04012.CompatibleContinuousMap`: the Banach space `C(K, (X, τ))` with
  supremum norm, completeness, and bridges to `C(K, X)` and `C(K, WeakSpace ℂ X)`.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_04012

open Bornology Filter Metric Set Topology

universe u v

/-! ### Norm-Topology Anchors Immune to Local `TopologicalSpace` Parameters -/

section NormAnchors

/-- The canonical norm topology on a seminormed space, fixed independently of any local
`TopologicalSpace` parameter in context. -/
abbrev normTopology (X : Type*) [SeminormedAddCommGroup X] : TopologicalSpace X :=
  UniformSpace.toTopologicalSpace

/-- `StrongDual ℂ X` with the norm topology fixed on `X`, independent of any local
`TopologicalSpace X` parameter in context. -/
abbrev NormStrongDual (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X] : Type _ :=
  StrongDual ℂ X

/-- `topDualPairing ℂ X` with the norm topology fixed on `X`, independent of any local
`TopologicalSpace X` parameter in context. -/
abbrev normDualPairing (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X] :
    NormStrongDual X →ₗ[ℂ] X →ₗ[ℂ] ℂ :=
  topDualPairing ℂ X

/-- The weak topology `σ(X, X*)` on a complex normed space, fixed independently of any local
`TopologicalSpace X` parameter in context. -/
abbrev weakTopology (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X] :
    TopologicalSpace X :=
  WeakBilin.instTopologicalSpace (normDualPairing X).flip

private lemma normStrongDual_ext {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    {φ ψ : NormStrongDual X} (h : ∀ x : X, φ x = ψ x) : φ = ψ :=
  ContinuousLinearMap.ext h

private def normStrongDual_toLinearMap {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (φ : NormStrongDual X) : X →ₗ[ℂ] ℂ :=
  φ.toLinearMap

@[simp]
private lemma normStrongDual_toLinearMap_apply {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] (φ : NormStrongDual X) (x : X) :
    normStrongDual_toLinearMap φ x = φ x := by rfl

private lemma normStrongDual_continuous {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (φ : NormStrongDual X) : @Continuous X ℂ (normTopology X) _ φ :=
  φ.continuous

private def normStrongDual_ofLinear {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (ψ : X →ₗ[ℂ] ℂ) (hψ : @Continuous X ℂ (normTopology X) _ ψ) : NormStrongDual X :=
  ⟨ψ, hψ⟩

private lemma normStrongDual_exists_dual_vector {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {x : X} (hx : x ≠ 0) :
    ∃ φ : NormStrongDual X, ‖φ‖ = 1 ∧ φ x = ‖x‖ :=
  exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)

private lemma tendsto_dist_const_norm {X : Type*} [SeminormedAddCommGroup X] (a y : X)
    {g : ℕ → X} (hg : Tendsto g atTop (@nhds X (normTopology X) y)) :
    Tendsto (fun m ↦ dist a (g m)) atTop (𝓝 (dist a y)) :=
  tendsto_const_nhds.dist hg

end NormAnchors

/-! ### Predual Embeddings into `StrongDual ℂ X` -/

section PredualEmbedding

private def predualDualMap {X : Type*} {Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (e : X ≃ₗᵢ[ℂ] NormStrongDual Z) :
    Z →ₗᵢ[ℂ] NormStrongDual X where
  toFun z :=
    (ContinuousLinearMap.apply ℂ ℂ z).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp
  norm_map' z := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun x ↦ ?_
      change ‖(e x) z‖ ≤ ‖z‖ * ‖x‖
      calc
        ‖(e x) z‖ ≤ ‖e x‖ * ‖z‖ := (e x).le_opNorm z
        _ = ‖x‖ * ‖z‖ := by rw [e.norm_map]
        _ = ‖z‖ * ‖x‖ := mul_comm _ _
    · by_cases hz : z = 0
      · simp [hz]
      · obtain ⟨ψ, hψ_norm, hψ_val⟩ := exists_dual_vector ℂ z (norm_ne_zero_iff.mpr hz)
        let x : X := e.symm ψ
        have hx_norm : ‖x‖ = 1 := by simp [x, hψ_norm]
        have hval : ((ContinuousLinearMap.apply ℂ ℂ z).comp
            e.toContinuousLinearEquiv.toContinuousLinearMap) x = ‖z‖ := by
          simp [x, hψ_val]
        calc
          ‖z‖ = ‖((ContinuousLinearMap.apply ℂ ℂ z).comp
              e.toContinuousLinearEquiv.toContinuousLinearMap) x‖ := by simp [hval]
          _ ≤ ‖(ContinuousLinearMap.apply ℂ ℂ z).comp
              e.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖x‖ :=
            ContinuousLinearMap.le_opNorm _ x
          _ = ‖(ContinuousLinearMap.apply ℂ ℂ z).comp
              e.toContinuousLinearEquiv.toContinuousLinearMap‖ := by simp [hx_norm]

private lemma opNorm_comp_linearIsometryEquiv {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    (e : F ≃ₗᵢ[ℂ] E) (ψ : NormStrongDual E) :
    ‖ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖ψ‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun y ↦ ?_
    simpa [e.norm_map] using ψ.le_opNorm (e y)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    simpa [e.symm.norm_map] using
      (ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (e.symm x)

end PredualEmbedding

/-! ### Compatible Dual-Pair Topologies -/

section CompatibleDualPair

/-- A topology `τ` on a complex normed space `X` is compatible with a dual pair if `(X, τ)` is a
locally convex topological vector space whose continuous `ℂ`-linear functionals coincide with
either the full strong dual `X*` or a Banach predual `Z` (`X ≃ₗᵢ[ℂ] StrongDual ℂ Z`). -/
def IsCompatibleDualPair (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (τ : TopologicalSpace X) : Prop :=
  (normDualPairing X).flip.IsCompatibleTopology τ ∨
    ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℂ Z) (_ : CompleteSpace Z)
      (e : X ≃ₗᵢ[ℂ] NormStrongDual Z),
      ((normDualPairing Z).comp e.toLinearMap).IsCompatibleTopology τ

/-- Definitional unfolding of `IsCompatibleDualPair`. -/
theorem isCompatibleDualPair_def (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (τ : TopologicalSpace X) :
    IsCompatibleDualPair X τ =
      ((normDualPairing X).flip.IsCompatibleTopology τ ∨
        ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℂ Z) (_ : CompleteSpace Z)
          (e : X ≃ₗᵢ[ℂ] NormStrongDual Z),
          ((normDualPairing Z).comp e.toLinearMap).IsCompatibleTopology τ) := by rfl

/-- Characterization of `IsCompatibleDualPair`. -/
theorem isCompatibleDualPair_iff {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {τ : TopologicalSpace X} :
    IsCompatibleDualPair X τ ↔
      (normDualPairing X).flip.IsCompatibleTopology τ ∨
        ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℂ Z) (_ : CompleteSpace Z)
          (e : X ≃ₗᵢ[ℂ] NormStrongDual Z),
          ((normDualPairing Z).comp e.toLinearMap).IsCompatibleTopology τ := by rfl

/-- Constructor for topologies compatible with the canonical dual pair `(X, StrongDual ℂ X)`. -/
theorem IsCompatibleDualPair.of_dual {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {τ : TopologicalSpace X} (h : (normDualPairing X).flip.IsCompatibleTopology τ) :
    IsCompatibleDualPair X τ :=
  Or.inl h

/-- Universe-polymorphic constructor for topologies compatible with a predual pair `(X, Z)`
(`X ≃ₗᵢ[ℂ] StrongDual ℂ Z`) across arbitrary universes. -/
theorem IsCompatibleDualPair.of_predual {X : Type u} {Z : Type v}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [CompleteSpace Z] {τ : TopologicalSpace X} (e : X ≃ₗᵢ[ℂ] NormStrongDual Z)
    (h : ((normDualPairing Z).comp e.toLinearMap).IsCompatibleTopology τ) :
    IsCompatibleDualPair X τ := by
  refine Or.inr ?_
  let j : Z →ₗᵢ[ℂ] NormStrongDual X := predualDualMap e
  let G : Submodule ℂ (NormStrongDual X) := LinearMap.range j.toLinearMap
  have hG_closed : IsClosed (G : Set (NormStrongDual X)) := by
    have hrange : (G : Set (NormStrongDual X)) = Set.range j := LinearMap.coe_range j.toLinearMap
    rw [hrange]
    exact j.isometry.isUniformInducing.isComplete_range.isClosed
  have : CompleteSpace G := hG_closed.completeSpace_coe
  let eZ : Z ≃ₗᵢ[ℂ] G :=
    { LinearEquiv.ofInjective j.toLinearMap j.injective with
      norm_map' := fun z ↦ j.norm_map z }
  let eG : X ≃ₗᵢ[ℂ] NormStrongDual G :=
    { toFun := fun x ↦ (e x).comp eZ.symm.toContinuousLinearEquiv.toContinuousLinearMap
      invFun := fun Φ ↦ e.symm (Φ.comp eZ.toContinuousLinearEquiv.toContinuousLinearMap)
      left_inv := fun x ↦ by
        apply e.injective; ext z; simp [ContinuousLinearEquiv.toContinuousLinearMap]
      right_inv := fun Φ ↦ by
        ext g; simp [ContinuousLinearEquiv.toContinuousLinearMap]
      map_add' := fun _ _ ↦ by ext g; simp
      map_smul' := fun _ _ ↦ by ext g; simp
      norm_map' := fun x ↦ by
        simpa using (opNorm_comp_linearIsometryEquiv eZ.symm (e x)).trans (e.norm_map x) }
  refine ⟨G, inferInstance, inferInstance, inferInstance, eG,
    h.isTopologicalAddGroup, h.continuousSMul, h.locallyConvexSpace, fun φ ↦ ?_⟩
  rw [h.continuous_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨eZ z, fun x ↦ ?_⟩
    simpa [eG, LinearMap.comp_apply, topDualPairing_apply] using hz x
  · rintro ⟨g, hg⟩
    refine ⟨eZ.symm g, fun x ↦ ?_⟩
    simpa [eG, LinearMap.comp_apply, topDualPairing_apply] using hg x

private lemma isCompatibleTopology_weakBilin {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [AddCommGroup F] [Module ℂ F]
    (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) :
    B.IsCompatibleTopology (WeakBilin.instTopologicalSpace B) := by
  refine ⟨WeakBilin.instIsTopologicalAddGroup B, WeakBilin.instContinuousSMul B,
    WeakBilin.locallyConvexSpace, fun φ ↦ ⟨fun hφ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
  · let φ' : StrongDual ℂ (WeakBilin B) :=
      { toLinearMap := φ.comp (toWeakBilin B).symm.toLinearMap
        cont := hφ }
    obtain ⟨y, hy⟩ := LinearMap.dualEmbedding_surjective B φ'
    exact ⟨y, fun x ↦ (DFunLike.congr_fun hy (toWeakBilin B x)).symm⟩
  · have heq : (φ : WeakBilin B → ℂ) = fun x : WeakBilin B ↦ B x y := funext hy
    exact heq ▸ WeakBilin.eval_continuous B y

/-- The norm topology on a complex normed space `X` is compatible with `(X, X*)`. -/
theorem isCompatibleDualPair_norm (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    IsCompatibleDualPair X (normTopology X) := by
  refine .of_dual ⟨inferInstance, inferInstance, inferInstance, fun φ ↦ ?_⟩
  exact ⟨fun hφ ↦ ⟨normStrongDual_ofLinear φ hφ, fun _ ↦ rfl⟩,
    fun ⟨y, hy⟩ ↦ (funext hy : (φ : X → ℂ) = y) ▸ normStrongDual_continuous y⟩

/-- The weak topology `σ(X, X*)` on a complex normed space `X` is compatible with `(X, X*)`. -/
theorem isCompatibleDualPair_weak (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    IsCompatibleDualPair X (WeakBilin.instTopologicalSpace (normDualPairing X).flip) :=
  .of_dual (isCompatibleTopology_weakBilin (normDualPairing X).flip)

/-- The weak-star topology `σ(Z*, Z)` on `StrongDual ℂ Z` is compatible with `(Z*, Z)`. -/
theorem isCompatibleDualPair_weakDual (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [CompleteSpace Z] :
    IsCompatibleDualPair (NormStrongDual Z)
      (WeakBilin.instTopologicalSpace (normDualPairing Z)) :=
  .of_predual (LinearIsometryEquiv.refl ℂ (NormStrongDual Z))
    (by simpa using isCompatibleTopology_weakBilin (normDualPairing Z))

/-- Every compatible dual-pair topology makes `X` a topological additive group. -/
theorem IsCompatibleDualPair.isTopologicalAddGroup {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ) :
    @IsTopologicalAddGroup X τ _ := by
  rcases hτ with h | ⟨_, _, _, _, _, h⟩
  · exact h.isTopologicalAddGroup
  · exact h.isTopologicalAddGroup

/-- Every compatible dual-pair topology makes complex scalar multiplication continuous. -/
theorem IsCompatibleDualPair.continuousSMul {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ) : @ContinuousSMul ℂ X _ _ τ := by
  rcases hτ with h | ⟨_, _, _, _, _, h⟩
  · exact h.continuousSMul
  · exact h.continuousSMul

/-- Every compatible dual-pair topology makes real scalar multiplication continuous. -/
theorem IsCompatibleDualPair.continuousSMul_real {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ) :
    @ContinuousSMul ℝ X _ _ τ := by
  let : TopologicalSpace X := τ
  have : ContinuousSMul ℂ X := hτ.continuousSMul
  exact IsScalarTower.continuousSMul ℂ

/-- Every compatible dual-pair topology makes `X` a locally convex space over `ℝ`. -/
theorem IsCompatibleDualPair.locallyConvexSpace {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ) :
    @LocallyConvexSpace ℝ X _ _ _ _ τ := by
  rcases hτ with h | ⟨_, _, _, _, _, h⟩
  · exact h.locallyConvexSpace
  · exact h.locallyConvexSpace

/-- Every compatible dual-pair topology on `X` is Hausdorff (`T2Space`). -/
theorem IsCompatibleDualPair.t2Space {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ) : @T2Space X τ := by
  refine @T2Space.mk X τ fun x y hxy ↦ ?_
  have hsep : ∃ f : X → ℂ, @Continuous X ℂ τ _ f ∧ f x ≠ f y := by
    rcases hτ with h | ⟨Z, _, _, _, e, h⟩
    · obtain ⟨φ, _, hφ⟩ := normStrongDual_exists_dual_vector (sub_ne_zero.mpr hxy)
      refine ⟨φ, (h.continuous_iff (normStrongDual_toLinearMap φ)).mpr ⟨φ, fun _ ↦ rfl⟩, ?_⟩
      intro heq
      have h0 : φ (x - y) = 0 := by rw [map_sub, heq, sub_self]
      rw [hφ] at h0
      exact sub_ne_zero.mpr hxy (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp h0))
    · have he_ne : e x ≠ e y := fun heq ↦ hxy (e.injective heq)
      obtain ⟨z, hz⟩ : ∃ z : Z, (e x) z ≠ (e y) z := by
        by_contra h_all
        push Not at h_all
        exact he_ne (ContinuousLinearMap.ext h_all)
      refine ⟨fun u ↦ (e u) z,
        (h.continuous_iff (((normDualPairing Z).comp e.toLinearMap).flip z)).mpr ⟨z, fun _ ↦ rfl⟩,
        hz⟩
  obtain ⟨f, hf, hne⟩ := hsep
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  exact ⟨f ⁻¹' U, f ⁻¹' V, @Continuous.isOpen_preimage X ℂ τ _ f hf U hU,
    @Continuous.isOpen_preimage X ℂ τ _ f hf V hV, hxU, hyV, hUV.preimage f⟩

/-- A map into `(StrongDual ℂ Z, w*)` is continuous iff all point evaluations are continuous. -/
theorem continuous_toWeakDual_iff {α : Type*} {Z : Type*} [TopologicalSpace α]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {g : α → NormStrongDual Z} :
    @Continuous α (NormStrongDual Z) _ (WeakBilin.instTopologicalSpace (normDualPairing Z)) g ↔
      ∀ z : Z, Continuous fun a ↦ g a z := by
  refine ⟨fun hg z ↦ ?_, fun h ↦ WeakDual.continuous_of_continuous_eval h⟩
  have hg' : Continuous (fun a ↦ StrongDual.toWeakDual (g a)) := hg
  exact (WeakDual.eval_continuous z).comp hg'

/-- A map into `(X, w)` is continuous iff all compositions with `StrongDual ℂ X` functionals are
continuous. -/
theorem continuous_toWeak_iff {α : Type*} {X : Type*} [TopologicalSpace α]
    [NormedAddCommGroup X] [NormedSpace ℂ X] {g : α → X} :
    @Continuous α X _ (WeakBilin.instTopologicalSpace (normDualPairing X).flip) g ↔
      ∀ φ : NormStrongDual X, Continuous fun a ↦ φ (g a) := by
  refine ⟨fun hg φ ↦ ?_,
    fun h ↦ WeakBilin.continuous_of_continuous_eval (normDualPairing X).flip h⟩
  have hg' : Continuous (fun a ↦ toWeakSpace ℂ X (g a)) := hg
  exact (WeakBilin.eval_continuous (normDualPairing X).flip φ).comp hg'

end CompatibleDualPair

/-! ### The `(X, τ)*` Dual Partner Submodule and 1-Norming Property -/

section TauDual

/-- The `ℂ`-submodule of `StrongDual ℂ X` consisting of `τ`-continuous bounded linear
functionals on `X`. -/
def compatibleDualSubmodule (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (τ : TopologicalSpace X) : Submodule ℂ (NormStrongDual X) where
  carrier := { φ : NormStrongDual X | @Continuous X ℂ τ _ φ }
  add_mem' hφ hψ := hφ.add hψ
  zero_mem' := @continuous_const X ℂ τ _ 0
  smul_mem' c _ hφ := hφ.const_smul c

/-- Definitional unfolding of `compatibleDualSubmodule`. -/
theorem compatibleDualSubmodule_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (τ : TopologicalSpace X) :
    (compatibleDualSubmodule X τ : Set (NormStrongDual X)) =
      { φ : NormStrongDual X | @Continuous X ℂ τ _ φ } := by rfl

/-- Membership characterization for `compatibleDualSubmodule X τ`. -/
@[simp, grind =]
theorem mem_compatibleDualSubmodule_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {τ : TopologicalSpace X} {φ : NormStrongDual X} :
    φ ∈ compatibleDualSubmodule X τ ↔ @Continuous X ℂ τ _ φ := by rfl

/-- The compatible dual `(X, τ)*`, consisting of bounded `ℂ`-linear functionals on `X` that are
continuous for `τ`, equipped with the induced operator norm from `StrongDual ℂ X`. -/
structure CompatibleDual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (τ : TopologicalSpace X) where
  /-- Underlying norm-continuous linear functional on `X`. -/
  toStrongDual : NormStrongDual X
  /-- Continuity with respect to `τ`. -/
  continuous_tau : @Continuous X ℂ τ _ toStrongDual

namespace CompatibleDual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {τ : TopologicalSpace X}

/-- Extensionality for `CompatibleDual X τ`. -/
@[ext]
theorem ext {φ ψ : CompatibleDual X τ} (h : ∀ x : X, φ.toStrongDual x = ψ.toStrongDual x) :
    φ = ψ := by
  cases φ
  cases ψ
  congr 1
  exact normStrongDual_ext h

instance instFunLike : FunLike (CompatibleDual X τ) X ℂ where
  coe φ := φ.toStrongDual
  coe_injective _ _ h := ext (congrFun h)

instance instLinearMapClass : LinearMapClass (CompatibleDual X τ) ℂ X ℂ where
  map_add φ x y := (normStrongDual_toLinearMap φ.toStrongDual).map_add x y
  map_smulₛₗ φ c x := (normStrongDual_toLinearMap φ.toStrongDual).map_smul c x

/-- Coercion of `CompatibleDual X τ` agrees with evaluating `toStrongDual`. -/
@[simp, grind =]
theorem toStrongDual_apply (φ : CompatibleDual X τ) (x : X) : φ.toStrongDual x = φ x := by rfl

/-- Evaluation of a `CompatibleDual` constructed by `mk`. -/
@[simp, grind =]
theorem coe_mk (φ : NormStrongDual X) (hφ : @Continuous X ℂ τ _ φ) :
    ((⟨φ, hφ⟩ : CompatibleDual X τ) : X → ℂ) = φ := by rfl

/-- Every `φ : CompatibleDual X τ` is continuous with respect to `τ`. -/
theorem continuous_of_compatible (φ : CompatibleDual X τ) : @Continuous X ℂ τ _ φ :=
  φ.continuous_tau

/-- Injectivity of `CompatibleDual.toStrongDual`. -/
theorem toStrongDual_injective :
    Function.Injective (toStrongDual : CompatibleDual X τ → NormStrongDual X) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- Coercion of `CompatibleDual X τ` to `X → ℂ` is injective. -/
theorem coe_injective : Function.Injective ((↑) : CompatibleDual X τ → X → ℂ) :=
  DFunLike.coe_injective

instance instNormedAddCommGroup : NormedAddCommGroup (CompatibleDual X τ) :=
  let z : Zero (CompatibleDual X τ) := ⟨⟨0, @continuous_const X ℂ τ _ 0⟩⟩
  let add : Add (CompatibleDual X τ) :=
    ⟨fun φ ψ ↦ ⟨φ.toStrongDual + ψ.toStrongDual, φ.continuous_tau.add ψ.continuous_tau⟩⟩
  let neg : Neg (CompatibleDual X τ) := ⟨fun φ ↦ ⟨-φ.toStrongDual, φ.continuous_tau.neg⟩⟩
  let sub : Sub (CompatibleDual X τ) :=
    ⟨fun φ ψ ↦ ⟨φ.toStrongDual - ψ.toStrongDual, φ.continuous_tau.sub ψ.continuous_tau⟩⟩
  let nsmul : SMul ℕ (CompatibleDual X τ) :=
    ⟨fun n φ ↦ ⟨(n : ℂ) • φ.toStrongDual, φ.continuous_tau.const_smul (n : ℂ)⟩⟩
  let zsmul : SMul ℤ (CompatibleDual X τ) :=
    ⟨fun k φ ↦ ⟨(k : ℂ) • φ.toStrongDual, φ.continuous_tau.const_smul (k : ℂ)⟩⟩
  let addGrp : AddCommGroup (CompatibleDual X τ) :=
    @Function.Injective.addCommGroup (CompatibleDual X τ) (X → ℂ) add z nsmul neg sub zsmul _
      ((↑) : CompatibleDual X τ → X → ℂ) coe_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ _ ↦ rfl)
      (fun φ n ↦ funext fun x ↦ by
        change ((n : ℂ) • φ.toStrongDual) x = n • φ x; simp [nsmul_eq_mul])
      (fun φ k ↦ funext fun x ↦ by
        change ((k : ℂ) • φ.toStrongDual) x = k • φ x; simp [zsmul_eq_mul])
  let : AddCommGroup (CompatibleDual X τ) := addGrp
  let gNorm : AddGroupNorm (CompatibleDual X τ) :=
    { toFun := fun φ ↦ ‖φ.toStrongDual‖
      map_zero' := by change ‖(0 : NormStrongDual X)‖ = 0; simp
      add_le' := fun φ ψ ↦ norm_add_le φ.toStrongDual ψ.toStrongDual
      neg' := fun φ ↦ norm_neg φ.toStrongDual
      eq_zero_of_map_eq_zero' := fun φ h ↦ toStrongDual_injective (norm_eq_zero.mp h) }
  AddGroupNorm.toNormedAddCommGroup gNorm

/-- Evaluation of `0 : CompatibleDual X τ`. -/
@[simp, grind =]
theorem zero_apply (x : X) : (0 : CompatibleDual X τ) x = 0 := by rfl

/-- Evaluation of `φ + ψ` in `CompatibleDual X τ`. -/
@[simp, grind =]
theorem add_apply (φ ψ : CompatibleDual X τ) (x : X) : (φ + ψ) x = φ x + ψ x := by rfl

/-- Evaluation of `-φ` in `CompatibleDual X τ`. -/
@[simp, grind =]
theorem neg_apply (φ : CompatibleDual X τ) (x : X) : (-φ) x = -φ x := by rfl

/-- Evaluation of `φ - ψ` in `CompatibleDual X τ`. -/
@[simp, grind =]
theorem sub_apply (φ ψ : CompatibleDual X τ) (x : X) : (φ - ψ) x = φ x - ψ x := by rfl

/-- `toStrongDual` sends `0` to `0`. -/
@[simp]
theorem toStrongDual_zero : (0 : CompatibleDual X τ).toStrongDual = 0 := by rfl

/-- `toStrongDual` preserves addition. -/
@[simp]
theorem toStrongDual_add (φ ψ : CompatibleDual X τ) :
    (φ + ψ).toStrongDual = φ.toStrongDual + ψ.toStrongDual := by rfl

/-- `toStrongDual` preserves negation. -/
@[simp]
theorem toStrongDual_neg (φ : CompatibleDual X τ) :
    (-φ).toStrongDual = -φ.toStrongDual := by rfl

/-- `toStrongDual` preserves subtraction. -/
@[simp]
theorem toStrongDual_sub (φ ψ : CompatibleDual X τ) :
    (φ - ψ).toStrongDual = φ.toStrongDual - ψ.toStrongDual := by rfl

/-- The norm on `CompatibleDual X τ` equals the operator norm of `toStrongDual`. -/
@[simp, grind =]
theorem norm_toStrongDual (φ : CompatibleDual X τ) : ‖φ.toStrongDual‖ = ‖φ‖ := by rfl

instance instNormedSpaceComplex : NormedSpace ℂ (CompatibleDual X τ) :=
  let modC : Module ℂ (CompatibleDual X τ) :=
    { smul := fun c φ ↦ ⟨c • φ.toStrongDual, φ.continuous_tau.const_smul c⟩
      one_smul := fun φ ↦ ext fun x ↦ one_mul (φ x)
      mul_smul := fun c₁ c₂ φ ↦ ext fun x ↦ mul_assoc c₁ c₂ (φ x)
      smul_zero := fun c ↦ ext fun x ↦ by
        change c * (0 : CompatibleDual X τ) x = (0 : CompatibleDual X τ) x; simp [zero_apply]
      smul_add := fun c φ ψ ↦ ext fun x ↦ by
        change c * (φ + ψ) x = (⟨c • φ.toStrongDual, _⟩ + ⟨c • ψ.toStrongDual, _⟩ :
          CompatibleDual X τ) x
        rw [add_apply, add_apply]; exact mul_add c (φ x) (ψ x)
      add_smul := fun c₁ c₂ φ ↦ ext fun x ↦ by
        change (c₁ + c₂) * φ x = (⟨c₁ • φ.toStrongDual, _⟩ + ⟨c₂ • φ.toStrongDual, _⟩ :
          CompatibleDual X τ) x
        rw [add_apply]; exact add_mul c₁ c₂ (φ x)
      zero_smul := fun φ ↦ ext fun x ↦ by
        change (0 : ℂ) * φ x = (0 : CompatibleDual X τ) x; simp [zero_apply] }
  @NormedSpace.mk ℂ (CompatibleDual X τ) _ _ modC fun c φ ↦ by
    rw [← norm_toStrongDual]
    change ‖c • φ.toStrongDual‖ ≤ ‖c‖ * ‖φ‖
    rw [← norm_toStrongDual φ]
    exact norm_smul_le c φ.toStrongDual

/-- Complex scalar multiplication evaluation on `CompatibleDual X τ`. -/
@[simp, grind =]
theorem smul_apply (c : ℂ) (φ : CompatibleDual X τ) (x : X) : (c • φ) x = c * φ x := by rfl

/-- `toStrongDual` preserves complex scalar multiplication. -/
@[simp]
theorem toStrongDual_smul (c : ℂ) (φ : CompatibleDual X τ) :
    (c • φ).toStrongDual = c • φ.toStrongDual := by rfl

instance instNormedSpaceReal : NormedSpace ℝ (CompatibleDual X τ) :=
  let modR : Module ℝ (CompatibleDual X τ) :=
    { smul := fun r φ ↦ (r : ℂ) • φ
      one_smul := fun φ ↦ ext fun x ↦ by change ((1 : ℝ) : ℂ) * φ x = φ x; simp
      mul_smul := fun r₁ r₂ φ ↦ ext fun x ↦ by
        change (((r₁ * r₂ : ℝ) : ℂ) * φ x) = ((r₁ : ℂ) * ((r₂ : ℂ) * φ x))
        push_cast; ring
      smul_zero := fun r ↦ smul_zero (r : ℂ)
      smul_add := fun r φ ψ ↦ smul_add (r : ℂ) φ ψ
      add_smul := fun r₁ r₂ φ ↦ by
        change ((r₁ + r₂ : ℝ) : ℂ) • φ = (r₁ : ℂ) • φ + (r₂ : ℂ) • φ
        push_cast; exact add_smul _ _ _
      zero_smul := fun φ ↦ by change ((0 : ℝ) : ℂ) • φ = 0; simp }
  @NormedSpace.mk ℝ (CompatibleDual X τ) _ _ modR fun r φ ↦ by
    change ‖(r : ℂ) • φ‖ ≤ ‖r‖ * ‖φ‖
    simpa [Complex.norm_real] using norm_smul_le (r : ℂ) φ

/-- Real scalar multiplication evaluation on `CompatibleDual X τ`. -/
@[simp, grind =]
theorem smul_real_apply (r : ℝ) (φ : CompatibleDual X τ) (x : X) : (r • φ) x = r * φ x := by rfl

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (CompatibleDual X τ) where
  smul_assoc r c φ := ext fun x ↦ by
    change ((r • c) • φ) x = (r • (c • φ)) x
    rw [smul_apply, smul_real_apply, smul_apply, Complex.real_smul, mul_assoc]

/-- Linear isometric embedding of `CompatibleDual X τ` into `StrongDual ℂ X`. -/
def toStrongDualLI : CompatibleDual X τ →ₗᵢ[ℂ] NormStrongDual X where
  toFun := toStrongDual
  map_add' := toStrongDual_add
  map_smul' := toStrongDual_smul
  norm_map' φ := norm_toStrongDual φ

/-- Evaluation of `toStrongDualLI`. -/
@[simp, grind =]
theorem toStrongDualLI_apply (φ : CompatibleDual X τ) :
    toStrongDualLI φ = φ.toStrongDual := by rfl

/-- Linear isometric equivalence between `CompatibleDual X τ` and
`compatibleDualSubmodule X τ`. -/
def equivSubmodule : CompatibleDual X τ ≃ₗᵢ[ℂ] compatibleDualSubmodule X τ where
  toFun φ := ⟨φ.toStrongDual, φ.continuous_tau⟩
  invFun φ := ⟨φ.1, φ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' φ ψ := Subtype.ext (toStrongDual_add φ ψ)
  map_smul' c φ := Subtype.ext (toStrongDual_smul c φ)
  norm_map' φ := norm_toStrongDual φ

/-- Evaluation of `equivSubmodule`. -/
@[simp, grind =]
theorem equivSubmodule_apply (φ : CompatibleDual X τ) :
    (equivSubmodule φ : NormStrongDual X) = φ.toStrongDual := by rfl

/-- Inverse evaluation of `equivSubmodule`. -/
@[simp, grind =]
theorem equivSubmodule_symm_apply (φ : compatibleDualSubmodule X τ) :
    ((equivSubmodule.symm φ : CompatibleDual X τ) : X → ℂ) = φ.1 := by rfl

/-- Pointwise operator norm bound on `CompatibleDual X τ`. -/
theorem le_opNorm (φ : CompatibleDual X τ) (x : X) : ‖φ x‖ ≤ ‖φ‖ * ‖x‖ := by
  rw [← norm_toStrongDual]
  exact φ.toStrongDual.le_opNorm x

/-- The operator norm on `CompatibleDual X τ` equals `⨆ x ∈ Metric.closedBall 0 1, ‖φ x‖`. -/
theorem norm_eq_biSup (φ : CompatibleDual X τ) :
    ‖φ‖ = ⨆ x ∈ Metric.closedBall (0 : X) 1, ‖φ x‖ := by
  have hbd : BddAbove (Set.range fun x : X ↦ ⨆ (_ : x ∈ Metric.closedBall (0 : X) 1), ‖φ x‖) := by
    refine ⟨‖φ‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ Metric.closedBall (0 : X) 1
    · simpa [hx] using (φ.le_opNorm x).trans
        (mul_le_of_le_one_right (norm_nonneg φ) (mem_closedBall_zero_iff.mp hx))
    · simp [hx, norm_nonneg φ]
  have hnonneg : 0 ≤ ⨆ x ∈ Metric.closedBall (0 : X) 1, ‖φ x‖ := by
    simpa [Metric.mem_closedBall_self zero_le_one] using le_ciSup hbd (0 : X)
  refine le_antisymm ?_ (ciSup_le fun x ↦ ?_)
  · rw [← norm_toStrongDual]
    refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let x₁ : X := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hx₁ : x₁ ∈ Metric.closedBall (0 : X) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have h1 : ‖φ x₁‖ ≤ ⨆ y ∈ Metric.closedBall (0 : X) 1, ‖φ y‖ := by
        simpa [hx₁] using le_ciSup hbd x₁
      have h2 : ‖φ x‖ = ‖x‖ * ‖φ x₁‖ := by
        change ‖normStrongDual_toLinearMap φ.toStrongDual x‖ =
          ‖x‖ * ‖normStrongDual_toLinearMap φ.toStrongDual (((‖x‖⁻¹ : ℝ) : ℂ) • x)‖
        rw [(normStrongDual_toLinearMap φ.toStrongDual).map_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), ← mul_assoc,
          mul_inv_cancel₀ hx_pos.ne', one_mul]
      change ‖φ x‖ ≤ (⨆ x ∈ Metric.closedBall (0 : X) 1, ‖φ x‖) * ‖x‖
      rw [h2, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 hx_pos.le
  · by_cases hx : x ∈ Metric.closedBall (0 : X) 1
    · simpa [hx] using (φ.le_opNorm x).trans
        (mul_le_of_le_one_right (norm_nonneg φ) (mem_closedBall_zero_iff.mp hx))
    · simp [hx, norm_nonneg φ]

end CompatibleDual

/-- The compatible dual submodule `(X, τ)*` is norm-closed in `StrongDual ℂ X`. -/
theorem isClosed_compatibleDualSubmodule {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ) :
    IsClosed (compatibleDualSubmodule X τ : Set (NormStrongDual X)) := by
  rcases hτ with h | ⟨Z, _, _, _, e, h⟩
  · have htop : compatibleDualSubmodule X τ = ⊤ := by
      ext φ
      simp only [Submodule.mem_top, iff_true, mem_compatibleDualSubmodule_iff]
      exact (h.continuous_iff (normStrongDual_toLinearMap φ)).mpr ⟨φ, fun _ ↦ rfl⟩
    rw [htop]
    exact isClosed_univ
  · have hrange : (compatibleDualSubmodule X τ : Set (NormStrongDual X)) =
        Set.range (predualDualMap e) := by
      ext φ
      simp only [SetLike.mem_coe, mem_compatibleDualSubmodule_iff, Set.mem_range]
      constructor
      · intro hφ
        obtain ⟨z, hz⟩ := (h.continuous_iff (normStrongDual_toLinearMap φ)).mp hφ
        exact ⟨z, normStrongDual_ext fun x ↦ (hz x).symm⟩
      · rintro ⟨z, rfl⟩
        exact (h.continuous_iff (normStrongDual_toLinearMap (predualDualMap e z))).mpr
          ⟨z, fun _ ↦ rfl⟩
    rw [hrange]
    exact (predualDualMap e).isometry.isUniformInducing.isComplete_range.isClosed

/-- `CompatibleDual X τ` is a Banach space whenever `τ` is compatible with a dual pair. -/
theorem CompatibleDual.completeSpace {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ) :
    CompleteSpace (CompatibleDual X τ) := by
  have : CompleteSpace (compatibleDualSubmodule X τ) :=
    (isClosed_compatibleDualSubmodule hτ).completeSpace_coe
  exact (CompatibleDual.equivSubmodule.symm.isometry.isUniformInducing.completeSpace_congr
    CompatibleDual.equivSubmodule.symm.surjective).mp this

/-- Canonical operator-norm equality for `CompatibleDual X τ`: `‖φ‖` is the supremum of `‖φ x‖`
over the closed unit ball of `X`. -/
theorem IsCompatibleDualPair.tauDual_norm_eq {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {τ : TopologicalSpace X} (_ : IsCompatibleDualPair X τ)
    (φ : CompatibleDual X τ) :
    ‖φ‖ = ⨆ x ∈ Metric.closedBall (0 : X) 1, ‖φ x‖ :=
  φ.norm_eq_biSup

/-- Given `0 ≤ r < ‖x‖`, there exists a unit functional `yStar : CompatibleDual X τ` with
`r < (yStar x).re`. -/
theorem IsCompatibleDualPair.exists_tauDual_re_gt {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ)
    {x : X} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ‖x‖) :
    ∃ yStar : CompatibleDual X τ, ‖yStar‖ = 1 ∧ r < (yStar x).re := by
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hr0.trans_lt hr).ne'
  rcases hτ with h | ⟨Z, _, _, _, e, h⟩
  · obtain ⟨φ, hφ_norm, hφ_val⟩ := normStrongDual_exists_dual_vector hx_ne
    have hφ_tau : @Continuous X ℂ τ _ φ :=
      (h.continuous_iff (normStrongDual_toLinearMap φ)).mpr ⟨φ, fun _ ↦ rfl⟩
    refine ⟨⟨φ, hφ_tau⟩, ?_, ?_⟩
    · rw [← CompatibleDual.norm_toStrongDual ⟨φ, hφ_tau⟩]
      exact hφ_norm
    · change r < (φ x).re
      rw [hφ_val]
      simpa using hr
  · have hrx : r < ‖e x‖ := by simpa [e.norm_map] using hr
    obtain ⟨z, hz⟩ := (e x).exists_mul_lt_of_lt_opNorm hr0 hrx
    have hz_ne : z ≠ 0 := by intro hz0; simp [hz0] at hz
    have hez_ne : (e x) z ≠ 0 := by
      intro h0
      have : r * ‖z‖ < 0 := by simpa [h0] using hz
      linarith [mul_nonneg hr0 (norm_nonneg z)]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hez_pos : 0 < ‖(e x) z‖ := norm_pos_iff.mpr hez_ne
    let c : ℂ := (starRingEnd ℂ ((e x) z)) / ((‖(e x) z‖ : ℂ) * (‖z‖ : ℂ))
    have hc_norm : ‖c‖ = ‖z‖⁻¹ := by
      have hden : ‖(‖(e x) z‖ : ℂ) * (‖z‖ : ℂ)‖ = ‖(e x) z‖ * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hez_pos.le, Real.norm_of_nonneg hz_pos.le]
      rw [norm_div, Complex.norm_conj, hden, div_mul_eq_div_div, div_self hez_pos.ne', one_div]
    let z₁ : Z := c • z
    have hz₁_norm : ‖z₁‖ = 1 := by rw [norm_smul, hc_norm, inv_mul_cancel₀ hz_pos.ne']
    let φ : NormStrongDual X := predualDualMap e z₁
    have hφ_tau : @Continuous X ℂ τ _ φ :=
      (h.continuous_iff (normStrongDual_toLinearMap φ)).mpr ⟨z₁, fun _ ↦ rfl⟩
    refine ⟨⟨φ, hφ_tau⟩, ?_, ?_⟩
    · rw [← CompatibleDual.norm_toStrongDual]
      change ‖predualDualMap e z₁‖ = 1
      rw [(predualDualMap e).norm_map z₁, hz₁_norm]
    · change r < ((e x) (c • z)).re
      have heval : (e x) (c • z) = ((‖(e x) z‖ / ‖z‖ : ℝ) : ℂ) := by
        have hzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
        have hezC : (‖(e x) z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hez_pos.ne'
        rw [map_smul, smul_eq_mul]
        dsimp only [c]
        rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff (mul_ne_zero hezC hzC)]
        push_cast
        field_simp [hzC, hezC]
      rw [heval, Complex.ofReal_re, lt_div_iff₀ hz_pos]
      exact hz

/-- For any nontrivial `X` and `r < ‖x‖` (with no sign restriction on `r`), there exists a unit
functional `yStar : CompatibleDual X τ` with `r < (yStar x).re`. -/
theorem IsCompatibleDualPair.exists_tauDual_re_gt_of_nontrivial {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ) (x : X) {r : ℝ} (hr : r < ‖x‖) :
    ∃ yStar : CompatibleDual X τ, ‖yStar‖ = 1 ∧ r < (yStar x).re := by
  by_cases hx : x = 0
  · obtain ⟨_, hx₀⟩ := exists_norm_ne_zero X
    obtain ⟨yStar, hy_norm, _⟩ :=
      hτ.exists_tauDual_re_gt le_rfl (norm_pos_iff.mpr (norm_ne_zero_iff.mp hx₀))
    refine ⟨yStar, hy_norm, ?_⟩
    simpa [hx] using hr
  · obtain ⟨yStar, hy_norm, hy_re⟩ :=
      hτ.exists_tauDual_re_gt (le_max_left 0 r) (max_lt (norm_pos_iff.mpr hx) hr)
    exact ⟨yStar, hy_norm, (le_max_right 0 r).trans_lt hy_re⟩

/-- Given `0 ≤ r < ‖x‖`, there exists a `τ`-continuous `ℂ`-linear functional `yStar` of dual norm
`1` with `r < (yStar x).re`. -/
theorem IsCompatibleDualPair.exists_dual_continuous_re_gt {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ)
    {x : X} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ‖x‖) :
    ∃ yStar : X →ₗ[ℂ] ℂ, @Continuous X ℂ τ _ yStar ∧ (∀ z : X, ‖yStar z‖ ≤ ‖z‖) ∧
      (⨆ z ∈ Metric.closedBall (0 : X) 1, ‖yStar z‖) = 1 ∧ r < (yStar x).re := by
  obtain ⟨yStar, hy_norm, hy_re⟩ := hτ.exists_tauDual_re_gt hr0 hr
  refine ⟨normStrongDual_toLinearMap yStar.toStrongDual, yStar.continuous_tau, fun z ↦ ?_, ?_,
    hy_re⟩
  · simpa [normStrongDual_toLinearMap_apply, hy_norm] using yStar.le_opNorm z
  · simpa [normStrongDual_toLinearMap_apply, hy_norm] using (hτ.tauDual_norm_eq yStar).symm

/-- Every compatible dual `CompatibleDual X τ` is `1`-norming for `X` over its unit sphere. -/
theorem IsCompatibleDualPair.norm_eq_iSup_tauDual {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ)
    (x : X) : ‖x‖ = ⨆ φ : Metric.sphere (0 : CompatibleDual X τ) 1, ‖φ.1 x‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨φ₀, hφ₀, _⟩ := hτ.exists_tauDual_re_gt le_rfl hx_pos
    have : Nonempty (Metric.sphere (0 : CompatibleDual X τ) 1) :=
      ⟨⟨φ₀, mem_sphere_zero_iff_norm.mpr hφ₀⟩⟩
    have hbd : BddAbove (Set.range fun φ : Metric.sphere (0 : CompatibleDual X τ) 1 ↦ ‖φ.1 x‖) :=
      ⟨‖x‖, by rintro _ ⟨φ, rfl⟩; simpa [mem_sphere_zero_iff_norm.mp φ.2] using φ.1.le_opNorm x⟩
    refine le_antisymm (le_of_forall_lt fun r hr ↦ ?_) (ciSup_le fun φ ↦ ?_)
    · by_cases hr0 : 0 ≤ r
      · obtain ⟨φ, hφ_norm, hφ_re⟩ := hτ.exists_tauDual_re_gt hr0 hr
        exact (hφ_re.trans_le (Complex.re_le_norm _)).trans_le
          (le_ciSup hbd ⟨φ, mem_sphere_zero_iff_norm.mpr hφ_norm⟩)
      · exact (lt_of_not_ge hr0).trans_le
          (le_ciSup_of_le hbd ⟨φ₀, mem_sphere_zero_iff_norm.mpr hφ₀⟩ (norm_nonneg _))
    · simpa [mem_sphere_zero_iff_norm.mp φ.2] using φ.1.le_opNorm x

/-- Every compatible dual `CompatibleDual X τ` is `1`-norming for `X` over its closed unit
ball. -/
theorem IsCompatibleDualPair.norm_eq_iSup_tauDual_closedBall {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ)
    (x : X) : ‖x‖ = ⨆ φ : Metric.closedBall (0 : CompatibleDual X τ) 1, ‖φ.1 x‖ := by
  have : Nonempty (Metric.closedBall (0 : CompatibleDual X τ) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have hbd :
      BddAbove (Set.range fun φ : Metric.closedBall (0 : CompatibleDual X τ) 1 ↦ ‖φ.1 x‖) :=
    ⟨‖x‖, by
      rintro _ ⟨φ, rfl⟩
      exact (φ.1.le_opNorm x).trans
        (mul_le_of_le_one_left (norm_nonneg x) (mem_closedBall_zero_iff.mp φ.2))⟩
  refine le_antisymm ?_ (ciSup_le fun φ ↦ (φ.1.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) (mem_closedBall_zero_iff.mp φ.2)))
  by_cases hx : x = 0
  · subst hx; simp
  · refine le_of_forall_lt fun r hr ↦ ?_
    by_cases hr0 : 0 ≤ r
    · obtain ⟨φ, hφ_norm, hφ_re⟩ := hτ.exists_tauDual_re_gt hr0 hr
      exact (hφ_re.trans_le (Complex.re_le_norm _)).trans_le
        (le_ciSup hbd ⟨φ, mem_closedBall_zero_iff.mpr hφ_norm.le⟩)
    · exact (lt_of_not_ge hr0).trans_le
        (le_ciSup_of_le hbd ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (norm_nonneg _))

/-- Norm upper bound criterion via unit functionals in `CompatibleDual X τ`. -/
theorem IsCompatibleDualPair.norm_le_of_forall_tauDual_unit {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ)
    {x : X} {M : ℝ} (hM : ∀ φ : CompatibleDual X τ, ‖φ‖ ≤ 1 → ‖φ x‖ ≤ M) :
    ‖x‖ ≤ M := by
  rw [hτ.norm_eq_iSup_tauDual_closedBall x]
  have : Nonempty (Metric.closedBall (0 : CompatibleDual X τ) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  exact ciSup_le fun φ ↦ hM φ.1 (mem_closedBall_zero_iff.mp φ.2)

/-- Norm upper bound criterion via all functionals in `CompatibleDual X τ`. -/
theorem IsCompatibleDualPair.norm_le_of_forall_tauDual {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ)
    {x : X} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ φ : CompatibleDual X τ, ‖φ x‖ ≤ M * ‖φ‖) :
    ‖x‖ ≤ M :=
  hτ.norm_le_of_forall_tauDual_unit fun φ hφ ↦ (hM φ).trans (mul_le_of_le_one_right hM0 hφ)

end TauDual

/-! ### Canonical Pairing `(X, (X, τ)*)`, Topology Ordering, and Compact Norm Boundedness -/

section TopologyOrderingAndBoundedness

/-- Canonical bilinear pairing between `X` and `CompatibleDual X τ`. -/
def tauDualPairing (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (τ : TopologicalSpace X) : X →ₗ[ℂ] CompatibleDual X τ →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := fun φ ↦ φ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_add' x₁ x₂ := by ext φ; exact map_add φ x₁ x₂
  map_smul' c x := by ext φ; exact map_smul φ c x

/-- Evaluation of `tauDualPairing X τ`. -/
@[simp, grind =]
theorem tauDualPairing_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {τ : TopologicalSpace X} (x : X) (φ : CompatibleDual X τ) :
    tauDualPairing X τ x φ = φ x := by rfl

/-- Any compatible dual-pair topology `τ` is compatible with the canonical pairing
`tauDualPairing X τ` in the sense of `LinearMap.IsCompatibleTopology`. -/
theorem IsCompatibleDualPair.isCompatibleTopology_tauDualPairing {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {τ : TopologicalSpace X}
    (hτ : IsCompatibleDualPair X τ) : (tauDualPairing X τ).IsCompatibleTopology τ := by
  refine ⟨hτ.isTopologicalAddGroup, hτ.continuousSMul, hτ.locallyConvexSpace, fun ψ ↦
    ⟨fun hψ ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩⟩
  · have h_norm : @Continuous X ℂ (normTopology X) _ ψ := by
      rcases hτ with h | ⟨Z, _, _, _, e, h⟩
      · obtain ⟨φ, hφ⟩ := (h.continuous_iff ψ).mp hψ
        exact (funext hφ : (ψ : X → ℂ) = φ) ▸ normStrongDual_continuous φ
      · obtain ⟨z, hz⟩ := (h.continuous_iff ψ).mp hψ
        exact (funext hz : (ψ : X → ℂ) = predualDualMap e z) ▸
          normStrongDual_continuous (predualDualMap e z)
    refine ⟨⟨normStrongDual_ofLinear ψ h_norm, hψ⟩, fun _ ↦ rfl⟩
  · exact (funext hφ : (ψ : X → ℂ) = φ) ▸ φ.continuous_tau

/-- The Mackey topology `μ(X, (X, τ)*)` is finer than `τ`. -/
theorem IsCompatibleDualPair.mackeyTopology_le_top {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ) :
    (tauDualPairing X τ).mackeyTopology ≤ τ :=
  ((LinearMap.isCompatibleTopology_iff_mackeyTopology_le_and_le_weakBilin
    (tauDualPairing X τ) τ).mp hτ.isCompatibleTopology_tauDualPairing).2.2.2.1

/-- `τ` is finer than the weak topology `σ(X, (X, τ)*)` induced by `tauDualPairing X τ`. -/
theorem IsCompatibleDualPair.top_le_weak {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ) :
    τ ≤ WeakBilin.instTopologicalSpace (tauDualPairing X τ) :=
  ((LinearMap.isCompatibleTopology_iff_mackeyTopology_le_and_le_weakBilin
    (tauDualPairing X τ) τ).mp hτ.isCompatibleTopology_tauDualPairing).2.2.2.2

/-- The norm topology on `X` is finer than `τ`: every `τ`-open set is norm-open. -/
theorem IsCompatibleDualPair.norm_le_top {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ) :
    normTopology X ≤ τ := by
  refine le_trans ?_ hτ.mackeyTopology_le_top
  let B := tauDualPairing X τ
  refine (@continuous_id_iff_le X (normTopology X) B.mackeyTopology).mp <|
    WithSeminorms.continuous_normedSpace_dom X (MackeySpace.withSeminorms B)
      (toMackeySpace B).toLinearMap fun K ↦ ?_
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun φ : K.1 ↦ φ.1.toStrongDual) fun x ↦
    ⟨B.mackeySeminorm K.1 K.2 x, fun φ ↦ B.norm_apply_le_mackeySeminorm K.2 x φ.2⟩
  refine ⟨⟨max C 0, le_max_right C 0⟩, fun x ↦ ?_⟩
  refine (B.mackeySeminorm_le_iff K.2).mpr fun φ hφ ↦ ?_
  change ‖φ x‖ ≤ max C 0 * ‖x‖
  exact (φ.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((hC ⟨φ, hφ⟩).trans (le_max_left C 0)) (norm_nonneg x))

/-- Every `τ`-compact subset of `X` is norm-bounded (`Bornology.IsBounded`). -/
theorem IsCompatibleDualPair.isBounded_of_isCompact {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ)
    {S : Set X} (hS : @IsCompact X τ S) : Bornology.IsBounded S := by
  have : CompleteSpace (CompatibleDual X τ) := CompatibleDual.completeSpace hτ
  let eval : S → CompatibleDual X τ →L[ℂ] ℂ := fun x ↦
    { toLinearMap := tauDualPairing X τ x.1
      cont := AddMonoidHomClass.continuous_of_bound (tauDualPairing X τ x.1) ‖x.1‖ fun φ ↦ by
        simpa [mul_comm] using φ.le_opNorm x.1 }
  have heval_norm (x : S) : ‖eval x‖ = ‖x.1‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x.1) fun φ ↦ ?_
      simpa [eval, mul_comm] using φ.le_opNorm x.1
    · refine hτ.norm_le_of_forall_tauDual (norm_nonneg (eval x)) fun φ ↦ ?_
      simpa [eval, mul_comm] using (eval x).le_opNorm φ
  obtain ⟨C, hC⟩ := banach_steinhaus (g := eval) fun φ ↦ by
    have hφ_cont : @Continuous X ℝ τ _ (fun x : X ↦ ‖φ x‖) := by
      let : TopologicalSpace X := τ; exact φ.continuous_tau.norm
    have hcomp : IsCompact ((fun x : X ↦ ‖φ x‖) '' S) :=
      @IsCompact.image_of_continuousOn X ℝ τ _ _ _ hS hφ_cont.continuousOn
    obtain ⟨M, hM⟩ := hcomp.bddAbove
    exact ⟨M, fun x ↦ hM (mem_image_of_mem _ x.2)⟩
  refine Metric.isBounded_iff_subset_closedBall (0 : X) |>.mpr ⟨C, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← heval_norm ⟨x, hx⟩]
  exact hC ⟨x, hx⟩

/-- Every `τ`-compact subset of `X` has norm bounded above by a uniform constant `M : ℝ`. -/
theorem IsCompatibleDualPair.bddAbove_norm_of_isCompact {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ)
    {S : Set X} (hS : @IsCompact X τ S) : ∃ M : ℝ, ∀ x ∈ S, ‖x‖ ≤ M :=
  isBounded_iff_forall_norm_le.mp (hτ.isBounded_of_isCompact hS)

/-- For a compact space `K` and a `τ`-continuous map `f : K → X`, the range of `t ↦ ‖f t‖` is
bounded above in `ℝ`. -/
theorem IsCompatibleDualPair.bddAbove_range_norm_of_continuous {K : Type*} {X : Type u}
    [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ)
    {f : K → X} (hf : @Continuous K X _ τ f) : BddAbove (Set.range fun t : K ↦ ‖f t‖) := by
  have hcomp : @IsCompact X τ (Set.range f) := @isCompact_range K X _ τ inferInstance f hf
  obtain ⟨M, hM⟩ := hτ.bddAbove_norm_of_isCompact hcomp
  exact ⟨M, by rintro _ ⟨t, rfl⟩; exact hM _ (Set.mem_range_self t)⟩

end TopologyOrderingAndBoundedness

/-! ### Type Synonym `TopWith` Endowing `X` with `τ` -/

section TopWithSection

/-- Type synonym for `X` endowed with the compatible dual-pair topology `τ`. -/
@[expose, nolint unusedArguments]
def TopWith {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (τ : TopologicalSpace X) (_ : IsCompatibleDualPair X τ) : Type _ := X

namespace TopWith

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {τ : TopologicalSpace X} (hτ : IsCompatibleDualPair X τ)

instance instTopologicalSpace : TopologicalSpace (TopWith τ hτ) := τ
instance instAddCommGroup : AddCommGroup (TopWith τ hτ) := inferInstanceAs (AddCommGroup X)
instance instModuleComplex : Module ℂ (TopWith τ hτ) := inferInstanceAs (Module ℂ X)
instance instModuleReal : Module ℝ (TopWith τ hτ) := inferInstanceAs (Module ℝ X)
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (TopWith τ hτ) :=
  inferInstanceAs (IsScalarTower ℝ ℂ X)
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (TopWith τ hτ) :=
  hτ.isTopologicalAddGroup
instance instContinuousSMulComplex : ContinuousSMul ℂ (TopWith τ hτ) := hτ.continuousSMul
instance instContinuousSMulReal : ContinuousSMul ℝ (TopWith τ hτ) := hτ.continuousSMul_real
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (TopWith τ hτ) := hτ.locallyConvexSpace
instance instT2Space : T2Space (TopWith τ hτ) := hτ.t2Space
instance instNontrivial [Nontrivial X] : Nontrivial (TopWith τ hτ) :=
  inferInstanceAs (Nontrivial X)

end TopWith

/-- Canonical `ℂ`-linear equivalence identifying `X` with `TopWith τ hτ`. -/
def toTopWith {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (τ : TopologicalSpace X) (hτ : IsCompatibleDualPair X τ) : X ≃ₗ[ℂ] TopWith τ hτ :=
  LinearEquiv.refl ℂ X

/-- Definitional unfolding of `toTopWith`. -/
theorem toTopWith_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (τ : TopologicalSpace X) (hτ : IsCompatibleDualPair X τ) :
    toTopWith τ hτ = LinearEquiv.refl ℂ X := by rfl

/-- Left-inverse cancellation for `toTopWith`. -/
@[grind =]
theorem toTopWith_symm_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (τ : TopologicalSpace X) (hτ : IsCompatibleDualPair X τ) (x : X) :
    (toTopWith τ hτ).symm (toTopWith τ hτ x) = x := by rfl

/-- Right-inverse cancellation for `toTopWith`. -/
@[grind =]
theorem toTopWith_apply_symm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (τ : TopologicalSpace X) (hτ : IsCompatibleDualPair X τ) (x : TopWith τ hτ) :
    toTopWith τ hτ ((toTopWith τ hτ).symm x) = x := by rfl

/-- Continuity of `toTopWith` from the norm topology on `X` to `TopWith τ hτ`. -/
theorem continuous_toTopWith {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (τ : TopologicalSpace X) (hτ : IsCompatibleDualPair X τ) :
    @Continuous X (TopWith τ hτ) (normTopology X) _ (toTopWith τ hτ) :=
  (@continuous_id_iff_le X (normTopology X) τ).mpr hτ.norm_le_top

end TopWithSection

/-! ### The Banach Space `C(K, (X, τ))` (`CompatibleContinuousMap`) -/

section CompatibleContinuousMapSection

/-- Continuous functions from a compact space `K` into `(X, τ)`, where `τ` is a locally convex
Hausdorff topology compatible with a dual pair `(X, X*)` or `(X, Z)`, equipped with the supremum
norm `‖f‖ = ⨆ t : K, ‖f t‖`. -/
structure CompatibleContinuousMap (K : Type*) {X : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (τ : TopologicalSpace X) (hτ : IsCompatibleDualPair X τ) where
  /-- The underlying function `K → X`. -/
  toFun : K → X
  /-- Continuity of `toFun` into `(X, τ)`. -/
  continuous_toFun : @Continuous K X _ τ toFun

namespace CompatibleContinuousMap

section CoreInstances

variable {K : Type*} {X : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup X] [NormedSpace ℂ X] {τ : TopologicalSpace X}
  {hτ : IsCompatibleDualPair X τ}

instance instFunLike : FunLike (CompatibleContinuousMap K τ hτ) K X where
  coe := CompatibleContinuousMap.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `CompatibleContinuousMap`. -/
@[ext]
theorem ext {f g : CompatibleContinuousMap K τ hτ} (h : ∀ t : K, f t = g t) : f = g :=
  DFunLike.ext f g h

/-- Coercion of `CompatibleContinuousMap K τ hτ` to functions `K → X` is injective. -/
theorem coe_injective : Function.Injective ((↑) : CompatibleContinuousMap K τ hτ → K → X) :=
  DFunLike.coe_injective

/-- Evaluation of a `CompatibleContinuousMap` constructed by `mk`. -/
@[simp, grind =]
theorem coe_mk (f : K → X) (hf : @Continuous K X _ τ f) :
    ((⟨f, hf⟩ : CompatibleContinuousMap K τ hτ) : K → X) = f := by rfl

/-- Continuity of `f : CompatibleContinuousMap K τ hτ` into `(X, τ)`. -/
theorem continuous (f : CompatibleContinuousMap K τ hτ) : @Continuous K X _ τ f :=
  f.continuous_toFun

/-- Every `f : CompatibleContinuousMap K τ hτ` has norm-bounded range on `K`. -/
theorem bddAbove_range_norm (f : CompatibleContinuousMap K τ hτ) :
    BddAbove (Set.range fun t : K ↦ ‖f t‖) :=
  hτ.bddAbove_range_norm_of_continuous f.continuous

instance instNormedAddCommGroup : NormedAddCommGroup (CompatibleContinuousMap K τ hτ) :=
  let z : Zero (CompatibleContinuousMap K τ hτ) := ⟨⟨0, @continuous_const K X _ τ 0⟩⟩
  let add : Add (CompatibleContinuousMap K τ hτ) := ⟨fun f g ↦ ⟨f + g, by
    let : TopologicalSpace X := τ; have := hτ.isTopologicalAddGroup
    exact f.continuous.add g.continuous⟩⟩
  let neg : Neg (CompatibleContinuousMap K τ hτ) := ⟨fun f ↦ ⟨-f, by
    let : TopologicalSpace X := τ; have := hτ.isTopologicalAddGroup
    exact f.continuous.neg⟩⟩
  let sub : Sub (CompatibleContinuousMap K τ hτ) := ⟨fun f g ↦ ⟨f - g, by
    let : TopologicalSpace X := τ; have := hτ.isTopologicalAddGroup
    exact f.continuous.sub g.continuous⟩⟩
  let nsmul : SMul ℕ (CompatibleContinuousMap K τ hτ) := ⟨fun n f ↦ ⟨fun t ↦ (n : ℂ) • f t, by
    let : TopologicalSpace X := τ; have := hτ.continuousSMul
    exact f.continuous.const_smul (n : ℂ)⟩⟩
  let zsmul : SMul ℤ (CompatibleContinuousMap K τ hτ) := ⟨fun k f ↦ ⟨fun t ↦ (k : ℂ) • f t, by
    let : TopologicalSpace X := τ; have := hτ.continuousSMul
    exact f.continuous.const_smul (k : ℂ)⟩⟩
  let addGrp : AddCommGroup (CompatibleContinuousMap K τ hτ) :=
    @Function.Injective.addCommGroup (CompatibleContinuousMap K τ hτ) (K → X)
      add z nsmul neg sub zsmul _ ((↑) : CompatibleContinuousMap K τ hτ → K → X)
      coe_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun f n ↦ funext fun t ↦ by change (n : ℂ) • f t = n • f t; simp [Nat.cast_smul_eq_nsmul])
      (fun f k ↦ funext fun t ↦ by change (k : ℂ) • f t = k • f t; simp [Int.cast_smul_eq_zsmul])
  let : AddCommGroup (CompatibleContinuousMap K τ hτ) := addGrp
  let gNorm : AddGroupNorm (CompatibleContinuousMap K τ hτ) :=
    { toFun := fun f ↦ ⨆ t : K, ‖f t‖
      map_zero' := by simp [show (fun t : K ↦ ‖((0 : CompatibleContinuousMap K τ hτ) t)‖) =
        fun _ ↦ 0 from funext fun _ ↦ norm_zero]
      add_le' := fun f g ↦ by
        by_cases hK : Nonempty K
        · refine ciSup_le fun t ↦ ?_
          change ‖f t + g t‖ ≤ (⨆ t : K, ‖f t‖) + (⨆ t : K, ‖g t‖)
          exact (norm_add_le (f t) (g t)).trans
            (add_le_add (le_ciSup f.bddAbove_range_norm t) (le_ciSup g.bddAbove_range_norm t))
        · have : IsEmpty K := not_nonempty_iff.mp hK; simp
      neg' := fun f ↦ by simp [show (fun t : K ↦ ‖(-f) t‖) = fun t : K ↦ ‖f t‖ from
        funext fun t ↦ norm_neg (f t)]
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        ext t; exact norm_le_zero_iff.mp (hf ▸ le_ciSup f.bddAbove_range_norm t) }
  AddGroupNorm.toNormedAddCommGroup gNorm

/-- Evaluation of `0 : CompatibleContinuousMap K τ hτ`. -/
@[simp, grind =]
theorem zero_apply (t : K) : (0 : CompatibleContinuousMap K τ hτ) t = 0 := by rfl

/-- Evaluation of `f + g` in `CompatibleContinuousMap K τ hτ`. -/
@[simp, grind =]
theorem add_apply (f g : CompatibleContinuousMap K τ hτ) (t : K) : (f + g) t = f t + g t := by rfl

/-- Evaluation of `-f` in `CompatibleContinuousMap K τ hτ`. -/
@[simp, grind =]
theorem neg_apply (f : CompatibleContinuousMap K τ hτ) (t : K) : (-f) t = -f t := by rfl

/-- Evaluation of `f - g` in `CompatibleContinuousMap K τ hτ`. -/
@[simp, grind =]
theorem sub_apply (f g : CompatibleContinuousMap K τ hτ) (t : K) : (f - g) t = f t - g t := by rfl

/-- The supremum norm formula `‖f‖ = ⨆ t : K, ‖f t‖`. -/
theorem norm_eq_iSup (f : CompatibleContinuousMap K τ hτ) : ‖f‖ = ⨆ t : K, ‖f t‖ := by rfl

/-- Definitional unfolding of the supremum norm on `CompatibleContinuousMap`. -/
theorem norm_def (f : CompatibleContinuousMap K τ hτ) : ‖f‖ = ⨆ t : K, ‖f t‖ := by rfl

/-- Pointwise norm is bounded by the supremum norm. -/
theorem norm_apply_le_norm (f : CompatibleContinuousMap K τ hτ) (t : K) : ‖f t‖ ≤ ‖f‖ :=
  le_ciSup f.bddAbove_range_norm t

/-- Characterization of `‖f‖ ≤ M` for `0 ≤ M`. -/
theorem norm_le_iff {f : CompatibleContinuousMap K τ hτ} {M : ℝ} (hM : 0 ≤ M) :
    ‖f‖ ≤ M ↔ ∀ t : K, ‖f t‖ ≤ M := by
  refine ⟨fun h t ↦ (f.norm_apply_le_norm t).trans h, fun h ↦ ?_⟩
  by_cases hK : Nonempty K
  · exact ciSup_le h
  · have : IsEmpty K := not_nonempty_iff.mp hK; simpa [norm_def] using hM

/-- Characterization of `‖f‖ ≤ M` when `K` is nonempty. -/
theorem norm_le_iff_of_nonempty [Nonempty K] {f : CompatibleContinuousMap K τ hτ} {M : ℝ} :
    ‖f‖ ≤ M ↔ ∀ t : K, ‖f t‖ ≤ M :=
  ⟨fun h t ↦ (f.norm_apply_le_norm t).trans h, fun h ↦ ciSup_le h⟩

instance instNormedSpaceComplex : NormedSpace ℂ (CompatibleContinuousMap K τ hτ) :=
  let modC : Module ℂ (CompatibleContinuousMap K τ hτ) :=
    { smul := fun c f ↦ ⟨fun t ↦ c • f t, by
        let : TopologicalSpace X := τ; have := hτ.continuousSMul
        exact f.continuous.const_smul c⟩
      one_smul := fun f ↦ ext fun t ↦ one_smul ℂ (f t)
      mul_smul := fun c₁ c₂ f ↦ ext fun t ↦ mul_smul c₁ c₂ (f t)
      smul_zero := fun c ↦ ext fun t ↦ smul_zero (A := X) c
      smul_add := fun c f g ↦ ext fun t ↦ smul_add c (f t) (g t)
      add_smul := fun c₁ c₂ f ↦ ext fun t ↦ add_smul c₁ c₂ (f t)
      zero_smul := fun f ↦ ext fun t ↦ zero_smul ℂ (f t) }
  @NormedSpace.mk ℂ (CompatibleContinuousMap K τ hτ) _ _ modC fun c f ↦ by
    by_cases hK : Nonempty K
    · refine (norm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg f))).mpr fun t ↦ ?_
      change ‖c • f t‖ ≤ ‖c‖ * ‖f‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (f.norm_apply_le_norm t) (norm_nonneg c)
    · have : IsEmpty K := not_nonempty_iff.mp hK
      have hcf : ‖@HSMul.hSMul _ _ _ (@instHSMul _ _ modC.toSMul) c f‖ = 0 := by simp [norm_def]
      rw [hcf]; exact mul_nonneg (norm_nonneg c) (norm_nonneg f)

/-- Evaluation of `c • f` (`c : ℂ`) in `CompatibleContinuousMap K τ hτ`. -/
@[simp, grind =]
theorem smul_apply (c : ℂ) (f : CompatibleContinuousMap K τ hτ) (t : K) :
    (c • f) t = c • f t := by rfl

instance instNormedSpaceReal : NormedSpace ℝ (CompatibleContinuousMap K τ hτ) :=
  let modR : Module ℝ (CompatibleContinuousMap K τ hτ) :=
    { smul := fun r f ↦ (r : ℂ) • f
      one_smul := fun f ↦ ext fun t ↦ by change (((1 : ℝ) : ℂ) • f) t = f t; simp
      mul_smul := fun r₁ r₂ f ↦ ext fun t ↦ by
        change (((r₁ * r₂ : ℝ) : ℂ) • f) t = ((r₁ : ℂ) • ((r₂ : ℂ) • f)) t
        simp [mul_smul]
      smul_zero := fun r ↦ smul_zero (r : ℂ)
      smul_add := fun r f g ↦ smul_add (r : ℂ) f g
      add_smul := fun r₁ r₂ f ↦ by
        change ((r₁ + r₂ : ℝ) : ℂ) • f = (r₁ : ℂ) • f + (r₂ : ℂ) • f
        push_cast; exact add_smul _ _ _
      zero_smul := fun f ↦ by change ((0 : ℝ) : ℂ) • f = 0; simp }
  @NormedSpace.mk ℝ (CompatibleContinuousMap K τ hτ) _ _ modR fun r f ↦ by
    change ‖(r : ℂ) • f‖ ≤ ‖r‖ * ‖f‖
    simpa [Complex.norm_real] using norm_smul_le (r : ℂ) f

/-- Evaluation of `r • f` (`r : ℝ`) in `CompatibleContinuousMap K τ hτ`. -/
@[simp, grind =]
theorem smul_real_apply (r : ℝ) (f : CompatibleContinuousMap K τ hτ) (t : K) :
    (r • f) t = r • f t := by
  change ((r : ℂ) • f) t = r • f t
  rw [smul_apply]
  exact algebraMap_smul ℂ r (f t)

instance instIsScalarTowerRealComplex :
    IsScalarTower ℝ ℂ (CompatibleContinuousMap K τ hτ) where
  smul_assoc r c f := ext fun t ↦ by
    rw [smul_apply, smul_real_apply, smul_apply, smul_assoc]

/-- Characterization of distance in `CompatibleContinuousMap`. -/
theorem dist_eq_iSup (f g : CompatibleContinuousMap K τ hτ) :
    dist f g = ⨆ t : K, dist (f t) (g t) := by
  simp only [dist_eq_norm, norm_eq_iSup, sub_apply]

/-- Pointwise distance is bounded by distance in `CompatibleContinuousMap`. -/
theorem dist_apply_le_dist (f g : CompatibleContinuousMap K τ hτ) (t : K) :
    dist (f t) (g t) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, ← sub_apply]
  exact (f - g).norm_apply_le_norm t

/-- `C(K, (X, τ))` is a Banach space (`CompleteSpace`). -/
instance instCompleteSpace [CompleteSpace X] :
    CompleteSpace (CompatibleContinuousMap K τ hτ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ t : K, ∃ x : X, Tendsto (fun n ↦ u n t) atTop (@nhds X (normTopology X) x) :=
    fun t ↦ cauchySeq_tendsto_of_complete
      (hu.map (LipschitzWith.mk_one fun f g ↦ dist_apply_le_dist f g t).uniformContinuous)
  choose f hf_lim using hpt
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t : K, ‖u n t - f t‖ ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn t ↦ ?_⟩
    have hbd : ∀ m ≥ N, dist (u n t) (u m t) ≤ ε := fun m hm ↦
      (dist_apply_le_dist (u n) (u m) t).trans (hN n hn m hm).le
    have hlim : Tendsto (fun m ↦ dist (u n t) (u m t)) atTop
        (@nhds ℝ _ (dist (u n t) (f t))) :=
      tendsto_dist_const_norm (u n t) (f t) (hf_lim t)
    simpa [dist_eq_norm] using le_of_tendsto hlim (eventually_atTop.mpr ⟨N, hbd⟩)
  have hf_cont : @Continuous K X _ τ f := by
    let : TopologicalSpace X := τ
    have : IsTopologicalAddGroup X := hτ.isTopologicalAddGroup
    rw [continuous_iff_continuousAt]
    intro t₀ V hV
    change f ⁻¹' V ∈ 𝓝 t₀
    have hV0 : (fun x : X ↦ x + f t₀) ⁻¹' V ∈ @nhds X τ 0 := by
      have hc : @Continuous X X τ τ (fun x : X ↦ x + f t₀) := continuous_id.add continuous_const
      exact hc.continuousAt.preimage_mem_nhds (by rwa [zero_add])
    obtain ⟨W₁, hW₁, hW₁_sub⟩ := exists_nhds_zero_half hV0
    obtain ⟨W, hW, hW_sub⟩ := exists_nhds_zero_half hW₁
    have hW_norm : W ∈ @nhds X (normTopology X) 0 := nhds_mono hτ.norm_le_top hW
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := (@Metric.mem_nhds_iff X _ 0 W).mp hW_norm
    obtain ⟨N, hN⟩ := hunif (δ / 2) (half_pos hδ_pos)
    have huN_nhds : (fun t : K ↦ u N t - u N t₀) ⁻¹' W₁ ∈ 𝓝 t₀ := by
      have hsub : @Continuous K X _ τ (fun t ↦ u N t - u N t₀) :=
        (u N).continuous.sub continuous_const
      have hsub0 : (u N) t₀ - (u N) t₀ = 0 := sub_self (u N t₀)
      exact hsub.continuousAt.preimage_mem_nhds (hsub0 ▸ hW₁)
    refine Filter.mem_of_superset huN_nhds fun t ht ↦ ?_
    have h1 : f t - u N t ∈ W := by
      refine hδ_ball ?_
      rw [Metric.mem_ball, dist_zero_right, norm_sub_rev]
      exact (hN N le_rfl t).trans_lt (half_lt_self hδ_pos)
    have h2 : u N t₀ - f t₀ ∈ W := by
      refine hδ_ball ?_
      rw [Metric.mem_ball, dist_zero_right]
      exact (hN N le_rfl t₀).trans_lt (half_lt_self hδ_pos)
    have htot := hW₁_sub _ ht _ (hW_sub _ h1 _ h2)
    change (u N t - u N t₀) + ((f t - u N t) + (u N t₀ - f t₀)) + f t₀ ∈ V at htot
    have halg : (u N t - u N t₀) + ((f t - u N t) + (u N t₀ - f t₀)) + f t₀ = f t := by abel
    rwa [halg] at htot
  refine ⟨⟨f, hf_cont⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  exact ((norm_le_iff (half_pos hε).le).mpr fun t ↦ by
    simpa [sub_apply] using hN n hn t).trans_lt (half_lt_self hε)

/-- Equivalence between `CompatibleContinuousMap K τ hτ` and Mathlib's `C(K, TopWith τ hτ)`. -/
def equivTopWithContinuousMap : CompatibleContinuousMap K τ hτ ≃ₗ[ℂ] C(K, TopWith τ hτ) where
  toFun f := ⟨fun t ↦ toTopWith τ hτ (f t), f.continuous⟩
  invFun f := ⟨fun t ↦ (toTopWith τ hτ).symm (f t), f.continuous⟩
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := ContinuousMap.ext fun _ ↦ rfl
  map_add' f g := ContinuousMap.ext fun t ↦ (toTopWith τ hτ).map_add (f t) (g t)
  map_smul' c f := ContinuousMap.ext fun t ↦ (toTopWith τ hτ).map_smul c (f t)

/-- Evaluation of `equivTopWithContinuousMap`. -/
@[simp, grind =]
theorem equivTopWithContinuousMap_apply (f : CompatibleContinuousMap K τ hτ) (t : K) :
    equivTopWithContinuousMap f t = toTopWith τ hτ (f t) := by rfl

/-- Inverse evaluation of `equivTopWithContinuousMap`. -/
@[simp, grind =]
theorem equivTopWithContinuousMap_symm_apply (f : C(K, TopWith τ hτ)) (t : K) :
    (equivTopWithContinuousMap (τ := τ) (hτ := hτ)).symm f t =
      (toTopWith τ hτ).symm (f t) := by rfl

end CoreInstances

section NormAndWeakBridges

variable {K : Type*} {X : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Linear isometric equivalence identifying `C(K, X)` with `CompatibleContinuousMap K` under the
norm topology. -/
def ofNormContinuous :
    C(K, X) ≃ₗᵢ[ℂ] CompatibleContinuousMap K (normTopology X) (isCompatibleDualPair_norm X) where
  toFun f := ⟨f, f.continuous⟩
  invFun f := ⟨f, f.continuous⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by change ⨆ t : K, ‖f t‖ = ‖f‖; exact f.norm_eq_iSup_norm.symm

/-- Evaluation of `ofNormContinuous`. -/
@[simp, grind =]
theorem ofNormContinuous_apply (f : C(K, X)) (t : K) :
    ofNormContinuous f t = f t := by rfl

/-- Inverse evaluation of `ofNormContinuous`. -/
@[simp, grind =]
theorem ofNormContinuous_symm_apply
    (f : CompatibleContinuousMap K (normTopology X) (isCompatibleDualPair_norm X)) (t : K) :
    ofNormContinuous.symm f t = f t := by rfl

/-- Linear equivalence identifying `CompatibleContinuousMap K` under the weak topology `σ(X, X*)`
with `C(K, WeakSpace ℂ X)`. -/
def weakSpaceEquiv :
    CompatibleContinuousMap K (weakTopology X) (isCompatibleDualPair_weak X) ≃ₗ[ℂ]
      C(K, WeakSpace ℂ X) where
  toFun f := ⟨fun t ↦ toWeakSpace ℂ X (f t), f.continuous⟩
  invFun f := ⟨fun t ↦ (toWeakSpace ℂ X).symm (f t), f.continuous⟩
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := ContinuousMap.ext fun _ ↦ rfl
  map_add' f g := ContinuousMap.ext fun t ↦ (toWeakSpace ℂ X).map_add (f t) (g t)
  map_smul' c f := ContinuousMap.ext fun t ↦ (toWeakSpace ℂ X).map_smul c (f t)

/-- Evaluation of `weakSpaceEquiv`. -/
@[simp, grind =]
theorem weakSpaceEquiv_apply
    (f : CompatibleContinuousMap K (weakTopology X) (isCompatibleDualPair_weak X)) (t : K) :
    weakSpaceEquiv f t = toWeakSpace ℂ X (f t) := by rfl

/-- Inverse evaluation of `weakSpaceEquiv`. -/
@[simp, grind =]
theorem weakSpaceEquiv_symm_apply (f : C(K, WeakSpace ℂ X)) (t : K) :
    (weakSpaceEquiv (K := K) (X := X)).symm f t = (toWeakSpace ℂ X).symm (f t) := by rfl

end NormAndWeakBridges

section Constructions

variable {K : Type*} {X : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup X] [NormedSpace ℂ X] {τ : TopologicalSpace X}
  {hτ : IsCompatibleDualPair X τ}

variable (K)

/-- Constant map `t ↦ x` in `CompatibleContinuousMap K τ hτ`. -/
def const (hτ : IsCompatibleDualPair X τ) (x : X) : CompatibleContinuousMap K τ hτ :=
  ⟨fun _ ↦ x, @continuous_const K X _ τ x⟩

/-- Evaluation of `const`. -/
@[simp, grind =]
theorem const_apply (hτ : IsCompatibleDualPair X τ) (x : X) (t : K) :
    const K hτ x t = x := by rfl

variable {K}

/-- Norm bound for a constant map in `CompatibleContinuousMap`. -/
theorem norm_const_le (hτ : IsCompatibleDualPair X τ) (x : X) : ‖const K hτ x‖ ≤ ‖x‖ :=
  (norm_le_iff (norm_nonneg x)).mpr fun _ ↦ le_rfl

/-- Norm of a constant map on a nonempty compact space. -/
@[simp]
theorem norm_const [Nonempty K] (hτ : IsCompatibleDualPair X τ) (x : X) :
    ‖const K hτ x‖ = ‖x‖ := by
  refine le_antisymm (norm_const_le hτ x) ?_
  obtain ⟨t⟩ := ‹Nonempty K›
  simpa using (const K hτ x).norm_apply_le_norm t

/-- Pointwise multiplication `(φ • f)(t) = φ(t) • f(t)` of a scalar continuous function
`φ : C(K, ℂ)` and `f : CompatibleContinuousMap K τ hτ`. -/
def pointwiseSMul (φ : C(K, ℂ)) (f : CompatibleContinuousMap K τ hτ) :
    CompatibleContinuousMap K τ hτ :=
  ⟨fun t ↦ φ t • f t, by
    let : TopologicalSpace X := τ
    have : ContinuousSMul ℂ X := hτ.continuousSMul
    exact φ.continuous.smul f.continuous⟩

/-- Evaluation of `pointwiseSMul`. -/
@[simp, grind =]
theorem pointwiseSMul_apply (φ : C(K, ℂ)) (f : CompatibleContinuousMap K τ hτ) (t : K) :
    pointwiseSMul φ f t = φ t • f t := by rfl

/-- Norm bound `‖pointwiseSMul φ f‖ ≤ ‖φ‖ * ‖f‖`. -/
theorem norm_pointwiseSMul_le (φ : C(K, ℂ)) (f : CompatibleContinuousMap K τ hτ) :
    ‖pointwiseSMul φ f‖ ≤ ‖φ‖ * ‖f‖ := by
  refine (norm_le_iff (mul_nonneg (norm_nonneg φ) (norm_nonneg f))).mpr fun t ↦ ?_
  rw [pointwiseSMul_apply, norm_smul]
  exact mul_le_mul (φ.norm_coe_le_norm t) (f.norm_apply_le_norm t) (norm_nonneg _) (norm_nonneg φ)

/-- Elementary tensor `t ↦ φ t • x` in `CompatibleContinuousMap K τ hτ`. -/
def tensorMap (hτ : IsCompatibleDualPair X τ) (φ : C(K, ℂ)) (x : X) :
    CompatibleContinuousMap K τ hτ :=
  ⟨fun t ↦ φ t • x, by
    let : TopologicalSpace X := τ
    have : ContinuousSMul ℂ X := hτ.continuousSMul
    exact φ.continuous.smul continuous_const⟩

/-- Evaluation of `tensorMap`. -/
@[simp, grind =]
theorem tensorMap_apply (hτ : IsCompatibleDualPair X τ) (φ : C(K, ℂ)) (x : X) (t : K) :
    tensorMap hτ φ x t = φ t • x := by rfl

/-- Relation `tensorMap hτ φ x = pointwiseSMul φ (const K hτ x)`. -/
theorem tensorMap_eq_pointwiseSMul_const (hτ : IsCompatibleDualPair X τ) (φ : C(K, ℂ)) (x : X) :
    tensorMap hτ φ x = pointwiseSMul φ (const K hτ x) := by rfl

/-- Norm of an elementary tensor `tensorMap hτ φ x`. -/
@[simp]
theorem norm_tensorMap (hτ : IsCompatibleDualPair X τ) (φ : C(K, ℂ)) (x : X) :
    ‖tensorMap hτ φ x‖ = ‖φ‖ * ‖x‖ := by
  by_cases hK : Nonempty K
  · refine le_antisymm ?_ ?_
    · exact (norm_le_iff (mul_nonneg (norm_nonneg φ) (norm_nonneg x))).mpr fun t ↦ by
        rw [tensorMap_apply, norm_smul]
        exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm t) (norm_nonneg x)
    · by_cases hx : x = 0
      · simp [hx, norm_nonneg]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        rw [← le_div_iff₀ hx_pos]
        refine (ContinuousMap.norm_le _ (div_nonneg (norm_nonneg _) hx_pos.le)).mpr fun t ↦ ?_
        rw [le_div_iff₀ hx_pos, ← norm_smul, ← tensorMap_apply hτ φ x t]
        exact (tensorMap hτ φ x).norm_apply_le_norm t
  · have : IsEmpty K := not_nonempty_iff.mp hK
    have hφ0 : φ = 0 := ContinuousMap.ext fun t ↦ isEmptyElim t
    simp [hφ0, norm_def]

/-- Postcomposition of `f : CompatibleContinuousMap K τ hτ` with a compatible dual functional
`yStar : CompatibleDual X τ` yields a scalar continuous map in `C(K, ℂ)`. -/
def postcompDual (yStar : CompatibleDual X τ) (f : CompatibleContinuousMap K τ hτ) : C(K, ℂ) :=
  ⟨fun t ↦ yStar (f t), yStar.continuous_tau.comp f.continuous⟩

/-- Evaluation of `postcompDual`. -/
@[simp, grind =]
theorem postcompDual_apply (yStar : CompatibleDual X τ) (f : CompatibleContinuousMap K τ hτ)
    (t : K) : postcompDual yStar f t = yStar (f t) := by rfl

/-- Norm bound `‖postcompDual yStar f‖ ≤ ‖yStar‖ * ‖f‖`. -/
theorem norm_postcompDual_le (yStar : CompatibleDual X τ) (f : CompatibleContinuousMap K τ hτ) :
    ‖postcompDual yStar f‖ ≤ ‖yStar‖ * ‖f‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg yStar) (norm_nonneg f))).mpr fun t ↦
    (yStar.le_opNorm (f t)).trans
      (mul_le_mul_of_nonneg_left (f.norm_apply_le_norm t) (norm_nonneg yStar))

/-- Restriction of `f : CompatibleContinuousMap K τ hτ` to a closed subset `L : Set K`. -/
def restrict {L : Set K} (hL : IsClosed L) :
    CompatibleContinuousMap K τ hτ →ₗ[ℂ]
      @CompatibleContinuousMap L X _ (isCompact_iff_compactSpace.mp hL.isCompact) _ _ τ hτ where
  toFun f :=
    @CompatibleContinuousMap.mk L X _ (isCompact_iff_compactSpace.mp hL.isCompact) _ _ τ hτ
      (fun t ↦ f t.1)
      (by let : TopologicalSpace X := τ; exact f.continuous.comp continuous_subtype_val)
  map_add' _ _ := by
    have : CompactSpace L := isCompact_iff_compactSpace.mp hL.isCompact; ext t; rfl
  map_smul' _ _ := by
    have : CompactSpace L := isCompact_iff_compactSpace.mp hL.isCompact; ext t; rfl

/-- Evaluation of `restrict`. -/
@[simp, grind =]
theorem restrict_apply {L : Set K} (hL : IsClosed L) (f : CompatibleContinuousMap K τ hτ)
    (t : L) : restrict hL f t = f t.1 := by rfl

/-- Restriction does not increase the supremum norm. -/
theorem norm_restrict_le {L : Set K} (hL : IsClosed L) (f : CompatibleContinuousMap K τ hτ) :
    ‖restrict hL f‖ ≤ ‖f‖ :=
  (@norm_le_iff L X _ (isCompact_iff_compactSpace.mp hL.isCompact) _ _ τ hτ (restrict hL f) ‖f‖
    (norm_nonneg f)).mpr fun t ↦ f.norm_apply_le_norm t.1

end Constructions

end CompatibleContinuousMap

end CompatibleContinuousMapSection

end Papers.arxiv_2103_04012

end
