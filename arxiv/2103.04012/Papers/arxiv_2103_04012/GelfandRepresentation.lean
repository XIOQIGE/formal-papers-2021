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

public import Papers.arxiv_2103_04012.VectorFunctionSpace
public import Papers.arxiv_2103_04012.FunctionSpaceAndBallAlgebras
public import Papers.arxiv_2103_04012.SSD2PAndD2P
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace

import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Gelfand Representation for Bounded Vector-Valued Function Spaces

We construct the isometric Gelfand representation mapping a bounded `X`-valued function space
`S ≤ Ω →ᵇ X` over a complex function algebra `A ≤ Ω →ᵇ ℂ` into `C(M_A, (X**, w*))`, where
`M_A = WeakDual.characterSpace ℂ A` is the maximal ideal space of `A`, prove that its range
is an `(X**, w*)`-valued function space over the Gelfand uniform algebra `gelfandRange A`, and
deduce the diameter-two property (`NormedSpace.HasD2P`) for bounded vector-valued function spaces
and the closed-unit-ball spaces `C_b(B_X, Y)`, `A_b(B_X, Y)`, and `A_u(B_X, Y)`.

## Main declarations

* `Papers.arxiv_2103_04012.weakStarDualDualTopology`: the weak-star topology `σ(X**, X*)` on
  `NormStrongDual (NormStrongDual X)`.
* `Papers.arxiv_2103_04012.vectorGelfandMap`,
  `Papers.arxiv_2103_04012.norm_vectorGelfandMap`,
  `Papers.arxiv_2103_04012.vectorGelfandIsometry`,
  `Papers.arxiv_2103_04012.gelfandRangeSubmodule`,
  `Papers.arxiv_2103_04012.vectorGelfandEquiv`: the vector-valued Gelfand transform, its
  isometry property, its range submodule, and the isometric equivalence `S ≃ₗᵢ[ℂ] gelfandRange`.
* `Papers.arxiv_2103_04012.mem_compatibleDual_weakStar_iff`,
  `Papers.arxiv_2103_04012.baseAlgebraSet_gelfandRangeSubmodule`,
  `Papers.arxiv_2103_04012.smul_mem_gelfandRangeSubmodule`,
  `Papers.arxiv_2103_04012.isVectorFunctionSpace_gelfandRange`,
  `Papers.arxiv_2103_04012.not_finiteDimensional_gelfandRange`: verification that the Gelfand
  range satisfies all axioms of an `(X**, w*)`-valued function space over `gelfandRange A`.
* `Papers.arxiv_2103_04012.isBoundedVectorFunctionSpace_hasD2P`,
  `Papers.arxiv_2103_04012.closedUnitBallContinuous_vector_hasD2P`,
  `Papers.arxiv_2103_04012.closedUnitBallHolomorphic_vector_hasD2P`,
  `Papers.arxiv_2103_04012.closedUnitBallHolomorphicUnif_vector_hasD2P`: the diameter-two
  property for bounded vector-valued function spaces over infinite-dimensional function algebras
  and for the vector-valued ball spaces `C_b(B_X, Y)`, `A_b(B_X, Y)`, and `A_u(B_X, Y)`.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_04012

open Bornology Filter Metric Set Topology PaperLib
open scoped BoundedContinuousFunction

universe u v

/-! ### Weak-Star Topology on `X**` and Pointwise Gelfand Evaluation -/

section WeakStarAndPointwise

/-- The weak-star topology `σ(X**, X*)` on the strong bidual
`NormStrongDual (NormStrongDual X)`. -/
abbrev weakStarDualDualTopology (X : Type v) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    TopologicalSpace (NormStrongDual (NormStrongDual X)) :=
  WeakBilin.instTopologicalSpace (normDualPairing (NormStrongDual X))

/-- Pointwise evaluation functional in `CompatibleDual (X**, w*)` induced by `xStar : X*`. -/
def evalStrongDualToWeakStar {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (xStar : NormStrongDual X) :
    CompatibleDual (NormStrongDual (NormStrongDual X)) (weakStarDualDualTopology X) where
  toStrongDual := ContinuousLinearMap.apply ℂ ℂ xStar
  continuous_tau := WeakBilin.eval_continuous (normDualPairing (NormStrongDual X)) xStar

/-- Pointwise evaluation of `evalStrongDualToWeakStar`. -/
@[simp, grind =]
theorem evalStrongDualToWeakStar_apply {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (xStar : NormStrongDual X) (Φ : NormStrongDual (NormStrongDual X)) :
    evalStrongDualToWeakStar xStar Φ = Φ xStar := by rfl

/-- Every functional in `CompatibleDual (X**, w*)` is uniquely represented by evaluation at an
element `xStar : X*`. -/
theorem mem_compatibleDual_weakStar_iff {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (yStar : CompatibleDual (NormStrongDual (NormStrongDual X)) (weakStarDualDualTopology X)) :
    ∃! xStar : NormStrongDual X,
      ∀ Φ : NormStrongDual (NormStrongDual X), yStar Φ = Φ xStar := by
  let B := normDualPairing (NormStrongDual X)
  let φ' : StrongDual ℂ (WeakBilin B) :=
    { toLinearMap := yStar.toStrongDual.toLinearMap.comp (toWeakBilin B).symm.toLinearMap
      cont := yStar.continuous_tau }
  obtain ⟨xStar, hxStar⟩ := LinearMap.dualEmbedding_surjective B φ'
  refine ⟨xStar, fun Φ ↦ (DFunLike.congr_fun hxStar (toWeakBilin B Φ)).symm, fun x₁ hx₁ ↦ ?_⟩
  by_contra hne
  have hdiff : x₁ - xStar ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨Φ, _, hΦ⟩ := exists_dual_vector ℂ (x₁ - xStar) (norm_ne_zero_iff.mpr hdiff)
  have hzero : Φ (x₁ - xStar) = 0 := by
    have heq : Φ xStar = yStar Φ := DFunLike.congr_fun hxStar (toWeakBilin B Φ)
    rw [map_sub, ← hx₁ Φ, heq, sub_self]
  rw [hΦ] at hzero
  exact hdiff (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hzero))

end WeakStarAndPointwise

/-! ### Vector-Valued Gelfand Transform and Isometry -/

section GelfandTransform

variable {Ω : Type u} {X : Type v} [TopologicalSpace Ω] [NormedAddCommGroup X] [NormedSpace ℂ X]
  {S : Submodule ℂ (Ω →ᵇ X)} {A : Subalgebra ℂ (Ω →ᵇ ℂ)}

/-- Postcomposition of `g ∈ S` with `xStar : NormStrongDual X` lies in the base algebra `A`. -/
theorem IsBoundedVectorFunctionSpace.postcompDualBounded_mem
    (hS : IsBoundedVectorFunctionSpace S A) {g : Ω →ᵇ X} (hg : g ∈ S)
    (xStar : NormStrongDual X) : postcompDualBounded xStar g ∈ A := by
  change postcompDualBounded xStar g ∈ (A : Set (Ω →ᵇ ℂ))
  rw [hS.baseAlgebra, mem_baseBoundedAlgebraSet_iff]
  exact ⟨g, hg, xStar, rfl⟩

/-- The character space of the base algebra `A` of a bounded vector-valued function space is
compact in the weak-star topology. -/
theorem IsBoundedVectorFunctionSpace.compactSpace_characterSpace
    (hS : IsBoundedVectorFunctionSpace S A) :
    CompactSpace (WeakDual.characterSpace ℂ A) :=
  let _ : CompleteSpace A := hS.isFunctionAlgebra.completeSpace
  inferInstance

private lemma norm_character_le_one (hS : IsBoundedVectorFunctionSpace S A)
    (φ : WeakDual.characterSpace ℂ A) (a : A) :
    ‖φ a‖ ≤ ‖a‖ := by
  have : CompleteSpace A := hS.isFunctionAlgebra.completeSpace
  have hop : ‖(WeakDual.CharacterSpace.toCLM φ) a‖ ≤
      ‖WeakDual.toStrongDual (φ : WeakDual ℂ A)‖ * ‖a‖ :=
    (WeakDual.toStrongDual (φ : WeakDual ℂ A)).le_opNorm a
  have hφ : ‖WeakDual.toStrongDual (φ : WeakDual ℂ A)‖ ≤ ‖(1 : A)‖ :=
    WeakDual.CharacterSpace.norm_le_norm_one φ
  have h1 : ‖(1 : A)‖ ≤ 1 := by
    change ‖BoundedContinuousFunction.const Ω (1 : ℂ)‖ ≤ 1
    simpa using BoundedContinuousFunction.norm_const_le (α := Ω) (1 : ℂ)
  calc
    ‖φ a‖ = ‖(WeakDual.CharacterSpace.toCLM φ) a‖ := rfl
    _ ≤ ‖WeakDual.toStrongDual (φ : WeakDual ℂ A)‖ * ‖a‖ := hop
    _ ≤ ‖(1 : A)‖ * ‖a‖ := by gcongr
    _ ≤ 1 * ‖a‖ := by gcongr
    _ = ‖a‖ := one_mul _

/-- Pointwise evaluation `(vectorGelfandEval hS g φ) xStar = φ (xStar ∘ g)` in `X**`. -/
private def vectorGelfandEval (hS : IsBoundedVectorFunctionSpace S A) (g : S)
    (φ : WeakDual.characterSpace ℂ A) : NormStrongDual (NormStrongDual X) :=
  LinearMap.mkContinuous
    { toFun := fun xStar ↦ φ ⟨postcompDualBounded xStar g.1,
        hS.postcompDualBounded_mem g.2 xStar⟩
      map_add' := fun x₁ x₂ ↦ by
        have hsum : (⟨postcompDualBounded (x₁ + x₂) g.1,
            hS.postcompDualBounded_mem g.2 (x₁ + x₂)⟩ : A) =
            ⟨postcompDualBounded x₁ g.1, hS.postcompDualBounded_mem g.2 x₁⟩ +
            ⟨postcompDualBounded x₂ g.1, hS.postcompDualBounded_mem g.2 x₂⟩ := by
          ext t; simp
        rw [hsum, map_add]
      map_smul' := fun c xStar ↦ by
        have hsmul : (⟨postcompDualBounded (c • xStar) g.1,
            hS.postcompDualBounded_mem g.2 (c • xStar)⟩ : A) =
            c • ⟨postcompDualBounded xStar g.1,
              hS.postcompDualBounded_mem g.2 xStar⟩ := by
          ext t; simp
        rw [hsmul, map_smul]; rfl }
    ‖g‖
    fun xStar ↦ by
      have h1 := norm_character_le_one hS φ
        ⟨postcompDualBounded xStar g.1, hS.postcompDualBounded_mem g.2 xStar⟩
      have h2 : ‖(⟨postcompDualBounded xStar g.1,
          hS.postcompDualBounded_mem g.2 xStar⟩ : A)‖ ≤ ‖xStar‖ * ‖g‖ := by
        change ‖postcompDualBounded xStar g.1‖ ≤ ‖xStar‖ * ‖g.1‖
        exact norm_postcompDualBounded_le xStar g.1
      exact h1.trans (h2.trans_eq (mul_comm _ _))

/-- The vector-valued Gelfand transform `g ↦ ĝ` mapping `g : S` into
`CompatibleContinuousMap (WeakDual.characterSpace ℂ A) (weakStarDualDualTopology X) ...`. -/
def vectorGelfandMap (hS : IsBoundedVectorFunctionSpace S A) (g : S) :
    @CompatibleContinuousMap (WeakDual.characterSpace ℂ A) (NormStrongDual (NormStrongDual X)) _
      hS.compactSpace_characterSpace _ _ (weakStarDualDualTopology X)
      (isCompatibleDualPair_weakDual (NormStrongDual X)) :=
  have : CompactSpace (WeakDual.characterSpace ℂ A) := hS.compactSpace_characterSpace
  { toFun := vectorGelfandEval hS g
    continuous_toFun := by
      rw [continuous_toWeakDual_iff]
      intro xStar
      have heval : (fun φ : WeakDual.characterSpace ℂ A ↦ vectorGelfandEval hS g φ xStar) =
          fun φ : WeakDual.characterSpace ℂ A ↦ (φ : WeakDual ℂ A)
            ⟨postcompDualBounded xStar g.1, hS.postcompDualBounded_mem g.2 xStar⟩ := rfl
      rw [heval]
      exact (WeakDual.eval_continuous _).comp continuous_subtype_val }

/-- Definitional unfolding of `vectorGelfandMap`. -/
theorem vectorGelfandMap_def (hS : IsBoundedVectorFunctionSpace S A) (g : S)
    (φ : WeakDual.characterSpace ℂ A) (xStar : NormStrongDual X) :
    vectorGelfandMap hS g φ xStar =
      φ ⟨postcompDualBounded xStar g.1, hS.postcompDualBounded_mem g.2 xStar⟩ := by
  rfl

/-- Pointwise evaluation formula for `vectorGelfandMap`. -/
@[simp, grind =]
theorem vectorGelfandMap_apply (hS : IsBoundedVectorFunctionSpace S A) (g : S)
    (φ : WeakDual.characterSpace ℂ A) (xStar : NormStrongDual X) :
    vectorGelfandMap hS g φ xStar =
      φ ⟨postcompDualBounded xStar g.1, hS.postcompDualBounded_mem g.2 xStar⟩ := by
  rfl

/-- The vector-valued Gelfand transform preserves the supremum norm: `‖ĝ‖ = ‖g‖`. -/
theorem norm_vectorGelfandMap (hS : IsBoundedVectorFunctionSpace S A) (g : S) :
    ‖vectorGelfandMap hS g‖ = ‖g‖ := by
  have : CompactSpace (WeakDual.characterSpace ℂ A) := hS.compactSpace_characterSpace
  refine le_antisymm ?_ ?_
  · refine (CompatibleContinuousMap.norm_le_iff (norm_nonneg g)).mpr fun φ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun xStar ↦ ?_
    have h1 := norm_character_le_one hS φ
      ⟨postcompDualBounded xStar g.1, hS.postcompDualBounded_mem g.2 xStar⟩
    have h2 : ‖(⟨postcompDualBounded xStar g.1,
        hS.postcompDualBounded_mem g.2 xStar⟩ : A)‖ ≤ ‖xStar‖ * ‖g‖ := by
      change ‖postcompDualBounded xStar g.1‖ ≤ ‖xStar‖ * ‖g.1‖
      exact norm_postcompDualBounded_le xStar g.1
    exact h1.trans (h2.trans_eq (mul_comm _ _))
  · change ‖g.1‖ ≤ ‖vectorGelfandMap hS g‖
    refine (g.1.norm_le (norm_nonneg _)).mpr fun t ↦ ?_
    by_cases ht : g.1 t = 0
    · simp [ht, norm_nonneg]
    · obtain ⟨xStar, hxStar_norm, hxStar_val⟩ :=
        exists_dual_vector ℂ (g.1 t) (norm_ne_zero_iff.mpr ht)
      let φt := FunctionAlgebra.evalCharacter A t
      have hval : ‖vectorGelfandMap hS g φt xStar‖ = ‖g.1 t‖ := by
        rw [vectorGelfandMap_apply, FunctionAlgebra.evalCharacter_apply,
          postcompDualBounded_apply, hxStar_val, RCLike.norm_ofReal, abs_norm]
      calc
        ‖g.1 t‖ = ‖vectorGelfandMap hS g φt xStar‖ := hval.symm
        _ ≤ ‖vectorGelfandMap hS g φt‖ * ‖xStar‖ := (vectorGelfandMap hS g φt).le_opNorm xStar
        _ = ‖vectorGelfandMap hS g φt‖ := by rw [hxStar_norm, mul_one]
        _ ≤ ‖vectorGelfandMap hS g‖ := (vectorGelfandMap hS g).norm_apply_le_norm φt

/-- The vector-valued Gelfand transform as a `ℂ`-linear isometry from `S` into
`C(WeakDual.characterSpace ℂ A, (X**, w*))`. -/
def vectorGelfandIsometry (hS : IsBoundedVectorFunctionSpace S A) :
    S →ₗᵢ[ℂ]
      @CompatibleContinuousMap (WeakDual.characterSpace ℂ A) (NormStrongDual (NormStrongDual X)) _
        hS.compactSpace_characterSpace _ _ (weakStarDualDualTopology X)
        (isCompatibleDualPair_weakDual (NormStrongDual X)) where
  toFun := vectorGelfandMap hS
  map_add' g₁ g₂ := by
    have : CompactSpace (WeakDual.characterSpace ℂ A) := hS.compactSpace_characterSpace
    ext φ xStar
    simp only [CompatibleContinuousMap.add_apply, vectorGelfandMap_apply, add_apply]
    have hsum : (⟨postcompDualBounded xStar (g₁ + g₂).1,
        hS.postcompDualBounded_mem (g₁ + g₂).2 xStar⟩ : A) =
        ⟨postcompDualBounded xStar g₁.1, hS.postcompDualBounded_mem g₁.2 xStar⟩ +
        ⟨postcompDualBounded xStar g₂.1, hS.postcompDualBounded_mem g₂.2 xStar⟩ := by
      ext t; simp
    rw [hsum, map_add]
  map_smul' c g := by
    have : CompactSpace (WeakDual.characterSpace ℂ A) := hS.compactSpace_characterSpace
    ext φ xStar
    simp only [CompatibleContinuousMap.smul_apply, vectorGelfandMap_apply,
      smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsmul : (⟨postcompDualBounded xStar (c • g).1,
        hS.postcompDualBounded_mem (c • g).2 xStar⟩ : A) =
        c • ⟨postcompDualBounded xStar g.1, hS.postcompDualBounded_mem g.2 xStar⟩ := by
      ext t; simp
    rw [hsmul, map_smul, smul_eq_mul]
  norm_map' := norm_vectorGelfandMap hS

/-- Pointwise evaluation formula for `vectorGelfandIsometry`. -/
@[simp, grind =]
theorem vectorGelfandIsometry_apply (hS : IsBoundedVectorFunctionSpace S A) (g : S)
    (φ : WeakDual.characterSpace ℂ A) (xStar : NormStrongDual X) :
    vectorGelfandIsometry hS g φ xStar =
      φ ⟨postcompDualBounded xStar g.1, hS.postcompDualBounded_mem g.2 xStar⟩ := by
  rfl

/-- The range submodule `gelfandRangeSubmodule hS ≤ C(M_A, (X**, w*))` of the vector-valued
Gelfand transform. -/
def gelfandRangeSubmodule (hS : IsBoundedVectorFunctionSpace S A) :
    Submodule ℂ
      (@CompatibleContinuousMap (WeakDual.characterSpace ℂ A)
        (NormStrongDual (NormStrongDual X)) _ hS.compactSpace_characterSpace _ _
        (weakStarDualDualTopology X) (isCompatibleDualPair_weakDual (NormStrongDual X))) :=
  (vectorGelfandIsometry hS).toLinearMap.range

/-- Definitional unfolding of `gelfandRangeSubmodule`. -/
theorem gelfandRangeSubmodule_def (hS : IsBoundedVectorFunctionSpace S A) :
    gelfandRangeSubmodule hS = (vectorGelfandIsometry hS).toLinearMap.range := by rfl

/-- Membership characterization for `gelfandRangeSubmodule`. -/
@[simp, grind =]
theorem mem_gelfandRangeSubmodule_iff (hS : IsBoundedVectorFunctionSpace S A)
    (gh : @CompatibleContinuousMap (WeakDual.characterSpace ℂ A)
      (NormStrongDual (NormStrongDual X)) _ hS.compactSpace_characterSpace _ _
      (weakStarDualDualTopology X) (isCompatibleDualPair_weakDual (NormStrongDual X))) :
    gh ∈ gelfandRangeSubmodule hS ↔ ∃ g : S, vectorGelfandIsometry hS g = gh :=
  Iff.rfl

/-- Linear isometric equivalence `S ≃ₗᵢ[ℂ] gelfandRangeSubmodule hS` onto the Gelfand range. -/
def vectorGelfandEquiv (hS : IsBoundedVectorFunctionSpace S A) :
    S ≃ₗᵢ[ℂ] gelfandRangeSubmodule hS :=
  have : CompactSpace (WeakDual.characterSpace ℂ A) := hS.compactSpace_characterSpace
  { LinearEquiv.ofInjective (vectorGelfandIsometry hS).toLinearMap
      (vectorGelfandIsometry hS).injective with
    norm_map' := fun g ↦ (vectorGelfandIsometry hS).norm_map g }

/-- Application formula for `vectorGelfandEquiv`. -/
@[simp, grind =]
theorem vectorGelfandEquiv_apply (hS : IsBoundedVectorFunctionSpace S A) (g : S) :
    (vectorGelfandEquiv hS g).1 = vectorGelfandIsometry hS g := by rfl

/-- When `X` is complete, `gelfandRangeSubmodule hS` is norm-closed in `C(M_A, (X**, w*))`. -/
theorem isClosed_gelfandRangeSubmodule [CompleteSpace X] (hS : IsBoundedVectorFunctionSpace S A) :
    IsClosed (gelfandRangeSubmodule hS :
      Set (@CompatibleContinuousMap (WeakDual.characterSpace ℂ A)
        (NormStrongDual (NormStrongDual X)) _ hS.compactSpace_characterSpace _ _
        (weakStarDualDualTopology X) (isCompatibleDualPair_weakDual (NormStrongDual X)))) := by
  have : CompactSpace (WeakDual.characterSpace ℂ A) := hS.compactSpace_characterSpace
  have : CompleteSpace S := hS.completeSpace
  have hrange : (gelfandRangeSubmodule hS : Set _) = Set.range (vectorGelfandIsometry hS) := rfl
  rw [hrange]
  exact (vectorGelfandIsometry hS).isometry.isClosedEmbedding.isClosed_range

end GelfandTransform

/-! ### Base Algebra, Module Action, and Main Gelfand Theorem -/

section MainTheorem

variable {Ω : Type u} {X : Type v} [TopologicalSpace Ω] [NormedAddCommGroup X] [NormedSpace ℂ X]
  {S : Submodule ℂ (Ω →ᵇ X)} {A : Subalgebra ℂ (Ω →ᵇ ℂ)}

private lemma gelfandTransform_eval (f : A) (φ : WeakDual.characterSpace ℂ A) :
    WeakDual.gelfandTransform ℂ A f φ = φ f := rfl

/-- The base algebra generated by `gelfandRangeSubmodule hS` coincides with
`FunctionAlgebra.gelfandRange A`. -/
theorem baseAlgebraSet_gelfandRangeSubmodule (hS : IsBoundedVectorFunctionSpace S A) :
    @baseAlgebraSet (WeakDual.characterSpace ℂ A) (NormStrongDual (NormStrongDual X)) _
      hS.compactSpace_characterSpace _ _ (weakStarDualDualTopology X)
      (isCompatibleDualPair_weakDual (NormStrongDual X)) (gelfandRangeSubmodule hS) =
      (FunctionAlgebra.gelfandRange A : Set C(WeakDual.characterSpace ℂ A, ℂ)) := by
  have : CompactSpace (WeakDual.characterSpace ℂ A) := hS.compactSpace_characterSpace
  ext ψ
  simp only [SetLike.mem_coe, mem_baseAlgebraSet_iff, mem_gelfandRangeSubmodule_iff,
    FunctionAlgebra.mem_gelfandRange_iff]
  constructor
  · rintro ⟨gh, ⟨g, rfl⟩, yStar, rfl⟩
    obtain ⟨xStar, hxStar, _⟩ := mem_compatibleDual_weakStar_iff yStar
    refine ⟨⟨postcompDualBounded xStar g.1, hS.postcompDualBounded_mem g.2 xStar⟩, ?_⟩
    ext φ
    rw [gelfandTransform_eval, CompatibleContinuousMap.postcompDual_apply,
      hxStar (vectorGelfandIsometry hS g φ), vectorGelfandIsometry_apply]
  · rintro ⟨f, rfl⟩
    have hf_base : (f : Ω →ᵇ ℂ) ∈ baseBoundedAlgebraSet S := by
      rw [← hS.baseAlgebra]
      exact f.2
    rw [mem_baseBoundedAlgebraSet_iff] at hf_base
    obtain ⟨g, hgS, xStar, hgf⟩ := hf_base
    refine ⟨vectorGelfandIsometry hS ⟨g, hgS⟩, ⟨⟨g, hgS⟩, rfl⟩,
      evalStrongDualToWeakStar xStar, ?_⟩
    ext φ
    rw [CompatibleContinuousMap.postcompDual_apply, evalStrongDualToWeakStar_apply,
      vectorGelfandIsometry_apply, gelfandTransform_eval]
    congr 1
    exact Subtype.ext hgf

/-- The base algebra `FunctionAlgebra.gelfandRange A` of the Gelfand representation is a uniform
algebra on `WeakDual.characterSpace ℂ A`. -/
theorem isUniformAlgebra_base_gelfandRangeSubmodule (hS : IsBoundedVectorFunctionSpace S A) :
    @FunctionAlgebra.IsUniformAlgebra (WeakDual.characterSpace ℂ A) _
      hS.compactSpace_characterSpace (FunctionAlgebra.gelfandRange A) := by
  have : CompleteSpace A := hS.isFunctionAlgebra.completeSpace
  exact FunctionAlgebra.isUniformAlgebra_gelfandRange A

/-- The Gelfand range `gelfandRangeSubmodule hS` is closed under pointwise multiplication by
elements of `FunctionAlgebra.gelfandRange A`. -/
theorem smul_mem_gelfandRangeSubmodule (hS : IsBoundedVectorFunctionSpace S A)
    {ψ : C(WeakDual.characterSpace ℂ A, ℂ)} (hψ : ψ ∈ FunctionAlgebra.gelfandRange A)
    {gh : @CompatibleContinuousMap (WeakDual.characterSpace ℂ A)
      (NormStrongDual (NormStrongDual X)) _ hS.compactSpace_characterSpace _ _
      (weakStarDualDualTopology X) (isCompatibleDualPair_weakDual (NormStrongDual X))}
    (hgh : gh ∈ gelfandRangeSubmodule hS) :
    @CompatibleContinuousMap.pointwiseSMul (WeakDual.characterSpace ℂ A)
      (NormStrongDual (NormStrongDual X)) _ hS.compactSpace_characterSpace _ _
      (weakStarDualDualTopology X) (isCompatibleDualPair_weakDual (NormStrongDual X)) ψ gh ∈
      gelfandRangeSubmodule hS := by
  have : CompactSpace (WeakDual.characterSpace ℂ A) := hS.compactSpace_characterSpace
  obtain ⟨f, rfl⟩ := (FunctionAlgebra.mem_gelfandRange_iff A _).mp hψ
  obtain ⟨g, rfl⟩ := (mem_gelfandRangeSubmodule_iff hS _).mp hgh
  refine (mem_gelfandRangeSubmodule_iff hS _).mpr
    ⟨⟨pointwiseSMulBounded f.1 g.1, hS.smul_mem f.2 g.2⟩, ?_⟩
  ext φ xStar
  rw [vectorGelfandIsometry_apply, CompatibleContinuousMap.pointwiseSMul_apply,
    smul_apply, vectorGelfandIsometry_apply, gelfandTransform_eval]
  have hprod : (⟨postcompDualBounded xStar (pointwiseSMulBounded f.1 g.1),
      hS.postcompDualBounded_mem (hS.smul_mem f.2 g.2) xStar⟩ : A) =
      f * ⟨postcompDualBounded xStar g.1, hS.postcompDualBounded_mem g.2 xStar⟩ := by
    ext t
    simp [map_smul, smul_eq_mul]
  rw [hprod, map_mul, smul_eq_mul]

/-- The Gelfand range `gelfandRangeSubmodule hS` is an `(X**, w*)`-valued function space over
the uniform algebra `FunctionAlgebra.gelfandRange A` on `WeakDual.characterSpace ℂ A`. -/
theorem isVectorFunctionSpace_gelfandRange [CompleteSpace X]
    (hS : IsBoundedVectorFunctionSpace S A) :
    @IsVectorFunctionSpace (WeakDual.characterSpace ℂ A) (NormStrongDual (NormStrongDual X)) _
      hS.compactSpace_characterSpace _ _ (weakStarDualDualTopology X)
      (isCompatibleDualPair_weakDual (NormStrongDual X)) (gelfandRangeSubmodule hS)
      (FunctionAlgebra.gelfandRange A) := by
  have : CompactSpace (WeakDual.characterSpace ℂ A) := hS.compactSpace_characterSpace
  exact (isVectorFunctionSpace_iff _ _).mpr
    ⟨isClosed_gelfandRangeSubmodule hS,
      isUniformAlgebra_base_gelfandRangeSubmodule hS,
      (baseAlgebraSet_gelfandRangeSubmodule hS).symm,
      fun _ hψ _ hgh ↦ smul_mem_gelfandRangeSubmodule hS hψ hgh⟩

/-- Whenever `A` is infinite-dimensional, `FunctionAlgebra.gelfandRange A` is also
infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_gelfandRange (_ : IsBoundedVectorFunctionSpace S A)
    (hinf : ¬ FiniteDimensional ℂ A) :
    ¬ FiniteDimensional ℂ (FunctionAlgebra.gelfandRange A) :=
  FunctionAlgebra.infiniteDimensional_gelfandRange A hinf

end MainTheorem

/-! ### Diameter-Two Property for Bounded Vector-Valued Function Spaces -/

section DiameterTwo

private def restrictScalarsLIE {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) :
    RestrictScalars ℝ ℂ E ≃ₗᵢ[ℝ] RestrictScalars ℝ ℂ F where
  toFun x := (RestrictScalars.addEquiv ℝ ℂ F).symm (e (RestrictScalars.addEquiv ℝ ℂ E x))
  invFun y := (RestrictScalars.addEquiv ℝ ℂ E).symm (e.symm (RestrictScalars.addEquiv ℝ ℂ F y))
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by simp
  map_smul' r x := by
    change (RestrictScalars.addEquiv ℝ ℂ F).symm
      (e ((r : ℂ) • (RestrictScalars.addEquiv ℝ ℂ E x))) = _
    rw [e.map_smul]
    rfl
  norm_map' x := e.norm_map _

/-- Every bounded $X$-valued function space $S \subseteq C_b(\Omega, X)$ over an
infinite-dimensional function algebra $A \subseteq C_b(\Omega, \mathbb{C})$ satisfies the
diameter-two property (`NormedSpace.HasD2P`) when $X$ is complete. -/
theorem isBoundedVectorFunctionSpace_hasD2P {Ω : Type u} {X : Type v} [TopologicalSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {S : Submodule ℂ (Ω →ᵇ X)}
    {A : Subalgebra ℂ (Ω →ᵇ ℂ)} (hS : IsBoundedVectorFunctionSpace S A)
    (hinf : ¬ FiniteDimensional ℂ A) :
    NormedSpace.HasD2P (RestrictScalars ℝ ℂ S) := by
  have : CompactSpace (WeakDual.characterSpace ℂ A) := hS.compactSpace_characterSpace
  exact (PaperLib.LinearIsometryEquiv.hasD2P_iff
    (restrictScalarsLIE (vectorGelfandEquiv hS))).mpr
    (isVectorFunctionSpace_hasD2P (isVectorFunctionSpace_gelfandRange hS)
      (not_finiteDimensional_gelfandRange hS hinf))

/-- For nontrivial complex normed spaces $X$ and $Y$ with $Y$ complete, the space $C_b(B_X, Y)$
of bounded continuous $Y$-valued functions on the closed unit ball satisfies the diameter-two
property (`NormedSpace.HasD2P`). -/
theorem closedUnitBallContinuous_vector_hasD2P {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [Nontrivial Y] :
    NormedSpace.HasD2P (RestrictScalars ℝ ℂ (Metric.closedBall (0 : X) 1 →ᵇ Y)) := by
  let eTop : (⊤ : Submodule ℂ (Metric.closedBall (0 : X) 1 →ᵇ Y)) ≃ₗᵢ[ℂ]
      (Metric.closedBall (0 : X) 1 →ᵇ Y) :=
    { (Submodule.topEquiv :
        (⊤ : Submodule ℂ (Metric.closedBall (0 : X) 1 →ᵇ Y)) ≃ₗ[ℂ] _) with
      norm_map' := fun _ ↦ rfl }
  exact (PaperLib.LinearIsometryEquiv.hasD2P_iff (restrictScalarsLIE eTop)).mp
    (isBoundedVectorFunctionSpace_hasD2P
      (isBoundedVectorFunctionSpace_closedUnitBallContinuous X Y)
      (not_finiteDimensional_top_closedUnitBallContinuous X))

/-- For nontrivial complex normed spaces $X$ and $Y$ with $Y$ complete, the ball space
$A_b(B_X, Y)$ (`closedUnitBallHolomorphic X Y`) satisfies the diameter-two property
(`NormedSpace.HasD2P`). -/
theorem closedUnitBallHolomorphic_vector_hasD2P {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [Nontrivial Y] :
    NormedSpace.HasD2P (RestrictScalars ℝ ℂ (closedUnitBallHolomorphic X Y)) :=
  isBoundedVectorFunctionSpace_hasD2P
    (isBoundedVectorFunctionSpace_closedUnitBallHolomorphic X Y)
    (not_finiteDimensional_closedUnitBallHolomorphicAlg X)

/-- For nontrivial complex normed spaces $X$ and $Y$ with $Y$ complete, the uniform ball space
$A_u(B_X, Y)$ (`closedUnitBallHolomorphicUnif X Y`) satisfies the diameter-two property
(`NormedSpace.HasD2P`). -/
theorem closedUnitBallHolomorphicUnif_vector_hasD2P {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [Nontrivial Y] :
    NormedSpace.HasD2P (RestrictScalars ℝ ℂ (closedUnitBallHolomorphicUnif X Y)) :=
  isBoundedVectorFunctionSpace_hasD2P
    (isBoundedVectorFunctionSpace_closedUnitBallHolomorphicUnif X Y)
    (not_finiteDimensional_closedUnitBallHolomorphicUnifAlg X)

end DiameterTwo

end Papers.arxiv_2103_04012

end
