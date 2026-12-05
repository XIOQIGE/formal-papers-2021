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

public import PaperLib.Analysis.BanachAlgebra.UniformAlgebra
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded
public import TauCeti.Topology.ContinuousMap.Bounded.UniformContinuous

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Bounded Vector-Valued Function Spaces and Ball Algebras

We formalize bounded vector-valued function spaces `A(Ω, X)` over a complex function algebra `A`
on a topological space `Ω`, together with the scalar and vector-valued function spaces
`C_b(B_X, Y)`, `A_b(B_X, Y)`, and `A_u(B_X, Y)` on the closed unit ball `B_X` of a complex
normed space `X`.

## Main declarations

* `Papers.arxiv_2103_04012.pointwiseSMulBounded`,
  `Papers.arxiv_2103_04012.postcompDualBounded`,
  `Papers.arxiv_2103_04012.baseBoundedAlgebraSet`,
  `Papers.arxiv_2103_04012.IsBoundedVectorFunctionSpace`: bounded vector-valued function spaces
  over function algebras on `Ω`.
* `Papers.arxiv_2103_04012.openBallSet`,
  `Papers.arxiv_2103_04012.restrictToOpenBallCLM`,
  `Papers.arxiv_2103_04012.closedUnitBallContinuous`,
  `Papers.arxiv_2103_04012.closedUnitBallHolomorphic`,
  `Papers.arxiv_2103_04012.closedUnitBallHolomorphicAlg`,
  `Papers.arxiv_2103_04012.closedUnitBallHolomorphicUnif`,
  `Papers.arxiv_2103_04012.closedUnitBallHolomorphicUnifAlg`: the closed unit ball algebras and
  vector-valued spaces `C_b`, `A_b`, and `A_u`, together with point separation, infinite
  dimensionality, and `IsBoundedVectorFunctionSpace` verifications.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_04012

open Filter Metric Set Topology
open scoped BoundedContinuousFunction

/-! ### Bounded Vector-Valued Function Spaces over Function Algebras -/

section BoundedVectorFunctionSpaces

/-- Pointwise scalar product `t ↦ φ t • f t` of a scalar bounded continuous function `φ : Ω →ᵇ ℂ`
and a vector-valued bounded continuous function `f : Ω →ᵇ X`. -/
def pointwiseSMulBounded {Ω X : Type*} [TopologicalSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (φ : Ω →ᵇ ℂ) (f : Ω →ᵇ X) : Ω →ᵇ X :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ φ t • f t)
    (φ.continuous.smul f.continuous)
    (‖φ‖ * ‖f‖)
    fun t ↦ by
      rw [norm_smul]
      exact mul_le_mul (φ.norm_coe_le_norm t) (f.norm_coe_le_norm t)
        (norm_nonneg _) (norm_nonneg φ)

/-- Unapplied characterization of `pointwiseSMulBounded`. -/
theorem pointwiseSMulBounded_def {Ω X : Type*} [TopologicalSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (φ : Ω →ᵇ ℂ) (f : Ω →ᵇ X) :
    ⇑(pointwiseSMulBounded φ f) = fun t ↦ φ t • f t := by rfl

/-- Pointwise evaluation of `pointwiseSMulBounded`. -/
@[simp, grind =]
theorem pointwiseSMulBounded_apply {Ω X : Type*} [TopologicalSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (φ : Ω →ᵇ ℂ) (f : Ω →ᵇ X) (t : Ω) :
    pointwiseSMulBounded φ f t = φ t • f t := by rfl

/-- Supremum-norm bound `‖pointwiseSMulBounded φ f‖ ≤ ‖φ‖ * ‖f‖`. -/
theorem norm_pointwiseSMulBounded_le {Ω X : Type*} [TopologicalSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (φ : Ω →ᵇ ℂ) (f : Ω →ᵇ X) :
    ‖pointwiseSMulBounded φ f‖ ≤ ‖φ‖ * ‖f‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (mul_nonneg (norm_nonneg φ) (norm_nonneg f)) _

/-- Pointwise scalar product preserves uniform continuity on any uniform space. -/
theorem uniformContinuous_pointwiseSMulBounded {Ω X : Type*} [UniformSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℂ X] {φ : Ω →ᵇ ℂ} {f : Ω →ᵇ X}
    (hφ : UniformContinuous φ) (hf : UniformContinuous f) :
    UniformContinuous (pointwiseSMulBounded φ f) := by
  let K : NNReal := ⟨‖φ‖ + ‖f‖, add_nonneg (norm_nonneg φ) (norm_nonneg f)⟩
  let S : Set (ℂ × X) := Metric.closedBall (0 : ℂ) ‖φ‖ ×ˢ Metric.closedBall (0 : X) ‖f‖
  have hLip : LipschitzOnWith K (fun p : ℂ × X ↦ p.1 • p.2) S := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    rw [dist_eq_norm, show p.1 • p.2 - q.1 • q.2 = p.1 • (p.2 - q.2) + (p.1 - q.1) • q.2 by
      simp [smul_sub, sub_smul]]
    have hp1 : ‖p.1‖ ≤ ‖φ‖ := mem_closedBall_zero_iff.mp hp.1
    have hq2 : ‖q.2‖ ≤ ‖f‖ := mem_closedBall_zero_iff.mp hq.2
    calc
      ‖p.1 • (p.2 - q.2) + (p.1 - q.1) • q.2‖
          ≤ ‖p.1 • (p.2 - q.2)‖ + ‖(p.1 - q.1) • q.2‖ := norm_add_le _ _
      _ = ‖p.1‖ * dist p.2 q.2 + dist p.1 q.1 * ‖q.2‖ := by
          simp [norm_smul, dist_eq_norm]
      _ ≤ ‖φ‖ * dist p q + dist p q * ‖f‖ := add_le_add
          (mul_le_mul hp1 le_sup_right dist_nonneg (norm_nonneg φ))
          (mul_le_mul le_sup_left hq2 (norm_nonneg _) dist_nonneg)
      _ = K * dist p q := by change _ = (‖φ‖ + ‖f‖) * dist p q; ring
  exact uniformContinuousOn_univ.mp <|
    hLip.uniformContinuousOn.comp (uniformContinuousOn_univ.mpr (hφ.prodMk hf)) fun t _ ↦
      ⟨mem_closedBall_zero_iff.mpr (φ.norm_coe_le_norm t),
        mem_closedBall_zero_iff.mpr (f.norm_coe_le_norm t)⟩

/-- Postcomposition `t ↦ xStar (f t)` of a bounded continuous map `f : Ω →ᵇ X` with a bounded
linear functional `xStar : StrongDual ℂ X`. -/
def postcompDualBounded {Ω X : Type*} [TopologicalSpace Ω] [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] (xStar : StrongDual ℂ X) (f : Ω →ᵇ X) : Ω →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ xStar (f t))
    (xStar.continuous.comp f.continuous)
    (‖xStar‖ * ‖f‖)
    fun t ↦ (xStar.le_opNorm (f t)).trans
      (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (norm_nonneg xStar))

/-- Unapplied characterization of `postcompDualBounded`. -/
theorem postcompDualBounded_def {Ω X : Type*} [TopologicalSpace Ω] [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] (xStar : StrongDual ℂ X) (f : Ω →ᵇ X) :
    ⇑(postcompDualBounded xStar f) = fun t ↦ xStar (f t) := by rfl

/-- Pointwise evaluation of `postcompDualBounded`. -/
@[simp, grind =]
theorem postcompDualBounded_apply {Ω X : Type*} [TopologicalSpace Ω] [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] (xStar : StrongDual ℂ X) (f : Ω →ᵇ X) (t : Ω) :
    postcompDualBounded xStar f t = xStar (f t) := by rfl

/-- Supremum-norm bound `‖postcompDualBounded xStar f‖ ≤ ‖xStar‖ * ‖f‖`. -/
theorem norm_postcompDualBounded_le {Ω X : Type*} [TopologicalSpace Ω] [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] (xStar : StrongDual ℂ X) (f : Ω →ᵇ X) :
    ‖postcompDualBounded xStar f‖ ≤ ‖xStar‖ * ‖f‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (mul_nonneg (norm_nonneg xStar) (norm_nonneg f)) _

/-- Postcomposition with a bounded linear functional preserves uniform continuity. -/
theorem uniformContinuous_postcompDualBounded {Ω X : Type*} [UniformSpace Ω]
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] (xStar : StrongDual ℂ X) {f : Ω →ᵇ X}
    (hf : UniformContinuous f) : UniformContinuous (postcompDualBounded xStar f) :=
  xStar.uniformContinuous.comp hf

/-- The base scalar function set `{ xStar ∘ f | f ∈ S, xStar ∈ X* }` generated by a subspace
`S : Submodule ℂ (Ω →ᵇ X)`. -/
def baseBoundedAlgebraSet {Ω X : Type*} [TopologicalSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (S : Submodule ℂ (Ω →ᵇ X)) : Set (Ω →ᵇ ℂ) :=
  { φ : Ω →ᵇ ℂ | ∃ f ∈ S, ∃ xStar : StrongDual ℂ X, postcompDualBounded xStar f = φ }

/-- Definitional unfolding of `baseBoundedAlgebraSet`. -/
theorem baseBoundedAlgebraSet_def {Ω X : Type*} [TopologicalSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (S : Submodule ℂ (Ω →ᵇ X)) :
    baseBoundedAlgebraSet S =
      { φ : Ω →ᵇ ℂ | ∃ f ∈ S, ∃ xStar : StrongDual ℂ X, postcompDualBounded xStar f = φ } := by
  rfl

/-- Membership characterization for `baseBoundedAlgebraSet`. -/
@[simp, grind =]
theorem mem_baseBoundedAlgebraSet_iff {Ω X : Type*} [TopologicalSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (S : Submodule ℂ (Ω →ᵇ X)) (φ : Ω →ᵇ ℂ) :
    φ ∈ baseBoundedAlgebraSet S ↔
      ∃ f ∈ S, ∃ xStar : StrongDual ℂ X, postcompDualBounded xStar f = φ :=
  Iff.rfl

/-- A closed `ℂ`-subspace `S ≤ Ω →ᵇ X` is a bounded `X`-valued function space over a function
algebra `A ≤ Ω →ᵇ ℂ` if `A` is a function algebra equal to `{ xStar ∘ f | f ∈ S, xStar ∈ X* }`
and `S` is closed under pointwise multiplication by elements of `A`. -/
def IsBoundedVectorFunctionSpace {Ω X : Type*} [TopologicalSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (S : Submodule ℂ (Ω →ᵇ X)) (A : Subalgebra ℂ (Ω →ᵇ ℂ)) : Prop :=
  IsClosed (S : Set (Ω →ᵇ X)) ∧ FunctionAlgebra.IsFunctionAlgebra A ∧
    (A : Set (Ω →ᵇ ℂ)) = baseBoundedAlgebraSet S ∧
    ∀ φ ∈ A, ∀ f ∈ S, pointwiseSMulBounded φ f ∈ S

/-- Definitional unfolding of `IsBoundedVectorFunctionSpace`. -/
theorem isBoundedVectorFunctionSpace_def {Ω X : Type*} [TopologicalSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (S : Submodule ℂ (Ω →ᵇ X))
    (A : Subalgebra ℂ (Ω →ᵇ ℂ)) :
    IsBoundedVectorFunctionSpace S A =
      (IsClosed (S : Set (Ω →ᵇ X)) ∧ FunctionAlgebra.IsFunctionAlgebra A ∧
        (A : Set (Ω →ᵇ ℂ)) = baseBoundedAlgebraSet S ∧
        ∀ φ ∈ A, ∀ f ∈ S, pointwiseSMulBounded φ f ∈ S) := by rfl

/-- Characterization of `IsBoundedVectorFunctionSpace`. -/
@[simp, grind =]
theorem isBoundedVectorFunctionSpace_iff {Ω X : Type*} [TopologicalSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (S : Submodule ℂ (Ω →ᵇ X))
    (A : Subalgebra ℂ (Ω →ᵇ ℂ)) :
    IsBoundedVectorFunctionSpace S A ↔
      IsClosed (S : Set (Ω →ᵇ X)) ∧ FunctionAlgebra.IsFunctionAlgebra A ∧
        (A : Set (Ω →ᵇ ℂ)) = baseBoundedAlgebraSet S ∧
        ∀ φ ∈ A, ∀ f ∈ S, pointwiseSMulBounded φ f ∈ S :=
  Iff.rfl

namespace IsBoundedVectorFunctionSpace

variable {Ω X : Type*} [TopologicalSpace Ω] [NormedAddCommGroup X] [NormedSpace ℂ X]
  {S : Submodule ℂ (Ω →ᵇ X)} {A : Subalgebra ℂ (Ω →ᵇ ℂ)}

/-- A bounded vector-valued function space is norm-closed in `Ω →ᵇ X`. -/
theorem isClosed (hS : IsBoundedVectorFunctionSpace S A) : IsClosed (S : Set (Ω →ᵇ X)) :=
  hS.1

/-- The base algebra of a bounded vector-valued function space is a function algebra. -/
theorem isFunctionAlgebra (hS : IsBoundedVectorFunctionSpace S A) :
    FunctionAlgebra.IsFunctionAlgebra A :=
  hS.2.1

/-- The base algebra equals `baseBoundedAlgebraSet S`. -/
theorem baseAlgebra (hS : IsBoundedVectorFunctionSpace S A) :
    (A : Set (Ω →ᵇ ℂ)) = baseBoundedAlgebraSet S :=
  hS.2.2.1

/-- A bounded vector-valued function space is closed under pointwise multiplication by `A`. -/
theorem smul_mem (hS : IsBoundedVectorFunctionSpace S A) {φ : Ω →ᵇ ℂ} (hφ : φ ∈ A)
    {f : Ω →ᵇ X} (hf : f ∈ S) : pointwiseSMulBounded φ f ∈ S :=
  hS.2.2.2 φ hφ f hf

/-- Any bounded vector-valued function space with Banach target `X` is complete. -/
theorem completeSpace [CompleteSpace X] (hS : IsBoundedVectorFunctionSpace S A) :
    CompleteSpace S :=
  hS.isClosed.completeSpace_coe

/-- The base domain `Ω` of a bounded vector-valued function space is Hausdorff. -/
theorem t2Space (hS : IsBoundedVectorFunctionSpace S A) : T2Space Ω := by
  refine T2Space.mk fun x y hxy ↦ ?_
  obtain ⟨φ, _, hne⟩ := hS.isFunctionAlgebra.separatesPoints x y hxy
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  exact ⟨φ ⁻¹' U, φ ⁻¹' V, φ.continuous.isOpen_preimage U hU,
    φ.continuous.isOpen_preimage V hV, hxU, hyV, hUV.preimage φ⟩

end IsBoundedVectorFunctionSpace

end BoundedVectorFunctionSpaces

/-! ### Closed Unit Ball Algebras and Vector Function Spaces -/

section ClosedUnitBall

/-- The open unit ball of a normed additive commutative group `X`, packaged as `Opens X`. -/
def openBallSet (X : Type*) [NormedAddCommGroup X] : TopologicalSpace.Opens X :=
  ⟨Metric.ball (0 : X) 1, Metric.isOpen_ball⟩

/-- Definitional unfolding of `openBallSet`. -/
theorem openBallSet_def (X : Type*) [NormedAddCommGroup X] :
    (openBallSet X : Set X) = Metric.ball (0 : X) 1 := by rfl

/-- Membership characterization for `openBallSet`. -/
@[simp, grind =]
theorem mem_openBallSet_iff {X : Type*} [NormedAddCommGroup X] (x : X) :
    x ∈ openBallSet X ↔ ‖x‖ < 1 :=
  mem_ball_zero_iff

/-- Continuous linear restriction map from bounded continuous functions on the closed unit ball
`Metric.closedBall (0 : X) 1` to bounded continuous functions on the open unit ball
`openBallSet X`. -/
def restrictToOpenBallCLM (X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] :
    (Metric.closedBall (0 : X) 1 →ᵇ Y) →L[ℂ] (openBallSet X →ᵇ Y) :=
  BoundedContinuousFunction.compContinuousCLM Y ℂ
    ⟨fun z ↦ ⟨z.1, mem_closedBall_zero_iff.mpr ((mem_openBallSet_iff z.1).mp z.2).le⟩,
      continuous_subtype_val.subtype_mk _⟩

/-- Pointwise evaluation of `restrictToOpenBallCLM`. -/
@[simp, grind =]
theorem restrictToOpenBallCLM_apply {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (f : Metric.closedBall (0 : X) 1 →ᵇ Y) (z : openBallSet X) :
    restrictToOpenBallCLM X Y f z =
      f ⟨z.1, mem_closedBall_zero_iff.mpr ((mem_openBallSet_iff z.1).mp z.2).le⟩ := by rfl

/-- Restriction to the open unit ball does not increase the supremum norm. -/
theorem norm_restrictToOpenBallCLM_apply_le {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (f : Metric.closedBall (0 : X) 1 →ᵇ Y) :
    ‖restrictToOpenBallCLM X Y f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_compContinuous_le f _

/-- The space `C_b(B_X, Y)` of bounded continuous `Y`-valued functions on the closed unit ball
of `X`. -/
abbrev closedUnitBallContinuous (X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y] :
    Type _ :=
  Metric.closedBall (0 : X) 1 →ᵇ Y

/-- The subspace `A_b(B_X, Y)` of bounded continuous functions on `Metric.closedBall (0 : X) 1`
that are holomorphic on the open unit ball `openBallSet X`. -/
def closedUnitBallHolomorphic (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] :
    Submodule ℂ (Metric.closedBall (0 : X) 1 →ᵇ Y) :=
  (TauCeti.boundedHolomorphicFunctions Y (openBallSet X)).comap
    (restrictToOpenBallCLM X Y).toLinearMap

/-- Definitional unfolding of `closedUnitBallHolomorphic`. -/
theorem closedUnitBallHolomorphic_def (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] :
    closedUnitBallHolomorphic X Y =
      (TauCeti.boundedHolomorphicFunctions Y (openBallSet X)).comap
        (restrictToOpenBallCLM X Y).toLinearMap := by rfl

/-- Membership characterization for `closedUnitBallHolomorphic`. -/
@[simp, grind =]
theorem mem_closedUnitBallHolomorphic_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (f : Metric.closedBall (0 : X) 1 →ᵇ Y) :
    f ∈ closedUnitBallHolomorphic X Y ↔
      restrictToOpenBallCLM X Y f ∈ TauCeti.boundedHolomorphicFunctions Y (openBallSet X) :=
  Iff.rfl

/-- Characterization of `closedUnitBallHolomorphic` via ambient `DifferentiableOn`. -/
theorem mem_closedUnitBallHolomorphic_iff_differentiableOn {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : Metric.closedBall (0 : X) 1 →ᵇ Y) :
    f ∈ closedUnitBallHolomorphic X Y ↔
      ∃ g : X → Y, DifferentiableOn ℂ g (Metric.ball 0 1) ∧
        ∀ z (hz : z ∈ Metric.ball (0 : X) 1), g z = f ⟨z, Metric.ball_subset_closedBall hz⟩ := by
  rw [mem_closedUnitBallHolomorphic_iff, TauCeti.mem_boundedHolomorphicFunctions_iff]
  exact ⟨fun ⟨g, hg, hgf⟩ ↦ ⟨g, hg, fun z hz ↦ hgf ⟨z, hz⟩⟩,
    fun ⟨g, hg, hgf⟩ ↦ ⟨g, hg, fun z ↦ hgf z.1 z.2⟩⟩

/-- Constructor for membership in `closedUnitBallHolomorphic` from an ambient differentiable
representative on `Metric.ball 0 1`. -/
theorem mem_closedUnitBallHolomorphic_of_differentiableOn {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f : Metric.closedBall (0 : X) 1 →ᵇ Y} (g : X → Y)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hgf : ∀ z (hz : z ∈ Metric.ball (0 : X) 1), g z = f ⟨z, Metric.ball_subset_closedBall hz⟩) :
    f ∈ closedUnitBallHolomorphic X Y :=
  (mem_closedUnitBallHolomorphic_iff_differentiableOn f).mpr ⟨g, hg, hgf⟩

/-- For complete `Y`, `closedUnitBallHolomorphic X Y` is norm-closed in
`Metric.closedBall (0 : X) 1 →ᵇ Y`. -/
theorem isClosed_closedUnitBallHolomorphic (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] :
    IsClosed (closedUnitBallHolomorphic X Y : Set (Metric.closedBall (0 : X) 1 →ᵇ Y)) :=
  (TauCeti.isClosed_boundedHolomorphicFunctions (openBallSet X)).preimage
    (restrictToOpenBallCLM X Y).continuous

/-- The scalar subalgebra `A_b(B_X)` of bounded continuous functions on
`Metric.closedBall (0 : X) 1` that are holomorphic on the open unit ball. -/
def closedUnitBallHolomorphicAlg (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Subalgebra ℂ (Metric.closedBall (0 : X) 1 →ᵇ ℂ) where
  carrier := closedUnitBallHolomorphic X ℂ
  add_mem' := (closedUnitBallHolomorphic X ℂ).add_mem'
  one_mem' := mem_closedUnitBallHolomorphic_of_differentiableOn (fun _ ↦ 1)
    (differentiableOn_const 1) fun _ _ ↦ rfl
  mul_mem' {f g} hf hg := by
    obtain ⟨F, hF, hFf⟩ := (mem_closedUnitBallHolomorphic_iff_differentiableOn f).mp hf
    obtain ⟨G, hG, hGg⟩ := (mem_closedUnitBallHolomorphic_iff_differentiableOn g).mp hg
    exact mem_closedUnitBallHolomorphic_of_differentiableOn (F * G) (hF.mul hG) fun z hz ↦ by
      simp [hFf z hz, hGg z hz]
  algebraMap_mem' c := mem_closedUnitBallHolomorphic_of_differentiableOn (fun _ ↦ c)
    (differentiableOn_const c) fun _ _ ↦ rfl

/-- The underlying submodule of `closedUnitBallHolomorphicAlg X` is
`closedUnitBallHolomorphic X ℂ`. -/
theorem toSubmodule_closedUnitBallHolomorphicAlg (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    (closedUnitBallHolomorphicAlg X).toSubmodule = closedUnitBallHolomorphic X ℂ := by
  ext; rfl

/-- Membership characterization for `closedUnitBallHolomorphicAlg`. -/
@[simp, grind =]
theorem mem_closedUnitBallHolomorphicAlg_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (φ : Metric.closedBall (0 : X) 1 →ᵇ ℂ) :
    φ ∈ closedUnitBallHolomorphicAlg X ↔
      restrictToOpenBallCLM X ℂ φ ∈ TauCeti.boundedHolomorphicFunctions ℂ (openBallSet X) :=
  Iff.rfl

/-- The algebra `closedUnitBallHolomorphicAlg X` is norm-closed in
`Metric.closedBall (0 : X) 1 →ᵇ ℂ`. -/
theorem isClosed_closedUnitBallHolomorphicAlg (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    IsClosed (closedUnitBallHolomorphicAlg X : Set (Metric.closedBall (0 : X) 1 →ᵇ ℂ)) :=
  isClosed_closedUnitBallHolomorphic X ℂ

/-- The subspace `A_u(B_X, Y)` of uniformly continuous functions on `Metric.closedBall (0 : X) 1`
that are holomorphic on the open unit ball `openBallSet X`. -/
def closedUnitBallHolomorphicUnif (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] :
    Submodule ℂ (Metric.closedBall (0 : X) 1 →ᵇ Y) :=
  closedUnitBallHolomorphic X Y ⊓
    (BoundedContinuousFunction.uniformContinuousSubmodule ℂ
      (Metric.closedBall (0 : X) 1) Y).toSubmodule

/-- Definitional unfolding of `closedUnitBallHolomorphicUnif`. -/
theorem closedUnitBallHolomorphicUnif_def (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] :
    closedUnitBallHolomorphicUnif X Y =
      closedUnitBallHolomorphic X Y ⊓
        (BoundedContinuousFunction.uniformContinuousSubmodule ℂ
          (Metric.closedBall (0 : X) 1) Y).toSubmodule := by rfl

/-- Membership characterization for `closedUnitBallHolomorphicUnif`. -/
@[simp, grind =]
theorem mem_closedUnitBallHolomorphicUnif_iff {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : Metric.closedBall (0 : X) 1 →ᵇ Y) :
    f ∈ closedUnitBallHolomorphicUnif X Y ↔
      restrictToOpenBallCLM X Y f ∈ TauCeti.boundedHolomorphicFunctions Y (openBallSet X) ∧
        UniformContinuous f := by
  rw [closedUnitBallHolomorphicUnif_def, Submodule.mem_inf]
  exact and_congr Iff.rfl (BoundedContinuousFunction.mem_uniformContinuousSubmodule f)

/-- Membership characterization for `closedUnitBallHolomorphicUnif` via
`closedUnitBallHolomorphic`. -/
theorem mem_closedUnitBallHolomorphicUnif_iff' {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : Metric.closedBall (0 : X) 1 →ᵇ Y) :
    f ∈ closedUnitBallHolomorphicUnif X Y ↔
      f ∈ closedUnitBallHolomorphic X Y ∧ UniformContinuous f :=
  mem_closedUnitBallHolomorphicUnif_iff f

/-- For complete `Y`, `closedUnitBallHolomorphicUnif X Y` is norm-closed in
`Metric.closedBall (0 : X) 1 →ᵇ Y`. -/
theorem isClosed_closedUnitBallHolomorphicUnif (X Y : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] :
    IsClosed (closedUnitBallHolomorphicUnif X Y : Set (Metric.closedBall (0 : X) 1 →ᵇ Y)) :=
  (isClosed_closedUnitBallHolomorphic X Y).inter
    (BoundedContinuousFunction.uniformContinuousSubmodule ℂ
      (Metric.closedBall (0 : X) 1) Y).isClosed'

/-- The scalar subalgebra `A_u(B_X)` of uniformly continuous functions on
`Metric.closedBall (0 : X) 1` that are holomorphic on the open unit ball. -/
def closedUnitBallHolomorphicUnifAlg (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Subalgebra ℂ (Metric.closedBall (0 : X) 1 →ᵇ ℂ) where
  carrier := closedUnitBallHolomorphicUnif X ℂ
  add_mem' := (closedUnitBallHolomorphicUnif X ℂ).add_mem'
  one_mem' := (mem_closedUnitBallHolomorphicUnif_iff' _).mpr
    ⟨(closedUnitBallHolomorphicAlg X).one_mem, uniformContinuous_const⟩
  mul_mem' {f g} hf hg := by
    obtain ⟨hfH, hfU⟩ := (mem_closedUnitBallHolomorphicUnif_iff' f).mp hf
    obtain ⟨hgH, hgU⟩ := (mem_closedUnitBallHolomorphicUnif_iff' g).mp hg
    refine (mem_closedUnitBallHolomorphicUnif_iff' _).mpr
      ⟨(closedUnitBallHolomorphicAlg X).mul_mem hfH hgH, ?_⟩
    simpa [show f * g = pointwiseSMulBounded f g from BoundedContinuousFunction.ext fun _ ↦ rfl]
      using uniformContinuous_pointwiseSMulBounded hfU hgU
  algebraMap_mem' c := (mem_closedUnitBallHolomorphicUnif_iff' _).mpr
    ⟨(closedUnitBallHolomorphicAlg X).algebraMap_mem c, uniformContinuous_const⟩

/-- The underlying submodule of `closedUnitBallHolomorphicUnifAlg X` is
`closedUnitBallHolomorphicUnif X ℂ`. -/
theorem toSubmodule_closedUnitBallHolomorphicUnifAlg (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    (closedUnitBallHolomorphicUnifAlg X).toSubmodule = closedUnitBallHolomorphicUnif X ℂ := by
  ext; rfl

/-- Membership characterization for `closedUnitBallHolomorphicUnifAlg`. -/
@[simp, grind =]
theorem mem_closedUnitBallHolomorphicUnifAlg_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (φ : Metric.closedBall (0 : X) 1 →ᵇ ℂ) :
    φ ∈ closedUnitBallHolomorphicUnifAlg X ↔
      restrictToOpenBallCLM X ℂ φ ∈ TauCeti.boundedHolomorphicFunctions ℂ (openBallSet X) ∧
        UniformContinuous φ :=
  mem_closedUnitBallHolomorphicUnif_iff φ

/-- Membership characterization for `closedUnitBallHolomorphicUnifAlg` via
`closedUnitBallHolomorphic`. -/
theorem mem_closedUnitBallHolomorphicUnifAlg_iff' {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (φ : Metric.closedBall (0 : X) 1 →ᵇ ℂ) :
    φ ∈ closedUnitBallHolomorphicUnifAlg X ↔
      φ ∈ closedUnitBallHolomorphic X ℂ ∧ UniformContinuous φ :=
  mem_closedUnitBallHolomorphicUnif_iff' φ

/-- The algebra `closedUnitBallHolomorphicUnifAlg X` is norm-closed in
`Metric.closedBall (0 : X) 1 →ᵇ ℂ`. -/
theorem isClosed_closedUnitBallHolomorphicUnifAlg (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    IsClosed (closedUnitBallHolomorphicUnifAlg X : Set (Metric.closedBall (0 : X) 1 →ᵇ ℂ)) :=
  isClosed_closedUnitBallHolomorphicUnif X ℂ

/-- Restriction of a bounded `ℂ`-linear functional `φ : StrongDual ℂ X` to the closed unit ball
`Metric.closedBall (0 : X) 1`. -/
def dualRestrictClosedBall {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (φ : StrongDual ℂ X) : Metric.closedBall (0 : X) 1 →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ φ x.1)
    (φ.continuous.comp continuous_subtype_val)
    ‖φ‖
    fun x ↦ (φ.le_opNorm x.1).trans
      (mul_le_of_le_one_right (norm_nonneg φ) (mem_closedBall_zero_iff.mp x.2))

/-- Unapplied characterization of `dualRestrictClosedBall`. -/
theorem dualRestrictClosedBall_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (φ : StrongDual ℂ X) :
    ⇑(dualRestrictClosedBall φ) = fun x : Metric.closedBall (0 : X) 1 ↦ φ x.1 := by rfl

/-- Pointwise evaluation of `dualRestrictClosedBall`. -/
@[simp, grind =]
theorem dualRestrictClosedBall_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (φ : StrongDual ℂ X) (x : Metric.closedBall (0 : X) 1) :
    dualRestrictClosedBall φ x = φ x.1 := by rfl

/-- `dualRestrictClosedBall φ` is uniformly continuous on the closed unit ball. -/
theorem uniformContinuous_dualRestrictClosedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (φ : StrongDual ℂ X) :
    UniformContinuous (dualRestrictClosedBall φ) :=
  (φ.lipschitzWith.comp (LipschitzWith.subtype_val _)).uniformContinuous

/-- `dualRestrictClosedBall φ` belongs to `closedUnitBallHolomorphicUnifAlg X`. -/
theorem dualRestrictClosedBall_mem_holomorphicUnifAlg {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (φ : StrongDual ℂ X) :
    dualRestrictClosedBall φ ∈ closedUnitBallHolomorphicUnifAlg X :=
  (mem_closedUnitBallHolomorphicUnifAlg_iff' _).mpr
    ⟨mem_closedUnitBallHolomorphic_of_differentiableOn φ φ.differentiable.differentiableOn
      fun _ _ ↦ rfl, uniformContinuous_dualRestrictClosedBall φ⟩

/-- `dualRestrictClosedBall φ` belongs to `closedUnitBallHolomorphicAlg X`. -/
theorem dualRestrictClosedBall_mem_holomorphicAlg {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (φ : StrongDual ℂ X) :
    dualRestrictClosedBall φ ∈ closedUnitBallHolomorphicAlg X :=
  ((mem_closedUnitBallHolomorphicUnifAlg_iff' _).mp
    (dualRestrictClosedBall_mem_holomorphicUnifAlg φ)).1

private lemma closedUnitBall_separatesPoints_holomorphicUnifAlg {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ∀ x y : Metric.closedBall (0 : X) 1, x ≠ y →
      ∃ φ ∈ closedUnitBallHolomorphicUnifAlg X, φ x ≠ φ y := by
  intro x y hxy
  have hdiff : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy)
  obtain ⟨ψ, _, hψ⟩ := exists_dual_vector ℂ (x.1 - y.1) (norm_ne_zero_iff.mpr hdiff)
  refine ⟨dualRestrictClosedBall ψ, dualRestrictClosedBall_mem_holomorphicUnifAlg ψ, fun heq ↦ ?_⟩
  have hsub : ψ (x.1 - y.1) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr heq
  rw [hψ] at hsub
  exact hdiff (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hsub))

/-- `C_b(B_X, ℂ)` (as the top subalgebra of `Metric.closedBall (0 : X) 1 →ᵇ ℂ`) is a function
algebra on the closed unit ball of `X`. -/
theorem isFunctionAlgebra_closedUnitBallContinuous (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    FunctionAlgebra.IsFunctionAlgebra
      (⊤ : Subalgebra ℂ (Metric.closedBall (0 : X) 1 →ᵇ ℂ)) := by
  rw [FunctionAlgebra.isFunctionAlgebra_iff]
  refine ⟨isClosed_univ, fun x y hxy ↦ ?_⟩
  obtain ⟨φ, _, hne⟩ := closedUnitBall_separatesPoints_holomorphicUnifAlg x y hxy
  exact ⟨φ, Algebra.mem_top, hne⟩

/-- `A_b(B_X)` (`closedUnitBallHolomorphicAlg X`) is a function algebra on the closed unit ball
of `X`. -/
theorem isFunctionAlgebra_closedUnitBallHolomorphicAlg (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    FunctionAlgebra.IsFunctionAlgebra (closedUnitBallHolomorphicAlg X) := by
  rw [FunctionAlgebra.isFunctionAlgebra_iff]
  refine ⟨isClosed_closedUnitBallHolomorphicAlg X, fun x y hxy ↦ ?_⟩
  obtain ⟨φ, hφ, hne⟩ := closedUnitBall_separatesPoints_holomorphicUnifAlg x y hxy
  exact ⟨φ, ((mem_closedUnitBallHolomorphicUnifAlg_iff' φ).mp hφ).1, hne⟩

/-- `A_u(B_X)` (`closedUnitBallHolomorphicUnifAlg X`) is a function algebra on the closed unit
ball of `X`. -/
theorem isFunctionAlgebra_closedUnitBallHolomorphicUnifAlg (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    FunctionAlgebra.IsFunctionAlgebra (closedUnitBallHolomorphicUnifAlg X) :=
  (FunctionAlgebra.isFunctionAlgebra_iff _).mpr
    ⟨isClosed_closedUnitBallHolomorphicUnifAlg X,
      closedUnitBall_separatesPoints_holomorphicUnifAlg⟩

/-- Whenever `X` is nontrivial, `A_u(B_X)` (`closedUnitBallHolomorphicUnifAlg X`) is
infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_closedUnitBallHolomorphicUnifAlg (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X] :
    ¬ FiniteDimensional ℂ (closedUnitBallHolomorphicUnifAlg X) := by
  intro hfin
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  let x₁ : X := ((‖x₀‖⁻¹ : ℝ) : ℂ) • x₀
  have hx₁_norm : ‖x₁‖ = 1 := by
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx₀_pos.le),
      inv_mul_cancel₀ hx₀_pos.ne']
  obtain ⟨φ₀, _, hφ₀⟩ := exists_dual_vector ℂ x₁ (hx₁_norm.symm ▸ one_ne_zero)
  have hφ₀_x₁ : φ₀ x₁ = 1 := by simpa [hx₁_norm] using hφ₀
  let f : closedUnitBallHolomorphicUnifAlg X :=
    ⟨dualRestrictClosedBall φ₀, dualRestrictClosedBall_mem_holomorphicUnifAlg φ₀⟩
  have hlin : LinearIndependent ℂ (fun n : ℕ ↦ f ^ n) := by
    rw [linearIndependent_iff']
    intro s c hc n hn
    let P : Polynomial ℂ := ∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ k
    have hroots : ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → P.IsRoot (r : ℂ) := by
      intro r hr
      have hr_mem : (r : ℂ) • x₁ ∈ Metric.closedBall (0 : X) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hr.1, hx₁_norm, mul_one]
        exact hr.2
      let z : Metric.closedBall (0 : X) 1 := ⟨(r : ℂ) • x₁, hr_mem⟩
      let evz : closedUnitBallHolomorphicUnifAlg X →ₐ[ℂ] ℂ :=
        { toFun := fun g ↦ (g : Metric.closedBall (0 : X) 1 →ᵇ ℂ) z
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun _ ↦ rfl }
      have hfz : evz f = (r : ℂ) := by
        change φ₀ ((r : ℂ) • x₁) = (r : ℂ)
        rw [map_smul, hφ₀_x₁, smul_eq_mul, mul_one]
      have hsum_zero := congrArg evz hc
      rw [map_sum, map_zero] at hsum_zero
      change P.eval (r : ℂ) = 0
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simpa [hfz, smul_eq_mul] using hsum_zero
    have hinf_roots : {w : ℂ | P.IsRoot w}.Infinite := by
      refine ((Set.Icc_infinite (zero_lt_one' ℝ)).image (fun r _ s _ h ↦
        Complex.ofReal_injective h)).mono ?_
      rintro _ ⟨r, hr, rfl⟩
      exact hroots r hr
    have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hinf_roots
    have hcoeff := congrArg (Polynomial.lcoeff ℂ n) hP0
    rw [map_sum, map_zero] at hcoeff
    simpa [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, hn] using hcoeff
  have : Finite ℕ := hlin.finite
  exact not_finite ℕ

/-- Whenever `X` is nontrivial, `A_b(B_X)` (`closedUnitBallHolomorphicAlg X`) is
infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_closedUnitBallHolomorphicAlg (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] :
    ¬ FiniteDimensional ℂ (closedUnitBallHolomorphicAlg X) := by
  intro hfin
  let ι : closedUnitBallHolomorphicUnifAlg X →ₗ[ℂ] closedUnitBallHolomorphicAlg X :=
    { toFun := fun φ ↦ ⟨φ.1, ((mem_closedUnitBallHolomorphicUnifAlg_iff' φ.1).mp φ.2).1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (congrArg (fun ψ : closedUnitBallHolomorphicAlg X ↦
      (ψ : Metric.closedBall (0 : X) 1 →ᵇ ℂ)) h)
  exact not_finiteDimensional_closedUnitBallHolomorphicUnifAlg X
    (Module.Finite.of_injective ι hinj)

/-- Whenever `X` is nontrivial, `C_b(B_X, ℂ)` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_closedUnitBallContinuous (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] :
    ¬ FiniteDimensional ℂ (Metric.closedBall (0 : X) 1 →ᵇ ℂ) := by
  intro hfin
  exact not_finiteDimensional_closedUnitBallHolomorphicUnifAlg X
    (Module.Finite.of_injective (closedUnitBallHolomorphicUnifAlg X).toSubmodule.subtype
      Subtype.coe_injective)

/-- Whenever `X` is nontrivial, the top subalgebra of `C_b(B_X, ℂ)` is infinite-dimensional
over `ℂ`. -/
theorem not_finiteDimensional_top_closedUnitBallContinuous (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] :
    ¬ FiniteDimensional ℂ (⊤ : Subalgebra ℂ (Metric.closedBall (0 : X) 1 →ᵇ ℂ)) := by
  intro hfin
  exact not_finiteDimensional_closedUnitBallContinuous X
    (Module.Finite.equiv (Subalgebra.topEquiv (R := ℂ)
      (A := Metric.closedBall (0 : X) 1 →ᵇ ℂ)).toLinearEquiv)

/-- Whenever `X` and `Y` are nontrivial, `C_b(B_X, Y)` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_closedUnitBallContinuous_vector (X Y : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Nontrivial Y] :
    ¬ FiniteDimensional ℂ (Metric.closedBall (0 : X) 1 →ᵇ Y) := by
  intro hfin
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
  let ι : (Metric.closedBall (0 : X) 1 →ᵇ ℂ) →ₗ[ℂ] (Metric.closedBall (0 : X) 1 →ᵇ Y) :=
    { toFun := fun φ ↦ pointwiseSMulBounded φ (BoundedContinuousFunction.const _ y₀)
      map_add' := fun _ _ ↦ BoundedContinuousFunction.ext fun _ ↦ add_smul _ _ _
      map_smul' := fun _ _ ↦ BoundedContinuousFunction.ext fun _ ↦ mul_smul _ _ _ }
  have hinj : Function.Injective ι := fun φ ψ h ↦ BoundedContinuousFunction.ext fun x ↦ by
    have hx := DFunLike.congr_fun h x
    exact smul_left_injective ℂ hy₀ hx
  exact not_finiteDimensional_closedUnitBallContinuous X (Module.Finite.of_injective ι hinj)

private lemma exists_unit_dual_pair {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [Nontrivial Y] : ∃ (y₀ : Y) (yStar : StrongDual ℂ Y), yStar y₀ = 1 := by
  obtain ⟨y₀, hy₀⟩ := exists_norm_ne_zero Y
  obtain ⟨ψ, _, hψ⟩ := exists_dual_vector ℂ y₀ hy₀
  refine ⟨y₀, ((‖y₀‖⁻¹ : ℝ) : ℂ) • ψ, ?_⟩
  change (((‖y₀‖⁻¹ : ℝ) : ℂ) * ψ y₀) = 1
  rw [hψ]
  push_cast
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hy₀)

/-- `C_b(B_X, Y)` (`⊤`) is a bounded `Y`-valued function space over `C_b(B_X, ℂ)` (`⊤`). -/
theorem isBoundedVectorFunctionSpace_closedUnitBallContinuous (X Y : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [Nontrivial Y] :
    IsBoundedVectorFunctionSpace
      (⊤ : Submodule ℂ (Metric.closedBall (0 : X) 1 →ᵇ Y))
      (⊤ : Subalgebra ℂ (Metric.closedBall (0 : X) 1 →ᵇ ℂ)) := by
  refine ⟨isClosed_univ, isFunctionAlgebra_closedUnitBallContinuous X, ?_, fun _ _ _ _ ↦ trivial⟩
  ext φ
  simp only [SetLike.mem_coe, Algebra.mem_top, mem_baseBoundedAlgebraSet_iff,
    Submodule.mem_top, true_and]
  refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
  obtain ⟨y₀, yStar, hyStar⟩ := exists_unit_dual_pair (Y := Y)
  refine ⟨pointwiseSMulBounded φ (BoundedContinuousFunction.const _ y₀), yStar, ?_⟩
  ext t
  simp [hyStar]

/-- `A_b(B_X, Y)` (`closedUnitBallHolomorphic X Y`) is a bounded `Y`-valued function space over
`A_b(B_X)` (`closedUnitBallHolomorphicAlg X`). -/
theorem isBoundedVectorFunctionSpace_closedUnitBallHolomorphic (X Y : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] [Nontrivial Y] :
    IsBoundedVectorFunctionSpace (closedUnitBallHolomorphic X Y)
      (closedUnitBallHolomorphicAlg X) := by
  refine ⟨isClosed_closedUnitBallHolomorphic X Y,
    isFunctionAlgebra_closedUnitBallHolomorphicAlg X, ?_, fun φ hφ f hf ↦ ?_⟩
  · ext φ
    simp only [SetLike.mem_coe, mem_baseBoundedAlgebraSet_iff]
    constructor
    · intro hφ
      obtain ⟨y₀, yStar, hyStar⟩ := exists_unit_dual_pair (Y := Y)
      obtain ⟨Φ, hΦ, hΦφ⟩ := (mem_closedUnitBallHolomorphic_iff_differentiableOn φ).mp hφ
      refine ⟨pointwiseSMulBounded φ (BoundedContinuousFunction.const _ y₀), ?_, yStar, ?_⟩
      · exact mem_closedUnitBallHolomorphic_of_differentiableOn (fun x ↦ Φ x • y₀)
          (hΦ.smul_const y₀) fun z hz ↦ by simp [hΦφ z hz]
      · ext t
        simp [hyStar]
    · rintro ⟨f, hf, yStar, rfl⟩
      obtain ⟨F, hF, hFf⟩ := (mem_closedUnitBallHolomorphic_iff_differentiableOn f).mp hf
      exact mem_closedUnitBallHolomorphic_of_differentiableOn (fun x ↦ yStar (F x))
        (yStar.differentiable.comp_differentiableOn hF) fun z hz ↦ by simp [hFf z hz]
  · obtain ⟨Φ, hΦ, hΦφ⟩ := (mem_closedUnitBallHolomorphic_iff_differentiableOn φ).mp hφ
    obtain ⟨F, hF, hFf⟩ := (mem_closedUnitBallHolomorphic_iff_differentiableOn f).mp hf
    exact mem_closedUnitBallHolomorphic_of_differentiableOn (fun x ↦ Φ x • F x)
      (hΦ.smul hF) fun z hz ↦ by simp [hΦφ z hz, hFf z hz]

/-- `A_u(B_X, Y)` (`closedUnitBallHolomorphicUnif X Y`) is a bounded `Y`-valued function space
over `A_u(B_X)` (`closedUnitBallHolomorphicUnifAlg X`). -/
theorem isBoundedVectorFunctionSpace_closedUnitBallHolomorphicUnif (X Y : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] [Nontrivial Y] :
    IsBoundedVectorFunctionSpace (closedUnitBallHolomorphicUnif X Y)
      (closedUnitBallHolomorphicUnifAlg X) := by
  refine ⟨isClosed_closedUnitBallHolomorphicUnif X Y,
    isFunctionAlgebra_closedUnitBallHolomorphicUnifAlg X, ?_, fun φ hφ f hf ↦ ?_⟩
  · ext φ
    simp only [SetLike.mem_coe, mem_baseBoundedAlgebraSet_iff]
    constructor
    · intro hφ
      obtain ⟨hφH, hφU⟩ := (mem_closedUnitBallHolomorphicUnifAlg_iff' φ).mp hφ
      obtain ⟨y₀, yStar, hyStar⟩ := exists_unit_dual_pair (Y := Y)
      obtain ⟨Φ, hΦ, hΦφ⟩ := (mem_closedUnitBallHolomorphic_iff_differentiableOn φ).mp hφH
      refine ⟨pointwiseSMulBounded φ (BoundedContinuousFunction.const _ y₀),
        (mem_closedUnitBallHolomorphicUnif_iff' _).mpr ⟨?_, ?_⟩, yStar, ?_⟩
      · exact mem_closedUnitBallHolomorphic_of_differentiableOn (fun x ↦ Φ x • y₀)
          (hΦ.smul_const y₀) fun z hz ↦ by simp [hΦφ z hz]
      · exact uniformContinuous_pointwiseSMulBounded hφU uniformContinuous_const
      · ext t
        simp [hyStar]
    · rintro ⟨f, hf, yStar, rfl⟩
      obtain ⟨hfH, hfU⟩ := (mem_closedUnitBallHolomorphicUnif_iff' f).mp hf
      obtain ⟨F, hF, hFf⟩ := (mem_closedUnitBallHolomorphic_iff_differentiableOn f).mp hfH
      exact (mem_closedUnitBallHolomorphicUnifAlg_iff' _).mpr
        ⟨mem_closedUnitBallHolomorphic_of_differentiableOn (fun x ↦ yStar (F x))
          (yStar.differentiable.comp_differentiableOn hF) fun z hz ↦ by simp [hFf z hz],
          uniformContinuous_postcompDualBounded yStar hfU⟩
  · obtain ⟨hφH, hφU⟩ := (mem_closedUnitBallHolomorphicUnifAlg_iff' φ).mp hφ
    obtain ⟨hfH, hfU⟩ := (mem_closedUnitBallHolomorphicUnif_iff' f).mp hf
    obtain ⟨Φ, hΦ, hΦφ⟩ := (mem_closedUnitBallHolomorphic_iff_differentiableOn φ).mp hφH
    obtain ⟨F, hF, hFf⟩ := (mem_closedUnitBallHolomorphic_iff_differentiableOn f).mp hfH
    exact (mem_closedUnitBallHolomorphicUnif_iff' _).mpr
      ⟨mem_closedUnitBallHolomorphic_of_differentiableOn (fun x ↦ Φ x • F x)
        (hΦ.smul hF) fun z hz ↦ by simp [hΦφ z hz, hFf z hz],
        uniformContinuous_pointwiseSMulBounded hφU hfU⟩

end ClosedUnitBall

end Papers.arxiv_2103_04012

end
