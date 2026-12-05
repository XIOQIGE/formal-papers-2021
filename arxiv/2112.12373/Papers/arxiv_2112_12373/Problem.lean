module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navjot Singh, Xuanyu Cao, Suhas Diggavi,
   Tamer Basar, "Decentralized Multi-Task Stochastic Optimization With Compressed
   Communications", arXiv:2112.12373, https://arxiv.org/abs/2112.12373. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Problem Formulation, Carriers, Compression Operators, and Basic Convexity Bounds

Core types, assumptions, compression operators, variational inequalities, and benchmark QCQP
witnesses for decentralized multi-task stochastic optimization over an undirected communication
graph with pairwise constraints.

## Main declarations

- **Graph & stacked carriers**: `DirEdge`, `dirEdgeCount`,
  `dirEdgeCount_eq_two_mul_card_edgeFinset`, `PrimalVec`, `DualVec`, `DualNonneg`, `dualPosPart`,
  `metricProj_dualNonneg`, `PairVec`, `primalSet`, `metricProj_primalSet`.
- **Compression operators**: `CompressionOp`, `IsCompressionOp`, `detScaleComp`,
  `isCompressionOp_detScaleComp`, `randCoordComp`, `uniformFinMeasure`,
  `isCompressionOp_randCoordComp`.
- **Problem setup & assumptions**: `MultiTaskProblem`, `expectedNodeCost`, `expectedCost`,
  `constrVec`, `gradNormSqSum`, `gradNormConst`, `constrLipMax`, `constrValNormSq`,
  `constrValNorm`, `IsSymmetricConstr`, `IsFeasible`, `IsOptimal`, `IsRegularProblem`, `AssumpA1`,
  `pairDomain`, `AssumpA2`, `AssumpA3`, `AssumpA4`, `AssumpA5`, `AssumpA5.radius_le`.
- **Convexity & projection inequalities**: `fact1_proj_bound`, `fact1_proj_bound_sq`,
  `local_convexOn_inner_gradient_sub_le`, `expectedNodeCost_convexOn`, `expectedCost_convexOn`,
  `constr_lipschitzOn`, `abs_cost_sub_le`, `abs_expectedCost_sub_le`, `fact3_F_diff_bound`,
  `fact3_integral_F_diff_bound`.
- **Benchmark witness**: `qcqpWitnessProblem`, `qcqpWitnessOptimal`,
  `qcqpWitnessProblem_joint_witness`.

## Source correspondence

Anchored to `formulation.tex`, `thr_result_sample.tex`,
`objective_bandit.tex`, `proof.tex`, `appendix_oracle.tex`, and `expts.tex` (, , –,
, , ,
).

## Formalization Notes

See `README.md#formalization-notes` (specifically the `C^2` square-root notation note in
`constrValNormSq`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2112_12373

/-! ### 1. Graph, Directed Edges, and Stacked Carriers -/

section GraphAndCarriers

/-- Directed edge `(i, j)` in a simple graph `G` on `Fin n`. -/
def DirEdge {n : ℕ} (G : SimpleGraph (Fin n)) : Type :=
  { p : Fin n × Fin n // G.Adj p.1 p.2 }

/-- Constructor for `DirEdge G` from an ordered vertex pair and an adjacency proof. -/
def DirEdge.mk {n : ℕ} {G : SimpleGraph (Fin n)} (p : Fin n × Fin n)
    (hp : G.Adj p.1 p.2) : DirEdge G := ⟨p, hp⟩

/-- Underlying ordered vertex pair `(src, dst)` of a directed edge. -/
def DirEdge.toProd {n : ℕ} {G : SimpleGraph (Fin n)} (e : DirEdge G) : Fin n × Fin n := e.1

/-- Source vertex `i` of a directed edge `(i, j)`. -/
def DirEdge.src {n : ℕ} {G : SimpleGraph (Fin n)} (e : DirEdge G) : Fin n := e.1.1

/-- Destination vertex `j` of a directed edge `(i, j)`. -/
def DirEdge.dst {n : ℕ} {G : SimpleGraph (Fin n)} (e : DirEdge G) : Fin n := e.1.2

theorem DirEdge.src_def {n : ℕ} {G : SimpleGraph (Fin n)} (e : DirEdge G) : e.src = e.1.1 := rfl
theorem DirEdge.dst_def {n : ℕ} {G : SimpleGraph (Fin n)} (e : DirEdge G) : e.dst = e.1.2 := rfl

/-- Adjacency proof carried by a directed edge. -/
theorem DirEdge.adj {n : ℕ} {G : SimpleGraph (Fin n)} (e : DirEdge G) : G.Adj e.src e.dst := e.2

@[simp, grind =] theorem DirEdge.toProd_mk {n : ℕ} {G : SimpleGraph (Fin n)}
    (p : Fin n × Fin n) (hp : G.Adj p.1 p.2) :
    (DirEdge.mk p hp).toProd = p := rfl

@[simp, grind =] theorem DirEdge.src_mk {n : ℕ} {G : SimpleGraph (Fin n)}
    (p : Fin n × Fin n) (hp : G.Adj p.1 p.2) :
    (DirEdge.mk p hp).src = p.1 := rfl

@[simp, grind =] theorem DirEdge.dst_mk {n : ℕ} {G : SimpleGraph (Fin n)}
    (p : Fin n × Fin n) (hp : G.Adj p.1 p.2) :
    (DirEdge.mk p hp).dst = p.2 := rfl

/-- Extensionality for directed edges via their underlying ordered pairs. -/
@[ext] theorem DirEdge.ext {n : ℕ} {G : SimpleGraph (Fin n)} {e₁ e₂ : DirEdge G}
    (h : e₁.toProd = e₂.toProd) : e₁ = e₂ :=
  Subtype.ext h

/-- Reversal involution sending `(i, j)` to `(j, i)`. -/
def DirEdge.swap {n : ℕ} {G : SimpleGraph (Fin n)} (e : DirEdge G) : DirEdge G :=
  ⟨(e.1.2, e.1.1), e.2.symm⟩

@[simp, grind =] theorem DirEdge.swap_swap {n : ℕ} {G : SimpleGraph (Fin n)} (e : DirEdge G) :
    e.swap.swap = e := rfl

@[simp, grind =] theorem DirEdge.src_swap {n : ℕ} {G : SimpleGraph (Fin n)} (e : DirEdge G) :
    e.swap.src = e.dst := rfl

@[simp, grind =] theorem DirEdge.dst_swap {n : ℕ} {G : SimpleGraph (Fin n)} (e : DirEdge G) :
    e.swap.dst = e.src := rfl

@[simp, grind =] theorem DirEdge.swap_mk {n : ℕ} {G : SimpleGraph (Fin n)}
    (p : Fin n × Fin n) (hp : G.Adj p.1 p.2) :
    (DirEdge.mk p hp).swap = DirEdge.mk (p.2, p.1) hp.symm := rfl

/-- Equivalence between `DirEdge G` and Mathlib's `G.Dart`. -/
def DirEdge.equivDart {n : ℕ} (G : SimpleGraph (Fin n)) : DirEdge G ≃ G.Dart where
  toFun e := ⟨e.1, e.2⟩
  invFun d := ⟨d.toProd, d.adj⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance DirEdge.instDecidableEq {n : ℕ} (G : SimpleGraph (Fin n)) :
    DecidableEq (DirEdge G) :=
  Equiv.decidableEq (DirEdge.equivDart G)

instance DirEdge.instFinite {n : ℕ} (G : SimpleGraph (Fin n)) : Finite (DirEdge G) :=
  Finite.of_injective DirEdge.toProd fun _ _ h ↦ DirEdge.ext h

noncomputable instance DirEdge.instFintype {n : ℕ} (G : SimpleGraph (Fin n)) :
    Fintype (DirEdge G) :=
  Fintype.ofFinite (DirEdge G)

/-- Total number of directed edges `m = 2 * |E|` in an undirected graph `G`. -/
noncomputable def dirEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Fintype.card (DirEdge G)

/-- Definitional unfolding of `dirEdgeCount`. -/
theorem dirEdgeCount_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    dirEdgeCount G = Fintype.card (DirEdge G) := rfl

/-- The number of directed edges equals twice the cardinality of the undirected edge finset. -/
theorem dirEdgeCount_eq_two_mul_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : dirEdgeCount G = 2 * G.edgeFinset.card := by
  rw [dirEdgeCount_def, Fintype.card_congr (DirEdge.equivDart G),
    SimpleGraph.dart_card_eq_twice_card_edges]

/-- Stacked primal parameter space `(ℝ^d)^n` equipped with the Euclidean `ℓ₂` product norm. -/
abbrev PrimalVec (n d : ℕ) : Type :=
  PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))

/-- Stacked dual variable space `ℝ^m` indexed by directed edges `DirEdge G`. -/
abbrev DualVec {n : ℕ} (G : SimpleGraph (Fin n)) : Type :=
  EuclideanSpace ℝ (DirEdge G)

/-- Nonnegative orthant `{λ : DualVec G | ∀ e, 0 ≤ λ e}` for dual multipliers. -/
def DualNonneg {n : ℕ} (G : SimpleGraph (Fin n)) : Set (DualVec G) :=
  { lam | ∀ e, 0 ≤ lam e }

/-- Definitional unfolding of `DualNonneg`. -/
theorem dualNonneg_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    DualNonneg G = { lam : DualVec G | ∀ e, 0 ≤ lam e } := rfl

/-- Membership characterization for `DualNonneg`. -/
@[simp, grind =] theorem mem_dualNonneg_iff {n : ℕ} {G : SimpleGraph (Fin n)} {lam : DualVec G} :
    lam ∈ DualNonneg G ↔ ∀ e, 0 ≤ lam e := Iff.rfl

/-- Zero belongs to `DualNonneg G`. -/
theorem zero_mem_dualNonneg {n : ℕ} (G : SimpleGraph (Fin n)) : (0 : DualVec G) ∈ DualNonneg G :=
  fun _ ↦ le_rfl

/-- `DualNonneg G` is always nonempty. -/
theorem nonempty_dualNonneg {n : ℕ} (G : SimpleGraph (Fin n)) : (DualNonneg G).Nonempty :=
  ⟨0, zero_mem_dualNonneg G⟩

/-- `DualNonneg G` is closed in `DualVec G`. -/
theorem isClosed_dualNonneg {n : ℕ} (G : SimpleGraph (Fin n)) : IsClosed (DualNonneg G) := by
  rw [show DualNonneg G = ⋂ e : DirEdge G, { lam : DualVec G | 0 ≤ lam e } by
    ext lam; simp [DualNonneg]]
  exact isClosed_iInter fun e ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ e)

/-- `DualNonneg G` is convex. -/
theorem convex_dualNonneg {n : ℕ} (G : SimpleGraph (Fin n)) : Convex ℝ (DualNonneg G) :=
  fun _ hx _ hy _ _ ha hb _ e ↦
    add_nonneg (mul_nonneg ha (hx e)) (mul_nonneg hb (hy e))

/-- Coordinatewise positive part `[λ]^+` on `DualVec G`. -/
def dualPosPart {n : ℕ} {G : SimpleGraph (Fin n)} (lam : DualVec G) : DualVec G :=
  WithLp.toLp 2 fun e ↦ max (lam e) 0

/-- Definitional unfolding of `dualPosPart`. -/
theorem dualPosPart_def {n : ℕ} {G : SimpleGraph (Fin n)} (lam : DualVec G) :
    dualPosPart lam = WithLp.toLp 2 fun e ↦ max (lam e) 0 := rfl

/-- Coordinatewise evaluation of `dualPosPart`. -/
@[simp, grind =] theorem dualPosPart_apply {n : ℕ} {G : SimpleGraph (Fin n)} (lam : DualVec G)
    (e : DirEdge G) : dualPosPart lam e = max (lam e) 0 := rfl

/-- `dualPosPart lam` always belongs to `DualNonneg G`. -/
theorem dualPosPart_mem_dualNonneg {n : ℕ} {G : SimpleGraph (Fin n)} (lam : DualVec G) :
    dualPosPart lam ∈ DualNonneg G :=
  fun _ ↦ le_max_right _ _

/-- Metric projection onto `DualNonneg G` equals coordinatewise positive part `dualPosPart`. -/
theorem metricProj_dualNonneg {n : ℕ} (G : SimpleGraph (Fin n)) (lam : DualVec G) :
    Optimization.metricProj (DualNonneg G) lam = dualPosPart lam := by
  symm
  rw [Optimization.eq_metricProj_iff (nonempty_dualNonneg G) (isClosed_dualNonneg G)
    (convex_dualNonneg G)]
  refine ⟨dualPosPart_mem_dualNonneg lam, fun y hy ↦ ?_⟩
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun e _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, dualPosPart_apply]
  rcases le_total 0 (lam e) with hpos | hneg
  · rw [max_eq_left hpos, sub_self, mul_zero]
  · rw [max_eq_right hneg, sub_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hy e) hneg

/-- `ℓ₂` Cartesian product of two local parameter spaces `ℝ^d × ℝ^d`. -/
abbrev PairVec (d : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))

/-- Squared norm identity on `PairVec d`. -/
theorem norm_pairVec_sq {d : ℕ} (z : PairVec d) :
    ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 z

/-- Squared norm identity for `WithLp.toLp 2 (u, v) : PairVec d`. -/
theorem norm_toLp_pairVec_sq {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 (u, v) : PairVec d)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 :=
  norm_pairVec_sq (WithLp.toLp 2 (u, v))

/-- Stacked admissible product set `X^n` inside `PrimalVec n d`. -/
def primalSet {n d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) : Set (PrimalVec n d) :=
  Optimization.productSet (fun _ : Fin n ↦ X)

/-- Definitional unfolding of `primalSet`. -/
theorem primalSet_def {n d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    primalSet X = Optimization.productSet (fun _ : Fin n ↦ X) := rfl

/-- Coordinatewise membership characterization for `primalSet`. -/
@[simp, grind =] theorem mem_primalSet_iff {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {x : PrimalVec n d} : x ∈ primalSet X ↔ ∀ i : Fin n, x i ∈ X :=
  Optimization.mem_productSet_iff

/-- `primalSet X` is nonempty iff every factor is nonempty. -/
theorem nonempty_primalSet_iff {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} :
    (primalSet (n := n) X).Nonempty ↔ ∀ _ : Fin n, X.Nonempty :=
  Optimization.nonempty_productSet_iff

/-- Nonemptiness of `X` implies nonemptiness of `primalSet X`. -/
theorem nonempty_primalSet {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty) :
    (primalSet (n := n) X).Nonempty :=
  nonempty_primalSet_iff.mpr fun _ ↦ hX

/-- `primalSet X` is closed whenever `X` is closed. -/
theorem isClosed_primalSet {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsClosed X) :
    IsClosed (primalSet (n := n) X) :=
  Optimization.isClosed_productSet fun _ ↦ hX

/-- `primalSet X` is convex whenever `X` is convex. -/
theorem convex_primalSet {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex ℝ X) :
    Convex ℝ (primalSet (n := n) X) :=
  Optimization.convex_productSet fun _ ↦ hX

/-- Metric projection onto `primalSet X` splits coordinatewise onto `X`. -/
theorem metricProj_primalSet {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (x : PrimalVec n d) (i : Fin n) :
    Optimization.metricProj (primalSet X) x i = Optimization.metricProj X (x i) :=
  Optimization.metricProj_productSet (fun _ ↦ hne) (fun _ ↦ hclosed) (fun _ ↦ hconv) x i

end GraphAndCarriers

/-! ### 2. Compression Operators -/

section CompressionOperators

/-- A (possibly randomized) compression operator on `E` parameterized by seed space `Γ`. -/
structure CompressionOp (E : Type*) (Γ : Type*) where
  /-- Evaluate the compression map at seed `γ` and input `x`. -/
  eval : Γ → E → E

instance {E Γ : Type*} : CoeFun (CompressionOp E Γ) (fun _ ↦ Γ → E → E) where
  coe := CompressionOp.eval

/-- Contraction and measurability predicate for a compression operator `C` with randomness law
`ν` and compression parameter `ω ∈ (0, 1)`, requiring `C γ 0 = 0` and
`∫ γ, ‖x - C γ x‖ ^ 2 ∂ν ≤ (1 - ω) * ‖x‖ ^ 2` for all `x`. -/
def IsCompressionOp {E Γ : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace Γ] (ν : Measure Γ) (ω : ℝ) (C : CompressionOp E Γ) : Prop :=
  IsProbabilityMeasure ν ∧ 0 < ω ∧ ω < 1 ∧ Measurable (Function.uncurry C.eval) ∧
    (∀ γ, C.eval γ 0 = 0) ∧
    (∀ x, Integrable (fun γ ↦ ‖x - C.eval γ x‖ ^ 2) ν) ∧
    (∀ x, ∫ γ, ‖x - C.eval γ x‖ ^ 2 ∂ν ≤ (1 - ω) * ‖x‖ ^ 2)

/-- Definitional unfolding of `IsCompressionOp`. -/
theorem isCompressionOp_def {E Γ : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace Γ] (ν : Measure Γ) (ω : ℝ) (C : CompressionOp E Γ) :
    IsCompressionOp ν ω C ↔
      IsProbabilityMeasure ν ∧ 0 < ω ∧ ω < 1 ∧ Measurable (Function.uncurry C.eval) ∧
        (∀ γ, C.eval γ 0 = 0) ∧
        (∀ x, Integrable (fun γ ↦ ‖x - C.eval γ x‖ ^ 2) ν) ∧
        (∀ x, ∫ γ, ‖x - C.eval γ x‖ ^ 2 ∂ν ≤ (1 - ω) * ‖x‖ ^ 2) := Iff.rfl

/-- Deterministic scaling operator `x ↦ c • x` parameterized by `Unit`. -/
def detScaleComp (E : Type*) [SMul ℝ E] (c : ℝ) : CompressionOp E Unit where
  eval _ x := c • x

@[simp, grind =] theorem detScaleComp_apply {E : Type*} [SMul ℝ E] (c : ℝ) (γ : Unit) (x : E) :
    detScaleComp E c γ x = c • x := rfl

/-- `detScaleComp E c` is a valid compression operator with factor `ω ∈ (0, 1)` under
Dirac law on `Unit` whenever `(1 - c) ^ 2 ≤ 1 - ω`. -/
theorem isCompressionOp_detScaleComp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {c ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1)
    (hc : (1 - c) ^ 2 ≤ 1 - ω) :
    IsCompressionOp (Measure.dirac ()) ω (detScaleComp E c) := by
  refine ⟨Measure.dirac.isProbabilityMeasure, hω0, hω1, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_const_smul c).measurable).comp measurable_snd
  · intro _; simp [detScaleComp]
  · intro _; exact Integrable.of_finite
  · intro x
    rw [integral_dirac]
    simp only [detScaleComp_apply]
    rw [show x - c • x = (1 - c) • x by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

/-- Randomized coordinate sparsifier sending `x : ℝ^d` to the `γ`-th coordinate vector
`EuclideanSpace.single γ (x γ)`. -/
noncomputable def randCoordComp (d : ℕ) : CompressionOp (EuclideanSpace ℝ (Fin d)) (Fin d) where
  eval γ x := EuclideanSpace.single γ (x γ)

@[simp, grind =] theorem randCoordComp_apply {d : ℕ} (γ : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    randCoordComp d γ x = EuclideanSpace.single γ (x γ) := rfl

/-- Uniform probability measure on `Fin d`. -/
noncomputable def uniformFinMeasure (d : ℕ) : Measure (Fin d) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin d))

/-- Definitional unfolding of `uniformFinMeasure`. -/
theorem uniformFinMeasure_def (d : ℕ) :
    uniformFinMeasure d = Measure.uniformOfFinset (Finset.univ : Finset (Fin d)) := rfl

/-- For `1 ≤ d`, `uniformFinMeasure d` is a probability measure. -/
theorem isProbabilityMeasure_uniformFinMeasure {d : ℕ} (hd : 1 ≤ d) :
    IsProbabilityMeasure (uniformFinMeasure d) := by
  refine ⟨?_⟩
  rw [uniformFinMeasure_def, Measure.uniformOfFinset_apply]
  have hne : (d : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  convert ENNReal.div_self hne (ENNReal.natCast_ne_top d) <;> simp

private lemma norm_sub_euclideanSpace_single_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (γ : Fin d) : ‖x - EuclideanSpace.single γ (x γ)‖ ^ 2 = ‖x‖ ^ 2 - (x γ) ^ 2 := by
  have hnorm : ‖EuclideanSpace.single γ (x γ)‖ ^ 2 = (x γ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_eq_single γ (fun k _ hk ↦ ?_) (fun h ↦ (h (Finset.mem_univ γ)).elim)).trans
      ?_
    · simp [EuclideanSpace.single, hk]
    · simp [EuclideanSpace.single]
  rw [norm_sub_sq_real, EuclideanSpace.inner_single_right, conj_trivial, hnorm]
  ring

/-- The randomized coordinate sparsifier `randCoordComp d` is a compression operator with
factor `ω = 1 / d` under `uniformFinMeasure d` for every dimension `d ≥ 2`. -/
theorem isCompressionOp_randCoordComp {d : ℕ} (hd : 2 ≤ d) :
    IsCompressionOp (uniformFinMeasure d) (1 / (d : ℝ)) (randCoordComp d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_one_lt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hprob : IsProbabilityMeasure (uniformFinMeasure d) :=
    isProbabilityMeasure_uniformFinMeasure (by omega)
  refine ⟨hprob, by positivity, (div_lt_one hd_pos).mpr hd_one_lt, ?_, ?_, ?_, ?_⟩
  · refine measurable_from_prod_countable_right fun γ ↦ ?_
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ EuclideanSpace.single γ (x γ)) := by
      have hsingle : Continuous (fun r : ℝ ↦ EuclideanSpace.single γ r) := by
        have hsmul : (fun r : ℝ ↦ EuclideanSpace.single γ r) =
            fun r : ℝ ↦ r • EuclideanSpace.single γ (1 : ℝ) := by
          ext r k
          by_cases hk : k = γ
          · subst hk; simp [EuclideanSpace.single]
          · simp [EuclideanSpace.single, hk]
        rw [hsmul]
        exact continuous_id.smul continuous_const
      exact hsingle.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) γ)
    exact hcont.measurable
  · intro γ; simp [randCoordComp]
  · intro x; exact Integrable.of_finite
  · intro x
    rw [integral_fintype Integrable.of_finite]
    have hmeas (γ : Fin d) : (uniformFinMeasure d).real {γ} = (d : ℝ)⁻¹ := by
      rw [Measure.real, uniformFinMeasure_def, Measure.uniformOfFinset_apply_singleton_of_mem
        (Finset.mem_univ γ), Finset.card_univ, Fintype.card_fin]
      simp [ENNReal.toReal_inv]
    simp_rw [hmeas, smul_eq_mul, randCoordComp_apply, norm_sub_euclideanSpace_single_sq]
    have hnorm_sq : ∑ γ : Fin d, ‖x γ‖ ^ 2 = ∑ γ : Fin d, (x γ) ^ 2 := by
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hsum_sq : ∑ γ : Fin d, (x γ) ^ 2 = ‖x‖ ^ 2 := by
      rw [← hnorm_sq, ← PiLp.norm_sq_eq_of_L2]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum_sq]
    field_simp [hd_pos.ne']
    ring_nf; rfl

end CompressionOperators

/-! ### 3. Multi-Task Problem Formulation and Assumptions -/

section ProblemAndAssumptions

/-- Multi-task decentralized stochastic optimization problem on an undirected graph `G` with `n`
agents, common local domain `domain ⊆ ℝ^d`, local sample distributions `sampleLaw`, local
stochastic costs `cost`, pairwise edge constraints `constr`, and bounding constants
`objectiveBound`, `constrGradBound`, and `constrValBound`. -/
structure MultiTaskProblem (n d : ℕ) (G : SimpleGraph (Fin n)) (Ξ : Fin n → Type*)
    [∀ i, MeasurableSpace (Ξ i)] where
  /-- Common local admissible parameter set `X ⊆ ℝ^d`. -/
  domain : Set (EuclideanSpace ℝ (Fin d))
  /-- Local sample distribution `P_i` at each node `i`. -/
  sampleLaw : ∀ i : Fin n, Measure (Ξ i)
  /-- Local stochastic cost `f_i(x_i, ξ_i)`. -/
  cost : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ i → ℝ
  /-- Pairwise constraint function `g_{ij}(x_i, x_j)` indexed by directed edge `e = (i, j)`. -/
  constr : DirEdge G → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Node-wise gradient second-moment bound `G_i`. -/
  objectiveBound : Fin n → ℝ
  /-- Edge-wise constraint gradient bound `G_{ij}`. -/
  constrGradBound : DirEdge G → ℝ
  /-- Edge-wise constraint value bound `C_{ij}`. -/
  constrValBound : DirEdge G → ℝ

section ProblemProps
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*}
  [∀ i, MeasurableSpace (Ξ i)]

/-- Expected local node cost `F_i(x_i) = ∫ ξ, f_i(x_i, ξ) ∂P_i`. -/
noncomputable def expectedNodeCost (P : MultiTaskProblem n d G Ξ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ξ, P.cost i x ξ ∂P.sampleLaw i

/-- Definitional unfolding of `expectedNodeCost`. -/
theorem expectedNodeCost_def (P : MultiTaskProblem n d G Ξ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    expectedNodeCost P i x = ∫ ξ, P.cost i x ξ ∂P.sampleLaw i := rfl

/-- Aggregate network expected cost `F(x) = ∑ i, F_i(x_i)`. -/
noncomputable def expectedCost (P : MultiTaskProblem n d G Ξ) (x : PrimalVec n d) : ℝ :=
  ∑ i : Fin n, expectedNodeCost P i (x i)

/-- Definitional unfolding of `expectedCost`. -/
theorem expectedCost_def (P : MultiTaskProblem n d G Ξ) (x : PrimalVec n d) :
    expectedCost P x = ∑ i : Fin n, expectedNodeCost P i (x i) := rfl

/-- Stacked vector of pairwise constraint values `g(x) : DualVec G`. -/
def constrVec (P : MultiTaskProblem n d G Ξ) (x : PrimalVec n d) : DualVec G :=
  WithLp.toLp 2 fun e ↦ P.constr e (x e.src) (x e.dst)

/-- Definitional unfolding of `constrVec`. -/
theorem constrVec_def (P : MultiTaskProblem n d G Ξ) (x : PrimalVec n d) :
    constrVec P x = WithLp.toLp 2 fun e ↦ P.constr e (x e.src) (x e.dst) := rfl

/-- Coordinate evaluation of `constrVec`. -/
@[simp, grind =] theorem constrVec_apply (P : MultiTaskProblem n d G Ξ) (x : PrimalVec n d)
    (e : DirEdge G) : constrVec P x e = P.constr e (x e.src) (x e.dst) := rfl

/-- Sum of squared node gradient bounds `G^2 = ∑ i, G_i^2`. -/
def gradNormSqSum (P : MultiTaskProblem n d G Ξ) : ℝ :=
  ∑ i : Fin n, P.objectiveBound i ^ 2

theorem gradNormSqSum_def (P : MultiTaskProblem n d G Ξ) :
    gradNormSqSum P = ∑ i : Fin n, P.objectiveBound i ^ 2 := rfl

/-- Aggregate objective gradient norm constant `G = √(∑ i, G_i^2)`. -/
noncomputable def gradNormConst (P : MultiTaskProblem n d G Ξ) : ℝ :=
  Real.sqrt (gradNormSqSum P)

theorem gradNormConst_def (P : MultiTaskProblem n d G Ξ) :
    gradNormConst P = Real.sqrt (gradNormSqSum P) := rfl

/-- `gradNormConst P` is nonnegative. -/
theorem gradNormConst_nonneg (P : MultiTaskProblem n d G Ξ) : 0 ≤ gradNormConst P :=
  Real.sqrt_nonneg _

/-- Squaring `gradNormConst P` recovers `gradNormSqSum P`. -/
@[simp, grind =] theorem gradNormConst_sq (P : MultiTaskProblem n d G Ξ) :
    gradNormConst P ^ 2 = gradNormSqSum P :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Maximum pairwise constraint gradient bound `G̃ = max_e G_{ij}` (or `0` when `G` has no
edges). -/
noncomputable def constrLipMax (P : MultiTaskProblem n d G Ξ) : ℝ :=
  @dite ℝ (Nonempty (DirEdge G)) (Classical.propDecidable _)
    (fun h ↦ Finset.univ.sup' (@Finset.univ_nonempty _ _ h) P.constrGradBound) (fun _ ↦ 0)

theorem constrLipMax_def (P : MultiTaskProblem n d G Ξ) :
    constrLipMax P = @dite ℝ (Nonempty (DirEdge G)) (Classical.propDecidable _)
      (fun h ↦ Finset.univ.sup' (@Finset.univ_nonempty _ _ h) P.constrGradBound) (fun _ ↦ 0) := rfl

/-- Every edge-wise gradient bound `P.constrGradBound e` is at most `constrLipMax P`. -/
theorem le_constrLipMax (P : MultiTaskProblem n d G Ξ) (e : DirEdge G) :
    P.constrGradBound e ≤ constrLipMax P := by
  have hne : Nonempty (DirEdge G) := ⟨e⟩
  rw [constrLipMax, dite_eq_left hne]
  exact Finset.le_sup' P.constrGradBound (Finset.mem_univ e)

/-- `constrLipMax P` is nonnegative whenever all edge gradient bounds are nonnegative. -/
theorem constrLipMax_nonneg (P : MultiTaskProblem n d G Ξ)
    (hpos : ∀ e : DirEdge G, 0 ≤ P.constrGradBound e) : 0 ≤ constrLipMax P := by
  by_cases hne : Nonempty (DirEdge G)
  · obtain ⟨e⟩ := hne
    exact (hpos e).trans (le_constrLipMax P e)
  · rw [constrLipMax, dite_eq_right hne]

/-- Sum of squared constraint magnitude bounds `C^2 = ∑ e, C_{ij}^2`. -/
noncomputable def constrValNormSq (P : MultiTaskProblem n d G Ξ) : ℝ :=
  ∑ e : DirEdge G, P.constrValBound e ^ 2

theorem constrValNormSq_def (P : MultiTaskProblem n d G Ξ) :
    constrValNormSq P = ∑ e : DirEdge G, P.constrValBound e ^ 2 := rfl

/-- `constrValNormSq P` is always nonnegative. -/
theorem constrValNormSq_nonneg (P : MultiTaskProblem n d G Ξ) : 0 ≤ constrValNormSq P :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Euclidean constraint bound constant `C = √(∑ e, C_{ij}^2)`. -/
noncomputable def constrValNorm (P : MultiTaskProblem n d G Ξ) : ℝ :=
  Real.sqrt (constrValNormSq P)

theorem constrValNorm_def (P : MultiTaskProblem n d G Ξ) :
    constrValNorm P = Real.sqrt (constrValNormSq P) := rfl

/-- Squaring `constrValNorm P` recovers `constrValNormSq P`. -/
@[simp, grind =] theorem constrValNorm_sq (P : MultiTaskProblem n d G Ξ) :
    constrValNorm P ^ 2 = constrValNormSq P :=
  Real.sq_sqrt (constrValNormSq_nonneg P)

/-- Symmetry of pairwise constraint functions: `g_{ji}(u, v) = g_{ij}(v, u)`. -/
def IsSymmetricConstr (P : MultiTaskProblem n d G Ξ) : Prop :=
  ∀ (e : DirEdge G) (u v : EuclideanSpace ℝ (Fin d)), P.constr e.swap u v = P.constr e v u

/-- Feasibility of a stacked parameter vector `x : PrimalVec n d` with respect to `domain` and
all pairwise edge constraints. -/
def IsFeasible (P : MultiTaskProblem n d G Ξ) (x : PrimalVec n d) : Prop :=
  x ∈ primalSet P.domain ∧ ∀ e : DirEdge G, P.constr e (x e.src) (x e.dst) ≤ 0

/-- Optimality of a feasible parameter vector `xStar : PrimalVec n d` for minimizing
`expectedCost P`. -/
def IsOptimal (P : MultiTaskProblem n d G Ξ) (xStar : PrimalVec n d) : Prop :=
  IsFeasible P xStar ∧ ∀ x, IsFeasible P x → expectedCost P xStar ≤ expectedCost P x

/-- Measure-theoretic and differentiability regularity of a multi-task problem: probability laws,
integrability of local costs, differentiability of local costs and pairwise constraints on
`domain`, and strong measurability of stochastic gradients. -/
def IsRegularProblem (P : MultiTaskProblem n d G Ξ) : Prop :=
  (∀ i, IsProbabilityMeasure (P.sampleLaw i)) ∧
  (∀ i, ∀ x ∈ P.domain, Measurable (P.cost i x) ∧ Integrable (P.cost i x) (P.sampleLaw i)) ∧
  (∀ i ξ, ∀ x ∈ P.domain, DifferentiableAt ℝ (fun z ↦ P.cost i z ξ) x) ∧
  (∀ i, ∀ x ∈ P.domain,
    AEStronglyMeasurable (fun ξ ↦ gradient (fun z ↦ P.cost i z ξ) x) (P.sampleLaw i)) ∧
  (∀ e : DirEdge G, ∀ u ∈ P.domain, ∀ v ∈ P.domain,
    DifferentiableAt ℝ (fun z : PairVec d ↦ P.constr e z.fst z.snd) (WithLp.toLp 2 (u, v)))

/-- Domain admissibility hypothesis: `domain` is nonempty, closed, convex, and every point has
norm at most `R / √n` for some `R > 0`. -/
def AssumpA1 (P : MultiTaskProblem n d G Ξ) (R : ℝ) : Prop :=
  P.domain.Nonempty ∧ IsClosed P.domain ∧ Convex ℝ P.domain ∧ 0 < R ∧
    ∀ x ∈ P.domain, ‖x‖ ≤ R / Real.sqrt n

/-- Product domain `{z : PairVec d | z.fst ∈ X ∧ z.snd ∈ X}` for pairwise constraints. -/
def pairDomain {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) : Set (PairVec d) :=
  { z | z.fst ∈ X ∧ z.snd ∈ X }

/-- Membership characterization for `pairDomain`. -/
@[simp, grind =] theorem mem_pairDomain_iff {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {z : PairVec d} : z ∈ pairDomain X ↔ z.fst ∈ X ∧ z.snd ∈ X := Iff.rfl

/-- `pairDomain X` is convex whenever `X` is convex. -/
theorem convex_pairDomain {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex ℝ X) :
    Convex ℝ (pairDomain X) :=
  fun _ hx _ hy _ _ ha hb hab ↦ ⟨hX hx.1 hy.1 ha hb hab, hX hx.2 hy.2 ha hb hab⟩

/-- Convexity hypothesis for local sample costs on `domain` and joint convexity of pairwise
constraints on `pairDomain domain`. -/
def AssumpA2 (P : MultiTaskProblem n d G Ξ) : Prop :=
  (∀ i ξ, ConvexOn ℝ P.domain (fun x ↦ P.cost i x ξ)) ∧
    ∀ e : DirEdge G, ConvexOn ℝ (pairDomain P.domain) (fun z : PairVec d ↦ P.constr e z.fst z.snd)

/-- Gradient bound hypothesis: positive node bounds `G_i` bounding `E[‖∇f_i(x, ξ)‖^2] ≤ G_i^2`,
and positive edge bounds `G_{ij}` bounding `‖∇g_{ij}(u, v)‖ ≤ G_{ij}` on `domain`. -/
def AssumpA3 (P : MultiTaskProblem n d G Ξ) : Prop :=
  (∀ i, 0 < P.objectiveBound i) ∧
  (∀ i, ∀ x ∈ P.domain,
    Integrable (fun ξ ↦ ‖gradient (fun z ↦ P.cost i z ξ) x‖ ^ 2) (P.sampleLaw i) ∧
    ∫ ξ, ‖gradient (fun z ↦ P.cost i z ξ) x‖ ^ 2 ∂P.sampleLaw i ≤ P.objectiveBound i ^ 2) ∧
  (∀ e : DirEdge G, 0 < P.constrGradBound e) ∧
  ∀ e : DirEdge G, ∀ u ∈ P.domain, ∀ v ∈ P.domain,
    ‖gradient (fun z : PairVec d ↦ P.constr e z.fst z.snd) (WithLp.toLp 2 (u, v))‖ ≤
      P.constrGradBound e

/-- Constraint magnitude bound hypothesis: positive `C_{ij}` with `|g_{ij}(u, v)| ≤ C_{ij}` on
`domain`. -/
def AssumpA4 (P : MultiTaskProblem n d G Ξ) : Prop :=
  (∀ e : DirEdge G, 0 < P.constrValBound e) ∧
  ∀ e : DirEdge G, ∀ u ∈ P.domain, ∀ v ∈ P.domain, |P.constr e u v| ≤ P.constrValBound e

/-- Interior ball hypothesis on `domain`: existence of `y₀` and `r > 0` with
`Metric.closedBall y₀ r ⊆ domain`. -/
def AssumpA5 (P : MultiTaskProblem n d G Ξ) (y₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Prop :=
  0 < r ∧ Metric.closedBall y₀ r ⊆ P.domain

/-- Under the interior-ball assumption, the center `y₀` lies in `P.domain`. -/
theorem AssumpA5.center_mem {P : MultiTaskProblem n d G Ξ} {y₀ : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hA5 : AssumpA5 P y₀ r) : y₀ ∈ P.domain :=
  hA5.2 (Metric.mem_closedBall_self hA5.1.le)

/-- In positive local dimension `1 ≤ d`, the interior-ball radius satisfies `r ≤ R / √n`. -/
theorem AssumpA5.radius_le {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    {y₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hd : 1 ≤ d) (hA1 : AssumpA1 P R)
    (hA5 : AssumpA5 P y₀ r) : r ≤ R / Real.sqrt n := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_eq_single ⟨0, hd⟩ (fun k _ hk ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
    · simp [e₀, EuclideanSpace.single, hk]
    · simp [e₀, EuclideanSpace.single]
  have hplus : y₀ + r • e₀ ∈ P.domain := hA5.2 <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hA5.1, he₀, mul_one]
  have hminus : y₀ - r • e₀ ∈ P.domain := hA5.2 <| by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos hA5.1, he₀, mul_one]
  have hdiff : ‖(y₀ + r • e₀) - (y₀ - r • e₀)‖ = 2 * r := by
    rw [show (y₀ + r • e₀) - (y₀ - r • e₀) = (2 * r) • e₀ by rw [mul_smul, two_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hA5.1]), he₀, mul_one]
  have htri := norm_sub_le (y₀ + r • e₀) (y₀ - r • e₀)
  rw [hdiff] at htri
  linarith [hA1.2.2.2.2 _ hplus, hA1.2.2.2.2 _ hminus]

/-- Every stacked vector `x ∈ primalSet P.domain` satisfies `‖x‖ ≤ R`. -/
theorem norm_primalVec_le {P : MultiTaskProblem n d G Ξ} {R : ℝ} (hA1 : AssumpA1 P R)
    {x : PrimalVec n d} (hx : x ∈ primalSet P.domain) : ‖x‖ ≤ R := by
  rw [← sq_le_sq₀ (norm_nonneg x) hA1.2.2.2.1.le, PiLp.norm_sq_eq_of_L2]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sq_nonneg R]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hterm (i : Fin n) : ‖x i‖ ^ 2 ≤ R ^ 2 / (n : ℝ) := by
      have hi := hA1.2.2.2.2 (x i) (hx i)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hi 2
      rwa [div_pow, Real.sq_sqrt hn_pos.le] at hsq
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ _ : Fin n, (R ^ 2 / (n : ℝ)) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) * (R ^ 2 / (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = R ^ 2 := mul_div_cancel₀ _ hn_pos.ne'

/-- Positive node gradient constant when `0 < n` and `AssumpA3 P` holds. -/
theorem gradNormConst_pos {P : MultiTaskProblem n d G Ξ} (hn : 0 < n) (hA3 : AssumpA3 P) :
    0 < gradNormConst P := by
  rw [gradNormConst, Real.sqrt_pos, gradNormSqSum]
  let i₀ : Fin n := ⟨0, hn⟩
  have hterm : 0 < P.objectiveBound i₀ ^ 2 := sq_pos_of_pos (hA3.1 i₀)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (P.objectiveBound i)) (Finset.mem_univ i₀))

private lemma hasFDerivAt_toLp_pair_left (u v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (WithLp.toLp 2 (x, v) : PairVec d))
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))) u :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d))).symm.hasFDerivAt).comp u
    ((hasFDerivAt_id u).prodMk (hasFDerivAt_const v u))

private lemma hasFDerivAt_toLp_pair_right (u v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (WithLp.toLp 2 (u, y) : PairVec d))
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))) v :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d))).symm.hasFDerivAt).comp v
    ((hasFDerivAt_const u v).prodMk (hasFDerivAt_id v))

/-- Left partial differentiability of pairwise constraints on `P.domain`. -/
lemma differentiableAt_constr_left {P : MultiTaskProblem n d G Ξ} (hReg : IsRegularProblem P)
    (e : DirEdge G) {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ P.domain) (hv : v ∈ P.domain) :
    DifferentiableAt ℝ (fun x ↦ P.constr e x v) u := by
  have hfun : (fun x ↦ P.constr e x v) =
      (fun z : PairVec d ↦ P.constr e z.fst z.snd) ∘ fun x ↦ WithLp.toLp 2 (x, v) := rfl
  rw [hfun]
  exact (hReg.2.2.2.2 e u hu v hv).comp u (hasFDerivAt_toLp_pair_left u v).differentiableAt

/-- Right partial differentiability of pairwise constraints on `P.domain`. -/
lemma differentiableAt_constr_right {P : MultiTaskProblem n d G Ξ} (hReg : IsRegularProblem P)
    (e : DirEdge G) {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ P.domain) (hv : v ∈ P.domain) :
    DifferentiableAt ℝ (fun y ↦ P.constr e u y) v := by
  have hfun : (fun y ↦ P.constr e u y) =
      (fun z : PairVec d ↦ P.constr e z.fst z.snd) ∘ fun y ↦ WithLp.toLp 2 (u, y) := rfl
  rw [hfun]
  exact (hReg.2.2.2.2 e u hu v hv).comp v (hasFDerivAt_toLp_pair_right u v).differentiableAt

/-- Left component of the joint gradient of `P.constr e` equals the partial gradient in `x`. -/
theorem gradient_constr_fst {P : MultiTaskProblem n d G Ξ} (hReg : IsRegularProblem P)
    (e : DirEdge G) {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ P.domain) (hv : v ∈ P.domain) :
    (gradient (fun z : PairVec d ↦ P.constr e z.fst z.snd) (WithLp.toLp 2 (u, v))).fst =
      gradient (fun x ↦ P.constr e x v) u := by
  have hd := hReg.2.2.2.2 e u hu v hv
  have hfun : (fun x ↦ P.constr e x v) =
      (fun z : PairVec d ↦ P.constr e z.fst z.snd) ∘ fun x ↦ WithLp.toLp 2 (x, v) := rfl
  have hcomp : HasFDerivAt (fun x ↦ P.constr e x v)
      ((fderiv ℝ (fun z : PairVec d ↦ P.constr e z.fst z.snd) (WithLp.toLp 2 (u, v))).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))))
      u := by
    rw [hfun]
    exact hd.hasFDerivAt.comp u (hasFDerivAt_toLp_pair_left u v)
  refine ext_inner_right ℝ fun w ↦ ?_
  have hf1 : ⟪gradient (fun x ↦ P.constr e x v) u, w⟫_ℝ =
      fderiv ℝ (fun x ↦ P.constr e x v) u w := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  have hf2 : ⟪(gradient (fun z : PairVec d ↦ P.constr e z.fst z.snd) (WithLp.toLp 2 (u, v))).fst,
        w⟫_ℝ =
      fderiv ℝ (fun z : PairVec d ↦ P.constr e z.fst z.snd) (WithLp.toLp 2 (u, v))
        (WithLp.toLp 2 (w, 0)) := by
    have hpair : ⟪gradient (fun z : PairVec d ↦ P.constr e z.fst z.snd) (WithLp.toLp 2 (u, v)),
        (WithLp.toLp 2 (w, 0) : PairVec d)⟫_ℝ =
        ⟪(gradient (fun z : PairVec d ↦ P.constr e z.fst z.snd) (WithLp.toLp 2 (u, v))).fst,
          w⟫_ℝ := by
      rw [WithLp.prod_inner_apply]
      simp
    rw [← hpair, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  rw [hf2, hf1, hcomp.fderiv]
  rfl

/-- Right component of the joint gradient of `P.constr e` equals the partial gradient in `y`. -/
theorem gradient_constr_snd {P : MultiTaskProblem n d G Ξ} (hReg : IsRegularProblem P)
    (e : DirEdge G) {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ P.domain) (hv : v ∈ P.domain) :
    (gradient (fun z : PairVec d ↦ P.constr e z.fst z.snd) (WithLp.toLp 2 (u, v))).snd =
      gradient (fun y ↦ P.constr e u y) v := by
  have hd := hReg.2.2.2.2 e u hu v hv
  have hfun : (fun y ↦ P.constr e u y) =
      (fun z : PairVec d ↦ P.constr e z.fst z.snd) ∘ fun y ↦ WithLp.toLp 2 (u, y) := rfl
  have hcomp : HasFDerivAt (fun y ↦ P.constr e u y)
      ((fderiv ℝ (fun z : PairVec d ↦ P.constr e z.fst z.snd) (WithLp.toLp 2 (u, v))).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))))
      v := by
    rw [hfun]
    exact hd.hasFDerivAt.comp v (hasFDerivAt_toLp_pair_right u v)
  refine ext_inner_right ℝ fun w ↦ ?_
  have hf1 : ⟪gradient (fun y ↦ P.constr e u y) v, w⟫_ℝ =
      fderiv ℝ (fun y ↦ P.constr e u y) v w := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  have hf2 : ⟪(gradient (fun z : PairVec d ↦ P.constr e z.fst z.snd) (WithLp.toLp 2 (u, v))).snd,
        w⟫_ℝ =
      fderiv ℝ (fun z : PairVec d ↦ P.constr e z.fst z.snd) (WithLp.toLp 2 (u, v))
        (WithLp.toLp 2 (0, w)) := by
    have hpair : ⟪gradient (fun z : PairVec d ↦ P.constr e z.fst z.snd) (WithLp.toLp 2 (u, v)),
        (WithLp.toLp 2 (0, w) : PairVec d)⟫_ℝ =
        ⟪(gradient (fun z : PairVec d ↦ P.constr e z.fst z.snd) (WithLp.toLp 2 (u, v))).snd,
          w⟫_ℝ := by
      rw [WithLp.prod_inner_apply]
      simp
    rw [← hpair, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  rw [hf2, hf1, hcomp.fderiv]
  rfl

/-- Under `IsSymmetricConstr P`, the second-argument gradient on `e.swap` equals the
first-argument gradient on `e`. -/
theorem gradient_constr_swap_right {P : MultiTaskProblem n d G Ξ} (hSymm : IsSymmetricConstr P)
    (e : DirEdge G) (u v : EuclideanSpace ℝ (Fin d)) :
    gradient (fun x ↦ P.constr e.swap v x) u = gradient (fun x ↦ P.constr e x v) u := by
  simp_rw [hSymm e v]

end ProblemProps
end ProblemAndAssumptions

/-! ### 4. Projection Non-Expansiveness, Convexity, and Cost Difference Bounds -/

section FactsAndInequalities

/-- Projection distance contraction: for any set `A` in a Hilbert space and `x ∈ A`,
`‖x - Optimization.metricProj A y‖ ≤ ‖x - y‖`. -/
theorem fact1_proj_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : Set H} {x y : H} (hx : x ∈ A) :
    ‖x - Optimization.metricProj A y‖ ≤ ‖x - y‖ := by
  simpa only [Optimization.metricProj_eq_self hx, NNReal.coe_one, one_mul] using
    (Optimization.lipschitzWith_one_metricProj A).norm_sub_le x y

/-- Squared projection distance contraction for `Optimization.metricProj A`. -/
theorem fact1_proj_bound_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : Set H} {x y : H} (hx : x ∈ A) :
    ‖x - Optimization.metricProj A y‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (fact1_proj_bound hx) 2

/-- Local tangent lower bound for a differentiable convex function on a convex set `s`: for
`x, y ∈ s`, `⟪gradient u x, y - x⟫_ℝ ≤ u y - u x`. -/
theorem local_convexOn_inner_gradient_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {s : Set E} {u : E → ℝ} (hu : ConvexOn ℝ s u)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hd : DifferentiableAt ℝ u x) :
    ⟪gradient u x, y - x⟫_ℝ ≤ u y - u x := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ s := fun t ht ↦ by
    rw [AffineMap.lineMap_apply_module]
    exact hu.1 hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hconv : ConvexOn ℝ (Set.Icc 0 1) fun t : ℝ ↦ u (AffineMap.lineMap x y t) :=
    (hu.comp_affineMap (AffineMap.lineMap x y)).subset hseg (convex_Icc 0 1)
  have hderiv : HasDerivAt (fun t : ℝ ↦ u (AffineMap.lineMap x y t))
      (fderiv ℝ u x (y - x)) (0 : ℝ) := by
    have hd' : HasFDerivAt u (fderiv ℝ u x) (AffineMap.lineMap x y (0 : ℝ)) := by
      simpa only [AffineMap.lineMap_apply_zero] using hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap
  have hslope := ConvexOn.le_slope_of_hasDerivAt hconv (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hderiv
  rw [slope_def_field, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, sub_zero,
    div_one] at hslope
  have hinner : ⟪gradient u x, y - x⟫_ℝ = fderiv ℝ u x (y - x) := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  rwa [hinner]

section ProblemBounds
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*}
  [∀ i, MeasurableSpace (Ξ i)]

/-- Convexity of each expected node cost `expectedNodeCost P i` on `P.domain`. -/
theorem expectedNodeCost_convexOn {P : MultiTaskProblem n d G Ξ}
    (hconv : Convex ℝ P.domain) (hA2 : AssumpA2 P) (hReg : IsRegularProblem P) (i : Fin n) :
    ConvexOn ℝ P.domain (expectedNodeCost P i) := by
  refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ P.domain := hconv hx hy ha hb hab
  have hpt (ξ : Ξ i) : P.cost i (a • x + b • y) ξ ≤ a * P.cost i x ξ + b * P.cost i y ξ :=
    (hA2.1 i ξ).2 hx hy ha hb hab
  have hix : Integrable (P.cost i x) (P.sampleLaw i) := (hReg.2.1 i x hx).2
  have hiy : Integrable (P.cost i y) (P.sampleLaw i) := (hReg.2.1 i y hy).2
  have hixy : Integrable (P.cost i (a • x + b • y)) (P.sampleLaw i) := (hReg.2.1 i _ hxy).2
  have hsum_int : Integrable (fun ξ ↦ a * P.cost i x ξ + b * P.cost i y ξ) (P.sampleLaw i) :=
    (hix.const_mul a).add (hiy.const_mul b)
  have hint := integral_mono hixy hsum_int hpt
  rw [integral_add (hix.const_mul a) (hiy.const_mul b), integral_const_mul,
    integral_const_mul] at hint
  exact hint

/-- Convexity of the aggregate expected cost `expectedCost P` on `primalSet P.domain`. -/
theorem expectedCost_convexOn {P : MultiTaskProblem n d G Ξ}
    (hconv : Convex ℝ P.domain) (hA2 : AssumpA2 P) (hReg : IsRegularProblem P) :
    ConvexOn ℝ (primalSet P.domain) (expectedCost P) := by
  refine ⟨convex_primalSet hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [expectedCost_def, smul_eq_mul]
  calc ∑ i : Fin n, expectedNodeCost P i ((a • x + b • y) i)
      = ∑ i : Fin n, expectedNodeCost P i (a • x i + b • y i) := rfl
    _ ≤ ∑ i : Fin n, (a * expectedNodeCost P i (x i) + b * expectedNodeCost P i (y i)) :=
        Finset.sum_le_sum fun i _ ↦
          (expectedNodeCost_convexOn hconv hA2 hReg i).2 (hx i) (hy i) ha hb hab
    _ = a * ∑ i : Fin n, expectedNodeCost P i (x i) +
          b * ∑ i : Fin n, expectedNodeCost P i (y i) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- Lipschitz continuity of pairwise constraint `P.constr e` on `domain × domain` with
constant `P.constrGradBound e`. -/
theorem constr_lipschitzOn {P : MultiTaskProblem n d G Ξ} (hA2 : AssumpA2 P) (hA3 : AssumpA3 P)
    (hReg : IsRegularProblem P) (e : DirEdge G) {u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin d)}
    (hu₁ : u₁ ∈ P.domain) (hu₂ : u₂ ∈ P.domain) (hv₁ : v₁ ∈ P.domain) (hv₂ : v₂ ∈ P.domain) :
    |P.constr e u₁ v₁ - P.constr e u₂ v₂| ≤
      P.constrGradBound e * ‖(WithLp.toLp 2 (u₁ - u₂, v₁ - v₂) : PairVec d)‖ := by
  let h : PairVec d → ℝ := fun z ↦ P.constr e z.fst z.snd
  let z₁ : PairVec d := WithLp.toLp 2 (u₁, v₁)
  let z₂ : PairVec d := WithLp.toLp 2 (u₂, v₂)
  have hz₁ : z₁ ∈ pairDomain P.domain := ⟨hu₁, hv₁⟩
  have hz₂ : z₂ ∈ pairDomain P.domain := ⟨hu₂, hv₂⟩
  have h1 := local_convexOn_inner_gradient_sub_le (hA2.2 e) hz₁ hz₂ (hReg.2.2.2.2 e u₁ hu₁ v₁ hv₁)
  have h2 := local_convexOn_inner_gradient_sub_le (hA2.2 e) hz₂ hz₁ (hReg.2.2.2.2 e u₂ hu₂ v₂ hv₂)
  change ⟪gradient h z₁, z₂ - z₁⟫_ℝ ≤ P.constr e u₂ v₂ - P.constr e u₁ v₁ at h1
  change ⟪gradient h z₂, z₁ - z₂⟫_ℝ ≤ P.constr e u₁ v₁ - P.constr e u₂ v₂ at h2
  have hcs1 : -⟪gradient h z₁, z₂ - z₁⟫_ℝ ≤ P.constrGradBound e * ‖z₁ - z₂‖ := by
    calc -⟪gradient h z₁, z₂ - z₁⟫_ℝ
        = ⟪gradient h z₁, z₁ - z₂⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      _ ≤ ‖gradient h z₁‖ * ‖z₁ - z₂‖ := real_inner_le_norm _ _
      _ ≤ P.constrGradBound e * ‖z₁ - z₂‖ :=
          mul_le_mul_of_nonneg_right (hA3.2.2.2 e u₁ hu₁ v₁ hv₁) (norm_nonneg _)
  have hcs2 : -⟪gradient h z₂, z₁ - z₂⟫_ℝ ≤ P.constrGradBound e * ‖z₁ - z₂‖ := by
    calc -⟪gradient h z₂, z₁ - z₂⟫_ℝ
        ≤ ‖gradient h z₂‖ * ‖-(z₁ - z₂)‖ := by
            simpa [neg_sub] using real_inner_le_norm (gradient h z₂) (z₂ - z₁)
      _ = ‖gradient h z₂‖ * ‖z₁ - z₂‖ := by rw [norm_neg]
      _ ≤ P.constrGradBound e * ‖z₁ - z₂‖ :=
          mul_le_mul_of_nonneg_right (hA3.2.2.2 e u₂ hu₂ v₂ hv₂) (norm_nonneg _)
  have hdiff : z₁ - z₂ = WithLp.toLp 2 (u₁ - u₂, v₁ - v₂) := rfl
  rw [← hdiff]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Pointwise sample-cost difference bound from local convexity and differentiability. -/
theorem abs_cost_sub_le {P : MultiTaskProblem n d G Ξ} (hA2 : AssumpA2 P)
    (hReg : IsRegularProblem P) {i : Fin n} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ P.domain) (hv : v ∈ P.domain) (ξ : Ξ i) :
    |P.cost i u ξ - P.cost i v ξ| ≤
      (‖gradient (fun z ↦ P.cost i z ξ) u‖ + ‖gradient (fun z ↦ P.cost i z ξ) v‖) *
        ‖u - v‖ := by
  have h1 : ⟪gradient (fun z ↦ P.cost i z ξ) u, v - u⟫_ℝ ≤ P.cost i v ξ - P.cost i u ξ :=
    local_convexOn_inner_gradient_sub_le (hA2.1 i ξ) hu hv (hReg.2.2.1 i ξ u hu)
  have h2 : ⟪gradient (fun z ↦ P.cost i z ξ) v, u - v⟫_ℝ ≤ P.cost i u ξ - P.cost i v ξ :=
    local_convexOn_inner_gradient_sub_le (hA2.1 i ξ) hv hu (hReg.2.2.1 i ξ v hv)
  have hg1 : -⟪gradient (fun z ↦ P.cost i z ξ) u, v - u⟫_ℝ ≤
      ‖gradient (fun z ↦ P.cost i z ξ) u‖ * ‖u - v‖ := by
    rw [← inner_neg_right, neg_sub]
    exact real_inner_le_norm _ _
  have hg2 : -⟪gradient (fun z ↦ P.cost i z ξ) v, u - v⟫_ℝ ≤
      ‖gradient (fun z ↦ P.cost i z ξ) v‖ * ‖u - v‖ := by
    calc -⟪gradient (fun z ↦ P.cost i z ξ) v, u - v⟫_ℝ
        = ⟪gradient (fun z ↦ P.cost i z ξ) v, v - u⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      _ ≤ ‖gradient (fun z ↦ P.cost i z ξ) v‖ * ‖v - u‖ := real_inner_le_norm _ _
      _ = ‖gradient (fun z ↦ P.cost i z ξ) v‖ * ‖u - v‖ := by rw [norm_sub_rev]
  have hnn1 : 0 ≤ ‖gradient (fun z ↦ P.cost i z ξ) u‖ * ‖u - v‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnn2 : 0 ≤ ‖gradient (fun z ↦ P.cost i z ξ) v‖ * ‖u - v‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [add_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma integrable_of_sq_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h : Ω → ℝ} (hm : AEStronglyMeasurable h μ)
    (hsq : Integrable (fun ω ↦ h ω ^ 2) μ) : Integrable h μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hsq) hm ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  change |h ω| ≤ 1 + h ω ^ 2
  nlinarith [abs_nonneg (h ω), sq_abs (h ω)]

private lemma integral_sq_bound_of_integral_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {h : Ω → ℝ}
    (hm : AEStronglyMeasurable h μ) (hsq : Integrable (fun ω ↦ h ω ^ 2) μ)
    {B : ℝ} (hB : 0 ≤ B) (hle : ∫ ω, h ω ^ 2 ∂μ ≤ B ^ 2) :
    ∫ ω, h ω ∂μ ≤ B := by
  have hint := integrable_of_sq_integrable hm hsq
  set m := ∫ ω, h ω ∂μ
  have hnn : 0 ≤ ∫ ω, (h ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : ∫ ω, (h ω - m) ^ 2 ∂μ = ∫ ω, h ω ^ 2 ∂μ - m ^ 2 := by
    have hcongr : (fun ω ↦ (h ω - m) ^ 2) = fun ω ↦ (h ω ^ 2 - 2 * m * h ω) + m ^ 2 := by
      ext ω; ring
    have hsub_int : Integrable (fun ω ↦ h ω ^ 2 - 2 * m * h ω) μ :=
      hsq.sub (hint.const_mul (2 * m))
    rw [hcongr, integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hsq (hint.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change ∫ ω, h ω ^ 2 ∂μ - 2 * m * m + m ^ 2 = ∫ ω, h ω ^ 2 ∂μ - m ^ 2
    ring
  rw [hexpand] at hnn
  have hm_sq : m ^ 2 ≤ B ^ 2 := by linarith
  exact (abs_le_of_sq_le_sq' hm_sq hB).2

private lemma sum_objectiveBound_mul_le (P : MultiTaskProblem n d G Ξ) (x y : PrimalVec n d) :
    ∑ i : Fin n, P.objectiveBound i * ‖x i - y i‖ ≤ gradNormConst P * ‖x - y‖ := by
  let gVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 P.objectiveBound
  let dVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ ‖x i - y i‖
  have hgNorm : ‖gVec‖ = gradNormConst P := by
    rw [gradNormConst, gradNormSqSum, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖P.objectiveBound i‖ ^ 2 = P.objectiveBound i ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  have hdNorm : ‖dVec‖ = ‖x - y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖‖x i - y i‖‖ ^ 2 = ‖x i - y i‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  have hinn : ⟪gVec, dVec⟫_ℝ = ∑ i : Fin n, P.objectiveBound i * ‖x i - y i‖ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪P.objectiveBound i, ‖x i - y i‖⟫_ℝ = P.objectiveBound i * ‖x i - y i‖
    rw [real_inner_comm]; rfl
  rw [← hinn, ← hgNorm, ← hdNorm]
  exact real_inner_le_norm gVec dVec

/-- Global Lipschitz bound `|F(x) - F(y)| ≤ 2 * G * ‖x - y‖` on `primalSet P.domain`. -/
theorem abs_expectedCost_sub_le {P : MultiTaskProblem n d G Ξ} (hA2 : AssumpA2 P)
    (hA3 : AssumpA3 P) (hReg : IsRegularProblem P) {x y : PrimalVec n d}
    (hx : x ∈ primalSet P.domain) (hy : y ∈ primalSet P.domain) :
    |expectedCost P x - expectedCost P y| ≤ 2 * gradNormConst P * ‖x - y‖ := by
  have hnode (i : Fin n) :
      |expectedNodeCost P i (x i) - expectedNodeCost P i (y i)| ≤
        2 * P.objectiveBound i * ‖x i - y i‖ := by
    have hprob := hReg.1 i
    have hix := (hReg.2.1 i (x i) (hx i)).2
    have hiy := (hReg.2.1 i (y i) (hy i)).2
    have hgx_int := integrable_of_sq_integrable (hReg.2.2.2.1 i (x i) (hx i)).norm
      (hA3.2.1 i (x i) (hx i)).1
    have hgy_int := integrable_of_sq_integrable (hReg.2.2.2.1 i (y i) (hy i)).norm
      (hA3.2.1 i (y i) (hy i)).1
    have hgx := integral_sq_bound_of_integral_norm_sq
      (hReg.2.2.2.1 i (x i) (hx i)).norm (hA3.2.1 i (x i) (hx i)).1 (hA3.1 i).le
      (hA3.2.1 i (x i) (hx i)).2
    have hgy := integral_sq_bound_of_integral_norm_sq
      (hReg.2.2.2.1 i (y i) (hy i)).norm (hA3.2.1 i (y i) (hy i)).1 (hA3.1 i).le
      (hA3.2.1 i (y i) (hy i)).2
    have hrhs_int : Integrable (fun ξ ↦
        (‖gradient (fun z ↦ P.cost i z ξ) (x i)‖ +
          ‖gradient (fun z ↦ P.cost i z ξ) (y i)‖) * ‖x i - y i‖) (P.sampleLaw i) :=
      (hgx_int.add hgy_int).mul_const _
    calc |expectedNodeCost P i (x i) - expectedNodeCost P i (y i)|
        = |∫ ξ, (P.cost i (x i) ξ - P.cost i (y i) ξ) ∂P.sampleLaw i| := by
            rw [expectedNodeCost_def, expectedNodeCost_def, ← integral_sub hix hiy]
      _ ≤ ∫ ξ, |P.cost i (x i) ξ - P.cost i (y i) ξ| ∂P.sampleLaw i :=
            abs_integral_le_integral_abs
      _ ≤ ∫ ξ, (‖gradient (fun z ↦ P.cost i z ξ) (x i)‖ +
            ‖gradient (fun z ↦ P.cost i z ξ) (y i)‖) * ‖x i - y i‖ ∂P.sampleLaw i :=
            integral_mono (hix.sub hiy).abs hrhs_int fun ξ ↦
              abs_cost_sub_le hA2 hReg (hx i) (hy i) ξ
      _ = ((∫ ξ, ‖gradient (fun z ↦ P.cost i z ξ) (x i)‖ ∂P.sampleLaw i) +
            (∫ ξ, ‖gradient (fun z ↦ P.cost i z ξ) (y i)‖ ∂P.sampleLaw i)) * ‖x i - y i‖ := by
            rw [integral_mul_const, integral_add hgx_int hgy_int]
      _ ≤ (P.objectiveBound i + P.objectiveBound i) * ‖x i - y i‖ :=
            mul_le_mul_of_nonneg_right (add_le_add hgx hgy) (norm_nonneg _)
      _ = 2 * P.objectiveBound i * ‖x i - y i‖ := by ring
  calc |expectedCost P x - expectedCost P y|
      = |∑ i : Fin n, (expectedNodeCost P i (x i) - expectedNodeCost P i (y i))| := by
          simp [expectedCost_def, Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin n, |expectedNodeCost P i (x i) - expectedNodeCost P i (y i)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, 2 * P.objectiveBound i * ‖x i - y i‖ :=
          Finset.sum_le_sum fun i _ ↦ hnode i
    _ = 2 * ∑ i : Fin n, P.objectiveBound i * ‖x i - y i‖ := by
          simp [Finset.mul_sum, mul_assoc]
    _ ≤ 2 * gradNormConst P * ‖x - y‖ := by
          linarith [sum_objectiveBound_mul_le P x y]

/-- One-sided objective lower bound `expectedCost P x - expectedCost P y ≥ - 2 * G * R` on
`primalSet P.domain`. -/
theorem fact3_F_diff_bound_nonneg {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hReg : IsRegularProblem P)
    {x y : PrimalVec n d} (hx : x ∈ primalSet P.domain) (hy : y ∈ primalSet P.domain) :
    -(2 * gradNormConst P * R) ≤ expectedCost P x - expectedCost P y := by
  have hnode (i : Fin n) :
      -(P.objectiveBound i * ‖x i - y i‖) ≤
        expectedNodeCost P i (x i) - expectedNodeCost P i (y i) := by
    have hprob := hReg.1 i
    have hix := (hReg.2.1 i (x i) (hx i)).2
    have hiy := (hReg.2.1 i (y i) (hy i)).2
    have hgy_int := integrable_of_sq_integrable (hReg.2.2.2.1 i (y i) (hy i)).norm
      (hA3.2.1 i (y i) (hy i)).1
    have hgy := integral_sq_bound_of_integral_norm_sq
      (hReg.2.2.2.1 i (y i) (hy i)).norm (hA3.2.1 i (y i) (hy i)).1 (hA3.1 i).le
      (hA3.2.1 i (y i) (hy i)).2
    have hpt (ξ : Ξ i) :
        -(‖gradient (fun z ↦ P.cost i z ξ) (y i)‖ * ‖x i - y i‖) ≤
          P.cost i (x i) ξ - P.cost i (y i) ξ := by
      have htan := local_convexOn_inner_gradient_sub_le (hA2.1 i ξ) (hy i) (hx i)
        (hReg.2.2.1 i ξ (y i) (hy i))
      have hcs : -⟪gradient (fun z ↦ P.cost i z ξ) (y i), x i - y i⟫_ℝ ≤
          ‖gradient (fun z ↦ P.cost i z ξ) (y i)‖ * ‖x i - y i‖ := by
        rw [← inner_neg_right, neg_sub]
        calc ⟪gradient (fun z ↦ P.cost i z ξ) (y i), y i - x i⟫_ℝ
            ≤ ‖gradient (fun z ↦ P.cost i z ξ) (y i)‖ * ‖y i - x i‖ := real_inner_le_norm _ _
          _ = ‖gradient (fun z ↦ P.cost i z ξ) (y i)‖ * ‖x i - y i‖ := by rw [norm_sub_rev]
      linarith
    have hint := integral_mono (hgy_int.mul_const (‖x i - y i‖)).neg (hix.sub hiy) hpt
    change ∫ ξ, -(‖gradient (fun z ↦ P.cost i z ξ) (y i)‖ * ‖x i - y i‖) ∂P.sampleLaw i ≤
      ∫ ξ, (P.cost i (x i) ξ - P.cost i (y i) ξ) ∂P.sampleLaw i at hint
    rw [integral_neg, integral_mul_const, integral_sub hix hiy] at hint
    have hmul : (∫ ξ, ‖gradient (fun z ↦ P.cost i z ξ) (y i)‖ ∂P.sampleLaw i) * ‖x i - y i‖ ≤
        P.objectiveBound i * ‖x i - y i‖ :=
      mul_le_mul_of_nonneg_right hgy (norm_nonneg _)
    rw [expectedNodeCost_def, expectedNodeCost_def]
    linarith
  have hsum : -(∑ i : Fin n, P.objectiveBound i * ‖x i - y i‖) ≤
      expectedCost P x - expectedCost P y := by
    rw [expectedCost_def, expectedCost_def, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hnode i
  have hnorm : ‖x - y‖ ≤ 2 * R := by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ R + R := add_le_add (norm_primalVec_le hA1 hx) (norm_primalVec_le hA1 hy)
      _ = 2 * R := by ring
  have hprod : gradNormConst P * ‖x - y‖ ≤ 2 * gradNormConst P * R := by
    calc gradNormConst P * ‖x - y‖ ≤ gradNormConst P * (2 * R) :=
          mul_le_mul_of_nonneg_left hnorm (gradNormConst_nonneg P)
      _ = 2 * gradNormConst P * R := by ring
  linarith [sum_objectiveBound_mul_le P x y]

/-- Strict deterministic objective lower bound over `primalSet P.domain`:
`expectedCost P x - expectedCost P xStar > -4 * G * R`. -/
theorem fact3_F_diff_bound {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hn : 0 < n) (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P)
    (hReg : IsRegularProblem P) {x xStar : PrimalVec n d}
    (hx : x ∈ primalSet P.domain) (hxStar : xStar ∈ primalSet P.domain) :
    -(4 * gradNormConst P * R) < expectedCost P x - expectedCost P xStar := by
  have hge := fact3_F_diff_bound_nonneg hA1 hA2 hA3 hReg hx hxStar
  have hpos : 0 < gradNormConst P * R := mul_pos (gradNormConst_pos hn hA3) hA1.2.2.2.1
  linarith

/-- Stochastic expectation lower bound over `primalSet P.domain`:
`∫ ω, expectedCost P (X ω) ∂μ - expectedCost P xStar > -4 * G * R`. -/
theorem fact3_integral_F_diff_bound {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hn : 0 < n) (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P)
    (hReg : IsRegularProblem P) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → PrimalVec n d}
    (hX_mem : ∀ᵐ ω ∂μ, X ω ∈ primalSet P.domain)
    (hX_int : Integrable (fun ω ↦ expectedCost P (X ω)) μ)
    {xStar : PrimalVec n d} (hxStar : xStar ∈ primalSet P.domain) :
    -(4 * gradNormConst P * R) < (∫ ω, expectedCost P (X ω) ∂μ) - expectedCost P xStar := by
  have hae : ∀ᵐ ω ∂μ, -(2 * gradNormConst P * R) ≤
      expectedCost P (X ω) - expectedCost P xStar := by
    filter_upwards [hX_mem] with ω hω
    exact fact3_F_diff_bound_nonneg hA1 hA2 hA3 hReg hω hxStar
  have hint := integral_mono_ae (integrable_const _) (hX_int.sub (integrable_const _)) hae
  rw [integral_const, probReal_univ, one_smul] at hint
  change -(2 * gradNormConst P * R) ≤
    ∫ ω, (expectedCost P (X ω) - expectedCost P xStar) ∂μ at hint
  rw [integral_sub hX_int (integrable_const _), integral_const, probReal_univ, one_smul] at hint
  have hpos : 0 < gradNormConst P * R := mul_pos (gradNormConst_pos hn hA3) hA1.2.2.2.1
  linarith

end ProblemBounds
end FactsAndInequalities

/-! ### 5. Concrete Non-Degenerate Intended-Domain Witness -/

section ConcreteWitness

/-- Unit slope vector `(1, 0)` used in the benchmark QCQP objective. -/
def witnessSlopeVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℝ), 0]

private lemma norm_witnessSlopeVec_sq : ‖witnessSlopeVec‖ ^ 2 = 1 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  change ‖(1 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 1
  norm_num

private lemma norm_witnessSlopeVec : ‖witnessSlopeVec‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_witnessSlopeVec_sq]

/-- Concrete 2-node, 2-dimensional QCQP benchmark on the complete graph `K₂` with closed-ball
domain `B(0, 2)`, quadratic local costs `‖x‖^2 + ⟪e₀, x⟫`, and coupling constraints
`‖u - v‖^2 - 1 ≤ 0`. -/
noncomputable def qcqpWitnessProblem :
    MultiTaskProblem 2 2 (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Unit) where
  domain := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
  sampleLaw _ := Measure.dirac ()
  cost _ x _ := ‖x‖ ^ 2 + ⟪witnessSlopeVec, x⟫_ℝ
  constr _ u v := ‖u - v‖ ^ 2 - 1
  objectiveBound _ := 5
  constrGradBound _ := 12
  constrValBound _ := 15

/-- Explicit global optimizer `xStar` for `qcqpWitnessProblem`: both nodes take `- (1/2) • e₀`. -/
noncomputable def qcqpWitnessOptimal : PrimalVec 2 2 :=
  WithLp.toLp 2 fun _ : Fin 2 ↦ (-((1 / 2 : ℝ) • witnessSlopeVec))

@[simp, grind =] theorem qcqpWitnessProblem_domain :
    qcqpWitnessProblem.domain = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := rfl
@[simp, grind =] theorem qcqpWitnessProblem_sampleLaw (i : Fin 2) :
    qcqpWitnessProblem.sampleLaw i = Measure.dirac () := rfl
@[simp, grind =] theorem qcqpWitnessProblem_cost (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2))
    (ξ : Unit) : qcqpWitnessProblem.cost i x ξ = ‖x‖ ^ 2 + ⟪witnessSlopeVec, x⟫_ℝ := rfl
@[simp, grind =] theorem qcqpWitnessProblem_constr (e : DirEdge (⊤ : SimpleGraph (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) : qcqpWitnessProblem.constr e u v = ‖u - v‖ ^ 2 - 1 := rfl
@[simp, grind =] theorem qcqpWitnessProblem_objectiveBound (i : Fin 2) :
    qcqpWitnessProblem.objectiveBound i = 5 := rfl
@[simp, grind =] theorem qcqpWitnessProblem_constrGradBound
    (e : DirEdge (⊤ : SimpleGraph (Fin 2))) : qcqpWitnessProblem.constrGradBound e = 12 := rfl
@[simp, grind =] theorem qcqpWitnessProblem_constrValBound
    (e : DirEdge (⊤ : SimpleGraph (Fin 2))) : qcqpWitnessProblem.constrValBound e = 15 := rfl
@[simp, grind =] theorem qcqpWitnessOptimal_apply (i : Fin 2) :
    qcqpWitnessOptimal i = -((1 / 2 : ℝ) • witnessSlopeVec) := rfl

private lemma convexOn_univ_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul]
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 =
      (a * b) * ‖x - y‖ ^ 2 := by
    have ha' : a * (1 - a) = a * b := by rw [← hab]; ring
    have hb' : b * (1 - b) = a * b := by rw [← hab]; ring
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb, inner_smul_left, inner_smul_right, conj_trivial,
      norm_sub_sq_real]
    have ha_sq : a ^ 2 = a - a * b := by nlinarith
    have hb_sq : b ^ 2 = b - a * b := by nlinarith
    nlinarith [real_inner_comm x y]
  have hnonneg : 0 ≤ (a * b) * ‖x - y‖ ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private lemma hasGradientAt_qcqp_cost (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z ↦ ‖z‖ ^ 2 + ⟪witnessSlopeVec, z⟫_ℝ)
      ((2 : ℝ) • x + witnessSlopeVec) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪witnessSlopeVec, z⟫_ℝ)
      (innerSL ℝ witnessSlopeVec) x :=
    (innerSL ℝ witnessSlopeVec).hasFDerivAt
  have hsum := h1.add h2
  convert hsum using 1
  ext w
  simp [map_add, two_smul]

private lemma hasGradientAt_qcqp_constr (z : PairVec 2) :
    HasGradientAt (fun w : PairVec 2 ↦ ‖w.fst - w.snd‖ ^ 2 - 1)
      (WithLp.toLp 2 ((2 : ℝ) • (z.fst - z.snd), -((2 : ℝ) • (z.fst - z.snd)))) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let diffL : PairVec 2 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) -
      WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  have hdiff : HasFDerivAt (fun w : PairVec 2 ↦ diffL w) diffL z := diffL.hasFDerivAt
  have hsq : HasFDerivAt (fun w : PairVec 2 ↦ ‖w.fst - w.snd‖ ^ 2 - 1)
      (2 • (innerSL ℝ (diffL z)).comp diffL) z := by
    simpa [diffL] using hdiff.norm_sq.sub_const (1 : ℝ)
  have hdual : InnerProductSpace.toDual ℝ (PairVec 2)
      (WithLp.toLp 2 ((2 : ℝ) • (z.fst - z.snd), -((2 : ℝ) • (z.fst - z.snd)))) =
      2 • (innerSL ℝ (diffL z)).comp diffL := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, diffL,
      smul_apply, ContinuousLinearMap.comp_apply, sub_apply, WithLp.fstL_apply,
      WithLp.sndL_apply, innerSL_apply_apply, inner_neg_left, inner_smul_left,
      inner_sub_right, nsmul_eq_mul, Nat.cast_ofNat]
    change (2 : ℝ) * ⟪z.fst - z.snd, v.fst⟫_ℝ + -((2 : ℝ) * ⟪z.fst - z.snd, v.snd⟫_ℝ) =
      (2 : ℝ) * (⟪z.fst - z.snd, v.fst⟫_ℝ - ⟪z.fst - z.snd, v.snd⟫_ℝ)
    ring
  rw [hdual]
  exact hsq

/-- Joint intended-domain witness showing that `qcqpWitnessProblem` simultaneously satisfies
symmetry, regularity, all standing assumptions, optimality at `qcqpWitnessOptimal`, and
`IsCompressionOp` with the randomized coordinate sparsifier `randCoordComp 2`. -/
theorem qcqpWitnessProblem_joint_witness :
    IsSymmetricConstr qcqpWitnessProblem ∧
    IsRegularProblem qcqpWitnessProblem ∧
    AssumpA1 qcqpWitnessProblem 3 ∧
    AssumpA2 qcqpWitnessProblem ∧
    AssumpA3 qcqpWitnessProblem ∧
    AssumpA4 qcqpWitnessProblem ∧
    AssumpA5 qcqpWitnessProblem 0 2 ∧
    IsOptimal qcqpWitnessProblem qcqpWitnessOptimal ∧
    IsCompressionOp (uniformFinMeasure 2) (1 / 2) (randCoordComp 2) := by
  have hSymm : IsSymmetricConstr qcqpWitnessProblem := fun _ u v ↦ by
    change ‖u - v‖ ^ 2 - 1 = ‖v - u‖ ^ 2 - 1
    rw [norm_sub_rev]
  have hReg : IsRegularProblem qcqpWitnessProblem := by
    refine ⟨fun _ ↦ by dsimp only [qcqpWitnessProblem]; exact Measure.dirac.isProbabilityMeasure,
      fun _ x _ ↦ ?_, fun _ _ x _ ↦ ?_, fun _ x _ ↦ ?_, fun _ u _ v _ ↦ ?_⟩
    · dsimp only [qcqpWitnessProblem]; exact ⟨measurable_const, Integrable.of_finite⟩
    · exact (hasGradientAt_qcqp_cost x).differentiableAt
    · dsimp only [qcqpWitnessProblem]; exact aestronglyMeasurable_const
    · exact (hasGradientAt_qcqp_constr (WithLp.toLp 2 (u, v))).differentiableAt
  have hA1 : AssumpA1 qcqpWitnessProblem 3 := by
    refine ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩, Metric.isClosed_closedBall,
      convex_closedBall _ _, by norm_num, fun x hx ↦ ?_⟩
    rw [qcqpWitnessProblem, Metric.mem_closedBall, dist_zero_right] at hx
    have hsqrt : Real.sqrt 2 ≤ 3 / 2 := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    simp only [Nat.cast_ofNat]
    have hmul : ‖x‖ * Real.sqrt 2 ≤ 2 * (3 / 2) :=
      mul_le_mul hx hsqrt (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have hA2 : AssumpA2 qcqpWitnessProblem := by
    refine ⟨fun _ _ ↦ ?_, fun _ ↦ ?_⟩
    · have hlin : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪witnessSlopeVec, x⟫_ℝ) :=
        ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
          dsimp only
          rw [smul_eq_mul, smul_eq_mul, inner_add_right, inner_smul_right, inner_smul_right]⟩
      have hsum : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ‖x‖ ^ 2 + ⟪witnessSlopeVec, x⟫_ℝ) := convexOn_univ_norm_sq.add hlin
      exact hsum.subset (Set.subset_univ _) (convex_closedBall _ _)
    · refine ⟨convex_pairDomain (convex_closedBall _ _), fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
      change ‖(a • z₁ + b • z₂).fst - (a • z₁ + b • z₂).snd‖ ^ 2 - 1 ≤
        a • (‖z₁.fst - z₁.snd‖ ^ 2 - 1) + b • (‖z₂.fst - z₂.snd‖ ^ 2 - 1)
      have hlin : (a • z₁ + b • z₂).fst - (a • z₁ + b • z₂).snd =
          a • (z₁.fst - z₁.snd) + b • (z₂.fst - z₂.snd) := by
        simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, smul_sub]
        abel
      have hsq := convexOn_univ_norm_sq.2 (Set.mem_univ (z₁.fst - z₁.snd))
        (Set.mem_univ (z₂.fst - z₂.snd)) ha hb hab
      rw [hlin]
      simp only [smul_eq_mul] at hsq ⊢
      nlinarith
  have hA3 : AssumpA3 qcqpWitnessProblem := by
    refine ⟨fun _ ↦ by dsimp only [qcqpWitnessProblem]; norm_num, fun _ x hx ↦ ?_,
      fun _ ↦ by dsimp only [qcqpWitnessProblem]; norm_num, fun _ u hu v hv ↦ ?_⟩
    · rw [qcqpWitnessProblem, Metric.mem_closedBall, dist_zero_right] at hx
      dsimp only [qcqpWitnessProblem]
      refine ⟨Integrable.of_finite, ?_⟩
      rw [integral_dirac, (hasGradientAt_qcqp_cost x).gradient]
      have hnorm : ‖(2 : ℝ) • x + witnessSlopeVec‖ ≤ 5 := by
        calc ‖(2 : ℝ) • x + witnessSlopeVec‖
            ≤ ‖(2 : ℝ) • x‖ + ‖witnessSlopeVec‖ := norm_add_le _ _
          _ = 2 * ‖x‖ + 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_witnessSlopeVec]
          _ ≤ 5 := by linarith
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    · rw [qcqpWitnessProblem, Metric.mem_closedBall, dist_zero_right] at hu hv
      dsimp only [qcqpWitnessProblem]
      rw [(hasGradientAt_qcqp_constr (WithLp.toLp 2 (u, v))).gradient]
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_toLp_pairVec_sq]
      have huv : ‖u - v‖ ≤ 4 := (norm_sub_le u v).trans (by linarith)
      have hterm : ‖(2 : ℝ) • (u - v)‖ ^ 2 ≤ 64 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mul_pow]
        nlinarith [norm_nonneg (u - v)]
      have hterm' : ‖-((2 : ℝ) • (u - v))‖ ^ 2 ≤ 64 := by
        simpa [norm_neg] using hterm
      change ‖(2 : ℝ) • (u - v)‖ ^ 2 + ‖-((2 : ℝ) • (u - v))‖ ^ 2 ≤ (12 : ℝ) ^ 2
      linarith
  have hA4 : AssumpA4 qcqpWitnessProblem := by
    refine ⟨fun _ ↦ by dsimp only [qcqpWitnessProblem]; norm_num, fun _ u hu v hv ↦ ?_⟩
    rw [qcqpWitnessProblem, Metric.mem_closedBall, dist_zero_right] at hu hv
    have huv : ‖u - v‖ ≤ 4 := (norm_sub_le u v).trans (by linarith)
    have hsq : ‖u - v‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg (u - v)]
    change |‖u - v‖ ^ 2 - 1| ≤ 15
    exact abs_le.mpr ⟨by linarith [sq_nonneg ‖u - v‖], by linarith⟩
  have hA5 : AssumpA5 qcqpWitnessProblem 0 2 := ⟨by norm_num, Set.Subset.rfl⟩
  have hOpt : IsOptimal qcqpWitnessProblem qcqpWitnessOptimal := by
    have hcomp (x : EuclideanSpace ℝ (Fin 2)) :
        ‖x‖ ^ 2 + ⟪witnessSlopeVec, x⟫_ℝ = ‖x + (1 / 2 : ℝ) • witnessSlopeVec‖ ^ 2 - 1 / 4 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs,
        abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), norm_witnessSlopeVec, mul_one,
        inner_smul_right, real_inner_comm x witnessSlopeVec]
      ring
    have hxStar_mem : qcqpWitnessOptimal ∈ primalSet qcqpWitnessProblem.domain := fun _ ↦ by
      rw [qcqpWitnessProblem, Metric.mem_closedBall, dist_zero_right]
      simp only [qcqpWitnessOptimal, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), norm_witnessSlopeVec]
      norm_num
    refine ⟨⟨hxStar_mem, fun e ↦ ?_⟩, fun x _ ↦ ?_⟩
    · simp only [qcqpWitnessProblem, qcqpWitnessOptimal, sub_self, norm_zero]
      norm_num
    · have hexp (z : PrimalVec 2 2) :
          expectedCost qcqpWitnessProblem z =
            ∑ i : Fin 2, (‖z i + (1 / 2 : ℝ) • witnessSlopeVec‖ ^ 2 - 1 / 4) := by
        simp only [expectedCost_def, expectedNodeCost_def, qcqpWitnessProblem,
          integral_dirac, hcomp]
      rw [hexp qcqpWitnessOptimal, hexp x]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h0 : qcqpWitnessOptimal i + (1 / 2 : ℝ) • witnessSlopeVec = 0 := by
        simp only [qcqpWitnessOptimal]
        abel
      rw [h0, norm_zero]
      nlinarith [sq_nonneg ‖x i + (1 / 2 : ℝ) • witnessSlopeVec‖]
  have hComp : IsCompressionOp (uniformFinMeasure 2) (1 / 2) (randCoordComp 2) := by
    simpa only [Nat.cast_ofNat] using isCompressionOp_randCoordComp (d := 2) (by omega)
  exact ⟨hSymm, hReg, hA1, hA2, hA3, hA4, hA5, hOpt, hComp⟩

end ConcreteWitness

end Papers.arxiv_2112_12373
