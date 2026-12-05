module

public import PaperLib.Analysis.ODE.PerturbedLyapunov
public import PaperLib.Combinatorics.Digraph.OutLaplacianGap
public import PaperLib.Geometry.Convex.InscribedApprox
public import PaperLib.Optimization.GameTheory.HausdorffVI
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gehui Xu, Guanpu Chen, Hongsheng Qi,
   Yiguang Hong, "Efficient algorithm for approximating Nash equilibrium of distributed
   aggregative games", arXiv:2108.12142, https://arxiv.org/abs/2108.12142. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Definitions for Distributed Aggregative Games and Inscribed-Polyhedron Approximation

Shared definitions, equilibria, assumption bundle, and distributed dynamics operators for
`arXiv:2108.12142`, inside `namespace Papers.arxiv_2108_12142`.

## Main declarations

- `piLpUpdate`, `piLpSingleCLM`, `hasFDerivAt_piLpUpdate`, `differentiableAt_piLpUpdate`:
  unilateral coordinate updates and single-coordinate linear embeddings on `PiLp 2`.
- `aggTerm`, `aggPayoff`, `aggConsensusVec`, `aggLocalMap`: global aggregation map
  $\mathcal{Q}(\boldsymbol{x})$, player payoffs $J_i(x_i, \boldsymbol{x}_{-i})$, consensus vector
  $\mathbf{1}_N \otimes v$, and stacked local contributions $\boldsymbol{q}(\boldsymbol{x})$.
- `IsAggNashEquilibrium`, `IsAggEpsNashEquilibrium`, `aggPseudoGrad`, `aggExtendedMapCoord`,
  `aggExtendedMap`, `aggEllipsoid`: equilibria, pseudo-gradient $F$, extended map $U$, and
  ellipsoid sets $\mathbf{E}_v(c)$.
- `IsAggGameAssumption`, `AggGainCondition`: Standing Assumption 1 and step-size/consensus gain
  condition.
- `aggOutLaplacianAction`, `aggConsensusFDerivDiff`, `aggStepX`, `aggSystemRHS`,
  `aggAlgorithmRHS`, `aggPerturbationTerm`, `aggErrorBoundDelta`: Section 4 distributed algorithm,
  $(\boldsymbol{x}, \boldsymbol{\sigma})$ reformulation, perturbation term $e(\boldsymbol{z})$,
  and Hausdorff-arccos perturbation envelope $\delta(\boldsymbol{H})$.

## Source correspondence

Anchored to `eps_NE.tex` (`arXiv:2108.12142`):
- `\label{s22}`: `aggEllipsoid`.
- `\label{f1}`, `\label{d2}`: `piLpUpdate`, `aggTerm`, `aggPayoff`,
  `IsAggNashEquilibrium`, `IsAggEpsNashEquilibrium`.
- `\label{aaa}`: `aggConsensusVec`, `aggLocalMap`, `aggPseudoGrad`, `aggExtendedMapCoord`,
  `aggExtendedMap`.
- Assumption 1: `IsAggGameAssumption`.
- `\label{12}`: `AggGainCondition`.
- `\label{e10}`,
  `\label{e24}`: `aggOutLaplacianAction`, `aggConsensusFDerivDiff`, `aggStepX`, `aggSystemRHS`,
  `aggAlgorithmRHS`, `aggPerturbationTerm`, `aggErrorBoundDelta`.

## Formalization Notes

None in this definitions module.
-/

public section

namespace Papers.arxiv_2108_12142

open Filter Set Topology
open scoped Matrix RealInnerProductSpace

/-! ### 1. Aggregative Game Carriers, Equilibria, Extended Map, and Ellipsoids -/

section CarriersAndMaps

variable {N n M : ℕ}

/-- Unilateral coordinate update replacing player `i`'s action in profile `x` by `y`. -/
def piLpUpdate (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin n)) : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp x) i y)

/-- Definitional unfolding of `piLpUpdate`. -/
theorem piLpUpdate_def (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin n)) :
    piLpUpdate x i y = WithLp.toLp 2 (Function.update (WithLp.ofLp x) i y) := by rfl

@[simp, grind =] theorem piLpUpdate_self (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))
    (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) : piLpUpdate x i y i = y := by
  simp [piLpUpdate_def]

@[simp, grind =] theorem piLpUpdate_ne (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))
    {i j : Fin N} (y : EuclideanSpace ℝ (Fin n)) (hji : j ≠ i) :
    piLpUpdate x i y j = x j := by
  simp [piLpUpdate_def, hji]

@[simp, grind =] theorem piLpUpdate_eq_self
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) (i : Fin N) :
    piLpUpdate x i (x i) = x := by
  ext j k; by_cases hji : j = i <;> simp [hji]

@[simp] theorem norm_piLpUpdate_sub_piLpUpdate
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) (i : Fin N)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    ‖piLpUpdate x i y₁ - piLpUpdate x i y₂‖ = ‖y₁ - y₂‖ := by
  have hsq : ‖piLpUpdate x i y₁ - piLpUpdate x i y₂‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  nlinarith [norm_nonneg (piLpUpdate x i y₁ - piLpUpdate x i y₂), norm_nonneg (y₁ - y₂)]

@[simp] theorem norm_piLpUpdate_sub_self
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖piLpUpdate x i y - x‖ = ‖y - x i‖ := by
  simpa only [piLpUpdate_eq_self] using norm_piLpUpdate_sub_piLpUpdate x i y (x i)

/-- Updating coordinate `i` of `x ∈ GameTheory.piLpStrategySet Ω` stays feasible iff
`y ∈ Ω i`. -/
@[grind =] theorem mem_piLpStrategySet_piLpUpdate_iff
    {Ω : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    {x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    (hx : x ∈ GameTheory.piLpStrategySet Ω) (i : Fin N) {y : EuclideanSpace ℝ (Fin n)} :
    piLpUpdate x i y ∈ GameTheory.piLpStrategySet Ω ↔ y ∈ Ω i := by
  rw [GameTheory.mem_piLpStrategySet_iff]
  refine ⟨fun h ↦ by simpa using h i, fun hy j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simpa using hy
  · simpa [hji] using hx j

/-- Continuous linear embedding into the `i`-th coordinate of `PiLp 2`. -/
noncomputable def piLpSingleCLM (i : Fin N) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) i)

@[simp, grind =] theorem piLpSingleCLM_apply (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) :
    piLpSingleCLM i y = PiLp.single 2 i y := by rfl

/-- Fréchet derivative of `y ↦ piLpUpdate x i y` at `y₀`, given by `piLpSingleCLM i`. -/
theorem hasFDerivAt_piLpUpdate (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))
    (i : Fin N) (y₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (piLpUpdate x i) (piLpSingleCLM i) y₀ := by
  have heq : piLpUpdate x i = fun y ↦ piLpUpdate x i 0 + piLpSingleCLM i y := by
    ext y j k; by_cases hji : j = i <;> simp [hji, piLpSingleCLM_apply]
  rw [heq]; simpa using (piLpSingleCLM i).hasFDerivAt.const_add (piLpUpdate x i 0)

/-- Differentiability of `y ↦ piLpUpdate x i y` at any `y₀`. -/
theorem differentiableAt_piLpUpdate (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))
    (i : Fin N) (y₀ : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ (piLpUpdate x i) y₀ :=
  (hasFDerivAt_piLpUpdate x i y₀).differentiableAt

/-- Global aggregative term $\mathcal{Q}(x) = \frac{1}{N} \sum_{i=1}^N q_i(x_i)$. -/
noncomputable def aggTerm (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin M) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, q i (x i)

/-- Definitional unfolding of `aggTerm`. -/
theorem aggTerm_def (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    aggTerm q x = (N : ℝ)⁻¹ • ∑ i : Fin N, q i (x i) := by rfl

/-- Player `i`'s aggregative cost $J_i(x_i, x_{-i}) = f_i(x_i, \mathcal{Q}(x))$. -/
noncomputable def aggPayoff (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)) (i : Fin N)
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) : ℝ :=
  f i (x i) (aggTerm q x)

/-- Definitional unfolding of `aggPayoff`. -/
theorem aggPayoff_def (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)) (i : Fin N)
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    aggPayoff f q i x = f i (x i) (aggTerm q x) := by rfl

/-- Consensus embedding $\mathbf{1}_N \otimes v$ into `PiLp 2`. -/
def aggConsensusVec (v : EuclideanSpace ℝ (Fin M)) :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)) :=
  WithLp.toLp 2 fun _ ↦ v

/-- Definitional unfolding of `aggConsensusVec`. -/
theorem aggConsensusVec_def (v : EuclideanSpace ℝ (Fin M)) :
    aggConsensusVec (N := N) v = WithLp.toLp 2 fun _ ↦ v := by rfl

@[simp, grind =] theorem aggConsensusVec_apply (v : EuclideanSpace ℝ (Fin M)) (i : Fin N) :
    aggConsensusVec v i = v := by rfl

/-- Stacked local aggregation contribution vector $\mathrm{col}(q_1(x_1), \dots, q_N(x_N))$. -/
def aggLocalMap (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)) :=
  WithLp.toLp 2 fun i ↦ q i (x i)

/-- Definitional unfolding of `aggLocalMap`. -/
theorem aggLocalMap_def (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    aggLocalMap q x = WithLp.toLp 2 fun i ↦ q i (x i) := by rfl

@[simp, grind =] theorem aggLocalMap_apply
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) (i : Fin N) :
    aggLocalMap q x i = q i (x i) := by rfl

/-- Nash equilibrium of the cost-minimizing aggregative game on `GameTheory.piLpStrategySet Ω`. -/
def IsAggNashEquilibrium (Ω : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) : Prop :=
  x ∈ GameTheory.piLpStrategySet Ω ∧
    ∀ i, ∀ y ∈ Ω i, aggPayoff f q i x ≤ aggPayoff f q i (piLpUpdate x i y)

/-- Definitional unfolding of `IsAggNashEquilibrium`. -/
theorem isAggNashEquilibrium_def (Ω : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    IsAggNashEquilibrium Ω f q x = (x ∈ GameTheory.piLpStrategySet Ω ∧
      ∀ i, ∀ y ∈ Ω i, aggPayoff f q i x ≤ aggPayoff f q i (piLpUpdate x i y)) := by rfl

/-- $\varepsilon$-Nash equilibrium of the cost-minimizing aggregative game on
`GameTheory.piLpStrategySet Ω`. -/
def IsAggEpsNashEquilibrium (Ω : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)) (ε : ℝ)
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) : Prop :=
  x ∈ GameTheory.piLpStrategySet Ω ∧
    ∀ i, ∀ y ∈ Ω i, aggPayoff f q i x ≤ aggPayoff f q i (piLpUpdate x i y) + ε

/-- Definitional unfolding of `IsAggEpsNashEquilibrium`. -/
theorem isAggEpsNashEquilibrium_def (Ω : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)) (ε : ℝ)
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    IsAggEpsNashEquilibrium Ω f q ε x = (x ∈ GameTheory.piLpStrategySet Ω ∧
      ∀ i, ∀ y ∈ Ω i, aggPayoff f q i x ≤ aggPayoff f q i (piLpUpdate x i y) + ε) := by rfl

section EquilibriumAPI
variable {Ω : Fin N → Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ}
  {q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)}
  {x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}

/-- Logical characterization of `IsAggNashEquilibrium`. -/
@[grind =] theorem isAggNashEquilibrium_iff : IsAggNashEquilibrium Ω f q x ↔
    x ∈ GameTheory.piLpStrategySet Ω ∧
      ∀ i, ∀ y ∈ Ω i, aggPayoff f q i x ≤ aggPayoff f q i (piLpUpdate x i y) :=
  Iff.rfl

/-- Equivalence between `IsAggNashEquilibrium` and `GameTheory.IsNashEquilibriumOn` for negated
costs. -/
theorem isAggNashEquilibrium_iff_isNashEquilibriumOn :
    IsAggNashEquilibrium Ω f q x ↔
      GameTheory.IsNashEquilibriumOn Ω (fun i z ↦ -aggPayoff f q i (WithLp.toLp 2 z))
        (WithLp.ofLp x) := by
  rw [isAggNashEquilibrium_iff, GameTheory.isNashEquilibriumOn_iff,
    GameTheory.mem_piLpStrategySet_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ forall₂_congr fun _ _ ↦ by
    simp [piLpUpdate_def]

/-- Logical characterization of `IsAggEpsNashEquilibrium`. -/
@[grind =] theorem isAggEpsNashEquilibrium_iff {ε : ℝ} : IsAggEpsNashEquilibrium Ω f q ε x ↔
    x ∈ GameTheory.piLpStrategySet Ω ∧
      ∀ i, ∀ y ∈ Ω i, aggPayoff f q i x ≤ aggPayoff f q i (piLpUpdate x i y) + ε :=
  Iff.rfl

/-- Monotonicity of `IsAggEpsNashEquilibrium` with respect to $\varepsilon$. -/
theorem IsAggEpsNashEquilibrium.mono_eps {ε₁ ε₂ : ℝ}
    (h : IsAggEpsNashEquilibrium Ω f q ε₁ x) (hε : ε₁ ≤ ε₂) :
    IsAggEpsNashEquilibrium Ω f q ε₂ x :=
  ⟨h.1, fun i y hy ↦ (h.2 i y hy).trans (by linarith)⟩

/-- At $\varepsilon = 0$, `IsAggEpsNashEquilibrium` recovers `IsAggNashEquilibrium`. -/
@[simp] theorem isAggEpsNashEquilibrium_zero_iff :
    IsAggEpsNashEquilibrium Ω f q 0 x ↔ IsAggNashEquilibrium Ω f q x := by
  simp [isAggEpsNashEquilibrium_iff, isAggNashEquilibrium_iff]

/-- Equivalence between `IsAggEpsNashEquilibrium` and `GameTheory.IsEpsNashEquilibriumOn` for
negated costs. -/
theorem isAggEpsNashEquilibrium_iff_isEpsNashEquilibriumOn {ε : ℝ} :
    IsAggEpsNashEquilibrium Ω f q ε x ↔
      GameTheory.IsEpsNashEquilibriumOn Ω
        (fun i z ↦ -aggPayoff f q i (WithLp.toLp 2 z)) ε (WithLp.ofLp x) := by
  rw [isAggEpsNashEquilibrium_iff, GameTheory.isEpsNashEquilibriumOn_iff,
    GameTheory.mem_piLpStrategySet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun _ ↦ forall₂_congr fun _ _ ↦ ?_
  simp only [piLpUpdate_def, WithLp.toLp_ofLp]
  constructor <;> intro h <;> linarith

end EquilibriumAPI

/-- Pseudo-gradient map $F(x) = \mathrm{col}(\nabla_{x_1} J_1(x_1, x_{-1}), \dots,
\nabla_{x_N} J_N(x_N, x_{-N}))$. -/
noncomputable def aggPseudoGrad
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) :=
  WithLp.toLp 2 fun i ↦ gradient (fun y ↦ aggPayoff f q i (piLpUpdate x i y)) (x i)

/-- Definitional unfolding of `aggPseudoGrad`. -/
theorem aggPseudoGrad_def (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    aggPseudoGrad f q x =
      WithLp.toLp 2 fun i ↦ gradient (fun y ↦ aggPayoff f q i (piLpUpdate x i y)) (x i) := by rfl

@[simp, grind =] theorem aggPseudoGrad_apply
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) (i : Fin N) :
    aggPseudoGrad f q x i = gradient (fun y ↦ aggPayoff f q i (piLpUpdate x i y)) (x i) := by rfl

/-- Local extended pseudo-gradient coordinate map $U_i(x_i, \zeta_i)$. -/
noncomputable def aggExtendedMapCoord
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (i : Fin N) (xi : EuclideanSpace ℝ (Fin n)) (ζi : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin n) :=
  gradient (fun y ↦ f i y ζi) xi +
    (N : ℝ)⁻¹ • (fderiv ℝ (q i) xi).adjoint (gradient (fun w ↦ f i xi w) ζi)

/-- Definitional unfolding of `aggExtendedMapCoord`. -/
theorem aggExtendedMapCoord_def
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (i : Fin N) (xi : EuclideanSpace ℝ (Fin n)) (ζi : EuclideanSpace ℝ (Fin M)) :
    aggExtendedMapCoord f q i xi ζi = gradient (fun y ↦ f i y ζi) xi +
      (N : ℝ)⁻¹ • (fderiv ℝ (q i) xi).adjoint (gradient (fun w ↦ f i xi w) ζi) := by rfl

/-- Stacked extended pseudo-gradient map $U(x, \zeta)$. -/
noncomputable def aggExtendedMap
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))
    (ζ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) :=
  WithLp.toLp 2 fun i ↦ aggExtendedMapCoord f q i (x i) (ζ i)

/-- Definitional unfolding of `aggExtendedMap`. -/
theorem aggExtendedMap_def (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))
    (ζ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :
    aggExtendedMap f q x ζ = WithLp.toLp 2 fun i ↦ aggExtendedMapCoord f q i (x i) (ζ i) := by rfl

@[simp, grind =] theorem aggExtendedMap_apply
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))
    (ζ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) (i : Fin N) :
    aggExtendedMap f q x ζ i = aggExtendedMapCoord f q i (x i) (ζ i) := by rfl

/-- Axis-aligned ellipsoid $\mathbf{E}_v(c) = \{x \in \mathbb{R}^n : \sum_{i=1}^n (x_i - c_i)^2 /
v_i^2 \le 1\}$. -/
def aggEllipsoid (c v : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∑ i, (x i - c i) ^ 2 / (v i) ^ 2 ≤ 1}

/-- Definitional unfolding of `aggEllipsoid`. -/
theorem aggEllipsoid_def (c v : EuclideanSpace ℝ (Fin n)) :
    aggEllipsoid c v = {x | ∑ i, (x i - c i) ^ 2 / (v i) ^ 2 ≤ 1} := by rfl

@[simp, grind =] theorem mem_aggEllipsoid_iff {c v x : EuclideanSpace ℝ (Fin n)} :
    x ∈ aggEllipsoid c v ↔ ∑ i, (x i - c i) ^ 2 / (v i) ^ 2 ≤ 1 := Iff.rfl

end CarriersAndMaps

/-! ### 2. Standing Assumption 1 and Gain Condition -/

section AssumptionsAndGain

/-- Standing Assumption 1 for the $N$-player distributed aggregative game. -/
structure IsAggGameAssumption {N n M : ℕ}
    (Ω : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (A : Matrix (Fin N) (Fin N) ℝ) (ς : Fin N → ℝ) (κ c₁ c₂ c₃ : ℝ) : Prop where
  /-- Nonemptiness of $\Omega_i$. -/
  hΩ_ne : ∀ i, (Ω i).Nonempty
  /-- Compactness of $\Omega_i$. -/
  hΩ_comp : ∀ i, IsCompact (Ω i)
  /-- Convexity of $\Omega_i$. -/
  hΩ_conv : ∀ i, Convex ℝ (Ω i)
  /-- Lipschitz continuity of $J_i$ on $\boldsymbol{\Omega}$. -/
  hJ_lip : ∀ i, 0 ≤ ς i ∧ ∀ x ∈ GameTheory.piLpStrategySet Ω,
    ∀ y ∈ GameTheory.piLpStrategySet Ω, |aggPayoff f q i x - aggPayoff f q i y| ≤ ς i * ‖x - y‖
  /-- Joint $C^1$ regularity of $f_i$. -/
  hf_c1 : ∀ i, ContDiff ℝ 1 (Function.uncurry (f i))
  /-- $C^1$ regularity of $q_i$. -/
  hq_c1 : ∀ i, ContDiff ℝ 1 (q i)
  /-- Positivity of $\kappa$. -/
  hκ_pos : 0 < κ
  /-- $\kappa$-strong monotonicity of $F$ on $\boldsymbol{\Omega}$. -/
  hF_strong : GameTheory.IsStronglyMonotoneOperatorOn
    (GameTheory.piLpStrategySet Ω) κ (aggPseudoGrad f q)
  /-- Positivity of $c_1$. -/
  hc₁_pos : 0 < c₁
  /-- Positivity of $c_2$. -/
  hc₂_pos : 0 < c₂
  /-- Positivity of $c_3$. -/
  hc₃_pos : 0 < c₃
  /-- $c_1$-Lipschitz continuity of $U(\cdot, \zeta)$ on $\boldsymbol{\Omega}$. -/
  hU_lip_x : ∀ ζ, ∀ x₁ ∈ GameTheory.piLpStrategySet Ω, ∀ x₂ ∈ GameTheory.piLpStrategySet Ω,
    ‖aggExtendedMap f q x₁ ζ - aggExtendedMap f q x₂ ζ‖ ≤ c₁ * ‖x₁ - x₂‖
  /-- $c_2$-Lipschitz continuity of $U(x, \cdot)$ for $x \in \boldsymbol{\Omega}$. -/
  hU_lip_ζ : ∀ x ∈ GameTheory.piLpStrategySet Ω, ∀ ζ₁ ζ₂,
    ‖aggExtendedMap f q x ζ₁ - aggExtendedMap f q x ζ₂‖ ≤ c₂ * ‖ζ₁ - ζ₂‖
  /-- $c_3$-Lipschitz continuity of $q_i$ on $\Omega_i$. -/
  hq_lip : ∀ i, ∀ x₁ ∈ Ω i, ∀ x₂ ∈ Ω i, ‖q i x₁ - q i x₂‖ ≤ c₃ * ‖x₁ - x₂‖
  /-- Nonnegativity of $A$. -/
  hA_nn : A.IsNonnegWeightMatrix
  /-- Weight balance of $A$. -/
  hA_bal : A.IsWeightBalanced
  /-- Strong connectivity of $A$. -/
  hA_conn : A.IsStronglyConnected

/-- Step-size and consensus-gain condition for the distributed aggregative algorithm. -/
def AggGainCondition (κ c₁ c₂ c₃ lam β₁ β₂ : ℝ) : Prop :=
  let c := c₁ + c₂ * c₃
  0 < β₁ ∧ β₁ < 2 * κ / c ^ 2 ∧ 0 < β₂ ∧
    2 * c₂ * c₃ * (2 + β₁ * κ + 2 * β₁ * c) / (lam * (2 * κ - β₁ * c ^ 2)) < β₂

/-- Definitional unfolding of `AggGainCondition`. -/
theorem aggGainCondition_def (κ c₁ c₂ c₃ lam β₁ β₂ : ℝ) :
    AggGainCondition κ c₁ c₂ c₃ lam β₁ β₂ = (let c := c₁ + c₂ * c₃
      0 < β₁ ∧ β₁ < 2 * κ / c ^ 2 ∧ 0 < β₂ ∧
        2 * c₂ * c₃ * (2 + β₁ * κ + 2 * β₁ * c) / (lam * (2 * κ - β₁ * c ^ 2)) < β₂) := by rfl

@[simp, grind =] theorem aggGainCondition_iff {κ c₁ c₂ c₃ lam β₁ β₂ : ℝ} :
    AggGainCondition κ c₁ c₂ c₃ lam β₁ β₂ ↔
      0 < β₁ ∧ β₁ < 2 * κ / (c₁ + c₂ * c₃) ^ 2 ∧ 0 < β₂ ∧
        2 * c₂ * c₃ * (2 + β₁ * κ + 2 * β₁ * (c₁ + c₂ * c₃)) /
          (lam * (2 * κ - β₁ * (c₁ + c₂ * c₃) ^ 2)) < β₂ :=
  Iff.rfl

end AssumptionsAndGain

/-! ### 3. Section 4 Distributed Dynamics, Perturbation Term, and Delta Envelope -/

section DistributedDynamicsDefs

variable {N n M : ℕ}

/-- Kronecker out-Laplacian action $(L \otimes I_M)\zeta$ on stacked consensus vectors. -/
noncomputable def aggOutLaplacianAction (A : Matrix (Fin N) (Fin N) ℝ)
    (ζ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)) :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin N, A.outLaplacian i j • ζ j

/-- Definitional unfolding of `aggOutLaplacianAction`. -/
theorem aggOutLaplacianAction_def (A : Matrix (Fin N) (Fin N) ℝ)
    (ζ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :
    aggOutLaplacianAction A ζ =
      WithLp.toLp 2 fun i ↦ ∑ j : Fin N, A.outLaplacian i j • ζ j := by rfl

@[simp, grind =] theorem aggOutLaplacianAction_apply (A : Matrix (Fin N) (Fin N) ℝ)
    (ζ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) (i : Fin N) :
    aggOutLaplacianAction A ζ i = ∑ j : Fin N, A.outLaplacian i j • ζ j := by rfl

/-- Directional derivative $(\nabla \boldsymbol{q}(x) - \mathbf{1}_N \otimes
\nabla\mathcal{Q}(x))^{\top} v$ appearing in the consensus-error equation. -/
noncomputable def aggConsensusFDerivDiff
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x v : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)) :=
  (WithLp.toLp 2 fun i ↦ fderiv ℝ (q i) (x i) (v i)) -
    aggConsensusVec ((N : ℝ)⁻¹ • ∑ j : Fin N, fderiv ℝ (q j) (x j) (v j))

/-- Definitional unfolding of `aggConsensusFDerivDiff`. -/
theorem aggConsensusFDerivDiff_def
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x v : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    aggConsensusFDerivDiff q x v =
      (WithLp.toLp 2 fun i ↦ fderiv ℝ (q i) (x i) (v i)) -
        aggConsensusVec ((N : ℝ)⁻¹ • ∑ j : Fin N, fderiv ℝ (q j) (x j) (v j)) := by rfl

@[simp, grind =] theorem aggConsensusFDerivDiff_apply
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x v : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) (i : Fin N) :
    aggConsensusFDerivDiff q x v i =
      fderiv ℝ (q i) (x i) (v i) -
        (N : ℝ)⁻¹ • ∑ j : Fin N, fderiv ℝ (q j) (x j) (v j) := by rfl

/-- Projected gradient step $\Pi_{\boldsymbol{K}}(x - \beta_1 U(x, \zeta)) - x$. -/
noncomputable def aggStepX (K : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)) (β₁ : ℝ)
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))
    (ζ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) :=
  GameTheory.hilbertProjection (GameTheory.piLpStrategySet K)
      (GameTheory.nonempty_piLpStrategySet hK_ne)
      (GameTheory.isComplete_piLpStrategySet_of_isComplete hK_comp)
      (GameTheory.convex_piLpStrategySet hK_conv)
      (x - β₁ • aggExtendedMap f q x ζ) - x

/-- Definitional unfolding of `aggStepX`. -/
theorem aggStepX_def (K : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)) (β₁ : ℝ)
    (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))
    (ζ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :
    aggStepX K hK_ne hK_comp hK_conv f q β₁ x ζ =
      GameTheory.hilbertProjection (GameTheory.piLpStrategySet K)
          (GameTheory.nonempty_piLpStrategySet hK_ne)
          (GameTheory.isComplete_piLpStrategySet_of_isComplete hK_comp)
          (GameTheory.convex_piLpStrategySet hK_conv)
          (x - β₁ • aggExtendedMap f q x ζ) - x := by rfl

/-- Vector field $G_{\boldsymbol{K}}(\boldsymbol{z})$ in the $(\boldsymbol{x},
\boldsymbol{\sigma})$ coordinates on `WithLp 2`. -/
noncomputable def aggSystemRHS (K : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (A : Matrix (Fin N) (Fin N) ℝ) (β₁ β₂ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))) :
    WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :=
  let v := aggStepX K hK_ne hK_comp hK_conv f q β₁ z.fst
    (aggConsensusVec (aggTerm q z.fst) + z.snd)
  WithLp.toLp 2 (v, (-β₂) • aggOutLaplacianAction A z.snd + aggConsensusFDerivDiff q z.fst v)

/-- Definitional unfolding of `aggSystemRHS`. -/
theorem aggSystemRHS_def (K : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (A : Matrix (Fin N) (Fin N) ℝ) (β₁ β₂ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))) :
    aggSystemRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ z =
      let v := aggStepX K hK_ne hK_comp hK_conv f q β₁ z.fst
        (aggConsensusVec (aggTerm q z.fst) + z.snd)
      WithLp.toLp 2
        (v, (-β₂) • aggOutLaplacianAction A z.snd + aggConsensusFDerivDiff q z.fst v) := by rfl

@[simp, grind =] theorem aggSystemRHS_fst (K : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (A : Matrix (Fin N) (Fin N) ℝ) (β₁ β₂ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))) :
    (aggSystemRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ z).fst =
      aggStepX K hK_ne hK_comp hK_conv f q β₁ z.fst
        (aggConsensusVec (aggTerm q z.fst) + z.snd) := by rfl

@[simp, grind =] theorem aggSystemRHS_snd (K : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (A : Matrix (Fin N) (Fin N) ℝ) (β₁ β₂ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))) :
    (aggSystemRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ z).snd =
      (-β₂) • aggOutLaplacianAction A z.snd +
        aggConsensusFDerivDiff q z.fst
          (aggStepX K hK_ne hK_comp hK_conv f q β₁ z.fst
            (aggConsensusVec (aggTerm q z.fst) + z.snd)) := by rfl

/-- Vector field of Algorithm 1 in the original $(\boldsymbol{x}, \boldsymbol{\zeta})$
coordinates on `WithLp 2`. -/
noncomputable def aggAlgorithmRHS (K : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (A : Matrix (Fin N) (Fin N) ℝ) (β₁ β₂ : ℝ)
    (w : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))) :
    WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :=
  let v := aggStepX K hK_ne hK_comp hK_conv f q β₁ w.fst w.snd
  WithLp.toLp 2 (v, (-β₂) • aggOutLaplacianAction A w.snd +
    WithLp.toLp 2 fun i ↦ fderiv ℝ (q i) (w.fst i) (v i))

/-- Definitional unfolding of `aggAlgorithmRHS`. -/
theorem aggAlgorithmRHS_def (K : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (A : Matrix (Fin N) (Fin N) ℝ) (β₁ β₂ : ℝ)
    (w : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))) :
    aggAlgorithmRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ w =
      let v := aggStepX K hK_ne hK_comp hK_conv f q β₁ w.fst w.snd
      WithLp.toLp 2 (v, (-β₂) • aggOutLaplacianAction A w.snd +
        WithLp.toLp 2 fun i ↦ fderiv ℝ (q i) (w.fst i) (v i)) := by rfl

@[simp, grind =] theorem aggAlgorithmRHS_fst (K : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (A : Matrix (Fin N) (Fin N) ℝ) (β₁ β₂ : ℝ)
    (w : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))) :
    (aggAlgorithmRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ w).fst =
      aggStepX K hK_ne hK_comp hK_conv f q β₁ w.fst w.snd := by rfl

@[simp, grind =] theorem aggAlgorithmRHS_snd (K : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (A : Matrix (Fin N) (Fin N) ℝ) (β₁ β₂ : ℝ)
    (w : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))) :
    (aggAlgorithmRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ w).snd =
      (-β₂) • aggOutLaplacianAction A w.snd +
        WithLp.toLp 2 fun i ↦
          fderiv ℝ (q i) (w.fst i) (aggStepX K hK_ne hK_comp hK_conv f q β₁ w.fst w.snd i) :=
  by rfl

/-- Perturbation vector field $e(\boldsymbol{z}) = G_{\boldsymbol{\mathcal{D}}_s}(\boldsymbol{z})
- G_{\boldsymbol{\Omega}}(\boldsymbol{z})$. -/
noncomputable def aggPerturbationTerm
    (K Ω : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (hΩ_ne : ∀ i, (Ω i).Nonempty) (hΩ_comp : ∀ i, IsComplete (Ω i))
    (hΩ_conv : ∀ i, Convex ℝ (Ω i))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (A : Matrix (Fin N) (Fin N) ℝ) (β₁ β₂ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))) :
    WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :=
  aggSystemRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ z -
    aggSystemRHS Ω hΩ_ne hΩ_comp hΩ_conv f q A β₁ β₂ z

/-- Definitional unfolding of `aggPerturbationTerm`. -/
theorem aggPerturbationTerm_def
    (K Ω : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (hΩ_ne : ∀ i, (Ω i).Nonempty) (hΩ_comp : ∀ i, IsComplete (Ω i))
    (hΩ_conv : ∀ i, Convex ℝ (Ω i))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (A : Matrix (Fin N) (Fin N) ℝ) (β₁ β₂ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))) :
    aggPerturbationTerm K Ω hK_ne hK_comp hK_conv hΩ_ne hΩ_comp hΩ_conv f q A β₁ β₂ z =
      aggSystemRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ z -
        aggSystemRHS Ω hΩ_ne hΩ_comp hΩ_conv f q A β₁ β₂ z := by rfl

/-- Explicit perturbation bound envelope $\delta(\boldsymbol{H})$ from Section 4. -/
noncomputable def aggErrorBoundDelta (c₃ : ℝ) (ν h : Fin N → ℝ) : ℝ :=
  (1 + c₃) * Real.sqrt (∑ i : Fin N, ((2 / ν i) * Real.arccos (1 - ν i * h i) + h i) ^ 2)

/-- Definitional unfolding of `aggErrorBoundDelta`. -/
theorem aggErrorBoundDelta_def (c₃ : ℝ) (ν h : Fin N → ℝ) :
    aggErrorBoundDelta c₃ ν h =
      (1 + c₃) * Real.sqrt
        (∑ i : Fin N, ((2 / ν i) * Real.arccos (1 - ν i * h i) + h i) ^ 2) := by rfl

end DistributedDynamicsDefs

end Papers.arxiv_2108_12142
