module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid B. Sokolinsky, Irina M.
   Sokolinskaya, "FRaGenLP: A Generator of Random Linear Programming Problems for Cluster
   Computing Systems", arXiv:2105.10384 (v1), https://arxiv.org/abs/2105.10384, DOI:
   https://doi.org/10.1007/978-3-030-81691-9_12. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Optimization.FirstOrder.StripeProjection.Basic

/-!
# Core Definitions for FRaGenLP Random Linear Programming Generator

Core mathematical objects for the FRaGenLP method of generating feasible bounded random linear
programming problems in Euclidean space `EuclideanSpace ℝ (Fin n)`, reusing
`InnerProductSpace.hyperplaneProj` from `PaperLib.Optimization.StripeProjection.Basic`.

## Main declarations

- `Papers.arxiv_2105_10384.totalConstraints`: total inequality count `m = 2 * n + 1 + d`.
- `Papers.arxiv_2105_10384.supportConstraint`: the `2 * n + 1` support inequalities bounding the
  hypercube `[0, α]^n` and cutting off the farthest vertex.
- `Papers.arxiv_2105_10384.supportFeasible`: feasible region defined by the support inequalities.
- `Papers.arxiv_2105_10384.objectiveVec`, `Papers.arxiv_2105_10384.objectiveVal`: the objective
  coefficient vector `c = θ (n, n - 1, ..., 1)` and linear objective `f(x) = ⟪c, x⟫`.
- `Papers.arxiv_2105_10384.supportMaximizer`: the unique maximizer `(α, ..., α, α / 2)` when
  `d = 0`.
- `Papers.arxiv_2105_10384.center`, `Papers.arxiv_2105_10384.distH`,
  `Papers.arxiv_2105_10384.projHyperplane`: bounding hypercube center `h`, hyperplane distance
  `dist_h(a, b)`, and orthogonal projection `π(h, a, b)`.
- `Papers.arxiv_2105_10384.likeConstraint`: similarity metric between two linear inequalities.
- `Papers.arxiv_2105_10384.inCandidateBox`: parameter box `[-a_max, a_max]^n × [-b_max, b_max]`
  for candidate random draws (formula `(6)`).
- `Papers.arxiv_2105_10384.acceptRandomConstraint`: geometric filtering predicates for a candidate
  random inequality.
- `Papers.arxiv_2105_10384.LinearProgram`: linear program carrier `(A, B, c)` with feasible set
  and optimality predicate.

## Source correspondence

Formalizes Section 2 (``, formulas `(1)`--`(18)`) of Leonid B. Sokolinsky and
Irina M. Sokolinskaya, *FRaGenLP: A Generator of Random Linear Programming Problems for Cluster
Computing Systems*, `arXiv:2105.10384v1` (`21_CCIS-LPP_Generator.tex`, lines 63--117).

## Formalization notes

None in this module; see `Papers/arxiv_2105_10384/README.md` (`## Formalization Notes`) for notes on
Section 2 (`line 142`) and the pseudocode comparisons.
-/

public section

namespace Papers.arxiv_2105_10384

open PaperLib
open scoped RealInnerProductSpace

noncomputable section

/-- Total number `m = 2 * n + 1 + d` of inequalities generated for dimension `n` and `d` random
inequalities (formula `(2)` in `arXiv:2105.10384v1`). -/
def totalConstraints (n d : ℕ) : ℕ :=
  2 * n + 1 + d

theorem totalConstraints_def (n d : ℕ) :
    totalConstraints n d = 2 * n + 1 + d := by
  delta totalConstraints; rfl

/-- Center `h = (α / 2, ..., α / 2)` of the bounding hypercube `[0, α]^n`
(formula `(8)` in `arXiv:2105.10384v1`). -/
def center (n : ℕ) (α : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ α / 2)

theorem center_def (n : ℕ) (α : ℝ) :
    center n α = WithLp.toLp 2 (fun _ : Fin n ↦ α / 2) := by
  delta center; rfl

@[simp]
theorem center_apply (n : ℕ) (α : ℝ) (j : Fin n) :
    center n α j = α / 2 := by
  delta center; rfl

/-- Objective function coefficient vector `c = θ (n, n - 1, ..., 1)`
(formula `(3)` in `arXiv:2105.10384v1`). -/
def objectiveVec (n : ℕ) (θ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ θ * ((n - j.val : ℕ) : ℝ))

theorem objectiveVec_def (n : ℕ) (θ : ℝ) :
    objectiveVec n θ = WithLp.toLp 2 (fun j : Fin n ↦ θ * ((n - j.val : ℕ) : ℝ)) := by
  delta objectiveVec; rfl

@[simp]
theorem objectiveVec_apply (n : ℕ) (θ : ℝ) (j : Fin n) :
    objectiveVec n θ j = θ * ((n - j.val : ℕ) : ℝ) := by
  delta objectiveVec; rfl

/-- Linear objective function `f(x) = ⟪c, x⟫` (formula `(7)` in `arXiv:2105.10384v1`). -/
def objectiveVal (n : ℕ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪objectiveVec n θ, x⟫

theorem objectiveVal_def (n : ℕ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    objectiveVal n θ x = ⟪objectiveVec n θ, x⟫ := by
  delta objectiveVal; rfl

theorem objectiveVal_eq_sum (n : ℕ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    objectiveVal n θ x = ∑ j : Fin n, θ * ((n - j.val : ℕ) : ℝ) * x j := by
  simp [objectiveVal_def, PiLp.inner_apply, mul_comm]

/-- Candidate optimal point `x̄ = (α, ..., α, α / 2)` for the support-only linear program (`d = 0`)
(formula `(5)` in `arXiv:2105.10384v1`). -/
def supportMaximizer (n : ℕ) (α : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ if j.val + 1 < n then α else α / 2)

theorem supportMaximizer_def (n : ℕ) (α : ℝ) :
    supportMaximizer n α =
      WithLp.toLp 2 (fun j : Fin n ↦ if j.val + 1 < n then α else α / 2) := by
  delta supportMaximizer; rfl

@[simp]
theorem supportMaximizer_apply (n : ℕ) (α : ℝ) (j : Fin n) :
    supportMaximizer n α j = if j.val + 1 < n then α else α / 2 := by
  delta supportMaximizer; rfl

/-- The `i`-th support inequality `(a_i, b_i)` (`i : Fin (2 * n + 1)`) representing `⟪a_i, x⟫ ≤ b_i`
from system `(1)` in `arXiv:2105.10384v1`:
- `0 ≤ i < n`: `x_i ≤ α`;
- `n ≤ i < 2 * n`: `-x_{i - n} ≤ 0`;
- `i = 2 * n`: `∑ j, x_j ≤ (n - 1) * α + α / 2`. -/
def supportConstraint (n : ℕ) (α : ℝ) (i : Fin (2 * n + 1)) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  if h1 : i.val < n then
    (EuclideanSpace.single ⟨i.val, h1⟩ 1, α)
  else if h2 : i.val < 2 * n then
    (-EuclideanSpace.single ⟨i.val - n, by omega⟩ 1, 0)
  else
    (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), ((n : ℝ) - 1) * α + α / 2)

theorem supportConstraint_def (n : ℕ) (α : ℝ) (i : Fin (2 * n + 1)) :
    supportConstraint n α i =
      if h1 : i.val < n then
        (EuclideanSpace.single ⟨i.val, h1⟩ 1, α)
      else if h2 : i.val < 2 * n then
        (-EuclideanSpace.single ⟨i.val - n, by omega⟩ 1, 0)
      else
        (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), ((n : ℝ) - 1) * α + α / 2) := by
  delta supportConstraint; rfl

/-- Ordered list of the `2 * n + 1` support constraints `(A_S, B_S)`
(step `AddSupport` in Algorithms 1 and 2 of `arXiv:2105.10384v1`). -/
def supportConstraintsList (n : ℕ) (α : ℝ) : List (EuclideanSpace ℝ (Fin n) × ℝ) :=
  List.ofFn (supportConstraint n α)

theorem supportConstraintsList_def (n : ℕ) (α : ℝ) :
    supportConstraintsList n α = List.ofFn (supportConstraint n α) := by
  delta supportConstraintsList; rfl

@[simp]
theorem length_supportConstraintsList (n : ℕ) (α : ℝ) :
    (supportConstraintsList n α).length = 2 * n + 1 := by
  simp [supportConstraintsList_def]

/-- Feasible region defined by the `2 * n + 1` support inequalities
(formula `(1)` in `arXiv:2105.10384v1`). -/
def supportFeasible (n : ℕ) (α : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin (2 * n + 1),
    ⟪(supportConstraint n α i).1, x⟫ ≤ (supportConstraint n α i).2}

theorem supportFeasible_def (n : ℕ) (α : ℝ) :
    supportFeasible n α =
      {x | ∀ i : Fin (2 * n + 1),
        ⟪(supportConstraint n α i).1, x⟫ ≤ (supportConstraint n α i).2} := by
  delta supportFeasible; rfl

@[simp]
theorem mem_supportFeasible_iff (n : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ supportFeasible n α ↔
      ∀ i : Fin (2 * n + 1),
        ⟪(supportConstraint n α i).1, x⟫ ≤ (supportConstraint n α i).2 := by
  rw [supportFeasible_def]; rfl

/-- Euclidean distance `dist_h(a, b) = |⟪a, h⟫ - b| / ‖a‖` from `h` to the hyperplane
`⟪a, x⟫ = b` (formula `(9)` in `arXiv:2105.10384v1`). -/
def distH {n : ℕ} (h a : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  |⟪a, h⟫ - b| / ‖a‖

theorem distH_def {n : ℕ} (h a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    distH h a b = |⟪a, h⟫ - b| / ‖a‖ := by
  delta distH; rfl

@[simp]
theorem distH_nonneg {n : ℕ} (h a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    (0 : ℝ) ≤ distH h a b := by
  rw [distH_def]
  exact div_nonneg (abs_nonneg _) (norm_nonneg _)

/-- Orthogonal projection `π(h, a, b) = h - ((⟪a, h⟫ - b) / ‖a‖^2) • a` of `h` onto the
hyperplane `⟪a, x⟫ = b` (formula `(10)` in `arXiv:2105.10384v1`), reusing
`InnerProductSpace.hyperplaneProj` from `PaperLib.Optimization.StripeProjection.Basic`. -/
abbrev projHyperplane {n : ℕ} (h a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  InnerProductSpace.hyperplaneProj a b h

theorem projHyperplane_eq_hyperplaneProj {n : ℕ} (h a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    projHyperplane h a b = InnerProductSpace.hyperplaneProj a b h :=
  rfl

theorem projHyperplane_def {n : ℕ} (h a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    projHyperplane h a b = h - ((⟪a, h⟫ - b) / ‖a‖ ^ 2) • a :=
  InnerProductSpace.hyperplaneProj_def a b h

/-- Parallelism discrepancy `δ = ‖a₁ / ‖a₁‖ - a₂ / ‖a₂‖‖` between two hyperplane normal vectors
(section 2, line 112 of `arXiv:2105.10384v1`). -/
def parallelMeasure {n : ℕ} (a₁ a₂ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖(‖a₁‖⁻¹) • a₁ - (‖a₂‖⁻¹) • a₂‖

theorem parallelMeasure_def {n : ℕ} (a₁ a₂ : EuclideanSpace ℝ (Fin n)) :
    parallelMeasure a₁ a₂ = ‖(‖a₁‖⁻¹) • a₁ - (‖a₂‖⁻¹) • a₂‖ := by
  delta parallelMeasure; rfl

/-- Normalized constant-term separation `σ = |b₁ / ‖a₁‖ - b₂ / ‖a₂‖|` between two linear
inequalities (section 2, line 114 of `arXiv:2105.10384v1`). -/
def closenessMeasure {n : ℕ} (a₁ : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ)
    (a₂ : EuclideanSpace ℝ (Fin n)) (b₂ : ℝ) : ℝ :=
  |b₁ / ‖a₁‖ - b₂ / ‖a₂‖|

theorem closenessMeasure_def {n : ℕ} (a₁ : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ)
    (a₂ : EuclideanSpace ℝ (Fin n)) (b₂ : ℝ) :
    closenessMeasure a₁ b₁ a₂ b₂ = |b₁ / ‖a₁‖ - b₂ / ‖a₂‖| := by
  delta closenessMeasure; rfl

/-- Similarity predicate `like(a₁, b₁, a₂, b₂)` determining whether two linear inequalities are
nearly parallel (`parallelMeasure < lMax`) and nearly concurrent (`closenessMeasure < sMin`)
(formulas `(15)`, `(17)`, `(18)` in `arXiv:2105.10384v1`). -/
def likeConstraint {n : ℕ} (lMax sMin : ℝ) (a₁ : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ)
    (a₂ : EuclideanSpace ℝ (Fin n)) (b₂ : ℝ) : Prop :=
  parallelMeasure a₁ a₂ < lMax ∧ closenessMeasure a₁ b₁ a₂ b₂ < sMin

theorem likeConstraint_def {n : ℕ} (lMax sMin : ℝ) (a₁ : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ)
    (a₂ : EuclideanSpace ℝ (Fin n)) (b₂ : ℝ) :
    likeConstraint lMax sMin a₁ b₁ a₂ b₂ ↔
      parallelMeasure a₁ a₂ < lMax ∧ closenessMeasure a₁ b₁ a₂ b₂ < sMin := by
  delta likeConstraint; rfl

/-- Sign-reversal normalization ensuring `⟪a', h⟫ ≤ b'` (steps 9--11 of Algorithm 1 and slave
steps 9--11 of Algorithm 2 in `arXiv:2105.10384v1`). -/
def normalizeSign {n : ℕ} (h a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  if ⟪a, h⟫ ≤ b then (a, b) else (-a, -b)

theorem normalizeSign_def {n : ℕ} (h a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    normalizeSign h a b = if ⟪a, h⟫ ≤ b then (a, b) else (-a, -b) := by
  delta normalizeSign; rfl

/-- Candidate random draw parameter box `|a_j| ≤ aMax` and `|b| ≤ bMax`
(formula `(6)` in `arXiv:2105.10384v1`). -/
def inCandidateBox (n : ℕ) (aMax bMax : ℝ) (raw : EuclideanSpace ℝ (Fin n) × ℝ) : Prop :=
  (∀ j : Fin n, |raw.1 j| ≤ aMax) ∧ |raw.2| ≤ bMax

theorem inCandidateBox_def (n : ℕ) (aMax bMax : ℝ) (raw : EuclideanSpace ℝ (Fin n) × ℝ) :
    inCandidateBox n aMax bMax raw ↔
      (∀ j : Fin n, |raw.1 j| ≤ aMax) ∧ |raw.2| ≤ bMax := by
  delta inCandidateBox; rfl

/-- Geometric acceptance conditions `(11)`--`(13)` for a candidate random inequality
`⟪a, x⟫ ≤ b` relative to hypercube center `h = center n α` (`arXiv:2105.10384v1`). -/
def acceptRandomConstraint (n : ℕ) (α θ ρ : ℝ) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) : Prop :=
  ⟪a, center n α⟫ ≤ b ∧
    (ρ < distH (center n α) a b ∧ distH (center n α) a b ≤ θ) ∧
    objectiveVal n θ (center n α) < objectiveVal n θ (projHyperplane (center n α) a b)

theorem acceptRandomConstraint_def (n : ℕ) (α θ ρ : ℝ) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    acceptRandomConstraint n α θ ρ a b ↔
      ⟪a, center n α⟫ ≤ b ∧
        (ρ < distH (center n α) a b ∧ distH (center n α) a b ≤ θ) ∧
        objectiveVal n θ (center n α) < objectiveVal n θ (projHyperplane (center n α) a b) := by
  delta acceptRandomConstraint; rfl

/-- Dissimilarity of `(a, b)` against all inequalities in `existing`
(formula `(14)` in `arXiv:2105.10384v1`). -/
def dissimilarToConstraints {n : ℕ} (lMax sMin : ℝ)
    (existing : List (EuclideanSpace ℝ (Fin n) × ℝ))
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) : Prop :=
  ∀ p ∈ existing, ¬ likeConstraint lMax sMin a b p.1 p.2

theorem dissimilarToConstraints_def {n : ℕ} (lMax sMin : ℝ)
    (existing : List (EuclideanSpace ℝ (Fin n) × ℝ))
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    dissimilarToConstraints lMax sMin existing a b ↔
      ∀ p ∈ existing, ¬ likeConstraint lMax sMin a b p.1 p.2 := by
  delta dissimilarToConstraints; rfl

/-- Pairwise dissimilarity of a list of linear inequalities `(a_i, b_i)`. -/
def PairwiseDissimilar {n : ℕ} (lMax sMin : ℝ)
    (cs : List (EuclideanSpace ℝ (Fin n) × ℝ)) : Prop :=
  cs.Pairwise (fun p q ↦ ¬ likeConstraint lMax sMin p.1 p.2 q.1 q.2)

theorem pairwiseDissimilar_def {n : ℕ} (lMax sMin : ℝ)
    (cs : List (EuclideanSpace ℝ (Fin n) × ℝ)) :
    PairwiseDissimilar lMax sMin cs ↔
      cs.Pairwise (fun p q ↦ ¬ likeConstraint lMax sMin p.1 p.2 q.1 q.2) := by
  delta PairwiseDissimilar; rfl

/-- Linear programming problem `max ⟪c, x⟫` subject to `⟪a_i, x⟫ ≤ b_i` for `(a_i, b_i) ∈
constraints`, representing the output `(A, B, c)` of FRaGenLP. -/
@[ext]
structure LinearProgram (n : ℕ) where
  /-- List of linear inequality constraints `(a_i, b_i)` encoding `⟪a_i, x⟫ ≤ b_i`. -/
  constraints : List (EuclideanSpace ℝ (Fin n) × ℝ)
  /-- Linear objective coefficient vector `c`. -/
  objective : EuclideanSpace ℝ (Fin n)

/-- Feasible region `{x | ∀ (a, b) ∈ lp.constraints, ⟪a, x⟫ ≤ b}` of a linear program. -/
def LinearProgram.feasibleSet {n : ℕ} (lp : LinearProgram n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ p ∈ lp.constraints, ⟪p.1, x⟫ ≤ p.2}

theorem LinearProgram.feasibleSet_def {n : ℕ} (lp : LinearProgram n) :
    lp.feasibleSet = {x | ∀ p ∈ lp.constraints, ⟪p.1, x⟫ ≤ p.2} := by
  delta LinearProgram.feasibleSet; rfl

@[simp]
theorem LinearProgram.mem_feasibleSet_iff {n : ℕ} (lp : LinearProgram n)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ lp.feasibleSet ↔ ∀ p ∈ lp.constraints, ⟪p.1, x⟫ ≤ p.2 := by
  rw [LinearProgram.feasibleSet_def]; rfl

/-- Optimality predicate for `x` maximizing `⟪lp.objective, ·⟫` over `lp.feasibleSet`. -/
def LinearProgram.isOptimal {n : ℕ} (lp : LinearProgram n)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ lp.feasibleSet ∧ ∀ y ∈ lp.feasibleSet, ⟪lp.objective, y⟫ ≤ ⟪lp.objective, x⟫

theorem LinearProgram.isOptimal_def {n : ℕ} (lp : LinearProgram n)
    (x : EuclideanSpace ℝ (Fin n)) :
    lp.isOptimal x ↔
      x ∈ lp.feasibleSet ∧ ∀ y ∈ lp.feasibleSet, ⟪lp.objective, y⟫ ≤ ⟪lp.objective, x⟫ := by
  delta LinearProgram.isOptimal; rfl

end

end Papers.arxiv_2105_10384
