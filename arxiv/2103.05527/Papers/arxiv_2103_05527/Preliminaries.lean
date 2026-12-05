module

/- Source paper attribution (adapted work):
   Adapted from: Rasoul Abazari, "Statistical convergence in g-metric spaces",
   arXiv:2103.05527 (2021-02-26), https://arxiv.org/abs/2103.05527.
   Copyright (c) 2021 Rasoul Abazari, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import PaperLib.Topology.MetricSpace.GMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.GMetricSpace.Convergence
public import PaperLib.Topology.MetricSpace.GMetricSpace.SymmetricGMetric

/-!
# Section 1 Preliminaries for Statistical Convergence in $g$-Metric Spaces

This module formalizes the Section 1 preliminaries of Rasoul Abazari,
*Statistical convergence in $g$-metric spaces* (`arXiv:2103.05527v1`,
`main.tex`), building on `PaperLib.Topology.GMetricSpace`:

1. **Section 1 definitions and remarks** (`Papers.arxiv_2103_05527.IsMustafaSimsGMetric`,
   `Papers.arxiv_2103_05527.IsGMetric`, `Papers.arxiv_2103_05527.isGMetric_one_iff`,
   `Papers.arxiv_2103_05527.isGMetric_two_iff_mustafaSims`,
   `Papers.arxiv_2103_05527.isGMetric_two_iff_symmetric`,
   `Papers.arxiv_2103_05527.inducedDist`, `Papers.arxiv_2103_05527.toMetricSpace`,
   `Papers.arxiv_2103_05527.ConvergesTo`, `Papers.arxiv_2103_05527.IsCauchySeq`,
   `Papers.arxiv_2103_05527.IsComplete`).
2. **Bundled structural inequalities** (`Papers.arxiv_2103_05527.structural_inequalities`):
   all seven inequalities of Theorem 1.1 for an order-$l$ $g$-metric, assembled from the
   individual bounds in `PaperLib.Topology.GMetricSpace`.
3. **Real-line order-$2$ and order-$1$ supremum $g$-metrics**
   (`Papers.arxiv_2103_05527.realMaxThreeMetric`,
   `Papers.arxiv_2103_05527.supDist_one_real_eq`): explicit evaluations on $\mathbb{R}$
   verifying the order-$2$ $g$-metric and Mustafa–Sims $G$-metric axioms, the order-$1$
   specialization $|x - y|$, and equivalence of sequential convergence for
   `Papers.arxiv_2103_05527.realMaxThreeMetric` with standard Euclidean convergence on
   $\mathbb{R}$ (`Papers.arxiv_2103_05527.convergesTo_ex2_1_iff`).

## Main declarations

- `Papers.arxiv_2103_05527.IsMustafaSimsGMetric`, `Papers.arxiv_2103_05527.IsGMetric`
- `Papers.arxiv_2103_05527.isGMetric_one_iff`,
  `Papers.arxiv_2103_05527.isGMetric_two_iff_mustafaSims`,
  `Papers.arxiv_2103_05527.isGMetric_two_iff_symmetric`
- `Papers.arxiv_2103_05527.inducedDist`, `Papers.arxiv_2103_05527.toMetricSpace`
- `Papers.arxiv_2103_05527.structural_inequalities`
- `Papers.arxiv_2103_05527.ConvergesTo`, `Papers.arxiv_2103_05527.IsCauchySeq`,
  `Papers.arxiv_2103_05527.IsComplete`
- `Papers.arxiv_2103_05527.realMaxThreeMetric`,
  `Papers.arxiv_2103_05527.realMaxThreeMetric_def`,
  `Papers.arxiv_2103_05527.realMaxThreeMetric_apply`,
  `Papers.arxiv_2103_05527.isGMetric_realMaxThreeMetric`,
  `Papers.arxiv_2103_05527.isMustafaSimsGMetric_realMaxThreeMetric`
- `Papers.arxiv_2103_05527.supDist_one_real_eq`,
  `Papers.arxiv_2103_05527.isGMetric_supDist_one_real`
- `Papers.arxiv_2103_05527.convergesTo_ex2_1_iff`

## Source correspondence

All references are to `arXiv:2103.05527v1` (`main.tex`):

- Definition 1.1 (lines 65–77): `Papers.arxiv_2103_05527.IsMustafaSimsGMetric`.
- Definition 1.2 (lines 82–94): `Papers.arxiv_2103_05527.IsGMetric`,
  `Papers.arxiv_2103_05527.isGMetric_one_iff`,
  `Papers.arxiv_2103_05527.isGMetric_two_iff_mustafaSims`,
  `Papers.arxiv_2103_05527.isGMetric_two_iff_symmetric`,
  `Papers.arxiv_2103_05527.inducedDist`, and `Papers.arxiv_2103_05527.toMetricSpace`.
- Theorem 1.1 (lines 96–115): `Papers.arxiv_2103_05527.structural_inequalities`.
- Definition 1.3 (lines 117–129): `Papers.arxiv_2103_05527.ConvergesTo`,
  `Papers.arxiv_2103_05527.IsCauchySeq`, and `Papers.arxiv_2103_05527.IsComplete`.
- Example 2.1 (lines 204–208) and Section 3 order-$1$/order-$2$ remarks (lines 382–385):
  `Papers.arxiv_2103_05527.realMaxThreeMetric`,
  `Papers.arxiv_2103_05527.realMaxThreeMetric_def`,
  `Papers.arxiv_2103_05527.realMaxThreeMetric_apply`,
  `Papers.arxiv_2103_05527.isGMetric_realMaxThreeMetric`,
  `Papers.arxiv_2103_05527.isMustafaSimsGMetric_realMaxThreeMetric`,
  `Papers.arxiv_2103_05527.supDist_one_real_eq`,
  `Papers.arxiv_2103_05527.isGMetric_supDist_one_real`, and
  `Papers.arxiv_2103_05527.convergesTo_ex2_1_iff`.

## Formalization Notes

- In `arXiv:2103.05527v1` (`main.tex`), Definition 1.2 (line 93)
  and Section 3 (lines 383–384) state that an order-$2$ $g$-metric is equivalent to a general
  Mustafa–Sims $G$-metric space (Definition 1.1). Because `(g3)` forces
  $g(x, x, y) = g(y, y, x)$ while Definition 1.1 permits asymmetric $G$-metrics, equivalence holds
  precisely for symmetric $G$-metrics (`Papers.arxiv_2103_05527.isGMetric_two_iff_mustafaSims`).
- In Theorem 1.1(4) (line 107), the summation upper bound is printed as $n$ instead of $l$;
  formalized over `Fin (l + 1)` matching the $(l + 1)$-tuple coordinates.
- In Theorem 1.1(7) (line 114), a closing parenthesis is omitted after $(l + 1 - s)$
  and the parameter restriction $1 \le s \le l$ is left implicit (at $s = 0$ or
  $s = l + 1$, the two-value tuple is constant and vanishes under $g$, whereas
  $g(x, \omega, \dots, \omega) > 0$ for $x \ne \omega$); formalized with `1 ≤ s → s ≤ l`.
- In Definition 1.3(1) (line 121), the tuple argument is printed as
  $g(x, x_1, \dots, x_l)$ rather than $g(x, x_{i_1}, \dots, x_{i_l})$;
  `Papers.arxiv_2103_05527.ConvergesTo` formalizes the indexed family $(x_{i_1}, \dots, x_{i_l})$.
-/

public section

namespace Papers.arxiv_2103_05527

open PaperLib
open GMetric
open scoped Topology

/-! ### Section 1 Definitions and Remarks -/

section Section1Definitions

/-- Mustafa–Sims $G$-metric predicate on three-argument distance functions. -/
public abbrev IsMustafaSimsGMetric := @GMetric.IsMustafaSimsGMetric

/-- Order-$l$ $g$-metric predicate on $(l + 1)$-tuple distance functions. -/
public abbrev IsGMetric := @GMetric.IsGMetric

/-- Equivalence between an order-$1$ $g$-metric and a standard metric on `X`. -/
theorem isGMetric_one_iff {X : Type*} {d : X → X → ℝ} :
    IsGMetric 1 (fun v ↦ d (v 0) (v 1)) ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ d x z + d z y :=
  GMetric.isGMetric_one_iff

/-- Characterization of an order-$2$ $g$-metric on triples `(v 0, v 1, v 2)` as a symmetric
Mustafa–Sims $G$-metric. -/
theorem isGMetric_two_iff_mustafaSims {X : Type*} {G : X → X → X → ℝ} :
    IsGMetric 2 (fun v : Fin 3 → X ↦ G (v 0) (v 1) (v 2)) ↔
      IsMustafaSimsGMetric G ∧ ∀ x y, G x x y = G y y x :=
  GMetric.isGMetric_two_iff_mustafaSims

/-- Characterization of an order-$2$ $g$-metric `g : (Fin 3 → X) → ℝ` as a symmetric
Mustafa–Sims $G$-metric. -/
theorem isGMetric_two_iff_symmetric {X : Type*} {g : (Fin 3 → X) → ℝ} :
    IsGMetric 2 g ↔
      IsMustafaSimsGMetric (fun x y z ↦ g ![x, y, z]) ∧ ∀ x y, g ![x, x, y] = g ![y, y, x] :=
  GMetric.isGMetric_two_iff_symmetric

/-- Induced two-point distance `g (pairVec l x y)` of an order-$l$ $g$-metric. -/
public abbrev inducedDist := @GMetric.inducedDist

/-- Canonical `MetricSpace` structure induced by an order-$l$ $g$-metric. -/
public noncomputable abbrev toMetricSpace := @GMetric.IsGMetric.toMetricSpace

end Section1Definitions

/-! ### Bundled Structural Inequalities -/

section StructuralInequalities

/-- Bundled structural inequalities for an order-$l$ $g$-metric: triangle inequalities for
block two-value tuples and pair tuples, left and right linear scaling bounds, the sum-of-pairs
bound, single-coordinate perturbation bound, index-count Lipschitz bound, and the reverse
polynomial comparison for $1 \le s \le l$. -/
theorem structural_inequalities {X : Type*} {l : ℕ} {g : (Fin (l + 1) → X) → ℝ}
    (hg : IsGMetric l g) :
    (∀ s ≤ l + 1, ∀ x y w,
      g (twoValVec l s x y) ≤ g (twoValVec l s x w) + g (twoValVec l s w y)) ∧
    (∀ x y w, g (pairVec l x y) ≤ g (pairVec l x w) + g (pairVec l w y)) ∧
    (∀ s ≤ l + 1, ∀ x w,
      g (twoValVec l s x w) ≤ (s : ℝ) * g (pairVec l x w) ∧
      g (twoValVec l s x w) ≤ ((l + 1 - s : ℕ) : ℝ) * g (pairVec l w x)) ∧
    (∀ v w, g v ≤ ∑ i : Fin (l + 1), g (pairVec l (v i) w)) ∧
    (∀ y w v,
      |g (Fin.cons y v) - g (Fin.cons w v)| ≤ max (g (pairVec l y w)) (g (pairVec l w y))) ∧
    (∀ s ≤ l + 1, ∀ s' ≤ l + 1, ∀ x w,
      |g (twoValVec l s x w) - g (twoValVec l s' x w)| ≤
        |(s : ℝ) - (s' : ℝ)| * g (pairVec l x w)) ∧
    (∀ s, 1 ≤ s → s ≤ l → ∀ x w,
      g (pairVec l x w) ≤
        (1 + ((s : ℝ) - 1) * ((l + 1 : ℝ) - (s : ℝ))) * g (twoValVec l s x w)) :=
  ⟨fun _ hs x y w ↦ hg.twoVal_triangle hs x y w,
    fun x y w ↦ hg.pair_triangle x y w,
    fun _ hs x w ↦ ⟨hg.twoVal_le_mul_left hs x w, hg.twoVal_le_mul_right hs x w⟩,
    fun v w ↦ hg.le_sum_pair v w,
    fun y w v ↦ hg.abs_sub_cons_le_max y w v,
    fun _ hs _ hs' x w ↦ hg.abs_sub_twoVal_le hs hs' x w,
    fun _ hs₁ hs₂ x w ↦ hg.pair_le_mul_twoVal hs₁ hs₂ x w⟩

end StructuralInequalities

/-! ### Sequential Convergence and Completeness -/

section ConvergenceRecalls

/-- Sequential convergence predicate in an order-$l$ $g$-metric space. -/
public abbrev ConvergesTo := @GMetric.ConvergesTo

/-- Cauchy sequence predicate in an order-$l$ $g$-metric space. -/
public abbrev IsCauchySeq := @GMetric.IsCauchySeq

/-- Completeness predicate for an order-$l$ $g$-metric space. -/
public abbrev IsComplete := @GMetric.IsComplete

end ConvergenceRecalls

/-! ### Concrete Real-Line Witnesses -/

section RealExamples

/-- Three-point supremum metric on $\mathbb{R}$ given by `GMetric.supDist (X := ℝ) 2`. -/
@[expose] def realMaxThreeMetric (v : Fin 3 → ℝ) : ℝ := supDist (X := ℝ) 2 v

/-- Definitional unfolding of `Papers.arxiv_2103_05527.realMaxThreeMetric`. -/
lemma realMaxThreeMetric_def (v : Fin 3 → ℝ) :
    realMaxThreeMetric v = supDist (X := ℝ) 2 v := rfl

/-- Coordinate evaluation of `Papers.arxiv_2103_05527.realMaxThreeMetric` on triples
`![x, y, z]`. -/
@[simp]
lemma realMaxThreeMetric_apply (x y z : ℝ) :
    realMaxThreeMetric ![x, y, z] = max |x - y| (max |x - z| |y - z|) := by
  rw [realMaxThreeMetric_def, supDist_two_eq]
  simp only [Real.dist_eq]

/-- `Papers.arxiv_2103_05527.realMaxThreeMetric` is an order-$2$ $g$-metric on $\mathbb{R}$. -/
theorem isGMetric_realMaxThreeMetric : IsGMetric 2 realMaxThreeMetric := by
  have h : realMaxThreeMetric = supDist (X := ℝ) 2 := funext realMaxThreeMetric_def
  rw [h]
  exact isGMetric_supDist_real (by omega)

/-- The three-variable function `(x, y, z) ↦ max |x - y| (max |x - z| |y - z|)` on $\mathbb{R}$
is a Mustafa–Sims $G$-metric. -/
theorem isMustafaSimsGMetric_realMaxThreeMetric :
    IsMustafaSimsGMetric (fun x y z : ℝ ↦ max |x - y| (max |x - z| |y - z|)) := by
  have h : (fun x y z : ℝ ↦ max |x - y| (max |x - z| |y - z|)) =
      fun x y z : ℝ ↦ realMaxThreeMetric ![x, y, z] := by
    funext x y z
    exact (realMaxThreeMetric_apply x y z).symm
  rw [h]
  exact isGMetric_realMaxThreeMetric.isMustafaSimsGMetric

/-- At order $1$, `GMetric.supDist (X := ℝ) 1 ![x, y]` reduces to `|x - y|`. -/
theorem supDist_one_real_eq (x y : ℝ) :
    supDist (X := ℝ) 1 ![x, y] = |x - y| := by
  rw [supDist_one_eq, Real.dist_eq]
  rfl

/-- `GMetric.supDist (X := ℝ) 1` is an order-$1$ $g$-metric on $\mathbb{R}$. -/
theorem isGMetric_supDist_one_real : IsGMetric 1 (supDist (X := ℝ) 1) :=
  isGMetric_supDist_real le_rfl

/-- Sequential convergence with respect to `Papers.arxiv_2103_05527.realMaxThreeMetric`
coincides with standard convergence on $\mathbb{R}$. -/
theorem convergesTo_ex2_1_iff {xseq : ℕ → ℝ} {x : ℝ} :
    ConvergesTo realMaxThreeMetric xseq x ↔ Filter.Tendsto xseq Filter.atTop (𝓝 x) := by
  have h : realMaxThreeMetric = supDist (X := ℝ) 2 := funext realMaxThreeMetric_def
  rw [h]
  exact convergesTo_supDist_iff_tendsto (by omega)

end RealExamples

end Papers.arxiv_2103_05527
