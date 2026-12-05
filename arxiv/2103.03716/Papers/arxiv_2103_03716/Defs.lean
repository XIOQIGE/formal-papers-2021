module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Aldeghi, Florian Häse, Riley J.
   Hickman, Isaac Tamblyn, and Alán Aspuru-Guzik, "Golem: An algorithm for robust experiment and
   process optimization", arXiv:2103.03716 (v2), https://arxiv.org/abs/2103.03716, DOI:
   https://doi.org/10.1039/D1SC01545A. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.FiniteTessellation
public import Mathlib.Probability.CDF

/-!
# Core Definitions for Golem Robust Optimization (`arXiv:2103.03716v2`)

Thin definitions module declaring the deterministic and probabilistic robust counterparts,
continuous regression trees, and regression tree ensembles from Aldeghi et al.
(`arXiv:2103.03716v2`).
-/

public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2103_03716

/-- Re-export of canonical finite measurable tessellations (`MeasureTheory.FiniteTessellation`). -/
public abbrev FiniteTessellation := MeasureTheory.FiniteTessellation

/-- Re-export of canonical extended-real half-open box intervals (`MeasureTheory.BoxInterval`). -/
public abbrev BoxInterval := MeasureTheory.BoxInterval

/-- Re-export of canonical $D$-dimensional axis-aligned boxes (`MeasureTheory.AxisBox`). -/
public abbrev AxisBox := MeasureTheory.AxisBox

/-! ### Deterministic and probabilistic robust counterparts -/

section Counterparts

variable {E Δ : Type*}

/-- Deterministic worst-case robust counterpart
$g_{\mathrm{det}}(\bm{x}) = \sup_{\bm{z} \in \mathcal{U}(\bm{x})} f(\bm{z})$. -/
@[expose]
noncomputable def worstCaseObjective (f : E → ℝ) (U : E → Set E) (x : E) : ℝ :=
  sSup (f '' U x)

lemma worstCaseObjective_def (f : E → ℝ) (U : E → Set E) (x : E) :
    worstCaseObjective f U x = sSup (f '' U x) := rfl

/-- Parametric worst-case robust counterpart
$g_{\mathrm{det}}(\bm{x}; \delta) = \sup_{\bm{z} \in \mathcal{U}(\bm{x}, \delta)} f(\bm{z})$. -/
@[expose]
noncomputable def worstCaseObjectiveWithScale (f : E → ℝ) (U : E → Δ → Set E)
    (δ : Δ) (x : E) : ℝ :=
  sSup (f '' U x δ)

lemma worstCaseObjectiveWithScale_def (f : E → ℝ) (U : E → Δ → Set E) (δ : Δ) (x : E) :
    worstCaseObjectiveWithScale f U δ x = sSup (f '' U x δ) := rfl

/-- Probabilistic average-case robust counterpart
$g(\bm{x}) = \mathbb{E}_{\bm{\delta} \sim \mu}[f(\bm{x} + \bm{\delta})]$. -/
@[expose]
noncomputable def probabilisticObjective [Add E] [MeasurableSpace E]
    (f : E → ℝ) (μ : Measure E) (x : E) : ℝ :=
  ∫ δ, f (x + δ) ∂μ

lemma probabilisticObjective_def [Add E] [MeasurableSpace E]
    (f : E → ℝ) (μ : Measure E) (x : E) :
    probabilisticObjective f μ x = ∫ δ, f (x + δ) ∂μ := rfl

end Counterparts

/-! ### Continuous regression trees and tree ensembles -/

/-- Recursive axis-aligned binary regression tree over $\mathbb{R}^D$. -/
inductive RegressionTree (D : ℕ) where
  /-- Leaf predicting constant value $v \in \mathbb{R}$. -/
  | leaf (val : ℝ) : RegressionTree D
  /-- Internal split node along coordinate `dim` at threshold `thresh`. -/
  | node (dim : Fin D) (thresh : ℝ) (left right : RegressionTree D) : RegressionTree D

namespace RegressionTree

/-- Pointwise evaluation of a continuous regression tree on $\bm{x} \in \mathbb{R}^D$. -/
@[expose]
noncomputable def eval {D : ℕ} : RegressionTree D → (Fin D → ℝ) → ℝ
  | leaf v, _ => v
  | node d t l r, x => if x d ≤ t then l.eval x else r.eval x

@[simp] lemma eval_leaf {D : ℕ} (v : ℝ) (x : Fin D → ℝ) :
    (leaf v : RegressionTree D).eval x = v := rfl

@[simp] lemma eval_node {D : ℕ} (d : Fin D) (t : ℝ) (l r : RegressionTree D) (x : Fin D → ℝ) :
    (node d t l r).eval x = if x d ≤ t then l.eval x else r.eval x := rfl

/-- Number of leaves $M \in \mathbb{N}^*$ of a regression tree. -/
@[expose]
def numLeaves {D : ℕ} : RegressionTree D → ℕ
  | leaf _ => 1
  | node _ _ l r => l.numLeaves + r.numLeaves

@[simp] lemma numLeaves_leaf {D : ℕ} (v : ℝ) : (leaf v : RegressionTree D).numLeaves = 1 := rfl
@[simp] lemma numLeaves_node {D : ℕ} (d : Fin D) (t : ℝ) (l r : RegressionTree D) :
    (node d t l r).numLeaves = l.numLeaves + r.numLeaves := rfl

/-- Maximum root-to-leaf depth of a regression tree. -/
@[expose]
def depth {D : ℕ} : RegressionTree D → ℕ
  | leaf _ => 0
  | node _ _ l r => 1 + max l.depth r.depth

@[simp] lemma depth_leaf {D : ℕ} (v : ℝ) : (leaf v : RegressionTree D).depth = 0 := rfl
@[simp] lemma depth_node {D : ℕ} (d : Fin D) (t : ℝ) (l r : RegressionTree D) :
    (node d t l r).depth = 1 + max l.depth r.depth := rfl

/-- Leaf tiles `(AxisBox D, ℝ)` generated inside bounding box `B`. -/
@[expose]
noncomputable def leavesIn {D : ℕ} : RegressionTree D → AxisBox D → List (AxisBox D × ℝ)
  | leaf v, B => [(B, v)]
  | node d t l r, B => l.leavesIn (B.splitLeft d t) ++ r.leavesIn (B.splitRight d t)

@[simp] lemma leavesIn_leaf {D : ℕ} (v : ℝ) (B : AxisBox D) :
    (leaf v : RegressionTree D).leavesIn B = [(B, v)] := rfl

@[simp] lemma leavesIn_node {D : ℕ} (d : Fin D) (t : ℝ) (l r : RegressionTree D) (B : AxisBox D) :
    (node d t l r).leavesIn B = l.leavesIn (B.splitLeft d t) ++ r.leavesIn (B.splitRight d t) :=
  rfl

/-- Finite axis-aligned tessellation $\{\mathcal{T}_m^D, f_m\}_{m=1}^M$ of $\mathbb{R}^D$. -/
@[expose]
noncomputable def leaves {D : ℕ} (T : RegressionTree D) : List (AxisBox D × ℝ) :=
  T.leavesIn (AxisBox.univ D)

lemma leaves_def {D : ℕ} (T : RegressionTree D) :
    T.leaves = T.leavesIn (AxisBox.univ D) := rfl

/-- Closed-form Golem expectation $\sum_m f_m \prod_d (F_d(u_{m,d}) - F_d(l_{m,d}))$. -/
@[expose]
noncomputable def golemExpectation {D : ℕ} (T : RegressionTree D) (ν : Fin D → Measure ℝ) : ℝ :=
  ∑ i : Fin T.leaves.length,
    (T.leaves[i]).2 * ∏ d : Fin D, ((T.leaves[i]).1.coord d).cdfDiff (ν d)

lemma golemExpectation_def {D : ℕ} (T : RegressionTree D) (ν : Fin D → Measure ℝ) :
    T.golemExpectation ν =
      ∑ i : Fin T.leaves.length,
        (T.leaves[i]).2 * ∏ d : Fin D, ((T.leaves[i]).1.coord d).cdfDiff (ν d) := rfl

/-- Recursive Golem expectation of a subtree restricted to `B`. -/
@[expose]
noncomputable def golemExpectationIn {D : ℕ} :
    RegressionTree D → AxisBox D → (Fin D → Measure ℝ) → ℝ
  | leaf v, B, ν => v * ∏ d : Fin D, (B.coord d).cdfDiff (ν d)
  | node d t l r, B, ν =>
      l.golemExpectationIn (B.splitLeft d t) ν + r.golemExpectationIn (B.splitRight d t) ν

@[simp] lemma golemExpectationIn_leaf {D : ℕ} (v : ℝ) (B : AxisBox D) (ν : Fin D → Measure ℝ) :
    (leaf v : RegressionTree D).golemExpectationIn B ν =
      v * ∏ d : Fin D, (B.coord d).cdfDiff (ν d) := rfl

@[simp] lemma golemExpectationIn_node {D : ℕ} (d : Fin D) (t : ℝ) (l r : RegressionTree D)
    (B : AxisBox D) (ν : Fin D → Measure ℝ) :
    (node d t l r).golemExpectationIn B ν =
      l.golemExpectationIn (B.splitLeft d t) ν + r.golemExpectationIn (B.splitRight d t) ν := rfl

/-- Closed-form Golem second moment $\sum_m f_m^2 \prod_d (F_d(u_{m,d}) - F_d(l_{m,d}))$. -/
@[expose]
noncomputable def golemSecondMoment {D : ℕ} (T : RegressionTree D) (ν : Fin D → Measure ℝ) : ℝ :=
  ∑ i : Fin T.leaves.length,
    (T.leaves[i]).2 ^ 2 * ∏ d : Fin D, ((T.leaves[i]).1.coord d).cdfDiff (ν d)

lemma golemSecondMoment_def {D : ℕ} (T : RegressionTree D) (ν : Fin D → Measure ℝ) :
    T.golemSecondMoment ν =
      ∑ i : Fin T.leaves.length,
        (T.leaves[i]).2 ^ 2 * ∏ d : Fin D, ((T.leaves[i]).1.coord d).cdfDiff (ν d) := rfl

end RegressionTree

/-- Finite ensemble of $T$ regression trees over $\mathbb{R}^D$. -/
@[ext]
structure TreeEnsemble (D : ℕ) where
  /-- Number of trees $T$. -/
  size : ℕ
  /-- Indexed family of regression trees $f_1, \dots, f_T$. -/
  trees : Fin size → RegressionTree D

namespace TreeEnsemble

/-- Ensemble prediction $\bar{f}(\bm{x}) = \frac{1}{T} \sum_{t=1}^T f_t(\bm{x})$. -/
@[expose]
noncomputable def eval {D : ℕ} (E : TreeEnsemble D) (x : Fin D → ℝ) : ℝ :=
  (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).eval x

lemma eval_def {D : ℕ} (E : TreeEnsemble D) (x : Fin D → ℝ) :
    E.eval x = (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).eval x := rfl

/-- Closed-form Golem expectation for a tree ensemble. -/
@[expose]
noncomputable def golemExpectation {D : ℕ} (E : TreeEnsemble D) (ν : Fin D → Measure ℝ) : ℝ :=
  (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).golemExpectation ν

lemma golemExpectation_def {D : ℕ} (E : TreeEnsemble D) (ν : Fin D → Measure ℝ) :
    E.golemExpectation ν =
      (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).golemExpectation ν := rfl

/-- Closed-form Golem second moment for a tree ensemble via pairwise leaf intersections. -/
@[expose]
noncomputable def golemSecondMoment {D : ℕ} (E : TreeEnsemble D) (ν : Fin D → Measure ℝ) : ℝ :=
  (E.size : ℝ)⁻¹ ^ 2 *
    ∑ t₁ : Fin E.size, ∑ t₂ : Fin E.size,
      ∑ i₁ : Fin (E.trees t₁).leaves.length, ∑ i₂ : Fin (E.trees t₂).leaves.length,
        ((E.trees t₁).leaves[i₁]).2 * ((E.trees t₂).leaves[i₂]).2 *
          ∏ d : Fin D,
            BoxInterval.cdfDiff
              ((((E.trees t₁).leaves[i₁]).1.coord d).inter
                (((E.trees t₂).leaves[i₂]).1.coord d)) (ν d)

lemma golemSecondMoment_def {D : ℕ} (E : TreeEnsemble D) (ν : Fin D → Measure ℝ) :
    E.golemSecondMoment ν =
      (E.size : ℝ)⁻¹ ^ 2 *
        ∑ t₁ : Fin E.size, ∑ t₂ : Fin E.size,
          ∑ i₁ : Fin (E.trees t₁).leaves.length, ∑ i₂ : Fin (E.trees t₂).leaves.length,
            ((E.trees t₁).leaves[i₁]).2 * ((E.trees t₂).leaves[i₂]).2 *
              ∏ d : Fin D,
                BoxInterval.cdfDiff
                  ((((E.trees t₁).leaves[i₁]).1.coord d).inter
                    (((E.trees t₂).leaves[i₂]).1.coord d)) (ν d) := rfl

/-- Across-tree empirical variance $\frac{1}{T}\sum_{t=1}^T (g_t(\nu) - \bar{g}(\nu))^2$. -/
@[expose]
noncomputable def acrossTreeVariance {D : ℕ} (E : TreeEnsemble D) (ν : Fin D → Measure ℝ) : ℝ :=
  (E.size : ℝ)⁻¹ *
    ∑ t : Fin E.size, ((E.trees t).golemExpectation ν - E.golemExpectation ν) ^ 2

lemma acrossTreeVariance_def {D : ℕ} (E : TreeEnsemble D) (ν : Fin D → Measure ℝ) :
    E.acrossTreeVariance ν =
      (E.size : ℝ)⁻¹ *
        ∑ t : Fin E.size, ((E.trees t).golemExpectation ν - E.golemExpectation ν) ^ 2 := rfl

/-- Total leaf count across all trees in the ensemble. -/
@[expose]
def totalLeaves {D : ℕ} (E : TreeEnsemble D) : ℕ :=
  ∑ t : Fin E.size, (E.trees t).numLeaves

lemma totalLeaves_def {D : ℕ} (E : TreeEnsemble D) :
    E.totalLeaves = ∑ t : Fin E.size, (E.trees t).numLeaves := rfl

end TreeEnsemble

end Papers.arxiv_2103_03716
