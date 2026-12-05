module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Hu, Haesol Im, Xinxin Li, Henry
   Wolkowicz, "A Semismooth Newton-Type Method for the Nearest Doubly Stochastic Matrix
   Problem", arXiv:2107.09631 (v1), https://arxiv.org/abs/2107.09631. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09631.Formulation

import PaperLib.Optimization.FirstOrder.SemismoothRoot

/-!
# Active-Set Sign Identification and Local Error Bound Analysis

Formalizes Section 4 ("Refinement and the Local Error Bound Condition") of
`NewtonNearestDSmatrix_submission.tex` (`arXiv:2107.09631v1`):
local persistence of positive primal coordinates and exact support-graph identification under
strict complementarity, the dual solution set $[y^*]$ and the local error bound condition on
neighborhoods, the positive Robinson–Hoffman piecewise-polyhedral error bound on bounded
neighborhoods, concrete `Fin 2` counterexamples refuting Theorem 4.3 as stated, and sharp repaired
theorems for single-point error bounds at $y^*$ and global unbounded error bounds on `Set.univ`.

## Main declarations

- Active-set sign identification:
  `primalFromDual_add_dualSlackFromDual_apply`, `exists_ball_pos_primalFromDual_imp`,
  `exists_ball_pos_posPartVec_imp`,
  `exists_ball_pos_primalFromDual_iff_of_strict_complementarity`,
  `exists_ball_pos_nearestDoublyStochastic_iff_of_dualResidual_eq_zero`.
- Dual solution set and local error bound predicates:
  `dualSolutionSet`, `dualSolutionSet_def`, `mem_dualSolutionSet_iff`, `nonempty_dualSolutionSet`,
  `isClosed_dualSolutionSet`, `HasLocalErrorBoundOn`, `hasLocalErrorBoundOn_def`,
  `hasLocalErrorBoundOn_iff`, `HasLocalErrorBound`, `hasLocalErrorBound_def`,
  `hasLocalErrorBound_iff`.
- Piecewise-polyhedral local error bound, counterexamples, and repaired theorems:
  `hasLocalErrorBoundOn_of_isBounded`, `hasLocalErrorBoundOn_ball`, `hasLocalErrorBound_always`,
  `erratum_leb_connected_counterexample_finTwo`, `erratum_leb_disconnected_counterexample_finTwo`,
  `not_exists_pointwise_error_bound_of_disconnected`, `exists_pointwise_error_bound_iff_connected`,
  `not_hasLocalErrorBoundOn_univ`.

## Source correspondence

Anchored to `NewtonNearestDSmatrix_submission.tex`
(`arXiv:2107.09631v1`), Section 4 (lines 2599–2702):
- ``, `` (Lemma 4.1): `exists_ball_pos_primalFromDual_imp`,
  `exists_ball_pos_posPartVec_imp`,
  `exists_ball_pos_primalFromDual_iff_of_strict_complementarity`,
  `exists_ball_pos_nearestDoublyStochastic_iff_of_dualResidual_eq_zero`.
- ``, `` (Definition 4.2):
  `dualSolutionSet`, `HasLocalErrorBoundOn`, `HasLocalErrorBound`.
- ``, `` (Theorem 4.3, positive Robinson–Hoffman resolution, refuting
  counterexamples, and repaired theorems): `hasLocalErrorBoundOn_of_isBounded`,
  `hasLocalErrorBoundOn_ball`, `hasLocalErrorBound_always`,
  `erratum_leb_connected_counterexample_finTwo`, `erratum_leb_disconnected_counterexample_finTwo`,
  `not_exists_pointwise_error_bound_of_disconnected`, `exists_pointwise_error_bound_iff_connected`,
  `not_hasLocalErrorBoundOn_univ`.

## Formalization Notes

- **Erratum (``, Theorem 4.3, lines 2668–2700)**: Theorem 4.3 claims that under strict
  complementarity, the dual optimality residual $F(y) = A(\hat{x} + A^T y)_+ - b$ fails to satisfy
  the local error bound condition (``, ``):
  $c \cdot \mathrm{dist}(y, [y^*]) \le \|F(y)\|$ on neighborhoods $N$ meeting $[y^*]$. This is
  mathematically false as stated:
  1. *Piecewise-polyhedral error bound on bounded sets*: $F(y)$ is continuous and piecewise affine
     over the $2^{n^2}$ closed convex polyhedra indexed by coordinate sign patterns of
     $\hat{x} + A^T y$. By Robinson's polyhedral multifunction theorem / Hoffman's error bound
     (`Optimization.exists_piecewiseAffine_polyhedral_error_bound`), `HasLocalErrorBoundOn` holds
     on *every* bounded set $N$ meeting $[y^*]$ (`hasLocalErrorBoundOn_of_isBounded`), hence on
     every open ball around any $y^* \in [y^*]$ (`hasLocalErrorBoundOn_ball`), so
     `HasLocalErrorBound` holds unconditionally (`hasLocalErrorBound_always`).
  2. *Origin of the flaw in the source proof*: First, the statement omits the disconnectedness of
     $X^*$ invoked in line 2691 (`erratum_leb_connected_counterexample_finTwo`). Second, even when
     $X^*$ is disconnected and strict complementarity holds at $y^*$
     (`erratum_leb_disconnected_counterexample_finTwo`:
     $\hat{X} = \begin{smallmatrix} 2 & -2 \\ -2 & 2 \end{smallmatrix}$, $y^* = (-1, -1; 0)$,
     $X^* = I_2$, $X^* + Z^* = \begin{smallmatrix} 1 & 3 \\ 3 & 1 \end{smallmatrix} > 0$),
     any nonzero vector $v \in \ker(A \mathrm{Diag}(s^*) A^T)$ is a tangent lineality direction
     *inside* $[y^*]$ at $y^*$ ($F(y^* + t v) = 0$ for small $t$), orthogonal to the normal cone
     $N_{[y^*]}(y^*)$. In lines 2693–2698, realizing $d^i = y^i - P_{[y^*]}(y^i)$ with $d^i \to v$
     via completeness of the normal fan forces the basepoints $P_{[y^*]}(y^i)$ onto the boundary of
     $[y^*]$ where strict complementarity breaks and the active set changes, invalidating
     $\|F(y^i)\| = \|A \mathrm{Diag}(s^*) A^T d^i\|$.
  3. *Sharp repaired theorems*: Two distinct true phenomena underlie the source argument:
     - **Single-point local error bound at $y^*$**
       (`not_exists_pointwise_error_bound_of_disconnected`,
       `exists_pointwise_error_bound_iff_connected`): for $n \ge 1$, $F(y^*) = 0$, and strict
       complementarity at $y^*$, a neighborhood $N \in \mathcal{N}(y^*)$ admits $c > 0$ with
       $c \|y - y^*\| \le \|F(y)\|$ on $N$ if and only if $X^*$ is connected; when $X^*$ is
       disconnected, $F$ vanishes along a nontrivial segment $y^* + t d$ around $y^*$.
     - **Failure of the global error bound on unbounded `Set.univ`**
       (`not_hasLocalErrorBoundOn_univ`): for $n \ge 1$, `HasLocalErrorBoundOn XHat Set.univ`
       always fails because driving all column multipliers to $-\infty$ makes
       $(\hat{x} + A^T y)_+ = 0$, keeping $\|F(y)\| = \|b\|$ bounded while
       $\mathrm{dist}(y, [y^*]) \to \infty$.
-/

@[expose] public section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2107_09631

open Matrix

/-! ### Section 1: Active-Set Sign Identification and Support-Graph Stability -/

section ActiveSetIdentification

variable {n : ℕ}

private lemma abs_dualCol_le_norm (d : DualSpace n) (j : Fin n) : |dualCol d j| ≤ ‖d‖ := by
  rw [dualCol_def, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le d (.inl j)

private lemma abs_dualRow_le_norm (d : DualSpace n) (i : Fin n) : |dualRow d i| ≤ ‖d‖ := by
  rw [dualRow_def]
  split_ifs with h
  · rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le d (.inr ⟨i.1, h⟩)
  · rw [abs_zero]
    exact norm_nonneg d

private lemma dualMatrix_sub_apply (XHat : Matrix (Fin n) (Fin n) ℝ) (y yStar : DualSpace n)
    (i j : Fin n) :
    dualMatrix XHat y i j - dualMatrix XHat yStar i j =
      dualRow (y - yStar) i + dualCol (y - yStar) j := by
  rw [dualMatrix_apply, dualMatrix_apply, dualRow_sub, dualCol_sub]
  ring

private lemma abs_dualMatrix_sub_le (XHat : Matrix (Fin n) (Fin n) ℝ) (y yStar : DualSpace n)
    (i j : Fin n) :
    |dualMatrix XHat y i j - dualMatrix XHat yStar i j| ≤ 2 * ‖y - yStar‖ := by
  rw [dualMatrix_sub_apply]
  calc |dualRow (y - yStar) i + dualCol (y - yStar) j|
      ≤ |dualRow (y - yStar) i| + |dualCol (y - yStar) j| := abs_add_le _ _
    _ ≤ ‖y - yStar‖ + ‖y - yStar‖ :=
        add_le_add (abs_dualRow_le_norm _ i) (abs_dualCol_le_norm _ j)
    _ = 2 * ‖y - yStar‖ := (two_mul _).symm

private lemma pos_primalFromDual_iff (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n)
    (i j : Fin n) :
    0 < primalFromDual XHat y i j ↔ 0 < dualMatrix XHat y i j := by
  rw [primalFromDual_apply, dualMatrix_apply, lt_max_iff]
  simp

private lemma ne_zero_iff_pos_of_nonneg {X : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j : Fin n, 0 ≤ X i j) (i j : Fin n) :
    X i j ≠ 0 ↔ 0 < X i j :=
  ⟨fun h ↦ lt_of_le_of_ne (hnn i j) h.symm, ne_of_gt⟩

/-- Entrywise identity $X(y)_{ij} + Z(y)_{ij} = |Y(y)_{ij}|$ relating the primal candidate, dual
slack, and unprojected dual matrix. -/
@[grind =]
theorem primalFromDual_add_dualSlackFromDual_apply (XHat : Matrix (Fin n) (Fin n) ℝ)
    (y : DualSpace n) (i j : Fin n) :
    primalFromDual XHat y i j + dualSlackFromDual XHat y i j = |dualMatrix XHat y i j| := by
  rw [primalFromDual_apply, dualSlackFromDual_apply, dualMatrix_apply]
  rcases le_total 0 (XHat i j + dualRow y i + dualCol y j) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

/-- Local persistence of positive primal entries around any dual vector $y^*$: there exists
$\varepsilon > 0$ such that $\|y - y^*\| < \varepsilon$ implies $X(y)_{ij} > 0$ whenever
$X(y^*)_{ij} > 0$. -/
theorem exists_ball_pos_primalFromDual_imp (XHat : Matrix (Fin n) (Fin n) ℝ)
    (yStar : DualSpace n) :
    ∃ ε > 0, ∀ y : DualSpace n, ‖y - yStar‖ < ε →
      ∀ i j : Fin n, 0 < primalFromDual XHat yStar i j → 0 < primalFromDual XHat y i j := by
  classical
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ 0 < dualMatrix XHat yStar p.1 p.2
  by_cases hS : S.Nonempty
  · let m : ℝ := S.inf' hS fun p ↦ dualMatrix XHat yStar p.1 p.2
    have hm : 0 < m := (Finset.lt_inf'_iff hS).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
    refine ⟨m / 2, half_pos hm, fun y hy i j hpos ↦ ?_⟩
    rw [pos_primalFromDual_iff] at hpos ⊢
    have hmem : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
    have hm_le : m ≤ dualMatrix XHat yStar i j :=
      Finset.inf'_le (fun p ↦ dualMatrix XHat yStar p.1 p.2) hmem
    have hlt : |dualMatrix XHat y i j - dualMatrix XHat yStar i j| < m :=
      (abs_dualMatrix_sub_le XHat y yStar i j).trans_lt (by linarith)
    linarith [(abs_lt.mp hlt).1]
  · refine ⟨1, zero_lt_one, fun y _ i j hpos ↦ ?_⟩
    rw [pos_primalFromDual_iff] at hpos
    exact False.elim (hS ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩)

/-- Vectorized coordinate form of local positive-support persistence: near any $y^*$, positive
coordinates of $(\hat{x} + A^T y^*)_+$ remain positive in $(\hat{x} + A^T y)_+$. -/
theorem exists_ball_pos_posPartVec_imp (XHat : Matrix (Fin n) (Fin n) ℝ)
    (yStar : DualSpace n) :
    ∃ ε > 0, ∀ y : DualSpace n, ‖y - yStar‖ < ε →
      ∀ p : Fin n × Fin n,
        0 < posPartVec (toVec XHat + (constraintOp n).adjoint yStar) p →
        0 < posPartVec (toVec XHat + (constraintOp n).adjoint y) p := by
  obtain ⟨ε, hε, himp⟩ := exists_ball_pos_primalFromDual_imp XHat yStar
  refine ⟨ε, hε, fun y hy p hp ↦ ?_⟩
  rw [← toVec_primalFromDual, toVec_apply] at hp ⊢
  exact himp y hy p.1 p.2 hp

private lemma exists_ball_abs_dualMatrix_sub_lt_of_strict_complementarity
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yStar : DualSpace n}
    (hsc : ∀ i j : Fin n, 0 < primalFromDual XHat yStar i j + dualSlackFromDual XHat yStar i j) :
    ∃ ε > 0, ∀ y : DualSpace n, ‖y - yStar‖ < ε →
      ∀ i j : Fin n,
        |dualMatrix XHat y i j - dualMatrix XHat yStar i j| < |dualMatrix XHat yStar i j| := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, zero_lt_one, fun _ _ i ↦ Fin.elim0 i⟩
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
      ⟨(⟨0, hpos⟩, ⟨0, hpos⟩), Finset.mem_univ _⟩
    set f : Fin n × Fin n → ℝ := fun p ↦ |dualMatrix XHat yStar p.1 p.2|
    have hm : 0 < Finset.univ.inf' hne f := (Finset.lt_inf'_iff hne).mpr fun p _ ↦ by
      simpa only [f, primalFromDual_add_dualSlackFromDual_apply] using hsc p.1 p.2
    refine ⟨Finset.univ.inf' hne f / 2, half_pos hm, fun y hy i j ↦ ?_⟩
    have hm_le : Finset.univ.inf' hne f ≤ f (i, j) := Finset.inf'_le f (Finset.mem_univ (i, j))
    calc |dualMatrix XHat y i j - dualMatrix XHat yStar i j|
        ≤ 2 * ‖y - yStar‖ := abs_dualMatrix_sub_le XHat y yStar i j
      _ < Finset.univ.inf' hne f := by linarith
      _ ≤ |dualMatrix XHat yStar i j| := hm_le

/-- Under strict complementarity $X(y^*) + Z(y^*) > 0$, there exists $\varepsilon > 0$ such that
for all $y$ with $\|y - y^*\| < \varepsilon$, $X(y)$ and $X(y^*)$ have identical positive entries
and identical bipartite support graphs. -/
theorem exists_ball_pos_primalFromDual_iff_of_strict_complementarity
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yStar : DualSpace n}
    (hsc : ∀ i j : Fin n, 0 < primalFromDual XHat yStar i j + dualSlackFromDual XHat yStar i j) :
    ∃ ε > 0, ∀ y : DualSpace n, ‖y - yStar‖ < ε →
      (∀ i j : Fin n, 0 < primalFromDual XHat y i j ↔ 0 < primalFromDual XHat yStar i j) ∧
        (primalFromDual XHat y).supportGraph = (primalFromDual XHat yStar).supportGraph := by
  obtain ⟨ε, hε, hlt⟩ := exists_ball_abs_dualMatrix_sub_lt_of_strict_complementarity hsc
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  have hiff : ∀ i j : Fin n, 0 < primalFromDual XHat y i j ↔ 0 < primalFromDual XHat yStar i j := by
    intro i j
    rw [pos_primalFromDual_iff, pos_primalFromDual_iff]
    have habs := hlt y hy i j
    refine ⟨fun hpy ↦ ?_, fun hpStar ↦ ?_⟩
    · by_contra hle
      have hneg : dualMatrix XHat yStar i j ≤ 0 := not_lt.mp hle
      rw [abs_of_nonpos hneg] at habs
      linarith [(abs_lt.mp habs).2]
    · rw [abs_of_pos hpStar] at habs
      linarith [(abs_lt.mp habs).1]
  refine ⟨hiff, ?_⟩
  ext u v
  rcases u with i | j <;> rcases v with i' | j'
  · simp only [supportGraph_not_adj_inl_inl]
  · simp only [supportGraph_adj_inl_inr]
    rw [ne_zero_iff_pos_of_nonneg (primalFromDual_nonneg XHat y),
      ne_zero_iff_pos_of_nonneg (primalFromDual_nonneg XHat yStar)]
    exact hiff i j'
  · simp only [supportGraph_adj_inr_inl]
    rw [ne_zero_iff_pos_of_nonneg (primalFromDual_nonneg XHat y),
      ne_zero_iff_pos_of_nonneg (primalFromDual_nonneg XHat yStar)]
    exact hiff i' j
  · simp only [supportGraph_not_adj_inr_inr]

/-- At an optimal dual root $F(y^*) = 0$ satisfying strict complementarity, $X(y)$ has the exact
same positive entries and bipartite support graph as `nearestDoublyStochastic XHat` for all $y$
sufficiently close to $y^*$. -/
theorem exists_ball_pos_nearestDoublyStochastic_iff_of_dualResidual_eq_zero
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yStar : DualSpace n}
    (hF : dualResidual XHat yStar = 0)
    (hsc : ∀ i j : Fin n, 0 < primalFromDual XHat yStar i j + dualSlackFromDual XHat yStar i j) :
    ∃ ε > 0, ∀ y : DualSpace n, ‖y - yStar‖ < ε →
      (∀ i j : Fin n, 0 < primalFromDual XHat y i j ↔ 0 < nearestDoublyStochastic XHat i j) ∧
        (primalFromDual XHat y).supportGraph = (nearestDoublyStochastic XHat).supportGraph := by
  have hXStar := primalFromDual_eq_nearestDoublyStochastic_of_dualResidual_eq_zero hF
  obtain ⟨ε, hε, hball⟩ := exists_ball_pos_primalFromDual_iff_of_strict_complementarity hsc
  exact ⟨ε, hε, fun y hy ↦ by simpa only [← hXStar] using hball y hy⟩

end ActiveSetIdentification

/-! ### Section 2: Dual Solution Set and Local Error Bound Condition -/

section LocalErrorBoundDefs

variable {n : ℕ}

/-- Solution set $[y^*] = \{y \in \mathrm{DualSpace}\, n \mid F(y) = 0\}$ of the nonsmooth dual
optimality equation for $\hat{X}$. -/
def dualSolutionSet (XHat : Matrix (Fin n) (Fin n) ℝ) : Set (DualSpace n) :=
  {y | dualResidual XHat y = 0}

theorem dualSolutionSet_def (XHat : Matrix (Fin n) (Fin n) ℝ) :
    dualSolutionSet XHat = {y | dualResidual XHat y = 0} := rfl

@[simp, grind =]
theorem mem_dualSolutionSet_iff {XHat : Matrix (Fin n) (Fin n) ℝ} {y : DualSpace n} :
    y ∈ dualSolutionSet XHat ↔ dualResidual XHat y = 0 := Iff.rfl

/-- Every target matrix $\hat{X}$ admits at least one optimal dual multiplier $y^* \in [y^*]$. -/
theorem nonempty_dualSolutionSet (XHat : Matrix (Fin n) (Fin n) ℝ) :
    (dualSolutionSet XHat).Nonempty :=
  let ⟨yStar, _, hF⟩ := exists_dualResidual_eq_zero XHat
  ⟨yStar, hF⟩

/-- The dual solution set $[y^*]$ is closed in `DualSpace n`. -/
theorem isClosed_dualSolutionSet (XHat : Matrix (Fin n) (Fin n) ℝ) :
    IsClosed (dualSolutionSet XHat) := by
  have hcont_pos : Continuous (posPartVec (n := n)) := by
    have heq : posPartVec (n := n) = fun v ↦ WithLp.toLp 2 fun p ↦ max (v p) 0 :=
      funext posPartVec_def
    rw [heq]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun p ↦ (PiLp.continuous_apply 2 _ p).max continuous_const)
  have hcont_res : Continuous (dualResidual XHat) := by
    have heq : dualResidual XHat = fun y ↦
        constraintOp n (posPartVec (toVec XHat + (constraintOp n).adjoint y)) - dualOnes n := by
      ext y k; rw [dualResidual_def]
    rw [heq]
    exact ((constraintOp n).continuous.comp
      (hcont_pos.comp (continuous_const.add (constraintOp n).adjoint.continuous))).sub
      continuous_const
  rw [dualSolutionSet_def]
  exact isClosed_eq hcont_res continuous_const

/-- Local error bound condition on $N \subseteq \mathrm{DualSpace}\, n$: $N$ meets the solution set
$[y^*]$ and there exists $c > 0$ such that $c \cdot \mathrm{dist}(y, [y^*]) \le \|F(y)\|$ for all
$y \in N$. -/
def HasLocalErrorBoundOn (XHat : Matrix (Fin n) (Fin n) ℝ) (N : Set (DualSpace n)) : Prop :=
  (dualSolutionSet XHat ∩ N).Nonempty ∧
    ∃ c > 0, ∀ y ∈ N, c * Metric.infDist y (dualSolutionSet XHat) ≤ ‖dualResidual XHat y‖

theorem hasLocalErrorBoundOn_def (XHat : Matrix (Fin n) (Fin n) ℝ) (N : Set (DualSpace n)) :
    HasLocalErrorBoundOn XHat N =
      ((dualSolutionSet XHat ∩ N).Nonempty ∧
        ∃ c > 0, ∀ y ∈ N,
          c * Metric.infDist y (dualSolutionSet XHat) ≤ ‖dualResidual XHat y‖) := rfl

@[simp, grind =]
theorem hasLocalErrorBoundOn_iff {XHat : Matrix (Fin n) (Fin n) ℝ} {N : Set (DualSpace n)} :
    HasLocalErrorBoundOn XHat N ↔
      (dualSolutionSet XHat ∩ N).Nonempty ∧
        ∃ c > 0, ∀ y ∈ N,
          c * Metric.infDist y (dualSolutionSet XHat) ≤ ‖dualResidual XHat y‖ := Iff.rfl

/-- Existence of an open neighborhood $N$ of a dual solution on which `HasLocalErrorBoundOn` holds.
-/
def HasLocalErrorBound (XHat : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ N : Set (DualSpace n), IsOpen N ∧ HasLocalErrorBoundOn XHat N

theorem hasLocalErrorBound_def (XHat : Matrix (Fin n) (Fin n) ℝ) :
    HasLocalErrorBound XHat =
      (∃ N : Set (DualSpace n), IsOpen N ∧ HasLocalErrorBoundOn XHat N) := rfl

@[simp, grind =]
theorem hasLocalErrorBound_iff {XHat : Matrix (Fin n) (Fin n) ℝ} :
    HasLocalErrorBound XHat ↔
      ∃ N : Set (DualSpace n), IsOpen N ∧ HasLocalErrorBoundOn XHat N := Iff.rfl

end LocalErrorBoundDefs

/-! ### Section 3: Piecewise-Polyhedral Error Bound on Bounded Sets and Counterexamples -/

section PolyhedralErrorBoundAndCounterexamples

variable {n : ℕ}

private noncomputable def signPieceNormal (n : ℕ) (s : Fin n × Fin n → Bool)
    (p : Fin n × Fin n) : DualSpace n :=
  if s p then -(constraintOp n) (EuclideanSpace.single p 1)
  else (constraintOp n) (EuclideanSpace.single p 1)

private noncomputable def signPieceRhs (XHat : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n × Fin n → Bool) (p : Fin n × Fin n) : ℝ :=
  if s p then toVec XHat p else -toVec XHat p

private noncomputable def signPiecePolyhedron (XHat : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n × Fin n → Bool) : Set (DualSpace n) :=
  {y | ∀ p : Fin n × Fin n, ⟪signPieceNormal n s p, y⟫ ≤ signPieceRhs XHat s p}

private lemma inner_constraintOp_single (p : Fin n × Fin n) (y : DualSpace n) :
    ⟪(constraintOp n) (EuclideanSpace.single p 1), y⟫ = ((constraintOp n).adjoint y) p := by
  rw [← ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_left, conj_trivial,
    one_mul]

/-- **Piecewise-polyhedral Robinson–Hoffman local error bound on bounded neighborhoods.** For every
target matrix $\hat{X} \in \mathbb{R}^{n \times n}$ and every bounded set
$N \subseteq \mathrm{DualSpace}\, n$ meeting $[y^*]$, `HasLocalErrorBoundOn XHat N` holds. -/
theorem hasLocalErrorBoundOn_of_isBounded {XHat : Matrix (Fin n) (Fin n) ℝ}
    {N : Set (DualSpace n)} (hbdd : Bornology.IsBounded N)
    (hne : (dualSolutionSet XHat ∩ N).Nonempty) :
    HasLocalErrorBoundOn XHat N := by
  classical
  let q : (Fin n × Fin n → Bool) → Fin n × Fin n → ℝ := fun s p ↦ if s p then 1 else 0
  let L : (Fin n × Fin n → Bool) → DualSpace n →L[ℝ] DualSpace n := fun s ↦
    (constraintOp n).comp ((Optimization.diagCLM (q s)).comp (constraintOp n).adjoint)
  let c : (Fin n × Fin n → Bool) → DualSpace n := fun s ↦
    (constraintOp n) (Optimization.diagCLM (q s) (toVec XHat)) - dualOnes n
  have hP : ∀ s, TauCeti.IsConvexPolyhedron (signPiecePolyhedron XHat s) := fun s ↦
    TauCeti.isConvexPolyhedron_halfspaceInter (signPieceNormal n s) (signPieceRhs XHat s)
  have hG : ∀ s, ∀ y ∈ signPiecePolyhedron XHat s, dualResidual XHat y = L s y + c s := by
    intro s y hy
    have hpos : posPartVec (toVec XHat + (constraintOp n).adjoint y) =
        Optimization.diagCLM (q s) (toVec XHat + (constraintOp n).adjoint y) := by
      ext p
      have hyp := hy p
      simp only [posPartVec_apply, PiLp.add_apply, Optimization.diagCLM_apply, q]
      dsimp only [signPieceNormal, signPieceRhs] at hyp
      cases hsp : s p
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte, zero_mul] at hyp ⊢
        rw [inner_constraintOp_single] at hyp
        exact max_eq_right (by linarith)
      · simp only [hsp, ↓reduceIte, inner_neg_left, inner_constraintOp_single, one_mul] at hyp ⊢
        exact max_eq_left (by linarith)
    rw [dualResidual_def, hpos, map_add, map_add]
    dsimp only [L, c, ContinuousLinearMap.comp_apply]
    abel
  have hcov : N ⊆ ⋃ s, signPiecePolyhedron XHat s := fun y _ ↦ by
    let s : Fin n × Fin n → Bool := fun p ↦
      decide (0 ≤ toVec XHat p + ((constraintOp n).adjoint y) p)
    refine Set.mem_iUnion.mpr ⟨s, fun p ↦ ?_⟩
    dsimp only [signPieceNormal, signPieceRhs]
    by_cases hp : 0 ≤ toVec XHat p + ((constraintOp n).adjoint y) p
    · have hsp : s p = true := decide_eq_true hp
      simp only [hsp, ↓reduceIte, inner_neg_left, inner_constraintOp_single]
      linarith
    · have hsp : s p = false := decide_eq_false hp
      simp only [hsp, Bool.false_eq_true, ↓reduceIte, inner_constraintOp_single]
      linarith
  obtain ⟨κ, hκ, hbound⟩ :=
    PaperLib.Optimization.exists_piecewiseAffine_polyhedral_error_bound hP hG
      (nonempty_dualSolutionSet XHat) hbdd hcov
  exact ⟨hne, κ, hκ, fun y hy ↦ by simpa only [← dualSolutionSet_def] using hbound y hy⟩

/-- Every open ball `Metric.ball yStar r` (`r > 0`) centered at a dual solution
`yStar ∈ dualSolutionSet XHat` satisfies `HasLocalErrorBoundOn`. -/
theorem hasLocalErrorBoundOn_ball {XHat : Matrix (Fin n) (Fin n) ℝ} {yStar : DualSpace n}
    (hyStar : yStar ∈ dualSolutionSet XHat) {r : ℝ} (hr : 0 < r) :
    HasLocalErrorBoundOn XHat (Metric.ball yStar r) :=
  hasLocalErrorBoundOn_of_isBounded Metric.isBounded_ball ⟨yStar, hyStar, Metric.mem_ball_self hr⟩

/-- `HasLocalErrorBound XHat` holds unconditionally for every matrix
$\hat{X} \in \mathbb{R}^{n \times n}$. -/
theorem hasLocalErrorBound_always (XHat : Matrix (Fin n) (Fin n) ℝ) :
    HasLocalErrorBound XHat := by
  obtain ⟨yStar, hyStar⟩ := nonempty_dualSolutionSet XHat
  exact ⟨Metric.ball yStar 1, Metric.isOpen_ball, hasLocalErrorBoundOn_ball hyStar zero_lt_one⟩

/-- **Connected `Fin 2` counterexample to unconditional local error-bound failure.** For
$\hat{X} = \frac{1}{2} ee^T$ and $y^* = 0$, $F(y^*) = 0$, strict complementarity holds, $X^*$ is
connected, and `HasLocalErrorBoundOn` holds on every ball `Metric.ball yStar r` (`r > 0`). -/
theorem erratum_leb_connected_counterexample_finTwo :
    let XHat : Matrix (Fin 2) (Fin 2) ℝ := uniformDoublyStochastic 2
    let yStar : DualSpace 2 := 0
    dualResidual XHat yStar = 0 ∧
      (∀ i j : Fin 2, 0 < primalFromDual XHat yStar i j + dualSlackFromDual XHat yStar i j) ∧
      (primalFromDual XHat yStar).supportGraph.Connected ∧
      (∀ r > 0, HasLocalErrorBoundOn XHat (Metric.ball yStar r)) ∧
      HasLocalErrorBound XHat := by
  intro XHat yStar
  have hprimal : primalFromDual XHat yStar = uniformDoublyStochastic 2 := by
    ext i j
    rw [primalFromDual_apply, uniformDoublyStochastic_apply]
    simp only [yStar, dualRow_zero, dualCol_zero, add_zero, XHat, uniformDoublyStochastic_apply]
    norm_num
  have hF : dualResidual XHat yStar = 0 := by
    rw [dualResidual_eq_zero_iff_primalFromDual_mem_doublyStochastic, hprimal]
    exact uniformDoublyStochastic_mem_doublyStochastic 2
  have hsc : ∀ i j : Fin 2,
      0 < primalFromDual XHat yStar i j + dualSlackFromDual XHat yStar i j := by
    intro i j
    have h1 : 0 < primalFromDual XHat yStar i j := by
      rw [hprimal, uniformDoublyStochastic_apply]; norm_num
    linarith [dualSlackFromDual_nonneg XHat yStar i j]
  have hconn : (primalFromDual XHat yStar).supportGraph.Connected := by
    rw [hprimal]; exact uniformDoublyStochastic2_supportGraph_connected
  exact ⟨hF, hsc, hconn, fun r hr ↦ hasLocalErrorBoundOn_ball hF hr,
    hasLocalErrorBound_always XHat⟩

/-- **Disconnected `Fin 2` counterexample to local error-bound failure under strict
complementarity.** For $\hat{X} = \begin{pmatrix} 2 & -2 \\ -2 & 2 \end{pmatrix}$ and
$y^* = (-1, -1; 0)$, $F(y^*) = 0$, $X^* = I_2$ has a disconnected bipartite support graph, and
strict complementarity holds at $y^*$
($X^* + Z^* = \begin{pmatrix} 1 & 3 \\ 3 & 1 \end{pmatrix} > 0$), yet `HasLocalErrorBoundOn` holds
on every ball `Metric.ball yStar r` (`r > 0`) and `HasLocalErrorBound XHat` holds. -/
theorem erratum_leb_disconnected_counterexample_finTwo :
    let XHat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -2], ![-2, 2]]
    let yStar : DualSpace 2 := mkDual ![-1, -1] ![0]
    dualResidual XHat yStar = 0 ∧
      primalFromDual XHat yStar = 1 ∧
      ¬ (primalFromDual XHat yStar).supportGraph.Connected ∧
      (∀ i j : Fin 2, 0 < primalFromDual XHat yStar i j + dualSlackFromDual XHat yStar i j) ∧
      (∀ r > 0, HasLocalErrorBoundOn XHat (Metric.ball yStar r)) ∧
      HasLocalErrorBound XHat := by
  intro XHat yStar
  have hrow : ∀ i : Fin 2, dualRow yStar i = 0 := fun i ↦ by
    fin_cases i
    · exact dualRow_mkDual_of_lt ![-1, -1] ![0] (by decide : (0 : Fin 2).1 < 2 - 1)
    · exact dualRow_last yStar
  have hcol : ∀ j : Fin 2, dualCol yStar j = -1 := fun j ↦ by
    fin_cases j <;> rfl
  have hprimal : primalFromDual XHat yStar = 1 := by
    ext i j
    rw [primalFromDual_apply, hrow i, hcol j]
    fin_cases i <;> fin_cases j <;> norm_num [XHat, Matrix.one_apply]
  have hF : dualResidual XHat yStar = 0 := by
    rw [dualResidual_eq_zero_iff_primalFromDual_mem_doublyStochastic, hprimal]
    exact Submonoid.one_mem (doublyStochastic ℝ (Fin 2))
  have hdisc : ¬ (primalFromDual XHat yStar).supportGraph.Connected := by
    rw [hprimal]; exact not_one_finTwo_supportGraph_connected
  have hsc : ∀ i j : Fin 2,
      0 < primalFromDual XHat yStar i j + dualSlackFromDual XHat yStar i j := by
    intro i j
    rw [primalFromDual_add_dualSlackFromDual_apply, dualMatrix_apply, hrow i, hcol j]
    fin_cases i <;> fin_cases j <;> norm_num [XHat]
  exact ⟨hF, hprimal, hdisc, hsc, fun r hr ↦ hasLocalErrorBoundOn_ball hF hr,
    hasLocalErrorBound_always XHat⟩

end PolyhedralErrorBoundAndCounterexamples

/-! ### Section 4: Sharp Repaired Theorems (Single-Point vs Global Error Bounds) -/

section RepairedTheorems

variable {n : ℕ}

private noncomputable def activeIndVec (XHat : Matrix (Fin n) (Fin n) ℝ) (yStar : DualSpace n)
    (p : Fin n × Fin n) : ℝ := by
  classical exact if 0 < primalFromDual XHat yStar p.1 p.2 then 1 else 0

private noncomputable def activeJacobianCLM (XHat : Matrix (Fin n) (Fin n) ℝ)
    (yStar : DualSpace n) : DualSpace n →L[ℝ] DualSpace n :=
  (constraintOp n).comp
    ((Optimization.diagCLM (activeIndVec XHat yStar)).comp (constraintOp n).adjoint)

private lemma exists_ball_dualResidual_eq_add_activeJacobianCLM
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yStar : DualSpace n}
    (hsc : ∀ i j : Fin n, 0 < primalFromDual XHat yStar i j + dualSlackFromDual XHat yStar i j) :
    ∃ ε > 0, ∀ y : DualSpace n, ‖y - yStar‖ < ε →
      dualResidual XHat y =
        dualResidual XHat yStar + activeJacobianCLM XHat yStar (y - yStar) := by
  obtain ⟨ε, hε, hlt⟩ := exists_ball_abs_dualMatrix_sub_lt_of_strict_complementarity hsc
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  have hpos : posPartVec (toVec XHat + (constraintOp n).adjoint y) =
      posPartVec (toVec XHat + (constraintOp n).adjoint yStar) +
        Optimization.diagCLM (activeIndVec XHat yStar) ((constraintOp n).adjoint (y - yStar)) := by
    ext ⟨i, j⟩
    have habs := hlt y hy i j
    have hu_eq (z : DualSpace n) :
        (toVec XHat + (constraintOp n).adjoint z) (i, j) = dualMatrix XHat z i j := by
      rw [ ← toVec_dualMatrix, toVec_apply]
    simp only [posPartVec_apply, PiLp.add_apply, Optimization.diagCLM_apply]
    rw [show toVec XHat (i, j) + ((constraintOp n).adjoint y) (i, j) = dualMatrix XHat y i j from
      hu_eq y,
      show toVec XHat (i, j) + ((constraintOp n).adjoint yStar) (i, j) =
        dualMatrix XHat yStar i j from hu_eq yStar,
      constraintOp_adjoint_apply]
    dsimp only [activeIndVec]
    by_cases hp : 0 < primalFromDual XHat yStar i j
    · simp only [hp, ↓reduceIte, one_mul]
      have huStar : 0 < dualMatrix XHat yStar i j :=
        (pos_primalFromDual_iff XHat yStar i j).mp hp
      have huy : 0 < dualMatrix XHat y i j := by
        rw [abs_of_pos huStar] at habs
        linarith [(abs_lt.mp habs).1]
      rw [max_eq_left huy.le, max_eq_left huStar.le, ← dualMatrix_sub_apply]
      ring
    · simp only [hp, ↓reduceIte, zero_mul, add_zero]
      have huStar_le : dualMatrix XHat yStar i j ≤ 0 :=
        not_lt.mp (mt (pos_primalFromDual_iff XHat yStar i j).mpr hp)
      have huy_le : dualMatrix XHat y i j ≤ 0 := by
        rw [abs_of_nonpos huStar_le] at habs
        linarith [(abs_lt.mp habs).2]
      rw [max_eq_right huy_le, max_eq_right huStar_le]
  rw [dualResidual_def, dualResidual_def, hpos, map_add]
  dsimp only [activeJacobianCLM, ContinuousLinearMap.comp_apply]
  abel

private lemma activeJacobianCLM_eq_zero_iff (XHat : Matrix (Fin n) (Fin n) ℝ)
    (yStar d : DualSpace n) :
    activeJacobianCLM XHat yStar d = 0 ↔
      ∀ i j : Fin n, 0 < primalFromDual XHat yStar i j → dualRow d i + dualCol d j = 0 := by
  refine ⟨fun h0 i j hp ↦ ?_, fun hzero ↦ ?_⟩
  · have hinner : ⟪activeJacobianCLM XHat yStar d, d⟫ = 0 := by rw [h0, inner_zero_left]
    dsimp only [activeJacobianCLM, ContinuousLinearMap.comp_apply] at hinner
    rw [← ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply] at hinner
    have hterm_nn (q : Fin n × Fin n) :
        0 ≤ ⟪(Optimization.diagCLM (activeIndVec XHat yStar) ((constraintOp n).adjoint d)) q,
          ((constraintOp n).adjoint d) q⟫ := by
      simp only [Optimization.diagCLM_apply, RCLike.inner_apply, conj_trivial, activeIndVec]
      split_ifs <;> [nlinarith [sq_nonneg (((constraintOp n).adjoint d) q)]; simp]
    have hp_zero := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hterm_nn q).mp hinner (i, j)
      (Finset.mem_univ (i, j))
    simp only [Optimization.diagCLM_apply, RCLike.inner_apply, conj_trivial,
      constraintOp_adjoint_apply, activeIndVec, hp, ↓reduceIte, one_mul, mul_self_eq_zero]
      at hp_zero
    exact hp_zero
  · have hdiag :
        Optimization.diagCLM (activeIndVec XHat yStar) ((constraintOp n).adjoint d) = 0 := by
      ext ⟨i, j⟩
      simp only [Optimization.diagCLM_apply, PiLp.zero_apply, constraintOp_adjoint_apply,
        activeIndVec]
      split_ifs with hp
      · rw [hzero i j hp, mul_zero]
      · rw [zero_mul]
    dsimp only [activeJacobianCLM, ContinuousLinearMap.comp_apply]
    rw [hdiag, map_zero]

private lemma exists_ker_activeJacobianCLM_of_not_connected [NeZero n]
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yStar : DualSpace n}
    (hdisc : ¬ (primalFromDual XHat yStar).supportGraph.Connected) :
    ∃ d : DualSpace n, d ≠ 0 ∧ activeJacobianCLM XHat yStar d = 0 := by
  classical
  have hn_pos : 0 < n := NeZero.pos n
  rw [supportGraph_connected_iff_no_block_partition (primalFromDual XHat yStar) (by omega),
    not_not] at hdisc
  obtain ⟨R, C, hge, hle, hRC, hcR⟩ := hdisc
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
  let rFull : Fin n → ℝ := fun i ↦ if i ∈ R then 1 else 0
  let cFull : Fin n → ℝ := fun j ↦ if j ∈ C then -1 else 0
  let d : DualSpace n :=
    mkDual (fun j ↦ cFull j + rFull ilast) (fun i ↦ rFull ⟨i.1, by omega⟩ - rFull ilast)
  have hd_col (j : Fin n) : dualCol d j = cFull j + rFull ilast := dualCol_mkDual _ _ j
  have hd_row (i : Fin n) : dualRow d i = rFull i - rFull ilast := by
    by_cases hi : i.1 < n - 1
    · rw [dualRow_mkDual_of_lt _ _ hi]
    · have hilast : i = ilast := Fin.ext (by dsimp only [ilast]; omega)
      rw [hilast, dualRow_last, sub_self]
  have hd_ne : d ≠ 0 := by
    intro hd0
    by_cases hlast : ilast ∈ R
    · have hr1 : rFull ilast = 1 := ite_eq_left hlast
      have hR_univ : R = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦ by
        have hri : dualRow d i = 0 := by rw [hd0, dualRow_zero]
        rw [hd_row i, hr1] at hri
        by_contra hiR
        have hr0 : rFull i = 0 := ite_eq_right hiR
        linarith
      have hC_univ : C = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦ by
        have hcj : dualCol d j = 0 := by rw [hd0, dualCol_zero]
        rw [hd_col j, hr1] at hcj
        by_contra hjC
        have hc0 : cFull j = 0 := ite_eq_right hjC
        linarith
      rw [hR_univ, hC_univ, Finset.card_univ, Fintype.card_fin] at hle
      omega
    · have hr0 : rFull ilast = 0 := ite_eq_right hlast
      have hR_empty : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hiR ↦ by
        have hri : dualRow d i = 0 := by rw [hd0, dualRow_zero]
        have hr1 : rFull i = 1 := ite_eq_left hiR
        rw [hd_row i, hr1, hr0] at hri
        norm_num at hri
      have hC_empty : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hjC ↦ by
        have hcj : dualCol d j = 0 := by rw [hd0, dualCol_zero]
        have hc1 : cFull j = -1 := ite_eq_left hjC
        rw [hd_col j, hc1, hr0] at hcj
        norm_num at hcj
      rw [hR_empty, hC_empty, Finset.card_empty] at hge
      omega
  refine ⟨d, hd_ne, (activeJacobianCLM_eq_zero_iff XHat yStar d).mpr fun i j hp ↦ ?_⟩
  rw [hd_row i, hd_col j]
  have hsum : rFull i - rFull ilast + (cFull j + rFull ilast) = rFull i + cFull j := by ring
  rw [hsum]
  by_cases hiR : i ∈ R
  · have hjC : j ∈ C := by
      by_contra hjC
      exact hp.ne' (hRC i hiR j hjC)
    simp only [rFull, cFull, hiR, hjC, ↓reduceIte]; ring
  · have hjC : j ∉ C := fun hjC ↦ hp.ne' (hcR i hiR j hjC)
    simp only [rFull, cFull, hiR, hjC, ↓reduceIte, add_zero]

private lemma injective_activeJacobianCLM_of_connected [NeZero n]
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yStar : DualSpace n}
    (hconn : (primalFromDual XHat yStar).supportGraph.Connected) :
    Function.Injective (activeJacobianCLM XHat yStar) := by
  classical
  have hn_pos : 0 < n := NeZero.pos n
  intro u v huv
  set d : DualSpace n := u - v
  suffices d = 0 from sub_eq_zero.mp this
  have hd_ker : activeJacobianCLM XHat yStar d = 0 := by rw [map_sub, huv, sub_self]
  by_contra hd_ne
  have hzero := (activeJacobianCLM_eq_zero_iff XHat yStar d).mp hd_ker
  let R : Finset (Fin n) := Finset.univ.filter fun i ↦ dualRow d i = 0
  let C : Finset (Fin n) := Finset.univ.filter fun j ↦ dualCol d j = 0
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
  have hilast_mem : ilast ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, dualRow_last d⟩
  have hge : 1 ≤ R.card + C.card :=
    Nat.le_trans (Finset.card_pos.mpr ⟨ilast, hilast_mem⟩) (Nat.le_add_right _ _)
  have hle : R.card + C.card ≤ n + n - 1 := by
    have hRn : R.card ≤ n := by simpa using Finset.card_le_univ R
    have hCn : C.card ≤ n := by simpa using Finset.card_le_univ C
    by_contra hgt
    have hRC_eq : R.card = n ∧ C.card = n := by omega
    have hR_univ : R = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ R) (by simp [hRC_eq.1])
    have hC_univ : C = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ C) (by simp [hRC_eq.2])
    refine hd_ne (dualSpace_ext (fun j ↦ ?_) (fun i ↦ ?_))
    · have hjC : j ∈ C := by rw [hC_univ]; exact Finset.mem_univ j
      rw [dualCol_zero]
      exact (Finset.mem_filter.mp hjC).2
    · have hiR : i ∈ R := by rw [hR_univ]; exact Finset.mem_univ i
      rw [dualRow_zero]
      exact (Finset.mem_filter.mp hiR).2
  refine (supportGraph_connected_iff_no_block_partition (primalFromDual XHat yStar)
    (by omega)).mp hconn ⟨R, C, hge, hle, fun i hiR j hjC ↦ ?_, fun i hiR j hjC ↦ ?_⟩
  · by_contra hne0
    have hp : 0 < primalFromDual XHat yStar i j :=
      (ne_zero_iff_pos_of_nonneg (primalFromDual_nonneg XHat yStar) i j).mp hne0
    have hsum := hzero i j hp
    rw [(Finset.mem_filter.mp hiR).2, zero_add] at hsum
    exact hjC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum⟩)
  · by_contra hne0
    have hp : 0 < primalFromDual XHat yStar i j :=
      (ne_zero_iff_pos_of_nonneg (primalFromDual_nonneg XHat yStar) i j).mp hne0
    have hsum := hzero i j hp
    rw [(Finset.mem_filter.mp hjC).2, add_zero] at hsum
    exact hiR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum⟩)

/-- **Repaired single-point non-isolation and error-bound failure under disconnected $X^*$.**
For $n \ge 1$, if $F(y^*) = 0$, strict complementarity $X(y^*) + Z(y^*) > 0$ holds, and
$X(y^*)$ has a disconnected bipartite support graph, then $F$ vanishes along a nontrivial segment
$y^* + t d$ ($d \ne 0$, $|t| < \delta$), and no neighborhood $N \in \mathcal{N}(y^*)$ admits a
single-point error bound $c \|y - y^*\| \le \|F(y)\|$. -/
theorem not_exists_pointwise_error_bound_of_disconnected [NeZero n]
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yStar : DualSpace n}
    (hF : dualResidual XHat yStar = 0)
    (hsc : ∀ i j : Fin n, 0 < primalFromDual XHat yStar i j + dualSlackFromDual XHat yStar i j)
    (hdisc : ¬ (primalFromDual XHat yStar).supportGraph.Connected) :
    (∃ d : DualSpace n, d ≠ 0 ∧ ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      dualResidual XHat (yStar + t • d) = 0) ∧
      ∀ N ∈ 𝓝 yStar, ¬ ∃ c > 0, ∀ y ∈ N, c * ‖y - yStar‖ ≤ ‖dualResidual XHat y‖ := by
  obtain ⟨ε, hε, hlin⟩ := exists_ball_dualResidual_eq_add_activeJacobianCLM hsc
  obtain ⟨d, hd_ne, hVd⟩ := exists_ker_activeJacobianCLM_of_not_connected hdisc
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  let δ : ℝ := ε / ‖d‖
  have hδ_pos : 0 < δ := div_pos hε hd_pos
  have hseg : ∀ t : ℝ, |t| < δ → dualResidual XHat (yStar + t • d) = 0 := by
    intro t ht
    have hnorm : ‖(yStar + t • d) - yStar‖ < ε := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact (lt_div_iff₀ hd_pos).mp ht
    rw [hlin (yStar + t • d) hnorm, hF, zero_add, add_sub_cancel_left, map_smul, hVd, smul_zero]
  refine ⟨⟨d, hd_ne, δ, hδ_pos, hseg⟩, fun N hN ⟨c, hc, hbound⟩ ↦ ?_⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hN
  let t : ℝ := min (δ / 2) (r / (2 * ‖d‖))
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (div_pos hr_pos (mul_pos two_pos hd_pos))
  have ht_δ : |t| < δ := by
    rw [abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hy_mem : yStar + t • d ∈ N := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have hle : t * ‖d‖ ≤ (r / (2 * ‖d‖)) * ‖d‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le
    have hhalf : (r / (2 * ‖d‖)) * ‖d‖ = r / 2 := by field_simp [hd_pos.ne']
    linarith
  have hle := hbound (yStar + t • d) hy_mem
  rw [hseg t ht_δ, norm_zero, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hle
  linarith [mul_pos hc (mul_pos ht_pos hd_pos)]

/-- **Exact characterization of the single-point local error bound under strict complementarity.**
For $n \ge 1$, $F(y^*) = 0$, and $X(y^*) + Z(y^*) > 0$, a neighborhood $N \in \mathcal{N}(y^*)$
admits $c > 0$ with $c \|y - y^*\| \le \|F(y)\|$ on $N$ if and only if $X(y^*)$ has a connected
bipartite support graph. -/
theorem exists_pointwise_error_bound_iff_connected [NeZero n]
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yStar : DualSpace n}
    (hF : dualResidual XHat yStar = 0)
    (hsc : ∀ i j : Fin n, 0 < primalFromDual XHat yStar i j + dualSlackFromDual XHat yStar i j) :
    (∃ N ∈ 𝓝 yStar, ∃ c > 0, ∀ y ∈ N, c * ‖y - yStar‖ ≤ ‖dualResidual XHat y‖) ↔
      (primalFromDual XHat yStar).supportGraph.Connected := by
  refine ⟨fun ⟨N, hN, c, hc, hbound⟩ ↦ ?_, fun hconn ↦ ?_⟩
  · by_contra hdisc
    exact (not_exists_pointwise_error_bound_of_disconnected hF hsc hdisc).2 N hN ⟨c, hc, hbound⟩
  · obtain ⟨ε, hε, hlin⟩ := exists_ball_dualResidual_eq_add_activeJacobianCLM hsc
    have hinj := injective_activeJacobianCLM_of_connected hconn
    obtain ⟨u, hu⟩ := PaperLib.Optimization.isUnit_clm_iff_injective.mpr hinj
    let B : ℝ := ‖(↑u⁻¹ : DualSpace n →L[ℝ] DualSpace n)‖ + 1
    have hB_pos : 0 < B := by positivity
    refine ⟨Metric.ball yStar ε, Metric.ball_mem_nhds yStar hε, B⁻¹, inv_pos.mpr hB_pos,
      fun y hy ↦ ?_⟩
    have hy_norm : ‖y - yStar‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
    have hres : dualResidual XHat y = (u : DualSpace n →L[ℝ] DualSpace n) (y - yStar) := by
      rw [hlin y hy_norm, hF, zero_add, hu]
    have hid : (↑u⁻¹ : DualSpace n →L[ℝ] DualSpace n)
        ((u : DualSpace n →L[ℝ] DualSpace n) (y - yStar)) = y - yStar :=
      DFunLike.congr_fun u.inv_val (y - yStar)
    have hnorm_le : ‖y - yStar‖ ≤ B * ‖dualResidual XHat y‖ := by
      calc ‖y - yStar‖
          = ‖(↑u⁻¹ : DualSpace n →L[ℝ] DualSpace n) (dualResidual XHat y)‖ := by rw [hres, hid]
        _ ≤ ‖(↑u⁻¹ : DualSpace n →L[ℝ] DualSpace n)‖ * ‖dualResidual XHat y‖ :=
            (↑u⁻¹ : DualSpace n →L[ℝ] DualSpace n).le_opNorm _
        _ ≤ B * ‖dualResidual XHat y‖ :=
            mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (norm_nonneg _)
    calc B⁻¹ * ‖y - yStar‖ ≤ B⁻¹ * (B * ‖dualResidual XHat y‖) :=
          mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hB_pos.le)
      _ = ‖dualResidual XHat y‖ := inv_mul_cancel_left₀ hB_pos.ne' _

/-- **Failure of the global error bound on unbounded `Set.univ`.** For $n \ge 1$ and every target
matrix $\hat{X} \in \mathbb{R}^{n \times n}$, `HasLocalErrorBoundOn XHat Set.univ` fails because
sending all column multipliers to $-\infty$ keeps $\|F(y)\| = \|b\|$ bounded while
$\mathrm{dist}(y, [y^*]) \to \infty$. -/
theorem not_hasLocalErrorBoundOn_univ [NeZero n] (XHat : Matrix (Fin n) (Fin n) ℝ) :
    ¬ HasLocalErrorBoundOn XHat Set.univ := by
  rintro ⟨_, c, hc_pos, hbound⟩
  have hn_pos : 0 < n := NeZero.pos n
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
  let M : ℝ := ∑ i : Fin n, ∑ j : Fin n, |XHat i j|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hentry_le (i j : Fin n) : |XHat i j| ≤ M := by
    have hj : |XHat i j| ≤ ∑ k : Fin n, |XHat i k| :=
      Finset.single_le_sum (f := fun k : Fin n ↦ |XHat i k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have hi : ∑ k : Fin n, |XHat i k| ≤ M :=
      Finset.single_le_sum (f := fun i' : Fin n ↦ ∑ k : Fin n, |XHat i' k|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    exact hj.trans hi
  let t : ℝ := M + (‖dualOnes n‖ + 1) / c
  have ht_sub : t - M = (‖dualOnes n‖ + 1) / c := by dsimp only [t]; ring
  have ht_ge_M : M ≤ t := by
    have hdiv : 0 < (‖dualOnes n‖ + 1) / c := div_pos (by positivity) hc_pos
    linarith
  let y : DualSpace n := mkDual (fun _ ↦ -t) (fun _ ↦ 0)
  have hy_row (i : Fin n) : dualRow y i = 0 := by
    by_cases hi : i.1 < n - 1
    · exact dualRow_mkDual_of_lt _ _ hi
    · exact dualRow_of_ge y (Nat.not_lt.mp hi)
  have hpos_zero : posPartVec (toVec XHat + (constraintOp n).adjoint y) = 0 := by
    ext ⟨i, j⟩
    simp only [posPartVec_apply, PiLp.add_apply, toVec_apply, constraintOp_adjoint_apply,
      hy_row i, y, dualCol_mkDual, zero_add, PiLp.zero_apply]
    have hle : XHat i j ≤ M := (le_abs_self _).trans (hentry_le i j)
    exact max_eq_right (by linarith)
  have hres_norm : ‖dualResidual XHat y‖ = ‖dualOnes n‖ := by
    rw [dualResidual_def, hpos_zero, map_zero, zero_sub, norm_neg]
  have hdist_ge : t - M ≤ Metric.infDist y (dualSolutionSet XHat) := by
    refine (Metric.le_infDist (nonempty_dualSolutionSet XHat)).mpr fun z hz ↦ ?_
    rw [mem_dualSolutionSet_iff, dualResidual_eq_zero_iff_primalFromDual_mem_doublyStochastic,
      mem_doublyStochastic_iff_sum] at hz
    have hex_j : ∃ j : Fin n, 0 < XHat ilast j + dualCol z j := by
      by_contra hall
      push Not at hall
      have hsum0 : ∑ j : Fin n, primalFromDual XHat z ilast j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [primalFromDual_apply, dualRow_last z, add_zero]
          exact max_eq_right (hall j)
      linarith [hz.2.1 ilast]
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hpos_le : XHat ilast j₀ ≤ M := (le_abs_self _).trans (hentry_le ilast j₀)
    have hcoord : t - M ≤ |(z - y) (.inl j₀)| := by
      have hval : (z - y) (.inl j₀) = dualCol z j₀ + t := by
        simp only [PiLp.sub_apply, y, mkDual_apply_inl, sub_neg_eq_add]
        rfl
      rw [hval, abs_of_nonneg (by linarith)]
      linarith
    calc t - M ≤ |(z - y) (.inl j₀)| := hcoord
      _ = ‖(z - y) (.inl j₀)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖z - y‖ := PiLp.norm_apply_le (z - y) (.inl j₀)
      _ = dist y z := (dist_eq_norm z y).symm.trans (dist_comm z y)
  have hle_res := hbound y (Set.mem_univ y)
  rw [hres_norm] at hle_res
  have hmul : c * (t - M) ≤ ‖dualOnes n‖ :=
    (mul_le_mul_of_nonneg_left hdist_ge hc_pos.le).trans hle_res
  rw [ht_sub, mul_div_cancel₀ _ hc_pos.ne'] at hmul
  linarith

end RepairedTheorems

end Papers.arxiv_2107_09631
