module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Maryam Kamgarpour, Andreas
   Krause, Kfir Yehuda Levy, "Fast Projection Onto Convex Smooth Constraints", arXiv:2109.09835v1,
   https://arxiv.org/abs/2109.09835. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.LpMinkowski.Basic
public import PaperLib.Geometry.Convex.Polar
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.Minimax.DanskinEnvelope
import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Compactness.Compact

/-!
# Minimax Solution Extraction, Vector Norm Biduality, and Polar Support Gauges

Foundational duality results underlying fast projection onto norm balls and polar sets for
`arXiv:2109.09835v1`, proved in Lean under standard Lean axioms:

1. **Minimax-to-maximin solution extraction**: abstract minimax-at-maximin slice minimality and its
   turnkey Euclidean specialization on arbitrary nonempty convex primal domains `X` and compact
   convex dual domains `Y` via noncompact--compact Sion minimax duality and quadratic growth of
   strongly convex objectives.
2. **Vector norms, dual norms, and biduality**: finite-dimensional vector norms on
   `EuclideanSpace ℝ (Fin n)`, Euclidean and $\ell_1$ instances, explicit coordinate-basis
   Lipschitz bounds, compactness of unit norm balls, generalized Cauchy--Schwarz, dual-norm closure,
   and the bidual theorem $P_{**} = P$.
3. **Polar sets and support gauges**: Euclidean specialization on canonical
   `InnerProductSpace.oneSidedPolar K` and `Convex.supportFun (InnerProductSpace.oneSidedPolar K)`,
   polar characterization of dual norm balls, `(1 / r0)` norm bound and compactness of polars of
   sets containing `Metric.ball 0 r0`, bipolar characterization `x ∈ K ↔ supportFun K° x ≤ 1`,
   `(1 / r0)`-Lipschitz continuity, and vector-norm structure for symmetric compact convex bodies.

## Main declarations

* `Papers.arxiv_2109_09835.minimax_eq_argmin_at_maximin`,
  `Papers.arxiv_2109_09835.minimax_unique_argmin_at_maximin`,
  `Papers.arxiv_2109_09835.minimax_eq_argmin_at_maximin_euclidean`: minimax-to-maximin primal
  solution extraction (`xBar` uniquely minimizes `x ↦ M x yBar` on `X`).
* `Papers.arxiv_2109_09835.IsVectorNorm`, `Papers.arxiv_2109_09835.isVectorNorm_euclidean`,
  `Papers.arxiv_2109_09835.isVectorNorm_l1`, `Papers.arxiv_2109_09835.normUnitBall`,
  `Papers.arxiv_2109_09835.dualNorm`, `Papers.arxiv_2109_09835.normBasisLip`,
  `Papers.arxiv_2109_09835.abs_sub_le_normBasisLip`,
  `Papers.arxiv_2109_09835.isCompact_normUnitBall`,
  `Papers.arxiv_2109_09835.isVectorNorm_dualNorm`,
  `Papers.arxiv_2109_09835.dualNorm_dualNorm`: vector norms, Lipschitz continuity, unit-ball
  compactness, generalized Cauchy--Schwarz, dual norms, and the bidual identity $P_{**} = P$.
* `Papers.arxiv_2109_09835.oneSidedPolar_normUnitBall`,
  `Papers.arxiv_2109_09835.norm_le_inv_of_mem_oneSidedPolar`,
  `Papers.arxiv_2109_09835.isCompact_oneSidedPolar_of_ball_subset`,
  `Papers.arxiv_2109_09835.mem_iff_supportFun_oneSidedPolar_le_one`,
  `Papers.arxiv_2109_09835.convexOn_supportFun_oneSidedPolar`,
  `Papers.arxiv_2109_09835.abs_supportFun_oneSidedPolar_sub_le`,
  `Papers.arxiv_2109_09835.continuous_supportFun_oneSidedPolar`,
  `Papers.arxiv_2109_09835.isVectorNorm_supportFun_oneSidedPolar`: polar-ball identity, bipolar
  support-function characterization, `(1 / r0)`-Lipschitz regularity, and gauge norm duality on
  canonical `InnerProductSpace.oneSidedPolar` and `Convex.supportFun`.

## Source correspondence

From `main.tex` and `appendix.tex`
(`arXiv:2109.09835v1`):

* `appendix.tex:598-610`, `appendix.tex:634-656`:
  `minimax_eq_argmin_at_maximin`, `minimax_unique_argmin_at_maximin`,
  `minimax_eq_argmin_at_maximin_euclidean`.
* `main.tex:362-366`, `appendix.tex:475-505`: `IsVectorNorm`, `isVectorNorm_euclidean`,
  `isVectorNorm_l1`, `normUnitBall`, `dualNorm`, `normBasisLip`, `abs_sub_le_normBasisLip`,
  `isCompact_normUnitBall`, `isVectorNorm_dualNorm`, `dualNorm_dualNorm`.
* `appendix.tex:627-633`: `oneSidedPolar_normUnitBall`, `norm_le_inv_of_mem_oneSidedPolar`,
  `isCompact_oneSidedPolar_of_ball_subset`, `mem_iff_supportFun_oneSidedPolar_le_one`,
  `convexOn_supportFun_oneSidedPolar`, `supportFun_oneSidedPolar_le_inv_mul_norm`,
  `abs_supportFun_oneSidedPolar_sub_le`, `continuous_supportFun_oneSidedPolar`,
  `isVectorNorm_supportFun_oneSidedPolar`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2109_09835

/-! ### 1. Minimax-to-Maximin Solution Extraction -/

section MinimaxExtraction

/-- **Minimax-to-Maximin Solution Extraction**: given strong minimax equality
$\sup_{y \in Y} \inf_{x \in X} M(x, y) = \inf_{x \in X} \sup_{y \in Y} M(x, y)$ attained at
$\bar{x} \in X$ and $\bar{y} \in Y$ with bounded slices at $(\bar{x}, \bar{y})$, the minimax
optimizer $\bar{x}$ minimizes $x \mapsto M(x, \bar{y})$ on $X$; consequently, if $x \mapsto
M(x, \bar{y})$ has a unique minimizer `u` on `X`, then $\bar{x} = u$. -/
theorem minimax_eq_argmin_at_maximin {E F : Type*} {X : Set E} {Y : Set F} {M : E → F → ℝ}
    {xBar : E} {yBar : F} (hxBar : xBar ∈ X) (hyBar : yBar ∈ Y)
    (hstrong : sSup ((fun y ↦ sInf ((fun x ↦ M x y) '' X)) '' Y) =
      sInf ((fun x ↦ sSup ((fun y ↦ M x y) '' Y)) '' X))
    (hxMin : IsLeast ((fun x ↦ sSup ((fun y ↦ M x y) '' Y)) '' X)
      (sSup ((fun y ↦ M xBar y) '' Y)))
    (hyMax : IsGreatest ((fun y ↦ sInf ((fun x ↦ M x y) '' X)) '' Y)
      (sInf ((fun x ↦ M x yBar) '' X)))
    (hbddY : BddAbove ((fun y ↦ M xBar y) '' Y))
    (hbddX : BddBelow ((fun x ↦ M x yBar) '' X)) :
    IsMinOn (fun x ↦ M x yBar) X xBar ∧
      ∀ {u : E}, (∀ z ∈ X, IsMinOn (fun x ↦ M x yBar) X z → z = u) → xBar = u := by
  have heq : sSup ((fun y ↦ M xBar y) '' Y) = sInf ((fun x ↦ M x yBar) '' X) := by
    rw [← hxMin.csInf_eq, ← hstrong, hyMax.csSup_eq]
  have hle_sup : M xBar yBar ≤ sSup ((fun y ↦ M xBar y) '' Y) :=
    le_csSup hbddY ⟨yBar, hyBar, rfl⟩
  have hinf_le : sInf ((fun x ↦ M x yBar) '' X) ≤ M xBar yBar :=
    csInf_le hbddX ⟨xBar, hxBar, rfl⟩
  have hval : M xBar yBar = sInf ((fun x ↦ M x yBar) '' X) := by linarith
  have hmin : IsMinOn (fun x ↦ M x yBar) X xBar := fun z hz ↦
    hval.trans_le (csInf_le hbddX ⟨z, hz, rfl⟩)
  exact ⟨hmin, fun hu ↦ hu xBar hxBar hmin⟩

/-- **Unique Slice Argmin Characterization of the Minimax Optimizer**: on an arbitrary convex set
`X ⊆ EuclideanSpace ℝ (Fin n)` and a compact convex set `Y` in a normed space `F`, when
`x ↦ M x y` is continuous and `μ`-strongly convex (`0 < μ`) on `X` for each `y ∈ Y` and
`y ↦ M x y` is continuous and concave on `Y` for each `x ∈ X`, any minimax optimizer `xBar ∈ X` is
the unique minimizer of `x ↦ M x yBar` on `X` at any maximin optimizer `yBar ∈ Y`. -/
theorem minimax_unique_argmin_at_maximin {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set F}
    {M : EuclideanSpace ℝ (Fin n) → F → ℝ} {μ : ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {yBar : F} (hμ : 0 < μ)
    (hxBar : xBar ∈ X) (hyBar : yBar ∈ Y) (hY_comp : IsCompact Y)
    (hcont_x : ∀ y ∈ Y, ContinuousOn (fun x ↦ M x y) X)
    (hsc_x : ∀ y ∈ Y, StrongConvexOn X μ (fun x ↦ M x y))
    (hcont_y : ∀ x ∈ X, ContinuousOn (fun y ↦ M x y) Y)
    (hconc_y : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ M x y))
    (hxMin : IsLeast ((fun x ↦ sSup ((fun y ↦ M x y) '' Y)) '' X)
      (sSup ((fun y ↦ M xBar y) '' Y)))
    (hyMax : IsGreatest ((fun y ↦ sInf ((fun x ↦ M x y) '' X)) '' Y)
      (sInf ((fun x ↦ M x yBar) '' X))) :
    IsMinOn (fun x ↦ M x yBar) X xBar ∧
      ∀ z ∈ X, IsMinOn (fun x ↦ M x yBar) X z → z = xBar := by
  have hbdd_col : ∀ y ∈ Y, BddBelow ((fun x ↦ M x y) '' X) := fun y hy ↦ by
    have hsc_neg : StrongConcaveOn X μ (-(fun x ↦ M x y)) :=
      UniformConvexOn.neg (hsc_x y hy)
    obtain ⟨B, hB⟩ := Optimization.bddAbove_image_of_strongConcaveOn (hcont_x y hy).neg hsc_neg hμ
    refine ⟨-B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hle : -M x y ≤ B := hB ⟨x, hx, rfl⟩
    linarith
  have hstrong : sSup ((fun y ↦ sInf ((fun x ↦ M x y) '' X)) '' Y) =
      sInf ((fun x ↦ sSup ((fun y ↦ M x y) '' Y)) '' X) := by
    have hval := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn
      ⟨xBar, hxBar⟩ ⟨yBar, hyBar⟩ hY_comp hbdd_col hcont_x
      (fun y hy ↦ strongConvexOn_zero.1 ((hsc_x y hy).mono hμ.le)) hcont_y hconc_y
    rwa [GameTheory.maximinValue_def, GameTheory.minimaxValue_def] at hval
  have hbddY : BddAbove ((fun y ↦ M xBar y) '' Y) :=
    (hY_comp.image_of_continuousOn (hcont_y xBar hxBar)).bddAbove
  obtain ⟨hmin, _⟩ := minimax_eq_argmin_at_maximin hxBar hyBar hstrong hxMin hyMax
    hbddY (hbdd_col yBar hyBar)
  refine ⟨hmin, fun z hzX hz ↦ ?_⟩
  have hsc_neg : StrongConcaveOn X μ (-(fun x ↦ M x yBar)) :=
    UniformConvexOn.neg (hsc_x yBar hyBar)
  have hxBar_max : IsMaxOn (-(fun x ↦ M x yBar)) X xBar := fun x hx ↦ neg_le_neg (hmin hx)
  have hgrow :=
    Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn hsc_neg hxBar_max hxBar hzX
  have hle : M z yBar ≤ M xBar yBar := hz hxBar
  have hsq : (μ / 2) * ‖z - xBar‖ ^ 2 ≤ 0 := by
    simp only [Pi.neg_apply] at hgrow
    linarith
  have hnorm : ‖z - xBar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq (half_pos hμ)
  have hzero : ‖z - xBar‖ = 0 := by nlinarith [norm_nonneg (z - xBar)]
  exact sub_eq_zero.1 (norm_eq_zero.1 hzero)

/-- Convex--concave Euclidean minimax-to-maximin solution extraction on an arbitrary convex set
`X ⊆ EuclideanSpace ℝ (Fin n)` and a compact convex set `Y` in a normed space `F`: when
`x ↦ M x y` is continuous and `μ`-strongly convex (`0 < μ`) on `X` for each `y ∈ Y` and
`y ↦ M x y` is continuous and concave on `Y` for each `x ∈ X`, any minimax optimizer `xBar ∈ X`
minimizes `x ↦ M x yBar` on `X` at any maximin optimizer `yBar ∈ Y`, and coincides with every
minimizer `u ∈ X` of `x ↦ M x yBar` on `X`. -/
theorem minimax_eq_argmin_at_maximin_euclidean {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set F}
    {M : EuclideanSpace ℝ (Fin n) → F → ℝ} {μ : ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {yBar : F} (hμ : 0 < μ)
    (hxBar : xBar ∈ X) (hyBar : yBar ∈ Y) (hY_comp : IsCompact Y)
    (hcont_x : ∀ y ∈ Y, ContinuousOn (fun x ↦ M x y) X)
    (hsc_x : ∀ y ∈ Y, StrongConvexOn X μ (fun x ↦ M x y))
    (hcont_y : ∀ x ∈ X, ContinuousOn (fun y ↦ M x y) Y)
    (hconc_y : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ M x y))
    (hxMin : IsLeast ((fun x ↦ sSup ((fun y ↦ M x y) '' Y)) '' X)
      (sSup ((fun y ↦ M xBar y) '' Y)))
    (hyMax : IsGreatest ((fun y ↦ sInf ((fun x ↦ M x y) '' X)) '' Y)
      (sInf ((fun x ↦ M x yBar) '' X)))
    {u : EuclideanSpace ℝ (Fin n)} (huX : u ∈ X) (hu : IsMinOn (fun x ↦ M x yBar) X u) :
    IsMinOn (fun x ↦ M x yBar) X xBar ∧ xBar = u := by
  obtain ⟨hmin, huniq⟩ := minimax_unique_argmin_at_maximin hμ hxBar hyBar hY_comp hcont_x hsc_x
    hcont_y hconc_y hxMin hyMax
  exact ⟨hmin, (huniq u huX hu).symm⟩

end MinimaxExtraction

/-! ### 2. Vector Norms, Lipschitz & Coercivity Properties, Dual Norm, and Biduality -/

section VectorNorms

/-- Vector norm predicate on `EuclideanSpace ℝ (Fin n)`: nonnegativity, definiteness, positive
absolute homogeneity, and subadditivity. -/
def IsVectorNorm {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ (∀ x, P x = 0 ↔ x = 0) ∧ (∀ (c : ℝ) x, P (c • x) = |c| * P x) ∧
    ∀ x y, P (x + y) ≤ P x + P y

/-- Definitional unfolding of `IsVectorNorm`. -/
theorem isVectorNorm_def {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsVectorNorm P = ((∀ x, 0 ≤ P x) ∧ (∀ x, P x = 0 ↔ x = 0) ∧
      (∀ (c : ℝ) x, P (c • x) = |c| * P x) ∧ ∀ x y, P (x + y) ≤ P x + P y) := rfl

@[simp, grind =]
theorem isVectorNorm_iff {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsVectorNorm P ↔ (∀ x, 0 ≤ P x) ∧ (∀ x, P x = 0 ↔ x = 0) ∧
      (∀ (c : ℝ) x, P (c • x) = |c| * P x) ∧ ∀ x y, P (x + y) ≤ P x + P y := Iff.rfl

/-- Canonical instance: the Euclidean norm `‖·‖` satisfies `IsVectorNorm`. -/
theorem isVectorNorm_euclidean (n : ℕ) :
    IsVectorNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) :=
  ⟨norm_nonneg, fun _ ↦ norm_eq_zero,
    fun c x ↦ (norm_smul c x).trans (by simp [Real.norm_eq_abs]), norm_add_le⟩

/-- Canonical instance: the $\ell_1$ norm `x ↦ ∑ i, |x i|` satisfies `IsVectorNorm`. -/
theorem isVectorNorm_l1 (n : ℕ) :
    IsVectorNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i, |x i|) := by
  refine ⟨fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x ↦ ?_, fun c x ↦ ?_,
    fun x y ↦ ?_⟩
  · rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
    simp only [Finset.mem_univ, forall_const, abs_eq_zero]
    exact ⟨fun h ↦ PiLp.ext h, fun h i ↦ by simp [h]⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

/-- Closed unit ball $\{z \in \mathbb{R}^n \mid P(z) \le 1\}$ associated with `P`. -/
def normUnitBall {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | P z ≤ 1}

/-- Definitional unfolding of `normUnitBall`. -/
theorem normUnitBall_def {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → ℝ) :
    normUnitBall P = {z | P z ≤ 1} := rfl

@[simp, grind =]
theorem mem_normUnitBall_iff {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} : z ∈ normUnitBall P ↔ P z ≤ 1 := Iff.rfl

/-- Dual norm $P_*(x) = \sup_{P(z) \le 1} \langle z, x \rangle$ on `EuclideanSpace ℝ (Fin n)`. -/
def dualNorm {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun z ↦ ⟪z, x⟫_ℝ) '' normUnitBall P)

/-- Definitional unfolding of `dualNorm`. -/
theorem dualNorm_def {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dualNorm P x = sSup ((fun z ↦ ⟪z, x⟫_ℝ) '' normUnitBall P) := rfl

/-- Explicit Euclidean Lipschitz constant $\sqrt{\sum_{i=1}^n P(e_i)^2}$ of a vector norm `P`. -/
def normBasisLip {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, P (EuclideanSpace.single i 1) ^ 2)

/-- Definitional unfolding of `normBasisLip`. -/
theorem normBasisLip_def {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → ℝ) :
    normBasisLip P = Real.sqrt (∑ i : Fin n, P (EuclideanSpace.single i 1) ^ 2) := rfl

/-- `normBasisLip P` is nonnegative for every `P`. -/
theorem normBasisLip_nonneg {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ normBasisLip P := Real.sqrt_nonneg _

/-- Any vector norm vanishes at `0`. -/
theorem IsVectorNorm.zero_eq {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsVectorNorm P) :
    P 0 = 0 := (hP.2.1 0).2 rfl

/-- Any vector norm is symmetric under negation: `P (-x) = P x`. -/
theorem IsVectorNorm.neg {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsVectorNorm P)
    (x : EuclideanSpace ℝ (Fin n)) : P (-x) = P x := by
  simpa using hP.2.2.1 (-1) x

/-- Triangle inequality for differences: `P (x - y) ≤ P x + P y`. -/
theorem IsVectorNorm.sub_le {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsVectorNorm P)
    (x y : EuclideanSpace ℝ (Fin n)) : P (x - y) ≤ P x + P y := by
  rw [sub_eq_add_neg, ← hP.neg y]; exact hP.2.2.2 x (-y)

/-- Reverse triangle inequality: `|P x - P y| ≤ P (x - y)`. -/
theorem IsVectorNorm.abs_sub_le_self_sub {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hP : IsVectorNorm P) (x y : EuclideanSpace ℝ (Fin n)) : |P x - P y| ≤ P (x - y) := by
  refine abs_le.2 ⟨?_, ?_⟩
  · have h := hP.2.2.2 x (y - x)
    have hneg : P (y - x) = P (x - y) := by rw [← neg_sub x y, hP.neg]
    rw [add_sub_cancel, hneg] at h
    linarith
  · have h := hP.2.2.2 y (x - y)
    rw [add_sub_cancel] at h
    linarith

private lemma euclideanSpace_eq_sum_single {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x = ∑ i : Fin n, (x i) • EuclideanSpace.single i (1 : ℝ) := by
  refine PiLp.ext fun j ↦ ?_
  change x.ofLp j = (∑ i : Fin n, (x i) • EuclideanSpace.single i (1 : ℝ)).ofLp j
  simp [Pi.single_apply]

private lemma IsVectorNorm.sum_le {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsVectorNorm P)
    {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin n)) :
    P (∑ i ∈ s, f i) ≤ ∑ i ∈ s, P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hP.zero_eq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hP.2.2.2 _ _).trans (add_le_add_right ih _)

/-- Upper Euclidean comparison bound `P x ≤ normBasisLip P * ‖x‖` for any vector norm `P`. -/
theorem IsVectorNorm.le_normBasisLip_mul {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hP : IsVectorNorm P) (x : EuclideanSpace ℝ (Fin n)) : P x ≤ normBasisLip P * ‖x‖ := by
  have hdec : x = ∑ i : Fin n, (x i) • EuclideanSpace.single i (1 : ℝ) :=
    euclideanSpace_eq_sum_single x
  have hsum : P x ≤ ∑ i : Fin n, |x i| * P (EuclideanSpace.single i 1) := by
    calc P x = P (∑ i : Fin n, (x i) • EuclideanSpace.single i 1) := congrArg P hdec
      _ ≤ ∑ i : Fin n, P ((x i) • EuclideanSpace.single i 1) := hP.sum_le _ _
      _ = ∑ i : Fin n, |x i| * P (EuclideanSpace.single i 1) :=
          Finset.sum_congr rfl fun i _ ↦ hP.2.2.1 _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i ↦ |x i|) (fun i ↦ P (EuclideanSpace.single i 1))
  simp only [sq_abs] at hcs
  have hx_sq : ∑ i : Fin n, x i ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
  rw [hx_sq] at hcs
  have hlhs_nn : 0 ≤ ∑ i : Fin n, |x i| * P (EuclideanSpace.single i 1) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hP.1 _)
  have hrhs_nn : 0 ≤ normBasisLip P * ‖x‖ := mul_nonneg (normBasisLip_nonneg P) (norm_nonneg x)
  have hsq : (∑ i : Fin n, |x i| * P (EuclideanSpace.single i 1)) ^ 2 ≤
      (normBasisLip P * ‖x‖) ^ 2 := by
    rw [mul_pow, normBasisLip_def, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      mul_comm _ (‖x‖ ^ 2)]
    exact hcs
  exact hsum.trans ((sq_le_sq₀ hlhs_nn hrhs_nn).1 hsq)

/-- Explicit global Lipschitz bound for any vector norm `P` on `EuclideanSpace ℝ (Fin n)`:
$|P(x) - P(y)| \le \mathrm{normBasisLip}(P) \|x - y\|$. -/
theorem abs_sub_le_normBasisLip {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsVectorNorm P)
    (x y : EuclideanSpace ℝ (Fin n)) : |P x - P y| ≤ normBasisLip P * ‖x - y‖ :=
  (hP.abs_sub_le_self_sub x y).trans (hP.le_normBasisLip_mul (x - y))

/-- Every vector norm on `EuclideanSpace ℝ (Fin n)` is continuous. -/
theorem IsVectorNorm.continuous {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsVectorNorm P) :
    Continuous P := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set L := max 1 (normBasisLip P)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨ε / L, div_pos hε hL, fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  have h1 : |P y - P x| ≤ normBasisLip P * ‖y - x‖ := abs_sub_le_normBasisLip hP y x
  have h2 : normBasisLip P * ‖y - x‖ ≤ L * ‖y - x‖ :=
    mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _)
  have h3 : L * ‖y - x‖ < L * (ε / L) := mul_lt_mul_of_pos_left hy hL
  rw [mul_div_cancel₀ _ hL.ne'] at h3
  exact (h1.trans h2).trans_lt h3

/-- Every vector norm on `EuclideanSpace ℝ (Fin n)` is convex on `Set.univ`. -/
theorem IsVectorNorm.convexOn {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsVectorNorm P) :
    ConvexOn ℝ Set.univ P := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc P (a • x + b • y) ≤ P (a • x) + P (b • y) := hP.2.2.2 _ _
    _ = |a| * P x + |b| * P y := by rw [hP.2.2.1, hP.2.2.1]
    _ = a * P x + b * P y := by rw [abs_of_nonneg ha, abs_of_nonneg hb]

/-- The origin belongs to `normUnitBall P` for any vector norm `P`. -/
theorem IsVectorNorm.zero_mem_normUnitBall {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hP : IsVectorNorm P) : (0 : EuclideanSpace ℝ (Fin n)) ∈ normUnitBall P := by
  rw [mem_normUnitBall_iff, hP.zero_eq]; exact zero_le_one

/-- `normUnitBall P` is convex for any vector norm `P`. -/
theorem IsVectorNorm.convex_normUnitBall {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hP : IsVectorNorm P) : Convex ℝ (normUnitBall P) := by
  intro x hx y hy a b ha hb hab
  rw [mem_normUnitBall_iff] at hx hy ⊢
  have hle := hP.convexOn.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hle
  nlinarith

/-- `normUnitBall P` is closed for any vector norm `P`. -/
theorem IsVectorNorm.isClosed_normUnitBall {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hP : IsVectorNorm P) : IsClosed (normUnitBall P) :=
  isClosed_le hP.continuous continuous_const

/-- Coercivity lower bound on `EuclideanSpace ℝ (Fin n)`: for every vector norm `P`, there exists
`c > 0` such that `c * ‖x‖ ≤ P x` for all `x`. -/
theorem IsVectorNorm.exists_pos_mul_norm_le {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hP : IsVectorNorm P) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin n), c * ‖x‖ ≤ P x := by
  cases n with
  | zero =>
    refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx, hP.zero_eq]
  | succ m =>
    set S : Set (EuclideanSpace ℝ (Fin (m + 1))) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single 0 1, by simp [S]⟩
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    obtain ⟨u, huS, huMin⟩ := hS_comp.exists_isMinOn hS_ne hP.continuous.continuousOn
    have hu_norm : ‖u‖ = 1 := by simpa [S] using huS
    have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
    have hc_pos : 0 < P u := lt_of_le_of_ne (hP.1 u) (Ne.symm ((hP.2.1 u).not.2 hu_ne))
    refine ⟨P u, hc_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx, hP.zero_eq]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
      set y := (‖x‖⁻¹) • x
      have hyS : y ∈ S := by simp [S, y, norm_smul, inv_mul_cancel₀ hxn.ne']
      have hle : P u ≤ P y := huMin hyS
      have hy_eq : P y = ‖x‖⁻¹ * P x := by
        rw [hP.2.2.1, abs_of_nonneg (inv_nonneg.2 hxn.le)]
      rw [hy_eq] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hxn.le
      have hrhs : ‖x‖⁻¹ * P x * ‖x‖ = P x := by field_simp [hxn.ne']
      rwa [hrhs] at hmul

/-- The unit norm ball `normUnitBall P` of any vector norm on `EuclideanSpace ℝ (Fin n)` is
compact. -/
theorem isCompact_normUnitBall {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsVectorNorm P) :
    IsCompact (normUnitBall P) := by
  obtain ⟨c, hc_pos, hc_le⟩ := hP.exists_pos_mul_norm_le
  refine Metric.isCompact_of_isClosed_isBounded hP.isClosed_normUnitBall ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1 / c, fun z hz ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  exact (le_div_iff₀' hc_pos).2 ((hc_le z).trans hz)

private lemma bddAbove_inner_of_isCompact {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsCompact S) (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun z ↦ ⟪z, x⟫_ℝ) '' S) :=
  (hS.image (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, x⟫_ℝ)).bddAbove

/-- Attainment of the supremum defining `dualNorm P x` on `normUnitBall P`. -/
theorem IsVectorNorm.dualNorm_attained {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hP : IsVectorNorm P) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ z ∈ normUnitBall P, ⟪z, x⟫_ℝ = dualNorm P x := by
  have hne : (normUnitBall P).Nonempty := ⟨0, hP.zero_mem_normUnitBall⟩
  have hcont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, x⟫_ℝ) (normUnitBall P) :=
    (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, x⟫_ℝ).continuousOn
  obtain ⟨z, hz, hzMax⟩ := (isCompact_normUnitBall hP).exists_isMaxOn hne hcont
  refine ⟨z, hz, ?_⟩
  rw [dualNorm_def]
  have hG : IsGreatest ((fun z ↦ ⟪z, x⟫_ℝ) '' normUnitBall P) ⟪z, x⟫_ℝ :=
    ⟨⟨z, hz, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hzMax hw⟩
  exact hG.csSup_eq.symm

/-- Upper boundedness of `{⟪z, x⟫_ℝ | z ∈ normUnitBall P}` for any vector norm `P`. -/
theorem IsVectorNorm.bddAbove_dualNorm_image {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hP : IsVectorNorm P) (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun z ↦ ⟪z, x⟫_ℝ) '' normUnitBall P) :=
  bddAbove_inner_of_isCompact (isCompact_normUnitBall hP) x

/-- Generalized Cauchy--Schwarz inequality: $\langle z, x \rangle \le P(z) P_*(x)$. -/
theorem IsVectorNorm.inner_le_mul_dualNorm {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hP : IsVectorNorm P) (z x : EuclideanSpace ℝ (Fin n)) :
    ⟪z, x⟫_ℝ ≤ P z * dualNorm P x := by
  by_cases hz : z = 0
  · simp [hz, hP.zero_eq]
  · have hPz_pos : 0 < P z := lt_of_le_of_ne (hP.1 z) (Ne.symm ((hP.2.1 z).not.2 hz))
    set u := (P z)⁻¹ • z
    have hu_mem : u ∈ normUnitBall P := by
      rw [mem_normUnitBall_iff, hP.2.2.1, abs_of_nonneg (inv_nonneg.2 hPz_pos.le),
        inv_mul_cancel₀ hPz_pos.ne']
    have hu_le : ⟪u, x⟫_ℝ ≤ dualNorm P x :=
      le_csSup (hP.bddAbove_dualNorm_image x) ⟨u, hu_mem, rfl⟩
    rw [real_inner_smul_left] at hu_le
    exact (inv_mul_le_iff₀ hPz_pos).1 hu_le

private lemma dual_homog_helper {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hsymm : ∀ z ∈ S, -z ∈ S)
    (hbdd : ∀ x, BddAbove ((fun z ↦ ⟪z, x⟫_ℝ) '' S))
    (hatt : ∀ x, ∃ z ∈ S, ⟪z, x⟫_ℝ = sSup ((fun z ↦ ⟪z, x⟫_ℝ) '' S))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun z ↦ ⟪z, c • x⟫_ℝ) '' S) = |c| * sSup ((fun z ↦ ⟪z, x⟫_ℝ) '' S) := by
  obtain ⟨z, hz, hz_eq⟩ := hatt (c • x)
  obtain ⟨w, hw, hw_eq⟩ := hatt x
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    refine le_antisymm ?_ ?_
    · rw [← hz_eq, real_inner_smul_right]
      have hzx : ⟪z, x⟫_ℝ ≤ sSup ((fun z ↦ ⟪z, x⟫_ℝ) '' S) :=
        le_csSup (hbdd x) ⟨z, hz, rfl⟩
      exact mul_le_mul_of_nonneg_left hzx hc
    · have hle : ⟪w, c • x⟫_ℝ ≤ sSup ((fun z ↦ ⟪z, c • x⟫_ℝ) '' S) :=
        le_csSup (hbdd (c • x)) ⟨w, hw, rfl⟩
      rwa [real_inner_smul_right, hw_eq] at hle
  · rw [abs_of_nonpos hc]
    refine le_antisymm ?_ ?_
    · have hle : ⟪-z, x⟫_ℝ ≤ sSup ((fun z ↦ ⟪z, x⟫_ℝ) '' S) :=
        le_csSup (hbdd x) ⟨-z, hsymm z hz, rfl⟩
      rw [← hz_eq, real_inner_smul_right]
      rw [inner_neg_left] at hle
      nlinarith
    · have hle : ⟪-w, c • x⟫_ℝ ≤ sSup ((fun z ↦ ⟪z, c • x⟫_ℝ) '' S) :=
        le_csSup (hbdd (c • x)) ⟨-w, hsymm w hw, rfl⟩
      rw [inner_neg_left, real_inner_smul_right, hw_eq] at hle
      linarith

/-- The dual norm `dualNorm P` of any vector norm on `EuclideanSpace ℝ (Fin n)` is itself a vector
norm. -/
theorem isVectorNorm_dualNorm {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsVectorNorm P) :
    IsVectorNorm (dualNorm P) := by
  have hne : (normUnitBall P).Nonempty := ⟨0, hP.zero_mem_normUnitBall⟩
  have hsymm : ∀ z ∈ normUnitBall P, -z ∈ normUnitBall P := fun z hz ↦ by
    rw [mem_normUnitBall_iff, hP.neg]; exact hz
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun c x ↦ ?_, fun x y ↦ ?_⟩
  · exact le_csSup (hP.bddAbove_dualNorm_image x) ⟨0, hP.zero_mem_normUnitBall, by simp⟩
  · constructor
    · intro hx0
      by_contra hx_ne
      have hPx_pos : 0 < P x := lt_of_le_of_ne (hP.1 x) (Ne.symm ((hP.2.1 x).not.2 hx_ne))
      have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx_ne
      set t : ℝ := (P x)⁻¹
      have hz_mem : t • x ∈ normUnitBall P := by
        rw [mem_normUnitBall_iff, hP.2.2.1, abs_of_nonneg (inv_nonneg.2 hPx_pos.le),
          inv_mul_cancel₀ hPx_pos.ne']
      have hpos : 0 < ⟪t • x, x⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        have ht_pos : 0 < t := inv_pos.2 hPx_pos
        positivity
      have hle : ⟪t • x, x⟫_ℝ ≤ dualNorm P x :=
        le_csSup (hP.bddAbove_dualNorm_image x) ⟨t • x, hz_mem, rfl⟩
      linarith
    · rintro rfl
      rw [dualNorm_def]
      refine le_antisymm (csSup_le (Set.Nonempty.image _ hne) ?_) ?_
      · rintro _ ⟨z, -, rfl⟩; simp
      · exact le_csSup (hP.bddAbove_dualNorm_image 0) ⟨0, hP.zero_mem_normUnitBall, by simp⟩
  · exact dual_homog_helper hsymm hP.bddAbove_dualNorm_image hP.dualNorm_attained c x
  · obtain ⟨z, hz, hz_eq⟩ := hP.dualNorm_attained (x + y)
    rw [← hz_eq, inner_add_right]
    exact add_le_add (le_csSup (hP.bddAbove_dualNorm_image x) ⟨z, hz, rfl⟩)
      (le_csSup (hP.bddAbove_dualNorm_image y) ⟨z, hz, rfl⟩)

/-- **Bidual Norm Theorem**: for any vector norm `P` on `EuclideanSpace ℝ (Fin n)`, the bidual norm
coincides with `P`, i.e., `dualNorm (dualNorm P) x = P x` for all `x`. -/
theorem dualNorm_dualNorm {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsVectorNorm P)
    (x : EuclideanSpace ℝ (Fin n)) : dualNorm (dualNorm P) x = P x := by
  have hPstar : IsVectorNorm (dualNorm P) := isVectorNorm_dualNorm hP
  have hP2 : IsVectorNorm (dualNorm (dualNorm P)) := isVectorNorm_dualNorm hPstar
  have hne_star : (normUnitBall (dualNorm P)).Nonempty := ⟨0, hPstar.zero_mem_normUnitBall⟩
  have hne_P : (normUnitBall P).Nonempty := ⟨0, hP.zero_mem_normUnitBall⟩
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    refine csSup_le (Set.Nonempty.image _ hne_star) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [real_inner_comm]
    calc ⟪x, y⟫_ℝ ≤ P x * dualNorm P y := hP.inner_le_mul_dualNorm x y
      _ ≤ P x * 1 := mul_le_mul_of_nonneg_left hy (hP.1 x)
      _ = P x := mul_one _
  · have hnot_le : ∀ r : ℝ, 0 < r → r < P x → r ≤ dualNorm (dualNorm P) x := by
      intro r hr_pos hr_lt
      set x' := r⁻¹ • x
      have hx'_gt : 1 < P x' := by
        rw [hP.2.2.1, abs_of_nonneg (inv_nonneg.2 hr_pos.le)]
        exact (one_lt_inv_mul₀ hr_pos).2 hr_lt
      have hx'_not : x' ∉ normUnitBall P := by
        rw [mem_normUnitBall_iff]; exact not_le.2 hx'_gt
      obtain ⟨f, u, hfu, hf_lt⟩ := geometric_hahn_banach_closed_point
        hP.convex_normUnitBall hP.isClosed_normUnitBall hx'_not
      have hu_pos : 0 < u := by simpa using hfu 0 hP.zero_mem_normUnitBall
      set v : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm f
      have hv_apply : ∀ z, ⟪v, z⟫_ℝ = f z := fun z ↦ by
        simp [v, InnerProductSpace.toDual_symm_apply]
      set y : EuclideanSpace ℝ (Fin n) := u⁻¹ • v
      have hy_ball : y ∈ normUnitBall (dualNorm P) := by
        rw [mem_normUnitBall_iff, dualNorm_def]
        refine csSup_le (Set.Nonempty.image _ hne_P) ?_
        rintro _ ⟨z, hz, rfl⟩
        dsimp only
        rw [real_inner_comm y z, real_inner_smul_left, hv_apply]
        exact (inv_mul_le_iff₀ hu_pos).2 (by simpa [mul_one] using (hfu z hz).le)
      have hlt_inner : r < ⟪y, x⟫_ℝ := by
        have h2 : 1 < u⁻¹ * f x' := (one_lt_inv_mul₀ hu_pos).2 hf_lt
        have hfx' : u⁻¹ * f x' = r⁻¹ * ⟪y, x⟫_ℝ := by
          simp only [x', map_smul, smul_eq_mul, y, real_inner_smul_left, hv_apply]
          ring
        rw [hfx'] at h2
        exact (one_lt_inv_mul₀ hr_pos).1 h2
      exact hlt_inner.le.trans (le_csSup (hPstar.bddAbove_dualNorm_image x) ⟨y, hy_ball, rfl⟩)
    by_contra! hlt
    have hr_pos : 0 < (dualNorm (dualNorm P) x + P x) / 2 := by linarith [hP2.1 x]
    have hr_lt : (dualNorm (dualNorm P) x + P x) / 2 < P x := by linarith
    linarith [hnot_le _ hr_pos hr_lt]

end VectorNorms

/-! ### 3. Polar Sets and Support Gauges via Canonical `oneSidedPolar` and `Convex.supportFun` -/

section PolarSets

/-- The one-sided polar `InnerProductSpace.oneSidedPolar (normUnitBall P)` of a vector-norm unit
ball equals `normUnitBall (dualNorm P)`. -/
theorem oneSidedPolar_normUnitBall {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hP : IsVectorNorm P) :
    InnerProductSpace.oneSidedPolar (normUnitBall P) = normUnitBall (dualNorm P) := by
  ext z
  rw [InnerProductSpace.mem_oneSidedPolar, mem_normUnitBall_iff, dualNorm_def]
  have hconv := Convex.supportFun_le_iff (K := normUnitBall P)
    ⟨0, hP.zero_mem_normUnitBall⟩ (isCompact_normUnitBall hP).isBounded (u := z) (c := 1)
  rw [Convex.supportFun_def] at hconv
  exact hconv.symm

/-- Sharp Euclidean norm bound `‖z‖ ≤ 1 / r0` for every `z ∈ InnerProductSpace.oneSidedPolar K`
when `Metric.ball 0 r0 ⊆ K` (`0 < r0`). -/
theorem norm_le_inv_of_mem_oneSidedPolar {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {r0 : ℝ}
    (hr0 : 0 < r0) (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r0 ⊆ K)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ InnerProductSpace.oneSidedPolar K) : ‖z‖ ≤ 1 / r0 := by
  by_contra! hgt
  have hzn : 0 < ‖z‖ := lt_trans (div_pos zero_lt_one hr0) hgt
  have hmul : 1 < r0 * ‖z‖ := (div_lt_iff₀' hr0).1 hgt
  set r : ℝ := (1 + r0 * ‖z‖) / (2 * ‖z‖)
  have hr_lt : r < r0 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * ‖z‖)]
    linarith
  set y : EuclideanSpace ℝ (Fin n) := (r / ‖z‖) • z
  have hy_mem : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r0 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hzn.ne']
    exact hr_lt
  have hinner : ⟪y, z⟫_ℝ ≤ 1 := InnerProductSpace.mem_oneSidedPolar.1 hz y (hball hy_mem)
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
  have hval : r / ‖z‖ * ‖z‖ ^ 2 = (1 + r0 * ‖z‖) / 2 := by
    dsimp only [r]
    field_simp [hzn.ne']
  linarith

/-- Whenever `K ⊆ EuclideanSpace ℝ (Fin n)` contains an open ball `Metric.ball 0 r0` (`0 < r0`),
its one-sided polar `InnerProductSpace.oneSidedPolar K` is compact. -/
theorem isCompact_oneSidedPolar_of_ball_subset {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {r0 : ℝ} (hr0 : 0 < r0) (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r0 ⊆ K) :
    IsCompact (InnerProductSpace.oneSidedPolar K) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / r0)).of_isClosed_subset
    (InnerProductSpace.isClosed_oneSidedPolar K) fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff]
  exact norm_le_inv_of_mem_oneSidedPolar hr0 hball hz

/-- Bipolar support-function characterization for closed convex sets `K` containing an open ball
`Metric.ball 0 r0`: `x ∈ K ↔ Convex.supportFun (InnerProductSpace.oneSidedPolar K) x ≤ 1`. -/
theorem mem_iff_supportFun_oneSidedPolar_le_one {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {r0 : ℝ} (hr0 : 0 < r0) (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r0 ⊆ K)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ K ↔ Convex.supportFun (InnerProductSpace.oneSidedPolar K) x ≤ 1 := by
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := hball (mem_ball_self hr0)
  have hPol_comp := isCompact_oneSidedPolar_of_ball_subset hr0 hball
  rw [Convex.supportFun_le_iff ⟨0, InnerProductSpace.zero_mem_oneSidedPolar K⟩ hPol_comp.isBounded,
    ← InnerProductSpace.mem_oneSidedPolar,
    InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex hK_closed hK_conv h0K]

/-- Convexity of `Convex.supportFun (InnerProductSpace.oneSidedPolar K)` on `Set.univ` whenever
`Metric.ball 0 r0 ⊆ K` (`0 < r0`), without assuming symmetry of `K`. -/
theorem convexOn_supportFun_oneSidedPolar {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {r0 : ℝ}
    (hr0 : 0 < r0) (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r0 ⊆ K) :
    ConvexOn ℝ Set.univ (Convex.supportFun (InnerProductSpace.oneSidedPolar K)) := by
  have hPol_ne : (InnerProductSpace.oneSidedPolar K).Nonempty :=
    ⟨0, InnerProductSpace.zero_mem_oneSidedPolar K⟩
  have hPol_bdd := (isCompact_oneSidedPolar_of_ball_subset hr0 hball).isBounded
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc Convex.supportFun (InnerProductSpace.oneSidedPolar K) (a • x + b • y)
      ≤ Convex.supportFun (InnerProductSpace.oneSidedPolar K) (a • x) +
          Convex.supportFun (InnerProductSpace.oneSidedPolar K) (b • y) :=
        Convex.supportFun_add_le hPol_ne hPol_bdd (a • x) (b • y)
    _ = a * Convex.supportFun (InnerProductSpace.oneSidedPolar K) x +
          b * Convex.supportFun (InnerProductSpace.oneSidedPolar K) y := by
        rw [Convex.supportFun_smul_of_nonneg hPol_ne hPol_bdd x ha,
          Convex.supportFun_smul_of_nonneg hPol_ne hPol_bdd y hb]

/-- Upper Euclidean bound `Convex.supportFun (InnerProductSpace.oneSidedPolar K) x ≤ (1 / r0) * ‖x‖`
whenever `Metric.ball 0 r0 ⊆ K` (`0 < r0`). -/
theorem supportFun_oneSidedPolar_le_inv_mul_norm {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {r0 : ℝ} (hr0 : 0 < r0) (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r0 ⊆ K)
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex.supportFun (InnerProductSpace.oneSidedPolar K) x ≤ (1 / r0) * ‖x‖ := by
  have hPol_comp := isCompact_oneSidedPolar_of_ball_subset hr0 hball
  obtain ⟨z, hz, hz_eq⟩ := Convex.exists_mem_inner_eq_supportFun hPol_comp
    ⟨0, InnerProductSpace.zero_mem_oneSidedPolar K⟩ x
  rw [← hz_eq]
  exact (real_inner_le_norm z x).trans
    (mul_le_mul_of_nonneg_right (norm_le_inv_of_mem_oneSidedPolar hr0 hball hz) (norm_nonneg x))

/-- Global `(1 / r0)`-Lipschitz continuity of
`Convex.supportFun (InnerProductSpace.oneSidedPolar K)` whenever `Metric.ball 0 r0 ⊆ K` (`0 < r0`),
without assuming symmetry of `K`. -/
theorem abs_supportFun_oneSidedPolar_sub_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {r0 : ℝ}
    (hr0 : 0 < r0) (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r0 ⊆ K)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |Convex.supportFun (InnerProductSpace.oneSidedPolar K) x -
        Convex.supportFun (InnerProductSpace.oneSidedPolar K) y| ≤ (1 / r0) * ‖x - y‖ := by
  have hPol_ne : (InnerProductSpace.oneSidedPolar K).Nonempty :=
    ⟨0, InnerProductSpace.zero_mem_oneSidedPolar K⟩
  have hPol_bdd := (isCompact_oneSidedPolar_of_ball_subset hr0 hball).isBounded
  refine abs_le.2 ⟨?_, ?_⟩
  · have h1 := Convex.supportFun_add_le hPol_ne hPol_bdd x (y - x)
    rw [add_sub_cancel] at h1
    have h2 := supportFun_oneSidedPolar_le_inv_mul_norm hr0 hball (y - x)
    rw [norm_sub_rev] at h2
    linarith
  · have h1 := Convex.supportFun_add_le hPol_ne hPol_bdd y (x - y)
    rw [add_sub_cancel] at h1
    have h2 := supportFun_oneSidedPolar_le_inv_mul_norm hr0 hball (x - y)
    linarith

/-- Continuity of `Convex.supportFun (InnerProductSpace.oneSidedPolar K)` whenever
`Metric.ball 0 r0 ⊆ K` (`0 < r0`), without assuming symmetry of `K`. -/
theorem continuous_supportFun_oneSidedPolar {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {r0 : ℝ}
    (hr0 : 0 < r0) (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r0 ⊆ K) :
    Continuous (Convex.supportFun (InnerProductSpace.oneSidedPolar K)) := by
  refine continuous_iff_continuousAt.2 fun x ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  refine ⟨ε * r0, mul_pos hε hr0, fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  have h1 := abs_supportFun_oneSidedPolar_sub_le hr0 hball y x
  have h2 : (1 / r0) * ‖y - x‖ < (1 / r0) * (ε * r0) :=
    mul_lt_mul_of_pos_left hy (div_pos zero_lt_one hr0)
  have h3 : (1 / r0) * (ε * r0) = ε := by field_simp [hr0.ne']
  linarith

/-- For any compact convex symmetric set `K ⊆ EuclideanSpace ℝ (Fin n)` (`∀ x ∈ K, -x ∈ K`)
containing an open ball `Metric.ball 0 r0` (`0 < r0`),
`Convex.supportFun (InnerProductSpace.oneSidedPolar K)` is a vector norm whose unit ball equals `K`
and whose dual norm unit ball equals `InnerProductSpace.oneSidedPolar K`. -/
theorem isVectorNorm_supportFun_oneSidedPolar {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {r0 : ℝ} (hr0 : 0 < r0) (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r0 ⊆ K)
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K) :
    let P := Convex.supportFun (InnerProductSpace.oneSidedPolar K)
    IsVectorNorm P ∧ normUnitBall P = K ∧
      normUnitBall (dualNorm P) = InnerProductSpace.oneSidedPolar K := by
  intro P
  have hPol_comp := isCompact_oneSidedPolar_of_ball_subset hr0 hball
  have hPol_zero : (0 : EuclideanSpace ℝ (Fin n)) ∈ InnerProductSpace.oneSidedPolar K :=
    InnerProductSpace.zero_mem_oneSidedPolar K
  have hPol_ne : (InnerProductSpace.oneSidedPolar K).Nonempty := ⟨0, hPol_zero⟩
  have hPol_symm : ∀ z ∈ InnerProductSpace.oneSidedPolar K,
      -z ∈ InnerProductSpace.oneSidedPolar K := fun z hz ↦
    InnerProductSpace.mem_oneSidedPolar.2 fun x hx ↦ by
      rw [inner_neg_right, ← inner_neg_left]
      exact InnerProductSpace.mem_oneSidedPolar.1 hz (-x) (hK_symm x hx)
  have hbdd : ∀ x, BddAbove ((fun z ↦ ⟪z, x⟫_ℝ) '' InnerProductSpace.oneSidedPolar K) :=
    Convex.bddAbove_inner_image hPol_comp.isBounded
  have hatt : ∀ x, ∃ z ∈ InnerProductSpace.oneSidedPolar K,
      ⟪z, x⟫_ℝ = sSup ((fun w ↦ ⟪w, x⟫_ℝ) '' InnerProductSpace.oneSidedPolar K) := fun x ↦ by
    simpa [Convex.supportFun_def] using Convex.exists_mem_inner_eq_supportFun hPol_comp hPol_ne x
  have hP : IsVectorNorm P := by
    refine ⟨Convex.supportFun_nonneg_of_zero_mem hPol_comp.isBounded hPol_zero, fun x ↦ ?_,
      fun c x ↦ by simpa [P, Convex.supportFun_def] using dual_homog_helper hPol_symm hbdd hatt c x,
      Convex.supportFun_add_le hPol_ne hPol_comp.isBounded⟩
    constructor
    · intro hx0
      by_contra hx_ne
      have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx_ne
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hK_comp.isBounded
      set Rpos := max 1 R
      have hRpos : 0 < Rpos := lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
      set z := (1 / Rpos / ‖x‖) • x
      have hz_pol : z ∈ InnerProductSpace.oneSidedPolar K :=
        InnerProductSpace.mem_oneSidedPolar.2 fun y hy ↦ by
          have hy_norm : ‖y‖ ≤ Rpos := by
            have hmem := hR hy
            rw [mem_closedBall_zero_iff] at hmem
            exact hmem.trans (le_max_right 1 R)
          rw [real_inner_smul_right]
          calc 1 / Rpos / ‖x‖ * ⟪y, x⟫_ℝ ≤ 1 / Rpos / ‖x‖ * (‖y‖ * ‖x‖) :=
                mul_le_mul_of_nonneg_left (real_inner_le_norm y x) (by positivity)
            _ ≤ 1 / Rpos / ‖x‖ * (Rpos * ‖x‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hy_norm hxn.le) (by positivity)
            _ = 1 := by field_simp [hxn.ne', hRpos.ne']
      have hz_pos : 0 < ⟪z, x⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; positivity
      have hle : ⟪z, x⟫_ℝ ≤ P x := Convex.inner_le_supportFun hPol_comp.isBounded hz_pol x
      linarith
    · rintro rfl
      exact Convex.supportFun_zero_right hPol_ne
  have hunit : normUnitBall P = K := by
    ext x
    rw [mem_normUnitBall_iff]
    exact (mem_iff_supportFun_oneSidedPolar_le_one hr0 hball hK_comp.isClosed hK_conv x).symm
  have hdual_unit : normUnitBall (dualNorm P) = InnerProductSpace.oneSidedPolar K := by
    rw [← oneSidedPolar_normUnitBall hP, hunit]
  exact ⟨hP, hunit, hdual_unit⟩

end PolarSets

end Papers.arxiv_2109_09835

end
