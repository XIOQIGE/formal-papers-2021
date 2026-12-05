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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Problem Formulation, Lagrangian Duality, Multiplier Bounds, and QCQP Reduction

Foundational definitions, primal-dual projection geometry, Slater strong duality, KKT optimality
conditions, Lagrange multiplier upper bounds, doubling-trick runtime summation, and the fixed-$t$
kernel discriminant analysis QCQP reduction for `arXiv:2109.09835v1`, proved in Lean under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2109_09835.strongConvexOn_univ_iff_first_order`,
  `Papers.arxiv_2109_09835.strongConvexOn_quad_growth_of_isMinOn`: first-order characterization
  and global-minimizer quadratic growth for $\alpha$-strongly convex functions.
* `Papers.arxiv_2109_09835.constraintSet`, `Papers.arxiv_2109_09835.constraintVec`,
  `Papers.arxiv_2109_09835.IsApproxProjection`, `Papers.arxiv_2109_09835.dualNonneg`,
  `Papers.arxiv_2109_09835.dualCone`, `Papers.arxiv_2109_09835.dualBox`: feasible constraint
  intersection $\mathcal{K}$, stacked constraint map $\mathbf{h}(x)$, approximate projection
  predicate, nonnegative dual orthant, and bounded $\ell_\infty$ dual box $\mathcal{D} = [0, R]^m$.
* `Papers.arxiv_2109_09835.lagrangian`, `Papers.arxiv_2109_09835.dualObj`,
  `Papers.arxiv_2109_09835.strongConvexOn_lagrangian`,
  `Papers.arxiv_2109_09835.hasLipschitzGrad_lagrangian`,
  `Papers.arxiv_2109_09835.primalMinimizer`, `Papers.arxiv_2109_09835.primalMinimizer_isMinOn`,
  `Papers.arxiv_2109_09835.dualObj_eq_lagrangian_primalMinimizer`,
  `Papers.arxiv_2109_09835.primalMinimizer_unique`,
  `Papers.arxiv_2109_09835.norm_sub_primalMinimizer_sq_le`,
  `Papers.arxiv_2109_09835.concaveOn_dualObj`: Lagrangian $\mathcal{L}(x, \lambda)$, dual
  objective $d(\lambda)$, $2$-strong convexity and $(2 + \|\lambda\|_1 L)$-smoothness in $x$,
  unique unconstrained primal minimizer $x^*_\lambda$, quadratic growth, and concavity of $d$.
* `Papers.arxiv_2109_09835.existsUnique_primalProjection`,
  `Papers.arxiv_2109_09835.strong_duality_of_slater`,
  `Papers.arxiv_2109_09835.dualMultiplier_le_of_slater`,
  `Papers.arxiv_2109_09835.kkt_stationarity_of_strong_duality`,
  `Papers.arxiv_2109_09835.exists_dualMaximizer_kkt_of_slater`: existence and uniqueness of $x^*$,
  Slater strong duality, Slater multiplier bound, complementary slackness, $x^*_{\lambda_*} = x^*$,
  and KKT stationarity $2(x^* - x_0) + \sum_i \lambda_*^{(i)} \nabla h_i(x^*) = 0$.
* `Papers.arxiv_2109_09835.single_constraint_kkt_multiplier_le`,
  `Papers.arxiv_2109_09835.single_constraint_dual_bound`,
  `Papers.arxiv_2109_09835.quadConstraint_kkt_multiplier_le`,
  `Papers.arxiv_2109_09835.quadConstraint_kkt_multiplier_le_sup`,
  `Papers.arxiv_2109_09835.quadConstraint_exists_kkt_bound`,
  `Papers.arxiv_2109_09835.doubling_sum_sqrt_mul_log_le`,
  `Papers.arxiv_2109_09835.doubling_sum_sqrt_mul_log_scaled_le`: single-constraint boundary
  multiplier bound $2B/Q$, PSD quadratic multiplier bound $B X^* / c_i$, and doubling-trick sum.
* `Papers.arxiv_2109_09835.kernelDiscriminant_obj_eq`,
  `Papers.arxiv_2109_09835.kernelDiscriminant_isMaxOn_iff_isMinOn`: completing-the-square
  reduction of the fixed-$t$ kernel discriminant QCQP to Euclidean projection onto $(2 : ℝ) • a$.

## Source correspondence

From `main.tex` and `appendix.tex`
(`arXiv:2109.09835v1`):

* `main.tex:147-150`, `main.tex:258-302`,
  `main.tex:402-407`: `strongConvexOn_univ_iff_first_order`,
  `strongConvexOn_quad_growth_of_isMinOn`, `constraintSet`, `constraintVec`, `IsApproxProjection`,
  `dualNonneg`, `dualCone`, `dualBox`.
* `main.tex:328-348`, `main.tex:390-400`, `main.tex:507-512`: `lagrangian`, `dualObj`,
  `strongConvexOn_lagrangian`, `hasLipschitzGrad_lagrangian`, `primalMinimizer`,
  `primalMinimizer_isMinOn`, `dualObj_eq_lagrangian_primalMinimizer`, `primalMinimizer_unique`,
  `norm_sub_primalMinimizer_sq_le`, `concaveOn_dualObj`.
* `main.tex:303-319`, `appendix.tex:733-746`: `existsUnique_primalProjection`,
  `strong_duality_of_slater`, `dualMultiplier_le_of_slater`,
  `complementary_slackness_of_strong_duality`, `primalMinimizer_eq_of_strong_duality`,
  `kkt_stationarity_of_strong_duality`, `exists_dualMaximizer_kkt_of_slater`.
* `appendix.tex:420-470`: `single_constraint_kkt_multiplier_le`, `single_constraint_dual_bound`,
  `quadConstraint_kkt_multiplier_le`, `quadConstraint_kkt_multiplier_le_sup`,
  `quadConstraint_exists_kkt_bound`, `doubling_const_eq`, `doubling_sum_sqrt_mul_log_le`,
  `doubling_sum_sqrt_mul_log_scaled_le`.
* `main.tex:843-852`: `kernelDiscriminant_obj_eq`,
  `kernelDiscriminant_isMaxOn_iff_isMinOn`.

## Formalization Notes

None. Note on normalization: `main.tex:308` states existential KKT multipliers with $x^* - x_0$
unscaled (absorbing a factor of $1/2$), whereas the Lagrangian
$\mathcal{L}(x, \lambda) = \|x - x_0\|^2 + \lambda^\top \mathbf{h}(x)$ defined in `main.tex:334`
and `main.tex:392` has primal gradient $2(x^* - x_0) + \sum_{i=1}^m \lambda_*^{(i)} \nabla h_i(x^*)$
matching `appendix.tex:434` and cancelling the factor $2$ of $\nabla(x^\top A_i x - c_i) = 2 A_i x$
in `appendix.tex:445`.
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2109_09835

/-! ### 1. Preliminaries and Problem Setup -/

/-- First-order characterization of $\alpha$-strong convexity on `EuclideanSpace ℝ (Fin n)`:
`StrongConvexOn Set.univ α F` holds if and only if
$F(x) + \langle \nabla F(x), y - x \rangle + \frac{\alpha}{2}\|x - y\|^2 \le F(y)$ everywhere. -/
theorem strongConvexOn_univ_iff_first_order {n : ℕ} {α : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : ∀ x, HasFDerivAt F (innerSL ℝ (gradF x)) x) :
    StrongConvexOn Set.univ α F ↔
      ∀ x y, F x + ⟪gradF x, y - x⟫_ℝ + α / 2 * ‖x - y‖ ^ 2 ≤ F y := by
  refine ⟨fun hf x y ↦ ?_, fun hfo ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  · simpa only [norm_sub_rev y x] using hf.add_inner_add_half_le_of_hasFDerivAt (hgrad x) y
  · set z : EuclideanSpace ℝ (Fin n) := a • x + b • y
    have hxz : x - z = b • (x - y) := by
      have hb1 : 1 - a = b := by linarith
      calc
        x - z = (1 - a) • x - b • y := by simp only [z, sub_smul, one_smul]; abel
        _ = b • (x - y) := by rw [hb1, smul_sub]
    have hyz : y - z = -(a • (x - y)) := by
      have ha1 : 1 - b = a := by linarith
      calc
        y - z = (1 - b) • y - a • x := by simp only [z, sub_smul, one_smul]; abel
        _ = -(a • (x - y)) := by rw [ha1, smul_sub]; abel
    have hzx_sq : ‖z - x‖ ^ 2 = b ^ 2 * ‖x - y‖ ^ 2 := by
      rw [norm_sub_rev, hxz, norm_smul, Real.norm_of_nonneg hb, mul_pow]
    have hzy_sq : ‖z - y‖ ^ 2 = a ^ 2 * ‖x - y‖ ^ 2 := by
      rw [norm_sub_rev, hyz, norm_neg, norm_smul, Real.norm_of_nonneg ha, mul_pow]
    have h1 := mul_le_mul_of_nonneg_left (hfo z x) ha
    have h2 := mul_le_mul_of_nonneg_left (hfo z y) hb
    rw [hxz, real_inner_smul_right, hzx_sq] at h1
    rw [hyz, inner_neg_right, real_inner_smul_right, hzy_sq] at h2
    have hsum : (a + b) * F z + a * b * (a + b) * (α / 2 * ‖x - y‖ ^ 2) ≤ a * F x + b * F y := by
      linarith
    rw [hab, one_mul, mul_one] at hsum
    simp only [smul_eq_mul]; linarith

/-- Quadratic lower growth $\frac{\alpha}{2}\|x - x^*\|^2 \le F(x) - F(x^*)$ at a global minimizer
$x^*$ of an $\alpha$-strongly convex function $F$ on `EuclideanSpace ℝ (Fin n)`. -/
theorem strongConvexOn_quad_growth_of_isMinOn {n : ℕ} {α : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hf : StrongConvexOn Set.univ α F)
    (hmin : IsMinOn F Set.univ xStar) (x : EuclideanSpace ℝ (Fin n)) :
    α / 2 * ‖x - xStar‖ ^ 2 ≤ F x - F xStar :=
  hf.half_mul_norm_sub_sq_le_of_isMin hmin x

/-- The feasible constraint set
$\mathcal{K} = \{x \in \mathbb{R}^n \mid \forall i,\, h_i(x) \le 0\}$. -/
def constraintSet {n m : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, h i x ≤ 0}

/-- Definitional unfolding of `constraintSet`. -/
theorem constraintSet_def {n m : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    constraintSet h = {x | ∀ i, h i x ≤ 0} := rfl

@[simp, grind =]
theorem mem_constraintSet_iff {n m : ℕ} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ constraintSet h ↔ ∀ i, h i x ≤ 0 := Iff.rfl

/-- If every constraint $h_i$ is continuous, then `constraintSet h` is closed. -/
theorem isClosed_constraintSet {n m : ℕ} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_cont : ∀ i, Continuous (h i)) : IsClosed (constraintSet h) := by
  have heq : constraintSet h = ⋂ i : Fin m, {x | h i x ≤ 0} := by ext x; simp
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_le (hh_cont i) continuous_const

/-- If every constraint $h_i$ is convex on `Set.univ`, then `constraintSet h` is convex. -/
theorem convex_constraintSet {n m : ℕ} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i)) : Convex ℝ (constraintSet h) := by
  intro x hx y hy a b ha hb hab i
  have hle := (hh_conv i).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hle; nlinarith [hx i, hy i]

/-- The stacked constraint vector $\mathbf{h}(x) = (h_1(x), \dots, h_m(x)) \in \mathbb{R}^m$
in `EuclideanSpace ℝ (Fin m)`. -/
def constraintVec {n m : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ h i x)

/-- Definitional unfolding of `constraintVec`. -/
theorem constraintVec_def {n m : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : constraintVec h x = WithLp.toLp 2 (fun i ↦ h i x) := rfl

@[simp, grind =]
theorem constraintVec_apply {n m : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : constraintVec h x i = h i x := rfl

/-- Expansion of the Euclidean inner product $\langle \lambda, \mathbf{h}(x) \rangle$ as the finite
coordinate sum $\sum_i \lambda_i h_i(x)$. -/
theorem inner_constraintVec_eq_sum {n m : ℕ} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    ⟪lam, constraintVec h x⟫_ℝ = ∑ i, lam i * h i x := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [constraintVec_apply, mul_comm]

/-- If each component $h_i$ satisfies $|h_i(x) - h_i(y)| \le G \|x - y\|$ at $(x, y)$ with
$0 \le G$, then $\|\mathbf{h}(x) - \mathbf{h}(y)\| \le \sqrt{m}\, G \|x - y\|$. -/
theorem norm_constraintVec_sub_le {n m : ℕ} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {G : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hG : 0 ≤ G) (hlip : ∀ i, |h i x - h i y| ≤ G * ‖x - y‖) :
    ‖constraintVec h x - constraintVec h y‖ ≤ Real.sqrt m * G * ‖x - y‖ := by
  have hrhs_nn : 0 ≤ Real.sqrt m * G * ‖x - y‖ := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn, EuclideanSpace.real_norm_sq_eq]
  have hsum : (∑ i : Fin m, (constraintVec h x - constraintVec h y) i ^ 2) ≤
      ∑ _i : Fin m, (G * ‖x - y‖) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : |(constraintVec h x - constraintVec h y) i| ≤ G * ‖x - y‖ := by
      simpa [PiLp.sub_apply] using hlip i
    exact sq_le_sq.2 (hi.trans_eq (abs_of_nonneg (mul_nonneg hG (norm_nonneg _))).symm)
  have hconst : (∑ _i : Fin m, (G * ‖x - y‖) ^ 2) = (Real.sqrt m * G * ‖x - y‖) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    ring
  exact hsum.trans_eq hconst

/-- Approximate Euclidean projection predicate with objective tolerance `εObj` and constraint
violation tolerance `εCon`: $\|\bar{x} - x_0\|^2 \le \|x - x_0\|^2 + \varepsilon_{\mathrm{obj}}$ for
all $x \in \mathcal{K}$ and $h_i(\bar{x}) \le \varepsilon_{\mathrm{con}}$ for all $i$. -/
def IsApproxProjection {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (εObj εCon : ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ x ∈ constraintSet h, ‖xBar - x0‖ ^ 2 ≤ ‖x - x0‖ ^ 2 + εObj) ∧ ∀ i, h i xBar ≤ εCon

/-- Definitional unfolding of `IsApproxProjection`. -/
theorem isApproxProjection_def {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (εObj εCon : ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    IsApproxProjection x0 h εObj εCon xBar =
      ((∀ x ∈ constraintSet h, ‖xBar - x0‖ ^ 2 ≤ ‖x - x0‖ ^ 2 + εObj) ∧
        ∀ i, h i xBar ≤ εCon) := rfl

@[simp, grind =]
theorem isApproxProjection_iff {n m : ℕ} {x0 : EuclideanSpace ℝ (Fin n)}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {εObj εCon : ℝ} {xBar : EuclideanSpace ℝ (Fin n)} :
    IsApproxProjection x0 h εObj εCon xBar ↔
      (∀ x ∈ constraintSet h, ‖xBar - x0‖ ^ 2 ≤ ‖x - x0‖ ^ 2 + εObj) ∧
        ∀ i, h i xBar ≤ εCon := Iff.rfl

/-- Elementwise nonnegativity predicate $\lambda \ge 0$ on `EuclideanSpace ℝ (Fin m)`. -/
def dualNonneg {m : ℕ} (lam : EuclideanSpace ℝ (Fin m)) : Prop := ∀ i, 0 ≤ lam i

/-- Definitional unfolding of `dualNonneg`. -/
theorem dualNonneg_def {m : ℕ} (lam : EuclideanSpace ℝ (Fin m)) :
    dualNonneg lam = (∀ i, 0 ≤ lam i) := rfl

@[simp, grind =]
theorem dualNonneg_iff {m : ℕ} {lam : EuclideanSpace ℝ (Fin m)} :
    dualNonneg lam ↔ ∀ i, 0 ≤ lam i := Iff.rfl

/-- The nonnegative dual cone $\mathbb{R}_+^m$ in `EuclideanSpace ℝ (Fin m)`. -/
def dualCone (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {lam | dualNonneg lam}

/-- Definitional unfolding of `dualCone`. -/
theorem dualCone_def (m : ℕ) : dualCone m = {lam | dualNonneg lam} := rfl

@[simp, grind =]
theorem mem_dualCone_iff {m : ℕ} {lam : EuclideanSpace ℝ (Fin m)} :
    lam ∈ dualCone m ↔ dualNonneg lam := Iff.rfl

/-- The origin belongs to `dualCone m`. -/
theorem zero_mem_dualCone (m : ℕ) : (0 : EuclideanSpace ℝ (Fin m)) ∈ dualCone m := fun _ ↦ le_rfl

/-- `dualCone m` is convex. -/
theorem convex_dualCone (m : ℕ) : Convex ℝ (dualCone m) := by
  intro x hx y hy a b ha hb _ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- `dualCone m` is closed. -/
theorem isClosed_dualCone (m : ℕ) : IsClosed (dualCone m) := by
  have heq : dualCone m = ⋂ i : Fin m, {lam : EuclideanSpace ℝ (Fin m) | 0 ≤ lam i} := by
    ext lam; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

/-- The bounded $\ell_\infty$ dual box $\mathcal{D} = \{\lambda \in \mathbb{R}^m \mid \forall i,\,
\lambda_i \in [0, R]\}$. -/
def dualBox (m : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin m)) := {lam | ∀ i, lam i ∈ Set.Icc 0 R}

/-- Definitional unfolding of `dualBox`. -/
theorem dualBox_def (m : ℕ) (R : ℝ) : dualBox m R = {lam | ∀ i, lam i ∈ Set.Icc 0 R} := rfl

@[simp, grind =]
theorem mem_dualBox_iff {m : ℕ} {R : ℝ} {lam : EuclideanSpace ℝ (Fin m)} :
    lam ∈ dualBox m R ↔ ∀ i, lam i ∈ Set.Icc 0 R := Iff.rfl

/-- Every element of `dualBox m R` belongs to `dualCone m`. -/
theorem dualBox_subset_dualCone (m : ℕ) (R : ℝ) : dualBox m R ⊆ dualCone m :=
  fun _ hlam i ↦ (hlam i).1

/-- For `0 ≤ R`, the origin belongs to `dualBox m R`. -/
theorem zero_mem_dualBox {m : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ dualBox m R := fun _ ↦ ⟨le_rfl, hR⟩

/-- `dualBox m R` is convex. -/
theorem convex_dualBox (m : ℕ) (R : ℝ) : Convex ℝ (dualBox m R) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply]
  exact (convex_Icc 0 R) (hx i) (hy i) ha hb hab

/-- `dualBox m R` is compact. -/
theorem isCompact_dualBox (m : ℕ) (R : ℝ) : IsCompact (dualBox m R) := by
  have hclosed : IsClosed (dualBox m R) := by
    have heq : dualBox m R =
        ⋂ i : Fin m, {lam : EuclideanSpace ℝ (Fin m) | lam i ∈ Set.Icc 0 R} := by ext lam; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt m * max R 0, fun lam hlam ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  have hmax : 0 ≤ Real.sqrt m * max R 0 := by positivity
  rw [← sq_le_sq₀ (norm_nonneg lam) hmax, EuclideanSpace.real_norm_sq_eq]
  have hsum : (∑ i : Fin m, lam i ^ 2) ≤ ∑ _i : Fin m, (max R 0) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦
      (sq_le_sq₀ (hlam i).1 (le_max_right R 0)).2 ((hlam i).2.trans (le_max_left R 0))
  have hconst : (∑ _i : Fin m, (max R 0) ^ 2) = (Real.sqrt m * max R 0) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg m)]
  exact hsum.trans_eq hconst

/-! ### 2. Lagrangian, Dual Objective, and Unique Primal Minimizer -/

/-- The Lagrangian
$\mathcal{L}(x, \lambda) = \|x - x_0\|^2 + \langle \lambda, \mathbf{h}(x) \rangle$
associated with the Euclidean projection problem onto `constraintSet h`. -/
def lagrangian {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖x - x0‖ ^ 2 + ⟪lam, constraintVec h x⟫_ℝ

/-- Definitional unfolding of `lagrangian`. -/
theorem lagrangian_def {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    lagrangian x0 h x lam = ‖x - x0‖ ^ 2 + ⟪lam, constraintVec h x⟫_ℝ := rfl

/-- Coordinate-sum expansion $\mathcal{L}(x, \lambda) = \|x - x_0\|^2 + \sum_i \lambda_i h_i(x)$. -/
theorem lagrangian_eq_add_sum {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    lagrangian x0 h x lam = ‖x - x0‖ ^ 2 + ∑ i, lam i * h i x := by
  rw [lagrangian_def, inner_constraintVec_eq_sum]

/-- The dual objective $d(\lambda) = \inf_{x \in \mathbb{R}^n} \mathcal{L}(x, \lambda)$. -/
def dualObj {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sInf ((fun x ↦ lagrangian x0 h x lam) '' Set.univ)

/-- Definitional unfolding of `dualObj`. -/
theorem dualObj_def {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (lam : EuclideanSpace ℝ (Fin m)) :
    dualObj x0 h lam = sInf ((fun x ↦ lagrangian x0 h x lam) '' Set.univ) := rfl

/-- Squared Euclidean distance $x \mapsto \|x - x_0\|^2$ is $2$-strongly convex on `Set.univ`. -/
theorem strongConvexOn_norm_sub_sq {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n)) :
    StrongConvexOn Set.univ 2 (fun x ↦ ‖x - x0‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have haff : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x0‖ ^ 2 - 2 / (2 : ℝ) * ‖x‖ ^ 2) =
      fun x ↦ ((-2 : ℝ) • (innerSL ℝ x0).toLinearMap) x + ‖x0‖ ^ 2 := by
    ext x
    simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul]
    rw [norm_sub_sq_real, real_inner_comm x x0]
    ring
  rw [haff]
  exact (((-2 : ℝ) • (innerSL ℝ x0).toLinearMap).convexOn convex_univ).add
    (convexOn_const (‖x0‖ ^ 2) convex_univ)

private lemma convexOn_sum_univ {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ by
    simpa only [smul_eq_mul] using (hf i hi).2 hx hy ha hb hab

/-- Whenever each constraint $h_i$ is convex on `Set.univ` and $\lambda \ge 0$, the primal
Lagrangian $x \mapsto \mathcal{L}(x, \lambda)$ is $2$-strongly convex on `Set.univ`. -/
theorem strongConvexOn_lagrangian {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam : EuclideanSpace ℝ (Fin m)}
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i)) (hlam : dualNonneg lam) :
    StrongConvexOn Set.univ 2 (fun x ↦ lagrangian x0 h x lam) := by
  have hpen_conv : ConvexOn ℝ Set.univ (fun x ↦ ⟪lam, constraintVec h x⟫_ℝ) := by
    have heq : (fun x ↦ ⟪lam, constraintVec h x⟫_ℝ) = fun x ↦ ∑ i, (lam i • h i) x :=
      funext fun _ ↦ inner_constraintVec_eq_sum
    rw [heq]
    exact convexOn_sum_univ Finset.univ fun i _ ↦ (hh_conv i).smul (hlam i)
  have hadd := (strongConvexOn_norm_sub_sq x0).add (strongConvexOn_zero.2 hpen_conv)
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simpa only [Pi.add_apply, zero_div, zero_mul, add_zero, lagrangian_def] using
    hadd.2 hx hy ha hb hab

/-- Pointwise Fréchet derivative of $x \mapsto \mathcal{L}(x, \lambda)$ at $x$ when each $h_i$ has
Fréchet gradient `gradH i x` at $x$. -/
theorem hasFDerivAt_lagrangian {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (lam : EuclideanSpace ℝ (Fin m)) {x : EuclideanSpace ℝ (Fin n)}
    (hh_deriv : ∀ i, HasFDerivAt (h i) (innerSL ℝ (gradH i x)) x) :
    HasFDerivAt (fun y ↦ lagrangian x0 h y lam)
      (innerSL ℝ ((2 : ℝ) • (x - x0) + ∑ i, lam i • gradH i x)) x := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x0‖ ^ 2)
      (innerSL ℝ ((2 : ℝ) • (x - x0))) x := by
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x0‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ (x - x0)) x := by
      simpa [Function.comp_def] using
        (hasStrictFDerivAt_norm_sq (x - x0)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x0)
    exact hd.congr_fderiv (by ext v; simp [two_smul])
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i, lam i * h i y)
      (innerSL ℝ (∑ i, lam i • gradH i x)) x := by
    have hd := HasFDerivAt.sum (u := Finset.univ) fun (i : Fin m) _ ↦
      (hh_deriv i).const_mul (lam i)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)).congr_fderiv ?_
    ext v; simp [sum_apply]
  refine ((hnorm.add hsum).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp [lagrangian_eq_add_sum])).congr_fderiv ?_
  ext v; simp

/-- Whenever each $h_i$ is $L$-smooth (`TauCeti.HasLipschitzGrad L (h i) (gradH i)`) and
$\lambda \ge 0$, the primal Lagrangian $x \mapsto \mathcal{L}(x, \lambda)$ is
$(2 + (\sum_i \lambda_i) L)$-smooth with gradient
$x \mapsto 2(x - x_0) + \sum_i \lambda_i \nabla h_i(x)$. -/
theorem hasLipschitzGrad_lagrangian {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} {lam : EuclideanSpace ℝ (Fin m)}
    (hh_smooth : ∀ i, TauCeti.HasLipschitzGrad L (h i) (gradH i)) (hlam : dualNonneg lam) :
    TauCeti.HasLipschitzGrad (2 + (∑ i, lam i) * L)
      (fun x ↦ lagrangian x0 h x lam)
      (fun x ↦ (2 : ℝ) • (x - x0) + ∑ i, lam i • gradH i x) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨?_, fun x ↦ hasFDerivAt_lagrangian x0 lam fun i ↦ (hh_smooth i).hasFDerivAt x,
    fun x y ↦ ?_⟩
  · rcases isEmpty_or_nonempty (Fin m) with hempty | hne
    · simp
    · obtain ⟨i₀⟩ := hne
      have hL : 0 ≤ L := (hh_smooth i₀).nonneg
      have hsum_nn : 0 ≤ ∑ i, lam i := Finset.sum_nonneg fun i _ ↦ hlam i
      positivity
  · have hdiff : ((2 : ℝ) • (x - x0) + ∑ i, lam i • gradH i x) -
        ((2 : ℝ) • (y - x0) + ∑ i, lam i • gradH i y) =
        (2 : ℝ) • (x - y) + ∑ i, lam i • (gradH i x - gradH i y) := by
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← smul_sub]
      congr 1
      · congr 1; abel
      · exact Finset.sum_congr rfl fun i _ ↦ (smul_sub (lam i) (gradH i x) (gradH i y)).symm
    rw [hdiff]
    have h1 := norm_add_le ((2 : ℝ) • (x - y)) (∑ i, lam i • (gradH i x - gradH i y))
    rw [norm_smul, Real.norm_ofNat] at h1
    have h2 : ‖∑ i, lam i • (gradH i x - gradH i y)‖ ≤ ∑ i, lam i * (L * ‖x - y‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (hlam i)]
      exact mul_le_mul_of_nonneg_left ((hh_smooth i).lipschitz x y) (hlam i)
    have h3 : 2 * ‖x - y‖ + ∑ i, lam i * (L * ‖x - y‖) =
        (2 + (∑ i, lam i) * L) * ‖x - y‖ := by rw [← Finset.sum_mul]; ring
    linarith

/-- Continuity of $x \mapsto \mathcal{L}(x, \lambda)$ whenever each $h_i$ is continuous. -/
theorem continuous_lagrangian {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (lam : EuclideanSpace ℝ (Fin m))
    (hh_cont : ∀ i, Continuous (h i)) :
    Continuous (fun x ↦ lagrangian x0 h x lam) := by
  have heq : (fun x ↦ lagrangian x0 h x lam) = fun x ↦ ‖x - x0‖ ^ 2 + ∑ i, lam i * h i x :=
    funext fun x ↦ lagrangian_eq_add_sum x0 h x lam
  rw [heq]
  fun_prop

/-- Existence and uniqueness of the unconstrained global minimizer of
$x \mapsto \mathcal{L}(x, \lambda)$ when each $h_i$ is continuous and convex on `Set.univ` and
$\lambda \ge 0$. -/
theorem existsUnique_isMinOn_lagrangian {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam : EuclideanSpace ℝ (Fin m)}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hlam : dualNonneg lam) :
    ∃! xStar, IsMinOn (fun x ↦ lagrangian x0 h x lam) Set.univ xStar := by
  have hsc : StrongConcaveOn Set.univ 2 (-(fun x ↦ lagrangian x0 h x lam)) :=
    Optimization.strongConcaveOn_iff_strongConvexOn_neg.2
      (by simpa only [neg_neg] using strongConvexOn_lagrangian x0 hh_conv hlam)
  have hcont : ContinuousOn (-(fun x ↦ lagrangian x0 h x lam)) Set.univ :=
    (continuous_lagrangian x0 lam hh_cont).neg.continuousOn
  obtain ⟨u, ⟨_, humax⟩, huniq⟩ :=
    Optimization.existsUnique_isMaxOn_of_strongConcaveOn univ_nonempty isClosed_univ hcont hsc
      zero_lt_two
  have hiff : ∀ z : EuclideanSpace ℝ (Fin n),
      IsMaxOn (-(fun x ↦ lagrangian x0 h x lam)) Set.univ z ↔
        IsMinOn (fun x ↦ lagrangian x0 h x lam) Set.univ z := fun z ↦ by
    simp only [IsMaxOn, IsMinOn, IsMaxFilter, IsMinFilter, eventually_principal, Pi.neg_apply,
      neg_le_neg_iff]
  exact ⟨u, (hiff u).1 humax, fun v hv ↦ huniq v ⟨mem_univ v, (hiff v).2 hv⟩⟩

/-- The unique unconstrained primal minimizer $x^*_\lambda = \arg\min_{x \in \mathbb{R}^n}
\mathcal{L}(x, \lambda)$, falling back to `x0` when no unique minimizer exists. -/
def primalMinimizer {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if hex : ∃! x, IsMinOn (fun y ↦ lagrangian x0 h y lam) Set.univ x then hex.choose else x0

/-- When each $h_i$ is continuous and convex on `Set.univ` and $\lambda \ge 0$,
`primalMinimizer x0 h lam` globally minimizes $x \mapsto \mathcal{L}(x, \lambda)$ on `Set.univ`. -/
theorem primalMinimizer_isMinOn {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam : EuclideanSpace ℝ (Fin m)}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hlam : dualNonneg lam) :
    IsMinOn (fun x ↦ lagrangian x0 h x lam) Set.univ (primalMinimizer x0 h lam) := by
  have hex := existsUnique_isMinOn_lagrangian x0 hh_cont hh_conv hlam
  unfold primalMinimizer
  split_ifs
  exact hex.choose_spec.1

/-- Under continuous convex constraints and $\lambda \ge 0$, the dual objective equals the
Lagrangian at `primalMinimizer x0 h lam`: $d(\lambda) = \mathcal{L}(x^*_\lambda, \lambda)$. -/
theorem dualObj_eq_lagrangian_primalMinimizer {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam : EuclideanSpace ℝ (Fin m)}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hlam : dualNonneg lam) :
    dualObj x0 h lam = lagrangian x0 h (primalMinimizer x0 h lam) lam := by
  rw [dualObj_def]
  exact IsLeast.csInf_eq ⟨⟨primalMinimizer x0 h lam, mem_univ _, rfl⟩,
    by rintro _ ⟨x, hx, rfl⟩; exact primalMinimizer_isMinOn x0 hh_cont hh_conv hlam hx⟩

/-- For $\lambda \ge 0$ under continuous convex constraints,
$d(\lambda) \le \mathcal{L}(x, \lambda)$ for every $x \in \mathbb{R}^n$. -/
theorem dualObj_le_lagrangian {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam : EuclideanSpace ℝ (Fin m)}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hlam : dualNonneg lam) (x : EuclideanSpace ℝ (Fin n)) :
    dualObj x0 h lam ≤ lagrangian x0 h x lam := by
  rw [dualObj_eq_lagrangian_primalMinimizer x0 hh_cont hh_conv hlam]
  exact primalMinimizer_isMinOn x0 hh_cont hh_conv hlam (mem_univ x)

/-- Uniqueness of `primalMinimizer x0 h lam`: any global minimizer of
$y \mapsto \mathcal{L}(y, \lambda)$ on `Set.univ` coincides with `primalMinimizer x0 h lam`. -/
theorem primalMinimizer_unique {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hlam : dualNonneg lam) (hmin : IsMinOn (fun y ↦ lagrangian x0 h y lam) Set.univ x) :
    x = primalMinimizer x0 h lam := by
  obtain ⟨u, _, huniq⟩ := existsUnique_isMinOn_lagrangian x0 hh_cont hh_conv hlam
  exact (huniq x hmin).trans (huniq _ (primalMinimizer_isMinOn x0 hh_cont hh_conv hlam)).symm

/-- Quadratic growth of the primal Lagrangian around $x^*_\lambda$:
$\|x - x^*_\lambda\|^2 \le \mathcal{L}(x, \lambda) - d(\lambda)$. -/
theorem norm_sub_primalMinimizer_sq_le {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {lam : EuclideanSpace ℝ (Fin m)}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hlam : dualNonneg lam) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - primalMinimizer x0 h lam‖ ^ 2 ≤ lagrangian x0 h x lam - dualObj x0 h lam := by
  have hgrow := (strongConvexOn_lagrangian x0 hh_conv hlam).half_mul_norm_sub_sq_le_of_isMin
    (primalMinimizer_isMinOn x0 hh_cont hh_conv hlam) x
  rw [dualObj_eq_lagrangian_primalMinimizer x0 hh_cont hh_conv hlam]
  linarith

/-- Under continuous convex constraints $h_i$, the dual objective $d(\lambda)$ is concave on
`dualCone m`. -/
theorem concaveOn_dualObj {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i)) :
    ConcaveOn ℝ (dualCone m) (dualObj x0 h) := by
  refine ⟨convex_dualCone m, fun lam1 hlam1 lam2 hlam2 a b ha hb hab ↦ ?_⟩
  have hcomb : a • lam1 + b • lam2 ∈ dualCone m := (convex_dualCone m) hlam1 hlam2 ha hb hab
  set xStar := primalMinimizer x0 h (a • lam1 + b • lam2)
  have heq : dualObj x0 h (a • lam1 + b • lam2) = lagrangian x0 h xStar (a • lam1 + b • lam2) :=
    dualObj_eq_lagrangian_primalMinimizer x0 hh_cont hh_conv hcomb
  have haff : lagrangian x0 h xStar (a • lam1 + b • lam2) =
      a * lagrangian x0 h xStar lam1 + b * lagrangian x0 h xStar lam2 := by
    simp only [lagrangian_def, inner_add_left, real_inner_smul_left]
    have h1 : (a + b) * ‖xStar - x0‖ ^ 2 = ‖xStar - x0‖ ^ 2 := by rw [hab, one_mul]
    linarith
  have hle1 := dualObj_le_lagrangian x0 hh_cont hh_conv hlam1 xStar
  have hle2 := dualObj_le_lagrangian x0 hh_cont hh_conv hlam2 xStar
  simp only [smul_eq_mul]; rw [heq, haff]
  exact add_le_add (mul_le_mul_of_nonneg_left hle1 ha) (mul_le_mul_of_nonneg_left hle2 hb)

/-! ### 3. Euclidean Projection Existence, Slater Strong Duality, Multiplier Bound, and KKT -/

/-- A point $x^*$ belongs to `VariationalAnalysis.nearestPts (constraintSet h) x0` if and only if
$x^* \in \mathcal{K}$ and $x^*$ minimizes $x \mapsto \|x - x_0\|^2$ over $\mathcal{K}$. -/
theorem mem_nearestPts_constraintSet_iff {n m : ℕ} {x0 xStar : EuclideanSpace ℝ (Fin n)}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} :
    xStar ∈ VariationalAnalysis.nearestPts (constraintSet h) x0 ↔
      xStar ∈ constraintSet h ∧ IsMinOn (fun x ↦ ‖x - x0‖ ^ 2) (constraintSet h) xStar := by
  rw [VariationalAnalysis.mem_nearestPts_iff, isMinOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x0 xStar, norm_sub_rev x0 z]
  exact (sq_le_sq₀ (norm_nonneg (xStar - x0)) (norm_nonneg (z - x0))).symm

/-- Existence and uniqueness of the exact Euclidean projection $x^* \in \mathcal{K}$ minimizing
$\|x - x_0\|^2$ on `constraintSet h` whenever `constraintSet h` is nonempty, closed, and convex. -/
theorem existsUnique_primalProjection {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hK_ne : (constraintSet h).Nonempty)
    (hK_closed : IsClosed (constraintSet h)) (hK_conv : Convex ℝ (constraintSet h)) :
    ∃! xStar, xStar ∈ constraintSet h ∧
      IsMinOn (fun x ↦ ‖x - x0‖ ^ 2) (constraintSet h) xStar := by
  simpa only [← mem_nearestPts_constraintSet_iff] using
    VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex hK_ne hK_closed hK_conv x0

/-- Weak duality for the Euclidean projection problem: for any feasible $x \in \mathcal{K}$ and
nonnegative multiplier $\lambda \in \mathrm{dualCone}\ m$, $d(\lambda) \le \|x - x_0\|^2$. -/
theorem dualObj_le_norm_sub_sq_of_mem_constraintSet {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin m)}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hx : x ∈ constraintSet h) (hlam : lam ∈ dualCone m) :
    dualObj x0 h lam ≤ ‖x - x0‖ ^ 2 := by
  have hle := dualObj_le_lagrangian x0 hh_cont hh_conv hlam x
  rw [lagrangian_eq_add_sum] at hle
  have hnonpos : ∑ i, lam i * h i x ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam i) (hx i)
  linarith

/-- Explicit Slater upper bound on dual multipliers: for any Slater point $\hat{x}$ with
$h_i(\hat{x}) < 0$ for all $i$ and any $\lambda^* \in \mathrm{dualCone}\ m$ satisfying
$0 \le d(\lambda^*)$ (in particular any dual maximizer since $d(0) = 0$),
$\lambda^*_i \le \|\hat{x} - x_0\|^2 / (-h_i(\hat{x}))$ for every $i$. -/
theorem dualMultiplier_le_of_slater {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {xHat : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hSlater : ∀ i, h i xHat < 0) (hlam : lamStar ∈ dualCone m)
    (hd_nonneg : 0 ≤ dualObj x0 h lamStar) (i : Fin m) :
    lamStar i ≤ ‖xHat - x0‖ ^ 2 / (-h i xHat) := by
  rw [le_div_iff₀ (neg_pos.2 (hSlater i))]
  have hle := hd_nonneg.trans (dualObj_le_lagrangian x0 hh_cont hh_conv hlam xHat)
  rw [lagrangian_eq_add_sum] at hle
  have hsum : ∑ j, lamStar j * (-h j xHat) ≤ ‖xHat - x0‖ ^ 2 := by
    have hneg : -(∑ j, lamStar j * h j xHat) = ∑ j, lamStar j * (-h j xHat) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (mul_neg (lamStar j) (h j xHat)).symm
    linarith
  exact (Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (hlam j) (neg_nonneg.2 (hSlater j).le)) (Finset.mem_univ i)).trans hsum

/-- Complementary slackness from strong duality: if $x^* \in \mathcal{K}$,
$\lambda^* \in \mathrm{dualCone}\ m$, and $d(\lambda^*) = \|x^* - x_0\|^2$, then
$\lambda^*_i h_i(x^*) = 0$ for every $i$. -/
theorem complementary_slackness_of_strong_duality {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hxStar : xStar ∈ constraintSet h) (hlam : lamStar ∈ dualCone m)
    (hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2) (i : Fin m) :
    lamStar i * h i xStar = 0 := by
  have hle := dualObj_le_lagrangian x0 hh_cont hh_conv hlam xStar
  rw [hstrong, lagrangian_eq_add_sum] at hle
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ -(lamStar j * h j xStar) :=
    fun j _ ↦ neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hlam j) (hxStar j))
  have hsum_zero : ∑ j, -(lamStar j * h j xStar) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg hnn)
    rw [Finset.sum_neg_distrib]; linarith
  exact neg_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum_zero i (Finset.mem_univ i))

/-- Primal minimizer recovery from strong duality: if $x^* \in \mathcal{K}$,
$\lambda^* \in \mathrm{dualCone}\ m$, and $d(\lambda^*) = \|x^* - x_0\|^2$, then
`primalMinimizer x0 h lamStar = xStar`. -/
theorem primalMinimizer_eq_of_strong_duality {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hxStar : xStar ∈ constraintSet h) (hlam : lamStar ∈ dualCone m)
    (hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2) :
    primalMinimizer x0 h lamStar = xStar := by
  have hcs_sum : ∑ i, lamStar i * h i xStar = 0 := Finset.sum_eq_zero fun i _ ↦
    complementary_slackness_of_strong_duality x0 hh_cont hh_conv hxStar hlam hstrong i
  have hlag_eq : lagrangian x0 h xStar lamStar = dualObj x0 h lamStar := by
    rw [lagrangian_eq_add_sum, hcs_sum, add_zero, hstrong]
  have hmin : IsMinOn (fun x ↦ lagrangian x0 h x lamStar) Set.univ xStar := fun x _ ↦ by
    change lagrangian x0 h xStar lamStar ≤ lagrangian x0 h x lamStar
    rw [hlag_eq]
    exact dualObj_le_lagrangian x0 hh_cont hh_conv hlam x
  exact (primalMinimizer_unique x0 hh_cont hh_conv hlam hmin).symm

/-- First-order KKT stationarity at $x^*$: if $x^* \in \mathcal{K}$,
$\lambda^* \in \mathrm{dualCone}\ m$, $d(\lambda^*) = \|x^* - x_0\|^2$, and each $h_i$ has
Fréchet gradient `gradH i xStar` at $x^*$, then
$2(x^* - x_0) + \sum_i \lambda^*_i \nabla h_i(x^*) = 0$. -/
theorem kkt_stationarity_of_strong_duality {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hxStar : xStar ∈ constraintSet h) (hlam : lamStar ∈ dualCone m)
    (hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2)
    (hh_deriv : ∀ i, HasFDerivAt (h i) (innerSL ℝ (gradH i xStar)) xStar) :
    (2 : ℝ) • (xStar - x0) + ∑ i, lamStar i • gradH i xStar = 0 := by
  have hmin : IsMinOn (fun x ↦ lagrangian x0 h x lamStar) Set.univ xStar := by
    rw [← primalMinimizer_eq_of_strong_duality x0 hh_cont hh_conv hxStar hlam hstrong]
    exact primalMinimizer_isMinOn x0 hh_cont hh_conv hlam
  set g := (2 : ℝ) • (xStar - x0) + ∑ i, lamStar i • gradH i xStar
  have hzero : innerSL ℝ g = 0 :=
    (hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
      (hasFDerivAt_lagrangian x0 lamStar hh_deriv)
  have heval := DFunLike.congr_fun hzero g
  simp only [innerSL_apply_apply, zero_apply] at heval
  exact inner_self_eq_zero.1 heval

/-- **Slater Strong Duality and Saddle-Point Optimality**: under continuous convex constraints
$h_i$ and Slater's condition $\exists \hat{x},\, \forall i,\, h_i(\hat{x}) < 0$, if $x^*$ is the
optimal Euclidean projection onto `constraintSet h`, there exists an optimal dual multiplier
$\lambda^* \in \mathrm{dualCone}\ m$ attaining strong duality $d(\lambda^*) = \|x^* - x_0\|^2$,
satisfying the explicit Slater multiplier bound for every Slater point, complementary slackness,
and `primalMinimizer x0 h lamStar = xStar`. -/
theorem strong_duality_of_slater {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hh_cont : ∀ i, Continuous (h i)) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hSlater : ∃ xHat, ∀ i, h i xHat < 0) (hxStar_mem : xStar ∈ constraintSet h)
    (hxStar_min : IsMinOn (fun x ↦ ‖x - x0‖ ^ 2) (constraintSet h) xStar) :
    ∃ lamStar ∈ dualCone m,
      IsMaxOn (dualObj x0 h) (dualCone m) lamStar ∧
      dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2 ∧
      (∀ xHat, (∀ i, h i xHat < 0) → ∀ i, lamStar i ≤ ‖xHat - x0‖ ^ 2 / (-h i xHat)) ∧
      (∀ i, lamStar i * h i xStar = 0) ∧
      primalMinimizer x0 h lamStar = xStar := by
  let S : Set (ℝ × (Fin m → ℝ)) :=
    {p | ∃ x : EuclideanSpace ℝ (Fin n), ‖x - x0‖ ^ 2 < p.1 ∧ ∀ i, h i x < p.2 i}
  have hS_open : IsOpen S := by
    have heq : S = ⋃ x : EuclideanSpace ℝ (Fin n),
        Set.Ioi (‖x - x0‖ ^ 2) ×ˢ Set.pi Set.univ (fun i ↦ Set.Ioi (h i x)) := by
      ext ⟨t, u⟩; simp [S]
    rw [heq]
    exact isOpen_iUnion fun x ↦ isOpen_Ioi.prod (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi)
  have hnorm_conv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x0‖ ^ 2) :=
    strongConvexOn_zero.1 ((strongConvexOn_norm_sub_sq x0).mono zero_le_two)
  have hS_conv : Convex ℝ S := by
    rintro ⟨t1, u1⟩ ⟨x1, ht1, hu1⟩ ⟨t2, u2⟩ ⟨x2, ht2, hu2⟩ a b ha hb hab
    refine ⟨a • x1 + b • x2, ?_, fun i ↦ ?_⟩
    · have hle := hnorm_conv.2 (mem_univ x1) (mem_univ x2) ha hb hab
      simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at hle ⊢
      rcases ha.eq_or_lt with rfl | hapos
      · obtain rfl : b = 1 := by linarith
        simpa using ht2
      · nlinarith [mul_lt_mul_of_pos_left ht1 hapos, mul_le_mul_of_nonneg_left ht2.le hb]
    · have hle := (hh_conv i).2 (mem_univ x1) (mem_univ x2) ha hb hab
      simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply] at hle ⊢
      rcases ha.eq_or_lt with rfl | hapos
      · obtain rfl : b = 1 := by linarith
        simpa using hu2 i
      · nlinarith [mul_lt_mul_of_pos_left (hu1 i) hapos, mul_le_mul_of_nonneg_left (hu2 i).le hb]
  have hp_not_mem : (‖xStar - x0‖ ^ 2, (0 : Fin m → ℝ)) ∉ S := by
    rintro ⟨x, hlt, hu⟩; dsimp only at hlt hu
    have hmin : ‖xStar - x0‖ ^ 2 ≤ ‖x - x0‖ ^ 2 := hxStar_min (fun i ↦ (hu i).le)
    linarith
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hS_conv hS_open hp_not_mem
  let μ : ℝ := f (1, 0)
  let ν : Fin m → ℝ := fun i ↦ f (0, Pi.single i 1)
  have hf_apply : ∀ (t : ℝ) (u : Fin m → ℝ), f (t, u) = μ * t + ∑ i, ν i * u i := by
    intro t u
    let e : Fin m → ℝ × (Fin m → ℝ) := fun i ↦ (0, Pi.single i 1)
    have hdecomp : (t, u) = t • ((1 : ℝ), (0 : Fin m → ℝ)) + ∑ i : Fin m, u i • e i := by
      ext <;> simp [e, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    rw [hdecomp, map_add, map_smul, map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm (u _), μ, ν, e]; ring
  obtain ⟨xHat0, hxHat0⟩ := hSlater
  have htStar_le_hat : ‖xStar - x0‖ ^ 2 ≤ ‖xHat0 - x0‖ ^ 2 := hxStar_min (fun i ↦ (hxHat0 i).le)
  have hμ_pos : 0 < μ := by
    have hlt := hf _ (⟨xHat0, by linarith, hxHat0⟩ : (‖xHat0 - x0‖ ^ 2 + 1, 0) ∈ S)
    rw [hf_apply, hf_apply] at hlt
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hlt; nlinarith
  have hν_nonneg : ∀ j : Fin m, 0 ≤ ν j := by
    intro j; by_contra! hneg
    let M : ℝ := (μ * (‖xHat0 - x0‖ ^ 2 + 1 - ‖xStar - x0‖ ^ 2) + 1) / (-ν j)
    have hM_pos : 0 < M := div_pos (by nlinarith) (neg_pos.2 hneg)
    let uM : Fin m → ℝ := Pi.single j M
    have hmem : (‖xHat0 - x0‖ ^ 2 + 1, uM) ∈ S := ⟨xHat0, by linarith, fun i ↦ (hxHat0 i).trans_le
      (by by_cases hij : i = j <;> simp [uM, hij, hM_pos.le])⟩
    have hlt := hf _ hmem; rw [hf_apply, hf_apply] at hlt
    have hsum : (∑ i : Fin m, ν i * uM i) = ν j * M := by
      rw [Finset.sum_eq_single j]
      · simp [uM]
      · intro i _ hij; simp [uM, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hval : ν j * M = -(μ * (‖xHat0 - x0‖ ^ 2 + 1 - ‖xStar - x0‖ ^ 2) + 1) := by
      dsimp only [M]; have hne : ν j ≠ 0 := hneg.ne; field_simp
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hsum, hval] at hlt
    linarith
  let lamStar : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ ν i / μ)
  have hlamStar : lamStar ∈ dualCone m := fun i ↦ div_nonneg (hν_nonneg i) hμ_pos.le
  have hlag_ge : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖xStar - x0‖ ^ 2 ≤ lagrangian x0 h x lamStar := by
    intro x; by_contra! hlt_lag
    have hden_pos : 0 < 1 + ∑ i, lamStar i := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hlamStar i]
    set δ : ℝ := (‖xStar - x0‖ ^ 2 - lagrangian x0 h x lamStar) / (2 * (1 + ∑ i, lamStar i))
    have hδ_pos : 0 < δ := div_pos (sub_pos.2 hlt_lag) (by positivity)
    have hsep := hf _ (⟨x, by linarith, fun i ↦ by linarith⟩ :
      (‖x - x0‖ ^ 2 + δ, fun i ↦ h i x + δ) ∈ S)
    rw [hf_apply, hf_apply] at hsep
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hsep
    have hdiv : ‖xStar - x0‖ ^ 2 < lagrangian x0 h x lamStar + δ * (1 + ∑ i, lamStar i) := by
      have hν_eq : ∀ i, ν i = μ * lamStar i := fun i ↦ (mul_div_cancel₀ (ν i) hμ_pos.ne').symm
      have hrhs : μ * (‖x - x0‖ ^ 2 + δ) + ∑ i, ν i * (h i x + δ) =
          μ * (lagrangian x0 h x lamStar + δ * (1 + ∑ i, lamStar i)) := by
        rw [lagrangian_eq_add_sum]
        have hsum_eq : (∑ i, ν i * (h i x + δ)) =
            ∑ i, (μ * (lamStar i * h i x) + μ * (δ * lamStar i)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hν_eq i]; ring
        rw [hsum_eq, Finset.sum_add_distrib]; simp only [← Finset.mul_sum]; ring
      rw [hrhs] at hsep; exact lt_of_mul_lt_mul_left hsep hμ_pos.le
    have hδ_mul : δ * (1 + ∑ i, lamStar i) =
        (‖xStar - x0‖ ^ 2 - lagrangian x0 h x lamStar) / 2 := by
      dsimp only [δ]; have hne : 1 + ∑ i, lamStar i ≠ 0 := hden_pos.ne'; field_simp
    linarith
  have hd_ge : ‖xStar - x0‖ ^ 2 ≤ dualObj x0 h lamStar := by
    rw [dualObj_def]; refine le_csInf (univ_nonempty.image _) ?_; rintro _ ⟨x, -, rfl⟩
    exact hlag_ge x
  have hstrong : dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2 :=
    le_antisymm (dualObj_le_norm_sub_sq_of_mem_constraintSet x0 hh_cont hh_conv hxStar_mem hlamStar)
      hd_ge
  have hmax : IsMaxOn (dualObj x0 h) (dualCone m) lamStar := fun lam hlam ↦ by
    change dualObj x0 h lam ≤ dualObj x0 h lamStar; rw [hstrong]
    exact dualObj_le_norm_sub_sq_of_mem_constraintSet x0 hh_cont hh_conv hxStar_mem hlam
  exact ⟨lamStar, hlamStar, hmax, hstrong,
    fun xHat hxHat i ↦ dualMultiplier_le_of_slater x0 hh_cont hh_conv hxHat hlamStar
      (by rw [hstrong]; positivity) i,
    complementary_slackness_of_strong_duality x0 hh_cont hh_conv hxStar_mem hlamStar hstrong,
    primalMinimizer_eq_of_strong_duality x0 hh_cont hh_conv hxStar_mem hlamStar hstrong⟩

/-- Combined Slater strong-duality and KKT theorem: under continuous convex constraints $h_i$ and
Slater's condition $\exists \hat{x},\, \forall i,\, h_i(\hat{x}) < 0$, there exists a unique exact
projection $x^* \in \mathcal{K}$ and an optimal dual multiplier $\lambda^* \in \mathrm{dualCone}\ m$
satisfying strong duality, the explicit Slater multiplier bound, complementary slackness,
$x^*_{\lambda^*} = x^*$, and KKT stationarity when each $h_i$ is Fréchet-differentiable at $x^*$. -/
theorem exists_dualMaximizer_kkt_of_slater {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xHat : EuclideanSpace ℝ (Fin n)} (hh_cont : ∀ i, Continuous (h i))
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i)) (hSlater : ∀ i, h i xHat < 0)
    (hh_deriv : ∀ x i, HasFDerivAt (h i) (innerSL ℝ (gradH i x)) x) :
    ∃ xStar ∈ constraintSet h, IsMinOn (fun x ↦ ‖x - x0‖ ^ 2) (constraintSet h) xStar ∧
      ∃ lamStar ∈ dualCone m, IsMaxOn (dualObj x0 h) (dualCone m) lamStar ∧
        dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2 ∧
        (∀ i, lamStar i ≤ ‖xHat - x0‖ ^ 2 / (-h i xHat)) ∧
        (∀ i, lamStar i * h i xStar = 0) ∧ primalMinimizer x0 h lamStar = xStar ∧
        (2 : ℝ) • (xStar - x0) + ∑ i, lamStar i • gradH i xStar = 0 := by
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_min⟩, _⟩ :=
    existsUnique_primalProjection x0 ⟨xHat, fun i ↦ (hSlater i).le⟩
      (isClosed_constraintSet hh_cont) (convex_constraintSet hh_conv)
  obtain ⟨lamStar, hlam, hmax, hstrong, hbound, hcs, hprim⟩ :=
    strong_duality_of_slater x0 hh_cont hh_conv ⟨xHat, hSlater⟩ hxStar_mem hxStar_min
  exact ⟨xStar, hxStar_mem, hxStar_min, lamStar, hlam, hmax, hstrong, hbound xHat hSlater, hcs,
    hprim, kkt_stationarity_of_strong_duality x0 hh_cont hh_conv hxStar_mem hlam hstrong
      (hh_deriv xStar)⟩

/-! ### 4. Multiplier Bounds in Two Special Cases and Doubling-Trick Runtime Sum -/

/-- Single-constraint KKT multiplier bound: if $0 \le \lambda^*$, $\lambda^* h(x^*) = 0$,
$2(x^* - x_0) + \lambda^* \nabla h(x^*) = 0$, $h(x^*) \le 0$, $\|x^* - x_0\| \le B$, $0 < Q$, and
$\|\nabla h(x)\| \ge Q$ whenever $h(x) = 0$, then $\lambda^* \le 2 B / Q$. -/
theorem single_constraint_kkt_multiplier_le {n : ℕ} {x0 xStar : EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {lamStar B Q : ℝ}
    (hlam : 0 ≤ lamStar) (hcs : lamStar * h xStar = 0)
    (hkkt : (2 : ℝ) • (xStar - x0) + lamStar • gradH xStar = 0) (hfeas : h xStar ≤ 0)
    (hB : ‖xStar - x0‖ ≤ B) (hQ : 0 < Q) (hbdry : ∀ x, h x = 0 → Q ≤ ‖gradH x‖) :
    lamStar ≤ 2 * B / Q := by
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans hB
  rcases lt_or_eq_of_le hfeas with hlt | heq
  · rw [(mul_eq_zero.1 hcs).resolve_right hlt.ne]; positivity
  · have hn := congrArg norm (eq_neg_of_add_eq_zero_right hkkt)
    have hnorm_eq : lamStar * ‖gradH xStar‖ = 2 * ‖xStar - x0‖ := by
      simpa [norm_smul, Real.norm_of_nonneg hlam] using hn
    rw [le_div_iff₀ hQ]
    exact (mul_le_mul_of_nonneg_left (hbdry xStar heq) hlam).trans
      (hnorm_eq.trans_le (mul_le_mul_of_nonneg_left hB zero_le_two))

/-- End-to-end single-constraint dual multiplier bound on `dualObj` under Slater's condition,
distance bound $\min_{x : h(x) \le 0} \|x - x_0\| \le B$, and boundary gradient lower bound $Q$. -/
theorem single_constraint_dual_bound {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradH : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {B Q : ℝ}
    (hh_cont : Continuous h) (hh_conv : ConvexOn ℝ Set.univ h) (hSlater : ∃ xHat, h xHat < 0)
    (hh_deriv : ∀ x, HasFDerivAt h (innerSL ℝ (gradH x)) x)
    (hB : ∃ x, h x ≤ 0 ∧ ‖x - x0‖ ≤ B) (hQ : 0 < Q) (hbdry : ∀ x, h x = 0 → Q ≤ ‖gradH x‖) :
    ∃ lamStar ∈ dualCone 1,
      IsMaxOn (dualObj x0 (fun _ : Fin 1 ↦ h)) (dualCone 1) lamStar ∧ lamStar 0 ≤ 2 * B / Q := by
  obtain ⟨xHat, hxHat⟩ := hSlater; obtain ⟨xFeas, hxFeas, hxFeasB⟩ := hB
  obtain ⟨xStar, hxStar_mem, hxStar_min, lamStar, hlam, hmax, _, _, hcs, _, hkkt⟩ :=
    exists_dualMaximizer_kkt_of_slater (h := fun _ : Fin 1 ↦ h) (gradH := fun _ ↦ gradH) x0
      (fun _ ↦ hh_cont) (fun _ ↦ hh_conv) (fun _ ↦ hxHat) (fun x _ ↦ hh_deriv x)
  have hxStar_B : ‖xStar - x0‖ ≤ B :=
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hxStar_min fun _ ↦ hxFeas)).trans hxFeasB
  have hkkt1 : (2 : ℝ) • (xStar - x0) + lamStar 0 • gradH xStar = 0 := by
    simpa [Fin.sum_univ_one] using hkkt
  exact ⟨lamStar, hlam, hmax,
    single_constraint_kkt_multiplier_le (hlam 0) (hcs 0) hkkt1 (hxStar_mem 0) hxStar_B hQ hbdry⟩

/-- Multiple quadratic constraints KKT multiplier bound: for
$h_i(x) = \langle x, A_i x \rangle - c_i$ with $0 < c_i$, complementary slackness
$\lambda^*_i (\langle x^*, A_i x^* \rangle - c_i) = 0$, and KKT stationarity
$2(x^* - x_0) + \sum_i \lambda^*_i (2 A_i x^*) = 0$, if $\|x^* - x_0\| \le B$ and
$\|x^*\| \le X^*$, then $\lambda^*_i \le B X^* / c_i$ for every $i$. -/
theorem quadConstraint_kkt_multiplier_le {n m : ℕ} {x0 xStar : EuclideanSpace ℝ (Fin n)}
    {A : Fin m → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {c : Fin m → ℝ} {lamStar : EuclideanSpace ℝ (Fin m)} {B Xstar : ℝ}
    (hlam : dualNonneg lamStar) (hc : ∀ j, 0 < c j)
    (hcs : ∀ j, lamStar j * (⟪xStar, A j xStar⟫_ℝ - c j) = 0)
    (hkkt : (2 : ℝ) • (xStar - x0) + ∑ j, lamStar j • ((2 : ℝ) • A j xStar) = 0)
    (hB : ‖xStar - x0‖ ≤ B) (hX : ‖xStar‖ ≤ Xstar) (i : Fin m) :
    lamStar i ≤ B * Xstar / c i := by
  rw [le_div_iff₀ (hc i)]
  have hsum_eq : ∑ j, lamStar j • A j xStar = x0 - xStar := by
    have h2 : (2 : ℝ) • ((xStar - x0) + ∑ j, lamStar j • A j xStar) = 0 := by
      rw [smul_add, Finset.smul_sum]
      have hcomm : (∑ j, (2 : ℝ) • (lamStar j • A j xStar)) =
          ∑ j, lamStar j • ((2 : ℝ) • A j xStar) :=
        Finset.sum_congr rfl fun j _ ↦ smul_comm (2 : ℝ) (lamStar j) (A j xStar)
      rwa [hcomm]
    calc
      ∑ j, lamStar j • A j xStar = -(xStar - x0) :=
        eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
      _ = x0 - xStar := by abel
  have hinner : ∑ j, lamStar j * c j = ⟪x0 - xStar, xStar⟫_ℝ := by
    calc
      ∑ j, lamStar j * c j = ∑ j, lamStar j * ⟪xStar, A j xStar⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ by linarith [hcs j]
      _ = ⟪xStar, ∑ j, lamStar j • A j xStar⟫_ℝ := by simp [inner_sum, real_inner_smul_right]
      _ = ⟪x0 - xStar, xStar⟫_ℝ := by rw [hsum_eq, real_inner_comm]
  have hsingle : lamStar i * c i ≤ ∑ j, lamStar j * c j :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (hlam j) (hc j).le) (Finset.mem_univ i)
  have hcs_norm : ⟪x0 - xStar, xStar⟫_ℝ ≤ B * Xstar := by
    have hn := real_inner_le_norm (x0 - xStar) xStar
    rw [norm_sub_rev] at hn
    exact hn.trans (mul_le_mul hB hX (norm_nonneg _) ((norm_nonneg _).trans hB))
  exact (hsingle.trans_eq hinner).trans hcs_norm

/-- Uniform maximum bound $R = \max_j (B X^* / c_j)$ for quadratic constraints when $0 < m$. -/
theorem quadConstraint_kkt_multiplier_le_sup {n m : ℕ} (hm : 0 < m)
    {x0 xStar : EuclideanSpace ℝ (Fin n)}
    {A : Fin m → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {c : Fin m → ℝ}
    {lamStar : EuclideanSpace ℝ (Fin m)} {B Xstar : ℝ} (hlam : dualNonneg lamStar)
    (hc : ∀ j, 0 < c j) (hcs : ∀ j, lamStar j * (⟪xStar, A j xStar⟫_ℝ - c j) = 0)
    (hkkt : (2 : ℝ) • (xStar - x0) + ∑ j, lamStar j • ((2 : ℝ) • A j xStar) = 0)
    (hB : ‖xStar - x0‖ ≤ B) (hX : ‖xStar‖ ≤ Xstar) (i : Fin m) :
    lamStar i ≤ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ B * Xstar / c j) :=
  (quadConstraint_kkt_multiplier_le hlam hc hcs hkkt hB hX i).trans
    (Finset.le_sup' (fun j ↦ B * Xstar / c j) (Finset.mem_univ i))

/-- End-to-end witness for symmetric positive-semidefinite quadratic constraints
$h_i(x) = \langle x, A_i x \rangle - c_i$ with $c_i > 0$: each $h_i$ is $(2\|A_i\|)$-smooth and
convex, Slater's condition holds at $0$, and there exist the unique projection $x^*$ and optimal
dual multiplier $\lambda^* \in \mathrm{dualCone}\ m$ satisfying strong duality and
$\lambda^*_i \le \|x_0\| \|x^*\| / c_i$. -/
theorem quadConstraint_exists_kkt_bound {n m : ℕ} (x0 : EuclideanSpace ℝ (Fin n))
    {A : Fin m → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {c : Fin m → ℝ}
    (hA_symm : ∀ i x y, ⟪A i x, y⟫_ℝ = ⟪x, A i y⟫_ℝ)
    (hA_psd : ∀ i x, 0 ≤ ⟪x, A i x⟫_ℝ) (hc : ∀ i, 0 < c i) :
    let h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ ⟪x, A i x⟫_ℝ - c i
    (∀ i, TauCeti.HasLipschitzGrad (2 * ‖A i‖) (h i) (fun x ↦ (2 : ℝ) • A i x)) ∧
    (∀ i, ConvexOn ℝ Set.univ (h i)) ∧
    ∃ xStar ∈ constraintSet h,
      IsMinOn (fun x ↦ ‖x - x0‖ ^ 2) (constraintSet h) xStar ∧
      ∃ lamStar ∈ dualCone m,
        IsMaxOn (dualObj x0 h) (dualCone m) lamStar ∧
        dualObj x0 h lamStar = ‖xStar - x0‖ ^ 2 ∧
        ∀ i, lamStar i ≤ ‖x0‖ * ‖xStar‖ / c i := by
  intro h
  have hh_deriv : ∀ i x, HasFDerivAt (h i) (innerSL ℝ ((2 : ℝ) • A i x)) x := by
    intro i x
    have hquad := ((hasFDerivAt_id x).inner ℝ (A i).hasFDerivAt).sub_const (c i)
    refine hquad.congr_fderiv ?_
    ext v
    simp only [innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real]
    change ⟪x, A i v⟫_ℝ + ⟪v, A i x⟫_ℝ = 2 * ⟪A i x, v⟫_ℝ
    rw [← hA_symm i x v, real_inner_comm v (A i x)]
    ring
  have hh_smooth : ∀ i, TauCeti.HasLipschitzGrad (2 * ‖A i‖) (h i) (fun x ↦ (2 : ℝ) • A i x) := by
    intro i
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by positivity, hh_deriv i, fun x y ↦ ?_⟩
    rw [← smul_sub, norm_smul, Real.norm_ofNat, ← map_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((A i).le_opNorm (x - y)) zero_le_two
  have hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i) := by
    intro i
    rw [← strongConvexOn_zero, strongConvexOn_univ_iff_first_order (hh_deriv i)]
    intro x y
    simp only [h, zero_div, zero_mul, add_zero]
    have hpsd : 0 ≤ ⟪y - x, A i (y - x)⟫_ℝ := hA_psd i (y - x)
    have hexp : ⟪y - x, A i (y - x)⟫_ℝ =
        ⟪y, A i y⟫_ℝ - ⟪x, A i x⟫_ℝ - ⟪(2 : ℝ) • A i x, y - x⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
        RCLike.conj_to_real, inner_sub_right, ← hA_symm i x y, real_inner_comm y (A i x),
        real_inner_comm (A i x) x]
      ring
    linarith
  have hSlater0 : ∀ i, h i 0 < 0 := fun i ↦ by dsimp only [h]; simp [hc i]
  obtain ⟨xStar, hxStar_mem, hxStar_min, lamStar, hlam, hmax, hstrong, _, hcs, _, hkkt⟩ :=
    exists_dualMaximizer_kkt_of_slater (h := h) (gradH := fun i x ↦ (2 : ℝ) • A i x) x0
      (fun i ↦ (hh_smooth i).continuous) hh_conv hSlater0 (fun x i ↦ hh_deriv i x)
  have hxStar_B : ‖xStar - x0‖ ≤ ‖x0‖ := by
    have hsq : ‖xStar - x0‖ ^ 2 ≤ ‖(0 : EuclideanSpace ℝ (Fin n)) - x0‖ ^ 2 :=
      hxStar_min fun i ↦ (hSlater0 i).le
    rw [zero_sub, norm_neg] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  exact ⟨hh_smooth, hh_conv, xStar, hxStar_mem, hxStar_min, lamStar, hlam, hmax, hstrong,
    fun i ↦ quadConstraint_kkt_multiplier_le hlam hc hcs hkkt hxStar_B le_rfl i⟩

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) : ∀ k : ℕ, Real.sqrt (x ^ k) = (Real.sqrt x) ^ k
  | 0 => by simp
  | k + 1 => by rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), sqrt_pow_eq hx k, pow_succ]

private lemma sum_sqrt_two_pow_le (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (Real.sqrt 2) ^ k) ≤
      Real.sqrt 2 / (Real.sqrt 2 - 1) * (Real.sqrt 2) ^ K := by
  have hgt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hgt), geom_sum_mul (Real.sqrt 2) (K + 1),
    pow_succ']
  linarith

/-- Equivalence of the two standard closed-form expressions for the doubling-trick geometric-series
factor: $1 / (1 - 1 / \sqrt{2}) = \sqrt{2} / (\sqrt{2} - 1)$. -/
theorem doubling_const_eq :
    1 / (1 - 1 / Real.sqrt 2) = Real.sqrt 2 / (Real.sqrt 2 - 1) := by
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

/-- Doubling-trick cumulative runtime bound (`R_0 = 1`): summing $\sqrt{2^k} \log(2^k)$ over
$k \in \{0, \dots, K\}$ increases the final $k = K$ cost by at most $\sqrt{2} / (\sqrt{2} - 1)$. -/
theorem doubling_sum_sqrt_mul_log_le (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), Real.sqrt ((2 : ℝ) ^ k) * Real.log ((2 : ℝ) ^ k)) ≤
      (Real.sqrt 2 / (Real.sqrt 2 - 1)) * (Real.sqrt ((2 : ℝ) ^ K) * Real.log ((2 : ℝ) ^ K)) := by
  have hlogK_nn : 0 ≤ Real.log ((2 : ℝ) ^ K) := Real.log_nonneg (one_le_pow₀ one_le_two)
  have hstep : (∑ k ∈ Finset.range (K + 1), Real.sqrt ((2 : ℝ) ^ k) * Real.log ((2 : ℝ) ^ k)) ≤
      (∑ k ∈ Finset.range (K + 1), (Real.sqrt 2) ^ k) * Real.log ((2 : ℝ) ^ K) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkK : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [sqrt_pow_eq zero_le_two k]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (pow_le_pow_right₀ one_le_two hkK)) (by positivity)
  refine hstep.trans ((mul_le_mul_of_nonneg_right (sum_sqrt_two_pow_le K) hlogK_nn).trans_eq ?_)
  rw [sqrt_pow_eq zero_le_two K]; ring

/-- Scaled doubling-trick cumulative runtime bound: for any initial radius $R_0 \ge 1 / 2$ (in
particular $R_0 = 1$), summing $\sqrt{R_0 2^k} \log(2 R_0 2^k)$ over $k \in \{0, \dots, K\}$ is
at most $\frac{\sqrt{2}}{\sqrt{2} - 1}$ times the final $k = K$ term. -/
theorem doubling_sum_sqrt_mul_log_scaled_le {R0 : ℝ} (hR0 : 1 / 2 ≤ R0) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), Real.sqrt (R0 * (2 : ℝ) ^ k) * Real.log (2 * R0 * (2 : ℝ) ^ k)) ≤
      (Real.sqrt 2 / (Real.sqrt 2 - 1)) *
        (Real.sqrt (R0 * (2 : ℝ) ^ K) * Real.log (2 * R0 * (2 : ℝ) ^ K)) := by
  have hR0_nn : 0 ≤ R0 := by linarith
  have hlogK_nn : 0 ≤ Real.log (2 * R0 * (2 : ℝ) ^ K) :=
    Real.log_nonneg (by nlinarith [one_le_pow₀ (a := (2 : ℝ)) (n := K) one_le_two])
  have hstep : (∑ k ∈ Finset.range (K + 1),
        Real.sqrt (R0 * (2 : ℝ) ^ k) * Real.log (2 * R0 * (2 : ℝ) ^ k)) ≤
      Real.sqrt R0 * (∑ k ∈ Finset.range (K + 1), (Real.sqrt 2) ^ k) *
        Real.log (2 * R0 * (2 : ℝ) ^ K) := by
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkK : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [Real.sqrt_mul hR0_nn, sqrt_pow_eq zero_le_two k]
    have hle_arg : 2 * R0 * (2 : ℝ) ^ k ≤ 2 * R0 * (2 : ℝ) ^ K :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hkK) (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hle_arg) (by positivity)
  refine hstep.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_sqrt_two_pow_le K) (Real.sqrt_nonneg R0)) hlogK_nn).trans_eq ?_)
  rw [Real.sqrt_mul hR0_nn, sqrt_pow_eq zero_le_two K]; ring

/-! ### 5. Fixed-$t$ Kernel Discriminant Analysis QCQP Reduction -/

/-- Completing-the-square identity for the kernel discriminant QCQP objective at fixed $t$:
$-\frac{1}{4}\|\beta\|^2 + \langle \beta, a \rangle - \frac{\lambda}{4} t =
-\frac{1}{4}\|\beta - 2a\|^2 + \|a\|^2 - \frac{\lambda}{4} t$. -/
theorem kernelDiscriminant_obj_eq {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (lam t : ℝ)
    (β : EuclideanSpace ℝ (Fin n)) :
    -1 / 4 * ‖β‖ ^ 2 + ⟪β, a⟫_ℝ - lam / 4 * t =
      -1 / 4 * ‖β - (2 : ℝ) • a‖ ^ 2 + ‖a‖ ^ 2 - lam / 4 * t := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_ofNat]; ring

/-- Equivalence between maximizing the kernel discriminant QCQP objective at fixed $t$ and
minimizing the squared Euclidean distance $\|\beta - 2a\|^2$ over the quadratic constraint set
$\{\beta \in \mathbb{R}^n \mid \forall i,\, \frac{1}{r_i}\langle \beta, \tilde{G}_i \beta \rangle
\le t\}$. -/
theorem kernelDiscriminant_isMaxOn_iff_isMinOn {n p : ℕ} (a : EuclideanSpace ℝ (Fin n)) (lam t : ℝ)
    (r : Fin p → ℝ) (Gtil : Fin p → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (βStar : EuclideanSpace ℝ (Fin n)) :
    IsMaxOn (fun β ↦ -1 / 4 * ‖β‖ ^ 2 + ⟪β, a⟫_ℝ - lam / 4 * t)
      {β : EuclideanSpace ℝ (Fin n) | ∀ i : Fin p, 1 / r i * ⟪β, Gtil i β⟫_ℝ ≤ t} βStar ↔
    IsMinOn (fun β ↦ ‖β - (2 : ℝ) • a‖ ^ 2)
      {β : EuclideanSpace ℝ (Fin n) | ∀ i : Fin p, 1 / r i * ⟪β, Gtil i β⟫_ℝ ≤ t} βStar := by
  simp only [IsMaxOn, IsMinOn, IsMaxFilter, IsMinFilter, eventually_principal]
  refine forall₂_congr fun β _ ↦ ?_
  rw [kernelDiscriminant_obj_eq a lam t β, kernelDiscriminant_obj_eq a lam t βStar]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2109_09835

end
