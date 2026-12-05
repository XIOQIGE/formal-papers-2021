module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kwok Pui Choi, Enzio Hai Hong Kam,
Tze Leung Lai, Xin T. Tong, and Weng Kee Wong, "Exploration Enhancement of Nature-Inspired
Swarm-based Optimization Algorithms", arXiv:2103.11113 (v1), https://arxiv.org/abs/2103.11113.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Optimization Duality, Coercive Regularization, and Benchmark Test Functions

This module formalizes the compact-domain minimization-maximization duality, coercive $L_1$ and
quadratic $L_2$ regularization ball-localization bounds (Section II), and canonical unimodal and
multi-modal benchmark test functions from Appendix A (Table S1) of Choi, Kam, Lai, Tong, and Wong,
*Exploration Enhancement of Nature-Inspired Swarm-based Optimization Algorithms*
(arXiv:2103.11113v1).

## Main declarations

- `Papers.arxiv_2103_11113.sInf_image_eq_neg_sSup_image_neg`: compact minimization-maximization
  duality
  $\inf_{x \in D} f(x) = -\sup_{x \in D} (-f(x))$ for continuous objectives on nonempty compact
  subsets of `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2103_11113.l1Norm`, `Papers.arxiv_2103_11113.closedL1Ball`,
  `Papers.arxiv_2103_11113.isCompact_closedL1Ball`,
  `Papers.arxiv_2103_11113.convex_closedL1Ball`,
  `Papers.arxiv_2103_11113.l1RegularizedObj`, `Papers.arxiv_2103_11113.l2RegularizedObj`,
  `Papers.arxiv_2103_11113.mem_closedL1Ball_of_isMinOn_l1RegularizedObj`,
  `Papers.arxiv_2103_11113.mem_closedBall_of_isMinOn_l2RegularizedObj`: Euclidean-comparison,
  compactness,
  and convexity of the closed $\ell^1$ ball, together with compact ball localization for global
  minimizers of $f(x) + \rho \|x\|_1$ (radius $f(0)/\rho$) and $f(x) + \rho \|x\|_2^2$ (Euclidean
  radius $\sqrt{f(0)/\rho}$).
- `Papers.arxiv_2103_11113.hypercubeBox`, `Papers.arxiv_2103_11113.isCompact_hypercubeBox`,
  `Papers.arxiv_2103_11113.convex_hypercubeBox`,
  `Papers.arxiv_2103_11113.zero_mem_interior_hypercubeBox`:
  compactness, convexity, and interiority of $[-r, r]^d$ in `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2103_11113.sphereFun`, `Papers.arxiv_2103_11113.sumsquareFun`,
  `Papers.arxiv_2103_11113.rastriginFun`,
  `Papers.arxiv_2103_11113.ackleyFun`: the Sphere (F27), Sumsquare (F28), Rastrigin (F16), and
  Ackley (F1)
  benchmark test functions, their continuity, unique global minimum $0$ at the origin, interior
  global minimum attainment on $[-r, r]^d$ (`0 < r`), and strict suboptimal interior local minima
  for Rastrigin (`Papers.arxiv_2103_11113.exists_strict_suboptimal_localMin_rastriginFun`).

## Source correspondence

- Section II (`TCYB-mA-arxiv.tex`, lines 586–589): minimization-maximization identity
  `sInf_image_eq_neg_sSup_image_neg` and coercive $L_1$ / $L_2$ regularization localization
  `l1RegularizedObj_lt_of_notMem_closedL1Ball`, `mem_closedL1Ball_of_isMinOn_l1RegularizedObj`,
  `l2RegularizedObj_lt_of_notMem_closedBall`, `mem_closedBall_of_isMinOn_l2RegularizedObj`.
- Appendix A, Table S1 (`TCYB-mA-arxiv.tex`, ``, lines 1399–1467): Ackley F1
  (`ackleyFun`, line 1400), Rastrigin F16 (`rastriginFun`, line 1434), Sphere F27 (`sphereFun`,
  line 1459), and Sumsquare F28 (`sumsquareFun`, line 1461).

## Formalization Notes

- Section II (`TCYB-mA-arxiv.tex`, line 588, `arXiv:2103.11113v1`): the introductory remark states
  both $F(\mathbf{x}) = f(\mathbf{x}) + \rho \|\mathbf{x}\|_1$ and
  $F(\mathbf{x}) = f(\mathbf{x}) + \rho \|\mathbf{x}\|_2^2$ over the closed $L_1$-ball or $L_2$-ball
  of radius $f(\mathbf{0})/\rho$. For quadratic $L_2$ regularization $\rho \|\mathbf{x}\|_2^2$, the
  coercivity threshold $\rho \|\mathbf{x}\|_2^2 > f(\mathbf{0})$ corresponds to Euclidean radius
  $\sqrt{f(\mathbf{0})/\rho}$ (`l2RegularizedObj_lt_of_notMem_closedBall`,
  `mem_closedBall_of_isMinOn_l2RegularizedObj`); when $0 < f(\mathbf{0})/\rho < 1$, a global
  minimizer can lie strictly outside the unrooted ball of radius $f(\mathbf{0})/\rho$ while lying
  inside the ball of radius $\sqrt{f(\mathbf{0})/\rho}$
  (`exists_isMinOn_l2RegularizedObj_notMem_unrooted_closedBall`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_11113

/-! ### Section II: Minimization-maximization duality and coercive regularization -/

section DualityAndRegularization

/-- On any nonempty compact domain `D ⊆ EuclideanSpace ℝ (Fin d)`, the minimum of a continuous
objective `f` equals minus the maximum of `-f`. -/
theorem sInf_image_eq_neg_sSup_image_neg {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) (hne : D.Nonempty) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f D) :
    sInf (f '' D) = -sSup ((fun x ↦ -f x) '' D) := by
  obtain ⟨x₀, hx₀, hmin⟩ := hD.exists_isMinOn hne hf
  have hInf : sInf (f '' D) = f x₀ := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨f x₀, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩ ⟨x₀, hx₀, rfl⟩
    · exact le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmin hx)
  have hSup : sSup ((fun x ↦ -f x) '' D) = -f x₀ := by
    refine le_antisymm ?_ ?_
    · exact csSup_le ⟨-f x₀, x₀, hx₀, rfl⟩
        (by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hmin hx))
    · exact le_csSup ⟨-f x₀, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hmin hx)⟩
        ⟨x₀, hx₀, rfl⟩
  rw [hInf, hSup, neg_neg]

/-- Coordinate $\ell^1$ norm $\sum_{j=0}^{d-1} |x_j|$ on `EuclideanSpace ℝ (Fin d)`. -/
def l1Norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, |x j|

/-- Closed $\ell^1$ ball $\{x \in \mathbb{R}^d : \|x\|_1 \le r\}$ centered at the origin in
`EuclideanSpace ℝ (Fin d)`. -/
def closedL1Ball (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | l1Norm x ≤ r}

theorem l1Norm_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    l1Norm x = ∑ j : Fin d, |x j| := by
  rfl

theorem closedL1Ball_def (d : ℕ) (r : ℝ) :
    closedL1Ball d r = {x : EuclideanSpace ℝ (Fin d) | l1Norm x ≤ r} := by
  rfl

@[simp, grind =]
theorem mem_closedL1Ball_iff {d : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedL1Ball d r ↔ l1Norm x ≤ r :=
  Iff.rfl

/-- `l1Norm` is nonnegative everywhere. -/
theorem l1Norm_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ l1Norm x :=
  Finset.sum_nonneg fun j _ ↦ abs_nonneg (x j)

@[simp, grind =]
theorem l1Norm_zero (d : ℕ) :
    l1Norm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [l1Norm]

@[simp, grind =]
theorem l1Norm_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    l1Norm (-x) = l1Norm x := by
  simp [l1Norm]

/-- `l1Norm` satisfies the triangle inequality. -/
theorem l1Norm_add_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ abs_add_le (x j) (y j)

/-- `l1Norm` is absolutely homogeneous under scalar multiplication. -/
theorem l1Norm_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    l1Norm (c • x) = |c| * l1Norm x := by
  simp only [l1Norm_def, PiLp.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- `l1Norm` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_l1Norm (d : ℕ) :
    Continuous (l1Norm (d := d)) := by
  unfold l1Norm
  fun_prop

/-- The Euclidean $\ell^2$ norm on `EuclideanSpace ℝ (Fin d)` is bounded above by `l1Norm`. -/
theorem norm_le_l1Norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ l1Norm x := by
  have hsq_norm : ‖x‖ ^ 2 = ∑ j : Fin d, |x j| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sq]
  have hsq_le : (∑ j : Fin d, |x j| ^ 2) ≤ (l1Norm x) ^ 2 := by
    rw [l1Norm_def]
    calc
      (∑ j : Fin d, |x j| ^ 2)
        = ∑ j : Fin d, |x j| * |x j| := by simp [sq]
      _ ≤ ∑ j : Fin d, |x j| * ∑ k : Fin d, |x k| :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) hj) (abs_nonneg (x j))
      _ = (∑ j : Fin d, |x j|) ^ 2 := by rw [← Finset.sum_mul, sq]
  nlinarith [norm_nonneg x, l1Norm_nonneg x]

/-- Every closed $\ell^1$ ball in `EuclideanSpace ℝ (Fin d)` is closed. -/
theorem isClosed_closedL1Ball (d : ℕ) (r : ℝ) :
    IsClosed (closedL1Ball d r) :=
  isClosed_Iic.preimage (continuous_l1Norm d)

/-- Every closed $\ell^1$ ball in `EuclideanSpace ℝ (Fin d)` is compact. -/
theorem isCompact_closedL1Ball (d : ℕ) (r : ℝ) :
    IsCompact (closedL1Ball d r) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_closedL1Ball d r) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max r 0, fun x hx ↦ ?_⟩
  exact (norm_le_l1Norm x).trans (hx.trans (le_max_left r 0))

/-- Every closed $\ell^1$ ball in `EuclideanSpace ℝ (Fin d)` is convex. -/
theorem convex_closedL1Ball (d : ℕ) (r : ℝ) :
    Convex ℝ (closedL1Ball d r) := by
  intro x hx y hy a b ha hb hab
  rw [mem_closedL1Ball_iff] at hx hy ⊢
  calc
    l1Norm (a • x + b • y)
      ≤ l1Norm (a • x) + l1Norm (b • y) := l1Norm_add_le (a • x) (b • y)
    _ = a * l1Norm x + b * l1Norm y := by
      rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := by
      linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
    _ = r := by linear_combination r * hab

/-- For `0 ≤ r`, the origin belongs to `closedL1Ball d r`. -/
theorem zero_mem_closedL1Ball {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ closedL1Ball d r := by
  simp [hr]

/-- $\ell^1$-regularized objective $F(x) = f(x) + \rho \|x\|_1$ on `EuclideanSpace ℝ (Fin d)`. -/
def l1RegularizedObj {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f x + ρ * l1Norm x

theorem l1RegularizedObj_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    l1RegularizedObj f ρ x = f x + ρ * l1Norm x := by
  rfl

@[simp, grind =]
theorem l1RegularizedObj_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ) :
    l1RegularizedObj f ρ 0 = f 0 := by
  simp [l1RegularizedObj]

/-- For a nonnegative loss `f` (`∀ x, 0 ≤ f x`) and `0 < ρ`, every point outside
`closedL1Ball d (f 0 / ρ)` has strictly larger $\ell^1$-regularized objective value than `0`. -/
theorem l1RegularizedObj_lt_of_notMem_closedL1Ball {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, 0 ≤ f x) {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ closedL1Ball d (f 0 / ρ)) :
    l1RegularizedObj f ρ 0 < l1RegularizedObj f ρ x := by
  have hgt : f 0 / ρ < l1Norm x := not_le.mp (hx ∘ mem_closedL1Ball_iff.mpr)
  rw [l1RegularizedObj_zero, l1RegularizedObj_def]
  linarith [(div_lt_iff₀ hρ).mp hgt, hf x]

/-- Every global minimizer of `l1RegularizedObj f ρ` for a nonnegative loss `f` and `0 < ρ` lies in
the compact $\ell^1$ ball `closedL1Ball d (f 0 / ρ)`. -/
theorem mem_closedL1Ball_of_isMinOn_l1RegularizedObj {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, 0 ≤ f x) {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (l1RegularizedObj f ρ) Set.univ x) :
    x ∈ closedL1Ball d (f 0 / ρ) := by
  by_contra hx
  exact (not_lt_of_ge (hmin (Set.mem_univ 0)))
    (l1RegularizedObj_lt_of_notMem_closedL1Ball hf hρ hx)

/-- Quadratic $\ell^2$-regularized objective $F(x) = f(x) + \rho \|x\|_2^2$ on
`EuclideanSpace ℝ (Fin d)`. -/
def l2RegularizedObj {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f x + ρ * ‖x‖ ^ 2

theorem l2RegularizedObj_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    l2RegularizedObj f ρ x = f x + ρ * ‖x‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem l2RegularizedObj_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ) :
    l2RegularizedObj f ρ 0 = f 0 := by
  simp [l2RegularizedObj]

/-- For `f 0 / ρ < ‖x‖ ^ 2` with `∀ x, 0 ≤ f x` and `0 < ρ`, `l2RegularizedObj f ρ 0` is strictly
smaller than `l2RegularizedObj f ρ x`. -/
theorem l2RegularizedObj_lt_of_div_lt_norm_sq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, 0 ≤ f x) {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : f 0 / ρ < ‖x‖ ^ 2) :
    l2RegularizedObj f ρ 0 < l2RegularizedObj f ρ x := by
  rw [l2RegularizedObj_zero, l2RegularizedObj_def]
  linarith [(div_lt_iff₀ hρ).mp hx, hf x]

/-- For a nonnegative loss `f` (`∀ x, 0 ≤ f x`) and `0 < ρ`, every point outside the closed
Euclidean ball `Metric.closedBall 0 √(f 0 / ρ)` has strictly larger $\ell^2$-regularized objective
value than `0`. -/
theorem l2RegularizedObj_lt_of_notMem_closedBall {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, 0 ≤ f x) {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (f 0 / ρ))) :
    l2RegularizedObj f ρ 0 < l2RegularizedObj f ρ x := by
  have hnorm : Real.sqrt (f 0 / ρ) < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hdiv_nonneg : 0 ≤ f 0 / ρ := div_nonneg (hf 0) hρ.le
  have hsq : f 0 / ρ < ‖x‖ ^ 2 := by
    nlinarith [Real.sq_sqrt hdiv_nonneg, Real.sqrt_nonneg (f 0 / ρ)]
  exact l2RegularizedObj_lt_of_div_lt_norm_sq hf hρ hsq

/-- Every global minimizer of `l2RegularizedObj f ρ` for a nonnegative loss `f` and `0 < ρ` lies in
the compact Euclidean ball `Metric.closedBall 0 √(f 0 / ρ)`. -/
theorem mem_closedBall_of_isMinOn_l2RegularizedObj {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, 0 ≤ f x) {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (l2RegularizedObj f ρ) Set.univ x) :
    x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (f 0 / ρ)) := by
  by_contra hx
  exact (not_lt_of_ge (hmin (Set.mem_univ 0)))
    (l2RegularizedObj_lt_of_notMem_closedBall hf hρ hx)

private lemma norm_single_zero {d : ℕ} [NeZero d] (a : ℝ) :
    ‖EuclideanSpace.single (0 : Fin d) a‖ = |a| := by
  have hsq : ‖EuclideanSpace.single (0 : Fin d) a‖ ^ 2 = a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.sum_eq_single (0 : Fin d)]
    · simp [sq]
    · intro j _ hj
      simp [hj]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ 0))
  calc
    ‖EuclideanSpace.single (0 : Fin d) a‖
      = Real.sqrt (‖EuclideanSpace.single (0 : Fin d) a‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (a ^ 2) := by rw [hsq]
    _ = |a| := Real.sqrt_sq_eq_abs a

/-- Sharpness of the square-root Euclidean radius `√(f 0 / ρ)` for quadratic $\ell^2$
regularization: in any positive dimension `d`, there exist a continuous nonnegative objective `f`,
parameter `ρ = 1 > 0`, and global minimizer `xStar` of `l2RegularizedObj f ρ` on `Set.univ` such
that `xStar ∈ Metric.closedBall 0 √(f 0 / ρ)` while `xStar ∉ Metric.closedBall 0 (f 0 / ρ)`. -/
theorem exists_isMinOn_l2RegularizedObj_notMem_unrooted_closedBall (d : ℕ) [NeZero d] :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d)),
      Continuous f ∧ (∀ x, 0 ≤ f x) ∧
        IsMinOn (l2RegularizedObj f 1) Set.univ xStar ∧
        xStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (f 0 / 1)) ∧
        xStar ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (f 0 / 1) := by
  let c : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 / 4 : ℝ)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - c‖ ^ 2
  let xStar : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 / 8 : ℝ)
  have hf_cont : Continuous f := by fun_prop
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ sq_nonneg _
  have hc_norm : ‖c‖ = (1 / 4 : ℝ) := by
    rw [norm_single_zero]
    norm_num
  have hx_norm : ‖xStar‖ = (1 / 8 : ℝ) := by
    rw [norm_single_zero]
    norm_num
  have hf0 : f 0 = (1 / 16 : ℝ) := by
    simp only [f, zero_sub, norm_neg, hc_norm]
    norm_num
  have hmin : IsMinOn (l2RegularizedObj f 1) Set.univ xStar := by
    intro x _
    have hval_star : l2RegularizedObj f 1 xStar = (1 / 32 : ℝ) := by
      have hsub : xStar - c = EuclideanSpace.single (0 : Fin d) (-1 / 8 : ℝ) := by
        ext j
        by_cases hj : j = 0
        · subst hj
          simp [xStar, c]
          norm_num
        · simp [xStar, c, hj]
      simp only [l2RegularizedObj, f, hsub, hx_norm, norm_single_zero, one_mul]
      norm_num
    have hval_x : (1 / 32 : ℝ) ≤ l2RegularizedObj f 1 x := by
      have hsq1 : (x 0 - 1 / 4) ^ 2 ≤ ‖x - c‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        have h0 : (x 0 - 1 / 4) ^ 2 = inner ℝ ((x - c) 0) ((x - c) 0) := by
          simp [c, sq]
        rw [h0]
        exact Finset.single_le_sum (fun j _ ↦ real_inner_self_nonneg) (Finset.mem_univ 0)
      have hsq2 : (x 0) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        have h0 : (x 0) ^ 2 = inner ℝ (x 0) (x 0) := by simp [sq]
        rw [h0]
        exact Finset.single_le_sum (fun j _ ↦ real_inner_self_nonneg) (Finset.mem_univ 0)
      simp only [l2RegularizedObj, f, one_mul]
      nlinarith [sq_nonneg (x 0 - 1 / 8)]
    exact hval_star.symm ▸ hval_x
  refine ⟨f, xStar, hf_cont, hf_nonneg, hmin,
    mem_closedBall_of_isMinOn_l2RegularizedObj hf_nonneg zero_lt_one hmin, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, hx_norm, hf0]
  norm_num

end DualityAndRegularization

/-! ### Compact hypercubes and Appendix A benchmark test functions -/

section HypercubeAndBenchmarks

/-- Closed coordinate hypercube $[-r, r]^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def hypercubeBox (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Set.Icc (-r) r}

theorem hypercubeBox_def (d : ℕ) (r : ℝ) :
    hypercubeBox d r = {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ Set.Icc (-r) r} := by
  rfl

@[simp, grind =]
theorem mem_hypercubeBox_iff {d : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ hypercubeBox d r ↔ ∀ j : Fin d, x j ∈ Set.Icc (-r) r :=
  Iff.rfl

/-- `hypercubeBox d r` is closed for every `r : ℝ`. -/
theorem isClosed_hypercubeBox (d : ℕ) (r : ℝ) :
    IsClosed (hypercubeBox d r) := by
  have h : hypercubeBox d r =
      ⋂ j : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) ⁻¹' Set.Icc (-r) r := by
    ext x
    simp
  rw [h]
  exact isClosed_iInter fun j ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)

/-- `hypercubeBox d r` is compact in `EuclideanSpace ℝ (Fin d)` for every `r : ℝ`. -/
theorem isCompact_hypercubeBox (d : ℕ) (r : ℝ) :
    IsCompact (hypercubeBox d r) := by
  refine (isCompact_closedL1Ball d ((d : ℝ) * max r 0)).of_isClosed_subset
    (isClosed_hypercubeBox d r) fun x hx ↦ ?_
  rw [mem_closedL1Ball_iff, l1Norm_def]
  calc
    (∑ j : Fin d, |x j|)
      ≤ ∑ _j : Fin d, max r 0 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hxj := hx j
        exact (abs_le.mpr hxj).trans (le_max_left r 0)
    _ = (d : ℝ) * max r 0 := by simp

/-- `hypercubeBox d r` is convex in `EuclideanSpace ℝ (Fin d)` for every `r : ℝ`. -/
theorem convex_hypercubeBox (d : ℕ) (r : ℝ) :
    Convex ℝ (hypercubeBox d r) := by
  intro x hx y hy a b ha hb hab j
  simpa using convex_Icc (-r) r (hx j) (hy j) ha hb hab

/-- For `0 ≤ r`, the origin belongs to `hypercubeBox d r`. -/
theorem zero_mem_hypercubeBox {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ hypercubeBox d r := by
  intro j
  simp [hr]

/-- For `0 ≤ r`, `hypercubeBox d r` is nonempty. -/
theorem hypercubeBox_nonempty {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (hypercubeBox d r).Nonempty :=
  ⟨0, zero_mem_hypercubeBox hr⟩

/-- Any point whose coordinates all lie in the open interval `(-r, r)` belongs to the topological
interior of `hypercubeBox d r`. -/
theorem mem_interior_hypercubeBox_of_forall_mem_Ioo {d : ℕ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j : Fin d, x j ∈ Set.Ioo (-r) r) :
    x ∈ interior (hypercubeBox d r) := by
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ j : Fin d, (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) ⁻¹' Set.Ioo (-r) r
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun j ↦
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)
  have hU_sub : U ⊆ hypercubeBox d r :=
    fun z hz j ↦ Set.Ioo_subset_Icc_self (Set.mem_iInter.mp hz j)
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, Set.mem_iInter.mpr hx⟩

/-- For `0 < r`, the origin lies in the topological interior of `hypercubeBox d r`. -/
theorem zero_mem_interior_hypercubeBox {d : ℕ} {r : ℝ} (hr : 0 < r) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (hypercubeBox d r) :=
  mem_interior_hypercubeBox_of_forall_mem_Ioo fun _ ↦ ⟨neg_neg_of_pos hr, hr⟩

private lemma isMinOn_zero_of_zero_of_nonneg {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h0 : F 0 = 0) (hnn : ∀ x, 0 ≤ F x) (s : Set (EuclideanSpace ℝ (Fin d))) :
    IsMinOn F s 0 :=
  fun x _ ↦ by rw [h0]; exact hnn x

private lemma exists_interior_isMinOn_hypercubeBox_of_zero_of_nonneg {d : ℕ} {r : ℝ} (hr : 0 < r)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h0 : F 0 = 0) (hnn : ∀ x, 0 ≤ F x) :
    ∃ x₀ ∈ interior (hypercubeBox d r), IsMinOn F (hypercubeBox d r) x₀ :=
  ⟨0, zero_mem_interior_hypercubeBox hr, isMinOn_zero_of_zero_of_nonneg h0 hnn _⟩

private lemma sInf_hypercubeBox_eq_zero_of_zero_of_nonneg {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h0 : F 0 = 0) (hnn : ∀ x, 0 ≤ F x) :
    sInf (F '' hypercubeBox d r) = 0 := by
  have hmem : (0 : ℝ) ∈ F '' hypercubeBox d r := ⟨0, zero_mem_hypercubeBox hr, h0⟩
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, by rintro _ ⟨x, -, rfl⟩; exact hnn x⟩ hmem
  · exact le_csInf ⟨0, hmem⟩ (by rintro _ ⟨x, -, rfl⟩; exact hnn x)

/-! #### Sphere test function (F27) -/

/-- Sphere benchmark function $f(x) = \sum_{j=0}^{d-1} x_j^2$ (Table S1, F27). -/
def sphereFun (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, (x j) ^ 2

theorem sphereFun_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    sphereFun d x = ∑ j : Fin d, (x j) ^ 2 := by
  rfl

/-- `sphereFun d x` coincides with the squared Euclidean norm `‖x‖ ^ 2`. -/
theorem sphereFun_eq_norm_sq (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    sphereFun d x = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, sphereFun_def]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]

@[simp, grind =]
theorem sphereFun_zero (d : ℕ) :
    sphereFun d 0 = 0 := by
  simp [sphereFun]

/-- `sphereFun` is nonnegative everywhere. -/
theorem sphereFun_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sphereFun d x :=
  Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j)

@[simp, grind =]
theorem sphereFun_eq_zero_iff (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    sphereFun d x = 0 ↔ x = 0 := by
  rw [sphereFun_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]

/-- `sphereFun d` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_sphereFun (d : ℕ) :
    Continuous (sphereFun d) := by
  unfold sphereFun
  fun_prop

/-- The origin minimizes `sphereFun d` on any subset `s`. -/
theorem isMinOn_sphereFun_zero (d : ℕ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    IsMinOn (sphereFun d) s 0 :=
  isMinOn_zero_of_zero_of_nonneg (sphereFun_zero d) (sphereFun_nonneg d) s

/-- For `0 < r`, `sphereFun d` attains its minimum over `hypercubeBox d r` in the interior of
`hypercubeBox d r`. -/
theorem exists_interior_isMinOn_sphereFun_hypercubeBox {d : ℕ} {r : ℝ} (hr : 0 < r) :
    ∃ x₀ ∈ interior (hypercubeBox d r), IsMinOn (sphereFun d) (hypercubeBox d r) x₀ :=
  exists_interior_isMinOn_hypercubeBox_of_zero_of_nonneg hr (sphereFun_zero d) (sphereFun_nonneg d)

/-- For `0 ≤ r`, the minimum value of `sphereFun d` over `hypercubeBox d r` is `0`. -/
theorem sInf_sphereFun_hypercubeBox {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    sInf (sphereFun d '' hypercubeBox d r) = 0 :=
  sInf_hypercubeBox_eq_zero_of_zero_of_nonneg hr (sphereFun_zero d) (sphereFun_nonneg d)

/-! #### Sumsquare test function (F28) -/

/-- Sumsquare benchmark function $f(x) = \sum_{j=0}^{d-1} (j + 1) x_j^2$ (Table S1, F28). -/
def sumsquareFun (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, ((j.1 + 1 : ℕ) : ℝ) * (x j) ^ 2

theorem sumsquareFun_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    sumsquareFun d x = ∑ j : Fin d, ((j.1 + 1 : ℕ) : ℝ) * (x j) ^ 2 := by
  rfl

/-- `sumsquareFun d` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_sumsquareFun (d : ℕ) :
    Continuous (sumsquareFun d) := by
  unfold sumsquareFun
  fun_prop

@[simp, grind =]
theorem sumsquareFun_zero (d : ℕ) :
    sumsquareFun d 0 = 0 := by
  simp [sumsquareFun]

/-- `sumsquareFun` is nonnegative everywhere. -/
theorem sumsquareFun_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sumsquareFun d x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg (x j))

@[simp, grind =]
theorem sumsquareFun_eq_zero_iff (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    sumsquareFun d x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [sumsquareFun_def, Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg (x j)))] at h
    ext j
    have hj := h j (Finset.mem_univ j)
    have hcoef : (((j.1 + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j.1)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hj).resolve_left hcoef)
  · rintro rfl
    exact sumsquareFun_zero d

/-- The origin minimizes `sumsquareFun d` on any subset `s`. -/
theorem isMinOn_sumsquareFun_zero (d : ℕ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    IsMinOn (sumsquareFun d) s 0 :=
  isMinOn_zero_of_zero_of_nonneg (sumsquareFun_zero d) (sumsquareFun_nonneg d) s

/-- For `0 < r`, `sumsquareFun d` attains its minimum over `hypercubeBox d r` in the interior of
`hypercubeBox d r`. -/
theorem exists_interior_isMinOn_sumsquareFun_hypercubeBox {d : ℕ} {r : ℝ} (hr : 0 < r) :
    ∃ x₀ ∈ interior (hypercubeBox d r), IsMinOn (sumsquareFun d) (hypercubeBox d r) x₀ :=
  exists_interior_isMinOn_hypercubeBox_of_zero_of_nonneg hr
    (sumsquareFun_zero d) (sumsquareFun_nonneg d)

/-- For `0 ≤ r`, the minimum value of `sumsquareFun d` over `hypercubeBox d r` is `0`. -/
theorem sInf_sumsquareFun_hypercubeBox {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    sInf (sumsquareFun d '' hypercubeBox d r) = 0 :=
  sInf_hypercubeBox_eq_zero_of_zero_of_nonneg hr (sumsquareFun_zero d) (sumsquareFun_nonneg d)

/-! #### Rastrigin multi-modal test function (F16) -/

/-- Separable multi-modal Rastrigin benchmark function
$f(x) = 10 d + \sum_{j=0}^{d-1} (x_j^2 - 10 \cos(2\pi x_j))$ (Table S1, F16). -/
def rastriginFun (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  10 * (d : ℝ) + ∑ j : Fin d, ((x j) ^ 2 - 10 * Real.cos (2 * Real.pi * x j))

theorem rastriginFun_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    rastriginFun d x =
      10 * (d : ℝ) + ∑ j : Fin d, ((x j) ^ 2 - 10 * Real.cos (2 * Real.pi * x j)) := by
  rfl

/-- Coordinatewise separable decomposition of `rastriginFun`. -/
theorem rastriginFun_eq_sum (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    rastriginFun d x =
      ∑ j : Fin d, (10 + (x j) ^ 2 - 10 * Real.cos (2 * Real.pi * x j)) := by
  have hsplit :
      (∑ j : Fin d, (10 + (x j) ^ 2 - 10 * Real.cos (2 * Real.pi * x j))) =
        (∑ _j : Fin d, (10 : ℝ)) +
          ∑ j : Fin d, ((x j) ^ 2 - 10 * Real.cos (2 * Real.pi * x j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, rastriginFun_def]
  simp [mul_comm]

/-- `rastriginFun d` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_rastriginFun (d : ℕ) :
    Continuous (rastriginFun d) := by
  unfold rastriginFun
  fun_prop

@[simp, grind =]
theorem rastriginFun_zero (d : ℕ) :
    rastriginFun d 0 = 0 := by
  rw [rastriginFun_eq_sum]
  simp

private lemma sq_le_rastrigin1D (t : ℝ) :
    t ^ 2 ≤ 10 + t ^ 2 - 10 * Real.cos (2 * Real.pi * t) := by
  linarith [Real.cos_le_one (2 * Real.pi * t)]

/-- `rastriginFun` is nonnegative everywhere. -/
theorem rastriginFun_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rastriginFun d x := by
  rw [rastriginFun_eq_sum]
  exact Finset.sum_nonneg fun j _ ↦ le_trans (sq_nonneg (x j)) (sq_le_rastrigin1D (x j))

@[simp, grind =]
theorem rastriginFun_eq_zero_iff (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    rastriginFun d x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [rastriginFun_eq_sum, Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ le_trans (sq_nonneg (x j)) (sq_le_rastrigin1D (x j)))] at h
    ext j
    have hj := h j (Finset.mem_univ j)
    have hsq : (x j) ^ 2 = 0 := le_antisymm (hj ▸ sq_le_rastrigin1D (x j)) (sq_nonneg (x j))
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl
    exact rastriginFun_zero d

/-- The origin minimizes `rastriginFun d` on any subset `s`. -/
theorem isMinOn_rastriginFun_zero (d : ℕ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    IsMinOn (rastriginFun d) s 0 :=
  isMinOn_zero_of_zero_of_nonneg (rastriginFun_zero d) (rastriginFun_nonneg d) s

/-- For `0 < r`, `rastriginFun d` attains its global minimum over `hypercubeBox d r` in the
interior of `hypercubeBox d r`. -/
theorem exists_interior_isMinOn_rastriginFun_hypercubeBox {d : ℕ} {r : ℝ} (hr : 0 < r) :
    ∃ x₀ ∈ interior (hypercubeBox d r), IsMinOn (rastriginFun d) (hypercubeBox d r) x₀ :=
  exists_interior_isMinOn_hypercubeBox_of_zero_of_nonneg hr
    (rastriginFun_zero d) (rastriginFun_nonneg d)

/-- For `0 ≤ r`, the global minimum value of `rastriginFun d` over `hypercubeBox d r` is `0`. -/
theorem sInf_rastriginFun_hypercubeBox {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    sInf (rastriginFun d '' hypercubeBox d r) = 0 :=
  sInf_hypercubeBox_eq_zero_of_zero_of_nonneg hr (rastriginFun_zero d) (rastriginFun_nonneg d)

/-- Genuine multi-modality of `rastriginFun d`: for positive dimension `d` and half-width
`5 / 4 < r`, `rastriginFun d` possesses a strict suboptimal local minimum `x_loc` inside
`interior (hypercubeBox d r)` with `0 < rastriginFun d x_loc`. -/
theorem exists_strict_suboptimal_localMin_rastriginFun {d : ℕ} [NeZero d] {r : ℝ}
    (hr : 5 / 4 < r) :
    ∃ x_loc ∈ interior (hypercubeBox d r),
      IsLocalMin (rastriginFun d) x_loc ∧ 0 < rastriginFun d x_loc := by
  let g : ℝ → ℝ := fun t ↦ 10 + t ^ 2 - 10 * Real.cos (2 * Real.pi * t)
  have hg_cont : Continuous g := by fun_prop
  have hIcc_ne : (Set.Icc (3 / 4 : ℝ) (5 / 4)).Nonempty := by norm_num
  obtain ⟨tStar, ht_mem, ht_min⟩ :=
    isCompact_Icc.exists_isMinOn hIcc_ne hg_cont.continuousOn
  have hg1 : g 1 = 1 := by
    simp only [g, mul_one, Real.cos_two_pi]
    norm_num
  have hg_three_quarters : g (3 / 4) = 169 / 16 := by
    have hang : 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi := by ring
    simp only [g, hang, Real.cos_add_pi, Real.cos_pi_div_two]
    norm_num
  have hg_five_quarters : g (5 / 4) = 185 / 16 := by
    have hang : 2 * Real.pi * (5 / 4 : ℝ) = Real.pi / 2 + 2 * Real.pi := by ring
    simp only [g, hang, Real.cos_add_two_pi, Real.cos_pi_div_two]
    norm_num
  have ht_le_one : g tStar ≤ 1 := by
    have h1_mem : (1 : ℝ) ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) := by norm_num
    exact (ht_min h1_mem).trans_eq hg1
  have ht_ne_left : tStar ≠ 3 / 4 := by
    intro h
    rw [h, hg_three_quarters] at ht_le_one
    norm_num at ht_le_one
  have ht_ne_right : tStar ≠ 5 / 4 := by
    intro h
    rw [h, hg_five_quarters] at ht_le_one
    norm_num at ht_le_one
  have ht_Ioo : tStar ∈ Set.Ioo (3 / 4 : ℝ) (5 / 4) :=
    ⟨lt_of_le_of_ne ht_mem.1 ht_ne_left.symm, lt_of_le_of_ne ht_mem.2 ht_ne_right⟩
  have hg_pos : 0 < g tStar := by
    have hsq_pos : (0 : ℝ) < tStar ^ 2 := sq_pos_of_pos (by linarith [ht_Ioo.1])
    exact lt_of_lt_of_le hsq_pos (sq_le_rastrigin1D tStar)
  let x_loc : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) tStar
  have hx_int : x_loc ∈ interior (hypercubeBox d r) := by
    refine mem_interior_hypercubeBox_of_forall_mem_Ioo fun j ↦ ?_
    by_cases hj : j = 0
    · subst hj
      have hx0 : x_loc 0 = tStar := by simp [x_loc]
      rw [hx0, Set.mem_Ioo]
      exact ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
    · have hxj : x_loc j = 0 := by simp [x_loc, hj]
      rw [hxj, Set.mem_Ioo]
      exact ⟨by linarith, by linarith⟩
  have hx_val : rastriginFun d x_loc = g tStar := by
    rw [rastriginFun_eq_sum]
    rw [Finset.sum_eq_single (0 : Fin d)]
    · simp [x_loc, g]
    · intro j _ hj
      simp [x_loc, hj]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ 0))
  have hx_locMin : IsLocalMin (rastriginFun d) x_loc := by
    let V : Set (EuclideanSpace ℝ (Fin d)) :=
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x 0) ⁻¹' Set.Ioo (3 / 4 : ℝ) (5 / 4)
    have hV_open : IsOpen V :=
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) 0)
    have hxV : x_loc ∈ V := by
      simpa [V, x_loc] using ht_Ioo
    refine Filter.eventually_of_mem (hV_open.mem_nhds hxV) fun x hx ↦ ?_
    have hx0_Icc : x 0 ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) := Set.Ioo_subset_Icc_self hx
    rw [hx_val, rastriginFun_eq_sum]
    calc
      g tStar ≤ g (x 0) := ht_min hx0_Icc
      _ ≤ ∑ j : Fin d, g (x j) :=
        Finset.single_le_sum
          (fun j _ ↦ le_trans (sq_nonneg (x j)) (sq_le_rastrigin1D (x j)))
          (Finset.mem_univ 0)
  exact ⟨x_loc, hx_int, hx_locMin, hx_val.symm ▸ hg_pos⟩

/-! #### Ackley multi-modal non-separable test function (F1) -/

/-- Non-separable multi-modal Ackley benchmark function
$f(x) = -20 \exp(-0.2 \sqrt{d^{-1} \sum_{j=0}^{d-1} x_j^2})
  - \exp(d^{-1} \sum_{j=0}^{d-1} \cos(2\pi x_j)) + 20 + e$
(Table S1, F1). -/
def ackleyFun (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -20 * Real.exp (-0.2 * Real.sqrt ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j) ^ 2)) -
    Real.exp ((d : ℝ)⁻¹ * ∑ j : Fin d, Real.cos (2 * Real.pi * x j)) +
    20 + Real.exp 1

theorem ackleyFun_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ackleyFun d x =
      -20 * Real.exp (-0.2 * Real.sqrt ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j) ^ 2)) -
        Real.exp ((d : ℝ)⁻¹ * ∑ j : Fin d, Real.cos (2 * Real.pi * x j)) +
        20 + Real.exp 1 := by
  rfl

/-- `ackleyFun d` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_ackleyFun (d : ℕ) :
    Continuous (ackleyFun d) := by
  unfold ackleyFun
  fun_prop

@[simp, grind =]
theorem ackleyFun_zero (d : ℕ) [NeZero d] :
    ackleyFun d 0 = 0 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [ackleyFun, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, Real.sqrt_zero, Real.exp_zero, mul_one, Real.cos_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel₀ hd]
  ring

/-- `ackleyFun` is nonnegative everywhere. -/
theorem ackleyFun_nonneg (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ackleyFun d x := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hexp1 :
      Real.exp (-0.2 * Real.sqrt ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j) ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hsqrt : 0 ≤ Real.sqrt ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j) ^ 2) := Real.sqrt_nonneg _
    linarith
  have hexp2 :
      Real.exp ((d : ℝ)⁻¹ * ∑ j : Fin d, Real.cos (2 * Real.pi * x j)) ≤ Real.exp 1 := by
    rw [Real.exp_le_exp]
    have hsum : (∑ j : Fin d, Real.cos (2 * Real.pi * x j)) ≤ (d : ℝ) := by
      calc
        (∑ j : Fin d, Real.cos (2 * Real.pi * x j))
          ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ Real.cos_le_one _
        _ = (d : ℝ) := by simp
    calc
      (d : ℝ)⁻¹ * ∑ j : Fin d, Real.cos (2 * Real.pi * x j)
        ≤ (d : ℝ)⁻¹ * (d : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hd_pos.le)
      _ = 1 := inv_mul_cancel₀ hd_pos.ne'
  rw [ackleyFun_def]
  linarith

@[simp, grind =]
theorem ackleyFun_eq_zero_iff (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ackleyFun d x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    have hexp1 :
        Real.exp (-0.2 * Real.sqrt ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j) ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith [Real.sqrt_nonneg ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j) ^ 2)]
    have hexp2 :
        Real.exp ((d : ℝ)⁻¹ * ∑ j : Fin d, Real.cos (2 * Real.pi * x j)) ≤ Real.exp 1 := by
      rw [Real.exp_le_exp]
      have hsum : (∑ j : Fin d, Real.cos (2 * Real.pi * x j)) ≤ (d : ℝ) := by
        calc
          (∑ j : Fin d, Real.cos (2 * Real.pi * x j))
            ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ Real.cos_le_one _
          _ = (d : ℝ) := by simp
      calc
        (d : ℝ)⁻¹ * ∑ j : Fin d, Real.cos (2 * Real.pi * x j)
          ≤ (d : ℝ)⁻¹ * (d : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hd_pos.le)
        _ = 1 := inv_mul_cancel₀ hd_pos.ne'
    rw [ackleyFun_def] at h
    have hexp1_eq :
        Real.exp (-0.2 * Real.sqrt ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j) ^ 2)) = 1 := by
      linarith
    rw [Real.exp_eq_one_iff] at hexp1_eq
    have hsqrt_eq : Real.sqrt ((d : ℝ)⁻¹ * ∑ j : Fin d, (x j) ^ 2) = 0 := by
      linarith
    have hrad_nonneg : 0 ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, (x j) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hd_pos.le) (Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j))
    have hmul_eq : (d : ℝ)⁻¹ * ∑ j : Fin d, (x j) ^ 2 = 0 :=
      (Real.sqrt_eq_zero hrad_nonneg).mp hsqrt_eq
    have hsum_eq : sphereFun d x = 0 :=
      (mul_eq_zero.mp hmul_eq).resolve_left (inv_ne_zero hd_pos.ne')
    exact (sphereFun_eq_zero_iff d x).mp hsum_eq
  · rintro rfl
    exact ackleyFun_zero d

/-- The origin minimizes `ackleyFun d` on any subset `s`. -/
theorem isMinOn_ackleyFun_zero (d : ℕ) [NeZero d] (s : Set (EuclideanSpace ℝ (Fin d))) :
    IsMinOn (ackleyFun d) s 0 :=
  isMinOn_zero_of_zero_of_nonneg (ackleyFun_zero d) (ackleyFun_nonneg d) s

/-- For `0 < r`, `ackleyFun d` attains its global minimum over `hypercubeBox d r` in the interior
of `hypercubeBox d r`. -/
theorem exists_interior_isMinOn_ackleyFun_hypercubeBox {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 < r) :
    ∃ x₀ ∈ interior (hypercubeBox d r), IsMinOn (ackleyFun d) (hypercubeBox d r) x₀ :=
  exists_interior_isMinOn_hypercubeBox_of_zero_of_nonneg hr
    (ackleyFun_zero d) (ackleyFun_nonneg d)

/-- For `0 ≤ r`, the global minimum value of `ackleyFun d` over `hypercubeBox d r` is `0`. -/
theorem sInf_ackleyFun_hypercubeBox {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 ≤ r) :
    sInf (ackleyFun d '' hypercubeBox d r) = 0 :=
  sInf_hypercubeBox_eq_zero_of_zero_of_nonneg hr (ackleyFun_zero d) (ackleyFun_nonneg d)

end HypercubeAndBenchmarks

end Papers.arxiv_2103_11113
