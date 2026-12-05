module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Benfenati, Giuseppe Bisazza, Paola Causin, "A Learned-SVD approach for Regularization
in Diffuse Optical Tomography", arXiv:2111.13401 (v2), https://arxiv.org/abs/2111.13401. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Optimization.Sparse.TikhonovLasso
public import PaperLib.Optimization.FirstOrder.BregmanIteration

/-!
# Bregman Variational Regularization, Forward-Backward Splitting, and Benchmark Geometry for DOT

This module formalizes the Bregman iterative regularization method, the $\ell_1$ inner
forward-backward splitting algorithm, statement-discrepancy counterexamples, the two-dimensional
semidisk optical tomography domain with boundary detector and interior source configurations, and
the quantitative reconstruction metrics from Section 5 of Benfenati, Bisazza, and Causin
(`arXiv:2111.13401v2`).

1. **Scaled Bregman iterative regularization**: `DiffuseOpticalTomography.bregmanInnerObj`,
   `DiffuseOpticalTomography.IsScaledBregmanStep`, and
   `DiffuseOpticalTomography.IsScaledBregmanTraj` connect via $z \mapsto \alpha R(z)$ and
   $k \mapsto \alpha p_k$ to `Optimization.IsBregmanStepV1` and `Optimization.IsBregmanTrajV1`,
   yielding subgradient membership, residual norm antitonicity, Bregman-distance antitonicity,
   $O(1/N)$ squared residual decay, Version 2 add-back residual representation, and matrix
   specialization on `EuclideanSpace ℝ (Fin n)`.
2. **Soft thresholding, repaired inner forward-backward splitting, and $\ell_1$ trajectories**:
   `DiffuseOpticalTomography.paperSoftThreshold` agrees with `Real.softThreshold` for $\beta \ge 0$;
   `DiffuseOpticalTomography.bregmanInnerFBStep` retains $\alpha$ on $p^k$, admits exact proximal
   and fixed-point characterizations, bridges to `Optimization.tikhonovIstaStep` when
   $\alpha p = J^\top r$, converges unconditionally for $0 < \gamma$ with $\gamma L < 2$
   (including $\gamma = 0.99 / L$), and yields unconditional outer-loop $\ell_1$ Bregman
   trajectories (`DiffuseOpticalTomography.exists_matrixScaledBregmanTraj_l1`,
   `DiffuseOpticalTomography.exists_nontrivial_matrixScaledBregmanTraj_l1`).
3. **Counterexamples for Section 5.3 and Algorithm 1 formula discrepancies**:
   `DiffuseOpticalTomography.erratum_bregmanDiv_subdiff_base_neg`,
   `DiffuseOpticalTomography.erratum_fb_subproblem_ignores_f0`, and
   `DiffuseOpticalTomography.erratum_bregman_missing_alpha_suboptimal`.
4. **Semidisk benchmark geometry and evaluation metrics**:
   `DiffuseOpticalTomography.semidiskDomain`, `DiffuseOpticalTomography.benchmarkDetectorPos`,
   `DiffuseOpticalTomography.benchmarkSourcePos`, `DiffuseOpticalTomography.avgContrastRecovery`,
   and `DiffuseOpticalTomography.truePositiveRatio`.

## Main declarations

- **Scaled Bregman iteration**: `DiffuseOpticalTomography.bregmanInnerObj`,
  `DiffuseOpticalTomography.IsScaledBregmanStep`,
  `DiffuseOpticalTomography.half_norm_sq_add_smul_subgradBregmanDiv_eq`,
  `DiffuseOpticalTomography.isScaledBregmanStep_iff_isBregmanStepV1`,
  `DiffuseOpticalTomography.IsScaledBregmanTraj`,
  `DiffuseOpticalTomography.isScaledBregmanTraj_iff_isBregmanTrajV1`,
  `DiffuseOpticalTomography.mem_hilbertSubdiff_of_isScaledBregmanTraj`,
  `DiffuseOpticalTomography.antitone_residual_norm_of_isScaledBregmanTraj`,
  `DiffuseOpticalTomography.antitone_subgradBregmanDiv_of_isScaledBregmanTraj`,
  `DiffuseOpticalTomography.residual_norm_sq_le_mul_div_of_isScaledBregmanTraj`,
  `DiffuseOpticalTomography.residual_norm_sq_le_two_mul_div_of_isScaledBregmanTraj`,
  `DiffuseOpticalTomography.scaledBregman_subgrad_eq_inv_smul_adjoint_residual`,
  `DiffuseOpticalTomography.matrixScaledBregman_subgrad_range`,
  `DiffuseOpticalTomography.matrixScaledBregman_regularization`.
- **Soft thresholding, inner forward-backward splitting & $\ell_1$ trajectories**:
  `DiffuseOpticalTomography.paperSoftThreshold`,
  `DiffuseOpticalTomography.paperSoftThreshold_eq_softThreshold`,
  `DiffuseOpticalTomography.bregmanInnerL1Obj`, `DiffuseOpticalTomography.IsBregmanInnerL1Min`,
  `DiffuseOpticalTomography.bregmanInnerFBStep`,
  `DiffuseOpticalTomography.proximal_le_forall_iff_eq_bregmanInnerFBStep`,
  `DiffuseOpticalTomography.bregmanInnerFBStep_eq_iff_isBregmanInnerL1Min`,
  `DiffuseOpticalTomography.bregmanInnerFBStep_eq_tikhonovIstaStep`,
  `DiffuseOpticalTomography.exists_isBregmanInnerL1Min_and_tendsto_bregmanInnerFBStep`,
  `DiffuseOpticalTomography.paperStepSize`, `DiffuseOpticalTomography.paperStepSize_pos`,
  `DiffuseOpticalTomography.paperStepSize_mul_lt_two`,
  `DiffuseOpticalTomography.tendsto_bregmanInnerFBStep_of_matrixScaledBregmanTraj`,
  `DiffuseOpticalTomography.exists_matrixScaledBregmanTraj_l1`,
  `DiffuseOpticalTomography.exists_nontrivial_matrixScaledBregmanTraj_l1`.
- **Formula discrepancy counterexamples**:
  `DiffuseOpticalTomography.subgradBregmanDiv_nonpos_of_mem_hilbertSubdiff_left`,
  `DiffuseOpticalTomography.erratum_bregmanDiv_subdiff_base_neg`,
  `DiffuseOpticalTomography.erratum_fb_subproblem_ignores_f0`,
  `DiffuseOpticalTomography.unscaledBregmanFBStep`,
  `DiffuseOpticalTomography.erratum_bregman_missing_alpha_suboptimal`.
- **Semidisk geometry & evaluation metrics**: `DiffuseOpticalTomography.semidiskDomain`,
  `DiffuseOpticalTomography.isOpen_semidiskDomain`,
  `DiffuseOpticalTomography.isBounded_semidiskDomain`,
  `DiffuseOpticalTomography.convex_semidiskDomain`,
  `DiffuseOpticalTomography.semidiskDomain_nonempty`,
  `DiffuseOpticalTomography.benchmarkDetectorPos`,
  `DiffuseOpticalTomography.norm_benchmarkDetectorPos`,
  `DiffuseOpticalTomography.benchmarkDetectorPos_snd_nonneg`,
  `DiffuseOpticalTomography.benchmarkDetectorPos_mem_frontier_semidiskDomain`,
  `DiffuseOpticalTomography.benchmarkSourcePos`,
  `DiffuseOpticalTomography.benchmarkSourcePos_mem_semidiskDomain`,
  `DiffuseOpticalTomography.avgContrastRecovery`, `DiffuseOpticalTomography.truePositiveRatio`.

## Source correspondence

Corresponds to `arXiv:2111.13401v2`, Section 5 (`numexp.tex`, ``):
- Section 5.1 (`numexp.tex`, lines 8--38, ``): semidisk domain, 20 semicircular
  boundary detectors, and 19 interior bottom-boundary sources.
- Section 5.3 (`numexp.tex`, lines 90--140, ``, ``,
  Algorithm 1 ``): Bregman regularization, inner $\ell_1$ subproblem, soft
  thresholding, and forward-backward splitting.
- Section 5.4 (`numexp.tex`, lines 183--195, ``): Average Contrast Recovery (ACR)
  and True Positive Ratio (TPR).

## Formalization Notes

In `arXiv:2111.13401v2`, `numexp.tex` contains three formula discrepancies in Section 5.3:
1. Line 95 writes $p \in \partial \mathcal{R}(\xi)$ instead of $p \in \partial \mathcal{R}(\eta)$ in
   $D_{\mathcal{R}}^p(\xi, \eta)$ (whereas line 101 writes
   $p^k \in \partial \mathcal{R}(\delta\mu_a^k)$); anchoring $p$ at $\xi$ forces
   $D_{\mathcal{R}}^p(\xi, \eta) \le 0$ and gives $-2 < 0$ for $R(x) = |x|$ at $\xi = 1, \eta = -1$.
2. Line 114 writes $f_0(x^k)$ and $\nabla f_1(x)$ instead of $f_0(x)$ and $\nabla f_1(x^k)$ in the
   proximal subproblem, making $f_0(x^k)$ constant with respect to $x$.
3. Algorithm 1 (``, line 127) writes
   $z^l \leftarrow (I_d - \gamma J^\top J)x^\star + \gamma(J^\top y + p^k)$, omitting the factor
   $\alpha$ before $p^k$ required by ``.
-/

@[expose] public section

namespace Matrix
export PaperLib.Matrix (vecL1Norm vecL1Norm_def vecL2NormSq vecL2NormSq_def vecL2NormSq_neg
  vecL2NormSq_nonneg vecL2NormSq_smul)
end Matrix

open Filter Matrix Topology
open scoped InnerProductSpace

namespace DiffuseOpticalTomography

/-! ### 1. Scaled Bregman Iterative Regularization in Inner Product Spaces -/

section ScaledBregman

variable {E F : Type*}
variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Inner subproblem objective `(1 / 2) * ‖A x - y‖ ^ 2 + α * R x - α * ⟪p, x⟫_ℝ` of scaled Bregman
regularization with forward map `A`, data `y`, weight `α`, and subgradient iterate `p`. -/
noncomputable def bregmanInnerObj (R : E → ℝ) (A : E →ₗ[ℝ] F) (y : F) (α : ℝ) (p x : E) : ℝ :=
  (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 + α * R x - α * ⟪p, x⟫_ℝ

theorem bregmanInnerObj_def (R : E → ℝ) (A : E →ₗ[ℝ] F) (y : F) (α : ℝ) (p x : E) :
    bregmanInnerObj R A y α p x = (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 + α * R x - α * ⟪p, x⟫_ℝ := rfl

@[simp, grind =] theorem bregmanInnerObj_zero_subgrad
    (R : E → ℝ) (A : E →ₗ[ℝ] F) (y : F) (α : ℝ) (x : E) :
    bregmanInnerObj R A y α 0 x = (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 + α * R x := by
  simp [bregmanInnerObj_def]

@[simp, grind =] theorem bregmanInnerObj_zero_point
    (R : E → ℝ) (A : E →ₗ[ℝ] F) (y : F) (α : ℝ) (p : E) :
    bregmanInnerObj R A y α p 0 = (1 / 2 : ℝ) * ‖y‖ ^ 2 + α * R 0 := by
  simp [bregmanInnerObj_def]

/-- Single primal step of scaled Bregman iteration: `x_next` globally minimizes
`bregmanInnerObj R A y α p_k` (after dropping the anchor constant at `x_k`). -/
def IsScaledBregmanStep (R : E → ℝ) (A : E →ₗ[ℝ] F) (y : F) (α : ℝ) (p_k x_next : E) : Prop :=
  ∀ x, bregmanInnerObj R A y α p_k x_next ≤ bregmanInnerObj R A y α p_k x

theorem isScaledBregmanStep_def (R : E → ℝ) (A : E →ₗ[ℝ] F) (y : F) (α : ℝ) (p_k x_next : E) :
    IsScaledBregmanStep R A y α p_k x_next ↔
      ∀ x, bregmanInnerObj R A y α p_k x_next ≤ bregmanInnerObj R A y α p_k x := Iff.rfl

@[simp, grind =] theorem isScaledBregmanStep_iff
    {R : E → ℝ} {A : E →ₗ[ℝ] F} {y : F} {α : ℝ} {p_k x_next : E} :
    IsScaledBregmanStep R A y α p_k x_next ↔
      ∀ x, bregmanInnerObj R A y α p_k x_next ≤ bregmanInnerObj R A y α p_k x := Iff.rfl

/-- Exact algebraic decomposition separating `x`-dependent terms from anchor constants:
`(1 / 2) * ‖A x - y‖ ^ 2 + α * D_R^{p_k}(x, x_k)` equals `bregmanInnerObj R A y α p_k x` plus the
`x`-independent shift `α * (⟪p_k, x_k⟫_ℝ - R x_k)`. -/
theorem half_norm_sq_add_smul_subgradBregmanDiv_eq
    (R : E → ℝ) (A : E →ₗ[ℝ] F) (y : F) (α : ℝ) (x_k p_k x : E) :
    (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 + α * Optimization.subgradBregmanDiv R p_k x x_k =
      bregmanInnerObj R A y α p_k x + α * (⟪p_k, x_k⟫_ℝ - R x_k) := by
  rw [Optimization.subgradBregmanDiv_def, bregmanInnerObj_def, inner_sub_right]; ring

/-- `Optimization.bregmanRegObj` for the scaled regularizer `z ↦ α * R z` and scaled subgradient
`α • p_k` differs from `bregmanInnerObj R A y α p_k` by `α * (⟪p_k, x_k⟫_ℝ - R x_k)`. -/
theorem bregmanRegObj_smul_eq_bregmanInnerObj_add
    (R : E → ℝ) (A : E →ₗ[ℝ] F) (y : F) (α : ℝ) (x_k p_k x : E) :
    Optimization.bregmanRegObj (fun z ↦ α * R z) A y x_k (α • p_k) x =
      bregmanInnerObj R A y α p_k x + α * (⟪p_k, x_k⟫_ℝ - R x_k) := by
  rw [Optimization.bregmanRegObj_def, Optimization.subgradBregmanDiv_smul, add_comm]
  exact half_norm_sq_add_smul_subgradBregmanDiv_eq R A y α x_k p_k x

/-- Minimizing `bregmanInnerObj R A y α p_k` is equivalent to executing a Version 1 Bregman step
`Optimization.IsBregmanStepV1` for `(fun x ↦ α * R x)` at anchor `x_k` and subgradient `α • p_k`. -/
theorem isScaledBregmanStep_iff_isBregmanStepV1
    (R : E → ℝ) (A : E →ₗ[ℝ] F) (y : F) (α : ℝ) (x_k p_k x_next : E) :
    IsScaledBregmanStep R A y α p_k x_next ↔
      Optimization.IsBregmanStepV1 (fun x ↦ α * R x) A y x_k (α • p_k) x_next := by
  rw [isScaledBregmanStep_iff, Optimization.isBregmanStepV1_iff]
  refine forall_congr' fun x ↦ ?_
  rw [bregmanRegObj_smul_eq_bregmanInnerObj_add, bregmanRegObj_smul_eq_bregmanInnerObj_add]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Primal-dual trajectory predicate for scaled Bregman iterative regularization starting at
`x 0 = 0`, `p 0 = 0` with dual update `p (k + 1) = p k - α⁻¹ • Astar (A (x (k + 1)) - y)`. -/
def IsScaledBregmanTraj (R : E → ℝ) (A : E →ₗ[ℝ] F) (Astar : F →ₗ[ℝ] E) (y : F) (α : ℝ)
    (x p : ℕ → E) : Prop :=
  x 0 = 0 ∧ p 0 = 0 ∧ ∀ k,
    IsScaledBregmanStep R A y α (p k) (x (k + 1)) ∧
      p (k + 1) = p k - α⁻¹ • Astar (A (x (k + 1)) - y)

theorem isScaledBregmanTraj_def (R : E → ℝ) (A : E →ₗ[ℝ] F) (Astar : F →ₗ[ℝ] E) (y : F) (α : ℝ)
    (x p : ℕ → E) :
    IsScaledBregmanTraj R A Astar y α x p ↔
      x 0 = 0 ∧ p 0 = 0 ∧ ∀ k,
        IsScaledBregmanStep R A y α (p k) (x (k + 1)) ∧
          p (k + 1) = p k - α⁻¹ • Astar (A (x (k + 1)) - y) := Iff.rfl

@[simp, grind =] theorem isScaledBregmanTraj_iff
    {R : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {y : F} {α : ℝ} {x p : ℕ → E} :
    IsScaledBregmanTraj R A Astar y α x p ↔
      x 0 = 0 ∧ p 0 = 0 ∧ ∀ k,
        IsScaledBregmanStep R A y α (p k) (x (k + 1)) ∧
          p (k + 1) = p k - α⁻¹ • Astar (A (x (k + 1)) - y) := Iff.rfl

/-- Exact trajectory equivalence: for `α ≠ 0`, `(x, p)` is a scaled Bregman trajectory with weight
`α` if and only if `(x, fun k ↦ α • p k)` is a Version 1 Bregman trajectory for `z ↦ α * R z`. -/
theorem isScaledBregmanTraj_iff_isBregmanTrajV1
    {R : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {y : F} {α : ℝ} (hα : α ≠ 0)
    (x p : ℕ → E) :
    IsScaledBregmanTraj R A Astar y α x p ↔
      Optimization.IsBregmanTrajV1 (fun z ↦ α * R z) A Astar y x (fun k ↦ α • p k) := by
  rw [isScaledBregmanTraj_iff, Optimization.isBregmanTrajV1_def]
  refine and_congr_right fun _ ↦ and_congr (by simp [hα]) (forall_congr' fun k ↦ ?_)
  refine and_congr (isScaledBregmanStep_iff_isBregmanStepV1 R A y α (x k) (p k) (x (k + 1))) ?_
  refine ⟨fun hp ↦ by rw [hp, smul_sub, smul_smul, mul_inv_cancel₀ hα, one_smul], fun hp ↦ ?_⟩
  have hinv : α⁻¹ • (α • p (k + 1)) = α⁻¹ • (α • p k - Astar (A (x (k + 1)) - y)) :=
    congrArg (α⁻¹ • ·) hp
  rwa [smul_sub, inv_smul_smul₀ hα, inv_smul_smul₀ hα] at hinv

/-- Positive homogeneity of Hilbert-space subdifferential membership for `0 < α`. -/
theorem smul_mem_hilbertSubdiff_smul_iff {R : E → ℝ} {α : ℝ} (hα : 0 < α) (p x : E) :
    α • p ∈ Optimization.hilbertSubdiff (fun z ↦ α * R z) x ↔
      p ∈ Optimization.hilbertSubdiff R x := by
  simp only [Optimization.mem_hilbertSubdiff_iff, real_inner_smul_left]
  exact forall_congr' fun _ ↦ by rw [← mul_add, mul_le_mul_iff_right₀ hα]

/-- Along any scaled Bregman trajectory of a convex regularizer `R` with `0 < α`, every positive
iterate satisfies `p (k + 1) ∈ Optimization.hilbertSubdiff R (x (k + 1))`. -/
theorem mem_hilbertSubdiff_succ_of_isScaledBregmanTraj
    {R : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {y : F} {α : ℝ} {x p : ℕ → E}
    (hα : 0 < α) (hR : ConvexOn ℝ Set.univ R) (hA : Optimization.IsAdjointPair A Astar)
    (htraj : IsScaledBregmanTraj R A Astar y α x p) (k : ℕ) :
    p (k + 1) ∈ Optimization.hilbertSubdiff R (x (k + 1)) :=
  (smul_mem_hilbertSubdiff_smul_iff hα (p (k + 1)) (x (k + 1))).mp <|
    Optimization.mem_hilbertSubdiff_succ_of_isBregmanTrajV1 (hR.smul hα.le) hA
      ((isScaledBregmanTraj_iff_isBregmanTrajV1 hα.ne' x p).mp htraj) k

/-- Along any scaled Bregman trajectory of a convex regularizer `R` with `0 < α` and
`0 ∈ Optimization.hilbertSubdiff R 0`, every iterate `k` satisfies
`p k ∈ Optimization.hilbertSubdiff R (x k)`. -/
theorem mem_hilbertSubdiff_of_isScaledBregmanTraj
    {R : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {y : F} {α : ℝ} {x p : ℕ → E}
    (hα : 0 < α) (hR : ConvexOn ℝ Set.univ R) (h0 : 0 ∈ Optimization.hilbertSubdiff R 0)
    (hA : Optimization.IsAdjointPair A Astar)
    (htraj : IsScaledBregmanTraj R A Astar y α x p) (k : ℕ) :
    p k ∈ Optimization.hilbertSubdiff R (x k) := by
  cases k with
  | zero => rwa [htraj.1, htraj.2.1]
  | succ k => exact mem_hilbertSubdiff_succ_of_isScaledBregmanTraj hα hR hA htraj k

/-- Monotone residual decay along a scaled Bregman trajectory: for `0 < α`, convex `R`, and
`0 ∈ Optimization.hilbertSubdiff R 0`, `k ↦ ‖A (x k) - y‖` is antitone. -/
theorem antitone_residual_norm_of_isScaledBregmanTraj
    {R : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {y : F} {α : ℝ} {x p : ℕ → E}
    (hα : 0 < α) (hR : ConvexOn ℝ Set.univ R) (h0 : 0 ∈ Optimization.hilbertSubdiff R 0)
    (hA : Optimization.IsAdjointPair A Astar)
    (htraj : IsScaledBregmanTraj R A Astar y α x p) :
    Antitone (fun k ↦ ‖A (x k) - y‖) := by
  have h0' : (0 : E) ∈ Optimization.hilbertSubdiff (fun z ↦ α * R z) 0 := by
    simpa using (smul_mem_hilbertSubdiff_smul_iff hα 0 0).mpr h0
  exact Optimization.antitone_residual_norm_of_isBregmanTrajV1 (hR.smul hα.le) h0' hA
    ((isScaledBregmanTraj_iff_isBregmanTrajV1 hα.ne' x p).mp htraj)

/-- Monotone Bregman-distance decay toward any exact solution `A xStar = y` along a scaled Bregman
trajectory. -/
theorem antitone_subgradBregmanDiv_of_isScaledBregmanTraj
    {R : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {y : F} {α : ℝ} {x p : ℕ → E} {xStar : E}
    (hα : 0 < α) (hR : ConvexOn ℝ Set.univ R) (h0 : 0 ∈ Optimization.hilbertSubdiff R 0)
    (hA : Optimization.IsAdjointPair A Astar)
    (htraj : IsScaledBregmanTraj R A Astar y α x p) (hexact : A xStar = y) :
    Antitone (fun k ↦ Optimization.subgradBregmanDiv R (p k) xStar (x k)) := by
  have h0' : (0 : E) ∈ Optimization.hilbertSubdiff (fun z ↦ α * R z) 0 := by
    simpa using (smul_mem_hilbertSubdiff_smul_iff hα 0 0).mpr h0
  have hanti := Optimization.antitone_subgradBregmanDiv_to_exact_sol (hR.smul hα.le) h0' hA
    ((isScaledBregmanTraj_iff_isBregmanTrajV1 hα.ne' x p).mp htraj) hexact
  intro i j hij
  have hstep : Optimization.subgradBregmanDiv (fun z ↦ α * R z) (α • p j) xStar (x j) ≤
      Optimization.subgradBregmanDiv (fun z ↦ α * R z) (α • p i) xStar (x i) := hanti hij
  rw [Optimization.subgradBregmanDiv_smul, Optimization.subgradBregmanDiv_smul] at hstep
  exact (mul_le_mul_iff_right₀ hα).mp hstep

/-- Sharp quantitative $O(1/N)$ squared residual convergence rate along a scaled Bregman trajectory
when `A xStar = y` and `1 ≤ N`:
`‖A (x N) - y‖ ^ 2 ≤ (α / N) * Optimization.subgradBregmanDiv R (p 0) xStar (x 0)`. -/
theorem residual_norm_sq_le_mul_div_of_isScaledBregmanTraj
    {R : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {y : F} {α : ℝ} {x p : ℕ → E} {xStar : E}
    (hα : 0 < α) (hR : ConvexOn ℝ Set.univ R) (h0 : 0 ∈ Optimization.hilbertSubdiff R 0)
    (hA : Optimization.IsAdjointPair A Astar)
    (htraj : IsScaledBregmanTraj R A Astar y α x p) (hexact : A xStar = y)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖A (x N) - y‖ ^ 2 ≤ (α / N) * Optimization.subgradBregmanDiv R (p 0) xStar (x 0) := by
  have h0' : (0 : E) ∈ Optimization.hilbertSubdiff (fun z ↦ α * R z) 0 := by
    simpa using (smul_mem_hilbertSubdiff_smul_iff hα 0 0).mpr h0
  have hrate := Optimization.residual_norm_sq_le_div_of_exact_sol (hR.smul hα.le) h0' hA
    ((isScaledBregmanTraj_iff_isBregmanTrajV1 hα.ne' x p).mp htraj) hexact
    (lt_of_lt_of_le Nat.zero_lt_one hN)
  rw [htraj.1, htraj.2.1, Optimization.subgradBregmanDiv_zero_subgrad]
  exact hrate.trans_eq (by ring)

/-- Quantitative $O(1/N)$ squared residual bound with factor `2 * α / N` for any exact solution
`A xStar = y` and `1 ≤ N`. -/
theorem residual_norm_sq_le_two_mul_div_of_isScaledBregmanTraj
    {R : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {y : F} {α : ℝ} {x p : ℕ → E} {xStar : E}
    (hα : 0 < α) (hR : ConvexOn ℝ Set.univ R) (h0 : 0 ∈ Optimization.hilbertSubdiff R 0)
    (hA : Optimization.IsAdjointPair A Astar)
    (htraj : IsScaledBregmanTraj R A Astar y α x p) (hexact : A xStar = y)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖A (x N) - y‖ ^ 2 ≤ (2 * α / N) * Optimization.subgradBregmanDiv R (p 0) xStar (x 0) := by
  have hsharp := residual_norm_sq_le_mul_div_of_isScaledBregmanTraj hα hR h0 hA htraj hexact hN
  have hp0 : p 0 ∈ Optimization.hilbertSubdiff R (x 0) := by rwa [htraj.1, htraj.2.1]
  have hnn := Optimization.subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff (u := xStar) hp0
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
  exact hsharp.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith) hN_pos.le) hnn)

/-- Version 2 ("add-back-the-residual") trajectory induced by any scaled Bregman trajectory. -/
theorem isBregmanTrajV2_of_isScaledBregmanTraj
    {R : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {y : F} {α : ℝ} {x p : ℕ → E}
    (hα : α ≠ 0) (hA : Optimization.IsAdjointPair A Astar)
    (htraj : IsScaledBregmanTraj R A Astar y α x p) :
    Optimization.IsBregmanTrajV2 (fun z ↦ α * R z) A y x (Optimization.bregmanAddBack A y x) :=
  Optimization.isBregmanTrajV2_of_isBregmanTrajV1 hA
    ((isScaledBregmanTraj_iff_isBregmanTrajV1 hα x p).mp htraj)

/-- Version 2 add-back subgradient representation: along any scaled Bregman trajectory with `α ≠ 0`
and any sequence `bSeq` obeying `bSeq 0 = 0` and `bSeq (k + 1) = y + (bSeq k - A (x k))` (such as
`Optimization.bregmanAddBack A y x`), `p k = α⁻¹ • Astar (bSeq k - A (x k))`. -/
theorem scaledBregman_subgrad_eq_inv_smul_adjoint_residual
    {R : E → ℝ} {A : E →ₗ[ℝ] F} {Astar : F →ₗ[ℝ] E} {y : F} {α : ℝ} {x p : ℕ → E}
    {bSeq : ℕ → F} (hα : α ≠ 0) (htraj : IsScaledBregmanTraj R A Astar y α x p)
    (hb0 : bSeq 0 = 0) (hb_step : ∀ k, bSeq (k + 1) = y + (bSeq k - A (x k))) (k : ℕ) :
    p k = α⁻¹ • Astar (bSeq k - A (x k)) := by
  have hV1 := (isScaledBregmanTraj_iff_isBregmanTrajV1 hα x p).mp htraj
  have hsub := Optimization.bregman_subgrad_eq_adjoint_residual (p := fun j ↦ α • p j)
    hV1.1 hV1.2.1 hb0 (fun j ↦ (hV1.2.2 j).2) hb_step k
  have hinv : α⁻¹ • (α • p k) = α⁻¹ • Astar (bSeq k - A (x k)) := congrArg (α⁻¹ • ·) hsub
  rwa [inv_smul_smul₀ hα] at hinv

/-- Matrix specialization on `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`: along any
scaled Bregman trajectory for sensitivity matrix `J` (`A = J.toEuclideanLin`,
`Astar = Jᵀ.toEuclideanLin`) with `α ≠ 0`, every scaled subgradient `α • WithLp.ofLp (p k)` lies in
the range of `Jᵀ.mulVec`. -/
theorem matrixScaledBregman_subgrad_range {m n : ℕ}
    {R : EuclideanSpace ℝ (Fin n) → ℝ} (J : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : α ≠ 0)
    {x p : ℕ → EuclideanSpace ℝ (Fin n)}
    (htraj : IsScaledBregmanTraj R J.toEuclideanLin Jᵀ.toEuclideanLin y α x p) (k : ℕ) :
    α • WithLp.ofLp (p k) =
      Jᵀ *ᵥ (WithLp.ofLp (Optimization.bregmanAddBack J.toEuclideanLin y x k) -
        J *ᵥ WithLp.ofLp (x k)) := by
  have hp := scaledBregman_subgrad_eq_inv_smul_adjoint_residual hα htraj
    (Optimization.bregmanAddBack_zero J.toEuclideanLin y x)
    (Optimization.bregmanAddBack_succ J.toEuclideanLin y x) k
  have hsmul : α • p k = Jᵀ.toEuclideanLin
      (Optimization.bregmanAddBack J.toEuclideanLin y x k - J.toEuclideanLin (x k)) := by
    rw [hp, smul_inv_smul₀ hα]
  exact congrArg WithLp.ofLp hsmul

/-- Matrix specialization of scaled Bregman regularization guarantees for sensitivity matrix
`J : Matrix (Fin m) (Fin n) ℝ` via `Optimization.isAdjointPair_toEuclideanLin_transpose`. -/
theorem matrixScaledBregman_regularization {m n : ℕ}
    {R : EuclideanSpace ℝ (Fin n) → ℝ} (J : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α : ℝ} {x p : ℕ → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hR : ConvexOn ℝ Set.univ R) (h0 : 0 ∈ Optimization.hilbertSubdiff R 0)
    (htraj : IsScaledBregmanTraj R J.toEuclideanLin Jᵀ.toEuclideanLin y α x p)
    (hexact : J.toEuclideanLin xStar = y) :
    (∀ k, p k ∈ Optimization.hilbertSubdiff R (x k)) ∧
      Antitone (fun k ↦ ‖J.toEuclideanLin (x k) - y‖) ∧
      Antitone (fun k ↦ Optimization.subgradBregmanDiv R (p k) xStar (x k)) ∧
      ∀ N, 1 ≤ N →
        ‖J.toEuclideanLin (x N) - y‖ ^ 2 ≤
          (2 * α / N) * Optimization.subgradBregmanDiv R (p 0) xStar (x 0) := by
  have hA := Optimization.isAdjointPair_toEuclideanLin_transpose J
  exact ⟨mem_hilbertSubdiff_of_isScaledBregmanTraj hα hR h0 hA htraj,
    antitone_residual_norm_of_isScaledBregmanTraj hα hR h0 hA htraj,
    antitone_subgradBregmanDiv_of_isScaledBregmanTraj hα hR h0 hA htraj hexact,
    fun _ hN ↦ residual_norm_sq_le_two_mul_div_of_isScaledBregmanTraj hα hR h0 hA htraj hexact hN⟩

end ScaledBregman

/-! ### 2. Soft Thresholding and Repaired Inner Forward-Backward Algorithm -/

section InnerForwardBackward

/-- Scalar soft-thresholding formula `Real.sign η * max 0 (|η| - β)` in sign-magnitude form. -/
noncomputable def paperSoftThreshold (β η : ℝ) : ℝ := Real.sign η * max 0 (|η| - β)

theorem paperSoftThreshold_def (β η : ℝ) :
    paperSoftThreshold β η = Real.sign η * max 0 (|η| - β) := rfl

@[simp, grind =] theorem paperSoftThreshold_zero_right (β : ℝ) : paperSoftThreshold β 0 = 0 := by
  simp [paperSoftThreshold_def]

@[simp, grind =] theorem paperSoftThreshold_neg (β η : ℝ) :
    paperSoftThreshold β (-η) = -paperSoftThreshold β η := by
  rw [paperSoftThreshold_def, paperSoftThreshold_def, Real.sign_neg, abs_neg, neg_mul]

/-- For every nonnegative threshold `0 ≤ β` and input `η : ℝ`, the sign-magnitude formula
`paperSoftThreshold β η` agrees identically with `Real.softThreshold β η`. -/
theorem paperSoftThreshold_eq_softThreshold {β : ℝ} (hβ : 0 ≤ β) (η : ℝ) :
    paperSoftThreshold β η = Real.softThreshold β η := by
  rw [paperSoftThreshold_def]
  rcases le_or_gt |η| β with habs | habs
  · rw [max_eq_left (by linarith), mul_zero, Real.softThreshold_of_abs_le habs]
  · rcases lt_abs.mp habs with hpos | hneg
    · have hη_pos : 0 < η := lt_of_le_of_lt hβ hpos
      rw [Real.sign_of_pos hη_pos, one_mul, abs_of_pos hη_pos, max_eq_right (by linarith),
        Real.softThreshold_of_ge hβ hpos.le]
    · have hη_neg : η < 0 := by linarith
      rw [Real.sign_of_neg hη_neg, abs_of_neg hη_neg, max_eq_right (by linarith),
        Real.softThreshold_of_le_neg hβ (by linarith)]; ring

/-- Finite-dimensional $\ell_1$ inner Bregman subproblem objective on `Fin n → ℝ`:
`x ↦ (1 / 2) * Matrix.vecL2NormSq (J *ᵥ x - y) + α * Matrix.vecL1Norm x - α * dotProduct p x`. -/
noncomputable def bregmanInnerL1Obj {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (p : Fin n → ℝ) (α : ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.vecL2NormSq (J *ᵥ x - y) + α * Matrix.vecL1Norm x - α * dotProduct p x

theorem bregmanInnerL1Obj_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (p : Fin n → ℝ) (α : ℝ) (x : Fin n → ℝ) :
    bregmanInnerL1Obj J y p α x =
      (1 / 2 : ℝ) * Matrix.vecL2NormSq (J *ᵥ x - y) + α * Matrix.vecL1Norm x -
        α * dotProduct p x := rfl

/-- Exact agreement between `bregmanInnerL1Obj` on `Fin n → ℝ` and `bregmanInnerObj` on
`EuclideanSpace ℝ (Fin n)` with `R(v) = ∑ i, |v i|` and `A = J.toEuclideanLin`. -/
theorem bregmanInnerL1Obj_eq_bregmanInnerObj {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (p x : Fin n → ℝ) (α : ℝ) :
    bregmanInnerL1Obj J y p α x =
      bregmanInnerObj (fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ i, |v i|) J.toEuclideanLin
        (WithLp.toLp 2 y) α (WithLp.toLp 2 p) (WithLp.toLp 2 x) := by
  rw [bregmanInnerL1Obj_def, Matrix.vecL1Norm_def, bregmanInnerObj_def,
    EuclideanSpace.real_norm_sq_eq, Matrix.vecL2NormSq_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_sub, Pi.sub_apply, star_trivial, dotProduct_comm x p]

/-- Global minimizer predicate for the finite-dimensional $\ell_1$ inner Bregman subproblem. -/
def IsBregmanInnerL1Min {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (p : Fin n → ℝ)
    (α : ℝ) (xStar : Fin n → ℝ) : Prop :=
  ∀ x, bregmanInnerL1Obj J y p α xStar ≤ bregmanInnerL1Obj J y p α x

theorem isBregmanInnerL1Min_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (p : Fin n → ℝ) (α : ℝ) (xStar : Fin n → ℝ) :
    IsBregmanInnerL1Min J y p α xStar ↔
      ∀ x, bregmanInnerL1Obj J y p α xStar ≤ bregmanInnerL1Obj J y p α x := Iff.rfl

@[simp, grind =] theorem isBregmanInnerL1Min_iff
    {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} {p : Fin n → ℝ} {α : ℝ}
    {xStar : Fin n → ℝ} :
    IsBregmanInnerL1Min J y p α xStar ↔
      ∀ x, bregmanInnerL1Obj J y p α xStar ≤ bregmanInnerL1Obj J y p α x := Iff.rfl

/-- Repaired inner forward-backward splitting operator for the $\ell_1$ Bregman subproblem:
`S_{γ α}(((I - γ Jᵀ J) *ᵥ x) + γ • (Jᵀ *ᵥ y + α • p))`, retaining the factor `α` on `p`. -/
noncomputable def bregmanInnerFBStep {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (p : Fin n → ℝ) (α γ : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  Optimization.vecSoftThreshold (fun _ ↦ γ * α)
    (((1 : Matrix (Fin n) (Fin n) ℝ) - γ • (Jᵀ * J)) *ᵥ x + γ • (Jᵀ *ᵥ y + α • p))

theorem bregmanInnerFBStep_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (p : Fin n → ℝ) (α γ : ℝ) (x : Fin n → ℝ) :
    bregmanInnerFBStep J y p α γ x =
      Optimization.vecSoftThreshold (fun _ ↦ γ * α)
        (((1 : Matrix (Fin n) (Fin n) ℝ) - γ • (Jᵀ * J)) *ᵥ x + γ • (Jᵀ *ᵥ y + α • p)) := rfl

private lemma forwardStep_eq_sub_grad {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (p : Fin n → ℝ) (α γ : ℝ) (x : Fin n → ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) - γ • (Jᵀ * J)) *ᵥ x + γ • (Jᵀ *ᵥ y + α • p) =
      x - γ • (Jᵀ *ᵥ (J *ᵥ x - y) - α • p) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_sub]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Gradient-step representation of `bregmanInnerFBStep`: the forward argument equals
`x - γ • (Jᵀ *ᵥ (J *ᵥ x - y) - α • p)`. -/
theorem bregmanInnerFBStep_eq_vecSoftThreshold_grad {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (p : Fin n → ℝ) (α γ : ℝ) (x : Fin n → ℝ) :
    bregmanInnerFBStep J y p α γ x =
      Optimization.vecSoftThreshold (fun _ ↦ γ * α) (x - γ • (Jᵀ *ᵥ (J *ᵥ x - y) - α • p)) := by
  rw [bregmanInnerFBStep_def, forwardStep_eq_sub_grad]

private lemma vecL2NormSq_sub_symm {k : ℕ} (u v : Fin k → ℝ) :
    Matrix.vecL2NormSq (u - v) = Matrix.vecL2NormSq (v - u) := by
  simpa only [neg_sub] using (Matrix.vecL2NormSq_neg (u - v)).symm

private lemma vecL2NormSq_sub_expand {k : ℕ} (u v : Fin k → ℝ) :
    Matrix.vecL2NormSq (u - v) =
      Matrix.vecL2NormSq u - 2 * dotProduct u v + Matrix.vecL2NormSq v := by
  simp only [Matrix.vecL2NormSq_def, Pi.sub_apply, dotProduct, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_transpose_mulVec_eq {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) :
    dotProduct (Jᵀ *ᵥ v) u = dotProduct v (J *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bregmanInnerL1Obj_sub_eq {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (p : Fin n → ℝ) (α : ℝ) (x x' : Fin n → ℝ) :
    bregmanInnerL1Obj J y p α x' - bregmanInnerL1Obj J y p α x =
      dotProduct (Jᵀ *ᵥ (J *ᵥ x - y) - α • p) (x' - x) +
        (1 / 2 : ℝ) * Matrix.vecL2NormSq (J *ᵥ (x' - x)) +
        α * ((∑ i, |x' i|) - ∑ i, |x i|) := by
  have hJ : Matrix.vecL2NormSq (J *ᵥ x' - y) - Matrix.vecL2NormSq (J *ᵥ x - y) =
      2 * dotProduct (Jᵀ *ᵥ (J *ᵥ x - y)) (x' - x) + Matrix.vecL2NormSq (J *ᵥ (x' - x)) := by
    have hsplit : J *ᵥ x' - y = (J *ᵥ x - y) - -(J *ᵥ (x' - x)) := by
      rw [Matrix.mulVec_sub]; ext i; simp
    rw [hsplit, vecL2NormSq_sub_expand, Matrix.vecL2NormSq_neg, dotProduct_neg,
      ← dotProduct_transpose_mulVec_eq]; ring
  rw [bregmanInnerL1Obj_def, bregmanInnerL1Obj_def, Matrix.vecL1Norm_def, Matrix.vecL1Norm_def,
    sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_sub p x' x]
  linarith [hJ, show α * (p ⬝ᵥ x' - p ⬝ᵥ x) = α * (p ⬝ᵥ x') - α * (p ⬝ᵥ x) by ring,
    show α * ((∑ i, |x' i|) - ∑ i, |x i|) = α * (∑ i, |x' i|) - α * (∑ i, |x i|) by ring]

/-- Unique proximal-minimization characterization of `bregmanInnerFBStep` for `0 < γ`, `0 ≤ α`. -/
theorem proximal_le_forall_iff_eq_bregmanInnerFBStep {m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (p : Fin n → ℝ)
    {α γ : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α) (x zHat : Fin n → ℝ) :
    (∀ z : Fin n → ℝ,
        α * (∑ i, |zHat i|) +
            (1 / (2 * γ)) * Matrix.vecL2NormSq (zHat - (x - γ • (Jᵀ *ᵥ (J *ᵥ x - y) - α • p))) ≤
          α * (∑ i, |z i|) +
            (1 / (2 * γ)) * Matrix.vecL2NormSq (z - (x - γ • (Jᵀ *ᵥ (J *ᵥ x - y) - α • p)))) ↔
      zHat = bregmanInnerFBStep J y p α γ x := by
  let u : Fin n → ℝ := x - γ • (Jᵀ *ᵥ (J *ᵥ x - y) - α • p)
  have hτ : ∀ _ : Fin n, 0 ≤ γ * α := fun _ ↦ mul_nonneg hγ.le hα
  have hscale : ∀ z : Fin n → ℝ,
      γ * (α * (∑ i, |z i|) + (1 / (2 * γ)) * Matrix.vecL2NormSq (z - u)) =
        (1 / 2 : ℝ) * Matrix.vecL2NormSq (u - z) + ∑ i, (γ * α) * |z i| := fun z ↦ by
    rw [vecL2NormSq_sub_symm z u, mul_add, ← mul_assoc, ← mul_assoc,
      show γ * (1 / (2 * γ)) = (1 / 2 : ℝ) by field_simp [hγ.ne'], Finset.mul_sum, add_comm]
  rw [bregmanInnerFBStep_eq_vecSoftThreshold_grad,
    ← Optimization.proximal_le_forall_iff_eq_vecSoftThreshold hτ u zHat]
  exact forall_congr' fun z ↦ by rw [← mul_le_mul_iff_right₀ hγ, hscale zHat, hscale z]

/-- Exact fixed-point optimality characterization: for `0 < γ` and `0 ≤ α`, `xStar` fixes
`bregmanInnerFBStep J y p α γ` if and only if `xStar` globally minimizes `bregmanInnerL1Obj`. -/
theorem bregmanInnerFBStep_eq_iff_isBregmanInnerL1Min {m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (p : Fin n → ℝ)
    {α γ : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α) (xStar : Fin n → ℝ) :
    bregmanInnerFBStep J y p α γ xStar = xStar ↔ IsBregmanInnerL1Min J y p α xStar := by
  let g : Fin n → ℝ := Jᵀ *ᵥ (J *ᵥ xStar - y) - α • p
  let u : Fin n → ℝ := xStar - γ • g
  have hτ : ∀ _ : Fin n, 0 ≤ γ * α := fun _ ↦ mul_nonneg hγ.le hα
  have hquad_u : ∀ x : Fin n → ℝ,
      (1 / 2 : ℝ) * Matrix.vecL2NormSq (u - x) - (1 / 2 : ℝ) * Matrix.vecL2NormSq (u - xStar) =
        γ * dotProduct g (x - xStar) + (1 / 2 : ℝ) * Matrix.vecL2NormSq (x - xStar) := fun x ↦ by
    rw [show u - xStar = -(γ • g) by ext i; simp [u],
      show u - x = -(γ • g) - (x - xStar) by ext i; simp [u]; ring,
      vecL2NormSq_sub_expand, Matrix.vecL2NormSq_neg, neg_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  have hsum : ∀ x : Fin n → ℝ, ∑ i, (γ * α) * |x i| = γ * (α * ∑ i, |x i|) := fun x ↦ by
    rw [← Finset.mul_sum, mul_assoc]
  constructor
  · intro hfix x
    rw [bregmanInnerFBStep_eq_vecSoftThreshold_grad] at hfix
    have hgap := Optimization.proximal_gap_vecSoftThreshold hτ u x
    rw [show Optimization.vecSoftThreshold (fun _ ↦ γ * α) u = xStar from hfix,
      hsum xStar, hsum x] at hgap
    have hdir : 0 ≤ dotProduct g (x - xStar) + α * ((∑ i, |x i|) - ∑ i, |xStar i|) :=
      nonneg_of_mul_nonneg_right (by linarith [hquad_u x]) hγ
    linarith [bregmanInnerL1Obj_sub_eq J y p α xStar x,
      mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (Matrix.vecL2NormSq_nonneg (J *ᵥ (x - xStar)))]
  · intro hmin
    have hdir : ∀ x : Fin n → ℝ,
        0 ≤ dotProduct g (x - xStar) + α * ((∑ i, |x i|) - ∑ i, |xStar i|) := fun x ↦ by
      set D : ℝ := dotProduct g (x - xStar) + α * ((∑ i, |x i|) - ∑ i, |xStar i|)
      set Q : ℝ := (1 / 2 : ℝ) * Matrix.vecL2NormSq (J *ᵥ (x - xStar))
      have hQ_nn : 0 ≤ Q := mul_nonneg (by positivity) (Matrix.vecL2NormSq_nonneg _)
      have hray : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ D + s * Q := fun s hs_pos hs_le ↦ by
        let xs : Fin n → ℝ := xStar + s • (x - xStar)
        have hexp := bregmanInnerL1Obj_sub_eq J y p α xStar xs
        rw [show xs - xStar = s • (x - xStar) by ext i; simp [xs], dotProduct_smul, smul_eq_mul,
          Matrix.mulVec_smul, Matrix.vecL2NormSq_smul] at hexp
        have hl1 : (∑ i, |xs i|) - (∑ i, |xStar i|) ≤ s * ((∑ i, |x i|) - ∑ i, |xStar i|) := by
          have hle : ∑ i, |xs i| ≤ (1 - s) * (∑ i, |xStar i|) + s * ∑ i, |x i| := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [show xs i = (1 - s) * xStar i + s * x i by
              simp only [xs, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring]
            exact (abs_add_le _ _).trans_eq
              (by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hs_pos.le])
          linarith
        have hmul_l1 := mul_le_mul_of_nonneg_left hl1 hα
        have hs_eq : s * (D + s * Q) = s * dotProduct g (x - xStar) +
            (1 / 2 : ℝ) * (s ^ 2 * Matrix.vecL2NormSq (J *ᵥ (x - xStar))) +
            α * (s * ((∑ i, |x i|) - ∑ i, |xStar i|)) := by dsimp only [D, Q]; ring
        exact nonneg_of_mul_nonneg_right (by linarith [sub_nonneg.mpr (hmin xs)]) hs_pos
      by_contra hD_neg; push Not at hD_neg
      let s₀ : ℝ := min 1 ((-D) / (2 * (Q + 1)))
      have hmulQ : s₀ * Q ≤ (-D) / 2 := calc
        s₀ * Q ≤ ((-D) / (2 * (Q + 1))) * Q := mul_le_mul_of_nonneg_right (min_le_right _ _) hQ_nn
        _ ≤ ((-D) / (2 * (Q + 1))) * (Q + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by linarith))
        _ = (-D) / 2 := by field_simp [show Q + 1 ≠ 0 by linarith]
      linarith [hray s₀ (lt_min zero_lt_one (div_pos (by linarith) (by linarith)))
        (min_le_left _ _)]
    symm; rw [bregmanInnerFBStep_eq_vecSoftThreshold_grad]
    refine (Optimization.proximal_le_forall_iff_eq_vecSoftThreshold hτ u xStar).mp fun x ↦ ?_
    rw [hsum xStar, hsum x]
    nlinarith [hquad_u x, hdir x, Matrix.vecL2NormSq_nonneg (x - xStar)]

/-- Bridge from `bregmanInnerFBStep` to `Optimization.tikhonovIstaStep` whenever `α • p = Jᵀ *ᵥ r`
(which holds automatically at every outer Bregman step via `matrixScaledBregman_subgrad_range`). -/
theorem bregmanInnerFBStep_eq_tikhonovIstaStep {m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) (y r : Fin m → ℝ) (p : Fin n → ℝ) (α γ : ℝ)
    (hp : α • p = Jᵀ *ᵥ r) (x : Fin n → ℝ) :
    bregmanInnerFBStep J y p α γ x =
      Optimization.tikhonovIstaStep J (y + r) (0 : Matrix (Fin 0) (Fin n) ℝ) 0 0
        (fun _ ↦ α) γ x := by
  have hτ : (fun _ : Fin n ↦ γ * α) = γ • (fun _ : Fin n ↦ α) := by
    ext; simp [Pi.smul_apply, smul_eq_mul]
  have hgrad : Jᵀ *ᵥ (J *ᵥ x - y) - α • p = Jᵀ *ᵥ (J *ᵥ x - (y + r)) := by
    rw [hp, ← Matrix.mulVec_sub]; congr 1; ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [bregmanInnerFBStep_eq_vecSoftThreshold_grad, Optimization.tikhonovIstaStep_def,
    Optimization.tikhonovSmoothGrad_zero_kappa, hτ, hgrad]

private lemma bregmanInnerL1Obj_sub_weightedLassoObj_add {m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) (y r : Fin m → ℝ) (p : Fin n → ℝ) (α : ℝ)
    (hp : α • p = Jᵀ *ᵥ r) (x : Fin n → ℝ) :
    bregmanInnerL1Obj J y p α x - Optimization.weightedLassoObj J (y + r) (fun _ ↦ α) x =
      -dotProduct y r - (1 / 2 : ℝ) * Matrix.vecL2NormSq r := by
  have hnorm : Matrix.vecL2NormSq (y + r - J *ᵥ x) =
      Matrix.vecL2NormSq (J *ᵥ x - y) - 2 * dotProduct (J *ᵥ x - y) r +
        Matrix.vecL2NormSq r := by
    rw [vecL2NormSq_sub_symm (y + r) (J *ᵥ x),
      show J *ᵥ x - (y + r) = (J *ᵥ x - y) - r by ext i; simp; ring]
    exact vecL2NormSq_sub_expand (J *ᵥ x - y) r
  have hdot : dotProduct (J *ᵥ x - y) r = α * dotProduct p x - dotProduct y r := by
    rw [sub_dotProduct, dotProduct_comm (J *ᵥ x) r, ← dotProduct_transpose_mulVec_eq, ← hp,
      smul_dotProduct, smul_eq_mul]
  rw [bregmanInnerL1Obj_def, Matrix.vecL1Norm_def, Optimization.weightedLassoObj_def,
    ← Finset.mul_sum, hnorm, hdot]
  ring

/-- Unconditional inner-loop convergence theorem: for `0 < α`, `0 < γ`, `0 < L`, `γ * L < 2`,
operator norm bound `∀ u, Matrix.vecL2NormSq (J *ᵥ u) ≤ L * Matrix.vecL2NormSq u`, and dual range
condition `α • p = Jᵀ *ᵥ r`, the iterates `(bregmanInnerFBStep J y p α γ)^[l] x₀` converge to a
global minimizer of the $\ell_1$ inner Bregman subproblem. -/
theorem exists_isBregmanInnerL1Min_and_tendsto_bregmanInnerFBStep {m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) (y r : Fin m → ℝ) (p : Fin n → ℝ)
    {α γ L : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hL : 0 < L) (hγL : γ * L < 2)
    (hLip : ∀ u : Fin n → ℝ, Matrix.vecL2NormSq (J *ᵥ u) ≤ L * Matrix.vecL2NormSq u)
    (hp : α • p = Jᵀ *ᵥ r) (x₀ : Fin n → ℝ) :
    ∃ xStar : Fin n → ℝ, IsBregmanInnerL1Min J y p α xStar ∧
      Tendsto (fun l ↦ (bregmanInnerFBStep J y p α γ)^[l] x₀) atTop (nhds xStar) := by
  have hLip0 : ∀ u : Fin n → ℝ,
      Matrix.vecL2NormSq (J *ᵥ u) +
          (0 : ℝ) * Matrix.vecL2NormSq ((0 : Matrix (Fin 0) (Fin n) ℝ) *ᵥ u) ≤
        L * Matrix.vecL2NormSq u := fun u ↦ by simpa using hLip u
  obtain ⟨xStar, hxStar_min, hxStar_tendsto⟩ :=
    Optimization.exists_isTikhonovWeightedLassoMin_and_tendsto_tikhonovIstaStep_of_pos_weight
      (A := J) (y := y + r) (W := (0 : Matrix (Fin 0) (Fin n) ℝ)) (d := 0) (κ := 0)
      (t := γ) (L := L) (w := fun _ ↦ α) le_rfl (fun _ ↦ hα) hγ hL hγL hLip0 x₀
  have hLasso : Optimization.IsWeightedLassoMin J (y + r) (fun _ ↦ α) xStar :=
    Optimization.isTikhonovWeightedLassoMin_zero_kappa_iff.mp hxStar_min
  have hInnerMin : IsBregmanInnerL1Min J y p α xStar := fun x ↦ by
    linarith [bregmanInnerL1Obj_sub_weightedLassoObj_add J y r p α hp xStar,
      bregmanInnerL1Obj_sub_weightedLassoObj_add J y r p α hp x, hLasso x]
  rw [← funext (bregmanInnerFBStep_eq_tikhonovIstaStep J y r p α γ hp)] at hxStar_tendsto
  exact ⟨xStar, hInnerMin, hxStar_tendsto⟩

/-- Step size `γ = (99 / 100) / L` (`0.99 / ‖Jᵀ J‖`) used in the numerical implementation. -/
noncomputable def paperStepSize (L : ℝ) : ℝ := (99 / 100 : ℝ) / L

theorem paperStepSize_def (L : ℝ) : paperStepSize L = (99 / 100 : ℝ) / L := rfl

/-- Positivity of `paperStepSize L` whenever `0 < L`. -/
theorem paperStepSize_pos {L : ℝ} (hL : 0 < L) : 0 < paperStepSize L := by
  rw [paperStepSize_def]; positivity

/-- Stability bound `paperStepSize L * L < 2` whenever `0 < L`. -/
theorem paperStepSize_mul_lt_two {L : ℝ} (hL : 0 < L) : paperStepSize L * L < 2 := by
  rw [paperStepSize_def, div_mul_cancel₀ _ hL.ne']; norm_num

/-- Inner-loop convergence under `paperStepSize L` at every outer step `k` of a matrix scaled
Bregman trajectory (with no auxiliary range assumption needed on `p k`). -/
theorem tendsto_bregmanInnerFBStep_of_matrixScaledBregmanTraj {m n : ℕ}
    {R : EuclideanSpace ℝ (Fin n) → ℝ} (J : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α L : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hLip : ∀ u : Fin n → ℝ, Matrix.vecL2NormSq (J *ᵥ u) ≤ L * Matrix.vecL2NormSq u)
    {x p : ℕ → EuclideanSpace ℝ (Fin n)}
    (htraj : IsScaledBregmanTraj R J.toEuclideanLin Jᵀ.toEuclideanLin y α x p)
    (k : ℕ) (x₀ : Fin n → ℝ) :
    ∃ xStar : Fin n → ℝ,
      IsBregmanInnerL1Min J (WithLp.ofLp y) (WithLp.ofLp (p k)) α xStar ∧
      Tendsto (fun l ↦ (bregmanInnerFBStep J (WithLp.ofLp y) (WithLp.ofLp (p k))
        α (paperStepSize L))^[l] x₀) atTop (nhds xStar) :=
  exists_isBregmanInnerL1Min_and_tendsto_bregmanInnerFBStep J (WithLp.ofLp y)
    (WithLp.ofLp (Optimization.bregmanAddBack J.toEuclideanLin y x k) - J *ᵥ WithLp.ofLp (x k))
    (WithLp.ofLp (p k)) hα (paperStepSize_pos hL) hL (paperStepSize_mul_lt_two hL) hLip
    (matrixScaledBregman_subgrad_range J y hα.ne' htraj k) x₀

private lemma convexOn_euclidean_l1 (n : ℕ) :
    ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ i, |v i|) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply]
  exact Finset.sum_le_sum fun i _ ↦ (abs_add_le _ _).trans_eq
    (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

private lemma zero_mem_hilbertSubdiff_euclidean_l1 (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      Optimization.hilbertSubdiff (fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ i, |v i|) 0 := by
  rw [Optimization.zero_mem_hilbertSubdiff_iff]
  intro u
  simp only [WithLp.ofLp_zero, Pi.zero_apply, abs_zero, Finset.sum_const_zero]
  exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i)

/-- Unconditional existence of an outer-loop $\ell_1$ scaled Bregman trajectory for any real
sensitivity matrix `J : Matrix (Fin m) (Fin n) ℝ`, data `y : EuclideanSpace ℝ (Fin m)`, and
positive regularization weight `0 < α`, constructed coherently by taking the canonical inner
forward-backward limit at each outer step while maintaining the exact dual-range invariant. -/
theorem exists_matrixScaledBregmanTraj_l1 {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α) :
    ∃ x p : ℕ → EuclideanSpace ℝ (Fin n),
      IsScaledBregmanTraj (fun v ↦ ∑ i, |v i|) J.toEuclideanLin Jᵀ.toEuclideanLin y α x p := by
  let L : ℝ := (∑ i, ∑ j, (J i j) ^ 2) + 1
  have hL : 0 < L := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_lt_one
  have hLip : ∀ u : Fin n → ℝ, Matrix.vecL2NormSq (J *ᵥ u) ≤ L * Matrix.vecL2NormSq u := fun u ↦ by
    have h0 := Optimization.vecL2NormSq_add_mul_le_tikhonovSmoothLipBound
      (A := J) (W := (0 : Matrix (Fin 0) (Fin n) ℝ)) le_rfl u
    rw [Optimization.tikhonovSmoothLipBound_zero_kappa, zero_mul, add_zero] at h0
    dsimp only [L]
    linarith [Matrix.vecL2NormSq_nonneg u]
  let state : ℕ → { s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) // α • s.2.1 = Jᵀ *ᵥ s.2.2 } :=
    Nat.rec ⟨(0, 0, 0), by simp⟩ fun _ st ↦
      let x_next : Fin n → ℝ := limUnder atTop
        (fun l ↦ (bregmanInnerFBStep J (WithLp.ofLp y) st.1.2.1 α (paperStepSize L))^[l] st.1.1)
      let p_next : Fin n → ℝ := st.1.2.1 - α⁻¹ • (Jᵀ *ᵥ (J *ᵥ x_next - WithLp.ofLp y))
      let r_next : Fin m → ℝ := st.1.2.2 - (J *ᵥ x_next - WithLp.ofLp y)
      ⟨(x_next, p_next, r_next), by
        dsimp only [p_next, r_next]
        rw [smul_sub, smul_inv_smul₀ hα.ne', st.2, ← Matrix.mulVec_sub]⟩
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (state k).1.1
  let p : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (state k).1.2.1
  refine ⟨x, p, rfl, rfl, fun k ↦ ?_⟩
  obtain ⟨xStar, hxStar_min, hxStar_tendsto⟩ :=
    exists_isBregmanInnerL1Min_and_tendsto_bregmanInnerFBStep J (WithLp.ofLp y) (state k).1.2.2
      (state k).1.2.1 hα (paperStepSize_pos hL) hL (paperStepSize_mul_lt_two hL) hLip (state k).2
      (state k).1.1
  have hx_eq : (state (k + 1)).1.1 = xStar := hxStar_tendsto.limUnder_eq
  have hInnerMin : IsBregmanInnerL1Min J (WithLp.ofLp y) (state k).1.2.1 α (state (k + 1)).1.1 :=
    hx_eq ▸ hxStar_min
  refine ⟨fun u ↦ ?_, ?_⟩
  · dsimp only [x, p]
    rw [show y = WithLp.toLp 2 (WithLp.ofLp y) from rfl,
      show u = WithLp.toLp 2 (WithLp.ofLp u) from rfl,
      ← bregmanInnerL1Obj_eq_bregmanInnerObj, ← bregmanInnerL1Obj_eq_bregmanInnerObj]
    exact hInnerMin (WithLp.ofLp u)
  · apply WithLp.ofLp_injective 2
    simp only [x, p, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.toLpLin_apply]
    rfl

/-- Concrete non-degenerate witness on an underdetermined `2 × 3` positive sensitivity matrix
`J_{i, j} = i + j + 1` with nonzero sparse ground truth `xStar = (1, 0, 1)`, noiseless data
`y = J xStar ≠ 0`, and regularization weight `α = 1`, exhibiting an $\ell_1$ scaled Bregman
trajectory satisfying subdifferential membership, monotone residual and Bregman-divergence decay,
and the quantitative $O(1 / N)$ squared residual rate. -/
theorem exists_nontrivial_matrixScaledBregmanTraj_l1 :
    let R : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ ∑ i, |v i|
    let J : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ (i.1 + j.1 + 1 : ℝ)
    let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![1, 0, 1] : Fin 3 → ℝ)
    let y : EuclideanSpace ℝ (Fin 2) := J.toEuclideanLin xStar
    xStar ≠ 0 ∧ y ≠ 0 ∧
      ∃ x p : ℕ → EuclideanSpace ℝ (Fin 3),
        IsScaledBregmanTraj R J.toEuclideanLin Jᵀ.toEuclideanLin y 1 x p ∧
        (∀ k, p k ∈ Optimization.hilbertSubdiff R (x k)) ∧
        Antitone (fun k ↦ ‖J.toEuclideanLin (x k) - y‖) ∧
        Antitone (fun k ↦ Optimization.subgradBregmanDiv R (p k) xStar (x k)) ∧
        ∀ N, 1 ≤ N →
          ‖J.toEuclideanLin (x N) - y‖ ^ 2 ≤
            (2 * (1 : ℝ) / N) * Optimization.subgradBregmanDiv R (p 0) xStar (x 0) := by
  intro R J xStar y
  have hxStar_ne : xStar ≠ 0 := fun h ↦ by
    have h0 : (1 : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    exact one_ne_zero h0
  have hy_ne : y ≠ 0 := fun h ↦ by
    have h0 : y 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have hy0 : y 0 = 4 := by
      simp only [y, J, xStar, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    linarith
  obtain ⟨x, p, htraj⟩ := exists_matrixScaledBregmanTraj_l1 J y zero_lt_one
  obtain ⟨hsub, hres, hbreg, hrate⟩ := matrixScaledBregman_regularization J y zero_lt_one
    (convexOn_euclidean_l1 3) (zero_mem_hilbertSubdiff_euclidean_l1 3) htraj rfl
  exact ⟨hxStar_ne, hy_ne, x, p, htraj, hsub, hres, hbreg, hrate⟩

end InnerForwardBackward

/-! ### 3. Counterexamples for Bregman Divergence and Forward-Backward Formula Discrepancies -/

section ErrataCounterexamples

/-- If the subgradient `p` in `D_R^p(ξ, η)` is taken in `hilbertSubdiff R ξ` (instead of
`hilbertSubdiff R η`), then `subgradBregmanDiv R p ξ η ≤ 0` for every `R : E → ℝ` and `ξ, η : E`. -/
theorem subgradBregmanDiv_nonpos_of_mem_hilbertSubdiff_left
    {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : E → ℝ} {p ξ η : E} (hp : p ∈ Optimization.hilbertSubdiff R ξ) :
    Optimization.subgradBregmanDiv R p ξ η ≤ 0 := by
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp hp η
  rw [Optimization.subgradBregmanDiv_def, ← neg_sub η ξ, inner_neg_right]; linarith

/-- Counterexample for the base-point membership `p ∈ ∂R(ξ)` in `D_R^p(ξ, η)`: for any convex
regularizer `R`, `p ∈ hilbertSubdiff R ξ` forces `subgradBregmanDiv R p ξ η ≤ 0`, and for the
convex, continuous $\ell_1$ regularizer `R(x) = |x|` on `ℝ` at `ξ = 1`, `η = -1`, `p = 1 ∈ ∂R(1)`,
`subgradBregmanDiv R 1 1 (-1) = -2 < 0`. -/
theorem erratum_bregmanDiv_subdiff_base_neg :
    let R : ℝ → ℝ := fun x ↦ |x|
    ConvexOn ℝ Set.univ R ∧ Continuous R ∧
      (0 : ℝ) ∈ Optimization.hilbertSubdiff R 0 ∧
      (1 : ℝ) ∈ Optimization.hilbertSubdiff R 1 ∧
      (∀ {E : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
        (J : E → ℝ) (p ξ η : E),
        ConvexOn ℝ Set.univ J → p ∈ Optimization.hilbertSubdiff J ξ →
          Optimization.subgradBregmanDiv J p ξ η ≤ 0) ∧
      Optimization.subgradBregmanDiv R 1 1 (-1) = -2 ∧
      Optimization.subgradBregmanDiv R 1 1 (-1) < 0 := by
  intro R
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩, continuous_abs, ?_, ?_,
    fun _ _ _ _ _ hp ↦ subgradBregmanDiv_nonpos_of_mem_hilbertSubdiff_left hp, ?_, ?_⟩
  · simp only [R, smul_eq_mul]
    exact (abs_add_le _ _).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  · rw [Optimization.mem_hilbertSubdiff_iff]; intro y; simp [R]
  · rw [Optimization.mem_hilbertSubdiff_iff]; intro y
    simp only [R, RCLike.inner_apply, conj_trivial, mul_one]
    rw [abs_of_pos one_pos]; linarith [le_abs_self y]
  · rw [Optimization.subgradBregmanDiv_def]
    simp only [R, RCLike.inner_apply, conj_trivial]; norm_num
  · rw [Optimization.subgradBregmanDiv_def]
    simp only [R, RCLike.inner_apply, conj_trivial]; norm_num

/-- Counterexample for evaluating `f₀(x_k)` instead of `f₀(x)` in the forward-backward proximal
subproblem: for `f₀(z) = |z|`, `f₁ = 0` (`∇f₁ = 0`), `x_k = 1`, and `γ = 1 / 2`, the literal
objective `x ↦ f₀ x_k + (1 / (2 * γ)) * ‖x - (x_k - γ • ∇f₁ x)‖ ^ 2` has unique minimizer `x = 1`,
which differs from `Real.softThreshold (1 / 2) 1 = 1 / 2`. -/
theorem erratum_fb_subproblem_ignores_f0 :
    let f₀ : ℝ → ℝ := fun z ↦ |z|
    let grad_f₁ : ℝ → ℝ := fun _ ↦ 0
    let x_k : ℝ := 1
    let γ : ℝ := 1 / 2
    let literalObj : ℝ → ℝ := fun x ↦ f₀ x_k + (1 / (2 * γ)) * ‖x - (x_k - γ • grad_f₁ x)‖ ^ 2
    let repairedObj : ℝ → ℝ := fun x ↦ f₀ x + (1 / (2 * γ)) * ‖x - (x_k - γ • grad_f₁ x_k)‖ ^ 2
    0 < γ ∧
      (∀ xStar : ℝ, (∀ x : ℝ, literalObj xStar ≤ literalObj x) ↔ xStar = 1) ∧
      Real.softThreshold (1 / 2) 1 = 1 / 2 ∧
      (∀ xStar : ℝ, (∀ x : ℝ, repairedObj xStar ≤ repairedObj x) ↔
        xStar = Real.softThreshold (1 / 2) 1) ∧
      (1 : ℝ) ≠ Real.softThreshold (1 / 2) 1 := by
  intro f₀ grad_f₁ x_k γ literalObj repairedObj
  have hsoft : Real.softThreshold (1 / 2) 1 = 1 / 2 := by
    rw [Real.softThreshold_of_ge (by norm_num) (by norm_num)]; norm_num
  have hlit_eq : ∀ x : ℝ, literalObj x = 1 + (x - 1) ^ 2 := fun x ↦ by
    simp only [literalObj, f₀, grad_f₁, x_k, γ, smul_zero, sub_zero, Real.norm_eq_abs, sq_abs]
    norm_num
  have hrep_eq : ∀ x : ℝ, repairedObj x = 2 * ((1 / 2 : ℝ) * (1 - x) ^ 2 + (1 / 2) * |x|) :=
    fun x ↦ by
      simp only [repairedObj, f₀, grad_f₁, x_k, γ, smul_zero, sub_zero, Real.norm_eq_abs, sq_abs]
      ring
  refine ⟨by norm_num [γ], fun xStar ↦ ?_, hsoft, fun xStar ↦ ?_, by linarith⟩
  · simp only [hlit_eq]
    refine ⟨fun hmin ↦ ?_, fun h x ↦ by subst h; nlinarith [sq_nonneg (x - 1)]⟩
    have hsq : (xStar - 1) ^ 2 ≤ 0 := by linarith [hmin 1]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · simp only [hrep_eq]
    rw [← Real.proximal_le_forall_iff_eq_softThreshold (by norm_num : (0 : ℝ) ≤ 1 / 2) 1 xStar]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Unscaled inner forward-backward update omitting the weight `α` before the subgradient `p`. -/
noncomputable def unscaledBregmanFBStep {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (p : Fin n → ℝ) (α γ : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  Optimization.vecSoftThreshold (fun _ ↦ γ * α)
    (((1 : Matrix (Fin n) (Fin n) ℝ) - γ • (Jᵀ * J)) *ᵥ x + γ • (Jᵀ *ᵥ y + p))

theorem unscaledBregmanFBStep_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (p : Fin n → ℝ) (α γ : ℝ) (x : Fin n → ℝ) :
    unscaledBregmanFBStep J y p α γ x =
      Optimization.vecSoftThreshold (fun _ ↦ γ * α)
        (((1 : Matrix (Fin n) (Fin n) ℝ) - γ • (Jᵀ * J)) *ᵥ x + γ • (Jᵀ *ᵥ y + p)) := rfl

/-- Counterexample for omitting the weight `α` on `p` in the inner forward-backward step: for
`m = n = 1`, `J = 1`, `y = ![2]`, `α = 2 > 0`, valid $\ell_1$ subgradient `p = ![1] ∈ ∂‖·‖₁(![1])`,
and `γ = 1 / 2 > 0`, `![1]` fixes `unscaledBregmanFBStep J y p α γ` yet strictly fails to minimize
`bregmanInnerL1Obj` (`1 / 2 > 0`), whereas `![2]` is the unique global minimizer and unique fixed
point of `bregmanInnerFBStep`. -/
theorem erratum_bregman_missing_alpha_suboptimal :
    let J : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : Fin 1 → ℝ := ![2]
    let p : Fin 1 → ℝ := ![1]
    let α : ℝ := 2
    let γ : ℝ := 1 / 2
    0 < α ∧ 0 < γ ∧
      WithLp.toLp 2 p ∈
        Optimization.hilbertSubdiff (fun v : EuclideanSpace ℝ (Fin 1) ↦ ∑ i, |v i|)
          (WithLp.toLp 2 (![1] : Fin 1 → ℝ)) ∧
      unscaledBregmanFBStep J y p α γ ![1] = ![1] ∧
      bregmanInnerL1Obj J y p α ![1] = 1 / 2 ∧
      bregmanInnerL1Obj J y p α ![2] = 0 ∧
      ¬ IsBregmanInnerL1Min J y p α ![1] ∧
      (∀ xStar : Fin 1 → ℝ, IsBregmanInnerL1Min J y p α xStar ↔ xStar = ![2]) ∧
      (∀ xStar : Fin 1 → ℝ, bregmanInnerFBStep J y p α γ xStar = xStar ↔ xStar = ![2]) := by
  intro J y p α γ
  have hsub : WithLp.toLp 2 p ∈
      Optimization.hilbertSubdiff (fun v : EuclideanSpace ℝ (Fin 1) ↦ ∑ i, |v i|)
        (WithLp.toLp 2 (![1] : Fin 1 → ℝ)) := by
    rw [Optimization.mem_hilbertSubdiff_iff]; intro u
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Fin.sum_univ_one, WithLp.ofLp_sub, Pi.sub_apply, star_trivial, p,
      Matrix.cons_val_zero]
    rw [abs_of_pos one_pos]; linarith [le_abs_self (u 0)]
  have hunscaled : unscaledBregmanFBStep J y p α γ ![1] = ![1] := by
    ext i; fin_cases i; simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [unscaledBregmanFBStep_def, Optimization.vecSoftThreshold_apply]
    have harg : (((1 : Matrix (Fin 1) (Fin 1) ℝ) - γ • (Jᵀ * J)) *ᵥ (![1] : Fin 1 → ℝ) +
        γ • (Jᵀ *ᵥ y + p)) 0 = 2 := by
      simp [J, y, p, γ, Matrix.mulVec, dotProduct]; norm_num
    rw [harg, show γ * α = 1 by norm_num [γ, α],
      Real.softThreshold_of_ge (by norm_num) (by norm_num)]; norm_num
  have hobj_eq : ∀ x : Fin 1 → ℝ,
      bregmanInnerL1Obj J y p α x = (1 / 2 : ℝ) * (x 0 - 2) ^ 2 + 2 * (|x 0| - x 0) := fun x ↦ by
    rw [bregmanInnerL1Obj_def, Matrix.vecL1Norm_def, Matrix.vecL2NormSq_def, dotProduct]
    simp only [J, y, p, α, Matrix.one_mulVec, Fin.sum_univ_one, Pi.sub_apply, Matrix.cons_val_zero]
    ring
  have hval1 : bregmanInnerL1Obj J y p α ![1] = 1 / 2 := by
    rw [hobj_eq]; simp only [Matrix.cons_val_zero]; norm_num
  have hval2 : bregmanInnerL1Obj J y p α ![2] = 0 := by
    rw [hobj_eq]; simp only [Matrix.cons_val_zero]; norm_num
  have hmin_iff : ∀ xStar : Fin 1 → ℝ, IsBregmanInnerL1Min J y p α xStar ↔ xStar = ![2] := by
    intro xStar; constructor
    · intro hmin
      have hle := hmin ![2]; rw [hval2, hobj_eq] at hle
      have habs : 0 ≤ |xStar 0| - xStar 0 := sub_nonneg.mpr (le_abs_self _)
      have hsq : (xStar 0 - 2) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (xStar 0 - 2)]
      ext i; fin_cases i
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    · rintro rfl x; rw [hval2, hobj_eq]
      nlinarith [sub_nonneg.mpr (le_abs_self (x 0)), sq_nonneg (x 0 - 2)]
  have hnot_min1 : ¬ IsBregmanInnerL1Min J y p α ![1] := fun h1 ↦ by
    have h0 := congrArg (fun v : Fin 1 → ℝ ↦ v 0) ((hmin_iff ![1]).mp h1); norm_num at h0
  have hfb_iff : ∀ xStar : Fin 1 → ℝ,
      bregmanInnerFBStep J y p α γ xStar = xStar ↔ xStar = ![2] := fun xStar ↦
    (bregmanInnerFBStep_eq_iff_isBregmanInnerL1Min J y p (by norm_num [γ]) (by norm_num [α])
      xStar).trans (hmin_iff xStar)
  exact ⟨by norm_num [α], by norm_num [γ], hsub, hunscaled, hval1, hval2, hnot_min1,
    hmin_iff, hfb_iff⟩

end ErrataCounterexamples

/-! ### 4. Two-Dimensional Semidisk Benchmark Geometry and Evaluation Metrics -/

section SemidiskAndMetrics

/-- Open two-dimensional upper semidisk domain `{p ∈ ℝ² | ‖p‖ < R ∧ 0 < p 1}` of radius `R`. -/
def semidiskDomain (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | ‖p‖ < R ∧ 0 < p 1}

theorem semidiskDomain_def (R : ℝ) : semidiskDomain R = {p | ‖p‖ < R ∧ 0 < p 1} := rfl

@[simp, grind =] theorem mem_semidiskDomain_iff {R : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ semidiskDomain R ↔ ‖p‖ < R ∧ 0 < p 1 := Iff.rfl

/-- `semidiskDomain R` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_semidiskDomain (R : ℝ) : IsOpen (semidiskDomain R) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

/-- `semidiskDomain R` is metrically bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_semidiskDomain (R : ℝ) : Bornology.IsBounded (semidiskDomain R) :=
  Metric.isBounded_ball.subset fun _ hp ↦ by rw [Metric.mem_ball, dist_zero_right]; exact hp.1

/-- `semidiskDomain R` is convex over `ℝ`. -/
theorem convex_semidiskDomain (R : ℝ) : Convex ℝ (semidiskDomain R) := by
  intro x hx y hy a b ha hb hab
  rw [mem_semidiskDomain_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * R + b * R := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul, one_mul]; exact hy.1
          · nlinarith [hx.1, hy.1]
      _ = R := by rw [← add_mul, hab, one_mul]
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy.2
    · nlinarith [hx.2, hy.2]

/-- For `0 < R`, `semidiskDomain R` is nonempty. -/
theorem semidiskDomain_nonempty {R : ℝ} (hR : 0 < R) : (semidiskDomain R).Nonempty := by
  refine ⟨WithLp.toLp 2 ![0, R / 2], ?_, by simp; linarith⟩
  have hsq : ‖(WithLp.toLp 2 ![0, R / 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (R / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ![0, R / 2] : EuclideanSpace ℝ (Fin 2))]

/-- Position `(R cos(π l / 19), R sin(π l / 19))` of the `l`-th detector (`l : Fin 20`) uniformly
distributed counterclockwise along the semicircular arc from `(R, 0)` to `(-R, 0)`. -/
noncomputable def benchmarkDetectorPos (R : ℝ) (l : Fin 20) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![R * Real.cos (Real.pi * (l.1 : ℝ) / 19),
    R * Real.sin (Real.pi * (l.1 : ℝ) / 19)]

theorem benchmarkDetectorPos_def (R : ℝ) (l : Fin 20) :
    benchmarkDetectorPos R l =
      WithLp.toLp 2 ![R * Real.cos (Real.pi * (l.1 : ℝ) / 19),
        R * Real.sin (Real.pi * (l.1 : ℝ) / 19)] := rfl

@[simp, grind =] theorem benchmarkDetectorPos_zero_coord (R : ℝ) (l : Fin 20) :
    benchmarkDetectorPos R l 0 = R * Real.cos (Real.pi * (l.1 : ℝ) / 19) := rfl

@[simp, grind =] theorem benchmarkDetectorPos_one_coord (R : ℝ) (l : Fin 20) :
    benchmarkDetectorPos R l 1 = R * Real.sin (Real.pi * (l.1 : ℝ) / 19) := rfl

/-- Every detector on the semicircular arc of radius `R ≥ 0` has Euclidean norm `R`. -/
theorem norm_benchmarkDetectorPos {R : ℝ} (hR : 0 ≤ R) (l : Fin 20) :
    ‖benchmarkDetectorPos R l‖ = R := by
  have hsq : ‖benchmarkDetectorPos R l‖ ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, benchmarkDetectorPos_zero_coord,
      benchmarkDetectorPos_one_coord]
    calc (R * Real.cos (Real.pi * (l.1 : ℝ) / 19)) ^ 2 +
            (R * Real.sin (Real.pi * (l.1 : ℝ) / 19)) ^ 2
        = R ^ 2 * (Real.cos (Real.pi * (l.1 : ℝ) / 19) ^ 2 +
            Real.sin (Real.pi * (l.1 : ℝ) / 19) ^ 2) := by ring
      _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (benchmarkDetectorPos R l)]

/-- Every detector on the semicircular arc of radius `R ≥ 0` lies in `0 ≤ y`. -/
theorem benchmarkDetectorPos_snd_nonneg {R : ℝ} (hR : 0 ≤ R) (l : Fin 20) :
    0 ≤ benchmarkDetectorPos R l 1 := by
  rw [benchmarkDetectorPos_one_coord]
  refine mul_nonneg hR (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
  have hl : (l.1 : ℝ) ≤ 19 := by exact_mod_cast Nat.le_of_lt_succ l.2
  nlinarith [Real.pi_pos]

/-- For `0 < R`, every detector position `benchmarkDetectorPos R l` lies in
`frontier (semidiskDomain R)`. -/
theorem benchmarkDetectorPos_mem_frontier_semidiskDomain {R : ℝ} (hR : 0 < R) (l : Fin 20) :
    benchmarkDetectorPos R l ∈ frontier (semidiskDomain R) := by
  rw [frontier, Set.mem_sdiff, (isOpen_semidiskDomain R).interior_eq]
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hmem ↦ ?_⟩
  · let d := benchmarkDetectorPos R l
    let topPt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, R]
    have hd_norm : ‖d‖ = R := norm_benchmarkDetectorPos hR.le l
    have htop_norm : ‖topPt‖ = R := by
      have hsq : ‖topPt‖ ^ 2 = R ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [topPt]
      nlinarith [norm_nonneg topPt]
    let t : ℝ := min (1 / 2) (ε / (2 * R))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    let q : EuclideanSpace ℝ (Fin 2) := (1 - t) • d + (t / 2) • topPt
    refine ⟨q, ⟨?_, ?_⟩, ?_⟩
    · calc ‖q‖ ≤ ‖(1 - t) • d‖ + ‖(t / 2) • topPt‖ := norm_add_le _ _
        _ = (1 - t) * R + (t / 2) * R := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg (by linarith), hd_norm, htop_norm]
        _ < R := by nlinarith
    · have hq1 : q 1 = (1 - t) * d 1 + (t / 2) * R := rfl
      have h1 : 0 ≤ (1 - t) * d 1 :=
        mul_nonneg (by linarith) (benchmarkDetectorPos_snd_nonneg hR.le l)
      rw [hq1]; nlinarith
    · rw [dist_eq_norm, show d - q = t • d - (t / 2) • topPt by
        simp only [q, sub_smul, one_smul]; abel]
      have htR : t * R ≤ ε / 2 := by
        have hle := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ε / (2 * R))) hR.le
        have heq : ε / (2 * R) * R = ε / 2 := by field_simp [hR.ne']
        linarith
      calc ‖t • d - (t / 2) • topPt‖ ≤ ‖t • d‖ + ‖(t / 2) • topPt‖ := norm_sub_le _ _
        _ = (3 / 2) * (t * R) := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le,
              Real.norm_of_nonneg (by linarith), hd_norm, htop_norm]; ring
        _ < ε := by linarith
  · have hlt := hmem.1; rw [norm_benchmarkDetectorPos hR.le l] at hlt; exact lt_irrefl R hlt

/-- Position `(-4.5 + 0.5 * k, 0.1)` (in cm) of the `k`-th light source (`k : Fin 19`) aligned
$1\,\mathrm{mm}$ (`1 / 10` cm) inside the straight boundary `y = 0` of the radius-$5\,\mathrm{cm}$
semidisk, ordered from left to right. -/
noncomputable def benchmarkSourcePos (k : Fin 19) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(-9 / 2 : ℝ) + (1 / 2 : ℝ) * (k.1 : ℝ), (1 / 10 : ℝ)]

theorem benchmarkSourcePos_def (k : Fin 19) :
    benchmarkSourcePos k =
      WithLp.toLp 2 ![(-9 / 2 : ℝ) + (1 / 2 : ℝ) * (k.1 : ℝ), (1 / 10 : ℝ)] := rfl

@[simp, grind =] theorem benchmarkSourcePos_zero_coord (k : Fin 19) :
    benchmarkSourcePos k 0 = (-9 / 2 : ℝ) + (1 / 2 : ℝ) * (k.1 : ℝ) := rfl

@[simp, grind =] theorem benchmarkSourcePos_one_coord (k : Fin 19) :
    benchmarkSourcePos k 1 = 1 / 10 := rfl

/-- Source horizontal coordinates strictly increase from left (`-4.5` cm) to right (`4.5` cm). -/
theorem strictMono_benchmarkSourcePos_fst :
    StrictMono (fun k : Fin 19 ↦ benchmarkSourcePos k 0) := fun _ _ hij ↦ by
  simp only [benchmarkSourcePos_zero_coord]
  linarith [show (_ : ℝ) < (_ : ℝ) from Nat.cast_lt.mpr hij]

/-- Every one of the 19 benchmark source positions lies strictly inside `semidiskDomain 5`. -/
theorem benchmarkSourcePos_mem_semidiskDomain (k : Fin 19) :
    benchmarkSourcePos k ∈ semidiskDomain 5 := by
  rw [mem_semidiskDomain_iff]
  refine ⟨?_, by simp⟩
  have hk_le : (k.1 : ℝ) ≤ 18 := by exact_mod_cast Nat.le_of_lt_succ k.2
  have hk_nn : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
  have hsq : ‖benchmarkSourcePos k‖ ^ 2 < 5 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, benchmarkSourcePos_zero_coord,
      benchmarkSourcePos_one_coord]; nlinarith
  nlinarith [norm_nonneg (benchmarkSourcePos k)]

/-- Average Contrast Recovery (ACR) `(∑ i ∈ S, μ i) / S.card` over a finite voxel set `S`. -/
noncomputable def avgContrastRecovery {ι : Type*} (S : Finset ι) (μ : ι → ℝ) : ℝ :=
  (∑ i ∈ S, μ i) / (S.card : ℝ)

theorem avgContrastRecovery_def {ι : Type*} (S : Finset ι) (μ : ι → ℝ) :
    avgContrastRecovery S μ = (∑ i ∈ S, μ i) / (S.card : ℝ) := rfl

@[simp, grind =] theorem avgContrastRecovery_empty {ι : Type*} (μ : ι → ℝ) :
    avgContrastRecovery (∅ : Finset ι) μ = 0 := by simp [avgContrastRecovery_def]

@[simp, grind =] theorem avgContrastRecovery_singleton {ι : Type*} (i : ι) (μ : ι → ℝ) :
    avgContrastRecovery ({i} : Finset ι) μ = μ i := by simp [avgContrastRecovery_def]

/-- Constant preservation of `avgContrastRecovery` on any nonempty voxel region `S`. -/
theorem avgContrastRecovery_const {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (c : ℝ) :
    avgContrastRecovery S (fun _ ↦ c) = c := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [avgContrastRecovery_def, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c hpos.ne']

/-- Pointwise monotonicity of `avgContrastRecovery` on `S`. -/
theorem avgContrastRecovery_mono {ι : Type*} (S : Finset ι) {μ₁ μ₂ : ι → ℝ}
    (h : ∀ i ∈ S, μ₁ i ≤ μ₂ i) :
    avgContrastRecovery S μ₁ ≤ avgContrastRecovery S μ₂ := by
  rw [avgContrastRecovery_def, avgContrastRecovery_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg S.card)

/-- Minimum-to-maximum enclosure `S.inf' hS μ ≤ avgContrastRecovery S μ ≤ S.sup' hS μ` on any
nonempty finite voxel region `S`. -/
theorem inf'_le_avgContrastRecovery_and_le_sup' {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (μ : ι → ℝ) :
    S.inf' hS μ ≤ avgContrastRecovery S μ ∧ avgContrastRecovery S μ ≤ S.sup' hS μ :=
  ⟨(avgContrastRecovery_const hS _).symm.trans_le
      (avgContrastRecovery_mono S fun _ hi ↦ Finset.inf'_le μ hi),
   (avgContrastRecovery_mono S fun _ hi ↦ Finset.le_sup' μ hi).trans_eq
      (avgContrastRecovery_const hS _)⟩

/-- True Positive Ratio (TPR) `((reconstructed ∩ groundTruth).card : ℝ) / (groundTruth.card : ℝ)`
measuring spatial overlap accuracy against a ground-truth contrast region. -/
noncomputable def truePositiveRatio {ι : Type*} [DecidableEq ι]
    (reconstructed groundTruth : Finset ι) : ℝ :=
  ((reconstructed ∩ groundTruth).card : ℝ) / (groundTruth.card : ℝ)

theorem truePositiveRatio_def {ι : Type*} [DecidableEq ι]
    (reconstructed groundTruth : Finset ι) :
    truePositiveRatio reconstructed groundTruth =
      ((reconstructed ∩ groundTruth).card : ℝ) / (groundTruth.card : ℝ) := rfl

@[simp, grind =] theorem truePositiveRatio_empty_left
    {ι : Type*} [DecidableEq ι] (groundTruth : Finset ι) :
    truePositiveRatio ∅ groundTruth = 0 := by simp [truePositiveRatio_def]

@[simp, grind =] theorem truePositiveRatio_empty_right
    {ι : Type*} [DecidableEq ι] (reconstructed : Finset ι) :
    truePositiveRatio reconstructed ∅ = 0 := by simp [truePositiveRatio_def]

/-- `truePositiveRatio` is always nonnegative. -/
theorem truePositiveRatio_nonneg {ι : Type*} [DecidableEq ι]
    (reconstructed groundTruth : Finset ι) :
    0 ≤ truePositiveRatio reconstructed groundTruth := by
  rw [truePositiveRatio_def]; positivity

/-- `truePositiveRatio` never exceeds `1`. -/
theorem truePositiveRatio_le_one {ι : Type*} [DecidableEq ι]
    (reconstructed groundTruth : Finset ι) :
    truePositiveRatio reconstructed groundTruth ≤ 1 := by
  rw [truePositiveRatio_def]
  rcases groundTruth.eq_empty_or_nonempty with rfl | hGT
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hGT.card_pos)]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right

/-- For a nonempty ground-truth region, `truePositiveRatio reconstructed groundTruth = 1` if and
only if `groundTruth ⊆ reconstructed`. -/
theorem truePositiveRatio_eq_one_iff {ι : Type*} [DecidableEq ι]
    {reconstructed groundTruth : Finset ι} (hGT : groundTruth.Nonempty) :
    truePositiveRatio reconstructed groundTruth = 1 ↔ groundTruth ⊆ reconstructed := by
  have hpos : (0 : ℝ) < (groundTruth.card : ℝ) := Nat.cast_pos.mpr hGT.card_pos
  rw [truePositiveRatio_def, div_eq_one_iff_eq hpos.ne', Nat.cast_inj]
  exact ⟨fun hcard ↦ Finset.inter_eq_right.mp
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcard.ge),
    fun hsub ↦ by rw [Finset.inter_eq_right.mpr hsub]⟩

/-- For a nonempty ground-truth region, `truePositiveRatio reconstructed groundTruth = 0` if and
only if `Disjoint reconstructed groundTruth`. -/
theorem truePositiveRatio_eq_zero_iff {ι : Type*} [DecidableEq ι]
    {reconstructed groundTruth : Finset ι} (hGT : groundTruth.Nonempty) :
    truePositiveRatio reconstructed groundTruth = 0 ↔ Disjoint reconstructed groundTruth := by
  have hpos : (0 : ℝ) < (groundTruth.card : ℝ) := Nat.cast_pos.mpr hGT.card_pos
  rw [truePositiveRatio_def, div_eq_zero_iff, or_iff_left hpos.ne', Nat.cast_eq_zero,
    Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]

end SemidiskAndMetrics

end DiffuseOpticalTomography
