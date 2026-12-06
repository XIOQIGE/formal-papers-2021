module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Chen, Andrew L. Liu, "Distributed and
   Asynchronous Algorithms for N-block Convex Optimization with Coupling Constraints",
   arXiv:2103.13560 (v1), https://arxiv.org/abs/2103.13560. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Foundations for Distributed and Asynchronous N-Block Convex Optimization

This module formalizes the canonical Euclidean block carriers, matrix linear operators, nonnegative
orthant projection, coupled convex optimization problem, Lagrangian saddle points, Slater strong
duality, and the proximal minimization three-point lemma with constrained attainment, in Lean with
standard Lean axioms.

## Main declarations

- **Block Euclidean carriers, norms, and nonnegative orthant projection**:
  - `Papers.arxiv_2103_13560.BlockVec`, `Papers.arxiv_2103_13560.blockNormSq`: block decision
    vector $\prod_{i=1}^N \mathbb{R}^{n_i}$ and squared norm $\sum_{i=1}^N \lVert \mathbf{x}_i
    \rVert_2^2$.
  - `Papers.arxiv_2103_13560.toEuclideanCLM`, `Papers.arxiv_2103_13560.linearCoupling`:
    continuous linear operator induced by a rectangular matrix and block linear operator
    $\sum_{i=1}^N A_i \mathbf{x}_i$.
  - `Papers.arxiv_2103_13560.aMax`, `Papers.arxiv_2103_13560.lMax`: maximal matrix spectral
    norm $A_{\max}$ and maximal Lipschitz modulus $L_{\max}$.
  - `Papers.arxiv_2103_13560.nonnegOrthant`, `Papers.arxiv_2103_13560.projNonneg`,
    `Papers.arxiv_2103_13560.projNonnegVec`,
    `Papers.arxiv_2103_13560.isMinOn_norm_sub_sq_projNonnegVec`.
- **Coupled problem, Lagrangian saddle points, and Slater strong duality**:
  - `Papers.arxiv_2103_13560.coupledFeasibleSet`, `Papers.arxiv_2103_13560.IsPrimalOptimal`,
    `Papers.arxiv_2103_13560.lagrangian`, `Papers.arxiv_2103_13560.IsSaddlePoint`,
    `Papers.arxiv_2103_13560.HasSlaterCQ`.
  - `Papers.arxiv_2103_13560.IsSaddlePoint.isPrimalOptimal` and
    `Papers.arxiv_2103_13560.exists_isSaddlePoint_of_hasSlaterCQ_of_isPrimalOptimal`.
- **Proximal three-point inequality and constrained proximal attainment**:
  - `Papers.arxiv_2103_13560.prox_min_three_point_le`,
    `Papers.arxiv_2103_13560.existsUnique_isMinOn_of_strongConvexOn`,
    `Papers.arxiv_2103_13560.existsUnique_isMinOn_prox`.

## Source correspondence

- Problem formulations `eq: GP` and `eq: GP again`: `coupledFeasibleSet`,
  `IsPrimalOptimal`.
- Slater's CQ `assp: N-PCPM Slater` and saddle-point assumption
  `assp: N-PCPM Saddle Point` (`eq: GP Lagrangian`), plus strong duality:
  `HasSlaterCQ`, `lagrangian`, `IsSaddlePoint`, `IsSaddlePoint.isPrimalOptimal`,
  `exists_isSaddlePoint_of_hasSlaterCQ_of_isPrimalOptimal`.
- Proximal minimization inequality `lem: Proximal Minimization`:
  `prox_min_three_point_le`.
-/

public section

open Filter Function Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2103_13560

/-! ### 1. Canonical Euclidean Block, Matrix Operator, and Orthant Projection Infrastructure -/

/-- Block vector carrier $\prod_{i=1}^N \mathbb{R}^{n_i}$ representing the $N$ primal decision
blocks $(\mathbf{x}_1, \dots, \mathbf{x}_N)$. -/
@[nolint defsWithUnderscore]
abbrev BlockVec {N : ℕ} (n : Fin N → ℕ) := ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i))

/-- Squared Euclidean block norm $\sum_{i=1}^N \lVert \mathbf{x}_i \rVert_2^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def blockNormSq {N : ℕ} {n : Fin N → ℕ} (x : BlockVec n) : ℝ :=
  ∑ i : Fin N, ‖x i‖ ^ 2

theorem blockNormSq_def {N : ℕ} {n : Fin N → ℕ} (x : BlockVec n) :
    blockNormSq x = ∑ i : Fin N, ‖x i‖ ^ 2 := rfl

@[simp, grind =]
theorem blockNormSq_zero {N : ℕ} {n : Fin N → ℕ} : blockNormSq (0 : BlockVec n) = 0 := by
  simp [blockNormSq]

theorem blockNormSq_nonneg {N : ℕ} {n : Fin N → ℕ} (x : BlockVec n) : 0 ≤ blockNormSq x :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖x i‖

@[simp]
theorem blockNormSq_eq_zero_iff {N : ℕ} {n : Fin N → ℕ} {x : BlockVec n} :
    blockNormSq x = 0 ↔ x = 0 := by
  rw [blockNormSq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖x i‖)]
  simp [funext_iff]

/-- Continuous linear operator $\mathbb{R}^n \to \mathbb{R}^m$ induced by a real matrix
$A \in \mathbb{R}^{m \times n}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def toEuclideanCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

theorem toEuclideanCLM_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    toEuclideanCLM A = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) := rfl

@[simp, grind =]
theorem toEuclideanCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    toEuclideanCLM A x = Matrix.toEuclideanLin A x := rfl

@[simp]
theorem ofLp_toEuclideanCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (toEuclideanCLM A x).ofLp = A *ᵥ x.ofLp := rfl

@[simp]
theorem toEuclideanCLM_toLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    toEuclideanCLM A (WithLp.toLp 2 x) = WithLp.toLp 2 (A *ᵥ x) := rfl

@[simp]
theorem toEuclideanCLM_zero {m n : ℕ} : toEuclideanCLM (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  ext x j; simp

@[simp]
theorem toEuclideanCLM_one {n : ℕ} :
    toEuclideanCLM (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousLinearMap.id ℝ _ := by
  ext x j; simp

/-- Hilbert-space adjoint of `toEuclideanCLM A` is `toEuclideanCLM Aᵀ`. -/
theorem adjoint_toEuclideanCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (toEuclideanCLM A).adjoint = toEuclideanCLM Aᵀ := by
  have h : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).adjoint =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A).adjoint :=
    (LinearMap.adjoint_toContinuousLinearMap (Matrix.toEuclideanLin A)).symm
  have hA : (Matrix.toEuclideanLin A).adjoint = Matrix.toEuclideanLin Aᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
  rw [toEuclideanCLM_def, toEuclideanCLM_def, h, hA]

/-- Inner-product adjointness of `toEuclideanCLM A` and `toEuclideanCLM Aᵀ`. -/
theorem inner_toEuclideanCLM_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪y, toEuclideanCLM A x⟫_ℝ = ⟪toEuclideanCLM Aᵀ y, x⟫_ℝ := by
  rw [← adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_left]

/-- Operator norm of `toEuclideanCLM A` coincides with the $\ell_2$ operator norm of `A`. -/
theorem opNorm_toEuclideanCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖toEuclideanCLM A‖ = ‖A‖ :=
  (Matrix.l2_opNorm_def A).symm

/-- Operator norm of `toEuclideanCLM Aᵀ` equals that of `toEuclideanCLM A`. -/
theorem opNorm_transpose_toEuclideanCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖toEuclideanCLM Aᵀ‖ = ‖toEuclideanCLM A‖ := by
  rw [← adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint.norm_map]

/-- Block linear coupling operator $\sum_{i=1}^N A_i \mathbf{x}_i \in \mathbb{R}^m$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearCoupling {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (x : BlockVec n) :
    EuclideanSpace ℝ (Fin m) :=
  ∑ i : Fin N, toEuclideanCLM (A i) (x i)

theorem linearCoupling_def {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (x : BlockVec n) :
    linearCoupling A x = ∑ i : Fin N, toEuclideanCLM (A i) (x i) := rfl

@[simp, grind =]
theorem linearCoupling_zero {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) : linearCoupling A 0 = 0 := by
  simp [linearCoupling]

@[simp]
theorem linearCoupling_add {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (x y : BlockVec n) :
    linearCoupling A (x + y) = linearCoupling A x + linearCoupling A y := by
  simp [linearCoupling, Finset.sum_add_distrib]

@[simp]
theorem linearCoupling_sub {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (x y : BlockVec n) :
    linearCoupling A (x - y) = linearCoupling A x - linearCoupling A y := by
  simp [linearCoupling, Finset.sum_sub_distrib]

@[simp]
theorem linearCoupling_smul {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (c : ℝ) (x : BlockVec n) :
    linearCoupling A (c • x) = c • linearCoupling A x := by
  simp [linearCoupling, Finset.smul_sum]

/-- Adjoint identity $\langle \mathbf{y}, \sum_{i=1}^N A_i \mathbf{x}_i \rangle =
\sum_{i=1}^N \langle A_i^\top \mathbf{y}, \mathbf{x}_i \rangle$. -/
theorem inner_linearCoupling_right {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : BlockVec n) :
    ⟪y, linearCoupling A x⟫_ℝ = ∑ i : Fin N, ⟪toEuclideanCLM (A i)ᵀ y, x i⟫_ℝ := by
  rw [linearCoupling, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ inner_toEuclideanCLM_right (A i) y (x i)

/-- Maximal spectral norm $A_{\max} = \max_{1 \le i \le N} \lVert A_i \rVert_2$ ($0$ if $N = 0$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def aMax {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) : ℝ :=
  NNReal.toReal (Finset.univ.sup fun i : Fin N ↦ ‖toEuclideanCLM (A i)‖₊)

theorem aMax_def {N m : ℕ} {n : Fin N → ℕ} (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) :
    aMax A = NNReal.toReal (Finset.univ.sup fun i : Fin N ↦ ‖toEuclideanCLM (A i)‖₊) := rfl

theorem aMax_nonneg {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) : 0 ≤ aMax A :=
  NNReal.coe_nonneg _

/-- Every block operator norm $\lVert A_i \rVert_2$ is bounded above by `aMax A`. -/
theorem opNorm_toEuclideanCLM_le_aMax {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (i : Fin N) :
    ‖toEuclideanCLM (A i)‖ ≤ aMax A := by
  rw [aMax, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun i : Fin N ↦ ‖toEuclideanCLM (A i)‖₊) (Finset.mem_univ i))

/-- Pointwise operator bound $\lVert A_i \mathbf{x}_i \rVert_2 \le A_{\max} \lVert \mathbf{x}_i
\rVert_2$. -/
theorem norm_toEuclideanCLM_apply_le_aMax {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (i : Fin N)
    (xi : EuclideanSpace ℝ (Fin (n i))) :
    ‖toEuclideanCLM (A i) xi‖ ≤ aMax A * ‖xi‖ :=
  ((toEuclideanCLM (A i)).le_opNorm xi).trans
    (mul_le_mul_of_nonneg_right (opNorm_toEuclideanCLM_le_aMax A i) (norm_nonneg xi))

/-- Pointwise transpose operator bound $\lVert A_i^\top \mathbf{y} \rVert_2 \le A_{\max}
\lVert \mathbf{y} \rVert_2$. -/
theorem norm_transpose_toEuclideanCLM_apply_le_aMax {N m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖toEuclideanCLM (A i)ᵀ y‖ ≤ aMax A * ‖y‖ :=
  ((toEuclideanCLM (A i)ᵀ).le_opNorm y).trans <| by
    rw [opNorm_transpose_toEuclideanCLM]
    exact mul_le_mul_of_nonneg_right (opNorm_toEuclideanCLM_le_aMax A i) (norm_nonneg y)

/-- Maximal Lipschitz constant $L_{\max} = \max_{j, i} \max(L_{ji}, 0)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lMax {M N : ℕ} (L : Fin M → Fin N → ℝ) : ℝ :=
  NNReal.toReal (Finset.univ.sup fun p : Fin M × Fin N ↦ Real.toNNReal (L p.1 p.2))

theorem lMax_def {M N : ℕ} (L : Fin M → Fin N → ℝ) :
    lMax L = NNReal.toReal (Finset.univ.sup fun p : Fin M × Fin N ↦ Real.toNNReal (L p.1 p.2)) :=
  rfl

theorem lMax_nonneg {M N : ℕ} (L : Fin M → Fin N → ℝ) : 0 ≤ lMax L := NNReal.coe_nonneg _

/-- Every nonnegative modulus $L_{ji} \ge 0$ is bounded above by `lMax L`. -/
theorem le_lMax {M N : ℕ} {L : Fin M → Fin N → ℝ} {j : Fin M} {i : Fin N} (hL : 0 ≤ L j i) :
    L j i ≤ lMax L := by
  rw [lMax, ← Real.coe_toNNReal (L j i) hL]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun p : Fin M × Fin N ↦ Real.toNNReal (L p.1 p.2))
      (Finset.mem_univ (j, i)))

/-- Nonnegative orthant $\mathbb{R}_+^M \subset \mathbb{R}^M$ in `EuclideanSpace ℝ (Fin M)`. -/
@[expose, nolint defsWithUnderscore]
def nonnegOrthant (M : ℕ) : Set (EuclideanSpace ℝ (Fin M)) := {μ | ∀ j : Fin M, 0 ≤ μ.ofLp j}

theorem nonnegOrthant_def (M : ℕ) : nonnegOrthant M = {μ | ∀ j : Fin M, 0 ≤ μ.ofLp j} := rfl

@[simp, grind =]
theorem mem_nonnegOrthant_iff {M : ℕ} {μ : EuclideanSpace ℝ (Fin M)} :
    μ ∈ nonnegOrthant M ↔ ∀ j : Fin M, 0 ≤ μ.ofLp j := .rfl

theorem zero_mem_nonnegOrthant (M : ℕ) : (0 : EuclideanSpace ℝ (Fin M)) ∈ nonnegOrthant M :=
  fun _ ↦ le_rfl

/-- `nonnegOrthant M` is closed and convex in `EuclideanSpace ℝ (Fin M)`. -/
theorem isClosed_nonnegOrthant (M : ℕ) : IsClosed (nonnegOrthant M) := by
  have heq : nonnegOrthant M = ⋂ j : Fin M, {μ : EuclideanSpace ℝ (Fin M) | 0 ≤ μ.ofLp j} := by
    ext μ; simp
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)

/-- `nonnegOrthant M` is convex. -/
theorem convex_nonnegOrthant (M : ℕ) : Convex ℝ (nonnegOrthant M) := fun _ hx _ hy _ _ ha hb _ j ↦
  add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

/-- Scalar projection $\Pi_{\mathbb{R}_+}[t] = \max(t, 0)$ onto $[0, \infty)$. -/
@[expose, nolint defsWithUnderscore] def projNonneg (t : ℝ) : ℝ := max t 0

theorem projNonneg_def (t : ℝ) : projNonneg t = max t 0 := rfl

@[simp] theorem projNonneg_nonneg (t : ℝ) : 0 ≤ projNonneg t := le_max_right t 0

@[simp] theorem projNonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : projNonneg t = t := max_eq_left ht

theorem projNonneg_of_nonpos {t : ℝ} (ht : t ≤ 0) : projNonneg t = 0 := max_eq_right ht

/-- Variational inequality for scalar projection onto $[0, \infty)$. -/
theorem projNonneg_sub_mul_nonpos (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (t - projNonneg t) * (u - projNonneg t) ≤ 0 := by
  rcases le_total 0 t with ht | ht
  · simp [projNonneg_of_nonneg ht]
  · simp only [projNonneg_of_nonpos ht, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg ht hu

/-- `projNonneg t` is the unique Euclidean nearest point in `[0, ∞)` to `t`. -/
theorem isMinOn_sq_sub_projNonneg (t : ℝ) :
    IsMinOn (fun u : ℝ ↦ (u - t) ^ 2) (Set.Ici 0) (projNonneg t) ∧
      ∀ u ∈ Set.Ici (0 : ℝ), IsMinOn (fun w : ℝ ↦ (w - t) ^ 2) (Set.Ici 0) u →
        u = projNonneg t := by
  have hid : ∀ u : ℝ, (u - t) ^ 2 - (projNonneg t - t) ^ 2 =
      (u - projNonneg t) ^ 2 - 2 * ((t - projNonneg t) * (u - projNonneg t)) := fun u ↦ by ring
  have hmin : IsMinOn (fun u : ℝ ↦ (u - t) ^ 2) (Set.Ici 0) (projNonneg t) := fun u hu ↦ by
    change (projNonneg t - t) ^ 2 ≤ (u - t) ^ 2
    nlinarith [hid u, projNonneg_sub_mul_nonpos t hu, sq_nonneg (u - projNonneg t)]
  refine ⟨hmin, fun u hu humin ↦ ?_⟩
  have hle : (u - t) ^ 2 ≤ (projNonneg t - t) ^ 2 := humin (projNonneg_nonneg t)
  have hsq : (u - projNonneg t) ^ 2 ≤ 0 := by linarith [hid u, projNonneg_sub_mul_nonpos t hu]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- Coordinatewise Euclidean projection $\Pi_{\mathbb{R}_+^M}(\mathbf{v})$ onto `nonnegOrthant M`.
-/
@[expose, nolint defsWithUnderscore]
def projNonnegVec {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun j ↦ projNonneg (v.ofLp j))

theorem projNonnegVec_def {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) :
    projNonnegVec v = WithLp.toLp 2 (fun j ↦ projNonneg (v.ofLp j)) := rfl

@[simp, grind =]
theorem ofLp_projNonnegVec {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    (projNonnegVec v).ofLp j = projNonneg (v.ofLp j) := rfl

theorem projNonnegVec_mem_nonnegOrthant {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) :
    projNonnegVec v ∈ nonnegOrthant M := fun j ↦ projNonneg_nonneg (v.ofLp j)

/-- `projNonnegVec v` is the unique Euclidean nearest point in `nonnegOrthant M` to `v`. -/
theorem isMinOn_norm_sub_sq_projNonnegVec {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) :
    IsMinOn (fun u : EuclideanSpace ℝ (Fin M) ↦ ‖u - v‖ ^ 2)
        (nonnegOrthant M) (projNonnegVec v) ∧
      ∀ u ∈ nonnegOrthant M,
        IsMinOn (fun w : EuclideanSpace ℝ (Fin M) ↦ ‖w - v‖ ^ 2) (nonnegOrthant M) u →
          u = projNonnegVec v := by
  have hnorm : ∀ w : EuclideanSpace ℝ (Fin M),
      ‖w - v‖ ^ 2 = ∑ j : Fin M, (w.ofLp j - v.ofLp j) ^ 2 := fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hmin : IsMinOn (fun u : EuclideanSpace ℝ (Fin M) ↦ ‖u - v‖ ^ 2)
      (nonnegOrthant M) (projNonnegVec v) := fun u hu ↦ by
    change ‖projNonnegVec v - v‖ ^ 2 ≤ ‖u - v‖ ^ 2
    rw [hnorm, hnorm]
    exact Finset.sum_le_sum fun j _ ↦ (isMinOn_sq_sub_projNonneg (v.ofLp j)).1 (hu j)
  refine ⟨hmin, fun u hu humin ↦ ?_⟩
  have hle : ‖u - v‖ ^ 2 ≤ ‖projNonnegVec v - v‖ ^ 2 :=
    humin (projNonnegVec_mem_nonnegOrthant v)
  rw [hnorm, hnorm] at hle
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      (projNonneg (v.ofLp j) - v.ofLp j) ^ 2 ≤ (u.ofLp j - v.ofLp j) ^ 2 :=
    fun j _ ↦ (isMinOn_sq_sub_projNonneg (v.ofLp j)).1 (hu j)
  have hall := (Finset.sum_eq_sum_iff_of_le hterm).mp (le_antisymm (Finset.sum_le_sum hterm) hle)
  ext j
  refine (isMinOn_sq_sub_projNonneg (v.ofLp j)).2 (u.ofLp j) (hu j) fun w hw ↦ ?_
  change (u.ofLp j - v.ofLp j) ^ 2 ≤ (w - v.ofLp j) ^ 2
  rw [← hall j (Finset.mem_univ j)]
  exact (isMinOn_sq_sub_projNonneg (v.ofLp j)).1 hw

/-! ### 2. Coupled Problem, Lagrangian Saddle Points, and Slater Strong Duality -/

section ProblemAndSaddle

variable {N m M : ℕ} {n : Fin N → ℕ}

/-- Coupled feasible set of the $N$-block convex optimization problem (`eq: GP`,
`eq: GP again`, `main.tex:114-121,180-187`) with block constraints, affine equality
coupling, and separable inequality coupling. -/
@[expose, nolint defsWithUnderscore]
def coupledFeasibleSet (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ) : Set (BlockVec n) :=
  {x | (∀ i : Fin N, x i ∈ X i) ∧ linearCoupling A x = b ∧
    ∀ j : Fin M, ∑ i : Fin N, g j i (x i) ≤ 0}

theorem coupledFeasibleSet_def (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ) :
    coupledFeasibleSet X A b g =
      {x | (∀ i : Fin N, x i ∈ X i) ∧ linearCoupling A x = b ∧
        ∀ j : Fin M, ∑ i : Fin N, g j i (x i) ≤ 0} := rfl

@[simp, grind =]
theorem mem_coupledFeasibleSet_iff {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {x : BlockVec n} :
    x ∈ coupledFeasibleSet X A b g ↔
      (∀ i : Fin N, x i ∈ X i) ∧ linearCoupling A x = b ∧
        ∀ j : Fin M, ∑ i : Fin N, g j i (x i) ≤ 0 := .rfl

/-- Primal optimality for the $N$-block coupled optimization problem (`eq: GP`,
`eq: GP again`, `main.tex:114-121,180-187`). -/
@[expose, nolint defsWithUnderscore]
def IsPrimalOptimal (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ) (xStar : BlockVec n) : Prop :=
  xStar ∈ coupledFeasibleSet X A b g ∧
    IsMinOn (fun x : BlockVec n ↦ ∑ i : Fin N, f i (x i)) (coupledFeasibleSet X A b g) xStar

theorem isPrimalOptimal_def (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ) (xStar : BlockVec n) :
    IsPrimalOptimal X f A b g xStar =
      (xStar ∈ coupledFeasibleSet X A b g ∧
        IsMinOn (fun x : BlockVec n ↦ ∑ i : Fin N, f i (x i))
          (coupledFeasibleSet X A b g) xStar) := rfl

@[simp, grind =]
theorem isPrimalOptimal_iff {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {xStar : BlockVec n} :
    IsPrimalOptimal X f A b g xStar ↔
      xStar ∈ coupledFeasibleSet X A b g ∧
        IsMinOn (fun x : BlockVec n ↦ ∑ i : Fin N, f i (x i))
          (coupledFeasibleSet X A b g) xStar := .rfl

/-- Lagrangian function $\mathcal{L}(\mathbf{x}, \bm{\lambda}, \bm{\mu})$
(`eq: GP Lagrangian`, `main.tex:250-252`) of the $N$-block coupled optimization problem. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lagrangian (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ) (x : BlockVec n)
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (∑ i : Fin N, f i (x i)) + ⟪lam, linearCoupling A x - b⟫_ℝ +
    ∑ j : Fin M, mu.ofLp j * ∑ i : Fin N, g j i (x i)

theorem lagrangian_def (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ) (x : BlockVec n)
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin M)) :
    lagrangian f A b g x lam mu =
      (∑ i : Fin N, f i (x i)) + ⟪lam, linearCoupling A x - b⟫_ℝ +
        ∑ j : Fin M, mu.ofLp j * ∑ i : Fin N, g j i (x i) := rfl

/-- Saddle-point property (Assumption 2.3, `assp: N-PCPM Saddle Point`, `main.tex:248-257`)
for `lagrangian` on $\prod_{i=1}^N \mathcal{X}_i \times \mathbb{R}^m \times \mathbb{R}_+^M$. -/
@[expose, nolint defsWithUnderscore]
def IsSaddlePoint (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (xStar : BlockVec n) (lamStar : EuclideanSpace ℝ (Fin m))
    (muStar : EuclideanSpace ℝ (Fin M)) : Prop :=
  (∀ i : Fin N, xStar i ∈ X i) ∧
    muStar ∈ nonnegOrthant M ∧
    (∀ lam : EuclideanSpace ℝ (Fin m), ∀ mu ∈ nonnegOrthant M,
      lagrangian f A b g xStar lam mu ≤ lagrangian f A b g xStar lamStar muStar) ∧
    (∀ x : BlockVec n, (∀ i : Fin N, x i ∈ X i) →
      lagrangian f A b g xStar lamStar muStar ≤ lagrangian f A b g x lamStar muStar)

theorem isSaddlePoint_def (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (xStar : BlockVec n) (lamStar : EuclideanSpace ℝ (Fin m))
    (muStar : EuclideanSpace ℝ (Fin M)) :
    IsSaddlePoint X f A b g xStar lamStar muStar =
      ((∀ i : Fin N, xStar i ∈ X i) ∧
        muStar ∈ nonnegOrthant M ∧
        (∀ lam : EuclideanSpace ℝ (Fin m), ∀ mu ∈ nonnegOrthant M,
          lagrangian f A b g xStar lam mu ≤ lagrangian f A b g xStar lamStar muStar) ∧
        (∀ x : BlockVec n, (∀ i : Fin N, x i ∈ X i) →
          lagrangian f A b g xStar lamStar muStar ≤ lagrangian f A b g x lamStar muStar)) := rfl

@[simp, grind =]
theorem isSaddlePoint_iff {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin M)} :
    IsSaddlePoint X f A b g xStar lamStar muStar ↔
      (∀ i : Fin N, xStar i ∈ X i) ∧
        muStar ∈ nonnegOrthant M ∧
        (∀ lam : EuclideanSpace ℝ (Fin m), ∀ mu ∈ nonnegOrthant M,
          lagrangian f A b g xStar lam mu ≤ lagrangian f A b g xStar lamStar muStar) ∧
        (∀ x : BlockVec n, (∀ i : Fin N, x i ∈ X i) →
          lagrangian f A b g xStar lamStar muStar ≤ lagrangian f A b g x lamStar muStar) := .rfl

/-- Every saddle point satisfies $\sum_{i=1}^N A_i \mathbf{x}_i^* = \mathbf{b}$. -/
theorem IsSaddlePoint.linearCoupling_eq {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin M)}
    (hs : IsSaddlePoint X f A b g xStar lamStar muStar) :
    linearCoupling A xStar = b := by
  set r : EuclideanSpace ℝ (Fin m) := linearCoupling A xStar - b
  have hmax := hs.2.2.1 (lamStar + r) muStar hs.2.1
  dsimp only [lagrangian] at hmax
  rw [inner_add_left] at hmax
  have hr : ‖r‖ ^ 2 ≤ 0 := by rw [← real_inner_self_eq_norm_sq]; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hr (sq_nonneg _))))

/-- Every saddle point satisfies $\sum_{i=1}^N g_{ji}(\mathbf{x}_i^*) \le 0$. -/
theorem IsSaddlePoint.ineq_nonpos {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin M)}
    (hs : IsSaddlePoint X f A b g xStar lamStar muStar) (j : Fin M) :
    ∑ i : Fin N, g j i (xStar i) ≤ 0 := by
  classical
  let mu' : EuclideanSpace ℝ (Fin M) :=
    WithLp.toLp 2 (fun k ↦ muStar.ofLp k + if k = j then 1 else 0)
  have hmu' : mu' ∈ nonnegOrthant M := fun k ↦ by
    change 0 ≤ muStar.ofLp k + if k = j then 1 else 0
    split_ifs <;> linarith [hs.2.1 k]
  have hmax := hs.2.2.1 lamStar mu' hmu'
  dsimp only [lagrangian] at hmax
  have hdiff : (∑ k : Fin M, mu'.ofLp k * ∑ i : Fin N, g k i (xStar i)) -
      (∑ k : Fin M, muStar.ofLp k * ∑ i : Fin N, g k i (xStar i)) =
      ∑ i : Fin N, g j i (xStar i) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin M, mu'.ofLp k * (∑ i : Fin N, g k i (xStar i)) -
        muStar.ofLp k * (∑ i : Fin N, g k i (xStar i)) =
        if k = j then ∑ i : Fin N, g k i (xStar i) else 0 := fun k ↦ by
      change (muStar.ofLp k + if k = j then 1 else 0) * _ - muStar.ofLp k * _ = _
      split_ifs <;> ring
    simp [hterm]
  linarith

/-- Complementary slackness $\mu_j^* \sum_{i=1}^N g_{ji}(\mathbf{x}_i^*) = 0$ at a saddle point. -/
theorem IsSaddlePoint.compl_slackness {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin M)}
    (hs : IsSaddlePoint X f A b g xStar lamStar muStar) (j : Fin M) :
    muStar.ofLp j * ∑ i : Fin N, g j i (xStar i) = 0 := by
  have hsum_nn : 0 ≤ ∑ k : Fin M, muStar.ofLp k * ∑ i : Fin N, g k i (xStar i) := by
    have h0 := hs.2.2.1 lamStar 0 (zero_mem_nonnegOrthant M)
    dsimp only [lagrangian] at h0
    simp only [WithLp.ofLp_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
    linarith
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
      muStar.ofLp k * ∑ i : Fin N, g k i (xStar i) ≤ 0 :=
    fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hs.2.1 k) (hs.ineq_nonpos k)
  have hzero := le_antisymm (Finset.sum_nonpos hterm) hsum_nn
  have hall : ∀ k ∈ (Finset.univ : Finset (Fin M)),
      -(muStar.ofLp k * ∑ i : Fin N, g k i (xStar i)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k hk ↦ by linarith [hterm k hk])).mp
      (by rw [Finset.sum_neg_distrib, hzero, neg_zero])
  exact neg_eq_zero.mp (hall j (Finset.mem_univ j))

/-- At a saddle point, the saddle value equals the primal objective value. -/
theorem IsSaddlePoint.lagrangian_eq_obj {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin M)}
    (hs : IsSaddlePoint X f A b g xStar lamStar muStar) :
    lagrangian f A b g xStar lamStar muStar = ∑ i : Fin N, f i (xStar i) := by
  simp [lagrangian, hs.linearCoupling_eq, hs.compl_slackness]

/-- Every saddle point of `lagrangian` yields an optimal primal solution. -/
theorem IsSaddlePoint.isPrimalOptimal {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin M)}
    (hs : IsSaddlePoint X f A b g xStar lamStar muStar) :
    IsPrimalOptimal X f A b g xStar := by
  refine ⟨⟨hs.1, hs.linearCoupling_eq, hs.ineq_nonpos⟩, fun x hx ↦ ?_⟩
  change (∑ i : Fin N, f i (xStar i)) ≤ ∑ i : Fin N, f i (x i)
  have hmin := hs.2.2.2 x hx.1
  rw [hs.lagrangian_eq_obj] at hmin
  dsimp only [lagrangian] at hmin
  rw [hx.2.1, sub_self, inner_zero_right, add_zero] at hmin
  have hnp : ∑ j : Fin M, muStar.ofLp j * ∑ i : Fin N, g j i (x i) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hs.2.1 j) (hx.2.2 j)
  linarith

/-- Slater's relative-interior constraint qualification (Assumption 2.1,
`assp: N-PCPM Slater`, `main.tex:191-197`) for the $N$-block coupled problem. -/
@[expose, nolint defsWithUnderscore]
def HasSlaterCQ (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ) : Prop :=
  ∃ xBar : BlockVec n,
    (∀ i : Fin N, xBar i ∈ intrinsicInterior ℝ (X i)) ∧
    linearCoupling A xBar = b ∧
    ∀ j : Fin M, ∑ i : Fin N, g j i (xBar i) < 0

theorem hasSlaterCQ_def (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ) :
    HasSlaterCQ X A b g =
      (∃ xBar : BlockVec n,
        (∀ i : Fin N, xBar i ∈ intrinsicInterior ℝ (X i)) ∧
        linearCoupling A xBar = b ∧
        ∀ j : Fin M, ∑ i : Fin N, g j i (xBar i) < 0) := rfl

@[simp, grind =]
theorem hasSlaterCQ_iff {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} :
    HasSlaterCQ X A b g ↔
      ∃ xBar : BlockVec n,
        (∀ i : Fin N, xBar i ∈ intrinsicInterior ℝ (X i)) ∧
        linearCoupling A xBar = b ∧
        ∀ j : Fin M, ∑ i : Fin N, g j i (xBar i) < 0 := .rfl

private lemma exists_pos_sub_smul_sub_mem_of_mem_intrinsicInterior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x₀ x : E}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ s) (hx : x ∈ s) :
    ∃ ε : ℝ, 0 < ε ∧ x₀ - ε • (x - x₀) ∈ s := by
  obtain ⟨y₀, hy₀_int, rfl⟩ := mem_intrinsicInterior.mp hx₀
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy₀_int)
  let d : ℝ := ‖x - (y₀ : E)‖
  let ε : ℝ := r / (2 * (d + 1))
  have hε_pos : 0 < ε := by have hd : 0 ≤ d := norm_nonneg _; positivity
  have hz_aff : (y₀ : E) - ε • (x - (y₀ : E)) ∈ affineSpan ℝ s := by
    have hmem := AffineMap.lineMap_mem (-ε) y₀.2 (subset_affineSpan ℝ s hx)
    rwa [AffineMap.lineMap_apply_module, show (1 - -ε) • (y₀ : E) + (-ε) • x =
      (y₀ : E) - ε • (x - (y₀ : E)) by module] at hmem
  let z : affineSpan ℝ s := ⟨(y₀ : E) - ε • (x - (y₀ : E)), hz_aff⟩
  have hz_ball : z ∈ Metric.ball y₀ r := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm,
      show ((z : E) - (y₀ : E)) = -(ε • (x - (y₀ : E))) by
        change ((y₀ : E) - ε • (x - (y₀ : E))) - (y₀ : E) = _; module,
      norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le]
    have hd : 0 ≤ d := norm_nonneg _
    dsimp only [ε, d]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  exact ⟨ε, hε_pos, hball hz_ball⟩

private lemma exists_pos_block_sub_mem {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    (hconv : ∀ i : Fin N, Convex ℝ (X i)) {xBar x : BlockVec n}
    (hxBar : ∀ i : Fin N, xBar i ∈ intrinsicInterior ℝ (X i)) (hx : ∀ i : Fin N, x i ∈ X i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin N, xBar i - ε • (x i - xBar i) ∈ X i := by
  choose εi hεi_pos hεi_mem using
    fun i ↦ exists_pos_sub_smul_sub_mem_of_mem_intrinsicInterior (hxBar i) (hx i)
  classical
  let Sε : Finset ℝ := insert 1 (Finset.univ.image εi)
  let δ : ℝ := Sε.inf' (Finset.insert_nonempty _ _) id
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    rintro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact zero_lt_one
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr_img; exact hεi_pos i
  refine ⟨δ, hδ_pos, fun i ↦ ?_⟩
  have hδ_le : δ ≤ εi i :=
    Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem εi (Finset.mem_univ i)))
  set t : ℝ := δ / εi i
  have ht0 : 0 ≤ t := div_nonneg hδ_pos.le (hεi_pos i).le
  have ht1 : t ≤ 1 := (div_le_one (hεi_pos i)).mpr hδ_le
  have hcomb : (1 - t) • xBar i + t • (xBar i - εi i • (x i - xBar i)) =
      xBar i - δ • (x i - xBar i) := by
    calc (1 - t) • xBar i + t • (xBar i - εi i • (x i - xBar i))
        = xBar i - (t * εi i) • (x i - xBar i) := by module
      _ = xBar i - δ • (x i - xBar i) := by rw [div_mul_cancel₀ δ (hεi_pos i).ne']
  rw [← hcomb]
  exact (hconv i) (intrinsicInterior_subset (hxBar i)) (hεi_mem i)
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- **Slater strong duality / saddle-point existence**: under convex block sets, convex objective
and inequality functions, and `HasSlaterCQ`, every primal optimal solution admits multipliers
forming a Lagrangian saddle point. -/
theorem exists_isSaddlePoint_of_hasSlaterCQ_of_isPrimalOptimal
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {xStar : BlockVec n}
    (hX_conv : ∀ i : Fin N, Convex ℝ (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hg_conv : ∀ (j : Fin M) (i : Fin N), ConvexOn ℝ (X i) (g j i))
    (hslater : HasSlaterCQ X A b g) (hopt : IsPrimalOptimal X f A b g xStar) :
    ∃ (lamStar : EuclideanSpace ℝ (Fin m)) (muStar : EuclideanSpace ℝ (Fin M)),
      IsSaddlePoint X f A b g xStar lamStar muStar := by
  classical
  obtain ⟨xBar, hxBar_int, hxBar_eq, hxBar_lt⟩ := hslater
  have hxBar_mem : ∀ i : Fin N, xBar i ∈ X i := fun i ↦ intrinsicInterior_subset (hxBar_int i)
  set S : Set (BlockVec n) := {x | ∀ i : Fin N, x i ∈ X i}
  have hS_conv : Convex ℝ S := fun x hx y hy a c ha hc hac i ↦ (hX_conv i) (hx i) (hy i) ha hc hac
  set hMap : BlockVec n → EuclideanSpace ℝ (Fin m) := fun x ↦ linearCoupling A x - b
  have hhMap_aff : ∀ (x y : BlockVec n) (a c : ℝ), a + c = 1 →
      hMap (a • x + c • y) = a • hMap x + c • hMap y := fun x y a c hac ↦ by
    dsimp only [hMap]; rw [linearCoupling_add, linearCoupling_smul, linearCoupling_smul]
    calc a • linearCoupling A x + c • linearCoupling A y - b
        = a • linearCoupling A x + c • linearCoupling A y - (a + c) • b := by rw [hac, one_smul]
      _ = a • (linearCoupling A x - b) + c • (linearCoupling A y - b) := by module
  have hhMap_xBar : hMap xBar = 0 := sub_eq_zero.mpr hxBar_eq
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ (hMap '' S)
  let E := ℝ × W × EuclideanSpace ℝ (Fin M)
  set fStar : ℝ := ∑ i : Fin N, f i (xStar i)
  set C : Set E := {p | ∃ x ∈ S, (∑ i : Fin N, f i (x i)) - fStar < p.1 ∧
    (p.2.1 : EuclideanSpace ℝ (Fin m)) = hMap x ∧
    ∀ j : Fin M, (∑ i : Fin N, g j i (x i)) < p.2.2.ofLp j}
  have hC_conv : Convex ℝ C := by
    rintro ⟨t₁, u₁, v₁⟩ ⟨x₁, hx₁, ht₁, hu₁, hv₁⟩ ⟨t₂, u₂, v₂⟩ ⟨x₂, hx₂, ht₂, hu₂, hv₂⟩
      a c ha hc hac
    dsimp only at ht₁ hu₁ hv₁ ht₂ hu₂ hv₂
    refine ⟨a • x₁ + c • x₂, hS_conv hx₁ hx₂ ha hc hac, ?_, ?_, fun j ↦ ?_⟩
    · change (∑ i : Fin N, f i (a • x₁ i + c • x₂ i)) - fStar < a * t₁ + c * t₂
      have hf_le : ∑ i : Fin N, f i (a • x₁ i + c • x₂ i) ≤
          a * (∑ i : Fin N, f i (x₁ i)) + c * (∑ i : Fin N, f i (x₂ i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ by
          simpa only [smul_eq_mul] using (hf_conv i).2 (hx₁ i) (hx₂ i) ha hc hac
      have hstr : a * ((∑ i : Fin N, f i (x₁ i)) - fStar) +
          c * ((∑ i : Fin N, f i (x₂ i)) - fStar) < a * t₁ + c * t₂ := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hc1 : c = 1 := by linarith
          subst hc1; linarith
        · linarith [mul_lt_mul_of_pos_left ht₁ ha_pos, mul_le_mul_of_nonneg_left ht₂.le hc]
      have hcf : (∑ i : Fin N, f i (a • x₁ i + c • x₂ i)) - fStar ≤
          a * ((∑ i : Fin N, f i (x₁ i)) - fStar) + c * ((∑ i : Fin N, f i (x₂ i)) - fStar) := by
        have h1 : fStar = (a + c) * fStar := by rw [hac, one_mul]
        linarith
      linarith
    · change a • (u₁ : EuclideanSpace ℝ (Fin m)) + c • (u₂ : EuclideanSpace ℝ (Fin m)) =
        hMap (a • x₁ + c • x₂)
      rw [hhMap_aff x₁ x₂ a c hac, hu₁, hu₂]
    · change (∑ i : Fin N, g j i (a • x₁ i + c • x₂ i)) < a * v₁.ofLp j + c * v₂.ofLp j
      have hg_le : ∑ i : Fin N, g j i (a • x₁ i + c • x₂ i) ≤
          a * (∑ i : Fin N, g j i (x₁ i)) + c * (∑ i : Fin N, g j i (x₂ i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ by
          simpa only [smul_eq_mul] using (hg_conv j i).2 (hx₁ i) (hx₂ i) ha hc hac
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hc1 : c = 1 := by linarith
        subst hc1; linarith [hv₂ j]
      · linarith [mul_lt_mul_of_pos_left (hv₁ j) ha_pos, mul_le_mul_of_nonneg_left (hv₂ j).le hc]
  have h0_not_mem : (0 : E) ∉ C := by
    rintro ⟨x, hxS, htf, huh, hvg⟩
    have hmin : fStar ≤ ∑ i : Fin N, f i (x i) :=
      hopt.2 ⟨hxS, sub_eq_zero.mp huh.symm, fun j ↦ (hvg j).le⟩
    change (∑ i : Fin N, f i (x i)) - fStar < 0 at htf; linarith
  have hW_symm : ∀ w ∈ hMap '' S, ∃ ε : ℝ, 0 < ε ∧ -(ε • w) ∈ hMap '' S := by
    rintro _ ⟨x, hxS, rfl⟩
    obtain ⟨ε, hε_pos, hx_refl⟩ := exists_pos_block_sub_mem hX_conv hxBar_int hxS
    refine ⟨ε, hε_pos, ⟨fun i ↦ xBar i - ε • (x i - xBar i), hx_refl, ?_⟩⟩
    have hlin : (fun i ↦ xBar i - ε • (x i - xBar i)) = (1 + ε) • xBar + (-ε) • x := by
      ext i j; simp; ring
    rw [hlin, hhMap_aff xBar x (1 + ε) (-ε) (by ring), hhMap_xBar, smul_zero, zero_add, neg_smul]
  have hC_aff_top : affineSpan ℝ C = ⊤ := by
    set t₀ : ℝ := ((∑ i : Fin N, f i (xBar i)) - fStar) + 1
    have ht₀ : (∑ i : Fin N, f i (xBar i)) - fStar < t₀ := by dsimp only [t₀]; linarith
    have hp₀_C : ((t₀, (0 : W), (0 : EuclideanSpace ℝ (Fin M))) : E) ∈ C :=
      ⟨xBar, hxBar_mem, ht₀, hhMap_xBar.symm, hxBar_lt⟩
    rw [eq_top_iff]; intro p _
    suffices hdir : AffineSubspace.direction (affineSpan ℝ C) = ⊤ by
      have hv : p -ᵥ ((t₀, 0, 0) : E) ∈ AffineSubspace.direction (affineSpan ℝ C) := by
        rw [hdir]; trivial
      simpa using AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ C hp₀_C)
    rw [direction_affineSpan, eq_top_iff]; rintro ⟨dt, du, dv⟩ _
    have hdt : ((1 : ℝ), (0 : W), (0 : EuclideanSpace ℝ (Fin M))) ∈ vectorSpan ℝ C := by
      have hp₁_C : ((t₀ + 1, (0 : W), (0 : EuclideanSpace ℝ (Fin M))) : E) ∈ C :=
        ⟨xBar, hxBar_mem, by linarith, hhMap_xBar.symm, hxBar_lt⟩
      have hsub := vsub_mem_vectorSpan ℝ hp₁_C hp₀_C
      rwa [show ((t₀ + 1, (0 : W), (0 : EuclideanSpace ℝ (Fin M))) : E) -ᵥ (t₀, 0, 0) =
        (1, 0, 0) by ext <;> simp] at hsub
    have hdv : ∀ v : EuclideanSpace ℝ (Fin M),
        ((0 : ℝ), (0 : W), v) ∈ vectorSpan ℝ C := fun v ↦ by
      let vPos : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun j ↦ max (v.ofLp j) 0 + 1)
      let vBase : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun j ↦ max (-v.ofLp j) 0 + 1)
      have hvPos_C : ((t₀, (0 : W), vPos) : E) ∈ C :=
        ⟨xBar, hxBar_mem, ht₀, hhMap_xBar.symm, fun j ↦ by
          change _ < max (v.ofLp j) 0 + 1; linarith [hxBar_lt j, le_max_right (v.ofLp j) 0]⟩
      have hvBase_C : ((t₀, (0 : W), vBase) : E) ∈ C :=
        ⟨xBar, hxBar_mem, ht₀, hhMap_xBar.symm, fun j ↦ by
          change _ < max (-v.ofLp j) 0 + 1; linarith [hxBar_lt j, le_max_right (-v.ofLp j) 0]⟩
      have hsub := vsub_mem_vectorSpan ℝ hvPos_C hvBase_C
      have hv_eq : ((t₀, (0 : W), vPos) : E) -ᵥ ((t₀, (0 : W), vBase) : E) = (0, 0, v) := by
        ext j
        · simp
        · simp
        · change (max (v.ofLp j) 0 + 1) - (max (-v.ofLp j) 0 + 1) = v.ofLp j
          rcases le_total 0 (v.ofLp j) with hvj | hvj
          · rw [max_eq_left hvj, max_eq_right (by linarith)]; ring
          · rw [max_eq_right hvj, max_eq_left (by linarith)]; ring
      rwa [hv_eq] at hsub
    have hdu_gen : ∀ w ∈ hMap '' S, ∀ u : W, (u : EuclideanSpace ℝ (Fin m)) = w →
        ((0 : ℝ), u, (0 : EuclideanSpace ℝ (Fin M))) ∈ vectorSpan ℝ C := by
      rintro w ⟨x, hxS, rfl⟩ u hu_eq
      set tx : ℝ := max t₀ (((∑ i : Fin N, f i (x i)) - fStar) + 1)
      let vx : EuclideanSpace ℝ (Fin M) :=
        WithLp.toLp 2 (fun j ↦ max 0 (∑ i : Fin N, g j i (x i)) + 1)
      have hx_C : ((tx, u, vx) : E) ∈ C := ⟨x, hxS,
        by dsimp [tx]; linarith [le_max_right t₀ (((∑ i : Fin N, f i (x i)) - fStar) + 1)], hu_eq,
        fun j ↦ by change _ < max 0 _ + 1; linarith [le_max_right 0 (∑ i : Fin N, g j i (x i))]⟩
      have hxB_C : ((tx, (0 : W), vx) : E) ∈ C := ⟨xBar, hxBar_mem,
        by dsimp [tx]; linarith [le_max_left t₀ (((∑ i : Fin N, f i (x i)) - fStar) + 1)],
        hhMap_xBar.symm, fun j ↦ by
          change _ < max 0 _ + 1; linarith [hxBar_lt j, le_max_left 0 (∑ i : Fin N, g j i (x i))]⟩
      have hsub := vsub_mem_vectorSpan ℝ hx_C hxB_C
      rwa [show ((tx, u, vx) : E) -ᵥ (tx, (0 : W), vx) = (0, u, 0) by ext <;> simp] at hsub
    have hdu_sub : ∀ u : W, ((0 : ℝ), u, (0 : EuclideanSpace ℝ (Fin M))) ∈ vectorSpan ℝ C :=
      fun u ↦ Submodule.span_induction
        (p := fun w hw ↦ ((0 : ℝ), (⟨w, hw⟩ : W), (0 : EuclideanSpace ℝ (Fin M))) ∈ vectorSpan ℝ C)
        (fun w hw ↦ hdu_gen w hw ⟨w, Submodule.subset_span hw⟩ rfl)
        (by exact (vectorSpan ℝ C).zero_mem)
        (fun w₁ w₂ hw₁ hw₂ ih₁ ih₂ ↦ by
          rw [show ((0 : ℝ), (⟨w₁ + w₂, W.add_mem hw₁ hw₂⟩ : W),
              (0 : EuclideanSpace ℝ (Fin M))) = (0, ⟨w₁, hw₁⟩, 0) + (0, ⟨w₂, hw₂⟩, 0) by
            ext <;> simp]
          exact (vectorSpan ℝ C).add_mem ih₁ ih₂)
        (fun c w hw ih ↦ by
          rw [show ((0 : ℝ), (⟨c • w, W.smul_mem c hw⟩ : W), (0 : EuclideanSpace ℝ (Fin M))) =
              c • ((0 : ℝ), (⟨w, hw⟩ : W), 0) by ext <;> simp]
          exact (vectorSpan ℝ C).smul_mem c ih) u.2
    rw [show ((dt, du, dv) : E) = dt • ((1 : ℝ), (0 : W), (0 : EuclideanSpace ℝ (Fin M))) +
        (0, du, 0) + (0, 0, dv) by ext <;> simp]
    exact (vectorSpan ℝ C).add_mem
      ((vectorSpan ℝ C).add_mem ((vectorSpan ℝ C).smul_mem dt hdt) (hdu_sub du)) (hdv dv)
  obtain ⟨φ_neg, hφ_ne, hφ_max⟩ := geometric_hahn_banach_of_nonempty_interior_point hC_conv
    (fun h0 ↦ h0_not_mem (interior_subset h0))
    (hC_conv.interior_nonempty_iff_affineSpan_eq_top.mpr hC_aff_top)
  let φ : StrongDual ℝ E := -φ_neg
  have hφ_ne_zero : φ ≠ 0 := neg_ne_zero.mpr hφ_ne
  have hφ_nonneg : ∀ p ∈ C, 0 ≤ φ p := fun p hp ↦ by
    have hle := hφ_max p hp; simp only [map_zero] at hle; simpa [φ] using hle
  let α : ℝ := φ ((1 : ℝ), (0 : W), (0 : EuclideanSpace ℝ (Fin M)))
  let inW : W →L[ℝ] E := (ContinuousLinearMap.inr ℝ ℝ (W × EuclideanSpace ℝ (Fin M))).comp
    (ContinuousLinearMap.inl ℝ W (EuclideanSpace ℝ (Fin M)))
  let inM : EuclideanSpace ℝ (Fin M) →L[ℝ] E :=
    (ContinuousLinearMap.inr ℝ ℝ (W × EuclideanSpace ℝ (Fin M))).comp
      (ContinuousLinearMap.inr ℝ W (EuclideanSpace ℝ (Fin M)))
  let lamW : W := (InnerProductSpace.toDual ℝ W).symm (φ.comp inW)
  let mu0 : EuclideanSpace ℝ (Fin M) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin M))).symm (φ.comp inM)
  have hφ_decomp : ∀ (t : ℝ) (u : W) (v : EuclideanSpace ℝ (Fin M)),
      φ (t, u, v) = α * t + ⟪(lamW : EuclideanSpace ℝ (Fin m)), (u : EuclideanSpace ℝ (Fin m))⟫_ℝ +
        ∑ j : Fin M, mu0.ofLp j * v.ofLp j := fun t u v ↦ by
    have hp : ((t, u, v) : E) =
        t • ((1 : ℝ), (0 : W), (0 : EuclideanSpace ℝ (Fin M))) + inW u + inM v := by
      change ((t, u, v) : ℝ × W × EuclideanSpace ℝ (Fin M)) =
        t • ((1 : ℝ), (0 : W), (0 : EuclideanSpace ℝ (Fin M))) + (0, u, 0) + (0, 0, v)
      ext <;> simp
    rw [hp, map_add, map_add, map_smul, smul_eq_mul, mul_comm t α]
    have hu : φ (inW u) =
        ⟪(lamW : EuclideanSpace ℝ (Fin m)), (u : EuclideanSpace ℝ (Fin m))⟫_ℝ := by
      change (φ.comp inW) u = _; rw [show (φ.comp inW) u = ⟪lamW, u⟫_ℝ by simp [lamW],
        Submodule.coe_inner]
    have hv : φ (inM v) = ∑ j : Fin M, mu0.ofLp j * v.ofLp j := by
      change (φ.comp inM) v = _
      rw [show (φ.comp inM) v = ⟪mu0, v⟫_ℝ by simp [mu0], PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    rw [hu, hv]
  have hα_nonneg : 0 ≤ α := by
    by_contra hα_neg; push Not at hα_neg
    set tB : ℝ := (∑ i : Fin N, f i (xBar i)) - fStar
    set T : ℝ := max (tB + 1) (1 / (-α) + 1)
    have hT_C : ((T, (0 : W), (0 : EuclideanSpace ℝ (Fin M))) : E) ∈ C :=
      ⟨xBar, hxBar_mem, by dsimp [T]; linarith [le_max_left (tB + 1) (1 / (-α) + 1)],
        hhMap_xBar.symm, hxBar_lt⟩
    have hnn := hφ_nonneg _ hT_C; rw [hφ_decomp] at hnn
    simp only [ZeroMemClass.coe_zero, inner_zero_right, add_zero, WithLp.ofLp_zero,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hnn
    have hT_pos : 0 < T := (lt_add_of_pos_of_le (div_pos zero_lt_one (neg_pos.mpr hα_neg))
      zero_le_one).trans_le (le_max_right _ _)
    nlinarith
  have hmu0_nonneg : ∀ j : Fin M, 0 ≤ mu0.ofLp j := fun j ↦ by
    by_contra hneg; push Not at hneg
    set tB : ℝ := ((∑ i : Fin N, f i (xBar i)) - fStar) + 1
    set s : ℝ := (|α * tB| + 1) / (-mu0.ofLp j)
    have hs_pos : 0 < s :=
      div_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one) (neg_pos.mpr hneg)
    let vj : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun k ↦ if k = j then s else 0)
    have hvj_C : ((tB, (0 : W), vj) : E) ∈ C := ⟨xBar, hxBar_mem, by dsimp [tB]; linarith,
      hhMap_xBar.symm, fun k ↦ by
        change ∑ i : Fin N, g k i (xBar i) < if k = j then s else 0
        split_ifs <;> linarith [hxBar_lt k]⟩
    have hnn := hφ_nonneg _ hvj_C; rw [hφ_decomp] at hnn
    have hsum_vj : ∑ k : Fin M, mu0.ofLp k * vj.ofLp k = mu0.ofLp j * s := by
      have hterm : ∀ k : Fin M, mu0.ofLp k * vj.ofLp k = if k = j then mu0.ofLp j * s else 0 :=
        fun k ↦ by
          change mu0.ofLp k * (if k = j then s else 0) = _
          split_ifs with hkj; · subst hkj; ring
          · ring
      simp [hterm]
    rw [ZeroMemClass.coe_zero, inner_zero_right, add_zero, hsum_vj] at hnn
    have hmul : mu0.ofLp j * s = -(|α * tB| + 1) := by
      dsimp only [s]
      calc mu0.ofLp j * ((|α * tB| + 1) / -mu0.ofLp j)
          = -((-mu0.ofLp j) * ((|α * tB| + 1) / (-mu0.ofLp j))) := by ring
        _ = -(|α * tB| + 1) := by rw [mul_div_cancel₀ _ (neg_ne_zero.mpr hneg.ne)]
    linarith [le_abs_self (α * tB)]
  have hα_pos : 0 < α := by
    rcases eq_or_lt_of_le hα_nonneg with hα_zero | hα_pos
    · exfalso
      have hα0 : α = 0 := hα_zero.symm
      have hmu0_zero : ∀ j : Fin M, mu0.ofLp j = 0 := by
        set tB : ℝ := ((∑ i : Fin N, f i (xBar i)) - fStar) + 1
        let vH : EuclideanSpace ℝ (Fin M) :=
          WithLp.toLp 2 (fun k ↦ (1 / 2 : ℝ) * ∑ i : Fin N, g k i (xBar i))
        have hvH_C : ((tB, (0 : W), vH) : E) ∈ C := ⟨xBar, hxBar_mem, by dsimp [tB]; linarith,
          hhMap_xBar.symm, fun k ↦ by
            change ∑ i, g k i (xBar i) < (1 / 2 : ℝ) * ∑ i, g k i (xBar i); linarith [hxBar_lt k]⟩
        have hnn := hφ_nonneg _ hvH_C
        rw [hφ_decomp, hα0, zero_mul, ZeroMemClass.coe_zero, inner_zero_right, zero_add,
          zero_add] at hnn
        have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)), mu0.ofLp k * vH.ofLp k ≤ 0 :=
          fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hmu0_nonneg k)
            (by change (1 / 2 : ℝ) * _ ≤ 0; linarith [hxBar_lt k])
        have hzero := le_antisymm (Finset.sum_nonpos hterm) hnn
        have hall : ∀ k ∈ (Finset.univ : Finset (Fin M)), -(mu0.ofLp k * vH.ofLp k) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun k hk ↦ by linarith [hterm k hk])).mp
            (by rw [Finset.sum_neg_distrib, hzero, neg_zero])
        intro j
        have hj0 := neg_eq_zero.mp (hall j (Finset.mem_univ j))
        have hvj : vH.ofLp j < 0 := by change (1 / 2 : ℝ) * _ < 0; linarith [hxBar_lt j]
        exact (mul_eq_zero.mp hj0).resolve_right hvj.ne
      have hlam_nn : ∀ w ∈ hMap '' S, 0 ≤ ⟪(lamW : EuclideanSpace ℝ (Fin m)), w⟫_ℝ := by
        rintro w ⟨x, hxS, rfl⟩
        set tx : ℝ := ((∑ i : Fin N, f i (x i)) - fStar) + 1
        let vx : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun k ↦ (∑ i, g k i (x i)) + 1)
        have hx_C : ((tx, (⟨hMap x, Submodule.subset_span ⟨x, hxS, rfl⟩⟩ : W), vx) : E) ∈ C :=
          ⟨x, hxS, by dsimp [tx]; linarith, rfl, fun k ↦ by change _ < _ + 1; linarith⟩
        have hnn := hφ_nonneg _ hx_C; rw [hφ_decomp, hα0, zero_mul, zero_add] at hnn
        have hs0 : ∑ j : Fin M, mu0.ofLp j * vx.ofLp j = 0 := by simp [hmu0_zero]
        linarith
      have hlam_zero : ∀ w ∈ hMap '' S, ⟪(lamW : EuclideanSpace ℝ (Fin m)), w⟫_ℝ = 0 := by
        intro w hw
        obtain ⟨ε, hε_pos, hw_neg⟩ := hW_symm w hw
        have h1 := hlam_nn w hw
        have h2 := hlam_nn (-(ε • w)) hw_neg
        rw [inner_neg_right, inner_smul_right] at h2; nlinarith
      have hlamW_orth : ∀ u : W, ⟪lamW, u⟫_ℝ = 0 := fun u ↦ by
        rw [Submodule.coe_inner]
        exact Submodule.span_induction
          (p := fun w _ ↦ ⟪(lamW : EuclideanSpace ℝ (Fin m)), w⟫_ℝ = 0) hlam_zero
          (inner_zero_right _) (fun _ _ _ _ ih₁ ih₂ ↦ by rw [inner_add_right, ih₁, ih₂, add_zero])
          (fun c _ _ ih ↦ by rw [inner_smul_right, ih, mul_zero]) u.2
      have hlamW_zero : lamW = 0 := inner_self_eq_zero.mp (hlamW_orth lamW)
      apply hφ_ne_zero; apply ContinuousLinearMap.ext; rintro ⟨t, u, v⟩
      rw [hφ_decomp, hα0, hlamW_zero]; simp [hmu0_zero]
    · exact hα_pos
  let lamStar : EuclideanSpace ℝ (Fin m) := α⁻¹ • (lamW : EuclideanSpace ℝ (Fin m))
  let muStar : EuclideanSpace ℝ (Fin M) := α⁻¹ • mu0
  have hmuStar_mem : muStar ∈ nonnegOrthant M := fun j ↦
    mul_nonneg (inv_nonneg.mpr hα_pos.le) (hmu0_nonneg j)
  have hmin_lag : ∀ x : BlockVec n, (∀ i : Fin N, x i ∈ X i) →
      fStar ≤ lagrangian f A b g x lamStar muStar := by
    intro x hxS; by_contra hlt; push Not at hlt
    set Lx : ℝ := lagrangian f A b g x lamStar muStar
    set gap : ℝ := fStar - Lx
    have hgap_pos : 0 < gap := sub_pos.mpr hlt
    set δg : ℝ := gap / (2 * ((∑ j : Fin M, muStar.ofLp j) + 1))
    have hsum_mu_nn : 0 ≤ ∑ j : Fin M, muStar.ofLp j := Finset.sum_nonneg fun j _ ↦ hmuStar_mem j
    have hδg_pos : 0 < δg := div_pos hgap_pos (by positivity)
    let ux : W := ⟨hMap x, Submodule.subset_span ⟨x, hxS, rfl⟩⟩
    let vx : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun j ↦ (∑ i, g j i (x i)) + δg)
    set tx : ℝ := (∑ i : Fin N, f i (x i)) - fStar + gap / 2
    have hx_C : ((tx, ux, vx) : E) ∈ C :=
      ⟨x, hxS, by dsimp [tx]; linarith, rfl, fun j ↦ by change _ < _ + δg; linarith⟩
    have hnn := hφ_nonneg _ hx_C; rw [hφ_decomp] at hnn
    have hdiv : 0 ≤ tx + ⟪lamStar, hMap x⟫_ℝ + ∑ j : Fin M, muStar.ofLp j * vx.ofLp j := by
      have h1 : α * ⟪lamStar, hMap x⟫_ℝ = ⟪(lamW : EuclideanSpace ℝ (Fin m)), hMap x⟫_ℝ := by
        dsimp only [lamStar]; rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hα_pos.ne',
          one_mul]
      have h2 : α * (∑ j : Fin M, muStar.ofLp j * vx.ofLp j) =
          ∑ j : Fin M, mu0.ofLp j * vx.ofLp j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change α * ((α⁻¹ * mu0.ofLp j) * vx.ofLp j) = mu0.ofLp j * vx.ofLp j
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]
      have h3 : ⟪(lamW : EuclideanSpace ℝ (Fin m)), (ux : EuclideanSpace ℝ (Fin m))⟫_ℝ =
          ⟪(lamW : EuclideanSpace ℝ (Fin m)), hMap x⟫_ℝ := rfl
      nlinarith
    have hvx_sum : ∑ j : Fin M, muStar.ofLp j * vx.ofLp j =
        (∑ j : Fin M, muStar.ofLp j * ∑ i : Fin N, g j i (x i)) +
          δg * (∑ j : Fin M, muStar.ofLp j) := by
      have ht : ∀ j : Fin M, muStar.ofLp j * vx.ofLp j =
          muStar.ofLp j * (∑ i, g j i (x i)) + δg * muStar.ofLp j := fun j ↦ by
        change muStar.ofLp j * ((∑ i, g j i (x i)) + δg) = _; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hexpand : tx + ⟪lamStar, hMap x⟫_ℝ + ∑ j : Fin M, muStar.ofLp j * vx.ofLp j =
        -gap + gap / 2 + δg * (∑ j : Fin M, muStar.ofLp j) := by
      rw [hvx_sum]; dsimp only [tx, gap, Lx, lagrangian, hMap]; ring
    have hδg_bound : δg * (∑ j : Fin M, muStar.ofLp j) < gap / 2 := by
      dsimp only [δg]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith [hexpand]
  have hxStar_eq : lagrangian f A b g xStar lamStar muStar = fStar := by
    refine le_antisymm ?_ (hmin_lag xStar hopt.1.1)
    dsimp only [lagrangian]; rw [hopt.1.2.1, sub_self, inner_zero_right, add_zero]
    have hnp : ∑ j : Fin M, muStar.ofLp j * ∑ i : Fin N, g j i (xStar i) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hmuStar_mem j) (hopt.1.2.2 j)
    linarith [show fStar = ∑ i : Fin N, f i (xStar i) from rfl]
  refine ⟨lamStar, muStar, hopt.1.1, hmuStar_mem, fun lam mu hmu ↦ ?_, fun x hxS ↦ ?_⟩
  · rw [hxStar_eq]; dsimp only [lagrangian]; rw [hopt.1.2.1, sub_self, inner_zero_right, add_zero]
    have hnp : ∑ j : Fin M, mu.ofLp j * ∑ i : Fin N, g j i (xStar i) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hmu j) (hopt.1.2.2 j)
    linarith [show fStar = ∑ i : Fin N, f i (xStar i) from rfl]
  · rw [hxStar_eq]; exact hmin_lag x hxS

end ProblemAndSaddle

/-! ### 3. Proximal Minimization Three-Point Lemma and Constrained Attainment -/

section ProximalMinimization

/-- **Proximal three-point inequality** (Lemma 2.1, `lem: Proximal Minimization`,
`main.tex:261-266`): if $\theta$ is convex on $\mathcal{Z}$, $\rho > 0$, and
$\widehat{z} \in \mathcal{Z}$ minimizes $z \mapsto \theta(z) + \frac{1}{2\rho}\lVert z - \bar{z}
\rVert^2$ on $\mathcal{Z}$, then
$2\rho(\theta(\widehat{z}) - \theta(z)) \le \lVert \bar{z} - z \rVert^2 -
\lVert \widehat{z} - z \rVert^2 - \lVert \widehat{z} - \bar{z} \rVert^2$ for all
$z \in \mathcal{Z}$. -/
theorem prox_min_three_point_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z : Set E} {θ : E → ℝ} {ρ : ℝ} {zBar zHat z : E}
    (hθ : ConvexOn ℝ Z θ) (hρ : 0 < ρ) (hzHat : zHat ∈ Z)
    (hmin : IsMinOn (fun w ↦ θ w + (1 / (2 * ρ)) * ‖w - zBar‖ ^ 2) Z zHat) (hz : z ∈ Z) :
    2 * ρ * (θ zHat - θ z) ≤ ‖zBar - z‖ ^ 2 - ‖zHat - z‖ ^ 2 - ‖zHat - zBar‖ ^ 2 := by
  by_contra hlt; push Not at hlt
  set δ : ℝ := 2 * ρ * (θ zHat - θ z) - (‖zBar - z‖ ^ 2 - ‖zHat - z‖ ^ 2 - ‖zHat - zBar‖ ^ 2)
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  set D : ℝ := ‖z - zHat‖ ^ 2
  have hD_nn : 0 ≤ D := sq_nonneg _
  set t : ℝ := min (1 / 2) (δ / (2 * (D + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have ht0 : 0 ≤ t := ht_pos.le
  have ht1 : 0 ≤ 1 - t := by linarith [min_le_left (1 / 2) (δ / (2 * (D + 1)))]
  set zt : E := (1 - t) • zHat + t • z
  have hθ_conv : θ zt ≤ (1 - t) * θ zHat + t * θ z := by
    simpa only [smul_eq_mul] using hθ.2 hzHat hz ht1 ht0 (by ring)
  have hopt : θ zHat + (1 / (2 * ρ)) * ‖zHat - zBar‖ ^ 2 ≤
      θ zt + (1 / (2 * ρ)) * ‖zt - zBar‖ ^ 2 := hmin (hθ.1 hzHat hz ht1 ht0 (by ring))
  have hnorm_zt : ‖zt - zBar‖ ^ 2 =
      ‖zHat - zBar‖ ^ 2 + 2 * t * ⟪zHat - zBar, z - zHat⟫_ℝ + t ^ 2 * D := by
    rw [show zt - zBar = (zHat - zBar) + t • (z - zHat) by dsimp [zt]; module,
      norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0]
    dsimp only [D]; ring
  have hthree : 2 * ⟪zHat - zBar, z - zHat⟫_ℝ =
      ‖zBar - z‖ ^ 2 - ‖zHat - z‖ ^ 2 - ‖zHat - zBar‖ ^ 2 := by
    have hsq := norm_add_sq_real (zHat - zBar) (z - zHat)
    rw [show (zHat - zBar) + (z - zHat) = z - zBar by abel, norm_sub_rev z zBar,
      norm_sub_rev z zHat] at hsq
    linarith
  have hquad_id : ‖zt - zBar‖ ^ 2 - ‖zHat - zBar‖ ^ 2 =
      t * (‖zBar - z‖ ^ 2 - ‖zHat - z‖ ^ 2 - ‖zHat - zBar‖ ^ 2) + t ^ 2 * D := by
    calc ‖zt - zBar‖ ^ 2 - ‖zHat - zBar‖ ^ 2
        = t * (2 * ⟪zHat - zBar, z - zHat⟫_ℝ) + t ^ 2 * D := by linarith [hnorm_zt]
      _ = t * (‖zBar - z‖ ^ 2 - ‖zHat - z‖ ^ 2 - ‖zHat - zBar‖ ^ 2) + t ^ 2 * D := by rw [hthree]
  have hmul_opt : 2 * ρ * (θ zHat - θ zt) ≤ ‖zt - zBar‖ ^ 2 - ‖zHat - zBar‖ ^ 2 := by
    have hdiff : θ zHat - θ zt ≤ (1 / (2 * ρ)) * (‖zt - zBar‖ ^ 2 - ‖zHat - zBar‖ ^ 2) := by
      linarith
    have hp2 : 0 < 2 * ρ := by positivity
    calc 2 * ρ * (θ zHat - θ zt)
        ≤ 2 * ρ * ((1 / (2 * ρ)) * (‖zt - zBar‖ ^ 2 - ‖zHat - zBar‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hdiff hp2.le
      _ = ‖zt - zBar‖ ^ 2 - ‖zHat - zBar‖ ^ 2 := by field_simp [hp2.ne']
  have hθ_step : t * (2 * ρ * (θ zHat - θ z)) ≤ 2 * ρ * (θ zHat - θ zt) := by
    have h1 : t * (θ zHat - θ z) ≤ θ zHat - θ zt := by linarith
    nlinarith
  have ht_δ : t * δ ≤ t ^ 2 * D := by dsimp only [δ]; linarith [hθ_step, hmul_opt, hquad_id]
  have hδ_le : δ ≤ t * D := le_of_mul_le_mul_left (by simpa [sq, mul_assoc] using ht_δ) ht_pos
  have htD_lt : t * D < δ := by
    calc t * D ≤ (δ / (2 * (D + 1))) * D :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hD_nn
      _ < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-- Existence and uniqueness of minimizers for strongly convex continuous functions on nonempty
closed convex sets in finite-dimensional real inner product spaces. -/
theorem existsUnique_isMinOn_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Z : Set E} {φ : E → ℝ} {m : ℝ}
    (hZ_ne : Z.Nonempty) (hZ_closed : IsClosed Z) (hm : 0 < m)
    (hφ_sc : StrongConvexOn Z m φ) (hφ_cont : ContinuousOn φ Z) :
    ∃! zHat : E, zHat ∈ Z ∧ IsMinOn φ Z zHat := by
  obtain ⟨z₀, hz₀⟩ := hZ_ne
  have hZ_conv : Convex ℝ Z := hφ_sc.1
  set S₁ : Set E := Z ∩ Metric.closedBall z₀ 1
  obtain ⟨z₁, _, hz₁_min⟩ := ((isCompact_closedBall z₀ 1).inter_left hZ_closed).exists_isMinOn
    ⟨z₀, hz₀, Metric.mem_closedBall_self zero_le_one⟩ (hφ_cont.mono inter_subset_left)
  set μ : ℝ := φ z₁
  have hμ_le : μ ≤ φ z₀ := hz₁_min ⟨hz₀, Metric.mem_closedBall_self zero_le_one⟩
  set R : ℝ := max 1 ((2 * (φ z₀ - μ) / m) + 2)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨zHat, hzHat_SR, hzHat_minSR⟩ :=
    ((isCompact_closedBall z₀ R).inter_left hZ_closed).exists_isMinOn
      ⟨z₀, hz₀, Metric.mem_closedBall_self hR_pos.le⟩ (hφ_cont.mono inter_subset_left)
  have hzHat_le_z₀ : φ zHat ≤ φ z₀ := hzHat_minSR ⟨hz₀, Metric.mem_closedBall_self hR_pos.le⟩
  have hzHat_min : IsMinOn φ Z zHat := fun w hwZ ↦ by
    change φ zHat ≤ φ w
    by_cases hw_ball : w ∈ Metric.closedBall z₀ R
    · exact hzHat_minSR ⟨hwZ, hw_ball⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hw_ball
      have h1_lt : 1 < ‖w - z₀‖ := lt_of_le_of_lt (le_max_left _ _) hw_ball
      set d : ℝ := ‖w - z₀‖
      have hd_pos : 0 < d := zero_lt_one.trans h1_lt
      set t : ℝ := 1 / d
      have ht_pos : 0 < t := div_pos zero_lt_one hd_pos
      have ht_lt : t < 1 := (div_lt_one hd_pos).mpr h1_lt
      set wt : E := (1 - t) • z₀ + t • w
      have hwt_Z : wt ∈ Z := hZ_conv hz₀ hwZ (sub_nonneg.mpr ht_lt.le) ht_pos.le (by ring)
      have hwt_norm : ‖wt - z₀‖ = 1 := by
        rw [show wt - z₀ = t • (w - z₀) by dsimp [wt]; module, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        exact one_div_mul_cancel hd_pos.ne'
      have hμ_wt : μ ≤ φ wt :=
        hz₁_min ⟨hwt_Z, by rw [Metric.mem_closedBall, dist_eq_norm, hwt_norm]⟩
      have hsc := hφ_sc.2 hz₀ hwZ (sub_nonneg.mpr ht_lt.le) ht_pos.le (by ring)
      simp only [smul_eq_mul] at hsc
      rw [show ‖z₀ - w‖ = d by dsimp [d]; rw [norm_sub_rev]] at hsc
      have htd : t * d = 1 := one_div_mul_cancel hd_pos.ne'
      have h1td : (1 - t) * d = d - 1 := by calc (1 - t) * d = d - t * d := by ring
        _ = d - 1 := by rw [htd]
      have hq : m / 2 * (1 - t) * t * d ^ 2 = (m / 2) * (d - 1) := by
        calc m / 2 * (1 - t) * t * d ^ 2 = (m / 2) * ((1 - t) * d) * (t * d) := by ring
          _ = (m / 2) * (d - 1) := by rw [h1td, htd]; ring
      have hmul_d : d * μ ≤ (d - 1) * φ z₀ + φ w - (m / 2) * (d - 1) * d := by
        have h1 : μ ≤ (1 - t) * φ z₀ + t * φ w - (m / 2) * (d - 1) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hd_pos.le
        have hexp : d * ((1 - t) * φ z₀ + t * φ w - (m / 2) * (d - 1)) =
            (d - 1) * φ z₀ + φ w - (m / 2) * (d - 1) * d := by
          calc d * ((1 - t) * φ z₀ + t * φ w - (m / 2) * (d - 1))
              = ((1 - t) * d) * φ z₀ + (t * d) * φ w - (m / 2) * (d - 1) * d := by ring
            _ = (d - 1) * φ z₀ + φ w - (m / 2) * (d - 1) * d := by rw [h1td, htd]; ring
        rwa [hexp] at h2
      have hd_gt : (2 * (φ z₀ - μ) / m) + 2 < d := lt_of_le_of_lt (le_max_right _ _) hw_ball
      have hm_grow : φ z₀ - μ < (m / 2) * (d - 1) := by
        have h2 : 2 * (φ z₀ - μ) < (d - 1) * m := (div_lt_iff₀ hm).mp (by linarith)
        linarith
      exact hzHat_le_z₀.trans (by nlinarith : φ z₀ < φ w).le
  refine ⟨zHat, ⟨hzHat_SR.1, hzHat_min⟩, fun y ⟨hyZ, hy_min⟩ ↦ ?_⟩
  by_contra hy_ne
  have heq : φ y = φ zHat := le_antisymm (hy_min hzHat_SR.1) (hzHat_min hyZ)
  have hmid_Z : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • zHat ∈ Z :=
    hZ_conv hyZ hzHat_SR.1 (by norm_num) (by norm_num) (by norm_num)
  have hmid_sc := @hφ_sc.2 y hyZ zHat hzHat_SR.1 (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmid_sc
  have hpos : 0 < m / 2 * (1 / 2) * (1 / 2) * ‖y - zHat‖ ^ 2 := by
    have hn : 0 < ‖y - zHat‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne); positivity
  have hle_mid : φ zHat ≤ φ ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • zHat) := hzHat_min hmid_Z
  linarith

/-- Proximal regularization $z \mapsto \theta(z) + \frac{1}{2\rho}\lVert z - \bar{z} \rVert^2$ is
$(1/\rho)$-strongly convex on $\mathcal{Z}$. -/
theorem strongConvexOn_add_prox_term {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z : Set E} {θ : E → ℝ} {ρ : ℝ} (hθ : ConvexOn ℝ Z θ) (hρ : 0 < ρ) (zBar : E) :
    StrongConvexOn Z (1 / ρ) (fun z ↦ θ z + (1 / (2 * ρ)) * ‖z - zBar‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hfun : (fun x ↦ θ x + 1 / (2 * ρ) * ‖x - zBar‖ ^ 2 - 1 / ρ / 2 * ‖x‖ ^ 2) =
      fun x ↦ θ x + ((1 / (2 * ρ)) * ‖zBar‖ ^ 2 - ⟪(1 / ρ) • zBar, x⟫_ℝ) := by
    ext x; rw [norm_sub_sq_real, real_inner_smul_left, real_inner_comm zBar x]
    field_simp [hρ.ne']; ring
  rw [hfun]
  refine hθ.add ⟨hθ.1, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
  have h1 : (1 / (2 * ρ)) * ‖zBar‖ ^ 2 = (a + b) * ((1 / (2 * ρ)) * ‖zBar‖ ^ 2) := by
    rw [hab, one_mul]
  linarith

/-- Existence and uniqueness of constrained proximal minimizers on nonempty closed convex sets. -/
theorem existsUnique_isMinOn_prox {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Z : Set E} {θ : E → ℝ} {ρ : ℝ}
    (hZ_ne : Z.Nonempty) (hZ_closed : IsClosed Z) (hθ_conv : ConvexOn ℝ Z θ)
    (hθ_cont : ContinuousOn θ Z) (hρ : 0 < ρ) (zBar : E) :
    ∃! zHat : E, zHat ∈ Z ∧
      IsMinOn (fun z ↦ θ z + (1 / (2 * ρ)) * ‖z - zBar‖ ^ 2) Z zHat :=
  existsUnique_isMinOn_of_strongConvexOn hZ_ne hZ_closed (one_div_pos.mpr hρ)
    (strongConvexOn_add_prox_term hθ_conv hρ zBar)
    (hθ_cont.add (Continuous.continuousOn (by fun_prop)))

end ProximalMinimization

end Papers.arxiv_2103_13560
