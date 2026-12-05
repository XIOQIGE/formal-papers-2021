module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shisheng Cui, Barbara Franci,
Sergio Grammatico, Uday V. Shanbhag, Mathias Staudigl, "A relaxed-inertial
forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium
seeking", arXiv:2103.13115 (v1), https://arxiv.org/abs/2103.13115.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import Papers.arxiv_2103_13115.GameEquilibrium
public import Papers.arxiv_2103_13115.PrimalDualSpace

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Graph Laplacian Spectral Bounds, Maximal Monotone Splitting, and Zero-Set Correspondence

Formalizes the quadratic-form, operator-norm, consensus-nullspace, and zero-sum range properties
of the weighted and tensorized communication graph Laplacians $\mathbf{L}$ and $\bar{\mathbf{L}}$,
Lemma 1 on maximal monotonicity and Lipschitz bounds of $V = V_1 + V_2$ and
$T$, and Proposition 1 characterizing $\mathrm{zer}(V + T)$ and its primal projection as the
variational generalized Nash equilibria of the coupled composite game for Section II.B of Shisheng
Cui, Barbara Franci, Sergio Grammatico, Uday V. Shanbhag, and Mathias Staudigl, *"A
relaxed-inertial forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium
seeking"* (`arXiv:2103.13115v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_13115.isSymm_weightedLaplacianMatrix`,
  `Papers.arxiv_2103_13115.inner_weightedLaplacian_eq_half_sum_sq`,
  `Papers.arxiv_2103_13115.norm_weightedLaplacian_le_two_mul_maxWeightedDegree`,
  `Papers.arxiv_2103_13115.maxWeightedDegree_le_norm_weightedLaplacian`,
  `Papers.arxiv_2103_13115.weightedLaplacian_eq_zero_iff`,
  `Papers.arxiv_2103_13115.exists_weightedLaplacian_eq_iff`,
  `Papers.arxiv_2103_13115.norm_tensorizedLaplacian_le`,
  `Papers.arxiv_2103_13115.tensorizedLaplacian_eq_zero_iff`,
  `Papers.arxiv_2103_13115.exists_tensorizedLaplacian_eq_iff`.
- `Papers.arxiv_2103_13115.isMonotoneOperator_distributedForwardOp`,
  `Papers.arxiv_2103_13115.lipschitzWith_distributedForwardOp`,
  `Papers.arxiv_2103_13115.isMaximalMonotone_distributedForwardOp`,
  `Papers.arxiv_2103_13115.isMaximalMonotone_subdifferential_nonsmoothCost`,
  `Papers.arxiv_2103_13115.convexNormalCone_collectiveNonnegOrthant_eq`,
  `Papers.arxiv_2103_13115.isMaximalMonotone_distributedSubdiffOp`,
  `Papers.arxiv_2103_13115.isMaximalMonotone_distributedInclusionOp`.
- `Papers.arxiv_2103_13115.mem_zeroSet_distributedInclusionOp_iff_exists_isKKTVariationalPair`,
  `Papers.arxiv_2103_13115.exists_aux_mem_zeroSet_distributedInclusionOp_of_isKKTVariationalPair`,
  `Papers.arxiv_2103_13115.image_primalProj_zeroSet_distributedInclusionOp`,
  `Papers.arxiv_2103_13115.isVariationalGNE_primalProj_of_mem_zeroSet`,
  `Papers.arxiv_2103_13115.isClosed_zeroSet_distributedInclusionOp`,
  `Papers.arxiv_2103_13115.convex_zeroSet_distributedInclusionOp`,
  `Papers.arxiv_2103_13115.nonempty_zeroSet_distributedInclusionOp`.

## Source correspondence

Anchored to `Fast-main_v8.tex`, Section II.B: Standing Assumption 5
and Laplacian identities (lines 649–654), Lemma 1 (lines 663–674), and
Proposition 1 (lines 688–693).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_13115

open MonotoneOperator Set
open scoped InnerProductSpace NNReal

/-! ### Weighted and tensorized communication graph Laplacians -/

section GraphLaplacians

variable {N m : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}

/-- Symmetry $\mathbf{L}^\top = \mathbf{L}$ of `weightedLaplacianMatrix W`. -/
theorem isSymm_weightedLaplacianMatrix (hW : W.IsSymm) : (weightedLaplacianMatrix W).IsSymm := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [weightedLaplacianMatrix_def]
  · simp [weightedLaplacianMatrix_def, Matrix.transpose_apply, hij, Ne.symm hij, hW.apply j i]

/-- Self-adjointness $\langle x, \mathbf{L} y \rangle = \langle \mathbf{L} x, y \rangle$. -/
theorem inner_weightedLaplacian_symm (hW : W.IsSymm) (x y : EuclideanSpace ℝ (Fin N)) :
    ⟪x, weightedLaplacian W y⟫_ℝ = ⟪weightedLaplacian W x, y⟫_ℝ := by
  have hL := isSymm_weightedLaplacianMatrix hW
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, weightedLaplacian_apply,
    Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hL.apply i j]; ring

/-- Edge-difference quadratic form $\langle x, \mathbf{L} x \rangle =
\frac{1}{2} \sum_{i,j} w_{i,j} (x_i - x_j)^2$. -/
theorem inner_weightedLaplacian_eq_half_sum_sq (hW : W.IsSymm) (x : EuclideanSpace ℝ (Fin N)) :
    ⟪x, weightedLaplacian W x⟫_ℝ =
      (1 / 2) * ∑ i : Fin N, ∑ j : Fin N, W i j * (x i - x j) ^ 2 := by
  have h1 : ⟪x, weightedLaplacian W x⟫_ℝ = ∑ i, ∑ j, W i j * (x i - x j) * x i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      weightedLaplacian_apply_eq_sum_sub, Finset.sum_mul]
  have h2 : (∑ i, ∑ j, W i j * (x i - x j) * x i) = ∑ i, ∑ j, W i j * (x j - x i) * x j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hW.apply i j]
  have h3 : (∑ i, ∑ j, W i j * (x i - x j) * x i) + ∑ i, ∑ j, W i j * (x j - x i) * x j =
      ∑ i, ∑ j, W i j * (x i - x j) ^ 2 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Positive semidefiniteness $\langle x, \mathbf{L} x \rangle \ge 0$. -/
theorem inner_weightedLaplacian_nonneg (hW : W.IsSymm) (hnn : ∀ i j, 0 ≤ W i j)
    (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ ⟪x, weightedLaplacian W x⟫_ℝ := by
  rw [inner_weightedLaplacian_eq_half_sum_sq hW]; exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) (sq_nonneg _))

/-- Operator-norm upper bound $\|\mathbf{L}\|_{\mathrm{op}} \le 2\Delta$ in terms of $\Delta$. -/
theorem norm_weightedLaplacian_le_two_mul_maxWeightedDegree [NeZero N] (hW : W.IsSymm)
    (hnn : ∀ i j, 0 ≤ W i j) : ‖weightedLaplacian W‖ ≤ 2 * maxWeightedDegree W := by
  have hdeg_nn : ∀ i, 0 ≤ weightedDegree W i := fun i ↦ by
    rw [weightedDegree_def]; exact Finset.sum_nonneg fun j _ ↦ hnn i j
  have hdeg_le : ∀ i, weightedDegree W i ≤ maxWeightedDegree W := fun i ↦ by
    rw [maxWeightedDegree_def]; exact Finset.le_sup' (weightedDegree W) (Finset.mem_univ i)
  have hΔ : 0 ≤ maxWeightedDegree W := (hdeg_nn 0).trans (hdeg_le 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hrow : ∀ i : Fin N, ‖weightedLaplacian W x i‖ ^ 2 ≤
      maxWeightedDegree W * ∑ j, W i j * (2 * ‖x i‖ ^ 2 + 2 * ‖x j‖ ^ 2) := fun i ↦ by
    rw [Real.norm_eq_abs, sq_abs, weightedLaplacian_apply_eq_sum_sub]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun j ↦ Real.sqrt (W i j)) (fun j ↦ Real.sqrt (W i j) * (x i - x j))
    have hl : (∑ j, Real.sqrt (W i j) * (Real.sqrt (W i j) * (x i - x j))) =
        ∑ j, W i j * (x i - x j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hnn i j)]
    have hr1 : (∑ j, Real.sqrt (W i j) ^ 2) = weightedDegree W i := by
      rw [weightedDegree_def]; exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hnn i j)
    have hr2 : (∑ j, (Real.sqrt (W i j) * (x i - x j)) ^ 2) = ∑ j, W i j * (x i - x j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hnn i j)]
    rw [hl, hr1, hr2] at hcs
    exact hcs.trans ((mul_le_mul_of_nonneg_right (hdeg_le i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (by simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (x i + x j)]) (hnn i j)) hΔ))
  have hcol : (∑ i, ∑ j, W i j * ‖x j‖ ^ 2) = ∑ j, weightedDegree W j * ‖x j‖ ^ 2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, weightedDegree_def]
    exact congrArg (· * _) (Finset.sum_congr rfl fun i _ ↦ hW.apply j i)
  have hdeg_sum : (∑ i, weightedDegree W i * ‖x i‖ ^ 2) ≤ maxWeightedDegree W * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdeg_le i) (sq_nonneg _)
  have hsq : ‖weightedLaplacian W x‖ ^ 2 ≤ (2 * maxWeightedDegree W * ‖x‖) ^ 2 := by
    calc ‖weightedLaplacian W x‖ ^ 2 = ∑ i, ‖weightedLaplacian W x i‖ ^ 2 :=
          EuclideanSpace.norm_sq_eq _
      _ ≤ ∑ i, maxWeightedDegree W * ∑ j, W i j * (2 * ‖x i‖ ^ 2 + 2 * ‖x j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = maxWeightedDegree W * (2 * (∑ i, weightedDegree W i * ‖x i‖ ^ 2) +
            2 * ∑ i, ∑ j, W i j * ‖x j‖ ^ 2) := by
          rw [← Finset.mul_sum]; congr 1
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
            ← weightedDegree_def, mul_comm (weightedDegree W _) 2, mul_assoc, ← Finset.mul_sum]
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (2 * maxWeightedDegree W * ‖x‖) ^ 2 := by rw [hcol, mul_pow, mul_pow]; nlinarith
  nlinarith [norm_nonneg (weightedLaplacian W x), mul_nonneg hΔ (norm_nonneg x)]

/-- Lower bound $\Delta \le \|\mathbf{L}\|_{\mathrm{op}}$ for zero-diagonal nonnegative $W$. -/
theorem maxWeightedDegree_le_norm_weightedLaplacian [NeZero N] (hdiag : ∀ i, W i i = 0)
    (hnn : ∀ i j, 0 ≤ W i j) : maxWeightedDegree W ≤ ‖weightedLaplacian W‖ := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (weightedDegree W)
  let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i₀ (1 : ℝ)
  have hLe : weightedLaplacian W e i₀ = weightedDegree W i₀ := by
    rw [weightedLaplacian_apply, Finset.sum_eq_single i₀]
    · simp [e, hdiag i₀]
    · intro j _ hji; classical simp [e, EuclideanSpace.single, hji.symm]
    · intro h; exact False.elim (h (Finset.mem_univ i₀))
  have hdeg : 0 ≤ weightedDegree W i₀ := by
    rw [weightedDegree_def]; exact Finset.sum_nonneg fun j _ ↦ hnn i₀ j
  calc maxWeightedDegree W = ‖weightedLaplacian W e i₀‖ := by
          rw [maxWeightedDegree_def, hi₀, hLe, Real.norm_of_nonneg hdeg]
    _ ≤ ‖weightedLaplacian W e‖ := PiLp.norm_apply_le (weightedLaplacian W e) i₀
    _ ≤ ‖weightedLaplacian W‖ * ‖e‖ := ContinuousLinearMap.le_opNorm (weightedLaplacian W) e
    _ = ‖weightedLaplacian W‖ := by simp [e]

/-- Zero-sum property $\sum_{i=1}^N (\mathbf{L} x)_i = 0$ for symmetric $\mathbf{W}$. -/
theorem sum_weightedLaplacian_apply (hW : W.IsSymm) (x : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, weightedLaplacian W x i = 0 := by
  simp_rw [weightedLaplacian_apply_eq_sum_sub]
  have hswap : (∑ i, ∑ j, W i j * (x i - x j)) = -(∑ i, ∑ j, W i j * (x i - x j)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hW.apply j i]; ring
  linarith

/-- Consensus nullspace $\mathrm{null}(\mathbf{L}) = \{a \mathbf{1}_N \mid a \in \mathbb{R}\}$. -/
theorem weightedLaplacian_eq_zero_iff (hW : IsStandingAssumption5 W)
    {x : EuclideanSpace ℝ (Fin N)} : weightedLaplacian W x = 0 ↔ ∃ a : ℝ, ∀ i : Fin N, x i = a := by
  obtain ⟨hW_symm, hW_irr⟩ := isStandingAssumption5_iff.mp hW
  refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ by ext i; rw [weightedLaplacian_apply_eq_sum_sub]; simp [ha]⟩
  cases N with
  | zero => exact ⟨0, fun i ↦ Fin.elim0 i⟩
  | succ n =>
    have hquad : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), W i j * (x i - x j) ^ 2 = 0 := by
      have h0 : ⟪x, weightedLaplacian W x⟫_ℝ = 0 := by rw [hx, inner_zero_right]
      rw [inner_weightedLaplacian_eq_half_sum_sq hW_symm] at h0; linarith
    have hterm : ∀ i j : Fin (n + 1), W i j * (x i - x j) ^ 2 = 0 := fun i j ↦ by
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun l _ ↦ mul_nonneg (hW_irr.nonneg k l) (sq_nonneg _)).mp hquad
        i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
        mul_nonneg (hW_irr.nonneg i l) (sq_nonneg _)).mp hrow j (Finset.mem_univ j)
    have hedge : ∀ {i j : Fin (n + 1)}, 0 < W i j → x i = x j := fun hpos ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm _ _)).resolve_left hpos.ne'))
    let : Quiver (Fin (n + 1)) := Matrix.toQuiver W
    have hpath : ∀ {u v : Fin (n + 1)} (p : Quiver.Path u v), x u = x v := by
      intro u v p; induction p with | nil => rfl | @cons b c q e ih => exact ih.trans (hedge e.down)
    exact ⟨x 0, fun i ↦ (hpath (hW_irr.connected 0 i).choose).symm⟩

/-- Zero-sum range $\mathrm{range}(\mathbf{L}) = \{y \mid \sum_{i=1}^N y_i = 0\}$. -/
theorem exists_weightedLaplacian_eq_iff (hW : IsStandingAssumption5 W)
    {y : EuclideanSpace ℝ (Fin N)} :
    (∃ μ : EuclideanSpace ℝ (Fin N), weightedLaplacian W μ = y) ↔ ∑ i : Fin N, y i = 0 := by
  obtain ⟨hW_symm, _⟩ := isStandingAssumption5_iff.mp hW
  refine ⟨fun ⟨μ, hμ⟩ ↦ hμ ▸ sum_weightedLaplacian_apply hW_symm μ, fun hy ↦ ?_⟩
  let R : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    LinearMap.range (weightedLaplacian W).toLinearMap
  change y ∈ R; rw [← R.orthogonal_orthogonal, Submodule.mem_orthogonal]; intro z hz
  have h0 : ⟪weightedLaplacian W z, weightedLaplacian W z⟫_ℝ = 0 := by
    rw [← inner_weightedLaplacian_symm hW_symm, real_inner_comm]
    exact (Submodule.mem_orthogonal R z).mp hz _ (LinearMap.mem_range_self _ _)
  obtain ⟨a, ha⟩ := (weightedLaplacian_eq_zero_iff hW).mp (inner_self_eq_zero.mp h0)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ha, ← Finset.sum_mul, hy, zero_mul]

private def dualSlice (lam : CollectiveDualSpace N m) (r : Fin m) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ lam i r)
private lemma dualSlice_apply (lam : CollectiveDualSpace N m) (r : Fin m) (i : Fin N) :
    dualSlice lam r i = lam i r := rfl
private lemma dualSlice_tensorizedLaplacian (W : Matrix (Fin N) (Fin N) ℝ)
    (lam : CollectiveDualSpace N m) (r : Fin m) :
    dualSlice (tensorizedLaplacian W m lam) r = weightedLaplacian W (dualSlice lam r) := by
  ext i; simp [dualSlice, WithLp.ofLp_sum]
private lemma inner_collectiveDualSpace_eq_sum_dualSlice (x y : CollectiveDualSpace N m) :
    ⟪x, y⟫_ℝ = ∑ r : Fin m, ⟪dualSlice x r, dualSlice y r⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dualSlice_apply]
  exact Finset.sum_comm
private lemma norm_sq_collectiveDualSpace_eq_sum_dualSlice (x : CollectiveDualSpace N m) :
    ‖x‖ ^ 2 = ∑ r : Fin m, ‖dualSlice x r‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_collectiveDualSpace_eq_sum_dualSlice]
  exact Finset.sum_congr rfl fun r _ ↦ real_inner_self_eq_norm_sq (dualSlice x r)

/-- Self-adjointness of `tensorizedLaplacian W m`. -/
theorem inner_tensorizedLaplacian_symm (hW : W.IsSymm) (x y : CollectiveDualSpace N m) :
    ⟪x, tensorizedLaplacian W m y⟫_ℝ = ⟪tensorizedLaplacian W m x, y⟫_ℝ := by
  rw [inner_collectiveDualSpace_eq_sum_dualSlice, inner_collectiveDualSpace_eq_sum_dualSlice]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [dualSlice_tensorizedLaplacian, dualSlice_tensorizedLaplacian, inner_weightedLaplacian_symm hW]

/-- Positive semidefiniteness of `tensorizedLaplacian W m`. -/
theorem inner_tensorizedLaplacian_nonneg (hW : W.IsSymm) (hnn : ∀ i j, 0 ≤ W i j)
    (x : CollectiveDualSpace N m) : 0 ≤ ⟪x, tensorizedLaplacian W m x⟫_ℝ := by
  rw [inner_collectiveDualSpace_eq_sum_dualSlice]; exact Finset.sum_nonneg fun r _ ↦ by
    rw [dualSlice_tensorizedLaplacian]; exact inner_weightedLaplacian_nonneg hW hnn (dualSlice x r)

/-- Operator-norm bound $\|\bar{\mathbf{L}}\|_{\mathrm{op}} \le \|\mathbf{L}\|_{\mathrm{op}}$. -/
theorem norm_tensorizedLaplacian_le : ‖tensorizedLaplacian W m‖ ≤ ‖weightedLaplacian W‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hsq : ‖tensorizedLaplacian W m x‖ ^ 2 ≤ (‖weightedLaplacian W‖ * ‖x‖) ^ 2 := by
    rw [norm_sq_collectiveDualSpace_eq_sum_dualSlice, mul_pow,
      norm_sq_collectiveDualSpace_eq_sum_dualSlice, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_; rw [dualSlice_tensorizedLaplacian, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (ContinuousLinearMap.le_opNorm (weightedLaplacian W) (dualSlice x r)) 2
  nlinarith [norm_nonneg (tensorizedLaplacian W m x),
    mul_nonneg (norm_nonneg (weightedLaplacian W)) (norm_nonneg x)]

/-- `ℝ≥0` norm bound $\|\bar{\mathbf{L}}\|_{\mathrm{op}} \le \|\mathbf{L}\|_{\mathrm{op}}$. -/
theorem nnnorm_tensorizedLaplacian_le : ‖tensorizedLaplacian W m‖₊ ≤ ‖weightedLaplacian W‖₊ := by
  exact_mod_cast norm_tensorizedLaplacian_le (W := W) (m := m)

/-- Agentwise zero-sum identity $\sum_{i=1}^N (\bar{\mathbf{L}} \mu)_i = \mathbf{0}_m$. -/
theorem sum_tensorizedLaplacian_apply (hW : W.IsSymm) (mu : CollectiveDualSpace N m) :
    ∑ i : Fin N, tensorizedLaplacian W m mu i = 0 := by
  ext r; simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply]
  simpa only [← dualSlice_apply (tensorizedLaplacian W m mu) r, dualSlice_tensorizedLaplacian]
    using sum_weightedLaplacian_apply hW (dualSlice mu r)

/-- Consensus nullspace $\bar{\mathbf{L}} \boldsymbol{\lambda} = \mathbf{0}_{mN} \iff
\exists \lambda^\star,\, \boldsymbol{\lambda} = \mathbf{1}_N \otimes \lambda^\star$. -/
theorem tensorizedLaplacian_eq_zero_iff (hW : IsStandingAssumption5 W)
    {lam : CollectiveDualSpace N m} : tensorizedLaplacian W m lam = 0 ↔
      ∃ lamStar : CouplingSpace m, lam = consensusDual N lamStar := by
  refine ⟨fun h0 ↦ ?_, fun ⟨lamStar, h⟩ ↦ ?_⟩
  · have hcoord : ∀ r : Fin m, ∃ a : ℝ, ∀ i : Fin N, lam i r = a := fun r ↦
      (weightedLaplacian_eq_zero_iff hW).mp
        (by rw [← dualSlice_tensorizedLaplacian W lam r, h0]; ext; rfl)
    choose a ha using hcoord
    exact ⟨WithLp.toLp 2 a, by ext i r; rw [consensusDual_apply]; exact ha r i⟩
  · subst h; ext i r; rw [tensorizedLaplacian_apply_eq_sum_sub]; simp

/-- Agentwise zero-sum range $(\exists \boldsymbol{\mu},\, \bar{\mathbf{L}} \boldsymbol{\mu} =
\mathbf{y}) \iff \sum_{i=1}^N y_i = \mathbf{0}_m$. -/
theorem exists_tensorizedLaplacian_eq_iff (hW : IsStandingAssumption5 W)
    {y : CollectiveDualSpace N m} :
    (∃ mu : CollectiveDualSpace N m, tensorizedLaplacian W m mu = y) ↔ ∑ i : Fin N, y i = 0 := by
  obtain ⟨hW_symm, _⟩ := isStandingAssumption5_iff.mp hW
  refine ⟨fun ⟨mu, hmu⟩ ↦ hmu ▸ sum_tensorizedLaplacian_apply hW_symm mu, fun hy ↦ ?_⟩
  have hcoord : ∀ r : Fin m, ∃ ξ : EuclideanSpace ℝ (Fin N),
      weightedLaplacian W ξ = dualSlice y r := fun r ↦
    (exists_weightedLaplacian_eq_iff hW).mpr
      (by simpa [dualSlice, WithLp.ofLp_sum] using congrArg (fun v : CouplingSpace m ↦ v r) hy)
  choose ξ hξ using hcoord
  refine ⟨WithLp.toLp 2 (fun i : Fin N ↦ WithLp.toLp 2 (fun r : Fin m ↦ ξ r i)), ?_⟩; ext i r
  simpa only [← dualSlice_apply (tensorizedLaplacian W m _) r, dualSlice_tensorizedLaplacian,
    show dualSlice (WithLp.toLp 2 (fun i : Fin N ↦ WithLp.toLp 2 (fun s ↦ ξ s i))) r = ξ r by
      ext; rfl, dualSlice_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) (hξ r)

end GraphLaplacians

/-! ### Lemma 1: Maximal monotonicity and Lipschitz bounds of $V = V_1 + V_2$ and $T$ -/

section Lemma1OperatorSplitting

variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {G : CoupledCompositeGame N d m}
  {W : Matrix (Fin N) (Fin N) ℝ}

/-- Monotonicity of `distributedForwardOp1 G W`. -/
theorem isMonotoneOperator_distributedForwardOp1 {ℓ : ℝ≥0} (h4 : G.IsStandingAssumption4 ℓ)
    (h5 : IsStandingAssumption5 W) : IsMonotoneOperator (distributedForwardOp1 G W) := by
  obtain ⟨hF_mono, _⟩ := G.isStandingAssumption4_iff.mp h4
  obtain ⟨hW_symm, hW_irr⟩ := isStandingAssumption5_iff.mp h5
  intro x y; rw [inner_primalDualSpace]
  simp only [map_sub, primalProj_distributedForwardOp1, auxProj_distributedForwardOp1,
    dualProj_distributedForwardOp1, sub_zero, inner_zero_left, add_zero, add_sub_add_left_eq_sub]
  rw [← (tensorizedLaplacian W m).map_sub]
  linarith [hF_mono (primalProj d m x) (primalProj d m y),
    inner_tensorizedLaplacian_nonneg hW_symm hW_irr.nonneg (dualProj d m x - dualProj d m y),
    real_inner_comm (dualProj d m x - dualProj d m y)
      (tensorizedLaplacian W m (dualProj d m x - dualProj d m y))]

/-- $(\ell + \|\mathbf{L}\|_{\mathrm{op}})$-Lipschitz continuity of `distributedForwardOp1 G W`. -/
theorem lipschitzWith_distributedForwardOp1 {ℓ : ℝ≥0} (h4 : G.IsStandingAssumption4 ℓ) :
    LipschitzWith (ℓ + ‖weightedLaplacian W‖₊) (distributedForwardOp1 G W) := by
  obtain ⟨_, hF_lip⟩ := G.isStandingAssumption4_iff.mp h4
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]; let c : ℝ := (ℓ : ℝ) + ‖weightedLaplacian W‖
  change ‖distributedForwardOp1 G W x - distributedForwardOp1 G W y‖ ≤ c * ‖x - y‖
  have hF0 : ‖G.pseudogradient (primalProj d m x) - G.pseudogradient (primalProj d m y)‖ ≤
      (ℓ : ℝ) * ‖primalProj d m x - primalProj d m y‖ := by
    simpa [dist_eq_norm] using hF_lip.dist_le_mul (primalProj d m x) (primalProj d m y)
  have hF := hF0.trans (mul_le_mul_of_nonneg_right
    (show (ℓ : ℝ) ≤ c by dsimp [c]; linarith [norm_nonneg (weightedLaplacian W)]) (norm_nonneg _))
  have hL : ‖tensorizedLaplacian W m (dualProj d m x - dualProj d m y)‖ ≤
      c * ‖dualProj d m x - dualProj d m y‖ :=
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right norm_tensorizedLaplacian_le (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (by dsimp [c]; linarith [ℓ.coe_nonneg]) (norm_nonneg _))
  have hsq : ‖distributedForwardOp1 G W x - distributedForwardOp1 G W y‖ ^ 2 ≤
      (c * ‖x - y‖) ^ 2 := by
    rw [norm_sq_primalDualSpace, mul_pow, norm_sq_primalDualSpace]
    simp only [map_sub, primalProj_distributedForwardOp1, auxProj_distributedForwardOp1,
      dualProj_distributedForwardOp1, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, add_sub_add_left_eq_sub]
    rw [← (tensorizedLaplacian W m).map_sub]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hF 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hL 2
    rw [mul_pow] at h1 h2; nlinarith [sq_nonneg ‖auxProj d m x - auxProj d m y‖, sq_nonneg c]
  nlinarith [norm_nonneg (distributedForwardOp1 G W x - distributedForwardOp1 G W y),
    mul_nonneg (add_nonneg ℓ.coe_nonneg (norm_nonneg (weightedLaplacian W))) (norm_nonneg (x - y))]

/-- Skew-symmetry $\langle x, V_2(x) \rangle = 0$ of `distributedForwardOp2 G W`. -/
theorem inner_distributedForwardOp2_self (hW : W.IsSymm) (x : PrimalDualSpace d m) :
    ⟪x, distributedForwardOp2 G W x⟫_ℝ = 0 := by
  rw [inner_primalDualSpace]
  simp only [distributedForwardOp2_apply, primalProj_mkPrimalDual, auxProj_mkPrimalDual,
    dualProj_mkPrimalDual, inner_sub_right, inner_neg_right]
  have hD : ⟪primalProj d m x, G.blockCouplingMap.adjoint (dualProj d m x)⟫_ℝ =
      ⟪dualProj d m x, G.blockCouplingMap (primalProj d m x)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hL : ⟪auxProj d m x, tensorizedLaplacian W m (dualProj d m x)⟫_ℝ =
      ⟪dualProj d m x, tensorizedLaplacian W m (auxProj d m x)⟫_ℝ := by
    rw [inner_tensorizedLaplacian_symm hW, real_inner_comm]
  linarith

/-- Monotonicity of `distributedForwardOp2 G W` for symmetric $\mathbf{W}$. -/
theorem isMonotoneOperator_distributedForwardOp2 (hW : W.IsSymm) :
    IsMonotoneOperator (distributedForwardOp2 G W) := by
  intro x y
  rw [← ContinuousLinearMap.map_sub, real_inner_comm, inner_distributedForwardOp2_self hW]

/-- $(\|\mathbf{D}\|_{\mathrm{op}} + \|\mathbf{L}\|_{\mathrm{op}})$-Lipschitz continuity of
`distributedForwardOp2 G W`. -/
theorem lipschitzWith_distributedForwardOp2 :
    LipschitzWith (‖G.blockCouplingMap‖₊ + ‖weightedLaplacian W‖₊) (distributedForwardOp2 G W) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.map_sub]
  let z : PrimalDualSpace d m := x - y
  let cD : ℝ := ‖G.blockCouplingMap‖; let κ : ℝ := ‖weightedLaplacian W‖
  change ‖distributedForwardOp2 G W z‖ ≤ (cD + κ) * ‖z‖
  have h1 : ‖G.blockCouplingMap.adjoint (dualProj d m z)‖ ≤ cD * ‖dualProj d m z‖ := by
    simpa only [ContinuousLinearMap.adjoint.norm_map G.blockCouplingMap] using
      ContinuousLinearMap.le_opNorm G.blockCouplingMap.adjoint (dualProj d m z)
  have h2 : ‖tensorizedLaplacian W m (dualProj d m z)‖ ≤ κ * ‖dualProj d m z‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right norm_tensorizedLaplacian_le (norm_nonneg _))
  have h3 : ‖-G.blockCouplingMap (primalProj d m z) - tensorizedLaplacian W m (auxProj d m z)‖ ≤
      cD * ‖primalProj d m z‖ + κ * ‖auxProj d m z‖ := by
    rw [show -G.blockCouplingMap (primalProj d m z) - tensorizedLaplacian W m (auxProj d m z) =
        -(G.blockCouplingMap (primalProj d m z) + tensorizedLaplacian W m (auxProj d m z)) by abel,
      norm_neg]
    exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right norm_tensorizedLaplacian_le (norm_nonneg _))))
  have hsq : ‖distributedForwardOp2 G W z‖ ^ 2 ≤ ((cD + κ) * ‖z‖) ^ 2 := by
    rw [norm_sq_primalDualSpace, mul_pow, norm_sq_primalDualSpace]
    simp only [distributedForwardOp2_apply, primalProj_mkPrimalDual, auxProj_mkPrimalDual,
      dualProj_mkPrimalDual]
    have h1_sq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2_sq := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h3_sq : ‖-G.blockCouplingMap (primalProj d m z) -
          tensorizedLaplacian W m (auxProj d m z)‖ ^ 2 ≤
        (cD ^ 2 + κ ^ 2) * (‖primalProj d m z‖ ^ 2 + ‖auxProj d m z‖ ^ 2) := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h3 2,
        sq_nonneg (cD * ‖auxProj d m z‖ - κ * ‖primalProj d m z‖)]
    rw [mul_pow] at h1_sq h2_sq
    nlinarith [mul_nonneg (norm_nonneg G.blockCouplingMap) (norm_nonneg (weightedLaplacian W)),
      sq_nonneg ‖primalProj d m z‖, sq_nonneg ‖auxProj d m z‖, sq_nonneg ‖dualProj d m z‖]
  nlinarith [norm_nonneg (distributedForwardOp2 G W z),
    mul_nonneg (add_nonneg (norm_nonneg G.blockCouplingMap) (norm_nonneg (weightedLaplacian W)))
      (norm_nonneg z)]

/-- Monotonicity of $V = V_1 + V_2$. -/
theorem isMonotoneOperator_distributedForwardOp {ℓ : ℝ≥0} (h4 : G.IsStandingAssumption4 ℓ)
    (h5 : IsStandingAssumption5 W) : IsMonotoneOperator (distributedForwardOp G W) := by
  obtain ⟨hW_symm, _⟩ := isStandingAssumption5_iff.mp h5; intro x y
  rw [distributedForwardOp_eq_add G W x, distributedForwardOp_eq_add G W y,
    show (distributedForwardOp1 G W x + distributedForwardOp2 G W x) -
        (distributedForwardOp1 G W y + distributedForwardOp2 G W y) =
      (distributedForwardOp1 G W x - distributedForwardOp1 G W y) +
        (distributedForwardOp2 G W x - distributedForwardOp2 G W y) by abel, inner_add_left]
  exact add_nonneg (isMonotoneOperator_distributedForwardOp1 h4 h5 x y)
    (isMonotoneOperator_distributedForwardOp2 (G := G) hW_symm x y)

/-- $\ell_V$-Lipschitz continuity of `distributedForwardOp G W`. -/
theorem lipschitzWith_distributedForwardOp {ℓ : ℝ≥0} (h4 : G.IsStandingAssumption4 ℓ) :
    LipschitzWith (forwardLipschitzConst G W ℓ) (distributedForwardOp G W) := by
  have hsum := (lipschitzWith_distributedForwardOp1 (W := W) h4).add
    (lipschitzWith_distributedForwardOp2 (G := G) (W := W))
  have heq_op : (fun x ↦ distributedForwardOp1 G W x + distributedForwardOp2 G W x) =
      distributedForwardOp G W := funext fun x ↦ (distributedForwardOp_eq_add G W x).symm
  have heq_const : (ℓ + ‖weightedLaplacian W‖₊) +
      (‖G.blockCouplingMap‖₊ + ‖weightedLaplacian W‖₊) = forwardLipschitzConst G W ℓ := by
    rw [forwardLipschitzConst_def]; ring
  rwa [heq_op, heq_const] at hsum

/-- Maximal monotonicity of the single-valued forward operator `distributedForwardOp G W`. -/
theorem isMaximalMonotone_distributedForwardOp {ℓ : ℝ≥0} (h4 : G.IsStandingAssumption4 ℓ)
    (h5 : IsStandingAssumption5 W) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun (distributedForwardOp G W)) := by
  exact MonotoneOperator.isMaximalMonotone_ofFun_of_continuous
    (isMonotoneOperator_distributedForwardOp h4 h5)
    (lipschitzWith_distributedForwardOp h4).continuous

/-- Maximal monotonicity of each local convex subdifferential $\partial g_i$. -/
theorem isMaximalMonotone_subdifferential_nonsmoothCost (h1 : G.IsStandingAssumption1)
    (i : Fin N) : MonotoneOperator.IsMaximalMonotone
      (TauCeti.subdifferential (innerₗ (AgentSpace d i)) (G.nonsmoothCost i)) := by
  obtain ⟨hprop, hconv, hlsc, -, -⟩ := G.isStandingAssumption1_iff.mp h1 i
  refine (MonotoneOperator.isSetMonotone_subdifferential
    (G.nonsmoothCost i)).isMaximalMonotone_of_surjective_id_add fun y ↦
    ⟨VariationalAnalysis.proximalOp (G.nonsmoothCost i) 1 y, ?_⟩
  simpa using VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    hprop hconv hlsc zero_lt_one y

/-- Nonemptiness of `collectiveNonnegOrthant N m`. -/
theorem nonempty_collectiveNonnegOrthant (N m : ℕ) : (collectiveNonnegOrthant N m).Nonempty := by
  exact ⟨0, mem_collectiveNonnegOrthant_iff.mpr fun _ ↦ (ProperCone.nonnegOrthant (Fin m)).zero_mem⟩

/-- Closedness of `collectiveNonnegOrthant N m`. -/
theorem isClosed_collectiveNonnegOrthant (N m : ℕ) : IsClosed (collectiveNonnegOrthant N m) := by
  rw [show collectiveNonnegOrthant N m =
    ⋂ i : Fin N, {lam : CollectiveDualSpace N m | lam i ∈ ProperCone.nonnegOrthant (Fin m)} by
    ext; simp]
  exact isClosed_iInter fun i ↦ (ProperCone.nonnegOrthant (Fin m)).isClosed.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ CouplingSpace m) i)

/-- Convexity of `collectiveNonnegOrthant N m`. -/
theorem convex_collectiveNonnegOrthant (N m : ℕ) : Convex ℝ (collectiveNonnegOrthant N m) := by
  intro x hx y hy a b ha hb hab; exact mem_collectiveNonnegOrthant_iff.mpr fun i ↦
    (ProperCone.nonnegOrthant (Fin m)).convex (mem_collectiveNonnegOrthant_iff.mp hx i)
      (mem_collectiveNonnegOrthant_iff.mp hy i) ha hb hab

/-- Agentwise factorization of the normal cone to `collectiveNonnegOrthant N m`. -/
theorem convexNormalCone_collectiveNonnegOrthant_eq {lam w : CollectiveDualSpace N m} :
    w ∈ VariationalAnalysis.convexNormalCone (collectiveNonnegOrthant N m) lam ↔
      ∀ i : Fin N, w i ∈ VariationalAnalysis.convexNormalCone
        (ProperCone.nonnegOrthant (Fin m) : Set (CouplingSpace m)) (lam i) := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  refine ⟨fun ⟨hlam, hcone⟩ i ↦ VariationalAnalysis.mem_convexNormalCone_iff.mpr
      ⟨mem_collectiveNonnegOrthant_iff.mp hlam i, fun zi hzi ↦ ?_⟩,
    fun h ↦ ⟨mem_collectiveNonnegOrthant_iff.mpr fun i ↦
        (VariationalAnalysis.mem_convexNormalCone_iff.mp (h i)).1, fun z hz ↦ ?_⟩⟩
  · let z : CollectiveDualSpace N m := WithLp.toLp 2 (Function.update (WithLp.ofLp lam) i zi)
    have hz : z ∈ collectiveNonnegOrthant N m := mem_collectiveNonnegOrthant_iff.mpr fun j ↦ by
      by_cases hji : j = i <;> [subst hji; skip]
      · simpa [z] using hzi
      · simpa [z, hji] using mem_collectiveNonnegOrthant_iff.mp hlam j
    have hle := hcone z hz; rw [PiLp.inner_apply, Finset.sum_eq_single i] at hle
    · simpa [z] using hle
    · intro j _ hji; simp [z, hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · rw [PiLp.inner_apply]; exact Finset.sum_nonpos fun i _ ↦
      (VariationalAnalysis.mem_convexNormalCone_iff.mp (h i)).2 (z i)
        (mem_collectiveNonnegOrthant_iff.mp hz i)

private def primalSubdiffOp (G : CoupledCompositeGame N d m) (u : CollectivePrimalSpace d) :
    Set (CollectivePrimalSpace d) :=
  {v | ∀ i : Fin N, v i ∈
    TauCeti.subdifferential (innerₗ (AgentSpace d i)) (G.nonsmoothCost i) (u i)}
private lemma isMaximalMonotone_primalSubdiffOp (h1 : G.IsStandingAssumption1) :
    MonotoneOperator.IsMaximalMonotone (primalSubdiffOp G) := by
  have hmono : MonotoneOperator.IsSetMonotone (primalSubdiffOp G) := fun _ _ _ _ hu hv ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦
      MonotoneOperator.isSetMonotone_subdifferential (G.nonsmoothCost i) (hu i) (hv i)
  refine hmono.isMaximalMonotone_of_surjective_id_add fun y ↦
    ⟨WithLp.toLp 2 (fun i ↦ VariationalAnalysis.proximalOp (G.nonsmoothCost i) 1 (y i)), fun i ↦ ?_⟩
  obtain ⟨hprop, hconv, hlsc, -, -⟩ := G.isStandingAssumption1_iff.mp h1 i
  simpa using VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    hprop hconv hlsc zero_lt_one (y i)

/-- Maximal monotonicity of `distributedSubdiffOp G` under `IsStandingAssumption1`. -/
theorem isMaximalMonotone_distributedSubdiffOp (h1 : G.IsStandingAssumption1) :
    MonotoneOperator.IsMaximalMonotone (distributedSubdiffOp G) := by
  have heq : distributedSubdiffOp G =
      MonotoneOperator.prodPairOp (primalSubdiffOp G)
        (MonotoneOperator.prodPairOp
          (MonotoneOperator.ofFun (0 : CollectiveDualSpace N m → CollectiveDualSpace N m))
          (VariationalAnalysis.convexNormalCone (collectiveNonnegOrthant N m))) := by
    funext x; ext w
    conv_rhs => rw [← mkPrimalDual_eta x, ← mkPrimalDual_eta w, mkPrimalDual_def, mkPrimalDual_def]
    simp [distributedSubdiffOp_def, primalSubdiffOp]
  rw [heq]; exact (isMaximalMonotone_primalSubdiffOp h1).prodPairOp
    (MonotoneOperator.isMaximalMonotone_zero.prodPairOp
      (MonotoneOperator.isMaximalMonotone_convexNormalCone (nonempty_collectiveNonnegOrthant N m)
        (isClosed_collectiveNonnegOrthant N m) (convex_collectiveNonnegOrthant N m)))

/-- Maximal monotonicity of `distributedInclusionOp G W`. -/
theorem isMaximalMonotone_distributedInclusionOp {ℓ : ℝ≥0} (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (h5 : IsStandingAssumption5 W) :
    MonotoneOperator.IsMaximalMonotone (distributedInclusionOp G W) := by
  rw [distributedInclusionOp_def, MonotoneOperator.opAdd_comm]
  exact (isMaximalMonotone_distributedSubdiffOp h1).add_ofFun_of_lipschitzWith
    (isMonotoneOperator_distributedForwardOp h4 h5) (lipschitzWith_distributedForwardOp h4)

end Lemma1OperatorSplitting

/-! ### Proposition 1: Zero-set correspondence between $V + T$ and variational GNE -/

section Proposition1ZeroSet

variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {G : CoupledCompositeGame N d m}
  {W : Matrix (Fin N) (Fin N) ℝ}

private lemma sum_mem_convexNormalCone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} {x : H} (hx : x ∈ S) {ι : Type*} (s : Finset ι) (f : ι → H)
    (hf : ∀ i ∈ s, f i ∈ VariationalAnalysis.convexNormalCone S x) :
    (∑ i ∈ s, f i) ∈ VariationalAnalysis.convexNormalCone S x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using VariationalAnalysis.zero_mem_convexNormalCone hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact VariationalAnalysis.add_mem_convexNormalCone
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Pointwise KKT characterization of $\mathrm{zer}(V + T)$. -/
theorem mem_zeroSet_distributedInclusionOp_iff_exists_isKKTVariationalPair [NeZero N]
    (h5 : IsStandingAssumption5 W) {x : PrimalDualSpace d m} :
    x ∈ MonotoneOperator.zeroSet (distributedInclusionOp G W) ↔
      ∃ lamStar : CouplingSpace m,
        dualProj d m x = consensusDual N lamStar ∧
        G.IsKKTVariationalPair (primalProj d m x) lamStar ∧
        ∀ i : Fin N, G.couplingBlock i (primalProj d m x i) - G.couplingRhs i +
            tensorizedLaplacian W m (auxProj d m x) i ∈
            VariationalAnalysis.convexNormalCone
              (ProperCone.nonnegOrthant (Fin m) : Set (CouplingSpace m)) lamStar := by
  obtain ⟨hW_symm, _⟩ := isStandingAssumption5_iff.mp h5
  rw [mem_zeroSet_distributedInclusionOp_iff, mem_distributedSubdiffOp_iff]
  simp only [map_neg, primalProj_distributedForwardOp, auxProj_distributedForwardOp,
    dualProj_distributedForwardOp, neg_eq_zero, convexNormalCone_collectiveNonnegOrthant_eq]
  have hrewrite : ∀ i : Fin N,
      (-(G.stackedCouplingRhs + -tensorizedLaplacian W m (auxProj d m x) -
          G.blockCouplingMap (primalProj d m x))) i =
        G.couplingBlock i (primalProj d m x i) - G.couplingRhs i +
          tensorizedLaplacian W m (auxProj d m x) i := fun i ↦ by
    simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply,
      CoupledCompositeGame.stackedCouplingRhs_apply, CoupledCompositeGame.blockCouplingMap_apply]
    abel
  refine ⟨fun ⟨hsub, hLlam, hcone⟩ ↦ ?_, fun ⟨lamStar, hlam, hkkt, hcone⟩ ↦ ?_⟩
  · obtain ⟨lamStar, hlam⟩ := (tensorizedLaplacian_eq_zero_iff h5).mp hLlam
    have hLdiff : tensorizedLaplacian W m (dualProj d m x - auxProj d m x) =
        -tensorizedLaplacian W m (auxProj d m x) := by rw [map_sub, hLlam, zero_sub]
    have hcone' : ∀ i : Fin N, G.couplingBlock i (primalProj d m x i) - G.couplingRhs i +
          tensorizedLaplacian W m (auxProj d m x) i ∈
          VariationalAnalysis.convexNormalCone
            (ProperCone.nonnegOrthant (Fin m) : Set (CouplingSpace m)) lamStar := fun i ↦ by
      have hi := hcone i; rwa [hLdiff, hlam, consensusDual_apply, hrewrite i] at hi
    have hlam_mem : lamStar ∈ ProperCone.nonnegOrthant (Fin m) :=
      (VariationalAnalysis.mem_convexNormalCone_iff.mp (hcone' 0)).1
    have hres_cone : G.couplingResidual (primalProj d m x) ∈
        VariationalAnalysis.convexNormalCone
          (ProperCone.nonnegOrthant (Fin m) : Set (CouplingSpace m)) lamStar := by
      have hres_sum : (∑ i : Fin N, (G.couplingBlock i (primalProj d m x i) - G.couplingRhs i +
            tensorizedLaplacian W m (auxProj d m x) i)) =
          G.couplingResidual (primalProj d m x) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_tensorizedLaplacian_apply hW_symm,
          add_zero, G.couplingResidual_eq, G.collectiveCouplingMap_apply, G.totalCouplingRhs_def]
      rw [← hres_sum]; exact sum_mem_convexNormalCone hlam_mem Finset.univ _ fun i _ ↦ hcone' i
    exact ⟨lamStar, hlam, G.isKKTVariationalPair_iff.mpr
      ⟨hlam_mem, fun i ↦ by simpa [hlam] using hsub i, hres_cone⟩, hcone'⟩
  · obtain ⟨_, hsub, _⟩ := G.isKKTVariationalPair_iff.mp hkkt
    have hLlam : tensorizedLaplacian W m (dualProj d m x) = 0 :=
      (tensorizedLaplacian_eq_zero_iff h5).mpr ⟨lamStar, hlam⟩
    have hLdiff : tensorizedLaplacian W m (dualProj d m x - auxProj d m x) =
        -tensorizedLaplacian W m (auxProj d m x) := by rw [map_sub, hLlam, zero_sub]
    refine ⟨fun i ↦ by simpa [hlam] using hsub i, hLlam, fun i ↦ ?_⟩
    rw [hLdiff, hlam, consensusDual_apply, hrewrite i]; exact hcone i

/-- Auxiliary consensus lift of a KKT variational pair into $\mathrm{zer}(V + T)$. -/
theorem exists_aux_mem_zeroSet_distributedInclusionOp_of_isKKTVariationalPair [NeZero N]
    (h5 : IsStandingAssumption5 W) {uStar : CollectivePrimalSpace d}
    {lamStar : CouplingSpace m} (hkkt : G.IsKKTVariationalPair uStar lamStar) :
    ∃ mu : CollectiveDualSpace N m,
      mkPrimalDual uStar mu (consensusDual N lamStar) ∈
        MonotoneOperator.zeroSet (distributedInclusionOp G W) := by
  obtain ⟨_, _, hres_cone⟩ := G.isKKTVariationalPair_iff.mp hkkt
  let wStar : CouplingSpace m := (N : ℝ)⁻¹ • G.couplingResidual uStar
  have hwStar : wStar ∈ VariationalAnalysis.convexNormalCone
      (ProperCone.nonnegOrthant (Fin m) : Set (CouplingSpace m)) lamStar :=
    VariationalAnalysis.smul_mem_convexNormalCone (by positivity) hres_cone
  let y : CollectiveDualSpace N m :=
    WithLp.toLp 2 (fun i : Fin N ↦ wStar - (G.couplingBlock i (uStar i) - G.couplingRhs i))
  have hy_sum : ∑ i : Fin N, y i = 0 := by
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    calc ∑ i : Fin N, y i
        = (∑ _ : Fin N, wStar) - ∑ i : Fin N, (G.couplingBlock i (uStar i) - G.couplingRhs i) :=
          Finset.sum_sub_distrib _ _
      _ = (N : ℝ) • wStar - G.couplingResidual uStar := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
            Finset.sum_sub_distrib, G.couplingResidual_eq, G.collectiveCouplingMap_apply,
            G.totalCouplingRhs_def]
      _ = 0 := by dsimp [wStar]; rw [smul_inv_smul₀ hN, sub_self]
  obtain ⟨mu, hmu⟩ := (exists_tensorizedLaplacian_eq_iff h5).mpr hy_sum
  refine ⟨mu, ?_⟩; rw [mem_zeroSet_distributedInclusionOp_iff_exists_isKKTVariationalPair h5]
  simp only [primalProj_mkPrimalDual, auxProj_mkPrimalDual, dualProj_mkPrimalDual, hmu]
  refine ⟨lamStar, rfl, hkkt, fun i ↦ ?_⟩
  rwa [show G.couplingBlock i (uStar i) - G.couplingRhs i + y i = wStar by dsimp [y]; abel]

/-- Every zero $\mathbf{x} \in \mathrm{zer}(V + T)$ projects to a variational GNE. -/
theorem isVariationalGNE_primalProj_of_mem_zeroSet [NeZero N] (h5 : IsStandingAssumption5 W)
    {x : PrimalDualSpace d m} (hx : x ∈ MonotoneOperator.zeroSet (distributedInclusionOp G W)) :
    G.IsVariationalGNE (primalProj d m x) := by
  obtain ⟨lamStar, -, hkkt, -⟩ :=
    (mem_zeroSet_distributedInclusionOp_iff_exists_isKKTVariationalPair h5).mp hx
  exact G.isVariationalGNE_iff.mpr ⟨lamStar, hkkt⟩

/-- Primal projection identity $\Pi_{\mathbf{u}}(\mathrm{zer}(V + T)) =
\{\mathbf{u}^\star \mid \mathrm{IsVariationalGNE}(G, \mathbf{u}^\star)\}$. -/
theorem image_primalProj_zeroSet_distributedInclusionOp [NeZero N] (h5 : IsStandingAssumption5 W) :
    primalProj d m '' MonotoneOperator.zeroSet (distributedInclusionOp G W) =
      {uStar | G.IsVariationalGNE uStar} := by
  ext uStar; simp only [Set.mem_image, Set.mem_ofPred, G.isVariationalGNE_iff]
  refine ⟨fun ⟨x, hx, hEq⟩ ↦ hEq ▸ G.isVariationalGNE_iff.mp
    (isVariationalGNE_primalProj_of_mem_zeroSet h5 hx), fun ⟨lamStar, hkkt⟩ ↦ ?_⟩
  obtain ⟨mu, hmu⟩ := exists_aux_mem_zeroSet_distributedInclusionOp_of_isKKTVariationalPair h5 hkkt
  exact ⟨mkPrimalDual uStar mu (consensusDual N lamStar), hmu, primalProj_mkPrimalDual _ _ _⟩

/-- Closedness of $\mathrm{zer}(V + T)$. -/
theorem isClosed_zeroSet_distributedInclusionOp {ℓ : ℝ≥0} (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (h5 : IsStandingAssumption5 W) :
    IsClosed (MonotoneOperator.zeroSet (distributedInclusionOp G W)) := by
  exact (isMaximalMonotone_distributedInclusionOp h1 h4 h5).isClosed_zeroSet

/-- Convexity of $\mathrm{zer}(V + T)$. -/
theorem convex_zeroSet_distributedInclusionOp {ℓ : ℝ≥0} (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (h5 : IsStandingAssumption5 W) :
    Convex ℝ (MonotoneOperator.zeroSet (distributedInclusionOp G W)) := by
  exact (isMaximalMonotone_distributedInclusionOp h1 h4 h5).convex_zeroSet

/-- Nonemptiness of $\mathrm{zer}(V + T)$. -/
theorem nonempty_zeroSet_distributedInclusionOp [NeZero N] {ℓ : ℝ≥0}
    (h1 : G.IsStandingAssumption1) (h3 : G.IsStandingAssumption3)
    (h4 : G.IsStandingAssumption4 ℓ) (h5 : IsStandingAssumption5 W) :
    (MonotoneOperator.zeroSet (distributedInclusionOp G W)).Nonempty := by
  obtain ⟨uStar, hv⟩ := G.exists_isVariationalGNE h1 h3 h4
  obtain ⟨lamStar, hkkt⟩ := G.isVariationalGNE_iff.mp hv
  obtain ⟨mu, hmu⟩ := exists_aux_mem_zeroSet_distributedInclusionOp_of_isKKTVariationalPair h5 hkkt
  exact ⟨mkPrimalDual uStar mu (consensusDual N lamStar), hmu⟩

end Proposition1ZeroSet

end Papers.arxiv_2103_13115
