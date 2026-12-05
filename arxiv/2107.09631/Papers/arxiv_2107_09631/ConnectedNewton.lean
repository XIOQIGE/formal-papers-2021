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

public import PaperLib.Optimization.FirstOrder.SemismoothRoot
public import Papers.arxiv_2107_09631.Formulation

import Papers.arxiv_2107_09631.ErrorBound

/-!
# Generalized Jacobians, Connectedness Nonsingularity, and Local Q-Quadratic Convergence

Formalizes Section 2.2 (``) and maximal weights (``) of
`NewtonNearestDSmatrix_submission.tex` (`arXiv:2107.09631v1`):
weight multifunction $\mathcal{M}(y)$ with minimal/maximal weights, generalized Jacobian operator
$\mathcal{V}(M)$ and block matrix, surrogate Jacobian (`dualJacobianSet`) vs Clarke Jacobian
(`VariationalAnalysis.clarkeJacobian`) with strong semismoothness and `Fin 2` erratum
counterexample, nonsingularity iff connectedness, 5-way smoothness/singleton TFAE, local
Q-quadratic semismooth Newton convergence for connected $X^*$, and `Fin 2` witnesses.

## Main declarations

- **Weights (``, ``)**: `dualWeightSet`, `minimalWeight`, `maximalWeight`,
  `minimalWeight_eq_reducedAdjMatrix_primalFromDual`,
  `eq_maximalWeight_iff_forall_nonneg_imp_eq_one`, `supportGraph_minimalWeight_eq`.
- **Jacobian operators (``, ``)**: `jacobianOp`,
  `truncRows`, `jacobianBlockMatrix`, `jacobianOp_apply_eq_mulVec_jacobianBlockMatrix`,
  `dualJacobianSet`, `isStronglySemismoothWrtAt_dualResidual`,
  `isStronglySemismoothWrtAt_clarkeJacobian_dualResidual`,
  `clarkeJacobian_dualResidual_subset_dualJacobianSet`,
  `jacobianOp_minimalWeight_mem_clarkeJacobian`, `jacobianOp_maximalWeight_mem_clarkeJacobian`,
  `erratum_clarkeJacobian_ne_dualJacobianSet_finTwo`,
  `clarkeJacobian_dualResidual_eq_dualJacobianSet_of_strict_complementarity`.
- **Nonsingularity, smoothness & convergence (``, ``,
  ``)**: `not_isUnit_jacobianOp_of_not_connected`,
  `isUnit_jacobianOp_iff_connected`, `forall_mem_clarkeJacobian_isUnit_iff_connected`,
  `forall_mem_dualJacobianSet_isUnit_iff_connected`,
  `differentiableAt_dualResidual_iff_strict_complementarity`, `differentiableAt_dualResidual_tfae`,
  `exists_ball_connected_clarkeSemismoothNewton_qQuadratic`,
  `exists_ball_connected_dualSemismoothNewton_qQuadratic`.

## Source correspondence

Anchored to `NewtonNearestDSmatrix_submission.tex`
(`arXiv:2107.09631v1`):
- ``, ``: `dualWeightSet`, `minimalWeight`, `maximalWeight`.
- ``, ``, ``, ``,
  ``: `jacobianOp`, `truncRows`, `jacobianBlockMatrix`, `dualJacobianSet`,
  `clarkeJacobian_dualResidual_subset_dualJacobianSet`,
  `erratum_clarkeJacobian_ne_dualJacobianSet_finTwo`.
- ``, ``, ``: `isUnit_jacobianOp_iff_connected`,
  `forall_mem_clarkeJacobian_isUnit_iff_connected`, `differentiableAt_dualResidual_tfae`,
  `exists_ball_connected_clarkeSemismoothNewton_qQuadratic`.

## Formalization Notes

- **Erratum (``, line 1326; `` / ``, lines
  1349–1354)**: Defining $\partial F(y)$ in line 1088 as Clarke's generalized Jacobian,
  (``) asserts $\partial F(y) = \{A \mathrm{Diag}(\mathrm{vec}(M)) A^T \mid M \in
  \mathcal{M}(y)\}$. Because $\mathrm{range}(A^T) \subsetneq \mathbb{R}^{n^2}$ for $n \ge 2$, at
  $n = 2$, $\hat{X} = 0$, $y = 0$, $I_2 \in \mathcal{M}(0)$ satisfies
  $\mathcal{V}(I_2) \notin \partial_{\mathrm{Clarke}} F(0)$
  (`erratum_clarkeJacobian_ne_dualJacobianSet_finTwo`). Unconditionally
  $\partial_{\mathrm{Clarke}} F(y) \subseteq \hat{\partial} F(y)$, both extreme operators lie in
  $\partial_{\mathrm{Clarke}} F(y)$, and equality holds under strict complementarity
  (`clarkeJacobian_dualResidual_eq_dualJacobianSet_of_strict_complementarity`).
-/

@[expose] public section

open Filter Set PaperLib
open scoped Topology Pointwise RealInnerProductSpace Matrix

namespace Papers.arxiv_2107_09631

open Matrix

/-! ### Section 1: Weight Matrix Multifunction and Minimal/Maximal Weights -/

private lemma mem_ite_sign_iff (t q : ℝ) :
    q ∈ (if t < 0 then ({0} : Set ℝ) else if t = 0 then Set.Icc 0 1 else {1}) ↔
      (0 < t → q = 1) ∧ (t = 0 → q ∈ Set.Icc 0 1) ∧ (t < 0 → q = 0) := by
  rcases lt_trichotomy t 0 with h | rfl | h <;>
    [simp [h, h.not_gt, h.ne]; simp; simp [h, h.not_gt, h.ne']]

section WeightDefs
variable {n : ℕ} (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n)
/-- Weight matrix multifunction $\mathcal{M}(y) \subseteq \mathbb{R}^{n \times n}$. -/
def dualWeightSet : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | ∀ i j, (0 < dualMatrix XHat y i j → M i j = 1) ∧
    (dualMatrix XHat y i j = 0 → M i j ∈ Set.Icc 0 1) ∧ (dualMatrix XHat y i j < 0 → M i j = 0)}
theorem dualWeightSet_def : dualWeightSet XHat y = {M | ∀ i j,
    (0 < dualMatrix XHat y i j → M i j = 1) ∧ (dualMatrix XHat y i j = 0 → M i j ∈ Set.Icc 0 1) ∧
    (dualMatrix XHat y i j < 0 → M i j = 0)} := rfl
/-- Elementwise minimal weight matrix in $\mathcal{M}(y)$ ($1$ where $Y(y)_{ij} > 0$, else $0$). -/
noncomputable def minimalWeight : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if 0 < dualMatrix XHat y i j then 1 else 0
theorem minimalWeight_def :
    minimalWeight XHat y = Matrix.of fun i j ↦ if 0 < dualMatrix XHat y i j then 1 else 0 := rfl
@[simp, grind =] theorem minimalWeight_apply (i j : Fin n) :
    minimalWeight XHat y i j = if 0 < XHat i j + dualRow y i + dualCol y j then 1 else 0 := by
  simp [minimalWeight_def]
/-- Elementwise maximal weight matrix in $\mathcal{M}(y)$ ($1$ for $Y(y)_{ij} \ge 0$, else $0$). -/
noncomputable def maximalWeight : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if 0 ≤ dualMatrix XHat y i j then 1 else 0
theorem maximalWeight_def :
    maximalWeight XHat y = Matrix.of fun i j ↦ if 0 ≤ dualMatrix XHat y i j then 1 else 0 := rfl
@[simp, grind =] theorem maximalWeight_apply (i j : Fin n) :
    maximalWeight XHat y i j = if 0 ≤ XHat i j + dualRow y i + dualCol y j then 1 else 0 := by
  simp [maximalWeight_def]
end WeightDefs

section WeightImplicitAPI
variable {n : ℕ} {XHat : Matrix (Fin n) (Fin n) ℝ} {y : DualSpace n} {M : Matrix (Fin n) (Fin n) ℝ}
@[simp, grind =] theorem mem_dualWeightSet_iff : M ∈ dualWeightSet XHat y ↔ ∀ i j,
    (0 < dualMatrix XHat y i j → M i j = 1) ∧ (dualMatrix XHat y i j = 0 → M i j ∈ Set.Icc 0 1) ∧
    (dualMatrix XHat y i j < 0 → M i j = 0) := Iff.rfl
/-- Every matrix $M \in \mathcal{M}(y)$ has nonnegative entries $0 \le M_{ij}$. -/
theorem entry_nonneg_of_mem_dualWeightSet (hM : M ∈ dualWeightSet XHat y) (i j : Fin n) :
    0 ≤ M i j := by
  have h := (mem_ite_sign_iff _ _).mpr (hM i j)
  split_ifs at h <;> simp only [mem_singleton_iff, mem_Icc] at h <;> linarith
/-- Every matrix $M \in \mathcal{M}(y)$ has entries bounded above by $1$: $M_{ij} \le 1$. -/
theorem entry_le_one_of_mem_dualWeightSet (hM : M ∈ dualWeightSet XHat y) (i j : Fin n) :
    M i j ≤ 1 := by
  have h := (mem_ite_sign_iff _ _).mpr (hM i j)
  split_ifs at h <;> simp only [mem_singleton_iff, mem_Icc] at h <;> linarith
@[grind =] theorem minimalWeight_apply_of_pos {i j : Fin n} (h : 0 < dualMatrix XHat y i j) :
    minimalWeight XHat y i j = 1 := ite_eq_left h
@[grind =] theorem minimalWeight_apply_of_le {i j : Fin n} (h : dualMatrix XHat y i j ≤ 0) :
    minimalWeight XHat y i j = 0 := ite_eq_right h.not_gt
@[grind =] theorem maximalWeight_apply_of_nonneg {i j : Fin n}
    (h : 0 ≤ dualMatrix XHat y i j) : maximalWeight XHat y i j = 1 := ite_eq_left h
@[grind =] theorem maximalWeight_apply_of_neg {i j : Fin n} (h : dualMatrix XHat y i j < 0) :
    maximalWeight XHat y i j = 0 := ite_eq_right h.not_ge
/-- `minimalWeight XHat y` is the elementwise least element of `dualWeightSet XHat y`. -/
theorem minimalWeight_le_of_mem_dualWeightSet (hM : M ∈ dualWeightSet XHat y) (i j : Fin n) :
    minimalWeight XHat y i j ≤ M i j := by
  by_cases h : 0 < dualMatrix XHat y i j <;> [rw [minimalWeight_apply_of_pos h, (hM i j).1 h];
    (rw [minimalWeight_apply_of_le (not_lt.mp h)]; exact entry_nonneg_of_mem_dualWeightSet hM i j)]
/-- `maximalWeight XHat y` is the elementwise greatest element of `dualWeightSet XHat y`. -/
theorem le_maximalWeight_of_mem_dualWeightSet (hM : M ∈ dualWeightSet XHat y) (i j : Fin n) :
    M i j ≤ maximalWeight XHat y i j := by
  by_cases h : 0 ≤ dualMatrix XHat y i j
  · rw [maximalWeight_apply_of_nonneg h]; exact entry_le_one_of_mem_dualWeightSet hM i j
  · have hn := not_le.mp h; rw [maximalWeight_apply_of_neg hn, (hM i j).2.2 hn]
/-- For $M \in \mathcal{M}(y)$, $(Y_{ij} \ge 0 \Rightarrow M_{ij} = 1)$ iff `M = maximalWeight`. -/
theorem eq_maximalWeight_iff_forall_nonneg_imp_eq_one (hM : M ∈ dualWeightSet XHat y) :
    (∀ i j, 0 ≤ dualMatrix XHat y i j → M i j = 1) ↔ M = maximalWeight XHat y := by
  refine ⟨fun hall ↦ Matrix.ext fun i j ↦ ?_, fun hEq i j h ↦ hEq ▸ maximalWeight_apply_of_nonneg h⟩
  by_cases h : 0 ≤ dualMatrix XHat y i j
  · rw [hall i j h, maximalWeight_apply_of_nonneg h]
  · have hn := not_le.mp h; rw [(hM i j).2.2 hn, maximalWeight_apply_of_neg hn]
end WeightImplicitAPI

section WeightExplicitAPI
variable {n : ℕ} (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n)
/-- The weight matrix set $\mathcal{M}(y)$ is convex in $\mathbb{R}^{n \times n}$. -/
theorem convex_dualWeightSet : Convex ℝ (dualWeightSet XHat y) :=
  fun M₁ hM₁ M₂ hM₂ a b ha hb hab i j ↦ by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ⟨fun hp ↦ by rw [(hM₁ i j).1 hp, (hM₂ i j).1 hp]; linarith,
      fun hz ↦ convex_Icc (0 : ℝ) 1 ((hM₁ i j).2.1 hz) ((hM₂ i j).2.1 hz) ha hb hab,
      fun hn ↦ by rw [(hM₁ i j).2.2 hn, (hM₂ i j).2.2 hn]; ring⟩
/-- The weight matrix set $\mathcal{M}(y)$ is compact in $\mathbb{R}^{n \times n}$. -/
theorem isCompact_dualWeightSet : IsCompact (dualWeightSet XHat y) := by
  let box : Fin n × Fin n → Set ℝ := fun p ↦ if dualMatrix XHat y p.1 p.2 < 0 then {0}
    else if dualMatrix XHat y p.1 p.2 = 0 then Set.Icc 0 1 else {1}
  have hS : IsCompact (Set.pi Set.univ box) := isCompact_univ_pi fun p ↦ by
    dsimp only [box]; split_ifs <;>
      [exact isCompact_singleton; exact isCompact_Icc; exact isCompact_singleton]
  have hEq : dualWeightSet XHat y = (fun f ↦ toMat (WithLp.toLp 2 f)) '' Set.pi Set.univ box := by
    ext M; simp only [mem_dualWeightSet_iff, Set.mem_image, Set.mem_univ_pi]
    exact ⟨fun hM ↦ ⟨fun p ↦ M p.1 p.2, fun ⟨i, j⟩ ↦ (mem_ite_sign_iff _ _).mpr (hM i j), rfl⟩,
      fun ⟨f, hf, hMf⟩ i j ↦ hMf ▸ (mem_ite_sign_iff _ _).mp (hf (i, j))⟩
  exact hEq ▸ hS.image
    ((vecEquivMat n).toLinearMap.continuous_of_finiteDimensional.comp (PiLp.continuous_toLp 2 _))
/-- `minimalWeight XHat y` coincides with `reducedAdjMatrix ℝ (primalFromDual XHat y)`. -/
theorem minimalWeight_eq_reducedAdjMatrix_primalFromDual :
    minimalWeight XHat y = reducedAdjMatrix ℝ (primalFromDual XHat y) := by
  ext i j; by_cases h : 0 < dualMatrix XHat y i j
  · rw [minimalWeight_apply_of_pos h, reducedAdjMatrix_apply_of_ne_zero _ ℝ
      (by rw [primalFromDual_apply, ← dualMatrix_apply]; exact (lt_max_of_lt_left h).ne')]
  · rw [minimalWeight_apply_of_le (not_lt.mp h), reducedAdjMatrix_apply_of_eq_zero _ ℝ
      (by rw [primalFromDual_apply, ← dualMatrix_apply, max_eq_right (not_lt.mp h)])]
/-- `minimalWeight XHat y` belongs to `dualWeightSet XHat y`. -/
theorem minimalWeight_mem_dualWeightSet : minimalWeight XHat y ∈ dualWeightSet XHat y :=
  fun _ _ ↦ ⟨minimalWeight_apply_of_pos, fun hz ↦ by
    rw [minimalWeight_apply_of_le hz.le]; exact ⟨le_rfl, zero_le_one⟩,
    fun hn ↦ minimalWeight_apply_of_le hn.le⟩
/-- `minimalWeight XHat y` has the same bipartite support graph as `primalFromDual XHat y`. -/
theorem supportGraph_minimalWeight_eq :
    (minimalWeight XHat y).supportGraph = (primalFromDual XHat y).supportGraph := by
  have hiff (i j : Fin n) :
      reducedAdjMatrix ℝ (primalFromDual XHat y) i j ≠ 0 ↔ primalFromDual XHat y i j ≠ 0 := by
    by_cases h : primalFromDual XHat y i j = 0
    · rw [reducedAdjMatrix_apply_of_eq_zero _ ℝ h]
      exact ⟨fun h0 ↦ absurd rfl h0, fun h0 ↦ absurd h h0⟩
    · rw [reducedAdjMatrix_apply_of_ne_zero _ ℝ h]; exact ⟨fun _ ↦ h, fun _ ↦ one_ne_zero⟩
  rw [minimalWeight_eq_reducedAdjMatrix_primalFromDual]; ext (_ | _) (_ | _) <;>
    [simp; (rw [supportGraph_adj_inl_inr, supportGraph_adj_inl_inr]; exact hiff _ _);
      (rw [supportGraph_adj_inr_inl, supportGraph_adj_inr_inl]; exact hiff _ _); simp]
/-- `maximalWeight XHat y` belongs to `dualWeightSet XHat y`. -/
theorem maximalWeight_mem_dualWeightSet : maximalWeight XHat y ∈ dualWeightSet XHat y :=
  fun _ _ ↦ ⟨fun hp ↦ maximalWeight_apply_of_nonneg hp.le, fun hz ↦ by
    rw [maximalWeight_apply_of_nonneg hz.ge]; exact ⟨zero_le_one, le_rfl⟩,
    maximalWeight_apply_of_neg⟩
/-- Entrywise inequality `minimalWeight XHat y i j ≤ maximalWeight XHat y i j`. -/
theorem minimalWeight_le_maximalWeight (i j : Fin n) :
    minimalWeight XHat y i j ≤ maximalWeight XHat y i j :=
  minimalWeight_le_of_mem_dualWeightSet (maximalWeight_mem_dualWeightSet XHat y) i j
end WeightExplicitAPI

section WeightSupportLe
variable {n : ℕ}
/-- For every $M \in \mathcal{M}(y)$, `(primalFromDual XHat y).supportGraph ≤ M.supportGraph`. -/
theorem supportGraph_le_of_mem_dualWeightSet {XHat : Matrix (Fin n) (Fin n) ℝ} {y : DualSpace n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ dualWeightSet XHat y) :
    (primalFromDual XHat y).supportGraph ≤ M.supportGraph := by
  rw [← supportGraph_minimalWeight_eq]; intro u v hadj
  have hs {i j : Fin n} (h0 : minimalWeight XHat y i j ≠ 0) : M i j ≠ 0 :=
    (hM i j).1 (by_contra fun hle ↦ h0 (minimalWeight_apply_of_le (not_lt.mp hle))) ▸ one_ne_zero
  rcases u with i | j <;> rcases v with i' | j'
  · exact False.elim (supportGraph_not_adj_inl_inl _ i i' hadj)
  · exact (supportGraph_adj_inl_inr _ i j').mpr (hs ((supportGraph_adj_inl_inr _ i j').mp hadj))
  · exact (supportGraph_adj_inr_inl _ j i').mpr (hs ((supportGraph_adj_inr_inl _ j i').mp hadj))
  · exact False.elim (supportGraph_not_adj_inr_inr _ j j' hadj)
/-- `(primalFromDual XHat y).supportGraph ≤ (maximalWeight XHat y).supportGraph`. -/
theorem supportGraph_primalFromDual_le_supportGraph_maximalWeight
    (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n) :
    (primalFromDual XHat y).supportGraph ≤ (maximalWeight XHat y).supportGraph :=
  supportGraph_le_of_mem_dualWeightSet (maximalWeight_mem_dualWeightSet XHat y)
end WeightSupportLe

/-! ### Section 2: Generalized Jacobian Operator and Block Structure -/

section JacobianOperator
variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
/-- Linear operator $\mathcal{V}(M) = A \mathrm{Diag}(\mathrm{vec}(M)) A^T$ on `DualSpace n`. -/
noncomputable def jacobianOp : DualSpace n →L[ℝ] DualSpace n :=
  (constraintOp n).comp ((Optimization.diagCLM (toVec M)).comp (constraintOp n).adjoint)
theorem jacobianOp_def : jacobianOp M =
    (constraintOp n).comp ((Optimization.diagCLM (toVec M)).comp (constraintOp n).adjoint) := rfl
@[simp, grind =] theorem jacobianOp_apply_inl (w : DualSpace n) (j : Fin n) :
    jacobianOp M w (.inl j) = ∑ i : Fin n, M i j * (dualRow w i + dualCol w j) := by
  simp [jacobianOp_def]
@[simp, grind =] theorem jacobianOp_apply_inr (w : DualSpace n) (i : Fin (n - 1)) :
    jacobianOp M w (.inr i) = ∑ j : Fin n, M ⟨i.1, by omega⟩ j * (w (.inr i) + dualCol w j) := by
  simp only [jacobianOp_def, ContinuousLinearMap.comp_apply, constraintOp_apply_inr,
    Optimization.diagCLM_apply, toVec_apply, constraintOp_adjoint_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [dualRow_of_lt w i.2]
/-- Bilinear form identity for $\langle \mathcal{V}(M) u, v \rangle$. -/
theorem inner_jacobianOp_eq_sum (u v : DualSpace n) : ⟪jacobianOp M u, v⟫ = ∑ i : Fin n,
    ∑ j : Fin n, M i j * (dualRow u i + dualCol u j) * (dualRow v i + dualCol v j) := by
  rw [jacobianOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Optimization.diagCLM_apply, toVec_apply, constraintOp_adjoint_apply,
    RCLike.inner_apply, conj_trivial]; ring
/-- Quadratic form $\langle \mathcal{V}(M) w, w \rangle = \sum_{i,j} M_{ij}(r_i + c_j)^2$. -/
theorem inner_jacobianOp_self_eq_sum (w : DualSpace n) :
    ⟪jacobianOp M w, w⟫ = ∑ i : Fin n, ∑ j : Fin n, M i j * (dualRow w i + dualCol w j) ^ 2 :=
  (inner_jacobianOp_eq_sum M w w).trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
/-- Every generalized Jacobian operator $\mathcal{V}(M)$ is self-adjoint on `DualSpace n`. -/
theorem jacobianOp_isSelfAdjoint (u v : DualSpace n) :
    ⟪jacobianOp M u, v⟫ = ⟪u, jacobianOp M v⟫ := by
  rw [real_inner_comm (jacobianOp M v) u, inner_jacobianOp_eq_sum, inner_jacobianOp_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Truncated $(n - 1) \times n$ submatrix $\hat{M}$ formed by the first $n - 1$ rows of $M$. -/
def truncRows : Matrix (Fin (n - 1)) (Fin n) ℝ := Matrix.of fun i j ↦ M ⟨i.1, by omega⟩ j
theorem truncRows_def : truncRows M = Matrix.of fun i j ↦ M ⟨i.1, by omega⟩ j := rfl
@[simp, grind =] theorem truncRows_apply (i : Fin (n - 1)) (j : Fin n) :
    truncRows M i j = M ⟨i.1, by omega⟩ j := rfl
/-- Block matrix representation of $\mathcal{V}(M)$ on $\mathbb{R}^n \oplus \mathbb{R}^{n - 1}$. -/
def jacobianBlockMatrix : Matrix (Fin n ⊕ Fin (n - 1)) (Fin n ⊕ Fin (n - 1)) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun j ↦ ∑ i : Fin n, M i j) (truncRows M)ᵀ
    (truncRows M) (Matrix.diagonal fun i ↦ ∑ j : Fin n, truncRows M i j)
theorem jacobianBlockMatrix_def : jacobianBlockMatrix M =
    Matrix.fromBlocks (Matrix.diagonal fun j ↦ ∑ i : Fin n, M i j) (truncRows M)ᵀ
      (truncRows M) (Matrix.diagonal fun i ↦ ∑ j : Fin n, truncRows M i j) := rfl
private lemma sum_M_mul_dualRow (w : DualSpace n) (j : Fin n) :
    ∑ i : Fin n, M i j * dualRow w i = ∑ i' : Fin (n - 1), truncRows M i' j * w (.inr i') := by
  let castRow : Fin (n - 1) → Fin n := fun i' ↦ ⟨i'.1, by omega⟩
  let emb : Fin (n - 1) ↪ Fin n :=
    ⟨castRow, fun a b h ↦ Fin.ext (by simpa [castRow] using congrArg Fin.val h)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    change M (castRow i') j * dualRow w (castRow i') = _; rw [dualRow_of_lt w i'.2, truncRows_apply]
  · intro i _ hi
    rw [dualRow_of_ge w (by_contra fun hlt ↦
      hi (Finset.mem_map.mpr ⟨⟨i.1, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, rfl⟩)), mul_zero]
/-- Matrix-vector product identity identifying `jacobianOp M` with `jacobianBlockMatrix M *ᵥ ·`. -/
theorem jacobianOp_apply_eq_mulVec_jacobianBlockMatrix (w : DualSpace n)
    (k : Fin n ⊕ Fin (n - 1)) : jacobianOp M w k = (jacobianBlockMatrix M *ᵥ w.ofLp) k := by
  rcases k with j | i <;> [rw [jacobianOp_apply_inl, jacobianBlockMatrix_def];
    rw [jacobianOp_apply_inr, jacobianBlockMatrix_def]]
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [sum_M_mul_dualRow, add_comm]; rfl
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, truncRows_apply]; rw [add_comm]; rfl
end JacobianOperator

section JacobianOrder
variable {n : ℕ}
/-- If $M$ is entrywise nonnegative, $\mathcal{V}(M)$ is positive semidefinite. -/
theorem inner_jacobianOp_self_nonneg {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (w : DualSpace n) : 0 ≤ ⟪jacobianOp M w, w⟫ :=
  (inner_jacobianOp_self_eq_sum M w).symm ▸ Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM i j) (sq_nonneg _)
/-- Loewner monotonicity: entrywise $M_1 \le M_2$ implies
$\langle \mathcal{V}(M_1) w, w \rangle \le \langle \mathcal{V}(M_2) w, w \rangle$. -/
theorem inner_jacobianOp_mono {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, M₁ i j ≤ M₂ i j)
    (w : DualSpace n) : ⟪jacobianOp M₁ w, w⟫ ≤ ⟪jacobianOp M₂ w, w⟫ := by
  rw [inner_jacobianOp_self_eq_sum, inner_jacobianOp_self_eq_sum]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hM i j) (sq_nonneg _)
end JacobianOrder

/-! ### Section 3: Surrogate vs Clarke Generalized Jacobians and Strong Semismoothness -/

section GeneralizedJacobians
variable {n : ℕ}
private noncomputable def jacobianOpLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (DualSpace n →L[ℝ] DualSpace n) where
  toFun := jacobianOp
  map_add' _ _ := by ext _ (_ | _) <;> simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext _ (_ | _) <;> simp [mul_assoc, Finset.mul_sum]
/-- Surrogate generalized Jacobian
$\hat{\partial} F(y) = \{\mathcal{V}(M) \mid M \in \mathcal{M}(y)\}$. -/
noncomputable def dualJacobianSet (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n) :
    Set (DualSpace n →L[ℝ] DualSpace n) := jacobianOp '' dualWeightSet XHat y
theorem dualJacobianSet_def (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n) :
    dualJacobianSet XHat y = jacobianOp '' dualWeightSet XHat y := rfl
@[simp, grind =] theorem mem_dualJacobianSet_iff {XHat : Matrix (Fin n) (Fin n) ℝ}
    {y : DualSpace n} {V : DualSpace n →L[ℝ] DualSpace n} :
    V ∈ dualJacobianSet XHat y ↔ ∃ M ∈ dualWeightSet XHat y, jacobianOp M = V := Iff.rfl

private noncomputable def signNormal (n : ℕ) (s : Fin n × Fin n → Bool) (p : Fin n × Fin n) :
    DualSpace n := if s p then -(constraintOp n) (EuclideanSpace.single p 1)
      else (constraintOp n) (EuclideanSpace.single p 1)
private noncomputable def signRhs (XHat : Matrix (Fin n) (Fin n) ℝ) (s : Fin n × Fin n → Bool)
    (p : Fin n × Fin n) : ℝ := if s p then toVec XHat p else -toVec XHat p
private noncomputable def dualSignPiece (XHat : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n × Fin n → Bool) : Set (DualSpace n) :=
  {y | ∀ p : Fin n × Fin n, ⟪signNormal n s p, y⟫ ≤ signRhs XHat s p}
private def dualSignWeight (s : Fin n × Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if s (i, j) then 1 else 0
private noncomputable def dualSignConst (XHat : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n × Fin n → Bool) : DualSpace n :=
  constraintOp n (Optimization.diagCLM (toVec (dualSignWeight s)) (toVec XHat)) - dualOnes n

private lemma mem_dualSignPiece_iff {XHat : Matrix (Fin n) (Fin n) ℝ} {s : Fin n × Fin n → Bool}
    {y : DualSpace n} : y ∈ dualSignPiece XHat s ↔ ∀ p : Fin n × Fin n,
      (s p = true → 0 ≤ dualMatrix XHat y p.1 p.2) ∧
      (s p = false → dualMatrix XHat y p.1 p.2 ≤ 0) := by
  refine forall_congr' fun ⟨i, j⟩ ↦ ?_
  have hin : ⟪(constraintOp n) (EuclideanSpace.single (i, j) 1), y⟫ =
      dualMatrix XHat y i j - XHat i j := by
    rw [← ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_left, conj_trivial,
      one_mul, constraintOp_adjoint_apply, dualMatrix_apply]; ring
  dsimp only [signNormal, signRhs]; cases s (i, j) <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, inner_neg_left, hin, toVec_apply,
      false_implies, true_implies, true_and, and_true] <;> constructor <;> intro h <;> linarith
private lemma isConvexPolyhedron_dualSignPiece (XHat : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n × Fin n → Bool) : TauCeti.IsConvexPolyhedron (dualSignPiece XHat s) :=
  TauCeti.isConvexPolyhedron_halfspaceInter (signNormal n s) (signRhs XHat s)
private lemma iUnion_dualSignPiece_eq_univ (XHat : Matrix (Fin n) (Fin n) ℝ) :
    (⋃ s, dualSignPiece XHat s) = Set.univ := by
  ext y; simp only [Set.mem_iUnion, mem_dualSignPiece_iff, Set.mem_univ, iff_true]
  exact ⟨fun p ↦ decide (0 ≤ dualMatrix XHat y p.1 p.2), fun p ↦
    ⟨decide_eq_true_iff.mp, fun h ↦ le_of_lt (not_le.mp (of_decide_eq_false h))⟩⟩
private lemma dualResidual_eq_on_dualSignPiece (XHat : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n × Fin n → Bool) {y : DualSpace n} (hy : y ∈ dualSignPiece XHat s) :
    dualResidual XHat y = jacobianOp (dualSignWeight s) y + dualSignConst XHat s := by
  have hpos : posPartVec (toVec XHat + (constraintOp n).adjoint y) =
      Optimization.diagCLM (toVec (dualSignWeight s))
        (toVec XHat + (constraintOp n).adjoint y) := by
    ext ⟨i, j⟩; have hyp := mem_dualSignPiece_iff.mp hy (i, j)
    have hv : (toVec XHat + (constraintOp n).adjoint y) (i, j) = dualMatrix XHat y i j := by
      rw [← toVec_dualMatrix, toVec_apply]
    simp only [posPartVec_apply, Optimization.diagCLM_apply, hv, toVec_apply, dualSignWeight,
      Matrix.of_apply]
    cases hsp : s (i, j) <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul] <;>
      [exact max_eq_right (hyp.2 hsp); exact max_eq_left (hyp.1 hsp)]
  rw [dualResidual_def, hpos, map_add, map_add]
  dsimp only [jacobianOp_def, dualSignConst, ContinuousLinearMap.comp_apply]; abel
private lemma continuous_dualResidual (XHat : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (dualResidual XHat) :=
  let hcont_pos : Continuous (posPartVec (n := n)) :=
    (funext posPartVec_def) ▸ (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun p ↦ (PiLp.continuous_apply 2 _ p).max continuous_const)
  (funext (dualResidual_def XHat)) ▸ ((constraintOp n).continuous.comp
    (hcont_pos.comp (continuous_const.add (constraintOp n).adjoint.continuous))).sub
      continuous_const

section ExplicitXY
variable (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n)
/-- `dualJacobianSet XHat y` is always nonempty. -/
theorem nonempty_dualJacobianSet : (dualJacobianSet XHat y).Nonempty :=
  ⟨jacobianOp (minimalWeight XHat y), minimalWeight XHat y, minimalWeight_mem_dualWeightSet XHat y,
    rfl⟩
/-- `dualJacobianSet XHat y` is convex in `DualSpace n →L[ℝ] DualSpace n`. -/
theorem convex_dualJacobianSet : Convex ℝ (dualJacobianSet XHat y) :=
  dualJacobianSet_def XHat y ▸ (convex_dualWeightSet XHat y).linear_image (jacobianOpLM n)
/-- `dualResidual XHat` is strongly semismooth everywhere wrt `dualJacobianSet XHat`. -/
theorem isStronglySemismoothWrtAt_dualResidual :
    Optimization.IsStronglySemismoothWrtAt (dualResidual XHat) (dualJacobianSet XHat) y := by
  have hproj := Optimization.isStronglySemismoothWrtAt_projSignedCone
    (Finset.univ : Finset (Fin n × Fin n)) ∅ ((constraintOp n).adjoint y + toVec XHat)
  have hsub := (hproj.comp_affine (constraintOp n) (constraintOp n).adjoint (toVec XHat)).sub
    (Optimization.isStronglySemismoothWrtAt_affine (0 : DualSpace n →L[ℝ] DualSpace n)
      (dualOnes n) y)
  have hfun : (fun z : DualSpace n ↦ (constraintOp n) (Optimization.projSignedCone Finset.univ ∅
      ((constraintOp n).adjoint z + toVec XHat)) -
      ((0 : DualSpace n →L[ℝ] DualSpace n) z + dualOnes n)) = dualResidual XHat := by
    ext z k; rw [← posPartVec_eq_projSignedCone, add_comm ((constraintOp n).adjoint z) (toVec XHat),
      zero_apply, zero_add, ← dualResidual_def]
  have hset : (fun z : DualSpace n ↦
      (fun M ↦ (constraintOp n).comp (M.comp (constraintOp n).adjoint)) ''
        Optimization.projSignedConeJacobian Finset.univ ∅
          ((constraintOp n).adjoint z + toVec XHat) +
      ((-1 : ℝ) • ·) '' {(0 : DualSpace n →L[ℝ] DualSpace n)}) = dualJacobianSet XHat := by
    ext z V
    rw [show ((-1 : ℝ) • ·) '' {(0 : DualSpace n →L[ℝ] DualSpace n)} = {0} by simp, add_singleton]
    simp only [add_zero, Set.image_id', Set.mem_image, mem_dualJacobianSet_iff]
    have hv (i j : Fin n) :
        ((constraintOp n).adjoint z + toVec XHat) (i, j) = dualMatrix XHat z i j := by
      rw [add_comm, ← toVec_dualMatrix, toVec_apply]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; refine ⟨Matrix.of fun i j ↦ q (i, j), fun i j ↦ ?_, rfl⟩
      have hqp := hq (i, j)
      simp only [Finset.mem_univ, Finset.notMem_empty, and_false, ↓reduceIte, hv] at hqp
      exact (mem_ite_sign_iff _ _).mp hqp
    · rintro ⟨M, hM, rfl⟩
      refine ⟨Optimization.diagCLM (toVec M), ⟨fun p ↦ M p.1 p.2, fun ⟨i, j⟩ ↦ ?_, rfl⟩, rfl⟩
      simp only [Finset.mem_univ, Finset.notMem_empty, and_false, ↓reduceIte, hv]
      exact (mem_ite_sign_iff _ _).mpr (hM i j)
  rwa [hfun, hset] at hsub
/-- `dualJacobianSet XHat y` is compact in `DualSpace n →L[ℝ] DualSpace n`. -/
theorem isCompact_dualJacobianSet : IsCompact (dualJacobianSet XHat y) :=
  (isStronglySemismoothWrtAt_dualResidual XHat y).2.1.isCompact
/-- `dualResidual XHat` is strongly semismooth wrt `clarkeJacobian (dualResidual XHat)`. -/
theorem isStronglySemismoothWrtAt_clarkeJacobian_dualResidual :
    Optimization.IsStronglySemismoothWrtAt (dualResidual XHat)
      (VariationalAnalysis.clarkeJacobian (dualResidual XHat)) y :=
  Optimization.isStronglySemismoothWrtAt_clarkeJacobian_of_piecewiseAffine_convex
    (continuous_dualResidual XHat) (fun s ↦ (isConvexPolyhedron_dualSignPiece XHat s).isClosed)
    (fun s ↦ (isConvexPolyhedron_dualSignPiece XHat s).convex) (iUnion_dualSignPiece_eq_univ XHat)
    (fun s ↦ jacobianOp (dualSignWeight s)) (dualSignConst XHat)
    (fun s _ hy ↦ dualResidual_eq_on_dualSignPiece XHat s hy) y
/-- Clarke's generalized Jacobian of `dualResidual XHat` is nonempty at every `y : DualSpace n`. -/
theorem nonempty_clarkeJacobian_dualResidual :
    (VariationalAnalysis.clarkeJacobian (dualResidual XHat) y).Nonempty :=
  (isStronglySemismoothWrtAt_clarkeJacobian_dualResidual XHat y).2.1.nonempty
/-- Clarke's generalized Jacobian of `dualResidual XHat` is convex at every `y : DualSpace n`. -/
theorem convex_clarkeJacobian_dualResidual :
    Convex ℝ (VariationalAnalysis.clarkeJacobian (dualResidual XHat) y) :=
  VariationalAnalysis.convex_clarkeJacobian (dualResidual XHat) y
/-- Clarke's generalized Jacobian of `dualResidual XHat` is compact at every `y : DualSpace n`. -/
theorem isCompact_clarkeJacobian_dualResidual :
    IsCompact (VariationalAnalysis.clarkeJacobian (dualResidual XHat) y) :=
  (isStronglySemismoothWrtAt_clarkeJacobian_dualResidual XHat y).2.1.isCompact
/-- Universal inclusion $\partial_{\mathrm{Clarke}} F(y) \subseteq \hat{\partial} F(y)$. -/
theorem clarkeJacobian_dualResidual_subset_dualJacobianSet :
    VariationalAnalysis.clarkeJacobian (dualResidual XHat) y ⊆ dualJacobianSet XHat y := by
  refine (Optimization.clarkeJacobian_subset_piecewiseAffine
    (fun s ↦ (isConvexPolyhedron_dualSignPiece XHat s).isClosed) (iUnion_dualSignPiece_eq_univ XHat)
    (fun s ↦ jacobianOp (dualSignWeight s)) (dualSignConst XHat)
    (fun s _ hz ↦ dualResidual_eq_on_dualSignPiece XHat s hz) y).trans
    (convexHull_min ?_ (convex_dualJacobianSet XHat y))
  rintro V ⟨s, hy, rfl⟩; refine ⟨dualSignWeight s, fun i j ↦ ?_, rfl⟩
  have hij := mem_dualSignPiece_iff.mp hy (i, j)
  change (0 < dualMatrix XHat y i j → (if s (i, j) then (1 : ℝ) else 0) = 1) ∧
    (dualMatrix XHat y i j = 0 → (if s (i, j) then (1 : ℝ) else 0) ∈ Set.Icc 0 1) ∧
    (dualMatrix XHat y i j < 0 → (if s (i, j) then (1 : ℝ) else 0) = 0)
  cases hsp : s (i, j)
  · exact ⟨fun hp ↦ absurd (hij.2 hsp) hp.not_ge, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ rfl⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun hn ↦ absurd (hij.1 hsp) hn.not_ge⟩
end ExplicitXY
private lemma dualRow_mkDual_zero (c : Fin n → ℝ) (i : Fin n) : dualRow (mkDual c 0) i = 0 := by
  by_cases hi : i.1 < n - 1 <;> [exact (dualRow_mkDual_of_lt _ _ hi).trans rfl;
    exact dualRow_of_ge _ (Nat.le_of_not_lt hi)]
private lemma hasStrictFDerivAt_dualResidual_of_forall_ne_zero
    {XHat : Matrix (Fin n) (Fin n) ℝ} {z₀ : DualSpace n}
    (hne0 : ∀ i j : Fin n, dualMatrix XHat z₀ i j ≠ 0) :
    HasStrictFDerivAt (dualResidual XHat) (jacobianOp (minimalWeight XHat z₀)) z₀ := by
  let s₀ : Fin n × Fin n → Bool := fun p ↦ decide (0 < dualMatrix XHat z₀ p.1 p.2)
  have hs₀ : dualSignWeight s₀ = minimalWeight XHat z₀ := by ext i j; simp [dualSignWeight, s₀]
  have hca (i j : Fin n) : ContinuousAt (fun z : DualSpace n ↦ dualMatrix XHat z i j) z₀ := by
    have heq : (fun z : DualSpace n ↦ dualMatrix XHat z i j) =
        fun z ↦ XHat i j + ((constraintOp n).adjoint z) (i, j) := by
      ext z; rw [dualMatrix_def, toMat_apply, PiLp.add_apply, toVec_apply]
    rw [heq]; exact (continuous_const.add
      ((PiLp.continuous_apply 2 _ (i, j)).comp (constraintOp n).adjoint.continuous)).continuousAt
  have hev_mem : ∀ᶠ z in 𝓝 z₀, z ∈ dualSignPiece XHat s₀ := by
    simp only [mem_dualSignPiece_iff]
    exact Filter.eventually_all.mpr fun ⟨i, j⟩ ↦ (lt_or_gt_of_ne (hne0 i j)).elim
      (fun hn ↦ Filter.mem_of_superset ((hca i j).preimage_mem_nhds (Iio_mem_nhds hn))
        fun _ hz ↦ ⟨fun h ↦ absurd (decide_eq_true_iff.mp h) hn.not_gt, fun _ ↦ le_of_lt hz⟩)
      (fun hp ↦ Filter.mem_of_superset ((hca i j).preimage_mem_nhds (Ioi_mem_nhds hp))
        fun _ hz ↦ ⟨fun _ ↦ le_of_lt hz, fun h ↦ absurd hp (of_decide_eq_false h)⟩)
  exact (((jacobianOp (minimalWeight XHat z₀)).hasStrictFDerivAt (x := z₀)).add_const
    (dualSignConst XHat s₀)).congr_of_eventuallyEq
      (hev_mem.mono fun z hz ↦ (hs₀ ▸ dualResidual_eq_on_dualSignPiece XHat s₀ hz).symm)
private lemma dualMatrix_add_smul_constCol (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n)
    (c t : ℝ) (i j : Fin n) :
    dualMatrix XHat (y + t • mkDual (fun _ ↦ c) 0) i j = dualMatrix XHat y i j + t * c := by
  rw [dualMatrix_apply, dualMatrix_apply, dualRow_add, dualRow_smul, dualRow_mkDual_zero,
    mul_zero, add_zero, dualCol_add, dualCol_smul, dualCol_mkDual]; ring
private lemma eventually_sub_sign (a : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (0 < a → 0 < a - t) ∧ (a ≤ 0 → a - t < 0) := by
  by_cases ha : 0 < a
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ha)] with t (ht : t < a)
    exact ⟨fun _ ↦ by linarith, fun h ↦ absurd ha h.not_gt⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact ⟨fun h ↦ absurd h ha, fun h ↦ by linarith⟩

private lemma eventually_add_sign (a : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (0 ≤ a → 0 < a + t) ∧ (a < 0 → a + t < 0) := by
  by_cases ha : 0 ≤ a
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact ⟨fun _ ↦ by linarith, fun h ↦ absurd ha h.not_ge⟩
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (neg_pos.mpr (not_le.mp ha)))]
      with t (ht : t < -a)
    exact ⟨fun h ↦ absurd h ha, fun _ ↦ by linarith⟩

private lemma mem_clarkeJacobian_of_constCol_ray (XHat : Matrix (Fin n) (Fin n) ℝ)
    (y : DualSpace n) (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hp : ∀ p : Fin n × Fin n, ∀ᶠ t : ℝ in 𝓝[>] 0,
      dualMatrix XHat (y + t • mkDual (fun _ ↦ c) 0) p.1 p.2 ≠ 0 ∧
        minimalWeight XHat (y + t • mkDual (fun _ ↦ c) 0) p.1 p.2 = M p.1 p.2) :
    jacobianOp M ∈ VariationalAnalysis.clarkeJacobian (dualResidual XHat) y := by
  apply VariationalAnalysis.bouligandJacobian_subset_clarkeJacobian
  let d : DualSpace n := mkDual (fun _ ↦ c) 0; let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have ht0 : Tendsto t atTop (𝓝 0) := by
    simpa [t, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (tendsto_nhdsWithin_iff.mpr
      ⟨ht0, .of_forall fun k ↦ by change 0 < ((k : ℝ) + 1)⁻¹; positivity⟩).eventually <|
      (Filter.eventually_all.mpr hp).mono fun s hs ↦
        (⟨fun i j ↦ (hs (i, j)).1, Matrix.ext fun i j ↦ (hs (i, j)).2⟩ :
          (∀ i j, dualMatrix XHat (y + s • d) i j ≠ 0) ∧ minimalWeight XHat (y + s • d) = M)
  have hu : Tendsto (fun k ↦ y + t (k + N) • d) atTop (𝓝 y) := by
    simpa using
      (tendsto_const_nhds (x := y)).add ((ht0.comp (tendsto_add_atTop_nat N)).smul_const d)
  refine ⟨fun k ↦ y + t (k + N) • d, hu, fun k ↦ (hasStrictFDerivAt_dualResidual_of_forall_ne_zero
    (hN (k + N) (Nat.le_add_left N k)).1).differentiableAt, tendsto_const_nhds.congr fun k ↦ ?_⟩
  rw [(hasStrictFDerivAt_dualResidual_of_forall_ne_zero
    (hN (k + N) (Nat.le_add_left N k)).1).hasFDerivAt.fderiv, (hN (k + N) (Nat.le_add_left N k)).2]
/-- `jacobianOp (minimalWeight XHat y)` belongs to `clarkeJacobian (dualResidual XHat) y`. -/
theorem jacobianOp_minimalWeight_mem_clarkeJacobian (XHat : Matrix (Fin n) (Fin n) ℝ)
    (y : DualSpace n) :
    jacobianOp (minimalWeight XHat y) ∈ VariationalAnalysis.clarkeJacobian (dualResidual XHat) y :=
  mem_clarkeJacobian_of_constCol_ray XHat y (minimalWeight XHat y) (-1) fun ⟨i, j⟩ ↦
    (eventually_sub_sign (dualMatrix XHat y i j)).mono fun t ht ↦ by
      have hm : dualMatrix XHat (y + t • mkDual (fun _ ↦ -1) 0) i j = dualMatrix XHat y i j - t :=
        by rw [dualMatrix_add_smul_constCol]; ring
      by_cases hp : 0 < dualMatrix XHat y i j
      · have hp' : 0 < dualMatrix XHat (y + t • mkDual (fun _ ↦ -1) 0) i j := hm ▸ ht.1 hp
        exact ⟨hp'.ne', by rw [minimalWeight_apply_of_pos hp', minimalWeight_apply_of_pos hp]⟩
      · have hn' : dualMatrix XHat (y + t • mkDual (fun _ ↦ -1) 0) i j < 0 :=
          hm ▸ ht.2 (not_lt.mp hp)
        exact ⟨hn'.ne,
          by rw [minimalWeight_apply_of_le hn'.le, minimalWeight_apply_of_le (not_lt.mp hp)]⟩
/-- `jacobianOp (maximalWeight XHat y)` belongs to `clarkeJacobian (dualResidual XHat) y`. -/
theorem jacobianOp_maximalWeight_mem_clarkeJacobian (XHat : Matrix (Fin n) (Fin n) ℝ)
    (y : DualSpace n) :
    jacobianOp (maximalWeight XHat y) ∈ VariationalAnalysis.clarkeJacobian (dualResidual XHat) y :=
  mem_clarkeJacobian_of_constCol_ray XHat y (maximalWeight XHat y) 1 fun ⟨i, j⟩ ↦
    (eventually_add_sign (dualMatrix XHat y i j)).mono fun t ht ↦ by
      have hm : dualMatrix XHat (y + t • mkDual (fun _ ↦ 1) 0) i j = dualMatrix XHat y i j + t := by
        rw [dualMatrix_add_smul_constCol]; ring
      by_cases hn : 0 ≤ dualMatrix XHat y i j
      · have hp' : 0 < dualMatrix XHat (y + t • mkDual (fun _ ↦ 1) 0) i j := hm ▸ ht.1 hn
        exact ⟨hp'.ne', by rw [minimalWeight_apply_of_pos hp', maximalWeight_apply_of_nonneg hn]⟩
      · have hn' : dualMatrix XHat (y + t • mkDual (fun _ ↦ 1) 0) i j < 0 :=
          hm ▸ ht.2 (not_le.mp hn)
        exact ⟨hn'.ne,
          by rw [minimalWeight_apply_of_le hn'.le, maximalWeight_apply_of_neg (not_le.mp hn)]⟩

private lemma ne_zero_of_sum_max_eq_sum_min {XHat : Matrix (Fin n) (Fin n) ℝ} {y : DualSpace n}
    {i₀ j₀ : Fin n}
    (hsum : ∑ i : Fin n, maximalWeight XHat y i j₀ = ∑ i : Fin n, minimalWeight XHat y i j₀) :
    dualMatrix XHat y i₀ j₀ ≠ 0 := fun hzero ↦ by
  have h0 : ∑ i : Fin n, (maximalWeight XHat y i j₀ - minimalWeight XHat y i j₀) = 0 := by
    rw [Finset.sum_sub_distrib]; linarith
  have hi₀ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    sub_nonneg.mpr (minimalWeight_le_maximalWeight XHat y i j₀)).mp h0 i₀ (Finset.mem_univ i₀)
  rw [maximalWeight_apply_of_nonneg hzero.ge, minimalWeight_apply_of_le hzero.le, sub_zero] at hi₀
  exact one_ne_zero hi₀
private lemma fderiv_proj_smul_eq_sum {XHat : Matrix (Fin n) (Fin n) ℝ} {y : DualSpace n}
    (hdiff : DifferentiableAt ℝ (dualResidual XHat) y) (j₀ : Fin n) (s : ℝ) (W : Fin n → ℝ)
    (hW : ∀ i : Fin n, ∀ᶠ t : ℝ in 𝓝[>] 0,
      max (dualMatrix XHat y i j₀ + t * s) 0 - max (dualMatrix XHat y i j₀) 0 = t * W i) :
    fderiv ℝ (dualResidual XHat) y (s • mkDual (Pi.single j₀ 1) 0) (.inl j₀) = ∑ i, W i := by
  let d : DualSpace n := mkDual (Pi.single j₀ 1) 0
  let projJ : DualSpace n →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ ↦ ℝ) (.inl j₀)
  refine tendsto_nhds_unique ((projJ.continuous.tendsto _).comp
    (hdiff.hasFDerivAt.hasRightDirDerivAt (s • d))) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, Filter.eventually_all.mpr hW] with t (ht : 0 < t) hi
  change _ = t⁻¹ * (dualResidual XHat (y + t • (s • d)) (.inl j₀) - dualResidual XHat y (.inl j₀))
  have harg (i : Fin n) : XHat i j₀ + dualRow (y + t • (s • d)) i + dualCol (y + t • (s • d)) j₀ =
      dualMatrix XHat y i j₀ + t * s := by
    have hdc : dualCol d j₀ = 1 := by simp [d]
    rw [dualMatrix_apply, dualRow_add, dualRow_smul, dualRow_smul, dualRow_mkDual_zero, mul_zero,
      mul_zero, add_zero, dualCol_add, dualCol_smul, dualCol_smul, hdc, mul_one]; ring
  rw [dualResidual_apply_inl, dualResidual_apply_inl, sub_sub_sub_cancel_right,
    ← Finset.sum_sub_distrib]; simp_rw [harg, ← dualMatrix_apply, hi]
  rw [← Finset.mul_sum, inv_mul_cancel_left₀ ht.ne']
private lemma dualMatrix_ne_zero_of_differentiableAt {XHat : Matrix (Fin n) (Fin n) ℝ}
    {y : DualSpace n} (hdiff : DifferentiableAt ℝ (dualResidual XHat) y) (i₀ j₀ : Fin n) :
    dualMatrix XHat y i₀ j₀ ≠ 0 := by
  have hpos := fderiv_proj_smul_eq_sum hdiff j₀ 1 (fun i ↦ maximalWeight XHat y i j₀) fun i ↦
    (eventually_add_sign (dualMatrix XHat y i j₀)).mono fun t ht ↦ by
      by_cases hn : 0 ≤ dualMatrix XHat y i j₀
      · rw [maximalWeight_apply_of_nonneg hn, max_eq_left (by linarith [ht.1 hn]),
          max_eq_left hn]; ring
      · have hneg := not_le.mp hn
        rw [maximalWeight_apply_of_neg hneg, max_eq_right (by linarith [ht.2 hneg]),
          max_eq_right hneg.le]; ring
  have hneg := fderiv_proj_smul_eq_sum hdiff j₀ (-1) (fun i ↦ -minimalWeight XHat y i j₀) fun i ↦
    (eventually_sub_sign (dualMatrix XHat y i j₀)).mono fun t ht ↦ by
      by_cases hp : 0 < dualMatrix XHat y i j₀
      · rw [minimalWeight_apply_of_pos hp, max_eq_left (by linarith [ht.1 hp]),
          max_eq_left hp.le]; ring
      · have hle := not_lt.mp hp
        rw [minimalWeight_apply_of_le hle, max_eq_right (by linarith [ht.2 hle]),
          max_eq_right hle]; ring
  have hc : fderiv ℝ (dualResidual XHat) y ((1 : ℝ) • mkDual (Pi.single j₀ 1) 0) (.inl j₀) +
      fderiv ℝ (dualResidual XHat) y ((-1 : ℝ) • mkDual (Pi.single j₀ 1) 0) (.inl j₀) = 0 := by
    rw [one_smul, neg_one_smul, map_neg, PiLp.neg_apply, add_neg_cancel]
  rw [hpos, hneg, Finset.sum_neg_distrib] at hc; exact ne_zero_of_sum_max_eq_sum_min (by linarith)

/-- **Counterexample refuting equality between Clarke's generalized Jacobian and
`dualJacobianSet`**: at $n = 2$, $\hat{X} = 0$, $y = 0$, $\mathcal{V}(I_2) \in \hat{\partial} F(0)$
yet $\mathcal{V}(I_2) \notin \partial_{\mathrm{Clarke}} F(0)$. -/
theorem erratum_clarkeJacobian_ne_dualJacobianSet_finTwo :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ dualWeightSet (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 ∧
      jacobianOp (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ dualJacobianSet 0 0 ∧
      jacobianOp (1 : Matrix (Fin 2) (Fin 2) ℝ) ∉
        VariationalAnalysis.clarkeJacobian (dualResidual (0 : Matrix (Fin 2) (Fin 2) ℝ)) 0 ∧
      VariationalAnalysis.clarkeJacobian (dualResidual (0 : Matrix (Fin 2) (Fin 2) ℝ)) 0 ≠
        dualJacobianSet 0 0 := by
  have h1_mem : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
      dualWeightSet (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 := fun i j ↦ by
    rw [show dualMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 i j = 0 by simp]
    refine ⟨fun h ↦ absurd h (lt_irrefl 0), fun _ ↦ ?_, fun h ↦ absurd h (lt_irrefl 0)⟩
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  have hV_mem : jacobianOp (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ dualJacobianSet 0 0 := ⟨1, h1_mem, rfl⟩
  let e0 : DualSpace 2 := mkDual ![1, 0] 0; let e1 : DualSpace 2 := mkDual ![0, 1] 0
  let ev (u : DualSpace 2) (k : Fin 2 ⊕ Fin 1) : (DualSpace 2 →L[ℝ] DualSpace 2) →L[ℝ] ℝ :=
    (PiLp.proj (p := 2) (fun _ ↦ ℝ) k).comp (ContinuousLinearMap.apply ℝ (DualSpace 2) u)
  let Ψ : (DualSpace 2 →L[ℝ] DualSpace 2) →L[ℝ] ℝ :=
    (2 : ℝ) • ev e0 (.inr 0) - (2 : ℝ) • ev e1 (.inr 0) + ev e1 (.inl 1) - ev e0 (.inl 0)
  have hΨ_jac (M : Matrix (Fin 2) (Fin 2) ℝ) :
      Ψ (jacobianOp M) = M 0 0 + M 1 1 - M 0 1 - M 1 0 := by
    have hr0 := dualRow_mkDual_zero ![1, 0]; have hr1 := dualRow_mkDual_zero ![0, 1]
    have hc : dualCol e0 0 = 1 ∧ dualCol e0 1 = 0 ∧ dualCol e1 0 = 0 ∧ dualCol e1 1 = 1 ∧
        e0 (.inr 0) = 0 ∧ e1 (.inr 0) = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    change 2 * jacobianOp M e0 (.inr 0) - 2 * jacobianOp M e1 (.inr 0) +
      jacobianOp M e1 (.inl 1) - jacobianOp M e0 (.inl 0) = _
    rw [jacobianOp_apply_inr, jacobianOp_apply_inr, jacobianOp_apply_inl, jacobianOp_apply_inl]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.zero_eta, e0, e1, hr0, hr1, hc.1, hc.2.1,
      hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]; ring
  have hΨ_fd (z : DualSpace 2)
      (hz : DifferentiableAt ℝ (dualResidual (0 : Matrix (Fin 2) (Fin 2) ℝ)) z) :
      Ψ (fderiv ℝ (dualResidual (0 : Matrix (Fin 2) (Fin 2) ℝ)) z) ≤ 1 := by
    rw [(hasStrictFDerivAt_dualResidual_of_forall_ne_zero
      (dualMatrix_ne_zero_of_differentiableAt hz)).hasFDerivAt.fderiv, hΨ_jac]
    have hm := minimalWeight_mem_dualWeightSet (0 : Matrix (Fin 2) (Fin 2) ℝ) z
    have h01 := entry_nonneg_of_mem_dualWeightSet hm 0 1
    have h10 := entry_nonneg_of_mem_dualWeightSet hm 1 0
    have h00_le := entry_le_one_of_mem_dualWeightSet hm 0 0
    have h11_le := entry_le_one_of_mem_dualWeightSet hm 1 1
    by_cases h00 : 0 < dualMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) z 0 0
    · by_cases h11 : 0 < dualMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) z 1 1
      · have hor : 0 < dualMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) z 0 1 ∨
            0 < dualMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) z 1 0 := by
          by_contra hboth; push Not at hboth
          linarith [show dualMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) z 0 0 +
            dualMatrix 0 z 1 1 = dualMatrix 0 z 0 1 + dualMatrix 0 z 1 0 by
            simp [dualMatrix_apply]; ring]
        rcases hor with hp | hp <;>
          [linarith [minimalWeight_apply_of_pos hp]; linarith [minimalWeight_apply_of_pos hp]]
      · linarith [minimalWeight_apply_of_le (not_lt.mp h11)]
    · linarith [minimalWeight_apply_of_le (not_lt.mp h00)]
  have hsub : VariationalAnalysis.clarkeJacobian
      (dualResidual (0 : Matrix (Fin 2) (Fin 2) ℝ)) 0 ⊆ {V | Ψ V ≤ 1} := by
    rw [VariationalAnalysis.clarkeJacobian_def]
    exact convexHull_min (fun V ⟨u, _, hud, huf⟩ ↦ le_of_tendsto ((Ψ.continuous.tendsto V).comp huf)
      (.of_forall fun k ↦ hΨ_fd (u k) (hud k))) ((convex_Iic 1).linear_preimage Ψ.toLinearMap)
  have hnot : jacobianOp (1 : Matrix (Fin 2) (Fin 2) ℝ) ∉
      VariationalAnalysis.clarkeJacobian (dualResidual (0 : Matrix (Fin 2) (Fin 2) ℝ)) 0 :=
    fun hmem ↦ by
      have hle : Ψ (jacobianOp 1) ≤ 1 := hsub hmem
      rw [hΨ_jac] at hle; norm_num [Matrix.one_apply] at hle
  exact ⟨h1_mem, hV_mem, hnot, fun hEq ↦ hnot (hEq ▸ hV_mem)⟩

private lemma dualWeightSet_eq_singleton_of_sc {XHat : Matrix (Fin n) (Fin n) ℝ} {y : DualSpace n}
    (hsc : ∀ i j : Fin n, 0 < primalFromDual XHat y i j + dualSlackFromDual XHat y i j) :
    dualWeightSet XHat y = {minimalWeight XHat y} := by
  refine Subset.antisymm (fun M hM ↦ Set.mem_singleton_iff.mpr (Matrix.ext fun i j ↦ ?_))
    (Set.singleton_subset_iff.mpr (minimalWeight_mem_dualWeightSet XHat y))
  rcases lt_or_gt_of_ne (abs_pos.mp (primalFromDual_add_dualSlackFromDual_apply XHat y i j ▸
      hsc i j)) with hn | hp <;>
    [rw [(hM i j).2.2 hn, minimalWeight_apply_of_le hn.le];
     rw [(hM i j).1 hp, minimalWeight_apply_of_pos hp]]

/-- Repaired Clarke-surrogate equality under strict complementarity $X(y) + Z(y) > 0$. -/
theorem clarkeJacobian_dualResidual_eq_dualJacobianSet_of_strict_complementarity
    {XHat : Matrix (Fin n) (Fin n) ℝ} {y : DualSpace n}
    (hsc : ∀ i j : Fin n, 0 < primalFromDual XHat y i j + dualSlackFromDual XHat y i j) :
    VariationalAnalysis.clarkeJacobian (dualResidual XHat) y = dualJacobianSet XHat y := by
  rw [(hasStrictFDerivAt_dualResidual_of_forall_ne_zero fun i j ↦ abs_pos.mp
    (primalFromDual_add_dualSlackFromDual_apply XHat y i j ▸ hsc i j)).clarkeJacobian_eq_singleton,
    dualJacobianSet_def, dualWeightSet_eq_singleton_of_sc hsc, Set.image_singleton]
end GeneralizedJacobians

/-! ### Section 4: Nonsingularity of `jacobianOp` iff Bipartite Connectedness -/

section JacobianNonsingularity
variable {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
/-- If `M.supportGraph` is disconnected (`n ≥ 1`), then `jacobianOp M` is singular (not `IsUnit`),
without requiring nonnegativity of `M`. -/
theorem not_isUnit_jacobianOp_of_not_connected (hdisc : ¬ M.supportGraph.Connected) :
    ¬ IsUnit (jacobianOp M) := by
  rw [Optimization.isUnit_clm_iff_injective]; intro hinj; have hn_pos : 0 < n := NeZero.pos n
  rw [supportGraph_connected_iff_no_block_partition M (by omega), not_not] at hdisc
  obtain ⟨R, C, hge, hle, hRC, hcR⟩ := hdisc
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
  let rFull : Fin n → ℝ := fun i ↦ if i ∈ R then 1 else 0
  let cFull : Fin n → ℝ := fun j ↦ if j ∈ C then -1 else 0
  let d : DualSpace n :=
    mkDual (fun j ↦ cFull j + rFull ilast) (fun i ↦ rFull ⟨i.1, by omega⟩ - rFull ilast)
  have hd_sum (i j : Fin n) : dualRow d i + dualCol d j = rFull i + cFull j := by
    have hr : dualRow d i = rFull i - rFull ilast := by
      by_cases hi : i.1 < n - 1 <;> [exact dualRow_mkDual_of_lt _ _ hi;
        (rw [show i = ilast from Fin.ext (by dsimp only [ilast]; omega), dualRow_last, sub_self])]
    rw [hr, dualCol_mkDual]; ring
  have hd_ne : d ≠ 0 := fun hd0 ↦ by
    have h0 (i j : Fin n) : rFull i + cFull j = 0 := by simpa [hd0] using (hd_sum i j).symm
    by_cases hRne : R.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hRne
      have hC : C = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦ by_contra fun hjC ↦ by
        linarith [h0 i₀ j, show rFull i₀ = 1 from ite_eq_left hi₀,
          show cFull j = 0 from ite_eq_right hjC]
      have hR : R = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦ by_contra fun hiR ↦ by
        linarith [h0 i ilast, show cFull ilast = -1 from ite_eq_left (hC ▸ Finset.mem_univ ilast),
          show rFull i = 0 from ite_eq_right hiR]
      rw [hR, hC, Finset.card_univ, Fintype.card_fin] at hle; omega
    · have hR : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
      have hC : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hjC ↦ by
        linarith [h0 ilast j, show rFull ilast = 0 from ite_eq_right (hR ▸ Finset.notMem_empty _),
          show cFull j = -1 from ite_eq_left hjC]
      rw [hR, hC, Finset.card_empty] at hge; omega
  have hdiag : Optimization.diagCLM (toVec M) ((constraintOp n).adjoint d) = 0 := by
    ext ⟨i, j⟩; simp only [Optimization.diagCLM_apply, toVec_apply, constraintOp_adjoint_apply,
      PiLp.zero_apply, hd_sum i j]
    by_cases hiR : i ∈ R
    · by_cases hjC : j ∈ C <;> [simp [rFull, cFull, hiR, hjC]; rw [hRC i hiR j hjC, zero_mul]]
    · by_cases hjC : j ∈ C <;> [rw [hcR i hiR j hjC, zero_mul]; simp [rFull, cFull, hiR, hjC]]
  exact hd_ne (hinj (by rw [map_zero, jacobianOp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hdiag, map_zero]))
/-- For $n \ge 1$ and $M \ge 0$, `jacobianOp M` is injective iff `M.supportGraph` is connected. -/
theorem injective_jacobianOp_iff_connected (hM : ∀ i j, 0 ≤ M i j) :
    Function.Injective (jacobianOp M) ↔ M.supportGraph.Connected := by
  refine ⟨fun hinj ↦ by_contra fun hdisc ↦ not_isUnit_jacobianOp_of_not_connected hdisc
    (Optimization.isUnit_clm_iff_injective.mpr hinj), fun hconn u v huv ↦ ?_⟩
  have hn_pos : 0 < n := NeZero.pos n
  set d : DualSpace n := u - v; suffices d = 0 from sub_eq_zero.mp this
  have hquad : ∑ i : Fin n, ∑ j : Fin n, M i j * (dualRow d i + dualCol d j) ^ 2 = 0 := by
    rw [← inner_jacobianOp_self_eq_sum, show jacobianOp M d = 0 by rw [map_sub, huv, sub_self],
      inner_zero_left]
  have hzero (i j : Fin n) (hne : M i j ≠ 0) : dualRow d i + dualCol d j = 0 := by
    have hr := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
      mul_nonneg (hM i' j') (sq_nonneg _)).mp hquad i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      mul_nonneg (hM i j') (sq_nonneg _)).mp hr j (Finset.mem_univ j))).resolve_left hne)
  by_contra hd_ne
  let R : Finset (Fin n) := Finset.univ.filter fun i ↦ dualRow d i = 0
  let C : Finset (Fin n) := Finset.univ.filter fun j ↦ dualCol d j = 0
  have hge : 1 ≤ R.card + C.card := Nat.le_trans
    (Finset.card_pos.mpr ⟨⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, dualRow_last d⟩⟩) (Nat.le_add_right _ _)
  have hle : R.card + C.card ≤ n + n - 1 := by
    have hRn : R.card ≤ n := by simpa using Finset.card_le_univ R
    have hCn : C.card ≤ n := by simpa using Finset.card_le_univ C
    by_contra hgt; have hRC_eq : R.card = n ∧ C.card = n := by omega
    have hR_univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ R) (by simp [hRC_eq.1])
    have hC_univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ C) (by simp [hRC_eq.2])
    exact hd_ne (dualSpace_ext
      (fun j ↦ (Finset.mem_filter.mp (hC_univ ▸ Finset.mem_univ j)).2.trans (dualCol_zero j).symm)
      (fun i ↦ (Finset.mem_filter.mp (hR_univ ▸ Finset.mem_univ i)).2.trans (dualRow_zero i).symm))
  refine (supportGraph_connected_iff_no_block_partition M (by omega)).mp hconn
    ⟨R, C, hge, hle, fun i hiR j hjC ↦ by_contra fun hne0 ↦ ?_,
      fun i hiR j hjC ↦ by_contra fun hne0 ↦ ?_⟩
  · have hs := hzero i j hne0; rw [(Finset.mem_filter.mp hiR).2, zero_add] at hs
    exact hjC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
  · have hs := hzero i j hne0; rw [(Finset.mem_filter.mp hjC).2, add_zero] at hs
    exact hiR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
/-- For $n \ge 1$ and $M \ge 0$, $\mathcal{V}(M)$ is nonsingular iff `M.supportGraph` is connected.
-/
theorem isUnit_jacobianOp_iff_connected (hM : ∀ i j, 0 ≤ M i j) :
    IsUnit (jacobianOp M) ↔ M.supportGraph.Connected :=
  Optimization.isUnit_clm_iff_injective.trans (injective_jacobianOp_iff_connected hM)
end JacobianNonsingularity

/-! ### Section 5: Generalized Jacobian Nonsingularity and Singleton Equivalence -/

section SystemSingularity
variable {n : ℕ} [NeZero n] (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n)
/-- Every operator in `dualJacobianSet XHat y` is invertible iff `primalFromDual XHat y` has a
connected bipartite support graph (`n ≥ 1`). -/
theorem forall_mem_dualJacobianSet_isUnit_iff_connected :
    (∀ V ∈ dualJacobianSet XHat y, IsUnit V) ↔ (primalFromDual XHat y).supportGraph.Connected := by
  refine ⟨fun hall ↦ ?_, fun hconn V ⟨M, hM, hMV⟩ ↦ hMV ▸ ?_⟩
  · have hconn_min := (isUnit_jacobianOp_iff_connected
      (entry_nonneg_of_mem_dualWeightSet (minimalWeight_mem_dualWeightSet XHat y))).mp
      (hall _ ⟨minimalWeight XHat y, minimalWeight_mem_dualWeightSet XHat y, rfl⟩)
    rwa [supportGraph_minimalWeight_eq] at hconn_min
  · refine (isUnit_jacobianOp_iff_connected (entry_nonneg_of_mem_dualWeightSet hM)).mpr ?_
    rw [SimpleGraph.connected_iff_exists_forall_reachable] at hconn ⊢
    exact let ⟨v₀, hv₀⟩ := hconn
      ⟨v₀, fun w ↦ (hv₀ w).mono (supportGraph_le_of_mem_dualWeightSet hM)⟩
/-- Every operator in `clarkeJacobian (dualResidual XHat) y` is invertible iff
`primalFromDual XHat y` has a connected bipartite support graph (`n ≥ 1`). -/
theorem forall_mem_clarkeJacobian_isUnit_iff_connected :
    (∀ V ∈ VariationalAnalysis.clarkeJacobian (dualResidual XHat) y, IsUnit V) ↔
      (primalFromDual XHat y).supportGraph.Connected := by
  refine ⟨fun hall ↦ ?_, fun hconn V hV ↦
    (forall_mem_dualJacobianSet_isUnit_iff_connected XHat y).mpr hconn V
      (clarkeJacobian_dualResidual_subset_dualJacobianSet XHat y hV)⟩
  have hconn_min := (isUnit_jacobianOp_iff_connected
    (entry_nonneg_of_mem_dualWeightSet (minimalWeight_mem_dualWeightSet XHat y))).mp
    (hall _ (jacobianOp_minimalWeight_mem_clarkeJacobian XHat y))
  rwa [supportGraph_minimalWeight_eq] at hconn_min
end SystemSingularity

section SmoothnessTFAE
variable {n : ℕ}
private lemma strict_complementarity_of_jacobianOp_min_eq_max
    {XHat : Matrix (Fin n) (Fin n) ℝ} {y : DualSpace n}
    (heq : jacobianOp (minimalWeight XHat y) = jacobianOp (maximalWeight XHat y)) :
    ∀ i j : Fin n, 0 < primalFromDual XHat y i j + dualSlackFromDual XHat y i j := fun i₀ j₀ ↦ by
  rw [primalFromDual_add_dualSlackFromDual_apply]
  refine abs_pos.mpr (ne_zero_of_sum_max_eq_sum_min ?_)
  have hj := congrArg (fun V : DualSpace n →L[ℝ] DualSpace n ↦
    V (mkDual (Pi.single j₀ 1) 0) (.inl j₀)) heq.symm
  have hd : dualCol (mkDual (Pi.single j₀ (1 : ℝ)) 0) j₀ = 1 := by simp
  simpa only [jacobianOp_apply_inl, dualRow_mkDual_zero, zero_add, hd, mul_one] using hj
variable (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n)
/-- `dualResidual XHat` is Fréchet differentiable at `y` iff strict complementarity holds. -/
theorem differentiableAt_dualResidual_iff_strict_complementarity :
    DifferentiableAt ℝ (dualResidual XHat) y ↔
      ∀ i j : Fin n, 0 < primalFromDual XHat y i j + dualSlackFromDual XHat y i j :=
  ⟨fun hdiff i j ↦ primalFromDual_add_dualSlackFromDual_apply XHat y i j ▸
    abs_pos.mpr (dualMatrix_ne_zero_of_differentiableAt hdiff i j),
    fun hsc ↦ (hasStrictFDerivAt_dualResidual_of_forall_ne_zero fun i j ↦ abs_pos.mp
      (primalFromDual_add_dualSlackFromDual_apply XHat y i j ▸ hsc i j)).differentiableAt⟩
/-- `clarkeJacobian (dualResidual XHat) y` is a singleton iff strict complementarity holds. -/
theorem exists_clarkeJacobian_dualResidual_eq_singleton_iff_strict_complementarity :
    (∃ V, VariationalAnalysis.clarkeJacobian (dualResidual XHat) y = {V}) ↔
      ∀ i j : Fin n, 0 < primalFromDual XHat y i j + dualSlackFromDual XHat y i j :=
  ⟨fun ⟨_, hV⟩ ↦ strict_complementarity_of_jacobianOp_min_eq_max
    ((Set.mem_singleton_iff.mp (hV ▸ jacobianOp_minimalWeight_mem_clarkeJacobian XHat y)).trans
      (Set.mem_singleton_iff.mp (hV ▸ jacobianOp_maximalWeight_mem_clarkeJacobian XHat y)).symm),
    fun hsc ↦ ⟨jacobianOp (minimalWeight XHat y), (hasStrictFDerivAt_dualResidual_of_forall_ne_zero
      fun i j ↦ abs_pos.mp (primalFromDual_add_dualSlackFromDual_apply XHat y i j ▸
        hsc i j)).clarkeJacobian_eq_singleton⟩⟩
/-- `dualJacobianSet XHat y` is a singleton iff strict complementarity holds. -/
theorem exists_dualJacobianSet_eq_singleton_iff_strict_complementarity :
    (∃ V, dualJacobianSet XHat y = {V}) ↔
      ∀ i j : Fin n, 0 < primalFromDual XHat y i j + dualSlackFromDual XHat y i j := by
  refine ⟨fun ⟨V, hV⟩ ↦ strict_complementarity_of_jacobianOp_min_eq_max ?_, fun hsc ↦
    ⟨jacobianOp (minimalWeight XHat y), by
      rw [dualJacobianSet_def, dualWeightSet_eq_singleton_of_sc hsc, Set.image_singleton]⟩⟩
  have hmin : jacobianOp (minimalWeight XHat y) ∈ dualJacobianSet XHat y :=
    ⟨minimalWeight XHat y, minimalWeight_mem_dualWeightSet XHat y, rfl⟩
  have hmax : jacobianOp (maximalWeight XHat y) ∈ dualJacobianSet XHat y :=
    ⟨maximalWeight XHat y, maximalWeight_mem_dualWeightSet XHat y, rfl⟩
  rw [hV] at hmin hmax; exact hmin.trans hmax.symm
/-- `dualWeightSet XHat y` is a singleton iff strict complementarity holds. -/
theorem exists_dualWeightSet_eq_singleton_iff_strict_complementarity :
    (∃ M, dualWeightSet XHat y = {M}) ↔
      ∀ i j : Fin n, 0 < primalFromDual XHat y i j + dualSlackFromDual XHat y i j :=
  ⟨fun ⟨_, hM⟩ ↦ strict_complementarity_of_jacobianOp_min_eq_max (congrArg jacobianOp
    ((Set.mem_singleton_iff.mp (hM ▸ minimalWeight_mem_dualWeightSet XHat y)).trans
      (Set.mem_singleton_iff.mp (hM ▸ maximalWeight_mem_dualWeightSet XHat y)).symm)),
    fun hsc ↦ ⟨minimalWeight XHat y, dualWeightSet_eq_singleton_of_sc hsc⟩⟩
/-- Five-way equivalence uniting Fréchet differentiability, singleton Jacobians, singleton
`dualWeightSet`, and strict complementarity. -/
theorem differentiableAt_dualResidual_tfae :
    [DifferentiableAt ℝ (dualResidual XHat) y,
      ∃ V, VariationalAnalysis.clarkeJacobian (dualResidual XHat) y = {V},
      ∃ V, dualJacobianSet XHat y = {V}, ∃ M, dualWeightSet XHat y = {M},
      ∀ i j : Fin n, 0 < primalFromDual XHat y i j + dualSlackFromDual XHat y i j].TFAE := by
  let sc := ∀ i j : Fin n, 0 < primalFromDual XHat y i j + dualSlackFromDual XHat y i j
  have h (p : Prop) (hp : p ∈ [DifferentiableAt ℝ (dualResidual XHat) y,
      ∃ V, VariationalAnalysis.clarkeJacobian (dualResidual XHat) y = {V},
      ∃ V, dualJacobianSet XHat y = {V}, ∃ M, dualWeightSet XHat y = {M}, sc]) : p ↔ sc := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      [exact differentiableAt_dualResidual_iff_strict_complementarity XHat y;
       exact exists_clarkeJacobian_dualResidual_eq_singleton_iff_strict_complementarity XHat y;
       exact exists_dualJacobianSet_eq_singleton_iff_strict_complementarity XHat y;
       exact exists_dualWeightSet_eq_singleton_iff_strict_complementarity XHat y; exact Iff.rfl]
  exact fun a ha b hb ↦ (h a ha).trans (h b hb).symm
end SmoothnessTFAE

/-! ### Section 6: Local Q-Quadratic Convergence of Semismooth Newton for Connected $X^*$ -/

section ConnectedNewtonConvergence
variable {n : ℕ} [NeZero n] {XHat : Matrix (Fin n) (Fin n) ℝ} {yStar : DualSpace n}
/-- Local Q-quadratic convergence of the Clarke semismooth Newton method for connected $X^*$. -/
theorem exists_ball_connected_clarkeSemismoothNewton_qQuadratic (hF : dualResidual XHat yStar = 0)
    (hconn : (primalFromDual XHat yStar).supportGraph.Connected) :
    ∃ δ > 0, ∃ M > 0, (∀ y ∈ Metric.ball yStar δ,
        ∀ V ∈ VariationalAnalysis.clarkeJacobian (dualResidual XHat) y, IsUnit V) ∧
      (∀ y₀ ∈ Metric.ball yStar δ, ∀ selectV : DualSpace n → DualSpace n →L[ℝ] DualSpace n,
        (∀ y ∈ Metric.ball yStar δ,
          selectV y ∈ VariationalAnalysis.clarkeJacobian (dualResidual XHat) y) →
        let y := Optimization.semismoothNewtonIter (dualResidual XHat) selectV y₀
        (∀ k, y k ∈ Metric.ball yStar δ) ∧
          (∀ k, selectV (y k) (y (k + 1) - y k) = -dualResidual XHat (y k)) ∧
          (∀ k, ‖y (k + 1) - yStar‖ ≤ M * ‖y k - yStar‖ ^ 2) ∧
          Optimization.ConvergesQQuadraticallyTo y yStar) ∧
      (∀ y : ℕ → DualSpace n, y 0 ∈ Metric.ball yStar δ →
        (∀ k, ∃ V ∈ VariationalAnalysis.clarkeJacobian (dualResidual XHat) (y k),
          V (y (k + 1) - y k) = -dualResidual XHat (y k)) →
        (∀ k, y k ∈ Metric.ball yStar δ) ∧ (∀ k, ‖y (k + 1) - yStar‖ ≤ M * ‖y k - yStar‖ ^ 2) ∧
          Optimization.ConvergesQQuadraticallyTo y yStar) :=
  Optimization.exists_ball_clarkeSemismoothNewton_qQuadratic hF
    (isStronglySemismoothWrtAt_clarkeJacobian_dualResidual XHat yStar) fun V hV ↦
    Optimization.isUnit_clm_iff_ker_eq_bot.mp
      ((forall_mem_clarkeJacobian_isUnit_iff_connected XHat yStar).mpr hconn V hV)
/-- Local Q-quadratic convergence of the surrogate-Jacobian semismooth Newton method for connected
$X^*$. -/
theorem exists_ball_connected_dualSemismoothNewton_qQuadratic (hF : dualResidual XHat yStar = 0)
    (hconn : (primalFromDual XHat yStar).supportGraph.Connected) :
    ∃ δ > 0, ∃ M > 0, (∀ y ∈ Metric.ball yStar δ, ∀ V ∈ dualJacobianSet XHat y, IsUnit V) ∧
      (∀ y₀ ∈ Metric.ball yStar δ, ∀ selectV : DualSpace n → DualSpace n →L[ℝ] DualSpace n,
        (∀ y ∈ Metric.ball yStar δ, selectV y ∈ dualJacobianSet XHat y) →
        let y := Optimization.semismoothNewtonIter (dualResidual XHat) selectV y₀
        (∀ k, y k ∈ Metric.ball yStar δ) ∧
          (∀ k, selectV (y k) (y (k + 1) - y k) = -dualResidual XHat (y k)) ∧
          (∀ k, ‖y (k + 1) - yStar‖ ≤ M * ‖y k - yStar‖ ^ 2) ∧
          Optimization.ConvergesQQuadraticallyTo y yStar) ∧
      (∀ y : ℕ → DualSpace n, y 0 ∈ Metric.ball yStar δ →
        (∀ k, ∃ V ∈ dualJacobianSet XHat (y k), V (y (k + 1) - y k) = -dualResidual XHat (y k)) →
        (∀ k, y k ∈ Metric.ball yStar δ) ∧ (∀ k, ‖y (k + 1) - yStar‖ ≤ M * ‖y k - yStar‖ ^ 2) ∧
          Optimization.ConvergesQQuadraticallyTo y yStar) :=
  Optimization.exists_ball_semismoothNewton_qQuadratic hF
    (isStronglySemismoothWrtAt_dualResidual XHat yStar)
    ((forall_mem_dualJacobianSet_isUnit_iff_connected XHat yStar).mpr hconn)
end ConnectedNewtonConvergence

/-! ### Section 7: `Fin 2` Witnesses on `DualSpace 2` -/

section Witnesses
/-- Positive `[Nontrivial]` `Fin 2` witness: `jacobianOp (uniformDoublyStochastic 2)` is invertible.
-/
theorem isUnit_jacobianOp_uniformDoublyStochastic_finTwo :
    IsUnit (jacobianOp (uniformDoublyStochastic 2)) :=
  (isUnit_jacobianOp_iff_connected fun i j ↦ (uniformDoublyStochastic_pos i j).le).mpr
    uniformDoublyStochastic2_supportGraph_connected
/-- Negative `[Nontrivial]` `Fin 2` witness: `jacobianOp (1 : Matrix (Fin 2) (Fin 2) ℝ)` is
singular. -/
theorem not_isUnit_jacobianOp_one_finTwo : ¬ IsUnit (jacobianOp (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  not_isUnit_jacobianOp_of_not_connected not_one_finTwo_supportGraph_connected
/-- Positive `[Nontrivial]` `Fin 2` witness on `DualSpace 2` for Jacobian nonsingularity and
differentiability. -/
theorem forall_mem_dualJacobianSet_isUnit_uniform_zero_finTwo :
    (∀ V ∈ dualJacobianSet (uniformDoublyStochastic 2) 0, IsUnit V) ∧
      DifferentiableAt ℝ (dualResidual (uniformDoublyStochastic 2)) 0 := by
  have hprimal : primalFromDual (uniformDoublyStochastic 2) 0 = uniformDoublyStochastic 2 := by
    ext i j; rw [primalFromDual_apply, dualRow_zero, dualCol_zero, add_zero, add_zero,
      uniformDoublyStochastic_apply]; norm_num
  refine ⟨(forall_mem_dualJacobianSet_isUnit_iff_connected _ 0).mpr ?_,
    (differentiableAt_dualResidual_iff_strict_complementarity _ 0).mpr fun i j ↦ ?_⟩
  · rw [hprimal]; exact uniformDoublyStochastic2_supportGraph_connected
  · linarith [show 0 < primalFromDual (uniformDoublyStochastic 2) 0 i j by
      rw [hprimal]; exact uniformDoublyStochastic_pos i j,
      dualSlackFromDual_nonneg (uniformDoublyStochastic 2) 0 i j]
/-- Negative `[Nontrivial]` `Fin 2` witness on `DualSpace 2` for Jacobian nonsingularity and
differentiability. -/
theorem not_forall_mem_dualJacobianSet_isUnit_zero_zero_finTwo :
    (¬ ∀ V ∈ dualJacobianSet (0 : Matrix (Fin 2) (Fin 2) ℝ) 0, IsUnit V) ∧
      ¬ DifferentiableAt ℝ (dualResidual (0 : Matrix (Fin 2) (Fin 2) ℝ)) 0 := by
  refine ⟨fun hall ↦ not_isUnit_jacobianOp_one_finTwo
    (hall _ erratum_clarkeJacobian_ne_dualJacobianSet_finTwo.2.1), ?_⟩
  rw [differentiableAt_dualResidual_iff_strict_complementarity]; intro hsc; have h00 := hsc 0 0
  rw [primalFromDual_add_dualSlackFromDual_apply] at h00; simp at h00
end Witnesses

end Papers.arxiv_2107_09631
