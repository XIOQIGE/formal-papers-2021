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

public import Papers.arxiv_2107_09631.ConnectedNewton
public import Papers.arxiv_2107_09631.EquivalenceClass

/-!
# Vertices of Dual Equivalence Classes and the Modified Semismooth Newton Method

Formalizes Sections 3.1.4 and 3.2 of `NewtonNearestDSmatrix_submission.tex` (`arXiv:2107.09631v1`):
vertex connectedness characterization, maximal Jacobian nonsingularity, finiteness/existence of
vertices, combinatorial block-shift vertex finding, set-to-set distance and local proximity near
$[y^*]$, modified semismooth Newton Q-quadratic convergence, single-step exactness, no-cycling,
and `Fin 2` witnesses.

## Main declarations
- `mem_extremePoints_dualEquivClass_iff`,
  `mem_extremePoints_dualEquivClass_iff_maximalWeight_connected`,
  `mem_extremePoints_dualEquivClass_iff_connected_of_maximal`,
  `isUnit_jacobianOp_maximalWeight_of_mem_extremePoints`,
  `exists_mem_dualJacobianSet_isUnit_of_mem_extremePoints`,
  `exists_mem_clarkeJacobian_isUnit_of_mem_extremePoints`, `finite_extremePoints_dualEquivClass`,
  `finite_extremePoints_dualSolutionSet`.
- `unreachableRows`, `unreachableCols`,
  `supportGraph_maximalWeight_connected_iff_unreachable_eq_empty`,
  `shift_unreachable_pos_rule`, `shift_unreachable_neg_rule`, `vertexShiftStep`, `findEquivVertex`,
  `findEquivVertex_mem_dualEquivClass`, `findEquivVertex_mem_extremePoints`,
  `findEquivVertex_of_mem_extremePoints`, `nonempty_extremePoints_dualEquivClass`,
  `nonempty_extremePoints_dualSolutionSet`.
- `setInfDist`, `setInfDist_nonneg`, `setInfDist_le_dist`, `le_setInfDist`, `setInfDist_le_infDist`,
  `setInfDist_comm`, `exists_pos_infDist_dualEquivClass_and_extremePoints_le`,
  `exists_pos_lt_infDist_dualEquivClass_and_extremePoints`,
  `exists_pos_lt_infDist_of_setInfDist_dualEquivClass_lt`.
- `modifiedNewtonStep`, `modifiedNewtonIter`,
  `exists_ball_dualResidual_sub_jacobianOp_maximalWeight_eq_zero`,
  `exists_modifiedNewton_infDist_qQuadratic`, `exists_modifiedNewtonIter_qQuadratic_to_point`,
  `exists_modifiedNewtonIter_findEquivVertex_qQuadratic`,
  `disconnected_perm_modifiedNewton_finTwo_witness`.

## Source correspondence
`NewtonNearestDSmatrix_submission.tex` (`arXiv:2107.09631v1`,
lines 2026–2535):
- ``, ``, ``: `mem_extremePoints_dualEquivClass_iff`,
  `isUnit_jacobianOp_maximalWeight_of_mem_extremePoints`,
  `exists_mem_dualJacobianSet_isUnit_of_mem_extremePoints`,
  `finite_extremePoints_dualEquivClass`, `finite_extremePoints_dualSolutionSet`.
- ``, ``, ``, ``: `unreachableRows`,
  `unreachableCols`, `shift_unreachable_pos_rule`, `shift_unreachable_neg_rule`, `findEquivVertex`,
  `findEquivVertex_mem_extremePoints`, `nonempty_extremePoints_dualEquivClass`.
- ``, ``, ``: `setInfDist`,
  `exists_pos_infDist_dualEquivClass_and_extremePoints_le`,
  `exists_pos_lt_infDist_dualEquivClass_and_extremePoints`,
  `exists_pos_lt_infDist_of_setInfDist_dualEquivClass_lt`.
- ``, ``, ``: `modifiedNewtonStep`, `modifiedNewtonIter`,
  `exists_modifiedNewton_infDist_qQuadratic`, `exists_modifiedNewtonIter_qQuadratic_to_point`,
  `exists_modifiedNewtonIter_findEquivVertex_qQuadratic`,
  `disconnected_perm_modifiedNewton_finTwo_witness`.

## Formalization Notes
None.
-/

@[expose] public section
open Filter Set PaperLib
open scoped Topology RealInnerProductSpace
namespace Papers.arxiv_2107_09631

open Matrix

/-! ### Section 1: Vertices of Equivalence Classes, Nonsingularity, and Finiteness -/

section VerticesAndNonsingularity
variable {n : ℕ}
private lemma jacobianOp_maximalWeight_eq_zero_iff (XHat : Matrix (Fin n) (Fin n) ℝ)
    (y w : DualSpace n) : jacobianOp (maximalWeight XHat y) w = 0 ↔
      ∀ i j : Fin n, 0 ≤ dualMatrix XHat y i j → dualRow w i + dualCol w j = 0 := by
  have hM_nn := entry_nonneg_of_mem_dualWeightSet (maximalWeight_mem_dualWeightSet XHat y)
  refine ⟨fun h0 i j hnn ↦ ?_, fun hzero ↦ ?_⟩
  · have hquad : ∑ i' : Fin n, ∑ j' : Fin n,
        maximalWeight XHat y i' j' * (dualRow w i' + dualCol w j') ^ 2 = 0 := by
      rw [← inner_jacobianOp_self_eq_sum, h0, inner_zero_left]
    have hr := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
      mul_nonneg (hM_nn i' j') (sq_nonneg _)).mp hquad i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      mul_nonneg (hM_nn i j') (sq_nonneg _)).mp hr j (Finset.mem_univ j)
    rwa [maximalWeight_apply_of_nonneg hnn, one_mul, sq_eq_zero_iff] at hij
  · ext (j | i)
    · rw [jacobianOp_apply_inl, PiLp.zero_apply]; refine Finset.sum_eq_zero fun i' _ ↦ ?_
      by_cases hnn : 0 ≤ dualMatrix XHat y i' j <;>
        [rw [hzero i' j hnn, mul_zero]; rw [maximalWeight_apply_of_neg (not_le.mp hnn), zero_mul]]
    · rw [jacobianOp_apply_inr, PiLp.zero_apply]; refine Finset.sum_eq_zero fun j' _ ↦ ?_
      let i' : Fin n := ⟨i.1, by omega⟩
      rw [(dualRow_of_lt w (show i'.1 < n - 1 from i.2)).symm]
      by_cases hnn : 0 ≤ dualMatrix XHat y i' j' <;>
        [rw [hzero i' j' hnn, mul_zero]; rw [maximalWeight_apply_of_neg (not_le.mp hnn), zero_mul]]
/-- **Vertex characterization of dual equivalence classes:** $y \in \mathrm{ext}[\tilde{y}]$ iff
$y \in [\tilde{y}]$ and `(maximalWeight XHat y).supportGraph` is connected. -/
theorem mem_extremePoints_dualEquivClass_iff [NeZero n] {XHat : Matrix (Fin n) (Fin n) ℝ}
    {yTilde y : DualSpace n} : y ∈ Set.extremePoints ℝ (dualEquivClass XHat yTilde) ↔
      y ∈ dualEquivClass XHat yTilde ∧ (maximalWeight XHat y).supportGraph.Connected := by
  rw [mem_extremePoints_dualEquivClass_iff_ker, ← injective_jacobianOp_iff_connected
    (entry_nonneg_of_mem_dualWeightSet (maximalWeight_mem_dualWeightSet XHat y))]
  refine and_congr_right fun _ ↦ ⟨fun hker u v huv ↦ ?_, fun hinj w hw ↦
    hinj (by rw [map_zero]; exact (jacobianOp_maximalWeight_eq_zero_iff XHat y w).mpr hw)⟩
  have h0 : jacobianOp (maximalWeight XHat y) (u - v) = 0 := by rw [map_sub, huv, sub_self]
  exact sub_eq_zero.mp (hker (u - v) ((jacobianOp_maximalWeight_eq_zero_iff XHat y _).mp h0))
/-- For $n \ge 1$ and $y \in [\tilde{y}]$, $y \in \mathrm{ext}[\tilde{y}]$ iff
`(maximalWeight XHat y).supportGraph` is connected. -/
theorem mem_extremePoints_dualEquivClass_iff_maximalWeight_connected [NeZero n]
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yTilde y : DualSpace n}
    (hy : y ∈ dualEquivClass XHat yTilde) : y ∈ Set.extremePoints ℝ (dualEquivClass XHat yTilde) ↔
      (maximalWeight XHat y).supportGraph.Connected := by
  rw [mem_extremePoints_dualEquivClass_iff, and_iff_right hy]
/-- Parameterized maximal-weight vertex characterization for $M \in \mathcal{M}(y)$. -/
theorem mem_extremePoints_dualEquivClass_iff_connected_of_maximal [NeZero n]
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yTilde y : DualSpace n} {M : Matrix (Fin n) (Fin n) ℝ}
    (hy : y ∈ dualEquivClass XHat yTilde) (hM : M ∈ dualWeightSet XHat y)
    (hmax : ∀ i j, 0 ≤ dualMatrix XHat y i j → M i j = 1) :
    y ∈ Set.extremePoints ℝ (dualEquivClass XHat yTilde) ↔ M.supportGraph.Connected := by
  rw [(eq_maximalWeight_iff_forall_nonneg_imp_eq_one hM).mp hmax,
    mem_extremePoints_dualEquivClass_iff_maximalWeight_connected hy]
/-- **Nonsingularity of the maximal generalized Jacobian at any vertex.** -/
theorem isUnit_jacobianOp_maximalWeight_of_mem_extremePoints [NeZero n]
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yTilde y : DualSpace n}
    (hy : y ∈ Set.extremePoints ℝ (dualEquivClass XHat yTilde)) :
    IsUnit (jacobianOp (maximalWeight XHat y)) :=
  (isUnit_jacobianOp_iff_connected
    (entry_nonneg_of_mem_dualWeightSet (maximalWeight_mem_dualWeightSet XHat y))).mpr
    (mem_extremePoints_dualEquivClass_iff.mp hy).2
/-- At any vertex $y$ of $[\tilde{y}]$ ($n \ge 1$), `dualJacobianSet XHat y` contains a unit. -/
theorem exists_mem_dualJacobianSet_isUnit_of_mem_extremePoints [NeZero n]
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yTilde y : DualSpace n}
    (hy : y ∈ Set.extremePoints ℝ (dualEquivClass XHat yTilde)) :
    ∃ V ∈ dualJacobianSet XHat y, IsUnit V :=
  ⟨_, mem_dualJacobianSet_iff.mpr ⟨_, maximalWeight_mem_dualWeightSet XHat y, rfl⟩,
    isUnit_jacobianOp_maximalWeight_of_mem_extremePoints hy⟩
/-- At any vertex $y$ of $[\tilde{y}]$ ($n \ge 1$), Clarke's Jacobian contains a unit. -/
theorem exists_mem_clarkeJacobian_isUnit_of_mem_extremePoints [NeZero n]
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yTilde y : DualSpace n}
    (hy : y ∈ Set.extremePoints ℝ (dualEquivClass XHat yTilde)) :
    ∃ V ∈ VariationalAnalysis.clarkeJacobian (dualResidual XHat) y, IsUnit V :=
  ⟨_, jacobianOp_maximalWeight_mem_clarkeJacobian XHat y,
    isUnit_jacobianOp_maximalWeight_of_mem_extremePoints hy⟩
private instance subsingleton_dualSpace_zero : Subsingleton (DualSpace 0) :=
  ⟨fun a b ↦ by ext (j | i) <;> [exact Fin.elim0 j; exact Fin.elim0 i]⟩
/-- **Finiteness of the vertex set of any dual equivalence class.** -/
theorem finite_extremePoints_dualEquivClass (XHat : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : DualSpace n) : (Set.extremePoints ℝ (dualEquivClass XHat yTilde)).Finite := by
  classical rcases eq_or_ne n 0 with rfl | hn
  · exact Set.toFinite _
  · have : NeZero n := ⟨hn⟩
    refine Set.Finite.of_injOn (f := fun y (p : Fin n × Fin n) ↦
        decide (0 ≤ dualMatrix XHat y p.1 p.2))
      (mapsTo_univ _ _) (fun y₁ hy₁ y₂ hy₂ hdec ↦ ?_) Set.finite_univ
    have hiff (i j : Fin n) : 0 ≤ dualMatrix XHat y₁ i j ↔ 0 ≤ dualMatrix XHat y₂ i j := by
      simpa only [decide_eq_decide] using congrFun hdec (i, j)
    have hprimal := (mem_dualEquivClass_iff.mp hy₁.1).symm.trans (mem_dualEquivClass_iff.mp hy₂.1)
    have hker : jacobianOp (maximalWeight XHat y₁) (y₁ - y₂) = 0 := by
      rw [jacobianOp_maximalWeight_eq_zero_iff]; intro i j hnn₁
      have heq_p := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hprimal
      rw [primalFromDual_apply, primalFromDual_apply, ← dualMatrix_apply, ← dualMatrix_apply,
        max_eq_left hnn₁, max_eq_left ((hiff i j).mp hnn₁), dualMatrix_apply,
        dualMatrix_apply] at heq_p
      rw [dualRow_sub, dualCol_sub]; linarith
    exact sub_eq_zero.mp ((Optimization.isUnit_clm_iff_injective.mp
      (isUnit_jacobianOp_maximalWeight_of_mem_extremePoints hy₁)) (by rw [hker, map_zero]))
/-- **Finiteness of the vertex set of the dual optimal solution set.** -/
theorem finite_extremePoints_dualSolutionSet (XHat : Matrix (Fin n) (Fin n) ℝ) :
    (Set.extremePoints ℝ (dualSolutionSet XHat)).Finite :=
  let ⟨yStar, hEq⟩ := exists_dualSolutionSet_eq_dualEquivClass XHat
  hEq ▸ finite_extremePoints_dualEquivClass XHat yStar
end VerticesAndNonsingularity

/-! ### Section 2: Combinatorial Vertex-Finding Step and Existence of Vertices -/

section CombinatorialVertexFinding
/-- Row indices not reachable from row $n - 1$ in `(maximalWeight XHat y).supportGraph`. -/
noncomputable def unreachableRows {n : ℕ} [NeZero n] (XHat : Matrix (Fin n) (Fin n) ℝ)
    (y : DualSpace n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ ¬ (maximalWeight XHat y).supportGraph.Reachable
    (.inl ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) (.inl i)
/-- Column indices not reachable from row $n - 1$ in `(maximalWeight XHat y).supportGraph`. -/
noncomputable def unreachableCols {n : ℕ} [NeZero n] (XHat : Matrix (Fin n) (Fin n) ℝ)
    (y : DualSpace n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ ¬ (maximalWeight XHat y).supportGraph.Reachable
    (.inl ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) (.inr j)

section UnreachableAPI
variable {n : ℕ} [NeZero n] (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n)
theorem unreachableRows_def : unreachableRows XHat y = by
    classical
    exact Finset.univ.filter fun i ↦ ¬ (maximalWeight XHat y).supportGraph.Reachable
      (.inl ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) (.inl i) := rfl
theorem unreachableCols_def : unreachableCols XHat y = by
    classical
    exact Finset.univ.filter fun j ↦ ¬ (maximalWeight XHat y).supportGraph.Reachable
      (.inl ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) (.inr j) := rfl
@[simp, grind =] theorem mem_unreachableRows_iff {i : Fin n} : i ∈ unreachableRows XHat y ↔
    ¬ (maximalWeight XHat y).supportGraph.Reachable
      (.inl ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) (.inl i) := by
  rw [unreachableRows_def]; classical simp
@[simp, grind =] theorem mem_unreachableCols_iff {j : Fin n} : j ∈ unreachableCols XHat y ↔
    ¬ (maximalWeight XHat y).supportGraph.Reachable
      (.inl ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) (.inr j) := by
  rw [unreachableCols_def]; classical simp
theorem last_notMem_unreachableRows :
    ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ∉ unreachableRows XHat y := by
  rw [mem_unreachableRows_iff, not_not]
theorem card_unreachable_lt_two_mul :
    (unreachableRows XHat y).card + (unreachableCols XHat y).card < 2 * n := by
  have hR : (unreachableRows XHat y).card < n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ (unreachableRows XHat y), fun hEq ↦
        last_notMem_unreachableRows XHat y (by rw [hEq]; exact Finset.mem_univ _)⟩)
  have hC : (unreachableCols XHat y).card ≤ n := by
    simpa using Finset.card_le_univ (unreachableCols XHat y)
  omega
/-- `(maximalWeight XHat y).supportGraph` is connected iff both unreachable sets are empty. -/
theorem supportGraph_maximalWeight_connected_iff_unreachable_eq_empty :
    (maximalWeight XHat y).supportGraph.Connected ↔
      unreachableRows XHat y = ∅ ∧ unreachableCols XHat y = ∅ := by
  let v₀ : Fin n ⊕ Fin n := .inl ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  refine ⟨fun hconn ↦ ⟨Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
      (mem_unreachableRows_iff XHat y).mp hi (hconn v₀ (.inl i)),
    Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
      (mem_unreachableCols_iff XHat y).mp hj (hconn v₀ (.inr j))⟩, fun ⟨hR, hC⟩ ↦ ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨v₀, fun w ↦ ?_⟩
  rcases w with i | j <;> by_contra hnr <;>
    [exact Finset.notMem_empty i (hR ▸ (mem_unreachableRows_iff XHat y).mpr hnr);
     exact Finset.notMem_empty j (hC ▸ (mem_unreachableCols_iff XHat y).mpr hnr)]
theorem dualMatrix_neg_of_mem_unreachableRows_notMem_unreachableCols {i j : Fin n}
    (hi : i ∈ unreachableRows XHat y) (hj : j ∉ unreachableCols XHat y) :
    dualMatrix XHat y i j < 0 := by
  rw [mem_unreachableRows_iff] at hi; rw [mem_unreachableCols_iff, not_not] at hj; by_contra hge
  exact hi (hj.trans ((supportGraph_adj_inr_inl _ j i).mpr
    (maximalWeight_apply_of_nonneg (not_lt.mp hge) ▸ one_ne_zero)).reachable)
theorem dualMatrix_neg_of_notMem_unreachableRows_mem_unreachableCols {i j : Fin n}
    (hi : i ∉ unreachableRows XHat y) (hj : j ∈ unreachableCols XHat y) :
    dualMatrix XHat y i j < 0 := by
  rw [mem_unreachableRows_iff, not_not] at hi; rw [mem_unreachableCols_iff] at hj; by_contra hge
  exact hj (hi.trans ((supportGraph_adj_inl_inr _ i j).mpr
    (maximalWeight_apply_of_nonneg (not_lt.mp hge) ▸ one_ne_zero)).reachable)
end UnreachableAPI

section ShiftRules
private lemma primalFromDual_eq_zero_of_dualMatrix_neg {n : ℕ}
    {XHat : Matrix (Fin n) (Fin n) ℝ} {y : DualSpace n} {i j : Fin n}
    (hneg : dualMatrix XHat y i j < 0) : primalFromDual XHat y i j = 0 := by
  rw [primalFromDual_apply, ← dualMatrix_apply, max_eq_right hneg.le]
variable {n : ℕ} [NeZero n] {XHat : Matrix (Fin n) (Fin n) ℝ} {y : DualSpace n}
private lemma supportGraph_maximalWeight_le_of_shift (t : ℝ) :
    (maximalWeight XHat y).supportGraph ≤ (maximalWeight XHat
      (y + t • blockShiftVec (unreachableRows XHat y) (unreachableCols XHat y))).supportGraph := by
  have hnn_imp (i j : Fin n) (hnn : 0 ≤ dualMatrix XHat y i j) : 0 ≤ dualMatrix XHat
      (y + t • blockShiftVec (unreachableRows XHat y) (unreachableCols XHat y)) i j := by
    rw [dualMatrix_add_smul_blockShiftVec XHat y t (last_notMem_unreachableRows XHat y) i j]
    by_cases hi : i ∈ unreachableRows XHat y <;> by_cases hj : j ∈ unreachableCols XHat y
    · simp only [hi, hj, ↓reduceIte, sub_self, mul_zero, add_zero]; exact hnn
    · exact ((dualMatrix_neg_of_mem_unreachableRows_notMem_unreachableCols XHat y hi hj).not_ge
        hnn).elim
    · exact ((dualMatrix_neg_of_notMem_unreachableRows_mem_unreachableCols XHat y hi hj).not_ge
        hnn).elim
    · simp only [hi, hj, ↓reduceIte, sub_self, mul_zero, add_zero]; exact hnn
  have hentry {i j : Fin n} (h0 : maximalWeight XHat y i j ≠ 0) : maximalWeight XHat
      (y + t • blockShiftVec (unreachableRows XHat y) (unreachableCols XHat y)) i j ≠ 0 :=
    maximalWeight_apply_of_nonneg (hnn_imp i j
      (by_contra fun hlt ↦ h0 (maximalWeight_apply_of_neg (not_le.mp hlt)))) ▸ one_ne_zero
  rintro (i | j) (i' | j') hadj
  · exact (supportGraph_not_adj_inl_inl _ i i' hadj).elim
  · exact (supportGraph_adj_inl_inr _ _ _).mpr (hentry ((supportGraph_adj_inl_inr _ _ _).mp hadj))
  · exact (supportGraph_adj_inr_inl _ _ _).mpr (hentry ((supportGraph_adj_inr_inl _ _ _).mp hadj))
  · exact (supportGraph_not_adj_inr_inr _ j j' hadj).elim
private lemma unreachable_subset_of_supportGraph_le {y' : DualSpace n}
    (hle : (maximalWeight XHat y).supportGraph ≤ (maximalWeight XHat y').supportGraph) :
    unreachableRows XHat y' ⊆ unreachableRows XHat y ∧
      unreachableCols XHat y' ⊆ unreachableCols XHat y :=
  ⟨fun _ hi ↦ (mem_unreachableRows_iff XHat y).mpr fun hr ↦
      (mem_unreachableRows_iff XHat y').mp hi (hr.mono hle),
   fun _ hj ↦ (mem_unreachableCols_iff XHat y).mpr fun hr ↦
      (mem_unreachableCols_iff XHat y').mp hj (hr.mono hle)⟩
private lemma dualEquiv_of_unreachable_shift {t : ℝ}
    (hlow : ∀ i ∉ unreachableRows XHat y, ∀ j ∈ unreachableCols XHat y, dualMatrix XHat y i j ≤ t)
    (hhigh : ∀ i ∈ unreachableRows XHat y, ∀ j ∉ unreachableCols XHat y,
      t ≤ -dualMatrix XHat y i j) :
    dualEquiv XHat y (y + t • blockShiftVec (unreachableRows XHat y) (unreachableCols XHat y)) :=
  (dualEquiv_add_smul_blockShiftVec_iff (last_notMem_unreachableRows XHat y)
    (fun _ hi _ hj ↦ primalFromDual_eq_zero_of_dualMatrix_neg
      (dualMatrix_neg_of_mem_unreachableRows_notMem_unreachableCols XHat y hi hj))
    (fun _ hi _ hj ↦ primalFromDual_eq_zero_of_dualMatrix_neg
      (dualMatrix_neg_of_notMem_unreachableRows_mem_unreachableCols XHat y hi hj)) t).mpr
    ⟨hlow, hhigh⟩
/-- **First combinatorial vertex-shift rule ($R \times C^c$ branch, $t > 0$).** -/
theorem shift_unreachable_pos_rule
    (hne : (unreachableRows XHat y ×ˢ (unreachableCols XHat y)ᶜ).Nonempty) :
    let R := unreachableRows XHat y; let C := unreachableCols XHat y
    let t := -(R ×ˢ Cᶜ).sup' hne (fun p ↦ dualMatrix XHat y p.1 p.2)
    let y' := y + t • blockShiftVec R C
    0 < t ∧ dualEquiv XHat y y' ∧
      (maximalWeight XHat y).supportGraph ≤ (maximalWeight XHat y').supportGraph ∧
      (∃ p ∈ R ×ˢ Cᶜ, dualMatrix XHat y' p.1 p.2 = 0) ∧
      (unreachableRows XHat y').card + (unreachableCols XHat y').card < R.card + C.card := by
  classical dsimp only; set R := unreachableRows XHat y; set C := unreachableCols XHat y
  set t := -(R ×ˢ Cᶜ).sup' hne (fun p ↦ dualMatrix XHat y p.1 p.2)
  set y' := y + t • blockShiftVec R C
  obtain ⟨⟨iStar, jStar⟩, hp_mem, hp_sup⟩ :=
    Finset.exists_mem_eq_sup' hne (fun p ↦ dualMatrix XHat y p.1 p.2)
  have hiStar := (Finset.mem_product.mp hp_mem).1
  have hjStar := Finset.mem_compl.mp (Finset.mem_product.mp hp_mem).2
  have ht_eq : t = -dualMatrix XHat y iStar jStar := by
    change -(R ×ˢ Cᶜ).sup' hne (fun p ↦ dualMatrix XHat y p.1 p.2) = _; rw [hp_sup]
  have ht_pos : 0 < t := by
    linarith [dualMatrix_neg_of_mem_unreachableRows_notMem_unreachableCols XHat y hiStar hjStar]
  have heq := dualEquiv_of_unreachable_shift
    (fun _ hi _ hj ↦ (dualMatrix_neg_of_notMem_unreachableRows_mem_unreachableCols
      XHat y hi hj).le.trans ht_pos.le)
    (fun i hi j hj ↦ by
      have hle := Finset.le_sup' (fun p : Fin n × Fin n ↦ dualMatrix XHat y p.1 p.2)
        (show (i, j) ∈ R ×ˢ Cᶜ from Finset.mem_product.mpr ⟨hi, Finset.mem_compl.mpr hj⟩)
      change -((R ×ˢ Cᶜ).sup' hne fun p ↦ dualMatrix XHat y p.1 p.2) ≤ _; linarith)
  have hgraph_le := supportGraph_maximalWeight_le_of_shift (XHat := XHat) (y := y) t
  have hzero_star : dualMatrix XHat y' iStar jStar = 0 := by
    have hlastR : ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ∉ R :=
      last_notMem_unreachableRows XHat y
    rw [dualMatrix_add_smul_blockShiftVec XHat y t hlastR iStar jStar]
    simp only [hiStar, hjStar, ↓reduceIte, sub_zero, mul_one, ht_eq, add_neg_cancel]
  obtain ⟨hsubR, hsubC⟩ := unreachable_subset_of_supportGraph_le hgraph_le
  have hiStar_not : iStar ∉ unreachableRows XHat y' := by
    rw [mem_unreachableRows_iff, not_not]; have hj0 : jStar ∉ unreachableCols XHat y := hjStar
    rw [mem_unreachableCols_iff, not_not] at hj0
    exact (hj0.mono hgraph_le).trans ((supportGraph_adj_inr_inl _ _ _).mpr
      (maximalWeight_apply_of_nonneg hzero_star.ge ▸ one_ne_zero)).reachable
  exact ⟨ht_pos, heq, hgraph_le, ⟨(iStar, jStar), hp_mem, hzero_star⟩,
    Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsubR, fun hEq ↦ hiStar_not (hEq ▸ hiStar)⟩)) (Finset.card_le_card hsubC)⟩
/-- **Second combinatorial vertex-shift rule ($R^c \times C$ branch, $t < 0$).** -/
theorem shift_unreachable_neg_rule
    (hne : ((unreachableRows XHat y)ᶜ ×ˢ unreachableCols XHat y).Nonempty) :
    let R := unreachableRows XHat y; let C := unreachableCols XHat y
    let t := (Rᶜ ×ˢ C).sup' hne (fun p ↦ dualMatrix XHat y p.1 p.2)
    let y' := y + t • blockShiftVec R C
    t < 0 ∧ dualEquiv XHat y y' ∧
      (maximalWeight XHat y).supportGraph ≤ (maximalWeight XHat y').supportGraph ∧
      (∃ p ∈ Rᶜ ×ˢ C, dualMatrix XHat y' p.1 p.2 = 0) ∧
      (unreachableRows XHat y').card + (unreachableCols XHat y').card < R.card + C.card := by
  classical dsimp only; set R := unreachableRows XHat y; set C := unreachableCols XHat y
  set t := (Rᶜ ×ˢ C).sup' hne (fun p ↦ dualMatrix XHat y p.1 p.2)
  set y' := y + t • blockShiftVec R C
  obtain ⟨⟨iStar, jStar⟩, hp_mem, hp_sup⟩ :=
    Finset.exists_mem_eq_sup' hne (fun p ↦ dualMatrix XHat y p.1 p.2)
  have hiStar := Finset.mem_compl.mp (Finset.mem_product.mp hp_mem).1
  have hjStar := (Finset.mem_product.mp hp_mem).2
  have ht_eq : t = dualMatrix XHat y iStar jStar := by
    change (Rᶜ ×ˢ C).sup' hne (fun p ↦ dualMatrix XHat y p.1 p.2) = _; rw [hp_sup]
  have ht_neg : t < 0 := by
    linarith [dualMatrix_neg_of_notMem_unreachableRows_mem_unreachableCols XHat y hiStar hjStar]
  have heq : dualEquiv XHat y y' := dualEquiv_of_unreachable_shift
    (fun i hi j hj ↦ by
      have hmem : (i, j) ∈ Rᶜ ×ˢ C := Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hi, hj⟩
      exact Finset.le_sup' (fun p : Fin n × Fin n ↦ dualMatrix XHat y p.1 p.2) hmem)
    (fun _ hi _ hj ↦ by
      linarith [dualMatrix_neg_of_mem_unreachableRows_notMem_unreachableCols XHat y hi hj])
  have hgraph_le := supportGraph_maximalWeight_le_of_shift (XHat := XHat) (y := y) t
  have hzero_star : dualMatrix XHat y' iStar jStar = 0 := by
    have hlastR : ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ∉ R :=
      last_notMem_unreachableRows XHat y
    rw [dualMatrix_add_smul_blockShiftVec XHat y t hlastR iStar jStar]
    simp only [hiStar, hjStar, ↓reduceIte, zero_sub, mul_neg, mul_one, ht_eq, add_neg_cancel]
  obtain ⟨hsubR, hsubC⟩ := unreachable_subset_of_supportGraph_le hgraph_le
  have hjStar_not : jStar ∉ unreachableCols XHat y' := by
    rw [mem_unreachableCols_iff, not_not]; have hi0 : iStar ∉ unreachableRows XHat y := hiStar
    rw [mem_unreachableRows_iff, not_not] at hi0
    exact (hi0.mono hgraph_le).trans ((supportGraph_adj_inl_inr _ _ _).mpr
      (maximalWeight_apply_of_nonneg hzero_star.ge ▸ one_ne_zero)).reachable
  exact ⟨ht_neg, heq, hgraph_le, ⟨(iStar, jStar), hp_mem, hzero_star⟩,
    Nat.add_lt_add_of_le_of_lt (Finset.card_le_card hsubR)
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsubC, fun hEq ↦ hjStar_not (hEq ▸ hjStar)⟩))⟩
end ShiftRules

section FindVertex
variable {n : ℕ}
/-- One deterministic combinatorial block-shift step moving $y$ inside `[y]` toward a vertex. -/
noncomputable def vertexShiftStep (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n) :
    DualSpace n := by
  classical exact if hn : n = 0 then y else
    let R := @unreachableRows n ⟨hn⟩ XHat y; let C := @unreachableCols n ⟨hn⟩ XHat y
    if hRcC : (Rᶜ ×ˢ C).Nonempty then
      y + ((Rᶜ ×ˢ C).sup' hRcC fun p ↦ dualMatrix XHat y p.1 p.2) • blockShiftVec R C
    else if hRCc : (R ×ˢ Cᶜ).Nonempty then
      y + (-(R ×ˢ Cᶜ).sup' hRCc fun p ↦ dualMatrix XHat y p.1 p.2) • blockShiftVec R C
    else y
theorem vertexShiftStep_def (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n) :
    vertexShiftStep XHat y = by
      classical exact if hn : n = 0 then y else
        let R := @unreachableRows n ⟨hn⟩ XHat y; let C := @unreachableCols n ⟨hn⟩ XHat y
        if hRcC : (Rᶜ ×ˢ C).Nonempty then
          y + ((Rᶜ ×ˢ C).sup' hRcC fun p ↦ dualMatrix XHat y p.1 p.2) • blockShiftVec R C
        else if hRCc : (R ×ˢ Cᶜ).Nonempty then
          y + (-(R ×ˢ Cᶜ).sup' hRCc fun p ↦ dualMatrix XHat y p.1 p.2) • blockShiftVec R C
        else y := rfl
private lemma vertexShiftStep_eq_neZero [NeZero n] (XHat : Matrix (Fin n) (Fin n) ℝ)
    (y : DualSpace n) : vertexShiftStep XHat y = by
      classical exact
        let R := unreachableRows XHat y; let C := unreachableCols XHat y
        if hRcC : (Rᶜ ×ˢ C).Nonempty then
          y + ((Rᶜ ×ˢ C).sup' hRcC fun p ↦ dualMatrix XHat y p.1 p.2) • blockShiftVec R C
        else if hRCc : (R ×ˢ Cᶜ).Nonempty then
          y + (-(R ×ˢ Cᶜ).sup' hRCc fun p ↦ dualMatrix XHat y p.1 p.2) • blockShiftVec R C
        else y := by
  classical rw [vertexShiftStep_def, dite_eq_right (NeZero.ne n)]
private lemma vertexShiftStep_dualEquiv (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n) :
    dualEquiv XHat y (vertexShiftStep XHat y) := by
  classical by_cases hn : n = 0
  · rw [vertexShiftStep_def, dite_eq_left hn]
  · let _ : NeZero n := ⟨hn⟩; rw [vertexShiftStep_eq_neZero]
    by_cases hRcC : ((unreachableRows XHat y)ᶜ ×ˢ unreachableCols XHat y).Nonempty
    · rw [dite_eq_left hRcC]; exact (shift_unreachable_neg_rule hRcC).2.1
    · rw [dite_eq_right hRcC]
      by_cases hRCc : (unreachableRows XHat y ×ˢ (unreachableCols XHat y)ᶜ).Nonempty
      · rw [dite_eq_left hRCc]; exact (shift_unreachable_pos_rule hRCc).2.1
      · rw [dite_eq_right hRCc]
private lemma vertexShiftStep_eq_self_of_connected [NeZero n] (XHat : Matrix (Fin n) (Fin n) ℝ)
    {y : DualSpace n} (hconn : (maximalWeight XHat y).supportGraph.Connected) :
    vertexShiftStep XHat y = y := by
  classical
  obtain ⟨hR, hC⟩ := (supportGraph_maximalWeight_connected_iff_unreachable_eq_empty XHat y).mp hconn
  have hRcC : ¬ ((unreachableRows XHat y)ᶜ ×ˢ unreachableCols XHat y).Nonempty := by
    rw [hC, Finset.product_empty]; exact Finset.not_nonempty_empty
  have hRCc : ¬ (unreachableRows XHat y ×ˢ (unreachableCols XHat y)ᶜ).Nonempty := by
    rw [hR, Finset.empty_product]; exact Finset.not_nonempty_empty
  rw [vertexShiftStep_eq_neZero, dite_eq_right hRcC, dite_eq_right hRCc]
private lemma vertexShiftStep_card_lt_or_connected [NeZero n] (XHat : Matrix (Fin n) (Fin n) ℝ)
    (y : DualSpace n) : (maximalWeight XHat y).supportGraph.Connected ∨
      (unreachableRows XHat (vertexShiftStep XHat y)).card +
        (unreachableCols XHat (vertexShiftStep XHat y)).card <
        (unreachableRows XHat y).card + (unreachableCols XHat y).card := by
  classical let R := unreachableRows XHat y; let C := unreachableCols XHat y
  by_cases hRcC : (Rᶜ ×ˢ C).Nonempty
  · exact Or.inr (vertexShiftStep_eq_neZero XHat y ▸ dite_eq_left hRcC ▸
      (shift_unreachable_neg_rule hRcC).2.2.2.2)
  · by_cases hRCc : (R ×ˢ Cᶜ).Nonempty
    · right; rw [vertexShiftStep_eq_neZero, dite_eq_right hRcC, dite_eq_left hRCc]
      exact (shift_unreachable_pos_rule hRCc).2.2.2.2
    · left; rw [supportGraph_maximalWeight_connected_iff_unreachable_eq_empty]
      let ilast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
      have hilast : ilast ∈ Rᶜ := Finset.mem_compl.mpr (last_notMem_unreachableRows XHat y)
      have hC : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
        hRcC ⟨(ilast, j), Finset.mem_product.mpr ⟨hilast, hj⟩⟩
      have hCc : ilast ∈ Cᶜ := hC ▸ Finset.mem_compl.mpr (Finset.notMem_empty _)
      exact ⟨Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
        hRCc ⟨(i, ilast), Finset.mem_product.mpr ⟨hi, hCc⟩⟩, hC⟩
/-- Deterministic combinatorial algorithm computing an extreme point of `dualEquivClass XHat y`
in at most $2n$ block-shift iterations. -/
noncomputable def findEquivVertex (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n) :
    DualSpace n := (vertexShiftStep XHat)^[2 * n] y
theorem findEquivVertex_def (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n) :
    findEquivVertex XHat y = (vertexShiftStep XHat)^[2 * n] y := rfl
private lemma iterate_vertexShiftStep_dualEquiv (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n)
    (k : ℕ) : dualEquiv XHat y ((vertexShiftStep XHat)^[k] y) := by
  induction k generalizing y with
  | zero => exact dualEquiv_refl XHat y
  | succ k ih => exact Function.iterate_succ_apply (vertexShiftStep XHat) k y ▸
      dualEquiv_trans (vertexShiftStep_dualEquiv XHat y) (ih (vertexShiftStep XHat y))
private lemma iterate_vertexShiftStep_connected [NeZero n] (XHat : Matrix (Fin n) (Fin n) ℝ) :
    ∀ k (y : DualSpace n), (unreachableRows XHat y).card + (unreachableCols XHat y).card ≤ k →
      (maximalWeight XHat ((vertexShiftStep XHat)^[k] y)).supportGraph.Connected
  | 0, y, hle => (supportGraph_maximalWeight_connected_iff_unreachable_eq_empty XHat y).mpr
      ⟨Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((Nat.le_add_right _ _).trans hle)),
       Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((Nat.le_add_left _ _).trans hle))⟩
  | k + 1, y, hle => by
      rw [Function.iterate_succ_apply]
      rcases vertexShiftStep_card_lt_or_connected XHat y with hconn | hlt
      · rw [vertexShiftStep_eq_self_of_connected XHat hconn]
        obtain ⟨hR, hC⟩ :=
          (supportGraph_maximalWeight_connected_iff_unreachable_eq_empty XHat y).mp hconn
        exact iterate_vertexShiftStep_connected XHat k y (by simp [hR, hC])
      · exact iterate_vertexShiftStep_connected XHat k (vertexShiftStep XHat y)
          (Nat.le_of_lt_succ (hlt.trans_le hle))
/-- `findEquivVertex XHat y` belongs to `dualEquivClass XHat y`. -/
theorem findEquivVertex_mem_dualEquivClass (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n) :
    findEquivVertex XHat y ∈ dualEquivClass XHat y := iterate_vertexShiftStep_dualEquiv XHat y _
/-- **Combinatorial vertex-finding guarantee:** `findEquivVertex XHat y` is an extreme point of
`dualEquivClass XHat y`. -/
theorem findEquivVertex_mem_extremePoints (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n) :
    findEquivVertex XHat y ∈ Set.extremePoints ℝ (dualEquivClass XHat y) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨findEquivVertex_mem_dualEquivClass XHat y, fun _ _ _ _ _ ↦ Subsingleton.elim _ _⟩
  · have : NeZero n := ⟨hn⟩
    exact mem_extremePoints_dualEquivClass_iff.mpr ⟨findEquivVertex_mem_dualEquivClass XHat y,
      findEquivVertex_def XHat y ▸
        iterate_vertexShiftStep_connected XHat (2 * n) y (card_unreachable_lt_two_mul XHat y).le⟩
/-- Every extreme point $y$ of any equivalence class $[\tilde{y}]$ is fixed by `findEquivVertex`. -/
theorem findEquivVertex_of_mem_extremePoints {XHat : Matrix (Fin n) (Fin n) ℝ}
    {yTilde y : DualSpace n} (hy : y ∈ Set.extremePoints ℝ (dualEquivClass XHat yTilde)) :
    findEquivVertex XHat y = y := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Subsingleton.elim _ _
  · have : NeZero n := ⟨hn⟩
    exact findEquivVertex_def XHat y ▸ Function.iterate_fixed
      (vertexShiftStep_eq_self_of_connected XHat (mem_extremePoints_dualEquivClass_iff.mp hy).2) _
/-- **Existence of extreme points in every dual equivalence class.** -/
theorem nonempty_extremePoints_dualEquivClass (XHat : Matrix (Fin n) (Fin n) ℝ)
    (y : DualSpace n) : (Set.extremePoints ℝ (dualEquivClass XHat y)).Nonempty :=
  ⟨findEquivVertex XHat y, findEquivVertex_mem_extremePoints XHat y⟩
/-- **Existence of extreme points in the dual optimal solution set.** -/
theorem nonempty_extremePoints_dualSolutionSet (XHat : Matrix (Fin n) (Fin n) ℝ) :
    (Set.extremePoints ℝ (dualSolutionSet XHat)).Nonempty :=
  let ⟨yStar, hEq⟩ := exists_dualSolutionSet_eq_dualEquivClass XHat
  hEq ▸ nonempty_extremePoints_dualEquivClass XHat yStar
end FindVertex
end CombinatorialVertexFinding

/-! ### Section 3: Set-to-Set Infimum Distance and Local Proximity of Equivalence Classes -/

section SetInfDist
variable {α : Type*} [PseudoMetricSpace α]
/-- Nearest-point distance $\mathrm{dist}(S, T) = \inf_{s \in S,\, t \in T} \mathrm{dist}(s, t)$. -/
noncomputable def setInfDist (S T : Set α) : ℝ := sInf ((fun p : α × α ↦ dist p.1 p.2) '' (S ×ˢ T))
theorem setInfDist_def (S T : Set α) :
    setInfDist S T = sInf ((fun p : α × α ↦ dist p.1 p.2) '' (S ×ˢ T)) := rfl
private lemma bddBelow_image_dist_prod (S T : Set α) :
    BddBelow ((fun p : α × α ↦ dist p.1 p.2) '' (S ×ˢ T)) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg⟩
theorem setInfDist_nonneg {S T : Set α} (hS : S.Nonempty) (hT : T.Nonempty) : 0 ≤ setInfDist S T :=
  le_csInf ((hS.prod hT).image _) (by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg)
theorem setInfDist_le_dist {S T : Set α} {s t : α} (hs : s ∈ S) (ht : t ∈ T) :
    setInfDist S T ≤ dist s t := csInf_le (bddBelow_image_dist_prod S T) ⟨(s, t), ⟨hs, ht⟩, rfl⟩
theorem le_setInfDist {S T : Set α} {r : ℝ} (hS : S.Nonempty) (hT : T.Nonempty) :
    r ≤ setInfDist S T ↔ ∀ s ∈ S, ∀ t ∈ T, r ≤ dist s t := by
  rw [setInfDist_def, le_csInf_iff (bddBelow_image_dist_prod S T) ((hS.prod hT).image _)]
  simp only [mem_image, mem_prod, Prod.exists]
  exact ⟨fun h s hs t ht ↦ h (dist s t) ⟨s, t, ⟨hs, ht⟩, rfl⟩,
    fun h _ ⟨s, t, ⟨hs, ht⟩, hrfl⟩ ↦ hrfl ▸ h s hs t ht⟩
theorem setInfDist_lt_iff {S T : Set α} {r : ℝ} (hS : S.Nonempty) (hT : T.Nonempty) :
    setInfDist S T < r ↔ ∃ s ∈ S, ∃ t ∈ T, dist s t < r := by
  simp only [← not_le, le_setInfDist hS hT, not_forall, exists_prop]
theorem setInfDist_le_infDist {S T : Set α} {s : α} (hs : s ∈ S) (hT : T.Nonempty) :
    setInfDist S T ≤ Metric.infDist s T :=
  (Metric.le_infDist hT).mpr fun _ ht ↦ setInfDist_le_dist hs ht
theorem setInfDist_comm (S T : Set α) : setInfDist S T = setInfDist T S := by
  rw [setInfDist_def, setInfDist_def]; congr 1; ext d; simp only [mem_image, mem_prod, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨b, a, ⟨hb, ha⟩, dist_comm b a ▸ h⟩,
    fun ⟨b, a, ⟨hb, ha⟩, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, dist_comm a b ▸ h⟩⟩
end SetInfDist

section LocalProximity
variable {n : ℕ}
private lemma inner_constraintOp_single (p : Fin n × Fin n) (w : DualSpace n) :
    ⟪(constraintOp n) (EuclideanSpace.single p 1), w⟫ = ((constraintOp n).adjoint w) p := by
  rw [← ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_left, conj_trivial,
    one_mul]
private lemma abs_dualMatrix_sub_le_two_norm (XHat : Matrix (Fin n) (Fin n) ℝ)
    (y z : DualSpace n) (i j : Fin n) :
    |dualMatrix XHat y i j - dualMatrix XHat z i j| ≤ 2 * ‖y - z‖ := by
  have hcol : |dualCol (y - z) j| ≤ ‖y - z‖ :=
    dualCol_def (y - z) j ▸ Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (y - z) (.inl j)
  have hrow : |dualRow (y - z) i| ≤ ‖y - z‖ := by
    rw [dualRow_def]; split_ifs with h <;>
      [exact Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (y - z) (.inr ⟨i.1, h⟩);
       exact (abs_zero (α := ℝ)).trans_le (norm_nonneg _)]
  rw [show dualMatrix XHat y i j - dualMatrix XHat z i j = dualRow (y - z) i + dualCol (y - z) j by
    rw [dualMatrix_apply, dualMatrix_apply, dualRow_sub, dualCol_sub]; ring]
  linarith [abs_add_le (dualRow (y - z) i) (dualCol (y - z) j)]
private lemma exists_uniform_pos_persistence (XHat : Matrix (Fin n) (Fin n) ℝ) :
    ∃ ε₀ > 0, ∀ zStar ∈ dualSolutionSet XHat, ∀ y : DualSpace n, ‖y - zStar‖ < ε₀ →
      ∀ i j : Fin n, 0 < nearestDoublyStochastic XHat i j → 0 < primalFromDual XHat y i j := by
  classical
  let XStar := nearestDoublyStochastic XHat
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ 0 < XStar p.1 p.2
  by_cases hS : S.Nonempty
  · let m : ℝ := S.inf' hS fun p ↦ XStar p.1 p.2
    have hm : 0 < m := (Finset.lt_inf'_iff hS).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
    refine ⟨m / 2, half_pos hm, fun zStar hzStar y hy i j hpos ↦ ?_⟩
    have hz_eq := primalFromDual_eq_nearestDoublyStochastic_of_dualResidual_eq_zero
      (mem_dualSolutionSet_iff.mp hzStar)
    have hdm_z : dualMatrix XHat zStar i j = XStar i j :=
      (mem_dualEquivClass_iff_dualMatrix XHat zStar zStar).mp
        (self_mem_dualEquivClass XHat zStar) |>.1 i j (hz_eq.symm ▸ hpos) |>.trans
          (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hz_eq)
    have hm_le : m ≤ XStar i j := Finset.inf'_le (fun p : Fin n × Fin n ↦ XStar p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hpos⟩)
    have habs := hdm_z ▸ abs_dualMatrix_sub_le_two_norm XHat y zStar i j
    rw [primalFromDual_apply, ← dualMatrix_apply]
    exact lt_max_of_lt_left (by linarith [(abs_le.mp habs).1])
  · exact ⟨1, zero_lt_one, fun _ _ _ _ i j hpos ↦
      False.elim (hS ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩)⟩
private lemma exists_mem_extremePoints_norm_sub_le [NeZero n]
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yTilde yStar₀ : DualSpace n}
    (hyTilde_conn : (maximalWeight XHat yTilde).supportGraph.Connected) :
    ∀ m : ℕ, ∀ z ∈ dualEquivClass XHat yStar₀,
      (unreachableRows XHat z).card + (unreachableCols XHat z).card ≤ m →
      ∀ B : ℝ, 0 ≤ B → ‖yTilde - z‖ ≤ B →
      ∃ zExt ∈ Set.extremePoints ℝ (dualEquivClass XHat yStar₀),
        ‖yTilde - zExt‖ ≤ (1 + 4 * (n : ℝ)) ^ m * B
  | 0, z, hz, hm, B, _, hB => ⟨z, mem_extremePoints_dualEquivClass_iff.mpr ⟨hz,
      (supportGraph_maximalWeight_connected_iff_unreachable_eq_empty XHat z).mpr
        ⟨Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((Nat.le_add_right _ _).trans hm)),
         Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((Nat.le_add_left _ _).trans hm))⟩⟩,
      by simpa using hB⟩
  | m + 1, z, hz, hm, B, hB_nn, hB => by
      classical set R := unreachableRows XHat z; set C := unreachableCols XHat z
      by_cases hcard0 : R.card + C.card = 0
      · obtain ⟨zExt, hzExt, hb⟩ :=
          exists_mem_extremePoints_norm_sub_le hyTilde_conn 0 z hz hcard0.le B hB_nn hB
        have h1 : (1 : ℝ) ≤ (1 + 4 * (n : ℝ)) ^ (m + 1) :=
          one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 4 * (n : ℝ) by positivity])
        exact ⟨zExt, hzExt, (by simpa using hb : ‖yTilde - zExt‖ ≤ B).trans
          (by simpa using mul_le_mul_of_nonneg_right h1 hB_nn)⟩
      · have hlt2n : R.card + C.card < 2 * n := card_unreachable_lt_two_mul XHat z
        have hnot_both : ¬ ((∀ i ∈ R, ∀ j ∉ C, maximalWeight XHat yTilde i j = 0) ∧
            (∀ i ∉ R, ∀ j ∈ C, maximalWeight XHat yTilde i j = 0)) := fun hboth ↦
          (supportGraph_connected_iff_no_block_partition (maximalWeight XHat yTilde)
            (by have := NeZero.pos n; omega)).mp hyTilde_conn
            ⟨R, C, Nat.pos_of_ne_zero hcard0, by omega, hboth.1, hboth.2⟩
        have hw_norm : ‖blockShiftVec R C‖ ≤ 2 * (n : ℝ) := (norm_blockShiftVec_le R C).trans <| by
          have h1 : (R.card : ℝ) + C.card ≤ 2 * (n : ℝ) := by exact_mod_cast hlt2n.le
          have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
          exact (Real.sqrt_le_sqrt (by nlinarith : (R.card : ℝ) + C.card ≤ (2 * (n : ℝ)) ^ 2))
            |>.trans_eq (Real.sqrt_sq (by positivity))
        have hdm_low {i₀ j₀ : Fin n} (hnz : maximalWeight XHat yTilde i₀ j₀ ≠ 0) :
            -2 * B ≤ dualMatrix XHat z i₀ j₀ := by
          have := by_contra fun hlt ↦ hnz (maximalWeight_apply_of_neg (not_le.mp hlt))
          linarith [(abs_le.mp (abs_dualMatrix_sub_le_two_norm XHat yTilde z i₀ j₀)).2, hB]
        have hstep_common (t : ℝ) (ht_abs : |t| ≤ 2 * B)
            (heq_z : dualEquiv XHat z (z + t • blockShiftVec R C))
            (hcard_lt : (unreachableRows XHat (z + t • blockShiftVec R C)).card +
              (unreachableCols XHat (z + t • blockShiftVec R C)).card < R.card + C.card) :
            ∃ zExt ∈ Set.extremePoints ℝ (dualEquivClass XHat yStar₀),
              ‖yTilde - zExt‖ ≤ (1 + 4 * (n : ℝ)) ^ (m + 1) * B := by
          set z' := z + t • blockShiftVec R C
          have hnorm_z' : ‖yTilde - z'‖ ≤ (1 + 4 * (n : ℝ)) * B := by
            calc ‖yTilde - z'‖ = ‖(yTilde - z) - t • blockShiftVec R C‖ := by
                  dsimp only [z']; congr 1; abel
              _ ≤ ‖yTilde - z‖ + ‖t • blockShiftVec R C‖ := norm_sub_le _ _
              _ = ‖yTilde - z‖ + |t| * ‖blockShiftVec R C‖ := by rw [norm_smul, Real.norm_eq_abs]
              _ ≤ B + (2 * B) * (2 * (n : ℝ)) :=
                  add_le_add hB (mul_le_mul ht_abs hw_norm (norm_nonneg _) (by positivity))
              _ = (1 + 4 * (n : ℝ)) * B := by ring
          obtain ⟨zExt, hzExt, hbound⟩ := exists_mem_extremePoints_norm_sub_le hyTilde_conn m z'
            (dualEquiv_trans hz heq_z) (Nat.le_of_lt_succ (hcard_lt.trans_le hm))
            ((1 + 4 * (n : ℝ)) * B) (by positivity) hnorm_z'
          exact ⟨zExt, hzExt, hbound.trans_eq (by rw [pow_succ]; ring)⟩
        rw [not_and_or] at hnot_both; rcases hnot_both with hRC | hcR <;> push Not at *
        · obtain ⟨i₀, hi₀, j₀, hj₀, hnz⟩ := hRC
          have hmem : (i₀, j₀) ∈ R ×ˢ Cᶜ := Finset.mem_product.mpr ⟨hi₀, Finset.mem_compl.mpr hj₀⟩
          obtain ⟨ht_pos, heq_z, _, _, hcard_lt⟩ := shift_unreachable_pos_rule ⟨(i₀, j₀), hmem⟩
          have hle_sup := Finset.le_sup' (fun p : Fin n × Fin n ↦ dualMatrix XHat z p.1 p.2) hmem
          exact hstep_common _ (by rw [abs_of_pos ht_pos]; linarith [hdm_low hnz]) heq_z hcard_lt
        · obtain ⟨i₀, hi₀, j₀, hj₀, hnz⟩ := hcR
          have hmem : (i₀, j₀) ∈ Rᶜ ×ˢ C := Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hi₀, hj₀⟩
          obtain ⟨ht_neg, heq_z, _, _, hcard_lt⟩ := shift_unreachable_neg_rule ⟨(i₀, j₀), hmem⟩
          have hle_sup := Finset.le_sup' (fun p : Fin n × Fin n ↦ dualMatrix XHat z p.1 p.2) hmem
          exact hstep_common _ (by rw [abs_of_neg ht_neg]; linarith [hdm_low hnz]) heq_z hcard_lt
/-- **Local Lipschitz proximity of equivalence classes and vertex sets near $[y^*]$.** -/
theorem exists_pos_infDist_dualEquivClass_and_extremePoints_le (XHat : Matrix (Fin n) (Fin n) ℝ) :
    ∃ ε₀ > 0, ∃ κ > 0, ∀ y : DualSpace n, Metric.infDist y (dualSolutionSet XHat) < ε₀ →
      (∀ yTilde ∈ dualEquivClass XHat y, Metric.infDist yTilde (dualSolutionSet XHat) ≤
        κ * Metric.infDist y (dualSolutionSet XHat)) ∧
      (∀ yTilde ∈ Set.extremePoints ℝ (dualEquivClass XHat y),
        Metric.infDist yTilde (Set.extremePoints ℝ (dualSolutionSet XHat)) ≤
          κ * Metric.infDist y (dualSolutionSet XHat)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun y _ ↦ ⟨fun yTilde _ ↦ ?_, fun yTilde _ ↦ ?_⟩⟩
    · obtain ⟨z, hz⟩ := nonempty_dualSolutionSet XHat
      have h0 : Metric.infDist yTilde (dualSolutionSet XHat) ≤ 0 :=
        (Metric.infDist_le_dist_of_mem hz).trans_eq (by rw [Subsingleton.elim yTilde z, dist_self])
      linarith [Metric.infDist_nonneg (x := y) (s := dualSolutionSet XHat)]
    · obtain ⟨z, hz⟩ := nonempty_extremePoints_dualSolutionSet XHat
      have h0 : Metric.infDist yTilde (Set.extremePoints ℝ (dualSolutionSet XHat)) ≤ 0 :=
        (Metric.infDist_le_dist_of_mem hz).trans_eq (by rw [Subsingleton.elim yTilde z, dist_self])
      linarith [Metric.infDist_nonneg (x := y) (s := dualSolutionSet XHat)]
  · have : NeZero n := ⟨hn⟩
    obtain ⟨yStar₀, hXStar₀, hF₀⟩ := exists_dualResidual_eq_zero XHat
    have hSolEq := dualSolutionSet_eq_dualEquivClass_of_dualResidual_eq_zero hF₀
    obtain ⟨ε₀, hε₀, hpersist⟩ := exists_uniform_pos_persistence XHat
    let a := equivHalfspaceNormal XHat yStar₀; let b := equivHalfspaceRhs XHat yStar₀
    have hPolyEq := dualEquivClass_eq_halfspaceInter XHat yStar₀
    have hPolyNe : ({z | ∀ idx, ⟪a idx, z⟫ ≤ b idx}).Nonempty :=
      hPolyEq ▸ nonempty_dualEquivClass XHat yStar₀
    obtain ⟨cH, hcH_pos, hHoffman⟩ := TauCeti.exists_hoffman_bound a b hPolyNe
    let Nidx : ℝ := Fintype.card (equivHalfspaceIdx n)
    let c₁ : ℝ := 1 + 2 * cH * Real.sqrt Nidx; have hc₁_pos : 0 < c₁ := by positivity
    let κ : ℝ := (1 + 4 * (n : ℝ)) ^ (2 * n) * c₁
    have hc₁_le_κ : c₁ ≤ κ := by
      have h1 : (1 : ℝ) ≤ (1 + 4 * (n : ℝ)) ^ (2 * n) :=
        one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 4 * (n : ℝ) by positivity])
      simpa using mul_le_mul_of_nonneg_right h1 hc₁_pos.le
    refine ⟨ε₀, hε₀, κ, by positivity, fun y hy_lt ↦ ?_⟩
    set δ := Metric.infDist y (dualSolutionSet XHat)
    obtain ⟨zStar, hzStar, hdist_zStar⟩ :=
      (isCompact_dualSolutionSet XHat).exists_infDist_eq_dist (nonempty_dualSolutionSet XHat) y
    have hnorm_yz : ‖y - zStar‖ = δ := by rw [← dist_eq_norm, ← hdist_zStar]
    have hpart1 : ∀ yTilde ∈ dualEquivClass XHat y,
        Metric.infDist yTilde (dualSolutionSet XHat) ≤ c₁ * δ := fun yTilde hyTilde ↦ by
      let d := yTilde - y; let y' := zStar + d
      have hzStar_poly : ∀ idx, ⟪a idx, zStar⟫ ≤ b idx := by
        have hz_mem : zStar ∈ dualEquivClass XHat yStar₀ := hSolEq ▸ hzStar; rwa [hPolyEq] at hz_mem
      have hd_zero {i j : Fin n} (hpy : 0 < primalFromDual XHat y i j) :
          ((constraintOp n).adjoint d) (i, j) = 0 := by
        have h1 := (mem_dualEquivClass_iff_dualMatrix XHat y yTilde).mp hyTilde |>.1 i j hpy
        have h2 := (mem_dualEquivClass_iff_dualMatrix XHat y y).mp
          (self_mem_dualEquivClass XHat y) |>.1 i j hpy
        rw [constraintOp_adjoint_apply]; dsimp only [d]
        rw [dualMatrix_apply] at h1 h2; rw [dualRow_sub, dualCol_sub]; linarith
      have hviol (idx : equivHalfspaceIdx n) : (max 0 (⟪a idx, y'⟫ - b idx)) ^ 2 ≤ (2 * δ) ^ 2 := by
        have h2δ : 0 ≤ 2 * δ := mul_nonneg zero_le_two Metric.infDist_nonneg
        refine sq_le_sq.mpr ?_; rw [abs_of_nonneg (le_max_left 0 _), abs_of_nonneg h2δ]
        refine max_le h2δ ?_; rcases idx with ⟨i, j⟩ | ⟨i, j⟩
        · by_cases hp : 0 < posPartVec (toVec XHat + (constraintOp n).adjoint yStar₀) (i, j)
          · have hpy := hpersist zStar hzStar y (hnorm_yz.trans_lt hy_lt) i j (by
              rwa [← hXStar₀, ← toVec_apply (primalFromDual XHat yStar₀) (i, j),
                toVec_primalFromDual])
            have had : ⟪a (.inl (i, j)), d⟫ = 0 := by
              dsimp only [a]; rw [equivHalfspaceNormal_inl_of_pos XHat yStar₀ (i, j) hp,
                inner_neg_left, inner_constraintOp_single, hd_zero hpy, neg_zero]
            linarith [show ⟪a (.inl (i, j)), y'⟫ = ⟪a (.inl (i, j)), zStar⟫ by
              dsimp only [y']; rw [inner_add_right, had, add_zero], hzStar_poly (.inl (i, j))]
          · dsimp only [a, b]; rw [equivHalfspaceNormal_inl_of_not_pos XHat yStar₀ (i, j) hp,
              equivHalfspaceRhs_inl_of_not_pos XHat yStar₀ (i, j) hp, inner_zero_left, sub_zero]
            exact h2δ
        · by_cases hpy : 0 < primalFromDual XHat y i j
          · have had : ⟪a (.inr (i, j)), d⟫ = 0 := by
              dsimp only [a]; rw [equivHalfspaceNormal_inr, inner_constraintOp_single, hd_zero hpy]
            linarith [show ⟪a (.inr (i, j)), y'⟫ = ⟪a (.inr (i, j)), zStar⟫ by
              dsimp only [y']; rw [inner_add_right, had, add_zero], hzStar_poly (.inr (i, j))]
          · dsimp only [a, b]; rw [equivHalfspaceNormal_inr, equivHalfspaceRhs_inr]
            have hyTilde_le := (mem_dualEquivClass_iff_dualMatrix XHat y yTilde).mp hyTilde |>.2 i j
              (le_antisymm (not_lt.mp hpy) (primalFromDual_nonneg XHat y i j))
            rw [show ⟪(constraintOp n) (EuclideanSpace.single (i, j) 1), y'⟫ -
                (posPartVec (toVec XHat + (constraintOp n).adjoint yStar₀) - toVec XHat) (i, j) =
                dualMatrix XHat y' i j -
                  posPartVec (toVec XHat + (constraintOp n).adjoint yStar₀) (i, j) by
              rw [inner_constraintOp_single, PiLp.sub_apply, toVec_apply, dualMatrix_apply,
                constraintOp_adjoint_apply]; ring]
            have hdiff : ‖y' - yTilde‖ = δ := by
              rw [show y' - yTilde = -(y - zStar) by dsimp only [y', d]; abel, norm_neg, hnorm_yz]
            have habs := hdiff ▸ abs_dualMatrix_sub_le_two_norm XHat y' yTilde i j
            linarith [(abs_le.mp habs).2,
              posPartVec_nonneg (toVec XHat + (constraintOp n).adjoint yStar₀) (i, j)]
      have hpProj_sol : GameTheory.hilbertProjection {z | ∀ idx, ⟪a idx, z⟫ ≤ b idx} hPolyNe
          (TauCeti.isConvexPolyhedron_halfspaceInter a b).isClosed.isComplete
          (TauCeti.isConvexPolyhedron_halfspaceInter a b).convex y' ∈ dualSolutionSet XHat := by
        rw [hSolEq, hPolyEq]; exact GameTheory.hilbertProjection_mem _ hPolyNe _ _ y'
      have hsqrt_le : Real.sqrt (∑ idx : equivHalfspaceIdx n, (max 0 (⟪a idx, y'⟫ - b idx)) ^ 2) ≤
          Real.sqrt Nidx * (2 * δ) :=
        (Real.sqrt_le_sqrt (Finset.sum_le_sum fun idx _ ↦ hviol idx)).trans_eq <| by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nidx]
          rw [Real.sqrt_mul (by positivity),
            Real.sqrt_sq (mul_nonneg zero_le_two Metric.infDist_nonneg)]
      have hinf_y' : Metric.infDist y' (dualSolutionSet XHat) ≤ cH * (Real.sqrt Nidx * (2 * δ)) :=
        (Metric.infDist_le_dist_of_mem hpProj_sol).trans <| dist_eq_norm y' _ ▸
          (hHoffman y').trans (mul_le_mul_of_nonneg_left hsqrt_le hcH_pos.le)
      have hdist_yy' : dist yTilde y' = δ := by
        rw [dist_eq_norm, show yTilde - y' = y - zStar by dsimp only [y', d]; abel, hnorm_yz]
      exact Metric.infDist_le_infDist_add_dist.trans
        ((add_le_add hinf_y' hdist_yy'.le).trans_eq (by dsimp only [c₁]; ring))
    refine ⟨fun yTilde hyTilde ↦ (hpart1 yTilde hyTilde).trans
        (mul_le_mul_of_nonneg_right hc₁_le_κ Metric.infDist_nonneg), fun yTilde hyTilde_ext ↦ ?_⟩
    obtain ⟨z₀, hz₀_sol, hdist_z₀⟩ := (isCompact_dualSolutionSet XHat).exists_infDist_eq_dist
      (nonempty_dualSolutionSet XHat) yTilde
    obtain ⟨zExt, hzExt, hnorm_ext⟩ := exists_mem_extremePoints_norm_sub_le
      (mem_extremePoints_dualEquivClass_iff.mp hyTilde_ext).2 (2 * n) z₀ (hSolEq ▸ hz₀_sol)
      (card_unreachable_lt_two_mul XHat z₀).le (c₁ * δ)
      (mul_nonneg hc₁_pos.le Metric.infDist_nonneg)
      (by rw [← dist_eq_norm, ← hdist_z₀]; exact hpart1 yTilde hyTilde_ext.1)
    exact (Metric.infDist_le_dist_of_mem (hSolEq.symm ▸ hzExt)).trans
      ((dist_eq_norm yTilde zExt).trans_le (hnorm_ext.trans_eq (by dsimp only [κ]; ring)))
/-- Strict-inequality $\varepsilon$-form of local proximity around $F(y^*) = 0$. -/
theorem exists_pos_lt_infDist_dualEquivClass_and_extremePoints
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yStar : DualSpace n} (hF : dualResidual XHat yStar = 0) :
    ∃ ε₀ > 0, ∃ κ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ y : DualSpace n,
      Metric.infDist y (dualEquivClass XHat yStar) < ε →
        (∀ yTilde ∈ dualEquivClass XHat y,
          Metric.infDist yTilde (dualEquivClass XHat yStar) < κ * ε) ∧
        (∀ yTilde ∈ Set.extremePoints ℝ (dualEquivClass XHat y),
          Metric.infDist yTilde (Set.extremePoints ℝ (dualEquivClass XHat yStar)) < κ * ε) := by
  obtain ⟨ε₀, hε₀, κ, hκ, hle⟩ := exists_pos_infDist_dualEquivClass_and_extremePoints_le XHat
  refine ⟨ε₀, hε₀, κ, hκ, fun ε ⟨_, hε_lt⟩ y hy ↦ ?_⟩
  rw [← dualSolutionSet_eq_dualEquivClass_of_dualResidual_eq_zero hF] at hy ⊢
  obtain ⟨h1, h2⟩ := hle y (hy.trans hε_lt)
  exact ⟨fun yTilde hm ↦ (h1 yTilde hm).trans_lt (mul_lt_mul_of_pos_left hy hκ),
    fun yTilde hm ↦ (h2 yTilde hm).trans_lt (mul_lt_mul_of_pos_left hy hκ)⟩
/-- Set-to-set distance form of local proximity when $\mathrm{dist}([y], [y^*]) < \varepsilon$. -/
theorem exists_pos_lt_infDist_of_setInfDist_dualEquivClass_lt
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yStar : DualSpace n} (hF : dualResidual XHat yStar = 0) :
    ∃ ε₀ > 0, ∃ κ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ y : DualSpace n,
      setInfDist (dualEquivClass XHat y) (dualEquivClass XHat yStar) < ε →
        (∀ yTilde ∈ dualEquivClass XHat y,
          Metric.infDist yTilde (dualEquivClass XHat yStar) < κ * ε) ∧
        (∀ yTilde ∈ Set.extremePoints ℝ (dualEquivClass XHat y),
          Metric.infDist yTilde (Set.extremePoints ℝ (dualEquivClass XHat yStar)) < κ * ε) := by
  obtain ⟨ε₀, hε₀, κ, hκ, hprox⟩ := exists_pos_lt_infDist_dualEquivClass_and_extremePoints hF
  refine ⟨ε₀, hε₀, κ, hκ, fun ε hε y hset ↦ ?_⟩
  obtain ⟨y', hy'_mem, z', hz'_mem, hdist⟩ := (setInfDist_lt_iff (nonempty_dualEquivClass XHat y)
    (nonempty_dualEquivClass XHat yStar)).mp hset
  exact dualEquivClass_eq_iff.mpr hy'_mem ▸
    hprox ε hε y' ((Metric.infDist_le_dist_of_mem hz'_mem).trans_lt hdist)
end LocalProximity

/-! ### Section 4: Modified Semismooth Newton Algorithm and Q-Quadratic Convergence -/

section ModifiedNewtonAlgorithm
variable {n : ℕ}
/-- One step of the modified semismooth Newton method: select a vertex $\tilde{y}$ of $[y]$, then
take an undamped Newton step using `jacobianOp (maximalWeight XHat (selectVertex y))`. -/
noncomputable def modifiedNewtonStep (XHat : Matrix (Fin n) (Fin n) ℝ)
    (selectVertex : DualSpace n → DualSpace n) (y : DualSpace n) : DualSpace n :=
  Optimization.semismoothNewtonStep (dualResidual XHat)
    (fun z ↦ jacobianOp (maximalWeight XHat z)) (selectVertex y)
theorem modifiedNewtonStep_def (XHat : Matrix (Fin n) (Fin n) ℝ)
    (selectVertex : DualSpace n → DualSpace n) (y : DualSpace n) :
    modifiedNewtonStep XHat selectVertex y = selectVertex y -
      (Ring.inverse (jacobianOp (maximalWeight XHat (selectVertex y))))
        (dualResidual XHat (selectVertex y)) := by
  rw [modifiedNewtonStep, Optimization.semismoothNewtonStep_def]
/-- Iterate sequence $y^k$ generated by `modifiedNewtonStep XHat selectVertex` from $y_0$. -/
noncomputable def modifiedNewtonIter (XHat : Matrix (Fin n) (Fin n) ℝ)
    (selectVertex : DualSpace n → DualSpace n) (y₀ : DualSpace n) : ℕ → DualSpace n
  | 0 => y₀
  | k + 1 => modifiedNewtonStep XHat selectVertex (modifiedNewtonIter XHat selectVertex y₀ k)
theorem modifiedNewtonIter_def (XHat : Matrix (Fin n) (Fin n) ℝ)
    (selectVertex : DualSpace n → DualSpace n) (y₀ : DualSpace n) (k : ℕ) :
    modifiedNewtonIter XHat selectVertex y₀ k = match k with
      | 0 => y₀
      | k + 1 =>
        modifiedNewtonStep XHat selectVertex (modifiedNewtonIter XHat selectVertex y₀ k) := by
  cases k <;> rfl
@[simp, grind =] theorem modifiedNewtonIter_zero (XHat : Matrix (Fin n) (Fin n) ℝ)
    (selectVertex : DualSpace n → DualSpace n) (y₀ : DualSpace n) :
    modifiedNewtonIter XHat selectVertex y₀ 0 = y₀ := rfl
@[simp, grind =] theorem modifiedNewtonIter_succ (XHat : Matrix (Fin n) (Fin n) ℝ)
    (selectVertex : DualSpace n → DualSpace n) (y₀ : DualSpace n) (k : ℕ) :
    modifiedNewtonIter XHat selectVertex y₀ (k + 1) =
      modifiedNewtonStep XHat selectVertex (modifiedNewtonIter XHat selectVertex y₀ k) := rfl
/-- **Exact local piecewise-linearization around any dual point:** for every $z^*$, there exists
$\rho > 0$ such that $F(z) - F(z^*) - \mathcal{V}(\bar{M}(z))(z - z^*) = 0$ on $B(z^*, \rho)$. -/
theorem exists_ball_dualResidual_sub_jacobianOp_maximalWeight_eq_zero
    (XHat : Matrix (Fin n) (Fin n) ℝ) (zStar : DualSpace n) :
    ∃ ρ > 0, ∀ z ∈ Metric.ball zStar ρ,
      dualResidual XHat z - dualResidual XHat zStar -
        jacobianOp (maximalWeight XHat z) (z - zStar) = 0 := by
  classical
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ dualMatrix XHat zStar p.1 p.2 ≠ 0
  have hρ_ex : ∃ ρ > 0, ∀ z ∈ Metric.ball zStar ρ, ∀ i j : Fin n, dualMatrix XHat zStar i j ≠ 0 →
      |dualMatrix XHat z i j - dualMatrix XHat zStar i j| < |dualMatrix XHat zStar i j| := by
    by_cases hS : S.Nonempty
    · let m : ℝ := S.inf' hS fun p ↦ |dualMatrix XHat zStar p.1 p.2|
      refine ⟨m / 2, half_pos ((Finset.lt_inf'_iff hS).mpr fun p hp ↦
        abs_pos.mpr (Finset.mem_filter.mp hp).2), fun z hz i j hnz ↦ ?_⟩
      have hmem : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hnz⟩
      have hm_le := Finset.inf'_le (fun p : Fin n × Fin n ↦ |dualMatrix XHat zStar p.1 p.2|) hmem
      have hz_norm : ‖z - zStar‖ < m / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact (abs_dualMatrix_sub_le_two_norm XHat z zStar i j).trans_lt (by linarith)
    · exact ⟨1, zero_lt_one, fun _ _ i j hnz ↦
        False.elim (hS ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hnz⟩⟩)⟩
  obtain ⟨ρ, hρ_pos, hρ⟩ := hρ_ex; refine ⟨ρ, hρ_pos, fun z hz ↦ ?_⟩
  have hpos_diff : posPartVec (toVec XHat + (constraintOp n).adjoint z) -
      posPartVec (toVec XHat + (constraintOp n).adjoint zStar) =
      Optimization.diagCLM (toVec (maximalWeight XHat z))
        ((constraintOp n).adjoint (z - zStar)) := by
    ext ⟨i, j⟩
    have hu (w : DualSpace n) :
        (toVec XHat + (constraintOp n).adjoint w) (i, j) = dualMatrix XHat w i j := by
      rw [← toVec_dualMatrix, toVec_apply]
    simp only [PiLp.sub_apply, posPartVec_apply, Optimization.diagCLM_apply, toVec_apply, hu]
    rw [show ((constraintOp n).adjoint (z - zStar)) (i, j) =
        dualMatrix XHat z i j - dualMatrix XHat zStar i j by
      rw [constraintOp_adjoint_apply, dualMatrix_apply, dualMatrix_apply, dualRow_sub, dualCol_sub]
      ring]
    rcases lt_trichotomy (dualMatrix XHat zStar i j) 0 with hneg | hzero | hpos
    · have hz_neg : dualMatrix XHat z i j < 0 := by
        linarith [(abs_lt.mp (abs_of_neg hneg ▸ hρ z hz i j hneg.ne)).2]
      rw [max_eq_right hz_neg.le, max_eq_right hneg.le, maximalWeight_apply_of_neg hz_neg]; ring
    · rw [hzero, max_self, sub_zero, sub_zero]
      by_cases hnn : 0 ≤ dualMatrix XHat z i j <;>
        [rw [max_eq_left hnn, maximalWeight_apply_of_nonneg hnn, one_mul];
         rw [max_eq_right (not_le.mp hnn).le, maximalWeight_apply_of_neg (not_le.mp hnn), zero_mul]]
    · have hz_pos : 0 < dualMatrix XHat z i j := by
        linarith [(abs_lt.mp (abs_of_pos hpos ▸ hρ z hz i j hpos.ne')).1]
      rw [max_eq_left hz_pos.le, max_eq_left hpos.le, maximalWeight_apply_of_nonneg hz_pos.le,
        one_mul]
  rw [dualResidual_def, dualResidual_def, jacobianOp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← hpos_diff, map_sub]; abel
private lemma exact_newton_step_of_mem_ball {XHat : Matrix (Fin n) (Fin n) ℝ}
    {zStar z : DualSpace n} {ρ : ℝ}
    (hball : ∀ w ∈ Metric.ball zStar ρ, dualResidual XHat w - dualResidual XHat zStar -
      jacobianOp (maximalWeight XHat w) (w - zStar) = 0)
    (hF : dualResidual XHat zStar = 0) (hz : z ∈ Metric.ball zStar ρ)
    (hUnit : IsUnit (jacobianOp (maximalWeight XHat z))) :
    z - (Ring.inverse (jacobianOp (maximalWeight XHat z))) (dualResidual XHat z) = zStar := by
  have hle := Optimization.norm_semismoothNewtonStep_sub_le
    (selectV := fun w ↦ jacobianOp (maximalWeight XHat w)) hF hUnit
  rw [Optimization.semismoothNewtonStep_def, hball z hz, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
private lemma exists_uniform_ball_and_delta [NeZero n] (XHat : Matrix (Fin n) (Fin n) ℝ) :
    ∃ δ > 0, ∀ y : DualSpace n, Metric.infDist y (dualSolutionSet XHat) < δ →
      ∀ yTilde ∈ Set.extremePoints ℝ (dualEquivClass XHat y),
        ∃ zStar ∈ Set.extremePoints ℝ (dualSolutionSet XHat),
          yTilde - (Ring.inverse (jacobianOp (maximalWeight XHat yTilde)))
            (dualResidual XHat yTilde) = zStar := by
  classical have hFin := finite_extremePoints_dualSolutionSet XHat
  let Ef : Finset (DualSpace n) := hFin.toFinset
  have hEf_ne : Ef.Nonempty :=
    let ⟨v, hv⟩ := nonempty_extremePoints_dualSolutionSet XHat; ⟨v, hFin.mem_toFinset.mpr hv⟩
  choose ρ hρ_pos hρ_ball using
    fun v : DualSpace n ↦ exists_ball_dualResidual_sub_jacobianOp_maximalWeight_eq_zero XHat v
  let ρMin : ℝ := Ef.inf' hEf_ne ρ
  have hρMin_pos : 0 < ρMin := (Finset.lt_inf'_iff hEf_ne).mpr fun v _ ↦ hρ_pos v
  obtain ⟨ε₀, hε₀_pos, κ, hκ_pos, hprox⟩ :=
    exists_pos_infDist_dualEquivClass_and_extremePoints_le XHat
  refine ⟨min ε₀ (ρMin / κ), lt_min hε₀_pos (div_pos hρMin_pos hκ_pos),
    fun y hy_lt yTilde hyTilde ↦ ?_⟩
  have hdist_ext : Metric.infDist yTilde (Set.extremePoints ℝ (dualSolutionSet XHat)) < ρMin :=
    ((hprox y (hy_lt.trans_le (min_le_left _ _))).2 yTilde hyTilde).trans_lt
      ((lt_div_iff₀' hκ_pos).mp (hy_lt.trans_le (min_le_right _ _)))
  obtain ⟨zStar, hzStar_ext, hdist_eq⟩ :=
    hFin.isCompact.exists_infDist_eq_dist (nonempty_extremePoints_dualSolutionSet XHat) yTilde
  have hyTilde_ball : yTilde ∈ Metric.ball zStar (ρ zStar) := Metric.mem_ball.mpr
    ((hdist_eq.symm.trans_lt hdist_ext).trans_le
      (Finset.inf'_le ρ (hFin.mem_toFinset.mpr hzStar_ext)))
  exact ⟨zStar, hzStar_ext, exact_newton_step_of_mem_ball (hρ_ball zStar)
    (mem_dualSolutionSet_iff.mp hzStar_ext.1) hyTilde_ball
    (isUnit_jacobianOp_maximalWeight_of_mem_extremePoints hyTilde)⟩
/-- **Local Q-quadratic distance convergence, single-step exactness, and no-cycling of the modified
semismooth Newton method under arbitrary vertex choices.** -/
theorem exists_modifiedNewton_infDist_qQuadratic [NeZero n] (XHat : Matrix (Fin n) (Fin n) ℝ) :
    ∃ δ > 0, ∃ β > 0, ∃ M > 0,
      (∀ z : DualSpace n, IsUnit (jacobianOp (maximalWeight XHat z)) →
        ‖Ring.inverse (jacobianOp (maximalWeight XHat z))‖ ≤ β) ∧
      ∀ y : ℕ → DualSpace n, Metric.infDist (y 0) (dualSolutionSet XHat) < δ →
        (∀ k, ∃ yTilde ∈ Set.extremePoints ℝ (dualEquivClass XHat (y k)),
          y (k + 1) = yTilde -
            (Ring.inverse (jacobianOp (maximalWeight XHat yTilde))) (dualResidual XHat yTilde)) →
        (∀ k, Metric.infDist (y k) (dualSolutionSet XHat) < δ) ∧
          (∀ k, Metric.infDist (y (k + 1)) (dualSolutionSet XHat) ≤
            M * Metric.infDist (y k) (dualSolutionSet XHat) ^ 2) ∧
          (∀ k, dualResidual XHat (y k) ≠ 0 →
            Metric.infDist (y (k + 1)) (dualSolutionSet XHat) <
              Metric.infDist (y k) (dualSolutionSet XHat) ^ 2) ∧
          (∀ k k', k < k' → dualResidual XHat (y k) ≠ 0 → y k ≠ y k') ∧
          Optimization.ConvergesQQuadraticallyTo
            (fun k ↦ Metric.infDist (y k) (dualSolutionSet XHat)) 0 ∧
          Tendsto (fun k ↦ primalFromDual XHat (y k)) atTop (𝓝 (nearestDoublyStochastic XHat)) := by
  classical
  let binMat : (Fin n × Fin n → Bool) → Matrix (Fin n) (Fin n) ℝ :=
    fun s ↦ Matrix.of fun i j ↦ if s (i, j) then 1 else 0
  let SUnit : Finset (Fin n × Fin n → Bool) :=
    Finset.univ.filter fun s ↦ IsUnit (jacobianOp (binMat s))
  let β : ℝ := 1 + ∑ s ∈ SUnit, ‖Ring.inverse (jacobianOp (binMat s))‖
  have hβ_pos : 0 < β := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hβ_bound : ∀ z : DualSpace n, IsUnit (jacobianOp (maximalWeight XHat z)) →
      ‖Ring.inverse (jacobianOp (maximalWeight XHat z))‖ ≤ β := fun z hUnit ↦ by
    let sz : Fin n × Fin n → Bool := fun p ↦ decide (0 ≤ dualMatrix XHat z p.1 p.2)
    have hM_eq : maximalWeight XHat z = binMat sz := by ext i j; simp [binMat, sz]
    have hsz_mem : sz ∈ SUnit := Finset.mem_filter.mpr ⟨Finset.mem_univ sz, hM_eq ▸ hUnit⟩
    have hle := Finset.single_le_sum (fun s _ ↦ norm_nonneg (Ring.inverse (jacobianOp (binMat s))))
      hsz_mem
    rw [hM_eq]; dsimp only [β]; linarith
  obtain ⟨δ, hδ_pos, hexact⟩ := exists_uniform_ball_and_delta XHat
  refine ⟨δ, hδ_pos, β, hβ_pos, 1, zero_lt_one, hβ_bound, fun y hy0 hstep ↦ ?_⟩
  have hmem_succ : ∀ k, Metric.infDist (y k) (dualSolutionSet XHat) < δ →
      y (k + 1) ∈ dualSolutionSet XHat := fun k hk ↦ by
    obtain ⟨yTilde, hyTilde, hy_eq⟩ := hstep k
    obtain ⟨zStar, hzStar_ext, hstep_eq⟩ := hexact (y k) hk yTilde hyTilde
    exact hy_eq.symm ▸ hstep_eq.symm ▸ hzStar_ext.1
  have hstay_and_sol : ∀ k, Metric.infDist (y k) (dualSolutionSet XHat) < δ ∧
      (1 ≤ k → y k ∈ dualSolutionSet XHat) := fun k ↦ by
    induction k with
    | zero => exact ⟨hy0, fun h ↦ absurd h (Nat.not_succ_le_zero 0)⟩
    | succ k ih =>
      exact ⟨(Metric.infDist_zero_of_mem (hmem_succ k ih.1)) ▸ hδ_pos, fun _ ↦ hmem_succ k ih.1⟩
  have hinf_succ_zero (k : ℕ) : Metric.infDist (y (k + 1)) (dualSolutionSet XHat) = 0 :=
    Metric.infDist_zero_of_mem ((hstay_and_sol (k + 1)).2 (Nat.le_add_left 1 k))
  refine ⟨fun k ↦ (hstay_and_sol k).1,
    fun k ↦ by rw [hinf_succ_zero k, one_mul]; exact sq_nonneg _, fun k hF_ne ↦ ?_,
    fun k k' hlt hF_ne heq ↦ hF_ne
      (heq ▸ mem_dualSolutionSet_iff.mp ((hstay_and_sol k').2 (Nat.one_le_of_lt hlt))), ?_, ?_⟩
  · rw [hinf_succ_zero k]
    exact sq_pos_of_pos (((isClosed_dualSolutionSet XHat).notMem_iff_infDist_pos
      (nonempty_dualSolutionSet XHat)).mp fun hm ↦ hF_ne (mem_dualSolutionSet_iff.mp hm))
  · have hev_zero : (fun k ↦ Metric.infDist (y k) (dualSolutionSet XHat)) =ᶠ[atTop] fun _ ↦ 0 :=
      eventually_atTop.mpr ⟨1, fun k hk ↦ Metric.infDist_zero_of_mem ((hstay_and_sol k).2 hk)⟩
    exact ⟨tendsto_const_nhds.congr' hev_zero.symm, 0, le_rfl,
      Eventually.of_forall fun k ↦ by simp [hinf_succ_zero k]⟩
  · have hev_p : (fun k ↦ primalFromDual XHat (y k)) =ᶠ[atTop]
        fun _ ↦ nearestDoublyStochastic XHat := eventually_atTop.mpr ⟨1, fun k hk ↦
      primalFromDual_eq_nearestDoublyStochastic_of_dualResidual_eq_zero
        (mem_dualSolutionSet_iff.mp ((hstay_and_sol k).2 hk))⟩
    exact tendsto_const_nhds.congr' hev_p.symm
/-- **Pointwise Q-quadratic convergence of `modifiedNewtonIter` to an extreme point of $[y^*]$.** -/
theorem exists_modifiedNewtonIter_qQuadratic_to_point [NeZero n]
    (XHat : Matrix (Fin n) (Fin n) ℝ) {selectVertex : DualSpace n → DualSpace n}
    (hsel : ∀ y, selectVertex y ∈ Set.extremePoints ℝ (dualEquivClass XHat y))
    (hfix : ∀ v ∈ Set.extremePoints ℝ (dualSolutionSet XHat), selectVertex v = v) :
    ∃ δ > 0, ∀ y₀ : DualSpace n, Metric.infDist y₀ (dualSolutionSet XHat) < δ →
      ∃ yStar ∈ Set.extremePoints ℝ (dualSolutionSet XHat),
        yStar ∈ dualSolutionSet XHat ∧
          (∀ k ≥ 1, modifiedNewtonIter XHat selectVertex y₀ k = yStar) ∧
          (∀ k ≥ 1, primalFromDual XHat (modifiedNewtonIter XHat selectVertex y₀ k) =
            nearestDoublyStochastic XHat) ∧
          Optimization.ConvergesQQuadraticallyTo
            (modifiedNewtonIter XHat selectVertex y₀) yStar := by
  obtain ⟨δ, hδ_pos, hexact⟩ := exists_uniform_ball_and_delta XHat
  refine ⟨δ, hδ_pos, fun y₀ hy₀ ↦ ?_⟩
  obtain ⟨yStar, hyStar_ext, hstep1⟩ := hexact y₀ hy₀ (selectVertex y₀) (hsel y₀)
  have hF_star : dualResidual XHat yStar = 0 := mem_dualSolutionSet_iff.mp hyStar_ext.1
  have hiter1 : modifiedNewtonIter XHat selectVertex y₀ 1 = yStar := by
    rw [modifiedNewtonIter_succ, modifiedNewtonIter_zero, modifiedNewtonStep_def, hstep1]
  have hstep_fix : modifiedNewtonStep XHat selectVertex yStar = yStar := by
    rw [modifiedNewtonStep, hfix yStar hyStar_ext,
      Optimization.semismoothNewtonStep_of_eq_zero _ hF_star]
  have hconst : ∀ k ≥ 1, modifiedNewtonIter XHat selectVertex y₀ k = yStar := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => exact hiter1
    | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, modifiedNewtonIter_succ,
        ih (Nat.le_add_left 1 m), hstep_fix]
  have hev : modifiedNewtonIter XHat selectVertex y₀ =ᶠ[atTop] fun _ ↦ yStar :=
    eventually_atTop.mpr ⟨1, hconst⟩
  refine ⟨yStar, hyStar_ext, hyStar_ext.1, hconst, fun k hk ↦ hconst k hk ▸
      primalFromDual_eq_nearestDoublyStochastic_of_dualResidual_eq_zero hF_star,
    tendsto_const_nhds.congr' hev.symm, 0, le_rfl,
    eventually_atTop.mpr ⟨1, fun k _ ↦ by
      rw [hconst (k + 1) (Nat.le_add_left 1 k), dist_self, zero_mul]⟩⟩
/-- **Canonical modified semismooth Newton Q-quadratic convergence using `findEquivVertex`.** -/
theorem exists_modifiedNewtonIter_findEquivVertex_qQuadratic [NeZero n]
    (XHat : Matrix (Fin n) (Fin n) ℝ) :
    ∃ δ > 0, ∀ y₀ : DualSpace n, Metric.infDist y₀ (dualSolutionSet XHat) < δ →
      ∃ yStar ∈ Set.extremePoints ℝ (dualSolutionSet XHat),
        yStar ∈ dualSolutionSet XHat ∧
          Optimization.ConvergesQQuadraticallyTo
            (modifiedNewtonIter XHat (findEquivVertex XHat) y₀) yStar ∧
          ∀ k ≥ 1, modifiedNewtonIter XHat (findEquivVertex XHat) y₀ k = yStar := by
  obtain ⟨yStar₀, hSolEq⟩ := exists_dualSolutionSet_eq_dualEquivClass XHat
  obtain ⟨δ, hδ_pos, hconv⟩ := exists_modifiedNewtonIter_qQuadratic_to_point XHat
    (findEquivVertex_mem_extremePoints XHat)
    (fun v hv ↦ findEquivVertex_of_mem_extremePoints (hSolEq ▸ hv))
  exact ⟨δ, hδ_pos, fun y₀ hy₀ ↦
    let ⟨yStar, hyStar_ext, hyStar_sol, hconst, _, hquad⟩ := hconv y₀ hy₀
    ⟨yStar, hyStar_ext, hyStar_sol, hquad, hconst⟩⟩
end ModifiedNewtonAlgorithm

/-! ### Section 5: Disconnected Permutation-Matrix Witnesses on `Fin 2` -/

section Witnesses
private lemma finTwo_row_mkDual (c : Fin 2 → ℝ) (r : Fin 1 → ℝ) :
    dualRow (mkDual c r) 0 = r 0 ∧ dualRow (mkDual c r) 1 = 0 :=
  ⟨by rw [dualRow_mkDual_of_lt c r (by decide : (0 : Fin 2).1 < 2 - 1)]; rfl,
   dualRow_last (mkDual c r)⟩
private lemma finTwo_mat_ext {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := Matrix.ext <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩, Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩
/-- **`[Nontrivial]` `Fin 2` disconnected permutation-matrix witness for `ModifiedNewton`.** -/
theorem disconnected_perm_modifiedNewton_finTwo_witness :
    let XHat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -2], ![-2, 2]]
    let yMid : DualSpace 2 := mkDual ![-1, -1] ![0]
    let v₁ : DualSpace 2 := mkDual ![-4, -1] ![3]
    let v₂ : DualSpace 2 := mkDual ![2, -1] ![-3]
    (nearestDoublyStochastic XHat = 1 ∧ ¬ (nearestDoublyStochastic XHat).supportGraph.Connected) ∧
      (yMid ∈ dualSolutionSet XHat ∧ yMid ∉ Set.extremePoints ℝ (dualSolutionSet XHat) ∧
        ∀ V ∈ dualJacobianSet XHat yMid, ¬ IsUnit V) ∧
      (v₁ ∈ Set.extremePoints ℝ (dualSolutionSet XHat) ∧
        v₂ ∈ Set.extremePoints ℝ (dualSolutionSet XHat) ∧ v₁ ≠ v₂ ∧
        IsUnit (jacobianOp (maximalWeight XHat v₁)) ∧
        IsUnit (jacobianOp (maximalWeight XHat v₂))) ∧
      (findEquivVertex XHat yMid ∈ Set.extremePoints ℝ (dualSolutionSet XHat) ∧
        IsUnit (jacobianOp (maximalWeight XHat (findEquivVertex XHat yMid)))) := by
  intro XHat yMid v₁ v₂
  have hprimal_one (c : Fin 2 → ℝ) (r : Fin 1 → ℝ) (h00 : 2 + r 0 + c 0 = 1)
      (h01 : -2 + r 0 + c 1 ≤ 0) (h10 : -2 + c 0 ≤ 0) (h11 : 2 + c 1 = 1) :
      primalFromDual XHat (mkDual c r) = 1 := by
    have hr := finTwo_row_mkDual c r
    exact finTwo_mat_ext
      (by rw [primalFromDual_apply, hr.1, dualCol_mkDual]; change max (2 + r 0 + c 0) 0 = 1
          rw [h00, max_eq_left zero_le_one])
      (by rw [primalFromDual_apply, hr.1, dualCol_mkDual]; change max (-2 + r 0 + c 1) 0 = 0
          rw [max_eq_right h01])
      (by rw [primalFromDual_apply, hr.2, dualCol_mkDual]; change max (-2 + 0 + c 0) 0 = 0
          rw [add_zero, max_eq_right h10])
      (by rw [primalFromDual_apply, hr.2, dualCol_mkDual]; change max (2 + 0 + c 1) 0 = 1
          rw [add_zero, h11, max_eq_left zero_le_one])
  have hrMid := finTwo_row_mkDual ![-1, -1] ![0]
  have hprimal_mid : primalFromDual XHat yMid = 1 :=
    hprimal_one ![-1, -1] ![0] (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF_mid : dualResidual XHat yMid = 0 :=
    (dualResidual_eq_zero_iff_primalFromDual_mem_doublyStochastic XHat yMid).mpr
      (hprimal_mid ▸ Submonoid.one_mem (doublyStochastic ℝ (Fin 2)))
  have hnearest : nearestDoublyStochastic XHat = 1 :=
    (primalFromDual_eq_nearestDoublyStochastic_of_dualResidual_eq_zero hF_mid).symm.trans
      hprimal_mid
  have hSolEq := dualSolutionSet_eq_dualEquivClass_of_dualResidual_eq_zero hF_mid
  have hall_sing : ∀ V ∈ dualJacobianSet XHat yMid, ¬ IsUnit V := by
    rintro _ ⟨M, hM, rfl⟩; refine not_isUnit_jacobianOp_of_not_connected ?_
    rw [supportGraph_connected_iff_no_block_partition M (by omega), not_not]
    have h01 := (mem_dualWeightSet_iff.mp hM 0 1).2.2
      (by rw [dualMatrix_apply, hrMid.1]; norm_num [XHat, yMid])
    have h10 := (mem_dualWeightSet_iff.mp hM 1 0).2.2
      (by rw [dualMatrix_apply, hrMid.2]; norm_num [XHat, yMid])
    refine ⟨{0}, {0}, by simp, by simp, fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
    · rw [Finset.mem_singleton] at hi hj; subst hi
      fin_cases j <;> [exact False.elim (hj rfl); exact h01]
    · rw [Finset.mem_singleton] at hi hj; subst hj
      fin_cases i <;> [exact False.elim (hi rfl); exact h10]
  have hyMid_not_ext : yMid ∉ Set.extremePoints ℝ (dualSolutionSet XHat) := fun hext ↦
    hall_sing _ (mem_dualJacobianSet_iff.mpr
      ⟨maximalWeight XHat yMid, maximalWeight_mem_dualWeightSet XHat yMid, rfl⟩)
      (isUnit_jacobianOp_maximalWeight_of_mem_extremePoints (hSolEq ▸ hext))
  have hadj_of (z : DualSpace 2) {i j : Fin 2} (h : 0 ≤ dualMatrix XHat z i j) :
      (maximalWeight XHat z).supportGraph.Adj (.inl i) (.inr j) :=
    (supportGraph_adj_inl_inr _ _ _).mpr (maximalWeight_apply_of_nonneg h ▸ one_ne_zero)
  have hconn_of (z : DualSpace 2) (h00 : 0 ≤ dualMatrix XHat z 0 0)
      (h11 : 0 ≤ dualMatrix XHat z 1 1)
      (hoff : 0 ≤ dualMatrix XHat z 0 1 ∨ 0 ≤ dualMatrix XHat z 1 0) :
      (maximalWeight XHat z).supportGraph.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    rcases hoff with h01 | h10
    · refine ⟨.inl 0, fun w ↦ ?_⟩; rcases w with i | j
      · fin_cases i <;> [exact SimpleGraph.Reachable.rfl;
          exact (hadj_of z h01).reachable.trans (hadj_of z h11).symm.reachable]
      · fin_cases j <;> [exact (hadj_of z h00).reachable; exact (hadj_of z h01).reachable]
    · refine ⟨.inl 1, fun w ↦ ?_⟩; rcases w with i | j
      · fin_cases i <;> [exact (hadj_of z h10).reachable.trans (hadj_of z h00).symm.reachable;
          exact SimpleGraph.Reachable.rfl]
      · fin_cases j <;> [exact (hadj_of z h10).reachable; exact (hadj_of z h11).reachable]
  have hrv₁ := finTwo_row_mkDual ![-4, -1] ![3]; have hrv₂ := finTwo_row_mkDual ![2, -1] ![-3]
  have hv₁_ext : v₁ ∈ Set.extremePoints ℝ (dualSolutionSet XHat) := hSolEq.symm ▸
    mem_extremePoints_dualEquivClass_iff.mpr
      ⟨mem_dualEquivClass_iff.mpr (hprimal_mid.trans
        (hprimal_one ![-4, -1] ![3] (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm),
       hconn_of v₁ (by rw [dualMatrix_apply, hrv₁.1]; norm_num [XHat, v₁])
         (by rw [dualMatrix_apply, hrv₁.2]; norm_num [XHat, v₁])
         (Or.inl (by rw [dualMatrix_apply, hrv₁.1]; norm_num [XHat, v₁]))⟩
  have hv₂_ext : v₂ ∈ Set.extremePoints ℝ (dualSolutionSet XHat) := hSolEq.symm ▸
    mem_extremePoints_dualEquivClass_iff.mpr
      ⟨mem_dualEquivClass_iff.mpr (hprimal_mid.trans
        (hprimal_one ![2, -1] ![-3] (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm),
       hconn_of v₂ (by rw [dualMatrix_apply, hrv₂.1]; norm_num [XHat, v₂])
         (by rw [dualMatrix_apply, hrv₂.2]; norm_num [XHat, v₂])
         (Or.inr (by rw [dualMatrix_apply, hrv₂.2]; norm_num [XHat, v₂]))⟩
  have hv_ne : v₁ ≠ v₂ := fun h ↦ by
    have h0 := congrArg (fun w : DualSpace 2 ↦ w (.inl 0)) h; norm_num [v₁, v₂] at h0
  exact ⟨⟨hnearest, hnearest ▸ not_one_finTwo_supportGraph_connected⟩,
    ⟨mem_dualSolutionSet_iff.mpr hF_mid, hyMid_not_ext, hall_sing⟩,
    ⟨hv₁_ext, hv₂_ext, hv_ne,
      isUnit_jacobianOp_maximalWeight_of_mem_extremePoints (hSolEq ▸ hv₁_ext),
      isUnit_jacobianOp_maximalWeight_of_mem_extremePoints (hSolEq ▸ hv₂_ext)⟩,
    ⟨hSolEq.symm ▸ findEquivVertex_mem_extremePoints XHat yMid,
      isUnit_jacobianOp_maximalWeight_of_mem_extremePoints
        (findEquivVertex_mem_extremePoints XHat yMid)⟩⟩
end Witnesses

end Papers.arxiv_2107_09631
