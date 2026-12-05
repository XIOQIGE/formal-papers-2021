module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.IntersectionBounds
public import Papers.arxiv_2111_09250.MiddleBounds
public import Papers.arxiv_2111_09250.TruncationEdgeBounds
public import Papers.arxiv_2111_09250.WellConditionedL

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Deterministic PSD Assembly, Combined Sparse PSD Bound, and Trivial-Regime Fallbacks

Assembly layer preceding `MainProofs.lean` (`psdness.tex`, `introduction.tex`):

- `dotProduct_mulVec_ge_neg_opNorm_proj`: quadratic-form lower bound `xᵀ A x ≥ -‖A‖ · xᵀ P x`
  for any (not necessarily symmetric) `P`-projected matrix `A`.
- `augTruncErrorVerts_mul_pi` and `augTruncErrorEdges_mul_pi`: two-sided `indepProjMatrix`
  invariance of the augmented truncation error matrices.
- `renormalizedMomentMatrix_isHermitian`: symmetry of `renormalizedMomentMatrix`.
- `posSemidef_of_decomp_bounds` and `prob_sparse_renormalized_not_posSemidef_lt`: deterministic
  and high-probability PSD theorems uniting `erdosRenyi_seven_sparse`,
  `nontrivial_middle_shapes_bound`, `intersection_terms_bound`, `left_shapes_well_conditioned`,
  and `truncation_error_bound`.
- `pseudoExpectation_deg_le_one`: unconditional degree-`≤ 1` pseudoexpectation construction.
- `prob_card_edges_ge_two_mul_n_d_le` and `prob_trivial_regime_lower_bound`: exponential-Markov
  edge concentration and Turán independent-set fallback for `k ≤ n / (8 d)`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators NNReal

/-! ### Quadratic-form operator-norm bound and deterministic PSD assembly -/

/-- For any orthogonal projection `P` (`Pᵀ = P`, `P * P = P`) and any matrix `A` (not necessarily
symmetric) satisfying `P * A = A` and `A * P = A`,
`x ⬝ᵥ (A *ᵥ x) ≥ -matOpNorm A * (x ⬝ᵥ P *ᵥ x)`. -/
theorem dotProduct_mulVec_ge_neg_opNorm_proj {m : Type*} [Fintype m] [DecidableEq m]
    (A P : Matrix m m ℝ) (hPsym : Pᵀ = P) (hPidem : P * P = P)
    (hPA : P * A = A) (hAP : A * P = A) (x : m → ℝ) :
    -(matOpNorm A) * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x) := by
  let y : EuclideanSpace ℝ m := WithLp.toLp 2 (P *ᵥ x)
  have hPx : P *ᵥ (P *ᵥ x) = P *ᵥ x := by rw [Matrix.mulVec_mulVec, hPidem]
  have hquadP : x ⬝ᵥ (P *ᵥ x) = ‖y‖ ^ 2 := by
    calc x ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ (P *ᵥ x)) := by rw [hPx]
      _ = (x ᵥ* P) ⬝ᵥ (P *ᵥ x) := Matrix.dotProduct_mulVec _ _ _
      _ = (Pᵀ *ᵥ x) ⬝ᵥ (P *ᵥ x) := by rw [Matrix.mulVec_transpose]
      _ = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by rw [hPsym]
      _ = ‖y‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [y, dotProduct, sq]
  have hquadA : x ⬝ᵥ (A *ᵥ x) = inner ℝ y (Matrix.toEuclideanLin A y) := by
    have h1 : x ⬝ᵥ (A *ᵥ x) = (P *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := by
      calc x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((P * A * P) *ᵥ x) := by rw [hPA, hAP]
        _ = x ⬝ᵥ ((P * (A * P)) *ᵥ x) := by rw [Matrix.mul_assoc]
        _ = x ⬝ᵥ (P *ᵥ (A *ᵥ (P *ᵥ x))) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (x ᵥ* P) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := Matrix.dotProduct_mulVec _ _ _
        _ = (Pᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := by rw [Matrix.mulVec_transpose]
        _ = (P *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := by rw [hPsym]
    rw [h1]
    have h2 : inner ℝ y (Matrix.toEuclideanLin A y) =
        ∑ i : m, (Matrix.toEuclideanLin A y) i * y i := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply]
    rw [h2, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (P *ᵥ x) i * (A *ᵥ (P *ᵥ x)) i = (A *ᵥ (P *ᵥ x)) i * (P *ᵥ x) i
    ring
  rw [hquadP, hquadA]
  have hcs : |inner ℝ y (Matrix.toEuclideanLin A y)| ≤ matOpNorm A * ‖y‖ ^ 2 := by
    calc |inner ℝ y (Matrix.toEuclideanLin A y)|
        ≤ ‖y‖ * ‖Matrix.toEuclideanLin A y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖y‖ * (matOpNorm A * ‖y‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A y) (norm_nonneg y)
      _ = matOpNorm A * ‖y‖ ^ 2 := by ring
  linarith [neg_abs_le (inner ℝ y (Matrix.toEuclideanLin A y))]

/-- `x ⬝ᵥ (indepProjMatrix n d ω *ᵥ x) ≥ 0` for every vector `x`. -/
theorem dotProduct_indepProj_mulVec_nonneg (n d : ℕ) (ω : NonDiagEdge n → Bool)
    (x : SubsetsLe n d → ℝ) :
    0 ≤ x ⬝ᵥ (indepProjMatrix n d ω *ᵥ x) := by
  have h1 : x ⬝ᵥ (indepProjMatrix n d ω *ᵥ x) =
      (indepProjMatrix n d ω *ᵥ x) ⬝ᵥ (indepProjMatrix n d ω *ᵥ x) := by
    calc x ⬝ᵥ (indepProjMatrix n d ω *ᵥ x)
        = x ⬝ᵥ (indepProjMatrix n d ω *ᵥ (indepProjMatrix n d ω *ᵥ x)) := by
            rw [Matrix.mulVec_mulVec, indepProjMatrix_mul_self]
      _ = (x ᵥ* indepProjMatrix n d ω) ⬝ᵥ (indepProjMatrix n d ω *ᵥ x) :=
            Matrix.dotProduct_mulVec _ _ _
      _ = ((indepProjMatrix n d ω)ᵀ *ᵥ x) ⬝ᵥ (indepProjMatrix n d ω *ᵥ x) := by
            rw [Matrix.mulVec_transpose]
      _ = _ := by rw [indepProjMatrix_transpose]
  rw [h1]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Left/right `indepProjMatrix` invariance of `augTruncErrorVerts`. -/
theorem augTruncErrorVerts_mul_pi (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    indepProjMatrix n d ω * augTruncErrorVerts n d D_V C k p ω =
        augTruncErrorVerts n d D_V C k p ω ∧
      augTruncErrorVerts n d D_V C k p ω * indepProjMatrix n d ω =
        augTruncErrorVerts n d D_V C k p ω := by
  classical
  have hL_pi_left : ∀ L₀ ∈ validLeftMidSkeletons n d D_V,
      indepProjMatrix n d ω * (augLeftOfMid L₀).subMatrix d p ω =
        (augLeftOfMid L₀).subMatrix d p ω := fun L₀ hL₀ ↦
    (AugRibbon.permissible_has_pi (d := d) (p := p)
      (augLeftOfMid_isPermissible (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).2
        (Finset.mem_filter.mp hL₀).2) ω).1
  have hL_pi_right : ∀ L'₀ ∈ validLeftMidSkeletons n d D_V,
      ((augLeftOfMid L'₀).subMatrix d p ω)ᵀ * indepProjMatrix n d ω =
        ((augLeftOfMid L'₀).subMatrix d p ω)ᵀ := fun L'₀ hL'₀ ↦ by
    have h := congrArg Matrix.transpose (hL_pi_left L'₀ hL'₀)
    simpa only [Matrix.transpose_mul, indepProjMatrix_transpose] using h
  have hTVi : indepProjMatrix n d ω * augTVertInit n d D_V k p ω = augTVertInit n d D_V k p ω ∧
      augTVertInit n d D_V k p ω * indepProjMatrix n d ω = augTVertInit n d D_V k p ω := by
    simp only [augTVertInit_eq]
    constructor
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_smul,
        hL_pi_left _ (Finset.mem_product.mp (Finset.mem_product.mp
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ x).mp hx).1).1).1]
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        hL_pi_right _ (Finset.mem_product.mp
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ x).mp hx).1).2]
  have hTVj : ∀ j, indepProjMatrix n d ω * augTVert n d D_V C j k p ω =
        augTVert n d D_V C j k p ω ∧
      augTVert n d D_V C j k p ω * indepProjMatrix n d ω = augTVert n d D_V C j k p ω := by
    intro j; simp only [augTVert_eq]
    constructor
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_smul,
        hL_pi_left _ (Finset.mem_product.mp (Finset.mem_product.mp
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ x).mp hx).1).1).1]
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        hL_pi_right _ (Finset.mem_product.mp
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ x).mp hx).1).2]
  constructor
  · simp only [augTruncErrorVerts_eq, Matrix.mul_add, Matrix.mul_neg, hTVi.1, Finset.mul_sum,
      Matrix.mul_smul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [(hTVj j).1]
  · simp only [augTruncErrorVerts_eq, Matrix.add_mul, Matrix.neg_mul, hTVi.2, Finset.sum_mul,
      Matrix.smul_mul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [(hTVj j).2]

/-- Left/right `indepProjMatrix` invariance of `augTruncErrorEdges`. -/
theorem augTruncErrorEdges_mul_pi (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    indepProjMatrix n d ω * augTruncErrorEdges n d D_V C k p ω =
        augTruncErrorEdges n d D_V C k p ω ∧
      augTruncErrorEdges n d D_V C k p ω * indepProjMatrix n d ω =
        augTruncErrorEdges n d D_V C k p ω := by
  classical
  have hL_pi_left : ∀ L₀ ∈ validLeftMidSkeletons n d D_V,
      indepProjMatrix n d ω * (augLeftOfMid L₀).subMatrix d p ω =
        (augLeftOfMid L₀).subMatrix d p ω := fun L₀ hL₀ ↦
    (AugRibbon.permissible_has_pi (d := d) (p := p)
      (augLeftOfMid_isPermissible (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).2
        (Finset.mem_filter.mp hL₀).2) ω).1
  have hL_pi_right : ∀ L'₀ ∈ validLeftMidSkeletons n d D_V,
      ((augLeftOfMid L'₀).subMatrix d p ω)ᵀ * indepProjMatrix n d ω =
        ((augLeftOfMid L'₀).subMatrix d p ω)ᵀ := fun L'₀ hL'₀ ↦ by
    have h := congrArg Matrix.transpose (hL_pi_left L'₀ hL'₀)
    simpa only [Matrix.transpose_mul, indepProjMatrix_transpose] using h
  have hTEi : indepProjMatrix n d ω * augTEdgeInitAll n d D_V C k p ω =
        augTEdgeInitAll n d D_V C k p ω ∧
      augTEdgeInitAll n d D_V C k p ω * indepProjMatrix n d ω =
        augTEdgeInitAll n d D_V C k p ω := by
    simp only [augTEdgeInitAll_eq]
    constructor
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_smul,
        hL_pi_left _ (Finset.mem_product.mp (Finset.mem_product.mp
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ x).mp hx).1).1).1]
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        hL_pi_right _ (Finset.mem_product.mp
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ x).mp hx).1).2]
  have hTEj : ∀ j, indepProjMatrix n d ω * augTEdgeStep n d D_V C j k p ω =
        augTEdgeStep n d D_V C j k p ω ∧
      augTEdgeStep n d D_V C j k p ω * indepProjMatrix n d ω =
        augTEdgeStep n d D_V C j k p ω := by
    intro j; simp only [augTEdgeStep_eq]
    constructor
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_smul,
        hL_pi_left _ (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ x).mp hx).1).1).1).1]
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        hL_pi_right _ (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ x).mp hx).1).1).1).2]
  constructor
  · simp only [augTruncErrorEdges_eq, Matrix.mul_add, hTEi.1, Finset.mul_sum, Matrix.mul_smul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(hTEj j).1]
  · simp only [augTruncErrorEdges_eq, Matrix.add_mul, hTEi.2, Finset.sum_mul, Matrix.smul_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(hTEj j).2]

/-- `renormalizedMomentMatrix` is real-symmetric (`IsHermitian`). -/
theorem renormalizedMomentMatrix_isHermitian (n d D_V : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    (renormalizedMomentMatrix n d D_V k p ω).IsHermitian := by
  ext I J
  simp only [Matrix.conjTranspose_apply, star_trivial, renormalizedMomentMatrix_apply
    ]
  rw [Finset.union_comm J.1 I.1, add_comm J.1.card I.1.card]

/-- **Deterministic PSD Assembly Theorem**:
if a symmetric matrix `M` decomposes as `Π^{1/2} (L (π + F0_nt + F_int) Lᵀ + T_err) Π^{1/2}`
with `L π = L`, two-sided `π`-invariance of `F0_nt`, `F_int`, and `T_err`, `‖F0_nt‖ ≤ 1 / 4`,
`‖F_int‖ ≤ 1 / 4`, `((1 / 8) W_L^{-d}) π ⪯ L Lᵀ`, and `‖T_err‖ ≤ (1 / 16) W_L^{-d}`, then
`M` is positive semidefinite. -/
theorem posSemidef_of_decomp_bounds {n d : ℕ} {p W_L : ℝ} {ω : NonDiagEdge n → Bool}
    {M L F0_nt F_int T_err : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ}
    (hM_sym : M.IsHermitian)
    (hdecomp : M = rescaledIndepProjSqrt n d p ω *
      (L * (indepProjMatrix n d ω + F0_nt + F_int) * Lᵀ + T_err) *
      rescaledIndepProjSqrt n d p ω)
    (hL_piR : L * indepProjMatrix n d ω = L)
    (hF0_pi : indepProjMatrix n d ω * F0_nt = F0_nt ∧ F0_nt * indepProjMatrix n d ω = F0_nt)
    (hFi_pi : indepProjMatrix n d ω * F_int = F_int ∧ F_int * indepProjMatrix n d ω = F_int)
    (hT_pi : indepProjMatrix n d ω * T_err = T_err ∧ T_err * indepProjMatrix n d ω = T_err)
    (hmid : matOpNorm F0_nt ≤ 1 / 4)
    (hint : matOpNorm F_int ≤ 1 / 4)
    (hwell : LoewnerLe (((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω) (L * Lᵀ))
    (htrunc : matOpNorm T_err ≤ (1 / 16 : ℝ) * W_L ^ (-(d : ℝ))) :
    M.PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM_sym, fun x ↦ ?_⟩
  set P_ind := indepProjMatrix n d ω
  set S_h := rescaledIndepProjSqrt n d p ω
  set y := S_h *ᵥ x
  set z := Lᵀ *ᵥ y
  have hP_sym : P_indᵀ = P_ind := indepProjMatrix_transpose n d ω
  have hP_idem : P_ind * P_ind = P_ind := indepProjMatrix_mul_self n d ω
  have hS_sym : S_hᵀ = S_h := rescaledIndepProjSqrt_transpose n d p ω
  have hquad_split : star x ⬝ᵥ (M *ᵥ x) =
      z ⬝ᵥ ((P_ind + F0_nt + F_int) *ᵥ z) + y ⬝ᵥ (T_err *ᵥ y) := by
    rw [hdecomp, star_trivial]
    set A := L * (P_ind + F0_nt + F_int) * Lᵀ + T_err
    have h1 : x ⬝ᵥ ((S_h * A * S_h) *ᵥ x) = y ⬝ᵥ (A *ᵥ y) := by
      calc x ⬝ᵥ ((S_h * A * S_h) *ᵥ x)
          = x ⬝ᵥ (S_h *ᵥ (A *ᵥ (S_h *ᵥ x))) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (x ᵥ* S_h) ⬝ᵥ (A *ᵥ y) := Matrix.dotProduct_mulVec _ _ _
        _ = (S_hᵀ *ᵥ x) ⬝ᵥ (A *ᵥ y) := by rw [Matrix.mulVec_transpose]
        _ = y ⬝ᵥ (A *ᵥ y) := by rw [hS_sym]
    have h2 : y ⬝ᵥ ((L * (P_ind + F0_nt + F_int) * Lᵀ) *ᵥ y) =
        z ⬝ᵥ ((P_ind + F0_nt + F_int) *ᵥ z) := by
      calc y ⬝ᵥ ((L * (P_ind + F0_nt + F_int) * Lᵀ) *ᵥ y)
          = y ⬝ᵥ (L *ᵥ ((P_ind + F0_nt + F_int) *ᵥ (Lᵀ *ᵥ y))) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (y ᵥ* L) ⬝ᵥ ((P_ind + F0_nt + F_int) *ᵥ z) := Matrix.dotProduct_mulVec _ _ _
        _ = (Lᵀ *ᵥ y) ⬝ᵥ ((P_ind + F0_nt + F_int) *ᵥ z) := by rw [Matrix.mulVec_transpose]
    rw [h1]
    dsimp only [A]
    rw [Matrix.add_mulVec, dotProduct_add, h2]
  have hPz_eq : P_ind *ᵥ z = z := by
    have hPLT : P_ind * Lᵀ = Lᵀ := by
      have h := congrArg Matrix.transpose hL_piR
      simpa only [Matrix.transpose_mul, hP_sym] using h
    rw [Matrix.mulVec_mulVec, hPLT]
  have hz_nn : 0 ≤ z ⬝ᵥ (P_ind *ᵥ z) := dotProduct_indepProj_mulVec_nonneg n d ω z
  have hy_nn : 0 ≤ y ⬝ᵥ (P_ind *ᵥ y) := dotProduct_indepProj_mulVec_nonneg n d ω y
  have hF0_lb : -(1 / 4 : ℝ) * (z ⬝ᵥ (P_ind *ᵥ z)) ≤ z ⬝ᵥ (F0_nt *ᵥ z) := by
    have h1 := dotProduct_mulVec_ge_neg_opNorm_proj F0_nt P_ind hP_sym hP_idem hF0_pi.1 hF0_pi.2 z
    have h2 : -(1 / 4 : ℝ) * (z ⬝ᵥ (P_ind *ᵥ z)) ≤ -(matOpNorm F0_nt) * (z ⬝ᵥ (P_ind *ᵥ z)) :=
      mul_le_mul_of_nonneg_right (by linarith) hz_nn
    linarith
  have hFi_lb : -(1 / 4 : ℝ) * (z ⬝ᵥ (P_ind *ᵥ z)) ≤ z ⬝ᵥ (F_int *ᵥ z) := by
    have h1 := dotProduct_mulVec_ge_neg_opNorm_proj F_int P_ind hP_sym hP_idem hFi_pi.1 hFi_pi.2 z
    have h2 : -(1 / 4 : ℝ) * (z ⬝ᵥ (P_ind *ᵥ z)) ≤ -(matOpNorm F_int) * (z ⬝ᵥ (P_ind *ᵥ z)) :=
      mul_le_mul_of_nonneg_right (by linarith) hz_nn
    linarith
  have hmid_lb : (1 / 2 : ℝ) * (z ⬝ᵥ (P_ind *ᵥ z)) ≤ z ⬝ᵥ ((P_ind + F0_nt + F_int) *ᵥ z) := by
    rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
    linarith
  have hzPz_eq : z ⬝ᵥ (P_ind *ᵥ z) = y ⬝ᵥ ((L * Lᵀ) *ᵥ y) := by
    rw [hPz_eq]
    calc (Lᵀ *ᵥ y) ⬝ᵥ (Lᵀ *ᵥ y) = (y ᵥ* L) ⬝ᵥ (Lᵀ *ᵥ y) := by rw [Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (L *ᵥ (Lᵀ *ᵥ y)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = y ⬝ᵥ ((L * Lᵀ) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
  have hwell_y : ((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) * (y ⬝ᵥ (P_ind *ᵥ y)) ≤
      y ⬝ᵥ ((L * Lᵀ) *ᵥ y) := by
    rw [loewnerLe_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hwell
    have h0 := hwell.2 y
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at h0
    linarith
  have hT_lb : -((1 / 16 : ℝ) * W_L ^ (-(d : ℝ))) * (y ⬝ᵥ (P_ind *ᵥ y)) ≤ y ⬝ᵥ (T_err *ᵥ y) := by
    have h1 := dotProduct_mulVec_ge_neg_opNorm_proj T_err P_ind hP_sym hP_idem hT_pi.1 hT_pi.2 y
    have h2 : -((1 / 16 : ℝ) * W_L ^ (-(d : ℝ))) * (y ⬝ᵥ (P_ind *ᵥ y)) ≤
        -(matOpNorm T_err) * (y ⬝ᵥ (P_ind *ᵥ y)) :=
      mul_le_mul_of_nonneg_right (by linarith) hy_nn
    linarith
  rw [hquad_split]
  rw [hzPz_eq] at hmid_lb
  linarith

/-- High-probability PSD theorem for `renormalizedMomentMatrix` in the sparse conditioned regime:
combines `erdosRenyi_seven_sparse`, `nontrivial_middle_shapes_bound`, `intersection_terms_bound`,
`left_shapes_well_conditioned`, and `truncation_error_bound` into a single failure probability
bound `< 10 * ε + 5 / n ^ 2`. -/
theorem prob_sparse_renormalized_not_posSemidef_lt {n d D_V C : ℕ}
    {k p ε B_v M_m δ_frob W_L : ℝ}
    (hn : 4 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hd_le : 2 * d ≤ D_V) (hC : 24 ≤ C)
    (hDV_log : (d : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ))
    (hp0 : 0 < p) (hp_le : p ≤ (n : ℝ) ^ (-(1 : ℝ) / 2))
    (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hDV3 : (D_V : ℝ) ^ 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 2))
    (hk : 0 < k) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hBv_ge1 : 1 ≤ B_v) (hδ_pos : 0 ≤ δ_frob) (hWL_ge1 : 1 ≤ W_L)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hsep_cancel : 5 * (D_V : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p))
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (h8_cube : (8 * (D_V : ℝ)) ^ 3 * Real.sqrt (2 * p) ≤ 1)
    (hWL : (1280 * (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * M_m * (d : ℝ) * cBase d C) ^ 2 * k ≤ W_L)
    (hδ_bound : (Real.sqrt (2 * (n : ℝ) * p)) ^ d *
        (Real.sqrt (2 * p)) ^ ((C - 1) * d) ≤ δ_frob)
    (hδ_eps_mid : δ_frob ≤ Real.sqrt ε)
    (hδ_eps_int : 128 * (d : ℝ) * δ_frob ^ 2 ≤ ε)
    (hδ_WL : δ_frob ^ 2 ≤ 10 * ε * W_L ^ (-(d : ℝ)))
    (hdecay_mid : (160 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2 *
        (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (D_V : ℝ)) * (cBase d C) ^ 2 *
          (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    (hdecay_left : (640 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2 *
        (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (D_V : ℝ)) * (cBase d C) ^ 2 *
          (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    (hdecay_int : ((4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))) *
        (2 ^ 140 * (d : ℝ) ^ 18 * M_m ^ 2 * (cBase d (C + 1)) ^ 2 *
          (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    (hdecay_L : B_v * (80 ^ 2 * (M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C *
        (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)))) ≤ 1)
    (hdecay_C : B_v * (2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    (hT_le :
      ((1 / ε) * (B_v ^ (-(D_V : ℝ)) *
          (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d) +
        B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
          (2 * B_v * (n : ℝ)) ^ (3 * d)) +
      ((2 / ε) * (((8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ (C / 4) *
            (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d +
          ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) *
            (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d) +
        (2 * ((2 * d + 1 : ℕ) : ℝ) / ε) *
          (((Real.sqrt (2 * p)) ^ (C / 4) * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d +
           ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) *
             (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d)) ≤
        (1 / 16 : ℝ) * W_L ^ (-(d : ℝ))) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
        @ite ℝ (¬ (renormalizedMomentMatrix n d D_V k p ω).PosSemidef)
          (Classical.propDecidable _) (1 : ℝ) 0) <
      10 * ε + 5 / (n : ℝ) ^ (2 : ℕ) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hp12 : p ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt h4
    calc p ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) := hp_le
      _ = ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
          rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hn_pos.le]
      _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hsqrt
      _ = 1 / 2 := by norm_num
  have hp1 : p < 1 := by linarith
  have hkn_pos : 0 < k / (n : ℝ) := div_pos hk hn_pos
  have hδ_bound' : (Real.sqrt ((n : ℝ) * p) * Real.sqrt 2) ^ d *
      (Real.sqrt (2 * p)) ^ ((C - 1) * d) ≤ δ_frob := by
    have heq : Real.sqrt ((n : ℝ) * p) * Real.sqrt 2 = Real.sqrt (2 * (n : ℝ) * p) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    rwa [heq]
  have hdecay_frob_L : 80 ^ 2 * (M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C *
      (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ))) ≤ 1 := by
    have hnn : 0 ≤ 80 ^ 2 * (M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C *
        (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ))) := by
      have : 0 ≤ cBase d C := le_trans (by norm_num) (cBase_ge_one hd (by omega))
      positivity
    calc _ = 1 * _ := (one_mul _).symm
      _ ≤ B_v * _ := mul_le_mul_of_nonneg_right hBv_ge1 hnn
      _ ≤ 1 := hdecay_L
  have hdecay_frob_int : 2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
      (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ≤ 1 := by
    have hnn : 0 ≤ 2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) := by
      have : 0 ≤ cBase d (C + 1) := le_trans (by norm_num) (cBase_ge_one hd (by omega))
      positivity
    calc _ = 1 * _ := (one_mul _).symm
      _ ≤ B_v * _ := mul_le_mul_of_nonneg_right hBv_ge1 hnn
      _ ≤ 1 := hdecay_C
  -- Invoke the 5 probabilistic bounds:
  have hP1 := erdosRenyi_seven_sparse hn hp0 hp_le hDV3
  have hP2 := nontrivial_middle_shapes_bound hn1 hd hDV (by omega) hDV_log hp0 hp12 hnp_ge1
    hk.le hε hε1 hδ_pos hδ_eps_mid h8 hMm_ge1 hMm hsep_cancel h8_sqrt hδ_bound' hdecay_mid
    hdecay_frob_L
  have hP3 := intersection_terms_bound hn1 hd hDV (by omega) hDV_log hp0 hp12 hnp_ge1
    hk.le hε hε1 hδ_pos hδ_eps_int h8 hMm_ge1 hMm hsep_cancel h8_sqrt hδ_bound hdecay_int
    hdecay_frob_int
  have hP4 := left_shapes_well_conditioned hn1 hd hDV (by omega) (by omega) hDV_log hp0 hp12
    hnp_ge1 hk.le hε hε1 hδ_pos h8 hMm_ge1 hMm hsep_cancel h8_sqrt hWL_ge1 hWL hδ_bound'
    hδ_WL hdecay_left hdecay_frob_L
  have hP5 := truncation_error_bound hn1 hd hDV hd_le hC hp0 hp12 hnp_ge1 hk.le hε hε1 hBv_ge1
    h8 hMm_ge1 hMm h8_sqrt h8_cube hdecay_L hdecay_C
  dsimp only at hP5
  -- Pointwise union bound: if all 5 bad events fail, `renormalizedMomentMatrix` is PSD!
  set T_tot : ℝ :=
    ((1 / ε) * (B_v ^ (-(D_V : ℝ)) *
        (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d) +
      B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
        (2 * B_v * (n : ℝ)) ^ (3 * d)) +
    ((2 / ε) * (((8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ (C / 4) *
          (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d +
        ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) *
          (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d) +
      (2 * ((2 * d + 1 : ℕ) : ℝ) / ε) *
        (((Real.sqrt (2 * p)) ^ (C / 4) * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d +
         ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) *
           (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d))
  have hpt : ∀ ω : NonDiagEdge n → Bool,
      (if ¬ (renormalizedMomentMatrix n d D_V k p ω).PosSemidef then (1 : ℝ) else 0) ≤
        (if IsLocallySparse D_V 7 ω then (0 : ℝ) else 1) +
        (if (1 / 4 : ℝ) < matOpNorm (sparseAugDecompF0Nontrivial n d D_V C k p ω)
          then (1 : ℝ) else 0) +
        (if (1 / 4 : ℝ) < matOpNorm (∑ j ∈ Finset.Icc 1 (2 * d),
            ((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω)
          then (1 : ℝ) else 0) +
        (if ¬ LoewnerLe (((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
            (sparseAugLeftSumMatrix n d D_V k p ω * (sparseAugLeftSumMatrix n d D_V k p ω)ᵀ)
          then (1 : ℝ) else 0) +
        (if IsLocallySparse D_V 7 ω ∧
            T_tot < matOpNorm (augTruncErrorVerts n d D_V C k p ω +
              augTruncErrorEdges n d D_V C k p ω)
          then (1 : ℝ) else 0) := by
    intro ω
    by_cases h1 : IsLocallySparse D_V 7 ω
    · by_cases h2 : (1 / 4 : ℝ) < matOpNorm (sparseAugDecompF0Nontrivial n d D_V C k p ω)
      · split_ifs <;> norm_num
      · by_cases h3 : (1 / 4 : ℝ) < matOpNorm (∑ j ∈ Finset.Icc 1 (2 * d),
            ((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω)
        · split_ifs <;> norm_num
        · by_cases h4 : ¬ LoewnerLe (((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
              (sparseAugLeftSumMatrix n d D_V k p ω * (sparseAugLeftSumMatrix n d D_V k p ω)ᵀ)
          · split_ifs <;> norm_num
          · by_cases h5 : IsLocallySparse D_V 7 ω ∧
                T_tot < matOpNorm (augTruncErrorVerts n d D_V C k p ω +
                  augTruncErrorEdges n d D_V C k p ω)
            · split_ifs <;> norm_num
            · push Not at h2 h3 h4
              have h5' : matOpNorm (augTruncErrorVerts n d D_V C k p ω +
                  augTruncErrorEdges n d D_V C k p ω) ≤ T_tot := by
                by_contra hlt; push Not at hlt; exact h5 ⟨h1, hlt⟩
              have hPSD : (renormalizedMomentMatrix n d D_V k p ω).PosSemidef := by
                have hdec := sparse_ribbon_decomposition (d := d) (C := C) hkn_pos hp0 hp1 h1
                have hsum_split :
                    (∑ j ∈ Finset.range (2 * d + 1),
                      ((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω) =
                    indepProjMatrix n d ω + sparseAugDecompF0Nontrivial n d D_V C k p ω +
                      ∑ j ∈ Finset.Icc 1 (2 * d),
                        ((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω := by
                  have hrg : Finset.range (2 * d + 1) = insert 0 (Finset.Icc 1 (2 * d)) := by
                    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
                  rw [hrg, Finset.sum_insert (by simp), pow_zero, one_smul,
                    sparseAugDecompF_zero_split (by omega : d ≤ D_V)]
                rw [hsum_split, add_assoc (sparseAugLeftSumMatrix n d D_V k p ω * _ * _)] at hdec
                have hL_piR : sparseAugLeftSumMatrix n d D_V k p ω * indepProjMatrix n d ω =
                    sparseAugLeftSumMatrix n d D_V k p ω := by
                  rw [← augLeftSumMatrix_eq_sparse hp0 hp1 h1]
                  exact (augLeftSumMatrix_mul_pi n d D_V k p ω).2
                have hF0_pi : indepProjMatrix n d ω *
                      sparseAugDecompF0Nontrivial n d D_V C k p ω =
                      sparseAugDecompF0Nontrivial n d D_V C k p ω ∧
                    sparseAugDecompF0Nontrivial n d D_V C k p ω * indepProjMatrix n d ω =
                      sparseAugDecompF0Nontrivial n d D_V C k p ω :=
                  sparseAugDecompF0Nontrivial_mul_pi k p ω
                have hFi_pi : indepProjMatrix n d ω * (∑ j ∈ Finset.Icc 1 (2 * d),
                      ((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω) =
                      (∑ j ∈ Finset.Icc 1 (2 * d),
                        ((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω) ∧
                    (∑ j ∈ Finset.Icc 1 (2 * d),
                      ((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω) *
                      indepProjMatrix n d ω =
                      (∑ j ∈ Finset.Icc 1 (2 * d),
                        ((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω) := by
                  constructor
                  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [Matrix.mul_smul, ← augDecompF_eq_sparse hp0 hp1 h1,
                      (augDecompF_mul_pi n d D_V C j k p ω).1]
                  · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [Matrix.smul_mul, ← augDecompF_eq_sparse hp0 hp1 h1,
                      (augDecompF_mul_pi n d D_V C j k p ω).2]
                have hT_pi : indepProjMatrix n d ω * (augTruncErrorVerts n d D_V C k p ω +
                      augTruncErrorEdges n d D_V C k p ω) =
                      augTruncErrorVerts n d D_V C k p ω + augTruncErrorEdges n d D_V C k p ω ∧
                    (augTruncErrorVerts n d D_V C k p ω + augTruncErrorEdges n d D_V C k p ω) *
                      indepProjMatrix n d ω =
                      augTruncErrorVerts n d D_V C k p ω + augTruncErrorEdges n d D_V C k p ω := by
                  have hV := augTruncErrorVerts_mul_pi n d D_V C k p ω
                  have hE := augTruncErrorEdges_mul_pi n d D_V C k p ω
                  exact ⟨by rw [Matrix.mul_add, hV.1, hE.1], by rw [Matrix.add_mul, hV.2, hE.2]⟩
                exact posSemidef_of_decomp_bounds
                  (renormalizedMomentMatrix_isHermitian n d D_V k p ω)
                  hdec hL_piR hF0_pi hFi_pi hT_pi h2 h3 h4 (h5'.trans hT_le)
              simp only [hPSD, not_true_eq_false, ↓reduceIte]
              split_ifs <;> norm_num
    · split_ifs <;> norm_num
  have havg := Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le hpt
  rw [Cslib.BitString.bernoulliAverage_add, Cslib.BitString.bernoulliAverage_add,
    Cslib.BitString.bernoulliAverage_add, Cslib.BitString.bernoulliAverage_add] at havg
  have hP4' : Cslib.BitString.bernoulliAverage p (fun ω ↦
      if ¬ LoewnerLe (((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
          (sparseAugLeftSumMatrix n d D_V k p ω * (sparseAugLeftSumMatrix n d D_V k p ω)ᵀ)
      then (1 : ℝ) else 0) < 2 * ε :=
    lt_of_eq_of_lt
      (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _)) hP4
  have hP5' : Cslib.BitString.bernoulliAverage p (fun ω ↦
      if IsLocallySparse D_V 7 ω ∧
          T_tot < matOpNorm (augTruncErrorVerts n d D_V C k p ω +
            augTruncErrorEdges n d D_V C k p ω)
      then (1 : ℝ) else 0) < 4 * ε :=
    lt_of_eq_of_lt
      (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _)) hP5
  have hlt : Cslib.BitString.bernoulliAverage p (fun ω ↦
      if ¬ (renormalizedMomentMatrix n d D_V k p ω).PosSemidef then (1 : ℝ) else 0) <
      10 * ε + 5 / (n : ℝ) ^ 2 := by linarith
  exact lt_of_eq_of_lt
    (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _)) hlt

/-! ### Degree-`≤ 1` pseudoexpectation and trivial-regime Turán fallback -/

/-- Helper: every constraint `f ∈ indepSetConstraints G` has `q * f` of total degree `≥ 2`
whenever `q ≠ 0`. -/
private lemma totalDegree_mul_indepSetConstraint_ge_two {n : ℕ} (G : SimpleGraph (Fin n))
    {f q : MvPolynomial (Fin n) ℝ} (hf : f ∈ indepSetConstraints G) (hq : q ≠ 0) :
    2 ≤ (q * f).totalDegree := by
  classical
  rw [mem_indepSetConstraints_iff] at hf
  rcases hf with ⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩
  · have hsupp_ne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
    obtain ⟨m, hm, hm_max⟩ := Finset.exists_max_image q.support
      (fun s : Fin n →₀ ℕ ↦ s.sum fun _ k ↦ k) hsupp_ne
    have hcoeff_m : q.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    set m2 : Fin n →₀ ℕ := m + Finsupp.single v 2
    have hcoeff_qmul : (q * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)).coeff m2 = q.coeff m := by
      have hX2 : (MvPolynomial.X v : MvPolynomial (Fin n) ℝ) ^ 2 =
          MvPolynomial.monomial (Finsupp.single v 2) 1 := by
        rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add]
      have hsub_c : ∀ a b : MvPolynomial (Fin n) ℝ, (a - b).coeff m2 = a.coeff m2 - b.coeff m2 :=
        fun a b ↦ by
          have h1 : ((a - b) + b).coeff m2 = (a - b).coeff m2 + b.coeff m2 := by simp
          rw [sub_add_cancel] at h1
          linarith
      rw [mul_sub, hsub_c, hX2, MvPolynomial.X]
      have hc1 : (q * MvPolynomial.monomial (Finsupp.single v 2) (1 : ℝ)).coeff m2 =
          q.coeff m := by
        have h1 : q * MvPolynomial.monomial (Finsupp.single v 2) (1 : ℝ) =
            ∑ s ∈ q.support, MvPolynomial.monomial (s + Finsupp.single v 2) (q.coeff s) := by
          conv_lhs => rw [MvPolynomial.as_sum q]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [MvPolynomial.monomial_mul_monomial, mul_one]
        rw [h1, MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single m]
        · simp [m2]
        · intro s _ hsne
          rw [ite_eq_right]
          intro hEq; exact hsne (add_right_cancel hEq)
        · intro hnot; exact (hnot hm).elim
      have hc2 : (q * MvPolynomial.monomial (Finsupp.single v 1) (1 : ℝ)).coeff m2 = 0 := by
        have h1 : q * MvPolynomial.monomial (Finsupp.single v 1) (1 : ℝ) =
            ∑ s ∈ q.support, MvPolynomial.monomial (s + Finsupp.single v 1) (q.coeff s) := by
          conv_lhs => rw [MvPolynomial.as_sum q]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [MvPolynomial.monomial_mul_monomial, mul_one]
        rw [h1, MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [ite_eq_right]
        intro hEq
        have hdeg_s := hm_max s hs
        have hdeg_eq : (s + Finsupp.single v 1).sum (fun _ k ↦ k) =
            m2.sum (fun _ k ↦ k) := congrArg (fun t : Fin n →₀ ℕ ↦ t.sum fun _ k ↦ k) hEq
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl] at hdeg_eq
        dsimp only [m2] at hdeg_eq
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl] at hdeg_eq
        omega
      rw [hc1, hc2, sub_zero]
    have hm2_mem : m2 ∈ (q * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff_qmul]; exact hcoeff_m
    have hdeg_m2 : 2 ≤ m2.sum (fun _ k ↦ k) := by
      dsimp only [m2]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl]
      omega
    exact hdeg_m2.trans
      (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ k ↦ k) hm2_mem)
  · have hsupp_ne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
    obtain ⟨m, hm⟩ := hsupp_ne
    have hcoeff_m : q.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    set euv : Fin n →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
    set m2 : Fin n →₀ ℕ := m + euv
    have hXuv : (MvPolynomial.X u : MvPolynomial (Fin n) ℝ) * MvPolynomial.X v =
        MvPolynomial.monomial euv 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    have hc : (q * (MvPolynomial.X u * MvPolynomial.X v)).coeff m2 = q.coeff m := by
      rw [hXuv]
      have h1 : q * MvPolynomial.monomial euv (1 : ℝ) =
          ∑ s ∈ q.support, MvPolynomial.monomial (s + euv) (q.coeff s) := by
        conv_lhs => rw [MvPolynomial.as_sum q]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [MvPolynomial.monomial_mul_monomial, mul_one]
      rw [h1, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single m]
      · simp [m2]
      · intro s _ hsne
        rw [ite_eq_right]
        intro hEq; exact hsne (add_right_cancel hEq)
      · intro hnot; exact (hnot hm).elim
    have hm2_mem : m2 ∈ (q * (MvPolynomial.X u * MvPolynomial.X v)).support := by
      rw [MvPolynomial.mem_support_iff, hc]; exact hcoeff_m
    have heuv_deg : euv.sum (fun _ k ↦ k) = 2 := by
      dsimp only [euv]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    have hdeg_m2 : 2 ≤ m2.sum (fun _ k ↦ k) := by
      dsimp only [m2]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), heuv_deg]
      omega
    exact hdeg_m2.trans
      (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ k ↦ k) hm2_mem)

/-- Unconditional degree-`≤ 1` pseudoexpectation for `indepSetConstraints G` achieving any
prescribed linear objective value `val : ℝ` (for `1 ≤ n`), built as an affine combination of
empty-set and singleton evaluations. -/
noncomputable def pseudoExpectation_deg_le_one {n D_SoS : ℕ} (hn : 1 ≤ n) (hD : D_SoS ≤ 1)
    (G : SimpleGraph (Fin n)) (val : ℝ) :
    Cslib.Logic.PL.SOS.PseudoExpectation (indepSetConstraints G) D_SoS where
  toLinearMap :=
    let E0 := pseudoExpectationOfIndepSet (G := (⊥ : SimpleGraph (Fin n))) (D := D_SoS) ∅
      (by simp)
    let Ev : Fin n → Cslib.Logic.PL.SOS.PseudoExpectation
        (indepSetConstraints (⊥ : SimpleGraph (Fin n))) D_SoS := fun v ↦
      pseudoExpectationOfIndepSet {v} (by simp)
    (1 - val) • E0.toLinearMap + (val / (n : ℝ)) • ∑ v : Fin n, (Ev v).toLinearMap
  map_one := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    dsimp only
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
      Cslib.Logic.PL.SOS.PseudoExpectation.map_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hn0]; ring
  map_sq_nonneg := by
    intro s hs
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hs0 : s.totalDegree = 0 := by omega
    have hs_eq : s = MvPolynomial.C (s.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hs0
    have hsq : s ^ 2 = ((s.coeff 0) ^ 2) • (1 : MvPolynomial (Fin n) ℝ) := by
      conv_lhs => rw [hs_eq]
      rw [← map_pow, Algebra.smul_def, mul_one]; rfl
    rw [hsq, map_smul, smul_eq_mul]
    have hone : ((1 - val) • (pseudoExpectationOfIndepSet (G := (⊥ : SimpleGraph (Fin n)))
          (D := D_SoS) ∅ (by simp)).toLinearMap +
        (val / (n : ℝ)) • ∑ v : Fin n, (pseudoExpectationOfIndepSet
          (G := (⊥ : SimpleGraph (Fin n))) (D := D_SoS) {v} (by simp)).toLinearMap) 1 = 1 := by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
        Cslib.Logic.PL.SOS.PseudoExpectation.map_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hn0]; ring
    rw [hone, mul_one]
    exact sq_nonneg _
  map_mul_eq_zero := by
    intro f hf q hdeg
    have hq0 : q = 0 := by
      by_contra hne
      have hge := totalDegree_mul_indepSetConstraint_ge_two G hf hne
      omega
    rw [hq0, zero_mul, map_zero]

/-- Objective value of `pseudoExpectation_deg_le_one` equals `val`. -/
theorem pseudoExpectation_deg_le_one_objective {n D_SoS : ℕ} (hn : 1 ≤ n) (hD : D_SoS ≤ 1)
    (G : SimpleGraph (Fin n)) (val : ℝ) :
    (pseudoExpectation_deg_le_one hn hD G val).toLinearMap (indepSetObjective n) = val := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change ((1 - val) • (pseudoExpectationOfIndepSet (G := (⊥ : SimpleGraph (Fin n)))
        (D := D_SoS) ∅ (by simp)).toLinearMap +
      (val / (n : ℝ)) • ∑ v : Fin n, (pseudoExpectationOfIndepSet
        (G := (⊥ : SimpleGraph (Fin n))) (D := D_SoS) {v} (by simp)).toLinearMap)
      (indepSetObjective n) = val
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
    pseudoExpectationOfIndepSet_objective, Finset.card_empty, Finset.card_singleton, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp [hn0]

/-- Number of edges of `edgeBoolEquiv n ω` equals the number of `true` coordinates of `ω`. -/
theorem edgeFinset_card_edgeBoolEquiv (n : ℕ) (ω : NonDiagEdge n → Bool)
    [Fintype (edgeBoolEquiv n ω).edgeSet] :
    (edgeBoolEquiv n ω).edgeFinset.card =
      (Finset.univ.filter fun e : NonDiagEdge n ↦ ω e = true).card := by
  classical
  refine Finset.card_bij (fun e he ↦ (⟨e, (edgeBoolEquiv n ω).not_isDiag_of_mem_edgeSet
      (SimpleGraph.mem_edgeFinset.mp he)⟩ : NonDiagEdge n)) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (edgeBoolEquiv_mem_edgeSet n ω ⟨e, _⟩).mp (SimpleGraph.mem_edgeFinset.mp he)
  · intro e₁ _ e₂ _ hEq; exact congrArg Subtype.val hEq
  · intro e he
    have hmem : e.1 ∈ (edgeBoolEquiv n ω).edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr
        ((edgeBoolEquiv_mem_edgeSet n ω e).mpr (Finset.mem_filter.mp he).2)
    exact ⟨e.1, hmem, Subtype.ext rfl⟩

/-- Exponential-Markov concentration for the edge count of `G(n, p)`:
for `n ≥ 1`, `0 < p ≤ 1 / 2`, and `d_deg = n * p ≥ 1`, the probability that `edgeBoolEquiv n ω`
has at least `2 * n * d_deg` edges is at most `1 / (n * d_deg)`. -/
theorem prob_card_edges_ge_two_mul_n_d_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) :
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      @ite ℝ (2 * (n : ℝ) * ((n : ℝ) * p) ≤
          ((@SimpleGraph.edgeFinset _ (edgeBoolEquiv n ω) (Fintype.ofFinite _)).card : ℝ))
        (Classical.propDecidable _) (1 : ℝ) 0) ≤ 1 / ((n : ℝ) * ((n : ℝ) * p)) := by
  classical
  have hp1 : p ≤ 1 := by linarith
  set d_deg : ℝ := (n : ℝ) * p
  have hmgf : Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      Real.exp ((edgeBoolEquiv n ω).edgeFinset.card : ℝ)) ≤
      Real.exp ((n : ℝ) * d_deg) := by
    have hprod : ∀ ω : NonDiagEdge n → Bool,
        Real.exp ((edgeBoolEquiv n ω).edgeFinset.card : ℝ) =
          ∏ e : NonDiagEdge n, if ω e then Real.exp 1 else (1 : ℝ) := fun ω ↦ by
      rw [edgeFinset_card_edgeBoolEquiv, ← Finset.prod_filter, Finset.prod_const,
        ← Real.exp_nat_mul, mul_one]
    simp_rw [hprod]
    rw [bernoulliAverage_prod_factor (f := fun (_ : NonDiagEdge n) b ↦
      if b then Real.exp 1 else (1 : ℝ))]
    have hfac : (1 - p) * (1 : ℝ) + p * Real.exp 1 ≤ Real.exp (p * (Real.exp 1 - 1)) := by
      have := Real.add_one_le_exp (p * (Real.exp 1 - 1))
      linarith
    have hcard_E : (Fintype.card (NonDiagEdge n) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have h1 : Fintype.card (NonDiagEdge n) = n.choose 2 := by
        have := card_edgesInside (Finset.univ : Finset (Fin n))
        have hEq : edgesInside (Finset.univ : Finset (Fin n)) = Finset.univ := by
          ext e; simp [mem_edgesInside]
        rw [hEq, Finset.card_univ, Finset.card_univ, Fintype.card_fin] at this
        exact this
      rw [h1, Nat.choose_two_right]
      have h2 : (n * (n - 1) / 2 : ℕ) * 2 ≤ n * n := by
        calc (n * (n - 1) / 2) * 2 ≤ n * (n - 1) := Nat.div_mul_le_self _ 2
          _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      have h2R : ((n * (n - 1) / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h2
      linarith [sq (n : ℝ)]
    have hexp1 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
    have hfac_nn : 0 ≤ (1 - p) * (1 : ℝ) + p * Real.exp 1 := by
      have : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith
    calc ∏ _e : NonDiagEdge n, ((1 - p) * (1 : ℝ) + p * Real.exp 1)
        = ((1 - p) * (1 : ℝ) + p * Real.exp 1) ^ Fintype.card (NonDiagEdge n) := by
          rw [Finset.prod_const, Finset.card_univ]
      _ ≤ (Real.exp (p * (Real.exp 1 - 1))) ^ Fintype.card (NonDiagEdge n) :=
          pow_le_pow_left₀ hfac_nn hfac _
      _ = Real.exp ((Fintype.card (NonDiagEdge n) : ℝ) * (p * (Real.exp 1 - 1))) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((n : ℝ) * d_deg) := by
          refine Real.exp_le_exp.mpr ?_
          have hnn : 0 ≤ p * (Real.exp 1 - 1) :=
            mul_nonneg hp0.le (by linarith [Real.add_one_le_exp (1 : ℝ)])
          calc (Fintype.card (NonDiagEdge n) : ℝ) * (p * (Real.exp 1 - 1))
              ≤ ((n : ℝ) ^ 2 / 2) * (p * (Real.exp 1 - 1)) :=
                mul_le_mul_of_nonneg_right hcard_E hnn
            _ ≤ ((n : ℝ) ^ 2 / 2) * (p * 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp1 hp0.le) (by positivity)
            _ = (n : ℝ) * d_deg := by dsimp only [d_deg]; ring
  have hpt : ∀ ω : NonDiagEdge n → Bool,
      (if 2 * (n : ℝ) * d_deg ≤ ((edgeBoolEquiv n ω).edgeFinset.card : ℝ) then (1 : ℝ) else 0) ≤
        Real.exp (-(2 * (n : ℝ) * d_deg)) *
          Real.exp ((edgeBoolEquiv n ω).edgeFinset.card : ℝ) := fun ω ↦ by
    by_cases hge : 2 * (n : ℝ) * d_deg ≤ ((edgeBoolEquiv n ω).edgeFinset.card : ℝ)
    · rw [ite_eq_left hge, ← Real.exp_add]
      exact (Real.exp_zero).symm.le.trans (Real.exp_le_exp.mpr (by linarith))
    · rw [ite_eq_right hge]; positivity
  have hcard_eq : ∀ ω : NonDiagEdge n → Bool,
      (@SimpleGraph.edgeFinset _ (edgeBoolEquiv n ω) (Fintype.ofFinite _)).card =
      (edgeBoolEquiv n ω).edgeFinset.card := fun ω ↦
    congrArg Finset.card (by ext e; simp)
  calc _ = Cslib.BitString.bernoulliAverage p (fun ω ↦
            if 2 * (n : ℝ) * d_deg ≤ ((edgeBoolEquiv n ω).edgeFinset.card : ℝ)
            then (1 : ℝ) else 0) := by
          congr 1; funext ω; simp [hcard_eq]
    _ ≤ Cslib.BitString.bernoulliAverage p (fun ω ↦
            Real.exp (-(2 * (n : ℝ) * d_deg)) *
              Real.exp ((edgeBoolEquiv n ω).edgeFinset.card : ℝ)) :=
          Cslib.BitString.bernoulliAverage_mono hp0.le hp1 hpt
    _ = Real.exp (-(2 * (n : ℝ) * d_deg)) *
          Cslib.BitString.bernoulliAverage p (fun ω ↦
            Real.exp ((edgeBoolEquiv n ω).edgeFinset.card : ℝ)) :=
          Cslib.BitString.bernoulliAverage_const_mul _ _ _
    _ ≤ Real.exp (-(2 * (n : ℝ) * d_deg)) * Real.exp ((n : ℝ) * d_deg) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
    _ = Real.exp (-((n : ℝ) * d_deg)) := by rw [← Real.exp_add]; congr 1; ring
    _ = (Real.exp ((n : ℝ) * d_deg))⁻¹ := Real.exp_neg _
    _ ≤ ((n : ℝ) * d_deg)⁻¹ := by
          have hpos : 0 < (n : ℝ) * d_deg := by
            have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            positivity
          refine inv_anti₀ hpos ?_
          linarith [Real.add_one_le_exp ((n : ℝ) * d_deg)]
    _ = 1 / ((n : ℝ) * d_deg) := by rw [one_div]

/-- Trivial-regime Turán fallback: whenever `k ≤ n / (8 * (n * p))` (with `n ≥ 1`, `0 < p ≤ 1 / 2`,
`n * p ≥ 1`), with failure probability at most `1 / (n * (n * p))` there exists an actual
independent set yielding a degree-`D_SoS` pseudoexpectation of objective value at least `k`. -/
theorem prob_trivial_regime_lower_bound {n D_SoS : ℕ} (hn : 1 ≤ n) {k p : ℝ}
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk_triv : k ≤ (n : ℝ) / (8 * ((n : ℝ) * p))) :
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      @ite ℝ (¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
          (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
          k ≤ E.toLinearMap (indepSetObjective n))
        (Classical.propDecidable _) (1 : ℝ) 0) ≤ 1 / ((n : ℝ) * ((n : ℝ) * p)) := by
  classical
  have hp1 : p ≤ 1 := by linarith
  have hpt : ∀ ω : NonDiagEdge n → Bool,
      (if ¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
          (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
          k ≤ E.toLinearMap (indepSetObjective n)
        then (1 : ℝ) else 0) ≤
      (if 2 * (n : ℝ) * ((n : ℝ) * p) ≤ ((edgeBoolEquiv n ω).edgeFinset.card : ℝ)
        then (1 : ℝ) else 0) := by
    intro ω
    by_cases hge : 2 * (n : ℝ) * ((n : ℝ) * p) ≤ ((edgeBoolEquiv n ω).edgeFinset.card : ℝ)
    · split_ifs <;> norm_num
    · push Not at hge
      obtain ⟨S, hS, hturan⟩ := exists_indepSet_turan (edgeBoolEquiv n ω)
      have hex : ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
          (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
          k ≤ E.toLinearMap (indepSetObjective n) := by
        refine ⟨pseudoExpectationOfIndepSet S hS, ?_⟩
        rw [pseudoExpectationOfIndepSet_objective]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hden_le : 2 * ((edgeBoolEquiv n ω).edgeFinset.card : ℝ) + (n : ℝ) ≤
            8 * (n : ℝ) * ((n : ℝ) * p) := by nlinarith
        have hden_pos : 0 < 2 * ((edgeBoolEquiv n ω).edgeFinset.card : ℝ) + (n : ℝ) := by
          positivity
        calc k ≤ (n : ℝ) / (8 * ((n : ℝ) * p)) := hk_triv
          _ = (n : ℝ) ^ 2 / (8 * (n : ℝ) * ((n : ℝ) * p)) := by field_simp [hn_pos.ne']
          _ ≤ (n : ℝ) ^ 2 / (2 * ((edgeBoolEquiv n ω).edgeFinset.card : ℝ) + (n : ℝ)) :=
              div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
          _ ≤ (S.card : ℝ) := hturan
      rw [ite_eq_right (not_not.mpr hex), ite_eq_right (not_le.mpr hge)]
  calc _ = Cslib.BitString.bernoulliAverage p (fun ω ↦
            if ¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
                (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
                k ≤ E.toLinearMap (indepSetObjective n)
            then (1 : ℝ) else 0) := by
          congr 1; funext ω
          exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _)
    _ ≤ Cslib.BitString.bernoulliAverage p (fun ω ↦
          if 2 * (n : ℝ) * ((n : ℝ) * p) ≤ ((edgeBoolEquiv n ω).edgeFinset.card : ℝ)
          then (1 : ℝ) else 0) := Cslib.BitString.bernoulliAverage_mono hp0.le hp1 hpt
    _ = Cslib.BitString.bernoulliAverage p (fun ω ↦
          if 2 * (n : ℝ) * ((n : ℝ) * p) ≤
              ((@SimpleGraph.edgeFinset _ (edgeBoolEquiv n ω) (Fintype.ofFinite _)).card : ℝ)
          then (1 : ℝ) else 0) := by
          congr 1; funext ω
          have hc : (edgeBoolEquiv n ω).edgeFinset.card =
              (@SimpleGraph.edgeFinset _ (edgeBoolEquiv n ω) (Fintype.ofFinite _)).card :=
            congrArg Finset.card (by ext e; simp)
          simp [hc]
    _ ≤ 1 / ((n : ℝ) * ((n : ℝ) * p)) := prob_card_edges_ge_two_mul_n_d_le hn hp0 hp12

end Papers.arxiv_2111_09250
