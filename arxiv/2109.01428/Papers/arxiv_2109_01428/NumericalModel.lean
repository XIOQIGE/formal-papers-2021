module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sana Ben Abdallah, Dhafer Saidane, Mihaly
   Petreczky, "Application of robust control for CSR formalization and stakeholders interest",
   arXiv:2109.01428 (arXiv:2109.01428v1), https://arxiv.org/abs/2109.01428. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.GameTheory.Basic
public import Papers.arxiv_2109_01428.Basic
public import Papers.arxiv_2109_01428.Defs
public import Papers.arxiv_2109_01428.LMISynthesis
public import Papers.arxiv_2109_01428.NumericalData
public import Papers.arxiv_2109_01428.ParetoTaxNash

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Numerical Banking Model Verification and Section 4 / Appendix B Results for `arXiv:2109.01428`

Verification of the 5-state, 1-input, 3-stakeholder banking case study in Section 4 and
Appendix B of Abdallah, Saidane, and Petreczky (`arXiv:2109.01428`, `arXiv:2109.01428v1`):

1. **Equilibrium verification**: `bankX0` and `bankU0` satisfy `IsEquilibriumPoint` with
   `bankHExact`, while `bankHPaper ≠ bankHExact` due to rounding (`¬ IsEquilibriumPoint` for
   `bankHPaper`).
2. **Ellipsoidal safety region and feedback saturation**: Schur-complement bounds from
   `bankStateBlkVal0_posDef`..`bankStateBlkVal4_posDef` and `bankInputBlkVal_posDef` yield
   `openEllipsoid bankX0 bankQ ⊆ boxDomain bankStateBoxPct`, `|-(bankK *ᵥ (x - bankX0)) 0| < 10`,
   closed-loop stability/invariance/robust sustainability under the relaxed input box
   `bankInputBoxRelaxed`, membership of `bankX0` and `bankX0In` in `openEllipsoid bankX0 bankQ`,
   non-membership of `bankX0Out`, and input saturation of `satFeedback` at `bankX0In` under the
   paper's `bankInputBoxPct`.
3. **Agent utility Nash equilibrium**: `bankX0.ofLp` is a global pure Nash equilibrium of
   `quadAgentUtility bankA bankB bankHExact 1 bankU0` (`Table num:classical_inter`).
4. **SAUF and MAUF evaluations**: certified Taylor bounds via `Real.exp_bound` show
   `bankMAUF i bankX0 bankU0 ≥ 0.7` for all three stakeholders under the unswapped SAUFs, whereas
   the literal `(770)`–`(771)` swap yields `bankMAUFPaper 2 bankX0 bankU0 < 0.55`.
5. **Appendix B.2 piecewise-linear / piecewise-quadratic discrepancies**: repaired interpolation
   formulas for `\eqref{pl:approx:eq-1}`–`\eqref{pl:approx:eq2}`, emptiness of the literal
   `r_{k,j}` cells, and verification that `Q_{1,1}, H_{1,1}, g_{1,1}` are centered at `(0, 0)`
   (`≈ 0.4958`) rather than `(bankX0, bankU0)` (`≈ 0.7010`).

## Main declarations

- `Papers.arxiv_2109_01428.bank_equilibrium_with_hExact`, `bankHPaper_ne_bankHExact`.
- `Papers.arxiv_2109_01428.bank_openEllipsoid_subset_boxDomain`,
  `Papers.arxiv_2109_01428.bank_safetyRegion_guarantees`,
  `Papers.arxiv_2109_01428.bank_remark1_robust_sustainability`.
- `Papers.arxiv_2109_01428.bank_X0_mem_openEllipsoid`, `bank_X0In_mem_openEllipsoid`,
  `bank_X0Out_not_mem_openEllipsoid`, `bank_X0In_feedback_saturates`.
- `Papers.arxiv_2109_01428.bank_agent_nash_equilibrium`.
- `Papers.arxiv_2109_01428.bankSAUF`, `bankMAUF`, `bankSAUFPaper`, `bankMAUFPaper`,
  `bank_mauf_at_equilibrium`, `bank_mauf_paper_swap_below_threshold`.
- `Papers.arxiv_2109_01428.bankPLSlope`, `bankPLIntercept`, `bankPLInterp`,
  `bankPLInterp_knots`, `bankPaperCell_empty`, `bank_q11_centered_at_origin`.

## Source correspondence

- `ManuscriptArxiv.tex` (`arXiv:2109.01428v1`):
  - Section 4.1 (`\eqref{util_num2}`–`\eqref{util_num3}`), Table `num:classical_inter`.
  - Section 4.2 and Appendix B (`Tables 1--8`, `\eqref{pl:approx:eq-1}`–`\eqref{pl:approx:eq2}`).

## Formalization notes

Documents and formalizes the Section 4 and Appendix B discrepancies (`h_paper` vs `h_exact`, input
saturation at `bankX0In` from `\eqref{lmi3.2}`, `g_5`/`g_6` swap, `\eqref{pl:approx:eq-1}`–
`\eqref{pl:approx:eq2}` sign/indexing/symmetrization discrepancies, and `(0,0)`-centered `Q_{1,1}`).
-/

public section

namespace Papers.arxiv_2109_01428

open Filter Set
open scoped Matrix InnerProductSpace Topology

/-! ### Section 1: Equilibrium Verification and Table 3 Offset Discrepancy -/

section EquilibriumCheck

/-- `bankX0` lies in the percentage state box `bankStateBoxPct`. -/
theorem bankX0_mem_boxDomain : bankX0 ∈ boxDomain bankStateBoxPct := by
  intro i
  fin_cases i <;> simp [bankX0_def, bankStateBoxPct_def] <;> norm_num

/-- `bankU0` lies in the percentage input box `bankInputBoxPct`. -/
theorem bankU0_mem_boxDomain : bankU0 ∈ boxDomain bankInputBoxPct := by
  intro i
  fin_cases i
  simp [bankU0_def, bankInputBoxPct_def]
  norm_num

/-- `(bankX0, bankU0)` is an exact equilibrium point for `(bankA, bankB, bankHExact)`. -/
theorem bank_equilibrium_with_hExact :
    IsEquilibriumPoint bankStateBoxPct bankInputBoxPct bankA bankB bankHExact bankX0 bankU0 := by
  rw [bankHExact_def]
  exact isEquilibriumPoint_of_h_eq_sub bankX0_mem_boxDomain bankU0_mem_boxDomain

/-- Explicit affine fixed-point identity `bankA *ᵥ bankX0.ofLp + bankB *ᵥ bankU0.ofLp +
bankHExact.ofLp = bankX0.ofLp`. -/
theorem bank_affine_eq_at_equilibrium :
    bankA *ᵥ bankX0.ofLp + bankB *ᵥ bankU0.ofLp + bankHExact.ofLp = bankX0.ofLp := by
  ext i
  rw [bankHExact_def]; simp

/-- The rounded offset vector `bankHPaper` differs from `bankHExact` (and thus does not satisfy
the exact equilibrium equation `x_0 = A x_0 + B u_0 + h`). -/
theorem bankHPaper_ne_bankHExact : bankHPaper ≠ bankHExact := by
  intro hEq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) hEq
  rw [bankHPaper_def, bankHExact_def, bankA_def, bankB_def,
    bankX0_def, bankU0_def, rowMat5_def] at h0
  simp only [PiLp.sub_apply, Matrix.cons_val_zero] at h0
  norm_num at h0

/-- Using the printed rounded offset `bankHPaper`, `(bankX0, bankU0)` fails the exact equilibrium
equation `bankX0 = bankA * bankX0 + bankB * bankU0 + bankHPaper`. -/
theorem bank_paper_h_not_equilibrium :
    ¬ IsEquilibriumPoint bankStateBoxPct bankInputBoxPct bankA bankB bankHPaper bankX0 bankU0 := by
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) heq.2.2
  rw [bankHPaper_def, bankA_def, bankB_def, bankX0_def, bankU0_def, rowMat5_def] at h0
  simp only [PiLp.add_apply, Matrix.cons_val_zero] at h0
  norm_num at h0

/-- Rescaling `(bankX0, bankU0)` from percentage units by `1 / 100` places both vectors inside the
raw unit-scale boxes `bankStateBoxRaw` and `bankInputBoxRaw`. -/
theorem bank_rawBox_equilibrium_scaled :
    (1 / 100 : ℝ) • bankX0 ∈ boxDomain bankStateBoxRaw ∧
    (1 / 100 : ℝ) • bankU0 ∈ boxDomain bankInputBoxRaw := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp [bankX0_def, bankStateBoxRaw_def] <;> norm_num
  · fin_cases j; simp [bankU0_def, bankInputBoxRaw_def]; norm_num

/-- All entries of the expert opinion matrices `bankAhat` and `bankBhat` lie in `[-1, 1]`, and the
printed rescaled matrices `bankA`, `bankB` satisfy the diagonal similarity relations
`T_i A_{i,j} ≈ 0.5 \hat{A}_{i,j} T_j` (within `5 × 10⁻³`) and `T_i B_{i,0} ≈ \hat{B}_{i,0}`
(within `10⁻³`) for `bankT5`. -/
theorem bank_expert_rescaling_bounds :
    (∀ i j, bankAhat i j ∈ Icc (-1 : ℝ) 1) ∧
    (∀ i j, bankBhat i j ∈ Icc (-1 : ℝ) 1) ∧
    (∀ i j, |bankT5 i * bankA i j - (1 / 2 : ℝ) * bankAhat i j * bankT5 j| < 5e-3) ∧
    (∀ i, |bankT5 i * bankB i 0 - bankBhat i 0| < 1e-3) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [bankAhat_def, rowMat5_def] <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp [bankBhat_def] <;> norm_num
  · fin_cases i <;> fin_cases j <;>
      simp [bankT5_def, bankA_def, bankAhat_def, rowMat5_def] <;> norm_num
  · fin_cases i <;>
      simp [bankT5_def, bankB_def, bankBhat_def] <;> norm_num

end EquilibriumCheck

/-! ### Section 2: Safe Ellipsoid Bounds, Initial States, and Input Saturation -/

section EllipsoidAndControl

private def fin5SumUnitEquiv : Fin 5 ⊕ Unit ≃ Fin 6 where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ 5)
  invFun i := if h : i.val < 5 then Sum.inl ⟨i.val, h⟩ else Sum.inr ()
  left_inv
    | Sum.inl i => by simp
    | Sum.inr () => by simp
  right_inv i := by fin_cases i <;> simp

private lemma fin5SumUnitEquiv_inl (i : Fin 5) :
    fin5SumUnitEquiv (Sum.inl i) = Fin.castSucc i := rfl

private lemma fin5SumUnitEquiv_inr (u : Unit) :
    fin5SumUnitEquiv (Sum.inr u) = 5 := rfl

private lemma abs_dotProduct_lt_of_fromBlocks_QInv_posDef {M : Matrix (Fin 6) (Fin 6) ℝ}
    {v : Fin 5 → ℝ} {μ : ℝ} (hμ : 0 < μ) (hM : M.PosDef)
    (hblk : M.submatrix fin5SumUnitEquiv fin5SumUnitEquiv =
      Matrix.fromBlocks bankQInv (Matrix.replicateCol Unit v)
        (Matrix.replicateRow Unit v) (μ ^ 2 • (1 : Matrix Unit Unit ℝ)))
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ openEllipsoid bankX0 bankQ) :
    |v ⬝ᵥ (x - bankX0).ofLp| < μ := by
  have hSubPos : (Matrix.fromBlocks bankQInv (Matrix.replicateCol Unit v)
      (Matrix.replicateRow Unit v) (μ ^ 2 • (1 : Matrix Unit Unit ℝ))).PosDef := by
    rw [← hblk]
    exact hM.submatrix fin5SumUnitEquiv.injective
  let D : Matrix Unit Unit ℝ := μ ^ 2 • (1 : Matrix Unit Unit ℝ)
  have hD : D.PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hμ)
  let _ : Invertible D := hD.isUnit.invertible
  have hDinv : D⁻¹ = (μ ^ 2)⁻¹ • (1 : Matrix Unit Unit ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [D]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (sq_pos_of_pos hμ).ne', one_smul]
  have hSchurSemidef : (bankQInv - Matrix.replicateCol Unit v * D⁻¹ *
      (Matrix.replicateCol Unit v)ᴴ).PosSemidef := by
    rw [← Matrix.PosDef.fromBlocks₂₂ bankQInv (Matrix.replicateCol Unit v) hD]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_replicateCol]
    exact hSubPos.posSemidef
  let z : Fin 5 → ℝ := (x - bankX0).ofLp
  have hnonneg : 0 ≤ z ⬝ᵥ (bankQInv - Matrix.replicateCol Unit v * D⁻¹ *
      (Matrix.replicateCol Unit v)ᴴ) *ᵥ z := by
    simpa only [star_trivial] using hSchurSemidef.dotProduct_mulVec_nonneg z
  have hquad : z ⬝ᵥ (Matrix.replicateCol Unit v * D⁻¹ *
      (Matrix.replicateCol Unit v)ᴴ) *ᵥ z = (μ ^ 2)⁻¹ * (v ⬝ᵥ z) ^ 2 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_replicateCol, hDinv]
    have hmul : Matrix.replicateCol Unit v * ((μ ^ 2)⁻¹ • (1 : Matrix Unit Unit ℝ)) *
        Matrix.replicateRow Unit v =
        (μ ^ 2)⁻¹ • (Matrix.replicateCol Unit v * Matrix.replicateRow Unit v) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hmul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hrow : Matrix.replicateRow Unit v *ᵥ z = fun _ ↦ v ⬝ᵥ z := by
      ext ⟨⟩
      simp [Matrix.mulVec, dotProduct]
    have hcol : z ᵥ* Matrix.replicateCol Unit v = fun _ ↦ z ⬝ᵥ v := by
      ext ⟨⟩
      simp [Matrix.vecMul, dotProduct]
    have hcomm : z ⬝ᵥ v = v ⬝ᵥ z := dotProduct_comm z v
    rw [hrow, hcol, hcomm]
    simp only [dotProduct, Fintype.sum_unique, sq]
  rw [Matrix.sub_mulVec, dotProduct_sub, hquad] at hnonneg
  have hx_lt : z ⬝ᵥ bankQInv *ᵥ z < 1 := by
    rw [← bankQ_inv]
    exact mem_openEllipsoid_iff_dotProduct.mp hx
  have hsq_inv : (μ ^ 2)⁻¹ * (v ⬝ᵥ z) ^ 2 < 1 := by linarith
  have hsq : (v ⬝ᵥ z) ^ 2 < μ ^ 2 := by
    have h1 := mul_lt_mul_of_pos_left hsq_inv (sq_pos_of_pos hμ)
    rw [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hμ).ne', one_mul, mul_one] at h1
    exact h1
  have habs : |v ⬝ᵥ z| < |μ| := sq_lt_sq.mp hsq
  rwa [abs_of_pos hμ] at habs

private noncomputable def bankStateBlkVal (i : Fin 5) : Matrix (Fin 6) (Fin 6) ℝ :=
  ![bankStateBlkVal0, bankStateBlkVal1, bankStateBlkVal2, bankStateBlkVal3, bankStateBlkVal4] i

private lemma stateBlkVal_submatrix (i : Fin 5) :
    (bankStateBlkVal i).submatrix fin5SumUnitEquiv fin5SumUnitEquiv =
      Matrix.fromBlocks bankQInv (Matrix.replicateCol Unit (Pi.single i (1 : ℝ)))
        (Matrix.replicateRow Unit (Pi.single i (1 : ℝ)))
        (bankStateMargins i ^ 2 • (1 : Matrix Unit Unit ℝ)) := by
  fin_cases i
  all_goals
    ext (a | ⟨⟩) (b | ⟨⟩)
    · fin_cases a <;> fin_cases b <;>
        simp [fin5SumUnitEquiv_inl, bankStateBlkVal, bankStateBlkVal0_def, bankStateBlkVal1_def,
          bankStateBlkVal2_def, bankStateBlkVal3_def, bankStateBlkVal4_def, bankQInv_def,
          rowMat5_def, rowMat6_def]
    · fin_cases a <;>
        simp [fin5SumUnitEquiv_inl, fin5SumUnitEquiv_inr, bankStateBlkVal, bankStateBlkVal0_def,
          bankStateBlkVal1_def, bankStateBlkVal2_def, bankStateBlkVal3_def, bankStateBlkVal4_def,
          rowMat6_def]
    · fin_cases b <;>
        simp [fin5SumUnitEquiv_inl, fin5SumUnitEquiv_inr, bankStateBlkVal, bankStateBlkVal0_def,
          bankStateBlkVal1_def, bankStateBlkVal2_def, bankStateBlkVal3_def, bankStateBlkVal4_def,
          rowMat6_def]
    · simp [fin5SumUnitEquiv_inr, bankStateBlkVal, bankStateBlkVal0_def, bankStateBlkVal1_def,
        bankStateBlkVal2_def, bankStateBlkVal3_def, bankStateBlkVal4_def, bankStateMargins_def,
        rowMat6_def]
      norm_num

/-- Every point `x ∈ openEllipsoid bankX0 bankQ` satisfies `|x i - bankX0 i| < bankStateMargins i`
for all `i : Fin 5`. -/
theorem bank_openEllipsoid_coord_bound {x : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ openEllipsoid bankX0 bankQ) (i : Fin 5) :
    |x i - bankX0 i| < bankStateMargins i := by
  have hpos : (bankStateBlkVal i).PosDef := by
    fin_cases i
    · exact bankStateBlkVal0_posDef
    · exact bankStateBlkVal1_posDef
    · exact bankStateBlkVal2_posDef
    · exact bankStateBlkVal3_posDef
    · exact bankStateBlkVal4_posDef
  have hμ : 0 < bankStateMargins i := by
    fin_cases i <;> simp [bankStateMargins_def] <;> norm_num
  have hbd := abs_dotProduct_lt_of_fromBlocks_QInv_posDef hμ hpos (stateBlkVal_submatrix i) hx
  simpa [dotProduct, Pi.single_apply] using hbd

/-- The ellipsoidal safe set `openEllipsoid bankX0 bankQ` is contained in `boxDomain
bankStateBoxPct`. -/
theorem bank_openEllipsoid_subset_boxDomain :
    openEllipsoid bankX0 bankQ ⊆ boxDomain bankStateBoxPct := by
  intro x hx i
  have hbd := abs_lt.mp (bank_openEllipsoid_coord_bound hx i)
  fin_cases i <;>
    simp [bankX0_def, bankStateMargins_def, bankStateBoxPct_def] at hbd ⊢
  all_goals constructor <;> linarith

private lemma inputBlkVal_submatrix :
    bankInputBlkVal.submatrix fin5SumUnitEquiv fin5SumUnitEquiv =
      Matrix.fromBlocks bankQInv (Matrix.replicateCol Unit (bankK 0))
        (Matrix.replicateRow Unit (bankK 0))
        ((10 : ℝ) ^ 2 • (1 : Matrix Unit Unit ℝ)) := by
  ext (a | ⟨⟩) (b | ⟨⟩)
  · fin_cases a <;> fin_cases b <;>
      simp [fin5SumUnitEquiv_inl, bankInputBlkVal_def, bankQInv_def, rowMat5_def, rowMat6_def]
  · fin_cases a <;>
      simp [fin5SumUnitEquiv_inl, fin5SumUnitEquiv_inr, bankInputBlkVal_def, bankK_def,
        rowMat6_def] <;>
      norm_num
  · fin_cases b <;>
      simp [fin5SumUnitEquiv_inl, fin5SumUnitEquiv_inr, bankInputBlkVal_def, bankK_def,
        rowMat6_def] <;>
      norm_num
  · simp [fin5SumUnitEquiv_inr, bankInputBlkVal_def, rowMat6_def]
    norm_num

/-- Every `x ∈ openEllipsoid bankX0 bankQ` satisfies `|-(bankK *ᵥ (x - bankX0).ofLp) 0| < 10`,
certified by `bankInputBlkVal_posDef`. -/
theorem bank_openEllipsoid_feedback_bound {x : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ openEllipsoid bankX0 bankQ) :
    |(-(bankK *ᵥ (x - bankX0).ofLp)) 0| < 10 := by
  have hbd := abs_dotProduct_lt_of_fromBlocks_QInv_posDef (by norm_num : (0 : ℝ) < 10)
    bankInputBlkVal_posDef inputBlkVal_submatrix hx
  have hdot : (-(bankK *ᵥ (x - bankX0).ofLp)) 0 = -(bankK 0 ⬝ᵥ (x - bankX0).ofLp) := by
    simp [Matrix.mulVec]
  rw [hdot, abs_neg]
  exact hbd

/-- Relaxed input box `[bankU0 0 - 10, bankU0 0 + 10] = [-9.39, 10.61]` certified by
`bankInputBlkVal_posDef` (corresponding to `1 / μ^2 = 100`, i.e. margin `10` rather than `0.1`). -/
noncomputable def bankInputBoxRelaxed : BoxBounds 1 where
  lower := ![bankU0 0 - 10]
  upper := ![bankU0 0 + 10]
  lower_le_upper := fun i ↦ by fin_cases i; simp [bankU0_def]; norm_num

/-- On `openEllipsoid bankX0 bankQ`, the linear feedback `-bankK * (x - bankX0) + bankU0` remains
unsaturated inside `boxDomain bankInputBoxRelaxed`. -/
theorem bank_openEllipsoid_feedback_mem_relaxed {x : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ openEllipsoid bankX0 bankQ) :
    WithLp.toLp 2 (-(bankK *ᵥ (x - bankX0).ofLp)) + bankU0 ∈ boxDomain bankInputBoxRelaxed := by
  intro j
  rw [Subsingleton.elim j 0]
  have hbd := abs_lt.mp (bank_openEllipsoid_feedback_bound hx)
  simp only [bankInputBoxRelaxed, PiLp.add_apply, Matrix.cons_val_fin_one]
  exact ⟨by linarith, by linarith⟩

/-- The equilibrium `bankX0` lies in `openEllipsoid bankX0 bankQ`. -/
theorem bank_X0_mem_openEllipsoid : bankX0 ∈ openEllipsoid bankX0 bankQ :=
  center_mem_openEllipsoid bankX0 bankQ

/-- Initial state `bankX0In` lies in `openEllipsoid bankX0 bankQ` (quadratic form
`5301923 / 6250000 = 0.84830768 < 1`). -/
theorem bank_X0In_mem_openEllipsoid : bankX0In ∈ openEllipsoid bankX0 bankQ := by
  rw [mem_openEllipsoid_iff_dotProduct, bankQ_inv]
  simp only [bankX0In_def, bankX0_def, bankQInv_def, rowMat5_def, dotProduct, Matrix.mulVec,
    Fin.sum_univ_five, PiLp.sub_apply]
  norm_num

/-- Initial state `bankX0Out` does not lie in `openEllipsoid bankX0 bankQ` (quadratic form
`1273569808859 / 100000000 = 12735.69808859 ≥ 1`). -/
theorem bank_X0Out_not_mem_openEllipsoid : bankX0Out ∉ openEllipsoid bankX0 bankQ := by
  rw [mem_openEllipsoid_iff_dotProduct, bankQ_inv, not_lt]
  simp only [bankX0Out_def, bankX0_def, bankQInv_def, rowMat5_def, dotProduct, Matrix.mulVec,
    Fin.sum_univ_five, PiLp.sub_apply]
  norm_num

/-- At `bankX0In ∈ openEllipsoid bankX0 bankQ`, the linear feedback `-bankK(bankX0In - bankX0) +
bankU0` evaluates to `-217443 / 250000 = -0.869772 < 0.51`, violating `boxDomain bankInputBoxPct`
and saturating `satFeedback` to `0.51`. -/
theorem bank_X0In_feedback_saturates :
    (WithLp.toLp 2 (-(bankK *ᵥ (bankX0In - bankX0).ofLp)) + bankU0) 0 = -217443 / 250000 ∧
    WithLp.toLp 2 (-(bankK *ᵥ (bankX0In - bankX0).ofLp)) + bankU0 ∉ boxDomain bankInputBoxPct ∧
    satFeedback bankInputBoxPct bankK bankX0 bankU0 bankX0In = WithLp.toLp 2 ![0.51] ∧
    satFeedback bankInputBoxPct bankK bankX0 bankU0 bankX0In ≠
      WithLp.toLp 2 (-(bankK *ᵥ (bankX0In - bankX0).ofLp)) + bankU0 := by
  have hval : (WithLp.toLp 2 (-(bankK *ᵥ (bankX0In - bankX0).ofLp)) + bankU0) 0 =
      -217443 / 250000 := by
    simp only [bankK_def, bankX0In_def, bankX0_def, bankU0_def, PiLp.add_apply, PiLp.sub_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.replicateRow_apply, Pi.neg_apply]
    norm_num
  have hnot : WithLp.toLp 2 (-(bankK *ᵥ (bankX0In - bankX0).ofLp)) + bankU0 ∉
      boxDomain bankInputBoxPct := by
    intro hmem
    have h0 := (hmem 0).1
    rw [hval] at h0
    simp only [bankInputBoxPct_def, Matrix.cons_val_fin_one] at h0
    norm_num at h0
  have hsat : satFeedback bankInputBoxPct bankK bankX0 bankU0 bankX0In =
      WithLp.toLp 2 ![0.51] := by
    ext j
    rw [Subsingleton.elim j 0]
    rw [satFeedback_apply, satVec_apply, satCoord_eq_lower bankInputBoxPct (by
      rw [hval]; simp [bankInputBoxPct_def]; norm_num)]
    simp [bankInputBoxPct_def]
  have hne : satFeedback bankInputBoxPct bankK bankX0 bankU0 bankX0In ≠
      WithLp.toLp 2 (-(bankK *ᵥ (bankX0In - bankX0).ofLp)) + bankU0 := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    rw [hsat, hval] at h0
    norm_num at h0
  exact ⟨hval, hnot, hsat, hne⟩

end EllipsoidAndControl

/-! ### Section 3: Agent Utility Functions and Nash Equilibrium (`Table num:classical_inter`) -/

section AgentNash

/-- Under `bankHExact`, `bankX0.ofLp` is an unconstrained global pure Nash equilibrium of the
quadratic agent game `quadAgentUtility bankA bankB bankHExact 1 bankU0` (`A i i = 0.5 < 1`). -/
theorem bank_agent_nash_equilibrium :
    GameTheory.IsNashEquilibrium (quadAgentUtility bankA bankB bankHExact 1 bankU0) bankX0.ofLp :=
  isNashEquilibrium_quadAgentUtility_of_affine_eq one_pos
    (fun i ↦ by fin_cases i <;> simp [bankA_def, rowMat5_def] <;> norm_num)
    bank_affine_eq_at_equilibrium

/-- Under `bankHExact`, `bankX0.ofLp` is also a box-constrained Nash equilibrium on
`bankStateBoxPct`. -/
theorem bank_agent_nash_equilibriumOn :
    GameTheory.IsNashEquilibriumOn (fun i ↦ Icc (bankStateBoxPct.lower i) (bankStateBoxPct.upper i))
      (quadAgentUtility bankA bankB bankHExact 1 bankU0) bankX0.ofLp :=
  isNashEquilibriumOn_quadAgentUtility_of_fixedPoint one_pos
    (fun i ↦ by fin_cases i <;> simp [bankA_def, rowMat5_def] <;> norm_num)
    bank_equilibrium_with_hExact.affineSatStep_eq

/-- Explicit verification that `quadAgentUtility bankA bankB bankHPaper 1 u 0 x` expands to the
quadratic agent utility polynomial for agent `0` at step size `μ = 1`. -/
theorem bank_agent_utility_table_coord0 (x : Fin 5 → ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    quadAgentUtility bankA bankB bankHPaper 1 u 0 x =
      -0.25 * x 0 ^ 2 + 161.4498 * x 1 * x 0 - 40.3624 * x 2 * x 0 +
        0.4949 * x 3 * x 0 + 13.4541 * x 4 * x 0 + 12.1087 * u 0 * x 0 - 175.43 * x 0 := by
  simp only [quadAgentUtility_apply, bankA_def, bankB_def, bankHPaper_def, rowMat5_def,
    Fin.sum_univ_five, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_erase_eq_sub, Finset.mem_univ, Matrix.replicateCol_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Finset.sum_singleton]
  ring

/-- Explicit verification that `quadAgentUtility bankA bankB bankHPaper 1 u i x` expands to the
printed quadratic agent utility polynomials for the remaining agents `1, 2, 3, 4` at `μ = 1`. -/
theorem bank_agent_utility_table_rest (x : Fin 5 → ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    quadAgentUtility bankA bankB bankHPaper 1 u 1 x =
      -0.25 * x 1 ^ 2 + 0.0002 * x 0 * x 1 - 0.2 * x 2 * x 1 +
        0.0015 * x 3 * x 1 + 0.0833 * x 4 * x 1 + 0.02 * u 0 * x 1 - 1.07 * x 1 ∧
    quadAgentUtility bankA bankB bankHPaper 1 u 2 x =
      -0.25 * x 2 ^ 2 - 0.2 * x 1 * x 2 + 0.1167 * x 4 * x 2 - 1.42 * x 2 ∧
    quadAgentUtility bankA bankB bankHPaper 1 u 3 x =
      -0.25 * x 3 ^ 2 + 0.0505 * x 0 * x 3 + 50.9759 * x 1 * x 3 -
        81.5615 * x 2 * x 3 + 13.5936 * x 4 * x 3 + 4.0781 * u 0 * x 3 - 161.54 * x 3 ∧
    quadAgentUtility bankA bankB bankHPaper 1 u 4 x =
      -0.25 * x 4 ^ 2 + 0.45 * x 1 * x 4 + 0.75 * x 2 * x 4 +
        0.0037 * x 3 * x 4 + 0.12 * u 0 * x 4 + 6.1 * x 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [quadAgentUtility_apply, bankA_def, bankB_def, bankHPaper_def, rowMat5_def,
      Fin.sum_univ_five, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_erase_eq_sub, Finset.mem_univ, Matrix.replicateCol_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Finset.sum_singleton]
    ring

end AgentNash

/-! ### Section 4: SAUF / MAUF Evaluation and Safety-Region Guarantees -/

section UtilityAndSustainability

/-- Corrected single-attribute utility functions `g_k` (`k : Fin 6`, where `g_5` uses `x_5` and
`g_6` uses `u`). -/
noncomputable def bankSAUF (k : Fin 6) (x : EuclideanSpace ℝ (Fin 5))
    (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  match k with
  | 0 => bankSaufA 0 + bankSaufB 0 * bankSaufC 0 * (x 0 / 100)
  | 1 => bankSaufA 1 + bankSaufB 1 * bankSaufC 1 * (x 1 / 100)
  | 2 => bankSaufA 2 + bankSaufB 2 * Real.exp (bankSaufC 2 * (x 2 / 100))
  | 3 => bankSaufA 3 + bankSaufB 3 * bankSaufC 3 * (x 3 / 100)
  | 4 => bankSaufA 4 + bankSaufB 4 * Real.exp (bankSaufC 4 * (x 4 / 100))
  | 5 => bankSaufA 5 + bankSaufB 5 * Real.exp (bankSaufC 5 * (u 0 / 100))

/-- Literal printed single-attribute utility functions swapping `u` into `g_5` and `x_5` into
`g_6`. -/
noncomputable def bankSAUFPaper (k : Fin 6) (x : EuclideanSpace ℝ (Fin 5))
    (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  match k with
  | 4 => bankSaufA 4 + bankSaufB 4 * Real.exp (bankSaufC 4 * (u 0 / 100))
  | 5 => bankSaufA 5 + bankSaufB 5 * Real.exp (bankSaufC 5 * (x 4 / 100))
  | _ => bankSAUF k x u

/-- Multiplicative two-attribute utility function built from single-attribute utilities `g`. -/
noncomputable def bankMAUFOf (g : Fin 6 → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 1) → ℝ)
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  let i0 : Fin 6 := ⟨2 * i.val, by omega⟩
  let i1 : Fin 6 := ⟨2 * i.val + 1, by omega⟩
  ((bankBigK i * bankSmallK i0 * g i0 x u + 1) *
    (bankBigK i * bankSmallK i1 * g i1 x u + 1) - 1) / bankBigK i

/-- Corrected stakeholder MAUFs `f_1, f_2, f_3`. -/
noncomputable def bankMAUF :
    Fin 3 → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  bankMAUFOf bankSAUF

/-- Literal printed stakeholder MAUFs using `bankSAUFPaper`. -/
noncomputable def bankMAUFPaper :
    Fin 3 → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  bankMAUFOf bankSAUFPaper

private lemma exp_bound_n6 {y : ℝ} (hy : |y| ≤ 1) :
    ∑ m ∈ Finset.range 6, y ^ m / m.factorial - |y| ^ 6 * (7 / 4320) ≤ Real.exp y ∧
    Real.exp y ≤ ∑ m ∈ Finset.range 6, y ^ m / m.factorial + |y| ^ 6 * (7 / 4320) := by
  have hb := Real.exp_bound hy (n := 6) (by decide)
  norm_num at hb
  rw [abs_sub_le_iff] at hb
  exact ⟨by linarith, by linarith⟩

private lemma exp_bounds_half_sq {t lo hi : ℝ} (ht : |t / 2| ≤ 1) (hlo : 0 ≤ lo)
    (h1 : lo ≤ ∑ m ∈ Finset.range 6, (t / 2) ^ m / m.factorial - |t / 2| ^ 6 * (7 / 4320))
    (h2 : ∑ m ∈ Finset.range 6, (t / 2) ^ m / m.factorial + |t / 2| ^ 6 * (7 / 4320) ≤ hi) :
    lo ^ 2 ≤ Real.exp t ∧ Real.exp t ≤ hi ^ 2 := by
  have hb := exp_bound_n6 ht
  have hexp : Real.exp t = (Real.exp (t / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [hexp]
  have hlo' : lo ≤ Real.exp (t / 2) := h1.trans hb.1
  have hhi' : Real.exp (t / 2) ≤ hi := hb.2.trans h2
  exact ⟨pow_le_pow_left₀ hlo hlo' 2, pow_le_pow_left₀ (Real.exp_pos _).le hhi' 2⟩

private lemma exp_g3_eq_bounds :
    (0.99 : ℝ) ≤ Real.exp (bankSaufC 2 * (bankX0 2 / 100)) ∧
    Real.exp (bankSaufC 2 * (bankX0 2 / 100)) ≤ 0.991 := by
  have ht : bankSaufC 2 * (bankX0 2 / 100) = -9923 / 1000000 := by
    simp [bankSaufC_def, bankX0_def]; norm_num
  rw [ht]
  have hb := exp_bound_n6 (y := -9923 / 1000000) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  exact ⟨by linarith, by linarith⟩

private lemma exp_g5_eq_bounds :
    (0.335 : ℝ) ≤ Real.exp (bankSaufC 4 * (bankX0 4 / 100)) ∧
    Real.exp (bankSaufC 4 * (bankX0 4 / 100)) ≤ 0.336 := by
  have ht : bankSaufC 4 * (bankX0 4 / 100) = -136448 / 125000 := by
    simp [bankSaufC_def, bankX0_def]; norm_num
  rw [ht]
  have hb : (0.579 : ℝ) ^ 2 ≤ Real.exp (-136448 / 125000) ∧
      Real.exp (-136448 / 125000) ≤ (0.5796 : ℝ) ^ 2 := by
    refine exp_bounds_half_sq (t := -136448 / 125000) (lo := 0.579) (hi := 0.5796)
      (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ, Nat.factorial]
    · norm_num [Finset.sum_range_succ, Nat.factorial]
  norm_num at hb
  exact ⟨by linarith, by linarith⟩

private lemma exp_g6_eq_bounds :
    (0.948 : ℝ) ≤ Real.exp (bankSaufC 5 * (bankU0 0 / 100)) ∧
    Real.exp (bankSaufC 5 * (bankU0 0 / 100)) ≤ 0.949 := by
  have ht : bankSaufC 5 * (bankU0 0 / 100) = -527833 / 10000000 := by
    simp [bankSaufC_def, bankU0_def]; norm_num
  rw [ht]
  have hb := exp_bound_n6 (y := -527833 / 10000000) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  exact ⟨by linarith, by linarith⟩

private lemma exp_g5_paper_eq_bounds :
    (0.949 : ℝ) ≤ Real.exp (bankSaufC 4 * (bankU0 0 / 100)) ∧
    Real.exp (bankSaufC 4 * (bankU0 0 / 100)) ≤ 0.95 := by
  have ht : bankSaufC 4 * (bankU0 0 / 100) = -130052 / 2500000 := by
    simp [bankSaufC_def, bankU0_def]; norm_num
  rw [ht]
  have hb := exp_bound_n6 (y := -130052 / 2500000) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  exact ⟨by linarith, by linarith⟩

private lemma exp_g6_paper_eq_bounds :
    (0.329 : ℝ) ≤ Real.exp (bankSaufC 5 * (bankX0 4 / 100)) ∧
    Real.exp (bankSaufC 5 * (bankX0 4 / 100)) ≤ 0.331 := by
  have ht : bankSaufC 5 * (bankX0 4 / 100) = -69224 / 62500 := by
    simp [bankSaufC_def, bankX0_def]; norm_num
  rw [ht]
  have hb : (0.574 : ℝ) ^ 2 ≤ Real.exp (-69224 / 62500) ∧
      Real.exp (-69224 / 62500) ≤ (0.575 : ℝ) ^ 2 := by
    refine exp_bounds_half_sq (t := -69224 / 62500) (lo := 0.574) (hi := 0.575)
      (by norm_num) (by norm_num) ?_ ?_
    · norm_num [Finset.sum_range_succ, Nat.factorial]
    · norm_num [Finset.sum_range_succ, Nat.factorial]
  norm_num at hb
  exact ⟨by linarith, by linarith⟩

private lemma bankMAUFOf_ge_of_bounds {K k1 k2 g1 g2 g1lo g1hi g2lo g2hi thresh : ℝ}
    (hK : K < 0) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (hg1 : g1lo ≤ g1 ∧ g1 ≤ g1hi) (hg2 : g2lo ≤ g2 ∧ g2 ≤ g2hi)
    (hpos1 : 0 ≤ 1 + K * k1 * g1hi) (hpos2 : 0 ≤ 1 + K * k2 * g2hi)
    (htarg : (1 + K * k1 * g1lo) * (1 + K * k2 * g2lo) ≤ 1 + K * thresh) :
    thresh ≤ ((K * k1 * g1 + 1) * (K * k2 * g2 + 1) - 1) / K := by
  have hKk1 : K * k1 < 0 := mul_neg_of_neg_of_pos hK hk1
  have hKk2 : K * k2 < 0 := mul_neg_of_neg_of_pos hK hk2
  have h1 : 1 + K * k1 * g1hi ≤ 1 + K * k1 * g1 := by nlinarith
  have h2 : 1 + K * k1 * g1 ≤ 1 + K * k1 * g1lo := by nlinarith
  have h3 : 1 + K * k2 * g2hi ≤ 1 + K * k2 * g2 := by nlinarith
  have h4 : 1 + K * k2 * g2 ≤ 1 + K * k2 * g2lo := by nlinarith
  have hprod : (K * k1 * g1 + 1) * (K * k2 * g2 + 1) ≤
      (1 + K * k1 * g1lo) * (1 + K * k2 * g2lo) := by
    nlinarith
  have hle : (K * k1 * g1 + 1) * (K * k2 * g2 + 1) - 1 ≤ K * thresh := by linarith
  exact (le_div_iff_of_neg hK).mpr (by linarith)

/-- Under the corrected SAUFs `bankSAUF`, all three stakeholder MAUFs at `(bankX0, bankU0)` exceed
the target `0.7` (`f_1 ≈ 0.7010`, `f_2 ≈ 0.8384`, `f_3 ≈ 0.7011`). -/
theorem bank_mauf_at_equilibrium : ∀ i : Fin 3, (0.7 : ℝ) ≤ bankMAUF i bankX0 bankU0 := by
  intro i
  fin_cases i
  · dsimp only [bankMAUF, bankMAUFOf, bankSAUF]
    simp only [bankBigK_def, bankSmallK_def, bankSaufA_def, bankSaufB_def, bankSaufC_def,
      bankX0_def, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · obtain ⟨h3lo, h3hi⟩ := exp_g3_eq_bounds
    refine bankMAUFOf_ge_of_bounds (g1lo := 0.97) (g1hi := 0.973) (g2lo := 0.688) (g2hi := 0.69)
      (by simp [bankBigK_def]; norm_num) (by simp [bankSmallK_def]; norm_num)
      (by simp [bankSmallK_def]; norm_num) ?_ ?_ ?_ ?_ ?_
    · simp only [bankSAUF, bankSaufA_def, bankSaufB_def, Matrix.cons_val]
      constructor <;> linarith
    · simp only [bankSAUF, bankSaufA_def, bankSaufB_def, bankSaufC_def, bankX0_def,
        PiLp.toLp_apply, Matrix.cons_val]
      constructor <;> norm_num
    · simp [bankBigK_def, bankSmallK_def]; norm_num
    · simp [bankBigK_def, bankSmallK_def]; norm_num
    · simp [bankBigK_def, bankSmallK_def]; norm_num
  · obtain ⟨h5lo, h5hi⟩ := exp_g5_eq_bounds
    obtain ⟨h6lo, h6hi⟩ := exp_g6_eq_bounds
    refine bankMAUFOf_ge_of_bounds (g1lo := 0.3117) (g1hi := 0.313) (g2lo := 0.957) (g2hi := 0.959)
      (by simp [bankBigK_def]; norm_num) (by simp [bankSmallK_def]; norm_num)
      (by simp [bankSmallK_def]; norm_num) ?_ ?_ ?_ ?_ ?_
    · simp only [bankSAUF, bankSaufA_def, bankSaufB_def, Matrix.cons_val]
      constructor <;> linarith
    · simp only [bankSAUF, bankSaufA_def, bankSaufB_def, Matrix.cons_val]
      constructor <;> linarith
    · simp [bankBigK_def, bankSmallK_def]; norm_num
    · simp [bankBigK_def, bankSmallK_def]; norm_num
    · simp [bankBigK_def, bankSmallK_def]; norm_num

/-- Under the literal swapped single-attribute utilities `bankSAUFPaper`, the third stakeholder's
utility at `(bankX0, bankU0)` drops to `≈ 0.5430 < 0.55`, falling below the `0.7` target. -/
theorem bank_mauf_paper_swap_below_threshold : bankMAUFPaper 2 bankX0 bankU0 < 0.55 := by
  obtain ⟨h5lo, h5hi⟩ := exp_g5_paper_eq_bounds
  obtain ⟨h6lo, h6hi⟩ := exp_g6_paper_eq_bounds
  have hg5 : (1.031 : ℝ) ≤ bankSAUFPaper 4 bankX0 bankU0 ∧
      bankSAUFPaper 4 bankX0 bankU0 ≤ 1.033 := by
    simp only [bankSAUFPaper, bankSaufA_def, bankSaufB_def, Matrix.cons_val]
    constructor <;> linarith
  have hg6 : (0.052 : ℝ) ≤ bankSAUFPaper 5 bankX0 bankU0 ∧
      bankSAUFPaper 5 bankX0 bankU0 ≤ 0.056 := by
    simp only [bankSAUFPaper, bankSaufA_def, bankSaufB_def, Matrix.cons_val]
    constructor <;> linarith
  dsimp only [bankMAUFPaper, bankMAUFOf]
  have hK : bankBigK 2 = -0.333333 := by simp [bankBigK_def]
  have hk4 : bankSmallK 4 = 0.5 := by simp [bankSmallK_def]
  have hk5 : bankSmallK 5 = 0.6 := by simp [bankSmallK_def]
  have hnum : (0.55 : ℝ) * (-0.333333) <
      ((-0.333333) * 0.5 * bankSAUFPaper 4 bankX0 bankU0 + 1) *
        ((-0.333333) * 0.6 * bankSAUFPaper 5 bankX0 bankU0 + 1) - 1 := by
    nlinarith [hg5.1, hg5.2, hg6.1, hg6.2]
  rw [show (⟨2 * (2 : Fin 3).val, by omega⟩ : Fin 6) = 4 from rfl,
    show (⟨2 * (2 : Fin 3).val + 1, by omega⟩ : Fin 6) = 5 from rfl, hK, hk4, hk5]
  exact (div_lt_iff_of_neg (by norm_num)).mpr (by linarith)

private lemma bankSAUF_lower_on_ellipsoid {x : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ openEllipsoid bankX0 bankQ) :
    (0.47 : ℝ) ≤ bankSAUF 0 x (WithLp.toLp 2 (-(bankK *ᵥ (x - bankX0).ofLp)) + bankU0) ∧
    bankSAUF 0 x (WithLp.toLp 2 (-(bankK *ᵥ (x - bankX0).ofLp)) + bankU0) ≤ 0.96 ∧
    (0.33 : ℝ) ≤ bankSAUF 1 x (WithLp.toLp 2 (-(bankK *ᵥ (x - bankX0).ofLp)) + bankU0) ∧
    bankSAUF 1 x (WithLp.toLp 2 (-(bankK *ᵥ (x - bankX0).ofLp)) + bankU0) ≤ 0.93 ∧
    (-0.04 : ℝ) ≤ bankSAUF 2 x (WithLp.toLp 2 (-(bankK *ᵥ (x - bankX0).ofLp)) + bankU0) ∧
    bankSAUF 2 x (WithLp.toLp 2 (-(bankK *ᵥ (x - bankX0).ofLp)) + bankU0) ≤ 1.0 ∧
    (0.32 : ℝ) ≤ bankSAUF 3 x (WithLp.toLp 2 (-(bankK *ᵥ (x - bankX0).ofLp)) + bankU0) ∧
    bankSAUF 3 x (WithLp.toLp 2 (-(bankK *ᵥ (x - bankX0).ofLp)) + bankU0) ≤ 1.06 ∧
    (0.06 : ℝ) ≤ bankSAUF 4 x (WithLp.toLp 2 (-(bankK *ᵥ (x - bankX0).ofLp)) + bankU0) ∧
    bankSAUF 4 x (WithLp.toLp 2 (-(bankK *ᵥ (x - bankX0).ofLp)) + bankU0) ≤ 0.96 ∧
    (0.15 : ℝ) ≤ bankSAUF 5 x (WithLp.toLp 2 (-(bankK *ᵥ (x - bankX0).ofLp)) + bankU0) ∧
    bankSAUF 5 x (WithLp.toLp 2 (-(bankK *ᵥ (x - bankX0).ofLp)) + bankU0) ≤ 2.9 := by
  have hx0 := abs_lt.mp (bank_openEllipsoid_coord_bound hx 0)
  have hx1 := abs_lt.mp (bank_openEllipsoid_coord_bound hx 1)
  have hx2 := abs_lt.mp (bank_openEllipsoid_coord_bound hx 2)
  have hx3 := abs_lt.mp (bank_openEllipsoid_coord_bound hx 3)
  have hx4 := abs_lt.mp (bank_openEllipsoid_coord_bound hx 4)
  have hu := abs_lt.mp (bank_openEllipsoid_feedback_bound hx)
  simp only [bankX0_def, bankStateMargins_def, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hx0 hx1 hx2 hx3 hx4
  set u0 : ℝ := (WithLp.toLp 2 (-(bankK *ᵥ (x - bankX0).ofLp)) + bankU0) 0
  have hu_lo : (-9.39 : ℝ) ≤ u0 := by
    dsimp only [u0]
    simp only [PiLp.add_apply, bankU0_def, Matrix.cons_val_fin_one]
    linarith
  have hu_hi : u0 ≤ 10.61 := by
    dsimp only [u0]
    simp only [PiLp.add_apply, bankU0_def, Matrix.cons_val_fin_one]
    linarith
  have hexp2_lo : (0.98 : ℝ) ≤ Real.exp (bankSaufC 2 * (x 2 / 100)) := by
    have hle : (-0.02 : ℝ) ≤ bankSaufC 2 * (x 2 / 100) := by
      simp [bankSaufC_def]; nlinarith
    have hb := exp_bound_n6 (y := (-0.02 : ℝ)) (by norm_num)
    have hlo : (0.98 : ℝ) ≤ Real.exp (-0.02 : ℝ) := by
      have := hb.1
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    exact hlo.trans (Real.exp_le_exp.mpr hle)
  have hexp2_hi : Real.exp (bankSaufC 2 * (x 2 / 100)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    simp [bankSaufC_def]
    nlinarith
  have hexp4_lo : (0.127 : ℝ) ≤ Real.exp (bankSaufC 4 * (x 4 / 100)) := by
    have hle : (-2.054 : ℝ) ≤ bankSaufC 4 * (x 4 / 100) := by
      simp [bankSaufC_def]; nlinarith
    have hb := exp_bound_n6 (y := (-2.054 : ℝ) / 3) (by norm_num)
    have hcu : (0.503 : ℝ) ^ 3 ≤ Real.exp (-2.054 : ℝ) := by
      have hdiv : (-2.054 : ℝ) = 3 • ((-2.054 : ℝ) / 3) := by ring
      rw [hdiv, Real.exp_nsmul]
      have h1 : (0.503 : ℝ) ≤ Real.exp (-2.054 / 3) := by
        have := hb.1
        norm_num [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      exact pow_le_pow_left₀ (by norm_num) h1 3
    exact le_trans (by norm_num) (hcu.trans (Real.exp_le_exp.mpr hle))
  have hexp4_hi : Real.exp (bankSaufC 4 * (x 4 / 100)) ≤ 0.88 := by
    have hle : bankSaufC 4 * (x 4 / 100) ≤ -0.129 := by
      simp [bankSaufC_def]; nlinarith
    have hb := exp_bound_n6 (y := -0.129) (by norm_num)
    have hhi : Real.exp (-0.129) ≤ 0.88 := by
      have := hb.2
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    exact (Real.exp_le_exp.mpr hle).trans hhi
  have hexp5_lo : (0.397 : ℝ) ≤ Real.exp (bankSaufC 5 * (u0 / 100)) := by
    have hle : (-0.919 : ℝ) ≤ bankSaufC 5 * (u0 / 100) := by
      simp only [bankSaufC_def, Matrix.cons_val]
      norm_num
      linarith
    have hb := exp_bound_n6 (y := -0.919) (by norm_num)
    have hlo : (0.397 : ℝ) ≤ Real.exp (-0.919) := by
      have := hb.1
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    exact hlo.trans (Real.exp_le_exp.mpr hle)
  have hexp5_hi : Real.exp (bankSaufC 5 * (u0 / 100)) ≤ 2.26 := by
    have hle : bankSaufC 5 * (u0 / 100) ≤ 0.813 := by
      simp only [bankSaufC_def, Matrix.cons_val]
      norm_num
      linarith
    have hb := exp_bound_n6 (y := 0.813) (by norm_num)
    have hhi : Real.exp (0.813) ≤ 2.26 := by
      have := hb.2
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    exact (Real.exp_le_exp.mpr hle).trans hhi
  simp only [bankSaufC_def, Matrix.cons_val] at hexp2_lo hexp2_hi hexp4_lo hexp4_hi
  dsimp only [u0] at hexp5_lo hexp5_hi
  simp only [bankSaufC_def, Matrix.cons_val] at hexp5_lo hexp5_hi
  norm_num at hexp2_lo hexp4_lo hexp4_hi hexp5_lo hexp5_hi
  rw [show (-9.923 : ℝ) * (x 2 / 100) = -(9923 / 1000 * (x.ofLp 2 / 100)) by ring] at hexp2_hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [bankSAUF, bankSaufA_def, bankSaufB_def, bankSaufC_def, Matrix.cons_val]
    norm_num
    change _ ≤ _ at *
    linarith

/-- On `openEllipsoid bankX0 bankQ`, all three corrected stakeholder MAUFs stay above `0.1`
under the linear feedback `-bankK * (x - bankX0) + bankU0`. -/
theorem bank_openEllipsoid_sustainable :
    ∀ x ∈ openEllipsoid bankX0 bankQ,
      IsSustainable bankMAUF (fun _ ↦ (0.1 : ℝ)) x
        (WithLp.toLp 2 (-(bankK *ᵥ (x - bankX0).ofLp)) + bankU0) := by
  intro x hx i
  obtain ⟨h0l, h0u, h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u, h5l, h5u⟩ :=
    bankSAUF_lower_on_ellipsoid hx
  dsimp only [bankMAUF, bankMAUFOf]
  fin_cases i
  · refine bankMAUFOf_ge_of_bounds (g1lo := 0.47) (g1hi := 0.96) (g2lo := 0.33) (g2hi := 0.93)
      (by simp [bankBigK_def]; norm_num) (by simp [bankSmallK_def]; norm_num)
      (by simp [bankSmallK_def]; norm_num) ⟨h0l, h0u⟩ ⟨h1l, h1u⟩ ?_ ?_ ?_
    · simp [bankBigK_def, bankSmallK_def]; norm_num
    · simp [bankBigK_def, bankSmallK_def]; norm_num
    · simp [bankBigK_def, bankSmallK_def]; norm_num
  · refine bankMAUFOf_ge_of_bounds (g1lo := -0.04) (g1hi := 1.0) (g2lo := 0.32) (g2hi := 1.06)
      (by simp [bankBigK_def]; norm_num) (by simp [bankSmallK_def]; norm_num)
      (by simp [bankSmallK_def]; norm_num) ⟨h2l, h2u⟩ ⟨h3l, h3u⟩ ?_ ?_ ?_
    · simp [bankBigK_def, bankSmallK_def]; norm_num
    · simp [bankBigK_def, bankSmallK_def]; norm_num
    · simp [bankBigK_def, bankSmallK_def]; norm_num
  · refine bankMAUFOf_ge_of_bounds (g1lo := 0.06) (g1hi := 0.96) (g2lo := 0.15) (g2hi := 2.9)
      (by simp [bankBigK_def]; norm_num) (by simp [bankSmallK_def]; norm_num)
      (by simp [bankSmallK_def]; norm_num) ⟨h4l, h4u⟩ ⟨h5l, h5u⟩ ?_ ?_ ?_
    · simp [bankBigK_def, bankSmallK_def]; norm_num
    · simp [bankBigK_def, bankSmallK_def]; norm_num
    · simp [bankBigK_def, bankSmallK_def]; norm_num

/-- **Banking safety-region guarantees** under `bankInputBoxRelaxed`: `openEllipsoid bankX0 bankQ`
is positively invariant inside `boxDomain bankStateBoxPct`, unsaturated, sustainable (`f_i ≥ 0.1`),
and exponentially convergent to `(bankX0, bankU0)`. -/
theorem bank_safetyRegion_guarantees :
    let step := closedLoopStep bankStateBoxPct bankInputBoxRelaxed bankA bankB bankHExact
      bankK bankX0 bankU0
    Dynamics.IsPositiveInvariantSet step (boxDomain bankStateBoxPct)
      (openEllipsoid bankX0 bankQ) ∧
    (∀ x ∈ openEllipsoid bankX0 bankQ,
      satFeedback bankInputBoxRelaxed bankK bankX0 bankU0 x =
        WithLp.toLp 2 (-(bankK *ᵥ (x - bankX0).ofLp)) + bankU0 ∧
      satFeedback bankInputBoxRelaxed bankK bankX0 bankU0 x ∈ boxDomain bankInputBoxRelaxed) ∧
    (∀ x ∈ openEllipsoid bankX0 bankQ,
      IsSustainable bankMAUF (fun _ ↦ (0.1 : ℝ)) x
        (satFeedback bankInputBoxRelaxed bankK bankX0 bankU0 x)) ∧
    ∀ x_init ∈ openEllipsoid bankX0 bankQ,
      (∀ t : ℕ, step^[t] x_init ∈ openEllipsoid bankX0 bankQ ∧
        IsSustainable bankMAUF (fun _ ↦ (0.1 : ℝ)) (step^[t] x_init)
          (satFeedback bankInputBoxRelaxed bankK bankX0 bankU0 (step^[t] x_init))) ∧
      Tendsto (fun t : ℕ ↦ step^[t] x_init) atTop (𝓝 bankX0) ∧
      Tendsto (fun t : ℕ ↦ satFeedback bankInputBoxRelaxed bankK bankX0 bankU0 (step^[t] x_init))
        atTop (𝓝 bankU0) := by
  have heq : IsEquilibriumPoint bankStateBoxPct bankInputBoxRelaxed bankA bankB bankHExact
      bankX0 bankU0 :=
    ⟨bankX0_mem_boxDomain, fun j ↦ by fin_cases j; simp [bankInputBoxRelaxed, bankU0_def],
      bank_equilibrium_with_hExact.2.2⟩
  have hStein : (Matrix.steinLinearMap (bankA - bankB * bankK) bankQ⁻¹).PosDef := by
    rw [bankQ_inv]; exact bankStein_posDef
  have hSafe : ∀ x ∈ openEllipsoid bankX0 bankQ,
      IsSustainable bankMAUF (fun _ ↦ (0.1 : ℝ)) x
        (satFeedback bankInputBoxRelaxed bankK bankX0 bankU0 x) := by
    intro x hx
    rw [satFeedback_eq_of_mem (bank_openEllipsoid_feedback_mem_relaxed hx)]
    exact bank_openEllipsoid_sustainable x hx
  have hres := safetyRegion_closedLoop_of_stein heq bankQ_posDef hStein
    bank_openEllipsoid_subset_boxDomain
    (fun _ hx ↦ bank_openEllipsoid_feedback_mem_relaxed hx) hSafe
  rcases hres with ⟨hinv, _, _, M_x, _, M_u, _, γ, _, htraj⟩
  refine ⟨hinv, fun x hx ↦ ?_, hSafe, fun x_init hx_init ↦ ?_⟩
  · exact ⟨satFeedback_eq_of_mem (bank_openEllipsoid_feedback_mem_relaxed hx),
      satFeedback_mem_boxDomain _ _ _ _ _⟩
  · obtain ⟨hstep, htendX, htendU⟩ := htraj x_init (fun t ↦
      (closedLoopStep bankStateBoxPct bankInputBoxRelaxed bankA bankB bankHExact
        bankK bankX0 bankU0)^[t] x_init) rfl (fun t ↦ Function.iterate_succ_apply' _ t x_init)
      hx_init
    exact ⟨fun t ↦ ⟨(hstep t).1, (hstep t).2.2.2.2.1⟩, htendX, htendU⟩

/-- **Banking robust sustainability** under `bankInputBoxRelaxed`: there exists `δ > 0` such that
`openEllipsoid bankX0 bankQ` is robust positive invariant and every perturbed trajectory starting
inside `openEllipsoid bankX0 bankQ` remains sustainable. -/
theorem bank_remark1_robust_sustainability :
    (bankA - bankB * bankK).IsSchurStable ∧
    ∃ δ > 0,
      Dynamics.IsRobustPositiveInvariantSet
        (perturbedClosedLoopStep bankStateBoxPct bankInputBoxRelaxed bankA bankB bankHExact
          bankK bankX0 bankU0)
        (boxDomain bankStateBoxPct) (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) δ)
        (openEllipsoid bankX0 bankQ) ∧
      ∀ (x_init : EuclideanSpace ℝ (Fin 5)) (d X : ℕ → EuclideanSpace ℝ (Fin 5)),
        x_init ∈ openEllipsoid bankX0 bankQ →
        (∀ t, d t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) δ) →
        X = Dynamics.stateRollout
          (fun _ ↦ perturbedClosedLoopStep bankStateBoxPct bankInputBoxRelaxed bankA bankB
            bankHExact bankK bankX0 bankU0) x_init d →
        ∀ t, X t ∈ openEllipsoid bankX0 bankQ ∧
          satFeedback bankInputBoxRelaxed bankK bankX0 bankU0 (X t) =
            WithLp.toLp 2 (-(bankK *ᵥ (X t - bankX0).ofLp)) + bankU0 ∧
          (X t, satFeedback bankInputBoxRelaxed bankK bankX0 bankU0 (X t)) ∈
            boxDomain bankStateBoxPct ×ˢ boxDomain bankInputBoxRelaxed ∧
          IsSustainable bankMAUF (fun _ ↦ (0.1 : ℝ)) (X t)
            (satFeedback bankInputBoxRelaxed bankK bankX0 bankU0 (X t)) := by
  have heq : IsEquilibriumPoint bankStateBoxPct bankInputBoxRelaxed bankA bankB bankHExact
      bankX0 bankU0 :=
    ⟨bankX0_mem_boxDomain, fun j ↦ by fin_cases j; simp [bankInputBoxRelaxed, bankU0_def],
      bank_equilibrium_with_hExact.2.2⟩
  have hStein : (Matrix.steinLinearMap (bankA - bankB * bankK) bankQ⁻¹).PosDef := by
    rw [bankQ_inv]; exact bankStein_posDef
  exact remark1_robust_sustainability_of_stein heq bankQ_posDef bank_openEllipsoid_subset_boxDomain
    (fun _ hx ↦ bank_openEllipsoid_feedback_mem_relaxed hx) hStein
    fun x hx ↦ bank_openEllipsoid_sustainable x hx

/-- `(bankX0, bankU0)` belongs to `sustainableEquilibriumSet` for the banking model at threshold
`0.7`, establishing nonemptiness of the sustainable equilibrium set. -/
theorem bank_mem_sustainableEquilibriumSet :
    (bankX0, bankU0) ∈ sustainableEquilibriumSet bankStateBoxPct bankInputBoxPct bankA bankB
      bankHExact bankMAUF (fun _ ↦ (0.7 : ℝ)) :=
  ⟨bankX0_mem_boxDomain, bankU0_mem_boxDomain, bank_equilibrium_with_hExact.affineSatStep_eq,
    bank_mauf_at_equilibrium⟩

/-- Every corrected stakeholder utility `bankMAUF i` is jointly continuous in `(x, u)`. -/
theorem continuous_bankMAUF (i : Fin 3) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 1) ↦
      bankMAUF i p.1 p.2) := by
  have hsauf : ∀ k : Fin 6, Continuous
      (fun p : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 1) ↦ bankSAUF k p.1 p.2) := by
    intro k
    have hx : ∀ j : Fin 5, Continuous
        (fun p : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 1) ↦ p.1 j) :=
      fun j ↦ (PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) j).comp continuous_fst
    have hu0 : Continuous
        (fun p : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
    fin_cases k
    · exact continuous_const.add (continuous_const.mul ((hx 0).div_const 100))
    · exact continuous_const.add (continuous_const.mul ((hx 1).div_const 100))
    · exact continuous_const.add
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul ((hx 2).div_const 100))))
    · exact continuous_const.add (continuous_const.mul ((hx 3).div_const 100))
    · exact continuous_const.add
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul ((hx 4).div_const 100))))
    · exact continuous_const.add
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul (hu0.div_const 100))))
  dsimp only [bankMAUF, bankMAUFOf]
  exact (((((continuous_const.mul (hsauf _)).add continuous_const).mul
    ((continuous_const.mul (hsauf _)).add continuous_const)).sub continuous_const)).div_const _

/-- Applying Section 3.2's Pareto theorem to the banking model guarantees the existence of a
Pareto-efficient sustainable equilibrium `(x, u)` achieving `bankMAUF i x u ≥ 0.7` for all three
stakeholders and maximizing `∑ i, bankMAUF i x u`. -/
theorem bank_exists_pareto_sustainableEquilibrium :
    let S := sustainableEquilibriumSet bankStateBoxPct bankInputBoxPct bankA bankB
      bankHExact bankMAUF (fun _ ↦ (0.7 : ℝ))
    ∃ p ∈ S, IsMaxOn (fun q ↦ ∑ i, bankMAUF i q.1 q.2) S p ∧
      Multiobjective.IsEfficient S (fun q i ↦ -bankMAUF i q.1 q.2) p :=
  exists_isEfficient_neg_sustainableEquilibriumSet bankStateBoxPct bankInputBoxPct bankA bankB
    bankHExact bankMAUF (fun _ ↦ (0.7 : ℝ)) ⟨(bankX0, bankU0), bank_mem_sustainableEquilibriumSet⟩
    (fun i ↦ (continuous_bankMAUF i).continuousOn)

/-- For sufficiently small positive shock amplitude `ε > 0`, periodic `5`-step shocks along the
simulation disturbance direction `bankDisturbance` keep every trajectory starting in
`openEllipsoid bankX0 bankQ` inside `openEllipsoid bankX0 bankQ` and sustainable (`f_i ≥ 0.1`). -/
theorem bank_periodic_disturbance_robust_sustainability :
    ∃ ε : ℝ, 0 < ε ∧
      let d : ℕ → EuclideanSpace ℝ (Fin 5) := fun t ↦
        if t % 5 = 0 then ε • bankDisturbance else 0
      (∀ k : ℕ, d (5 * k) ≠ 0) ∧
      ∀ x_init ∈ openEllipsoid bankX0 bankQ,
        let X := Dynamics.stateRollout
          (fun _ ↦ perturbedClosedLoopStep bankStateBoxPct bankInputBoxRelaxed bankA bankB
            bankHExact bankK bankX0 bankU0) x_init d
        ∀ t, X t ∈ openEllipsoid bankX0 bankQ ∧
          IsSustainable bankMAUF (fun _ ↦ (0.1 : ℝ)) (X t)
            (satFeedback bankInputBoxRelaxed bankK bankX0 bankU0 (X t)) := by
  obtain ⟨_, δ, hδ_pos, _, htraj⟩ := bank_remark1_robust_sustainability
  have hd_ne : bankDisturbance ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) h0
    simp [bankDisturbance_def] at h
    norm_num at h
  let ε : ℝ := δ / (2 * (‖bankDisturbance‖ + 1))
  have hε_pos : 0 < ε := div_pos hδ_pos (by linarith [norm_nonneg bankDisturbance])
  refine ⟨ε, hε_pos, ?_⟩
  intro d
  refine ⟨fun k ↦ ?_, fun x_init hx_init ↦ ?_⟩
  · have hmod : 5 * k % 5 = 0 := Nat.mul_mod_right 5 k
    simp only [d, hmod, ↓reduceIte]
    exact smul_ne_zero hε_pos.ne' hd_ne
  · have hd_ball : ∀ t, d t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) δ := by
      intro t
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [d]
      split_ifs
      · rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
        have hlt : ‖bankDisturbance‖ < 2 * (‖bankDisturbance‖ + 1) := by
          linarith [norm_nonneg bankDisturbance]
        calc ε * ‖bankDisturbance‖
            = δ * (‖bankDisturbance‖ / (2 * (‖bankDisturbance‖ + 1))) := by
              dsimp only [ε]; ring
          _ < δ * 1 := mul_lt_mul_of_pos_left
              ((div_lt_one (by linarith [norm_nonneg bankDisturbance])).mpr hlt) hδ_pos
          _ = δ := mul_one δ
      · simpa using hδ_pos
    intro X t
    have hstep := htraj x_init d X hx_init hd_ball rfl t
    exact ⟨hstep.1, hstep.2.2.2⟩

end UtilityAndSustainability

/-! ### Section 5: Appendix B.2 Piecewise-Linear Approximation and `Q₁₁, H₁₁, g₁₁` Discrepancies -/

section PiecewiseApproxErrata

/-- Corrected slope `0.25 / (s_{k,j+1} - s_{k,j})` for the piecewise-linear knot intervals
(`k : Fin 4` indexes `k ∈ {3, 4, 5, 6}`, `j : Fin 4` indexes `j = 1..4`). -/
noncomputable def bankPLSlope (k j : Fin 4) : ℝ :=
  (1 / 4 : ℝ) / (bankKnotPoints k j.succ - bankKnotPoints k j.castSucc)

/-- Corrected intercept `0.25 * j - bankPLSlope k j * s_{k,j}` for `j : Fin 4` (`0, 1, 2, 3`),
matching `g_k(s_{k,j+1}) = 0.25 * j` (`0, 0.25, 0.50, 0.75, 1.00`). -/
noncomputable def bankPLIntercept (k j : Fin 4) : ℝ :=
  (1 / 4 : ℝ) * (j : ℝ) - bankPLSlope k j * bankKnotPoints k j.castSucc

/-- Corrected piecewise-linear affine segment `s ↦ bankPLSlope k j * s + bankPLIntercept k j`. -/
noncomputable def bankPLInterp (k j : Fin 4) (s : ℝ) : ℝ :=
  bankPLSlope k j * s + bankPLIntercept k j

/-- Corrected piecewise-linear interpolation hits `0.25 * j` at the left knot `s_{k,j}` and
`0.25 * (j + 1)` at the right knot `s_{k,j+1}`. -/
theorem bankPLInterp_knots (k j : Fin 4) :
    bankPLInterp k j (bankKnotPoints k j.castSucc) = (1 / 4 : ℝ) * (j : ℝ) ∧
    bankPLInterp k j (bankKnotPoints k j.succ) = (1 / 4 : ℝ) * ((j : ℝ) + 1) := by
  have hdiff : bankKnotPoints k j.succ - bankKnotPoints k j.castSucc ≠ 0 := by
    fin_cases k <;> fin_cases j <;> simp [bankKnotPoints_def] <;> norm_num
  refine ⟨?_, ?_⟩
  · simp [bankPLInterp, bankPLIntercept]
  · simp only [bankPLInterp, bankPLIntercept, bankPLSlope]
    field_simp [hdiff]
    ring

/-- The literal unshifted intercept `0.25 * s_{k,j} / (s_{k,j+1} - s_{k,j})` fails to interpolate
`(s_{k,j}, 0.25 * j)` for `j = 0` (`j = 1` in 1-based indexing). -/
theorem bankPL_paper_intercept_mismatch (k : Fin 4) :
    bankPLSlope k 0 * bankKnotPoints k 0 +
      ((1 / 4 : ℝ) * bankKnotPoints k 0 / (bankKnotPoints k 1 - bankKnotPoints k 0)) ≠ 0 := by
  fin_cases k <;> simp [bankPLSlope, bankKnotPoints_def] <;> norm_num

/-- The literal cell specification `r_{k,j} = [s_{k,j}, s_{k,j+1}]` for `k ∈ {3, 5, 6}` (indices
`0, 2, 3` of `bankKnotPoints`) yields an empty region `{t | t + s_{k,j} ≤ 0 ∧ -t + s_{k,j+1} ≤ 0}`
because `s_{k,j} > s_{k,j+1} ≥ 0`. -/
theorem bankPaperCell_empty {k j : Fin 4} (hk : k = 0 ∨ k = 2 ∨ k = 3) :
    {t : ℝ | t + bankKnotPoints k j.castSucc ≤ 0 ∧ -t + bankKnotPoints k j.succ ≤ 0} = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨ht1, ht2⟩
  have hgt : bankKnotPoints k j.succ + bankKnotPoints k j.castSucc > 0 := by
    rcases hk with rfl | rfl | rfl <;> fin_cases j <;> simp [bankKnotPoints_def] <;> norm_num
  linarith

/-- General symmetrized expansion of a bilinear-plus-affine product centered at `z₀`:
`((K * k_a * (n_a ⬝ᵥ z + b_a) + 1) * (K * k_b * (n_b ⬝ᵥ z + b_b) + 1) - 1) / K` equals
`p.eval (z - z₀)` when `p.Q = ((N_a * N_bᵀ) / K)` is symmetrized in `p.H = H₀ + 2 *ᵥ (z₀ ᵥ* p.symQ)`
and `p.g = (d_a * d_b - 1) / K - z₀ ⬝ᵥ p.symQ *ᵥ z₀ + p.H ⬝ᵥ z₀`. -/
theorem piecewiseQuad_centered_product_eq {n m r : ℕ} {K k_a k_b b_a b_b : ℝ}
    (hK : K ≠ 0) (n_a n_b : Fin n ⊕ Fin m → ℝ) (z₀ : Fin n ⊕ Fin m → ℝ)
    (C : Matrix (Fin r) (Fin n ⊕ Fin m) ℝ) (c : Fin r → ℝ) :
    let N_a : Fin n ⊕ Fin m → ℝ := (K * k_a) • n_a
    let N_b : Fin n ⊕ Fin m → ℝ := (K * k_b) • n_b
    let d_a : ℝ := K * k_a * b_a + 1
    let d_b : ℝ := K * k_b * b_b + 1
    let Q_raw : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
      (1 / K) • Matrix.of fun i j ↦ N_a i * N_b j
    let H₀ : Fin n ⊕ Fin m → ℝ := (1 / K) • (d_a • N_b + d_b • N_a)
    let Q_sym : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := (1 / 2 : ℝ) • (Q_raw + Q_rawᵀ)
    let H_corr : Fin n ⊕ Fin m → ℝ := H₀ + (2 : ℝ) • (z₀ ᵥ* Q_sym)
    let g_corr : ℝ := (d_a * d_b - 1) / K - z₀ ⬝ᵥ (Q_sym *ᵥ z₀) + H_corr ⬝ᵥ z₀
    let piece : PiecewiseQuadPiece n m r := ⟨Q_raw, H_corr, g_corr, C, c⟩
    ∀ z : Fin n ⊕ Fin m → ℝ,
      piece.eval (z - z₀) =
        ((K * k_a * (n_a ⬝ᵥ z + b_a) + 1) * (K * k_b * (n_b ⬝ᵥ z + b_b) + 1) - 1) / K := by
  intro N_a N_b d_a d_b Q_raw H₀ Q_sym H_corr g_corr piece z
  have hQ_eq : piece.symQ = Q_sym := piece.symQ_def
  have hsym_quad : (z - z₀) ⬝ᵥ (Q_raw *ᵥ (z - z₀)) = (z - z₀) ⬝ᵥ (Q_sym *ᵥ (z - z₀)) := by
    rw [← hQ_eq]; exact (piece.dotProduct_symQ_mulVec (z - z₀)).symm
  have hQ_symm : Q_symᵀ = Q_sym := by
    rw [← hQ_eq]; exact piece.isSymm_symQ
  have hcross : z ⬝ᵥ (Q_sym *ᵥ z₀) = z₀ ⬝ᵥ (Q_sym *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec]
    nth_rw 1 [← hQ_symm]
    rw [Matrix.vecMul_transpose, dotProduct_comm]
  have hquad_z : z ⬝ᵥ (Q_sym *ᵥ z) = z ⬝ᵥ (Q_raw *ᵥ z) := by
    rw [← hQ_eq]; exact piece.dotProduct_symQ_mulVec z
  have hquad_raw : z ⬝ᵥ (Q_raw *ᵥ z) = (1 / K) * ((N_a ⬝ᵥ z) * (N_b ⬝ᵥ z)) := by
    simp only [Q_raw, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hvec_dot : (z₀ ᵥ* Q_sym) ⬝ᵥ z = z₀ ⬝ᵥ (Q_sym *ᵥ z) := (Matrix.dotProduct_mulVec _ _ _).symm
  have hvec_dot0 : (z₀ ᵥ* Q_sym) ⬝ᵥ z₀ = z₀ ⬝ᵥ (Q_sym *ᵥ z₀) :=
    (Matrix.dotProduct_mulVec _ _ _).symm
  have hexp_piece : piece.eval (z - z₀) =
      z ⬝ᵥ (Q_raw *ᵥ z) + H₀ ⬝ᵥ z + (d_a * d_b - 1) / K := by
    rw [PiecewiseQuadPiece.eval_def]
    change (z - z₀) ⬝ᵥ (Q_raw *ᵥ (z - z₀)) + H_corr ⬝ᵥ (z - z₀) + g_corr = _
    rw [hsym_quad]
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, H_corr, g_corr,
      add_dotProduct, smul_dotProduct, smul_eq_mul, hvec_dot, hvec_dot0, hcross, hquad_z]
    ring
  rw [hexp_piece, hquad_raw]
  have hH0 : H₀ ⬝ᵥ z = (1 / K) * (d_a * (N_b ⬝ᵥ z) + d_b * (N_a ⬝ᵥ z)) := by
    simp only [H₀, dotProduct, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, add_mul,
      Finset.sum_add_distrib, mul_assoc]
    simp only [← Finset.mul_sum]
  have hNa : N_a ⬝ᵥ z = K * k_a * (n_a ⬝ᵥ z) := by
    simp only [N_a, smul_dotProduct, smul_eq_mul]
  have hNb : N_b ⬝ᵥ z = K * k_b * (n_b ⬝ᵥ z) := by
    simp only [N_b, smul_dotProduct, smul_eq_mul]
  rw [hH0, hNa, hNb]
  dsimp only [d_a, d_b]
  field_simp [hK]
  ring

/-- Printed constant term `g_{1,1} = 0.4958` for the quadratic representation of `bankMAUF 0`,
which evaluates `bankMAUF 0` at `(0, 0)` rather than `(bankX0, bankU0)`. -/
noncomputable def bankPaperG11 : ℝ := 0.4958

/-- Expanding `bankMAUF 0` around `(0, 0)` yields symmetrized quadratic entry `q₀₁ ≈ -0.1034e-3`,
linear entries `(h₀, h₁) ≈ (0.0030, 0.1555)`, and constant term `bankMAUF 0 0 0 ≈ 0.4958` (all
within `10⁻⁴` of the printed `(Q_{1,1}, H_{1,1}, g_{1,1})`), whereas `bankMAUF 0 bankX0 bankU0`
is at least `0.7` (`> 0.2` above `bankPaperG11`). -/
theorem bank_q11_centered_at_origin :
    let m₀ : ℝ := bankSaufB 0 * bankSaufC 0 / 100
    let m₁ : ℝ := bankSaufB 1 * bankSaufC 1 / 100
    let q₀₁ : ℝ := (1 / 2 : ℝ) * (bankBigK 0 * bankSmallK 0 * m₀ * bankSmallK 1 * m₁)
    let h₀ : ℝ := bankSmallK 0 * m₀ * (bankBigK 0 * bankSmallK 1 * bankSaufA 1 + 1)
    let h₁ : ℝ := bankSmallK 1 * m₁ * (bankBigK 0 * bankSmallK 0 * bankSaufA 0 + 1)
    (∀ (x : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin 1)),
      bankMAUF 0 x u = 2 * q₀₁ * x 0 * x 1 + h₀ * x 0 + h₁ * x 1 + bankMAUF 0 0 0) ∧
    |q₀₁ - (-0.1034e-3)| < 1e-4 ∧
    |h₀ - 0.0030| < 1e-4 ∧
    |h₁ - 0.1555| < 1e-4 ∧
    |bankMAUF 0 0 0 - bankPaperG11| < 1e-4 ∧
    (0.7 : ℝ) ≤ bankMAUF 0 bankX0 bankU0 ∧
    |bankMAUF 0 bankX0 bankU0 - bankPaperG11| > 0.2 := by
  intro m₀ m₁ q₀₁ h₀ h₁
  have hK0 : bankBigK 0 ≠ 0 := by simp [bankBigK_def]; norm_num
  have h0 : bankMAUF 0 0 0 =
      ((bankBigK 0 * bankSmallK 0 * bankSaufA 0 + 1) *
        (bankBigK 0 * bankSmallK 1 * bankSaufA 1 + 1) - 1) / bankBigK 0 := by
    simp [bankMAUF, bankMAUFOf, bankSAUF]
  have hexp : ∀ (x : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin 1)),
      bankMAUF 0 x u = 2 * q₀₁ * x 0 * x 1 + h₀ * x 0 + h₁ * x 1 + bankMAUF 0 0 0 := by
    intro x u
    rw [h0]
    dsimp only [bankMAUF, bankMAUFOf, bankSAUF, q₀₁, h₀, h₁, m₀, m₁]
    rw [show (⟨2 * (0 : Fin 3).val, by omega⟩ : Fin 6) = 0 from rfl,
      show (⟨2 * (0 : Fin 3).val + 1, by omega⟩ : Fin 6) = 1 from rfl]
    field_simp [hK0]
    ring
  have hq_val : |q₀₁ - (-0.1034e-3)| < 1e-4 := by
    dsimp only [q₀₁, m₀, m₁]
    simp only [bankBigK_def, bankSmallK_def, bankSaufB_def, bankSaufC_def,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_lt]; constructor <;> norm_num
  have hh0_val : |h₀ - 0.0030| < 1e-4 := by
    dsimp only [h₀, m₀]
    simp only [bankBigK_def, bankSmallK_def, bankSaufA_def, bankSaufB_def, bankSaufC_def,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_lt]; constructor <;> norm_num
  have hh1_val : |h₁ - 0.1555| < 1e-4 := by
    dsimp only [h₁, m₁]
    simp only [bankBigK_def, bankSmallK_def, bankSaufA_def, bankSaufB_def, bankSaufC_def,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_lt]; constructor <;> norm_num
  have h0_val : |bankMAUF 0 0 0 - bankPaperG11| < 1e-4 := by
    rw [h0]
    simp only [bankBigK_def, bankSmallK_def, bankSaufA_def, bankPaperG11,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_lt]
    constructor <;> norm_num
  have hX0 := bank_mauf_at_equilibrium 0
  have hdiff : |bankMAUF 0 bankX0 bankU0 - bankPaperG11| > 0.2 := by
    have hge : 0.2042 ≤ bankMAUF 0 bankX0 bankU0 - bankPaperG11 := by
      dsimp only [bankPaperG11]; linarith
    exact lt_of_lt_of_le (by norm_num) (hge.trans (le_abs_self _))
  exact ⟨hexp, hq_val, hh0_val, hh1_val, h0_val, hX0, hdiff⟩

end PiecewiseApproxErrata

end Papers.arxiv_2109_01428
