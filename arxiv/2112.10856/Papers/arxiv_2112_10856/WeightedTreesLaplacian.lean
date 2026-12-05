module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Mariela Morillas, "Expressions and
   characterizations for the Moore-Penrose inverse", arXiv:2112.10856,
   https://arxiv.org/abs/2112.10856, DOI: https://doi.org/10.13001/ela.2023.7315. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10856.WeightedTrees

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Laplacian Formulas and `P_4` Counterexamples for Weighted Tree Distance Matrices

Formalization of the explicit Laplacian formula for `D† e`, Proposition 5.1, the repaired
Kurata--Bapat Theorem 11, and the `P_4` counterexamples in Section 5.1 of Patricia Mariela Morillas,
"Expressions and characterizations for the Moore--Penrose inverse" (`arXiv:2112.10856`,
`main.tex`, lines 1290--1346). All theorems hold under standard Lean
axioms.

## Main declarations

* Explicit `D† e`, Proposition 5.1, and Repaired Kurata--Bapat Theorem 11
  (`main.tex:1290-1296, 1328-1346`): `treeU`, `treeUCorrected`,
  `weightedTreeDistMatrix_pinv_mulVec_one_eq_lap`,
  `weightedTreeDistMatrix_add_mulVec_lap_tau_eq_one`,
  `one_dotProduct_weightedTreeDistMatrix_pinv_mulVec_one`, `treeU_eq_lap_mulVec_tau`
  (`P MPI D wtree u Ldelta` / `E MPI D wtree u e`), `treeUCorrected_eq_lap_mulVec_tau`,
  `weightedTreeDistMatrix_pinv_eq_laplacian_sub` (repaired `E MPI D wtree L tau u`).
* Erratum counterexamples on `P_4` with weights `(1, 1, -2)`: `pathFourWeights`,
  `pathFourWeights_kurataBapat_standing`, `refuted_kurataBapat_thm11_plus`,
  `not_forall_weightedTree_pinv_eq_laplacian_add_treeU`, `refuted_weightedTree_add_oneInverse`.

## Formalization Notes

* Eqs. `(5.1)`--`(5.2)` (`E MPI D wtree L tau u` and `E MPI D wtree u`, citing
  Kurata--Bapat 2016 Theorem 11) write `u = (1 / 2) * (D† e + (eᵀ D† e / 4) * τ)` with `+`, which
  fails whenever `eᵀ D† e ≠ 0` (`refuted_kurataBapat_thm11_plus` on `P_4` with weights
  `(1, 1, -2)`). With `-` (`treeUCorrected`), the identity holds for every weighted tree whose
  nonzero edge weights sum to `0` (`weightedTreeDistMatrix_pinv_eq_laplacian_sub`), while literal
  Proposition 5.1 (`treeU_eq_lap_mulVec_tau`) holds for `treeU` as written.
* Prose at `main.tex:1309-1310` refers to `D + α τ τᵀ` rather than `(D + α τ τᵀ)⁻¹` as a
  `{1, 3, 4}`-inverse of `D`; `WeightedTrees` proves `(D + α τ τᵀ)⁻¹` is a `{1, 3, 4}`-inverse,
  while `refuted_weightedTree_add_oneInverse` disproves `{1}`-inversion of `D + α τ τᵀ` on `P_4`.
-/

public section

namespace Papers.arxiv_2112_10856

open scoped BigOperators InnerProduct InnerProductSpace Matrix

section RepairedFormulaAndLaplacianExpression

variable {V : Type*} [Fintype V]

/-- Vector `u = (1 / 2) * (D† e + ((eᵀ D† e) / 4) * τ)` appearing in the unadjusted statement
of the tree pseudoinverse formula. -/
noncomputable def treeU (D : Matrix V V ℝ) (τ : V → ℝ) : V → ℝ :=
  (1 / 2 : ℝ) • (D.pinv *ᵥ (1 : V → ℝ) + (((1 : V → ℝ) ⬝ᵥ (D.pinv *ᵥ (1 : V → ℝ))) / 4) • τ)

/-- Unfolded formula for `treeU`. -/
theorem treeU_def (D : Matrix V V ℝ) (τ : V → ℝ) :
    treeU D τ =
      (1 / 2 : ℝ) • (D.pinv *ᵥ (1 : V → ℝ) +
        (((1 : V → ℝ) ⬝ᵥ (D.pinv *ᵥ (1 : V → ℝ))) / 4) • τ) := by rfl

/-- Entry formula for `treeU`. -/
@[simp]
theorem treeU_apply (D : Matrix V V ℝ) (τ : V → ℝ) (i : V) :
    treeU D τ i =
      (1 / 2 : ℝ) * ((D.pinv *ᵥ (1 : V → ℝ)) i +
        (((1 : V → ℝ) ⬝ᵥ (D.pinv *ᵥ (1 : V → ℝ))) / 4) * τ i) := by rfl

/-- Repaired vector `u_corr = (1 / 2) * (D† e - ((eᵀ D† e) / 4) * τ)` making
`D† = -(1 / 2) L + u_corr τᵀ + τ u_corrᵀ` hold for all weighted trees with zero total weight. -/
noncomputable def treeUCorrected (D : Matrix V V ℝ) (τ : V → ℝ) : V → ℝ :=
  (1 / 2 : ℝ) • (D.pinv *ᵥ (1 : V → ℝ) - (((1 : V → ℝ) ⬝ᵥ (D.pinv *ᵥ (1 : V → ℝ))) / 4) • τ)

/-- Unfolded formula for `treeUCorrected`. -/
theorem treeUCorrected_def (D : Matrix V V ℝ) (τ : V → ℝ) :
    treeUCorrected D τ =
      (1 / 2 : ℝ) • (D.pinv *ᵥ (1 : V → ℝ) -
        (((1 : V → ℝ) ⬝ᵥ (D.pinv *ᵥ (1 : V → ℝ))) / 4) • τ) := by rfl

/-- Entry formula for `treeUCorrected`. -/
@[simp]
theorem treeUCorrected_apply (D : Matrix V V ℝ) (τ : V → ℝ) (i : V) :
    treeUCorrected D τ i =
      (1 / 2 : ℝ) * ((D.pinv *ᵥ (1 : V → ℝ)) i -
        (((1 : V → ℝ) ⬝ᵥ (D.pinv *ᵥ (1 : V → ℝ))) / 4) * τ i) := by rfl

/-- Explicit formula for `D† e` in terms of `L τ` for any weighted tree with zero total weight,
holding regardless of whether `τᵀ L τ = 0`:
`D† e = ‖τ‖⁻² L τ - ((τᵀ L τ) / ‖τ‖⁴) τ`. -/
theorem weightedTreeDistMatrix_pinv_mulVec_one_eq_lap [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) :
    let D := weightedTreeDistMatrix T hT w hw_symm
    let L := weightedTreeLap T w
    let τ := treeTau T
    D.pinv *ᵥ (1 : V → ℝ) =
      (‖WithLp.toLp 2 τ‖ ^ 2)⁻¹ • (L *ᵥ τ) -
        ((τ ⬝ᵥ (L *ᵥ τ)) / ‖WithLp.toLp 2 τ‖ ^ 4) • τ := by
  dsimp only
  let D := weightedTreeDistMatrix T hT w hw_symm
  let L := weightedTreeLap T w
  let τ := treeTau T
  let nτ : ℝ := ‖WithLp.toLp 2 τ‖
  have hnτ_pos : 0 < nτ := norm_toLp_treeTau_pos hT
  have hsq : nτ ^ 2 = τ ⬝ᵥ τ := norm_sq_treeTau_eq_dot T
  have hDLτ : D *ᵥ (L *ᵥ τ) = (nτ ^ 2) • (1 : V → ℝ) - (2 : ℝ) • τ := by
    rw [Matrix.mulVec_mulVec,
      weightedTreeDistMatrix_mul_weightedTreeLap T hT w hw_symm hw_edge,
      Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, Matrix.smul_mulVec,
      Matrix.one_mulVec, ← hsq]
    rfl
  have hmul := congrArg (D.pinv *ᵥ ·) hDLτ
  rw [Matrix.mulVec_mulVec, pinv_mul_weightedTreeDistMatrix_eq T hT w hw_symm hw_edge hw_sum,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    weightedTreeDistMatrix_pinv_mulVec_tau T hT w hw_symm hw_edge hw_sum, smul_zero, sub_zero]
    at hmul
  have hdiv : (nτ ^ 2)⁻¹ • (L *ᵥ τ) -
      ((nτ ^ 2)⁻¹ * ((nτ ^ 2)⁻¹ * (τ ⬝ᵥ (L *ᵥ τ)))) • τ = D.pinv *ᵥ (1 : V → ℝ) := by
    have h1 := congrArg ((nτ ^ 2)⁻¹ • ·) hmul
    simpa [smul_sub, smul_smul, hnτ_pos.ne'] using h1
  have hcoeff : (nτ ^ 2)⁻¹ * ((nτ ^ 2)⁻¹ * (τ ⬝ᵥ (L *ᵥ τ))) =
      (τ ⬝ᵥ (L *ᵥ τ)) / nτ ^ 4 := by
    field_simp [hnτ_pos.ne']
  rw [hcoeff] at hdiv
  exact hdiv.symm

/-- Linear system step `(D + (2 / (τᵀ L τ)) τ τᵀ) (‖τ‖⁻² L τ) = e` when `τᵀ L τ ≠ 0`. -/
theorem weightedTreeDistMatrix_add_mulVec_lap_tau_eq_one [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hτLτ : treeTau T ⬝ᵥ (weightedTreeLap T w *ᵥ treeTau T) ≠ 0) :
    let D := weightedTreeDistMatrix T hT w hw_symm
    let L := weightedTreeLap T w
    let τ := treeTau T
    (D + (2 / (τ ⬝ᵥ (L *ᵥ τ))) • Matrix.vecMulVec τ τ) *ᵥ
        ((‖WithLp.toLp 2 τ‖ ^ 2)⁻¹ • (L *ᵥ τ)) = (1 : V → ℝ) := by
  dsimp only
  let D := weightedTreeDistMatrix T hT w hw_symm
  let L := weightedTreeLap T w
  let τ := treeTau T
  let nτ : ℝ := ‖WithLp.toLp 2 τ‖
  have hnτ_pos : 0 < nτ := norm_toLp_treeTau_pos hT
  have hsq : nτ ^ 2 = τ ⬝ᵥ τ := norm_sq_treeTau_eq_dot T
  have hDLτ : D *ᵥ (L *ᵥ τ) = (nτ ^ 2) • (1 : V → ℝ) - (2 : ℝ) • τ := by
    rw [Matrix.mulVec_mulVec,
      weightedTreeDistMatrix_mul_weightedTreeLap T hT w hw_symm hw_edge,
      Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, Matrix.smul_mulVec,
      Matrix.one_mulVec, ← hsq]
    rfl
  change (D + (2 / (τ ⬝ᵥ (L *ᵥ τ))) • Matrix.vecMulVec τ τ) *ᵥ ((nτ ^ 2)⁻¹ • (L *ᵥ τ)) = 1
  rw [Matrix.add_mulVec, Matrix.mulVec_smul, hDLτ, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
  have hτLτ' : τ ⬝ᵥ (L *ᵥ τ) ≠ 0 := hτLτ
  field_simp [hτLτ', hnτ_pos.ne']
  ring

/-- Quadratic identity `eᵀ D† e = -2 (τᵀ L τ) / ‖τ‖⁴`. -/
theorem one_dotProduct_weightedTreeDistMatrix_pinv_mulVec_one [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) :
    let D := weightedTreeDistMatrix T hT w hw_symm
    let L := weightedTreeLap T w
    let τ := treeTau T
    (1 : V → ℝ) ⬝ᵥ (D.pinv *ᵥ (1 : V → ℝ)) =
      -(2 * (τ ⬝ᵥ (L *ᵥ τ)) / ‖WithLp.toLp 2 τ‖ ^ 4) := by
  dsimp only
  let D := weightedTreeDistMatrix T hT w hw_symm
  let L := weightedTreeLap T w
  let τ := treeTau T
  have heL : (1 : V → ℝ) ⬝ᵥ (L *ᵥ τ) = 0 := by
    rw [Matrix.dotProduct_mulVec (1 : V → ℝ) L τ]
    have heL' : (1 : V → ℝ) ᵥ* L = 0 := by
      have hsym : Lᵀ = L := isSymm_weightedTreeLap T hw_symm
      rw [← hsym, Matrix.vecMul_transpose, weightedTreeLap_mulVec_one_eq_zero T w]
    rw [heL', zero_dotProduct]
  change (1 : V → ℝ) ⬝ᵥ (D.pinv *ᵥ (1 : V → ℝ)) = _
  rw [weightedTreeDistMatrix_pinv_mulVec_one_eq_lap T hT w hw_symm hw_edge hw_sum,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, heL, smul_zero, zero_sub,
    one_dotProduct_treeTau hT, smul_eq_mul]
  ring

/-- Expression for `treeU` in terms of `L *ᵥ τ` when `τᵀ L τ ≠ 0` and nonzero edge weights sum
to `0`: `treeU D τ = (1 / 2) * (‖τ‖⁻² L τ - (3 (τᵀ L τ) / (2 ‖τ‖⁴)) τ)`. -/
theorem treeU_eq_lap_mulVec_tau [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0)
    (hτLτ : treeTau T ⬝ᵥ (weightedTreeLap T w *ᵥ treeTau T) ≠ 0) :
    let D := weightedTreeDistMatrix T hT w hw_symm
    let L := weightedTreeLap T w
    let τ := treeTau T
    treeU D τ =
      (1 / 2 : ℝ) • ((‖WithLp.toLp 2 τ‖ ^ 2)⁻¹ • (L *ᵥ τ) -
        (3 * (τ ⬝ᵥ (L *ᵥ τ)) / (2 * ‖WithLp.toLp 2 τ‖ ^ 4)) • τ) := by
  dsimp only
  let D := weightedTreeDistMatrix T hT w hw_symm
  let L := weightedTreeLap T w
  let τ := treeTau T
  let α : ℝ := 2 / (τ ⬝ᵥ (L *ᵥ τ))
  have hα : α ≠ 0 := div_ne_zero two_ne_zero hτLτ
  have hU := isUnit_weightedTreeDistMatrix_add_vecMulVec T hT w hw_symm hw_edge hw_sum hα
  have hdet : IsUnit (D + α • Matrix.vecMulVec τ τ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hsol : (D + α • Matrix.vecMulVec τ τ)⁻¹ *ᵥ (1 : V → ℝ) =
      (‖WithLp.toLp 2 τ‖ ^ 2)⁻¹ • (L *ᵥ τ) := by
    have hstep : (D + α • Matrix.vecMulVec τ τ) *ᵥ ((‖WithLp.toLp 2 τ‖ ^ 2)⁻¹ • (L *ᵥ τ)) =
        (1 : V → ℝ) :=
      weightedTreeDistMatrix_add_mulVec_lap_tau_eq_one T hT w hw_symm hw_edge hτLτ
    have hm := congrArg ((D + α • Matrix.vecMulVec τ τ)⁻¹ *ᵥ ·) hstep
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hm
    exact hm.symm
  have hDe : D.pinv *ᵥ (1 : V → ℝ) =
      (‖WithLp.toLp 2 τ‖ ^ 2)⁻¹ • (L *ᵥ τ) -
        ((τ ⬝ᵥ (L *ᵥ τ)) / ‖WithLp.toLp 2 τ‖ ^ 4) • τ := by
    have hp := weightedTreeDistMatrix_pinv_mulVec_one T hT w hw_symm hw_edge hw_sum hα
    rw [hsol] at hp
    have hcoeff : 2 / (α * ‖WithLp.toLp 2 τ‖ ^ 4) =
        (τ ⬝ᵥ (L *ᵥ τ)) / ‖WithLp.toLp 2 τ‖ ^ 4 := by
      dsimp [α]; field_simp [hτLτ]
    rwa [hcoeff] at hp
  rw [treeU_def,
    one_dotProduct_weightedTreeDistMatrix_pinv_mulVec_one T hT w hw_symm hw_edge hw_sum, hDe]
  congr 1
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Laplacian formula for the repaired vector `treeUCorrected`:
`treeUCorrected D τ = (1 / 2) * (‖τ‖⁻² L τ - ((τᵀ L τ) / (2 ‖τ‖⁴)) τ)`. -/
theorem treeUCorrected_eq_lap_mulVec_tau [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) :
    let D := weightedTreeDistMatrix T hT w hw_symm
    let L := weightedTreeLap T w
    let τ := treeTau T
    treeUCorrected D τ =
      (1 / 2 : ℝ) • ((‖WithLp.toLp 2 τ‖ ^ 2)⁻¹ • (L *ᵥ τ) -
        ((τ ⬝ᵥ (L *ᵥ τ)) / (2 * ‖WithLp.toLp 2 τ‖ ^ 4)) • τ) := by
  dsimp only
  rw [treeUCorrected_def,
    one_dotProduct_weightedTreeDistMatrix_pinv_mulVec_one T hT w hw_symm hw_edge hw_sum,
    weightedTreeDistMatrix_pinv_mulVec_one_eq_lap T hT w hw_symm hw_edge hw_sum]
  congr 1
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- For every weighted tree whose nonzero edge weights sum to `0`, the Moore--Penrose inverse of
its distance matrix satisfies `D† = -(1 / 2) L + u_corr τᵀ + τ u_corrᵀ` where
`u_corr = (1 / 2) * (D† e - ((eᵀ D† e) / 4) * τ)`. -/
theorem weightedTreeDistMatrix_pinv_eq_laplacian_sub [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (w : V → V → ℝ) (hw_symm : ∀ i j, w i j = w j i)
    (hw_edge : ∀ {i j}, T.Adj i j → w i j ≠ 0)
    (hw_sum : treeTotalWeight T w hw_symm = 0) :
    let D := weightedTreeDistMatrix T hT w hw_symm
    let L := weightedTreeLap T w
    let τ := treeTau T
    let u := treeUCorrected D τ
    D.pinv = -(1 / 2 : ℝ) • L + Matrix.vecMulVec u τ + Matrix.vecMulVec τ u := by
  dsimp only
  let D := weightedTreeDistMatrix T hT w hw_symm
  let L := weightedTreeLap T w
  let τ := treeTau T
  let u := treeUCorrected D τ
  let nτ : ℝ := ‖WithLp.toLp 2 τ‖
  have hDpinv_herm : D.pinv.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose,
      (weightedTreeDistMatrix_isHermitian T hT w hw_symm).eq]
  have hDpinv_symm : D.pinvᵀ = D.pinv := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hDpinv_herm
  have hDL := weightedTreeDistMatrix_mul_weightedTreeLap T hT w hw_symm hw_edge
  have hL_left := congrArg (D.pinv * ·) hDL
  rw [← Matrix.mul_assoc,
    pinv_mul_weightedTreeDistMatrix_eq T hT w hw_symm hw_edge hw_sum,
    Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.mul_vecMulVec, Matrix.mul_smul, Matrix.mul_one] at hL_left
  have hτL_eq : (Matrix.vecMulVec τ τ) * L = Matrix.vecMulVec τ (L *ᵥ τ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
    have hLj : ∑ k : V, τ k * L k j = (L *ᵥ τ) j := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsym : L k j = L j k := by
        simpa using congrFun (congrFun (isSymm_weightedTreeLap T hw_symm).eq j) k
      rw [hsym, mul_comm]
    rw [hLj]
  rw [hτL_eq] at hL_left
  have hDe_eq : D.pinv *ᵥ (1 : V → ℝ) +
      (((τ ⬝ᵥ (L *ᵥ τ)) / nτ ^ 4) • τ) = (nτ ^ 2)⁻¹ • (L *ᵥ τ) := by
    dsimp only [D, L, τ, nτ]
    rw [weightedTreeDistMatrix_pinv_mulVec_one_eq_lap T hT w hw_symm hw_edge hw_sum]
    ext i; simp
  have heDe : ((1 : V → ℝ) ⬝ᵥ (D.pinv *ᵥ (1 : V → ℝ))) =
      -(2 * (τ ⬝ᵥ (L *ᵥ τ)) / nτ ^ 4) :=
    one_dotProduct_weightedTreeDistMatrix_pinv_mulVec_one T hT w hw_symm hw_edge hw_sum
  ext i j
  have hij := congrFun (congrFun hL_left i) j
  have hDe_j := congrFun hDe_eq j
  change L i j - (nτ ^ 2)⁻¹ * (τ i * (L *ᵥ τ) j) =
    (D.pinv *ᵥ (1 : V → ℝ)) i * τ j - 2 * D.pinv i j at hij
  change (D.pinv *ᵥ (1 : V → ℝ)) j + (τ ⬝ᵥ (L *ᵥ τ)) / nτ ^ 4 * τ j =
    (nτ ^ 2)⁻¹ * (L *ᵥ τ) j at hDe_j
  have hpinv_ij : D.pinv i j =
      -(1 / 2 : ℝ) * L i j + (1 / 2 : ℝ) * ((D.pinv *ᵥ (1 : V → ℝ)) i * τ j +
        τ i * ((nτ ^ 2)⁻¹ * (L *ᵥ τ) j)) := by linarith
  have hLτj : (nτ ^ 2)⁻¹ * (L *ᵥ τ) j =
      (D.pinv *ᵥ (1 : V → ℝ)) j -
        (1 / 2 : ℝ) * ((1 : V → ℝ) ⬝ᵥ (D.pinv *ᵥ (1 : V → ℝ))) * τ j := by
    rw [heDe, ← hDe_j]
    ring
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    treeUCorrected_apply, smul_eq_mul]
  change D.pinv i j = -(1 / 2 : ℝ) * L i j +
      (1 / 2 : ℝ) * ((D.pinv *ᵥ (1 : V → ℝ)) i -
        ((1 : V → ℝ) ⬝ᵥ (D.pinv *ᵥ (1 : V → ℝ))) / 4 * τ i) * τ j +
      τ i * ((1 / 2 : ℝ) * ((D.pinv *ᵥ (1 : V → ℝ)) j -
        ((1 : V → ℝ) ⬝ᵥ (D.pinv *ᵥ (1 : V → ℝ))) / 4 * τ j))
  rw [hpinv_ij, hLτj]
  ring

end RepairedFormulaAndLaplacianExpression

section ErratumThreeCounterexample

/-- Explicit edge weights `(1, 1, -2)` on the 4-vertex path `0 — 1 — 2 — 3`. -/
def pathFourWeights (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -2
  else 0

/-- Unfolded definition of `pathFourWeights`. -/
theorem pathFourWeights_def :
    pathFourWeights = fun i j : Fin 4 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 : ℝ)
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -2
      else 0 := by rfl

/-- Entry formula for `pathFourWeights`. -/
@[simp]
theorem pathFourWeights_apply (i j : Fin 4) :
    pathFourWeights i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 : ℝ)
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -2
      else 0 := by rfl

/-- Symmetry of `pathFourWeights`. -/
theorem pathFourWeights_symm (i j : Fin 4) :
    pathFourWeights i j = pathFourWeights j i := by
  fin_cases i <;> fin_cases j <;> norm_num

/-- Nonvanishing of `pathFourWeights` on every edge of `pathGraph 4`. -/
theorem pathFourWeights_edge_ne_zero {i j : Fin 4}
    (hadj : (SimpleGraph.pathGraph 4).Adj i j) :
    pathFourWeights i j ≠ 0 := by
  rw [SimpleGraph.pathGraph_adj] at hadj
  fin_cases i <;> fin_cases j <;> simp_all [pathFourWeights]

/-- Vanishing of `pathFourWeights` on all non-edges of `pathGraph 4`. -/
theorem pathFourWeights_nonedge_eq_zero {i j : Fin 4}
    (hnadj : ¬ (SimpleGraph.pathGraph 4).Adj i j) :
    pathFourWeights i j = 0 := by
  rw [SimpleGraph.pathGraph_adj] at hnadj
  fin_cases i <;> fin_cases j <;> simp_all [pathFourWeights]

private lemma pathFour_neighborFinset (i : Fin 4) :
    (SimpleGraph.pathGraph 4).neighborFinset i =
      match i with | 0 => {1} | 1 => {0, 2} | 2 => {1, 3} | 3 => {2} := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]

private lemma pathFour_treeTau :
    treeTau (SimpleGraph.pathGraph 4) = ![1, 0, 0, 1] := by
  have hdeg : ∀ i : Fin 4, (SimpleGraph.pathGraph 4).degree i =
      if i = 0 ∨ i = 3 then 1 else 2 := fun i ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, pathFour_neighborFinset i]
    fin_cases i <;> simp
  ext i
  fin_cases i <;> simp [treeTau_apply, hdeg] <;> norm_num

/-- Non-vacuity witness: `pathGraph 4` with `pathFourWeights` satisfies all standing weighted-tree
assumptions (tree, symmetry, nonzero edges, zero non-edges, total weight `0`, and
`τᵀ L τ ≠ 0`). -/
theorem pathFourWeights_kurataBapat_standing :
    (SimpleGraph.pathGraph 4).IsTree ∧
      (∀ i j, pathFourWeights i j = pathFourWeights j i) ∧
      (∀ {i j}, (SimpleGraph.pathGraph 4).Adj i j → pathFourWeights i j ≠ 0) ∧
      (∀ {i j}, ¬ (SimpleGraph.pathGraph 4).Adj i j → pathFourWeights i j = 0) ∧
      treeTotalWeight (SimpleGraph.pathGraph 4) pathFourWeights pathFourWeights_symm = 0 ∧
      treeTau (SimpleGraph.pathGraph 4) ⬝ᵥ
        (weightedTreeLap (SimpleGraph.pathGraph 4) pathFourWeights *ᵥ
          treeTau (SimpleGraph.pathGraph 4)) = 1 / 2 := by
  refine ⟨SimpleGraph.isTree_pathGraph_add_one 3, pathFourWeights_symm,
    pathFourWeights_edge_ne_zero, pathFourWeights_nonedge_eq_zero, ?_, ?_⟩
  · rw [treeTotalWeight_eq_sum_sum_div_two (SimpleGraph.pathGraph 4) pathFourWeights
      pathFourWeights_symm pathFourWeights_nonedge_eq_zero]
    simp [Fin.sum_univ_four, pathFourWeights]
    norm_num
  · rw [dotProduct, Fin.sum_univ_four]
    simp only [weightedTreeLap_mulVec_apply, pathFour_treeTau, pathFour_neighborFinset,
      Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), pathFourWeights_apply]
    norm_num

/-- Counterexample on `P_4` with weights `(1, 1, -2)`: the plus-sign formula
`D† = -(1 / 2) L + u τᵀ + τ uᵀ` with `u = (1 / 2) (D† e + ((eᵀ D† e) / 4) τ)` is false. -/
theorem refuted_kurataBapat_thm11_plus :
    let T := SimpleGraph.pathGraph 4
    let hT := SimpleGraph.isTree_pathGraph_add_one 3
    let D := weightedTreeDistMatrix T hT pathFourWeights pathFourWeights_symm
    let L := weightedTreeLap T pathFourWeights
    let τ := treeTau T
    D.pinv ≠
      -(1 / 2 : ℝ) • L + Matrix.vecMulVec (treeU D τ) τ + Matrix.vecMulVec τ (treeU D τ) := by
  intro T hT D L τ heq
  obtain ⟨_, _, _, _, hw_sum, hτLτ⟩ := pathFourWeights_kurataBapat_standing
  have hrep := weightedTreeDistMatrix_pinv_eq_laplacian_sub T hT pathFourWeights
    pathFourWeights_symm pathFourWeights_edge_ne_zero hw_sum
  have hdiff : Matrix.vecMulVec (treeU D τ - treeUCorrected D τ) τ +
      Matrix.vecMulVec τ (treeU D τ - treeUCorrected D τ) = 0 := by
    have h0 : (-(1 / 2 : ℝ) • L + Matrix.vecMulVec (treeU D τ) τ +
          Matrix.vecMulVec τ (treeU D τ)) -
        (-(1 / 2 : ℝ) • L + Matrix.vecMulVec (treeUCorrected D τ) τ +
          Matrix.vecMulVec τ (treeUCorrected D τ)) = 0 := by
      rw [← heq, ← hrep, sub_self]
    ext i j
    have hij := congrFun (congrFun h0 i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.sub_apply, Matrix.zero_apply] at hij ⊢
    linarith
  have heDe := one_dotProduct_weightedTreeDistMatrix_pinv_mulVec_one T hT pathFourWeights
    pathFourWeights_symm pathFourWeights_edge_ne_zero hw_sum
  have hτ0 : τ 0 = 1 := by
    dsimp [τ, T]
    rw [pathFour_treeTau]
    norm_num
  have hpos : 0 < ‖WithLp.toLp 2 τ‖ ^ 4 := pow_pos (norm_toLp_treeTau_pos hT) 4
  have hne0 : (1 : Fin 4 → ℝ) ⬝ᵥ (D.pinv *ᵥ (1 : Fin 4 → ℝ)) ≠ 0 := by
    rw [heDe, hτLτ]
    have h1 : -(2 * (1 / 2 : ℝ) / ‖WithLp.toLp 2 τ‖ ^ 4) = -(1 / ‖WithLp.toLp 2 τ‖ ^ 4) := by
      ring
    rw [h1, neg_ne_zero]
    exact div_ne_zero one_ne_zero hpos.ne'
  have h00 := congrFun (congrFun hdiff 0) 0
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply, treeU_apply,
    treeUCorrected_apply, Matrix.zero_apply, hτ0] at h00
  have hzero : (1 : Fin 4 → ℝ) ⬝ᵥ (D.pinv *ᵥ (1 : Fin 4 → ℝ)) = 0 := by linarith
  exact hne0 hzero

/-- Universal negation of the plus-sign pseudoinverse formula over weighted trees whose nonzero
edge weights sum to `0`. -/
theorem not_forall_weightedTree_pinv_eq_laplacian_add_treeU :
    ¬ (∀ (T : SimpleGraph (Fin 4)) [DecidableRel T.Adj] (hT : T.IsTree) (w : Fin 4 → Fin 4 → ℝ)
        (hw_symm : ∀ i j, w i j = w j i),
        (∀ {i j}, T.Adj i j → w i j ≠ 0) →
        (∀ {i j}, ¬ T.Adj i j → w i j = 0) →
        treeTotalWeight T w hw_symm = 0 →
        (weightedTreeDistMatrix T hT w hw_symm).pinv =
          -(1 / 2 : ℝ) • weightedTreeLap T w +
            Matrix.vecMulVec (treeU (weightedTreeDistMatrix T hT w hw_symm) (treeTau T))
              (treeTau T) +
            Matrix.vecMulVec (treeTau T)
              (treeU (weightedTreeDistMatrix T hT w hw_symm) (treeTau T))) := by
  intro h
  obtain ⟨hT, hw_symm, hw_edge, hw_nonedge, hw_sum, _⟩ := pathFourWeights_kurataBapat_standing
  exact refuted_kurataBapat_thm11_plus (h (SimpleGraph.pathGraph 4) hT pathFourWeights hw_symm
    hw_edge hw_nonedge hw_sum)

/-- Counterexample on `P_4` with weights `(1, 1, -2)` refuting the prose slip at
`main.tex:1309-1310`: for every `α : ℝ`, `D + α τ τᵀ` itself fails `{1}`-inversion (and hence
is not a `{1, 3, 4}`-inverse) of `D`, whereas `(D + α τ τᵀ)⁻¹` is. -/
theorem refuted_weightedTree_add_oneInverse :
    let T := SimpleGraph.pathGraph 4
    let hT := SimpleGraph.isTree_pathGraph_add_one 3
    let D := weightedTreeDistMatrix T hT pathFourWeights pathFourWeights_symm
    let τ := treeTau T
    ∀ α : ℝ, D * (D + α • Matrix.vecMulVec τ τ) * D ≠ D := by
  intro T hT D τ α h1
  let L := weightedTreeLap T pathFourWeights
  let M₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![0, 1, 2, 0], ![1, 0, 1, -1], ![2, 1, 0, -2], ![0, -1, -2, 0]]
  have hLM₀ : L * M₀ = Matrix.vecMulVec τ (fun _ ↦ 1) - (2 : ℝ) • 1 := by
    ext j i
    have hentry : (L * M₀) j i = ∑ k ∈ T.neighborFinset j,
        (pathFourWeights j k)⁻¹ * (M₀ j i - M₀ k i) := by
      change (L *ᵥ fun k ↦ M₀ k i) j = _
      exact weightedTreeLap_mulVec_apply T pathFourWeights (fun k ↦ M₀ k i) j
    rw [hentry, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    dsimp [T, τ]
    rw [pathFour_treeTau]
    fin_cases j <;> fin_cases i <;>
      simp [M₀, pathFour_neighborFinset] <;> norm_num
  have hLD : L * (D - M₀) = 0 := by
    rw [Matrix.mul_sub,
      weightedTreeLap_mul_weightedTreeDistMatrix T hT pathFourWeights pathFourWeights_symm
        pathFourWeights_edge_ne_zero,
      hLM₀, sub_self]
  have hDeq : D = M₀ := by
    ext i j
    have hker : (fun k ↦ (D - M₀) k j) ∈ LinearMap.ker L.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext k
      have hkj := congrFun (congrFun hLD k) j
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hkj
    rw [weightedTreeLap_ker_eq_span_one T hT pathFourWeights pathFourWeights_symm
      pathFourWeights_edge_ne_zero] at hker
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hker
    have hjj : (D - M₀) j j = 0 := by
      rw [Matrix.sub_apply]
      dsimp [D]
      rw [weightedTreeDistMatrix_self]
      fin_cases j <;> simp [M₀]
    have hc_j := congrFun hc j
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hc_j
    have hc0 : c = 0 := hc_j.trans hjj
    have hc_i := congrFun hc i
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hc0, Matrix.sub_apply] at hc_i
    linarith
  obtain ⟨_, _, _, _, hw_sum, _⟩ := pathFourWeights_kurataBapat_standing
  have hDτ : D *ᵥ τ = 0 := by
    rw [weightedTreeDistMatrix_mulVec_treeTau T hT pathFourWeights pathFourWeights_symm
      pathFourWeights_edge_ne_zero, hw_sum, zero_smul]
  have hD_add : D * (D + α • Matrix.vecMulVec τ τ) * D = D * D * D := by
    have hDB : D * (α • Matrix.vecMulVec τ τ) = 0 := by
      rw [Matrix.mul_smul, Matrix.mul_vecMulVec, hDτ]
      ext i j; simp
    rw [Matrix.mul_add, hDB, add_zero]
  rw [hD_add, hDeq] at h1
  have h00 := congrFun (congrFun h1 0) 0
  have hlhs : (M₀ * M₀ * M₀) 0 0 = 4 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    simp [M₀]
    norm_num
  have hrhs : M₀ 0 0 = 0 := by simp [M₀]
  rw [hlhs, hrhs] at h00
  norm_num at h00

end ErratumThreeCounterexample

end Papers.arxiv_2112_10856
