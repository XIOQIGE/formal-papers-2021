module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyue Zhang, Bingjie Li, "Exterior Point
   Method for Completely Positive Factorization", arXiv:2102.08048 (v1),
   https://arxiv.org/abs/2102.08048. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Geometry.RealAlgebraic.CriticalValues
public import Papers.arxiv_2102_08048.Defs
public import Papers.arxiv_2102_08048.FactorizationModel
public import Papers.arxiv_2102_08048.ModifiedNCG
public import Papers.arxiv_2102_08048.StationaryOptimality
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Global Optimality, Critical-Value Finiteness, and Coercivity

Formalization of Section 2.3 (`lines 381–463`: Proposition 3, the full-rank criterion
`f(X) < 1 / 4`, polynomial-piece critical values and finiteness of `epmCriticalValues`, coercivity
and compact sublevel sets connecting to `ModifiedNCG` Theorem 5, Theorem 2 `\label{thm:f_min}`,
and Theorem 3 `\label{cond:WX_k}`) of Zhenyue Zhang and Bingjie Li, *Exterior Point Method for
Completely Positive Factorization* (`arXiv:2102.08048v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.08048».rank_eq_card_of_epmObj_lt_quarter`,
  `quarter_le_epmObj_of_rank_lt`: full-row-rank criterion `epmObj W lam X < 1 / 4 → X.rank = |r|`.
- `Papers.«arxiv-2102.08048».IsStationaryPoint.prop_global_opt_tfae`,
  `IsStationaryPoint.isMinOn_epmObj_univ_iff_mem_rowOrthonormalSet`,
  `IsStationaryPoint.exterior_of_pos_of_rank_eq`: Proposition 3 (`\label{prop:global opt}`) and
  exterior-point characterization of non-global full-rank stationary points.
- `Papers.«arxiv-2102.08048».polyPieceMvPoly`, `eval_polyPieceMvPoly`,
  `epmCriticalValues_finite`, `epmPosCriticalValues_finite`, `sInf_mem_epmPosCriticalValues`,
  `zero_lt_sInf_epmPosCriticalValues`: polynomial pieces `f_T`, algebraic-Sard finiteness of
  `epmCriticalValues` and `epmPosCriticalValues`, and guarded `f_min > 0`.
- `Papers.«arxiv-2102.08048».frobenius_norm_sq_le_of_mul_transpose_sub_one`,
  `isBounded_epmObj_sublevel`, `isCompact_epmObj_sublevel`,
  `tendsto_epmGrad_zero_of_isMMPRPTrajectory`: coercivity, compact sublevel sets, and
  unconditional application of `ModifiedNCG` Theorem 5
  (`conv_CG_tendsto_zero_of_isBounded_sublevel`) to `epmObj W lam`.
- `Papers.«arxiv-2102.08048».tendsto_zero_of_epmObj_lt_epmPosCriticalValues`,
  `tendsto_zero_of_epmObj_lt_sInf_epmPosCriticalValues`,
  `tendsto_zero_of_isMMPRPTrajectory_lt_epmPosCriticalValues`: Theorem 2 (`\label{thm:f_min}`).
- `Papers.«arxiv-2102.08048».epmObj_cluster_eq_zero_of_cond_WX`,
  `epmObj_cluster_eq_zero_of_isMMPRPTrajectory_cond_WX`: Theorem 3 (`\label{cond:WX_k}`).

## Source correspondence

- Source file: `EPM_CPF.tex` (`arXiv:2102.08048v1`)
- Section 2.3 (`lines 385–403`, `\label{prop:global opt}`): Proposition 3 and `f(X) < 1 / 4`.
- Section 2.3 (`lines 405–420`, `\label{thm:f_min}`): finiteness of critical values and Theorem 2.
- Section 2.3 (`lines 423–462`, `\label{cond:WX_k}`): Theorem 3.

## Formalization Notes

Theorem 3 is verified with the full-rank guard `f(X) < 1 / 4` supplied by
`f(X_k) < α^2 / 4 < 1 / 4`; the prose remark at line 402 implicitly carries the full-rank
assumption of line 400 since `X = 0` is stationary with `0 ∈ P`.
-/

public section

namespace Papers.arxiv_2102_08048

open Filter Matrix Metric Set Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix

/-! ### 1. Full-Rank Criterion and Proposition 3 (`\label{prop:global opt}`) -/

section Proposition3

/-- Full-row-rank criterion (`line 400`): if `0 ≤ lam` and `epmObj W lam X < 1 / 4`, then `X` has
full row rank `Fintype.card r`. -/
theorem rank_eq_card_of_epmObj_lt_quarter {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {X : Matrix r rPlus ℝ} (hlt : epmObj W lam X < 1 / 4) : X.rank = Fintype.card r := by
  classical
  have hnorm_lt : ‖X * Xᵀ - 1‖ ^ 2 < 1 := by
    rw [epmObj_def] at hlt
    have hpen : 0 ≤ (lam / 2) * ‖negPart (W * X)‖ ^ 2 := by positivity
    linarith
  refine le_antisymm X.rank_le_card_height ?_
  by_contra hlt_rank
  push Not at hlt_rank
  let i : Fin (Fintype.card r) := ⟨X.rank, hlt_rank⟩
  have hsv0 : X.singularValue i = 0 := Matrix.singularValue_eq_zero_of_rank_le (by simp [i])
  have hterm : (1 - X.singularValue i ^ 2) ^ 2 = 1 := by rw [hsv0]; norm_num
  have hsum : 1 ≤ ∑ j : Fin (Fintype.card r), (1 - X.singularValue j ^ 2) ^ 2 :=
    calc
      (1 : ℝ) = (1 - X.singularValue i ^ 2) ^ 2 := hterm.symm
      _ ≤ ∑ j : Fin (Fintype.card r), (1 - X.singularValue j ^ 2) ^ 2 :=
        Finset.single_le_sum
          (fun (j : Fin (Fintype.card r)) _ ↦ sq_nonneg (1 - X.singularValue j ^ 2))
          (Finset.mem_univ i)
  rw [frobenius_norm_mul_transpose_sub_one_sq] at hnorm_lt
  linarith

/-- Contrapositive of `rank_eq_card_of_epmObj_lt_quarter`: any row-rank-deficient matrix satisfies
`1 / 4 ≤ epmObj W lam X` when `0 ≤ lam`. -/
theorem quarter_le_epmObj_of_rank_lt {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam) {X : Matrix r rPlus ℝ}
    (hrank : X.rank < Fintype.card r) : (1 / 4 : ℝ) ≤ epmObj W lam X := by
  by_contra hlt
  push Not at hlt
  exact hrank.ne (rank_eq_card_of_epmObj_lt_quarter hlam hlt)

/-- The zero matrix is always a stationary point of `epmObj W lam`. -/
theorem isStationaryPoint_zero {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) :
    IsStationaryPoint W lam (0 : Matrix r rPlus ℝ) := by
  simp [isStationaryPoint_iff]

/-- Proposition 3 (`(a) → (b)`): a full-row-rank stationary point in `nonnegImageSet rPlus W` is
row-orthonormal. -/
theorem IsStationaryPoint.mem_rowOrthonormalSet_of_mem_nonnegImageSet_of_rank_eq
    {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r] [Fintype rPlus]
    {W : Matrix n r ℝ} {lam : ℝ} {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X)
    (hP : X ∈ nonnegImageSet rPlus W) (hrank : X.rank = Fintype.card r) :
    X ∈ rowOrthonormalSet r rPlus := by
  have hneg0 : negPart (W * X) = 0 := negPart_eq_zero_iff.mpr (mem_nonnegImageSet_iff.mp hP)
  have hmul0 : (X * Xᵀ - 1) * X = 0 := by
    have hstat := isStationaryPoint_iff.mp hX
    rwa [hneg0, Matrix.mul_zero, smul_zero, add_zero] at hstat
  have hinj : Function.Injective Xᵀ.mulVec := by
    rw [← rank_eq_card_iff_mulVec_injective Xᵀ, Matrix.rank_transpose, hrank]
  have htr : Xᵀ * (X * Xᵀ - 1) = 0 := by
    have hsym : (X * Xᵀ - 1)ᵀ = X * Xᵀ - 1 := by
      simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one]
    calc
      Xᵀ * (X * Xᵀ - 1) = Xᵀ * (X * Xᵀ - 1)ᵀ := by rw [hsym]
      _ = ((X * Xᵀ - 1) * X)ᵀ := (Matrix.transpose_mul (X * Xᵀ - 1) X).symm
      _ = 0 := by rw [hmul0, Matrix.transpose_zero]
  rw [mem_rowOrthonormalSet_iff, ← sub_eq_zero]
  ext i j
  have hj : Xᵀ *ᵥ (fun k ↦ (X * Xᵀ - (1 : Matrix r r ℝ)) k j) = Xᵀ *ᵥ (0 : r → ℝ) := by
    rw [Matrix.mulVec_zero]
    ext a
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (congr_fun htr a) j
  exact congr_fun (hinj hj) i

/-- Proposition 3 (`(b) → (c)`): when `lam ≠ 0`, any row-orthonormal stationary point lies in
`nonnegImageSet rPlus W`. -/
theorem IsStationaryPoint.mem_nonnegImageSet_of_mem_rowOrthonormalSet {n r rPlus : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ}
    (hlam : lam ≠ 0) {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X)
    (hQ : X ∈ rowOrthonormalSet r rPlus) : X ∈ nonnegImageSet rPlus W := by
  have htr := hX.lam_mul_norm_negPart_sq_eq_trace
  rw [mem_rowOrthonormalSet_iff.mp hQ, sub_self, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.trace_zero] at htr
  rcases mul_eq_zero.mp htr with h0 | hnorm
  · exact absurd h0 hlam
  · exact mem_nonnegImageSet_iff.mpr
      (negPart_eq_zero_iff.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)))

/-- **Proposition 3 (`\label{prop:global opt}`)**: for a stationary point `X` with `lam ≠ 0`, full
row rank inside `ℙ`, membership in `ℚ`, and global feasibility `ℚ ∩ ℙ` are equivalent. -/
theorem IsStationaryPoint.prop_global_opt_tfae {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X) :
    List.TFAE
      [X ∈ nonnegImageSet rPlus W ∧ X.rank = Fintype.card r,
        X ∈ rowOrthonormalSet r rPlus,
        X ∈ rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W] := by
  tfae_have 1 → 2 := fun ⟨hP, hrank⟩ ↦
    hX.mem_rowOrthonormalSet_of_mem_nonnegImageSet_of_rank_eq hP hrank
  tfae_have 2 → 3 := fun hQ ↦ ⟨hQ, hX.mem_nonnegImageSet_of_mem_rowOrthonormalSet hlam hQ⟩
  tfae_have 3 → 1 := fun ⟨hQ, hP⟩ ↦ by
    refine ⟨hP, le_antisymm X.rank_le_card_height ?_⟩
    have h1 : (X * Xᵀ).rank = Fintype.card r := by
      rw [mem_rowOrthonormalSet_iff.mp hQ, Matrix.rank_one]
    rw [← h1]
    exact Matrix.rank_mul_le_left X Xᵀ
  tfae_finish

/-- Unfolding iff between `(a)` and `(b)` of Proposition 3. -/
theorem IsStationaryPoint.mem_nonnegImageSet_and_rank_iff_mem_rowOrthonormalSet
    {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r] [Fintype rPlus]
    {W : Matrix n r ℝ} {lam : ℝ} (hlam : lam ≠ 0) {X : Matrix r rPlus ℝ}
    (hX : IsStationaryPoint W lam X) :
    (X ∈ nonnegImageSet rPlus W ∧ X.rank = Fintype.card r) ↔ X ∈ rowOrthonormalSet r rPlus :=
  (hX.prop_global_opt_tfae hlam).out 1 2

/-- Unfolding iff between `(b)` and `(c)` of Proposition 3. -/
theorem IsStationaryPoint.mem_rowOrthonormalSet_iff_mem_inter {n r rPlus : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X) :
    X ∈ rowOrthonormalSet r rPlus ↔ X ∈ rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W :=
  (hX.prop_global_opt_tfae hlam).out 2 3

/-- Global-minimum characterization of Proposition 3 (`0 < lam`, nonempty feasible set). -/
theorem IsStationaryPoint.isMinOn_epmObj_univ_iff_mem_rowOrthonormalSet {n r rPlus : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hne : (rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W).Nonempty)
    {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X) :
    IsMinOn (epmObj W lam) Set.univ X ↔ X ∈ rowOrthonormalSet r rPlus := by
  rw [isMinOn_epmObj_univ_iff hlam hne X, hX.mem_rowOrthonormalSet_iff_mem_inter hlam.ne']

/-- Exterior-point property (`line 402`): any full-row-rank stationary point with
`0 < epmObj W lam X` (`0 < lam`) lies strictly in the exterior of both `rowOrthonormalSet` and
`nonnegImageSet`. -/
theorem IsStationaryPoint.exterior_of_pos_of_rank_eq {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 < lam)
    {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X) (hrank : X.rank = Fintype.card r)
    (hpos : 0 < epmObj W lam X) :
    X ∉ rowOrthonormalSet r rPlus ∧ X ∉ nonnegImageSet rPlus W := by
  have hnot_inter : X ∉ rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W := by
    intro hmem
    rw [epmObj_eq_zero_of_mem_inter hmem.1 hmem.2] at hpos
    exact lt_irrefl 0 hpos
  have hnot_Q : X ∉ rowOrthonormalSet r rPlus :=
    fun hQ ↦ hnot_inter ((hX.mem_rowOrthonormalSet_iff_mem_inter hlam.ne').mp hQ)
  have hnot_P : X ∉ nonnegImageSet rPlus W := fun hP ↦
    hnot_Q (hX.mem_rowOrthonormalSet_of_mem_nonnegImageSet_of_rank_eq hP hrank)
  exact ⟨hnot_Q, hnot_P⟩

end Proposition3

/-! ### 2. Polynomial Pieces and Finiteness of Critical Values -/

section CriticalValuesFiniteness

private noncomputable def boolIndicator {n rPlus : Type*} (b : n × rPlus → Bool) :
    Matrix n rPlus ℝ :=
  Matrix.of fun i j ↦ if b (i, j) then 1 else 0

private lemma negIndicator_eq_boolIndicator {n rPlus : Type*} (M : Matrix n rPlus ℝ) :
    negIndicator M = boolIndicator (fun p : n × rPlus ↦ decide (M p.1 p.2 < 0)) := by
  ext i j
  by_cases h : M i j < 0 <;> simp [boolIndicator, negIndicator_apply, h]

/-- Multivariate polynomial on `r × rPlus` representing the fixed-indicator piece
`polyPieceObj W lam T`. -/
noncomputable def polyPieceMvPoly {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) (T : Matrix n rPlus ℝ) :
    MvPolynomial (r × rPlus) ℝ :=
  MvPolynomial.C (1 / 4 : ℝ) * ∑ a : r, ∑ b : r,
      ((∑ k : rPlus, MvPolynomial.X (a, k) * MvPolynomial.X (b, k)) -
        MvPolynomial.C ((1 : Matrix r r ℝ) a b)) ^ 2 +
    MvPolynomial.C (lam / 2) * ∑ i : n, ∑ j : rPlus,
      ((∑ k : r, MvPolynomial.C (W i k) * MvPolynomial.X (k, j)) *
        MvPolynomial.C (T i j)) ^ 2

/-- Evaluation of `polyPieceMvPoly W lam T` at `Function.uncurry X` equals
`polyPieceObj W lam T X`. -/
@[simp]
theorem eval_polyPieceMvPoly {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) (T : Matrix n rPlus ℝ) (X : Matrix r rPlus ℝ) :
    MvPolynomial.eval (Function.uncurry X) (polyPieceMvPoly W lam T) = polyPieceObj W lam T X := by
  unfold polyPieceMvPoly
  rw [polyPieceObj_def, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  simp only [map_add, map_mul, map_sum, map_pow, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.hadamard_apply]
  rfl

private noncomputable def matrixUncurryCLE (r rPlus : Type*) :
    Matrix r rPlus ℝ ≃L[ℝ] (r × rPlus → ℝ) :=
  { toFun := Function.uncurry
    invFun := fun y a j ↦ y (a, j)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun X ↦ by ext a j; rfl
    right_inv := fun y ↦ by ext ⟨a, j⟩; rfl
    continuous_toFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
    continuous_invFun := continuous_pi fun a ↦ continuous_pi fun j ↦ continuous_apply (a, j) }

/-- At a stationary point `X` of `epmObj W lam`, the gradient of the active polynomial piece
`polyPieceObj W lam (negIndicator (W * X))` vanishes at `X`. -/
theorem IsStationaryPoint.polyPieceGrad_negIndicator_eq_zero {n r rPlus : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ}
    {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X) :
    polyPieceGrad W lam (negIndicator (W * X)) X = 0 := by
  rwa [polyPieceGrad_negIndicator_self, ← isStationaryPoint_def]

/-- Every critical value `epmObj W lam X` is a critical value of the polynomial
`polyPieceMvPoly W lam (negIndicator (W * X))`. -/
theorem IsStationaryPoint.epmObj_mem_criticalValues_polyPieceMvPoly {n r rPlus : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ}
    {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X) :
    epmObj W lam X ∈ (polyPieceMvPoly W lam (negIndicator (W * X))).criticalValues ℝ := by
  let T := negIndicator (W * X)
  let e := matrixUncurryCLE r rPlus
  have hf_eq : polyPieceObj W lam T =
      (fun y : r × rPlus → ℝ ↦ MvPolynomial.eval y (polyPieceMvPoly W lam T)) ∘ e := by
    ext Z; exact (eval_polyPieceMvPoly W lam T Z).symm
  have hf_fderiv_zero : fderiv ℝ (polyPieceObj W lam T) X = 0 := by
    rw [(hasFDerivAt_polyPieceObj W lam T X).fderiv, hX.polyPieceGrad_negIndicator_eq_zero]
    ext H
    simp [frobeniusInnerCLM_apply]
  have he_diff : DifferentiableAt ℝ (fun y : r × rPlus → ℝ ↦
      MvPolynomial.eval y (polyPieceMvPoly W lam T)) (e X) :=
    (MvPolynomial.hasFDerivAt_eval_real (polyPieceMvPoly W lam T) (e X)).differentiableAt
  have hcomp_deriv : fderiv ℝ (polyPieceObj W lam T) X =
      (fderiv ℝ (fun y ↦ MvPolynomial.eval y (polyPieceMvPoly W lam T)) (e X)).comp
        (e : Matrix r rPlus ℝ →L[ℝ] (r × rPlus → ℝ)) := by
    rw [hf_eq]
    exact (he_diff.hasFDerivAt.comp X e.hasFDerivAt).fderiv
  have hy_fderiv_zero :
      fderiv ℝ (fun y : r × rPlus → ℝ ↦ MvPolynomial.eval y (polyPieceMvPoly W lam T)) (e X) =
        0 := by
    ext v
    have h0 := ContinuousLinearMap.ext_iff.mp (hcomp_deriv.symm.trans hf_fderiv_zero) (e.symm v)
    simpa [ContinuousLinearMap.comp_apply] using h0
  have hcrit : e X ∈ (polyPieceMvPoly W lam T).criticalPoints ℝ :=
    (MvPolynomial.mem_criticalPoints_real_iff_fderiv_eq_zero _ _).mpr hy_fderiv_zero
  rw [← polyPieceObj_negIndicator_self W lam X, ← eval_polyPieceMvPoly W lam T X]
  exact MvPolynomial.aeval_mem_criticalValues hcrit

/-- Finiteness of the set of all critical values of `epmObj W lam` (`lines 405–410`). -/
theorem epmCriticalValues_finite {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) :
    (epmCriticalValues (rPlus := rPlus) W lam).Finite := by
  classical
  have hsub : epmCriticalValues (rPlus := rPlus) W lam ⊆
      ⋃ b : n × rPlus → Bool, (polyPieceMvPoly W lam (boolIndicator b)).criticalValues ℝ := by
    intro v hv
    rw [mem_epmCriticalValues_iff] at hv
    obtain ⟨X, hX, rfl⟩ := hv
    refine Set.mem_iUnion.mpr ⟨fun p : n × rPlus ↦ decide ((W * X) p.1 p.2 < 0), ?_⟩
    rw [← negIndicator_eq_boolIndicator (W * X)]
    exact hX.epmObj_mem_criticalValues_polyPieceMvPoly
  exact (Set.finite_iUnion fun b ↦
    MvPolynomial.finite_criticalValues (polyPieceMvPoly W lam (boolIndicator b))).subset hsub

/-- Finiteness of the set of strictly positive critical values of `epmObj W lam`. -/
theorem epmPosCriticalValues_finite {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) :
    (epmPosCriticalValues (rPlus := rPlus) W lam).Finite :=
  (epmCriticalValues_finite W lam).subset fun _ hv ↦ (mem_epmPosCriticalValues_iff.mp hv).1

/-- Guarded attainment of `f_min = sInf (epmPosCriticalValues W lam)`: when nonempty,
`f_min ∈ epmPosCriticalValues W lam`. -/
theorem sInf_mem_epmPosCriticalValues {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ}
    (hne : (epmPosCriticalValues (rPlus := rPlus) W lam).Nonempty) :
    sInf (epmPosCriticalValues (rPlus := rPlus) W lam) ∈
      epmPosCriticalValues (rPlus := rPlus) W lam :=
  (epmPosCriticalValues_finite W lam).isClosed.csInf_mem hne
    ⟨0, fun _ hw ↦ (mem_epmPosCriticalValues_iff.mp hw).2.le⟩

/-- Guarded positivity `0 < f_min` when `epmPosCriticalValues W lam` is nonempty. -/
theorem zero_lt_sInf_epmPosCriticalValues {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ}
    (hne : (epmPosCriticalValues (rPlus := rPlus) W lam).Nonempty) :
    0 < sInf (epmPosCriticalValues (rPlus := rPlus) W lam) :=
  (mem_epmPosCriticalValues_iff.mp (sInf_mem_epmPosCriticalValues hne)).2

/-- Lower bound `f_min ≤ v` for every `v ∈ epmPosCriticalValues W lam`. -/
theorem sInf_epmPosCriticalValues_le {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] {W : Matrix n r ℝ} {lam v : ℝ}
    (hv : v ∈ epmPosCriticalValues (rPlus := rPlus) W lam) :
    sInf (epmPosCriticalValues (rPlus := rPlus) W lam) ≤ v :=
  csInf_le ⟨0, fun _ hw ↦ (mem_epmPosCriticalValues_iff.mp hw).2.le⟩ hv

end CriticalValuesFiniteness

/-! ### 3. Coercivity, Compact Sublevel Sets, and Connection to `ModifiedNCG` Theorem 5 -/

section CoercivityAndConvergence

/-- Squared Frobenius norm of the identity matrix `1 : Matrix r r ℝ`. -/
theorem frobenius_norm_one_sq {r : Type*} [Fintype r] [DecidableEq r] :
    ‖(1 : Matrix r r ℝ)‖ ^ 2 = Fintype.card r := by
  rw [frobenius_norm_sq_eq_sum_sq]
  simp [Matrix.one_apply]

/-- Coercivity estimate: `‖X‖^2 ≤ √|r| * ‖X * Xᵀ - 1‖ + |r|` in the Frobenius norm. -/
theorem frobenius_norm_sq_le_of_mul_transpose_sub_one {r rPlus : Type*} [Fintype r]
    [DecidableEq r] [Fintype rPlus] (X : Matrix r rPlus ℝ) :
    ‖X‖ ^ 2 ≤ Real.sqrt (Fintype.card r) * ‖X * Xᵀ - 1‖ + Fintype.card r := by
  have hnorm_X : ‖X‖ ^ 2 = (X * Xᵀ).trace := by
    rw [frobenius_norm_sq_eq_sum_sq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have htr_split : (X * Xᵀ).trace = ⟪(1 : Matrix r r ℝ), X * Xᵀ - 1⟫_ℝ + Fintype.card r := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_one,
      sub_add_cancel]
  have hcs : ⟪(1 : Matrix r r ℝ), X * Xᵀ - 1⟫_ℝ ≤ Real.sqrt (Fintype.card r) * ‖X * Xᵀ - 1‖ := by
    have hnorm1 : ‖(1 : Matrix r r ℝ)‖ = Real.sqrt (Fintype.card r) := by
      rw [← Real.sqrt_sq (norm_nonneg (1 : Matrix r r ℝ)), frobenius_norm_one_sq]
    exact (real_inner_le_norm (1 : Matrix r r ℝ) (X * Xᵀ - 1)).trans_eq (by rw [hnorm1])
  linarith

/-- Every sublevel set `{X | epmObj W lam X ≤ C}` is bounded when `0 ≤ lam`. -/
theorem isBounded_epmObj_sublevel {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (C : ℝ) :
    Bornology.IsBounded {X : Matrix r rPlus ℝ | epmObj W lam X ≤ C} := by
  let R : ℝ := Real.sqrt (Real.sqrt (Fintype.card r) * Real.sqrt (4 * max C 0) + Fintype.card r)
  rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix r rPlus ℝ)]
  refine ⟨R, fun X hX ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsub_sq : ‖X * Xᵀ - 1‖ ^ 2 ≤ 4 * max C 0 := by
    change epmObj W lam X ≤ C at hX
    rw [epmObj_def] at hX
    have hpen : 0 ≤ (lam / 2) * ‖negPart (W * X)‖ ^ 2 := by positivity
    have h4 : ‖X * Xᵀ - 1‖ ^ 2 ≤ 4 * C := by linarith
    exact h4.trans (by linarith [le_max_left C 0])
  have hsub : ‖X * Xᵀ - 1‖ ≤ Real.sqrt (4 * max C 0) :=
    (Real.le_sqrt_of_sq_le hsub_sq)
  have hXsq : ‖X‖ ^ 2 ≤ R ^ 2 := by
    have h1 := frobenius_norm_sq_le_of_mul_transpose_sub_one X
    have h2 : Real.sqrt (Fintype.card r) * ‖X * Xᵀ - 1‖ + Fintype.card r ≤
        Real.sqrt (Fintype.card r) * Real.sqrt (4 * max C 0) + Fintype.card r := by
      linarith [mul_le_mul_of_nonneg_left hsub (Real.sqrt_nonneg (Fintype.card r))]
    have hnn : 0 ≤ Real.sqrt (Fintype.card r) * Real.sqrt (4 * max C 0) + Fintype.card r := by
      positivity
    exact (h1.trans h2).trans_eq (Real.sq_sqrt hnn).symm
  exact (sq_le_sq₀ (norm_nonneg X) (Real.sqrt_nonneg _)).mp hXsq

/-- Every sublevel set `{X | epmObj W lam X ≤ C}` is compact when `0 ≤ lam`. -/
theorem isCompact_epmObj_sublevel {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (C : ℝ) :
    IsCompact {X : Matrix r rPlus ℝ | epmObj W lam X ≤ C} :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (contDiff_epmObj W lam).continuous continuous_const)
    (isBounded_epmObj_sublevel hlam C)

private lemma continuous_epmGrad_frob {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) : Continuous (epmGrad (rPlus := rPlus) W lam) := by
  have hentry : ∀ i j, Continuous (fun X : Matrix r rPlus ℝ ↦ X i j) := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp continuous_id)
  have hneg : Continuous (fun X : Matrix r rPlus ℝ ↦ negPart (W * X)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simpa [negPart_apply, Matrix.mul_apply] using (continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (hentry k j)).min continuous_const
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rw [show (fun X : Matrix r rPlus ℝ ↦ epmGrad W lam X i j) = fun X ↦
      (∑ l : r, ((∑ k : rPlus, X i k * X l k) - (1 : Matrix r r ℝ) i l) * X l j) +
        lam * (∑ s : n, W s i * negPart (W * X) s j) by ext X; simp [epmGrad_def, Matrix.mul_apply]]
  exact (continuous_finsetSum _ fun l _ ↦ ((continuous_finsetSum _ fun k _ ↦
    (hentry i k).mul (hentry l k)).sub continuous_const).mul (hentry l j)).add
      (continuous_const.mul (continuous_finsetSum _ fun s _ ↦
        continuous_const.mul ((continuous_apply j).comp ((continuous_apply s).comp hneg))))

private lemma hasFDerivAt_of_innerProduct_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g x : E}
    (hb : ∀ c : ℝ, 0 < c → ∀ᶠ y in 𝓝 x, |f y - f x - ⟪g, y - x⟫_ℝ| ≤ c * ‖y - x‖) :
    HasFDerivAt f (innerSL ℝ g) x := by
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  filter_upwards [hb c hc] with y hy
  simpa only [innerSL_apply_apply, Real.norm_eq_abs] using hy

/-- Unconditional connection to `ModifiedNCG` Theorem 5
(`conv_CG_tendsto_zero_of_uniformContinuousOn`): along any MMPRP weak-Wolfe trajectory of
`epmObj W lam` with `0 ≤ lam`, `epmObj W lam (X k)` is antitone and `epmGrad W lam (X k) → 0`. -/
theorem tendsto_epmGrad_zero_of_isMMPRPTrajectory {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam ρ σ ν κ : ℝ}
    (hlam : 0 ≤ lam) (hρ : 0 < ρ) (hσ : σ < 1) (hν : 1 / 4 < ν) (hκ : 0 ≤ κ)
    {X d : ℕ → Matrix r rPlus ℝ} {α : ℕ → ℝ}
    (htraj : IsMMPRPTrajectory (epmObj W lam) (epmGrad W lam) ρ σ ν κ X d α) :
    Antitone (fun k ↦ epmObj W lam (X k)) ∧
      Tendsto (fun k ↦ epmGrad W lam (X k)) atTop (𝓝 0) := by
  have hgrad_fd := fun Z : Matrix r rPlus ℝ ↦
    hasFDerivAt_of_innerProduct_bound (E := Matrix r rPlus ℝ) (f := epmObj W lam)
      (g := epmGrad W lam Z) (x := Z) fun c hc ↦ by
        have ho := Asymptotics.isLittleO_iff.mp (hasFDerivAt_epmObj W lam Z).isLittleO hc
        refine ho.mono fun Y hY ↦ ?_
        erw [frobeniusInnerCLM_apply] at hY
        simpa only [Real.norm_eq_abs] using hY
  have hbdd : BddBelow (Set.range (epmObj (rPlus := rPlus) W lam)) :=
    ⟨0, by rintro _ ⟨Z, rfl⟩; exact epmObj_nonneg hlam Z⟩
  have hmono := (conv_CG_monotone_and_liminf hgrad_fd (continuous_epmGrad_frob W lam)
    hbdd hρ hσ hν hκ htraj).1
  have hunif : UniformContinuousOn (epmGrad W lam)
      {Z : Matrix r rPlus ℝ | epmObj W lam Z ≤ epmObj W lam (X 0)} :=
    (isCompact_epmObj_sublevel hlam (epmObj W lam (X 0))).uniformContinuousOn_of_continuous
      (continuous_epmGrad_frob W lam).continuousOn
  have htend := conv_CG_tendsto_zero_of_uniformContinuousOn hgrad_fd hbdd hunif
    hρ hσ hν hκ htraj
  exact ⟨hmono, htend⟩

end CoercivityAndConvergence

/-! ### 4. Theorem 2 (`\label{thm:f_min}`) and Theorem 3 (`\label{cond:WX_k}`) -/

section GlobalOptimaTheorems

/-- **Theorem 2 (`\label{thm:f_min}`)**: if `{epmObj W lam (X k)}` is antitone with
`epmGrad W lam (X k) → 0` and some iterate lies strictly below every strictly positive critical
value of `epmObj W lam`, then `epmObj W lam (X k) → 0` and every cluster point is globally
optimal. -/
theorem tendsto_zero_of_epmObj_lt_epmPosCriticalValues {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {X : ℕ → Matrix r rPlus ℝ} (hanti : Antitone (fun k ↦ epmObj W lam (X k)))
    (hgrad : Tendsto (fun k ↦ epmGrad W lam (X k)) atTop (𝓝 0))
    (hk0 : ∃ k₀, ∀ v ∈ epmPosCriticalValues (rPlus := rPlus) W lam, epmObj W lam (X k₀) < v) :
    Tendsto (fun k ↦ epmObj W lam (X k)) atTop (𝓝 0) ∧
      ∀ X_inf : Matrix r rPlus ℝ, MapClusterPt X_inf atTop X →
        IsStationaryPoint W lam X_inf ∧ epmObj W lam X_inf = 0 := by
  let _ : FirstCountableTopology (Matrix r rPlus ℝ) :=
    (matrixUncurryCLE r rPlus).toHomeomorph.isEmbedding.firstCountableTopology
  obtain ⟨k₀, hk₀⟩ := hk0
  have hmem0 : ∀ k, X k ∈ {Z : Matrix r rPlus ℝ | epmObj W lam Z ≤ epmObj W lam (X 0)} :=
    fun k ↦ hanti (Nat.zero_le k)
  obtain ⟨X₀, _, φ₀, hφ₀_mono, hφ₀_tend⟩ :=
    (isCompact_epmObj_sublevel hlam (epmObj W lam (X 0))).tendsto_subseq hmem0
  have hcluster_stat_val : ∀ X_inf : Matrix r rPlus ℝ, MapClusterPt X_inf atTop X →
      IsStationaryPoint W lam X_inf ∧ epmObj W lam X_inf = 0 := by
    intro X_inf hcp
    obtain ⟨φ, hφ_mono, hφ_tend⟩ := hcp.tendsto_subseq
    have hgrad_sub : Tendsto (fun j ↦ epmGrad W lam (X (φ j))) atTop (𝓝 0) :=
      hgrad.comp hφ_mono.tendsto_atTop
    have hgrad_lim : Tendsto (fun j ↦ epmGrad W lam (X (φ j))) atTop (𝓝 (epmGrad W lam X_inf)) :=
      ((continuous_epmGrad_frob W lam).tendsto X_inf).comp hφ_tend
    have hstat : IsStationaryPoint W lam X_inf :=
      (isStationaryPoint_def W lam X_inf).mpr (tendsto_nhds_unique hgrad_lim hgrad_sub)
    have hf_le : epmObj W lam X_inf ≤ epmObj W lam (X k₀) := by
      have hf_lim : Tendsto (fun j ↦ epmObj W lam (X (φ j))) atTop (𝓝 (epmObj W lam X_inf)) :=
        ((contDiff_epmObj W lam).continuous.tendsto X_inf).comp hφ_tend
      refine le_of_tendsto hf_lim ?_
      filter_upwards [eventually_ge_atTop k₀] with j hj
      exact hanti (hj.trans (hφ_mono.id_le j))
    have hf0 : epmObj W lam X_inf = 0 := by
      by_contra hne
      have hpos : 0 < epmObj W lam X_inf := lt_of_le_of_ne (epmObj_nonneg hlam X_inf) (Ne.symm hne)
      have hcrit : epmObj W lam X_inf ∈ epmPosCriticalValues (rPlus := rPlus) W lam :=
        mem_epmPosCriticalValues_iff.mpr ⟨mem_epmCriticalValues_iff.mpr ⟨X_inf, hstat, rfl⟩, hpos⟩
      linarith [hk₀ _ hcrit]
    exact ⟨hstat, hf0⟩
  have hcp0 : MapClusterPt X₀ atTop X :=
    (mapClusterPt_comp.mp hφ₀_tend.mapClusterPt).mono hφ₀_mono.tendsto_atTop
  have hfX0 : epmObj W lam X₀ = 0 := (hcluster_stat_val X₀ hcp0).2
  have hf_tend : Tendsto (fun k ↦ epmObj W lam (X k)) atTop (𝓝 0) := by
    have hbdd : BddBelow (Set.range (fun k ↦ epmObj W lam (X k))) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact epmObj_nonneg hlam _⟩
    have hconv := tendsto_atTop_ciInf hanti hbdd
    have hsub := ((contDiff_epmObj W lam).continuous.tendsto X₀).comp hφ₀_tend
    rw [hfX0] at hsub
    have hinf_eq : (⨅ k, epmObj W lam (X k)) = 0 :=
      tendsto_nhds_unique (hconv.comp hφ₀_mono.tendsto_atTop) hsub
    rwa [hinf_eq] at hconv
  exact ⟨hf_tend, hcluster_stat_val⟩

/-- Guarded `sInf` version of Theorem 2 (`\label{thm:f_min}`): when `epmPosCriticalValues W lam` is
nonempty and some iterate has objective strictly below `f_min = sInf (epmPosCriticalValues W lam)`,
`epmObj W lam (X k) → 0`. -/
theorem tendsto_zero_of_epmObj_lt_sInf_epmPosCriticalValues {n r rPlus : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {X : ℕ → Matrix r rPlus ℝ} (hanti : Antitone (fun k ↦ epmObj W lam (X k)))
    (hgrad : Tendsto (fun k ↦ epmGrad W lam (X k)) atTop (𝓝 0))
    (hk0 : ∃ k₀, epmObj W lam (X k₀) < sInf (epmPosCriticalValues (rPlus := rPlus) W lam)) :
    Tendsto (fun k ↦ epmObj W lam (X k)) atTop (𝓝 0) ∧
      ∀ X_inf : Matrix r rPlus ℝ, MapClusterPt X_inf atTop X →
        IsStationaryPoint W lam X_inf ∧ epmObj W lam X_inf = 0 := by
  obtain ⟨k₀, hk₀⟩ := hk0
  exact tendsto_zero_of_epmObj_lt_epmPosCriticalValues hlam hanti hgrad
    ⟨k₀, fun v hv ↦ hk₀.trans_le (sInf_epmPosCriticalValues_le hv)⟩

/-- Combined `ModifiedNCG` + Theorem 2 corollary: an MMPRP weak-Wolfe trajectory for `epmObj W lam`
reaching below `epmPosCriticalValues W lam` satisfies `epmObj W lam (X k) → 0`. -/
theorem tendsto_zero_of_isMMPRPTrajectory_lt_epmPosCriticalValues {n r rPlus : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam ρ σ ν κ : ℝ}
    (hlam : 0 ≤ lam) (hρ : 0 < ρ) (hσ : σ < 1) (hν : 1 / 4 < ν) (hκ : 0 ≤ κ)
    {X d : ℕ → Matrix r rPlus ℝ} {α : ℕ → ℝ}
    (htraj : IsMMPRPTrajectory (epmObj W lam) (epmGrad W lam) ρ σ ν κ X d α)
    (hk0 : ∃ k₀, ∀ v ∈ epmPosCriticalValues (rPlus := rPlus) W lam, epmObj W lam (X k₀) < v) :
    Tendsto (fun k ↦ epmObj W lam (X k)) atTop (𝓝 0) ∧
      ∀ X_inf : Matrix r rPlus ℝ, MapClusterPt X_inf atTop X →
        IsStationaryPoint W lam X_inf ∧ epmObj W lam X_inf = 0 := by
  obtain ⟨hanti, hgrad⟩ := tendsto_epmGrad_zero_of_isMMPRPTrajectory hlam hρ hσ hν hκ htraj
  exact tendsto_zero_of_epmObj_lt_epmPosCriticalValues hlam hanti hgrad hk0

private lemma continuous_spectralNorm {r rPlus : Type*} [Fintype r] [Fintype rPlus]
    [DecidableEq rPlus] : Continuous (Matrix.spectralNorm : Matrix r rPlus ℝ → ℝ) :=
  continuous_iff_continuousAt.mpr fun A ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun {B} hB ↦ by
      rw [Real.dist_eq]
      have h1 : Matrix.spectralNorm B - Matrix.spectralNorm A ≤ Matrix.spectralNorm (B - A) :=
        sub_le_iff_le_add.mpr (by simpa [sub_add_cancel] using Matrix.spectralNorm_add_le (B - A) A)
      have h2 : Matrix.spectralNorm A - Matrix.spectralNorm B ≤ Matrix.spectralNorm (B - A) :=
        sub_le_iff_le_add.mpr (by
          simpa [sub_add_cancel] using
            (Matrix.spectralNorm_add_le (A - B) B).trans_eq (by rw [Matrix.spectralNorm_sub_rev]))
      rw [abs_sub_lt_iff]
      constructor <;>
        linarith [Matrix.spectralNorm_le_frobenius_norm (B - A), dist_eq_norm B A ▸ hB]⟩

private lemma spectralNorm_le_one_of_limsup_le_one {r rPlus : Type*} [Fintype r] [DecidableEq r]
    [Fintype rPlus] [DecidableEq rPlus] {X : ℕ → Matrix r rPlus ℝ} {C : ℝ}
    (hsub : ∀ k, X k ∈ {Z : Matrix r rPlus ℝ | epmObj (0 : Matrix Empty r ℝ) 0 Z ≤ C})
    (hlimsup : Filter.limsup (fun k ↦ Matrix.spectralNorm (X k)) atTop ≤ 1)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) {X_inf : Matrix r rPlus ℝ}
    (hφ_tend : Tendsto (X ∘ φ) atTop (𝓝 X_inf)) : Matrix.spectralNorm X_inf ≤ 1 := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Matrix r rPlus ℝ) |>.mp
    (isBounded_epmObj_sublevel (W := (0 : Matrix Empty r ℝ)) le_rfl C)
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ Matrix.spectralNorm (X k)) :=
    Filter.isBoundedUnder_of ⟨max R 0, fun k ↦ by
      have hk := hR (hsub k)
      rw [Metric.mem_closedBall, dist_zero_right] at hk
      exact (Matrix.spectralNorm_le_frobenius_norm (X k)).trans (hk.trans (le_max_left R 0))⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hev : ∀ᶠ k in atTop, Matrix.spectralNorm (X k) < 1 + ε / 2 :=
    Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hlimsup (by linarith)) hbdd_above
  have hlim_spec : Tendsto (fun j ↦ Matrix.spectralNorm (X (φ j))) atTop
      (𝓝 (Matrix.spectralNorm X_inf)) :=
    (continuous_spectralNorm.tendsto X_inf).comp hφ_tend
  have hle : Matrix.spectralNorm X_inf ≤ 1 + ε / 2 :=
    le_of_tendsto hlim_spec ((hφ_mono.tendsto_atTop.eventually hev).mono fun _ h ↦ h.le)
  exact lt_of_le_of_lt hle (by linarith : 1 + ε / 2 < 1 + ε)

private lemma continuous_cond_WX_lhs {n r rPlus : Type*} [Fintype n] [Fintype r] [Fintype rPlus]
    (W : Matrix n r ℝ) (lam : ℝ) :
    Continuous (fun Z : Matrix r rPlus ℝ ↦ lam * ‖negPart (W * Z)‖ ^ 2) := by
  have hentry : ∀ a b, Continuous (fun Z : Matrix r rPlus ℝ ↦ Z a b) := fun a b ↦
    (continuous_apply b).comp ((continuous_apply a).comp continuous_id)
  have hneg : Continuous (fun Z : Matrix r rPlus ℝ ↦ negPart (W * Z)) := by
    rw [show (fun Z : Matrix r rPlus ℝ ↦ negPart (W * Z)) =
        fun Z i j ↦ min ((W * Z) i j) 0 from funext fun Z ↦ by ext i j; simp]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hent : Continuous (fun Z : Matrix r rPlus ℝ ↦ (W * Z) i j) := by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (hentry k j)
    exact hent.min continuous_const
  exact continuous_const.mul (hneg.norm.pow 2)

private lemma continuous_cond_WX_rhs {r rPlus : Type*} [Fintype r] [DecidableEq r]
    [Fintype rPlus] (α : ℝ) :
    Continuous (fun Z : Matrix r rPlus ℝ ↦ α * ‖Z * Zᵀ - 1‖ - ‖Z * Zᵀ - 1‖ ^ 2) := by
  have hentry : ∀ a b, Continuous (fun Z : Matrix r rPlus ℝ ↦ Z a b) := fun a b ↦
    (continuous_apply b).comp ((continuous_apply a).comp continuous_id)
  have hM : Continuous (fun Z : Matrix r rPlus ℝ ↦ Z * Zᵀ - 1) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ Continuous.sub (by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuous_finsetSum _ fun k _ ↦ (hentry i k).mul (hentry j k)) continuous_const
  exact (continuous_const.mul hM.norm).sub (hM.norm.pow 2)

private lemma cond_WX_stationary_eq_zero {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] {W : Matrix n r ℝ} {lam α : ℝ}
    (hlam : 0 < lam) (hα0 : 0 < α) (hα1 : α < 1) {X_inf : Matrix r rPlus ℝ}
    (hstat : IsStationaryPoint W lam X_inf) (hf_lt : epmObj W lam X_inf < α ^ 2 / 4)
    (hsv_le : ∀ i : Fin (Fintype.card r), X_inf.singularValue i ≤ 1)
    (hcond_inf : lam * ‖negPart (W * X_inf)‖ ^ 2 ≤
      α * ‖X_inf * X_infᵀ - 1‖ - ‖X_inf * X_infᵀ - 1‖ ^ 2) :
    epmObj W lam X_inf = 0 := by
  by_contra hne
  have hf_quarter : epmObj W lam X_inf < 1 / 4 := hf_lt.trans_le (by nlinarith [sq_nonneg (α - 1)])
  have hrank : X_inf.rank = Fintype.card r := rank_eq_card_of_epmObj_lt_quarter hlam.le hf_quarter
  have hf_pos : 0 < epmObj W lam X_inf :=
    lt_of_le_of_ne (epmObj_nonneg hlam.le X_inf) (Ne.symm hne)
  have hext := hstat.exterior_of_pos_of_rank_eq hlam hrank hf_pos
  set a : ℝ := ‖X_inf * X_infᵀ - 1‖ ^ 2
  set b : ℝ := lam * ‖negPart (W * X_inf)‖ ^ 2
  have ha_pos : 0 < a := by
    by_contra ha0
    have ha_eq : a = 0 := le_antisymm (not_lt.mp ha0) (sq_nonneg _)
    exact hext.1 (mem_rowOrthonormalSet_iff.mpr
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ha_eq))))
  have hb_pos : 0 < b := by
    by_contra hb0
    have hb_eq : b = 0 := le_antisymm (not_lt.mp hb0) (by positivity)
    rcases mul_eq_zero.mp hb_eq with h0 | hnorm
    · exact hlam.ne' h0
    · exact hext.2 (mem_nonnegImageSet_iff.mpr
        (negPart_eq_zero_iff.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))))
  have hf_ab : 4 * epmObj W lam X_inf = a + 2 * b := by
    rw [epmObj_def]; dsimp [a, b]; ring
  have hcond_ab : a + b ≤ α * Real.sqrt a := by
    have hsqrt : Real.sqrt a = ‖X_inf * X_infᵀ - 1‖ := Real.sqrt_sq (norm_nonneg _)
    rw [hsqrt]; linarith
  set c : ℝ := Real.sqrt (1 - 4 * epmObj W lam X_inf / α ^ 2)
  have hc_sq : c ^ 2 = 1 - (a + 2 * b) / α ^ 2 := by
    have harg : 0 ≤ 1 - 4 * epmObj W lam X_inf / α ^ 2 := by
      rw [sub_nonneg, div_le_one (sq_pos_of_pos hα0)]; linarith
    rw [Real.sq_sqrt harg, hf_ab]
  have hc_pos : 0 < c := Real.sqrt_pos.mpr <| by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hα0)]; linarith
  have hc_lt : c < 1 := Real.sqrt_lt' (by positivity) |>.mpr <| by
    rw [one_pow, sub_lt_self_iff]; exact div_pos (by linarith) (sq_pos_of_pos hα0)
  have hratio_sq : (b / (a + b)) ^ 2 ≤ c ^ 2 := by
    have h1 : (a + b) ^ 2 ≤ α ^ 2 * a := by
      have := pow_le_pow_left₀ (by positivity) hcond_ab 2
      rwa [mul_pow, Real.sq_sqrt ha_pos.le] at this
    have h2 : (a + 2 * b) * (a + b) ^ 2 ≤ (a + 2 * b) * (α ^ 2 * a) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hdiv : (a + 2 * b) / α ^ 2 ≤ (a * (a + 2 * b)) / (a + b) ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hα0) (by positivity)]
      linarith
    have halg : 1 - (a * (a + 2 * b)) / (a + b) ^ 2 = (b / (a + b)) ^ 2 := by
      field_simp [(by positivity : a + b ≠ 0)]; ring
    linarith
  have hratio : b / (a + b) ≤ c := (sq_le_sq₀ (by positivity) hc_pos.le).mp hratio_sq
  set β : ℝ := c / (1 - c)
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt
  have hβ_pos : 0 < β := div_pos hc_pos h1c_pos
  have hb_le_βa : b ≤ β * a := by
    have h1 : b ≤ c * (a + b) := (div_le_iff₀ (by positivity)).mp hratio
    have h2 : (1 - c) * b ≤ c * a := by linarith
    rw [show β * a = (c * a) / (1 - c) by dsimp [β]; ring, le_div_iff₀ h1c_pos]
    linarith
  have hf_eq_β : 4 * epmObj W lam X_inf = α ^ 2 * (2 * β + 1) / (β + 1) ^ 2 := by
    have hβ1 : β + 1 = 1 / (1 - c) := by dsimp [β]; field_simp [h1c_pos.ne']; ring
    have h2β1 : 2 * β + 1 = (1 + c) / (1 - c) := by dsimp [β]; field_simp [h1c_pos.ne']; ring
    have hc2_eq : 1 - c ^ 2 = (2 * β + 1) / (β + 1) ^ 2 := by
      rw [hβ1, h2β1]; field_simp [h1c_pos.ne']; ring
    have hf4 : 4 * epmObj W lam X_inf / α ^ 2 = 1 - c ^ 2 := by rw [hc_sq, hf_ab]; ring
    have hmul : 4 * epmObj W lam X_inf = α ^ 2 * (1 - c ^ 2) := by
      rw [← hf4]; field_simp [hα0.ne']
    rw [hmul, hc2_eq]; ring
  have hterm_gt : ∀ i : Fin (Fintype.card r),
      X_inf.singularValue i < 1 →
        β * (1 - X_inf.singularValue i ^ 2) ^ 2 <
          X_inf.singularValue i ^ 2 * (1 - X_inf.singularValue i ^ 2) := by
    intro i hi
    set s : ℝ := X_inf.singularValue i
    have hs_lt : s < 1 := hi
    have hs0 : 0 ≤ s := Matrix.singularValue_nonneg X_inf i
    have hnn_term : ∀ j : Fin (Fintype.card r), 0 ≤ 1 - X_inf.singularValue j ^ 4 := fun j ↦ by
      have hj := hsv_le j
      have h0 := Matrix.singularValue_nonneg X_inf j
      have hj2 : X_inf.singularValue j ^ 2 ≤ 1 := by nlinarith
      have hj4 : X_inf.singularValue j ^ 4 ≤ 1 := by nlinarith [hj2]
      linarith
    have hi_le_sum : 1 - s ^ 4 ≤
        ∑ j : Fin (Fintype.card r), (1 - X_inf.singularValue j ^ 4) :=
      Finset.single_le_sum (fun (j : Fin (Fintype.card r)) _ ↦ hnn_term j) (Finset.mem_univ i)
    have hsum4 : ∑ j : Fin (Fintype.card r), (1 - X_inf.singularValue j ^ 4) =
        4 * epmObj W lam X_inf := by
      rw [hstat.epmObj_eq_sum_one_sub_singularValue_pow_four]; ring
    have hα2_lt : α ^ 2 < 1 := by nlinarith
    have h1m4 : 1 - s ^ 4 < (2 * β + 1) / (β + 1) ^ 2 := by
      have h4_le : 4 * epmObj W lam X_inf < (2 * β + 1) / (β + 1) ^ 2 := by
        rw [hf_eq_β, div_lt_div_iff₀ (by positivity) (by positivity)]
        exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left (by positivity) hα2_lt) (by positivity)
      linarith
    have hsq4_gt : (β / (β + 1)) ^ 2 < (s ^ 2) ^ 2 := by
      have halg : 1 - (2 * β + 1) / (β + 1) ^ 2 = (β / (β + 1)) ^ 2 := by
        field_simp [(by positivity : β + 1 ≠ 0)]; ring
      nlinarith
    have hsq_gt : β / (β + 1) < s ^ 2 :=
      (sq_lt_sq₀ (by positivity) (sq_nonneg s)).mp hsq4_gt
    have hsig_gt : β * (1 - s ^ 2) < s ^ 2 := by
      have h1 : β < s ^ 2 * (β + 1) := (div_lt_iff₀ (by positivity)).mp hsq_gt
      linarith
    have hpos1m : 0 < 1 - s ^ 2 := by nlinarith
    have hmul := mul_lt_mul_of_pos_right hsig_gt hpos1m
    linarith [show β * (1 - s ^ 2) * (1 - s ^ 2) = β * (1 - s ^ 2) ^ 2 by ring]
  have hex_lt : ∃ i : Fin (Fintype.card r), X_inf.singularValue i < 1 := by
    by_contra hall; push Not at hall
    have hall1 : ∀ i : Fin (Fintype.card r), X_inf.singularValue i = 1 :=
      fun i ↦ le_antisymm (hsv_le i) (hall i)
    have ha0 : a = 0 := by
      dsimp [a]; rw [frobenius_norm_mul_transpose_sub_one_sq]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall1 i]; ring
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_lt
  have hle_all : ∀ i : Fin (Fintype.card r),
      β * (1 - X_inf.singularValue i ^ 2) ^ 2 ≤
        X_inf.singularValue i ^ 2 * (1 - X_inf.singularValue i ^ 2) := fun i ↦ by
    rcases lt_or_eq_of_le (hsv_le i) with hlt | heq
    · exact (hterm_gt i hlt).le
    · rw [heq]; norm_num
  have hsum_strict :
      ∑ i : Fin (Fintype.card r), β * (1 - X_inf.singularValue i ^ 2) ^ 2 <
        ∑ i : Fin (Fintype.card r),
          X_inf.singularValue i ^ 2 * (1 - X_inf.singularValue i ^ 2) :=
    Finset.sum_lt_sum (fun i _ ↦ hle_all i) ⟨i₀, Finset.mem_univ i₀, hterm_gt i₀ hi₀⟩
  rw [← Finset.mul_sum, ← frobenius_norm_mul_transpose_sub_one_sq,
    ← hstat.lam_mul_norm_negPart_sq_eq_sum_singularValue] at hsum_strict
  exact hsum_strict.not_ge hb_le_βa

/-- **Theorem 3 (`\label{cond:WX_k}`, lines 423–462)**: if `0 < lam`, `α ∈ Ioo 0 1`,
`epmObj W lam (X k)` is antitone with `epmGrad W lam (X k) → 0`,
`limsup ‖X k‖₂ ≤ 1`, some `epmObj W lam (X k₀) < α^2 / 4`, and eventually
`lam * ‖(W * X k)_-‖_F^2 ≤ α * ‖X k * (X k)ᵀ - 1‖_F - ‖X k * (X k)ᵀ - 1‖_F^2`, then every
cluster point of `X` is a global minimizer in `ℚ ∩ ℙ` and `epmObj W lam (X k) → 0`. -/
theorem epmObj_cluster_eq_zero_of_cond_WX {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] {W : Matrix n r ℝ} {lam α : ℝ}
    (hlam : 0 < lam) (hα : α ∈ Set.Ioo 0 1) {X : ℕ → Matrix r rPlus ℝ}
    (hanti : Antitone (fun k ↦ epmObj W lam (X k)))
    (hgrad : Tendsto (fun k ↦ epmGrad W lam (X k)) atTop (𝓝 0))
    (hlimsup : Filter.limsup (fun k ↦ Matrix.spectralNorm (X k)) atTop ≤ 1)
    (hk0 : ∃ k₀, epmObj W lam (X k₀) < α ^ 2 / 4)
    (hcond : ∀ᶠ k in atTop, lam * ‖negPart (W * X k)‖ ^ 2 ≤
      α * ‖X k * (X k)ᵀ - 1‖ - ‖X k * (X k)ᵀ - 1‖ ^ 2) :
    (∀ X_inf : Matrix r rPlus ℝ, MapClusterPt X_inf atTop X →
      epmObj W lam X_inf = 0 ∧ X_inf ∈ rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W) ∧
      Tendsto (fun k ↦ epmObj W lam (X k)) atTop (𝓝 0) := by
  let _ : FirstCountableTopology (Matrix r rPlus ℝ) :=
    (matrixUncurryCLE r rPlus).toHomeomorph.isEmbedding.firstCountableTopology
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨k₀, hk₀⟩ := hk0
  have hmem0_free : ∀ k, X k ∈ {Z : Matrix r rPlus ℝ |
      epmObj (0 : Matrix Empty r ℝ) 0 Z ≤ epmObj W lam (X 0)} := fun k ↦ by
    have hle1 : epmObj (0 : Matrix Empty r ℝ) 0 (X k) ≤ epmObj W lam (X k) := by
      simp only [epmObj_def, zero_div, zero_mul, add_zero]
      linarith [show 0 ≤ (lam / 2) * ‖negPart (W * X k)‖ ^ 2 by positivity]
    exact hle1.trans (hanti (Nat.zero_le k))
  have hcluster : ∀ X_inf : Matrix r rPlus ℝ, MapClusterPt X_inf atTop X →
      epmObj W lam X_inf = 0 ∧ X_inf ∈ rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W := by
    intro X_inf hcp
    obtain ⟨φ, hφ_mono, hφ_tend⟩ := hcp.tendsto_subseq
    have hgrad_sub : Tendsto (fun j ↦ epmGrad W lam (X (φ j))) atTop (𝓝 0) :=
      hgrad.comp hφ_mono.tendsto_atTop
    have hgrad_lim : Tendsto (fun j ↦ epmGrad W lam (X (φ j))) atTop (𝓝 (epmGrad W lam X_inf)) :=
      ((continuous_epmGrad_frob W lam).tendsto X_inf).comp hφ_tend
    have hstat : IsStationaryPoint W lam X_inf :=
      (isStationaryPoint_def W lam X_inf).mpr (tendsto_nhds_unique hgrad_lim hgrad_sub)
    have hf_le : epmObj W lam X_inf ≤ epmObj W lam (X k₀) := by
      have hf_lim : Tendsto (fun j ↦ epmObj W lam (X (φ j))) atTop (𝓝 (epmObj W lam X_inf)) :=
        ((contDiff_epmObj W lam).continuous.tendsto X_inf).comp hφ_tend
      refine le_of_tendsto hf_lim ?_
      filter_upwards [eventually_ge_atTop k₀] with j hj
      exact hanti (hj.trans (hφ_mono.id_le j))
    have hspec_le : Matrix.spectralNorm X_inf ≤ 1 :=
      spectralNorm_le_one_of_limsup_le_one hmem0_free hlimsup hφ_mono hφ_tend
    have hsv_le : ∀ i : Fin (Fintype.card r), X_inf.singularValue i ≤ 1 := fun i ↦
      (X_inf.singularValue_antitone (Nat.zero_le i)).trans
        ((Matrix.singularValue_zero_eq_spectralNorm X_inf).le.trans hspec_le)
    have hcond_inf : lam * ‖negPart (W * X_inf)‖ ^ 2 ≤
        α * ‖X_inf * X_infᵀ - 1‖ - ‖X_inf * X_infᵀ - 1‖ ^ 2 :=
      le_of_tendsto_of_tendsto (((continuous_cond_WX_lhs W lam).tendsto X_inf).comp hφ_tend)
        (((continuous_cond_WX_rhs α).tendsto X_inf).comp hφ_tend)
        (hφ_mono.tendsto_atTop.eventually hcond)
    have hf0 := cond_WX_stationary_eq_zero hlam hα0 hα1 hstat (hf_le.trans_lt hk₀) hsv_le hcond_inf
    exact ⟨hf0, (epmObj_eq_zero_iff hlam X_inf).mp hf0⟩
  have hmem0 : ∀ k, X k ∈ {Z : Matrix r rPlus ℝ | epmObj W lam Z ≤ epmObj W lam (X 0)} :=
    fun k ↦ hanti (Nat.zero_le k)
  obtain ⟨X₀, _, φ₀, hφ₀_mono, hφ₀_tend⟩ :=
    (isCompact_epmObj_sublevel hlam.le (epmObj W lam (X 0))).tendsto_subseq hmem0
  have hcp0 : MapClusterPt X₀ atTop X :=
    (mapClusterPt_comp.mp hφ₀_tend.mapClusterPt).mono hφ₀_mono.tendsto_atTop
  have hfX0 : epmObj W lam X₀ = 0 := (hcluster X₀ hcp0).1
  have hbdd : BddBelow (Set.range (fun k ↦ epmObj W lam (X k))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact epmObj_nonneg hlam.le _⟩
  have hconv := tendsto_atTop_ciInf hanti hbdd
  have hsub := ((contDiff_epmObj W lam).continuous.tendsto X₀).comp hφ₀_tend
  rw [hfX0] at hsub
  have hinf_eq : (⨅ k, epmObj W lam (X k)) = 0 :=
    tendsto_nhds_unique (hconv.comp hφ₀_mono.tendsto_atTop) hsub
  rw [hinf_eq] at hconv
  exact ⟨hcluster, hconv⟩

/-- Combined `ModifiedNCG` + Theorem 3 corollary for MMPRP weak-Wolfe trajectories of
`epmObj W lam`. -/
theorem epmObj_cluster_eq_zero_of_isMMPRPTrajectory_cond_WX {n r rPlus : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] {W : Matrix n r ℝ}
    {lam ρ σ ν κ α : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ) (hσ : σ < 1) (hν : 1 / 4 < ν)
    (hκ : 0 ≤ κ) (hα : α ∈ Set.Ioo 0 1) {X d : ℕ → Matrix r rPlus ℝ} {s : ℕ → ℝ}
    (htraj : IsMMPRPTrajectory (epmObj W lam) (epmGrad W lam) ρ σ ν κ X d s)
    (hlimsup : Filter.limsup (fun k ↦ Matrix.spectralNorm (X k)) atTop ≤ 1)
    (hk0 : ∃ k₀, epmObj W lam (X k₀) < α ^ 2 / 4)
    (hcond : ∀ᶠ k in atTop, lam * ‖negPart (W * X k)‖ ^ 2 ≤
      α * ‖X k * (X k)ᵀ - 1‖ - ‖X k * (X k)ᵀ - 1‖ ^ 2) :
    (∀ X_inf : Matrix r rPlus ℝ, MapClusterPt X_inf atTop X →
      epmObj W lam X_inf = 0 ∧ X_inf ∈ rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W) ∧
      Tendsto (fun k ↦ epmObj W lam (X k)) atTop (𝓝 0) := by
  obtain ⟨hanti, hgrad⟩ := tendsto_epmGrad_zero_of_isMMPRPTrajectory hlam.le hρ hσ hν hκ htraj
  exact epmObj_cluster_eq_zero_of_cond_WX hlam hα hanti hgrad hlimsup hk0 hcond

end GlobalOptimaTheorems

end Papers.arxiv_2102_08048
