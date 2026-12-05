module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, Mark Rudelson, "When a
   system of real quadratic equations has a solution", arXiv:2106.08119,
   https://arxiv.org/abs/2106.08119, DOI: https://doi.org/10.1016/j.aim.2022.108391. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2106_08119.Defs

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Semidefinite Relaxation Reductions, Orthonormal Basis Invariants, and Gaussian Trace Identity

This module establishes the algebraic reductions, Frobenius-orthonormal basis equivalences,
positive-semidefinite trace and operator-norm bounds, and Gaussian quadratic-form expectation
identities under standard Lean axioms from Section 1 (``,
``–``), Section 3.1 (``), and Section 4.1
(``) of Alexander Barvinok and Mark Rudelson, *When a system of real quadratic
equations has a solution*, `arXiv:2106.08119v2` (`main.tex`).

## Main declarations

1. **Congruence pullback, positive-definite canonicalization, and invertible equation changes**:
   `Papers.arxiv_2106_08119.trace_conj_transpose_eq_trace_mul_mul_transpose`,
   `Papers.arxiv_2106_08119.quadEval_toEuclideanLin_of_conj_transpose`,
   `Papers.arxiv_2106_08119.HasQuadSolution.of_conj_transpose`,
   `Papers.arxiv_2106_08119.quadEval_conj_transpose_nonsing_inv`,
   `Papers.arxiv_2106_08119.quadEval_nonsing_inv_toEuclideanLin_of_eq`,
   `Papers.arxiv_2106_08119.hasQuadSolution_conj_transpose_iff`,
   `Papers.arxiv_2106_08119.hasNonzeroQuadSolution_conj_transpose_iff`,
   `Papers.arxiv_2106_08119.exists_conj_transpose_trace_reduction_of_posDef`,
   `Papers.arxiv_2106_08119.exists_conj_transpose_nonzero_reduction_of_posDef`,
   `Papers.arxiv_2106_08119.forall_quadEval_sum_smul_iff`,
   `Papers.arxiv_2106_08119.hasQuadSolution_sum_smul_iff`,
   `Papers.arxiv_2106_08119.hasNonzeroQuadSolution_sum_smul_iff`.
2. **Frobenius orthonormal basis characterizations and some-iff-all operator-norm condition**:
   `Papers.arxiv_2106_08119.IsFrobeniusOrthonormalBasis.linearIndependent_left`,
   `Papers.arxiv_2106_08119.linearIndependent_iff_exists_isFrobeniusOrthonormalBasis`,
   `Papers.arxiv_2106_08119.isFrobeniusOrthonormalBasis_toMatrix_orthonormalBasis`,
   `Papers.arxiv_2106_08119.orthonormalBasis_span_symmFrobenius_iff`,
   `Papers.arxiv_2106_08119.IsFrobeniusOrthonormalBasis.sum_sq_eq`,
   `Papers.arxiv_2106_08119.exists_isFrobeniusOrthonormalBasis_norm_sum_sq_le_iff`.
3. **Positive-semidefinite trace/operator-norm bounds for `∑ i, A i ^ 2` and dimension bounds**:
   `Papers.arxiv_2106_08119.posSemidef_sq_of_isSymm`,
   `Papers.arxiv_2106_08119.posSemidef_sum_sq_of_isSymm`,
   `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.posSemidef_sum_sq`,
   `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.trace_sum_sq`,
   `Papers.arxiv_2106_08119.abs_eigenvalues_le_norm_of_isHermitian`,
   `Papers.arxiv_2106_08119.eigenvalues_le_norm_of_posSemidef`,
   `Papers.arxiv_2106_08119.trace_le_mul_norm_of_posSemidef`,
   `Papers.arxiv_2106_08119.trace_mul_self_le_trace_mul_norm_of_posSemidef`,
   `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.trace_sum_sq_mul_self_le`,
   `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.cast_le_mul_norm_sum_sq`,
   `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.lt_of_norm_sum_sq_lt_one`,
   `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.sq_div_le_of_norm_sum_sq_le_div`,
   `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.lt_of_norm_sum_sq_le_div`.
4. **Gaussian expectation identity for quadratic forms**:
   `Papers.arxiv_2106_08119.integrable_quadEval_stdGaussian`,
   `Papers.arxiv_2106_08119.integral_quadEval_stdGaussian`,
   `Papers.arxiv_2106_08119.integrable_quadEval_mul_exp_neg_norm_sq_div_two`,
   `Papers.arxiv_2106_08119.gaussian_density_integral_quadEval`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.08119v2`):
- `` (``–``, ``):
  `trace_conj_transpose_eq_trace_mul_mul_transpose`,
  `quadEval_toEuclideanLin_of_conj_transpose`, `HasQuadSolution.of_conj_transpose`,
  `quadEval_conj_transpose_nonsing_inv`, `hasQuadSolution_conj_transpose_iff`,
  `hasNonzeroQuadSolution_conj_transpose_iff`,
  `exists_conj_transpose_trace_reduction_of_posDef`,
  `exists_conj_transpose_nonzero_reduction_of_posDef`.
- `` & `` & `` (L145–198):
  `forall_quadEval_sum_smul_iff`, `hasQuadSolution_sum_smul_iff`,
  `hasNonzeroQuadSolution_sum_smul_iff`,
  `linearIndependent_iff_exists_isFrobeniusOrthonormalBasis`,
  `orthonormalBasis_span_symmFrobenius_iff`,
  `exists_isFrobeniusOrthonormalBasis_norm_sum_sq_le_iff`.
- `` & `` (``):
  `posSemidef_sum_sq_of_isSymm`, `IsFrobeniusOrthonormal.trace_sum_sq`,
  `trace_le_mul_norm_of_posSemidef`, `trace_mul_self_le_trace_mul_norm_of_posSemidef`,
  `IsFrobeniusOrthonormal.trace_sum_sq_mul_self_le`,
  `IsFrobeniusOrthonormal.lt_of_norm_sum_sq_lt_one`,
  `IsFrobeniusOrthonormal.sq_div_le_of_norm_sum_sq_le_div`,
  `IsFrobeniusOrthonormal.lt_of_norm_sum_sq_le_div`.
- `` (L380–384):
  `integrable_quadEval_stdGaussian`, `integral_quadEval_stdGaussian`,
  `integrable_quadEval_mul_exp_neg_norm_sq_div_two`, `gaussian_density_integral_quadEval`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_08119

open Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Congruence pullback, strict PSD reduction, and invertible equation changes -/

section PullbackAndReduction

/-- Cyclic trace identity `(Tᵀ * Q * T).trace = (Q * (T * Tᵀ)).trace` for `n × n` real matrices. -/
theorem trace_conj_transpose_eq_trace_mul_mul_transpose {n : ℕ}
    (Q T : Matrix (Fin n) (Fin n) ℝ) :
    (Tᵀ * Q * T).trace = (Q * (T * Tᵀ)).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- Forward witness map `y ↦ T.toEuclideanLin y` pushing a solution `y` of the congruent quadratic
system `Tᵀ * Q i * T` to a solution of `Q i`. -/
theorem quadEval_toEuclideanLin_of_conj_transpose {ι : Type*} {n : ℕ}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} {α : ι → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : ∀ i, quadEval (Tᵀ * Q i * T) y = α i) (i : ι) :
    quadEval (Q i) (T.toEuclideanLin y) = α i := by
  rw [← quadEval_conj_transpose, hy i]

/-- Solvability of the congruent system `fun i ↦ Tᵀ * Q i * T` implies solvability of `Q` for any
`n × n` real matrix `T`. -/
theorem HasQuadSolution.of_conj_transpose {ι : Type*} {n : ℕ}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} {α : ι → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : HasQuadSolution (fun i ↦ Tᵀ * Q i * T) α) :
    HasQuadSolution Q α := by
  rw [hasQuadSolution_iff] at h ⊢
  rcases h with ⟨y, hy⟩
  exact ⟨T.toEuclideanLin y, quadEval_toEuclideanLin_of_conj_transpose hy⟩

private lemma toEuclideanLin_comp_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x :=
  WithLp.ofLp_injective 2 <| by simp only [toLpLin_apply, mulVec_mulVec]

private lemma toEuclideanLin_nonsing_inv_cancel_right {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (x : EuclideanSpace ℝ (Fin n)) :
    T.toEuclideanLin ((T⁻¹).toEuclideanLin x) = x := by
  rw [toEuclideanLin_comp_apply, Matrix.mul_nonsing_inv T hT]
  exact WithLp.ofLp_injective 2 <| by simp only [toLpLin_apply, one_mulVec]

private lemma toEuclideanLin_nonsing_inv_cancel_left {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (y : EuclideanSpace ℝ (Fin n)) :
    (T⁻¹).toEuclideanLin (T.toEuclideanLin y) = y := by
  rw [toEuclideanLin_comp_apply, Matrix.nonsing_inv_mul T hT]
  exact WithLp.ofLp_injective 2 <| by simp only [toLpLin_apply, one_mulVec]

/-- Inverse witness evaluation `quadEval (Tᵀ * Q * T) ((T⁻¹).toEuclideanLin x) = quadEval Q x`
when `IsUnit T.det`. -/
theorem quadEval_conj_transpose_nonsing_inv {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadEval (Tᵀ * Q * T) ((T⁻¹).toEuclideanLin x) = quadEval Q x := by
  rw [quadEval_conj_transpose, toEuclideanLin_nonsing_inv_cancel_right hT]

/-- Inverse witness map `x ↦ (T⁻¹).toEuclideanLin x` pulling back a solution `x` of `Q` to a
solution of `Tᵀ * Q i * T` when `IsUnit T.det`. -/
theorem quadEval_nonsing_inv_toEuclideanLin_of_eq {ι : Type*} {n : ℕ}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} {α : ι → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T.det) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i, quadEval (Q i) x = α i) (i : ι) :
    quadEval (Tᵀ * Q i * T) ((T⁻¹).toEuclideanLin x) = α i := by
  rw [quadEval_conj_transpose_nonsing_inv (Q i) hT x, hx i]

/-- For any invertible `T : Matrix (Fin n) (Fin n) ℝ` (`IsUnit T.det`), the congruent system
`fun i ↦ Tᵀ * Q i * T` with targets `α` is solvable if and only if `HasQuadSolution Q α`. -/
theorem hasQuadSolution_conj_transpose_iff {ι : Type*} {n : ℕ}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} {α : ι → ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T.det) :
    HasQuadSolution (fun i ↦ Tᵀ * Q i * T) α ↔ HasQuadSolution Q α := by
  refine ⟨HasQuadSolution.of_conj_transpose, fun h ↦ ?_⟩
  rw [hasQuadSolution_iff] at h ⊢
  rcases h with ⟨x, hx⟩
  exact ⟨(T⁻¹).toEuclideanLin x, quadEval_nonsing_inv_toEuclideanLin_of_eq hT hx⟩

/-- For any invertible `T : Matrix (Fin n) (Fin n) ℝ` (`IsUnit T.det`), the congruent homogeneous
system `fun i ↦ Tᵀ * Q i * T` admits a nonzero solution if and only if `HasNonzeroQuadSolution Q`.
-/
theorem hasNonzeroQuadSolution_conj_transpose_iff {ι : Type*} {n : ℕ}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T.det) :
    HasNonzeroQuadSolution (fun i ↦ Tᵀ * Q i * T) ↔ HasNonzeroQuadSolution Q := by
  rw [hasNonzeroQuadSolution_iff, hasNonzeroQuadSolution_iff]
  refine ⟨fun ⟨y, hy0, hy⟩ ↦ ⟨T.toEuclideanLin y, fun hTy ↦ hy0 ?_,
      quadEval_toEuclideanLin_of_conj_transpose hy⟩,
    fun ⟨x, hx0, hx⟩ ↦ ⟨(T⁻¹).toEuclideanLin x, fun hTinvx ↦ hx0 ?_,
      quadEval_nonsing_inv_toEuclideanLin_of_eq hT hx⟩⟩
  · rw [← toEuclideanLin_nonsing_inv_cancel_left hT y, hTy, map_zero]
  · rw [← toEuclideanLin_nonsing_inv_cancel_right hT x, hTinvx, map_zero]

/-- Given a positive-definite relaxation solution `X` (`hX : X.PosDef`) satisfying
`∀ i, (Q i * X).trace = α i`, factoring `X = T * Tᵀ` via its invertible symmetric square root
`T = CFC.sqrt X` reduces `HasQuadSolution Q α` to the trace-matched system for `Tᵀ * Q i * T`. -/
theorem exists_conj_transpose_trace_reduction_of_posDef {ι : Type*} {n : ℕ}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} {α : ι → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (htr : ∀ i, (Q i * X).trace = α i) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧ T.IsSymm ∧ X = T * Tᵀ ∧
      (∀ i, (Tᵀ * Q i * T).trace = α i) ∧
      (HasQuadSolution Q α ↔
        HasQuadSolution (fun i ↦ Tᵀ * Q i * T) (fun i ↦ (Tᵀ * Q i * T).trace)) := by
  let T : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt X
  have hT_symm : T.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hsq : T * T = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hfac : X = T * Tᵀ := hX.posSemidef.sqrt_mul_transpose_sqrt.symm
  have hT_det : IsUnit T.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hpos : 0 < X.det := hX.det_pos
    rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have htr' : ∀ i, (Tᵀ * Q i * T).trace = α i := fun i ↦ by
    rw [trace_conj_transpose_eq_trace_mul_mul_transpose, ← hfac, htr i]
  refine ⟨T, hT_det, hT_symm, hfac, htr', ?_⟩
  rw [funext htr', (hasQuadSolution_conj_transpose_iff hT_det).symm]

/-- Homogeneous positive-definite reduction: if `X.PosDef` satisfies `∀ i, (Q i * X).trace = 0`,
its invertible symmetric square root `T = CFC.sqrt X` satisfies `X = T * Tᵀ`,
`∀ i, (Tᵀ * Q i * T).trace = 0`, and `HasNonzeroQuadSolution Q ↔ HasNonzeroQuadSolution` for
`fun i ↦ Tᵀ * Q i * T`. -/
theorem exists_conj_transpose_nonzero_reduction_of_posDef {ι : Type*} {n : ℕ}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (htr : ∀ i, (Q i * X).trace = 0) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧ T.IsSymm ∧ X = T * Tᵀ ∧
      (∀ i, (Tᵀ * Q i * T).trace = 0) ∧
      (HasNonzeroQuadSolution Q ↔ HasNonzeroQuadSolution (fun i ↦ Tᵀ * Q i * T)) := by
  rcases exists_conj_transpose_trace_reduction_of_posDef hX htr with
    ⟨T, hT_det, hT_symm, hfac, htr0, _⟩
  exact ⟨T, hT_det, hT_symm, hfac, htr0,
    (hasNonzeroQuadSolution_conj_transpose_iff hT_det).symm⟩

/-- Pointwise equivalence of quadratic equations under an invertible `m × m` linear combination
matrix `M` (`IsUnit M.det`). -/
theorem forall_quadEval_sum_smul_iff {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} {α : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M.det)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∀ i, quadEval (∑ j, M i j • Q j) x = ∑ j, M i j * α j) ↔
      ∀ j, quadEval (Q j) x = α j := by
  have heval : ∀ i, quadEval (∑ j, M i j • Q j) x = ∑ j, M i j * quadEval (Q j) x := fun i ↦ by
    rw [quadEval_sum_left]
    exact Finset.sum_congr rfl fun j _ ↦ quadEval_smul_left (M i j) (Q j) x
  refine ⟨fun h j ↦ ?_, fun h i ↦ by simp_rw [heval i, h]⟩
  have hmv : M *ᵥ (fun k ↦ quadEval (Q k) x) = M *ᵥ α := by
    ext i
    simpa only [mulVec, dotProduct, heval i] using h i
  have hinv := congrArg (M⁻¹ *ᵥ ·) hmv
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.nonsing_inv_mul M hM, one_mulVec, one_mulVec] at hinv
  exact congrFun hinv j

/-- Solvability of `HasQuadSolution` is invariant under transforming the equations and right-hand
sides by an invertible `m × m` real matrix `M` (`IsUnit M.det`). -/
theorem hasQuadSolution_sum_smul_iff {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} {α : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M.det) :
    HasQuadSolution (fun i ↦ ∑ j, M i j • Q j) (fun i ↦ ∑ j, M i j * α j) ↔
      HasQuadSolution Q α := by
  rw [hasQuadSolution_iff, hasQuadSolution_iff]
  exact exists_congr fun x ↦ forall_quadEval_sum_smul_iff hM x

/-- Existence of a nonzero homogeneous solution `HasNonzeroQuadSolution` is invariant under
transforming the forms by an invertible `m × m` real matrix `M` (`IsUnit M.det`). -/
theorem hasNonzeroQuadSolution_sum_smul_iff {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M.det) :
    HasNonzeroQuadSolution (fun i ↦ ∑ j, M i j • Q j) ↔ HasNonzeroQuadSolution Q := by
  rw [hasNonzeroQuadSolution_iff, hasNonzeroQuadSolution_iff]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  simpa only [mul_zero, Finset.sum_const_zero] using
    forall_quadEval_sum_smul_iff (Q := Q) (α := fun _ ↦ 0) hM x

end PullbackAndReduction

/-! ### 2. Frobenius orthonormal bases and subspace-invariant operator-norm criteria -/

section OrthonormalBasisInvariants

/-- If `Q : Fin m → Matrix (Fin n) (Fin n) ℝ` admits a Frobenius-orthonormal basis `A` of the same
cardinality `m`, then `Q` is `ℝ`-linearly independent. -/
theorem IsFrobeniusOrthonormalBasis.linearIndependent_left {m n : ℕ}
    {Q A : Fin m → Matrix (Fin n) (Fin n) ℝ} (h : IsFrobeniusOrthonormalBasis Q A) :
    LinearIndependent ℝ Q := by
  rw [isFrobeniusOrthonormalBasis_iff] at h
  rcases h with ⟨hA, hspan⟩
  have hcard : Fintype.card (Fin m) = Module.finrank ℝ (Submodule.span ℝ (Set.range Q)) := by
    rw [← hspan, finrank_span_eq_card hA.linearIndependent]
  exact linearIndependent_iff_card_eq_finrank_span.mpr hcard

/-- An `m`-tuple `Q` of symmetric `n × n` real matrices is `ℝ`-linearly independent if and only if
its span admits a Frobenius-orthonormal basis `A : Fin m → Matrix (Fin n) (Fin n) ℝ`. -/
theorem linearIndependent_iff_exists_isFrobeniusOrthonormalBasis {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm) :
    LinearIndependent ℝ Q ↔
      ∃ A : Fin m → Matrix (Fin n) (Fin n) ℝ, IsFrobeniusOrthonormalBasis Q A :=
  ⟨exists_isFrobeniusOrthonormalBasis hQ, fun ⟨_, hA⟩ ↦ hA.linearIndependent_left⟩

/-- Every `OrthonormalBasis (Fin m) ℝ` of the symmetric Frobenius subspace spanned by `Q` maps via
`SymmFrobenius.toMatrix` to a family satisfying `IsFrobeniusOrthonormalBasis Q`. -/
theorem isFrobeniusOrthonormalBasis_toMatrix_orthonormalBasis {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm)
    (b : OrthonormalBasis (Fin m) ℝ
      ↥(Submodule.span ℝ (Set.range fun i ↦ SymmFrobenius.ofIsSymm (Q i) (hQ i)))) :
    IsFrobeniusOrthonormalBasis Q (fun i ↦ (b i : SymmFrobenius (Fin n)).toMatrix) := by
  let L : Submodule ℝ (SymmFrobenius (Fin n)) :=
    Submodule.span ℝ (Set.range fun i ↦ SymmFrobenius.ofIsSymm (Q i) (hQ i))
  rw [isFrobeniusOrthonormalBasis_iff]
  refine ⟨?_, ?_⟩
  · rw [isFrobeniusOrthonormal_iff_orthonormal_symmFrobenius]
    refine ⟨fun i ↦ (b i : SymmFrobenius (Fin n)).isSymm_toMatrix, ?_⟩
    have heq : (fun i ↦ SymmFrobenius.ofIsSymm ((b i : SymmFrobenius (Fin n)).toMatrix)
        ((b i : SymmFrobenius (Fin n)).isSymm_toMatrix)) =
        fun i ↦ (b i : SymmFrobenius (Fin n)) :=
      funext fun i ↦ SymmFrobenius.ofIsSymm_toMatrix (b i : SymmFrobenius (Fin n))
    rw [heq]
    exact L.subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal
  · have hspanL : Submodule.span ℝ (Set.range fun i ↦ (b i : SymmFrobenius (Fin n))) = L := by
      calc Submodule.span ℝ (Set.range fun i ↦ (b i : SymmFrobenius (Fin n)))
        _ = Submodule.map L.subtype (Submodule.span ℝ (Set.range b)) := by
            rw [Submodule.map_span, ← Set.range_comp]; rfl
        _ = Submodule.map L.subtype ⊤ := by rw [← b.coe_toBasis, b.toBasis.span_eq]
        _ = L := Submodule.map_subtype_top L
    calc Submodule.span ℝ (Set.range fun i ↦ (b i : SymmFrobenius (Fin n)).toMatrix)
      _ = Submodule.map SymmFrobenius.toMatrix
            (Submodule.span ℝ (Set.range fun i ↦ (b i : SymmFrobenius (Fin n)))) := by
          rw [Submodule.map_span, ← Set.range_comp]; rfl
      _ = Submodule.map SymmFrobenius.toMatrix L := by rw [hspanL]
      _ = Submodule.span ℝ (Set.range Q) := by rw [Submodule.map_span, ← Set.range_comp]; rfl

/-- Equivalence between `IsFrobeniusOrthonormalBasis Q A` and realization of `A` as the underlying
matrices of an `OrthonormalBasis (Fin m) ℝ` of
`Submodule.span ℝ (Set.range fun i ↦ SymmFrobenius.ofIsSymm (Q i) (hQ i))`. -/
theorem orthonormalBasis_span_symmFrobenius_iff {m n : ℕ}
    {Q A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm) :
    (∃ b : OrthonormalBasis (Fin m) ℝ
        ↥(Submodule.span ℝ (Set.range fun i ↦ SymmFrobenius.ofIsSymm (Q i) (hQ i))),
      ∀ i, (b i : SymmFrobenius (Fin n)).toMatrix = A i) ↔
      IsFrobeniusOrthonormalBasis Q A := by
  let L : Submodule ℝ (SymmFrobenius (Fin n)) :=
    Submodule.span ℝ (Set.range fun i ↦ SymmFrobenius.ofIsSymm (Q i) (hQ i))
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun hA ↦ ?_⟩
  · have hfun : (fun i ↦ (b i : SymmFrobenius (Fin n)).toMatrix) = A := funext hb
    rw [← hfun]
    exact isFrobeniusOrthonormalBasis_toMatrix_orthonormalBasis hQ b
  · rw [isFrobeniusOrthonormalBasis_iff] at hA
    rcases hA with ⟨hA_orth, hspan⟩
    rcases isFrobeniusOrthonormal_iff_orthonormal_symmFrobenius.mp hA_orth with ⟨hAsym, ha_orth⟩
    let a : Fin m → SymmFrobenius (Fin n) := fun i ↦ SymmFrobenius.ofIsSymm (A i) (hAsym i)
    have hspan_a : Submodule.span ℝ (Set.range a) = L := by
      apply Submodule.map_injective_of_injective SymmFrobenius.toMatrix_injective
      have hmapA : Submodule.map SymmFrobenius.toMatrix (Submodule.span ℝ (Set.range a)) =
          Submodule.span ℝ (Set.range A) := by rw [Submodule.map_span, ← Set.range_comp]; rfl
      have hmapL : Submodule.map SymmFrobenius.toMatrix L =
          Submodule.span ℝ (Set.range Q) := by rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [hmapA, hmapL, hspan]
    let u : Fin m → L := fun i ↦ ⟨a i, hspan_a ▸ Submodule.subset_span ⟨i, rfl⟩⟩
    have hu_orth : Orthonormal ℝ u := L.subtypeₗᵢ.orthonormal_comp_iff.mp ha_orth
    have hu_top : ⊤ ≤ Submodule.span ℝ (Set.range u) := by
      rintro ⟨x, hx⟩ -
      rw [← hspan_a] at hx
      rcases Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hx with ⟨c, rfl⟩
      refine Submodule.mem_span_range_iff_exists_fun ℝ |>.mpr ⟨c, ?_⟩
      ext : 1
      change L.subtype (∑ i, c i • u i) = ∑ i, c i • a i
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul L.subtype (c i) (u i)
    refine ⟨OrthonormalBasis.mk hu_orth hu_top, fun i ↦ ?_⟩
    simp only [OrthonormalBasis.coe_mk, u, a, SymmFrobenius.toMatrix_ofIsSymm]

/-- Any two Frobenius-orthonormal bases `A₁` and `A₂` for `Q` have identical sum of squares
`∑ i, A₁ i ^ 2 = ∑ i, A₂ i ^ 2`. -/
theorem IsFrobeniusOrthonormalBasis.sum_sq_eq {m n : ℕ}
    {Q A₁ A₂ : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsFrobeniusOrthonormalBasis Q A₁) (h₂ : IsFrobeniusOrthonormalBasis Q A₂) :
    ∑ i : Fin m, A₁ i ^ 2 = ∑ i : Fin m, A₂ i ^ 2 :=
  sum_sq_eq_of_isFrobeniusOrthonormal_span_eq h₁.isFrobeniusOrthonormal
    h₂.isFrobeniusOrthonormal (h₁.span_eq.trans h₂.span_eq.symm)

/-- Equivalence of the "some orthonormal basis" and "all orthonormal bases" operator-norm
hypotheses: for symmetric `Q : Fin m → Matrix (Fin n) (Fin n) ℝ`, there exists a
Frobenius-orthonormal basis `A` of `Q` with `‖∑ i, A i ^ 2‖ ≤ B` if and only if `Q` is linearly
independent and every Frobenius-orthonormal basis `A` of `Q` satisfies `‖∑ i, A i ^ 2‖ ≤ B`. -/
theorem exists_isFrobeniusOrthonormalBasis_norm_sum_sq_le_iff {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm) (B : ℝ) :
    (∃ A, IsFrobeniusOrthonormalBasis Q A ∧ ‖∑ i, A i ^ 2‖ ≤ B) ↔
      (LinearIndependent ℝ Q ∧ ∀ A, IsFrobeniusOrthonormalBasis Q A → ‖∑ i, A i ^ 2‖ ≤ B) := by
  refine ⟨fun ⟨A₀, hA₀, hB₀⟩ ↦ ⟨hA₀.linearIndependent_left, fun A hA ↦ ?_⟩,
    fun ⟨hli, hall⟩ ↦ ?_⟩
  · rw [hA.sum_sq_eq hA₀]
    exact hB₀
  · rcases exists_isFrobeniusOrthonormalBasis hQ hli with ⟨A, hA⟩
    exact ⟨A, hA, hall A hA⟩

end OrthonormalBasisInvariants

/-! ### 3. PSD and trace properties of `∑ i, A i ^ 2` and operator-norm dimension bounds -/

section SumSqAndOperatorNorm

/-- The square `A ^ 2` of any symmetric `n × n` real matrix `A` is positive semidefinite. -/
theorem posSemidef_sq_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (A ^ 2).PosSemidef := by
  rw [sq]
  have hconj : Aᴴ = A := isHermitian_iff_isSymm.mpr hA
  simpa only [hconj] using posSemidef_conjTranspose_mul_self A

/-- For any family `A : Fin m → Matrix (Fin n) (Fin n) ℝ` of symmetric matrices,
`∑ i, A i ^ 2` is positive semidefinite. -/
theorem posSemidef_sum_sq_of_isSymm {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).IsSymm) :
    (∑ i : Fin m, A i ^ 2).PosSemidef :=
  posSemidef_sum Finset.univ fun i _ ↦ posSemidef_sq_of_isSymm (hA i)

/-- For any Frobenius-orthonormal family `A : Fin m → Matrix (Fin n) (Fin n) ℝ`,
`∑ i, A i ^ 2` is positive semidefinite. -/
theorem IsFrobeniusOrthonormal.posSemidef_sum_sq {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A) :
    (∑ i : Fin m, A i ^ 2).PosSemidef :=
  posSemidef_sum_sq_of_isSymm hA.isSymm

/-- For any Frobenius-orthonormal family `A : Fin m → Matrix (Fin n) (Fin n) ℝ`,
`(∑ i, A i ^ 2).trace = (m : ℝ)`. -/
theorem IsFrobeniusOrthonormal.trace_sum_sq {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A) :
    (∑ i : Fin m, A i ^ 2).trace = (m : ℝ) := by
  rw [trace_sum]
  calc ∑ i : Fin m, (A i ^ 2).trace
    _ = ∑ i : Fin m, (A i * A i).trace := Finset.sum_congr rfl fun i _ ↦ by rw [sq]
    _ = ∑ _i : Fin m, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ hA.trace_mul_self i
    _ = (m : ℝ) := by simp

/-- Every eigenvalue of a real Hermitian `n × n` matrix `B` has absolute value at most the `L²`
operator norm `‖B‖`. -/
theorem abs_eigenvalues_le_norm_of_isHermitian {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) (j : Fin n) :
    |hB.eigenvalues j| ≤ ‖B‖ := by
  let v : EuclideanSpace ℝ (Fin n) := hB.eigenvectorBasis j
  have hv_norm : ‖v‖ = 1 := hB.eigenvectorBasis.orthonormal.1 j
  have hv_eig : toEuclideanCLM (𝕜 := ℝ) B v = hB.eigenvalues j • v := by
    change B.toEuclideanLin v = hB.eigenvalues j • v
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hB.toEuclideanLin_eigenvectorBasis j
  calc |hB.eigenvalues j|
    _ = ‖hB.eigenvalues j • v‖ := by rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
    _ = ‖toEuclideanCLM (𝕜 := ℝ) B v‖ := by rw [hv_eig]
    _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) B‖ * ‖v‖ := (toEuclideanCLM (𝕜 := ℝ) B).le_opNorm v
    _ = ‖B‖ := by rw [hv_norm, mul_one, cstar_norm_def]

/-- Every eigenvalue of a real positive-semidefinite `n × n` matrix `B` is bounded above by `‖B‖`.
-/
theorem eigenvalues_le_norm_of_posSemidef {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef) (j : Fin n) :
    hB.isHermitian.eigenvalues j ≤ ‖B‖ :=
  (le_abs_self _).trans (abs_eigenvalues_le_norm_of_isHermitian hB.isHermitian j)

/-- For any positive-semidefinite `B : Matrix (Fin n) (Fin n) ℝ`, `B.trace ≤ (n : ℝ) * ‖B‖`. -/
theorem trace_le_mul_norm_of_posSemidef {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef) :
    B.trace ≤ (n : ℝ) * ‖B‖ := by
  have htr : B.trace = ∑ j : Fin n, hB.isHermitian.eigenvalues j := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hB.isHermitian.trace_eq_sum_eigenvalues
  rw [htr]
  calc ∑ j : Fin n, hB.isHermitian.eigenvalues j
    _ ≤ ∑ _j : Fin n, ‖B‖ := Finset.sum_le_sum fun j _ ↦ eigenvalues_le_norm_of_posSemidef hB j
    _ = (n : ℝ) * ‖B‖ := by simp

/-- For any positive-semidefinite `B : Matrix (Fin n) (Fin n) ℝ`,
`(B * B).trace ≤ B.trace * ‖B‖`. -/
theorem trace_mul_self_le_trace_mul_norm_of_posSemidef {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef) :
    (B * B).trace ≤ B.trace * ‖B‖ := by
  have htr : B.trace = ∑ j : Fin n, hB.isHermitian.eigenvalues j := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hB.isHermitian.trace_eq_sum_eigenvalues
  have htr2 : (B * B).trace = ∑ j : Fin n, hB.isHermitian.eigenvalues j ^ 2 := by
    rw [← sq]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      hB.isHermitian.trace_pow_eq_sum_eigenvalues_pow 2
  rw [htr2, htr, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (eigenvalues_le_norm_of_posSemidef hB j) (hB.eigenvalues_nonneg j)

/-- Hilbert–Schmidt square bound
`((∑ i, A i ^ 2) * (∑ i, A i ^ 2)).trace ≤ (m : ℝ) * ‖∑ i, A i ^ 2‖`
for any Frobenius-orthonormal family `A : Fin m → Matrix (Fin n) (Fin n) ℝ`. -/
theorem IsFrobeniusOrthonormal.trace_sum_sq_mul_self_le {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A) :
    ((∑ i, A i ^ 2) * (∑ i, A i ^ 2)).trace ≤ (m : ℝ) * ‖∑ i, A i ^ 2‖ := by
  simpa only [hA.trace_sum_sq] using
    trace_mul_self_le_trace_mul_norm_of_posSemidef hA.posSemidef_sum_sq

/-- Trace-to-operator-norm inequality `(m : ℝ) ≤ (n : ℝ) * ‖∑ i, A i ^ 2‖` for any
Frobenius-orthonormal family `A : Fin m → Matrix (Fin n) (Fin n) ℝ`. -/
theorem IsFrobeniusOrthonormal.cast_le_mul_norm_sum_sq {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A) :
    (m : ℝ) ≤ (n : ℝ) * ‖∑ i, A i ^ 2‖ := by
  simpa only [hA.trace_sum_sq] using trace_le_mul_norm_of_posSemidef hA.posSemidef_sum_sq

/-- If `A : Fin m → Matrix (Fin n) (Fin n) ℝ` is Frobenius-orthonormal, `1 ≤ m`, and
`‖∑ i, A i ^ 2‖ < 1`, then `m < n`. -/
theorem IsFrobeniusOrthonormal.lt_of_norm_sum_sq_lt_one {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (hm : 1 ≤ m) (hnorm : ‖∑ i, A i ^ 2‖ < 1) :
    m < n := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hle : (m : ℝ) ≤ (n : ℝ) * ‖∑ i, A i ^ 2‖ := hA.cast_le_mul_norm_sum_sq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra! hn0
    have hn_eq : (n : ℝ) = 0 := le_antisymm hn0 (Nat.cast_nonneg n)
    rw [hn_eq, zero_mul] at hle
    linarith
  have hlt : (m : ℝ) < (n : ℝ) :=
    hle.trans_lt (by simpa only [mul_one] using mul_lt_mul_of_pos_left hnorm hn_pos)
  exact Nat.cast_lt.mp hlt

/-- Quantitative dimension lower bound `(m : ℝ) ^ 2 / η ≤ (n : ℝ)` whenever `A` is
Frobenius-orthonormal, `0 < η`, and `‖∑ i, A i ^ 2‖ ≤ η / (m : ℝ)`. -/
theorem IsFrobeniusOrthonormal.sq_div_le_of_norm_sum_sq_le_div {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    {η : ℝ} (hη : 0 < η) (hnorm : ‖∑ i, A i ^ 2‖ ≤ η / (m : ℝ)) :
    (m : ℝ) ^ 2 / η ≤ (n : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact Nat.cast_nonneg n
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have h1 : (m : ℝ) ≤ (n : ℝ) * (η / (m : ℝ)) :=
      hA.cast_le_mul_norm_sum_sq.trans (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg n))
    have h2 : (m : ℝ) ^ 2 ≤ (n : ℝ) * η := by
      calc (m : ℝ) ^ 2 = (m : ℝ) * (m : ℝ) := sq (m : ℝ)
        _ ≤ ((n : ℝ) * (η / (m : ℝ))) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hm_pos.le
        _ = (n : ℝ) * η := by field_simp [hm_pos.ne']
    exact (div_le_iff₀ hη).mpr h2

/-- Under the operator-norm threshold `‖∑ i, A i ^ 2‖ ≤ η / (m : ℝ)` with `1 ≤ m` and `η < m`
(for example `η = 10⁻¹ ^ 6` and `3 ≤ m`), a Frobenius-orthonormal family automatically satisfies
`m < n`. -/
theorem IsFrobeniusOrthonormal.lt_of_norm_sum_sq_le_div {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (hm : 1 ≤ m) {η : ℝ} (hη : η < (m : ℝ)) (hnorm : ‖∑ i, A i ^ 2‖ ≤ η / (m : ℝ)) :
    m < n := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  exact hA.lt_of_norm_sum_sq_lt_one hm (hnorm.trans_lt ((div_lt_one hm_pos).mpr hη))

end SumSqAndOperatorNorm

/-! ### 4. Standard Gaussian expectation of a quadratic form -/

section GaussianExpectation

private lemma quadEval_eq_sum_mul_coord {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    quadEval Q = fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, ∑ j : Fin n, Q i j * (x i * x j) := by
  ext x
  rw [quadEval_eq_dotProduct_mulVec]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_coord_mul_stdGaussian {n : ℕ} (i j : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hmem : ∀ k : Fin n, MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x k) 2
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun k ↦ by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp'
      (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin n))))
  have hmul : ((fun x : EuclideanSpace ℝ (Fin n) ↦ x i) * fun x ↦ x j) = fun x ↦ x i * x j :=
    funext fun x ↦ Pi.mul_apply _ _ x
  exact hmul ▸ (hmem i).integrable_mul (hmem j)

private lemma integral_coord_mul_stdGaussian {n : ℕ} (i j : Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n), x i * x j ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      if i = j then 1 else 0 := by
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin n)))
    (PosSemidef.one (n := Fin n) (R := ℝ)) i j
  rw [multivariateGaussian_zero_one] at hcov
  have hmean : ∀ k : Fin n,
      ∫ x : EuclideanSpace ℝ (Fin n), x k ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0 := fun k ↦ by
    simpa using TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) k
  rw [covariance, hmean i, hmean j] at hcov
  simpa only [sub_zero, Matrix.one_apply] using hcov

/-- For any `n × n` real matrix `Q`, the quadratic form `quadEval Q` is Bochner integrable with
respect to `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))`. -/
theorem integrable_quadEval_stdGaussian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (quadEval Q) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  rw [quadEval_eq_sum_mul_coord Q]
  exact integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (integrable_coord_mul_stdGaussian i j).const_mul (Q i j)

/-- Under the standard Gaussian measure `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))`,
every quadratic form `quadEval Q` has expectation `Q.trace`. -/
theorem integral_quadEval_stdGaussian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin n), quadEval Q x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      Q.trace := by
  rw [quadEval_eq_sum_mul_coord Q, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (integrable_coord_mul_stdGaussian i j).const_mul (Q i j)]
  calc ∑ i : Fin n, ∫ x, (∑ j : Fin n, Q i j * (x i * x j))
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))
    _ = ∑ i : Fin n, ∑ j : Fin n, Q i j *
          ∫ x, x i * x j ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦
          (integrable_coord_mul_stdGaussian i j).const_mul (Q i j)]
        exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (Q i j) _
    _ = ∑ i : Fin n, ∑ j : Fin n, Q i j * (if i = j then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [integral_coord_mul_stdGaussian i j]
    _ = ∑ i : Fin n, Q i i := Finset.sum_congr rfl fun i _ ↦ by simp
    _ = Q.trace := by rfl

private lemma measurable_gaussianDensityENNReal (n : ℕ) :
    Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) := by
  fun_prop

/-- For any `n × n` real matrix `Q`, `x ↦ quadEval Q x * Real.exp (-‖x‖ ^ 2 / 2)` is Bochner
integrable with respect to Lebesgue measure on `EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_quadEval_mul_exp_neg_norm_sq_div_two {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ quadEval Q x * Real.exp (-‖x‖ ^ 2 / 2))
      volume := by
  let c : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hint := integrable_quadEval_stdGaussian Q
  rw [TauCeti.Probability.stdGaussian_eq_withDensity, Fintype.card_fin,
    integrable_withDensity_iff (measurable_gaussianDensityENNReal n)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  have hsmul : (fun x : EuclideanSpace ℝ (Fin n) ↦
      quadEval Q x * (ENNReal.ofReal (c * Real.exp (-‖x‖ ^ 2 / 2))).toReal) =
      fun x ↦ c * (quadEval Q x * Real.exp (-‖x‖ ^ 2 / 2)) := by
    ext x
    rw [ENNReal.toReal_ofReal (mul_nonneg hc_pos.le (Real.exp_nonneg _))]
    ring
  rw [hsmul] at hint
  simpa only [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] using hint.const_mul c⁻¹

/-- Explicit Lebesgue Gaussian density expectation identity:
`(2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, quadEval Q x * Real.exp (-‖x‖ ^ 2 / 2) = Q.trace` for any
`Q : Matrix (Fin n) (Fin n) ℝ`. -/
theorem gaussian_density_integral_quadEval {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ x : EuclideanSpace ℝ (Fin n), quadEval Q x * Real.exp (-‖x‖ ^ 2 / 2) = Q.trace := by
  let c : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  have hc_nonneg : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hstd := integral_quadEval_stdGaussian Q
  rw [TauCeti.Probability.stdGaussian_eq_withDensity, Fintype.card_fin,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianDensityENNReal n)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hstd
  have hsmul : (fun x : EuclideanSpace ℝ (Fin n) ↦
      (ENNReal.ofReal (c * Real.exp (-‖x‖ ^ 2 / 2))).toReal • quadEval Q x) =
      fun x ↦ c * (quadEval Q x * Real.exp (-‖x‖ ^ 2 / 2)) := by
    ext x
    rw [ENNReal.toReal_ofReal (mul_nonneg hc_nonneg (Real.exp_nonneg _)), smul_eq_mul]
    ring
  rw [hsmul, integral_const_mul] at hstd
  exact hstd

end GaussianExpectation

end Papers.arxiv_2106_08119
