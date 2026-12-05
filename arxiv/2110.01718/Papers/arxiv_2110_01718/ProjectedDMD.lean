module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudam Surasinghe, Erik M. Bollt,
   "Randomized Projection Learning Method for Dynamic Mode Decomposition", arXiv:2110.01718 (v1),
   https://arxiv.org/abs/2110.01718, DOI: https://doi.org/10.3390/math9212803. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.GaussianOSE
public import Papers.arxiv_2110_01718.ExactDMD

import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
import Papers.arxiv_2110_01718.RandomProjection
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Projected Dynamic Mode Decomposition and Randomized Eigenpair Lifting

This module formalizes projected Dynamic Mode Decomposition (Projected DMD) and randomized DMD
(rDMD) eigenpair lifting from Surasinghe and Bollt (`arXiv:2110.01718v1`, Section 3.1 and
Section 3.2) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `projectedDMD`, `rDMDLift`, `isLeftMatrixLeastSquaresSol_projectedDMD`,
  `existsUnique_minNorm_projectedDMD`, `eq_projectedDMD_of_minNorm`: projected DMD operator,
  lifting map, and minimum-norm Frobenius least-squares optimality.
- `erratum_projectedDMD_ne_conj_pinv`, `erratum_prop1_pinv_lift_not_eigenvector`,
  `erratum_projected_var_sep_impossible`, `erratum_rDMDLift_spurious_without_range`,
  `erratum_projectedDMD_misses_eigenpair_without_ker`: counterexamples to unguarded claims.
- `pinv_mul_of_coisometry_of_range_le`, `projectedDMD_eq_conj_pinv_of_unitary`,
  `prop1_repaired_pinv_lift_eigenpair`: repaired conjugation and pseudoinverse lifting.
- `ker_mul_eq_iff_rank_mul_eq`, `pinv_mul_left_mul_eq_pinv_mul`, `exactDMD_mul_lift_eq`,
  `exactDMD_rDMDLift_eigenpair`, `projectedDMD_mulVec_eigenpair`,
  `eigenpair_projectedDMD_iff_exactDMD_nonzero`, `exactDMD_rDMDLift_eigenpair_of_pinv_mul_eq`:
  rDMD eigenpair lifting and bidirectional nonzero eigenpair correspondence.
- `projectedDMD_spectral_factorization`, `projected_var_sep_of_range_pinv`,
  `projectedDMD_compactSVD`, `exactDMD_rDMDLift_compactSVD`, `projectedDMD_qr_subspace`,
  `ae_rDMD_eigenpair_correspondence`, `measureReal_rDMD_eigenpair_correspondence_eq_one`:
  modal separation, compact SVD/QR remarks, and almost-sure Gaussian rDMD recovery.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.01718v1`, Section 3.1,
Section 3.2, Figures 2 and 3):

- Eq. (10), Figure 2 (`main.tex:267–271, 316–320`): `projectedDMD`,
  `isLeftMatrixLeastSquaresSol_projectedDMD`, `existsUnique_minNorm_projectedDMD`.
- Eq. (11) (`main.tex:272–275`): `erratum_projectedDMD_ne_conj_pinv`,
  `pinv_mul_of_coisometry_of_range_le`, `projectedDMD_eq_conj_pinv_of_unitary`.
- Proposition 1 (`main.tex:277–282`): `erratum_prop1_pinv_lift_not_eigenvector`,
  `prop1_repaired_pinv_lift_eigenpair`.
- Output-space lifting (`main.tex:283–294, 322`) and Figure 3 (`main.tex:366–370`):
  `rDMDLift`, `mulVec_rDMDLift_eq`, `exactDMD_rDMDLift_eigenpair`,
  `eigenpair_projectedDMD_iff_exactDMD_nonzero`, `ae_rDMD_eigenpair_correspondence`.
- Eq. (12) (`main.tex:295–302`): `erratum_projected_var_sep_impossible`,
  `projected_var_sep_of_range_pinv`, `projectedDMD_spectral_factorization`.
- Remarks 1–3 (`main.tex:306–314`): `projectedDMD_compactSVD`, `exactDMD_rDMDLift_compactSVD`,
  `projectedDMD_qr_subspace`.

## Formalization notes

- Eq. (11) (`(P * X).pinv = X.pinv * P.pinv` and
  `projectedDMD P X Y = P * exactDMD X Y * P.pinv`) fails without coisometry and range containment
  (`erratum_projectedDMD_ne_conj_pinv`).
- Proposition 1 (`P.pinv *ᵥ φL` lifting) fails without subspace invariance
  (`erratum_prop1_pinv_lift_not_eigenvector`).
- Output-space lifting `Y * (P * X).pinv *ᵥ φL` and nonzero spectrum correspondence require
  `ker (P * X) ≤ ker X` and `range Y ≤ range X` (`erratum_rDMDLift_spurious_without_range`,
  `erratum_projectedDMD_misses_eigenpair_without_ker`).
- Projected variable separation Eq. (12) (`X = P.pinv * ΦTilde * T`) requires
  `range X ≤ range P.pinv` (`erratum_projected_var_sep_impossible`).
-/

noncomputable section

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2110_01718

/-! ### 1. Projected DMD Operator, Lifting Map, and Least-Squares Optimality -/

section ProjectedDMDDefs

variable {𝕜 L N M : Type*} [RCLike 𝕜] [Fintype L] [Fintype N] [Fintype M]

/-- The **Projected Dynamic Mode Decomposition operator** `exactDMD (P * X) (P * Y)` on the
projected snapshot pair `(P * X, P * Y)`. -/
def projectedDMD (P : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) : Matrix L L 𝕜 :=
  exactDMD (P * X) (P * Y)

/-- Definitional formula expanding `projectedDMD` in terms of the Moore–Penrose pseudoinverse. -/
theorem projectedDMD_def (P : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) :
    projectedDMD P X Y = P * Y * (P * X).pinv := by rw [projectedDMD, exactDMD_def]

/-- Entrywise simplification of `projectedDMD`. -/
@[simp, grind =]
theorem projectedDMD_apply (P : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (i j : L) :
    projectedDMD P X Y i j = (P * Y * (P * X).pinv) i j := by rw [projectedDMD_def]

/-- Equivalence between `projectedDMD P X Y` and `exactDMD (P * X) (P * Y)`. -/
theorem projectedDMD_eq_exactDMD (P : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) :
    projectedDMD P X Y = exactDMD (P * X) (P * Y) := by rfl

/-- Projected DMD vanishes when the projection matrix `P` is zero. -/
@[simp, grind =]
theorem projectedDMD_zero_proj (X Y : Matrix N M 𝕜) :
    projectedDMD (0 : Matrix L N 𝕜) X Y = 0 := by
  rw [projectedDMD_eq_exactDMD, Matrix.zero_mul, exactDMD_zero_left]

/-- Projected DMD vanishes when the input snapshot matrix `X` is zero. -/
@[simp, grind =]
theorem projectedDMD_zero_left (P : Matrix L N 𝕜) (Y : Matrix N M 𝕜) :
    projectedDMD P (0 : Matrix N M 𝕜) Y = 0 := by
  rw [projectedDMD_eq_exactDMD, Matrix.mul_zero, exactDMD_zero_left]

/-- Projected DMD vanishes when the output snapshot matrix `Y` is zero. -/
@[simp, grind =]
theorem projectedDMD_zero_right (P : Matrix L N 𝕜) (X : Matrix N M 𝕜) :
    projectedDMD P X (0 : Matrix N M 𝕜) = 0 := by
  rw [projectedDMD_eq_exactDMD, Matrix.mul_zero, exactDMD_zero_right]

/-- Projected DMD with the identity projection reduces to `exactDMD`. -/
@[simp, grind =]
theorem projectedDMD_one [DecidableEq N] (X Y : Matrix N M 𝕜) :
    projectedDMD (1 : Matrix N N 𝕜) X Y = exactDMD X Y := by
  rw [projectedDMD_eq_exactDMD, Matrix.one_mul, Matrix.one_mul]

/-- The **randomized DMD eigenvector lifting map** `(Y * (P * X).pinv) *ᵥ φL`, mapping a
projected-space vector `φL : L → 𝕜` back into the ambient space `N → 𝕜`. -/
def rDMDLift (P : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (φL : L → 𝕜) : N → 𝕜 :=
  (Y * (P * X).pinv) *ᵥ φL

/-- Definitional formula for `rDMDLift`. -/
theorem rDMDLift_def (P : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) :
    rDMDLift P X Y = fun φL ↦ (Y * (P * X).pinv) *ᵥ φL := by rfl

/-- Pointwise simplification of `rDMDLift`. -/
@[simp, grind =]
theorem rDMDLift_apply (P : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (φL : L → 𝕜) :
    rDMDLift P X Y φL = (Y * (P * X).pinv) *ᵥ φL := by rfl

/-- The lifting map vanishes when `X = 0`. -/
theorem rDMDLift_zero_left (P : Matrix L N 𝕜) (Y : Matrix N M 𝕜) (φL : L → 𝕜) :
    rDMDLift P (0 : Matrix N M 𝕜) Y φL = 0 := by
  rw [rDMDLift_apply, Matrix.mul_zero, Matrix.pinv_zero, Matrix.mul_zero, Matrix.zero_mulVec]

/-- The lifting map vanishes when `Y = 0`. -/
theorem rDMDLift_zero_right (P : Matrix L N 𝕜) (X : Matrix N M 𝕜) (φL : L → 𝕜) :
    rDMDLift P X (0 : Matrix N M 𝕜) φL = 0 := by
  rw [rDMDLift_apply, Matrix.zero_mul, Matrix.zero_mulVec]

/-- The lifting map preserves the zero vector. -/
theorem rDMDLift_zero (P : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) : rDMDLift P X Y 0 = 0 := by
  rw [rDMDLift_apply, Matrix.mulVec_zero]

/-- Additivity of `rDMDLift` in the projected vector argument. -/
theorem rDMDLift_add (P : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (φ₁ φ₂ : L → 𝕜) :
    rDMDLift P X Y (φ₁ + φ₂) = rDMDLift P X Y φ₁ + rDMDLift P X Y φ₂ := by
  rw [rDMDLift_apply, rDMDLift_apply, rDMDLift_apply, Matrix.mulVec_add]

/-- Scalar homogeneity of `rDMDLift` in the projected vector argument. -/
theorem rDMDLift_smul (P : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (c : 𝕜) (φL : L → 𝕜) :
    rDMDLift P X Y (c • φL) = c • rDMDLift P X Y φL := by
  rw [rDMDLift_apply, rDMDLift_apply, Matrix.mulVec_smul]

/-- Projecting a lifted vector via `P` agrees with applying `projectedDMD P X Y`. -/
theorem mulVec_rDMDLift_eq (P : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) (φL : L → 𝕜) :
    P *ᵥ rDMDLift P X Y φL = projectedDMD P X Y *ᵥ φL := by
  rw [rDMDLift_apply, projectedDMD_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- `projectedDMD P X Y` is a left Frobenius least-squares minimizer for `(P * X, P * Y)`. -/
theorem isLeftMatrixLeastSquaresSol_projectedDMD (P : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) :
    IsLeftMatrixLeastSquaresSol (P * X) (P * Y) (projectedDMD P X Y) := by
  rw [projectedDMD_eq_exactDMD]; exact isLeftMatrixLeastSquaresSol_exactDMD (P * X) (P * Y)

open scoped Matrix.Norms.Frobenius in
/-- `projectedDMD P X Y` is the unique minimum-Frobenius-norm left matrix least-squares minimizer
for `(P * X, P * Y)`. -/
theorem existsUnique_minNorm_projectedDMD (P : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) :
    ∃! K : Matrix L L 𝕜,
      IsLeftMatrixLeastSquaresSol (P * X) (P * Y) K ∧
        ∀ K' : Matrix L L 𝕜, IsLeftMatrixLeastSquaresSol (P * X) (P * Y) K' → ‖K‖ ≤ ‖K'‖ :=
  existsUnique_minNorm_isLeftMatrixLeastSquaresSol (P * X) (P * Y)

open scoped Matrix.Norms.Frobenius in
/-- Any minimum-Frobenius-norm left least-squares minimizer for `(P * X, P * Y)` equals
`projectedDMD P X Y`. -/
theorem eq_projectedDMD_of_minNorm (P : Matrix L N 𝕜) (X Y : Matrix N M 𝕜) {K : Matrix L L 𝕜}
    (hK : IsLeftMatrixLeastSquaresSol (P * X) (P * Y) K)
    (hmin : ∀ K' : Matrix L L 𝕜, IsLeftMatrixLeastSquaresSol (P * X) (P * Y) K' → ‖K‖ ≤ ‖K'‖) :
    K = projectedDMD P X Y := by
  obtain ⟨_, _, huniq⟩ := existsUnique_minNorm_projectedDMD P X Y
  exact (huniq K ⟨hK, hmin⟩).trans (huniq (projectedDMD P X Y)
    ⟨isLeftMatrixLeastSquaresSol_projectedDMD P X Y,
      fun _ hK' ↦ frobenius_norm_exactDMD_le hK'⟩).symm

end ProjectedDMDDefs

/-! ### 2. Errata Counterexamples for Unconditional Projection Claims -/

section ErrataCounterexamples

private lemma pinv_fin12_ones : (!![(1 : ℝ), 1]).pinv = !![(2⁻¹ : ℝ); 2⁻¹] := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have hAG : !![(1 : ℝ), 1] * !![(2⁻¹ : ℝ); 2⁻¹] = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hGA : !![(2⁻¹ : ℝ); 2⁻¹] * !![(1 : ℝ), 1] = !![(2⁻¹ : ℝ), 2⁻¹; 2⁻¹, 2⁻¹] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  refine ⟨by rw [hAG, Matrix.one_mul], by rw [Matrix.mul_assoc, hAG, Matrix.mul_one],
    hAG.symm ▸ Matrix.isHermitian_one, ?_⟩
  rw [hGA]; exact Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

private lemma pinv_fin21_e0 : (!![(1 : ℝ); 0]).pinv = !![(1 : ℝ), 0] := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have hGA : !![(1 : ℝ), 0] * !![(1 : ℝ); 0] = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hAG : !![(1 : ℝ); 0] * !![(1 : ℝ), 0] = !![(1 : ℝ), 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  refine ⟨by rw [Matrix.mul_assoc, hGA, Matrix.mul_one], by rw [hGA, Matrix.one_mul], ?_,
    hGA.symm ▸ Matrix.isHermitian_one⟩
  rw [hAG]; exact Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

private lemma pinv_fin12_e0 : (!![(1 : ℝ), 0]).pinv = !![(1 : ℝ); 0] := by
  have h := congrArg Matrix.conjTranspose pinv_fin21_e0
  rw [← Matrix.pinv_conjTranspose] at h
  convert h using 2 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

private lemma rank_fin12_of_ne_zero {P : Matrix (Fin 1) (Fin 2) ℝ} (hP : P ≠ 0) : P.rank = 1 := by
  suffices h : P.rank = Fintype.card (Fin 1) from h.trans (Fintype.card_fin 1)
  rw [Matrix.rank_eq_card_iff_vecMul_injective]
  intro w₁ w₂ hw; ext i; fin_cases i; by_contra hne; apply hP; ext a b; fin_cases a
  have hb := congrFun hw b
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one] at hb
  exact (mul_eq_zero.mp (by linarith : (w₁ 0 - w₂ 0) * P 0 b = 0)).resolve_left
    (sub_ne_zero.mpr hne)

private lemma rank_fin21_of_ne_zero {X : Matrix (Fin 2) (Fin 1) ℝ} (hX : X ≠ 0) : X.rank = 1 := by
  suffices h : X.rank = Fintype.card (Fin 1) from h.trans (Fintype.card_fin 1)
  rw [Matrix.rank_eq_card_iff_mulVec_injective]
  intro v₁ v₂ hv; ext i; fin_cases i; by_contra hne; apply hX; ext a b; fin_cases b
  have ha := congrFun hv a
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one] at ha
  exact (mul_eq_zero.mp (by linarith : X a 0 * (v₁ 0 - v₂ 0) = 0)).resolve_right
    (sub_ne_zero.mpr hne)

/-- **Counterexample to the unconditional conjugation formula `(P * X).pinv = X.pinv * P.pinv`
and `projectedDMD P X Y = P * exactDMD X Y * P.pinv`**: even when `P` has full row rank, `X` has
full column rank, and `range Y ≤ range X`, both equalities fail for non-coisometric `P`. -/
theorem erratum_projectedDMD_ne_conj_pinv :
    ∃ (P : Matrix (Fin 1) (Fin 2) ℝ) (X Y : Matrix (Fin 2) (Fin 1) ℝ),
      P.rank = 1 ∧ X.rank = 1 ∧
      LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin ∧
      (P * X).pinv ≠ X.pinv * P.pinv ∧
      projectedDMD P X Y ≠ P * exactDMD X Y * P.pinv := by
  let P : Matrix (Fin 1) (Fin 2) ℝ := !![(1 : ℝ), 1]
  let X : Matrix (Fin 2) (Fin 1) ℝ := !![(1 : ℝ); 0]
  have hPX : P * X = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [P, X, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨P, X, X, rank_fin12_of_ne_zero (by intro h; simpa [P] using congrFun (congrFun h 0) 0),
    rank_fin21_of_ne_zero (by intro h; simpa [X] using congrFun (congrFun h 0) 0), le_rfl, ?_, ?_⟩
  · rw [hPX, Matrix.pinv_one, pinv_fin21_e0, pinv_fin12_ones]
    intro h; simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0
  · rw [projectedDMD_def, exactDMD_def, hPX, Matrix.pinv_one, Matrix.mul_one, pinv_fin21_e0,
      pinv_fin12_ones]
    intro h; simpa [P, X, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0

/-- **Counterexample to unconditional pseudoinverse eigenvector lifting**: even when
`P * P.pinv = 1` and `projectedDMD P X Y = P * exactDMD X Y * P.pinv`, an eigenvector `φL` of
`projectedDMD P X Y` need not lift to an eigenvector `P.pinv *ᵥ φL` of `exactDMD X Y` without
subspace invariance. -/
theorem erratum_prop1_pinv_lift_not_eigenvector :
    ∃ (P : Matrix (Fin 1) (Fin 2) ℝ) (X Y : Matrix (Fin 2) (Fin 2) ℝ)
      (lam : ℝ) (φL : Fin 1 → ℝ),
      P.rank = 1 ∧ P * P.pinv = 1 ∧
      projectedDMD P X Y = P * exactDMD X Y * P.pinv ∧
      φL ≠ 0 ∧ projectedDMD P X Y *ᵥ φL = lam • φL ∧
      exactDMD X Y *ᵥ (P.pinv *ᵥ φL) ≠ lam • (P.pinv *ᵥ φL) := by
  let P : Matrix (Fin 1) (Fin 2) ℝ := !![(1 : ℝ), 0]
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Y : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 0; 1, 0]
  let φL : Fin 1 → ℝ := ![1]
  have hPpinv : P.pinv = !![(1 : ℝ); 0] := pinv_fin12_e0
  refine ⟨P, X, Y, 2, φL,
    rank_fin12_of_ne_zero (by intro h; simpa [P] using congrFun (congrFun h 0) 0),
    ?_, ?_, by intro h; simpa [φL] using congrFun h 0, ?_, ?_⟩
  · rw [hPpinv]; ext i j; fin_cases i; fin_cases j
    simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [projectedDMD_def, exactDMD_def]; simp only [X, Matrix.mul_one, Matrix.pinv_one]
  · rw [projectedDMD_def]; simp only [X, Matrix.mul_one]; rw [hPpinv]; ext i; fin_cases i
    simp [P, Y, φL, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [exactDMD_def, hPpinv]; simp only [X, Matrix.pinv_one, Matrix.mul_one]
    intro h; simpa [Y, φL, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1

/-- **Counterexample to unconditional projected variable separation**: for an arbitrary full-rank
projection `P`, `X` need not lie in the column space of `P.pinv`, so `X = P.pinv * ΦTilde * T`
can be impossible. -/
theorem erratum_projected_var_sep_impossible :
    ∃ (P : Matrix (Fin 1) (Fin 2) ℝ) (X : Matrix (Fin 2) (Fin 1) ℝ)
      (T : Matrix (Fin 1) (Fin 1) ℝ),
      P.rank = 1 ∧ X.rank = 1 ∧ T.rank = 1 ∧
      ¬ ∃ ΦTilde : Matrix (Fin 1) (Fin 1) ℝ, X = P.pinv * ΦTilde * T := by
  let P : Matrix (Fin 1) (Fin 2) ℝ := !![(1 : ℝ), 0]
  let X : Matrix (Fin 2) (Fin 1) ℝ := !![(0 : ℝ); 1]
  let T : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hPpinv : P.pinv = !![(1 : ℝ); 0] := pinv_fin12_e0
  refine ⟨P, X, T,
    rank_fin12_of_ne_zero (by intro h; simpa [P] using congrFun (congrFun h 0) 0),
    rank_fin21_of_ne_zero (by intro h; simpa [X] using congrFun (congrFun h 1) 0),
    by simp [T, Matrix.rank_one], ?_⟩
  rintro ⟨ΦTilde, hEq⟩
  have h10 := congrFun (congrFun hEq 1) 0
  rw [hPpinv] at h10
  simp [X, T, Matrix.mul_apply, Matrix.vecMul, dotProduct] at h10

/-- **Counterexample showing `rDMDLift` can produce spurious vectors without range invariance**:
even when `ker (P * X) = ker X` and `lam ≠ 0`, `rDMDLift P X Y φL` need not be an eigenvector of
`exactDMD X Y` if `range Y ≰ range X` and `(P * X).pinv * P ≠ X.pinv`. -/
theorem erratum_rDMDLift_spurious_without_range :
    ∃ (P : Matrix (Fin 1) (Fin 2) ℝ) (X Y : Matrix (Fin 2) (Fin 1) ℝ)
      (lam : ℝ) (φL : Fin 1 → ℝ),
      P.rank = 1 ∧ LinearMap.ker (P * X).mulVecLin = LinearMap.ker X.mulVecLin ∧
      lam ≠ 0 ∧ φL ≠ 0 ∧ projectedDMD P X Y *ᵥ φL = lam • φL ∧
      exactDMD X Y *ᵥ rDMDLift P X Y φL ≠ lam • rDMDLift P X Y φL := by
  let P : Matrix (Fin 1) (Fin 2) ℝ := !![(1 : ℝ), 1]
  let X : Matrix (Fin 2) (Fin 1) ℝ := !![(1 : ℝ); 0]
  let Y : Matrix (Fin 2) (Fin 1) ℝ := !![(0 : ℝ); 1]
  let φL : Fin 1 → ℝ := ![1]
  have hPX : P * X = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [P, X, Matrix.mul_apply, Fin.sum_univ_two]
  have hPY : P * Y = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [P, Y, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨P, X, Y, 1, φL,
    rank_fin12_of_ne_zero (by intro h; simpa [P] using congrFun (congrFun h 0) 0),
    ?_, one_ne_zero, by intro h; simpa [φL] using congrFun h 0, ?_, ?_⟩
  · ext v; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, hPX, Matrix.one_mulVec]
    refine ⟨fun hv ↦ by rw [hv, Matrix.mulVec_zero], fun hv ↦ ?_⟩
    ext j; fin_cases j; simpa [X, Matrix.mulVec, dotProduct] using congrFun hv 0
  · rw [projectedDMD_def, hPX, hPY, Matrix.pinv_one, Matrix.mul_one, Matrix.one_mulVec, one_smul]
  · rw [exactDMD_def, rDMDLift_apply, hPX, Matrix.pinv_one, Matrix.mul_one, pinv_fin21_e0]
    intro h; simpa [Y, φL, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] using
      congrFun h 1

/-- **Counterexample showing `projectedDMD` can miss nonzero eigenpairs without kernel
preservation**: even when `P` has full row rank and `range Y ≤ range X`, a nonzero eigenpair of
`exactDMD X Y` need not survive under `P` if `ker (P * X) ≰ ker X`. -/
theorem erratum_projectedDMD_misses_eigenpair_without_ker :
    ∃ (P : Matrix (Fin 1) (Fin 2) ℝ) (X Y : Matrix (Fin 2) (Fin 1) ℝ)
      (lam : ℝ) (φ : Fin 2 → ℝ),
      P.rank = 1 ∧ LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin ∧
      lam ≠ 0 ∧ φ ≠ 0 ∧ exactDMD X Y *ᵥ φ = lam • φ ∧
      ¬ ∃ φL : Fin 1 → ℝ, φL ≠ 0 ∧ projectedDMD P X Y *ᵥ φL = lam • φL := by
  let P : Matrix (Fin 1) (Fin 2) ℝ := !![(0 : ℝ), 1]
  let X : Matrix (Fin 2) (Fin 1) ℝ := !![(1 : ℝ); 0]
  let Y : Matrix (Fin 2) (Fin 1) ℝ := !![(2 : ℝ); 0]
  let φ : Fin 2 → ℝ := ![1, 0]
  have hYX : Y = (2 : ℝ) • X := by ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y]
  have hPX : P * X = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [P, X, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨P, X, Y, 2, φ,
    rank_fin12_of_ne_zero (by intro h; simpa [P] using congrFun (congrFun h 0) 1),
    ?_, two_ne_zero, by intro h; simpa [φ] using congrFun h 0, ?_, ?_⟩
  · rintro y ⟨v, rfl⟩
    exact ⟨(2 : ℝ) • v, by
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hYX, Matrix.smul_mulVec,
        Matrix.mulVec_smul]⟩
  · rw [exactDMD_def, pinv_fin21_e0]
    ext i; fin_cases i <;>
      simp [Y, φ, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨φL, hφL_ne, hφL_eig⟩
    rw [projectedDMD_def, hPX, Matrix.pinv_zero, Matrix.mul_zero, Matrix.zero_mulVec] at hφL_eig
    exact hφL_ne ((smul_eq_zero.mp hφL_eig.symm).resolve_left two_ne_zero)

end ErrataCounterexamples

/-! ### 3. Repaired Conjugation Identity and Pseudoinverse Lifting -/

section RepairedConjugation

variable {𝕜 L N M : Type*} [RCLike 𝕜] [Fintype L] [Fintype N] [Fintype M]

/-- For a coisometry `P * Pᴴ = 1`, the Moore–Penrose pseudoinverse equals `Pᴴ`. -/
theorem pinv_eq_conjTranspose_of_mul_conjTranspose_eq_one [DecidableEq L]
    {P : Matrix L N 𝕜} (hP : P * Pᴴ = 1) : P.pinv = Pᴴ := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  exact ⟨by rw [hP, Matrix.one_mul], by rw [Matrix.mul_assoc, hP, Matrix.mul_one],
    hP.symm ▸ Matrix.isHermitian_one, Matrix.isHermitian_conjTranspose_mul_self P⟩

/-- When `P * Pᴴ = 1`, `range X ≤ range Pᴴ` holds if and only if `Pᴴ * P * X = X`. -/
theorem range_le_range_conjTranspose_iff_of_mul_conjTranspose_eq_one [DecidableEq L]
    {P : Matrix L N 𝕜} (hP : P * Pᴴ = 1) (X : Matrix N M 𝕜) :
    LinearMap.range X.mulVecLin ≤ LinearMap.range Pᴴ.mulVecLin ↔ Pᴴ * P * X = X := by
  rw [Matrix.range_mulVecLin_le_iff_mul_pinv_mul_eq_self, Matrix.pinv_conjTranspose,
    pinv_eq_conjTranspose_of_mul_conjTranspose_eq_one hP, Matrix.conjTranspose_conjTranspose]

/-- **Repaired projected DMD conjugation under coisometry and range invariance**: if `P * Pᴴ = 1`
and `LinearMap.range X.mulVecLin ≤ LinearMap.range Pᴴ.mulVecLin` (equivalently `Pᴴ * P * X = X`),
then `P.pinv = Pᴴ`, `(P * X).pinv = X.pinv * Pᴴ`, and
`projectedDMD P X Y = P * exactDMD X Y * P.pinv`. -/
theorem pinv_mul_of_coisometry_of_range_le [DecidableEq L]
    {P : Matrix L N 𝕜} (hP : P * Pᴴ = 1) (X Y : Matrix N M 𝕜)
    (hX : LinearMap.range X.mulVecLin ≤ LinearMap.range Pᴴ.mulVecLin) :
    P.pinv = Pᴴ ∧ (P * X).pinv = X.pinv * Pᴴ ∧
      projectedDMD P X Y = P * exactDMD X Y * P.pinv := by
  have hPpinv : P.pinv = Pᴴ := pinv_eq_conjTranspose_of_mul_conjTranspose_eq_one hP
  have hPX_fix : Pᴴ * P * X = X :=
    (range_le_range_conjTranspose_iff_of_mul_conjTranspose_eq_one hP X).mp hX
  have hPX_pinv : (P * X).pinv = X.pinv * Pᴴ := by
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (P * X) * (X.pinv * Pᴴ) * (P * X)
          = P * (X * X.pinv * (Pᴴ * P * X)) := by simp only [Matrix.mul_assoc]
        _ = P * X := by rw [hPX_fix, Matrix.mul_pinv_mul_self]
    · calc (X.pinv * Pᴴ) * (P * X) * (X.pinv * Pᴴ)
          = X.pinv * (Pᴴ * P * X) * X.pinv * Pᴴ := by simp only [Matrix.mul_assoc]
        _ = X.pinv * Pᴴ := by rw [hPX_fix, Matrix.pinv_mul_self_mul_pinv]
    · calc ((P * X) * (X.pinv * Pᴴ))ᴴ
          = P * (X * X.pinv)ᴴ * Pᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
        _ = (P * X) * (X.pinv * Pᴴ) := by
            rw [(Matrix.isHermitian_mul_pinv X).eq]; simp only [Matrix.mul_assoc]
    · calc ((X.pinv * Pᴴ) * (P * X))ᴴ
          = (X.pinv * (Pᴴ * P * X))ᴴ := by simp only [Matrix.mul_assoc]
        _ = (X.pinv * X)ᴴ := by rw [hPX_fix]
        _ = (X.pinv * (Pᴴ * P * X)) := by rw [(Matrix.isHermitian_pinv_mul X).eq, hPX_fix]
        _ = (X.pinv * Pᴴ) * (P * X) := by simp only [Matrix.mul_assoc]
  exact ⟨hPpinv, hPX_pinv, by
    rw [projectedDMD_def, exactDMD_def, hPX_pinv, hPpinv]; simp only [Matrix.mul_assoc]⟩

/-- When `P` is unitary (`P * Pᴴ = 1` and `Pᴴ * P = 1`), the reverse-order pseudoinverse law
`(P * X).pinv = X.pinv * P.pinv` and the conjugation identity
`projectedDMD P X Y = P * exactDMD X Y * P.pinv` hold unconditionally. -/
theorem projectedDMD_eq_conj_pinv_of_unitary [DecidableEq L] [DecidableEq N]
    {P : Matrix L N 𝕜} (hP1 : P * Pᴴ = 1) (hP2 : Pᴴ * P = 1) (X Y : Matrix N M 𝕜) :
    (P * X).pinv = X.pinv * P.pinv ∧
      projectedDMD P X Y = P * exactDMD X Y * P.pinv := by
  have hX : LinearMap.range X.mulVecLin ≤ LinearMap.range Pᴴ.mulVecLin := by
    rw [range_le_range_conjTranspose_iff_of_mul_conjTranspose_eq_one hP1 X, hP2, Matrix.one_mul]
  obtain ⟨hPpinv, hPX_pinv, hconj⟩ := pinv_mul_of_coisometry_of_range_le hP1 X Y hX
  exact ⟨hPX_pinv.trans (by rw [hPpinv]), hconj⟩

/-- Invariance `range (K * P.pinv) ≤ range P.pinv` is equivalent to
`P.pinv * P * K * P.pinv = K * P.pinv`. -/
theorem range_mul_pinv_le_iff (P : Matrix L N 𝕜) (K : Matrix N N 𝕜) :
    LinearMap.range (K * P.pinv).mulVecLin ≤ LinearMap.range P.pinv.mulVecLin ↔
      P.pinv * P * K * P.pinv = K * P.pinv := by
  rw [Matrix.range_mulVecLin_le_iff_mul_pinv_mul_eq_self, Matrix.pinv_pinv]
  simp only [Matrix.mul_assoc]

/-- **Repaired pseudoinverse eigenvector lifting**: if `P * P.pinv = 1` and `K * P.pinv` leaves
the range of `P.pinv` invariant, then every eigenpair `(lam, φL)` of `P * K * P.pinv` lifts to
an eigenpair `(lam, P.pinv *ᵥ φL)` of `K` with `P.pinv *ᵥ φL ≠ 0`. -/
theorem prop1_repaired_pinv_lift_eigenpair [DecidableEq L]
    {P : Matrix L N 𝕜} (hP : P * P.pinv = 1) {K : Matrix N N 𝕜}
    (hrange : LinearMap.range (K * P.pinv).mulVecLin ≤ LinearMap.range P.pinv.mulVecLin)
    {lam : 𝕜} {φL : L → 𝕜} (hφL : φL ≠ 0) (heig : (P * K * P.pinv) *ᵥ φL = lam • φL) :
    P.pinv *ᵥ φL ≠ 0 ∧ K *ᵥ (P.pinv *ᵥ φL) = lam • (P.pinv *ᵥ φL) := by
  have hne : P.pinv *ᵥ φL ≠ 0 := fun h0 ↦ by
    have hmul : P *ᵥ (P.pinv *ᵥ φL) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec] at hmul; exact hφL hmul
  have hinv : P.pinv * P * K * P.pinv = K * P.pinv := (range_mul_pinv_le_iff P K).mp hrange
  refine ⟨hne, ?_⟩
  calc K *ᵥ (P.pinv *ᵥ φL)
      = (P.pinv * P * K * P.pinv) *ᵥ φL := by rw [Matrix.mulVec_mulVec, hinv]
    _ = P.pinv *ᵥ ((P * K * P.pinv) *ᵥ φL) := by
        simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = lam • (P.pinv *ᵥ φL) := by rw [heig, Matrix.mulVec_smul]

end RepairedConjugation

/-! ### 4. Exact rDMD Lifting and Bidirectional Nonzero Eigenpair Correspondence -/

section ExactRDMDLifting

/-- Left multiplication by `P` preserves the right kernel of `X` if and only if it preserves
matrix rank. -/
theorem ker_mul_eq_iff_rank_mul_eq {𝕜 L N M : Type*} [RCLike 𝕜] [Fintype N] [Fintype M]
    (P : Matrix L N 𝕜) (X : Matrix N M 𝕜) :
    LinearMap.ker (P * X).mulVecLin = LinearMap.ker X.mulVecLin ↔ (P * X).rank = X.rank := by
  have hfin_eq :
      (P * X).rank + Module.finrank 𝕜 (LinearMap.ker (P * X).mulVecLin) =
        X.rank + Module.finrank 𝕜 (LinearMap.ker X.mulVecLin) := by
    simpa only [Matrix.rank] using (P * X).mulVecLin.finrank_range_add_finrank_ker.trans
      X.mulVecLin.finrank_range_add_finrank_ker.symm
  refine ⟨fun hker ↦ by rw [hker] at hfin_eq; exact Nat.add_right_cancel hfin_eq, fun hrank ↦ ?_⟩
  rw [hrank] at hfin_eq
  have hle : LinearMap.ker X.mulVecLin ≤ LinearMap.ker (P * X).mulVecLin := fun v hv ↦ by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  exact (Submodule.eq_of_le_of_finrank_le hle (Nat.add_left_cancel hfin_eq).le).symm

variable {𝕜 L N M : Type*} [RCLike 𝕜] [Fintype L] [Fintype N] [Fintype M]

/-- **Core rDMD normal-product invariance**: when `ker (P * X) ≤ ker X` and `range Y ≤ range X`,
`(P * X).pinv * (P * Y) = X.pinv * Y`. -/
theorem pinv_mul_left_mul_eq_pinv_mul {P : Matrix L N 𝕜} {X Y : Matrix N M 𝕜}
    (hker : LinearMap.ker (P * X).mulVecLin ≤ LinearMap.ker X.mulVecLin)
    (hrange : LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin) :
    (P * X).pinv * (P * Y) = X.pinv * Y := by
  have hker_eq : LinearMap.ker (P * X).mulVecLin = LinearMap.ker X.mulVecLin :=
    le_antisymm hker fun v hv ↦ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hproj := Matrix.pinv_mul_eq_of_ker_eq hker_eq
  have hY := Matrix.range_mulVecLin_le_iff_mul_pinv_mul_eq_self.mp hrange
  calc (P * X).pinv * (P * Y)
      = (P * X).pinv * (P * (X * X.pinv * Y)) := by rw [hY]
    _ = ((P * X).pinv * (P * X)) * (X.pinv * Y) := by simp only [Matrix.mul_assoc]
    _ = (X.pinv * X * X.pinv) * Y := by rw [hproj]; simp only [Matrix.mul_assoc]
    _ = X.pinv * Y := by rw [Matrix.pinv_mul_self_mul_pinv]

/-- **Intertwining identity for the rDMD lift**: under `ker (P * X) ≤ ker X` and
`range Y ≤ range X`,
`exactDMD X Y * (Y * (P * X).pinv) = (Y * (P * X).pinv) * projectedDMD P X Y`. -/
theorem exactDMD_mul_lift_eq {P : Matrix L N 𝕜} {X Y : Matrix N M 𝕜}
    (hker : LinearMap.ker (P * X).mulVecLin ≤ LinearMap.ker X.mulVecLin)
    (hrange : LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin) :
    exactDMD X Y * (Y * (P * X).pinv) = (Y * (P * X).pinv) * projectedDMD P X Y := by
  rw [exactDMD_def, projectedDMD_def]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc X.pinv, ← pinv_mul_left_mul_eq_pinv_mul hker hrange]
  simp only [Matrix.mul_assoc]

private lemma rDMDLift_eigenpair_of_intertwining {P : Matrix L N 𝕜} {X Y : Matrix N M 𝕜}
    (hinter : exactDMD X Y * (Y * (P * X).pinv) = (Y * (P * X).pinv) * projectedDMD P X Y)
    {lam : 𝕜} (hlam : lam ≠ 0) {φL : L → 𝕜} (hφL : φL ≠ 0)
    (heig : projectedDMD P X Y *ᵥ φL = lam • φL) :
    rDMDLift P X Y φL ≠ 0 ∧
      exactDMD X Y *ᵥ rDMDLift P X Y φL = lam • rDMDLift P X Y φL ∧
      P *ᵥ rDMDLift P X Y φL = lam • φL := by
  have hproj : P *ᵥ rDMDLift P X Y φL = lam • φL := by rw [mulVec_rDMDLift_eq, heig]
  have hne : rDMDLift P X Y φL ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.mulVec_zero] at hproj
    exact hφL ((smul_eq_zero.mp hproj.symm).resolve_left hlam)
  refine ⟨hne, ?_, hproj⟩
  calc exactDMD X Y *ᵥ rDMDLift P X Y φL
      = ((Y * (P * X).pinv) * projectedDMD P X Y) *ᵥ φL := by
        rw [rDMDLift_apply, Matrix.mulVec_mulVec, hinter]
    _ = lam • rDMDLift P X Y φL := by
        rw [← Matrix.mulVec_mulVec, heig, ← rDMDLift_apply, rDMDLift_smul]

/-- **Exact rDMD eigenvector lifting**: under `ker (P * X) ≤ ker X` and `range Y ≤ range X`,
every nonzero eigenpair `(lam, φL)` (`lam ≠ 0`, `φL ≠ 0`) of `projectedDMD P X Y` lifts via
`rDMDLift P X Y φL` to a nonzero eigenvector of `exactDMD X Y` with eigenvalue `lam` whose
projection under `P` equals `lam • φL`. -/
theorem exactDMD_rDMDLift_eigenpair {P : Matrix L N 𝕜} {X Y : Matrix N M 𝕜}
    (hker : LinearMap.ker (P * X).mulVecLin ≤ LinearMap.ker X.mulVecLin)
    (hrange : LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin)
    {lam : 𝕜} (hlam : lam ≠ 0) {φL : L → 𝕜} (hφL : φL ≠ 0)
    (heig : projectedDMD P X Y *ᵥ φL = lam • φL) :
    rDMDLift P X Y φL ≠ 0 ∧
      exactDMD X Y *ᵥ rDMDLift P X Y φL = lam • rDMDLift P X Y φL ∧
      P *ᵥ rDMDLift P X Y φL = lam • φL :=
  rDMDLift_eigenpair_of_intertwining (exactDMD_mul_lift_eq hker hrange) hlam hφL heig

/-- **Exact rDMD eigenvector projection**: under `ker (P * X) ≤ ker X` and `range Y ≤ range X`,
every nonzero eigenpair `(lam, φ)` (`lam ≠ 0`, `φ ≠ 0`) of `exactDMD X Y` projects via `P *ᵥ φ`
to a nonzero eigenvector of `projectedDMD P X Y` with eigenvalue `lam`, and lifting recovers
`lam • φ`. -/
theorem projectedDMD_mulVec_eigenpair {P : Matrix L N 𝕜} {X Y : Matrix N M 𝕜}
    (hker : LinearMap.ker (P * X).mulVecLin ≤ LinearMap.ker X.mulVecLin)
    (hrange : LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin)
    {lam : 𝕜} (hlam : lam ≠ 0) {φ : N → 𝕜} (hφ : φ ≠ 0)
    (heig : exactDMD X Y *ᵥ φ = lam • φ) :
    P *ᵥ φ ≠ 0 ∧
      projectedDMD P X Y *ᵥ (P *ᵥ φ) = lam • (P *ᵥ φ) ∧
      rDMDLift P X Y (P *ᵥ φ) = lam • φ := by
  have hlift : rDMDLift P X Y (P *ᵥ φ) = lam • φ := by
    have hφ_eq : φ = lam⁻¹ • (exactDMD X Y *ᵥ φ) := by
      rw [heig, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    calc rDMDLift P X Y (P *ᵥ φ)
        = lam⁻¹ • ((Y * ((P * X).pinv * (P * Y)) * X.pinv) *ᵥ φ) := by
          conv_lhs => rw [hφ_eq, exactDMD_def, rDMDLift_apply]
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = lam⁻¹ • (exactDMD X Y *ᵥ (exactDMD X Y *ᵥ φ)) := by
          rw [pinv_mul_left_mul_eq_pinv_mul hker hrange, exactDMD_def]
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = lam • φ := by
          rw [heig, Matrix.mulVec_smul, heig, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  have hne : P *ᵥ φ ≠ 0 := fun h0 ↦ by
    rw [h0, rDMDLift_zero] at hlift
    exact hφ ((smul_eq_zero.mp hlift.symm).resolve_left hlam)
  exact ⟨hne, by rw [← mulVec_rDMDLift_eq, hlift, Matrix.mulVec_smul], hlift⟩

/-- **Bidirectional nonzero eigenpair correspondence**: under `ker (P * X) ≤ ker X` and
`range Y ≤ range X`, a nonzero scalar `lam ≠ 0` is an eigenvalue of `projectedDMD P X Y` if and
only if it is an eigenvalue of `exactDMD X Y`. -/
theorem eigenpair_projectedDMD_iff_exactDMD_nonzero {P : Matrix L N 𝕜} {X Y : Matrix N M 𝕜}
    (hker : LinearMap.ker (P * X).mulVecLin ≤ LinearMap.ker X.mulVecLin)
    (hrange : LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin)
    {lam : 𝕜} (hlam : lam ≠ 0) :
    (∃ φL : L → 𝕜, φL ≠ 0 ∧ projectedDMD P X Y *ᵥ φL = lam • φL) ↔
      (∃ φ : N → 𝕜, φ ≠ 0 ∧ exactDMD X Y *ᵥ φ = lam • φ) := by
  refine ⟨fun ⟨φL, hφL, heig⟩ ↦ ?_, fun ⟨φ, hφ, heig⟩ ↦ ?_⟩
  · obtain ⟨hne, heig', _⟩ := exactDMD_rDMDLift_eigenpair hker hrange hlam hφL heig
    exact ⟨rDMDLift P X Y φL, hne, heig'⟩
  · obtain ⟨hne, heig', _⟩ := projectedDMD_mulVec_eigenpair hker hrange hlam hφ heig
    exact ⟨P *ᵥ φ, hne, heig'⟩

/-- Under coisometry `P * Pᴴ = 1` and `range X ≤ range Pᴴ`, `(P * X).pinv * P = X.pinv`. -/
theorem pinv_mul_eq_pinv_of_coisometry [DecidableEq L]
    {P : Matrix L N 𝕜} (hP : P * Pᴴ = 1) (X : Matrix N M 𝕜)
    (hX : LinearMap.range X.mulVecLin ≤ LinearMap.range Pᴴ.mulVecLin) :
    (P * X).pinv * P = X.pinv := by
  have hPX_fix := (range_le_range_conjTranspose_iff_of_mul_conjTranspose_eq_one hP X).mp hX
  have hPX_pinv := (pinv_mul_of_coisometry_of_range_le hP X X hX).2.1
  have hX_adj : Xᴴ * (Pᴴ * P) = Xᴴ := by
    calc Xᴴ * (Pᴴ * P)
        = (Pᴴ * P * X)ᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
      _ = Xᴴ := by rw [hPX_fix]
  calc (P * X).pinv * P
      = (X.pinv * X * X.pinv) * (Pᴴ * P) := by
        rw [hPX_pinv, Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
    _ = X.pinv * X.pinvᴴ * (Xᴴ * (Pᴴ * P)) := by
        rw [Matrix.mul_assoc X.pinv, ← (Matrix.isHermitian_mul_pinv X).eq,
          Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = X.pinv * (X * X.pinv)ᴴ := by
        rw [hX_adj, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = X.pinv := by
        rw [(Matrix.isHermitian_mul_pinv X).eq, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]

/-- **Unconditional intertwining under `(P * X).pinv * P = X.pinv`**: without requiring
`range Y ≤ range X`,
`exactDMD X Y * (Y * (P * X).pinv) = (Y * (P * X).pinv) * projectedDMD P X Y`. -/
theorem exactDMD_mul_lift_eq_of_pinv_mul_eq {P : Matrix L N 𝕜} {X Y : Matrix N M 𝕜}
    (hpinv : (P * X).pinv * P = X.pinv) :
    exactDMD X Y * (Y * (P * X).pinv) = (Y * (P * X).pinv) * projectedDMD P X Y := by
  rw [exactDMD_def, projectedDMD_def, ← hpinv]; simp only [Matrix.mul_assoc]

/-- **rDMD lifting without range invariance**: whenever `(P * X).pinv * P = X.pinv`, every
nonzero eigenpair `(lam, φL)` of `projectedDMD P X Y` lifts via `rDMDLift P X Y φL` to a nonzero
eigenpair of `exactDMD X Y`, without assuming `range Y ≤ range X`. -/
theorem exactDMD_rDMDLift_eigenpair_of_pinv_mul_eq {P : Matrix L N 𝕜} {X Y : Matrix N M 𝕜}
    (hpinv : (P * X).pinv * P = X.pinv)
    {lam : 𝕜} (hlam : lam ≠ 0) {φL : L → 𝕜} (hφL : φL ≠ 0)
    (heig : projectedDMD P X Y *ᵥ φL = lam • φL) :
    rDMDLift P X Y φL ≠ 0 ∧
      exactDMD X Y *ᵥ rDMDLift P X Y φL = lam • rDMDLift P X Y φL ∧
      P *ᵥ rDMDLift P X Y φL = lam • φL :=
  rDMDLift_eigenpair_of_intertwining (exactDMD_mul_lift_eq_of_pinv_mul_eq hpinv) hlam hφL heig

end ExactRDMDLifting

/-! ### 5. Repaired Modal Separation Decomposition -/

section ModalSeparation

variable {𝕜 L N M r : Type*} [RCLike 𝕜] [Fintype L] [Fintype N] [Fintype r]
  [DecidableEq r]

variable [Fintype M] in
/-- **Spectral factorization of Projected DMD**: under `X = Φ * T` and
`Y = Φ * Matrix.diagonal lam * T` with `P * Φ` of full column rank and `T` of full row rank,
`projectedDMD P X Y = (P * Φ) * Matrix.diagonal lam * (P * Φ).pinv`, the lift operator satisfies
`(Y * (P * X).pinv) * (P * Φ) = Φ * Matrix.diagonal lam`, and each projected mode `(P * Φ).col k`
lifts via `rDMDLift` to `lam k • Φ.col k`, matching the exact DMD mode eigenpair. -/
theorem projectedDMD_spectral_factorization {P : Matrix L N 𝕜} {X Y : Matrix N M 𝕜}
    {Φ : Matrix N r 𝕜} {T : Matrix r M 𝕜} {lam : r → 𝕜}
    (hX : X = Φ * T) (hY : Y = Φ * Matrix.diagonal lam * T)
    (hPΦ : (P * Φ).rank = Fintype.card r) (hT : T.rank = Fintype.card r) :
    projectedDMD P X Y = (P * Φ) * Matrix.diagonal lam * (P * Φ).pinv ∧
      (Y * (P * X).pinv) * (P * Φ) = Φ * Matrix.diagonal lam ∧
      ∀ k : r,
        rDMDLift P X Y ((P * Φ).col k) = lam k • Φ.col k ∧
          exactDMD X Y *ᵥ Φ.col k = lam k • Φ.col k := by
  have hPX : P * X = (P * Φ) * T := by rw [hX, Matrix.mul_assoc]
  have hPY : P * Y = (P * Φ) * Matrix.diagonal lam * T := by rw [hY]; simp only [Matrix.mul_assoc]
  have hproj : projectedDMD P X Y = (P * Φ) * Matrix.diagonal lam * (P * Φ).pinv := by
    rw [projectedDMD_eq_exactDMD]; exact exactDMD_of_spectral_factorization hPX hPY hPΦ hT
  have hPX_pinv : (P * X).pinv = T.pinv * (P * Φ).pinv := by
    rw [hPX]; exact pinv_mul_of_full_rank hPΦ hT
  have hlift_mat : (Y * (P * X).pinv) * (P * Φ) = Φ * Matrix.diagonal lam := by
    calc (Y * (P * X).pinv) * (P * Φ)
        = (Φ * Matrix.diagonal lam) * (T * T.pinv) * ((P * Φ).pinv * (P * Φ)) := by
          rw [hY, hPX_pinv]; simp only [Matrix.mul_assoc]
      _ = Φ * Matrix.diagonal lam := by
          rw [mul_pinv_self_of_rank_eq_card hT, pinv_mul_self_of_rank_eq_card hPΦ,
            Matrix.mul_one, Matrix.mul_one]
  have hΦ : Φ.rank = Fintype.card r :=
    le_antisymm Φ.rank_le_card_width (hPΦ ▸ Matrix.rank_mul_le_right P Φ)
  refine ⟨hproj, hlift_mat, fun k ↦ ⟨?_, (exactDMD_mulVec_col_of_spectral_factorization
    hX hY hΦ hT k).2⟩⟩
  calc rDMDLift P X Y ((P * Φ).col k)
      = (Φ * Matrix.diagonal lam) *ᵥ Pi.single k 1 := by
        rw [rDMDLift_apply, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hlift_mat]
    _ = Φ *ᵥ (lam k • Pi.single k 1) := by
        rw [← Matrix.mulVec_mulVec]; congr 1; ext i
        rcases eq_or_ne i k with rfl | hi
        · simp [Matrix.mulVec_diagonal]
        · simp [hi, Matrix.mulVec_diagonal]
    _ = lam k • Φ.col k := by rw [Matrix.mulVec_smul, Matrix.mulVec_single_one]

/-- **Repaired projected variable separation**: when `X` and `Y` are fixed by `P.pinv * P` and
factor as `X = Φ * T` and `Y = Φ * Matrix.diagonal lam * T`, setting `ΦTilde := P * Φ` gives
`X = P.pinv * ΦTilde * T` and `Y = P.pinv * ΦTilde * Matrix.diagonal lam * T`. -/
theorem projected_var_sep_of_range_pinv {P : Matrix L N 𝕜} {X Y : Matrix N M 𝕜}
    {Φ : Matrix N r 𝕜} {T : Matrix r M 𝕜} {lam : r → 𝕜}
    (hX_pinv : P.pinv * P * X = X) (hY_pinv : P.pinv * P * Y = Y)
    (hX : X = Φ * T) (hY : Y = Φ * Matrix.diagonal lam * T) :
    let ΦTilde : Matrix L r 𝕜 := P * Φ
    X = P.pinv * ΦTilde * T ∧ Y = P.pinv * ΦTilde * Matrix.diagonal lam * T := by
  intro ΦTilde
  exact ⟨by rw [← hX_pinv, hX]; simp only [ΦTilde, Matrix.mul_assoc],
    by rw [← hY_pinv, hY]; simp only [ΦTilde, Matrix.mul_assoc]⟩

end ModalSeparation

/-! ### 6. Compact SVD and QR Subspace Projections -/

section SVDAndQRRemarks

private lemma diagonal_isUnit_det {r : ℕ} {s : Fin r → ℝ} (hs : ∀ k, s k ≠ 0) :
    IsUnit (Matrix.diagonal s).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  exact fun k ↦ (hs k).isUnit

/-- **Compact SVD projected DMD formulas**: for a compact SVD `D : Matrix.CompactSVD N M r` of
`X` with nonzero singular values `D.s`, projecting via `D.Uᵀ` yields `(D.Uᵀ).pinv = D.U`,
`(D.Uᵀ * X).pinv = D.V * (Matrix.diagonal D.s)⁻¹`,
`X.pinv = D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ`,
`projectedDMD D.Uᵀ X Y = D.Uᵀ * Y * D.V * (Matrix.diagonal D.s)⁻¹`, and
`projectedDMD D.Uᵀ X Y = D.Uᵀ * exactDMD X Y * D.U`. -/
theorem projectedDMD_compactSVD {N M r : ℕ} {D : Matrix.CompactSVD N M r}
    {X Y : Matrix (Fin N) (Fin M) ℝ} (hD : D.IsCompactSVD X) (hs : ∀ k, D.s k ≠ 0) :
    (D.Uᵀ).pinv = D.U ∧
      (D.Uᵀ * X).pinv = D.V * (Matrix.diagonal D.s)⁻¹ ∧
      X.pinv = D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ ∧
      projectedDMD D.Uᵀ X Y = D.Uᵀ * Y * D.V * (Matrix.diagonal D.s)⁻¹ ∧
      projectedDMD D.Uᵀ X Y = D.Uᵀ * exactDMD X Y * D.U := by
  rw [Matrix.CompactSVD.isCompactSVD_iff, Matrix.CompactSVD.eval_def] at hD
  rcases hD with ⟨hUU, hVV, _, hX⟩
  have hS_right := Matrix.mul_nonsing_inv _ (diagonal_isUnit_det hs)
  have hS_left := Matrix.nonsing_inv_mul _ (diagonal_isUnit_det hs)
  have hUU_herm : (D.U * D.Uᵀ).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self D.U
  have hVV_herm : (D.V * D.Vᵀ).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self D.V
  have hU_pinv : (D.Uᵀ).pinv = D.U := by
    have hP : D.Uᵀ * (D.Uᵀ)ᴴ = 1 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hUU
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      pinv_eq_conjTranspose_of_mul_conjTranspose_eq_one hP
  have hUX : D.Uᵀ * X = Matrix.diagonal D.s * D.Vᵀ := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hUX_pinv : (D.Uᵀ * X).pinv = D.V * (Matrix.diagonal D.s)⁻¹ := by
    rw [hUX, Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    have hAG : (Matrix.diagonal D.s * D.Vᵀ) * (D.V * (Matrix.diagonal D.s)⁻¹) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc D.Vᵀ, hVV, Matrix.one_mul, hS_right]
    have hGA : (D.V * (Matrix.diagonal D.s)⁻¹) * (Matrix.diagonal D.s * D.Vᵀ) = D.V * D.Vᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal D.s)⁻¹, hS_left, Matrix.one_mul]
    exact ⟨by rw [← Matrix.mul_assoc, hAG, Matrix.one_mul],
      by rw [Matrix.mul_assoc, hAG, Matrix.mul_one],
      hAG.symm ▸ Matrix.isHermitian_one, hGA.symm ▸ hVV_herm⟩
  have hX_pinv : X.pinv = D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ := by
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    have hXG : X * (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) = D.U * D.Uᵀ := by
      rw [hX]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D.Vᵀ, hVV, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal D.s),
        hS_right, Matrix.one_mul]
    have hGX : (D.V * (Matrix.diagonal D.s)⁻¹ * D.Uᵀ) * X = D.V * D.Vᵀ := by
      rw [hX]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D.Uᵀ, hUU, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal D.s)⁻¹, hS_left, Matrix.one_mul]
    refine ⟨?_, ?_, hXG.symm ▸ hUU_herm, hGX.symm ▸ hVV_herm⟩
    · rw [hXG]; nth_rw 1 [hX]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D.Uᵀ, hUU, Matrix.one_mul, ← Matrix.mul_assoc, ← hX]
    · rw [hGX]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc D.Vᵀ, hVV, Matrix.one_mul]
  have hproj_svd : projectedDMD D.Uᵀ X Y = D.Uᵀ * Y * D.V * (Matrix.diagonal D.s)⁻¹ := by
    rw [projectedDMD_def, hUX_pinv]; simp only [Matrix.mul_assoc]
  have hproj_conj : projectedDMD D.Uᵀ X Y = D.Uᵀ * exactDMD X Y * D.U := by
    rw [hproj_svd, exactDMD_def, hX_pinv]; simp only [Matrix.mul_assoc]
    rw [hUU, Matrix.mul_one]
  exact ⟨hU_pinv, hUX_pinv, hX_pinv, hproj_svd, hproj_conj⟩

/-- **Exact DMD vs. Standard DMD mode lifting under compact SVD**: for `D` a compact SVD of `X`
with nonzero singular values, the Exact DMD vector `(Y * D.V * (Matrix.diagonal D.s)⁻¹) *ᵥ φL`
coincides with `rDMDLift D.Uᵀ X Y φL`, lifts any nonzero eigenpair `(lam, φL)` of
`projectedDMD D.Uᵀ X Y` to a nonzero eigenpair of `exactDMD X Y`, and equals `lam • (D.U *ᵥ φL)`
when `D.U * D.Uᵀ * Y = Y`. -/
theorem exactDMD_rDMDLift_compactSVD {N M r : ℕ} {D : Matrix.CompactSVD N M r}
    {X Y : Matrix (Fin N) (Fin M) ℝ} (hD : D.IsCompactSVD X) (hs : ∀ k, D.s k ≠ 0)
    {lam : ℝ} (hlam : lam ≠ 0) {φL : Fin r → ℝ} (hφL : φL ≠ 0)
    (heig : projectedDMD D.Uᵀ X Y *ᵥ φL = lam • φL) :
    let φ_hat := (Y * D.V * (Matrix.diagonal D.s)⁻¹) *ᵥ φL
    φ_hat = rDMDLift D.Uᵀ X Y φL ∧
      φ_hat ≠ 0 ∧
      exactDMD X Y *ᵥ φ_hat = lam • φ_hat ∧
      (D.U * D.Uᵀ * Y = Y → φ_hat = lam • (D.U *ᵥ φL)) := by
  intro φ_hat
  obtain ⟨_, hUX_pinv, hX_pinv, hproj_svd, _⟩ := projectedDMD_compactSVD (Y := Y) hD hs
  have hφ_eq : φ_hat = rDMDLift D.Uᵀ X Y φL := by
    rw [rDMDLift_apply, hUX_pinv]; simp only [φ_hat, Matrix.mul_assoc]
  have hpinv : (D.Uᵀ * X).pinv * D.Uᵀ = X.pinv := by rw [hUX_pinv, hX_pinv]
  obtain ⟨hne, heig', _⟩ := exactDMD_rDMDLift_eigenpair_of_pinv_mul_eq hpinv hlam hφL heig
  refine ⟨hφ_eq, hφ_eq ▸ hne, hφ_eq ▸ heig', fun hY ↦ ?_⟩
  calc φ_hat
      = (D.U * D.Uᵀ * Y * D.V * (Matrix.diagonal D.s)⁻¹) *ᵥ φL := by rw [hY]
    _ = (D.U * (D.Uᵀ * Y * D.V * (Matrix.diagonal D.s)⁻¹)) *ᵥ φL := by
        simp only [Matrix.mul_assoc]
    _ = lam • (D.U *ᵥ φL) := by
        rw [← hproj_svd, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]

/-- **QR subspace projected DMD**: if `Q : Matrix N K 𝕜` has orthonormal columns (`Qᴴ * Q = 1`)
whose column space contains both `range X` and `range Y`, then `P := Qᴴ` satisfies the
conjugation formula `projectedDMD P X Y = P * exactDMD X Y * P.pinv`, lifts every eigenpair
`(lam, φL)` of `projectedDMD P X Y` to `Q *ᵥ φL`, and satisfies
`rDMDLift P X Y φL = lam • (Q *ᵥ φL)`. -/
theorem projectedDMD_qr_subspace {𝕜 N M K : Type*} [RCLike 𝕜] [Fintype N] [Fintype M] [Fintype K]
    [DecidableEq K] {Q : Matrix N K 𝕜} (hQ : Qᴴ * Q = 1) {X Y : Matrix N M 𝕜}
    (hX : LinearMap.range X.mulVecLin ≤ LinearMap.range Q.mulVecLin)
    (hY : LinearMap.range Y.mulVecLin ≤ LinearMap.range Q.mulVecLin) :
    let P := Qᴴ
    projectedDMD P X Y = P * exactDMD X Y * P.pinv ∧
      ∀ (lam : 𝕜) (φL : K → 𝕜), φL ≠ 0 → projectedDMD P X Y *ᵥ φL = lam • φL →
        Q *ᵥ φL ≠ 0 ∧ exactDMD X Y *ᵥ (Q *ᵥ φL) = lam • (Q *ᵥ φL) ∧
          rDMDLift P X Y φL = lam • (Q *ᵥ φL) := by
  intro P
  have hP : P * Pᴴ = 1 := by simpa [P] using hQ
  have hX' : LinearMap.range X.mulVecLin ≤ LinearMap.range Pᴴ.mulVecLin := by simpa [P] using hX
  obtain ⟨hPpinv, _, hconj⟩ := pinv_mul_of_coisometry_of_range_le hP X Y hX'
  have hPQ : P * P.pinv = 1 := by rw [hPpinv]; exact hP
  have hPQ_eq : P.pinv = Q := by simpa [P] using hPpinv
  have hQQY : Q * Qᴴ * Y = Y := by
    have hQpinv : Q.pinv = Qᴴ := by
      simpa [P, Matrix.pinv_conjTranspose] using congrArg Matrix.conjTranspose hPpinv
    simpa [hQpinv] using Matrix.range_mulVecLin_le_iff_mul_pinv_mul_eq_self.mp hY
  refine ⟨hconj, fun lam φL hφL heig ↦ ?_⟩
  have hK_range : LinearMap.range ((exactDMD X Y) * P.pinv).mulVecLin ≤
      LinearMap.range P.pinv.mulVecLin := by
    rintro v hv
    rcases (LinearMap.mem_range.mp hv) with ⟨u, rfl⟩
    have hv_Y : (exactDMD X Y * P.pinv).mulVecLin u ∈ LinearMap.range Y.mulVecLin :=
      ⟨(X.pinv * P.pinv) *ᵥ u, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, exactDMD_def, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]⟩
    simpa [hPQ_eq] using hY hv_Y
  obtain ⟨hne, heig_lift⟩ :=
    prop1_repaired_pinv_lift_eigenpair hPQ hK_range hφL (by rwa [← hconj])
  rw [hPQ_eq] at hne heig_lift
  refine ⟨hne, heig_lift, ?_⟩
  calc rDMDLift P X Y φL
      = ((Q * Qᴴ * Y) * (P * X).pinv) *ᵥ φL := by rw [rDMDLift_apply, hQQY]
    _ = (Q * (P * Y * (P * X).pinv)) *ᵥ φL := by simp only [P, Matrix.mul_assoc]
    _ = lam • (Q *ᵥ φL) := by
        rw [← projectedDMD_def, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]

end SVDAndQRRemarks

/-! ### 7. Almost-Sure Gaussian rDMD Eigenpair Recovery -/

section AlmostSureRDMD

/-- **Almost-sure rDMD eigenpair correspondence**: if `X, Y : Matrix (Fin N) (Fin M) ℝ` satisfy
`X.rank ≤ L` and `LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin`, then for
`Matrix.scaledGaussianMatrixMeasure L N`-almost every random projection `R`,
`(R * X).pinv * (R * Y) = X.pinv * Y`, every nonzero eigenvalue `lam ≠ 0` of `projectedDMD R X Y`
corresponds bijectively to `exactDMD X Y`, and `rDMDLift R X Y` explicitly lifts projected
eigenvectors while `R *ᵥ ·` explicitly projects ambient eigenvectors. -/
theorem ae_rDMD_eigenpair_correspondence {L N M : ℕ} (X Y : Matrix (Fin N) (Fin M) ℝ)
    (hX : X.rank ≤ L) (hY : LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin) :
    ∀ᵐ R ∂Matrix.scaledGaussianMatrixMeasure L N,
      (R * X).pinv * (R * Y) = X.pinv * Y ∧
      (∀ lam : ℝ, lam ≠ 0 →
        ((∃ φL : Fin L → ℝ, φL ≠ 0 ∧ projectedDMD R X Y *ᵥ φL = lam • φL) ↔
          (∃ φ : Fin N → ℝ, φ ≠ 0 ∧ exactDMD X Y *ᵥ φ = lam • φ))) ∧
      (∀ (lam : ℝ) (φL : Fin L → ℝ), lam ≠ 0 → φL ≠ 0 →
        projectedDMD R X Y *ᵥ φL = lam • φL →
        rDMDLift R X Y φL ≠ 0 ∧
          exactDMD X Y *ᵥ rDMDLift R X Y φL = lam • rDMDLift R X Y φL ∧
          R *ᵥ rDMDLift R X Y φL = lam • φL) ∧
      (∀ (lam : ℝ) (φ : Fin N → ℝ), lam ≠ 0 → φ ≠ 0 →
        exactDMD X Y *ᵥ φ = lam • φ →
        R *ᵥ φ ≠ 0 ∧
          projectedDMD R X Y *ᵥ (R *ᵥ φ) = lam • (R *ᵥ φ) ∧
          rDMDLift R X Y (R *ᵥ φ) = lam • φ) := by
  filter_upwards [ae_ker_gaussianScaledMatrix_mul_eq X hX] with R hker
  exact ⟨pinv_mul_left_mul_eq_pinv_mul hker.le hY,
    fun lam hlam ↦ eigenpair_projectedDMD_iff_exactDMD_nonzero hker.le hY hlam,
    fun lam φL hlam hφL heig ↦ exactDMD_rDMDLift_eigenpair hker.le hY hlam hφL heig,
    fun lam φ hlam hφ heig ↦ projectedDMD_mulVec_eigenpair hker.le hY hlam hφ heig⟩

/-- **Probability-one rDMD eigenpair recovery**: the real measure under
`Matrix.scaledGaussianMatrixMeasure L N` of the event that `(R * X).pinv * (R * Y) = X.pinv * Y`,
every nonzero eigenvalue matches bidirectionally, and `rDMDLift R X Y` lifts projected eigenpairs
equals `1`. -/
theorem measureReal_rDMD_eigenpair_correspondence_eq_one {L N M : ℕ}
    (X Y : Matrix (Fin N) (Fin M) ℝ) (hX : X.rank ≤ L)
    (hY : LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin) :
    (Matrix.scaledGaussianMatrixMeasure L N).real
      {R : Matrix (Fin L) (Fin N) ℝ |
        (R * X).pinv * (R * Y) = X.pinv * Y ∧
        (∀ lam : ℝ, lam ≠ 0 →
          ((∃ φL : Fin L → ℝ, φL ≠ 0 ∧ projectedDMD R X Y *ᵥ φL = lam • φL) ↔
            (∃ φ : Fin N → ℝ, φ ≠ 0 ∧ exactDMD X Y *ᵥ φ = lam • φ))) ∧
        (∀ (lam : ℝ) (φL : Fin L → ℝ), lam ≠ 0 → φL ≠ 0 →
          projectedDMD R X Y *ᵥ φL = lam • φL →
          rDMDLift R X Y φL ≠ 0 ∧
            exactDMD X Y *ᵥ rDMDLift R X Y φL = lam • rDMDLift R X Y φL ∧
            R *ᵥ rDMDLift R X Y φL = lam • φL)} = 1 := by
  refine le_antisymm ?_ (le_trans (measureReal_ker_gaussianScaledMatrix_mul_eq_one X hX).ge
      (MeasureTheory.measureReal_mono fun R hker ↦
        ⟨pinv_mul_left_mul_eq_pinv_mul hker.le hY,
          fun lam hlam ↦ eigenpair_projectedDMD_iff_exactDMD_nonzero hker.le hY hlam,
          fun lam φL hlam hφL heig ↦ exactDMD_rDMDLift_eigenpair hker.le hY hlam hφL heig⟩))
  simpa [MeasureTheory.measureReal_def, MeasureTheory.measure_univ] using
    MeasureTheory.measureReal_mono (Set.subset_univ _)
      (μ := Matrix.scaledGaussianMatrixMeasure L N)

end AlmostSureRDMD

end Papers.arxiv_2110_01718
