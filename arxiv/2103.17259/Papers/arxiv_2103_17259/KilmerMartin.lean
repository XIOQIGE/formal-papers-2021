module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Chen Ling, Jinejie Liu, Chen
   Ouyang, "An Orthogonal Equivalence Theorem for Third Order Tensors", arXiv:2103.17259,
   https://arxiv.org/abs/2103.17259. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17259.Preliminaries
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# The Kilmer–Martin Mapping and Orthogonal Equivalence

Formalization of Section 3 ("The Kilmer–Martin Mapping and Orthogonal Equivalence") and the
inverse-DFT / singular-value entry identities from Section 5 of
`main.tex` (`arXiv:2103.17259`), under standard Lean axioms.

## Main declarations

1. **DFT slices and block-diagonalization**: `dftOmega`, `dftSlice`, `dftBlockDiag`,
   `dftMatrix_kronecker_mul_bcirc_mul_conjTranspose`,
   `bcirc_ofReal_eq_conjTranspose_dftMatrix_mul_dftBlockDiag`,
   `ofReal_apply_eq_inv_dftSlice`, `ext_dftSlice`, multiplicativity `dftSlice_tProd`,
   conjugate-index symmetry `dftSlice_neg_eq_map_star`, and unitarity of slices of orthogonal
   tensors (`dftSlice_mem_unitaryGroup_of_isOrthogonalTensor`).
2. **Singular-value slices and Kilmer–Martin mapping**: `svdDiagSlice`, `svdBlockDiag`,
   `singularValues_toEuclideanLin_map_conj`, `kilmerMartinMap`, `bcirc_kilmerMartinMap_ofReal`,
   `isFDiagonal_kilmerMartinMap`, `ofReal_diagEntry_kilmerMartinMap`, `diagEntry_kilmerMartinMap`,
   `kilmerMartinMap_zero_zero_zero`, `abs_kilmerMartinMap_le_zero_zero_zero`, and Frobenius norm
   invariance (`frobNormSq_kilmerMartinMap`, `frobNorm_kilmerMartinMap`).
3. **Kilmer–Martin T-SVD factorization**: coherent conjugate-symmetric unitary factors
   `kilmerMartinPhi` and `kilmerMartinPsi`, orthogonal tensors `kilmerMartinU` and
   `kilmerMartinV`, and `eq_kilmerMartin_tsvd`.
4. **Tube Parseval, T-singular values, and tubal rank identity**:
   `sum_sq_diagEntry_kilmerMartinMap`, `antitone_sum_sq_diagEntry_kilmerMartinMap`,
   `tSingularValue`, `antitone_tSingularValue`, and `card_tSingularValue_ne_zero_eq_tubalRank`.
5. **Orthogonal equivalence and invariance**: `IsOrthogonallyEquivalent`,
   `equivalence_isOrthogonallyEquivalent`, `isOrthogonallyEquivalent_kilmerMartinMap`,
   `kilmerMartinMap_eq_of_isOrthogonallyEquivalent`,
   `isOrthogonallyEquivalent_iff_kilmerMartinMap_eq`,
   `tubalRank_eq_of_isOrthogonallyEquivalent`, `tSingularValue_eq_of_isOrthogonallyEquivalent`,
   and `tubalRank_and_tSingularValue_set_eq_of_isOrthogonallyEquivalent`.
6. **Matrix singular-value norm helpers**: `norm_matrix_apply_le_singularValues_zero` and
   `singularValues_zero_matrix_add_le`.

## Source correspondence

- `main.tex`:
  - Lines 204–214 (``): `dftOmega`, `dftSlice`, `dftBlockDiag`,
    `dftMatrix_kronecker_mul_bcirc_mul_conjTranspose`.
  - Lines 215–234 (``, ``, ``): `svdDiagSlice`,
    `svdBlockDiag`, `kilmerMartinMap`, `bcirc_kilmerMartinMap_ofReal`,
    `isFDiagonal_kilmerMartinMap`, `ofReal_diagEntry_kilmerMartinMap`,
    `diagEntry_kilmerMartinMap`.
  - Lines 238–256 (``): `kilmerMartinPhi`, `kilmerMartinPsi`, `kilmerMartinU`,
    `kilmerMartinV`, `isOrthogonalTensor_kilmerMartinU`, `isOrthogonalTensor_kilmerMartinV`,
    `eq_kilmerMartin_tsvd`.
  - Lines 258–266 (``): `sum_sq_diagEntry_kilmerMartinMap`,
    `antitone_sum_sq_diagEntry_kilmerMartinMap`, `tSingularValue`,
    `card_tSingularValue_ne_zero_eq_tubalRank`.
  - Lines 269–296 (``, ``): `IsOrthogonallyEquivalent`,
    `kilmerMartinMap_eq_of_tProd_orthogonal`, `kilmerMartinMap_eq_of_isOrthogonallyEquivalent`,
    `isOrthogonallyEquivalent_iff_kilmerMartinMap_eq`, `tubalRank_eq_of_isOrthogonallyEquivalent`,
    `tSingularValue_eq_of_isOrthogonallyEquivalent`,
    `tubalRank_and_tSingularValue_set_eq_of_isOrthogonallyEquivalent`.
  - Lines 425–432 (``, ``): `ofReal_apply_eq_inv_dftSlice`,
    `kilmerMartinMap_zero_zero_zero`, `abs_kilmerMartinMap_le_zero_zero_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Kronecker

namespace Papers.arxiv_2103_17259

/-! ### 1. DFT Slices and Block-Diagonalization -/

section DFTSlices

/-- Primitive `p`-th root of unity `exp (-2πi / p)` used in the DFT along the third mode. -/
noncomputable def dftOmega (p : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I / (p : ℂ))

theorem dftOmega_def (p : ℕ) :
    dftOmega p = Complex.exp (-2 * Real.pi * Complex.I / (p : ℂ)) := rfl

theorem norm_dftOmega (p : ℕ) : ‖dftOmega p‖ = 1 := by
  rw [dftOmega_def,
    show -2 * Real.pi * Complex.I / (p : ℂ) =
      ((-2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma star_dftOmega_mul_dftOmega (p : ℕ) : star (dftOmega p) * dftOmega p = 1 := by
  rw [RCLike.star_def, RCLike.conj_mul, norm_dftOmega p]; norm_num

theorem dftOmega_pow_self (p : ℕ) : dftOmega p ^ p = 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    rw [dftOmega_def, ← Complex.exp_nat_mul,
      show (p : ℂ) * (-2 * Real.pi * Complex.I / (p : ℂ)) = -(2 * Real.pi * Complex.I) by
        field_simp [hp0], Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

private lemma dftOmega_pow_eq_exp (p a b : ℕ) :
    dftOmega p ^ (a * b) =
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (p : ℂ)) := by
  rw [dftOmega_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma dftMatrix_apply_eq_dftOmega (p : ℕ) (l k : Fin p) :
    Matrix.dftMatrix p l k = (Real.sqrt p : ℂ)⁻¹ * dftOmega p ^ ((k : ℕ) * (l : ℕ)) := by
  rw [Matrix.dftMatrix_apply, ← dftOmega_pow_eq_exp p l k, mul_comm (k : ℕ) (l : ℕ)]

private lemma conjTranspose_dftMatrix_apply_eq_dftOmega (p : ℕ) (k l : Fin p) :
    (Matrix.dftMatrix p)ᴴ k l =
      (Real.sqrt p : ℂ)⁻¹ * (star (dftOmega p)) ^ ((k : ℕ) * (l : ℕ)) := by
  rw [Matrix.conjTranspose_apply, dftMatrix_apply_eq_dftOmega, RCLike.star_def, map_mul,
    map_inv₀, Complex.conj_ofReal, ← RCLike.star_def, star_pow, mul_comm (k : ℕ) (l : ℕ)]

private lemma dftMatrix_conjTranspose_mul_self_eq_one (p : ℕ) [NeZero p] :
    (Matrix.dftMatrix p)ᴴ * Matrix.dftMatrix p = 1 := by
  have h := Matrix.posDFTMatrix_mul_conjTranspose_self p
  rwa [Matrix.posDFTMatrix_def, Matrix.conjTranspose_conjTranspose] at h

private lemma dftMatrix_mul_conjTranspose_eq_one (p : ℕ) [NeZero p] :
    Matrix.dftMatrix p * (Matrix.dftMatrix p)ᴴ = 1 := by
  have h := Matrix.posDFTMatrix_conjTranspose_mul_self p
  rwa [Matrix.posDFTMatrix_def, Matrix.conjTranspose_conjTranspose] at h

private lemma dftMatrix_kronecker_conjTranspose_mul_self {p m : ℕ} [NeZero p] :
    ((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
      (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
  rw [← Matrix.mul_kronecker_mul, dftMatrix_conjTranspose_mul_self_eq_one p, Matrix.one_mul,
    Matrix.one_kronecker_one]

private lemma dftMatrix_kronecker_mul_conjTranspose_self {p m : ℕ} [NeZero p] :
    (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
      ((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
  rw [← Matrix.mul_kronecker_mul, dftMatrix_mul_conjTranspose_eq_one p, Matrix.one_mul,
    Matrix.one_kronecker_one]

private lemma sum_k_dftOmega_mul_star_dftOmega {p : ℕ} [NeZero p] (l₁ l₂ : Fin p) :
    (∑ k : Fin p, dftOmega p ^ ((k : ℕ) * (l₁ : ℕ)) *
        (star (dftOmega p)) ^ ((k : ℕ) * (l₂ : ℕ))) =
      if l₁ = l₂ then (p : ℂ) else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hsqrt_sq : ((Real.sqrt p : ℂ)⁻¹) * ((Real.sqrt p : ℂ)⁻¹) = (p : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p),
      Complex.ofReal_natCast]
  have h1 : (Matrix.dftMatrix p * (Matrix.dftMatrix p)ᴴ) l₁ l₂ = if l₁ = l₂ then 1 else 0 := by
    rw [dftMatrix_mul_conjTranspose_eq_one p, Matrix.one_apply]
  have h2 : (Matrix.dftMatrix p * (Matrix.dftMatrix p)ᴴ) l₁ l₂ =
      (p : ℂ)⁻¹ * ∑ k : Fin p, dftOmega p ^ ((k : ℕ) * (l₁ : ℕ)) *
        (star (dftOmega p)) ^ ((k : ℕ) * (l₂ : ℕ)) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dftMatrix_apply_eq_dftOmega, conjTranspose_dftMatrix_apply_eq_dftOmega]
    calc
      (Real.sqrt p : ℂ)⁻¹ * dftOmega p ^ ((k : ℕ) * (l₁ : ℕ)) *
          ((Real.sqrt p : ℂ)⁻¹ * (star (dftOmega p)) ^ ((k : ℕ) * (l₂ : ℕ))) =
          ((Real.sqrt p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹) *
            (dftOmega p ^ ((k : ℕ) * (l₁ : ℕ)) *
              (star (dftOmega p)) ^ ((k : ℕ) * (l₂ : ℕ))) := by ring
      _ = (p : ℂ)⁻¹ * (dftOmega p ^ ((k : ℕ) * (l₁ : ℕ)) *
            (star (dftOmega p)) ^ ((k : ℕ) * (l₂ : ℕ))) := by rw [hsqrt_sq]
  rw [h2] at h1
  have hmul := congrArg ((p : ℂ) * ·) h1
  rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul] at hmul
  simpa [mul_ite, mul_one, mul_zero] using hmul

theorem sum_star_dftOmega_pow {p : ℕ} (k : Fin p) :
    (∑ l : Fin p, (star (dftOmega p)) ^ ((k : ℕ) * (l : ℕ))) =
      if (k : ℕ) = 0 then (p : ℂ) else 0 := by
  have : NeZero p := ⟨k.pos.ne'⟩
  have h := sum_k_dftOmega_mul_star_dftOmega (0 : Fin p) k
  have h0 : (0 : Fin p) = k ↔ (k : ℕ) = 0 :=
    ⟨fun hk ↦ by simp [← hk], fun hk ↦ Fin.ext hk.symm⟩
  simp only [Fin.val_zero, mul_zero, pow_zero, one_mul, h0] at h
  simpa only [mul_comm (k : ℕ)] using h

/-- The `k`-th complex DFT frontal slice of `A : Tensor3 m n p`. -/
noncomputable def dftSlice {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    Matrix (Fin m) (Fin n) ℂ :=
  ∑ l : Fin p, (dftOmega p ^ ((k : ℕ) * (l : ℕ))) • (frontalSlice A l).map Complex.ofReal

theorem dftSlice_def {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    dftSlice A k =
      ∑ l : Fin p, (dftOmega p ^ ((k : ℕ) * (l : ℕ))) • (frontalSlice A l).map Complex.ofReal :=
  rfl

@[simp, grind =]
theorem dftSlice_apply {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) (i : Fin m) (j : Fin n) :
    dftSlice A k i j = ∑ l : Fin p, dftOmega p ^ ((k : ℕ) * (l : ℕ)) * (A i j l : ℂ) := by
  simp [dftSlice_def, Matrix.sum_apply, Matrix.smul_apply]

/-- Block-diagonal DFT matrix `Δ(A)` assembled from the frontal DFT slices `dftSlice A`. -/
noncomputable def dftBlockDiag {m n p : ℕ} (A : Tensor3 m n p) :
    Matrix (Fin p × Fin m) (Fin p × Fin n) ℂ :=
  Matrix.blockDiagRect (dftSlice A)

theorem dftBlockDiag_def {m n p : ℕ} (A : Tensor3 m n p) :
    dftBlockDiag A = Matrix.blockDiagRect (dftSlice A) := rfl

@[simp, grind =]
theorem dftBlockDiag_apply {m n p : ℕ} (A : Tensor3 m n p)
    (k l : Fin p) (i : Fin m) (j : Fin n) :
    dftBlockDiag A (k, i) (l, j) = if k = l then dftSlice A k i j else 0 := rfl

private lemma map_star_mul {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_mul {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_star_one {α : Type*} [DecidableEq α] :
    (1 : Matrix α α ℂ).map (starRingEnd ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma map_ofReal_one {α : Type*} [DecidableEq α] :
    (1 : Matrix α α ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma map_star_kronecker {l₁ m₁ n₁ p₁ : Type*}
    (A : Matrix l₁ m₁ ℂ) (B : Matrix n₁ p₁ ℂ) :
    (A ⊗ₖ B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) ⊗ₖ B.map (starRingEnd ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

private lemma conjTranspose_map_star {α β : Type*} (M : Matrix α β ℂ) :
    Mᴴ.map (starRingEnd ℂ) = (M.map (starRingEnd ℂ))ᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply]

private lemma posDFTMatrix_map_star (p : ℕ) :
    (Matrix.posDFTMatrix p).map (starRingEnd ℂ) = Matrix.dftMatrix p := by
  ext i j
  simp only [Matrix.map_apply, Matrix.posDFTMatrix_apply, Matrix.dftMatrix_apply, map_mul,
    map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2; simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]

/-- Block-diagonalization of `bcirc(A)` under the Kronecker DFT (`(F_p ⊗ I_m) bcirc(A)
(F_p^* ⊗ I_n) = Δ(A)`). -/
theorem dftMatrix_kronecker_mul_bcirc_mul_conjTranspose {m n p : ℕ} (A : Tensor3 m n p) :
    (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        (bcirc A).map Complex.ofReal *
        ((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      dftBlockDiag A := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · ext ⟨k, _⟩; exact k.elim0
  · have : NeZero p := ⟨hp.ne'⟩
    let B : Fin p → Matrix (Fin m) (Fin n) ℂ := fun l ↦ (frontalSlice A l).map Complex.ofReal
    have hconj := congrArg (fun M ↦ M.map (starRingEnd ℂ))
      (Matrix.posDFTMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose B)
    rw [map_star_mul, map_star_mul, map_star_kronecker, map_star_kronecker,
      map_star_one, map_star_one, posDFTMatrix_map_star, conjTranspose_map_star,
      posDFTMatrix_map_star] at hconj
    have hB : (Matrix.blockCirculant B).map (starRingEnd ℂ) = (bcirc A).map Complex.ofReal := by
      ext ⟨r, i⟩ ⟨s, j⟩; simp [B, bcirc_apply]
    have hdiag : (Matrix.blockDiagRect (Matrix.blockCirculantFreq B)).map (starRingEnd ℂ) =
        dftBlockDiag A := by
      rw [Matrix.blockDiagRect_map _ (map_zero _), dftBlockDiag_def]
      congr 1; funext k; ext i j
      simp only [Matrix.map_apply, Matrix.blockCirculantFreq_apply, map_sum, map_mul,
        dftSlice_apply, B, frontalSlice_apply, Complex.conj_ofReal, ← Complex.exp_conj]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hexp : starRingEnd ℂ (2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (p : ℂ)) =
          -2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (p : ℂ) := by
        simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      rw [hexp, ← dftOmega_pow_eq_exp p k l]
    rwa [hB, hdiag] at hconj

/-- Inverted Kronecker DFT factorization of `bcirc(A)`. -/
theorem bcirc_ofReal_eq_conjTranspose_dftMatrix_mul_dftBlockDiag {m n p : ℕ}
    (A : Tensor3 m n p) :
    (bcirc A).map Complex.ofReal =
      ((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        dftBlockDiag A *
        (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · ext ⟨k, _⟩; exact k.elim0
  · have : NeZero p := ⟨hp.ne'⟩
    rw [← dftMatrix_kronecker_mul_bcirc_mul_conjTranspose A]
    simp only [Matrix.mul_assoc]
    rw [dftMatrix_kronecker_conjTranspose_mul_self, Matrix.mul_one,
      ← Matrix.mul_assoc, dftMatrix_kronecker_conjTranspose_mul_self, Matrix.one_mul]

private lemma star_dftOmega_pow_sub_mul_dftOmega_pow {p : ℕ} (r s l : Fin p) :
    (star (dftOmega p)) ^ ((r : ℕ) * (l : ℕ)) * dftOmega p ^ ((s : ℕ) * (l : ℕ)) =
      (star (dftOmega p)) ^ (((r - s : Fin p) : ℕ) * (l : ℕ)) := by
  have hsum : ((r - s : Fin p) : ℕ) + (s : ℕ) = (r : ℕ) ∨
      ((r - s : Fin p) : ℕ) + (s : ℕ) = (r : ℕ) + p := by
    rw [Fin.val_sub]
    by_cases hrs : (s : ℕ) ≤ r
    · left
      rw [show p - (s : ℕ) + (r : ℕ) = ((r : ℕ) - s) + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · right; rw [Nat.mod_eq_of_lt (by have := s.isLt; have := r.isLt; omega)]; omega
  have hstar_pow : (star (dftOmega p)) ^ (p * (l : ℕ)) = 1 := by
    rw [pow_mul, ← star_pow, dftOmega_pow_self p, star_one, one_pow]
  have hsplit : (star (dftOmega p)) ^ ((r : ℕ) * (l : ℕ)) =
      (star (dftOmega p)) ^ (((r - s : Fin p) : ℕ) * (l : ℕ)) *
        (star (dftOmega p)) ^ ((s : ℕ) * (l : ℕ)) := by
    rw [← pow_add, ← add_mul]
    rcases hsum with h | h
    · rw [h]
    · rw [h, add_mul, pow_add, hstar_pow, mul_one]
  rw [hsplit, mul_assoc, ← mul_pow, star_dftOmega_mul_dftOmega p, one_pow, mul_one]

private lemma invDft_blockDiag_apply {m n p : ℕ}
    (B : Fin p → Matrix (Fin m) (Fin n) ℂ) (r s : Fin p) (i : Fin m) (j : Fin n) :
    (((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        Matrix.blockDiagRect B *
        (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) (r, i) (s, j) =
      (1 / (p : ℂ)) *
        ∑ l : Fin p, (star (dftOmega p)) ^ (((r - s : Fin p) : ℕ) * (l : ℕ)) * B l i j := by
  have : NeZero p := ⟨r.pos.ne'⟩
  have hsqrt_sq : ((Real.sqrt p : ℂ)⁻¹) * ((Real.sqrt p : ℂ)⁻¹) = 1 / (p : ℂ) := by
    rw [one_div, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p),
      Complex.ofReal_natCast]
  rw [Matrix.mul_kronecker_one_apply]
  simp only [Matrix.kronecker_one_mul_apply, Matrix.blockDiagRect_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [conjTranspose_dftMatrix_apply_eq_dftOmega, dftMatrix_apply_eq_dftOmega]
  calc
    (Real.sqrt p : ℂ)⁻¹ * (star (dftOmega p)) ^ ((r : ℕ) * (l : ℕ)) * B l i j *
        ((Real.sqrt p : ℂ)⁻¹ * dftOmega p ^ ((s : ℕ) * (l : ℕ))) =
        ((Real.sqrt p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹) *
          ((star (dftOmega p)) ^ ((r : ℕ) * (l : ℕ)) * dftOmega p ^ ((s : ℕ) * (l : ℕ))) *
          B l i j := by ring
    _ = (1 / (p : ℂ)) *
          ((star (dftOmega p)) ^ (((r - s : Fin p) : ℕ) * (l : ℕ)) * B l i j) := by
      rw [hsqrt_sq, star_dftOmega_pow_sub_mul_dftOmega_pow, mul_assoc]

/-- Inverse DFT entry recovery formula for a real third-order tensor. -/
theorem ofReal_apply_eq_inv_dftSlice {m n p : ℕ} (A : Tensor3 m n p)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    (A i j k : ℂ) =
      (1 / (p : ℂ)) *
        ∑ l : Fin p, (star (dftOmega p)) ^ ((k : ℕ) * (l : ℕ)) * dftSlice A l i j := by
  have : NeZero p := ⟨k.pos.ne'⟩
  have h := congrFun (congrFun (bcirc_ofReal_eq_conjTranspose_dftMatrix_mul_dftBlockDiag A)
    (k, i)) (0, j)
  have hlhs : ((bcirc A).map Complex.ofReal) (k, i) (0, j) = (A i j k : ℂ) := by
    simp [bcirc_apply]
  have hrhs := invDft_blockDiag_apply (dftSlice A) k 0 i j
  rw [sub_zero] at hrhs; rw [hlhs] at h; exact h.trans hrhs

/-- Two third-order tensors agree if and only if all of their complex DFT slices agree. -/
theorem ext_dftSlice {m n p : ℕ} {A B : Tensor3 m n p}
    (h : ∀ k : Fin p, dftSlice A k = dftSlice B k) : A = B := by
  ext i j k
  apply Complex.ofReal_injective
  rw [ofReal_apply_eq_inv_dftSlice A, ofReal_apply_eq_inv_dftSlice B]
  simp_rw [h]

@[simp]
theorem dftSlice_zero {m n p : ℕ} (k : Fin p) : dftSlice (0 : Tensor3 m n p) k = 0 := by
  ext i j; simp

theorem dftSlice_add {m n p : ℕ} (A B : Tensor3 m n p) (k : Fin p) :
    dftSlice (A + B) k = dftSlice A k + dftSlice B k := by
  ext i j; simp [mul_add, Finset.sum_add_distrib]

theorem dftSlice_sub {m n p : ℕ} (A B : Tensor3 m n p) (k : Fin p) :
    dftSlice (A - B) k = dftSlice A k - dftSlice B k := by
  ext i j; simp [mul_sub, Finset.sum_sub_distrib]

theorem dftSlice_neg {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    dftSlice (-A) k = -dftSlice A k := by
  ext i j; simp [← Finset.sum_neg_distrib]

theorem dftSlice_smul {m n p : ℕ} (c : ℝ) (A : Tensor3 m n p) (k : Fin p) :
    dftSlice (c • A) k = (c : ℂ) • dftSlice A k := by
  ext i j
  simp only [dftSlice_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Matrix.smul_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

theorem dftSlice_tProd {m s n p : ℕ} (A : Tensor3 m s p) (B : Tensor3 s n p) (k : Fin p) :
    dftSlice (tProd A B) k = dftSlice A k * dftSlice B k := by
  have : NeZero p := ⟨k.pos.ne'⟩
  have hblock : dftBlockDiag (tProd A B) = dftBlockDiag A * dftBlockDiag B := by
    calc
      dftBlockDiag (tProd A B) =
          (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
            ((bcirc A).map Complex.ofReal * (bcirc B).map Complex.ofReal) *
            ((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        rw [← dftMatrix_kronecker_mul_bcirc_mul_conjTranspose, bcirc_tProd, map_ofReal_mul]
      _ = (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
            (bcirc A).map Complex.ofReal *
            (((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)) *
              (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ))) *
            (bcirc B).map Complex.ofReal *
            ((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        rw [dftMatrix_kronecker_conjTranspose_mul_self, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = dftBlockDiag A * dftBlockDiag B := by
        rw [← dftMatrix_kronecker_mul_bcirc_mul_conjTranspose A,
          ← dftMatrix_kronecker_mul_bcirc_mul_conjTranspose B]
        simp only [Matrix.mul_assoc]
  ext i j
  simpa [dftBlockDiag_def, Matrix.blockDiagRect_mul] using
    congrFun (congrFun hblock (k, i)) (k, j)

theorem dftSlice_idTensor (n p : ℕ) (k : Fin p) :
    dftSlice (idTensor n p) k = 1 := by
  have : NeZero p := ⟨k.pos.ne'⟩
  ext i j
  rw [dftSlice_apply, Finset.sum_eq_single 0]
  · by_cases hij : i = j <;> simp [idTensor_apply, Matrix.one_apply, hij]
  · intro l _ hl
    have hl0 : (l : ℕ) ≠ 0 := fun h ↦ hl (Fin.ext h)
    simp [idTensor_apply, hl0]
  · intro hm; exact absurd (Finset.mem_univ 0) hm

theorem dftSlice_tensorTranspose {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    dftSlice (tensorTranspose A) k = (dftSlice A k)ᴴ := by
  have : NeZero p := ⟨k.pos.ne'⟩
  have hblock : dftBlockDiag (tensorTranspose A) = (dftBlockDiag A)ᴴ := by
    calc
      dftBlockDiag (tensorTranspose A) =
          (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
            ((bcirc A).map Complex.ofReal)ᴴ *
            ((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
        rw [← dftMatrix_kronecker_mul_bcirc_mul_conjTranspose, bcirc_tensorTranspose]
        congr 2; ext ⟨r, j⟩ ⟨s, i⟩; simp [Matrix.conjTranspose_apply]
      _ = ((Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
              (bcirc A).map Complex.ofReal *
              ((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (dftBlockDiag A)ᴴ := by rw [dftMatrix_kronecker_mul_bcirc_mul_conjTranspose]
  ext j i
  simpa [dftBlockDiag_def, Matrix.blockDiagRect_conjTranspose] using
    congrFun (congrFun hblock (k, j)) (k, i)

theorem dftSlice_mem_unitaryGroup_of_isOrthogonalTensor {n p : ℕ} {Q : Tensor3 n n p}
    (hQ : IsOrthogonalTensor Q) (k : Fin p) :
    dftSlice Q k ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← dftSlice_tensorTranspose,
    ← dftSlice_tProd, hQ.2, dftSlice_idTensor]

private lemma dftOmega_pow_neg_fin {p : ℕ} [NeZero p] (k l : Fin p) :
    dftOmega p ^ (((-k : Fin p) : ℕ) * (l : ℕ)) =
      (star (dftOmega p)) ^ ((k : ℕ) * (l : ℕ)) := by
  by_cases hk : (k : ℕ) = 0
  · obtain rfl : k = 0 := Fin.ext hk; simp
  · have hsum : ((-k : Fin p) : ℕ) + (k : ℕ) = p := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)]; omega
    have hpow : dftOmega p ^ (p * (l : ℕ)) = 1 := by
      rw [pow_mul, dftOmega_pow_self p, one_pow]
    have hmul : dftOmega p ^ (((-k : Fin p) : ℕ) * (l : ℕ)) * dftOmega p ^ ((k : ℕ) * (l : ℕ)) =
        (star (dftOmega p)) ^ ((k : ℕ) * (l : ℕ)) * dftOmega p ^ ((k : ℕ) * (l : ℕ)) := by
      rw [← pow_add, ← add_mul, hsum, hpow, ← mul_pow, star_dftOmega_mul_dftOmega p, one_pow]
    exact mul_right_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) hmul

theorem dftSlice_neg_eq_map_star {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    dftSlice A (-k) = (dftSlice A k).map (starRingEnd ℂ) := by
  have : NeZero p := ⟨k.pos.ne'⟩
  ext i j
  simp only [dftSlice_apply, Matrix.map_apply, map_sum, map_mul, map_pow, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← RCLike.star_def, dftOmega_pow_neg_fin k l]

end DFTSlices

/-! ### 2. Conjugate-Symmetric Inverse Kronecker DFT Helper -/

section InvDFTEngine

private noncomputable def invDftMatrix {m n p : ℕ}
    (B : Fin p → Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin p × Fin m) (Fin p × Fin n) ℂ :=
  ((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
    Matrix.blockDiagRect B *
    (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))

private lemma star_dftOmega_pow_neg_fin {p : ℕ} [NeZero p] (d l : Fin p) :
    (star (dftOmega p)) ^ ((d : ℕ) * ((-l : Fin p) : ℕ)) =
      dftOmega p ^ ((d : ℕ) * (l : ℕ)) := by
  have h := congrArg star (dftOmega_pow_neg_fin l d)
  simpa only [star_pow, star_star, mul_comm (d : ℕ)] using h

private lemma star_invDftMatrix_apply {m n p : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℂ}
    (hB : ∀ k : Fin p, B (-k) = (B k).map (starRingEnd ℂ))
    (r s : Fin p) (i : Fin m) (j : Fin n) :
    starRingEnd ℂ (invDftMatrix B (r, i) (s, j)) = invDftMatrix B (r, i) (s, j) := by
  have : NeZero p := ⟨r.pos.ne'⟩
  rw [invDftMatrix, invDft_blockDiag_apply, map_mul,
    show starRingEnd ℂ (1 / (p : ℂ)) = 1 / (p : ℂ) by simp, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (Fin p)) _ _ fun l ↦ ?_
  simp only [Equiv.neg_apply, map_mul, map_pow, ← RCLike.star_def, star_star]
  rw [star_dftOmega_pow_neg_fin (r - s) l, hB l, Matrix.map_apply, RCLike.star_def]

private lemma invDftMatrix_map_re_ofReal {m n p : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℂ}
    (hB : ∀ k : Fin p, B (-k) = (B k).map (starRingEnd ℂ)) :
    ((invDftMatrix B).map Complex.re).map Complex.ofReal = invDftMatrix B := by
  ext ⟨r, i⟩ ⟨s, j⟩
  have him : (invDftMatrix B (r, i) (s, j)).im = 0 :=
    Complex.conj_eq_iff_im.mp (star_invDftMatrix_apply hB r s i j)
  simp [Complex.ext_iff, him]

private lemma isBlockCirculant_invDftMatrix_map_re {m n p : ℕ}
    (B : Fin p → Matrix (Fin m) (Fin n) ℂ) :
    Matrix.IsBlockCirculant ((invDftMatrix B).map Complex.re) := by
  rw [Matrix.isBlockCirculant_iff]
  intro r s k i j
  have : NeZero p := ⟨r.pos.ne'⟩
  simp only [Matrix.map_apply, invDftMatrix, invDft_blockDiag_apply, add_sub_add_right_eq_sub]

private lemma bcirc_invDft_ofReal {m n p : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℂ}
    (hB : ∀ k : Fin p, B (-k) = (B k).map (starRingEnd ℂ)) :
    (bcirc (bcircInv ((invDftMatrix B).map Complex.re))).map Complex.ofReal = invDftMatrix B := by
  rw [bcirc_bcircInv (isBlockCirculant_invDftMatrix_map_re B), invDftMatrix_map_re_ofReal hB]

private lemma dftSlice_bcircInv_invDftMatrix {m n p : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℂ}
    (hB : ∀ k : Fin p, B (-k) = (B k).map (starRingEnd ℂ)) (k : Fin p) :
    dftSlice (bcircInv ((invDftMatrix B).map Complex.re)) k = B k := by
  have : NeZero p := ⟨k.pos.ne'⟩
  have hblock : dftBlockDiag (bcircInv ((invDftMatrix B).map Complex.re)) =
      Matrix.blockDiagRect B := by
    rw [← dftMatrix_kronecker_mul_bcirc_mul_conjTranspose, bcirc_invDft_ofReal hB, invDftMatrix]
    simp only [Matrix.mul_assoc]
    rw [dftMatrix_kronecker_mul_conjTranspose_self, Matrix.mul_one,
      ← Matrix.mul_assoc, dftMatrix_kronecker_mul_conjTranspose_self, Matrix.one_mul]
  ext i j
  simpa using congrFun (congrFun hblock (k, i)) (k, j)

end InvDFTEngine

/-! ### 3. Singular-Value Slices and the Kilmer–Martin Mapping -/

section KilmerMartinMap

/-- Rectangular diagonal matrix of singular values of the `k`-th DFT slice of `A`. -/
noncomputable def svdDiagSlice {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.rectDiagMatrix
    (fun i : Fin (min m n) ↦ ((Matrix.toEuclideanLin (dftSlice A k)).singularValues i : ℂ))

theorem svdDiagSlice_def {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    svdDiagSlice A k = Matrix.rectDiagMatrix (fun i : Fin (min m n) ↦
      ((Matrix.toEuclideanLin (dftSlice A k)).singularValues i : ℂ)) := rfl

@[simp, grind =]
theorem svdDiagSlice_apply {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p)
    (i : Fin m) (j : Fin n) :
    svdDiagSlice A k i j =
      if (i : ℕ) = (j : ℕ) then
        ((Matrix.toEuclideanLin (dftSlice A k)).singularValues (i : ℕ) : ℂ)
      else 0 := by
  simp [svdDiagSlice_def, Matrix.rectDiagMatrix_apply]

/-- Block-diagonal matrix `Σ(A)` of ordered singular values across all DFT slices. -/
noncomputable def svdBlockDiag {m n p : ℕ} (A : Tensor3 m n p) :
    Matrix (Fin p × Fin m) (Fin p × Fin n) ℂ :=
  Matrix.blockDiagRect (svdDiagSlice A)

theorem svdBlockDiag_def {m n p : ℕ} (A : Tensor3 m n p) :
    svdBlockDiag A = Matrix.blockDiagRect (svdDiagSlice A) := rfl

@[simp, grind =]
theorem svdBlockDiag_apply {m n p : ℕ} (A : Tensor3 m n p)
    (k l : Fin p) (i : Fin m) (j : Fin n) :
    svdBlockDiag A (k, i) (l, j) = if k = l then svdDiagSlice A k i j else 0 := rfl

private lemma map_star_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    U.map (starRingEnd ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← conjTranspose_map_star,
    ← map_star_mul, show Uᴴ * U = 1 from Matrix.mem_unitaryGroup_iff'.mp hU, map_star_one]

private lemma map_ofReal_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) :
    U.map Complex.ofReal ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hUT : (U.map Complex.ofReal)ᴴ = Uᵀ.map Complex.ofReal := by
    ext i j; simp [Matrix.conjTranspose_apply]
  rw [hUT, ← map_ofReal_mul,
    show Uᵀ * U = 1 from by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU,
    map_ofReal_one]

/-- Entrywise complex conjugation preserves the singular values of a complex matrix. -/
theorem singularValues_toEuclideanLin_map_conj {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    (Matrix.toEuclideanLin (M.map (starRingEnd ℂ))).singularValues =
      (Matrix.toEuclideanLin M).singularValues := by
  obtain ⟨U, V, σ, hSVD, hσ⟩ := Matrix.exists_unitary_full_svd M
  obtain ⟨hσ0, hanti, hM⟩ := (Matrix.isUnitaryFullSVD_def M U σ V).mp hSVD
  let U' : Matrix.unitaryGroup (Fin m) ℂ :=
    ⟨(U : Matrix (Fin m) (Fin m) ℂ).map (starRingEnd ℂ), map_star_mem_unitaryGroup U.2⟩
  let V' : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨(V : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ), map_star_mem_unitaryGroup V.2⟩
  have hS : (Matrix.rectDiagMatrix fun i : Fin (min m n) ↦ (σ i : ℂ)).map (starRingEnd ℂ) =
      Matrix.rectDiagMatrix fun i ↦ (σ i : ℂ) := by
    ext i j; simp only [Matrix.map_apply, Matrix.rectDiagMatrix_apply]; split_ifs <;> simp
  have hSVD' : Matrix.IsUnitaryFullSVD (M.map (starRingEnd ℂ)) U' σ V' := by
    refine (Matrix.isUnitaryFullSVD_def _ U' σ V').mpr ⟨hσ0, hanti, ?_⟩
    calc
      M.map (starRingEnd ℂ) =
          ((U : Matrix (Fin m) (Fin m) ℂ) * Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)) *
            (V : Matrix (Fin n) (Fin n) ℂ)ᴴ).map (starRingEnd ℂ) :=
        congrArg (fun X : Matrix (Fin m) (Fin n) ℂ ↦ X.map (starRingEnd ℂ)) hM
      _ = (U' : Matrix (Fin m) (Fin m) ℂ) * Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)) *
            (V' : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        rw [map_star_mul, map_star_mul, hS, conjTranspose_map_star]
  ext k
  rcases lt_or_ge k (min m n) with hk | hk
  · exact (Matrix.singularValues_eq_of_isUnitaryFullSVD hSVD' ⟨k, hk⟩).symm.trans (hσ ⟨k, hk⟩)
  · rcases min_le_iff.mp hk with hm | hn
    · have hm' : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) ≤ k := by
        simpa [finrank_euclideanSpace_fin] using hm
      rw [LinearMap.singularValues_of_finrank_le_right _ hm',
        LinearMap.singularValues_of_finrank_le_right _ hm']
    · have hn' : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) ≤ k := by
        simpa [finrank_euclideanSpace_fin] using hn
      rw [LinearMap.singularValues_of_finrank_le _ hn',
        LinearMap.singularValues_of_finrank_le _ hn']

theorem svdDiagSlice_neg {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    svdDiagSlice A (-k) = svdDiagSlice A k := by
  ext i j
  simp only [svdDiagSlice_apply]
  split_ifs with h
  · rw [dftSlice_neg_eq_map_star, singularValues_toEuclideanLin_map_conj]
  · rfl

private lemma svdDiagSlice_map_star {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    (svdDiagSlice A k).map (starRingEnd ℂ) = svdDiagSlice A k := by
  ext i j; simp only [Matrix.map_apply, svdDiagSlice_apply]; split_ifs <;> simp

private lemma svdDiagSlice_neg_eq_map_star {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    svdDiagSlice A (-k) = (svdDiagSlice A k).map (starRingEnd ℂ) := by
  rw [svdDiagSlice_neg, svdDiagSlice_map_star]

/-- The Kilmer–Martin mapping `S(A)`, obtained by DFT, slicewise singular-value diagonalization,
and inverse DFT. -/
noncomputable def kilmerMartinMap {m n p : ℕ} (A : Tensor3 m n p) : Tensor3 m n p :=
  bcircInv ((((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
    svdBlockDiag A *
    (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))).map Complex.re)

theorem kilmerMartinMap_def {m n p : ℕ} (A : Tensor3 m n p) :
    kilmerMartinMap A = bcircInv ((((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
      svdBlockDiag A *
      (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))).map Complex.re) := rfl

/-- Complexified block-circulant matrix of `S(A)` equals `(F_p^* ⊗ I_m) Σ(A) (F_p ⊗ I_n)`. -/
theorem bcirc_kilmerMartinMap_ofReal {m n p : ℕ} (A : Tensor3 m n p) :
    (bcirc (kilmerMartinMap A)).map Complex.ofReal =
      ((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        svdBlockDiag A *
        (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) :=
  bcirc_invDft_ofReal (svdDiagSlice_neg_eq_map_star A)

theorem dftSlice_kilmerMartinMap {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    dftSlice (kilmerMartinMap A) k = svdDiagSlice A k :=
  dftSlice_bcircInv_invDftMatrix (svdDiagSlice_neg_eq_map_star A) k

/-- The Kilmer–Martin mapping `kilmerMartinMap A` is always f-diagonal. -/
theorem isFDiagonal_kilmerMartinMap {m n p : ℕ} (A : Tensor3 m n p) :
    IsFDiagonal (kilmerMartinMap A) := by
  intro i j k hij
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, ofReal_apply_eq_inv_dftSlice]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ ↦ ?_)
  rw [dftSlice_kilmerMartinMap, svdDiagSlice_apply, ite_eq_right hij, mul_zero]

/-- Complex entry formula for diagonal entries of `S(A)`. -/
theorem ofReal_diagEntry_kilmerMartinMap {m n p : ℕ} (A : Tensor3 m n p)
    (i : Fin (min m n)) (k : Fin p) :
    (diagEntry (kilmerMartinMap A) i k : ℂ) =
      (1 / (p : ℂ)) * ∑ l : Fin p, (star (dftOmega p)) ^ ((k : ℕ) * (l : ℕ)) *
        svdDiagSlice A l (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) := by
  rw [diagEntry_apply, ofReal_apply_eq_inv_dftSlice]
  simp_rw [dftSlice_kilmerMartinMap]

/-- Real entry formula for diagonal entries of `S(A)`. -/
theorem diagEntry_kilmerMartinMap {m n p : ℕ} (A : Tensor3 m n p)
    (i : Fin (min m n)) (k : Fin p) :
    diagEntry (kilmerMartinMap A) i k =
      (1 / (p : ℝ)) * ∑ l : Fin p, ((star (dftOmega p)) ^ ((k : ℕ) * (l : ℕ))).re *
        (Matrix.toEuclideanLin (dftSlice A l)).singularValues i := by
  have h := congrArg Complex.re (ofReal_diagEntry_kilmerMartinMap A i k)
  rw [Complex.ofReal_re] at h
  rw [h, show (1 / (p : ℂ)) = ((1 / (p : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  congr 1; rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [svdDiagSlice_apply, Complex.mul_re]

/-- The `(0, 0, 0)` entry of `kilmerMartinMap A` equals the arithmetic average of the largest
singular values of the DFT slices of `A`. -/
theorem kilmerMartinMap_zero_zero_zero {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p]
    (A : Tensor3 m n p) :
    kilmerMartinMap A 0 0 0 =
      (1 / (p : ℝ)) * ∑ l : Fin p, (Matrix.toEuclideanLin (dftSlice A l)).singularValues 0 := by
  have : NeZero (min m n) := ⟨Nat.ne_of_gt (lt_min (NeZero.pos m) (NeZero.pos n))⟩
  have h := diagEntry_kilmerMartinMap A 0 0
  have hd : diagEntry (kilmerMartinMap A) (0 : Fin (min m n)) (0 : Fin p) =
      kilmerMartinMap A 0 0 0 := rfl
  rw [hd] at h; simpa using h

theorem kilmerMartinMap_zero_zero_zero_nonneg {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p]
    (A : Tensor3 m n p) : 0 ≤ kilmerMartinMap A 0 0 0 := by
  rw [kilmerMartinMap_zero_zero_zero]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun l _ ↦ LinearMap.singularValues_nonneg _ _)

/-- Every entry of `kilmerMartinMap A` is bounded in absolute value by its `(0, 0, 0)` entry. -/
theorem abs_kilmerMartinMap_le_zero_zero_zero {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p]
    (A : Tensor3 m n p) (i : Fin m) (j : Fin n) (k : Fin p) :
    |kilmerMartinMap A i j k| ≤ kilmerMartinMap A 0 0 0 := by
  by_cases hij : (i : ℕ) = (j : ℕ)
  · let r : Fin (min m n) := ⟨i, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩
    have hdiag : kilmerMartinMap A i j k = diagEntry (kilmerMartinMap A) r k := by
      rw [diagEntry_apply, show Fin.castLE (min_le_left m n) r = i from Fin.ext rfl,
        show Fin.castLE (min_le_right m n) r = j from Fin.ext hij]
    rw [hdiag, kilmerMartinMap_zero_zero_zero,
      show |diagEntry (kilmerMartinMap A) r k| = ‖(diagEntry (kilmerMartinMap A) r k : ℂ)‖ by
        rw [Complex.norm_real, Real.norm_eq_abs],
      ofReal_diagEntry_kilmerMartinMap, norm_mul, show ‖(1 / (p : ℂ))‖ = 1 / (p : ℝ) by simp]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
      (by positivity)
    simp only [svdDiagSlice_apply, Fin.val_castLE, ↓reduceIte, norm_mul, norm_pow, norm_star,
      norm_dftOmega p, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (LinearMap.singularValues_nonneg _ _)]
    exact LinearMap.singularValues_antitone _ (Nat.zero_le r)
  · rw [isFDiagonal_kilmerMartinMap A i j k hij, abs_zero]
    exact kilmerMartinMap_zero_zero_zero_nonneg A

@[simp]
theorem kilmerMartinMap_zero (m n p : ℕ) : kilmerMartinMap (0 : Tensor3 m n p) = 0 := by
  refine ext_dftSlice fun k ↦ ?_
  rw [dftSlice_kilmerMartinMap, dftSlice_zero]; ext i j; simp [svdDiagSlice_apply]

private lemma trace_conjTranspose_mul_eq_sum_norm_sq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) :
    (Mᴴ * M).trace = ∑ a : α, ∑ b : β, ((‖M a b‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul]
  norm_cast

private lemma trace_conjTranspose_mul_unitary_both {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {U : Matrix α α ℂ} {V : Matrix β β ℂ} (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1)
    (M : Matrix α β ℂ) :
    ((U * M * V)ᴴ * (U * M * V)).trace = (Mᴴ * M).trace := by
  calc
    ((U * M * V)ᴴ * (U * M * V)).trace =
        ((Vᴴ * (Mᴴ * (Uᴴ * U) * M)) * V).trace := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (Vᴴ * (Mᴴ * M) * V).trace := by rw [hU, Matrix.mul_one]
    _ = (V * Vᴴ * (Mᴴ * M)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (Mᴴ * M).trace := by rw [hV, Matrix.one_mul]

private lemma trace_conjTranspose_mul_blockDiagRect {p m n : ℕ}
    (B : Fin p → Matrix (Fin m) (Fin n) ℂ) :
    ((Matrix.blockDiagRect B)ᴴ * Matrix.blockDiagRect B).trace =
      ∑ k : Fin p, ((B k)ᴴ * B k).trace := by
  rw [Matrix.blockDiagRect_conjTranspose, Matrix.blockDiagRect_mul, Matrix.trace,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.diag_apply, Matrix.blockDiagRect_apply]

/-- Squared Frobenius norm is preserved by the Kilmer–Martin mapping. -/
theorem frobNormSq_kilmerMartinMap {m n p : ℕ} (A : Tensor3 m n p) :
    frobNormSq (kilmerMartinMap A) = frobNormSq A := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [frobNormSq_def]
  · have : NeZero p := ⟨hp.ne'⟩
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hU : (((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ *
        ((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))) = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose, dftMatrix_kronecker_mul_conjTranspose_self]
    have hV : ((Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ) = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        dftMatrix_kronecker_mul_conjTranspose_self]
    have htr_bcirc (T : Tensor3 m n p) :
        (((bcirc T).map Complex.ofReal)ᴴ * (bcirc T).map Complex.ofReal).trace =
          (((p : ℝ) * frobNormSq T : ℝ) : ℂ) := by
      rw [trace_conjTranspose_mul_eq_sum_norm_sq, ← sum_sq_bcirc T]
      simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have htr_slice (k : Fin p) :
        ((dftSlice A k)ᴴ * dftSlice A k).trace =
          ((svdDiagSlice A k)ᴴ * svdDiagSlice A k).trace := by
      obtain ⟨U, V, σ, hSVD, hσ⟩ := Matrix.exists_unitary_full_svd (dftSlice A k)
      obtain ⟨_, _, hD⟩ := (Matrix.isUnitaryFullSVD_def _ U σ V).mp hSVD
      have hU' : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ) = 1 := by
        rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2]
      have hV' : (V : Matrix (Fin n) (Fin n) ℂ)ᴴ * ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ)ᴴ = 1 := by
        rw [Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose,
          Matrix.mem_unitaryGroup_iff'.mp V.2]
      have hS : Matrix.rectDiagMatrix (fun i : Fin (min m n) ↦ RCLike.ofReal (K := ℂ) (σ i)) =
          svdDiagSlice A k := by
        ext i j; simp only [Matrix.rectDiagMatrix_apply, svdDiagSlice_apply]
        split_ifs with h <;> simp [h, hσ]
      rw [hD, hS]; exact trace_conjTranspose_mul_unitary_both hU' hV' _
    have htr_A :
        (((bcirc A).map Complex.ofReal)ᴴ * (bcirc A).map Complex.ofReal).trace =
          ((dftBlockDiag A)ᴴ * dftBlockDiag A).trace := by
      rw [bcirc_ofReal_eq_conjTranspose_dftMatrix_mul_dftBlockDiag]
      exact trace_conjTranspose_mul_unitary_both hU hV (dftBlockDiag A)
    have htr_S :
        (((bcirc (kilmerMartinMap A)).map Complex.ofReal)ᴴ *
            (bcirc (kilmerMartinMap A)).map Complex.ofReal).trace =
          ((svdBlockDiag A)ᴴ * svdBlockDiag A).trace := by
      rw [bcirc_kilmerMartinMap_ofReal]
      exact trace_conjTranspose_mul_unitary_both hU hV (svdBlockDiag A)
    have htr_blocks :
        ((dftBlockDiag A)ᴴ * dftBlockDiag A).trace =
          ((svdBlockDiag A)ᴴ * svdBlockDiag A).trace := by
      rw [dftBlockDiag_def, svdBlockDiag_def, trace_conjTranspose_mul_blockDiagRect,
        trace_conjTranspose_mul_blockDiagRect]
      exact Finset.sum_congr rfl fun k _ ↦ htr_slice k
    have heqC : (((p : ℝ) * frobNormSq (kilmerMartinMap A) : ℝ) : ℂ) =
        (((p : ℝ) * frobNormSq A : ℝ) : ℂ) := by
      rw [← htr_bcirc, htr_S, ← htr_blocks, ← htr_A, htr_bcirc]
    exact mul_left_cancel₀ hp0 (Complex.ofReal_injective heqC)

/-- Frobenius norm is preserved by the Kilmer–Martin mapping. -/
theorem frobNorm_kilmerMartinMap {m n p : ℕ} (A : Tensor3 m n p) :
    frobNorm (kilmerMartinMap A) = frobNorm A := by
  simp [frobNorm_def, frobNormSq_kilmerMartinMap]

end KilmerMartinMap

/-! ### 4. Kilmer–Martin T-SVD Factorization -/

section KilmerMartinTSVD

/-- Existence of unitary SVD factors for each DFT slice, with real entries at self-conjugate
frequencies `k = -k`. -/
theorem exists_dftSlice_unitary_svd {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    ∃ (U : Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin n) (Fin n) ℂ),
      U ∈ Matrix.unitaryGroup (Fin m) ℂ ∧ V ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
        dftSlice A k = U * svdDiagSlice A k * Vᴴ ∧
        ((k = -k) → U.map (starRingEnd ℂ) = U ∧ V.map (starRingEnd ℂ) = V) := by
  by_cases hk : k = -k
  · have hconj : (dftSlice A k).map (starRingEnd ℂ) = dftSlice A k := by
      rw [← dftSlice_neg_eq_map_star, ← hk]
    let R : Matrix (Fin m) (Fin n) ℝ := (dftSlice A k).map Complex.re
    have hR : R.map Complex.ofReal = dftSlice A k := by
      ext i j
      have him : (dftSlice A k i j).im = 0 :=
        Complex.conj_eq_iff_im.mp (congrFun (congrFun hconj i) j)
      simp only [Matrix.map_apply, R, Complex.ext_iff, Complex.ofReal_re, Complex.ofReal_im,
        him, and_self]
    obtain ⟨U₀, V₀, σ, hSVD, _⟩ := Matrix.exists_unitary_full_svd R
    obtain ⟨hσ0, hanti, hRM⟩ := (Matrix.isUnitaryFullSVD_def R U₀ σ V₀).mp hSVD
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hRM
    let U : Matrix (Fin m) (Fin m) ℂ := (U₀ : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal
    let V : Matrix (Fin n) (Fin n) ℂ := (V₀ : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
    have hUmem : U ∈ Matrix.unitaryGroup (Fin m) ℂ := map_ofReal_mem_unitaryGroup U₀.2
    have hVmem : V ∈ Matrix.unitaryGroup (Fin n) ℂ := map_ofReal_mem_unitaryGroup V₀.2
    have hDM : dftSlice A k = U * Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)) * Vᴴ := by
      have hV₀H : ((V₀ : Matrix (Fin n) (Fin n) ℝ)ᴴ).map Complex.ofReal = Vᴴ := by
        ext i j; simp [V, Matrix.conjTranspose_apply]
      calc
        dftSlice A k = R.map Complex.ofReal := hR.symm
        _ = ((U₀ : Matrix (Fin m) (Fin m) ℝ) * Matrix.rectDiagMatrix σ *
              (V₀ : Matrix (Fin n) (Fin n) ℝ)ᴴ).map Complex.ofReal :=
          congrArg (fun X : Matrix (Fin m) (Fin n) ℝ ↦ X.map Complex.ofReal) hRM
        _ = U * Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)) * Vᴴ := by
          rw [map_ofReal_mul, map_ofReal_mul, hV₀H]
          congr 2; ext i j
          simp only [Matrix.map_apply, Matrix.rectDiagMatrix_apply]; split_ifs <;> simp
    have hσC : ∀ i : Fin (min m n),
        σ i = (Matrix.toEuclideanLin (dftSlice A k)).singularValues i :=
      Matrix.singularValues_eq_of_isUnitaryFullSVD
        ((Matrix.isUnitaryFullSVD_def _ ⟨U, hUmem⟩ σ ⟨V, hVmem⟩).mpr ⟨hσ0, hanti, hDM⟩)
    have hS : Matrix.rectDiagMatrix (fun i : Fin (min m n) ↦ (σ i : ℂ)) = svdDiagSlice A k := by
      ext i j; simp only [Matrix.rectDiagMatrix_apply, svdDiagSlice_apply]
      split_ifs with h <;> simp [h, hσC]
    refine ⟨U, V, hUmem, hVmem, hS ▸ hDM, fun _ ↦ ⟨?_, ?_⟩⟩ <;> ext i j <;> simp [U, V]
  · obtain ⟨U, V, σ, hSVD, hσ⟩ := Matrix.exists_unitary_full_svd (dftSlice A k)
    obtain ⟨_, _, hDM⟩ := (Matrix.isUnitaryFullSVD_def _ U σ V).mp hSVD
    have hS : Matrix.rectDiagMatrix (fun i : Fin (min m n) ↦ RCLike.ofReal (K := ℂ) (σ i)) =
        svdDiagSlice A k := by
      ext i j; simp only [Matrix.rectDiagMatrix_apply, svdDiagSlice_apply]
      split_ifs with h <;> simp [h, hσ]
    exact ⟨U, V, U.2, V.2, hS ▸ hDM, fun h ↦ absurd h hk⟩

/-- Left unitary SVD factor for the `k`-th DFT slice of `A`, chosen coherently under `k ↦ -k`. -/
noncomputable def kilmerMartinPhi {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    Matrix (Fin m) (Fin m) ℂ :=
  if k = -k then Classical.choose (exists_dftSlice_unitary_svd A k)
  else if (k : ℕ) < ((-k : Fin p) : ℕ) then
    Classical.choose (exists_dftSlice_unitary_svd A k)
  else
    (Classical.choose (exists_dftSlice_unitary_svd A (-k))).map (starRingEnd ℂ)

/-- Right unitary SVD factor for the `k`-th DFT slice of `A`, chosen coherently under
`k ↦ -k`. -/
noncomputable def kilmerMartinPsi {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    Matrix (Fin n) (Fin n) ℂ :=
  if k = -k then Classical.choose (Classical.choose_spec (exists_dftSlice_unitary_svd A k))
  else if (k : ℕ) < ((-k : Fin p) : ℕ) then
    Classical.choose (Classical.choose_spec (exists_dftSlice_unitary_svd A k))
  else
    (Classical.choose (Classical.choose_spec (exists_dftSlice_unitary_svd A (-k)))).map
      (starRingEnd ℂ)

theorem kilmerMartinPhi_def {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    kilmerMartinPhi A k =
      if k = -k then Classical.choose (exists_dftSlice_unitary_svd A k)
      else if (k : ℕ) < ((-k : Fin p) : ℕ) then
        Classical.choose (exists_dftSlice_unitary_svd A k)
      else
        (Classical.choose (exists_dftSlice_unitary_svd A (-k))).map (starRingEnd ℂ) := rfl

theorem kilmerMartinPsi_def {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    kilmerMartinPsi A k =
      if k = -k then Classical.choose (Classical.choose_spec (exists_dftSlice_unitary_svd A k))
      else if (k : ℕ) < ((-k : Fin p) : ℕ) then
        Classical.choose (Classical.choose_spec (exists_dftSlice_unitary_svd A k))
      else
        (Classical.choose (Classical.choose_spec (exists_dftSlice_unitary_svd A (-k)))).map
          (starRingEnd ℂ) := rfl

theorem kilmerMartinPhi_mem_unitaryGroup {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    kilmerMartinPhi A k ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [kilmerMartinPhi_def]
  split_ifs
  · exact (Classical.choose_spec (Classical.choose_spec (exists_dftSlice_unitary_svd A k))).1
  · exact (Classical.choose_spec (Classical.choose_spec (exists_dftSlice_unitary_svd A k))).1
  · exact map_star_mem_unitaryGroup
      (Classical.choose_spec (Classical.choose_spec (exists_dftSlice_unitary_svd A (-k)))).1

theorem kilmerMartinPsi_mem_unitaryGroup {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    kilmerMartinPsi A k ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [kilmerMartinPsi_def]
  split_ifs
  · exact (Classical.choose_spec (Classical.choose_spec (exists_dftSlice_unitary_svd A k))).2.1
  · exact (Classical.choose_spec (Classical.choose_spec (exists_dftSlice_unitary_svd A k))).2.1
  · exact map_star_mem_unitaryGroup
      (Classical.choose_spec (Classical.choose_spec (exists_dftSlice_unitary_svd A (-k)))).2.1

theorem dftSlice_eq_kilmerMartinPhi_mul_svdDiagSlice_mul_conjTranspose_kilmerMartinPsi
    {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    dftSlice A k =
      kilmerMartinPhi A k * svdDiagSlice A k * (kilmerMartinPsi A k)ᴴ := by
  rw [kilmerMartinPhi_def, kilmerMartinPsi_def]
  split_ifs
  · exact (Classical.choose_spec (Classical.choose_spec (exists_dftSlice_unitary_svd A k))).2.2.1
  · exact (Classical.choose_spec (Classical.choose_spec (exists_dftSlice_unitary_svd A k))).2.2.1
  · let U₀ := Classical.choose (exists_dftSlice_unitary_svd A (-k))
    let V₀ := Classical.choose (Classical.choose_spec (exists_dftSlice_unitary_svd A (-k)))
    have hneg : dftSlice A (-k) = U₀ * svdDiagSlice A (-k) * V₀ᴴ :=
      (Classical.choose_spec (Classical.choose_spec (exists_dftSlice_unitary_svd A (-k)))).2.2.1
    calc
      dftSlice A k = dftSlice A (-(-k)) := by rw [neg_neg]
      _ = (dftSlice A (-k)).map (starRingEnd ℂ) := dftSlice_neg_eq_map_star A (-k)
      _ = (U₀ * svdDiagSlice A (-k) * V₀ᴴ).map (starRingEnd ℂ) :=
        congrArg (fun X : Matrix (Fin m) (Fin n) ℂ ↦ X.map (starRingEnd ℂ)) hneg
      _ = U₀.map (starRingEnd ℂ) * svdDiagSlice A k * (V₀.map (starRingEnd ℂ))ᴴ := by
        rw [map_star_mul, map_star_mul, conjTranspose_map_star, svdDiagSlice_neg,
          svdDiagSlice_map_star]

private lemma symmDftFactor_neg {p : ℕ} {α : Type*} (g : Fin p → Matrix α α ℂ)
    (hreal : ∀ k : Fin p, k = -k → (g k).map (starRingEnd ℂ) = g k) (k : Fin p) :
    (if -k = -(-k) then g (-k)
      else if ((-k : Fin p) : ℕ) < ((-(-k) : Fin p) : ℕ) then g (-k)
      else (g (-(-k))).map (starRingEnd ℂ)) =
      (if k = -k then g k
        else if (k : ℕ) < ((-k : Fin p) : ℕ) then g k
        else (g (-k)).map (starRingEnd ℂ)).map (starRingEnd ℂ) := by
  have : NeZero p := ⟨k.pos.ne'⟩
  by_cases hk : k = -k
  · have h1 := hreal k hk
    rw [ite_eq_left hk, ← hk, ite_eq_left hk, h1]
  · have hk' : -k ≠ -(-k) := by rw [neg_neg]; exact Ne.symm hk
    rw [ite_eq_right hk', ite_eq_right hk]
    by_cases hlt : (k : ℕ) < ((-k : Fin p) : ℕ)
    · have hge : ¬ (((-k : Fin p) : ℕ) < ((-(-k) : Fin p) : ℕ)) := by rw [neg_neg]; omega
      rw [ite_eq_left hlt, ite_eq_right hge, neg_neg]
    · have hgt : ((-k : Fin p) : ℕ) < ((-(-k) : Fin p) : ℕ) := by
        rw [neg_neg]; exact lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦ hk (Fin.ext heq.symm)
      rw [ite_eq_right hlt, ite_eq_left hgt]
      ext i j; simp only [Matrix.map_apply, ← RCLike.star_def, star_star]

theorem kilmerMartinPhi_neg {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    kilmerMartinPhi A (-k) = (kilmerMartinPhi A k).map (starRingEnd ℂ) :=
  symmDftFactor_neg (fun l ↦ Classical.choose (exists_dftSlice_unitary_svd A l))
    (fun l hl ↦ ((Classical.choose_spec (Classical.choose_spec
      (exists_dftSlice_unitary_svd A l))).2.2.2 hl).1) k

theorem kilmerMartinPsi_neg {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    kilmerMartinPsi A (-k) = (kilmerMartinPsi A k).map (starRingEnd ℂ) :=
  symmDftFactor_neg
    (fun l ↦ Classical.choose (Classical.choose_spec (exists_dftSlice_unitary_svd A l)))
    (fun l hl ↦ ((Classical.choose_spec (Classical.choose_spec
      (exists_dftSlice_unitary_svd A l))).2.2.2 hl).2) k

/-- Left orthogonal factor `U(A)` in the Kilmer–Martin T-SVD of `A`. -/
noncomputable def kilmerMartinU {m n p : ℕ} (A : Tensor3 m n p) : Tensor3 m m p :=
  if p = 0 then idTensor m p
  else bcircInv ((((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
    Matrix.blockDiagRect (kilmerMartinPhi A) *
    (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).map Complex.re)

/-- Right orthogonal factor `V(A)` in the Kilmer–Martin T-SVD of `A`. -/
noncomputable def kilmerMartinV {m n p : ℕ} (A : Tensor3 m n p) : Tensor3 n n p :=
  if p = 0 then idTensor n p
  else bcircInv ((((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
    Matrix.blockDiagRect (kilmerMartinPsi A) *
    (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))).map Complex.re)

theorem kilmerMartinU_def {m n p : ℕ} (A : Tensor3 m n p) :
    kilmerMartinU A =
      if p = 0 then idTensor m p
      else bcircInv ((((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        Matrix.blockDiagRect (kilmerMartinPhi A) *
        (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).map Complex.re) := rfl

theorem kilmerMartinV_def {m n p : ℕ} (A : Tensor3 m n p) :
    kilmerMartinV A =
      if p = 0 then idTensor n p
      else bcircInv ((((Matrix.dftMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        Matrix.blockDiagRect (kilmerMartinPsi A) *
        (Matrix.dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))).map Complex.re) := rfl

theorem dftSlice_kilmerMartinU {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    dftSlice (kilmerMartinU A) k = kilmerMartinPhi A k := by
  rw [kilmerMartinU_def, ite_eq_right k.pos.ne']
  exact dftSlice_bcircInv_invDftMatrix (kilmerMartinPhi_neg A) k

theorem dftSlice_kilmerMartinV {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    dftSlice (kilmerMartinV A) k = kilmerMartinPsi A k := by
  rw [kilmerMartinV_def, ite_eq_right k.pos.ne']
  exact dftSlice_bcircInv_invDftMatrix (kilmerMartinPsi_neg A) k

private lemma isOrthogonalTensor_of_forall_dftSlice_mem_unitaryGroup {n p : ℕ}
    {Q : Tensor3 n n p} (hQ : ∀ k : Fin p, dftSlice Q k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    IsOrthogonalTensor Q := by
  rw [isOrthogonalTensor_iff]
  constructor <;> refine ext_dftSlice fun k ↦ ?_
  · rw [dftSlice_tProd, dftSlice_tensorTranspose, dftSlice_idTensor]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hQ k)
  · rw [dftSlice_tProd, dftSlice_tensorTranspose, dftSlice_idTensor]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hQ k)

/-- The left Kilmer–Martin factor `kilmerMartinU A` is an orthogonal tensor. -/
theorem isOrthogonalTensor_kilmerMartinU {m n p : ℕ} (A : Tensor3 m n p) :
    IsOrthogonalTensor (kilmerMartinU A) := by
  refine isOrthogonalTensor_of_forall_dftSlice_mem_unitaryGroup fun k ↦ ?_
  rw [dftSlice_kilmerMartinU]; exact kilmerMartinPhi_mem_unitaryGroup A k

/-- The right Kilmer–Martin factor `kilmerMartinV A` is an orthogonal tensor. -/
theorem isOrthogonalTensor_kilmerMartinV {m n p : ℕ} (A : Tensor3 m n p) :
    IsOrthogonalTensor (kilmerMartinV A) := by
  refine isOrthogonalTensor_of_forall_dftSlice_mem_unitaryGroup fun k ↦ ?_
  rw [dftSlice_kilmerMartinV]; exact kilmerMartinPsi_mem_unitaryGroup A k

/-- The Kilmer–Martin T-SVD factorization `A = U * S(A) * Vᵀ`. -/
theorem eq_kilmerMartin_tsvd {m n p : ℕ} (A : Tensor3 m n p) :
    A = tProd (tProd (kilmerMartinU A) (kilmerMartinMap A))
      (tensorTranspose (kilmerMartinV A)) := by
  refine ext_dftSlice fun k ↦ ?_
  rw [dftSlice_tProd, dftSlice_tProd, dftSlice_tensorTranspose,
    dftSlice_kilmerMartinU, dftSlice_kilmerMartinMap, dftSlice_kilmerMartinV]
  exact dftSlice_eq_kilmerMartinPhi_mul_svdDiagSlice_mul_conjTranspose_kilmerMartinPsi A k

end KilmerMartinTSVD

/-! ### 5. Tube Parseval Identity, Qi–Yu T-Singular Values, and Tubal Rank Identity -/

section TSingularValues

/-- Tube Parseval identity: the squared `ℓ₂` norm along the `i`-th diagonal tube of `S(A)` equals
`(1 / p)` times the sum of squared `i`-th singular values of the DFT slices. -/
theorem sum_sq_diagEntry_kilmerMartinMap {m n p : ℕ} (A : Tensor3 m n p)
    (i : Fin (min m n)) :
    (∑ k : Fin p, (diagEntry (kilmerMartinMap A) i k) ^ 2) =
      (1 / (p : ℝ)) *
        ∑ l : Fin p, ((Matrix.toEuclideanLin (dftSlice A l)).singularValues i) ^ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have : NeZero p := ⟨hp.ne'⟩
    let s : Fin p → ℝ := fun l ↦ (Matrix.toEuclideanLin (dftSlice A l)).singularValues i
    have hdiag (k : Fin p) : (diagEntry (kilmerMartinMap A) i k : ℂ) =
        (1 / (p : ℂ)) * ∑ l : Fin p, (star (dftOmega p)) ^ ((k : ℕ) * (l : ℕ)) * (s l : ℂ) := by
      rw [ofReal_diagEntry_kilmerMartinMap]; simp [svdDiagSlice_apply, s]
    have hsumC : ((∑ k : Fin p, (diagEntry (kilmerMartinMap A) i k) ^ 2 : ℝ) : ℂ) =
        (((1 / (p : ℝ) * ∑ l : Fin p, s l ^ 2 : ℝ) : ℂ)) := by
      have hsq : ((∑ k : Fin p, (diagEntry (kilmerMartinMap A) i k) ^ 2 : ℝ) : ℂ) =
          ∑ k : Fin p, starRingEnd ℂ (diagEntry (kilmerMartinMap A) i k : ℂ) *
            (diagEntry (kilmerMartinMap A) i k : ℂ) := by
        push_cast; refine Finset.sum_congr rfl fun k _ ↦ by rw [Complex.conj_ofReal, sq]
      rw [hsq]
      simp_rw [hdiag, map_mul, show starRingEnd ℂ (1 / (p : ℂ)) = 1 / (p : ℂ) by simp, map_sum,
        map_mul, map_pow, Complex.conj_ofReal, ← RCLike.star_def, star_star]
      have hdouble :
          (∑ k : Fin p,
            ((1 / (p : ℂ)) * ∑ l₁ : Fin p, dftOmega p ^ ((k : ℕ) * (l₁ : ℕ)) * (s l₁ : ℂ)) *
            ((1 / (p : ℂ)) * ∑ l₂ : Fin p, (star (dftOmega p)) ^ ((k : ℕ) * (l₂ : ℕ)) *
              (s l₂ : ℂ))) =
          ((1 / (p : ℂ)) * (1 / (p : ℂ))) * ∑ l₁ : Fin p, ∑ l₂ : Fin p, (s l₁ : ℂ) * (s l₂ : ℂ) *
            ∑ k : Fin p, dftOmega p ^ ((k : ℕ) * (l₁ : ℕ)) *
              (star (dftOmega p)) ^ ((k : ℕ) * (l₂ : ℕ)) := by
        calc
          _ = ((1 / (p : ℂ)) * (1 / (p : ℂ))) * ∑ k : Fin p,
                (∑ l₁ : Fin p, dftOmega p ^ ((k : ℕ) * (l₁ : ℕ)) * (s l₁ : ℂ)) *
                (∑ l₂ : Fin p, (star (dftOmega p)) ^ ((k : ℕ) * (l₂ : ℕ)) * (s l₂ : ℂ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = _ := by
            congr 1
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hdouble]
      have hcollapse : (∑ l₁ : Fin p, ∑ l₂ : Fin p, (s l₁ : ℂ) * (s l₂ : ℂ) *
          ∑ k : Fin p, dftOmega p ^ ((k : ℕ) * (l₁ : ℕ)) *
            (star (dftOmega p)) ^ ((k : ℕ) * (l₂ : ℕ))) =
          (p : ℂ) * ∑ l : Fin p, ((s l ^ 2 : ℝ) : ℂ) := by
        simp_rw [sum_k_dftOmega_mul_star_dftOmega]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
        rw [Finset.sum_eq_single l₁]
        · simp [sq]; ring
        · intro l₂ _ hne; simp [hne.symm]
        · intro hm; exact absurd (Finset.mem_univ l₁) hm
      rw [hcollapse]
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      push_cast
      field_simp [hpC]
    exact Complex.ofReal_injective hsumC

/-- Tube-energy monotonicity of the diagonal slices of `S(A)`. -/
theorem antitone_sum_sq_diagEntry_kilmerMartinMap {m n p : ℕ} (A : Tensor3 m n p) :
    Antitone (fun i : Fin (min m n) ↦ ∑ k : Fin p, (diagEntry (kilmerMartinMap A) i k) ^ 2) := by
  intro i j hij
  dsimp only
  rw [sum_sq_diagEntry_kilmerMartinMap, sum_sq_diagEntry_kilmerMartinMap]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
  exact pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
    (LinearMap.singularValues_antitone _ hij) 2

/-- The `i`-th Qi–Yu T-singular value of `A : Tensor3 m n p`, defined as
`√(∑ k, S(A)(i, i, k)^2)`. -/
noncomputable def tSingularValue {m n p : ℕ} (A : Tensor3 m n p) (i : Fin (min m n)) : ℝ :=
  Real.sqrt (∑ k : Fin p, (diagEntry (kilmerMartinMap A) i k) ^ 2)

theorem tSingularValue_def {m n p : ℕ} (A : Tensor3 m n p) (i : Fin (min m n)) :
    tSingularValue A i = Real.sqrt (∑ k : Fin p, (diagEntry (kilmerMartinMap A) i k) ^ 2) := rfl

theorem tSingularValue_nonneg {m n p : ℕ} (A : Tensor3 m n p) (i : Fin (min m n)) :
    0 ≤ tSingularValue A i :=
  Real.sqrt_nonneg _

@[simp]
theorem sq_tSingularValue {m n p : ℕ} (A : Tensor3 m n p) (i : Fin (min m n)) :
    tSingularValue A i ^ 2 = ∑ k : Fin p, (diagEntry (kilmerMartinMap A) i k) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem antitone_tSingularValue {m n p : ℕ} (A : Tensor3 m n p) :
    Antitone (tSingularValue A) :=
  fun _ _ hij ↦ Real.sqrt_le_sqrt (antitone_sum_sq_diagEntry_kilmerMartinMap A hij)

private lemma card_filter_lt_eq {k m : ℕ} (hm : m ≤ k) :
    (Finset.univ.filter (fun a : Fin k ↦ (a : ℕ) < m)).card = m := by
  rw [show (Finset.univ.filter (fun a : Fin k ↦ (a : ℕ) < m)) =
      Finset.univ.image (Fin.castLE hm) from by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
    exact ⟨fun ha ↦ ⟨⟨a.1, ha⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩]
  rw [Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_univ,
    Fintype.card_fin]

private lemma card_filter_antitone_ne_zero_eq {k : ℕ} {f : Fin k → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hanti : Antitone f) :
    ∀ i : Fin k, f i ≠ 0 ↔ (i : ℕ) < (Finset.univ.filter fun j : Fin k ↦ f j ≠ 0).card := by
  set S := Finset.univ.filter fun j : Fin k ↦ f j ≠ 0
  have hlower : ∀ {a b : Fin k}, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact fun ha0 ↦ hb (le_antisymm (ha0 ▸ hanti hab) (hf0 b))
  intro i
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun a : Fin k ↦ (a : ℕ) < (i : ℕ) + 1) ⊆ S := by
      intro a ha
      rw [Finset.mem_filter] at ha
      exact hlower (Nat.le_of_lt_succ ha.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    have hcard := (card_filter_lt_eq i.isLt).symm.trans_le (Finset.card_le_card hsub)
    omega
  · intro hi hi0
    have hsub : S ⊆ Finset.univ.filter (fun a : Fin k ↦ (a : ℕ) < (i : ℕ)) := by
      intro a ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hia
      have hiS := hlower (not_lt.mp hia) ha
      rw [Finset.mem_filter] at hiS
      exact hiS.2 hi0
    have hcard := (Finset.card_le_card hsub).trans_eq (card_filter_lt_eq i.isLt.le)
    omega

/-- The number of nonzero Qi–Yu T-singular values of `A` equals the tensor tubal rank of `A`. -/
theorem card_tSingularValue_ne_zero_eq_tubalRank {m n p : ℕ} (A : Tensor3 m n p) :
    (Finset.univ.filter fun i : Fin (min m n) ↦ tSingularValue A i ≠ 0).card = tubalRank A := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hA0 : A = 0 := by ext i j k; exact k.elim0
    subst hA0
    have ht0 : ∀ i : Fin (min m n), tSingularValue (0 : Tensor3 m n 0) i = 0 := fun i ↦ by
      simp [tSingularValue_def]
    simp [ht0]
  · have : NeZero p := ⟨hp.ne'⟩
    set r₀ : ℕ := (Finset.univ.filter fun i : Fin (min m n) ↦ tSingularValue A i ≠ 0).card
    have hr₀_le_min : r₀ ≤ min m n := by
      simpa [r₀] using Finset.card_filter_le Finset.univ
        (fun i : Fin (min m n) ↦ tSingularValue A i ≠ 0)
    have hiff : ∀ i : Fin (min m n), tSingularValue A i ≠ 0 ↔ (i : ℕ) < r₀ :=
      card_filter_antitone_ne_zero_eq (tSingularValue_nonneg A) (antitone_tSingularValue A)
    have hne_iff_rank (i : Fin (min m n)) :
        tSingularValue A i ≠ 0 ↔ ∃ l : Fin p, (i : ℕ) < (dftSlice A l).rank := by
      have hppos : (0 : ℝ) < 1 / (p : ℝ) := by positivity
      rw [ne_eq, ← sq_eq_zero_iff, sq_tSingularValue, sum_sq_diagEntry_kilmerMartinMap,
        mul_eq_zero, or_iff_right hppos.ne',
        Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      push Not
      refine ⟨fun ⟨l, _, hl⟩ ↦ ⟨l, ?_⟩, fun ⟨l, hl⟩ ↦ ⟨l, Finset.mem_univ _, ?_⟩⟩
      · have hpos : 0 < (Matrix.toEuclideanLin (dftSlice A l)).singularValues i :=
          lt_of_le_of_ne (LinearMap.singularValues_nonneg _ _) (fun h ↦ hl (by simp [← h]))
        rwa [LinearMap.singularValues_pos_iff_lt_finrank_range,
          ← Matrix.rank_eq_finrank_range_toEuclideanLin] at hpos
      · have hpos : 0 < (Matrix.toEuclideanLin (dftSlice A l)).singularValues i := by
          rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
            ← Matrix.rank_eq_finrank_range_toEuclideanLin]
          exact hl
        exact pow_ne_zero 2 hpos.ne'
    have hr₀_le_tubal : r₀ ≤ tubalRank A := by
      rcases Nat.eq_zero_or_pos r₀ with hr₀ | hr₀
      · exact hr₀ ▸ Nat.zero_le _
      · have hi_lt : r₀ - 1 < min m n := by omega
        let i : Fin (min m n) := ⟨r₀ - 1, hi_lt⟩
        have hne : tSingularValue A i ≠ 0 := (hiff i).mpr (by dsimp [i]; omega)
        obtain ⟨l, hl⟩ := (hne_iff_rank i).mp hne
        obtain ⟨B, C, hBC⟩ := exists_tProd_eq_tubalRank A
        have hrank_le : (dftSlice A l).rank ≤ tubalRank A := by
          conv_lhs => rw [hBC, dftSlice_tProd]
          exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width (dftSlice B l))
        dsimp only [i] at hl
        omega
    have htubal_le_r₀ : tubalRank A ≤ r₀ := by
      have hS_zero : ∀ (i : Fin m) (j : Fin n) (k : Fin p),
          r₀ ≤ (j : ℕ) → kilmerMartinMap A i j k = 0 := by
        intro i j k hj
        by_cases hij : (i : ℕ) = (j : ℕ)
        · let r : Fin (min m n) := ⟨i, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩
          have hr0 : tSingularValue A r = 0 := by
            by_contra hne
            have hlt : (r : ℕ) < r₀ := (hiff r).mp hne
            change (i : ℕ) < r₀ at hlt
            omega
          have hsum0 : ∑ q : Fin p, (diagEntry (kilmerMartinMap A) r q) ^ 2 = 0 := by
            rw [← sq_tSingularValue, hr0, zero_pow two_ne_zero]
          have hdiag := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
            (fun _ _ ↦ sq_nonneg _)).mp hsum0 k (Finset.mem_univ k))
          simpa only [diagEntry_apply, show Fin.castLE (min_le_left m n) r = i from Fin.ext rfl,
            show Fin.castLE (min_le_right m n) r = j from Fin.ext hij] using hdiag
        · exact isFDiagonal_kilmerMartinMap A i j k hij
      let hr₀_n : r₀ ≤ n := hr₀_le_min.trans (min_le_right m n)
      let S₁ : Tensor3 m r₀ p := fun i t k ↦ kilmerMartinMap A i (Fin.castLE hr₀_n t) k
      let V₁ : Tensor3 r₀ n p :=
        fun t j k ↦ tensorTranspose (kilmerMartinV A) (Fin.castLE hr₀_n t) j k
      have hSV : tProd (kilmerMartinMap A) (tensorTranspose (kilmerMartinV A)) = tProd S₁ V₁ := by
        ext i j k
        rw [tProd_def, tProd_def, fold_apply, fold_apply, Matrix.mul_apply, Matrix.mul_apply,
          Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [bcirc_apply, unfold_apply]
        have htail : ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ ¬ (s : ℕ) < r₀),
            kilmerMartinMap A i s (k - q) * tensorTranspose (kilmerMartinV A) s j q = 0 :=
          Finset.sum_eq_zero fun s hs ↦ by
            rw [hS_zero i s (k - q) (not_lt.mp (Finset.mem_filter.mp hs).2), zero_mul]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin n ↦ (s : ℕ) < r₀),
          htail, add_zero]
        symm
        refine Finset.sum_bij (fun (t : Fin r₀) _ ↦ Fin.castLE hr₀_n t)
          (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun s hs ↦ ⟨⟨s.val, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      have hA_eq : A = tProd (tProd (kilmerMartinU A) S₁) V₁ := by
        calc
          A = tProd (tProd (kilmerMartinU A) (kilmerMartinMap A))
                (tensorTranspose (kilmerMartinV A)) := eq_kilmerMartin_tsvd A
          _ = tProd (kilmerMartinU A)
                (tProd (kilmerMartinMap A) (tensorTranspose (kilmerMartinV A))) :=
            tProd_assoc _ _ _
          _ = tProd (kilmerMartinU A) (tProd S₁ V₁) := by rw [hSV]
          _ = tProd (tProd (kilmerMartinU A) S₁) V₁ := (tProd_assoc _ _ _).symm
      exact tubalRank_le_of_eq_tProd (tProd (kilmerMartinU A) S₁) V₁ hA_eq
    exact le_antisymm hr₀_le_tubal htubal_le_r₀

end TSingularValues

/-! ### 6. Orthogonal Equivalence and Invariance Theorems -/

section OrthogonalEquivalence

/-- Two third-order tensors `A, B : Tensor3 m n p` are orthogonally equivalent if `A = Y * B * Zᵀ`
for some orthogonal tensors `Y : Tensor3 m m p` and `Z : Tensor3 n n p`. -/
def IsOrthogonallyEquivalent {m n p : ℕ} (A B : Tensor3 m n p) : Prop :=
  ∃ (Y : Tensor3 m m p) (Z : Tensor3 n n p),
    IsOrthogonalTensor Y ∧ IsOrthogonalTensor Z ∧ A = tProd (tProd Y B) (tensorTranspose Z)

theorem isOrthogonallyEquivalent_def {m n p : ℕ} (A B : Tensor3 m n p) :
    IsOrthogonallyEquivalent A B ↔
      ∃ (Y : Tensor3 m m p) (Z : Tensor3 n n p),
        IsOrthogonalTensor Y ∧ IsOrthogonalTensor Z ∧
          A = tProd (tProd Y B) (tensorTranspose Z) :=
  Iff.rfl

@[simp, grind =]
theorem isOrthogonallyEquivalent_iff {m n p : ℕ} {A B : Tensor3 m n p} :
    IsOrthogonallyEquivalent A B ↔
      ∃ (Y : Tensor3 m m p) (Z : Tensor3 n n p),
        IsOrthogonalTensor Y ∧ IsOrthogonalTensor Z ∧
          A = tProd (tProd Y B) (tensorTranspose Z) :=
  Iff.rfl

theorem isOrthogonallyEquivalent_refl {m n p : ℕ} (A : Tensor3 m n p) :
    IsOrthogonallyEquivalent A A :=
  ⟨idTensor m p, idTensor n p, isOrthogonalTensor_idTensor m p, isOrthogonalTensor_idTensor n p,
    by simp⟩

theorem IsOrthogonallyEquivalent.symm {m n p : ℕ} {A B : Tensor3 m n p}
    (h : IsOrthogonallyEquivalent A B) : IsOrthogonallyEquivalent B A := by
  obtain ⟨Y, Z, hY, hZ, hA⟩ := h
  refine ⟨tensorTranspose Y, tensorTranspose Z, hY.tensorTranspose, hZ.tensorTranspose, ?_⟩
  rw [hA, tensorTranspose_tensorTranspose]
  calc
    B = tProd (tProd (idTensor m p) B) (idTensor n p) := by simp
    _ = tProd (tProd (tProd (tensorTranspose Y) Y) B) (tProd (tensorTranspose Z) Z) := by
      rw [hY.2, hZ.2]
    _ = tProd (tProd (tensorTranspose Y) (tProd (tProd Y B) (tensorTranspose Z))) Z := by
      simp only [tProd_assoc]

theorem IsOrthogonallyEquivalent.trans {m n p : ℕ} {A B C : Tensor3 m n p}
    (h₁ : IsOrthogonallyEquivalent A B) (h₂ : IsOrthogonallyEquivalent B C) :
    IsOrthogonallyEquivalent A C := by
  obtain ⟨Y₁, Z₁, hY₁, hZ₁, hAB⟩ := h₁
  obtain ⟨Y₂, Z₂, hY₂, hZ₂, hBC⟩ := h₂
  refine ⟨tProd Y₁ Y₂, tProd Z₁ Z₂, hY₁.tProd hY₂, hZ₁.tProd hZ₂, ?_⟩
  rw [hAB, hBC, tensorTranspose_tProd]; simp only [tProd_assoc]

theorem equivalence_isOrthogonallyEquivalent (m n p : ℕ) :
    Equivalence (@IsOrthogonallyEquivalent m n p) :=
  ⟨isOrthogonallyEquivalent_refl, IsOrthogonallyEquivalent.symm, IsOrthogonallyEquivalent.trans⟩

theorem isOrthogonallyEquivalent_kilmerMartinMap {m n p : ℕ} (A : Tensor3 m n p) :
    IsOrthogonallyEquivalent A (kilmerMartinMap A) :=
  ⟨kilmerMartinU A, kilmerMartinV A, isOrthogonalTensor_kilmerMartinU A,
    isOrthogonalTensor_kilmerMartinV A, eq_kilmerMartin_tsvd A⟩

/-- Two-sided orthogonal transformation preserves the Kilmer–Martin mapping. -/
theorem kilmerMartinMap_eq_of_tProd_orthogonal {m n p : ℕ} {A B : Tensor3 m n p}
    (Y : Tensor3 m m p) (Z : Tensor3 n n p)
    (hY : IsOrthogonalTensor Y) (hZ : IsOrthogonalTensor Z)
    (hA : A = tProd (tProd Y B) (tensorTranspose Z)) :
    kilmerMartinMap A = kilmerMartinMap B := by
  have hsv : svdBlockDiag A = svdBlockDiag B := by
    rw [svdBlockDiag_def, svdBlockDiag_def]
    congr 1; funext k; ext i j
    simp only [svdDiagSlice_apply]
    split_ifs with h
    · let U : Matrix.unitaryGroup (Fin m) ℂ :=
        ⟨dftSlice Y k, dftSlice_mem_unitaryGroup_of_isOrthogonalTensor hY k⟩
      let V : Matrix.unitaryGroup (Fin n) ℂ :=
        star ⟨dftSlice Z k, dftSlice_mem_unitaryGroup_of_isOrthogonalTensor hZ k⟩
      have hslice : dftSlice A k =
          (U : Matrix (Fin m) (Fin m) ℂ) * dftSlice B k * (V : Matrix (Fin n) (Fin n) ℂ) := by
        rw [hA, dftSlice_tProd, dftSlice_tProd, dftSlice_tensorTranspose]
        simp [U, V, Matrix.star_eq_conjTranspose]
      rw [hslice, Matrix.singularValues_toEuclideanLin_mul_unitary,
        Matrix.singularValues_toEuclideanLin_unitary_mul]
    · rfl
  rw [kilmerMartinMap_def, kilmerMartinMap_def, hsv]

/-- Orthogonally equivalent tensors have the same Kilmer–Martin mapping. -/
theorem kilmerMartinMap_eq_of_isOrthogonallyEquivalent {m n p : ℕ} {A B : Tensor3 m n p}
    (h : IsOrthogonallyEquivalent A B) :
    kilmerMartinMap A = kilmerMartinMap B := by
  obtain ⟨Y, Z, hY, hZ, hA⟩ := h
  exact kilmerMartinMap_eq_of_tProd_orthogonal Y Z hY hZ hA

/-- Two tensors are orthogonally equivalent if and only if they have the same Kilmer–Martin
mapping. -/
theorem isOrthogonallyEquivalent_iff_kilmerMartinMap_eq {m n p : ℕ} {A B : Tensor3 m n p} :
    IsOrthogonallyEquivalent A B ↔ kilmerMartinMap A = kilmerMartinMap B := by
  refine ⟨kilmerMartinMap_eq_of_isOrthogonallyEquivalent, fun h ↦ ?_⟩
  have hA : IsOrthogonallyEquivalent A (kilmerMartinMap B) := by
    simpa [h] using isOrthogonallyEquivalent_kilmerMartinMap A
  exact hA.trans (isOrthogonallyEquivalent_kilmerMartinMap B).symm

/-- Orthogonally equivalent tensors have the same tensor tubal rank. -/
theorem tubalRank_eq_of_isOrthogonallyEquivalent {m n p : ℕ} {A B : Tensor3 m n p}
    (h : IsOrthogonallyEquivalent A B) : tubalRank A = tubalRank B := by
  obtain ⟨Y, Z, hY, hZ, rfl⟩ := h
  rw [hZ.tensorTranspose.tubalRank_tProd_right, hY.tubalRank_tProd_left]

/-- Orthogonally equivalent tensors have the same Qi–Yu T-singular value function. -/
theorem tSingularValue_eq_of_isOrthogonallyEquivalent {m n p : ℕ} {A B : Tensor3 m n p}
    (h : IsOrthogonallyEquivalent A B) : tSingularValue A = tSingularValue B := by
  ext i
  simp only [tSingularValue_def, kilmerMartinMap_eq_of_isOrthogonallyEquivalent h]

/-- Orthogonally equivalent tensors have the same tensor tubal rank and T-singular value set. -/
theorem tubalRank_and_tSingularValue_set_eq_of_isOrthogonallyEquivalent {m n p : ℕ}
    {A B : Tensor3 m n p} (h : IsOrthogonallyEquivalent A B) :
    tubalRank A = tubalRank B ∧ Set.range (tSingularValue A) = Set.range (tSingularValue B) :=
  ⟨tubalRank_eq_of_isOrthogonallyEquivalent h,
    by rw [tSingularValue_eq_of_isOrthogonallyEquivalent h]⟩

end OrthogonalEquivalence

/-! ### 7. Shared Matrix Singular-Value Norm Helpers -/

section MatrixSingularValueHelpers

/-- Every entry of a complex matrix is bounded in norm by its largest singular value. -/
theorem norm_matrix_apply_le_singularValues_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) :
    ‖M i j‖ ≤ (Matrix.toEuclideanLin M).singularValues 0 := by
  let x : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single j 1
  have hx : ‖x‖ = 1 := by simp [x]
  have hcoord : (Matrix.toEuclideanLin M x) i = M i j := by
    simp [x, Matrix.toEuclideanLin, EuclideanSpace.single]
  calc
    ‖M i j‖ = ‖(Matrix.toEuclideanLin M x) i‖ := by rw [hcoord]
    _ ≤ ‖Matrix.toEuclideanLin M x‖ := PiLp.norm_apply_le (p := 2) _ i
    _ = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) x‖ := rfl
    _ ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ * ‖x‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = (Matrix.toEuclideanLin M).singularValues 0 := by
      rw [hx, mul_one, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]

/-- Subadditivity of the largest singular value for complex matrices. -/
theorem singularValues_zero_matrix_add_le {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℂ) :
    (Matrix.toEuclideanLin (M + N)).singularValues 0 ≤
      (Matrix.toEuclideanLin M).singularValues 0 +
        (Matrix.toEuclideanLin N).singularValues 0 := by
  rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero, map_add, map_add]
  exact norm_add_le _ _

end MatrixSingularValueHelpers

end Papers.arxiv_2103_17259
