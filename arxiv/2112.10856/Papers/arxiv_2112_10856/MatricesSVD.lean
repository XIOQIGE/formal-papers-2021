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

public import Papers.arxiv_2112_10856.Matrices

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SVD Pseudoinverse Formula and Necessity Counterexamples

Formalization of the singular value decomposition Moore--Penrose formula (`E Sigma`) and necessity
counterexamples (Remarks 3.6 and 3.7) in Section 3 from Patricia Mariela Morillas, "Expressions and
characterizations for the Moore--Penrose inverse" (`arXiv:2112.10856`,
`main.tex`, lines 871--958). All theorems hold under standard Lean
axioms.

## Main declarations

* SVD formula (`E Sigma`): `pinv_eq_of_isUnitarySVD`, `sigmaMatrix_apply_eq_ite_lt_rank`,
  `pinvSigmaMatrix_apply_eq_ite_lt_rank`, `pinv_fromBlocks_diagonal_zero`.
* Remark 3.6 (`Sivakumar (2020)` conditions not necessary):
  `sivakumar_ne_zero_and_pinv_add_of_ortho`, `sivakumar_svd_block_witness`,
  `exists_pinv_add_eq_and_sivakumar_ne_zero_fin_two`.
* Remark 3.7 (`T MPI expression sum` conditions not necessary):
  `pinv_add_three_smul_eq_sum_pinv_of_inv_add`, `pinv_add_three_svd_neg_witness`,
  `inv_add_eq_add_inv_iff_sq_add_mul_add_sq`, `sq_add_mul_add_sq_eq_zero_iff`,
  `inv_add_ne_add_inv_of_real`.
-/

public section

namespace Papers.arxiv_2112_10856

open scoped BigOperators ComplexOrder InnerProduct InnerProductSpace Matrix

section SVDAndNecessityRemarks

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma range_mulVecLin_le_ker_of_mul_eq_zero {m n p : Type*} [Fintype n] [Fintype p]
    {X : Matrix m p 𝕜} {Y : Matrix p n 𝕜} (h : X * Y = 0) :
    LinearMap.range Y.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h,
    Matrix.zero_mulVec]

private lemma mul_eq_zero_of_range_le_ker {m n p : Type*} [Fintype n] [Fintype p]
    {X : Matrix m p 𝕜} {Y : Matrix p n 𝕜}
    (h : LinearMap.range Y.mulVecLin ≤ LinearMap.ker X.mulVecLin) :
    X * Y = 0 := by
  classical
  ext i j
  have hz : X.mulVecLin (Y.mulVecLin (Pi.single j 1)) = 0 := h ⟨Pi.single j 1, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    Matrix.mulVec_single_one] at hz
  exact congrFun hz i

/-- SVD formula for the Moore--Penrose pseudoinverse (`E Sigma`, `main.tex:876-891`):
if `D.IsUnitarySVD A`, then `A.pinv = D.V * D.pinvSigmaMatrix * D.Uᴴ`. -/
theorem pinv_eq_of_isUnitarySVD {m n : ℕ} {D : Matrix.UnitarySVD 𝕜 m n}
    {A : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD A) :
    A.pinv = D.V * D.pinvSigmaMatrix * D.Uᴴ :=
  h.pinv_eq

/-- Block-zero entry formula for `D.sigmaMatrix` (`E Sigma`, `main.tex:880-889`). -/
theorem sigmaMatrix_apply_eq_ite_lt_rank {m n : ℕ} {D : Matrix.UnitarySVD 𝕜 m n}
    {A : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD A) (i : Fin m) (j : Fin n) :
    D.sigmaMatrix i j =
      if hij : i.1 = j.1 ∧ i.1 < A.rank then
        ((D.σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hij.1 ▸ j.2⟩⟩ : ℝ) : 𝕜)
      else 0 := by
  rw [Matrix.UnitarySVD.sigmaMatrix_apply]
  by_cases hi : i.1 = j.1
  · by_cases hr : i.1 < A.rank
    · rw [dite_eq_left hi, dite_eq_left ⟨hi, hr⟩]
    · have h0 : D.σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hi ▸ j.2⟩⟩ = 0 :=
        (h.sigma_eq_zero_iff _).mpr (not_lt.mp hr)
      rw [dite_eq_left hi, h0, RCLike.ofReal_zero, dite_eq_right (fun h' ↦ hr h'.2)]
  · rw [dite_eq_right hi, dite_eq_right (fun h' ↦ hi h'.1)]

/-- Block-zero entry formula for `D.pinvSigmaMatrix` (`main.tex:889-891`). -/
theorem pinvSigmaMatrix_apply_eq_ite_lt_rank {m n : ℕ} {D : Matrix.UnitarySVD 𝕜 m n}
    {A : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD A) (j : Fin n) (i : Fin m) :
    D.pinvSigmaMatrix j i =
      if hji : j.1 = i.1 ∧ j.1 < A.rank then
        (((D.σ ⟨j.1, Nat.lt_min.2 ⟨hji.1 ▸ i.2, j.2⟩⟩)⁻¹ : ℝ) : 𝕜)
      else 0 := by
  rw [Matrix.UnitarySVD.pinvSigmaMatrix_apply]
  by_cases hj : j.1 = i.1
  · by_cases hr : j.1 < A.rank
    · rw [dite_eq_left hj, dite_eq_left ⟨hj, hr⟩]
    · have h0 : D.σ ⟨j.1, Nat.lt_min.2 ⟨hj ▸ i.2, j.2⟩⟩ = 0 :=
        (h.sigma_eq_zero_iff _).mpr (not_lt.mp hr)
      rw [dite_eq_left hj, h0, inv_zero, RCLike.ofReal_zero, dite_eq_right (fun h' ↦ hr h'.2)]
  · rw [dite_eq_right hj, dite_eq_right (fun h' ↦ hj h'.1)]

/-- Direct block-zero diagonal Moore--Penrose formula (`E Sigma`, `main.tex:880-891`):
`(fromBlocks (diagonal d) 0 0 0).pinv = fromBlocks (diagonal (fun i ↦ (d i)⁻¹)) 0 0 0`. -/
theorem pinv_fromBlocks_diagonal_zero {r a b : Type*}
    [Fintype r] [DecidableEq r] [Fintype a] [Fintype b] (d : r → 𝕜) :
    (Matrix.fromBlocks (Matrix.diagonal d) (0 : Matrix r b 𝕜)
        (0 : Matrix a r 𝕜) (0 : Matrix a b 𝕜)).pinv =
      Matrix.fromBlocks (Matrix.diagonal fun i ↦ (d i)⁻¹) (0 : Matrix r a 𝕜)
        (0 : Matrix b r 𝕜) (0 : Matrix b a 𝕜) := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  have h1 : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d =
      Matrix.diagonal d := by
    ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; by_cases hd : d i = 0 <;> simp [hd]
    · rfl
  have h2 : Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d *
      Matrix.diagonal (fun i ↦ (d i)⁻¹) = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; by_cases hd : d i = 0 <;> simp [hd]
    · rfl
  have h3 : (Matrix.diagonal d * Matrix.diagonal fun i ↦ (d i)⁻¹).IsHermitian := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.isHermitian_diagonal_iff]
    intro i; by_cases hd : d i = 0 <;> simp [hd]
  have h4 : ((Matrix.diagonal fun i ↦ (d i)⁻¹) * Matrix.diagonal d).IsHermitian := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.isHermitian_diagonal_iff]
    intro i; by_cases hd : d i = 0 <;> simp [hd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul]
    rw [h1]
  · simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul]
    rw [h2]
  · simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul]
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, h3.eq]
    simp only [Matrix.conjTranspose_zero]
  · simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul]
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, h4.eq]
    simp only [Matrix.conjTranspose_zero]

/-- Remark 3.6 (`R Theorem 3.2 Sivakumar (2020) conditions not necessary`, `main.tex:897-904`):
if `A, B : Matrix n n 𝕜` satisfy the range-kernel inclusions of `T MPI expression sum` and
`B * Bᴴ ≠ 0`, `Bᴴ * B ≠ 0`, then `A * Bᴴ + B * Bᴴ ≠ 0`, `Bᴴ * A + Bᴴ * B ≠ 0`, and
`(A + B)† = A† + B†`. -/
theorem sivakumar_ne_zero_and_pinv_add_of_ortho {n : Type*} [Fintype n] (A B : Matrix n n 𝕜)
    (h1 : LinearMap.range Bᴴ.mulVecLin ≤ LinearMap.ker A.mulVecLin)
    (h2 : LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.ker B.mulVecLin)
    (h3 : LinearMap.range B.mulVecLin ≤ LinearMap.ker Aᴴ.mulVecLin)
    (h4 : LinearMap.range A.mulVecLin ≤ LinearMap.ker Bᴴ.mulVecLin)
    (hBB' : B * Bᴴ ≠ 0) (hB'B : Bᴴ * B ≠ 0) :
    A * Bᴴ + B * Bᴴ ≠ 0 ∧ Bᴴ * A + Bᴴ * B ≠ 0 ∧ (A + B).pinv = A.pinv + B.pinv := by
  have hAB' : A * Bᴴ = 0 := mul_eq_zero_of_range_le_ker h1
  have hB'A : Bᴴ * A = 0 := by
    simpa [Matrix.conjTranspose_mul] using
      congrArg Matrix.conjTranspose (mul_eq_zero_of_range_le_ker h3)
  let C : Bool → Matrix n n 𝕜 := fun b ↦ cond b A B
  have hSum := pinv_sum_eq_sum_pinv C
    (fun k k' hk ↦ by cases k <;> cases k' <;> first | exact absurd rfl hk | exact h3 | exact h4)
    (fun k k' hk ↦ by cases k <;> cases k' <;> first | exact absurd rfl hk | exact h1 | exact h2)
  simp only [Fintype.sum_bool, C, Bool.cond_true, Bool.cond_false] at hSum
  rw [hAB', zero_add, hB'A, zero_add]
  exact ⟨hBB', hB'B, hSum⟩

/-- Remark 3.6 SVD construction (`main.tex:907-929`): for any `A : Matrix (Fin n) (Fin n) 𝕜` with
`D.IsUnitarySVD A` and `q' ≤ n` (in particular `r = A.rank ≤ q' ≤ n`), defining `B = D.U * E * D.Vᴴ`
from positive entries `e` in block `[r, q')` yields `(A + B)† = A† + B†`, all four range-kernel
inclusions, and when `r < q'`, `B * Bᴴ ≠ 0`, `Bᴴ * B ≠ 0`, `A * Bᴴ + B * Bᴴ ≠ 0`, and
`Bᴴ * A + Bᴴ * B ≠ 0`. -/
theorem sivakumar_svd_block_witness {n q' : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜)
    {D : Matrix.UnitarySVD 𝕜 n n} (hSVD : D.IsUnitarySVD A)
    (hq'n : q' ≤ n) (e : Fin (q' - A.rank) → ℝ)
    (he : ∀ k, 0 < e k) :
    let E : Matrix (Fin n) (Fin n) 𝕜 := Matrix.diagonal fun i : Fin n ↦
      if h : A.rank ≤ i.1 ∧ i.1 < q' then ((e ⟨i.1 - A.rank, by omega⟩ : ℝ) : 𝕜) else 0
    let B : Matrix (Fin n) (Fin n) 𝕜 := D.U * E * D.Vᴴ
    LinearMap.range Bᴴ.mulVecLin ≤ LinearMap.ker A.mulVecLin ∧
      LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.ker B.mulVecLin ∧
      LinearMap.range B.mulVecLin ≤ LinearMap.ker Aᴴ.mulVecLin ∧
      LinearMap.range A.mulVecLin ≤ LinearMap.ker Bᴴ.mulVecLin ∧
      (A + B).pinv = A.pinv + B.pinv ∧
      (A.rank < q' →
        B * Bᴴ ≠ 0 ∧ Bᴴ * B ≠ 0 ∧ A * Bᴴ + B * Bᴴ ≠ 0 ∧ Bᴴ * A + Bᴴ * B ≠ 0) := by
  intro E B
  have hE_herm : E.IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun i ↦ by
      by_cases h : A.rank ≤ i.1 ∧ i.1 < q'
      · rw [dite_eq_left h, IsSelfAdjoint, RCLike.star_def, RCLike.conj_ofReal]
      · rw [dite_eq_right h, IsSelfAdjoint, star_zero]
  have hS_herm : D.sigmaMatrix.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.UnitarySVD.conjTranspose_sigmaMatrix]
    ext i j
    simp only [Matrix.UnitarySVD.sigmaMatrix_apply, Matrix.UnitarySVD.conjTranspose_σ,
      Function.comp_apply]
    by_cases hij : i.1 = j.1
    · rw [dite_eq_left hij, dite_eq_left hij]
      exact congrArg (fun k ↦ ((D.σ k : ℝ) : 𝕜)) (Fin.ext rfl)
    · rw [dite_eq_right hij, dite_eq_right hij]
  have hSE : D.sigmaMatrix * E = 0 := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.zero_apply, sigmaMatrix_apply_eq_ite_lt_rank hSVD]
    split_ifs with h1 h2
    · exact False.elim (by omega)
    · simp
    · simp
    · simp
  have hAB' : A * Bᴴ = 0 := by
    calc A * Bᴴ = (D.U * D.sigmaMatrix * D.Vᴴ) * (D.V * Eᴴ * D.Uᴴ) := by
            rw [hSVD.eq_eval, Matrix.UnitarySVD.eval_def]
            simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = D.U * (D.sigmaMatrix * (D.Vᴴ * D.V) * Eᴴ) * D.Uᴴ := by simp only [Matrix.mul_assoc]
      _ = D.U * (D.sigmaMatrix * E) * D.Uᴴ := by
            rw [hSVD.conjTranspose_mul_right, Matrix.mul_one, hE_herm.eq, Matrix.mul_assoc]
      _ = 0 := by rw [hSE, Matrix.mul_zero, Matrix.zero_mul]
  have hA'B : Aᴴ * B = 0 := by
    calc Aᴴ * B = (D.V * D.sigmaMatrixᴴ * D.Uᴴ) * (D.U * E * D.Vᴴ) := by
            rw [hSVD.eq_eval, Matrix.UnitarySVD.eval_def]
            simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = D.V * (D.sigmaMatrix * (D.Uᴴ * D.U) * E) * D.Vᴴ := by
            rw [hS_herm.eq]; simp only [Matrix.mul_assoc]
      _ = D.V * (D.sigmaMatrix * E) * D.Vᴴ := by
            rw [hSVD.conjTranspose_mul_left, Matrix.mul_one, Matrix.mul_assoc]
      _ = 0 := by rw [hSE, Matrix.mul_zero, Matrix.zero_mul]
  have hBA' : B * Aᴴ = 0 := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hAB'
  have hB'A : Bᴴ * A = 0 := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hA'B
  have h1 := range_mulVecLin_le_ker_of_mul_eq_zero hAB'
  have h2 := range_mulVecLin_le_ker_of_mul_eq_zero hBA'
  have h3 := range_mulVecLin_le_ker_of_mul_eq_zero hA'B
  have h4 := range_mulVecLin_le_ker_of_mul_eq_zero hB'A
  let C : Bool → Matrix (Fin n) (Fin n) 𝕜 := fun b ↦ cond b A B
  have hPinvs : (A + B).pinv = A.pinv + B.pinv := by
    have h := pinv_sum_eq_sum_pinv C
      (fun k k' hk ↦ by cases k <;> cases k' <;> first | exact absurd rfl hk | exact h3 | exact h4)
      (fun k k' hk ↦ by cases k <;> cases k' <;> first | exact absurd rfl hk | exact h1 | exact h2)
    simpa only [Fintype.sum_bool, C, Bool.cond_true, Bool.cond_false] using h
  refine ⟨h1, h2, h3, h4, hPinvs, fun hrq ↦ ?_⟩
  let i0 : Fin n := ⟨A.rank, lt_of_lt_of_le hrq hq'n⟩
  have hE_ne : E * Eᴴ ≠ 0 := fun h0 ↦ by
    have hii := congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 ↦ M i0 i0) h0
    rw [hE_herm.eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.zero_apply,
      dite_eq_left ⟨le_rfl, hrq⟩, ← RCLike.ofReal_mul] at hii
    have hk : i0.1 - A.rank < q' - A.rank := by dsimp [i0]; omega
    exact (mul_pos (he ⟨i0.1 - A.rank, hk⟩) (he ⟨i0.1 - A.rank, hk⟩)).ne'
      (RCLike.ofReal_eq_zero.mp hii)
  have hBB' : B * Bᴴ ≠ 0 := fun h0 ↦ hE_ne <| by
    calc E * Eᴴ = (D.Uᴴ * D.U) * E * (D.Vᴴ * D.V) * Eᴴ * (D.Uᴴ * D.U) := by
            rw [hSVD.conjTranspose_mul_left, hSVD.conjTranspose_mul_right, Matrix.one_mul,
              Matrix.mul_one, Matrix.mul_one]
      _ = D.Uᴴ * (B * Bᴴ) * D.U := by
            simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hB'B : Bᴴ * B ≠ 0 := fun h0 ↦ hE_ne <| by
    calc E * Eᴴ = (D.Vᴴ * D.V) * Eᴴ * (D.Uᴴ * D.U) * E * (D.Vᴴ * D.V) := by
            rw [hSVD.conjTranspose_mul_left, hSVD.conjTranspose_mul_right, hE_herm.eq,
              Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      _ = D.Vᴴ * (Bᴴ * B) * D.V := by
            simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  exact ⟨hBB', hB'B, by rwa [hAB', zero_add], by rwa [hB'A, zero_add]⟩

/-- Concrete `2 × 2` real witness for Remark 3.6 showing Sivakumar (2020)'s conditions are not
necessary. -/
theorem exists_pinv_add_eq_and_sivakumar_ne_zero_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      (A + B).pinv = A.pinv + B.pinv ∧ A * Bᴴ + B * Bᴴ ≠ 0 ∧ Bᴴ * A + Bᴴ * B ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  have hAA : A * A = A := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
  have hBB : B * B = B := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
  have hAh : A.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ star_trivial _
  have hBh : B.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ star_trivial _
  have hA : A.pinv = A := Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr <|
    Matrix.isMoorePenroseInverse_iff.mpr ⟨by rw [hAA, hAA], by rw [hAA, hAA],
      by rw [hAA]; exact hAh, by rw [hAA]; exact hAh⟩
  have hB : B.pinv = B := Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr <|
    Matrix.isMoorePenroseInverse_iff.mpr ⟨by rw [hBB, hBB], by rw [hBB, hBB],
      by rw [hBB]; exact hBh, by rw [hBB]; exact hBh⟩
  have hAB1 : A + B = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  have hAB0 : A * B = 0 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hBA0 : B * A = 0 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hBne : B ≠ 0 := fun h0 ↦ by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h0; simp [B] at h11
  refine ⟨A, B, by rw [hAB1, Matrix.pinv_one, hA, hB, hAB1],
    by rw [hBh.eq, hAB0, hBB, zero_add]; exact hBne,
    by rw [hBh.eq, hBA0, hBB, zero_add]; exact hBne⟩

private lemma range_smul_mulVecLin {m n : Type*} [Fintype n] {c : 𝕜} (hc : c ≠ 0)
    (M : Matrix m n 𝕜) :
    LinearMap.range (c • M).mulVecLin = LinearMap.range M.mulVecLin := by
  ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨c • x, by simpa only [Matrix.mulVec_smul] using hx⟩,
    fun ⟨x, hx⟩ ↦
      ⟨c⁻¹ • x, by rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hx]⟩⟩

private lemma ker_smul_mulVecLin {m n : Type*} [Fintype n] {c : 𝕜} (hc : c ≠ 0)
    (M : Matrix m n 𝕜) :
    LinearMap.ker (c • M).mulVecLin = LinearMap.ker M.mulVecLin := by
  ext x; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.smul_mulVec, smul_eq_zero]
  exact or_iff_right hc

/-- Remark 3.7 (`R Theorem T MPI expression sum conditions not necessary`, `main.tex:931-949`):
if `α, β, γ : ℂ` are nonzero with `(α + β + γ)⁻¹ = α⁻¹ + β⁻¹ + γ⁻¹` and `M : Matrix m n ℂ`, then
`A = α • M`, `B = β • M`, `C = γ • M` satisfy `(A + B + C)† = A† + B† + C†` while sharing
identical ranges, kernels, adjoint ranges, and adjoint kernels. -/
theorem pinv_add_three_smul_eq_sum_pinv_of_inv_add {m n : Type*} [Fintype m] [Fintype n]
    {α β γ : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hinv : (α + β + γ)⁻¹ = α⁻¹ + β⁻¹ + γ⁻¹) (M : Matrix m n ℂ) :
    let A := α • M
    let B := β • M
    let C := γ • M
    (A + B + C).pinv = A.pinv + B.pinv + C.pinv ∧
      LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin ∧
      LinearMap.range B.mulVecLin = LinearMap.range C.mulVecLin ∧
      LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin ∧
      LinearMap.ker B.mulVecLin = LinearMap.ker C.mulVecLin ∧
      LinearMap.range Aᴴ.mulVecLin = LinearMap.range Bᴴ.mulVecLin ∧
      LinearMap.range Bᴴ.mulVecLin = LinearMap.range Cᴴ.mulVecLin ∧
      LinearMap.ker Aᴴ.mulVecLin = LinearMap.ker Bᴴ.mulVecLin ∧
      LinearMap.ker Bᴴ.mulVecLin = LinearMap.ker Cᴴ.mulVecLin := by
  intro A B C
  have hsum : A + B + C = (α + β + γ) • M := by simp only [A, B, C, add_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum, pinv_smul, hinv, add_smul, add_smul, ← pinv_smul α M, ← pinv_smul β M,
      ← pinv_smul γ M]
  · rw [range_smul_mulVecLin hα, range_smul_mulVecLin hβ]
  · rw [range_smul_mulVecLin hβ, range_smul_mulVecLin hγ]
  · rw [ker_smul_mulVecLin hα, ker_smul_mulVecLin hβ]
  · rw [ker_smul_mulVecLin hβ, ker_smul_mulVecLin hγ]
  · simp only [A, B, Matrix.conjTranspose_smul]
    rw [range_smul_mulVecLin (star_ne_zero.mpr hα), range_smul_mulVecLin (star_ne_zero.mpr hβ)]
  · simp only [B, C, Matrix.conjTranspose_smul]
    rw [range_smul_mulVecLin (star_ne_zero.mpr hβ), range_smul_mulVecLin (star_ne_zero.mpr hγ)]
  · simp only [A, B, Matrix.conjTranspose_smul]
    rw [ker_smul_mulVecLin (star_ne_zero.mpr hα), ker_smul_mulVecLin (star_ne_zero.mpr hβ)]
  · simp only [B, C, Matrix.conjTranspose_smul]
    rw [ker_smul_mulVecLin (star_ne_zero.mpr hβ), ker_smul_mulVecLin (star_ne_zero.mpr hγ)]

/-- Concrete SVD specialization of Remark 3.7 with `α = β = -γ` (`γ ≠ 0`) and
`A = V * Σ_α * Wᴴ`, `B = V * Σ_β * Wᴴ`, `C = V * Σ_γ * Wᴴ`. -/
theorem pinv_add_three_svd_neg_witness {m n r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (hrn : r ≤ n)
    (V : Matrix (Fin m) (Fin m) ℂ) (W : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin m) ℂ) (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {γ : ℂ} (hγ : γ ≠ 0) :
    let Sdiag : ℂ → Matrix (Fin m) (Fin n) ℂ := fun c ↦
      Matrix.of fun i j ↦ if i.1 = j.1 ∧ i.1 < r then c else 0
    let A := V * Sdiag (-γ) * Wᴴ
    let B := V * Sdiag (-γ) * Wᴴ
    let C := V * Sdiag γ * Wᴴ
    A ≠ 0 ∧ (A + B + C).pinv = A.pinv + B.pinv + C.pinv ∧
      LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin ∧
      LinearMap.range B.mulVecLin = LinearMap.range C.mulVecLin ∧
      LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin ∧
      LinearMap.ker B.mulVecLin = LinearMap.ker C.mulVecLin ∧
      LinearMap.range Aᴴ.mulVecLin = LinearMap.range Bᴴ.mulVecLin ∧
      LinearMap.range Bᴴ.mulVecLin = LinearMap.range Cᴴ.mulVecLin ∧
      LinearMap.ker Aᴴ.mulVecLin = LinearMap.ker Bᴴ.mulVecLin ∧
      LinearMap.ker Bᴴ.mulVecLin = LinearMap.ker Cᴴ.mulVecLin := by
  intro Sdiag A B C
  let S0 := Sdiag 1
  let M := V * S0 * Wᴴ
  have hdiag : ∀ c : ℂ, Sdiag c = c • S0 := fun c ↦ by
    ext i j
    simp only [Sdiag, S0, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hAeq : A = (-γ) • M := by simp [A, M, hdiag]
  have hCeq : C = γ • M := by simp [C, M, hdiag]
  have hinv : (-γ + -γ + γ)⁻¹ = (-γ)⁻¹ + (-γ)⁻¹ + γ⁻¹ := by
    rw [show (-γ + -γ + γ : ℂ) = -γ by ring, inv_neg]; ring
  have h := pinv_add_three_smul_eq_sum_pinv_of_inv_add (neg_ne_zero.mpr hγ) (neg_ne_zero.mpr hγ)
    hγ hinv M
  dsimp only at h
  have hSne : S0 ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun X : Matrix (Fin m) (Fin n) ℂ ↦
      X ⟨0, lt_of_lt_of_le (Nat.succ_le_iff.mp hr) hrm⟩
        ⟨0, lt_of_lt_of_le (Nat.succ_le_iff.mp hr) hrn⟩) h0
    simp [S0, Sdiag, Nat.succ_le_iff.mp hr] at h00
  have hMne : M ≠ 0 := fun h0 ↦ hSne <| by
    have hV' : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hV
    have hW' : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff').mp hW
    calc S0 = (Vᴴ * V) * S0 * (Wᴴ * W) := by rw [hV', hW', Matrix.one_mul, Matrix.mul_one]
      _ = Vᴴ * M * W := by simp only [M, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hAne : A ≠ 0 := by rw [hAeq, smul_ne_zero_iff]; exact ⟨neg_ne_zero.mpr hγ, hMne⟩
  rw [← hAeq, ← hCeq] at h
  exact ⟨hAne, h⟩

/-- Remark 3.7 algebraic identity (`main.tex:951-952`): for nonzero `α, β : ℂ` with `α + β ≠ 0`,
`(α + β)⁻¹ = α⁻¹ + β⁻¹ ↔ α ^ 2 + α * β + β ^ 2 = 0`. -/
theorem inv_add_eq_add_inv_iff_sq_add_mul_add_sq {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαβ : α + β ≠ 0) :
    (α + β)⁻¹ = α⁻¹ + β⁻¹ ↔ α ^ 2 + α * β + β ^ 2 = 0 := by
  constructor
  · intro h
    have hmul := congrArg (· * (α * β * (α + β))) h
    field_simp [hα, hβ, hαβ] at hmul
    linear_combination -hmul
  · intro h
    field_simp [hα, hβ, hαβ]
    linear_combination -h

/-- Remark 3.7 root characterization (`main.tex:952-953`):
`α ^ 2 + α * β + β ^ 2 = 0 ↔ α = ((-1 + I √3) / 2) * β ∨ α = ((-1 - I √3) / 2) * β`. -/
theorem sq_add_mul_add_sq_eq_zero_iff (α β : ℂ) :
    α ^ 2 + α * β + β ^ 2 = 0 ↔
      α = ((-1 + Complex.I * Real.sqrt 3) / 2) * β ∨
        α = ((-1 - Complex.I * Real.sqrt 3) / 2) * β := by
  have hsqrt : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hfac : α ^ 2 + α * β + β ^ 2 =
      (α - ((-1 + Complex.I * Real.sqrt 3) / 2) * β) *
        (α - ((-1 - Complex.I * Real.sqrt 3) / 2) * β) := by
    calc α ^ 2 + α * β + β ^ 2
        = α ^ 2 + α * β + (1 - (-3 : ℂ)) / 4 * β ^ 2 := by ring
      _ = α ^ 2 + α * β + (1 - Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 * β ^ 2 := by
          rw [Complex.I_sq, hsqrt]; ring
      _ = _ := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Remark 3.7 real impossibility (`main.tex:953-954`): for nonzero real numbers `α, β` with
`α + β ≠ 0`, `(α + β)⁻¹ ≠ α⁻¹ + β⁻¹`. -/
theorem inv_add_ne_add_inv_of_real {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α + β ≠ 0) :
    (α + β)⁻¹ ≠ α⁻¹ + β⁻¹ := by
  intro h
  have hmul := congrArg (· * (α * β * (α + β))) h
  field_simp [hα, hβ, hαβ] at hmul
  have hquad : α ^ 2 + α * β + β ^ 2 = 0 := by linear_combination -hmul
  have hpos : 0 < (α + β / 2) ^ 2 + 3 / 4 * β ^ 2 := by
    nlinarith [sq_nonneg (α + β / 2), sq_pos_iff.mpr hβ]
  linarith

end SVDAndNecessityRemarks

end Papers.arxiv_2112_10856
