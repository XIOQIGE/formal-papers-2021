module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Gordon, Kevin Shu, "On the
   computational equivalence of co-NP refutations of a matrix being a P-matrix",
   arXiv:2110.05644, https://arxiv.org/abs/2110.05644. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2110_05644.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for P-matrix refutation witnesses (`arXiv:2110.05644`)

Formalizes the foundational identities and lemmas from Section 1 (`Preliminaries`, `main.tex`
lines 627–767) of Spencer Gordon and Kevin Shu, *"On the computational equivalence of co-NP
refutations of a matrix being a P-matrix"* (`arXiv:2110.05644`).

## Main results

* `det_complementaryMatrix`: `det(𝒞(α, M)) = (-1)^|α| * det(M|_α)` (`main.tex` L660–671).
* `isNondegenerateMatrix_iff_forall_det_complementaryMatrix_ne_zero`: Lemma 1
  (`lem:nondegenerate`, `main.tex` L651–673).
* `inv_diag_eq_principalMinor_erase_div_det`: `(M⁻¹)_{ii} = det(M|_{[n]\setminus\{i\}}) / det(M)`.
* `principalMinor_mul_complementaryMatrix_inv_adjacent`: Cramer's rule ratio identity for
  adjacent subsets `β = α ∆ {i}` (`main.tex` L765, L945–971, L1087).
* `adjacent_opposite_signs_of_isPMatrix`: P-matrix adjacent edge orientation (`main.tex` L765).
* `exists_lcp_support_iff`: correspondence between `LCP(M, q)` solutions with prescribed support
  and nonnegativity of `𝒞(α, M)⁻¹ *ᵥ q` (`main.tex` L751–761).
* `pv3_literal_counterexample_identity`: counterexample showing the unguarded literal `(PV3)`
  predicate at `main.tex` L696 holds for the P-matrix `I₂` with `q = 0`.
-/

public section

namespace Papers.arxiv_2110_05644

open Matrix

section ComplementaryMatrixDet

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Determinant of a complementary cone matrix (`main.tex` L660–671):
`det(𝒞(α, M)) = (-1)^|α| * det(M|_α)`. -/
theorem det_complementaryMatrix (α : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) R) :
    (complementaryMatrix α M).det = (-1 : R) ^ α.card * M.principalMinor α := by
  let e : ↥α ⊕ ↥αᶜ ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl ↥α)
      (Equiv.subtypeEquivRight fun i ↦ Finset.mem_compl)).trans
      (Equiv.sumCompl (· ∈ α))
  have hsub : (complementaryMatrix α M).submatrix e e =
      Matrix.fromBlocks (-M.submatrix (Subtype.val : ↥α → Fin n) Subtype.val) 0
        (-M.submatrix (Subtype.val : ↥αᶜ → Fin n) (Subtype.val : ↥α → Fin n)) 1 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [e, complementaryMatrix_apply, j.2]
      | inr j =>
        have hj : j.1 ∉ α := Finset.mem_compl.mp j.2
        have hne : i.1 ≠ j.1 := fun h ↦ hj (h ▸ i.2)
        simp [e, complementaryMatrix_apply, hj, hne]
    | inr i =>
      cases j with
      | inl j =>
        simp [e, complementaryMatrix_apply, j.2]
      | inr j =>
        have hj : j.1 ∉ α := Finset.mem_compl.mp j.2
        by_cases hij : i = j
        · subst hij
          simp [e, complementaryMatrix_apply, hj]
        · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
          simp [e, complementaryMatrix_apply, hj, hne, hij]
  have hdet : (complementaryMatrix α M).det = ((complementaryMatrix α M).submatrix e e).det :=
    (Matrix.det_submatrix_equiv_self e (complementaryMatrix α M)).symm
  rw [hdet, hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, Matrix.det_neg,
    Fintype.card_coe, Matrix.principalMinor_def]

/-- **Lemma 1 (`lem:nondegenerate`, `main.tex` L651–673)**: a matrix `M` is non-degenerate if
and only if `det(𝒞(α, M)) ≠ 0` for every `α ⊆ [n]`. -/
theorem isNondegenerateMatrix_iff_forall_det_complementaryMatrix_ne_zero
    (M : Matrix (Fin n) (Fin n) R) :
    IsNondegenerateMatrix M ↔ ∀ α : Finset (Fin n), (complementaryMatrix α M).det ≠ 0 := by
  constructor
  · intro hM α hzero
    rw [det_complementaryMatrix] at hzero
    have hpow : IsUnit ((-1 : R) ^ α.card) := isUnit_one.neg.pow α.card
    exact hM α ((hpow.mul_right_eq_zero).mp hzero)
  · intro hC α hzero
    have h := hC α
    rw [det_complementaryMatrix, hzero, mul_zero] at h
    exact h rfl

/-- Updating column `i` of `M` by `e_i` has determinant equal to the principal minor on
`univ.erase i`. -/
theorem det_updateCol_single (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (M.updateCol i (Pi.single i 1)).det = M.principalMinor (Finset.univ.erase i) := by
  let α : Finset (Fin n) := Finset.univ.erase i
  let e : ↥α ⊕ Unit ≃ Fin n :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ i)
      invFun := fun k ↦ if hk : k = i then Sum.inr () else Sum.inl ⟨k, by simp [α, hk]⟩
      left_inv := by
        rintro (⟨k, hk⟩ | ⟨⟩)
        · have hne : k ≠ i := (Finset.mem_erase.mp hk).1
          simp [hne]
        · simp
      right_inv := by
        intro k
        by_cases hk : k = i <;> simp [hk] }
  have hsub : (M.updateCol i (Pi.single i 1)).submatrix e e =
      Matrix.fromBlocks (M.submatrix (Subtype.val : ↥α → Fin n) Subtype.val) 0
        (Matrix.of fun (_ : Unit) (j : ↥α) ↦ M i j.1) 1 := by
    ext r c
    cases r with
    | inl r =>
      have hr : r.1 ≠ i := (Finset.mem_erase.mp r.2).1
      cases c with
      | inl c =>
        have hc : c.1 ≠ i := (Finset.mem_erase.mp c.2).1
        simp [e, hc]
      | inr c =>
        simp [e, hr]
    | inr r =>
      cases c with
      | inl c =>
        have hc : c.1 ≠ i := (Finset.mem_erase.mp c.2).1
        simp [e, hc]
      | inr c =>
        simp [e]
  rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    mul_one, Matrix.principalMinor_def]

/-- Signature matrices satisfy `D * D = 1`. -/
theorem isSignatureMatrix_mul_self {D : Matrix (Fin n) (Fin n) R} (hD : IsSignatureMatrix D) :
    D * D = 1 := by
  rcases hD with ⟨d, hd, rfl⟩
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  rcases hd i with h | h <;> simp [h]

/-- Conjugating a matrix by a signature matrix preserves every principal minor
(`main.tex` L816–817). -/
theorem principalMinor_conj_signatureMatrix {D : Matrix (Fin n) (Fin n) R}
    (hD : IsSignatureMatrix D) (M : Matrix (Fin n) (Fin n) R) (α : Finset (Fin n)) :
    (D * M * D).principalMinor α = M.principalMinor α := by
  rcases hD with ⟨d, hd, rfl⟩
  rw [Matrix.principalMinor_def, Matrix.principalMinor_def]
  have hsub : (Matrix.diagonal d * M * Matrix.diagonal d).submatrix
      (Subtype.val : ↥α → Fin n) Subtype.val =
      Matrix.diagonal (d ∘ Subtype.val) * M.submatrix Subtype.val Subtype.val *
        Matrix.diagonal (d ∘ Subtype.val) := by
    ext i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ i : ↥α, d i.1) * (∏ i : ↥α, d i.1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rcases hd i.1 with h | h <;> simp [h]
  calc
    (∏ i : ↥α, d i.1) * (M.submatrix Subtype.val Subtype.val).det * (∏ i : ↥α, d i.1)
      = ((∏ i : ↥α, d i.1) * (∏ i : ↥α, d i.1)) *
          (M.submatrix Subtype.val Subtype.val).det := by ring
    _ = (M.submatrix Subtype.val Subtype.val).det := by rw [hprod, one_mul]

/-- Complementary cone matrix commutes with signature-matrix conjugation (`main.tex` L1063–1066):
`𝒞(α, D M D) = D * 𝒞(α, M) * D`. -/
theorem complementaryMatrix_conj_signatureMatrix {D : Matrix (Fin n) (Fin n) R}
    (hD : IsSignatureMatrix D) (α : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) R) :
    complementaryMatrix α (D * M * D) = D * complementaryMatrix α M * D := by
  rcases hD with ⟨d, hd, rfl⟩
  ext i j
  by_cases hj : j ∈ α
  · simp [complementaryMatrix_apply, hj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  · by_cases hij : i = j
    · subst hij
      rcases hd i with h | h <;> simp [complementaryMatrix_apply, hj, h]
    · simp [complementaryMatrix_apply, hj, hij, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Updating column `i` of `𝒞(α, M)` and `𝒞(α ∆ {i}, M)` with the same vector `q` yields the
exact same matrix (`main.tex` L948–962). -/
theorem complementaryMatrix_updateCol_symmDiff_singleton (α : Finset (Fin n))
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) (q : Fin n → R) :
    (complementaryMatrix α M).updateCol i q =
      (complementaryMatrix (symmDiff α {i}) M).updateCol i q := by
  ext r c
  by_cases hci : c = i
  · subst hci
    simp
  · have hmem : c ∈ symmDiff α {i} ↔ c ∈ α := by
      simp [Finset.mem_symmDiff, hci]
    simp [hci, complementaryMatrix_apply, hmem]

/-- A vector `w` with `w i = 0` satisfies `𝒞(α ∆ {i}, M) *ᵥ w = 𝒞(α, M) *ᵥ w`
(`main.tex` L1116). -/
theorem complementaryMatrix_symmDiff_singleton_mulVec_of_zero (α : Finset (Fin n))
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) {w : Fin n → R} (hw : w i = 0) :
    complementaryMatrix (symmDiff α {i}) M *ᵥ w = complementaryMatrix α M *ᵥ w := by
  ext r
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hci : c = i
  · subst hci; simp [hw]
  · have hmem : c ∈ symmDiff α {i} ↔ c ∈ α := by simp [Finset.mem_symmDiff, hci]
    simp [complementaryMatrix_apply, hmem]

/-- Evaluating `𝒞(α, M) *ᵥ e_j` gives `-M_{• j}` if `j ∈ α` and `e_j` if `j ∉ α`. -/
theorem complementaryMatrix_mulVec_single (α : Finset (Fin n))
    (M : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    complementaryMatrix α M *ᵥ Pi.single j 1 =
      fun i ↦ if j ∈ α then -M i j else if i = j then 1 else 0 := by
  ext i
  simp [Matrix.mulVec_single, complementaryMatrix_apply]

end ComplementaryMatrixDet

section FieldIdentities

variable {n : ℕ} {K : Type*} [Field K]

/-- Cramer's rule coordinate formula for `A⁻¹ *ᵥ b` when `A.det ≠ 0`. -/
theorem inv_mulVec_apply_eq_det_updateCol_div {A : Matrix (Fin n) (Fin n) K}
    (hA : A.det ≠ 0) (b : Fin n → K) (i : Fin n) :
    (A⁻¹ *ᵥ b) i = (A.updateCol i b).det / A.det := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hcram : A *ᵥ (A.det⁻¹ • Matrix.cramer A b) = b := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hA, one_smul]
  have heq : A⁻¹ *ᵥ b = A.det⁻¹ • Matrix.cramer A b := by
    calc
      A⁻¹ *ᵥ b = A⁻¹ *ᵥ (A *ᵥ (A.det⁻¹ • Matrix.cramer A b)) := by rw [hcram]
      _ = (A⁻¹ * A) *ᵥ (A.det⁻¹ • Matrix.cramer A b) := by rw [Matrix.mulVec_mulVec]
      _ = 1 *ᵥ (A.det⁻¹ • Matrix.cramer A b) := by rw [Matrix.nonsing_inv_mul A hunit]
      _ = A.det⁻¹ • Matrix.cramer A b := Matrix.one_mulVec _
  rw [heq, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, div_eq_inv_mul]

/-- Diagonal entries of `M⁻¹` equal `det(M|_{[n]\setminus\{i\}}) / det(M)`. -/
theorem inv_diag_eq_principalMinor_erase_div_det {M : Matrix (Fin n) (Fin n) K}
    (hM : M.det ≠ 0) (i : Fin n) :
    M⁻¹ i i = M.principalMinor (Finset.univ.erase i) / M.det := by
  have h1 : M⁻¹ i i = (M⁻¹ *ᵥ Pi.single i 1) i := by
    simp [Matrix.mulVec_single]
  rw [h1, inv_mulVec_apply_eq_det_updateCol_div hM, det_updateCol_single]

/-- Parity sign relation between `α` and `α ∆ {i}`: `(-1)^|α ∆ {i}| = -((-1)^|α|)`. -/
theorem neg_one_pow_card_symmDiff_singleton (α : Finset (Fin n)) (i : Fin n) :
    (-1 : K) ^ (symmDiff α {i}).card = -((-1 : K) ^ α.card) := by
  by_cases hi : i ∈ α
  · have hsd : symmDiff α {i} = α.erase i := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [Finset.mem_symmDiff, hi]
      · simp [Finset.mem_symmDiff, hji]
    rw [hsd]
    have hcard : (α.erase i).card + 1 = α.card := Finset.card_erase_add_one hi
    rw [← hcard, pow_succ]
    ring
  · have hsd : symmDiff α {i} = insert i α := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [Finset.mem_symmDiff, hi]
      · simp [Finset.mem_symmDiff, hji]
    rw [hsd, Finset.card_insert_of_notMem hi, pow_succ]
    ring

/-- **Adjacent Cramer's rule identity** (`main.tex` L765, L945–971, L1087): for adjacent subsets
`β = α ∆ {i}` with invertible `𝒞(α, M)` and `𝒞(β, M)`,
`det(M|_α) * (𝒞(α, M)⁻¹ *ᵥ q)_i = -det(M|_β) * (𝒞(β, M)⁻¹ *ᵥ q)_i`. -/
theorem principalMinor_mul_complementaryMatrix_inv_adjacent (α : Finset (Fin n))
    (M : Matrix (Fin n) (Fin n) K) (i : Fin n) (q : Fin n → K)
    (hα : (complementaryMatrix α M).det ≠ 0)
    (hβ : (complementaryMatrix (symmDiff α {i}) M).det ≠ 0) :
    M.principalMinor α * ((complementaryMatrix α M)⁻¹ *ᵥ q) i =
      -M.principalMinor (symmDiff α {i}) *
        ((complementaryMatrix (symmDiff α {i}) M)⁻¹ *ᵥ q) i := by
  have h1 : (complementaryMatrix α M).det * ((complementaryMatrix α M)⁻¹ *ᵥ q) i =
      ((complementaryMatrix α M).updateCol i q).det := by
    rw [inv_mulVec_apply_eq_det_updateCol_div hα, mul_div_cancel₀ _ hα]
  have h2 : (complementaryMatrix (symmDiff α {i}) M).det *
      ((complementaryMatrix (symmDiff α {i}) M)⁻¹ *ᵥ q) i =
      ((complementaryMatrix (symmDiff α {i}) M).updateCol i q).det := by
    rw [inv_mulVec_apply_eq_det_updateCol_div hβ, mul_div_cancel₀ _ hβ]
  have heq : (complementaryMatrix α M).det * ((complementaryMatrix α M)⁻¹ *ᵥ q) i =
      (complementaryMatrix (symmDiff α {i}) M).det *
        ((complementaryMatrix (symmDiff α {i}) M)⁻¹ *ᵥ q) i := by
    rw [h1, h2, complementaryMatrix_updateCol_symmDiff_singleton]
  rw [det_complementaryMatrix, det_complementaryMatrix,
    neg_one_pow_card_symmDiff_singleton] at heq
  have hpow : (-1 : K) ^ α.card ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hpow
  calc
    (-1 : K) ^ α.card * (M.principalMinor α * ((complementaryMatrix α M)⁻¹ *ᵥ q) i)
      = (-1 : K) ^ α.card * M.principalMinor α * ((complementaryMatrix α M)⁻¹ *ᵥ q) i := by ring
    _ = -((-1 : K) ^ α.card) * M.principalMinor (symmDiff α {i}) *
          ((complementaryMatrix (symmDiff α {i}) M)⁻¹ *ᵥ q) i := heq
    _ = (-1 : K) ^ α.card * (-M.principalMinor (symmDiff α {i}) *
          ((complementaryMatrix (symmDiff α {i}) M)⁻¹ *ᵥ q) i) := by ring

/-- Inverse of `𝒞(α, D M D)` applied to `D *ᵥ q` equals `D *ᵥ (𝒞(α, M)⁻¹ *ᵥ q)` for a
signature matrix `D` (`main.tex` L1071–1074). -/
theorem complementaryMatrix_conj_signatureMatrix_inv_mulVec {D : Matrix (Fin n) (Fin n) K}
    (hD : IsSignatureMatrix D) (α : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) K)
    (q : Fin n → K) (hα : (complementaryMatrix α M).det ≠ 0) :
    (complementaryMatrix α (D * M * D))⁻¹ *ᵥ (D *ᵥ q) =
      D *ᵥ ((complementaryMatrix α M)⁻¹ *ᵥ q) := by
  have hDD : D * D = 1 := isSignatureMatrix_mul_self hD
  have hdetD : IsUnit D.det := by
    have hmul : D.det * D.det = 1 := by rw [← Matrix.det_mul, hDD, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨D.det, hmul⟩
  have hdetC : IsUnit (complementaryMatrix α M).det := isUnit_iff_ne_zero.mpr hα
  have hdetDCD : IsUnit (complementaryMatrix α (D * M * D)).det := by
    rw [complementaryMatrix_conj_signatureMatrix hD, Matrix.det_mul, Matrix.det_mul]
    exact (hdetD.mul hdetC).mul hdetD
  have hmul : complementaryMatrix α (D * M * D) *ᵥ (D *ᵥ ((complementaryMatrix α M)⁻¹ *ᵥ q)) =
      D *ᵥ q := by
    rw [complementaryMatrix_conj_signatureMatrix hD, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hmat : D * complementaryMatrix α M * D * D * (complementaryMatrix α M)⁻¹ = D := by
      calc
        D * complementaryMatrix α M * D * D * (complementaryMatrix α M)⁻¹
          = D * complementaryMatrix α M * (D * D) * (complementaryMatrix α M)⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = D * (complementaryMatrix α M * (complementaryMatrix α M)⁻¹) := by
            rw [hDD, Matrix.mul_one, Matrix.mul_assoc]
        _ = D := by rw [Matrix.mul_nonsing_inv _ hdetC, Matrix.mul_one]
    rw [hmat]
  calc
    (complementaryMatrix α (D * M * D))⁻¹ *ᵥ (D *ᵥ q)
      = (complementaryMatrix α (D * M * D))⁻¹ *ᵥ
          (complementaryMatrix α (D * M * D) *ᵥ (D *ᵥ ((complementaryMatrix α M)⁻¹ *ᵥ q))) := by
        rw [hmul]
    _ = ((complementaryMatrix α (D * M * D))⁻¹ * complementaryMatrix α (D * M * D)) *ᵥ
          (D *ᵥ ((complementaryMatrix α M)⁻¹ *ᵥ q)) := by rw [Matrix.mulVec_mulVec]
    _ = D *ᵥ ((complementaryMatrix α M)⁻¹ *ᵥ q) := by
        rw [Matrix.nonsing_inv_mul _ hdetDCD, Matrix.one_mulVec]

end FieldIdentities

section LinearOrderFieldResults

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K]

/-- Every P-matrix is non-degenerate (`main.tex` L648–657). -/
theorem IsPMatrix.isNondegenerateMatrix {M : Matrix (Fin n) (Fin n) K} (hM : IsPMatrix M) :
    IsNondegenerateMatrix M :=
  fun α ↦ ne_of_gt (hM α)

/-- Every P-matrix has strictly positive determinant. -/
theorem IsPMatrix.det_pos {M : Matrix (Fin n) (Fin n) K} (hM : IsPMatrix M) :
    0 < M.det := by
  have h := hM Finset.univ
  rw [Matrix.principalMinor_def] at h
  let e : ↥(Finset.univ : Finset (Fin n)) ≃ Fin n := Equiv.subtypeUnivEquiv Finset.mem_univ
  have heq : M.submatrix (Subtype.val : ↥(Finset.univ : Finset (Fin n)) → Fin n) Subtype.val =
      M.submatrix e e := rfl
  rwa [heq, Matrix.det_submatrix_equiv_self] at h

/-- Equivalence between `outmap` bit equality and positive-coordinate equivalence. -/
theorem outmap_eq_iff (q : Fin n → K) (α β : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) K)
    (i : Fin n) :
    outmap q α M i = outmap q β M i ↔
      (0 < ((complementaryMatrix α M)⁻¹ *ᵥ q) i ↔
        0 < ((complementaryMatrix β M)⁻¹ *ᵥ q) i) := by
  simp only [outmap_apply]
  split_ifs with h1 h2 h2 <;> simp [h1, h2]

/-- Equivalence between the `(ZMod 2)^n` coordinatewise intersection formulation of the USO
violation (`main.tex` L696) and matching `outmap` entries on `α ∆ β`. -/
theorem uso_violation_zmod_iff (q : Fin n → K) (α β : Finset (Fin n))
    (M : Matrix (Fin n) (Fin n) K) :
    (∀ i : Fin n, (charVec α i + charVec β i) * (outmap q α M i + outmap q β M i) = 0) ↔
      ∀ i ∈ symmDiff α β, outmap q α M i = outmap q β M i := by
  have hchar : ∀ i : Fin n,
      charVec α i + charVec β i = if i ∈ symmDiff α β then 1 else 0 := by
    intro i
    simp only [charVec_apply, Finset.mem_symmDiff]
    by_cases hα : i ∈ α <;> by_cases hβ : i ∈ β <;>
      simp only [hα, hβ, ↓reduceIte, not_true_eq_false, not_false_eq_true,
        and_true, and_false, or_true, or_false]
    · decide
    · decide
    · decide
    · decide
  have hout : ∀ i : Fin n,
      outmap q α M i + outmap q β M i = 0 ↔ outmap q α M i = outmap q β M i := by
    intro i
    simp only [outmap_apply]
    split_ifs <;> decide
  constructor
  · intro h i hi
    have hi' := h i
    rw [hchar i, ite_eq_left hi, one_mul] at hi'
    exact (hout i).mp hi'
  · intro h i
    rw [hchar i]
    split_ifs with hi
    · rw [one_mul]
      exact (hout i).mpr (h i hi)
    · rw [zero_mul]

/-- **LCP support correspondence (`main.tex` L751–761)**: when `𝒞(α, M)` is invertible,
`LCP(M, q)` has a solution `(w, z)` with `supp(z) ⊆ α` and `supp(w) ⊆ αᶜ` if and only if
`𝒞(α, M)⁻¹ *ᵥ q` is entrywise nonnegative. -/
theorem exists_lcp_support_iff {M : Matrix (Fin n) (Fin n) K} {q : Fin n → K}
    {α : Finset (Fin n)} (hα : (complementaryMatrix α M).det ≠ 0) :
    (∃ w z : Fin n → K, IsLCPSolution M q w z ∧
      (∀ i ∈ α, w i = 0) ∧ (∀ i ∉ α, z i = 0)) ↔
      ∀ i : Fin n, 0 ≤ ((complementaryMatrix α M)⁻¹ *ᵥ q) i := by
  have hunit : IsUnit (complementaryMatrix α M).det := isUnit_iff_ne_zero.mpr hα
  constructor
  · rintro ⟨w, z, ⟨heq, hw, hz, _⟩, hw0, hz0⟩
    let v : Fin n → K := fun i ↦ if i ∈ α then z i else w i
    have hCv : complementaryMatrix α M *ᵥ v = q := by
      rw [← heq]
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, complementaryMatrix_apply, v]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      calc
        ∑ j : Fin n, (if j ∈ α then -M i j else if i = j then 1 else 0) *
            (if j ∈ α then z j else w j)
          = ∑ j : Fin n, ((if j ∉ α then (if i = j then 1 else 0) * w j else 0) +
              (if j ∈ α then -(M i j * z j) else 0)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j ∈ α <;> simp [hj]
        _ = (∑ j : Fin n, if j ∉ α then (if i = j then 1 else 0) * w j else 0) +
            (∑ j : Fin n, if j ∈ α then -(M i j * z j) else 0) := Finset.sum_add_distrib
        _ = w i + ∑ j : Fin n, -(M i j * z j) := by
            congr 1
            · rw [Finset.sum_eq_single i]
              · by_cases hi : i ∈ α
                · simp [hi, hw0 i hi]
                · simp [hi]
              · intro j _ hji
                simp [Ne.symm hji]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hj : j ∈ α
              · simp [hj]
              · simp [hj, hz0 j hj]
    have hv : (complementaryMatrix α M)⁻¹ *ᵥ q = v := by
      rw [← hCv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    rw [hv]
    intro i
    by_cases hi : i ∈ α <;> simp [v, hi, hw i, hz i]
  · intro hnonneg
    set v := (complementaryMatrix α M)⁻¹ *ᵥ q
    let w : Fin n → K := fun i ↦ if i ∈ α then 0 else v i
    let z : Fin n → K := fun i ↦ if i ∈ α then v i else 0
    refine ⟨w, z, ⟨?_, ?_, ?_, ?_⟩, fun i hi ↦ by simp [w, hi], fun i hi ↦ by simp [z, hi]⟩
    · have hCv : complementaryMatrix α M *ᵥ v = q := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
      rw [← hCv]
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, complementaryMatrix_apply, w, z]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      symm
      calc
        ∑ j : Fin n, (if j ∈ α then -M i j else if i = j then 1 else 0) * v j
          = ∑ j : Fin n, ((if j ∉ α then (if i = j then 1 else 0) * v j else 0) +
              (if j ∈ α then -(M i j * v j) else 0)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j ∈ α <;> simp [hj]
        _ = (∑ j : Fin n, if j ∉ α then (if i = j then 1 else 0) * v j else 0) +
            (∑ j : Fin n, if j ∈ α then -(M i j * v j) else 0) := Finset.sum_add_distrib
        _ = (if i ∈ α then 0 else v i) + ∑ j : Fin n, -(M i j * if j ∈ α then v j else 0) := by
            congr 1
            · rw [Finset.sum_eq_single i]
              · by_cases hi : i ∈ α <;> simp [hi]
              · intro j _ hji; simp [Ne.symm hji]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hj : j ∈ α <;> simp [hj]
    · intro i; by_cases hi : i ∈ α <;> simp [w, hi, hnonneg i]
    · intro i; by_cases hi : i ∈ α <;> simp [z, hi, hnonneg i]
    · simp only [dotProduct, w, z]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i ∈ α <;> simp [hi]

end LinearOrderFieldResults

section StrictOrderedFieldResults

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Characterization of `IsPMatrix` restricted to nonempty subsets. -/
theorem isPMatrix_iff_nonempty (M : Matrix (Fin n) (Fin n) K) :
    IsPMatrix M ↔ ∀ α : Finset (Fin n), α.Nonempty → 0 < M.principalMinor α := by
  constructor
  · intro hM α _
    exact hM α
  · intro hM α
    rcases α.eq_empty_or_nonempty with rfl | hne
    · rw [Matrix.principalMinor_empty]
      exact zero_lt_one
    · exact hM α hne

/-- The identity matrix is a P-matrix. -/
theorem isPMatrix_one : IsPMatrix (1 : Matrix (Fin n) (Fin n) K) := by
  intro α
  rw [Matrix.principalMinor_def]
  have hsub : (1 : Matrix (Fin n) (Fin n) K).submatrix
      (Subtype.val : ↥α → Fin n) Subtype.val = (1 : Matrix ↥α ↥α K) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.submatrix_apply, Matrix.one_apply_eq]
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp only [Matrix.submatrix_apply, Matrix.one_apply_ne hne, Matrix.one_apply_ne hij]
  rw [hsub, Matrix.det_one]
  exact zero_lt_one

/-- **Section 1.4 edge orientation (`main.tex` L765)**: if `M` is a P-matrix and `q` is
non-degenerate for `M`, then for any adjacent pair `β = α ∆ {i}`, exactly one of
`(𝒞(α, M)⁻¹ *ᵥ q)_i` and `(𝒞(β, M)⁻¹ *ᵥ q)_i` is strictly positive. -/
theorem adjacent_opposite_signs_of_isPMatrix {M : Matrix (Fin n) (Fin n) K}
    (hM : IsPMatrix M) {q : Fin n → K} (hq : IsNondegenerateVector M q)
    (α : Finset (Fin n)) (i : Fin n) :
    ((0 < ((complementaryMatrix α M)⁻¹ *ᵥ q) i ∧
      ¬ 0 < ((complementaryMatrix (symmDiff α {i}) M)⁻¹ *ᵥ q) i) ∨
     (0 < ((complementaryMatrix (symmDiff α {i}) M)⁻¹ *ᵥ q) i ∧
      ¬ 0 < ((complementaryMatrix α M)⁻¹ *ᵥ q) i)) := by
  have hnd := (isNondegenerateMatrix_iff_forall_det_complementaryMatrix_ne_zero M).mp
    hM.isNondegenerateMatrix
  have hrel := principalMinor_mul_complementaryMatrix_inv_adjacent α M i q
    (hnd α) (hnd (symmDiff α {i}))
  have hαpos : 0 < M.principalMinor α := hM α
  have hβpos : 0 < M.principalMinor (symmDiff α {i}) := hM (symmDiff α {i})
  have hu : ((complementaryMatrix α M)⁻¹ *ᵥ q) i ≠ 0 := hq α i
  rcases lt_or_gt_of_ne hu with hu_neg | hu_pos
  · right
    refine ⟨?_, not_lt.mpr hu_neg.le⟩
    have hlhs : M.principalMinor α * ((complementaryMatrix α M)⁻¹ *ᵥ q) i < 0 :=
      mul_neg_of_pos_of_neg hαpos hu_neg
    rw [hrel] at hlhs
    have hpos : 0 < M.principalMinor (symmDiff α {i}) *
        ((complementaryMatrix (symmDiff α {i}) M)⁻¹ *ᵥ q) i := by linarith
    exact (mul_pos_iff_of_pos_left hβpos).mp hpos
  · left
    refine ⟨hu_pos, ?_⟩
    have hlhs : 0 < M.principalMinor α * ((complementaryMatrix α M)⁻¹ *ᵥ q) i :=
      mul_pos hαpos hu_pos
    rw [hrel] at hlhs
    have hneg : M.principalMinor (symmDiff α {i}) *
        ((complementaryMatrix (symmDiff α {i}) M)⁻¹ *ᵥ q) i < 0 := by linarith
    have hv_neg : ((complementaryMatrix (symmDiff α {i}) M)⁻¹ *ᵥ q) i < 0 :=
      ((mul_neg_iff.mp hneg).resolve_right (fun h ↦ hβpos.not_ge h.1.le)).2
    exact not_lt.mpr hv_neg.le

/-- **Core of Theorem 3 (`main.tex` L965–979)**: if `β = α ∆ {i}` with `det(M|_α) < 0` and
`det(M|_β) > 0`, then `out_q(α, M)_i = out_q(β, M)_i` for every vector `q`. -/
theorem adjacent_outmap_eq_of_det_neg_pos {M : Matrix (Fin n) (Fin n) K}
    {α : Finset (Fin n)} {i : Fin n}
    (hα : M.principalMinor α < 0)
    (hβ : 0 < M.principalMinor (symmDiff α {i})) (q : Fin n → K) :
    outmap q α M i = outmap q (symmDiff α {i}) M i := by
  have hCα : (complementaryMatrix α M).det ≠ 0 := by
    rw [det_complementaryMatrix]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_lt hα)
  have hCβ : (complementaryMatrix (symmDiff α {i}) M).det ≠ 0 := by
    rw [det_complementaryMatrix]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt hβ)
  have hrel := principalMinor_mul_complementaryMatrix_inv_adjacent α M i q hCα hCβ
  have hiff : 0 < ((complementaryMatrix α M)⁻¹ *ᵥ q) i ↔
      0 < ((complementaryMatrix (symmDiff α {i}) M)⁻¹ *ᵥ q) i := by
    constructor
    · intro hu
      have hneg : M.principalMinor α * ((complementaryMatrix α M)⁻¹ *ᵥ q) i < 0 :=
        mul_neg_of_neg_of_pos hα hu
      rw [hrel] at hneg
      have hpos : 0 < M.principalMinor (symmDiff α {i}) *
          ((complementaryMatrix (symmDiff α {i}) M)⁻¹ *ᵥ q) i := by linarith
      exact (mul_pos_iff_of_pos_left hβ).mp hpos
    · intro hv
      have hpos : 0 < M.principalMinor (symmDiff α {i}) *
          ((complementaryMatrix (symmDiff α {i}) M)⁻¹ *ᵥ q) i := mul_pos hβ hv
      have hneg : M.principalMinor α * ((complementaryMatrix α M)⁻¹ *ᵥ q) i < 0 := by
        rw [hrel]; linarith
      have hpos' : 0 < (-M.principalMinor α) * ((complementaryMatrix α M)⁻¹ *ᵥ q) i := by
        linarith
      exact (mul_pos_iff_of_pos_left (neg_pos.mpr hα)).mp hpos'
  simp only [outmap_apply, hiff]

/-- **Base case of Lemma 9 (`main.tex` L1087–1088)**: if two adjacent subsets `α` and
`β = α ∆ {i}` are both sinks for `(M, q)`, then one of `det(M|_α)` or `det(M|_β)` is
non-positive (in fact, strictly negative). -/
theorem adjacent_sinks_nonpos_minor {M : Matrix (Fin n) (Fin n) K} {q : Fin n → K}
    {α : Finset (Fin n)} {i : Fin n}
    (hα : IsSink M q α) (hβ : IsSink M q (symmDiff α {i})) :
    M.principalMinor α ≤ 0 ∨ M.principalMinor (symmDiff α {i}) ≤ 0 := by
  by_contra h
  push Not at h
  have hrel := principalMinor_mul_complementaryMatrix_inv_adjacent α M i q hα.1 hβ.1
  have hlhs : 0 < M.principalMinor α * ((complementaryMatrix α M)⁻¹ *ᵥ q) i :=
    mul_pos h.1 (hα.2 i)
  have hrhs : 0 < M.principalMinor (symmDiff α {i}) *
      ((complementaryMatrix (symmDiff α {i}) M)⁻¹ *ᵥ q) i := mul_pos h.2 (hβ.2 i)
  linarith

end StrictOrderedFieldResults

section FormalizationNote1

/-- **Formalization Note 1 counterexample (`main.tex` L696)**: without the standing
non-degeneracy hypothesis on `q` (`main.tex` L763), the identity matrix `I₂` (a P-matrix)
with `q = 0` satisfies the literal unguarded `(PV3)` predicate for `α = ∅, β = {0}`. -/
theorem pv3_literal_counterexample_identity :
    IsPMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      IsPV3Literal (1 : Matrix (Fin 2) (Fin 2) ℝ) (Sum.inr (0, ∅, {0})) := by
  refine ⟨isPMatrix_one, ?_⟩
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [det_complementaryMatrix, Matrix.principalMinor_empty]; norm_num
  · rw [det_complementaryMatrix]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).principalMinor ({0} : Finset (Fin 2)) = 1 := by
      rw [Matrix.principalMinor_def]
      have hsub : (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix
          (Subtype.val : ↥({0} : Finset (Fin 2)) → Fin 2) Subtype.val =
          (1 : Matrix ↥({0} : Finset (Fin 2)) ↥({0} : Finset (Fin 2)) ℝ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp only [Matrix.submatrix_apply, Matrix.one_apply_eq]
        · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
          simp only [Matrix.submatrix_apply, Matrix.one_apply_ne hne, Matrix.one_apply_ne hij]
      rw [hsub, Matrix.det_one]
    rw [h1]; norm_num
  · intro i _
    simp [outmap_apply, Matrix.mulVec_zero]

end FormalizationNote1

end Papers.arxiv_2110_05644
