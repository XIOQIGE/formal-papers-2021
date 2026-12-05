module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Ziyan Luo, "Tubal Matrices",
   arXiv:2105.00793, https://arxiv.org/abs/2105.00793. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2105_00793.ConjugationInvolution
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Tubal Vectors, Tubal Matrices, and T-SVD Factorization

Formalization of Sections 2.3, 2.4, and 2.5 of Qi and Luo (`arXiv:2105.00793`):
tubal vector inner products and unfolding/folding, tubal matrix multiplication and transpose,
characterizations of orthogonal tubal matrices (Propositions 2.7 and 2.8), s-diagonal tubal
matrices, T-SVD factorization existence under any doubly real-preserving transformation `L`,
and orthogonal equivalence invariance of the s-diagonal factor `G(A)` (Theorems 2.9 and 2.10).

## Main declarations

- `fold_unfoldTubalVec`, `unfold_foldTubalVec`, `tubalVecInner_conj_symm`,
  `isPsdTubal_tubalVecInner_self`: tubal vector operations from Section 2.3.
- `sliceTransform_injective`, `sliceTransform_tubalMatMul`, `sliceTransform_tubalMatTranspose`,
  `sliceTransform_eyeTubalMatrix`: transform-domain frontal slice calculus.
- `isOrthogonalTubalMatrix_iff_rows`, `isOrthogonalTubalMatrix_iff_cols`: Proposition 2.7 (`p2.7`).
- `isOrthogonalTubalMatrix_iff_slice_unitary`: Proposition 2.8 (`p2.8`).
- `eyeTubalMatrix_isSDiagTubalMatrix`, `tsvdSingularTubal_isSDiagTubalMatrix`: s-diagonal
  tubal matrices.
- `exists_tsvd`: T-SVD existence `A = U *_L S *_L Vᵀ` for doubly real-preserving `L`.
- `tsvdSingularTubal_eq_of_areOrthogonallyEquiv`: Theorem 2.9 (`t2.9`).
- `tsvdSingularTubal_tsvdSingularTubal`: Theorem 2.10 (`t2.10`).

## Source correspondence

Corresponds to Sections 2.3–2.5 (`p2.7`, `p2.8`, `e2.9`–`e2.13`, `t2.9`, `t2.10`) of
`main.tex`.
-/

public section

namespace Papers.arxiv_2105_00793

open scoped InnerProductSpace

/-! ### Section 2.3: Tubal Vectors -/

@[simp]
theorem fold_unfoldTubalVec {p n : ℕ} (X : TubalVec p n) :
    foldTubalVec (unfoldTubalVec X) = X := rfl

@[simp]
theorem unfold_foldTubalVec {p n : ℕ} (x : Fin p × Fin n → ℝ) :
    unfoldTubalVec (foldTubalVec x) = x := rfl

private lemma tubalVecInner_def {p n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (X Y : TubalVec p n) :
    tubalVecInner L X Y = fun k ↦ ∑ i : Fin n, tubalMul L (tubalTranspose L (X i)) (Y i) k := rfl

theorem tubalVecInner_conj_symm {p n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (X Y : TubalVec p n) :
    tubalVecInner L Y X = tubalTranspose L (tubalVecInner L X Y) := by
  have hsum : ∀ s : Finset (Fin n),
      tubalTranspose L (fun l ↦ ∑ i ∈ s, tubalMul L (tubalTranspose L (X i)) (Y i) l) =
        ∑ i ∈ s, tubalTranspose L (tubalMul L (tubalTranspose L (X i)) (Y i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hz : (fun l : Fin p ↦ ∑ i ∈ (∅ : Finset (Fin n)),
          tubalMul L (tubalTranspose L (X i)) (Y i) l) = 0 := by ext l; simp
      rw [hz, tubalTranspose_zero hL, Finset.sum_empty]
    | @insert a s' ha ih =>
      have hfn : (fun l ↦ ∑ i ∈ insert a s', tubalMul L (tubalTranspose L (X i)) (Y i) l) =
          tubalMul L (tubalTranspose L (X a)) (Y a) +
            (fun l ↦ ∑ i ∈ s', tubalMul L (tubalTranspose L (X i)) (Y i) l) := by
        ext l; simp [Finset.sum_insert ha]
      rw [hfn, tubalTranspose_add hL, ih, Finset.sum_insert ha]
  ext k
  have h1 := congr_fun (hsum Finset.univ) k
  simp only [Finset.sum_apply] at h1
  rw [tubalVecInner_def, tubalVecInner_def, h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tubalTranspose_tubalMul hL, tubalTranspose_involutive hL]

theorem isPsdTubal_tubalVecInner_self {p n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (X : TubalVec p n) :
    IsPsdTubal L (tubalVecInner L X X) := by
  refine ⟨(tubalVecInner_conj_symm hL X X).symm, fun k ↦ ?_⟩
  have hphi : phiMap L (tubalVecInner L X X) k =
      ∑ i : Fin n, (Complex.normSq (phiMap L (X i) k) : ℂ) := by
    rw [tubalVecInner_def]
    simp only [phiMap_apply, Complex.ofReal_sum]
    conv_lhs => simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congr_fun (phiMap_tubalMul hL.1 (tubalTranspose L (X i)) (X i)) k
    simp only [phiMap_apply, hadamardVec_apply, phiMap_tubalTranspose hL, conjVec_apply] at hi
    rw [hi, mul_comm, Complex.star_def, Complex.mul_conj]
  rw [hphi, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-! ### Section 2.4: Slice Transform Calculus and Propositions 2.7–2.8 -/

private lemma phiMap_injective_of_isUnit {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsUnit L) :
    Function.Injective (phiMap L) := by
  intro a b h
  ext k
  have h1 := congr_fun (congr_arg (phiInvComplex L) h) k
  rw [phiInvComplex_phiMap hL, phiInvComplex_phiMap hL] at h1
  simpa using congr_arg Complex.re h1

theorem sliceTransform_injective {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsUnit L) :
    Function.Injective (sliceTransform L (m := m) (n := n)) := by
  intro A B h
  ext i j k
  have hij : phiMap L (A i j) = phiMap L (B i j) := by
    ext r
    exact congr_fun (congr_fun (congr_fun h r) i) j
  exact congr_fun (phiMap_injective_of_isUnit hL hij) k

theorem sliceTransform_conjInvol {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (A : TubalMatrix p m n) (k : Fin p) :
    sliceTransform L A (conjInvol hL k) = (sliceTransform L A k).map (starRingEnd ℂ) := by
  ext i j
  simp only [sliceTransform_apply, Matrix.map_apply]
  exact phiMap_conjInvol hL (A i j) k

theorem sliceTransform_tubalMatMulVec {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsRealPreserving L) (A : TubalMatrix p m n) (X : TubalVec p n) (k : Fin p) :
    (fun i ↦ phiMap L (tubalMatMulVec L A X i) k) =
      (sliceTransform L A k).mulVec (fun j ↦ phiMap L (X j) k) := by
  ext i
  simp only [tubalMatMulVec, phiMap_apply, Matrix.mulVec, dotProduct, sliceTransform_apply,
    Complex.ofReal_sum]
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := congr_fun (phiMap_tubalMul hL (A i j) (X j)) k
  simp only [phiMap_apply] at hj
  exact hj

theorem sliceTransform_tubalMatMul {p m s n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsRealPreserving L) (A : TubalMatrix p m s) (B : TubalMatrix p s n) (k : Fin p) :
    sliceTransform L (tubalMatMul L A B) k = sliceTransform L A k * sliceTransform L B k := by
  ext i j
  simp only [sliceTransform_apply, tubalMatMul_apply, phiMap_apply, Matrix.mul_apply,
    Complex.ofReal_sum]
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl := congr_fun (phiMap_tubalMul hL (A i l) (B l j)) k
  simp only [phiMap_apply] at hl
  exact hl

theorem sliceTransform_tubalMatTranspose {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (A : TubalMatrix p m n) (k : Fin p) :
    sliceTransform L (tubalMatTranspose L A) k = (sliceTransform L A k).conjTranspose := by
  ext i j
  simp only [sliceTransform_apply, tubalMatTranspose_apply, Matrix.conjTranspose_apply,
    phiMap_tubalTranspose hL, conjVec_apply]

theorem sliceTransform_eyeTubalMatrix {p n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsRealPreserving L) (k : Fin p) :
    sliceTransform L (eyeTubalMatrix (n := n) L) k = 1 := by
  ext i j
  simp only [sliceTransform_apply, eyeTubalMatrix_apply, Matrix.one_apply]
  split_ifs
  · exact congr_fun (phiMap_tubalOne hL) k
  · simp

theorem tubalMatMul_assoc {p m s r n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsRealPreserving L) (A : TubalMatrix p m s) (B : TubalMatrix p s r)
    (C : TubalMatrix p r n) :
    tubalMatMul L (tubalMatMul L A B) C = tubalMatMul L A (tubalMatMul L B C) := by
  apply sliceTransform_injective hL.1
  ext k
  simp only [sliceTransform_tubalMatMul hL, Matrix.mul_assoc]

theorem tubalMatMul_eye_left {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsRealPreserving L) (A : TubalMatrix p m n) :
    tubalMatMul L (eyeTubalMatrix L) A = A := by
  apply sliceTransform_injective hL.1
  ext k
  simp only [sliceTransform_tubalMatMul hL, sliceTransform_eyeTubalMatrix hL, Matrix.one_mul]

theorem tubalMatMul_eye_right {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsRealPreserving L) (A : TubalMatrix p m n) :
    tubalMatMul L A (eyeTubalMatrix L) = A := by
  apply sliceTransform_injective hL.1
  ext k
  simp only [sliceTransform_tubalMatMul hL, sliceTransform_eyeTubalMatrix hL, Matrix.mul_one]

theorem tubalMatTranspose_involutive {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (A : TubalMatrix p m n) :
    tubalMatTranspose L (tubalMatTranspose L A) = A := by
  ext i j k
  exact congr_fun (tubalTranspose_involutive hL (A i j)) k

theorem tubalMatTranspose_tubalMatMul {p m s n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (A : TubalMatrix p m s) (B : TubalMatrix p s n) :
    tubalMatTranspose L (tubalMatMul L A B) =
      tubalMatMul L (tubalMatTranspose L B) (tubalMatTranspose L A) := by
  apply sliceTransform_injective hL.1.1
  ext k
  simp only [sliceTransform_tubalMatTranspose hL, sliceTransform_tubalMatMul hL.1,
    Matrix.conjTranspose_mul]

/-- Proposition 2.7 (`p2.7`, row characterization): an `n × n` tubal matrix `A` is orthogonal
if and only if its row tubal vectors are normalized and mutually orthogonal. -/
theorem isOrthogonalTubalMatrix_iff_rows {p n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (A : TubalMatrix p n n) :
    IsOrthogonalTubalMatrix L A ↔
      (∀ i : Fin n, IsNormalizedTubalVec L (fun j ↦ A i j)) ∧
        (∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
          IsOrthogonalTubalVec L (fun j ↦ A i₁ j) (fun j ↦ A i₂ j)) := by
  have hrow_inner : ∀ i₁ i₂ : Fin n,
      tubalVecInner L (fun j ↦ A i₁ j) (fun j ↦ A i₂ j) =
        tubalMatMul L A (tubalMatTranspose L A) i₂ i₁ := by
    intro i₁ i₂
    ext k
    simp only [tubalVecInner, tubalMatMul_apply, tubalMatTranspose_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tubalMul_comm hL.1]
  have hprod_symm : ∀ B : TubalMatrix p n n,
      (∀ i₁ i₂ : Fin n, B i₁ i₂ = if i₁ = i₂ then tubalOne L else 0) ↔
        B = eyeTubalMatrix L := by
    intro B
    constructor
    · intro h; ext i₁ i₂ k; exact congr_fun (h i₁ i₂) k
    · intro h i₁ i₂; rw [h]; simp [eyeTubalMatrix]
  constructor
  · rintro ⟨h1, _⟩
    refine ⟨fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
    · rw [IsNormalizedTubalVec, hrow_inner, h1]
      simp [eyeTubalMatrix]
    · rw [IsOrthogonalTubalVec, hrow_inner, h1]
      simp [eyeTubalMatrix, hne.symm]
  · rintro ⟨hnorm, horth⟩
    have h1 : tubalMatMul L A (tubalMatTranspose L A) = eyeTubalMatrix L := by
      rw [← hprod_symm]
      intro i₁ i₂
      by_cases h : i₁ = i₂
      · subst h
        rw [← hrow_inner]
        simp only [↓reduceIte]
        exact hnorm i₁
      · rw [← hrow_inner]
        simp only [h, ↓reduceIte]
        exact horth i₂ i₁ (Ne.symm h)
    have h2 : tubalMatMul L (tubalMatTranspose L A) A = eyeTubalMatrix L := by
      apply sliceTransform_injective hL.1.1
      funext k
      have hk := congr_arg (fun M ↦ sliceTransform L M k) h1
      rw [sliceTransform_tubalMatMul hL.1, sliceTransform_tubalMatTranspose hL,
        sliceTransform_eyeTubalMatrix hL.1] at hk
      rw [sliceTransform_tubalMatMul hL.1, sliceTransform_tubalMatTranspose hL,
        sliceTransform_eyeTubalMatrix hL.1]
      exact mul_eq_one_comm.mp hk
    exact ⟨h1, h2⟩

/-- Proposition 2.7 (`p2.7`, column characterization): an `n × n` tubal matrix `A` is orthogonal
if and only if its column tubal vectors are normalized and mutually orthogonal. -/
theorem isOrthogonalTubalMatrix_iff_cols {p n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (A : TubalMatrix p n n) :
    IsOrthogonalTubalMatrix L A ↔
      (∀ j : Fin n, IsNormalizedTubalVec L (fun i ↦ A i j)) ∧
        (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ →
          IsOrthogonalTubalVec L (fun i ↦ A i j₁) (fun i ↦ A i j₂)) := by
  have hcol_inner : ∀ j₁ j₂ : Fin n,
      tubalVecInner L (fun i ↦ A i j₁) (fun i ↦ A i j₂) =
        tubalMatMul L (tubalMatTranspose L A) A j₁ j₂ := by
    intro j₁ j₂
    ext k
    rfl
  have hprod_symm : ∀ B : TubalMatrix p n n,
      (∀ j₁ j₂ : Fin n, B j₁ j₂ = if j₁ = j₂ then tubalOne L else 0) ↔
        B = eyeTubalMatrix L := by
    intro B
    constructor
    · intro h; ext j₁ j₂ k; exact congr_fun (h j₁ j₂) k
    · intro h j₁ j₂; rw [h]; simp [eyeTubalMatrix]
  constructor
  · rintro ⟨_, h2⟩
    refine ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩
    · rw [IsNormalizedTubalVec, hcol_inner, h2]
      simp [eyeTubalMatrix]
    · rw [IsOrthogonalTubalVec, hcol_inner, h2]
      simp [eyeTubalMatrix, hne]
  · rintro ⟨hnorm, horth⟩
    have h2 : tubalMatMul L (tubalMatTranspose L A) A = eyeTubalMatrix L := by
      rw [← hprod_symm]
      intro j₁ j₂
      by_cases h : j₁ = j₂
      · subst h
        rw [← hcol_inner]
        simp only [↓reduceIte]
        exact hnorm j₁
      · rw [← hcol_inner]
        simp only [h, ↓reduceIte]
        exact horth j₁ j₂ h
    have h1 : tubalMatMul L A (tubalMatTranspose L A) = eyeTubalMatrix L := by
      apply sliceTransform_injective hL.1.1
      funext k
      have hk := congr_arg (fun M ↦ sliceTransform L M k) h2
      rw [sliceTransform_tubalMatMul hL.1, sliceTransform_tubalMatTranspose hL,
        sliceTransform_eyeTubalMatrix hL.1] at hk
      rw [sliceTransform_tubalMatMul hL.1, sliceTransform_tubalMatTranspose hL,
        sliceTransform_eyeTubalMatrix hL.1]
      exact mul_eq_one_comm.mp hk
    exact ⟨h1, h2⟩

/-- Proposition 2.8 (`p2.8`): an `n × n` tubal matrix `A` is orthogonal if and only if each
transform-domain frontal slice `Φ_L(A)(k)` is a unitary matrix. -/
theorem isOrthogonalTubalMatrix_iff_slice_unitary {p n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (A : TubalMatrix p n n) :
    IsOrthogonalTubalMatrix L A ↔
      ∀ k : Fin p, sliceTransform L A k ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  constructor
  · rintro ⟨h1, _⟩ k
    rw [Matrix.mem_unitaryGroup_iff]
    have hk1 := congr_arg (fun M ↦ sliceTransform L M k) h1
    rw [sliceTransform_tubalMatMul hL.1, sliceTransform_tubalMatTranspose hL,
      sliceTransform_eyeTubalMatrix hL.1] at hk1
    exact hk1
  · intro hu
    constructor
    · apply sliceTransform_injective hL.1.1
      ext k i j
      rw [sliceTransform_tubalMatMul hL.1, sliceTransform_tubalMatTranspose hL,
        sliceTransform_eyeTubalMatrix hL.1]
      have hk := hu k
      rw [Matrix.mem_unitaryGroup_iff] at hk
      exact congr_fun (congr_fun hk i) j
    · apply sliceTransform_injective hL.1.1
      ext k i j
      rw [sliceTransform_tubalMatMul hL.1, sliceTransform_tubalMatTranspose hL,
        sliceTransform_eyeTubalMatrix hL.1]
      have hk := hu k
      rw [Matrix.mem_unitaryGroup_iff'] at hk
      exact congr_fun (congr_fun hk i) j

/-- Every identity tubal matrix `I_n(L)` is s-diagonal. -/
theorem eyeTubalMatrix_isSDiagTubalMatrix {p n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) :
    IsSDiagTubalMatrix L (eyeTubalMatrix (n := n) L) := by
  have hone_symm : IsSymmetricTubal L (tubalOne L) := by
    apply phiMap_injective_of_isUnit hL.1.1
    rw [phiMap_tubalTranspose hL]
    ext k
    simp only [conjVec_apply, phiMap_tubalOne hL.1, star_one]
  have hone_psd : IsPsdTubal L (tubalOne L) := by
    refine ⟨hone_symm, fun k ↦ ?_⟩
    simp only [phiMap_tubalOne hL.1, Complex.one_re, zero_le_one]
  have hdiag_entry : ∀ i : Fin (min n n),
      tubalDiagEntry (eyeTubalMatrix (n := n) L) i = tubalOne L := by
    intro i
    simp [tubalDiagEntry, eyeTubalMatrix]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    simp [eyeTubalMatrix, Fin.ext_iff, hij]
  · intro i
    rw [hdiag_entry]
    exact hone_symm
  · intro i
    rw [hdiag_entry]
    exact hone_psd
  · intro i j _ k
    rw [hdiag_entry, hdiag_entry]

/-! ### Section 2.5: Matrix SVD Helper, T-SVD Existence, and Theorems 2.9–2.10 -/

private noncomputable def rectDiagMatrix {𝕜 : Type*} [RCLike 𝕜] (m n : ℕ) (d : ℕ → ℝ) :
    Matrix (Fin m) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (d (i : ℕ) : 𝕜) else 0

private lemma toLin_basisFun_eq_toEuclideanLin {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) 𝕜) :
    Matrix.toLin (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
      (EuclideanSpace.basisFun (Fin m) 𝕜).toBasis M = Matrix.toEuclideanLin M := by
  refine (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis.ext fun j ↦ ?_
  ext i
  rw [Matrix.toLin_self]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Pi.single_apply]

private lemma exists_matrix_svd {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (M : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (U : Matrix (Fin m) (Fin m) 𝕜) (V : Matrix (Fin n) (Fin n) 𝕜),
      U ∈ Matrix.unitaryGroup (Fin m) 𝕜 ∧ V ∈ Matrix.unitaryGroup (Fin n) 𝕜 ∧
      M = U * rectDiagMatrix m n (fun i ↦ (Matrix.toEuclideanLin M).singularValues i) *
        V.conjTranspose := by
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  let f := EuclideanSpace.basisFun (Fin m) 𝕜
  obtain ⟨U_iso, V_iso, hdecomp⟩ :=
    (Matrix.toEuclideanLin M).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  obtain ⟨u, hu⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective U_iso
  obtain ⟨v, hv⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective V_iso
  let D : Matrix (Fin m) (Fin n) 𝕜 :=
    rectDiagMatrix m n (fun i ↦ (Matrix.toEuclideanLin M).singularValues i)
  have hU_lin : (U_iso : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m)) =
      Matrix.toEuclideanLin (u : Matrix (Fin m) (Fin m) 𝕜) := by
    rw [← hu]
    ext x
    simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
  have hV_lin : (V_iso : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) =
      Matrix.toEuclideanLin (v : Matrix (Fin n) (Fin n) 𝕜) := by
    rw [← hv]
    ext x
    simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
  have hD_mat : (Matrix.of fun j : Fin m ↦ fun i : Fin n ↦
      if (j : ℕ) = i then ((Matrix.toEuclideanLin M).singularValues i : 𝕜) else 0) = D := by
    ext j i
    simp only [D, rectDiagMatrix, Matrix.of_apply]
    split_ifs with h
    · rw [h]
    · rfl
  have hM_lin : Matrix.toEuclideanLin M =
      Matrix.toEuclideanLin
        ((u : Matrix (Fin m) (Fin m) 𝕜) * D * (v : Matrix (Fin n) (Fin n) 𝕜)) := by
    rw [hdecomp, hU_lin, hV_lin, hD_mat, toLin_basisFun_eq_toEuclideanLin]
    ext x
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hM_eq : M = (u : Matrix (Fin m) (Fin m) 𝕜) * D * (v : Matrix (Fin n) (Fin n) 𝕜) :=
    Matrix.toEuclideanLin.injective hM_lin
  refine ⟨(u : Matrix (Fin m) (Fin m) 𝕜), star (v : Matrix (Fin n) (Fin n) 𝕜),
    u.2, Unitary.star_mem v.2, ?_⟩
  rw [← Matrix.star_eq_conjTranspose, star_star]
  exact hM_eq

private lemma singularValues_rectDiagMatrix {𝕜 : Type*} [RCLike 𝕜] (m n : ℕ) (d : ℕ → ℝ)
    (hd_nonneg : ∀ i, 0 ≤ d i) (hd_anti : Antitone d) (l : Fin (min m n)) :
    (Matrix.toEuclideanLin (rectDiagMatrix (𝕜 := 𝕜) m n d)).singularValues (l : ℕ) = d l := by
  let D := rectDiagMatrix (𝕜 := 𝕜) m n d
  let T := Matrix.toEuclideanLin D
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  let μ : Fin n → ℝ := fun j ↦ if (j : ℕ) < m then d j ^ 2 else 0
  have hμ_anti : Antitone μ := by
    intro j₁ j₂ hj
    dsimp only [μ]
    split_ifs with h1 h2 h2
    · exact pow_le_pow_left₀ (hd_nonneg _) (hd_anti hj) 2
    · exact False.elim (h2 (lt_of_le_of_lt hj h1))
    · exact sq_nonneg _
    · exact le_rfl
  have hDD : D.conjTranspose * D = Matrix.diagonal (fun j : Fin n ↦ (μ j : 𝕜)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, D, rectDiagMatrix,
      Matrix.of_apply, Matrix.diagonal_apply, μ]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases him : (i : ℕ) < m
      · simp only [him, ↓reduceIte, RCLike.ofReal_pow]
        rw [Finset.sum_eq_single ⟨i, him⟩]
        · simp [sq, RCLike.conj_ofReal]
        · intro x _ hx
          have hne : (x : ℕ) ≠ (i : ℕ) := fun h ↦ hx (Fin.ext h)
          simp [hne]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · simp only [him, ↓reduceIte, RCLike.ofReal_zero]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hne : (x : ℕ) ≠ (i : ℕ) := fun h ↦ him (h ▸ x.2)
        simp [hne]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxi : (x : ℕ) = (i : ℕ)
      · have hxj : (x : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext (hxi.symm.trans h))
        simp [hxj]
      · simp [hxi]
  have heig : ∀ j : Fin n, (LinearMap.adjoint T ∘ₗ T) (e j) = (μ j : 𝕜) • e j := by
    intro j
    have hadj : LinearMap.adjoint T ∘ₗ T = Matrix.toEuclideanLin (D.conjTranspose * D) := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      ext x
      simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hadj, hDD]
    ext i
    simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Algebra.algebraMap_eq_smul_one]
  have hsq := T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti heig
    ⟨l, Nat.lt_of_lt_of_le l.2 (Nat.min_le_right m n)⟩
  have hlm : (l : ℕ) < m := Nat.lt_of_lt_of_le l.2 (Nat.min_le_left m n)
  simp only [μ, hlm, ↓reduceIte] at hsq
  have hnonneg : 0 ≤ T.singularValues (l : ℕ) := T.singularValues_nonneg _
  nlinarith [hd_nonneg l]

private lemma unitaryGroup_map_star {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    U.map (starRingEnd ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext i j
  have hij := congr_fun (congr_fun hU i) j
  have hconj := congr_arg (starRingEnd ℂ) hij
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.map_apply, Matrix.one_apply,
    map_sum, map_mul, Complex.star_def] at hconj ⊢
  rw [hconj]
  split_ifs <;> simp

private lemma unitaryGroup_map_ofReal {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ) :
    U.map Complex.ofReal ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext i j
  have hij := congr_fun (congr_fun hU i) j
  have hofR := congr_arg Complex.ofReal hij
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.map_apply, Matrix.one_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, star_trivial, Complex.star_def,
    Complex.conj_ofReal] at hofR ⊢
  rw [hofR]
  split_ifs <;> simp

private lemma singularValues_map_star {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (l : Fin (min m n)) :
    (Matrix.toEuclideanLin (M.map (starRingEnd ℂ))).singularValues (l : ℕ) =
      (Matrix.toEuclideanLin M).singularValues (l : ℕ) := by
  obtain ⟨U, V, hU, hV, hM⟩ := exists_matrix_svd M
  let d : ℕ → ℝ := fun i ↦ (Matrix.toEuclideanLin M).singularValues i
  have hM_conj : M.map (starRingEnd ℂ) =
      (U.map (starRingEnd ℂ)) * rectDiagMatrix m n d *
        (V.map (starRingEnd ℂ)).conjTranspose := by
    ext i j
    have hij := congr_fun (congr_fun hM i) j
    have hstar := congr_arg (starRingEnd ℂ) hij
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      rectDiagMatrix, Matrix.of_apply, map_sum, map_mul, Complex.star_def,
      Finset.sum_mul] at hstar ⊢
    rw [hstar]
    congr 1; ext r; congr 1; ext c
    split_ifs <;> simp [d]
  let u : Matrix.unitaryGroup (Fin m) ℂ := ⟨U.map (starRingEnd ℂ), unitaryGroup_map_star hU⟩
  let v : Matrix.unitaryGroup (Fin n) ℂ := ⟨V.map (starRingEnd ℂ), unitaryGroup_map_star hV⟩
  have hlin_eq : Matrix.toEuclideanLin (M.map (starRingEnd ℂ)) =
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv u :
          EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) ∘ₗ
        Matrix.toEuclideanLin (rectDiagMatrix (𝕜 := ℂ) m n d)) ∘ₗ
        (Matrix.UnitaryGroup.toLinearIsometryEquiv (star v) :
          EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) := by
    rw [hM_conj]
    ext x
    simp [u, v, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.star_eq_conjTranspose]
  rw [hlin_eq, LinearMap.singularValues_comp_linearIsometryEquiv,
    LinearMap.singularValues_linearIsometryEquiv_comp]
  exact singularValues_rectDiagMatrix m n d
    (fun i ↦ (Matrix.toEuclideanLin M).singularValues_nonneg i)
    (fun i j hij ↦ (Matrix.toEuclideanLin M).singularValues_antitone hij) l

private lemma singularValues_map_ofReal {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (l : Fin (min m n)) :
    (Matrix.toEuclideanLin (M.map Complex.ofReal)).singularValues (l : ℕ) =
      (Matrix.toEuclideanLin M).singularValues (l : ℕ) := by
  obtain ⟨U, V, hU, hV, hM⟩ := exists_matrix_svd M
  let d : ℕ → ℝ := fun i ↦ (Matrix.toEuclideanLin M).singularValues i
  have hM_c : M.map Complex.ofReal =
      (U.map Complex.ofReal) * rectDiagMatrix m n d *
        (V.map Complex.ofReal).conjTranspose := by
    ext i j
    have hij := congr_fun (congr_fun hM i) j
    have hofR := congr_arg Complex.ofReal hij
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      rectDiagMatrix, Matrix.of_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul] at hofR ⊢
    rw [hofR]
    congr 1; ext r; congr 1; ext c
    split_ifs <;> simp [d]
  let u : Matrix.unitaryGroup (Fin m) ℂ := ⟨U.map Complex.ofReal, unitaryGroup_map_ofReal hU⟩
  let v : Matrix.unitaryGroup (Fin n) ℂ := ⟨V.map Complex.ofReal, unitaryGroup_map_ofReal hV⟩
  have hlin_eq : Matrix.toEuclideanLin (M.map Complex.ofReal) =
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv u :
          EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) ∘ₗ
        Matrix.toEuclideanLin (rectDiagMatrix (𝕜 := ℂ) m n d)) ∘ₗ
        (Matrix.UnitaryGroup.toLinearIsometryEquiv (star v) :
          EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) := by
    rw [hM_c]
    ext x
    simp [u, v, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.star_eq_conjTranspose]
  rw [hlin_eq, LinearMap.singularValues_comp_linearIsometryEquiv,
    LinearMap.singularValues_linearIsometryEquiv_comp]
  exact singularValues_rectDiagMatrix m n d
    (fun i ↦ (Matrix.toEuclideanLin M).singularValues_nonneg i)
    (fun i j hij ↦ (Matrix.toEuclideanLin M).singularValues_antitone hij) l

theorem phiMap_tubalDiagEntry_tsvdSingularTubal {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (A : TubalMatrix p m n) (l : Fin (min m n)) (k : Fin p) :
    phiMap L (tubalDiagEntry (tsvdSingularTubal L A) l) k =
      ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (l : ℕ) : ℂ) := by
  have hln : (l : ℕ) < n := Nat.lt_of_lt_of_le l.2 (Nat.min_le_right m n)
  have hdiag : tubalDiagEntry (tsvdSingularTubal L A) l =
      phiInvMap L fun r ↦
        ((Matrix.toEuclideanLin (sliceTransform L A r)).singularValues (l : ℕ) : ℂ) := by
    simp [tubalDiagEntry, tsvdSingularTubal, diagTubalMatrix, hln]
  rw [hdiag]
  have hconj : ∀ r : Fin p,
      ((Matrix.toEuclideanLin (sliceTransform L A (conjInvol hL r))).singularValues (l : ℕ) : ℂ) =
        star ((Matrix.toEuclideanLin (sliceTransform L A r)).singularValues (l : ℕ) : ℂ) := by
    intro r
    rw [sliceTransform_conjInvol hL, singularValues_map_star]
    simp
  exact congr_fun (phiMap_phiInvMap_of_conj_inv hL hconj) k

/-- For any doubly real-preserving `L` and tubal matrix `A`, the canonical singular factor
`G(A) = tsvdSingularTubal L A` is an s-diagonal tubal matrix. -/
theorem tsvdSingularTubal_isSDiagTubalMatrix {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (A : TubalMatrix p m n) :
    IsSDiagTubalMatrix L (tsvdSingularTubal L A) := by
  have hsymm : ∀ l : Fin (min m n),
      IsSymmetricTubal L (tubalDiagEntry (tsvdSingularTubal L A) l) := by
    intro l
    apply phiMap_injective_of_isUnit hL.1.1
    rw [phiMap_tubalTranspose hL]
    ext k
    simp only [conjVec_apply, phiMap_tubalDiagEntry_tsvdSingularTubal hL, Complex.star_def,
      Complex.conj_ofReal]
  have hpsd : ∀ l : Fin (min m n),
      IsPsdTubal L (tubalDiagEntry (tsvdSingularTubal L A) l) := by
    intro l
    refine ⟨hsymm l, fun k ↦ ?_⟩
    rw [phiMap_tubalDiagEntry_tsvdSingularTubal hL]
    simp only [Complex.ofReal_re]
    exact (Matrix.toEuclideanLin (sliceTransform L A k)).singularValues_nonneg _
  refine ⟨?_, hsymm, hpsd, fun i j hij k ↦ ?_⟩
  · intro i j hij
    simp [tsvdSingularTubal, diagTubalMatrix, hij]
  · rw [phiMap_tubalDiagEntry_tsvdSingularTubal hL, phiMap_tubalDiagEntry_tsvdSingularTubal hL]
    simp only [Complex.ofReal_re]
    exact (Matrix.toEuclideanLin (sliceTransform L A k)).singularValues_antitone hij

/-- Existence of the T-SVD factorization `A = U *_L G(A) *_L Vᵀ` for any tubal matrix `A` under
any doubly real-preserving transformation `L`. -/
theorem exists_tsvd {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (A : TubalMatrix p m n) :
    ∃ (U : TubalMatrix p m m) (V : TubalMatrix p n n),
      IsOrthogonalTubalMatrix L U ∧ IsOrthogonalTubalMatrix L V ∧
        A = tubalMatMul L (tubalMatMul L U (tsvdSingularTubal L A)) (tubalMatTranspose L V) := by
  have hslice_decomp : ∀ k : Fin p,
      ∃ (Uk : Matrix (Fin m) (Fin m) ℂ) (Vk : Matrix (Fin n) (Fin n) ℂ),
        Uk ∈ Matrix.unitaryGroup (Fin m) ℂ ∧ Vk ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
        (conjInvol hL k = k →
          Uk.map (starRingEnd ℂ) = Uk ∧ Vk.map (starRingEnd ℂ) = Vk) ∧
        sliceTransform L A k =
          Uk * rectDiagMatrix m n
            (fun i ↦ (Matrix.toEuclideanLin (sliceTransform L A k)).singularValues i) *
            Vk.conjTranspose := by
    intro k
    by_cases hfix : conjInvol hL k = k
    · have hreal_slice : sliceTransform L A k =
          ((sliceTransform L A k).map Complex.re).map Complex.ofReal := by
        have hconj := sliceTransform_conjInvol hL A k
        rw [hfix] at hconj
        ext i j
        have hij := congr_fun (congr_fun hconj i) j
        simp only [Matrix.map_apply] at hij
        apply Complex.ext
        · simp
        · have him := congr_arg Complex.im hij
          simp only [Complex.conj_im] at him
          simp only [Matrix.map_apply, Complex.ofReal_im]
          linarith
      let MR := (sliceTransform L A k).map Complex.re
      obtain ⟨UR, VR, hUR, hVR, hMR⟩ := exists_matrix_svd MR
      refine ⟨UR.map Complex.ofReal, VR.map Complex.ofReal,
        unitaryGroup_map_ofReal hUR, unitaryGroup_map_ofReal hVR, fun _ ↦ ⟨?_, ?_⟩, ?_⟩
      · ext i j; simp
      · ext i j; simp
      · have hsv : rectDiagMatrix (𝕜 := ℂ) m n
            (fun i ↦ (Matrix.toEuclideanLin (sliceTransform L A k)).singularValues i) =
            (rectDiagMatrix (𝕜 := ℝ) m n
              (fun i ↦ (Matrix.toEuclideanLin MR).singularValues i)).map Complex.ofReal := by
          ext i j
          simp only [rectDiagMatrix, Matrix.of_apply, Matrix.map_apply]
          split_ifs with hij
          · rw [hij]
            have hjm : (j : ℕ) < min m n := Nat.lt_min.mpr ⟨hij ▸ i.2, j.2⟩
            have hsv_j := singularValues_map_ofReal MR ⟨j, hjm⟩
            rw [hreal_slice]
            exact congr_arg Complex.ofReal hsv_j
          · simp
        rw [hsv]
        ext i j
        have hij := congr_arg Complex.ofReal (congr_fun (congr_fun hMR i) j)
        have h1 := congr_fun (congr_fun hreal_slice i) j
        simp only [MR, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul] at h1 hij ⊢
        rw [h1, hij]
        congr 1; ext r; congr 1; ext c
        simp
    · obtain ⟨Uk, Vk, hUk, hVk, hMk⟩ := exists_matrix_svd (sliceTransform L A k)
      exact ⟨Uk, Vk, hUk, hVk, fun h ↦ False.elim (hfix h), hMk⟩
  let U0 : Fin p → Matrix (Fin m) (Fin m) ℂ := fun k ↦ (hslice_decomp k).choose
  let V0 : Fin p → Matrix (Fin n) (Fin n) ℂ := fun k ↦ (hslice_decomp k).choose_spec.choose
  have hU0_mem : ∀ k, U0 k ∈ Matrix.unitaryGroup (Fin m) ℂ := fun k ↦
    (hslice_decomp k).choose_spec.choose_spec.1
  have hV0_mem : ∀ k, V0 k ∈ Matrix.unitaryGroup (Fin n) ℂ := fun k ↦
    (hslice_decomp k).choose_spec.choose_spec.2.1
  have hUV0_fix : ∀ k, conjInvol hL k = k →
      (U0 k).map (starRingEnd ℂ) = U0 k ∧ (V0 k).map (starRingEnd ℂ) = V0 k := fun k hk ↦
    (hslice_decomp k).choose_spec.choose_spec.2.2.1 hk
  have hUV0_svd : ∀ k, sliceTransform L A k =
      U0 k * rectDiagMatrix m n
        (fun i ↦ (Matrix.toEuclideanLin (sliceTransform L A k)).singularValues i) *
        (V0 k).conjTranspose := fun k ↦
    (hslice_decomp k).choose_spec.choose_spec.2.2.2
  let Ξ : Fin p → Matrix (Fin m) (Fin m) ℂ := fun k ↦
    if (k : ℕ) ≤ (conjInvol hL k : ℕ) then U0 k else (U0 (conjInvol hL k)).map (starRingEnd ℂ)
  let Θ : Fin p → Matrix (Fin n) (Fin n) ℂ := fun k ↦
    if (k : ℕ) ≤ (conjInvol hL k : ℕ) then V0 k else (V0 (conjInvol hL k)).map (starRingEnd ℂ)
  have hΞ_conj : ∀ k : Fin p, Ξ (conjInvol hL k) = (Ξ k).map (starRingEnd ℂ) := by
    intro k
    have hττ : conjInvol hL (conjInvol hL k) = k := conjInvol_involutive hL k
    dsimp only [Ξ]
    rw [hττ]
    by_cases hle : (k : ℕ) ≤ (conjInvol hL k : ℕ)
    · by_cases hle' : (conjInvol hL k : ℕ) ≤ (k : ℕ)
      · have heq : conjInvol hL k = k := Fin.ext (le_antisymm hle' hle)
        rw [heq]
        simp only [le_refl, ↓reduceIte]
        exact (hUV0_fix k heq).1.symm
      · simp only [hle', hle, ↓reduceIte]
    · have hle' : (conjInvol hL k : ℕ) ≤ (k : ℕ) := by omega
      simp only [hle', hle, ↓reduceIte]
      ext i j; simp
  have hΘ_conj : ∀ k : Fin p, Θ (conjInvol hL k) = (Θ k).map (starRingEnd ℂ) := by
    intro k
    have hττ : conjInvol hL (conjInvol hL k) = k := conjInvol_involutive hL k
    dsimp only [Θ]
    rw [hττ]
    by_cases hle : (k : ℕ) ≤ (conjInvol hL k : ℕ)
    · by_cases hle' : (conjInvol hL k : ℕ) ≤ (k : ℕ)
      · have heq : conjInvol hL k = k := Fin.ext (le_antisymm hle' hle)
        rw [heq]
        simp only [le_refl, ↓reduceIte]
        exact (hUV0_fix k heq).2.symm
      · simp only [hle', hle, ↓reduceIte]
    · have hle' : (conjInvol hL k : ℕ) ≤ (k : ℕ) := by omega
      simp only [hle', hle, ↓reduceIte]
      ext i j; simp
  let U : TubalMatrix p m m := Matrix.of fun i l ↦ phiInvMap L fun k ↦ Ξ k i l
  let V : TubalMatrix p n n := Matrix.of fun j l ↦ phiInvMap L fun k ↦ Θ k j l
  have hU_slice : ∀ k : Fin p, sliceTransform L U k = Ξ k := by
    intro k
    ext i l
    simp only [sliceTransform_apply, U, Matrix.of_apply]
    have hc : ∀ r : Fin p, Ξ (conjInvol hL r) i l = star (Ξ r i l) := fun r ↦ by
      rw [hΞ_conj r]; simp
    exact congr_fun (phiMap_phiInvMap_of_conj_inv hL hc) k
  have hV_slice : ∀ k : Fin p, sliceTransform L V k = Θ k := by
    intro k
    ext j l
    simp only [sliceTransform_apply, V, Matrix.of_apply]
    have hc : ∀ r : Fin p, Θ (conjInvol hL r) j l = star (Θ r j l) := fun r ↦ by
      rw [hΘ_conj r]; simp
    exact congr_fun (phiMap_phiInvMap_of_conj_inv hL hc) k
  refine ⟨U, V, ?_, ?_, ?_⟩
  · rw [isOrthogonalTubalMatrix_iff_slice_unitary hL]
    intro k
    rw [hU_slice]
    dsimp only [Ξ]
    split_ifs
    · exact hU0_mem k
    · exact unitaryGroup_map_star (hU0_mem (conjInvol hL k))
  · rw [isOrthogonalTubalMatrix_iff_slice_unitary hL]
    intro k
    rw [hV_slice]
    dsimp only [Θ]
    split_ifs
    · exact hV0_mem k
    · exact unitaryGroup_map_star (hV0_mem (conjInvol hL k))
  · apply sliceTransform_injective hL.1.1
    funext k
    rw [sliceTransform_tubalMatMul hL.1, sliceTransform_tubalMatMul hL.1,
      sliceTransform_tubalMatTranspose hL, hU_slice, hV_slice]
    have hS_slice : sliceTransform L (tsvdSingularTubal L A) k =
        rectDiagMatrix m n
          (fun i ↦ (Matrix.toEuclideanLin (sliceTransform L A k)).singularValues i) := by
      ext i j
      simp only [sliceTransform_apply, rectDiagMatrix, Matrix.of_apply]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · simp only [hij, ↓reduceIte]
        have hjm : (j : ℕ) < min m n := Nat.lt_min.mpr ⟨hij ▸ i.2, j.2⟩
        have hdiag : tsvdSingularTubal L A i j =
            tubalDiagEntry (tsvdSingularTubal L A) ⟨j, hjm⟩ := by
          simp [tsvdSingularTubal, diagTubalMatrix, tubalDiagEntry, hij]
        rw [hdiag, phiMap_tubalDiagEntry_tsvdSingularTubal hL]
        simp
      · have hzero : tsvdSingularTubal L A i j = 0 := by
          simp [tsvdSingularTubal, diagTubalMatrix, hij]
        rw [hzero, phiMap_zero, Pi.zero_apply]
        simp [hij]
    rw [hS_slice]
    dsimp only [Ξ, Θ]
    by_cases hle : (k : ℕ) ≤ (conjInvol hL k : ℕ)
    · simp only [hle, ↓reduceIte]
      exact hUV0_svd k
    · simp only [hle, ↓reduceIte]
      have hMk := hUV0_svd (conjInvol hL k)
      have hconjA := sliceTransform_conjInvol hL A k
      ext i j
      have hij := congr_arg (starRingEnd ℂ) (congr_fun (congr_fun hMk i) j)
      have hAij := congr_arg (starRingEnd ℂ) (congr_fun (congr_fun hconjA i) j)
      simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        rectDiagMatrix, Matrix.of_apply, map_sum, map_mul, Complex.star_def,
        Complex.conj_conj, Finset.sum_mul] at hij hAij ⊢
      rw [← hAij, hij]
      congr 1; ext r; congr 1; ext c
      split_ifs with hcr
      · have hcm : (c : ℕ) < min m n := Nat.lt_min.mpr ⟨c.2, hcr ▸ r.2⟩
        rw [sliceTransform_conjInvol hL]
        have hsv_eq := singularValues_map_star (sliceTransform L A k) ⟨c, hcm⟩
        simp at hsv_eq
        simp [hsv_eq]
      · simp

/-- Theorem 2.9 (`t2.9`): if `A` and `B` are orthogonally equivalent under a doubly
real-preserving transformation `L`, then `G(A) = G(B)`. -/
theorem tsvdSingularTubal_eq_of_areOrthogonallyEquiv {p m n : ℕ}
    {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsDoublyRealPreserving L)
    {A B : TubalMatrix p m n} (heq : AreOrthogonallyEquiv L A B) :
    tsvdSingularTubal L A = tsvdSingularTubal L B := by
  rcases heq with ⟨Y, Z, hY, hZ, hAB⟩
  have hYu := (isOrthogonalTubalMatrix_iff_slice_unitary hL Y).mp hY
  have hZu := (isOrthogonalTubalMatrix_iff_slice_unitary hL Z).mp hZ
  have hsv : ∀ (k : Fin p) (l : Fin (min m n)),
      (Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (l : ℕ) =
        (Matrix.toEuclideanLin (sliceTransform L B k)).singularValues (l : ℕ) := by
    intro k l
    have hslice : sliceTransform L A k =
        sliceTransform L Y k * sliceTransform L B k * (sliceTransform L Z k).conjTranspose := by
      rw [hAB, sliceTransform_tubalMatMul hL.1, sliceTransform_tubalMatMul hL.1,
        sliceTransform_tubalMatTranspose hL]
    let u : Matrix.unitaryGroup (Fin m) ℂ := ⟨sliceTransform L Y k, hYu k⟩
    let v : Matrix.unitaryGroup (Fin n) ℂ := ⟨sliceTransform L Z k, hZu k⟩
    have hlin : Matrix.toEuclideanLin (sliceTransform L A k) =
        ((Matrix.UnitaryGroup.toLinearIsometryEquiv u :
            EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) ∘ₗ
          Matrix.toEuclideanLin (sliceTransform L B k)) ∘ₗ
          (Matrix.UnitaryGroup.toLinearIsometryEquiv (star v) :
            EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) := by
      rw [hslice]
      ext x
      simp [u, v, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        ← Matrix.star_eq_conjTranspose]
    rw [hlin, LinearMap.singularValues_comp_linearIsometryEquiv,
      LinearMap.singularValues_linearIsometryEquiv_comp]
  apply sliceTransform_injective hL.1.1
  ext k i j
  simp only [sliceTransform_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · have hjm : (j : ℕ) < min m n := Nat.lt_min.mpr ⟨hij ▸ i.2, j.2⟩
    have hA_d : tsvdSingularTubal L A i j =
        tubalDiagEntry (tsvdSingularTubal L A) ⟨j, hjm⟩ := by
      simp [tsvdSingularTubal, diagTubalMatrix, tubalDiagEntry, hij]
    have hB_d : tsvdSingularTubal L B i j =
        tubalDiagEntry (tsvdSingularTubal L B) ⟨j, hjm⟩ := by
      simp [tsvdSingularTubal, diagTubalMatrix, tubalDiagEntry, hij]
    rw [hA_d, hB_d, phiMap_tubalDiagEntry_tsvdSingularTubal hL,
      phiMap_tubalDiagEntry_tsvdSingularTubal hL, hsv k ⟨j, hjm⟩]
  · have hA0 : tsvdSingularTubal L A i j = 0 := by
      simp [tsvdSingularTubal, diagTubalMatrix, hij]
    have hB0 : tsvdSingularTubal L B i j = 0 := by
      simp [tsvdSingularTubal, diagTubalMatrix, hij]
    rw [hA0, hB0]

/-- Theorem 2.10 (`t2.10`): if `A = U *_L G(A) *_L Vᵀ` is a T-SVD factorization of `A` with
`S = G(A)`, then `G(S) = S` and `S` is s-diagonal. -/
theorem tsvdSingularTubal_tsvdSingularTubal {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (A : TubalMatrix p m n) :
    tsvdSingularTubal L (tsvdSingularTubal L A) = tsvdSingularTubal L A ∧
      IsSDiagTubalMatrix L (tsvdSingularTubal L A) := by
  obtain ⟨U, V, hU, hV, hdecomp⟩ := exists_tsvd hL A
  have heq : AreOrthogonallyEquiv L A (tsvdSingularTubal L A) := ⟨U, V, hU, hV, hdecomp⟩
  exact ⟨(tsvdSingularTubal_eq_of_areOrthogonallyEquiv hL heq).symm,
    tsvdSingularTubal_isSDiagTubalMatrix hL A⟩

/-- For any s-diagonal tubal matrix `S` under a doubly real-preserving transformation `L`,
`G(S) = S`. -/
theorem IsSDiagTubalMatrix.tsvdSingularTubal_eq_self {p m n : ℕ}
    {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsDoublyRealPreserving L)
    {S : TubalMatrix p m n} (hS : IsSDiagTubalMatrix L S) :
    tsvdSingularTubal L S = S := by
  apply sliceTransform_injective hL.1.1
  ext k i j
  simp only [sliceTransform_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · have hjm : (j : ℕ) < min m n := Nat.lt_min.mpr ⟨hij ▸ i.2, j.2⟩
    have hGS_d : tsvdSingularTubal L S i j =
        tubalDiagEntry (tsvdSingularTubal L S) ⟨j, hjm⟩ := by
      simp [tsvdSingularTubal, diagTubalMatrix, tubalDiagEntry, hij]
    have hS_d : S i j = tubalDiagEntry S ⟨j, hjm⟩ := by
      have hi_eq : i = ⟨j, Nat.lt_of_lt_of_le hjm (Nat.min_le_left m n)⟩ := Fin.ext hij
      have hj_eq : j = ⟨j, Nat.lt_of_lt_of_le hjm (Nat.min_le_right m n)⟩ := Fin.ext rfl
      rw [tubalDiagEntry_apply, ← hi_eq, ← hj_eq]
    rw [hGS_d, phiMap_tubalDiagEntry_tsvdSingularTubal hL]
    let d : ℕ → ℝ := fun r ↦
      if hr : r < min m n then (phiMap L (tubalDiagEntry S ⟨r, hr⟩) k).re else 0
    have hslice : sliceTransform L S k = rectDiagMatrix (𝕜 := ℂ) m n d := by
      ext a b
      simp only [sliceTransform_apply, rectDiagMatrix, Matrix.of_apply, d]
      by_cases hab : (a : ℕ) = (b : ℕ)
      · have hbm : (b : ℕ) < min m n := Nat.lt_min.mpr ⟨hab ▸ a.2, b.2⟩
        simp only [hab, ↓reduceIte, hbm, ↓reduceDIte]
        have ha_eq : a = ⟨b, Nat.lt_of_lt_of_le hbm (Nat.min_le_left m n)⟩ := Fin.ext hab
        have hb_eq : b = ⟨b, Nat.lt_of_lt_of_le hbm (Nat.min_le_right m n)⟩ := Fin.ext rfl
        have hSab : S a b = tubalDiagEntry S ⟨b, hbm⟩ := by
          rw [tubalDiagEntry_apply, ← ha_eq, ← hb_eq]
        rw [hSab]
        have him : (phiMap L (tubalDiagEntry S ⟨b, hbm⟩) k).im = 0 :=
          phiMap_isRealVec_of_isSymmetricTubal hL (hS.2.1 _) k
        exact Complex.ext rfl him
      · simp only [hab, ↓reduceIte, hS.1 a b hab, phiMap_zero, Pi.zero_apply]
    have hd_nonneg : ∀ r, 0 ≤ d r := by
      intro r
      dsimp only [d]
      split_ifs with hr
      · exact (hS.2.2.1 ⟨r, hr⟩).2 k
      · exact le_rfl
    have hd_anti : Antitone d := by
      intro r₁ r₂ hr12
      dsimp only [d]
      split_ifs with hr2 hr1 hr1
      · exact hS.2.2.2 ⟨r₁, hr1⟩ ⟨r₂, hr2⟩ (Fin.mk_le_mk.mpr hr12) k
      · exact False.elim (hr1 (lt_of_le_of_lt hr12 hr2))
      · exact (hS.2.2.1 ⟨r₁, hr1⟩).2 k
      · exact le_rfl
    have hsv := singularValues_rectDiagMatrix (𝕜 := ℂ) m n d hd_nonneg hd_anti ⟨j, hjm⟩
    dsimp only [d] at hsv
    simp only [hjm, ↓reduceDIte] at hsv
    rw [hslice, hsv, hS_d]
    have him : (phiMap L (tubalDiagEntry S ⟨j, hjm⟩) k).im = 0 :=
      phiMap_isRealVec_of_isSymmetricTubal hL (hS.2.1 _) k
    exact Complex.ext rfl him.symm
  · have hGS0 : tsvdSingularTubal L S i j = 0 := by
      simp [tsvdSingularTubal, diagTubalMatrix, hij]
    rw [hGS0, hS.1 i j hij, phiMap_zero, Pi.zero_apply]

end Papers.arxiv_2105_00793
