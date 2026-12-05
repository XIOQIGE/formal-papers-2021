module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Ziyan Luo, "Tubal Matrices",
   arXiv:2105.00793, https://arxiv.org/abs/2105.00793. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2105_00793.TubalMatrices

/-!
# Doubly Real-Preserving Unitary Transformations, Tubal Rank, and First Eckart–Young Theorem

Formalization of Sections 3.1 and 3.2 of Qi and Luo (`arXiv:2105.00793`):
closure of doubly real-preserving unitary transformations under right multiplication by orthogonal
matrices (Proposition 3.1), submultiplicativity and orthogonal invariance of the tubal Frobenius
norm, the tubal scalar value decay property (`e3.14`), characterizations of tubal rank
`Rank_t(A)`, and the First Eckart–Young-like theorem (Theorem 3.4).

## Main declarations

- `normDftMatrix_isDoublyRealPreservingUnitary`, `orthogonalGroup_isDoublyRealPreservingUnitary`:
  canonical examples of doubly real-preserving unitary transformations.
- `IsDoublyRealPreservingUnitary.mul_orthogonal`: Proposition 3.1 (`p3.1`).
- `tubalNorm_tubalMul_le`, `tubalFrobNorm_tubalMatMul_le`,
  `tubalFrobNorm_tubalMatMul_of_isOrthogonal`: Section 3.1 norm inequalities (a)–(c).
- `IsSDiagTubalMatrix.tubalNorm_diag_antitone`, `tSingularValue_antitone`: tubal scalar value
  decay property (`e3.14`).
- `tubalRank_eq_sup_rank_sliceTransform`, `exists_tubalMatMul_of_tubalRank_eq`,
  `tubalRank_tubalMatMul_le`, `tubalRank_eq_sInf_factorization`: Section 3.2 tubal rank results.
- `tsvdTruncatedSingularTubal`, `tsvdTruncatedApprox`, `first_eckart_young`: Theorem 3.4 (`t3.4`).

## Source correspondence

Corresponds to Sections 3.1 and 3.2 (`p3.1`, `e3.14`, `t3.4`) of
`main.tex`.
-/

public section

namespace Papers.arxiv_2105_00793

open scoped Matrix.Norms.Frobenius

/-! ### Section 3.1: Doubly Real-Preserving Unitary Transformations -/

/-- The normalized DFT matrix `(1 / √p) F` is a doubly real-preserving unitary transformation for
every positive `p`. -/
theorem normDftMatrix_isDoublyRealPreservingUnitary (p : ℕ) [NeZero p] :
    IsDoublyRealPreservingUnitary (normDftMatrix p) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hsqrt_ne : Real.sqrt p ≠ 0 := Real.sqrt_ne_zero'.mpr hp_pos
  have hscale_unit : IsUnit ((Real.sqrt p)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) :=
    IsUnit.smul (Units.mk0 (Real.sqrt p)⁻¹ (inv_ne_zero hsqrt_ne)) isUnit_one
  have hrel : normDftMatrix p =
      unnormDftMatrix p *
        (((Real.sqrt p)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).map Complex.ofReal) := by
    ext k j
    simp only [normDftMatrix, Matrix.dftMatrix, unnormDftMatrix, Matrix.mul_apply,
      Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, Complex.ofReal_inv]
      ring
    · intro x _ hxj
      simp [hxj]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  exact ⟨hrel ▸ (unnormDftMatrix_isDoublyRealPreserving p).mul_real_isUnit hscale_unit,
    Matrix.dftMatrix_mem_unitaryGroup p⟩

private lemma isUnit_of_mem_orthogonalGroup {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin p) ℝ) : IsUnit P := by
  rw [Matrix.mem_orthogonalGroup_iff] at hP
  have hdet : P.det * P.transpose.det = 1 := by
    rw [← Matrix.det_mul, hP, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det P).mpr (Ne.isUnit (left_ne_zero_of_mul_eq_one hdet))

private lemma unitaryGroup_map_ofReal' {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    P.map Complex.ofReal ∈ Matrix.unitaryGroup (Fin p) ℂ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hP
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have hij := congr_arg Complex.ofReal (congr_fun (congr_fun hP i) j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.star_apply, Matrix.map_apply,
    Matrix.one_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def,
    Complex.conj_ofReal] at hij ⊢
  rw [hij]
  split_ifs <;> simp

/-- Every real orthogonal matrix `P ∈ O(p)` defines a doubly real-preserving unitary
transformation. -/
theorem orthogonalGroup_isDoublyRealPreservingUnitary {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    IsDoublyRealPreservingUnitary (P.map Complex.ofReal) :=
  ⟨real_isUnit_isDoublyRealPreserving (isUnit_of_mem_orthogonalGroup hP),
    unitaryGroup_map_ofReal' hP⟩

/-- Proposition 3.1 (`p3.1`): the product `L P` of a `p × p` doubly real-preserving unitary matrix
`L` and any `p × p` orthogonal matrix `P` is a doubly real-preserving unitary matrix. -/
theorem IsDoublyRealPreservingUnitary.mul_orthogonal {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreservingUnitary L) {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    IsDoublyRealPreservingUnitary (L * P.map Complex.ofReal) :=
  ⟨hL.1.mul_real_isUnit (isUnit_of_mem_orthogonalGroup hP),
    Submonoid.mul_mem _ hL.2 (unitaryGroup_map_ofReal' hP)⟩

private lemma frobenius_norm_sq_eq_sum_normSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    ‖M‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (M i j) := by
  have hnonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq]

private lemma frobenius_norm_unitary_mul {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (M : Matrix (Fin m) (Fin n) ℂ) :
    ‖U * M‖ = ‖M‖ := by
  have hu : U.conjTranspose * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have h1 : 0 ≤ ‖U * M‖ := norm_nonneg _
  have h2 : 0 ≤ ‖M‖ := norm_nonneg _
  suffices hsq : ‖U * M‖ ^ 2 = ‖M‖ ^ 2 by nlinarith
  rw [frobenius_norm_sq_eq_sum_normSq, frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnormSq : ∀ z : ℂ, (Complex.normSq z : ℂ) = starRingEnd ℂ z * z := fun z ↦ by
    apply Complex.ext <;> simp [Complex.normSq_apply]; ring
  have hcol : ((∑ i : Fin m, Complex.normSq ((U * M) i j) : ℝ) : ℂ) =
      ((∑ r : Fin m, Complex.normSq (M r j) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, hnormSq, Matrix.mul_apply, map_sum, map_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    have hrow : ∑ c : Fin m, ((starRingEnd ℂ) (M r j) * M c j) *
        (∑ i : Fin m, (starRingEnd ℂ) (U i r) * U i c) =
        (starRingEnd ℂ) (M r j) * M r j := by
      rw [Finset.sum_eq_single r]
      · have hrr := congr_fun (congr_fun hu r) r
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          Complex.star_def, ↓reduceIte] at hrr
        rw [hrr, mul_one]
      · intro c _ hcr
        have hrc := congr_fun (congr_fun hu r) c
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          Complex.star_def, hcr.symm, ↓reduceIte] at hrc
        rw [hrc, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    calc
      ∑ c : Fin m, ∑ i : Fin m,
          (starRingEnd ℂ) (U i r) * (starRingEnd ℂ) (M r j) * (U i c * M c j)
        = ∑ c : Fin m, ((starRingEnd ℂ) (M r j) * M c j) *
            (∑ i : Fin m, (starRingEnd ℂ) (U i r) * U i c) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = (starRingEnd ℂ) (M r j) * M r j := hrow
  have hreal := congr_arg Complex.re hcol
  simp only [Complex.ofReal_re] at hreal
  exact hreal

/-- Unitary Parseval identity for `φ_L`: when `L` is unitary, `|a|² = ∑_k ‖φ_L(a)(k)‖²`. -/
theorem tubalNorm_sq_eq_sum_normSq_phiMap {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreservingUnitary L) (a : Fin p → ℝ) :
    tubalNorm a ^ 2 = ∑ k : Fin p, Complex.normSq (phiMap L a k) := by
  let A : Matrix (Fin p) (Fin 1) ℂ := Matrix.of fun i _ ↦ (a i : ℂ)
  have hmul : L * A = Matrix.of fun k _ ↦ phiMap L a k := by
    ext k _
    simp [A, phiMap_apply, Matrix.mul_apply]
  have hnorm := frobenius_norm_unitary_mul hL.2 A
  have hsq : ‖L * A‖ ^ 2 = ‖A‖ ^ 2 := by rw [hnorm]
  rw [hmul, frobenius_norm_sq_eq_sum_normSq, frobenius_norm_sq_eq_sum_normSq] at hsq
  simp only [A, Matrix.of_apply, Fintype.sum_unique, Complex.normSq_ofReal, ← sq] at hsq
  rw [tubalNorm_sq, ← hsq]

/-- Slice-wise Frobenius norm squared identity: `‖A‖_F² = ∑_k ∑_i ∑_j ‖Φ_L(A)(k)_{ij}‖²`. -/
theorem tubalFrobNorm_sq_eq_sum_slice {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreservingUnitary L) (A : TubalMatrix p m n) :
    tubalFrobNorm A ^ 2 =
      ∑ k : Fin p, ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (sliceTransform L A k i j) := by
  rw [tubalFrobNorm_sq]
  simp_rw [tubalNorm_sq_eq_sum_normSq_phiMap hL, sliceTransform_apply]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin m)) (t := Finset.univ (α := Fin p))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm

/-- Squared Frobenius norm of `bldgTransform L A` equals `tubalFrobNorm A ^ 2`. -/
theorem frobenius_bldgTransform_sq {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreservingUnitary L) (A : TubalMatrix p m n) :
    ‖bldgTransform L A‖ ^ 2 = tubalFrobNorm A ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin m × Fin p, ∑ j : Fin n × Fin p,
      ‖Matrix.blockDiagonal (sliceTransform L A) i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [bldgTransform_def, Matrix.frobenius_norm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul hnonneg]
  norm_num
  rw [tubalFrobNorm_sq_eq_sum_slice hL, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp only [Matrix.blockDiagonal_apply, ↓reduceIte, Complex.normSq_eq_norm_sq]
  · intro k' _ hk'
    simp [Matrix.blockDiagonal_apply, hk'.symm]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Identity `‖A‖_F = ‖Bldg(Φ_L(A))‖_F` for any doubly real-preserving unitary `L`. -/
theorem tubalFrobNorm_eq_frobenius_bldgTransform {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreservingUnitary L) (A : TubalMatrix p m n) :
    tubalFrobNorm A = ‖bldgTransform L A‖ := by
  have h1 := tubalFrobNorm_nonneg A
  have h2 : 0 ≤ ‖bldgTransform L A‖ := norm_nonneg _
  have hsq := frobenius_bldgTransform_sq hL A
  nlinarith

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s')
    have hs0 : 0 ≤ ∑ i ∈ s', f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Section 3.1 Proposition (a): for any doubly real-preserving unitary `L` and tubal scalars
`a, b ∈ 𝕂_p`, `|a ⊙_L b| ≤ |a| |b|`. -/
theorem tubalNorm_tubalMul_le {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreservingUnitary L) (a b : Fin p → ℝ) :
    tubalNorm (tubalMul L a b) ≤ tubalNorm a * tubalNorm b := by
  have hnonneg : 0 ≤ tubalNorm (tubalMul L a b) := tubalNorm_nonneg _
  have hnonnegR : 0 ≤ tubalNorm a * tubalNorm b :=
    mul_nonneg (tubalNorm_nonneg _) (tubalNorm_nonneg _)
  suffices hsq : tubalNorm (tubalMul L a b) ^ 2 ≤ (tubalNorm a * tubalNorm b) ^ 2 by nlinarith
  rw [mul_pow, tubalNorm_sq_eq_sum_normSq_phiMap hL, tubalNorm_sq_eq_sum_normSq_phiMap hL,
    tubalNorm_sq_eq_sum_normSq_phiMap hL]
  simp_rw [Complex.normSq_eq_norm_sq]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun k : Fin p ↦ ‖phiMap L a k‖) (fun k : Fin p ↦ ‖phiMap L b k‖)
  have hcs_sq : (∑ k : Fin p, ‖phiMap L a k‖ * ‖phiMap L b k‖) ^ 2 ≤
      (∑ k : Fin p, ‖phiMap L a k‖ ^ 2) * (∑ k : Fin p, ‖phiMap L b k‖ ^ 2) := by
    have h0a : 0 ≤ ∑ k : Fin p, ‖phiMap L a k‖ * ‖phiMap L b k‖ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h0b : 0 ≤ Real.sqrt (∑ k : Fin p, ‖phiMap L a k‖ ^ 2) *
        Real.sqrt (∑ k : Fin p, ‖phiMap L b k‖ ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hmul_sq : (Real.sqrt (∑ k : Fin p, ‖phiMap L a k‖ ^ 2) *
        Real.sqrt (∑ k : Fin p, ‖phiMap L b k‖ ^ 2)) ^ 2 =
        (∑ k : Fin p, ‖phiMap L a k‖ ^ 2) * (∑ k : Fin p, ‖phiMap L b k‖ ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    nlinarith
  calc
    ∑ k : Fin p, ‖phiMap L (tubalMul L a b) k‖ ^ 2
      = ∑ k : Fin p, (‖phiMap L a k‖ * ‖phiMap L b k‖) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk := congr_fun (phiMap_tubalMul hL.1.1 a b) k
        simp only [hadamardVec_apply] at hk
        rw [hk, norm_mul]
    _ ≤ (∑ k : Fin p, ‖phiMap L a k‖ * ‖phiMap L b k‖) ^ 2 :=
        sum_sq_le_sq_sum_nonneg Finset.univ _ fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    _ ≤ (∑ k : Fin p, ‖phiMap L a k‖ ^ 2) * (∑ k : Fin p, ‖phiMap L b k‖ ^ 2) := hcs_sq

/-- Section 3.1 Proposition (b): for any doubly real-preserving unitary `L`,
`‖A *_L B‖_F ≤ ‖A‖_F ‖B‖_F`. -/
theorem tubalFrobNorm_tubalMatMul_le {p m r n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreservingUnitary L) (A : TubalMatrix p m r) (B : TubalMatrix p r n) :
    tubalFrobNorm (tubalMatMul L A B) ≤ tubalFrobNorm A * tubalFrobNorm B := by
  rw [tubalFrobNorm_eq_frobenius_bldgTransform hL, tubalFrobNorm_eq_frobenius_bldgTransform hL,
    tubalFrobNorm_eq_frobenius_bldgTransform hL]
  have hbldg : bldgTransform L (tubalMatMul L A B) = bldgTransform L A * bldgTransform L B := by
    rw [bldgTransform_def, bldgTransform_def, bldgTransform_def, ← Matrix.blockDiagonal_mul]
    congr 1
    funext k
    exact sliceTransform_tubalMatMul hL.1.1 A B k
  rw [hbldg]
  exact Matrix.frobenius_norm_mul _ _

/-- Section 3.1 Proposition (c): if `A` is an orthogonal tubal matrix,
then `‖A *_L B‖_F = ‖B‖_F`. -/
theorem tubalFrobNorm_tubalMatMul_of_isOrthogonal {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreservingUnitary L) {A : TubalMatrix p m m}
    (hA : IsOrthogonalTubalMatrix L A) (B : TubalMatrix p m n) :
    tubalFrobNorm (tubalMatMul L A B) = tubalFrobNorm B := by
  have h1 := tubalFrobNorm_nonneg (tubalMatMul L A B)
  have h2 := tubalFrobNorm_nonneg B
  suffices hsq : tubalFrobNorm (tubalMatMul L A B) ^ 2 = tubalFrobNorm B ^ 2 by nlinarith
  rw [tubalFrobNorm_sq_eq_sum_slice hL, tubalFrobNorm_sq_eq_sum_slice hL]
  have hu := (isOrthogonalTubalMatrix_iff_slice_unitary hL.1 A).mp hA
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hslice_norm : ‖sliceTransform L (tubalMatMul L A B) k‖ ^ 2 =
      ‖sliceTransform L B k‖ ^ 2 := by
    rw [sliceTransform_tubalMatMul hL.1.1, frobenius_norm_unitary_mul (hu k)]
  rw [← frobenius_norm_sq_eq_sum_normSq, ← frobenius_norm_sq_eq_sum_normSq, hslice_norm]

/-- Tubal Scalar Value Decay Property (`e3.14`): for any doubly real-preserving unitary `L` and
s-diagonal tubal matrix `S`, `|s_{0,0}| ≥ |s_{1,1}| ≥ ⋯ ≥ |s_{min(m,n)-1, min(m,n)-1}|`. -/
theorem IsSDiagTubalMatrix.tubalNorm_diag_antitone {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreservingUnitary L) {S : TubalMatrix p m n} (hS : IsSDiagTubalMatrix L S) :
    Antitone (fun i : Fin (min m n) ↦ tubalNorm (tubalDiagEntry S i)) := by
  intro i j hij
  have h1 := tubalNorm_nonneg (tubalDiagEntry S j)
  have h2 := tubalNorm_nonneg (tubalDiagEntry S i)
  suffices hsq : tubalNorm (tubalDiagEntry S j) ^ 2 ≤ tubalNorm (tubalDiagEntry S i) ^ 2 by
    nlinarith
  rw [tubalNorm_sq_eq_sum_normSq_phiMap hL, tubalNorm_sq_eq_sum_normSq_phiMap hL]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsym_i : IsRealVec (phiMap L (tubalDiagEntry S i)) :=
    phiMap_isRealVec_of_isSymmetricTubal hL.1 (hS.2.1 i)
  have hsym_j : IsRealVec (phiMap L (tubalDiagEntry S j)) :=
    phiMap_isRealVec_of_isSymmetricTubal hL.1 (hS.2.1 j)
  have hre_i : phiMap L (tubalDiagEntry S i) k =
      ((phiMap L (tubalDiagEntry S i) k).re : ℂ) :=
    Complex.ext rfl (hsym_i k)
  have hre_j : phiMap L (tubalDiagEntry S j) k =
      ((phiMap L (tubalDiagEntry S j) k).re : ℂ) :=
    Complex.ext rfl (hsym_j k)
  rw [hre_i, hre_j, Complex.normSq_ofReal, Complex.normSq_ofReal]
  have hnonneg_j : 0 ≤ (phiMap L (tubalDiagEntry S j) k).re := (hS.2.2.1 j).2 k
  have hle : (phiMap L (tubalDiagEntry S j) k).re ≤ (phiMap L (tubalDiagEntry S i) k).re :=
    hS.2.2.2 i j hij k
  nlinarith

/-- The T-singular values `σ_0 ≥ σ_1 ≥ ⋯ ≥ σ_{min(m,n)-1}` are nonincreasing for any doubly
real-preserving unitary transformation `L`. -/
theorem tSingularValue_antitone {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreservingUnitary L) (A : TubalMatrix p m n) :
    Antitone (tSingularValue L A) :=
  (tsvdSingularTubal_isSDiagTubalMatrix hL.1 A).tubalNorm_diag_antitone hL

/-! ### Section 3.2: Tubal Rank and First Eckart–Young-Like Theorem -/

/-- Equation in Section 3.2: `Rank_t(A) = max { Rank(Φ_L(A)(k)) : k = 1, ..., p }`. -/
theorem tubalRank_eq_sup_rank_sliceTransform {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (A : TubalMatrix p m n) :
    tubalRank L A = Finset.univ.sup fun k : Fin p ↦ (sliceTransform L A k).rank := by
  let R : ℕ := Finset.univ.sup fun k : Fin p ↦ (sliceTransform L A k).rank
  have hR_le : R ≤ min m n := by
    refine Finset.sup_le fun k _ ↦ ?_
    exact le_min (sliceTransform L A k).rank_le_height (sliceTransform L A k).rank_le_width
  have hiff : ∀ i : Fin (min m n), tSingularValue L A i ≠ 0 ↔ (i : ℕ) < R := by
    intro i
    rw [tSingularValue, ne_eq, tubalNorm_eq_zero]
    have hphi_zero : tubalDiagEntry (tsvdSingularTubal L A) i = 0 ↔
        ∀ k : Fin p, (Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (i : ℕ) = 0 := by
      constructor
      · intro hz k
        have hk := congr_fun (congr_arg (phiMap L) hz) k
        rw [phiMap_tubalDiagEntry_tsvdSingularTubal hL, phiMap_zero, Pi.zero_apply] at hk
        exact Complex.ofReal_eq_zero.mp hk
      · intro hall
        ext q
        have h1 := congr_fun (congr_arg (phiInvComplex L) (by
          ext k
          rw [phiMap_tubalDiagEntry_tsvdSingularTubal hL, hall k, Complex.ofReal_zero,
            Pi.zero_apply] :
            phiMap L (tubalDiagEntry (tsvdSingularTubal L A) i) = 0)) q
        rw [phiInvComplex_phiMap hL.1.1] at h1
        simpa using congr_arg Complex.re h1
    rw [hphi_zero]
    simp only [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    constructor
    · intro hnot
      push Not at hnot
      rcases hnot with ⟨k, hk⟩
      exact lt_of_lt_of_le hk
        (Finset.le_sup (f := fun k ↦ (sliceTransform L A k).rank) (Finset.mem_univ k))
    · intro hlt hall
      have hsup : R ≤ (i : ℕ) := Finset.sup_le fun k _ ↦ hall k
      omega
  have hfilter : (Finset.univ.filter fun i : Fin (min m n) ↦ tSingularValue L A i ≠ 0) =
      Finset.univ.filter fun i : Fin (min m n) ↦ (i : ℕ) < R := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
  rw [tubalRank, hfilter]
  have hbij : (Finset.univ.filter fun i : Fin (min m n) ↦ (i : ℕ) < R).card =
      (Finset.range R).card := by
    refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro x hx
      have hxr := Finset.mem_range.mp hx
      exact ⟨⟨x, lt_of_lt_of_le hxr hR_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxr⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Section 3.2 Theorem (b): `Rank_t(B *_L C) ≤ min { Rank_t(B), Rank_t(C) }`. -/
theorem tubalRank_tubalMatMul_le {p m r n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (B : TubalMatrix p m r) (C : TubalMatrix p r n) :
    tubalRank L (tubalMatMul L B C) ≤ min (tubalRank L B) (tubalRank L C) := by
  rw [tubalRank_eq_sup_rank_sliceTransform hL, tubalRank_eq_sup_rank_sliceTransform hL,
    tubalRank_eq_sup_rank_sliceTransform hL]
  refine le_min ?_ ?_
  · refine Finset.sup_le fun k _ ↦ ?_
    rw [sliceTransform_tubalMatMul hL.1]
    exact le_trans (Matrix.rank_mul_le_left _ _)
      (Finset.le_sup (f := fun k ↦ (sliceTransform L B k).rank) (Finset.mem_univ k))
  · refine Finset.sup_le fun k _ ↦ ?_
    rw [sliceTransform_tubalMatMul hL.1]
    exact le_trans (Matrix.rank_mul_le_right _ _)
      (Finset.le_sup (f := fun k ↦ (sliceTransform L C k).rank) (Finset.mem_univ k))

/-- Section 3.2 Theorem (a): if `Rank_t(A) = r`, then there exist `B ∈ 𝕂_p^{m × r}` and
`C ∈ 𝕂_p^{r × n}` such that `A = B *_L C` and `Rank_t(B) = Rank_t(C) = r`. -/
theorem exists_tubalMatMul_of_tubalRank_eq {p m n r : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (A : TubalMatrix p m n) (hr : tubalRank L A = r) :
    ∃ (B : TubalMatrix p m r) (C : TubalMatrix p r n),
      A = tubalMatMul L B C ∧ tubalRank L B = r ∧ tubalRank L C = r := by
  have hr_min : r ≤ min m n := by
    rw [← hr]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hr_m : r ≤ m := le_trans hr_min (Nat.min_le_left m n)
  have hr_n : r ≤ n := le_trans hr_min (Nat.min_le_right m n)
  obtain ⟨U, V, hU, hV, hdecomp⟩ := exists_tsvd hL A
  let S := tsvdSingularTubal L A
  let US := tubalMatMul L U S
  let Vt := tubalMatTranspose L V
  let B : TubalMatrix p m r := Matrix.of fun i l ↦ US i ⟨l, Nat.lt_of_lt_of_le l.2 hr_n⟩
  let C : TubalMatrix p r n := Matrix.of fun l j ↦ Vt ⟨l, Nat.lt_of_lt_of_le l.2 hr_n⟩ j
  have hS_zero : ∀ l : Fin n, r ≤ (l : ℕ) → ∀ i : Fin m, S i l = 0 := by
    intro l hl i
    by_cases hil : (i : ℕ) = (l : ℕ)
    · have hsv0 : ∀ k : Fin p,
          (Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (l : ℕ) = 0 := by
        intro k
        rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
          ← Matrix.rank_eq_finrank_range_toEuclideanLin]
        have hsup := hr
        rw [tubalRank_eq_sup_rank_sliceTransform hL] at hsup
        exact le_trans (le_trans (Finset.le_sup (f := fun k ↦ (sliceTransform L A k).rank)
          (Finset.mem_univ k)) (le_of_eq hsup)) hl
      simp only [S, tsvdSingularTubal, diagTubalMatrix_apply]
      split_ifs
      · ext q
        simp [phiInvMap_apply, hil, hsv0]
      · rfl
    · simp only [S, tsvdSingularTubal, diagTubalMatrix_apply]
      split_ifs
      · rfl
  have hABC : A = tubalMatMul L B C := by
    rw [hdecomp]
    ext i j k
    have hsplit : (∑ l : Fin n, tubalMul L (tubalMatMul L U S i l) (tubalMatTranspose L V l j) k) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ (l : ℕ) < r),
          tubalMul L (tubalMatMul L U S i l) (tubalMatTranspose L V l j) k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hnot ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hUS0 : tubalMatMul L U S i l = 0 := by
        ext q
        simp only [tubalMatMul_apply, Pi.zero_apply]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [hS_zero l hnot s, tubalMul_zero hL.1, Pi.zero_apply]
      rw [hUS0, zero_tubalMul hL.1, Pi.zero_apply]
    simp only [tubalMatMul_apply]
    rw [hsplit]
    refine Finset.sum_bij
      (fun (l : Fin n) (hl : l ∈ Finset.univ.filter (fun l : Fin n ↦ (l : ℕ) < r)) ↦
        (⟨(l : ℕ), (Finset.mem_filter.mp hl).2⟩ : Fin r))
      ?_ ?_ ?_ ?_
    · intro l _; exact Finset.mem_univ _
    · intro l₁ _ l₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro l _
      exact ⟨⟨(l : ℕ), Nat.lt_of_lt_of_le l.2 hr_n⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, Fin.ext rfl⟩
    · intro l _; simp only [B, C, US, Vt, Matrix.of_apply]
  have hB_le : tubalRank L B ≤ r := by
    rw [tubalRank_eq_sup_rank_sliceTransform hL]
    refine Finset.sup_le fun k _ ↦ (sliceTransform L B k).rank_le_width
  have hC_le : tubalRank L C ≤ r := by
    rw [tubalRank_eq_sup_rank_sliceTransform hL]
    refine Finset.sup_le fun k _ ↦ (sliceTransform L C k).rank_le_height
  have hmin_ge : r ≤ min (tubalRank L B) (tubalRank L C) := by
    calc
      r = tubalRank L A := hr.symm
      _ = tubalRank L (tubalMatMul L B C) := congr_arg (tubalRank L) hABC
      _ ≤ min (tubalRank L B) (tubalRank L C) := tubalRank_tubalMatMul_le hL B C
  exact ⟨B, C, hABC, le_antisymm hB_le (le_trans hmin_ge (Nat.min_le_left _ _)),
    le_antisymm hC_le (le_trans hmin_ge (Nat.min_le_right _ _))⟩

/-- Section 3.2 Theorem (c):
`Rank_t(A) = min { r : A = B *_L C, B ∈ 𝕂_p^{m × r}, C ∈ 𝕂_p^{r × n} }`. -/
theorem tubalRank_eq_sInf_factorization {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (A : TubalMatrix p m n) :
    tubalRank L A =
      sInf {r : ℕ | ∃ (B : TubalMatrix p m r) (C : TubalMatrix p r n), A = tubalMatMul L B C} := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ?_ ?_
    · obtain ⟨B, C, hABC, _, _⟩ := exists_tubalMatMul_of_tubalRank_eq hL A rfl
      exact ⟨tubalRank L A, B, C, hABC⟩
    · rintro r ⟨B, C, rfl⟩
      have h1 := tubalRank_tubalMatMul_le hL B C
      have h2 : tubalRank L B ≤ r := by
        rw [tubalRank_eq_sup_rank_sliceTransform hL]
        exact Finset.sup_le fun k _ ↦ (sliceTransform L B k).rank_le_width
      exact le_trans h1 (le_trans (Nat.min_le_left _ _) h2)
  · refine csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ?_
    obtain ⟨B, C, hABC, _, _⟩ := exists_tubalMatMul_of_tubalRank_eq hL A rfl
    exact ⟨B, C, hABC⟩

/-- Truncated s-diagonal factor `S_i = diag(s_{0,0}, ..., s_{i-1,i-1}, 0, ..., 0)` (0-indexed cutoff
`i : ℕ`). -/
noncomputable def tsvdTruncatedSingularTubal {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (A : TubalMatrix p m n) (i : ℕ) : TubalMatrix p m n :=
  diagTubalMatrix fun l : Fin (min m n) ↦
    if (l : ℕ) < i then tubalDiagEntry (tsvdSingularTubal L A) l else 0

/-- Rank-`i` T-SVD approximation `A_i = U *_L S_i *_L Vᵀ` (0-indexed cutoff `i : ℕ`). -/
noncomputable def tsvdTruncatedApprox {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (U : TubalMatrix p m m) (V : TubalMatrix p n n) (A : TubalMatrix p m n) (i : ℕ) :
    TubalMatrix p m n :=
  tubalMatMul L (tubalMatMul L U (tsvdTruncatedSingularTubal L A i)) (tubalMatTranspose L V)

private lemma sliceTransform_tsvdTruncatedSingularTubal {p m n : ℕ}
    {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsDoublyRealPreserving L) (A : TubalMatrix p m n)
    (i : ℕ) (k : Fin p) :
    sliceTransform L (tsvdTruncatedSingularTubal L A i) k =
      Matrix.of fun r : Fin m ↦ fun c : Fin n ↦
        if (r : ℕ) = (c : ℕ) ∧ (r : ℕ) < i then
          ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (r : ℕ) : ℂ)
        else 0 := by
  ext r c
  simp only [sliceTransform_apply, tsvdTruncatedSingularTubal, diagTubalMatrix_apply,
    Matrix.of_apply]
  by_cases hrc : (r : ℕ) = (c : ℕ)
  · have hrm : (r : ℕ) < min m n := Nat.lt_min.mpr ⟨r.2, hrc ▸ c.2⟩
    have hcm : (c : ℕ) < min m n := hrc ▸ hrm
    have hfin : (⟨(c : ℕ), hcm⟩ : Fin (min m n)) = ⟨r, hrm⟩ := Fin.ext hrc.symm
    by_cases hri : (r : ℕ) < i
    · have hci : (c : ℕ) < i := hrc ▸ hri
      simp only [hrc, ↓reduceIte, hcm, ↓reduceDIte, hci, hfin, and_self]
      rw [phiMap_tubalDiagEntry_tsvdSingularTubal hL]
      simp [hrc]
    · have hci : ¬ (c : ℕ) < i := hrc ▸ hri
      simp [hrc, hcm, hci]
  · simp [hrc]

/-- The truncated T-SVD approximation `A_i` has tubal rank at most `i`. -/
theorem tubalRank_tsvdTruncatedApprox_le {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (U : TubalMatrix p m m) (V : TubalMatrix p n n)
    (A : TubalMatrix p m n) (i : ℕ) :
    tubalRank L (tsvdTruncatedApprox L U V A i) ≤ i := by
  have hS_le : tubalRank L (tsvdTruncatedSingularTubal L A i) ≤ i := by
    rw [tubalRank_eq_sup_rank_sliceTransform hL]
    refine Finset.sup_le fun k _ ↦ ?_
    rw [sliceTransform_tsvdTruncatedSingularTubal hL]
    let M : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun r : Fin m ↦ fun c : Fin n ↦
      if (r : ℕ) = (c : ℕ) ∧ (r : ℕ) < i then
        ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (r : ℕ) : ℂ)
      else 0
    let M1 : Matrix (Fin m) (Fin (min n i)) ℂ := Matrix.of fun r c ↦
      M r ⟨c, Nat.lt_of_lt_of_le c.2 (Nat.min_le_left n i)⟩
    let M2 : Matrix (Fin (min n i)) (Fin n) ℂ := Matrix.of fun c c' ↦
      if (c : ℕ) = (c' : ℕ) then 1 else 0
    have hM_fac : M = M1 * M2 := by
      ext r c'
      simp only [M1, M2, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
      by_cases hc' : (c' : ℕ) < min n i
      · rw [Finset.sum_eq_single ⟨c', hc'⟩]
        · simp
        · intro c _ hne
          have hne' : (c : ℕ) ≠ (c' : ℕ) := fun h ↦ hne (Fin.ext h)
          simp [hne']
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · have hzero : M r c' = 0 := by
          simp only [M, Matrix.of_apply]
          split_ifs with h
          · omega
          · rfl
        rw [hzero]
        symm
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hne : (c : ℕ) ≠ (c' : ℕ) := fun h ↦ hc' (h ▸ c.2)
        simp [hne]
    calc
      M.rank = (M1 * M2).rank := congr_arg Matrix.rank hM_fac
      _ ≤ M1.rank := Matrix.rank_mul_le_left M1 M2
      _ ≤ min n i := M1.rank_le_width
      _ ≤ i := Nat.min_le_right n i
  calc
    tubalRank L (tsvdTruncatedApprox L U V A i)
      ≤ min (tubalRank L (tubalMatMul L U (tsvdTruncatedSingularTubal L A i)))
          (tubalRank L (tubalMatTranspose L V)) :=
        tubalRank_tubalMatMul_le hL _ _
    _ ≤ tubalRank L (tubalMatMul L U (tsvdTruncatedSingularTubal L A i)) := Nat.min_le_left _ _
    _ ≤ min (tubalRank L U) (tubalRank L (tsvdTruncatedSingularTubal L A i)) :=
        tubalRank_tubalMatMul_le hL _ _
    _ ≤ tubalRank L (tsvdTruncatedSingularTubal L A i) := Nat.min_le_right _ _
    _ ≤ i := hS_le

private lemma tubalMatMul_sub_left {p m s n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsRealPreserving L) (A : TubalMatrix p m s) (B C : TubalMatrix p s n) :
    tubalMatMul L A (B - C) = tubalMatMul L A B - tubalMatMul L A C := by
  ext i j k
  simp only [tubalMatMul_apply, Matrix.sub_apply, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsub : B l j - C l j = B l j + (-1 : ℝ) • C l j := by ext q; simp [sub_eq_add_neg]
  rw [hsub, tubalMul_add hL, tubalMul_comm hL (A i l) (-1 • C l j), tubalMul_smul hL,
    tubalMul_comm hL (C l j) (A i l)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, ← sub_eq_add_neg]

private lemma tubalMatMul_sub_right {p m s n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsRealPreserving L) (A B : TubalMatrix p m s) (C : TubalMatrix p s n) :
    tubalMatMul L (A - B) C = tubalMatMul L A C - tubalMatMul L B C := by
  ext i j k
  simp only [tubalMatMul_apply, Matrix.sub_apply, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsub : A i l - B i l = A i l + (-1 : ℝ) • B i l := by ext q; simp [sub_eq_add_neg]
  rw [hsub, add_tubalMul hL, tubalMul_comm hL, tubalMul_smul hL, tubalMul_comm hL]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, ← sub_eq_add_neg]

private lemma frobenius_norm_mul_unitary {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ‖M * V‖ = ‖M‖ := by
  have h1 : ‖(M * V).conjTranspose‖ = ‖M * V‖ := by
    have h0a : 0 ≤ ‖(M * V).conjTranspose‖ := norm_nonneg _
    have h0b : 0 ≤ ‖M * V‖ := norm_nonneg _
    suffices hsq : ‖(M * V).conjTranspose‖ ^ 2 = ‖M * V‖ ^ 2 by nlinarith
    rw [frobenius_norm_sq_eq_sum_normSq, frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.conjTranspose_apply, Complex.normSq_conj]
  have h2 : ‖M.conjTranspose‖ = ‖M‖ := by
    have h0a : 0 ≤ ‖M.conjTranspose‖ := norm_nonneg _
    have h0b : 0 ≤ ‖M‖ := norm_nonneg _
    suffices hsq : ‖M.conjTranspose‖ ^ 2 = ‖M‖ ^ 2 by nlinarith
    rw [frobenius_norm_sq_eq_sum_normSq, frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.conjTranspose_apply, Complex.normSq_conj]
  rw [← h1, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose,
    frobenius_norm_unitary_mul (Unitary.star_mem hV), h2]

/-- Approximation error identity `‖A - A_i‖_F² = τ_i²` in Theorem 3.4. -/
theorem tubalFrobNorm_sub_tsvdTruncatedApprox_sq {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreservingUnitary L) {U : TubalMatrix p m m} {V : TubalMatrix p n n}
    (hU : IsOrthogonalTubalMatrix L U) (hV : IsOrthogonalTubalMatrix L V)
    {A : TubalMatrix p m n}
    (hdecomp : A = tubalMatMul L (tubalMatMul L U (tsvdSingularTubal L A)) (tubalMatTranspose L V))
    (i : ℕ) :
    tubalFrobNorm (A - tsvdTruncatedApprox L U V A i) ^ 2 = tubalTailEnergy L A i ^ 2 := by
  have hdiff : A - tsvdTruncatedApprox L U V A i =
      tubalMatMul L (tubalMatMul L U (tsvdSingularTubal L A - tsvdTruncatedSingularTubal L A i))
        (tubalMatTranspose L V) := by
    conv_lhs => arg 1; rw [hdecomp]
    rw [tsvdTruncatedApprox, ← tubalMatMul_sub_right hL.1.1, ← tubalMatMul_sub_left hL.1.1]
  rw [hdiff, tubalFrobNorm_sq_eq_sum_slice hL]
  have hUu := (isOrthogonalTubalMatrix_iff_slice_unitary hL.1 U).mp hU
  have hVu := (isOrthogonalTubalMatrix_iff_slice_unitary hL.1 V).mp hV
  have hslice_eq : ∀ k : Fin p,
      ∑ r : Fin m, ∑ c : Fin n,
        Complex.normSq (sliceTransform L
          (tubalMatMul L
            (tubalMatMul L U (tsvdSingularTubal L A - tsvdTruncatedSingularTubal L A i))
            (tubalMatTranspose L V)) k r c) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin (min m n) ↦ i ≤ (l : ℕ)),
        ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (l : ℕ)) ^ 2 := by
    intro k
    rw [← frobenius_norm_sq_eq_sum_normSq, sliceTransform_tubalMatMul hL.1.1,
      sliceTransform_tubalMatMul hL.1.1, sliceTransform_tubalMatTranspose hL.1,
      ← Matrix.star_eq_conjTranspose, frobenius_norm_mul_unitary _ (Unitary.star_mem (hVu k)),
      frobenius_norm_unitary_mul (hUu k), frobenius_norm_sq_eq_sum_normSq]
    have hdiag_diff : ∀ (r : Fin m) (c : Fin n),
        Complex.normSq
          (sliceTransform L (tsvdSingularTubal L A - tsvdTruncatedSingularTubal L A i) k r c) =
          if (r : ℕ) = (c : ℕ) ∧ i ≤ (r : ℕ) then
            ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (r : ℕ)) ^ 2
          else 0 := by
      intro r c
      by_cases hrc : (r : ℕ) = (c : ℕ)
      · have hrm : (r : ℕ) < min m n := Nat.lt_min.mpr ⟨r.2, hrc ▸ c.2⟩
        have hcm : (c : ℕ) < min m n := hrc ▸ hrm
        by_cases hri : (r : ℕ) < i
        · have hci : (c : ℕ) < i := hrc ▸ hri
          have hcm_m : (c : ℕ) < m := Nat.lt_of_lt_of_le hcm (Nat.min_le_left m n)
          simp [sliceTransform_apply, Matrix.sub_apply, tsvdSingularTubal,
            tsvdTruncatedSingularTubal, tubalDiagEntry, diagTubalMatrix_apply, hrc, hcm,
            hcm_m, hci]
        · have hci : ¬ (c : ℕ) < i := hrc ▸ hri
          simp only [sliceTransform_apply, Matrix.sub_apply, tsvdSingularTubal,
            tsvdTruncatedSingularTubal, diagTubalMatrix_apply, hrc, ↓reduceIte, hcm, ↓reduceDIte,
            hci, sub_zero, true_and]
          have hge : i ≤ (c : ℕ) := by omega
          simp only [hge, ↓reduceIte]
          have hphi := phiMap_tubalDiagEntry_tsvdSingularTubal hL.1 A ⟨(c : ℕ), hcm⟩ k
          simp only [tsvdSingularTubal, tubalDiagEntry, diagTubalMatrix_apply, ↓reduceIte, hcm,
            ↓reduceDIte] at hphi
          rw [hphi, Complex.normSq_ofReal, sq]
      · simp [sliceTransform_apply, Matrix.sub_apply, tsvdSingularTubal,
          tsvdTruncatedSingularTubal, diagTubalMatrix_apply, hrc]
    simp_rw [hdiag_diff]
    have hcollapse : (∑ r : Fin m, ∑ c : Fin n,
        if (r : ℕ) = (c : ℕ) ∧ i ≤ (r : ℕ) then
          ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (r : ℕ)) ^ 2
        else 0) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin (min m n) ↦ i ≤ (l : ℕ)),
          ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (l : ℕ)) ^ 2 := by
      have hfilt : (∑ r : Fin m, ∑ c : Fin n,
          if (r : ℕ) = (c : ℕ) ∧ i ≤ (r : ℕ) then
            ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (r : ℕ)) ^ 2
          else 0) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ i ≤ (r : ℕ) ∧ (r : ℕ) < n),
            ∑ c : Fin n,
              if (r : ℕ) = (c : ℕ) ∧ i ≤ (r : ℕ) then
                ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (r : ℕ)) ^ 2
              else 0 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hnot ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hnot
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        split_ifs with h
        · omega
        · rfl
      rw [hfilt]
      symm
      refine Finset.sum_bij
        (s := Finset.univ.filter (fun l : Fin (min m n) ↦ i ≤ (l : ℕ)))
        (i := fun (l : Fin (min m n)) _ ↦
          (⟨(l : ℕ), Nat.lt_of_lt_of_le l.2 (Nat.min_le_left m n)⟩ : Fin m))
        ?_ ?_ ?_ ?_
      · intro l hl
        have hli := (Finset.mem_filter.mp hl).2
        have hln : (l : ℕ) < n := Nat.lt_of_lt_of_le l.2 (Nat.min_le_right m n)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli, hln⟩
      · intro l₁ _ l₂ _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro r hr
        obtain ⟨_, hri, hrn⟩ := Finset.mem_filter.mp hr
        have hrm : (r : ℕ) < min m n := Nat.lt_min.mpr ⟨r.2, hrn⟩
        exact ⟨⟨(r : ℕ), hrm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hri⟩, Fin.ext rfl⟩
      · intro l hl
        have hli := (Finset.mem_filter.mp hl).2
        have hln : (l : ℕ) < n := Nat.lt_of_lt_of_le l.2 (Nat.min_le_right m n)
        rw [Finset.sum_eq_single (⟨(l : ℕ), hln⟩ : Fin n)]
        · simp [hli]
        · intro c _ hne
          split_ifs with h
          · exact False.elim (hne (Fin.ext h.1.symm))
          · rfl
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
    exact hcollapse
  simp_rw [hslice_eq]
  rw [Finset.sum_comm, tubalTailEnergy,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [tSingularValue, tubalNorm_sq_eq_sum_normSq_phiMap hL]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [phiMap_tubalDiagEntry_tsvdSingularTubal hL.1, Complex.normSq_ofReal, sq]

/-- Theorem 3.4 (`t3.4`, First Eckart–Young-like theorem): if `L` is a doubly real-preserving
unitary transformation and `A = U *_L G(A) *_L Vᵀ` is a T-SVD factorization of `A`, then for any
cutoff `i` and any `B ∈ 𝕂_p^{m × n}` with `Rank_t(B) ≤ i`, `A_i` satisfies `Rank_t(A_i) ≤ i`,
`‖A - A_i‖_F² = τ_i²`, and `‖A - A_i‖_F ≤ ‖A - B‖_F`. -/
theorem first_eckart_young {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreservingUnitary L) {U : TubalMatrix p m m} {V : TubalMatrix p n n}
    (hU : IsOrthogonalTubalMatrix L U) (hV : IsOrthogonalTubalMatrix L V)
    {A : TubalMatrix p m n}
    (hdecomp : A = tubalMatMul L (tubalMatMul L U (tsvdSingularTubal L A)) (tubalMatTranspose L V))
    (i : ℕ) :
    tubalRank L (tsvdTruncatedApprox L U V A i) ≤ i ∧
      tubalFrobNorm (A - tsvdTruncatedApprox L U V A i) ^ 2 = tubalTailEnergy L A i ^ 2 ∧
      ∀ B : TubalMatrix p m n, tubalRank L B ≤ i →
        tubalFrobNorm (A - tsvdTruncatedApprox L U V A i) ≤ tubalFrobNorm (A - B) := by
  refine ⟨tubalRank_tsvdTruncatedApprox_le hL.1 U V A i,
    tubalFrobNorm_sub_tsvdTruncatedApprox_sq hL hU hV hdecomp i, fun B hB ↦ ?_⟩
  have h1 := tubalFrobNorm_nonneg (A - tsvdTruncatedApprox L U V A i)
  have h2 := tubalFrobNorm_nonneg (A - B)
  suffices hsq :
      tubalFrobNorm (A - tsvdTruncatedApprox L U V A i) ^ 2 ≤ tubalFrobNorm (A - B) ^ 2 by
    nlinarith
  rw [tubalFrobNorm_sub_tsvdTruncatedApprox_sq hL hU hV hdecomp i,
    tubalFrobNorm_sq_eq_sum_slice hL, tubalTailEnergy,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hslice_bound : ∀ k : Fin p,
      (∑ l ∈ Finset.univ.filter (fun l : Fin (min m n) ↦ i ≤ (l : ℕ)),
        ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (l : ℕ)) ^ 2) ≤
      ∑ r : Fin m, ∑ c : Fin n, Complex.normSq (sliceTransform L (A - B) k r c) := by
    intro k
    have hrank_k : (sliceTransform L B k).rank ≤ i := by
      rw [tubalRank_eq_sup_rank_sliceTransform hL.1] at hB
      exact le_trans (Finset.le_sup (f := fun k ↦ (sliceTransform L B k).rank)
        (Finset.mem_univ k)) hB
    have hmey := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le
      (sliceTransform L A k) hrank_k
    have hdiff_k : sliceTransform L A k - sliceTransform L B k = sliceTransform L (A - B) k := by
      ext r c
      simp only [Matrix.sub_apply, sliceTransform_apply, Pi.sub_apply, phiMap_apply,
        Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
    rw [hdiff_k, frobenius_norm_sq_eq_sum_normSq] at hmey
    have hreidx :
        (∑ l ∈ Finset.univ.filter (fun l : Fin (min m n) ↦ i ≤ (l : ℕ)),
          ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (l : ℕ)) ^ 2) =
        ∑ j ∈ Finset.univ.filter
            (fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) ↦ i ≤ (j : ℕ)),
          ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (j : ℕ)) ^ 2 := by
      refine Finset.sum_bij
        (fun (l : Fin (min m n)) _ ↦
          (⟨(l : ℕ), by simpa [and_comm] using l.2⟩ :
            Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m)))))
        ?_ ?_ ?_ ?_
      · intro l hl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩
      · intro l₁ _ l₂ _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro j hj
        exact ⟨⟨(j : ℕ), by simpa [and_comm] using j.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
      · intro l _; rfl
    exact hreidx ▸ hmey
  have hsum_k :
      (∑ k : Fin p, ∑ l ∈ Finset.univ.filter (fun l : Fin (min m n) ↦ i ≤ (l : ℕ)),
        ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (l : ℕ)) ^ 2) ≤
      ∑ k : Fin p, ∑ r : Fin m, ∑ c : Fin n, Complex.normSq (sliceTransform L (A - B) k r c) :=
    Finset.sum_le_sum fun k _ ↦ hslice_bound k
  have hcomm :
      (∑ l ∈ Finset.univ.filter (fun l : Fin (min m n) ↦ i ≤ (l : ℕ)), tSingularValue L A l ^ 2) =
      ∑ k : Fin p, ∑ l ∈ Finset.univ.filter (fun l : Fin (min m n) ↦ i ≤ (l : ℕ)),
        ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (l : ℕ)) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [tSingularValue, tubalNorm_sq_eq_sum_normSq_phiMap hL]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [phiMap_tubalDiagEntry_tsvdSingularTubal hL.1, Complex.normSq_ofReal, sq]
  rw [hcomm]
  exact hsum_k

end Papers.arxiv_2105_00793
