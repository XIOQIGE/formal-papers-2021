module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Ziyan Luo, "Tubal Matrices",
   arXiv:2105.00793, https://arxiv.org/abs/2105.00793. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2105_00793.EckartYoungFirst

/-!
# B-Singular Values, B-Rank, and Block-Diagonal T-SVD Factorization

Formalization of the foundational B-singular value and block-diagonal T-SVD factorization results
in Section 3.3 of Qi and Luo (`arXiv:2105.00793`): nonnegativity, monotonicity, and vanishing of
B-singular values `μ_j`, characterization of B-rank `Rank_b(A)`, Frobenius norm invariance under
right orthogonal tubal multiplication, Frobenius norm preservation for the T-SVD singular tubal
matrix, block-diagonal T-SVD factorization `Bldg(Φ_L(A)) = Ξ D Θ^H`, and identification
of B-singular values with sorted slice singular values `d_{ii}(k)`.

## Main declarations

- `bSingularValue_nonneg`, `bSingularValue_antitone`, `bSingularValue_eq_zero_of_le`: basic
  properties of B-singular values.
- `bRank_eq_card_bSingularValue_ne_zero`: characterization of `Rank_b(A)` via nonzero B-singular
  values.
- `tubalFrobNorm_tubalMatMul_right_orthogonal`: invariance of the tubal Frobenius norm under right
  multiplication by the transpose of an orthogonal tubal matrix.
- `tubalFrobNorm_eq_tubalFrobNorm_tsvdSingularTubal`, `bldgTransform_tsvd_factorization`:
  Frobenius norm preservation and block-diagonal SVD structure.
- `bSingularValue_eq_slice_singularValue`: identification of B-singular values with the sorted
  slice singular values `d_{ii}(k)`.

## Source correspondence

Corresponds to Section 3.3 of `main.tex`.
-/

public section

namespace Papers.arxiv_2105_00793

open scoped Matrix.Norms.Frobenius

/-! ### B-Singular Values, B-Rank, and Block-Diagonal T-SVD Structure -/

/-- Every B-singular value `μ_j` is nonnegative. -/
theorem bSingularValue_nonneg {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (A : TubalMatrix p m n) (j : ℕ) :
    0 ≤ bSingularValue L A j :=
  LinearMap.singularValues_nonneg _ _

/-- The B-singular values `μ_0 ≥ μ_1 ≥ ⋯` are nonincreasing. -/
theorem bSingularValue_antitone {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (A : TubalMatrix p m n) :
    Antitone (bSingularValue L A) :=
  LinearMap.singularValues_antitone _

/-- All B-singular values at index `j ≥ p * min m n` vanish. -/
theorem bSingularValue_eq_zero_of_le {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (A : TubalMatrix p m n) {j : ℕ} (hj : p * min m n ≤ j) :
    bSingularValue L A j = 0 := by
  rw [bSingularValue, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  have h1 : (bldgTransform L A).rank ≤ m * p := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact le_trans (Submodule.finrank_le _)
      (by simp [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin])
  have h2 : (bldgTransform L A).rank ≤ n * p := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact le_trans (LinearMap.finrank_range_le _)
      (by simp [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin])
  have hmin : min (m * p) (n * p) = p * min m n := by
    cases le_total m n with
    | inl h =>
      rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_right p h), Nat.mul_comm]
    | inr h =>
      rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_right p h), Nat.mul_comm]
  exact le_trans (le_min h1 h2) (hmin ▸ hj)

/-- The B-rank `Rank_b(A)` equals the number of nonzero B-singular values of `A`. -/
theorem bRank_eq_card_bSingularValue_ne_zero {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (A : TubalMatrix p m n) :
    bRank L A =
      (Finset.univ.filter fun j : Fin (p * min m n) ↦ bSingularValue L A j ≠ 0).card := by
  have hR_le : bRank L A ≤ p * min m n := by
    have h1 : bRank L A ≤ m * p := by
      rw [bRank, Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact le_trans (Submodule.finrank_le _)
        (by simp [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin])
    have h2 : bRank L A ≤ n * p := by
      rw [bRank, Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact le_trans (LinearMap.finrank_range_le _)
        (by simp [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin])
    have hmin : min (m * p) (n * p) = p * min m n := by
      cases le_total m n with
      | inl h =>
        rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_right p h), Nat.mul_comm]
      | inr h =>
        rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_right p h), Nat.mul_comm]
    rw [← hmin]
    exact le_min h1 h2
  have hiff : ∀ j : Fin (p * min m n), bSingularValue L A j ≠ 0 ↔ (j : ℕ) < bRank L A := by
    intro j
    rw [bSingularValue, bRank, ne_eq, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact not_le
  have hfilter : (Finset.univ.filter fun j : Fin (p * min m n) ↦ bSingularValue L A j ≠ 0) =
      Finset.univ.filter fun j : Fin (p * min m n) ↦ (j : ℕ) < bRank L A := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
  rw [hfilter]
  have hbij : (Finset.univ.filter fun j : Fin (p * min m n) ↦ (j : ℕ) < bRank L A).card =
      (Finset.range (bRank L A)).card := by
    refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro x hx
      have hxr := Finset.mem_range.mp hx
      exact ⟨⟨x, lt_of_lt_of_le hxr hR_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxr⟩, rfl⟩
  rw [hbij, Finset.card_range]

private lemma frobenius_norm_sq_eq_sum_normSq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ‖X‖ ^ 2 = ∑ r : Fin m, ∑ c : Fin n, Complex.normSq (X r c) := by
  have hnonneg : 0 ≤ ∑ r : Fin m, ∑ c : Fin n, ‖X r c‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num
  simp_rw [Complex.normSq_eq_norm_sq]

/-- Right multiplication by the transpose of an orthogonal tubal matrix preserves the tubal
Frobenius norm. -/
theorem tubalFrobNorm_tubalMatMul_right_orthogonal {p m n : ℕ}
    {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsDoublyRealPreservingUnitary L)
    (M : TubalMatrix p m n) {V : TubalMatrix p n n} (hV : IsOrthogonalTubalMatrix L V) :
    tubalFrobNorm (tubalMatMul L M (tubalMatTranspose L V)) = tubalFrobNorm M := by
  have h1 := tubalFrobNorm_nonneg (tubalMatMul L M (tubalMatTranspose L V))
  have h2 := tubalFrobNorm_nonneg M
  suffices hsq :
      tubalFrobNorm (tubalMatMul L M (tubalMatTranspose L V)) ^ 2 = tubalFrobNorm M ^ 2 by
    nlinarith
  rw [tubalFrobNorm_sq_eq_sum_slice hL, tubalFrobNorm_sq_eq_sum_slice hL]
  have hVu := (isOrthogonalTubalMatrix_iff_slice_unitary hL.1 V).mp hV
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sliceTransform_tubalMatMul hL.1.1, sliceTransform_tubalMatTranspose hL.1,
    ← frobenius_norm_sq_eq_sum_normSq, ← frobenius_norm_sq_eq_sum_normSq]
  have hcol_norm : ∀ (X : Matrix (Fin m) (Fin n) ℂ) (W : Matrix (Fin n) (Fin n) ℂ),
      W.conjTranspose * W = 1 → ‖W * X.conjTranspose‖ ^ 2 = ‖X.conjTranspose‖ ^ 2 := by
    intro X W hW
    rw [frobenius_norm_sq_eq_sum_normSq, frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnormSq : ∀ z : ℂ, (Complex.normSq z : ℂ) = starRingEnd ℂ z * z := fun z ↦ by
      apply Complex.ext <;> simp [Complex.normSq_apply]; ring
    have hcol :
        ((∑ i : Fin n, Complex.normSq ((W * X.conjTranspose) i j) : ℝ) : ℂ) =
        ((∑ r : Fin n, Complex.normSq (X.conjTranspose r j) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, hnormSq, Matrix.mul_apply, map_sum, map_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      have hrow : ∑ c : Fin n,
          ((starRingEnd ℂ) (X.conjTranspose r j) * X.conjTranspose c j) *
          (∑ i : Fin n, (starRingEnd ℂ) (W i r) * W i c) =
          (starRingEnd ℂ) (X.conjTranspose r j) * X.conjTranspose r j := by
        rw [Finset.sum_eq_single r]
        · have hrr := congr_fun (congr_fun hW r) r
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
            Complex.star_def, ↓reduceIte] at hrr
          rw [hrr, mul_one]
        · intro c _ hcr
          have hrc := congr_fun (congr_fun hW r) c
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
            Complex.star_def, hcr.symm, ↓reduceIte] at hrc
          rw [hrc, mul_zero]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      calc
        ∑ c : Fin n, ∑ i : Fin n,
            (starRingEnd ℂ) (W i r) * (starRingEnd ℂ) (X.conjTranspose r j) *
              (W i c * X.conjTranspose c j)
          = ∑ c : Fin n,
              ((starRingEnd ℂ) (X.conjTranspose r j) * X.conjTranspose c j) *
              (∑ i : Fin n, (starRingEnd ℂ) (W i r) * W i c) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
        _ = (starRingEnd ℂ) (X.conjTranspose r j) * X.conjTranspose r j := hrow
    have hreal := congr_arg Complex.re hcol
    simp only [Complex.ofReal_re] at hreal
    exact hreal
  have htr : ∀ (Y : Matrix (Fin m) (Fin n) ℂ), ‖Y.conjTranspose‖ ^ 2 = ‖Y‖ ^ 2 := by
    intro Y
    rw [frobenius_norm_sq_eq_sum_normSq, frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.conjTranspose_apply, Complex.normSq_conj]
  calc
    ‖sliceTransform L M k * (sliceTransform L V k).conjTranspose‖ ^ 2
      = ‖(sliceTransform L M k * (sliceTransform L V k).conjTranspose).conjTranspose‖ ^ 2 :=
        (htr _).symm
    _ = ‖sliceTransform L V k * (sliceTransform L M k).conjTranspose‖ ^ 2 := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = ‖(sliceTransform L M k).conjTranspose‖ ^ 2 :=
        hcol_norm (sliceTransform L M k) (sliceTransform L V k)
          ((Matrix.mem_unitaryGroup_iff').mp (hVu k))
    _ = ‖sliceTransform L M k‖ ^ 2 := htr _

/-- Section 3.3 identity: if `A = U *_L S *_L Vᵀ` is a T-SVD factorization of `A`, then
`‖A‖_F = ‖S‖_F`. -/
theorem tubalFrobNorm_eq_tubalFrobNorm_tsvdSingularTubal {p m n : ℕ}
    {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsDoublyRealPreservingUnitary L)
    {U : TubalMatrix p m m} {V : TubalMatrix p n n}
    (hU : IsOrthogonalTubalMatrix L U) (hV : IsOrthogonalTubalMatrix L V)
    {A : TubalMatrix p m n}
    (hdecomp : A = tubalMatMul L (tubalMatMul L U (tsvdSingularTubal L A))
      (tubalMatTranspose L V)) :
    tubalFrobNorm A = tubalFrobNorm (tsvdSingularTubal L A) := by
  conv_lhs => rw [hdecomp]
  rw [tubalFrobNorm_tubalMatMul_right_orthogonal hL _ hV,
    tubalFrobNorm_tubalMatMul_of_isOrthogonal hL hU]

/-- Block-diagonal T-SVD factorization: if `A = U *_L S *_L Vᵀ`, then
`Bldg(Φ_L(A)) = Ξ D Θ^H` where `Ξ = Bldg(Φ_L(U))`, `D = Bldg(Φ_L(S))`, and `Θ = Bldg(Φ_L(V))`,
with `Ξ` and `Θ` unitary when `U` and `V` are orthogonal tubal matrices. -/
theorem bldgTransform_tsvd_factorization {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) {U : TubalMatrix p m m} {V : TubalMatrix p n n}
    (hU : IsOrthogonalTubalMatrix L U) (hV : IsOrthogonalTubalMatrix L V)
    (S : TubalMatrix p m n) :
    bldgTransform L (tubalMatMul L (tubalMatMul L U S) (tubalMatTranspose L V)) =
      bldgTransform L U * bldgTransform L S * (bldgTransform L V).conjTranspose ∧
      bldgTransform L U ∈ Matrix.unitaryGroup (Fin m × Fin p) ℂ ∧
      bldgTransform L V ∈ Matrix.unitaryGroup (Fin n × Fin p) ℂ := by
  have hVt : bldgTransform L (tubalMatTranspose L V) = (bldgTransform L V).conjTranspose := by
    ext ⟨r, k⟩ ⟨c, k'⟩
    simp only [bldgTransform_def, Matrix.blockDiagonal_apply, Matrix.conjTranspose_apply,
      sliceTransform_tubalMatTranspose hL]
    by_cases hkk' : k = k'
    · subst hkk'
      simp
    · have hk'k : k' ≠ k := Ne.symm hkk'
      simp [hkk', hk'k]
  have hfac : bldgTransform L (tubalMatMul L (tubalMatMul L U S) (tubalMatTranspose L V)) =
      bldgTransform L U * bldgTransform L S * (bldgTransform L V).conjTranspose := by
    rw [bldgTransform_def, bldgTransform_def, bldgTransform_def, ← hVt, bldgTransform_def,
      ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    congr 1
    funext k
    rw [sliceTransform_tubalMatMul hL.1, sliceTransform_tubalMatMul hL.1]
  have hunit : ∀ {q : ℕ} (W : TubalMatrix p q q), IsOrthogonalTubalMatrix L W →
      bldgTransform L W ∈ Matrix.unitaryGroup (Fin q × Fin p) ℂ := by
    intro q W hW
    have hWu := (isOrthogonalTubalMatrix_iff_slice_unitary hL W).mp hW
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨r, k⟩ ⟨c, k'⟩
    have hWk : bldgTransform L W * star (bldgTransform L W) =
        Matrix.blockDiagonal fun k ↦ sliceTransform L W k * star (sliceTransform L W k) := by
      have hstar : star (bldgTransform L W) =
          Matrix.blockDiagonal fun k ↦ star (sliceTransform L W k) := by
        ext ⟨i, k₁⟩ ⟨j, k₂⟩
        simp only [bldgTransform_def, Matrix.star_apply, Matrix.blockDiagonal_apply]
        by_cases h12 : k₁ = k₂
        · subst h12; simp
        · have h21 : k₂ ≠ k₁ := Ne.symm h12
          simp [h12, h21]
      rw [hstar, bldgTransform_def, ← Matrix.blockDiagonal_mul]
    rw [hWk]
    simp only [Matrix.blockDiagonal_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hkk' : k = k'
    · subst hkk'
      have h1 := congr_fun (congr_fun ((Matrix.mem_unitaryGroup_iff).mp (hWu k)) r) c
      simp only [Matrix.one_apply] at h1
      simp [h1]
    · simp [hkk']
  exact ⟨hfac, hunit U hU, hunit V hV⟩

/-- Identification of B-singular values with sorted slice singular values: if
`η : Fin (min m n) × Fin p ≃ Fin (p * min m n)` sorts the slice singular values
`d_{ii}(k) = (sliceTransform L A k).singularValues i` in nonincreasing order, then for every
`l : Fin (p * min m n)`, `bSingularValue L A l = d_{ii}(k)` where `(i, k) = η.symm l`. -/
theorem bSingularValue_eq_slice_singularValue {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (A : TubalMatrix p m n)
    (η : Fin (min m n) × Fin p ≃ Fin (p * min m n))
    (hη : ∀ a b : Fin (min m n) × Fin p, η a ≤ η b →
      (Matrix.toEuclideanLin (sliceTransform L A b.2)).singularValues (b.1 : ℕ) ≤
        (Matrix.toEuclideanLin (sliceTransform L A a.2)).singularValues (a.1 : ℕ))
    (l : Fin (p * min m n)) :
    bSingularValue L A l =
      (Matrix.toEuclideanLin (sliceTransform L A (η.symm l).2)).singularValues
        ((η.symm l).1 : ℕ) := by
  obtain ⟨U, V, hU, hV, hdecomp⟩ := exists_tsvd hL A
  obtain ⟨hfac, hΞu, hΘu⟩ := bldgTransform_tsvd_factorization hL hU hV (tsvdSingularTubal L A)
  let D := bldgTransform L (tsvdSingularTubal L A)
  have hB : bldgTransform L A =
      bldgTransform L U * D * (bldgTransform L V).conjTranspose := by
    rw [hdecomp]; exact hfac
  have hsing_eq : (Matrix.toEuclideanLin (bldgTransform L A)).singularValues =
      (Matrix.toEuclideanLin D).singularValues := by
    let Ulin := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨bldgTransform L U, hΞu⟩
    let Vlin := Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨(bldgTransform L V).conjTranspose, by
        rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hΘu⟩
    have hlin : Matrix.toEuclideanLin (bldgTransform L A) =
        (Ulin : EuclideanSpace ℂ (Fin m × Fin p) →ₗ[ℂ] EuclideanSpace ℂ (Fin m × Fin p)) ∘ₗ
          (Matrix.toEuclideanLin D ∘ₗ
            (Vlin : EuclideanSpace ℂ (Fin n × Fin p) →ₗ[ℂ]
              EuclideanSpace ℂ (Fin n × Fin p))) := by
      refine LinearMap.ext fun v ↦ ?_
      have h1 : Matrix.toEuclideanLin (bldgTransform L A) v =
          Matrix.toEuclideanLin (bldgTransform L U * D * (bldgTransform L V).conjTranspose) v := by
        rw [hB]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul, Ulin, Vlin,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply,
        LinearMap.comp_apply] using h1
    rw [hlin, LinearMap.singularValues_linearIsometryEquiv_comp,
      LinearMap.singularValues_comp_linearIsometryEquiv]
  -- Reindex `Fin n × Fin p` onto `Fin (n * p)` placing `Fin (min m n) × Fin p` first via `η`
  let S₁ := Finset.univ.filter fun x : Fin n × Fin p ↦ (x.1 : ℕ) < min m n
  let S₂ := Finset.univ.filter fun x : Fin n × Fin p ↦ ¬ (x.1 : ℕ) < min m n
  let T₁ := Finset.univ.filter fun y : Fin (n * p) ↦ (y : ℕ) < p * min m n
  let T₂ := Finset.univ.filter fun y : Fin (n * p) ↦ ¬ (y : ℕ) < p * min m n
  have hpmn_le : p * min m n ≤ n * p := by
    rw [Nat.mul_comm p (min m n)]
    exact Nat.mul_le_mul_right p (Nat.min_le_right m n)
  have hS_disj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hT_disj : Disjoint T₁ T₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hS_union : S₁ ∪ S₂ = Finset.univ := by ext x; simp [S₁, S₂]; omega
  have hT_union : T₁ ∪ T₂ = Finset.univ := by ext y; simp [T₁, T₂]; omega
  let e₁ : S₁ ≃ T₁ :=
    { toFun := fun x ↦
        let hx := (Finset.mem_filter.mp x.2).2
        let y := η (⟨(x.1.1 : ℕ), hx⟩, x.1.2)
        ⟨⟨(y : ℕ), lt_of_lt_of_le y.2 hpmn_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
      invFun := fun y ↦
        let hy := (Finset.mem_filter.mp y.2).2
        let a := η.symm ⟨(y.1 : ℕ), hy⟩
        ⟨(⟨(a.1 : ℕ), Nat.lt_of_lt_of_le a.1.2 (Nat.min_le_right m n)⟩, a.2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.1.2⟩⟩
      left_inv := fun x ↦ by
        ext
        · simp
        · simp
      right_inv := fun y ↦ by
        ext
        simp }
  have hcard₂ : S₂.card = T₂.card := by
    have h1 : S₁.card + S₂.card = n * p := by
      have hu := Finset.card_union_of_disjoint hS_disj
      rw [hS_union, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hu
      exact hu.symm
    have h2 : T₁.card + T₂.card = n * p := by
      have hu := Finset.card_union_of_disjoint hT_disj
      rw [hT_union, Finset.card_univ, Fintype.card_fin] at hu
      exact hu.symm
    have h12 : S₁.card = T₁.card := by
      have hc := Fintype.card_congr e₁
      simpa only [Fintype.card_coe] using hc
    omega
  let e₂ : S₂ ≃ T₂ := Fintype.equivOfCardEq (by simp [hcard₂])
  let eS : S₁ ⊕ S₂ ≃ Fin n × Fin p :=
    ((Equiv.subtypeEquivRight fun _ ↦ by simp [S₁]).sumCongr
      (Equiv.subtypeEquivRight fun _ ↦ by simp [S₂])).trans
      (Equiv.sumCompl fun x : Fin n × Fin p ↦ (x.1 : ℕ) < min m n)
  let eT : T₁ ⊕ T₂ ≃ Fin (n * p) :=
    ((Equiv.subtypeEquivRight fun _ ↦ by simp [T₁]).sumCongr
      (Equiv.subtypeEquivRight fun _ ↦ by simp [T₂])).trans
      (Equiv.sumCompl fun y : Fin (n * p) ↦ (y : ℕ) < p * min m n)
  let e : Fin n × Fin p ≃ Fin (n * p) := eS.symm.trans ((e₁.sumCongr e₂).trans eT)
  let μ : Fin (n * p) → ℝ := fun y ↦
    if hy : (y : ℕ) < p * min m n then
      let a := η.symm ⟨(y : ℕ), hy⟩
      ((Matrix.toEuclideanLin (sliceTransform L A a.2)).singularValues (a.1 : ℕ)) ^ 2
    else 0
  have hμ_anti : Antitone μ := by
    intro y₁ y₂ hy12
    dsimp only [μ]
    by_cases h1 : (y₁ : ℕ) < p * min m n <;> by_cases h2 : (y₂ : ℕ) < p * min m n <;>
      simp only [h1, h2, ↓reduceDIte]
    · have hle : (⟨(y₁ : ℕ), h1⟩ : Fin (p * min m n)) ≤ ⟨(y₂ : ℕ), h2⟩ := hy12
      have ha : η (η.symm ⟨(y₁ : ℕ), h1⟩) ≤ η (η.symm ⟨(y₂ : ℕ), h2⟩) := by simpa using hle
      have hd := hη _ _ ha
      have h0 : 0 ≤
          (Matrix.toEuclideanLin (sliceTransform L A (η.symm ⟨(y₂ : ℕ), h2⟩).2)).singularValues
            ((η.symm ⟨(y₂ : ℕ), h2⟩).1 : ℕ) := LinearMap.singularValues_nonneg _ _
      nlinarith
    · exact sq_nonneg _
    · exfalso; exact h1 (lt_of_le_of_lt hy12 h2)
    · exact le_rfl
  let basis := (EuclideanSpace.basisFun (Fin n × Fin p) ℂ).reindex e
  have heig : ∀ y : Fin (n * p),
      (LinearMap.adjoint (Matrix.toEuclideanLin D) ∘ₗ Matrix.toEuclideanLin D) (basis y) =
        (μ y : ℂ) • basis y := by
    intro y
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    apply PiLp.ext
    intro idx
    have hmul : (Matrix.toEuclideanLin D.conjTranspose ∘ₗ Matrix.toEuclideanLin D) (basis y) =
        Matrix.toEuclideanLin (D.conjTranspose * D) (basis y) := by
      ext w
      simp [Matrix.toEuclideanLin]
    rw [hmul]
    have hbasis : ∀ z : Fin n × Fin p, (basis y).ofLp z = if z = e.symm y then 1 else 0 := by
      intro z
      simp only [basis, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply]
      by_cases hz : z = e.symm y <;> simp [hz]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hbasis, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hidx : idx = e.symm y
    · subst hidx
      simp only [↓reduceIte]
      have hdiag_entry : (D.conjTranspose * D) (e.symm y) (e.symm y) = (μ y : ℂ) := by
        simp only [D, bldgTransform_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.blockDiagonal_apply, sliceTransform_apply, tsvdSingularTubal,
          diagTubalMatrix_apply, Fintype.sum_prod_type]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        dsimp only [μ]
        by_cases hy : (y : ℕ) < p * min m n
        · have hesym : e.symm y =
              (⟨((η.symm ⟨(y : ℕ), hy⟩).1 : ℕ),
                Nat.lt_of_lt_of_le (η.symm ⟨(y : ℕ), hy⟩).1.2 (Nat.min_le_right m n)⟩,
              (η.symm ⟨(y : ℕ), hy⟩).2) := by
            simp [e, eS, eT, e₁, hy]
          let i₀ : Fin m := ⟨((η.symm ⟨(y : ℕ), hy⟩).1 : ℕ),
            Nat.lt_of_lt_of_le (η.symm ⟨(y : ℕ), hy⟩).1.2 (Nat.min_le_left m n)⟩
          rw [Finset.sum_eq_single i₀]
          · rw [hesym]
            simp only [i₀, hy, ↓reduceDIte, (η.symm ⟨(y : ℕ), hy⟩).1.2, ↓reduceIte]
            have hphi := phiMap_tubalDiagEntry_tsvdSingularTubal hL A (η.symm ⟨(y : ℕ), hy⟩).1
              (η.symm ⟨(y : ℕ), hy⟩).2
            simp only [tsvdSingularTubal, tubalDiagEntry, diagTubalMatrix_apply, ↓reduceIte,
              (η.symm ⟨(y : ℕ), hy⟩).1.2, ↓reduceDIte] at hphi
            rw [hphi]
            simp [sq]
          · intro x _ hne
            have hfst : (x : ℕ) ≠ ((e.symm y).1 : ℕ) := by
              intro hfeq; apply hne; apply Fin.ext; rw [hesym] at hfeq; exact hfeq
            simp [hfst]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · let yT₂ : T₂ := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
          have hesym2 : e.symm y = (e₂.symm yT₂).1 := by simp [e, eS, eT, hy, yT₂]; rfl
          have hnot_lt : ¬ ((e.symm y).1 : ℕ) < min m n := by
            rw [hesym2]; exact (Finset.mem_filter.mp (e₂.symm yT₂).2).2
          simp only [hy, ↓reduceDIte, Complex.ofReal_zero]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          by_cases hfst : (x : ℕ) = ((e.symm y).1 : ℕ)
          · simp [hfst, hnot_lt]
          · simp [hfst]
      exact hdiag_entry
    · simp only [hidx, ↓reduceIte]
      dsimp only [D]
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp only [bldgTransform_def, Matrix.conjTranspose_apply,
        Matrix.blockDiagonal_apply]
      by_cases h1 : x.2 = idx.2
      · by_cases h2' : x.2 = (e.symm y).2
        · by_cases hfst : (x.1 : ℕ) = ((e.symm y).1 : ℕ)
          · have hidx1 : (x.1 : ℕ) ≠ (idx.1 : ℕ) := by
              intro hfeq
              apply hidx
              exact Prod.ext (Fin.ext (hfeq.symm.trans hfst)) (h1.symm.trans h2')
            simp [sliceTransform_apply, tsvdSingularTubal, diagTubalMatrix_apply, h1, hidx1]
          · simp [sliceTransform_apply, tsvdSingularTubal, diagTubalMatrix_apply, h1, hfst]
        · simp [h2']
      · simp [h1]
  let lnp : Fin (n * p) := ⟨(l : ℕ), lt_of_lt_of_le l.2 hpmn_le⟩
  have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    (Matrix.toEuclideanLin D) basis hμ_anti heig lnp
  rw [bSingularValue, hsing_eq]
  have hpos1 : 0 ≤ (Matrix.toEuclideanLin D).singularValues (l : ℕ) :=
    LinearMap.singularValues_nonneg _ _
  have hpos2 : 0 ≤ (Matrix.toEuclideanLin (sliceTransform L A (η.symm l).2)).singularValues
      ((η.symm l).1 : ℕ) := LinearMap.singularValues_nonneg _ _
  have hμl : μ lnp =
      ((Matrix.toEuclideanLin (sliceTransform L A (η.symm l).2)).singularValues
        ((η.symm l).1 : ℕ)) ^ 2 := by
    simp only [μ, lnp, l.2, ↓reduceDIte]
  have hsq' : ((Matrix.toEuclideanLin D).singularValues (l : ℕ)) ^ 2 =
      ((Matrix.toEuclideanLin (sliceTransform L A (η.symm l).2)).singularValues
        ((η.symm l).1 : ℕ)) ^ 2 := by
    simpa [lnp, hμl] using hsq
  nlinarith

end Papers.arxiv_2105_00793
