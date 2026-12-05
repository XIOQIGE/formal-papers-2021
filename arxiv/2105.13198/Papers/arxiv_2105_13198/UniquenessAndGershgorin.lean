module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljubisa Stankovic, "On the Sparsity Bound
   for the Existence of a Unique Solution in Compressive Sensing by the Gershgorin Theorem",
   arXiv:2105.13198 (v1), https://arxiv.org/abs/2105.13198. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13198.Defs

/-!
# Known-Support Reconstruction, `2K`-Uniqueness, and the Classical Coherence Bound

Formalization of Sections 2–5 of Stankovic (2021), *On the Sparsity Bound for the Existence of a
Unique Solution in Compressive Sensing by the Gershgorin Theorem* (`arXiv:2105.13198v1`):

1. **Known-support exact reconstruction**: `mulVec_submatrixCols_eq`,
   `restrictSupport_eq_gram_inv_mulVec`, `existsUnique_submatrixCols_mulVec_of_isUnit_gram`, and
   `isUnit_conjTranspose_mul_self_iff_mulVec_injective`.
2. **`2K`-submatrix Gram invertibility implies unique `K`-sparse reconstruction**:
   `mulVec_sub_eq_zero_of_eq_mulVec`, `eq_of_isSparse_of_forall_submatrixCols_gram_isUnit`,
   `eq_of_isSparse_of_forall_submatrixCols_gram_isUnit_card_eq`,
   `existsUnique_isSparse_mulVec_eq`, and `two_mul_lt_spark_iff_forall_submatrixCols_gram_isUnit`.
3. **Coherence and Gershgorin disc localization**: `colCoherence_submatrixCols_le`,
   `submatrixCols_gram_apply`,
   `exists_submatrixCols_gram_gershgorin_bound_of_hasEigenvalue`,
   `isStrictlyRowDiagDominant_submatrixCols_gram_of_sum_lt_one`, and
   `isUnit_submatrixCols_gram_of_sum_lt_one`.
4. **Classical coherence sparsity bound**:
   `isUnit_submatrixCols_gram_of_classical_coherence_lt_one`,
   `eq_of_isSparse_of_classical_coherence_lt_one`,
   `lt_half_one_add_inv_iff_two_mul_sub_one_mul_lt`, and `eq_of_isSparse_of_lt_classical_bound`.

## Source correspondence

- `Coherence_gersh_T.tex` (`arXiv:2105.13198v1`):
  - Section 2 (`Definitions`, Eqs. (2)–(3)): `mulVec_submatrixCols_eq`,
    `restrictSupport_eq_gram_inv_mulVec`, `existsUnique_submatrixCols_mulVec_of_isUnit_gram`,
    `isUnit_conjTranspose_mul_self_iff_mulVec_injective`.
  - Section 3 (`Unique Reconstruction`, Eq. `\eqref{SYS2K}`): `mulVec_sub_eq_zero_of_eq_mulVec`,
    `eq_of_isSparse_of_forall_submatrixCols_gram_isUnit`,
    `eq_of_isSparse_of_forall_submatrixCols_gram_isUnit_card_eq`,
    `existsUnique_isSparse_mulVec_eq`, `two_mul_lt_spark_iff_forall_submatrixCols_gram_isUnit`.
  - Section 4 (`Coherence`) & Section 5 (`Review of the Gershgorin Disk Theorem`,
    Eqs. `\eqref{GerDis}`, `\eqref{MIII}`, `\eqref{Un1}`, `\eqref{CohmiB}`):
    `colCoherence_submatrixCols_le`, `submatrixCols_gram_apply`,
    `exists_submatrixCols_gram_gershgorin_bound_of_hasEigenvalue`,
    `isUnit_submatrixCols_gram_of_sum_lt_one`, `eq_of_isSparse_of_classical_coherence_lt_one`,
    `eq_of_isSparse_of_lt_classical_bound`.

## Formalization Notes

None in Sections 2–5. All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_13198

open scoped InnerProductSpace Matrix

/-! ### Section 2: Known-support exact reconstruction -/

section KnownSupport

variable {m n 𝕜 : Type*}

/-- If `x` is supported inside `S` and `y = A *ᵥ x`, then the restricted submatrix system
`(submatrixCols A S) *ᵥ (restrictSupport x S) = y` holds. -/
theorem mulVec_submatrixCols_eq [Semiring 𝕜] [Fintype n] (A : Matrix m n 𝕜)
    {S : Finset n} {x : n → 𝕜} {y : m → 𝕜}
    (hsupp : Function.support x ⊆ (S : Set n)) (hy : y = A.mulVec x) :
    (submatrixCols A S).mulVec (restrictSupport x S) = y := by
  rw [hy, mulVec_submatrixCols_restrictSupport A hsupp]

/-- If `(submatrixCols A S)ᴴ * submatrixCols A S` is invertible and `z` satisfies
`(submatrixCols A S) *ᵥ z = y`, then `z` is recovered by the normal-equations formula. -/
theorem eq_gram_inv_mulVec_of_submatrixCols_mulVec [CommRing 𝕜] [StarRing 𝕜]
    [Fintype m] [DecidableEq n] (A : Matrix m n 𝕜) (S : Finset n)
    (hunit : IsUnit ((submatrixCols A S)ᴴ * submatrixCols A S))
    {z : S → 𝕜} {y : m → 𝕜} (hz : (submatrixCols A S).mulVec z = y) :
    z = (((submatrixCols A S)ᴴ * submatrixCols A S)⁻¹ * (submatrixCols A S)ᴴ).mulVec y := by
  have hdet : IsUnit ((submatrixCols A S)ᴴ * submatrixCols A S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  calc
    z = (1 : Matrix S S 𝕜).mulVec z := (Matrix.one_mulVec z).symm
    _ = (((submatrixCols A S)ᴴ * submatrixCols A S)⁻¹ *
          ((submatrixCols A S)ᴴ * submatrixCols A S)).mulVec z := by
        rw [Matrix.nonsing_inv_mul _ hdet]
    _ = ((((submatrixCols A S)ᴴ * submatrixCols A S)⁻¹ * (submatrixCols A S)ᴴ) *
          submatrixCols A S).mulVec z := by
        rw [Matrix.mul_assoc]
    _ = (((submatrixCols A S)ᴴ * submatrixCols A S)⁻¹ * (submatrixCols A S)ᴴ).mulVec
          ((submatrixCols A S).mulVec z) := by
        rw [Matrix.mulVec_mulVec]
    _ = (((submatrixCols A S)ᴴ * submatrixCols A S)⁻¹ * (submatrixCols A S)ᴴ).mulVec y := by
        rw [hz]

/-- Least-squares exact reconstruction on a known support `S`: if `Function.support x ⊆ S`,
`y = A *ᵥ x`, and `(submatrixCols A S)ᴴ * submatrixCols A S` is a unit, then
`restrictSupport x S` equals the normal-equations inverse applied to `y`. -/
theorem restrictSupport_eq_gram_inv_mulVec [CommRing 𝕜] [StarRing 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) {S : Finset n}
    {x : n → 𝕜} {y : m → 𝕜}
    (hsupp : Function.support x ⊆ (S : Set n)) (hy : y = A.mulVec x)
    (hunit : IsUnit ((submatrixCols A S)ᴴ * submatrixCols A S)) :
    restrictSupport x S =
      (((submatrixCols A S)ᴴ * submatrixCols A S)⁻¹ * (submatrixCols A S)ᴴ).mulVec y :=
  eq_gram_inv_mulVec_of_submatrixCols_mulVec A S hunit (mulVec_submatrixCols_eq A hsupp hy)

/-- Existence and uniqueness on a known support `S`: when `Function.support x ⊆ S`, `y = A *ᵥ x`,
and `(submatrixCols A S)ᴴ * submatrixCols A S` is invertible, `restrictSupport x S` is the
unique solution `z : S → 𝕜` of `(submatrixCols A S) *ᵥ z = y`. -/
theorem existsUnique_submatrixCols_mulVec_of_isUnit_gram [CommRing 𝕜] [StarRing 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) {S : Finset n}
    {x : n → 𝕜} {y : m → 𝕜}
    (hsupp : Function.support x ⊆ (S : Set n)) (hy : y = A.mulVec x)
    (hunit : IsUnit ((submatrixCols A S)ᴴ * submatrixCols A S)) :
    ∃! z : S → 𝕜, (submatrixCols A S).mulVec z = y := by
  refine ⟨restrictSupport x S, mulVec_submatrixCols_eq A hsupp hy, fun z hz ↦ ?_⟩
  rw [eq_gram_inv_mulVec_of_submatrixCols_mulVec A S hunit hz,
    ← restrictSupport_eq_gram_inv_mulVec A hsupp hy hunit]

/-- Over an `RCLike` scalar field, `(Bᴴ * B) *ᵥ v = 0` holds if and only if `B *ᵥ v = 0`. -/
theorem conjTranspose_mul_self_mulVec_eq_zero_iff [RCLike 𝕜] [Fintype m] [Fintype n]
    (B : Matrix m n 𝕜) (v : n → 𝕜) : (Bᴴ * B).mulVec v = 0 ↔ B.mulVec v = 0 := by
  constructor
  · intro h
    let w : EuclideanSpace 𝕜 m := WithLp.toLp 2 (B.mulVec v)
    have hw_sq : (‖w‖ ^ 2 : 𝕜) = 0 := by
      calc
        (‖w‖ ^ 2 : 𝕜) = ⟪w, w⟫_𝕜 := (inner_self_eq_norm_sq_to_K w).symm
        _ = B.mulVec v ⬝ᵥ star (B.mulVec v) := EuclideanSpace.inner_eq_star_dotProduct w w
        _ = star (B.mulVec v) ⬝ᵥ B.mulVec v := dotProduct_comm _ _
        _ = (star v ᵥ* Bᴴ) ⬝ᵥ B.mulVec v := by rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ Bᴴ.mulVec (B.mulVec v) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ (Bᴴ * B).mulVec v := by rw [Matrix.mulVec_mulVec]
        _ = star v ⬝ᵥ 0 := by rw [h]
        _ = 0 := dotProduct_zero _
    have hnorm : ‖w‖ = 0 := by
      have hsq_real : ‖w‖ ^ 2 = 0 := by exact_mod_cast hw_sq
      exact sq_eq_zero_iff.mp hsq_real
    have hw0 : w = 0 := norm_eq_zero.mp hnorm
    ext i
    exact congr_fun (congrArg WithLp.ofLp hw0) i
  · intro h
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- Over an `RCLike` scalar field, `Bᴴ * B` is invertible if and only if `B.mulVec` is
injective. -/
theorem isUnit_conjTranspose_mul_self_iff_mulVec_injective
    [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n 𝕜) :
    IsUnit (Bᴴ * B) ↔ Function.Injective B.mulVec := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hinj u v huv
    apply hinj
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv]
  · intro hinj u v huv
    have hdiff : (Bᴴ * B).mulVec (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    have hB : B.mulVec (u - v) = 0 :=
      (conjTranspose_mul_self_mulVec_eq_zero_iff B (u - v)).mp hdiff
    rw [Matrix.mulVec_sub, sub_eq_zero] at hB
    exact hinj hB

end KnownSupport

/-! ### Section 3: Unique reconstruction from `2K`-submatrix Gram invertibility -/

section UniqueReconstruction

variable {m n 𝕜 : Type*}

private lemma support_sub_subset_union_supportFinset [AddGroup 𝕜] [Fintype n] [DecidableEq n]
    (x₁ x₂ : n → 𝕜) :
    Function.support (x₁ - x₂) ⊆ ((supportFinset x₁ ∪ supportFinset x₂ : Finset n) : Set n) := by
  intro k hk
  rw [Function.mem_support, Pi.sub_apply, sub_ne_zero] at hk
  rw [Finset.mem_coe, Finset.mem_union, mem_supportFinset_iff, mem_supportFinset_iff]
  by_cases h₁ : x₁ k = 0
  · exact Or.inr fun h₂ ↦ hk (h₁.trans h₂.symm)
  · exact Or.inl h₁

/-- Subtracting two `K`-sparse solutions of `A *ᵥ x = y` yields a homogeneous system on the
union `supportFinset x₁ ∪ supportFinset x₂` of size at most `2 * K`. -/
theorem mulVec_sub_eq_zero_of_eq_mulVec [Ring 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix m n 𝕜} {K : ℕ} {x₁ x₂ : n → 𝕜} {y : m → 𝕜}
    (hx₁ : IsSparse x₁ K) (hx₂ : IsSparse x₂ K)
    (hy₁ : A.mulVec x₁ = y) (hy₂ : A.mulVec x₂ = y) :
    A.mulVec (x₁ - x₂) = 0 ∧
      (supportFinset x₁ ∪ supportFinset x₂).card ≤ 2 * K ∧
      (submatrixCols A (supportFinset x₁ ∪ supportFinset x₂)).mulVec
        (restrictSupport (x₁ - x₂) (supportFinset x₁ ∪ supportFinset x₂)) = 0 := by
  have hmul : A.mulVec (x₁ - x₂) = 0 := by
    rw [Matrix.mulVec_sub, hy₁, hy₂, sub_self]
  have hcard : (supportFinset x₁ ∪ supportFinset x₂).card ≤ 2 * K := by
    rw [isSparse_iff] at hx₁ hx₂
    calc
      (supportFinset x₁ ∪ supportFinset x₂).card
          ≤ (supportFinset x₁).card + (supportFinset x₂).card := Finset.card_union_le _ _
      _ = l0Norm x₁ + l0Norm x₂ := by
          rw [card_supportFinset_eq_l0Norm, card_supportFinset_eq_l0Norm]
      _ ≤ K + K := Nat.add_le_add hx₁ hx₂
      _ = 2 * K := (Nat.two_mul K).symm
  have hsub :
      (submatrixCols A (supportFinset x₁ ∪ supportFinset x₂)).mulVec
        (restrictSupport (x₁ - x₂) (supportFinset x₁ ∪ supportFinset x₂)) = 0 := by
    rw [mulVec_submatrixCols_restrictSupport A (support_sub_subset_union_supportFinset x₁ x₂),
      hmul]
  exact ⟨hmul, hcard, hsub⟩

/-- A `K`-sparse solution to `A *ᵥ x = y` is unique whenever every submatrix `submatrixCols A S`
with `S.card ≤ 2 * K` has invertible Gram matrix `(submatrixCols A S)ᴴ * submatrixCols A S`. -/
theorem eq_of_isSparse_of_forall_submatrixCols_gram_isUnit
    [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n 𝕜} {K : ℕ}
    (hgram : ∀ S : Finset n, S.card ≤ 2 * K →
      IsUnit ((submatrixCols A S)ᴴ * submatrixCols A S))
    {x₁ x₂ : n → 𝕜} (hx₁ : IsSparse x₁ K) (hx₂ : IsSparse x₂ K)
    (heq : A.mulVec x₁ = A.mulVec x₂) : x₁ = x₂ := by
  set S : Finset n := supportFinset x₁ ∪ supportFinset x₂
  obtain ⟨_, hcard, hsub⟩ := mulVec_sub_eq_zero_of_eq_mulVec hx₁ hx₂ heq rfl
  have hinj : Function.Injective (submatrixCols A S).mulVec :=
    (isUnit_conjTranspose_mul_self_iff_mulVec_injective (submatrixCols A S)).mp (hgram S hcard)
  have hres0 : restrictSupport (x₁ - x₂) S = 0 :=
    hinj (hsub.trans (Matrix.mulVec_zero _).symm)
  ext j
  by_cases hj : j ∈ S
  · have := congr_fun hres0 ⟨j, hj⟩
    rw [restrictSupport_apply, Pi.zero_apply, Pi.sub_apply, sub_eq_zero] at this
    exact this
  · have h₁ : j ∉ supportFinset x₁ := fun h ↦ hj (Finset.mem_union_left _ h)
    have h₂ : j ∉ supportFinset x₂ := fun h ↦ hj (Finset.mem_union_right _ h)
    rw [mem_supportFinset_iff, not_not] at h₁ h₂
    exact h₁.trans h₂.symm

/-- If every `k`-column submatrix Gram matrix of `A` is invertible (for `k ≤ Fintype.card n`),
then every submatrix Gram matrix on `S` with `S.card ≤ k` is invertible. -/
theorem forall_submatrixCols_gram_isUnit_le_of_card_eq
    [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n 𝕜} {k : ℕ} (hk : k ≤ Fintype.card n)
    (hgram : ∀ T : Finset n, T.card = k →
      IsUnit ((submatrixCols A T)ᴴ * submatrixCols A T)) :
    ∀ S : Finset n, S.card ≤ k →
      IsUnit ((submatrixCols A S)ᴴ * submatrixCols A S) := by
  intro S hS
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hS hk
  have hinjT : Function.Injective (submatrixCols A T).mulVec :=
    (isUnit_conjTranspose_mul_self_iff_mulVec_injective (submatrixCols A T)).mp (hgram T hTcard)
  rw [isUnit_conjTranspose_mul_self_iff_mulVec_injective]
  intro u v huv
  let extend : (S → 𝕜) → (T → 𝕜) := fun w j ↦
    if hj : j.1 ∈ S then w ⟨j.1, hj⟩ else 0
  have hext (w : S → 𝕜) :
      (submatrixCols A T).mulVec (extend w) = (submatrixCols A S).mulVec w := by
    ext i
    simp only [Matrix.mulVec, dotProduct, submatrixCols_apply]
    have hsumT :
        ∑ j : T, A i j.1 * extend w j = ∑ j ∈ T, A i j * if hj : j ∈ S then w ⟨j, hj⟩ else 0 :=
      Finset.sum_coe_sort T fun j ↦ A i j * if hj : j ∈ S then w ⟨j, hj⟩ else 0
    have hsumS :
        ∑ j : S, A i j.1 * w j = ∑ j ∈ S, A i j * if hj : j ∈ S then w ⟨j, hj⟩ else 0 := by
      calc
        ∑ j : S, A i j.1 * w j
            = ∑ j : S, A i j.1 * if hj : j.1 ∈ S then w ⟨j.1, hj⟩ else 0 :=
              Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
        _ = ∑ j ∈ S, A i j * if hj : j ∈ S then w ⟨j, hj⟩ else 0 :=
              Finset.sum_coe_sort S fun j ↦ A i j * if hj : j ∈ S then w ⟨j, hj⟩ else 0
    rw [hsumT, hsumS]
    refine (Finset.sum_subset hST fun j _ hjS ↦ ?_).symm
    simp [hjS]
  have hTuv : (submatrixCols A T).mulVec (extend u) = (submatrixCols A T).mulVec (extend v) := by
    rw [hext u, hext v, huv]
  have heq_ext : extend u = extend v := hinjT hTuv
  ext j
  have := congr_fun heq_ext ⟨j.1, hST j.2⟩
  simpa [extend, j.2] using this

/-- Exact-cardinality version of `2K`-Gram uniqueness: if `2 * K ≤ Fintype.card n` and every
`2K`-column submatrix Gram matrix is invertible, then any two `K`-sparse solutions coincide. -/
theorem eq_of_isSparse_of_forall_submatrixCols_gram_isUnit_card_eq
    [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n 𝕜} {K : ℕ} (hK : 2 * K ≤ Fintype.card n)
    (hgram : ∀ T : Finset n, T.card = 2 * K →
      IsUnit ((submatrixCols A T)ᴴ * submatrixCols A T))
    {x₁ x₂ : n → 𝕜} (hx₁ : IsSparse x₁ K) (hx₂ : IsSparse x₂ K)
    (heq : A.mulVec x₁ = A.mulVec x₂) : x₁ = x₂ :=
  eq_of_isSparse_of_forall_submatrixCols_gram_isUnit
    (forall_submatrixCols_gram_isUnit_le_of_card_eq hK hgram) hx₁ hx₂ heq

/-- Unique existence of a `K`-sparse solution to `A *ᵥ z = y` when a `K`-sparse solution
exists and every submatrix on at most `2 * K` columns has invertible Gram matrix. -/
theorem existsUnique_isSparse_mulVec_eq
    [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n 𝕜} {K : ℕ}
    (hgram : ∀ S : Finset n, S.card ≤ 2 * K →
      IsUnit ((submatrixCols A S)ᴴ * submatrixCols A S))
    {x : n → 𝕜} (hx : IsSparse x K) {y : m → 𝕜} (hy : A.mulVec x = y) :
    ∃! z : n → 𝕜, IsSparse z K ∧ A.mulVec z = y := by
  refine ⟨x, ⟨hx, hy⟩, fun z ⟨hz, hzy⟩ ↦ ?_⟩
  exact eq_of_isSparse_of_forall_submatrixCols_gram_isUnit hgram hz hx (hzy.trans hy.symm)

private lemma submatrixCols_mulVec_eq_sum_smul [CommRing 𝕜] (A : Matrix m n 𝕜) (S : Finset n)
    (v : S → 𝕜) :
    (submatrixCols A S).mulVec v = ∑ j : S, v j • A.col j.1 := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- For any `k : ℕ`, `(k : ℕ∞) < A.spark` if and only if every submatrix on at most `k`
columns has invertible Gram matrix. -/
theorem lt_spark_iff_forall_submatrixCols_gram_isUnit
    [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (k : ℕ) :
    (k : ℕ∞) < A.spark ↔
      ∀ S : Finset n, S.card ≤ k → IsUnit ((submatrixCols A S)ᴴ * submatrixCols A S) := by
  rw [Matrix.lt_spark_iff_linearIndependent]
  refine forall₂_congr fun S _ ↦ ?_
  rw [isUnit_conjTranspose_mul_self_iff_mulVec_injective, Fintype.linearIndependent_iff]
  constructor
  · intro hlin u v huv
    have hdiff : (submatrixCols A S).mulVec (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    rw [submatrixCols_mulVec_eq_sum_smul] at hdiff
    have h0 := hlin (u - v) hdiff
    ext j
    simpa [sub_eq_zero] using h0 j
  · intro hinj g hg
    rw [← submatrixCols_mulVec_eq_sum_smul] at hg
    have hg0 : g = 0 := hinj (hg.trans (Matrix.mulVec_zero _).symm)
    intro j
    simpa using congr_fun hg0 j

/-- Spark bridge for `2 * K`: `(2 * K : ℕ∞) < A.spark` holds if and only if every submatrix
on at most `2 * K` columns has invertible Gram matrix. -/
theorem two_mul_lt_spark_iff_forall_submatrixCols_gram_isUnit
    [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (K : ℕ) :
    (2 * K : ℕ∞) < A.spark ↔
      ∀ S : Finset n, S.card ≤ 2 * K → IsUnit ((submatrixCols A S)ᴴ * submatrixCols A S) := by
  rw [show (2 * K : ℕ∞) = ((2 * K : ℕ) : ℕ∞) by norm_cast]
  exact lt_spark_iff_forall_submatrixCols_gram_isUnit A (2 * K)

end UniqueReconstruction

/-! ### Sections 4–5: Coherence, Gershgorin localization, and classical sparsity bound -/

section CoherenceAndGershgorin

/-- Each column `i : S` of `submatrixCols A S` as a `EuclideanSpace` vector equals
`A.frameCol i.1`. -/
@[simp]
theorem frameCol_submatrixCols {m n 𝕜 : Type*} (A : Matrix m n 𝕜) (S : Finset n) (i : S) :
    (submatrixCols A S).frameCol i = A.frameCol i.1 := by
  ext r
  simp [Matrix.frameCol_apply, submatrixCols_apply]

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]

/-- Column restriction preserves energy normalization. -/
theorem isEnergyNormalized_submatrixCols {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A)
    (S : Finset n) : IsEnergyNormalized (submatrixCols A S) := by
  rw [isEnergyNormalized_iff] at hA ⊢
  intro k
  simpa using hA k.1

/-- The coherence index of any column-restricted submatrix is bounded above by the coherence
index of the full matrix `A`. -/
theorem colCoherence_submatrixCols_le (A : Matrix m n 𝕜) (S : Finset n) :
    colCoherence (submatrixCols A S) ≤ colCoherence A := by
  rw [colCoherence_le_iff _ (colCoherence_nonneg A)]
  intro i j hij
  have hne : i.1 ≠ j.1 := Subtype.coe_ne_coe.mpr hij
  have hnorm : normPairCoherence (submatrixCols A S) i j = normPairCoherence A i.1 j.1 := by
    simp [normPairCoherence_def]
  rw [hnorm]
  exact normPairCoherence_le_colCoherence A hne

/-- Entry formula for the submatrix Gram matrix `(submatrixCols A S)ᴴ * submatrixCols A S`. -/
theorem submatrixCols_gram_apply (A : Matrix m n 𝕜) (S : Finset n) (i j : S) :
    ((submatrixCols A S)ᴴ * submatrixCols A S) i j = ⟪A.frameCol i.1, A.frameCol j.1⟫_𝕜 := by
  rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, frameCol_submatrixCols,
    frameCol_submatrixCols]

/-- For an energy-normalized matrix `A`, every diagonal entry of
`(submatrixCols A S)ᴴ * submatrixCols A S` equals `1`. -/
theorem submatrixCols_gram_diag_of_isEnergyNormalized {A : Matrix m n 𝕜}
    (hA : IsEnergyNormalized A) (S : Finset n) (i : S) :
    ((submatrixCols A S)ᴴ * submatrixCols A S) i i = 1 :=
  conjTranspose_mul_self_diag_of_isEnergyNormalized (isEnergyNormalized_submatrixCols hA S) i

/-- For an energy-normalized matrix `A`, the norm of entry `(i, j)` of
`(submatrixCols A S)ᴴ * submatrixCols A S` equals `normPairCoherence A i.1 j.1`. -/
theorem norm_submatrixCols_gram_eq_normPairCoherence_of_isEnergyNormalized {A : Matrix m n 𝕜}
    (hA : IsEnergyNormalized A) (S : Finset n) (i j : S) :
    ‖((submatrixCols A S)ᴴ * submatrixCols A S) i j‖ = normPairCoherence A i.1 j.1 := by
  rw [submatrixCols_gram_apply, normPairCoherence_eq_norm_inner_of_isEnergyNormalized hA]

/-- Off-diagonal row sum of `(submatrixCols A S)ᴴ * submatrixCols A S` for an energy-normalized
matrix `A`. -/
theorem offDiagRowSum_submatrixCols_gram_of_isEnergyNormalized [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) (S : Finset n) (i : S) :
    ((submatrixCols A S)ᴴ * submatrixCols A S).offDiagRowSum i =
      ∑ j ∈ Finset.univ.erase i, normPairCoherence A i.1 j.1 := by
  rw [Matrix.offDiagRowSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact norm_submatrixCols_gram_eq_normPairCoherence_of_isEnergyNormalized hA S i j

/-- Gershgorin disc localization on `(submatrixCols A S)ᴴ * submatrixCols A S`: every
eigenvalue `lam` lies within the row Gershgorin disc of some column index `i : S`. -/
theorem exists_submatrixCols_gram_gershgorin_bound_of_hasEigenvalue [DecidableEq n]
    (A : Matrix m n 𝕜) (S : Finset n) {lam : 𝕜}
    (hlam : Module.End.HasEigenvalue
      (Matrix.toLin' ((submatrixCols A S)ᴴ * submatrixCols A S)) lam) :
    ∃ i : S,
      ‖lam - ((submatrixCols A S)ᴴ * submatrixCols A S) i i‖ ≤
        ∑ j ∈ Finset.univ.erase i, ‖((submatrixCols A S)ᴴ * submatrixCols A S) i j‖ := by
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinDisc_of_hasEigenvalue hlam
  rw [Matrix.mem_gershgorinDisc_iff, Matrix.offDiagRowSum_def] at hi
  exact ⟨i, hi⟩

/-- Energy-normalized Gershgorin localization on `(submatrixCols A S)ᴴ * submatrixCols A S`:
every eigenvalue `lam` satisfies `‖lam - 1‖ ≤ ∑ j ≠ i, normPairCoherence A i.1 j.1` for some
`i : S`. -/
theorem exists_submatrixCols_gram_norm_sub_one_le_of_hasEigenvalue [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) (S : Finset n) {lam : 𝕜}
    (hlam : Module.End.HasEigenvalue
      (Matrix.toLin' ((submatrixCols A S)ᴴ * submatrixCols A S)) lam) :
    ∃ i : S, ‖lam - 1‖ ≤ ∑ j ∈ Finset.univ.erase i, normPairCoherence A i.1 j.1 := by
  obtain ⟨i, hi⟩ := exists_submatrixCols_gram_gershgorin_bound_of_hasEigenvalue A S hlam
  refine ⟨i, ?_⟩
  rw [submatrixCols_gram_diag_of_isEnergyNormalized hA S i] at hi
  rwa [← offDiagRowSum_submatrixCols_gram_of_isEnergyNormalized hA S i, Matrix.offDiagRowSum_def]

/-- When every off-diagonal row coherence sum on `S` is strictly less than `1`, `0` cannot be an
eigenvalue of `(submatrixCols A S)ᴴ * submatrixCols A S`. -/
theorem not_hasEigenvalue_zero_submatrixCols_gram_of_sum_lt_one [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) {S : Finset n}
    (hsum : ∀ i : S, ∑ j ∈ Finset.univ.erase i, normPairCoherence A i.1 j.1 < 1) :
    ¬ Module.End.HasEigenvalue
      (Matrix.toLin' ((submatrixCols A S)ᴴ * submatrixCols A S)) 0 := by
  intro hzero
  obtain ⟨i, hi⟩ := exists_submatrixCols_gram_norm_sub_one_le_of_hasEigenvalue hA S hzero
  simp only [zero_sub, norm_neg, norm_one] at hi
  exact (hsum i).not_ge hi

/-- If `A` is energy-normalized and every off-diagonal row coherence sum on `S` is strictly
less than `1`, then `(submatrixCols A S)ᴴ * submatrixCols A S` is strictly row diagonally
dominant. -/
theorem isStrictlyRowDiagDominant_submatrixCols_gram_of_sum_lt_one [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) {S : Finset n}
    (hsum : ∀ i : S, ∑ j ∈ Finset.univ.erase i, normPairCoherence A i.1 j.1 < 1) :
    ((submatrixCols A S)ᴴ * submatrixCols A S).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro i
  rw [offDiagRowSum_submatrixCols_gram_of_isEnergyNormalized hA S i,
    submatrixCols_gram_diag_of_isEnergyNormalized hA S i, norm_one]
  exact hsum i

/-- If `A` is energy-normalized and every off-diagonal row coherence sum on `S` is strictly
less than `1`, then `(submatrixCols A S)ᴴ * submatrixCols A S` is invertible. -/
theorem isUnit_submatrixCols_gram_of_sum_lt_one [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) {S : Finset n}
    (hsum : ∀ i : S, ∑ j ∈ Finset.univ.erase i, normPairCoherence A i.1 j.1 < 1) :
    IsUnit ((submatrixCols A S)ᴴ * submatrixCols A S) :=
  (isStrictlyRowDiagDominant_submatrixCols_gram_of_sum_lt_one hA hsum).isUnit

/-- Determinant nonvanishing form of `isUnit_submatrixCols_gram_of_sum_lt_one`. -/
theorem det_submatrixCols_gram_ne_zero_of_sum_lt_one [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) {S : Finset n}
    (hsum : ∀ i : S, ∑ j ∈ Finset.univ.erase i, normPairCoherence A i.1 j.1 < 1) :
    ((submatrixCols A S)ᴴ * submatrixCols A S).det ≠ 0 :=
  (isStrictlyRowDiagDominant_submatrixCols_gram_of_sum_lt_one hA hsum).det_ne_zero

/-- If `A` is energy-normalized and `((2 * K : ℝ) - 1) * colCoherence A < 1`, then every
submatrix on at most `2 * K` columns has invertible Gram matrix. -/
theorem isUnit_submatrixCols_gram_of_classical_coherence_lt_one [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) {K : ℕ}
    (hcoh : ((2 * K : ℝ) - 1) * colCoherence A < 1)
    {S : Finset n} (hS : S.card ≤ 2 * K) :
    IsUnit ((submatrixCols A S)ᴴ * submatrixCols A S) := by
  refine isUnit_submatrixCols_gram_of_sum_lt_one hA fun i ↦ ?_
  have hterm : ∀ j ∈ Finset.univ.erase i, normPairCoherence A i.1 j.1 ≤ colCoherence A := by
    intro j hj
    have hij : i.1 ≠ j.1 := Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hj).symm
    exact normPairCoherence_le_colCoherence A hij
  have hsum_le :
      ∑ j ∈ Finset.univ.erase i, normPairCoherence A i.1 j.1 ≤
        ((Finset.univ.erase i).card : ℝ) * colCoherence A := by
    calc
      ∑ j ∈ Finset.univ.erase i, normPairCoherence A i.1 j.1
          ≤ ∑ _ ∈ Finset.univ.erase i, colCoherence A := Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase i).card : ℝ) * colCoherence A := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i.1, i.2⟩
  have hcard_erase : (Finset.univ.erase i).card = S.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_coe]
  have hcard_real : ((Finset.univ.erase i).card : ℝ) ≤ (2 * K : ℝ) - 1 := by
    rw [hcard_erase, Nat.cast_sub hS_pos, Nat.cast_one]
    have hS_real : (S.card : ℝ) ≤ (2 * K : ℝ) := by exact_mod_cast hS
    linarith
  have hmul_le :
      ((Finset.univ.erase i).card : ℝ) * colCoherence A ≤ ((2 * K : ℝ) - 1) * colCoherence A :=
    mul_le_mul_of_nonneg_right hcard_real (colCoherence_nonneg A)
  exact hsum_le.trans_lt (hmul_le.trans_lt hcoh)

/-- Classical coherence uniqueness theorem: if `A` is energy-normalized and
`((2 * K : ℝ) - 1) * colCoherence A < 1`, then any two `K`-sparse solutions to `A *ᵥ x = y`
are equal. -/
theorem eq_of_isSparse_of_classical_coherence_lt_one [Fintype n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) {K : ℕ}
    (hcoh : ((2 * K : ℝ) - 1) * colCoherence A < 1)
    {x₁ x₂ : n → 𝕜} (hx₁ : IsSparse x₁ K) (hx₂ : IsSparse x₂ K)
    (heq : A.mulVec x₁ = A.mulVec x₂) : x₁ = x₂ := by
  classical
  exact eq_of_isSparse_of_forall_submatrixCols_gram_isUnit
    (fun S hS ↦ isUnit_submatrixCols_gram_of_classical_coherence_lt_one hA hcoh hS)
    hx₁ hx₂ heq

/-- Unique existence under `((2 * K : ℝ) - 1) * colCoherence A < 1`. -/
theorem existsUnique_isSparse_mulVec_eq_of_classical_coherence_lt_one [Fintype n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) {K : ℕ}
    (hcoh : ((2 * K : ℝ) - 1) * colCoherence A < 1)
    {x : n → 𝕜} (hx : IsSparse x K) {y : m → 𝕜} (hy : A.mulVec x = y) :
    ∃! z : n → 𝕜, IsSparse z K ∧ A.mulVec z = y := by
  classical
  exact existsUnique_isSparse_mulVec_eq
    (fun S hS ↦ isUnit_submatrixCols_gram_of_classical_coherence_lt_one hA hcoh hS)
    hx hy

/-- Spark lower bound under `((2 * K : ℝ) - 1) * colCoherence A < 1`. -/
theorem two_mul_lt_spark_of_classical_coherence_lt_one [Fintype n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) {K : ℕ}
    (hcoh : ((2 * K : ℝ) - 1) * colCoherence A < 1) :
    (2 * K : ℕ∞) < A.spark := by
  classical
  exact (two_mul_lt_spark_iff_forall_submatrixCols_gram_isUnit A K).mpr
    fun S hS ↦ isUnit_submatrixCols_gram_of_classical_coherence_lt_one hA hcoh hS

/-- Exact algebraic equivalence between the classical sparsity bound `K < (1 + 1 / μ) / 2` and
the Gershgorin coherence inequality `((2 * K : ℝ) - 1) * μ < 1` for positive `μ`. -/
theorem lt_half_one_add_inv_iff_two_mul_sub_one_mul_lt {μ : ℝ} (hμ : 0 < μ) (K : ℕ) :
    (K : ℝ) < (1 + 1 / μ) / 2 ↔ ((2 * K : ℝ) - 1) * μ < 1 := by
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have h1 : (K : ℝ) * 2 < 1 + 1 / μ ↔ (2 * (K : ℝ) - 1) < 1 / μ := by
    constructor <;> intro h <;> linarith
  rw [h1, lt_div_iff₀ hμ]

/-- Invertibility of all `≤ 2 * K` submatrix Gram matrices under the classical coherence bound
`K < (1 + 1 / colCoherence A) / 2` (for `0 < colCoherence A`). -/
theorem isUnit_submatrixCols_gram_of_lt_classical_bound [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) (hμ : 0 < colCoherence A) {K : ℕ}
    (hK : (K : ℝ) < (1 + 1 / colCoherence A) / 2)
    {S : Finset n} (hS : S.card ≤ 2 * K) :
    IsUnit ((submatrixCols A S)ᴴ * submatrixCols A S) :=
  isUnit_submatrixCols_gram_of_classical_coherence_lt_one hA
    ((lt_half_one_add_inv_iff_two_mul_sub_one_mul_lt hμ K).mp hK) hS

/-- Classical coherence uniqueness theorem in fractional form: if `A` is energy-normalized,
`0 < colCoherence A`, and `(K : ℝ) < (1 + 1 / colCoherence A) / 2`, then any two `K`-sparse
solutions to `A *ᵥ x = y` coincide. -/
theorem eq_of_isSparse_of_lt_classical_bound [Fintype n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) (hμ : 0 < colCoherence A) {K : ℕ}
    (hK : (K : ℝ) < (1 + 1 / colCoherence A) / 2)
    {x₁ x₂ : n → 𝕜} (hx₁ : IsSparse x₁ K) (hx₂ : IsSparse x₂ K)
    (heq : A.mulVec x₁ = A.mulVec x₂) : x₁ = x₂ :=
  eq_of_isSparse_of_classical_coherence_lt_one hA
    ((lt_half_one_add_inv_iff_two_mul_sub_one_mul_lt hμ K).mp hK) hx₁ hx₂ heq

/-- Unique existence of a `K`-sparse solution under `0 < colCoherence A` and
`(K : ℝ) < (1 + 1 / colCoherence A) / 2`. -/
theorem existsUnique_isSparse_mulVec_eq_of_lt_classical_bound [Fintype n]
    {A : Matrix m n 𝕜} (hA : IsEnergyNormalized A) (hμ : 0 < colCoherence A) {K : ℕ}
    (hK : (K : ℝ) < (1 + 1 / colCoherence A) / 2)
    {x : n → 𝕜} (hx : IsSparse x K) {y : m → 𝕜} (hy : A.mulVec x = y) :
    ∃! z : n → 𝕜, IsSparse z K ∧ A.mulVec z = y :=
  existsUnique_isSparse_mulVec_eq_of_classical_coherence_lt_one hA
    ((lt_half_one_add_inv_iff_two_mul_sub_one_mul_lt hμ K).mp hK) hx hy

end CoherenceAndGershgorin

end Papers.arxiv_2105_13198
