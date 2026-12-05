/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha E. Kilmer, Arvind K. Saibaba,
   "Structured Matrix Approximations via Tensor Decompositions", arXiv:2105.01170v1,
   https://arxiv.org/abs/2105.01170. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01170.Basic

/-!
# Multilevel Block-Structured Matrix Approximations

Formalizes Sections 7.1–7.4 (`\label{sec:multilevel}`, `bHank2.tex` lines 964–1096) of Kilmer and
Saibaba, *Structured Matrix Approximations via Tensor Decompositions* (`arXiv:2105.01170v1`),
inside `namespace Papers.arxiv_2105_01170`.

## Main declarations

* Multilevel pattern synthesis and matrix–tensor mappings: `multiPattern`,
  `isFrobOrthonormal_multiPattern`, `multiMatToTensor`, `multiTensorToMat`,
  `multiStructWeighted`, `multiStructWeighted_apply_of_mem`, `multiStructWeighted_eq_of_blocks`,
  `multiLateralSlice_multiMatToTensor_multiStructWeighted`, `multiMatToTensor_multiTensorToMat`,
  `multiTensorToMat_multiMatToTensor_of_eq_patternKronSum`,
  `multiTensorToMat_multiMatToTensor_multiStructWeighted`.
* Multilevel Frobenius approximation equivalence: `frobenius_norm_multiTensorToMat`,
  `frobenius_norm_sub_multiTensorToMat`, `frobenius_norm_multiStructWeighted_sub_multiTensorToMat`,
  `frobenius_norm_sq_sub_multiTensorToMat_general`.
* Multilevel Tucker approximation, mode-`(L + 2)` unfolding, Kronecker sum, and rank bounds:
  `multiTuckerFactors`, `multiTuckerEval`, `multiTuckerMiddleBlock`,
  `multiLateralSlice_multiTuckerEval`, `transpose_multiLateralSlice_multiTuckerEval`,
  `multiModeLastUnfold`, `multiModeLastUnfold_multiTuckerEval`,
  `multiTensorToMat_multiTuckerEval_eq_mul`, `multiTensorToMat_multiTuckerEval`,
  `rank_multiTensorToMat_multiTuckerEval_le_left`,
  `rank_multiTensorToMat_multiTuckerEval_le_right`.

## Source correspondence

* Section 7.2 (lines 1030–1057): `multiPattern`, `isFrobOrthonormal_multiPattern`,
  `multiStructWeighted` (lines 1031–1034), `multiMatToTensor` (lines 1043–1045, restoring the
  commented-out square-root repetition weights), `multiModeLastUnfold` (lines 1049–1051),
  `multiTensorToMat` (line 1055), `multiMatToTensor_multiTensorToMat`,
  `multiTensorToMat_multiMatToTensor_of_eq_patternKronSum`, and
  `multiTensorToMat_multiMatToTensor_multiStructWeighted` (line 1056).
* Section 7.3 (Lemma 7.1, lines 1063–1068):
  `frobenius_norm_multiTensorToMat`, `frobenius_norm_sub_multiTensorToMat`,
  `frobenius_norm_multiStructWeighted_sub_multiTensorToMat`, and unconditional Pythagorean
  generalization `frobenius_norm_sq_sub_multiTensorToMat_general`.
* Section 7.4 (`\eqref{eq:multiTX}`–`\eqref{eq:defineH}`, lines 1071–1096):
  `multiTuckerFactors`, `multiTuckerEval` (`\eqref{eq:multiTX}`, line 1072),
  `multiModeLastUnfold_multiTuckerEval` (line 1077), `multiLateralSlice_multiTuckerEval` and
  `transpose_multiLateralSlice_multiTuckerEval` (lines 1079–1081),
  `multiTensorToMat_multiTuckerEval_eq_mul` (`\eqref{eq:matrixTX}`, line 1084),
  `multiTuckerMiddleBlock` (`\eqref{eq:defineH}`, line 1086), `multiTensorToMat_multiTuckerEval`
  (lines 1089–1093), `rank_multiTensorToMat_multiTuckerEval_le_left`, and
  `rank_multiTensorToMat_multiTuckerEval_le_right` (line 1096).

## Formalization notes

1. **Section 7.2 (`bHank2.tex` lines 1044–1045)**: The square-root repetition weight
   `%\left( \prod_{k=1}^{L}\eta_{i_k} \right)^{1/2}` is commented out in the displayed formula
   `X_{:, i_1, \dots, i_L, :} = \mathrm{twist}(A^{(i_1, \dots, i_L)})`, leaving the slices
   unweighted even though line 1033 and line 1122 include the square-root weights. Whenever any
   repetition count $\eta_{i_t} > 1$, the unweighted formula violates
   $\mathcal{M}_{\mathcal{E}}[\mathcal{T}_{\mathcal{E}}[A]] = A$ (line 1056); verified in
   `MultilevelApps.lean` by `unweighted_multiMatToTensor_erratum_witness` and repaired in
   `multiMatToTensor` via `multiLateralSlice_multiMatToTensor_multiStructWeighted`.
-/

@[expose] public section

namespace Papers.arxiv_2105_01170

open Matrix
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

private lemma real_sqrt_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg (f i))).mp ?_
  rw [Real.sq_sqrt (Finset.prod_nonneg hf), ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i hi ↦ (Real.sq_sqrt (hf i hi)).symm

private def multiSliceEquiv (m : ℕ) {L : ℕ} (p : Fin L → ℕ) (n : ℕ) :
    ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) ≃
      ((t : Fin L) → Fin (p t)) × Fin m × Fin n where
  toFun θ :=
    (fun t ↦ Fin.cast (multiSliceDims_succ_castSucc m p n t) (θ t.castSucc.succ),
      Fin.cast (multiSliceDims_zero m p n) (θ 0),
      Fin.cast (multiSliceDims_last m p n) (θ (Fin.last (L + 1))))
  invFun x := Fin.cons (α := fun d ↦ Fin (multiSliceDims m p n d))
    (Fin.cast (multiSliceDims_zero m p n).symm x.2.1)
    (Fin.snoc (α := fun s : Fin (L + 1) ↦ Fin (multiSliceDims m p n s.succ))
      (fun t ↦ Fin.cast (multiSliceDims_succ_castSucc m p n t).symm (x.1 t))
      (Fin.cast (multiSliceDims_last m p n).symm x.2.2))
  left_inv θ := by
    dsimp only; funext d; refine Fin.cases ?_ (fun s ↦ ?_) d
    · rw [Fin.cons_zero, Fin.cast_cast, Fin.cast_eq_self]
    · rw [Fin.cons_succ]; refine Fin.lastCases ?_ (fun t ↦ ?_) s
      · rw [Fin.snoc_last]; apply Fin.ext; simp
      · rw [Fin.snoc_castSucc, Fin.cast_cast, Fin.cast_eq_self]
  right_inv := fun ⟨idx, i, j⟩ ↦ by
    refine Prod.ext (funext fun t ↦ ?_) (Prod.ext ?_ ?_)
    · dsimp only; rw [Fin.cons_succ, Fin.snoc_castSucc, Fin.cast_cast, Fin.cast_eq_self]
    · dsimp only; rw [Fin.cons_zero, Fin.cast_cast, Fin.cast_eq_self]
    · dsimp only; rw [Fin.cons_last, Fin.snoc_last, Fin.cast_cast, Fin.cast_eq_self]

/-! ### 1. Multilevel pattern synthesis and matrix–tensor mappings -/

section MultilevelMappings

section SemiringMappings
variable {L m n : ℕ} {ℓ q p : Fin L → ℕ} {R : Type*} [CommSemiring R]

/-- The `L`-level Kronecker pattern matrix `⨂_{t : Fin L} E t (idx t)` associated with level
pattern families `E` at multi-index `idx`. -/
def multiPattern (E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) R)
    (idx : (t : Fin L) → Fin (p t)) :
    Matrix ((t : Fin L) → Fin (ℓ t)) ((t : Fin L) → Fin (q t)) R :=
  modeKronOp (fun t : Fin L ↦ E t (idx t))

/-- Definitional expansion of `multiPattern`. -/
theorem multiPattern_def (E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) R)
    (idx : (t : Fin L) → Fin (p t)) :
    multiPattern E idx = modeKronOp (fun t : Fin L ↦ E t (idx t)) := rfl

/-- Entrywise evaluation of `multiPattern`. -/
@[simp, grind =] theorem multiPattern_apply
    (E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) R)
    (idx : (t : Fin L) → Fin (p t))
    (i : (t : Fin L) → Fin (ℓ t)) (j : (t : Fin L) → Fin (q t)) :
    multiPattern E idx i j = ∏ t : Fin L, E t (idx t) (i t) (j t) := rfl

/-- Multilevel tensor-to-matrix synthesis mapping an order-`(L + 2)` tensor `X` of shape
`multiSliceDims m p n` to the `L`-level block matrix `∑ idx, multiPattern E idx ⊗ₖ X_{:, idx, :}`.
-/
def multiTensorToMat (E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) R)
    (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R) :
    Matrix (((t : Fin L) → Fin (ℓ t)) × Fin m) (((t : Fin L) → Fin (q t)) × Fin n) R :=
  patternKronSum (multiPattern E) (multiLateralSlice X)

/-- Definitional expansion of `multiTensorToMat`. -/
theorem multiTensorToMat_def (E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) R)
    (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R) :
    multiTensorToMat E X = patternKronSum (multiPattern E) (multiLateralSlice X) := rfl

/-- Entrywise evaluation of `multiTensorToMat`. -/
@[simp, grind =] theorem multiTensorToMat_apply
    (E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) R)
    (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R)
    (iu : ((t : Fin L) → Fin (ℓ t)) × Fin m) (jv : ((t : Fin L) → Fin (q t)) × Fin n) :
    multiTensorToMat E X iu jv =
      ∑ idx : (t : Fin L) → Fin (p t),
        (∏ t : Fin L, E t (idx t) (iu.1 t) (jv.1 t)) * multiLateralSlice X idx iu.2 jv.2 := by
  simp only [multiTensorToMat_def, patternKronSum_apply, multiPattern_apply]

/-- `multiTensorToMat E` maps the zero tensor `0` to `0`. -/
@[simp, grind =] theorem multiTensorToMat_zero
    (E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) R) :
    multiTensorToMat E (0 : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R) = 0 := by
  rw [multiTensorToMat_def, multiLateralSlice_zero, patternKronSum_zero]

/-- `multiTensorToMat E` preserves addition. -/
theorem multiTensorToMat_add
    (E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) R)
    (X₁ X₂ : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R) :
    multiTensorToMat E (X₁ + X₂) = multiTensorToMat E X₁ + multiTensorToMat E X₂ := by
  simp only [multiTensorToMat_def, multiLateralSlice_add, patternKronSum_add]

end SemiringMappings

/-- `multiTensorToMat E` preserves subtraction over any commutative ring. -/
theorem multiTensorToMat_sub {L m n : ℕ} {ℓ q p : Fin L → ℕ} {R : Type*} [CommRing R]
    (E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) R)
    (X₁ X₂ : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R) :
    multiTensorToMat E (X₁ - X₂) = multiTensorToMat E X₁ - multiTensorToMat E X₂ := by
  simp only [multiTensorToMat_def, multiLateralSlice_sub, patternKronSum_sub]

section RealMappings
variable {L m n : ℕ} {ℓ q p : Fin L → ℕ}

/-- If every level pattern family `E t` is Frobenius-orthonormal, then the multilevel product
pattern family `multiPattern E` is Frobenius-orthonormal. -/
theorem isFrobOrthonormal_multiPattern
    {E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) ℝ}
    (hE : ∀ t : Fin L, Matrix.IsFrobOrthonormal (E t)) :
    Matrix.IsFrobOrthonormal (multiPattern E) :=
  Matrix.IsFrobOrthonormal.modeKronOp hE

section MatToTensorDefs
variable (E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) ℝ)

/-- Multilevel matrix-to-tensor mapping assembling the right Kronecker contractions of `A` against
each multilevel pattern matrix `multiPattern E idx` into an order-`(L + 2)` tensor. -/
noncomputable def multiMatToTensor
    (A : Matrix (((t : Fin L) → Fin (ℓ t)) × Fin m) (((t : Fin L) → Fin (q t)) × Fin n) ℝ) :
    ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → ℝ :=
  multiSliceTensor (fun idx ↦ kroneckerRightContract (multiPattern E idx) A)

/-- Definitional expansion of `multiMatToTensor`. -/
theorem multiMatToTensor_def
    (A : Matrix (((t : Fin L) → Fin (ℓ t)) × Fin m) (((t : Fin L) → Fin (q t)) × Fin n) ℝ) :
    multiMatToTensor E A =
      multiSliceTensor (fun idx ↦ kroneckerRightContract (multiPattern E idx) A) := rfl

/-- Coordinate evaluation of `multiMatToTensor`. -/
@[simp, grind =] theorem multiMatToTensor_apply
    (A : Matrix (((t : Fin L) → Fin (ℓ t)) × Fin m) (((t : Fin L) → Fin (q t)) × Fin n) ℝ)
    (θ : (d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) :
    multiMatToTensor E A θ =
      kroneckerRightContract
        (multiPattern E fun t ↦
          Fin.cast (multiSliceDims_succ_castSucc m p n t) (θ t.castSucc.succ))
        A
        (Fin.cast (multiSliceDims_zero m p n) (θ 0))
        (Fin.cast (multiSliceDims_last m p n) (θ (Fin.last (L + 1)))) := rfl

/-- Extracting the lateral slice of `multiMatToTensor E A` at multi-index `idx` yields
`kroneckerRightContract (multiPattern E idx) A`. -/
@[simp, grind =] theorem multiLateralSlice_multiMatToTensor
    (A : Matrix (((t : Fin L) → Fin (ℓ t)) × Fin m) (((t : Fin L) → Fin (q t)) × Fin n) ℝ)
    (idx : (t : Fin L) → Fin (p t)) :
    multiLateralSlice (multiMatToTensor E A) idx =
      kroneckerRightContract (multiPattern E idx) A :=
  congr_fun (multiLateralSlice_multiSliceTensor _) idx

/-- `multiMatToTensor E` maps `0` to `0`. -/
@[simp, grind =] theorem multiMatToTensor_zero :
    multiMatToTensor E
      (0 : Matrix (((t : Fin L) → Fin (ℓ t)) × Fin m) (((t : Fin L) → Fin (q t)) × Fin n) ℝ) =
        0 := by
  simp only [multiMatToTensor_def, kroneckerRightContract_zero_right]; rfl

/-- `multiMatToTensor E` preserves subtraction. -/
theorem multiMatToTensor_sub
    (A₁ A₂ : Matrix (((t : Fin L) → Fin (ℓ t)) × Fin m) (((t : Fin L) → Fin (q t)) × Fin n) ℝ) :
    multiMatToTensor E (A₁ - A₂) = multiMatToTensor E A₁ - multiMatToTensor E A₂ := by
  simp only [multiMatToTensor_def, kroneckerRightContract_sub_right]; rfl

end MatToTensorDefs

/-- Multilevel weighted indicator synthesis placing block `A_blk idx` at all multi-indices `(i, j)`
whose level coordinates lie in `S t (idx t)`, with normalized indicator patterns weighted by
`√(∏ t, |S t (idx t)|)`. -/
noncomputable def multiStructWeighted
    (S : (t : Fin L) → Fin (p t) → Finset (Fin (ℓ t) × Fin (q t)))
    (A_blk : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) ℝ) :
    Matrix (((t : Fin L) → Fin (ℓ t)) × Fin m) (((t : Fin L) → Fin (q t)) × Fin n) ℝ :=
  patternKronSum
    (fun idx ↦ modeKronOp (fun t : Fin L ↦ normIndicator (S t (idx t))))
    (fun idx ↦ Real.sqrt (∏ t : Fin L, ((S t (idx t)).card : ℝ)) • A_blk idx)

/-- Definitional expansion of `multiStructWeighted`. -/
theorem multiStructWeighted_def
    (S : (t : Fin L) → Fin (p t) → Finset (Fin (ℓ t) × Fin (q t)))
    (A_blk : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) ℝ) :
    multiStructWeighted S A_blk =
      patternKronSum
        (fun idx ↦ modeKronOp (fun t : Fin L ↦ normIndicator (S t (idx t))))
        (fun idx ↦ Real.sqrt (∏ t : Fin L, ((S t (idx t)).card : ℝ)) • A_blk idx) := rfl

/-- Entrywise evaluation of `multiStructWeighted` via level-wise indicator cancellation of
`√|S t (idx t)|`. -/
@[simp, grind =] theorem multiStructWeighted_apply
    (S : (t : Fin L) → Fin (p t) → Finset (Fin (ℓ t) × Fin (q t)))
    (A_blk : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) ℝ)
    (iu : ((t : Fin L) → Fin (ℓ t)) × Fin m) (jv : ((t : Fin L) → Fin (q t)) × Fin n) :
    multiStructWeighted S A_blk iu jv =
      ∑ idx : (t : Fin L) → Fin (p t),
        if ∀ t : Fin L, (iu.1 t, jv.1 t) ∈ S t (idx t) then A_blk idx iu.2 jv.2 else 0 := by
  rw [multiStructWeighted_def, patternKronSum_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [modeKronOp_apply, Matrix.smul_apply, smul_eq_mul,
    real_sqrt_prod Finset.univ (fun t _ ↦ Nat.cast_nonneg _)]
  have hprod :
      (∏ t : Fin L, normIndicator (S t (idx t)) (iu.1 t) (jv.1 t)) *
          ((∏ t : Fin L, Real.sqrt ((S t (idx t)).card : ℝ)) * A_blk idx iu.2 jv.2) =
        (∏ t : Fin L, if (iu.1 t, jv.1 t) ∈ S t (idx t) then (1 : ℝ) else 0) *
          A_blk idx iu.2 jv.2 := by
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [mul_comm, ← smul_eq_mul, ← Matrix.smul_apply, smul_sqrt_card_normIndicator_apply]
  rw [hprod]
  by_cases hall : ∀ t : Fin L, (iu.1 t, jv.1 t) ∈ S t (idx t)
  · simp [hall]
  · simp only [hall, ↓reduceIte]; push Not at hall; obtain ⟨t₀, ht₀⟩ := hall
    rw [Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀]), zero_mul]

/-- Entrywise block recovery for `multiStructWeighted`: when each level's support sets are
pairwise disjoint, the `(i, j)` block of `multiStructWeighted S A_blk` equals `A_blk idx` whenever
`(i t, j t) ∈ S t (idx t)` for every level `t`. -/
theorem multiStructWeighted_apply_of_mem
    {S : (t : Fin L) → Fin (p t) → Finset (Fin (ℓ t) × Fin (q t))}
    (hdisj : ∀ t : Fin L, Pairwise (Function.onFun Disjoint (S t)))
    (A_blk : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) ℝ)
    {idx : (t : Fin L) → Fin (p t)}
    {i : (t : Fin L) → Fin (ℓ t)} {j : (t : Fin L) → Fin (q t)}
    (hmem : ∀ t : Fin L, (i t, j t) ∈ S t (idx t)) (u : Fin m) (v : Fin n) :
    multiStructWeighted S A_blk (i, u) (j, v) = A_blk idx u v := by
  rw [multiStructWeighted_apply, Finset.sum_eq_single idx]
  · simp [hmem]
  · intro idx' _ hne
    obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hne
    have hnot : ¬ ∀ t : Fin L, (i t, j t) ∈ S t (idx' t) := fun hall ↦
      Finset.disjoint_left.mp (hdisj t₀ ht₀.symm) (hmem t₀) (hall t₀)
    simp [hnot]
  · exact fun h ↦ absurd (Finset.mem_univ idx) h

/-- Exact multilevel block-matrix decomposition: a matrix `A` whose blocks are constant equal to
`A_blk idx` on the product support `∏ t, S t (idx t)` and zero outside all product supports equals
`multiStructWeighted S A_blk`. -/
theorem multiStructWeighted_eq_of_blocks
    {S : (t : Fin L) → Fin (p t) → Finset (Fin (ℓ t) × Fin (q t))}
    (hdisj : ∀ t : Fin L, Pairwise (Function.onFun Disjoint (S t)))
    {A : Matrix (((t : Fin L) → Fin (ℓ t)) × Fin m) (((t : Fin L) → Fin (q t)) × Fin n) ℝ}
    {A_blk : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) ℝ}
    (hblk : ∀ idx i j, (∀ t, (i t, j t) ∈ S t (idx t)) → ∀ u v, A (i, u) (j, v) = A_blk idx u v)
    (hzero : ∀ i j, (∀ idx : (t : Fin L) → Fin (p t), ¬ ∀ t, (i t, j t) ∈ S t (idx t)) →
      ∀ u v, A (i, u) (j, v) = 0) :
    multiStructWeighted S A_blk = A := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases hex : ∃ idx : (t : Fin L) → Fin (p t), ∀ t, (i t, j t) ∈ S t (idx t)
  · obtain ⟨idx, hidx⟩ := hex
    rw [multiStructWeighted_apply_of_mem hdisj A_blk hidx u v, hblk idx i j hidx u v]
  · have hnot : ∀ idx : (t : Fin L) → Fin (p t), ¬ ∀ t, (i t, j t) ∈ S t (idx t) :=
      fun idx hidx ↦ hex ⟨idx, hidx⟩
    rw [multiStructWeighted_apply, Finset.sum_eq_zero fun idx _ ↦ by simp [hnot idx],
      hzero i j hnot u v]

/-- Extracting the lateral slice of `multiMatToTensor` on `multiStructWeighted S A_blk` recovers
the square-root-weighted block `√(∏ t, |S t (idx t)|) • A_blk idx`. -/
theorem multiLateralSlice_multiMatToTensor_multiStructWeighted
    {S : (t : Fin L) → Fin (p t) → Finset (Fin (ℓ t) × Fin (q t))}
    (hne : ∀ t k, (S t k).Nonempty)
    (hdisj : ∀ t, Pairwise (Function.onFun Disjoint (S t)))
    (A_blk : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) ℝ)
    (idx : (t : Fin L) → Fin (p t)) :
    multiLateralSlice
      (multiMatToTensor (fun t k ↦ normIndicator (S t k)) (multiStructWeighted S A_blk)) idx =
        Real.sqrt (∏ t : Fin L, ((S t (idx t)).card : ℝ)) • A_blk idx := by
  rw [multiLateralSlice_multiMatToTensor, multiStructWeighted_def]
  exact (isFrobOrthonormal_multiPattern fun t ↦
    isFrobOrthonormal_normIndicator (hne t) (hdisj t)).kroneckerRightContract_patternKronSum _ idx

/-- Left-inverse property: for level-wise Frobenius-orthonormal pattern families `E`, applying
`multiMatToTensor E` after `multiTensorToMat E` recovers every order-`(L + 2)` tensor `X`. -/
@[grind =] theorem multiMatToTensor_multiTensorToMat
    {E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) ℝ}
    (hE : ∀ t, Matrix.IsFrobOrthonormal (E t))
    (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → ℝ) :
    multiMatToTensor E (multiTensorToMat E X) = X := by
  rw [multiMatToTensor_def, multiTensorToMat_def,
    show (fun idx ↦ kroneckerRightContract (multiPattern E idx)
      (patternKronSum (multiPattern E) (multiLateralSlice X))) = multiLateralSlice X from
      funext fun idx ↦ (isFrobOrthonormal_multiPattern hE).kroneckerRightContract_patternKronSum
        (multiLateralSlice X) idx,
    multiSliceTensor_multiLateralSlice]

/-- Right-inverse property on the multilevel structured subspace: for level-wise
Frobenius-orthonormal pattern families `E`, `multiTensorToMat E (multiMatToTensor E A) = A`
whenever `A = patternKronSum (multiPattern E) B`. -/
theorem multiTensorToMat_multiMatToTensor_of_eq_patternKronSum
    {E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) ℝ}
    (hE : ∀ t, Matrix.IsFrobOrthonormal (E t))
    {A : Matrix (((t : Fin L) → Fin (ℓ t)) × Fin m) (((t : Fin L) → Fin (q t)) × Fin n) ℝ}
    {B : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) ℝ}
    (hA : A = patternKronSum (multiPattern E) B) :
    multiTensorToMat E (multiMatToTensor E A) = A := by
  rw [hA, multiTensorToMat_def, multiMatToTensor_def, multiLateralSlice_multiSliceTensor]
  exact congr_arg (patternKronSum (multiPattern E))
    (funext fun idx ↦
      (isFrobOrthonormal_multiPattern hE).kroneckerRightContract_patternKronSum B idx)

/-- Right-inverse specialization for `multiStructWeighted S A_blk` under nonempty pairwise-disjoint
supports on every level. -/
theorem multiTensorToMat_multiMatToTensor_multiStructWeighted
    {S : (t : Fin L) → Fin (p t) → Finset (Fin (ℓ t) × Fin (q t))}
    (hne : ∀ t k, (S t k).Nonempty)
    (hdisj : ∀ t, Pairwise (Function.onFun Disjoint (S t)))
    (A_blk : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) ℝ) :
    multiTensorToMat (fun t k ↦ normIndicator (S t k))
      (multiMatToTensor (fun t k ↦ normIndicator (S t k)) (multiStructWeighted S A_blk)) =
        multiStructWeighted S A_blk :=
  multiTensorToMat_multiMatToTensor_of_eq_patternKronSum
    (fun t ↦ isFrobOrthonormal_normIndicator (hne t) (hdisj t))
    (multiStructWeighted_def S A_blk)

end RealMappings

end MultilevelMappings

/-! ### 2. Multilevel Frobenius approximation equivalence -/

section MultilevelFrobenius
variable {L m n : ℕ} {ℓ q p : Fin L → ℕ}

/-- Frobenius-norm isometry of `multiTensorToMat E` when every level pattern family `E t` is
Frobenius-orthonormal. -/
theorem frobenius_norm_multiTensorToMat
    {E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) ℝ}
    (hE : ∀ t, Matrix.IsFrobOrthonormal (E t))
    (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → ℝ) :
    ‖multiTensorToMat E X‖ = frobeniusNorm X :=
  frobenius_norm_patternKronSum_modeKronOp_multiLateralSlice hE X

/-- Exact Frobenius-norm equivalence between multilevel structured matrix approximation and
order-`(L + 2)` tensor approximation: when every `E t` is Frobenius-orthonormal and `A` lies in
the `patternKronSum (multiPattern E)` subspace,
`‖A - multiTensorToMat E T‖ = frobeniusNorm (multiMatToTensor E A - T)`. -/
theorem frobenius_norm_sub_multiTensorToMat
    {E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) ℝ}
    (hE : ∀ t, Matrix.IsFrobOrthonormal (E t))
    {A : Matrix (((t : Fin L) → Fin (ℓ t)) × Fin m) (((t : Fin L) → Fin (q t)) × Fin n) ℝ}
    (hA : ∃ B, A = patternKronSum (multiPattern E) B)
    (T : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → ℝ) :
    ‖A - multiTensorToMat E T‖ = frobeniusNorm (multiMatToTensor E A - T) := by
  obtain ⟨B, hAB⟩ := hA
  calc ‖A - multiTensorToMat E T‖
      = ‖multiTensorToMat E (multiMatToTensor E A) - multiTensorToMat E T‖ := by
          rw [multiTensorToMat_multiMatToTensor_of_eq_patternKronSum hE hAB]
    _ = ‖multiTensorToMat E (multiMatToTensor E A - T)‖ := by rw [multiTensorToMat_sub]
    _ = frobeniusNorm (multiMatToTensor E A - T) := frobenius_norm_multiTensorToMat hE _

/-- Exact Frobenius-norm approximation equivalence specialized to `multiStructWeighted` for nonempty
pairwise-disjoint level supports. -/
theorem frobenius_norm_multiStructWeighted_sub_multiTensorToMat
    {S : (t : Fin L) → Fin (p t) → Finset (Fin (ℓ t) × Fin (q t))}
    (hne : ∀ t k, (S t k).Nonempty)
    (hdisj : ∀ t, Pairwise (Function.onFun Disjoint (S t)))
    (A_blk : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) ℝ)
    (T : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → ℝ) :
    ‖multiStructWeighted S A_blk - multiTensorToMat (fun t k ↦ normIndicator (S t k)) T‖ =
      frobeniusNorm
        (multiMatToTensor (fun t k ↦ normIndicator (S t k)) (multiStructWeighted S A_blk) - T) :=
  frobenius_norm_sub_multiTensorToMat
    (fun t ↦ isFrobOrthonormal_normIndicator (hne t) (hdisj t))
    ⟨_, multiStructWeighted_def S A_blk⟩ T

/-- Unconditional Pythagorean residual decomposition for arbitrary matrices `A` and level-wise
Frobenius-orthonormal pattern families `E`:
`‖A - multiTensorToMat E T‖^2 = ‖A - multiTensorToMat E (multiMatToTensor E A)‖^2 +
frobeniusNorm (multiMatToTensor E A - T)^2`. -/
theorem frobenius_norm_sq_sub_multiTensorToMat_general
    {E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) ℝ}
    (hE : ∀ t, Matrix.IsFrobOrthonormal (E t))
    (A : Matrix (((t : Fin L) → Fin (ℓ t)) × Fin m) (((t : Fin L) → Fin (q t)) × Fin n) ℝ)
    (T : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → ℝ) :
    ‖A - multiTensorToMat E T‖ ^ 2 =
      ‖A - multiTensorToMat E (multiMatToTensor E A)‖ ^ 2 +
        frobeniusNorm (multiMatToTensor E A - T) ^ 2 := by
  rw [multiTensorToMat_def,
    (isFrobOrthonormal_multiPattern hE).frobenius_norm_sq_sub_patternKronSum A
      (multiLateralSlice T)]
  have hproj :
      patternKronSum (multiPattern E) (fun idx ↦ kroneckerRightContract (multiPattern E idx) A) =
        multiTensorToMat E (multiMatToTensor E A) := by
    rw [multiTensorToMat_def, multiMatToTensor_def, multiLateralSlice_multiSliceTensor]
  have hdiff :
      (∑ idx : (t : Fin L) → Fin (p t),
          ‖kroneckerRightContract (multiPattern E idx) A - multiLateralSlice T idx‖ ^ 2) =
        frobeniusNorm (multiMatToTensor E A - T) ^ 2 := by
    rw [← sum_frobenius_norm_sq_multiLateralSlice (multiMatToTensor E A - T)]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [multiLateralSlice_sub, Pi.sub_apply, multiLateralSlice_multiMatToTensor]
  rw [hproj, hdiff]

end MultilevelFrobenius

/-! ### 3. Multilevel Tucker approximation, mode-`(L + 2)` unfolding, Kronecker sum, and rank -/

section MultilevelTucker

section UnfoldingDef
variable {L m n : ℕ} {p : Fin L → ℕ} {R : Type*}

/-- Mode-`(L + 2)` unfolding placing the transposed lateral slices
`(multiLateralSlice X idx)ᵀ` side by side as an `n × ((∏ t, p t) * m)` matrix. -/
def multiModeLastUnfold (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R) :
    Matrix (Fin n) (((t : Fin L) → Fin (p t)) × Fin m) R :=
  Matrix.of fun c idx_r ↦ (multiLateralSlice X idx_r.1)ᵀ c idx_r.2

/-- Definitional expansion of `multiModeLastUnfold`. -/
theorem multiModeLastUnfold_def (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R) :
    multiModeLastUnfold X =
      Matrix.of fun c idx_r ↦ (multiLateralSlice X idx_r.1)ᵀ c idx_r.2 := rfl

/-- Entrywise evaluation of `multiModeLastUnfold`. -/
@[simp, grind =] theorem multiModeLastUnfold_apply
    (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R)
    (c : Fin n) (idx_r : ((t : Fin L) → Fin (p t)) × Fin m) :
    multiModeLastUnfold X c idx_r = multiLateralSlice X idx_r.1 idx_r.2 c := rfl

end UnfoldingDef

section TuckerFactorsDef
variable {L m n k_x k_z : ℕ} {p k : Fin L → ℕ} {R : Type*}

/-- Mode factor family on `Fin (L + 2)` placing `X_f` in mode `0`, `Y_f t` in mode
`t.castSucc.succ`, and `Z_f` in mode `Fin.last (L + 1)`. -/
def multiTuckerFactors (X_f : Matrix (Fin m) (Fin k_x) R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (Z_f : Matrix (Fin n) (Fin k_z) R) :
    (d : Fin (L + 2)) →
      Matrix (Fin (multiSliceDims m p n d)) (Fin (multiSliceDims k_x k k_z d)) R :=
  Fin.cons
    (α := fun d ↦ Matrix (Fin (multiSliceDims m p n d)) (Fin (multiSliceDims k_x k k_z d)) R)
    (X_f.submatrix (finCongr (multiSliceDims_zero m p n))
      (finCongr (multiSliceDims_zero k_x k k_z)))
    (Fin.snoc
      (α := fun s : Fin (L + 1) ↦
        Matrix (Fin (multiSliceDims m p n s.succ)) (Fin (multiSliceDims k_x k k_z s.succ)) R)
      (fun t ↦ (Y_f t).submatrix
        (finCongr (multiSliceDims_succ_castSucc m p n t))
        (finCongr (multiSliceDims_succ_castSucc k_x k k_z t)))
      (Z_f.submatrix
        (finCongr (multiSliceDims_last m p n))
        (finCongr (multiSliceDims_last k_x k k_z))))

/-- Definitional expansion of `multiTuckerFactors`. -/
theorem multiTuckerFactors_def (X_f : Matrix (Fin m) (Fin k_x) R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (Z_f : Matrix (Fin n) (Fin k_z) R) :
    multiTuckerFactors X_f Y_f Z_f =
      Fin.cons
        (α := fun d ↦ Matrix (Fin (multiSliceDims m p n d)) (Fin (multiSliceDims k_x k k_z d)) R)
        (X_f.submatrix (finCongr (multiSliceDims_zero m p n))
          (finCongr (multiSliceDims_zero k_x k k_z)))
        (Fin.snoc
          (α := fun s : Fin (L + 1) ↦
            Matrix (Fin (multiSliceDims m p n s.succ)) (Fin (multiSliceDims k_x k k_z s.succ)) R)
          (fun t ↦ (Y_f t).submatrix
            (finCongr (multiSliceDims_succ_castSucc m p n t))
            (finCongr (multiSliceDims_succ_castSucc k_x k k_z t)))
          (Z_f.submatrix
            (finCongr (multiSliceDims_last m p n))
            (finCongr (multiSliceDims_last k_x k k_z)))) := rfl

/-- Mode-`0` entry evaluation of `multiTuckerFactors`. -/
@[simp, grind =] theorem multiTuckerFactors_zero_apply (X_f : Matrix (Fin m) (Fin k_x) R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (Z_f : Matrix (Fin n) (Fin k_z) R)
    (i : Fin (multiSliceDims m p n 0)) (j : Fin (multiSliceDims k_x k k_z 0)) :
    multiTuckerFactors X_f Y_f Z_f 0 i j =
      X_f (Fin.cast (multiSliceDims_zero m p n) i)
        (Fin.cast (multiSliceDims_zero k_x k k_z) j) := rfl

/-- Middle-mode entry evaluation of `multiTuckerFactors` at `t.castSucc.succ`. -/
@[simp, grind =] theorem multiTuckerFactors_succ_castSucc_apply (X_f : Matrix (Fin m) (Fin k_x) R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (Z_f : Matrix (Fin n) (Fin k_z) R) (t : Fin L)
    (i : Fin (multiSliceDims m p n t.castSucc.succ))
    (j : Fin (multiSliceDims k_x k k_z t.castSucc.succ)) :
    multiTuckerFactors X_f Y_f Z_f t.castSucc.succ i j =
      Y_f t (Fin.cast (multiSliceDims_succ_castSucc m p n t) i)
        (Fin.cast (multiSliceDims_succ_castSucc k_x k k_z t) j) := by
  rw [multiTuckerFactors_def, Fin.cons_succ, Fin.snoc_castSucc]; rfl

/-- Final-mode entry evaluation of `multiTuckerFactors` at `Fin.last (L + 1)`. -/
@[simp, grind =] theorem multiTuckerFactors_last_apply (X_f : Matrix (Fin m) (Fin k_x) R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (Z_f : Matrix (Fin n) (Fin k_z) R)
    (i : Fin (multiSliceDims m p n (Fin.last (L + 1))))
    (j : Fin (multiSliceDims k_x k k_z (Fin.last (L + 1)))) :
    multiTuckerFactors X_f Y_f Z_f (Fin.last (L + 1)) i j =
      Z_f (Fin.cast (multiSliceDims_last m p n) i)
        (Fin.cast (multiSliceDims_last k_x k k_z) j) := by
  rw [multiTuckerFactors_def, Fin.cons_last, Fin.snoc_last]; rfl

end TuckerFactorsDef

section TuckerAlgebra
variable {L m n k_x k_z : ℕ} {ℓ q p k : Fin L → ℕ} {R : Type*} [CommSemiring R]

/-- Multilevel order-`(L + 2)` Tucker tensor contraction
`G ×₁ X_f ×₂ Y_f 0 ×⋯×_{L+1} Y_f (L - 1) ×_{L+2} Z_f`. -/
def multiTuckerEval (G : ((d : Fin (L + 2)) → Fin (multiSliceDims k_x k k_z d)) → R)
    (X_f : Matrix (Fin m) (Fin k_x) R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (Z_f : Matrix (Fin n) (Fin k_z) R) :
    ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R :=
  multilinearContract (multiTuckerFactors X_f Y_f Z_f) G

/-- Definitional expansion of `multiTuckerEval`. -/
theorem multiTuckerEval_def (G : ((d : Fin (L + 2)) → Fin (multiSliceDims k_x k k_z d)) → R)
    (X_f : Matrix (Fin m) (Fin k_x) R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (Z_f : Matrix (Fin n) (Fin k_z) R) :
    multiTuckerEval G X_f Y_f Z_f = multilinearContract (multiTuckerFactors X_f Y_f Z_f) G := rfl

/-- Coordinate evaluation of `multiTuckerEval`. -/
@[simp, grind =] theorem multiTuckerEval_apply
    (G : ((d : Fin (L + 2)) → Fin (multiSliceDims k_x k k_z d)) → R)
    (X_f : Matrix (Fin m) (Fin k_x) R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (Z_f : Matrix (Fin n) (Fin k_z) R)
    (θ : (d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) :
    multiTuckerEval G X_f Y_f Z_f θ =
      ∑ ω : (d : Fin (L + 2)) → Fin (multiSliceDims k_x k k_z d),
        (∏ d : Fin (L + 2), multiTuckerFactors X_f Y_f Z_f d (θ d) (ω d)) * G ω := by
  rw [multiTuckerEval_def, multilinearContract_apply]

/-- Middle-mode contracted core slice `∑ j, (∏ t, Y_f t (idx t) (j t)) • multiLateralSlice G j`. -/
def multiTuckerMiddleBlock (G : ((d : Fin (L + 2)) → Fin (multiSliceDims k_x k k_z d)) → R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (idx : (t : Fin L) → Fin (p t)) : Matrix (Fin k_x) (Fin k_z) R :=
  ∑ j : (t : Fin L) → Fin (k t), (∏ t : Fin L, Y_f t (idx t) (j t)) • multiLateralSlice G j

/-- Definitional expansion of `multiTuckerMiddleBlock`. -/
theorem multiTuckerMiddleBlock_def
    (G : ((d : Fin (L + 2)) → Fin (multiSliceDims k_x k k_z d)) → R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (idx : (t : Fin L) → Fin (p t)) :
    multiTuckerMiddleBlock G Y_f idx =
      ∑ j : (t : Fin L) → Fin (k t),
        (∏ t : Fin L, Y_f t (idx t) (j t)) • multiLateralSlice G j := rfl

/-- Entrywise evaluation of `multiTuckerMiddleBlock`. -/
@[simp, grind =] theorem multiTuckerMiddleBlock_apply
    (G : ((d : Fin (L + 2)) → Fin (multiSliceDims k_x k k_z d)) → R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (idx : (t : Fin L) → Fin (p t)) (a : Fin k_x) (b : Fin k_z) :
    multiTuckerMiddleBlock G Y_f idx a b =
      ∑ j : (t : Fin L) → Fin (k t),
        (∏ t : Fin L, Y_f t (idx t) (j t)) * multiLateralSlice G j a b := by
  simp only [multiTuckerMiddleBlock_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private lemma prod_fin_add_two {α : Type*} [CommMonoid α] {L : ℕ} (f : Fin (L + 2) → α) :
    (∏ d : Fin (L + 2), f d) =
      f 0 * ((∏ t : Fin L, f t.castSucc.succ) * f (Fin.last (L + 1))) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, Fin.succ_last]

/-- Lateral-slice evaluation of a multilevel Tucker tensor:
`multiLateralSlice (multiTuckerEval G X_f Y_f Z_f) idx =
X_f * multiTuckerMiddleBlock G Y_f idx * Z_fᵀ`. -/
theorem multiLateralSlice_multiTuckerEval
    (G : ((d : Fin (L + 2)) → Fin (multiSliceDims k_x k k_z d)) → R)
    (X_f : Matrix (Fin m) (Fin k_x) R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (Z_f : Matrix (Fin n) (Fin k_z) R)
    (idx : (t : Fin L) → Fin (p t)) :
    multiLateralSlice (multiTuckerEval G X_f Y_f Z_f) idx =
      X_f * multiTuckerMiddleBlock G Y_f idx * Z_fᵀ := by
  ext r c
  rw [multiLateralSlice_apply, multiTuckerEval_apply]
  have hsum :
      (∑ ω : (d : Fin (L + 2)) → Fin (multiSliceDims k_x k k_z d),
          (∏ d : Fin (L + 2),
              multiTuckerFactors X_f Y_f Z_f d
                ((multiSliceEquiv m p n).symm (idx, r, c) d) (ω d)) * G ω) =
        ∑ x : ((t : Fin L) → Fin (k t)) × Fin k_x × Fin k_z,
          (X_f r x.2.1 * ((∏ t : Fin L, Y_f t (idx t) (x.1 t)) * Z_f c x.2.2)) *
            multiLateralSlice G x.1 x.2.1 x.2.2 := by
    refine Fintype.sum_equiv (multiSliceEquiv k_x k k_z) _ _ fun ω ↦ ?_
    rw [prod_fin_add_two, multiTuckerFactors_zero_apply, multiTuckerFactors_last_apply]
    simp only [multiTuckerFactors_succ_castSucc_apply, multiSliceEquiv, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ, Fin.cons_last, Fin.snoc_castSucc,
      Fin.snoc_last, Fin.cast_cast, Fin.cast_eq_self]
    congr 1; rw [multiLateralSlice_apply]
    exact (congr_arg G ((multiSliceEquiv k_x k k_z).symm_apply_apply ω)).symm
  change (∑ ω : (d : Fin (L + 2)) → Fin (multiSliceDims k_x k k_z d),
      (∏ d : Fin (L + 2),
          multiTuckerFactors X_f Y_f Z_f d
            ((multiSliceEquiv m p n).symm (idx, r, c) d) (ω d)) * G ω) = _
  rw [hsum, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, multiTuckerMiddleBlock_apply, transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Transposed lateral-slice evaluation of a multilevel Tucker tensor:
`(multiLateralSlice (multiTuckerEval G X_f Y_f Z_f) idx)ᵀ =
Z_f * (multiTuckerMiddleBlock G Y_f idx)ᵀ * X_fᵀ`. -/
theorem transpose_multiLateralSlice_multiTuckerEval
    (G : ((d : Fin (L + 2)) → Fin (multiSliceDims k_x k k_z d)) → R)
    (X_f : Matrix (Fin m) (Fin k_x) R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (Z_f : Matrix (Fin n) (Fin k_z) R)
    (idx : (t : Fin L) → Fin (p t)) :
    (multiLateralSlice (multiTuckerEval G X_f Y_f Z_f) idx)ᵀ =
      Z_f * (multiTuckerMiddleBlock G Y_f idx)ᵀ * X_fᵀ := by
  rw [multiLateralSlice_multiTuckerEval, transpose_mul, transpose_mul, transpose_transpose,
    Matrix.mul_assoc]

/-- Mode-`(L + 2)` unfolding factorization of a multilevel Tucker tensor:
`multiModeLastUnfold (multiTuckerEval G X_f Y_f Z_f) =
Z_f * multiModeLastUnfold G * ((modeKronOp (fun t ↦ (Y_f t)ᵀ)) ⊗ₖ X_fᵀ)`. -/
theorem multiModeLastUnfold_multiTuckerEval
    (G : ((d : Fin (L + 2)) → Fin (multiSliceDims k_x k k_z d)) → R)
    (X_f : Matrix (Fin m) (Fin k_x) R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (Z_f : Matrix (Fin n) (Fin k_z) R) :
    multiModeLastUnfold (multiTuckerEval G X_f Y_f Z_f) =
      Z_f * multiModeLastUnfold G * ((modeKronOp (fun t ↦ (Y_f t)ᵀ)) ⊗ₖ X_fᵀ) := by
  ext c ⟨idx, r⟩
  rw [multiModeLastUnfold_apply, multiLateralSlice_multiTuckerEval, Matrix.mul_assoc Z_f]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, modeKronOp_apply,
    transpose_apply, multiModeLastUnfold_apply, multiTuckerMiddleBlock_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Block-structured two-sided matrix factorization of `multiTensorToMat E` applied to a multilevel
Tucker tensor:
`multiTensorToMat E (multiTuckerEval G X_f Y_f Z_f) =
(1 ⊗ₖ X_f) * patternKronSum (multiPattern E) (multiTuckerMiddleBlock G Y_f) * (1 ⊗ₖ Z_fᵀ)`. -/
theorem multiTensorToMat_multiTuckerEval_eq_mul
    (E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) R)
    (G : ((d : Fin (L + 2)) → Fin (multiSliceDims k_x k k_z d)) → R)
    (X_f : Matrix (Fin m) (Fin k_x) R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (Z_f : Matrix (Fin n) (Fin k_z) R) :
    multiTensorToMat E (multiTuckerEval G X_f Y_f Z_f) =
      ((1 : Matrix ((t : Fin L) → Fin (ℓ t)) ((t : Fin L) → Fin (ℓ t)) R) ⊗ₖ X_f) *
        patternKronSum (multiPattern E) (multiTuckerMiddleBlock G Y_f) *
        ((1 : Matrix ((t : Fin L) → Fin (q t)) ((t : Fin L) → Fin (q t)) R) ⊗ₖ Z_fᵀ) := by
  rw [one_kronecker_mul_patternKronSum_mul_one_kronecker, multiTensorToMat_def]
  exact congr_arg (patternKronSum (multiPattern E))
    (funext fun idx ↦ multiLateralSlice_multiTuckerEval G X_f Y_f Z_f idx)

private lemma modeKronOp_patternScalarSum
    (E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) R)
    (v : (t : Fin L) → Fin (p t) → R) :
    modeKronOp (fun t : Fin L ↦ patternScalarSum (E t) (v t)) =
      patternScalarSum (multiPattern E) (fun idx ↦ ∏ t : Fin L, v t (idx t)) := by
  ext i c
  simp only [modeKronOp_apply, patternScalarSum_apply, multiPattern_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ Finset.prod_mul_distrib

/-- Multilevel Kronecker-sum expansion of `multiTensorToMat E` applied to a multilevel Tucker
tensor: each summand is the Kronecker product of the `L` structured level matrices
`patternScalarSum (E t) (fun i ↦ Y_f t i (j t))` with the core-transformed block
`X_f * multiLateralSlice G j * Z_fᵀ`. -/
theorem multiTensorToMat_multiTuckerEval
    (E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) R)
    (G : ((d : Fin (L + 2)) → Fin (multiSliceDims k_x k k_z d)) → R)
    (X_f : Matrix (Fin m) (Fin k_x) R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (Z_f : Matrix (Fin n) (Fin k_z) R) :
    multiTensorToMat E (multiTuckerEval G X_f Y_f Z_f) =
      ∑ j : (t : Fin L) → Fin (k t),
        modeKronOp (fun t : Fin L ↦ patternScalarSum (E t) (fun i ↦ Y_f t i (j t))) ⊗ₖ
          (X_f * multiLateralSlice G j * Z_fᵀ) := by
  rw [multiTensorToMat_def]
  have hslice :
      multiLateralSlice (multiTuckerEval G X_f Y_f Z_f) =
        fun idx ↦ ∑ j : (t : Fin L) → Fin (k t),
          (∏ t : Fin L, Y_f t (idx t) (j t)) • (X_f * multiLateralSlice G j * Z_fᵀ) := by
    funext idx
    rw [multiLateralSlice_multiTuckerEval, multiTuckerMiddleBlock_def, Matrix.mul_sum,
      Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hslice]
  let V : Matrix ((t : Fin L) → Fin (p t)) ((t : Fin L) → Fin (k t)) R :=
    Matrix.of fun idx j ↦ ∏ t : Fin L, Y_f t (idx t) (j t)
  change patternKronSum (multiPattern E)
    (fun idx ↦ ∑ j : (t : Fin L) → Fin (k t), V idx j • (X_f * multiLateralSlice G j * Z_fᵀ)) = _
  rw [patternKronSum_sum_smul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [modeKronOp_patternScalarSum]; rfl

/-- Left-factor rank bound for a multilevel Tucker matrix approximation over any commutative
semiring satisfying `StrongRankCondition`: the rank is bounded by `(∏ t, ℓ t) * k_x`. -/
theorem rank_multiTensorToMat_multiTuckerEval_le_left [StrongRankCondition R]
    (E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) R)
    (G : ((d : Fin (L + 2)) → Fin (multiSliceDims k_x k k_z d)) → R)
    (X_f : Matrix (Fin m) (Fin k_x) R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (Z_f : Matrix (Fin n) (Fin k_z) R) :
    (multiTensorToMat E (multiTuckerEval G X_f Y_f Z_f)).rank ≤ (∏ t : Fin L, ℓ t) * k_x := by
  rw [multiTensorToMat_multiTuckerEval_eq_mul, Matrix.mul_assoc]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq ?_)
  simp [Fintype.card_prod, Fintype.card_pi]

/-- Right-factor rank bound for a multilevel Tucker matrix approximation over any commutative
semiring satisfying `StrongRankCondition`: the rank is bounded by `(∏ t, q t) * k_z`. -/
theorem rank_multiTensorToMat_multiTuckerEval_le_right [StrongRankCondition R]
    (E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) R)
    (G : ((d : Fin (L + 2)) → Fin (multiSliceDims k_x k k_z d)) → R)
    (X_f : Matrix (Fin m) (Fin k_x) R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R)
    (Z_f : Matrix (Fin n) (Fin k_z) R) :
    (multiTensorToMat E (multiTuckerEval G X_f Y_f Z_f)).rank ≤ (∏ t : Fin L, q t) * k_z := by
  rw [multiTensorToMat_multiTuckerEval_eq_mul]
  refine (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_le_card_height _).trans_eq ?_)
  simp [Fintype.card_prod, Fintype.card_pi]

end TuckerAlgebra

end MultilevelTucker

end Papers.arxiv_2105_01170
