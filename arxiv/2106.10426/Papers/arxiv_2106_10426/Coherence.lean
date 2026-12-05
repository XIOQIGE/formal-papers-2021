module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yandong Shi, Hayoung Choi, Yuanming Shi,
   Yong Zhou, "Algorithm Unrolling for Massive Access via Deep Neural Network with Theoretical
   Guarantee", arXiv:2106.10426 (v1), https://arxiv.org/abs/2106.10426. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.SymmVec
public import PaperLib.Optimization.Sparse.GeneralizedMutualCoherence
public import Papers.arxiv_2106_10426.Model

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Mutual Coherence, Generalized Mutual Coherence, and Good Weight Matrices

Bridges Section IV-A of Shi, Choi, Shi, and Zhou (`arXiv:2106.10426v1`) to the canonical
`PaperLib.Optimization.Sparse.GeneralizedMutualCoherence`,
`PaperLib.Analysis.Matrix.MetricProjection`, and `PaperLib.Analysis.Matrix.SymmVec` APIs
(`Matrix.unitColNormSet`, `Matrix.entryMaxNorm`, `Matrix.offDiagMax`,
`Matrix.IsUnitDiagQuasiInverse`, `Matrix.generalizedMutualCoherence`,
`Matrix.optimalCoherenceWeights`), formalizes optimal good weight sets `\mathcal{W}(\tilde{S})`
(Chen et al. 2018 Lemma 1), the ALISTA-GS PGD weight-selection objective, and concrete non-vacuity
dictionaries.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10426.mem_unitColNormSet_iff_norm_colEuclidean`,
  `Papers.arxiv_2106_10426.one_mem_unitColNormSet`,
  `Papers.arxiv_2106_10426.realify_mem_unitColNormSet`.
- `Papers.arxiv_2106_10426.transpose_mul_apply_eq_inner_colEuclidean`,
  `Papers.arxiv_2106_10426.isUnitDiagQuasiInverse_transpose_iff`,
  `Papers.arxiv_2106_10426.offDiagMax_transpose_mul_self_eq_mutualCoherence`.
- `Papers.arxiv_2106_10426.frobenius_norm_le_card_mul_entryMaxNorm`,
  `Papers.arxiv_2106_10426.colNorm_le_card_mul_entryMaxNorm`.
- `Papers.arxiv_2106_10426.goodWeightSet`,
  `Papers.arxiv_2106_10426.nonempty_goodWeightSet`,
  `Papers.arxiv_2106_10426.nonempty_goodWeightSet_of_mem_unitColNormSet`.
- `Papers.arxiv_2106_10426.pgdObj`, `Papers.arxiv_2106_10426.pgdObj_eq_card_add_offDiag`,
  `Papers.arxiv_2106_10426.card_le_pgdObj`.
- `Papers.arxiv_2106_10426.one_mem_goodWeightSet`,
  `Papers.arxiv_2106_10426.overcompleteNormalizedDict`,
  `Papers.arxiv_2106_10426.exists_overcomplete_normalized_goodWeightSet`,
  `Papers.arxiv_2106_10426.exists_realify_normalized_goodWeightSet`.

## Source correspondence

Corresponds to `LISTA.tex` (`arXiv:2106.10426v1`):
- Section III-A-3, Eq. (14) (lines 566–569): `pgdObj`, `pgdObj_eq_card_add_offDiag`.
- Section IV-A, Definition 1 (lines 694–706): `Matrix.unitColNormSet`, `Matrix.mutualCoherence`,
  `Matrix.generalizedMutualCoherence`, `isUnitDiagQuasiInverse_transpose_iff`.
- Section IV-A, Eq. (22) / Lemma 1 of Chen et al. (2018) (lines 708–715):
  `Matrix.entryMaxNorm`, `goodWeightSet`, `nonempty_goodWeightSet`.

## Formalization notes

None in this module. (`nonempty_goodWeightSet` is proved for arbitrary dictionaries with nonzero
columns, strictly generalizing the unit-column assumption of Definition 1.)
-/

public section

namespace Papers.arxiv_2106_10426

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

section SupHelpers

private lemma bddAbove_insert_zero_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    BddAbove (insert (0 : ℝ) {c : ℝ | ∃ i ∈ s, c = f i}) := by
  refine ((s.finite_toSet.image f).insert 0).bddAbove.mono ?_
  rintro c (rfl | ⟨i, hi, rfl⟩)
  · exact Set.mem_insert 0 _
  · exact Set.mem_insert_of_mem 0 ⟨i, hi, rfl⟩

private lemma continuous_sSup_insert_zero {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ sSup (insert (0 : ℝ) {c : ℝ | ∃ i ∈ s, c = f i x})) := by
  classical
  set t : Finset (Option ι) := insert none (s.image some)
  have ht : t.Nonempty := Finset.insert_nonempty _ _
  have hnone : (none : Option ι) ∈ t := Finset.mem_insert_self _ _
  have heq : (fun x ↦ sSup (insert (0 : ℝ) {c : ℝ | ∃ i ∈ s, c = f i x})) =
      fun x ↦ t.sup' ht (fun o ↦ Option.elim o (0 : ℝ) (fun i ↦ f i x)) := by
    ext x
    refine le_antisymm (csSup_le (Set.insert_nonempty 0 _) ?_) (Finset.sup'_le ht _ ?_)
    · rintro c (rfl | ⟨i, hi, rfl⟩)
      · exact Finset.le_sup' (fun o ↦ Option.elim o (0 : ℝ) (f · x)) hnone
      · exact Finset.le_sup' (fun o ↦ Option.elim o (0 : ℝ) (f · x))
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hi))
    · rintro (_ | i) ho
      · exact le_csSup (bddAbove_insert_zero_finset s (f · x)) (Set.mem_insert 0 _)
      · have hi : i ∈ s := by simpa [t] using ho
        exact le_csSup (bddAbove_insert_zero_finset s (f · x))
          (Set.mem_insert_of_mem 0 ⟨i, hi, rfl⟩)
  rw [heq]
  refine Continuous.finset_sup'_apply ht ?_
  rintro (_ | i) ho
  · exact continuous_const
  · exact hf i (by simpa [t] using ho)

private lemma continuous_inner_col_apply {p q : Type*} [Fintype p] (i : q)
    (v : EuclideanSpace ℝ p) :
    Continuous (fun W : Matrix p q ℝ ↦ ⟪Matrix.colEuclidean W i, v⟫_ℝ) := by
  have hsum : (fun W : Matrix p q ℝ ↦ ⟪Matrix.colEuclidean W i, v⟫_ℝ) =
      fun W ↦ ∑ r : p, v r * W r i := by
    ext W
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [RCLike.inner_apply, conj_trivial]
  rw [hsum]
  exact continuous_finsetSum _ fun r _ ↦
    continuous_const.mul ((continuous_apply i).comp (continuous_apply r))

end SupHelpers

section UnitColNormBridges

/-- Characterization of `Matrix.unitColNormSet` in terms of `Matrix.colEuclidean`. -/
theorem mem_unitColNormSet_iff_norm_colEuclidean {p q : Type*} [Fintype p] {S : Matrix p q ℝ} :
    S ∈ Matrix.unitColNormSet p q ↔ ∀ j : q, ‖Matrix.colEuclidean S j‖ = 1 := by
  rw [Matrix.mem_unitColNormSet_iff_norm_col]
  refine forall_congr' fun j ↦ ?_
  have hcol : (WithLp.toLp 2 (S.col j) : EuclideanSpace ℝ p) = Matrix.colEuclidean S j := by
    ext i; simp [Matrix.colEuclidean_apply, Matrix.col_apply]
  rw [hcol]

/-- Every column of a matrix in `Matrix.unitColNormSet p q` has Euclidean norm `1`. -/
lemma norm_colEuclidean_of_mem_unitColNormSet {p q : Type*} [Fintype p] {S : Matrix p q ℝ}
    (hS : S ∈ Matrix.unitColNormSet p q) (j : q) : ‖Matrix.colEuclidean S j‖ = 1 :=
  mem_unitColNormSet_iff_norm_colEuclidean.mp hS j

/-- Every column of a matrix in `Matrix.unitColNormSet p q` is nonzero. -/
lemma colEuclidean_ne_zero_of_mem_unitColNormSet {p q : Type*} [Fintype p] {S : Matrix p q ℝ}
    (hS : S ∈ Matrix.unitColNormSet p q) (j : q) : Matrix.colEuclidean S j ≠ 0 := by
  intro h0
  have h1 := norm_colEuclidean_of_mem_unitColNormSet hS j
  rw [h0, norm_zero] at h1
  norm_num at h1

/-- The identity matrix belongs to `Matrix.unitColNormSet`. -/
theorem one_mem_unitColNormSet {p : Type*} [Fintype p] [DecidableEq p] :
    (1 : Matrix p p ℝ) ∈ Matrix.unitColNormSet p p := by
  rw [Matrix.mem_unitColNormSet_iff]
  intro j
  simp [Matrix.one_apply]

/-- The realified dictionary `S.realify` belongs to `Matrix.unitColNormSet` if and only if each
column of the complex dictionary `S` has squared Euclidean norm `1`. -/
theorem realify_mem_unitColNormSet_iff {l m : Type*} [Fintype l] (S : Matrix l m ℂ) :
    S.realify ∈ Matrix.unitColNormSet (l ⊕ l) (m ⊕ m) ↔ ∀ j : m, ∑ i : l, ‖S i j‖ ^ 2 = 1 := by
  rw [Matrix.mem_unitColNormSet_iff]
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · have hj := h (Sum.inl j)
    rwa [col_sq_sum_realify_inl] at hj
  · rcases j with j | j
    · rw [col_sq_sum_realify_inl]; exact h j
    · rw [col_sq_sum_realify_inr]; exact h j

/-- If every column of a complex dictionary `S` has Euclidean norm `1`, then its realified
counterpart `S.realify` belongs to `Matrix.unitColNormSet`. -/
theorem realify_mem_unitColNormSet {l m : Type*} [Fintype l] {S : Matrix l m ℂ}
    (hS : ∀ j : m, ‖WithLp.toLp 2 (S.col j)‖ = 1) :
    S.realify ∈ Matrix.unitColNormSet (l ⊕ l) (m ⊕ m) := by
  rw [realify_mem_unitColNormSet_iff]
  intro j
  have hj := congrArg (fun x : ℝ ↦ x ^ 2) (hS j)
  rw [EuclideanSpace.norm_sq_eq, one_pow] at hj
  simpa [Matrix.col_apply] using hj

end UnitColNormBridges

section CoherenceBridges

variable {p q : Type*} [Fintype p]

/-- Entry `(i, j)` of `Wᵀ * S` equals the inner product of column `i` of `W` and column `j` of
`S`. -/
theorem transpose_mul_apply_eq_inner_colEuclidean (W S : Matrix p q ℝ) (i j : q) :
    (Wᵀ * S) i j = ⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ := by
  rw [Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply]
  exact mul_comm _ _

/-- `S.IsUnitDiagQuasiInverse Wᵀ` in terms of column inner products
`⟪W[:,i], S[:,i]⟫ = 1`. -/
theorem isUnitDiagQuasiInverse_transpose_iff (W S : Matrix p q ℝ) :
    S.IsUnitDiagQuasiInverse Wᵀ ↔
      ∀ i : q, ⟪Matrix.colEuclidean W i, Matrix.colEuclidean S i⟫_ℝ = 1 := by
  simp_rw [Matrix.isUnitDiagQuasiInverse_iff, transpose_mul_apply_eq_inner_colEuclidean]

/-- `S.IsUnitDiagQuasiInverse Wᵀ` expressed via entrywise column inner products. -/
theorem isUnitDiagQuasiInverse_transpose_iff_sum_mul (W S : Matrix p q ℝ) :
    S.IsUnitDiagQuasiInverse Wᵀ ↔ ∀ i : q, ∑ r : p, W r i * S r i = 1 := by
  rw [Matrix.isUnitDiagQuasiInverse_iff]
  refine forall_congr' fun i ↦ ?_
  simp [Matrix.mul_apply]

/-- Every matrix with nonzero columns admits a unit-diagonal quasi-inverse `Wᵀ`. -/
theorem exists_isUnitDiagQuasiInverse_of_ne_zero {S : Matrix p q ℝ}
    (hnz : ∀ j : q, Matrix.colEuclidean S j ≠ 0) :
    ∃ W : Matrix p q ℝ, S.IsUnitDiagQuasiInverse Wᵀ := by
  refine ⟨Matrix.of fun r i ↦ (‖Matrix.colEuclidean S i‖ ^ 2)⁻¹ * S r i, ?_⟩
  rw [isUnitDiagQuasiInverse_transpose_iff]
  intro i
  have hcol : Matrix.colEuclidean
      (Matrix.of fun r j ↦ (‖Matrix.colEuclidean S j‖ ^ 2)⁻¹ * S r j) i =
      (‖Matrix.colEuclidean S i‖ ^ 2)⁻¹ • Matrix.colEuclidean S i := by
    ext r; simp [Matrix.colEuclidean_apply]
  rw [hcol, inner_smul_left, real_inner_self_eq_norm_sq]
  simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr (hnz i))]

/-- For column-normalized dictionaries, `(Sᵀ * S).offDiagMax` agrees identically with the
canonical `Matrix.mutualCoherence S`. -/
theorem offDiagMax_transpose_mul_self_eq_mutualCoherence {S : Matrix p q ℝ}
    (hS : S ∈ Matrix.unitColNormSet p q) :
    (Sᵀ * S).offDiagMax = S.mutualCoherence := by
  rw [Matrix.offDiagMax_def, Matrix.mutualCoherence_def]
  congr 1; ext c
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨i, j, hij, rfl⟩)
    exacts [Or.inl rfl, Or.inr ⟨i, j, hij, by
      rw [transpose_mul_apply_eq_inner_colEuclidean, norm_colEuclidean_of_mem_unitColNormSet hS i,
        norm_colEuclidean_of_mem_unitColNormSet hS j, mul_one, div_one]⟩]
  · rintro (rfl | ⟨i, j, hij, rfl⟩)
    exacts [Or.inl rfl, Or.inr ⟨i, j, hij, by
      rw [transpose_mul_apply_eq_inner_colEuclidean, norm_colEuclidean_of_mem_unitColNormSet hS i,
        norm_colEuclidean_of_mem_unitColNormSet hS j, mul_one, div_one]⟩]

/-- For column-normalized dictionaries, `(Sᵀ * S).offDiagMax ≤ 1`. -/
theorem offDiagMax_transpose_mul_self_le_one {S : Matrix p q ℝ}
    (hS : S ∈ Matrix.unitColNormSet p q) :
    (Sᵀ * S).offDiagMax ≤ 1 := by
  rw [offDiagMax_transpose_mul_self_eq_mutualCoherence hS]
  exact Matrix.mutualCoherence_le_one S

/-- For column-normalized dictionaries, `S.generalizedMutualCoherence ≤ 1`. -/
theorem generalizedMutualCoherence_le_one [Finite q] {S : Matrix p q ℝ}
    (hS : S ∈ Matrix.unitColNormSet p q) :
    S.generalizedMutualCoherence ≤ 1 :=
  (Matrix.generalizedMutualCoherence_le_mutualCoherence
    (mem_unitColNormSet_iff_norm_colEuclidean.mp hS)).trans (Matrix.mutualCoherence_le_one S)

/-- The identity matrix has zero generalized mutual coherence. -/
theorem generalizedMutualCoherence_one [DecidableEq p] :
    (1 : Matrix p p ℝ).generalizedMutualCoherence = 0 :=
  le_antisymm
    ((Matrix.generalizedMutualCoherence_le_mutualCoherence
      (mem_unitColNormSet_iff_norm_colEuclidean.mp one_mem_unitColNormSet)).trans_eq
      Matrix.mutualCoherence_one)
    (Matrix.generalizedMutualCoherence_nonneg _)

end CoherenceBridges

section EntryMaxNormAndGoodWeights

/-- The identity matrix on a nonempty finite index type has entry max norm `1`. -/
theorem entryMaxNorm_one {p : Type*} [Finite p] [DecidableEq p] [Nonempty p] :
    (1 : Matrix p p ℝ).entryMaxNorm = 1 := by
  refine le_antisymm ((Matrix.entryMaxNorm_le_iff _).mpr ⟨zero_le_one, fun i j ↦ ?_⟩) ?_
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · obtain ⟨i₀⟩ := ‹Nonempty p›
    simpa using Matrix.abs_entry_le_entryMaxNorm (1 : Matrix p p ℝ) i₀ i₀

/-- Frobenius norm bound in terms of `Matrix.entryMaxNorm`:
`‖W‖ ≤ √(|p| * |q|) * W.entryMaxNorm`. -/
theorem frobenius_norm_le_card_mul_entryMaxNorm {p q : Type*} [Fintype p] [Fintype q]
    (W : Matrix p q ℝ) :
    ‖W‖ ≤ Real.sqrt (Fintype.card p * Fintype.card q) * W.entryMaxNorm := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Matrix.entryMaxNorm_nonneg W))
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    mul_pow, Real.sq_sqrt (by positivity)]
  calc
    ∑ i : p, ∑ j : q, ‖W i j‖ ^ (2 : ℝ)
        ≤ ∑ _i : p, ∑ _j : q, W.entryMaxNorm ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs, Real.rpow_two]
      exact (sq_le_sq₀ (abs_nonneg _) (Matrix.entryMaxNorm_nonneg W)).mpr
        (Matrix.abs_entry_le_entryMaxNorm W i j)
    _ = (Fintype.card p : ℝ) * (Fintype.card q : ℝ) * W.entryMaxNorm ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Each column Euclidean norm of `W` is bounded by `√|p| * W.entryMaxNorm`. -/
theorem colNorm_le_card_mul_entryMaxNorm {p q : Type*} [Fintype p] [Finite q]
    (W : Matrix p q ℝ) (j : q) :
    ‖Matrix.colEuclidean W j‖ ≤ Real.sqrt (Fintype.card p) * W.entryMaxNorm := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Matrix.entryMaxNorm_nonneg W))
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    ∑ i : p, (Matrix.colEuclidean W j i) ^ 2
        ≤ ∑ _i : p, W.entryMaxNorm ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Matrix.colEuclidean_apply, ← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (Matrix.entryMaxNorm_nonneg W)).mpr
        (Matrix.abs_entry_le_entryMaxNorm W i j)
    _ = (Fintype.card p : ℝ) * W.entryMaxNorm ^ 2 := by simp [nsmul_eq_mul]

section GoodWeights

variable {p q : Type*} [Fintype p] [Finite q]

/-- Set of good weight matrices `\mathcal{W}(S)` (Eq. (22)): matrices `W` whose transpose
`Wᵀ` belongs to `S.optimalCoherenceWeights` with minimum `Matrix.entryMaxNorm`. -/
def goodWeightSet (S : Matrix p q ℝ) : Set (Matrix p q ℝ) :=
  {W | Wᵀ ∈ S.optimalCoherenceWeights ∧
    ∀ W' : Matrix p q ℝ, W'ᵀ ∈ S.optimalCoherenceWeights → W.entryMaxNorm ≤ W'.entryMaxNorm}

/-- Definitional formula for `goodWeightSet`. -/
lemma goodWeightSet_def (S : Matrix p q ℝ) :
    goodWeightSet S =
      {W | Wᵀ ∈ S.optimalCoherenceWeights ∧
        ∀ W' : Matrix p q ℝ, W'ᵀ ∈ S.optimalCoherenceWeights →
          W.entryMaxNorm ≤ W'.entryMaxNorm} := by
  rfl

/-- Membership characterization for `goodWeightSet`. -/
lemma mem_goodWeightSet_iff (W S : Matrix p q ℝ) :
    W ∈ goodWeightSet S ↔
      Wᵀ ∈ S.optimalCoherenceWeights ∧
        ∀ W' : Matrix p q ℝ, W'ᵀ ∈ S.optimalCoherenceWeights →
          W.entryMaxNorm ≤ W'.entryMaxNorm := by
  rfl

/-- Every good weight matrix satisfies `S.IsUnitDiagQuasiInverse Wᵀ`. -/
lemma isUnitDiagQuasiInverse_of_mem_goodWeightSet {W S : Matrix p q ℝ}
    (hW : W ∈ goodWeightSet S) : S.IsUnitDiagQuasiInverse Wᵀ :=
  hW.1.1

/-- Every good weight matrix attains `(Wᵀ * S).offDiagMax = S.generalizedMutualCoherence`. -/
lemma offDiagMax_eq_of_mem_goodWeightSet {W S : Matrix p q ℝ}
    (hW : W ∈ goodWeightSet S) :
    (Wᵀ * S).offDiagMax = S.generalizedMutualCoherence :=
  hW.1.2

/-- Off-diagonal column inner products of a good weight matrix against `S` are bounded by
`S.generalizedMutualCoherence`. -/
theorem abs_inner_colEuclidean_le_of_mem_goodWeightSet {W S : Matrix p q ℝ}
    (hW : W ∈ goodWeightSet S) {i j : q} (hij : i ≠ j) :
    |⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ| ≤ S.generalizedMutualCoherence := by
  rw [← transpose_mul_apply_eq_inner_colEuclidean, ← offDiagMax_eq_of_mem_goodWeightSet hW]
  exact Matrix.abs_apply_le_offDiagMax (Wᵀ * S) hij

/-- Every diagonal entry of `Wᵀ * S` equals `1` when `W ∈ goodWeightSet S`. -/
theorem diag_transpose_mul_of_mem_goodWeightSet {W S : Matrix p q ℝ}
    (hW : W ∈ goodWeightSet S) (i : q) : (Wᵀ * S) i i = 1 :=
  isUnitDiagQuasiInverse_of_mem_goodWeightSet hW i

/-- Every diagonal entry of `1 - Wᵀ * S` equals `0` when `W ∈ goodWeightSet S`. -/
theorem sub_transpose_mul_diag_zero [DecidableEq q] {W S : Matrix p q ℝ}
    (hW : W ∈ goodWeightSet S) (i : q) : (1 - Wᵀ * S : Matrix q q ℝ) i i = 0 := by
  simp [Matrix.sub_apply, Matrix.one_apply_eq, diag_transpose_mul_of_mem_goodWeightSet hW i]

/-- Every off-diagonal entry of `1 - Wᵀ * S` is bounded in magnitude by
`S.generalizedMutualCoherence` when `W ∈ goodWeightSet S`. -/
theorem abs_sub_transpose_mul_of_mem_goodWeightSet [DecidableEq q]
    {W S : Matrix p q ℝ} (hW : W ∈ goodWeightSet S) {i j : q} (hij : i ≠ j) :
    |(1 - Wᵀ * S : Matrix q q ℝ) i j| ≤ S.generalizedMutualCoherence := by
  simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub, abs_neg,
    transpose_mul_apply_eq_inner_colEuclidean]
  exact abs_inner_colEuclidean_le_of_mem_goodWeightSet hW hij

end GoodWeights

end EntryMaxNormAndGoodWeights

section NonemptyGoodWeightSet

private lemma continuous_offDiagMax_transpose_mul {p q : Type*} [Fintype p] [Finite q]
    (S : Matrix p q ℝ) :
    Continuous (fun W : Matrix p q ℝ ↦ (Wᵀ * S).offDiagMax) := by
  classical
  let _ := Fintype.ofFinite q
  let s := Finset.univ.filter fun x : q × q ↦ x.1 ≠ x.2
  have heq : (fun W : Matrix p q ℝ ↦ (Wᵀ * S).offDiagMax) =
      fun W ↦ sSup (insert (0 : ℝ) {c : ℝ | ∃ x ∈ s,
        c = |⟪Matrix.colEuclidean W x.1, Matrix.colEuclidean S x.2⟫_ℝ|}) := by
    ext W
    rw [Matrix.offDiagMax_def]
    congr 1; ext c
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, s, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.exists, transpose_mul_apply_eq_inner_colEuclidean]
  rw [heq]
  exact continuous_sSup_insert_zero s _ fun x _ ↦ (continuous_inner_col_apply x.1 _).abs

private lemma nonempty_goodWeightSet_of_optimal {p q : Type*} [Fintype p] [Finite q]
    {S : Matrix p q ℝ} (hopt : S.optimalCoherenceWeights.Nonempty) :
    (goodWeightSet S).Nonempty := by
  classical
  let _ := Fintype.ofFinite q
  obtain ⟨V₀, hV₀⟩ := hopt
  let W_star : Matrix p q ℝ := V₀ᵀ
  have hW_star : W_starᵀ ∈ S.optimalCoherenceWeights := by simpa [W_star] using hV₀
  let K : Set (Matrix p q ℝ) :=
    {W | Wᵀ ∈ S.optimalCoherenceWeights ∧ W.entryMaxNorm ≤ W_star.entryMaxNorm}
  have hK_ne : K.Nonempty := ⟨W_star, hW_star, le_rfl⟩
  have hK_closed : IsClosed K := by
    have hAdm_closed : IsClosed {W : Matrix p q ℝ | S.IsUnitDiagQuasiInverse Wᵀ} := by
      rw [show {W : Matrix p q ℝ | S.IsUnitDiagQuasiInverse Wᵀ} = ⋂ i : q, {W : Matrix p q ℝ |
          ⟪Matrix.colEuclidean W i, Matrix.colEuclidean S i⟫_ℝ = 1} by
        ext W
        simpa [Set.mem_iInter, Set.mem_ofPred_eq] using isUnitDiagQuasiInverse_transpose_iff W S]
      exact isClosed_iInter fun i ↦ isClosed_eq (continuous_inner_col_apply i _) continuous_const
    have hOpt_eq : {W : Matrix p q ℝ | Wᵀ ∈ S.optimalCoherenceWeights} =
        {W | S.IsUnitDiagQuasiInverse Wᵀ} ∩
          {W | (Wᵀ * S).offDiagMax = S.generalizedMutualCoherence} := by
      ext W; simp [Matrix.mem_optimalCoherenceWeights_iff]
    change IsClosed ({W : Matrix p q ℝ | Wᵀ ∈ S.optimalCoherenceWeights} ∩
      {W | W.entryMaxNorm ≤ W_star.entryMaxNorm})
    rw [hOpt_eq]
    exact (hAdm_closed.inter (isClosed_eq (continuous_offDiagMax_transpose_mul S)
      continuous_const)).inter (isClosed_le Matrix.continuous_entryMaxNorm continuous_const)
  have _ : FiniteDimensional ℝ (Matrix p q ℝ) := inferInstance
  have _ : ProperSpace (Matrix p q ℝ) := inferInstance
  have hK_sub : K ⊆ Metric.closedBall (0 : Matrix p q ℝ)
      (Real.sqrt (Fintype.card p * Fintype.card q) * W_star.entryMaxNorm) := fun W hW ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (frobenius_norm_le_card_mul_entryMaxNorm W).trans
      (mul_le_mul_of_nonneg_left hW.2 (Real.sqrt_nonneg _))
  obtain ⟨W_opt, hW_opt_mem, hW_opt_min⟩ := ((isCompact_closedBall _ _).of_isClosed_subset
    hK_closed hK_sub).exists_isMinOn hK_ne Matrix.continuous_entryMaxNorm.continuousOn
  refine ⟨W_opt, hW_opt_mem.1, fun W' hW' ↦ ?_⟩
  by_cases hle : W'.entryMaxNorm ≤ W_star.entryMaxNorm
  · exact hW_opt_min ⟨hW', hle⟩
  · exact hW_opt_mem.2.trans (not_le.mp hle).le

private lemma continuous_offDiagMax_mat {q : Type*} [Finite q] :
    Continuous (Matrix.offDiagMax : Matrix q q ℝ → ℝ) := by
  classical
  let _ := Fintype.ofFinite q
  let s := Finset.univ.filter fun x : q × q ↦ x.1 ≠ x.2
  have heq : (Matrix.offDiagMax : Matrix q q ℝ → ℝ) =
      fun M ↦ sSup (insert (0 : ℝ) {c : ℝ | ∃ x ∈ s, c = |M x.1 x.2|}) := by
    ext M
    rw [Matrix.offDiagMax_def]
    congr 1; ext c
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, s, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.exists]
  rw [heq]
  exact continuous_sSup_insert_zero s _ fun x _ ↦
    ((continuous_apply x.2).comp (continuous_apply x.1)).abs

/-- Generalization of `Matrix.nonempty_optimalCoherenceWeights` to any matrix `S` with nonzero
columns (not necessarily unit norm). -/
theorem nonempty_optimalCoherenceWeights_of_ne_zero {p q : Type*} [Fintype p] [Finite q]
    {S : Matrix p q ℝ} (hnz : ∀ j : q, Matrix.colEuclidean S j ≠ 0) :
    S.optimalCoherenceWeights.Nonempty := by
  classical
  let _ := Fintype.ofFinite q
  let colSpan : Submodule ℝ (EuclideanSpace ℝ p) :=
    Submodule.span ℝ (Set.range (Matrix.colEuclidean S))
  let rowSub : Submodule ℝ (Matrix q p ℝ) :=
    { carrier := {V | ∀ i : q, WithLp.toLp 2 (V i) ∈ colSpan}
      zero_mem' := fun i ↦ by
        have h0 : WithLp.toLp 2 ((0 : Matrix q p ℝ) i) = 0 := by ext r; rfl
        rw [h0]; exact colSpan.zero_mem
      add_mem' := fun {V₁ V₂} h₁ h₂ i ↦ by
        have ha : WithLp.toLp 2 ((V₁ + V₂) i) = WithLp.toLp 2 (V₁ i) + WithLp.toLp 2 (V₂ i) := by
          ext r; rfl
        rw [ha]; exact colSpan.add_mem (h₁ i) (h₂ i)
      smul_mem' := fun c {V} hV i ↦ by
        have hs : WithLp.toLp 2 ((c • V) i) = c • WithLp.toLp 2 (V i) := by ext r; rfl
        rw [hs]; exact colSpan.smul_mem c (hV i) }
  let proj : Matrix q p ℝ → rowSub := fun V ↦
    ⟨Matrix.of fun i r ↦ colSpan.starProjection (WithLp.toLp 2 (V i)) r, fun i ↦ by
      have h : WithLp.toLp 2 ((Matrix.of fun k r ↦ colSpan.starProjection
          (WithLp.toLp 2 (V k)) r) i) = colSpan.starProjection (WithLp.toLp 2 (V i)) := by
        ext r; rfl
      rw [h]; exact Submodule.starProjection_apply_mem _ _⟩
  have hproj_mul (V : Matrix q p ℝ) : (proj V).1 * S = V * S := by
    ext i j
    have hrow : WithLp.toLp 2 ((proj V).1 i) = colSpan.starProjection (WithLp.toLp 2 (V i)) := by
      ext r; rfl
    have hinner := Submodule.inner_starProjection_left_eq_right colSpan
      (WithLp.toLp 2 (V i)) (Matrix.colEuclidean S j)
    have hj_mem : Matrix.colEuclidean S j ∈ colSpan :=
      Submodule.subset_span (Set.mem_range_self j)
    rw [← hrow, Submodule.starProjection_eq_self_iff.mpr hj_mem] at hinner
    simpa [Matrix.mul_apply, PiLp.inner_apply, Matrix.colEuclidean_apply, mul_comm] using hinner
  let Φ : rowSub →ₗ[ℝ] Matrix q q ℝ :=
    { toFun := fun V ↦ V.1 * S
      map_add' := fun V₁ V₂ ↦ Matrix.add_mul V₁.1 V₂.1 S
      map_smul' := fun c V ↦ Matrix.smul_mul c V.1 S }
  obtain ⟨W₀, hW₀⟩ := exists_isUnitDiagQuasiInverse_of_ne_zero hnz
  let μ₀ : ℝ := (W₀ᵀ * S).offDiagMax
  let C : ℝ := max 1 μ₀
  let box : Set (q → q → ℝ) := Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-C) C
  let K : Set (q → q → ℝ) := Set.range Φ ∩ {M | (∀ i : q, M i i = 1) ∧ ∀ i j, i ≠ j → |M i j| ≤ μ₀}
  have hclosed_range : IsClosed (Set.range Φ) := (LinearMap.range Φ).isClosed_of_finiteDimensional
  have hclosed_cond : IsClosed {M : q → q → ℝ | (∀ i, M i i = 1) ∧ ∀ i j, i ≠ j → |M i j| ≤ μ₀} :=
    by
    have hd : IsClosed (⋂ i : q, {M : q → q → ℝ | M i i = 1}) :=
      isClosed_iInter fun i ↦ isClosed_eq ((continuous_apply i).comp (continuous_apply i))
        continuous_const
    have ho : IsClosed (⋂ (i : q) (j : q) (_ : i ≠ j), {M : q → q → ℝ | |M i j| ≤ μ₀}) :=
      isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le ((continuous_apply j).comp (continuous_apply i)).abs continuous_const
    convert hd.inter ho using 1; ext M; simp
  have hsub_box : K ⊆ box := fun M hM i _ j _ ↦ by
    rw [Set.mem_Icc, ← abs_le]
    rcases eq_or_ne i j with rfl | hij
    · rw [hM.2.1 i, abs_one]; exact le_max_left 1 _
    · exact (hM.2.2 i j hij).trans (le_max_right 1 _)
  have hcompact : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      (hclosed_range.inter hclosed_cond) hsub_box
  have hM₀ : Φ (proj W₀ᵀ) ∈ K := by
    have hm : Φ (proj W₀ᵀ) = W₀ᵀ * S := hproj_mul W₀ᵀ
    refine ⟨⟨proj W₀ᵀ, rfl⟩, fun i ↦ hm ▸ hW₀ i, fun i j hij ↦ ?_⟩
    rw [hm]; exact Matrix.abs_apply_le_offDiagMax (W₀ᵀ * S) hij
  obtain ⟨Mstar, hMstarK, hMstar_min⟩ :=
    hcompact.exists_isMinOn ⟨Φ (proj W₀ᵀ), hM₀⟩ continuous_offDiagMax_mat.continuousOn
  rcases hMstarK with ⟨⟨Vstar, rfl⟩, hdiag_star, hoff_star⟩
  refine ⟨Vstar.1, hdiag_star, le_antisymm ?_
    (Matrix.generalizedMutualCoherence_le_offDiagMax hdiag_star)⟩
  refine le_csInf ⟨μ₀, ⟨W₀ᵀ, hW₀, rfl⟩⟩ ?_
  rintro c ⟨V, hV, rfl⟩
  by_cases hle : (V * S).offDiagMax ≤ μ₀
  · have hmul' : Φ (proj V) = V * S := hproj_mul V
    have hVK : Φ (proj V) ∈ K := ⟨⟨proj V, rfl⟩, fun i ↦ hmul' ▸ hV i, fun i j hij ↦ by
      rw [hmul']; exact (Matrix.abs_apply_le_offDiagMax (V * S) hij).trans hle⟩
    have hmin : (Φ Vstar).offDiagMax ≤ (Φ (proj V)).offDiagMax := hMstar_min hVK
    dsimp only [Φ] at hmin
    rwa [hmul'] at hmin
  · push Not at hle
    exact ((Matrix.offDiagMax_le_iff _ (Matrix.offDiagMax_nonneg (W₀ᵀ * S))).mpr hoff_star).trans
      hle.le

/-- Existence of good weight matrices (`LISTA.tex` lines 708–715): for every dictionary `S` with
nonzero columns, `goodWeightSet S` is nonempty. -/
theorem nonempty_goodWeightSet {p q : Type*} [Fintype p] [Finite q] {S : Matrix p q ℝ}
    (hnz : ∀ j : q, Matrix.colEuclidean S j ≠ 0) :
    (goodWeightSet S).Nonempty :=
  nonempty_goodWeightSet_of_optimal (nonempty_optimalCoherenceWeights_of_ne_zero hnz)

/-- Corollary of `Matrix.nonempty_optimalCoherenceWeights` for dictionaries in
`Matrix.unitColNormSet p q`. -/
theorem nonempty_goodWeightSet_of_mem_unitColNormSet {p q : Type*} [Fintype p] [Finite q]
    {S : Matrix p q ℝ} (hS : S ∈ Matrix.unitColNormSet p q) :
    (goodWeightSet S).Nonempty :=
  nonempty_goodWeightSet_of_optimal
    (Matrix.nonempty_optimalCoherenceWeights (mem_unitColNormSet_iff_norm_colEuclidean.mp hS))

end NonemptyGoodWeightSet

section PgdObjective

/-- Projected gradient descent (PGD) weight-selection objective `‖Wᵀ * S‖^2` (`LISTA.tex`
Eq. (14)). -/
noncomputable def pgdObj {p q : Type*} [Fintype p] [Fintype q] (W S : Matrix p q ℝ) : ℝ :=
  ‖Wᵀ * S‖ ^ 2

/-- Definitional formula for `pgdObj`. -/
lemma pgdObj_def {p q : Type*} [Fintype p] [Fintype q] (W S : Matrix p q ℝ) :
    pgdObj W S = ‖Wᵀ * S‖ ^ 2 := by rfl

/-- `pgdObj` is always nonnegative. -/
lemma pgdObj_nonneg {p q : Type*} [Fintype p] [Fintype q] (W S : Matrix p q ℝ) :
    0 ≤ pgdObj W S :=
  sq_nonneg _

/-- Decomposition of the PGD objective for any unit-diagonal weight matrix `W`:
`\Vert Wᵀ S \Vert_F^2 = |q| + \sum_i \sum_{j \ne i} \langle W[:,i], S[:,j] \rangle^2`. -/
theorem pgdObj_eq_card_add_offDiag {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    {W S : Matrix p q ℝ} (hW : S.IsUnitDiagQuasiInverse Wᵀ) :
    pgdObj W S =
      (Fintype.card q : ℝ) +
        ∑ i : q, ∑ j ∈ Finset.univ.erase i,
          (⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ) ^ 2 := by
  rw [pgdObj_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hsq : ∑ i : q, ∑ j : q, ‖(Wᵀ * S) i j‖ ^ (2 : ℝ) =
      ∑ i : q, (1 + ∑ j ∈ Finset.univ.erase i,
        (⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase (Finset.univ : Finset q) _ (Finset.mem_univ i)]
    have hdiag : ‖(Wᵀ * S) i i‖ ^ (2 : ℝ) = 1 := by
      rw [hW i]; simp
    rw [hdiag]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs, transpose_mul_apply_eq_inner_colEuclidean]
  rw [hsq, Finset.sum_add_distrib]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The PGD objective is bounded below by `|q|` on unit-diagonal weight matrices. -/
theorem card_le_pgdObj {p q : Type*} [Fintype p] [Fintype q]
    {W S : Matrix p q ℝ} (hW : S.IsUnitDiagQuasiInverse Wᵀ) :
    (Fintype.card q : ℝ) ≤ pgdObj W S := by
  classical
  rw [pgdObj_eq_card_add_offDiag hW]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end PgdObjective

section NonVacuityWitnesses

/-- Every identity matrix belongs to its own `goodWeightSet`. -/
theorem one_mem_goodWeightSet {p : Type*} [Fintype p] [DecidableEq p] :
    (1 : Matrix p p ℝ) ∈ goodWeightSet (1 : Matrix p p ℝ) := by
  have h1_opt : (1 : Matrix p p ℝ)ᵀ ∈ (1 : Matrix p p ℝ).optimalCoherenceWeights := by
    rw [Matrix.mem_optimalCoherenceWeights_iff, Matrix.transpose_one,
      generalizedMutualCoherence_one]
    refine ⟨by simp, le_antisymm ?_ (Matrix.offDiagMax_nonneg _)⟩
    rw [Matrix.offDiagMax_le_iff _ le_rfl]
    intro i j hij
    simp [hij]
  refine ⟨h1_opt, fun W' hW' ↦ ?_⟩
  rcases isEmpty_or_nonempty p with hp | hp
  · exact (Matrix.entryMaxNorm_le_iff _).mpr
      ⟨Matrix.entryMaxNorm_nonneg W', fun i ↦ (IsEmpty.false i).elim⟩
  · obtain ⟨i₀⟩ := hp
    have _ : Nonempty p := ⟨i₀⟩
    have hdiag : W' i₀ i₀ = 1 := by
      have hinner := hW'.1 i₀
      rw [Matrix.mul_apply] at hinner
      simpa [Matrix.transpose_apply, Matrix.one_apply] using hinner
    calc
      (1 : Matrix p p ℝ).entryMaxNorm = 1 := entryMaxNorm_one
      _ = |W' i₀ i₀| := by simp [hdiag]
      _ ≤ W'.entryMaxNorm := Matrix.abs_entry_le_entryMaxNorm W' i₀ i₀

/-- Overcomplete `Fin 2 × Fin 3` column-normalized dictionary with columns `[1, 0]`, `[0, 1]`, and
`[3/5, 4/5]`, achieving mutual coherence `4 / 5` and strictly smaller generalized mutual coherence
`5 / 7`. -/
noncomputable def overcompleteNormalizedDict : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 3 / 5
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 4 / 5

/-- `overcompleteNormalizedDict` belongs to `Matrix.unitColNormSet (Fin 2) (Fin 3)`. -/
theorem overcompleteNormalizedDict_mem_unitColNormSet :
    overcompleteNormalizedDict ∈ Matrix.unitColNormSet (Fin 2) (Fin 3) := by
  rw [Matrix.mem_unitColNormSet_iff]
  intro j
  fin_cases j <;> simp [overcompleteNormalizedDict, Fin.sum_univ_two]
  norm_num

/-- `overcompleteNormalizedDict` has ordinary mutual coherence `4 / 5`. -/
theorem overcompleteNormalizedDict_mutualCoherence :
    overcompleteNormalizedDict.mutualCoherence = 4 / 5 := by
  have hinner (i j : Fin 3) :
      ⟪Matrix.colEuclidean overcompleteNormalizedDict i,
        Matrix.colEuclidean overcompleteNormalizedDict j⟫_ℝ =
        overcompleteNormalizedDict 0 i * overcompleteNormalizedDict 0 j +
          overcompleteNormalizedDict 1 i * overcompleteNormalizedDict 1 j := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.colEuclidean_apply, mul_comm]
  rw [← offDiagMax_transpose_mul_self_eq_mutualCoherence
    overcompleteNormalizedDict_mem_unitColNormSet]
  refine le_antisymm ?_ ?_
  · rw [Matrix.offDiagMax_le_iff _ (by norm_num)]
    intro i j hij
    rw [transpose_mul_apply_eq_inner_colEuclidean, hinner]
    fin_cases i <;> fin_cases j <;> simp_all [overcompleteNormalizedDict] <;> norm_num
  · have h12 : |(overcompleteNormalizedDictᵀ * overcompleteNormalizedDict) 1 2| = 4 / 5 := by
      rw [transpose_mul_apply_eq_inner_colEuclidean, hinner]
      simp [overcompleteNormalizedDict]; norm_num
    exact h12.symm.trans_le (Matrix.abs_apply_le_offDiagMax _ (by decide : (1 : Fin 3) ≠ 2))

/-- `overcompleteNormalizedDict` has generalized mutual coherence `5 / 7`. -/
theorem overcompleteNormalizedDict_generalizedMutualCoherence :
    overcompleteNormalizedDict.generalizedMutualCoherence = 5 / 7 := by
  let S := overcompleteNormalizedDict
  let W₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun
    | 0, 0 => 1      | 0, 1 => -(1 / 2) | 0, 2 => 5 / 7
    | 1, 0 => -(1/3) | 1, 1 => 1        | 1, 2 => 5 / 7
  have hW₀_inner (i j : Fin 3) :
      (W₀ᵀ * S) i j = W₀ 0 i * S 0 j + W₀ 1 i * S 1 j := by
    rw [transpose_mul_apply_eq_inner_colEuclidean]
    simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.colEuclidean_apply, mul_comm]
  have hW₀_adm : S.IsUnitDiagQuasiInverse W₀ᵀ := by
    rw [Matrix.isUnitDiagQuasiInverse_iff]
    intro i
    rw [hW₀_inner]
    fin_cases i <;> simp [W₀, S, overcompleteNormalizedDict]
    norm_num
  have hW₀_coh : (W₀ᵀ * S).offDiagMax ≤ 5 / 7 := by
    rw [Matrix.offDiagMax_le_iff _ (by norm_num)]
    intro i j hij
    rw [hW₀_inner]
    fin_cases i <;> fin_cases j <;> simp_all [W₀, S, overcompleteNormalizedDict] <;> norm_num
  have hgen_ge : 5 / 7 ≤ S.generalizedMutualCoherence := by
    rw [Matrix.generalizedMutualCoherence_def]
    refine le_csInf ⟨(W₀ᵀ * S).offDiagMax, ⟨W₀ᵀ, hW₀_adm, rfl⟩⟩ ?_
    rintro _ ⟨V, hV, rfl⟩
    have h22 : (3 / 5 : ℝ) * V 2 0 + (4 / 5 : ℝ) * V 2 1 = 1 := by
      have h := hV 2
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simp only [S, overcompleteNormalizedDict, Matrix.of_apply] at h
      linarith
    have h0 : |V 2 0| ≤ (V * S).offDiagMax := by
      have h := Matrix.abs_apply_le_offDiagMax (V * S) (by decide : (2 : Fin 3) ≠ 0)
      simpa [Matrix.mul_apply, Fin.sum_univ_two, S, overcompleteNormalizedDict] using h
    have h1 : |V 2 1| ≤ (V * S).offDiagMax := by
      have h := Matrix.abs_apply_le_offDiagMax (V * S) (by decide : (2 : Fin 3) ≠ 1)
      simpa [Matrix.mul_apply, Fin.sum_univ_two, S, overcompleteNormalizedDict] using h
    linarith [le_abs_self (V 2 0), le_abs_self (V 2 1)]
  exact le_antisymm
    ((Matrix.generalizedMutualCoherence_le_offDiagMax hW₀_adm).trans hW₀_coh) hgen_ge

/-- Concrete overcomplete `Fin 2 × Fin 3` column-normalized witness with strictly positive
coherence `4 / 5`, strictly smaller generalized mutual coherence `5 / 7`, and nonempty
`goodWeightSet`. -/
theorem exists_overcomplete_normalized_goodWeightSet :
    ∃ S : Matrix (Fin 2) (Fin 3) ℝ,
      S ∈ Matrix.unitColNormSet (Fin 2) (Fin 3) ∧
      0 < S.mutualCoherence ∧
      S.mutualCoherence < 1 ∧
      S.generalizedMutualCoherence < S.mutualCoherence ∧
      0 < S.generalizedMutualCoherence ∧
      (goodWeightSet S).Nonempty := by
  refine ⟨overcompleteNormalizedDict, overcompleteNormalizedDict_mem_unitColNormSet, ?_, ?_, ?_,
    ?_, nonempty_goodWeightSet_of_mem_unitColNormSet overcompleteNormalizedDict_mem_unitColNormSet⟩
  · rw [overcompleteNormalizedDict_mutualCoherence]; norm_num
  · rw [overcompleteNormalizedDict_mutualCoherence]; norm_num
  · rw [overcompleteNormalizedDict_generalizedMutualCoherence,
      overcompleteNormalizedDict_mutualCoherence]; norm_num
  · rw [overcompleteNormalizedDict_generalizedMutualCoherence]; norm_num

/-- Concrete realified complex `Fin 1 × Fin 2` dictionary witness connecting `Matrix.realify` to
`Matrix.unitColNormSet` and `nonempty_goodWeightSet_of_mem_unitColNormSet`. -/
theorem exists_realify_normalized_goodWeightSet :
    ∃ S : Matrix (Fin 1) (Fin 2) ℂ,
      S.realify ∈ Matrix.unitColNormSet (Fin 1 ⊕ Fin 1) (Fin 2 ⊕ Fin 2) ∧
      0 < S.realify.mutualCoherence ∧
      (goodWeightSet S.realify).Nonempty := by
  let S : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => ((3 / 5 : ℝ) : ℂ) + ((4 / 5 : ℝ) : ℂ) * Complex.I
  have hS : S.realify ∈ Matrix.unitColNormSet (Fin 1 ⊕ Fin 1) (Fin 2 ⊕ Fin 2) := by
    rw [realify_mem_unitColNormSet_iff]
    intro j
    fin_cases j
    · simp [S]
    · simp only [Fin.sum_univ_one, S, Matrix.of_apply]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      norm_num
  have hpos : 0 < S.realify.mutualCoherence := by
    have h12 : |(S.realifyᵀ * S.realify) (Sum.inl 0) (Sum.inl 1)| = 3 / 5 := by
      simp [Matrix.mul_apply, Fintype.sum_sum_type, S]
      norm_num
    rw [← offDiagMax_transpose_mul_self_eq_mutualCoherence hS]
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 5) ?_
    rw [← h12]
    exact Matrix.abs_apply_le_offDiagMax (S.realifyᵀ * S.realify)
      (by decide : (Sum.inl (0 : Fin 2)) ≠ Sum.inl 1)
  exact ⟨S, hS, hpos, nonempty_goodWeightSet_of_mem_unitColNormSet hS⟩

end NonVacuityWitnesses

end Papers.arxiv_2106_10426
