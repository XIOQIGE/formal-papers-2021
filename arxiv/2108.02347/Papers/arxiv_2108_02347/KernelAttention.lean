module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan M. Nguyen, Vai Suliafu, Stanley J.
   Osher, Long Chen, Bao Wang, "FMMformer: Efficient and Flexible Transformer via Decomposed
   Near-field and Far-field Attention", arXiv:2108.02347 (v1), https://arxiv.org/abs/2108.02347.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_02347.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Practical Near-Field Banded and Far-Field Kernelized Attention (`arXiv:2108.02347v1`)

This module formalizes Section 3 and Appendix B of Tan M. Nguyen, Vai Suliafu, Stanley J. Osher,
Long Chen, and Bao Wang, *FMMformer: Efficient and Flexible Transformer via Decomposed Near-field
and Far-field Attention* (`arXiv:2108.02347v1`), under standard Lean axioms.

## Main declarations

- Banded near-field attention (`bandedRowSoftmax_nonneg`, `bandedRowSoftmax_pos_iff`,
  `sum_bandedRowSoftmax`, `nearFieldBandedAttentionMatrix_nonneg`,
  `nearFieldBandedAttentionMatrix_pos_iff`, `sum_nearFieldBandedAttentionMatrix`,
  `nearFieldBandedAttentionMatrix_zero`,
  `nearFieldBandedAttentionMatrix_eq_softmaxAttentionMatrix_of_le`,
  `card_bandIndices_le`, `card_support_nearFieldBandedAttentionMatrix_le`): row-stochasticity,
  diagonal/full-attention limits, and `O(N)` nonzero entry bounds.
- Low-rank regrouping and kernelized far-field attention (`sumRankOne_eq_mul_transpose`,
  `rank_sumRankOne_le`, `sumRankOne_mul_eq_sum_vecMulVec_vecMul`,
  `generalizedKernelAttentionRow_exp_eq_softmaxAttentionVec`,
  `generalizedKernelAttentionRow_dotProduct_eq_regrouped`,
  `generalizedKernelAttentionRow_dotProduct_eq_linearizedSingleKernelAttention`,
  `singleKernelAttentionMatrix`, `fmmformerMultiKernelAttention_eq_decomposedAttention`,
  `causalLinearizedKernelAttentionRow_eq_prefix_weighted_sum`,
  `causalLinearizedKernelAttentionRow_last`): associativity regrouping, kernel linearization,
  normalized low-rank attention matrices, and causal prefix masking.
- Multi-kernel rank characterization (`featureMatrix`,
  `multiKernelMatrix_eq_featureMatrix_mul_transpose`, `isSymm_multiKernelMatrix`,
  `posSemidef_multiKernelMatrix`, `rank_multiKernelMatrix_of_linearIndependent`,
  `rank_multiKernelMatrix_eq_iff_linearIndependent`): exact rank `r` of
  `L(x) = ∑_{l=1}^r φ_l(x) φ_l(x)ᵀ` via `A(x) A(x)ᵀ` factorization.
- Feature map regularity, almost-everywhere linear independence, and sigmoid blending
  (`fmmFeature₁_pos`, `fmmFeature₂_pos`, `abs_fmmFeature₃_lt_one`, `contDiff_one_elu`,
  `linearIndependent_fmmFeatureFamily_canonicalFeatureInput`,
  `not_linearIndependent_fmmFeatureFamily_of_lt_three`,
  `ae_linearIndependent_fmmFeatureFamily`, `ae_rank_multiKernelMatrix_fmmFeatureFamily`,
  `sigmoidBlendedAttention_eq_smul_add`, `sigmoidBlendedAttention_zero_one`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.02347v1`):
- `main.tex:399-405` (`Eq. (3)`): Section 3.1 banded near-field attention properties
  and `(2k + 1) N` sparsity bound.
- `main.tex:410-440` (`Eq. (4)`, `Eq. (5)`,
  `Eq. (6)`, `Eq. (7)`,
  `Eq. (8)`, `Eq. (9)`):
  Section 3.2.1 low-rank regrouping, kernel linearization, multi-kernel far-field attention, and
  causal masking.
- `main.tex:443-448` (`Proposition 1`, `Eq. (10)`) and `main.tex:1196-1222`
  (Appendix B proof): `featureMatrix`, `multiKernelMatrix_eq_featureMatrix_mul_transpose`,
  `rank_multiKernelMatrix_of_linearIndependent`,
  `rank_multiKernelMatrix_eq_iff_linearIndependent`.
- `main.tex:452` (Feature map selection): `fmmFeature₁_pos`, `fmmFeature₂_pos`,
  `abs_fmmFeature₃_lt_one`, `contDiff_one_elu`, `ae_linearIndependent_fmmFeatureFamily`,
  `ae_rank_multiKernelMatrix_fmmFeatureFamily`.
- `main.tex:455-461` (`Eq. (11)`) and `main.tex:1225`:
  `sigmoidBlendedAttention_eq_smul_add`, `sigmoidBlendedAttention_zero_one`.

## Formalization Notes

See `README.md#formalization-notes` (Note 4) for the sharp explicit `3 ≤ N` sequence-length
hypothesis required by `ae_linearIndependent_fmmFeatureFamily` and
`ae_rank_multiKernelMatrix_fmmFeatureFamily` (and disproved for `N < 3` by
`not_linearIndependent_fmmFeatureFamily_of_lt_three`).
-/

public section

namespace Papers.arxiv_2108_02347

open Matrix
open scoped ContDiff Topology

/-! ### Section 3.1: Banded Near-Field Attention -/

/-- Every entry of `bandedRowSoftmax k S` is nonnegative. -/
theorem bandedRowSoftmax_nonneg {N : ℕ} (k : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    0 ≤ bandedRowSoftmax k S i j := by
  rw [bandedRowSoftmax_apply]
  split_ifs
  · exact Finset.softmax_nonneg (bandIndices k i) (S i) j
  · exact le_rfl

/-- Every entry of `bandedRowSoftmax k S` is bounded above by `1`. -/
theorem bandedRowSoftmax_le_one {N : ℕ} (k : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    bandedRowSoftmax k S i j ≤ 1 := by
  rw [bandedRowSoftmax_apply]
  split_ifs with hj
  · exact Finset.softmax_le_one (S i) hj
  · norm_num

/-- An entry `(i, j)` of `bandedRowSoftmax k S` is strictly positive if and only if `j` lies in
the active band `bandIndices k i`. -/
theorem bandedRowSoftmax_pos_iff {N : ℕ} (k : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    0 < bandedRowSoftmax k S i j ↔ j ∈ bandIndices k i := by
  rw [bandedRowSoftmax_apply]
  split_ifs with hj
  · exact iff_of_true (Finset.softmax_pos (bandIndices_nonempty k i) (S i) j) hj
  · exact iff_of_false (lt_irrefl 0) hj

/-- An entry `(i, j)` of `bandedRowSoftmax k S` vanishes if and only if `j` lies outside the
active band `bandIndices k i`. -/
theorem bandedRowSoftmax_eq_zero_iff {N : ℕ} (k : ℕ)
    (S : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    bandedRowSoftmax k S i j = 0 ↔ j ∉ bandIndices k i := by
  constructor
  · intro h0 hj
    exact ((bandedRowSoftmax_pos_iff k S i j).mpr hj).ne' h0
  · intro hj
    rw [bandedRowSoftmax_apply, ite_eq_right_iff.mpr fun h ↦ (hj h).elim]

/-- Every row of `bandedRowSoftmax k S` sums to `1`. -/
theorem sum_bandedRowSoftmax {N : ℕ} (k : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ∑ j : Fin N, bandedRowSoftmax k S i j = 1 := by
  simp_rw [bandedRowSoftmax_apply]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  exact Finset.sum_softmax (bandIndices_nonempty k i) (S i)

/-- Every entry of `nearFieldBandedAttentionMatrix k Q K` is nonnegative. -/
theorem nearFieldBandedAttentionMatrix_nonneg {N D : ℕ} (k : ℕ)
    (Q K : Matrix (Fin N) (Fin D) ℝ) (i j : Fin N) :
    0 ≤ nearFieldBandedAttentionMatrix k Q K i j := by
  rw [nearFieldBandedAttentionMatrix_def]
  exact bandedRowSoftmax_nonneg k _ i j

/-- An entry `(i, j)` of `nearFieldBandedAttentionMatrix k Q K` is strictly positive if and only
if `j ∈ bandIndices k i`. -/
theorem nearFieldBandedAttentionMatrix_pos_iff {N D : ℕ} (k : ℕ)
    (Q K : Matrix (Fin N) (Fin D) ℝ) (i j : Fin N) :
    0 < nearFieldBandedAttentionMatrix k Q K i j ↔ j ∈ bandIndices k i := by
  rw [nearFieldBandedAttentionMatrix_def]
  exact bandedRowSoftmax_pos_iff k _ i j

/-- Every row of `nearFieldBandedAttentionMatrix k Q K` sums to `1`. -/
theorem sum_nearFieldBandedAttentionMatrix {N D : ℕ} (k : ℕ)
    (Q K : Matrix (Fin N) (Fin D) ℝ) (i : Fin N) :
    ∑ j : Fin N, nearFieldBandedAttentionMatrix k Q K i j = 1 := by
  rw [nearFieldBandedAttentionMatrix_def]
  exact sum_bandedRowSoftmax k _ i

/-- `nearFieldBandedAttentionMatrix k Q K` depends only on the banded score truncation
`bandTruncate k ((1 / √D) • (Q * Kᵀ))`. -/
theorem nearFieldBandedAttentionMatrix_eq_bandedRowSoftmax_bandTruncate {N D : ℕ} (k : ℕ)
    (Q K : Matrix (Fin N) (Fin D) ℝ) :
    nearFieldBandedAttentionMatrix k Q K =
      bandedRowSoftmax k (bandTruncate k ((1 / Real.sqrt D) • (Q * Kᵀ))) := by
  rw [nearFieldBandedAttentionMatrix_def, bandedRowSoftmax_bandTruncate]

/-- At zero half-bandwidth `k = 0`, the active band of row `i` is the singleton `{i}`. -/
@[simp]
theorem bandIndices_zero {N : ℕ} (i : Fin N) :
    bandIndices 0 i = {i} := by
  ext j
  simp only [mem_bandIndices_iff, add_zero, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- At zero half-bandwidth `k = 0`, `bandedRowSoftmax 0 S` is the identity matrix. -/
@[simp]
theorem bandedRowSoftmax_zero {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) :
    bandedRowSoftmax 0 S = 1 := by
  ext i j
  rw [bandedRowSoftmax_apply, bandIndices_zero]
  split_ifs with hj
  · obtain rfl := Finset.mem_singleton.mp hj
    simp [Finset.softmax_singleton_self]
  · have hne : i ≠ j := fun h ↦ hj (Finset.mem_singleton.mpr h.symm)
    simp [Matrix.one_apply_ne hne]

/-- At zero half-bandwidth `k = 0`, `nearFieldBandedAttentionMatrix 0 Q K` is the identity
matrix. -/
@[simp]
theorem nearFieldBandedAttentionMatrix_zero {N D : ℕ} (Q K : Matrix (Fin N) (Fin D) ℝ) :
    nearFieldBandedAttentionMatrix 0 Q K = 1 := by
  rw [nearFieldBandedAttentionMatrix_def, bandedRowSoftmax_zero]

/-- When `N - 1 ≤ k`, the active band `bandIndices k i` covers the entire sequence
`Finset.univ`. -/
theorem bandIndices_eq_univ_of_le {N k : ℕ} (hk : N - 1 ≤ k) (i : Fin N) :
    bandIndices k i = Finset.univ := by
  ext j
  simp only [mem_bandIndices_iff, Finset.mem_univ, iff_true]
  have hi := i.2
  have hj := j.2
  omega

/-- When `N - 1 ≤ k`, `bandTruncate k S` leaves `S` unchanged. -/
theorem bandTruncate_eq_self_of_le {N k : ℕ} (hk : N - 1 ≤ k) (S : Matrix (Fin N) (Fin N) ℝ) :
    bandTruncate k S = S := by
  ext i j
  rw [bandTruncate_apply, bandIndices_eq_univ_of_le hk i]
  simp

/-- When `N - 1 ≤ k`, `bandedRowSoftmax k S` coincides with full `rowSoftmax S`. -/
theorem bandedRowSoftmax_eq_rowSoftmax_of_le {N k : ℕ} (hk : N - 1 ≤ k)
    (S : Matrix (Fin N) (Fin N) ℝ) :
    bandedRowSoftmax k S = rowSoftmax S := by
  ext i j
  rw [bandedRowSoftmax_apply, rowSoftmax_apply, bandIndices_eq_univ_of_le hk i]
  simp

/-- When `N - 1 ≤ k`, `nearFieldBandedAttentionMatrix k Q K` recovers full scaled dot-product
`softmaxAttentionMatrix Q K`. -/
theorem nearFieldBandedAttentionMatrix_eq_softmaxAttentionMatrix_of_le {N D k : ℕ}
    (hk : N - 1 ≤ k) (Q K : Matrix (Fin N) (Fin D) ℝ) :
    nearFieldBandedAttentionMatrix k Q K = softmaxAttentionMatrix Q K := by
  rw [nearFieldBandedAttentionMatrix_def, softmaxAttentionMatrix_def,
    bandedRowSoftmax_eq_rowSoftmax_of_le hk]

/-- Each row's active band `bandIndices k i` contains at most `2 * k + 1` column indices. -/
theorem card_bandIndices_le {N : ℕ} (k : ℕ) (i : Fin N) :
    (bandIndices k i).card ≤ 2 * k + 1 := by
  have hsub : (bandIndices k i).map Fin.valEmbedding ⊆ Finset.Icc (i.1 - k) (i.1 + k) := by
    intro m hm
    rcases Finset.mem_map.mp hm with ⟨j, hj, rfl⟩
    rw [mem_bandIndices_iff] at hj
    simp only [Fin.valEmbedding_apply, Finset.mem_Icc]
    have h1 := hj.1
    exact ⟨by omega, hj.2⟩
  calc
    (bandIndices k i).card = ((bandIndices k i).map Fin.valEmbedding).card :=
      (Finset.card_map _).symm
    _ ≤ (Finset.Icc (i.1 - k) (i.1 + k)).card := Finset.card_le_card hsub
    _ = i.1 + k + 1 - (i.1 - k) := Nat.card_Icc (i.1 - k) (i.1 + k)
    _ ≤ 2 * k + 1 := by omega

/-- Every row of `nearFieldBandedAttentionMatrix k Q K` has at most `2 * k + 1` nonzero
entries. -/
theorem card_row_support_nearFieldBandedAttentionMatrix_le {N D : ℕ} (k : ℕ)
    (Q K : Matrix (Fin N) (Fin D) ℝ) (i : Fin N) :
    (Finset.univ.filter fun j : Fin N ↦
      nearFieldBandedAttentionMatrix k Q K i j ≠ 0).card ≤ 2 * k + 1 := by
  refine (Finset.card_le_card ?_).trans (card_bandIndices_le k i)
  intro j hj
  rw [Finset.mem_filter] at hj
  rw [nearFieldBandedAttentionMatrix_def] at hj
  by_contra hnot
  exact hj.2 ((bandedRowSoftmax_eq_zero_iff k _ i j).mpr hnot)

/-- The total number of nonzero entries of `nearFieldBandedAttentionMatrix k Q K` across all `N`
rows is bounded by `(2 * k + 1) * N`, establishing linear `O(N)` sparsity for fixed `k`. -/
theorem card_support_nearFieldBandedAttentionMatrix_le {N D : ℕ} (k : ℕ)
    (Q K : Matrix (Fin N) (Fin D) ℝ) :
    (Finset.univ.filter fun p : Fin N × Fin N ↦
      nearFieldBandedAttentionMatrix k Q K p.1 p.2 ≠ 0).card ≤ (2 * k + 1) * N := by
  let rowSup (i : Fin N) : Finset (Fin N × Fin N) :=
    (Finset.univ.filter fun j : Fin N ↦
      nearFieldBandedAttentionMatrix k Q K i j ≠ 0).map
      ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hsub : (Finset.univ.filter fun p : Fin N × Fin N ↦
      nearFieldBandedAttentionMatrix k Q K p.1 p.2 ≠ 0) ⊆ Finset.univ.biUnion rowSup := by
    intro ⟨i, j⟩ hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i,
      Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp.2⟩, rfl⟩⟩
  calc
    (Finset.univ.filter fun p : Fin N × Fin N ↦
        nearFieldBandedAttentionMatrix k Q K p.1 p.2 ≠ 0).card
      ≤ (Finset.univ.biUnion rowSup).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin N, (rowSup i).card := Finset.card_biUnion_le
    _ = ∑ i : Fin N, (Finset.univ.filter fun j : Fin N ↦
          nearFieldBandedAttentionMatrix k Q K i j ≠ 0).card :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
    _ ≤ ∑ _i : Fin N, (2 * k + 1) :=
        Finset.sum_le_sum fun i _ ↦ card_row_support_nearFieldBandedAttentionMatrix_le k Q K i
    _ = (2 * k + 1) * N := by simp [Nat.mul_comm]

/-! ### Section 3.2.1: Low-Rank Regrouping, Kernel Linearization, and Causal Masking -/

/-- Matrix factorization `∑_{l=1}^r a_l b_lᵀ = A * Bᵀ` into `N × r` factor matrices. -/
theorem sumRankOne_eq_mul_transpose {N r : ℕ} (a b : Fin r → Fin N → ℝ) :
    sumRankOne a b = Matrix.of (fun i l ↦ a l i) * (Matrix.of (fun j l ↦ b l j))ᵀ := by
  ext i j
  simp [Matrix.mul_apply]

/-- A sum of `r` rank-one outer products has matrix rank at most `r`. -/
theorem rank_sumRankOne_le {N r : ℕ} (a b : Fin r → Fin N → ℝ) :
    (sumRankOne a b).rank ≤ r := by
  rw [sumRankOne_eq_mul_transpose]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- Every sum of `r` rank-one outer products is `(r, r)`-semiseparable. -/
theorem isSemiseparable_sumRankOne {N r : ℕ} (a b : Fin r → Fin N → ℝ) :
    (sumRankOne a b).IsSemiseparable r r := by
  rw [sumRankOne_eq_mul_transpose]
  exact Matrix.isSemiseparable_mul_transpose _ _

/-- Associative regrouping `(∑_{l=1}^r a_l b_lᵀ) * V = ∑_{l=1}^r a_l (b_lᵀ V)` reducing
matrix-matrix multiplication to `r` vector-matrix products of cost `O(N)`. -/
theorem sumRankOne_mul_eq_sum_vecMulVec_vecMul {N r D_v : ℕ}
    (a b : Fin r → Fin N → ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    sumRankOne a b * V = ∑ l : Fin r, Matrix.vecMulVec (a l) (Matrix.vecMul (b l) V) := by
  ext i d
  simp only [Matrix.mul_apply, sumRankOne_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Row-wise form of low-rank regrouping: `((∑_l a_l b_lᵀ) * V)_i = ∑_l a_{l, i} (b_lᵀ V)`. -/
theorem sumRankOne_mul_row {N r D_v : ℕ}
    (a b : Fin r → Fin N → ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) (i : Fin N) :
    (sumRankOne a b * V) i = ∑ l : Fin r, a l i • Matrix.vecMul (b l) V := by
  ext d
  rw [sumRankOne_mul_eq_sum_vecMulVec_vecMul]
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Generalized kernel self-attention specialized to the scaled exponential kernel
`(q, k) ↦ exp(qᵀ k / √D)` recovers standard scaled dot-product `softmaxAttentionVec`. -/
theorem generalizedKernelAttentionRow_exp_eq_softmaxAttentionVec {N D D_v : ℕ}
    (Q K : Matrix (Fin N) (Fin D) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) (i : Fin N) :
    generalizedKernelAttentionRow (fun q k ↦ Real.exp (dotProduct q k / Real.sqrt D)) Q K V i =
      softmaxAttentionVec Q K V i := by
  rw [generalizedKernelAttentionRow_def, softmaxAttentionVec_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, Finset.softmax_apply, inv_mul_eq_div]

/-- Linearizing generalized kernel self-attention with an inner-product kernel
`k(q, k) = φ(q)ᵀ φ(k)` regroups the `O(N²)` sum into
`(φ(q_i)ᵀ ∑_j φ(k_j))⁻¹ • (φ(q_i)ᵀ ∑_j φ(k_j) v_jᵀ)`. -/
theorem generalizedKernelAttentionRow_dotProduct_eq_regrouped {N D M D_v : ℕ}
    (φ : (Fin D → ℝ) → (Fin M → ℝ))
    (Q K : Matrix (Fin N) (Fin D) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) (i : Fin N) :
    generalizedKernelAttentionRow (fun q k ↦ dotProduct (φ q) (φ k)) Q K V i =
      (dotProduct (φ (Q i)) (∑ j : Fin N, φ (K j)))⁻¹ •
        Matrix.vecMul (φ (Q i)) (∑ j : Fin N, Matrix.vecMulVec (φ (K j)) (V j)) := by
  rw [generalizedKernelAttentionRow_def, dotProduct_sum]
  congr 1
  ext d
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
    Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Exact row-wise equality between inner-product generalized kernel attention and the compact
matrix operator `linearizedSingleKernelAttention`. -/
theorem generalizedKernelAttentionRow_dotProduct_eq_linearizedSingleKernelAttention
    {N D M D_v : ℕ} (φ : (Fin D → ℝ) → (Fin M → ℝ))
    (Q K : Matrix (Fin N) (Fin D) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) (i : Fin N) :
    generalizedKernelAttentionRow (fun q k ↦ dotProduct (φ q) (φ k)) Q K V i =
      linearizedSingleKernelAttention
        (Matrix.of fun i' ↦ φ (Q i')) (Matrix.of fun j' ↦ φ (K j')) V i := by
  ext d
  rw [generalizedKernelAttentionRow_dotProduct_eq_regrouped,
    linearizedSingleKernelAttention_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]

/-- Row-wise normalizer identity `φ(Q)_iᵀ (∑_j φ(K)_j) = ((φ(Q) φ(K)ᵀ) 1)_i`. -/
theorem dotProduct_sum_eq_mul_transpose_mulVec_ones {N M : ℕ}
    (φQ φK : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) :
    dotProduct (φQ i) (∑ j : Fin N, φK j) =
      ((φQ * φKᵀ) *ᵥ fun _ : Fin N ↦ (1 : ℝ)) i := by
  have hsum : dotProduct (φQ i) (∑ j : Fin N, φK j) =
      ∑ j : Fin N, dotProduct (φQ i) (φK j) :=
    dotProduct_sum (φQ.row i) Finset.univ fun j ↦ φK.row j
  rw [hsum]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- Effective `N × N` normalized single-kernel attention matrix with `(i, j)` entry
`(φQ_iᵀ ∑_{j'} φK_{j'})⁻¹ * (φQ_iᵀ φK_j)`. -/
noncomputable def singleKernelAttentionMatrix {N M : ℕ}
    (φQ φK : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (dotProduct (φQ i) (∑ j' : Fin N, φK j'))⁻¹ * dotProduct (φQ i) (φK j)

theorem singleKernelAttentionMatrix_def {N M : ℕ}
    (φQ φK : Matrix (Fin N) (Fin M) ℝ) :
    singleKernelAttentionMatrix φQ φK =
      Matrix.of fun i j ↦
        (dotProduct (φQ i) (∑ j' : Fin N, φK j'))⁻¹ * dotProduct (φQ i) (φK j) := by
  rfl

@[simp]
theorem singleKernelAttentionMatrix_apply {N M : ℕ}
    (φQ φK : Matrix (Fin N) (Fin M) ℝ) (i j : Fin N) :
    singleKernelAttentionMatrix φQ φK i j =
      (dotProduct (φQ i) (∑ j' : Fin N, φK j'))⁻¹ * dotProduct (φQ i) (φK j) := by
  rfl

/-- `linearizedSingleKernelAttention φQ φK V` equals the matrix product
`singleKernelAttentionMatrix φQ φK * V`. -/
theorem linearizedSingleKernelAttention_eq_singleKernelAttentionMatrix_mul {N M D_v : ℕ}
    (φQ φK : Matrix (Fin N) (Fin M) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    linearizedSingleKernelAttention φQ φK V = singleKernelAttentionMatrix φQ φK * V := by
  ext i d
  have hpull : (singleKernelAttentionMatrix φQ φK * V) i d =
      (dotProduct (φQ i) (∑ j' : Fin N, φK j'))⁻¹ *
        ∑ j : Fin N, dotProduct (φQ i) (φK j) * V j d := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [singleKernelAttentionMatrix_apply, mul_assoc]
  rw [hpull, linearizedSingleKernelAttention_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- Factorization `singleKernelAttentionMatrix φQ φK = diag(z⁻¹) * φQ * φKᵀ`. -/
theorem singleKernelAttentionMatrix_eq_diagonal_mul_mul_transpose {N M : ℕ}
    (φQ φK : Matrix (Fin N) (Fin M) ℝ) :
    singleKernelAttentionMatrix φQ φK =
      Matrix.diagonal (fun i : Fin N ↦ (dotProduct (φQ i) (∑ j' : Fin N, φK j'))⁻¹) *
        φQ * φKᵀ := by
  ext i j
  rw [singleKernelAttentionMatrix_apply, Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply, dotProduct, Finset.mul_sum, mul_assoc]

/-- The effective single-kernel attention matrix has rank at most the feature dimension `M`
(in particular, rank at most `1` for scalar feature maps `M = 1`). -/
theorem rank_singleKernelAttentionMatrix_le {N M : ℕ}
    (φQ φK : Matrix (Fin N) (Fin M) ℝ) :
    (singleKernelAttentionMatrix φQ φK).rank ≤ M := by
  rw [singleKernelAttentionMatrix_eq_diagonal_mul_mul_transpose]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- Strictly positive feature matrices yield strictly positive row normalizers
`0 < φQ_iᵀ ∑_j φK_j` whenever `M ≥ 1`. -/
theorem dotProduct_sum_pos_of_pos {N M : ℕ} [NeZero M]
    {φQ φK : Matrix (Fin N) (Fin M) ℝ}
    (hQ : ∀ i m, 0 < φQ i m) (hK : ∀ j m, 0 < φK j m) (i : Fin N) :
    0 < dotProduct (φQ i) (∑ j : Fin N, φK j) := by
  have hsum : dotProduct (φQ i) (∑ j : Fin N, φK j) =
      ∑ j : Fin N, dotProduct (φQ i) (φK j) :=
    dotProduct_sum (φQ.row i) Finset.univ fun j ↦ φK.row j
  rw [hsum]
  have hN : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i, Finset.mem_univ i⟩
  refine Finset.sum_pos (fun j _ ↦ ?_) hN
  exact Finset.sum_pos (fun m _ ↦ mul_pos (hQ i m) (hK j m)) Finset.univ_nonempty

/-- Entrywise nonnegative feature matrices yield nonnegative single-kernel attention weights. -/
theorem singleKernelAttentionMatrix_nonneg_of_nonneg {N M : ℕ}
    {φQ φK : Matrix (Fin N) (Fin M) ℝ}
    (hQ : ∀ i m, 0 ≤ φQ i m) (hK : ∀ j m, 0 ≤ φK j m) (i j : Fin N) :
    0 ≤ singleKernelAttentionMatrix φQ φK i j := by
  rw [singleKernelAttentionMatrix_apply]
  have hden : 0 ≤ dotProduct (φQ i) (∑ j' : Fin N, φK j') := by
    have hsum : dotProduct (φQ i) (∑ j' : Fin N, φK j') =
        ∑ j' : Fin N, dotProduct (φQ i) (φK j') :=
      dotProduct_sum (φQ.row i) Finset.univ fun j' ↦ φK.row j'
    rw [hsum]
    exact Finset.sum_nonneg fun j' _ ↦ Finset.sum_nonneg fun m _ ↦ mul_nonneg (hQ i m) (hK j' m)
  have hnum : 0 ≤ dotProduct (φQ i) (φK j) :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (hQ i m) (hK j m)
  exact mul_nonneg (inv_nonneg.mpr hden) hnum

/-- Entrywise strictly positive feature matrices yield strictly positive single-kernel attention
weights whenever `M ≥ 1`. -/
theorem singleKernelAttentionMatrix_pos_of_pos {N M : ℕ} [NeZero M]
    {φQ φK : Matrix (Fin N) (Fin M) ℝ}
    (hQ : ∀ i m, 0 < φQ i m) (hK : ∀ j m, 0 < φK j m) (i j : Fin N) :
    0 < singleKernelAttentionMatrix φQ φK i j := by
  rw [singleKernelAttentionMatrix_apply]
  exact mul_pos (inv_pos.mpr (dotProduct_sum_pos_of_pos hQ hK i))
    (Finset.sum_pos (fun m _ ↦ mul_pos (hQ i m) (hK j m)) Finset.univ_nonempty)

/-- Strictly positive feature matrices make every row of `singleKernelAttentionMatrix φQ φK` sum
to `1`. -/
theorem sum_singleKernelAttentionMatrix_of_pos {N M : ℕ} [NeZero M]
    {φQ φK : Matrix (Fin N) (Fin M) ℝ}
    (hQ : ∀ i m, 0 < φQ i m) (hK : ∀ j m, 0 < φK j m) (i : Fin N) :
    ∑ j : Fin N, singleKernelAttentionMatrix φQ φK i j = 1 := by
  have hpull : (∑ j : Fin N, singleKernelAttentionMatrix φQ φK i j) =
      (dotProduct (φQ i) (∑ j' : Fin N, φK j'))⁻¹ * ∑ j : Fin N, dotProduct (φQ i) (φK j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ singleKernelAttentionMatrix_apply φQ φK i j
  have hsum : (∑ j : Fin N, dotProduct (φQ i) (φK j)) =
      dotProduct (φQ i) (∑ j : Fin N, φK j) :=
    (dotProduct_sum (φQ.row i) Finset.univ fun j ↦ φK.row j).symm
  rw [hpull, hsum]
  exact inv_mul_cancel₀ (dotProduct_sum_pos_of_pos hQ hK i).ne'

/-- Multi-kernel FMMformer attention equals `decomposedAttention` with near-field matrix `D_mat`
and far-field sum `∑_{l=1}^r singleKernelAttentionMatrix (φQ l) (φK l)`. -/
theorem fmmformerMultiKernelAttention_eq_decomposedAttention {N M D_v r : ℕ}
    (D_mat : Matrix (Fin N) (Fin N) ℝ)
    (φQ φK : Fin r → Matrix (Fin N) (Fin M) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    fmmformerMultiKernelAttention D_mat φQ φK V =
      decomposedAttention D_mat (∑ l : Fin r, singleKernelAttentionMatrix (φQ l) (φK l)) V := by
  rw [fmmformerMultiKernelAttention_def, decomposedAttention_eq_add, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact linearizedSingleKernelAttention_eq_singleKernelAttentionMatrix_mul (φQ l) (φK l) V

/-- The sum of `r` normalized single-kernel attention matrices of feature dimension `M` has rank
at most `r * M`. -/
theorem rank_sum_singleKernelAttentionMatrix_le {N M r : ℕ}
    (φQ φK : Fin r → Matrix (Fin N) (Fin M) ℝ) :
    (∑ l : Fin r, singleKernelAttentionMatrix (φQ l) (φK l)).rank ≤ r * M := by
  let U : Matrix (Fin N) (Fin r × Fin M) ℝ :=
    Matrix.of fun i p ↦ (dotProduct (φQ p.1 i) (∑ j' : Fin N, φK p.1 j'))⁻¹ * φQ p.1 i p.2
  let W : Matrix (Fin N) (Fin r × Fin M) ℝ :=
    Matrix.of fun j p ↦ φK p.1 j p.2
  have hfac : (∑ l : Fin r, singleKernelAttentionMatrix (φQ l) (φK l)) = U * Wᵀ := by
    ext i j
    simp only [Matrix.sum_apply, singleKernelAttentionMatrix_apply, dotProduct, Finset.mul_sum,
      Matrix.mul_apply, Matrix.transpose_apply, U, W, Matrix.of_apply, Fintype.sum_prod_type,
      mul_assoc]
  rw [hfac]
  calc
    (U * Wᵀ).rank ≤ U.rank := Matrix.rank_mul_le_left U Wᵀ
    _ ≤ Fintype.card (Fin r × Fin M) := Matrix.rank_le_card_width U
    _ = r * M := by simp

/-- For scalar feature maps (`M = 1`), the sum of `r` normalized single-kernel attention matrices
has rank at most `r`. -/
theorem rank_sum_singleKernelAttentionMatrix_one_le {N r : ℕ}
    (φQ φK : Fin r → Matrix (Fin N) (Fin 1) ℝ) :
    (∑ l : Fin r, singleKernelAttentionMatrix (φQ l) (φK l)).rank ≤ r := by
  simpa using rank_sum_singleKernelAttentionMatrix_le φQ φK

/-- Causal linearized kernel attention equals the normalized prefix-weighted value sum over
indices `j ≤ i`. -/
theorem causalLinearizedKernelAttentionRow_eq_prefix_weighted_sum {N M D_v : ℕ}
    (φQ φK : Matrix (Fin N) (Fin M) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) (i : Fin N) :
    causalLinearizedKernelAttentionRow φQ φK V i =
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ i), dotProduct (φQ i) (φK j))⁻¹ •
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ i), dotProduct (φQ i) (φK j) • V j := by
  rw [causalLinearizedKernelAttentionRow_def]
  have hden : dotProduct (φQ i) (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ i), φK j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ i), dotProduct (φQ i) (φK j) :=
    dotProduct_sum (φQ.row i) _ fun j ↦ φK.row j
  rw [hden]
  congr 1
  ext d
  simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- At the final sequence position `N - 1`, causal linearized kernel attention coincides with full
bidirectional `linearizedSingleKernelAttention`. -/
theorem causalLinearizedKernelAttentionRow_last {N M D_v : ℕ} [NeZero N]
    (φQ φK : Matrix (Fin N) (Fin M) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    causalLinearizedKernelAttentionRow φQ φK V ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ =
      linearizedSingleKernelAttention φQ φK V ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := by
  let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
  have hfilter : (Finset.univ.filter fun j : Fin N ↦ j ≤ lastIdx) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Fin.le_iff_val_le_val.mpr (show j.1 ≤ lastIdx.1 from Nat.le_sub_one_of_lt j.2)
  ext d
  rw [causalLinearizedKernelAttentionRow_def, hfilter, linearizedSingleKernelAttention_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  simp [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]

/-! ### Section 3.2.1 & Appendix B: Multi-Kernel Rank Characterization -/

/-- Feature column matrix `A(x) = [φ₁(x), ..., φ_r(x)] ∈ ℝ^{N × r}` whose `l`-th column is
`φ_l(x)`. -/
def featureMatrix {N n r : ℕ}
    (φ : Fin r → (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin N) (Fin r) ℝ :=
  Matrix.of fun i l ↦ φ l x i

theorem featureMatrix_def {N n r : ℕ}
    (φ : Fin r → (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) :
    featureMatrix φ x = Matrix.of fun i l ↦ φ l x i := by
  rfl

@[simp]
theorem featureMatrix_apply {N n r : ℕ}
    (φ : Fin r → (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) (i : Fin N) (l : Fin r) :
    featureMatrix φ x i l = φ l x i := by
  rfl

@[simp]
theorem col_featureMatrix {N n r : ℕ}
    (φ : Fin r → (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) :
    (featureMatrix φ x).col = fun l ↦ φ l x := by
  rfl

/-- Gram-type outer-product factorization `L(x) = A(x) * A(x)ᵀ` rewriting the multi-feature outer
sum as a product of the `N × r` feature column matrix with its transpose. -/
theorem multiKernelMatrix_eq_featureMatrix_mul_transpose {N n r : ℕ}
    (φ : Fin r → (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) :
    multiKernelMatrix φ x = featureMatrix φ x * (featureMatrix φ x)ᵀ := by
  ext i j
  simp [Matrix.mul_apply]

/-- Every `multiKernelMatrix φ x` is symmetric. -/
theorem isSymm_multiKernelMatrix {N n r : ℕ}
    (φ : Fin r → (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) :
    (multiKernelMatrix φ x).IsSymm := by
  ext i j
  simp [mul_comm]

/-- Every `multiKernelMatrix φ x` is positive semidefinite. -/
theorem posSemidef_multiKernelMatrix {N n r : ℕ}
    (φ : Fin r → (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) :
    (multiKernelMatrix φ x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_multiKernelMatrix φ x
  · rw [multiKernelMatrix_eq_featureMatrix_mul_transpose, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, star_trivial]
    exact Finset.sum_nonneg fun l _ ↦ mul_self_nonneg _

/-- The rank of `multiKernelMatrix φ x` is always at most `r`. -/
theorem rank_multiKernelMatrix_le {N n r : ℕ}
    (φ : Fin r → (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) :
    (multiKernelMatrix φ x).rank ≤ r := by
  rw [multiKernelMatrix_eq_featureMatrix_mul_transpose, Matrix.rank_self_mul_transpose]
  exact Matrix.rank_le_width (featureMatrix φ x)

/-- If `{φ_l(x)}_{l=1}^r` are linearly independent over `ℝ`, then the `N × r` feature column
matrix `featureMatrix φ x` has rank `r`. -/
theorem rank_featureMatrix_of_linearIndependent {N n r : ℕ}
    (φ : Fin r → (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ)
    (hlin : LinearIndependent ℝ (fun l : Fin r ↦ φ l x)) :
    (featureMatrix φ x).rank = r := by
  have hrow : (featureMatrix φ x)ᵀ.row = fun l : Fin r ↦ φ l x := rfl
  rw [← Matrix.rank_transpose (featureMatrix φ x)]
  have htr : (featureMatrix φ x)ᵀ.rank = Fintype.card (Fin r) :=
    LinearIndependent.rank_matrix (hrow ▸ hlin)
  simpa using htr

/-- If `{φ_l(x)}_{l=1}^r` in `ℝ^N` are linearly independent at `x ∈ ℝ^n`, then
`L(x) = ∑_{l=1}^r φ_l(x) φ_l(x)ᵀ` has exact rank `r`. -/
theorem rank_multiKernelMatrix_of_linearIndependent {N n r : ℕ}
    (φ : Fin r → (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ)
    (hlin : LinearIndependent ℝ (fun l : Fin r ↦ φ l x)) :
    (multiKernelMatrix φ x).rank = r := by
  rw [multiKernelMatrix_eq_featureMatrix_mul_transpose, Matrix.rank_self_mul_transpose,
    rank_featureMatrix_of_linearIndependent φ x hlin]

/-- Exact rank characterization: `multiKernelMatrix φ x` has rank `r` if and only if the `r`
feature vectors `{φ_l(x)}_{l=1}^r` are linearly independent over `ℝ`. -/
theorem rank_multiKernelMatrix_eq_iff_linearIndependent {N n r : ℕ}
    (φ : Fin r → (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) :
    (multiKernelMatrix φ x).rank = r ↔ LinearIndependent ℝ (fun l : Fin r ↦ φ l x) := by
  refine ⟨fun hrank ↦ ?_, rank_multiKernelMatrix_of_linearIndependent φ x⟩
  rw [multiKernelMatrix_eq_featureMatrix_mul_transpose, Matrix.rank_self_mul_transpose,
    Matrix.rank_eq_finrank_span_cols, col_featureMatrix] at hrank
  exact linearIndependent_iff_card_eq_finrank_span.mpr (by simpa [Set.finrank] using hrank.symm)

/-! ### Section 3.2.1: Feature Map Properties and Almost-Everywhere Linear Independence -/

private lemma tanh_eq_two_mul_sigmoid_sub_one (t : ℝ) :
    Real.tanh t = 2 * Real.sigmoid (2 * t) - 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.sigmoid_def]
  have hexp : 0 < Real.exp t := Real.exp_pos t
  have hneg2 : Real.exp (-(2 * t)) = (Real.exp t)⁻¹ * (Real.exp t)⁻¹ := by
    rw [show -(2 * t) = -t + -t by ring, Real.exp_add, Real.exp_neg]
  rw [hneg2, Real.exp_neg]
  field_simp [hexp.ne']
  ring

/-- `elu t + 1` is strictly positive for all `t ∈ ℝ`. -/
theorem elu_add_one_pos (t : ℝ) : 0 < elu t + 1 := by
  rw [elu_def]
  split_ifs with ht
  · linarith
  · linarith [Real.exp_pos t]

/-- Every coordinate of `fmmFeature₁ x` is strictly positive. -/
theorem fmmFeature₁_pos {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : 0 < fmmFeature₁ x i := by
  rw [fmmFeature₁_apply]
  exact elu_add_one_pos (x i)

/-- Every coordinate of `fmmFeature₂ x` is strictly positive. -/
theorem fmmFeature₂_pos {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : 0 < fmmFeature₂ x i := by
  rw [fmmFeature₂_apply]
  exact elu_add_one_pos (-x i)

/-- Every coordinate of `fmmFeature₃ x` lies strictly in `(-1, 1)`. -/
theorem abs_fmmFeature₃_lt_one {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    |fmmFeature₃ x i| < 1 := by
  rw [fmmFeature₃_apply, tanh_eq_two_mul_sigmoid_sub_one, abs_lt]
  have hpos := Real.sigmoid_pos (2 * x i)
  have hlt := Real.sigmoid_lt_one (2 * x i)
  constructor <;> linarith

/-- The `elu` activation has derivative `1` on `[0, ∞)` and `exp t` on `(-∞, 0)` everywhere on
`ℝ`, including at the transition point `t = 0`. -/
theorem hasDerivAt_elu (t : ℝ) : HasDerivAt elu (if 0 ≤ t then 1 else Real.exp t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hnot : ¬ (0 ≤ t) := not_le.mpr ht
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
    have heq : elu =ᶠ[𝓝 t] fun s ↦ Real.exp s - 1 := by
      filter_upwards [gt_mem_nhds ht] with s hs
      exact elu_of_neg hs
    exact ((Real.hasDerivAt_exp t).sub_const 1).congr_of_eventuallyEq heq
  · simp only [le_refl, ↓reduceIte]
    have hIci : HasDerivWithinAt elu 1 (Set.Ici 0) 0 := by
      have heq : Set.EqOn elu id (Set.Ici 0) := fun s hs ↦ elu_of_nonneg hs
      exact (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).congr heq (elu_of_nonneg le_rfl)
    have hIio : HasDerivWithinAt elu 1 (Set.Iio 0) 0 := by
      have heq : Set.EqOn elu (fun s ↦ Real.exp s - 1) (Set.Iio 0) := fun s hs ↦ elu_of_neg hs
      have hexp0 : HasDerivWithinAt (fun s : ℝ ↦ Real.exp s - 1) 1 (Set.Iio 0) 0 := by
        simpa using ((Real.hasDerivAt_exp 0).sub_const 1).hasDerivWithinAt (s := Set.Iio 0)
      exact hexp0.congr heq (by simp)
    have hunion := hIci.union hIio
    rwa [Set.Ici_union_Iio, hasDerivWithinAt_univ] at hunion
  · have hle : 0 ≤ t := ht.le
    rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
    have heq : elu =ᶠ[𝓝 t] id := by
      filter_upwards [lt_mem_nhds ht] with s hs
      exact elu_of_nonneg hs.le
    exact (hasDerivAt_id t).congr_of_eventuallyEq heq

/-- The `elu` activation is continuous on `ℝ`. -/
theorem continuous_elu : Continuous elu :=
  Differentiable.continuous (𝕜 := ℝ) fun t ↦ (hasDerivAt_elu t).differentiableAt

/-- The `elu` activation is continuously differentiable (`C¹`) on `ℝ`. -/
theorem contDiff_one_elu : ContDiff ℝ 1 elu := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_elu t).differentiableAt, ?_⟩
  have hderiv : deriv elu = fun t ↦ Real.exp (min t 0) := by
    ext t
    rw [(hasDerivAt_elu t).deriv]
    split_ifs with ht
    · rw [min_eq_right ht, Real.exp_zero]
    · rw [min_eq_left (le_of_not_ge ht)]
  rw [hderiv]
  exact Real.continuous_exp.comp (continuous_id.min continuous_const)

/-- Applying `fmmFeature₁` row-wise to query and key matrices produces a strictly row-stochastic
single-kernel attention matrix. -/
theorem sum_singleKernelAttentionMatrix_fmmFeature₁ {N D : ℕ} [NeZero D]
    (Q K : Matrix (Fin N) (Fin D) ℝ) (i : Fin N) :
    ∑ j : Fin N,
      singleKernelAttentionMatrix
        (Matrix.of fun i' ↦ fmmFeature₁ (Q i'))
        (Matrix.of fun j' ↦ fmmFeature₁ (K j')) i j = 1 :=
  sum_singleKernelAttentionMatrix_of_pos
    (fun i' m ↦ fmmFeature₁_pos (Q i') m) (fun j' m ↦ fmmFeature₁_pos (K j') m) i

/-- Applying `fmmFeature₂` row-wise to query and key matrices produces a strictly row-stochastic
single-kernel attention matrix. -/
theorem sum_singleKernelAttentionMatrix_fmmFeature₂ {N D : ℕ} [NeZero D]
    (Q K : Matrix (Fin N) (Fin D) ℝ) (i : Fin N) :
    ∑ j : Fin N,
      singleKernelAttentionMatrix
        (Matrix.of fun i' ↦ fmmFeature₂ (Q i'))
        (Matrix.of fun j' ↦ fmmFeature₂ (K j')) i j = 1 :=
  sum_singleKernelAttentionMatrix_of_pos
    (fun i' m ↦ fmmFeature₂_pos (Q i') m) (fun j' m ↦ fmmFeature₂_pos (K j') m) i

/-- For `N < 3`, the three FMMformer feature vectors `φ₁(x), φ₂(x), φ₃(x) ∈ ℝ^N` cannot be
linearly independent at any `x`. -/
theorem not_linearIndependent_fmmFeatureFamily_of_lt_three {N : ℕ} (hN : N < 3)
    (x : Fin N → ℝ) :
    ¬ LinearIndependent ℝ (fun l : Fin 3 ↦ fmmFeatureFamily l x) := by
  intro hlin
  have hcard := hlin.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  omega

private noncomputable def ψ₁ (t : ℝ) : ℝ := elu t + 1
private noncomputable def ψ₂ (t : ℝ) : ℝ := elu (-t) + 1
private noncomputable def ψ₃ (t : ℝ) : ℝ := Real.tanh t

private noncomputable def featureDet3 (a b c : ℝ) : ℝ :=
  (ψ₁ a * ψ₂ b - ψ₂ a * ψ₁ b) * ψ₃ c -
    (ψ₁ a * ψ₃ b - ψ₃ a * ψ₁ b) * ψ₂ c +
    (ψ₂ a * ψ₃ b - ψ₃ a * ψ₂ b) * ψ₁ c

private lemma linearIndependent_fmmFeatureFamily_of_featureDet3_ne_zero {N : ℕ}
    {x : Fin N → ℝ} (i₀ i₁ i₂ : Fin N)
    (hdet : featureDet3 (x i₀) (x i₁) (x i₂) ≠ 0) :
    LinearIndependent ℝ (fun l : Fin 3 ↦ fmmFeatureFamily l x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have rowEq (idx : Fin N) :
      c 0 * ψ₁ (x idx) + c 1 * ψ₂ (x idx) + c 2 * ψ₃ (x idx) = 0 := by
    have hidx := congr_fun hc idx
    simpa [Fin.sum_univ_three, ψ₁, ψ₂, ψ₃] using hidx
  have r0 := rowEq i₀
  have r1 := rowEq i₁
  have r2 := rowEq i₂
  have hc0 : c 0 * featureDet3 (x i₀) (x i₁) (x i₂) = 0 := by
    dsimp [featureDet3]
    linear_combination
      (ψ₂ (x i₁) * ψ₃ (x i₂) - ψ₃ (x i₁) * ψ₂ (x i₂)) * r0 -
      (ψ₂ (x i₀) * ψ₃ (x i₂) - ψ₃ (x i₀) * ψ₂ (x i₂)) * r1 +
      (ψ₂ (x i₀) * ψ₃ (x i₁) - ψ₃ (x i₀) * ψ₂ (x i₁)) * r2
  have hc1 : c 1 * featureDet3 (x i₀) (x i₁) (x i₂) = 0 := by
    dsimp [featureDet3]
    linear_combination
      -(ψ₁ (x i₁) * ψ₃ (x i₂) - ψ₃ (x i₁) * ψ₁ (x i₂)) * r0 +
      (ψ₁ (x i₀) * ψ₃ (x i₂) - ψ₃ (x i₀) * ψ₁ (x i₂)) * r1 -
      (ψ₁ (x i₀) * ψ₃ (x i₁) - ψ₃ (x i₀) * ψ₁ (x i₁)) * r2
  have hc2 : c 2 * featureDet3 (x i₀) (x i₁) (x i₂) = 0 := by
    dsimp [featureDet3]
    linear_combination
      (ψ₁ (x i₁) * ψ₂ (x i₂) - ψ₂ (x i₁) * ψ₁ (x i₂)) * r0 -
      (ψ₁ (x i₀) * ψ₂ (x i₂) - ψ₂ (x i₀) * ψ₁ (x i₂)) * r1 +
      (ψ₁ (x i₀) * ψ₂ (x i₁) - ψ₂ (x i₀) * ψ₁ (x i₁)) * r2
  have c0z : c 0 = 0 := (mul_eq_zero.mp hc0).resolve_right hdet
  have c1z : c 1 = 0 := (mul_eq_zero.mp hc1).resolve_right hdet
  have c2z : c 2 = 0 := (mul_eq_zero.mp hc2).resolve_right hdet
  intro l
  fin_cases l <;> simp [c0z, c1z, c2z]

/-- Canonical explicit input vector `(0, 1, 4, 4, ...)` in `ℝ^N` witnessing linear independence of
`(φ₁(x), φ₂(x), φ₃(x))` for every `N ≥ 3`. -/
def canonicalFeatureInput (N : ℕ) : Fin N → ℝ :=
  fun i ↦ if i.1 = 0 then 0 else if i.1 = 1 then 1 else 4

theorem canonicalFeatureInput_def (N : ℕ) :
    canonicalFeatureInput N = fun i ↦ if i.1 = 0 then 0 else if i.1 = 1 then 1 else 4 := by
  rfl

@[simp]
theorem canonicalFeatureInput_apply (N : ℕ) (i : Fin N) :
    canonicalFeatureInput N i = if i.1 = 0 then 0 else if i.1 = 1 then 1 else 4 := by
  rfl

/-- For every `N ≥ 3`, `fmmFeatureFamily` evaluated at `canonicalFeatureInput N` is linearly
independent over `ℝ`. -/
theorem linearIndependent_fmmFeatureFamily_canonicalFeatureInput {N : ℕ} (hN : 3 ≤ N) :
    LinearIndependent ℝ (fun l : Fin 3 ↦ fmmFeatureFamily l (canonicalFeatureInput N)) := by
  refine linearIndependent_fmmFeatureFamily_of_featureDet3_ne_zero
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ?_
  have hexp1_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp4_lt : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have htanh1_ge : (1 : ℝ) / 2 ≤ Real.tanh 1 := by
    rw [tanh_eq_two_mul_sigmoid_sub_one, Real.sigmoid_def]
    have h3 : (3 : ℝ) ≤ Real.exp (2 * 1) := by linarith [Real.add_one_le_exp (2 * (1 : ℝ))]
    have hle : Real.exp (-(2 * (1 : ℝ))) ≤ 1 / 3 := by
      rw [Real.exp_neg]
      exact ((inv_le_inv₀ (by positivity) (by norm_num)).mpr h3).trans_eq (by norm_num)
    have hpos : 0 < 1 + Real.exp (-(2 * (1 : ℝ))) := by positivity
    have h43 : 1 + Real.exp (-(2 * (1 : ℝ))) ≤ 4 / 3 := by linarith
    have hinv : (3 : ℝ) / 4 ≤ (1 + Real.exp (-(2 * (1 : ℝ))))⁻¹ :=
      (by norm_num : (3 : ℝ) / 4 = (4 / 3)⁻¹).trans_le ((inv_le_inv₀ (by norm_num) hpos).mpr h43)
    linarith
  have htanh4_lt : Real.tanh 4 < 1 := by
    simpa using (abs_lt.mp (abs_fmmFeature₃_lt_one (fun _ : Fin 1 ↦ (4 : ℝ)) 0)).2
  have htanh4_pos : 0 < Real.tanh 4 := by
    rw [tanh_eq_two_mul_sigmoid_sub_one, Real.sigmoid_def]
    have hlt : Real.exp (-(2 * (4 : ℝ))) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hpos : 0 < 1 + Real.exp (-(2 * (4 : ℝ))) := by positivity
    have h2 : 1 + Real.exp (-(2 * (4 : ℝ))) < 2 := by linarith
    have hinv : (1 : ℝ) / 2 < (1 + Real.exp (-(2 * (4 : ℝ))))⁻¹ :=
      (by norm_num : (1 : ℝ) / 2 = 2⁻¹).trans_lt ((inv_lt_inv₀ (by norm_num) hpos).mpr h2)
    linarith
  have hval : featureDet3 (canonicalFeatureInput N ⟨0, by omega⟩)
      (canonicalFeatureInput N ⟨1, by omega⟩)
      (canonicalFeatureInput N ⟨2, by omega⟩) =
      (5 - Real.exp (-4)) * Real.tanh 1 - (2 - Real.exp (-1)) * Real.tanh 4 := by
    simp only [featureDet3, ψ₁, ψ₂, ψ₃, canonicalFeatureInput_apply, ↓reduceIte,
      one_ne_zero, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      neg_zero, elu_of_nonneg (le_refl (0 : ℝ)), elu_of_nonneg zero_le_one,
      elu_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      elu_of_neg (by norm_num : (-1 : ℝ) < 0),
      elu_of_neg (by norm_num : (-4 : ℝ) < 0), Real.tanh_zero]
    ring
  rw [hval]
  have hleft : (2 - Real.exp (-1)) * Real.tanh 4 < 2 := by nlinarith
  have hright : 2 < (5 - Real.exp (-4)) * Real.tanh 1 := by nlinarith
  linarith

/-- For every `N ≥ 3`, `multiKernelMatrix fmmFeatureFamily (canonicalFeatureInput N)` has exact
rank `3`. -/
theorem rank_multiKernelMatrix_fmmFeatureFamily_canonicalFeatureInput {N : ℕ} (hN : 3 ≤ N) :
    (multiKernelMatrix fmmFeatureFamily (canonicalFeatureInput N)).rank = 3 :=
  rank_multiKernelMatrix_of_linearIndependent fmmFeatureFamily (canonicalFeatureInput N)
    (linearIndependent_fmmFeatureFamily_canonicalFeatureInput hN)

private lemma tendsto_tanh_atTop : Filter.Tendsto Real.tanh Filter.atTop (𝓝 1) := by
  have heq : Real.tanh = fun t : ℝ ↦ 2 * Real.sigmoid (2 * t) - 1 :=
    funext tanh_eq_two_mul_sigmoid_sub_one
  rw [heq]
  have hmul : Filter.Tendsto (fun t : ℝ ↦ 2 * t) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop zero_lt_two
  have hsig := ((Real.tendsto_sigmoid_atTop.comp hmul).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at hsig
  exact hsig

private lemma analyticAt_tanh (t : ℝ) : AnalyticAt ℝ Real.tanh t := by
  have heq : Real.tanh = fun s : ℝ ↦ 2 * Real.sigmoid (2 * s) - 1 :=
    funext tanh_eq_two_mul_sigmoid_sub_one
  rw [heq]
  exact (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).sigmoid')).sub
    analyticAt_const

private lemma countable_of_isolated_real {Z : Set ℝ}
    (hiso : ∀ z ∈ Z, ∃ ε > 0, ∀ w ∈ Z, |w - z| < ε → w = z) :
    Set.Countable Z := by
  choose ε hε_pos hε using fun z : Z ↦ hiso z.1 z.2
  choose q₁ hq₁_gt hq₁_lt using fun z : Z ↦
    exists_rat_btwn (by linarith [hε_pos z] : z.1 - ε z / 2 < z.1)
  choose q₂ hq₂_gt hq₂_lt using fun z : Z ↦
    exists_rat_btwn (by linarith [hε_pos z] : z.1 < z.1 + ε z / 2)
  have hinj : Function.Injective (fun z : Z ↦ (q₁ z, q₂ z)) := by
    intro z w hzw
    have h1 : (q₁ w : ℝ) = (q₁ z : ℝ) := by rw [(Prod.mk.inj hzw).1]
    have h2 : (q₂ w : ℝ) = (q₂ z : ℝ) := by rw [(Prod.mk.inj hzw).2]
    have hw1 := hq₁_lt w
    have hw2 := hq₂_gt w
    have hz1 := hq₁_gt z
    have hz2 := hq₂_lt z
    have hdist : |w.1 - z.1| < ε z := by
      rw [abs_lt]
      constructor <;> linarith
    exact Subtype.ext (hε z w.1 w.2 hdist).symm
  exact Set.countable_coe_iff.mp hinj.countable

private lemma countable_zeros_Ioi_of_not_all_zero {c₁ c₂ c₃ : ℝ}
    (hne : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) :
    Set.Countable {t : ℝ | 0 < t ∧ c₁ * (t + 1) + c₂ * Real.exp (-t) + c₃ * Real.tanh t = 0} := by
  let F : ℝ → ℝ := fun t ↦ c₁ * (t + 1) + c₂ * Real.exp (-t) + c₃ * Real.tanh t
  have hF_an : AnalyticOnNhd ℝ F (Set.Ioi 0) := by
    intro t _
    have hexp : AnalyticAt ℝ (fun s : ℝ ↦ Real.exp (-s)) t := by fun_prop
    exact ((analyticAt_const.mul (analyticAt_id.add analyticAt_const)).add
      (analyticAt_const.mul hexp)).add (analyticAt_const.mul (analyticAt_tanh t))
  have hF_not_zero : ¬ Set.EqOn F 0 (Set.Ioi 0) := by
    intro hzero
    have hexp_lim : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
    have hexp_shift : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(t + 1))) Filter.atTop (𝓝 0) :=
      hexp_lim.comp (Filter.tendsto_atTop_add_const_right Filter.atTop 1 Filter.tendsto_id)
    have htanh_shift : Filter.Tendsto (fun t : ℝ ↦ Real.tanh (t + 1)) Filter.atTop (𝓝 1) :=
      tendsto_tanh_atTop.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop 1 Filter.tendsto_id)
    have hdiff_lim : Filter.Tendsto (fun t : ℝ ↦ F (t + 1) - F t) Filter.atTop (𝓝 c₁) := by
      have hrewrite : (fun t : ℝ ↦ F (t + 1) - F t) =
          fun t ↦ c₁ + c₂ * (Real.exp (-(t + 1)) - Real.exp (-t)) +
            c₃ * (Real.tanh (t + 1) - Real.tanh t) := by
        ext t
        dsimp [F]
        ring
      rw [hrewrite]
      simpa using ((tendsto_const_nhds.add
        ((hexp_shift.sub hexp_lim).const_mul c₂)).add
        ((htanh_shift.sub tendsto_tanh_atTop).const_mul c₃))
    have hdiff_ev : (fun t : ℝ ↦ F (t + 1) - F t) =ᶠ[Filter.atTop] 0 := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have ht1 : (0 : ℝ) < t + 1 := by linarith
      have hz1 : F (t + 1) = 0 := hzero ht1
      have hz0 : F t = 0 := hzero ht
      simp [hz1, hz0]
    have hc₁ : c₁ = 0 := tendsto_nhds_unique hdiff_lim (tendsto_const_nhds.congr' hdiff_ev.symm)
    have hF_lim : Filter.Tendsto F Filter.atTop (𝓝 c₃) := by
      have hrewrite : F = fun t : ℝ ↦ c₂ * Real.exp (-t) + c₃ * Real.tanh t := by
        ext t
        simp [F, hc₁]
      rw [hrewrite]
      simpa using (hexp_lim.const_mul c₂).add (tendsto_tanh_atTop.const_mul c₃)
    have hF_ev : F =ᶠ[Filter.atTop] 0 := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      exact hzero ht
    have hc₃ : c₃ = 0 := tendsto_nhds_unique hF_lim (tendsto_const_nhds.congr' hF_ev.symm)
    have h1 : F 1 = 0 := hzero zero_lt_one
    simp only [F, hc₁, hc₃, zero_mul, zero_add, add_zero] at h1
    have hc₂ : c₂ = 0 := (mul_eq_zero.mp h1).resolve_right (Real.exp_pos (-1)).ne'
    rcases hne with h | h | h <;> exact h (by assumption)
  refine countable_of_isolated_real fun z ⟨hz_pos, _⟩ ↦ ?_
  have hne_ev : ∀ᶠ w in 𝓝[≠] z, F w ≠ 0 := by
    by_contra hfreq
    rw [Filter.not_eventually] at hfreq
    push Not at hfreq
    exact hF_not_zero (hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_Ioi hz_pos hfreq)
  rw [eventually_nhdsWithin_iff] at hne_ev
  rcases Metric.eventually_nhds_iff.mp hne_ev with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, fun w ⟨_, hw_zero⟩ hdist ↦ ?_⟩
  by_contra hwz
  exact hball (by simpa [Real.dist_eq] using hdist) hwz hw_zero

private lemma countable_scalar_feature_zeros {c₁ c₂ c₃ : ℝ}
    (hne : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) :
    Set.Countable {t : ℝ | c₁ * ψ₁ t + c₂ * ψ₂ t + c₃ * ψ₃ t = 0} := by
  let Zpos := {t : ℝ | 0 < t ∧ c₁ * (t + 1) + c₂ * Real.exp (-t) + c₃ * Real.tanh t = 0}
  let Zneg := Neg.neg '' {u : ℝ | 0 < u ∧
    c₂ * (u + 1) + c₁ * Real.exp (-u) + (-c₃) * Real.tanh u = 0}
  have hpos : Set.Countable Zpos := countable_zeros_Ioi_of_not_all_zero hne
  have hne' : c₂ ≠ 0 ∨ c₁ ≠ 0 ∨ -c₃ ≠ 0 := by
    rcases hne with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (neg_ne_zero.mpr h))
  have hneg : Set.Countable Zneg := (countable_zeros_Ioi_of_not_all_zero hne').image Neg.neg
  refine ((hpos.union hneg).union (Set.countable_singleton 0)).mono ?_
  intro t ht
  dsimp at ht
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · left; right
    refine ⟨-t, ⟨neg_pos.mpr ht_neg, ?_⟩, neg_neg t⟩
    have h1 : ψ₁ t = Real.exp t := by simp [ψ₁, elu_of_neg ht_neg]
    have h2 : ψ₂ t = -t + 1 := by simp [ψ₂, elu_of_nonneg (neg_nonneg.mpr ht_neg.le)]
    have h3 : ψ₃ t = -Real.tanh (-t) := by simp [ψ₃, Real.tanh_neg]
    rw [h1, h2, h3] at ht
    rw [neg_neg]
    linarith
  · right; exact Set.mem_singleton 0
  · left; left
    refine ⟨ht_pos, ?_⟩
    have h1 : ψ₁ t = t + 1 := by simp [ψ₁, elu_of_nonneg ht_pos.le]
    have h2 : ψ₂ t = Real.exp (-t) := by
      simp [ψ₂, elu_of_neg (neg_lt_zero.mpr ht_pos)]
    rw [h1, h2] at ht
    simpa [ψ₃] using ht

private lemma continuous_ψ₁ : Continuous ψ₁ := continuous_elu.add continuous_const
private lemma continuous_ψ₂ : Continuous ψ₂ :=
  (continuous_elu.comp continuous_neg).add continuous_const
private lemma continuous_ψ₃ : Continuous ψ₃ := by
  have heq : ψ₃ = fun t : ℝ ↦ 2 * Real.sigmoid (2 * t) - 1 :=
    funext tanh_eq_two_mul_sigmoid_sub_one
  rw [heq]
  exact (continuous_const.mul (continuous_sigmoid.comp
    (continuous_const.mul continuous_id))).sub continuous_const

private lemma volume_zero_of_countable_slice {N : ℕ} (i : Fin N)
    {E : Set (Fin N → ℝ)} (hE : MeasurableSet E)
    (hslice : ∀ x : Fin N → ℝ, Set.Countable {t : ℝ | Function.update x i t ∈ E}) :
    MeasureTheory.volume E = 0 := by
  let μ : Fin N → MeasureTheory.Measure ℝ := fun _ ↦ MeasureTheory.volume
  have hvol : (MeasureTheory.volume : MeasureTheory.Measure (Fin N → ℝ)) =
      MeasureTheory.Measure.pi μ := rfl
  rw [hvol, ← MeasureTheory.lintegral_indicator_one hE]
  have hmarg : MeasureTheory.lmarginal μ {i} (E.indicator 1) =
      MeasureTheory.lmarginal μ {i} 0 := by
    ext x
    rw [MeasureTheory.lmarginal_singleton, MeasureTheory.lmarginal_singleton]
    simp only [Pi.zero_apply, MeasureTheory.lintegral_zero]
    let Sx : Set ℝ := {t : ℝ | Function.update x i t ∈ E}
    have hind : (fun t : ℝ ↦ E.indicator (1 : (Fin N → ℝ) → ENNReal) (Function.update x i t)) =
        Sx.indicator 1 := by
      ext t
      by_cases ht : Function.update x i t ∈ E <;> simp [Sx, ht]
    rw [hind, MeasureTheory.lintegral_indicator_one (hslice x).measurableSet]
    exact (hslice x).measure_zero MeasureTheory.volume
  have hlin := MeasureTheory.lintegral_eq_of_lmarginal_eq {i}
    (measurable_one.indicator hE) measurable_zero hmarg
  simpa using hlin

/-- For every sequence length `N ≥ 3`, the three FMMformer feature vectors
`φ₁(x), φ₂(x), φ₃(x) ∈ ℝ^N` are linearly independent for Lebesgue-almost-every `x ∈ ℝ^N`. -/
theorem ae_linearIndependent_fmmFeatureFamily {N : ℕ} (hN : 3 ≤ N) :
    ∀ᵐ (x : Fin N → ℝ) ∂MeasureTheory.volume,
      LinearIndependent ℝ (fun l : Fin 3 ↦ fmmFeatureFamily l x) := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  let i₂ : Fin N := ⟨2, by omega⟩
  have h01 : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₂ ≠ i₀ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₂ ≠ i₁ := by simp [i₁, i₂, Fin.ext_iff]
  let minor12 : (Fin N → ℝ) → ℝ := fun x ↦ ψ₁ (x i₀) * ψ₂ (x i₁) - ψ₂ (x i₀) * ψ₁ (x i₁)
  let detFn : (Fin N → ℝ) → ℝ := fun x ↦ featureDet3 (x i₀) (x i₁) (x i₂)
  have hc1 (k : Fin N) : Continuous fun x : Fin N → ℝ ↦ ψ₁ (x k) :=
    continuous_ψ₁.comp (continuous_apply k)
  have hc2 (k : Fin N) : Continuous fun x : Fin N → ℝ ↦ ψ₂ (x k) :=
    continuous_ψ₂.comp (continuous_apply k)
  have hc3 (k : Fin N) : Continuous fun x : Fin N → ℝ ↦ ψ₃ (x k) :=
    continuous_ψ₃.comp (continuous_apply k)
  have hcont_m12 : Continuous minor12 := ((hc1 i₀).mul (hc2 i₁)).sub ((hc2 i₀).mul (hc1 i₁))
  have hcont_det : Continuous detFn :=
    ((((hc1 i₀).mul (hc2 i₁)).sub ((hc2 i₀).mul (hc1 i₁))).mul (hc3 i₂)).sub
      ((((hc1 i₀).mul (hc3 i₁)).sub ((hc3 i₀).mul (hc1 i₁))).mul (hc2 i₂)) |>.add
      ((((hc2 i₀).mul (hc3 i₁)).sub ((hc3 i₀).mul (hc2 i₁))).mul (hc1 i₂))
  let E₁ : Set (Fin N → ℝ) := {x | minor12 x = 0}
  let E₂ : Set (Fin N → ℝ) := {x | minor12 x ≠ 0 ∧ detFn x = 0}
  have hE₁_meas : MeasurableSet E₁ :=
    (isClosed_eq hcont_m12 continuous_const).measurableSet
  have hE₂_meas : MeasurableSet E₂ :=
    (isOpen_ne_fun hcont_m12 continuous_const).measurableSet.inter
      (isClosed_eq hcont_det continuous_const).measurableSet
  have hvol₁ : MeasureTheory.volume E₁ = 0 := by
    refine volume_zero_of_countable_slice i₁ hE₁_meas fun x ↦ ?_
    refine (countable_scalar_feature_zeros (c₁ := -ψ₂ (x i₀)) (c₂ := ψ₁ (x i₀)) (c₃ := 0)
      (Or.inr (Or.inl (elu_add_one_pos (x i₀)).ne'))).mono ?_
    intro t ht
    dsimp [E₁, minor12] at ht ⊢
    rw [Function.update_self, Function.update_of_ne h01.symm] at ht
    linarith
  have hvol₂ : MeasureTheory.volume E₂ = 0 := by
    refine volume_zero_of_countable_slice i₂ hE₂_meas fun x ↦ ?_
    by_cases hm : minor12 x = 0
    · refine Set.Countable.mono ?_ Set.countable_empty
      intro t ht
      dsimp [E₂, minor12] at ht
      rw [Function.update_of_ne h02.symm, Function.update_of_ne h12.symm] at ht
      exact ht.1 hm
    · refine (countable_scalar_feature_zeros
        (c₁ := ψ₂ (x i₀) * ψ₃ (x i₁) - ψ₃ (x i₀) * ψ₂ (x i₁))
        (c₂ := -(ψ₁ (x i₀) * ψ₃ (x i₁) - ψ₃ (x i₀) * ψ₁ (x i₁)))
        (c₃ := minor12 x)
        (Or.inr (Or.inr hm))).mono ?_
      intro t ht
      have ht2 := ht.2
      dsimp [E₂, detFn, featureDet3, minor12] at ht2 ⊢
      rw [Function.update_self, Function.update_of_ne h02.symm,
        Function.update_of_ne h12.symm] at ht2
      linarith
  have hsub : {x : Fin N → ℝ | ¬ LinearIndependent ℝ (fun l : Fin 3 ↦ fmmFeatureFamily l x)} ⊆
      E₁ ∪ E₂ := by
    intro x hx
    by_cases hm : minor12 x = 0
    · exact Or.inl hm
    · exact Or.inr ⟨hm, not_ne_iff.mp fun hdet ↦
        hx (linearIndependent_fmmFeatureFamily_of_featureDet3_ne_zero i₀ i₁ i₂ hdet)⟩
  rw [MeasureTheory.ae_iff]
  exact MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_union_null hvol₁ hvol₂)

/-- For every `N ≥ 3`, the FMMformer multi-kernel matrix `multiKernelMatrix fmmFeatureFamily x`
has exact rank `3` for Lebesgue-almost-every `x ∈ ℝ^N`. -/
theorem ae_rank_multiKernelMatrix_fmmFeatureFamily {N : ℕ} (hN : 3 ≤ N) :
    ∀ᵐ (x : Fin N → ℝ) ∂MeasureTheory.volume,
      (multiKernelMatrix fmmFeatureFamily x).rank = 3 :=
  (ae_linearIndependent_fmmFeatureFamily hN).mono fun x hx ↦
    rank_multiKernelMatrix_of_linearIndependent fmmFeatureFamily x hx

/-! ### Section 3.3 & Appendix C: Sigmoid-Blended Near-Field and Far-Field Attention -/

/-- Every sigmoid blending weight `Real.sigmoid θ` lies strictly in `(0, 1)`. -/
theorem sigmoid_blending_weight_mem_Ioo (θ : ℝ) :
    Real.sigmoid θ ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos θ, Real.sigmoid_lt_one θ⟩

/-- Sigmoid-blended FMMformer attention expands into positively weighted near-field and far-field
products `sigmoid(θ₁) • (D_mat * V) + sigmoid(θ₂) • (L_mat * V)`. -/
theorem sigmoidBlendedAttention_eq_smul_add {N D_v : ℕ} (θ₁ θ₂ : ℝ)
    (D_mat L_mat : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    sigmoidBlendedAttention θ₁ θ₂ D_mat L_mat V =
      Real.sigmoid θ₁ • (D_mat * V) + Real.sigmoid θ₂ • (L_mat * V) := by
  rw [sigmoidBlendedAttention_def, blendedAttention_eq_smul_add]

/-- Under the zero/one parameter initialization `θ₁ = 0` and `θ₂ = 1`, the near-field blending
weight equals `1 / 2` and the far-field weight equals `Real.sigmoid 1 > 1 / 2`. -/
theorem sigmoidBlendedAttention_zero_one {N D_v : ℕ}
    (D_mat L_mat : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    sigmoidBlendedAttention 0 1 D_mat L_mat V =
      (1 / 2 : ℝ) • (D_mat * V) + Real.sigmoid 1 • (L_mat * V) := by
  rw [sigmoidBlendedAttention_eq_smul_add, Real.sigmoid_zero, one_div]

/-- At initialization `(θ₁, θ₂) = (0, 1)`, the far-field sigmoid weight strictly dominates the
near-field sigmoid weight `1 / 2`. -/
theorem half_lt_sigmoid_one : (1 / 2 : ℝ) < Real.sigmoid 1 := by
  rw [one_div, ← Real.sigmoid_zero]
  exact Real.sigmoid_lt zero_lt_one

end Papers.arxiv_2108_02347
