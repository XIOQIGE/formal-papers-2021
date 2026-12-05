module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Cole, Steve Kirkland, "Clusters in
   Markov chains via singular vectors of Laplacian matrices", arXiv:2108.12658 (arXiv:2108.12658v1),
   https://arxiv.org/abs/2108.12658, DOI: https://doi.org/10.1016/j.laa.2022.11.015. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SubmatrixNorms
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2108_12658.Defs

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# The Dangling Node Fix: Norm Optimality, Perturbation Non-Blowup, and Nested Iteration

Formalizes Section 2.6 ("The dangling node fix") of Sam Cole and Steve Kirkland, *"Clusters in
Markov chains via singular vectors of Laplacian matrices"* (`arXiv:2108.12658v1`), under standard
Lean axioms:

1. **Closest stochastic approximation (`prop:dang`)**: for every row-substochastic matrix `T` and
   every row-stochastic matrix `S` on the same finite state space, `dnf T` minimizes the distance
   `T - S` simultaneously in `Matrix.maxRowL1Norm` (`‖·‖_∞`), the Euclidean spectral operator norm
   (`Matrix.Norms.L2Operator`), and the Frobenius norm (`Matrix.Norms.Frobenius`).
2. **Principal-submatrix perturbation non-blowup (`thm:noblowup`)**: if `T₀` and `T` are
   row-stochastic and the principal submatrix `T₀[S]` along an injective index map `f : κ → ι` is
   also row-stochastic, then `dnf(T[S]) - T₀[S] = (T - T₀)[S] * consensusProjMatrix κ`, and its
   spectral, Frobenius, and maximum-row-`ℓ¹` norms are all bounded above by those of `T - T₀`.
3. **Direct-sum perturbation corollary (`cor:noblowup`)**: for a row-stochastic perturbation
   `T = blockDiagonal' B + x • E` of a direct sum of row-stochastic blocks `B c` and any cluster
   union `S = {u : Σ c, β c // u.1 ∈ ℐ}`, `dnf(T[S]) = T₀[S] + x • (E[S] * consensusProjMatrix S)`
   with non-blowing-up perturbation norms.
4. **Iterated nested principal submatrices**: applying `dnf` to a principal submatrix and then
   restricting to a further principal submatrix and applying `dnf` again equals applying `dnf`
   directly to the composed principal submatrix.

## Main declarations

- `dnf_maxRowL1Norm_le`, `dnf_l2_opNorm_le`, `dnf_frobenius_norm_le`, `dnf_closest_rowStochastic`
- `dnf_submatrix_sub_eq`, `dnf_submatrix_l2_opNorm_le`, `dnf_submatrix_frobenius_norm_le`,
  `dnf_submatrix_maxRowL1Norm_le`, `dnf_submatrix_norm_bounds`
- `blockDiagonal'_mem_rowStochastic`, `blockDiagonal'_submatrix_mem_rowStochastic`,
  `dnf_blockDiagonal'_add_smul_submatrix`,
  `blockDiagonal'_submatrix_mul_consensusProjMatrix_l2_opNorm_le`,
  `blockDiagonal'_submatrix_mul_consensusProjMatrix_frobenius_norm_le`,
  `blockDiagonal'_submatrix_mul_consensusProjMatrix_maxRowL1Norm_le`,
  `blockDiagonal'_submatrix_mul_consensusProjMatrix_maxRowL1Norm_le_of_rowSum_zero`,
  `exists_dnf_blockDiagonal'_add_smul_submatrix`
- `dnf_submatrix_dnf_submatrix`, `dnf_submatrix_inclusion`

## Source correspondence

- `paper.tex` (`arXiv:2108.12658v1`), Section 2.6
  (`\label{subsec:dnf}`, L769–849):
  - Proposition (`\label{prop:dang}`, L775–791): `dnf_maxRowL1Norm_le`, `dnf_l2_opNorm_le`,
    `dnf_frobenius_norm_le`, `dnf_closest_rowStochastic`.
  - Lemma (`\label{thm:noblowup}`, L796–817): `dnf_submatrix_sub_eq`,
    `dnf_submatrix_l2_opNorm_le`, `dnf_submatrix_frobenius_norm_le`,
    `dnf_submatrix_maxRowL1Norm_le`, `dnf_submatrix_norm_bounds`.
  - Theorem (`\label{cor:noblowup}`, L821–827): `dnf_blockDiagonal'_add_smul_submatrix`,
    `blockDiagonal'_submatrix_mul_consensusProjMatrix_l2_opNorm_le`,
    `blockDiagonal'_submatrix_mul_consensusProjMatrix_frobenius_norm_le`,
    `blockDiagonal'_submatrix_mul_consensusProjMatrix_maxRowL1Norm_le`,
    `blockDiagonal'_submatrix_mul_consensusProjMatrix_maxRowL1Norm_le_of_rowSum_zero`,
    `exists_dnf_blockDiagonal'_add_smul_submatrix`.
  - Nested DNF Remark (L830–849): `dnf_submatrix_dnf_submatrix`, `dnf_submatrix_inclusion`.

## Formalization Notes

None in this section; see `README.md#formalization-notes` for discrepancies in Sections 2.3–2.5
and Appendix A.
-/

public section

namespace Papers.arxiv_2108_12658

open scoped Matrix InnerProductSpace

/-! ### 1. Closest Stochastic Matrix Optimality of the Dangling Node Fix -/

section OptimalityHelpers

private lemma self_sub_dnf_eq_sub_mul_completeConsensus {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) {S : Matrix ι ι ℝ} (hS : S ∈ Matrix.rowStochastic ℝ ι) :
    T - dnf T = (T - S) * Matrix.completeConsensus ι := by
  ext i j
  simp only [Matrix.sub_apply, dnf_apply, Matrix.mul_apply, Matrix.completeConsensus_apply,
    ← Finset.sum_mul, Finset.sum_sub_distrib, Matrix.sum_row_of_mem_rowStochastic hS i]
  ring

private lemma mul_completeConsensus_eq_vecMulVec {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) :
    A * Matrix.completeConsensus ι =
      Matrix.vecMulVec (A *ᵥ Matrix.consensusUnitVec ι) (Matrix.consensusUnitVec ι) := by
  classical
  have hcc : Matrix.completeConsensus ι =
      Matrix.vecMulVec (Matrix.consensusUnitVec ι) (Matrix.consensusUnitVec ι) := by
    rw [Matrix.completeConsensus_eq_one_sub_consensusProjMatrix,
      Matrix.consensusProjMatrix_eq_one_sub_vecMulVec, sub_sub_cancel]
  rw [hcc]
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, mul_assoc]

end OptimalityHelpers

/-- For any row-substochastic matrix `T` and any row-stochastic matrix `S`, the dangling node fix
`dnf T` minimizes the maximum row `ℓ¹` distance (`‖·‖_∞`) to `T`:
`Matrix.maxRowL1Norm (T - dnf T) ≤ Matrix.maxRowL1Norm (T - S)`. -/
theorem dnf_maxRowL1Norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T S : Matrix ι ι ℝ} (hT : T.IsRowSubstochastic) (hS : S ∈ Matrix.rowStochastic ℝ ι) :
    Matrix.maxRowL1Norm (T - dnf T) ≤ Matrix.maxRowL1Norm (T - S) := by
  refine (Matrix.maxRowL1Norm_le_iff _).mpr ⟨Matrix.maxRowL1Norm_nonneg _, fun i ↦ ?_⟩
  have _ : Nonempty ι := ⟨i⟩
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : 0 ≤ 1 - ∑ k : ι, T i k := sub_nonneg.mpr (hT.rowSum_le_one i)
  have h0 : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * (1 - ∑ k : ι, T i k) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) h1
  have hrow_dnf : Matrix.rowL1Norm (T - dnf T) i = 1 - ∑ k : ι, T i k := by
    rw [Matrix.rowL1Norm_def]
    have hentry : ∀ j : ι, ‖(T - dnf T) i j‖ = (Fintype.card ι : ℝ)⁻¹ * (1 - ∑ k : ι, T i k) := by
      intro j
      rw [Matrix.sub_apply, dnf_apply, show T i j - (T i j + (Fintype.card ι : ℝ)⁻¹ *
        (1 - ∑ k : ι, T i k)) = -((Fintype.card ι : ℝ)⁻¹ * (1 - ∑ k : ι, T i k)) by ring,
        norm_neg, Real.norm_eq_abs, abs_of_nonneg h0]
    simp only [hentry, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [hrow_dnf, ← Matrix.sum_row_of_mem_rowStochastic hS i, ← Finset.sum_sub_distrib]
  calc
    ∑ k : ι, (S i k - T i k)
      ≤ ∑ k : ι, |S i k - T i k| := Finset.sum_le_sum fun k _ ↦ le_abs_self _
    _ = Matrix.rowL1Norm (T - S) i := by
      rw [Matrix.rowL1Norm_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.sub_apply, Real.norm_eq_abs, abs_sub_comm]
    _ ≤ Matrix.maxRowL1Norm (T - S) := Matrix.rowL1Norm_le_maxRowL1Norm (T - S) i

section OptimalityL2Op

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_completeConsensus_le_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ‖Matrix.completeConsensus ι‖ ≤ 1 := by
  refine Matrix.l2_opNorm_le_of_rowL1_of_colL1 (Matrix.completeConsensus ι) zero_le_one
    (fun i ↦ ?_) (fun j ↦ ?_)
  · have _ : Nonempty ι := ⟨i⟩
    have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hinv : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    rw [Matrix.rowL1Norm_def]
    simp only [Matrix.completeConsensus_apply, Real.norm_eq_abs, abs_of_nonneg hinv,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hne, le_refl]
  · have _ : Nonempty ι := ⟨j⟩
    have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hinv : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    rw [Matrix.colL1Norm_def]
    simp only [Matrix.completeConsensus_apply, Real.norm_eq_abs, abs_of_nonneg hinv,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hne, le_refl]

/-- Under `Matrix.Norms.L2Operator`, for any matrix `T` and any row-stochastic matrix `S`,
`‖T - dnf T‖ ≤ ‖T - S‖`. -/
theorem dnf_l2_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T S : Matrix ι ι ℝ} (hS : S ∈ Matrix.rowStochastic ℝ ι) :
    ‖T - dnf T‖ ≤ ‖T - S‖ := by
  rw [self_sub_dnf_eq_sub_mul_completeConsensus T hS]
  exact ((T - S).l2_opNorm_mul (Matrix.completeConsensus ι)).trans <|
    (mul_le_mul_of_nonneg_left (l2_opNorm_completeConsensus_le_one ι)
      (norm_nonneg (T - S))).trans_eq (mul_one _)

end OptimalityL2Op

section OptimalityFrobenius

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

/-- Under `Matrix.Norms.Frobenius`, for any matrix `T` and any row-stochastic matrix `S`,
`‖T - dnf T‖ ≤ ‖T - S‖`. -/
theorem dnf_frobenius_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T S : Matrix ι ι ℝ} (hS : S ∈ Matrix.rowStochastic ℝ ι) :
    ‖T - dnf T‖ ≤ ‖T - S‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [self_sub_dnf_eq_sub_mul_completeConsensus T hS]
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [frobenius_norm_sq_eq_sum_sq]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact sq_nonneg _
  | inr _ =>
    have hsq : ‖(T - S) * Matrix.completeConsensus ι‖ ^ 2 =
        ∑ i : ι, ((T - S) *ᵥ Matrix.consensusUnitVec ι) i ^ 2 := by
      rw [mul_completeConsensus_eq_vecMulVec, frobenius_norm_sq_eq_sum_sq]
      have hunit : ∑ j : ι, Matrix.consensusUnitVec ι j ^ 2 = 1 := by
        simpa only [dotProduct, sq] using Matrix.consensusUnitVec_dotProduct_self (ι := ι)
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        ∑ j : ι, Matrix.vecMulVec ((T - S) *ᵥ Matrix.consensusUnitVec ι)
            (Matrix.consensusUnitVec ι) i j ^ 2
          = ∑ j : ι, ((T - S) *ᵥ Matrix.consensusUnitVec ι) i ^ 2 *
              Matrix.consensusUnitVec ι j ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.vecMulVec_apply, mul_pow]
        _ = ((T - S) *ᵥ Matrix.consensusUnitVec ι) i ^ 2 *
            ∑ j : ι, Matrix.consensusUnitVec ι j ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = ((T - S) *ᵥ Matrix.consensusUnitVec ι) i ^ 2 := by rw [hunit, mul_one]
    have hpyth := Matrix.frobenius_norm_mul_consensusProjMatrix_sq_add (T - S)
    have hproj_nonneg : 0 ≤ ‖(T - S) * Matrix.consensusProjMatrix ι‖ ^ 2 := sq_nonneg _
    linarith

end OptimalityFrobenius

/-- Combined closest-stochastic-matrix optimality of the dangling node fix: for any
row-substochastic matrix `T` and any row-stochastic matrix `S`, `dnf T` is row-stochastic and
minimizes `T - S` simultaneously in `Matrix.maxRowL1Norm`, `Matrix.Norms.L2Operator`, and
`Matrix.Norms.Frobenius`. -/
theorem dnf_closest_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T S : Matrix ι ι ℝ} (hT : T.IsRowSubstochastic) (hS : S ∈ Matrix.rowStochastic ℝ ι) :
    dnf T ∈ Matrix.rowStochastic ℝ ι ∧
      Matrix.maxRowL1Norm (T - dnf T) ≤ Matrix.maxRowL1Norm (T - S) ∧
      (open scoped Matrix.Norms.L2Operator in ‖T - dnf T‖ ≤ ‖T - S‖) ∧
      (open scoped Matrix.Norms.Frobenius in ‖T - dnf T‖ ≤ ‖T - S‖) :=
  ⟨dnf_mem_rowStochastic hT, dnf_maxRowL1Norm_le hT hS, dnf_l2_opNorm_le hS,
    dnf_frobenius_norm_le hS⟩

/-! ### 2. Principal-Submatrix Perturbation Non-Blowup -/

section SubmatrixNonBlowupL2OpHelper

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_submatrix_mul_consensusProjMatrix_le {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) {f : κ → ι}
    (hf : Function.Injective f) :
    ‖A.submatrix f f * Matrix.consensusProjMatrix κ‖ ≤ ‖A‖ := by
  refine (Matrix.l2_opNorm_mul_consensusProjMatrix_le (A.submatrix f f)).trans ?_
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  change ‖LinearMap.toContinuousLinearMap (A.submatrix f f).toEuclideanLin‖ ≤
    ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  exact Matrix.singularValues_toEuclideanLin_submatrix_le A hf hf 0

end SubmatrixNonBlowupL2OpHelper

section SubmatrixNonBlowupFrobeniusHelper

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_submatrix_le_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) {f : κ → ι} (hf : Function.Injective f) :
    ‖A.submatrix f f‖ ≤ ‖A‖ := by
  classical
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  have himg :
      (∑ i : κ, ∑ j : κ, (A.submatrix f f) i j ^ 2) =
        ∑ r ∈ Finset.univ.image f, ∑ s ∈ Finset.univ.image f, A r s ^ 2 := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ hf h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_image fun _ _ _ _ h ↦ hf h]
    rfl
  rw [himg]
  have hcol :
      (∑ r ∈ Finset.univ.image f, ∑ s ∈ Finset.univ.image f, A r s ^ 2) ≤
        ∑ r ∈ Finset.univ.image f, ∑ s : ι, A r s ^ 2 :=
    Finset.sum_le_sum fun r _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  exact hcol.trans <|
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma frobenius_norm_submatrix_mul_consensusProjMatrix_le {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) {f : κ → ι} (hf : Function.Injective f) :
    ‖A.submatrix f f * Matrix.consensusProjMatrix κ‖ ≤ ‖A‖ :=
  (Matrix.frobenius_norm_mul_consensusProjMatrix_le (A.submatrix f f)).trans
    (frobenius_norm_submatrix_le_self A hf)

end SubmatrixNonBlowupFrobeniusHelper

private lemma maxRowL1Norm_submatrix_mul_consensusProjMatrix_le_of_rowSum_zero
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (E : Matrix ι ι ℝ) {f : κ → ι} (hf : Function.Injective f)
    (hE : ∀ i : κ, ∑ r : ι, E (f i) r = 0) :
    Matrix.maxRowL1Norm (E.submatrix f f * Matrix.consensusProjMatrix κ) ≤
      Matrix.maxRowL1Norm E := by
  classical
  refine (Matrix.maxRowL1Norm_le_iff _).mpr ⟨Matrix.maxRowL1Norm_nonneg E, fun i ↦ ?_⟩
  have _ : Nonempty κ := ⟨i⟩
  have hne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let S_img : Finset ι := Finset.univ.image f
  have hsum_img : ∑ k : κ, E (f i) (f k) = ∑ r ∈ S_img, E (f i) r :=
    (Finset.sum_image (f := fun r ↦ E (f i) r) fun _ _ _ _ h ↦ hf h).symm
  have hnorm_img : ∑ j : κ, ‖E (f i) (f j)‖ = ∑ r ∈ S_img, ‖E (f i) r‖ :=
    (Finset.sum_image (f := fun r ↦ ‖E (f i) r‖) fun _ _ _ _ h ↦ hf h).symm
  have hsplit : ∑ r ∈ S_img, E (f i) r + ∑ r ∈ S_imgᶜ, E (f i) r = 0 := by
    rw [Finset.sum_add_sum_compl, hE i]
  have hcancel : -(∑ k : κ, E (f i) (f k)) = ∑ r ∈ S_imgᶜ, E (f i) r := by
    linarith [hsum_img, hsplit]
  have hentry : ∀ j : κ,
      (E.submatrix f f * Matrix.consensusProjMatrix κ) i j =
        E (f i) (f j) + (Fintype.card κ : ℝ)⁻¹ * ∑ r ∈ S_imgᶜ, E (f i) r := by
    intro j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.consensusProjMatrix_apply,
      mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
    rw [← hcancel]
    ring
  rw [Matrix.rowL1Norm_def]
  calc
    ∑ j : κ, ‖(E.submatrix f f * Matrix.consensusProjMatrix κ) i j‖
      = ∑ j : κ, ‖E (f i) (f j) + (Fintype.card κ : ℝ)⁻¹ * ∑ r ∈ S_imgᶜ, E (f i) r‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hentry j]
    _ ≤ ∑ j : κ, (‖E (f i) (f j)‖ + ‖(Fintype.card κ : ℝ)⁻¹ * ∑ r ∈ S_imgᶜ, E (f i) r‖) :=
        Finset.sum_le_sum fun j _ ↦ norm_add_le _ _
    _ = (∑ j : κ, ‖E (f i) (f j)‖) +
          (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)⁻¹ * ‖∑ r ∈ S_imgᶜ, E (f i) r‖) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    _ = (∑ r ∈ S_img, ‖E (f i) r‖) + ‖∑ r ∈ S_imgᶜ, E (f i) r‖ := by
        rw [hnorm_img, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    _ ≤ (∑ r ∈ S_img, ‖E (f i) r‖) + ∑ r ∈ S_imgᶜ, ‖E (f i) r‖ :=
        add_le_add_right (norm_sum_le _ _) _
    _ = Matrix.rowL1Norm E (f i) := by
        rw [Finset.sum_add_sum_compl, Matrix.rowL1Norm_def]
    _ ≤ Matrix.maxRowL1Norm E := Matrix.rowL1Norm_le_maxRowL1Norm E (f i)

/-- Whenever the principal submatrix `T₀.submatrix f f` is row-stochastic, the difference between
`dnf (T.submatrix f f)` and `T₀.submatrix f f` factors as the centered principal submatrix
`(T - T₀).submatrix f f * Matrix.consensusProjMatrix κ`. -/
theorem dnf_submatrix_sub_eq {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {T₀ T : Matrix ι ι ℝ} {f : κ → ι}
    (hT₀S : T₀.submatrix f f ∈ Matrix.rowStochastic ℝ κ) :
    dnf (T.submatrix f f) - T₀.submatrix f f =
      (T - T₀).submatrix f f * Matrix.consensusProjMatrix κ := by
  ext i j
  have hsum₀ : ∑ k : κ, T₀ (f i) (f k) = 1 := Matrix.sum_row_of_mem_rowStochastic hT₀S i
  simp only [Matrix.sub_apply, dnf_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.consensusProjMatrix_apply, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul,
    hsum₀]
  ring

section SubmatrixNonBlowupL2Op

open scoped Matrix.Norms.L2Operator

/-- Under `Matrix.Norms.L2Operator`, if `f : κ → ι` is injective and `T₀.submatrix f f` is
row-stochastic, then `‖dnf (T.submatrix f f) - T₀.submatrix f f‖ ≤ ‖T - T₀‖`. -/
theorem dnf_submatrix_l2_opNorm_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {T₀ T : Matrix ι ι ℝ} {f : κ → ι}
    (hf : Function.Injective f) (hT₀S : T₀.submatrix f f ∈ Matrix.rowStochastic ℝ κ) :
    ‖dnf (T.submatrix f f) - T₀.submatrix f f‖ ≤ ‖T - T₀‖ := by
  rw [dnf_submatrix_sub_eq hT₀S]
  exact l2_opNorm_submatrix_mul_consensusProjMatrix_le (T - T₀) hf

end SubmatrixNonBlowupL2Op

section SubmatrixNonBlowupFrobenius

open scoped Matrix.Norms.Frobenius

/-- Under `Matrix.Norms.Frobenius`, if `f : κ → ι` is injective and `T₀.submatrix f f` is
row-stochastic, then `‖dnf (T.submatrix f f) - T₀.submatrix f f‖ ≤ ‖T - T₀‖`. -/
theorem dnf_submatrix_frobenius_norm_le {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {T₀ T : Matrix ι ι ℝ} {f : κ → ι}
    (hf : Function.Injective f) (hT₀S : T₀.submatrix f f ∈ Matrix.rowStochastic ℝ κ) :
    ‖dnf (T.submatrix f f) - T₀.submatrix f f‖ ≤ ‖T - T₀‖ := by
  rw [dnf_submatrix_sub_eq hT₀S]
  exact frobenius_norm_submatrix_mul_consensusProjMatrix_le (T - T₀) hf

end SubmatrixNonBlowupFrobenius

/-- If `T₀` and `T` are row-stochastic, `f : κ → ι` is injective, and `T₀.submatrix f f` is
row-stochastic, then `dnf (T.submatrix f f) - T₀.submatrix f f` has maximum row `ℓ¹` norm at most
`Matrix.maxRowL1Norm (T - T₀)`. -/
theorem dnf_submatrix_maxRowL1Norm_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {T₀ T : Matrix ι ι ℝ} {f : κ → ι}
    (hT₀ : T₀ ∈ Matrix.rowStochastic ℝ ι) (hT : T ∈ Matrix.rowStochastic ℝ ι)
    (hf : Function.Injective f) (hT₀S : T₀.submatrix f f ∈ Matrix.rowStochastic ℝ κ) :
    Matrix.maxRowL1Norm (dnf (T.submatrix f f) - T₀.submatrix f f) ≤
      Matrix.maxRowL1Norm (T - T₀) := by
  rw [dnf_submatrix_sub_eq hT₀S]
  refine maxRowL1Norm_submatrix_mul_consensusProjMatrix_le_of_rowSum_zero (T - T₀) hf fun i ↦ ?_
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib,
    Matrix.sum_row_of_mem_rowStochastic hT (f i),
    Matrix.sum_row_of_mem_rowStochastic hT₀ (f i), sub_self]

/-- Combined principal-submatrix perturbation non-blowup: if `T₀` and `T` are row-stochastic on
`ι`, `f : κ → ι` is injective, and `T₀.submatrix f f` is row-stochastic on `κ`, then
`dnf (T.submatrix f f) - T₀.submatrix f f` does not exceed `T - T₀` in the spectral, Frobenius, or
maximum-row-`ℓ¹` norms. -/
theorem dnf_submatrix_norm_bounds {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {T₀ T : Matrix ι ι ℝ} {f : κ → ι}
    (hT₀ : T₀ ∈ Matrix.rowStochastic ℝ ι) (hT : T ∈ Matrix.rowStochastic ℝ ι)
    (hf : Function.Injective f) (hT₀S : T₀.submatrix f f ∈ Matrix.rowStochastic ℝ κ) :
    (open scoped Matrix.Norms.L2Operator in
      ‖dnf (T.submatrix f f) - T₀.submatrix f f‖ ≤ ‖T - T₀‖) ∧
    (open scoped Matrix.Norms.Frobenius in
      ‖dnf (T.submatrix f f) - T₀.submatrix f f‖ ≤ ‖T - T₀‖) ∧
    Matrix.maxRowL1Norm (dnf (T.submatrix f f) - T₀.submatrix f f) ≤
      Matrix.maxRowL1Norm (T - T₀) :=
  ⟨dnf_submatrix_l2_opNorm_le hf hT₀S,
    dnf_submatrix_frobenius_norm_le hf hT₀S,
    dnf_submatrix_maxRowL1Norm_le hT₀ hT hf hT₀S⟩

/-! ### 3. Direct-Sum Perturbation Non-Blowup -/

/-- A direct sum `Matrix.blockDiagonal' B` of row-stochastic blocks is row-stochastic. -/
theorem blockDiagonal'_mem_rowStochastic {k : ℕ} {β : Fin k → Type*}
    [∀ c, Fintype (β c)] [∀ c, DecidableEq (β c)]
    {B : ∀ c : Fin k, Matrix (β c) (β c) ℝ}
    (hB : ∀ c, B c ∈ Matrix.rowStochastic ℝ (β c)) :
    Matrix.blockDiagonal' B ∈ Matrix.rowStochastic ℝ (Σ c, β c) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun ⟨c₁, i⟩ ⟨c₂, j⟩ ↦ ?_, fun ⟨c, i⟩ ↦ ?_⟩
  · by_cases h : c₁ = c₂
    · subst h
      simpa only [Matrix.blockDiagonal'_apply_eq] using Matrix.nonneg_of_mem_rowStochastic (hB c₁)
    · simp only [Matrix.blockDiagonal'_apply_ne _ _ _ h, le_refl]
  · rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single c]
    · simpa only [Matrix.blockDiagonal'_apply_eq] using
        Matrix.sum_row_of_mem_rowStochastic (hB c) i
    · intro c' _ hc'
      exact Finset.sum_eq_zero fun j _ ↦ Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hc')
    · intro hc
      exact absurd (Finset.mem_univ c) hc

/-- For any subset of block indices `ℐ : Finset (Fin k)`, the principal submatrix of
`Matrix.blockDiagonal' B` on `{u : Σ c, β c // u.1 ∈ ℐ}` is row-stochastic whenever every block
`B c` is row-stochastic. -/
theorem blockDiagonal'_submatrix_mem_rowStochastic {k : ℕ} {β : Fin k → Type*}
    [∀ c, Fintype (β c)] [∀ c, DecidableEq (β c)]
    {B : ∀ c : Fin k, Matrix (β c) (β c) ℝ}
    (hB : ∀ c, B c ∈ Matrix.rowStochastic ℝ (β c)) (ℐ : Finset (Fin k)) :
    (Matrix.blockDiagonal' B).submatrix
        (Subtype.val : {u : Σ c, β c // u.1 ∈ ℐ} → Σ c, β c) Subtype.val ∈
      Matrix.rowStochastic ℝ {u : Σ c, β c // u.1 ∈ ℐ} := by
  let e : {u : Σ c, β c // u.1 ∈ ℐ} ≃ Σ c : ℐ, β c.1 :=
    { toFun := fun u ↦ ⟨⟨u.1.1, u.2⟩, u.1.2⟩
      invFun := fun v ↦ ⟨⟨v.1.1, v.2⟩, v.1.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hsub :
      (Matrix.blockDiagonal' B).submatrix
        (Subtype.val : {u : Σ c, β c // u.1 ∈ ℐ} → Σ c, β c) Subtype.val =
      (Matrix.blockDiagonal' (fun c : ℐ ↦ B c.1)).reindex e.symm e.symm := by
    ext ⟨⟨c₁, i⟩, hc₁⟩ ⟨⟨c₂, j⟩, hc₂⟩
    by_cases h : c₁ = c₂
    · subst h
      simp [e]
    · have h' : (⟨c₁, hc₁⟩ : ℐ) ≠ ⟨c₂, hc₂⟩ := fun heq ↦ h (congrArg Subtype.val heq)
      simp [e, Matrix.blockDiagonal'_apply_ne _ _ _ h, Matrix.blockDiagonal'_apply_ne _ _ _ h']
  rw [hsub]
  refine Matrix.reindex_mem_rowStochastic ?_
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun ⟨c₁, i⟩ ⟨c₂, j⟩ ↦ ?_, fun ⟨c, i⟩ ↦ ?_⟩
  · by_cases h : c₁ = c₂
    · subst h
      simpa only [Matrix.blockDiagonal'_apply_eq] using
        Matrix.nonneg_of_mem_rowStochastic (hB c₁.1)
    · simp only [Matrix.blockDiagonal'_apply_ne _ _ _ h, le_refl]
  · rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single c]
    · simpa only [Matrix.blockDiagonal'_apply_eq] using
        Matrix.sum_row_of_mem_rowStochastic (hB c.1) i
    · intro c' _ hc'
      exact Finset.sum_eq_zero fun j _ ↦ Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hc')
    · intro hc
      exact absurd (Finset.mem_univ c) hc

/-- Decomposition of the dangling node fix on a union of blocks `S = {u : Σ c, β c // u.1 ∈ ℐ}`
for a perturbed direct sum `T = Matrix.blockDiagonal' B + x • E`:
`dnf (T.submatrix Subtype.val Subtype.val) = T₀.submatrix Subtype.val Subtype.val + x • E'`,
where `E' = E.submatrix Subtype.val Subtype.val * Matrix.consensusProjMatrix S`. -/
theorem dnf_blockDiagonal'_add_smul_submatrix {k : ℕ} {β : Fin k → Type*}
    [∀ c, Fintype (β c)] [∀ c, DecidableEq (β c)]
    {B : ∀ c : Fin k, Matrix (β c) (β c) ℝ}
    (hB : ∀ c, B c ∈ Matrix.rowStochastic ℝ (β c))
    (x : ℝ) (E : Matrix (Σ c, β c) (Σ c, β c) ℝ) (ℐ : Finset (Fin k)) :
    dnf ((Matrix.blockDiagonal' B + x • E).submatrix
        (Subtype.val : {u : Σ c, β c // u.1 ∈ ℐ} → Σ c, β c) Subtype.val) =
      (Matrix.blockDiagonal' B).submatrix Subtype.val Subtype.val +
        x • (E.submatrix Subtype.val Subtype.val *
          Matrix.consensusProjMatrix {u : Σ c, β c // u.1 ∈ ℐ}) := by
  have hsub := dnf_submatrix_sub_eq (T := Matrix.blockDiagonal' B + x • E)
    (blockDiagonal'_submatrix_mem_rowStochastic hB ℐ)
  rw [add_sub_cancel_left] at hsub
  have hsmul :
      ((x • E).submatrix (Subtype.val : {u : Σ c, β c // u.1 ∈ ℐ} → Σ c, β c) Subtype.val) *
          Matrix.consensusProjMatrix {u : Σ c, β c // u.1 ∈ ℐ} =
        x • (E.submatrix Subtype.val Subtype.val *
          Matrix.consensusProjMatrix {u : Σ c, β c // u.1 ∈ ℐ}) := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  rw [hsmul] at hsub
  exact eq_add_of_sub_eq' hsub

section DirectSumL2Op

open scoped Matrix.Norms.L2Operator

/-- Under `Matrix.Norms.L2Operator`, the centered restricted perturbation
`E.submatrix Subtype.val Subtype.val * Matrix.consensusProjMatrix S` on
`S = {u : Σ c, β c // u.1 ∈ ℐ}` satisfies `‖E'‖ ≤ ‖E‖`. -/
theorem blockDiagonal'_submatrix_mul_consensusProjMatrix_l2_opNorm_le
    {k : ℕ} {β : Fin k → Type*} [∀ c, Fintype (β c)] [∀ c, DecidableEq (β c)]
    (E : Matrix (Σ c, β c) (Σ c, β c) ℝ) (ℐ : Finset (Fin k)) :
    ‖E.submatrix (Subtype.val : {u : Σ c, β c // u.1 ∈ ℐ} → Σ c, β c) Subtype.val *
        Matrix.consensusProjMatrix {u : Σ c, β c // u.1 ∈ ℐ}‖ ≤ ‖E‖ :=
  l2_opNorm_submatrix_mul_consensusProjMatrix_le E Subtype.val_injective

end DirectSumL2Op

section DirectSumFrobenius

open scoped Matrix.Norms.Frobenius

/-- Under `Matrix.Norms.Frobenius`, the centered restricted perturbation
`E.submatrix Subtype.val Subtype.val * Matrix.consensusProjMatrix S` on
`S = {u : Σ c, β c // u.1 ∈ ℐ}` satisfies `‖E'‖ ≤ ‖E‖`. -/
theorem blockDiagonal'_submatrix_mul_consensusProjMatrix_frobenius_norm_le
    {k : ℕ} {β : Fin k → Type*} [∀ c, Fintype (β c)] [∀ c, DecidableEq (β c)]
    (E : Matrix (Σ c, β c) (Σ c, β c) ℝ) (ℐ : Finset (Fin k)) :
    ‖E.submatrix (Subtype.val : {u : Σ c, β c // u.1 ∈ ℐ} → Σ c, β c) Subtype.val *
        Matrix.consensusProjMatrix {u : Σ c, β c // u.1 ∈ ℐ}‖ ≤ ‖E‖ :=
  frobenius_norm_submatrix_mul_consensusProjMatrix_le E Subtype.val_injective

end DirectSumFrobenius

/-- Whenever every row of `E` on `S = {u : Σ c, β c // u.1 ∈ ℐ}` sums to zero across `Σ c, β c`,
the centered restricted perturbation
`E' = E.submatrix Subtype.val Subtype.val * Matrix.consensusProjMatrix S` satisfies
`Matrix.maxRowL1Norm E' ≤ Matrix.maxRowL1Norm E`. -/
theorem blockDiagonal'_submatrix_mul_consensusProjMatrix_maxRowL1Norm_le_of_rowSum_zero
    {k : ℕ} {β : Fin k → Type*} [∀ c, Fintype (β c)] [∀ c, DecidableEq (β c)]
    {E : Matrix (Σ c, β c) (Σ c, β c) ℝ} (ℐ : Finset (Fin k))
    (hE : ∀ u : {u : Σ c, β c // u.1 ∈ ℐ}, ∑ v : Σ c, β c, E u.1 v = 0) :
    Matrix.maxRowL1Norm
        (E.submatrix (Subtype.val : {u : Σ c, β c // u.1 ∈ ℐ} → Σ c, β c) Subtype.val *
          Matrix.consensusProjMatrix {u : Σ c, β c // u.1 ∈ ℐ}) ≤
      Matrix.maxRowL1Norm E :=
  maxRowL1Norm_submatrix_mul_consensusProjMatrix_le_of_rowSum_zero E Subtype.val_injective hE

/-- For any nonzero perturbation scale `x ≠ 0` such that `Matrix.blockDiagonal' B + x • E` is
row-stochastic (with row-stochastic blocks `B c`), the centered restricted perturbation
`E' = E.submatrix Subtype.val Subtype.val * Matrix.consensusProjMatrix S` satisfies
`Matrix.maxRowL1Norm E' ≤ Matrix.maxRowL1Norm E`. -/
theorem blockDiagonal'_submatrix_mul_consensusProjMatrix_maxRowL1Norm_le
    {k : ℕ} {β : Fin k → Type*} [∀ c, Fintype (β c)] [∀ c, DecidableEq (β c)]
    {B : ∀ c : Fin k, Matrix (β c) (β c) ℝ}
    (hB : ∀ c, B c ∈ Matrix.rowStochastic ℝ (β c))
    {x : ℝ} (hx : x ≠ 0) {E : Matrix (Σ c, β c) (Σ c, β c) ℝ}
    (hT : Matrix.blockDiagonal' B + x • E ∈ Matrix.rowStochastic ℝ (Σ c, β c))
    (ℐ : Finset (Fin k)) :
    Matrix.maxRowL1Norm
        (E.submatrix (Subtype.val : {u : Σ c, β c // u.1 ∈ ℐ} → Σ c, β c) Subtype.val *
          Matrix.consensusProjMatrix {u : Σ c, β c // u.1 ∈ ℐ}) ≤
      Matrix.maxRowL1Norm E := by
  have hscaled := dnf_submatrix_maxRowL1Norm_le
    (blockDiagonal'_mem_rowStochastic hB) hT
    (Subtype.val_injective (p := fun u : Σ c, β c ↦ u.1 ∈ ℐ))
    (blockDiagonal'_submatrix_mem_rowStochastic hB ℐ)
  rw [dnf_blockDiagonal'_add_smul_submatrix hB x E ℐ, add_sub_cancel_left, add_sub_cancel_left,
    Matrix.maxRowL1Norm_smul, Matrix.maxRowL1Norm_smul] at hscaled
  exact le_of_mul_le_mul_left hscaled (norm_pos_iff.mpr hx)

/-- Direct-sum perturbation non-blowup: if every block `B c` is row-stochastic and
`T = Matrix.blockDiagonal' B + x • E` is row-stochastic, then for any `ℐ : Finset (Fin k)` and
`S = {u : Σ c, β c // u.1 ∈ ℐ}` there exists `E' : Matrix S S ℝ` (explicitly given by
`E.submatrix Subtype.val Subtype.val * Matrix.consensusProjMatrix S` whenever `x ≠ 0`, and `0`
when `x = 0`) such that
`dnf (T.submatrix Subtype.val Subtype.val) = T₀.submatrix Subtype.val Subtype.val + x • E'` and
`E'` is bounded by `E` in the spectral, Frobenius, and maximum-row-`ℓ¹` norms. -/
theorem exists_dnf_blockDiagonal'_add_smul_submatrix
    {k : ℕ} {β : Fin k → Type*} [∀ c, Fintype (β c)] [∀ c, DecidableEq (β c)]
    {B : ∀ c : Fin k, Matrix (β c) (β c) ℝ}
    (hB : ∀ c, B c ∈ Matrix.rowStochastic ℝ (β c))
    {x : ℝ} {E : Matrix (Σ c, β c) (Σ c, β c) ℝ}
    (hT : Matrix.blockDiagonal' B + x • E ∈ Matrix.rowStochastic ℝ (Σ c, β c))
    (ℐ : Finset (Fin k)) :
    ∃ E' : Matrix {u : Σ c, β c // u.1 ∈ ℐ} {u : Σ c, β c // u.1 ∈ ℐ} ℝ,
      dnf ((Matrix.blockDiagonal' B + x • E).submatrix Subtype.val Subtype.val) =
        (Matrix.blockDiagonal' B).submatrix Subtype.val Subtype.val + x • E' ∧
      (open scoped Matrix.Norms.L2Operator in ‖E'‖ ≤ ‖E‖) ∧
      (open scoped Matrix.Norms.Frobenius in ‖E'‖ ≤ ‖E‖) ∧
      Matrix.maxRowL1Norm E' ≤ Matrix.maxRowL1Norm E := by
  by_cases hx : x = 0
  · refine ⟨0, ?_, ?_, ?_, ?_⟩
    · subst hx
      simpa only [zero_smul, add_zero] using dnf_blockDiagonal'_add_smul_submatrix hB 0 E ℐ
    · open scoped Matrix.Norms.L2Operator in
      rw [norm_zero]
      exact norm_nonneg E
    · open scoped Matrix.Norms.Frobenius in
      rw [norm_zero]
      exact norm_nonneg E
    · rw [Matrix.maxRowL1Norm_zero]
      exact Matrix.maxRowL1Norm_nonneg E
  · refine ⟨E.submatrix Subtype.val Subtype.val *
        Matrix.consensusProjMatrix {u : Σ c, β c // u.1 ∈ ℐ},
      dnf_blockDiagonal'_add_smul_submatrix hB x E ℐ,
      blockDiagonal'_submatrix_mul_consensusProjMatrix_l2_opNorm_le E ℐ,
      blockDiagonal'_submatrix_mul_consensusProjMatrix_frobenius_norm_le E ℐ,
      blockDiagonal'_submatrix_mul_consensusProjMatrix_maxRowL1Norm_le hB hx hT ℐ⟩

/-! ### 4. Iterated Dangling Node Fix on Nested Principal Submatrices -/

/-- Applying `dnf` to a principal submatrix `T.submatrix f f`, restricting further along `g`, and
applying `dnf` a second time yields the same matrix as applying `dnf` directly to the composed
principal submatrix `T.submatrix (f ∘ g) (f ∘ g)`. -/
theorem dnf_submatrix_dnf_submatrix {ι ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    (T : Matrix ι ι ℝ) (f : ι₀ → ι) (g : ι₁ → ι₀) :
    dnf ((dnf (T.submatrix f f)).submatrix g g) =
      dnf (T.submatrix (f ∘ g) (f ∘ g)) := by
  ext i j
  have _ : Nonempty ι₁ := ⟨i⟩
  have hne₁ : (Fintype.card ι₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [dnf_apply, Matrix.submatrix_apply, Function.comp_apply, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set α : ℝ := (Fintype.card ι₀ : ℝ)⁻¹ * (1 - ∑ k : ι₀, T (f (g i)) (f k))
  calc
    T (f (g i)) (f (g j)) + α +
        (Fintype.card ι₁ : ℝ)⁻¹ *
          (1 - ((∑ k : ι₁, T (f (g i)) (f (g k))) + (Fintype.card ι₁ : ℝ) * α))
      = T (f (g i)) (f (g j)) +
          (Fintype.card ι₁ : ℝ)⁻¹ * (1 - ∑ k : ι₁, T (f (g i)) (f (g k))) +
          (α - ((Fintype.card ι₁ : ℝ)⁻¹ * (Fintype.card ι₁ : ℝ)) * α) := by ring
    _ = T (f (g i)) (f (g j)) +
          (Fintype.card ι₁ : ℝ)⁻¹ * (1 - ∑ k : ι₁, T (f (g i)) (f (g k))) := by
        rw [inv_mul_cancel₀ hne₁, one_mul, sub_self, add_zero]

/-- Nested finite-subset specialization: for `S₁ ⊆ S₀`, restricting `dnf (T[S₀])` along
`Set.inclusion` and applying `dnf` again equals `dnf (T[S₁])`. -/
theorem dnf_submatrix_inclusion {ι : Type*} (T : Matrix ι ι ℝ)
    {S₀ S₁ : Finset ι} (hS : S₁ ⊆ S₀) :
    dnf ((dnf (T.submatrix (Subtype.val : S₀ → ι) Subtype.val)).submatrix
        (Set.inclusion (Finset.coe_subset.mpr hS))
        (Set.inclusion (Finset.coe_subset.mpr hS))) =
      dnf (T.submatrix (Subtype.val : S₁ → ι) Subtype.val) :=
  dnf_submatrix_dnf_submatrix T Subtype.val (Set.inclusion (Finset.coe_subset.mpr hS))

end Papers.arxiv_2108_12658
