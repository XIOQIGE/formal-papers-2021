module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William T. Redman, "On Koopman Mode Decomposition and Tensor Component Analysis", arXiv:2101.00555
(2021), https://arxiv.org/abs/2101.00555, DOI 10.1063/5.0046325. Original paper copyright (c)
2021 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.LinearAlgebra.TensorProduct.Rank

import PaperLib.LinearAlgebra.TensorProduct.WStateRank

/-!
# Tensor Component Analysis (Section III)

Formalization of Section III ("Tensor Component Analysis") of William T. Redman,
*On Koopman Mode Decomposition and Tensor Component Analysis* (`arXiv:2101.00555`,
`CHAOS_revision_1.tex`, lines 184–225), excluding Kruskal
uniqueness (Eq. (15)):

1. Third-order TCA reconstruction, multiway Frobenius norm over `RCLike` fields (`ℝ` and `ℂ`),
   real bridge to `Matrix.frobeniusNorm`, and TCA objective error (Eq. (13),
   Eq. (14)).
2. Equivalence between exact zero-error TCA reconstruction and `Matrix.IsCPDecomp` /
   `Matrix.cpRank`, identification of tensor rank with the minimal zero-error width, and
   infimal error behavior (`line 201`).
3. `$R$-optimal` TCA decompositions, **Lemma 1** (`lemma1_optimalTCADecomp_reconstruct`), the
   explicit splitting construction (`splitRankDecomp`), non-uniqueness for `Matrix.cpRank Y < R`,
   and columnwise scaling and permutation invariances (`lines 201–221`).
4. Concrete `2 × 2 × 2` TCA witness (`idTensor3FinTwo`, `tcaWitnessFinTwo`) and a border-rank
   sharpness witness illustrating non-attainment of the infimum in Eq. (14).

## Main declarations

* `tensorFrobNorm`, `tensorFrobNorm_eq_frobeniusNorm_real`: multiway tensor Frobenius
  norm over `[RCLike 𝕜]` and its identification with `Matrix.frobeniusNorm` over `ℝ`.
* `tcaReconstruct`, `tcaError`, `tcaMinError`: third-order CP reconstruction,
  Frobenius reconstruction error, and infimal reconstruction error at rank `R`.
* `exists_tcaError_eq_zero_iff_isCPDecomp`, `exists_tcaError_eq_zero_iff_cpRank_le`,
  `cpRank_eq_sInf_tcaError_eq_zero`, `tcaMinError_eq_zero_of_cpRank_le`,
  `tcaMinError_eq_zero_iff_of_exists_optimal`: tensor rank characterizations.
* `IsOptimalTCADecomp`, `splitWeights`, `splitRankDecomp`,
  `lemma1_optimalTCADecomp_reconstruct`: `$R$-optimal` decompositions, explicit rank
  splitting, and Lemma 1.
* `exists_two_optimalTCADecomp_of_cpRank_lt_of_ne_zero`,
  `exists_two_optimalTCADecomp_of_cpRank_lt`,
  `infinite_optimalTCADecomp_of_cpRank_lt_of_ne_zero`,
  `infinite_optimalTCADecomp_of_cpRank_lt`, `tcaReconstruct_scale_cols`,
  `isOptimalTCADecomp_scale_cols_iff`, `tcaReconstruct_permute_cols`,
  `isOptimalTCADecomp_permute_cols_iff`: non-uniqueness for `cpRank Y < R` and
  scaling/permutation invariances.
* `idTensor3FinTwo`, `tcaWitnessFinTwo`,
  `exists_tcaMinError_eq_zero_and_not_cpRank_le`,
  `exists_not_exists_isOptimalTCADecomp`: concrete `2 × 2 × 2` witnesses.

## Source correspondence

Corresponds to Section III (`CHAOS_revision_1.tex`, lines 184–225):
* Eq. (13) and Eq. (14) (lines 187–200): `tcaReconstruct`,
  `tensorFrobNorm`, `tcaError`, `tcaMinError`.
* Tensor rank characterization (line 201): `exists_tcaError_eq_zero_iff_isCPDecomp`,
  `exists_tcaError_eq_zero_iff_cpRank_le`, `cpRank_eq_sInf_tcaError_eq_zero`,
  `tcaMinError_eq_zero_of_cpRank_le`, `tcaMinError_eq_zero_iff_of_exists_optimal`,
  `exists_isOptimalTCADecomp_and_tcaError_eq_zero_iff`.
* `$R$-optimal` TCA decompositions & Lemma 1 (lines 201–215): `IsOptimalTCADecomp`,
  `splitWeights`, `splitRankDecomp`, `tcaReconstruct_splitRankDecomp`,
  `lemma1_optimalTCADecomp_reconstruct`.
* Non-uniqueness, scaling, and permutation invariances (lines 216–221):
  `exists_two_optimalTCADecomp_of_cpRank_lt_of_ne_zero`,
  `exists_two_optimalTCADecomp_of_cpRank_lt`,
  `infinite_optimalTCADecomp_of_cpRank_lt_of_ne_zero`,
  `infinite_optimalTCADecomp_of_cpRank_lt`, `tcaReconstruct_scale_cols`,
  `isOptimalTCADecomp_scale_cols_iff`, `tcaReconstruct_permute_cols`,
  `isOptimalTCADecomp_permute_cols_iff`.

## Formalization Notes

* At `CHAOS_revision_1.tex:199`, the Frobenius norm formula writes $x_{i_1 i_2 i_3}^2$ under the
  square root despite $\mathbf{A}, \mathbf{B}, \mathbf{C}$ taking complex entries on line 187;
  `tensorFrobNorm` uses `‖Y θ‖ ^ 2` uniformly over `[RCLike 𝕜]`.
* At `CHAOS_revision_1.tex:201`, Eq. (14) writes
  $\min_{\mathbf{A}, \mathbf{B}, \mathbf{C}}$ and defines rank as the smallest $R$ making
  "the solution to Eq. (14) to be zero". This equivalence holds unconditionally for
  attained zero error (`∃ A B C, tcaError Y A B C = 0`) and for `tcaMinError Y R = 0` whenever an
  `$R$-optimal` decomposition exists, whereas the unconstrained infimum `tcaMinError Y R` can
  vanish even when `cpRank Y > R` (and an `$R$-optimal` decomposition need not exist), as
  witnessed by `exists_tcaMinError_eq_zero_and_not_cpRank_le` and
  `exists_not_exists_isOptimalTCADecomp` on the `2 × 2 × 2` W-state tensor at `R = 2`.
* At `CHAOS_revision_1.tex:205`, the splitting proof of Lemma 1 assumes `R*(Y) ≥ 1`; for `Y = 0`
  (`cpRank Y = 0`), zero factor matrices `(0, 0, 0)` realize zero reconstruction error directly.
-/

@[expose] public section

namespace Papers.arxiv_2101_00555

open Matrix

/-! ### 1. Tensor Frobenius norm over `RCLike` fields -/

section TensorFrobNorm

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Θ : ι → Type*} [∀ k, Fintype (Θ k)]

/-- The Frobenius norm `√(∑ θ, ‖Y θ‖²)` of a finite multiway coordinate tensor `Y` over an
`RCLike` field `𝕜` (`ℝ` or `ℂ`). -/
noncomputable def tensorFrobNorm (Y : ((k : ι) → Θ k) → 𝕜) : ℝ :=
  Real.sqrt (∑ θ : (k : ι) → Θ k, ‖Y θ‖ ^ 2)

/-- Definitional expansion of `Matrix.tensorFrobNorm`. -/
theorem tensorFrobNorm_def (Y : ((k : ι) → Θ k) → 𝕜) :
    tensorFrobNorm Y = Real.sqrt (∑ θ : (k : ι) → Θ k, ‖Y θ‖ ^ 2) := rfl
/-- Nonnegativity of `Matrix.tensorFrobNorm`. -/
theorem tensorFrobNorm_nonneg (Y : ((k : ι) → Θ k) → 𝕜) : 0 ≤ tensorFrobNorm Y := Real.sqrt_nonneg _
/-- Squared `Matrix.tensorFrobNorm` equals the sum of squared entry norms. -/
@[simp, grind =] theorem tensorFrobNorm_sq (Y : ((k : ι) → Θ k) → 𝕜) :
    tensorFrobNorm Y ^ 2 = ∑ θ : (k : ι) → Θ k, ‖Y θ‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- The tensor Frobenius norm of the zero tensor is `0`. -/
@[simp, grind =] theorem tensorFrobNorm_zero : tensorFrobNorm (0 : ((k : ι) → Θ k) → 𝕜) = 0 := by
  simp [tensorFrobNorm_def]
/-- Definiteness of `Matrix.tensorFrobNorm`: `tensorFrobNorm Y = 0` if and only if `Y = 0`. -/
@[simp, grind =] theorem tensorFrobNorm_eq_zero (Y : ((k : ι) → Θ k) → 𝕜) :
    tensorFrobNorm Y = 0 ↔ Y = 0 := by
  rw [tensorFrobNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]
/-- Positivity characterization of `Matrix.tensorFrobNorm`. -/
theorem tensorFrobNorm_pos_iff (Y : ((k : ι) → Θ k) → 𝕜) : 0 < tensorFrobNorm Y ↔ Y ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, and_iff_right (tensorFrobNorm_nonneg Y)]
  exact not_congr (tensorFrobNorm_eq_zero Y)
/-- Absolute homogeneity of `Matrix.tensorFrobNorm` under scalar multiplication by `c : 𝕜`. -/
theorem tensorFrobNorm_smul (c : 𝕜) (Y : ((k : ι) → Θ k) → 𝕜) :
    tensorFrobNorm (c • Y) = ‖c‖ * tensorFrobNorm Y := by
  rw [tensorFrobNorm_def, tensorFrobNorm_def]
  have hsum : (∑ θ : (k : ι) → Θ k, ‖(c • Y) θ‖ ^ 2) =
      ‖c‖ ^ 2 * ∑ θ : (k : ι) → Θ k, ‖Y θ‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun θ _ ↦ by simp [mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]
/-- Invariance of `Matrix.tensorFrobNorm` under negation. -/
@[simp, grind =] theorem tensorFrobNorm_neg (Y : ((k : ι) → Θ k) → 𝕜) :
    tensorFrobNorm (-Y) = tensorFrobNorm Y := by simpa using tensorFrobNorm_smul (-1 : 𝕜) Y
/-- Triangle inequality for `Matrix.tensorFrobNorm`. -/
theorem tensorFrobNorm_add_le (Y₁ Y₂ : ((k : ι) → Θ k) → 𝕜) :
    tensorFrobNorm (Y₁ + Y₂) ≤ tensorFrobNorm Y₁ + tensorFrobNorm Y₂ := by
  have hnorm : ∀ Y : ((k : ι) → Θ k) → 𝕜,
      tensorFrobNorm Y = ‖(WithLp.toLp 2 Y : PiLp 2 fun _ : (k : ι) → Θ k ↦ 𝕜)‖ := fun Y ↦
    (sq_eq_sq₀ (tensorFrobNorm_nonneg Y) (norm_nonneg _)).mp (by
      rw [tensorFrobNorm_sq, PiLp.norm_sq_eq_of_L2])
  rw [hnorm (Y₁ + Y₂), hnorm Y₁, hnorm Y₂]
  exact norm_add_le (WithLp.toLp 2 Y₁ : PiLp 2 fun _ : (k : ι) → Θ k ↦ 𝕜) (WithLp.toLp 2 Y₂)
/-- Symmetry of `Matrix.tensorFrobNorm` on differences. -/
theorem tensorFrobNorm_sub_comm (Y₁ Y₂ : ((k : ι) → Θ k) → 𝕜) :
    tensorFrobNorm (Y₁ - Y₂) = tensorFrobNorm (Y₂ - Y₁) := by
  rw [← neg_sub Y₂ Y₁, tensorFrobNorm_neg]
/-- Rank-one factorization of `Matrix.tensorFrobNorm` on `Matrix.outerProd`. -/
theorem tensorFrobNorm_outerProd (u : (k : ι) → Θ k → 𝕜) :
    tensorFrobNorm (outerProd u) = ∏ k : ι, Real.sqrt (∑ x : Θ k, ‖u k x‖ ^ 2) := by
  rw [tensorFrobNorm_def]
  have hsum : (∑ θ : (k : ι) → Θ k, ‖outerProd u θ‖ ^ 2) =
      ∏ k : ι, ∑ x : Θ k, ‖u k x‖ ^ 2 := by
    rw [show (∑ θ : (k : ι) → Θ k, ‖outerProd u θ‖ ^ 2) =
        ∑ θ : (k : ι) → Θ k, outerProd (fun k x ↦ ‖u k x‖ ^ 2) θ from Finset.sum_congr rfl
      fun θ _ ↦ by simp [outerProd_apply, norm_prod, Finset.prod_pow], sum_outerProd]
  rw [hsum]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hnn : 0 ≤ ∑ x : Θ k, ‖u k x‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Real.sqrt_mul hnn, ih]
/-- Bridge identifying `Matrix.tensorFrobNorm` over `ℝ` with `Matrix.frobeniusNorm`. -/
theorem tensorFrobNorm_eq_frobeniusNorm_real (Y : ((k : ι) → Θ k) → ℝ) :
    tensorFrobNorm Y = frobeniusNorm Y := by
  rw [tensorFrobNorm_def, frobeniusNorm_def, frobeniusInner_def]
  congr 1; exact Finset.sum_congr rfl fun θ _ ↦ by simp [Real.norm_eq_abs, sq]

end TensorFrobNorm

/-! ### 2. Third-order TCA reconstruction and objective -/

section TCACommSemiring

variable {I₁ I₂ I₃ : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]

/-- Third-order TCA reconstruction `∑ r, a_r ⊗ b_r ⊗ c_r` from column vectors of factor matrices
`A : Matrix (Fin I₁) (Fin R) 𝕜`, `B : Matrix (Fin I₂) (Fin R) 𝕜`, and
`C : Matrix (Fin I₃) (Fin R) 𝕜`. -/
def tcaReconstruct {R : ℕ} (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜) : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜 :=
  ∑ r : Fin R,
    outerProd (Fin.cons (A.col r) (Fin.cons (B.col r) (Fin.cons (C.col r) finZeroElim)))

/-- Definitional expansion of `Matrix.tcaReconstruct`. -/
theorem tcaReconstruct_def {R : ℕ} (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜) :
    tcaReconstruct A B C = ∑ r : Fin R, outerProd
      (Fin.cons (A.col r) (Fin.cons (B.col r) (Fin.cons (C.col r) finZeroElim))) := rfl
/-- Entrywise evaluation of `Matrix.tcaReconstruct`. -/
@[simp, grind =] theorem tcaReconstruct_apply {R : ℕ} (A : Matrix (Fin I₁) (Fin R) 𝕜)
    (B : Matrix (Fin I₂) (Fin R) 𝕜) (C : Matrix (Fin I₃) (Fin R) 𝕜)
    (θ : (k : Fin 3) → Fin (![I₁, I₂, I₃] k)) :
    tcaReconstruct A B C θ = ∑ r : Fin R, A (θ 0) r * B (θ 1) r * C (θ 2) r := by
  simp only [tcaReconstruct_def, Finset.sum_apply, outerProd_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Fin.prod_univ_three]; rfl
/-- Zero-column TCA reconstruction vanishes. -/
@[simp, grind =] theorem tcaReconstruct_zero_cols (A : Matrix (Fin I₁) (Fin 0) 𝕜)
    (B : Matrix (Fin I₂) (Fin 0) 𝕜) (C : Matrix (Fin I₃) (Fin 0) 𝕜) :
    tcaReconstruct A B C = 0 := by simp [tcaReconstruct_def]
/-- Zero left factor matrix annihilates `Matrix.tcaReconstruct`. -/
@[simp, grind =] theorem tcaReconstruct_zero_left {R : ℕ} (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜) : tcaReconstruct (0 : Matrix (Fin I₁) (Fin R) 𝕜) B C = 0 := by
  ext θ; simp only [tcaReconstruct_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun r _ ↦ by
    change (0 : 𝕜) * B (θ 1) r * C (θ 2) r = 0; simp
/-- Zero middle factor matrix annihilates `Matrix.tcaReconstruct`. -/
@[simp, grind =] theorem tcaReconstruct_zero_mid {R : ℕ} (A : Matrix (Fin I₁) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜) : tcaReconstruct A (0 : Matrix (Fin I₂) (Fin R) 𝕜) C = 0 := by
  ext θ; simp only [tcaReconstruct_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun r _ ↦ by
    change A (θ 0) r * (0 : 𝕜) * C (θ 2) r = 0; simp
/-- Zero right factor matrix annihilates `Matrix.tcaReconstruct`. -/
@[simp, grind =] theorem tcaReconstruct_zero_right {R : ℕ} (A : Matrix (Fin I₁) (Fin R) 𝕜)
    (B : Matrix (Fin I₂) (Fin R) 𝕜) : tcaReconstruct A B (0 : Matrix (Fin I₃) (Fin R) 𝕜) = 0 := by
  ext θ; simp only [tcaReconstruct_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun r _ ↦ by
    change A (θ 0) r * B (θ 1) r * (0 : 𝕜) = 0; simp
/-- Every `R`-column TCA reconstruction admits a CP decomposition of length `R`. -/
theorem isCPDecomp_tcaReconstruct {R : ℕ} (A : Matrix (Fin I₁) (Fin R) 𝕜)
    (B : Matrix (Fin I₂) (Fin R) 𝕜) (C : Matrix (Fin I₃) (Fin R) 𝕜) :
    IsCPDecomp (tcaReconstruct A B C) R :=
  (isCPDecomp_iff_unweighted (by decide : 0 < 3)).mpr ⟨_, tcaReconstruct_def A B C⟩
/-- Every `R`-column TCA reconstruction has CP rank at most `R`. -/
theorem cpRank_tcaReconstruct_le {R : ℕ} (A : Matrix (Fin I₁) (Fin R) 𝕜)
    (B : Matrix (Fin I₂) (Fin R) 𝕜) (C : Matrix (Fin I₃) (Fin R) 𝕜) :
    cpRank (tcaReconstruct A B C) ≤ R :=
  cpRank_le_of_isCPDecomp (isCPDecomp_tcaReconstruct A B C)
/-- Exact `R`-term TCA reconstruction is equivalent to `Matrix.IsCPDecomp Y R`. -/
theorem exists_tcaReconstruct_eq_iff_isCPDecomp {R : ℕ}
    (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜) :
    (∃ (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
      (C : Matrix (Fin I₃) (Fin R) 𝕜), tcaReconstruct A B C = Y) ↔ IsCPDecomp Y R := by
  constructor
  · rintro ⟨A, B, C, rfl⟩; exact isCPDecomp_tcaReconstruct A B C
  · intro h
    obtain ⟨u, hu⟩ := (isCPDecomp_iff_unweighted (by decide : 0 < 3)).mp h
    refine ⟨Matrix.of fun i r ↦ u r 0 i, Matrix.of fun j r ↦ u r 1 j,
      Matrix.of fun k r ↦ u r 2 k, ?_⟩
    rw [hu, tcaReconstruct_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1; funext k; fin_cases k <;> rfl

end TCACommSemiring

section TCAErrorAndRank

variable {I₁ I₂ I₃ : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- The third-order TCA reconstruction error `‖Y - tcaReconstruct A B C‖`. -/
noncomputable def tcaError {R : ℕ} (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜)
    (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜) : ℝ :=
  tensorFrobNorm (Y - tcaReconstruct A B C)

/-- Definitional expansion of `Matrix.tcaError`. -/
theorem tcaError_def {R : ℕ} (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜)
    (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜) :
    tcaError Y A B C = tensorFrobNorm (Y - tcaReconstruct A B C) := rfl
/-- Nonnegativity of `Matrix.tcaError`. -/
theorem tcaError_nonneg {R : ℕ} (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜)
    (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜) : 0 ≤ tcaError Y A B C := tensorFrobNorm_nonneg _
/-- Zero-error characterization: `tcaError Y A B C = 0` iff `tcaReconstruct A B C = Y`. -/
@[simp, grind =] theorem tcaError_eq_zero_iff {R : ℕ}
    {Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜} {A : Matrix (Fin I₁) (Fin R) 𝕜}
    {B : Matrix (Fin I₂) (Fin R) 𝕜} {C : Matrix (Fin I₃) (Fin R) 𝕜} :
    tcaError Y A B C = 0 ↔ tcaReconstruct A B C = Y := by
  rw [tcaError_def, tensorFrobNorm_eq_zero, sub_eq_zero, eq_comm]
/-- Over `ℝ`, `Matrix.tcaError` coincides with `Matrix.frobeniusNorm (Y - tcaReconstruct A B C)`. -/
theorem tcaError_eq_frobeniusNorm_real {R : ℕ}
    (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → ℝ)
    (A : Matrix (Fin I₁) (Fin R) ℝ) (B : Matrix (Fin I₂) (Fin R) ℝ)
    (C : Matrix (Fin I₃) (Fin R) ℝ) :
    tcaError Y A B C = frobeniusNorm (Y - tcaReconstruct A B C) :=
  tensorFrobNorm_eq_frobeniusNorm_real _

/-- The infimal TCA reconstruction error over all `R`-column factor triples `(A, B, C)`. -/
noncomputable def tcaMinError (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜) (R : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜), e = tcaError Y A B C}
/-- Definitional expansion of `Matrix.tcaMinError`. -/
theorem tcaMinError_def (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜) (R : ℕ) :
    tcaMinError Y R =
      sInf {e : ℝ | ∃ (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
        (C : Matrix (Fin I₃) (Fin R) 𝕜), e = tcaError Y A B C} := rfl
private lemma tcaMinError_bddBelow (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜) (R : ℕ) :
    BddBelow {e : ℝ | ∃ (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
      (C : Matrix (Fin I₃) (Fin R) 𝕜), e = tcaError Y A B C} :=
  ⟨0, by rintro _ ⟨A, B, C, rfl⟩; exact tcaError_nonneg Y A B C⟩
private lemma tcaMinError_nonempty (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜) (R : ℕ) :
    {e : ℝ | ∃ (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
      (C : Matrix (Fin I₃) (Fin R) 𝕜), e = tcaError Y A B C}.Nonempty :=
  ⟨tcaError Y 0 0 0, 0, 0, 0, rfl⟩
/-- Nonnegativity of `Matrix.tcaMinError`. -/
theorem tcaMinError_nonneg (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜) (R : ℕ) :
    0 ≤ tcaMinError Y R :=
  le_csInf (tcaMinError_nonempty Y R) (by rintro _ ⟨A, B, C, rfl⟩; exact tcaError_nonneg Y A B C)
/-- Any triple `(A, B, C)` bounds `Matrix.tcaMinError Y R ≤ tcaError Y A B C`. -/
theorem tcaMinError_le {R : ℕ} (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜)
    (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜) : tcaMinError Y R ≤ tcaError Y A B C :=
  csInf_le (tcaMinError_bddBelow Y R) ⟨A, B, C, rfl⟩

/-! ### 3. Tensor rank characterizations (`line 201`) -/

/-- Zero-error `R`-term TCA approximation is equivalent to `Matrix.IsCPDecomp Y R`. -/
theorem exists_tcaError_eq_zero_iff_isCPDecomp {R : ℕ}
    (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜) :
    (∃ (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
      (C : Matrix (Fin I₃) (Fin R) 𝕜), tcaError Y A B C = 0) ↔ IsCPDecomp Y R := by
  simp_rw [tcaError_eq_zero_iff]; exact exists_tcaReconstruct_eq_iff_isCPDecomp Y
/-- Zero-error `R`-term TCA approximation is equivalent to `Matrix.cpRank Y ≤ R`. -/
theorem exists_tcaError_eq_zero_iff_cpRank_le {R : ℕ}
    (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜) :
    (∃ (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
      (C : Matrix (Fin I₃) (Fin R) 𝕜), tcaError Y A B C = 0) ↔ cpRank Y ≤ R :=
  (exists_tcaError_eq_zero_iff_isCPDecomp Y).trans cpRank_le_iff.symm
/-- `Matrix.eCPRank Y` equals the minimal extended rank `R` achieving zero TCA error. -/
theorem eCPRank_eq_sInf_tcaError_eq_zero (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜) :
    eCPRank Y = sInf {r : ℕ∞ | ∃ R : ℕ, r = R ∧
      ∃ (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
        (C : Matrix (Fin I₃) (Fin R) 𝕜), tcaError Y A B C = 0} := by
  rw [eCPRank_def]; simp_rw [exists_tcaError_eq_zero_iff_isCPDecomp Y]
/-- `Matrix.cpRank Y` equals the minimum number `R` of TCA modes achieving zero error. -/
theorem cpRank_eq_sInf_tcaError_eq_zero (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜) :
    cpRank Y = sInf {R : ℕ | ∃ (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
      (C : Matrix (Fin I₃) (Fin R) 𝕜), tcaError Y A B C = 0} := by
  let S : Set ℕ := {R : ℕ | ∃ (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜), tcaError Y A B C = 0}
  have hmem : cpRank Y ∈ S := (exists_tcaError_eq_zero_iff_cpRank_le Y).mpr le_rfl
  exact le_antisymm ((exists_tcaError_eq_zero_iff_cpRank_le Y).mp (Nat.sInf_mem ⟨cpRank Y, hmem⟩))
    (Nat.sInf_le hmem)
/-- Whenever `Matrix.cpRank Y ≤ R`, the infimal TCA reconstruction error vanishes. -/
theorem tcaMinError_eq_zero_of_cpRank_le {R : ℕ}
    {Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜} (hR : cpRank Y ≤ R) :
    tcaMinError Y R = 0 := by
  obtain ⟨A, B, C, h0⟩ := (exists_tcaError_eq_zero_iff_cpRank_le Y).mpr hR
  exact le_antisymm (h0 ▸ tcaMinError_le Y A B C) (tcaMinError_nonneg Y R)

end TCAErrorAndRank

/-! ### 4. $R$-optimal TCA decompositions, Lemma 1, splitting, and symmetries -/

section OptimalDecomp

variable {I₁ I₂ I₃ R : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- A triple `(A, B, C)` of `R`-column factor matrices is an *$R$-optimal TCA decomposition* of `Y`
if it minimizes `tcaError Y` among all `R`-column factor triples. -/
def IsOptimalTCADecomp (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜) (R : ℕ)
    (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜) : Prop :=
  ∀ (A' : Matrix (Fin I₁) (Fin R) 𝕜) (B' : Matrix (Fin I₂) (Fin R) 𝕜)
    (C' : Matrix (Fin I₃) (Fin R) 𝕜), tcaError Y A B C ≤ tcaError Y A' B' C'
/-- Definitional expansion of `Matrix.IsOptimalTCADecomp`. -/
theorem isOptimalTCADecomp_def (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜)
    (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜) :
    IsOptimalTCADecomp Y R A B C ↔
      ∀ (A' : Matrix (Fin I₁) (Fin R) 𝕜) (B' : Matrix (Fin I₂) (Fin R) 𝕜)
        (C' : Matrix (Fin I₃) (Fin R) 𝕜), tcaError Y A B C ≤ tcaError Y A' B' C' := Iff.rfl
/-- `(A, B, C)` is `R`-optimal iff its TCA error attains the infimal error `tcaMinError Y R`. -/
theorem isOptimalTCADecomp_iff_tcaError_eq_tcaMinError
    {Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜} {A : Matrix (Fin I₁) (Fin R) 𝕜}
    {B : Matrix (Fin I₂) (Fin R) 𝕜} {C : Matrix (Fin I₃) (Fin R) 𝕜} :
    IsOptimalTCADecomp Y R A B C ↔ tcaError Y A B C = tcaMinError Y R := by
  refine ⟨fun hopt ↦ le_antisymm ?_ (tcaMinError_le Y A B C), fun heq A' B' C' ↦ ?_⟩
  · exact le_csInf (tcaMinError_nonempty Y R) (by rintro _ ⟨A', B', C', rfl⟩; exact hopt A' B' C')
  · rw [heq]; exact tcaMinError_le Y A' B' C'
/-- Any triple achieving zero error is `R`-optimal. -/
theorem isOptimalTCADecomp_of_tcaError_eq_zero {Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜}
    {A : Matrix (Fin I₁) (Fin R) 𝕜} {B : Matrix (Fin I₂) (Fin R) 𝕜}
    {C : Matrix (Fin I₃) (Fin R) 𝕜} (h0 : tcaError Y A B C = 0) :
    IsOptimalTCADecomp Y R A B C := fun A' B' C' ↦ h0.symm ▸ tcaError_nonneg Y A' B' C'
/-- Any triple reconstructing `Y` exactly is `R`-optimal. -/
theorem isOptimalTCADecomp_of_tcaReconstruct_eq {Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜}
    {A : Matrix (Fin I₁) (Fin R) 𝕜} {B : Matrix (Fin I₂) (Fin R) 𝕜}
    {C : Matrix (Fin I₃) (Fin R) 𝕜} (hrec : tcaReconstruct A B C = Y) :
    IsOptimalTCADecomp Y R A B C :=
  isOptimalTCADecomp_of_tcaError_eq_zero (tcaError_eq_zero_iff.mpr hrec)
/-- When an `R`-optimal decomposition exists, `tcaMinError Y R = 0` iff `cpRank Y ≤ R`. -/
theorem tcaMinError_eq_zero_iff_of_exists_optimal {Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜}
    (hex : ∃ (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
      (C : Matrix (Fin I₃) (Fin R) 𝕜), IsOptimalTCADecomp Y R A B C) :
    tcaMinError Y R = 0 ↔ cpRank Y ≤ R := by
  refine ⟨fun h0 ↦ ?_, tcaMinError_eq_zero_of_cpRank_le⟩
  obtain ⟨A, B, C, hopt⟩ := hex
  exact (exists_tcaError_eq_zero_iff_cpRank_le Y).mp
    ⟨A, B, C, (isOptimalTCADecomp_iff_tcaError_eq_tcaMinError.mp hopt).trans h0⟩
/-- Attained zero-error `R`-optimal TCA decomposition is equivalent to `cpRank Y ≤ R`. -/
theorem exists_isOptimalTCADecomp_and_tcaError_eq_zero_iff
    (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜) :
    (∃ (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
      (C : Matrix (Fin I₃) (Fin R) 𝕜), IsOptimalTCADecomp Y R A B C ∧ tcaError Y A B C = 0) ↔
      cpRank Y ≤ R := by
  constructor
  · rintro ⟨A, B, C, -, h0⟩
    exact (exists_tcaError_eq_zero_iff_cpRank_le Y).mp ⟨A, B, C, h0⟩
  · intro hR
    obtain ⟨A, B, C, h0⟩ := (exists_tcaError_eq_zero_iff_cpRank_le Y).mpr hR
    exact ⟨A, B, C, isOptimalTCADecomp_of_tcaError_eq_zero h0, h0⟩

end OptimalDecomp

section SplittingAndLemma1

/-- Explicit strictly increasing positive weights `α_i = 2 (i + 1) / ((m + 1)(m + 2))` on
`Fin (m + 1)` summing to `1`, matching the paper's splitting coefficients `α_0, ..., α_{ΔR}`. -/
noncomputable def splitWeights (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  2 * ((i.1 + 1 : ℕ) : ℝ) / (((m + 1) * (m + 2) : ℕ) : ℝ)

/-- Definitional expansion of `Matrix.splitWeights`. -/
theorem splitWeights_def (m : ℕ) (i : Fin (m + 1)) :
    splitWeights m i = 2 * ((i.1 + 1 : ℕ) : ℝ) / (((m + 1) * (m + 2) : ℕ) : ℝ) := rfl

/-- Positivity of every weight in `Matrix.splitWeights`. -/
theorem splitWeights_pos (m : ℕ) (i : Fin (m + 1)) : 0 < splitWeights m i := by
  rw [splitWeights_def]; positivity

/-- Nonvanishing of every weight in `Matrix.splitWeights`. -/
theorem splitWeights_ne_zero (m : ℕ) (i : Fin (m + 1)) : splitWeights m i ≠ 0 :=
  (splitWeights_pos m i).ne'

/-- Strict monotonicity of `Matrix.splitWeights`, ensuring pairwise distinct coefficients. -/
theorem splitWeights_strictMono (m : ℕ) : StrictMono (splitWeights m) := by
  intro i j hij; rw [splitWeights_def, splitWeights_def]
  have hden : (0 : ℝ) < (((m + 1) * (m + 2) : ℕ) : ℝ) := by positivity
  refine div_lt_div_of_pos_right ?_ hden
  have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
  push_cast; linarith

/-- Pairwise distinctness of `Matrix.splitWeights`. -/
theorem splitWeights_injective (m : ℕ) : Function.Injective (splitWeights m) :=
  (splitWeights_strictMono m).injective

private lemma two_mul_sum_fin_succ (m : ℕ) :
    2 * ∑ i : Fin (m + 1), (i.1 + 1) = (m + 1) * (m + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, mul_add]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; ring

/-- The weights `Matrix.splitWeights m` sum to `1`. -/
@[simp, grind =] theorem sum_splitWeights (m : ℕ) : ∑ i : Fin (m + 1), splitWeights m i = 1 := by
  have hnat : (2 * ∑ i : Fin (m + 1), ((i.1 + 1 : ℕ) : ℝ)) =
      (((m + 1) * (m + 2) : ℕ) : ℝ) := by exact_mod_cast two_mul_sum_fin_succ m
  have hden : (((m + 1) * (m + 2) : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [splitWeights_def, ← Finset.sum_div, ← Finset.mul_sum]; rw [hnat, div_self hden]

/-- Explicit column-splitting construction from the paper's proof of Lemma 1: given a rank-`rStar`
decomposition `(A, B, C)` with `0 < rStar ≤ R` and splitting weights `α : Fin (R - rStar + 1) → 𝕜`,
produces `R`-column matrices `(A', B', C')` keeping the first `rStar - 1` columns unchanged and
splitting the last column across the remaining `R - rStar + 1` positions via `α`. -/
def splitRankDecomp {I₁ I₂ I₃ rStar R : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (hr : 0 < rStar) (hle : rStar ≤ R)
    (A : Matrix (Fin I₁) (Fin rStar) 𝕜) (B : Matrix (Fin I₂) (Fin rStar) 𝕜)
    (C : Matrix (Fin I₃) (Fin rStar) 𝕜) (α : Fin (R - rStar + 1) → 𝕜) :
    Matrix (Fin I₁) (Fin R) 𝕜 × Matrix (Fin I₂) (Fin R) 𝕜 × Matrix (Fin I₃) (Fin R) 𝕜 :=
  ( Matrix.of fun i r ↦ if h : r.1 < rStar - 1 then A i ⟨r.1, by omega⟩
      else α ⟨r.1 - (rStar - 1), by omega⟩ * A i ⟨rStar - 1, by omega⟩,
    Matrix.of fun j r ↦
      if h : r.1 < rStar - 1 then B j ⟨r.1, by omega⟩ else B j ⟨rStar - 1, by omega⟩,
    Matrix.of fun k r ↦
      if h : r.1 < rStar - 1 then C k ⟨r.1, by omega⟩ else C k ⟨rStar - 1, by omega⟩ )

/-- Definitional expansion of `Matrix.splitRankDecomp`. -/
theorem splitRankDecomp_def {I₁ I₂ I₃ rStar R : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (hr : 0 < rStar) (hle : rStar ≤ R)
    (A : Matrix (Fin I₁) (Fin rStar) 𝕜) (B : Matrix (Fin I₂) (Fin rStar) 𝕜)
    (C : Matrix (Fin I₃) (Fin rStar) 𝕜) (α : Fin (R - rStar + 1) → 𝕜) :
    splitRankDecomp hr hle A B C α =
      ( Matrix.of fun i r ↦ if h : r.1 < rStar - 1 then A i ⟨r.1, by omega⟩
          else α ⟨r.1 - (rStar - 1), by omega⟩ * A i ⟨rStar - 1, by omega⟩,
        Matrix.of fun j r ↦
          if h : r.1 < rStar - 1 then B j ⟨r.1, by omega⟩ else B j ⟨rStar - 1, by omega⟩,
        Matrix.of fun k r ↦
          if h : r.1 < rStar - 1 then C k ⟨r.1, by omega⟩ else C k ⟨rStar - 1, by omega⟩ ) :=
  rfl

private lemma splitRankDecomp_entry_last {I₁ I₂ I₃ rStar R : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (hr : 0 < rStar) (hle : rStar ≤ R) (A : Matrix (Fin I₁) (Fin rStar) 𝕜)
    (B : Matrix (Fin I₂) (Fin rStar) 𝕜) (C : Matrix (Fin I₃) (Fin rStar) 𝕜)
    (α : Fin (R - rStar + 1) → 𝕜) (i : Fin I₁) :
    (splitRankDecomp hr hle A B C α).1 i ⟨rStar - 1, by omega⟩ =
      α ⟨0, Nat.succ_pos _⟩ * A i ⟨rStar - 1, by omega⟩ := by simp [splitRankDecomp_def]

/-- When `∑ i, α i = 1`, `Matrix.splitRankDecomp` preserves `Matrix.tcaReconstruct`. -/
theorem tcaReconstruct_splitRankDecomp {I₁ I₂ I₃ rStar R : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (hr : 0 < rStar) (hle : rStar ≤ R)
    (A : Matrix (Fin I₁) (Fin rStar) 𝕜) (B : Matrix (Fin I₂) (Fin rStar) 𝕜)
    (C : Matrix (Fin I₃) (Fin rStar) 𝕜) {α : Fin (R - rStar + 1) → 𝕜}
    (hsum : ∑ i : Fin (R - rStar + 1), α i = 1) :
    let d := splitRankDecomp hr hle A B C α
    tcaReconstruct d.1 d.2.1 d.2.2 = tcaReconstruct A B C := by
  dsimp only; ext θ; rw [tcaReconstruct_apply, tcaReconstruct_apply]
  let d := splitRankDecomp hr hle A B C α
  have hA (r : Fin R) : d.1 (θ 0) r = if h : r.1 < rStar - 1 then A (θ 0) ⟨r.1, by omega⟩
      else α ⟨r.1 - (rStar - 1), by omega⟩ * A (θ 0) ⟨rStar - 1, by omega⟩ := rfl
  have hB (r : Fin R) : d.2.1 (θ 1) r =
      if h : r.1 < rStar - 1 then B (θ 1) ⟨r.1, by omega⟩ else B (θ 1) ⟨rStar - 1, by omega⟩ := rfl
  have hC (r : Fin R) : d.2.2 (θ 2) r =
      if h : r.1 < rStar - 1 then C (θ 2) ⟨r.1, by omega⟩ else C (θ 2) ⟨rStar - 1, by omega⟩ := rfl
  have hsplit : (rStar - 1) + (R - rStar + 1) = R := by omega
  have hr_eq : (rStar - 1) + 1 = rStar := by omega
  let e := finCongr hsplit
  rw [← e.sum_comp, Fin.sum_univ_add]
  have hhead (t : Fin (rStar - 1)) : d.1 (θ 0) (e (Fin.castAdd (R - rStar + 1) t)) *
      d.2.1 (θ 1) (e (Fin.castAdd (R - rStar + 1) t)) *
      d.2.2 (θ 2) (e (Fin.castAdd (R - rStar + 1) t)) =
      A (θ 0) (finCongr hr_eq t.castSucc) * B (θ 1) (finCongr hr_eq t.castSucc) *
        C (θ 2) (finCongr hr_eq t.castSucc) := by
    have hlt : (e (Fin.castAdd (R - rStar + 1) t)).1 < rStar - 1 := by simp [e, t.isLt]
    rw [hA, hB, hC]; simp only [hlt, ↓reduceDIte]; rfl
  have htail (i : Fin (R - rStar + 1)) : d.1 (θ 0) (e (Fin.natAdd (rStar - 1) i)) *
      d.2.1 (θ 1) (e (Fin.natAdd (rStar - 1) i)) *
      d.2.2 (θ 2) (e (Fin.natAdd (rStar - 1) i)) =
      α i * (A (θ 0) ⟨rStar - 1, by omega⟩ * B (θ 1) ⟨rStar - 1, by omega⟩ *
        C (θ 2) ⟨rStar - 1, by omega⟩) := by
    have hge : ¬ (e (Fin.natAdd (rStar - 1) i)).1 < rStar - 1 := by simp [e]
    have hidx : (⟨(e (Fin.natAdd (rStar - 1) i)).1 - (rStar - 1), by omega⟩ :
        Fin (R - rStar + 1)) = i := by ext; simp [e]
    rw [hA, hB, hC]; simp only [hge, ↓reduceDIte, hidx]; ring
  rw [Finset.sum_congr rfl (fun t _ ↦ hhead t), Finset.sum_congr rfl (fun i _ ↦ htail i),
    ← Finset.sum_mul, hsum, one_mul]
  change (∑ t : Fin (rStar - 1), A (θ 0) (finCongr hr_eq t.castSucc) *
      B (θ 1) (finCongr hr_eq t.castSucc) * C (θ 2) (finCongr hr_eq t.castSucc)) +
      A (θ 0) (finCongr hr_eq (Fin.last (rStar - 1))) *
        B (θ 1) (finCongr hr_eq (Fin.last (rStar - 1))) *
        C (θ 2) (finCongr hr_eq (Fin.last (rStar - 1))) = _
  rw [← Fin.sum_univ_castSucc (fun t : Fin ((rStar - 1) + 1) ↦
    A (θ 0) (finCongr hr_eq t) * B (θ 1) (finCongr hr_eq t) * C (θ 2) (finCongr hr_eq t))]
  exact Fintype.sum_equiv (finCongr hr_eq) _ _ fun _ ↦ rfl

private lemma sum_ofReal_splitWeights {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) :
    ∑ i : Fin (m + 1), (splitWeights m i : 𝕜) = 1 := by
  have hs : (∑ i : Fin (m + 1), splitWeights m i) = 1 := sum_splitWeights m
  calc ∑ i : Fin (m + 1), (splitWeights m i : 𝕜)
      = ((∑ i : Fin (m + 1), splitWeights m i : ℝ) : 𝕜) := by push_cast; rfl
    _ = (1 : 𝕜) := by rw [hs]; simp

/-- Explicit `R`-term reconstruction witness for any tensor `Y` with `cpRank Y ≤ R`, built via
`Matrix.splitRankDecomp` and `Matrix.splitWeights` when `0 < cpRank Y` and zero-padding when
`cpRank Y = 0`. -/
theorem exists_tcaReconstruct_eq_of_cpRank_le {I₁ I₂ I₃ R : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜} (hR : cpRank Y ≤ R) :
    ∃ (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
      (C : Matrix (Fin I₃) (Fin R) 𝕜), tcaReconstruct A B C = Y := by
  by_cases h0 : cpRank Y = 0
  · have hY : Y = 0 := cpRank_eq_zero_iff.mp h0
    subst hY; exact ⟨0, 0, 0, tcaReconstruct_zero_left 0 0⟩
  · have hr : 0 < cpRank Y := Nat.pos_of_ne_zero h0
    obtain ⟨A₀, B₀, C₀, hrec₀⟩ :=
      (exists_tcaReconstruct_eq_iff_isCPDecomp Y).mpr (isCPDecomp_cpRank Y)
    let d := splitRankDecomp hr hR A₀ B₀ C₀ (fun i ↦ (splitWeights (R - cpRank Y) i : 𝕜))
    exact ⟨d.1, d.2.1, d.2.2,
      (tcaReconstruct_splitRankDecomp hr hR A₀ B₀ C₀ (sum_ofReal_splitWeights _)).trans hrec₀⟩

/-- **Lemma 1** (`CHAOS_revision_1.tex:203-214`): Every `$R$-optimal` TCA decomposition `(A, B, C)`
of a tensor `Y` with `cpRank Y ≤ R` (in particular for `cpRank Y < R`) reconstructs `Y` exactly
with zero error. -/
theorem lemma1_optimalTCADecomp_reconstruct {I₁ I₂ I₃ R : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜} (hR : cpRank Y ≤ R)
    {A : Matrix (Fin I₁) (Fin R) 𝕜} {B : Matrix (Fin I₂) (Fin R) 𝕜}
    {C : Matrix (Fin I₃) (Fin R) 𝕜} (hopt : IsOptimalTCADecomp Y R A B C) :
    tcaReconstruct A B C = Y ∧ tcaError Y A B C = 0 := by
  obtain ⟨A₀, B₀, C₀, hrec₀⟩ := exists_tcaReconstruct_eq_of_cpRank_le hR
  have hle : tcaError Y A B C ≤ 0 := (hopt A₀ B₀ C₀).trans_eq (tcaError_eq_zero_iff.mpr hrec₀)
  have herr : tcaError Y A B C = 0 := le_antisymm hle (tcaError_nonneg Y A B C)
  exact ⟨tcaError_eq_zero_iff.mp herr, herr⟩

/-- In a minimal-rank reconstruction `tcaReconstruct A B C = Y` with `R = cpRank Y` columns, every
column of `A`, `B`, and `C` is nonzero. -/
theorem col_ne_zero_of_tcaReconstruct_eq_of_eq_cpRank {I₁ I₂ I₃ : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    {Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜}
    {A : Matrix (Fin I₁) (Fin (cpRank Y)) 𝕜} {B : Matrix (Fin I₂) (Fin (cpRank Y)) 𝕜}
    {C : Matrix (Fin I₃) (Fin (cpRank Y)) 𝕜} (hrec : tcaReconstruct A B C = Y)
    (r₀ : Fin (cpRank Y)) : A.col r₀ ≠ 0 ∧ B.col r₀ ≠ 0 ∧ C.col r₀ ≠ 0 := by
  let colFam : Fin (cpRank Y) → (k : Fin 3) → Fin (![I₁, I₂, I₃] k) → 𝕜 := fun r ↦
    Fin.cons (A.col r) (Fin.cons (B.col r) (Fin.cons (C.col r) finZeroElim))
  have hterm_ne : outerProd (colFam r₀) ≠ 0 := by
    intro hzero
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos r₀).ne'
    let r₀' : Fin (m + 1) := finCongr hm r₀
    let e : Fin (m + 1) ≃ Fin (cpRank Y) := (finCongr hm).symm
    let u : Fin m → (k : Fin 3) → Fin (![I₁, I₂, I₃] k) → 𝕜 := fun j ↦ colFam (e (r₀'.succAbove j))
    have hsum : Y = ∑ j : Fin m, outerProd (u j) := by
      rw [← hrec, tcaReconstruct_def, ← e.sum_comp, Fin.sum_univ_succAbove _ r₀']
      have her₀ : e r₀' = r₀ := by simp [r₀', e]
      change outerProd (colFam (e r₀')) + ∑ j : Fin m, outerProd (u j) = _
      rw [her₀, hzero, zero_add]
    have hle := cpRank_le_of_isCPDecomp
      ((isCPDecomp_iff_unweighted (by decide : 0 < 3)).mpr ⟨u, hsum⟩)
    omega
  refine ⟨fun hA ↦ hterm_ne ?_, fun hB ↦ hterm_ne ?_, fun hC ↦ hterm_ne ?_⟩
  · ext θ; rw [outerProd_apply, Fin.prod_univ_three]
    have h0 : colFam r₀ 0 (θ 0) = 0 := by change A.col r₀ (θ 0) = 0; rw [hA]; rfl
    rw [h0, zero_mul, zero_mul]; rfl
  · ext θ; rw [outerProd_apply, Fin.prod_univ_three]
    have h1 : colFam r₀ 1 (θ 1) = 0 := by change B.col r₀ (θ 1) = 0; rw [hB]; rfl
    rw [h1, mul_zero, zero_mul]; rfl
  · ext θ; rw [outerProd_apply, Fin.prod_univ_three]
    have h2 : colFam r₀ 2 (θ 2) = 0 := by change C.col r₀ (θ 2) = 0; rw [hC]; rfl
    rw [h2, mul_zero]; rfl

end SplittingAndLemma1

section NonUniquenessAndInvariances

variable {I₁ I₂ I₃ R : ℕ} {𝕜 : Type*}

/-- **Non-uniqueness for `cpRank Y < R` (nonzero tensors)** (`line 216`): every nonzero tensor
`Y ≠ 0` with `cpRank Y < R` admits at least two distinct `R`-optimal TCA decompositions,
constructed directly via the paper's splitting proof (`Matrix.splitRankDecomp`). -/
theorem exists_two_optimalTCADecomp_of_cpRank_lt_of_ne_zero [RCLike 𝕜]
    {Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜} (hY : Y ≠ 0) (hR : cpRank Y < R) :
    ∃ (A₁ : Matrix (Fin I₁) (Fin R) 𝕜) (B₁ : Matrix (Fin I₂) (Fin R) 𝕜)
      (C₁ : Matrix (Fin I₃) (Fin R) 𝕜)
      (A₂ : Matrix (Fin I₁) (Fin R) 𝕜) (B₂ : Matrix (Fin I₂) (Fin R) 𝕜)
      (C₂ : Matrix (Fin I₃) (Fin R) 𝕜),
      IsOptimalTCADecomp Y R A₁ B₁ C₁ ∧ IsOptimalTCADecomp Y R A₂ B₂ C₂ ∧
      (A₁, B₁, C₁) ≠ (A₂, B₂, C₂) := by
  have hr : 0 < cpRank Y := Nat.pos_of_ne_zero (mt cpRank_eq_zero_iff.mp hY)
  have hle : cpRank Y ≤ R := hR.le
  obtain ⟨A₀, B₀, C₀, hrec₀⟩ :=
    (exists_tcaReconstruct_eq_iff_isCPDecomp Y).mpr (isCPDecomp_cpRank Y)
  let m := R - cpRank Y; have hm : 1 ≤ m := Nat.sub_pos_of_lt hR
  let α₁ : Fin (m + 1) → 𝕜 := fun i ↦ (splitWeights m i : 𝕜)
  let σ01 : Equiv.Perm (Fin (m + 1)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  let α₂ : Fin (m + 1) → 𝕜 := fun i ↦ α₁ (σ01 i)
  have hsum₁ : ∑ i : Fin (m + 1), α₁ i = 1 := sum_ofReal_splitWeights m
  have hsum₂ : ∑ i : Fin (m + 1), α₂ i = 1 := by
    change ∑ i : Fin (m + 1), α₁ (σ01 i) = 1; rw [Equiv.sum_comp σ01 α₁, hsum₁]
  let d₁ := splitRankDecomp hr hle A₀ B₀ C₀ α₁
  let d₂ := splitRankDecomp hr hle A₀ B₀ C₀ α₂
  refine ⟨d₁.1, d₁.2.1, d₁.2.2, d₂.1, d₂.2.1, d₂.2.2,
    isOptimalTCADecomp_of_tcaReconstruct_eq
      ((tcaReconstruct_splitRankDecomp hr hle A₀ B₀ C₀ hsum₁).trans hrec₀),
    isOptimalTCADecomp_of_tcaReconstruct_eq
      ((tcaReconstruct_splitRankDecomp hr hle A₀ B₀ C₀ hsum₂).trans hrec₀), fun heq ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp
    (col_ne_zero_of_tcaReconstruct_eq_of_eq_cpRank hrec₀ ⟨cpRank Y - 1, by omega⟩).1
  have hentry := congr_fun (congr_fun (congrArg Prod.fst heq) i₀) ⟨cpRank Y - 1, by omega⟩
  dsimp only [d₁, d₂] at hentry
  rw [splitRankDecomp_entry_last, splitRankDecomp_entry_last] at hentry
  have hα : α₁ ⟨0, Nat.succ_pos _⟩ = α₂ ⟨0, Nat.succ_pos _⟩ := mul_right_cancel₀ hi₀ hentry
  have hαR : splitWeights m ⟨0, Nat.succ_pos _⟩ = splitWeights m ⟨1, by omega⟩ := by
    apply RCLike.ofReal_injective (K := 𝕜); simpa [α₁, α₂, σ01] using hα
  have hval := congrArg Fin.val (splitWeights_injective m hαR)
  simp at hval

private lemma infinite_optimalTCADecomp_zero [RCLike 𝕜]
    (hdim : 0 < I₁ ∨ 0 < I₂ ∨ 0 < I₃) (hR : 0 < R) :
    Infinite {d : Matrix (Fin I₁) (Fin R) 𝕜 × Matrix (Fin I₂) (Fin R) 𝕜 ×
      Matrix (Fin I₃) (Fin R) 𝕜 // IsOptimalTCADecomp (0 : _) R d.1 d.2.1 d.2.2} := by
  rcases hdim with h1 | h2 | h3
  · refine Infinite.of_injective (fun t : ℝ ↦
      (⟨(Matrix.of fun i r ↦ if i.1 = 0 ∧ r.1 = 0 then (t : 𝕜) else 0, 0, 0),
        isOptimalTCADecomp_of_tcaReconstruct_eq (tcaReconstruct_zero_mid _ 0)⟩ :
        {d : Matrix (Fin I₁) (Fin R) 𝕜 × Matrix (Fin I₂) (Fin R) 𝕜 ×
          Matrix (Fin I₃) (Fin R) 𝕜 // IsOptimalTCADecomp (0 : _) R d.1 d.2.1 d.2.2}))
      fun t₁ t₂ ht ↦ RCLike.ofReal_injective (K := 𝕜) <| by
        simpa using congr_fun (congr_fun (congrArg (fun x ↦ x.1.1) ht) ⟨0, h1⟩) ⟨0, hR⟩
  · refine Infinite.of_injective (fun t : ℝ ↦
      (⟨(0, Matrix.of fun j r ↦ if j.1 = 0 ∧ r.1 = 0 then (t : 𝕜) else 0, 0),
        isOptimalTCADecomp_of_tcaReconstruct_eq (tcaReconstruct_zero_left _ 0)⟩ :
        {d : Matrix (Fin I₁) (Fin R) 𝕜 × Matrix (Fin I₂) (Fin R) 𝕜 ×
          Matrix (Fin I₃) (Fin R) 𝕜 // IsOptimalTCADecomp (0 : _) R d.1 d.2.1 d.2.2}))
      fun t₁ t₂ ht ↦ RCLike.ofReal_injective (K := 𝕜) <| by
        simpa using congr_fun (congr_fun (congrArg (fun x ↦ x.1.2.1) ht) ⟨0, h2⟩) ⟨0, hR⟩
  · refine Infinite.of_injective (fun t : ℝ ↦
      (⟨(0, 0, Matrix.of fun k r ↦ if k.1 = 0 ∧ r.1 = 0 then (t : 𝕜) else 0),
        isOptimalTCADecomp_of_tcaReconstruct_eq (tcaReconstruct_zero_left 0 _)⟩ :
        {d : Matrix (Fin I₁) (Fin R) 𝕜 × Matrix (Fin I₂) (Fin R) 𝕜 ×
          Matrix (Fin I₃) (Fin R) 𝕜 // IsOptimalTCADecomp (0 : _) R d.1 d.2.1 d.2.2}))
      fun t₁ t₂ ht ↦ RCLike.ofReal_injective (K := 𝕜) <| by
        simpa using congr_fun (congr_fun (congrArg (fun x ↦ x.1.2.2) ht) ⟨0, h3⟩) ⟨0, hR⟩

/-- **Non-uniqueness for `cpRank Y < R` on positive-dimension tensors** (`line 216`): whenever
`0 < I₁ ∨ 0 < I₂ ∨ 0 < I₃` and `cpRank Y < R` (covering both `Y ≠ 0` and `Y = 0` with `1 ≤ R`),
`R`-optimal TCA decompositions are not unique. -/
theorem exists_two_optimalTCADecomp_of_cpRank_lt [RCLike 𝕜] (hdim : 0 < I₁ ∨ 0 < I₂ ∨ 0 < I₃)
    {Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜} (hR : cpRank Y < R) :
    ∃ (A₁ : Matrix (Fin I₁) (Fin R) 𝕜) (B₁ : Matrix (Fin I₂) (Fin R) 𝕜)
      (C₁ : Matrix (Fin I₃) (Fin R) 𝕜)
      (A₂ : Matrix (Fin I₁) (Fin R) 𝕜) (B₂ : Matrix (Fin I₂) (Fin R) 𝕜)
      (C₂ : Matrix (Fin I₃) (Fin R) 𝕜),
      IsOptimalTCADecomp Y R A₁ B₁ C₁ ∧ IsOptimalTCADecomp Y R A₂ B₂ C₂ ∧
      (A₁, B₁, C₁) ≠ (A₂, B₂, C₂) := by
  by_cases hY : Y = 0
  · subst hY
    have : Infinite {d : Matrix (Fin I₁) (Fin R) 𝕜 × Matrix (Fin I₂) (Fin R) 𝕜 ×
        Matrix (Fin I₃) (Fin R) 𝕜 // IsOptimalTCADecomp (0 : _) R d.1 d.2.1 d.2.2} :=
      infinite_optimalTCADecomp_zero hdim (by rw [cpRank_zero] at hR; exact hR)
    obtain ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩, hne⟩ := exists_pair_ne
      {d : Matrix (Fin I₁) (Fin R) 𝕜 × Matrix (Fin I₂) (Fin R) 𝕜 ×
        Matrix (Fin I₃) (Fin R) 𝕜 // IsOptimalTCADecomp (0 : _) R d.1 d.2.1 d.2.2}
    exact ⟨d₁.1, d₁.2.1, d₁.2.2, d₂.1, d₂.2.1, d₂.2.2, hd₁, hd₂, fun h ↦ hne (Subtype.ext h)⟩
  · exact exists_two_optimalTCADecomp_of_cpRank_lt_of_ne_zero hY hR

/-- **Infinitely many `R`-optimal decompositions for `cpRank Y < R` (nonzero tensors)**
(`line 216`): every nonzero tensor `Y ≠ 0` with `cpRank Y < R` admits infinitely many
`R`-optimal TCA decompositions. -/
theorem infinite_optimalTCADecomp_of_cpRank_lt_of_ne_zero [RCLike 𝕜]
    {Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜} (hY : Y ≠ 0) (hR : cpRank Y < R) :
    Infinite {d : Matrix (Fin I₁) (Fin R) 𝕜 × Matrix (Fin I₂) (Fin R) 𝕜 ×
      Matrix (Fin I₃) (Fin R) 𝕜 // IsOptimalTCADecomp Y R d.1 d.2.1 d.2.2} := by
  have hr : 0 < cpRank Y := Nat.pos_of_ne_zero (mt cpRank_eq_zero_iff.mp hY)
  have hle : cpRank Y ≤ R := hR.le
  obtain ⟨A₀, B₀, C₀, hrec₀⟩ :=
    (exists_tcaReconstruct_eq_iff_isCPDecomp Y).mpr (isCPDecomp_cpRank Y)
  let m := R - cpRank Y; have hm : 1 ≤ m := Nat.sub_pos_of_lt hR
  let α : ℝ → Fin (m + 1) → 𝕜 := fun t i ↦
    if i.1 = 0 then (t : 𝕜) else if i.1 = 1 then ((1 - t : ℝ) : 𝕜) else 0
  have hsum : ∀ t : ℝ, ∑ i : Fin (m + 1), α t i = 1 := fun t ↦ by
    let s0 : Fin (m + 1) := ⟨0, by omega⟩; let s1 : Fin (m + 1) := ⟨1, by omega⟩
    have hs01 : s0 ≠ s1 := Fin.ne_of_val_ne (by simp [s0, s1])
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hs01.symm, Finset.mem_univ _⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase s0).erase s1, α t i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have h0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      have h1 : i.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp only [α, h0, ↓reduceIte, h1]
    have ha0 : α t s0 = (t : 𝕜) := by simp [α, s0]
    have ha1 : α t s1 = ((1 - t : ℝ) : 𝕜) := by simp [α, s1]
    rw [ha0, ha1, hrest, add_zero]; push_cast; ring
  let f : ℝ → {d : Matrix (Fin I₁) (Fin R) 𝕜 × Matrix (Fin I₂) (Fin R) 𝕜 ×
      Matrix (Fin I₃) (Fin R) 𝕜 // IsOptimalTCADecomp Y R d.1 d.2.1 d.2.2} :=
    fun t ↦ ⟨splitRankDecomp hr hle A₀ B₀ C₀ (α t),
      isOptimalTCADecomp_of_tcaReconstruct_eq
        ((tcaReconstruct_splitRankDecomp hr hle A₀ B₀ C₀ (hsum t)).trans hrec₀)⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp
    (col_ne_zero_of_tcaReconstruct_eq_of_eq_cpRank hrec₀ ⟨cpRank Y - 1, by omega⟩).1
  refine Infinite.of_injective f fun t₁ t₂ ht ↦ RCLike.ofReal_injective (K := 𝕜) ?_
  have hA := congr_fun (congr_fun (congrArg (fun x ↦ x.1.1) ht) i₀) ⟨cpRank Y - 1, by omega⟩
  dsimp only [f] at hA; rw [splitRankDecomp_entry_last, splitRankDecomp_entry_last] at hA
  simpa [α] using mul_right_cancel₀ hi₀ hA

/-- **Infinitely many `R`-optimal decompositions for `cpRank Y < R`** (`line 216`): whenever
`0 < I₁ ∨ 0 < I₂ ∨ 0 < I₃` and `cpRank Y < R`, the subtype of `R`-optimal TCA decompositions of
`Y` is infinite. -/
theorem infinite_optimalTCADecomp_of_cpRank_lt [RCLike 𝕜] (hdim : 0 < I₁ ∨ 0 < I₂ ∨ 0 < I₃)
    {Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜} (hR : cpRank Y < R) :
    Infinite {d : Matrix (Fin I₁) (Fin R) 𝕜 × Matrix (Fin I₂) (Fin R) 𝕜 ×
      Matrix (Fin I₃) (Fin R) 𝕜 // IsOptimalTCADecomp Y R d.1 d.2.1 d.2.2} := by
  by_cases hY : Y = 0
  · subst hY; exact infinite_optimalTCADecomp_zero hdim (by rw [cpRank_zero] at hR; exact hR)
  · exact infinite_optimalTCADecomp_of_cpRank_lt_of_ne_zero hY hR

/-- **Scaling invariance of `Matrix.tcaReconstruct`** (`line 221`): replacing
`(a_r, b_r, c_r)` by `((α r)⁻¹ a_r, b_r, (α r) c_r)` for nonzero scalars `α r ≠ 0` leaves
the reconstructed tensor unchanged. -/
theorem tcaReconstruct_scale_cols [Field 𝕜] (A : Matrix (Fin I₁) (Fin R) 𝕜)
    (B : Matrix (Fin I₂) (Fin R) 𝕜) (C : Matrix (Fin I₃) (Fin R) 𝕜)
    {α : Fin R → 𝕜} (hα : ∀ r : Fin R, α r ≠ 0) :
    tcaReconstruct (A * diagonal (fun r ↦ (α r)⁻¹)) B (C * diagonal α) =
      tcaReconstruct A B C := by
  ext θ; simp only [tcaReconstruct_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hA : (A * diagonal (fun r ↦ (α r)⁻¹)) (θ 0) r = A (θ 0) r * (α r)⁻¹ :=
    Matrix.mul_diagonal _ _ (θ 0) r
  have hC : (C * diagonal α) (θ 2) r = C (θ 2) r * α r := Matrix.mul_diagonal _ _ (θ 2) r
  rw [hA, hC]
  calc (A (θ 0) r * (α r)⁻¹) * B (θ 1) r * (C (θ 2) r * α r)
      = ((α r)⁻¹ * α r) * (A (θ 0) r * B (θ 1) r * C (θ 2) r) := by ring
    _ = A (θ 0) r * B (θ 1) r * C (θ 2) r := by rw [inv_mul_cancel₀ (hα r), one_mul]

/-- Scaling invariance of `Matrix.tcaError`. -/
theorem tcaError_scale_cols [RCLike 𝕜] (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜)
    (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜) {α : Fin R → 𝕜} (hα : ∀ r : Fin R, α r ≠ 0) :
    tcaError Y (A * diagonal (fun r ↦ (α r)⁻¹)) B (C * diagonal α) = tcaError Y A B C := by
  rw [tcaError_def, tcaError_def, tcaReconstruct_scale_cols A B C hα]
/-- Scaling invariance of `Matrix.IsOptimalTCADecomp`. -/
theorem isOptimalTCADecomp_scale_cols_iff [RCLike 𝕜]
    (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜)
    (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜) {α : Fin R → 𝕜} (hα : ∀ r : Fin R, α r ≠ 0) :
    IsOptimalTCADecomp Y R (A * diagonal (fun r ↦ (α r)⁻¹)) B (C * diagonal α) ↔
      IsOptimalTCADecomp Y R A B C := by
  simp only [isOptimalTCADecomp_def, tcaError_scale_cols Y A B C hα]
/-- Uniform scalar rescaling invariance `(c⁻¹ • A, B, c • C)` for `c ≠ 0`. -/
theorem tcaReconstruct_smul_inv_smul [Field 𝕜] (A : Matrix (Fin I₁) (Fin R) 𝕜)
    (B : Matrix (Fin I₂) (Fin R) 𝕜) (C : Matrix (Fin I₃) (Fin R) 𝕜) {c : 𝕜} (hc : c ≠ 0) :
    tcaReconstruct (c⁻¹ • A) B (c • C) = tcaReconstruct A B C := by
  have hA : c⁻¹ • A = A * diagonal (fun _ : Fin R ↦ c⁻¹) := by
    ext i r; simp [Matrix.mul_diagonal, mul_comm]
  have hC : c • C = C * diagonal (fun _ : Fin R ↦ c) := by
    ext k r; simp [Matrix.mul_diagonal, mul_comm]
  rw [hA, hC]; exact tcaReconstruct_scale_cols A B C fun _ ↦ hc
/-- **Permutation invariance of `Matrix.tcaReconstruct`** (`line 221`): jointly permuting the
columns of `A`, `B`, and `C` by `σ : Equiv.Perm (Fin R)` leaves the reconstruction unchanged. -/
theorem tcaReconstruct_permute_cols [CommSemiring 𝕜] (A : Matrix (Fin I₁) (Fin R) 𝕜)
    (B : Matrix (Fin I₂) (Fin R) 𝕜) (C : Matrix (Fin I₃) (Fin R) 𝕜) (σ : Equiv.Perm (Fin R)) :
    tcaReconstruct (A.submatrix id σ) (B.submatrix id σ) (C.submatrix id σ) =
      tcaReconstruct A B C := by
  ext θ; simp only [tcaReconstruct_apply]
  exact Equiv.sum_comp (σ : Fin R ≃ Fin R) fun r ↦ A (θ 0) r * B (θ 1) r * C (θ 2) r
/-- Permutation invariance of `Matrix.tcaError`. -/
theorem tcaError_permute_cols [RCLike 𝕜] (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜)
    (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜) (σ : Equiv.Perm (Fin R)) :
    tcaError Y (A.submatrix id σ) (B.submatrix id σ) (C.submatrix id σ) = tcaError Y A B C := by
  rw [tcaError_def, tcaError_def, tcaReconstruct_permute_cols A B C σ]
/-- Permutation invariance of `Matrix.IsOptimalTCADecomp`. -/
theorem isOptimalTCADecomp_permute_cols_iff [RCLike 𝕜]
    (Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜)
    (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜) (σ : Equiv.Perm (Fin R)) :
    IsOptimalTCADecomp Y R (A.submatrix id σ) (B.submatrix id σ) (C.submatrix id σ) ↔
      IsOptimalTCADecomp Y R A B C := by
  simp only [isOptimalTCADecomp_def, tcaError_permute_cols Y A B C σ]

end NonUniquenessAndInvariances

/-! ### 5. Concrete `2 × 2 × 2` TCA and border-rank witnesses -/

section Witnesses

/-- The `2 × 2 × 2` real diagonal identity tensor taking value `1` when
`(θ 0 : ℕ) = θ 1 ∧ (θ 1 : ℕ) = θ 2` and `0` otherwise. -/
def idTensor3FinTwo : ((k : Fin 3) → Fin (![2, 2, 2] k)) → ℝ :=
  fun θ ↦ if (θ 0 : ℕ) = θ 1 ∧ (θ 1 : ℕ) = θ 2 then 1 else 0
/-- Definitional expansion of `Matrix.idTensor3FinTwo`. -/
theorem idTensor3FinTwo_def :
    idTensor3FinTwo = fun θ : (k : Fin 3) → Fin (![2, 2, 2] k) ↦
      if (θ 0 : ℕ) = θ 1 ∧ (θ 1 : ℕ) = θ 2 then (1 : ℝ) else 0 := rfl
/-- Coordinate evaluation of `Matrix.idTensor3FinTwo`. -/
@[simp, grind =] theorem idTensor3FinTwo_apply (θ : (k : Fin 3) → Fin (![2, 2, 2] k)) :
    idTensor3FinTwo θ = if (θ 0 : ℕ) = θ 1 ∧ (θ 1 : ℕ) = θ 2 then 1 else 0 := rfl
/-- `Matrix.idTensor3FinTwo` is nonzero. -/
theorem idTensor3FinTwo_ne_zero : idTensor3FinTwo ≠ 0 := fun h ↦ by
  have h0 := congr_fun h (fun k ↦ ⟨0, by fin_cases k <;> decide⟩)
  simp [idTensor3FinTwo_apply] at h0
private def fin2TripleEquiv : (Fin 2 × Fin 2 × Fin 2) ≃ ((k : Fin 3) → Fin (![2, 2, 2] k)) where
  toFun abc k := match k with
    | ⟨0, _⟩ => abc.1 | ⟨1, _⟩ => abc.2.1 | ⟨2, _⟩ => abc.2.2
  invFun θ := (θ 0, θ 1, θ 2)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv θ := funext fun k ↦ by fin_cases k <;> rfl
/-- Exact `2`-column TCA reconstruction of `Matrix.idTensor3FinTwo` using identity matrices. -/
theorem tcaReconstruct_idTensor3FinTwo_two :
    tcaReconstruct (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = idTensor3FinTwo := by
  ext θ; obtain ⟨⟨a, b, c⟩, rfl⟩ := fin2TripleEquiv.surjective θ
  rw [tcaReconstruct_apply, idTensor3FinTwo_apply, Fin.sum_univ_two]
  have heq0 : (fin2TripleEquiv (a, b, c) 0 : Fin 2) = a := rfl
  have heq1 : (fin2TripleEquiv (a, b, c) 1 : Fin 2) = b := rfl
  have heq2 : (fin2TripleEquiv (a, b, c) 2 : Fin 2) = c := rfl
  rw [heq0, heq1, heq2]; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Matrix.one_apply]
/-- The identity factor triple `(1, 1, 1)` is a `2`-optimal TCA decomposition of
`Matrix.idTensor3FinTwo`. -/
theorem isOptimalTCADecomp_idTensor3FinTwo_two :
    IsOptimalTCADecomp idTensor3FinTwo 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 :=
  isOptimalTCADecomp_of_tcaReconstruct_eq tcaReconstruct_idTensor3FinTwo_two
/-- `Matrix.idTensor3FinTwo` has CP rank exactly `2`. -/
theorem cpRank_idTensor3FinTwo : cpRank idTensor3FinTwo = 2 := by
  have hle : cpRank idTensor3FinTwo ≤ 2 := by
    rw [← tcaReconstruct_idTensor3FinTwo_two]
    exact cpRank_tcaReconstruct_le (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  let constCol : Fin (![2, 2, 2] 0) → (j : {j : Fin 3 // j ≠ 0}) → Fin (![2, 2, 2] j) :=
    fun c j ↦ ⟨c.1, by
      obtain ⟨k, hk⟩ := j; fin_cases k <;> [exact absurd rfl hk; exact c.isLt; exact c.isLt]⟩
  let P : Matrix ((j : {j : Fin 3 // j ≠ 0}) → Fin (![2, 2, 2] j)) (Fin (![2, 2, 2] 0)) ℝ :=
    Matrix.of fun rest c ↦ if rest = constCol c then 1 else 0
  have hmul : modeUnfold (0 : Fin 3) idTensor3FinTwo * P =
      (1 : Matrix (Fin (![2, 2, 2] 0)) (Fin (![2, 2, 2] 0)) ℝ) := by
    ext i c; rw [Matrix.mul_apply]
    have hsum : (∑ rest : (j : {j : Fin 3 // j ≠ 0}) → Fin (![2, 2, 2] j),
        modeUnfold (0 : Fin 3) idTensor3FinTwo i rest * P rest c) =
        modeUnfold (0 : Fin 3) idTensor3FinTwo i (constCol c) := by
      rw [Finset.sum_eq_single (constCol c)]
      · have hP : P (constCol c) c = 1 := by
          change (if constCol c = constCol c then (1 : ℝ) else 0) = 1; simp
        rw [hP, mul_one]
      · intro rest _ hne
        have hP : P rest c = 0 := by
          change (if rest = constCol c then (1 : ℝ) else 0) = 0; simp [hne]
        rw [hP, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, modeUnfold_apply, idTensor3FinTwo_apply, Matrix.one_apply]
    have hv0 : ((if h : (0 : Fin 3) = 0 then h ▸ i else
        constCol c ⟨0, h⟩ : Fin (![2, 2, 2] 0)) : ℕ) = i.1 := by simp
    have hv1 : ((if h : (1 : Fin 3) = 0 then h ▸ i else
        constCol c ⟨1, h⟩ : Fin (![2, 2, 2] 1)) : ℕ) = c.1 := by simp [constCol]
    have hv2 : ((if h : (2 : Fin 3) = 0 then h ▸ i else
        constCol c ⟨2, h⟩ : Fin (![2, 2, 2] 2)) : ℕ) = c.1 := by simp [constCol]
    rw [hv0, hv1, hv2]; simp only [Fin.val_inj, and_true]
  have hge : 2 ≤ cpRank idTensor3FinTwo := by
    calc 2 = (1 : Matrix (Fin (![2, 2, 2] 0)) (Fin (![2, 2, 2] 0)) ℝ).rank := by
          rw [Matrix.rank_one, Fintype.card_fin]; rfl
      _ = (modeUnfold (0 : Fin 3) idTensor3FinTwo * P).rank := by rw [hmul]
      _ ≤ (modeUnfold (0 : Fin 3) idTensor3FinTwo).rank := rank_mul_le_left _ P
      _ ≤ cpRank idTensor3FinTwo := rank_modeUnfold_le_cpRank (0 : Fin 3) idTensor3FinTwo
  omega
/-- **Concrete `2 × 2 × 2` TCA witness**: exhibits `Y = idTensor3FinTwo ≠ 0` with `cpRank Y = 2`,
exact `2`-optimal reconstruction, and two distinct `3`-optimal exact reconstructions. -/
theorem tcaWitnessFinTwo :
    idTensor3FinTwo ≠ 0 ∧ cpRank idTensor3FinTwo = 2 ∧
    IsOptimalTCADecomp idTensor3FinTwo 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ∧
    tcaReconstruct (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = idTensor3FinTwo ∧
    tcaError idTensor3FinTwo (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 ∧
    ∃ (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix (Fin 2) (Fin 3) ℝ),
      IsOptimalTCADecomp idTensor3FinTwo 3 A₁ B₁ C₁ ∧
      IsOptimalTCADecomp idTensor3FinTwo 3 A₂ B₂ C₂ ∧
      tcaReconstruct A₁ B₁ C₁ = idTensor3FinTwo ∧
      tcaReconstruct A₂ B₂ C₂ = idTensor3FinTwo ∧
      (A₁, B₁, C₁) ≠ (A₂, B₂, C₂) := by
  have hlt : cpRank idTensor3FinTwo < 3 := by rw [cpRank_idTensor3FinTwo]; decide
  obtain ⟨A₁, B₁, C₁, A₂, B₂, C₂, hopt₁, hopt₂, hne⟩ :=
    exists_two_optimalTCADecomp_of_cpRank_lt_of_ne_zero idTensor3FinTwo_ne_zero hlt
  exact ⟨idTensor3FinTwo_ne_zero, cpRank_idTensor3FinTwo, isOptimalTCADecomp_idTensor3FinTwo_two,
    tcaReconstruct_idTensor3FinTwo_two, tcaError_eq_zero_iff.mpr tcaReconstruct_idTensor3FinTwo_two,
    A₁, B₁, C₁, A₂, B₂, C₂, hopt₁, hopt₂,
    (lemma1_optimalTCADecomp_reconstruct hlt.le hopt₁).1,
    (lemma1_optimalTCADecomp_reconstruct hlt.le hopt₂).1, hne⟩

private lemma two_dim_eq_three : (fun _ : Fin 3 ↦ 2) = ![2, 2, 2] := by
  ext k; fin_cases k <;> rfl
private def wState3Tensor : ((k : Fin 3) → Fin (![2, 2, 2] k)) → ℝ :=
  castDimTensor two_dim_eq_three (wState 3)
private lemma cpRank_wState3Tensor : cpRank wState3Tensor = 3 := by
  rw [wState3Tensor, cpRank_castDimTensor]; exact cpRank_wState_three
private lemma tcaError_wState3Tensor_approx {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℝ), tcaError wState3Tensor A B C ≤ 2 * ε := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i r ↦
    if r = 0 then (if i = 0 then ε⁻¹ else 1) else (if i = 0 then -ε⁻¹ else 0)
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j r ↦
    if r = 0 then (if j = 0 then 1 else ε) else (if j = 0 then 1 else 0)
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun k r ↦
    if r = 0 then (if k = 0 then 1 else ε) else (if k = 0 then 1 else 0)
  refine ⟨A, B, C, ?_⟩
  rw [tcaError_def, tensorFrobNorm_def]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [← fin2TripleEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  have eval_pt (a b c : Fin 2) :
      (wState3Tensor - tcaReconstruct A B C) (fin2TripleEquiv (a, b, c)) =
        (if a.1 + b.1 + c.1 = 1 then (1 : ℝ) else 0) -
          (A a 0 * B b 0 * C c 0 + A a 1 * B b 1 * C c 1) := by
    simp only [Pi.sub_apply, wState3Tensor, castDimTensor_apply, wState_apply, wStateShift_apply,
      tcaReconstruct_apply, Fin.sum_univ_two]
    have hsum : (∑ s : Fin 3, (Fin.cast (congr_fun two_dim_eq_three.symm s)
        (fin2TripleEquiv (a, b, c) s)).val) = a.1 + b.1 + c.1 := by
      rw [Fin.sum_univ_three]; rfl
    have heq0 : (fin2TripleEquiv (a, b, c) 0 : Fin 2) = a := rfl
    have heq1 : (fin2TripleEquiv (a, b, c) 1 : Fin 2) = b := rfl
    have heq2 : (fin2TripleEquiv (a, b, c) 2 : Fin 2) = c := rfl
    rw [hsum, heq0, heq1, heq2]; split_ifs <;> first | omega | ring
  simp only [Real.norm_eq_abs, sq_abs, eval_pt]
  have hεne : ε ≠ 0 := hε.ne'
  simp only [A, B, C, of_apply, Fin.val_zero, Fin.val_one]
  norm_num [hεne]; ring_nf
  have h4 : ε ^ 4 ≤ ε ^ 2 := by
    have hsq : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ε]
  linarith

/-- **Border-rank sharpness witness** (Eq. (14), `line 201`): without assuming
attainment of the infimum in `tcaMinError Y R`, `tcaMinError Y R = 0` does not imply
`cpRank Y ≤ R` — witnessed by the `2 × 2 × 2` W-state tensor at `R = 2` (CP rank `3`, border
rank `2`). -/
theorem exists_tcaMinError_eq_zero_and_not_cpRank_le :
    ∃ Y : ((k : Fin 3) → Fin (![2, 2, 2] k)) → ℝ,
      tcaMinError Y 2 = 0 ∧ ¬ cpRank Y ≤ 2 := by
  refine ⟨wState3Tensor, le_antisymm ?_ (tcaMinError_nonneg wState3Tensor 2), ?_⟩
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_; rw [zero_add]
    let ε : ℝ := min 1 (δ / 2)
    have hε : 0 < ε := lt_min one_pos (half_pos hδ)
    obtain ⟨A, B, C, hle⟩ := tcaError_wState3Tensor_approx hε (min_le_left 1 (δ / 2))
    exact (tcaMinError_le wState3Tensor A B C).trans
      (hle.trans (by linarith [min_le_right (1 : ℝ) (δ / 2)]))
  · rw [cpRank_wState3Tensor]; decide

/-- **Non-attainment of Eq. (14)**: there exists a `2 × 2 × 2` real tensor (the
`W`-state tensor) admitting no `2`-optimal TCA decomposition. -/
theorem exists_not_exists_isOptimalTCADecomp :
    ∃ Y : ((k : Fin 3) → Fin (![2, 2, 2] k)) → ℝ,
      ¬ ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
        (C : Matrix (Fin 2) (Fin 2) ℝ), IsOptimalTCADecomp Y 2 A B C := by
  obtain ⟨Y, hmin0, hnot⟩ := exists_tcaMinError_eq_zero_and_not_cpRank_le
  exact ⟨Y, fun hex ↦ hnot ((tcaMinError_eq_zero_iff_of_exists_optimal hex).mp hmin0)⟩

end Witnesses

end Papers.arxiv_2101_00555
