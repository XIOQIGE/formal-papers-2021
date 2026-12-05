module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Julianne Chung, Matthias
   Chung, Lars Ruthotto, "slimTrain---A Stochastic Approximation Method for Training Separable
   Deep Neural Networks", arXiv:2109.14002, https://arxiv.org/abs/2109.14002, DOI:
   https://doi.org/10.1137/21m1452512. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14002.Defs
public import Papers.arxiv_2109_14002.KroneckerLayer
public import TauCeti.Geometry.Neuromanifold.Convolution.Basic

/-!
# Separable Autoencoders and Linear-Operator Final Layers

This module formalizes separable autoencoder objectives, parameterized linear-operator final layers
(such as transposed convolutions), basis-column design matrices, Gram precomputation, and MNIST
convolutional autoencoder parameter counts from Sections 3.3, 4.3, and Appendix C of
Newman, Chung, Chung, and Ruthotto (`arXiv:2109.14002`):

1. **Parameterized linear-operator design matrix (`linearOpDesignMatrix`)**: column construction
   via standard basis filters `e_j`, exact forward/unstacked action `A_k(θ) w = vec(K(w) Z_k(θ))`,
   sample independence, recovery of `batchKroneckerMatrix` for dense layers, and `p × p` Gram
   quadratic expansion.
2. **Separable autoencoder objective (`autoencoderObj`)**: unsupervised reconstruction objective
   `\label{eq:autoencoderObjFctn}`, equal-regularization `PiLp` concatenation (`α_enc = α_dec = α`),
   and reduction to `separableLSObj` when `K` is dense or vectorized via `sampleLinearOpMatrix`.
3. **Convolutional autoencoder counts and `Fin 2` transposed-convolution witnesses**: exact layer
   and total weight counts (`175,122 + 257`) for Table 2,
   overdetermined batch regime (`257 < 32 * 784`), and positive/negative Gram witnesses on
   `bandedConvTFin2To3` (built as the transpose of `TauCeti.Neuromanifold.convolutionMatrix`).
   Note that Table 2 labels the final separable row `ConvT. + ReLU`, whereas Section 1 and
   `\label{eq:autoencoderObjFctn}` define the final layer as a linear operator `K(w)` without a
   nonlinear activation function.

## Main declarations

- `Papers.arxiv_2109_14002.linearOpDesignMatrix`,
  `Papers.arxiv_2109_14002.linearOpDesignMatrix_col`,
  `Papers.arxiv_2109_14002.linearOpDesignMatrix_mulVec`,
  `Papers.arxiv_2109_14002.linearOpDesignMatrix_mulVec_sample`,
  `Papers.arxiv_2109_14002.linearOpDesignMatrix_vecLinearEquiv_symm`,
  `Papers.arxiv_2109_14002.norm_sq_linearOpDesignMatrix_mulVec_sub`.
- `Papers.arxiv_2109_14002.autoencoderObj`,
  `Papers.arxiv_2109_14002.autoencoderObj_equal_reg_eq`,
  `Papers.arxiv_2109_14002.sampleLinearOpMatrix`,
  `Papers.arxiv_2109_14002.autoencoderObj_eq_separableLSObj_dense`,
  `Papers.arxiv_2109_14002.sum_norm_sq_autoencoder_eq_linearOpDesignMatrix`,
  `Papers.arxiv_2109_14002.autoencoderObj_empirical_eq_linearOpDesignMatrix`.
- `Papers.arxiv_2109_14002.convAutoencoderNonlinearWeights`,
  `Papers.arxiv_2109_14002.convAutoencoderFinalWeights`,
  `Papers.arxiv_2109_14002.convAutoencoderNonlinearWeights_mnist`,
  `Papers.arxiv_2109_14002.convAutoencoderFinalWeights_mnist`,
  `Papers.arxiv_2109_14002.bandedConvTFin2To3`,
  `Papers.arxiv_2109_14002.exists_bandedConvTFin2To3_witnesses`.

## Source correspondence

Corresponds to `slimTrain_arXiv.tex`:
- Section 3.3 (`\label{sec:implementation}`, lines 407–410) & Appendix C
  (`\label{app:autoencoder}`, lines 693–748): `linearOpDesignMatrix`,
  `linearOpDesignMatrix_col`, `linearOpDesignMatrix_sample_col`, `linearOpDesignMatrix_mulVec`,
  `linearOpDesignMatrix_mulVec_sample`, `linearOpDesignMatrix_vecLinearEquiv_symm`,
  `norm_sq_linearOpDesignMatrix_mulVec_sub`, `convAutoencoderNonlinearWeights_mnist`,
  `convAutoencoderFinalWeights_mnist`, `bandedConvTFin2To3`, `exists_bandedConvTFin2To3_witnesses`.
- Section 4.3 (`\label{sec:autoencoder}`, lines 549–582):
  `autoencoderObj`, `autoencoderObj_equal_reg_eq`, `sampleLinearOpMatrix`,
  `autoencoderObj_eq_separableLSObj_dense`, `sum_norm_sq_autoencoder_eq_linearOpDesignMatrix`,
  `autoencoderObj_empirical_eq_linearOpDesignMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_14002

open Finset Matrix MeasureTheory
open scoped Matrix Kronecker Matrix.Norms.Frobenius InnerProductSpace ENNReal

/-! ### 1. Parameterized Linear-Operator Final Layers and Basis-Column Design Matrix -/

section LinearOpDesignMatrix

private lemma norm_toLp_sq_eq_dotProduct {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]; exact sum_congr rfl fun _ _ ↦ sq _

/-- Design matrix `A_k(θ) ∈ ℝ^{(batch × m) × p}` for a parameterized linear final-layer operator
`K : (p → ℝ) →ₗ[ℝ] Matrix m n ℝ` acting on `Z : Matrix n batch ℝ`, with `j`-th column
`(K (Pi.single j 1) * Z).vec`. -/
def linearOpDesignMatrix {p m n batch : Type*} [DecidableEq p] [Fintype n]
    (K : (p → ℝ) →ₗ[ℝ] Matrix m n ℝ) (Z : Matrix n batch ℝ) : Matrix (batch × m) p ℝ :=
  Matrix.of fun sm j ↦ (K (Pi.single j 1) * Z).vec sm

theorem linearOpDesignMatrix_def {p m n batch : Type*} [DecidableEq p] [Fintype n]
    (K : (p → ℝ) →ₗ[ℝ] Matrix m n ℝ) (Z : Matrix n batch ℝ) :
    linearOpDesignMatrix K Z = Matrix.of fun sm j ↦ (K (Pi.single j 1) * Z).vec sm := by rfl

@[simp, grind =] theorem linearOpDesignMatrix_apply {p m n batch : Type*} [DecidableEq p]
    [Fintype n] (K : (p → ℝ) →ₗ[ℝ] Matrix m n ℝ) (Z : Matrix n batch ℝ) (sm : batch × m) (j : p) :
    linearOpDesignMatrix K Z sm j = (K (Pi.single j 1) * Z) sm.2 sm.1 := by rfl

/-- The `j`-th column of `linearOpDesignMatrix K Z` is `(K (Pi.single j 1) * Z).vec`. -/
theorem linearOpDesignMatrix_col {p m n batch : Type*} [DecidableEq p] [Fintype n]
    (K : (p → ℝ) →ₗ[ℝ] Matrix m n ℝ) (Z : Matrix n batch ℝ) (j : p) :
    (fun sm ↦ linearOpDesignMatrix K Z sm j) = (K (Pi.single j 1) * Z).vec := by rfl

/-- Sample independence of basis columns: the `(s, ·)` slice of column `j` equals
`K (Pi.single j 1) *ᵥ (fun l ↦ Z l s)`. -/
theorem linearOpDesignMatrix_sample_col {p m n batch : Type*} [DecidableEq p] [Fintype n]
    (K : (p → ℝ) →ₗ[ℝ] Matrix m n ℝ) (Z : Matrix n batch ℝ) (s : batch) (j : p) :
    (fun i : m ↦ linearOpDesignMatrix K Z (s, i) j) =
      K (Pi.single j 1) *ᵥ fun l : n ↦ Z l s := by
  ext i; simp [Matrix.mul_apply, mulVec, dotProduct]

section FintypeWeight
variable {p m n batch : Type*} [Fintype p] [DecidableEq p] [Fintype n]
  (K : (p → ℝ) →ₗ[ℝ] Matrix m n ℝ) (Z : Matrix n batch ℝ)

/-- Exact action equivalence: `linearOpDesignMatrix K Z *ᵥ w = (K w * Z).vec`. -/
@[simp, grind =] theorem linearOpDesignMatrix_mulVec (w : p → ℝ) :
    linearOpDesignMatrix K Z *ᵥ w = (K w * Z).vec := by
  have hw : w = ∑ j : p, w j • Pi.single j (1 : ℝ) := by ext i; simp [Pi.single_apply]
  ext ⟨s, i⟩; conv_rhs => rw [hw, map_sum, Matrix.sum_mul, vec_sum]
  simp only [mulVec, dotProduct, linearOpDesignMatrix_apply, map_smul, Matrix.smul_mul, vec_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vec]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Inverse `mat` equivalence: unstacking `linearOpDesignMatrix K Z *ᵥ w` recovers `K w * Z`. -/
@[grind =] theorem vecLinearEquiv_symm_linearOpDesignMatrix_mulVec (w : p → ℝ) :
    (vecLinearEquiv ℝ m batch).symm (linearOpDesignMatrix K Z *ᵥ w) = K w * Z := by
  rw [linearOpDesignMatrix_mulVec, vecLinearEquiv_symm_vec]

/-- Sample independence: the `(s, ·)` slice of `linearOpDesignMatrix K Z *ᵥ w` equals
`K w *ᵥ (fun l ↦ Z l s)`. -/
theorem linearOpDesignMatrix_mulVec_sample (w : p → ℝ) (s : batch) :
    (fun i : m ↦ (linearOpDesignMatrix K Z *ᵥ w) (s, i)) = K w *ᵥ fun l : n ↦ Z l s := by
  ext i; rw [linearOpDesignMatrix_mulVec]; simp [vec, Matrix.mul_apply, mulVec, dotProduct]

end FintypeWeight

/-- Dense-layer Kronecker recovery: when `K` is `(vecLinearEquiv ℝ m n).symm`,
`linearOpDesignMatrix K Z` recovers `batchKroneckerMatrix Z` (`Zᵀ ⊗ₖ I_m`). -/
theorem linearOpDesignMatrix_vecLinearEquiv_symm {m n batch : Type*}
    [DecidableEq m] [Fintype n] [DecidableEq n] (Z : Matrix n batch ℝ) :
    linearOpDesignMatrix (vecLinearEquiv ℝ m n).symm.toLinearMap Z =
      batchKroneckerMatrix (nTarget := m) Z := by
  ext ⟨s, i⟩ ⟨l, r⟩
  simp only [linearOpDesignMatrix_apply, LinearEquiv.coe_coe, Matrix.mul_apply,
    vecLinearEquiv_symm_apply, batchKroneckerMatrix_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases hir : i = r
  · subst hir; simp
  · simp [hir]

/-- Gram-matrix quadratic expansion: `‖WithLp.toLp 2 (linearOpDesignMatrix K Z *ᵥ w - C.vec)‖ ^ 2`
evaluates via the `p × p` Gram matrix `Aᵀ * A`, cross-term `Aᵀ *ᵥ C.vec`, and target energy. -/
theorem norm_sq_linearOpDesignMatrix_mulVec_sub {p m n batch : Type*}
    [Fintype p] [DecidableEq p] [Fintype m] [Fintype n] [Fintype batch]
    (K : (p → ℝ) →ₗ[ℝ] Matrix m n ℝ) (Z : Matrix n batch ℝ) (C : Matrix m batch ℝ) (w : p → ℝ) :
    ‖WithLp.toLp 2 (linearOpDesignMatrix K Z *ᵥ w - C.vec)‖ ^ 2 =
      w ⬝ᵥ (((linearOpDesignMatrix K Z)ᵀ * linearOpDesignMatrix K Z) *ᵥ w) -
        2 * (w ⬝ᵥ ((linearOpDesignMatrix K Z)ᵀ *ᵥ C.vec)) + ‖WithLp.toLp 2 C.vec‖ ^ 2 := by
  set A := linearOpDesignMatrix K Z
  simp only [norm_toLp_sq_eq_dotProduct, sub_dotProduct, dotProduct_sub]
  have hquad : (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ ((Aᵀ * A) *ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]
  have hcross : (A *ᵥ w) ⬝ᵥ C.vec = w ⬝ᵥ (Aᵀ *ᵥ C.vec) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  rw [dotProduct_comm C.vec (A *ᵥ w), hquad, hcross]; ring

/-- Single-sample linear-operator design matrix `A_K(f) ∈ ℝ^{m × p}` with `(i, j)`-entry
`(K (Pi.single j 1) *ᵥ f) i`, satisfying `A_K(f) *ᵥ w = K w *ᵥ f`. -/
def sampleLinearOpMatrix {p m n : Type*} [DecidableEq p] [Fintype n]
    (K : (p → ℝ) →ₗ[ℝ] Matrix m n ℝ) (f : n → ℝ) : Matrix m p ℝ :=
  Matrix.of fun i j ↦ (K (Pi.single j 1) *ᵥ f) i

theorem sampleLinearOpMatrix_def {p m n : Type*} [DecidableEq p] [Fintype n]
    (K : (p → ℝ) →ₗ[ℝ] Matrix m n ℝ) (f : n → ℝ) :
    sampleLinearOpMatrix K f = Matrix.of fun i j ↦ (K (Pi.single j 1) *ᵥ f) i := by rfl

@[simp, grind =] theorem sampleLinearOpMatrix_apply {p m n : Type*} [DecidableEq p] [Fintype n]
    (K : (p → ℝ) →ₗ[ℝ] Matrix m n ℝ) (f : n → ℝ) (i : m) (j : p) :
    sampleLinearOpMatrix K f i j = (K (Pi.single j 1) *ᵥ f) i := by rfl

/-- Multiplying `sampleLinearOpMatrix K f` by `w` equals `K w *ᵥ f`. -/
@[simp, grind =] theorem sampleLinearOpMatrix_mulVec {p m n : Type*} [Fintype p] [DecidableEq p]
    [Fintype n] (K : (p → ℝ) →ₗ[ℝ] Matrix m n ℝ) (f : n → ℝ) (w : p → ℝ) :
    sampleLinearOpMatrix K f *ᵥ w = K w *ᵥ f := by
  have hw : w = ∑ j : p, w j • Pi.single j (1 : ℝ) := by ext j; simp [Pi.single_apply]
  ext i; conv_rhs => rw [hw, map_sum, sum_mulVec]
  simp only [mulVec, dotProduct, sampleLinearOpMatrix_apply, map_smul, smul_mulVec,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

end LinearOpDesignMatrix

/-! ### 2. Separable Autoencoder Objective and Reduction to `separableLSObj` -/

section AutoencoderObjective

/-- Concatenating `θ_enc` and `θ_dec` into `EuclideanSpace ℝ (nEnc ⊕ nDec)` via
`PiLp.sumPiLpEquivProdLpPiLp` satisfies `‖θ‖ ^ 2 = ‖θ_enc‖ ^ 2 + ‖θ_dec‖ ^ 2`. -/
@[grind =] theorem norm_sq_sumElim_euclidean {nEnc nDec : Type*} [Fintype nEnc] [Fintype nDec]
    (θ_enc : EuclideanSpace ℝ nEnc) (θ_dec : EuclideanSpace ℝ nDec) :
    ‖(PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : nEnc ⊕ nDec ↦ ℝ)).symm
        (WithLp.toLp 2 (θ_enc, θ_dec))‖ ^ 2 = ‖θ_enc‖ ^ 2 + ‖θ_dec‖ ^ 2 := by
  rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (θ_enc, θ_dec))]
  rfl

/-- Squared `L²`-product norm of `(θ_enc, θ_dec)` equals `‖θ_enc‖ ^ 2 + ‖θ_dec‖ ^ 2`. -/
@[simp, grind =] theorem norm_sq_prodLp_euclidean {nEnc nDec : Type*} [Fintype nEnc] [Fintype nDec]
    (θ_enc : EuclideanSpace ℝ nEnc) (θ_dec : EuclideanSpace ℝ nDec) :
    ‖WithLp.toLp 2 (θ_enc, θ_dec)‖ ^ 2 = ‖θ_enc‖ ^ 2 + ‖θ_dec‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (θ_enc, θ_dec))

section Objective
variable {Ω nIn nLat nOut nEnc nDec nW : Type*}
  [MeasurableSpace Ω] [Fintype nIn] [Fintype nOut] [DecidableEq nOut]
  [Fintype nEnc] [Fintype nDec] [Fintype nW]
  (μ : Measure Ω) (y : Ω → EuclideanSpace ℝ nIn)
  (F_enc : EuclideanSpace ℝ nIn → EuclideanSpace ℝ nEnc → EuclideanSpace ℝ nLat)
  (F_dec : EuclideanSpace ℝ nLat → EuclideanSpace ℝ nDec → EuclideanSpace ℝ nOut)
  (K : EuclideanSpace ℝ nW →ₗ[ℝ] Matrix nIn nOut ℝ)

/-- Separable stochastic autoencoder objective
`Φ_auto(w, θ_dec, θ_enc) = 𝔼[(1/2) ‖K(w) F_dec(F_enc(y, θ_enc), θ_dec) - y‖_2^2] +
(α_enc / 2) ‖θ_enc‖_2^2 + (α_dec / 2) ‖θ_dec‖_2^2 + (lam / 2) ‖w‖_2^2`. -/
noncomputable def autoencoderObj (α_enc α_dec lam : ℝ)
    (w : EuclideanSpace ℝ nW) (θ_dec : EuclideanSpace ℝ nDec)
    (θ_enc : EuclideanSpace ℝ nEnc) : ℝ :=
  (∫ ω, (1 / 2 : ℝ) * ‖(K w).toEuclideanLin (F_dec (F_enc (y ω) θ_enc) θ_dec) - y ω‖ ^ 2 ∂μ) +
    (α_enc / 2) * ‖θ_enc‖ ^ 2 + (α_dec / 2) * ‖θ_dec‖ ^ 2 + (lam / 2) * ‖w‖ ^ 2

theorem autoencoderObj_def (α_enc α_dec lam : ℝ)
    (w : EuclideanSpace ℝ nW) (θ_dec : EuclideanSpace ℝ nDec) (θ_enc : EuclideanSpace ℝ nEnc) :
    autoencoderObj μ y F_enc F_dec K α_enc α_dec lam w θ_dec θ_enc =
      (∫ ω, (1 / 2 : ℝ) * ‖(K w).toEuclideanLin (F_dec (F_enc (y ω) θ_enc) θ_dec) - y ω‖ ^ 2 ∂μ) +
        (α_enc / 2) * ‖θ_enc‖ ^ 2 + (α_dec / 2) * ‖θ_dec‖ ^ 2 + (lam / 2) * ‖w‖ ^ 2 := by rfl

/-- Under equal encoder and decoder regularization (`α_enc = α_dec = α`), the autoencoder penalties
merge into `(α / 2) * ‖θ‖ ^ 2` on `θ = (θ_enc, θ_dec) ∈ EuclideanSpace ℝ (nEnc ⊕ nDec)`. -/
theorem autoencoderObj_equal_reg_eq (α lam : ℝ)
    (w : EuclideanSpace ℝ nW) (θ_dec : EuclideanSpace ℝ nDec) (θ_enc : EuclideanSpace ℝ nEnc) :
    autoencoderObj μ y F_enc F_dec K α α lam w θ_dec θ_enc =
      (∫ ω, (1 / 2 : ℝ) * ‖(K w).toEuclideanLin (F_dec (F_enc (y ω) θ_enc) θ_dec) - y ω‖ ^ 2 ∂μ) +
        (α / 2) * ‖(PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : nEnc ⊕ nDec ↦ ℝ)).symm
            (WithLp.toLp 2 (θ_enc, θ_dec))‖ ^ 2 + (lam / 2) * ‖w‖ ^ 2 := by
  rw [autoencoderObj_def, norm_sq_sumElim_euclidean]; ring

end Objective

/-- When `K` is the dense unstacking `(vecEuclideanEquiv nIn nOut).symm` and `α_enc = α_dec = α`,
`autoencoderObj` coincides with `separableLSObj` for the composite feature extractor
`(z, (θ_enc, θ_dec)) ↦ F_dec(F_enc(z, θ_enc), θ_dec)` and self-target `c = y`. -/
theorem autoencoderObj_eq_separableLSObj_dense {Ω nIn nLat nOut nEnc nDec : Type*}
    [MeasurableSpace Ω] [Fintype nIn] [Fintype nOut] [DecidableEq nOut]
    [Fintype nEnc] [Fintype nDec]
    (μ : Measure Ω) (y : Ω → EuclideanSpace ℝ nIn)
    (F_enc : EuclideanSpace ℝ nIn → EuclideanSpace ℝ nEnc → EuclideanSpace ℝ nLat)
    (F_dec : EuclideanSpace ℝ nLat → EuclideanSpace ℝ nDec → EuclideanSpace ℝ nOut)
    (α lam : ℝ) (W : Matrix nIn nOut ℝ)
    (θ_dec : EuclideanSpace ℝ nDec) (θ_enc : EuclideanSpace ℝ nEnc) :
    autoencoderObj μ y F_enc F_dec (vecEuclideanEquiv nIn nOut).symm.toLinearMap α α lam
        (vecEuclideanEquiv nIn nOut W) θ_dec θ_enc =
      separableLSObj μ y y
        (fun z θ ↦
          let p := ((PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : nEnc ⊕ nDec ↦ ℝ)) θ).ofLp
          F_dec (F_enc z p.1) p.2)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (nEnc ⊕ nDec))) α lam W
        ((PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : nEnc ⊕ nDec ↦ ℝ)).symm
          (WithLp.toLp 2 (θ_enc, θ_dec))) := by
  rw [autoencoderObj_equal_reg_eq, separableLSObj_def, norm_sq_vecEuclideanEquiv]
  simp

/-- Batch squared reconstruction residual of `autoencoderObj` for an arbitrary linear-operator
final layer `K : EuclideanSpace ℝ nW →ₗ[ℝ] Matrix nIn nOut ℝ` equals the squared residual of the
basis-column design system `linearOpDesignMatrix K_fn Z_b *ᵥ w.ofLp - (batchTargetMatrix y_b).vec`.
-/
theorem sum_norm_sq_autoencoder_eq_linearOpDesignMatrix
    {batch nIn nLat nOut nEnc nDec nW : Type*}
    [Fintype batch] [Fintype nIn] [Fintype nOut] [DecidableEq nOut]
    [Fintype nW] [DecidableEq nW]
    (y_b : batch → EuclideanSpace ℝ nIn)
    (F_enc : EuclideanSpace ℝ nIn → EuclideanSpace ℝ nEnc → EuclideanSpace ℝ nLat)
    (F_dec : EuclideanSpace ℝ nLat → EuclideanSpace ℝ nDec → EuclideanSpace ℝ nOut)
    (K : EuclideanSpace ℝ nW →ₗ[ℝ] Matrix nIn nOut ℝ)
    (w : EuclideanSpace ℝ nW) (θ_dec : EuclideanSpace ℝ nDec)
    (θ_enc : EuclideanSpace ℝ nEnc) :
    let K_fn : (nW → ℝ) →ₗ[ℝ] Matrix nIn nOut ℝ :=
      K.comp (WithLp.linearEquiv 2 ℝ (nW → ℝ)).symm.toLinearMap
    let Z_b : Matrix nOut batch ℝ :=
      Matrix.of fun l s ↦ F_dec (F_enc (y_b s) θ_enc) θ_dec l
    (∑ s : batch,
        ‖(K w).toEuclideanLin (F_dec (F_enc (y_b s) θ_enc) θ_dec) - y_b s‖ ^ 2) =
      ‖WithLp.toLp 2 (linearOpDesignMatrix K_fn Z_b *ᵥ w.ofLp -
        (batchTargetMatrix y_b).vec)‖ ^ 2 := by
  intro K_fn Z_b
  have hKw : K_fn w.ofLp = K w := congrArg K (WithLp.toLp_ofLp 2 w)
  rw [linearOpDesignMatrix_mulVec, hKw, ← Matrix.vec_sub, norm_toLp_vec_sq,
    Matrix.frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.mul_apply, Z_b, Matrix.of_apply, batchTargetMatrix_apply,
    PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Empirical / mini-batch evaluation of `autoencoderObj` under the uniform empirical measure
`((Fintype.card batch : ℝ≥0∞)⁻¹) • Measure.count` reduces to the regularized linear-operator
least-squares objective on `linearOpDesignMatrix K_fn Z_b`. -/
theorem autoencoderObj_empirical_eq_linearOpDesignMatrix
    {batch nIn nLat nOut nEnc nDec nW : Type*}
    [MeasurableSpace batch] [MeasurableSingletonClass batch]
    [Fintype batch] [Fintype nIn] [Fintype nOut] [DecidableEq nOut]
    [Fintype nEnc] [Fintype nDec] [Fintype nW] [DecidableEq nW]
    (y_b : batch → EuclideanSpace ℝ nIn)
    (F_enc : EuclideanSpace ℝ nIn → EuclideanSpace ℝ nEnc → EuclideanSpace ℝ nLat)
    (F_dec : EuclideanSpace ℝ nLat → EuclideanSpace ℝ nDec → EuclideanSpace ℝ nOut)
    (K : EuclideanSpace ℝ nW →ₗ[ℝ] Matrix nIn nOut ℝ)
    (α_enc α_dec lam : ℝ) (w : EuclideanSpace ℝ nW)
    (θ_dec : EuclideanSpace ℝ nDec) (θ_enc : EuclideanSpace ℝ nEnc) :
    let μ_b : Measure batch := ((Fintype.card batch : ℝ≥0∞)⁻¹) • Measure.count
    let K_fn : (nW → ℝ) →ₗ[ℝ] Matrix nIn nOut ℝ :=
      K.comp (WithLp.linearEquiv 2 ℝ (nW → ℝ)).symm.toLinearMap
    let Z_b : Matrix nOut batch ℝ :=
      Matrix.of fun l s ↦ F_dec (F_enc (y_b s) θ_enc) θ_dec l
    autoencoderObj μ_b y_b F_enc F_dec K α_enc α_dec lam w θ_dec θ_enc =
      (2 * (Fintype.card batch : ℝ))⁻¹ *
        ‖WithLp.toLp 2 (linearOpDesignMatrix K_fn Z_b *ᵥ w.ofLp -
          (batchTargetMatrix y_b).vec)‖ ^ 2 +
        (α_enc / 2) * ‖θ_enc‖ ^ 2 + (α_dec / 2) * ‖θ_dec‖ ^ 2 + (lam / 2) * ‖w‖ ^ 2 := by
  intro μ_b K_fn Z_b
  rw [autoencoderObj_def, ← sum_norm_sq_autoencoder_eq_linearOpDesignMatrix]
  rcases isEmpty_or_nonempty batch with hempty | hne
  · have hμ0 : μ_b = 0 := by
      simp [μ_b, Measure.eq_zero_of_isEmpty (Measure.count : Measure batch)]
    simp [hμ0]
  · have hint : (∫ s : batch, (1 / 2 : ℝ) *
        ‖(K w).toEuclideanLin (F_dec (F_enc (y_b s) θ_enc) θ_dec) - y_b s‖ ^ 2 ∂μ_b) =
        (2 * (Fintype.card batch : ℝ))⁻¹ * ∑ s : batch,
          ‖(K w).toEuclideanLin (F_dec (F_enc (y_b s) θ_enc) θ_dec) - y_b s‖ ^ 2 := by
      rw [show μ_b = ((Fintype.card batch : ℝ≥0∞)⁻¹) • Measure.count from rfl,
        integral_smul_measure, integral_fintype Integrable.of_finite]
      simp [Measure.real, ENNReal.toReal_inv, ← Finset.mul_sum]
      ring
    rw [hint]

end AutoencoderObjective

/-! ### 3. Convolutional Autoencoder Parameter Counts and `Fin 2` Witnesses -/

section AutoencoderParameterCounts

/-- Total encoder weight count `(16 * w + w) + (32 * w ^ 2 + 2 * w) + (98 * w * d + d)` for the
convolutional autoencoder with filter width `w` and intrinsic dimension `d`. -/
def convAutoencoderEncWeights (w d : ℕ) : ℕ :=
  (16 * w + w) + (32 * w ^ 2 + 2 * w) + (98 * w * d + d)

theorem convAutoencoderEncWeights_def (w d : ℕ) :
    convAutoencoderEncWeights w d =
      (16 * w + w) + (32 * w ^ 2 + 2 * w) + (98 * w * d + d) := by rfl

/-- Nonlinear decoder feature-extractor weight count `(98 * w * d + 98 * w) + (32 * w ^ 2 + w)`. -/
def convAutoencoderDecFeatWeights (w d : ℕ) : ℕ :=
  (98 * w * d + 98 * w) + (32 * w ^ 2 + w)

theorem convAutoencoderDecFeatWeights_def (w d : ℕ) :
    convAutoencoderDecFeatWeights w d = (98 * w * d + 98 * w) + (32 * w ^ 2 + w) := by rfl

/-- Total nonlinear parameter count `|θ_enc| + |θ_dec|` of the convolutional autoencoder. -/
def convAutoencoderNonlinearWeights (w d : ℕ) : ℕ :=
  convAutoencoderEncWeights w d + convAutoencoderDecFeatWeights w d

theorem convAutoencoderNonlinearWeights_def (w d : ℕ) :
    convAutoencoderNonlinearWeights w d =
      convAutoencoderEncWeights w d + convAutoencoderDecFeatWeights w d := by rfl

/-- Linear parameter count `16 * w + 1` of the separable `4 × 4 × w` transposed-convolution final
layer. -/
def convAutoencoderFinalWeights (w : ℕ) : ℕ := 16 * w + 1

theorem convAutoencoderFinalWeights_def (w : ℕ) : convAutoencoderFinalWeights w = 16 * w + 1 := by
  rfl

/-- Layerwise and total nonlinear parameter counts for the MNIST convolutional autoencoder
(`w = 16`, `d = 50`): `272 + 8224 + 78450 + 79968 + 8208 = 175122`. -/
theorem convAutoencoderNonlinearWeights_mnist :
    16 * 16 + 16 = 272 ∧ 32 * 16 ^ 2 + 2 * 16 = 8224 ∧ 98 * 16 * 50 + 50 = 78450 ∧
      98 * 16 * 50 + 98 * 16 = 79968 ∧ 32 * 16 ^ 2 + 16 = 8208 ∧
      convAutoencoderNonlinearWeights 16 50 = 175122 := by decide

/-- Final-layer linear weight count `257` and mini-batch overdeterminedness (`257 < 32 * 784`)
for the MNIST transposed-convolution final layer (`w = 16`, batch size `32`, image size `28 × 28`).
-/
theorem convAutoencoderFinalWeights_mnist :
    convAutoencoderFinalWeights 16 = 257 ∧ convAutoencoderFinalWeights 16 < 32 * (28 * 28) := by
  decide

end AutoencoderParameterCounts

section BandedConvTWitness

/-- Concrete 1D stride-1 length-2 transposed-convolution linear operator
`K : (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 2) ℝ` (`nIn = 3 > 2 = nOut`), built as the transpose
of `TauCeti.Neuromanifold.convolutionMatrix (by decide : 3 = 1 * (2 - 1) + 2)` mapping filter
weights `w = ![w_0, w_1]` to the `3 × 2` banded Toeplitz matrix. -/
def bandedConvTFin2To3 : (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 2) ℝ where
  toFun w := (TauCeti.Neuromanifold.convolutionMatrix (by decide : 3 = 1 * (2 - 1) + 2) w)ᵀ
  map_add' u v := by
    ext i l
    simp only [Matrix.transpose_apply, Matrix.add_apply,
      TauCeti.Neuromanifold.convolutionMatrix_apply, Pi.add_apply]
    have hsum : (∑ j : Fin 2, if i = TauCeti.Neuromanifold.convolutionIndex
          (by decide : 3 = 1 * (2 - 1) + 2) l j then u j + v j else 0) =
        ∑ j : Fin 2, ((if i = TauCeti.Neuromanifold.convolutionIndex
            (by decide : 3 = 1 * (2 - 1) + 2) l j then u j else 0) +
          (if i = TauCeti.Neuromanifold.convolutionIndex
            (by decide : 3 = 1 * (2 - 1) + 2) l j then v j else 0)) :=
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hsum, Finset.sum_add_distrib]
  map_smul' c u := by
    ext i l
    simp only [Matrix.transpose_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
      TauCeti.Neuromanifold.convolutionMatrix_apply, Pi.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring

theorem bandedConvTFin2To3_def (w : Fin 2 → ℝ) :
    bandedConvTFin2To3 w =
      (TauCeti.Neuromanifold.convolutionMatrix (by decide : 3 = 1 * (2 - 1) + 2) w)ᵀ := by rfl

@[simp, grind =] theorem bandedConvTFin2To3_apply (w : Fin 2 → ℝ) (i : Fin 3) (l : Fin 2) :
    bandedConvTFin2To3 w i l =
      if i.val = l.val then w 0 else if i.val = l.val + 1 then w 1 else 0 := by
  rw [bandedConvTFin2To3_def]
  simp only [Matrix.transpose_apply, TauCeti.Neuromanifold.convolutionMatrix_apply,
    Fin.sum_univ_two, Fin.ext_iff, TauCeti.Neuromanifold.convolutionIndex_val]
  fin_cases i <;> fin_cases l <;> simp

/-- On the 2-sample identity batch `Z = (1 : Matrix (Fin 2) (Fin 2) ℝ)`, the `6 × 2` design matrix
`A = linearOpDesignMatrix bandedConvTFin2To3 1` satisfies `Aᵀ * A = (2 : ℝ) • 1`. -/
theorem gram_linearOpDesignMatrix_bandedConvTFin2To3_one :
    (linearOpDesignMatrix bandedConvTFin2To3 (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
      linearOpDesignMatrix bandedConvTFin2To3 (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext j k; fin_cases j <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.one_apply] <;> norm_num

/-- Non-vacuity and sharpness witnesses for `linearOpDesignMatrix bandedConvTFin2To3` on `Fin 2`:
exhibits a batch `Z_pos` whose Gram matrix `Aᵀ * A` is strictly positive definite (so `mulVec` is
injective without regularization) and a degenerate batch `Z_deg` where `Aᵀ * A` is not positive
definite and `mulVec` is not injective. -/
theorem exists_bandedConvTFin2To3_witnesses :
    (∃ Z : Matrix (Fin 2) (Fin 2) ℝ,
      ((linearOpDesignMatrix bandedConvTFin2To3 Z)ᵀ *
        linearOpDesignMatrix bandedConvTFin2To3 Z).PosDef ∧
      Function.Injective (linearOpDesignMatrix bandedConvTFin2To3 Z).mulVec) ∧
    (∃ Z : Matrix (Fin 2) (Fin 2) ℝ,
      ¬((linearOpDesignMatrix bandedConvTFin2To3 Z)ᵀ *
        linearOpDesignMatrix bandedConvTFin2To3 Z).PosDef ∧
      ¬Function.Injective (linearOpDesignMatrix bandedConvTFin2To3 Z).mulVec) := by
  refine ⟨⟨1, ?_, ?_⟩, ⟨0, ?_, ?_⟩⟩
  · rw [gram_linearOpDesignMatrix_bandedConvTFin2To3_one]; exact PosDef.one.smul two_pos
  · intro u v huv
    have hgram : (((linearOpDesignMatrix bandedConvTFin2To3 (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
        linearOpDesignMatrix bandedConvTFin2To3 (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ u) =
      (((linearOpDesignMatrix bandedConvTFin2To3 (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
        linearOpDesignMatrix bandedConvTFin2To3 (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, huv]
    rw [gram_linearOpDesignMatrix_bandedConvTFin2To3_one, smul_mulVec, smul_mulVec,
      one_mulVec, one_mulVec] at hgram
    ext i; have hi := congrFun hgram i; simp only [Pi.smul_apply, smul_eq_mul] at hi; linarith
  · intro hpd
    have h0 : linearOpDesignMatrix bandedConvTFin2To3 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      ext sm j; simp
    rw [h0, transpose_zero, Matrix.zero_mul] at hpd
    have hpos := hpd.dotProduct_mulVec_pos (x := ![1, 0]) (by intro h; simpa using congrFun h 0)
    simp at hpos
  · intro hinj
    have h0 : linearOpDesignMatrix bandedConvTFin2To3 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      ext sm j; simp
    have heq : linearOpDesignMatrix bandedConvTFin2To3 (0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] =
        linearOpDesignMatrix bandedConvTFin2To3 (0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ 0 := by simp [h0]
    have h10 := congrFun (hinj heq) 0; norm_num at h10

end BandedConvTWitness

end Papers.arxiv_2109_14002
