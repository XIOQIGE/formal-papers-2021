module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Nazari, Gonzalo Seco-Granados,
   Pontus Johannisson, Henk Wymeersch, "3D Orientation Estimation with Multiple 5G mmWave Base
   Stations", arXiv:2101.01639 (v1), https://arxiv.org/abs/2101.01639. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2101_01639.SystemModel
public import Papers.arxiv_2101_01639.VonMisesFIM

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Constrained Cramér–Rao Lower Bound and 3D Orientation Fisher Information Matrix

Formalization of Section III-A (`\label{cons_CRLB}`, `\label{Constrined_OEB}`, eqs. (11)–(14))
and Section III-C (`\label{matrix_M}`, `\label{OEB}`, eqs. (16)–(22)) from `arXiv:2101.01639v1`.

## Main declarations

* `vecMat3`, `unvecMat3`, `vecMat3LinearEquiv`: column-major vectorization
  $\mathbf{r} = \mathrm{vec}(\mathbf{R}) = [\mathbf{r}_1^\top, \mathbf{r}_2^\top,
  \mathbf{r}_3^\top]^\top \in \mathbb{R}^9$ of $3 \times 3$ matrices, together with the
  Frobenius inner-product and squared-norm isometries (`dotProduct_vecMat3`,
  `sum_sq_vecMat3_sub`).
* `errorCovariance`, `scoreFisherInfoMatrix`, `errorScoreCrossCov`, `constrainedFIMInv`:
  estimator error covariance, score Fisher information matrix, cross-covariance, and constrained
  FIM inverse $\mathcal{I}_{\mathrm{const}}^{-1}(\bm{\eta}) = \mathbf{M}(\mathbf{M}^\top
  \mathcal{I}(\bm{\eta}) \mathbf{M})^{-1}\mathbf{M}^\top$.
* `constrained_crlb_posSemidef`, `constrained_crlb_smul_invariant`: positive semidefiniteness of
  $\mathbb{E}[(\hat{\bm{\eta}} - \bm{\eta})(\hat{\bm{\eta}} - \bm{\eta})^\top] -
  \mathbf{M}(\mathbf{M}^\top \mathcal{I} \mathbf{M})^{-1}\mathbf{M}^\top$ under local
  tangent-space unbiasedness, and invariance under nonzero column scaling of $\mathbf{M}$.
* `orthConstraints`, `orthConstraintsJacobian`, `hasFDerivAt_orthConstraints`,
  `nullSpaceBasisMat`, `normalizedNullSpaceBasisMat`: the six $\mathrm{O}(3)$ orthogonality
  constraints $\mathbf{h}(\mathbf{r}) = \mathbf{0}$, their $6 \times 9$ Jacobian, the null-space
  matrix $\mathbf{M} \in \mathbb{R}^{9 \times 3}$ satisfying $\mathbf{M}^\top \mathbf{M} =
  2\mathbf{I}_3$, and tangent-space skew-symmetry (`skew_transpose_mul_unvecMat3_nullSpace`).
* `unconstrainedOrientationFIM`, `constrainedOrientationFIMInv`, `orientationErrorBound`,
  `orientationErrorBound_le_sqrt_mse`, `orientationErrorBound_le_sqrt_frobenius_mse`:
  unconstrained and constrained orientation FIMs and the orientation error bound
  $\mathrm{OEB} = \sqrt{\mathrm{tr}(\mathcal{I}_{\mathrm{const}}^{-1}(\mathbf{r}))} \le
  \sqrt{\mathbb{E}[\Vert \mathbf{R} - \hat{\mathbf{R}} \Vert_F^2]}$.

## Source correspondence

* Section III-A (`cons_CRLB`, `Constrined_OEB`, eqs. (11)–(14)): `errorCovariance`,
  `scoreFisherInfoMatrix`, `constrainedFIMInv`, `constrained_crlb_posSemidef`,
  `constrained_crlb_smul_invariant`.
* Section III-C (eqs. (16)–(22), `matrix_M`, `OEB`): `vecMat3`, `unvecMat3`,
  `vecMat3LinearEquiv`, `dotProduct_vecMat3`, `sum_sq_vecMat3_sub`,
  `unconstrainedOrientationFIM`, `orthConstraints`, `orthConstraintsJacobian`,
  `hasFDerivAt_orthConstraints`, `nullSpaceBasisMat`, `normalizedNullSpaceBasisMat`,
  `constrainedOrientationFIMInv`, `orientationErrorBound`, `orientationErrorBound_le_sqrt_mse`,
  `orientationErrorBound_le_sqrt_frobenius_mse`.
-/

@[expose] public section

namespace Papers.arxiv_2101_01639

open Matrix MeasureTheory
open scoped Real

/-! ### 1. Column-Major Matrix Vectorization and Frobenius Isometry -/

/-- Column-major vectorization $\mathbf{r} = \mathrm{vec}(\mathbf{R}) = [\mathbf{r}_1^\top,
\mathbf{r}_2^\top, \mathbf{r}_3^\top]^\top \in \mathbb{R}^9$ of a $3 \times 3$ matrix. -/
def vecMat3 (R : Matrix (Fin 3) (Fin 3) ℝ) : Fin 9 → ℝ :=
  fun k ↦ R ⟨k.val % 3, by omega⟩ ⟨k.val / 3, by omega⟩

/-- Definitional expansion of `vecMat3`. -/
theorem vecMat3_def (R : Matrix (Fin 3) (Fin 3) ℝ) :
    vecMat3 R = fun k ↦ R ⟨k.val % 3, by omega⟩ ⟨k.val / 3, by omega⟩ := rfl

/-- Entry evaluation of `vecMat3`. -/
@[simp, grind =]
theorem vecMat3_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 9) :
    vecMat3 R k = R ⟨k.val % 3, by omega⟩ ⟨k.val / 3, by omega⟩ := rfl

/-- Inverse column-major reshaping from $\mathbb{R}^9$ back to $\mathbb{R}^{3 \times 3}$. -/
def unvecMat3 (r : Fin 9 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ r ⟨3 * j.val + i.val, by omega⟩

/-- Definitional expansion of `unvecMat3`. -/
theorem unvecMat3_def (r : Fin 9 → ℝ) :
    unvecMat3 r = Matrix.of fun i j ↦ r ⟨3 * j.val + i.val, by omega⟩ := rfl

/-- Entry evaluation of `unvecMat3`. -/
@[simp, grind =]
theorem unvecMat3_apply (r : Fin 9 → ℝ) (i j : Fin 3) :
    unvecMat3 r i j = r ⟨3 * j.val + i.val, by omega⟩ := rfl

/-- Left inverse property `unvecMat3 (vecMat3 R) = R`. -/
@[simp]
theorem unvecMat3_vecMat3 (R : Matrix (Fin 3) (Fin 3) ℝ) :
    unvecMat3 (vecMat3 R) = R := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Right inverse property `vecMat3 (unvecMat3 r) = r`. -/
@[simp]
theorem vecMat3_unvecMat3 (r : Fin 9 → ℝ) :
    vecMat3 (unvecMat3 r) = r := by
  ext k
  fin_cases k <;> rfl

/-- Linear isomorphism between $\mathbb{R}^{3 \times 3}$ and $\mathbb{R}^9$ given by
column-major vectorization. -/
def vecMat3LinearEquiv : Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] (Fin 9 → ℝ) where
  toFun := vecMat3
  invFun := unvecMat3
  left_inv := unvecMat3_vecMat3
  right_inv := vecMat3_unvecMat3
  map_add' A B := by
    ext k
    fin_cases k <;> rfl
  map_smul' c A := by
    ext k
    fin_cases k <;> rfl

private lemma sum_fin_nine (f : Fin 9 → ℝ) :
    ∑ k : Fin 9, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Fin.sum_univ_succ]
  ring

/-- Frobenius inner-product identity: $\mathrm{vec}(\mathbf{A})^\top \mathrm{vec}(\mathbf{B}) =
\mathrm{tr}(\mathbf{A}^\top \mathbf{B})$. -/
theorem dotProduct_vecMat3 (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    dotProduct (vecMat3 A) (vecMat3 B) = (Aᵀ * B).trace := by
  simp [dotProduct, sum_fin_nine, vecMat3_apply, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- Frobenius squared-norm identity: $\Vert \mathrm{vec}(\mathbf{R}) -
\mathrm{vec}(\hat{\mathbf{R}}) \Vert_2^2 = \mathrm{tr}((\mathbf{R} - \hat{\mathbf{R}})^\top
(\mathbf{R} - \hat{\mathbf{R}}))$. -/
theorem sum_sq_vecMat3_sub (R RHat : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ k : Fin 9, (vecMat3 R k - vecMat3 RHat k) ^ 2 = ((R - RHat)ᵀ * (R - RHat)).trace := by
  have hdiff : ∀ k : Fin 9, (vecMat3 R k - vecMat3 RHat k) ^ 2 =
      vecMat3 (R - RHat) k * vecMat3 (R - RHat) k := by
    intro k
    simp only [vecMat3_apply, Matrix.sub_apply]
    ring
  simp_rw [hdiff]
  exact dotProduct_vecMat3 (R - RHat) (R - RHat)

/-! ### 2. Constrained Cramér–Rao Lower Bound -/

/-- Estimator error covariance matrix
$\mathbb{E}[(\hat{\bm{\eta}} - \bm{\eta})(\hat{\bm{\eta}} - \bm{\eta})^\top]$. -/
noncomputable def errorCovariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (η : Fin N → ℝ) (ηHat : Ω → (Fin N → ℝ)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, (ηHat ω i - η i) * (ηHat ω j - η j) ∂μ

/-- Definitional expansion of `errorCovariance`. -/
theorem errorCovariance_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (η : Fin N → ℝ) (ηHat : Ω → (Fin N → ℝ)) :
    errorCovariance μ η ηHat =
      Matrix.of fun i j ↦ ∫ ω, (ηHat ω i - η i) * (ηHat ω j - η j) ∂μ := rfl

/-- Entry `(i, j)` of `errorCovariance`. -/
@[simp, grind =]
theorem errorCovariance_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (η : Fin N → ℝ) (ηHat : Ω → (Fin N → ℝ)) (i j : Fin N) :
    errorCovariance μ η ηHat i j = ∫ ω, (ηHat ω i - η i) * (ηHat ω j - η j) ∂μ := rfl

/-- Fisher information matrix $\mathcal{I}(\bm{\eta}) = \mathbb{E}[\mathbf{s}\mathbf{s}^\top]$
defined from the score vector $\mathbf{s}(\omega) = \nabla_{\bm{\eta}} \log p(\omega \mid
\bm{\eta})$. -/
noncomputable def scoreFisherInfoMatrix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (s : Ω → (Fin N → ℝ)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, s ω i * s ω j ∂μ

/-- Definitional expansion of `scoreFisherInfoMatrix`. -/
theorem scoreFisherInfoMatrix_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (s : Ω → (Fin N → ℝ)) :
    scoreFisherInfoMatrix μ s = Matrix.of fun i j ↦ ∫ ω, s ω i * s ω j ∂μ := rfl

/-- Entry `(i, j)` of `scoreFisherInfoMatrix`. -/
@[simp, grind =]
theorem scoreFisherInfoMatrix_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (s : Ω → (Fin N → ℝ)) (i j : Fin N) :
    scoreFisherInfoMatrix μ s i j = ∫ ω, s ω i * s ω j ∂μ := rfl

/-- Error-score cross-covariance matrix
$\mathbb{E}[(\hat{\bm{\eta}} - \bm{\eta}) \mathbf{s}^\top]$. -/
noncomputable def errorScoreCrossCov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (η : Fin N → ℝ) (ηHat s : Ω → (Fin N → ℝ)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, (ηHat ω i - η i) * s ω j ∂μ

/-- Definitional expansion of `errorScoreCrossCov`. -/
theorem errorScoreCrossCov_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (η : Fin N → ℝ) (ηHat s : Ω → (Fin N → ℝ)) :
    errorScoreCrossCov μ η ηHat s =
      Matrix.of fun i j ↦ ∫ ω, (ηHat ω i - η i) * s ω j ∂μ := rfl

/-- Entry `(i, j)` of `errorScoreCrossCov`. -/
@[simp, grind =]
theorem errorScoreCrossCov_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (η : Fin N → ℝ) (ηHat s : Ω → (Fin N → ℝ)) (i j : Fin N) :
    errorScoreCrossCov μ η ηHat s i j = ∫ ω, (ηHat ω i - η i) * s ω j ∂μ := rfl

/-- Constrained inverse Fisher information matrix
$\mathcal{I}_{\mathrm{const}}^{-1}(\bm{\eta}) = \mathbf{M}(\mathbf{M}^\top
\mathcal{I}(\bm{\eta}) \mathbf{M})^{-1} \mathbf{M}^\top$. -/
noncomputable def constrainedFIMInv {N d : ℕ} (FIM : Matrix (Fin N) (Fin N) ℝ)
    (M : Matrix (Fin N) (Fin d) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  M * (Mᵀ * FIM * M)⁻¹ * Mᵀ

/-- Definitional expansion of `constrainedFIMInv`. -/
theorem constrainedFIMInv_def {N d : ℕ} (FIM : Matrix (Fin N) (Fin N) ℝ)
    (M : Matrix (Fin N) (Fin d) ℝ) :
    constrainedFIMInv FIM M = M * (Mᵀ * FIM * M)⁻¹ * Mᵀ := rfl

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun ω ↦ ∑ i ∈ (∅ : Finset ι), f i ω) = fun _ ↦ (0 : ℝ) := by
      ext ω
      exact Finset.sum_empty
    rw [h0]
    exact integrable_zero Ω ℝ μ
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_dotProduct_mul_dotProduct {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (u v : Fin N → ℝ) (f g : Ω → (Fin N → ℝ))
    (hint : ∀ i j, Integrable (fun ω ↦ f ω i * g ω j) μ) :
    (∫ ω, dotProduct u (f ω) * dotProduct v (g ω) ∂μ) =
      dotProduct u ((Matrix.of fun i j ↦ ∫ ω, f ω i * g ω j ∂μ) *ᵥ v) := by
  have hexpand : (fun ω ↦ dotProduct u (f ω) * dotProduct v (g ω)) =
      fun ω ↦ ∑ i : Fin N, ∑ j : Fin N, (u i * v j) * (f ω i * g ω j) := by
    ext ω
    rw [dotProduct, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexpand, integral_finset_sum']
  · simp_rw [integral_finset_sum' _ (fun j _ ↦ (hint _ j).const_mul _), integral_const_mul]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · intro i _
    exact integrable_finset_sum' _ fun j _ ↦ (hint i j).const_mul _

/-- Constrained Cramér–Rao Lower Bound (`cons_CRLB`, eq. (11)): under local tangent-space
unbiasedness $\mathbb{E}[(\hat{\bm{\eta}} - \bm{\eta})\mathbf{s}^\top]\mathbf{M} = \mathbf{M}$
and positive definiteness of $\mathbf{M}^\top \mathcal{I}(\bm{\eta}) \mathbf{M}$, the difference
$\mathbb{E}[(\hat{\bm{\eta}} - \bm{\eta})(\hat{\bm{\eta}} - \bm{\eta})^\top] -
\mathbf{M}(\mathbf{M}^\top \mathcal{I}(\bm{\eta})\mathbf{M})^{-1}\mathbf{M}^\top$ is positive
semidefinite. -/
theorem constrained_crlb_posSemidef {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N d : ℕ}
    (η : Fin N → ℝ) (ηHat s : Ω → (Fin N → ℝ)) (M : Matrix (Fin N) (Fin d) ℝ)
    (hee : ∀ i j, Integrable (fun ω ↦ (ηHat ω i - η i) * (ηHat ω j - η j)) μ)
    (hes : ∀ i j, Integrable (fun ω ↦ (ηHat ω i - η i) * s ω j) μ)
    (hss : ∀ i j, Integrable (fun ω ↦ s ω i * s ω j) μ)
    (hunb : errorScoreCrossCov μ η ηHat s * M = M)
    (hpos : (Mᵀ * scoreFisherInfoMatrix μ s * M).PosDef) :
    (errorCovariance μ η ηHat - constrainedFIMInv (scoreFisherInfoMatrix μ s) M).PosSemidef := by
  set errCov := errorCovariance μ η ηHat
  set FIM := scoreFisherInfoMatrix μ s
  set crossCov := errorScoreCrossCov μ η ηHat s
  set A := Mᵀ * FIM * M
  have hA_inv_symm : (A⁻¹)ᵀ = A⁻¹ := hpos.inv.1.isSymm
  have hA_mul_inv : A * A⁻¹ = 1 := by
    let _ := hpos.isUnit.invertible
    exact Matrix.mul_inv_of_invertible A
  have herr_symm : errCovᵀ = errCov := by
    ext i j
    simp only [errCov, errorCovariance_apply, Matrix.transpose_apply, mul_comm]
  have hcon_symm : (constrainedFIMInv FIM M)ᵀ = constrainedFIMInv FIM M := by
    rw [constrainedFIMInv_def]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hA_inv_symm' : (Mᵀ * (FIM * M))⁻¹ᵀ = (Mᵀ * (FIM * M))⁻¹ := by
      dsimp only [A] at hA_inv_symm
      simpa only [Matrix.mul_assoc] using hA_inv_symm
    rw [hA_inv_symm']
  have hsymm : (errCov - constrainedFIMInv FIM M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, herr_symm, hcon_symm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
  rw [star_trivial]
  set e : Ω → (Fin N → ℝ) := fun ω i ↦ ηHat ω i - η i
  set u : Fin d → ℝ := A⁻¹ *ᵥ (Mᵀ *ᵥ v)
  set w : Fin N → ℝ := M *ᵥ u
  set Z : Ω → ℝ := fun ω ↦ dotProduct v (e ω) - dotProduct w (s ω)
  have hZ_nonneg : 0 ≤ ∫ ω, Z ω ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (Z ω)
  have hint1 : Integrable (fun ω ↦ dotProduct v (e ω) * dotProduct v (e ω)) μ := by
    have h1 : (fun ω ↦ dotProduct v (e ω) * dotProduct v (e ω)) =
        fun ω ↦ ∑ i : Fin N, ∑ j : Fin N, (v i * v j) * (e ω i * e ω j) := by
      ext ω
      rw [dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h1]
    exact integrable_finset_sum' _ fun i _ ↦
      integrable_finset_sum' _ fun j _ ↦ (hee i j).const_mul _
  have hint2 : Integrable (fun ω ↦ dotProduct v (e ω) * dotProduct w (s ω)) μ := by
    have h2 : (fun ω ↦ dotProduct v (e ω) * dotProduct w (s ω)) =
        fun ω ↦ ∑ i : Fin N, ∑ j : Fin N, (v i * w j) * (e ω i * s ω j) := by
      ext ω
      rw [dotProduct, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h2]
    exact integrable_finset_sum' _ fun i _ ↦
      integrable_finset_sum' _ fun j _ ↦ (hes i j).const_mul _
  have hint3 : Integrable (fun ω ↦ dotProduct w (s ω) * dotProduct w (s ω)) μ := by
    have h3 : (fun ω ↦ dotProduct w (s ω) * dotProduct w (s ω)) =
        fun ω ↦ ∑ i : Fin N, ∑ j : Fin N, (w i * w j) * (s ω i * s ω j) := by
      ext ω
      rw [dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h3]
    exact integrable_finset_sum' _ fun i _ ↦
      integrable_finset_sum' _ fun j _ ↦ (hss i j).const_mul _
  have hZ_eq : (fun ω ↦ Z ω ^ 2) =
      fun ω ↦ (dotProduct v (e ω) * dotProduct v (e ω) -
        2 * (dotProduct v (e ω) * dotProduct w (s ω))) +
        dotProduct w (s ω) * dotProduct w (s ω) := by
    ext ω
    simp only [Z]
    ring
  have hadd : (∫ ω, (dotProduct v (e ω) * dotProduct v (e ω) -
        2 * (dotProduct v (e ω) * dotProduct w (s ω))) +
        dotProduct w (s ω) * dotProduct w (s ω) ∂μ) =
      (∫ ω, dotProduct v (e ω) * dotProduct v (e ω) -
        2 * (dotProduct v (e ω) * dotProduct w (s ω)) ∂μ) +
      (∫ ω, dotProduct w (s ω) * dotProduct w (s ω) ∂μ) :=
    integral_add (hint1.sub (hint2.const_mul 2)) hint3
  have hsub : (∫ ω, dotProduct v (e ω) * dotProduct v (e ω) -
        2 * (dotProduct v (e ω) * dotProduct w (s ω)) ∂μ) =
      (∫ ω, dotProduct v (e ω) * dotProduct v (e ω) ∂μ) -
      2 * (∫ ω, dotProduct v (e ω) * dotProduct w (s ω) ∂μ) := by
    rw [integral_sub hint1 (hint2.const_mul 2), integral_const_mul]
  rw [hZ_eq, hadd, hsub] at hZ_nonneg
  have hI1 : (∫ ω, dotProduct v (e ω) * dotProduct v (e ω) ∂μ) = dotProduct v (errCov *ᵥ v) :=
    integral_dotProduct_mul_dotProduct μ v v e e hee
  have hI2 : (∫ ω, dotProduct v (e ω) * dotProduct w (s ω) ∂μ) = dotProduct v (crossCov *ᵥ w) :=
    integral_dotProduct_mul_dotProduct μ v w e s hes
  have hI3 : (∫ ω, dotProduct w (s ω) * dotProduct w (s ω) ∂μ) = dotProduct w (FIM *ᵥ w) :=
    integral_dotProduct_mul_dotProduct μ w w s s hss
  have hcross_w : dotProduct v (crossCov *ᵥ w) = dotProduct v w := by
    have hw1 : crossCov *ᵥ w = w := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, hunb]
    rw [hw1]
  have hquad_w : dotProduct w (FIM *ᵥ w) = dotProduct v w := by
    calc dotProduct w (FIM *ᵥ w)
        = ((M *ᵥ u) ᵥ* FIM) ⬝ᵥ (M *ᵥ u) := Matrix.dotProduct_mulVec (M *ᵥ u) FIM (M *ᵥ u)
      _ = ((u ᵥ* Mᵀ) ᵥ* FIM) ⬝ᵥ (M *ᵥ u) := by rw [← Matrix.vecMul_transpose]
      _ = (u ᵥ* (Mᵀ * FIM)) ⬝ᵥ (M *ᵥ u) := by rw [Matrix.vecMul_vecMul]
      _ = dotProduct u ((Mᵀ * FIM) *ᵥ (M *ᵥ u)) :=
          (Matrix.dotProduct_mulVec u (Mᵀ * FIM) (M *ᵥ u)).symm
      _ = dotProduct u ((A * A⁻¹) *ᵥ (Mᵀ *ᵥ v)) := by
          simp only [A, u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct u (Mᵀ *ᵥ v) := by
          rw [hA_mul_inv, Matrix.one_mulVec]
      _ = (u ᵥ* Mᵀ) ⬝ᵥ v := Matrix.dotProduct_mulVec u Mᵀ v
      _ = (M *ᵥ u) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]
      _ = dotProduct v w := dotProduct_comm (M *ᵥ u) v
  have hw_con : constrainedFIMInv FIM M *ᵥ v = w := by
    simp only [constrainedFIMInv_def, A, w, u, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hI1, hI2, hI3, hcross_w, hquad_w] at hZ_nonneg
  rw [Matrix.sub_mulVec, dotProduct_sub, hw_con]
  linarith

/-- Column-scaling invariance of $\mathbf{M}(\mathbf{M}^\top \mathcal{I}\mathbf{M})^{-1}
\mathbf{M}^\top$: replacing $\mathbf{M}$ by $c\mathbf{M}$ for any $c \neq 0$ leaves the
constrained FIM inverse unchanged when $\mathbf{M}^\top \mathcal{I}\mathbf{M}$ is invertible. -/
theorem constrained_crlb_smul_invariant {N d : ℕ} (FIM : Matrix (Fin N) (Fin N) ℝ)
    (M : Matrix (Fin N) (Fin d) ℝ) (hA : IsUnit (Mᵀ * FIM * M)) {c : ℝ} (hc : c ≠ 0) :
    constrainedFIMInv FIM (c • M) = constrainedFIMInv FIM M := by
  have hgram : (c • M)ᵀ * FIM * (c • M) = (c * c) • (Mᵀ * FIM * M) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hdet : IsUnit (Mᵀ * FIM * M).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hinv : ((c * c) • (Mᵀ * FIM * M))⁻¹ = (c * c)⁻¹ • (Mᵀ * FIM * M)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (mul_ne_zero hc hc),
      one_smul, Matrix.mul_nonsing_inv _ hdet]
  rw [constrainedFIMInv_def, constrainedFIMInv_def, hgram, hinv,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul,
    mul_inv_cancel₀ (mul_ne_zero hc hc), one_smul]

/-- Unconstrained Cramér–Rao Lower Bound ($K = 0$ special case of `constrained_crlb_posSemidef`
with $\mathbf{M} = \mathbf{I}_N$, Section III-A line 278): under unbiasedness
$\mathbb{E}[(\hat{\bm{\eta}} - \bm{\eta})\mathbf{s}^\top] = \mathbf{I}_N$ and positive
definiteness of $\mathcal{I}(\bm{\eta})$,
$\mathbb{E}[(\hat{\bm{\eta}} - \bm{\eta})(\hat{\bm{\eta}} - \bm{\eta})^\top] -
\mathcal{I}(\bm{\eta})^{-1} \succeq \mathbf{0}$. -/
theorem unconstrained_crlb_posSemidef {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ}
    (η : Fin N → ℝ) (ηHat s : Ω → (Fin N → ℝ))
    (hee : ∀ i j, Integrable (fun ω ↦ (ηHat ω i - η i) * (ηHat ω j - η j)) μ)
    (hes : ∀ i j, Integrable (fun ω ↦ (ηHat ω i - η i) * s ω j) μ)
    (hss : ∀ i j, Integrable (fun ω ↦ s ω i * s ω j) μ)
    (hunb : errorScoreCrossCov μ η ηHat s = 1)
    (hpos : (scoreFisherInfoMatrix μ s).PosDef) :
    (errorCovariance μ η ηHat - (scoreFisherInfoMatrix μ s)⁻¹).PosSemidef := by
  have hM := constrained_crlb_posSemidef μ η ηHat s (1 : Matrix (Fin N) (Fin N) ℝ)
    hee hes hss (by simp [hunb])
    (by simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]; exact hpos)
  simpa [constrainedFIMInv_def] using hM

/-! ### 3. $\mathrm{O}(3)$ Orthogonality Constraints, Jacobian, and Null-Space Matrix -/

/-- Six orthogonality constraints $\mathbf{h}(\mathbf{r}) = [\Vert\mathbf{r}_1\Vert^2 - 1,
\mathbf{r}_2^\top \mathbf{r}_1, \mathbf{r}_3^\top \mathbf{r}_1, \Vert\mathbf{r}_2\Vert^2 - 1,
\mathbf{r}_2^\top \mathbf{r}_3, \Vert\mathbf{r}_3\Vert^2 - 1]^\top \in \mathbb{R}^6$ from eq.
(19). -/
def orthConstraints (r : Fin 9 → ℝ) : Fin 6 → ℝ :=
  ![(r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) - 1,
    r 3 * r 0 + r 4 * r 1 + r 5 * r 2,
    r 6 * r 0 + r 7 * r 1 + r 8 * r 2,
    (r 3 ^ 2 + r 4 ^ 2 + r 5 ^ 2) - 1,
    r 3 * r 6 + r 4 * r 7 + r 5 * r 8,
    (r 6 ^ 2 + r 7 ^ 2 + r 8 ^ 2) - 1]

/-- Vanishing of `orthConstraints (vecMat3 R)` characterizes orthogonal matrices
$\mathbf{R}^\top \mathbf{R} = \mathbf{I}_3$. -/
theorem orthConstraints_vecMat3_eq_zero_iff (R : Matrix (Fin 3) (Fin 3) ℝ) :
    orthConstraints (vecMat3 R) = 0 ↔ Rᵀ * R = 1 := by
  constructor
  · intro h
    have h0 : (R 0 0 ^ 2 + R 1 0 ^ 2 + R 2 0 ^ 2) - 1 = 0 := congr_fun h 0
    have h1 : R 0 1 * R 0 0 + R 1 1 * R 1 0 + R 2 1 * R 2 0 = 0 := congr_fun h 1
    have h2 : R 0 2 * R 0 0 + R 1 2 * R 1 0 + R 2 2 * R 2 0 = 0 := congr_fun h 2
    have h3 : (R 0 1 ^ 2 + R 1 1 ^ 2 + R 2 1 ^ 2) - 1 = 0 := congr_fun h 3
    have h4 : R 0 1 * R 0 2 + R 1 1 * R 1 2 + R 2 1 * R 2 2 = 0 := congr_fun h 4
    have h5 : (R 0 2 ^ 2 + R 1 2 ^ 2 + R 2 2 ^ 2) - 1 = 0 := congr_fun h 5
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;>
      nlinarith
  · intro hR
    have h00 : (Rᵀ * R) 0 0 = 1 := by simp [hR]
    have h10 : (Rᵀ * R) 1 0 = 0 := by simp [hR]
    have h20 : (Rᵀ * R) 2 0 = 0 := by simp [hR]
    have h11 : (Rᵀ * R) 1 1 = 1 := by simp [hR]
    have h12 : (Rᵀ * R) 1 2 = 0 := by simp [hR]
    have h22 : (Rᵀ * R) 2 2 = 1 := by simp [hR]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Fin.isValue] at h00 h10 h20 h11 h12 h22
    ext k
    fin_cases k <;>
      simp [orthConstraints, vecMat3_apply] <;>
      nlinarith

/-- For any $\mathbf{R} \in \mathrm{SO}(3)$, `orthConstraints (vecMat3 R) = 0`. -/
theorem orthConstraints_vecMat3_of_mem_so3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    orthConstraints (vecMat3 R) = 0 :=
  (orthConstraints_vecMat3_eq_zero_iff R).mpr (transpose_mul_self_of_mem_so3 hR)

/-- Exact $6 \times 9$ Jacobian matrix $\frac{\partial \mathbf{h}(\mathbf{r})}{\partial
\mathbf{r}^\top}$ of the orthogonality constraint map `orthConstraints`. -/
def orthConstraintsJacobian (r : Fin 9 → ℝ) : Matrix (Fin 6) (Fin 9) ℝ :=
  Matrix.of ![
    ![2 * r 0, 2 * r 1, 2 * r 2, 0, 0, 0, 0, 0, 0],
    ![r 3, r 4, r 5, r 0, r 1, r 2, 0, 0, 0],
    ![r 6, r 7, r 8, 0, 0, 0, r 0, r 1, r 2],
    ![0, 0, 0, 2 * r 3, 2 * r 4, 2 * r 5, 0, 0, 0],
    ![0, 0, 0, r 6, r 7, r 8, r 3, r 4, r 5],
    ![0, 0, 0, 0, 0, 0, 2 * r 6, 2 * r 7, 2 * r 8]
  ]

/-- Fréchet differentiability of `orthConstraints` at every `r : Fin 9 → ℝ` with derivative
given by `(Matrix.mulVecLin (orthConstraintsJacobian r)).toContinuousLinearMap`. -/
theorem hasFDerivAt_orthConstraints (r : Fin 9 → ℝ) :
    HasFDerivAt orthConstraints
      (Matrix.mulVecLin (orthConstraintsJacobian r)).toContinuousLinearMap r := by
  let p : Fin 9 → ((Fin 9 → ℝ) →L[ℝ] ℝ) :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 9 ↦ ℝ) j
  have hc : ∀ j : Fin 9, HasFDerivAt (fun x : Fin 9 → ℝ ↦ x j) (p j) r :=
    fun j ↦ hasFDerivAt_apply j r
  have hsq : ∀ j : Fin 9,
      HasFDerivAt (fun x : Fin 9 → ℝ ↦ x j ^ 2) ((2 • r j ^ (2 - 1)) • p j) r :=
    fun j ↦ (hc j).pow 2
  have hmul : ∀ a b : Fin 9,
      HasFDerivAt (fun x : Fin 9 → ℝ ↦ x a * x b) (r a • p b + r b • p a) r :=
    fun a b ↦ (hc a).mul (hc b)
  have hf0 : HasFDerivAt (fun x : Fin 9 → ℝ ↦ (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) - 1)
      (((2 • r 0 ^ (2 - 1)) • p 0 + (2 • r 1 ^ (2 - 1)) • p 1) +
        (2 • r 2 ^ (2 - 1)) • p 2) r :=
    (((hsq 0).add (hsq 1)).add (hsq 2)).sub_const 1
  have hf1 : HasFDerivAt (fun x : Fin 9 → ℝ ↦ x 3 * x 0 + x 4 * x 1 + x 5 * x 2)
      (((r 3 • p 0 + r 0 • p 3) + (r 4 • p 1 + r 1 • p 4)) +
        (r 5 • p 2 + r 2 • p 5)) r :=
    ((hmul 3 0).add (hmul 4 1)).add (hmul 5 2)
  have hf2 : HasFDerivAt (fun x : Fin 9 → ℝ ↦ x 6 * x 0 + x 7 * x 1 + x 8 * x 2)
      (((r 6 • p 0 + r 0 • p 6) + (r 7 • p 1 + r 1 • p 7)) +
        (r 8 • p 2 + r 2 • p 8)) r :=
    ((hmul 6 0).add (hmul 7 1)).add (hmul 8 2)
  have hf3 : HasFDerivAt (fun x : Fin 9 → ℝ ↦ (x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) - 1)
      (((2 • r 3 ^ (2 - 1)) • p 3 + (2 • r 4 ^ (2 - 1)) • p 4) +
        (2 • r 5 ^ (2 - 1)) • p 5) r :=
    (((hsq 3).add (hsq 4)).add (hsq 5)).sub_const 1
  have hf4 : HasFDerivAt (fun x : Fin 9 → ℝ ↦ x 3 * x 6 + x 4 * x 7 + x 5 * x 8)
      (((r 3 • p 6 + r 6 • p 3) + (r 4 • p 7 + r 7 • p 4)) +
        (r 5 • p 8 + r 8 • p 5)) r :=
    ((hmul 3 6).add (hmul 4 7)).add (hmul 5 8)
  have hf5 : HasFDerivAt (fun x : Fin 9 → ℝ ↦ (x 6 ^ 2 + x 7 ^ 2 + x 8 ^ 2) - 1)
      (((2 • r 6 ^ (2 - 1)) • p 6 + (2 • r 7 ^ (2 - 1)) • p 7) +
        (2 • r 8 ^ (2 - 1)) • p 8) r :=
    (((hsq 6).add (hsq 7)).add (hsq 8)).sub_const 1
  let L : Fin 6 → ((Fin 9 → ℝ) →L[ℝ] ℝ) := ![
    ((2 • r 0 ^ (2 - 1)) • p 0 + (2 • r 1 ^ (2 - 1)) • p 1) +
      (2 • r 2 ^ (2 - 1)) • p 2,
    ((r 3 • p 0 + r 0 • p 3) + (r 4 • p 1 + r 1 • p 4)) + (r 5 • p 2 + r 2 • p 5),
    ((r 6 • p 0 + r 0 • p 6) + (r 7 • p 1 + r 1 • p 7)) + (r 8 • p 2 + r 2 • p 8),
    ((2 • r 3 ^ (2 - 1)) • p 3 + (2 • r 4 ^ (2 - 1)) • p 4) +
      (2 • r 5 ^ (2 - 1)) • p 5,
    ((r 3 • p 6 + r 6 • p 3) + (r 4 • p 7 + r 7 • p 4)) + (r 5 • p 8 + r 8 • p 5),
    ((2 • r 6 ^ (2 - 1)) • p 6 + (2 • r 7 ^ (2 - 1)) • p 7) +
      (2 • r 8 ^ (2 - 1)) • p 8
  ]
  have hpi : HasFDerivAt orthConstraints (ContinuousLinearMap.pi L) r := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i <;> assumption
  have hL_eq : ContinuousLinearMap.pi L =
      (Matrix.mulVecLin (orthConstraintsJacobian r)).toContinuousLinearMap := by
    ext v i
    fin_cases i <;>
      simp [L, p, Matrix.mulVec, dotProduct, sum_fin_nine, orthConstraintsJacobian] <;>
      ring
  rwa [hL_eq] at hpi

/-- Null-space basis matrix $\mathbf{M} \in \mathbb{R}^{9 \times 3}$ from eq. (20):
$\mathbf{M} = \begin{bmatrix} -\mathbf{r}_3 & \mathbf{0} & \mathbf{r}_2 \\
\mathbf{0} & -\mathbf{r}_3 & -\mathbf{r}_1 \\
\mathbf{r}_1 & \mathbf{r}_2 & \mathbf{0} \end{bmatrix}$. -/
def nullSpaceBasisMat (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 9) (Fin 3) ℝ :=
  Matrix.of ![
    ![-R 0 2, 0, R 0 1],
    ![-R 1 2, 0, R 1 1],
    ![-R 2 2, 0, R 2 1],
    ![0, -R 0 2, -R 0 0],
    ![0, -R 1 2, -R 1 0],
    ![0, -R 2 2, -R 2 0],
    ![R 0 0, R 0 1, 0],
    ![R 1 0, R 1 1, 0],
    ![R 2 0, R 2 1, 0]
  ]

/-- Orthonormalized null-space basis matrix $\tilde{\mathbf{M}} = \frac{1}{\sqrt{2}} \mathbf{M}$
satisfying $\tilde{\mathbf{M}}^\top \tilde{\mathbf{M}} = \mathbf{I}_3$ when $\mathbf{R}^\top
\mathbf{R} = \mathbf{I}_3$. -/
noncomputable def normalizedNullSpaceBasisMat (R : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 9) (Fin 3) ℝ :=
  (Real.sqrt 2)⁻¹ • nullSpaceBasisMat R

/-- For any orthogonal matrix $\mathbf{R}$ ($\mathbf{R}^\top \mathbf{R} = \mathbf{I}_3$), the
columns of `nullSpaceBasisMat R` lie in the null space of `orthConstraintsJacobian (vecMat3 R)`. -/
theorem orthConstraintsJacobian_mul_nullSpaceBasisMat {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : Rᵀ * R = 1) :
    orthConstraintsJacobian (vecMat3 R) * nullSpaceBasisMat R = 0 := by
  have h00 : (Rᵀ * R) 0 0 = 1 := by simp [hR]
  have h01 : (Rᵀ * R) 0 1 = 0 := by simp [hR]
  have h02 : (Rᵀ * R) 0 2 = 0 := by simp [hR]
  have h11 : (Rᵀ * R) 1 1 = 1 := by simp [hR]
  have h12 : (Rᵀ * R) 1 2 = 0 := by simp [hR]
  have h22 : (Rᵀ * R) 2 2 = 1 := by simp [hR]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Fin.isValue] at h00 h01 h02 h11 h12 h22
  ring_nf at h00 h01 h02 h11 h12 h22
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, sum_fin_nine, orthConstraintsJacobian, nullSpaceBasisMat,
      vecMat3_apply] <;>
    ring_nf <;>
    linarith

/-- Column Gram matrix identity: for $\mathbf{R}^\top \mathbf{R} = \mathbf{I}_3$,
$\mathbf{M}^\top \mathbf{M} = 2 \mathbf{I}_3$. -/
theorem transpose_mul_nullSpaceBasisMat {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : Rᵀ * R = 1) :
    (nullSpaceBasisMat R)ᵀ * nullSpaceBasisMat R = (2 : ℝ) • 1 := by
  have h00 : (Rᵀ * R) 0 0 = 1 := by simp [hR]
  have h01 : (Rᵀ * R) 0 1 = 0 := by simp [hR]
  have h02 : (Rᵀ * R) 0 2 = 0 := by simp [hR]
  have h11 : (Rᵀ * R) 1 1 = 1 := by simp [hR]
  have h12 : (Rᵀ * R) 1 2 = 0 := by simp [hR]
  have h22 : (Rᵀ * R) 2 2 = 1 := by simp [hR]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Fin.isValue] at h00 h01 h02 h11 h12 h22
  ring_nf at h00 h01 h02 h11 h12 h22
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, sum_fin_nine, nullSpaceBasisMat] <;>
    ring_nf <;>
    linarith

/-- Orthonormality of `normalizedNullSpaceBasisMat R`:
$\tilde{\mathbf{M}}^\top \tilde{\mathbf{M}} = \mathbf{I}_3$ when $\mathbf{R}^\top \mathbf{R} =
\mathbf{I}_3$. -/
theorem transpose_mul_normalizedNullSpaceBasisMat {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : Rᵀ * R = 1) :
    (normalizedNullSpaceBasisMat R)ᵀ * normalizedNullSpaceBasisMat R = 1 := by
  rw [normalizedNullSpaceBasisMat, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, transpose_mul_nullSpaceBasisMat hR, smul_smul]
  have hsqrt : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    calc (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2
        = (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by rw [hsq]
      _ = 1 := by field_simp [hne]
  rw [hsqrt, one_smul]

private def skewMat3 (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![0, -v 2, v 0],
    ![v 2, 0, v 1],
    ![-v 0, -v 1, 0]
  ]

private lemma unvecMat3_nullSpaceBasisMat_mulVec (R : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    unvecMat3 (nullSpaceBasisMat R *ᵥ v) = R * skewMat3 v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unvecMat3_apply, dotProduct, nullSpaceBasisMat, skewMat3,
      Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

private lemma transpose_skewMat3 (v : Fin 3 → ℝ) : (skewMat3 v)ᵀ = -skewMat3 v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewMat3]

/-- Tangent-space skew-symmetry: for any orthogonal matrix $\mathbf{R}$ ($\mathbf{R}^\top
\mathbf{R} = \mathbf{I}_3$) and any coordinate vector $\mathbf{v} \in \mathbb{R}^3$,
$\mathbf{R}^\top \mathrm{unvec}(\mathbf{M}\mathbf{v})$ is skew-symmetric. -/
theorem skew_transpose_mul_unvecMat3_nullSpace {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : Rᵀ * R = 1) (v : Fin 3 → ℝ) :
    (Rᵀ * unvecMat3 (nullSpaceBasisMat R *ᵥ v))ᵀ =
      -(Rᵀ * unvecMat3 (nullSpaceBasisMat R *ᵥ v)) := by
  have hprod : Rᵀ * unvecMat3 (nullSpaceBasisMat R *ᵥ v) = skewMat3 v := by
    rw [unvecMat3_nullSpaceBasisMat_mulVec, ← Matrix.mul_assoc, hR, Matrix.one_mul]
  rw [hprod, transpose_skewMat3]

/-! ### 4. Orientation FIM and Orientation Error Bound (OEB) -/

/-- Unconstrained Fisher information matrix $\mathcal{I}(\mathbf{r}) = \boldsymbol{\Upsilon}
\mathcal{I}(\bm{\theta}) \boldsymbol{\Upsilon}^\top \in \mathbb{R}^{9 \times 9}$ of the
vectorized rotation matrix $\mathbf{r} = \mathrm{vec}(\mathbf{R})$ (eq. (17)). -/
def unconstrainedOrientationFIM {d : ℕ} (Upsilon : Matrix (Fin 9) (Fin d) ℝ)
    (fimTheta : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  Upsilon * fimTheta * Upsilonᵀ

/-- Definitional expansion of `unconstrainedOrientationFIM`. -/
theorem unconstrainedOrientationFIM_def {d : ℕ} (Upsilon : Matrix (Fin 9) (Fin d) ℝ)
    (fimTheta : Matrix (Fin d) (Fin d) ℝ) :
    unconstrainedOrientationFIM Upsilon fimTheta = Upsilon * fimTheta * Upsilonᵀ := rfl

/-- When $\mathcal{I}(\bm{\theta})$ is positive semidefinite, the unconstrained orientation FIM
$\mathcal{I}(\mathbf{r}) = \boldsymbol{\Upsilon} \mathcal{I}(\bm{\theta})
\boldsymbol{\Upsilon}^\top$ is positive semidefinite. -/
theorem posSemidef_unconstrainedOrientationFIM {d : ℕ} (Upsilon : Matrix (Fin 9) (Fin d) ℝ)
    {fimTheta : Matrix (Fin d) (Fin d) ℝ} (hfim : fimTheta.PosSemidef) :
    (unconstrainedOrientationFIM Upsilon fimTheta).PosSemidef := by
  rw [unconstrainedOrientationFIM_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hfim.mul_mul_conjTranspose_same Upsilon

/-- Specialization to the diagonal von Mises measurement FIM: for nonnegative concentrations
$\kappa_i \ge 0$, `unconstrainedOrientationFIM Upsilon (measurementFIM κ)` is positive
semidefinite. -/
theorem posSemidef_unconstrainedOrientationFIM_measurementFIM {d : ℕ}
    (Upsilon : Matrix (Fin 9) (Fin d) ℝ) {κ : Fin d → ℝ} (hκ : ∀ i, 0 ≤ κ i) :
    (unconstrainedOrientationFIM Upsilon (measurementFIM κ)).PosSemidef :=
  posSemidef_unconstrainedOrientationFIM Upsilon (posSemidef_measurementFIM hκ)

/-- Constrained orientation FIM inverse
$\mathcal{I}_{\mathrm{const}}^{-1}(\mathbf{r}) = \mathbf{M}(\mathbf{M}^\top
\mathcal{I}(\mathbf{r}) \mathbf{M})^{-1}\mathbf{M}^\top \in \mathbb{R}^{9 \times 9}$ (eq.
(12) specialized to $\mathrm{SO}(3)$). -/
noncomputable def constrainedOrientationFIMInv (R : Matrix (Fin 3) (Fin 3) ℝ)
    (fimR : Matrix (Fin 9) (Fin 9) ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  constrainedFIMInv fimR (nullSpaceBasisMat R)

/-- Definitional expansion of `constrainedOrientationFIMInv`. -/
theorem constrainedOrientationFIMInv_def (R : Matrix (Fin 3) (Fin 3) ℝ)
    (fimR : Matrix (Fin 9) (Fin 9) ℝ) :
    constrainedOrientationFIMInv R fimR =
      let M := nullSpaceBasisMat R
      M * (Mᵀ * fimR * M)⁻¹ * Mᵀ := rfl

/-- Using the orthonormalized null-space basis
$\tilde{\mathbf{M}} = \frac{1}{\sqrt{2}}\mathbf{M}$ yields the identical constrained
orientation FIM inverse when $\mathbf{M}^\top \mathcal{I}(\mathbf{r}) \mathbf{M}$ is
invertible. -/
theorem constrainedOrientationFIMInv_eq_normalized (R : Matrix (Fin 3) (Fin 3) ℝ)
    (fimR : Matrix (Fin 9) (Fin 9) ℝ)
    (hA : IsUnit ((nullSpaceBasisMat R)ᵀ * fimR * nullSpaceBasisMat R)) :
    constrainedFIMInv fimR (normalizedNullSpaceBasisMat R) =
      constrainedOrientationFIMInv R fimR :=
  constrained_crlb_smul_invariant fimR (nullSpaceBasisMat R) hA
    (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))

/-- Whenever $\mathcal{I}(\mathbf{r})$ is positive semidefinite, the constrained orientation FIM
inverse $\mathcal{I}_{\mathrm{const}}^{-1}(\mathbf{r})$ is positive semidefinite. -/
theorem posSemidef_constrainedOrientationFIMInv (R : Matrix (Fin 3) (Fin 3) ℝ)
    {fimR : Matrix (Fin 9) (Fin 9) ℝ} (hfim : fimR.PosSemidef) :
    (constrainedOrientationFIMInv R fimR).PosSemidef := by
  rw [constrainedOrientationFIMInv_def]
  dsimp only
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ((hfim.conjTranspose_mul_mul_same (nullSpaceBasisMat R)).inv).mul_mul_conjTranspose_same
    (nullSpaceBasisMat R)

/-- Orientation Error Bound (OEB, eq. (21)):
$\mathrm{OEB} = \sqrt{\mathrm{tr}(\mathcal{I}_{\mathrm{const}}^{-1}(\mathbf{r}))}$. -/
noncomputable def orientationErrorBound (R : Matrix (Fin 3) (Fin 3) ℝ)
    (fimR : Matrix (Fin 9) (Fin 9) ℝ) : ℝ :=
  Real.sqrt (constrainedOrientationFIMInv R fimR).trace

/-- Definitional expansion of `orientationErrorBound`. -/
theorem orientationErrorBound_def (R : Matrix (Fin 3) (Fin 3) ℝ)
    (fimR : Matrix (Fin 9) (Fin 9) ℝ) :
    orientationErrorBound R fimR = Real.sqrt (constrainedOrientationFIMInv R fimR).trace := rfl

/-- The orientation error bound is always nonnegative. -/
theorem orientationErrorBound_nonneg (R : Matrix (Fin 3) (Fin 3) ℝ)
    (fimR : Matrix (Fin 9) (Fin 9) ℝ) :
    0 ≤ orientationErrorBound R fimR :=
  Real.sqrt_nonneg _

/-- Trace of the vectorized error covariance equals the mean squared Euclidean error
$\mathbb{E}[\Vert \hat{\mathbf{r}} - \mathbf{r} \Vert_2^2]$. -/
theorem trace_errorCovariance_vecMat3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (RHat : Ω → Matrix (Fin 3) (Fin 3) ℝ)
    (hint : ∀ k : Fin 9, Integrable (fun ω ↦ (vecMat3 (RHat ω) k - vecMat3 R k) ^ 2) μ) :
    (errorCovariance μ (vecMat3 R) (fun ω ↦ vecMat3 (RHat ω))).trace =
      ∫ ω, ∑ k : Fin 9, (vecMat3 (RHat ω) k - vecMat3 R k) ^ 2 ∂μ := by
  simp only [Matrix.trace, Matrix.diag, errorCovariance_apply, ← sq]
  exact (integral_finset_sum' _ fun k _ ↦ hint k).symm

/-- Trace of the vectorized error covariance equals the mean squared Frobenius error
$\mathbb{E}[\Vert \hat{\mathbf{R}} - \mathbf{R} \Vert_F^2]$ (eq. (22)). -/
theorem trace_errorCovariance_vecMat3_frobenius {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (RHat : Ω → Matrix (Fin 3) (Fin 3) ℝ)
    (hint : ∀ k : Fin 9, Integrable (fun ω ↦ (vecMat3 (RHat ω) k - vecMat3 R k) ^ 2) μ) :
    (errorCovariance μ (vecMat3 R) (fun ω ↦ vecMat3 (RHat ω))).trace =
      ∫ ω, ((RHat ω - R)ᵀ * (RHat ω - R)).trace ∂μ := by
  rw [trace_errorCovariance_vecMat3 μ R RHat hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact sum_sq_vecMat3_sub (RHat ω) R

/-- Orientation Error Bound inequality (eqs. (21)–(22)):
$\mathrm{OEB} = \sqrt{\mathrm{tr}(\mathcal{I}_{\mathrm{const}}^{-1}(\mathbf{r}))} \le
\sqrt{\mathrm{tr}(\mathbb{E}[(\hat{\mathbf{r}} - \mathbf{r})(\hat{\mathbf{r}} -
\mathbf{r})^\top])}$. -/
theorem orientationErrorBound_le_sqrt_mse {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (RHat s : Ω → (Fin 9 → ℝ))
    (hee : ∀ i j, Integrable (fun ω ↦ (RHat ω i - vecMat3 R i) * (RHat ω j - vecMat3 R j)) μ)
    (hes : ∀ i j, Integrable (fun ω ↦ (RHat ω i - vecMat3 R i) * s ω j) μ)
    (hss : ∀ i j, Integrable (fun ω ↦ s ω i * s ω j) μ)
    (hunb : errorScoreCrossCov μ (vecMat3 R) RHat s * nullSpaceBasisMat R = nullSpaceBasisMat R)
    (hpos : ((nullSpaceBasisMat R)ᵀ * scoreFisherInfoMatrix μ s * nullSpaceBasisMat R).PosDef) :
    orientationErrorBound R (scoreFisherInfoMatrix μ s) ≤
      Real.sqrt (errorCovariance μ (vecMat3 R) RHat).trace := by
  have hpsd := constrained_crlb_posSemidef μ (vecMat3 R) RHat s (nullSpaceBasisMat R)
    hee hes hss hunb hpos
  have htr : 0 ≤ (errorCovariance μ (vecMat3 R) RHat -
      constrainedOrientationFIMInv R (scoreFisherInfoMatrix μ s)).trace :=
    hpsd.trace_nonneg
  rw [Matrix.trace_sub, sub_nonneg] at htr
  exact Real.sqrt_le_sqrt htr

/-- Frobenius RMSE form of the Orientation Error Bound inequality (eqs. (21)–(22)):
$\mathrm{OEB} \le \sqrt{\mathbb{E}[\Vert \hat{\mathbf{R}} - \mathbf{R} \Vert_F^2]}$. -/
theorem orientationErrorBound_le_sqrt_frobenius_mse {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (RHat : Ω → Matrix (Fin 3) (Fin 3) ℝ)
    (s : Ω → (Fin 9 → ℝ))
    (hee : ∀ i j,
      Integrable (fun ω ↦ (vecMat3 (RHat ω) i - vecMat3 R i) *
        (vecMat3 (RHat ω) j - vecMat3 R j)) μ)
    (hes : ∀ i j,
      Integrable (fun ω ↦ (vecMat3 (RHat ω) i - vecMat3 R i) * s ω j) μ)
    (hss : ∀ i j, Integrable (fun ω ↦ s ω i * s ω j) μ)
    (hunb : errorScoreCrossCov μ (vecMat3 R) (fun ω ↦ vecMat3 (RHat ω)) s *
      nullSpaceBasisMat R = nullSpaceBasisMat R)
    (hpos : ((nullSpaceBasisMat R)ᵀ * scoreFisherInfoMatrix μ s * nullSpaceBasisMat R).PosDef) :
    orientationErrorBound R (scoreFisherInfoMatrix μ s) ≤
      Real.sqrt (∫ ω, ((RHat ω - R)ᵀ * (RHat ω - R)).trace ∂μ) := by
  have hle := orientationErrorBound_le_sqrt_mse μ R (fun ω ↦ vecMat3 (RHat ω)) s
    hee hes hss hunb hpos
  have hint : ∀ k : Fin 9, Integrable (fun ω ↦ (vecMat3 (RHat ω) k - vecMat3 R k) ^ 2) μ := by
    intro k
    simpa only [sq] using hee k k
  rwa [trace_errorCovariance_vecMat3_frobenius μ R RHat hint] at hle

end Papers.arxiv_2101_01639
