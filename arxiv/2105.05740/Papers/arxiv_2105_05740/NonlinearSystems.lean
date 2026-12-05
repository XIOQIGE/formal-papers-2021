module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Kogan, Ariel Sapir, Luba Sapir, Eytan
   Sapir, Amir Sapir, "Iterative process of order 2 without inverting the derivative",
   arXiv:2105.05740, https://arxiv.org/abs/2105.05740. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2105_05740.KoganProcess

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Kogan's Second-Order Process for Nonlinear Systems of Equations

Formalization under standard Lean axioms of the Kantorovich finite-dimensional norm estimates
(`\eqref{200}`–`\eqref{gamma0lambda}`) from Section 2.3 and the convergence theorems (Theorem 2
and Theorem 3) from Section 3.2 of Kogan, Sapir, Sapir, Sapir, and Sapir (`arXiv:2105.05740`).

## Main declarations

- **Cofactors and adjugate matrix inverses**: `matrixCofactor`, `matrixAdjugateInv`,
  `matrix_mul_matrixAdjugateInv`, `matrixAdjugateInv_mul_matrix`.
- **Sup-norm (`ℓ^∞`) system calculus and Theorem 2**: `piJacobian`, `piSecondPartial`,
  `piMulVecCLM`, `opNorm_piMulVecCLM_le`, `opNorm_piAdjugateInv_le_max`,
  `opNorm_piAdjugateInv_le`, `opNorm_piFderiv2_le`, and `koganTheorem2`.
- **Euclidean-norm (`ℓ^2`) system calculus and Theorem 3**: `euclideanJacobian`,
  `euclideanSecondPartial`, `opNorm_toEuclideanCLM_le_frobenius`,
  `opNorm_euclideanAdjugateInv_le`, `opNorm_toEuclideanCLM_le_sqrt_eigenvalue`,
  `opNorm_euclideanFderiv2_le`, `koganTheorem3`, and `koganTheorem3_of_cofactor`.

## Source correspondence

- `IterativeProcessWithoutInverting_-_KoganSapir.tex`:
  - Section 2.3 (`\label{systems}`, `\eqref{200}`–`\eqref{gamma0lambda}`):
    `opNorm_piAdjugateInv_le_max`, `opNorm_piAdjugateInv_le`, `opNorm_piFderiv2_le`,
    `opNorm_euclideanAdjugateInv_le`, `opNorm_euclideanFderiv2_le`,
    `opNorm_toEuclideanCLM_le_sqrt_eigenvalue`.
  - Section 3.2: `koganTheorem2`,
    `koganTheorem3`, `koganTheorem3_of_cofactor`.

## Formalization Notes

- In `\eqref{200}` (`Section 2.3`), the row/column indices of the cofactors `A_{ij}` are
  transposed: `(J⁻¹)_{ki} = A_{ik} / Δ`, so `‖J⁻¹‖_∞ = max_k (1 / |Δ|) ∑_i |A_{ik}|`; in Theorem 2
  (`2°`), the sum runs over all pairs `(i, k)`, which dominates both row and column sums.
- In `\eqref{202}` (`Section 2.3`) and the footnote to Theorem 3 (`2°`), the denominator inside
  the square root is printed as `|Δ|` instead of `|Δ|^2`: the Frobenius norm of `J⁻¹` is
  `(1 / |Δ|) √(∑_{i,k} A_{ik}^2)`.
- In Theorem 3 (`1°`), the initial residual norm is printed as `√(∑_i x_i^2) ≤ η` instead of
  `√(∑_i f_i(X^{(0)})^2) ≤ η` (`‖P(X^{(0)})‖₂ ≤ η`).
-/

@[expose] public section

namespace Papers.arxiv_2105_05740

open Filter Metric
open scoped InnerProductSpace Matrix NNReal Topology

/-! ### 1. Matrix Cofactors and Adjugate Inverse -/

section MatrixCofactors

variable {n : ℕ}

/-- Abbreviation for `Matrix.cofactor` (`A_{i,j} = M.adjugate j i`). -/
abbrev matrixCofactor (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  M.cofactor

theorem matrixCofactor_def (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    matrixCofactor M i j = M.adjugate j i :=
  Matrix.cofactor_apply M i j

/-- Explicit inverse matrix `U₀ = Δ⁻¹ • M.adjugate` (`Δ = det M`). -/
noncomputable def matrixAdjugateInv (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  M.det⁻¹ • M.adjugate

theorem matrixAdjugateInv_apply (M : Matrix (Fin n) (Fin n) ℝ) (k i : Fin n) :
    matrixAdjugateInv M k i = matrixCofactor M i k / M.det := by
  rw [matrixAdjugateInv, Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div, matrixCofactor_def]

/-- Right inverse identity `M * matrixAdjugateInv M = 1` when `M.det ≠ 0`. -/
theorem matrix_mul_matrixAdjugateInv {M : Matrix (Fin n) (Fin n) ℝ} (hdet : M.det ≠ 0) :
    M * matrixAdjugateInv M = 1 := by
  rw [matrixAdjugateInv, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
    inv_mul_cancel₀ hdet, one_smul]

/-- Left inverse identity `matrixAdjugateInv M * M = 1` when `M.det ≠ 0`. -/
theorem matrixAdjugateInv_mul_matrix {M : Matrix (Fin n) (Fin n) ℝ} (hdet : M.det ≠ 0) :
    matrixAdjugateInv M * M = 1 := by
  rw [matrixAdjugateInv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
    inv_mul_cancel₀ hdet, one_smul]

end MatrixCofactors

/-! ### 2. Sup-Norm (`ℓ^∞`) Nonlinear Systems and Theorem 2 -/

section SupNormSystems

variable {n : ℕ}

/-- Jacobian matrix `J(x)_{i,j} = ∂P_i/∂x_j (x)` for `P : (Fin n → ℝ) → (Fin n → ℝ)`. -/
noncomputable def piJacobian (P : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ P x (Pi.single j 1) i

theorem piJacobian_apply (P : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (i j : Fin n) :
    piJacobian P x i j = fderiv ℝ P x (Pi.single j 1) i := rfl

/-- Second partial derivative `∂²P_i / (∂x_j ∂x_k) (x)` via the second Fréchet derivative. -/
noncomputable def piSecondPartial (P : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (i j k : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ P) x (Pi.single j 1) (Pi.single k 1) i

theorem piSecondPartial_apply (P : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (i j k : Fin n) :
    piSecondPartial P x i j k = fderiv ℝ (fderiv ℝ P) x (Pi.single j 1) (Pi.single k 1) i := rfl

/-- Continuous linear map on `(Fin n → ℝ)` (with sup norm) induced by matrix multiplication. -/
noncomputable def piMulVecCLM (M : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  M.mulVecLin.toContinuousLinearMap

@[simp, grind =]
theorem piMulVecCLM_apply (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    piMulVecCLM M v = M *ᵥ v := rfl

theorem piMulVecCLM_comp (M N : Matrix (Fin n) (Fin n) ℝ) :
    (piMulVecCLM M).comp (piMulVecCLM N) = piMulVecCLM (M * N) := by
  ext v i
  simp [Matrix.mulVec_mulVec]

theorem piMulVecCLM_one :
    piMulVecCLM (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  ext v i
  simp

/-- Expansion of `fderiv ℝ P x` in standard coordinates as `piMulVecCLM (piJacobian P x)`. -/
theorem fderiv_pi_eq_piMulVecCLM (P : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    fderiv ℝ P x = piMulVecCLM (piJacobian P x) := by
  ext u i
  conv_lhs => rw [pi_eq_sum_univ' u]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    piMulVecCLM_apply, Matrix.mulVec, dotProduct, piJacobian_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Kantorovich row-sum bound for `‖piMulVecCLM M‖` in the sup norm (`\eqref{200}`). -/
theorem opNorm_piMulVecCLM_le {M : Matrix (Fin n) (Fin n) ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hrow : ∀ k : Fin n, ∑ i : Fin n, |M k i| ≤ B) :
    ‖piMulVecCLM M‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun v ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hB0 (norm_nonneg v))]
  intro k
  rw [Real.norm_eq_abs, piMulVecCLM_apply, Matrix.mulVec, dotProduct]
  calc |∑ i : Fin n, M k i * v i|
      ≤ ∑ i : Fin n, |M k i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |M k i| * |v i| := by simp only [abs_mul]
    _ ≤ ∑ i : Fin n, |M k i| * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
    _ = (∑ i : Fin n, |M k i|) * ‖v‖ := by rw [← Finset.sum_mul]
    _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right (hrow k) (norm_nonneg v)

/-- Sharp cofactor row-sum bound (`\eqref{200}` corrected):
`‖J⁻¹‖_∞ ≤ max_k (1 / |det J|) ∑_i |A_{i,k}|`. -/
theorem opNorm_piAdjugateInv_le_max [NeZero n] (J : Matrix (Fin n) (Fin n) ℝ) :
    ‖piMulVecCLM (matrixAdjugateInv J)‖ ≤
      (Finset.univ.image fun k : Fin n ↦
        (1 / |J.det|) * ∑ i : Fin n, |J.cofactor i k|).max'
        (Finset.image_nonempty.mpr Finset.univ_nonempty) := by
  let f : Fin n → ℝ := fun k ↦ (1 / |J.det|) * ∑ i : Fin n, |J.cofactor i k|
  have hne : (Finset.univ.image f).Nonempty :=
    Finset.image_nonempty.mpr Finset.univ_nonempty
  have hf0 : 0 ≤ f 0 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hmax_nn : 0 ≤ (Finset.univ.image f).max' hne :=
    hf0.trans (Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ 0)))
  refine opNorm_piMulVecCLM_le hmax_nn fun k ↦ ?_
  calc ∑ i : Fin n, |matrixAdjugateInv J k i|
      = ∑ i : Fin n, |J.cofactor i k| / |J.det| := by
        simp only [matrixAdjugateInv_apply, abs_div]
    _ = f k := by
        dsimp only [f]
        rw [← Finset.sum_div, one_div, div_eq_inv_mul]
    _ ≤ (Finset.univ.image f).max' hne :=
        Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ k))

/-- Cofactor sum bound (`\eqref{200}` / Theorem 2 `2°`):
`‖piMulVecCLM (matrixAdjugateInv J)‖ ≤ (1 / |det J|) ∑_{i,k} |A_{i,k}|`. -/
theorem opNorm_piAdjugateInv_le (J : Matrix (Fin n) (Fin n) ℝ) :
    ‖piMulVecCLM (matrixAdjugateInv J)‖ ≤
      (1 / |J.det|) * ∑ i : Fin n, ∑ k : Fin n, |J.cofactor i k| := by
  refine opNorm_piMulVecCLM_le (by positivity) fun k ↦ ?_
  have hcol_le : ∑ i : Fin n, |J.cofactor i k| ≤
      ∑ i : Fin n, ∑ j : Fin n, |J.cofactor i j| :=
    Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (f := fun j ↦ |J.cofactor i j|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ k)
  calc ∑ i : Fin n, |matrixAdjugateInv J k i|
      = ∑ i : Fin n, |J.cofactor i k| / |J.det| := by
        simp only [matrixAdjugateInv_apply, abs_div]
    _ = (1 / |J.det|) * ∑ i : Fin n, |J.cofactor i k| := by
        rw [← Finset.sum_div, one_div, div_eq_inv_mul]
    _ ≤ (1 / |J.det|) * ∑ i : Fin n, ∑ j : Fin n, |J.cofactor i j| :=
        mul_le_mul_of_nonneg_left hcol_le (by positivity)

/-- Kantorovich second-derivative bound `‖P''(x)‖_∞ ≤ n^2 * L` (`\eqref{201}`). -/
theorem opNorm_piFderiv2_le {P : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ} {L : ℝ}
    (hL0 : 0 ≤ L) (hbound : ∀ i j k : Fin n, |piSecondPartial P x i j k| ≤ L) :
    ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ (n : ℝ) ^ 2 * L := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hexp : fderiv ℝ (fderiv ℝ P) x u v i =
      ∑ j : Fin n, ∑ k : Fin n, u j * v k * piSecondPartial P x i j k := by
    conv_lhs => rw [pi_eq_sum_univ' u]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      piSecondPartial_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [Real.norm_eq_abs, hexp]
  calc |∑ j : Fin n, ∑ k : Fin n, u j * v k * piSecondPartial P x i j k|
      ≤ ∑ j : Fin n, |∑ k : Fin n, u j * v k * piSecondPartial P x i j k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, |u j * v k * piSecondPartial P x i j k| :=
        Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, ∑ _k : Fin n, (‖u‖ * ‖v‖ * L) := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (norm_le_pi_norm u j) (norm_le_pi_norm v k)
          (abs_nonneg _) (norm_nonneg _)) (hbound i j k) (abs_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (n : ℝ) ^ 2 * L * ‖u‖ * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Convergence conclusion of Kogan's iterative process on `koganRegion a B η x₀`: existence of a
root `xStar ∈ koganRegion a B η x₀`, convergence `koganIter P x₀ U₀ m → xStar`, and the
doubly-exponential error estimate `\eqref{inTheorem}` for all `m ≥ 1`. -/
def KoganConvergesOn {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : X → Y) (x₀ : X) (U₀ : Y →L[ℝ] X) (a B η h : ℝ) : Prop :=
  ∃ xStar ∈ koganRegion a B η x₀,
    P xStar = 0 ∧
    Filter.Tendsto (koganIter P x₀ U₀) Filter.atTop (nhds xStar) ∧
    (∀ m : ℕ, 1 ≤ m → ‖koganIter P x₀ U₀ m - xStar‖ ≤
      (h * (1 + h) / 2) * ((koganS h) ^ (m - 1) / (1 - koganS h)) *
        (koganN1 h * h) ^ (2 ^ m - 2) * B * η)

/-- **Theorem 2 of Kogan, Sapir, Sapir, Sapir, and Sapir**:
Convergence and doubly-exponential error estimate for Kogan's iterative process on `(Fin n → ℝ)`
equipped with the sup norm `‖X‖ = max_i |x_i|`. -/
theorem koganTheorem2 {P : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    {a B η L K h : ℝ}
    (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hdet : (piJacobian P x₀).det ≠ 0)
    (hη : ∀ i : Fin n, |P x₀ i| ≤ η)
    (hη0 : 0 ≤ η)
    (hB : (1 / |(piJacobian P x₀).det|) *
      ∑ i : Fin n, ∑ k : Fin n, |matrixCofactor (piJacobian P x₀) i k| ≤ B)
    (hP : ∀ x ∈ koganRegion a B η x₀, DifferentiableAt ℝ P x)
    (hP' : ∀ x ∈ koganRegion a B η x₀, DifferentiableAt ℝ (fderiv ℝ P) x)
    (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ koganRegion a B η x₀, ∀ i j k : Fin n, |piSecondPartial P x i j k| ≤ L)
    (hK : (n : ℝ) ^ 2 * L ≤ K)
    (hh_def : h = B ^ 2 * η * K) (hha : h ≤ a) :
    KoganConvergesOn P x₀ (piMulVecCLM (matrixAdjugateInv (piJacobian P x₀))) a B η h := by
  have hU₀_right :
      (fderiv ℝ P x₀).comp (piMulVecCLM (matrixAdjugateInv (piJacobian P x₀))) =
        ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    rw [fderiv_pi_eq_piMulVecCLM, piMulVecCLM_comp,
      matrix_mul_matrixAdjugateInv hdet, piMulVecCLM_one]
  have hB_norm : ‖piMulVecCLM (matrixAdjugateInv (piJacobian P x₀))‖ ≤ B :=
    (opNorm_piAdjugateInv_le _).trans hB
  have hη_norm : ‖P x₀‖ ≤ η := (pi_norm_le_iff_of_nonneg hη0).mpr hη
  have hP'' : ∀ x ∈ koganRegion a B η x₀, ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ K :=
    fun x hx ↦ (opNorm_piFderiv2_le hL0 (hL x hx)).trans hK
  exact koganTheorem1_self ha hU₀_right hB_norm hη_norm hP hP' hP'' hh_def hha

end SupNormSystems

/-! ### 3. Euclidean-Norm (`ℓ^2`) Nonlinear Systems and Theorem 3 -/

section EuclideanNormSystems

variable {n : ℕ}

/-- Jacobian matrix `J(x)_{i,j} = ∂P_i/∂x_j (x)` for `P : EuclideanSpace ℝ (Fin n) → ...`. -/
noncomputable def euclideanJacobian
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ P x (EuclideanSpace.single j 1) i

theorem euclideanJacobian_apply
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    euclideanJacobian P x i j = fderiv ℝ P x (EuclideanSpace.single j 1) i := rfl

/-- Second partial derivative `∂²P_i / (∂x_j ∂x_k) (x)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclideanSecondPartial
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ P) x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) i

theorem euclideanSecondPartial_apply
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    euclideanSecondPartial P x i j k =
      fderiv ℝ (fderiv ℝ P) x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) i := rfl

/-- Expansion of `fderiv ℝ P x` as `Matrix.toEuclideanCLM (euclideanJacobian P x)`. -/
theorem fderiv_euclidean_eq_toEuclideanCLM
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ P x = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (euclideanJacobian P x) := by
  ext u i
  have hu : ∑ j : Fin n, u j • EuclideanSpace.single j (1 : ℝ) = u := by
    simpa [EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u
  conv_lhs => rw [← hu]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.toEuclideanCLM_apply_apply, euclideanJacobian_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Frobenius upper bound on the Euclidean operator norm of a real matrix. -/
theorem opNorm_toEuclideanCLM_le_frobenius (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M‖ ≤
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hrow : ∀ i : Fin n,
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M x i‖ ^ 2 ≤
        (∑ j : Fin n, (M i j) ^ 2) * ∑ j : Fin n, ‖x j‖ ^ 2 := by
    intro i
    rw [Matrix.toEuclideanCLM_apply_apply, Real.norm_eq_abs, sq_abs]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ x j)
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M x‖ ^ 2 ≤
      (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2) * ‖x‖ ^ 2 := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ i : Fin n, ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M x i‖ ^ 2
        ≤ ∑ i : Fin n, (∑ j : Fin n, (M i j) ^ 2) * ∑ j : Fin n, ‖x j‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2) * ∑ j : Fin n, ‖x j‖ ^ 2 := by
          rw [← Finset.sum_mul]
  have hsq_sqrt : (Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq_rhs :
      (Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2) * ‖x‖) ^ 2 =
        (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2) * ‖x‖ ^ 2 := by
    rw [mul_pow, hsq_sqrt]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M x),
    mul_nonneg (Real.sqrt_nonneg (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2)) (norm_nonneg x)]

/-- Sharp cofactor Frobenius bound (`\eqref{202}` corrected):
`‖U₀‖₂ ≤ (1 / |Δ|) √(∑_{i,k} A_{i,k}^2)`. -/
theorem opNorm_euclideanAdjugateInv_le (J : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixAdjugateInv J)‖ ≤
      (1 / |J.det|) * Real.sqrt (∑ i : Fin n, ∑ k : Fin n, (matrixCofactor J i k) ^ 2) := by
  have hsum_eq : ∑ k : Fin n, ∑ i : Fin n, (matrixAdjugateInv J k i) ^ 2 =
      (1 / |J.det|) ^ 2 * ∑ i : Fin n, ∑ k : Fin n, (matrixCofactor J i k) ^ 2 := by
    rw [Finset.sum_comm]
    have hterm : ∑ i : Fin n, ∑ k : Fin n, (matrixAdjugateInv J k i) ^ 2 =
        ∑ i : Fin n, (∑ k : Fin n, (matrixCofactor J i k) ^ 2) / |J.det| ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [matrixAdjugateInv_apply, div_pow, sq_abs]
    rw [hterm, ← Finset.sum_div, one_div, inv_pow, div_eq_inv_mul]
  calc ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixAdjugateInv J)‖
      ≤ Real.sqrt (∑ k : Fin n, ∑ i : Fin n, (matrixAdjugateInv J k i) ^ 2) :=
        opNorm_toEuclideanCLM_le_frobenius _
    _ = Real.sqrt ((1 / |J.det|) ^ 2 *
          ∑ i : Fin n, ∑ k : Fin n, (matrixCofactor J i k) ^ 2) := by rw [hsum_eq]
    _ = (1 / |J.det|) *
          Real.sqrt (∑ i : Fin n, ∑ k : Fin n, (matrixCofactor J i k) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Eigenvalue bound (`\eqref{gamma0lambda}`): if every eigenvalue of the symmetric positive
semidefinite matrix `M * Mᵀ` is bounded by `lam ≥ 0`, then `‖Matrix.toEuclideanCLM M‖ ≤ √lam`. -/
theorem opNorm_toEuclideanCLM_le_sqrt_eigenvalue {M : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hlam0 : 0 ≤ lam)
    (heig : ∀ k : Fin n, (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues k ≤ lam) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M‖ ≤ Real.sqrt lam := by
  let hH := Matrix.isHermitian_mul_conjTranspose_self M
  let b := hH.eigenvectorBasis
  have hadj :
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M‖ =
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Mᴴ‖ := by
    rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM,
      Matrix.l2_opNorm_conjTranspose]
  rw [hadj]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y ↦ ?_
  have hy_sq : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Mᴴ y‖ ^ 2 ≤ lam * ‖y‖ ^ 2 := by
    let c : Fin n → ℝ := fun j ↦ (b.repr y) j
    have hy_exp : ∑ j : Fin n, c j • b j = y := b.sum_repr y
    have hnorm_y : ‖y‖ ^ 2 = ∑ j : Fin n, (c j) ^ 2 := by
      have hparseval := b.repr.norm_map y
      rw [PiLp.norm_eq_of_L2] at hparseval
      have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hparseval
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
      simpa only [c, Real.norm_eq_abs, sq_abs] using hsq.symm
    have hinner : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Mᴴ y‖ ^ 2 =
        ⟪y, (M * Mᴴ).toEuclideanLin y⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, Matrix.toEuclideanCLM_apply]
      have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin Mᴴ (1 : Matrix (Fin n) (Fin n) ℝ) y
      simpa [Matrix.conjTranspose_conjTranspose] using h1
    have hquad : ⟪y, (M * Mᴴ).toEuclideanLin y⟫_ℝ =
        ∑ j : Fin n, hH.eigenvalues j * (c j) ^ 2 := by
      conv_lhs => rw [← hy_exp]
      simpa [c, b, Real.norm_eq_abs, sq_abs] using
        hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
    rw [hinner, hquad, hnorm_y, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (heig j) (sq_nonneg _)
  have hsq_le :
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Mᴴ y‖ ^ 2 ≤ (Real.sqrt lam * ‖y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlam0]
    exact hy_sq
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Mᴴ y),
    mul_nonneg (Real.sqrt_nonneg lam) (norm_nonneg y)]

/-- Kantorovich second-derivative bound `‖P''(x)‖₂ ≤ n * √n * L` (`\eqref{203}`). -/
theorem opNorm_euclideanFderiv2_le
    {P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL0 : 0 ≤ L) (hbound : ∀ i j k : Fin n, |euclideanSecondPartial P x i j k| ≤ L) :
    ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ (n : ℝ) * Real.sqrt n * L := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v ↦ ?_
  have hu : ∑ j : Fin n, u j • EuclideanSpace.single j (1 : ℝ) = u := by
    simpa [EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u
  have hv : ∑ k : Fin n, v k • EuclideanSpace.single k (1 : ℝ) = v := by
    simpa [EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  have hcoord : ∀ i : Fin n,
      |fderiv ℝ (fderiv ℝ P) x u v i| ≤ L * (n : ℝ) * ‖u‖ * ‖v‖ := by
    intro i
    have hexp : fderiv ℝ (fderiv ℝ P) x u v i =
        ∑ j : Fin n, ∑ k : Fin n, u j * v k * euclideanSecondPartial P x i j k := by
      conv_lhs => rw [← hu]
      simp only [map_sum, map_smul, sum_apply, smul_apply,
        WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [← hv]
      simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, euclideanSecondPartial_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hsum_u : ∑ j : Fin n, |u j| ≤ Real.sqrt n * ‖u‖ := by
      have hcs :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) (fun j ↦ |u j|)
      simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at hcs
      have hnorm_u : ∑ j : Fin n, (u j) ^ 2 = ‖u‖ ^ 2 := by
        rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm_u] at hcs
      rw [← Real.sq_sqrt (Nat.cast_nonneg n), ← mul_pow] at hcs
      nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (u j),
        mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg u)]
    have hsum_v : ∑ k : Fin n, |v k| ≤ Real.sqrt n * ‖v‖ := by
      have hcs :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) (fun k ↦ |v k|)
      simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at hcs
      have hnorm_v : ∑ k : Fin n, (v k) ^ 2 = ‖v‖ ^ 2 := by
        rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm_v] at hcs
      rw [← Real.sq_sqrt (Nat.cast_nonneg n), ← mul_pow] at hcs
      nlinarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ abs_nonneg (v k),
        mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg v)]
    rw [hexp]
    calc |∑ j : Fin n, ∑ k : Fin n, u j * v k * euclideanSecondPartial P x i j k|
        ≤ ∑ j : Fin n, |∑ k : Fin n, u j * v k * euclideanSecondPartial P x i j k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, ∑ k : Fin n, |u j * v k * euclideanSecondPartial P x i j k| :=
          Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, ∑ k : Fin n, L * (|u j| * |v k|) := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_mul]
          calc |u j| * |v k| * |euclideanSecondPartial P x i j k|
              ≤ |u j| * |v k| * L :=
                mul_le_mul_of_nonneg_left (hbound i j k) (by positivity)
            _ = L * (|u j| * |v k|) := by ring
      _ = L * ((∑ j : Fin n, |u j|) * (∑ k : Fin n, |v k|)) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ L * ((Real.sqrt n * ‖u‖) * (Real.sqrt n * ‖v‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsum_u hsum_v (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
            hL0
      _ = L * (Real.sqrt n) ^ 2 * ‖u‖ * ‖v‖ := by ring
      _ = L * (n : ℝ) * ‖u‖ * ‖v‖ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [PiLp.norm_eq_of_L2]
  have hsq : ∑ i : Fin n, ‖fderiv ℝ (fderiv ℝ P) x u v i‖ ^ 2 ≤
      ((n : ℝ) * Real.sqrt n * L * ‖u‖ * ‖v‖) ^ 2 := by
    calc ∑ i : Fin n, ‖fderiv ℝ (fderiv ℝ P) x u v i‖ ^ 2
        ≤ ∑ _i : Fin n, (L * (n : ℝ) * ‖u‖ * ‖v‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (n : ℝ) * (L * (n : ℝ) * ‖u‖ * ‖v‖) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ((n : ℝ) * Real.sqrt n * L * ‖u‖ * ‖v‖) ^ 2 := by
          simp only [mul_pow]
          rw [Real.sq_sqrt (Nat.cast_nonneg n)]
          ring
  calc Real.sqrt (∑ i : Fin n, ‖fderiv ℝ (fderiv ℝ P) x u v i‖ ^ 2)
      ≤ Real.sqrt (((n : ℝ) * Real.sqrt n * L * ‖u‖ * ‖v‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (n : ℝ) * Real.sqrt n * L * ‖u‖ * ‖v‖ := Real.sqrt_sq (by positivity)

private lemma koganTheorem3_of_opNorm
    {P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {a B η L K h : ℝ}
    (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hdet : (euclideanJacobian P x₀).det ≠ 0)
    (hη : Real.sqrt (∑ i : Fin n, (P x₀ i) ^ 2) ≤ η)
    (hB_norm :
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (matrixAdjugateInv (euclideanJacobian P x₀))‖ ≤ B)
    (hP : ∀ x ∈ koganRegion a B η x₀, DifferentiableAt ℝ P x)
    (hP' : ∀ x ∈ koganRegion a B η x₀, DifferentiableAt ℝ (fderiv ℝ P) x)
    (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ koganRegion a B η x₀, ∀ i j k : Fin n, |euclideanSecondPartial P x i j k| ≤ L)
    (hK : (n : ℝ) * Real.sqrt n * L ≤ K)
    (hh_def : h = B ^ 2 * η * K) (hha : h ≤ a) :
    KoganConvergesOn P x₀
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixAdjugateInv (euclideanJacobian P x₀)))
      a B η h := by
  have hU₀_right :
      (fderiv ℝ P x₀).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (matrixAdjugateInv (euclideanJacobian P x₀))) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [fderiv_euclidean_eq_toEuclideanCLM]
    change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (euclideanJacobian P x₀) *
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (matrixAdjugateInv (euclideanJacobian P x₀))) = 1
    rw [← map_mul, matrix_mul_matrixAdjugateInv hdet, map_one]
  have hη_norm : ‖P x₀‖ ≤ η := by
    rw [PiLp.norm_eq_of_L2]
    simpa only [Real.norm_eq_abs, sq_abs] using hη
  have hP'' : ∀ x ∈ koganRegion a B η x₀, ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ K :=
    fun x hx ↦ (opNorm_euclideanFderiv2_le hL0 (hL x hx)).trans hK
  exact koganTheorem1_self ha hU₀_right hB_norm hη_norm hP hP' hP'' hh_def hha

/-- **Theorem 3 of Kogan, Sapir, Sapir, Sapir, and Sapir** (eigenvalue form):
Convergence and doubly-exponential error estimate for Kogan's iterative process on
`EuclideanSpace ℝ (Fin n)` with norm `‖X‖₂ = √(∑_i x_i^2)`, using `‖U₀‖₂ ≤ √λ ≤ B` where `λ`
bounds the eigenvalues of `U₀ * U₀ᵀ`. -/
theorem koganTheorem3 {P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {a B η lam L K h : ℝ}
    (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hdet : (euclideanJacobian P x₀).det ≠ 0)
    (hη : Real.sqrt (∑ i : Fin n, (P x₀ i) ^ 2) ≤ η)
    (hlam0 : 0 ≤ lam)
    (heig : ∀ k : Fin n,
      (Matrix.isHermitian_mul_conjTranspose_self
        (matrixAdjugateInv (euclideanJacobian P x₀))).eigenvalues k ≤ lam)
    (hB : Real.sqrt lam ≤ B)
    (hP : ∀ x ∈ koganRegion a B η x₀, DifferentiableAt ℝ P x)
    (hP' : ∀ x ∈ koganRegion a B η x₀, DifferentiableAt ℝ (fderiv ℝ P) x)
    (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ koganRegion a B η x₀, ∀ i j k : Fin n, |euclideanSecondPartial P x i j k| ≤ L)
    (hK : (n : ℝ) * Real.sqrt n * L ≤ K)
    (hh_def : h = B ^ 2 * η * K) (hha : h ≤ a) :
    KoganConvergesOn P x₀
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixAdjugateInv (euclideanJacobian P x₀)))
      a B η h :=
  koganTheorem3_of_opNorm ha hdet hη
    ((opNorm_toEuclideanCLM_le_sqrt_eigenvalue hlam0 heig).trans hB)
    hP hP' hL0 hL hK hh_def hha

/-- **Theorem 3 (`\label{theorem3}`, cofactor footnote variant)**:
Convergence of Kogan's iterative process on `EuclideanSpace ℝ (Fin n)` using the corrected
Frobenius cofactor bound `(1 / |Δ|) √(∑_{i,k} A_{i,k}^2) ≤ B`. -/
theorem koganTheorem3_of_cofactor {P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {a B η L K h : ℝ}
    (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hdet : (euclideanJacobian P x₀).det ≠ 0)
    (hη : Real.sqrt (∑ i : Fin n, (P x₀ i) ^ 2) ≤ η)
    (hB : (1 / |(euclideanJacobian P x₀).det|) *
      Real.sqrt (∑ i : Fin n, ∑ k : Fin n,
        (matrixCofactor (euclideanJacobian P x₀) i k) ^ 2) ≤ B)
    (hP : ∀ x ∈ koganRegion a B η x₀, DifferentiableAt ℝ P x)
    (hP' : ∀ x ∈ koganRegion a B η x₀, DifferentiableAt ℝ (fderiv ℝ P) x)
    (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ koganRegion a B η x₀, ∀ i j k : Fin n, |euclideanSecondPartial P x i j k| ≤ L)
    (hK : (n : ℝ) * Real.sqrt n * L ≤ K)
    (hh_def : h = B ^ 2 * η * K) (hha : h ≤ a) :
    KoganConvergesOn P x₀
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (matrixAdjugateInv (euclideanJacobian P x₀)))
      a B η h :=
  koganTheorem3_of_opNorm ha hdet hη
    ((opNorm_euclideanAdjugateInv_le (euclideanJacobian P x₀)).trans hB)
    hP hP' hL0 hL hK hh_def hha

end EuclideanNormSystems

end Papers.arxiv_2105_05740
