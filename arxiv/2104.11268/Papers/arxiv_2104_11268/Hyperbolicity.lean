module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dihan Dai, Yekaterina Epshteyn, Akil
   Narayan, "Hyperbolicity-Preserving and Well-Balanced Stochastic Galerkin Method for
   Two-Dimensional Shallow Water Equations", arXiv:2104.11268, https://arxiv.org/abs/2104.11268,
   DOI: https://doi.org/10.1016/j.jcp.2021.110901. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11268.BetaChaos
public import Papers.arxiv_2104_11268.SGShallowWater
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Hyperbolicity of the Stochastic Galerkin 2D Shallow Water System

Formalizes the hyperbolicity analysis of the stochastic Galerkin (SG) 2D shallow water system
(`Dai_Epshteyn_Narayan_2D.tex`, Section 3 `\label{sec:hyperbolicity}`):

1. **Matrix notations and positive-definite square root** (`\eqref{eq:matrixnotations}`):
   `hypMatA`–`hypMatE` with symmetry, invertibility, `hypMatE * hypMatE = g • pceMulMatrix ρ φ h`,
   positive definiteness, and block-matrix reformulations of `sgFluxXJac` and `sgFluxYJac`.
2. **Symmetrizer and similarity reduction** (`\eqref{eq:dfdu-similar}`, `\eqref{eq:submatrices}`):
   `hypSymmetrizer`, `hypSymmetrizerInv`, `hypSymmSubmatrix`, `hypSymmJ`, the exact inverse
   relation `hypSymmetrizerInv * hypSymmetrizer = 1` without commutativity assumptions, symmetry
   of `hypSymmJ`, the block gap `J₀₀ - J₂₂ = 4 E`, and similarity conjugation of directional
   and coordinate flux Jacobians.
3. **Hyperbolicity and strict spectral gaps**:
   real diagonalizability and strict separation `minRealEigenvalue < maxRealEigenvalue` whenever
   `0 < g` and `pceMulMatrix ρ φ (stateHeight U)` is positive definite, plus automatic spectral
   decoupling of the $2K \times 2K$ and $K \times K$ Jacobian subblocks.
4. **Deterministic $K = 1$ reduction**:
   reduction of `hypMatE`, `hypSymmJ`, and `hypSymmetrizer` to the classical deterministic
   shallow-water eigenvalues and right eigenvectors when `K = 1`.
5. **Quadrature positivity hyperbolicity and Beta–Jacobi certificates**
   (`\label{thm:h-positivity}`, `\eqref{eq:P3-exactness}`, `\eqref{eq:h-positivity}`):
   hyperbolicity and spectral gaps from nodal height positivity on any $P_\Lambda^3$-exact
   positive quadrature rule, first-moment positivity, univariate and tensor Gauss–Jacobi
   hyperbolicity theorems, a $K = 2$ Legendre witness, and a non-commuting $K = 3$ witness.

## Source correspondence

- `\label{eq:matrixnotations}`: `hypMatA`–`hypMatE`, `hypMatE_mul_self`, `posDef_hypMatE`.
- `\label{eq:dfdu-similar}`, `\label{eq:submatrices}`: `hypSymmetrizer`, `hypSymmetrizerInv`,
  `hypSymmSubmatrix`, `hypSymmJ`, `hypSymmetrizer_conj_directional_jac`.
- `\label{thm:hyperbolicity}`: `isRealDiagonalizable_directional_jac`,
  `minRealEigenvalue_lt_maxRealEigenvalue_directional_jac`, and coordinate specializations.
- `\label{thm:h-positivity}` & Corollary: `isRealDiagonalizable_directional_jac_of_polyQuadrature`,
  `zero_idx_height_pos_of_polyQuadrature`, `*_of_gaussJacobi`, `*_of_tensorGaussJacobi`,
  `isRealDiagonalizable_directional_jac_tensor_four_five`,
  `directional_jac_legendre_two_witness`, `directional_jac_noncomm_three_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix MeasureTheory
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2104_11268

noncomputable section MatrixNotations

/-- Matrix notation $A \coloneqq g \mathcal{P}(\widehat{q^x})$ `\eqref{eq:matrixnotations}`. -/
def hypMatA {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  g • pceMulMatrix ρ φ (stateQx U)

/-- Unfolded definition of `hypMatA`. -/
theorem hypMatA_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : hypMatA ρ φ g U = g • pceMulMatrix ρ φ (stateQx U) := rfl

/-- Symmetry of `hypMatA`. -/
theorem isSymm_hypMatA {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) : (hypMatA ρ φ g U).IsSymm := by
  rw [hypMatA_def]; exact (isSymm_pceMulMatrix ρ φ (stateQx U)).smul g

/-- Matrix notation $B \coloneqq \mathcal{P}(\widehat{u})$ `\eqref{eq:matrixnotations}`. -/
def hypMatB {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (U : Fin 3 × Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ := pceMulMatrix ρ φ (sgVelX ρ φ U)

/-- Unfolded definition of `hypMatB`. -/
theorem hypMatB_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (U : Fin 3 × Fin K → ℝ) : hypMatB ρ φ U = pceMulMatrix ρ φ (sgVelX ρ φ U) := rfl

/-- Symmetry of `hypMatB`. -/
theorem isSymm_hypMatB {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (U : Fin 3 × Fin K → ℝ) : (hypMatB ρ φ U).IsSymm := by
  rw [hypMatB_def]; exact isSymm_pceMulMatrix ρ φ (sgVelX ρ φ U)

/-- Matrix notation $C \coloneqq g \mathcal{P}(\widehat{q^y})$ `\eqref{eq:matrixnotations}`. -/
def hypMatC {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  g • pceMulMatrix ρ φ (stateQy U)

/-- Unfolded definition of `hypMatC`. -/
theorem hypMatC_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : hypMatC ρ φ g U = g • pceMulMatrix ρ φ (stateQy U) := rfl

/-- Symmetry of `hypMatC`. -/
theorem isSymm_hypMatC {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) : (hypMatC ρ φ g U).IsSymm := by
  rw [hypMatC_def]; exact (isSymm_pceMulMatrix ρ φ (stateQy U)).smul g

/-- Matrix notation $D \coloneqq \mathcal{P}(\widehat{v})$ `\eqref{eq:matrixnotations}`. -/
def hypMatD {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (U : Fin 3 × Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ := pceMulMatrix ρ φ (sgVelY ρ φ U)

/-- Unfolded definition of `hypMatD`. -/
theorem hypMatD_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (U : Fin 3 × Fin K → ℝ) : hypMatD ρ φ U = pceMulMatrix ρ φ (sgVelY ρ φ U) := rfl

/-- Symmetry of `hypMatD`. -/
theorem isSymm_hypMatD {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (U : Fin 3 × Fin K → ℝ) : (hypMatD ρ φ U).IsSymm := by
  rw [hypMatD_def]; exact isSymm_pceMulMatrix ρ φ (sgVelY ρ φ U)

/-- Matrix notation $E \coloneqq \sqrt{g \mathcal{P}(\widehat{h})}$ `\eqref{eq:matrixnotations}`. -/
def hypMatE {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  CFC.sqrt (g • pceMulMatrix ρ φ (stateHeight U))

/-- Unfolded definition of `hypMatE`. -/
theorem hypMatE_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ)
    (g : ℝ) (U : Fin 3 × Fin K → ℝ) :
    hypMatE ρ φ g U = CFC.sqrt (g • pceMulMatrix ρ φ (stateHeight U)) := rfl

/-- Unconditional symmetry of `hypMatE`. -/
theorem isSymm_hypMatE {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) : (hypMatE ρ φ g U).IsSymm := by
  rw [hypMatE_def, Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).isHermitian.eq

/-- Invertibility of $\mathcal{P}(\widehat{h})$ when it is positive definite. -/
theorem isUnit_pceMulMatrix_height_det {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} {U : Fin 3 × Fin K → ℝ}
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    IsUnit (pceMulMatrix ρ φ (stateHeight U)).det := isUnit_iff_ne_zero.mpr hPh.det_pos.ne'

/-- Defining square-root relation $E^2 = g \mathcal{P}(\widehat{h})$. -/
theorem hypMatE_mul_self {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    hypMatE ρ φ g U * hypMatE ρ φ g U = g • pceMulMatrix ρ φ (stateHeight U) := by
  rw [hypMatE_def]; exact CFC.sqrt_mul_sqrt_self _ (hPh.smul hg).posSemidef.nonneg

/-- Invertibility of $E = \sqrt{g \mathcal{P}(\widehat{h})}$. -/
theorem isUnit_hypMatE_det {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) : IsUnit (hypMatE ρ φ g U).det := by
  rw [hypMatE_def, ← Matrix.isUnit_iff_isUnit_det]
  exact (hPh.smul hg).isStrictlyPositive.isUnit_cfcSqrt _

/-- Positive definiteness of $E = \sqrt{g \mathcal{P}(\widehat{h})}$. -/
theorem posDef_hypMatE {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) : (hypMatE ρ φ g U).PosDef := by
  have hpsd : (hypMatE ρ φ g U).PosSemidef := by
    rw [hypMatE_def]; exact Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)
  exact hpsd.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_hypMatE_det hg hPh))

/-- Inverse height matrix identity $\mathcal{P}(\widehat{h})^{-1} = g E^{-2}$. -/
theorem pceMulMatrix_height_inv_eq {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    (pceMulMatrix ρ φ (stateHeight U))⁻¹ = g • ((hypMatE ρ φ g U)⁻¹ * (hypMatE ρ φ g U)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  have hE := isUnit_hypMatE_det hg hPh
  rw [Matrix.mul_smul, ← Matrix.smul_mul, ← hypMatE_mul_self hg hPh,
    Matrix.mul_assoc (hypMatE ρ φ g U),
    ← Matrix.mul_assoc (hypMatE ρ φ g U) (hypMatE ρ φ g U)⁻¹,
    Matrix.mul_nonsing_inv _ hE, Matrix.one_mul, Matrix.mul_nonsing_inv _ hE]

/-- Reformulation of `sgFluxXJac` in terms of `hypMatA`, `hypMatB`, `hypMatD`, and `hypMatE`. -/
theorem sgFluxXJac_eq_block3_hypMat {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    sgFluxXJac ρ φ g U =
      let A := hypMatA ρ φ g U; let B := hypMatB ρ φ U
      let D := hypMatD ρ φ U; let E := hypMatE ρ φ g U
      block3 fun a b ↦ match a, b with
        | 0, 1 => 1 | 1, 0 => E * E - A * E⁻¹ * E⁻¹ * B | 1, 1 => A * E⁻¹ * E⁻¹ + B
        | 2, 0 => -(A * E⁻¹ * E⁻¹ * D) | 2, 1 => D | 2, 2 => A * E⁻¹ * E⁻¹ | _, _ => 0 := by
  have hPqx : pceMulMatrix ρ φ (stateQx U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹ =
      hypMatA ρ φ g U * (hypMatE ρ φ g U)⁻¹ * (hypMatE ρ φ g U)⁻¹ := by
    rw [pceMulMatrix_height_inv_eq hg hPh, Matrix.mul_smul, ← Matrix.smul_mul, ← hypMatA_def,
      Matrix.mul_assoc]
  rw [sgFluxXJac_def]; dsimp only
  rw [← hypMatE_mul_self hg hPh, hPqx, ← hypMatB_def, ← hypMatD_def]; rfl

/-- Reformulation of `sgFluxYJac` in terms of `hypMatB`, `hypMatC`, `hypMatD`, and `hypMatE`. -/
theorem sgFluxYJac_eq_block3_hypMat {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    sgFluxYJac ρ φ g U =
      let B := hypMatB ρ φ U; let C := hypMatC ρ φ g U
      let D := hypMatD ρ φ U; let E := hypMatE ρ φ g U
      block3 fun a b ↦ match a, b with
        | 0, 2 => 1 | 1, 0 => -(C * E⁻¹ * E⁻¹ * B) | 1, 1 => C * E⁻¹ * E⁻¹
        | 1, 2 => B | 2, 0 => E * E - C * E⁻¹ * E⁻¹ * D | 2, 2 => C * E⁻¹ * E⁻¹ + D
        | _, _ => 0 := by
  have hPqy : pceMulMatrix ρ φ (stateQy U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹ =
      hypMatC ρ φ g U * (hypMatE ρ φ g U)⁻¹ * (hypMatE ρ φ g U)⁻¹ := by
    rw [pceMulMatrix_height_inv_eq hg hPh, Matrix.mul_smul, ← Matrix.smul_mul, ← hypMatC_def,
      Matrix.mul_assoc]
  rw [sgFluxYJac_def]; dsimp only
  rw [← hypMatE_mul_self hg hPh, hPqy, ← hypMatB_def, ← hypMatD_def]; rfl

end MatrixNotations

noncomputable section SymmetrizerAndSimilarity

/-- Symmetrizing similarity matrix $P$ (`Dai_Epshteyn_Narayan_2D.tex`, Section 3). -/
def hypSymmetrizer {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) (nx ny : ℝ) :
    Matrix (Fin 3 × Fin K) (Fin 3 × Fin K) ℝ :=
  let B := hypMatB ρ φ U; let D := hypMatD ρ φ U; let E := hypMatE ρ φ g U
  block3 fun a b ↦ match a, b with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1
    | 1, 0 => B + nx • E | 1, 1 => -(ny • E) | 1, 2 => B - nx • E
    | 2, 0 => D + ny • E | 2, 1 => nx • E | 2, 2 => D - ny • E

/-- Unfolded definition of `hypSymmetrizer`. -/
theorem hypSymmetrizer_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) (nx ny : ℝ) :
    hypSymmetrizer ρ φ g U nx ny =
      let B := hypMatB ρ φ U; let D := hypMatD ρ φ U; let E := hypMatE ρ φ g U
      block3 fun a b ↦ match a, b with
        | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1
        | 1, 0 => B + nx • E | 1, 1 => -(ny • E) | 1, 2 => B - nx • E
        | 2, 0 => D + ny • E | 2, 1 => nx • E | 2, 2 => D - ny • E := rfl

/-- Explicit inverse $P^{-1}$ of `hypSymmetrizer` (`Dai_Epshteyn_Narayan_2D.tex`, Section 3). -/
def hypSymmetrizerInv {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) (nx ny : ℝ) :
    Matrix (Fin 3 × Fin K) (Fin 3 × Fin K) ℝ :=
  let B := hypMatB ρ φ U; let D := hypMatD ρ φ U; let E := hypMatE ρ φ g U
  (1 / 2 : ℝ) • block3 fun a b ↦ E⁻¹ * match a, b with
    | 0, 0 => E - nx • B - ny • D | 0, 1 => nx • 1 | 0, 2 => ny • 1
    | 1, 0 => (2 : ℝ) • (ny • B - nx • D) | 1, 1 => (-2 * ny) • 1 | 1, 2 => (2 * nx) • 1
    | 2, 0 => E + nx • B + ny • D | 2, 1 => (-nx) • 1 | 2, 2 => (-ny) • 1

/-- Unfolded definition of `hypSymmetrizerInv`. -/
theorem hypSymmetrizerInv_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) (nx ny : ℝ) :
    hypSymmetrizerInv ρ φ g U nx ny =
      let B := hypMatB ρ φ U; let D := hypMatD ρ φ U; let E := hypMatE ρ φ g U
      (1 / 2 : ℝ) • block3 fun a b ↦ E⁻¹ * match a, b with
        | 0, 0 => E - nx • B - ny • D | 0, 1 => nx • 1 | 0, 2 => ny • 1
        | 1, 0 => (2 : ℝ) • (ny • B - nx • D) | 1, 1 => (-2 * ny) • 1 | 1, 2 => (2 * nx) • 1
        | 2, 0 => E + nx • B + ny • D | 2, 1 => (-nx) • 1 | 2, 2 => (-ny) • 1 := rfl

/-- $K \times K$ block table of the symmetrized similarity matrix `\eqref{eq:submatrices}`. -/
def hypSymmSubmatrix {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) (nx ny : ℝ) :
    Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ :=
  let A := hypMatA ρ φ g U; let B := hypMatB ρ φ U; let C := hypMatC ρ φ g U
  let D := hypMatD ρ φ U; let E := hypMatE ρ φ g U
  fun a b ↦ match a, b with
    | 0, 0 => (2 : ℝ) • E + nx • (B + E⁻¹ * A * E⁻¹) + ny • (D + E⁻¹ * C * E⁻¹)
    | 0, 2 => nx • (B - E⁻¹ * A * E⁻¹) + ny • (D - E⁻¹ * C * E⁻¹)
    | 1, 1 => (2 * nx) • (E⁻¹ * A * E⁻¹) + (2 * ny) • (E⁻¹ * C * E⁻¹)
    | 2, 0 => nx • (B - E⁻¹ * A * E⁻¹) + ny • (D - E⁻¹ * C * E⁻¹)
    | 2, 2 => -((2 : ℝ) • E) + nx • (B + E⁻¹ * A * E⁻¹) + ny • (D + E⁻¹ * C * E⁻¹)
    | _, _ => 0

/-- Unfolded definition of `hypSymmSubmatrix`. -/
theorem hypSymmSubmatrix_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) (nx ny : ℝ) :
    hypSymmSubmatrix ρ φ g U nx ny =
      let A := hypMatA ρ φ g U; let B := hypMatB ρ φ U; let C := hypMatC ρ φ g U
      let D := hypMatD ρ φ U; let E := hypMatE ρ φ g U
      fun a b ↦ match a, b with
        | 0, 0 => (2 : ℝ) • E + nx • (B + E⁻¹ * A * E⁻¹) + ny • (D + E⁻¹ * C * E⁻¹)
        | 0, 2 => nx • (B - E⁻¹ * A * E⁻¹) + ny • (D - E⁻¹ * C * E⁻¹)
        | 1, 1 => (2 * nx) • (E⁻¹ * A * E⁻¹) + (2 * ny) • (E⁻¹ * C * E⁻¹)
        | 2, 0 => nx • (B - E⁻¹ * A * E⁻¹) + ny • (D - E⁻¹ * C * E⁻¹)
        | 2, 2 => -((2 : ℝ) • E) + nx • (B + E⁻¹ * A * E⁻¹) + ny • (D + E⁻¹ * C * E⁻¹)
        | _, _ => 0 := rfl

/-- Symmetrized directional Jacobian $J = \frac{1}{2} \mathrm{block3}(J_{ab})$
`\eqref{eq:dfdu-similar}`. -/
def hypSymmJ {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) (nx ny : ℝ) :
    Matrix (Fin 3 × Fin K) (Fin 3 × Fin K) ℝ :=
  (1 / 2 : ℝ) • block3 (hypSymmSubmatrix ρ φ g U nx ny)

/-- Unfolded definition of `hypSymmJ`. -/
theorem hypSymmJ_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) (nx ny : ℝ) :
    hypSymmJ ρ φ g U nx ny = (1 / 2 : ℝ) • block3 (hypSymmSubmatrix ρ φ g U nx ny) := rfl

section BlockAlgebra

private def rawSymm {K : ℕ} (B D E : Matrix (Fin K) (Fin K) ℝ) (nx ny : ℝ) :
    Matrix (Fin 3 × Fin K) (Fin 3 × Fin K) ℝ :=
  block3 fun a b ↦ match a, b with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1
    | 1, 0 => B + nx • E | 1, 1 => -(ny • E) | 1, 2 => B - nx • E
    | 2, 0 => D + ny • E | 2, 1 => nx • E | 2, 2 => D - ny • E

private def rawSymmQ {K : ℕ} (B D E : Matrix (Fin K) (Fin K) ℝ) (nx ny : ℝ) :
    Matrix (Fin 3 × Fin K) (Fin 3 × Fin K) ℝ :=
  block3 fun a b ↦ E⁻¹ * match a, b with
    | 0, 0 => E - nx • B - ny • D | 0, 1 => nx • 1 | 0, 2 => ny • 1
    | 1, 0 => (2 : ℝ) • (ny • B - nx • D) | 1, 1 => (-2 * ny) • 1 | 1, 2 => (2 * nx) • 1
    | 2, 0 => E + nx • B + ny • D | 2, 1 => (-nx) • 1 | 2, 2 => (-ny) • 1

private def rawDirJac {K : ℕ} (A B C D E : Matrix (Fin K) (Fin K) ℝ) (nx ny : ℝ) :
    Matrix (Fin 3 × Fin K) (Fin 3 × Fin K) ℝ :=
  nx • block3 (fun a b ↦ match a, b with
      | 0, 1 => 1 | 1, 0 => E * E - A * E⁻¹ * E⁻¹ * B | 1, 1 => A * E⁻¹ * E⁻¹ + B
      | 2, 0 => -(A * E⁻¹ * E⁻¹ * D) | 2, 1 => D | 2, 2 => A * E⁻¹ * E⁻¹ | _, _ => 0) +
    ny • block3 fun a b ↦ match a, b with
      | 0, 2 => 1 | 1, 0 => -(C * E⁻¹ * E⁻¹ * B) | 1, 1 => C * E⁻¹ * E⁻¹ | 1, 2 => B
      | 2, 0 => E * E - C * E⁻¹ * E⁻¹ * D | 2, 2 => C * E⁻¹ * E⁻¹ + D | _, _ => 0

private def rawMP {K : ℕ} (A B C D E : Matrix (Fin K) (Fin K) ℝ) (nx ny : ℝ) :
    Matrix (Fin 3 × Fin K) (Fin 3 × Fin K) ℝ :=
  block3 fun a b ↦ match a, b with
    | 0, 0 => E + nx • B + ny • D
    | 0, 1 => 0
    | 0, 2 => -E + nx • B + ny • D
    | 1, 0 => nx • (E * E) + B * E + nx • (B * B) + ny • (B * D) +
        (nx * nx) • (A * E⁻¹) + (nx * ny) • (C * E⁻¹)
    | 1, 1 => -((ny * nx) • (A * E⁻¹) + (ny * ny) • (C * E⁻¹))
    | 1, 2 => nx • (E * E) - B * E + nx • (B * B) + ny • (B * D) -
        (nx * nx) • (A * E⁻¹) - (nx * ny) • (C * E⁻¹)
    | 2, 0 => ny • (E * E) + D * E + nx • (D * B) + ny • (D * D) +
        (ny * nx) • (A * E⁻¹) + (ny * ny) • (C * E⁻¹)
    | 2, 1 => (nx * nx) • (A * E⁻¹) + (nx * ny) • (C * E⁻¹)
    | 2, 2 => ny • (E * E) - D * E + nx • (D * B) + ny • (D * D) -
        (ny * nx) • (A * E⁻¹) - (ny * ny) • (C * E⁻¹)

private def rawSubmatrix {K : ℕ} (A B C D E : Matrix (Fin K) (Fin K) ℝ) (nx ny : ℝ) :
    Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ :=
  fun a b ↦ match a, b with
    | 0, 0 => (2 : ℝ) • E + nx • (B + E⁻¹ * A * E⁻¹) + ny • (D + E⁻¹ * C * E⁻¹)
    | 0, 2 => nx • (B - E⁻¹ * A * E⁻¹) + ny • (D - E⁻¹ * C * E⁻¹)
    | 1, 1 => (2 * nx) • (E⁻¹ * A * E⁻¹) + (2 * ny) • (E⁻¹ * C * E⁻¹)
    | 2, 0 => nx • (B - E⁻¹ * A * E⁻¹) + ny • (D - E⁻¹ * C * E⁻¹)
    | 2, 2 => -((2 : ℝ) • E) + nx • (B + E⁻¹ * A * E⁻¹) + ny • (D + E⁻¹ * C * E⁻¹)
    | _, _ => 0

private lemma sgSymmInv_mul_sgSymm {K : ℕ} (B D E : Matrix (Fin K) (Fin K) ℝ)
    {nx ny : ℝ} (hE : IsUnit E.det) (hn : nx ^ 2 + ny ^ 2 = 1) :
    ((1 / 2 : ℝ) • rawSymmQ B D E nx ny) * rawSymm B D E nx ny = 1 := by
  have hQ : rawSymmQ B D E nx ny * rawSymm B D E nx ny = (2 : ℝ) • 1 := by
    rw [rawSymmQ, rawSymm, block3_mul, block3_one, block3_smul]
    congr 1; funext a c
    have hEE : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E hE
    have h2 : (2 : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ) = (1 + (nx ^ 2 + ny ^ 2)) • 1 := by
      rw [hn]; norm_num
    have h2d : (2 : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ) = (2 * (nx ^ 2 + ny ^ 2)) • 1 := by
      rw [hn, mul_one]
    have h0 : (0 : Matrix (Fin K) (Fin K) ℝ) = (1 - (nx ^ 2 + ny ^ 2)) • 1 := by
      rw [hn, sub_self, zero_smul]
    fin_cases a <;> fin_cases c <;> dsimp <;>
      simp only [Fin.sum_univ_three, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_zero, smul_sub,
        smul_smul, hEE, zero_add, smul_zero]
    · (conv_rhs => rw [h2]); module
    · module
    · (conv_rhs => rw [h0]); module
    · module
    · (conv_rhs => rw [h2d]); module
    · module
    · (conv_rhs => rw [h0]); module
    · module
    · (conv_rhs => rw [h2]); module
  rw [Matrix.smul_mul, hQ, smul_smul]; norm_num

private lemma sgDirJac_mul_sgSymm {K : ℕ} (A B C D E : Matrix (Fin K) (Fin K) ℝ)
    {nx ny : ℝ} (hE : IsUnit E.det) (hn : nx ^ 2 + ny ^ 2 = 1) :
    rawDirJac A B C D E nx ny * rawSymm B D E nx ny = rawMP A B C D E nx ny := by
  rw [rawDirJac, rawSymm, rawMP, block3_smul, block3_smul, block3_add, block3_mul]
  congr 1; funext a c
  have hEE : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E hE
  have hE2 : ∀ X : Matrix (Fin K) (Fin K) ℝ, (X * E⁻¹ * E⁻¹) * E = X * E⁻¹ := fun X ↦ by
    rw [Matrix.mul_assoc (X * E⁻¹), hEE, Matrix.mul_one]
  have hunit : ∀ M : Matrix (Fin K) (Fin K) ℝ, M = (nx ^ 2 + ny ^ 2) • M := fun M ↦ by
    rw [hn, one_smul]
  fin_cases a <;> fin_cases c <;> dsimp <;>
    simp only [Fin.sum_univ_three, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.zero_mul,
      Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_zero, smul_add, smul_sub, smul_neg, smul_smul, hE2, smul_zero, zero_add, add_zero]
  · (conv_rhs => rw [hunit E]); module
  · module
  · (conv_rhs => rw [hunit E]); module
  · (conv_rhs => rw [hunit (B * E)]); module
  · module
  · (conv_rhs => rw [hunit (B * E)]); module
  · (conv_rhs => rw [hunit (D * E)]); module
  · module
  · (conv_rhs => rw [hunit (D * E)]); module

private lemma sgSymmInv_mul_dirJac_mul_sgSymm {K : ℕ} (A B C D E : Matrix (Fin K) (Fin K) ℝ)
    {nx ny : ℝ} (hE : IsUnit E.det) (hn : nx ^ 2 + ny ^ 2 = 1) :
    ((1 / 2 : ℝ) • rawSymmQ B D E nx ny) * rawDirJac A B C D E nx ny * rawSymm B D E nx ny =
      (1 / 2 : ℝ) • block3 (rawSubmatrix A B C D E nx ny) := by
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, sgDirJac_mul_sgSymm A B C D E hE hn]
  congr 1
  dsimp only [rawSymmQ, rawMP]
  rw [block3_mul]
  congr 1; funext a c
  have hEE : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E hE
  have h2E : (2 : ℝ) • E = (1 + (nx ^ 2 + ny ^ 2)) • E := by rw [hn]; norm_num
  have hunit : ∀ M : Matrix (Fin K) (Fin K) ℝ, M = (nx ^ 2 + ny ^ 2) • M := fun M ↦ by
    rw [hn, one_smul]
  have h0E : (0 : Matrix (Fin K) (Fin K) ℝ) = (-1 + (nx ^ 2 + ny ^ 2)) • E := by
    rw [hn, neg_add_cancel, zero_smul]
  have h0E' : (0 : Matrix (Fin K) (Fin K) ℝ) = (1 - (nx ^ 2 + ny ^ 2)) • E := by
    rw [hn, sub_self, zero_smul]
  fin_cases a <;> fin_cases c <;> dsimp [rawSubmatrix] <;>
    simp only [Fin.sum_univ_three, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_zero, smul_add, smul_sub, smul_smul,
      ← Matrix.mul_assoc, hEE, zero_add]
  · (conv_rhs => rw [h2E, hunit (E⁻¹ * A * E⁻¹), hunit (E⁻¹ * C * E⁻¹)]); module
  · module
  · (conv_rhs => rw [← zero_add (nx • _), h0E, hunit (E⁻¹ * A * E⁻¹), hunit (E⁻¹ * C * E⁻¹)])
    module
  · module
  · (conv_rhs => rw [hunit (E⁻¹ * A * E⁻¹), hunit (E⁻¹ * C * E⁻¹)]); module
  · module
  · (conv_rhs => rw [← zero_add (nx • _), h0E', hunit (E⁻¹ * A * E⁻¹), hunit (E⁻¹ * C * E⁻¹)])
    module
  · module
  · (conv_rhs => rw [h2E, hunit (E⁻¹ * A * E⁻¹), hunit (E⁻¹ * C * E⁻¹)]); module

end BlockAlgebra

/-- Left-inverse identity $P^{-1} P = I$ without commutativity assumptions. -/
theorem hypSymmetrizerInv_mul_hypSymmetrizer {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K : ℕ} {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} {nx ny : ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) (hn : nx ^ 2 + ny ^ 2 = 1) :
    hypSymmetrizerInv ρ φ g U nx ny * hypSymmetrizer ρ φ g U nx ny = 1 := by
  rw [hypSymmetrizerInv_def, hypSymmetrizer_def]
  exact sgSymmInv_mul_sgSymm _ _ _ (isUnit_hypMatE_det hg hPh) hn

/-- Invertibility of the symmetrizing matrix `hypSymmetrizer`. -/
theorem isUnit_hypSymmetrizer_det {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} {nx ny : ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) (hn : nx ^ 2 + ny ^ 2 = 1) :
    IsUnit (hypSymmetrizer ρ φ g U nx ny).det := by
  refine isUnit_iff_exists_inv'.mpr ⟨(hypSymmetrizerInv ρ φ g U nx ny).det, ?_⟩
  rw [← Matrix.det_mul, hypSymmetrizerInv_mul_hypSymmetrizer hg hPh hn, Matrix.det_one]

/-- Inverse equality `(hypSymmetrizer ρ φ g U nx ny)⁻¹ = hypSymmetrizerInv ρ φ g U nx ny`. -/
theorem hypSymmetrizer_inv_eq {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} {nx ny : ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) (hn : nx ^ 2 + ny ^ 2 = 1) :
    (hypSymmetrizer ρ φ g U nx ny)⁻¹ = hypSymmetrizerInv ρ φ g U nx ny :=
  Matrix.inv_eq_left_inv (hypSymmetrizerInv_mul_hypSymmetrizer hg hPh hn)

/-- Symmetry of `block3 (hypSymmSubmatrix ρ φ g U nx ny)`. -/
theorem isSymm_hypSymmSubmatrix_block3 {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) (nx ny : ℝ) :
    (block3 (hypSymmSubmatrix ρ φ g U nx ny)).IsSymm := by
  rw [isSymm_block3_iff, hypSymmSubmatrix_def]
  dsimp only
  have hA : (hypMatA ρ φ g U)ᵀ = hypMatA ρ φ g U := (isSymm_hypMatA ρ φ g U).eq
  have hB : (hypMatB ρ φ U)ᵀ = hypMatB ρ φ U := (isSymm_hypMatB ρ φ U).eq
  have hC : (hypMatC ρ φ g U)ᵀ = hypMatC ρ φ g U := (isSymm_hypMatC ρ φ g U).eq
  have hD : (hypMatD ρ φ U)ᵀ = hypMatD ρ φ U := (isSymm_hypMatD ρ φ U).eq
  have hE : (hypMatE ρ φ g U)ᵀ = hypMatE ρ φ g U := (isSymm_hypMatE ρ φ g U).eq
  have hEAE : ((hypMatE ρ φ g U)⁻¹ * hypMatA ρ φ g U * (hypMatE ρ φ g U)⁻¹)ᵀ =
      (hypMatE ρ φ g U)⁻¹ * hypMatA ρ φ g U * (hypMatE ρ φ g U)⁻¹ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hE, hA,
      ← Matrix.mul_assoc]
  have hECE : ((hypMatE ρ φ g U)⁻¹ * hypMatC ρ φ g U * (hypMatE ρ φ g U)⁻¹)ᵀ =
      (hypMatE ρ φ g U)⁻¹ * hypMatC ρ φ g U * (hypMatE ρ φ g U)⁻¹ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hE, hC,
      ← Matrix.mul_assoc]
  intro a b
  fin_cases a <;> fin_cases b <;> dsimp <;>
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
      Matrix.transpose_smul, Matrix.transpose_zero, hB, hD, hE, hEAE, hECE]

/-- Symmetry of `hypSymmJ ρ φ g U nx ny`. -/
theorem isSymm_hypSymmJ {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) (nx ny : ℝ) :
    (hypSymmJ ρ φ g U nx ny).IsSymm := by
  rw [hypSymmJ_def]; exact (isSymm_hypSymmSubmatrix_block3 ρ φ g U nx ny).smul _

/-- Diagonal block separation $J_{00} - J_{22} = 4 E$. -/
theorem hypSymmSubmatrix_gap {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ) (nx ny : ℝ) :
    hypSymmSubmatrix ρ φ g U nx ny 0 0 - hypSymmSubmatrix ρ φ g U nx ny 2 2 =
      (4 : ℝ) • hypMatE ρ φ g U := by
  let A := hypMatA ρ φ g U; let B := hypMatB ρ φ U; let C := hypMatC ρ φ g U
  let D := hypMatD ρ φ U; let E := hypMatE ρ φ g U
  rw [show hypSymmSubmatrix ρ φ g U nx ny 0 0 =
        (2 : ℝ) • E + nx • (B + E⁻¹ * A * E⁻¹) + ny • (D + E⁻¹ * C * E⁻¹) from rfl,
      show hypSymmSubmatrix ρ φ g U nx ny 2 2 =
        -((2 : ℝ) • E) + nx • (B + E⁻¹ * A * E⁻¹) + ny • (D + E⁻¹ * C * E⁻¹) from rfl]
  module

/-- Similarity identity `\eqref{eq:dfdu-similar}`:
$P^{-1} (n_x \frac{\partial \widehat{F}}{\partial \widehat{U}} +
n_y \frac{\partial \widehat{G}}{\partial \widehat{U}}) P = J$. -/
theorem hypSymmetrizer_conj_directional_jac {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K : ℕ} {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} {nx ny : ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) (hn : nx ^ 2 + ny ^ 2 = 1) :
    (hypSymmetrizer ρ φ g U nx ny)⁻¹ * (nx • sgFluxXJac ρ φ g U + ny • sgFluxYJac ρ φ g U) *
        hypSymmetrizer ρ φ g U nx ny =
      hypSymmJ ρ φ g U nx ny := by
  rw [hypSymmetrizer_inv_eq hg hPh hn, hypSymmetrizerInv_def, hypSymmetrizer_def,
    sgFluxXJac_eq_block3_hypMat hg hPh, sgFluxYJac_eq_block3_hypMat hg hPh,
    hypSymmJ_def, hypSymmSubmatrix_def]
  exact sgSymmInv_mul_dirJac_mul_sgSymm _ _ _ _ _ (isUnit_hypMatE_det hg hPh) hn

/-- Specialization of `hypSymmetrizer_conj_directional_jac` to the $x$-flux Jacobian (`nx = 1,
ny = 0`). -/
theorem hypSymmetrizer_conj_sgFluxXJac {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    (hypSymmetrizer ρ φ g U 1 0)⁻¹ * sgFluxXJac ρ φ g U * hypSymmetrizer ρ φ g U 1 0 =
      hypSymmJ ρ φ g U 1 0 := by
  simpa using hypSymmetrizer_conj_directional_jac hg hPh (by norm_num : (1 : ℝ) ^ 2 + 0 ^ 2 = 1)

/-- Specialization of `hypSymmetrizer_conj_directional_jac` to the $y$-flux Jacobian (`nx = 0,
ny = 1`). -/
theorem hypSymmetrizer_conj_sgFluxYJac {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    (hypSymmetrizer ρ φ g U 0 1)⁻¹ * sgFluxYJac ρ φ g U * hypSymmetrizer ρ φ g U 0 1 =
      hypSymmJ ρ φ g U 0 1 := by
  simpa using hypSymmetrizer_conj_directional_jac hg hPh (by norm_num : (0 : ℝ) ^ 2 + 1 ^ 2 = 1)

end SymmetrizerAndSimilarity

noncomputable section HyperbolicityTheorems

/-- Directional hyperbolicity: when $g > 0$ and
$\mathcal{P}(\widehat{h})$ is strictly positive definite,
$n_x \frac{\partial \widehat{F}}{\partial \widehat{U}} +
n_y \frac{\partial \widehat{G}}{\partial \widehat{U}}$ is real diagonalizable for every unit
vector $(n_x, n_y)$. -/
theorem isRealDiagonalizable_directional_jac {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K : ℕ} {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} {nx ny : ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) (hn : nx ^ 2 + ny ^ 2 = 1) :
    (nx • sgFluxXJac ρ φ g U + ny • sgFluxYJac ρ φ g U).IsRealDiagonalizable :=
  isRealDiagonalizable_of_conj_isSymm (isUnit_hypSymmetrizer_det hg hPh hn)
    (hypSymmetrizer_conj_directional_jac hg hPh hn) (isSymm_hypSymmJ ρ φ g U nx ny)

/-- Real diagonalizability of the $x$-flux Jacobian `sgFluxXJac` under $g > 0$ and
$\mathcal{P}(\widehat{h}) > 0$. -/
theorem isRealDiagonalizable_sgFluxXJac {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    (sgFluxXJac ρ φ g U).IsRealDiagonalizable := by
  simpa using isRealDiagonalizable_directional_jac hg hPh (by norm_num : (1 : ℝ) ^ 2 + 0 ^ 2 = 1)

/-- Real diagonalizability of the $y$-flux Jacobian `sgFluxYJac` under $g > 0$ and
$\mathcal{P}(\widehat{h}) > 0$. -/
theorem isRealDiagonalizable_sgFluxYJac {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    (sgFluxYJac ρ φ g U).IsRealDiagonalizable := by
  simpa using isRealDiagonalizable_directional_jac hg hPh (by norm_num : (0 : ℝ) ^ 2 + 1 ^ 2 = 1)

/-- Strict spectral gap $\lambda_1 < \lambda_{3K}$ for the directional flux Jacobian when
$K > 0$, $g > 0$, and $\mathcal{P}(\widehat{h}) > 0$. -/
theorem minRealEigenvalue_lt_maxRealEigenvalue_directional_jac {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} {K : ℕ} [NeZero K] {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ}
    {nx ny : ℝ} (hg : 0 < g) (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef)
    (hn : nx ^ 2 + ny ^ 2 = 1) :
    minRealEigenvalue (nx • sgFluxXJac ρ φ g U + ny • sgFluxYJac ρ φ g U) <
      maxRealEigenvalue (nx • sgFluxXJac ρ φ g U + ny • sgFluxYJac ρ φ g U) :=
  minRealEigenvalue_lt_maxRealEigenvalue_of_block3_gap (isUnit_hypSymmetrizer_det hg hPh hn)
    (by simpa only [hypSymmJ_def] using hypSymmetrizer_conj_directional_jac hg hPh hn)
    (isSymm_hypSymmSubmatrix_block3 ρ φ g U nx ny) (hypSymmSubmatrix_gap ρ φ g U nx ny)
    (posDef_hypMatE hg hPh)

/-- Strict spectral gap $\lambda_1 < \lambda_{3K}$ for `sgFluxXJac`. -/
theorem minRealEigenvalue_lt_maxRealEigenvalue_sgFluxXJac {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} {K : ℕ} [NeZero K] {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ}
    (hg : 0 < g) (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    minRealEigenvalue (sgFluxXJac ρ φ g U) < maxRealEigenvalue (sgFluxXJac ρ φ g U) := by
  simpa using minRealEigenvalue_lt_maxRealEigenvalue_directional_jac hg hPh
    (by norm_num : (1 : ℝ) ^ 2 + 0 ^ 2 = 1)

/-- Strict spectral gap $\lambda_1 < \lambda_{3K}$ for `sgFluxYJac`. -/
theorem minRealEigenvalue_lt_maxRealEigenvalue_sgFluxYJac {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} {K : ℕ} [NeZero K] {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ}
    (hg : 0 < g) (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    minRealEigenvalue (sgFluxYJac ρ φ g U) < maxRealEigenvalue (sgFluxYJac ρ φ g U) := by
  simpa using minRealEigenvalue_lt_maxRealEigenvalue_directional_jac hg hPh
    (by norm_num : (0 : ℝ) ^ 2 + 1 ^ 2 = 1)

end HyperbolicityTheorems

noncomputable section DeterministicReduction

private lemma hypMatA_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {φ : Fin 1 → Ω → ℝ}
    (hφ : IsPceBasis ρ φ) (g : ℝ) (U : Fin 3 × Fin 1 → ℝ) :
    hypMatA ρ φ g U = (g * stateQx U 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [hypMatA_def, pceMulMatrix_finOne hφ, smul_smul]

private lemma hypMatB_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {φ : Fin 1 → Ω → ℝ}
    (hφ : IsPceBasis ρ φ) {U : Fin 3 × Fin 1 → ℝ} (hh : stateHeight U 0 ≠ 0) :
    hypMatB ρ φ U = (stateQx U 0 / stateHeight U 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [hypMatB_def, sgVelX_finOne hφ U hh, pceMulMatrix_finOne hφ]

private lemma hypMatC_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {φ : Fin 1 → Ω → ℝ}
    (hφ : IsPceBasis ρ φ) (g : ℝ) (U : Fin 3 × Fin 1 → ℝ) :
    hypMatC ρ φ g U = (g * stateQy U 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [hypMatC_def, pceMulMatrix_finOne hφ, smul_smul]

private lemma hypMatD_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {φ : Fin 1 → Ω → ℝ}
    (hφ : IsPceBasis ρ φ) {U : Fin 3 × Fin 1 → ℝ} (hh : stateHeight U 0 ≠ 0) :
    hypMatD ρ φ U = (stateQy U 0 / stateHeight U 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [hypMatD_def, sgVelY_finOne hφ U hh, pceMulMatrix_finOne hφ]

/-- Deterministic $K = 1$ reduction of $E = \sqrt{g \mathcal{P}(\widehat{h})}$ to
$\sqrt{g h_0} I$. -/
theorem hypMatE_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {φ : Fin 1 → Ω → ℝ}
    (hφ : IsPceBasis ρ φ) {g : ℝ} (hg : 0 < g) {U : Fin 3 × Fin 1 → ℝ}
    (hh : 0 < stateHeight U 0) :
    hypMatE ρ φ g U = Real.sqrt (g * stateHeight U 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [hypMatE_def]
  refine CFC.sqrt_unique ?_ (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)).nonneg
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    Real.mul_self_sqrt (mul_pos hg hh).le, pceMulMatrix_finOne hφ, smul_smul]

private lemma inv_hypMatE_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {φ : Fin 1 → Ω → ℝ} (hφ : IsPceBasis ρ φ) {g : ℝ} (hg : 0 < g) {U : Fin 3 × Fin 1 → ℝ}
    (hh : 0 < stateHeight U 0) :
    (hypMatE ρ φ g U)⁻¹ =
      (Real.sqrt (g * stateHeight U 0))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hs : Real.sqrt (g * stateHeight U 0) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hg hh)).ne'
  rw [hypMatE_finOne hφ hg hh]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hs, one_smul]

private lemma finOne_invE_mul_smul_invE {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {φ : Fin 1 → Ω → ℝ} (hφ : IsPceBasis ρ φ) {g : ℝ} (hg : 0 < g) {U : Fin 3 × Fin 1 → ℝ}
    (hh : 0 < stateHeight U 0) (q : ℝ) :
    (hypMatE ρ φ g U)⁻¹ * ((g * q) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (hypMatE ρ φ g U)⁻¹ =
      (q / stateHeight U 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [inv_hypMatE_finOne hφ hg hh, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul]
  congr 1
  have hsq : Real.sqrt (g * stateHeight U 0) ^ 2 = g * stateHeight U 0 :=
    Real.sq_sqrt (mul_pos hg hh).le
  calc
    (Real.sqrt (g * stateHeight U 0))⁻¹ * (Real.sqrt (g * stateHeight U 0))⁻¹ * (g * q)
      = (g * q) / Real.sqrt (g * stateHeight U 0) ^ 2 := by ring
    _ = (g * q) / (g * stateHeight U 0) := by rw [hsq]
    _ = q / stateHeight U 0 := mul_div_mul_left q (stateHeight U 0) hg.ne'

/-- Deterministic $K = 1$ reduction of `hypSymmJ` to the diagonal eigenvalue matrix of the 2D
shallow water system. -/
theorem hypSymmJ_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {φ : Fin 1 → Ω → ℝ}
    (hφ : IsPceBasis ρ φ) {g : ℝ} (hg : 0 < g) {U : Fin 3 × Fin 1 → ℝ}
    (hh : 0 < stateHeight U 0) (nx ny : ℝ) :
    hypSymmJ ρ φ g U nx ny = Matrix.diagonal fun (a, _) ↦
      let u₀ := stateQx U 0 / stateHeight U 0
      let v₀ := stateQy U 0 / stateHeight U 0
      let c₀ := Real.sqrt (g * stateHeight U 0)
      match a with
      | 0 => c₀ + nx * u₀ + ny * v₀
      | 1 => nx * u₀ + ny * v₀
      | 2 => -c₀ + nx * u₀ + ny * v₀ := by
  have hEAE : (hypMatE ρ φ g U)⁻¹ * hypMatA ρ φ g U * (hypMatE ρ φ g U)⁻¹ =
      (stateQx U 0 / stateHeight U 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hypMatA_finOne hφ g U]; exact finOne_invE_mul_smul_invE hφ hg hh (stateQx U 0)
  have hECE : (hypMatE ρ φ g U)⁻¹ * hypMatC ρ φ g U * (hypMatE ρ φ g U)⁻¹ =
      (stateQy U 0 / stateHeight U 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hypMatC_finOne hφ g U]; exact finOne_invE_mul_smul_invE hφ hg hh (stateQy U 0)
  rw [hypSymmJ_def, hypSymmSubmatrix_def]
  dsimp only
  rw [hEAE, hECE, hypMatB_finOne hφ hh.ne', hypMatD_finOne hφ hh.ne', hypMatE_finOne hφ hg hh]
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases i; fin_cases j
  fin_cases a <;> fin_cases b <;> simp <;> ring

/-- Deterministic $K = 1$ reduction of `hypSymmetrizer` to the right-eigenvector matrix of the 2D
shallow water system. -/
theorem hypSymmetrizer_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {φ : Fin 1 → Ω → ℝ}
    (hφ : IsPceBasis ρ φ) {g : ℝ} (hg : 0 < g) {U : Fin 3 × Fin 1 → ℝ}
    (hh : 0 < stateHeight U 0) (nx ny : ℝ) :
    hypSymmetrizer ρ φ g U nx ny =
      let u₀ := stateQx U 0 / stateHeight U 0
      let v₀ := stateQy U 0 / stateHeight U 0
      let c₀ := Real.sqrt (g * stateHeight U 0)
      block3 fun a b ↦ (match a, b with
        | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1
        | 1, 0 => u₀ + nx * c₀ | 1, 1 => -(ny * c₀) | 1, 2 => u₀ - nx * c₀
        | 2, 0 => v₀ + ny * c₀ | 2, 1 => nx * c₀ | 2, 2 => v₀ - ny * c₀) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [hypSymmetrizer_def]; dsimp only
  rw [hypMatB_finOne hφ hh.ne', hypMatD_finOne hφ hh.ne', hypMatE_finOne hφ hg hh]
  congr 1; funext a b
  fin_cases a <;> fin_cases b <;> dsimp <;> module

end DeterministicReduction

noncomputable section QuadratureAndBetaHyperbolicity

/-- Directional hyperbolicity from positive quadrature exact on $P_\Lambda^3$
(`\label{thm:h-positivity}`, `\eqref{eq:P3-exactness}`, `\eqref{eq:h-positivity}`). -/
theorem isRealDiagonalizable_directional_jac_of_polyQuadrature {d K M : ℕ}
    {ρ : Measure (Fin d → ℝ)} {Λ : Finset (Fin d → ℕ)} {ψ : Fin K → MvPolynomial (Fin d) ℝ}
    (hψ : IsPcePolyBasis ρ Λ ψ) {g : ℝ} (hg : 0 < g) {U : Fin 3 × Fin K → ℝ}
    (ξ : Fin M → Fin d → ℝ) (τ : Fin M → ℝ) (hτ : ∀ m, 0 < τ m)
    (hexact : ∀ p ∈ pcePowerSubspace Λ 3, ∫ ζ, p.eval ζ ∂ρ = ∑ m : Fin M, p.eval (ξ m) * τ m)
    (hhpos : ∀ m, 0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U) (ξ m))
    {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    (nx • sgFluxXJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U +
      ny • sgFluxYJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U).IsRealDiagonalizable :=
  isRealDiagonalizable_directional_jac hg
    (posDef_pceMulMatrix_of_polyQuadrature hψ (stateHeight U) ξ τ hτ hexact hhpos) hn

/-- Real diagonalizability of `sgFluxXJac` from positive quadrature exact on $P_\Lambda^3$. -/
theorem isRealDiagonalizable_sgFluxXJac_of_polyQuadrature {d K M : ℕ}
    {ρ : Measure (Fin d → ℝ)} {Λ : Finset (Fin d → ℕ)} {ψ : Fin K → MvPolynomial (Fin d) ℝ}
    (hψ : IsPcePolyBasis ρ Λ ψ) {g : ℝ} (hg : 0 < g) {U : Fin 3 × Fin K → ℝ}
    (ξ : Fin M → Fin d → ℝ) (τ : Fin M → ℝ) (hτ : ∀ m, 0 < τ m)
    (hexact : ∀ p ∈ pcePowerSubspace Λ 3, ∫ ζ, p.eval ζ ∂ρ = ∑ m : Fin M, p.eval (ξ m) * τ m)
    (hhpos : ∀ m, 0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U) (ξ m)) :
    (sgFluxXJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U).IsRealDiagonalizable :=
  isRealDiagonalizable_sgFluxXJac hg
    (posDef_pceMulMatrix_of_polyQuadrature hψ (stateHeight U) ξ τ hτ hexact hhpos)

/-- Real diagonalizability of `sgFluxYJac` from positive quadrature exact on $P_\Lambda^3$. -/
theorem isRealDiagonalizable_sgFluxYJac_of_polyQuadrature {d K M : ℕ}
    {ρ : Measure (Fin d → ℝ)} {Λ : Finset (Fin d → ℕ)} {ψ : Fin K → MvPolynomial (Fin d) ℝ}
    (hψ : IsPcePolyBasis ρ Λ ψ) {g : ℝ} (hg : 0 < g) {U : Fin 3 × Fin K → ℝ}
    (ξ : Fin M → Fin d → ℝ) (τ : Fin M → ℝ) (hτ : ∀ m, 0 < τ m)
    (hexact : ∀ p ∈ pcePowerSubspace Λ 3, ∫ ζ, p.eval ζ ∂ρ = ∑ m : Fin M, p.eval (ξ m) * τ m)
    (hhpos : ∀ m, 0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U) (ξ m)) :
    (sgFluxYJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U).IsRealDiagonalizable :=
  isRealDiagonalizable_sgFluxYJac hg
    (posDef_pceMulMatrix_of_polyQuadrature hψ (stateHeight U) ξ τ hτ hexact hhpos)

/-- Strict spectral gap for the directional Jacobian from $P_\Lambda^3$-exact quadrature. -/
theorem minRealEigenvalue_lt_maxRealEigenvalue_directional_jac_of_polyQuadrature {d K M : ℕ}
    {ρ : Measure (Fin d → ℝ)} {Λ : Finset (Fin d → ℕ)} {ψ : Fin K → MvPolynomial (Fin d) ℝ}
    (hψ : IsPcePolyBasis ρ Λ ψ) {g : ℝ} (hg : 0 < g) {U : Fin 3 × Fin K → ℝ}
    (ξ : Fin M → Fin d → ℝ) (τ : Fin M → ℝ) (hτ : ∀ m, 0 < τ m)
    (hexact : ∀ p ∈ pcePowerSubspace Λ 3, ∫ ζ, p.eval ζ ∂ρ = ∑ m : Fin M, p.eval (ξ m) * τ m)
    (hhpos : ∀ m, 0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U) (ξ m))
    {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    minRealEigenvalue (nx • sgFluxXJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U +
        ny • sgFluxYJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U) <
      maxRealEigenvalue (nx • sgFluxXJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U +
        ny • sgFluxYJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U) := by
  have hne : NeZero K := ⟨hψ.eval_isPceBasis.pos_dim.ne'⟩
  exact minRealEigenvalue_lt_maxRealEigenvalue_directional_jac hg
    (posDef_pceMulMatrix_of_polyQuadrature hψ (stateHeight U) ξ τ hτ hexact hhpos) hn

/-- Strict spectral gap for `sgFluxXJac` from $P_\Lambda^3$-exact positive quadrature. -/
theorem minRealEigenvalue_lt_maxRealEigenvalue_sgFluxXJac_of_polyQuadrature {d K M : ℕ}
    {ρ : Measure (Fin d → ℝ)} {Λ : Finset (Fin d → ℕ)} {ψ : Fin K → MvPolynomial (Fin d) ℝ}
    (hψ : IsPcePolyBasis ρ Λ ψ) {g : ℝ} (hg : 0 < g) {U : Fin 3 × Fin K → ℝ}
    (ξ : Fin M → Fin d → ℝ) (τ : Fin M → ℝ) (hτ : ∀ m, 0 < τ m)
    (hexact : ∀ p ∈ pcePowerSubspace Λ 3, ∫ ζ, p.eval ζ ∂ρ = ∑ m : Fin M, p.eval (ξ m) * τ m)
    (hhpos : ∀ m, 0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U) (ξ m)) :
    minRealEigenvalue (sgFluxXJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U) <
      maxRealEigenvalue (sgFluxXJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U) := by
  have hne : NeZero K := ⟨hψ.eval_isPceBasis.pos_dim.ne'⟩
  exact minRealEigenvalue_lt_maxRealEigenvalue_sgFluxXJac hg
    (posDef_pceMulMatrix_of_polyQuadrature hψ (stateHeight U) ξ τ hτ hexact hhpos)

/-- Strict spectral gap for `sgFluxYJac` from $P_\Lambda^3$-exact positive quadrature. -/
theorem minRealEigenvalue_lt_maxRealEigenvalue_sgFluxYJac_of_polyQuadrature {d K M : ℕ}
    {ρ : Measure (Fin d → ℝ)} {Λ : Finset (Fin d → ℕ)} {ψ : Fin K → MvPolynomial (Fin d) ℝ}
    (hψ : IsPcePolyBasis ρ Λ ψ) {g : ℝ} (hg : 0 < g) {U : Fin 3 × Fin K → ℝ}
    (ξ : Fin M → Fin d → ℝ) (τ : Fin M → ℝ) (hτ : ∀ m, 0 < τ m)
    (hexact : ∀ p ∈ pcePowerSubspace Λ 3, ∫ ζ, p.eval ζ ∂ρ = ∑ m : Fin M, p.eval (ξ m) * τ m)
    (hhpos : ∀ m, 0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U) (ξ m)) :
    minRealEigenvalue (sgFluxYJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U) <
      maxRealEigenvalue (sgFluxYJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U) := by
  have hne : NeZero K := ⟨hψ.eval_isPceBasis.pos_dim.ne'⟩
  exact minRealEigenvalue_lt_maxRealEigenvalue_sgFluxYJac hg
    (posDef_pceMulMatrix_of_polyQuadrature hψ (stateHeight U) ξ τ hτ hexact hhpos)

/-- Positivity of $\widehat{h}_0 > 0$ under $P_\Lambda^3$-exact quadrature height positivity. -/
theorem zero_idx_height_pos_of_polyQuadrature {d K M : ℕ} {ρ : Measure (Fin d → ℝ)}
    {Λ : Finset (Fin d → ℕ)} {ψ : Fin K → MvPolynomial (Fin d) ℝ} (hψ : IsPcePolyBasis ρ Λ ψ)
    {U : Fin 3 × Fin K → ℝ} (ξ : Fin M → Fin d → ℝ) (τ : Fin M → ℝ) (hτ : ∀ m, 0 < τ m)
    (hexact : ∀ p ∈ pcePowerSubspace Λ 3, ∫ ζ, p.eval ζ ∂ρ = ∑ m : Fin M, p.eval (ξ m) * τ m)
    (hhpos : ∀ m, 0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U) (ξ m)) :
    0 < stateHeight U (zeroIdx hψ.eval_isPceBasis) :=
  zero_idx_pos_of_polyQuadrature hψ ξ τ hτ hexact hhpos

/-- Directional hyperbolicity for univariate Beta–Jacobi chaos from nodal positivity at
$M \ge \lceil 3K / 2 \rceil - 1$ Gauss–Jacobi points. -/
theorem isRealDiagonalizable_directional_jac_of_gaussJacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {K M : ℕ} (hK : 0 < K) (hM : Int.ceil (3 * (K : ℝ) / 2) - 1 ≤ (M : ℤ)) {g : ℝ}
    (hg : 0 < g) {U : Fin 3 × Fin K → ℝ}
    (hhpos : ∀ m : Fin M, 0 < ∑ k : Fin K,
      stateHeight U k * (orthoJacobiPoly α β k.1).eval (Polynomial.jacobiZero α β M m))
    {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    (nx • sgFluxXJac (jacobiMeasureOne α β)
        (fun k ζ ↦ (univariateJacobiBasis α β K k).eval ζ) g U +
      ny • sgFluxYJac (jacobiMeasureOne α β)
        (fun k ζ ↦ (univariateJacobiBasis α β K k).eval ζ) g U).IsRealDiagonalizable :=
  isRealDiagonalizable_directional_jac hg
    (posDef_pceMulMatrix_of_gaussJacobi hα hβ hK hM (stateHeight U) hhpos) hn

/-- Real diagonalizability of `sgFluxXJac` for univariate Beta–Jacobi chaos. -/
theorem isRealDiagonalizable_sgFluxXJac_of_gaussJacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {K M : ℕ} (hK : 0 < K) (hM : Int.ceil (3 * (K : ℝ) / 2) - 1 ≤ (M : ℤ)) {g : ℝ}
    (hg : 0 < g) {U : Fin 3 × Fin K → ℝ}
    (hhpos : ∀ m : Fin M, 0 < ∑ k : Fin K,
      stateHeight U k * (orthoJacobiPoly α β k.1).eval (Polynomial.jacobiZero α β M m)) :
    (sgFluxXJac (jacobiMeasureOne α β)
      (fun k ζ ↦ (univariateJacobiBasis α β K k).eval ζ) g U).IsRealDiagonalizable :=
  isRealDiagonalizable_sgFluxXJac hg
    (posDef_pceMulMatrix_of_gaussJacobi hα hβ hK hM (stateHeight U) hhpos)

/-- Real diagonalizability of `sgFluxYJac` for univariate Beta–Jacobi chaos. -/
theorem isRealDiagonalizable_sgFluxYJac_of_gaussJacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {K M : ℕ} (hK : 0 < K) (hM : Int.ceil (3 * (K : ℝ) / 2) - 1 ≤ (M : ℤ)) {g : ℝ}
    (hg : 0 < g) {U : Fin 3 × Fin K → ℝ}
    (hhpos : ∀ m : Fin M, 0 < ∑ k : Fin K,
      stateHeight U k * (orthoJacobiPoly α β k.1).eval (Polynomial.jacobiZero α β M m)) :
    (sgFluxYJac (jacobiMeasureOne α β)
      (fun k ζ ↦ (univariateJacobiBasis α β K k).eval ζ) g U).IsRealDiagonalizable :=
  isRealDiagonalizable_sgFluxYJac hg
    (posDef_pceMulMatrix_of_gaussJacobi hα hβ hK hM (stateHeight U) hhpos)

/-- Strict spectral gap for the directional Jacobian in univariate Beta–Jacobi chaos. -/
theorem minRealEigenvalue_lt_maxRealEigenvalue_directional_jac_of_gaussJacobi {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {K M : ℕ} (hK : 0 < K)
    (hM : Int.ceil (3 * (K : ℝ) / 2) - 1 ≤ (M : ℤ)) {g : ℝ} (hg : 0 < g) {U : Fin 3 × Fin K → ℝ}
    (hhpos : ∀ m : Fin M, 0 < ∑ k : Fin K,
      stateHeight U k * (orthoJacobiPoly α β k.1).eval (Polynomial.jacobiZero α β M m))
    {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    minRealEigenvalue (nx • sgFluxXJac (jacobiMeasureOne α β)
        (fun k ζ ↦ (univariateJacobiBasis α β K k).eval ζ) g U +
      ny • sgFluxYJac (jacobiMeasureOne α β)
        (fun k ζ ↦ (univariateJacobiBasis α β K k).eval ζ) g U) <
      maxRealEigenvalue (nx • sgFluxXJac (jacobiMeasureOne α β)
        (fun k ζ ↦ (univariateJacobiBasis α β K k).eval ζ) g U +
      ny • sgFluxYJac (jacobiMeasureOne α β)
        (fun k ζ ↦ (univariateJacobiBasis α β K k).eval ζ) g U) := by
  have hne : NeZero K := ⟨hK.ne'⟩
  exact minRealEigenvalue_lt_maxRealEigenvalue_directional_jac hg
    (posDef_pceMulMatrix_of_gaussJacobi hα hβ hK hM (stateHeight U) hhpos) hn

/-- Strict spectral gap for `sgFluxXJac` in univariate Beta–Jacobi chaos. -/
theorem minRealEigenvalue_lt_maxRealEigenvalue_sgFluxXJac_of_gaussJacobi {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {K M : ℕ} (hK : 0 < K)
    (hM : Int.ceil (3 * (K : ℝ) / 2) - 1 ≤ (M : ℤ)) {g : ℝ} (hg : 0 < g) {U : Fin 3 × Fin K → ℝ}
    (hhpos : ∀ m : Fin M, 0 < ∑ k : Fin K,
      stateHeight U k * (orthoJacobiPoly α β k.1).eval (Polynomial.jacobiZero α β M m)) :
    minRealEigenvalue (sgFluxXJac (jacobiMeasureOne α β)
      (fun k ζ ↦ (univariateJacobiBasis α β K k).eval ζ) g U) <
      maxRealEigenvalue (sgFluxXJac (jacobiMeasureOne α β)
        (fun k ζ ↦ (univariateJacobiBasis α β K k).eval ζ) g U) := by
  have hne : NeZero K := ⟨hK.ne'⟩
  exact minRealEigenvalue_lt_maxRealEigenvalue_sgFluxXJac hg
    (posDef_pceMulMatrix_of_gaussJacobi hα hβ hK hM (stateHeight U) hhpos)

/-- Strict spectral gap for `sgFluxYJac` in univariate Beta–Jacobi chaos. -/
theorem minRealEigenvalue_lt_maxRealEigenvalue_sgFluxYJac_of_gaussJacobi {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {K M : ℕ} (hK : 0 < K)
    (hM : Int.ceil (3 * (K : ℝ) / 2) - 1 ≤ (M : ℤ)) {g : ℝ} (hg : 0 < g) {U : Fin 3 × Fin K → ℝ}
    (hhpos : ∀ m : Fin M, 0 < ∑ k : Fin K,
      stateHeight U k * (orthoJacobiPoly α β k.1).eval (Polynomial.jacobiZero α β M m)) :
    minRealEigenvalue (sgFluxYJac (jacobiMeasureOne α β)
      (fun k ζ ↦ (univariateJacobiBasis α β K k).eval ζ) g U) <
      maxRealEigenvalue (sgFluxYJac (jacobiMeasureOne α β)
        (fun k ζ ↦ (univariateJacobiBasis α β K k).eval ζ) g U) := by
  have hne : NeZero K := ⟨hK.ne'⟩
  exact minRealEigenvalue_lt_maxRealEigenvalue_sgFluxYJac hg
    (posDef_pceMulMatrix_of_gaussJacobi hα hβ hK hM (stateHeight U) hhpos)

/-- Positivity of $\widehat{h}_0 > 0$ from univariate Gauss–Jacobi nodal positivity. -/
theorem zero_idx_height_pos_of_gaussJacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {K M : ℕ}
    (hK : 0 < K) (hM : Int.ceil (3 * (K : ℝ) / 2) - 1 ≤ (M : ℤ)) {U : Fin 3 × Fin K → ℝ}
    (hhpos : ∀ m : Fin M, 0 < ∑ k : Fin K,
      stateHeight U k * (orthoJacobiPoly α β k.1).eval (Polynomial.jacobiZero α β M m)) :
    0 < stateHeight U ⟨0, hK⟩ :=
  zero_idx_pos_of_gaussJacobi hα hβ hK hM hhpos

/-- Directional hyperbolicity for 2-D tensor Beta–Jacobi chaos from positivity at $(M_1 \times M_2)$
tensor Gauss–Jacobi nodes with $M_i \ge \lceil 3K_i / 2 \rceil - 1$. -/
theorem isRealDiagonalizable_directional_jac_of_tensorGaussJacobi {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁) (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) {K₁ K₂ M₁ M₂ : ℕ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hM₁ : Int.ceil (3 * (K₁ : ℝ) / 2) - 1 ≤ (M₁ : ℤ))
    (hM₂ : Int.ceil (3 * (K₂ : ℝ) / 2) - 1 ≤ (M₂ : ℤ)) {g : ℝ} (hg : 0 < g)
    {U : Fin 3 × Fin (K₁ * K₂) → ℝ} (hhpos : ∀ m : Fin (M₁ * M₂),
      0 < pceEval (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) (stateHeight U)
        (tensorGaussJacobiNode α₁ β₁ α₂ β₂ M₁ M₂ m)) {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    (nx • sgFluxXJac (tensorBetaMeasure α₁ β₁ α₂ β₂)
        (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) g U +
      ny • sgFluxYJac (tensorBetaMeasure α₁ β₁ α₂ β₂)
        (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) g U).IsRealDiagonalizable :=
  isRealDiagonalizable_directional_jac hg
    (posDef_pceMulMatrix_of_tensorGaussJacobi hα₁ hβ₁ hα₂ hβ₂ hK₁ hK₂ hM₁ hM₂
      (stateHeight U) hhpos) hn

/-- Real diagonalizability of `sgFluxXJac` for 2-D tensor Beta–Jacobi chaos. -/
theorem isRealDiagonalizable_sgFluxXJac_of_tensorGaussJacobi {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁) (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) {K₁ K₂ M₁ M₂ : ℕ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hM₁ : Int.ceil (3 * (K₁ : ℝ) / 2) - 1 ≤ (M₁ : ℤ))
    (hM₂ : Int.ceil (3 * (K₂ : ℝ) / 2) - 1 ≤ (M₂ : ℤ)) {g : ℝ} (hg : 0 < g)
    {U : Fin 3 × Fin (K₁ * K₂) → ℝ} (hhpos : ∀ m : Fin (M₁ * M₂),
      0 < pceEval (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) (stateHeight U)
        (tensorGaussJacobiNode α₁ β₁ α₂ β₂ M₁ M₂ m)) :
    (sgFluxXJac (tensorBetaMeasure α₁ β₁ α₂ β₂)
      (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) g U).IsRealDiagonalizable :=
  isRealDiagonalizable_sgFluxXJac hg
    (posDef_pceMulMatrix_of_tensorGaussJacobi hα₁ hβ₁ hα₂ hβ₂ hK₁ hK₂ hM₁ hM₂
      (stateHeight U) hhpos)

/-- Real diagonalizability of `sgFluxYJac` for 2-D tensor Beta–Jacobi chaos. -/
theorem isRealDiagonalizable_sgFluxYJac_of_tensorGaussJacobi {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁) (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) {K₁ K₂ M₁ M₂ : ℕ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hM₁ : Int.ceil (3 * (K₁ : ℝ) / 2) - 1 ≤ (M₁ : ℤ))
    (hM₂ : Int.ceil (3 * (K₂ : ℝ) / 2) - 1 ≤ (M₂ : ℤ)) {g : ℝ} (hg : 0 < g)
    {U : Fin 3 × Fin (K₁ * K₂) → ℝ} (hhpos : ∀ m : Fin (M₁ * M₂),
      0 < pceEval (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) (stateHeight U)
        (tensorGaussJacobiNode α₁ β₁ α₂ β₂ M₁ M₂ m)) :
    (sgFluxYJac (tensorBetaMeasure α₁ β₁ α₂ β₂)
      (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) g U).IsRealDiagonalizable :=
  isRealDiagonalizable_sgFluxYJac hg
    (posDef_pceMulMatrix_of_tensorGaussJacobi hα₁ hβ₁ hα₂ hβ₂ hK₁ hK₂ hM₁ hM₂
      (stateHeight U) hhpos)

/-- Strict spectral gap for the directional Jacobian in 2-D tensor Beta–Jacobi chaos. -/
theorem minRealEigenvalue_lt_maxRealEigenvalue_directional_jac_of_tensorGaussJacobi
    {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁) (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂)
    {K₁ K₂ M₁ M₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hM₁ : Int.ceil (3 * (K₁ : ℝ) / 2) - 1 ≤ (M₁ : ℤ))
    (hM₂ : Int.ceil (3 * (K₂ : ℝ) / 2) - 1 ≤ (M₂ : ℤ)) {g : ℝ} (hg : 0 < g)
    {U : Fin 3 × Fin (K₁ * K₂) → ℝ} (hhpos : ∀ m : Fin (M₁ * M₂),
      0 < pceEval (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) (stateHeight U)
        (tensorGaussJacobiNode α₁ β₁ α₂ β₂ M₁ M₂ m)) {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    minRealEigenvalue (nx • sgFluxXJac (tensorBetaMeasure α₁ β₁ α₂ β₂)
        (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) g U +
      ny • sgFluxYJac (tensorBetaMeasure α₁ β₁ α₂ β₂)
        (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) g U) <
      maxRealEigenvalue (nx • sgFluxXJac (tensorBetaMeasure α₁ β₁ α₂ β₂)
        (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) g U +
      ny • sgFluxYJac (tensorBetaMeasure α₁ β₁ α₂ β₂)
        (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) g U) := by
  have hne : NeZero (K₁ * K₂) := ⟨(mul_pos hK₁ hK₂).ne'⟩
  exact minRealEigenvalue_lt_maxRealEigenvalue_directional_jac hg
    (posDef_pceMulMatrix_of_tensorGaussJacobi hα₁ hβ₁ hα₂ hβ₂ hK₁ hK₂ hM₁ hM₂
      (stateHeight U) hhpos) hn

/-- Strict spectral gap for `sgFluxXJac` in 2-D tensor Beta–Jacobi chaos. -/
theorem minRealEigenvalue_lt_maxRealEigenvalue_sgFluxXJac_of_tensorGaussJacobi {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁) (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) {K₁ K₂ M₁ M₂ : ℕ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hM₁ : Int.ceil (3 * (K₁ : ℝ) / 2) - 1 ≤ (M₁ : ℤ))
    (hM₂ : Int.ceil (3 * (K₂ : ℝ) / 2) - 1 ≤ (M₂ : ℤ)) {g : ℝ} (hg : 0 < g)
    {U : Fin 3 × Fin (K₁ * K₂) → ℝ} (hhpos : ∀ m : Fin (M₁ * M₂),
      0 < pceEval (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) (stateHeight U)
        (tensorGaussJacobiNode α₁ β₁ α₂ β₂ M₁ M₂ m)) :
    minRealEigenvalue (sgFluxXJac (tensorBetaMeasure α₁ β₁ α₂ β₂)
      (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) g U) <
      maxRealEigenvalue (sgFluxXJac (tensorBetaMeasure α₁ β₁ α₂ β₂)
        (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) g U) := by
  have hne : NeZero (K₁ * K₂) := ⟨(mul_pos hK₁ hK₂).ne'⟩
  exact minRealEigenvalue_lt_maxRealEigenvalue_sgFluxXJac hg
    (posDef_pceMulMatrix_of_tensorGaussJacobi hα₁ hβ₁ hα₂ hβ₂ hK₁ hK₂ hM₁ hM₂
      (stateHeight U) hhpos)

/-- Strict spectral gap for `sgFluxYJac` in 2-D tensor Beta–Jacobi chaos. -/
theorem minRealEigenvalue_lt_maxRealEigenvalue_sgFluxYJac_of_tensorGaussJacobi {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁) (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) {K₁ K₂ M₁ M₂ : ℕ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hM₁ : Int.ceil (3 * (K₁ : ℝ) / 2) - 1 ≤ (M₁ : ℤ))
    (hM₂ : Int.ceil (3 * (K₂ : ℝ) / 2) - 1 ≤ (M₂ : ℤ)) {g : ℝ} (hg : 0 < g)
    {U : Fin 3 × Fin (K₁ * K₂) → ℝ} (hhpos : ∀ m : Fin (M₁ * M₂),
      0 < pceEval (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) (stateHeight U)
        (tensorGaussJacobiNode α₁ β₁ α₂ β₂ M₁ M₂ m)) :
    minRealEigenvalue (sgFluxYJac (tensorBetaMeasure α₁ β₁ α₂ β₂)
      (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) g U) <
      maxRealEigenvalue (sgFluxYJac (tensorBetaMeasure α₁ β₁ α₂ β₂)
        (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) g U) := by
  have hne : NeZero (K₁ * K₂) := ⟨(mul_pos hK₁ hK₂).ne'⟩
  exact minRealEigenvalue_lt_maxRealEigenvalue_sgFluxYJac hg
    (posDef_pceMulMatrix_of_tensorGaussJacobi hα₁ hβ₁ hα₂ hβ₂ hK₁ hK₂ hM₁ hM₂
      (stateHeight U) hhpos)

/-- Positivity of $\widehat{h}_0 > 0$ from 2-D tensor Gauss–Jacobi nodal positivity. -/
theorem zero_idx_height_pos_of_tensorGaussJacobi {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : -1 < α₁)
    (hβ₁ : -1 < β₁) (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) {K₁ K₂ M₁ M₂ : ℕ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hM₁ : Int.ceil (3 * (K₁ : ℝ) / 2) - 1 ≤ (M₁ : ℤ))
    (hM₂ : Int.ceil (3 * (K₂ : ℝ) / 2) - 1 ≤ (M₂ : ℤ)) {U : Fin 3 × Fin (K₁ * K₂) → ℝ}
    (hhpos : ∀ m : Fin (M₁ * M₂),
      0 < pceEval (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) (stateHeight U)
        (tensorGaussJacobiNode α₁ β₁ α₂ β₂ M₁ M₂ m)) :
    0 < stateHeight U ⟨0, mul_pos hK₁ hK₂⟩ :=
  zero_idx_pos_of_tensorGaussJacobi hα₁ hβ₁ hα₂ hβ₂ hK₁ hK₂ hM₁ hM₂ hhpos

/-- Specialization to the $4 \times 4$ tensor PCE space ($K = 16$) with $5 \times 5 = 25$
tensor Gauss–Jacobi quadrature points. -/
theorem isRealDiagonalizable_directional_jac_tensor_four_five {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : -1 < α₁)
    (hβ₁ : -1 < β₁) (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) {g : ℝ} (hg : 0 < g)
    {U : Fin 3 × Fin 16 → ℝ}
    (hhpos : ∀ m : Fin 25,
      0 < pceEval (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ (K₁ := 4) (K₂ := 4) k).eval ζ)
        (stateHeight U) (tensorGaussJacobiNode α₁ β₁ α₂ β₂ 5 5 m))
    {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    Matrix.IsRealDiagonalizable (nx • sgFluxXJac (tensorBetaMeasure α₁ β₁ α₂ β₂)
        (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ (K₁ := 4) (K₂ := 4) k).eval ζ) g U +
      ny • sgFluxYJac (tensorBetaMeasure α₁ β₁ α₂ β₂)
        (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ (K₁ := 4) (K₂ := 4) k).eval ζ) g U) :=
  isRealDiagonalizable_directional_jac hg
    (posDef_pceMulMatrix_tensor_four_five hα₁ hβ₁ hα₂ hβ₂ (stateHeight U) hhpos) hn

/-- Non-vacuity witness on a genuine $K = 2$ Legendre state with $\widehat{h} = (2, 1/2)^\top$,
establishing real diagonalizability and the strict spectral gap simultaneously. -/
theorem directional_jac_legendre_two_witness {g : ℝ} (hg : 0 < g) (qx qy : Fin 2 → ℝ)
    {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    let φ : Fin 2 → (Fin 1 → ℝ) → ℝ := fun k ζ ↦ (univariateJacobiBasis 0 0 2 k).eval ζ
    let U : Fin 3 × Fin 2 → ℝ := mkSgState ![2, 1 / 2] qx qy
    let A := nx • sgFluxXJac (jacobiMeasureOne 0 0) φ g U +
      ny • sgFluxYJac (jacobiMeasureOne 0 0) φ g U
    A.IsRealDiagonalizable ∧ minRealEigenvalue A < maxRealEigenvalue A := by
  intro φ U A
  have hPh : (pceMulMatrix (jacobiMeasureOne 0 0) φ (stateHeight U)).PosDef := by
    simpa [U, φ] using posDef_pceMulMatrix_legendre_two_witness
  exact ⟨isRealDiagonalizable_directional_jac hg hPh hn,
    minRealEigenvalue_lt_maxRealEigenvalue_directional_jac hg hPh hn⟩

/-- Non-commuting $K = 3$ hyperbolicity witness: there exists a 3-mode PCE basis $\varphi$, a
positive-definite height state $\widehat{h}$ with non-commuting $E$ and $B$, nonzero cross-flux
discrepancy (`sgCrossFluxDiscrepancy`), and real-diagonalizable directional Jacobian with strict
spectral gap $\lambda_1 < \lambda_9$ for every unit direction $(n_x, n_y)$. -/
theorem directional_jac_noncomm_three_witness {g : ℝ} (hg : 0 < g) {nx ny : ℝ}
    (hn : nx ^ 2 + ny ^ 2 = 1) :
    ∃ (ρ : Measure (Fin 4)) (φ : Fin 3 → Fin 4 → ℝ) (U : Fin 3 × Fin 3 → ℝ),
      IsPceBasis ρ φ ∧ (pceMulMatrix ρ φ (stateHeight U)).PosDef ∧
        ¬ Commute (hypMatE ρ φ g U) (hypMatB ρ φ U) ∧ sgCrossFluxDiscrepancy ρ φ U ≠ 0 ∧
        (nx • sgFluxXJac ρ φ g U + ny • sgFluxYJac ρ φ g U).IsRealDiagonalizable ∧
        minRealEigenvalue (nx • sgFluxXJac ρ φ g U + ny • sgFluxYJac ρ φ g U) <
          maxRealEigenvalue (nx • sgFluxXJac ρ φ g U + ny • sgFluxYJac ρ φ g U) := by
  let ρ : Measure (Fin 4) := ((1 / 4 : ENNReal)) • Measure.count
  let φ : Fin 3 → Fin 4 → ℝ := fun k i ↦ match k, i with
    | 0, _ => 1 | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => -1 | 1, 3 => -1
    | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 1 | 2, 3 => -1
  have : IsFiniteMeasure ρ := ⟨by
    simp only [ρ, smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  have hint : ∀ f : Fin 4 → ℝ, ∫ ω, f ω ∂ρ = (1 / 4 : ℝ) * ∑ ω : Fin 4, f ω := fun f ↦ by
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_count, smul_eq_mul,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Fin.sum_univ_four]
  have hφ : IsPceBasis ρ φ :=
    { pos_dim := by norm_num, phi_zero := fun _ ↦ rfl, measurable := fun _ ↦ measurable_of_finite _
      integrable_mul := fun _ _ ↦ Integrable.of_finite
      integrable_triple := fun _ _ _ ↦ Integrable.of_finite
      integral_mul := fun k l ↦ by
        rw [hint]; fin_cases k <;> fin_cases l <;> norm_num [φ, Fin.sum_univ_four] }
  let h : Fin 3 → ℝ := ![1, 1 / 2, 0]; let qx : Fin 3 → ℝ := ![0, 0, 1]
  let qy : Fin 3 → ℝ := ![0, 1, 0]; let U := mkSgState h qx qy
  have hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef := by
    refine posDef_pceMulMatrix_of_quadrature hφ (stateHeight U) id (fun _ ↦ 1 / 4)
      (fun _ ↦ by norm_num) ?_ ?_ ?_
    · intro x; rw [hint, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [id]; ring
    · intro x; rw [hint, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [id]; ring
    · intro m; fin_cases m <;> norm_num [U, h, φ, pceEval_def, Fin.sum_univ_three]
  have hM1 : pceStructMatrix ρ φ 1 = Matrix.of fun i j : Fin 3 ↦
      match i, j with | 0, 1 => (1 : ℝ) | 1, 0 => 1 | _, _ => 0 := by
    ext i j; rw [pceStructMatrix_apply, hint]
    fin_cases i <;> fin_cases j <;> norm_num [φ, Fin.sum_univ_four]
  have hM2 : pceStructMatrix ρ φ 2 = Matrix.of fun i j : Fin 3 ↦
      match i, j with | 0, 2 => (1 : ℝ) | 2, 0 => 1 | _, _ => 0 := by
    ext i j; rw [pceStructMatrix_apply, hint]
    fin_cases i <;> fin_cases j <;> norm_num [φ, Fin.sum_univ_four]
  have hM0 : pceStructMatrix ρ φ 0 = 1 :=
    (Fin.ext (val_zeroIdx hφ) : zeroIdx hφ = 0) ▸ pceStructMatrix_zeroIdx hφ
  have hPhm : pceMulMatrix ρ φ h = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => (1 : ℝ) | 0, 1 => 1 / 2 | 1, 0 => 1 / 2 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0 := by
    ext i j; rw [pceMulMatrix_def, Fin.sum_univ_three, hM0, hM1, hM2]
    fin_cases i <;> fin_cases j <;> norm_num [h]
  have hPh_inv : (pceMulMatrix ρ φ h)⁻¹ = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => (4 / 3 : ℝ) | 0, 1 => -2 / 3 | 1, 0 => -2 / 3 | 1, 1 => 4 / 3
      | 2, 2 => 1 | _, _ => 0 := by
    refine Matrix.inv_eq_right_inv ?_; ext i j
    rw [hPhm, Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> norm_num
  have hB : hypMatB ρ φ U = pceStructMatrix ρ φ 2 := by
    have hu : sgVelX ρ φ U = qx := by
      ext k; simp only [sgVelX_def, pceDivCoeff_def, U, stateHeight_mkSgState, stateQx_mkSgState,
        hPh_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; fin_cases k <;> norm_num [qx]
    rw [hypMatB_def, hu, pceMulMatrix_def, Fin.sum_univ_three]; simp [qx]
  have hnoncomm : ¬ Commute (hypMatE ρ φ g U) (hypMatB ρ φ U) := by
    intro hcomm
    have hcomm2 : Commute (hypMatE ρ φ g U * hypMatE ρ φ g U) (hypMatB ρ φ U) :=
      hcomm.mul_left hcomm
    rw [hypMatE_mul_self hg hPh] at hcomm2
    have h12 := congrFun (congrFun hcomm2.eq 1) 2
    simp only [U, stateHeight_mkSgState, Matrix.smul_apply, smul_eq_mul, hB, hPhm, hM2,
      Matrix.mul_apply, Fin.sum_univ_three] at h12
    norm_num at h12; exact hg.ne' h12
  have hdisc : sgCrossFluxDiscrepancy ρ φ U ≠ 0 := by
    have hPqx : pceMulMatrix ρ φ qx = pceStructMatrix ρ φ 2 := by
      rw [pceMulMatrix_def, Fin.sum_univ_three]; simp [qx]
    have hPqy : pceMulMatrix ρ φ qy = pceStructMatrix ρ φ 1 := by
      rw [pceMulMatrix_def, Fin.sum_univ_three]; simp [qy]
    intro h0; have h2 := congrFun h0 2
    simp only [U, sgCrossFluxDiscrepancy_def, sgVelX_mkSgState, sgVelY_mkSgState, stateQx_mkSgState,
      stateQy_mkSgState, pceDivCoeff_def, hPqx, hPqy, hM1, hM2, hPh_inv, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Pi.sub_apply, Pi.zero_apply] at h2
    norm_num [qx, qy] at h2
  exact ⟨ρ, φ, U, hφ, hPh, hnoncomm, hdisc, isRealDiagonalizable_directional_jac hg hPh hn,
    minRealEigenvalue_lt_maxRealEigenvalue_directional_jac hg hPh hn⟩

end QuadratureAndBetaHyperbolicity

noncomputable section SubmatrixSpectralDecoupling

private def block2 {K : ℕ} (M : Fin 2 → Fin 2 → Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  Matrix.of fun (a, i) (b, j) ↦ M a b i j

private lemma block2_mul {K : ℕ} (A B : Fin 2 → Fin 2 → Matrix (Fin K) (Fin K) ℝ) :
    block2 A * block2 B = block2 (fun a c ↦ ∑ b : Fin 2, A a b * B b c) := by
  ext ⟨a, i⟩ ⟨c, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [block2, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply]

private lemma isSymm_block2_iff {K : ℕ} (M : Fin 2 → Fin 2 → Matrix (Fin K) (Fin K) ℝ) :
    (block2 M).IsSymm ↔ ∀ a b : Fin 2, (M b a)ᵀ = M a b := by
  constructor
  · intro h a b; ext i j
    exact congrArg (fun N : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ ↦ N (a, i) (b, j)) h
  · intro h; ext ⟨a, i⟩ ⟨b, j⟩
    have hab := congrArg (fun N : Matrix (Fin K) (Fin K) ℝ ↦ N i j) (h a b)
    simpa [Matrix.transpose_apply, block2, Matrix.of_apply] using hab

private lemma isRealDiagonalizable_block2_wave {K : ℕ}
    {A B E : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hE : E.IsSymm) (hEu : IsUnit E.det) :
    (block2 fun a b ↦ match a, b with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => E * E - A * E⁻¹ * E⁻¹ * B
      | 1, 1 => A * E⁻¹ * E⁻¹ + B).IsRealDiagonalizable := by
  let M := block2 fun a b : Fin 2 ↦ match a, b with
    | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => E * E - A * E⁻¹ * E⁻¹ * B | 1, 1 => A * E⁻¹ * E⁻¹ + B
  let P := block2 fun a b : Fin 2 ↦ match a, b with
    | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => B + E | 1, 1 => B - E
  let Q := (1 / 2 : ℝ) • block2 fun a b : Fin 2 ↦ E⁻¹ * match a, b with
    | 0, 0 => E - B | 0, 1 => 1 | 1, 0 => E + B | 1, 1 => -1
  have hEE : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E hEu
  have hEE2 : E⁻¹ * (E * E) = E := by rw [← Matrix.mul_assoc, hEE, Matrix.one_mul]
  have hQP : Q * P = 1 := by
    rw [Matrix.smul_mul]
    have hmul : (block2 fun a b : Fin 2 ↦ E⁻¹ * match a, b with
        | 0, 0 => E - B | 0, 1 => 1 | 1, 0 => E + B | 1, 1 => -1) * P =
        block2 fun a c : Fin 2 ↦ if a = c then (2 : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ) else 0 := by
      dsimp only [P]
      rw [block2_mul]; congr 1; funext a c
      fin_cases a <;> fin_cases c <;> dsimp <;>
        simp only [Fin.sum_univ_two, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
          Matrix.mul_neg] <;>
        noncomm_ring <;>
        simp [hEE, two_smul]
    rw [hmul]; ext ⟨a, i⟩ ⟨c, j⟩
    fin_cases a <;> fin_cases c <;>
      simp [block2, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
  have hPunit : IsUnit P.det := by
    refine isUnit_iff_exists_inv'.mpr ⟨Q.det, ?_⟩
    rw [← Matrix.det_mul, hQP, Matrix.det_one]
  have hPinv : P⁻¹ = Q := Matrix.inv_eq_left_inv hQP
  let J := (1 / 2 : ℝ) • block2 fun a b : Fin 2 ↦ match a, b with
    | 0, 0 => (2 : ℝ) • E + B + E⁻¹ * A * E⁻¹
    | 0, 1 => B - E⁻¹ * A * E⁻¹
    | 1, 0 => B - E⁻¹ * A * E⁻¹
    | 1, 1 => -((2 : ℝ) • E) + B + E⁻¹ * A * E⁻¹
  have hconj : P⁻¹ * M * P = J := by
    have hE2 : A * E⁻¹ * E⁻¹ * E = A * E⁻¹ := by
      rw [Matrix.mul_assoc (A * E⁻¹), hEE, Matrix.mul_one]
    have hEEB : E⁻¹ * (E * B) = B := by rw [← Matrix.mul_assoc, hEE, Matrix.one_mul]
    have hMP : M * P = block2 fun a b : Fin 2 ↦ match a, b with
        | 0, 0 => B + E | 0, 1 => B - E
        | 1, 0 => E * E + B * B + B * E + A * E⁻¹
        | 1, 1 => E * E + B * B - B * E - A * E⁻¹ := by
      dsimp only [M, P]
      rw [block2_mul]; congr 1; funext a c
      fin_cases a <;> fin_cases c <;> dsimp <;>
        simp only [Fin.sum_univ_two, Matrix.one_mul, Matrix.mul_one,
          Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, hE2, zero_add] <;>
        noncomm_ring
    rw [hPinv, Matrix.mul_assoc, hMP]
    dsimp only [Q, J]; rw [Matrix.smul_mul, block2_mul]; congr 1; congr 1; funext a c
    fin_cases a <;> fin_cases c <;> dsimp <;>
      simp only [Fin.sum_univ_two, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul,
        Matrix.mul_one] <;>
      noncomm_ring <;>
      simp only [hEE2, hEEB, two_smul] <;>
      abel
  have hJsym : J.IsSymm :=
    ((isSymm_block2_iff _).mpr fun a b ↦ by
      have hEAE : (E⁻¹ * A * E⁻¹)ᵀ = E⁻¹ * A * E⁻¹ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hE.eq, hA.eq,
          ← Matrix.mul_assoc]
      fin_cases a <;> fin_cases b <;> dsimp <;>
        simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
          Matrix.transpose_smul, hB.eq, hE.eq, hEAE]).smul (1 / 2 : ℝ)
  exact isRealDiagonalizable_of_conj_isSymm hPunit hconj hJsym

/-- Real diagonalizability of the $2K \times 2K$ upper-left block `sgFluxXJacTopLeft` under
$g > 0$ and $\mathcal{P}(\widehat{h}) > 0$. -/
theorem isRealDiagonalizable_sgFluxXJacTopLeft {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K : ℕ} {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    (sgFluxXJacTopLeft ρ φ g U).IsRealDiagonalizable := by
  have hinv : pceMulMatrix ρ φ (stateQx U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹ =
      hypMatA ρ φ g U * (hypMatE ρ φ g U)⁻¹ * (hypMatE ρ φ g U)⁻¹ := by
    rw [pceMulMatrix_height_inv_eq hg hPh, Matrix.mul_smul, ← Matrix.smul_mul, ← hypMatA_def,
      Matrix.mul_assoc]
  have heq : sgFluxXJacTopLeft ρ φ g U = block2 fun a b : Fin 2 ↦ match a, b with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => hypMatE ρ φ g U * hypMatE ρ φ g U -
          hypMatA ρ φ g U * (hypMatE ρ φ g U)⁻¹ * (hypMatE ρ φ g U)⁻¹ * hypMatB ρ φ U
      | 1, 1 => hypMatA ρ φ g U * (hypMatE ρ φ g U)⁻¹ * (hypMatE ρ φ g U)⁻¹ + hypMatB ρ φ U := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [sgFluxXJacTopLeft_def, block2]; dsimp only
    rw [← hypMatE_mul_self hg hPh, hinv, ← hypMatB_def]
    fin_cases a <;> fin_cases b <;> rfl
  rw [heq]
  exact isRealDiagonalizable_block2_wave (isSymm_hypMatA ρ φ g U) (isSymm_hypMatB ρ φ U)
    (isSymm_hypMatE ρ φ g U) (isUnit_hypMatE_det hg hPh)

/-- Real diagonalizability of the $2K \times 2K$ corner block `sgFluxYJacCorner` under
$g > 0$ and $\mathcal{P}(\widehat{h}) > 0$. -/
theorem isRealDiagonalizable_sgFluxYJacCorner {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K : ℕ} {φ : Fin K → Ω → ℝ} {g : ℝ} {U : Fin 3 × Fin K → ℝ} (hg : 0 < g)
    (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    (sgFluxYJacCorner ρ φ g U).IsRealDiagonalizable := by
  have hinv : pceMulMatrix ρ φ (stateQy U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹ =
      hypMatC ρ φ g U * (hypMatE ρ φ g U)⁻¹ * (hypMatE ρ φ g U)⁻¹ := by
    rw [pceMulMatrix_height_inv_eq hg hPh, Matrix.mul_smul, ← Matrix.smul_mul, ← hypMatC_def,
      Matrix.mul_assoc]
  have heq : sgFluxYJacCorner ρ φ g U = block2 fun a b : Fin 2 ↦ match a, b with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => hypMatE ρ φ g U * hypMatE ρ φ g U -
          hypMatC ρ φ g U * (hypMatE ρ φ g U)⁻¹ * (hypMatE ρ φ g U)⁻¹ * hypMatD ρ φ U
      | 1, 1 => hypMatC ρ φ g U * (hypMatE ρ φ g U)⁻¹ * (hypMatE ρ φ g U)⁻¹ + hypMatD ρ φ U := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [sgFluxYJacCorner_def, block2]; dsimp only
    rw [← hypMatE_mul_self hg hPh, hinv, ← hypMatD_def]
    fin_cases a <;> fin_cases b <;> rfl
  rw [heq]
  exact isRealDiagonalizable_block2_wave (isSymm_hypMatC ρ φ g U) (isSymm_hypMatD ρ φ U)
    (isSymm_hypMatE ρ φ g U) (isUnit_hypMatE_det hg hPh)

/-- Real diagonalizability of the $K \times K$ decoupled block
$\mathcal{P}(\widehat{q}) \mathcal{P}(\widehat{h})^{-1}$ whenever
$\mathcal{P}(\widehat{h}) > 0$. -/
theorem isRealDiagonalizable_pceMulMatrix_mul_inv {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K : ℕ} (φ : Fin K → Ω → ℝ) {h q : Fin K → ℝ} (hPh : (pceMulMatrix ρ φ h).PosDef) :
    (pceMulMatrix ρ φ q * (pceMulMatrix ρ φ h)⁻¹).IsRealDiagonalizable := by
  let S : Matrix (Fin K) (Fin K) ℝ := CFC.sqrt (pceMulMatrix ρ φ h)
  have hS_unit : IsUnit S.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact hPh.isStrictlyPositive.isUnit_cfcSqrt _
  have hS_sym : S.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).isHermitian.eq
  have hSS : S * S = pceMulMatrix ρ φ h := CFC.sqrt_mul_sqrt_self _ hPh.posSemidef.nonneg
  have hPh_inv : (pceMulMatrix ρ φ h)⁻¹ = S⁻¹ * S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← hSS, Matrix.mul_assoc S S, ← Matrix.mul_assoc S S⁻¹ S⁻¹,
      Matrix.mul_nonsing_inv S hS_unit, Matrix.one_mul, Matrix.mul_nonsing_inv S hS_unit]
  have hconj : S⁻¹ * (pceMulMatrix ρ φ q * (pceMulMatrix ρ φ h)⁻¹) * S =
      S⁻¹ * pceMulMatrix ρ φ q * S⁻¹ := by
    calc S⁻¹ * (pceMulMatrix ρ φ q * (pceMulMatrix ρ φ h)⁻¹) * S
        = S⁻¹ * (pceMulMatrix ρ φ q * (S⁻¹ * (S⁻¹ * S))) := by
            rw [hPh_inv]; simp only [Matrix.mul_assoc]
      _ = S⁻¹ * pceMulMatrix ρ φ q * S⁻¹ := by
            rw [Matrix.nonsing_inv_mul S hS_unit, Matrix.mul_one, Matrix.mul_assoc]
  have hsym : (S⁻¹ * pceMulMatrix ρ φ q * S⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv, hS_sym.eq, (isSymm_pceMulMatrix ρ φ q).eq,
      ← Matrix.mul_assoc]
  exact isRealDiagonalizable_of_conj_isSymm hS_unit hconj hsym

/-- Automatic minimum real eigenvalue decoupling for `sgFluxXJac` (Remark 2.1) when $K > 0$,
$g > 0$, and $\mathcal{P}(\widehat{h}) > 0$. -/
theorem minRealEigenvalue_sgFluxXJac_eq_min_of_posDef {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} {K : ℕ} [NeZero K] (φ : Fin K → Ω → ℝ) {g : ℝ} (hg : 0 < g)
    {U : Fin 3 × Fin K → ℝ} (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    minRealEigenvalue (sgFluxXJac ρ φ g U) = min (minRealEigenvalue (sgFluxXJacTopLeft ρ φ g U))
      (minRealEigenvalue (pceMulMatrix ρ φ (stateQx U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹)) :=
  minRealEigenvalue_sgFluxXJac_eq_min ρ φ g U
    (spectrum_nonempty_of_isRealDiagonalizable (isRealDiagonalizable_sgFluxXJacTopLeft hg hPh))
    (spectrum_nonempty_of_isRealDiagonalizable (isRealDiagonalizable_pceMulMatrix_mul_inv φ hPh))

/-- Automatic maximum real eigenvalue decoupling for `sgFluxXJac` (Remark 2.1) when $K > 0$,
$g > 0$, and $\mathcal{P}(\widehat{h}) > 0$. -/
theorem maxRealEigenvalue_sgFluxXJac_eq_max_of_posDef {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} {K : ℕ} [NeZero K] (φ : Fin K → Ω → ℝ) {g : ℝ} (hg : 0 < g)
    {U : Fin 3 × Fin K → ℝ} (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    maxRealEigenvalue (sgFluxXJac ρ φ g U) = max (maxRealEigenvalue (sgFluxXJacTopLeft ρ φ g U))
      (maxRealEigenvalue (pceMulMatrix ρ φ (stateQx U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹)) :=
  maxRealEigenvalue_sgFluxXJac_eq_max ρ φ g U
    (spectrum_nonempty_of_isRealDiagonalizable (isRealDiagonalizable_sgFluxXJacTopLeft hg hPh))
    (spectrum_nonempty_of_isRealDiagonalizable (isRealDiagonalizable_pceMulMatrix_mul_inv φ hPh))

/-- Automatic minimum real eigenvalue decoupling for `sgFluxYJac` (Remark 2.1) when $K > 0$,
$g > 0$, and $\mathcal{P}(\widehat{h}) > 0$. -/
theorem minRealEigenvalue_sgFluxYJac_eq_min_of_posDef {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} {K : ℕ} [NeZero K] (φ : Fin K → Ω → ℝ) {g : ℝ} (hg : 0 < g)
    {U : Fin 3 × Fin K → ℝ} (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    minRealEigenvalue (sgFluxYJac ρ φ g U) = min (minRealEigenvalue (sgFluxYJacCorner ρ φ g U))
      (minRealEigenvalue (pceMulMatrix ρ φ (stateQy U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹)) :=
  minRealEigenvalue_sgFluxYJac_eq_min ρ φ g U
    (spectrum_nonempty_of_isRealDiagonalizable (isRealDiagonalizable_sgFluxYJacCorner hg hPh))
    (spectrum_nonempty_of_isRealDiagonalizable (isRealDiagonalizable_pceMulMatrix_mul_inv φ hPh))

/-- Automatic maximum real eigenvalue decoupling for `sgFluxYJac` (Remark 2.1) when $K > 0$,
$g > 0$, and $\mathcal{P}(\widehat{h}) > 0$. -/
theorem maxRealEigenvalue_sgFluxYJac_eq_max_of_posDef {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} {K : ℕ} [NeZero K] (φ : Fin K → Ω → ℝ) {g : ℝ} (hg : 0 < g)
    {U : Fin 3 × Fin K → ℝ} (hPh : (pceMulMatrix ρ φ (stateHeight U)).PosDef) :
    maxRealEigenvalue (sgFluxYJac ρ φ g U) = max (maxRealEigenvalue (sgFluxYJacCorner ρ φ g U))
      (maxRealEigenvalue (pceMulMatrix ρ φ (stateQy U) * (pceMulMatrix ρ φ (stateHeight U))⁻¹)) :=
  maxRealEigenvalue_sgFluxYJac_eq_max ρ φ g U
    (spectrum_nonempty_of_isRealDiagonalizable (isRealDiagonalizable_sgFluxYJacCorner hg hPh))
    (spectrum_nonempty_of_isRealDiagonalizable (isRealDiagonalizable_pceMulMatrix_mul_inv φ hPh))

end SubmatrixSpectralDecoupling

end Papers.arxiv_2104_11268
