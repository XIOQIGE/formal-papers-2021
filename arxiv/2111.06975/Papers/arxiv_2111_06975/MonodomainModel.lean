module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos A. Mountris, Leiting Dong, Yue
   Guan, Satya N. Atluri, Esther Pueyo, "Meshfree implementation of the cardiac monodomain model
   through the Fragile Points Method", arXiv:2111.06975, https://arxiv.org/abs/2111.06975.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Cardiac Monodomain Model, Fiber Diffusion Tensor, and Operator Splitting

Formalizes the continuous and semidiscrete cardiac monodomain framework from Section 2.1 of
Mountris, Dong, Guan, Atluri, and Pueyo (*Meshfree implementation of the cardiac monodomain model
through the Fragile Points Method*, `arXiv:2111.06975`, `main.tex`),
under standard Lean axioms.

## Main declarations

- **Anisotropic cardiac fiber diffusion tensor**: `fiberDiffusionMap`, `fiberDiffusionCLM`,
  `fiberDiffusionMatrix`, `toEuclideanLin_fiberDiffusionMatrix_eq`,
  `fiberDiffusionMatrix_isSymm`, `inner_fiberDiffusionMap_comm`, `fiberDiffusionMap_self`,
  `fiberDiffusionMap_orthogonal`, `inner_fiberDiffusionMap_self`, `diagonalMean`,
  `trace_fiberDiffusionMatrix`, `diagonalMean_fiberDiffusionMatrix`,
  `diagonalMean_fiberDiffusionMatrix_of_norm_eq_one`, `fiberDiffusionMap_quadratic_bounds`,
  `posDef_fiberDiffusionMatrix`, `not_pos_fiberDiffusionMap_of_nonpos`,
  `not_posDef_fiberDiffusionMatrix_of_nonpos`, `eigenvalues₀_fiberDiffusionMatrix_of_norm_eq_one`,
  `spectrum_fiberDiffusionMatrix_of_norm_eq_one`.
- **Cardiac monodomain PDE and Neumann boundary condition**: `monodomainFlux`, `spatialDiv`,
  `spatialDiv_smul`, `IsMonodomainClassicalSolution`, `IsMonodomainNormalizedSolution`,
  `isMonodomainClassicalSolution_normalized_iff`, `isMonodomainClassicalSolution_const`,
  `polyhedronOutNormal`, `setIntegral_openPolyhedron_spatialDiv_monodomainFlux_eq_zero`,
  `setIntegral_openPolyhedron_mul_spatialDiv_monodomainFlux_eq`,
  `hasDerivAt_totalPotential_openPolyhedron`, `hasDerivAt_energy_openPolyhedron`,
  `energy_dissipative_openPolyhedron`, and `cosineModeSolution`.
- **Decoupled reaction–diffusion operator splitting**: `IsReactionFlow`,
  `isReactionFlow_ofBounded`, `isReactionFlow_unique_ofBounded`, `godunovStep`,
  `strangSplitStep`, `monodomain_godunov_global_error_le`, `monodomain_strang_global_error_le`,
  `semidiscreteDiffusionMatrix`, `semidiscreteDiffusionOp`, `semidiscreteDiffusionOp_ode`,
  `semidiscrete_godunov_global_convergence`, `semidiscrete_strang_global_convergence`.
- **2D and 3D cardiac benchmark tensor witnesses**: `ventricular2DFiber`,
  `ventricular2DDiffusionMatrix`, `ventricular2DDiffusionMatrix_posDef`,
  `ventricular2DDiffusionMatrix_eigenvalues₀`, `cuboid3DFiber`, `cuboid3DDiffusionMatrix`,
  `cuboid3DDiffusionMatrix_posDef`, `cuboid3DDiffusionMatrix_eigenvalues₀`.

## Source correspondence

- `main.tex`:
  - Section 2.1, Eq. `eq:monodomain`: `monodomainFlux`, `spatialDiv`,
    `IsMonodomainClassicalSolution`, `IsMonodomainNormalizedSolution`,
    `isMonodomainClassicalSolution_normalized_iff`, `isMonodomainClassicalSolution_const`,
    `hasDerivAt_totalPotential_openPolyhedron`, `hasDerivAt_energy_openPolyhedron`.
  - Section 2.1, Eq. `eq:diffusion_tensor`: `fiberDiffusionMap`, `fiberDiffusionMatrix`,
    `toEuclideanLin_fiberDiffusionMatrix_eq`, `fiberDiffusionMatrix_isSymm`,
    `fiberDiffusionMap_self`, `fiberDiffusionMap_orthogonal`, `inner_fiberDiffusionMap_self`,
    `fiberDiffusionMap_quadratic_bounds`, `posDef_fiberDiffusionMatrix`,
    `eigenvalues₀_fiberDiffusionMatrix_of_norm_eq_one`.
  - Section 2.3, Eq. `eq:eta` (diagonal mean conductivity): `diagonalMean`,
    `diagonalMean_fiberDiffusionMatrix`, `diagonalMean_fiberDiffusionMatrix_of_norm_eq_one`.
  - Section 2.1, Eq. `eq:monodomain_decoupled`, and Section 2.4, Eq. `eq:fpm_matrixform`:
    `IsReactionFlow`, `godunovStep`, `strangSplitStep`, `monodomain_godunov_global_error_le`,
    `monodomain_strang_global_error_le`, `semidiscreteDiffusionOp`,
    `semidiscreteDiffusionOp_ode`, `semidiscrete_godunov_global_convergence`,
    `semidiscrete_strang_global_convergence`.
  - Section 3.1 (2D ventricular tissue) & Section 3.3 (3D cuboid):
    `ventricular2DDiffusionMatrix`, `cuboid3DDiffusionMatrix`.

## Formalization Notes

None for Section 2.1.
-/

@[expose] public section

noncomputable section

open Bornology InnerProductSpace Matrix MeasureTheory Metric Module Set TauCeti
  TauCeti.Semigroups
open scoped ComplexOrder ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_06975

/-! ## 1. Anisotropic Cardiac Fiber Diffusion Tensor -/

section FiberDiffusionTensor

variable {d : ℕ}

/-- Linear operator of the cardiac fiber diffusion tensor
`D v = d₀ ((1 - ρ) ⟪f, v⟫ f + ρ v)` on `EuclideanSpace ℝ (Fin d)`. -/
def fiberDiffusionMap (d₀ ρ : ℝ) (f : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := d₀ • ((1 - ρ) • (⟪f, v⟫_ℝ • f) + ρ • v)
  map_add' u v := by simp only [inner_add_right, add_smul, smul_add]; module
  map_smul' c v := by simp only [real_inner_smul_right, RingHom.id_apply]; module

/-- Definitional unfolding of `fiberDiffusionMap`. -/
lemma fiberDiffusionMap_def (d₀ ρ : ℝ) (f v : EuclideanSpace ℝ (Fin d)) :
    fiberDiffusionMap d₀ ρ f v = d₀ • ((1 - ρ) • (⟪f, v⟫_ℝ • f) + ρ • v) := rfl

/-- Evaluation formula for `fiberDiffusionMap`. -/
@[simp, grind =]
lemma fiberDiffusionMap_apply (d₀ ρ : ℝ) (f v : EuclideanSpace ℝ (Fin d)) :
    fiberDiffusionMap d₀ ρ f v = d₀ • ((1 - ρ) • (⟪f, v⟫_ℝ • f) + ρ • v) := rfl

/-- Continuous linear map of the cardiac fiber diffusion tensor on `EuclideanSpace ℝ (Fin d)`. -/
def fiberDiffusionCLM (d₀ ρ : ℝ) (f : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (fiberDiffusionMap d₀ ρ f).toContinuousLinearMap

/-- Evaluation formula for `fiberDiffusionCLM`. -/
@[simp, grind =]
lemma fiberDiffusionCLM_apply (d₀ ρ : ℝ) (f v : EuclideanSpace ℝ (Fin d)) :
    fiberDiffusionCLM d₀ ρ f v = fiberDiffusionMap d₀ ρ f v := rfl

/-- Matrix representation `d₀ • ((1 - ρ) • (f ⊗ f) + ρ • I)` of the cardiac fiber diffusion
tensor on `Fin d`. -/
def fiberDiffusionMatrix (d₀ ρ : ℝ) (f : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  d₀ • ((1 - ρ) • Matrix.of (fun i j ↦ f i * f j) + ρ • 1)

/-- Definitional unfolding of `fiberDiffusionMatrix`. -/
lemma fiberDiffusionMatrix_def (d₀ ρ : ℝ) (f : Fin d → ℝ) :
    fiberDiffusionMatrix d₀ ρ f = d₀ • ((1 - ρ) • Matrix.of (fun i j ↦ f i * f j) + ρ • 1) :=
  rfl

/-- Entrywise formula for `fiberDiffusionMatrix`. -/
@[simp, grind =]
lemma fiberDiffusionMatrix_apply (d₀ ρ : ℝ) (f : Fin d → ℝ) (i j : Fin d) :
    fiberDiffusionMatrix d₀ ρ f i j =
      d₀ * ((1 - ρ) * (f i * f j) + ρ * (if i = j then 1 else 0)) := by
  simp [fiberDiffusionMatrix_def, Matrix.one_apply]

/-- The Euclidean linear map induced by `fiberDiffusionMatrix d₀ ρ f` agrees with
`fiberDiffusionMap d₀ ρ (WithLp.toLp 2 f)`. -/
theorem toEuclideanLin_fiberDiffusionMatrix_eq (d₀ ρ : ℝ) (f : Fin d → ℝ) :
    (fiberDiffusionMatrix d₀ ρ f).toEuclideanLin =
      fiberDiffusionMap d₀ ρ (WithLp.toLp 2 f) := by
  ext v i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    fiberDiffusionMap_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, fiberDiffusionMatrix_apply]
  have h1 : ∑ j : Fin d, (1 - ρ) * (f i * f j) * v j =
      (1 - ρ) * ((∑ j : Fin d, v j * f j) * f i) := by
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j : Fin d, ρ * (if i = j then (1 : ℝ) else 0) * v j = ρ * v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij; simp [hij.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  calc ∑ j : Fin d, d₀ * ((1 - ρ) * (f i * f j) + ρ * (if i = j then 1 else 0)) * v j
      = d₀ * (∑ j : Fin d, ((1 - ρ) * (f i * f j) * v j +
          ρ * (if i = j then (1 : ℝ) else 0) * v j)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = d₀ * ((1 - ρ) * ((∑ j : Fin d, v j * f j) * f i) + ρ * v i) := by
        rw [Finset.sum_add_distrib, h1, h2]

/-- Variant of `toEuclideanLin_fiberDiffusionMatrix_eq` taking `f : EuclideanSpace ℝ (Fin d)`. -/
theorem toEuclideanLin_fiberDiffusionMatrix_ofLp_eq (d₀ ρ : ℝ) (f : EuclideanSpace ℝ (Fin d)) :
    (fiberDiffusionMatrix d₀ ρ (WithLp.ofLp f)).toEuclideanLin = fiberDiffusionMap d₀ ρ f := by
  simpa using toEuclideanLin_fiberDiffusionMatrix_eq d₀ ρ (WithLp.ofLp f)

/-- Symmetry of the cardiac fiber diffusion matrix `fiberDiffusionMatrix d₀ ρ f`. -/
theorem fiberDiffusionMatrix_isSymm (d₀ ρ : ℝ) (f : Fin d → ℝ) :
    (fiberDiffusionMatrix d₀ ρ f).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, mul_comm, eq_comm]

/-- Hermiticity of the real cardiac fiber diffusion matrix `fiberDiffusionMatrix d₀ ρ f`. -/
theorem fiberDiffusionMatrix_isHermitian (d₀ ρ : ℝ) (f : Fin d → ℝ) :
    (fiberDiffusionMatrix d₀ ρ f).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (fiberDiffusionMatrix_isSymm d₀ ρ f)

/-- Self-adjointness of `fiberDiffusionMap d₀ ρ f` with respect to the Euclidean inner product. -/
theorem inner_fiberDiffusionMap_comm (d₀ ρ : ℝ) (f u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, fiberDiffusionMap d₀ ρ f v⟫_ℝ = ⟪fiberDiffusionMap d₀ ρ f u, v⟫_ℝ := by
  simp only [fiberDiffusionMap_apply, inner_smul_right, inner_smul_left, inner_add_right,
    inner_add_left, conj_trivial]
  rw [real_inner_comm u f]; ring

/-- `fiberDiffusionMap d₀ ρ f` is a symmetric linear endomorphism. -/
theorem isSymmetric_fiberDiffusionMap (d₀ ρ : ℝ) (f : EuclideanSpace ℝ (Fin d)) :
    (fiberDiffusionMap d₀ ρ f).IsSymmetric :=
  fun u v ↦ (inner_fiberDiffusionMap_comm d₀ ρ f u v).symm

/-- Action of `fiberDiffusionMap d₀ ρ f` along the fiber direction `f` in terms of `‖f‖^2`. -/
theorem fiberDiffusionMap_self_general (d₀ ρ : ℝ) (f : EuclideanSpace ℝ (Fin d)) :
    fiberDiffusionMap d₀ ρ f f = (d₀ * ((1 - ρ) * ‖f‖ ^ 2 + ρ)) • f := by
  simp only [fiberDiffusionMap_apply, real_inner_self_eq_norm_sq, smul_smul]
  rw [← add_smul, smul_smul]

/-- Action of `fiberDiffusionMap d₀ ρ f` along a unit fiber vector `f`: `D f = d₀ f`. -/
theorem fiberDiffusionMap_self (d₀ ρ : ℝ) {f : EuclideanSpace ℝ (Fin d)} (hf : ‖f‖ = 1) :
    fiberDiffusionMap d₀ ρ f f = d₀ • f := by
  rw [fiberDiffusionMap_self_general, hf]; ring_nf

/-- Action of `fiberDiffusionMap d₀ ρ f` on vectors orthogonal to `f`: `D v = (d₀ ρ) v`. -/
theorem fiberDiffusionMap_orthogonal (d₀ ρ : ℝ) {f v : EuclideanSpace ℝ (Fin d)}
    (hv : ⟪f, v⟫_ℝ = 0) : fiberDiffusionMap d₀ ρ f v = (d₀ * ρ) • v := by
  simp [fiberDiffusionMap_apply, hv, smul_smul]

/-- Quadratic form identity for `fiberDiffusionMap d₀ ρ f`:
`⟪v, D v⟫ = d₀ ((1 - ρ) ⟪f, v⟫^2 + ρ ‖v‖^2)`. -/
theorem inner_fiberDiffusionMap_self (d₀ ρ : ℝ) (f v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, fiberDiffusionMap d₀ ρ f v⟫_ℝ = d₀ * ((1 - ρ) * ⟪f, v⟫_ℝ ^ 2 + ρ * ‖v‖ ^ 2) := by
  simp only [fiberDiffusionMap_apply, inner_smul_right, inner_add_right,
    real_inner_comm v f, real_inner_self_eq_norm_sq]
  ring

/-- Quadratic form identity for `fiberDiffusionMatrix d₀ ρ f`:
`v ⬝ᵥ (D *ᵥ v) = d₀ ((1 - ρ) (f ⬝ᵥ v)^2 + ρ (v ⬝ᵥ v))`. -/
theorem dotProduct_mulVec_fiberDiffusionMatrix (d₀ ρ : ℝ) (f v : Fin d → ℝ) :
    v ⬝ᵥ (fiberDiffusionMatrix d₀ ρ f *ᵥ v) = d₀ * ((1 - ρ) * (f ⬝ᵥ v) ^ 2 + ρ * (v ⬝ᵥ v)) := by
  have h := inner_fiberDiffusionMap_self d₀ ρ (WithLp.toLp 2 f) (WithLp.toLp 2 v)
  rw [← toEuclideanLin_fiberDiffusionMatrix_eq] at h
  have hlhs : ⟪WithLp.toLp 2 v, (fiberDiffusionMatrix d₀ ρ f).toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ =
      v ⬝ᵥ (fiberDiffusionMatrix d₀ ρ f *ᵥ v) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
  have hfv : ⟪WithLp.toLp 2 f, WithLp.toLp 2 v⟫_ℝ = f ⬝ᵥ v := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hvv : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  rw [hlhs, hfv, hvv] at h; exact h

/-- Mean value of the diagonal entries of a `d × d` matrix, `(∑ i, D i i) / d` (the per-cell
conductivity scalar entering the FPM penalty parameter). -/
def diagonalMean (D : Matrix (Fin d) (Fin d) ℝ) : ℝ := (∑ i : Fin d, D i i) / d

/-- Definitional unfolding of `diagonalMean`. -/
lemma diagonalMean_def (D : Matrix (Fin d) (Fin d) ℝ) :
    diagonalMean D = (∑ i : Fin d, D i i) / d := rfl

/-- `diagonalMean D` equals `D.trace / d`. -/
lemma diagonalMean_eq_trace_div (D : Matrix (Fin d) (Fin d) ℝ) : diagonalMean D = D.trace / d := rfl

/-- Trace of the fiber diffusion matrix: `tr(D) = d₀ ((1 - ρ) ‖f‖^2 + d ρ)`. -/
theorem trace_fiberDiffusionMatrix (d₀ ρ : ℝ) (f : Fin d → ℝ) :
    (fiberDiffusionMatrix d₀ ρ f).trace = d₀ * ((1 - ρ) * ‖WithLp.toLp 2 f‖ ^ 2 + d * ρ) := by
  simp only [Matrix.trace, Matrix.diag_apply, fiberDiffusionMatrix_apply, ↓reduceIte, mul_one]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, EuclideanSpace.real_norm_sq_eq]
  simp [sq]

/-- Mean diagonal entry of `fiberDiffusionMatrix d₀ ρ f` for positive dimension `0 < d`:
`diagonalMean D = d₀ ((1 - ρ) ‖f‖^2 / d + ρ)`. -/
theorem diagonalMean_fiberDiffusionMatrix (hd : 0 < d) (d₀ ρ : ℝ) (f : Fin d → ℝ) :
    diagonalMean (fiberDiffusionMatrix d₀ ρ f) =
      d₀ * ((1 - ρ) * ‖WithLp.toLp 2 f‖ ^ 2 / d + ρ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [diagonalMean_eq_trace_div, trace_fiberDiffusionMatrix]
  field_simp [hd_ne]

/-- For any unit fiber direction `‖f‖ = 1`, `diagonalMean (fiberDiffusionMatrix d₀ ρ f)` is
independent of `f` and equals `d₀ (1 + (d - 1) ρ) / d`. -/
theorem diagonalMean_fiberDiffusionMatrix_of_norm_eq_one (d₀ ρ : ℝ) {f : Fin d → ℝ}
    (hf : ‖WithLp.toLp 2 f‖ = 1) :
    diagonalMean (fiberDiffusionMatrix d₀ ρ f) = d₀ * (1 + ((d : ℝ) - 1) * ρ) / d := by
  have hd : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd_eq
    have h0 : ‖WithLp.toLp 2 f‖ = 0 := by simp [EuclideanSpace.norm_eq]
    linarith
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [diagonalMean_fiberDiffusionMatrix hd d₀ ρ f, hf]; field_simp [hd_ne]; ring

/-- Uniform ellipticity bounds for `fiberDiffusionMap d₀ ρ f` when `0 ≤ d₀`, `ρ ≤ 1`, and
`‖f‖ ≤ 1`: `d₀ ρ ‖v‖^2 ≤ ⟪v, D v⟫ ≤ d₀ ‖v‖^2`. -/
theorem fiberDiffusionMap_quadratic_bounds {d₀ ρ : ℝ} (hd₀ : 0 ≤ d₀) (hρ₁ : ρ ≤ 1)
    {f : EuclideanSpace ℝ (Fin d)} (hf : ‖f‖ ≤ 1) (v : EuclideanSpace ℝ (Fin d)) :
    d₀ * ρ * ‖v‖ ^ 2 ≤ ⟪v, fiberDiffusionMap d₀ ρ f v⟫_ℝ ∧
      ⟪v, fiberDiffusionMap d₀ ρ f v⟫_ℝ ≤ d₀ * ‖v‖ ^ 2 := by
  rw [inner_fiberDiffusionMap_self]
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
  have hcs : ⟪f, v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hle : |⟪f, v⟫_ℝ| ≤ ‖v‖ :=
      (abs_real_inner_le_norm f v).trans (by simpa using mul_le_of_le_one_left (norm_nonneg v) hf)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
  refine ⟨?_, ?_⟩
  · have hlow : ρ * ‖v‖ ^ 2 ≤ (1 - ρ) * ⟪f, v⟫_ℝ ^ 2 + ρ * ‖v‖ ^ 2 :=
      le_add_of_nonneg_left (mul_nonneg h1ρ (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left hlow hd₀).trans_eq' (by ring)
  · have hup : (1 - ρ) * ⟪f, v⟫_ℝ ^ 2 + ρ * ‖v‖ ^ 2 ≤ (1 - ρ) * ‖v‖ ^ 2 + ρ * ‖v‖ ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hcs h1ρ) le_rfl
    exact (mul_le_mul_of_nonneg_left hup hd₀).trans_eq (by ring)

/-- Strict positive definiteness of `fiberDiffusionMatrix d₀ ρ f` whenever `0 < d₀`, `0 < ρ`, and
`ρ ≤ 1`. -/
theorem posDef_fiberDiffusionMatrix {d₀ ρ : ℝ} (hd₀ : 0 < d₀) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (f : Fin d → ℝ) : (fiberDiffusionMatrix d₀ ρ f).PosDef := by
  have hrank : ((1 - ρ) • Matrix.of (fun i j ↦ f i * f j)).PosSemidef := by
    have hvec : Matrix.of (fun i j ↦ f i * f j) = Matrix.vecMulVec f (star f) := by
      ext i j; simp [Matrix.vecMulVec_apply]
    rw [hvec]; exact (Matrix.posSemidef_vecMulVec_self_star f).smul (sub_nonneg.mpr hρ₁)
  have hid : (ρ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hρ₀
  simpa only [fiberDiffusionMatrix_def] using (hid.posSemidef_add hrank).smul hd₀

/-- Strict quadratic positivity of `fiberDiffusionMap d₀ ρ f` on nonzero vectors when `0 < d₀`,
`0 < ρ`, and `ρ ≤ 1`. -/
theorem inner_fiberDiffusionMap_pos {d₀ ρ : ℝ} (hd₀ : 0 < d₀) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (f : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < ⟪v, fiberDiffusionMap d₀ ρ f v⟫_ℝ := by
  rw [inner_fiberDiffusionMap_self]
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hv)
  have hterm : 0 ≤ (1 - ρ) * ⟪f, v⟫_ℝ ^ 2 := mul_nonneg (sub_nonneg.mpr hρ₁) (sq_nonneg _)
  exact mul_pos hd₀ (add_pos_of_nonneg_of_pos hterm (mul_pos hρ₀ hv2))

/-- In dimension `d ≥ 2`, if `0 < d₀` and `ρ ≤ 0`, then `fiberDiffusionMap d₀ ρ f` fails to be
strictly positive along vectors orthogonal to `f`. -/
theorem not_pos_fiberDiffusionMap_of_nonpos (hd : 2 ≤ d) {d₀ ρ : ℝ} (hd₀ : 0 < d₀) (hρ : ρ ≤ 0)
    (f : EuclideanSpace ℝ (Fin d)) :
    ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧ ⟪v, fiberDiffusionMap d₀ ρ f v⟫_ℝ ≤ 0 := by
  have hsum : finrank ℝ (ℝ ∙ f) + finrank ℝ (ℝ ∙ f)ᗮ = d := by
    rw [Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
  have hspan : finrank ℝ (ℝ ∙ f) ≤ 1 := by
    by_cases hf : f = 0
    · rw [hf, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; exact zero_le_one
    · rw [finrank_span_singleton hf]
  have horth_pos : 0 < finrank ℝ (ℝ ∙ f)ᗮ := by omega
  have horth_ne : (ℝ ∙ f)ᗮ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at horth_pos; exact Nat.lt_irrefl 0 horth_pos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hinner : ⟪f, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_mem
  refine ⟨v, hv_ne, ?_⟩
  rw [inner_fiberDiffusionMap_self, hinner]
  have hnonpos : ρ * ‖v‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hρ (sq_nonneg _)
  simpa using mul_nonpos_of_nonneg_of_nonpos hd₀.le hnonpos

/-- In dimension `d ≥ 2`, if `0 < d₀` and `ρ ≤ 0`, then `fiberDiffusionMatrix d₀ ρ f` is not
positive definite. -/
theorem not_posDef_fiberDiffusionMatrix_of_nonpos (hd : 2 ≤ d) {d₀ ρ : ℝ} (hd₀ : 0 < d₀)
    (hρ : ρ ≤ 0) (f : Fin d → ℝ) : ¬ (fiberDiffusionMatrix d₀ ρ f).PosDef := by
  intro hpos
  obtain ⟨v, hv_ne, hv_le⟩ := not_pos_fiberDiffusionMap_of_nonpos hd hd₀ hρ (WithLp.toLp 2 f)
  have hv_ofLp : WithLp.ofLp v ≠ 0 := fun h0 ↦ hv_ne (WithLp.ofLp_injective 2 h0)
  have hquad : 0 < star (WithLp.ofLp v) ⬝ᵥ (fiberDiffusionMatrix d₀ ρ f *ᵥ WithLp.ofLp v) :=
    hpos.dotProduct_mulVec_pos hv_ofLp
  have h1 := dotProduct_mulVec_fiberDiffusionMatrix d₀ ρ f (WithLp.ofLp v)
  have h2 := inner_fiberDiffusionMap_self d₀ ρ (WithLp.toLp 2 f) v
  have hfv : f ⬝ᵥ WithLp.ofLp v = ⟪WithLp.toLp 2 f, v⟫_ℝ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hvv : WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  rw [hfv, hvv, ← h2] at h1
  rw [star_trivial, h1] at hquad
  linarith

/-- Characteristic polynomial of `fiberDiffusionMatrix d₀ ρ f` for any unit fiber vector
`‖f‖ = 1`: equals that of `diag(d₀, d₀ ρ, ..., d₀ ρ)`. -/
theorem charpoly_fiberDiffusionMatrix_of_norm_eq_one (d₀ ρ : ℝ) {f : Fin d → ℝ}
    (hf : ‖WithLp.toLp 2 f‖ = 1) :
    (fiberDiffusionMatrix d₀ ρ f).charpoly =
      (Matrix.diagonal (fun i : Fin d ↦ if (i : ℕ) = 0 then d₀ else d₀ * ρ)).charpoly := by
  classical
  have hd : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd_eq
    have h0 : ‖WithLp.toLp 2 f‖ = 0 := by simp [EuclideanSpace.norm_eq]
    linarith
  let fE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 f
  let i0 : Fin d := ⟨0, hd⟩
  have horth_sub : Orthonormal ℝ (({i0} : Set (Fin d)).domRestrict (fun _ : Fin d ↦ fE)) := by
    rw [orthonormal_iff_ite]; intro a b
    have hab : a = b := Subtype.ext (a.2.trans b.2.symm)
    subst hab; simp [fE, hf]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin d)) horth_sub
  have hb0 : b i0 = fE := hb i0 rfl
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := fiberDiffusionMap d₀ ρ fE
  have hT_mat : LinearMap.toMatrix b.toBasis b.toBasis T =
      Matrix.diagonal (fun i : Fin d ↦ if (i : ℕ) = 0 then d₀ else d₀ * ρ) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply]
    by_cases hj : j = i0
    · subst hj
      have hself : fiberDiffusionMap d₀ ρ fE fE = d₀ • fE := fiberDiffusionMap_self d₀ ρ hf
      change ⟪b i, fiberDiffusionMap d₀ ρ fE (b i0)⟫_ℝ = _
      rw [hb0, hself, ← hb0, inner_smul_right, b.inner_eq_ite]
      by_cases hi0 : i = i0
      · subst hi0; simp [i0]
      · simp [hi0]
    · have horth_j : ⟪fE, b j⟫_ℝ = 0 := by rw [← hb0]; exact b.inner_eq_zero (Ne.symm hj)
      change ⟪b i, fiberDiffusionMap d₀ ρ fE (b j)⟫_ℝ = _
      rw [fiberDiffusionMap_orthogonal d₀ ρ horth_j, inner_smul_right, b.inner_eq_ite]
      have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
      by_cases hij : i = j
      · subst hij; simp [hj0]
      · simp [hij]
  have hT_std : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis T = fiberDiffusionMatrix d₀ ρ f := by
    dsimp only [T]
    rw [← toEuclideanLin_fiberDiffusionMatrix_eq d₀ ρ f,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  rw [← hT_std, LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix T b.toBasis, hT_mat]

/-- Decreasing-order eigenvalues of `fiberDiffusionMatrix d₀ ρ f` when `0 ≤ d₀`, `ρ ≤ 1`, and
`‖f‖ = 1`: `λ₀ = d₀` and `λᵢ = d₀ ρ` for `i ≥ 1`. -/
theorem eigenvalues₀_fiberDiffusionMatrix_of_norm_eq_one {d₀ ρ : ℝ} (hd₀ : 0 ≤ d₀) (hρ₁ : ρ ≤ 1)
    {f : Fin d → ℝ} (hf : ‖WithLp.toLp 2 f‖ = 1) (i : Fin (Fintype.card (Fin d))) :
    (fiberDiffusionMatrix_isHermitian d₀ ρ f).eigenvalues₀ i =
      if (i : ℕ) = 0 then d₀ else d₀ * ρ := by
  let w : Fin d → ℝ := fun k ↦ if (k : ℕ) = 0 then d₀ else d₀ * ρ
  have hw_anti : Antitone w := by
    intro a b hab
    dsimp only [w]
    by_cases ha : (a : ℕ) = 0 <;> by_cases hb : (b : ℕ) = 0
    · simp [ha, hb]
    · simp only [ha, hb, ↓reduceIte]; exact mul_le_of_le_one_right hd₀ hρ₁
    · exfalso; exact ha (Nat.eq_zero_of_le_zero (by simpa [Fin.le_iff_val_le_val, hb] using hab))
    · simp [ha, hb]
  have hroots : (fiberDiffusionMatrix d₀ ρ f).charpoly.roots =
      Multiset.map w Finset.univ.val := by
    rw [charpoly_fiberDiffusionMatrix_of_norm_eq_one d₀ ρ hf, Matrix.charpoly_diagonal,
      Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]; rfl
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hsort : List.ofFn (fiberDiffusionMatrix_isHermitian d₀ ρ f).eigenvalues₀ = List.ofFn w := by
    rw [← (fiberDiffusionMatrix_isHermitian d₀ ρ f).sort_roots_charpoly_eq_eigenvalues₀, hroots]
    simp only [RCLike.re_to_real, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      Function.comp_def, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hw_anti.sortedGE_ofFn
  have hi_lt : (i : ℕ) < d := by simpa using i.isLt
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hsort
  simp only [List.getElem?_ofFn, i.isLt, hi_lt, ↓reduceDIte, Option.some.injEq] at hget
  rw [hget]

/-- Real spectrum of `fiberDiffusionMatrix d₀ ρ f` in dimension `d ≥ 2` when `0 ≤ d₀`, `ρ ≤ 1`,
and `‖f‖ = 1`: equals `{d₀, d₀ * ρ}`. -/
theorem spectrum_fiberDiffusionMatrix_of_norm_eq_one (hd : 2 ≤ d) {d₀ ρ : ℝ} (hd₀ : 0 ≤ d₀)
    (hρ₁ : ρ ≤ 1) {f : Fin d → ℝ} (hf : ‖WithLp.toLp 2 f‖ = 1) :
    spectrum ℝ (fiberDiffusionMatrix d₀ ρ f) = {d₀, d₀ * ρ} := by
  have hD := fiberDiffusionMatrix_isHermitian d₀ ρ f
  rw [hD.spectrum_real_eq_range_eigenvalues]
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hc0 : 0 < Fintype.card (Fin d) := by simp; omega
  have hc1 : 1 < Fintype.card (Fin d) := by simp; omega
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  constructor
  · rintro ⟨i, rfl⟩
    change hD.eigenvalues₀ (e.symm i) = d₀ ∨ hD.eigenvalues₀ (e.symm i) = d₀ * ρ
    rw [eigenvalues₀_fiberDiffusionMatrix_of_norm_eq_one hd₀ hρ₁ hf]
    split_ifs <;> simp
  · rintro (hx | hx)
    · rw [hx]; refine ⟨e ⟨0, hc0⟩, ?_⟩
      change hD.eigenvalues₀ (e.symm (e ⟨0, hc0⟩)) = d₀
      rw [e.symm_apply_apply, eigenvalues₀_fiberDiffusionMatrix_of_norm_eq_one hd₀ hρ₁ hf]; simp
    · rw [hx]; refine ⟨e ⟨1, hc1⟩, ?_⟩
      change hD.eigenvalues₀ (e.symm (e ⟨1, hc1⟩)) = d₀ * ρ
      rw [e.symm_apply_apply, eigenvalues₀_fiberDiffusionMatrix_of_norm_eq_one hd₀ hρ₁ hf]; simp

end FiberDiffusionTensor

/-! ## 2. Cardiac Monodomain PDE, Neumann Boundary Condition, and Energy Identity -/

section MonodomainPDE

variable {d : ℕ}

/-- Diffusive transmembrane flux field `D(x) (∇ V(t, x))` in `EuclideanSpace ℝ (Fin d)`. -/
def monodomainFlux
    (D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  D x (gradient (V t) x)

/-- Definitional unfolding of `monodomainFlux`. -/
lemma monodomainFlux_def
    (D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    monodomainFlux D V t x = D x (gradient (V t) x) := rfl

/-- Evaluation formula for `monodomainFlux`. -/
@[simp, grind =]
lemma monodomainFlux_apply
    (D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    monodomainFlux D V t x = D x (gradient (V t) x) := rfl

/-- Spatial divergence `tr(DΦ(x))` of a vector field `Φ : EuclideanSpace ℝ (Fin d) →
EuclideanSpace ℝ (Fin d)`. -/
def spatialDiv (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
    (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

/-- Definitional unfolding of `spatialDiv`. -/
lemma spatialDiv_def (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv Φ x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := rfl

/-- Evaluation formula for `spatialDiv`. -/
@[simp, grind =]
lemma spatialDiv_apply (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv Φ x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := rfl

/-- Constant vector fields have zero spatial divergence everywhere. -/
lemma spatialDiv_const (c x : EuclideanSpace ℝ (Fin d)) : spatialDiv (fun _ ↦ c) x = 0 := by simp

/-- Spatially constant scalar fields have zero `monodomainFlux`. -/
lemma monodomainFlux_const_space
    (D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (u : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    monodomainFlux D (fun s _ ↦ u s) t x = 0 := by simp

private lemma continuous_spatialDiv
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : ContDiff ℝ 1 Φ) :
    Continuous (spatialDiv Φ) := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have heq : spatialDiv Φ = fun x ↦ ∑ m, ⟪b m, fderiv ℝ Φ x (b m)⟫_ℝ := by
    ext x; exact LinearMap.trace_eq_sum_inner _ b
  rw [heq]
  have hf_cont : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  fun_prop

/-- Divergence product rule: `∇·(u Φ) = u ∇·Φ + ⟪∇u, Φ⟫` at points where `u` and `Φ` are
differentiable. -/
theorem spatialDiv_smul {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x)
    (hΦ : DifferentiableAt ℝ Φ x) :
    spatialDiv (fun y ↦ u y • Φ y) x = u x * spatialDiv Φ x + ⟪gradient u x, Φ x⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have hdf : HasFDerivAt (fun y ↦ u y • Φ y)
      (u x • fderiv ℝ Φ x + (fderiv ℝ u x).smulRight (Φ x)) x :=
    hu.hasFDerivAt.smul hΦ.hasFDerivAt
  rw [spatialDiv_def, hdf.fderiv, ContinuousLinearMap.toLinearMap_add, map_add]
  have h1 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ((u x • fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = u x * spatialDiv Φ x := by
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (u x • (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) = _
    rw [map_smul, smul_eq_mul, spatialDiv_def]
  have h2 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (((fderiv ℝ u x).smulRight (Φ x) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = ⟪gradient u x, Φ x⟫_ℝ := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
      inner_smul_right, ← inner_gradient_left]
    exact b.sum_inner_mul_inner (gradient u x) (Φ x)
  rw [h1, h2]

/-- Classical solution predicate for the cardiac monodomain initial/boundary-value PDE on
`(0, T) × Ω`:
`∂V/∂t = -I_ion(V) / C + ∇·(D ∇V)` in `Ω`, with homogeneous Neumann boundary condition
`⟪nOut(y), D(y) ∇V(t, y)⟫ = 0` on `frontier Ω`. -/
def IsMonodomainClassicalSolution (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Iion : ℝ → ℝ) (C T : ℝ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ V s x) t ∧
    DifferentiableAt ℝ (V t) x ∧
    DifferentiableAt ℝ (monodomainFlux D V t) x ∧
    deriv (fun s ↦ V s x) t = -Iion (V t x) / C + spatialDiv (monodomainFlux D V t) x) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ y ∈ frontier Ω,
    DifferentiableAt ℝ (V t) y ∧ ⟪nOut y, monodomainFlux D V t y⟫_ℝ = 0)

/-- Definitional unfolding of `IsMonodomainClassicalSolution`. -/
lemma isMonodomainClassicalSolution_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Iion : ℝ → ℝ) (C T : ℝ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMonodomainClassicalSolution Ω D nOut Iion C T V =
      ((∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ V s x) t ∧
        DifferentiableAt ℝ (V t) x ∧
        DifferentiableAt ℝ (monodomainFlux D V t) x ∧
        deriv (fun s ↦ V s x) t = -Iion (V t x) / C + spatialDiv (monodomainFlux D V t) x) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ y ∈ frontier Ω,
        DifferentiableAt ℝ (V t) y ∧ ⟪nOut y, monodomainFlux D V t y⟫_ℝ = 0)) := rfl

/-- Characterization of `IsMonodomainClassicalSolution`. -/
@[simp, grind =]
lemma isMonodomainClassicalSolution_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))}
    {nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Iion : ℝ → ℝ} {C T : ℝ} {V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMonodomainClassicalSolution Ω D nOut Iion C T V ↔
      (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ V s x) t ∧
        DifferentiableAt ℝ (V t) x ∧
        DifferentiableAt ℝ (monodomainFlux D V t) x ∧
        deriv (fun s ↦ V s x) t = -Iion (V t x) / C + spatialDiv (monodomainFlux D V t) x) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ y ∈ frontier Ω,
        DifferentiableAt ℝ (V t) y ∧ ⟪nOut y, monodomainFlux D V t y⟫_ℝ = 0) := Iff.rfl

/-- Capacitance-normalized monodomain classical solution (`C = 1`, ionic current normalized by
capacitance): `∂V/∂t = -i_ion(V) + ∇·(D ∇V)`. -/
def IsMonodomainNormalizedSolution (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (iIon : ℝ → ℝ) (T : ℝ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsMonodomainClassicalSolution Ω D nOut iIon 1 T V

/-- Definitional unfolding of `IsMonodomainNormalizedSolution`. -/
lemma isMonodomainNormalizedSolution_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (iIon : ℝ → ℝ) (T : ℝ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMonodomainNormalizedSolution Ω D nOut iIon T V =
      IsMonodomainClassicalSolution Ω D nOut iIon 1 T V := rfl

/-- Characterization of `IsMonodomainNormalizedSolution`. -/
@[simp, grind =]
lemma isMonodomainNormalizedSolution_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))}
    {nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {iIon : ℝ → ℝ} {T : ℝ} {V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMonodomainNormalizedSolution Ω D nOut iIon T V ↔
      (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ V s x) t ∧
        DifferentiableAt ℝ (V t) x ∧
        DifferentiableAt ℝ (monodomainFlux D V t) x ∧
        deriv (fun s ↦ V s x) t = -iIon (V t x) + spatialDiv (monodomainFlux D V t) x) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ y ∈ frontier Ω,
        DifferentiableAt ℝ (V t) y ∧ ⟪nOut y, monodomainFlux D V t y⟫_ℝ = 0) := by
  simp only [IsMonodomainNormalizedSolution, isMonodomainClassicalSolution_iff, div_one]

/-- Capacitance normalization equivalence: for `C ≠ 0`, `V` is a classical monodomain solution with
`I_ion` and capacitance `C` if and only if it is a normalized solution for `v ↦ I_ion v / C`. -/
theorem isMonodomainClassicalSolution_normalized_iff
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))}
    {nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Iion : ℝ → ℝ} {C T : ℝ} (hC : C ≠ 0) {V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMonodomainClassicalSolution Ω D nOut Iion C T V ↔
      IsMonodomainNormalizedSolution Ω D nOut (fun v ↦ Iion v / C) T V := by
  have hdiv (u : ℝ) : -Iion u / C = -(Iion u / C) := by field_simp [hC]
  simp only [isMonodomainClassicalSolution_iff, isMonodomainNormalizedSolution_iff, hdiv]

/-- Steady-state constant solutions: if `I_ion c = 0`, then the constant field `V(t, x) = c`
solves the monodomain PDE with homogeneous Neumann boundary condition. -/
theorem isMonodomainClassicalSolution_const
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Iion : ℝ → ℝ} (C T : ℝ) {c : ℝ} (hc : Iion c = 0) :
    IsMonodomainClassicalSolution Ω D nOut Iion C T (fun _ _ ↦ c) := by
  refine ⟨fun t _ x _ ↦ ?_, fun t _ y _ ↦ ?_⟩
  · have h0 : monodomainFlux D (fun _ _ ↦ c) t = 0 := by ext z i; simp
    refine ⟨differentiableAt_const _, differentiableAt_const _,
      by rw [h0]; exact differentiableAt_const _, by simp [h0, hc]⟩
  · refine ⟨differentiableAt_const _, by simp⟩

/-- On a nonempty domain with `0 < T` and `C ≠ 0`, a constant field `V(t, x) = c` is a classical
monodomain solution if and only if `I_ion c = 0`. -/
theorem isMonodomainClassicalSolution_const_iff
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Ω.Nonempty)
    (D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Iion : ℝ → ℝ} {C T : ℝ} (hC : C ≠ 0) (hT : 0 < T) (c : ℝ) :
    IsMonodomainClassicalSolution Ω D nOut Iion C T (fun _ _ ↦ c) ↔ Iion c = 0 := by
  refine ⟨fun h ↦ ?_, isMonodomainClassicalSolution_const Ω D nOut C T⟩
  obtain ⟨x, hx⟩ := hΩ
  have heq := (h.1 (T / 2) ⟨half_pos hT, half_lt_self hT⟩ x hx).2.2.2
  have h0 : monodomainFlux D (fun _ _ ↦ c) (T / 2) = fun _ ↦ 0 := by ext z i; simp
  simp only [deriv_const', h0, spatialDiv_const, add_zero] at heq
  have hdiv : -Iion c / C = 0 := heq.symm
  rw [neg_div, neg_eq_zero, div_eq_zero_iff] at hdiv
  exact hdiv.resolve_right hC

/-- Canonical outward unit normal field on the open facets of a polyhedron `openPolyhedron ν c`
(returning `ν i` on `openPolyhedronFacet ν c i`, and `0` on singular boundary ridges). -/
def polyhedronOutNormal {ι : Type*} (ν : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ i, y ∈ openPolyhedronFacet ν c i then ν h.choose else 0

/-- On each open facet `openPolyhedronFacet ν c i`, `polyhedronOutNormal ν c y = ν i`. -/
theorem polyhedronOutNormal_eq_of_mem_openPolyhedronFacet {ι : Type*}
    (ν : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ) {i : ι}
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ openPolyhedronFacet ν c i) :
    polyhedronOutNormal ν c y = ν i := by
  classical
  have hex : ∃ k, y ∈ openPolyhedronFacet ν c k := ⟨i, hy⟩
  rw [polyhedronOutNormal, dite_eq_left hex]
  have hk := hex.choose_spec
  by_cases hki : hex.choose = i
  · rw [hki]
  · exfalso; exact (pairwise_disjoint_openPolyhedronFacet ν c hki).notMem_of_mem_left hk hy

/-- Polyhedral divergence vanishing under homogeneous Neumann boundary conditions: if
`Ω = openPolyhedron ν c` is bounded with pairwise distinct unit outer normals and `Φ ∈ C¹`
satisfies `⟪nOut y, Φ y⟫ = 0` on `frontier Ω` where `nOut` agrees with `ν i` on open facets,
then `∫ x in Ω, spatialDiv Φ x = 0`. -/
theorem setIntegral_openPolyhedron_spatialDiv_eq_zero {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c))
    {nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hnOut : ∀ i, ∀ y ∈ openPolyhedronFacet ν c i, nOut y = ν i)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : ContDiff ℝ 1 Φ)
    (hbc : ∀ y ∈ frontier (openPolyhedron ν c), ⟪nOut y, Φ y⟫_ℝ = 0) :
    ∫ x in openPolyhedron ν c, spatialDiv Φ x = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hgg := setIntegral_openPolyhedron_trace_fderiv hν hdist c hbdd hΦ
  simp_rw [← spatialDiv_def] at hgg
  rw [hgg]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hdiff := euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero hν hdist c i
  have hsub : openPolyhedronFacet ν c i ⊆ polyhedronFacet ν c i := fun x hx ↦ ⟨hx.1, hx.2.1⟩
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_polyhedronFacet ν c i).nullMeasurableSet hsub
    (measure_eq_zero_iff_ae_notMem.1 hdiff |>.mono fun x hx hxs ↦ absurd hxs hx)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  rw [real_inner_comm, ← hnOut i y hy]
  exact hbc y hy.1

/-- On a bounded open convex polyhedron with homogeneous Neumann boundary conditions, the bulk
integral of `spatialDiv (monodomainFlux D V t)` vanishes for `t ∈ (0, T)`. -/
theorem setIntegral_openPolyhedron_spatialDiv_monodomainFlux_eq_zero {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c))
    {D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))}
    {nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hnOut : ∀ i, ∀ y ∈ openPolyhedronFacet ν c i, nOut y = ν i)
    {Iion : ℝ → ℝ} {C T : ℝ} {V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMonodomainClassicalSolution (openPolyhedron ν c) D nOut Iion C T V)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (hFlux : ContDiff ℝ 1 (monodomainFlux D V t)) :
    ∫ x in openPolyhedron ν c, spatialDiv (monodomainFlux D V t) x = 0 :=
  setIntegral_openPolyhedron_spatialDiv_eq_zero hν hdist c hbdd hnOut hFlux
    (fun y hy ↦ (hsol.2 t ht y hy).2)

/-- Polyhedral Green's identity for the flux `monodomainFlux D V t`: under homogeneous Neumann
boundary conditions, `∫_Ω V(t) ∇·(D ∇V(t)) = -∫_Ω ⟪∇V(t), D ∇V(t)⟫`. -/
theorem setIntegral_openPolyhedron_mul_spatialDiv_monodomainFlux_eq {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c))
    {D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))}
    {nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hnOut : ∀ i, ∀ y ∈ openPolyhedronFacet ν c i, nOut y = ν i)
    {Iion : ℝ → ℝ} {C T : ℝ} {V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMonodomainClassicalSolution (openPolyhedron ν c) D nOut Iion C T V)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (hVt : ContDiff ℝ 1 (V t))
    (hFlux : ContDiff ℝ 1 (monodomainFlux D V t)) :
    ∫ x in openPolyhedron ν c, V t x * spatialDiv (monodomainFlux D V t) x =
      -(∫ x in openPolyhedron ν c, ⟪gradient (V t) x, monodomainFlux D V t x⟫_ℝ) := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ V t x • monodomainFlux D V t x
  have h0 : ∫ x in openPolyhedron ν c, spatialDiv Φ x = 0 :=
    setIntegral_openPolyhedron_spatialDiv_eq_zero hν hdist c hbdd hnOut (hVt.smul hFlux)
      (fun y hy ↦ by simp only [Φ, real_inner_smul_right, (hsol.2 t ht y hy).2, mul_zero])
  have hgrad_cont : Continuous (gradient (V t)) := by
    have hgrad_eq : gradient (V t) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv ∘
          fderiv ℝ (V t) := by ext x; rfl
    rw [hgrad_eq]
    exact ContinuousLinearEquiv.continuous _ |>.comp (hVt.continuous_fderiv one_ne_zero)
  have hint_on : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
      Continuous g → IntegrableOn g (openPolyhedron ν c) := fun hg ↦
    (hg.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hint1 : IntegrableOn (fun x ↦ V t x * spatialDiv (monodomainFlux D V t) x)
      (openPolyhedron ν c) := hint_on (hVt.continuous.mul (continuous_spatialDiv hFlux))
  have hint2 : IntegrableOn (fun x ↦ ⟪gradient (V t) x, monodomainFlux D V t x⟫_ℝ)
      (openPolyhedron ν c) := hint_on (hgrad_cont.inner hFlux.continuous)
  have hint_eq : ∫ x in openPolyhedron ν c, spatialDiv Φ x =
      (∫ x in openPolyhedron ν c, V t x * spatialDiv (monodomainFlux D V t) x) +
        ∫ x in openPolyhedron ν c, ⟪gradient (V t) x, monodomainFlux D V t x⟫_ℝ := by
    rw [← integral_add hint1 hint2]
    exact setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet fun x _ ↦
      spatialDiv_smul (hVt.differentiable one_ne_zero x) (hFlux.differentiable one_ne_zero x)
  linarith

private lemma continuous_slice_of_continuousOn
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Set.Ioo 0 T ×ˢ Set.univ)) {s : ℝ} (hs : s ∈ Set.Ioo 0 T) :
    Continuous (fun x ↦ g (s, x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hopen : IsOpen (Set.Ioo 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    isOpen_Ioo.prod isOpen_univ
  exact (hg.continuousAt (hopen.mem_nhds ⟨hs, Set.mem_univ x⟩)).comp
    (continuous_const.prodMk continuous_id).continuousAt

private lemma hasDerivAt_setIntegral_openPolyhedron_aux
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {T t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Ioo 0 T ×ˢ Set.univ))
    (hF_deriv : ∀ s ∈ Set.Ioo 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      HasDerivAt (fun u ↦ F u x) (deriv (fun u ↦ F u x) s) s)
    (hFd_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun u ↦ F u p.2) p.1)
      (Set.Ioo 0 T ×ˢ Set.univ)) :
    HasDerivAt (fun s ↦ ∫ x in Ω, F s x) (∫ x in Ω, deriv (fun u ↦ F u x) t) t := by
  let δ : ℝ := min (t / 2) ((T - t) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos ht.1) (half_pos (sub_pos.mpr ht.2))
  have hIcc_sub : Set.Icc (t - δ) (t + δ) ⊆ Set.Ioo 0 T := fun s hs ↦
    ⟨by linarith [hs.1, ht.1, min_le_left (t / 2) ((T - t) / 2)],
     by linarith [hs.2, ht.2, min_le_right (t / 2) ((T - t) / 2)]⟩
  have hIoo_sub : Set.Ioo (t - δ) (t + δ) ⊆ Set.Ioo 0 T := Set.Ioo_subset_Icc_self.trans hIcc_sub
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hΩ_bdd.isCompact_closure).exists_bound_of_continuousOn
    (hFd_cont.mono (Set.prod_mono hIcc_sub (Set.subset_univ _)))
  have hμ_lt : μ Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hΩ_bdd.isCompact_closure.measure_lt_top
  let _ : IsFiniteMeasure μ := ⟨hμ_lt⟩
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ := by
    filter_upwards [Ioo_mem_nhds (sub_lt_self t hδ_pos) (lt_add_of_pos_right t hδ_pos)] with s hs
    exact (continuous_slice_of_continuousOn hF_cont (hIoo_sub hs)).aestronglyMeasurable
  have hF_int : Integrable (F t) μ :=
    ((continuous_slice_of_continuousOn hF_cont ht).continuousOn.integrableOn_compact
      hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hFd_meas : AEStronglyMeasurable (fun x ↦ deriv (fun u ↦ F u x) t) μ :=
    (continuous_slice_of_continuousOn hFd_cont ht).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ∀ s ∈ Set.Ioo (t - δ) (t + δ), ‖deriv (fun u ↦ F u x) s‖ ≤ M :=
    (ae_restrict_mem hΩ_open.measurableSet).mono fun x hx s hs ↦
      hM (s, x) ⟨Set.Ioo_subset_Icc_self hs, subset_closure hx⟩
  have hdiff : ∀ᵐ x ∂μ, ∀ s ∈ Set.Ioo (t - δ) (t + δ),
      HasDerivAt (fun u ↦ F u x) (deriv (fun u ↦ F u x) s) s :=
    Filter.Eventually.of_forall fun x s hs ↦ hF_deriv s (hIoo_sub hs) x
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (sub_lt_self t hδ_pos) (lt_add_of_pos_right t hδ_pos))
    hF_meas hF_int hFd_meas hbound (integrable_const M) hdiff).2

private lemma continuousOn_timeDeriv_of_contDiffOn {V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Set.Ioo 0 T ×ˢ Set.univ)) :
    (∀ s ∈ Set.Ioo 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      HasDerivAt (fun u ↦ V u x) (deriv (fun u ↦ V u x) s) s) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun u ↦ V u p.2) p.1)
      (Set.Ioo 0 T ×ˢ Set.univ) := by
  have hopen : IsOpen (Set.Ioo 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    isOpen_Ioo.prod isOpen_univ
  have hderiv_eq : ∀ s ∈ Set.Ioo 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      HasDerivAt (fun u ↦ V u x) (fderiv ℝ (Function.uncurry V) (s, x) (1, 0)) s := by
    intro s hs x
    have hdiff : DifferentiableAt ℝ (Function.uncurry V) (s, x) :=
      (hV.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds ⟨hs, Set.mem_univ x⟩)
    exact hdiff.hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s x))
  refine ⟨fun s hs x ↦ ?_, ?_⟩
  · have h := hderiv_eq s hs x; rwa [h.deriv]
  · let ev := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))
    have heval_cont : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (Function.uncurry V) p (1, 0))
        (Set.Ioo 0 T ×ˢ Set.univ) :=
      ev.continuous.comp_continuousOn (hV.continuousOn_fderiv_of_isOpen hopen le_rfl)
    exact heval_cont.congr fun p hp ↦ (hderiv_eq p.1 hp.1 p.2).deriv

/-- Total-potential time derivative on a bounded open convex polyhedron under homogeneous Neumann
boundary conditions: `d/dt ∫_Ω V(t, x) dx = -∫_Ω I_ion(V(t, x)) / C dx`. -/
theorem hasDerivAt_totalPotential_openPolyhedron {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c))
    {D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))}
    {nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hnOut : ∀ i, ∀ y ∈ openPolyhedronFacet ν c i, nOut y = ν i)
    {Iion : ℝ → ℝ} {C T : ℝ} {V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMonodomainClassicalSolution (openPolyhedron ν c) D nOut Iion C T V)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Set.Ioo 0 T ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (hFlux : ContDiff ℝ 1 (monodomainFlux D V t))
    (hIion : Continuous Iion) :
    HasDerivAt (fun s ↦ ∫ x in openPolyhedron ν c, V s x)
      (-(∫ x in openPolyhedron ν c, Iion (V t x) / C)) t := by
  obtain ⟨hV_deriv, hVd_cont⟩ := continuousOn_timeDeriv_of_contDiffOn hV
  have hmain := hasDerivAt_setIntegral_openPolyhedron_aux (isOpen_openPolyhedron ν c) hbdd ht
    hV.continuousOn hV_deriv hVd_cont
  have hdiv_zero := setIntegral_openPolyhedron_spatialDiv_monodomainFlux_eq_zero hν hdist c hbdd
    hnOut hsol ht hFlux
  have hVt_cont : Continuous (V t) := continuous_slice_of_continuousOn hV.continuousOn ht
  have hIion_int : IntegrableOn (fun x ↦ -Iion (V t x) / C) (openPolyhedron ν c) :=
    (((hIion.comp hVt_cont).neg.div_const C).continuousOn.integrableOn_compact
      hbdd.isCompact_closure).mono_set subset_closure
  have hdiv_int : IntegrableOn (spatialDiv (monodomainFlux D V t)) (openPolyhedron ν c) :=
    ((continuous_spatialDiv hFlux).continuousOn.integrableOn_compact
      hbdd.isCompact_closure).mono_set subset_closure
  have heq : ∫ x in openPolyhedron ν c, deriv (fun u ↦ V u x) t =
      -(∫ x in openPolyhedron ν c, Iion (V t x) / C) := by
    calc ∫ x in openPolyhedron ν c, deriv (fun u ↦ V u x) t
        = ∫ x in openPolyhedron ν c, (-Iion (V t x) / C + spatialDiv (monodomainFlux D V t) x) :=
          setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet
            fun x hx ↦ (hsol.1 t ht x hx).2.2.2
      _ = (∫ x in openPolyhedron ν c, -Iion (V t x) / C) +
            ∫ x in openPolyhedron ν c, spatialDiv (monodomainFlux D V t) x :=
          integral_add hIion_int hdiv_int
      _ = -(∫ x in openPolyhedron ν c, Iion (V t x) / C) := by
          rw [hdiv_zero, add_zero]; simp_rw [neg_div]; exact integral_neg _
  rwa [heq] at hmain

/-- L² energy identity on a bounded open convex polyhedron under homogeneous Neumann boundary
conditions:
`d/dt (1/2 ∫_Ω V(t)^2) = -∫_Ω ⟪∇V(t), D ∇V(t)⟫ - ∫_Ω V(t) (I_ion(V(t)) / C)`. -/
theorem hasDerivAt_energy_openPolyhedron {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c))
    {D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))}
    {nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hnOut : ∀ i, ∀ y ∈ openPolyhedronFacet ν c i, nOut y = ν i)
    {Iion : ℝ → ℝ} {C T : ℝ} {V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMonodomainClassicalSolution (openPolyhedron ν c) D nOut Iion C T V)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Set.Ioo 0 T ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (hVt : ContDiff ℝ 1 (V t))
    (hFlux : ContDiff ℝ 1 (monodomainFlux D V t)) (hIion : Continuous Iion) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∫ x in openPolyhedron ν c, V s x ^ 2)
      ((-(∫ x in openPolyhedron ν c, ⟪gradient (V t) x, monodomainFlux D V t x⟫_ℝ)) -
        (∫ x in openPolyhedron ν c, V t x * (Iion (V t x) / C))) t := by
  obtain ⟨hV_deriv, hVd_cont⟩ := continuousOn_timeDeriv_of_contDiffOn hV
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦ (1 / 2 : ℝ) * V s x ^ 2
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Ioo 0 T ×ˢ Set.univ) :=
    continuousOn_const.mul (hV.continuousOn.pow 2)
  have hF_deriv_val : ∀ s ∈ Set.Ioo 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      HasDerivAt (fun u ↦ F u x) (V s x * deriv (fun u ↦ V u x) s) s := fun s hs x ↦
    (((hV_deriv s hs x).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hFd_eq : ∀ p ∈ Set.Ioo 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      deriv (fun u ↦ F u p.2) p.1 = V p.1 p.2 * deriv (fun u ↦ V u p.2) p.1 := fun p hp ↦
    (hF_deriv_val p.1 hp.1 p.2).deriv
  have hmain := hasDerivAt_setIntegral_openPolyhedron_aux (isOpen_openPolyhedron ν c) hbdd ht
    hF_cont (fun s hs x ↦ by have h := hF_deriv_val s hs x; rwa [h.deriv])
    ((hV.continuousOn.mul hVd_cont).congr hFd_eq)
  have hconst_mul : (fun s ↦ ∫ x in openPolyhedron ν c, F s x) =
      fun s ↦ (1 / 2 : ℝ) * ∫ x in openPolyhedron ν c, V s x ^ 2 := by
    ext s; exact integral_const_mul _ _
  rw [hconst_mul] at hmain
  have hgreen := setIntegral_openPolyhedron_mul_spatialDiv_monodomainFlux_eq hν hdist c hbdd hnOut
    hsol ht hVt hFlux
  have hint_on : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
      Continuous g → IntegrableOn g (openPolyhedron ν c) := fun hg ↦
    (hg.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hint_reac : IntegrableOn (fun x ↦ -(V t x * (Iion (V t x) / C))) (openPolyhedron ν c) :=
    hint_on (hVt.continuous.mul ((hIion.comp hVt.continuous).div_const C)).neg
  have hint_diff : IntegrableOn (fun x ↦ V t x * spatialDiv (monodomainFlux D V t) x)
      (openPolyhedron ν c) := hint_on (hVt.continuous.mul (continuous_spatialDiv hFlux))
  have heq : ∫ x in openPolyhedron ν c, deriv (fun u ↦ F u x) t =
      (-(∫ x in openPolyhedron ν c, ⟪gradient (V t) x, monodomainFlux D V t x⟫_ℝ)) -
        (∫ x in openPolyhedron ν c, V t x * (Iion (V t x) / C)) := by
    calc ∫ x in openPolyhedron ν c, deriv (fun u ↦ F u x) t
        = ∫ x in openPolyhedron ν c,
            (-(V t x * (Iion (V t x) / C)) + V t x * spatialDiv (monodomainFlux D V t) x) :=
          setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet fun x hx ↦ by
            rw [hFd_eq (t, x) ⟨ht, Set.mem_univ x⟩, (hsol.1 t ht x hx).2.2.2]; ring
      _ = (∫ x in openPolyhedron ν c, -(V t x * (Iion (V t x) / C))) +
            ∫ x in openPolyhedron ν c, V t x * spatialDiv (monodomainFlux D V t) x :=
          integral_add hint_reac hint_diff
      _ = (-(∫ x in openPolyhedron ν c, ⟪gradient (V t) x, monodomainFlux D V t x⟫_ℝ)) +
            (-(∫ x in openPolyhedron ν c, V t x * (Iion (V t x) / C))) := by
          rw [integral_neg, hgreen, add_comm]
      _ = (-(∫ x in openPolyhedron ν c, ⟪gradient (V t) x, monodomainFlux D V t x⟫_ℝ)) -
            (∫ x in openPolyhedron ν c, V t x * (Iion (V t x) / C)) :=
          (sub_eq_add_neg _ _).symm
  rwa [heq] at hmain

/-- Energy dissipation for the fiber-diffusion monodomain PDE on a bounded open convex polyhedron:
when `D(x) = fiberDiffusionMap (d₀ x) (ρ x) (f x)` with `0 ≤ d₀ x`, `0 ≤ ρ x ≤ 1`, and the ionic
current is dissipative (`0 < C` and `0 ≤ u * I_ion u`), the L² energy derivative is nonpositive. -/
theorem energy_dissipative_openPolyhedron {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c))
    (d₀ ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hd₀ : ∀ x, 0 ≤ d₀ x) (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ₁ : ∀ x, ρ x ≤ 1)
    {nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hnOut : ∀ i, ∀ y ∈ openPolyhedronFacet ν c i, nOut y = ν i)
    {Iion : ℝ → ℝ} {C T : ℝ} (hC : 0 < C) (hIion_diss : ∀ u, 0 ≤ u * Iion u)
    {V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMonodomainClassicalSolution (openPolyhedron ν c)
      (fun x ↦ fiberDiffusionMap (d₀ x) (ρ x) (f x)) nOut Iion C T V)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Set.Ioo 0 T ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (hVt : ContDiff ℝ 1 (V t))
    (hFlux : ContDiff ℝ 1
      (monodomainFlux (fun x ↦ fiberDiffusionMap (d₀ x) (ρ x) (f x)) V t))
    (hIion : Continuous Iion) :
    ∃ E' : ℝ, E' ≤ 0 ∧
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∫ x in openPolyhedron ν c, V s x ^ 2) E' t := by
  have h1 : 0 ≤ ∫ x in openPolyhedron ν c, ⟪gradient (V t) x,
      monodomainFlux (fun x ↦ fiberDiffusionMap (d₀ x) (ρ x) (f x)) V t x⟫_ℝ := by
    refine setIntegral_nonneg (isOpen_openPolyhedron ν c).measurableSet fun x _ ↦ ?_
    rw [monodomainFlux_apply, inner_fiberDiffusionMap_self]
    exact mul_nonneg (hd₀ x) (add_nonneg (mul_nonneg (sub_nonneg.mpr (hρ₁ x)) (sq_nonneg _))
      (mul_nonneg (hρ₀ x) (sq_nonneg _)))
  have h2 : 0 ≤ ∫ x in openPolyhedron ν c, V t x * (Iion (V t x) / C) := by
    refine setIntegral_nonneg (isOpen_openPolyhedron ν c).measurableSet fun x _ ↦ ?_
    rw [mul_div_assoc']; exact div_nonneg (hIion_diss (V t x)) hC.le
  exact ⟨_, sub_nonpos.mpr ((neg_nonpos.mpr h1).trans h2),
    hasDerivAt_energy_openPolyhedron hν hdist c hbdd hnOut hsol hV ht hVt hFlux hIion⟩

/-- Non-constant anisotropic cosine-mode solution `e^{-(α + d₀ π²) t} cos(π x₀)` on the unit cube
`(0, 1)^(n + 1)` with fiber direction `e₀`, linear reaction `I_ion(v) = C α v`, and homogeneous
Neumann boundary condition. -/
def cosineModeSolution (n : ℕ) (d₀ α t : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  Real.exp (-(α + d₀ * Real.pi ^ 2) * t) * Real.cos (Real.pi * x 0)

/-- The non-constant `cosineModeSolution` satisfies `IsMonodomainClassicalSolution` on the
`(n + 1)`-dimensional unit cube with outward normal `polyhedronOutNormal`. -/
theorem isMonodomainClassicalSolution_cosineMode (n : ℕ) (d₀ ρ α C T : ℝ) (hC : C ≠ 0) :
    IsMonodomainClassicalSolution
      (openPolyhedron (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)))
      (fun _ ↦ fiberDiffusionMap d₀ ρ (EuclideanSpace.single (0 : Fin (n + 1)) 1))
      (polyhedronOutNormal (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)))
      (fun v ↦ C * α * v) C T (cosineModeSolution n d₀ α) := by
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let D : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :=
    fun _ ↦ fiberDiffusionMap d₀ ρ e₀
  let a : ℝ → ℝ := fun s ↦ Real.exp (-(α + d₀ * Real.pi ^ 2) * s)
  let c₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ Real.cos (Real.pi * x 0)
  have ha_deriv : ∀ s : ℝ, HasDerivAt a (-(α + d₀ * Real.pi ^ 2) * a s) s := fun s ↦ by
    have hlin : HasDerivAt (fun u ↦ -(α + d₀ * Real.pi ^ 2) * u) (-(α + d₀ * Real.pi ^ 2) * 1) s :=
      (hasDerivAt_id s).const_mul (-(α + d₀ * Real.pi ^ 2))
    exact (hlin.exp).congr_deriv (by simp [a]; ring)
  have hc₀_grad : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      HasGradientAt c₀ (-(Real.pi * Real.sin (Real.pi * x 0)) • e₀) x := fun x ↦ by
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.pi * y 0)
        (Real.pi • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)))) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.const_mul Real.pi
    have hcos := (Real.hasDerivAt_cos (Real.pi * x 0)).comp_hasFDerivAt x hproj
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcos.congr_fderiv ?_
    ext v; simp [toDual_apply_apply, e₀, EuclideanSpace.inner_single_left]; ring
  have hflux_eq : ∀ t : ℝ, monodomainFlux D (cosineModeSolution n d₀ α) t =
      fun x ↦ -(d₀ * a t * Real.pi * Real.sin (Real.pi * x 0)) • e₀ := by
    intro t; funext x
    have hg : HasGradientAt (fun y ↦ a t * c₀ y)
        (a t • (-(Real.pi * Real.sin (Real.pi * x 0)) • e₀)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa [map_smul] using ((hc₀_grad x).hasFDerivAt).const_mul (a t)
    change D x (gradient (fun y ↦ a t * c₀ y) x) = _
    rw [hg.gradient]
    simp only [D, map_smul, fiberDiffusionMap_self d₀ ρ he₀_norm, smul_smul]
    congr 1; ring
  have hflux_diff : ∀ t x, HasFDerivAt (monodomainFlux D (cosineModeSolution n d₀ α) t)
      ((-(d₀ * a t * Real.pi ^ 2 * Real.cos (Real.pi * x 0)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)))).smulRight e₀) x := by
    intro t x
    rw [hflux_eq t]
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.pi * y 0)
        (Real.pi • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)))) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.const_mul Real.pi
    have h1 := (Real.hasDerivAt_sin (Real.pi * x 0)).comp_hasFDerivAt x hproj
    have h2 := h1.const_mul (-(d₀ * a t * Real.pi))
    have heq : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        -(d₀ * a t * Real.pi * Real.sin (Real.pi * y 0)) • e₀) =
        fun y ↦ (-(d₀ * a t * Real.pi) * (Real.sin ∘ fun z ↦ Real.pi * z 0) y) • e₀ := by
      funext y; dsimp only [Function.comp_def]; congr 1; ring
    rw [heq]
    refine (h2.smul_const e₀).congr_fderiv ?_
    ext v i
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.coe_proj,
      PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨fun t _ x _ ↦ ?_, fun t _ y _ ↦ ?_⟩
  · have ht_deriv : HasDerivAt (fun s ↦ cosineModeSolution n d₀ α s x)
        ((-(α + d₀ * Real.pi ^ 2) * a t) * c₀ x) t := by
      simpa [cosineModeSolution, a, c₀] using (ha_deriv t).mul_const (c₀ x)
    have hx_diff : DifferentiableAt ℝ (cosineModeSolution n d₀ α t) x :=
      (((hc₀_grad x).hasFDerivAt).const_mul (a t)).differentiableAt
    have hdiv_val : spatialDiv (monodomainFlux D (cosineModeSolution n d₀ α) t) x =
        -(d₀ * a t * Real.pi ^ 2 * Real.cos (Real.pi * x 0)) := by
      rw [spatialDiv_def, (hflux_diff t x).fderiv]
      let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
      rw [LinearMap.trace_eq_sum_inner _ b]
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
        smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, inner_smul_right, e₀,
        EuclideanSpace.inner_single_right]
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp [b, EuclideanSpace.basisFun_apply]
      · intro k _ hk; simp [b, EuclideanSpace.basisFun_apply, hk]
      · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
    refine ⟨ht_deriv.differentiableAt, hx_diff, (hflux_diff t x).differentiableAt, ?_⟩
    rw [ht_deriv.deriv, hdiv_val]
    change -(α + d₀ * Real.pi ^ 2) * a t * c₀ x =
      -(C * α * (a t * c₀ x)) / C + -(d₀ * a t * Real.pi ^ 2 * c₀ x)
    field_simp [hC]; ring
  · refine ⟨(((hc₀_grad y).hasFDerivAt).const_mul (a t)).differentiableAt, ?_⟩
    rw [hflux_eq t, real_inner_smul_right]
    by_cases hex :
        ∃ i, y ∈ openPolyhedronFacet (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)) i
    · obtain ⟨i, hi⟩ := hex
      rw [polyhedronOutNormal_eq_of_mem_openPolyhedronFacet _ _ hi]
      have hplane := hi.2.1
      cases i with
      | inl m =>
        change ⟪y, EuclideanSpace.single m (1 : ℝ)⟫_ℝ = 1 at hplane
        simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at hplane
        by_cases hm : m = 0
        · subst hm; simp [hplane]
        · change _ * ⟪EuclideanSpace.single m (1 : ℝ), e₀⟫_ℝ = 0
          simp [e₀, EuclideanSpace.inner_single_left, hm]
      | inr m =>
        change ⟪y, -EuclideanSpace.single m (1 : ℝ)⟫_ℝ = 0 at hplane
        simp only [inner_neg_right, EuclideanSpace.inner_single_right, one_mul, neg_eq_zero,
          conj_trivial] at hplane
        by_cases hm : m = 0
        · subst hm; simp [hplane]
        · change _ * ⟪-EuclideanSpace.single m (1 : ℝ), e₀⟫_ℝ = 0
          simp [e₀, inner_neg_left, EuclideanSpace.inner_single_left, hm]
    · rw [polyhedronOutNormal, dite_eq_right hex, inner_zero_left, mul_zero]

end MonodomainPDE

/-! ## 3. Decoupled System, Godunov & Strang Splitting, and Semidiscrete Convergence -/

section OperatorSplitting

section BanachSplitting

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Reaction semiflow predicate for `∂V/∂t = R(V)`: `φR 0 v = v` and `φR (·) v` has right
derivative `R (φR t v)` for every `t ≥ 0`. -/
def IsReactionFlow (R : X → X) (φR : ℝ → X → X) : Prop :=
  ∀ v : X, φR 0 v = v ∧ ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ φR s v) (R (φR t v)) (Set.Ici t) t

/-- Definitional unfolding of `IsReactionFlow`. -/
lemma isReactionFlow_def (R : X → X) (φR : ℝ → X → X) :
    IsReactionFlow R φR =
      (∀ v : X, φR 0 v = v ∧
        ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ φR s v) (R (φR t v)) (Set.Ici t) t) := rfl

/-- Characterization of `IsReactionFlow`. -/
@[simp, grind =]
lemma isReactionFlow_iff {R : X → X} {φR : ℝ → X → X} :
    IsReactionFlow R φR ↔
      ∀ v : X, φR 0 v = v ∧
        ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ φR s v) (R (φR t v)) (Set.Ici t) t := Iff.rfl

/-- Discrete Godunov (first-order Lie–Trotter) splitting step `S_D(dt) ∘ φ_R(dt)`. -/
def godunovStep (φR : ℝ → X → X) (SD : StronglyContinuousSemigroup X) (dt : ℝ) (v : X) : X :=
  SD.realOperator dt (φR dt v)

/-- Definitional unfolding of `godunovStep`. -/
lemma godunovStep_def (φR : ℝ → X → X) (SD : StronglyContinuousSemigroup X) (dt : ℝ) (v : X) :
    godunovStep φR SD dt v = SD.realOperator dt (φR dt v) := rfl

/-- Evaluation formula for `godunovStep`. -/
@[simp, grind =]
lemma godunovStep_apply (φR : ℝ → X → X) (SD : StronglyContinuousSemigroup X) (dt : ℝ) (v : X) :
    godunovStep φR SD dt v = SD.realOperator dt (φR dt v) := rfl

/-- Discrete Strang (second-order) splitting step `φ_R(dt / 2) ∘ S_D(dt) ∘ φ_R(dt / 2)`. -/
def strangSplitStep (φR : ℝ → X → X) (SD : StronglyContinuousSemigroup X) (dt : ℝ) (v : X) : X :=
  φR (dt / 2) (SD.realOperator dt (φR (dt / 2) v))

/-- Definitional unfolding of `strangSplitStep`. -/
lemma strangSplitStep_def (φR : ℝ → X → X) (SD : StronglyContinuousSemigroup X) (dt : ℝ) (v : X) :
    strangSplitStep φR SD dt v = φR (dt / 2) (SD.realOperator dt (φR (dt / 2) v)) := rfl

/-- Evaluation formula for `strangSplitStep`. -/
@[simp, grind =]
lemma strangSplitStep_apply (φR : ℝ → X → X) (SD : StronglyContinuousSemigroup X) (dt : ℝ)
    (v : X) :
    strangSplitStep φR SD dt v = φR (dt / 2) (SD.realOperator dt (φR (dt / 2) v)) := rfl

/-- When the reaction flow is given by a `C₀`-semigroup `SR`, `godunovStep` coincides with
`SD.lieTrotterStep SR`. -/
theorem godunovStep_eq_lieTrotterStep (SR SD : StronglyContinuousSemigroup X) (dt : ℝ) (v : X) :
    godunovStep (fun s u ↦ SR.realOperator s u) SD dt v = SD.lieTrotterStep SR dt v := rfl

/-- When the reaction flow is given by a `C₀`-semigroup `SR`, `strangSplitStep` coincides with
`SR.strangStep SD`. -/
theorem strangSplitStep_eq_strangStep (SR SD : StronglyContinuousSemigroup X) (dt : ℝ) (v : X) :
    strangSplitStep (fun s u ↦ SR.realOperator s u) SD dt v = SR.strangStep SD dt v := rfl

variable [CompleteSpace X]

/-- Any bounded linear reaction operator `A_R : X →L[ℝ] X` generates the reaction semiflow
`t ↦ (ofBounded A_R).realOperator t`. -/
theorem isReactionFlow_ofBounded (A_R : X →L[ℝ] X) :
    IsReactionFlow A_R
      (fun t v ↦ (StronglyContinuousSemigroup.ofBounded A_R).realOperator t v) := by
  intro v
  refine ⟨by dsimp only; rw [StronglyContinuousSemigroup.realOperator_zero,
    ContinuousLinearMap.id_apply], fun t ht ↦ ?_⟩
  have hderiv : HasDerivAt (fun s ↦ NormedSpace.exp (s • A_R) v)
      (A_R (NormedSpace.exp (t • A_R) v)) t := by
    simpa [ContinuousLinearMap.mul_def] using
      (hasDerivAt_exp_smul_const' A_R t).clm_apply (hasDerivAt_const t v)
  have hcongr :
      (fun s ↦ (StronglyContinuousSemigroup.ofBounded A_R).realOperator s v) =ᶠ[𝓝[Set.Ici t] t]
        fun s ↦ NormedSpace.exp (s • A_R) v := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A_R (ht.trans hs)]
  dsimp only
  rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A_R ht]
  exact hderiv.hasDerivWithinAt.congr_of_eventuallyEq hcongr
    (by rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A_R ht])

/-- Uniqueness of the bounded-linear reaction flow on `[0, ∞)`: every continuous reaction flow
for `A_R` agrees with `(ofBounded A_R).realOperator t v`. -/
theorem isReactionFlow_unique_ofBounded {A_R : X →L[ℝ] X} {φR : ℝ → X → X}
    (hflow : IsReactionFlow A_R φR) (hcont : ∀ v, ContinuousOn (fun s ↦ φR s v) (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (v : X) :
    φR t v = (StronglyContinuousSemigroup.ofBounded A_R).realOperator t v := by
  rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A_R ht]
  have h := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt (A := A_R)
    (hcont v) (fun s hs ↦ (hflow v).2 s hs) ht
  rwa [(hflow v).1] at h

/-- Global first-order `O(dt)` error bound for Godunov (Lie–Trotter) splitting of bounded
diffusion `A_D` and linearized reaction `A_R` on a Banach space `X`. -/
theorem monodomain_godunov_global_error_le (A_D A_R : X →L[ℝ] X) {dt T : ℝ} (hdt : 0 ≤ dt)
    {n : ℕ} (hnT : (n : ℝ) * dt ≤ T) (u₀ : X) :
    ‖(((StronglyContinuousSemigroup.ofBounded A_D).lieTrotterStep
        (StronglyContinuousSemigroup.ofBounded A_R) dt) ^ n) u₀ -
      (StronglyContinuousSemigroup.ofBounded (A_D + A_R)).realOperator ((n : ℝ) * dt) u₀‖ ≤
      (‖clmCommutator A_D A_R‖ / 2) * ((n : ℝ) * dt) * dt *
        Real.exp (2 * max (max ‖A_D‖ ‖A_R‖) (max ‖A_D + A_R‖ 0) * T) * ‖u₀‖ :=
  StronglyContinuousSemigroup.norm_lieTrotterStep_ofBounded_pow_sub_le
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound A_D)
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound A_R)
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound (A_D + A_R))
    hdt hnT u₀

/-- Global second-order `O(dt^2)` error bound for Strang splitting `S_R(dt/2) S_D(dt) S_R(dt/2)`
of linearized reaction `A_R` and bounded diffusion `A_D` on a Banach space `X`. -/
theorem monodomain_strang_global_error_le (A_D A_R : X →L[ℝ] X) {dt T : ℝ} (hdt : 0 ≤ dt)
    {n : ℕ} (hnT : (n : ℝ) * dt ≤ T) (u₀ : X) :
    ‖(((StronglyContinuousSemigroup.ofBounded A_R).strangStep
        (StronglyContinuousSemigroup.ofBounded A_D) dt) ^ n) u₀ -
      (StronglyContinuousSemigroup.ofBounded (A_R + A_D)).realOperator ((n : ℝ) * dt) u₀‖ ≤
      (‖clmCommutator A_R (clmCommutator A_R A_D)‖ / 24 +
        ‖clmCommutator A_D (clmCommutator A_R A_D)‖ / 12) * ((n : ℝ) * dt) * dt ^ 2 *
        Real.exp (2 * max (max ‖A_R‖ ‖A_D‖) (max ‖A_R + A_D‖ 0) * T) * ‖u₀‖ :=
  StronglyContinuousSemigroup.norm_strangStep_ofBounded_pow_sub_le
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound A_R)
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound A_D)
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound (A_R + A_D))
    hdt hnT u₀

end BanachSplitting

section SemidiscreteFPM

variable {N : ℕ}

/-- Semidiscrete FPM diffusion matrix `-(C⁻¹ * K)` from the matrix equation `C V̇ + K V = 0`. -/
def semidiscreteDiffusionMatrix (C K : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  -(C⁻¹ * K)

/-- Definitional unfolding of `semidiscreteDiffusionMatrix`. -/
lemma semidiscreteDiffusionMatrix_def (C K : Matrix (Fin N) (Fin N) ℝ) :
    semidiscreteDiffusionMatrix C K = -(C⁻¹ * K) := rfl

/-- Bounded linear diffusion operator `-C⁻¹ K` on the finite-dimensional FPM nodal space
`Fin N → ℝ`. -/
def semidiscreteDiffusionOp (C K : Matrix (Fin N) (Fin N) ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  (Matrix.toLin' (semidiscreteDiffusionMatrix C K)).toContinuousLinearMap

/-- Definitional unfolding of `semidiscreteDiffusionOp`. -/
lemma semidiscreteDiffusionOp_def (C K : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    semidiscreteDiffusionOp C K v = -(C⁻¹ * K) *ᵥ v := rfl

/-- Evaluation formula for `semidiscreteDiffusionOp`. -/
@[simp, grind =]
lemma semidiscreteDiffusionOp_apply (C K : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    semidiscreteDiffusionOp C K v = -(C⁻¹ * K) *ᵥ v := rfl

/-- When the capacity matrix `C` is invertible (`IsUnit C`), the bounded semigroup orbit
`t ↦ (ofBounded (semidiscreteDiffusionOp C K)).realOperator t V₀` solves the semidiscrete FPM
diffusion ODE `C *ᵥ V̇(t) + K *ᵥ V(t) = 0`. -/
theorem semidiscreteDiffusionOp_ode {C K : Matrix (Fin N) (Fin N) ℝ} (hC : IsUnit C)
    (V₀ : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let A_D := semidiscreteDiffusionOp C K
    let V_diff := (StronglyContinuousSemigroup.ofBounded A_D).realOperator t V₀
    HasDerivAt (fun s ↦ NormedSpace.exp (s • A_D) V₀) (A_D V_diff) t ∧
      C *ᵥ (A_D V_diff) + K *ᵥ V_diff = 0 := by
  let A_D := semidiscreteDiffusionOp C K
  let V_diff := (StronglyContinuousSemigroup.ofBounded A_D).realOperator t V₀
  have hderiv : HasDerivAt (fun s ↦ NormedSpace.exp (s • A_D) V₀) (A_D V_diff) t := by
    rw [show V_diff = NormedSpace.exp (t • A_D) V₀ from
      StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg A_D ht V₀]
    simpa [ContinuousLinearMap.mul_def] using
      (hasDerivAt_exp_smul_const' A_D t).clm_apply (hasDerivAt_const t V₀)
  refine ⟨hderiv, ?_⟩
  rw [semidiscreteDiffusionOp_apply, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det C).mp hC)]
  simp

/-- When the capacity matrix `C` is positive definite, the bounded semigroup orbit of `-C⁻¹ K`
solves `C *ᵥ V̇(t) + K *ᵥ V(t) = 0`. -/
theorem semidiscreteDiffusionOp_ode_of_posDef {C K : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef)
    (V₀ : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let A_D := semidiscreteDiffusionOp C K
    let V_diff := (StronglyContinuousSemigroup.ofBounded A_D).realOperator t V₀
    HasDerivAt (fun s ↦ NormedSpace.exp (s • A_D) V₀) (A_D V_diff) t ∧
      C *ᵥ (A_D V_diff) + K *ᵥ V_diff = 0 :=
  semidiscreteDiffusionOp_ode hC.isUnit V₀ ht

/-- Discrete Godunov splitting step on the semidiscrete FPM space `Fin N → ℝ`. -/
def semidiscreteGodunovOp (C K : Matrix (Fin N) (Fin N) ℝ)
    (A_R : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) (dt : ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  (StronglyContinuousSemigroup.ofBounded (semidiscreteDiffusionOp C K)).lieTrotterStep
    (StronglyContinuousSemigroup.ofBounded A_R) dt

/-- Discrete Strang splitting step on the semidiscrete FPM space `Fin N → ℝ`. -/
def semidiscreteStrangOp (C K : Matrix (Fin N) (Fin N) ℝ)
    (A_R : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) (dt : ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  (StronglyContinuousSemigroup.ofBounded A_R).strangStep
    (StronglyContinuousSemigroup.ofBounded (semidiscreteDiffusionOp C K)) dt

/-- First-order `O(dt)` global convergence bound for Godunov splitting on the semidiscrete FPM
monodomain system `(-C⁻¹ K) + A_R` on `Fin N → ℝ`. -/
theorem semidiscrete_godunov_global_convergence (C K : Matrix (Fin N) (Fin N) ℝ)
    (A_R : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) {dt T : ℝ} (hdt : 0 ≤ dt) {n : ℕ}
    (hnT : (n : ℝ) * dt ≤ T) (V₀ : Fin N → ℝ) :
    ‖((semidiscreteGodunovOp C K A_R dt) ^ n) V₀ -
      (StronglyContinuousSemigroup.ofBounded (semidiscreteDiffusionOp C K + A_R)).realOperator
        ((n : ℝ) * dt) V₀‖ ≤
      (‖clmCommutator (semidiscreteDiffusionOp C K) A_R‖ / 2) * T * dt *
        Real.exp (2 * max (max ‖semidiscreteDiffusionOp C K‖ ‖A_R‖)
          (max ‖semidiscreteDiffusionOp C K + A_R‖ 0) * T) * ‖V₀‖ := by
  have hbase := monodomain_godunov_global_error_le (semidiscreteDiffusionOp C K) A_R hdt hnT V₀
  refine hbase.trans ?_
  have h1 : 0 ≤ (‖clmCommutator (semidiscreteDiffusionOp C K) A_R‖ / 2) := by positivity
  have h2 : 0 ≤ Real.exp (2 * max (max ‖semidiscreteDiffusionOp C K‖ ‖A_R‖)
      (max ‖semidiscreteDiffusionOp C K + A_R‖ 0) * T) * ‖V₀‖ := by positivity
  gcongr

/-- Second-order `O(dt^2)` global convergence bound for Strang splitting on the semidiscrete FPM
monodomain system `A_R + (-C⁻¹ K)` on `Fin N → ℝ`. -/
theorem semidiscrete_strang_global_convergence (C K : Matrix (Fin N) (Fin N) ℝ)
    (A_R : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) {dt T : ℝ} (hdt : 0 ≤ dt) {n : ℕ}
    (hnT : (n : ℝ) * dt ≤ T) (V₀ : Fin N → ℝ) :
    ‖((semidiscreteStrangOp C K A_R dt) ^ n) V₀ -
      (StronglyContinuousSemigroup.ofBounded (A_R + semidiscreteDiffusionOp C K)).realOperator
        ((n : ℝ) * dt) V₀‖ ≤
      (‖clmCommutator A_R (clmCommutator A_R (semidiscreteDiffusionOp C K))‖ / 24 +
        ‖clmCommutator (semidiscreteDiffusionOp C K)
          (clmCommutator A_R (semidiscreteDiffusionOp C K))‖ / 12) * T * dt ^ 2 *
        Real.exp (2 * max (max ‖A_R‖ ‖semidiscreteDiffusionOp C K‖)
          (max ‖A_R + semidiscreteDiffusionOp C K‖ 0) * T) * ‖V₀‖ := by
  have hbase := monodomain_strang_global_error_le (semidiscreteDiffusionOp C K) A_R hdt hnT V₀
  refine hbase.trans ?_
  have h1 : 0 ≤ ‖clmCommutator A_R (clmCommutator A_R (semidiscreteDiffusionOp C K))‖ / 24 +
      ‖clmCommutator (semidiscreteDiffusionOp C K)
        (clmCommutator A_R (semidiscreteDiffusionOp C K))‖ / 12 := by positivity
  have h2 : 0 ≤ dt ^ 2 := sq_nonneg dt
  have h3 : 0 ≤ Real.exp (2 * max (max ‖A_R‖ ‖semidiscreteDiffusionOp C K‖)
      (max ‖A_R + semidiscreteDiffusionOp C K‖ 0) * T) * ‖V₀‖ := by positivity
  gcongr

end SemidiscreteFPM

end OperatorSplitting

/-! ## 4. 2D Ventricular and 3D Cuboid Cardiac Benchmark Witnesses -/

section CardiacBenchmarks

/-- Unit fiber orientation along the x-axis for the 2D ventricular tissue benchmark. -/
def ventricular2DFiber : Fin 2 → ℝ := ![1, 0]

/-- Definitional formula for `ventricular2DFiber`. -/
theorem ventricular2DFiber_def : ventricular2DFiber = ![1, 0] := rfl

/-- 2D ventricular diffusion tensor (`d₀ = 0.0013` cm²/ms, `ρ = 0.15`, fibers along x-axis). -/
def ventricular2DDiffusionMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  fiberDiffusionMatrix 0.0013 0.15 ventricular2DFiber

/-- Explicit entrywise matrix form `diag(0.0013, 0.000195)` for `ventricular2DDiffusionMatrix`. -/
theorem ventricular2DDiffusionMatrix_eq :
    ventricular2DDiffusionMatrix = !![0.0013, 0; 0, 0.000195] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ventricular2DDiffusionMatrix, ventricular2DFiber, fiberDiffusionMatrix_apply]; norm_num

/-- Unit-norm verification for `ventricular2DFiber`. -/
theorem norm_ventricular2DFiber : ‖WithLp.toLp 2 ventricular2DFiber‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [ventricular2DFiber]

/-- Strict positive definiteness of `ventricular2DDiffusionMatrix`. -/
theorem ventricular2DDiffusionMatrix_posDef : ventricular2DDiffusionMatrix.PosDef :=
  posDef_fiberDiffusionMatrix (by norm_num) (by norm_num) (by norm_num) ventricular2DFiber

/-- Mean diagonal conductivity `barD = 0.0007475` of `ventricular2DDiffusionMatrix`. -/
theorem ventricular2DDiffusionMatrix_diagonalMean :
    diagonalMean ventricular2DDiffusionMatrix = 0.0007475 := by
  rw [ventricular2DDiffusionMatrix,
    diagonalMean_fiberDiffusionMatrix_of_norm_eq_one 0.0013 0.15 norm_ventricular2DFiber]
  norm_num

/-- Exact eigenvalues (`0.0013` and `0.000195`) of `ventricular2DDiffusionMatrix`. -/
theorem ventricular2DDiffusionMatrix_eigenvalues₀ (i : Fin (Fintype.card (Fin 2))) :
    (fiberDiffusionMatrix_isHermitian 0.0013 0.15 ventricular2DFiber).eigenvalues₀ i =
      if (i : ℕ) = 0 then 0.0013 else 0.000195 := by
  rw [eigenvalues₀_fiberDiffusionMatrix_of_norm_eq_one (by norm_num) (by norm_num)
    norm_ventricular2DFiber i]
  norm_num

/-- Real spectrum `{0.0013, 0.000195}` of `ventricular2DDiffusionMatrix`. -/
theorem ventricular2DDiffusionMatrix_spectrum :
    spectrum ℝ ventricular2DDiffusionMatrix = {0.0013, 0.000195} := by
  have hm : (0.0013 : ℝ) * 0.15 = 0.000195 := by norm_num
  have hspec := spectrum_fiberDiffusionMatrix_of_norm_eq_one (d := 2) le_rfl
    (d₀ := 0.0013) (ρ := 0.15) (by norm_num) (by norm_num) norm_ventricular2DFiber
  simpa [ventricular2DDiffusionMatrix, hm] using hspec

/-- Unit fiber orientation along the z-axis for the 3D cuboid benchmark. -/
def cuboid3DFiber : Fin 3 → ℝ := ![0, 0, 1]

/-- Definitional formula for `cuboid3DFiber`. -/
theorem cuboid3DFiber_def : cuboid3DFiber = ![0, 0, 1] := rfl

/-- 3D cuboid diffusion tensor (`d₀ = 0.00115` cm²/ms, `ρ = 0.12`, fibers along z-axis). -/
def cuboid3DDiffusionMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  fiberDiffusionMatrix 0.00115 0.12 cuboid3DFiber

/-- Explicit entrywise matrix form `diag(0.000138, 0.000138, 0.00115)` for
`cuboid3DDiffusionMatrix`. -/
theorem cuboid3DDiffusionMatrix_eq :
    cuboid3DDiffusionMatrix = !![0.000138, 0, 0; 0, 0.000138, 0; 0, 0, 0.00115] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cuboid3DDiffusionMatrix, cuboid3DFiber, fiberDiffusionMatrix_apply] <;> norm_num

/-- Unit-norm verification for `cuboid3DFiber`. -/
theorem norm_cuboid3DFiber : ‖WithLp.toLp 2 cuboid3DFiber‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [cuboid3DFiber]

/-- Strict positive definiteness of `cuboid3DDiffusionMatrix`. -/
theorem cuboid3DDiffusionMatrix_posDef : cuboid3DDiffusionMatrix.PosDef :=
  posDef_fiberDiffusionMatrix (by norm_num) (by norm_num) (by norm_num) cuboid3DFiber

/-- Mean diagonal conductivity `barD = 0.001426 / 3` of `cuboid3DDiffusionMatrix`. -/
theorem cuboid3DDiffusionMatrix_diagonalMean :
    diagonalMean cuboid3DDiffusionMatrix = 0.001426 / 3 := by
  rw [cuboid3DDiffusionMatrix,
    diagonalMean_fiberDiffusionMatrix_of_norm_eq_one 0.00115 0.12 norm_cuboid3DFiber]
  norm_num

/-- Exact eigenvalues (`0.00115`, `0.000138`, `0.000138`) of `cuboid3DDiffusionMatrix`. -/
theorem cuboid3DDiffusionMatrix_eigenvalues₀ (i : Fin (Fintype.card (Fin 3))) :
    (fiberDiffusionMatrix_isHermitian 0.00115 0.12 cuboid3DFiber).eigenvalues₀ i =
      if (i : ℕ) = 0 then 0.00115 else 0.000138 := by
  rw [eigenvalues₀_fiberDiffusionMatrix_of_norm_eq_one (by norm_num) (by norm_num)
    norm_cuboid3DFiber i]
  norm_num

/-- Real spectrum `{0.00115, 0.000138}` of `cuboid3DDiffusionMatrix`. -/
theorem cuboid3DDiffusionMatrix_spectrum :
    spectrum ℝ cuboid3DDiffusionMatrix = {0.00115, 0.000138} := by
  have hm : (0.00115 : ℝ) * 0.12 = 0.000138 := by norm_num
  have hspec := spectrum_fiberDiffusionMatrix_of_norm_eq_one (d := 3) (by decide)
    (d₀ := 0.00115) (ρ := 0.12) (by norm_num) (by norm_num) norm_cuboid3DFiber
  simpa [cuboid3DDiffusionMatrix, hm] using hspec

end CardiacBenchmarks

end Papers.arxiv_2111_06975

end
