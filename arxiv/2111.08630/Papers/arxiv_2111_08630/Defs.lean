module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai,
   "Pattern-Division Multiplexing for Multi-User Continuous-Aperture MIMO", arXiv:2111.08630
   (2023 IEEE JSAC accepted version), https://arxiv.org/abs/2111.08630, DOI:
   https://doi.org/10.1109/JSAC.2023.3288244.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# System Model and Core Definitions for Multi-User Continuous-Aperture MIMO

This module defines the geometric, electromagnetic, communication, and Fourier-series objects for
downlink multi-user continuous-aperture MIMO (CAP-MIMO) pattern-division multiplexing (PDM).

## Main declarations

* `Papers.arxiv_2111_08630.Space3`, `FieldVec`, `ChannelMat`: canonical spatial points in `ℝ³`,
  tri-polarization complex field vectors in `ℂ³`, and `3 × 3` dyadic channel matrices.
* `Papers.arxiv_2111_08630.monochromaticCurrent`, `combinedCurrent`: time-harmonic current density
  and multi-user linear pattern superposition on the transmitter aperture.
* `Papers.arxiv_2111_08630.curlVec`, `helmholtzLHS`, `helmholtzRHS`, `electricField`,
  `transverseProj`, `freeSpaceGreen`, `farFieldGreen`: vector Helmholtz wave equation, Green's
  integral operator, and far-field dyadic Green's functions.
* `Papers.arxiv_2111_08630.receivedSignal`, `effectiveChannel`, `desiredChannel`,
  `interferenceCovariance`, `totalCovariance`, `userRate`, `sumRate`, `transmitPower`,
  `IsPowerFeasible`: multi-user signal model, positive-definite interference-plus-noise covariance
  matrices, achievable sum-rate, and transmit power constraint.
* `Papers.arxiv_2111_08630.apertureBox`, `apertureVolume`, `fourierBasisFun`, `patternCoeff`,
  `paperRawPatternCoeff`, `wavenumberChannel`, `wavenumberBox`, `reservedModeCount`,
  `suggestedCutoff`, `reconstructPattern`: rectangular aperture geometry, orthonormal Fourier basis,
  wavenumber channel/pattern coefficients, and finite-mode truncation.

## Source correspondence

* `arXiv:2111.08630` (2023 IEEE JSAC accepted version), Section II, Eqs. (1)–(10).
* `arXiv:2111.08630`, Section III-A, Eqs. (12), (14), (18), (19), the pattern reconstruction
  formula in Section IV-A, and Appendix A (far-field Green's function approximation).
* See `README.md` (`## Formalization Notes`) for notes on the Fourier coefficient normalization
  between `patternCoeff` and `paperRawPatternCoeff`.
-/

namespace Papers.arxiv_2111_08630

open MeasureTheory Complex Matrix
open scoped ComplexConjugate ENNReal ComplexOrder

public section

/-- Three-dimensional Euclidean spatial coordinates `ℝ³` equipped with the `L²` norm. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Tri-polarization complex field or current vector in `ℂ³` equipped with the `L²` inner product
`⟪ψ, v⟫ = ψᴴ v`. -/
abbrev FieldVec : Type := EuclideanSpace ℂ (Fin 3)

/-- Three-by-three complex dyadic Green's or covariance matrix `ℂ^{3×3}`. -/
abbrev ChannelMat : Type := Matrix (Fin 3) (Fin 3) ℂ

/-- Helper constructing a `Space3` vector from three real coordinates. -/
noncomputable def space3Mk (x y z : ℝ) : Space3 :=
  WithLp.toLp 2 ![x, y, z]

@[simp]
lemma space3Mk_zero (x y z : ℝ) : space3Mk x y z 0 = x := by rfl

@[simp]
lemma space3Mk_one (x y z : ℝ) : space3Mk x y z 1 = y := by rfl

@[simp]
lemma space3Mk_two (x y z : ℝ) : space3Mk x y z 2 = z := by rfl

/-- Helper constructing a `FieldVec` vector from three complex coordinates. -/
noncomputable def fieldVecMk (x y z : ℂ) : FieldVec :=
  WithLp.toLp 2 ![x, y, z]

@[simp]
lemma fieldVecMk_zero (x y z : ℂ) : fieldVecMk x y z 0 = x := by rfl

@[simp]
lemma fieldVecMk_one (x y z : ℂ) : fieldVecMk x y z 1 = y := by rfl

@[simp]
lemma fieldVecMk_two (x y z : ℂ) : fieldVecMk x y z 2 = z := by rfl

/-- Action of a `3 × 3` complex matrix on a tri-polarization vector `v ∈ ℂ³`. -/
noncomputable def matAct (M : ChannelMat) (v : FieldVec) : FieldVec :=
  M.toEuclideanLin v

lemma matAct_def (M : ChannelMat) (v : FieldVec) : matAct M v = M.toEuclideanLin v := by rfl

@[simp]
lemma matAct_ofLp (M : ChannelMat) (v : FieldVec) :
    (matAct M v).ofLp = M *ᵥ v.ofLp := by rfl

@[simp]
lemma matAct_zero_right (M : ChannelMat) : matAct M 0 = 0 :=
  map_zero M.toEuclideanLin

@[simp]
lemma matAct_zero_left (v : FieldVec) : matAct 0 v = 0 := by
  simp [matAct]

@[simp]
lemma matAct_one (v : FieldVec) : matAct 1 v = v := by
  simp [matAct]

@[simp]
lemma matAct_add_right (M : ChannelMat) (u v : FieldVec) :
    matAct M (u + v) = matAct M u + matAct M v :=
  map_add M.toEuclideanLin u v

@[simp]
lemma matAct_add_left (M N : ChannelMat) (v : FieldVec) :
    matAct (M + N) v = matAct M v + matAct N v := by
  simp [matAct]

@[simp]
lemma matAct_smul_right (M : ChannelMat) (c : ℂ) (v : FieldVec) :
    matAct M (c • v) = c • matAct M v :=
  map_smul M.toEuclideanLin c v

@[simp]
lemma matAct_smul_left (c : ℂ) (M : ChannelMat) (v : FieldVec) :
    matAct (c • M) v = c • matAct M v := by
  simp [matAct]

@[simp]
lemma matAct_mul (M N : ChannelMat) (v : FieldVec) :
    matAct (M * N) v = matAct M (matAct N v) := by
  simp [matAct]

lemma inner_matAct_right (u : FieldVec) (M : ChannelMat) (v : FieldVec) :
    inner ℂ u (matAct M v) = star u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, matAct_ofLp, dotProduct_comm]

lemma inner_matAct_adj (u : FieldVec) (M : ChannelMat) (v : FieldVec) :
    inner ℂ u (matAct M v) = inner ℂ (matAct Mᴴ u) v := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, matAct_ofLp, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three]
  ring

/-- Rank-one outer product matrix `u vᴴ ∈ ℂ^{3×3}` of two field vectors `u, v ∈ ℂ³`. -/
noncomputable def outerMat (u v : FieldVec) : ChannelMat :=
  Matrix.vecMulVec u.ofLp (star v.ofLp)

lemma outerMat_def (u v : FieldVec) : outerMat u v = Matrix.vecMulVec u.ofLp (star v.ofLp) := by
  rfl

@[simp]
lemma outerMat_apply (u v : FieldVec) (i j : Fin 3) :
    outerMat u v i j = u i * conj (v j) := by
  simp [outerMat, Matrix.vecMulVec_apply]

@[simp]
lemma outerMat_conjTranspose (u v : FieldVec) : (outerMat u v)ᴴ = outerMat v u := by
  ext i j
  simp [outerMat, Matrix.vecMulVec_apply, mul_comm]

lemma isHermitian_outerMat_self (u : FieldVec) : (outerMat u u).IsHermitian :=
  outerMat_conjTranspose u u

lemma posSemidef_outerMat_self (u : FieldVec) : (outerMat u u).PosSemidef := by
  simpa [outerMat] using Matrix.posSemidef_vecMulVec_self_star u.ofLp

@[simp]
lemma matAct_outerMat (u v w : FieldVec) :
    matAct (outerMat u v) w = (inner ℂ v w) • u := by
  ext i
  simp [matAct, outerMat, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    EuclideanSpace.inner_eq_star_dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

/-- Time-harmonic real monochromatic current density `j(s, t) = Re{j(s) e^{-i 2π f t}}` in `ℝ³`. -/
noncomputable def monochromaticCurrent (j : Space3 → FieldVec) (f t : ℝ) (s : Space3) : Space3 :=
  WithLp.toLp 2 fun i ↦ ((Complex.exp (-Complex.I * (2 * Real.pi * f * t)) • j s) i).re

lemma monochromaticCurrent_def (j : Space3 → FieldVec) (f t : ℝ) (s : Space3) :
    monochromaticCurrent j f t s =
      WithLp.toLp 2 fun i ↦
        ((Complex.exp (-Complex.I * (2 * Real.pi * f * t)) • j s) i).re := by
  rfl

@[simp]
lemma monochromaticCurrent_apply (j : Space3 → FieldVec) (f t : ℝ) (s : Space3) (i : Fin 3) :
    monochromaticCurrent j f t s i =
      (Complex.exp (-Complex.I * (2 * Real.pi * f * t)) * j s i).re := by rfl

/-- Multi-user linear superposition current density `j(s) = ∑_{k=1}^K x_k θ_k(s)` on the
transmitter aperture. -/
noncomputable def combinedCurrent {K : ℕ} (θ : Fin K → Space3 → FieldVec) (x : Fin K → ℂ)
    (s : Space3) : FieldVec :=
  ∑ k : Fin K, x k • θ k s

lemma combinedCurrent_def {K : ℕ} (θ : Fin K → Space3 → FieldVec) (x : Fin K → ℂ) (s : Space3) :
    combinedCurrent θ x s = ∑ k : Fin K, x k • θ k s := by rfl

@[simp]
lemma combinedCurrent_apply {K : ℕ} (θ : Fin K → Space3 → FieldVec) (x : Fin K → ℂ)
    (s : Space3) (i : Fin 3) :
    combinedCurrent θ x s i = ∑ k : Fin K, x k * θ k s i := by
  simp [combinedCurrent]

/-- Spatial curl `∇ × F` of a complex three-component vector field `F : ℝ³ → ℂ³`, defined via the
real Fréchet derivative `fderiv ℝ F`. -/
noncomputable def curlVec (F : Space3 → FieldVec) (r : Space3) : FieldVec :=
  let dF := fderiv ℝ F r
  let e0 : Space3 := EuclideanSpace.single 0 1
  let e1 : Space3 := EuclideanSpace.single 1 1
  let e2 : Space3 := EuclideanSpace.single 2 1
  fieldVecMk
    (dF e1 2 - dF e2 1)
    (dF e2 0 - dF e0 2)
    (dF e0 1 - dF e1 0)

lemma curlVec_def (F : Space3 → FieldVec) (r : Space3) :
    curlVec F r =
      fieldVecMk
        (fderiv ℝ F r (EuclideanSpace.single 1 1) 2 -
          fderiv ℝ F r (EuclideanSpace.single 2 1) 1)
        (fderiv ℝ F r (EuclideanSpace.single 2 1) 0 -
          fderiv ℝ F r (EuclideanSpace.single 0 1) 2)
        (fderiv ℝ F r (EuclideanSpace.single 0 1) 1 -
          fderiv ℝ F r (EuclideanSpace.single 1 1) 0) := by rfl

/-- Left-hand side `∇ × (∇ × e)(r) - κ₀² e(r)` of the vector Helmholtz wave equation. -/
noncomputable def helmholtzLHS (κ₀ : ℝ) (e : Space3 → FieldVec) (r : Space3) : FieldVec :=
  curlVec (curlVec e) r - ((κ₀ : ℂ) ^ 2) • e r

lemma helmholtzLHS_def (κ₀ : ℝ) (e : Space3 → FieldVec) (r : Space3) :
    helmholtzLHS κ₀ e r = curlVec (curlVec e) r - ((κ₀ : ℂ) ^ 2) • e r := by rfl

/-- Right-hand side `i κ₀ Z₀ j(r)` of the inhomogeneous vector Helmholtz wave equation. -/
noncomputable def helmholtzRHS (κ₀ Z₀ : ℝ) (j : Space3 → FieldVec) (r : Space3) : FieldVec :=
  (Complex.I * (κ₀ : ℂ) * (Z₀ : ℂ)) • j r

lemma helmholtzRHS_def (κ₀ Z₀ : ℝ) (j : Space3 → FieldVec) (r : Space3) :
    helmholtzRHS κ₀ Z₀ j r = (Complex.I * (κ₀ : ℂ) * (Z₀ : ℂ)) • j r := by rfl

/-- Predicate stating that `(e, j)` satisfies the inhomogeneous vector Helmholtz equation at `r`. -/
def SatisfiesHelmholtzAt (κ₀ Z₀ : ℝ) (e j : Space3 → FieldVec) (r : Space3) : Prop :=
  helmholtzLHS κ₀ e r = helmholtzRHS κ₀ Z₀ j r

@[simp]
lemma satisfiesHelmholtzAt_iff (κ₀ Z₀ : ℝ) (e j : Space3 → FieldVec) (r : Space3) :
    SatisfiesHelmholtzAt κ₀ Z₀ e j r ↔ helmholtzLHS κ₀ e r = helmholtzRHS κ₀ Z₀ j r := by rfl

/-- Radiated electric field `e(r) = ∫ G(r, s) j(s) dμ(s)` induced by current `j` over aperture
measure `μ`. -/
noncomputable def electricField (μ : Measure Space3) (G : Space3 → Space3 → ChannelMat)
    (j : Space3 → FieldVec) (r : Space3) : FieldVec :=
  ∫ s, matAct (G r s) (j s) ∂μ

lemma electricField_def (μ : Measure Space3) (G : Space3 → Space3 → ChannelMat)
    (j : Space3 → FieldVec) (r : Space3) :
    electricField μ G j r = ∫ s, matAct (G r s) (j s) ∂μ := by rfl

/-- Transverse projection matrix `I₃ - (d dᵀ) / ‖d‖² ∈ ℂ^{3×3}` orthogonal to a real displacement
vector `d ∈ ℝ³` (returning `I₃` if `d = 0`). -/
noncomputable def transverseProj (d : Space3) : ChannelMat :=
  if d = 0 then 1
  else 1 - (((‖d‖ ^ 2 : ℝ) : ℂ)⁻¹) • Matrix.of fun i j ↦ (d i : ℂ) * (d j : ℂ)

lemma transverseProj_def (d : Space3) :
    transverseProj d =
      if d = 0 then 1
      else 1 - (((‖d‖ ^ 2 : ℝ) : ℂ)⁻¹) • Matrix.of fun i j ↦ (d i : ℂ) * (d j : ℂ) := by rfl

@[simp]
lemma transverseProj_zero : transverseProj 0 = 1 := by
  simp [transverseProj]

lemma transverseProj_of_ne_zero {d : Space3} (hd : d ≠ 0) :
    transverseProj d =
      1 - (((‖d‖ ^ 2 : ℝ) : ℂ)⁻¹) • Matrix.of fun i j ↦ (d i : ℂ) * (d j : ℂ) := by
  simp [transverseProj, hd]

/-- Far-field dyadic Green's function in an unbounded homogeneous medium for `r ≠ s`. -/
noncomputable def freeSpaceGreen (κ₀ Z₀ : ℝ) (r s : Space3) : ChannelMat :=
  if r = s then 0
  else
    let dist : ℝ := ‖r - s‖
    ((Complex.I * (κ₀ : ℂ) * (Z₀ : ℂ) / (4 * Real.pi)) *
      (Complex.exp (Complex.I * (κ₀ : ℂ) * (dist : ℂ)) / (dist : ℂ))) •
      transverseProj (r - s)

lemma freeSpaceGreen_def (κ₀ Z₀ : ℝ) (r s : Space3) :
    freeSpaceGreen κ₀ Z₀ r s =
      if r = s then 0
      else
        ((Complex.I * (κ₀ : ℂ) * (Z₀ : ℂ) / (4 * Real.pi)) *
          (Complex.exp (Complex.I * (κ₀ : ℂ) * (‖r - s‖ : ℂ)) / (‖r - s‖ : ℂ))) •
          transverseProj (r - s) := by rfl

/-- Unit spherical direction `(cos φ sin ϕ, sin φ sin ϕ, cos ϕ) ∈ ℝ³` for elevation angle `ϕ` and
azimuth angle `φ`. -/
noncomputable def sphericalDir (ϕ φ : ℝ) : Space3 :=
  space3Mk (Real.cos φ * Real.sin ϕ) (Real.sin φ * Real.sin ϕ) (Real.cos ϕ)

lemma sphericalDir_def (ϕ φ : ℝ) :
    sphericalDir ϕ φ =
      space3Mk (Real.cos φ * Real.sin ϕ) (Real.sin φ * Real.sin ϕ) (Real.cos ϕ) := by rfl

/-- Far-field plane-wave wavevector `κ(ϕ, φ) = κ₀ (cos φ sin ϕ, sin φ sin ϕ, cos ϕ) ∈ ℝ³`. -/
noncomputable def planeWaveVector (κ₀ ϕ φ : ℝ) : Space3 :=
  κ₀ • sphericalDir ϕ φ

lemma planeWaveVector_def (κ₀ ϕ φ : ℝ) :
    planeWaveVector κ₀ ϕ φ = κ₀ • sphericalDir ϕ φ := by rfl

/-- Asymptotic far-field plane-wave Green's function at radius `r > 0` and angles `(ϕ, φ)`. -/
noncomputable def farFieldGreen (κ₀ Z₀ r ϕ φ : ℝ) (s : Space3) : ChannelMat :=
  if r = 0 then 0
  else
    ((Complex.I * (κ₀ : ℂ) * (Z₀ : ℂ) / (4 * Real.pi)) *
      (Complex.exp (Complex.I * (κ₀ : ℂ) * (r : ℂ)) / (r : ℂ)) *
      Complex.exp (-Complex.I * (inner ℝ (planeWaveVector κ₀ ϕ φ) s : ℂ))) •
      transverseProj (r • sphericalDir ϕ φ)

lemma farFieldGreen_def (κ₀ Z₀ r ϕ φ : ℝ) (s : Space3) :
    farFieldGreen κ₀ Z₀ r ϕ φ s =
      if r = 0 then 0
      else
        ((Complex.I * (κ₀ : ℂ) * (Z₀ : ℂ) / (4 * Real.pi)) *
          (Complex.exp (Complex.I * (κ₀ : ℂ) * (r : ℂ)) / (r : ℂ)) *
          Complex.exp (-Complex.I * (inner ℝ (planeWaveVector κ₀ ϕ φ) s : ℂ))) •
          transverseProj (r • sphericalDir ϕ φ) := by rfl

/-- Effective channel vector `α_{k,j} = ∫ G_k(s) θ_j(s) dμ(s) ∈ ℂ³` from pattern `j` to user `k`. -/
noncomputable def effectiveChannel {K : ℕ} (μ : Measure Space3)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (k j : Fin K) : FieldVec :=
  ∫ s, matAct (G k s) (θ j s) ∂μ

lemma effectiveChannel_def {K : ℕ} (μ : Measure Space3)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) (k j : Fin K) :
    effectiveChannel μ G θ k j = ∫ s, matAct (G k s) (θ j s) ∂μ := by rfl

/-- Desired signal vector `α_k = ∫ G_k(s) θ_k(s) dμ(s) ∈ ℂ³` for user `k` (also denoted `β_k`). -/
noncomputable def desiredChannel {K : ℕ} (μ : Measure Space3)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (k : Fin K) : FieldVec :=
  effectiveChannel μ G θ k k

lemma desiredChannel_def {K : ℕ} (μ : Measure Space3)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) (k : Fin K) :
    desiredChannel μ G θ k = effectiveChannel μ G θ k k := by rfl

/-- Downlink received tri-polarization signal `y_k = e_k + n_k ∈ ℂ³` at user `k`. -/
noncomputable def receivedSignal {K : ℕ} (μ : Measure Space3)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (x : Fin K → ℂ) (noise : Fin K → FieldVec) (k : Fin K) : FieldVec :=
  (∫ s, matAct (G k s) (combinedCurrent θ x s) ∂μ) + noise k

lemma receivedSignal_def {K : ℕ} (μ : Measure Space3)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (x : Fin K → ℂ) (noise : Fin K → FieldVec) (k : Fin K) :
    receivedSignal μ G θ x noise k =
      (∫ s, matAct (G k s) (combinedCurrent θ x s) ∂μ) + noise k := by rfl

/-- Decomposition of user `k`'s received signal into desired signal, inter-user interference, and
additive noise when each `s ↦ G_k(s) θ_j(s)` is `μ`-integrable. -/
theorem receivedSignal_eq_desired_add_interference {K : ℕ} (μ : Measure Space3)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (x : Fin K → ℂ) (noise : Fin K → FieldVec) (k : Fin K)
    (hint : ∀ j : Fin K, Integrable (fun s ↦ matAct (G k s) (θ j s)) μ) :
    receivedSignal μ G θ x noise k =
      x k • desiredChannel μ G θ k +
        (∑ j ∈ Finset.univ.erase k, x j • effectiveChannel μ G θ k j) + noise k := by
  have hsum :
      (∫ s, matAct (G k s) (combinedCurrent θ x s) ∂μ) =
        ∑ j : Fin K, x j • effectiveChannel μ G θ k j := by
    have hlin : (fun s ↦ matAct (G k s) (combinedCurrent θ x s)) =
        fun s ↦ ∑ j : Fin K, x j • matAct (G k s) (θ j s) := by
      funext s
      rw [combinedCurrent_def, matAct_def, map_sum]
      simp [matAct_def]
    rw [hlin, integral_finsetSum Finset.univ
      (f := fun j s ↦ x j • matAct (G k s) (θ j s)) fun j _ ↦ (hint j).smul (x j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul, effectiveChannel]
  rw [receivedSignal, hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), desiredChannel]

/-- Interference-plus-noise covariance matrix `J_k = ∑_{j ≠ k} α_{k,j} α_{k,j}ᴴ + σ² I₃`. -/
noncomputable def interferenceCovariance {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) (k : Fin K) : ChannelMat :=
  (∑ j ∈ Finset.univ.erase k,
    outerMat (effectiveChannel μ G θ k j) (effectiveChannel μ G θ k j)) +
    ((σ ^ 2 : ℝ) : ℂ) • (1 : ChannelMat)

lemma interferenceCovariance_def {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) (k : Fin K) :
    interferenceCovariance μ σ G θ k =
      (∑ j ∈ Finset.univ.erase k,
        outerMat (effectiveChannel μ G θ k j) (effectiveChannel μ G θ k j)) +
        ((σ ^ 2 : ℝ) : ℂ) • (1 : ChannelMat) := by rfl

/-- Total received signal-plus-interference-plus-noise covariance matrix
`A_k = ∑_{j=1}^K α_{k,j} α_{k,j}ᴴ + σ² I₃ = J_k + α_k α_kᴴ`. -/
noncomputable def totalCovariance {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) (k : Fin K) : ChannelMat :=
  (∑ j : Fin K,
    outerMat (effectiveChannel μ G θ k j) (effectiveChannel μ G θ k j)) +
    ((σ ^ 2 : ℝ) : ℂ) • (1 : ChannelMat)

lemma totalCovariance_def {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) (k : Fin K) :
    totalCovariance μ σ G θ k =
      (∑ j : Fin K,
        outerMat (effectiveChannel μ G θ k j) (effectiveChannel μ G θ k j)) +
        ((σ ^ 2 : ℝ) : ℂ) • (1 : ChannelMat) := by rfl

/-- Decomposition `A_k = J_k + α_k α_kᴴ` relating total and interference-plus-noise covariances. -/
theorem totalCovariance_eq_add_desired {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) (k : Fin K) :
    totalCovariance μ σ G θ k =
      interferenceCovariance μ σ G θ k +
        outerMat (desiredChannel μ G θ k) (desiredChannel μ G θ k) := by
  rw [totalCovariance, interferenceCovariance, desiredChannel,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  abel

private lemma posSemidef_sum_outerMat {ι : Type*} (s : Finset ι) (v : ι → FieldVec) :
    (∑ j ∈ s, outerMat (v j) (v j)).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact Matrix.PosSemidef.zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (posSemidef_outerMat_self (v a)).add ih

private lemma posDef_smul_one_of_ne_zero {σ : ℝ} (hσ : σ ≠ 0) :
    (((σ ^ 2 : ℝ) : ℂ) • (1 : ChannelMat)).PosDef := by
  have hpos : (0 : ℝ) < σ ^ 2 := sq_pos_of_ne_zero hσ
  have h1 : (1 : ChannelMat).PosDef := Matrix.PosDef.one
  have heq : (((σ ^ 2 : ℝ) : ℂ) • (1 : ChannelMat)) = (σ ^ 2 : ℝ) • (1 : ChannelMat) := by
    ext i j
    simp [Complex.real_smul]
  rw [heq]
  exact h1.smul hpos

/-- For `σ ≠ 0`, the interference-plus-noise covariance `J_k` is strictly positive definite. -/
theorem posDef_interferenceCovariance {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) (k : Fin K) :
    (interferenceCovariance μ σ G θ k).PosDef := by
  rw [interferenceCovariance, add_comm]
  exact (posDef_smul_one_of_ne_zero hσ).add_posSemidef
    (posSemidef_sum_outerMat _ fun j ↦ effectiveChannel μ G θ k j)

/-- For `σ ≠ 0`, the total received covariance matrix `A_k` is strictly positive definite. -/
theorem posDef_totalCovariance {K : ℕ} (μ : Measure Space3) {σ : ℝ} (hσ : σ ≠ 0)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) (k : Fin K) :
    (totalCovariance μ σ G θ k).PosDef := by
  rw [totalCovariance, add_comm]
  exact (posDef_smul_one_of_ne_zero hσ).add_posSemidef
    (posSemidef_sum_outerMat _ fun j ↦ effectiveChannel μ G θ k j)

/-- Achievable rate `R_k = log₂ |det(I₃ + α_k α_kᴴ J_k⁻¹)|` of user `k` in bits/s/Hz. -/
noncomputable def userRate {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) (k : Fin K) : ℝ :=
  let αk := desiredChannel μ G θ k
  let Jk := interferenceCovariance μ σ G θ k
  Real.logb 2 ‖(1 + outerMat αk αk * Jk⁻¹).det‖

lemma userRate_def {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) (k : Fin K) :
    userRate μ σ G θ k =
      Real.logb 2
        ‖(1 + outerMat (desiredChannel μ G θ k) (desiredChannel μ G θ k) *
            (interferenceCovariance μ σ G θ k)⁻¹).det‖ := by rfl

/-- Achievable downlink sum-rate `R_sum = ∑_{k=1}^K log₂ |det(I₃ + α_k α_kᴴ J_k⁻¹)|`. -/
noncomputable def sumRate {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) : ℝ :=
  ∑ k : Fin K, userRate μ σ G θ k

lemma sumRate_def {K : ℕ} (μ : Measure Space3) (σ : ℝ)
    (G : Fin K → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) :
    sumRate μ σ G θ = ∑ k : Fin K, userRate μ σ G θ k := by rfl

/-- Sylvester determinant identity `det(I₃ + α αᴴ B) = 1 + αᴴ B α` for any vector `α ∈ ℂ³` and
matrix `B ∈ ℂ^{3×3}`. -/
theorem det_one_add_outerMat_mul (α : FieldVec) (B : ChannelMat) :
    (1 + outerMat α α * B).det = 1 + inner ℂ α (matAct B α) := by
  rw [Matrix.det_fin_three]
  simp [outerMat, Matrix.vecMulVec_apply, Matrix.mul_apply,
    EuclideanSpace.inner_eq_star_dotProduct, matAct_ofLp, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three]
  ring

/-- Pattern power `∫ ‖θ_k(s)‖² dμ(s)` allocated to user `k`. -/
noncomputable def userPower (μ : Measure Space3) (θk : Space3 → FieldVec) : ℝ :=
  ∫ s, ‖θk s‖ ^ 2 ∂μ

lemma userPower_def (μ : Measure Space3) (θk : Space3 → FieldVec) :
    userPower μ θk = ∫ s, ‖θk s‖ ^ 2 ∂μ := by rfl

/-- Total multi-user pattern power `∑_{k=1}^K ∫ ‖θ_k(s)‖² dμ(s)` on the CAP-MIMO aperture. -/
noncomputable def transmitPower {K : ℕ} (μ : Measure Space3)
    (θ : Fin K → Space3 → FieldVec) : ℝ :=
  ∑ k : Fin K, userPower μ (θ k)

lemma transmitPower_def {K : ℕ} (μ : Measure Space3) (θ : Fin K → Space3 → FieldVec) :
    transmitPower μ θ = ∑ k : Fin K, ∫ s, ‖θ k s‖ ^ 2 ∂μ := by rfl

/-- Feasibility predicate for the multi-user CAP-MIMO transmit power budget `P_T`: each pattern is
square-integrable on `(Space3, μ)` and total power satisfies `∑_k ∫ ‖θ_k(s)‖² dμ(s) ≤ P_T`. -/
def IsPowerFeasible {K : ℕ} (μ : Measure Space3) (P_T : ℝ)
    (θ : Fin K → Space3 → FieldVec) : Prop :=
  (∀ k : Fin K, MemLp (θ k) 2 μ) ∧ transmitPower μ θ ≤ P_T

@[simp]
lemma isPowerFeasible_iff {K : ℕ} (μ : Measure Space3) (P_T : ℝ)
    (θ : Fin K → Space3 → FieldVec) :
    IsPowerFeasible μ P_T θ ↔ (∀ k : Fin K, MemLp (θ k) 2 μ) ∧ transmitPower μ θ ≤ P_T := by
  rfl

/-- Closed axis-aligned 3D rectangular aperture box centered at `c` with side lengths `L`:
`S_T(c, L) = {s ∈ ℝ³ | ∀ i, |s_i - c_i| ≤ L_i / 2}`. -/
def apertureBox (c L : Space3) : Set Space3 :=
  {s : Space3 | ∀ i : Fin 3, |s i - c i| ≤ L i / 2}

lemma apertureBox_def (c L : Space3) :
    apertureBox c L = {s : Space3 | ∀ i : Fin 3, |s i - c i| ≤ L i / 2} := by rfl

@[simp]
lemma mem_apertureBox_iff (c L s : Space3) :
    s ∈ apertureBox c L ↔ ∀ i : Fin 3, |s i - c i| ≤ L i / 2 := by rfl

/-- Volume `A_T = L_x L_y L_z` of a 3D rectangular aperture with side-length vector `L`. -/
noncomputable def apertureVolume (L : Space3) : ℝ :=
  ∏ i : Fin 3, L i

lemma apertureVolume_def (L : Space3) : apertureVolume L = ∏ i : Fin 3, L i := by rfl

lemma apertureVolume_pos {L : Space3} (hL : ∀ i : Fin 3, 0 < L i) : 0 < apertureVolume L :=
  Finset.prod_pos fun i _ ↦ hL i

/-- Restricted Lebesgue measure on the rectangular aperture `apertureBox c L`. -/
noncomputable def apertureMeasure (c L : Space3) : Measure Space3 :=
  volume.restrict (apertureBox c L)

lemma apertureMeasure_def (c L : Space3) :
    apertureMeasure c L = volume.restrict (apertureBox c L) := by rfl

/-- Three-dimensional orthonormal Fourier basis function on an aperture of side lengths `L`:
`Ψ_n(s) = A_T^{-1/2} exp(2π i ∑_{i=0}^2 (n_i / L_i) (s_i - L_i / 2))`. -/
noncomputable def fourierBasisFun (L : Space3) (n : Fin 3 → ℤ) (s : Space3) : ℂ :=
  ((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ *
    Complex.exp
      (2 * Real.pi * Complex.I *
        ∑ i : Fin 3, ((n i : ℂ) / (L i : ℂ)) * ((s i : ℂ) - (L i : ℂ) / 2))

lemma fourierBasisFun_def (L : Space3) (n : Fin 3 → ℤ) (s : Space3) :
    fourierBasisFun L n s =
      ((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ *
        Complex.exp
          (2 * Real.pi * Complex.I *
            ∑ i : Fin 3, ((n i : ℂ) / (L i : ℂ)) * ((s i : ℂ) - (L i : ℂ) / 2)) := by rfl

/-- Orthonormal Fourier projection coefficient `w_{k,n} = ∫_{s ∈ S_T} conj(Ψ_n(s)) θ_k(s) ds`
consistent with Parseval energy conservation and continuous-discrete field transformation. -/
noncomputable def patternCoeff (c L : Space3) (θk : Space3 → FieldVec) (n : Fin 3 → ℤ) :
    FieldVec :=
  ∫ s in apertureBox c L, conj (fourierBasisFun L n s) • θk s

lemma patternCoeff_def (c L : Space3) (θk : Space3 → FieldVec) (n : Fin 3 → ℤ) :
    patternCoeff c L θk n = ∫ s in apertureBox c L, conj (fourierBasisFun L n s) • θk s := by
  rfl

/-- Literal unedited coefficient formula `(1 / √A_T) ∫_{s ∈ S_T} conj(Ψ_n(s)) θ_k(s) ds` carrying
the duplicate `1 / √A_T` prefactor outside the inner-product integral. -/
noncomputable def paperRawPatternCoeff (c L : Space3) (θk : Space3 → FieldVec)
    (n : Fin 3 → ℤ) : FieldVec :=
  ((Real.sqrt (apertureVolume L))⁻¹ : ℝ) • patternCoeff c L θk n

lemma paperRawPatternCoeff_def (c L : Space3) (θk : Space3 → FieldVec) (n : Fin 3 → ℤ) :
    paperRawPatternCoeff c L θk n =
      ((Real.sqrt (apertureVolume L))⁻¹ : ℝ) • patternCoeff c L θk n := by rfl

/-- Wavenumber-domain channel matrix `Ω_{k,n} = ∫_{s ∈ S_T} Ψ_n(s) G_k(s) ds ∈ ℂ^{3×3}`. -/
noncomputable def wavenumberChannel (c L : Space3) (Gk : Space3 → ChannelMat)
    (n : Fin 3 → ℤ) : ChannelMat :=
  Matrix.of fun p q ↦ ∫ s in apertureBox c L, Gk s p q * fourierBasisFun L n s

lemma wavenumberChannel_def (c L : Space3) (Gk : Space3 → ChannelMat) (n : Fin 3 → ℤ) :
    wavenumberChannel c L Gk n =
      Matrix.of fun p q ↦ ∫ s in apertureBox c L, Gk s p q * fourierBasisFun L n s := by rfl

@[simp]
lemma wavenumberChannel_apply (c L : Space3) (Gk : Space3 → ChannelMat)
    (n : Fin 3 → ℤ) (p q : Fin 3) :
    wavenumberChannel c L Gk n p q =
      ∫ s in apertureBox c L, Gk s p q * fourierBasisFun L n s := by rfl

/-- Finite symmetric wavenumber index box `[-N_x, N_x] × [-N_y, N_y] × [-N_z, N_z] ⊂ ℤ³`. -/
def wavenumberBox (N : Fin 3 → ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun i : Fin 3 ↦ Finset.Icc (-(N i : ℤ)) (N i : ℤ)

lemma wavenumberBox_def (N : Fin 3 → ℕ) :
    wavenumberBox N = Fintype.piFinset fun i : Fin 3 ↦ Finset.Icc (-(N i : ℤ)) (N i : ℤ) := by
  rfl

@[simp]
lemma mem_wavenumberBox_iff (N : Fin 3 → ℕ) (n : Fin 3 → ℤ) :
    n ∈ wavenumberBox N ↔ ∀ i : Fin 3, -(N i : ℤ) ≤ n i ∧ n i ≤ (N i : ℤ) := by
  simp [wavenumberBox]

/-- Total number `N_F = (2 N_x + 1)(2 N_y + 1)(2 N_z + 1)` of reserved Fourier modes. -/
def reservedModeCount (N : Fin 3 → ℕ) : ℕ :=
  ∏ i : Fin 3, (2 * N i + 1)

lemma reservedModeCount_def (N : Fin 3 → ℕ) :
    reservedModeCount N = ∏ i : Fin 3, (2 * N i + 1) := by rfl

@[simp]
theorem card_wavenumberBox (N : Fin 3 → ℕ) :
    (wavenumberBox N).card = reservedModeCount N := by
  rw [wavenumberBox, reservedModeCount, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Int.card_Icc]
  omega

/-- Suggested wavenumber truncation order `N_i = ⌈κ₀ L_i / (2π)⌉₊` along axis `i`. -/
noncomputable def suggestedCutoff (κ₀ Li : ℝ) : ℕ :=
  ⌈κ₀ * Li / (2 * Real.pi)⌉₊

lemma suggestedCutoff_def (κ₀ Li : ℝ) :
    suggestedCutoff κ₀ Li = ⌈κ₀ * Li / (2 * Real.pi)⌉₊ := by rfl

/-- Finite-mode pattern reconstruction `θ_k(s) = ∑_{n ∈ wavenumberBox N} Ψ_n(s) w_{k,n}`. -/
noncomputable def reconstructPattern (L : Space3) (N : Fin 3 → ℕ)
    (wk : (Fin 3 → ℤ) → FieldVec) (s : Space3) : FieldVec :=
  ∑ n ∈ wavenumberBox N, fourierBasisFun L n s • wk n

lemma reconstructPattern_def (L : Space3) (N : Fin 3 → ℕ)
    (wk : (Fin 3 → ℤ) → FieldVec) (s : Space3) :
    reconstructPattern L N wk s = ∑ n ∈ wavenumberBox N, fourierBasisFun L n s • wk n := by rfl

end

end Papers.arxiv_2111_08630
