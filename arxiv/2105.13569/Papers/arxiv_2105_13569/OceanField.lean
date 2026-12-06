module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nan Chen, Quanling Deng, and Samuel N. Stechmann, "Superfloe Parameterization with Physics
Constraints for Uncertainty Quantification of Sea Ice Floes", arXiv:2105.13569 (2021),
https://arxiv.org/abs/2105.13569. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
algorithms, identities, and errata analyses formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2105_13569.Defs
public import Papers.arxiv_2105_13569.OceanSpectrum
public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Periodic 2D Ocean Velocity Field, Spatial Calculus, and Spectral Energy (`arXiv:2105.13569`)

Doubly periodic inverse Fourier velocity reconstruction $u_o(x) = G(x)\hat{u}_o$, explicit spatial
Fréchet derivative, planar divergence and vorticity, geophysically balanced (GB) incompressibility,
and multiscale spectral energy ratios ($16/9$ and $1000/81$) from Chen, Deng, and Stechmann
(`arXiv:2105.13569`, Sections 2.3, 3, 4, and 5). Here `gbOceanMode` and `gravityOceanMode` store
unnormalized orthogonal polarization directions whereas `totalModalEnergy` sums stationary modal OU
variances $\sigma_m^2 / (2 d_m)$, matching `totalWeightedModalEnergy` on unit-normalized modes
(`unitGbOceanMode`).
-/

public section

namespace Papers.arxiv_2105_13569

open Filter MeasureTheory
open scoped RealInnerProductSpace

/-! ### 1. Inverse Fourier Reconstruction, Double Periodicity, and Spatial Calculus -/

/-- Continuous `ℝ`-linear exponent map `v ↦ i * (2π / L_d) * (k₁ v₀ + k₂ v₁)` into `ℂ`. -/
noncomputable def oceanWavePhaseCLM (domainLen : ℝ) (k : ℤ × ℤ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp
    ((2 * Real.pi / domainLen * (k.1 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
      (2 * Real.pi / domainLen * (k.2 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) 1))

/-- Definitional unfolding of `Papers.arxiv_2105_13569.oceanWavePhaseCLM`. -/
theorem oceanWavePhaseCLM_def (domainLen : ℝ) (k : ℤ × ℤ) :
    oceanWavePhaseCLM domainLen k = Complex.I • (Complex.ofRealCLM.comp
      ((2 * Real.pi / domainLen * (k.1 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * Real.pi / domainLen * (k.2 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) 1)) := by rfl

@[simp, grind =]
theorem oceanWavePhaseCLM_apply (domainLen : ℝ) (k : ℤ × ℤ) (v : EuclideanSpace ℝ (Fin 2)) :
    oceanWavePhaseCLM domainLen k v =
      Complex.I *
        (((2 * Real.pi / domainLen) * ((k.1 : ℝ) * v 0 + (k.2 : ℝ) * v 1) : ℝ) : ℂ) := by
  rw [oceanWavePhaseCLM_def]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, add_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, Complex.ofRealCLM_apply, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  ring

/-- Complex Fourier plane-wave factor `exp (i * (2π / L_d) * (k₁ x₀ + k₂ x₁))`. -/
noncomputable def oceanFourierPhase (domainLen : ℝ) (k : ℤ × ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ := Complex.exp (oceanWavePhaseCLM domainLen k x)

/-- Definitional unfolding of `Papers.arxiv_2105_13569.oceanFourierPhase`. -/
theorem oceanFourierPhase_def (domainLen : ℝ) (k : ℤ × ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    oceanFourierPhase domainLen k x = Complex.exp (Complex.I *
      (((2 * Real.pi / domainLen) * ((k.1 : ℝ) * x 0 + (k.2 : ℝ) * x 1) : ℝ) : ℂ)) := by
  rw [oceanFourierPhase, oceanWavePhaseCLM_apply]

@[simp, grind =] theorem oceanFourierPhase_zero (domainLen : ℝ) (k : ℤ × ℤ) :
    oceanFourierPhase domainLen k 0 = 1 := by simp [oceanFourierPhase_def]

/-- Every Fourier plane wave has unit modulus `‖oceanFourierPhase domainLen k x‖ = 1`. -/
@[simp, grind =]
theorem norm_oceanFourierPhase (domainLen : ℝ) (k : ℤ × ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖oceanFourierPhase domainLen k x‖ = 1 := by
  rw [oceanFourierPhase_def, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Double periodicity of `Papers.arxiv_2105_13569.oceanFourierPhase` under `(L_d n₀, L_d n₁)`. -/
theorem oceanFourierPhase_add_period {domainLen : ℝ} (hL : domainLen ≠ 0) (k : ℤ × ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) (n₀ n₁ : ℤ) :
    oceanFourierPhase domainLen k
        (x + WithLp.toLp 2 ![domainLen * (n₀ : ℝ), domainLen * (n₁ : ℝ)]) =
      oceanFourierPhase domainLen k x := by
  rw [oceanFourierPhase_def, oceanFourierPhase_def]
  have hshift :
      Complex.I * (((2 * Real.pi / domainLen) * ((k.1 : ℝ) *
        (x + WithLp.toLp 2 ![domainLen * (n₀ : ℝ), domainLen * (n₁ : ℝ)]) 0 + (k.2 : ℝ) *
        (x + WithLp.toLp 2 ![domainLen * (n₀ : ℝ), domainLen * (n₁ : ℝ)]) 1) : ℝ) : ℂ) =
        Complex.I * (((2 * Real.pi / domainLen) * ((k.1 : ℝ) * x 0 + (k.2 : ℝ) * x 1) : ℝ) : ℂ) +
          ((k.1 * n₀ + k.2 * n₁ : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add,
      Int.cast_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_intCast]
    field_simp [Complex.ofReal_ne_zero.mpr hL]; ring
  rw [hshift, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Real-valued 2D ocean velocity field `u_o(x) = G(x) û_o` via inverse Fourier transform. -/
noncomputable def oceanVelocityField (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ (∑ m ∈ s, uHat m * (modes m).polarization j *
    oceanFourierPhase domainLen (modes m).wavenumber x).re

/-- Definitional unfolding of `Papers.arxiv_2105_13569.oceanVelocityField`. -/
theorem oceanVelocityField_def (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    oceanVelocityField domainLen s modes uHat x = WithLp.toLp 2 fun j : Fin 2 ↦
      (∑ m ∈ s, uHat m * (modes m).polarization j *
        oceanFourierPhase domainLen (modes m).wavenumber x).re := by rfl

@[simp, grind =] theorem oceanVelocityField_apply (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    oceanVelocityField domainLen s modes uHat x j = (∑ m ∈ s, uHat m * (modes m).polarization j *
      oceanFourierPhase domainLen (modes m).wavenumber x).re := by rfl

@[simp, grind =] theorem oceanVelocityField_empty (domainLen : ℝ) {ι : Type*}
    (modes : ι → OceanModeSpec) (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    oceanVelocityField domainLen ∅ modes uHat x = 0 := by ext j; simp

@[simp, grind =] theorem oceanVelocityField_zero (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (x : EuclideanSpace ℝ (Fin 2)) :
    oceanVelocityField domainLen s modes 0 x = 0 := by ext j; simp

/-- **Double periodicity**: shifting `x` by `(L_d n₀, L_d n₁)` leaves `oceanVelocityField`
invariant whenever `0 < domainLen`. -/
theorem oceanVelocityField_add_period {domainLen : ℝ} (hL : 0 < domainLen) {ι : Type*}
    (s : Finset ι) (modes : ι → OceanModeSpec) (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2))
    (n₀ n₁ : ℤ) :
    oceanVelocityField domainLen s modes uHat
        (x + WithLp.toLp 2 ![domainLen * (n₀ : ℝ), domainLen * (n₁ : ℝ)]) =
      oceanVelocityField domainLen s modes uHat x := by
  ext j; simp only [oceanVelocityField_apply]
  refine congrArg Complex.re (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [oceanFourierPhase_add_period hL.ne' (modes m).wavenumber x n₀ n₁]

/-- Spatially uniform `(0, 0)` wavenumber modes yield a spatially constant velocity field. -/
theorem oceanVelocityField_const_of_wavenumber_zero (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (hk : ∀ m ∈ s, (modes m).wavenumber = (0, 0))
    (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    oceanVelocityField domainLen s modes uHat x = oceanVelocityField domainLen s modes uHat 0 := by
  ext j; simp only [oceanVelocityField_apply]
  refine congrArg Complex.re (Finset.sum_congr rfl fun m hm ↦ ?_)
  rw [hk m hm]; simp [oceanFourierPhase_def]

/-- Additivity of `Papers.arxiv_2105_13569.oceanVelocityField` in modal amplitudes `û_o`. -/
theorem oceanVelocityField_add (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (uHat₁ uHat₂ : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    oceanVelocityField domainLen s modes (uHat₁ + uHat₂) x =
      oceanVelocityField domainLen s modes uHat₁ x +
        oceanVelocityField domainLen s modes uHat₂ x := by
  ext j; simp only [oceanVelocityField_apply, PiLp.add_apply, Pi.add_apply, ← Complex.add_re]
  refine congrArg Complex.re ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Real scalar homogeneity of `Papers.arxiv_2105_13569.oceanVelocityField` in `û_o`. -/
theorem oceanVelocityField_smul (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (c : ℝ) (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    oceanVelocityField domainLen s modes (c • uHat) x =
      c • oceanVelocityField domainLen s modes uHat x := by
  ext j; simp only [oceanVelocityField_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul, ← Complex.re_ofReal_mul, Finset.mul_sum]
  exact congrArg Complex.re (Finset.sum_congr rfl fun m _ ↦ by ring)

/-- Inverse Fourier reconstruction `ℝ`-linear operator `G(x) : (ι → ℂ) →ₗ[ℝ] ℝ²`. -/
noncomputable def oceanReconstructionOp (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (x : EuclideanSpace ℝ (Fin 2)) :
    (ι → ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun uHat := oceanVelocityField domainLen s modes uHat x
  map_add' u₁ u₂ := oceanVelocityField_add domainLen s modes u₁ u₂ x
  map_smul' c u := oceanVelocityField_smul domainLen s modes c u x

/-- Definitional unfolding of `Papers.arxiv_2105_13569.oceanReconstructionOp`. -/
theorem oceanReconstructionOp_def (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (x : EuclideanSpace ℝ (Fin 2)) :
    oceanReconstructionOp domainLen s modes x =
      { toFun := fun uHat ↦ oceanVelocityField domainLen s modes uHat x
        map_add' := fun u₁ u₂ ↦ oceanVelocityField_add domainLen s modes u₁ u₂ x
        map_smul' := fun c u ↦ oceanVelocityField_smul domainLen s modes c u x } := by rfl

@[simp, grind =] theorem oceanReconstructionOp_apply (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (x : EuclideanSpace ℝ (Fin 2)) (uHat : ι → ℂ) :
    oceanReconstructionOp domainLen s modes x uHat =
      oceanVelocityField domainLen s modes uHat x := by rfl

/-- Explicit Fréchet derivative of
`Papers.arxiv_2105_13569.oceanVelocityField domainLen s modes uHat` at `x`. -/
noncomputable def oceanVelocityFDeriv (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin 2 ↦ Complex.reCLM.comp (∑ m ∈ s,
      (uHat m * (modes m).polarization j * oceanFourierPhase domainLen (modes m).wavenumber x) •
        oceanWavePhaseCLM domainLen (modes m).wavenumber))

/-- Definitional unfolding of `Papers.arxiv_2105_13569.oceanVelocityFDeriv`. -/
theorem oceanVelocityFDeriv_def (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    oceanVelocityFDeriv domainLen s modes uHat x =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j : Fin 2 ↦ Complex.reCLM.comp (∑ m ∈ s,
          (uHat m * (modes m).polarization j * oceanFourierPhase domainLen (modes m).wavenumber x) •
            oceanWavePhaseCLM domainLen (modes m).wavenumber)) := by rfl

/-- Componentwise evaluation of `Papers.arxiv_2105_13569.oceanVelocityFDeriv`. -/
@[simp, grind =]
theorem oceanVelocityFDeriv_apply (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (uHat : ι → ℂ) (x v : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    oceanVelocityFDeriv domainLen s modes uHat x v j = (∑ m ∈ s, Complex.I *
      (((2 * Real.pi / domainLen : ℝ) : ℂ)) * (((modes m).wavenumber.1 : ℂ) * (v 0 : ℂ) +
        ((modes m).wavenumber.2 : ℂ) * (v 1 : ℂ)) * uHat m * (modes m).polarization j *
      oceanFourierPhase domainLen (modes m).wavenumber x).re := by
  rw [oceanVelocityFDeriv_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, Complex.reCLM_apply,
    FunLike.coe_sum, Finset.sum_apply, smul_apply, oceanWavePhaseCLM_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_intCast]
  exact congrArg Complex.re (Finset.sum_congr rfl fun m _ ↦ by ring)

private lemma hasFDerivAt_oceanFourierPhase (domainLen : ℝ) (k : ℤ × ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (oceanFourierPhase domainLen k)
      ((oceanFourierPhase domainLen k x) • oceanWavePhaseCLM domainLen k) x := by
  change HasFDerivAt (Complex.exp ∘ oceanWavePhaseCLM domainLen k) _ x
  exact (Complex.hasDerivAt_exp (oceanWavePhaseCLM domainLen k x)).comp_hasFDerivAt x
    (oceanWavePhaseCLM domainLen k).hasFDerivAt

/-- **Exact spatial Fréchet differentiability**: `oceanVelocityField domainLen s modes uHat` has
explicit derivative `oceanVelocityFDeriv` at every `x`. -/
theorem hasFDerivAt_oceanVelocityField (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (oceanVelocityField domainLen s modes uHat)
      (oceanVelocityFDeriv domainLen s modes uHat x) x := by
  have hcoord : ∀ j : Fin 2,
      HasFDerivAt (fun y ↦ oceanVelocityField domainLen s modes uHat y j)
        (Complex.reCLM.comp (∑ m ∈ s, (uHat m * (modes m).polarization j *
          oceanFourierPhase domainLen (modes m).wavenumber x) •
          oceanWavePhaseCLM domainLen (modes m).wavenumber)) x := fun j ↦ by
    refine Complex.reCLM.hasFDerivAt.comp x (HasFDerivAt.fun_sum fun m _ ↦ ?_)
    have hm := (hasFDerivAt_oceanFourierPhase domainLen (modes m).wavenumber x).const_smul
      (uHat m * (modes m).polarization j)
    simpa only [Pi.smul_def, smul_eq_mul, smul_smul, mul_assoc] using hm
  have heq := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hasFDerivAt_pi.mpr hcoord)
  refine (heq.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ext j; rfl)).congr_fderiv ?_
  rw [oceanVelocityFDeriv_def]

/-- Exact spatial divergence `∂₀ u₀ + ∂₁ u₁` of the Fourier-reconstructed ocean velocity field. -/
noncomputable def fourierDivergence (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ m ∈ s, Complex.I * (((2 * Real.pi / domainLen : ℝ) : ℂ)) *
    (((modes m).wavenumber.1 : ℂ) * (modes m).polarization 0 +
      ((modes m).wavenumber.2 : ℂ) * (modes m).polarization 1) *
    uHat m * oceanFourierPhase domainLen (modes m).wavenumber x).re

/-- Definitional unfolding of `Papers.arxiv_2105_13569.fourierDivergence`. -/
theorem fourierDivergence_def (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    fourierDivergence domainLen s modes uHat x = (∑ m ∈ s, Complex.I *
      (((2 * Real.pi / domainLen : ℝ) : ℂ)) * (((modes m).wavenumber.1 : ℂ) *
        (modes m).polarization 0 + ((modes m).wavenumber.2 : ℂ) * (modes m).polarization 1) *
      uHat m * oceanFourierPhase domainLen (modes m).wavenumber x).re := by rfl

/-- Exact planar vorticity `(∇ × u_o) · ẑ = ∂₀ u₁ - ∂₁ u₀` of the ocean velocity field. -/
noncomputable def fourierVorticity (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ m ∈ s, Complex.I * (((2 * Real.pi / domainLen : ℝ) : ℂ)) *
    (((modes m).wavenumber.1 : ℂ) * (modes m).polarization 1 -
      ((modes m).wavenumber.2 : ℂ) * (modes m).polarization 0) *
    uHat m * oceanFourierPhase domainLen (modes m).wavenumber x).re

/-- Definitional unfolding of `Papers.arxiv_2105_13569.fourierVorticity`. -/
theorem fourierVorticity_def (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    fourierVorticity domainLen s modes uHat x = (∑ m ∈ s, Complex.I *
      (((2 * Real.pi / domainLen : ℝ) : ℂ)) * (((modes m).wavenumber.1 : ℂ) *
        (modes m).polarization 1 - ((modes m).wavenumber.2 : ℂ) * (modes m).polarization 0) *
      uHat m * oceanFourierPhase domainLen (modes m).wavenumber x).re := by rfl

/-- Spatially uniform `(0, 0)` wavenumber modes have identically zero planar vorticity. -/
theorem fourierVorticity_eq_zero_of_wavenumber_zero (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (hk : ∀ m ∈ s, (modes m).wavenumber = (0, 0))
    (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    fourierVorticity domainLen s modes uHat x = 0 := by
  rw [fourierVorticity_def, Finset.sum_eq_zero fun m hm ↦ by simp [hk m hm], Complex.zero_re]

/-- Trace of the Jacobian `∂₀ u₀ + ∂₁ u₁` equals `Papers.arxiv_2105_13569.fourierDivergence`. -/
theorem trace_fderiv_oceanVelocityField_eq_fourierDivergence (domainLen : ℝ) {ι : Type*}
    (s : Finset ι) (modes : ι → OceanModeSpec) (uHat : ι → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (oceanVelocityField domainLen s modes uHat) x
        (EuclideanSpace.single (𝕜 := ℝ) 0 1) 0 +
      fderiv ℝ (oceanVelocityField domainLen s modes uHat) x
        (EuclideanSpace.single (𝕜 := ℝ) 1 1) 1 =
      fourierDivergence domainLen s modes uHat x := by
  rw [(hasFDerivAt_oceanVelocityField domainLen s modes uHat x).fderiv, oceanVelocityFDeriv_apply,
    oceanVelocityFDeriv_apply, fourierDivergence_def, ← Complex.add_re, ← Finset.sum_add_distrib]
  refine congrArg Complex.re (Finset.sum_congr rfl fun m _ ↦ ?_)
  simp only [PiLp.single_apply]; norm_num; ring

/-- Planar curl `∂₀ u₁ - ∂₁ u₀` equals `Papers.arxiv_2105_13569.fourierVorticity`. -/
theorem curl_fderiv_oceanVelocityField_eq_fourierVorticity (domainLen : ℝ) {ι : Type*}
    (s : Finset ι) (modes : ι → OceanModeSpec) (uHat : ι → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (oceanVelocityField domainLen s modes uHat) x
        (EuclideanSpace.single (𝕜 := ℝ) 0 1) 1 -
      fderiv ℝ (oceanVelocityField domainLen s modes uHat) x
        (EuclideanSpace.single (𝕜 := ℝ) 1 1) 0 =
      fourierVorticity domainLen s modes uHat x := by
  rw [(hasFDerivAt_oceanVelocityField domainLen s modes uHat x).fderiv, oceanVelocityFDeriv_apply,
    oceanVelocityFDeriv_apply, fourierVorticity_def, ← Complex.sub_re, ← Finset.sum_sub_distrib]
  refine congrArg Complex.re (Finset.sum_congr rfl fun m _ ↦ ?_)
  simp only [PiLp.single_apply]; norm_num; ring

/-- Planar cross-product identity relating `EuclideanGeometry.planarCross` of coordinate partials
to `Papers.arxiv_2105_13569.fourierVorticity`. -/
theorem planarCross_fderiv_oceanVelocityField_eq_fourierVorticity (domainLen : ℝ) {ι : Type*}
    (s : Finset ι) (modes : ι → OceanModeSpec) (uHat : ι → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarCross (EuclideanSpace.single (𝕜 := ℝ) 0 1)
        (fderiv ℝ (oceanVelocityField domainLen s modes uHat) x
          (EuclideanSpace.single (𝕜 := ℝ) 0 1)) +
      EuclideanGeometry.planarCross (EuclideanSpace.single (𝕜 := ℝ) 1 1)
        (fderiv ℝ (oceanVelocityField domainLen s modes uHat) x
          (EuclideanSpace.single (𝕜 := ℝ) 1 1)) =
      fourierVorticity domainLen s modes uHat x := by
  rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def,
    ← curl_fderiv_oceanVelocityField_eq_fourierVorticity domainLen s modes uHat x]
  simp only [PiLp.single_apply]; norm_num; ring

/-- **Geophysically balanced (GB) incompressibility**: transverse condition `k₁ e₀ + k₂ e₁ = 0` on
all `m ∈ s` implies `fourierDivergence = 0` identically for all `û_o` and `x`. -/
theorem fourierDivergence_eq_zero_of_transverse (domainLen : ℝ) {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (hdiv : ∀ m ∈ s, ((modes m).wavenumber.1 : ℂ) *
      (modes m).polarization 0 + ((modes m).wavenumber.2 : ℂ) * (modes m).polarization 1 = 0)
    (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    fourierDivergence domainLen s modes uHat x = 0 := by
  rw [fourierDivergence_def, Finset.sum_eq_zero fun m hm ↦ by rw [hdiv m hm]; ring, Complex.zero_re]

/-- Divergence-free Jacobian trace identity `∂₀ u₀ + ∂₁ u₁ = 0` for transverse mode families. -/
theorem trace_fderiv_oceanVelocityField_eq_zero_of_transverse (domainLen : ℝ) {ι : Type*}
    (s : Finset ι) (modes : ι → OceanModeSpec) (hdiv : ∀ m ∈ s, ((modes m).wavenumber.1 : ℂ) *
      (modes m).polarization 0 + ((modes m).wavenumber.2 : ℂ) * (modes m).polarization 1 = 0)
    (uHat : ι → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (oceanVelocityField domainLen s modes uHat) x
        (EuclideanSpace.single (𝕜 := ℝ) 0 1) 0 +
      fderiv ℝ (oceanVelocityField domainLen s modes uHat) x
        (EuclideanSpace.single (𝕜 := ℝ) 1 1) 1 = 0 := by
  rw [trace_fderiv_oceanVelocityField_eq_fourierDivergence,
    fourierDivergence_eq_zero_of_transverse domainLen s modes hdiv uHat x]

/-! ### 2. Concrete Mode Families, Incompressibility, and Spectral Energy Ratios -/

/-- Total stationary modal energy `∑ m ∈ s, σ_m² / (2 d_m)` summed over a mode family `s`.
This sums the scalar OU stationary variances (matching `totalWeightedModalEnergy` when basis
polarization directions have unit norm; note that `gbOceanMode` and `gravityOceanMode` store
unnormalized orthogonal polarization directions). -/
noncomputable def totalModalEnergy {ι : Type*} (s : Finset ι) (modes : ι → OceanModeSpec) : ℝ :=
  ∑ m ∈ s, stationaryModalVar (modes m).damping (modes m).noiseAmp

/-- Definitional unfolding of `Papers.arxiv_2105_13569.totalModalEnergy`. -/
theorem totalModalEnergy_def {ι : Type*} (s : Finset ι) (modes : ι → OceanModeSpec) :
    totalModalEnergy s modes =
      ∑ m ∈ s, stationaryModalVar (modes m).damping (modes m).noiseAmp := by rfl

@[simp, grind =]
theorem totalModalEnergy_empty {ι : Type*} (modes : ι → OceanModeSpec) :
    totalModalEnergy ∅ modes = 0 := by simp [totalModalEnergy_def]

/-- Nonnegativity of `Papers.arxiv_2105_13569.totalModalEnergy` under `0 ≤ damping`. -/
theorem totalModalEnergy_nonneg {ι : Type*} (s : Finset ι) (modes : ι → OceanModeSpec)
    (hd : ∀ m ∈ s, 0 ≤ (modes m).damping) : 0 ≤ totalModalEnergy s modes :=
  Finset.sum_nonneg fun m hm ↦ stationaryModalVar_nonneg (hd m hm) (modes m).noiseAmp

/-- Polarization-weighted total stationary modal energy
`∑ m ∈ s, ‖(modes m).polarization‖² * (σ_m² / (2 d_m))`. -/
noncomputable def totalWeightedModalEnergy {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) : ℝ :=
  ∑ m ∈ s, ‖(modes m).polarization‖ ^ 2 *
    stationaryModalVar (modes m).damping (modes m).noiseAmp

/-- Definitional unfolding of `Papers.arxiv_2105_13569.totalWeightedModalEnergy`. -/
theorem totalWeightedModalEnergy_def {ι : Type*} (s : Finset ι) (modes : ι → OceanModeSpec) :
    totalWeightedModalEnergy s modes =
      ∑ m ∈ s, ‖(modes m).polarization‖ ^ 2 *
        stationaryModalVar (modes m).damping (modes m).noiseAmp := by rfl

/-- When every mode in `s` has unit-norm polarization `‖(modes m).polarization‖ = 1`,
`totalWeightedModalEnergy s modes` equals `totalModalEnergy s modes`. -/
theorem totalWeightedModalEnergy_eq_totalModalEnergy_of_unit {ι : Type*} (s : Finset ι)
    (modes : ι → OceanModeSpec) (hunit : ∀ m ∈ s, ‖(modes m).polarization‖ = 1) :
    totalWeightedModalEnergy s modes = totalModalEnergy s modes := by
  rw [totalWeightedModalEnergy_def, totalModalEnergy_def]
  exact Finset.sum_congr rfl fun m hm ↦ by rw [hunit m hm, one_pow, one_mul]

/-- Square Fourier wavenumber grid `{-K, ..., K} × {-K, ..., K}` in `ℤ × ℤ`. -/
def squareWavenumbers (K : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K

/-- Nonzero square Fourier wavenumber grid `({-K, ..., K} × {-K, ..., K}) \ {(0, 0)}`. -/
def nonzeroSquareWavenumbers (K : ℕ) : Finset (ℤ × ℤ) := (squareWavenumbers K).erase (0, 0)

/-- Inertia-gravity mode index set `squareWavenumbers K × Bool` enumerating both wave branches. -/
def gravityModeIndices (K : ℕ) : Finset ((ℤ × ℤ) × Bool) := squareWavenumbers K ×ˢ Finset.univ

theorem squareWavenumbers_def (K : ℕ) :
    squareWavenumbers K = Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K := by rfl

theorem nonzeroSquareWavenumbers_def (K : ℕ) :
    nonzeroSquareWavenumbers K = (squareWavenumbers K).erase (0, 0) := by rfl

theorem gravityModeIndices_def (K : ℕ) :
    gravityModeIndices K = squareWavenumbers K ×ˢ Finset.univ := by rfl

/-- Cardinality `(2 * K + 1)²` of `Papers.arxiv_2105_13569.squareWavenumbers K`. -/
@[simp, grind =] theorem card_squareWavenumbers (K : ℕ) :
    (squareWavenumbers K).card = (2 * K + 1) ^ 2 := by
  rw [squareWavenumbers_def, Finset.card_product, Int.card_Icc]
  have hlen : (K + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
  rw [hlen, sq]

/-- `(0, 0)` belongs to `Papers.arxiv_2105_13569.squareWavenumbers K` for every `K : ℕ`. -/
@[simp] theorem zero_mem_squareWavenumbers (K : ℕ) : (0, 0) ∈ squareWavenumbers K := by
  rw [squareWavenumbers_def, Finset.mem_product, Finset.mem_Icc]; omega

/-- Cardinality `(2 * K + 1)² - 1` of `Papers.arxiv_2105_13569.nonzeroSquareWavenumbers K`. -/
@[simp, grind =] theorem card_nonzeroSquareWavenumbers (K : ℕ) :
    (nonzeroSquareWavenumbers K).card = (2 * K + 1) ^ 2 - 1 := by
  rw [nonzeroSquareWavenumbers_def, Finset.card_erase_of_mem (zero_mem_squareWavenumbers K),
    card_squareWavenumbers]

/-- Cardinality `2 * (2 * K + 1)²` of `Papers.arxiv_2105_13569.gravityModeIndices K`. -/
@[simp, grind =] theorem card_gravityModeIndices (K : ℕ) :
    (gravityModeIndices K).card = 2 * (2 * K + 1) ^ 2 := by
  rw [gravityModeIndices_def, Finset.card_product, card_squareWavenumbers, Finset.card_univ,
    Fintype.card_bool, mul_comm]

/-- Membership characterization for `Papers.arxiv_2105_13569.nonzeroSquareWavenumbers K`. -/
theorem mem_nonzeroSquareWavenumbers_iff (K : ℕ) (k : ℤ × ℤ) :
    k ∈ nonzeroSquareWavenumbers K ↔
      k ≠ (0, 0) ∧ -(K : ℤ) ≤ k.1 ∧ k.1 ≤ K ∧ -(K : ℤ) ≤ k.2 ∧ k.2 ≤ K := by
  rw [nonzeroSquareWavenumbers_def, Finset.mem_erase, squareWavenumbers_def, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Icc]
  tauto

/-- Geophysically balanced (GB) Fourier ocean mode at wavenumber `k` with `d = 1 / 2`, `φ = 0`,
noise strength `σ`, and transverse polarization `(-k₂, k₁)`. -/
noncomputable def gbOceanMode (σ : ℝ) (k : ℤ × ℤ) : OceanModeSpec where
  wavenumber := k; damping := 1 / 2; phaseSpeed := 0; noiseAmp := σ
  polarization := WithLp.toLp 2 ![-(k.2 : ℂ), (k.1 : ℂ)]

/-- Definitional unfolding of `Papers.arxiv_2105_13569.gbOceanMode`. -/
theorem gbOceanMode_def (σ : ℝ) (k : ℤ × ℤ) :
    gbOceanMode σ k =
      { wavenumber := k, damping := 1 / 2, phaseSpeed := 0, noiseAmp := σ,
        polarization := WithLp.toLp 2 ![-(k.2 : ℂ), (k.1 : ℂ)] } := by rfl

/-- Exact transverse divergence-free identity for `Papers.arxiv_2105_13569.gbOceanMode`. -/
theorem gbOceanMode_transverse (σ : ℝ) (k : ℤ × ℤ) :
    ((gbOceanMode σ k).wavenumber.1 : ℂ) * (gbOceanMode σ k).polarization 0 +
      ((gbOceanMode σ k).wavenumber.2 : ℂ) * (gbOceanMode σ k).polarization 1 = 0 := by
  rw [gbOceanMode_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Polarization of `Papers.arxiv_2105_13569.gbOceanMode` equals `EuclideanGeometry.rot90`. -/
theorem gbOceanMode_polarization_eq_rot90 (σ : ℝ) (k : ℤ × ℤ) (j : Fin 2) :
    (gbOceanMode σ k).polarization j =
      ((EuclideanGeometry.rot90 (WithLp.toLp 2 ![(k.1 : ℝ), (k.2 : ℝ)]) j : ℝ) : ℂ) := by
  rw [gbOceanMode_def]; fin_cases j
  · simp [EuclideanGeometry.rot90_apply_zero]
  · simp [EuclideanGeometry.rot90_apply_one]

/-- Nonzero polarization of `Papers.arxiv_2105_13569.gbOceanMode` for `k ≠ (0, 0)`. -/
theorem gbOceanMode_polarization_ne_zero {σ : ℝ} {k : ℤ × ℤ} (hk : k ≠ (0, 0)) :
    (gbOceanMode σ k).polarization ≠ 0 := by
  intro hzero
  have h0 : (gbOceanMode σ k).polarization 0 = 0 := by rw [hzero]; rfl
  have h1 : (gbOceanMode σ k).polarization 1 = 0 := by rw [hzero]; rfl
  rw [gbOceanMode_def] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_eq_zero, Int.cast_eq_zero] at h0 h1
  exact hk (Prod.ext h1 h0)

/-- Squared Euclidean norm `k₁² + k₂²` of `(gbOceanMode σ k).polarization`. -/
theorem norm_sq_gbOceanMode_polarization (σ : ℝ) (k : ℤ × ℤ) :
    ‖(gbOceanMode σ k).polarization‖ ^ 2 = (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
  rw [gbOceanMode_def]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, norm_neg, Complex.norm_intCast, sq_abs]
  ring

/-- Unit-normalized geophysically balanced (GB) Fourier ocean mode at wavenumber `k` (totalized to
`0` polarization at `k = (0, 0)`). -/
noncomputable def unitGbOceanMode (σ : ℝ) (k : ℤ × ℤ) : OceanModeSpec where
  wavenumber := k
  damping := 1 / 2
  phaseSpeed := 0
  noiseAmp := σ
  polarization := ‖(gbOceanMode σ k).polarization‖⁻¹ • (gbOceanMode σ k).polarization

/-- Definitional unfolding of `Papers.arxiv_2105_13569.unitGbOceanMode`. -/
theorem unitGbOceanMode_def (σ : ℝ) (k : ℤ × ℤ) :
    unitGbOceanMode σ k =
      { wavenumber := k, damping := 1 / 2, phaseSpeed := 0, noiseAmp := σ
        polarization :=
          ‖(gbOceanMode σ k).polarization‖⁻¹ • (gbOceanMode σ k).polarization } := by rfl

/-- Exact transverse divergence-free identity for `Papers.arxiv_2105_13569.unitGbOceanMode`. -/
theorem unitGbOceanMode_transverse (σ : ℝ) (k : ℤ × ℤ) :
    ((unitGbOceanMode σ k).wavenumber.1 : ℂ) * (unitGbOceanMode σ k).polarization 0 +
      ((unitGbOceanMode σ k).wavenumber.2 : ℂ) * (unitGbOceanMode σ k).polarization 1 = 0 := by
  rw [unitGbOceanMode_def, gbOceanMode_def]
  dsimp only
  simp only [PiLp.smul_apply, Complex.real_smul, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Unit Euclidean norm `‖(unitGbOceanMode σ k).polarization‖ = 1` for `k ≠ (0, 0)`. -/
theorem norm_unitGbOceanMode_polarization (σ : ℝ) {k : ℤ × ℤ} (hk : k ≠ (0, 0)) :
    ‖(unitGbOceanMode σ k).polarization‖ = 1 := by
  rw [unitGbOceanMode_def]
  dsimp only
  have hne : ‖(gbOceanMode σ k).polarization‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (gbOceanMode_polarization_ne_zero hk)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hne]

/-- Polarization-weighted modal energy of `unitGbOceanMode σ` on `nonzeroSquareWavenumbers K`
equals `totalModalEnergy (nonzeroSquareWavenumbers K) (gbOceanMode σ)`. -/
theorem totalWeightedModalEnergy_nonzeroSquareWavenumbers_unitGbOceanMode (K : ℕ) (σ : ℝ) :
    totalWeightedModalEnergy (nonzeroSquareWavenumbers K) (unitGbOceanMode σ) =
      totalModalEnergy (nonzeroSquareWavenumbers K) (gbOceanMode σ) := by
  rw [totalWeightedModalEnergy_eq_totalModalEnergy_of_unit _ _ fun k hk ↦
    norm_unitGbOceanMode_polarization σ ((mem_nonzeroSquareWavenumbers_iff K k).mp hk).1]
  rw [totalModalEnergy_def, totalModalEnergy_def]
  exact Finset.sum_congr rfl fun k _ ↦ rfl

/-- Rotating shallow-water inertia-gravity mode at `(k, b)` with `d = 1 / 2`, frequency
`±10 * √(1 + k₁² + k₂²)` (`Ro = 0.1`), noise strength `σ`, and compressible polarization
`![sgn * ω₀ * k₁ + i k₂, sgn * ω₀ * k₂ - i k₁]` where `ω₀ = Ro * |φ| = √(1 + k₁² + k₂²)`. -/
noncomputable def gravityOceanMode (σ : ℝ) (kb : (ℤ × ℤ) × Bool) : OceanModeSpec where
  wavenumber := kb.1
  damping := 1 / 2
  phaseSpeed :=
    (if kb.2 then (1 : ℝ) else -1) * 10 * Real.sqrt (1 + (kb.1.1 : ℝ) ^ 2 + (kb.1.2 : ℝ) ^ 2)
  noiseAmp := σ
  polarization :=
    if kb.1 = (0, 0) then WithLp.toLp 2 ![1, if kb.2 then -Complex.I else Complex.I]
    else
      let sgn : ℂ := if kb.2 then 1 else -1
      let ω₀ : ℂ := ((Real.sqrt (1 + (kb.1.1 : ℝ) ^ 2 + (kb.1.2 : ℝ) ^ 2) : ℝ) : ℂ)
      WithLp.toLp 2 ![sgn * ω₀ * (kb.1.1 : ℂ) + Complex.I * (kb.1.2 : ℂ),
        sgn * ω₀ * (kb.1.2 : ℂ) - Complex.I * (kb.1.1 : ℂ)]

/-- Definitional unfolding of `Papers.arxiv_2105_13569.gravityOceanMode`. -/
theorem gravityOceanMode_def (σ : ℝ) (kb : (ℤ × ℤ) × Bool) :
    gravityOceanMode σ kb =
      { wavenumber := kb.1, damping := 1 / 2
        phaseSpeed := (if kb.2 then (1 : ℝ) else -1) * 10 *
          Real.sqrt (1 + (kb.1.1 : ℝ) ^ 2 + (kb.1.2 : ℝ) ^ 2)
        noiseAmp := σ
        polarization :=
          if kb.1 = (0, 0) then WithLp.toLp 2 ![1, if kb.2 then -Complex.I else Complex.I]
          else let sgn : ℂ := if kb.2 then 1 else -1
            let ω₀ : ℂ := ((Real.sqrt (1 + (kb.1.1 : ℝ) ^ 2 + (kb.1.2 : ℝ) ^ 2) : ℝ) : ℂ)
            WithLp.toLp 2 ![sgn * ω₀ * (kb.1.1 : ℂ) + Complex.I * (kb.1.2 : ℂ),
              sgn * ω₀ * (kb.1.2 : ℂ) - Complex.I * (kb.1.1 : ℂ)] } := by rfl

/-- Nonzero wave phase speed `(gravityOceanMode σ kb).phaseSpeed ≠ 0` for all `(k, b)`. -/
theorem gravityOceanMode_phaseSpeed_ne_zero (σ : ℝ) (kb : (ℤ × ℤ) × Bool) :
    (gravityOceanMode σ kb).phaseSpeed ≠ 0 := by
  rw [gravityOceanMode_def]; dsimp only
  have hrad : 0 < 1 + (kb.1.1 : ℝ) ^ 2 + (kb.1.2 : ℝ) ^ 2 := by positivity
  have hsgn : (if kb.2 then (1 : ℝ) else -1) ≠ 0 := by cases kb.2 <;> norm_num
  exact mul_ne_zero (mul_ne_zero hsgn (by norm_num)) (Real.sqrt_pos.mpr hrad).ne'

/-- Compressibility of `Papers.arxiv_2105_13569.gravityOceanMode` for `kb.1 ≠ (0, 0)`. -/
theorem gravityOceanMode_compressible (σ : ℝ) {kb : (ℤ × ℤ) × Bool} (hk : kb.1 ≠ (0, 0)) :
    ((gravityOceanMode σ kb).wavenumber.1 : ℂ) * (gravityOceanMode σ kb).polarization 0 +
      ((gravityOceanMode σ kb).wavenumber.2 : ℂ) * (gravityOceanMode σ kb).polarization 1 ≠ 0 := by
  rw [gravityOceanMode_def]; dsimp only
  simp only [hk, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
  set ω₀ : ℂ := ((Real.sqrt (1 + (kb.1.1 : ℝ) ^ 2 + (kb.1.2 : ℝ) ^ 2) : ℝ) : ℂ)
  rw [show (kb.1.1 : ℂ) * ((if kb.2 then (1 : ℂ) else -1) * ω₀ * (kb.1.1 : ℂ) +
        Complex.I * (kb.1.2 : ℂ)) + (kb.1.2 : ℂ) * ((if kb.2 then (1 : ℂ) else -1) * ω₀ *
        (kb.1.2 : ℂ) - Complex.I * (kb.1.1 : ℂ)) =
      (if kb.2 then (1 : ℂ) else -1) * ω₀ * (((kb.1.1 ^ 2 + kb.1.2 ^ 2 : ℤ) : ℂ)) by
    push_cast; ring]
  have hsgn : (if kb.2 then (1 : ℂ) else -1) ≠ 0 := by cases kb.2 <;> norm_num
  have hrad : 0 < 1 + (kb.1.1 : ℝ) ^ 2 + (kb.1.2 : ℝ) ^ 2 := by positivity
  have hω : ω₀ ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hrad).ne'
  have hksq : ((kb.1.1 ^ 2 + kb.1.2 ^ 2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr fun hz ↦
    hk (Prod.ext (by nlinarith [sq_nonneg kb.1.1, sq_nonneg kb.1.2])
      (by nlinarith [sq_nonneg kb.1.1, sq_nonneg kb.1.2]))
  exact mul_ne_zero (mul_ne_zero hsgn hω) hksq

/-- Family of geophysically balanced (GB) ocean modes with `d = 0.5`, `φ = 0`, `σ = 0.1`. -/
noncomputable def section4GBModes : (ℤ × ℤ) → OceanModeSpec := gbOceanMode (1 / 10)

/-- Family of shallow-water inertia-gravity ocean modes with `d = 0.5`, `σ = 0.05`. -/
noncomputable def section4GravityModes : (ℤ × ℤ) × Bool → OceanModeSpec :=
  gravityOceanMode (1 / 20)

/-- High-resolution geophysically balanced (GB) ocean mode family with `d = 0.5`, `σ = 0.1`. -/
noncomputable def section5GBModes : (ℤ × ℤ) → OceanModeSpec := gbOceanMode (1 / 10)

/-- High-resolution shallow-water inertia-gravity ocean mode family with `d = 0.5`, `σ = 0.02`. -/
noncomputable def section5GravityModes : (ℤ × ℤ) × Bool → OceanModeSpec :=
  gravityOceanMode (1 / 50)

theorem section4GBModes_def : section4GBModes = gbOceanMode (1 / 10) := by rfl
theorem section4GravityModes_def : section4GravityModes = gravityOceanMode (1 / 20) := by rfl
theorem section5GBModes_def : section5GBModes = gbOceanMode (1 / 10) := by rfl
theorem section5GravityModes_def : section5GravityModes = gravityOceanMode (1 / 50) := by rfl

/-- Physical admissibility of `section4GBModes`. -/
instance instIsDampedOceanMode_section4GBModes (k : ℤ × ℤ) :
    IsDampedOceanMode (section4GBModes k) :=
  ⟨by rw [section4GBModes_def, gbOceanMode_def]; norm_num,
    by rw [section4GBModes_def, gbOceanMode_def]; norm_num⟩

/-- Physical admissibility of `section4GravityModes`. -/
instance instIsDampedOceanMode_section4GravityModes (kb : (ℤ × ℤ) × Bool) :
    IsDampedOceanMode (section4GravityModes kb) :=
  ⟨by rw [section4GravityModes_def, gravityOceanMode_def]; norm_num,
    by rw [section4GravityModes_def, gravityOceanMode_def]; norm_num⟩

/-- Physical admissibility of `section5GBModes`. -/
instance instIsDampedOceanMode_section5GBModes (k : ℤ × ℤ) :
    IsDampedOceanMode (section5GBModes k) :=
  ⟨by rw [section5GBModes_def, gbOceanMode_def]; norm_num,
    by rw [section5GBModes_def, gbOceanMode_def]; norm_num⟩

/-- Physical admissibility of `section5GravityModes`. -/
instance instIsDampedOceanMode_section5GravityModes (kb : (ℤ × ℤ) × Bool) :
    IsDampedOceanMode (section5GravityModes kb) :=
  ⟨by rw [section5GravityModes_def, gravityOceanMode_def]; norm_num,
    by rw [section5GravityModes_def, gravityOceanMode_def]; norm_num⟩

/-- Membership of benchmark nonzero wavenumbers in the `K = 1` and `K = 4` square grids. -/
theorem paper_wavenumbers_mem :
    (1, 0) ∈ nonzeroSquareWavenumbers 1 ∧ (-1, 0) ∈ nonzeroSquareWavenumbers 1 ∧
      (0, 1) ∈ nonzeroSquareWavenumbers 1 ∧ (0, -1) ∈ nonzeroSquareWavenumbers 1 ∧
      (-1, -1) ∈ nonzeroSquareWavenumbers 1 ∧ (-4, -4) ∈ nonzeroSquareWavenumbers 4 := by
  simp only [mem_nonzeroSquareWavenumbers_iff]; norm_num

/-- Exact spatial incompressibility of the 8-mode GB ocean velocity field on `K = 1`. -/
theorem section4GBModes_incompressible (domainLen : ℝ) (uHat : (ℤ × ℤ) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fourierDivergence domainLen (nonzeroSquareWavenumbers 1) section4GBModes uHat x = 0 :=
  fourierDivergence_eq_zero_of_transverse domainLen (nonzeroSquareWavenumbers 1) section4GBModes
    (fun k _ ↦ gbOceanMode_transverse (1 / 10) k) uHat x

/-- Nonzero spatial divergence witness for the 18-mode gravity ocean field at mode `((1, 0), true)`
and `x = 0`. -/
theorem section4GravityModes_compressible_witness :
    ∃ uHat x, fourierDivergence 50 (gravityModeIndices 1) section4GravityModes uHat x ≠ 0 := by
  refine ⟨fun kb ↦ if kb = ((1, 0), true) then -Complex.I else 0, 0, ?_⟩
  rw [fourierDivergence_def]
  have hmem : ((1, 0), true) ∈ gravityModeIndices 1 := by
    rw [gravityModeIndices_def, Finset.mem_product, squareWavenumbers_def, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_Icc]; norm_num
  rw [Finset.sum_eq_single ((1, 0), true) (fun kb _ hne ↦ by simp [hne]) (fun h ↦ absurd hmem h),
    oceanFourierPhase_zero, mul_one, section4GravityModes_def, gravityOceanMode_def]
  dsimp only
  simp only [↓reduceIte, show ((1 : ℤ), (0 : ℤ)) ≠ (0, 0) by decide, Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.cast_one, Int.cast_zero, mul_zero, add_zero]
  simp only [one_mul, mul_one, zero_mul, add_zero]
  rw [show (Complex.I * (((2 * Real.pi / 50 : ℝ) : ℂ)) *
      ((Real.sqrt (1 + 1 ^ 2 + 0 ^ 2) : ℝ) : ℂ) * (-Complex.I)).re =
      (2 * Real.pi / 50) * (Real.sqrt (1 + 1 ^ 2 + 0 ^ 2)) by
    rw [show Complex.I * (((2 * Real.pi / 50 : ℝ) : ℂ)) *
        ((Real.sqrt (1 + 1 ^ 2 + 0 ^ 2) : ℝ) : ℂ) * (-Complex.I) =
        -(Complex.I * Complex.I) * (((2 * Real.pi / 50 : ℝ) : ℂ) *
          ((Real.sqrt (1 + 1 ^ 2 + 0 ^ 2) : ℝ) : ℂ)) by ring,
      Complex.I_mul_I, neg_neg, one_mul, ← Complex.ofReal_mul, Complex.ofReal_re]]
  positivity

private lemma totalModalEnergy_gb (K : ℕ) (σ : ℝ) :
    totalModalEnergy (nonzeroSquareWavenumbers K) (gbOceanMode σ) =
      (((2 * K + 1) ^ 2 - 1 : ℕ) : ℝ) * (σ ^ 2 / (2 * (1 / 2))) := by
  rw [totalModalEnergy_def,
    Finset.sum_congr rfl (g := fun _ ↦ σ ^ 2 / (2 * (1 / 2))) fun k _ ↦ by
      rw [gbOceanMode_def, stationaryModalVar_def],
    Finset.sum_const, nsmul_eq_mul, card_nonzeroSquareWavenumbers]

private lemma totalModalEnergy_gravity (K : ℕ) (σ : ℝ) :
    totalModalEnergy (gravityModeIndices K) (gravityOceanMode σ) =
      ((2 * (2 * K + 1) ^ 2 : ℕ) : ℝ) * (σ ^ 2 / (2 * (1 / 2))) := by
  rw [totalModalEnergy_def,
    Finset.sum_congr rfl (g := fun _ ↦ σ ^ 2 / (2 * (1 / 2))) fun kb _ ↦ by
      rw [gravityOceanMode_def, stationaryModalVar_def],
    Finset.sum_const, nsmul_eq_mul, card_gravityModeIndices]

/-- Total stationary modal energy `8 / 100` of the 8-mode GB spectrum (`K = 1`, `d = 0.5`,
`σ = 0.1`). -/
theorem section4_gb_energy :
    totalModalEnergy (nonzeroSquareWavenumbers 1) section4GBModes = 8 / 100 := by
  rw [section4GBModes_def, totalModalEnergy_gb]; norm_num

/-- Total stationary modal energy `45 / 1000` of the 18-mode gravity spectrum (`K = 1`, `d = 0.5`,
`σ = 0.05`). -/
theorem section4_gravity_energy :
    totalModalEnergy (gravityModeIndices 1) section4GravityModes = 45 / 1000 := by
  rw [section4GravityModes_def, totalModalEnergy_gravity]; norm_num

/-- Exact stationary GB-to-gravity spectral energy ratio `16 / 9` on the 26-mode (`K = 1`) grid. -/
theorem section4_gb_energy_div_gravity_energy :
    totalModalEnergy (nonzeroSquareWavenumbers 1) section4GBModes /
      totalModalEnergy (gravityModeIndices 1) section4GravityModes = 16 / 9 := by
  rw [section4_gb_energy, section4_gravity_energy]; norm_num

/-- Total stationary modal energy `80 / 100` of the 80-mode GB spectrum (`K = 4`, `d = 0.5`,
`σ = 0.1`). -/
theorem section5_gb_energy :
    totalModalEnergy (nonzeroSquareWavenumbers 4) section5GBModes = 80 / 100 := by
  rw [section5GBModes_def, totalModalEnergy_gb]; norm_num

/-- Total stationary modal energy `81 / 1250` of the 162-mode gravity spectrum (`K = 4`, `d = 0.5`,
`σ = 0.02`). -/
theorem section5_gravity_energy :
    totalModalEnergy (gravityModeIndices 4) section5GravityModes = 81 / 1250 := by
  rw [section5GravityModes_def, totalModalEnergy_gravity]; norm_num

/-- Stationary GB-to-gravity spectral energy ratio `1000 / 81` on the 242-mode (`K = 4`) grid. -/
theorem section5_gb_energy_div_gravity_energy :
    totalModalEnergy (nonzeroSquareWavenumbers 4) section5GBModes /
      totalModalEnergy (gravityModeIndices 4) section5GravityModes = 1000 / 81 := by
  rw [section5_gb_energy, section5_gravity_energy]; norm_num

/-- Coupled floe–ocean state-space dimensions for the 26-mode (`K = 1`, `L = 200`) and 242-mode
(`K = 4`, `L = 72` truth vs. `L = 24` GB-only forecast) configurations. -/
theorem demStateDim_paper_experiments :
    (nonzeroSquareWavenumbers 1).card + (gravityModeIndices 1).card = 26 ∧
      (nonzeroSquareWavenumbers 4).card + (gravityModeIndices 4).card = 242 ∧
      demStateDim 200 (2 * ((nonzeroSquareWavenumbers 1).card + (gravityModeIndices 1).card)) =
        1252 ∧
      demStateDim 72 (2 * ((nonzeroSquareWavenumbers 4).card + (gravityModeIndices 4).card)) =
        916 ∧
      demStateDim 24 (2 * (nonzeroSquareWavenumbers 4).card) = 304 := by
  simp only [card_nonzeroSquareWavenumbers, card_gravityModeIndices, demStateDim_def]; norm_num

end Papers.arxiv_2105_13569

end
