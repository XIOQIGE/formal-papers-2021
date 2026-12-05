module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Musa Furkan Keskin, Henk Wymeersch, Visa
   Koivunen, "MIMO-OFDM Joint Radar-Communications: Is ICI Friend or Foe?", arXiv:2103.15694
   (v1), https://arxiv.org/abs/2103.15694. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# MIMO-OFDM Joint Radar-Communications Signal Model and Operators

This module formalizes the continuous-time and discrete-time MIMO-OFDM radar-communications
signal model in the presence of Doppler-induced inter-carrier interference (ICI), the spatial,
frequency-domain, and slow-time steering vectors, the fast-time ICI phase-rotation matrix,
subspace range and null projectors, and the equivalence between structured delay-Doppler radar
returns and unstructured cyclic-prefix channel observations.

## Main declarations

- `Papers.arxiv_2103_15694.rectWindow`, `ofdmBasebandSymbol`, `ofdmPassbandSignal`,
  `continuousBasebandReturn`, `continuousBasebandReturn_sample_eq`: continuous-time OFDM
  baseband, passband, and sampled radar waveforms.
- `Papers.arxiv_2103_15694.ulaSteering`, `delaySteering`, `dopplerSteering`, `iciMatrix`:
  array, frequency-domain, slow-time steering vectors and fast-time ICI diagonal operator.
- `Papers.arxiv_2103_15694.sampledSymbolReturn`, `fastTimeSymbolVec`, `antennaFrameObs`,
  `iciFreeAntennaFrameObs`, `spaceFastTimeSlice`, `spatialCovMatrix`: discrete-time radar
  observations across antennas, fast-time samples, and OFDM symbols.
- `Papers.arxiv_2103_15694.sampledSymbolReturn_eq_fastTimeSymbolVec`,
  `antennaFrameObs_eq_spaceFastTimeSlice`: algebraic equivalence between sample-level sums,
  fast-time/slow-time frame matrices, and space/fast-time slices.
- `Papers.arxiv_2103_15694.rangeProjector`, `nullProjector`, `dftSubmatrix`,
  `transformedPilotMatrix`, `singleTarget_spaceFastTimeSlice_eq_unstructured`: orthogonal
  projectors and the OFDM radar-communications CFO/channel duality identity.

## Source correspondence

- `arXiv:2103.15694v1`, Section II, equations `\label{eq_ofdm_baseband}`, `\label{eq_boldX_all}`.
- `arXiv:2103.15694v1`, Section III
  and Section V.

## Formalization Notes

None in the definitions and algebraic signal-model identities formalized in this module.
-/

public section

namespace Papers.arxiv_2103_15694

open Matrix Complex Real
open scoped Matrix MatrixOrder ComplexOrder

/-! ### Continuous-Time OFDM Transmit Model -/

/-- Unit rectangular pulse indicator taking value `1` on `[0, 1]` and `0` elsewhere. -/
noncomputable def rectWindow (t : ℝ) : ℝ :=
  by classical exact if t ∈ Set.Icc (0 : ℝ) 1 then 1 else 0

lemma rectWindow_def (t : ℝ) :
    rectWindow t = by classical exact if t ∈ Set.Icc (0 : ℝ) 1 then 1 else 0 := by rfl

@[simp]
lemma rectWindow_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : rectWindow t = 1 := by
  classical simp [rectWindow, ht]

@[simp]
lemma rectWindow_of_notMem {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) 1) : rectWindow t = 0 := by
  classical simp [rectWindow, ht]

/-- Complex baseband OFDM transmit waveform for symbol index `m` across `N` subcarriers. -/
noncomputable def ofdmBasebandSymbol {N M : ℕ} (Δf T_sym : ℝ)
    (X : Matrix (Fin N) (Fin M) ℂ) (m : Fin M) (t : ℝ) : ℂ :=
  ((Real.sqrt N : ℂ)⁻¹) *
    (∑ n : Fin N, X n m * Complex.exp (Complex.I * (2 * Real.pi * (n : ℝ) * Δf * t))) *
    (rectWindow ((t - (m : ℝ) * T_sym) / T_sym) : ℂ)

lemma ofdmBasebandSymbol_def {N M : ℕ} (Δf T_sym : ℝ)
    (X : Matrix (Fin N) (Fin M) ℂ) (m : Fin M) (t : ℝ) :
    ofdmBasebandSymbol Δf T_sym X m t =
      ((Real.sqrt N : ℂ)⁻¹) *
        (∑ n : Fin N, X n m * Complex.exp (Complex.I * (2 * Real.pi * (n : ℝ) * Δf * t))) *
        (rectWindow ((t - (m : ℝ) * T_sym) / T_sym) : ℂ) := by rfl

/-- Multi-antenna passband OFDM transmit waveform over a frame of `M` symbols with single-stream
transmit beamformer `f_T`. -/
noncomputable def ofdmPassbandSignal {N M N_T : ℕ} (f_c Δf T_sym : ℝ)
    (f_T : Fin N_T → ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (t : ℝ) : Fin N_T → ℝ :=
  fun i ↦ (f_T i * ∑ m : Fin M,
    ofdmBasebandSymbol Δf T_sym X m t *
      Complex.exp (Complex.I * (2 * Real.pi * f_c * t))).re

lemma ofdmPassbandSignal_def {N M N_T : ℕ} (f_c Δf T_sym : ℝ)
    (f_T : Fin N_T → ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (t : ℝ) :
    ofdmPassbandSignal f_c Δf T_sym f_T X t =
      fun i ↦ (f_T i * ∑ m : Fin M,
        ofdmBasebandSymbol Δf T_sym X m t *
          Complex.exp (Complex.I * (2 * Real.pi * f_c * t))).re := by rfl

@[simp]
lemma ofdmPassbandSignal_apply {N M N_T : ℕ} (f_c Δf T_sym : ℝ)
    (f_T : Fin N_T → ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (t : ℝ) (i : Fin N_T) :
    ofdmPassbandSignal f_c Δf T_sym f_T X t i =
      (f_T i * ∑ m : Fin M,
        ofdmBasebandSymbol Δf T_sym X m t *
          Complex.exp (Complex.I * (2 * Real.pi * f_c * t))).re := by rfl

/-! ### Steering Vectors, ICI Phase-Rotation Matrix, and Rank-One Products -/

private lemma norm_exp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I r

private lemma norm_exp_neg_I_mul_real (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  have h : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (-r)

private lemma star_exp_I_mul_real (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  change (starRingEnd ℂ) (Complex.exp (Complex.I * (r : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp

private lemma star_exp_neg_I_mul_real (r : ℝ) :
    star (Complex.exp (-Complex.I * (r : ℂ))) = Complex.exp (Complex.I * (r : ℂ)) := by
  change (starRingEnd ℂ) (Complex.exp (-Complex.I * (r : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp

private lemma star_mul_self_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  change (starRingEnd ℂ) z * z = 1
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

/-- Uniform linear array steering vector of length `n` for carrier wavelength `wavelength`,
inter-element spacing `spacing`, and azimuth angle `θ`. -/
noncomputable def ulaSteering (n : ℕ) (wavelength spacing θ : ℝ) : Fin n → ℂ :=
  fun i : Fin n ↦ Complex.exp (Complex.I * ((2 * Real.pi / wavelength * spacing * (i : ℝ) *
    Real.sin θ : ℝ) : ℂ))

lemma ulaSteering_def (n : ℕ) (wavelength spacing θ : ℝ) :
    ulaSteering n wavelength spacing θ =
      fun i : Fin n ↦ Complex.exp (Complex.I * ((2 * Real.pi / wavelength * spacing * (i : ℝ) *
        Real.sin θ : ℝ) : ℂ)) := by rfl

@[simp]
lemma ulaSteering_apply (n : ℕ) (wavelength spacing θ : ℝ) (i : Fin n) :
    ulaSteering n wavelength spacing θ i =
      Complex.exp (Complex.I * ((2 * Real.pi / wavelength * spacing * (i : ℝ) *
        Real.sin θ : ℝ) : ℂ)) := by rfl

lemma ulaSteering_zero_idx {n : ℕ} [NeZero n] (wavelength spacing θ : ℝ) :
    ulaSteering n wavelength spacing θ 0 = 1 := by
  simp [ulaSteering]

/-- Half-wavelength spacing specialization `d = λ / 2` for uniform linear array steering. -/
theorem ulaSteering_halfWavelength_apply {n : ℕ} {wavelength : ℝ} (hw : wavelength ≠ 0)
    (θ : ℝ) (i : Fin n) :
    ulaSteering n wavelength (wavelength / 2) θ i =
      Complex.exp (Complex.I * ((Real.pi * (i : ℝ) * Real.sin θ : ℝ) : ℂ)) := by
  rw [ulaSteering_apply]
  congr 2
  push_cast
  field_simp [hw]

lemma norm_ulaSteering_apply (n : ℕ) (wavelength spacing θ : ℝ) (i : Fin n) :
    ‖ulaSteering n wavelength spacing θ i‖ = 1 :=
  norm_exp_I_mul_real _

lemma star_mul_ulaSteering_apply (n : ℕ) (wavelength spacing θ : ℝ) (i : Fin n) :
    star (ulaSteering n wavelength spacing θ i) * ulaSteering n wavelength spacing θ i = 1 :=
  star_mul_self_of_norm_one (norm_ulaSteering_apply n wavelength spacing θ i)

@[simp]
lemma star_dotProduct_ulaSteering (n : ℕ) (wavelength spacing θ : ℝ) :
    star (ulaSteering n wavelength spacing θ) ⬝ᵥ ulaSteering n wavelength spacing θ = (n : ℂ) := by
  simp only [dotProduct, Pi.star_apply, star_mul_ulaSteering_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem ulaSteering_ne_zero (n : ℕ) [NeZero n] (wavelength spacing θ : ℝ) :
    ulaSteering n wavelength spacing θ ≠ 0 := by
  intro h
  have h0 := congr_fun h 0
  simp at h0

/-- Frequency-domain delay steering vector `b(τ)` across `N` subcarriers with spacing `Δf`. -/
noncomputable def delaySteering (N : ℕ) (Δf τ : ℝ) : Fin N → ℂ :=
  fun n : Fin N ↦ Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) * Δf * τ : ℝ) : ℂ))

lemma delaySteering_def (N : ℕ) (Δf τ : ℝ) :
    delaySteering N Δf τ =
      fun n : Fin N ↦ Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) * Δf * τ : ℝ) : ℂ)) := by
  rfl

@[simp]
lemma delaySteering_apply (N : ℕ) (Δf τ : ℝ) (n : Fin N) :
    delaySteering N Δf τ n =
      Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) * Δf * τ : ℝ) : ℂ)) := by rfl

lemma norm_delaySteering_apply (N : ℕ) (Δf τ : ℝ) (n : Fin N) :
    ‖delaySteering N Δf τ n‖ = 1 :=
  norm_exp_neg_I_mul_real _

lemma star_mul_delaySteering_apply (N : ℕ) (Δf τ : ℝ) (n : Fin N) :
    star (delaySteering N Δf τ n) * delaySteering N Δf τ n = 1 :=
  star_mul_self_of_norm_one (norm_delaySteering_apply N Δf τ n)

@[simp]
lemma star_dotProduct_delaySteering (N : ℕ) (Δf τ : ℝ) :
    star (delaySteering N Δf τ) ⬝ᵥ delaySteering N Δf τ = (N : ℂ) := by
  simp only [dotProduct, Pi.star_apply, star_mul_delaySteering_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem delaySteering_ne_zero (N : ℕ) [NeZero N] (Δf τ : ℝ) :
    delaySteering N Δf τ ≠ 0 := by
  intro h
  have h0 := congr_fun h 0
  simp [delaySteering] at h0

/-- Slow-time Doppler steering vector `c(ν)` across `M` OFDM symbols of duration `T_sym` at
carrier frequency `f_c`. -/
noncomputable def dopplerSteering (M : ℕ) (f_c T_sym ν : ℝ) : Fin M → ℂ :=
  fun m : Fin M ↦ Complex.exp (-Complex.I * ((2 * Real.pi * f_c * (m : ℝ) * T_sym * ν : ℝ) : ℂ))

lemma dopplerSteering_def (M : ℕ) (f_c T_sym ν : ℝ) :
    dopplerSteering M f_c T_sym ν =
      fun m : Fin M ↦
        Complex.exp (-Complex.I * ((2 * Real.pi * f_c * (m : ℝ) * T_sym * ν : ℝ) : ℂ)) := by rfl

@[simp]
lemma dopplerSteering_apply (M : ℕ) (f_c T_sym ν : ℝ) (m : Fin M) :
    dopplerSteering M f_c T_sym ν m =
      Complex.exp (-Complex.I * ((2 * Real.pi * f_c * (m : ℝ) * T_sym * ν : ℝ) : ℂ)) := by rfl

lemma norm_dopplerSteering_apply (M : ℕ) (f_c T_sym ν : ℝ) (m : Fin M) :
    ‖dopplerSteering M f_c T_sym ν m‖ = 1 :=
  norm_exp_neg_I_mul_real _

lemma star_mul_dopplerSteering_apply (M : ℕ) (f_c T_sym ν : ℝ) (m : Fin M) :
    star (dopplerSteering M f_c T_sym ν m) * dopplerSteering M f_c T_sym ν m = 1 :=
  star_mul_self_of_norm_one (norm_dopplerSteering_apply M f_c T_sym ν m)

@[simp]
lemma star_dotProduct_dopplerSteering (M : ℕ) (f_c T_sym ν : ℝ) :
    star (dopplerSteering M f_c T_sym ν) ⬝ᵥ dopplerSteering M f_c T_sym ν = (M : ℂ) := by
  simp only [dotProduct, Pi.star_apply, star_mul_dopplerSteering_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem dopplerSteering_ne_zero (M : ℕ) [NeZero M] (f_c T_sym ν : ℝ) :
    dopplerSteering M f_c T_sym ν ≠ 0 := by
  intro h
  have h0 := congr_fun h 0
  simp [dopplerSteering] at h0

/-- Fast-time ICI phase-rotation diagonal matrix `D(ν)` of size `N × N`. -/
noncomputable def iciMatrix (N : ℕ) (f_c T ν : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun ℓ : Fin N ↦
    Complex.exp (Complex.I * ((2 * Real.pi * f_c * (T * (ℓ : ℝ) / (N : ℝ)) * ν : ℝ) : ℂ))

lemma iciMatrix_def (N : ℕ) (f_c T ν : ℝ) :
    iciMatrix N f_c T ν =
      Matrix.diagonal fun ℓ : Fin N ↦
        Complex.exp (Complex.I * ((2 * Real.pi * f_c * (T * (ℓ : ℝ) / (N : ℝ)) * ν : ℝ) : ℂ)) := by
  rfl

@[simp]
lemma iciMatrix_apply_same (N : ℕ) (f_c T ν : ℝ) (ℓ : Fin N) :
    iciMatrix N f_c T ν ℓ ℓ =
      Complex.exp (Complex.I * ((2 * Real.pi * f_c * (T * (ℓ : ℝ) / (N : ℝ)) * ν : ℝ) : ℂ)) := by
  simp [iciMatrix]

lemma iciMatrix_apply_ne (N : ℕ) (f_c T ν : ℝ) {ℓ n : Fin N} (h : ℓ ≠ n) :
    iciMatrix N f_c T ν ℓ n = 0 := by
  simp [iciMatrix, h]

lemma norm_iciMatrix_diag (N : ℕ) (f_c T ν : ℝ) (ℓ : Fin N) :
    ‖iciMatrix N f_c T ν ℓ ℓ‖ = 1 := by
  rw [iciMatrix_apply_same]
  exact norm_exp_I_mul_real _

@[simp]
lemma iciMatrix_zero (N : ℕ) (f_c T : ℝ) : iciMatrix N f_c T 0 = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [iciMatrix]
  · simp [iciMatrix, h]

/-- Conjugate-transpose product law `D(ν₁)ᴴ D(ν₂) = D(ν₂ - ν₁)` for fast-time ICI matrices. -/
theorem conjTranspose_iciMatrix_mul_iciMatrix (N : ℕ) (f_c T ν₁ ν₂ : ℝ) :
    (iciMatrix N f_c T ν₁)ᴴ * iciMatrix N f_c T ν₂ = iciMatrix N f_c T (ν₂ - ν₁) := by
  simp only [iciMatrix, diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1
  ext ℓ
  simp only [Pi.star_apply, star_exp_I_mul_real, ← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp]
theorem conjTranspose_iciMatrix_mul_self (N : ℕ) (f_c T ν : ℝ) :
    (iciMatrix N f_c T ν)ᴴ * iciMatrix N f_c T ν = 1 := by
  rw [conjTranspose_iciMatrix_mul_iciMatrix, sub_self, iciMatrix_zero]

@[simp]
theorem iciMatrix_mul_conjTranspose_self (N : ℕ) (f_c T ν : ℝ) :
    iciMatrix N f_c T ν * (iciMatrix N f_c T ν)ᴴ = 1 := by
  have h : iciMatrix N f_c T ν = ((iciMatrix N f_c T (-ν))ᴴ) := by
    simp only [iciMatrix, diagonal_conjTranspose]
    congr 1; ext ℓ
    simp only [Pi.star_apply, star_exp_I_mul_real]
    congr 1; push_cast; ring
  calc iciMatrix N f_c T ν * (iciMatrix N f_c T ν)ᴴ
      = (iciMatrix N f_c T (-ν))ᴴ * iciMatrix N f_c T (-ν) := by rw [h, conjTranspose_conjTranspose]
    _ = 1 := conjTranspose_iciMatrix_mul_self N f_c T (-ν)

theorem iciMatrix_mem_unitaryGroup (N : ℕ) (f_c T ν : ℝ) :
    iciMatrix N f_c T ν ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  exact iciMatrix_mul_conjTranspose_self N f_c T ν

/-- Sesquilinear rank-one outer product `u vᴴ` with `(i, j)`-entry `u i * star (v j)`. -/
def outerProd {m n : Type*} (u : m → ℂ) (v : n → ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ u i * star (v j)

lemma outerProd_def {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    outerProd u v = Matrix.of fun i j ↦ u i * star (v j) := by rfl

@[simp]
lemma outerProd_apply {m n : Type*} (u : m → ℂ) (v : n → ℂ) (i : m) (j : n) :
    outerProd u v i j = u i * star (v j) := by rfl

@[simp]
lemma conjTranspose_outerProd {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    (outerProd u v)ᴴ = outerProd v u := by
  ext i j
  simp [outerProd, mul_comm]

@[simp]
lemma outerProd_mulVec {m n : Type*} [Fintype n] (u : m → ℂ) (v w : n → ℂ) :
    (outerProd u v).mulVec w = (star v ⬝ᵥ w) • u := by
  ext i
  simp [outerProd, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

/-- Bilinear rank-one outer product `u vᵀ` with `(i, j)`-entry `u i * v j`. -/
def unconjOuterProd {m n : Type*} (u : m → ℂ) (v : n → ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ u i * v j

lemma unconjOuterProd_def {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    unconjOuterProd u v = Matrix.of fun i j ↦ u i * v j := by rfl

@[simp]
lemma unconjOuterProd_apply {m n : Type*} (u : m → ℂ) (v : n → ℂ) (i : m) (j : n) :
    unconjOuterProd u v i j = u i * v j := by rfl

lemma unconjOuterProd_eq_outerProd_star {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    unconjOuterProd u v = outerProd u (star v) := by
  ext i j
  simp [unconjOuterProd, outerProd]

@[simp]
lemma unconjOuterProd_mulVec {m n : Type*} [Fintype n] (u : m → ℂ) (v w : n → ℂ) :
    (unconjOuterProd u v).mulVec w = (v ⬝ᵥ w) • u := by
  ext i
  simp [unconjOuterProd, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

lemma conjTranspose_unconjOuterProd_mul_unconjOuterProd {m n : Type*} [Fintype m]
    (u₁ u₂ : m → ℂ) (v₁ v₂ : n → ℂ) :
    (unconjOuterProd u₁ v₁)ᴴ * unconjOuterProd u₂ v₂ =
      (star u₁ ⬝ᵥ u₂) • unconjOuterProd (star v₁) v₂ := by
  ext i j
  simp [Matrix.mul_apply, unconjOuterProd, dotProduct, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]

/-! ### Euclidean Vector Squared Norm and Matrix Frobenius Squared Norm -/

/-- Squared Euclidean `ℓ²`-norm `∑ i, ‖v i‖ ^ 2` of a finite complex vector `v`. -/
noncomputable def vecNormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i : ι, ‖v i‖ ^ 2

lemma vecNormSq_def {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq v = ∑ i : ι, ‖v i‖ ^ 2 := by rfl

@[simp]
lemma vecNormSq_zero {ι : Type*} [Fintype ι] : vecNormSq (0 : ι → ℂ) = 0 := by
  simp [vecNormSq]

lemma vecNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma vecNormSq_eq_zero_iff {ι : Type*} [Fintype ι] {v : ι → ℂ} :
    vecNormSq v = 0 ↔ v = 0 := by
  rw [vecNormSq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

lemma vecNormSq_eq_lp_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma star_dotProduct_self_eq_vecNormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = (vecNormSq v : ℂ) := by
  simp only [dotProduct, Pi.star_apply, vecNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (starRingEnd ℂ) (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ)
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma vecNormSq_eq_re_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq v = (star v ⬝ᵥ v).re := by
  rw [star_dotProduct_self_eq_vecNormSq, Complex.ofReal_re]

@[simp]
lemma vecNormSq_ulaSteering (n : ℕ) (wavelength spacing θ : ℝ) :
    vecNormSq (ulaSteering n wavelength spacing θ) = n := by
  simp only [vecNormSq, norm_ulaSteering_apply, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

@[simp]
lemma vecNormSq_delaySteering (N : ℕ) (Δf τ : ℝ) :
    vecNormSq (delaySteering N Δf τ) = N := by
  simp only [vecNormSq, norm_delaySteering_apply, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

@[simp]
lemma vecNormSq_dopplerSteering (M : ℕ) (f_c T_sym ν : ℝ) :
    vecNormSq (dopplerSteering M f_c T_sym ν) = M := by
  simp only [vecNormSq, norm_dopplerSteering_apply, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Squared Frobenius norm `∑ i, ∑ j, ‖A i j‖ ^ 2` of a complex matrix `A`. -/
noncomputable def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2

lemma frobNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNormSq A = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by rfl

lemma frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma frobNormSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℂ} :
    frobNormSq A = 0 ↔ A = 0 := by
  simp only [frobNormSq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ Matrix.ext h, fun h i j ↦ by simp [h]⟩

lemma trace_conjTranspose_mul_self_eq_frobNormSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    (Aᴴ * A).trace = (frobNormSq A : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    frobNormSq, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change (starRingEnd ℂ) (A i j) * A i j = ((‖A i j‖ ^ 2 : ℝ) : ℂ)
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Equivalence between `frobNormSq` and the square of Mathlib's `Matrix.frobenius_norm_def`. -/
theorem frobNormSq_eq_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobNormSq A =
      @Norm.norm (Matrix m n ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A ^ 2 := by
  let _ : SeminormedAddCommGroup (Matrix m n ℂ) := Matrix.frobeniusSeminormedAddCommGroup
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
  norm_num
  simp [frobNormSq]

lemma vecNormSq_smul {ι : Type*} [Fintype ι] (c : ℂ) (v : ι → ℂ) :
    vecNormSq (c • v) = ‖c‖ ^ 2 * vecNormSq v := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma frobNormSq_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    frobNormSq (c • A) = ‖c‖ ^ 2 * frobNormSq A := by
  simp only [frobNormSq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

@[simp]
lemma frobNormSq_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNormSq Aᴴ = frobNormSq A := by
  simp only [frobNormSq, Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

/-! ### Discrete-Time Fast-Time/Slow-Time and Space/Fast-Time Observations -/

/-- Sampled discrete-time baseband radar return `y_{i,m}[ℓ]` at receive element `i`, symbol `m`,
and fast-time sample `ℓ`. -/
noncomputable def sampledSymbolReturn {N M N_T N_R : ℕ}
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : ℂ) (τ ν θ : ℝ)
    (i : Fin N_R) (m : Fin M) (ℓ : Fin N) : ℂ :=
  α * ulaSteering N_R wavelength spacing θ i * (ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T) *
    Complex.exp (Complex.I * ((2 * Real.pi * f_c * (m : ℝ) * T_sym * ν : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((2 * Real.pi * f_c * T * ((ℓ : ℝ) / (N : ℝ)) * ν : ℝ) : ℂ)) *
    (((Real.sqrt N : ℂ)⁻¹) * ∑ n : Fin N,
      X n m * Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * ((ℓ : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) * Δf * τ : ℝ) : ℂ)))

lemma sampledSymbolReturn_def {N M N_T N_R : ℕ}
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : ℂ) (τ ν θ : ℝ)
    (i : Fin N_R) (m : Fin M) (ℓ : Fin N) :
    sampledSymbolReturn wavelength spacing f_c Δf T T_sym f_T X α τ ν θ i m ℓ =
      α * ulaSteering N_R wavelength spacing θ i * (ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T) *
        Complex.exp (Complex.I * ((2 * Real.pi * f_c * (m : ℝ) * T_sym * ν : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * f_c * T * ((ℓ : ℝ) / (N : ℝ)) * ν : ℝ) : ℂ)) *
        (((Real.sqrt N : ℂ)⁻¹) * ∑ n : Fin N,
          X n m *
            Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * ((ℓ : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) * Δf * τ : ℝ) : ℂ))) := by rfl

/-- Continuous-time downconverted baseband radar return `y_i(t)` at receive element `i` for a
far-field point target with round-trip delay profile `τ_fun t` and Doppler shift `ν`. -/
noncomputable def continuousBasebandReturn {N M N_T N_R : ℕ}
    (wavelength spacing f_c Δf T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : ℂ) (τ_fun : ℝ → ℝ) (τ₀ ν θ : ℝ)
    (i : Fin N_R) (t : ℝ) : ℂ :=
  α * ulaSteering N_R wavelength spacing θ i * (ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T) *
    (∑ m : Fin M, ofdmBasebandSymbol Δf T_sym X m (t - τ_fun t)) *
    Complex.exp (-Complex.I * ((2 * Real.pi * f_c * τ₀ : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((2 * Real.pi * f_c * ν * t : ℝ) : ℂ))

lemma continuousBasebandReturn_def {N M N_T N_R : ℕ}
    (wavelength spacing f_c Δf T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : ℂ) (τ_fun : ℝ → ℝ) (τ₀ ν θ : ℝ)
    (i : Fin N_R) (t : ℝ) :
    continuousBasebandReturn wavelength spacing f_c Δf T_sym f_T X α τ_fun τ₀ ν θ i t =
      α * ulaSteering N_R wavelength spacing θ i * (ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T) *
        (∑ m : Fin M, ofdmBasebandSymbol Δf T_sym X m (t - τ_fun t)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * f_c * τ₀ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * f_c * ν * t : ℝ) : ℂ)) := by rfl

/-- Exact discrete-time sampling of `continuousBasebandReturn` after cyclic-prefix removal at
`t = m * T_sym + T_cp + ℓ * T / N` under constant delay `τ < T_cp` (or `T_cp = 0, τ = 0, ℓ > 0`)
and `Δf = T⁻¹`, reducing to `sampledSymbolReturn` up to the carrier/CP phase terms. -/
theorem continuousBasebandReturn_sample_eq {N M N_T N_R : ℕ} [NeZero N]
    (wavelength spacing f_c Δf T T_cp ν θ τ : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : ℂ) (hT : 0 < T) (hTcp : 0 ≤ T_cp)
    (hΔf : Δf = T⁻¹) (hτ0 : 0 ≤ τ) (hτcp : τ ≤ T_cp)
    (i : Fin N_R) (m : Fin M) (ℓ : Fin N) (hstrict : 0 < (ℓ : ℝ) ∨ τ < T_cp) :
    continuousBasebandReturn wavelength spacing f_c Δf (T_cp + T) f_T X α (fun _ ↦ τ) τ ν θ i
        ((m : ℝ) * (T_cp + T) + T_cp + (ℓ : ℝ) * T / (N : ℝ)) =
      Complex.exp (-Complex.I * ((2 * Real.pi * f_c * τ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * f_c * T_cp * ν : ℝ) : ℂ)) *
        (α * ulaSteering N_R wavelength spacing θ i *
          (ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T) *
          Complex.exp (Complex.I * ((2 * Real.pi * f_c * (m : ℝ) * (T_cp + T) * ν : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * Real.pi * f_c * T * ((ℓ : ℝ) / (N : ℝ)) * ν : ℝ) : ℂ)) *
          (((Real.sqrt N : ℂ)⁻¹) * ∑ n : Fin N,
            X n m *
              Complex.exp
                (Complex.I * ((2 * Real.pi * (n : ℝ) * ((m : ℝ) + 1) * T_cp * Δf : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * ((ℓ : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) * Δf * τ : ℝ) : ℂ)))) := by
  set T_sym := T_cp + T
  have hTsym_pos : 0 < T_sym := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hℓ_lt : (ℓ : ℝ) * T / (N : ℝ) < T := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : (ℓ : ℝ) < (N : ℝ) := Nat.cast_lt.mpr ℓ.isLt
    nlinarith
  have hℓ_nonneg : 0 ≤ (ℓ : ℝ) * T / (N : ℝ) := by positivity
  have hrect : ∀ m' : Fin M,
      rectWindow ((((m : ℝ) * T_sym + T_cp + (ℓ : ℝ) * T / (N : ℝ) - τ) -
          (m' : ℝ) * T_sym) / T_sym) =
        if m' = m then 1 else 0 := by
    intro m'
    by_cases hm : m' = m
    · subst hm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      apply rectWindow_of_mem
      rw [Set.mem_Icc, le_div_iff₀ hTsym_pos, div_le_iff₀ hTsym_pos]
      constructor <;> linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
      apply rectWindow_of_notMem
      rw [Set.mem_Icc, not_and_or, not_le, not_le]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hm) with hlt | hgt
      · right
        rw [lt_div_iff₀ hTsym_pos]
        have hdiff : (1 : ℝ) ≤ (m : ℝ) - (m' : ℝ) := by
          have : (m' : ℕ) + 1 ≤ (m : ℕ) := hlt
          exact_mod_cast (by omega : (1 : ℤ) ≤ (m : ℤ) - (m' : ℤ))
        have hgt0 : 0 < T_cp - τ + (ℓ : ℝ) * T / (N : ℝ) := by
          rcases hstrict with hl | hltτ
          · have hdiv : 0 < (ℓ : ℝ) * T / (N : ℝ) := div_pos (mul_pos hl hT) hN_pos
            linarith
          · linarith
        nlinarith
      · left
        rw [div_lt_iff₀ hTsym_pos]
        have hdiff : (1 : ℝ) ≤ (m' : ℝ) - (m : ℝ) := by
          have : (m : ℕ) + 1 ≤ (m' : ℕ) := hgt
          exact_mod_cast (by omega : (1 : ℤ) ≤ (m' : ℤ) - (m : ℤ))
        nlinarith
  rw [continuousBasebandReturn_def]
  have hsum_m : ∑ m' : Fin M, ofdmBasebandSymbol Δf T_sym X m'
      ((m : ℝ) * T_sym + T_cp + (ℓ : ℝ) * T / (N : ℝ) - τ) =
      ofdmBasebandSymbol Δf T_sym X m ((m : ℝ) * T_sym + T_cp + (ℓ : ℝ) * T / (N : ℝ) - τ) := by
    refine Finset.sum_eq_single m (fun m' _ hm' ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ m) hm)
    rw [ofdmBasebandSymbol_def]
    have hr := hrect m'
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm')] at hr
    rw [hr, Complex.ofReal_zero, mul_zero]
  rw [hsum_m, ofdmBasebandSymbol_def]
  have hr_m := hrect m
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hr_m
  rw [hr_m, Complex.ofReal_one, mul_one]
  have hsum : ∑ n : Fin N, X n m *
      Complex.exp (Complex.I * (2 * Real.pi * (n : ℝ) * Δf *
        (((m : ℝ) * T_sym + T_cp + (ℓ : ℝ) * T / (N : ℝ) - τ : ℝ) : ℂ))) =
      ∑ n : Fin N, X n m *
        Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * ((m : ℝ) + 1) * T_cp * Δf : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * ((ℓ : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) * Δf * τ : ℝ) : ℂ)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hΔfT : Δf * T = 1 := by rw [hΔf, inv_mul_cancel₀ hT.ne']
    have hphase : Complex.exp (Complex.I * (2 * Real.pi * (n : ℝ) * Δf *
        (((m : ℝ) * T_sym + T_cp + (ℓ : ℝ) * T / (N : ℝ) - τ : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * ((m : ℝ) + 1) * T_cp * Δf : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * ((ℓ : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) * Δf * τ : ℝ) : ℂ)) := by
      have hperiod : Complex.exp (((n : ℤ) * (m : ℤ) : ℤ) * (2 * Real.pi * Complex.I)) = 1 :=
        Complex.exp_int_mul_two_pi_mul_I _
      calc Complex.exp (Complex.I * (2 * Real.pi * (n : ℝ) * Δf *
            (((m : ℝ) * T_sym + T_cp + (ℓ : ℝ) * T / (N : ℝ) - τ : ℝ) : ℂ)))
          = Complex.exp ((((n : ℤ) * (m : ℤ) : ℤ) * (2 * Real.pi * Complex.I)) +
              (Complex.I * ((2 * Real.pi * (n : ℝ) * ((m : ℝ) + 1) * T_cp * Δf : ℝ) : ℂ) +
               Complex.I * ((2 * Real.pi * (n : ℝ) * ((ℓ : ℝ) / (N : ℝ)) : ℝ) : ℂ) +
               (-Complex.I * ((2 * Real.pi * (n : ℝ) * Δf * τ : ℝ) : ℂ)))) := by
              congr 1
              have hTmul : (Δf : ℂ) * (T : ℂ) = 1 := by exact_mod_cast hΔfT
              simp only [T_sym]
              push_cast
              linear_combination (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (m : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((ℓ : ℂ) / (N : ℂ))) * hTmul
        _ = 1 * (Complex.exp (Complex.I *
                ((2 * Real.pi * (n : ℝ) * ((m : ℝ) + 1) * T_cp * Δf : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * ((ℓ : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) * Δf * τ : ℝ) : ℂ))) := by
              rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, hperiod, mul_assoc]
        _ = _ := one_mul _
    rw [hphase]
    ring
  rw [hsum]
  have hdop_split : Complex.exp (Complex.I * ((2 * Real.pi * f_c * ν *
      ((m : ℝ) * T_sym + T_cp + (ℓ : ℝ) * T / (N : ℝ)) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * f_c * T_cp * ν : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((2 * Real.pi * f_c * (m : ℝ) * T_sym * ν : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((2 * Real.pi * f_c * T * ((ℓ : ℝ) / (N : ℝ)) * ν : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hdop_split]
  ring

/-- When `T_cp = 0` and `τ = 0`, sampling `continuousBasebandReturn` at `m * T + ℓ * T / N` for
`0 < ℓ` reproduces `sampledSymbolReturn` on the nose. -/
theorem continuousBasebandReturn_sample_eq_zero_cp {N M N_T N_R : ℕ} [NeZero N]
    (wavelength spacing f_c Δf T ν θ : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : ℂ) (hT : 0 < T) (hΔf : Δf = T⁻¹)
    (i : Fin N_R) (m : Fin M) (ℓ : Fin N) (hℓ : 0 < (ℓ : ℝ)) :
    continuousBasebandReturn wavelength spacing f_c Δf T f_T X α (fun _ ↦ 0) 0 ν θ i
        ((m : ℝ) * T + (ℓ : ℝ) * T / (N : ℝ)) =
      sampledSymbolReturn wavelength spacing f_c Δf T T f_T X α 0 ν θ i m ℓ := by
  have h := continuousBasebandReturn_sample_eq wavelength spacing f_c Δf T 0 ν θ 0 f_T X α hT
    le_rfl hΔf le_rfl le_rfl i m ℓ (Or.inl hℓ)
  simpa [continuousBasebandReturn, sampledSymbolReturn, zero_add, add_zero] using h

/-- Vectorized fast-time symbol observation `y_{i,m}` via the unitary IDFT `F_Nᴴ`, steering vectors
`b(τ)`, `c(ν)`, and ICI phase-rotation matrix `D(ν)`. -/
noncomputable def fastTimeSymbolVec {N M N_T N_R : ℕ}
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : ℂ) (τ ν θ : ℝ)
    (i : Fin N_R) (m : Fin M) : Fin N → ℂ :=
  (α * ulaSteering N_R wavelength spacing θ i * (ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T)) •
    (iciMatrix N f_c T ν * (Matrix.dftMatrix N)ᴴ).mulVec
      (fun n : Fin N ↦ X n m * delaySteering N Δf τ n * star (dopplerSteering M f_c T_sym ν m))

lemma fastTimeSymbolVec_def {N M N_T N_R : ℕ}
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : ℂ) (τ ν θ : ℝ)
    (i : Fin N_R) (m : Fin M) :
    fastTimeSymbolVec wavelength spacing f_c Δf T T_sym f_T X α τ ν θ i m =
      (α * ulaSteering N_R wavelength spacing θ i *
        (ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T)) •
        (iciMatrix N f_c T ν * (Matrix.dftMatrix N)ᴴ).mulVec
          (fun n : Fin N ↦
            X n m * delaySteering N Δf τ n * star (dopplerSteering M f_c T_sym ν m)) := by rfl

/-- Exact algebraic identity between the sample-level discrete-time radar sum and the IDFT/ICI
matrix-vector representation across all fast-time indices `ℓ`. -/
theorem sampledSymbolReturn_eq_fastTimeSymbolVec {N M N_T N_R : ℕ}
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : ℂ) (τ ν θ : ℝ)
    (i : Fin N_R) (m : Fin M) (ℓ : Fin N) :
    sampledSymbolReturn wavelength spacing f_c Δf T T_sym f_T X α τ ν θ i m ℓ =
      fastTimeSymbolVec wavelength spacing f_c Δf T T_sym f_T X α τ ν θ i m ℓ := by
  rw [sampledSymbolReturn_def, fastTimeSymbolVec_def]
  have hdft : ∀ n : Fin N, ((Matrix.dftMatrix N)ᴴ ℓ n) =
      ((Real.sqrt N : ℂ)⁻¹) *
        Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * ((ℓ : ℝ) / (N : ℝ)) : ℝ) : ℂ)) := by
    intro n
    rw [Matrix.conjTranspose_apply, Matrix.dftMatrix_apply]
    change (starRingEnd ℂ) (((Real.sqrt N : ℂ)⁻¹) *
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (ℓ : ℂ) / (N : ℂ))) = _
    rw [map_mul]
    have hsqrt : (starRingEnd ℂ) ((Real.sqrt N : ℂ)⁻¹) = ((Real.sqrt N : ℂ)⁻¹) := by
      rw [map_inv₀, Complex.conj_ofReal]
    rw [hsqrt]
    congr 1
    have hexp : -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (ℓ : ℂ) / (N : ℂ) =
        -Complex.I * ((2 * Real.pi * (n : ℝ) * ((ℓ : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp]
    exact star_exp_neg_I_mul_real _
  have hdop : star (dopplerSteering M f_c T_sym ν m) =
      Complex.exp (Complex.I * ((2 * Real.pi * f_c * (m : ℝ) * T_sym * ν : ℝ) : ℂ)) := by
    rw [dopplerSteering_apply]
    exact star_exp_neg_I_mul_real _
  simp only [Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec, iciMatrix_def,
    Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, hdft, hdop, delaySteering_apply]
  have hT : T * (ℓ : ℝ) / (N : ℝ) = T * ((ℓ : ℝ) / (N : ℝ)) := by ring
  rw [hT]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring_nf

/-- Combined spatial-beamforming complex gain `α_k^{(i)} = α_k [a_R(θ_k)]_i (a_T(θ_k)ᵀ f_T)`. -/
noncomputable def effectiveAntennaGain {N_T N_R : ℕ} (wavelength spacing : ℝ)
    (f_T : Fin N_T → ℂ) (α : ℂ) (θ : ℝ) (i : Fin N_R) : ℂ :=
  α * ulaSteering N_R wavelength spacing θ i * (ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T)

lemma effectiveAntennaGain_def {N_T N_R : ℕ} (wavelength spacing : ℝ)
    (f_T : Fin N_T → ℂ) (α : ℂ) (θ : ℝ) (i : Fin N_R) :
    effectiveAntennaGain wavelength spacing f_T α θ i =
      α * ulaSteering N_R wavelength spacing θ i *
        (ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T) := by rfl

/-- Multi-target fast-time/slow-time observation matrix `Y_i ∈ ℂ^{N × M}` at receive element `i`
in the presence of ICI and additive noise `Z i`. -/
noncomputable def antennaFrameObs {N M N_T N_R K : ℕ}
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ)
    (Z : Fin N_R → Matrix (Fin N) (Fin M) ℂ) (i : Fin N_R) : Matrix (Fin N) (Fin M) ℂ :=
  (∑ k : Fin K,
    effectiveAntennaGain wavelength spacing f_T (α k) (θ k) i •
      (iciMatrix N f_c T (ν k) * (Matrix.dftMatrix N)ᴴ *
        (X ⊙ outerProd (delaySteering N Δf (τ k)) (dopplerSteering M f_c T_sym (ν k))))) +
    Z i

lemma antennaFrameObs_def {N M N_T N_R K : ℕ}
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ)
    (Z : Fin N_R → Matrix (Fin N) (Fin M) ℂ) (i : Fin N_R) :
    antennaFrameObs wavelength spacing f_c Δf T T_sym f_T X α τ ν θ Z i =
      (∑ k : Fin K,
        effectiveAntennaGain wavelength spacing f_T (α k) (θ k) i •
          (iciMatrix N f_c T (ν k) * (Matrix.dftMatrix N)ᴴ *
            (X ⊙ outerProd (delaySteering N Δf (τ k)) (dopplerSteering M f_c T_sym (ν k))))) +
        Z i := by rfl

/-- Idealized ICI-free fast-time/slow-time observation matrix `Y_i^{ICI-free} ∈ ℂ^{N × M}`
obtained when fast-time ICI phase rotations `D(ν_k)` are absent. -/
noncomputable def iciFreeAntennaFrameObs {N M N_T N_R K : ℕ}
    (wavelength spacing f_c Δf T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ)
    (Z : Fin N_R → Matrix (Fin N) (Fin M) ℂ) (i : Fin N_R) : Matrix (Fin N) (Fin M) ℂ :=
  (∑ k : Fin K,
    effectiveAntennaGain wavelength spacing f_T (α k) (θ k) i •
      ((Matrix.dftMatrix N)ᴴ *
        (X ⊙ outerProd (delaySteering N Δf (τ k)) (dopplerSteering M f_c T_sym (ν k))))) +
    Z i

lemma iciFreeAntennaFrameObs_def {N M N_T N_R K : ℕ}
    (wavelength spacing f_c Δf T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ)
    (Z : Fin N_R → Matrix (Fin N) (Fin M) ℂ) (i : Fin N_R) :
    iciFreeAntennaFrameObs wavelength spacing f_c Δf T_sym f_T X α τ ν θ Z i =
      (∑ k : Fin K,
        effectiveAntennaGain wavelength spacing f_T (α k) (θ k) i •
          ((Matrix.dftMatrix N)ᴴ *
            (X ⊙ outerProd (delaySteering N Δf (τ k)) (dopplerSteering M f_c T_sym (ν k))))) +
        Z i := by rfl

/-- Space/fast-time observation slice `Ȳ_m ∈ ℂ^{N × N_R}` for symbol `m`. -/
noncomputable def spaceFastTimeSlice {N M N_T N_R K : ℕ}
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ)
    (Zbar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (m : Fin M) : Matrix (Fin N) (Fin N_R) ℂ :=
  (∑ k : Fin K,
    (α k * (ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T) *
      star (dopplerSteering M f_c T_sym (ν k) m)) •
      unconjOuterProd
        ((iciMatrix N f_c T (ν k) * (Matrix.dftMatrix N)ᴴ *
          Matrix.diagonal (fun n : Fin N ↦ X n m)).mulVec (delaySteering N Δf (τ k)))
        (ulaSteering N_R wavelength spacing (θ k))) +
    Zbar m

lemma spaceFastTimeSlice_def {N M N_T N_R K : ℕ}
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ)
    (Zbar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (m : Fin M) :
    spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X α τ ν θ Zbar m =
      (∑ k : Fin K,
        (α k * (ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T) *
          star (dopplerSteering M f_c T_sym (ν k) m)) •
          unconjOuterProd
            ((iciMatrix N f_c T (ν k) * (Matrix.dftMatrix N)ᴴ *
              Matrix.diagonal (fun n : Fin N ↦ X n m)).mulVec (delaySteering N Δf (τ k)))
            (ulaSteering N_R wavelength spacing (θ k))) +
        Zbar m := by rfl

/-- Entrywise equivalence between the per-antenna fast-time/slow-time frame matrices `Y_i` and
the per-symbol space/fast-time observation slices `Ȳ_m`. -/
theorem antennaFrameObs_eq_spaceFastTimeSlice {N M N_T N_R K : ℕ}
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ)
    (Z : Fin N_R → Matrix (Fin N) (Fin M) ℂ)
    (Zbar : Fin M → Matrix (Fin N) (Fin N_R) ℂ)
    (hZ : ∀ i ℓ m, Z i ℓ m = Zbar m ℓ i) (i : Fin N_R) (ℓ : Fin N) (m : Fin M) :
    antennaFrameObs wavelength spacing f_c Δf T T_sym f_T X α τ ν θ Z i ℓ m =
      spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X α τ ν θ Zbar m ℓ i := by
  rw [antennaFrameObs_def, spaceFastTimeSlice_def]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    effectiveAntennaGain_def, unconjOuterProd_apply, hZ i ℓ m]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdiag_vec :
      (Matrix.diagonal fun n : Fin N ↦ X n m).mulVec (delaySteering N Δf (τ k)) =
        fun n : Fin N ↦ X n m * delaySteering N Δf (τ k) n := by
    ext n
    exact Matrix.mulVec_diagonal _ _ _
  have hmv : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) (r : Fin N),
      A.mulVec v r = ∑ s : Fin N, A r s * v s := by
    intro A v r
    simp [Matrix.mulVec, dotProduct]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag_vec]
  simp only [hmv, Matrix.mul_apply, Matrix.hadamard_apply, outerProd_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Sample spatial covariance matrix `R = ∑_m Ȳ_mᴴ Ȳ_m ∈ ℂ^{N_R × N_R}` accumulated across the
`M` OFDM symbols. -/
def spatialCovMatrix {N M N_R : ℕ} (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) :
    Matrix (Fin N_R) (Fin N_R) ℂ :=
  ∑ m : Fin M, (Ybar m)ᴴ * Ybar m

lemma spatialCovMatrix_def {N M N_R : ℕ} (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) :
    spatialCovMatrix Ybar = ∑ m : Fin M, (Ybar m)ᴴ * Ybar m := by rfl

lemma posSemidef_spatialCovMatrix {N M N_R : ℕ} (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) :
    (spatialCovMatrix Ybar).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun m _ ↦ Matrix.posSemidef_conjTranspose_mul_self (Ybar m)

lemma isHermitian_spatialCovMatrix {N M N_R : ℕ} (Ybar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) :
    (spatialCovMatrix Ybar).IsHermitian :=
  (posSemidef_spatialCovMatrix Ybar).isHermitian

/-! ### Orthogonal Range/Null Projectors and Unstructured Channel Duality -/

/-- Orthogonal column-space projector `Π_A = A (Aᴴ A)⁻¹ Aᴴ`. -/
noncomputable def rangeProjector {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) : Matrix m m ℂ :=
  A * (Aᴴ * A)⁻¹ * Aᴴ

lemma rangeProjector_def {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    rangeProjector A = A * (Aᴴ * A)⁻¹ * Aᴴ := by rfl

/-- Orthogonal null-space (left-annihilator) projector `Π_A^⊥ = I - Π_A`. -/
noncomputable def nullProjector {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) : Matrix m m ℂ :=
  1 - rangeProjector A

lemma nullProjector_def {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    nullProjector A = 1 - rangeProjector A := by rfl

@[simp]
lemma rangeProjector_add_nullProjector {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    rangeProjector A + nullProjector A = 1 := by
  simp [nullProjector]

theorem isHermitian_rangeProjector {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    (rangeProjector A).IsHermitian := by
  rw [Matrix.IsHermitian, rangeProjector_def]
  have hH : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.inv.eq,
    Matrix.mul_assoc]

theorem isHermitian_nullProjector {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    (nullProjector A).IsHermitian :=
  Matrix.IsHermitian.sub Matrix.isHermitian_one (isHermitian_rangeProjector A)

theorem rangeProjector_mul_matrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℂ} (hA : IsUnit (Aᴴ * A)) :
    rangeProjector A * A = A := by
  calc rangeProjector A * A
      = A * ((Aᴴ * A)⁻¹ * (Aᴴ * A)) := by simp only [rangeProjector_def, Matrix.mul_assoc]
    _ = A := by
        rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hA), Matrix.mul_one]

theorem nullProjector_mul_matrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m n ℂ} (hA : IsUnit (Aᴴ * A)) :
    nullProjector A * A = 0 := by
  rw [nullProjector_def, Matrix.sub_mul, Matrix.one_mul, rangeProjector_mul_matrix hA, sub_self]

theorem conjTranspose_mul_nullProjector {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m n ℂ} (hA : IsUnit (Aᴴ * A)) :
    Aᴴ * nullProjector A = 0 := by
  have h := congr_arg Matrix.conjTranspose (nullProjector_mul_matrix hA)
  simpa [(isHermitian_nullProjector A).eq] using h

theorem rangeProjector_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℂ} (hA : IsUnit (Aᴴ * A)) :
    rangeProjector A * rangeProjector A = rangeProjector A := by
  calc rangeProjector A * rangeProjector A
      = (rangeProjector A * A) * (Aᴴ * A)⁻¹ * Aᴴ := by
          simp only [rangeProjector_def, Matrix.mul_assoc]
    _ = rangeProjector A := by rw [rangeProjector_mul_matrix hA, ← rangeProjector_def]

theorem nullProjector_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m n ℂ} (hA : IsUnit (Aᴴ * A)) :
    nullProjector A * nullProjector A = nullProjector A := by
  simp only [nullProjector_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    rangeProjector_mul_self hA]
  abel

theorem posSemidef_rangeProjector {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℂ} (hA : IsUnit (Aᴴ * A)) :
    (rangeProjector A).PosSemidef := by
  have h1 := Matrix.posSemidef_conjTranspose_mul_self (rangeProjector A)
  rwa [(isHermitian_rangeProjector A).eq, rangeProjector_mul_self hA] at h1

theorem posSemidef_nullProjector {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m n ℂ} (hA : IsUnit (Aᴴ * A)) :
    (nullProjector A).PosSemidef := by
  have h1 := Matrix.posSemidef_conjTranspose_mul_self (nullProjector A)
  rwa [(isHermitian_nullProjector A).eq, nullProjector_mul_self hA] at h1

/-- Truncated `N × L` DFT submatrix `F_{N,L}` consisting of the first `L` columns of `F_N`. -/
noncomputable def dftSubmatrix (N L : ℕ) (hL : L ≤ N) : Matrix (Fin N) (Fin L) ℂ :=
  (Matrix.dftMatrix N).submatrix id (Fin.castLE hL)

lemma dftSubmatrix_def (N L : ℕ) (hL : L ≤ N) :
    dftSubmatrix N L hL = (Matrix.dftMatrix N).submatrix id (Fin.castLE hL) := by rfl

@[simp]
lemma dftSubmatrix_apply (N L : ℕ) (hL : L ≤ N) (n : Fin N) (ℓ : Fin L) :
    dftSubmatrix N L hL n ℓ = Matrix.dftMatrix N n (Fin.castLE hL ℓ) := by rfl

/-- Orthonormal-column identity `F_{N,L}ᴴ F_{N,L} = I_L`. -/
@[simp]
theorem conjTranspose_dftSubmatrix_mul_self (N L : ℕ) [NeZero N] (hL : L ≤ N) :
    (dftSubmatrix N L hL)ᴴ * dftSubmatrix N L hL = 1 := by
  ext i j
  have hU := Matrix.dftMatrix_conjTranspose_mul_self N
  have hij := congr_fun (congr_fun hU (Fin.castLE hL i)) (Fin.castLE hL j)
  simpa [dftSubmatrix, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using hij

/-- Right-unitarity identity `F_N F_Nᴴ = I_N` for the normalized DFT matrix. -/
@[simp]
theorem dftMatrix_mul_conjTranspose_self (N : ℕ) [NeZero N] :
    Matrix.dftMatrix N * (Matrix.dftMatrix N)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff.mp (Matrix.dftMatrix_mem_unitaryGroup N)

/-- Transformed pilot/probing matrix `X̄_m = F_Nᴴ diag(x_m) F_{N,L} ∈ ℂ^{N × L}`. -/
noncomputable def transformedPilotMatrix (N L : ℕ) (hL : L ≤ N) (x_m : Fin N → ℂ) :
    Matrix (Fin N) (Fin L) ℂ :=
  (Matrix.dftMatrix N)ᴴ * Matrix.diagonal x_m * dftSubmatrix N L hL

lemma transformedPilotMatrix_def (N L : ℕ) (hL : L ≤ N) (x_m : Fin N → ℂ) :
    transformedPilotMatrix N L hL x_m =
      (Matrix.dftMatrix N)ᴴ * Matrix.diagonal x_m * dftSubmatrix N L hL := by rfl

/-- Whenever all `N` subcarrier symbols in symbol `m` are nonzero (`∀ n, x_m n ≠ 0`), the Gram
matrix `X̄_mᴴ X̄_m` is strictly positive definite and hence invertible. -/
theorem posDef_conjTranspose_mul_transformedPilotMatrix {N L : ℕ} [NeZero N] (hL : L ≤ N)
    {x_m : Fin N → ℂ} (hx : ∀ n : Fin N, x_m n ≠ 0) :
    ((transformedPilotMatrix N L hL x_m)ᴴ * transformedPilotMatrix N L hL x_m).PosDef := by
  refine Matrix.PosDef.conjTranspose_mul_self _ fun v w hvw ↦ ?_
  have hzero : (transformedPilotMatrix N L hL x_m).mulVec (v - w) = 0 := by
    change (transformedPilotMatrix N L hL x_m).mulVecLin (v - w) = 0
    rw [map_sub, sub_eq_zero]
    exact hvw
  rw [transformedPilotMatrix_def, Matrix.mul_assoc] at hzero
  have hmul := congr_arg (Matrix.dftMatrix N).mulVec hzero
  have hdft : Matrix.dftMatrix N * (Matrix.dftMatrix N)ᴴ = 1 :=
    dftMatrix_mul_conjTranspose_self N
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hdft, Matrix.one_mul,
    Matrix.mulVec_zero] at hmul
  have hdiag : (dftSubmatrix N L hL).mulVec (v - w) = 0 := by
    ext n
    have hn := congr_fun hmul n
    simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.zero_apply,
      mul_eq_zero] at hn
    exact hn.resolve_left (hx n)
  have hv0 := congr_arg (dftSubmatrix N L hL)ᴴ.mulVec hdiag
  rw [Matrix.mulVec_mulVec, conjTranspose_dftSubmatrix_mul_self, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hv0
  exact sub_eq_zero.mp hv0

theorem isUnit_conjTranspose_mul_transformedPilotMatrix {N L : ℕ} [NeZero N] (hL : L ≤ N)
    {x_m : Fin N → ℂ} (hx : ∀ n : Fin N, x_m n ≠ 0) :
    IsUnit ((transformedPilotMatrix N L hL x_m)ᴴ * transformedPilotMatrix N L hL x_m) :=
  (posDef_conjTranspose_mul_transformedPilotMatrix hL hx).isUnit

/-- Single-target duality between the structured delay-Doppler radar slice `Ȳ_m` and the
unstructured `L`-tap time-domain channel observation `D(ν) X̄_m h_m a_R(θ)ᵀ + Z̄_m` whenever
`F_{N,L} H = ᾱ b(τ) c(ν)ᴴ`. -/
theorem singleTarget_spaceFastTimeSlice_eq_unstructured {N M L N_T N_R : ℕ}
    (hL : L ≤ N) (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (α : ℂ) (τ ν θ : ℝ)
    (H : Matrix (Fin L) (Fin M) ℂ)
    (hH : dftSubmatrix N L hL * H =
      (α * (ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T)) •
        outerProd (delaySteering N Δf τ) (dopplerSteering M f_c T_sym ν))
    (Zbar : Fin M → Matrix (Fin N) (Fin N_R) ℂ) (m : Fin M) :
    spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X
        (fun _ : Fin 1 ↦ α) (fun _ ↦ τ) (fun _ ↦ ν) (fun _ ↦ θ) Zbar m =
      unconjOuterProd
        ((iciMatrix N f_c T ν * transformedPilotMatrix N L hL (fun n : Fin N ↦ X n m)).mulVec
          (fun ℓ : Fin L ↦ H ℓ m))
        (ulaSteering N_R wavelength spacing θ) + Zbar m := by
  rw [spaceFastTimeSlice_def, Fin.sum_univ_one]
  congr 1
  have hcol : (dftSubmatrix N L hL).mulVec (fun ℓ : Fin L ↦ H ℓ m) =
      (α * (ulaSteering N_T wavelength spacing θ ⬝ᵥ f_T) *
        star (dopplerSteering M f_c T_sym ν m)) • delaySteering N Δf τ := by
    ext n
    have hn := congr_fun (congr_fun hH n) m
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, outerProd_apply, mul_assoc,
      mul_left_comm, mul_comm] using hn
  ext ℓ i
  simp only [transformedPilotMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hcol,
    Matrix.mulVec_smul, Pi.smul_apply, Matrix.smul_apply, unconjOuterProd_apply, smul_eq_mul]
  ring

/-- Existence of an exact `L`-tap time-domain channel matrix `H` satisfying
`F_{N,L} H = ᾱ b(τ) c(ν)ᴴ` whenever the target delay lies on tap `ℓ₀ < L`, i.e.,
`τ = ℓ₀ / (N Δf)` with `Δf ≠ 0`. -/
theorem exists_unstructuredChannel_of_gridDelay {N M L : ℕ} [NeZero N]
    (hL : L ≤ N) {Δf : ℝ} (hΔf : Δf ≠ 0) (f_c T_sym : ℝ)
    (α_bar : ℂ) (ℓ₀ : Fin L) (ν : ℝ) :
    ∃ H : Matrix (Fin L) (Fin M) ℂ,
      dftSubmatrix N L hL * H =
        α_bar • outerProd
          (delaySteering N Δf ((ℓ₀ : ℝ) / ((N : ℝ) * Δf)))
          (dopplerSteering M f_c T_sym ν) := by
  refine ⟨Matrix.of fun ℓ m ↦
    if ℓ = ℓ₀ then (Real.sqrt N : ℂ) * α_bar * star (dopplerSteering M f_c T_sym ν m) else 0, ?_⟩
  ext n m
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, dftSubmatrix_apply, Matrix.dftMatrix_apply,
    Matrix.smul_apply, outerProd_apply, delaySteering_apply, smul_eq_mul]
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
      ((Fin.castLE hL ℓ₀ : Fin N) : ℂ) / (N : ℂ)) =
      Complex.exp (-Complex.I *
        ((2 * Real.pi * (n : ℝ) * Δf * ((ℓ₀ : ℝ) / ((N : ℝ) * Δf)) : ℝ) : ℂ)) := by
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    congr 1
    simp only [Fin.val_castLE]
    push_cast
    field_simp [hΔf, hN]
  rw [hexp]
  field_simp [hsqrt]

end Papers.arxiv_2103_15694

end
