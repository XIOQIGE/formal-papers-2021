module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Lin, Tiejun Lv, Wei Ni, J. Andrew
   Zhang, Jie Zeng, Ren Ping Liu, "Joint Estimation of Multipath Angles and Delays for
   Millimeter-Wave Cylindrical Arrays with Hybrid Front-ends", arXiv:2102.10746 (v1),
   https://arxiv.org/abs/2102.10746, DOI: https://doi.org/10.1109/TWC.2021.3061159. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.RowCol

import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# System Model, Steering Vectors, and Hybrid Beamformers for UCyA (`arXiv:2102.10746v1`)

Canonical uniform cylindrical array (UCyA) geometry, wideband OFDM subcarrier grid, multipath
propagation parameters, vertical/horizontal/UCyA steering vectors, received OFDM signal, and
Step 1 and Step 2 hybrid beamforming matrices from Sections II and III of Lin et al., *Joint
Estimation of Multipath Angles and Delays for Millimeter-Wave Cylindrical Arrays with Hybrid
Front-ends*, `arXiv:2102.10746v1`, under standard Lean axioms.

## Main declarations

* `CylindricalArray`, `totalAntennas`, `OfdmGrid`, `subcarrierFreq`, `PropagationPath`,
  `vertLayerOffset`, `ucaAzimuthAngle`, `vertSteering`, `horizSteering`, `ucyaSteering`,
  `ucyaSteering_eq_kronecker`, `sum_normSq_vertSteering`, `sum_normSq_horizSteering`,
  `sum_normSq_ucyaSteering`, `channelVector`, `receivedSignal`.
* `beamFreqIndex`, `vertDftMat`, `phaseShifterStep1`, `onesCol`, `arrayCombinerStep1`,
  `basebandCombinerStep1`, `hybridBeamformerStep1`, `chanDispersionFactor`, `phaseModeOrder`,
  `highestPhaseMode`, `beamSelectorMat`, `horizModeMat`, `selectedVertMat`, `phaseShifterStep2`,
  `arrayCombinerStep2`, `basebandCombinerStep2`, `hybridBeamformerStep2`,
  `vertTransformedSteering`, `horizTransformedSteering`.
-/

public section

namespace Papers.arxiv_2102_10746

open Matrix
open scoped Kronecker

/-! ### 1. Array Geometry, OFDM Grid, and Propagation Paths -/

/-- Geometry of a uniform cylindrical array (UCyA) with `numVertLayers` horizontal UCA layers,
each having `numHorizAntennas` antennas of radius `radius` and spacing `vertSpacing`. -/
@[ext]
structure CylindricalArray where
  /-- Number of horizontal UCA layers `N_V`. -/ numVertLayers : ℕ
  /-- Number of antenna elements `N_H` per UCA layer. -/ numHorizAntennas : ℕ
  /-- Radius `r` of each horizontal UCA. -/ radius : ℝ
  /-- Vertical spacing `h` between adjacent UCA layers. -/ vertSpacing : ℝ
  /-- Positivity of `numVertLayers`. -/ hN_V : 0 < numVertLayers
  /-- Positivity of `numHorizAntennas`. -/ hN_H : 0 < numHorizAntennas
  /-- Positivity of `radius`. -/ hr : 0 < radius
  /-- Positivity of `vertSpacing`. -/ hh : 0 < vertSpacing

/-- Total number of receive antennas `N_R = N_V * N_H` of a cylindrical array. -/
def totalAntennas (A : CylindricalArray) : ℕ := A.numVertLayers * A.numHorizAntennas
/-- Definitional expansion of `totalAntennas`. -/
theorem totalAntennas_def :
    totalAntennas = fun (A : CylindricalArray) ↦ A.numVertLayers * A.numHorizAntennas := by rfl
/-- Evaluation formula for `totalAntennas`. -/
@[simp] theorem totalAntennas_apply (A : CylindricalArray) :
    totalAntennas A = A.numVertLayers * A.numHorizAntennas := by rfl
/-- Every `CylindricalArray` has strictly positive total antenna count. -/
theorem totalAntennas_pos (A : CylindricalArray) : 0 < totalAntennas A :=
  Nat.mul_pos A.hN_V A.hN_H

/-- Wideband OFDM subcarrier frequency grid with `numSubcarriers` subcarriers starting at
`baseFreq`, subcarrier spacing `spacing`, and propagation speed `lightSpeed`. -/
@[ext]
structure OfdmGrid where
  /-- Number of OFDM subcarriers `M`. -/ numSubcarriers : ℕ
  /-- Lower-band carrier frequency `f₀`. -/ baseFreq : ℝ
  /-- Subcarrier frequency spacing `Δ_F`. -/ spacing : ℝ
  /-- Speed of light `c`. -/ lightSpeed : ℝ
  /-- Positivity of `numSubcarriers`. -/ hM : 0 < numSubcarriers
  /-- Positivity of `baseFreq`. -/ hf₀ : 0 < baseFreq
  /-- Nonnegativity of `spacing`. -/ hΔ : 0 ≤ spacing
  /-- Positivity of `lightSpeed`. -/ hc : 0 < lightSpeed

/-- Carrier frequency `f_m = f₀ + m * Δ_F` at subcarrier index `m`. -/
def subcarrierFreq (G : OfdmGrid) (m : ℕ) : ℝ := G.baseFreq + (m : ℝ) * G.spacing
/-- Definitional expansion of `subcarrierFreq`. -/
theorem subcarrierFreq_def :
    subcarrierFreq = fun (G : OfdmGrid) (m : ℕ) ↦ G.baseFreq + (m : ℝ) * G.spacing := by rfl
/-- Evaluation formula for `subcarrierFreq`. -/
@[simp] theorem subcarrierFreq_apply (G : OfdmGrid) (m : ℕ) :
    subcarrierFreq G m = G.baseFreq + (m : ℝ) * G.spacing := by rfl
/-- Every subcarrier frequency on an `OfdmGrid` is strictly positive. -/
theorem subcarrierFreq_pos (G : OfdmGrid) (m : ℕ) : 0 < subcarrierFreq G m := by
  have hnonneg : 0 ≤ (m : ℝ) * G.spacing := mul_nonneg (Nat.cast_nonneg m) G.hΔ
  rw [subcarrierFreq_apply]; linarith [G.hf₀]
/-- Every subcarrier frequency on an `OfdmGrid` is nonnegative. -/
theorem subcarrierFreq_nonneg (G : OfdmGrid) (m : ℕ) : 0 ≤ subcarrierFreq G m :=
  (subcarrierFreq_pos G m).le
/-- Every subcarrier frequency on an `OfdmGrid` is nonzero. -/
theorem subcarrierFreq_ne_zero (G : OfdmGrid) (m : ℕ) : subcarrierFreq G m ≠ 0 :=
  (subcarrierFreq_pos G m).ne'
/-- At subcarrier index `0`, `subcarrierFreq` equals `G.baseFreq`. -/
theorem subcarrierFreq_zero (G : OfdmGrid) : subcarrierFreq G 0 = G.baseFreq := by simp
/-- Subcarrier frequencies advance by `G.spacing` at each step. -/
theorem subcarrierFreq_succ (G : OfdmGrid) (m : ℕ) :
    subcarrierFreq G (m + 1) = subcarrierFreq G m + G.spacing := by simp [Nat.cast_add]; ring
/-- Monotonicity of `subcarrierFreq` in the subcarrier index. -/
theorem subcarrierFreq_mono (G : OfdmGrid) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    subcarrierFreq G m₁ ≤ subcarrierFreq G m₂ := by
  have hmul : (m₁ : ℝ) * G.spacing ≤ (m₂ : ℝ) * G.spacing :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) G.hΔ
  simp only [subcarrierFreq_apply]; linarith

/-- Parameters of a single multipath propagation ray: complex gain, time delay, azimuth AOA,
and elevation AOA. -/
@[ext]
structure PropagationPath where
  /-- Complex amplitude `β_l`. -/ gain : ℂ
  /-- Propagation time delay `τ_l`. -/ delay : ℝ
  /-- Azimuth angle of arrival `φ_{R,l}`. -/ azimuth : ℝ
  /-- Elevation angle of arrival `θ_{R,l}`. -/ elevation : ℝ

/-! ### 2. Canonical Steering Vectors and Channel Model -/

/-- Centered vertical layer offset `(n_V : ℝ) - ((N_V : ℝ) - 1) / 2`. -/
noncomputable def vertLayerOffset (N_V : ℕ) (n_V : Fin N_V) : ℝ := (n_V : ℝ) - ((N_V : ℝ) - 1) / 2
/-- Definitional expansion of `vertLayerOffset`. -/
theorem vertLayerOffset_def (N_V : ℕ) :
    vertLayerOffset N_V = fun (n_V : Fin N_V) ↦ (n_V : ℝ) - ((N_V : ℝ) - 1) / 2 := by rfl
/-- Evaluation formula for `vertLayerOffset`. -/
@[simp] theorem vertLayerOffset_apply (N_V : ℕ) (n_V : Fin N_V) :
    vertLayerOffset N_V n_V = (n_V : ℝ) - ((N_V : ℝ) - 1) / 2 := by rfl

/-- Azimuthal angle `φ_{n_H} = 2π * n_H / N_H` on an `N_H`-element horizontal UCA. -/
noncomputable def ucaAzimuthAngle (N_H : ℕ) (n_H : Fin N_H) : ℝ :=
  2 * Real.pi * (n_H : ℝ) / (N_H : ℝ)
/-- Definitional expansion of `ucaAzimuthAngle`. -/
theorem ucaAzimuthAngle_def (N_H : ℕ) :
    ucaAzimuthAngle N_H = fun (n_H : Fin N_H) ↦ 2 * Real.pi * (n_H : ℝ) / (N_H : ℝ) := by rfl
/-- Evaluation formula for `ucaAzimuthAngle`. -/
@[simp] theorem ucaAzimuthAngle_apply (N_H : ℕ) (n_H : Fin N_H) :
    ucaAzimuthAngle N_H n_H = 2 * Real.pi * (n_H : ℝ) / (N_H : ℝ) := by rfl

/-- Vertical plane array response vector `a_{V,m}(θ)`. -/
noncomputable def vertSteering (N_V : ℕ) (f h c θ : ℝ) : Fin N_V → ℂ :=
  fun n_V ↦ (Real.sqrt N_V : ℂ)⁻¹ *
    Complex.exp (-Complex.I * ↑(2 * Real.pi * f * h * vertLayerOffset N_V n_V *
      Real.cos θ / c : ℝ))
/-- Definitional expansion of `vertSteering`. -/
theorem vertSteering_def (N_V : ℕ) (f h c θ : ℝ) :
    vertSteering N_V f h c θ = fun n_V ↦ (Real.sqrt N_V : ℂ)⁻¹ *
      Complex.exp (-Complex.I * ↑(2 * Real.pi * f * h * vertLayerOffset N_V n_V *
        Real.cos θ / c : ℝ)) := by rfl
/-- Evaluation formula for `vertSteering`. -/
@[simp] theorem vertSteering_apply (N_V : ℕ) (f h c θ : ℝ) (n_V : Fin N_V) :
    vertSteering N_V f h c θ n_V = (Real.sqrt N_V : ℂ)⁻¹ *
      Complex.exp (-Complex.I * ↑(2 * Real.pi * f * h * ((n_V : ℝ) - ((N_V : ℝ) - 1) / 2) *
        Real.cos θ / c : ℝ)) := by
  rw [vertSteering_def]; simp [vertLayerOffset_apply]

/-- Horizontal UCA array response vector `a_{H,m}(φ, θ)`. -/
noncomputable def horizSteering (N_H : ℕ) (f r c φ θ : ℝ) : Fin N_H → ℂ :=
  fun n_H ↦ (Real.sqrt N_H : ℂ)⁻¹ *
    Complex.exp (Complex.I * ↑(2 * Real.pi * f * r * Real.sin θ *
      Real.cos (φ - ucaAzimuthAngle N_H n_H) / c : ℝ))
/-- Definitional expansion of `horizSteering`. -/
theorem horizSteering_def (N_H : ℕ) (f r c φ θ : ℝ) :
    horizSteering N_H f r c φ θ = fun n_H ↦ (Real.sqrt N_H : ℂ)⁻¹ *
      Complex.exp (Complex.I * ↑(2 * Real.pi * f * r * Real.sin θ *
        Real.cos (φ - ucaAzimuthAngle N_H n_H) / c : ℝ)) := by rfl
/-- Evaluation formula for `horizSteering`. -/
@[simp] theorem horizSteering_apply (N_H : ℕ) (f r c φ θ : ℝ) (n_H : Fin N_H) :
    horizSteering N_H f r c φ θ n_H = (Real.sqrt N_H : ℂ)⁻¹ *
      Complex.exp (Complex.I * ↑(2 * Real.pi * f * r * Real.sin θ *
        Real.cos (φ - 2 * Real.pi * (n_H : ℝ) / (N_H : ℝ)) / c : ℝ)) := by
  rw [horizSteering_def]; simp [ucaAzimuthAngle_apply]

/-- Full UCyA array response vector `a_m(φ, θ) = a_{V,m}(θ) ⊗ a_{H,m}(φ, θ)`. -/
noncomputable def ucyaSteering (N_V N_H : ℕ) (f r h c φ θ : ℝ) : Fin N_V × Fin N_H → ℂ :=
  fun p ↦ vertSteering N_V f h c θ p.1 * horizSteering N_H f r c φ θ p.2
/-- Definitional expansion of `ucyaSteering`. -/
theorem ucyaSteering_def (N_V N_H : ℕ) (f r h c φ θ : ℝ) :
    ucyaSteering N_V N_H f r h c φ θ =
      fun p ↦ vertSteering N_V f h c θ p.1 * horizSteering N_H f r c φ θ p.2 := by rfl
/-- Product decomposition of `ucyaSteering` into vertical and horizontal steering vectors. -/
theorem ucyaSteering_eq_mul (N_V N_H : ℕ) (f r h c φ θ : ℝ) (p : Fin N_V × Fin N_H) :
    ucyaSteering N_V N_H f r h c φ θ p =
      vertSteering N_V f h c θ p.1 * horizSteering N_H f r c φ θ p.2 := by rfl
/-- Evaluation formula for `ucyaSteering`. -/
@[simp] theorem ucyaSteering_apply (N_V N_H : ℕ) (f r h c φ θ : ℝ) (p : Fin N_V × Fin N_H) :
    ucyaSteering N_V N_H f r h c φ θ p =
      (Real.sqrt N_V : ℂ)⁻¹ * Complex.exp (-Complex.I * ↑(2 * Real.pi * f * h *
        ((p.1 : ℝ) - ((N_V : ℝ) - 1) / 2) * Real.cos θ / c : ℝ)) *
      ((Real.sqrt N_H : ℂ)⁻¹ * Complex.exp (Complex.I * ↑(2 * Real.pi * f * r * Real.sin θ *
        Real.cos (φ - 2 * Real.pi * (p.2 : ℝ) / (N_H : ℝ)) / c : ℝ))) := by
  rw [ucyaSteering_eq_mul, vertSteering_apply, horizSteering_apply]

/-- Matrix Kronecker factorization of the UCyA steering column vector. -/
theorem ucyaSteering_eq_kronecker (N_V N_H : ℕ) (f r h c φ θ : ℝ) :
    Matrix.replicateCol (Fin 1 × Fin 1) (ucyaSteering N_V N_H f r h c φ θ) =
      Matrix.replicateCol (Fin 1) (vertSteering N_V f h c θ) ⊗ₖ
        Matrix.replicateCol (Fin 1) (horizSteering N_H f r c φ θ) := by
  ext p q; simp

private theorem norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  have hre : (Complex.I * (x : ℂ)).re = 0 := by simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

/-- Squared modulus of each entry of `vertSteering`. -/
theorem normSq_vertSteering_apply (N_V : ℕ) (f h c θ : ℝ) (n_V : Fin N_V) :
    ‖vertSteering N_V f h c θ n_V‖ ^ 2 = (N_V : ℝ)⁻¹ := by
  rw [vertSteering_def]
  have hneg : ‖Complex.exp (-Complex.I * ↑(2 * Real.pi * f * h * vertLayerOffset N_V n_V *
      Real.cos θ / c : ℝ))‖ = 1 := by
    simpa [mul_neg, neg_mul] using
      norm_exp_I_mul_ofReal (-(2 * Real.pi * f * h * vertLayerOffset N_V n_V * Real.cos θ / c))
  simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    hneg, mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N_V)]

/-- Squared modulus of each entry of `horizSteering`. -/
theorem normSq_horizSteering_apply (N_H : ℕ) (f r c φ θ : ℝ) (n_H : Fin N_H) :
    ‖horizSteering N_H f r c φ θ n_H‖ ^ 2 = (N_H : ℝ)⁻¹ := by
  rw [horizSteering_def]
  simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_exp_I_mul_ofReal, mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N_H)]

/-- Unit squared Euclidean norm of `vertSteering` when `0 < N_V`. -/
theorem sum_normSq_vertSteering {N_V : ℕ} (hN_V : 0 < N_V) (f h c θ : ℝ) :
    ∑ n_V : Fin N_V, ‖vertSteering N_V f h c θ n_V‖ ^ 2 = 1 := by
  simp only [normSq_vertSteering_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN_V.ne')

/-- Unit squared Euclidean norm of `horizSteering` when `0 < N_H`. -/
theorem sum_normSq_horizSteering {N_H : ℕ} (hN_H : 0 < N_H) (f r c φ θ : ℝ) :
    ∑ n_H : Fin N_H, ‖horizSteering N_H f r c φ θ n_H‖ ^ 2 = 1 := by
  simp only [normSq_horizSteering_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN_H.ne')

/-- Unit squared Euclidean norm of `ucyaSteering` when `0 < N_V` and `0 < N_H`. -/
theorem sum_normSq_ucyaSteering {N_V N_H : ℕ} (hN_V : 0 < N_V) (hN_H : 0 < N_H)
    (f r h c φ θ : ℝ) :
    ∑ p : Fin N_V × Fin N_H, ‖ucyaSteering N_V N_H f r h c φ θ p‖ ^ 2 = 1 := by
  have hprod : ∑ p : Fin N_V × Fin N_H, ‖ucyaSteering N_V N_H f r h c φ θ p‖ ^ 2 =
      (∑ n_V : Fin N_V, ‖vertSteering N_V f h c θ n_V‖ ^ 2) *
        (∑ n_H : Fin N_H, ‖horizSteering N_H f r c φ θ n_H‖ ^ 2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n_V _ ↦ Finset.sum_congr rfl fun n_H _ ↦ ?_
    rw [ucyaSteering_eq_mul, norm_mul, mul_pow]
  rw [hprod, sum_normSq_vertSteering hN_V, sum_normSq_horizSteering hN_H, mul_one]

/-- Wideband channel vector `H_m` at subcarrier `m`. -/
noncomputable def channelVector (A : CylindricalArray) (G : OfdmGrid) {N_p : ℕ}
    (paths : Fin N_p → PropagationPath) (m : ℕ) :
    Fin A.numVertLayers × Fin A.numHorizAntennas → ℂ :=
  fun p ↦ ∑ l : Fin N_p, (paths l).gain *
    Complex.exp (-Complex.I * ↑(2 * Real.pi * subcarrierFreq G m * (paths l).delay : ℝ)) *
    ucyaSteering A.numVertLayers A.numHorizAntennas (subcarrierFreq G m)
      A.radius A.vertSpacing G.lightSpeed (paths l).azimuth (paths l).elevation p
/-- Definitional expansion of `channelVector`. -/
theorem channelVector_def (A : CylindricalArray) (G : OfdmGrid) {N_p : ℕ}
    (paths : Fin N_p → PropagationPath) (m : ℕ) :
    channelVector A G paths m = fun p ↦ ∑ l : Fin N_p, (paths l).gain *
      Complex.exp (-Complex.I * ↑(2 * Real.pi * subcarrierFreq G m * (paths l).delay : ℝ)) *
      ucyaSteering A.numVertLayers A.numHorizAntennas (subcarrierFreq G m)
        A.radius A.vertSpacing G.lightSpeed (paths l).azimuth (paths l).elevation p := by rfl
/-- Structured summation formula for `channelVector` in terms of `ucyaSteering`. -/
theorem channelVector_eq_sum (A : CylindricalArray) (G : OfdmGrid) {N_p : ℕ}
    (paths : Fin N_p → PropagationPath) (m : ℕ)
    (p : Fin A.numVertLayers × Fin A.numHorizAntennas) :
    channelVector A G paths m p = ∑ l : Fin N_p, (paths l).gain *
      Complex.exp (-Complex.I * ↑(2 * Real.pi * subcarrierFreq G m * (paths l).delay : ℝ)) *
      ucyaSteering A.numVertLayers A.numHorizAntennas (subcarrierFreq G m)
        A.radius A.vertSpacing G.lightSpeed (paths l).azimuth (paths l).elevation p := by rfl
/-- Evaluation formula for `channelVector`. -/
@[simp] theorem channelVector_apply (A : CylindricalArray) (G : OfdmGrid) {N_p : ℕ}
    (paths : Fin N_p → PropagationPath) (m : ℕ)
    (p : Fin A.numVertLayers × Fin A.numHorizAntennas) :
    channelVector A G paths m p = ∑ l : Fin N_p, (paths l).gain * Complex.exp (-Complex.I *
      ↑(2 * Real.pi * (G.baseFreq + (m : ℝ) * G.spacing) * (paths l).delay : ℝ)) *
      ((Real.sqrt A.numVertLayers : ℂ)⁻¹ * Complex.exp (-Complex.I * ↑(2 * Real.pi *
        (G.baseFreq + (m : ℝ) * G.spacing) * A.vertSpacing * ((p.1 : ℝ) -
          ((A.numVertLayers : ℝ) - 1) / 2) * Real.cos (paths l).elevation / G.lightSpeed : ℝ)) *
      ((Real.sqrt A.numHorizAntennas : ℂ)⁻¹ * Complex.exp (Complex.I * ↑(2 * Real.pi *
        (G.baseFreq + (m : ℝ) * G.spacing) * A.radius * Real.sin (paths l).elevation *
          Real.cos ((paths l).azimuth - 2 * Real.pi * (p.2 : ℝ) /
            (A.numHorizAntennas : ℝ)) / G.lightSpeed : ℝ)))) := by
  rw [channelVector_eq_sum]; simp [subcarrierFreq_apply, ucyaSteering_apply]

/-- Received signal vector `r_m = H_m x_m + n_m` at subcarrier `m`. -/
noncomputable def receivedSignal (A : CylindricalArray) (G : OfdmGrid) {N_p : ℕ}
    (paths : Fin N_p → PropagationPath) (m : ℕ) (x : ℂ)
    (noise : Fin A.numVertLayers × Fin A.numHorizAntennas → ℂ) :
    Fin A.numVertLayers × Fin A.numHorizAntennas → ℂ :=
  fun p ↦ channelVector A G paths m p * x + noise p
/-- Definitional expansion of `receivedSignal`. -/
theorem receivedSignal_def (A : CylindricalArray) (G : OfdmGrid) {N_p : ℕ}
    (paths : Fin N_p → PropagationPath) (m : ℕ) (x : ℂ)
    (noise : Fin A.numVertLayers × Fin A.numHorizAntennas → ℂ) :
    receivedSignal A G paths m x noise =
      fun p ↦ channelVector A G paths m p * x + noise p := by rfl
/-- Structured evaluation formula for `receivedSignal` in terms of `channelVector`. -/
theorem receivedSignal_eq (A : CylindricalArray) (G : OfdmGrid) {N_p : ℕ}
    (paths : Fin N_p → PropagationPath) (m : ℕ) (x : ℂ)
    (noise : Fin A.numVertLayers × Fin A.numHorizAntennas → ℂ)
    (p : Fin A.numVertLayers × Fin A.numHorizAntennas) :
    receivedSignal A G paths m x noise p = channelVector A G paths m p * x + noise p := by rfl
/-- Evaluation formula for `receivedSignal`. -/
@[simp] theorem receivedSignal_apply (A : CylindricalArray) (G : OfdmGrid) {N_p : ℕ}
    (paths : Fin N_p → PropagationPath) (m : ℕ) (x : ℂ)
    (noise : Fin A.numVertLayers × Fin A.numHorizAntennas → ℂ)
    (p : Fin A.numVertLayers × Fin A.numHorizAntennas) :
    receivedSignal A G paths m x noise p = (∑ l : Fin N_p, (paths l).gain *
      Complex.exp (-Complex.I * ↑(2 * Real.pi * (G.baseFreq + (m : ℝ) * G.spacing) *
        (paths l).delay : ℝ)) *
      ((Real.sqrt A.numVertLayers : ℂ)⁻¹ * Complex.exp (-Complex.I * ↑(2 * Real.pi *
        (G.baseFreq + (m : ℝ) * G.spacing) * A.vertSpacing * ((p.1 : ℝ) -
          ((A.numVertLayers : ℝ) - 1) / 2) * Real.cos (paths l).elevation / G.lightSpeed : ℝ)) *
      ((Real.sqrt A.numHorizAntennas : ℂ)⁻¹ * Complex.exp (Complex.I * ↑(2 * Real.pi *
        (G.baseFreq + (m : ℝ) * G.spacing) * A.radius * Real.sin (paths l).elevation *
          Real.cos ((paths l).azimuth - 2 * Real.pi * (p.2 : ℝ) /
            (A.numHorizAntennas : ℝ)) / G.lightSpeed : ℝ))))) * x + noise p := by
  rw [receivedSignal_eq, channelVector_apply]

/-! ### 3. Step 1 Vertical Beam Selection Hybrid Beamformer -/

/-- One-based vertical beam frequency index `(i : ℕ) + 1`. -/
def beamFreqIndex {N_V : ℕ} (i : Fin N_V) : ℕ := (i : ℕ) + 1
/-- Definitional expansion of `beamFreqIndex`. -/
theorem beamFreqIndex_def (N_V : ℕ) :
    (beamFreqIndex : Fin N_V → ℕ) = fun (i : Fin N_V) ↦ (i : ℕ) + 1 := by rfl
/-- Evaluation formula for `beamFreqIndex`. -/
@[simp] theorem beamFreqIndex_apply {N_V : ℕ} (i : Fin N_V) :
    beamFreqIndex i = (i : ℕ) + 1 := by rfl

/-- Vertical DFT beamspace matrix `U_d ∈ ℂ^{N_V × N_V}`. -/
noncomputable def vertDftMat (N_V : ℕ) : Matrix (Fin N_V) (Fin N_V) ℂ :=
  Matrix.of fun n_V i ↦ Complex.exp (-Complex.I *
    ↑(2 * Real.pi / (N_V : ℝ) * vertLayerOffset N_V n_V * ((beamFreqIndex i : ℕ) : ℝ) : ℝ))
/-- Definitional expansion of `vertDftMat`. -/
theorem vertDftMat_def (N_V : ℕ) :
    vertDftMat N_V = Matrix.of fun n_V i ↦ Complex.exp (-Complex.I *
      ↑(2 * Real.pi / (N_V : ℝ) * vertLayerOffset N_V n_V *
        ((beamFreqIndex i : ℕ) : ℝ) : ℝ)) := by rfl
/-- Entrywise evaluation formula for `vertDftMat`. -/
@[simp] theorem vertDftMat_apply (N_V : ℕ) (n_V i : Fin N_V) :
    vertDftMat N_V n_V i = Complex.exp (-Complex.I *
      ↑(2 * Real.pi / (N_V : ℝ) * ((n_V : ℝ) - ((N_V : ℝ) - 1) / 2) *
        (((i : ℕ) + 1 : ℕ) : ℝ) : ℝ)) := by
  rw [vertDftMat_def]; simp [vertLayerOffset_apply, beamFreqIndex_apply]

/-- Step 1 phase shifter matrix `G_{PS,s1} = U_d ⊗ I_{N_H}`. -/
noncomputable def phaseShifterStep1 (N_V N_H : ℕ) :
    Matrix (Fin N_V × Fin N_H) (Fin N_V × Fin N_H) ℂ :=
  vertDftMat N_V ⊗ₖ (1 : Matrix (Fin N_H) (Fin N_H) ℂ)
/-- Definitional expansion of `phaseShifterStep1`. -/
theorem phaseShifterStep1_def (N_V N_H : ℕ) :
    phaseShifterStep1 N_V N_H = vertDftMat N_V ⊗ₖ (1 : Matrix (Fin N_H) (Fin N_H) ℂ) := by rfl
/-- Entrywise evaluation formula for `phaseShifterStep1`. -/
@[simp] theorem phaseShifterStep1_apply (N_V N_H : ℕ) (p q : Fin N_V × Fin N_H) :
    phaseShifterStep1 N_V N_H p q = if p.2 = q.2 then
      Complex.exp (-Complex.I * ↑(2 * Real.pi / (N_V : ℝ) *
        ((p.1 : ℝ) - ((N_V : ℝ) - 1) / 2) * (((q.1 : ℕ) + 1 : ℕ) : ℝ) : ℝ)) else 0 := by
  rw [phaseShifterStep1_def]; simp [Matrix.one_apply]

/-- All-ones column vector `1_n ∈ ℂ^{n × 1}`. -/
def onesCol (n : ℕ) : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
/-- Definitional expansion of `onesCol`. -/
theorem onesCol_def (n : ℕ) : onesCol n = Matrix.of fun _ _ ↦ (1 : ℂ) := by rfl
/-- Entrywise evaluation formula for `onesCol`. -/
@[simp] theorem onesCol_apply (n : ℕ) (i : Fin n) (j : Fin 1) : onesCol n i j = 1 := by rfl

/-- Step 1 array combiner matrix `G_{AC,s1} = I_{N_V} ⊗ 1_{N_H}`. -/
def arrayCombinerStep1 (N_V N_H : ℕ) : Matrix (Fin N_V × Fin N_H) (Fin N_V × Fin 1) ℂ :=
  (1 : Matrix (Fin N_V) (Fin N_V) ℂ) ⊗ₖ onesCol N_H
/-- Definitional expansion of `arrayCombinerStep1`. -/
theorem arrayCombinerStep1_def (N_V N_H : ℕ) :
    arrayCombinerStep1 N_V N_H = (1 : Matrix (Fin N_V) (Fin N_V) ℂ) ⊗ₖ onesCol N_H := by rfl
/-- Entrywise evaluation formula for `arrayCombinerStep1`. -/
@[simp] theorem arrayCombinerStep1_apply (N_V N_H : ℕ)
    (p : Fin N_V × Fin N_H) (q : Fin N_V × Fin 1) :
    arrayCombinerStep1 N_V N_H p q = if p.1 = q.1 then 1 else 0 := by
  rw [arrayCombinerStep1_def]; simp [Matrix.one_apply]

/-- Step 1 baseband combiner matrix `W_{BB,s1} = (N_V)^(-1/2) * I_{N_V}`. -/
noncomputable def basebandCombinerStep1 (N_V : ℕ) :
    Matrix (Fin N_V × Fin 1) (Fin N_V × Fin 1) ℂ :=
  ((Real.sqrt N_V : ℂ)⁻¹) • (1 : Matrix (Fin N_V × Fin 1) (Fin N_V × Fin 1) ℂ)
/-- Definitional expansion of `basebandCombinerStep1`. -/
theorem basebandCombinerStep1_def (N_V : ℕ) :
    basebandCombinerStep1 N_V =
      ((Real.sqrt N_V : ℂ)⁻¹) • (1 : Matrix (Fin N_V × Fin 1) (Fin N_V × Fin 1) ℂ) := by rfl
/-- Entrywise evaluation formula for `basebandCombinerStep1`. -/
@[simp] theorem basebandCombinerStep1_apply (N_V : ℕ) (p q : Fin N_V × Fin 1) :
    basebandCombinerStep1 N_V p q = if p = q then (Real.sqrt N_V : ℂ)⁻¹ else 0 := by
  rw [basebandCombinerStep1_def]; simp [Matrix.one_apply]

/-- Step 1 hybrid beamformer `W_{s1} = G_{PS,s1} * G_{AC,s1} * W_{BB,s1}`. -/
noncomputable def hybridBeamformerStep1 (N_V N_H : ℕ) :
    Matrix (Fin N_V × Fin N_H) (Fin N_V × Fin 1) ℂ :=
  phaseShifterStep1 N_V N_H * arrayCombinerStep1 N_V N_H * basebandCombinerStep1 N_V
/-- Definitional expansion of `hybridBeamformerStep1`. -/
theorem hybridBeamformerStep1_def (N_V N_H : ℕ) :
    hybridBeamformerStep1 N_V N_H =
      phaseShifterStep1 N_V N_H * arrayCombinerStep1 N_V N_H *
        basebandCombinerStep1 N_V := by rfl
/-- Kronecker simplification `W_{s1} = (√N_V)⁻¹ • (U_d ⊗ 1_{N_H})`. -/
theorem hybridBeamformerStep1_eq_smul_kronecker (N_V N_H : ℕ) :
    hybridBeamformerStep1 N_V N_H =
      ((Real.sqrt N_V : ℂ)⁻¹) • (vertDftMat N_V ⊗ₖ onesCol N_H) := by
  rw [hybridBeamformerStep1_def, phaseShifterStep1_def, arrayCombinerStep1_def,
    basebandCombinerStep1_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one]
/-- Entrywise evaluation formula for `hybridBeamformerStep1`. -/
@[simp] theorem hybridBeamformerStep1_apply (N_V N_H : ℕ)
    (p : Fin N_V × Fin N_H) (q : Fin N_V × Fin 1) :
    hybridBeamformerStep1 N_V N_H p q = (Real.sqrt N_V : ℂ)⁻¹ *
      Complex.exp (-Complex.I * ↑(2 * Real.pi / (N_V : ℝ) *
        ((p.1 : ℝ) - ((N_V : ℝ) - 1) / 2) * (((q.1 : ℕ) + 1 : ℕ) : ℝ) : ℝ)) := by
  rw [hybridBeamformerStep1_eq_smul_kronecker]; simp

/-- Channel angular dispersion factor
`γ = N_p⁻¹ * ∑ l, N_V * (W / f_c) * |f_c * h * cos(θ_l) / c|`. -/
noncomputable def chanDispersionFactor (N_V : ℕ) (h c W f_c : ℝ) {N_p : ℕ}
    (paths : Fin N_p → PropagationPath) : ℝ :=
  (N_p : ℝ)⁻¹ * ∑ l : Fin N_p,
    (N_V : ℝ) * (W / f_c) * |f_c * h * Real.cos (paths l).elevation / c|
/-- Definitional expansion of `chanDispersionFactor`. -/
theorem chanDispersionFactor_def (N_V : ℕ) (h c W f_c : ℝ) {N_p : ℕ} :
    (chanDispersionFactor N_V h c W f_c : (Fin N_p → PropagationPath) → ℝ) = fun paths ↦
      (N_p : ℝ)⁻¹ * ∑ l : Fin N_p,
        (N_V : ℝ) * (W / f_c) * |f_c * h * Real.cos (paths l).elevation / c| := by rfl
/-- Evaluation formula for `chanDispersionFactor`. -/
@[simp] theorem chanDispersionFactor_apply (N_V : ℕ) (h c W f_c : ℝ) {N_p : ℕ}
    (paths : Fin N_p → PropagationPath) :
    chanDispersionFactor N_V h c W f_c paths = (N_p : ℝ)⁻¹ * ∑ l : Fin N_p,
      (N_V : ℝ) * (W / f_c) * |f_c * h * Real.cos (paths l).elevation / c| := by rfl
/-- Nonnegativity of `chanDispersionFactor` for `0 ≤ W` and `0 ≤ f_c`. -/
theorem chanDispersionFactor_nonneg (N_V : ℕ) (h c W f_c : ℝ) {N_p : ℕ}
    (paths : Fin N_p → PropagationPath) (hW : 0 ≤ W) (hf_c : 0 ≤ f_c) :
    0 ≤ chanDispersionFactor N_V h c W f_c paths := by
  rw [chanDispersionFactor_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_p)) (Finset.sum_nonneg fun l _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N_V) (div_nonneg hW hf_c)) (abs_nonneg _)

/-! ### 4. Step 2 Horizontal Q-DFT Hybrid Beamformer -/

/-- Centered integer phase-mode order `(p : ℤ) - (P : ℤ)` ranging over `[-P, P]`. -/
def phaseModeOrder (P : ℕ) (p : Fin (2 * P + 1)) : ℤ := (p : ℤ) - (P : ℤ)
/-- Definitional expansion of `phaseModeOrder`. -/
theorem phaseModeOrder_def (P : ℕ) :
    phaseModeOrder P = fun (p : Fin (2 * P + 1)) ↦ (p : ℤ) - (P : ℤ) := by rfl
/-- Evaluation formula for `phaseModeOrder`. -/
@[simp] theorem phaseModeOrder_apply (P : ℕ) (p : Fin (2 * P + 1)) :
    phaseModeOrder P p = (p : ℤ) - (P : ℤ) := by rfl
/-- Bounds `-P ≤ phaseModeOrder P p ≤ P`. -/
theorem abs_phaseModeOrder_le (P : ℕ) (p : Fin (2 * P + 1)) :
    |phaseModeOrder P p| ≤ (P : ℤ) := by
  rw [phaseModeOrder_apply, abs_le]
  have hp : (p : ℕ) < 2 * P + 1 := p.isLt
  constructor <;> omega
/-- Natural-number magnitude bound `(phaseModeOrder P p).natAbs ≤ P`. -/
theorem natAbs_phaseModeOrder_le (P : ℕ) (p : Fin (2 * P + 1)) :
    (phaseModeOrder P p).natAbs ≤ P := by
  rw [phaseModeOrder_apply]; have hp : (p : ℕ) < 2 * P + 1 := p.isLt; omega

/-- Highest phase-mode order `P = ⌊2π f₀ r / c⌋` truncated at `0`. -/
noncomputable def highestPhaseMode (f₀ r c : ℝ) : ℕ := Int.toNat ⌊2 * Real.pi * f₀ * r / c⌋
/-- Definitional expansion of `highestPhaseMode`. -/
theorem highestPhaseMode_def :
    highestPhaseMode = fun f₀ r c ↦ Int.toNat ⌊2 * Real.pi * f₀ * r / c⌋ := by rfl
/-- Evaluation formula for `highestPhaseMode`. -/
@[simp] theorem highestPhaseMode_apply (f₀ r c : ℝ) :
    highestPhaseMode f₀ r c = Int.toNat ⌊2 * Real.pi * f₀ * r / c⌋ := by rfl
/-- Lower bound `highestPhaseMode f₀ r c ≤ 2π f₀ r / c` when `0 ≤ 2π f₀ r / c`. -/
theorem highestPhaseMode_le {f₀ r c : ℝ} (hnonneg : 0 ≤ 2 * Real.pi * f₀ * r / c) :
    (highestPhaseMode f₀ r c : ℝ) ≤ 2 * Real.pi * f₀ * r / c := by
  rw [highestPhaseMode_apply, ← Int.cast_natCast,
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnonneg)]
  exact Int.floor_le _
/-- Strict upper bound `2π f₀ r / c < highestPhaseMode f₀ r c + 1`. -/
theorem lt_highestPhaseMode_add_one (f₀ r c : ℝ) :
    2 * Real.pi * f₀ * r / c < (highestPhaseMode f₀ r c : ℝ) + 1 := by
  rw [highestPhaseMode_apply]
  have hlt := Int.lt_floor_add_one (2 * Real.pi * f₀ * r / c)
  have hcast : (⌊2 * Real.pi * f₀ * r / c⌋ : ℝ) ≤
      ((Int.toNat ⌊2 * Real.pi * f₀ * r / c⌋ : ℕ) : ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  linarith

/-- Vertical beam selection indicator matrix `J_B ∈ ℂ^{N_V × N_B}`. -/
def beamSelectorMat {N_V N_B : ℕ} (η : Fin N_B → Fin N_V) : Matrix (Fin N_V) (Fin N_B) ℂ :=
  Matrix.of fun n_V u ↦ if n_V = η u then 1 else 0
/-- Definitional expansion of `beamSelectorMat`. -/
theorem beamSelectorMat_def {N_V N_B : ℕ} (η : Fin N_B → Fin N_V) :
    beamSelectorMat η = Matrix.of fun n_V u ↦ if n_V = η u then 1 else 0 := by rfl
/-- Entrywise evaluation formula for `beamSelectorMat`. -/
@[simp] theorem beamSelectorMat_apply {N_V N_B : ℕ} (η : Fin N_B → Fin N_V)
    (n_V : Fin N_V) (u : Fin N_B) :
    beamSelectorMat η n_V u = if n_V = η u then 1 else 0 := by rfl

/-- Horizontal Q-DFT phase-mode matrix `U_{sH} ∈ ℂ^{N_H × (2P+1)}`. -/
noncomputable def horizModeMat (N_H P : ℕ) : Matrix (Fin N_H) (Fin (2 * P + 1)) ℂ :=
  Matrix.of fun n_H p ↦ Complex.exp (Complex.I *
    ↑(2 * Real.pi * (n_H : ℝ) * (phaseModeOrder P p : ℝ) / (N_H : ℝ) : ℝ))
/-- Definitional expansion of `horizModeMat`. -/
theorem horizModeMat_def (N_H P : ℕ) :
    horizModeMat N_H P = Matrix.of fun (n_H : Fin N_H) p ↦ Complex.exp (Complex.I *
      ↑(2 * Real.pi * (n_H : ℝ) * (phaseModeOrder P p : ℝ) / (N_H : ℝ) : ℝ)) := by rfl
/-- Entrywise evaluation formula for `horizModeMat`. -/
@[simp] theorem horizModeMat_apply (N_H P : ℕ) (n_H : Fin N_H) (p : Fin (2 * P + 1)) :
    horizModeMat N_H P n_H p = Complex.exp (Complex.I *
      ↑(2 * Real.pi * (n_H : ℝ) * ((p : ℝ) - (P : ℝ)) / (N_H : ℝ) : ℝ)) := by
  rw [horizModeMat_def]; simp [phaseModeOrder_apply]

/-- Selected vertical beam matrix `U_{sV} = U_d * J_B ∈ ℂ^{N_V × N_B}` (repaired sign in
eq. (647)). -/
noncomputable def selectedVertMat {N_V N_B : ℕ} (η : Fin N_B → Fin N_V) :
    Matrix (Fin N_V) (Fin N_B) ℂ :=
  Matrix.of fun n_V u ↦ Complex.exp (-Complex.I *
    ↑(2 * Real.pi / (N_V : ℝ) * vertLayerOffset N_V n_V *
      ((beamFreqIndex (η u) : ℕ) : ℝ) : ℝ))
/-- Definitional expansion of `selectedVertMat`. -/
theorem selectedVertMat_def {N_V N_B : ℕ} (η : Fin N_B → Fin N_V) :
    selectedVertMat η = Matrix.of fun n_V u ↦ Complex.exp (-Complex.I *
      ↑(2 * Real.pi / (N_V : ℝ) * vertLayerOffset N_V n_V *
        ((beamFreqIndex (η u) : ℕ) : ℝ) : ℝ)) := by rfl
/-- Entrywise evaluation formula for `selectedVertMat`. -/
@[simp] theorem selectedVertMat_apply {N_V N_B : ℕ} (η : Fin N_B → Fin N_V)
    (n_V : Fin N_V) (u : Fin N_B) :
    selectedVertMat η n_V u = Complex.exp (-Complex.I *
      ↑(2 * Real.pi / (N_V : ℝ) * ((n_V : ℝ) - ((N_V : ℝ) - 1) / 2) *
        (((η u : ℕ) + 1 : ℕ) : ℝ) : ℝ)) := by
  rw [selectedVertMat_def]; simp [vertLayerOffset_apply, beamFreqIndex_apply]
/-- Matrix product identity `U_d * J_B = U_{sV}`. -/
theorem vertDftMat_mul_beamSelectorMat {N_V N_B : ℕ} (η : Fin N_B → Fin N_V) :
    vertDftMat N_V * beamSelectorMat η = selectedVertMat η := by
  ext n_V u; simp [Matrix.mul_apply]

/-- Step 2 phase shifter matrix `G_{PS,s2} = U_d ⊗ U_{sH}`. -/
noncomputable def phaseShifterStep2 (N_V N_H P : ℕ) :
    Matrix (Fin N_V × Fin N_H) (Fin N_V × Fin (2 * P + 1)) ℂ :=
  vertDftMat N_V ⊗ₖ horizModeMat N_H P
/-- Definitional expansion of `phaseShifterStep2`. -/
theorem phaseShifterStep2_def (N_V N_H P : ℕ) :
    phaseShifterStep2 N_V N_H P = vertDftMat N_V ⊗ₖ horizModeMat N_H P := by rfl
/-- Entrywise evaluation formula for `phaseShifterStep2`. -/
@[simp] theorem phaseShifterStep2_apply (N_V N_H P : ℕ)
    (r : Fin N_V × Fin N_H) (c : Fin N_V × Fin (2 * P + 1)) :
    phaseShifterStep2 N_V N_H P r c = Complex.exp (-Complex.I * ↑(2 * Real.pi / (N_V : ℝ) *
      ((r.1 : ℝ) - ((N_V : ℝ) - 1) / 2) * (((c.1 : ℕ) + 1 : ℕ) : ℝ) : ℝ)) *
      Complex.exp (Complex.I *
        ↑(2 * Real.pi * (r.2 : ℝ) * ((c.2 : ℝ) - (P : ℝ)) / (N_H : ℝ) : ℝ)) := by
  rw [phaseShifterStep2_def]; simp

/-- Step 2 array combiner matrix `G_{AC,s2} = J_B ⊗ I_{2P+1}`. -/
def arrayCombinerStep2 {N_V N_B : ℕ} (η : Fin N_B → Fin N_V) (P : ℕ) :
    Matrix (Fin N_V × Fin (2 * P + 1)) (Fin N_B × Fin (2 * P + 1)) ℂ :=
  beamSelectorMat η ⊗ₖ (1 : Matrix (Fin (2 * P + 1)) (Fin (2 * P + 1)) ℂ)
/-- Definitional expansion of `arrayCombinerStep2`. -/
theorem arrayCombinerStep2_def {N_V N_B : ℕ} (η : Fin N_B → Fin N_V) (P : ℕ) :
    arrayCombinerStep2 η P =
      beamSelectorMat η ⊗ₖ (1 : Matrix (Fin (2 * P + 1)) (Fin (2 * P + 1)) ℂ) := by rfl
/-- Entrywise evaluation formula for `arrayCombinerStep2`. -/
@[simp] theorem arrayCombinerStep2_apply {N_V N_B : ℕ} (η : Fin N_B → Fin N_V) (P : ℕ)
    (r : Fin N_V × Fin (2 * P + 1)) (c : Fin N_B × Fin (2 * P + 1)) :
    arrayCombinerStep2 η P r c = if r.1 = η c.1 then if r.2 = c.2 then 1 else 0 else 0 := by
  rw [arrayCombinerStep2_def]; simp only [Matrix.kroneckerMap_apply, beamSelectorMat_apply,
    Matrix.one_apply]; split_ifs <;> simp

/-- Step 2 baseband combiner matrix `W_{BB,s2} = √(N_V / N_H) * I_{N_B × (2P+1)}`. -/
noncomputable def basebandCombinerStep2 (N_V N_H N_B P : ℕ) :
    Matrix (Fin N_B × Fin (2 * P + 1)) (Fin N_B × Fin (2 * P + 1)) ℂ :=
  ((Real.sqrt N_V / Real.sqrt N_H : ℝ) : ℂ) •
    (1 : Matrix (Fin N_B × Fin (2 * P + 1)) (Fin N_B × Fin (2 * P + 1)) ℂ)
/-- Definitional expansion of `basebandCombinerStep2`. -/
theorem basebandCombinerStep2_def (N_V N_H N_B P : ℕ) :
    basebandCombinerStep2 N_V N_H N_B P = ((Real.sqrt N_V / Real.sqrt N_H : ℝ) : ℂ) •
      (1 : Matrix (Fin N_B × Fin (2 * P + 1)) (Fin N_B × Fin (2 * P + 1)) ℂ) := by rfl
/-- Entrywise evaluation formula for `basebandCombinerStep2`. -/
@[simp] theorem basebandCombinerStep2_apply (N_V N_H N_B P : ℕ)
    (r c : Fin N_B × Fin (2 * P + 1)) :
    basebandCombinerStep2 N_V N_H N_B P r c =
      if r = c then ((Real.sqrt N_V / Real.sqrt N_H : ℝ) : ℂ) else 0 := by
  rw [basebandCombinerStep2_def]; simp [Matrix.one_apply]

/-- Step 2 hybrid beamformer `W_{s2} = G_{PS,s2} * G_{AC,s2} * W_{BB,s2}`. -/
noncomputable def hybridBeamformerStep2 {N_V N_B : ℕ} (N_H P : ℕ) (η : Fin N_B → Fin N_V) :
    Matrix (Fin N_V × Fin N_H) (Fin N_B × Fin (2 * P + 1)) ℂ :=
  phaseShifterStep2 N_V N_H P * arrayCombinerStep2 η P * basebandCombinerStep2 N_V N_H N_B P
/-- Definitional expansion of `hybridBeamformerStep2`. -/
theorem hybridBeamformerStep2_def {N_V N_B : ℕ} (N_H P : ℕ) (η : Fin N_B → Fin N_V) :
    hybridBeamformerStep2 N_H P η = phaseShifterStep2 N_V N_H P *
      arrayCombinerStep2 η P * basebandCombinerStep2 N_V N_H N_B P := by rfl
/-- Kronecker simplification `W_{s2} = (√N_V / √N_H) • (U_{sV} ⊗ U_{sH})`. -/
theorem hybridBeamformerStep2_eq_smul_kronecker {N_V N_B : ℕ} (N_H P : ℕ)
    (η : Fin N_B → Fin N_V) :
    hybridBeamformerStep2 N_H P η = ((Real.sqrt N_V / Real.sqrt N_H : ℝ) : ℂ) •
      (selectedVertMat η ⊗ₖ horizModeMat N_H P) := by
  rw [hybridBeamformerStep2_def, phaseShifterStep2_def, arrayCombinerStep2_def,
    basebandCombinerStep2_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    vertDftMat_mul_beamSelectorMat, Matrix.mul_smul, Matrix.mul_one]
/-- Entrywise evaluation formula for `hybridBeamformerStep2`. -/
@[simp] theorem hybridBeamformerStep2_apply {N_V N_B : ℕ} (N_H P : ℕ) (η : Fin N_B → Fin N_V)
    (r : Fin N_V × Fin N_H) (c : Fin N_B × Fin (2 * P + 1)) :
    hybridBeamformerStep2 N_H P η r c = ((Real.sqrt N_V / Real.sqrt N_H : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * ↑(2 * Real.pi / (N_V : ℝ) *
        ((r.1 : ℝ) - ((N_V : ℝ) - 1) / 2) * (((η c.1 : ℕ) + 1 : ℕ) : ℝ) : ℝ)) *
      Complex.exp (Complex.I *
        ↑(2 * Real.pi * (r.2 : ℝ) * ((c.2 : ℝ) - (P : ℝ)) / (N_H : ℝ) : ℝ))) := by
  rw [hybridBeamformerStep2_eq_smul_kronecker]; simp

/-- Beamspace-transformed vertical steering vector `ã_{V}(θ) = √N_V * U_{sV}^H a_V(θ)`. -/
noncomputable def vertTransformedSteering (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V)
    (f h c θ : ℝ) : Fin N_B → ℂ :=
  (Real.sqrt N_V : ℂ) • ((selectedVertMat η)ᴴ *ᵥ vertSteering N_V f h c θ)
/-- Definitional expansion of `vertTransformedSteering`. -/
theorem vertTransformedSteering_def (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) (f h c θ : ℝ) :
    vertTransformedSteering N_V η f h c θ =
      (Real.sqrt N_V : ℂ) • ((selectedVertMat η)ᴴ *ᵥ vertSteering N_V f h c θ) := by rfl
/-- Structured summation formula for `vertTransformedSteering`. -/
theorem vertTransformedSteering_eq_sum (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V)
    (f h c θ : ℝ) (u : Fin N_B) :
    vertTransformedSteering N_V η f h c θ u = (Real.sqrt N_V : ℂ) *
      ∑ n_V : Fin N_V, star (selectedVertMat η n_V u) * vertSteering N_V f h c θ n_V := by
  rw [vertTransformedSteering_def]; simp [Matrix.mulVec, dotProduct]

private theorem star_exp_neg_I_mul_ofReal (x : ℝ) :
    star (Complex.exp (-Complex.I * (x : ℂ))) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg,
    Complex.conj_ofReal]

private theorem star_exp_I_mul_ofReal (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

/-- Entrywise evaluation formula for `vertTransformedSteering`. -/
@[simp] theorem vertTransformedSteering_apply (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V)
    (f h c θ : ℝ) (u : Fin N_B) :
    vertTransformedSteering N_V η f h c θ u = (Real.sqrt N_V : ℂ) *
      ∑ n_V : Fin N_V, Complex.exp (Complex.I * ↑(2 * Real.pi / (N_V : ℝ) *
        ((n_V : ℝ) - ((N_V : ℝ) - 1) / 2) * (((η u : ℕ) + 1 : ℕ) : ℝ) : ℝ)) *
        ((Real.sqrt N_V : ℂ)⁻¹ * Complex.exp (-Complex.I * ↑(2 * Real.pi * f * h *
          ((n_V : ℝ) - ((N_V : ℝ) - 1) / 2) * Real.cos θ / c : ℝ))) := by
  rw [vertTransformedSteering_eq_sum]; congr 1; refine Finset.sum_congr rfl fun n_V _ ↦ ?_
  rw [selectedVertMat_apply, vertSteering_apply, star_exp_neg_I_mul_ofReal]

/-- Phase-mode-transformed horizontal steering vector
`ã_{H}(φ, θ) = (√N_H)⁻¹ * U_{sH}^H a_H(φ, θ)`. -/
noncomputable def horizTransformedSteering (N_H P : ℕ) (f r c φ θ : ℝ) :
    Fin (2 * P + 1) → ℂ :=
  ((Real.sqrt N_H : ℂ)⁻¹) • ((horizModeMat N_H P)ᴴ *ᵥ horizSteering N_H f r c φ θ)
/-- Definitional expansion of `horizTransformedSteering`. -/
theorem horizTransformedSteering_def (N_H P : ℕ) (f r c φ θ : ℝ) :
    horizTransformedSteering N_H P f r c φ θ = ((Real.sqrt N_H : ℂ)⁻¹) •
      ((horizModeMat N_H P)ᴴ *ᵥ horizSteering N_H f r c φ θ) := by rfl
/-- Structured summation formula for `horizTransformedSteering`. -/
theorem horizTransformedSteering_eq_sum (N_H P : ℕ) (f r c φ θ : ℝ) (p : Fin (2 * P + 1)) :
    horizTransformedSteering N_H P f r c φ θ p = (Real.sqrt N_H : ℂ)⁻¹ *
      ∑ n_H : Fin N_H, star (horizModeMat N_H P n_H p) * horizSteering N_H f r c φ θ n_H := by
  rw [horizTransformedSteering_def]; simp [Matrix.mulVec, dotProduct]
/-- Entrywise evaluation formula for `horizTransformedSteering`. -/
@[simp] theorem horizTransformedSteering_apply (N_H P : ℕ) (f r c φ θ : ℝ)
    (p : Fin (2 * P + 1)) :
    horizTransformedSteering N_H P f r c φ θ p = (Real.sqrt N_H : ℂ)⁻¹ *
      ∑ n_H : Fin N_H, Complex.exp (-Complex.I * ↑(2 * Real.pi * (n_H : ℝ) *
        ((p : ℝ) - (P : ℝ)) / (N_H : ℝ) : ℝ)) * ((Real.sqrt N_H : ℂ)⁻¹ *
          Complex.exp (Complex.I * ↑(2 * Real.pi * f * r * Real.sin θ *
            Real.cos (φ - 2 * Real.pi * (n_H : ℝ) / (N_H : ℝ)) / c : ℝ))) := by
  rw [horizTransformedSteering_eq_sum]; congr 1; refine Finset.sum_congr rfl fun n_H _ ↦ ?_
  rw [horizModeMat_apply, horizSteering_apply, star_exp_I_mul_ofReal]

/-- Kronecker product identity `W_{s2}^H *ᵥ a(φ, θ) = ã_V(θ) ⊗ ã_H(φ, θ)`. -/
theorem hybridBeamformerStep2_conjTranspose_mulVec_ucyaSteering {N_V N_B : ℕ}
    (N_H P : ℕ) (η : Fin N_B → Fin N_V) (f r h c φ θ : ℝ) :
    (hybridBeamformerStep2 N_H P η)ᴴ *ᵥ ucyaSteering N_V N_H f r h c φ θ =
      fun pq ↦ vertTransformedSteering N_V η f h c θ pq.1 *
        horizTransformedSteering N_H P f r c φ θ pq.2 := by
  rw [hybridBeamformerStep2_eq_smul_kronecker, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_kronecker, Matrix.smul_mulVec, ucyaSteering_def]
  ext ⟨u, p⟩
  have hmul := Matrix.kronecker_mulVec_mul (selectedVertMat η)ᴴ (horizModeMat N_H P)ᴴ
    (vertSteering N_V f h c θ) (horizSteering N_H f r c φ θ)
  simp only [Pi.smul_apply, smul_eq_mul, congrFun hmul (u, p), vertTransformedSteering_def,
    horizTransformedSteering_def, Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

end Papers.arxiv_2102_10746
