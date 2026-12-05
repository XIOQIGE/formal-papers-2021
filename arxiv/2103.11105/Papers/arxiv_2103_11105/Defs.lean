module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yun Chen, Da Chen, and Tao Jiang, "Beam-Squint Mitigating for Reconfigurable Intelligent Surface
Aided Wideband MmWave Communications", arXiv:2103.11105 (v1), https://arxiv.org/abs/2103.11105.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.PhaseExtraction
public import PaperLib.InformationTheory.ChannelCapacity.ArrayChannel.Defs
public import PaperLib.LinearAlgebra.TraceNorm.RegularBlock
public import PaperLib.Probability.Distributions.RayleighFading.Beamforming
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Shared Definitions for RIS-Aided Wideband MmWave Beam-Squint Mitigation

Core mathematical definitions and unfolding/evaluation lemmas for `arXiv:2103.11105v1`, built over
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`InformationTheory.steeringVector`,
`InformationTheory.phaseShiftDiag`, `InformationTheory.IsUnimodularDiag`,
`ProbabilityTheory.mrtBeamformer`, `Matrix.allOnes`, and `Matrix.phaseExtract`) inside
`namespace Papers.arxiv_2103_11105`.
-/

public section

open scoped Matrix ComplexConjugate
open PaperLib

namespace Papers.arxiv_2103_11105

/-! ### 1. Wideband OFDM Grid, Spatial Angles, Channels, and MRT Rate -/

/-- Frequency $f_k = f_{\mathrm{c}} + \frac{f_{\mathrm{s}}}{K}\left(k - \frac{K-1}{2}\right)$
of the $k$-th OFDM subcarrier (`0`-indexed `k : Fin K`). -/
@[expose] noncomputable def subcarrierFreq (fc fs : ℝ) (K : ℕ) (k : Fin K) : ℝ :=
  fc + (fs / (K : ℝ)) * ((k.1 : ℝ) - ((K : ℝ) - 1) / 2)

theorem subcarrierFreq_def (fc fs : ℝ) (K : ℕ) (k : Fin K) :
    subcarrierFreq fc fs K k = fc + (fs / (K : ℝ)) * ((k.1 : ℝ) - ((K : ℝ) - 1) / 2) :=
  rfl

/-- Central carrier wavelength $\lambda = c / f_{\mathrm{c}}$. -/
@[expose] noncomputable def wavelength (c fc : ℝ) : ℝ := c / fc

theorem wavelength_def (c fc : ℝ) : wavelength c fc = c / fc := rfl

/-- Half-wavelength antenna-element spacing $d = \lambda / 2 = c / (2 f_{\mathrm{c}})$. -/
@[expose] noncomputable def halfWavelength (c fc : ℝ) : ℝ := c / (2 * fc)

theorem halfWavelength_def (c fc : ℝ) : halfWavelength c fc = c / (2 * fc) := rfl

/-- Physical beam-squint spatial angle $\phi_k = \frac{f_k}{c} d \sin(\theta)$. -/
@[expose] noncomputable def spatialAnglePhysical (c fc f θ : ℝ) : ℝ :=
  (f / c) * halfWavelength c fc * Real.sin θ

theorem spatialAnglePhysical_def (c fc f θ : ℝ) :
    spatialAnglePhysical c fc f θ = (f / c) * halfWavelength c fc * Real.sin θ := rfl

/-- Reduced wideband spatial angle $\phi_k = \frac{f_k}{2 f_{\mathrm{c}}} \sin(\theta)$. -/
@[expose] noncomputable def spatialAngle (fc f θ : ℝ) : ℝ :=
  (f / (2 * fc)) * Real.sin θ

theorem spatialAngle_def (fc f θ : ℝ) :
    spatialAngle fc f θ = (f / (2 * fc)) * Real.sin θ := rfl

/-- Path propagation delay phase factor $\beta_k = e^{-j 2\pi \tau f_k}$. -/
@[expose] noncomputable def delayComponent (τ f : ℝ) : ℂ :=
  Complex.exp (-(↑(2 * Real.pi * τ * f) * Complex.I))

theorem delayComponent_def (τ f : ℝ) :
    delayComponent τ f = Complex.exp (-(↑(2 * Real.pi * τ * f) * Complex.I)) := rfl

/-- Normalized $N$-element ULA array response vector $\mathbf{a}_N(\phi)$ built from
`InformationTheory.steeringVector`. -/
@[expose] noncomputable def ulaVec (N : ℕ) (φ : ℝ) : Fin N → ℂ :=
  (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • InformationTheory.steeringVector (-2 * φ) N

theorem ulaVec_eq_smul_steeringVector (N : ℕ) (φ : ℝ) :
    ulaVec N φ = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • InformationTheory.steeringVector (-2 * φ) N :=
  rfl

theorem ulaVec_def (N : ℕ) (φ : ℝ) :
    ulaVec N φ = fun n ↦
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * Complex.exp (↑(2 * Real.pi * (n.1 : ℝ) * φ) * Complex.I) := by
  ext n
  simp only [ulaVec, Pi.smul_apply, smul_eq_mul, InformationTheory.steeringVector_apply]
  congr 2
  push_cast
  ring

@[simp]
theorem ulaVec_apply (N : ℕ) (φ : ℝ) (n : Fin N) :
    ulaVec N φ n =
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * Complex.exp (↑(2 * Real.pi * (n.1 : ℝ) * φ) * Complex.I) :=
  congrFun (ulaVec_def N φ) n

/-- Normalized $N$-element ULA column vector $\mathbf{a}_N(\phi) \in \mathbb{C}^{N \times 1}$. -/
@[expose] noncomputable def ulaCol (N : ℕ) (φ : ℝ) : Matrix (Fin N) (Fin 1) ℂ :=
  Matrix.replicateCol (Fin 1) (ulaVec N φ)

theorem ulaCol_def (N : ℕ) (φ : ℝ) :
    ulaCol N φ = Matrix.replicateCol (Fin 1) (ulaVec N φ) := rfl

@[simp]
theorem ulaCol_apply (N : ℕ) (φ : ℝ) (n : Fin N) (j : Fin 1) :
    ulaCol N φ n j = ulaVec N φ n := rfl

/-- Unit-modulus RIS reflection vector $[e^{j\phi_1}, \dots, e^{j\phi_M}]^T$. -/
@[expose] noncomputable def risPhaseVec {M : ℕ} (φ : Fin M → ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (↑(φ m) * Complex.I)

theorem risPhaseVec_def {M : ℕ} (φ : Fin M → ℝ) :
    risPhaseVec φ = fun m ↦ Complex.exp (↑(φ m) * Complex.I) := rfl

@[simp]
theorem risPhaseVec_apply {M : ℕ} (φ : Fin M → ℝ) (m : Fin M) :
    risPhaseVec φ m = Complex.exp (↑(φ m) * Complex.I) := rfl

/-- Diagonal passive RIS phase-shift matrix $\mathbf{\Phi} = \mathrm{diag}(e^{j\phi_1}, \dots,
e^{j\phi_M})$, instantiated as `InformationTheory.phaseShiftDiag`. -/
noncomputable abbrev risPhaseMatrix {M : ℕ} (φ : Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  InformationTheory.phaseShiftDiag φ

theorem risPhaseMatrix_def {M : ℕ} (φ : Fin M → ℝ) :
    risPhaseMatrix φ = Matrix.diagonal (risPhaseVec φ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [risPhaseMatrix, InformationTheory.phaseShiftDiag_apply_self, mul_comm]
  · simp [risPhaseMatrix, InformationTheory.phaseShiftDiag_apply_ne, hij]

theorem risPhaseMatrix_apply_same {M : ℕ} (φ : Fin M → ℝ) (m : Fin M) :
    risPhaseMatrix φ m m = Complex.exp (↑(φ m) * Complex.I) := by
  simp [risPhaseMatrix, InformationTheory.phaseShiftDiag_apply_self, mul_comm]

theorem risPhaseMatrix_apply_ne {M : ℕ} (φ : Fin M → ℝ) {i j : Fin M} (hij : i ≠ j) :
    risPhaseMatrix φ i j = 0 :=
  InformationTheory.phaseShiftDiag_apply_ne φ hij

/-- Passive RIS constant-modulus diagonal constraint: $\mathbf{\Phi}$ is diagonal with
$|[\mathbf{\Phi}]_{m,m}| = 1$ for all $m$, instantiated as `InformationTheory.IsUnimodularDiag`. -/
abbrev IsUnitModulusDiag {M : ℕ} (Φ : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  InformationTheory.IsUnimodularDiag Φ

theorem isUnitModulusDiag_def {M : ℕ} (Φ : Matrix (Fin M) (Fin M) ℂ) :
    IsUnitModulusDiag Φ ↔ (∀ i j, i ≠ j → Φ i j = 0) ∧ (∀ m, ‖Φ m m‖ = 1) := by
  rw [IsUnitModulusDiag, InformationTheory.isUnimodularDiag_iff]
  exact and_comm

/-- LoS BS–RIS channel matrix $\mathbf{H}_{\mathrm{BR},k} = \sqrt{MN}\, \alpha_{\mathrm{BR}}
\beta_{\mathrm{BR},k}\,
  \mathbf{a}_M(\phi_{\mathrm{BR},k}) \mathbf{a}_N^*(\varphi_{\mathrm{BR},k})$. -/
@[expose] noncomputable def bsRisChannel (M N : ℕ) (αBR βBR : ℂ) (φBR ψBR : ℝ) :
    Matrix (Fin M) (Fin N) ℂ :=
  (((Real.sqrt (M * N) : ℝ) : ℂ) * αBR * βBR) • (ulaCol M φBR * (ulaCol N ψBR)ᴴ)

theorem bsRisChannel_def (M N : ℕ) (αBR βBR : ℂ) (φBR ψBR : ℝ) :
    bsRisChannel M N αBR βBR φBR ψBR =
      (((Real.sqrt (M * N) : ℝ) : ℂ) * αBR * βBR) • (ulaCol M φBR * (ulaCol N ψBR)ᴴ) :=
  rfl

/-- LoS RIS–user channel row vector $\mathbf{h}_{\mathrm{Ru},k} = \sqrt{M}\, \alpha_{\mathrm{Ru}}
\beta_{\mathrm{Ru},k}\, \mathbf{a}_M^*(\varphi_{\mathrm{Ru},k})$. -/
@[expose] noncomputable def losUserChannel (M : ℕ) (αRu βRu : ℂ) (φRu : ℝ) :
    Matrix (Fin 1) (Fin M) ℂ :=
  (((Real.sqrt M : ℝ) : ℂ) * αRu * βRu) • (ulaCol M φRu)ᴴ

theorem losUserChannel_def (M : ℕ) (αRu βRu : ℂ) (φRu : ℝ) :
    losUserChannel M αRu βRu φRu =
      (((Real.sqrt M : ℝ) : ℂ) * αRu * βRu) • (ulaCol M φRu)ᴴ :=
  rfl

/-- Multipath NLoS RIS–user channel row vector $\mathbf{h}_{\mathrm{Ru},k} = \sqrt{M/L}
\sum_{l=1}^L \alpha_{\mathrm{Ru},l} \beta_{\mathrm{Ru},l,k}\,
  \mathbf{a}_M^*(\varphi_{\mathrm{Ru},l,k})$. -/
@[expose] noncomputable def nlosUserChannel (M L : ℕ) (αRu βRu : Fin L → ℂ) (φRu : Fin L → ℝ) :
    Matrix (Fin 1) (Fin M) ℂ :=
  ((Real.sqrt ((M : ℝ) / (L : ℝ)) : ℝ) : ℂ) •
    ∑ l : Fin L, (αRu l * βRu l) • (ulaCol M (φRu l))ᴴ

theorem nlosUserChannel_def (M L : ℕ) (αRu βRu : Fin L → ℂ) (φRu : Fin L → ℝ) :
    nlosUserChannel M L αRu βRu φRu =
      ((Real.sqrt ((M : ℝ) / (L : ℝ)) : ℝ) : ℂ) •
        ∑ l : Fin L, (αRu l * βRu l) • (ulaCol M (φRu l))ᴴ :=
  rfl

/-- Squared Euclidean norm $\|\mathbf{g}\|_2^2 = \sum_{n=0}^{N-1} |g_n|^2$ of a row vector. -/
@[expose] noncomputable def rowNormSq {N : ℕ} (g : Matrix (Fin 1) (Fin N) ℂ) : ℝ :=
  ∑ n : Fin N, ‖g 0 n‖ ^ 2

theorem rowNormSq_def {N : ℕ} (g : Matrix (Fin 1) (Fin N) ℂ) :
    rowNormSq g = ∑ n : Fin N, ‖g 0 n‖ ^ 2 := rfl

/-- Maximum ratio transmitting (MRT) precoding column vector
$\mathbf{f}_k = \sqrt{P} \frac{\mathbf{g}_k^*}{\|\mathbf{g}_k\|_2} \in \mathbb{C}^{N \times 1}$,
defined via `ProbabilityTheory.mrtBeamformer`. -/
@[expose] noncomputable def mrtBeamformer {N : ℕ} (P : ℝ) (g : Matrix (Fin 1) (Fin N) ℂ) :
    Matrix (Fin N) (Fin 1) ℂ :=
  ((Real.sqrt P : ℝ) : ℂ) •
    Matrix.replicateCol (Fin 1) (ProbabilityTheory.mrtBeamformer (WithLp.toLp 2 (star (g 0)))).ofLp

theorem mrtBeamformer_def {N : ℕ} (P : ℝ) (g : Matrix (Fin 1) (Fin N) ℂ) :
    mrtBeamformer P g = ((Real.sqrt P / Real.sqrt (rowNormSq g) : ℝ) : ℂ) • gᴴ := by
  have hsq : ‖WithLp.toLp 2 (star (g 0))‖ ^ 2 = rowNormSq g := by
    rw [EuclideanSpace.norm_sq_eq, rowNormSq]
    exact Finset.sum_congr rfl fun n _ ↦ by simp
  have hnorm : ‖WithLp.toLp 2 (star (g 0))‖ = Real.sqrt (rowNormSq g) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  ext n j
  fin_cases j
  rw [mrtBeamformer, ProbabilityTheory.mrtBeamformer_def, hnorm]
  simp [div_eq_mul_inv, mul_assoc]

/-- Received user signal
$y_k = (\mathbf{h}_{\mathrm{Ru},k} \mathbf{\Phi} \mathbf{H}_{\mathrm{BR},k}) \mathbf{f}_k s_k + n_k$
at the $k$-th subcarrier. -/
@[expose] noncomputable def receivedSignal {M N : ℕ} (hRu : Matrix (Fin 1) (Fin M) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (HBR : Matrix (Fin M) (Fin N) ℂ)
    (f : Matrix (Fin N) (Fin 1) ℂ) (s n : ℂ) : ℂ :=
  ((hRu * Φ * HBR * f) 0 0) * s + n

theorem receivedSignal_def {M N : ℕ} (hRu : Matrix (Fin 1) (Fin M) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ) (HBR : Matrix (Fin M) (Fin N) ℂ)
    (f : Matrix (Fin N) (Fin 1) ℂ) (s n : ℂ) :
    receivedSignal hRu Φ HBR f s n = ((hRu * Φ * HBR * f) 0 0) * s + n := rfl

/-- Subcarrier rate $R_k = \log_2(1 + (P / \sigma_n^2) \|\mathbf{g}_k\|_2^2)$. -/
@[expose] noncomputable def subcarrierRate {N : ℕ} (P σSq : ℝ) (g : Matrix (Fin 1) (Fin N) ℂ) : ℝ :=
  Real.logb 2 (1 + (P / σSq) * rowNormSq g)

theorem subcarrierRate_def {N : ℕ} (P σSq : ℝ) (g : Matrix (Fin 1) (Fin N) ℂ) :
    subcarrierRate P σSq g = Real.logb 2 (1 + (P / σSq) * rowNormSq g) := rfl

/-- Wideband OFDM achievable sum rate
$R_{\mathrm{sum}} = \frac{1}{K} \sum_{k=1}^K \log_2\left(1 + \frac{P}{\sigma_n^2}
\|\mathbf{h}_{\mathrm{Ru},k} \mathbf{\Phi} \mathbf{H}_{\mathrm{BR},k}\|_2^2\right)$. -/
@[expose] noncomputable def sumRate (K M N : ℕ) (P σSq : ℝ)
    (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ)
    (HBR : Fin K → Matrix (Fin M) (Fin N) ℂ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, subcarrierRate P σSq (hRu k * Φ * HBR k)

theorem sumRate_def (K M N : ℕ) (P σSq : ℝ)
    (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ)
    (Φ : Matrix (Fin M) (Fin M) ℂ)
    (HBR : Fin K → Matrix (Fin M) (Fin N) ℂ) :
    sumRate K M N P σSq hRu Φ HBR =
      (1 / (K : ℝ)) * ∑ k : Fin K, subcarrierRate P σSq (hRu k * Φ * HBR k) :=
  rfl

/-! ### 2. LoS Coherent Array Gain and Central-Subcarrier Phase Design -/

/-- Coherent RIS array factor $z_k(\boldsymbol{\phi}) = \sum_{m=0}^{M-1}
e^{j 2\pi m (\phi_{\mathrm{BR},k} - \varphi_{\mathrm{Ru},k}) + j \phi_m}$. -/
@[expose] noncomputable def losArraySum (M : ℕ) (φBR φRu : ℝ) (φ : Fin M → ℝ) : ℂ :=
  ∑ m : Fin M,
    Complex.exp (↑(2 * Real.pi * (m.1 : ℝ) * (φBR - φRu) + φ m) * Complex.I)

theorem losArraySum_def (M : ℕ) (φBR φRu : ℝ) (φ : Fin M → ℝ) :
    losArraySum M φBR φRu φ =
      ∑ m : Fin M,
        Complex.exp (↑(2 * Real.pi * (m.1 : ℝ) * (φBR - φRu) + φ m) * Complex.I) :=
  rfl

/-- Per-subcarrier optimal RIS phase $\phi_m^{\mathrm{opt}} = 2\pi m (-\phi_{\mathrm{BR},k} +
\varphi_{\mathrm{Ru},k})$. -/
@[expose] noncomputable def losOptPhase {M : ℕ} (φBR φRu : ℝ) (m : Fin M) : ℝ :=
  2 * Real.pi * (m.1 : ℝ) * (-φBR + φRu)

theorem losOptPhase_def {M : ℕ} (φBR φRu : ℝ) (m : Fin M) :
    losOptPhase φBR φRu m = 2 * Real.pi * (m.1 : ℝ) * (-φBR + φRu) := rfl

/-- Jensen upper bound $R^{\mathrm{ub}} = \log_2(1 + \frac{P N \cdot \mathrm{gainSq}}{\sigma_n^2 K}
\sum_{k=0}^{K-1} |z_k(\boldsymbol{\phi})|^2)$ on the wideband LoS sum rate. -/
@[expose] noncomputable def losRateUpperBound (K M N : ℕ) (P σSq gainSq : ℝ)
    (φBR φRu : Fin K → ℝ) (φ : Fin M → ℝ) : ℝ :=
  Real.logb 2
    (1 + (P * (N : ℝ) * gainSq / (σSq * (K : ℝ))) *
      ∑ k : Fin K, ‖losArraySum M (φBR k) (φRu k) φ‖ ^ 2)

theorem losRateUpperBound_def (K M N : ℕ) (P σSq gainSq : ℝ)
    (φBR φRu : Fin K → ℝ) (φ : Fin M → ℝ) :
    losRateUpperBound K M N P σSq gainSq φBR φRu φ =
      Real.logb 2
        (1 + (P * (N : ℝ) * gainSq / (σSq * (K : ℝ))) *
          ∑ k : Fin K, ‖losArraySum M (φBR k) (φRu k) φ‖ ^ 2) :=
  rfl

/-- Proposed central-subcarrier LoS phase design $\phi_m = \pi m (\sin\vartheta_{\mathrm{Ru}} -
\sin\theta_{\mathrm{BR}})$. -/
@[expose] noncomputable def centralLosPhase {M : ℕ} (θBR ϑRu : ℝ) (m : Fin M) : ℝ :=
  Real.pi * (m.1 : ℝ) * (Real.sin ϑRu - Real.sin θBR)

theorem centralLosPhase_def {M : ℕ} (θBR ϑRu : ℝ) (m : Fin M) :
    centralLosPhase θBR ϑRu m = Real.pi * (m.1 : ℝ) * (Real.sin ϑRu - Real.sin θBR) := rfl

/-! ### 3. NLoS Two-Stage RIS Splitting, MCCM, and SVD Phase Extraction -/

/-- All-ones column vector $\mathbf{1}_M \in \mathbb{C}^{M \times 1}$, instantiated as
`Matrix.allOnes (Fin M) (Fin 1) ℂ`. -/
abbrev allOnesCol (M : ℕ) : Matrix (Fin M) (Fin 1) ℂ :=
  Matrix.allOnes (Fin M) (Fin 1) ℂ

theorem allOnesCol_def (M : ℕ) : allOnesCol M = Matrix.allOnes (Fin M) (Fin 1) ℂ := rfl

@[simp]
theorem allOnesCol_apply (M : ℕ) (i : Fin M) (j : Fin 1) : allOnesCol M i j = 1 := rfl

/-- All-ones square matrix $\mathbf{B}_M = \mathbf{1}_M \mathbf{1}_M^* \in \mathbb{C}^{M \times M}$,
instantiated as `Matrix.allOnes (Fin M) (Fin M) ℂ`. -/
abbrev allOnesMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.allOnes (Fin M) (Fin M) ℂ

theorem allOnesMatrix_def (M : ℕ) : allOnesMatrix M = Matrix.allOnes (Fin M) (Fin M) ℂ := rfl

@[simp]
theorem allOnesMatrix_apply (M : ℕ) (i j : Fin M) : allOnesMatrix M i j = 1 := rfl

/-- Normalized BS–RIS wave vector $\sqrt{M}\,\mathbf{\Phi}_1 \mathbf{a}_M(\phi_{\mathrm{BR}})$
after the first RIS stage. -/
@[expose] noncomputable def receivedWaveVec (M : ℕ) (φ₁ : Fin M → ℝ) (φBR : ℝ) :
    Matrix (Fin M) (Fin 1) ℂ :=
  Matrix.of (fun m _ ↦ Complex.exp (↑(φ₁ m + 2 * Real.pi * (m.1 : ℝ) * φBR) * Complex.I))

theorem receivedWaveVec_def (M : ℕ) (φ₁ : Fin M → ℝ) (φBR : ℝ) :
    receivedWaveVec M φ₁ φBR =
      Matrix.of (fun m _ ↦ Complex.exp (↑(φ₁ m + 2 * Real.pi * (m.1 : ℝ) * φBR) * Complex.I)) :=
  rfl

@[simp]
theorem receivedWaveVec_apply (M : ℕ) (φ₁ : Fin M → ℝ) (φBR : ℝ) (m : Fin M) (j : Fin 1) :
    receivedWaveVec M φ₁ φBR m j =
      Complex.exp (↑(φ₁ m + 2 * Real.pi * (m.1 : ℝ) * φBR) * Complex.I) :=
  rfl

/-- Mean channel covariance matrix (MCCM)
$\mathbf{R}_{\mathrm{MCCM}} =
  \frac{1}{K} \sum_{k=1}^K \mathbf{h}_{\mathrm{Ru},k}^* \mathbf{h}_{\mathrm{Ru},k}$. -/
@[expose] noncomputable def mccmMatrix (K M : ℕ) (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  (((K : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, (hRu k)ᴴ * hRu k

theorem mccmMatrix_def (K M : ℕ) (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ) :
    mccmMatrix K M hRu = (((K : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, (hRu k)ᴴ * hRu k := rfl

/-- First left singular vector $\mathbf{u}_1$ (column `0` of $U \in \mathrm{U}(M)$) when `0 < M`. -/
@[expose] def firstSingularVec {M : ℕ} (hM : 0 < M)
    (U : Matrix.unitaryGroup (Fin M) ℂ) : Fin M → ℂ :=
  fun m ↦ (U : Matrix (Fin M) (Fin M) ℂ) m ⟨0, hM⟩

theorem firstSingularVec_def {M : ℕ} (hM : 0 < M) (U : Matrix.unitaryGroup (Fin M) ℂ) :
    firstSingularVec hM U = fun m ↦ (U : Matrix (Fin M) (Fin M) ℂ) m ⟨0, hM⟩ := rfl

@[simp]
theorem firstSingularVec_apply {M : ℕ} (hM : 0 < M)
    (U : Matrix.unitaryGroup (Fin M) ℂ) (m : Fin M) :
    firstSingularVec hM U m = (U : Matrix (Fin M) (Fin M) ℂ) m ⟨0, hM⟩ := rfl

/-- Norm-constrained unconstrained optimal forwarding vector $\sqrt{M}\,\mathbf{u}_1$. -/
@[expose] noncomputable def optUnconstrainedVec {M : ℕ} (hM : 0 < M)
    (U : Matrix.unitaryGroup (Fin M) ℂ) : Fin M → ℂ :=
  fun m ↦ ((Real.sqrt M : ℝ) : ℂ) * firstSingularVec hM U m

theorem optUnconstrainedVec_def {M : ℕ} (hM : 0 < M) (U : Matrix.unitaryGroup (Fin M) ℂ) :
    optUnconstrainedVec hM U = fun m ↦ ((Real.sqrt M : ℝ) : ℂ) * firstSingularVec hM U m := rfl

/-- Optimal unconstrained diagonal matrix $\mathbf{\Phi}_2^{\mathrm{unconstr}} =
\mathrm{diag}(\sqrt{M}\,\mathbf{u}_1)$ subject to $\|\mathbf{\Phi}_2\|_F^2 \le M$. -/
@[expose] noncomputable def optUnconstrainedDiag {M : ℕ} (hM : 0 < M)
    (U : Matrix.unitaryGroup (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal (optUnconstrainedVec hM U)

theorem optUnconstrainedDiag_def {M : ℕ} (hM : 0 < M) (U : Matrix.unitaryGroup (Fin M) ℂ) :
    optUnconstrainedDiag hM U = Matrix.diagonal (optUnconstrainedVec hM U) := rfl

/-- Entrywise unit-modulus phase extraction `Matrix.phaseExtract`. -/
noncomputable abbrev phaseExtractVec {M : ℕ} (u : Fin M → ℂ) : Fin M → ℂ :=
  Matrix.phaseExtract u

theorem phaseExtractVec_def {M : ℕ} (u : Fin M → ℂ) :
    phaseExtractVec u = fun m ↦ if u m = 0 then 1 else u m / (‖u m‖ : ℂ) := rfl

/-- Diagonal constant-modulus RIS forwarding matrix $\mathbf{\Phi}_2 =
\mathrm{diag}(\mathrm{phaseExtract}(\mathbf{u}_1))$. -/
@[expose] noncomputable def phaseExtractMatrix {M : ℕ} (u : Fin M → ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal (phaseExtractVec u)

theorem phaseExtractMatrix_def {M : ℕ} (u : Fin M → ℂ) :
    phaseExtractMatrix u = Matrix.diagonal (phaseExtractVec u) := rfl

/-- Central-subcarrier BS–RIS receiver phase $\phi_{1,m} = -\pi m \sin\theta_{\mathrm{BR}}$. -/
@[expose] noncomputable def centralNlosRxPhase {M : ℕ} (θBR : ℝ) (m : Fin M) : ℝ :=
  -(Real.pi * (m.1 : ℝ) * Real.sin θBR)

theorem centralNlosRxPhase_def {M : ℕ} (θBR : ℝ) (m : Fin M) :
    centralNlosRxPhase θBR m = -(Real.pi * (m.1 : ℝ) * Real.sin θBR) := rfl

/-- Combined MCCM-SVD constant-modulus RIS phase-shift matrix $\mathbf{\Phi} =
\mathbf{\Phi}_2 \mathbf{\Phi}_1$. -/
@[expose] noncomputable def mccmRisMatrix {M : ℕ} (θBR : ℝ) (u₁ : Fin M → ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  phaseExtractMatrix u₁ * risPhaseMatrix (centralNlosRxPhase θBR)

theorem mccmRisMatrix_def {M : ℕ} (θBR : ℝ) (u₁ : Fin M → ℂ) :
    mccmRisMatrix θBR u₁ = phaseExtractMatrix u₁ * risPhaseMatrix (centralNlosRxPhase θBR) := rfl

/-! ### 4. Benchmarks and Source Verification Objectives -/

/-- Frequency-selective `Ideal` per-subcarrier LoS rate
$R_k^{\mathrm{ideal}} = \log_2\left(1 + \frac{P N}{\sigma_n^2} |\alpha_{\mathrm{Ru},k}|^2
|\beta_{\mathrm{Ru},k}|^2 |\alpha_{\mathrm{BR},k}|^2 |\beta_{\mathrm{BR},k}|^2 M^2\right)$. -/
@[expose] noncomputable def losIdealSubcarrierRate (M N : ℕ) (P σSq : ℝ)
    (αRu βRu αBR βBR : ℂ) : ℝ :=
  Real.logb 2
    (1 + (P * (N : ℝ) * ‖αRu‖ ^ 2 * ‖βRu‖ ^ 2 * ‖αBR‖ ^ 2 * ‖βBR‖ ^ 2 / σSq) *
      (M : ℝ) ^ 2)

theorem losIdealSubcarrierRate_def (M N : ℕ) (P σSq : ℝ)
    (αRu βRu αBR βBR : ℂ) :
    losIdealSubcarrierRate M N P σSq αRu βRu αBR βBR =
      Real.logb 2
        (1 + (P * (N : ℝ) * ‖αRu‖ ^ 2 * ‖βRu‖ ^ 2 * ‖αBR‖ ^ 2 * ‖βBR‖ ^ 2 / σSq) *
          (M : ℝ) ^ 2) :=
  rfl

/-- Frequency-selective `Ideal` LoS wideband sum rate
$R_{\mathrm{sum}}^{\mathrm{ideal}} = \frac{1}{K} \sum_{k=0}^{K-1} R_k^{\mathrm{ideal}}$. -/
@[expose] noncomputable def losIdealSumRate (K M N : ℕ) (P σSq : ℝ)
    (αRu βRu αBR βBR : Fin K → ℂ) : ℝ :=
  (1 / (K : ℝ)) *
    ∑ k : Fin K, losIdealSubcarrierRate M N P σSq (αRu k) (βRu k) (αBR k) (βBR k)

theorem losIdealSumRate_def (K M N : ℕ) (P σSq : ℝ)
    (αRu βRu αBR βBR : Fin K → ℂ) :
    losIdealSumRate K M N P σSq αRu βRu αBR βBR =
      (1 / (K : ℝ)) *
        ∑ k : Fin K, losIdealSubcarrierRate M N P σSq (αRu k) (βRu k) (αBR k) (βBR k) :=
  rfl

/-- Subcarrier-indexed LoS RIS phase design aligned to subcarrier `k₀ : Fin K`
(`Side-index` for `k₀ = 0` or `k₀ = K - 1`, and `Random-index` for general `k₀`). -/
@[expose] noncomputable def sideIndexPhase (c fc fs θBR ϑRu : ℝ) (K M : ℕ) (k₀ : Fin K) :
    Fin M → ℝ :=
  losOptPhase
    (spatialAnglePhysical c fc (subcarrierFreq fc fs K k₀) θBR)
    (spatialAnglePhysical c fc (subcarrierFreq fc fs K k₀) ϑRu)

theorem sideIndexPhase_def (c fc fs θBR ϑRu : ℝ) (K M : ℕ) (k₀ : Fin K) :
    sideIndexPhase c fc fs θBR ϑRu K M k₀ =
      losOptPhase
        (spatialAnglePhysical c fc (subcarrierFreq fc fs K k₀) θBR)
        (spatialAnglePhysical c fc (subcarrierFreq fc fs K k₀) ϑRu) :=
  rfl

/-- Single-subcarrier RIS–user channel covariance matrix
$\mathbf{R}_k =
  \mathbf{h}_{\mathrm{Ru},k}^* \mathbf{h}_{\mathrm{Ru},k} \in \mathbb{C}^{M \times M}$. -/
abbrev subcarrierCovMatrix {M : ℕ} (hRu : Matrix (Fin 1) (Fin M) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  hRuᴴ * hRu

theorem subcarrierCovMatrix_def {M : ℕ} (hRu : Matrix (Fin 1) (Fin M) ℂ) :
    subcarrierCovMatrix hRu = hRuᴴ * hRu := rfl

/-- Frequency-selective `Ideal` per-subcarrier NLoS rate
$\log_2(1 + \frac{P N |\alpha_{\mathrm{BR}}|^2}{\sigma_n^2} \|\mathbf{h}_{\mathrm{Ru},k}\|_1^2)$. -/
@[expose] noncomputable def nlosIdealSubcarrierRate (N : ℕ) (P σSq : ℝ)
    (αBR : ℂ) {M : ℕ} (hRu : Matrix (Fin 1) (Fin M) ℂ) : ℝ :=
  Real.logb 2
    (1 + (P * (N : ℝ) * ‖αBR‖ ^ 2 / σSq) * (∑ m : Fin M, ‖hRu 0 m‖) ^ 2)

theorem nlosIdealSubcarrierRate_def (N : ℕ) (P σSq : ℝ)
    (αBR : ℂ) {M : ℕ} (hRu : Matrix (Fin 1) (Fin M) ℂ) :
    nlosIdealSubcarrierRate N P σSq αBR hRu =
      Real.logb 2
        (1 + (P * (N : ℝ) * ‖αBR‖ ^ 2 / σSq) * (∑ m : Fin M, ‖hRu 0 m‖) ^ 2) :=
  rfl

/-- Frequency-selective `Ideal` NLoS wideband sum rate. -/
@[expose] noncomputable def nlosIdealSumRate (K M N : ℕ) (P σSq : ℝ)
    (αBR : ℂ) (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, nlosIdealSubcarrierRate N P σSq αBR (hRu k)

theorem nlosIdealSumRate_def (K M N : ℕ) (P σSq : ℝ)
    (αBR : ℂ) (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ) :
    nlosIdealSumRate K M N P σSq αBR hRu =
      (1 / (K : ℝ)) * ∑ k : Fin K, nlosIdealSubcarrierRate N P σSq αBR (hRu k) :=
  rfl

/-- Unreduced coordinatewise phase-error objective from Lemma 1, Equation `\eqref{3.10}`:
$|2\pi m (-\phi_{\mathrm{BR},k} + \varphi_{\mathrm{Ru},k}) - \phi_m|$. -/
@[expose] noncomputable def lemma1PhaseError (M : ℕ) (φBR φRu : ℝ) (φ : Fin M →
  ℝ) (m : Fin M) : ℝ :=
  |losOptPhase φBR φRu m - φ m|

theorem lemma1PhaseError_def (M : ℕ) (φBR φRu : ℝ) (φ : Fin M → ℝ) (m : Fin M) :
    lemma1PhaseError M φBR φRu φ m = |losOptPhase φBR φRu m - φ m| := rfl

/-- 1-bit discrete RIS phase alphabet $\{0, \pi\}^M \subseteq \mathbb{R}^M$. -/
@[expose] def discreteOneBitPhaseSet (M : ℕ) : Set (Fin M → ℝ) :=
  {φ | ∀ m : Fin M, φ m = 0 ∨ φ m = Real.pi}

theorem discreteOneBitPhaseSet_def (M : ℕ) :
    discreteOneBitPhaseSet M = {φ | ∀ m : Fin M, φ m = 0 ∨ φ m = Real.pi} := rfl

end Papers.arxiv_2103_11105
