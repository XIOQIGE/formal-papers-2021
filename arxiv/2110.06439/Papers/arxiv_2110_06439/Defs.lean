module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Feng Zhu, Cunhua Pan, Hong
   Ren, Kezhi Wang, "Statistical CSI-Based Transmission Design for Reconfigurable Intelligent
   Surface-aided Massive MIMO Systems with Hardware Impairments", arXiv:2110.06439 (v1),
   https://arxiv.org/abs/2110.06439. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import PaperLib.InformationTheory.GaussianChannel
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# System Model & Rate Definitions for RIS-Aided Massive MIMO with HWI

Formalizes Section II (`HWI.tex:94-181`) and the signal/rate definitions of Section III
(`HWI.tex:184-247`) of Dai et al., `arXiv:2110.06439v1`, plus the Algorithm 1 population parameter
record `GAParams`:
- Deterministic and phase-noise-impaired RIS phase-shift matrices (compiled eqs. (1)–(2)).
- Rician RIS-BS and user-RIS channels, uniform square planar array (USPA) steering vectors, and
  Rayleigh direct channels (compiled eqs. (3)–(8)).
- Concrete joint probability space combining i.i.d. uniform phase noise, circularly symmetric
  complex Gaussian channel/signal/transmit-distortion/AWGN components, and the conditional
  receive-distortion Markov kernel (line 171).
- Received signal (compiled eq. (9) ``), MRC four-term decomposition (compiled eq. (10)
  ``), and the uplink ergodic achievable rate approximation (compiled eq. (11)
  ``).
-/

open scoped ENNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2110_06439

public section

/-- System parameters for the uplink RIS-aided multi-user massive MIMO model
(`HWI.tex`, Section II, lines 102-180). -/
structure SystemParams where
  /-- Number of base station (BS) antennas `M`. -/
  M : ℕ
  /-- Number of RIS reflecting elements `N`. -/
  N : ℕ
  /-- Number of single-antenna users `K`. -/
  K : ℕ
  /-- Carrier wavelength `λ`. -/
  wavelength : ℝ
  /-- Antenna/element spacing `d`. -/
  spacing : ℝ
  /-- Large-scale fading coefficient `ν` for the RIS-BS link. -/
  ν : ℝ
  /-- Rician factor `ρ` for the RIS-BS link. -/
  ρ : ℝ
  /-- Large-scale fading coefficients `μ_k` for the user-RIS links. -/
  μ : Fin K → ℝ
  /-- Rician factors `ε_k` for the user-RIS links. -/
  ε : Fin K → ℝ
  /-- Large-scale fading coefficients `ξ_k` for the direct user-BS links. -/
  ξ : Fin K → ℝ
  /-- Azimuth angle `ψ^a_{rb}` at the BS for the RIS-BS LoS component. -/
  ψ_rb_a : ℝ
  /-- Elevation angle `ψ^e_{rb}` at the BS for the RIS-BS LoS component. -/
  ψ_rb_e : ℝ
  /-- Azimuth angle `φ^a_{rb}` at the RIS for the RIS-BS LoS component. -/
  φ_rb_a : ℝ
  /-- Elevation angle `φ^e_{rb}` at the RIS for the RIS-BS LoS component. -/
  φ_rb_e : ℝ
  /-- Azimuth angles `ψ^a_{kr}` at the RIS for user `k` LoS components. -/
  ψ_kr_a : Fin K → ℝ
  /-- Elevation angles `ψ^e_{kr}` at the RIS for user `k` LoS components. -/
  ψ_kr_e : Fin K → ℝ
  /-- Transmit powers `p_k` of the `K` users. -/
  p : Fin K → ℝ
  /-- RIS phase-noise severity coefficient `k_r ≥ 0`. -/
  k_r : ℝ
  /-- Transmitter hardware-impairment severity coefficient `k_u ≥ 0`. -/
  k_u : ℝ
  /-- Receiver hardware-impairment severity coefficient `k_b ≥ 0`. -/
  k_b : ℝ
  /-- Additive white Gaussian noise variance `σ^2`. -/
  σSq : ℝ

/-- Standing physical parameter nonnegativity and range assumptions (`HWI.tex`, Section II). -/
structure SystemParams.Valid (sys : SystemParams) : Prop where
  wavelength_pos : 0 < sys.wavelength
  spacing_nonneg : 0 ≤ sys.spacing
  ν_nonneg : 0 ≤ sys.ν
  ρ_nonneg : 0 ≤ sys.ρ
  μ_nonneg : ∀ k, 0 ≤ sys.μ k
  ε_nonneg : ∀ k, 0 ≤ sys.ε k
  ξ_nonneg : ∀ k, 0 ≤ sys.ξ k
  p_nonneg : ∀ k, 0 ≤ sys.p k
  k_r_nonneg : 0 ≤ sys.k_r
  k_u_nonneg : 0 ≤ sys.k_u
  k_b_nonneg : 0 ≤ sys.k_b
  σSq_nonneg : 0 ≤ sys.σSq

/-- Algorithm 1 GA hyperparameters (`S = S_e + S_m + S_p`, with `S_e ≥ 1`; `HWI.tex:320`). -/
structure GAParams where
  /-- Number of elite individuals preserved per generation (`S_e ≥ 1`). -/
  S_e : ℕ
  /-- Number of mutated individuals (`S_m`). -/
  S_m : ℕ
  /-- Number of crossover individuals (`S_p`). -/
  S_p : ℕ
  /-- Number of BS antennas `M`. -/
  M : ℕ
  /-- Number of RIS reflecting elements `N`. -/
  N : ℕ
  /-- Positive elite count invariant `0 < S_e`. -/
  hSe : 0 < S_e

/-- Total GA population size `S = S_e + S_m + S_p` (`HWI.tex:320`). -/
@[expose] def GAParams.popSize (g : GAParams) : ℕ := g.S_e + g.S_m + g.S_p

/-- Definitional unfolding of `GAParams.popSize`. -/
theorem GAParams.popSize_def (g : GAParams) : g.popSize = g.S_e + g.S_m + g.S_p := by
  unfold GAParams.popSize; rfl

/-- Predecessor `S - 1` of the GA population size `S = S_e + S_m + S_p`. -/
@[expose] def GAParams.popPred (g : GAParams) : ℕ := g.S_e - 1 + g.S_m + g.S_p

/-- Definitional unfolding of `GAParams.popPred`. -/
theorem GAParams.popPred_def (g : GAParams) : g.popPred = g.S_e - 1 + g.S_m + g.S_p := by
  unfold GAParams.popPred; rfl

/-- Exact population-size identity `g.popPred + 1 = g.popSize = S_e + S_m + S_p`. -/
theorem GAParams.popPred_succ (g : GAParams) : g.popPred + 1 = g.popSize := by
  rw [GAParams.popPred_def, GAParams.popSize_def]; have := g.hSe; omega

/-- Uniform square planar array (USPA) steering vector `a_Z(v^a, v^e)` (`HWI.tex`, compiled eq.
(7)). For a square array `Z = s^2`, `i ↦ (i / s, i % s)` enumerates `{0, …, s - 1}^2`. -/
noncomputable def uspaSteeringVector (d lam : ℝ) (Z : ℕ) (v_a v_e : ℝ) (i : Fin Z) : ℂ :=
  let s := Nat.sqrt Z
  let row : ℝ := (i.1 / s : ℕ)
  let col : ℝ := (i.1 % s : ℕ)
  Complex.exp ((2 * Real.pi * d / lam *
    (row * Real.sin v_a * Real.sin v_e + col * Real.cos v_e)) * Complex.I)

theorem uspaSteeringVector_apply (d lam : ℝ) (Z : ℕ) (v_a v_e : ℝ) (i : Fin Z) :
    uspaSteeringVector d lam Z v_a v_e i =
      Complex.exp ((2 * Real.pi * d / lam *
        (((i.1 / Nat.sqrt Z : ℕ) : ℝ) * Real.sin v_a * Real.sin v_e +
          ((i.1 % Nat.sqrt Z : ℕ) : ℝ) * Real.cos v_e)) * Complex.I) := by
  unfold uspaSteeringVector; rfl

/-- Deterministic RIS phase-shift matrix `Θ = diag(e^{j θ_1}, …, e^{j θ_N})`
(`HWI.tex`, compiled eq. (1)). -/
noncomputable def risPhaseMatrix {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp ((θ n : ℂ) * Complex.I)

theorem risPhaseMatrix_def {N : ℕ} (θ : Fin N → ℝ) :
    risPhaseMatrix θ = Matrix.diagonal fun n ↦ Complex.exp ((θ n : ℂ) * Complex.I) := by
  unfold risPhaseMatrix; rfl

@[simp]
theorem risPhaseMatrix_apply {N : ℕ} (θ : Fin N → ℝ) (n n' : Fin N) :
    risPhaseMatrix θ n n' = if n = n' then Complex.exp ((θ n : ℂ) * Complex.I) else 0 := by
  simp [risPhaseMatrix, Matrix.diagonal_apply]

/-- Noisy RIS phase-shift matrix `Θ̃ = diag(e^{j(θ_1 + θ̂_1)}, …, e^{j(θ_N + θ̂_N)})`
(`HWI.tex`, compiled eq. (2)). -/
noncomputable def noisyRisPhaseMatrix {N : ℕ} (θ θ_hat : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I)

theorem noisyRisPhaseMatrix_def {N : ℕ} (θ θ_hat : Fin N → ℝ) :
    noisyRisPhaseMatrix θ θ_hat =
      Matrix.diagonal fun n ↦ Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) := by
  unfold noisyRisPhaseMatrix; rfl

@[simp]
theorem noisyRisPhaseMatrix_apply {N : ℕ} (θ θ_hat : Fin N → ℝ) (n n' : Fin N) :
    noisyRisPhaseMatrix θ θ_hat n n' =
      if n = n' then Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) else 0 := by
  simp [noisyRisPhaseMatrix, Matrix.diagonal_apply]

/-- BS-side steering vector `a_M(ψ^a_{rb}, ψ^e_{rb})`. -/
noncomputable def bsSteeringVec (sys : SystemParams) : Fin sys.M → ℂ :=
  uspaSteeringVector sys.spacing sys.wavelength sys.M sys.ψ_rb_a sys.ψ_rb_e

theorem bsSteeringVec_def (sys : SystemParams) :
    bsSteeringVec sys =
      uspaSteeringVector sys.spacing sys.wavelength sys.M sys.ψ_rb_a sys.ψ_rb_e := by
  unfold bsSteeringVec; rfl

/-- RIS-side steering vector `a_N(φ^a_{rb}, φ^e_{rb})` toward the BS. -/
noncomputable def risBsSteeringVec (sys : SystemParams) : Fin sys.N → ℂ :=
  uspaSteeringVector sys.spacing sys.wavelength sys.N sys.φ_rb_a sys.φ_rb_e

theorem risBsSteeringVec_def (sys : SystemParams) :
    risBsSteeringVec sys =
      uspaSteeringVector sys.spacing sys.wavelength sys.N sys.φ_rb_a sys.φ_rb_e := by
  unfold risBsSteeringVec; rfl

/-- User-`k` LoS steering vector `h̄_k = a_N(ψ^a_{kr}, ψ^e_{kr})` (`HWI.tex`, compiled eq. (6)). -/
noncomputable def userRisSteeringVec (sys : SystemParams) (k : Fin sys.K) : Fin sys.N → ℂ :=
  uspaSteeringVector sys.spacing sys.wavelength sys.N (sys.ψ_kr_a k) (sys.ψ_kr_e k)

theorem userRisSteeringVec_def (sys : SystemParams) (k : Fin sys.K) :
    userRisSteeringVec sys k =
      uspaSteeringVector sys.spacing sys.wavelength sys.N (sys.ψ_kr_a k) (sys.ψ_kr_e k) := by
  unfold userRisSteeringVec; rfl

/-- Deterministic LoS RIS-BS channel `H̄_{rb} = a_M(ψ^a_{rb}, ψ^e_{rb}) a_N^H(φ^a_{rb}, φ^e_{rb})`
(`HWI.tex`, compiled eq. (5) & compiled eq. (24) `` line 431). -/
noncomputable def losRisBsChannel (sys : SystemParams) : Matrix (Fin sys.M) (Fin sys.N) ℂ :=
  Matrix.of fun m n ↦ bsSteeringVec sys m * star (risBsSteeringVec sys n)

@[simp]
theorem losRisBsChannel_apply (sys : SystemParams) (m : Fin sys.M) (n : Fin sys.N) :
    losRisBsChannel sys m n = bsSteeringVec sys m * star (risBsSteeringVec sys n) := by
  simp [losRisBsChannel]

/-- Auxiliary channel path-loss factor `a_k = ν μ_k / ((ρ + 1)(ε_k + 1))`
(`HWI.tex`, line 214). -/
noncomputable def channelScale (sys : SystemParams) (k : Fin sys.K) : ℝ :=
  sys.ν * sys.μ k / ((sys.ρ + 1) * (sys.ε k + 1))

theorem channelScale_def (sys : SystemParams) (k : Fin sys.K) :
    channelScale sys k = sys.ν * sys.μ k / ((sys.ρ + 1) * (sys.ε k + 1)) := by
  unfold channelScale; rfl

/-- Deterministic LoS RIS phase projection `f_k(X) = a_N^H(φ^a_{rb}, φ^e_{rb}) X h̄_k`
(`HWI.tex`, line 214). -/
noncomputable def risAngleProj (sys : SystemParams) (k : Fin sys.K)
    (X : Matrix (Fin sys.N) (Fin sys.N) ℂ) : ℂ :=
  ∑ n : Fin sys.N, ∑ n' : Fin sys.N,
    star (risBsSteeringVec sys n) * X n n' * userRisSteeringVec sys k n'

theorem risAngleProj_def (sys : SystemParams) (k : Fin sys.K)
    (X : Matrix (Fin sys.N) (Fin sys.N) ℂ) :
    risAngleProj sys k X = ∑ n : Fin sys.N, ∑ n' : Fin sys.N,
      star (risBsSteeringVec sys n) * X n n' * userRisSteeringVec sys k n' := by
  unfold risAngleProj; rfl

/-- Phase-noise quadratic coefficient `c_k = sinc^2(k_r π) |f_k(Θ)|^2 + (1 - sinc^2(k_r π)) N`
(`HWI.tex`, line 247). -/
noncomputable def phaseNoiseCoeff (sys : SystemParams) (k : Fin sys.K) (θ : Fin sys.N → ℝ) : ℝ :=
  Real.sinc (sys.k_r * Real.pi) ^ 2 * ‖risAngleProj sys k (risPhaseMatrix θ)‖ ^ 2 +
    (1 - Real.sinc (sys.k_r * Real.pi) ^ 2) * (sys.N : ℝ)

theorem phaseNoiseCoeff_def (sys : SystemParams) (k : Fin sys.K) (θ : Fin sys.N → ℝ) :
    phaseNoiseCoeff sys k θ =
      Real.sinc (sys.k_r * Real.pi) ^ 2 * ‖risAngleProj sys k (risPhaseMatrix θ)‖ ^ 2 +
        (1 - Real.sinc (sys.k_r * Real.pi) ^ 2) * (sys.N : ℝ) := by
  unfold phaseNoiseCoeff; rfl

/-- Centered uniform probability measure `U[-r, r]` on `ℝ` (degenerate Dirac at `0` if `r ≤ 0`). -/
noncomputable def uniformCentered (r : ℝ) : Measure ℝ :=
  if 0 < r then TauCeti.Probability.uniformMeasure (-r) r else Measure.dirac 0

theorem uniformCentered_def (r : ℝ) :
    uniformCentered r =
      if 0 < r then TauCeti.Probability.uniformMeasure (-r) r else Measure.dirac 0 := by
  unfold uniformCentered; rfl

/-- Centered uniform measure `uniformCentered r` is a probability measure for all `r : ℝ`. -/
instance isProbabilityMeasure_uniformCentered (r : ℝ) :
    IsProbabilityMeasure (uniformCentered r) := by
  rw [uniformCentered_def]
  split_ifs with hr
  · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  · infer_instance

/-- Base random variables before conditional receive distortion:
`(θ̂, H̃_{rb}, h̃, d̃, x, z_t, n)`. -/
abbrev BaseSample (sys : SystemParams) : Type :=
  (Fin sys.N → ℝ) ×
  (Fin sys.M → Fin sys.N → ℂ) ×
  (Fin sys.K → Fin sys.N → ℂ) ×
  (Fin sys.K → Fin sys.M → ℂ) ×
  (Fin sys.K → ℂ) ×
  (Fin sys.K → ℂ) ×
  (Fin sys.M → ℂ)

/-- Full sample space `BaseSample sys × (Fin sys.M → ℂ)` including receive distortion `z_r`. -/
abbrev SampleSpace (sys : SystemParams) : Type :=
  BaseSample sys × (Fin sys.M → ℂ)

/-- RIS-BS channel matrix `H_{rb}` (`HWI.tex`, compiled eq. (3)). -/
noncomputable def risBsChannel (sys : SystemParams) (ω₀ : BaseSample sys) :
    Matrix (Fin sys.M) (Fin sys.N) ℂ :=
  Matrix.of fun m n ↦
    (Real.sqrt sys.ν : ℂ) *
      ((Real.sqrt (sys.ρ / (sys.ρ + 1)) : ℂ) * losRisBsChannel sys m n +
        (Real.sqrt (1 / (sys.ρ + 1)) : ℂ) * ω₀.2.1 m n)

@[simp]
theorem risBsChannel_apply (sys : SystemParams) (ω₀ : BaseSample sys)
    (m : Fin sys.M) (n : Fin sys.N) :
    risBsChannel sys ω₀ m n =
      (Real.sqrt sys.ν : ℂ) *
        ((Real.sqrt (sys.ρ / (sys.ρ + 1)) : ℂ) * losRisBsChannel sys m n +
          (Real.sqrt (1 / (sys.ρ + 1)) : ℂ) * ω₀.2.1 m n) := by
  simp [risBsChannel]

/-- User-`k` to RIS channel vector `h_k` (`HWI.tex`, compiled eq. (4)). -/
noncomputable def userRisChannel (sys : SystemParams) (ω₀ : BaseSample sys) (k : Fin sys.K) :
    Fin sys.N → ℂ :=
  fun n ↦
    (Real.sqrt (sys.μ k) : ℂ) *
      ((Real.sqrt (sys.ε k / (sys.ε k + 1)) : ℂ) * userRisSteeringVec sys k n +
        (Real.sqrt (1 / (sys.ε k + 1)) : ℂ) * ω₀.2.2.1 k n)

@[simp]
theorem userRisChannel_apply (sys : SystemParams) (ω₀ : BaseSample sys)
    (k : Fin sys.K) (n : Fin sys.N) :
    userRisChannel sys ω₀ k n =
      (Real.sqrt (sys.μ k) : ℂ) *
        ((Real.sqrt (sys.ε k / (sys.ε k + 1)) : ℂ) * userRisSteeringVec sys k n +
          (Real.sqrt (1 / (sys.ε k + 1)) : ℂ) * ω₀.2.2.1 k n) := by
  unfold userRisChannel; rfl

/-- Direct link channel vector `d_k = √ξ_k d̃_k` (`HWI.tex`, compiled eq. (8), line 164). -/
noncomputable def directChannel (sys : SystemParams) (ω₀ : BaseSample sys) (k : Fin sys.K) :
    Fin sys.M → ℂ :=
  fun m ↦ (Real.sqrt (sys.ξ k) : ℂ) * ω₀.2.2.2.1 k m

@[simp]
theorem directChannel_apply (sys : SystemParams) (ω₀ : BaseSample sys)
    (k : Fin sys.K) (m : Fin sys.M) :
    directChannel sys ω₀ k m = (Real.sqrt (sys.ξ k) : ℂ) * ω₀.2.2.2.1 k m := by
  unfold directChannel; rfl

/-- Combined channel vector `g_k = d_k + H_{rb} Θ̃ h_k` for user `k`
(`HWI.tex`, line 168). -/
noncomputable def combinedChannelVec (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) (k : Fin sys.K) : Fin sys.M → ℂ :=
  fun m ↦
    directChannel sys ω₀ k m +
      ∑ n : Fin sys.N, risBsChannel sys ω₀ m n *
        Complex.exp (((θ n + ω₀.1 n : ℝ) : ℂ) * Complex.I) * userRisChannel sys ω₀ k n

@[simp]
theorem combinedChannelVec_apply (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) (k : Fin sys.K) (m : Fin sys.M) :
    combinedChannelVec sys θ ω₀ k m =
      directChannel sys ω₀ k m +
        ∑ n : Fin sys.N, risBsChannel sys ω₀ m n *
          Complex.exp (((θ n + ω₀.1 n : ℝ) : ℂ) * Complex.I) * userRisChannel sys ω₀ k n := by
  unfold combinedChannelVec; rfl

/-- Conditional variance of the `m`-th receive-distortion coordinate `z_{r,m}` given `ω₀`
(`HWI.tex`, line 171): `k_b ∑_{i=1}^K |g_{i_m}|^2 |√p_i x_i + z_{t,i}|^2`. -/
noncomputable def rxDistortionVar (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) (m : Fin sys.M) : ℝ :=
  sys.k_b * ∑ i : Fin sys.K,
    ‖combinedChannelVec sys θ ω₀ i m‖ ^ 2 *
      ‖(Real.sqrt (sys.p i) : ℂ) * ω₀.2.2.2.2.1 i + ω₀.2.2.2.2.2.1 i‖ ^ 2

theorem rxDistortionVar_def (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) (m : Fin sys.M) :
    rxDistortionVar sys θ ω₀ m =
      sys.k_b * ∑ i : Fin sys.K,
        ‖combinedChannelVec sys θ ω₀ i m‖ ^ 2 *
          ‖(Real.sqrt (sys.p i) : ℂ) * ω₀.2.2.2.2.1 i + ω₀.2.2.2.2.2.1 i‖ ^ 2 := by
  unfold rxDistortionVar; rfl

/-- Product probability measure on `BaseSample sys` (`HWI.tex`, Section II). -/
noncomputable def baseMeasure (sys : SystemParams) : Measure (BaseSample sys) :=
  (Measure.pi fun _ : Fin sys.N ↦ uniformCentered (sys.k_r * Real.pi)) |>.prod <|
  (Measure.pi fun _ : Fin sys.M ↦ Measure.pi fun _ : Fin sys.N ↦ complexGaussian1D 0 1) |>.prod <|
  (Measure.pi fun _ : Fin sys.K ↦ Measure.pi fun _ : Fin sys.N ↦ complexGaussian1D 0 1) |>.prod <|
  (Measure.pi fun _ : Fin sys.K ↦ Measure.pi fun _ : Fin sys.M ↦ complexGaussian1D 0 1) |>.prod <|
  (Measure.pi fun _ : Fin sys.K ↦ complexGaussian1D 0 1) |>.prod <|
  (Measure.pi fun k : Fin sys.K ↦ complexGaussian1D 0 (sys.k_u * sys.p k)) |>.prod <|
  (Measure.pi fun _ : Fin sys.M ↦ complexGaussian1D 0 sys.σSq)

theorem baseMeasure_def (sys : SystemParams) :
    baseMeasure sys =
      (Measure.pi fun _ : Fin sys.N ↦ uniformCentered (sys.k_r * Real.pi)).prod
        ((Measure.pi fun _ : Fin sys.M ↦
            Measure.pi fun _ : Fin sys.N ↦ complexGaussian1D 0 1).prod
          ((Measure.pi fun _ : Fin sys.K ↦
              Measure.pi fun _ : Fin sys.N ↦ complexGaussian1D 0 1).prod
            ((Measure.pi fun _ : Fin sys.K ↦
                Measure.pi fun _ : Fin sys.M ↦ complexGaussian1D 0 1).prod
              ((Measure.pi fun _ : Fin sys.K ↦ complexGaussian1D 0 1).prod
                ((Measure.pi fun k : Fin sys.K ↦ complexGaussian1D 0 (sys.k_u * sys.p k)).prod
                  (Measure.pi fun _ : Fin sys.M ↦ complexGaussian1D 0 sys.σSq)))))) := by
  unfold baseMeasure; rfl

/-- Product measure `baseMeasure sys` is a probability measure. -/
instance isProbabilityMeasure_baseMeasure (sys : SystemParams) :
    IsProbabilityMeasure (baseMeasure sys) := by
  rw [baseMeasure_def]
  infer_instance

/-- Conditional distribution of receive distortion `z_r` given `ω₀` (`HWI.tex`, line 171). -/
noncomputable def rxDistortionMeasure (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) : Measure (Fin sys.M → ℂ) :=
  Measure.pi fun m : Fin sys.M ↦ complexGaussian1D 0 (rxDistortionVar sys θ ω₀ m)

theorem rxDistortionMeasure_def (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) :
    rxDistortionMeasure sys θ ω₀ =
      Measure.pi fun m : Fin sys.M ↦ complexGaussian1D 0 (rxDistortionVar sys θ ω₀ m) := by
  unfold rxDistortionMeasure; rfl

/-- Conditional receive-distortion measure `rxDistortionMeasure sys θ ω₀` is a probability
measure. -/
instance isProbabilityMeasure_rxDistortionMeasure (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) : IsProbabilityMeasure (rxDistortionMeasure sys θ ω₀) := by
  rw [rxDistortionMeasure_def]
  infer_instance

/-- Received signal vector `y = ∑_{k=1}^K g_k (√p_k x_k + z_{t,k}) + z_r + n`
(`HWI.tex`, compiled eq. (9) ``). -/
noncomputable def receivedSignal (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω : SampleSpace sys) : Fin sys.M → ℂ :=
  fun m ↦
    (∑ k : Fin sys.K, combinedChannelVec sys θ ω.1 k m *
      ((Real.sqrt (sys.p k) : ℂ) * ω.1.2.2.2.2.1 k + ω.1.2.2.2.2.2.1 k)) +
      ω.2 m + ω.1.2.2.2.2.2.2 m

@[simp]
theorem receivedSignal_apply (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω : SampleSpace sys) (m : Fin sys.M) :
    receivedSignal sys θ ω m =
      (∑ k : Fin sys.K, combinedChannelVec sys θ ω.1 k m *
        ((Real.sqrt (sys.p k) : ℂ) * ω.1.2.2.2.2.1 k + ω.1.2.2.2.2.2.1 k)) +
        ω.2 m + ω.1.2.2.2.2.2.2 m := by
  unfold receivedSignal; rfl

/-- MRC combiner output `r_k = g_k^H y` (`HWI.tex`, compiled eq. (10) ``). -/
noncomputable def mrcOutput (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω : SampleSpace sys) (k : Fin sys.K) : ℂ :=
  ∑ m : Fin sys.M, star (combinedChannelVec sys θ ω.1 k m) * receivedSignal sys θ ω m

theorem mrcOutput_def (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω : SampleSpace sys) (k : Fin sys.K) :
    mrcOutput sys θ ω k =
      ∑ m : Fin sys.M, star (combinedChannelVec sys θ ω.1 k m) * receivedSignal sys θ ω m := by
  unfold mrcOutput; rfl

/-- Four-term decomposition of `r_k = Signal + Interference + HWI + Noise`
(`HWI.tex`, compiled eq. (10) ``). -/
theorem mrcOutput_eq_decomp (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω : SampleSpace sys) (k : Fin sys.K) :
    mrcOutput sys θ ω k =
      (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω.1 k m) *
        combinedChannelVec sys θ ω.1 k m) * (Real.sqrt (sys.p k) : ℂ) * ω.1.2.2.2.2.1 k +
      (∑ i ∈ Finset.univ.erase k,
        (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω.1 k m) *
          combinedChannelVec sys θ ω.1 i m) * (Real.sqrt (sys.p i) : ℂ) * ω.1.2.2.2.2.1 i) +
      ((∑ i : Fin sys.K,
        (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω.1 k m) *
          combinedChannelVec sys θ ω.1 i m) * ω.1.2.2.2.2.2.1 i) +
        (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω.1 k m) * ω.2 m)) +
      (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω.1 k m) * ω.1.2.2.2.2.2.2 m) := by
  simp only [mrcOutput, receivedSignal_apply]
  have h1 : ∀ m : Fin sys.M,
      star (combinedChannelVec sys θ ω.1 k m) *
        ((∑ i : Fin sys.K, combinedChannelVec sys θ ω.1 i m *
          ((Real.sqrt (sys.p i) : ℂ) * ω.1.2.2.2.2.1 i + ω.1.2.2.2.2.2.1 i)) +
          ω.2 m + ω.1.2.2.2.2.2.2 m) =
      (∑ i : Fin sys.K, star (combinedChannelVec sys θ ω.1 k m) *
        combinedChannelVec sys θ ω.1 i m * (Real.sqrt (sys.p i) : ℂ) * ω.1.2.2.2.2.1 i) +
      (∑ i : Fin sys.K, star (combinedChannelVec sys θ ω.1 k m) *
        combinedChannelVec sys θ ω.1 i m * ω.1.2.2.2.2.2.1 i) +
      star (combinedChannelVec sys θ ω.1 k m) * ω.2 m +
      star (combinedChannelVec sys θ ω.1 k m) * ω.1.2.2.2.2.2.2 m := by
    intro m
    simp only [mul_add, Finset.mul_sum]
    congr 2
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [h1, Finset.sum_add_distrib]
  have hsig :
      (∑ m : Fin sys.M, ∑ i : Fin sys.K,
        star (combinedChannelVec sys θ ω.1 k m) * combinedChannelVec sys θ ω.1 i m *
          (Real.sqrt (sys.p i) : ℂ) * ω.1.2.2.2.2.1 i) =
      (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω.1 k m) *
        combinedChannelVec sys θ ω.1 k m) * (Real.sqrt (sys.p k) : ℂ) * ω.1.2.2.2.2.1 k +
      (∑ i ∈ Finset.univ.erase k,
        (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω.1 k m) *
          combinedChannelVec sys θ ω.1 i m) * (Real.sqrt (sys.p i) : ℂ) * ω.1.2.2.2.2.1 i) := by
    rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Finset.sum_mul]
  have hhwi :
      (∑ m : Fin sys.M, ∑ i : Fin sys.K,
        star (combinedChannelVec sys θ ω.1 k m) * combinedChannelVec sys θ ω.1 i m *
          ω.1.2.2.2.2.2.1 i) =
      (∑ i : Fin sys.K,
        (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω.1 k m) *
          combinedChannelVec sys θ ω.1 i m) * ω.1.2.2.2.2.2.1 i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hsig, hhwi]
  ring

/-- `E^k_{signal}(Θ) = E{‖g_k‖^4}` (`HWI.tex`, line 214). -/
noncomputable def expSignal (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) : ℝ :=
  ∫ ω₀, (∑ m : Fin sys.M, ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2) ^ 2 ∂baseMeasure sys

theorem expSignal_def (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    expSignal sys θ k =
      ∫ ω₀, (∑ m : Fin sys.M, ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2) ^ 2 ∂baseMeasure sys := by
  unfold expSignal; rfl

/-- `E^{k,i}_{interf}(Θ) = E{|g_k^H g_i|^2}` (`HWI.tex`, line 214). -/
noncomputable def expInterf (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (k i : Fin sys.K) : ℝ :=
  ∫ ω₀, ‖∑ m : Fin sys.M,
    star (combinedChannelVec sys θ ω₀ k m) * combinedChannelVec sys θ ω₀ i m‖ ^ 2
    ∂baseMeasure sys

theorem expInterf_def (sys : SystemParams) (θ : Fin sys.N → ℝ) (k i : Fin sys.K) :
    expInterf sys θ k i =
      ∫ ω₀, ‖∑ m : Fin sys.M,
        star (combinedChannelVec sys θ ω₀ k m) * combinedChannelVec sys θ ω₀ i m‖ ^ 2
        ∂baseMeasure sys := by
  unfold expInterf; rfl

/-- `E^k_{noise}(Θ) = E{‖g_k‖^2}` (`HWI.tex`, line 214). -/
noncomputable def expNoise (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) : ℝ :=
  ∫ ω₀, ∑ m : Fin sys.M, ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2 ∂baseMeasure sys

theorem expNoise_def (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    expNoise sys θ k =
      ∫ ω₀, ∑ m : Fin sys.M, ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2 ∂baseMeasure sys := by
  unfold expNoise; rfl

/-- `E^k_{hwi}(Θ)` expected HWI interference power
(`HWI.tex`, compiled eq. (10) `` & compiled eq. (15) ``). -/
noncomputable def expHwi (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) : ℝ :=
  ∫ ω₀, ∫ zr,
    ‖(∑ i : Fin sys.K,
      (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω₀ k m) *
        combinedChannelVec sys θ ω₀ i m) * ω₀.2.2.2.2.2.1 i) +
      (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω₀ k m) * zr m)‖ ^ 2
    ∂rxDistortionMeasure sys θ ω₀ ∂baseMeasure sys

theorem expHwi_def (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    expHwi sys θ k =
      ∫ ω₀, ∫ zr,
        ‖(∑ i : Fin sys.K,
          (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω₀ k m) *
            combinedChannelVec sys θ ω₀ i m) * ω₀.2.2.2.2.2.1 i) +
          (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω₀ k m) * zr m)‖ ^ 2
        ∂rxDistortionMeasure sys θ ω₀ ∂baseMeasure sys := by
  unfold expHwi; rfl

/-- Uplink achievable ergodic rate approximation `R_k(Θ)`
(`HWI.tex`, compiled eq. (11) ``). -/
noncomputable def achievableRate (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) : ℝ :=
  Real.logb 2 (1 + sys.p k * expSignal sys θ k /
    ((∑ i ∈ Finset.univ.erase k, sys.p i * expInterf sys θ k i) +
      expHwi sys θ k + sys.σSq * expNoise sys θ k))

theorem achievableRate_def (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    achievableRate sys θ k =
      Real.logb 2 (1 + sys.p k * expSignal sys θ k /
        ((∑ i ∈ Finset.univ.erase k, sys.p i * expInterf sys θ k i) +
          expHwi sys θ k + sys.σSq * expNoise sys θ k)) := by
  unfold achievableRate; rfl

end

end Papers.arxiv_2110_06439
