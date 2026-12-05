module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Bagherinejad, S. Mohammad
   Razavizadeh, "Direction-Based Jamming Detection and Suppression in mmWave Massive MIMO
   Networks", arXiv:2104.01856 (v1), https://arxiv.org/abs/2104.01856, DOI:
   https://doi.org/10.1049/cmu2.12190. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic

/-!
# Definitions for Direction-Based Jamming Detection and Suppression in mmWave Massive MIMO

Formalizes the core signal-processing and angular-domain channel objects from Sections II–IV of
Bagherinejad and Razavizadeh (`arXiv:2104.01856v1`):

- Uniform linear array (ULA) steering vectors `steeringVector`, sampled directional sines
  `sampledSine`, sampled angles `sampledAngle`, and spatial basis matrix `steeringBasisMatrix`.
- Angular spans `angularSpan`, active resolvable path (RP) index sets `activeRPSet`, and virtual
  channel representation (VCR) channel vectors `vcrChannel` and `vcrChannelSum`.
- Pilot de-spreading `despreadPilot`, data combining `combinedDataSignal`, effective SINR
  `effectiveSINR`, and ergodic achievable rate `achievableRate`.
- Angular-domain signal projection `angularDomainSignal`, multi-subcarrier RP energy statistic
  `rpEnergyStat`, estimated active RP sets `estimatedActiveRPSet`, common RP counts
  `commonRPCount`, common active RP sets `commonActiveRPSet`, and jamming detection predicate
  `isJammerDetected`.
- Jamming suppression via RP exclusion `filteredActiveRPSet`, LMMSE gain estimation
  `lmmseGainMeanSquare` and `lmmseGainEstimate`, estimated channel `estimatedChannel`, and
  closed-form MRC effective SINR `mrcEffectiveSINRExact` / `mrcEffectiveSINRPaper`.

## Main declarations

- `Papers.arxiv_2104_01856.steeringVector`
- `Papers.arxiv_2104_01856.sampledAngle`
- `Papers.arxiv_2104_01856.steeringBasisMatrix`
- `Papers.arxiv_2104_01856.activeRPSet`
- `Papers.arxiv_2104_01856.vcrChannel`
- `Papers.arxiv_2104_01856.despreadPilot`
- `Papers.arxiv_2104_01856.effectiveSINR`
- `Papers.arxiv_2104_01856.angularDomainSignal`
- `Papers.arxiv_2104_01856.rpEnergyStat`
- `Papers.arxiv_2104_01856.commonActiveRPSet`
- `Papers.arxiv_2104_01856.lmmseGainEstimate`
- `Papers.arxiv_2104_01856.estimatedChannel`
- `Papers.arxiv_2104_01856.mrcEffectiveSINRExact`

## Source correspondence

- `main.tex` (`arXiv:2104.01856v1`), Sections II–IV.

## Formalization notes

None in definitions; intermediate proof discrepancies in Appendices A and B are documented in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2104_01856

open scoped InnerProductSpace Matrix

/-! ### Section II-A: Angular Domain Channel Modeling -/

/-- Half-wavelength ULA array steering vector `a(θ) ∈ ℂ^M` with element spacing `d = λ / 2`.
Entry `m ∈ Fin M` is `(1 / √M) * exp (-I * m * π * sin θ)`. -/
noncomputable def steeringVector (M : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun m : Fin M ↦
    ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (m.val : ℂ) * (Real.pi : ℂ) * (Real.sin θ : ℂ))

theorem steeringVector_def (M : ℕ) (θ : ℝ) :
    steeringVector M θ =
      WithLp.toLp 2 fun m : Fin M ↦
        ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (m.val : ℂ) * (Real.pi : ℂ) * (Real.sin θ : ℂ)) :=
  rfl

@[simp]
theorem steeringVector_apply (M : ℕ) (θ : ℝ) (m : Fin M) :
    steeringVector M θ m =
      ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (m.val : ℂ) * (Real.pi : ℂ) * (Real.sin θ : ℂ)) :=
  rfl

/-- Sampled directional sine `(1 / L) * (i - (M - 1) / 2)` for array length `L = M / 2`. -/
noncomputable def sampledSine (M : ℕ) (i : Fin M) : ℝ :=
  (2 / (M : ℝ)) * ((i.val : ℝ) - ((M : ℝ) - 1) / 2)

theorem sampledSine_def (M : ℕ) (i : Fin M) :
    sampledSine M i = (2 / (M : ℝ)) * ((i.val : ℝ) - ((M : ℝ) - 1) / 2) :=
  rfl

/-- Sampled direction of arrival `φ_i = arcsin (sampledSine M i)`. -/
noncomputable def sampledAngle (M : ℕ) (i : Fin M) : ℝ :=
  Real.arcsin (sampledSine M i)

theorem sampledAngle_def (M : ℕ) (i : Fin M) :
    sampledAngle M i = Real.arcsin (sampledSine M i) :=
  rfl

/-- Spatial Fourier basis matrix `U = [a(φ_1), …, a(φ_M)] ∈ ℂ^{M × M}`. -/
noncomputable def steeringBasisMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  fun m i ↦ steeringVector M (sampledAngle M i) m

theorem steeringBasisMatrix_def (M : ℕ) :
    steeringBasisMatrix M = fun m i ↦ steeringVector M (sampledAngle M i) m :=
  rfl

@[simp]
theorem steeringBasisMatrix_apply (M : ℕ) (m i : Fin M) :
    steeringBasisMatrix M m i = steeringVector M (sampledAngle M i) m :=
  rfl

/-- Closed angular span `[θ̄ - Δ / 2, θ̄ + Δ / 2]` of a terminal with average incident angle `θ̄`
and angular spread `Δ`. -/
noncomputable def angularSpan (θBar Δ : ℝ) : Set ℝ :=
  Set.Icc (θBar - Δ / 2) (θBar + Δ / 2)

theorem angularSpan_def (θBar Δ : ℝ) :
    angularSpan θBar Δ = Set.Icc (θBar - Δ / 2) (θBar + Δ / 2) :=
  rfl

@[simp]
theorem mem_angularSpan_iff {θBar Δ θ : ℝ} :
    θ ∈ angularSpan θBar Δ ↔ θBar - Δ / 2 ≤ θ ∧ θ ≤ θBar + Δ / 2 :=
  Iff.rfl

/-- Spatial signature (active resolvable path index set) `Ω = {i ∈ Fin M | φ_i ∈ I(θ̄, Δ)}`. -/
noncomputable def activeRPSet (M : ℕ) (θBar Δ : ℝ) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun i : Fin M ↦ sampledAngle M i ∈ angularSpan θBar Δ

theorem activeRPSet_def (M : ℕ) (θBar Δ : ℝ)
    [DecidablePred fun i ↦ sampledAngle M i ∈ angularSpan θBar Δ] :
    activeRPSet M θBar Δ =
      Finset.univ.filter fun i : Fin M ↦ sampledAngle M i ∈ angularSpan θBar Δ := by
  unfold activeRPSet
  congr!

@[simp]
theorem mem_activeRPSet_iff {M : ℕ} {θBar Δ : ℝ} {i : Fin M} :
    i ∈ activeRPSet M θBar Δ ↔ sampledAngle M i ∈ angularSpan θBar Δ := by
  simp [activeRPSet]

/-- Virtual channel representation (VCR) channel vector `h = √(M * β / C) * U * g̃`. -/
noncomputable def vcrChannel (M : ℕ) (β : ℝ) (C : ℕ) (gTilde : Fin M → ℂ) :
    EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 (((Real.sqrt ((M : ℝ) * β / (C : ℝ)) : ℝ) : ℂ) •
    Matrix.mulVec (steeringBasisMatrix M) gTilde)

theorem vcrChannel_def (M : ℕ) (β : ℝ) (C : ℕ) (gTilde : Fin M → ℂ) :
    vcrChannel M β C gTilde =
      WithLp.toLp 2 (((Real.sqrt ((M : ℝ) * β / (C : ℝ)) : ℝ) : ℂ) •
        Matrix.mulVec (steeringBasisMatrix M) gTilde) :=
  rfl

@[simp]
theorem vcrChannel_apply (M : ℕ) (β : ℝ) (C : ℕ) (gTilde : Fin M → ℂ) (m : Fin M) :
    vcrChannel M β C gTilde m =
      ((Real.sqrt ((M : ℝ) * β / (C : ℝ)) : ℝ) : ℂ) *
        Matrix.mulVec (steeringBasisMatrix M) gTilde m :=
  rfl

/-- Active-RP sum form of the VCR channel vector `√(M * β / C) * ∑ i ∈ Ω, g̃_i • a(φ_i)`. -/
noncomputable def vcrChannelSum (M : ℕ) (β : ℝ) (C : ℕ) (Ω : Finset (Fin M))
    (gTilde : Fin M → ℂ) : EuclideanSpace ℂ (Fin M) :=
  (((Real.sqrt ((M : ℝ) * β / (C : ℝ)) : ℝ) : ℂ)) •
    ∑ i ∈ Ω, gTilde i • steeringVector M (sampledAngle M i)

theorem vcrChannelSum_def (M : ℕ) (β : ℝ) (C : ℕ) (Ω : Finset (Fin M)) (gTilde : Fin M → ℂ) :
    vcrChannelSum M β C Ω gTilde =
      (((Real.sqrt ((M : ℝ) * β / (C : ℝ)) : ℝ) : ℂ)) •
        ∑ i ∈ Ω, gTilde i • steeringVector M (sampledAngle M i) :=
  rfl

@[simp]
theorem vcrChannelSum_apply (M : ℕ) (β : ℝ) (C : ℕ) (Ω : Finset (Fin M)) (gTilde : Fin M → ℂ)
    (m : Fin M) :
    vcrChannelSum M β C Ω gTilde m =
      ((Real.sqrt ((M : ℝ) * β / (C : ℝ)) : ℝ) : ℂ) *
        ∑ i ∈ Ω, gTilde i * steeringVector M (sampledAngle M i) m := by
  simp [vcrChannelSum, Finset.sum_apply]

/-! ### Section II-B: Pilot De-spreading, Data Combining, SINR and Achievable Rate -/

/-- De-spread received training signal `y_{t,k}^n = Y_t^n * s_k` for pilot `s_k`. -/
noncomputable def despreadPilot {M τ : ℕ} (Y_t : Matrix (Fin M) (Fin τ) ℂ) (s_k : Fin τ → ℂ) :
    EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 (Matrix.mulVec Y_t s_k)

theorem despreadPilot_def {M τ : ℕ} (Y_t : Matrix (Fin M) (Fin τ) ℂ) (s_k : Fin τ → ℂ) :
    despreadPilot Y_t s_k = WithLp.toLp 2 (Matrix.mulVec Y_t s_k) :=
  rfl

@[simp]
theorem despreadPilot_apply {M τ : ℕ} (Y_t : Matrix (Fin M) (Fin τ) ℂ) (s_k : Fin τ → ℂ)
    (m : Fin M) :
    despreadPilot Y_t s_k m = Matrix.mulVec Y_t s_k m :=
  rfl

/-- Correlation `γ_k^n = (s_w^n)^H s_k` between the jammer's training sequence and the `k`-th
pilot. -/
noncomputable def pilotJammerCorr {τ : ℕ} (s_w s_k : Fin τ → ℂ) : ℂ :=
  inner ℂ (WithLp.toLp 2 s_w) (WithLp.toLp 2 s_k)

theorem pilotJammerCorr_def {τ : ℕ} (s_w s_k : Fin τ → ℂ) :
    pilotJammerCorr s_w s_k = inner ℂ (WithLp.toLp 2 s_w) (WithLp.toLp 2 s_k) :=
  rfl

/-- Combined scalar data observation `y_{d,k}^n = (v_k^n)^H y_d^n`. -/
noncomputable def combinedDataSignal {M : ℕ} (v_k y_d : EuclideanSpace ℂ (Fin M)) : ℂ :=
  inner ℂ v_k y_d

theorem combinedDataSignal_def {M : ℕ} (v_k y_d : EuclideanSpace ℂ (Fin M)) :
    combinedDataSignal v_k y_d = inner ℂ v_k y_d :=
  rfl

/-- Effective use-and-then-forget SINR `ρ_k^n`. -/
noncomputable def effectiveSINR {K : ℕ} (k : Fin K) (p_d : Fin K → ℝ) (q_d : ℝ)
    (meanSig varSig : ℝ) (interfUsers : Fin K → ℝ) (interfJammer noisePow : ℝ) : ℝ :=
  (p_d k * meanSig) /
    (p_d k * varSig + ∑ l ∈ Finset.univ.erase k, p_d l * interfUsers l +
      q_d * interfJammer + noisePow)

theorem effectiveSINR_def {K : ℕ} (k : Fin K) (p_d : Fin K → ℝ) (q_d : ℝ)
    (meanSig varSig : ℝ) (interfUsers : Fin K → ℝ) (interfJammer noisePow : ℝ) :
    effectiveSINR k p_d q_d meanSig varSig interfUsers interfJammer noisePow =
      (p_d k * meanSig) /
        (p_d k * varSig + ∑ l ∈ Finset.univ.erase k, p_d l * interfUsers l +
          q_d * interfJammer + noisePow) :=
  rfl

/-- Use-and-then-forget achievable rate `(1 - τ / T) * E[log_2 (1 + ρ)]`. -/
noncomputable def achievableRate (τ T : ℕ) (expectedLogRate : ℝ) : ℝ :=
  (1 - (τ : ℝ) / (T : ℝ)) * expectedLogRate

theorem achievableRate_def (τ T : ℕ) (expectedLogRate : ℝ) :
    achievableRate τ T expectedLogRate = (1 - (τ : ℝ) / (T : ℝ)) * expectedLogRate :=
  rfl

/-! ### Section III: Angular-Domain Active RP Estimation and Jamming Detection -/

/-- Angular-domain projection `ỹ = U^H y`. -/
noncomputable def angularDomainSignal (M : ℕ) (y : EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 (Matrix.mulVec (steeringBasisMatrix M)ᴴ y.ofLp)

theorem angularDomainSignal_def (M : ℕ) (y : EuclideanSpace ℂ (Fin M)) :
    angularDomainSignal M y =
      WithLp.toLp 2 (Matrix.mulVec (steeringBasisMatrix M)ᴴ y.ofLp) :=
  rfl

@[simp]
theorem angularDomainSignal_apply (M : ℕ) (y : EuclideanSpace ℂ (Fin M)) (i : Fin M) :
    angularDomainSignal M y i = Matrix.mulVec (steeringBasisMatrix M)ᴴ y.ofLp i :=
  rfl

/-- Multi-subcarrier received energy `W_{i,k} = ∑_{n=1}^{N_d} |[ỹ_{t,k}^n]_i|^2` along the
`i`-th RP. -/
noncomputable def rpEnergyStat {M N_d : ℕ} (yTilde : Fin N_d → EuclideanSpace ℂ (Fin M))
    (i : Fin M) : ℝ :=
  ∑ n : Fin N_d, ‖yTilde n i‖ ^ 2

theorem rpEnergyStat_def {M N_d : ℕ} (yTilde : Fin N_d → EuclideanSpace ℂ (Fin M)) (i : Fin M) :
    rpEnergyStat yTilde i = ∑ n : Fin N_d, ‖yTilde n i‖ ^ 2 :=
  rfl

/-- Estimated active RP set `Ω̂_{k,w} = {i ∈ Fin M | W_{i,k} > ε_k}`. -/
noncomputable def estimatedActiveRPSet {M : ℕ} (W : Fin M → ℝ) (ε : ℝ) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun i : Fin M ↦ ε < W i

theorem estimatedActiveRPSet_def {M : ℕ} (W : Fin M → ℝ) (ε : ℝ)
    [DecidablePred fun i : Fin M ↦ ε < W i] :
    estimatedActiveRPSet W ε = Finset.univ.filter fun i : Fin M ↦ ε < W i := by
  unfold estimatedActiveRPSet
  congr!

@[simp]
theorem mem_estimatedActiveRPSet_iff {M : ℕ} {W : Fin M → ℝ} {ε : ℝ} {i : Fin M} :
    i ∈ estimatedActiveRPSet W ε ↔ ε < W i := by
  simp [estimatedActiveRPSet]

/-- Number `R(i)` of pilots for which the `i`-th RP is detected as active. -/
noncomputable def commonRPCount {M K : ℕ} (ΩHat : Fin K → Finset (Fin M)) (i : Fin M) : ℕ := by
  classical
  exact (Finset.univ.filter fun k : Fin K ↦ i ∈ ΩHat k).card

theorem commonRPCount_def {M K : ℕ} (ΩHat : Fin K → Finset (Fin M)) (i : Fin M)
    [DecidablePred fun k : Fin K ↦ i ∈ ΩHat k] :
    commonRPCount ΩHat i = (Finset.univ.filter fun k : Fin K ↦ i ∈ ΩHat k).card := by
  unfold commonRPCount
  congr!

/-- Set `Q_g = {i ∈ Fin M | R(i) ≥ g}` of RPs common to at least `g` pilots. -/
noncomputable def commonActiveRPSet {M K : ℕ} (ΩHat : Fin K → Finset (Fin M)) (g : ℕ) :
    Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun i : Fin M ↦ g ≤ commonRPCount ΩHat i

theorem commonActiveRPSet_def {M K : ℕ} (ΩHat : Fin K → Finset (Fin M)) (g : ℕ)
    [DecidablePred fun i : Fin M ↦ g ≤ commonRPCount ΩHat i] :
    commonActiveRPSet ΩHat g = Finset.univ.filter fun i : Fin M ↦ g ≤ commonRPCount ΩHat i := by
  unfold commonActiveRPSet
  congr!

@[simp]
theorem mem_commonActiveRPSet_iff {M K : ℕ} {ΩHat : Fin K → Finset (Fin M)} {g : ℕ} {i : Fin M} :
    i ∈ commonActiveRPSet ΩHat g ↔ g ≤ commonRPCount ΩHat i := by
  simp [commonActiveRPSet]

/-- Jamming detection decision predicate `Q_g ≠ ∅`. -/
def isJammerDetected {M K : ℕ} (ΩHat : Fin K → Finset (Fin M)) (g : ℕ) : Prop :=
  (commonActiveRPSet ΩHat g).Nonempty

theorem isJammerDetected_def {M K : ℕ} (ΩHat : Fin K → Finset (Fin M)) (g : ℕ) :
    isJammerDetected ΩHat g ↔ (commonActiveRPSet ΩHat g).Nonempty :=
  Iff.rfl

@[simp]
theorem isJammerDetected_iff {M K : ℕ} (ΩHat : Fin K → Finset (Fin M)) (g : ℕ) :
    isJammerDetected ΩHat g ↔ (commonActiveRPSet ΩHat g).Nonempty :=
  Iff.rfl

/-! ### Section IV: Jamming Suppression, LMMSE Channel Estimation and MRC SINR -/

/-- Filtered user RP set `Ω̂_k = Ω̂_{k,w} \ Q_g` excluding detected jammer RPs. -/
noncomputable def filteredActiveRPSet {M : ℕ} (ΩHat_kw Q_g : Finset (Fin M)) : Finset (Fin M) := by
  classical
  exact ΩHat_kw \ Q_g

theorem filteredActiveRPSet_def {M : ℕ} (ΩHat_kw Q_g : Finset (Fin M)) [DecidableEq (Fin M)] :
    filteredActiveRPSet ΩHat_kw Q_g = ΩHat_kw \ Q_g := by
  unfold filteredActiveRPSet
  congr!

@[simp]
theorem mem_filteredActiveRPSet_iff {M : ℕ} {ΩHat_kw Q_g : Finset (Fin M)} {i : Fin M} :
    i ∈ filteredActiveRPSet ΩHat_kw Q_g ↔ i ∈ ΩHat_kw ∧ i ∉ Q_g := by
  simp [filteredActiveRPSet]

/-- Mean-square of the LMMSE RP gain estimate
`ξ_k = (τ * p_{t,k} * μ_k) / (σ_z^2 + τ * p_{t,k} * μ_k)`. -/
noncomputable def lmmseGainMeanSquare (τ : ℕ) (p_tk μ_k σ_zSq : ℝ) : ℝ :=
  ((τ : ℝ) * p_tk * μ_k) / (σ_zSq + (τ : ℝ) * p_tk * μ_k)

theorem lmmseGainMeanSquare_def (τ : ℕ) (p_tk μ_k σ_zSq : ℝ) :
    lmmseGainMeanSquare τ p_tk μ_k σ_zSq =
      ((τ : ℝ) * p_tk * μ_k) / (σ_zSq + (τ : ℝ) * p_tk * μ_k) :=
  rfl

/-- Scalar LMMSE weight `√(τ * p_{t,k} * μ_k) / (σ_z^2 + τ * p_{t,k} * μ_k)`. -/
noncomputable def lmmseGainWeight (τ : ℕ) (p_tk μ_k σ_zSq : ℝ) : ℝ :=
  Real.sqrt ((τ : ℝ) * p_tk * μ_k) / (σ_zSq + (τ : ℝ) * p_tk * μ_k)

theorem lmmseGainWeight_def (τ : ℕ) (p_tk μ_k σ_zSq : ℝ) :
    lmmseGainWeight τ p_tk μ_k σ_zSq =
      Real.sqrt ((τ : ℝ) * p_tk * μ_k) / (σ_zSq + (τ : ℝ) * p_tk * μ_k) :=
  rfl

/-- LMMSE estimate `ĝ_{k,i}^n = lmmseGainWeight * a(φ_i)^H y_{t,k}^n`. -/
noncomputable def lmmseGainEstimate {M : ℕ} (τ : ℕ) (p_tk μ_k σ_zSq : ℝ)
    (y_tk : EuclideanSpace ℂ (Fin M)) (i : Fin M) : ℂ :=
  ((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
    inner ℂ (steeringVector M (sampledAngle M i)) y_tk

theorem lmmseGainEstimate_def {M : ℕ} (τ : ℕ) (p_tk μ_k σ_zSq : ℝ)
    (y_tk : EuclideanSpace ℂ (Fin M)) (i : Fin M) :
    lmmseGainEstimate τ p_tk μ_k σ_zSq y_tk i =
      ((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
        inner ℂ (steeringVector M (sampledAngle M i)) y_tk :=
  rfl

/-- Estimated channel vector `ĥ_k^n = √μ_k * ∑_{i ∈ Ω̂_k} ĝ_{k,i}^n * a(φ_i)`. -/
noncomputable def estimatedChannel {M : ℕ} (μ_k : ℝ) (ΩHat_k : Finset (Fin M))
    (gHat : Fin M → ℂ) : EuclideanSpace ℂ (Fin M) :=
  ((Real.sqrt μ_k : ℝ) : ℂ) • ∑ i ∈ ΩHat_k, gHat i • steeringVector M (sampledAngle M i)

theorem estimatedChannel_def {M : ℕ} (μ_k : ℝ) (ΩHat_k : Finset (Fin M)) (gHat : Fin M → ℂ) :
    estimatedChannel μ_k ΩHat_k gHat =
      ((Real.sqrt μ_k : ℝ) : ℂ) • ∑ i ∈ ΩHat_k, gHat i • steeringVector M (sampledAngle M i) :=
  rfl

@[simp]
theorem estimatedChannel_apply {M : ℕ} (μ_k : ℝ) (ΩHat_k : Finset (Fin M)) (gHat : Fin M → ℂ)
    (m : Fin M) :
    estimatedChannel μ_k ΩHat_k gHat m =
      ((Real.sqrt μ_k : ℝ) : ℂ) *
        ∑ i ∈ ΩHat_k, gHat i * steeringVector M (sampledAngle M i) m := by
  simp [estimatedChannel, Finset.sum_apply]

/-- Closed-form effective SINR under MRC combining (`\label{SINR_MRC}`, Eq. (33)). -/
noncomputable def mrcEffectiveSINRPaper {K : ℕ} (k : Fin K) (p_d μ ξ : Fin K → ℝ)
    (C_kw : ℕ) (C_kl : Fin K → ℕ) (σ_zSq : ℝ) : ℝ :=
  (p_d k * μ k * (C_kw : ℝ) ^ 2 * ξ k) /
    (p_d k * μ k * (C_kw : ℝ) * ξ k +
      ∑ l ∈ Finset.univ.erase k, p_d l * μ l * (C_kl l : ℝ) + (C_kw : ℝ) * σ_zSq)

theorem mrcEffectiveSINRPaper_def {K : ℕ} (k : Fin K) (p_d μ ξ : Fin K → ℝ)
    (C_kw : ℕ) (C_kl : Fin K → ℕ) (σ_zSq : ℝ) :
    mrcEffectiveSINRPaper k p_d μ ξ C_kw C_kl σ_zSq =
      (p_d k * μ k * (C_kw : ℝ) ^ 2 * ξ k) /
        (p_d k * μ k * (C_kw : ℝ) * ξ k +
          ∑ l ∈ Finset.univ.erase k, p_d l * μ l * (C_kl l : ℝ) + (C_kw : ℝ) * σ_zSq) :=
  rfl

/-- Exact closed-form effective SINR under MRC combining using the exact signal-gain variance
`μ_k^2 * C_{k/w} * ξ_k`. -/
noncomputable def mrcEffectiveSINRExact {K : ℕ} (k : Fin K) (p_d μ ξ : Fin K → ℝ)
    (C_kw : ℕ) (C_kl : Fin K → ℕ) (σ_zSq : ℝ) : ℝ :=
  (p_d k * μ k * (C_kw : ℝ) ^ 2 * ξ k) /
    (p_d k * μ k * (C_kw : ℝ) +
      ∑ l ∈ Finset.univ.erase k, p_d l * μ l * (C_kl l : ℝ) + (C_kw : ℝ) * σ_zSq)

theorem mrcEffectiveSINRExact_def {K : ℕ} (k : Fin K) (p_d μ ξ : Fin K → ℝ)
    (C_kw : ℕ) (C_kl : Fin K → ℕ) (σ_zSq : ℝ) :
    mrcEffectiveSINRExact k p_d μ ξ C_kw C_kl σ_zSq =
      (p_d k * μ k * (C_kw : ℝ) ^ 2 * ξ k) /
        (p_d k * μ k * (C_kw : ℝ) +
          ∑ l ∈ Finset.univ.erase k, p_d l * μ l * (C_kl l : ℝ) + (C_kw : ℝ) * σ_zSq) :=
  rfl

end Papers.arxiv_2104_01856
