module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard H. Yang, Ahmed Arafa, Tony Q. S.
   Quek, H. Vincent Poor, "Spatiotemporal Analysis for Age of Information in Random Access
   Networks under Last-Come First-Serve with Replacement Protocol", arXiv:2109.08825 (v1),
   https://arxiv.org/abs/2109.08825. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Core System Model and Age-of-Information Definitions for LCFS-R Random Access Networks

This module defines the canonical system-model quantities, discrete-time queueing dynamics,
and Age of Information (AoI) metrics for the Poisson bipolar random access network under the
Last-Come First-Serve with Replacement (LCFS-R) protocol studied in `arXiv:2109.08825v1`
(Yang, Arafa, Quek, Poor). All definitions are stated directly on canonical `Mathlib` types
without wrapper structs and carry explicit non-`@[expose]` abstraction-boundary APIs.

## Main declarations

* `Papers.arxiv_2109_08825.unitCircleDir`, `Papers.arxiv_2109_08825.bipolarReceiver`:
  Euclidean plane unit direction vector and displaced bipolar receiver location.
* `Papers.arxiv_2109_08825.pathLossExponentDelta`,
  `Papers.arxiv_2109_08825.networkSnr`, `Papers.arxiv_2109_08825.sinrValue`:
  spatial exponent $\delta = 2 / \alpha$, transmit SNR $\rho = P_{\mathrm{tx}} / \sigma^2$,
  and instantaneous receiver SINR.
* `Papers.arxiv_2109_08825.lcfsrPreTxBufferNonempty`,
  `Papers.arxiv_2109_08825.lcfsrStep`, `Papers.arxiv_2109_08825.lcfsrAge`,
  `Papers.arxiv_2109_08825.lcfsrDelivered`,
  `Papers.arxiv_2109_08825.timeAvgAoI`, `Papers.arxiv_2109_08825.peakAoI`:
  discrete-time LCFS-R queue evolution (Section II.B–C, Definition 1) and long-run average
  and peak AoI functionals.
* `Papers.arxiv_2109_08825.bufferNonEmptyMatrix`,
  `Papers.arxiv_2109_08825.bufferActiveProb`,
  `Papers.arxiv_2109_08825.condAvgAoIFormula`,
  `Papers.arxiv_2109_08825.condPeakAoIFormula`:
  the two-state buffer Markov transition matrix, its stationary active probability, and the
  conditional Geo/Geo/1/2 LCFS-R average and peak AoI formulas.

## Source correspondence

* `AoI_RAN_TWC_v3.tex`:
  - Section II.A (lines 225–233): `unitCircleDir`, `bipolarReceiver`, `networkSnr`.
  - Section II.B–C, Definition 1 (lines 234–294): `lcfsrPreTxBufferNonempty`, `lcfsrStep`,
    `lcfsrAge`, `lcfsrDelivered`, `timeAvgAoI`, `peakAoI`.
  - Section III.A.1 (lines 313–319): `sinrValue`.
  - Lemma 1 (lines 344–352): `condAvgAoIFormula`, `condPeakAoIFormula`.
  - Lemma 3 and Appendix C (lines 375–382, 925–946): `bufferNonEmptyMatrix`,
    `bufferActiveProb`.

## Formalization Notes

None for the definitions in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08825

open Filter MeasureTheory

/-! ### Physical-layer and spatial geometry definitions -/

/-- Unit direction vector `(\cos \varphi, \sin \varphi)` in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`. -/
def unitCircleDir (phi : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos phi, Real.sin phi]

/-- Defining equation for `unitCircleDir`. -/
theorem unitCircleDir_def (phi : ℝ) :
    unitCircleDir phi = WithLp.toLp 2 ![Real.cos phi, Real.sin phi] := (rfl)

/-- Evaluation of coordinates of `unitCircleDir`. -/
@[simp]
theorem unitCircleDir_apply (phi : ℝ) (i : Fin 2) :
    unitCircleDir phi i = if i = 0 then Real.cos phi else Real.sin phi := by
  rw [unitCircleDir_def]
  fin_cases i <;> simp

/-- Every `unitCircleDir phi` has unit Euclidean norm. -/
@[simp]
theorem norm_unitCircleDir (phi : ℝ) : ‖unitCircleDir phi‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Fin.isValue, unitCircleDir_apply, Fin.reduceEq, ↓reduceIte,
    Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Measurability of the angular direction map `phi ↦ unitCircleDir phi`. -/
@[fun_prop]
theorem measurable_unitCircleDir : Measurable unitCircleDir := by
  rw [show unitCircleDir = fun phi ↦ WithLp.toLp 2 ![Real.cos phi, Real.sin phi] by
    ext phi i; fin_cases i <;> simp]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp ?_
  refine measurable_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact Real.continuous_cos.measurable
  · exact Real.continuous_sin.measurable

/-- Bipolar receiver location `x + r (\cos \varphi, \sin \varphi)` paired with transmitter `x`
at link distance `r` and orientation `phi`. -/
def bipolarReceiver (x : EuclideanSpace ℝ (Fin 2)) (r phi : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x + r • unitCircleDir phi

/-- Defining equation for `bipolarReceiver`. -/
theorem bipolarReceiver_def (x : EuclideanSpace ℝ (Fin 2)) (r phi : ℝ) :
    bipolarReceiver x r phi = x + r • unitCircleDir phi := (rfl)

/-- Coordinate evaluation of `bipolarReceiver`. -/
@[simp]
theorem bipolarReceiver_apply (x : EuclideanSpace ℝ (Fin 2)) (r phi : ℝ) (i : Fin 2) :
    bipolarReceiver x r phi i =
      x i + r * (if i = 0 then Real.cos phi else Real.sin phi) := by
  simp [bipolarReceiver_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- Distance between a transmitter `x` and its paired receiver `bipolarReceiver x r phi` equals
`|r|` (and `r` when `0 ≤ r`). -/
theorem norm_bipolarReceiver_sub (x : EuclideanSpace ℝ (Fin 2)) (r phi : ℝ) :
    ‖bipolarReceiver x r phi - x‖ = |r| := by
  rw [bipolarReceiver_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    norm_unitCircleDir, mul_one]

/-- Distance between `x` and `bipolarReceiver x r phi` when `0 ≤ r`. -/
@[simp]
theorem norm_bipolarReceiver_sub_of_nonneg (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (phi : ℝ) : ‖bipolarReceiver x r phi - x‖ = r := by
  rw [norm_bipolarReceiver_sub, abs_of_nonneg hr]

/-- Measurability of `(x, phi) ↦ bipolarReceiver x r phi` for fixed `r`. -/
@[fun_prop]
theorem measurable_bipolarReceiver (r : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ bipolarReceiver p.1 r p.2 := by
  simp only [bipolarReceiver_def]
  exact measurable_fst.add ((measurable_unitCircleDir.comp measurable_snd).const_smul r)

/-- Spatial path-loss dimension exponent ratio $\delta = 2 / \alpha$. -/
def pathLossExponentDelta (alpha : ℝ) : ℝ :=
  2 / alpha

/-- Defining equation for `pathLossExponentDelta`. -/
theorem pathLossExponentDelta_def (alpha : ℝ) :
    pathLossExponentDelta alpha = 2 / alpha := (rfl)

/-- Applied formula for `pathLossExponentDelta`. -/
@[simp]
theorem pathLossExponentDelta_apply (alpha : ℝ) :
    pathLossExponentDelta alpha = 2 / alpha := (rfl)

/-- Transmit signal-to-noise ratio $\rho = P_{\mathrm{tx}} / \sigma^2$. -/
def networkSnr (ptx sigmaSq : ℝ) : ℝ :=
  ptx / sigmaSq

/-- Defining equation for `networkSnr`. -/
theorem networkSnr_def (ptx sigmaSq : ℝ) :
    networkSnr ptx sigmaSq = ptx / sigmaSq := (rfl)

/-- Applied formula for `networkSnr`. -/
@[simp]
theorem networkSnr_apply (ptx sigmaSq : ℝ) :
    networkSnr ptx sigmaSq = ptx / sigmaSq := (rfl)

/-- Instantaneous SINR at a typical receiver at distance `r` with unit-mean Rayleigh signal
gain `h0`, normalized aggregate interferer shot noise `interference`, transmit power `ptx`,
path-loss exponent `alpha`, and thermal noise variance `sigmaSq`. -/
def sinrValue (ptx h0 r alpha sigmaSq interference : ℝ) : ℝ :=
  (ptx * h0 * r ^ (-alpha)) / (ptx * interference + sigmaSq)

/-- Defining equation for `sinrValue`. -/
theorem sinrValue_def (ptx h0 r alpha sigmaSq interference : ℝ) :
    sinrValue ptx h0 r alpha sigmaSq interference =
      (ptx * h0 * r ^ (-alpha)) / (ptx * interference + sigmaSq) := (rfl)

/-- Applied formula for `sinrValue`. -/
@[simp]
theorem sinrValue_apply (ptx h0 r alpha sigmaSq interference : ℝ) :
    sinrValue ptx h0 r alpha sigmaSq interference =
      (ptx * h0 * r ^ (-alpha)) / (ptx * interference + sigmaSq) := (rfl)

/-- Decoding threshold equivalence: `θ < SINR` iff the signal fading power `h0` exceeds
`θ * r^α * (interference + 1 / ρ)` where `ρ = ptx / sigmaSq`. -/
theorem theta_lt_sinrValue_iff {ptx h0 r alpha sigmaSq interference theta : ℝ}
    (hptx : 0 < ptx) (hr : 0 < r) (hsigma : 0 < sigmaSq) (hI : 0 ≤ interference) :
    theta < sinrValue ptx h0 r alpha sigmaSq interference ↔
      theta * r ^ alpha * (interference + (networkSnr ptx sigmaSq)⁻¹) < h0 := by
  have hden : 0 < ptx * interference + sigmaSq := by positivity
  have hrpow : 0 < r ^ alpha := Real.rpow_pos_of_pos hr alpha
  rw [sinrValue_apply, lt_div_iff₀ hden, networkSnr_apply, inv_div, Real.rpow_neg hr.le]
  have hrpow_ne : r ^ alpha ≠ 0 := hrpow.ne'
  have hptx_ne : ptx ≠ 0 := hptx.ne'
  constructor <;> intro h
  · have h1 : theta * (ptx * interference + sigmaSq) * r ^ alpha <
        ptx * h0 * (r ^ alpha)⁻¹ * r ^ alpha :=
      mul_lt_mul_of_pos_right h hrpow
    rw [mul_assoc (ptx * h0), inv_mul_cancel₀ hrpow_ne, mul_one] at h1
    have h2 : (theta * (ptx * interference + sigmaSq) * r ^ alpha) / ptx < (ptx * h0) / ptx :=
      div_lt_div_of_pos_right h1 hptx
    have hlhs : (theta * (ptx * interference + sigmaSq) * r ^ alpha) / ptx =
        theta * r ^ alpha * (interference + sigmaSq / ptx) := by
      field_simp [hptx_ne]
    have hrhs : (ptx * h0) / ptx = h0 := by field_simp [hptx_ne]
    linarith
  · have h1 : theta * r ^ alpha * (interference + sigmaSq / ptx) * (ptx * (r ^ alpha)⁻¹) <
        h0 * (ptx * (r ^ alpha)⁻¹) :=
      mul_lt_mul_of_pos_right h (mul_pos hptx (inv_pos.mpr hrpow))
    have hlhs : theta * r ^ alpha * (interference + sigmaSq / ptx) * (ptx * (r ^ alpha)⁻¹) =
        theta * (ptx * interference + sigmaSq) := by
      field_simp [hptx_ne, hrpow_ne]
    have hrhs : h0 * (ptx * (r ^ alpha)⁻¹) = ptx * h0 * (r ^ alpha)⁻¹ := by ring
    linarith

/-! ### Discrete-time LCFS-R queueing dynamics and AoI functionals -/

/-- Post-arrival, pre-transmission buffer occupancy indicator: given post-transmission occupancy
`buf?` (`some a` means a buffered packet of age `a`, `none` means empty) and current-slot arrival
`arr`, returns `some 0` on arrival (`arr = true`) and preserves `buf?` otherwise. -/
def lcfsrPostArrivalBuffer (buf? : Option ℕ) (arr : Bool) : Option ℕ :=
  if arr then some 0 else buf?

/-- Defining equation for `lcfsrPostArrivalBuffer`. -/
theorem lcfsrPostArrivalBuffer_def (buf? : Option ℕ) (arr : Bool) :
    lcfsrPostArrivalBuffer buf? arr = if arr then some 0 else buf? := (rfl)

/-- Evaluation of `lcfsrPostArrivalBuffer`. -/
@[simp]
theorem lcfsrPostArrivalBuffer_apply (buf? : Option ℕ) (arr : Bool) :
    lcfsrPostArrivalBuffer buf? arr = if arr then some 0 else buf? := (rfl)

/-- Whether the transmitter buffer is non-empty at the transmission instant of the slot. -/
def lcfsrPreTxBufferNonempty (buf? : Option ℕ) (arr : Bool) : Bool :=
  (lcfsrPostArrivalBuffer buf? arr).isSome

/-- Defining equation for `lcfsrPreTxBufferNonempty`. -/
theorem lcfsrPreTxBufferNonempty_def (buf? : Option ℕ) (arr : Bool) :
    lcfsrPreTxBufferNonempty buf? arr = (lcfsrPostArrivalBuffer buf? arr).isSome := (rfl)

/-- Simplification for `lcfsrPreTxBufferNonempty`. -/
@[simp]
theorem lcfsrPreTxBufferNonempty_apply (buf? : Option ℕ) (arr : Bool) :
    lcfsrPreTxBufferNonempty buf? arr = (arr || buf?.isSome) := by
  rw [lcfsrPreTxBufferNonempty_def]
  cases arr <;> simp

/-- One-slot state transition `(Δ_t, buf?_t) ↦ (Δ_{t+1}, buf?_{t+1})` of a single Geo/Geo/1/2
LCFS-R link driven by arrival indicator `arr` and transmission-success indicator `tx`. -/
def lcfsrStep (state : ℕ × Option ℕ) (arr tx : Bool) : ℕ × Option ℕ :=
  match lcfsrPostArrivalBuffer state.2 arr with
  | none => (state.1 + 1, none)
  | some a => if tx then (a + 1, none) else (state.1 + 1, some (a + 1))

/-- Defining equation for `lcfsrStep`. -/
theorem lcfsrStep_def (state : ℕ × Option ℕ) (arr tx : Bool) :
    lcfsrStep state arr tx =
      match lcfsrPostArrivalBuffer state.2 arr with
      | none => (state.1 + 1, none)
      | some a => if tx then (a + 1, none) else (state.1 + 1, some (a + 1)) := (rfl)

/-- Next-slot buffer non-emptiness indicator right after transmission. -/
@[simp]
theorem lcfsrStep_snd_isSome (state : ℕ × Option ℕ) (arr tx : Bool) :
    (lcfsrStep state arr tx).2.isSome = ((arr || state.2.isSome) && !tx) := by
  rw [lcfsrStep_def]
  cases arr <;> cases h : state.2 <;> cases tx <;> simp

/-- Recursive trajectory of `(Δ_t, buf?_t)` under arrival stream `arr` and transmission-success
stream `tx` starting from initial state `s₀`. -/
def lcfsrTrajectory (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) : ℕ → ℕ × Option ℕ
  | 0 => s₀
  | t + 1 => lcfsrStep (lcfsrTrajectory arr tx s₀ t) (arr t) (tx t)

/-- Base case of `lcfsrTrajectory`. -/
@[simp]
theorem lcfsrTrajectory_zero (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) :
    lcfsrTrajectory arr tx s₀ 0 = s₀ := (rfl)

/-- Successor step of `lcfsrTrajectory`. -/
@[simp]
theorem lcfsrTrajectory_succ (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) (t : ℕ) :
    lcfsrTrajectory arr tx s₀ (t + 1) =
      lcfsrStep (lcfsrTrajectory arr tx s₀ t) (arr t) (tx t) := (rfl)

/-- Receiver Age of Information `Δ(t)` along the LCFS-R trajectory. -/
def lcfsrAge (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) (t : ℕ) : ℝ :=
  ((lcfsrTrajectory arr tx s₀ t).1 : ℝ)

/-- Defining equation for `lcfsrAge`. -/
theorem lcfsrAge_def (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) (t : ℕ) :
    lcfsrAge arr tx s₀ t = ((lcfsrTrajectory arr tx s₀ t).1 : ℝ) := (rfl)

/-- Evaluation of `lcfsrAge`. -/
@[simp]
theorem lcfsrAge_apply (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) (t : ℕ) :
    lcfsrAge arr tx s₀ t = ((lcfsrTrajectory arr tx s₀ t).1 : ℝ) := (rfl)

/-- Indicator of whether a packet delivery finishes at the end of slot `t` (so `Δ(t+1)` resets
at slot `t+1`, and `Δ(t+1)` before reset equals `Δ(t)` at the peak of slot `t`). -/
def lcfsrDelivered (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) (t : ℕ) : Bool :=
  lcfsrPreTxBufferNonempty (lcfsrTrajectory arr tx s₀ t).2 (arr t) && tx t

/-- Defining equation for `lcfsrDelivered`. -/
theorem lcfsrDelivered_def (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) (t : ℕ) :
    lcfsrDelivered arr tx s₀ t =
      (lcfsrPreTxBufferNonempty (lcfsrTrajectory arr tx s₀ t).2 (arr t) && tx t) := (rfl)

/-- Evaluation of `lcfsrDelivered`. -/
@[simp]
theorem lcfsrDelivered_apply (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) (t : ℕ) :
    lcfsrDelivered arr tx s₀ t =
      (lcfsrPreTxBufferNonempty (lcfsrTrajectory arr tx s₀ t).2 (arr t) && tx t) := (rfl)

/-- Long-run time-average AoI $\bar{\Delta} = \limsup_{T \to \infty} \frac{1}{T}
\sum_{t=1}^T \Delta(t)$. -/
def timeAvgAoI (Δ : ℕ → ℝ) : ℝ :=
  Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.range T, Δ (t + 1)) / (T : ℝ)) Filter.atTop

/-- Defining equation for `timeAvgAoI`. -/
theorem timeAvgAoI_def (Δ : ℕ → ℝ) :
    timeAvgAoI Δ =
      Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.range T, Δ (t + 1)) / (T : ℝ)) Filter.atTop :=
  (rfl)

/-- Applied formula for `timeAvgAoI`. -/
@[simp]
theorem timeAvgAoI_apply (Δ : ℕ → ℝ) :
    timeAvgAoI Δ =
      Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.range T, Δ (t + 1)) / (T : ℝ)) Filter.atTop :=
  (rfl)

/-- Long-run peak AoI $\hat{\Delta} = \limsup_{N \to \infty} \frac{1}{N}
\sum_{n=1}^N \Delta(T(n))$ sampled along a delivery-slot sequence `T_deliv : ℕ → ℕ`. -/
def peakAoI (Δ : ℕ → ℝ) (delivSlot : ℕ → ℕ) : ℝ :=
  Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.range N, Δ (delivSlot (n + 1))) / (N : ℝ))
    Filter.atTop

/-- Defining equation for `peakAoI`. -/
theorem peakAoI_def (Δ : ℕ → ℝ) (delivSlot : ℕ → ℕ) :
    peakAoI Δ delivSlot =
      Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.range N, Δ (delivSlot (n + 1))) / (N : ℝ))
        Filter.atTop := (rfl)

/-- Applied formula for `peakAoI`. -/
@[simp]
theorem peakAoI_apply (Δ : ℕ → ℝ) (delivSlot : ℕ → ℕ) :
    peakAoI Δ delivSlot =
      Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.range N, Δ (delivSlot (n + 1))) / (N : ℝ))
        Filter.atTop := (rfl)

/-! ### Two-state buffer Markov chain and closed-form conditional AoI expressions -/

/-- Two-state transition matrix $\mathbf{P}$ for the buffer state (`0` = empty, `1` = non-empty)
at transmission instants with arrival probability `xi`, access probability `p`, and conditional
success probability `mu`. -/
def bufferNonEmptyMatrix (xi p mu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 - xi
    | 0, 1 => xi
    | 1, 0 => p * mu * (1 - xi)
    | 1, 1 => 1 - p * mu + p * mu * xi

/-- Defining equation for `bufferNonEmptyMatrix`. -/
theorem bufferNonEmptyMatrix_def (xi p mu : ℝ) :
    bufferNonEmptyMatrix xi p mu =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 - xi
        | 0, 1 => xi
        | 1, 0 => p * mu * (1 - xi)
        | 1, 1 => 1 - p * mu + p * mu * xi := (rfl)

/-- Entry `(0, 0)` of `bufferNonEmptyMatrix`. -/
@[simp]
theorem bufferNonEmptyMatrix_zero_zero (xi p mu : ℝ) :
    bufferNonEmptyMatrix xi p mu 0 0 = 1 - xi := (rfl)

/-- Entry `(0, 1)` of `bufferNonEmptyMatrix`. -/
@[simp]
theorem bufferNonEmptyMatrix_zero_one (xi p mu : ℝ) :
    bufferNonEmptyMatrix xi p mu 0 1 = xi := (rfl)

/-- Entry `(1, 0)` of `bufferNonEmptyMatrix`. -/
@[simp]
theorem bufferNonEmptyMatrix_one_zero (xi p mu : ℝ) :
    bufferNonEmptyMatrix xi p mu 1 0 = p * mu * (1 - xi) := (rfl)

/-- Entry `(1, 1)` of `bufferNonEmptyMatrix`. -/
@[simp]
theorem bufferNonEmptyMatrix_one_one (xi p mu : ℝ) :
    bufferNonEmptyMatrix xi p mu 1 1 = 1 - p * mu + p * mu * xi := (rfl)

/-- Stationary buffer non-empty probability $a = \xi / (\xi + (1 - \xi) p \mu)$. -/
def bufferActiveProb (xi p mu : ℝ) : ℝ :=
  xi / (xi + (1 - xi) * p * mu)

/-- Defining equation for `bufferActiveProb`. -/
theorem bufferActiveProb_def (xi p mu : ℝ) :
    bufferActiveProb xi p mu = xi / (xi + (1 - xi) * p * mu) := (rfl)

/-- Applied formula for `bufferActiveProb`. -/
@[simp]
theorem bufferActiveProb_apply (xi p mu : ℝ) :
    bufferActiveProb xi p mu = xi / (xi + (1 - xi) * p * mu) := (rfl)

/-- Conditional average AoI formula $1/\xi + 1/(p \mu) - 1$ for a Geo/Geo/1/2 LCFS-R queue. -/
def condAvgAoIFormula (xi p mu : ℝ) : ℝ :=
  1 / xi + 1 / (p * mu) - 1

/-- Defining equation for `condAvgAoIFormula`. -/
theorem condAvgAoIFormula_def (xi p mu : ℝ) :
    condAvgAoIFormula xi p mu = 1 / xi + 1 / (p * mu) - 1 := (rfl)

/-- Applied formula for `condAvgAoIFormula`. -/
@[simp]
theorem condAvgAoIFormula_apply (xi p mu : ℝ) :
    condAvgAoIFormula xi p mu = 1 / xi + 1 / (p * mu) - 1 := (rfl)

/-- Conditional peak AoI formula $1/\xi + 1/(p \mu) + 1/(1 - (1-\xi)(1 - p\mu)) - 2$
for a Geo/Geo/1/2 LCFS-R queue. -/
def condPeakAoIFormula (xi p mu : ℝ) : ℝ :=
  1 / xi + 1 / (p * mu) + 1 / (1 - (1 - xi) * (1 - p * mu)) - 2

/-- Defining equation for `condPeakAoIFormula`. -/
theorem condPeakAoIFormula_def (xi p mu : ℝ) :
    condPeakAoIFormula xi p mu =
      1 / xi + 1 / (p * mu) + 1 / (1 - (1 - xi) * (1 - p * mu)) - 2 := (rfl)

/-- Applied formula for `condPeakAoIFormula`. -/
@[simp]
theorem condPeakAoIFormula_apply (xi p mu : ℝ) :
    condPeakAoIFormula xi p mu =
      1 / xi + 1 / (p * mu) + 1 / (1 - (1 - xi) * (1 - p * mu)) - 2 := (rfl)

end Papers.arxiv_2109_08825
