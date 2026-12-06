module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Arafa, Richard D. Wesel, "Timely
   Transmissions Using Optimized Variable Length Coding", arXiv:2102.07756 (v1),
   https://arxiv.org/abs/2102.07756. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2102_07756.SystemModel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Order.LiminfLimsup

/-!
# HARQ Service Measure, Age-of-Information Trajectory, and Stationary Epochs (`arXiv:2102.07756v1`)

This module bridges the discrete HARQ service-time distribution from `SystemModel.lean` to
canonical `Mathlib` probability measures (`Measure ℝ`, `ProbabilityTheory.cdf`, product measures
`μ.prod μ`, and `MemLp` / `IndepFun` / `IdentDistrib`) and formalizes the Age-of-Information (AoI)
and threshold-waiting epoch formulation in Section II (`\label{sec_sys_mod}`, eqs. (4)–(12)) of
Ahmed Arafa and Richard D. Wesel, *"Timely Transmissions Using Optimized Variable Length Coding"*
(`arXiv:2102.07756v1`):

1. **HARQ service-time probability measure & CDF**:
   Pushforward law `harqServiceMeasure` on $\mathbb{R}$, Bochner moment equivalences to
   `harqMeanService` and `harqSecondMomentService`, `MemLp` regularity, and exact equality
   between `ProbabilityTheory.cdf` and `harqServiceCDF`.
2. **Instantaneous AoI, sawtooth trajectory, and long-term ratio (eqs. (4)–(7), Fig. 2)**:
   Instantaneous AoI $a(t) = t - u(t)$, epoch durations $L_i = W_i + \tau_i$, trapezoid epoch
   areas $Q_i = \tau_{i-1} L_i + \frac{1}{2} L_i^2$, multi-epoch sawtooth integral identity, and
   stationary `Tendsto` / `limsup` convergence of the finite-horizon AoI ratio.
3. **Threshold waiting policies and stationary expectations (eqs. (8)–(12))**:
   Threshold waiting $W(\gamma, \tau_{\mathrm{prev}}) = (\gamma - \tau_{\mathrm{prev}})^+$ using
   Mathlib's `PosPart.posPart`, stationary expectations for general i.i.d. $L^2$ service times,
   concrete instantiation on the i.i.d. HARQ product measure `harqProdMeasure`, discrete epoch sums
   `harqExpectedEpochLength` and `harqExpectedEpochArea`, fractional objective `harqThresholdAoI`,
   and the zero-wait AoI reduction `harqZeroWaitAoI`.

## Main declarations

* `Papers.«arxiv-2102.07756».harqServiceMeasure`,
  `Papers.«arxiv-2102.07756».harqServiceCDF`,
  `Papers.«arxiv-2102.07756».cdf_harqServiceMeasure_eq`: HARQ service-time measure, CDF, and bridge
  to `ProbabilityTheory.cdf`.
* `Papers.«arxiv-2102.07756».aoiAt`, `Papers.«arxiv-2102.07756».epochLength`,
  `Papers.«arxiv-2102.07756».epochArea`, `Papers.«arxiv-2102.07756».sawtoothGeneration`,
  `Papers.«arxiv-2102.07756».integral_sawtooth_aoi_eq_sum`,
  `Papers.«arxiv-2102.07756».finiteHorizonAoI`,
  `Papers.«arxiv-2102.07756».limsup_finiteHorizonAoI_const`: instantaneous AoI, sawtooth
  integration, and stationary long-term AoI limit.
* `Papers.«arxiv-2102.07756».thresholdWait`, `Papers.«arxiv-2102.07756».harqProdMeasure`,
  `Papers.«arxiv-2102.07756».integral_epochLength_thresholdWait`,
  `Papers.«arxiv-2102.07756».integral_epochArea_thresholdWait`,
  `Papers.«arxiv-2102.07756».harqExpectedEpochLength`,
  `Papers.«arxiv-2102.07756».harqExpectedEpochArea`,
  `Papers.«arxiv-2102.07756».harqThresholdAoI`, `Papers.«arxiv-2102.07756».harqZeroWaitAoI`:
  threshold waiting policy, stationary $L^2$ expectations, HARQ product-measure instantiation, and
  zero-wait reduction.

## Source correspondence

* Section II (`\label{sec_sys_mod}`), eq. (2) & Section IV, eq. (29): `harqServiceMeasure`,
  `integral_id_harqServiceMeasure`, `integral_sq_harqServiceMeasure`, `harqServiceCDF`,
  `cdf_harqServiceMeasure_eq`.
* Section II, eqs. (4)–(7) & Fig. 2 (`\label{eq_L_i}`, `\label{eq_Q_i}`, `\label{fig_aoi_ex}`,
  `\label{eq_long_term_aoi}`): `aoiAt`, `epochLength`, `epochArea`,
  `integral_aoi_epoch_eq_epochArea`, `epochStart`, `sawtoothGeneration`,
  `integral_sawtooth_aoi_eq_sum`, `finiteHorizonAoI`, `finiteHorizonAoI_const`,
  `tendsto_finiteHorizonAoI_const`, `limsup_finiteHorizonAoI_const`.
* Section II, eqs. (8)–(12) (`\label{eq_W_i}`, `\label{eq_L}`, `\label{eq_Q}`,
  `\label{opt_main_wait}`, `\label{eq_rho_0}`): `thresholdWait`,
  `integral_epochLength_thresholdWait`, `integral_epochArea_thresholdWait`,
  `div_integral_epoch_thresholdWait_zero`, `harqProdMeasure`,
  `integral_epochLength_harqProdMeasure`, `integral_epochArea_harqProdMeasure`,
  `harqExpectedEpochLength`, `harqExpectedEpochArea`, `harqExpectedEpochArea_eq_single_sums`,
  `harqThresholdAoI`, `zeroWaitAoIFromMoments`, `harqZeroWaitAoI`,
  `harqExpectedEpochArea_div_length_zero`, `harqThresholdAoI_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_07756

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory

/-! ### 1. HARQ service-time probability measure and cumulative distribution function -/

/-- Canonical probability law of the HARQ service time $\tau$ on $\mathbb{R}$, given by pushing
forward `harqStagePMF` along the stage service durations `harqStageTime N β`. -/
def harqServiceMeasure {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    Measure ℝ :=
  (harqStagePMF P N hP0 hPmono hP1).toMeasure.map (harqStageTime N β)

/-- Definitional expansion of `harqServiceMeasure`. -/
theorem harqServiceMeasure_def {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    harqServiceMeasure P N β hP0 hPmono hP1 =
      (harqStagePMF P N hP0 hPmono hP1).toMeasure.map (harqStageTime N β) := by rfl

/-- `harqServiceMeasure` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_harqServiceMeasure {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ)
    (β : ℝ) (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    IsProbabilityMeasure (harqServiceMeasure P N β hP0 hPmono hP1) :=
  (Measure.isProbabilityMeasure_map_iff measurable_from_top.aemeasurable).mpr inferInstance

/-- Bochner integral of any continuous (or strongly measurable) real function against
`harqServiceMeasure` equals the stage-probability weighted finite sum. -/
theorem integral_harqServiceMeasure {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (harqServiceMeasure P N β hP0 hPmono hP1)) :
    (∫ x, g x ∂(harqServiceMeasure P N β hP0 hPmono hP1)) =
      ∑ f : Fin (m + 1), g (harqStageTime N β f) * harqStageProb P N f := by
  rw [harqServiceMeasure_def, integral_map measurable_from_top.aemeasurable hg,
    PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [smul_eq_mul, harqStagePMF_apply_toReal, mul_comm]

/-- Bochner expectation of `id` under `harqServiceMeasure` equals `harqMeanService`. -/
theorem integral_id_harqServiceMeasure {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    (∫ x, x ∂(harqServiceMeasure P N β hP0 hPmono hP1)) = harqMeanService P N β := by
  rw [harqMeanService_def]
  exact integral_harqServiceMeasure P N β hP0 hPmono hP1 (g := id)
    continuous_id.aestronglyMeasurable

/-- Bochner second moment under `harqServiceMeasure` equals `harqSecondMomentService`. -/
theorem integral_sq_harqServiceMeasure {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    (∫ x, x ^ 2 ∂(harqServiceMeasure P N β hP0 hPmono hP1)) = harqSecondMomentService P N β := by
  rw [harqSecondMomentService_def]
  exact integral_harqServiceMeasure P N β hP0 hPmono hP1 (g := fun x ↦ x ^ 2)
    (continuous_pow 2).aestronglyMeasurable

/-- Almost every sample of `harqServiceMeasure` lies in `[T_0, T_m]`. -/
theorem harqServiceMeasure_ae_mem_Icc {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ} {β : ℝ}
    (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    ∀ᵐ x ∂(harqServiceMeasure P N β hP0 hPmono hP1),
      x ∈ Set.Icc (harqStageTime N β 0) (harqStageTime N β (Fin.last m)) := by
  have hmono := (strictMono_harqStageTime hN hβ).monotone
  rw [harqServiceMeasure_def]
  exact (ae_map_iff measurable_from_top.aemeasurable
    (measurableSet_Icc : MeasurableSet (Set.Icc _ _))).mpr
    (Filter.Eventually.of_forall fun f ↦ ⟨hmono (Fin.zero_le f), hmono (Fin.le_last f)⟩)

/-- `id` belongs to $L^p$ of `harqServiceMeasure` for every $p \in [0, \infty]$. -/
theorem memLp_id_harqServiceMeasure {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ} {β : ℝ}
    (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) (p : ℝ≥0∞) :
    MemLp id p (harqServiceMeasure P N β hP0 hPmono hP1) := by
  have hprob := isProbabilityMeasure_harqServiceMeasure P N β hP0 hPmono hP1
  exact memLp_of_bounded (harqServiceMeasure_ae_mem_Icc hN hβ hP0 hPmono hP1)
    aestronglyMeasurable_id p

/-- Under $0 < N_0$, strictly increasing $N$, and $\beta \ge 0$, `harqServiceMeasure` is
almost-everywhere strictly positive. -/
theorem harqServiceMeasure_ae_pos {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ} {β : ℝ}
    (hN0 : 0 < N 0) (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    ∀ᵐ x ∂(harqServiceMeasure P N β hP0 hPmono hP1), 0 < x := by
  have hT0 : 0 < harqStageTime N β 0 := by rw [harqStageTime_zero]; linarith
  exact (harqServiceMeasure_ae_mem_Icc hN hβ hP0 hPmono hP1).mono fun _ hx ↦ lt_of_lt_of_le hT0 hx.1

/-- Cumulative distribution function $\mathbb{P}(\tau \le \gamma)$ of the HARQ service time. -/
def harqServiceCDF {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β γ : ℝ) : ℝ :=
  ∑ f : Fin (m + 1), if harqStageTime N β f ≤ γ then harqStageProb P N f else 0

/-- Definitional expansion of `harqServiceCDF`. -/
theorem harqServiceCDF_def {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β γ : ℝ) :
    harqServiceCDF P N β γ =
      ∑ f : Fin (m + 1), if harqStageTime N β f ≤ γ then harqStageProb P N f else 0 := by rfl

/-- `ProbabilityTheory.cdf` of `harqServiceMeasure` coincides identically with
`harqServiceCDF P N β`. -/
theorem cdf_harqServiceMeasure_eq {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) (γ : ℝ) :
    cdf (harqServiceMeasure P N β hP0 hPmono hP1) γ = harqServiceCDF P N β γ := by
  classical
  have hprob := isProbabilityMeasure_harqServiceMeasure P N β hP0 hPmono hP1
  rw [cdf_eq_real, harqServiceMeasure_def, Measure.real,
    Measure.map_apply measurable_from_top measurableSet_Iic]
  have hpre : (harqStageTime N β ⁻¹' Set.Iic γ) =
      (Finset.univ.filter fun f : Fin (m + 1) ↦ harqStageTime N β f ≤ γ : Set (Fin (m + 1))) := by
    ext f
    simp [Set.mem_Iic]
  rw [hpre, PMF.toMeasure_apply_finset, ENNReal.toReal_sum]
  · rw [Finset.sum_filter, harqServiceCDF_def]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs <;> simp
  · intro f _
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ f)

/-- Under valid stage probabilities, `harqServiceCDF P N β γ` is nonnegative. -/
theorem harqServiceCDF_nonneg {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ}
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) (β γ : ℝ) :
    0 ≤ harqServiceCDF P N β γ := by
  rw [← cdf_harqServiceMeasure_eq P N β hP0 hPmono hP1 γ]
  exact cdf_nonneg _ _

/-- Under valid stage probabilities, `harqServiceCDF P N β γ ≤ 1`. -/
theorem harqServiceCDF_le_one {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ}
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) (β γ : ℝ) :
    harqServiceCDF P N β γ ≤ 1 := by
  rw [← cdf_harqServiceMeasure_eq P N β hP0 hPmono hP1 γ]
  exact cdf_le_one _ _

/-- Under valid stage probabilities, $\gamma \mapsto \mathbb{P}(\tau \le \gamma)$ is monotone. -/
theorem monotone_harqServiceCDF {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ}
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) (β : ℝ) :
    Monotone (harqServiceCDF P N β) := by
  intro γ₁ γ₂ hγ
  rw [← cdf_harqServiceMeasure_eq P N β hP0 hPmono hP1 γ₁,
    ← cdf_harqServiceMeasure_eq P N β hP0 hPmono hP1 γ₂]
  exact monotone_cdf _ hγ

/-- Below the initial stage duration `harqStageTime N β 0`, `harqServiceCDF` vanishes. -/
theorem harqServiceCDF_eq_zero_of_lt_stageTime_zero {m : ℕ} (P : ℝ → ℝ) {N : Fin (m + 1) → ℝ}
    {β γ : ℝ} (hN : StrictMono N) (hβ : 0 ≤ β) (hγ : γ < harqStageTime N β 0) :
    harqServiceCDF P N β γ = 0 := by
  rw [harqServiceCDF_def]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  have hle := (strictMono_harqStageTime hN hβ).monotone (Fin.zero_le f)
  simp [not_le_of_gt (lt_of_lt_of_le hγ hle)]

/-- At or above the final stage duration, `harqServiceCDF` equals $1$. -/
theorem harqServiceCDF_eq_one_of_stageTime_last_le {m : ℕ} (P : ℝ → ℝ) {N : Fin (m + 1) → ℝ}
    {β γ : ℝ} (hN : StrictMono N) (hβ : 0 ≤ β) (hγ : harqStageTime N β (Fin.last m) ≤ γ) :
    harqServiceCDF P N β γ = 1 := by
  rw [harqServiceCDF_def, ← sum_harqStageProb P N]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hle := ((strictMono_harqStageTime hN hβ).monotone (Fin.le_last f)).trans hγ
  simp [hle]

@[simp, grind =]
theorem harqServiceCDF_stageTime_last {m : ℕ} (P : ℝ → ℝ) {N : Fin (m + 1) → ℝ} {β : ℝ}
    (hN : StrictMono N) (hβ : 0 ≤ β) :
    harqServiceCDF P N β (harqStageTime N β (Fin.last m)) = 1 :=
  harqServiceCDF_eq_one_of_stageTime_last_le P hN hβ le_rfl

/-! ### 2. Instantaneous AoI, sawtooth trajectory, and long-term AoI ratio -/

/-- Instantaneous Age of Information $a(t) = t - u$ when the latest decoded message has
timestamp $u$. -/
def aoiAt (t u : ℝ) : ℝ := t - u

/-- Definitional expansion of `aoiAt`. -/
theorem aoiAt_def (t u : ℝ) : aoiAt t u = t - u := by rfl

@[simp, grind =]
theorem aoiAt_self (t : ℝ) : aoiAt t t = 0 := sub_self t

/-- Duration $L_i = W_i + \tau_i$ of an update epoch with waiting time $W_i$ and service time
$\tau_i$. -/
def epochLength (W τ : ℝ) : ℝ := W + τ

/-- Definitional expansion of `epochLength`. -/
theorem epochLength_def (W τ : ℝ) : epochLength W τ = W + τ := by rfl

@[simp, grind =]
theorem zero_epochLength (τ : ℝ) : epochLength 0 τ = τ := zero_add τ

/-- Area $Q_i = \tau_{\mathrm{prev}} L + \frac{1}{2} L^2$ under the AoI curve over an epoch of
duration $L$ starting at initial age $\tau_{\mathrm{prev}}$. -/
def epochArea (τ_prev L : ℝ) : ℝ := τ_prev * L + L ^ 2 / 2

/-- Definitional expansion of `epochArea`. -/
theorem epochArea_def (τ_prev L : ℝ) : epochArea τ_prev L = τ_prev * L + L ^ 2 / 2 := by rfl

/-- Integrating $t \mapsto \tau_{\mathrm{prev}} + t$ over $[0, W + \tau]$ gives `epochArea`. -/
theorem integral_aoi_epoch_eq_epochArea (τ_prev W τ : ℝ) :
    (∫ t in (0 : ℝ)..epochLength W τ, (τ_prev + t)) =
      epochArea τ_prev (epochLength W τ) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 (epochLength W τ) :=
    continuous_id.intervalIntegrable 0 (epochLength W τ)
  rw [intervalIntegral.integral_add intervalIntegrable_const hint,
    intervalIntegral.integral_const, integral_id]
  simp only [epochArea_def, smul_eq_mul]
  ring

/-- Cumulative epoch start time $t_i = \sum_{k < i} L_k$ (matching Fig. 2). -/
def epochStart (L : ℕ → ℝ) (i : ℕ) : ℝ := ∑ k ∈ Finset.range i, L k

/-- Definitional expansion of `epochStart`. -/
theorem epochStart_def (L : ℕ → ℝ) (i : ℕ) : epochStart L i = ∑ k ∈ Finset.range i, L k := by rfl

@[simp, grind =]
theorem epochStart_zero (L : ℕ → ℝ) : epochStart L 0 = 0 := by simp [epochStart_def]

@[simp, grind =]
theorem epochStart_succ (L : ℕ → ℝ) (i : ℕ) : epochStart L (i + 1) = epochStart L i + L i := by
  simp [epochStart_def, Finset.sum_range_succ]

/-- Previous delivered message service time $\tau_{i-1}$ at the beginning of epoch $i$. -/
def epochPrevService (τ₀ : ℝ) (τ : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then τ₀ else τ (i - 1)

/-- Latest decoded generation timestamp $u(t)$ at time $t$ for epochs with lengths
$L_i = W_i + \tau_i$. -/
def sawtoothGeneration (τ₀ : ℝ) (W τ : ℕ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ i : ℕ,
      epochStart (fun k ↦ epochLength (W k) (τ k)) i ≤ t ∧
        t < epochStart (fun k ↦ epochLength (W k) (τ k)) (i + 1)
    then let i := Classical.choose h
      epochStart (fun k ↦ epochLength (W k) (τ k)) i - epochPrevService τ₀ τ i
    else 0

private theorem strictMono_epochStart {L : ℕ → ℝ} (hL : ∀ k, 0 < L k) :
    StrictMono (epochStart L) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [epochStart_succ, lt_add_iff_pos_right]
  exact hL k

/-- On the $i$-th epoch $[t_i, t_{i+1})$, the instantaneous AoI `aoiAt t (sawtoothGeneration ... t)`
increases linearly with slope $1$ from initial age $\tau_{i-1}$. -/
theorem aoiAt_sawtoothGeneration {τ₀ : ℝ} {W τ : ℕ → ℝ}
    (hL : ∀ k, 0 < epochLength (W k) (τ k)) {i : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ico (epochStart (fun k ↦ epochLength (W k) (τ k)) i)
      (epochStart (fun k ↦ epochLength (W k) (τ k)) (i + 1))) :
    aoiAt t (sawtoothGeneration τ₀ W τ t) =
      epochPrevService τ₀ τ i + (t - epochStart (fun k ↦ epochLength (W k) (τ k)) i) := by
  classical
  change t - (if h : ∃ n, epochStart (fun k ↦ epochLength (W k) (τ k)) n ≤ t ∧
      t < epochStart (fun k ↦ epochLength (W k) (τ k)) (n + 1) then
      epochStart (fun k ↦ epochLength (W k) (τ k)) (Classical.choose h) -
        epochPrevService τ₀ τ (Classical.choose h) else 0) = _
  split_ifs with hex
  · set j := Classical.choose hex
    have hj := Classical.choose_spec hex
    have hmono : StrictMono (epochStart (fun k ↦ epochLength (W k) (τ k))) :=
      strictMono_epochStart hL
    have hij : j = i := by
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · have hle : epochStart _ (j + 1) ≤ epochStart _ i :=
          hmono.monotone (Nat.succ_le_of_lt hlt)
        linarith [ht.1, hj.2]
      · rfl
      · have hle : epochStart _ (i + 1) ≤ epochStart _ j :=
          hmono.monotone (Nat.succ_le_of_lt hgt)
        linarith [ht.2, hj.1]
    rw [hij]
    ring
  · exact absurd ⟨i, ht.1, ht.2⟩ hex

private lemma ae_sawtooth_step (τ₀ : ℝ) (W τ : ℕ → ℝ) (hL : ∀ k, 0 < epochLength (W k) (τ k))
    (i : ℕ) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc (epochStart (fun k ↦ epochLength (W k) (τ k)) i)
        (epochStart (fun k ↦ epochLength (W k) (τ k)) (i + 1)) →
      aoiAt t (sawtoothGeneration τ₀ W τ t) =
        epochPrevService τ₀ τ i +
          (t - epochStart (fun k ↦ epochLength (W k) (τ k)) i) := by
  let L := fun k ↦ epochLength (W k) (τ k)
  have hle : epochStart L i ≤ epochStart L (i + 1) := by rw [epochStart_succ]; linarith [hL i]
  have hnull : volume ({epochStart L (i + 1)} : Set ℝ) = 0 := Real.volume_singleton
  filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht htIoc
  rw [Set.uIoc_of_le hle] at htIoc
  have hlt : t < epochStart L (i + 1) := lt_of_le_of_ne htIoc.2 (by simpa using ht)
  exact aoiAt_sawtoothGeneration hL ⟨htIoc.1.le, hlt⟩

/-- Multi-epoch sawtooth integral identity matching Fig. 2 and eqs. (4)–(7):
$\int_0^{t_j} a(t)\,dt = \sum_{i=0}^{j-1} Q_i$. -/
theorem integral_sawtooth_aoi_eq_sum (τ₀ : ℝ) (W τ : ℕ → ℝ)
    (hL : ∀ k, 0 < epochLength (W k) (τ k)) (j : ℕ) :
    (∫ t in (0 : ℝ)..epochStart (fun k ↦ epochLength (W k) (τ k)) j,
        aoiAt t (sawtoothGeneration τ₀ W τ t)) =
      ∑ i ∈ Finset.range j, epochArea (epochPrevService τ₀ τ i) (epochLength (W i) (τ i)) := by
  let L := fun k ↦ epochLength (W k) (τ k)
  have hint_step : ∀ i < j, IntervalIntegrable
      (fun t ↦ aoiAt t (sawtoothGeneration τ₀ W τ t)) volume
      (epochStart L i) (epochStart L (i + 1)) := by
    intro i _
    have hc : IntervalIntegrable
        (fun t ↦ epochPrevService τ₀ τ i + (t - epochStart L i)) volume
        (epochStart L i) (epochStart L (i + 1)) :=
      (continuous_const.add (continuous_id.sub continuous_const)).intervalIntegrable _ _
    refine hc.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    exact (ae_sawtooth_step τ₀ W τ hL i).mono fun _ ht hmem ↦ (ht hmem).symm
  rw [← epochStart_zero L, ← intervalIntegral.sum_integral_adjacent_intervals hint_step]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_congr_ae (ae_sawtooth_step τ₀ W τ hL i)]
  have hshift :
      (∫ t in epochStart L i..epochStart L (i + 1),
        (epochPrevService τ₀ τ i + (t - epochStart L i))) =
      ∫ s in (0 : ℝ)..L i, (epochPrevService τ₀ τ i + s) := by
    have h1 := intervalIntegral.integral_comp_sub_right
      (fun u ↦ epochPrevService τ₀ τ i + u) (epochStart L i)
      (a := epochStart L i) (b := epochStart L (i + 1))
    simpa [epochStart_succ, add_sub_cancel_left] using h1
  rw [hshift]
  exact integral_aoi_epoch_eq_epochArea (epochPrevService τ₀ τ i) (W i) (τ i)

/-- Finite-horizon long-term average AoI ratio over the first $j$ epochs (eq. (7)). -/
def finiteHorizonAoI (EQ EL : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑ i ∈ Finset.range j, EQ i) / (∑ i ∈ Finset.range j, EL i)

/-- Definitional expansion of `finiteHorizonAoI`. -/
theorem finiteHorizonAoI_def (EQ EL : ℕ → ℝ) (j : ℕ) :
    finiteHorizonAoI EQ EL j = (∑ i ∈ Finset.range j, EQ i) / (∑ i ∈ Finset.range j, EL i) := by
  rfl

/-- Under a stationary policy with $\mathbb{E}[Q_i] = q$ and $\mathbb{E}[L_i] = l \ne 0$,
`finiteHorizonAoI` at horizon $j \ne 0$ simplifies to $q / l$. -/
theorem finiteHorizonAoI_const {q l : ℝ} {j : ℕ} (hj : j ≠ 0) (hl : l ≠ 0) :
    finiteHorizonAoI (fun _ ↦ q) (fun _ ↦ l) j = q / l := by
  rw [finiteHorizonAoI_def, Finset.sum_const, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, nsmul_eq_mul]
  have hden : (j : ℝ) * l ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hj) hl
  rw [div_eq_iff hden]
  calc
    (j : ℝ) * q = (j : ℝ) * (q / l * l) := by rw [div_mul_cancel₀ q hl]
    _ = q / l * ((j : ℝ) * l) := by ring

/-- Stationary finite-horizon AoI ratios converge to $q / l$ as $j \to \infty$. -/
theorem tendsto_finiteHorizonAoI_const {q l : ℝ} (hl : l ≠ 0) :
    Tendsto (finiteHorizonAoI (fun _ ↦ q) (fun _ ↦ l)) atTop (𝓝 (q / l)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with j hj
  exact (finiteHorizonAoI_const hj hl).symm

/-- Long-term $\limsup_{j \to \infty}$ AoI ratio equals $q / l$ under stationary epochs
(eq. (7)). -/
theorem limsup_finiteHorizonAoI_const {q l : ℝ} (hl : l ≠ 0) :
    Filter.limsup (finiteHorizonAoI (fun _ ↦ q) (fun _ ↦ l)) atTop = q / l :=
  (tendsto_finiteHorizonAoI_const hl).limsup_eq

/-! ### 3. Threshold waiting policies and stationary expectations -/

/-- Threshold waiting policy $W(\gamma, \tau_{\mathrm{prev}}) = (\gamma - \tau_{\mathrm{prev}})^+$
using Mathlib's `PosPart.posPart` (`x⁺ = max x 0`). -/
def thresholdWait (γ τ_prev : ℝ) : ℝ := (γ - τ_prev)⁺

/-- Definitional expansion of `thresholdWait`. -/
theorem thresholdWait_def (γ τ_prev : ℝ) : thresholdWait γ τ_prev = (γ - τ_prev)⁺ := by rfl

@[simp]
theorem thresholdWait_nonneg (γ τ_prev : ℝ) : 0 ≤ thresholdWait γ τ_prev :=
  posPart_nonneg (γ - τ_prev)

/-- Under zero threshold ($\gamma = 0$) and $\tau_{\mathrm{prev}} \ge 0$, `thresholdWait` is 0. -/
theorem thresholdWait_zero_of_nonneg {τ_prev : ℝ} (hτ : 0 ≤ τ_prev) :
    thresholdWait 0 τ_prev = 0 := by
  rw [thresholdWait_def, zero_sub, posPart_eq_zero.mpr (neg_nonpos.mpr hτ)]

private lemma norm_posPart_le (x : ℝ) : ‖x⁺‖ ≤ ‖x‖ := by
  rw [Real.norm_of_nonneg (posPart_nonneg x), Real.norm_eq_abs, posPart_def]
  exact sup_le (le_abs_self x) (abs_nonneg x)

section StationaryEpochMeasure

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {τbar τ : Ω → ℝ}

/-- Expected epoch length under a threshold waiting policy:
$\mathbb{E}[L] = \mathbb{E}[(\gamma - \overline{\tau})^+] + \mathbb{E}[\tau]$. -/
theorem integral_epochLength_thresholdWait (γ : ℝ)
    (hW : Integrable (fun ω ↦ thresholdWait γ (τbar ω)) μ) (hτ : Integrable τ μ) :
    (∫ ω, epochLength (thresholdWait γ (τbar ω)) (τ ω) ∂μ) =
      (∫ ω, (γ - τbar ω)⁺ ∂μ) + ∫ ω, τ ω ∂μ := by
  simp only [epochLength_def, thresholdWait_def]
  exact integral_add hW hτ

/-- Under $\gamma = 0$ and $\overline{\tau} \ge 0$ a.e., expected epoch length equals
$\mathbb{E}[\tau]$. -/
theorem integral_epochLength_thresholdWait_zero (hτbar_nonneg : 0 ≤ᵐ[μ] τbar) :
    (∫ ω, epochLength (thresholdWait 0 (τbar ω)) (τ ω) ∂μ) = ∫ ω, τ ω ∂μ := by
  have hae : (fun ω ↦ epochLength (thresholdWait 0 (τbar ω)) (τ ω)) =ᵐ[μ] τ := by
    filter_upwards [hτbar_nonneg] with ω hω
    rw [thresholdWait_zero_of_nonneg hω, zero_epochLength]
  exact integral_congr_ae hae

variable [IsProbabilityMeasure μ]

private lemma memLp_posPart_sub (γ : ℝ) (hτbar2 : MemLp τbar 2 μ) :
    MemLp (fun ω ↦ (γ - τbar ω)⁺) 2 μ := by
  have hsub : MemLp (fun ω ↦ γ - τbar ω) 2 μ := (memLp_const γ).sub hτbar2
  have hcont : Continuous (PosPart.posPart : ℝ → ℝ) := continuous_id.max continuous_const
  refine MemLp.mono' hsub.norm (hcont.comp_aestronglyMeasurable hsub.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun ω ↦ norm_posPart_le (γ - τbar ω)

/-- Expected epoch AoI area under a threshold waiting policy for i.i.d. $L^2$ service times:
$$\mathbb{E}[Q] = \mathbb{E}\!\left[\overline{\tau}(\gamma - \overline{\tau})^+\right]
  + (\mathbb{E}[\tau])^2
  + \frac{1}{2}\mathbb{E}\!\left[\left((\gamma - \overline{\tau})^+ + \tau\right)^2\right].$$ -/
theorem integral_epochArea_thresholdWait (γ : ℝ)
    (hτbar_meas : AEMeasurable τbar μ) (hτ_meas : AEMeasurable τ μ)
    (hindep : IndepFun τbar τ μ) (hident : IdentDistrib τbar τ μ μ)
    (hτbar2 : MemLp τbar 2 μ) (hτ2 : MemLp τ 2 μ) :
    (∫ ω, epochArea (τbar ω) (epochLength (thresholdWait γ (τbar ω)) (τ ω)) ∂μ) =
      (∫ ω, τbar ω * (γ - τbar ω)⁺ ∂μ) + (∫ ω, τ ω ∂μ) ^ 2 +
        (1 / 2) * ∫ ω, ((γ - τbar ω)⁺ + τ ω) ^ 2 ∂μ := by
  have hW2 : MemLp (fun ω ↦ (γ - τbar ω)⁺) 2 μ := memLp_posPart_sub μ γ hτbar2
  have hWτ2 : MemLp (fun ω ↦ (γ - τbar ω)⁺ + τ ω) 2 μ := hW2.add hτ2
  have hint_τbarW : Integrable (fun ω ↦ τbar ω * (γ - τbar ω)⁺) μ := hτbar2.integrable_mul hW2
  have hint_τbarτ : Integrable (fun ω ↦ τbar ω * τ ω) μ := hτbar2.integrable_mul hτ2
  have hint_sq : Integrable (fun ω ↦ ((γ - τbar ω)⁺ + τ ω) ^ 2) μ := hWτ2.integrable_sq
  have hint_half_sq : Integrable (fun ω ↦ (1 / 2 : ℝ) * ((γ - τbar ω)⁺ + τ ω) ^ 2) μ :=
    hint_sq.const_mul (1 / 2)
  have hpoint : (fun ω ↦ epochArea (τbar ω) (epochLength (thresholdWait γ (τbar ω)) (τ ω))) =
      fun ω ↦ (τbar ω * (γ - τbar ω)⁺ + τbar ω * τ ω) +
        (1 / 2 : ℝ) * ((γ - τbar ω)⁺ + τ ω) ^ 2 := by
    ext ω
    simp only [epochArea_def, epochLength_def, thresholdWait_def]
    ring
  have hadd1 := integral_add (hint_τbarW.add hint_τbarτ) hint_half_sq
  have hadd2 := integral_add hint_τbarW hint_τbarτ
  simp only [Pi.add_apply] at hadd1 hadd2
  rw [hpoint, hadd1, hadd2, integral_const_mul]
  have hindep_mul : (∫ ω, τbar ω * τ ω ∂μ) = (∫ ω, τbar ω ∂μ) * (∫ ω, τ ω ∂μ) :=
    hindep.integral_fun_mul_eq_mul_integral hτbar_meas.aestronglyMeasurable
      hτ_meas.aestronglyMeasurable
  rw [hindep_mul, hident.integral_eq, sq]

/-- Under zero wait ($\gamma = 0$) and $\overline{\tau} \ge 0$ a.e.,
$\mathbb{E}[Q] = (\mathbb{E}[\tau])^2 + \frac{1}{2}\mathbb{E}[\tau^2]$. -/
theorem integral_epochArea_thresholdWait_zero (hτbar_nonneg : 0 ≤ᵐ[μ] τbar)
    (hτbar_meas : AEMeasurable τbar μ) (hτ_meas : AEMeasurable τ μ)
    (hindep : IndepFun τbar τ μ) (hident : IdentDistrib τbar τ μ μ)
    (hτbar2 : MemLp τbar 2 μ) (hτ2 : MemLp τ 2 μ) :
    (∫ ω, epochArea (τbar ω) (epochLength (thresholdWait 0 (τbar ω)) (τ ω)) ∂μ) =
      (∫ ω, τ ω ∂μ) ^ 2 + (1 / 2) * ∫ ω, (τ ω) ^ 2 ∂μ := by
  rw [integral_epochArea_thresholdWait μ 0 hτbar_meas hτ_meas hindep hident hτbar2 hτ2]
  have h1 : (∫ ω, τbar ω * (0 - τbar ω)⁺ ∂μ) = 0 := by
    have hae : (fun ω ↦ τbar ω * (0 - τbar ω)⁺) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hτbar_nonneg] with ω hω
      change τbar ω * thresholdWait 0 (τbar ω) = 0
      rw [thresholdWait_zero_of_nonneg hω, mul_zero]
    rw [integral_congr_ae hae, integral_const, smul_zero]
  have h2 : (∫ ω, ((0 - τbar ω)⁺ + τ ω) ^ 2 ∂μ) = ∫ ω, (τ ω) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hτbar_nonneg] with ω hω
    change (thresholdWait 0 (τbar ω) + τ ω) ^ 2 = (τ ω) ^ 2
    rw [thresholdWait_zero_of_nonneg hω, zero_add]
  rw [h1, h2, zero_add]

/-- Zero-wait long-term average AoI formula for i.i.d. $L^2$ service times (eq. (12)). -/
theorem div_integral_epoch_thresholdWait_zero (hτbar_nonneg : 0 ≤ᵐ[μ] τbar)
    (hτbar_meas : AEMeasurable τbar μ) (hτ_meas : AEMeasurable τ μ)
    (hindep : IndepFun τbar τ μ) (hident : IdentDistrib τbar τ μ μ)
    (hτbar2 : MemLp τbar 2 μ) (hτ2 : MemLp τ 2 μ) (hmean : (∫ ω, τ ω ∂μ) ≠ 0) :
    (∫ ω, epochArea (τbar ω) (epochLength (thresholdWait 0 (τbar ω)) (τ ω)) ∂μ) /
      (∫ ω, epochLength (thresholdWait 0 (τbar ω)) (τ ω) ∂μ) =
      (∫ ω, τ ω ∂μ) + (∫ ω, (τ ω) ^ 2 ∂μ) / (2 * ∫ ω, τ ω ∂μ) := by
  rw [integral_epochArea_thresholdWait_zero μ hτbar_nonneg hτbar_meas hτ_meas hindep hident
      hτbar2 hτ2,
    integral_epochLength_thresholdWait_zero μ hτbar_nonneg, add_div, sq,
    mul_div_cancel_right₀ _ hmean]
  ring

end StationaryEpochMeasure

/-! ### 4. Discrete HARQ epoch expectations, product-measure bridge, and zero-wait reduction -/

/-- Discrete HARQ expected epoch length $\mathbb{E}[L]$ under threshold waiting policy $\gamma$
(eq. (9)). -/
def harqExpectedEpochLength {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β γ : ℝ) : ℝ :=
  (∑ f : Fin (m + 1), (γ - harqStageTime N β f)⁺ * harqStageProb P N f) +
    harqMeanService P N β

/-- Definitional expansion of `harqExpectedEpochLength`. -/
theorem harqExpectedEpochLength_def {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β γ : ℝ) :
    harqExpectedEpochLength P N β γ =
      (∑ f : Fin (m + 1), (γ - harqStageTime N β f)⁺ * harqStageProb P N f) +
        harqMeanService P N β := by rfl

/-- Discrete HARQ expected epoch AoI area $\mathbb{E}[Q]$ under threshold waiting policy $\gamma$
(eq. (10)). -/
def harqExpectedEpochArea {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β γ : ℝ) : ℝ :=
  (∑ f : Fin (m + 1),
      harqStageTime N β f * (γ - harqStageTime N β f)⁺ * harqStageProb P N f) +
    (harqMeanService P N β) ^ 2 +
    (1 / 2) * (∑ f₁ : Fin (m + 1), ∑ f₂ : Fin (m + 1),
      ((γ - harqStageTime N β f₁)⁺ + harqStageTime N β f₂) ^ 2 *
        harqStageProb P N f₁ * harqStageProb P N f₂)

/-- Definitional expansion of `harqExpectedEpochArea`. -/
theorem harqExpectedEpochArea_def {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β γ : ℝ) :
    harqExpectedEpochArea P N β γ =
      (∑ f : Fin (m + 1),
          harqStageTime N β f * (γ - harqStageTime N β f)⁺ * harqStageProb P N f) +
        (harqMeanService P N β) ^ 2 +
        (1 / 2) * (∑ f₁ : Fin (m + 1), ∑ f₂ : Fin (m + 1),
          ((γ - harqStageTime N β f₁)⁺ + harqStageTime N β f₂) ^ 2 *
            harqStageProb P N f₁ * harqStageProb P N f₂) := by rfl

/-- Expansion of the double sum in `harqExpectedEpochArea` into single-stage expectations. -/
theorem harqExpectedEpochArea_eq_single_sums {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ)
    (β γ : ℝ) :
    harqExpectedEpochArea P N β γ =
      (∑ f : Fin (m + 1),
          harqStageTime N β f * (γ - harqStageTime N β f)⁺ * harqStageProb P N f) +
        (harqMeanService P N β) ^ 2 +
        (∑ f : Fin (m + 1), (γ - harqStageTime N β f)⁺ * harqStageProb P N f) *
          harqMeanService P N β +
        (1 / 2) * (∑ f : Fin (m + 1),
          ((γ - harqStageTime N β f)⁺) ^ 2 * harqStageProb P N f) +
        (1 / 2) * harqSecondMomentService P N β := by
  have hdouble :
      (∑ f₁ : Fin (m + 1), ∑ f₂ : Fin (m + 1),
        ((γ - harqStageTime N β f₁)⁺ + harqStageTime N β f₂) ^ 2 *
          harqStageProb P N f₁ * harqStageProb P N f₂) =
      (∑ f₁ : Fin (m + 1), ((γ - harqStageTime N β f₁)⁺) ^ 2 * harqStageProb P N f₁) +
      2 * (∑ f₁ : Fin (m + 1), (γ - harqStageTime N β f₁)⁺ * harqStageProb P N f₁) *
        harqMeanService P N β +
      harqSecondMomentService P N β := by
    have hinner : ∀ f₁ : Fin (m + 1),
        (∑ f₂ : Fin (m + 1),
          ((γ - harqStageTime N β f₁)⁺ + harqStageTime N β f₂) ^ 2 *
            harqStageProb P N f₁ * harqStageProb P N f₂) =
        (((γ - harqStageTime N β f₁)⁺) ^ 2 * harqStageProb P N f₁) *
          (∑ f₂ : Fin (m + 1), harqStageProb P N f₂) +
        (2 * ((γ - harqStageTime N β f₁)⁺ * harqStageProb P N f₁)) * harqMeanService P N β +
        harqStageProb P N f₁ * harqSecondMomentService P N β := by
      intro f₁
      rw [harqMeanService_def, harqSecondMomentService_def, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f₂ _ ↦ ?_
      ring
    simp_rw [hinner, sum_harqStageProb, mul_one, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, sum_harqStageProb, one_mul]
  rw [harqExpectedEpochArea_def, hdouble]
  ring

/-- Canonical i.i.d. product law `(τ̄, τ)` of two consecutive HARQ service times on `ℝ × ℝ`. -/
def harqProdMeasure {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    Measure (ℝ × ℝ) :=
  (harqServiceMeasure P N β hP0 hPmono hP1).prod (harqServiceMeasure P N β hP0 hPmono hP1)

/-- Definitional expansion of `harqProdMeasure`. -/
theorem harqProdMeasure_def {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    harqProdMeasure P N β hP0 hPmono hP1 =
      (harqServiceMeasure P N β hP0 hPmono hP1).prod (harqServiceMeasure P N β hP0 hPmono hP1) := by
  rfl

/-- `harqProdMeasure` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_harqProdMeasure {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) :
    IsProbabilityMeasure (harqProdMeasure P N β hP0 hPmono hP1) := by
  have hprob := isProbabilityMeasure_harqServiceMeasure P N β hP0 hPmono hP1
  rw [harqProdMeasure_def]
  infer_instance

/-- The measure-theoretic expected epoch length on `harqProdMeasure` coincides identically with
`harqExpectedEpochLength P N β γ`. -/
theorem integral_epochLength_harqProdMeasure {m : ℕ} (P : ℝ → ℝ) {N : Fin (m + 1) → ℝ} {β : ℝ}
    (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) (γ : ℝ) :
    (∫ ω : ℝ × ℝ, epochLength (thresholdWait γ ω.1) ω.2
        ∂(harqProdMeasure P N β hP0 hPmono hP1)) =
      harqExpectedEpochLength P N β γ := by
  let μ := harqServiceMeasure P N β hP0 hPmono hP1
  have hprob := isProbabilityMeasure_harqServiceMeasure P N β hP0 hPmono hP1
  have hL2 : MemLp id 2 μ := memLp_id_harqServiceMeasure hN hβ hP0 hPmono hP1 2
  have hfst_L2 : MemLp Prod.fst 2 (μ.prod μ) := hL2.comp_measurePreserving measurePreserving_fst
  have hsnd_L2 : MemLp Prod.snd 2 (μ.prod μ) := hL2.comp_measurePreserving measurePreserving_snd
  have hW_int : Integrable (fun ω : ℝ × ℝ ↦ thresholdWait γ ω.1) (μ.prod μ) :=
    (memLp_posPart_sub (μ.prod μ) γ hfst_L2).integrable one_le_two
  rw [harqProdMeasure_def, integral_epochLength_thresholdWait (μ.prod μ) γ hW_int
      (hsnd_L2.integrable one_le_two)]
  have h1 : (∫ ω : ℝ × ℝ, (γ - ω.1)⁺ ∂(μ.prod μ)) = ∫ x : ℝ, (γ - x)⁺ ∂μ := by
    rw [integral_prod _ ((memLp_posPart_sub (μ.prod μ) γ hfst_L2).integrable one_le_two)]
    simp [integral_const]
  have h2 : (∫ ω : ℝ × ℝ, ω.2 ∂(μ.prod μ)) = ∫ x : ℝ, x ∂μ := by
    rw [integral_prod _ (hsnd_L2.integrable one_le_two)]
    simp [integral_const]
  rw [h1, h2, integral_id_harqServiceMeasure, harqExpectedEpochLength_def]
  congr 1
  have hcont : Continuous fun x : ℝ ↦ (γ - x)⁺ :=
    (continuous_id.max continuous_const).comp (continuous_const.sub continuous_id)
  exact integral_harqServiceMeasure P N β hP0 hPmono hP1 hcont.aestronglyMeasurable

/-- The measure-theoretic expected epoch AoI area on `harqProdMeasure` coincides identically with
`harqExpectedEpochArea P N β γ`. -/
theorem integral_epochArea_harqProdMeasure {m : ℕ} (P : ℝ → ℝ) {N : Fin (m + 1) → ℝ} {β : ℝ}
    (hN : StrictMono N) (hβ : 0 ≤ β)
    (hP0 : 0 ≤ P (N 0)) (hPmono : Monotone (P ∘ N)) (hP1 : ∀ f, P (N f) ≤ 1) (γ : ℝ) :
    (∫ ω : ℝ × ℝ, epochArea ω.1 (epochLength (thresholdWait γ ω.1) ω.2)
        ∂(harqProdMeasure P N β hP0 hPmono hP1)) =
      harqExpectedEpochArea P N β γ := by
  let μ := harqServiceMeasure P N β hP0 hPmono hP1
  have hprob := isProbabilityMeasure_harqServiceMeasure P N β hP0 hPmono hP1
  have hL2 : MemLp id 2 μ := memLp_id_harqServiceMeasure hN hβ hP0 hPmono hP1 2
  have hfst_L2 : MemLp Prod.fst 2 (μ.prod μ) := hL2.comp_measurePreserving measurePreserving_fst
  have hsnd_L2 : MemLp Prod.snd 2 (μ.prod μ) := hL2.comp_measurePreserving measurePreserving_snd
  have hindep : IndepFun Prod.fst Prod.snd (μ.prod μ) := indepFun_prod measurable_id measurable_id
  have hident : IdentDistrib Prod.fst Prod.snd (μ.prod μ) (μ.prod μ) :=
    ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by simp⟩
  rw [harqProdMeasure_def, integral_epochArea_thresholdWait (μ.prod μ) γ
      measurable_fst.aemeasurable measurable_snd.aemeasurable hindep hident hfst_L2 hsnd_L2]
  have hW2 : MemLp (fun ω : ℝ × ℝ ↦ (γ - ω.1)⁺) 2 (μ.prod μ) :=
    memLp_posPart_sub (μ.prod μ) γ hfst_L2
  have h1 : (∫ ω : ℝ × ℝ, ω.1 * (γ - ω.1)⁺ ∂(μ.prod μ)) = ∫ x : ℝ, x * (γ - x)⁺ ∂μ := by
    have hint1 : Integrable (fun ω : ℝ × ℝ ↦ ω.1 * (γ - ω.1)⁺) (μ.prod μ) :=
      hfst_L2.integrable_mul hW2
    rw [integral_prod _ hint1]
    simp [integral_const]
  have h2 : (∫ ω : ℝ × ℝ, ω.2 ∂(μ.prod μ)) = ∫ x : ℝ, x ∂μ := by
    rw [integral_prod _ (hsnd_L2.integrable one_le_two)]
    simp [integral_const]
  have h3a : (∫ ω : ℝ × ℝ, ((γ - ω.1)⁺) ^ 2 ∂(μ.prod μ)) = ∫ x : ℝ, ((γ - x)⁺) ^ 2 ∂μ := by
    have hint3a : Integrable (fun ω : ℝ × ℝ ↦ ((γ - ω.1)⁺) ^ 2) (μ.prod μ) := hW2.integrable_sq
    rw [integral_prod _ hint3a]
    simp [integral_const]
  have h3b : (∫ ω : ℝ × ℝ, 2 * ((γ - ω.1)⁺ * ω.2) ∂(μ.prod μ)) =
      2 * ((∫ x : ℝ, (γ - x)⁺ ∂μ) * harqMeanService P N β) := by
    have hint_mul : Integrable (fun ω : ℝ × ℝ ↦ (γ - ω.1)⁺ * ω.2) (μ.prod μ) :=
      hW2.integrable_mul hsnd_L2
    rw [integral_const_mul, integral_prod _ hint_mul]
    have hfst : ∀ x : ℝ, (∫ y : ℝ, (γ - x)⁺ * y ∂μ) = (γ - x)⁺ * harqMeanService P N β :=
      fun x ↦ by rw [integral_const_mul, integral_id_harqServiceMeasure]
    simp_rw [hfst, integral_mul_const]
  have h3c : (∫ ω : ℝ × ℝ, ω.2 ^ 2 ∂(μ.prod μ)) = harqSecondMomentService P N β := by
    have hint3c : Integrable (fun ω : ℝ × ℝ ↦ ω.2 ^ 2) (μ.prod μ) := hsnd_L2.integrable_sq
    rw [integral_prod _ hint3c]
    simp only [integral_const, probReal_univ, one_smul]
    exact integral_sq_harqServiceMeasure P N β hP0 hPmono hP1
  have h3 : (∫ ω : ℝ × ℝ, ((γ - ω.1)⁺ + ω.2) ^ 2 ∂(μ.prod μ)) =
      (∫ x : ℝ, ((γ - x)⁺) ^ 2 ∂μ) + 2 * ((∫ x : ℝ, (γ - x)⁺ ∂μ) * harqMeanService P N β) +
        harqSecondMomentService P N β := by
    have hfun : (fun ω : ℝ × ℝ ↦ ((γ - ω.1)⁺ + ω.2) ^ 2) =
        fun ω : ℝ × ℝ ↦ (((γ - ω.1)⁺) ^ 2 + 2 * ((γ - ω.1)⁺ * ω.2)) + ω.2 ^ 2 := by
      ext ω; ring
    have hint3a : Integrable (fun ω : ℝ × ℝ ↦ ((γ - ω.1)⁺) ^ 2) (μ.prod μ) := hW2.integrable_sq
    have hint3b : Integrable (fun ω : ℝ × ℝ ↦ 2 * ((γ - ω.1)⁺ * ω.2)) (μ.prod μ) :=
      (hW2.integrable_mul hsnd_L2).const_mul 2
    have hint3c : Integrable (fun ω : ℝ × ℝ ↦ ω.2 ^ 2) (μ.prod μ) := hsnd_L2.integrable_sq
    have had1 := integral_add (hint3a.add hint3b) hint3c
    have had2 := integral_add hint3a hint3b
    simp only [Pi.add_apply] at had1 had2
    rw [hfun, had1, had2, h3a, h3b, h3c]
  have hc0 : Continuous fun x : ℝ ↦ (γ - x)⁺ :=
    (continuous_id.max continuous_const).comp (continuous_const.sub continuous_id)
  have hc1 : Continuous fun x : ℝ ↦ x * (γ - x)⁺ := continuous_id.mul hc0
  have hc2 : Continuous fun x : ℝ ↦ ((γ - x)⁺) ^ 2 := hc0.pow 2
  rw [h1, h2, h3, integral_harqServiceMeasure P N β hP0 hPmono hP1 hc1.aestronglyMeasurable,
    integral_harqServiceMeasure P N β hP0 hPmono hP1 hc2.aestronglyMeasurable,
    integral_harqServiceMeasure P N β hP0 hPmono hP1 hc0.aestronglyMeasurable,
    integral_id_harqServiceMeasure, harqExpectedEpochArea_eq_single_sums]
  ring

/-- Fractional long-term average AoI objective $\mathbb{E}[Q](\gamma) / \mathbb{E}[L](\gamma)$
under threshold waiting policy $\gamma$ (eq. (11)). -/
def harqThresholdAoI {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β γ : ℝ) : ℝ :=
  harqExpectedEpochArea P N β γ / harqExpectedEpochLength P N β γ

/-- Definitional expansion of `harqThresholdAoI`. -/
theorem harqThresholdAoI_def {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β γ : ℝ) :
    harqThresholdAoI P N β γ =
      harqExpectedEpochArea P N β γ / harqExpectedEpochLength P N β γ := by rfl

/-- Zero-wait long-term average AoI $\rho_0(m_1, m_2) = m_1 + m_2 / (2 m_1)$. -/
def zeroWaitAoIFromMoments (m₁ m₂ : ℝ) : ℝ := m₁ + m₂ / (2 * m₁)

/-- Definitional expansion of `zeroWaitAoIFromMoments`. -/
theorem zeroWaitAoIFromMoments_def (m₁ m₂ : ℝ) :
    zeroWaitAoIFromMoments m₁ m₂ = m₁ + m₂ / (2 * m₁) := by rfl

/-- Zero-wait long-term average AoI $\rho_0$ for a HARQ schedule (eq. (12)). -/
def harqZeroWaitAoI {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ) : ℝ :=
  zeroWaitAoIFromMoments (harqMeanService P N β) (harqSecondMomentService P N β)

/-- Definitional expansion of `harqZeroWaitAoI`. -/
theorem harqZeroWaitAoI_def {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ) :
    harqZeroWaitAoI P N β =
      zeroWaitAoIFromMoments (harqMeanService P N β) (harqSecondMomentService P N β) := by rfl

/-- Under zero wait ($\gamma = 0$) and nonnegative stage times, $\mathbb{E}[L](0) =
\mathbb{E}[\tau]$. -/
theorem harqExpectedEpochLength_zero {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ)
    (hpos : ∀ f, 0 ≤ harqStageTime N β f) :
    harqExpectedEpochLength P N β 0 = harqMeanService P N β := by
  rw [harqExpectedEpochLength_def]
  have hsum : (∑ f : Fin (m + 1), (0 - harqStageTime N β f)⁺ * harqStageProb P N f) = 0 := by
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    rw [zero_sub, posPart_eq_zero.mpr (neg_nonpos.mpr (hpos f)), zero_mul]
  rw [hsum, zero_add]

/-- Under zero wait ($\gamma = 0$) and nonnegative stage times,
$\mathbb{E}[Q](0) = (\mathbb{E}[\tau])^2 + \frac{1}{2}\mathbb{E}[\tau^2]$. -/
theorem harqExpectedEpochArea_zero {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ)
    (hpos : ∀ f, 0 ≤ harqStageTime N β f) :
    harqExpectedEpochArea P N β 0 =
      (harqMeanService P N β) ^ 2 + (1 / 2) * harqSecondMomentService P N β := by
  rw [harqExpectedEpochArea_eq_single_sums]
  have h0 : ∀ f : Fin (m + 1), (0 - harqStageTime N β f)⁺ = 0 := fun f ↦
    posPart_eq_zero.mpr (by linarith [hpos f])
  simp_rw [h0]
  simp

/-- Under zero wait ($\gamma = 0$), nonnegative stage times, and $\mathbb{E}[\tau] \ne 0$,
$\mathbb{E}[Q](0)/\mathbb{E}[L](0) = \rho_0$. -/
theorem harqExpectedEpochArea_div_length_zero {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ)
    (hpos : ∀ f, 0 ≤ harqStageTime N β f) (hmean : harqMeanService P N β ≠ 0) :
    harqExpectedEpochArea P N β 0 / harqExpectedEpochLength P N β 0 =
      harqZeroWaitAoI P N β := by
  rw [harqExpectedEpochArea_zero P N β hpos, harqExpectedEpochLength_zero P N β hpos,
    harqZeroWaitAoI_def, zeroWaitAoIFromMoments_def, add_div, sq,
    mul_div_cancel_right₀ _ hmean]
  ring

/-- `harqThresholdAoI P N β 0` equals `harqZeroWaitAoI P N β`. -/
theorem harqThresholdAoI_zero {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ)
    (hpos : ∀ f, 0 ≤ harqStageTime N β f) (hmean : harqMeanService P N β ≠ 0) :
    harqThresholdAoI P N β 0 = harqZeroWaitAoI P N β :=
  harqExpectedEpochArea_div_length_zero P N β hpos hmean

end Papers.arxiv_2102_07756

end

end
