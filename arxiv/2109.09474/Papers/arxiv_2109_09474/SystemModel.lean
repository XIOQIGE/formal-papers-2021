module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Narayanan Moothedath, Jaya Prakash
   Champati, James Gross, "Energy Efficient Sampling Policies for Edge Computing Feedback
   Systems", arXiv:2109.09474 (v1), https://arxiv.org/abs/2109.09474, DOI:
   https://doi.org/10.1109/TMC.2022.3165852. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.HasLaw

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# System Model and General TTE Expectation Analysis

Formalization of Section 2 (System Model and Problem Statement) and the general time-to-event
(TTE) distribution expectation derivations of Sections 3.1 and 4.1 from Vishnu Narayanan
Moothedath, Jaya Prakash Champati, and James Gross, *"Energy Efficient Sampling Policies for Edge
Computing Feedback Systems"* (`arXiv:2109.09474v1`).

## Main declarations

* `Papers.arxiv_2109_09474.SamplingPolicy`: periodic-with-offset sampling policy
  $\pi = (T_s, \delta)$ with $0 < T_s \le \delta$, periodic specialization
  `SamplingPolicy.periodic`, and sample times `SamplingPolicy.sampleTime`.
* `Papers.arxiv_2109_09474.FeedbackSystemParams`: physical idle/communication powers
  ($0 < P_0 < P_c$) and communication/processing delays ($\tau_c > 0$, $\tau_s \ge 0$), with
  energy penalty weights `sampleWeight` ($\alpha = \tau_c(P_c - P_0)$) and `waitWeight`
  ($\beta = P_0$).
* `Papers.arxiv_2109_09474.sampleCount`, `Papers.arxiv_2109_09474.waitTime`,
  `Papers.arxiv_2109_09474.idleTime`, `Papers.arxiv_2109_09474.cycleEnergy`,
  `Papers.arxiv_2109_09474.energyPenalty`, `Papers.arxiv_2109_09474.systemEnergyPenalty`,
  `Papers.arxiv_2109_09474.expectedCycleEnergy`: pathwise observables and expected energy
  objectives, with pathwise bounds, integrability lemmas, `cycleEnergy_eq`,
  `expectedCycleEnergy_eq`, and `expectedCycleEnergy_eq_of_hasLaw`.
* `Papers.arxiv_2109_09474.prob_sampleCount_eq_one`,
  `Papers.arxiv_2109_09474.prob_sampleCount_eq`,
  `Papers.arxiv_2109_09474.prob_sampleCount_le`,
  `Papers.arxiv_2109_09474.prob_sampleCount_gt`,
  `Papers.arxiv_2109_09474.integral_sampleCount_eq_tsum_one_sub_cdf`,
  `Papers.arxiv_2109_09474.integral_sampleCount_periodic_eq_tsum`: general TTE distribution
  PMF, CDF, CCDF, and expected sample count formulas.
* `Papers.arxiv_2109_09474.cdf_waitTime_eq_zero_of_neg`,
  `Papers.arxiv_2109_09474.cdf_waitTime_eq_of_le_Ts`,
  `Papers.arxiv_2109_09474.cdf_waitTime_eq_of_Ts_lt_le_offset`,
  `Papers.arxiv_2109_09474.cdf_waitTime_eq_of_offset_lt`,
  `Papers.arxiv_2109_09474.cdf_waitTime_periodic_eq`,
  `Papers.arxiv_2109_09474.integral_waitTime_eq`,
  `Papers.arxiv_2109_09474.integral_waitTime_periodic_eq`,
  `Papers.arxiv_2109_09474.energyPenalty_eq_of_summable`,
  `Papers.arxiv_2109_09474.energyPenalty_periodic_eq`: general TTE distribution wait-time
  CDF, expected wait-time, and energy-penalty formulas.

## Source correspondence

* Section 2 (`sec:sysmodel`): `SamplingPolicy`, `FeedbackSystemParams`, `sampleCount`,
  `waitTime`, `idleTime`, `cycleEnergy`, `energyPenalty`, `systemEnergyPenalty`,
  `expectedCycleEnergy`, `cycleEnergy_eq`, `systemEnergyPenalty_eq`, `expectedCycleEnergy_eq`,
  `expectedCycleEnergy_eq_of_hasLaw`.
* Section 3.1 (`subsubsec:general_OP`, `subsubsec:general_WP`):
  `sampleCount_periodic_eq_iff`, `integral_sampleCount_periodic_eq_tsum`,
  `cdf_waitTime_periodic_eq`, `integral_waitTime_periodic_eq`, `energyPenalty_periodic_eq`.
* Section 4.1 (`sec:analysis2`): `prob_sampleCount_eq_one`, `prob_sampleCount_eq`,
  `prob_sampleCount_le`, `prob_sampleCount_gt`, `integrable_sampleCount_of_summable_one_sub_cdf`,
  `integral_sampleCount_eq_tsum_one_sub_cdf`, `cdf_waitTime_eq_zero_of_neg`,
  `cdf_waitTime_eq_of_le_Ts`, `cdf_waitTime_eq_of_Ts_lt_le_offset`,
  `cdf_waitTime_eq_of_offset_lt`, `integral_waitTime_eq`, `energyPenalty_eq_of_summable`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2109_09474

/-! ### Sampling Policies and System Parameters -/

/-- A sampling policy $\pi \in \Pi$ with sampling interval $T_s > 0$ and initial offset
$\delta \ge T_s$, drawing samples at times $k T_s + \delta$ for $k \in \mathbb{N}$. -/
@[ext]
structure SamplingPolicy where
  /-- Sampling interval $T_s > 0$. -/
  Ts : ℝ
  /-- Initial offset $\delta \ge T_s$ before the first sample. -/
  offset : ℝ
  /-- Positivity of the sampling interval. -/
  ts_pos : 0 < Ts
  /-- The offset is at least the sampling interval. -/
  ts_le_offset : Ts ≤ offset

namespace SamplingPolicy

/-- Positivity of the initial offset $\delta$ of a sampling policy. -/
theorem offset_pos (π : SamplingPolicy) : 0 < π.offset :=
  lt_of_lt_of_le π.ts_pos π.ts_le_offset

/-- Purely periodic sampling policy $\hat{\pi} \in \hat{\Pi}$ with $\delta = T_s$, sampling at
$k T_s$ for $k \in \mathbb{N}^+$. -/
def periodic (Ts : ℝ) (hTs : 0 < Ts) : SamplingPolicy :=
  ⟨Ts, Ts, hTs, le_rfl⟩

@[simp]
theorem periodic_Ts (Ts : ℝ) (hTs : 0 < Ts) : (periodic Ts hTs).Ts = Ts :=
  rfl

@[simp]
theorem periodic_offset (Ts : ℝ) (hTs : 0 < Ts) : (periodic Ts hTs).offset = Ts :=
  rfl

/-- Predicate expressing that a sampling policy belongs to the purely periodic subfamily
$\hat{\Pi}$ ($\delta = T_s$). -/
def isPeriodic (π : SamplingPolicy) : Prop :=
  π.offset = π.Ts

/-- Definitional characterization of `SamplingPolicy.isPeriodic`. -/
theorem isPeriodic_def (π : SamplingPolicy) : π.isPeriodic ↔ π.offset = π.Ts :=
  Iff.rfl

/-- Any purely periodic policy satisfies `isPeriodic`. -/
theorem isPeriodic_periodic (Ts : ℝ) (hTs : 0 < Ts) : (periodic Ts hTs).isPeriodic :=
  rfl

/-- Any policy satisfying `isPeriodic` equals `SamplingPolicy.periodic`. -/
theorem eq_periodic_of_isPeriodic {π : SamplingPolicy} (h : π.isPeriodic) :
    π = periodic π.Ts π.ts_pos := by
  rw [isPeriodic_def] at h
  ext <;> simp [h]

/-- The $k$-th sampling instant $k T_s + \delta$ ($k \in \mathbb{N}$) under policy $\pi$. -/
def sampleTime (π : SamplingPolicy) (k : ℕ) : ℝ :=
  (k : ℝ) * π.Ts + π.offset

/-- Definitional expansion of `SamplingPolicy.sampleTime`. -/
theorem sampleTime_def (π : SamplingPolicy) (k : ℕ) :
    π.sampleTime k = (k : ℝ) * π.Ts + π.offset :=
  rfl

@[simp]
theorem sampleTime_zero (π : SamplingPolicy) : π.sampleTime 0 = π.offset := by
  simp [sampleTime_def]

@[simp]
theorem sampleTime_succ (π : SamplingPolicy) (k : ℕ) :
    π.sampleTime (k + 1) = π.sampleTime k + π.Ts := by
  simp [sampleTime_def]
  ring

@[simp]
theorem sampleTime_periodic (Ts : ℝ) (hTs : 0 < Ts) (k : ℕ) :
    (periodic Ts hTs).sampleTime k = ((k + 1 : ℕ) : ℝ) * Ts := by
  simp [sampleTime_def]
  ring

/-- Sample times increase strictly with the sample index $k$. -/
theorem sampleTime_strictMono (π : SamplingPolicy) : StrictMono π.sampleTime := by
  intro m n hmn
  simp only [sampleTime_def]
  gcongr
  exact π.ts_pos

/-- Every sampling instant is strictly positive. -/
theorem sampleTime_pos (π : SamplingPolicy) (k : ℕ) : 0 < π.sampleTime k := by
  have hle : π.sampleTime 0 ≤ π.sampleTime k := π.sampleTime_strictMono.monotone (Nat.zero_le k)
  rw [sampleTime_zero] at hle
  exact lt_of_lt_of_le π.offset_pos hle

/-- Sample times diverge to $+\infty$ as $k \to \infty$. -/
theorem tendsto_sampleTime_atTop (π : SamplingPolicy) :
    Tendsto π.sampleTime atTop atTop := by
  have hfn : π.sampleTime = fun k : ℕ ↦ (k : ℝ) * π.Ts + π.offset := rfl
  rw [hfn]
  exact (tendsto_natCast_atTop_atTop.atTop_mul_const π.ts_pos).atTop_add tendsto_const_nhds

end SamplingPolicy

/-- Physical power and delay parameters of an edge-computing feedback monitoring system. -/
@[ext]
structure FeedbackSystemParams where
  /-- Idle power $P_0 > 0$ consumed in idle mode. -/
  idlePower : ℝ
  /-- Communication power $P_c > P_0$ consumed during transmission and reception. -/
  commPower : ℝ
  /-- One-way communication delay $\tau_c > 0$. -/
  commDelay : ℝ
  /-- Processing delay $\tau_s \ge 0$ of the successful sample at the back-end. -/
  procDelay : ℝ
  /-- Positivity of idle power. -/
  idlePower_pos : 0 < idlePower
  /-- Communication power strictly exceeds idle power. -/
  idlePower_lt_commPower : idlePower < commPower
  /-- Positivity of one-way communication delay. -/
  commDelay_pos : 0 < commDelay
  /-- Nonnegativity of processing delay. -/
  procDelay_nonneg : 0 ≤ procDelay

namespace FeedbackSystemParams

/-- Sample weight $\alpha = \tau_c (P_c - P_0)$ in the energy penalty objective. -/
def sampleWeight (sys : FeedbackSystemParams) : ℝ :=
  sys.commDelay * (sys.commPower - sys.idlePower)

/-- Definitional expansion of `FeedbackSystemParams.sampleWeight`. -/
theorem sampleWeight_def (sys : FeedbackSystemParams) :
    sys.sampleWeight = sys.commDelay * (sys.commPower - sys.idlePower) :=
  rfl

/-- Wait-time weight $\beta = P_0$ in the energy penalty objective. -/
def waitWeight (sys : FeedbackSystemParams) : ℝ :=
  sys.idlePower

/-- Definitional expansion of `FeedbackSystemParams.waitWeight`. -/
theorem waitWeight_def (sys : FeedbackSystemParams) :
    sys.waitWeight = sys.idlePower :=
  rfl

/-- Positivity of communication power $P_c$. -/
theorem commPower_pos (sys : FeedbackSystemParams) : 0 < sys.commPower :=
  lt_trans sys.idlePower_pos sys.idlePower_lt_commPower

/-- Positivity of the sample weight $\alpha = \tau_c (P_c - P_0)$. -/
theorem sampleWeight_pos (sys : FeedbackSystemParams) : 0 < sys.sampleWeight :=
  mul_pos sys.commDelay_pos (sub_pos.mpr sys.idlePower_lt_commPower)

/-- Positivity of the wait weight $\beta = P_0$. -/
theorem waitWeight_pos (sys : FeedbackSystemParams) : 0 < sys.waitWeight :=
  sys.idlePower_pos

end FeedbackSystemParams

/-! ### Pathwise Observables and Energy Objectives -/

/-- Number of samples $\mathcal{S}(t)$ taken in a monitoring cycle with TTE $t \in \mathbb{R}$
under sampling policy $\pi$, counting both discarded samples and the successful sample. -/
noncomputable def sampleCount (π : SamplingPolicy) (t : ℝ) : ℕ :=
  Int.toNat ⌈(t - π.offset) / π.Ts⌉ + 1

/-- Definitional expansion of `sampleCount`. -/
theorem sampleCount_def (π : SamplingPolicy) (t : ℝ) :
    sampleCount π t = Int.toNat ⌈(t - π.offset) / π.Ts⌉ + 1 :=
  rfl

/-- Wait time $\mathcal{W}(t)$ from event occurrence at $t$ until the next sample under policy
$\pi$. -/
noncomputable def waitTime (π : SamplingPolicy) (t : ℝ) : ℝ :=
  ((sampleCount π t - 1 : ℕ) : ℝ) * π.Ts + π.offset - t

/-- Definitional expansion of `waitTime`. -/
theorem waitTime_def (π : SamplingPolicy) (t : ℝ) :
    waitTime π t = ((sampleCount π t - 1 : ℕ) : ℝ) * π.Ts + π.offset - t :=
  rfl

@[simp]
theorem waitTime_eq_sampleTime_sub (π : SamplingPolicy) (t : ℝ) :
    waitTime π t = π.sampleTime (sampleCount π t - 1) - t := by
  rw [waitTime_def, SamplingPolicy.sampleTime_def]

/-- Total idle time $\mathcal{T}_0(t) = t + \mathcal{W}(t) + \tau_s - (\mathcal{S}(t) - 1)\tau_c$
in a monitoring cycle with TTE $t$. -/
noncomputable def idleTime (sys : FeedbackSystemParams) (π : SamplingPolicy) (t : ℝ) : ℝ :=
  t + waitTime π t + sys.procDelay - ((sampleCount π t - 1 : ℕ) : ℝ) * sys.commDelay

/-- Definitional expansion of `idleTime`. -/
theorem idleTime_def (sys : FeedbackSystemParams) (π : SamplingPolicy) (t : ℝ) :
    idleTime sys π t =
      t + waitTime π t + sys.procDelay - ((sampleCount π t - 1 : ℕ) : ℝ) * sys.commDelay :=
  rfl

/-- Total energy $\mathrm{E}(t) = (\mathcal{S}(t) + 1)\tau_c P_c + \mathcal{T}_0(t) P_0$
consumed to detect an event with TTE $t$. -/
noncomputable def cycleEnergy (sys : FeedbackSystemParams) (π : SamplingPolicy) (t : ℝ) : ℝ :=
  ((sampleCount π t + 1 : ℕ) : ℝ) * sys.commDelay * sys.commPower +
    idleTime sys π t * sys.idlePower

/-- Definitional expansion of `cycleEnergy`. -/
theorem cycleEnergy_def (sys : FeedbackSystemParams) (π : SamplingPolicy) (t : ℝ) :
    cycleEnergy sys π t =
      ((sampleCount π t + 1 : ℕ) : ℝ) * sys.commDelay * sys.commPower +
        idleTime sys π t * sys.idlePower :=
  rfl

/-- Weighted energy penalty $\mathcal{E}(\pi) = \alpha \mathbb{E}[\mathcal{S}] +
\beta \mathbb{E}[\mathcal{W}]$ for weights $\alpha, \beta \in \mathbb{R}$. -/
noncomputable def energyPenalty (α β : ℝ) (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] (T : Ω → ℝ) (P : Measure Ω) : ℝ :=
  α * (∫ ω, (sampleCount π (T ω) : ℝ) ∂P) + β * (∫ ω, waitTime π (T ω) ∂P)

/-- Definitional expansion of `energyPenalty`. -/
theorem energyPenalty_def (α β : ℝ) (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] (T : Ω → ℝ) (P : Measure Ω) :
    energyPenalty α β π T P =
      α * (∫ ω, (sampleCount π (T ω) : ℝ) ∂P) + β * (∫ ω, waitTime π (T ω) ∂P) :=
  rfl

/-- System energy penalty $\mathcal{E}(\pi)$ evaluated at the physical system weights
$\alpha = \tau_c (P_c - P_0)$ and $\beta = P_0$. -/
noncomputable def systemEnergyPenalty (sys : FeedbackSystemParams) (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] (T : Ω → ℝ) (P : Measure Ω) : ℝ :=
  energyPenalty sys.sampleWeight sys.waitWeight π T P

/-- Definitional expansion of `systemEnergyPenalty`. -/
theorem systemEnergyPenalty_def (sys : FeedbackSystemParams) (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] (T : Ω → ℝ) (P : Measure Ω) :
    systemEnergyPenalty sys π T P = energyPenalty sys.sampleWeight sys.waitWeight π T P :=
  rfl

/-- Expected total energy $\mathbb{E}[\mathrm{E}]$ consumed over a monitoring cycle. -/
noncomputable def expectedCycleEnergy (sys : FeedbackSystemParams) (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] (T : Ω → ℝ) (P : Measure Ω) : ℝ :=
  ∫ ω, cycleEnergy sys π (T ω) ∂P

/-- Definitional expansion of `expectedCycleEnergy`. -/
theorem expectedCycleEnergy_def (sys : FeedbackSystemParams) (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] (T : Ω → ℝ) (P : Measure Ω) :
    expectedCycleEnergy sys π T P = ∫ ω, cycleEnergy sys π (T ω) ∂P :=
  rfl

/-! ### Pathwise Bounds, Characterizations, and Measurability -/

/-- Every monitoring cycle draws at least one sample. -/
theorem sampleCount_pos (π : SamplingPolicy) (t : ℝ) : 0 < sampleCount π t := by
  rw [sampleCount_def]
  exact Nat.succ_pos _

/-- Upper-bound characterization of `sampleCount` for $k \ge 1$. -/
theorem sampleCount_le_iff (π : SamplingPolicy) (t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    sampleCount π t ≤ k ↔ t ≤ ((k - 1 : ℕ) : ℝ) * π.Ts + π.offset := by
  rw [sampleCount_def]
  have h1 : Int.toNat ⌈(t - π.offset) / π.Ts⌉ + 1 ≤ k ↔
      Int.toNat ⌈(t - π.offset) / π.Ts⌉ ≤ k - 1 := by omega
  rw [h1, Int.toNat_le, Int.ceil_le, Int.cast_natCast, div_le_iff₀ π.ts_pos, sub_le_iff_le_add]

/-- Strict lower-bound characterization of `sampleCount` for $k \ge 1$. -/
theorem lt_sampleCount_iff (π : SamplingPolicy) (t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    k < sampleCount π t ↔ ((k - 1 : ℕ) : ℝ) * π.Ts + π.offset < t := by
  rw [← not_le, sampleCount_le_iff π t hk, not_le]

/-- Single-sample characterization: $\mathcal{S}(t) = 1 \iff t \le \delta$. -/
theorem sampleCount_eq_one_iff (π : SamplingPolicy) (t : ℝ) :
    sampleCount π t = 1 ↔ t ≤ π.offset := by
  have hpos := sampleCount_pos π t
  have hle : sampleCount π t = 1 ↔ sampleCount π t ≤ 1 := by omega
  simpa using hle.trans (sampleCount_le_iff π t le_rfl)

@[simp]
theorem sampleCount_of_le_offset (π : SamplingPolicy) {t : ℝ} (ht : t ≤ π.offset) :
    sampleCount π t = 1 :=
  (sampleCount_eq_one_iff π t).2 ht

/-- Explicit wait time when the event occurs at or before the initial offset ($t \le \delta$). -/
theorem waitTime_of_le_offset (π : SamplingPolicy) {t : ℝ} (ht : t ≤ π.offset) :
    waitTime π t = π.offset - t := by
  rw [waitTime_def, sampleCount_of_le_offset π ht]
  simp

/-- Exact sample-count characterization for $k \ge 2$:
$\mathcal{S}(t) = k \iff (k - 2) T_s + \delta < t \le (k - 1) T_s + \delta$. -/
theorem sampleCount_eq_iff (π : SamplingPolicy) (t : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    sampleCount π t = k ↔
      ((k - 2 : ℕ) : ℝ) * π.Ts + π.offset < t ∧ t ≤ ((k - 1 : ℕ) : ℝ) * π.Ts + π.offset := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hk2 : 1 ≤ k := by omega
  have hnat : sampleCount π t = k ↔ k - 1 < sampleCount π t ∧ sampleCount π t ≤ k := by omega
  rw [hnat, lt_sampleCount_iff π t hk1, sampleCount_le_iff π t hk2]
  have hsub : k - 1 - 1 = k - 2 := by omega
  rw [hsub]

/-- Exact sample-count characterization under a purely periodic policy ($\delta = T_s$) for $t > 0$
and $k \ge 1$. -/
theorem sampleCount_periodic_eq_iff (Ts : ℝ) (hTs : 0 < Ts) {t : ℝ} (ht : 0 < t)
    {k : ℕ} (hk : 1 ≤ k) :
    sampleCount (SamplingPolicy.periodic Ts hTs) t = k ↔
      ((k - 1 : ℕ) : ℝ) * Ts < t ∧ t ≤ (k : ℝ) * Ts := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [sampleCount_eq_one_iff]
    simp [ht]
  · rw [sampleCount_eq_iff _ _ hk2]
    have h1 : ((k - 2 : ℕ) : ℝ) + 1 = ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k - 2 + 1 = k - 1)
    have h2 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast (by omega : k - 1 + 1 = k)
    simp only [SamplingPolicy.periodic_Ts, SamplingPolicy.periodic_offset]
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨?_, ?_⟩
      · calc ((k - 1 : ℕ) : ℝ) * Ts = (((k - 2 : ℕ) : ℝ) + 1) * Ts := by rw [h1]
          _ = ((k - 2 : ℕ) : ℝ) * Ts + Ts := by ring
          _ < t := ha
      · calc t ≤ ((k - 1 : ℕ) : ℝ) * Ts + Ts := hb
          _ = (((k - 1 : ℕ) : ℝ) + 1) * Ts := by ring
          _ = (k : ℝ) * Ts := by rw [h2]
    · rintro ⟨ha, hb⟩
      refine ⟨?_, ?_⟩
      · calc ((k - 2 : ℕ) : ℝ) * Ts + Ts = (((k - 2 : ℕ) : ℝ) + 1) * Ts := by ring
          _ = ((k - 1 : ℕ) : ℝ) * Ts := by rw [h1]
          _ < t := ha
      · calc t ≤ (k : ℝ) * Ts := hb
          _ = (((k - 1 : ℕ) : ℝ) + 1) * Ts := by rw [h2]
          _ = ((k - 1 : ℕ) : ℝ) * Ts + Ts := by ring

/-- Wait time is always nonnegative. -/
theorem waitTime_nonneg (π : SamplingPolicy) (t : ℝ) : 0 ≤ waitTime π t := by
  rw [waitTime_def]
  have hle := (sampleCount_le_iff π t (sampleCount_pos π t)).1 le_rfl
  linarith

/-- Whenever the event occurs strictly after the initial offset ($\delta < t$), the wait time is
strictly less than the sampling interval $T_s$. -/
theorem waitTime_lt_Ts_of_offset_lt (π : SamplingPolicy) {t : ℝ} (ht : π.offset < t) :
    waitTime π t < π.Ts := by
  have hne : sampleCount π t ≠ 1 := fun h ↦ ht.not_ge ((sampleCount_eq_one_iff π t).1 h)
  have hk2 : 2 ≤ sampleCount π t := by
    have := sampleCount_pos π t
    omega
  obtain ⟨hlt, _⟩ := (sampleCount_eq_iff π t hk2).1 rfl
  rw [waitTime_def]
  have h1 : ((sampleCount π t - 1 : ℕ) : ℝ) = ((sampleCount π t - 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : sampleCount π t - 1 = sampleCount π t - 2 + 1)
  rw [h1]
  linarith

/-- Whenever the event occurs strictly after the initial offset ($\delta < t$), the wait time is at
most the sampling interval $T_s$. -/
theorem waitTime_le_Ts_of_offset_lt (π : SamplingPolicy) {t : ℝ} (ht : π.offset < t) :
    waitTime π t ≤ π.Ts :=
  (waitTime_lt_Ts_of_offset_lt π ht).le

/-- For any nonnegative TTE $t \ge 0$, the wait time is bounded above by the initial offset
$\delta$. -/
theorem waitTime_le_offset_of_nonneg (π : SamplingPolicy) {t : ℝ} (ht : 0 ≤ t) :
    waitTime π t ≤ π.offset := by
  by_cases ht_off : t ≤ π.offset
  · rw [waitTime_of_le_offset π ht_off]
    linarith
  · exact (waitTime_le_Ts_of_offset_lt π (lt_of_not_ge ht_off)).trans π.ts_le_offset

/-- Algebraic decomposition of cycle energy into sample penalty, wait penalty, and TTE-dependent
offset terms. -/
theorem cycleEnergy_eq (sys : FeedbackSystemParams) (π : SamplingPolicy) (t : ℝ) :
    cycleEnergy sys π t =
      (sampleCount π t : ℝ) * sys.sampleWeight + waitTime π t * sys.waitWeight +
        (t + sys.commDelay + sys.procDelay) * sys.idlePower + sys.commDelay * sys.commPower := by
  rw [cycleEnergy_def, idleTime_def, FeedbackSystemParams.sampleWeight_def,
    FeedbackSystemParams.waitWeight_def]
  have hpos := sampleCount_pos π t
  have hm : ((sampleCount π t - 1 : ℕ) : ℝ) = (sampleCount π t : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  have hp : ((sampleCount π t + 1 : ℕ) : ℝ) = (sampleCount π t : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
  rw [hm, hp]
  ring

/-- Measurability of the pathwise sample count `sampleCount π`. -/
@[fun_prop]
theorem measurable_sampleCount (π : SamplingPolicy) : Measurable (sampleCount π) := by
  unfold sampleCount
  have htoNat : Measurable Int.toNat := Measurable.of_discrete
  exact (htoNat.comp (Int.measurable_ceil.comp ((measurable_id.sub_const _).div_const _))).add_const
    1

/-- Measurability of the pathwise wait time `waitTime π`. -/
@[fun_prop]
theorem measurable_waitTime (π : SamplingPolicy) : Measurable (waitTime π) := by
  unfold waitTime
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  exact (((hcast.comp ((measurable_sampleCount π).sub_const 1)).mul_const
    π.Ts).add_const π.offset).sub measurable_id

/-- Measurability of the pathwise idle time `idleTime sys π`. -/
@[fun_prop]
theorem measurable_idleTime (sys : FeedbackSystemParams) (π : SamplingPolicy) :
    Measurable (idleTime sys π) := by
  unfold idleTime
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  exact ((measurable_id.add (measurable_waitTime π)).add_const sys.procDelay).sub
    ((hcast.comp ((measurable_sampleCount π).sub_const 1)).mul_const sys.commDelay)

/-- Measurability of the pathwise cycle energy `cycleEnergy sys π`. -/
@[fun_prop]
theorem measurable_cycleEnergy (sys : FeedbackSystemParams) (π : SamplingPolicy) :
    Measurable (cycleEnergy sys π) := by
  unfold cycleEnergy
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  exact (((hcast.comp ((measurable_sampleCount π).add_const 1)).mul_const
    sys.commDelay).mul_const sys.commPower).add
    ((measurable_idleTime sys π).mul_const sys.idlePower)

/-- Integrability of the wait time $\mathcal{W} = \mathrm{waitTime}\,\pi \circ T$ whenever the TTE
law is supported on $(0, \infty)$. -/
theorem integrable_waitTime_of_ae_pos (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T μ P) (hTpos : ∀ᵐ x ∂μ, 0 < x) :
    Integrable (fun ω ↦ waitTime π (T ω)) P := by
  have hPpos : ∀ᵐ ω ∂P, 0 < T ω := ae_of_ae_map hT.aemeasurable (hT.map_eq ▸ hTpos)
  refine Integrable.of_bound
    ((measurable_waitTime π).comp_aemeasurable hT.aemeasurable).aestronglyMeasurable
    π.offset ?_
  filter_upwards [hPpos] with ω hω
  rw [Real.norm_of_nonneg (waitTime_nonneg π (T ω))]
  exact waitTime_le_offset_of_nonneg π hω.le

/-- Decomposition of expected cycle energy into `systemEnergyPenalty` plus terms affine in
$\mathbb{E}[\mathcal{T}]$. -/
theorem expectedCycleEnergy_eq (sys : FeedbackSystemParams) (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : Integrable T P)
    (hS : Integrable (fun ω ↦ (sampleCount π (T ω) : ℝ)) P)
    (hW : Integrable (fun ω ↦ waitTime π (T ω)) P) :
    expectedCycleEnergy sys π T P =
      systemEnergyPenalty sys π T P +
        ((∫ ω, T ω ∂P) + sys.commDelay + sys.procDelay) * sys.idlePower +
        sys.commDelay * sys.commPower := by
  rw [expectedCycleEnergy_def, systemEnergyPenalty_def, energyPenalty_def]
  simp_rw [cycleEnergy_eq sys π]
  have h1 : Integrable (fun ω ↦ (sampleCount π (T ω) : ℝ) * sys.sampleWeight) P :=
    hS.mul_const sys.sampleWeight
  have h2 : Integrable (fun ω ↦ waitTime π (T ω) * sys.waitWeight) P :=
    hW.mul_const sys.waitWeight
  have hTc : Integrable (fun ω ↦ T ω + sys.commDelay) P := hT.add (integrable_const _)
  have hTcp : Integrable (fun ω ↦ T ω + sys.commDelay + sys.procDelay) P :=
    hTc.add (integrable_const _)
  have h3 : Integrable (fun ω ↦ (T ω + sys.commDelay + sys.procDelay) * sys.idlePower) P :=
    hTcp.mul_const sys.idlePower
  have h4 : Integrable (fun _ : Ω ↦ sys.commDelay * sys.commPower) P :=
    integrable_const _
  rw [integral_add _ h4, integral_add _ h3, integral_add h1 h2,
    integral_mul_const, integral_mul_const, integral_mul_const,
    integral_add hTc (integrable_const _), integral_add hT (integrable_const _)]
  · simp_rw [integral_const, probReal_univ, one_smul]
    ring
  · exact h1.add h2
  · exact (h1.add h2).add h3

/-- Integrability of `sampleCount π ∘ T` whenever `T` is integrable and supported on $(0, \infty)$.
-/
theorem integrable_sampleCount_of_integrable_of_ae_pos (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T μ P) (hTpos : ∀ᵐ x ∂μ, 0 < x)
    (hTint : Integrable T P) :
    Integrable (fun ω ↦ (sampleCount π (T ω) : ℝ)) P := by
  have hPpos : ∀ᵐ ω ∂P, 0 < T ω := ae_of_ae_map hT.aemeasurable (hT.map_eq ▸ hTpos)
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have haesm : AEStronglyMeasurable (fun ω ↦ (sampleCount π (T ω) : ℝ)) P :=
    ((hcast.comp (measurable_sampleCount π)).comp_aemeasurable
      hT.aemeasurable).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ T ω / π.Ts + 2) P :=
    (hTint.div_const π.Ts).add (integrable_const _)
  refine hdom.mono' haesm ?_
  filter_upwards [hPpos] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  by_cases hle : T ω ≤ π.offset
  · rw [sampleCount_of_le_offset π hle, Nat.cast_one]
    have : 0 ≤ T ω / π.Ts := div_nonneg hω.le π.ts_pos.le
    linarith
  · have hgt : π.offset < T ω := lt_of_not_ge hle
    have hnonneg : 0 ≤ (T ω - π.offset) / π.Ts :=
      div_nonneg (sub_nonneg.mpr hgt.le) π.ts_pos.le
    have hceil_lt : (⌈(T ω - π.offset) / π.Ts⌉ : ℝ) < (T ω - π.offset) / π.Ts + 1 :=
      Int.ceil_lt_add_one _
    have htoNat : ((Int.toNat ⌈(T ω - π.offset) / π.Ts⌉ : ℕ) : ℝ) =
        (⌈(T ω - π.offset) / π.Ts⌉ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.ceil_nonneg hnonneg)]
    have hdiv_le : (T ω - π.offset) / π.Ts ≤ T ω / π.Ts :=
      div_le_div_of_nonneg_right (sub_le_self _ π.offset_pos.le) π.ts_pos.le
    rw [sampleCount_def, Nat.cast_add, Nat.cast_one, htoNat]
    linarith

/-- Decomposition of expected cycle energy into `systemEnergyPenalty` plus terms affine in
$\mathbb{E}[\mathcal{T}]$ for a TTE random variable with positive law and finite mean. -/
theorem expectedCycleEnergy_eq_of_hasLaw (sys : FeedbackSystemParams) (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T μ P) (hTpos : ∀ᵐ x ∂μ, 0 < x)
    (hTint : Integrable T P) :
    expectedCycleEnergy sys π T P =
      systemEnergyPenalty sys π T P +
        ((∫ ω, T ω ∂P) + sys.commDelay + sys.procDelay) * sys.idlePower +
        sys.commDelay * sys.commPower :=
  expectedCycleEnergy_eq sys π hTint
    (integrable_sampleCount_of_integrable_of_ae_pos π hT hTpos hTint)
    (integrable_waitTime_of_ae_pos π hT hTpos)

/-! ### General TTE Distribution: Sample Count PMF, CCDF, and Expectation -/

private lemma probReal_preimage_eq {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} (hT : HasLaw T μ P)
    {s : Set ℝ} (hs : MeasurableSet s) :
    P.real (T ⁻¹' s) = μ.real s := by
  simp only [measureReal_def, ← hT.map_eq, Measure.map_apply_of_aemeasurable hT.aemeasurable hs]

/-- Probability of taking a single sample: $\mathbb{P}(\mathcal{S} = 1) = F_{\mathcal{T}}(\delta)$.
-/
theorem prob_sampleCount_eq_one (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T μ P) :
    P.real {ω | sampleCount π (T ω) = 1} = cdf μ π.offset := by
  have hset : {ω | sampleCount π (T ω) = 1} = T ⁻¹' Iic π.offset := by
    ext ω
    simp [sampleCount_eq_one_iff]
  rw [hset, ← Measure.cdf_map P T hT.aemeasurable π.offset, hT.map_eq]

/-- Probability of taking $k \ge 2$ samples:
$\mathbb{P}(\mathcal{S} = k) = F_{\mathcal{T}}((k - 1) T_s + \delta) -
F_{\mathcal{T}}((k - 2) T_s + \delta)$. -/
theorem prob_sampleCount_eq (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T μ P) {k : ℕ} (hk : 2 ≤ k) :
    P.real {ω | sampleCount π (T ω) = k} =
      cdf μ (((k - 1 : ℕ) : ℝ) * π.Ts + π.offset) -
        cdf μ (((k - 2 : ℕ) : ℝ) * π.Ts + π.offset) := by
  have hμ : IsProbabilityMeasure μ := hT.isProbabilityMeasure_iff.1 ‹_›
  have hset : {ω | sampleCount π (T ω) = k} =
      T ⁻¹' Ioc (((k - 2 : ℕ) : ℝ) * π.Ts + π.offset)
        (((k - 1 : ℕ) : ℝ) * π.Ts + π.offset) := by
    ext ω
    simp [sampleCount_eq_iff π _ hk]
  have hab : ((k - 2 : ℕ) : ℝ) * π.Ts + π.offset ≤ ((k - 1 : ℕ) : ℝ) * π.Ts + π.offset := by
    gcongr
    · exact π.ts_pos.le
    · omega
  rw [hset, probReal_preimage_eq hT measurableSet_Ioc]
  exact @Measure.measureReal_Ioc_eq_cdf_sub μ hμ _ _ hab

/-- Tail probability of sample count for $k \ge 1$:
$\mathbb{P}(\mathcal{S} > k) = 1 - F_{\mathcal{T}}((k - 1) T_s + \delta)$. -/
theorem prob_sampleCount_gt (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T μ P) {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | k < sampleCount π (T ω)} =
      1 - cdf μ (((k - 1 : ℕ) : ℝ) * π.Ts + π.offset) := by
  have hμ : IsProbabilityMeasure μ := hT.isProbabilityMeasure_iff.1 ‹_›
  have hset : {ω | k < sampleCount π (T ω)} =
      T ⁻¹' Ioi (((k - 1 : ℕ) : ℝ) * π.Ts + π.offset) := by
    ext ω
    simp [lt_sampleCount_iff π _ hk]
  rw [hset, probReal_preimage_eq hT measurableSet_Ioi]
  exact @Measure.measureReal_Ioi_eq_one_sub_cdf μ hμ _

private lemma ennreal_natCast_eq_one_add_tsum {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ≥0∞) =
      1 + ∑' k : ℕ, Set.indicator {m : ℕ | k + 1 < m} (fun _ ↦ (1 : ℝ≥0∞)) n := by
  have hfin : (∑' k : ℕ, Set.indicator {m : ℕ | k + 1 < m} (fun _ ↦ (1 : ℝ≥0∞)) n) =
      ∑ _k ∈ Finset.range (n - 1), (1 : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := Finset.range (n - 1))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Set.indicator_of_mem (show n ∈ {m : ℕ | k + 1 < m} by simp; omega)]
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [Set.indicator_of_notMem (show n ∉ {m : ℕ | k + 1 < m} by simp; omega)]
  rw [hfin, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← Nat.cast_one,
    ← Nat.cast_add, Nat.add_sub_cancel' hn]

private lemma lintegral_sampleCount_eq (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T μ P) :
    ∫⁻ ω, (sampleCount π (T ω) : ℝ≥0∞) ∂P =
      1 + ∑' k : ℕ, ENNReal.ofReal (1 - cdf μ ((k : ℝ) * π.Ts + π.offset)) := by
  have hfun : (fun ω ↦ (sampleCount π (T ω) : ℝ≥0∞)) =
      fun ω ↦ (1 : ℝ≥0∞) + ∑' k : ℕ,
        Set.indicator {ω' | k + 1 < sampleCount π (T ω')} (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    ext ω
    simpa [Set.indicator_apply] using
      ennreal_natCast_eq_one_add_tsum (sampleCount_pos π (T ω))
  have hset : ∀ k : ℕ,
      {ω | k + 1 < sampleCount π (T ω)} = T ⁻¹' Ioi ((k : ℝ) * π.Ts + π.offset) := by
    intro k
    ext ω
    simpa using lt_sampleCount_iff π (T ω) (k := k + 1) (by omega)
  have hnull : ∀ k : ℕ, NullMeasurableSet {ω | k + 1 < sampleCount π (T ω)} P := by
    intro k
    rw [hset k]
    exact hT.aemeasurable.nullMeasurable measurableSet_Ioi
  have hmeas : ∀ k : ℕ,
      AEMeasurable (Set.indicator {ω | k + 1 < sampleCount π (T ω)} (fun _ ↦ (1 : ℝ≥0∞))) P :=
    fun k ↦ measurable_const.aemeasurable.indicator₀ (hnull k)
  rw [hfun, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum hmeas]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_indicator₀ (hnull k), setLIntegral_one,
    ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
  have hp := prob_sampleCount_gt π hT (k := k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hp
  rw [hp]

/-- Integrability of `sampleCount π ∘ T` when the tail probabilities $1 - F_{\mathcal{T}}(k T_s +
\delta)$ are summable. -/
theorem integrable_sampleCount_of_summable_one_sub_cdf (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T μ P)
    (hsumm : Summable (fun k : ℕ ↦ 1 - cdf μ ((k : ℝ) * π.Ts + π.offset))) :
    Integrable (fun ω ↦ (sampleCount π (T ω) : ℝ)) P := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have haesm : AEStronglyMeasurable (fun ω ↦ (sampleCount π (T ω) : ℝ)) P :=
    ((hcast.comp (measurable_sampleCount π)).comp_aemeasurable
      hT.aemeasurable).aestronglyMeasurable
  refine ⟨haesm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all P fun ω ↦ Nat.cast_nonneg _)]
  simp only [ENNReal.ofReal_natCast]
  rw [lintegral_sampleCount_eq π hT,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ sub_nonneg.mpr (cdf_le_one μ _)) hsumm]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩

/-- General CCDF-series formula for the expected number of samples:
$\mathbb{E}[\mathcal{S}] = 1 + \sum_{k=0}^\infty (1 - F_{\mathcal{T}}(k T_s + \delta))$. -/
theorem integral_sampleCount_eq_tsum_one_sub_cdf (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T μ P)
    (hsumm : Summable (fun k : ℕ ↦ 1 - cdf μ ((k : ℝ) * π.Ts + π.offset))) :
    ∫ ω, (sampleCount π (T ω) : ℝ) ∂P =
      1 + ∑' k : ℕ, (1 - cdf μ ((k : ℝ) * π.Ts + π.offset)) := by
  have hint := integrable_sampleCount_of_summable_one_sub_cdf π hT hsumm
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun ω ↦ Nat.cast_nonneg _)
    hint.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [lintegral_sampleCount_eq π hT,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ sub_nonneg.mpr (cdf_le_one μ _)) hsumm,
    ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ sub_nonneg.mpr (cdf_le_one μ _))]

private lemma ennreal_tsum_tail_eq_tsum_succ_mul (d : ℕ → ℝ≥0∞) :
    (∑' m : ℕ, ∑' j : ℕ, d (m + j)) = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * d k := by
  let e1 : (Σ k : ℕ, Fin (k + 1)) ≃ {p : ℕ × ℕ // p.1 ≤ p.2} :=
    { toFun := fun ⟨k, m⟩ ↦ ⟨(m.1, k), Nat.lt_succ_iff.mp m.2⟩
      invFun := fun p ↦ ⟨p.1.2, ⟨p.1.1, Nat.lt_succ_iff.mpr p.2⟩⟩
      left_inv := fun ⟨_k, _m⟩ ↦ rfl
      right_inv := fun _p ↦ rfl }
  let e2 : {p : ℕ × ℕ // p.1 ≤ p.2} ≃ ℕ × ℕ :=
    { toFun := fun p ↦ (p.1.1, p.1.2 - p.1.1)
      invFun := fun q ↦ ⟨(q.1, q.1 + q.2), Nat.le_add_right q.1 q.2⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (Nat.add_sub_cancel' p.2))
      right_inv := fun q ↦ Prod.ext rfl (Nat.add_sub_cancel_left q.1 q.2) }
  calc
    (∑' m : ℕ, ∑' j : ℕ, d (m + j))
      = ∑' q : ℕ × ℕ, d (q.1 + q.2) := (tsum_prod' (f := fun q : ℕ × ℕ ↦ d (q.1 + q.2))).symm
    _ = ∑' p : {p : ℕ × ℕ // p.1 ≤ p.2}, d p.1.2 := by
        refine (e2.tsum_eq (fun q ↦ d (q.1 + q.2))).symm.trans (tsum_congr fun p ↦ ?_)
        dsimp [e2]
        rw [Nat.add_sub_cancel' p.2]
    _ = ∑' s : (Σ k : ℕ, Fin (k + 1)), d s.1 := (e1.tsum_eq (fun p ↦ d p.1.2)).symm
    _ = ∑' k : ℕ, ∑' _m : Fin (k + 1), d k :=
        tsum_sigma' (fun s : (Σ k : ℕ, Fin (k + 1)) ↦ d s.1)
    _ = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * d k := by
        refine tsum_congr fun k ↦ ?_
        rw [tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- General PMF-series formula for the expected number of samples under a purely periodic policy
($\delta = T_s$):
$\mathbb{E}[\mathcal{S}] = \sum_{k=1}^\infty k (F_{\mathcal{T}}(k T_s) -
F_{\mathcal{T}}((k - 1) T_s))$. -/
theorem integral_sampleCount_periodic_eq_tsum (Ts : ℝ) (hTs : 0 < Ts)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T μ P) (hTpos : ∀ᵐ x ∂μ, 0 < x) :
    ∫ ω, (sampleCount (SamplingPolicy.periodic Ts hTs) (T ω) : ℝ) ∂P =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) *
        (cdf μ (((k + 1 : ℕ) : ℝ) * Ts) - cdf μ ((k : ℝ) * Ts)) := by
  have hμ : IsProbabilityMeasure μ := hT.isProbabilityMeasure_iff.1 ‹_›
  let a : ℕ → ℝ := fun m ↦ 1 - cdf μ ((m : ℝ) * Ts)
  let d : ℕ → ℝ := fun k ↦ cdf μ (((k + 1 : ℕ) : ℝ) * Ts) - cdf μ ((k : ℝ) * Ts)
  have hd_nn : ∀ k : ℕ, 0 ≤ d k := fun k ↦
    sub_nonneg.mpr (monotone_cdf μ (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k)
      hTs.le))
  have ha0 : a 0 = 1 := by
    simp [a, @Measure.cdf_eq_zero_of_ae_lt μ hμ 0 hTpos]
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    have ht : Tendsto (fun m : ℕ ↦ cdf μ ((m : ℝ) * Ts)) atTop (𝓝 1) :=
      (tendsto_cdf_atTop μ).comp (tendsto_natCast_atTop_atTop.atTop_mul_const hTs)
    have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - cdf μ ((m : ℝ) * Ts)) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub ht
    simpa [a] using hsub
  have ha_tsum : ∀ m : ℕ, ENNReal.ofReal (a m) = ∑' j : ℕ, ENNReal.ofReal (d (m + j)) := by
    intro m
    have hsum : HasSum (fun j : ℕ ↦ d (m + j)) (a m) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ hd_nn (m + j))]
      have hpart : ∀ N : ℕ, (∑ j ∈ Finset.range N, d (m + j)) = a m - a (m + N) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          have hidx : m + (N + 1) = m + N + 1 := by omega
          dsimp only [a, d]
          rw [hidx]
          ring
      simp_rw [hpart]
      have hshift : Tendsto (fun N : ℕ ↦ a (m + N)) atTop (𝓝 0) :=
        ha_tendsto.comp (by simpa [add_comm] using tendsto_add_atTop_nat m)
      simpa using tendsto_const_nhds.sub hshift
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hd_nn (m + j)) hsum.summable, hsum.tsum_eq]
  have hlint : ∫⁻ ω, (sampleCount (SamplingPolicy.periodic Ts hTs) (T ω) : ℝ≥0∞) ∂P =
      ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * d k) := by
    rw [lintegral_sampleCount_eq (SamplingPolicy.periodic Ts hTs) hT]
    simp only [SamplingPolicy.periodic_Ts, SamplingPolicy.periodic_offset]
    have hshift_eq : (1 + ∑' k : ℕ, ENNReal.ofReal (1 - cdf μ ((k : ℝ) * Ts + Ts))) =
        ∑' m : ℕ, ENNReal.ofReal (a m) := by
      let f : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (a m)
      have hmono : Monotone (fun N : ℕ ↦ ∑ m ∈ Finset.range N, f m) :=
        fun _ _ h ↦ Finset.sum_le_sum_of_subset (Finset.range_mono h)
      have hiSup : (∑' m : ℕ, f m) = ⨆ N : ℕ, ∑ m ∈ Finset.range (N + 1), f m := by
        rw [ENNReal.tsum_eq_iSup_nat]
        exact le_antisymm
          (iSup_le fun N ↦ le_iSup_of_le N (hmono (Nat.le_succ N)))
          (iSup_le fun N ↦ le_iSup (fun M ↦ ∑ m ∈ Finset.range M, f m) (N + 1))
      have hsplit : (⨆ N : ℕ, ∑ m ∈ Finset.range (N + 1), f m) =
          f 0 + ∑' k : ℕ, f (k + 1) := by
        simp_rw [Finset.sum_range_succ']
        rw [← ENNReal.iSup_add, ← ENNReal.tsum_eq_iSup_nat, add_comm]
      change (1 + ∑' k : ℕ, ENNReal.ofReal (1 - cdf μ ((k : ℝ) * Ts + Ts))) = ∑' m : ℕ, f m
      rw [hiSup, hsplit]
      have hf0 : f 0 = 1 := by
        dsimp only [f]
        rw [ha0, ENNReal.ofReal_one]
      rw [hf0]
      congr 1
      refine tsum_congr fun k ↦ ?_
      dsimp only [f, a]
      push_cast
      ring_nf
    rw [hshift_eq]
    simp_rw [ha_tsum]
    rw [ennreal_tsum_tail_eq_tsum_succ_mul (fun k ↦ ENNReal.ofReal (d k))]
    refine tsum_congr fun k ↦ ?_
    rw [← ENNReal.ofReal_natCast (k + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  let g : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) * d k
  have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hd_nn k)
  by_cases hsumm : Summable g
  · have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
    have haesm : AEStronglyMeasurable
        (fun ω ↦ (sampleCount (SamplingPolicy.periodic Ts hTs) (T ω) : ℝ)) P :=
      ((hcast.comp
        (measurable_sampleCount (SamplingPolicy.periodic Ts hTs))).comp_aemeasurable
        hT.aemeasurable).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun ω ↦ Nat.cast_nonneg _) haesm]
    simp only [ENNReal.ofReal_natCast]
    rw [hlint, ← ENNReal.ofReal_tsum_of_nonneg hg_nn hsumm,
      ENNReal.toReal_ofReal (tsum_nonneg hg_nn)]
  · have htop : (∑' k : ℕ, ENNReal.ofReal (g k)) = ⊤ := by
      by_contra hne
      have hne' : (∑' k : ℕ, ((g k).toNNReal : ℝ≥0∞)) ≠ ⊤ := hne
      have hnn := (ENNReal.tsum_coe_ne_top_iff_summable (f := fun k ↦ (g k).toNNReal)).1 hne'
      have hfn_eq : (fun k : ℕ ↦ ((g k).toNNReal : ℝ)) = g :=
        funext fun k ↦ Real.coe_toNNReal (g k) (hg_nn k)
      exact hsumm (hfn_eq ▸ NNReal.summable_coe.2 hnn)
    have hnot_int :
        ¬ Integrable (fun ω ↦ (sampleCount (SamplingPolicy.periodic Ts hTs) (T ω) : ℝ)) P := by
      intro hint
      have hfin := hint.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all P fun ω ↦ Nat.cast_nonneg _)] at hfin
      simp only [ENNReal.ofReal_natCast] at hfin
      rw [hlint, htop] at hfin
      exact lt_irrefl ⊤ hfin
    rw [integral_undef hnot_int, tsum_eq_zero_of_not_summable hsumm]

/-! ### General TTE Distribution: Wait-Time CDF and Expectation -/

private lemma cdf_map_waitTime_eq (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T μ P) (w : ℝ) :
    cdf (P.map (fun ω ↦ waitTime π (T ω))) w = μ.real {t | waitTime π t ≤ w} := by
  have hW : AEMeasurable (fun ω ↦ waitTime π (T ω)) P :=
    (measurable_waitTime π).comp_aemeasurable hT.aemeasurable
  rw [Measure.cdf_map P _ hW w]
  exact probReal_preimage_eq hT ((measurable_waitTime π) measurableSet_Iic)

private lemma waitTime_le_iff_exists (π : SamplingPolicy) (t w : ℝ) :
    waitTime π t ≤ w ↔
      ∃ k : ℕ, (k : ℝ) * π.Ts + π.offset - w ≤ t ∧ t ≤ (k : ℝ) * π.Ts + π.offset := by
  constructor
  · intro hw
    refine ⟨sampleCount π t - 1, ?_, ?_⟩
    · rw [waitTime_def] at hw
      linarith
    · exact (sampleCount_le_iff π t (sampleCount_pos π t)).1 le_rfl
  · rintro ⟨k, hlo, hhi⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [CharP.cast_eq_zero, zero_mul, zero_add] at hlo hhi
      rw [waitTime_of_le_offset π hhi]
      linarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      by_cases hprev : t ≤ (m : ℝ) * π.Ts + π.offset
      · have hle : sampleCount π t ≤ m + 1 :=
          (sampleCount_le_iff π t (Nat.succ_pos m)).2 hprev
        have hcast : ((sampleCount π t - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (by omega : sampleCount π t - 1 ≤ m)
        rw [waitTime_def]
        have hts : ((sampleCount π t - 1 : ℕ) : ℝ) * π.Ts + π.offset - t ≤
            (m : ℝ) * π.Ts + π.offset - t := by
          gcongr
          exact π.ts_pos.le
        have hstep : (m : ℝ) * π.Ts + π.offset ≤ ((m + 1 : ℕ) : ℝ) * π.Ts + π.offset := by
          gcongr
          · exact π.ts_pos.le
          · omega
        linarith
      · have hgt : m + 1 < sampleCount π t :=
          (lt_sampleCount_iff π t (Nat.succ_pos m)).2 (lt_of_not_ge hprev)
        have hle : sampleCount π t ≤ m + 2 :=
          (sampleCount_le_iff π t (by omega)).2 hhi
        have heq : sampleCount π t = m + 2 := by omega
        rw [waitTime_def, heq]
        have hsub : ((m + 2 - 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by norm_num
        rw [hsub]
        linarith

/-- Cumulative distribution function of the wait time $\mathcal{W}$ for $0 \le w \le T_s$:
$F_{\mathcal{W}}(w) = \sum_{k=0}^\infty \big(F_{\mathcal{T}}(k T_s + \delta) -
F_{\mathcal{T}}(k T_s + \delta - w)\big)$. -/
theorem cdf_waitTime_eq_of_le_Ts (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T μ P) [NullSingletonClass μ] (hTpos : ∀ᵐ x ∂μ, 0 < x)
    {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ π.Ts) :
    cdf (P.map (fun ω ↦ waitTime π (T ω))) w =
      ∑' k : ℕ, (cdf μ ((k : ℝ) * π.Ts + π.offset) -
        cdf μ ((k : ℝ) * π.Ts + π.offset - w)) := by
  have hμ : IsProbabilityMeasure μ := hT.isProbabilityMeasure_iff.1 ‹_›
  rw [cdf_map_waitTime_eq π hT w]
  let I : ℕ → Set ℝ := fun k ↦
    Ioc ((k : ℝ) * π.Ts + π.offset - w) ((k : ℝ) * π.Ts + π.offset)
  have hdisj : Pairwise fun j k ↦ Disjoint (I j) (I k) := by
    intro j k hjk
    wlog hjkl : j < k generalizing j k with H
    · exact (H (j := k) (k := j) hjk.symm (lt_of_le_of_ne (not_lt.mp hjkl) hjk.symm)).symm
    refine Ioc_disjoint_Ioc_of_le ?_
    have hk1 : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjkl
    calc (j : ℝ) * π.Ts + π.offset
        = ((j + 1 : ℕ) : ℝ) * π.Ts + π.offset - π.Ts := by push_cast; ring
      _ ≤ (k : ℝ) * π.Ts + π.offset - w := by
        gcongr
        exact π.ts_pos.le
  have hae : ({t : ℝ | waitTime π t ≤ w} : Set ℝ) =ᵐ[μ] ⋃ k : ℕ, I k := by
    refine measure_symmDiff_eq_zero_iff.mp ?_
    have hnull_nonpos : μ {t : ℝ | ¬ (0 < t)} = 0 := ae_iff.1 hTpos
    have hnull_pts : μ (⋃ k : ℕ, {(k : ℝ) * π.Ts + π.offset - w}) = 0 :=
      measure_iUnion_null fun k ↦ measure_singleton _
    refine measure_mono_null (t := {t : ℝ | ¬ (0 < t)} ∪
        ⋃ k : ℕ, {(k : ℝ) * π.Ts + π.offset - w}) ?_ (measure_union_null hnull_nonpos hnull_pts)
    intro t ht
    rw [mem_symmDiff] at ht
    by_cases ht0 : 0 < t
    · right
      rw [mem_iUnion]
      rcases ht with ⟨htW, htU⟩ | ⟨htU, htW⟩
      · obtain ⟨k, hlo, hhi⟩ := (waitTime_le_iff_exists π t w).1 htW
        refine ⟨k, mem_singleton_iff.2 ?_⟩
        by_contra hne
        exact htU (mem_iUnion.2 ⟨k, lt_of_le_of_ne hlo (Ne.symm hne), hhi⟩)
      · rw [mem_iUnion] at htU
        obtain ⟨k, hlo, hhi⟩ := htU
        exact False.elim (htW ((waitTime_le_iff_exists π t w).2 ⟨k, hlo.le, hhi⟩))
    · exact Or.inl ht0
  have hmeas_union : μ {t : ℝ | waitTime π t ≤ w} = ∑' k : ℕ, μ (I k) := by
    rw [measure_congr hae, measure_iUnion hdisj (fun k ↦ measurableSet_Ioc)]
  have hreal : μ.real {t : ℝ | waitTime π t ≤ w} = ∑' k : ℕ, μ.real (I k) := by
    have hne : ∀ k : ℕ, μ (I k) ≠ ⊤ := fun k ↦
      ne_top_of_le_ne_top (by rw [hμ.measure_univ]; exact ENNReal.one_ne_top)
        (measure_mono (subset_univ (I k)))
    rw [measureReal_def, hmeas_union, ENNReal.tsum_toReal_eq hne]
    rfl
  rw [hreal]
  refine tsum_congr fun k ↦ ?_
  exact @Measure.measureReal_Ioc_eq_cdf_sub μ hμ _ _ (by linarith)

/-- Cumulative distribution function of the wait time $\mathcal{W}$ for $T_s < w \le \delta$:
$F_{\mathcal{W}}(w) = 1 - F_{\mathcal{T}}(\delta - w)$. -/
theorem cdf_waitTime_eq_of_Ts_lt_le_offset (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T μ P) [NullSingletonClass μ] (hTpos : ∀ᵐ x ∂μ, 0 < x)
    {w : ℝ} (hw1 : π.Ts < w) (hw2 : w ≤ π.offset) :
    cdf (P.map (fun ω ↦ waitTime π (T ω))) w = 1 - cdf μ (π.offset - w) := by
  have hμ : IsProbabilityMeasure μ := hT.isProbabilityMeasure_iff.1 ‹_›
  have hnonneg : 0 ≤ π.offset - w := sub_nonneg.mpr hw2
  rw [cdf_map_waitTime_eq π hT w]
  have hae : ({t : ℝ | waitTime π t ≤ w} : Set ℝ) =ᵐ[μ] Ioi (π.offset - w) := by
    refine measure_symmDiff_eq_zero_iff.mp ?_
    refine measure_mono_null (t := {t : ℝ | ¬ (0 < t)} ∪ {π.offset - w}) ?_
      (measure_union_null (ae_iff.1 hTpos) (measure_singleton _))
    intro t ht
    rw [mem_symmDiff] at ht
    by_cases ht0 : 0 < t
    · right
      rw [mem_singleton_iff]
      rcases ht with ⟨htW, htI⟩ | ⟨htI, htW⟩
      · simp only [Set.mem_ofPred_eq, mem_Ioi, not_lt] at htW htI
        by_cases htoff : t ≤ π.offset
        · rw [waitTime_of_le_offset π htoff] at htW
          linarith
        · exact False.elim (htoff (by linarith [π.ts_pos]))
      · simp only [Set.mem_ofPred_eq, mem_Ioi] at htW htI
        by_cases htoff : t ≤ π.offset
        · exact False.elim (htW (by rw [waitTime_of_le_offset π htoff]; linarith))
        · exact False.elim (htW ((waitTime_le_Ts_of_offset_lt π (lt_of_not_ge htoff)).trans hw1.le))
    · exact Or.inl ht0
  rw [measureReal_congr hae]
  exact @Measure.measureReal_Ioi_eq_one_sub_cdf μ hμ _

/-- Cumulative distribution function of the wait time $\mathcal{W}$ for $\delta < w$:
$F_{\mathcal{W}}(w) = 1$. -/
theorem cdf_waitTime_eq_of_offset_lt (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T μ P) (hTpos : ∀ᵐ x ∂μ, 0 < x) {w : ℝ} (hw : π.offset < w) :
    cdf (P.map (fun ω ↦ waitTime π (T ω))) w = 1 := by
  have hμ : IsProbabilityMeasure μ := hT.isProbabilityMeasure_iff.1 ‹_›
  rw [cdf_map_waitTime_eq π hT w]
  have hae : ({t : ℝ | waitTime π t ≤ w} : Set ℝ) =ᵐ[μ] univ := by
    refine Filter.eventuallyEqSet_univ.2 ?_
    filter_upwards [hTpos] with t ht
    exact (waitTime_le_offset_of_nonneg π ht.le).trans hw.le
  rw [measureReal_congr hae]
  exact @probReal_univ ℝ _ μ hμ

/-- Cumulative distribution function of the wait time $\mathcal{W}$ under a purely periodic policy
($\delta = T_s$) for $0 \le w \le T_s$:
$F_{\mathcal{W}}(w) = \sum_{k=1}^\infty \big(F_{\mathcal{T}}(k T_s) -
F_{\mathcal{T}}(k T_s - w)\big)$. -/
theorem cdf_waitTime_periodic_eq (Ts : ℝ) (hTs : 0 < Ts) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T μ P) [NullSingletonClass μ] (hTpos : ∀ᵐ x ∂μ, 0 < x)
    {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ Ts) :
    cdf (P.map (fun ω ↦ waitTime (SamplingPolicy.periodic Ts hTs) (T ω))) w =
      ∑' k : ℕ, (cdf μ (((k + 1 : ℕ) : ℝ) * Ts) -
        cdf μ (((k + 1 : ℕ) : ℝ) * Ts - w)) := by
  rw [cdf_waitTime_eq_of_le_Ts (SamplingPolicy.periodic Ts hTs) hT hTpos hw0 hw]
  refine tsum_congr fun k ↦ ?_
  simp only [SamplingPolicy.periodic_Ts, SamplingPolicy.periodic_offset, Nat.cast_add,
    Nat.cast_one]
  ring_nf

/-- General expectation formula for the wait time $\mathcal{W}$ under policy $\pi = (T_s, \delta)$:
$\mathbb{E}[\mathcal{W}] = T_s - \sum_{k=0}^\infty \int_0^{T_s} \big(F_{\mathcal{T}}(k T_s +
\delta) - F_{\mathcal{T}}(k T_s + \delta - w)\big)\,dw + \int_{T_s}^\delta
F_{\mathcal{T}}(\delta - w)\,dw$. -/
theorem integral_waitTime_eq (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T μ P) [NullSingletonClass μ] (hTpos : ∀ᵐ x ∂μ, 0 < x) :
    ∫ ω, waitTime π (T ω) ∂P =
      π.Ts - (∑' k : ℕ, ∫ w in (0 : ℝ)..π.Ts,
        (cdf μ ((k : ℝ) * π.Ts + π.offset) - cdf μ ((k : ℝ) * π.Ts + π.offset - w))) +
        ∫ w in π.Ts..π.offset, cdf μ (π.offset - w) := by
  let W : Ω → ℝ := fun ω ↦ waitTime π (T ω)
  have hW_int : Integrable W P := integrable_waitTime_of_ae_pos π hT hTpos
  have hW_nn : 0 ≤ᵐ[P] W := ae_of_all P fun ω ↦ waitTime_nonneg π (T ω)
  have hW_meas : AEMeasurable W P := (measurable_waitTime π).comp_aemeasurable hT.aemeasurable
  have htail : ∀ w : ℝ, P.real {ω | w < W ω} = 1 - cdf (P.map W) w := by
    intro w
    have hset : {ω | w < W ω} = (W ⁻¹' Iic w)ᶜ := by
      ext ω
      simp [not_le]
    have hmap : P.real (W ⁻¹' Iic w) = cdf (P.map W) w :=
      (Measure.cdf_map P W hW_meas w).symm
    rw [hset, probReal_compl_eq_one_sub₀ (hW_meas.nullMeasurable measurableSet_Iic), hmap]
  rw [hW_int.integral_eq_integral_meas_lt hW_nn]
  simp_rw [htail]
  have h_aem : AEStronglyMeasurable (fun w ↦ 1 - cdf (P.map W) w) volume :=
    (measurable_const.sub (monotone_cdf (P.map W)).measurable).aestronglyMeasurable
  have hint_Ioc_off : IntegrableOn (fun w ↦ 1 - cdf (P.map W) w) (Ioc 0 π.offset) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top h_aem.restrict 1
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (cdf_le_one _ w))]
    linarith [cdf_nonneg (P.map W) w]
  have hint_Ioi_off : IntegrableOn (fun w ↦ 1 - cdf (P.map W) w) (Ioi π.offset) := by
    have hzero : EqOn (fun w ↦ 1 - cdf (P.map W) w) (fun _ ↦ (0 : ℝ)) (Ioi π.offset) := by
      intro w hw
      change 1 - cdf (P.map (fun ω ↦ waitTime π (T ω))) w = 0
      rw [cdf_waitTime_eq_of_offset_lt π hT hTpos hw, sub_self]
    exact integrableOn_zero.congr_fun hzero.symm measurableSet_Ioi
  have hunion1 : Ioc 0 π.offset ∪ Ioi π.offset = Ioi 0 :=
    Ioc_union_Ioi_eq_Ioi π.offset_pos.le
  rw [← hunion1,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc_off hint_Ioi_off]
  have hIoi_zero : (∫ w in Ioi π.offset, (1 - cdf (P.map W) w)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
    change 1 - cdf (P.map (fun ω ↦ waitTime π (T ω))) w = 0
    rw [cdf_waitTime_eq_of_offset_lt π hT hTpos hw, sub_self]
  rw [hIoi_zero, add_zero]
  have hunion2 : Ioc 0 π.Ts ∪ Ioc π.Ts π.offset = Ioc 0 π.offset :=
    Ioc_union_Ioc_eq_Ioc π.ts_pos.le π.ts_le_offset
  rw [← hunion2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hint_Ioc_off.mono_set (Ioc_subset_Ioc_right π.ts_le_offset))
    (hint_Ioc_off.mono_set (Ioc_subset_Ioc_left π.ts_pos.le))]
  have hsec : (∫ w in Ioc π.Ts π.offset, (1 - cdf (P.map W) w)) =
      ∫ w in π.Ts..π.offset, cdf μ (π.offset - w) := by
    rw [intervalIntegral.integral_of_le π.ts_le_offset]
    refine setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
    change 1 - cdf (P.map (fun ω ↦ waitTime π (T ω))) w = cdf μ (π.offset - w)
    rw [cdf_waitTime_eq_of_Ts_lt_le_offset π hT hTpos hw.1 hw.2, sub_sub_cancel]
  rw [hsec]
  let g : ℕ → ℝ → ℝ := fun k w ↦
    cdf μ ((k : ℝ) * π.Ts + π.offset) - cdf μ ((k : ℝ) * π.Ts + π.offset - w)
  have hfirst_eq : (∫ w in Ioc 0 π.Ts, (1 - cdf (P.map W) w)) =
      ∫ w in Ioc 0 π.Ts, (1 - ∑' k : ℕ, g k w) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
    change 1 - cdf (P.map (fun ω ↦ waitTime π (T ω))) w = 1 - ∑' k : ℕ, g k w
    rw [cdf_waitTime_eq_of_le_Ts π hT hTpos hw.1.le hw.2]
  have hg_meas : ∀ k : ℕ, AEStronglyMeasurable (g k) (volume.restrict (Ioc 0 π.Ts)) := by
    intro k
    exact (((monotone_cdf μ).measurable.comp (measurable_const.sub measurable_id)).const_sub
      _).aestronglyMeasurable.restrict
  have hg_nn : ∀ k : ℕ, ∀ w ∈ Ioc 0 π.Ts, 0 ≤ g k w := by
    intro k w hw
    exact sub_nonneg.mpr (monotone_cdf μ (by linarith [hw.1]))
  have hg_sum_le : ∀ w ∈ Ioc 0 π.Ts, (∑' k : ℕ, ENNReal.ofReal (g k w)) ≤ 1 := by
    intro w hw
    have hpart : ∀ N : ℕ, (∑ k ∈ Finset.range N, ENNReal.ofReal (g k w)) ≤ 1 := by
      intro N
      have hnonneg : ∀ k ∈ Finset.range N, 0 ≤ g k w := fun k _ ↦ hg_nn k w hw
      rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      cases N with
      | zero => simp
      | succ M =>
        rw [Finset.sum_range_succ']
        have hg0 : g 0 w ≤ cdf μ π.offset := by
          simp only [g, CharP.cast_eq_zero, zero_mul, zero_add]
          linarith [cdf_nonneg μ (π.offset - w)]
        have hstep : ∀ j ∈ Finset.range M,
            g (j + 1) w ≤ cdf μ (((j + 1 : ℕ) : ℝ) * π.Ts + π.offset) -
              cdf μ ((j : ℝ) * π.Ts + π.offset) := by
          intro j _
          simp only [g]
          have hle_pt : (j : ℝ) * π.Ts + π.offset ≤
              ((j + 1 : ℕ) : ℝ) * π.Ts + π.offset - w := by
            push_cast
            linarith [hw.2]
          linarith [monotone_cdf μ hle_pt]
        have hsum_step : (∑ j ∈ Finset.range M, g (j + 1) w) ≤
            cdf μ ((M : ℝ) * π.Ts + π.offset) - cdf μ π.offset := by
          refine (Finset.sum_le_sum hstep).trans ?_
          rw [Finset.sum_range_sub (fun j ↦ cdf μ ((j : ℝ) * π.Ts + π.offset)) M]
          simp
        linarith [cdf_le_one μ ((M : ℝ) * π.Ts + π.offset)]
    exact ENNReal.tsum_le_of_sum_range_le hpart
  have htsum_int : IntegrableOn (fun w ↦ ∑' k : ℕ, g k w) (Ioc 0 π.Ts) := by
    have hsm : AEStronglyMeasurable (fun w ↦ ∑' k : ℕ, g k w) (volume.restrict (Ioc 0 π.Ts)) :=
      AEStronglyMeasurable.tsum hg_meas
    refine IntegrableOn.of_bound measure_Ioc_lt_top hsm 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have hnn : 0 ≤ ∑' k : ℕ, g k w := tsum_nonneg fun k ↦ hg_nn k w hw
    rw [Real.norm_of_nonneg hnn]
    have hle1 : ENNReal.ofReal (∑' k : ℕ, g k w) ≤ 1 := by
      have hsumm : Summable (fun k : ℕ ↦ g k w) := by
        have hne : (∑' k : ℕ, ((g k w).toNNReal : ℝ≥0∞)) ≠ ⊤ :=
          ((hg_sum_le w hw).trans_lt ENNReal.one_lt_top).ne
        have hnn := (ENNReal.tsum_coe_ne_top_iff_summable (f := fun k ↦ (g k w).toNNReal)).1 hne
        have hfn_eq : (fun k : ℕ ↦ ((g k w).toNNReal : ℝ)) = fun k ↦ g k w :=
          funext fun k ↦ Real.coe_toNNReal (g k w) (hg_nn k w hw)
        exact hfn_eq ▸ NNReal.summable_coe.2 hnn
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nn k w hw) hsumm]
      exact hg_sum_le w hw
    exact ENNReal.ofReal_le_one.mp hle1
  have hint_one : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 π.Ts) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hone_eq : (∫ _w in Ioc 0 π.Ts, (1 : ℝ)) = π.Ts := by
    simp [π.ts_pos.le]
  have hfin_tsum : (∑' k : ℕ, ∫⁻ w in Ioc 0 π.Ts, ‖g k w‖ₑ) ≠ ⊤ := by
    have hcongr : ∀ k : ℕ, (∫⁻ w in Ioc 0 π.Ts, ‖g k w‖ₑ) =
        ∫⁻ w in Ioc 0 π.Ts, ENNReal.ofReal (g k w) := by
      intro k
      refine setLIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn k w hw)]
    simp_rw [hcongr]
    rw [← lintegral_tsum fun k ↦ (hg_meas k).aemeasurable.ennreal_ofReal]
    have hle_lint : (∫⁻ w in Ioc 0 π.Ts, ∑' k : ℕ, ENNReal.ofReal (g k w)) ≤
        ∫⁻ _w in Ioc 0 π.Ts, (1 : ℝ≥0∞) :=
      setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun w hw ↦ hg_sum_le w hw)
    refine (hle_lint.trans_lt ?_).ne
    simp
  have hfirst : (∫ w in Ioc 0 π.Ts, (1 - cdf (P.map W) w)) =
      π.Ts - ∑' k : ℕ, ∫ w in (0 : ℝ)..π.Ts,
        (cdf μ ((k : ℝ) * π.Ts + π.offset) - cdf μ ((k : ℝ) * π.Ts + π.offset - w)) := by
    rw [hfirst_eq, integral_sub hint_one htsum_int, hone_eq, integral_tsum hg_meas hfin_tsum]
    congr 1
    refine tsum_congr fun k ↦ ?_
    exact (intervalIntegral.integral_of_le π.ts_pos.le).symm
  rw [hfirst]

/-- General expectation formula for the wait time $\mathcal{W}$ under a purely periodic policy
($\delta = T_s$):
$\mathbb{E}[\mathcal{W}] = T_s - \sum_{k=1}^\infty \int_0^{T_s} \big(F_{\mathcal{T}}(k T_s) -
F_{\mathcal{T}}(k T_s - w)\big)\,dw$. -/
theorem integral_waitTime_periodic_eq (Ts : ℝ) (hTs : 0 < Ts) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T μ P) [NullSingletonClass μ] (hTpos : ∀ᵐ x ∂μ, 0 < x) :
    ∫ ω, waitTime (SamplingPolicy.periodic Ts hTs) (T ω) ∂P =
      Ts - ∑' k : ℕ, ∫ w in (0 : ℝ)..Ts,
        (cdf μ (((k + 1 : ℕ) : ℝ) * Ts) - cdf μ (((k + 1 : ℕ) : ℝ) * Ts - w)) := by
  rw [integral_waitTime_eq (SamplingPolicy.periodic Ts hTs) hT hTpos]
  simp only [SamplingPolicy.periodic_Ts, SamplingPolicy.periodic_offset,
    intervalIntegral.integral_same, add_zero, Nat.cast_add, Nat.cast_one]
  congr 1
  refine tsum_congr fun k ↦ ?_
  ring_nf

/-- Cumulative distribution function of sample count for $k \ge 1$:
$\mathbb{P}(\mathcal{S} \le k) = F_{\mathcal{T}}((k - 1) T_s + \delta)$. -/
theorem prob_sampleCount_le (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T μ P) {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | sampleCount π (T ω) ≤ k} =
      cdf μ (((k - 1 : ℕ) : ℝ) * π.Ts + π.offset) := by
  have hset : {ω | sampleCount π (T ω) ≤ k} =
      T ⁻¹' Iic (((k - 1 : ℕ) : ℝ) * π.Ts + π.offset) := by
    ext ω
    simp [sampleCount_le_iff π _ hk]
  rw [hset, ← Measure.cdf_map P T hT.aemeasurable _, hT.map_eq]

/-- Cumulative distribution function of the wait time $\mathcal{W}$ for $w < 0$:
$F_{\mathcal{W}}(w) = 0$. -/
theorem cdf_waitTime_eq_zero_of_neg (π : SamplingPolicy) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T μ P) {w : ℝ} (hw : w < 0) :
    cdf (P.map (fun ω ↦ waitTime π (T ω))) w = 0 := by
  rw [cdf_map_waitTime_eq π hT w]
  have hempty : {t : ℝ | waitTime π t ≤ w} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hw.trans_le (waitTime_nonneg π t)
  rw [hempty, measureReal_empty]

/-- Expansion of `systemEnergyPenalty` into sample-weight and wait-weight expectations. -/
theorem systemEnergyPenalty_eq (sys : FeedbackSystemParams) (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] (T : Ω → ℝ) (P : Measure Ω) :
    systemEnergyPenalty sys π T P =
      sys.sampleWeight * (∫ ω, (sampleCount π (T ω) : ℝ) ∂P) +
        sys.waitWeight * (∫ ω, waitTime π (T ω) ∂P) :=
  rfl

/-- General TTE distribution formula for the energy penalty $\mathcal{E}(\pi)$ under a policy
$\pi = (T_s, \delta)$ when the sample-count tail probabilities are summable. -/
theorem energyPenalty_eq_of_summable (α β : ℝ) (π : SamplingPolicy)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T μ P) [NullSingletonClass μ]
    (hTpos : ∀ᵐ x ∂μ, 0 < x)
    (hsumm : Summable (fun k : ℕ ↦ 1 - cdf μ ((k : ℝ) * π.Ts + π.offset))) :
    energyPenalty α β π T P =
      α * (1 + ∑' k : ℕ, (1 - cdf μ ((k : ℝ) * π.Ts + π.offset))) +
        β * (π.Ts - (∑' k : ℕ, ∫ w in (0 : ℝ)..π.Ts,
          (cdf μ ((k : ℝ) * π.Ts + π.offset) - cdf μ ((k : ℝ) * π.Ts + π.offset - w))) +
          ∫ w in π.Ts..π.offset, cdf μ (π.offset - w)) := by
  rw [energyPenalty_def, integral_sampleCount_eq_tsum_one_sub_cdf π hT hsumm,
    integral_waitTime_eq π hT hTpos]

/-- General TTE distribution formula for the energy penalty $\mathcal{E}(\hat{\pi})$ under a
purely periodic policy ($\delta = T_s$). -/
theorem energyPenalty_periodic_eq (α β Ts : ℝ) (hTs : 0 < Ts)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : HasLaw T μ P) [NullSingletonClass μ]
    (hTpos : ∀ᵐ x ∂μ, 0 < x) :
    energyPenalty α β (SamplingPolicy.periodic Ts hTs) T P =
      α * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) *
        (cdf μ (((k + 1 : ℕ) : ℝ) * Ts) - cdf μ ((k : ℝ) * Ts))) +
        β * (Ts - ∑' k : ℕ, ∫ w in (0 : ℝ)..Ts,
          (cdf μ (((k + 1 : ℕ) : ℝ) * Ts) - cdf μ (((k + 1 : ℕ) : ℝ) * Ts - w))) := by
  rw [energyPenalty_def, integral_sampleCount_periodic_eq_tsum Ts hTs hT hTpos,
    integral_waitTime_periodic_eq Ts hTs hT hTpos]

end Papers.arxiv_2109_09474
