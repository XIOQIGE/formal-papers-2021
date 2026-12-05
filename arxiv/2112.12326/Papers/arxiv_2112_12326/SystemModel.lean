module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengru Fang, Jingjing Wang, Yong Ren, Zhu
   Han, H. Vincent Poor, Lajos Hanzo, "Age of Information in Energy Harvesting Aided Massive
   Multiple Access Networks", arXiv:2112.12326 (v1), https://arxiv.org/abs/2112.12326. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Tactic

/-!
# System Model for Energy-Harvesting Aided Massive Multiple Access Networks

This module formalizes the physical-layer energy harvesting, wireless channel capacity, and
average power consumption equations of Section II and Section V-A of Fang et al.
(`arXiv:2112.12326v1`):

- **Energy harvesting and battery conservation (Section II-B & II-C, Eq. (1)–(2))**:
  saturation-capped received RF harvesting power `ehReceivedPower`, interval-integrated
  harvested energy `ehHarvestedEnergy`, constant-power evaluation `ehConstantHarvestedEnergy`,
  harvested-energy bounds `ehHarvestedEnergy_le`, battery energy balance `BatteryEnergyBalance`,
  integral slot energy bound `batteryEnergyBalance_integral_slot_le`, and slot energy feasibility
  `ehEnergyFeasible`.
- **Throughput, path loss, and multiple-access capacity (Section II-C, Eq. (3)–(8))**:
  actual average throughput `actualThroughput`, required capacity upper bound
  `capacityUpperBoundReq`, path-loss channel gain `pathLossChannelGain`, TDMA capacity
  `tdmaCapacity` and minimum transmit power `tdmaMinPower` with exact threshold equivalence,
  FDMA subchannel capacity `fdmaCapacity` and minimum transmit power `fdmaMinPower` with exact
  threshold equivalence, and PD-NOMA successive interference cancellation `SatisfiesNOMASIC`,
  SINR `nomaSINR`, per-user capacity `nomaCapacity`, the exact NOMA sum-rate telescoping
  identity `sum_nomaCapacity`, equal-channel minimum sum transmit power `nomaMinSumPower`, and
  the closed-form equal-rate power allocation `nomaEqualRatePower`.
- **Average power consumption and sleep-scheduling savings (Section V-A, Eq. (44))**:
  sleep-scheduled average power `avgPowerConsumption`, non-sleeping benchmark
  `avgPowerConsumptionBenchmark`, strict power-reduction theorem
  `avgPowerConsumption_lt_benchmark`, and joint feasibility on the Section V-A parameter set.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2112_12326

open scoped BigOperators
open MeasureTheory intervalIntegral

public section

/-! ### 1. Energy Harvesting and Battery Conservation (Section II-B & II-C, Eq. (1)–(2)) -/

/-- Received energy-harvesting power at an MTCD capped by the saturation threshold `Φ_th`
(Eq. (1)). -/
def ehReceivedPower (η_k Φ_wp h_p Φ_th : ℝ) : ℝ :=
  min (η_k * Φ_wp * h_p) Φ_th

/-- Unapplied definitional equality for `ehReceivedPower`. -/
theorem ehReceivedPower_def :
    ehReceivedPower = fun η_k Φ_wp h_p Φ_th ↦ min (η_k * Φ_wp * h_p) Φ_th := by
  unfold ehReceivedPower
  rfl

/-- Pointwise evaluation of `ehReceivedPower`. -/
@[simp, grind =]
theorem ehReceivedPower_apply (η_k Φ_wp h_p Φ_th : ℝ) :
    ehReceivedPower η_k Φ_wp h_p Φ_th = min (η_k * Φ_wp * h_p) Φ_th := by
  unfold ehReceivedPower
  rfl

/-- Nonnegativity of `ehReceivedPower` when efficiency, powers, and channel gain are
nonnegative. -/
theorem ehReceivedPower_nonneg {η_k Φ_wp h_p Φ_th : ℝ}
    (hη : 0 ≤ η_k) (hΦ : 0 ≤ Φ_wp) (hh : 0 ≤ h_p) (hth : 0 ≤ Φ_th) :
    0 ≤ ehReceivedPower η_k Φ_wp h_p Φ_th := by
  rw [ehReceivedPower_apply]
  exact le_min (mul_nonneg (mul_nonneg hη hΦ) hh) hth

/-- `ehReceivedPower` never exceeds the charging saturation cap `Φ_th`. -/
theorem ehReceivedPower_le_cap (η_k Φ_wp h_p Φ_th : ℝ) :
    ehReceivedPower η_k Φ_wp h_p Φ_th ≤ Φ_th := by
  rw [ehReceivedPower_apply]
  exact min_le_right _ _

/-- `ehReceivedPower` never exceeds the unsaturated RF power product `η_k * Φ_wp * h_p`. -/
theorem ehReceivedPower_le_linear (η_k Φ_wp h_p Φ_th : ℝ) :
    ehReceivedPower η_k Φ_wp h_p Φ_th ≤ η_k * Φ_wp * h_p := by
  rw [ehReceivedPower_apply]
  exact min_le_left _ _

/-- Total energy harvested by an MTCD over a harvesting slot `[0, τ_p]` (Eq. (2)). -/
noncomputable def ehHarvestedEnergy (Φ_r : ℝ → ℝ) (τ_p : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ_p, Φ_r t

/-- Unapplied definitional equality for `ehHarvestedEnergy`. -/
theorem ehHarvestedEnergy_def :
    ehHarvestedEnergy = fun Φ_r τ_p ↦ ∫ t in (0 : ℝ)..τ_p, Φ_r t := by
  unfold ehHarvestedEnergy
  rfl

/-- Pointwise evaluation of `ehHarvestedEnergy`. -/
@[simp, grind =]
theorem ehHarvestedEnergy_apply (Φ_r : ℝ → ℝ) (τ_p : ℝ) :
    ehHarvestedEnergy Φ_r τ_p = ∫ t in (0 : ℝ)..τ_p, Φ_r t := by
  unfold ehHarvestedEnergy
  rfl

/-- For a constant received power `c`, `ehHarvestedEnergy` evaluates to `τ_p * c`. -/
theorem ehConstantHarvestedEnergy (c τ_p : ℝ) :
    ehHarvestedEnergy (fun _ ↦ c) τ_p = τ_p * c := by
  rw [ehHarvestedEnergy_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- When `0 ≤ τ_p` and `Φ_r` is integrable and bounded in `[0, Φ_th]` on `[0, τ_p]`, the harvested
energy satisfies `0 ≤ ehHarvestedEnergy Φ_r τ_p ≤ τ_p * Φ_th`. -/
theorem ehHarvestedEnergy_le {Φ_r : ℝ → ℝ} {τ_p Φ_th : ℝ}
    (hτ : 0 ≤ τ_p) (hint : IntervalIntegrable Φ_r volume 0 τ_p)
    (hbnd : ∀ t ∈ Set.Icc (0 : ℝ) τ_p, 0 ≤ Φ_r t ∧ Φ_r t ≤ Φ_th) :
    0 ≤ ehHarvestedEnergy Φ_r τ_p ∧ ehHarvestedEnergy Φ_r τ_p ≤ τ_p * Φ_th := by
  rw [ehHarvestedEnergy_apply]
  refine ⟨?_, ?_⟩
  · calc
      (0 : ℝ) = ∫ _ in (0 : ℝ)..τ_p, (0 : ℝ) := by simp
      _ ≤ ∫ t in (0 : ℝ)..τ_p, Φ_r t :=
        intervalIntegral.integral_mono_on hτ intervalIntegrable_const hint
          (fun t ht ↦ (hbnd t ht).1)
  · calc
      ∫ t in (0 : ℝ)..τ_p, Φ_r t ≤ ∫ _ in (0 : ℝ)..τ_p, Φ_th :=
        intervalIntegral.integral_mono_on hτ hint intervalIntegrable_const
          (fun t ht ↦ (hbnd t ht).2)
      _ = τ_p * Φ_th := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Battery energy balance across transmission (`C_t`), active circuit (`C_a`), and weighted idle
mode (`eps * C_s`) expenditures relative to battery capacity `C_ub` (Section II-C). -/
def BatteryEnergyBalance (C_ub C_t C_a eps C_s : ℝ) : Prop :=
  C_ub = C_t + C_a + eps * C_s

/-- Unapplied definitional equality for `BatteryEnergyBalance`. -/
theorem batteryEnergyBalance_def :
    BatteryEnergyBalance = fun C_ub C_t C_a eps C_s ↦ C_ub = C_t + C_a + eps * C_s := by
  unfold BatteryEnergyBalance
  rfl

/-- Propositional unfolding of `BatteryEnergyBalance`. -/
@[simp, grind =]
theorem batteryEnergyBalance_iff (C_ub C_t C_a eps C_s : ℝ) :
    BatteryEnergyBalance C_ub C_t C_a eps C_s ↔ C_ub = C_t + C_a + eps * C_s := by
  unfold BatteryEnergyBalance
  exact Iff.rfl

/-- Integral-form slot transmit-energy upper bound from battery energy conservation:
when harvested energy `∫_0^{τ_p} Φ_r = C_ub` balances transmit energy `∫_0^{τ_t} Φ_t = C_t`,
nonnegative active circuit energy `∫_0^{τ_t} Φ_a = C_a ≥ 0`, and weighted idle energy
`eps * ∫_0^{τ_s} Φ_s = eps * C_s ≥ 0`, transmit energy cannot exceed harvested energy
(Section II-B/C). -/
theorem batteryEnergyBalance_integral_slot_le
    {Φ_r Φ_t Φ_a Φ_s : ℝ → ℝ} {τ_p τ_t τ_s C_ub C_t C_a eps C_s : ℝ}
    (hEh : ehHarvestedEnergy Φ_r τ_p = C_ub)
    (hCt : ehHarvestedEnergy Φ_t τ_t = C_t)
    (hCa : ehHarvestedEnergy Φ_a τ_t = C_a)
    (hCs : ehHarvestedEnergy Φ_s τ_s = C_s)
    (hbal : BatteryEnergyBalance C_ub C_t C_a eps C_s)
    (hCa_nn : 0 ≤ C_a) (heps : 0 ≤ eps) (hCs_nn : 0 ≤ C_s) :
    ehHarvestedEnergy Φ_t τ_t ≤ ehHarvestedEnergy Φ_r τ_p := by
  rw [batteryEnergyBalance_iff, ← hEh, ← hCt, ← hCa, ← hCs] at hbal
  have h1 : 0 ≤ ehHarvestedEnergy Φ_a τ_t := by linarith
  have h2 : 0 ≤ ehHarvestedEnergy Φ_s τ_s := by linarith
  have h3 : 0 ≤ eps * ehHarvestedEnergy Φ_s τ_s := mul_nonneg heps h2
  linarith

/-- Constant-power slot energy causality constraint `(τ_b - τ_p) * Φ_t ≤ τ_p * Φ_r`. -/
def ehEnergyFeasible (τ_b τ_p Φ_t Φ_r : ℝ) : Prop :=
  (τ_b - τ_p) * Φ_t ≤ τ_p * Φ_r

/-- Unapplied definitional equality for `ehEnergyFeasible`. -/
theorem ehEnergyFeasible_def :
    ehEnergyFeasible = fun τ_b τ_p Φ_t Φ_r ↦ (τ_b - τ_p) * Φ_t ≤ τ_p * Φ_r := by
  unfold ehEnergyFeasible
  rfl

/-- Propositional unfolding of `ehEnergyFeasible`. -/
@[simp, grind =]
theorem ehEnergyFeasible_iff (τ_b τ_p Φ_t Φ_r : ℝ) :
    ehEnergyFeasible τ_b τ_p Φ_t Φ_r ↔ (τ_b - τ_p) * Φ_t ≤ τ_p * Φ_r := by
  unfold ehEnergyFeasible
  exact Iff.rfl

/-- TDMA per-MTCD slot energy feasibility `((τ_b - τ_p) / N) * Φ_t ≤ τ_p * Φ_r` (Eq. (33a))
expressed via `ehEnergyFeasible`. -/
theorem tdmaEnergyFeasible_iff (N : ℕ) (τ_b τ_p Φ_t Φ_r : ℝ) :
    ((τ_b - τ_p) / (N : ℝ)) * Φ_t ≤ τ_p * Φ_r ↔
      ehEnergyFeasible τ_b τ_p (Φ_t / (N : ℝ)) Φ_r := by
  rw [ehEnergyFeasible_iff]
  have heq : (τ_b - τ_p) / (N : ℝ) * Φ_t = (τ_b - τ_p) * (Φ_t / (N : ℝ)) := by ring
  rw [heq]

/-! ### 2. Throughput, Path Loss, and Channel Capacity (Section II-C, Eq. (3)–(8)) -/

/-- Actual average throughput `L / τ_b` of an MTCD transmitting packets of length `L` over frame
duration `τ_b` (Section II-C). -/
noncomputable def actualThroughput (L τ_b : ℝ) : ℝ :=
  L / τ_b

/-- Unapplied definitional equality for `actualThroughput`. -/
theorem actualThroughput_def :
    actualThroughput = fun L τ_b ↦ L / τ_b := by
  unfold actualThroughput
  rfl

/-- Pointwise evaluation of `actualThroughput`. -/
@[simp, grind =]
theorem actualThroughput_apply (L τ_b : ℝ) :
    actualThroughput L τ_b = L / τ_b := by
  unfold actualThroughput
  rfl

/-- Required upper bound on channel capacity `(gap + 1) * L / τ_t` accounting for capacity gap
`gap > 0` (Eq. (3)). -/
noncomputable def capacityUpperBoundReq (gap L τ_t : ℝ) : ℝ :=
  (gap + 1) * L / τ_t

/-- Unapplied definitional equality for `capacityUpperBoundReq`. -/
theorem capacityUpperBoundReq_def :
    capacityUpperBoundReq = fun gap L τ_t ↦ (gap + 1) * L / τ_t := by
  unfold capacityUpperBoundReq
  rfl

/-- Pointwise evaluation of `capacityUpperBoundReq`. -/
@[simp, grind =]
theorem capacityUpperBoundReq_apply (gap L τ_t : ℝ) :
    capacityUpperBoundReq gap L τ_t = (gap + 1) * L / τ_t := by
  unfold capacityUpperBoundReq
  rfl

/-- For positive capacity gap `gap > 0`, packet length `L > 0`, and `0 < τ_t ≤ τ_b`, the required
capacity upper bound strictly exceeds the actual average throughput (Eq. (3)). -/
theorem actualThroughput_lt_capacityUpperBoundReq {gap L τ_t τ_b : ℝ}
    (hgap : 0 < gap) (hL : 0 < L) (hτt : 0 < τ_t) (hτ : τ_t ≤ τ_b) :
    actualThroughput L τ_b < capacityUpperBoundReq gap L τ_t := by
  rw [actualThroughput_apply, capacityUpperBoundReq_apply]
  have h1 : L / τ_b ≤ L / τ_t := div_le_div_of_nonneg_left hL.le hτt hτ
  have h2 : L / τ_t < (gap + 1) * L / τ_t := by
    apply div_lt_div_of_pos_right _ hτt
    nlinarith
  exact lt_of_le_of_lt h1 h2

/-- Distance-dependent wireless channel gain `10 ^ (-3 : ℤ) * θ_0 * d ^ (-a_0)` (Section II-C). -/
noncomputable def pathLossChannelGain (θ_0 d a_0 : ℝ) : ℝ :=
  (10 : ℝ) ^ (-3 : ℤ) * θ_0 * d ^ (-a_0)

/-- Unapplied definitional equality for `pathLossChannelGain`. -/
theorem pathLossChannelGain_def :
    pathLossChannelGain = fun θ_0 d a_0 ↦ (10 : ℝ) ^ (-3 : ℤ) * θ_0 * d ^ (-a_0) := by
  unfold pathLossChannelGain
  rfl

/-- Pointwise evaluation of `pathLossChannelGain`. -/
@[simp, grind =]
theorem pathLossChannelGain_apply (θ_0 d a_0 : ℝ) :
    pathLossChannelGain θ_0 d a_0 = (10 : ℝ) ^ (-3 : ℤ) * θ_0 * d ^ (-a_0) := by
  unfold pathLossChannelGain
  rfl

/-- Positivity of `pathLossChannelGain` for positive fading `θ_0 > 0` and distance `d > 0`. -/
theorem pathLossChannelGain_pos {θ_0 d : ℝ} (hθ : 0 < θ_0) (hd : 0 < d) (a_0 : ℝ) :
    0 < pathLossChannelGain θ_0 d a_0 := by
  rw [pathLossChannelGain_apply]
  positivity

/-! #### 2a. TDMA Capacity and Power Inversion (Eq. (4), Eq. (33a)/(36a)) -/

/-- TDMA channel capacity upper bound `(B * τ_t / τ_b) * log₂(1 + Φ_t * h_sq / (B * N_0))`
(Eq. (4)). -/
noncomputable def tdmaCapacity (B τ_t τ_b Φ_t h_sq N_0 : ℝ) : ℝ :=
  (B * τ_t / τ_b) * Real.logb 2 (1 + Φ_t * h_sq / (B * N_0))

/-- Unapplied definitional equality for `tdmaCapacity`. -/
theorem tdmaCapacity_def :
    tdmaCapacity = fun B τ_t τ_b Φ_t h_sq N_0 ↦
      (B * τ_t / τ_b) * Real.logb 2 (1 + Φ_t * h_sq / (B * N_0)) := by
  unfold tdmaCapacity
  rfl

/-- Pointwise evaluation of `tdmaCapacity`. -/
@[simp, grind =]
theorem tdmaCapacity_apply (B τ_t τ_b Φ_t h_sq N_0 : ℝ) :
    tdmaCapacity B τ_t τ_b Φ_t h_sq N_0 =
      (B * τ_t / τ_b) * Real.logb 2 (1 + Φ_t * h_sq / (B * N_0)) := by
  unfold tdmaCapacity
  rfl

/-- Minimum TDMA transmit power `(2 ^ ((gap + 1) * L / (B * τ_t)) - 1) * (B * N_0 / h_sq)`
needed to achieve target capacity `(gap + 1) * L / τ_b` over active slot `τ_t`
(Eq. (33a)/(36a)). -/
noncomputable def tdmaMinPower (B L gap τ_t h_sq N_0 : ℝ) : ℝ :=
  (2 ^ ((gap + 1) * L / (B * τ_t)) - 1) * (B * N_0 / h_sq)

/-- Unapplied definitional equality for `tdmaMinPower`. -/
theorem tdmaMinPower_def :
    tdmaMinPower = fun B L gap τ_t h_sq N_0 ↦
      (2 ^ ((gap + 1) * L / (B * τ_t)) - 1) * (B * N_0 / h_sq) := by
  unfold tdmaMinPower
  rfl

/-- Pointwise evaluation of `tdmaMinPower`. -/
@[simp, grind =]
theorem tdmaMinPower_apply (B L gap τ_t h_sq N_0 : ℝ) :
    tdmaMinPower B L gap τ_t h_sq N_0 =
      (2 ^ ((gap + 1) * L / (B * τ_t)) - 1) * (B * N_0 / h_sq) := by
  unfold tdmaMinPower
  rfl

/-- Exact threshold equivalence between TDMA capacity meeting `capacityUpperBoundReq gap L τ_b`
and transmit power meeting `tdmaMinPower B L gap τ_t h_sq N_0`. -/
theorem tdmaCapacity_ge_frameReq_iff {B L gap τ_t τ_b Φ_t h_sq N_0 : ℝ}
    (hB : 0 < B) (hτt : 0 < τ_t) (hτb : 0 < τ_b) (hh : 0 < h_sq) (hN0 : 0 < N_0)
    (hsnr : 0 < 1 + Φ_t * h_sq / (B * N_0)) :
    tdmaCapacity B τ_t τ_b Φ_t h_sq N_0 ≥ capacityUpperBoundReq gap L τ_b ↔
      Φ_t ≥ tdmaMinPower B L gap τ_t h_sq N_0 := by
  rw [tdmaCapacity_apply, capacityUpperBoundReq_apply, tdmaMinPower_apply]
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hcoeff : 0 < B * τ_t / τ_b := by positivity
  have hBN0 : 0 < B * N_0 := by positivity
  have hlog :
      (B * τ_t / τ_b) * Real.logb 2 (1 + Φ_t * h_sq / (B * N_0)) ≥ (gap + 1) * L / τ_b ↔
        Real.logb 2 (1 + Φ_t * h_sq / (B * N_0)) ≥ (gap + 1) * L / (B * τ_t) := by
    constructor
    · intro h
      have hm := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hcoeff.le)
      have hlhs :
          (B * τ_t / τ_b)⁻¹ * ((B * τ_t / τ_b) * Real.logb 2 (1 + Φ_t * h_sq / (B * N_0))) =
            Real.logb 2 (1 + Φ_t * h_sq / (B * N_0)) := by
        field_simp [hB.ne', hτt.ne', hτb.ne']
      have hrhs : (B * τ_t / τ_b)⁻¹ * ((gap + 1) * L / τ_b) = (gap + 1) * L / (B * τ_t) := by
        field_simp [hB.ne', hτt.ne', hτb.ne']
      linarith
    · intro h
      have hm := mul_le_mul_of_nonneg_left h hcoeff.le
      have hrhs : (B * τ_t / τ_b) * ((gap + 1) * L / (B * τ_t)) = (gap + 1) * L / τ_b := by
        field_simp [hB.ne', hτt.ne', hτb.ne']
      linarith
  rw [hlog, ge_iff_le, Real.le_logb_iff_rpow_le h12 hsnr, ← sub_le_iff_le_add']
  constructor
  · intro h
    have hm := mul_le_mul_of_nonneg_right h (div_nonneg hBN0.le hh.le)
    have hrhs : Φ_t * h_sq / (B * N_0) * (B * N_0 / h_sq) = Φ_t := by
      field_simp [hB.ne', hN0.ne', hh.ne']
    linarith
  · intro h
    have hm := mul_le_mul_of_nonneg_right h (div_nonneg hh.le hBN0.le)
    have hlhs :
        (2 ^ ((gap + 1) * L / (B * τ_t)) - 1) * (B * N_0 / h_sq) * (h_sq / (B * N_0)) =
          2 ^ ((gap + 1) * L / (B * τ_t)) - 1 := by
      field_simp [hB.ne', hN0.ne', hh.ne']
    have hrhs : Φ_t * (h_sq / (B * N_0)) = Φ_t * h_sq / (B * N_0) := by ring
    linarith

/-- Exact threshold equivalence between `tdmaCapacity` and `capacityUpperBoundReq gap L τ_t`
when `τ_b = τ_t` (normalized single-slot comparison). -/
theorem tdmaCapacity_ge_iff {B L gap τ_t Φ_t h_sq N_0 : ℝ}
    (hB : 0 < B) (hτt : 0 < τ_t) (hh : 0 < h_sq) (hN0 : 0 < N_0)
    (hsnr : 0 < 1 + Φ_t * h_sq / (B * N_0)) :
    tdmaCapacity B τ_t τ_t Φ_t h_sq N_0 ≥ capacityUpperBoundReq gap L τ_t ↔
      Φ_t ≥ tdmaMinPower B L gap τ_t h_sq N_0 :=
  tdmaCapacity_ge_frameReq_iff hB hτt hτt hh hN0 hsnr

/-! #### 2b. FDMA Capacity and Power Inversion (Eq. (5), Eq. (39a)/(40a)) -/

/-- FDMA subchannel capacity upper bound
`(B * τ_t / (N * τ_b)) * log₂(1 + Φ_t * h_sq / ((B / N) * N_0))` (Eq. (5)). -/
noncomputable def fdmaCapacity (N : ℕ) (B τ_t τ_b Φ_t h_sq N_0 : ℝ) : ℝ :=
  (B * τ_t / ((N : ℝ) * τ_b)) * Real.logb 2 (1 + Φ_t * h_sq / ((B / (N : ℝ)) * N_0))

/-- Unapplied definitional equality for `fdmaCapacity`. -/
theorem fdmaCapacity_def :
    fdmaCapacity = fun (N : ℕ) (B τ_t τ_b Φ_t h_sq N_0 : ℝ) ↦
      (B * τ_t / ((N : ℝ) * τ_b)) * Real.logb 2 (1 + Φ_t * h_sq / ((B / (N : ℝ)) * N_0)) := by
  unfold fdmaCapacity
  rfl

/-- Pointwise evaluation of `fdmaCapacity`. -/
@[simp, grind =]
theorem fdmaCapacity_apply (N : ℕ) (B τ_t τ_b Φ_t h_sq N_0 : ℝ) :
    fdmaCapacity N B τ_t τ_b Φ_t h_sq N_0 =
      (B * τ_t / ((N : ℝ) * τ_b)) * Real.logb 2 (1 + Φ_t * h_sq / ((B / (N : ℝ)) * N_0)) := by
  unfold fdmaCapacity
  rfl

/-- Minimum FDMA transmit power
`(2 ^ ((gap + 1) * N * L / (B * τ_t)) - 1) * (B * N_0 / (N * h_sq))` (Eq. (39a)/(40a)). -/
noncomputable def fdmaMinPower (N : ℕ) (B L gap τ_t h_sq N_0 : ℝ) : ℝ :=
  (2 ^ ((gap + 1) * (N : ℝ) * L / (B * τ_t)) - 1) * (B * N_0 / ((N : ℝ) * h_sq))

/-- Unapplied definitional equality for `fdmaMinPower`. -/
theorem fdmaMinPower_def :
    fdmaMinPower = fun (N : ℕ) (B L gap τ_t h_sq N_0 : ℝ) ↦
      (2 ^ ((gap + 1) * (N : ℝ) * L / (B * τ_t)) - 1) * (B * N_0 / ((N : ℝ) * h_sq)) := by
  unfold fdmaMinPower
  rfl

/-- Pointwise evaluation of `fdmaMinPower`. -/
@[simp, grind =]
theorem fdmaMinPower_apply (N : ℕ) (B L gap τ_t h_sq N_0 : ℝ) :
    fdmaMinPower N B L gap τ_t h_sq N_0 =
      (2 ^ ((gap + 1) * (N : ℝ) * L / (B * τ_t)) - 1) * (B * N_0 / ((N : ℝ) * h_sq)) := by
  unfold fdmaMinPower
  rfl

/-- Exact threshold equivalence between FDMA capacity meeting `capacityUpperBoundReq gap L τ_b`
and transmit power meeting `fdmaMinPower N B L gap τ_t h_sq N_0`. -/
theorem fdmaCapacity_ge_frameReq_iff {N : ℕ} (hN : 0 < N) {B L gap τ_t τ_b Φ_t h_sq N_0 : ℝ}
    (hB : 0 < B) (hτt : 0 < τ_t) (hτb : 0 < τ_b) (hh : 0 < h_sq) (hN0 : 0 < N_0)
    (hsnr : 0 < 1 + Φ_t * h_sq / ((B / (N : ℝ)) * N_0)) :
    fdmaCapacity N B τ_t τ_b Φ_t h_sq N_0 ≥ capacityUpperBoundReq gap L τ_b ↔
      Φ_t ≥ fdmaMinPower N B L gap τ_t h_sq N_0 := by
  rw [fdmaCapacity_apply, capacityUpperBoundReq_apply, fdmaMinPower_apply]
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcoeff : 0 < B * τ_t / ((N : ℝ) * τ_b) := by positivity
  have hsub : 0 < (B / (N : ℝ)) * N_0 := by positivity
  have hlog :
      (B * τ_t / ((N : ℝ) * τ_b)) * Real.logb 2 (1 + Φ_t * h_sq / ((B / (N : ℝ)) * N_0)) ≥
          (gap + 1) * L / τ_b ↔
        Real.logb 2 (1 + Φ_t * h_sq / ((B / (N : ℝ)) * N_0)) ≥
          (gap + 1) * (N : ℝ) * L / (B * τ_t) := by
    constructor
    · intro h
      have hm := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hcoeff.le)
      have hlhs :
          (B * τ_t / ((N : ℝ) * τ_b))⁻¹ *
              ((B * τ_t / ((N : ℝ) * τ_b)) *
                Real.logb 2 (1 + Φ_t * h_sq / ((B / (N : ℝ)) * N_0))) =
            Real.logb 2 (1 + Φ_t * h_sq / ((B / (N : ℝ)) * N_0)) := by
        field_simp [hB.ne', hτt.ne', hNpos.ne', hτb.ne']
      have hrhs :
          (B * τ_t / ((N : ℝ) * τ_b))⁻¹ * ((gap + 1) * L / τ_b) =
            (gap + 1) * (N : ℝ) * L / (B * τ_t) := by
        field_simp [hB.ne', hτt.ne', hNpos.ne', hτb.ne']
      linarith
    · intro h
      have hm := mul_le_mul_of_nonneg_left h hcoeff.le
      have hrhs :
          (B * τ_t / ((N : ℝ) * τ_b)) * ((gap + 1) * (N : ℝ) * L / (B * τ_t)) =
            (gap + 1) * L / τ_b := by
        field_simp [hB.ne', hτt.ne', hNpos.ne', hτb.ne']
      linarith
  rw [hlog, ge_iff_le, Real.le_logb_iff_rpow_le h12 hsnr, ← sub_le_iff_le_add']
  constructor
  · intro h
    have hm := mul_le_mul_of_nonneg_right h (div_nonneg hsub.le hh.le)
    have hrhs :
        Φ_t * h_sq / ((B / (N : ℝ)) * N_0) * ((B / (N : ℝ)) * N_0 / h_sq) = Φ_t := by
      field_simp [hB.ne', hNpos.ne', hN0.ne', hh.ne']
    have hlhs :
        (2 ^ ((gap + 1) * (N : ℝ) * L / (B * τ_t)) - 1) * ((B / (N : ℝ)) * N_0 / h_sq) =
          (2 ^ ((gap + 1) * (N : ℝ) * L / (B * τ_t)) - 1) * (B * N_0 / ((N : ℝ) * h_sq)) := by
      field_simp [hB.ne', hNpos.ne', hN0.ne', hh.ne']
    linarith
  · intro h
    have hm := mul_le_mul_of_nonneg_right h (div_nonneg hh.le hsub.le)
    have hlhs :
        (2 ^ ((gap + 1) * (N : ℝ) * L / (B * τ_t)) - 1) * (B * N_0 / ((N : ℝ) * h_sq)) *
            (h_sq / ((B / (N : ℝ)) * N_0)) =
          2 ^ ((gap + 1) * (N : ℝ) * L / (B * τ_t)) - 1 := by
      field_simp [hB.ne', hNpos.ne', hN0.ne', hh.ne']
    have hrhs :
        Φ_t * (h_sq / ((B / (N : ℝ)) * N_0)) = Φ_t * h_sq / ((B / (N : ℝ)) * N_0) := by ring
    linarith

/-- Exact threshold equivalence between `fdmaCapacity` and `capacityUpperBoundReq gap L τ_t`
when `τ_b = τ_t` (normalized single-slot comparison). -/
theorem fdmaCapacity_ge_iff {N : ℕ} (hN : 0 < N) {B L gap τ_t Φ_t h_sq N_0 : ℝ}
    (hB : 0 < B) (hτt : 0 < τ_t) (hh : 0 < h_sq) (hN0 : 0 < N_0)
    (hsnr : 0 < 1 + Φ_t * h_sq / ((B / (N : ℝ)) * N_0)) :
    fdmaCapacity N B τ_t τ_t Φ_t h_sq N_0 ≥ capacityUpperBoundReq gap L τ_t ↔
      Φ_t ≥ fdmaMinPower N B L gap τ_t h_sq N_0 :=
  fdmaCapacity_ge_frameReq_iff hN hB hτt hτt hh hN0 hsnr

/-! #### 2c. PD-NOMA SIC, SINR, Sum-Rate Telescoping, and Sum Power (Eq. (6)–(8)) -/

/-- Normalized channel-to-noise ratio `γ_n = |h_{t,n}|^2 / (B * N_0)` in PD-NOMA
(Section II-C). -/
noncomputable def nomaChannelGain (h_sq B N_0 : ℝ) : ℝ :=
  h_sq / (B * N_0)

/-- Unapplied definitional equality for `nomaChannelGain`. -/
theorem nomaChannelGain_def :
    nomaChannelGain = fun h_sq B N_0 ↦ h_sq / (B * N_0) := by
  unfold nomaChannelGain
  rfl

/-- Pointwise evaluation of `nomaChannelGain`. -/
@[simp, grind =]
theorem nomaChannelGain_apply (h_sq B N_0 : ℝ) :
    nomaChannelGain h_sq B N_0 = h_sq / (B * N_0) := by
  unfold nomaChannelGain
  rfl

/-- Successive interference cancellation (SIC) power-ordering condition for PD-NOMA (Eq. (6)). -/
def SatisfiesNOMASIC (N : ℕ) (Φ_t γ : Fin N → ℝ) (Φ_th : ℝ) : Prop :=
  ∀ j : Fin N, j.val + 1 < N →
    Φ_t j * γ j - ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ j.val < k.val), Φ_t k * γ k ≥ Φ_th

/-- Unapplied definitional equality for `SatisfiesNOMASIC`. -/
theorem satisfiesNOMASIC_def :
    SatisfiesNOMASIC = fun (N : ℕ) (Φ_t γ : Fin N → ℝ) (Φ_th : ℝ) ↦
      ∀ j : Fin N, j.val + 1 < N →
        Φ_t j * γ j -
          ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ j.val < k.val), Φ_t k * γ k ≥ Φ_th := by
  unfold SatisfiesNOMASIC
  rfl

/-- Propositional unfolding of `SatisfiesNOMASIC`. -/
@[simp, grind =]
theorem satisfiesNOMASIC_iff (N : ℕ) (Φ_t γ : Fin N → ℝ) (Φ_th : ℝ) :
    SatisfiesNOMASIC N Φ_t γ Φ_th ↔
      ∀ j : Fin N, j.val + 1 < N →
        Φ_t j * γ j -
          ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ j.val < k.val), Φ_t k * γ k ≥ Φ_th := by
  unfold SatisfiesNOMASIC
  exact Iff.rfl

/-- Signal-to-interference-plus-noise ratio (SINR) for the `n`-th MTCD in PD-NOMA (Eq. (7)),
unifying both branches since the interference sum over `k > N - 1` vanishes. -/
noncomputable def nomaSINR (N : ℕ) (Φ_t γ : Fin N → ℝ) (n : Fin N) : ℝ :=
  (Φ_t n * γ n) /
    (1 + ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n.val < k.val), Φ_t k * γ k)

/-- Unapplied definitional equality for `nomaSINR`. -/
theorem nomaSINR_def :
    nomaSINR = fun (N : ℕ) (Φ_t γ : Fin N → ℝ) (n : Fin N) ↦
      (Φ_t n * γ n) /
        (1 + ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n.val < k.val), Φ_t k * γ k) := by
  unfold nomaSINR
  rfl

/-- Pointwise evaluation of `nomaSINR`. -/
@[simp, grind =]
theorem nomaSINR_apply (N : ℕ) (Φ_t γ : Fin N → ℝ) (n : Fin N) :
    nomaSINR N Φ_t γ n =
      (Φ_t n * γ n) /
        (1 + ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n.val < k.val), Φ_t k * γ k) := by
  unfold nomaSINR
  rfl

/-- For the weakest-channel MTCD (`n.val + 1 = N`), `nomaSINR` reduces to the interference-free
SNR `Φ_t n * γ n` (second branch of Eq. (7)). -/
theorem nomaSINR_last (N : ℕ) (Φ_t γ : Fin N → ℝ) (n : Fin N) (hn : n.val + 1 = N) :
    nomaSINR N Φ_t γ n = Φ_t n * γ n := by
  rw [nomaSINR_apply]
  have hempty : Finset.univ.filter (fun k : Fin N ↦ n.val < k.val) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
    omega
  rw [hempty, Finset.sum_empty, add_zero, div_one]

/-- PD-NOMA average transmission rate `(B * τ_t / τ_b) * log₂(1 + nomaSINR N Φ_t γ n)`
(Eq. (8)). -/
noncomputable def nomaCapacity (N : ℕ) (B τ_t τ_b : ℝ) (Φ_t γ : Fin N → ℝ) (n : Fin N) : ℝ :=
  (B * τ_t / τ_b) * Real.logb 2 (1 + nomaSINR N Φ_t γ n)

/-- Unapplied definitional equality for `nomaCapacity`. -/
theorem nomaCapacity_def :
    nomaCapacity = fun (N : ℕ) (B τ_t τ_b : ℝ) (Φ_t γ : Fin N → ℝ) (n : Fin N) ↦
      (B * τ_t / τ_b) * Real.logb 2 (1 + nomaSINR N Φ_t γ n) := by
  unfold nomaCapacity
  rfl

/-- Pointwise evaluation of `nomaCapacity`. -/
@[simp, grind =]
theorem nomaCapacity_apply (N : ℕ) (B τ_t τ_b : ℝ) (Φ_t γ : Fin N → ℝ) (n : Fin N) :
    nomaCapacity N B τ_t τ_b Φ_t γ n =
      (B * τ_t / τ_b) * Real.logb 2 (1 + nomaSINR N Φ_t γ n) := by
  unfold nomaCapacity
  rfl

/-- Suffix sum of received SNR products `∑_{k ≥ m} Φ_t k * γ k`. -/
private def nomaSuffixSum (N : ℕ) (Φ_t γ : Fin N → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ m ≤ k.val), Φ_t k * γ k

private theorem nomaSuffixSum_zero (N : ℕ) (Φ_t γ : Fin N → ℝ) :
    nomaSuffixSum N Φ_t γ 0 = ∑ k : Fin N, Φ_t k * γ k := by
  unfold nomaSuffixSum
  congr 1
  ext k
  simp

private theorem nomaSuffixSum_self (N : ℕ) (Φ_t γ : Fin N → ℝ) :
    nomaSuffixSum N Φ_t γ N = 0 := by
  unfold nomaSuffixSum
  have hempty : Finset.univ.filter (fun k : Fin N ↦ N ≤ k.val) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_le]
    exact k.isLt
  rw [hempty, Finset.sum_empty]

private theorem nomaSuffixSum_nonneg {N : ℕ} {Φ_t γ : Fin N → ℝ}
    (hnonneg : ∀ k : Fin N, 0 ≤ Φ_t k * γ k) (m : ℕ) :
    0 ≤ nomaSuffixSum N Φ_t γ m :=
  Finset.sum_nonneg (fun k _ ↦ hnonneg k)

private theorem nomaSuffixSum_step (N : ℕ) (Φ_t γ : Fin N → ℝ) (n : Fin N) :
    nomaSuffixSum N Φ_t γ n.val =
      Φ_t n * γ n +
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n.val < k.val), Φ_t k * γ k := by
  unfold nomaSuffixSum
  have hpart :
      Finset.univ.filter (fun k : Fin N ↦ n.val ≤ k.val) =
        insert n (Finset.univ.filter (fun k : Fin N ↦ n.val < k.val)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : n ∉ Finset.univ.filter (fun k : Fin N ↦ n.val < k.val) := by
    simp
  rw [hpart, Finset.sum_insert hnotmem]

private theorem nomaSuffixSum_succ (N : ℕ) (Φ_t γ : Fin N → ℝ) (n : Fin N) :
    nomaSuffixSum N Φ_t γ (n.val + 1) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n.val < k.val), Φ_t k * γ k := by
  unfold nomaSuffixSum
  congr 1

/-- Fundamental PD-NOMA sum-rate telescoping identity: the sum of individual NOMA rates equals
the total MAC sum capacity `(B * τ_t / τ_b) * log₂(1 + ∑_n Φ_t n * γ n)`. -/
theorem sum_nomaCapacity (N : ℕ) (B τ_t τ_b : ℝ) {Φ_t γ : Fin N → ℝ}
    (hnonneg : ∀ n : Fin N, 0 ≤ Φ_t n * γ n) :
    ∑ n : Fin N, nomaCapacity N B τ_t τ_b Φ_t γ n =
      (B * τ_t / τ_b) * Real.logb 2 (1 + ∑ n : Fin N, Φ_t n * γ n) := by
  have hterm : ∀ n : Fin N,
      Real.logb 2 (1 + nomaSINR N Φ_t γ n) =
        Real.logb 2 (1 + nomaSuffixSum N Φ_t γ n.val) -
          Real.logb 2 (1 + nomaSuffixSum N Φ_t γ (n.val + 1)) := by
    intro n
    have hs1 : 0 < 1 + nomaSuffixSum N Φ_t γ (n.val + 1) := by
      linarith [nomaSuffixSum_nonneg hnonneg (n.val + 1)]
    have hs0 : 0 < 1 + nomaSuffixSum N Φ_t γ n.val := by
      linarith [nomaSuffixSum_nonneg hnonneg n.val]
    have hratio :
        1 + nomaSINR N Φ_t γ n =
          (1 + nomaSuffixSum N Φ_t γ n.val) / (1 + nomaSuffixSum N Φ_t γ (n.val + 1)) := by
      rw [nomaSINR_apply, ← nomaSuffixSum_succ, nomaSuffixSum_step, nomaSuffixSum_succ]
      have hne :
          (1 + ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n.val < k.val), Φ_t k * γ k) ≠ 0 := by
        rw [← nomaSuffixSum_succ]
        exact hs1.ne'
      field_simp [hne]
      ring
    rw [hratio, Real.logb_div hs0.ne' hs1.ne']
  simp_rw [nomaCapacity_apply, ← Finset.mul_sum, hterm]
  congr 1
  have hsum :
      (∑ n : Fin N,
        (Real.logb 2 (1 + nomaSuffixSum N Φ_t γ n.val) -
          Real.logb 2 (1 + nomaSuffixSum N Φ_t γ (n.val + 1)))) =
        ∑ m ∈ Finset.range N,
          (Real.logb 2 (1 + nomaSuffixSum N Φ_t γ m) -
            Real.logb 2 (1 + nomaSuffixSum N Φ_t γ (m + 1))) := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦
      Real.logb 2 (1 + nomaSuffixSum N Φ_t γ m) -
        Real.logb 2 (1 + nomaSuffixSum N Φ_t γ (m + 1)))]
  rw [hsum, Finset.sum_range_sub', nomaSuffixSum_zero, nomaSuffixSum_self, add_zero,
    Real.logb_one, sub_zero]

/-- Minimum total PD-NOMA transmit power `(2 ^ ((gap + 1) * N * L / (B * τ_t)) - 1) / γ`
when all `N` MTCDs share equal normalized channel gain `γ` and equal rate requirement
(Eq. (42a)/(43a)). -/
noncomputable def nomaMinSumPower (N : ℕ) (B L gap τ_t γ : ℝ) : ℝ :=
  (2 ^ ((gap + 1) * (N : ℝ) * L / (B * τ_t)) - 1) / γ

/-- Unapplied definitional equality for `nomaMinSumPower`. -/
theorem nomaMinSumPower_def :
    nomaMinSumPower = fun (N : ℕ) (B L gap τ_t γ : ℝ) ↦
      (2 ^ ((gap + 1) * (N : ℝ) * L / (B * τ_t)) - 1) / γ := by
  unfold nomaMinSumPower
  rfl

/-- Pointwise evaluation of `nomaMinSumPower`. -/
@[simp, grind =]
theorem nomaMinSumPower_apply (N : ℕ) (B L gap τ_t γ : ℝ) :
    nomaMinSumPower N B L gap τ_t γ =
      (2 ^ ((gap + 1) * (N : ℝ) * L / (B * τ_t)) - 1) / γ := by
  unfold nomaMinSumPower
  rfl

/-- Under equal normalized channel gain `γ > 0` and nonnegative powers `Φ_t n ≥ 0`, the PD-NOMA
sum capacity meets `(N : ℝ) * capacityUpperBoundReq gap L τ_b` if and only if total transmit
power meets `nomaMinSumPower N B L gap τ_t γ` (Eq. (42a)/(43a)). -/
theorem sum_nomaCapacity_ge_frameReq_iff {N : ℕ} {B L gap τ_t τ_b γ : ℝ} {Φ_t : Fin N → ℝ}
    (hB : 0 < B) (hτt : 0 < τ_t) (hτb : 0 < τ_b) (hγ : 0 < γ)
    (hΦ : ∀ n : Fin N, 0 ≤ Φ_t n) :
    ∑ n : Fin N, nomaCapacity N B τ_t τ_b Φ_t (fun _ ↦ γ) n ≥
        (N : ℝ) * capacityUpperBoundReq gap L τ_b ↔
      ∑ n : Fin N, Φ_t n ≥ nomaMinSumPower N B L gap τ_t γ := by
  have hnonneg : ∀ n : Fin N, 0 ≤ Φ_t n * γ := fun n ↦ mul_nonneg (hΦ n) hγ.le
  rw [sum_nomaCapacity N B τ_t τ_b hnonneg, capacityUpperBoundReq_apply, nomaMinSumPower_apply]
  have hsum_eq : ∑ n : Fin N, Φ_t n * γ = (∑ n : Fin N, Φ_t n) * γ := by
    rw [Finset.sum_mul]
  rw [hsum_eq]
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hcoeff : 0 < B * τ_t / τ_b := by positivity
  have hsnr : 0 < 1 + (∑ n : Fin N, Φ_t n) * γ := by
    have hsum_nonneg : 0 ≤ ∑ n : Fin N, Φ_t n := Finset.sum_nonneg (fun n _ ↦ hΦ n)
    linarith [mul_nonneg hsum_nonneg hγ.le]
  have hlog :
      (B * τ_t / τ_b) * Real.logb 2 (1 + (∑ n : Fin N, Φ_t n) * γ) ≥
          (N : ℝ) * ((gap + 1) * L / τ_b) ↔
        Real.logb 2 (1 + (∑ n : Fin N, Φ_t n) * γ) ≥
          (gap + 1) * (N : ℝ) * L / (B * τ_t) := by
    constructor
    · intro h
      have hm := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hcoeff.le)
      have hlhs :
          (B * τ_t / τ_b)⁻¹ *
              ((B * τ_t / τ_b) * Real.logb 2 (1 + (∑ n : Fin N, Φ_t n) * γ)) =
            Real.logb 2 (1 + (∑ n : Fin N, Φ_t n) * γ) := by
        field_simp [hB.ne', hτt.ne', hτb.ne']
      have hrhs :
          (B * τ_t / τ_b)⁻¹ * ((N : ℝ) * ((gap + 1) * L / τ_b)) =
            (gap + 1) * (N : ℝ) * L / (B * τ_t) := by
        field_simp [hB.ne', hτt.ne', hτb.ne']
      linarith
    · intro h
      have hm := mul_le_mul_of_nonneg_left h hcoeff.le
      have hrhs :
          (B * τ_t / τ_b) * ((gap + 1) * (N : ℝ) * L / (B * τ_t)) =
            (N : ℝ) * ((gap + 1) * L / τ_b) := by
        field_simp [hB.ne', hτt.ne', hτb.ne']
      linarith
  rw [hlog, ge_iff_le, Real.le_logb_iff_rpow_le h12 hsnr, ← sub_le_iff_le_add', ge_iff_le,
    div_le_iff₀ hγ]

/-- Corollary: if every MTCD in equal-channel PD-NOMA individually meets
`capacityUpperBoundReq gap L τ_b`, then the total transmit power satisfies
`∑ n, Φ_t n ≥ nomaMinSumPower N B L gap τ_t γ`. -/
theorem nomaMinSumPower_le_of_forall_capacity {N : ℕ} {B L gap τ_t τ_b γ : ℝ} {Φ_t : Fin N → ℝ}
    (hB : 0 < B) (hτt : 0 < τ_t) (hτb : 0 < τ_b) (hγ : 0 < γ)
    (hΦ : ∀ n : Fin N, 0 ≤ Φ_t n)
    (hcap : ∀ n : Fin N,
      nomaCapacity N B τ_t τ_b Φ_t (fun _ ↦ γ) n ≥ capacityUpperBoundReq gap L τ_b) :
    nomaMinSumPower N B L gap τ_t γ ≤ ∑ n : Fin N, Φ_t n := by
  rw [← ge_iff_le, ← sum_nomaCapacity_ge_frameReq_iff hB hτt hτb hγ hΦ]
  have hsum :
      ∑ _n : Fin N, capacityUpperBoundReq gap L τ_b =
        (N : ℝ) * capacityUpperBoundReq gap L τ_b := by
    simp
  rw [ge_iff_le, ← hsum]
  exact Finset.sum_le_sum (fun n _ ↦ hcap n)

/-- Equal-rate PD-NOMA transmit power allocation
`((2 ^ ((gap + 1) * L / (B * τ_t)) - 1) * (2 ^ ((gap + 1) * L / (B * τ_t))) ^ (N - 1 - n)) / γ n`
achieving identical transmission rate across all `N` MTCDs. -/
noncomputable def nomaEqualRatePower (N : ℕ) (B L gap τ_t : ℝ) (γ : Fin N → ℝ) (n : Fin N) : ℝ :=
  ((2 : ℝ) ^ ((gap + 1) * L / (B * τ_t)) - 1) *
    ((2 : ℝ) ^ ((gap + 1) * L / (B * τ_t))) ^ (N - 1 - n.val) / γ n

/-- Unapplied definitional equality for `nomaEqualRatePower`. -/
theorem nomaEqualRatePower_def :
    nomaEqualRatePower = fun (N : ℕ) (B L gap τ_t : ℝ) (γ : Fin N → ℝ) (n : Fin N) ↦
      ((2 : ℝ) ^ ((gap + 1) * L / (B * τ_t)) - 1) *
        ((2 : ℝ) ^ ((gap + 1) * L / (B * τ_t))) ^ (N - 1 - n.val) / γ n := by
  unfold nomaEqualRatePower
  rfl

/-- Pointwise evaluation of `nomaEqualRatePower`. -/
@[simp, grind =]
theorem nomaEqualRatePower_apply (N : ℕ) (B L gap τ_t : ℝ) (γ : Fin N → ℝ) (n : Fin N) :
    nomaEqualRatePower N B L gap τ_t γ n =
      ((2 : ℝ) ^ ((gap + 1) * L / (B * τ_t)) - 1) *
        ((2 : ℝ) ^ ((gap + 1) * L / (B * τ_t))) ^ (N - 1 - n.val) / γ n := by
  unfold nomaEqualRatePower
  rfl

private theorem nomaEqualRate_ico_sum (N : ℕ) (r : ℝ) :
    ∀ m : ℕ, m ≤ N → 1 + ∑ i ∈ Finset.Ico m N, (r - 1) * r ^ (N - 1 - i) = r ^ (N - m) := by
  intro m hm
  induction hd : N - m generalizing m with
  | zero =>
    have hmN : m = N := by omega
    subst hmN
    simp
  | succ d ih =>
    have hm_lt : m < N := by omega
    have hsplit : Finset.Ico m N = insert m (Finset.Ico (m + 1) N) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : m ∉ Finset.Ico (m + 1) N := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ← add_assoc, add_comm (1 : ℝ) _, add_assoc,
      ih (m + 1) (by omega) (by omega)]
    have hd' : N - 1 - m = d := by omega
    rw [hd', pow_succ]
    ring

private theorem nomaEqualRate_tail_sum (N : ℕ) (r : ℝ) (n : Fin N) :
    1 + ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n.val < k.val),
      (r - 1) * r ^ (N - 1 - k.val) = r ^ (N - 1 - n.val) := by
  have hbij :
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n.val < k.val),
        (r - 1) * r ^ (N - 1 - k.val) =
      ∑ i ∈ Finset.Ico (n.val + 1) N, (r - 1) * r ^ (N - 1 - i) := by
    refine Finset.sum_bij (fun k _ ↦ k.val) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_Ico]
      exact ⟨by omega, k.isLt⟩
    · intro k₁ _ k₂ _ h
      exact Fin.ext h
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      refine ⟨⟨i, hi.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro k _
      rfl
  rw [hbij, nomaEqualRate_ico_sum N r (n.val + 1) (by omega)]
  congr 1
  omega

private theorem nomaEqualRate_total_sum (N : ℕ) (r : ℝ) :
    ∑ k : Fin N, (r - 1) * r ^ (N - 1 - k.val) = r ^ N - 1 := by
  have hico : Finset.Ico 0 N = Finset.range N := by
    ext i
    simp
  have h1 :
      ∑ k : Fin N, (r - 1) * r ^ (N - 1 - k.val) =
        ∑ i ∈ Finset.Ico 0 N, (r - 1) * r ^ (N - 1 - i) := by
    rw [hico, Fin.sum_univ_eq_sum_range (fun i ↦ (r - 1) * r ^ (N - 1 - i))]
  have h2 := nomaEqualRate_ico_sum N r 0 (Nat.zero_le N)
  rw [Nat.sub_zero] at h2
  linarith

/-- Under `nomaEqualRatePower`, every MTCD `n : Fin N` achieves the exact required capacity
`capacityUpperBoundReq gap L τ_b`. -/
theorem nomaCapacity_nomaEqualRatePower {N : ℕ} {B L gap τ_t τ_b : ℝ} {γ : Fin N → ℝ}
    (hB : 0 < B) (hτt : 0 < τ_t) (hτb : 0 < τ_b) (hgap : 0 ≤ gap) (hL : 0 ≤ L)
    (hγ : ∀ k : Fin N, 0 < γ k) (n : Fin N) :
    nomaCapacity N B τ_t τ_b (nomaEqualRatePower N B L gap τ_t γ) γ n =
      capacityUpperBoundReq gap L τ_b := by
  rw [nomaCapacity_apply, nomaSINR_apply, capacityUpperBoundReq_apply]
  set r : ℝ := (2 : ℝ) ^ ((gap + 1) * L / (B * τ_t))
  have hexp_nonneg : 0 ≤ (gap + 1) * L / (B * τ_t) := by positivity
  have hr_ge_one : 1 ≤ r := Real.one_le_rpow (by norm_num) hexp_nonneg
  have hr_pos : 0 < r := by linarith
  have hpow_ne : r ^ (N - 1 - n.val) ≠ 0 := pow_ne_zero _ hr_pos.ne'
  have hterm : ∀ k : Fin N,
      nomaEqualRatePower N B L gap τ_t γ k * γ k = (r - 1) * r ^ (N - 1 - k.val) := by
    intro k
    rw [nomaEqualRatePower_apply, div_mul_cancel₀ _ (hγ k).ne']
  have hdenom :
      1 + ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n.val < k.val),
        nomaEqualRatePower N B L gap τ_t γ k * γ k = r ^ (N - 1 - n.val) := by
    simp_rw [hterm]
    exact nomaEqualRate_tail_sum N r n
  rw [hterm n, hdenom, mul_div_cancel_right₀ _ hpow_ne, add_sub_cancel]
  have hlog : Real.logb 2 r = (gap + 1) * L / (B * τ_t) := by
    dsimp only [r]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  rw [hlog]
  field_simp [hB.ne', hτt.ne', hτb.ne']

/-- When all `N` MTCDs share equal normalized channel gain `γ > 0`, the total transmit power of
`nomaEqualRatePower` equals `nomaMinSumPower N B L gap τ_t γ`. -/
theorem sum_nomaEqualRatePower_const {N : ℕ} {B L gap τ_t γ : ℝ}
    (hB : 0 < B) (hτt : 0 < τ_t) (hγ : 0 < γ) :
    ∑ n : Fin N, nomaEqualRatePower N B L gap τ_t (fun _ ↦ γ) n =
      nomaMinSumPower N B L gap τ_t γ := by
  rw [nomaMinSumPower_apply]
  set r : ℝ := (2 : ℝ) ^ ((gap + 1) * L / (B * τ_t))
  have hBτ : B * τ_t ≠ 0 := (mul_pos hB hτt).ne'
  simp_rw [nomaEqualRatePower_apply]
  rw [← Finset.sum_div, nomaEqualRate_total_sum N r, div_eq_div_iff hγ.ne' hγ.ne']
  have hrN : r ^ N = (2 : ℝ) ^ ((gap + 1) * (N : ℝ) * L / (B * τ_t)) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp [hBτ]
  rw [hrN]

/-- Sufficient condition for `nomaEqualRatePower` to satisfy the PD-NOMA successive interference
cancellation threshold `Φ_th` (Eq. (6)). -/
theorem satisfiesNOMASIC_nomaEqualRatePower {N : ℕ} {B L gap τ_t Φ_th : ℝ} {γ : Fin N → ℝ}
    (hγ : ∀ k : Fin N, 0 < γ k) :
    let r : ℝ := (2 : ℝ) ^ ((gap + 1) * L / (B * τ_t))
    let θ : ℝ := r - 1
    (∀ j : Fin N, j.val + 1 < N → Φ_th ≤ 1 + (θ - 1) * r ^ (N - 1 - j.val)) →
      SatisfiesNOMASIC N (nomaEqualRatePower N B L gap τ_t γ) γ Φ_th := by
  dsimp only
  intro hΦ_th
  rw [satisfiesNOMASIC_iff]
  intro j hj
  set r : ℝ := (2 : ℝ) ^ ((gap + 1) * L / (B * τ_t))
  have hterm : ∀ k : Fin N,
      nomaEqualRatePower N B L gap τ_t γ k * γ k = (r - 1) * r ^ (N - 1 - k.val) := by
    intro k
    rw [nomaEqualRatePower_apply, div_mul_cancel₀ _ (hγ k).ne']
  simp_rw [hterm]
  have htail := nomaEqualRate_tail_sum N r j
  have hbound := hΦ_th j hj
  dsimp only [r] at hbound ⊢
  linarith

/-! ### 3. Average Power Consumption and Sleep-Scheduling Savings (Section V-A, Eq. (44)) -/

/-- Average power consumption `Φ̄` of an MTCD under sleep scheduling with active-mode duty
cycle `ρ`, active circuit power `Φ_w`, idle power `Φ_s`, and switching power `Φ_sc`
(Eq. (44)). -/
noncomputable def avgPowerConsumption (ρ τ_b τ_p Φ_t Φ_w τ_s τ_i Φ_s τ_sc Φ_sc : ℝ) : ℝ :=
  ρ * ((τ_b - τ_p) / τ_b * Φ_t + Φ_w) + ((1 - ρ) / τ_s) * (Φ_s * τ_i + Φ_sc * τ_sc)

/-- Unapplied definitional equality for `avgPowerConsumption`. -/
theorem avgPowerConsumption_def :
    avgPowerConsumption = fun ρ τ_b τ_p Φ_t Φ_w τ_s τ_i Φ_s τ_sc Φ_sc ↦
      ρ * ((τ_b - τ_p) / τ_b * Φ_t + Φ_w) + ((1 - ρ) / τ_s) * (Φ_s * τ_i + Φ_sc * τ_sc) := by
  unfold avgPowerConsumption
  rfl

/-- Pointwise evaluation of `avgPowerConsumption`. -/
@[simp, grind =]
theorem avgPowerConsumption_apply (ρ τ_b τ_p Φ_t Φ_w τ_s τ_i Φ_s τ_sc Φ_sc : ℝ) :
    avgPowerConsumption ρ τ_b τ_p Φ_t Φ_w τ_s τ_i Φ_s τ_sc Φ_sc =
      ρ * ((τ_b - τ_p) / τ_b * Φ_t + Φ_w) + ((1 - ρ) / τ_s) * (Φ_s * τ_i + Φ_sc * τ_sc) := by
  unfold avgPowerConsumption
  rfl

/-- Benchmark average power consumption without sleep scheduling, obtained by setting
`Φ_s = Φ_w` and `Φ_sc = Φ_w` in Eq. (44) (Section V-A). -/
noncomputable def avgPowerConsumptionBenchmark (ρ τ_b τ_p Φ_t Φ_w : ℝ) : ℝ :=
  avgPowerConsumption ρ τ_b τ_p Φ_t Φ_w 1 1 Φ_w 0 Φ_w

/-- Unapplied definitional equality for `avgPowerConsumptionBenchmark`. -/
theorem avgPowerConsumptionBenchmark_def :
    avgPowerConsumptionBenchmark = fun ρ τ_b τ_p Φ_t Φ_w ↦
      avgPowerConsumption ρ τ_b τ_p Φ_t Φ_w 1 1 Φ_w 0 Φ_w := by
  unfold avgPowerConsumptionBenchmark
  rfl

/-- Pointwise evaluation of `avgPowerConsumptionBenchmark`. -/
@[simp, grind =]
theorem avgPowerConsumptionBenchmark_apply (ρ τ_b τ_p Φ_t Φ_w : ℝ) :
    avgPowerConsumptionBenchmark ρ τ_b τ_p Φ_t Φ_w =
      avgPowerConsumption ρ τ_b τ_p Φ_t Φ_w 1 1 Φ_w 0 Φ_w := by
  unfold avgPowerConsumptionBenchmark
  rfl

/-- Simplified expression for `avgPowerConsumptionBenchmark`. -/
theorem avgPowerConsumptionBenchmark_eq (ρ τ_b τ_p Φ_t Φ_w : ℝ) :
    avgPowerConsumptionBenchmark ρ τ_b τ_p Φ_t Φ_w =
      ρ * ((τ_b - τ_p) / τ_b * Φ_t + Φ_w) + (1 - ρ) * Φ_w := by
  rw [avgPowerConsumptionBenchmark_apply, avgPowerConsumption_apply]
  ring

/-- Setting `Φ_s = Φ_w` and `Φ_sc = Φ_w` for any valid sleep partition `τ_s = τ_i + τ_sc > 0`
recovers `avgPowerConsumptionBenchmark` (Section V-A). -/
theorem avgPowerConsumption_eq_benchmark_of_no_sleep {ρ τ_b τ_p Φ_t Φ_w τ_s τ_i τ_sc : ℝ}
    (hτs : 0 < τ_s) (hsplit : τ_s = τ_i + τ_sc) :
    avgPowerConsumption ρ τ_b τ_p Φ_t Φ_w τ_s τ_i Φ_w τ_sc Φ_w =
      avgPowerConsumptionBenchmark ρ τ_b τ_p Φ_t Φ_w := by
  rw [avgPowerConsumption_apply, avgPowerConsumptionBenchmark_eq, hsplit]
  have hsum : τ_i + τ_sc ≠ 0 := by linarith
  field_simp [hsum]

/-- Sleep scheduling strictly reduces average power consumption relative to the non-sleeping
benchmark whenever the server is not permanently busy (`ρ < 1`), `τ_s = τ_i + τ_sc > 0`,
`τ_i > 0`, `τ_sc ≥ 0`, idle power `Φ_s < Φ_w`, and switching power `Φ_sc ≤ Φ_w`. -/
theorem avgPowerConsumption_lt_benchmark {ρ τ_b τ_p Φ_t Φ_w τ_s τ_i Φ_s τ_sc Φ_sc : ℝ}
    (hρ : ρ < 1) (hτs : 0 < τ_s) (hsplit : τ_s = τ_i + τ_sc)
    (hτi : 0 < τ_i) (hτsc : 0 ≤ τ_sc) (hΦs : Φ_s < Φ_w) (hΦsc : Φ_sc ≤ Φ_w) :
    avgPowerConsumption ρ τ_b τ_p Φ_t Φ_w τ_s τ_i Φ_s τ_sc Φ_sc <
      avgPowerConsumptionBenchmark ρ τ_b τ_p Φ_t Φ_w := by
  rw [avgPowerConsumption_apply, avgPowerConsumptionBenchmark_eq]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hgain : 0 < (Φ_w - Φ_s) * τ_i + (Φ_w - Φ_sc) * τ_sc := by
    have h1 : 0 < (Φ_w - Φ_s) * τ_i := mul_pos (sub_pos.mpr hΦs) hτi
    have h2 : 0 ≤ (Φ_w - Φ_sc) * τ_sc := mul_nonneg (sub_nonneg.mpr hΦsc) hτsc
    linarith
  have hdiff :
      (ρ * ((τ_b - τ_p) / τ_b * Φ_t + Φ_w) + (1 - ρ) * Φ_w) -
        (ρ * ((τ_b - τ_p) / τ_b * Φ_t + Φ_w) +
          ((1 - ρ) / τ_s) * (Φ_s * τ_i + Φ_sc * τ_sc)) =
        ((1 - ρ) / τ_s) * ((Φ_w - Φ_s) * τ_i + (Φ_w - Φ_sc) * τ_sc) := by
    have hne : τ_s ≠ 0 := hτs.ne'
    calc
      (ρ * ((τ_b - τ_p) / τ_b * Φ_t + Φ_w) + (1 - ρ) * Φ_w) -
          (ρ * ((τ_b - τ_p) / τ_b * Φ_t + Φ_w) +
            ((1 - ρ) / τ_s) * (Φ_s * τ_i + Φ_sc * τ_sc))
        = ((1 - ρ) / τ_s) * (Φ_w * τ_s - (Φ_s * τ_i + Φ_sc * τ_sc)) := by
          field_simp [hne]
          ring
      _ = ((1 - ρ) / τ_s) * (Φ_w * (τ_i + τ_sc) - (Φ_s * τ_i + Φ_sc * τ_sc)) := by
          rw [hsplit]
      _ = ((1 - ρ) / τ_s) * ((Φ_w - Φ_s) * τ_i + (Φ_w - Φ_sc) * τ_sc) := by
          ring
  have hpos :
      0 < ((1 - ρ) / τ_s) * ((Φ_w - Φ_s) * τ_i + (Φ_w - Φ_sc) * τ_sc) :=
    mul_pos (div_pos h1ρ hτs) hgain
  linarith

/-- Non-vacuous parameter feasibility witness using the Section V-A simulation constants
(`B = 5e6` Hz, `η_p = 0.9`, `τ_p = 0.01` s, `τ_b = 0.04` s, `Φ_w = 0.1` W, `Φ_s = 0.01` W,
`Φ_sc = 0.1` W, `τ_s = 0.01` s, `τ_i = 0.009` s, `τ_sc = 0.001` s) at `λ = 15` pkt/s
(`ρ = 0.6`), `Φ_wp = 4` W, `d = 4` m, `θ_0 = 1`, `a_0 = 2`, `Φ_th = 4` W, and `Φ_t = 5e-5` W. -/
theorem section5a_parameter_feasibility :
    let η_p : ℝ := 0.9
    let Φ_wp : ℝ := 4
    let h_p : ℝ := pathLossChannelGain 1 4 2
    let Φ_th : ℝ := 4
    let τ_p : ℝ := 0.01
    let τ_b : ℝ := 0.04
    let Φ_t : ℝ := 5e-5
    let Φ_w : ℝ := 0.1
    let Φ_s : ℝ := 0.01
    let Φ_sc : ℝ := 0.1
    let τ_s : ℝ := 0.01
    let τ_i : ℝ := 0.009
    let τ_sc : ℝ := 0.001
    let ρ : ℝ := 15 * τ_b
    let Φ_r : ℝ := ehReceivedPower η_p Φ_wp h_p Φ_th
    0 < Φ_r ∧ Φ_r ≤ Φ_th ∧
      0 < ehHarvestedEnergy (fun _ ↦ Φ_r) τ_p ∧
      ehEnergyFeasible τ_b τ_p Φ_t Φ_r ∧
      avgPowerConsumption ρ τ_b τ_p Φ_t Φ_w τ_s τ_i Φ_s τ_sc Φ_sc <
        avgPowerConsumptionBenchmark ρ τ_b τ_p Φ_t Φ_w := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ehReceivedPower_apply, pathLossChannelGain_apply]
    norm_num
  · exact ehReceivedPower_le_cap _ _ _ _
  · rw [ehConstantHarvestedEnergy, ehReceivedPower_apply, pathLossChannelGain_apply]
    norm_num
  · rw [ehEnergyFeasible_iff, ehReceivedPower_apply, pathLossChannelGain_apply]
    norm_num
  · exact avgPowerConsumption_lt_benchmark
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

end

end Papers.arxiv_2112_12326
