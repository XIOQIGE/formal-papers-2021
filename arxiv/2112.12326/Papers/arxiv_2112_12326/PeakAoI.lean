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

public import PaperLib.Probability.Distributions.MixedZTPoisson.Basic
public import PaperLib.Probability.Queueing.BatchWakeupMD1
public import PaperLib.Probability.Queueing.VacationMD1
public import Papers.arxiv_2112_12326.AoIFoundations
public import Papers.arxiv_2112_12326.SystemModel

import Mathlib.Tactic

/-!
# Queue-Theoretic Peak AoI Analysis for TDMA, FDMA, and PD-NOMA

Formalizes the embedded-Markov-chain queueing and closed-form peak Age of Information (AoI)
derivations of Section III-A–C and Appendix A of Fang et al. (`arXiv:2112.12326v1`):

- **TDMA-MV & Lemma 1 (Section III-A(1), Eq. (12)–(21))**: `tdmaSlotDuration`,
  `mvSleepSlotDuration`, `md1SystemDelay`, `lemma1_md1_pgf`, `lemma1_md1_meanQueueLength`,
  Pollaczek–Khinchin equivalence `lemma1_md1_meanSystemDelay`, `mvIdleArrivalsMeasure`,
  `mvWakeupMeasure`, `pgf_mvWakeupMeasure`, Fuhrmann–Cooper factorization `mvDeparturePGF_eq`,
  `mvMeanQueueLength_eq`, `tdmaMVPeakAoI_eq`.
- **TDMA-ST & Lemma 2 (Section III-A(2), Appendix A, Eq. (22)–(26))**: `stWakeupPGF_eq`,
  `stWakeupMean_eq`, `stQueueStep`, `stTransitionKernel_row_zero`,
  `stTransitionKernel_row_succ`, `lemma2_equilibrium_eq` (via `invariant_thresholdMD1Stationary`),
  `lemma2_pgf_series_split`, `lemma2_pgf_functional_eq`, `lemma2_empty_prob`, `lemma2_pgf_eq`,
  `lemma2_st_meanQueueLength`, `tdmaSTPeakAoI_eq`.
- **FDMA, PD-NOMA, and Section V-A Witness (Section III-B–C, Eq. (27)–(30))**:
  `fdmaSlotDuration`, `fdmaMVPeakAoI_eq`, `fdmaSTPeakAoI_eq`, `nomaMVAvgPeakAoI`,
  `nomaMVAvgPeakAoI_const`, `nomaSTAvgPeakAoI`, `nomaSTAvgPeakAoI_const`,
  `peakAoIMV_le_peakAoIST_iff`, `peakAoI_section5a_witness`.

## Main declarations

- **TDMA-MV & Lemma 1**: `tdmaSlotDuration`, `mvSleepSlotDuration`, `md1SystemDelay`,
  `lemma1_md1_pgf`, `lemma1_md1_meanQueueLength`, `lemma1_md1_meanSystemDelay`,
  `mvIdleArrivalsMeasure`, `mvWakeupMeasure`, `pgf_mvWakeupMeasure`, `mvDeparturePGF_eq`,
  `mvMeanQueueLength_eq`, `tdmaMVPeakAoI_eq`, `tdmaMVPeakAoI_slot_eq`.
- **TDMA-ST & Lemma 2**: `stWakeupPGF_eq`, `stWakeupMean_eq`, `stQueueStep`,
  `stQueueStep_eq_thresholdMD1Step`, `stTransitionKernel_row_zero`,
  `stTransitionKernel_row_succ`, `lemma2_equilibrium_eq`, `lemma2_pgf_series_split`,
  `lemma2_pgf_functional_eq`, `lemma2_empty_prob`, `lemma2_pgf_eq`, `lemma2_st_meanQueueLength`,
  `tdmaSTPeakAoI_eq`.
- **FDMA & NOMA**: `fdmaSlotDuration`, `fdmaMVPeakAoI_eq`, `fdmaSTPeakAoI_eq`,
  `nomaMVAvgPeakAoI`, `nomaMVAvgPeakAoI_const`, `nomaSTAvgPeakAoI`, `nomaSTAvgPeakAoI_const`,
  `peakAoIMV_le_peakAoIST_iff`, `peakAoI_section5a_witness`.

## Source correspondence (`AoI_EH_mMTC.tex`)

- TDMA slots (`L382–383`, Fig. 4), Lemma 1 (`eq:pgf_L`, `eq:L`, `eq:D0`,
  `L387–408`): `tdmaSlotDuration`, `mvSleepSlotDuration`, `lemma1_md1_pgf`,
  `lemma1_md1_meanQueueLength`, `md1SystemDelay`, `lemma1_md1_meanSystemDelay`.
- MV distributions, PGF, mean, peak AoI (`eq:L0`–`eq:paoi-1`, `L413–465`): `mvIdleArrivalsMeasure`,
  `mvWakeupMeasure`, `pgf_mvWakeupMeasure`, `mvDeparturePGF_eq`, `mvMeanQueueLength_eq`,
  `tdmaMVPeakAoI_eq`, `tdmaMVPeakAoI_slot_eq`.
- ST wakeup, transition matrix & queue evolution (`eq:TDMA-ST-1`–`eq:paoi-2`, `lemma:MD2-ST`,
  `L474–516`): `stWakeupPGF_eq`, `stWakeupMean_eq`, `stQueueStep`,
  `stQueueStep_eq_thresholdMD1Step`, `stTransitionKernel_row_zero`,
  `stTransitionKernel_row_succ`, `lemma2_st_meanQueueLength`, `tdmaSTPeakAoI_eq`.
- Appendix A (`eq:lemma-2-1`–`eq:lemma-2-4`, `L904–935`):
  `lemma2_equilibrium_eq`, `lemma2_pgf_series_split`, `lemma2_pgf_functional_eq`,
  `lemma2_empty_prob`, `lemma2_pgf_eq`, `lemma2_st_meanQueueLength`.
- FDMA & NOMA (Eq. (27)–(30), `eq:paoi-3`, `eq:paoi-4`, `eq:noma-5`, `eq:paoi-6`, `L517–569`):
  `fdmaSlotDuration`, `fdmaMVPeakAoI_eq`, `fdmaSTPeakAoI_eq`, `nomaMVAvgPeakAoI`,
  `nomaMVAvgPeakAoI_const`, `nomaSTAvgPeakAoI`, `nomaSTAvgPeakAoI_const`.

## Source notes

None. (Minor typographical slips in `AoI_EH_mMTC.tex` — index `k` instead of `m` in the case
guards of `eq:lemma-2-1` and `m - M + 1` in integer convention, `\lambda \tau_n` for
`\lambda_n \tau_b` in `lemma:MD2-ST`, and `A_p^{NS}` for `A_p^{ST}` in `eq:paoi-6` — resolve
directly to `m + 1 < M`, `M - 1 ≤ m`, `m + 1 - M`, and `peakAoIST`.)

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2112_12326

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Nat

public section

/-! ### 1. TDMA-MV, Lemma 1, and MV Peak AoI (Eq. (12)–(21)) -/

/-- Duration of one TDMA frame without idle periods, `τ_b^{TM} = τ_p + N * τ_t` (`L383`). -/
def tdmaSlotDuration (tau_p tau_t : ℝ) (N : ℕ) : ℝ :=
  tau_p + (N : ℝ) * tau_t

/-- Unapplied definitional equality for `tdmaSlotDuration`. -/
theorem tdmaSlotDuration_def :
    tdmaSlotDuration = fun (tau_p tau_t : ℝ) (N : ℕ) ↦ tau_p + (N : ℝ) * tau_t := by
  unfold tdmaSlotDuration; rfl

/-- Pointwise evaluation of `tdmaSlotDuration`. -/
@[simp, grind =]
theorem tdmaSlotDuration_apply (tau_p tau_t : ℝ) (N : ℕ) :
    tdmaSlotDuration tau_p tau_t N = tau_p + (N : ℝ) * tau_t := by
  unfold tdmaSlotDuration; rfl

/-- Nonnegativity of `tdmaSlotDuration` when `0 ≤ tau_p` and `0 ≤ tau_t`. -/
theorem tdmaSlotDuration_nonneg {tau_p tau_t : ℝ} (hτp : 0 ≤ tau_p) (hτt : 0 ≤ tau_t)
    (N : ℕ) : 0 ≤ tdmaSlotDuration tau_p tau_t N := by
  rw [tdmaSlotDuration_apply]; positivity

/-- Positivity of `tdmaSlotDuration` when `0 < tau_p` and `0 ≤ tau_t`. -/
theorem tdmaSlotDuration_pos {tau_p tau_t : ℝ} (hτp : 0 < tau_p) (hτt : 0 ≤ tau_t)
    (N : ℕ) : 0 < tdmaSlotDuration tau_p tau_t N := by
  rw [tdmaSlotDuration_apply]; positivity

/-- Positivity of `tdmaSlotDuration` when `0 ≤ tau_p`, `0 < tau_t`, and `0 < N`. -/
theorem tdmaSlotDuration_pos_of_pos_tx {tau_p tau_t : ℝ} {N : ℕ} (hτp : 0 ≤ tau_p)
    (hτt : 0 < tau_t) (hN : 0 < N) : 0 < tdmaSlotDuration tau_p tau_t N := by
  rw [tdmaSlotDuration_apply]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  positivity

/-- Duration of a single sleep slot under TDMA-MV, `τ_s^{TM} = τ_{sc}^{TM} + τ_i^{TM}`
(`L382` and Fig. 4 `Switch_time_slot.pdf`). -/
def mvSleepSlotDuration (tau_sc tau_i : ℝ) : ℝ :=
  tau_sc + tau_i

/-- Unapplied definitional equality for `mvSleepSlotDuration`. -/
theorem mvSleepSlotDuration_def :
    mvSleepSlotDuration = fun tau_sc tau_i ↦ tau_sc + tau_i := by
  unfold mvSleepSlotDuration; rfl

/-- Pointwise evaluation of `mvSleepSlotDuration`. -/
@[simp, grind =]
theorem mvSleepSlotDuration_apply (tau_sc tau_i : ℝ) :
    mvSleepSlotDuration tau_sc tau_i = tau_sc + tau_i := by
  unfold mvSleepSlotDuration; rfl

/-- Positivity of `mvSleepSlotDuration` when `0 ≤ tau_sc` and `0 < tau_i`. -/
theorem mvSleepSlotDuration_pos {tau_sc tau_i : ℝ} (hτsc : 0 ≤ tau_sc) (hτi : 0 < tau_i) :
    0 < mvSleepSlotDuration tau_sc tau_i := by
  rw [mvSleepSlotDuration_apply]; positivity

/-- Closed-form classical `M/D/1` average system delay
`𝔼[D_0] = τ + (λ τ)^2 / (2 λ (1 - λ τ))` (Eq. (14), `eq:D0`). -/
noncomputable def md1SystemDelay (lam tau : ℝ) : ℝ :=
  tau + (lam * tau) ^ 2 / (2 * lam * (1 - lam * tau))

/-- Unapplied definitional equality for `md1SystemDelay`. -/
theorem md1SystemDelay_def :
    md1SystemDelay = fun lam tau ↦ tau + (lam * tau) ^ 2 / (2 * lam * (1 - lam * tau)) := by
  unfold md1SystemDelay; rfl

/-- Pointwise evaluation of `md1SystemDelay`. -/
@[simp, grind =]
theorem md1SystemDelay_apply (lam tau : ℝ) :
    md1SystemDelay lam tau = tau + (lam * tau) ^ 2 / (2 * lam * (1 - lam * tau)) := by
  unfold md1SystemDelay; rfl

/-- **Lemma 1 (`lemma:MD1-mv`, Eq. (12) `eq:pgf_L`)**: stationary departure-epoch PGF of the
classical `M/D/1` queue with arrival rate `lam > 0`, deterministic service time `tau > 0`, and
`lam * tau < 1` for `|z| ≤ 1`, `z ≠ 1`. -/
theorem lemma1_md1_pgf {lam tau : ℝ} (hlam : 0 < lam) (htau : 0 < tau)
    (hrho : lam * tau < 1) {z : ℝ} (hz : |z| ≤ 1) (hz1 : z ≠ 1) :
    pgf id (md1DepartureStationary ⟨lam * tau, mul_nonneg hlam.le htau.le⟩) z =
      ((1 - lam * tau) * (1 - z) * Real.exp (-(lam - lam * z) * tau)) /
        (Real.exp (-(lam - lam * z) * tau) - z) := by
  set r : ℝ≥0 := ⟨lam * tau, mul_nonneg hlam.le htau.le⟩
  have hr : (r : ℝ) = lam * tau := rfl
  rw [pgf_md1DepartureStationary_eq r (hr ▸ mul_pos hlam htau) (hr ▸ hrho) hz hz1, hr]
  have hexp : (lam * tau) * (z - 1) = -(lam - lam * z) * tau := by ring
  rw [hexp]

/-- **Lemma 1 (`lemma:MD1-mv`, Eq. (13) `eq:L`)**: stationary mean departure-epoch queue length
of the classical `M/D/1` queue, `𝔼[Π] = λ τ + (λ τ)^2 / (2 (1 - λ τ))`. -/
theorem lemma1_md1_meanQueueLength {lam tau : ℝ} (hlam : 0 < lam) (htau : 0 < tau)
    (hrho : lam * tau < 1) :
    ∫ k : ℕ, (k : ℝ) ∂md1DepartureStationary ⟨lam * tau, mul_nonneg hlam.le htau.le⟩ =
      lam * tau + (lam * tau) ^ 2 / (2 * (1 - lam * tau)) := by
  set r : ℝ≥0 := ⟨lam * tau, mul_nonneg hlam.le htau.le⟩
  have hr : (r : ℝ) = lam * tau := rfl
  rw [integral_natCast_md1DepartureStationary r (hr ▸ mul_pos hlam htau) (hr ▸ hrho), hr]

/-- **Lemma 1 (`lemma:MD1-mv`, Eq. (14) `eq:D0`) & Pollaczek–Khinchin equivalence**: by Little's
law, dividing the `M/D/1` stationary mean queue length by `lam` yields both `md1SystemDelay lam tau`
and the Pollaczek–Khinchin response time of `mg1StationaryWait lam (Measure.dirac tau)`. -/
theorem lemma1_md1_meanSystemDelay {lam tau : ℝ} (hlam : 0 < lam) (htau : 0 < tau)
    (hrho : lam * tau < 1) :
    lam⁻¹ *
          (∫ k : ℕ, (k : ℝ) ∂md1DepartureStationary ⟨lam * tau, mul_nonneg hlam.le htau.le⟩) =
        md1SystemDelay lam tau ∧
      lam⁻¹ *
          (∫ k : ℕ, (k : ℝ) ∂md1DepartureStationary ⟨lam * tau, mul_nonneg hlam.le htau.le⟩) =
        (∫ w, w ∂mg1StationaryWait lam (Measure.dirac tau)) + (∫ s, s ∂Measure.dirac tau) := by
  rw [inv_mul_eq_div, md1SystemDelay_apply]
  exact ⟨md1_meanQueueLength_div_eq hlam htau hrho,
    md1_meanQueueLength_eq_mul_meanResponseTime hlam htau hrho⟩

/-- Distribution of the number of packets generated during a single idle period of duration `tau_s`
at Poisson arrival rate `lam` (`Π_{v,n}^0`, Eq. (15) `eq:L0`). -/
noncomputable def mvIdleArrivalsMeasure (lam tau_s : ℝ) : Measure ℕ :=
  poissonMeasure (Real.toNNReal (lam * tau_s))

/-- Unapplied definitional equality for `mvIdleArrivalsMeasure`. -/
theorem mvIdleArrivalsMeasure_def :
    mvIdleArrivalsMeasure = fun lam tau_s ↦ poissonMeasure (Real.toNNReal (lam * tau_s)) := by
  unfold mvIdleArrivalsMeasure; rfl

/-- Evaluation of `mvIdleArrivalsMeasure` on a measurable set `s`. -/
@[simp, grind =]
theorem mvIdleArrivalsMeasure_apply (lam tau_s : ℝ) (s : Set ℕ) :
    mvIdleArrivalsMeasure lam tau_s s = poissonMeasure (Real.toNNReal (lam * tau_s)) s := by
  unfold mvIdleArrivalsMeasure; rfl

/-- `mvIdleArrivalsMeasure lam tau_s` is always a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_mvIdleArrivalsMeasure (lam tau_s : ℝ) :
    IsProbabilityMeasure (mvIdleArrivalsMeasure lam tau_s) := by
  rw [mvIdleArrivalsMeasure_def]; infer_instance

/-- Exact Poisson PMF of `mvIdleArrivalsMeasure` matching Eq. (15) (`eq:L0`) when `0 ≤ lam` and
`0 ≤ tau_s`. -/
theorem mvIdleArrivalsMeasure_real_singleton {lam tau_s : ℝ} (hlam : 0 ≤ lam) (hτs : 0 ≤ tau_s)
    (m : ℕ) :
    (mvIdleArrivalsMeasure lam tau_s).real {m} =
      (lam * tau_s) ^ m * Real.exp (-(lam * tau_s)) / (m ! : ℝ) := by
  rw [mvIdleArrivalsMeasure_def]; dsimp only
  rw [poissonMeasure_real_singleton]
  have hcoe : ((Real.toNNReal (lam * tau_s) : ℝ≥0) : ℝ) = lam * tau_s :=
    Real.coe_toNNReal (lam * tau_s) (mul_nonneg hlam hτs)
  rw [hcoe]; ring

/-- Distribution of the wakeup batch size `Π_{v,n}` at the start of an active period under the MV
policy (zero-truncated Poisson law of mean `lam * tau_s`, Eq. (16) `eq:L2`). -/
noncomputable def mvWakeupMeasure (lam tau_s : ℝ) : Measure ℕ :=
  ztPoissonMeasure (Real.toNNReal (lam * tau_s))

/-- Unapplied definitional equality for `mvWakeupMeasure`. -/
theorem mvWakeupMeasure_def :
    mvWakeupMeasure = fun lam tau_s ↦ ztPoissonMeasure (Real.toNNReal (lam * tau_s)) := by
  unfold mvWakeupMeasure; rfl

/-- Evaluation of `mvWakeupMeasure` on a measurable set `s`. -/
@[simp, grind =]
theorem mvWakeupMeasure_apply (lam tau_s : ℝ) (s : Set ℕ) :
    mvWakeupMeasure lam tau_s s = ztPoissonMeasure (Real.toNNReal (lam * tau_s)) s := by
  unfold mvWakeupMeasure; rfl

/-- `mvWakeupMeasure lam tau_s` is always a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_mvWakeupMeasure (lam tau_s : ℝ) :
    IsProbabilityMeasure (mvWakeupMeasure lam tau_s) := by
  rw [mvWakeupMeasure_def]; infer_instance

/-- `mvWakeupMeasure` assigns zero probability to `{0}`. -/
@[simp]
theorem mvWakeupMeasure_real_singleton_zero (lam tau_s : ℝ) :
    (mvWakeupMeasure lam tau_s).real {0} = 0 := by
  rw [mvWakeupMeasure_def]
  exact ztPoissonMeasure_real_singleton_zero _

/-- Exact zero-truncated Poisson PMF of `mvWakeupMeasure` matching Eq. (16) (`eq:L2`) for `1 ≤ m`,
`0 < lam`, and `0 < tau_s`. -/
theorem mvWakeupMeasure_real_singleton {lam tau_s : ℝ} (hlam : 0 < lam) (hτs : 0 < tau_s)
    {m : ℕ} (hm : 1 ≤ m) :
    (mvWakeupMeasure lam tau_s).real {m} =
      (lam * tau_s) ^ m * Real.exp (-(lam * tau_s)) /
        ((m ! : ℝ) * (1 - (mvIdleArrivalsMeasure lam tau_s).real {0})) := by
  set α : ℝ≥0 := Real.toNNReal (lam * tau_s)
  have hα_pos : 0 < lam * tau_s := mul_pos hlam hτs
  have hα_ne : α ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal _ hα_pos.le, NNReal.coe_zero] at this
    exact hα_pos.ne' this
  have hcoe : (α : ℝ) = lam * tau_s := Real.coe_toNNReal _ hα_pos.le
  rw [mvWakeupMeasure_def]; dsimp only
  rw [ztPoissonMeasure_real_singleton_exp_neg hα_ne (by omega : m ≠ 0), hcoe,
    mvIdleArrivalsMeasure_real_singleton hlam.le hτs.le 0]
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
  ring

/-- **PGF of the MV wakeup batch (Eq. (17) `eq:PGF-2`)**:
`pgf id (mvWakeupMeasure lam tau_s) z = (exp (lam * tau_s * z) - 1) / (exp (lam * tau_s) - 1)`
for `0 < lam`, `0 < tau_s`, and `z : ℝ`. -/
theorem pgf_mvWakeupMeasure {lam tau_s : ℝ} (hlam : 0 < lam) (hτs : 0 < tau_s) (z : ℝ) :
    pgf id (mvWakeupMeasure lam tau_s) z =
      (Real.exp (lam * tau_s * z) - 1) / (Real.exp (lam * tau_s) - 1) := by
  have hα_pos : 0 < lam * tau_s := mul_pos hlam hτs
  have hcoe : ((Real.toNNReal (lam * tau_s) : ℝ≥0) : ℝ) = lam * tau_s :=
    Real.coe_toNNReal _ hα_pos.le
  rw [mvWakeupMeasure_def]; dsimp only
  rw [pgf_ztPoissonMeasure, hcoe, ztpPgfFun_of_ne_zero hα_pos.ne']

/-- **Fuhrmann–Cooper PGF factorization (Eq. (18)–(19) `eq:pgf1`, `eq:L3`)**: the departure-epoch
PGF of `mvMD1Stationary r α` factors into the classical `M/D/1` PGF
`pgf id (md1DepartureStationary r) z` times the normalized residual-vacation generating function. -/
theorem mvDeparturePGF_eq {lam tau_b tau_s : ℝ} (hlam : 0 < lam) (hτb : 0 < tau_b)
    (hrho : lam * tau_b < 1) (hτs : 0 < tau_s) {z : ℝ} (hz : |z| ≤ 1) (hz1 : z ≠ 1) :
    pgf id (mvMD1Stationary ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩
        ⟨lam * tau_s, mul_nonneg hlam.le hτs.le⟩) z =
      pgf id (md1DepartureStationary ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩) z *
        ((1 - pgf id (mvWakeupMeasure lam tau_s) z) /
          ((∫ b : ℕ, (b : ℝ) ∂mvWakeupMeasure lam tau_s) * (1 - z))) := by
  set r : ℝ≥0 := ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩
  set α : ℝ≥0 := ⟨lam * tau_s, mul_nonneg hlam.le hτs.le⟩
  have hr : (r : ℝ) = lam * tau_b := rfl
  have hα_eq : Real.toNNReal (lam * tau_s) = α := by
    ext; exact Real.coe_toNNReal _ (mul_nonneg hlam.le hτs.le)
  rw [mvWakeupMeasure_def]; dsimp only; rw [hα_eq]
  exact pgf_mvMD1Stationary_eq_mul r α (hr ▸ mul_pos hlam hτb) (hr ▸ hrho) hz hz1

/-- **MV stationary mean queue length (Eq. (20) `eq:delay_1`)**:
`𝔼[Π_v^{TM}] = (2 λ τ_b + λ τ_s (1 - λ τ_b) - (λ τ_b)^2) / (2 (1 - λ τ_b))`. -/
theorem mvMeanQueueLength_eq {lam tau_b tau_s : ℝ} (hlam : 0 < lam) (hτb : 0 < tau_b)
    (hrho : lam * tau_b < 1) (hτs : 0 ≤ tau_s) :
    ∫ k : ℕ, (k : ℝ) ∂mvMD1Stationary ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩
        ⟨lam * tau_s, mul_nonneg hlam.le hτs⟩ =
      (2 * lam * tau_b + lam * tau_s * (1 - lam * tau_b) - (lam * tau_b) ^ 2) /
        (2 * (1 - lam * tau_b)) := by
  set r : ℝ≥0 := ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩
  set α : ℝ≥0 := ⟨lam * tau_s, mul_nonneg hlam.le hτs⟩
  have hr : (r : ℝ) = lam * tau_b := rfl
  have hα : (α : ℝ) = lam * tau_s := rfl
  rw [integral_natCast_mvMD1Stationary_eq_div r α (hr ▸ mul_pos hlam hτb) (hr ▸ hrho), hr, hα]
  ring

/-- **TDMA-MV average peak AoI (Eq. (21) `eq:paoi-1`)**: combining the mean inter-generation
interval `λ⁻¹` and Little's law system delay `λ⁻¹ * 𝔼[Π_v^{TM}]` yields
`peakAoIMV lam tau_b tau_s`. -/
theorem tdmaMVPeakAoI_eq {lam tau_b tau_s : ℝ} (hlam : 0 < lam) (hτb : 0 < tau_b)
    (hrho : lam * tau_b < 1) (hτs : 0 ≤ tau_s) :
    lam⁻¹ + lam⁻¹ * (∫ k : ℕ, (k : ℝ) ∂mvMD1Stationary
        ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩ ⟨lam * tau_s, mul_nonneg hlam.le hτs⟩) =
      peakAoIMV lam tau_b tau_s := by
  set r : ℝ≥0 := ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩
  set α : ℝ≥0 := ⟨lam * tau_s, mul_nonneg hlam.le hτs⟩
  have hr : (r : ℝ) = lam * tau_b := rfl
  have hα : (α : ℝ) = lam * tau_s := rfl
  rw [integral_natCast_mvMD1Stationary r α (hr ▸ mul_pos hlam hτb) (hr ▸ hrho),
    hr, hα, peakAoIMV_apply]
  have h1 : 1 - lam * tau_b ≠ 0 := sub_ne_zero.mpr hrho.ne'
  field_simp [hlam.ne', h1]; ring

/-- Specialization of `tdmaMVPeakAoI_eq` to `tau_b = tdmaSlotDuration tau_p tau_t N`. -/
theorem tdmaMVPeakAoI_slot_eq {lam tau_p tau_t tau_s : ℝ} {N : ℕ}
    (hlam : 0 < lam) (hτb : 0 < tdmaSlotDuration tau_p tau_t N)
    (hrho : lam * tdmaSlotDuration tau_p tau_t N < 1) (hτs : 0 ≤ tau_s) :
    lam⁻¹ + lam⁻¹ * (∫ k : ℕ, (k : ℝ) ∂mvMD1Stationary
        ⟨lam * tdmaSlotDuration tau_p tau_t N, mul_nonneg hlam.le hτb.le⟩
        ⟨lam * tau_s, mul_nonneg hlam.le hτs⟩) =
      peakAoIMV lam (tdmaSlotDuration tau_p tau_t N) tau_s :=
  tdmaMVPeakAoI_eq hlam hτb hrho hτs

/-! ### 2. TDMA-ST, Lemma 2, and Appendix A (Eq. (22)–(26)) -/

/-- **PGF of the ST wakeup batch (Eq. (22) `eq:TDMA-ST-1`, `L475–480`)**: under the `M`-threshold
startup policy, the deterministic batch size `Measure.dirac M` has generating function
`Π_b^{ST}(z) = z ^ M`. -/
theorem stWakeupPGF_eq (M : ℕ) (z : ℝ) : pgf id (Measure.dirac M) z = z ^ M := by
  simp [pgf_def]

/-- **Mean of the ST wakeup batch (Eq. (22) `eq:TDMA-ST-1`, `L475–480`)**:
`𝔼[Π_b^{ST}] = M`. -/
theorem stWakeupMean_eq (M : ℕ) : ∫ b : ℕ, (b : ℝ) ∂(Measure.dirac M) = (M : ℝ) := by
  simp

/-- Embedded departure-epoch queue-length update under the `M`-threshold startup policy:
`Π^{ST,[i+1]} = max(Π^{ST,[i]}, 0) + M * 𝟙_{Π^{ST,[i]} ≤ 0} - 1 + θ^{[i]}` (Eq. (23)
`eq:TDMA-ST-2`). -/
def stQueueStep (M prev arrivals : ℕ) : ℕ :=
  max prev 0 + (if prev ≤ 0 then M else 0) - 1 + arrivals

/-- Unapplied definitional equality for `stQueueStep`. -/
theorem stQueueStep_def :
    stQueueStep = fun M prev arrivals ↦
      max prev 0 + (if prev ≤ 0 then M else 0) - 1 + arrivals := by
  unfold stQueueStep; rfl

/-- Pointwise evaluation of `stQueueStep`. -/
@[simp, grind =]
theorem stQueueStep_apply (M prev arrivals : ℕ) :
    stQueueStep M prev arrivals = max prev 0 + (if prev ≤ 0 then M else 0) - 1 + arrivals := by
  unfold stQueueStep; rfl

/-- Exact agreement between `stQueueStep` (Eq. (23) `eq:TDMA-ST-2`) and `thresholdMD1Step`. -/
theorem stQueueStep_eq_thresholdMD1Step (M prev arrivals : ℕ) :
    stQueueStep M prev arrivals = thresholdMD1Step M prev arrivals := by
  rw [stQueueStep_apply]; cases prev <;> simp

/-- **Row `0` of the TDMA-ST embedded Markov chain transition matrix `P_n^{ST}` (Eq. (24)
`eq:TDMA-ST-3`, `L487–496`)**: from an empty departure state `0`, transitioning to `k` has
probability `0` for `k + 1 < M` and `(poissonMeasure r).real {k + 1 - M}` otherwise. -/
theorem stTransitionKernel_row_zero (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    (thresholdMD1Kernel r M 0).real {k} =
      if k + 1 < M then 0 else (poissonMeasure r).real {k + 1 - M} := by
  rw [Measure.real_def, thresholdMD1Kernel_apply_singleton_zero r hM k]
  split_ifs
  · simp
  · exact ENNReal.toReal_ofReal measureReal_nonneg

/-- **Positive row `m + 1` of the TDMA-ST embedded Markov chain transition matrix `P_n^{ST}`
(Eq. (24) `eq:TDMA-ST-3`, `L487–496`)**: from state `m + 1`, transitioning to `k` has probability
`0` for `k < m` and `(poissonMeasure r).real {k - m}` otherwise. -/
theorem stTransitionKernel_row_succ (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) (m k : ℕ) :
    (thresholdMD1Kernel r M (m + 1)).real {k} =
      if k < m then 0 else (poissonMeasure r).real {k - m} := by
  rw [Measure.real_def, thresholdMD1Kernel_apply_singleton_succ r hM m k]
  split_ifs
  · simp
  · exact ENNReal.toReal_ofReal measureReal_nonneg

/-- **Appendix A Stationary Equilibrium Equations (Eq. `eq:lemma-2-1`, `L907–914`)**:
derived directly from `invariant_thresholdMD1Stationary` via `Measure.bind_apply` and
`lintegral_countable'`. For `m + 1 < M` (i.e., `0 ≤ m ≤ M - 2`), the empty-state wakeup term is
absent; for `M - 1 ≤ m`, it contributes `π_0 * θ_{m + 1 - M}`. -/
theorem lemma2_equilibrium_eq (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) (hr0 : 0 < (r : ℝ))
    (hr1 : (r : ℝ) < 1) (m : ℕ) :
    (m + 1 < M →
      (thresholdMD1Stationary r M).real {m} =
        ∑ i ∈ Finset.Icc 1 (m + 1),
          (thresholdMD1Stationary r M).real {i} * (poissonMeasure r).real {m + 1 - i}) ∧
    (M - 1 ≤ m →
      (thresholdMD1Stationary r M).real {m} =
        (thresholdMD1Stationary r M).real {0} * (poissonMeasure r).real {m + 1 - M} +
          ∑ i ∈ Finset.Icc 1 (m + 1),
            (thresholdMD1Stationary r M).real {i} * (poissonMeasure r).real {m + 1 - i}) := by
  set π := thresholdMD1Stationary r M
  have hprob : IsProbabilityMeasure π :=
    isProbabilityMeasure_thresholdMD1Stationary r hM hr0 hr1
  have hinv : (thresholdMD1Kernel r M).Invariant π :=
    invariant_thresholdMD1Stationary r hM hr0 hr1
  have hmk : IsMarkovKernel (thresholdMD1Kernel r M) :=
    isMarkovKernel_thresholdMD1Kernel r hM
  let f : ℕ → ℝ≥0∞ := fun n ↦ π {n} * thresholdMD1Kernel r M n {m}
  have hmeas : π {m} = ∑' n : ℕ, f n := by
    conv_lhs => rw [← hinv.def]
    rw [Measure.bind_apply (measurableSet_singleton m) (Kernel.aemeasurable _),
      lintegral_countable']
    exact tsum_congr fun n ↦ by dsimp only [f]; rw [mul_comm]
  have hvanish : ∀ n ∉ Finset.range (m + 2), f n = 0 := by
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hjm : m < j := by omega
    dsimp only [f]
    rw [hj, thresholdMD1Kernel_apply_singleton_succ r hM j m, ite_eq_left hjm, ENNReal.ofReal_zero,
      mul_zero]
  rw [tsum_eq_sum hvanish, Finset.sum_range_succ'] at hmeas
  have hreal :
      π.real {m} =
        (if m + 1 < M then 0 else π.real {0} * (poissonMeasure r).real {m + 1 - M}) +
          ∑ j ∈ Finset.range (m + 1), π.real {j + 1} * (poissonMeasure r).real {m - j} := by
    rw [Measure.real_def, hmeas]
    have hf_ne_top (n : ℕ) : f n ≠ ⊤ := by
      dsimp only [f]
      exact ENNReal.mul_ne_top (measure_ne_top π {n})
        (measure_ne_top (thresholdMD1Kernel r M n) {m})
    have hsum_ne_top : (∑ j ∈ Finset.range (m + 1), f (j + 1)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun j _ ↦ hf_ne_top (j + 1)
    rw [ENNReal.toReal_add hsum_ne_top (hf_ne_top 0), add_comm,
      ENNReal.toReal_sum (fun j _ ↦ hf_ne_top (j + 1))]
    congr 1
    · dsimp only [f]
      rw [thresholdMD1Kernel_apply_singleton_zero r hM m, ENNReal.toReal_mul]
      split_ifs with hlt
      · simp
      · rw [ENNReal.toReal_ofReal measureReal_nonneg]; rfl
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      dsimp only [f]
      rw [thresholdMD1Kernel_apply_singleton_succ r hM j m, ite_eq_right (by omega),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal measureReal_nonneg]; rfl
  have himg : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).image (· + 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨i - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩⟩
  have hIcc :
      ∑ i ∈ Finset.Icc 1 (m + 1), π.real {i} * (poissonMeasure r).real {m + 1 - i} =
        ∑ j ∈ Finset.range (m + 1), π.real {j + 1} * (poissonMeasure r).real {m - j} := by
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [show m + 1 - (j + 1) = m - j by omega]
  rw [← hIcc] at hreal
  exact ⟨fun hlt ↦ by rwa [ite_eq_left hlt, zero_add] at hreal,
    fun hge ↦ by rwa [ite_eq_right (by omega)] at hreal⟩

/-- **Appendix A PGF Series Split (Eq. `eq:lemma-2-2` line 1, `L918`)**: expanding `pgf id π z`
into `m ≥ M - 1` and `0 ≤ m ≤ M - 2` via `lemma2_equilibrium_eq` for `1 ≤ M`, `0 < r < 1`, and
`|z| ≤ 1`. -/
theorem lemma2_pgf_series_split (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) (hr0 : 0 < (r : ℝ))
    (hr1 : (r : ℝ) < 1) {z : ℝ} (hz : |z| ≤ 1) :
    pgf id (thresholdMD1Stationary r M) z =
      (∑' k : ℕ, z ^ (k + (M - 1)) *
        ((thresholdMD1Stationary r M).real {0} * (poissonMeasure r).real {k} +
          ∑ j ∈ Finset.Icc 1 (k + M),
            (thresholdMD1Stationary r M).real {j} * (poissonMeasure r).real {k + M - j})) +
        ∑ i ∈ Finset.range (M - 1), z ^ i *
          ∑ j ∈ Finset.Icc 1 (i + 1),
            (thresholdMD1Stationary r M).real {j} * (poissonMeasure r).real {i + 1 - j} := by
  set π := thresholdMD1Stationary r M
  have hprob : IsProbabilityMeasure π :=
    isProbabilityMeasure_thresholdMD1Stationary r hM hr0 hr1
  have hsumm : Summable fun m : ℕ ↦ π.real {m} * z ^ m := (hasSum_pgf π hz).summable
  rw [pgf_eq_tsum π hz, ← hsumm.sum_add_tsum_nat_add (M - 1), add_comm]
  congr 1
  · refine tsum_congr fun k ↦ ?_
    have heq := (lemma2_equilibrium_eq r hM hr0 hr1 (k + (M - 1))).2 le_add_self
    have hk1 : k + (M - 1) + 1 - M = k := by omega
    have hk2 : k + (M - 1) + 1 = k + M := by omega
    rw [heq, hk1, hk2, mul_comm]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [(lemma2_equilibrium_eq r hM hr0 hr1 i).1 (by omega), mul_comm]

/-- **Appendix A PGF Functional Equation (Eq. `eq:lemma-2-2` line 2, `L919`, cleared form)**:
for `1 ≤ M`, `0 < lam`, `0 < tau_b`, `lam * tau_b < 1`, and `|z| ≤ 1`,
`z * pgf id π z = ((pgf id π z - π_0) + π_0 * z^M) * exp(-lam * tau_b * (1 - z))`. -/
theorem lemma2_pgf_functional_eq {lam tau_b : ℝ} {M : ℕ} (hM : 1 ≤ M) (hlam : 0 < lam)
    (hτb : 0 < tau_b) (hrho : lam * tau_b < 1) {z : ℝ} (hz : |z| ≤ 1) :
    let r : ℝ≥0 := ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩
    let π := thresholdMD1Stationary r M
    z * pgf id π z =
      ((pgf id π z - π.real {0}) + π.real {0} * z ^ M) * Real.exp (-(lam * tau_b) * (1 - z)) := by
  dsimp only
  set r : ℝ≥0 := ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩
  have hr : (r : ℝ) = lam * tau_b := rfl
  have hr0 : 0 < (r : ℝ) := hr ▸ mul_pos hlam hτb
  have hr1 : (r : ℝ) < 1 := hr ▸ hrho
  have hprob : IsProbabilityMeasure (thresholdMD1Stationary r M) :=
    isProbabilityMeasure_thresholdMD1Stationary r hM hr0 hr1
  have hfe := pgf_thresholdMD1Stationary_mul_eq r hM hr0 hr1 hz
  rw [← thresholdMD1Stationary_real_singleton_zero r hM hr0 hr1, hr] at hfe
  have hexp : (lam * tau_b) * (z - 1) = -(lam * tau_b) * (1 - z) := by ring
  rw [hexp] at hfe; linarith

/-- Divided form of `lemma2_pgf_functional_eq` for `z ≠ 0` matching Eq. `eq:lemma-2-2` (`L919`). -/
theorem lemma2_pgf_functional_eq_div {lam tau_b : ℝ} {M : ℕ} (hM : 1 ≤ M) (hlam : 0 < lam)
    (hτb : 0 < tau_b) (hrho : lam * tau_b < 1) {z : ℝ} (hz : |z| ≤ 1) (hz0 : z ≠ 0) :
    let r : ℝ≥0 := ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩
    let π := thresholdMD1Stationary r M
    pgf id π z =
      (((pgf id π z - π.real {0}) + π.real {0} * z ^ M) / z) *
        Real.exp (-(lam * tau_b) * (1 - z)) := by
  dsimp only
  have hfe := lemma2_pgf_functional_eq hM hlam hτb hrho hz
  dsimp only at hfe; rw [neg_mul] at hfe; field_simp [hz0]; linarith

/-- **Appendix A Empty-Queue Probability (`L922`)**:
`(thresholdMD1Stationary ⟨lam * tau_b, _⟩ M).real {0} = (1 - lam * tau_b) / M` for `1 ≤ M`,
`0 < lam`, `0 < tau_b`, and `lam * tau_b < 1`. -/
theorem lemma2_empty_prob {lam tau_b : ℝ} {M : ℕ} (hM : 1 ≤ M) (hlam : 0 < lam)
    (hτb : 0 < tau_b) (hrho : lam * tau_b < 1) :
    (thresholdMD1Stationary ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩ M).real {0} =
      (1 - lam * tau_b) / (M : ℝ) := by
  set r : ℝ≥0 := ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩
  have hr : (r : ℝ) = lam * tau_b := rfl
  rw [thresholdMD1Stationary_real_singleton_zero r hM (hr ▸ mul_pos hlam hτb) (hr ▸ hrho), hr]

/-- **Appendix A Closed-Form ST PGF (Eq. `eq:lemma-2-3`, `L925`)**: exact rational-exponential
PGF of `thresholdMD1Stationary ⟨lam * tau_b, _⟩ M` for `1 ≤ M`, `0 < lam`, `0 < tau_b`,
`lam * tau_b < 1`, `|z| ≤ 1`, and `z ≠ 1`. -/
theorem lemma2_pgf_eq {lam tau_b : ℝ} {M : ℕ} (hM : 1 ≤ M) (hlam : 0 < lam)
    (hτb : 0 < tau_b) (hrho : lam * tau_b < 1) {z : ℝ} (hz : |z| ≤ 1) (hz1 : z ≠ 1) :
    pgf id (thresholdMD1Stationary ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩ M) z =
      ((1 - lam * tau_b) * (1 - z) * (1 - z ^ M) * Real.exp (-(lam * tau_b) * (1 - z))) /
        ((M : ℝ) * (Real.exp (-(lam * tau_b) * (1 - z)) - z) * (1 - z)) := by
  set r : ℝ≥0 := ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩
  have hr : (r : ℝ) = lam * tau_b := rfl
  rw [pgf_thresholdMD1Stationary_eq_factored r hM (hr ▸ mul_pos hlam hτb) (hr ▸ hrho) hz hz1, hr]
  have hexp : (lam * tau_b) * (z - 1) = -(lam * tau_b) * (1 - z) := by ring
  rw [hexp]; ring

/-- **Lemma 2 (`lemma:MD2-ST`, Eq. (26) `eq:lemma2-1` / `eq:lemma-2-4`, `L505–513, L928–933`)**:
stationary mean departure-epoch queue length of the `M`-threshold startup `M/D/1` queue for
`1 ≤ M`, `0 < lam`, `0 < tau_b`, and `lam * tau_b < 1`. -/
theorem lemma2_st_meanQueueLength {lam tau_b : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hlam : 0 < lam) (hτb : 0 < tau_b) (hrho : lam * tau_b < 1) :
    ∫ k : ℕ, (k : ℝ) ∂thresholdMD1Stationary ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩ M =
      lam * tau_b + (lam * tau_b) ^ 2 / (2 * (1 - lam * tau_b)) + ((M : ℝ) - 1) / 2 := by
  set r : ℝ≥0 := ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩
  have hr : (r : ℝ) = lam * tau_b := rfl
  rw [integral_natCast_thresholdMD1Stationary r hM (hr ▸ mul_pos hlam hτb) (hr ▸ hrho), hr]

/-- **TDMA-ST average peak AoI (Eq. (25) `eq:paoi-2`, `L498–504`)**: combining `λ⁻¹` and
Little's law delay `λ⁻¹ * 𝔼[Π_n^{ST}]` recovers `peakAoIST lam tau_b (M : ℝ)`. -/
theorem tdmaSTPeakAoI_eq {lam tau_b : ℝ} {M : ℕ} (hM : 1 ≤ M) (hlam : 0 < lam)
    (hτb : 0 < tau_b) (hrho : lam * tau_b < 1) :
    lam⁻¹ + lam⁻¹ * (∫ k : ℕ, (k : ℝ) ∂thresholdMD1Stationary
        ⟨lam * tau_b, mul_nonneg hlam.le hτb.le⟩ M) =
      peakAoIST lam tau_b (M : ℝ) := by
  rw [lemma2_st_meanQueueLength hM hlam hτb hrho, peakAoIST_apply]
  have h1 : 1 - lam * tau_b ≠ 0 := sub_ne_zero.mpr hrho.ne'
  field_simp [hlam.ne', h1]; ring

/-- Specialization of `tdmaSTPeakAoI_eq` to `tau_b = tdmaSlotDuration tau_p tau_t N`. -/
theorem tdmaSTPeakAoI_slot_eq {lam tau_p tau_t : ℝ} {N M : ℕ}
    (hM : 1 ≤ M) (hlam : 0 < lam) (hτb : 0 < tdmaSlotDuration tau_p tau_t N)
    (hrho : lam * tdmaSlotDuration tau_p tau_t N < 1) :
    lam⁻¹ + lam⁻¹ * (∫ k : ℕ, (k : ℝ) ∂thresholdMD1Stationary
        ⟨lam * tdmaSlotDuration tau_p tau_t N, mul_nonneg hlam.le hτb.le⟩ M) =
      peakAoIST lam (tdmaSlotDuration tau_p tau_t N) (M : ℝ) :=
  tdmaSTPeakAoI_eq hM hlam hτb hrho

/-! ### 3. FDMA, PD-NOMA, MV-vs-ST Comparison, and Section V-A Witness (Eq. (27)–(30)) -/

/-- Duration of one FDMA active frame without idle periods, `τ_b^F = τ_p + τ_t`
(Section III-B, `L528` and Fig. `fig:FDMA-1`). -/
def fdmaSlotDuration (tau_p tau_t : ℝ) : ℝ :=
  tau_p + tau_t

/-- Unapplied definitional equality for `fdmaSlotDuration`. -/
theorem fdmaSlotDuration_def :
    fdmaSlotDuration = fun tau_p tau_t ↦ tau_p + tau_t := by
  unfold fdmaSlotDuration; rfl

/-- Pointwise evaluation of `fdmaSlotDuration`. -/
@[simp, grind =]
theorem fdmaSlotDuration_apply (tau_p tau_t : ℝ) :
    fdmaSlotDuration tau_p tau_t = tau_p + tau_t := by
  unfold fdmaSlotDuration; rfl

/-- Positivity of `fdmaSlotDuration` when `0 < tau_p` and `0 ≤ tau_t`. -/
theorem fdmaSlotDuration_pos {tau_p tau_t : ℝ} (hτp : 0 < tau_p) (hτt : 0 ≤ tau_t) :
    0 < fdmaSlotDuration tau_p tau_t := by
  rw [fdmaSlotDuration_apply]; linarith

/-- Positivity of `fdmaSlotDuration` when `0 ≤ tau_p` and `0 < tau_t`. -/
theorem fdmaSlotDuration_pos_of_pos_tx {tau_p tau_t : ℝ} (hτp : 0 ≤ tau_p) (hτt : 0 < tau_t) :
    0 < fdmaSlotDuration tau_p tau_t := by
  rw [fdmaSlotDuration_apply]; linarith

/-- **FDMA-MV average peak AoI (Eq. (27) `eq:paoi-3`, `L529–534`)**: for the `n`-th MTCD with
arrival rate `lam n > 0`, subchannel slot duration `tau_b > 0` (`lam n * tau_b < 1`), and idle
period `tau_s ≥ 0`, `𝔼[A_{p,n}^{FM}] = peakAoIMV (lam n) tau_b tau_s`. -/
theorem fdmaMVPeakAoI_eq {N : ℕ} (lam : Fin N → ℝ) (n : Fin N) {tau_b tau_s : ℝ}
    (hlam : 0 < lam n) (hτb : 0 < tau_b) (hrho : lam n * tau_b < 1) (hτs : 0 ≤ tau_s) :
    (lam n)⁻¹ + (lam n)⁻¹ * (∫ k : ℕ, (k : ℝ) ∂mvMD1Stationary
        ⟨lam n * tau_b, mul_nonneg hlam.le hτb.le⟩ ⟨lam n * tau_s, mul_nonneg hlam.le hτs⟩) =
      peakAoIMV (lam n) tau_b tau_s :=
  tdmaMVPeakAoI_eq hlam hτb hrho hτs

/-- Specialization of `fdmaMVPeakAoI_eq` to `tau_b = fdmaSlotDuration tau_p tau_t`. -/
theorem fdmaMVPeakAoI_slot_eq {N : ℕ} (lam : Fin N → ℝ) (n : Fin N) {tau_p tau_t tau_s : ℝ}
    (hlam : 0 < lam n) (hτb : 0 < fdmaSlotDuration tau_p tau_t)
    (hrho : lam n * fdmaSlotDuration tau_p tau_t < 1) (hτs : 0 ≤ tau_s) :
    (lam n)⁻¹ + (lam n)⁻¹ * (∫ k : ℕ, (k : ℝ) ∂mvMD1Stationary
        ⟨lam n * fdmaSlotDuration tau_p tau_t, mul_nonneg hlam.le hτb.le⟩
        ⟨lam n * tau_s, mul_nonneg hlam.le hτs⟩) =
      peakAoIMV (lam n) (fdmaSlotDuration tau_p tau_t) tau_s :=
  fdmaMVPeakAoI_eq lam n hlam hτb hrho hτs

/-- **FDMA-ST average peak AoI (Eq. (28) `eq:paoi-4`, `L537–542`)**: for the `n`-th MTCD with
arrival rate `lam n > 0`, subchannel slot duration `tau_b > 0` (`lam n * tau_b < 1`), and startup
threshold `1 ≤ M`, `𝔼[A_{p,n}^{FS}] = peakAoIST (lam n) tau_b (M : ℝ)`. -/
theorem fdmaSTPeakAoI_eq {N : ℕ} (lam : Fin N → ℝ) (n : Fin N) {tau_b : ℝ} {M : ℕ}
    (hM : 1 ≤ M) (hlam : 0 < lam n) (hτb : 0 < tau_b) (hrho : lam n * tau_b < 1) :
    (lam n)⁻¹ + (lam n)⁻¹ * (∫ k : ℕ, (k : ℝ) ∂thresholdMD1Stationary
        ⟨lam n * tau_b, mul_nonneg hlam.le hτb.le⟩ M) =
      peakAoIST (lam n) tau_b (M : ℝ) :=
  tdmaSTPeakAoI_eq hM hlam hτb hrho

/-- Specialization of `fdmaSTPeakAoI_eq` to `tau_b = fdmaSlotDuration tau_p tau_t`. -/
theorem fdmaSTPeakAoI_slot_eq {N : ℕ} (lam : Fin N → ℝ) (n : Fin N) {tau_p tau_t : ℝ}
    {M : ℕ} (hM : 1 ≤ M) (hlam : 0 < lam n) (hτb : 0 < fdmaSlotDuration tau_p tau_t)
    (hrho : lam n * fdmaSlotDuration tau_p tau_t < 1) :
    (lam n)⁻¹ + (lam n)⁻¹ * (∫ k : ℕ, (k : ℝ) ∂thresholdMD1Stationary
        ⟨lam n * fdmaSlotDuration tau_p tau_t, mul_nonneg hlam.le hτb.le⟩ M) =
      peakAoIST (lam n) (fdmaSlotDuration tau_p tau_t) (M : ℝ) :=
  fdmaSTPeakAoI_eq lam n hM hlam hτb hrho

/-- Network-averaged peak AoI under PD-NOMA with the MV policy,
`N⁻¹ * ∑ n, A_p^{MV}(λ_n, τ_b, τ_s)` (Eq. (29) `eq:noma-5`). -/
noncomputable def nomaMVAvgPeakAoI (N : ℕ) (lam : Fin N → ℝ) (tau_b tau_s : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, peakAoIMV (lam n) tau_b tau_s

/-- Unapplied definitional equality for `nomaMVAvgPeakAoI`. -/
theorem nomaMVAvgPeakAoI_def :
    nomaMVAvgPeakAoI = fun (N : ℕ) (lam : Fin N → ℝ) (tau_b tau_s : ℝ) ↦
      (N : ℝ)⁻¹ * ∑ n : Fin N, peakAoIMV (lam n) tau_b tau_s := by
  unfold nomaMVAvgPeakAoI; rfl

/-- Pointwise evaluation of `nomaMVAvgPeakAoI`. -/
@[simp, grind =]
theorem nomaMVAvgPeakAoI_apply (N : ℕ) (lam : Fin N → ℝ) (tau_b tau_s : ℝ) :
    nomaMVAvgPeakAoI N lam tau_b tau_s =
      (N : ℝ)⁻¹ * ∑ n : Fin N, peakAoIMV (lam n) tau_b tau_s := by
  unfold nomaMVAvgPeakAoI; rfl

/-- Queue-expectation representation of `nomaMVAvgPeakAoI` across all `N` NOMA MTCDs. -/
theorem nomaMVAvgPeakAoI_eq_mean {N : ℕ} (lam : Fin N → ℝ) {tau_b tau_s : ℝ}
    (hlam : ∀ n : Fin N, 0 < lam n) (hτb : 0 < tau_b)
    (hrho : ∀ n : Fin N, lam n * tau_b < 1) (hτs : 0 ≤ tau_s) :
    (N : ℝ)⁻¹ * ∑ n : Fin N, ((lam n)⁻¹ + (lam n)⁻¹ * (∫ k : ℕ, (k : ℝ) ∂mvMD1Stationary
        ⟨lam n * tau_b, mul_nonneg (hlam n).le hτb.le⟩
        ⟨lam n * tau_s, mul_nonneg (hlam n).le hτs⟩)) =
      nomaMVAvgPeakAoI N lam tau_b tau_s := by
  rw [nomaMVAvgPeakAoI_apply]
  exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun n _ ↦
    tdmaMVPeakAoI_eq (hlam n) hτb (hrho n) hτs)

/-- Homogeneous NOMA-MV reduction (Eq. (29) `eq:noma-5`): when `0 < N` and all MTCDs share
arrival rate `lam0`, `nomaMVAvgPeakAoI N (fun _ ↦ lam0) tau_b tau_s = peakAoIMV lam0 tau_b tau_s`.
-/
theorem nomaMVAvgPeakAoI_const {N : ℕ} (hN : 0 < N) (lam0 tau_b tau_s : ℝ) :
    nomaMVAvgPeakAoI N (fun _ ↦ lam0) tau_b tau_s = peakAoIMV lam0 tau_b tau_s := by
  rw [nomaMVAvgPeakAoI_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN0]

/-- Network-averaged peak AoI under PD-NOMA with the ST policy,
`N⁻¹ * ∑ n, A_p^{ST}(λ_n, τ_b, M)` (Eq. (30) `eq:paoi-6`). -/
noncomputable def nomaSTAvgPeakAoI (N : ℕ) (lam : Fin N → ℝ) (tau_b M : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, peakAoIST (lam n) tau_b M

/-- Unapplied definitional equality for `nomaSTAvgPeakAoI`. -/
theorem nomaSTAvgPeakAoI_def :
    nomaSTAvgPeakAoI = fun (N : ℕ) (lam : Fin N → ℝ) (tau_b M : ℝ) ↦
      (N : ℝ)⁻¹ * ∑ n : Fin N, peakAoIST (lam n) tau_b M := by
  unfold nomaSTAvgPeakAoI; rfl

/-- Pointwise evaluation of `nomaSTAvgPeakAoI`. -/
@[simp, grind =]
theorem nomaSTAvgPeakAoI_apply (N : ℕ) (lam : Fin N → ℝ) (tau_b M : ℝ) :
    nomaSTAvgPeakAoI N lam tau_b M =
      (N : ℝ)⁻¹ * ∑ n : Fin N, peakAoIST (lam n) tau_b M := by
  unfold nomaSTAvgPeakAoI; rfl

/-- Queue-expectation representation of `nomaSTAvgPeakAoI` across all `N` NOMA MTCDs. -/
theorem nomaSTAvgPeakAoI_eq_mean {N M : ℕ} (hM : 1 ≤ M) (lam : Fin N → ℝ) {tau_b : ℝ}
    (hlam : ∀ n : Fin N, 0 < lam n) (hτb : 0 < tau_b)
    (hrho : ∀ n : Fin N, lam n * tau_b < 1) :
    (N : ℝ)⁻¹ * ∑ n : Fin N, ((lam n)⁻¹ + (lam n)⁻¹ * (∫ k : ℕ, (k : ℝ) ∂thresholdMD1Stationary
        ⟨lam n * tau_b, mul_nonneg (hlam n).le hτb.le⟩ M)) =
      nomaSTAvgPeakAoI N lam tau_b (M : ℝ) := by
  rw [nomaSTAvgPeakAoI_apply]
  exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun n _ ↦
    tdmaSTPeakAoI_eq hM (hlam n) hτb (hrho n))

/-- Homogeneous NOMA-ST reduction (Eq. (30) `eq:paoi-6`): when `0 < N` and all MTCDs share
arrival rate `lam0`, `nomaSTAvgPeakAoI N (fun _ ↦ lam0) tau_b M = peakAoIST lam0 tau_b M`. -/
theorem nomaSTAvgPeakAoI_const {N : ℕ} (hN : 0 < N) (lam0 tau_b M : ℝ) :
    nomaSTAvgPeakAoI N (fun _ ↦ lam0) tau_b M = peakAoIST lam0 tau_b M := by
  rw [nomaSTAvgPeakAoI_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN0]

/-- **MV vs. ST policy peak AoI comparison**: for arrival rate `0 < lam`,
`peakAoIMV lam tau_b tau_s ≤ peakAoIST lam tau_b M ↔ lam * tau_s ≤ M - 1`. -/
theorem peakAoIMV_le_peakAoIST_iff {lam : ℝ} (hlam : 0 < lam) (tau_b tau_s M : ℝ) :
    peakAoIMV lam tau_b tau_s ≤ peakAoIST lam tau_b M ↔ lam * tau_s ≤ M - 1 := by
  rw [peakAoIMV_apply, peakAoIST_apply]
  have hcancel : tau_s / 2 ≤ (M - 1) / (2 * lam) ↔ lam * tau_s ≤ M - 1 := by
    have hpos : 0 < 2 * lam := by positivity
    rw [le_div_iff₀ hpos]
    constructor <;> intro h <;> linarith
  constructor <;> intro h
  · exact hcancel.mp (by linarith)
  · linarith [hcancel.mpr h]

/-- Strict MV vs. ST policy peak AoI comparison for `0 < lam`. -/
theorem peakAoIMV_lt_peakAoIST_iff {lam : ℝ} (hlam : 0 < lam) (tau_b tau_s M : ℝ) :
    peakAoIMV lam tau_b tau_s < peakAoIST lam tau_b M ↔ lam * tau_s < M - 1 := by
  rw [peakAoIMV_apply, peakAoIST_apply]
  have hcancel : tau_s / 2 < (M - 1) / (2 * lam) ↔ lam * tau_s < M - 1 := by
    have hpos : 0 < 2 * lam := by positivity
    rw [lt_div_iff₀ hpos]
    constructor <;> intro h <;> linarith
  constructor <;> intro h
  · exact hcancel.mp (by linarith)
  · linarith [hcancel.mpr h]

/-- Non-vacuous Section V-A witness instantiating TDMA, FDMA, and NOMA peak AoI values under both
MV and ST policies on the concrete simulation parameters `N = 10`, `B = 5e6`, `λ = 15`,
`τ_p = 0.01`, `τ_b = 0.04`, `τ_s = 0.01`, and `M = 3`. -/
theorem peakAoI_section5a_witness :
    let N : ℕ := 10
    let M : ℕ := 3
    let lam : ℝ := 15
    let tau_p : ℝ := 0.01
    let tau_t_tdma : ℝ := 0.003
    let tau_t_fdma : ℝ := 0.03
    let tau_b : ℝ := 0.04
    let tau_s : ℝ := 0.01
    let r : ℝ≥0 := ⟨lam * tau_b, by norm_num⟩
    let α : ℝ≥0 := ⟨lam * tau_s, by norm_num⟩
    tdmaSlotDuration tau_p tau_t_tdma N = tau_b ∧
      fdmaSlotDuration tau_p tau_t_fdma = tau_b ∧
      fdmaSubBandwidth 5e6 0 N = 5e5 ∧
      md1SystemDelay lam tau_b = 7 / 100 ∧
      lam⁻¹ + lam⁻¹ * (∫ k : ℕ, (k : ℝ) ∂mvMD1Stationary r α) = 17 / 120 ∧
      lam⁻¹ + lam⁻¹ * (∫ k : ℕ, (k : ℝ) ∂thresholdMD1Stationary r M) = 61 / 300 ∧
      nomaMVAvgPeakAoI N (fun _ ↦ lam) tau_b tau_s = 17 / 120 ∧
      nomaSTAvgPeakAoI N (fun _ ↦ lam) tau_b (M : ℝ) = 61 / 300 ∧
      0 < peakAoIMV lam tau_b tau_s ∧
      peakAoIMV lam tau_b tau_s < peakAoIST lam tau_b (M : ℝ) := by
  dsimp only
  have hlam : (0 : ℝ) < 15 := by norm_num
  have hτb : (0 : ℝ) < 0.04 := by norm_num
  have hrho : (15 : ℝ) * 0.04 < 1 := by norm_num
  have hτs : (0 : ℝ) ≤ 0.01 := by norm_num
  have hτs_pos : (0 : ℝ) < 0.01 := by norm_num
  have hM : (1 : ℕ) ≤ 3 := by omega
  have hN : (0 : ℕ) < 10 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tdmaSlotDuration_apply]; norm_num
  · rw [fdmaSlotDuration_apply]; norm_num
  · rw [fdmaSubBandwidth_zero_guard]; norm_num
  · rw [md1SystemDelay_apply]; norm_num
  · rw [tdmaMVPeakAoI_eq hlam hτb hrho hτs, peakAoIMV_apply]; norm_num
  · rw [tdmaSTPeakAoI_eq hM hlam hτb hrho, peakAoIST_apply]; norm_num
  · rw [nomaMVAvgPeakAoI_const hN, peakAoIMV_apply]; norm_num
  · rw [nomaSTAvgPeakAoI_const hN, peakAoIST_apply]; norm_num
  · exact peakAoIMV_pos hlam hτb.le hrho hτs_pos.le
  · rw [peakAoIMV_lt_peakAoIST_iff hlam]; norm_num

end

end Papers.arxiv_2112_12326
