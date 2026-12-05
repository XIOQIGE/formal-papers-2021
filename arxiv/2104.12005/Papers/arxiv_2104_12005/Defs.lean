module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavlos S. Bouzinis, Panagiotis D. Diamantoulakis,
and George K. Karagiannidis, "Wireless Federated Learning (WFL) for 6G Networks - Part II:
The Compute-then-Transmit NOMA Paradigm", arXiv:2104.12005 (v1),
https://arxiv.org/abs/2104.12005. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Compute-then-Transmit NOMA for Wireless Federated Learning: Core Definitions

Core mathematical objects, channel-capacity functionals, and optimization feasibility predicates for
the Compute-then-Transmit NOMA (`CT-NOMA`) protocol in wireless federated learning (`WFL`).

## Main declarations

* `Papers.arxiv_2104_12005.WflNetwork`,
  `Papers.arxiv_2104_12005.IsWellPosed`,
  `Papers.arxiv_2104_12005.channelGainOfFading`: network parameters, standing
  positivity conditions, and fading channel gain $g_n = \lvert h_n \rvert^2 d_n^{-2}$.
* `Papers.arxiv_2104_12005.localCompTime`,
  `Papers.arxiv_2104_12005.localCompEnergy`,
  `Papers.arxiv_2104_12005.localCompEnergyOfTime`: local computation time
  $\tau_n = c_n D_n / f_n$ and energy $E_n^{\mathrm{comp}} = \zeta c_n D_n f_n^2$.
* `Papers.arxiv_2104_12005.fdoSinr`,
  `Papers.arxiv_2104_12005.fdoRate`,
  `Papers.arxiv_2104_12005.FdoAchievable`,
  `Papers.arxiv_2104_12005.macCapacityBound`,
  `Papers.arxiv_2104_12005.InMacCapacityRegion`: uplink NOMA rate regions under
  fixed decoding order (`FDO`) and time-sharing (`TS`) / multiple-access channel (`MAC`) capacity.
* `Papers.arxiv_2104_12005.minCompTimeFreq`,
  `Papers.arxiv_2104_12005.minCompTimeEnergy`,
  `Papers.arxiv_2104_12005.tauLow`,
  `Papers.arxiv_2104_12005.PrimaryFeasible`,
  `Papers.arxiv_2104_12005.PrimaryFeasibleNonneg`,
  `Papers.arxiv_2104_12005.optEnergy`,
  `Papers.arxiv_2104_12005.gainCoeff`,
  `Papers.arxiv_2104_12005.ReducedTSFeasible`,
  `Papers.arxiv_2104_12005.SortedSuffixFeasible`,
  `Papers.arxiv_2104_12005.FeasibleAt`: `CT-NOMA` with time-sharing optimization
  and polymatroid suffix reduction.
* `Papers.arxiv_2104_12005.FdoProblemFeasible`,
  `Papers.arxiv_2104_12005.sortedFdoSinr`,
  `Papers.arxiv_2104_12005.sortedFdoRate`,
  `Papers.arxiv_2104_12005.SortedFdoFeasible`,
  `Papers.arxiv_2104_12005.logFdoConstraint`,
  `Papers.arxiv_2104_12005.LogFdoFeasible`,
  `Papers.arxiv_2104_12005.TdmaFeasible`: `CT-NOMA` with fixed decoding order,
  its geometric-programming exponential reformulation, and the `TDMA` benchmark.
* `Papers.arxiv_2104_12005.sampleTwoUserNetwork`: concrete well-posed 2-user
  intended-domain network instantiation.

## Source correspondence

* `FL_NOMA.tex` (`arXiv:2104.12005v1`):
  - Section 2, Eqs. (1)–(3) (lines 75–88): `localCompTime`, `localCompEnergy`,
    `localCompEnergyOfTime`.
  - Section 2.2.1, Eq. (4) (lines 92–98): `channelGainOfFading`, `fdoInterferencePower`,
    `fdoSinr`, `fdoRate`, `FdoAchievable`.
  - Section 2.2.2, Eq. (5) `` (lines 99–104): `macCapacityBound`,
    `InMacCapacityRegion`.
  - Section 3 & Section 3.1, Eqs. (6)–(14) (``, ``,
    ``, ``, ``, ``,
    lines 120–177): `minCompTimeFreq`, `minCompTimeEnergy`, `tauLow`, `PrimaryFeasible`,
    `PrimaryFeasibleNonneg`, `optEnergy`, `gainCoeff`, `ReducedTSFeasible`,
    `SortedSuffixFeasible`, `FeasibleAt`.
  - Section 3.2, Eqs. (20)–(25) (``, ``,
    ``, ``, lines 244–297): `FdoProblemFeasible`,
    `sortedFdoSinr`, `sortedFdoRate`, `SortedFdoFeasible`, `logFdoConstraint`, `LogFdoFeasible`.
  - Section 4 (lines 309–340): `TdmaFeasible`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for source statement discrepancies
formalized in downstream modules).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2104_12005

/-! ### 1. Network Parameters and Standing Positivity -/

/-- Wireless federated learning (`WFL`) network parameters with `N` users: per-user dataset sizes
`D_n`, CPU cycles per sample `c_n`, maximum CPU frequencies `f_n^{\max}`, energy budgets
`E_n^{\max}`, uplink channel gains `g_n`, system bandwidth `B`, noise power spectral density `N_0`,
effective switched capacitance `\zeta`, and common trained model size `Z`. -/
@[ext]
structure WflNetwork (N : ℕ) where
  /-- Number of local data samples `D_n` at user `n`. -/
  dataSamples : Fin N → ℝ
  /-- CPU cycles `c_n` required by user `n` to process one data sample. -/
  cyclesPerSample : Fin N → ℝ
  /-- Maximum available CPU clock frequency `f_n^{\max}` of user `n`. -/
  maxCpuFreq : Fin N → ℝ
  /-- Maximum available energy budget `E_n^{\max}` of user `n`. -/
  maxEnergy : Fin N → ℝ
  /-- Uplink channel power gain `g_n = |h_n|^2 d_n^{-2}` between user `n` and the base station. -/
  channelGain : Fin N → ℝ
  /-- Available system bandwidth `B`. -/
  bandwidth : ℝ
  /-- Noise power spectral density `N_0`. -/
  noisePsd : ℝ
  /-- Processor hardware effective switched capacitance `\zeta`. -/
  switchedCap : ℝ
  /-- Common trained model parameter payload size `Z` uploaded by each user. -/
  modelSize : ℝ

/-- Standing physical positivity assumptions for a `WflNetwork N`: at least one user (`0 < N`) and
strictly positive dataset sizes, cycle counts, CPU frequency caps, energy budgets, channel gains,
bandwidth, noise PSD, switched capacitance, and model payload size. -/
class IsWellPosed {N : ℕ} (net : WflNetwork N) : Prop where
  /-- At least one user participates in the `WFL` round. -/
  n_pos : 0 < N
  /-- Each user has a strictly positive number of data samples. -/
  dataSamples_pos : ∀ n : Fin N, 0 < net.dataSamples n
  /-- Each user requires a strictly positive number of CPU cycles per sample. -/
  cyclesPerSample_pos : ∀ n : Fin N, 0 < net.cyclesPerSample n
  /-- Each user has a strictly positive maximum CPU frequency. -/
  maxCpuFreq_pos : ∀ n : Fin N, 0 < net.maxCpuFreq n
  /-- Each user has a strictly positive maximum energy budget. -/
  maxEnergy_pos : ∀ n : Fin N, 0 < net.maxEnergy n
  /-- Each user has a strictly positive channel gain. -/
  channelGain_pos : ∀ n : Fin N, 0 < net.channelGain n
  /-- The system bandwidth is strictly positive. -/
  bandwidth_pos : 0 < net.bandwidth
  /-- The noise power spectral density is strictly positive. -/
  noisePsd_pos : 0 < net.noisePsd
  /-- The effective switched capacitance is strictly positive. -/
  switchedCap_pos : 0 < net.switchedCap
  /-- The common trained model payload size is strictly positive. -/
  modelSize_pos : 0 < net.modelSize

/-- Uplink channel power gain `g_n = ‖h_n‖^2 * d_n⁻¹ ^ 2` from small-scale fading coefficients
`h_n : ℂ` and user-to-BS distances `d_n : ℝ`. -/
noncomputable def channelGainOfFading {N : ℕ} (h : Fin N → ℂ) (d : Fin N → ℝ) : Fin N → ℝ :=
  fun n ↦ ‖h n‖ ^ 2 * (d n)⁻¹ ^ 2

/-- Definitional unfolding of `channelGainOfFading`. -/
theorem channelGainOfFading_def {N : ℕ} (h : Fin N → ℂ) (d : Fin N → ℝ) (n : Fin N) :
    channelGainOfFading h d n = ‖h n‖ ^ 2 * (d n)⁻¹ ^ 2 :=
  rfl

/-- Positivity of `channelGainOfFading h d n` when `h n ≠ 0` and `d n ≠ 0`. -/
theorem channelGainOfFading_pos {N : ℕ} {h : Fin N → ℂ} {d : Fin N → ℝ} {n : Fin N}
    (hh : h n ≠ 0) (hd : d n ≠ 0) : 0 < channelGainOfFading h d n := by
  rw [channelGainOfFading_def]
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hh)) (sq_pos_of_ne_zero (inv_ne_zero hd))

/-! ### 2. Local Computation Model (Section 2, Eqs. (1)–(3)) -/

/-- Local computation duration `\tau_n = c_n D_n / f_n` for a single local iteration. -/
noncomputable def localCompTime (c D f : ℝ) : ℝ :=
  c * D / f

/-- Definitional unfolding of `localCompTime`. -/
theorem localCompTime_def (c D f : ℝ) : localCompTime c D f = c * D / f :=
  rfl

/-- Local computation energy `E_n^{\mathrm{comp}} = \zeta c_n D_n f_n^2` in terms of CPU
frequency `f_n`. -/
noncomputable def localCompEnergy (ζ c D f : ℝ) : ℝ :=
  ζ * c * D * f ^ 2

/-- Definitional unfolding of `localCompEnergy`. -/
theorem localCompEnergy_def (ζ c D f : ℝ) : localCompEnergy ζ c D f = ζ * c * D * f ^ 2 :=
  rfl

/-- Local computation energy `E_n^{\mathrm{comp}} = \zeta c_n^3 D_n^3 / \tau_n^2` expressed as a
function of local computation time `\tau_n`. -/
noncomputable def localCompEnergyOfTime (ζ c D τ : ℝ) : ℝ :=
  ζ * (c ^ 3 * D ^ 3) / τ ^ 2

/-- Definitional unfolding of `localCompEnergyOfTime`. -/
theorem localCompEnergyOfTime_def (ζ c D τ : ℝ) :
    localCompEnergyOfTime ζ c D τ = ζ * (c ^ 3 * D ^ 3) / τ ^ 2 :=
  rfl

/-! ### 3. Uplink NOMA Rate Regions: FDO and Time-Sharing MAC (Section 2, Eqs. (4)–(5)) -/

/-- Post-SIC inter-user interference power `\sum_{\pi_i > \pi_n} (E_i / t) g_i` experienced by user
`n` under decoding order `\pi`. -/
noncomputable def fdoInterferencePower {N : ℕ} (t : ℝ) (g E : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) (n : Fin N) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ π n < π i), (E i / t) * g i

/-- Definitional unfolding of `fdoInterferencePower`. -/
theorem fdoInterferencePower_def {N : ℕ} (t : ℝ) (g E : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) (n : Fin N) :
    fdoInterferencePower t g E π n =
      ∑ i ∈ Finset.univ.filter (fun i ↦ π n < π i), (E i / t) * g i :=
  rfl

/-- Signal-to-interference-plus-noise ratio (`SINR`) of user `n` under uplink NOMA with fixed
decoding order `\pi`. -/
noncomputable def fdoSinr {N : ℕ} (B N₀ t : ℝ) (g E : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) (n : Fin N) : ℝ :=
  ((E n / t) * g n) / (fdoInterferencePower t g E π n + B * N₀)

/-- Definitional unfolding of `fdoSinr`. -/
theorem fdoSinr_def {N : ℕ} (B N₀ t : ℝ) (g E : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) (n : Fin N) :
    fdoSinr B N₀ t g E π n =
      ((E n / t) * g n) / (fdoInterferencePower t g E π n + B * N₀) :=
  rfl

/-- Maximum transmissible payload size `t B \log_2(1 + \mathrm{SINR}_n)` of user `n` under
uplink NOMA with fixed decoding order `\pi`. -/
noncomputable def fdoRate {N : ℕ} (B N₀ t : ℝ) (g E : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) (n : Fin N) : ℝ :=
  t * B * Real.logb 2 (1 + fdoSinr B N₀ t g E π n)

/-- Definitional unfolding of `fdoRate`. -/
theorem fdoRate_def {N : ℕ} (B N₀ t : ℝ) (g E : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) (n : Fin N) :
    fdoRate B N₀ t g E π n = t * B * Real.logb 2 (1 + fdoSinr B N₀ t g E π n) :=
  rfl

/-- Achievability of per-user payload vector `Z` within transmission window `t` under uplink NOMA
with fixed decoding order `\pi`. -/
def FdoAchievable {N : ℕ} (B N₀ t : ℝ) (g E Z : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) : Prop :=
  ∀ n : Fin N, Z n ≤ fdoRate B N₀ t g E π n

/-- Characterization of `FdoAchievable`. -/
@[simp, grind =]
theorem fdoAchievable_iff {N : ℕ} (B N₀ t : ℝ) (g E Z : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) :
    FdoAchievable B N₀ t g E Z π ↔ ∀ n : Fin N, Z n ≤ fdoRate B N₀ t g E π n :=
  Iff.rfl

/-- Gaussian multiple-access channel (`MAC`) sum-capacity bound
`t B \log_2(1 + (\sum_{i \in S} E_i g_i) / (t B N_0))` for subset `S`. -/
noncomputable def macCapacityBound {N : ℕ} (B N₀ t : ℝ) (g E : Fin N → ℝ)
    (S : Finset (Fin N)) : ℝ :=
  t * B * Real.logb 2 (1 + (∑ i ∈ S, E i * g i) / (t * B * N₀))

/-- Definitional unfolding of `macCapacityBound`. -/
theorem macCapacityBound_def {N : ℕ} (B N₀ t : ℝ) (g E : Fin N → ℝ)
    (S : Finset (Fin N)) :
    macCapacityBound B N₀ t g E S =
      t * B * Real.logb 2 (1 + (∑ i ∈ S, E i * g i) / (t * B * N₀)) :=
  rfl

/-- Membership of payload vector `Z` in the uplink `MAC` capacity region achieved by NOMA with
time-sharing (`TS`): every nonempty subset `S` satisfies `\sum_{i \in S} Z_i \le C(S)`. -/
def InMacCapacityRegion {N : ℕ} (B N₀ t : ℝ) (g E Z : Fin N → ℝ) : Prop :=
  ∀ S : Finset (Fin N), S.Nonempty → ∑ i ∈ S, Z i ≤ macCapacityBound B N₀ t g E S

/-- Characterization of `InMacCapacityRegion`. -/
@[simp, grind =]
theorem inMacCapacityRegion_iff {N : ℕ} (B N₀ t : ℝ) (g E Z : Fin N → ℝ) :
    InMacCapacityRegion B N₀ t g E Z ↔
      ∀ S : Finset (Fin N), S.Nonempty → ∑ i ∈ S, Z i ≤ macCapacityBound B N₀ t g E S :=
  Iff.rfl

/-! ### 4. Time-Sharing Optimization & Polymatroid Reduction (Section 3.1, Eqs. (6)–(14)) -/

/-- CPU-frequency lower bound `a_1 = \max_{n \in \mathcal{N}} (c_n D_n / f_n^{\max})` on the
local computation time `\tau`. -/
noncomputable def minCompTimeFreq {N : ℕ} (net : WflNetwork N) : ℝ :=
  if hN : 0 < N then
    Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      fun n : Fin N ↦ net.cyclesPerSample n * net.dataSamples n / net.maxCpuFreq n
  else 0

/-- Definitional unfolding of `minCompTimeFreq`. -/
theorem minCompTimeFreq_def {N : ℕ} (net : WflNetwork N) :
    minCompTimeFreq net =
      if hN : 0 < N then
        Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
          fun n : Fin N ↦ net.cyclesPerSample n * net.dataSamples n / net.maxCpuFreq n
      else 0 :=
  rfl

/-- Energy-budget lower bound
`a_2 = \max_{n \in \mathcal{N}} \sqrt{\zeta c_n^3 D_n^3 / E_n^{\max}}` on the local computation
time `\tau`. -/
noncomputable def minCompTimeEnergy {N : ℕ} (net : WflNetwork N) : ℝ :=
  if hN : 0 < N then
    Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      fun n : Fin N ↦ Real.sqrt
        (net.switchedCap * (net.cyclesPerSample n ^ 3 * net.dataSamples n ^ 3) /
          net.maxEnergy n)
  else 0

/-- Definitional unfolding of `minCompTimeEnergy`. -/
theorem minCompTimeEnergy_def {N : ℕ} (net : WflNetwork N) :
    minCompTimeEnergy net =
      if hN : 0 < N then
        Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
          fun n : Fin N ↦ Real.sqrt
            (net.switchedCap * (net.cyclesPerSample n ^ 3 * net.dataSamples n ^ 3) /
              net.maxEnergy n)
      else 0 :=
  rfl

/-- Overall lower bound `\tau_{\mathrm{low}} = \max\{a_1, a_2\}` on the local computation time
`\tau`. -/
noncomputable def tauLow {N : ℕ} (net : WflNetwork N) : ℝ :=
  max (minCompTimeFreq net) (minCompTimeEnergy net)

/-- Definitional unfolding of `tauLow`. -/
theorem tauLow_def {N : ℕ} (net : WflNetwork N) :
    tauLow net = max (minCompTimeFreq net) (minCompTimeEnergy net) :=
  rfl

/-- Primary feasibility predicate for `CT-NOMA` with `TS` (with strict positivity `0 < t`):
energy constraints `C_1`, `MAC` capacity constraints `C_2`, and domain bounds `C_3`. -/
def PrimaryFeasible {N : ℕ} (net : WflNetwork N) (τ t : ℝ) (E : Fin N → ℝ) : Prop :=
  (∀ n : Fin N,
    localCompEnergyOfTime net.switchedCap (net.cyclesPerSample n) (net.dataSamples n) τ + E n ≤
      net.maxEnergy n) ∧
  InMacCapacityRegion net.bandwidth net.noisePsd t net.channelGain E (fun _ ↦ net.modelSize) ∧
  minCompTimeFreq net ≤ τ ∧ 0 < t ∧ (∀ n : Fin N, 0 ≤ E n)

/-- Characterization of `PrimaryFeasible`. -/
@[simp, grind =]
theorem primaryFeasible_iff {N : ℕ} (net : WflNetwork N) (τ t : ℝ) (E : Fin N → ℝ) :
    PrimaryFeasible net τ t E ↔
      (∀ n : Fin N,
        localCompEnergyOfTime net.switchedCap (net.cyclesPerSample n) (net.dataSamples n) τ + E n ≤
          net.maxEnergy n) ∧
      InMacCapacityRegion net.bandwidth net.noisePsd t net.channelGain E (fun _ ↦ net.modelSize) ∧
      minCompTimeFreq net ≤ τ ∧ 0 < t ∧ (∀ n : Fin N, 0 ≤ E n) :=
  Iff.rfl

/-- Primary feasibility predicate allowing `0 ≤ t` as written literally in `C_3` (with
totalized `0 * logb 2 _ = 0` at `t = 0`). -/
def PrimaryFeasibleNonneg {N : ℕ} (net : WflNetwork N) (τ t : ℝ) (E : Fin N → ℝ) : Prop :=
  (∀ n : Fin N,
    localCompEnergyOfTime net.switchedCap (net.cyclesPerSample n) (net.dataSamples n) τ + E n ≤
      net.maxEnergy n) ∧
  (∀ S : Finset (Fin N),
    ∑ _i ∈ S, net.modelSize ≤ macCapacityBound net.bandwidth net.noisePsd t net.channelGain E S) ∧
  minCompTimeFreq net ≤ τ ∧ 0 ≤ t ∧ (∀ n : Fin N, 0 ≤ E n)

/-- Characterization of `PrimaryFeasibleNonneg`. -/
@[simp, grind =]
theorem primaryFeasibleNonneg_iff {N : ℕ} (net : WflNetwork N) (τ t : ℝ) (E : Fin N → ℝ) :
    PrimaryFeasibleNonneg net τ t E ↔
      (∀ n : Fin N,
        localCompEnergyOfTime net.switchedCap (net.cyclesPerSample n) (net.dataSamples n) τ + E n ≤
          net.maxEnergy n) ∧
      (∀ S : Finset (Fin N),
        ∑ _i ∈ S, net.modelSize ≤
          macCapacityBound net.bandwidth net.noisePsd t net.channelGain E S) ∧
      minCompTimeFreq net ≤ τ ∧ 0 ≤ t ∧ (∀ n : Fin N, 0 ≤ E n) :=
  Iff.rfl

/-- Saturated transmission energy `E_n(\tau) = E_n^{\max} - \zeta c_n^3 D_n^3 / \tau^2` allocated
by user `n` when local computation takes duration `\tau`. -/
noncomputable def optEnergy {N : ℕ} (net : WflNetwork N) (τ : ℝ) (n : Fin N) : ℝ :=
  net.maxEnergy n -
    localCompEnergyOfTime net.switchedCap (net.cyclesPerSample n) (net.dataSamples n) τ

/-- Definitional unfolding of `optEnergy`. -/
theorem optEnergy_def {N : ℕ} (net : WflNetwork N) (τ : ℝ) (n : Fin N) :
    optEnergy net τ n =
      net.maxEnergy n -
        localCompEnergyOfTime net.switchedCap (net.cyclesPerSample n) (net.dataSamples n) τ :=
  rfl

/-- Effective channel-energy product `A_i(\tau) = E_i(\tau) g_i` for a given computation time
`\tau`. -/
noncomputable def gainCoeff {N : ℕ} (net : WflNetwork N) (τ : ℝ) (n : Fin N) : ℝ :=
  optEnergy net τ n * net.channelGain n

/-- Definitional unfolding of `gainCoeff`. -/
theorem gainCoeff_def {N : ℕ} (net : WflNetwork N) (τ : ℝ) (n : Fin N) :
    gainCoeff net τ n = optEnergy net τ n * net.channelGain n :=
  rfl

/-- Reduced transmission-time feasibility predicate for fixed `\tau`: `0 < t` and all `2^N - 1`
nonempty subset `MAC` constraints hold under `A_i(\tau)`. -/
def ReducedTSFeasible {N : ℕ} (net : WflNetwork N) (τ t : ℝ) : Prop :=
  0 < t ∧
    InMacCapacityRegion net.bandwidth net.noisePsd t net.channelGain (optEnergy net τ)
      (fun _ ↦ net.modelSize)

/-- Characterization of `ReducedTSFeasible`. -/
@[simp, grind =]
theorem reducedTSFeasible_iff {N : ℕ} (net : WflNetwork N) (τ t : ℝ) :
    ReducedTSFeasible net τ t ↔
      0 < t ∧
        InMacCapacityRegion net.bandwidth net.noisePsd t net.channelGain (optEnergy net τ)
          (fun _ ↦ net.modelSize) :=
  Iff.rfl

/-- Polymatroid-reduced suffix feasibility predicate for fixed `\tau`: `0 < t` and the `N` suffix
constraints hold on the nonincreasing rearrangement `TauCeti.decSort (gainCoeff net \tau)`. -/
def SortedSuffixFeasible {N : ℕ} (net : WflNetwork N) (τ t : ℝ) : Prop :=
  0 < t ∧ ∀ n : Fin N,
    ((N - n.val : ℕ) : ℝ) * net.modelSize ≤
      net.bandwidth * t * Real.logb 2
        (1 + (∑ i ∈ Finset.univ.filter (fun i ↦ n ≤ i),
          TauCeti.decSort (gainCoeff net τ) i) / (t * net.bandwidth * net.noisePsd))

/-- Characterization of `SortedSuffixFeasible`. -/
@[simp, grind =]
theorem sortedSuffixFeasible_iff {N : ℕ} (net : WflNetwork N) (τ t : ℝ) :
    SortedSuffixFeasible net τ t ↔
      0 < t ∧ ∀ n : Fin N,
        ((N - n.val : ℕ) : ℝ) * net.modelSize ≤
          net.bandwidth * t * Real.logb 2
            (1 + (∑ i ∈ Finset.univ.filter (fun i ↦ n ≤ i),
              TauCeti.decSort (gainCoeff net τ) i) / (t * net.bandwidth * net.noisePsd)) :=
  Iff.rfl

/-- Strict feasibility predicate for a local computation time `\tau`: `\tau_{\mathrm{low}} \le \tau`
and every suffix sum of `TauCeti.decSort (gainCoeff net \tau)` strictly exceeds the asymptotic
high-`t` rate threshold `z_n N_0 \ln 2`. -/
def FeasibleAt {N : ℕ} (net : WflNetwork N) (τ : ℝ) : Prop :=
  tauLow net ≤ τ ∧ ∀ n : Fin N,
    ((N - n.val : ℕ) : ℝ) * net.modelSize * net.noisePsd * Real.log 2 <
      ∑ i ∈ Finset.univ.filter (fun i ↦ n ≤ i), TauCeti.decSort (gainCoeff net τ) i

/-- Characterization of `FeasibleAt`. -/
@[simp, grind =]
theorem feasibleAt_iff {N : ℕ} (net : WflNetwork N) (τ : ℝ) :
    FeasibleAt net τ ↔
      tauLow net ≤ τ ∧ ∀ n : Fin N,
        ((N - n.val : ℕ) : ℝ) * net.modelSize * net.noisePsd * Real.log 2 <
          ∑ i ∈ Finset.univ.filter (fun i ↦ n ≤ i), TauCeti.decSort (gainCoeff net τ) i :=
  Iff.rfl

/-! ### 5. Fixed Decoding Order (`FDO`), Log-Convex Form, and `TDMA` (Sections 3.2 & 4) -/

/-- General `CT-NOMA` with fixed decoding order (`FDO`) feasibility predicate over all permutations
`\pi : Equiv.Perm (Fin N)`. -/
def FdoProblemFeasible {N : ℕ} (net : WflNetwork N) (τ t : ℝ) (E : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) : Prop :=
  (∀ n : Fin N,
    localCompEnergyOfTime net.switchedCap (net.cyclesPerSample n) (net.dataSamples n) τ + E n ≤
      net.maxEnergy n) ∧
  FdoAchievable net.bandwidth net.noisePsd t net.channelGain E (fun _ ↦ net.modelSize) π ∧
  minCompTimeFreq net ≤ τ ∧ 0 < t ∧ (∀ n : Fin N, 0 ≤ E n)

/-- Characterization of `FdoProblemFeasible`. -/
@[simp, grind =]
theorem fdoProblemFeasible_iff {N : ℕ} (net : WflNetwork N) (τ t : ℝ) (E : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) :
    FdoProblemFeasible net τ t E π ↔
      (∀ n : Fin N,
        localCompEnergyOfTime net.switchedCap (net.cyclesPerSample n) (net.dataSamples n) τ + E n ≤
          net.maxEnergy n) ∧
      FdoAchievable net.bandwidth net.noisePsd t net.channelGain E (fun _ ↦ net.modelSize) π ∧
      minCompTimeFreq net ≤ τ ∧ 0 < t ∧ (∀ n : Fin N, 0 ≤ E n) :=
  Iff.rfl

/-- Signal-to-interference-plus-noise ratio (`SINR`) of user `n` under the canonical ascending
decoding order `0 < 1 < ... < N - 1` (corresponding to descending channel gains
`g_0 \ge g_1 \ge ... \ge g_{N-1}`). -/
noncomputable def sortedFdoSinr {N : ℕ} (B N₀ t : ℝ) (g E : Fin N → ℝ) (n : Fin N) : ℝ :=
  (E n * g n) / ((∑ i ∈ Finset.univ.filter (fun i ↦ n < i), E i * g i) + t * B * N₀)

/-- Definitional unfolding of `sortedFdoSinr`. -/
theorem sortedFdoSinr_def {N : ℕ} (B N₀ t : ℝ) (g E : Fin N → ℝ) (n : Fin N) :
    sortedFdoSinr B N₀ t g E n =
      (E n * g n) / ((∑ i ∈ Finset.univ.filter (fun i ↦ n < i), E i * g i) + t * B * N₀) :=
  rfl

/-- Maximum transmissible payload size `t B \log_2(1 + E_n g_n / (\sum_{i > n} E_i g_i + t B N_0))`
under the canonical ascending decoding order. -/
noncomputable def sortedFdoRate {N : ℕ} (B N₀ t : ℝ) (g E : Fin N → ℝ) (n : Fin N) : ℝ :=
  t * B * Real.logb 2 (1 + sortedFdoSinr B N₀ t g E n)

/-- Definitional unfolding of `sortedFdoRate`. -/
theorem sortedFdoRate_def {N : ℕ} (B N₀ t : ℝ) (g E : Fin N → ℝ) (n : Fin N) :
    sortedFdoRate B N₀ t g E n = t * B * Real.logb 2 (1 + sortedFdoSinr B N₀ t g E n) :=
  rfl

/-- Feasibility predicate for the canonical-order `FDO` problem. -/
def SortedFdoFeasible {N : ℕ} (net : WflNetwork N) (τ t : ℝ) (E : Fin N → ℝ) : Prop :=
  (∀ n : Fin N,
    localCompEnergyOfTime net.switchedCap (net.cyclesPerSample n) (net.dataSamples n) τ + E n ≤
      net.maxEnergy n) ∧
  (∀ n : Fin N, net.modelSize ≤ sortedFdoRate net.bandwidth net.noisePsd t net.channelGain E n) ∧
  minCompTimeFreq net ≤ τ ∧ 0 < t ∧ (∀ n : Fin N, 0 ≤ E n)

/-- Characterization of `SortedFdoFeasible`. -/
@[simp, grind =]
theorem sortedFdoFeasible_iff {N : ℕ} (net : WflNetwork N) (τ t : ℝ) (E : Fin N → ℝ) :
    SortedFdoFeasible net τ t E ↔
      (∀ n : Fin N,
        localCompEnergyOfTime net.switchedCap (net.cyclesPerSample n) (net.dataSamples n) τ + E n ≤
          net.maxEnergy n) ∧
      (∀ n : Fin N,
        net.modelSize ≤ sortedFdoRate net.bandwidth net.noisePsd t net.channelGain E n) ∧
      minCompTimeFreq net ≤ τ ∧ 0 < t ∧ (∀ n : Fin N, 0 ≤ E n) :=
  Iff.rfl

/-- Left-hand side of the convexified logarithmic rate constraint in ``
under the change of variables `t = \exp(\tilde{t})` and `E_n = \exp(\tilde{E}_n)`. -/
noncomputable def logFdoConstraint {N : ℕ} (net : WflNetwork N) (tTilde : ℝ)
    (ETilde : Fin N → ℝ) (n : Fin N) : ℝ :=
  Real.log (2 ^ (net.modelSize / net.bandwidth * Real.exp (-tTilde)) - 1) +
    Real.log ((∑ i ∈ Finset.univ.filter (fun i ↦ n < i),
      Real.exp (ETilde i - ETilde n) * net.channelGain i) +
      Real.exp (tTilde - ETilde n) * net.bandwidth * net.noisePsd) -
    Real.log (net.channelGain n)

/-- Definitional unfolding of `logFdoConstraint`. -/
theorem logFdoConstraint_def {N : ℕ} (net : WflNetwork N) (tTilde : ℝ)
    (ETilde : Fin N → ℝ) (n : Fin N) :
    logFdoConstraint net tTilde ETilde n =
      Real.log (2 ^ (net.modelSize / net.bandwidth * Real.exp (-tTilde)) - 1) +
        Real.log ((∑ i ∈ Finset.univ.filter (fun i ↦ n < i),
          Real.exp (ETilde i - ETilde n) * net.channelGain i) +
          Real.exp (tTilde - ETilde n) * net.bandwidth * net.noisePsd) -
        Real.log (net.channelGain n) :=
  rfl

/-- Feasibility predicate for the convex exponential-substitution `FDO` formulation
``. -/
def LogFdoFeasible {N : ℕ} (net : WflNetwork N) (τ tTilde : ℝ) (ETilde : Fin N → ℝ) : Prop :=
  (∀ n : Fin N,
    localCompEnergyOfTime net.switchedCap (net.cyclesPerSample n) (net.dataSamples n) τ +
      Real.exp (ETilde n) ≤ net.maxEnergy n) ∧
  (∀ n : Fin N, logFdoConstraint net tTilde ETilde n ≤ 0) ∧
  minCompTimeFreq net ≤ τ

/-- Characterization of `LogFdoFeasible`. -/
@[simp, grind =]
theorem logFdoFeasible_iff {N : ℕ} (net : WflNetwork N) (τ tTilde : ℝ) (ETilde : Fin N → ℝ) :
    LogFdoFeasible net τ tTilde ETilde ↔
      (∀ n : Fin N,
        localCompEnergyOfTime net.switchedCap (net.cyclesPerSample n) (net.dataSamples n) τ +
          Real.exp (ETilde n) ≤ net.maxEnergy n) ∧
      (∀ n : Fin N, logFdoConstraint net tTilde ETilde n ≤ 0) ∧
      minCompTimeFreq net ≤ τ :=
  Iff.rfl

/-- Time-division multiple access (`TDMA`) benchmark feasibility predicate with per-user time
allocation fractions `\theta_n > 0` summing to at most `1`. -/
def TdmaFeasible {N : ℕ} (net : WflNetwork N) (τ t : ℝ) (E θ : Fin N → ℝ) : Prop :=
  (∀ n : Fin N,
    localCompEnergyOfTime net.switchedCap (net.cyclesPerSample n) (net.dataSamples n) τ + E n ≤
      net.maxEnergy n) ∧
  (∀ n : Fin N,
    net.modelSize ≤ θ n * t * net.bandwidth *
      Real.logb 2 (1 + (E n * net.channelGain n) / (θ n * t * net.bandwidth * net.noisePsd))) ∧
  minCompTimeFreq net ≤ τ ∧ 0 < t ∧ (∀ n : Fin N, 0 ≤ E n) ∧
  (∀ n : Fin N, 0 < θ n) ∧ (∑ n : Fin N, θ n ≤ 1)

/-- Characterization of `TdmaFeasible`. -/
@[simp, grind =]
theorem tdmaFeasible_iff {N : ℕ} (net : WflNetwork N) (τ t : ℝ) (E θ : Fin N → ℝ) :
    TdmaFeasible net τ t E θ ↔
      (∀ n : Fin N,
        localCompEnergyOfTime net.switchedCap (net.cyclesPerSample n) (net.dataSamples n) τ + E n ≤
          net.maxEnergy n) ∧
      (∀ n : Fin N,
        net.modelSize ≤ θ n * t * net.bandwidth *
          Real.logb 2 (1 + (E n * net.channelGain n) / (θ n * t * net.bandwidth * net.noisePsd))) ∧
      minCompTimeFreq net ≤ τ ∧ 0 < t ∧ (∀ n : Fin N, 0 ≤ E n) ∧
      (∀ n : Fin N, 0 < θ n) ∧ (∑ n : Fin N, θ n ≤ 1) :=
  Iff.rfl

/-! ### 6. Concrete Intended-Domain Network Instantiation -/

/-- Concrete well-posed 2-user `WflNetwork` with heterogeneous channel gains (`g_0 = 4`, `g_1 = 1`)
and asymmetric energy budgets (`E_0^{\max} = 2`, `E_1^{\max} = 5`). -/
def sampleTwoUserNetwork : WflNetwork 2 where
  dataSamples := fun _ ↦ 1
  cyclesPerSample := fun _ ↦ 1
  maxCpuFreq := fun _ ↦ 2
  maxEnergy := ![2, 5]
  channelGain := ![4, 1]
  bandwidth := 1
  noisePsd := 1
  switchedCap := 1
  modelSize := 1

/-- Well-posedness instance for `sampleTwoUserNetwork`. -/
instance instIsWellPosedSampleTwoUserNetwork : IsWellPosed sampleTwoUserNetwork where
  n_pos := by decide
  dataSamples_pos n := by fin_cases n <;> norm_num [sampleTwoUserNetwork]
  cyclesPerSample_pos n := by fin_cases n <;> norm_num [sampleTwoUserNetwork]
  maxCpuFreq_pos n := by fin_cases n <;> norm_num [sampleTwoUserNetwork]
  maxEnergy_pos n := by fin_cases n <;> norm_num [sampleTwoUserNetwork]
  channelGain_pos n := by fin_cases n <;> norm_num [sampleTwoUserNetwork]
  bandwidth_pos := by norm_num [sampleTwoUserNetwork]
  noisePsd_pos := by norm_num [sampleTwoUserNetwork]
  switchedCap_pos := by norm_num [sampleTwoUserNetwork]
  modelSize_pos := by norm_num [sampleTwoUserNetwork]

end Papers.arxiv_2104_12005
