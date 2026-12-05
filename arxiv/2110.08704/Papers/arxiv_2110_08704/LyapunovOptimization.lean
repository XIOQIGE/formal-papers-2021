module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Zhang, Shamik Sarkar, Arupjyoti
   Bhuyan, Sneha Kumar Kasera, Mingyue Ji, "A Q-Learning-based Approach for Distributed Beam
   Scheduling in mmWave Networks", arXiv:2110.08704 (v1), https://arxiv.org/abs/2110.08704.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.ContinuousOn
public import PaperLib.Optimization.AlphaFairness
public import Papers.arxiv_2110_08704.GameBaseline
public import Papers.arxiv_2110_08704.QLearning

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field

/-!
# Lyapunov Stochastic Optimization, Payoff Weight Determination, and 4-BS Network Benchmark

This module formalizes under standard Lean axioms the stochastic Lyapunov optimization extension
for long-term network utility maximization subject to per-base-station average and peak transmit
power constraints, the automatic determination of throughput-minus-power payoff weights from
virtual queues, the closed-form solution of the auxiliary rate sub-problem for $\alpha$-fair
utility $U(x) = x^{3/5}$, and the concrete four-base-station, twelve-user cellular benchmark
network on a $100 \times 100\,\mathrm{m}^2$ planar grid.

## Main declarations

* `Papers.arxiv_2110_08704.throughputQueueNext`, `Papers.arxiv_2110_08704.throughputQueueSeq`,
  `Papers.arxiv_2110_08704.frameBSEnergy`, `Papers.arxiv_2110_08704.powerQueueNext`, and
  `Papers.arxiv_2110_08704.powerQueueSeq`: one-frame and multi-frame dynamics of the per-user
  throughput virtual queue $H_{j,i}(k)$ and per-base-station transmit-power virtual queue $Z_i(k)$,
  quadratic one-step upper bounds (`sq_throughputQueueNext_le`, `sq_powerQueueNext_le`), and
  telescoping backlog bounds (`sum_gamma_sub_throughput_le`, `sum_energy_sub_budget_le`).
* `Papers.arxiv_2110_08704.avgEnergy_le_of_meanRateStable_powerQueue`,
  `Papers.arxiv_2110_08704.sum_avgPower_le_of_meanRateStable_powerQueue`,
  `Papers.arxiv_2110_08704.avgAux_le_avgThroughput_of_meanRateStable`, and
  `Papers.arxiv_2110_08704.avgUtility_le_utility_avgThroughput`: mean-rate stability theorems
  proving asymptotic satisfaction of the average power budget $\sum_{j \in \mathcal{K}_i}
  \bar{p}_{j,i} \le T_f p_i^{\mathrm{avg}}$ and concave Jensen dominance
  $\overline{U(\gamma_{j,i})} \le U(\bar{X}_{j,i})$.
* `Papers.arxiv_2110_08704.lyapunovQuadratic`, `Papers.arxiv_2110_08704.subproblem1Obj`,
  `Papers.arxiv_2110_08704.subproblem2Obj`, and
  `Papers.arxiv_2110_08704.lyapunovPowerThroughputDrift`: quadratic Lyapunov function,
  decomposed frame-level sub-problem objectives, constant-offset equivalence
  `subproblem2Obj_eq_drift_sub_const` and `isMinOn_subproblem2Obj_iff`, one-frame
  drift-plus-penalty bound `lyapunov_drift_plus_penalty_le`, and Neely $O(1/V)$ utility-backlog
  bound `neely_avg_utility_ge_sub_div_V`.
* `Papers.arxiv_2110_08704.lyapunovAlphaWeight` and
  `Papers.arxiv_2110_08704.lyapunovBetaWeight`: automatic virtual-queue payoff weights
  $\alpha_i = H_{j_i, i}(k) N_b$ and $\beta_i = Z_i(k) N_b$ reducing single-block Sub-problem 2
  maximization to slot-level `bsPayoff` and Q-learning `slotReward` maximization
  (`blockSubproblem2Obj_eq_lyapunovWeighted_slot_form`,
  `blockSubproblem2Obj_eq_slotDuration_mul_bsPayoff`,
  `blockSubproblem2Obj_eq_blockDuration_mul_bsPayoff`, `blockSubproblem2Obj_eq_slotReward`).
* `Papers.arxiv_2110_08704.paperAlphaFairUtility` and
  `Papers.arxiv_2110_08704.subproblem1OptGamma`: $\alpha$-fair utility $U(x) = x^{3/5}$ bridged
  to `Optimization.alphaUtilityReal (2 / 5)`, strict concavity and monotonicity on $[0, \infty)$,
  and unique closed-form maximizer `isUniqueMaxOn_subproblem1OptGamma` on $[0, \gamma_{\max}]$.
* `Papers.arxiv_2110_08704.expServingBS`, `Papers.arxiv_2110_08704.expCellEdgeSched`,
  `Papers.arxiv_2110_08704.expCellCenterSched`, `Papers.arxiv_2110_08704.expBSSite`, and
  `Papers.arxiv_2110_08704.expUESite`: concrete 4-BS, 12-UE cellular geometry, association
  cardinalities, cell-edge and cell-center schedules, 3D antenna separation lower bounds, positive
  equivalent channel gains, Nakagami-$(10^4, 100)$ moments, Q-table storage
  `bsStorageEntries_expServingBS`, and discrete `quantizedPower` superiority over the greedy Nash
  equilibrium (`exists_quantizedPower_gt_nashEquilibrium_overlapping`).

## Source correspondence

* `arXiv:2110.08704v1`, Section V-A (`Incorporation of the Lyapunov Optimization Framework`):
  long-term utility maximization
  `\label{eq: sum utility maximization}`, `\label{eq 1}`–`\label{eq 3}`
  (`sum_avgPower_le_of_meanRateStable_powerQueue`, `avgUtility_le_utility_avgThroughput`),
  auxiliary rate sub-problem `\label{Eq: sub-opt 1}`,
  `\label{Eq: sub-opt 12}` (`subproblem1Obj`, `subproblem1OptGamma`,
  `isUniqueMaxOn_subproblem1OptGamma`, `isUniqueMaxOn_subproblem1Obj_paperAlphaFairUtility`),
  throughput virtual queue `\label{eq: queue H}` (`throughputQueueNext`, `throughputQueueSeq`),
  power-allocation sub-problem `\label{Eq: sub-opt 2}`,
  `\label{Eq: sub-opt 22}` (`subproblem2Obj`, `lyapunovPowerThroughputDrift`,
  `subproblem2Obj_eq_drift_sub_const`, `lyapunov_drift_plus_penalty_le`,
  `neely_avg_utility_ge_sub_div_V`), power virtual queue `\label{eq: queue Z}`
  (`frameBSEnergy`, `powerQueueNext`, `powerQueueSeq`), automatic payoff weights
  (`lyapunovAlphaWeight`, `lyapunovBetaWeight`,
  `blockSubproblem2Obj_eq_lyapunovWeighted_slot_form`, `blockSubproblem2Obj_eq_slotReward`), and
  $\alpha$-fair utility $U(x) = x^{3/5}$ (`paperAlphaFairUtility`).
* `arXiv:2110.08704v1`, Sections III-B, III-C, and IV (`Experiment Setup`, `Baseline Scheme`):
  4-BS, 12-UE planar network,
  cell-edge and cell-center schedules, height $l = 20\,\mathrm{m}$, bandwidth $400\,\mathrm{MHz}$,
  peak power $7.94\,\mathrm{W}$, path-loss exponent $\eta = 4$, Nakagami-$(10^4, 100)$ fading,
  Q-table storage, and quantized-power superiority (`expServingBS`, `expBSSite`, `expUESite`,
  `moments_expNakagami`, `expNetwork_joint_lyapunov_benchmark`, `bsStorageEntries_expServingBS`,
  `exists_quantizedPower_gt_nashEquilibrium_overlapping`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_08704

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

/-! ### Virtual Queues and Mean-Rate Stability -/

section VirtualQueues

/-- One-frame update $\max(H + \gamma - X, 0)$ of a user throughput virtual queue with current
backlog `H`, auxiliary target rate `γAux`, and realized frame throughput `X`. -/
def throughputQueueNext (H γAux X : ℝ) : ℝ := max (H + γAux - X) 0

/-- Unfolding equation for `throughputQueueNext`. -/
theorem throughputQueueNext_def (H γAux X : ℝ) :
    throughputQueueNext H γAux X = max (H + γAux - X) 0 := by rfl

@[simp, grind =]
theorem throughputQueueNext_eq_zero_of_le {H γAux X : ℝ} (h : H + γAux ≤ X) :
    throughputQueueNext H γAux X = 0 := by
  rw [throughputQueueNext_def, max_eq_right (sub_nonpos.mpr h)]

@[simp, grind =]
theorem throughputQueueNext_of_le {H γAux X : ℝ} (h : X ≤ H + γAux) :
    throughputQueueNext H γAux X = H + γAux - X := by
  rw [throughputQueueNext_def, max_eq_left (sub_nonneg.mpr h)]

/-- The updated throughput virtual queue is always nonnegative. -/
theorem throughputQueueNext_nonneg (H γAux X : ℝ) : 0 ≤ throughputQueueNext H γAux X := by
  exact le_max_right _ _

/-- Pointwise lower bound $H + \gamma - X \le \max(H + \gamma - X, 0)$ on `throughputQueueNext`. -/
theorem le_throughputQueueNext (H γAux X : ℝ) : H + γAux - X ≤ throughputQueueNext H γAux X := by
  exact le_max_left _ _

/-- One-frame increment bound $\gamma - X \le H' - H$ for `throughputQueueNext`. -/
theorem sub_le_throughputQueueNext_sub (H γAux X : ℝ) :
    γAux - X ≤ throughputQueueNext H γAux X - H := by
  linarith [le_throughputQueueNext H γAux X]

private lemma sq_max_zero_le (y : ℝ) : (max y 0) ^ 2 ≤ y ^ 2 := by
  rcases le_or_gt y 0 with hy | hy
  · rw [max_eq_right hy]; simpa using sq_nonneg y
  · rw [max_eq_left hy.le]

/-- Quadratic one-step upper bound on `throughputQueueNext`:
$\max(H + \gamma - X, 0)^2 \le H^2 + (\gamma - X)^2 + 2 H (\gamma - X)$. -/
theorem sq_throughputQueueNext_le (H γAux X : ℝ) :
    throughputQueueNext H γAux X ^ 2 ≤ H ^ 2 + (γAux - X) ^ 2 + 2 * H * (γAux - X) := by
  calc
    throughputQueueNext H γAux X ^ 2
        ≤ (H + γAux - X) ^ 2 := sq_max_zero_le (H + γAux - X)
    _ = H ^ 2 + (γAux - X) ^ 2 + 2 * H * (γAux - X) := by ring

/-- Frame-indexed trajectory $H(k)$ of a throughput virtual queue initialized at `H₀` and driven
by auxiliary rates `γSeq` and realized throughputs `XSeq`. -/
def throughputQueueSeq (H₀ : ℝ) (γSeq XSeq : ℕ → ℝ) : ℕ → ℝ
  | 0 => H₀
  | k + 1 => throughputQueueNext (throughputQueueSeq H₀ γSeq XSeq k) (γSeq k) (XSeq k)

/-- Unfolding characterization of `throughputQueueSeq`. -/
theorem throughputQueueSeq_def (H₀ : ℝ) (γSeq XSeq : ℕ → ℝ) (k : ℕ) :
    throughputQueueSeq H₀ γSeq XSeq k =
      match k with
      | 0 => H₀
      | k' + 1 => throughputQueueNext (throughputQueueSeq H₀ γSeq XSeq k') (γSeq k') (XSeq k') := by
  cases k <;> rfl

@[simp, grind =]
theorem throughputQueueSeq_zero (H₀ : ℝ) (γSeq XSeq : ℕ → ℝ) :
    throughputQueueSeq H₀ γSeq XSeq 0 = H₀ := by rfl

@[simp, grind =]
theorem throughputQueueSeq_succ (H₀ : ℝ) (γSeq XSeq : ℕ → ℝ) (k : ℕ) :
    throughputQueueSeq H₀ γSeq XSeq (k + 1) =
      throughputQueueNext (throughputQueueSeq H₀ γSeq XSeq k) (γSeq k) (XSeq k) := by rfl

/-- Every iterate of `throughputQueueSeq` is nonnegative whenever `0 ≤ H₀`. -/
theorem throughputQueueSeq_nonneg {H₀ : ℝ} (hH₀ : 0 ≤ H₀) (γSeq XSeq : ℕ → ℝ) (k : ℕ) :
    0 ≤ throughputQueueSeq H₀ γSeq XSeq k := by
  cases k with
  | zero => exact hH₀
  | succ k => exact throughputQueueNext_nonneg _ _ _

/-- Finite-horizon telescoping bound $\sum_{k=0}^{K-1} (\gamma(k) - X(k)) \le H(K) - H(0)$ for
`throughputQueueSeq`. -/
theorem sum_gamma_sub_throughput_le (H₀ : ℝ) (γSeq XSeq : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (γSeq k - XSeq k) ≤ throughputQueueSeq H₀ γSeq XSeq K - H₀ := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, throughputQueueSeq_succ]
    linarith [sub_le_throughputQueueNext_sub (throughputQueueSeq H₀ γSeq XSeq K) (γSeq K) (XSeq K)]

/-- Total transmit energy $\sum_{j \in \mathcal{K}_i} \sum_{n=0}^{N_f - 1} T_{j,i}^d(n) p_{j,i}(n)$
expended by base station `i` across all `N_f` blocks of a frame and all associated UEs. -/
noncomputable def frameBSEnergy {B U : Type*} [Fintype U] (servingBS : U → B) (N_f : ℕ)
    (txTime : Fin N_f → U → B → ℝ) (p : Fin N_f → U → B → ℝ) (i : B) : ℝ :=
  ∑ j ∈ associatedUEs servingBS i, ∑ n : Fin N_f, txTime n j i * p n j i

/-- Unfolding equation for `frameBSEnergy`. -/
theorem frameBSEnergy_def {B U : Type*} [Fintype U] (servingBS : U → B) (N_f : ℕ)
    (txTime : Fin N_f → U → B → ℝ) (p : Fin N_f → U → B → ℝ) (i : B) :
    frameBSEnergy servingBS N_f txTime p i =
      ∑ j ∈ associatedUEs servingBS i, ∑ n : Fin N_f, txTime n j i * p n j i := by rfl

@[simp, grind =]
theorem frameBSEnergy_zero_power {B U : Type*} [Fintype U] (servingBS : U → B) (N_f : ℕ)
    (txTime : Fin N_f → U → B → ℝ) (i : B) :
    frameBSEnergy servingBS N_f txTime 0 i = 0 := by simp [frameBSEnergy_def]

@[simp, grind =]
theorem frameBSEnergy_zero_blocks {B U : Type*} [Fintype U] (servingBS : U → B)
    (txTime : Fin 0 → U → B → ℝ) (p : Fin 0 → U → B → ℝ) (i : B) :
    frameBSEnergy servingBS 0 txTime p i = 0 := by simp [frameBSEnergy_def]

/-- Total frame transmit energy is nonnegative under nonnegative durations and powers. -/
theorem frameBSEnergy_nonneg {B U : Type*} [Fintype U] (servingBS : U → B) (N_f : ℕ)
    {txTime : Fin N_f → U → B → ℝ} {p : Fin N_f → U → B → ℝ} {i : B}
    (ht : ∀ n j, 0 ≤ txTime n j i) (hp : ∀ n j, 0 ≤ p n j i) :
    0 ≤ frameBSEnergy servingBS N_f txTime p i :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun n _ ↦ mul_nonneg (ht n j) (hp n j)

/-- One-frame update $\max(Z + E - T_f p^{\mathrm{avg}}, 0)$ of a base-station transmit-power
virtual queue with current backlog `Z`, realized frame energy `frameEnergy`, frame duration `T_f`,
and average power budget `pAvg`. -/
def powerQueueNext (Z frameEnergy T_f pAvg : ℝ) : ℝ := max (Z + frameEnergy - T_f * pAvg) 0

/-- Unfolding equation for `powerQueueNext`. -/
theorem powerQueueNext_def (Z frameEnergy T_f pAvg : ℝ) :
    powerQueueNext Z frameEnergy T_f pAvg = max (Z + frameEnergy - T_f * pAvg) 0 := by rfl

@[simp, grind =]
theorem powerQueueNext_eq_zero_of_le {Z frameEnergy T_f pAvg : ℝ}
    (h : Z + frameEnergy ≤ T_f * pAvg) :
    powerQueueNext Z frameEnergy T_f pAvg = 0 := by
  rw [powerQueueNext_def, max_eq_right (sub_nonpos.mpr h)]

@[simp, grind =]
theorem powerQueueNext_of_le {Z frameEnergy T_f pAvg : ℝ}
    (h : T_f * pAvg ≤ Z + frameEnergy) :
    powerQueueNext Z frameEnergy T_f pAvg = Z + frameEnergy - T_f * pAvg := by
  rw [powerQueueNext_def, max_eq_left (sub_nonneg.mpr h)]

/-- The updated transmit-power virtual queue is always nonnegative. -/
theorem powerQueueNext_nonneg (Z frameEnergy T_f pAvg : ℝ) :
    0 ≤ powerQueueNext Z frameEnergy T_f pAvg := by exact le_max_right _ _

/-- Pointwise lower bound $Z + E - T_f p^{\mathrm{avg}} \le Z'$ on `powerQueueNext`. -/
theorem le_powerQueueNext (Z frameEnergy T_f pAvg : ℝ) :
    Z + frameEnergy - T_f * pAvg ≤ powerQueueNext Z frameEnergy T_f pAvg := by
  exact le_max_left _ _

/-- One-frame excess-energy bound $E - T_f p^{\mathrm{avg}} \le Z' - Z$ for `powerQueueNext`. -/
theorem sub_le_powerQueueNext_sub (Z frameEnergy T_f pAvg : ℝ) :
    frameEnergy - T_f * pAvg ≤ powerQueueNext Z frameEnergy T_f pAvg - Z := by
  linarith [le_powerQueueNext Z frameEnergy T_f pAvg]

/-- Quadratic one-step upper bound on `powerQueueNext`:
$\max(Z + E - T_f p^{\mathrm{avg}}, 0)^2 \le Z^2 + (E - T_f p^{\mathrm{avg}})^2 +
2 Z (E - T_f p^{\mathrm{avg}})$. -/
theorem sq_powerQueueNext_le (Z frameEnergy T_f pAvg : ℝ) :
    powerQueueNext Z frameEnergy T_f pAvg ^ 2 ≤
      Z ^ 2 + (frameEnergy - T_f * pAvg) ^ 2 + 2 * Z * (frameEnergy - T_f * pAvg) := by
  calc
    powerQueueNext Z frameEnergy T_f pAvg ^ 2
        ≤ (Z + frameEnergy - T_f * pAvg) ^ 2 := sq_max_zero_le (Z + frameEnergy - T_f * pAvg)
    _ = Z ^ 2 + (frameEnergy - T_f * pAvg) ^ 2 + 2 * Z * (frameEnergy - T_f * pAvg) := by ring

/-- Frame-indexed trajectory $Z(k)$ of a transmit-power virtual queue initialized at `Z₀` and
driven by per-frame energy consumption `energySeq` against frame budget `T_f * pAvg`. -/
def powerQueueSeq (Z₀ : ℝ) (energySeq : ℕ → ℝ) (T_f pAvg : ℝ) : ℕ → ℝ
  | 0 => Z₀
  | k + 1 => powerQueueNext (powerQueueSeq Z₀ energySeq T_f pAvg k) (energySeq k) T_f pAvg

/-- Unfolding characterization of `powerQueueSeq`. -/
theorem powerQueueSeq_def (Z₀ : ℝ) (energySeq : ℕ → ℝ) (T_f pAvg : ℝ) (k : ℕ) :
    powerQueueSeq Z₀ energySeq T_f pAvg k =
      match k with
      | 0 => Z₀
      | k' + 1 =>
          powerQueueNext (powerQueueSeq Z₀ energySeq T_f pAvg k') (energySeq k') T_f pAvg := by
  cases k <;> rfl

@[simp, grind =]
theorem powerQueueSeq_zero (Z₀ : ℝ) (energySeq : ℕ → ℝ) (T_f pAvg : ℝ) :
    powerQueueSeq Z₀ energySeq T_f pAvg 0 = Z₀ := by rfl

@[simp, grind =]
theorem powerQueueSeq_succ (Z₀ : ℝ) (energySeq : ℕ → ℝ) (T_f pAvg : ℝ) (k : ℕ) :
    powerQueueSeq Z₀ energySeq T_f pAvg (k + 1) =
      powerQueueNext (powerQueueSeq Z₀ energySeq T_f pAvg k) (energySeq k) T_f pAvg := by rfl

/-- Every iterate of `powerQueueSeq` is nonnegative whenever `0 ≤ Z₀`. -/
theorem powerQueueSeq_nonneg {Z₀ : ℝ} (hZ₀ : 0 ≤ Z₀) (energySeq : ℕ → ℝ) (T_f pAvg : ℝ)
    (k : ℕ) : 0 ≤ powerQueueSeq Z₀ energySeq T_f pAvg k := by
  cases k with
  | zero => exact hZ₀
  | succ k => exact powerQueueNext_nonneg _ _ _ _

/-- Finite-horizon telescoping bound $\sum_{k=0}^{K-1} (E(k) - T_f p^{\mathrm{avg}}) \le
Z(K) - Z(0)$ for `powerQueueSeq`. -/
theorem sum_energy_sub_budget_le (Z₀ : ℝ) (energySeq : ℕ → ℝ) (T_f pAvg : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (energySeq k - T_f * pAvg) ≤
      powerQueueSeq Z₀ energySeq T_f pAvg K - Z₀ := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, powerQueueSeq_succ]
    linarith [sub_le_powerQueueNext_sub (powerQueueSeq Z₀ energySeq T_f pAvg K)
      (energySeq K) T_f pAvg]

private lemma tendsto_const_div_natCast_atTop (c : ℝ) :
    Tendsto (fun K : ℕ ↦ c / (K : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun K : ℕ ↦ ((K : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv

/-- Mean-rate stability of the transmit-power virtual queue $Z(K) / K \to 0$ implies that the
limiting time-averaged frame energy does not exceed the per-frame budget $T_f p^{\mathrm{avg}}$. -/
theorem avgEnergy_le_of_meanRateStable_powerQueue {Z₀ T_f pAvg eBar : ℝ} {energySeq : ℕ → ℝ}
    (hStable : Tendsto (fun K : ℕ ↦ powerQueueSeq Z₀ energySeq T_f pAvg K / (K : ℝ)) atTop (𝓝 0))
    (hAvg : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range K, energySeq k) / (K : ℝ)) atTop (𝓝 eBar)) :
    eBar ≤ T_f * pAvg := by
  have hDiffLim := hAvg.sub (tendsto_const_nhds (x := T_f * pAvg))
  have hRhsLim :
      Tendsto (fun K : ℕ ↦ powerQueueSeq Z₀ energySeq T_f pAvg K / (K : ℝ) - Z₀ / (K : ℝ))
        atTop (𝓝 0) := by
    simpa using hStable.sub (tendsto_const_div_natCast_atTop Z₀)
  have hBound : ∀ᶠ K : ℕ in atTop,
      (∑ k ∈ Finset.range K, energySeq k) / (K : ℝ) - T_f * pAvg ≤
        powerQueueSeq Z₀ energySeq T_f pAvg K / (K : ℝ) - Z₀ / (K : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have htel := div_le_div_of_nonneg_right
      (sum_energy_sub_budget_le Z₀ energySeq T_f pAvg K) hKpos.le
    have hlhs : (∑ k ∈ Finset.range K, (energySeq k - T_f * pAvg)) / (K : ℝ) =
        (∑ k ∈ Finset.range K, energySeq k) / (K : ℝ) - T_f * pAvg := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        sub_div, mul_div_cancel_left₀ _ hKpos.ne']
    rwa [hlhs, sub_div] at htel
  linarith [le_of_tendsto_of_tendsto hDiffLim hRhsLim hBound]

/-- If a base station's power queue is mean-rate stable and each associated UE's per-frame energy
consumption converges in time average to `pBar j`, then $\sum_{j \in \mathcal{K}_i} \bar{p}_{j,i}
\le T_f p_i^{\mathrm{avg}}$. -/
theorem sum_avgPower_le_of_meanRateStable_powerQueue {B U : Type*} [Fintype U]
    (servingBS : U → B) (N_f : ℕ) {Z₀ T_f pAvg : ℝ} {i : B}
    {txTime p : ℕ → Fin N_f → U → B → ℝ} {pBar : U → ℝ}
    (hStable : Tendsto
      (fun K : ℕ ↦
        powerQueueSeq Z₀ (fun k ↦ frameBSEnergy servingBS N_f (txTime k) (p k) i) T_f pAvg K /
          (K : ℝ))
      atTop (𝓝 0))
    (hUEAvg : ∀ j ∈ associatedUEs servingBS i,
      Tendsto
        (fun K : ℕ ↦
          (∑ k ∈ Finset.range K, ∑ n : Fin N_f, txTime k n j i * p k n j i) / (K : ℝ))
        atTop (𝓝 (pBar j))) :
    ∑ j ∈ associatedUEs servingBS i, pBar j ≤ T_f * pAvg := by
  have hSumAvg : Tendsto
      (fun K : ℕ ↦
        (∑ k ∈ Finset.range K, frameBSEnergy servingBS N_f (txTime k) (p k) i) / (K : ℝ))
      atTop (𝓝 (∑ j ∈ associatedUEs servingBS i, pBar j)) := by
    classical
    have hsum : ∀ s : Finset U,
        (∀ j ∈ s,
          Tendsto
            (fun K : ℕ ↦
              (∑ k ∈ Finset.range K, ∑ n : Fin N_f, txTime k n j i * p k n j i) / (K : ℝ))
            atTop (𝓝 (pBar j))) →
        Tendsto
          (fun K : ℕ ↦
            ∑ j ∈ s,
              (∑ k ∈ Finset.range K, ∑ n : Fin N_f, txTime k n j i * p k n j i) / (K : ℝ))
          atTop (𝓝 (∑ j ∈ s, pBar j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        simp only [Finset.sum_insert ha]
        exact (hs a (Finset.mem_insert_self a s)).add
          (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
    refine (hsum (associatedUEs servingBS i) hUEAvg).congr fun K ↦ ?_
    simp_rw [frameBSEnergy_def]
    rw [← Finset.sum_div, Finset.sum_comm]
  exact avgEnergy_le_of_meanRateStable_powerQueue hStable hSumAvg

/-- Mean-rate stability of the throughput virtual queue $H(K) / K \to 0$ implies that the limiting
time-averaged auxiliary variable $\bar{\gamma}$ does not exceed the limiting time-averaged
throughput $\bar{X}$. -/
theorem avgAux_le_avgThroughput_of_meanRateStable {H₀ γBar XBar : ℝ} {γSeq XSeq : ℕ → ℝ}
    (hStable : Tendsto (fun K : ℕ ↦ throughputQueueSeq H₀ γSeq XSeq K / (K : ℝ)) atTop (𝓝 0))
    (hγ : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range K, γSeq k) / (K : ℝ)) atTop (𝓝 γBar))
    (hX : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range K, XSeq k) / (K : ℝ)) atTop (𝓝 XBar)) :
    γBar ≤ XBar := by
  have hDiffLim := hγ.sub hX
  have hRhsLim :
      Tendsto (fun K : ℕ ↦ throughputQueueSeq H₀ γSeq XSeq K / (K : ℝ) - H₀ / (K : ℝ))
        atTop (𝓝 0) := by
    simpa using hStable.sub (tendsto_const_div_natCast_atTop H₀)
  have hBound : ∀ᶠ K : ℕ in atTop,
      (∑ k ∈ Finset.range K, γSeq k) / (K : ℝ) - (∑ k ∈ Finset.range K, XSeq k) / (K : ℝ) ≤
        throughputQueueSeq H₀ γSeq XSeq K / (K : ℝ) - H₀ / (K : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have htel := div_le_div_of_nonneg_right
      (sum_gamma_sub_throughput_le H₀ γSeq XSeq K) hKpos.le
    rwa [Finset.sum_sub_distrib, sub_div, sub_div] at htel
  linarith [le_of_tendsto_of_tendsto hDiffLim hRhsLim hBound]

/-- Finite-horizon concave Jensen inequality over `K ≥ 1` frames: for any concave function `U_fn`
on $[0, \infty)$ and nonnegative sequence `γSeq`, the empirical utility average is at most `U_fn`
evaluated at the empirical rate average. -/
theorem avg_utility_le_utility_avg_of_concaveOn {U_fn : ℝ → ℝ}
    (hConc : ConcaveOn ℝ (Set.Ici 0) U_fn) {γSeq : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γSeq k)
    {K : ℕ} (hK : 1 ≤ K) :
    (∑ k ∈ Finset.range K, U_fn (γSeq k)) / (K : ℝ) ≤
      U_fn ((∑ k ∈ Finset.range K, γSeq k) / (K : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hw0 : ∀ k ∈ Finset.range K, (0 : ℝ) ≤ (K : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hKpos.le
  have hw1 : ∑ _k ∈ Finset.range K, (K : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hKpos.ne']
  have hjensen := hConc.le_map_sum hw0 hw1 (fun k _ ↦ hγ k)
  simp only [smul_eq_mul] at hjensen
  rwa [← Finset.mul_sum, ← Finset.mul_sum, inv_mul_eq_div, inv_mul_eq_div] at hjensen

/-- Under mean-rate stability of `throughputQueueSeq`, concavity, continuity, and monotonicity of
`U_fn` on $[0, \infty)$, and nonnegative auxiliary and realized rates `γSeq`, `XSeq`, the limiting
time-averaged auxiliary utility `uBar` satisfies `uBar ≤ U_fn XBar`. -/
theorem avgUtility_le_utility_avgThroughput {U_fn : ℝ → ℝ}
    (hConc : ConcaveOn ℝ (Set.Ici 0) U_fn)
    (hCont : ContinuousOn U_fn (Set.Ici 0))
    (hMono : MonotoneOn U_fn (Set.Ici 0))
    {H₀ γBar XBar uBar : ℝ} {γSeq XSeq : ℕ → ℝ}
    (hγ_nonneg : ∀ k, 0 ≤ γSeq k) (hX_nonneg : ∀ k, 0 ≤ XSeq k)
    (hStable : Tendsto (fun K : ℕ ↦ throughputQueueSeq H₀ γSeq XSeq K / (K : ℝ)) atTop (𝓝 0))
    (hγ : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range K, γSeq k) / (K : ℝ)) atTop (𝓝 γBar))
    (hX : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range K, XSeq k) / (K : ℝ)) atTop (𝓝 XBar))
    (hu : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range K, U_fn (γSeq k)) / (K : ℝ)) atTop (𝓝 uBar)) :
    uBar ≤ U_fn XBar := by
  let avgγ : ℕ → ℝ := fun K ↦ (∑ k ∈ Finset.range K, γSeq k) / (K : ℝ)
  have havg_nonneg : ∀ K, 0 ≤ avgγ K := fun K ↦
    div_nonneg (Finset.sum_nonneg fun k _ ↦ hγ_nonneg k) (Nat.cast_nonneg K)
  have hγBar_nonneg : 0 ≤ γBar := ge_of_tendsto hγ (Eventually.of_forall havg_nonneg)
  have hXBar_nonneg : 0 ≤ XBar :=
    ge_of_tendsto hX (Eventually.of_forall fun K ↦
      div_nonneg (Finset.sum_nonneg fun k _ ↦ hX_nonneg k) (Nat.cast_nonneg K))
  have hTendstoWithin : Tendsto avgγ atTop (𝓝[Set.Ici 0] γBar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within avgγ hγ
      (Eventually.of_forall havg_nonneg)
  have hULim : Tendsto (fun K ↦ U_fn (avgγ K)) atTop (𝓝 (U_fn γBar)) :=
    (hCont γBar hγBar_nonneg).tendsto.comp hTendstoWithin
  have hu_le : uBar ≤ U_fn γBar := by
    refine le_of_tendsto_of_tendsto hu hULim ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    exact avg_utility_le_utility_avg_of_concaveOn hConc hγ_nonneg hK
  exact hu_le.trans (hMono hγBar_nonneg hXBar_nonneg
    (avgAux_le_avgThroughput_of_meanRateStable hStable hγ hX))

end VirtualQueues

/-! ### Quadratic Lyapunov Function, Drift-Plus-Penalty, and Neely $O(1/V)$ Bound -/

section LyapunovDrift

variable {B U : Type*} [Fintype B] [Fintype U]

/-- Quadratic Lyapunov function
$L(H, Z) = \frac{1}{2} \sum_{i \in \mathcal{M}} \sum_{j \in \mathcal{K}_i} H_{j,i}^2 +
\frac{1}{2} \sum_{i \in \mathcal{M}} Z_i^2$ of the virtual queues. -/
noncomputable def lyapunovQuadratic (servingBS : U → B) (H : U → B → ℝ) (Z : B → ℝ) : ℝ :=
  (1 / 2) * (∑ i : B, ∑ j ∈ associatedUEs servingBS i, (H j i) ^ 2) +
    (1 / 2) * ∑ i : B, (Z i) ^ 2

/-- Unfolding equation for `lyapunovQuadratic`. -/
theorem lyapunovQuadratic_def (servingBS : U → B) (H : U → B → ℝ) (Z : B → ℝ) :
    lyapunovQuadratic servingBS H Z =
      (1 / 2) * (∑ i : B, ∑ j ∈ associatedUEs servingBS i, (H j i) ^ 2) +
        (1 / 2) * ∑ i : B, (Z i) ^ 2 := by rfl

@[simp, grind =]
theorem lyapunovQuadratic_zero (servingBS : U → B) :
    lyapunovQuadratic servingBS 0 0 = 0 := by simp [lyapunovQuadratic_def]

/-- The quadratic Lyapunov function is nonnegative for all virtual queue states. -/
theorem lyapunovQuadratic_nonneg (servingBS : U → B) (H : U → B → ℝ) (Z : B → ℝ) :
    0 ≤ lyapunovQuadratic servingBS H Z := by
  rw [lyapunovQuadratic_def]
  have h1 : 0 ≤ ∑ i : B, ∑ j ∈ associatedUEs servingBS i, (H j i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (H j i)
  have h2 : 0 ≤ ∑ i : B, (Z i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (Z i)
  linarith

/-- Objective $\sum_{i \in \mathcal{M}} \sum_{j \in \mathcal{K}_i} (V U(\gamma_{j,i}) -
H_{j,i} \gamma_{j,i})$ of the auxiliary-variable maximization sub-problem in a single frame. -/
noncomputable def subproblem1Obj (servingBS : U → B) (V : ℝ) (U_fn : ℝ → ℝ)
    (H : U → B → ℝ) (γAux : U → B → ℝ) : ℝ :=
  ∑ i : B, ∑ j ∈ associatedUEs servingBS i, (V * U_fn (γAux j i) - H j i * γAux j i)

/-- Unfolding equation for `subproblem1Obj`. -/
theorem subproblem1Obj_def (servingBS : U → B) (V : ℝ) (U_fn : ℝ → ℝ)
    (H : U → B → ℝ) (γAux : U → B → ℝ) :
    subproblem1Obj servingBS V U_fn H γAux =
      ∑ i : B, ∑ j ∈ associatedUEs servingBS i, (V * U_fn (γAux j i) - H j i * γAux j i) := by
  rfl

@[simp, grind =]
theorem subproblem1Obj_zero_V (servingBS : U → B) (U_fn : ℝ → ℝ) (H γAux : U → B → ℝ) :
    subproblem1Obj servingBS 0 U_fn H γAux =
      -∑ i : B, ∑ j ∈ associatedUEs servingBS i, H j i * γAux j i := by
  simp [subproblem1Obj_def, Finset.sum_neg_distrib]

@[simp, grind =]
theorem subproblem1Obj_zero_H (servingBS : U → B) (V : ℝ) (U_fn : ℝ → ℝ) (γAux : U → B → ℝ) :
    subproblem1Obj servingBS V U_fn 0 γAux =
      ∑ i : B, ∑ j ∈ associatedUEs servingBS i, V * U_fn (γAux j i) := by
  simp [subproblem1Obj_def]

/-- Equivalent single-sum form of `subproblem1Obj` over all UEs paired with their serving BS. -/
theorem subproblem1Obj_eq_sum_univ (servingBS : U → B) (V : ℝ) (U_fn : ℝ → ℝ)
    (H γAux : U → B → ℝ) :
    subproblem1Obj servingBS V U_fn H γAux =
      ∑ j : U, (V * U_fn (γAux j (servingBS j)) - H j (servingBS j) * γAux j (servingBS j)) := by
  rw [subproblem1Obj_def]
  exact sum_associatedUEs_eq_sum_univ servingBS
    (fun i j ↦ V * U_fn (γAux j i) - H j i * γAux j i)

/-- Objective $\sum_{i \in \mathcal{M}} \sum_{j \in \mathcal{K}_i} \bigl((\sum_n E_{n,j,i} -
T_f p_i^{\mathrm{avg}}) Z_i - H_{j,i} \widehat{X}_{j,i}\bigr)$ of the transmit-power minimization
sub-problem in a single frame. -/
noncomputable def subproblem2Obj (servingBS : U → B) (N_f : ℕ) (T_f : ℝ) (pAvg : B → ℝ)
    (H : U → B → ℝ) (Z : B → ℝ) (expEnergy : Fin N_f → U → B → ℝ)
    (expThroughput : U → B → ℝ) : ℝ :=
  ∑ i : B, ∑ j ∈ associatedUEs servingBS i,
    (((∑ n : Fin N_f, expEnergy n j i) - T_f * pAvg i) * Z i - H j i * expThroughput j i)

/-- Unfolding equation for `subproblem2Obj`. -/
theorem subproblem2Obj_def (servingBS : U → B) (N_f : ℕ) (T_f : ℝ) (pAvg : B → ℝ)
    (H : U → B → ℝ) (Z : B → ℝ) (expEnergy : Fin N_f → U → B → ℝ)
    (expThroughput : U → B → ℝ) :
    subproblem2Obj servingBS N_f T_f pAvg H Z expEnergy expThroughput =
      ∑ i : B, ∑ j ∈ associatedUEs servingBS i,
        (((∑ n : Fin N_f, expEnergy n j i) - T_f * pAvg i) * Z i -
          H j i * expThroughput j i) := by rfl

@[simp, grind =]
theorem subproblem2Obj_zero_queues (servingBS : U → B) (N_f : ℕ) (T_f : ℝ) (pAvg : B → ℝ)
    (expEnergy : Fin N_f → U → B → ℝ) (expThroughput : U → B → ℝ) :
    subproblem2Obj servingBS N_f T_f pAvg 0 0 expEnergy expThroughput = 0 := by
  simp [subproblem2Obj_def]

/-- Exact linear power-and-throughput drift term
$\sum_{i \in \mathcal{M}} \bigl((\sum_{j \in \mathcal{K}_i} \sum_n E_{n,j,i} -
T_f p_i^{\mathrm{avg}}) Z_i - \sum_{j \in \mathcal{K}_i} H_{j,i} \widehat{X}_{j,i}\bigr)$
arising in the one-frame quadratic Lyapunov drift expansion. -/
noncomputable def lyapunovPowerThroughputDrift (servingBS : U → B) (N_f : ℕ) (T_f : ℝ)
    (pAvg : B → ℝ) (H : U → B → ℝ) (Z : B → ℝ) (expEnergy : Fin N_f → U → B → ℝ)
    (expThroughput : U → B → ℝ) : ℝ :=
  ∑ i : B,
    (((∑ j ∈ associatedUEs servingBS i, ∑ n : Fin N_f, expEnergy n j i) - T_f * pAvg i) * Z i -
      ∑ j ∈ associatedUEs servingBS i, H j i * expThroughput j i)

/-- Unfolding equation for `lyapunovPowerThroughputDrift`. -/
theorem lyapunovPowerThroughputDrift_def (servingBS : U → B) (N_f : ℕ) (T_f : ℝ)
    (pAvg : B → ℝ) (H : U → B → ℝ) (Z : B → ℝ) (expEnergy : Fin N_f → U → B → ℝ)
    (expThroughput : U → B → ℝ) :
    lyapunovPowerThroughputDrift servingBS N_f T_f pAvg H Z expEnergy expThroughput =
      ∑ i : B,
        (((∑ j ∈ associatedUEs servingBS i, ∑ n : Fin N_f, expEnergy n j i) -
            T_f * pAvg i) * Z i -
          ∑ j ∈ associatedUEs servingBS i, H j i * expThroughput j i) := by rfl

@[simp, grind =]
theorem lyapunovPowerThroughputDrift_zero_queues (servingBS : U → B) (N_f : ℕ) (T_f : ℝ)
    (pAvg : B → ℝ) (expEnergy : Fin N_f → U → B → ℝ) (expThroughput : U → B → ℝ) :
    lyapunovPowerThroughputDrift servingBS N_f T_f pAvg 0 0 expEnergy expThroughput = 0 := by
  simp [lyapunovPowerThroughputDrift_def]

/-- `subproblem2Obj` differs from `lyapunovPowerThroughputDrift` by the decision-independent
constant $\sum_{i \in \mathcal{M}} (|\mathcal{K}_i| - 1) T_f p_i^{\mathrm{avg}} Z_i$. -/
theorem subproblem2Obj_eq_drift_sub_const (servingBS : U → B) (N_f : ℕ) (T_f : ℝ)
    (pAvg : B → ℝ) (H : U → B → ℝ) (Z : B → ℝ) (expEnergy : Fin N_f → U → B → ℝ)
    (expThroughput : U → B → ℝ) :
    subproblem2Obj servingBS N_f T_f pAvg H Z expEnergy expThroughput =
      lyapunovPowerThroughputDrift servingBS N_f T_f pAvg H Z expEnergy expThroughput -
        ∑ i : B, (((associatedUEs servingBS i).card : ℝ) - 1) * T_f * pAvg i * Z i := by
  rw [subproblem2Obj_def, lyapunovPowerThroughputDrift_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlin :
      ∑ j ∈ associatedUEs servingBS i,
          (((∑ n : Fin N_f, expEnergy n j i) - T_f * pAvg i) * Z i -
            H j i * expThroughput j i) =
        (∑ j ∈ associatedUEs servingBS i, ∑ n : Fin N_f, expEnergy n j i) * Z i -
          ((associatedUEs servingBS i).card : ℝ) * (T_f * pAvg i * Z i) -
          ∑ j ∈ associatedUEs servingBS i, H j i * expThroughput j i := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
      mul_assoc]
  rw [hlin]
  ring

/-- Minimizing `subproblem2Obj` over any family of feasible power allocations is identically
equivalent to minimizing `lyapunovPowerThroughputDrift`. -/
theorem isMinOn_subproblem2Obj_iff {α : Type*} (servingBS : U → B) (N_f : ℕ) (T_f : ℝ)
    (pAvg : B → ℝ) (H : U → B → ℝ) (Z : B → ℝ)
    (expEnergy : α → Fin N_f → U → B → ℝ) (expThroughput : α → U → B → ℝ)
    (S : Set α) (aStar : α) :
    IsMinOn
        (fun a ↦ subproblem2Obj servingBS N_f T_f pAvg H Z (expEnergy a) (expThroughput a))
        S aStar ↔
      IsMinOn
        (fun a ↦
          lyapunovPowerThroughputDrift servingBS N_f T_f pAvg H Z (expEnergy a) (expThroughput a))
        S aStar := by
  simp only [isMinOn_iff, subproblem2Obj_eq_drift_sub_const, sub_le_sub_iff_right]

/-- One-frame quadratic Lyapunov drift-plus-penalty upper bound:
$L(H', Z') - L(H, Z) - V \sum_{i} \sum_{j \in \mathcal{K}_i} U(\gamma_{j,i})$ is bounded above by
the quadratic arrival/service variance term minus `subproblem1Obj` plus
`lyapunovPowerThroughputDrift`. -/
theorem lyapunov_drift_plus_penalty_le (servingBS : U → B) (N_f : ℕ) (V T_f : ℝ)
    (U_fn : ℝ → ℝ) (pAvg : B → ℝ) (H γAux X : U → B → ℝ) (Z : B → ℝ)
    (txTime p : Fin N_f → U → B → ℝ) :
    let H' : U → B → ℝ := fun j i ↦ throughputQueueNext (H j i) (γAux j i) (X j i)
    let Z' : B → ℝ := fun i ↦ powerQueueNext (Z i) (frameBSEnergy servingBS N_f txTime p i) T_f
      (pAvg i)
    lyapunovQuadratic servingBS H' Z' - lyapunovQuadratic servingBS H Z -
        V * ∑ i : B, ∑ j ∈ associatedUEs servingBS i, U_fn (γAux j i) ≤
      ((1 / 2) * (∑ i : B, ∑ j ∈ associatedUEs servingBS i, (γAux j i - X j i) ^ 2) +
          (1 / 2) * ∑ i : B, (frameBSEnergy servingBS N_f txTime p i - T_f * pAvg i) ^ 2) -
        subproblem1Obj servingBS V U_fn H γAux +
        lyapunovPowerThroughputDrift servingBS N_f T_f pAvg H Z
          (fun n j i ↦ txTime n j i * p n j i) X := by
  intro H' Z'
  have hH_sum :
      ∑ i : B, ∑ j ∈ associatedUEs servingBS i, ((H' j i) ^ 2 - (H j i) ^ 2) ≤
        ∑ i : B, ∑ j ∈ associatedUEs servingBS i,
          ((γAux j i - X j i) ^ 2 + 2 * H j i * (γAux j i - X j i)) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hsq := sq_throughputQueueNext_le (H j i) (γAux j i) (X j i)
    dsimp only [H']
    linarith
  have hZ_sum :
      ∑ i : B, ((Z' i) ^ 2 - (Z i) ^ 2) ≤
        ∑ i : B,
          ((frameBSEnergy servingBS N_f txTime p i - T_f * pAvg i) ^ 2 +
            2 * Z i * (frameBSEnergy servingBS N_f txTime p i - T_f * pAvg i)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq := sq_powerQueueNext_le (Z i) (frameBSEnergy servingBS N_f txTime p i) T_f (pAvg i)
    dsimp only [Z']
    linarith
  have hL_diff :
      lyapunovQuadratic servingBS H' Z' - lyapunovQuadratic servingBS H Z =
        (1 / 2) * (∑ i : B, ∑ j ∈ associatedUEs servingBS i, ((H' j i) ^ 2 - (H j i) ^ 2)) +
          (1 / 2) * ∑ i : B, ((Z' i) ^ 2 - (Z i) ^ 2) := by
    rw [lyapunovQuadratic_def, lyapunovQuadratic_def]
    simp only [Finset.sum_sub_distrib]
    ring
  have hH_split :
      (1 / 2 : ℝ) *
          ∑ i : B, ∑ j ∈ associatedUEs servingBS i,
            ((γAux j i - X j i) ^ 2 + 2 * H j i * (γAux j i - X j i)) =
        (1 / 2) * (∑ i : B, ∑ j ∈ associatedUEs servingBS i, (γAux j i - X j i) ^ 2) +
          (∑ i : B, ∑ j ∈ associatedUEs servingBS i, H j i * γAux j i) -
          ∑ i : B, ∑ j ∈ associatedUEs servingBS i, H j i * X j i := by
    have hinner : ∀ i : B,
        (1 / 2 : ℝ) *
            ∑ j ∈ associatedUEs servingBS i,
              ((γAux j i - X j i) ^ 2 + 2 * H j i * (γAux j i - X j i)) =
          (1 / 2) * (∑ j ∈ associatedUEs servingBS i, (γAux j i - X j i) ^ 2) +
            (∑ j ∈ associatedUEs servingBS i, H j i * γAux j i) -
            ∑ j ∈ associatedUEs servingBS i, H j i * X j i := by
      intro i
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [Finset.mul_sum (Finset.univ : Finset B), hinner, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  have hZ_split :
      (1 / 2 : ℝ) *
          ∑ i : B,
            ((frameBSEnergy servingBS N_f txTime p i - T_f * pAvg i) ^ 2 +
              2 * Z i * (frameBSEnergy servingBS N_f txTime p i - T_f * pAvg i)) =
        (1 / 2) * (∑ i : B, (frameBSEnergy servingBS N_f txTime p i - T_f * pAvg i) ^ 2) +
          ∑ i : B, (frameBSEnergy servingBS N_f txTime p i - T_f * pAvg i) * Z i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsub1 :
      subproblem1Obj servingBS V U_fn H γAux =
        V * (∑ i : B, ∑ j ∈ associatedUEs servingBS i, U_fn (γAux j i)) -
          ∑ i : B, ∑ j ∈ associatedUEs servingBS i, H j i * γAux j i := by
    rw [subproblem1Obj_def]
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have hdriftZ :
      lyapunovPowerThroughputDrift servingBS N_f T_f pAvg H Z
          (fun n j i ↦ txTime n j i * p n j i) X =
        (∑ i : B, (frameBSEnergy servingBS N_f txTime p i - T_f * pAvg i) * Z i) -
          ∑ i : B, ∑ j ∈ associatedUEs servingBS i, H j i * X j i := by
    rw [lyapunovPowerThroughputDrift_def]
    simp_rw [← frameBSEnergy_def]
    rw [Finset.sum_sub_distrib]
  rw [hL_diff, hsub1, hdriftZ]
  linarith

/-- Neely $O(1/V)$ finite-horizon optimality-backlog bound: starting from empty virtual queues
`HSeq 0 = 0`, `ZSeq 0 = 0` with `0 < V` and `1 ≤ K`, if the per-frame drift-plus-penalty is at
most `B_max - V * U_star` for every `k < K`, then the time-averaged utility over `K` frames is at
least `U_star - B_max / V`. -/
theorem neely_avg_utility_ge_sub_div_V (servingBS : U → B)
    {HSeq : ℕ → U → B → ℝ} {ZSeq : ℕ → B → ℝ} {frameUtil : ℕ → ℝ}
    {V B_max U_star : ℝ} {K : ℕ}
    (hH0 : HSeq 0 = 0) (hZ0 : ZSeq 0 = 0) (hV : 0 < V) (hK : 1 ≤ K)
    (hdrift : ∀ k < K,
      lyapunovQuadratic servingBS (HSeq (k + 1)) (ZSeq (k + 1)) -
          lyapunovQuadratic servingBS (HSeq k) (ZSeq k) - V * frameUtil k ≤
        B_max - V * U_star) :
    U_star - B_max / V ≤ (∑ k ∈ Finset.range K, frameUtil k) / (K : ℝ) := by
  let L : ℕ → ℝ := fun k ↦ lyapunovQuadratic servingBS (HSeq k) (ZSeq k)
  have hsum :
      ∑ k ∈ Finset.range K, (L (k + 1) - L k - V * frameUtil k) ≤
        ∑ _k ∈ Finset.range K, (B_max - V * U_star) :=
    Finset.sum_le_sum fun k hk ↦ hdrift k (Finset.mem_range.mp hk)
  have htel :
      ∑ k ∈ Finset.range K, (L (k + 1) - L k - V * frameUtil k) =
        L K - L 0 - V * ∑ k ∈ Finset.range K, frameUtil k := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub L K, ← Finset.mul_sum]
  have hL0 : L 0 = 0 := by dsimp only [L]; rw [hH0, hZ0, lyapunovQuadratic_zero]
  have hLK : 0 ≤ L K := lyapunovQuadratic_nonneg servingBS (HSeq K) (ZSeq K)
  rw [htel, hL0, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hmul : (K : ℝ) * (V * U_star - B_max) ≤ V * ∑ k ∈ Finset.range K, frameUtil k := by
    linarith
  rw [sub_le_iff_le_add, div_add_div _ _ hKpos.ne' hV.ne', le_div_iff₀ (mul_pos hKpos hV)]
  linarith

end LyapunovDrift

/-! ### Automatic Payoff Weight Determination from Virtual Queues -/

section PayoffWeights

/-- Throughput reward weight $\alpha_i = H \cdot N_b$ assigned by the Lyapunov framework to a
scheduled link with throughput queue `H` over a block of `N_b` slots. -/
def lyapunovAlphaWeight (H : ℝ) (N_b : ℕ) : ℝ := H * (N_b : ℝ)

/-- Unfolding equation for `lyapunovAlphaWeight`. -/
theorem lyapunovAlphaWeight_def (H : ℝ) (N_b : ℕ) :
    lyapunovAlphaWeight H N_b = H * (N_b : ℝ) := by rfl

@[simp, grind =]
theorem lyapunovAlphaWeight_zero_queue (N_b : ℕ) :
    lyapunovAlphaWeight 0 N_b = 0 := by simp [lyapunovAlphaWeight_def]

@[simp, grind =]
theorem lyapunovAlphaWeight_zero_slots (H : ℝ) :
    lyapunovAlphaWeight H 0 = 0 := by simp [lyapunovAlphaWeight_def]

/-- `lyapunovAlphaWeight` is nonnegative whenever `0 ≤ H`. -/
theorem lyapunovAlphaWeight_nonneg {H : ℝ} (hH : 0 ≤ H) (N_b : ℕ) :
    0 ≤ lyapunovAlphaWeight H N_b := mul_nonneg hH (Nat.cast_nonneg N_b)

/-- Power penalty weight $\beta_i = Z \cdot N_b$ assigned by the Lyapunov framework to a base
station with transmit-power queue `Z` over a block of `N_b` slots. -/
def lyapunovBetaWeight (Z : ℝ) (N_b : ℕ) : ℝ := Z * (N_b : ℝ)

/-- Unfolding equation for `lyapunovBetaWeight`. -/
theorem lyapunovBetaWeight_def (Z : ℝ) (N_b : ℕ) :
    lyapunovBetaWeight Z N_b = Z * (N_b : ℝ) := by rfl

@[simp, grind =]
theorem lyapunovBetaWeight_zero_queue (N_b : ℕ) :
    lyapunovBetaWeight 0 N_b = 0 := by simp [lyapunovBetaWeight_def]

@[simp, grind =]
theorem lyapunovBetaWeight_zero_slots (Z : ℝ) :
    lyapunovBetaWeight Z 0 = 0 := by simp [lyapunovBetaWeight_def]

/-- `lyapunovBetaWeight` is nonnegative whenever `0 ≤ Z`. -/
theorem lyapunovBetaWeight_nonneg {Z : ℝ} (hZ : 0 ≤ Z) (N_b : ℕ) :
    0 ≤ lyapunovBetaWeight Z N_b := mul_nonneg hZ (Nat.cast_nonneg N_b)

/-- For any positive slot count `N_b`, the penalty-to-reward weight ratio $\beta_i / \alpha_i$
cancels `N_b` and equals the raw virtual-queue ratio $Z_i / H_{j_i, i}$. -/
theorem lyapunovBetaWeight_div_lyapunovAlphaWeight (H Z : ℝ) {N_b : ℕ} (hNb : 0 < N_b) :
    lyapunovBetaWeight Z N_b / lyapunovAlphaWeight H N_b = Z / H := by
  rw [lyapunovBetaWeight_def, lyapunovAlphaWeight_def,
    mul_div_mul_right Z H (Nat.cast_ne_zero.mpr hNb.ne')]

/-- When scheduled UE `sched i` receives data for the full block duration `blockDuration N_b T_s`,
the single-block Sub-problem 2 maximization objective for base station `i` rewrites in slot-reward
form with weights `lyapunovAlphaWeight` and `lyapunovBetaWeight`. -/
theorem blockSubproblem2Obj_eq_lyapunovWeighted_slot_form {B U : Type*} [Fintype B]
    (H : U → B → ℝ) (Z : B → ℝ) (N_b : ℕ) (T_s W : ℝ)
    (sched : B → U) (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B) (p : B → ℝ) :
    H (sched i) i *
        (blockDuration N_b T_s * W * Real.log (1 + ueSINR p linkGain noisePow (sched i) i)) -
      Z i * (blockDuration N_b T_s * p i) =
    lyapunovAlphaWeight (H (sched i) i) N_b * T_s * W *
        Real.log (1 + ueSINR p linkGain noisePow (sched i) i) -
      lyapunovBetaWeight (Z i) N_b * T_s * p i := by
  rw [blockDuration_def, lyapunovAlphaWeight_def, lyapunovBetaWeight_def]; ring

/-- The single-block Sub-problem 2 maximization objective equals `T_s` times `bsPayoff` evaluated
at the Lyapunov weights $\alpha_i = H_{j_i, i} N_b$ and $\beta_i = Z_i N_b$. -/
theorem blockSubproblem2Obj_eq_slotDuration_mul_bsPayoff {B U : Type*} [Fintype B]
    (H : U → B → ℝ) (Z : B → ℝ) (N_b : ℕ) (T_s W : ℝ)
    (sched : B → U) (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B) (p : B → ℝ) :
    H (sched i) i *
        (blockDuration N_b T_s * W * Real.log (1 + ueSINR p linkGain noisePow (sched i) i)) -
      Z i * (blockDuration N_b T_s * p i) =
    T_s *
      bsPayoff (fun i' ↦ lyapunovAlphaWeight (H (sched i') i') N_b)
        (fun i' ↦ lyapunovBetaWeight (Z i') N_b) W sched linkGain noisePow i p := by
  rw [blockSubproblem2Obj_eq_lyapunovWeighted_slot_form, bsPayoff_def]; ring

/-- Equivalently, in terms of unscaled virtual-queue weights, the single-block Sub-problem 2
maximization objective equals `blockDuration N_b T_s` times `bsPayoff` with $\alpha_i = H_{j_i, i}$
and $\beta_i = Z_i$. -/
theorem blockSubproblem2Obj_eq_blockDuration_mul_bsPayoff {B U : Type*} [Fintype B]
    (H : U → B → ℝ) (Z : B → ℝ) (N_b : ℕ) (T_s W : ℝ)
    (sched : B → U) (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B) (p : B → ℝ) :
    H (sched i) i *
        (blockDuration N_b T_s * W * Real.log (1 + ueSINR p linkGain noisePow (sched i) i)) -
      Z i * (blockDuration N_b T_s * p i) =
    blockDuration N_b T_s *
      bsPayoff (fun i' ↦ H (sched i') i') Z W sched linkGain noisePow i p := by
  rw [bsPayoff_def]; ring

/-- For positive slot duration `T_s > 0`, maximizing base station `i`'s single-block Sub-problem 2
objective over any constraint set `S` is equivalent to maximizing `bsPayoff` with weights
`lyapunovAlphaWeight` and `lyapunovBetaWeight`. -/
theorem isMaxOn_blockSubproblem2Obj_iff_bsPayoff {B U : Type*} [Fintype B]
    (H : U → B → ℝ) (Z : B → ℝ) (N_b : ℕ) {T_s : ℝ} (hTs : 0 < T_s) (W : ℝ)
    (sched : B → U) (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B)
    (S : Set (B → ℝ)) (pStar : B → ℝ) :
    IsMaxOn
        (fun p ↦
          H (sched i) i *
              (blockDuration N_b T_s * W *
                Real.log (1 + ueSINR p linkGain noisePow (sched i) i)) -
            Z i * (blockDuration N_b T_s * p i))
        S pStar ↔
      IsMaxOn
        (bsPayoff (fun i' ↦ lyapunovAlphaWeight (H (sched i') i') N_b)
          (fun i' ↦ lyapunovBetaWeight (Z i') N_b) W sched linkGain noisePow i)
        S pStar := by
  simp only [isMaxOn_iff, blockSubproblem2Obj_eq_slotDuration_mul_bsPayoff,
    mul_le_mul_iff_right₀ hTs]

end PayoffWeights

/-! ### Closed-Form Solution of Sub-Problem 1 for $\alpha$-Fair Utility $U(x) = x^{3/5}$ -/

section AlphaFairSubproblem1

/-- Nonnegative-guarded $\alpha$-fair throughput utility $U(x) = x^{3/5}$ (corresponding to
fairness parameter $\alpha = 2/5$), extended by `0` on $(-\infty, 0)$. -/
noncomputable def paperAlphaFairUtility (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((3 : ℝ) / 5) else 0

/-- Unfolding equation for `paperAlphaFairUtility`. -/
theorem paperAlphaFairUtility_def (x : ℝ) :
    paperAlphaFairUtility x = if 0 ≤ x then x ^ ((3 : ℝ) / 5) else 0 := by rfl

@[simp, grind =]
theorem paperAlphaFairUtility_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    paperAlphaFairUtility x = x ^ ((3 : ℝ) / 5) := by
  rw [paperAlphaFairUtility_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

@[simp, grind =]
theorem paperAlphaFairUtility_of_neg {x : ℝ} (hx : x < 0) :
    paperAlphaFairUtility x = 0 := by
  rw [paperAlphaFairUtility_def, ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt_of_ge h)]

theorem paperAlphaFairUtility_zero : paperAlphaFairUtility 0 = 0 := by
  rw [paperAlphaFairUtility_of_nonneg le_rfl, Real.zero_rpow (by norm_num)]

/-- `paperAlphaFairUtility` is nonnegative on all of `ℝ`. -/
theorem paperAlphaFairUtility_nonneg (x : ℝ) : 0 ≤ paperAlphaFairUtility x := by
  rw [paperAlphaFairUtility_def]
  split_ifs with hx
  · exact Real.rpow_nonneg hx _
  · exact le_rfl

/-- On $[0, \infty)$, `paperAlphaFairUtility` equals $\frac{3}{5}$ times
`Optimization.alphaUtilityReal (2 / 5)`. -/
theorem paperAlphaFairUtility_eq_mul_alphaUtilityReal {x : ℝ} (hx : 0 ≤ x) :
    paperAlphaFairUtility x = (3 / 5 : ℝ) * Optimization.alphaUtilityReal (2 / 5) x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [paperAlphaFairUtility_zero,
      Optimization.alphaUtilityReal_zero_of_lt_one (by norm_num : (2 / 5 : ℝ) < 1), mul_zero]
  · rw [paperAlphaFairUtility_of_nonneg hxpos.le,
      Optimization.alphaUtilityReal_ne_one (by norm_num : (2 / 5 : ℝ) ≠ 1) x]
    have hexp : (1 - (2 / 5 : ℝ)) = (3 : ℝ) / 5 := by norm_num
    rw [hexp]; ring

/-- `paperAlphaFairUtility` is concave on $[0, \infty)$. -/
theorem concaveOn_Ici_paperAlphaFairUtility :
    ConcaveOn ℝ (Set.Ici 0) paperAlphaFairUtility := by
  have hc := (Optimization.concaveOn_Ici_alphaUtilityReal
    (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)).smul
    (by norm_num : (0 : ℝ) ≤ 3 / 5)
  refine hc.congr fun x hx ↦ ?_
  simpa only [smul_eq_mul] using (paperAlphaFairUtility_eq_mul_alphaUtilityReal hx).symm

/-- `paperAlphaFairUtility` is strictly concave on $[0, \infty)$. -/
theorem strictConcaveOn_Ici_paperAlphaFairUtility :
    StrictConcaveOn ℝ (Set.Ici 0) paperAlphaFairUtility := by
  have hsc := Optimization.strictConcaveOn_Ici_alphaUtilityReal
    (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := mul_lt_mul_of_pos_left (hsc.2 hx hy hxy ha hb hab) (by norm_num : (0 : ℝ) < 3 / 5)
  simp only [smul_eq_mul] at hlt ⊢
  rw [paperAlphaFairUtility_eq_mul_alphaUtilityReal hx,
    paperAlphaFairUtility_eq_mul_alphaUtilityReal hy,
    paperAlphaFairUtility_eq_mul_alphaUtilityReal (add_nonneg (mul_nonneg ha.le hx)
      (mul_nonneg hb.le hy))]
  linarith

/-- `paperAlphaFairUtility` is continuous on $[0, \infty)$. -/
theorem continuousOn_Ici_paperAlphaFairUtility :
    ContinuousOn paperAlphaFairUtility (Set.Ici 0) :=
  (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 5)).continuousOn.congr
    fun _ hx ↦ paperAlphaFairUtility_of_nonneg hx

/-- `paperAlphaFairUtility` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_Ici_paperAlphaFairUtility :
    StrictMonoOn paperAlphaFairUtility (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [paperAlphaFairUtility_of_nonneg hx, paperAlphaFairUtility_of_nonneg hy]
  exact Real.rpow_lt_rpow hx hxy (by norm_num)

/-- `paperAlphaFairUtility` is monotone on $[0, \infty)$. -/
theorem monotoneOn_Ici_paperAlphaFairUtility :
    MonotoneOn paperAlphaFairUtility (Set.Ici 0) :=
  strictMonoOn_Ici_paperAlphaFairUtility.monotoneOn

/-- Specialization of `avgUtility_le_utility_avgThroughput` to `paperAlphaFairUtility`. -/
theorem avgPaperAlphaFairUtility_le_of_meanRateStable {H₀ γBar XBar uBar : ℝ}
    {γSeq XSeq : ℕ → ℝ} (hγ_nonneg : ∀ k, 0 ≤ γSeq k) (hX_nonneg : ∀ k, 0 ≤ XSeq k)
    (hStable : Tendsto (fun K : ℕ ↦ throughputQueueSeq H₀ γSeq XSeq K / (K : ℝ)) atTop (𝓝 0))
    (hγ : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range K, γSeq k) / (K : ℝ)) atTop (𝓝 γBar))
    (hX : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range K, XSeq k) / (K : ℝ)) atTop (𝓝 XBar))
    (hu : Tendsto
      (fun K : ℕ ↦ (∑ k ∈ Finset.range K, paperAlphaFairUtility (γSeq k)) / (K : ℝ))
      atTop (𝓝 uBar)) :
    uBar ≤ paperAlphaFairUtility XBar :=
  avgUtility_le_utility_avgThroughput concaveOn_Ici_paperAlphaFairUtility
    continuousOn_Ici_paperAlphaFairUtility monotoneOn_Ici_paperAlphaFairUtility
    hγ_nonneg hX_nonneg hStable hγ hX hu

/-- Closed-form optimal auxiliary variable $\gamma^* \in [0, \gamma_{\max}]$ maximizing
$V \gamma^{3/5} - H \gamma$ on $[0, \gamma_{\max}]$: equals $\gamma_{\max}$ when $H \le 0$, and
$\min\bigl((3 V / (5 H))^{5/2}, \gamma_{\max}\bigr)$ when $H > 0$. -/
noncomputable def subproblem1OptGamma (V H γMax : ℝ) : ℝ :=
  if H ≤ 0 then γMax else min ((3 * V / (5 * H)) ^ ((5 : ℝ) / 2)) γMax

/-- Unfolding equation for `subproblem1OptGamma`. -/
theorem subproblem1OptGamma_def (V H γMax : ℝ) :
    subproblem1OptGamma V H γMax =
      if H ≤ 0 then γMax else min ((3 * V / (5 * H)) ^ ((5 : ℝ) / 2)) γMax := by rfl

@[simp, grind =]
theorem subproblem1OptGamma_of_nonpos {H : ℝ} (hH : H ≤ 0) (V γMax : ℝ) :
    subproblem1OptGamma V H γMax = γMax := by
  rw [subproblem1OptGamma_def, ite_eq_left_iff.mpr fun h ↦ absurd hH h]

@[simp, grind =]
theorem subproblem1OptGamma_of_pos {H : ℝ} (hH : 0 < H) (V γMax : ℝ) :
    subproblem1OptGamma V H γMax = min ((3 * V / (5 * H)) ^ ((5 : ℝ) / 2)) γMax := by
  rw [subproblem1OptGamma_def, ite_eq_right_iff.mpr fun h ↦ absurd hH (not_lt_of_ge h)]

/-- For nonnegative `V` and `γMax`, `subproblem1OptGamma V H γMax` belongs to `[0, γMax]`. -/
theorem subproblem1OptGamma_mem_Icc {V H γMax : ℝ} (hV : 0 ≤ V) (hγMax : 0 ≤ γMax) :
    subproblem1OptGamma V H γMax ∈ Set.Icc 0 γMax := by
  rw [subproblem1OptGamma_def]
  split_ifs with hH
  · exact ⟨hγMax, le_rfl⟩
  · have hHpos : 0 < H := not_le.mp hH
    have hr : 0 ≤ (3 * V / (5 * H)) ^ ((5 : ℝ) / 2) :=
      Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
    exact ⟨le_min hr hγMax, min_le_right _ _⟩

private lemma paperAlphaFairUtility_sub_lt_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hxy : y ≠ x) :
    paperAlphaFairUtility y - paperAlphaFairUtility x <
      (3 / 5 : ℝ) * ((y - x) / x ^ (2 / 5 : ℝ)) := by
  rcases hy.eq_or_lt with rfl | hy_pos
  · rw [paperAlphaFairUtility_zero, paperAlphaFairUtility_of_nonneg hx.le, zero_sub, zero_sub,
      neg_div, mul_neg]
    have hpow : x / x ^ (2 / 5 : ℝ) = x ^ ((3 : ℝ) / 5) := by
      conv_lhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_sub hx]; norm_num
    rw [hpow]
    linarith [Real.rpow_pos_of_pos hx ((3 : ℝ) / 5)]
  · have hlt := Optimization.alphaUtilityReal_sub_lt (by norm_num : (0 : ℝ) < 2 / 5) hx hy_pos
      hxy.symm
    have hm := mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 3 / 5)
    rw [paperAlphaFairUtility_eq_mul_alphaUtilityReal hy,
      paperAlphaFairUtility_eq_mul_alphaUtilityReal hx.le]
    linarith

private lemma strictMax_subproblem1OptGamma {V H γMax y : ℝ} (hV : 0 < V) (hH : 0 ≤ H)
    (hy : y ∈ Set.Icc 0 γMax) (hne : y ≠ subproblem1OptGamma V H γMax) :
    V * paperAlphaFairUtility y - H * y <
      V * paperAlphaFairUtility (subproblem1OptGamma V H γMax) -
        H * subproblem1OptGamma V H γMax := by
  rcases hH.eq_or_lt with rfl | hH_pos
  · rw [subproblem1OptGamma_of_nonpos le_rfl] at hne ⊢
    have hlt : y < γMax := lt_of_le_of_ne hy.2 hne
    have hmono := strictMonoOn_Ici_paperAlphaFairUtility hy.1 (hy.1.trans hlt.le) hlt
    linarith [mul_lt_mul_of_pos_left hmono hV]
  · let γU : ℝ := (3 * V / (5 * H)) ^ ((5 : ℝ) / 2)
    let γStar : ℝ := min γU γMax
    have hStar_eq : subproblem1OptGamma V H γMax = γStar := subproblem1OptGamma_of_pos hH_pos V γMax
    rw [hStar_eq] at hne ⊢
    have hγMax : 0 ≤ γMax := hy.1.trans hy.2
    have hbase_pos : 0 < 3 * V / (5 * H) := div_pos (by linarith) (by linarith)
    have hγU_pos : 0 < γU := Real.rpow_pos_of_pos hbase_pos _
    rcases hγMax.eq_or_lt with rfl | hγMax_pos
    · have hy0 : y = 0 := le_antisymm hy.2 hy.1
      have hStar0 : γStar = 0 := min_eq_right hγU_pos.le
      exact absurd (hy0.trans hStar0.symm) hne
    · have hStar_pos : 0 < γStar := lt_min hγU_pos hγMax_pos
      have htan := mul_lt_mul_of_pos_left
        (paperAlphaFairUtility_sub_lt_tangent hStar_pos hy.1 hne) hV
      have hdiff_lt :
          (V * paperAlphaFairUtility y - H * y) -
              (V * paperAlphaFairUtility γStar - H * γStar) <
            (3 * V / (5 * γStar ^ (2 / 5 : ℝ)) - H) * (y - γStar) := by
        have hrew : V * ((3 / 5 : ℝ) * ((y - γStar) / γStar ^ (2 / 5 : ℝ))) - H * (y - γStar) =
            (3 * V / (5 * γStar ^ (2 / 5 : ℝ)) - H) * (y - γStar) := by ring
        linarith
      have hrhs_nonpos : (3 * V / (5 * γStar ^ (2 / 5 : ℝ)) - H) * (y - γStar) ≤ 0 := by
        rcases le_or_gt γU γMax with hle | hgt
        · have hpow : γStar ^ (2 / 5 : ℝ) = 3 * V / (5 * H) := by
            dsimp only [γStar, γU]
            rw [min_eq_left hle, ← Real.rpow_mul hbase_pos.le]
            norm_num
          have hslope0 : 3 * V / (5 * γStar ^ (2 / 5 : ℝ)) - H = 0 := by
            rw [hpow]; have hH0 : H ≠ 0 := hH_pos.ne'; field_simp; ring
          rw [hslope0, zero_mul]
        · have hStarM : γStar = γMax := min_eq_right hgt.le
          have hpow_lt : γStar ^ (2 / 5 : ℝ) < 3 * V / (5 * H) := by
            calc
              γStar ^ (2 / 5 : ℝ) < γU ^ (2 / 5 : ℝ) := by
                rw [hStarM]; exact Real.rpow_lt_rpow hγMax_pos.le hgt (by norm_num)
              _ = 3 * V / (5 * H) := by
                dsimp only [γU]; rw [← Real.rpow_mul hbase_pos.le]; norm_num
          have hStarPow_pos : 0 < 5 * γStar ^ (2 / 5 : ℝ) :=
            mul_pos (by norm_num) (Real.rpow_pos_of_pos hStar_pos _)
          have hslope_pos : 0 < 3 * V / (5 * γStar ^ (2 / 5 : ℝ)) - H := by
            rw [sub_pos, lt_div_iff₀ hStarPow_pos]
            have hm := mul_lt_mul_of_pos_left hpow_lt (mul_pos (by norm_num : (0 : ℝ) < 5) hH_pos)
            have hcancel : 5 * H * (3 * V / (5 * H)) = 3 * V := by
              have hH0 : H ≠ 0 := hH_pos.ne'; field_simp
            linarith
          have hy_lt : y - γStar < 0 := by
            rw [sub_neg, hStarM]; exact lt_of_le_of_ne hy.2 (hStarM ▸ hne)
          exact mul_nonpos_of_nonneg_of_nonpos hslope_pos.le hy_lt.le
      linarith

/-- For `0 < V`, `0 ≤ H`, and `0 ≤ γMax`, `subproblem1OptGamma V H γMax` is the unique maximizer of
$y \mapsto V U(y) - H y$ over $[0, \gamma_{\max}]$ for $U = \mathrm{paperAlphaFairUtility}$. -/
theorem isUniqueMaxOn_subproblem1OptGamma {V H γMax : ℝ} (hV : 0 < V) (hH : 0 ≤ H)
    (hγMax : 0 ≤ γMax) (γ : ℝ) :
    (γ ∈ Set.Icc 0 γMax ∧
      IsMaxOn (fun y ↦ V * paperAlphaFairUtility y - H * y) (Set.Icc 0 γMax) γ) ↔
      γ = subproblem1OptGamma V H γMax := by
  rw [isMaxOn_iff]
  constructor
  · rintro ⟨hγ_mem, hmax⟩
    by_contra hne
    have hlt := strictMax_subproblem1OptGamma hV hH hγ_mem hne
    have hge := hmax (subproblem1OptGamma V H γMax) (subproblem1OptGamma_mem_Icc hV.le hγMax)
    linarith
  · rintro rfl
    refine ⟨subproblem1OptGamma_mem_Icc hV.le hγMax, fun y hy ↦ ?_⟩
    by_cases hne : y = subproblem1OptGamma V H γMax
    · rw [hne]
    · exact (strictMax_subproblem1OptGamma hV hH hy hne).le

/-- Coordinatewise closed-form solution of Sub-problem 1 across the entire cellular network:
choosing `γAux j i = subproblem1OptGamma V (H j i) (γMax j i)` uniquely maximizes `subproblem1Obj`
on every associated link `(j, i)` over the box constraints `γAux j i ∈ [0, γMax j i]`. -/
theorem isUniqueMaxOn_subproblem1Obj_paperAlphaFairUtility {B U : Type*} [Fintype B] [Fintype U]
    (servingBS : U → B) {V : ℝ} (hV : 0 < V) {H γMax : U → B → ℝ}
    (hH : ∀ i, ∀ j ∈ associatedUEs servingBS i, 0 ≤ H j i)
    (hγMax : ∀ i, ∀ j ∈ associatedUEs servingBS i, 0 ≤ γMax j i)
    (γAux : U → B → ℝ) :
    ((∀ i, ∀ j ∈ associatedUEs servingBS i, γAux j i ∈ Set.Icc 0 (γMax j i)) ∧
      IsMaxOn (subproblem1Obj servingBS V paperAlphaFairUtility H)
        {γ | ∀ i, ∀ j ∈ associatedUEs servingBS i, γ j i ∈ Set.Icc 0 (γMax j i)} γAux) ↔
      ∀ i, ∀ j ∈ associatedUEs servingBS i,
        γAux j i = subproblem1OptGamma V (H j i) (γMax j i) := by
  let γOpt : U → B → ℝ := fun j i ↦ subproblem1OptGamma V (H j i) (γMax j i)
  have hOpt_mem : ∀ i, ∀ j ∈ associatedUEs servingBS i, γOpt j i ∈ Set.Icc 0 (γMax j i) :=
    fun i j hj ↦ subproblem1OptGamma_mem_Icc hV.le (hγMax i j hj)
  have hterm_le : ∀ {γ : U → B → ℝ},
      (∀ i, ∀ j ∈ associatedUEs servingBS i, γ j i ∈ Set.Icc 0 (γMax j i)) →
      ∀ i, ∀ j ∈ associatedUEs servingBS i,
        V * paperAlphaFairUtility (γ j i) - H j i * γ j i ≤
          V * paperAlphaFairUtility (γOpt j i) - H j i * γOpt j i := by
    intro γ hγ i j hj
    have huniq := ((isUniqueMaxOn_subproblem1OptGamma hV (hH i j hj) (hγMax i j hj)
      (γOpt j i)).mpr rfl).2
    rw [isMaxOn_iff] at huniq
    exact huniq (γ j i) (hγ i j hj)
  rw [isMaxOn_iff]
  constructor
  · rintro ⟨hmem, hmax⟩ i₀ j₀ hj₀
    by_contra hne
    have hge := hmax γOpt hOpt_mem
    rw [subproblem1Obj_def, subproblem1Obj_def] at hge
    have hlt_i₀ := Finset.sum_lt_sum (fun j hj ↦ hterm_le hmem i₀ j hj)
      ⟨j₀, hj₀, strictMax_subproblem1OptGamma hV (hH i₀ j₀ hj₀) (hmem i₀ j₀ hj₀) hne⟩
    have hsum_lt := Finset.sum_lt_sum
      (fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hterm_le hmem i j hj)
      ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
    linarith
  · intro heq
    refine ⟨fun i j hj ↦ heq i j hj ▸ hOpt_mem i j hj, fun γ hγ ↦ ?_⟩
    rw [subproblem1Obj_def, subproblem1Obj_def]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
    rw [heq i j hj]
    exact hterm_le hγ i j hj

end AlphaFairSubproblem1

/-! ### Four-BS, Twelve-UE Cellular Benchmark Network and Joint Non-Vacuity -/

section ExperimentNetwork

/-- Exogenous association map partitioning twelve user equipments (`Fin 12`) into four three-UE
cells (`Fin 4`) via `j ↦ j / 3`. -/
def expServingBS (j : Fin 12) : Fin 4 := ⟨j.val / 3, by omega⟩

/-- Unfolding equation for `expServingBS`. -/
theorem expServingBS_def (j : Fin 12) : expServingBS j = ⟨j.val / 3, by omega⟩ := by rfl

@[simp, grind =]
theorem val_expServingBS (j : Fin 12) : (expServingBS j).val = j.val / 3 := by rfl

/-- Cell-edge single-UE block schedule selecting the first associated UE `3 * i` of each base
station `i : Fin 4`. -/
def expCellEdgeSched (i : Fin 4) : Fin 12 := ⟨3 * i.val, by omega⟩

/-- Unfolding equation for `expCellEdgeSched`. -/
theorem expCellEdgeSched_def (i : Fin 4) : expCellEdgeSched i = ⟨3 * i.val, by omega⟩ := by rfl

@[simp, grind =]
theorem val_expCellEdgeSched (i : Fin 4) : (expCellEdgeSched i).val = 3 * i.val := by rfl

/-- Cell-center single-UE block schedule selecting the third associated UE `3 * i + 2` of each base
station `i : Fin 4`. -/
def expCellCenterSched (i : Fin 4) : Fin 12 := ⟨3 * i.val + 2, by omega⟩

/-- Unfolding equation for `expCellCenterSched`. -/
theorem expCellCenterSched_def (i : Fin 4) : expCellCenterSched i = ⟨3 * i.val + 2, by omega⟩ := by
  rfl

@[simp, grind =]
theorem val_expCellCenterSched (i : Fin 4) : (expCellCenterSched i).val = 3 * i.val + 2 := by rfl

/-- Every base station in the 4-BS, 12-UE benchmark network serves at least one associated UE. -/
theorem surjective_expServingBS : Function.Surjective expServingBS := by
  intro i
  refine ⟨expCellEdgeSched i, ?_⟩
  ext; simp only [val_expServingBS, val_expCellEdgeSched]; omega

/-- `expCellEdgeSched` is a valid single-UE block schedule for `expServingBS`. -/
theorem isBlockSchedule_expCellEdgeSched : IsBlockSchedule expServingBS expCellEdgeSched := by
  rw [isBlockSchedule_iff]; intro i; ext; simp only [val_expServingBS, val_expCellEdgeSched]; omega

/-- `expCellCenterSched` is a valid single-UE block schedule for `expServingBS`. -/
theorem isBlockSchedule_expCellCenterSched : IsBlockSchedule expServingBS expCellCenterSched := by
  rw [isBlockSchedule_iff]
  intro i; ext; simp only [val_expServingBS, val_expCellCenterSched]; omega

/-- Explicit three-element characterization of the associated-UE fiber $\mathcal{K}_i$ in the
4-BS, 12-UE benchmark network. -/
theorem associatedUEs_expServingBS_eq (i : Fin 4) :
    associatedUEs expServingBS i =
      {⟨3 * i.val, by omega⟩, ⟨3 * i.val + 1, by omega⟩, ⟨3 * i.val + 2, by omega⟩} := by
  ext j
  simp only [mem_associatedUEs_iff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    val_expServingBS]
  omega

/-- Every base station in the 4-BS, 12-UE benchmark network is associated with exactly `3` UEs. -/
theorem card_associatedUEs_expServingBS (i : Fin 4) :
    (associatedUEs expServingBS i).card = 3 := by
  rw [associatedUEs_expServingBS_eq]
  have h01 : (⟨3 * i.val, by omega⟩ : Fin 12) ∉
      ({⟨3 * i.val + 1, by omega⟩, ⟨3 * i.val + 2, by omega⟩} : Finset (Fin 12)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have h12 : (⟨3 * i.val + 1, by omega⟩ : Fin 12) ∉
      ({⟨3 * i.val + 2, by omega⟩} : Finset (Fin 12)) := by
    simp only [Finset.mem_singleton, Fin.ext_iff]; omega
  rw [Finset.card_insert_of_notMem h01, Finset.card_insert_of_notMem h12, Finset.card_singleton]

/-- Planar site coordinates (in meters) of the four base stations on $[0, 100]^2$. -/
noncomputable def expBSSite (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  ![!₂[30, 80], !₂[80, 70], !₂[20, 30], !₂[70, 20]] i

/-- Unfolding characterization of `expBSSite`. -/
theorem expBSSite_def (i : Fin 4) :
    expBSSite i = ![!₂[30, 80], !₂[80, 70], !₂[20, 30], !₂[70, 20]] i := by rfl

@[simp, grind =]
theorem expBSSite_zero : expBSSite 0 = !₂[30, 80] := by rfl

/-- Planar coordinates (in meters) of the twelve user equipments on $[0, 100]^2$, ordered as three
associated UEs per base station (first UE near the multi-cell interior, third UE near the outer
cell corner). -/
noncomputable def expUESite (j : Fin 12) : EuclideanSpace ℝ (Fin 2) :=
  ![!₂[62, 62], !₂[26, 52], !₂[13, 86], !₂[48, 49], !₂[83, 45], !₂[92, 87],
    !₂[41, 56], !₂[57, 25], !₂[15, 10], !₂[51, 38], !₂[90, 29], !₂[86, 12]] j

/-- Unfolding characterization of `expUESite`. -/
theorem expUESite_def (j : Fin 12) :
    expUESite j =
      ![!₂[62, 62], !₂[26, 52], !₂[13, 86], !₂[48, 49], !₂[83, 45], !₂[92, 87],
        !₂[41, 56], !₂[57, 25], !₂[15, 10], !₂[51, 38], !₂[90, 29], !₂[86, 12]] j := by rfl

@[simp, grind =]
theorem expUESite_zero : expUESite 0 = !₂[62, 62] := by rfl

/-- Every base station planar coordinate in `expBSSite` lies inside `[0, 100]`. -/
theorem expBSSite_mem_grid (i : Fin 4) (c : Fin 2) :
    expBSSite i c ∈ Set.Icc (0 : ℝ) 100 := by
  fin_cases i <;> fin_cases c <;> simp [expBSSite_def] <;> norm_num

/-- Every user equipment planar coordinate in `expUESite` lies inside `[0, 100]`. -/
theorem expUESite_mem_grid (j : Fin 12) (c : Fin 2) :
    expUESite j c ∈ Set.Icc (0 : ℝ) 100 := by
  fin_cases j <;> fin_cases c <;> simp [expUESite_def] <;> norm_num

/-- With BS antenna height $20\,\mathrm{m}$ and ground-level UEs, every 3D BS-to-UE Euclidean
distance in the 4-BS, 12-UE network is at least `20` meters. -/
theorem dist_expBS_expUE_ge_twenty (j : Fin 12) (i : Fin 4) :
    20 ≤ dist (bsPos3D (expBSSite i) 20) (uePos3D (expUESite j)) := by
  rw [dist_bsPos3D_uePos3D]
  calc
    (20 : ℝ) = Real.sqrt (20 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt (20 ^ 2 + dist (expBSSite i) (expUESite j) ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Composite downlink channel gain on the 4-BS, 12-UE benchmark network with BS keyhole antenna
`(E = 360, beamwidth = 30°, MSR = 20 dB)`, omnidirectional UE antenna `(E = 360, MSR = 0 dB)`, BS
height `20 m`, and path-loss exponent `4`. -/
noncomputable def expLinkGain (fadingAmp θBS θUE : Fin 12 → Fin 4 → ℝ)
    (j : Fin 12) (i : Fin 4) : ℝ :=
  linkChannelGain
    (keyholeGain (mainLobeGainFromMSR 360 360 0) (sideLobeGainFromMSR 360 360 0) 360 (θUE j i))
    (keyholeGain (mainLobeGainFromMSR 360 30 20) (sideLobeGainFromMSR 360 30 20) 30 (θBS j i))
    (fadingAmp j i)
    (dist (bsPos3D (expBSSite i) 20) (uePos3D (expUESite j)))
    4

/-- Unfolding equation for `expLinkGain`. -/
theorem expLinkGain_def (fadingAmp θBS θUE : Fin 12 → Fin 4 → ℝ) (j : Fin 12) (i : Fin 4) :
    expLinkGain fadingAmp θBS θUE j i =
      linkChannelGain
        (keyholeGain (mainLobeGainFromMSR 360 360 0) (sideLobeGainFromMSR 360 360 0) 360
          (θUE j i))
        (keyholeGain (mainLobeGainFromMSR 360 30 20) (sideLobeGainFromMSR 360 30 20) 30
          (θBS j i))
        (fadingAmp j i)
        (dist (bsPos3D (expBSSite i) 20) (uePos3D (expUESite j)))
        4 := by rfl

@[simp, grind =]
theorem expLinkGain_zero_fading (θBS θUE : Fin 12 → Fin 4 → ℝ) (j : Fin 12) (i : Fin 4) :
    expLinkGain 0 θBS θUE j i = 0 := by rw [expLinkGain_def, linkChannelGain_def]; simp

/-- `expLinkGain` is nonnegative for all fading realizations and beam angles. -/
theorem expLinkGain_nonneg (fadingAmp θBS θUE : Fin 12 → Fin 4 → ℝ) (j : Fin 12) (i : Fin 4) :
    0 ≤ expLinkGain fadingAmp θBS θUE j i := by
  rw [expLinkGain_def]
  refine linkChannelGain_nonneg ?_ ?_ (fadingAmp j i) ?_ 4
  · exact (keyholeGain_pos
      (mainLobeGainFromMSR_pos (by norm_num) (by norm_num) (by norm_num) 0)
      (sideLobeGainFromMSR_pos (by norm_num) (by norm_num) (by norm_num) 0)).le
  · exact (keyholeGain_pos
      (mainLobeGainFromMSR_pos (by norm_num) (by norm_num) (by norm_num) 20)
      (sideLobeGainFromMSR_pos (by norm_num) (by norm_num) (by norm_num) 20)).le
  · exact (by norm_num : (0 : ℝ) ≤ 20).trans (dist_expBS_expUE_ge_twenty j i)

/-- `expLinkGain` is strictly positive whenever the fading amplitude is nonzero. -/
theorem expLinkGain_pos {fadingAmp : Fin 12 → Fin 4 → ℝ} (θBS θUE : Fin 12 → Fin 4 → ℝ)
    {j : Fin 12} {i : Fin 4} (hf : fadingAmp j i ≠ 0) :
    0 < expLinkGain fadingAmp θBS θUE j i := by
  rw [expLinkGain_def]
  refine linkChannelGain_pos ?_ ?_ hf ?_ 4
  · exact keyholeGain_pos
      (mainLobeGainFromMSR_pos (by norm_num) (by norm_num) (by norm_num) 0)
      (sideLobeGainFromMSR_pos (by norm_num) (by norm_num) (by norm_num) 0)
  · exact keyholeGain_pos
      (mainLobeGainFromMSR_pos (by norm_num) (by norm_num) (by norm_num) 20)
      (sideLobeGainFromMSR_pos (by norm_num) (by norm_num) (by norm_num) 20)
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 20) (dist_expBS_expUE_ge_twenty j i)

/-- Every link in the 4-BS, 12-UE benchmark network has strictly positive `equivChannelGain` under
any feasible peak-constrained power profile `p i ∈ [0, 7.94]` and nonzero fading amplitude, with
calibrated thermal noise over bandwidth $W = 4 \times 10^8\,\mathrm{Hz}$. -/
theorem equivChannelGain_expNetwork_pos {p : Fin 4 → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 7.94)
    {fadingAmp : Fin 12 → Fin 4 → ℝ} (θBS θUE : Fin 12 → Fin 4 → ℝ)
    {j : Fin 12} {i : Fin 4} (hf : fadingAmp j i ≠ 0) :
    0 < equivChannelGain p (expLinkGain fadingAmp θBS θUE)
      ((10 : ℝ) ^ ((thermalNoiseDBm 1.38e-23 290 1.5 4e8 - 30) / 10)) j i :=
  equivChannelGain_pos (fun ℓ ↦ (hp ℓ).1) (expLinkGain_nonneg fadingAmp θBS θUE)
    (expLinkGain_pos θBS θUE hf)
    (rpow_thermalNoiseDBm_sub_thirty_div_ten_pos 1.38e-23 290 1.5 4e8)

/-- Probability-measure validity and exact power-moment calibration for the benchmark Nakagami
fading distribution `nakagamiMeasure 10000 100`: mean channel power $\mathbb{E}[h^2] = 100$,
variance $\mathrm{Var}(h^2) = 1$, and shape ratio $\mathbb{E}[h^2]^2 / \mathrm{Var}(h^2) = 10^4$. -/
theorem moments_expNakagami :
    IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure 10000 100) ∧
      (∫ h, h ^ 2 ∂TauCeti.Probability.nakagamiMeasure 10000 100 = 100) ∧
      (ProbabilityTheory.variance (fun h : ℝ ↦ h ^ 2)
        (TauCeti.Probability.nakagamiMeasure 10000 100) = 1) ∧
      ((∫ h, h ^ 2 ∂TauCeti.Probability.nakagamiMeasure 10000 100) ^ 2 /
        ProbabilityTheory.variance (fun h : ℝ ↦ h ^ 2)
          (TauCeti.Probability.nakagamiMeasure 10000 100) = 10000) := by
  refine ⟨TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (by norm_num) (by norm_num),
    secondMoment_nakagamiMeasure_eq (by norm_num) (by norm_num), ?_,
    nakagami_shape_eq_sq_secondMoment_div_variance_sq (by norm_num) (by norm_num)⟩
  rw [variance_sq_nakagamiMeasure_eq (by norm_num) (by norm_num)]; norm_num

/-- Joint intended-domain non-vacuity benchmark for the 4-BS, 12-UE cellular network:
simultaneously witnesses balanced 3-UE cell association, valid cell-edge and cell-center block
schedules, positive 3D distances and equivalent channel gains under peak power $7.94\,\mathrm{W}$
and bandwidth $400\,\mathrm{MHz}$, probability-measure validity of Nakagami-$(10^4, 100)$ fading,
and unique closed-form Sub-problem 1 optimality on $[0, T_f W \log(1 + g_{j,i} p_i^{\max})]$. -/
theorem expNetwork_joint_lyapunov_benchmark {V : ℝ} (hV : 0 < V)
    {H : Fin 12 → Fin 4 → ℝ} (hH : ∀ j i, 0 ≤ H j i)
    {p : Fin 4 → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 7.94)
    {fadingAmp : Fin 12 → Fin 4 → ℝ} (hf : ∀ j i, fadingAmp j i ≠ 0)
    (θBS θUE : Fin 12 → Fin 4 → ℝ) :
    let σ2 : ℝ := (10 : ℝ) ^ ((thermalNoiseDBm 1.38e-23 290 1.5 4e8 - 30) / 10)
    let g : Fin 12 → Fin 4 → ℝ := fun j i ↦
      equivChannelGain p (expLinkGain fadingAmp θBS θUE) σ2 j i
    let T_f : ℝ := frameDuration 1 100 1e-3
    let γMax : Fin 12 → Fin 4 → ℝ := fun j i ↦ T_f * 4e8 * Real.log (1 + g j i * 7.94)
    Function.Surjective expServingBS ∧
      (∀ i : Fin 4, (associatedUEs expServingBS i).card = 3) ∧
      IsBlockSchedule expServingBS expCellEdgeSched ∧
      IsBlockSchedule expServingBS expCellCenterSched ∧
      (∀ j : Fin 12, ∀ i : Fin 4, 20 ≤ dist (bsPos3D (expBSSite i) 20) (uePos3D (expUESite j))) ∧
      (∀ j : Fin 12, ∀ i : Fin 4, 0 < g j i) ∧
      IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure 10000 100) ∧
      ∀ j : Fin 12, ∀ i : Fin 4,
        0 < γMax j i ∧
        IsMaxOn (fun y ↦ V * paperAlphaFairUtility y - H j i * y) (Set.Icc 0 (γMax j i))
          (subproblem1OptGamma V (H j i) (γMax j i)) := by
  intro σ2 g T_f γMax
  have hg_pos : ∀ j i, 0 < g j i := fun j i ↦ equivChannelGain_expNetwork_pos hp θBS θUE (hf j i)
  have hTf_pos : 0 < T_f := frameDuration_pos (by norm_num) (by norm_num) (by norm_num)
  have hγMax_pos : ∀ j i, 0 < γMax j i := by
    intro j i
    have hlog : 0 < Real.log (1 + g j i * 7.94) :=
      Real.log_pos (by linarith [mul_pos (hg_pos j i) (by norm_num : (0 : ℝ) < 7.94)])
    exact mul_pos (mul_pos hTf_pos (by norm_num)) hlog
  refine ⟨surjective_expServingBS, card_associatedUEs_expServingBS,
    isBlockSchedule_expCellEdgeSched, isBlockSchedule_expCellCenterSched,
    dist_expBS_expUE_ge_twenty, hg_pos, moments_expNakagami.1, fun j i ↦ ⟨hγMax_pos j i,
      ((isUniqueMaxOn_subproblem1OptGamma hV (hH j i) (hγMax_pos j i).le _).mpr rfl).2⟩⟩

end ExperimentNetwork

/-! ### Cross-Module Q-Learning Reward, Equilibrium Suboptimality, and Storage Integration -/

/-- Under full-block transmission `blockDuration N_b T_s`, base station `i`'s single-block
Sub-problem 2 objective equals `slotReward` at `lyapunovAlphaWeight` and `lyapunovBetaWeight`. -/
theorem blockSubproblem2Obj_eq_slotReward {B U : Type*} [Fintype B]
    (H : U → B → ℝ) (Z : B → ℝ) (N_b : ℕ) (T_s W : ℝ) (sched : B → U) (linkGain : U → B → ℝ)
    (noisePow : ℝ) (i : B) (p : B → ℝ) :
    H (sched i) i * (blockDuration N_b T_s * W *
        Real.log (1 + ueSINR p linkGain noisePow (sched i) i)) -
      Z i * (blockDuration N_b T_s * p i) =
    slotReward (fun k ↦ lyapunovAlphaWeight (H (sched k) k) N_b)
      (fun k ↦ lyapunovBetaWeight (Z k) N_b) T_s W sched linkGain noisePow i p := by
  rw [blockSubproblem2Obj_eq_slotDuration_mul_bsPayoff, slotReward_eq_mul_bsPayoff]

/-- For every discrete power quantization resolution `2 ≤ P_q`, in a symmetric two-BS (`Fin 2`)
overlapping-beam regime (`gDir ≤ gInt`) with nonnegative power penalty `0 ≤ β₀` in the greedy
clamping range and single-link SNR above `(1 + √5) / 2`, full power `fun _ ↦ pMax₀` is the unique
pure Nash equilibrium on `[0, pMax₀]`, yet a discrete Q-learning profile `a : Fin 2 → Fin P_q`
achieves strictly larger `networkPayoff`. -/
theorem exists_quantizedPower_gt_nashEquilibrium_overlapping {U : Type*} {P_q : ℕ} (hP : 2 ≤ P_q)
    {α₀ β₀ W gDir gInt noisePow pMax₀ : ℝ} {sched : Fin 2 → U} {linkGain : U → Fin 2 → ℝ}
    (hg00 : linkGain (sched 0) 0 = gDir) (hg11 : linkGain (sched 1) 1 = gDir)
    (hg01 : linkGain (sched 0) 1 = gInt) (hg10 : linkGain (sched 1) 0 = gInt)
    (hgDir : 0 < gDir) (hg_le : gDir ≤ gInt) (hα : 0 < α₀) (hβ : 0 ≤ β₀)
    (hW : 0 < W) (hσ : 0 < noisePow) (hpMax : 0 < pMax₀)
    (hsmall : β₀ * (noisePow / gDir + (gInt / gDir + 1) * pMax₀) ≤ α₀ * W)
    (hsnr : (1 + Real.sqrt 5) / 2 < gDir * pMax₀ / noisePow) :
    GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc 0 pMax₀)
        (bsPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow) (fun _ ↦ pMax₀) ∧
      (∀ p : Fin 2 → ℝ,
        GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc 0 pMax₀)
          (bsPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow) p → p = fun _ ↦ pMax₀) ∧
      ∃ a : Fin 2 → Fin P_q,
        networkPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow (fun _ ↦ pMax₀) <
          networkPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow
            (fun i ↦ quantizedPower pMax₀ P_q (a i)) := by
  let a : Fin 2 → Fin P_q := fun i ↦ if i = 0 then ⟨P_q - 1, by omega⟩ else ⟨0, by omega⟩
  have hquant : (fun i ↦ quantizedPower pMax₀ P_q (a i)) =
      fun i : Fin 2 ↦ if i = 0 then pMax₀ else 0 := funext fun i ↦ by
    dsimp only [a]; split_ifs; exacts [quantizedPower_last hP, quantizedPower_zero rfl]
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · have hgInt : 0 < gInt := hgDir.trans_le hg_le
    have hg_sched : ∀ i' ℓ : Fin 2, 0 ≤ linkGain (sched i') ℓ := fun i' ℓ ↦ by
      fin_cases i' <;> fin_cases ℓ
      exacts [hg00 ▸ hgDir.le, hg01 ▸ hgInt.le, hg10 ▸ hgInt.le, hg11 ▸ hgDir.le]
    have hg_pos : ∀ i : Fin 2, 0 < linkGain (sched i) i := fun i ↦ by
      fin_cases i; exacts [hg00 ▸ hgDir, hg11 ▸ hgDir]
    have hdom : ∀ (i : Fin 2) {z : ℝ}, 0 ≤ z → z < pMax₀ →
        GameTheory.StrictlyDominatesOn (fun _ : Fin 2 ↦ Set.Icc 0 pMax₀)
          (bsPayoff (fun _ ↦ α₀) (fun _ ↦ 0) W sched linkGain noisePow) i pMax₀ z :=
      fun i _ hz₀ hz_lt ↦
        strictlyDominatesOn_pMax_of_beta_eq_zero (β := fun _ : Fin 2 ↦ (0 : ℝ))
          (pMax := fun _ ↦ pMax₀) rfl hα hW hσ hg_sched (hg_pos i) hz₀ hz_lt
    refine ⟨GameTheory.isNashEquilibriumOn_iff.mpr ⟨fun _ ↦ ⟨hpMax.le, le_rfl⟩, fun i y hy ↦ ?_⟩,
      fun p hp_nash ↦ funext fun i ↦ ?_, a, hquant.symm ▸ ?_⟩
    · rcases hy.2.eq_or_lt with rfl | hlt
      · simp only [Function.update_eq_self, le_rfl]
      · simpa only [Function.update_eq_self] using
          ((GameTheory.strictlyDominatesOn_iff.mp (hdom i hy.1 hlt)).2.2
            (fun _ ↦ pMax₀) (fun _ _ ↦ ⟨hpMax.le, le_rfl⟩)).le
    · exact (hp_nash.mem i).2.eq_or_lt.resolve_right fun hlt ↦
        GameTheory.ne_of_isNashEquilibriumOn_of_strictlyDominatesOn hp_nash
          (hdom i (hp_nash.mem i).1 hlt) rfl
    · have hcoloc := networkPayoff_fullPower_lt_singleBS_of_beta_eq_zero_colocated
        (U := Fin 2) (sched := id) (linkGain := fun _ _ ↦ gDir)
        rfl rfl rfl rfl hgDir hα hW hσ hpMax hsnr
      rw [Pi.zero_def,
        networkPayoff_twoBS_fullPower α₀ 0 W gDir gDir noisePow pMax₀ rfl rfl rfl rfl,
        networkPayoff_twoBS_singleBS α₀ 0 W gDir noisePow pMax₀ rfl] at hcoloc
      rw [networkPayoff_twoBS_fullPower α₀ 0 W gDir gInt noisePow pMax₀ hg00 hg11 hg01 hg10,
        networkPayoff_twoBS_singleBS α₀ 0 W gDir noisePow pMax₀ hg00]
      have hlog_le : Real.log (1 + (pMax₀ * gDir) / (pMax₀ * gInt + noisePow)) ≤
          Real.log (1 + (pMax₀ * gDir) / (pMax₀ * gDir + noisePow)) :=
        Real.log_le_log (by positivity) (add_le_add_right
          (div_le_div_of_nonneg_left (mul_pos hpMax hgDir).le (add_pos (mul_pos hpMax hgDir) hσ)
            (add_le_add_left (mul_le_mul_of_nonneg_left hg_le hpMax.le) noisePow)) 1)
      linarith [mul_le_mul_of_nonneg_left hlog_le (mul_pos (mul_pos two_pos hα) hW).le]
  · obtain ⟨hNE, huniq, _, hlt⟩ :=
      unique_nashEquilibrium_and_suboptimal_of_small_beta_overlapping
        hg00 hg11 hg01 hg10 hgDir hg_le hα hβ_pos hW hσ hpMax hsmall hsnr
    exact ⟨hNE, huniq, a, hquant.symm ▸ hlt⟩

/-- In the 4-BS, 12-UE benchmark network (`expServingBS`), each base station stores
`3 * P_q * I_q = Fintype.card (Fin 12) * P_q * I_q / Fintype.card (Fin 4)` Q-table entries. -/
theorem bsStorageEntries_expServingBS (P_q I_q : ℕ) (i : Fin 4) :
    bsStorageEntries expServingBS P_q I_q i = 3 * P_q * I_q ∧
      bsStorageEntries expServingBS P_q I_q i =
        Fintype.card (Fin 12) * P_q * I_q / Fintype.card (Fin 4) := by
  have hdiv := bsStorageEntries_eq_div card_associatedUEs_expServingBS P_q I_q i
  have hmul : 12 * P_q * I_q = 4 * (3 * P_q * I_q) := by ring
  refine ⟨hdiv.trans ?_, hdiv⟩
  rw [Fintype.card_fin, Fintype.card_fin, hmul]; exact Nat.mul_div_cancel_left _ (by omega)

end Papers.arxiv_2110_08704
