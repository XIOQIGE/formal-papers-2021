module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hossein Bahonar, Mohammad Javad
   Omidi, "Centralized QoS-Aware Resource Allocation for D2D Communications with Multiple D2D
   Pairs in One Resource Block", arXiv:2112.10494 (v1), https://arxiv.org/abs/2112.10494, DOI:
   https://doi.org/10.1109/ICEE.2018.8472554. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic

/-!
# System Model and Problem Formulation for Multi-D2D Resource Allocation (`arXiv:2112.10494v1`)

This module formalizes the uplink D2D-underlaying cellular network model, SINR expressions,
network sum-rate objective, and joint power and resource-block (RB) reuse optimization constraints
from Sections II and III of Mohammad Hossein Bahonar and Mohammad Javad Omidi, *Centralized
QoS-Aware Resource Allocation for D2D Communications with Multiple D2D Pairs in One Resource Block*
(`arXiv:2112.10494v1`).

## Main declarations

* `D2DCellularNetwork`: network geometry, channel gains, noise powers, power budgets, minimum SINR
  thresholds, and total bandwidth for `n` CUEs and `m` D2D pairs.
* `cueBsDist`, `cueD2dRxDist`, `d2dTxRxDist`: Euclidean planar distances between network nodes,
  with nonnegativity lemmas `cueBsDist_nonneg`, `cueD2dRxDist_nonneg`, and `d2dTxRxDist_nonneg`.
* `totalNoise` and `rbBandwidth`: total receiver noise power and per-RB bandwidth.
* `IsWellPosed`: positivity and nonnegativity assumptions on channel gains, noise powers, power
  budgets, SINR targets, and bandwidth, with `totalNoise_pos`.
* `PowerAllocation`, `ReuseMatrix`, `reuseCount`, and `IsValidReuse`: transmit power vectors,
  binary RB reuse indicators, per-pair reuse counts, and structural lemmas
  `IsValidReuse.reuseCount_eq_zero_or_one`, `IsValidReuse.exists_unique_cue_of_reuseCount_eq_one`,
  and `IsValidReuse.eq_zero_of_reuseCount_eq_zero`.
* `cueInterference`, `cueSinr`, `d2dInterference`, `d2dSinr`, and `totalSumRate`: uplink CUE and
  D2D interference, SINR, and base-2 sum-rate.
* `IsFeasibleAllocation` and `IsCleanFeasibleAllocation`: raw and zero-power-for-denied-pairs
  feasibility predicates, `isCleanFeasibleAllocation_iff_isFeasibleAllocation_and_pD_le`,
  positivity and vanishing theorems (`pC_pos_of_feasible`, `pD_pos_of_feasible_of_admitted`,
  `pD_eq_zero_of_cleanFeasible_of_denied`, `d2dSinr_eq_zero_of_denied`), per-RB sum-rate
  decomposition `totalSumRate_eq_sum_rb`, single-RB interference/SINR reductions
  (`cueInterference_eq_single_rb`, `d2dInterference_eq_single_rb`, `cueSinr_eq_single_rb`,
  `d2dSinr_eq_single_rb`), and the raw-formulation counterexample
  `deniedPair_positive_power_feasible_in_raw_formulation`.

## Source correspondence

All references are to `bare_conf.tex` (`arXiv:2112.10494v1`),
stopping at line 225 before `\end{document}` and ignoring all `%`-commented blocks:
* Section II (`\label{SecSymModel}`, lines 96–132): `D2DCellularNetwork`, `cueBsDist`,
  `cueD2dRxDist`, `d2dTxRxDist`, `totalNoise`, `rbBandwidth`, `IsWellPosed`, and `ReuseMatrix`.
* Section II, `\eqref{EqGammaC}` (lines 133–139): `cueInterference` and `cueSinr`.
* Section II, `\eqref{EqGammaD}` (lines 140–148): `d2dInterference` and `d2dSinr`.
* Section III, `\eqref{EqRTotal}` (lines 155–163): `totalSumRate`.
* Section III, `\eqref{EqOpt11}`–`\eqref{EqOpt16}` (lines 164–192): `PowerAllocation`,
  `reuseCount`, `IsValidReuse`, `IsFeasibleAllocation`, and `IsCleanFeasibleAllocation`.
* Section III-B (`\label{SubSec2}`, lines 212–225): per-RB sum-rate decomposition
  `totalSumRate_eq_sum_rb` and single-RB reductions `cueSinr_eq_single_rb`, `d2dSinr_eq_single_rb`.

## Formalization Notes

Two statement discrepancies in `bare_conf.tex` (`arXiv:2112.10494v1`)
within lines 96–225 are addressed:
1. **Denied D2D pair transmit power and SINR (lines 189 and 215–216)**: Constraint `\eqref{EqOpt13}`
   specifies $\gamma_{D_j} \geq K_j \gamma_{D_j,\min}$. For a denied D2D pair ($K_j = 0$), this
   reduces to $\gamma_{D_j} \geq 0$, which permits $P_{D_j} > 0$ (and hence $\gamma_{D_j} > 0$,
   strictly increasing $R_{\mathrm{Total}}$ without interfering with any active RB), contradicting
   the prose claim at line 189 that $\gamma_{D_j} = 0$ and invalidating the per-RB sum-rate
   rewrite at lines 215–216. This is witnessed on a well-posed network in
   `deniedPair_positive_power_feasible_in_raw_formulation` and repaired by requiring
   $P_{D_j} = 0$ whenever $K_j = 0$ (`IsCleanFeasibleAllocation`), under which
   `d2dSinr_eq_zero_of_denied` and `totalSumRate_eq_sum_rb` hold.
2. **Summation index typography (lines 182 and 216)**: Line 182 writes $P_{D_N}$ instead of
   $P_{D_M}$ for the $M$-element D2D power vector, and line 216 writes
   $\sum_{i \in \mathbf{d}} \rho_{i,j} \log_2(1 + \gamma_{D_i})$ (shadowing the outer index $i$ and
   leaving $j$ free) instead of $\sum_{j \in \mathbf{d}} \rho_{i,j} \log_2(1 + \gamma_{D_j})$.
-/

namespace Papers.arxiv_2112_10494

@[expose] public section

open Finset

/-! ### 1. Network Model, Distances, and Well-Posedness -/

/-- Parameters and planar node geometry of an uplink D2D-underlaying cellular network with `n`
cellular user equipments (CUEs) and `m` D2D pairs. -/
@[ext]
structure D2DCellularNetwork (n m : ℕ) where
  /-- Planar position of the base station. -/
  bsPos : EuclideanSpace ℝ (Fin 2)
  /-- Planar positions of the `n` cellular user equipments (CUEs). -/
  cuePos : Fin n → EuclideanSpace ℝ (Fin 2)
  /-- Planar positions of the `m` D2D transmitters. -/
  d2dTxPos : Fin m → EuclideanSpace ℝ (Fin 2)
  /-- Planar positions of the `m` D2D receivers. -/
  d2dRxPos : Fin m → EuclideanSpace ℝ (Fin 2)
  /-- Direct uplink channel gain between CUE `i` and the base station. -/
  gCB : Fin n → ℝ
  /-- Direct channel gain between the transmitter and receiver of D2D pair `i`. -/
  gD : Fin m → ℝ
  /-- Interference channel gain from the transmitter of D2D pair `i` to the base station. -/
  hDB : Fin m → ℝ
  /-- Interference channel gain from CUE `i` to the receiver of D2D pair `j`. -/
  hCD : Fin n → Fin m → ℝ
  /-- Interference channel gain from the transmitter of D2D pair `i` to the receiver of pair `j`. -/
  hDD : Fin m → Fin m → ℝ
  /-- Additive white Gaussian noise (AWGN) power on each channel. -/
  awgnNoise : ℝ
  /-- Signal processing noise power at each receiver. -/
  procNoise : ℝ
  /-- Maximum transmit power budget of each CUE. -/
  pCMax : ℝ
  /-- Maximum transmit power budget of each D2D transmitter. -/
  pDMax : ℝ
  /-- Minimum required SINR threshold of CUE `i`. -/
  gammaCMin : Fin n → ℝ
  /-- Minimum required SINR threshold of D2D pair `j`. -/
  gammaDMin : Fin m → ℝ
  /-- Total system bandwidth. -/
  bandwidth : ℝ

variable {n m : ℕ}

/-- Euclidean distance between CUE `i` and the base station. -/
noncomputable def cueBsDist (net : D2DCellularNetwork n m) (i : Fin n) : ℝ :=
  dist (net.cuePos i) net.bsPos

/-- Definitional unfolding of `Papers.arxiv_2112_10494.cueBsDist`. -/
theorem cueBsDist_def (net : D2DCellularNetwork n m) :
    cueBsDist net = fun i ↦ dist (net.cuePos i) net.bsPos := rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.cueBsDist`. -/
@[simp, grind =]
theorem cueBsDist_apply (net : D2DCellularNetwork n m) (i : Fin n) :
    cueBsDist net i = dist (net.cuePos i) net.bsPos := rfl

/-- Nonnegativity of the Euclidean distance between CUE `i` and the base station. -/
theorem cueBsDist_nonneg (net : D2DCellularNetwork n m) (i : Fin n) :
    0 ≤ cueBsDist net i :=
  dist_nonneg

/-- Euclidean distance between CUE `i` and the receiver of D2D pair `j`. -/
noncomputable def cueD2dRxDist (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) : ℝ :=
  dist (net.cuePos i) (net.d2dRxPos j)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.cueD2dRxDist`. -/
theorem cueD2dRxDist_def (net : D2DCellularNetwork n m) :
    cueD2dRxDist net = fun i j ↦ dist (net.cuePos i) (net.d2dRxPos j) := rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.cueD2dRxDist`. -/
@[simp, grind =]
theorem cueD2dRxDist_apply (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) :
    cueD2dRxDist net i j = dist (net.cuePos i) (net.d2dRxPos j) := rfl

/-- Nonnegativity of the Euclidean distance between CUE `i` and D2D receiver `j`. -/
theorem cueD2dRxDist_nonneg (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) :
    0 ≤ cueD2dRxDist net i j :=
  dist_nonneg

/-- Euclidean distance between the transmitter of D2D pair `k` and the receiver of D2D pair `j`. -/
noncomputable def d2dTxRxDist (net : D2DCellularNetwork n m) (k j : Fin m) : ℝ :=
  dist (net.d2dTxPos k) (net.d2dRxPos j)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.d2dTxRxDist`. -/
theorem d2dTxRxDist_def (net : D2DCellularNetwork n m) :
    d2dTxRxDist net = fun k j ↦ dist (net.d2dTxPos k) (net.d2dRxPos j) := rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.d2dTxRxDist`. -/
@[simp, grind =]
theorem d2dTxRxDist_apply (net : D2DCellularNetwork n m) (k j : Fin m) :
    d2dTxRxDist net k j = dist (net.d2dTxPos k) (net.d2dRxPos j) := rfl

/-- Nonnegativity of the Euclidean distance between D2D transmitter `k` and D2D receiver `j`. -/
theorem d2dTxRxDist_nonneg (net : D2DCellularNetwork n m) (k j : Fin m) :
    0 ≤ d2dTxRxDist net k j :=
  dist_nonneg

/-- Total receiver noise power, equal to the sum of AWGN power and processing noise power. -/
noncomputable def totalNoise (net : D2DCellularNetwork n m) : ℝ :=
  net.awgnNoise + net.procNoise

/-- Definitional unfolding of `Papers.arxiv_2112_10494.totalNoise`. -/
theorem totalNoise_def (net : D2DCellularNetwork n m) :
    totalNoise net = net.awgnNoise + net.procNoise := rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.totalNoise`. -/
@[simp, grind =]
theorem totalNoise_apply (net : D2DCellularNetwork n m) :
    totalNoise net = net.awgnNoise + net.procNoise := rfl

/-- Bandwidth of each orthogonal resource block, equal to total bandwidth divided by `n`. -/
noncomputable def rbBandwidth (net : D2DCellularNetwork n m) : ℝ :=
  net.bandwidth / (n : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.rbBandwidth`. -/
theorem rbBandwidth_def (net : D2DCellularNetwork n m) :
    rbBandwidth net = net.bandwidth / (n : ℝ) := rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.rbBandwidth`. -/
@[simp, grind =]
theorem rbBandwidth_apply (net : D2DCellularNetwork n m) :
    rbBandwidth net = net.bandwidth / (n : ℝ) := rfl

/-- Standing positivity and nonnegativity invariants for a well-posed D2D cellular network. -/
class IsWellPosed (net : D2DCellularNetwork n m) : Prop where
  /-- AWGN power is strictly positive. -/
  awgnNoise_pos : 0 < net.awgnNoise
  /-- Receiver signal processing noise power is nonnegative. -/
  procNoise_nonneg : 0 ≤ net.procNoise
  /-- Direct CUE-to-BS channel gains are strictly positive. -/
  gCB_pos : ∀ i, 0 < net.gCB i
  /-- Direct D2D channel gains are strictly positive. -/
  gD_pos : ∀ j, 0 < net.gD j
  /-- D2D-to-BS interference channel gains are nonnegative. -/
  hDB_nonneg : ∀ j, 0 ≤ net.hDB j
  /-- CUE-to-D2D interference channel gains are nonnegative. -/
  hCD_nonneg : ∀ i j, 0 ≤ net.hCD i j
  /-- D2D-to-D2D interference channel gains are nonnegative. -/
  hDD_nonneg : ∀ k j, 0 ≤ net.hDD k j
  /-- Maximum CUE transmit power budget is strictly positive. -/
  pCMax_pos : 0 < net.pCMax
  /-- Maximum D2D transmit power budget is strictly positive. -/
  pDMax_pos : 0 < net.pDMax
  /-- Minimum SINR targets of CUEs are strictly positive. -/
  gammaCMin_pos : ∀ i, 0 < net.gammaCMin i
  /-- Minimum SINR targets of D2D pairs are strictly positive. -/
  gammaDMin_pos : ∀ j, 0 < net.gammaDMin j
  /-- Total system bandwidth is strictly positive. -/
  bandwidth_pos : 0 < net.bandwidth

/-- Total receiver noise power is strictly positive in any well-posed network. -/
theorem totalNoise_pos (net : D2DCellularNetwork n m) [IsWellPosed net] :
    0 < totalNoise net := by
  rw [totalNoise_apply]
  exact add_pos_of_pos_of_nonneg IsWellPosed.awgnNoise_pos IsWellPosed.procNoise_nonneg

/-- Total receiver noise power is nonnegative in any well-posed network. -/
theorem totalNoise_nonneg (net : D2DCellularNetwork n m) [IsWellPosed net] :
    0 ≤ totalNoise net :=
  (totalNoise_pos net).le

/-- Resource-block bandwidth is nonnegative in any well-posed network. -/
theorem rbBandwidth_nonneg (net : D2DCellularNetwork n m) [IsWellPosed net] :
    0 ≤ rbBandwidth net := by
  rw [rbBandwidth_apply]
  exact div_nonneg IsWellPosed.bandwidth_pos.le (Nat.cast_nonneg n)

/-- Resource-block bandwidth is strictly positive when `0 < n` in any well-posed network. -/
theorem rbBandwidth_pos (net : D2DCellularNetwork n m) [IsWellPosed net] (hn : 0 < n) :
    0 < rbBandwidth net := by
  rw [rbBandwidth_apply]
  exact div_pos IsWellPosed.bandwidth_pos (Nat.cast_pos.mpr hn)

/-! ### 2. Power Allocations and Resource Reuse Matrices -/

/-- Transmit power allocation vectors for the `n` CUEs and `m` D2D pairs. -/
@[ext]
structure PowerAllocation (n m : ℕ) where
  /-- Transmit power of each CUE. -/
  pC : Fin n → ℝ
  /-- Transmit power of each D2D transmitter. -/
  pD : Fin m → ℝ

/-- Resource reuse indicator matrix `ρ`, where `ρ i j = 1` indicates that D2D pair `j` reuses the
uplink resource block of CUE `i`, and `ρ i j = 0` otherwise. -/
abbrev ReuseMatrix (n m : ℕ) := Matrix (Fin n) (Fin m) ℕ

/-- Definitional unfolding of `Papers.arxiv_2112_10494.ReuseMatrix`. -/
theorem reuseMatrix_def (n m : ℕ) :
    ReuseMatrix n m = Matrix (Fin n) (Fin m) ℕ := rfl

/-- Total number of resource blocks reused by D2D pair `j` (the indicator variable `K_j`). -/
def reuseCount (ρ : ReuseMatrix n m) (j : Fin m) : ℕ :=
  ∑ i, ρ i j

/-- Definitional unfolding of `Papers.arxiv_2112_10494.reuseCount`. -/
theorem reuseCount_def (ρ : ReuseMatrix n m) :
    reuseCount ρ = fun j ↦ ∑ i, ρ i j := rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.reuseCount`. -/
@[simp, grind =]
theorem reuseCount_apply (ρ : ReuseMatrix n m) (j : Fin m) :
    reuseCount ρ j = ∑ i, ρ i j := rfl

/-- Validity condition for a resource reuse matrix: every entry lies in `{0, 1}` and each D2D
pair reuses at most one CUE's resource block. -/
def IsValidReuse (ρ : ReuseMatrix n m) : Prop :=
  (∀ i j, ρ i j = 0 ∨ ρ i j = 1) ∧ ∀ j, reuseCount ρ j ≤ 1

/-- Definitional unfolding of `Papers.arxiv_2112_10494.IsValidReuse`. -/
theorem isValidReuse_def (ρ : ReuseMatrix n m) :
    IsValidReuse ρ = ((∀ i j, ρ i j = 0 ∨ ρ i j = 1) ∧ ∀ j, reuseCount ρ j ≤ 1) := rfl

/-- Characterization of `Papers.arxiv_2112_10494.IsValidReuse`. -/
@[simp, grind =]
theorem isValidReuse_iff (ρ : ReuseMatrix n m) :
    IsValidReuse ρ ↔ (∀ i j, ρ i j = 0 ∨ ρ i j = 1) ∧ ∀ j, reuseCount ρ j ≤ 1 := Iff.rfl

/-- In a valid reuse matrix, each D2D pair's reuse count `K_j` is either `0` (denied) or `1`
(admitted). -/
theorem IsValidReuse.reuseCount_eq_zero_or_one {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ)
    (j : Fin m) : reuseCount ρ j = 0 ∨ reuseCount ρ j = 1 := by
  have hle : reuseCount ρ j ≤ 1 := hρ.2 j
  omega

/-- If D2D pair `j` is denied (`reuseCount ρ j = 0`) in a valid reuse matrix, then `ρ i j = 0` for
every CUE `i`. -/
theorem IsValidReuse.eq_zero_of_reuseCount_eq_zero {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ)
    {j : Fin m} (hj : reuseCount ρ j = 0) (i : Fin n) : ρ i j = 0 := by
  rcases hρ.1 i j with h0 | h1
  · exact h0
  · exfalso
    have hle : ρ i j ≤ reuseCount ρ j := by
      rw [reuseCount_apply]
      exact Finset.single_le_sum (fun x _ ↦ Nat.zero_le (ρ x j)) (Finset.mem_univ i)
    omega

/-- In a valid reuse matrix, if `ρ i j = 1`, then `ρ i' j = 0` for all `i' ≠ i`. -/
theorem IsValidReuse.eq_zero_of_ne_of_eq_one {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ)
    {i i' : Fin n} {j : Fin m} (hi : ρ i j = 1) (hne : i' ≠ i) : ρ i' j = 0 := by
  have hle : ρ i j + ρ i' j ≤ reuseCount ρ j := by
    rw [reuseCount_apply, ← Finset.add_sum_erase Finset.univ (fun k ↦ ρ k j) (Finset.mem_univ i)]
    exact Nat.add_le_add_left
      (Finset.single_le_sum (fun x _ ↦ Nat.zero_le (ρ x j))
        (Finset.mem_erase.mpr ⟨hne, mem_univ i'⟩))
      (ρ i j)
  have hbound : reuseCount ρ j ≤ 1 := hρ.2 j
  omega

/-- If D2D pair `j` is admitted (`reuseCount ρ j = 1`) in a valid reuse matrix, there exists a
unique CUE `i` such that `ρ i j = 1` and `ρ i' j = 0` for all `i' ≠ i`. -/
theorem IsValidReuse.exists_unique_cue_of_reuseCount_eq_one {ρ : ReuseMatrix n m}
    (hρ : IsValidReuse ρ) {j : Fin m} (hj : reuseCount ρ j = 1) :
    ∃! i : Fin n, ρ i j = 1 ∧ ∀ i', i' ≠ i → ρ i' j = 0 := by
  have hex : ∃ i : Fin n, ρ i j = 1 := by
    by_contra hno
    push Not at hno
    have hzero : ∀ i : Fin n, ρ i j = 0 := fun i ↦ by
      rcases hρ.1 i j with h0 | h1
      · exact h0
      · exact False.elim (hno i h1)
    have hsum : reuseCount ρ j = 0 := by
      rw [reuseCount_apply]
      exact Finset.sum_eq_zero fun i _ ↦ hzero i
    omega
  rcases hex with ⟨i, hi⟩
  refine ⟨i, ⟨hi, fun i' hne ↦ hρ.eq_zero_of_ne_of_eq_one hi hne⟩, ?_⟩
  rintro i' ⟨hi', _⟩
  by_contra hne
  have hzero : ρ i' j = 0 := hρ.eq_zero_of_ne_of_eq_one hi hne
  omega

/-! ### 3. SINR, Network Sum-Rate, and Optimization Constraints -/

/-- Total co-channel interference experienced at the base station on CUE `i`'s resource block from
all D2D transmitters sharing that resource block. -/
noncomputable def cueInterference (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) (i : Fin n) : ℝ :=
  ∑ j, (ρ i j : ℝ) * p.pD j * net.hDB j

/-- Definitional unfolding of `Papers.arxiv_2112_10494.cueInterference`. -/
theorem cueInterference_def (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) :
    cueInterference net p ρ = fun i ↦ ∑ j, (ρ i j : ℝ) * p.pD j * net.hDB j := rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.cueInterference`. -/
@[simp, grind =]
theorem cueInterference_apply (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) (i : Fin n) :
    cueInterference net p ρ i = ∑ j, (ρ i j : ℝ) * p.pD j * net.hDB j := rfl

/-- Signal-to-interference-plus-noise ratio (SINR) on the uplink between CUE `i` and the base
station. -/
noncomputable def cueSinr (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) (i : Fin n) : ℝ :=
  (p.pC i * net.gCB i) / (cueInterference net p ρ i + totalNoise net)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.cueSinr`. -/
theorem cueSinr_def (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) :
    cueSinr net p ρ =
      fun i ↦ (p.pC i * net.gCB i) / (cueInterference net p ρ i + totalNoise net) :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.cueSinr`. -/
@[simp, grind =]
theorem cueSinr_apply (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) (i : Fin n) :
    cueSinr net p ρ i = (p.pC i * net.gCB i) / (cueInterference net p ρ i + totalNoise net) :=
  rfl

/-- Total co-channel interference experienced at the receiver of D2D pair `i` from the CUE and
other D2D transmitters sharing its resource block. -/
noncomputable def d2dInterference (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) (i : Fin m) : ℝ :=
  ∑ j, (ρ j i : ℝ) * (p.pC j * net.hCD j i +
    ∑ k ∈ Finset.univ.erase i, (ρ j k : ℝ) * p.pD k * net.hDD k i)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.d2dInterference`. -/
theorem d2dInterference_def (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) :
    d2dInterference net p ρ = fun i ↦ ∑ j, (ρ j i : ℝ) * (p.pC j * net.hCD j i +
      ∑ k ∈ Finset.univ.erase i, (ρ j k : ℝ) * p.pD k * net.hDD k i) := rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.d2dInterference`. -/
@[simp, grind =]
theorem d2dInterference_apply (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) (i : Fin m) :
    d2dInterference net p ρ i = ∑ j, (ρ j i : ℝ) * (p.pC j * net.hCD j i +
      ∑ k ∈ Finset.univ.erase i, (ρ j k : ℝ) * p.pD k * net.hDD k i) := rfl

/-- Signal-to-interference-plus-noise ratio (SINR) on the direct link of D2D pair `i`. -/
noncomputable def d2dSinr (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) (i : Fin m) : ℝ :=
  (p.pD i * net.gD i) / (d2dInterference net p ρ i + totalNoise net)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.d2dSinr`. -/
theorem d2dSinr_def (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) :
    d2dSinr net p ρ =
      fun i ↦ (p.pD i * net.gD i) / (d2dInterference net p ρ i + totalNoise net) :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.d2dSinr`. -/
@[simp, grind =]
theorem d2dSinr_apply (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) (i : Fin m) :
    d2dSinr net p ρ i = (p.pD i * net.gD i) / (d2dInterference net p ρ i + totalNoise net) :=
  rfl

/-- Total normalized base-2 sum-rate of all CUEs and D2D pairs in the cell. -/
noncomputable def totalSumRate (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) : ℝ :=
  (∑ i, Real.logb 2 (1 + cueSinr net p ρ i)) + ∑ j, Real.logb 2 (1 + d2dSinr net p ρ j)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.totalSumRate`. -/
theorem totalSumRate_def (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) :
    totalSumRate net p ρ =
      (∑ i, Real.logb 2 (1 + cueSinr net p ρ i)) + ∑ j, Real.logb 2 (1 + d2dSinr net p ρ j) :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.totalSumRate`. -/
@[simp, grind =]
theorem totalSumRate_apply (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) :
    totalSumRate net p ρ =
      (∑ i, Real.logb 2 (1 + cueSinr net p ρ i)) + ∑ j, Real.logb 2 (1 + d2dSinr net p ρ j) :=
  rfl

/-- Raw feasibility predicate for joint power and spectrum resource allocation, matching the
minimum SINR constraints, binary single-RB reuse constraints, and transmit power box bounds. -/
def IsFeasibleAllocation (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) : Prop :=
  (∀ i, net.gammaCMin i ≤ cueSinr net p ρ i) ∧
  (∀ j, (reuseCount ρ j : ℝ) * net.gammaDMin j ≤ d2dSinr net p ρ j) ∧
  IsValidReuse ρ ∧
  (∀ i, 0 ≤ p.pC i ∧ p.pC i ≤ net.pCMax) ∧
  (∀ j, 0 ≤ p.pD j ∧ p.pD j ≤ net.pDMax)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.IsFeasibleAllocation`. -/
theorem isFeasibleAllocation_def (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) :
    IsFeasibleAllocation net p ρ =
      ((∀ i, net.gammaCMin i ≤ cueSinr net p ρ i) ∧
       (∀ j, (reuseCount ρ j : ℝ) * net.gammaDMin j ≤ d2dSinr net p ρ j) ∧
       IsValidReuse ρ ∧
       (∀ i, 0 ≤ p.pC i ∧ p.pC i ≤ net.pCMax) ∧
       (∀ j, 0 ≤ p.pD j ∧ p.pD j ≤ net.pDMax)) := rfl

/-- Characterization of `Papers.arxiv_2112_10494.IsFeasibleAllocation`. -/
@[simp, grind =]
theorem isFeasibleAllocation_iff (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) :
    IsFeasibleAllocation net p ρ ↔
      (∀ i, net.gammaCMin i ≤ cueSinr net p ρ i) ∧
      (∀ j, (reuseCount ρ j : ℝ) * net.gammaDMin j ≤ d2dSinr net p ρ j) ∧
      IsValidReuse ρ ∧
      (∀ i, 0 ≤ p.pC i ∧ p.pC i ≤ net.pCMax) ∧
      (∀ j, 0 ≤ p.pD j ∧ p.pD j ≤ net.pDMax) := Iff.rfl

/-- Clean feasibility predicate requiring additionally that denied D2D pairs (`reuseCount ρ j = 0`)
transmit with zero power (`p.pD j = 0`). -/
def IsCleanFeasibleAllocation (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) : Prop :=
  IsFeasibleAllocation net p ρ ∧ ∀ j, reuseCount ρ j = 0 → p.pD j = 0

/-- Definitional unfolding of `Papers.arxiv_2112_10494.IsCleanFeasibleAllocation`. -/
theorem isCleanFeasibleAllocation_def (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) :
    IsCleanFeasibleAllocation net p ρ =
      (IsFeasibleAllocation net p ρ ∧ ∀ j, reuseCount ρ j = 0 → p.pD j = 0) := rfl

/-- Characterization of `Papers.arxiv_2112_10494.IsCleanFeasibleAllocation`. -/
@[simp, grind =]
theorem isCleanFeasibleAllocation_iff (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    (ρ : ReuseMatrix n m) :
    IsCleanFeasibleAllocation net p ρ ↔
      IsFeasibleAllocation net p ρ ∧ ∀ j, reuseCount ρ j = 0 → p.pD j = 0 := Iff.rfl

/-- Every clean feasible allocation is a feasible allocation. -/
theorem isCleanFeasibleAllocation_implies_isFeasibleAllocation
    {net : D2DCellularNetwork n m} {p : PowerAllocation n m} {ρ : ReuseMatrix n m}
    (hclean : IsCleanFeasibleAllocation net p ρ) : IsFeasibleAllocation net p ρ :=
  hclean.1

/-- Clean feasibility is equivalent to raw feasibility together with the coupled power bound
`p.pD j ≤ (reuseCount ρ j : ℝ) * net.pDMax` for all D2D pairs `j`. -/
theorem isCleanFeasibleAllocation_iff_isFeasibleAllocation_and_pD_le
    {net : D2DCellularNetwork n m} {p : PowerAllocation n m} {ρ : ReuseMatrix n m} :
    IsCleanFeasibleAllocation net p ρ ↔
      IsFeasibleAllocation net p ρ ∧ ∀ j, p.pD j ≤ (reuseCount ρ j : ℝ) * net.pDMax := by
  rw [isCleanFeasibleAllocation_iff]
  refine and_congr_right fun hfeas ↦ ⟨fun hzero j ↦ ?_, fun hle j hj ↦ ?_⟩
  · rcases hfeas.2.2.1.reuseCount_eq_zero_or_one j with h0 | h1
    · rw [h0, Nat.cast_zero, zero_mul, hzero j h0]
    · rw [h1, Nat.cast_one, one_mul]
      exact (hfeas.2.2.2.2 j).2
  · have hup : p.pD j ≤ 0 := by
      have h := hle j
      rwa [hj, Nat.cast_zero, zero_mul] at h
    exact le_antisymm hup (hfeas.2.2.2.2 j).1

/-! ### 4. Interference Nonnegativity, SINR Positivity, and Denied-Pair Properties -/

/-- CUE interference is nonnegative whenever D2D transmit powers are nonnegative in a well-posed
network. -/
theorem cueInterference_nonneg (net : D2DCellularNetwork n m) [IsWellPosed net]
    (p : PowerAllocation n m) (hpD : ∀ j, 0 ≤ p.pD j) (ρ : ReuseMatrix n m) (i : Fin n) :
    0 ≤ cueInterference net p ρ i := by
  rw [cueInterference_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hpD j)) (IsWellPosed.hDB_nonneg j)

/-- D2D interference is nonnegative whenever CUE and D2D transmit powers are nonnegative in a
well-posed network. -/
theorem d2dInterference_nonneg (net : D2DCellularNetwork n m) [IsWellPosed net]
    (p : PowerAllocation n m) (hpC : ∀ j, 0 ≤ p.pC j) (hpD : ∀ k, 0 ≤ p.pD k)
    (ρ : ReuseMatrix n m) (i : Fin m) :
    0 ≤ d2dInterference net p ρ i := by
  rw [d2dInterference_apply]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
  refine add_nonneg (mul_nonneg (hpC j) (IsWellPosed.hCD_nonneg j i)) ?_
  refine Finset.sum_nonneg fun k _ ↦ ?_
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hpD k)) (IsWellPosed.hDD_nonneg k i)

/-- The denominator of `cueSinr` is strictly positive whenever D2D transmit powers are nonnegative
in a well-posed network. -/
theorem cueSinr_denom_pos (net : D2DCellularNetwork n m) [IsWellPosed net]
    (p : PowerAllocation n m) (hpD : ∀ j, 0 ≤ p.pD j) (ρ : ReuseMatrix n m) (i : Fin n) :
    0 < cueInterference net p ρ i + totalNoise net :=
  add_pos_of_nonneg_of_pos (cueInterference_nonneg net p hpD ρ i) (totalNoise_pos net)

/-- The denominator of `d2dSinr` is strictly positive whenever CUE and D2D transmit powers are
nonnegative in a well-posed network. -/
theorem d2dSinr_denom_pos (net : D2DCellularNetwork n m) [IsWellPosed net]
    (p : PowerAllocation n m) (hpC : ∀ j, 0 ≤ p.pC j) (hpD : ∀ k, 0 ≤ p.pD k)
    (ρ : ReuseMatrix n m) (i : Fin m) :
    0 < d2dInterference net p ρ i + totalNoise net :=
  add_pos_of_nonneg_of_pos (d2dInterference_nonneg net p hpC hpD ρ i) (totalNoise_pos net)

/-- CUE SINR is nonnegative whenever CUE and D2D transmit powers are nonnegative in a well-posed
network. -/
theorem cueSinr_nonneg (net : D2DCellularNetwork n m) [IsWellPosed net]
    (p : PowerAllocation n m) (hpC : ∀ i, 0 ≤ p.pC i) (hpD : ∀ j, 0 ≤ p.pD j)
    (ρ : ReuseMatrix n m) (i : Fin n) :
    0 ≤ cueSinr net p ρ i := by
  rw [cueSinr_apply]
  exact div_nonneg (mul_nonneg (hpC i) (IsWellPosed.gCB_pos i).le)
    (cueSinr_denom_pos net p hpD ρ i).le

/-- D2D SINR is nonnegative whenever CUE and D2D transmit powers are nonnegative in a well-posed
network. -/
theorem d2dSinr_nonneg (net : D2DCellularNetwork n m) [IsWellPosed net]
    (p : PowerAllocation n m) (hpC : ∀ j, 0 ≤ p.pC j) (hpD : ∀ k, 0 ≤ p.pD k)
    (ρ : ReuseMatrix n m) (i : Fin m) :
    0 ≤ d2dSinr net p ρ i := by
  rw [d2dSinr_apply]
  exact div_nonneg (mul_nonneg (hpD i) (IsWellPosed.gD_pos i).le)
    (d2dSinr_denom_pos net p hpC hpD ρ i).le

/-- In any feasible allocation of a well-posed network, every CUE transmits with strictly positive
power. -/
theorem pC_pos_of_feasible {net : D2DCellularNetwork n m} [IsWellPosed net]
    {p : PowerAllocation n m} {ρ : ReuseMatrix n m}
    (hfeas : IsFeasibleAllocation net p ρ) (i : Fin n) : 0 < p.pC i := by
  have hsinr : 0 < cueSinr net p ρ i :=
    lt_of_lt_of_le (IsWellPosed.gammaCMin_pos i) (hfeas.1 i)
  rw [cueSinr_apply] at hsinr
  have hdenom : 0 < cueInterference net p ρ i + totalNoise net :=
    cueSinr_denom_pos net p (fun j ↦ (hfeas.2.2.2.2 j).1) ρ i
  have hnum : 0 < p.pC i * net.gCB i := by simpa using (lt_div_iff₀ hdenom).mp hsinr
  exact pos_of_mul_pos_left hnum (IsWellPosed.gCB_pos i).le

/-- In any feasible allocation of a well-posed network, every admitted D2D pair
(`reuseCount ρ j = 1`) transmits with strictly positive power. -/
theorem pD_pos_of_feasible_of_admitted {net : D2DCellularNetwork n m} [IsWellPosed net]
    {p : PowerAllocation n m} {ρ : ReuseMatrix n m}
    (hfeas : IsFeasibleAllocation net p ρ) {j : Fin m} (hj : reuseCount ρ j = 1) :
    0 < p.pD j := by
  have hsinr : 0 < d2dSinr net p ρ j := by
    have hle := hfeas.2.1 j
    rw [hj, Nat.cast_one, one_mul] at hle
    exact lt_of_lt_of_le (IsWellPosed.gammaDMin_pos j) hle
  rw [d2dSinr_apply] at hsinr
  have hdenom : 0 < d2dInterference net p ρ j + totalNoise net :=
    d2dSinr_denom_pos net p (fun k ↦ (hfeas.2.2.2.1 k).1)
      (fun k ↦ (hfeas.2.2.2.2 k).1) ρ j
  have hnum : 0 < p.pD j * net.gD j := by simpa using (lt_div_iff₀ hdenom).mp hsinr
  exact pos_of_mul_pos_left hnum (IsWellPosed.gD_pos j).le

/-- In any clean feasible allocation, every denied D2D pair (`reuseCount ρ j = 0`) has zero
transmit power. -/
theorem pD_eq_zero_of_cleanFeasible_of_denied {net : D2DCellularNetwork n m}
    {p : PowerAllocation n m} {ρ : ReuseMatrix n m}
    (hclean : IsCleanFeasibleAllocation net p ρ) {j : Fin m} (hj : reuseCount ρ j = 0) :
    p.pD j = 0 :=
  hclean.2 j hj

/-- Helper lemma: if a D2D pair transmits with zero power, its SINR is zero. -/
private lemma d2dSinr_eq_zero_of_pD_eq_zero (net : D2DCellularNetwork n m)
    (p : PowerAllocation n m) (ρ : ReuseMatrix n m) {j : Fin m} (hp : p.pD j = 0) :
    d2dSinr net p ρ j = 0 := by
  rw [d2dSinr_apply, hp, zero_mul, zero_div]

/-- In any clean feasible allocation, every denied D2D pair (`reuseCount ρ j = 0`) achieves zero
SINR. -/
theorem d2dSinr_eq_zero_of_denied {net : D2DCellularNetwork n m}
    {p : PowerAllocation n m} {ρ : ReuseMatrix n m}
    (hclean : IsCleanFeasibleAllocation net p ρ) {j : Fin m} (hj : reuseCount ρ j = 0) :
    d2dSinr net p ρ j = 0 :=
  d2dSinr_eq_zero_of_pD_eq_zero net p ρ (pD_eq_zero_of_cleanFeasible_of_denied hclean hj)

/-! ### 5. Per-RB Sum-Rate Decomposition and Single-RB Reductions -/

/-- Under a valid reuse matrix where denied D2D pairs transmit with zero power, the total network
sum-rate decomposes as a sum over resource blocks `i` of CUE `i`'s rate plus the rates of D2D
pairs reusing CUE `i`'s resource block. -/
theorem totalSumRate_eq_sum_rb (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ)
    (hclean : ∀ j, reuseCount ρ j = 0 → p.pD j = 0) :
    totalSumRate net p ρ =
      ∑ i, (Real.logb 2 (1 + cueSinr net p ρ i) +
        ∑ j, (ρ i j : ℝ) * Real.logb 2 (1 + d2dSinr net p ρ j)) := by
  rw [totalSumRate_apply, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← reuseCount_apply]
  rcases hρ.reuseCount_eq_zero_or_one j with h0 | h1
  · have hsinr : d2dSinr net p ρ j = 0 := d2dSinr_eq_zero_of_pD_eq_zero net p ρ (hclean j h0)
    rw [h0, Nat.cast_zero, zero_mul, hsinr, add_zero, Real.logb_one]
  · rw [h1, Nat.cast_one, one_mul]

/-- Single-RB reduction for CUE interference: under a valid reuse matrix, CUE `i` experiences
interference only from the D2D pairs `k` satisfying `ρ i k = 1`. -/
theorem cueInterference_eq_single_rb (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ) (i : Fin n) :
    cueInterference net p ρ i =
      ∑ k ∈ Finset.univ.filter (fun k ↦ ρ i k = 1), p.pD k * net.hDB k := by
  rw [cueInterference_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases hρ.1 i k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Single-RB reduction for D2D interference: under a valid reuse matrix, if D2D pair `j` reuses
CUE `i`'s resource block (`ρ i j = 1`), then D2D pair `j` experiences interference only from CUE `i`
and from other D2D pairs `k ≠ j` satisfying `ρ i k = 1`. -/
theorem d2dInterference_eq_single_rb (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ) {i : Fin n} {j : Fin m} (hij : ρ i j = 1) :
    d2dInterference net p ρ j =
      p.pC i * net.hCD i j +
        ∑ k ∈ (Finset.univ.filter (fun k ↦ ρ i k = 1)).erase j, p.pD k * net.hDD k j := by
  rw [d2dInterference_apply]
  have hsingle :
      (∑ i', (ρ i' j : ℝ) * (p.pC i' * net.hCD i' j +
          ∑ k ∈ Finset.univ.erase j, (ρ i' k : ℝ) * p.pD k * net.hDD k j)) =
        p.pC i * net.hCD i j +
          ∑ k ∈ Finset.univ.erase j, (ρ i k : ℝ) * p.pD k * net.hDD k j := by
    rw [Finset.sum_eq_single i]
    · simp [hij]
    · intro i' _ hne
      rw [hρ.eq_zero_of_ne_of_eq_one hij hne, Nat.cast_zero, zero_mul]
    · intro hi_mem
      exact False.elim (hi_mem (Finset.mem_univ i))
  rw [hsingle]
  congr 1
  rw [← Finset.filter_erase, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases hρ.1 i k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Single-RB reduction for CUE SINR under a valid reuse matrix. -/
theorem cueSinr_eq_single_rb (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ) (i : Fin n) :
    cueSinr net p ρ i =
      (p.pC i * net.gCB i) /
        ((∑ k ∈ Finset.univ.filter (fun k ↦ ρ i k = 1), p.pD k * net.hDB k) + totalNoise net) := by
  rw [cueSinr_apply, cueInterference_eq_single_rb net p hρ i]

/-- Single-RB reduction for D2D SINR when D2D pair `j` reuses CUE `i`'s resource block under a
valid reuse matrix. -/
theorem d2dSinr_eq_single_rb (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ) {i : Fin n} {j : Fin m} (hij : ρ i j = 1) :
    d2dSinr net p ρ j =
      (p.pD j * net.gD j) /
        (p.pC i * net.hCD i j +
          (∑ k ∈ (Finset.univ.filter (fun k ↦ ρ i k = 1)).erase j, p.pD k * net.hDD k j) +
          totalNoise net) := by
  rw [d2dSinr_apply, d2dInterference_eq_single_rb net p hρ hij]

/-! ### 6. Intended-Domain Non-Vacuity and Raw-Formulation Counterexample -/

/-- Concrete well-posed cellular network with `2` CUEs and `3` D2D pairs in distinct planar
positions. -/
private noncomputable def sampleNetwork : D2DCellularNetwork 2 3 where
  bsPos := !₂[0, 0]
  cuePos := ![!₂[100, 0], !₂[0, 150]]
  d2dTxPos := ![!₂[200, 0], !₂[0, 200], !₂[-200, 0]]
  d2dRxPos := ![!₂[210, 0], !₂[0, 210], !₂[-210, 0]]
  gCB := fun _ ↦ 1
  gD := fun _ ↦ 2
  hDB := fun _ ↦ 1 / 4
  hCD := fun _ _ ↦ 1 / 4
  hDD := fun _ _ ↦ 1 / 4
  awgnNoise := 1
  procNoise := 1
  pCMax := 4
  pDMax := 2
  gammaCMin := fun _ ↦ 1
  gammaDMin := fun _ ↦ 1
  bandwidth := 10

private instance : IsWellPosed sampleNetwork where
  awgnNoise_pos := by norm_num [sampleNetwork]
  procNoise_nonneg := by norm_num [sampleNetwork]
  gCB_pos := fun _ ↦ by norm_num [sampleNetwork]
  gD_pos := fun _ ↦ by norm_num [sampleNetwork]
  hDB_nonneg := fun _ ↦ by norm_num [sampleNetwork]
  hCD_nonneg := fun _ _ ↦ by norm_num [sampleNetwork]
  hDD_nonneg := fun _ _ ↦ by norm_num [sampleNetwork]
  pCMax_pos := by norm_num [sampleNetwork]
  pDMax_pos := by norm_num [sampleNetwork]
  gammaCMin_pos := fun _ ↦ by norm_num [sampleNetwork]
  gammaDMin_pos := fun _ ↦ by norm_num [sampleNetwork]
  bandwidth_pos := by norm_num [sampleNetwork]

/-- Joint non-vacuity witness on a multi-CUE, multi-D2D-per-RB network: `IsCleanFeasibleAllocation`
(and hence `IsFeasibleAllocation` and `IsValidReuse`) is inhabited when two D2D pairs share one
CUE's resource block and a third D2D pair is denied. -/
theorem cleanFeasibleAllocation_nonempty_multiD2D :
    ∃ (net : D2DCellularNetwork 2 3) (p : PowerAllocation 2 3) (ρ : ReuseMatrix 2 3),
      IsWellPosed net ∧
      IsCleanFeasibleAllocation net p ρ ∧
      reuseCount ρ 0 = 1 ∧
      reuseCount ρ 1 = 1 ∧
      reuseCount ρ 2 = 0 := by
  let p : PowerAllocation 2 3 := ⟨fun _ ↦ 4, ![2, 2, 0]⟩
  let ρ : ReuseMatrix 2 3 := Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 < 2 then 1 else 0
  refine ⟨sampleNetwork, p, ρ, inferInstance, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_, ⟨fun i j ↦ ?_, fun j ↦ ?_⟩, fun i ↦ ?_, fun j ↦ ?_⟩,
      fun j hj ↦ ?_⟩
    · fin_cases i <;>
        simp [sampleNetwork, p, ρ, Fin.sum_univ_three] <;>
        norm_num
    · fin_cases j <;>
        simp [sampleNetwork, p, ρ, Fin.sum_univ_three] <;>
        norm_num
    · fin_cases i <;> fin_cases j <;> simp [ρ]
    · fin_cases j <;> simp [ρ]
    · simp [sampleNetwork, p]
    · fin_cases j <;> simp [sampleNetwork, p]
    · fin_cases j
      · simp [ρ] at hj
      · simp [ρ] at hj
      · rfl
  · simp [ρ]
  · simp [ρ]
  · simp [ρ]

/-- Counterexample to the raw optimization formulation's denied-pair behavior: on a concrete
well-posed network (`n = 1, m = 1`), `IsFeasibleAllocation` admits a denied D2D pair
(`reuseCount ρ 0 = 0`) transmitting at full power `p.pD 0 = net.pDMax > 0` with strictly positive
SINR `0 < d2dSinr net p ρ 0`, breaking the per-RB sum-rate decomposition. -/
theorem deniedPair_positive_power_feasible_in_raw_formulation :
    ∃ (net : D2DCellularNetwork 1 1) (p : PowerAllocation 1 1) (ρ : ReuseMatrix 1 1),
      IsWellPosed net ∧
      IsFeasibleAllocation net p ρ ∧
      reuseCount ρ 0 = 0 ∧
      p.pD 0 = net.pDMax ∧
      0 < net.pDMax ∧
      0 < d2dSinr net p ρ 0 ∧
      totalSumRate net p ρ ≠
        ∑ i, (Real.logb 2 (1 + cueSinr net p ρ i) +
          ∑ j, (ρ i j : ℝ) * Real.logb 2 (1 + d2dSinr net p ρ j)) := by
  let net : D2DCellularNetwork 1 1 := {
    bsPos := !₂[0, 0]
    cuePos := fun _ ↦ !₂[100, 0]
    d2dTxPos := fun _ ↦ !₂[200, 0]
    d2dRxPos := fun _ ↦ !₂[210, 0]
    gCB := fun _ ↦ 1
    gD := fun _ ↦ 1
    hDB := fun _ ↦ 1
    hCD := fun _ _ ↦ 1
    hDD := fun _ _ ↦ 1
    awgnNoise := 1
    procNoise := 1
    pCMax := 2
    pDMax := 1
    gammaCMin := fun _ ↦ 1
    gammaDMin := fun _ ↦ 1
    bandwidth := 1
  }
  have hwp : IsWellPosed net := {
    awgnNoise_pos := by norm_num [net]
    procNoise_nonneg := by norm_num [net]
    gCB_pos := fun _ ↦ by norm_num [net]
    gD_pos := fun _ ↦ by norm_num [net]
    hDB_nonneg := fun _ ↦ by norm_num [net]
    hCD_nonneg := fun _ _ ↦ by norm_num [net]
    hDD_nonneg := fun _ _ ↦ by norm_num [net]
    pCMax_pos := by norm_num [net]
    pDMax_pos := by norm_num [net]
    gammaCMin_pos := fun _ ↦ by norm_num [net]
    gammaDMin_pos := fun _ ↦ by norm_num [net]
    bandwidth_pos := by norm_num [net]
  }
  let p : PowerAllocation 1 1 := ⟨fun _ ↦ 2, fun _ ↦ 1⟩
  let ρ : ReuseMatrix 1 1 := Matrix.of fun _ _ ↦ 0
  refine ⟨net, p, ρ, hwp, ?_, ?_, rfl, by norm_num [net], ?_, ?_⟩
  · refine ⟨fun i ↦ ?_, fun j ↦ ?_, ⟨fun i j ↦ Or.inl rfl, fun j ↦ ?_⟩, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp [net, p, ρ]
      norm_num
    · simp [net, p, ρ]
    · simp [ρ]
    · simp [net, p]
    · simp [net, p]
  · simp [ρ]
  · simp [net, p, ρ]
  · have hd2d : d2dSinr net p ρ 0 = 1 / 2 := by
      simp [net, p, ρ]
      norm_num
    have hlog : (0 : ℝ) < Real.logb 2 (3 / 2) := Real.logb_pos (by norm_num) (by norm_num)
    have hthree : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    simp only [totalSumRate_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, hd2d, ρ, Matrix.of_apply, CharP.cast_eq_zero, zero_mul, add_zero,
      ne_eq, add_eq_left]
    rw [hthree]
    exact hlog.ne'

end

end Papers.arxiv_2112_10494
