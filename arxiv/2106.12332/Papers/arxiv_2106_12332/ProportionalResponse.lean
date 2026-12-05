module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Kuen Cheung, Stefanos Leonardos,
   Georgios Piliouras, Shyam Sridhar, "From Griefing to Stability in Blockchain Mining
   Economies", arXiv:2106.12332 (v1), https://arxiv.org/abs/2106.12332. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12332.BregmanMirrorDescent
public import Papers.arxiv_2106_12332.MarketEquilibrium

import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.NhdsSet

/-!
# Proportional Response Dynamics and Convergence to Market Equilibria

Derivation of the Proportional Response (`PR-QCES`) protocol from Bregman Mirror Descent on the
Shmyrev convex program `SH-QCES` and global convergence of `PR-QCES` trajectories from arbitrary
strictly positive initial allocations to the set of market equilibria of quasi-CES Fisher markets
and multi-blockchain mining economies (`arXiv:2106.12332v1`, *From Griefing to Stability in
Blockchain Mining Economies* by Yun Kuen Cheung, Stefanos Leonardos, Georgios Piliouras, and
Shyam Sridhar), formalized under standard Lean axioms:

- **Protocol invariants and conditional update form**: positivity of gross utilities and caution
  thresholds, single-step entry into `shmyrevInterior`, conditional high-revenue versus cautious
  branch formulas, trajectory positivity and domain invariance, and exact correspondence with
  blockchain mining economy return rates.
- **Exact derivation from Mirror Descent**: scalar and weighted Kullback-Leibler three-point
  identities and proof that `prStep` is the unique global solution of the Mirror Descent step with
  step size $\Gamma = 1$ and divergence `weightedKLDiv`.
- **Convergence to market equilibria**: per-step monotonicity of `shmyrevObj`, non-asymptotic
  $O(1 / T)$ objective convergence, exact asymptotic objective convergence from any strictly
  positive initial spending profile, optimality and market-equilibrium characterization of every
  cluster point, and topological (`nhdsSet`) and metric (`Metric.infDist`) convergence to the set
  of market equilibria.
- **Joint intended-domain non-vacuity**: concrete two-miner, three-coin blockchain mining economy
  with heterogeneous substitution parameters $\rho = (1/2, 1)$, distinct positive coin revenues and
  miner unit costs, and an initial positive allocation outside `shmyrevDomain` satisfying all
  hypotheses jointly.

## Main declarations

- `Papers.arxiv_2106_12332.prGrossCoinUtility_pos`,
  `Papers.arxiv_2106_12332.prGrossUtility_pos`, `Papers.arxiv_2106_12332.prThreshold_pos`,
  `Papers.arxiv_2106_12332.prStep_pos`, `Papers.arxiv_2106_12332.totalSpent_prStep_eq`,
  `Papers.arxiv_2106_12332.prStep_mem_shmyrevInterior`,
  `Papers.arxiv_2106_12332.prStep_eq_ite`,
  `Papers.arxiv_2106_12332.prTrajectory_mem_shmyrevInterior`,
  `Papers.arxiv_2106_12332.prTrajectory_mem_shmyrevInterior_of_pos`
- `Papers.arxiv_2106_12332.weightedKLDiv_eq_zero_iff`,
  `Papers.arxiv_2106_12332.isMirrorDescentStep_prStep`,
  `Papers.arxiv_2106_12332.prStep_unique_mirrorDescentStep`
- `Papers.arxiv_2106_12332.shmyrevObj_prTrajectory_sub_le`,
  `Papers.arxiv_2106_12332.tendsto_shmyrevObj_prTrajectory`,
  `Papers.arxiv_2106_12332.isMarketEquilibriumSpending_of_mapClusterPt_prTrajectory`,
  `Papers.arxiv_2106_12332.tendsto_nhdsSet_prTrajectory_marketEquilibrium`,
  `Papers.arxiv_2106_12332.tendsto_infDist_prTrajectory_marketEquilibrium`,
  `Papers.arxiv_2106_12332.tendsto_infDist_prTrajectory_miningEconomy`
- `Papers.arxiv_2106_12332.miningEconomy_twoMiner_threeCoin_nonvacuous`

## Source correspondence

- `Griefing_arxiv.tex`, `arXiv:2106.12332v1`:
  - `\label{eq:proportional}`, `\label{alg:proportional}` (Section 3.2, lines 298–340, and
    Appendix B, lines 818–824): `prGrossCoinUtility_pos`, `prGrossUtility_pos`,
    `prThreshold_pos`, `prThreshold_eq_unspentBudget`, `prStep_pos`, `totalSpent_prStep_eq`,
    `prStep_mem_shmyrevInterior`, `prStep_eq_ite`, `prStep_of_prThreshold_le`,
    `unspentBudget_prStep_eq_zero_of_prThreshold_le`, `prStep_of_prGrossUtility_le`,
    `unspentBudget_prStep_pos_of_lt_prThreshold`, `prTrajectory_pos`,
    `prTrajectory_succ_eq_prTrajectory_prStep`, `prTrajectory_mem_shmyrevInterior`,
    `prTrajectory_mem_shmyrevInterior_of_pos`, `prGrossCoinUtility_economyValuation_eq`,
    `prGrossCoinUtility_economyValuation_eq_of_coinTotalAlloc_eq`,
    `fisherBuyerPayoff_economyValuation_eq_quasiCESPayoff`.
  - `\label{app:proportional}` (Appendix B, lines 799–825): `weightedKLDiv_eq_zero_iff`,
    `shmyrevMirrorObj_sub_prStep_eq`, `isMirrorDescentStep_prStep`,
    `prStep_unique_mirrorDescentStep`.
  - `\label{thm:equilibrium}` (Theorem 9, lines 342–344 and 826): `shmyrevObj_prStep_le`,
    `shmyrevObj_prTrajectory_succ_le`, `shmyrevObj_prTrajectory_succ_le_of_pos`,
    `shmyrevObj_prTrajectory_sub_le`, `shmyrevObj_prTrajectory_succ_sub_le_of_pos`,
    `tendsto_shmyrevObj_prTrajectory`, `isMinOn_shmyrevObj_of_mapClusterPt_prTrajectory`,
    `isMarketEquilibriumSpending_of_mapClusterPt_prTrajectory`,
    `exists_mapClusterPt_prTrajectory_marketEquilibrium`,
    `tendsto_nhdsSet_prTrajectory_marketEquilibrium`,
    `tendsto_infDist_prTrajectory_marketEquilibrium`,
    `tendsto_infDist_prTrajectory_miningEconomy`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_2106_12332

variable {ι κ : Type*}

/-! ### 1. Protocol Invariants, Conditional Form, and Mining Economy Correspondence -/

private lemma marketPrice_pos_at [Fintype ι] {b : ι → κ → ℝ}
    (hb : ∀ i k, 0 < b i k) (i₀ : ι) (k : κ) : 0 < marketPrice b k := by
  have : Nonempty ι := ⟨i₀⟩
  rw [marketPrice_def]
  exact Finset.sum_pos (fun i _ ↦ hb i k) Finset.univ_nonempty

private lemma totalSpent_pos_at [Fintype κ] {b : ι → κ → ℝ}
    (hb : ∀ i k, 0 < b i k) (i : ι) (k₀ : κ) : 0 < totalSpent b i := by
  have : Nonempty κ := ⟨k₀⟩
  rw [totalSpent_def]
  exact Finset.sum_pos (fun k _ ↦ hb i k) Finset.univ_nonempty

/-- Strict positivity of the gross coin utility $u_{ik} = v_{ik} (b_{ik} / p_k)^{\rho_i}$ at any
strictly positive spending profile. -/
theorem prGrossCoinUtility_pos [Fintype ι] {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k) (ρ : ι → ℝ)
    {b : ι → κ → ℝ} (hb : ∀ i k, 0 < b i k) (i : ι) (k : κ) :
    0 < prGrossCoinUtility v ρ b i k := by
  rw [prGrossCoinUtility_def]
  exact mul_pos (hv i k) (Real.rpow_pos_of_pos (div_pos (hb i k) (marketPrice_pos_at hb i k)) (ρ i))

/-- Strict positivity of buyer $i$'s aggregate gross utility $u_i = \sum_k u_{ik}$ at any strictly
positive spending profile on a nonempty set of goods. -/
theorem prGrossUtility_pos [Fintype ι] [Fintype κ] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k) (ρ : ι → ℝ)
    {b : ι → κ → ℝ} (hb : ∀ i k, 0 < b i k) (i : ι) :
    0 < prGrossUtility v ρ b i := by
  rw [prGrossUtility_def]
  exact Finset.sum_pos (fun k _ ↦ prGrossCoinUtility_pos hv ρ hb i k) Finset.univ_nonempty

/-- Expression of the caution threshold $\tilde{K}_i = K_i (K_i - w_i)^{\rho_i - 1}$ in terms of
unspent budget $w_i = K_i - \sum_k b_{ik}$. -/
theorem prThreshold_eq_unspentBudget [Fintype κ] (ρ K : ι → ℝ) (b : ι → κ → ℝ) (i : ι) :
    prThreshold ρ K b i = K i * (K i - unspentBudget K b i) ^ (ρ i - 1) := by
  rw [prThreshold_def, unspentBudget_def, sub_sub_cancel]

/-- Strict positivity of the caution threshold $\tilde{K}_i = K_i (\sum_k b_{ik})^{\rho_i - 1}$
under positive capacity and strictly positive spending on a nonempty set of goods. -/
theorem prThreshold_pos [Fintype κ] [Nonempty κ] (ρ : ι → ℝ) {K : ι → ℝ} (hK : ∀ i, 0 < K i)
    {b : ι → κ → ℝ} (hb : ∀ i k, 0 < b i k) (i : ι) :
    0 < prThreshold ρ K b i := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  rw [prThreshold_def]
  exact mul_pos (hK i) (Real.rpow_pos_of_pos (totalSpent_pos_at hb i k₀) (ρ i - 1))

/-- Strict positivity of every coordinate of the Proportional Response update `prStep` from any
strictly positive spending profile (even when the input exceeds budget capacities). -/
theorem prStep_pos [Fintype ι] [Fintype κ] {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k) (ρ : ι → ℝ)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i) {b : ι → κ → ℝ} (hb : ∀ i k, 0 < b i k) (i : ι) (k : κ) :
    0 < prStep v ρ K b i k := by
  have : Nonempty κ := ⟨k⟩
  have hmax_pos : 0 < max (prGrossUtility v ρ b i) (prThreshold ρ K b i) :=
    lt_of_lt_of_le (prGrossUtility_pos hv ρ hb i) (le_max_left _ _)
  rw [prStep_def]
  exact div_pos (mul_pos (hK i) (prGrossCoinUtility_pos hv ρ hb i k)) hmax_pos

/-- Exact total spending of buyer $i$ after one Proportional Response update:
$\sum_k b'_{ik} = K_i u_i / \max\{u_i, \tilde{K}_i\}$. -/
theorem totalSpent_prStep_eq [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) (b : ι → κ → ℝ) (i : ι) :
    totalSpent (prStep v ρ K b) i =
      K i * prGrossUtility v ρ b i / max (prGrossUtility v ρ b i) (prThreshold ρ K b i) := by
  simp_rw [totalSpent_def, prStep_def, ← Finset.sum_div, ← Finset.mul_sum, ← prGrossUtility_def]

/-- One Proportional Response update maps any strictly positive spending matrix (regardless of
whether it satisfies budget caps) into the strictly positive feasible interior `shmyrevInterior`. -/
theorem prStep_mem_shmyrevInterior [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k) (ρ : ι → ℝ)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i) {b : ι → κ → ℝ} (hb : ∀ i k, 0 < b i k) :
    prStep v ρ K b ∈ shmyrevInterior K := by
  rw [mem_shmyrevInterior_iff, mem_shmyrevDomain_iff]
  refine ⟨fun i ↦ ⟨fun k ↦ (prStep_pos hv ρ hK hb i k).le, ?_⟩, prStep_pos hv ρ hK hb⟩
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [totalSpent_def, (hK i).le]
  · rw [totalSpent_prStep_eq]
    have hmax_pos : 0 < max (prGrossUtility v ρ b i) (prThreshold ρ K b i) :=
      lt_of_lt_of_le (prGrossUtility_pos hv ρ hb i) (le_max_left _ _)
    rw [div_le_iff₀ hmax_pos]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hK i).le

/-- Conditional two-branch characterization of `prStep` matching the high-revenue and cautious
regimes of the Proportional Response protocol. -/
theorem prStep_eq_ite [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) (b : ι → κ → ℝ) (i : ι) (k : κ) :
    prStep v ρ K b i k =
      if prThreshold ρ K b i < prGrossUtility v ρ b i then
        K i * prGrossCoinUtility v ρ b i k / prGrossUtility v ρ b i
      else
        K i * prGrossCoinUtility v ρ b i k / prThreshold ρ K b i := by
  rw [prStep_def]
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.mp h)]

/-- High-revenue regime ($\tilde{K}_i \le u_i$): buyer $i$ allocates full capacity $K_i$
proportionally to generated coin utilities $u_{ik} / u_i$. -/
theorem prStep_of_prThreshold_le [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) (b : ι → κ → ℝ) {i : ι}
    (h : prThreshold ρ K b i ≤ prGrossUtility v ρ b i) (k : κ) :
    prStep v ρ K b i k = K i * prGrossCoinUtility v ρ b i k / prGrossUtility v ρ b i := by
  rw [prStep_def, max_eq_left h]

/-- High-revenue regime ($\tilde{K}_i \le u_i$): buyer $i$ exhausts the entire budget capacity,
leaving zero unspent budget after the update. -/
theorem unspentBudget_prStep_eq_zero_of_prThreshold_le [Fintype ι] [Fintype κ] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k) (ρ K : ι → ℝ)
    {b : ι → κ → ℝ} (hb : ∀ i k, 0 < b i k) {i : ι}
    (h : prThreshold ρ K b i ≤ prGrossUtility v ρ b i) :
    unspentBudget K (prStep v ρ K b) i = 0 := by
  rw [unspentBudget_def, totalSpent_prStep_eq, max_eq_left h,
    mul_div_cancel_right₀ (K i) (prGrossUtility_pos hv ρ hb i).ne', sub_self]

/-- Cautious regime ($u_i \le \tilde{K}_i$): buyer $i$'s updated spending equals
$(\sum_j b_{ij})^{1 - \rho_i} u_{ik}$. -/
theorem prStep_of_prGrossUtility_le [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) {K : ι → ℝ} (hK : ∀ i, 0 < K i)
    {b : ι → κ → ℝ} (hb : ∀ i k, 0 < b i k) {i : ι}
    (h : prGrossUtility v ρ b i ≤ prThreshold ρ K b i) (k : κ) :
    prStep v ρ K b i k = totalSpent b i ^ (1 - ρ i) * prGrossCoinUtility v ρ b i k := by
  have hq_pos : 0 < totalSpent b i := totalSpent_pos_at hb i k
  rw [prStep_def, max_eq_right h, prThreshold_def]
  have hpow_eq : totalSpent b i ^ (1 - ρ i) = (totalSpent b i ^ (ρ i - 1))⁻¹ := by
    have hexp : 1 - ρ i = -(ρ i - 1) := by ring
    rw [hexp, Real.rpow_neg hq_pos.le]
  rw [hpow_eq, mul_div_mul_left _ _ (hK i).ne', div_eq_inv_mul]

/-- Strictly cautious regime ($u_i < \tilde{K}_i$): buyer $i$ withholds a strictly positive
unspent budget $w_i > 0$ after the update. -/
theorem unspentBudget_prStep_pos_of_lt_prThreshold [Fintype ι] [Fintype κ] [Nonempty κ]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) {K : ι → ℝ} (hK : ∀ i, 0 < K i)
    {b : ι → κ → ℝ} (hb : ∀ i k, 0 < b i k) {i : ι}
    (h : prGrossUtility v ρ b i < prThreshold ρ K b i) :
    0 < unspentBudget K (prStep v ρ K b) i := by
  rw [unspentBudget_def, totalSpent_prStep_eq, max_eq_right h.le, sub_pos,
    div_lt_iff₀ (prThreshold_pos ρ hK hb i)]
  exact mul_lt_mul_of_pos_left h (hK i)

/-- Time-shift identity for Proportional Response trajectories: step $t + 1$ from $b^0$ coincides
with step $t$ starting from the first iterate `prStep v ρ K b0`. -/
theorem prTrajectory_succ_eq_prTrajectory_prStep [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) (b0 : ι → κ → ℝ) (t : ℕ) :
    prTrajectory v ρ K b0 (t + 1) = prTrajectory v ρ K (prStep v ρ K b0) t := by
  induction t with
  | zero => simp
  | succ t ih => rw [prTrajectory_succ, ih, ← prTrajectory_succ]

/-- Strict coordinatewise positivity of `prTrajectory` at all times $t \ge 0$ from any strictly
positive initial spending matrix $b^0 > 0$. -/
theorem prTrajectory_pos [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k) (ρ : ι → ℝ) {K : ι → ℝ} (hK : ∀ i, 0 < K i)
    {b0 : ι → κ → ℝ} (hb0 : ∀ i k, 0 < b0 i k) (t : ℕ) (i : ι) (k : κ) :
    0 < prTrajectory v ρ K b0 t i k := by
  induction t generalizing i k with
  | zero => rw [prTrajectory_zero]; exact hb0 i k
  | succ t ih => rw [prTrajectory_succ]; exact prStep_pos hv ρ hK ih i k

/-- For any strictly positive initial allocation $b^0 > 0$ (not necessarily feasible), every
iterate `prTrajectory v ρ K b0 t` with $t \ge 1$ lies in `shmyrevInterior K`. -/
theorem prTrajectory_mem_shmyrevInterior_of_pos [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k) (ρ : ι → ℝ) {K : ι → ℝ} (hK : ∀ i, 0 < K i)
    {b0 : ι → κ → ℝ} (hb0 : ∀ i k, 0 < b0 i k) {t : ℕ} (ht : 1 ≤ t) :
    prTrajectory v ρ K b0 t ∈ shmyrevInterior K := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [prTrajectory_succ]
  exact prStep_mem_shmyrevInterior hv ρ hK (prTrajectory_pos hv ρ hK hb0 s)

/-- Forward invariance of `shmyrevInterior K` under `prTrajectory` for all $t \ge 0$. -/
theorem prTrajectory_mem_shmyrevInterior [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k) (ρ : ι → ℝ) {K : ι → ℝ} (hK : ∀ i, 0 < K i)
    {b0 : ι → κ → ℝ} (hb0 : b0 ∈ shmyrevInterior K) (t : ℕ) :
    prTrajectory v ρ K b0 t ∈ shmyrevInterior K := by
  rcases t with _ | t
  · rw [prTrajectory_zero]; exact hb0
  · exact prTrajectory_mem_shmyrevInterior_of_pos hv ρ hK
      (mem_shmyrevInterior_iff.mp hb0).2 (Nat.succ_pos t)

/-- Strict positivity of Fisher-market valuation weights $v_{ik}^{\mathrm{FM}} =
(v_k / c_{ik})^{\rho_i}$ induced by positive coin revenues and positive miner unit costs. -/
theorem economyValuation_pos {vCoin : κ → ℝ} (hvCoin : ∀ k, 0 < vCoin k)
    {c : ι → κ → ℝ} (hc : ∀ i k, 0 < c i k) (ρ : ι → ℝ) (i : ι) (k : κ) :
    0 < economyValuation vCoin c ρ i k := by
  rw [economyValuation_def]
  exact Real.rpow_pos_of_pos (div_pos (hvCoin k) (hc i k)) (ρ i)

/-- Identity between Fisher-market gross coin utility under `economyValuation` and the
mining-economy gross utility $(v_{ik} b_{ik})^{\rho_i}$ when aggregate coin spending $p_k =
\sum_j b_{jk}$ serves as the network resource denominator. -/
theorem prGrossCoinUtility_economyValuation_eq [Fintype ι]
    {vCoin : κ → ℝ} {c : ι → κ → ℝ} {i : ι} {k : κ}
    (hvCoin : 0 ≤ vCoin k) (hc : 0 < c i k) (ρ : ι → ℝ) {b : ι → κ → ℝ} (hb : ∀ i', 0 ≤ b i' k) :
    prGrossCoinUtility (economyValuation vCoin c ρ) ρ b i k =
      (minerCoinRate vCoin c b i k * b i k) ^ (ρ i) := by
  have hp_nn : 0 ≤ marketPrice b k := by
    rw [marketPrice_def]; exact Finset.sum_nonneg fun i' _ ↦ hb i'
  rw [prGrossCoinUtility_def, economyValuation_def, minerCoinRate_def, coinTotalAlloc_def,
    ← marketPrice_def, ← Real.mul_rpow (div_nonneg hvCoin hc.le) (div_nonneg (hb i) hp_nn)]
  congr 1
  have hc_ne : c i k ≠ 0 := hc.ne'
  field_simp [hc_ne]

/-- When aggregate physical resource allocation $X_k = \sum_{i'} b_{i' k} / c_{i' k}$ coincides
with aggregate coin spending $p_k = \sum_{i'} b_{i' k}$ (for instance under unit-normalized
monetary resource units), `prGrossCoinUtility (economyValuation vCoin c ρ) ρ b i k` equals
`(minerCoinRate vCoin c (fun i' k' ↦ b i' k' / c i' k') i k * b i k) ^ (ρ i)`. -/
theorem prGrossCoinUtility_economyValuation_eq_of_coinTotalAlloc_eq [Fintype ι]
    {vCoin : κ → ℝ} {c b : ι → κ → ℝ} {i : ι} {k : κ}
    (hvCoin : 0 ≤ vCoin k) (hc : 0 < c i k) (ρ : ι → ℝ) (hb : ∀ i', 0 ≤ b i' k)
    (hX : coinTotalAlloc (fun i' k' ↦ b i' k' / c i' k') k = marketPrice b k) :
    prGrossCoinUtility (economyValuation vCoin c ρ) ρ b i k =
      (minerCoinRate vCoin c (fun i' k' ↦ b i' k' / c i' k') i k * b i k) ^ (ρ i) := by
  rw [prGrossCoinUtility_economyValuation_eq hvCoin hc ρ hb]
  congr 2
  rw [minerCoinRate_def, minerCoinRate_def, hX, marketPrice_def, coinTotalAlloc_def]

/-- Agreement of `fisherBuyerPayoff` under `economyValuation` at market prices $p = \sum_i b_i$
with the mining economy's `quasiCESPayoff` evaluated at return rates `minerCoinRate vCoin c b i`. -/
theorem fisherBuyerPayoff_economyValuation_eq_quasiCESPayoff [Fintype ι] [Fintype κ]
    {vCoin : κ → ℝ} (hvCoin : ∀ k, 0 ≤ vCoin k)
    {c : ι → κ → ℝ} {i : ι} (hc : ∀ k, 0 < c i k) (ρ : ι → ℝ)
    {b : ι → κ → ℝ} (hb : ∀ i' k, 0 ≤ b i' k) {bi : κ → ℝ} (hbi : ∀ k, 0 ≤ bi k) :
    fisherBuyerPayoff (economyValuation vCoin c ρ) ρ (marketPrice b) i bi =
      quasiCESPayoff (minerCoinRate vCoin c b i) (ρ i) bi := by
  rw [fisherBuyerPayoff_def, quasiCESPayoff_def]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp_nn : 0 ≤ marketPrice b k := by
    rw [marketPrice_def]; exact Finset.sum_nonneg fun i' _ ↦ hb i' k
  rw [economyValuation_def, minerCoinRate_def, coinTotalAlloc_def, ← marketPrice_def,
    ← Real.mul_rpow (div_nonneg (hvCoin k) (hc k).le) (div_nonneg (hbi k) hp_nn)]
  congr 1
  have hc_ne : c i k ≠ 0 := (hc k).ne'
  field_simp [hc_ne]

/-! ### 2. Exact Derivation of `PR-QCES` from Bregman Mirror Descent -/

/-- Definiteness of `weightedKLDiv`: for $\rho_i > 0$, $b' \ge 0$, and $b > 0$,
`weightedKLDiv ρ b' b = 0` if and only if $b' = b$. -/
theorem weightedKLDiv_eq_zero_iff [Fintype ι] [Fintype κ] {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i)
    {b' b : ι → κ → ℝ} (hb' : ∀ i j, 0 ≤ b' i j) (hb : ∀ i j, 0 < b i j) :
    weightedKLDiv ρ b' b = 0 ↔ b' = b := by
  rw [weightedKLDiv_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (one_div_nonneg.mpr (hρ i).le) (vecKLDiv_nonneg (hb' i) (hb i))]
  constructor
  · intro h
    ext i j
    have hvec : vecKLDiv (b' i) (b i) = 0 :=
      (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (one_div_ne_zero (hρ i).ne')
    exact congrFun ((vecKLDiv_eq_zero_iff (hb' i) (hb i)).mp hvec) j
  · rintro rfl i _; simp

private lemma klDivergenceScalar_three_point {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z) :
    Optimization.klDivergenceScalar x y - Optimization.klDivergenceScalar z y =
      Optimization.klDivergenceScalar x z + Real.log (z / y) * (x - z) := by
  rw [Optimization.klDivergenceScalar_def, Optimization.klDivergenceScalar_def,
    Optimization.klDivergenceScalar_def]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp; ring
  · rw [Real.log_div hx_pos.ne' hy.ne', Real.log_div hz.ne' hy.ne', Real.log_div hx_pos.ne' hz.ne']
    ring

private lemma shmyrevPartial_add_inv_rho_log_prStep [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j) {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i) {bt : ι → κ → ℝ} (hbt : ∀ i j, 0 < bt i j)
    (i : ι) (j : κ) :
    shmyrevPartial v ρ bt i j + (1 / ρ i) * Real.log (prStep v ρ K bt i j / bt i j) =
      -(1 / ρ i) * Real.log
        (max (prGrossUtility v ρ bt i) (prThreshold ρ K bt i) / prThreshold ρ K bt i) := by
  have : Nonempty κ := ⟨j⟩
  have hp_pos : 0 < marketPrice bt j := marketPrice_pos_at hbt i j
  have hq_pos : 0 < totalSpent bt i := totalSpent_pos_at hbt i j
  have hu_ij_pos : 0 < prGrossCoinUtility v ρ bt i j := prGrossCoinUtility_pos hv ρ hbt i j
  have hKt_pos : 0 < prThreshold ρ K bt i := prThreshold_pos ρ hK hbt i
  have hM_pos : 0 < max (prGrossUtility v ρ bt i) (prThreshold ρ K bt i) :=
    lt_of_lt_of_le (prGrossUtility_pos hv ρ hbt i) (le_max_left _ _)
  have hc_pos : 0 < prStep v ρ K bt i j := prStep_pos hv ρ hK hbt i j
  have hlog_step :
      Real.log (prStep v ρ K bt i j / bt i j) =
        Real.log (K i) + Real.log (v i j) + ρ i * (Real.log (bt i j) - Real.log (marketPrice bt j))
          - Real.log (max (prGrossUtility v ρ bt i) (prThreshold ρ K bt i)) -
          Real.log (bt i j) := by
    rw [Real.log_div hc_pos.ne' (hbt i j).ne', prStep_def,
      Real.log_div (mul_pos (hK i) hu_ij_pos).ne' hM_pos.ne',
      Real.log_mul (hK i).ne' hu_ij_pos.ne', prGrossCoinUtility_def,
      Real.log_mul (hv i j).ne' (Real.rpow_pos_of_pos (div_pos (hbt i j) hp_pos) _).ne',
      Real.log_rpow (div_pos (hbt i j) hp_pos), Real.log_div (hbt i j).ne' hp_pos.ne']
    ring
  have hlog_Kt : Real.log (prThreshold ρ K bt i) =
      Real.log (K i) + (ρ i - 1) * Real.log (totalSpent bt i) := by
    rw [prThreshold_def, Real.log_mul (hK i).ne' (Real.rpow_pos_of_pos hq_pos _).ne',
      Real.log_rpow hq_pos]
  rw [shmyrevPartial_def, hlog_step, Real.log_div hM_pos.ne' hKt_pos.ne', hlog_Kt]
  have hρ_ne : ρ i ≠ 0 := (hρ_pos i).ne'
  field_simp [hρ_ne]
  ring

/-- Exact proximal three-point decomposition of the Mirror Descent step objective around
`c = prStep v ρ K bt`: for every $b$, the Mirror Descent objective at $b$ minus its value at $c$
equals `weightedKLDiv ρ b c` plus a buyer-wise complementary-slackness sum. -/
theorem shmyrevMirrorObj_sub_prStep_eq [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j) {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i)
    {bt b : ι → κ → ℝ} (hbt : ∀ i j, 0 < bt i j) (hb : ∀ i j, 0 ≤ b i j) :
    let c := prStep v ρ K bt
    (shmyrevGrad v ρ bt (b - bt) + weightedKLDiv ρ b bt) -
        (shmyrevGrad v ρ bt (c - bt) + weightedKLDiv ρ c bt) =
      weightedKLDiv ρ b c +
        ∑ i, ((1 / ρ i) * Real.log
            (max (prGrossUtility v ρ bt i) (prThreshold ρ K bt i) / prThreshold ρ K bt i)) *
          (totalSpent c i - totalSpent b i) := by
  intro c
  have hc_pos : ∀ i j, 0 < c i j := prStep_pos hv ρ hK hbt
  have hgrad_diff : shmyrevGrad v ρ bt (b - bt) - shmyrevGrad v ρ bt (c - bt) =
      ∑ i, ∑ j, shmyrevPartial v ρ bt i j * (b i j - c i j) := by
    rw [← map_sub, sub_sub_sub_cancel_right, shmyrevGrad_apply]; rfl
  have hkl_diff : weightedKLDiv ρ b bt - weightedKLDiv ρ c bt =
      weightedKLDiv ρ b c +
        ∑ i, ∑ j, ((1 / ρ i) * Real.log (c i j / bt i j)) * (b i j - c i j) := by
    rw [weightedKLDiv_def, weightedKLDiv_def, weightedKLDiv_def, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, vecKLDiv_def, vecKLDiv_def, vecKLDiv_def, ← Finset.sum_sub_distrib]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [klDivergenceScalar_three_point (hb i j) (hbt i j) (hc_pos i j)]; ring
  have hcomb :
      (∑ i, ∑ j, shmyrevPartial v ρ bt i j * (b i j - c i j)) +
        (∑ i, ∑ j, ((1 / ρ i) * Real.log (c i j / bt i j)) * (b i j - c i j)) =
      ∑ i, ((1 / ρ i) * Real.log
          (max (prGrossUtility v ρ bt i) (prThreshold ρ K bt i) / prThreshold ρ K bt i)) *
        (totalSpent c i - totalSpent b i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    have hrow :
        (∑ j, (shmyrevPartial v ρ bt i j * (b i j - c i j) +
            ((1 / ρ i) * Real.log (c i j / bt i j)) * (b i j - c i j))) =
          ∑ j, (-(1 / ρ i) * Real.log
              (max (prGrossUtility v ρ bt i) (prThreshold ρ K bt i) / prThreshold ρ K bt i)) *
            (b i j - c i j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← add_mul, shmyrevPartial_add_inv_rho_log_prStep hv hρ_pos hK hbt i j]
    rw [hrow, ← Finset.mul_sum, Finset.sum_sub_distrib, ← totalSpent_def, ← totalSpent_def]; ring
  linarith [hgrad_diff, hkl_diff, hcomb]

private lemma shmyrevMirrorObj_prStep_add_weightedKLDiv_le [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j) {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i)
    {bt b : ι → κ → ℝ} (hbt : ∀ i j, 0 < bt i j) (hb : b ∈ shmyrevDomain K) :
    let c := prStep v ρ K bt
    (shmyrevGrad v ρ bt (c - bt) + weightedKLDiv ρ c bt) + weightedKLDiv ρ b c ≤
      shmyrevGrad v ρ bt (b - bt) + weightedKLDiv ρ b bt := by
  intro c
  have hb_nn : ∀ i j, 0 ≤ b i j := fun i j ↦ ((mem_shmyrevDomain_iff.mp hb) i).1 j
  have hdecomp := shmyrevMirrorObj_sub_prStep_eq hv hρ_pos hK hbt hb_nn
  have hslack_nn : 0 ≤ ∑ i, ((1 / ρ i) * Real.log
      (max (prGrossUtility v ρ bt i) (prThreshold ρ K bt i) / prThreshold ρ K bt i)) *
        (totalSpent c i - totalSpent b i) := by
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · simp [totalSpent_def]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hKt_pos : 0 < prThreshold ρ K bt i := prThreshold_pos ρ hK hbt i
    rcases le_or_gt (prGrossUtility v ρ bt i) (prThreshold ρ K bt i) with hle | hgt
    · rw [max_eq_right hle, div_self hKt_pos.ne', Real.log_one, mul_zero, zero_mul]
    · have hu_pos : 0 < prGrossUtility v ρ bt i := prGrossUtility_pos hv ρ hbt i
      have hlog_pos : 0 < Real.log
          (max (prGrossUtility v ρ bt i) (prThreshold ρ K bt i) / prThreshold ρ K bt i) := by
        rw [max_eq_left hgt.le]; exact Real.log_pos ((one_lt_div hKt_pos).mpr hgt)
      have htot_c : totalSpent c i = K i := by
        dsimp [c]
        rw [totalSpent_prStep_eq, max_eq_left hgt.le, mul_div_cancel_right₀ (K i) hu_pos.ne']
      exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr (hρ_pos i).le) hlog_pos.le)
        (by rw [htot_c]; linarith [((mem_shmyrevDomain_iff.mp hb) i).2])
  linarith [hdecomp, hslack_nn]

/-- The Proportional Response update `prStep v ρ K bt` solves the Mirror Descent step on
`shmyrevDomain K` with step size $\Gamma = 1$ and divergence `weightedKLDiv ρ`. -/
theorem isMirrorDescentStep_prStep [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j) {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i) {bt : ι → κ → ℝ} (hbt : ∀ i j, 0 < bt i j) :
    IsMirrorDescentStep (shmyrevDomain K) 1 (weightedKLDiv ρ) (shmyrevGrad v ρ)
      bt (prStep v ρ K bt) := by
  have hc_int : prStep v ρ K bt ∈ shmyrevInterior K := prStep_mem_shmyrevInterior hv ρ hK hbt
  rw [isMirrorDescentStep_iff]
  refine ⟨(mem_shmyrevInterior_iff.mp hc_int).1, fun b hb ↦ ?_⟩
  rw [div_one, div_one]
  have hle := shmyrevMirrorObj_prStep_add_weightedKLDiv_le hv hρ_pos hK hbt hb
  have hkl_nn : 0 ≤ weightedKLDiv ρ b (prStep v ρ K bt) :=
    weightedKLDiv_nonneg hρ_pos (fun i j ↦ ((mem_shmyrevDomain_iff.mp hb) i).1 j)
      (mem_shmyrevInterior_iff.mp hc_int).2
  linarith

/-- Uniqueness and exact characterization of the Mirror Descent step: `b` solves the Mirror
Descent step on `shmyrevDomain K` with $\Gamma = 1$ and `weightedKLDiv ρ` if and only if
`b = prStep v ρ K bt`. -/
theorem prStep_unique_mirrorDescentStep [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j) {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i)
    {bt : ι → κ → ℝ} (hbt : ∀ i j, 0 < bt i j) {b : ι → κ → ℝ} :
    IsMirrorDescentStep (shmyrevDomain K) 1 (weightedKLDiv ρ) (shmyrevGrad v ρ) bt b ↔
      b = prStep v ρ K bt := by
  constructor
  · intro hstep
    rcases isMirrorDescentStep_iff.mp hstep with ⟨hb_dom, hmin⟩
    have hc_int : prStep v ρ K bt ∈ shmyrevInterior K := prStep_mem_shmyrevInterior hv ρ hK hbt
    have hcmp := hmin (prStep v ρ K bt) (mem_shmyrevInterior_iff.mp hc_int).1
    rw [div_one, div_one] at hcmp
    have hstrong := shmyrevMirrorObj_prStep_add_weightedKLDiv_le hv hρ_pos hK hbt hb_dom
    have hkl_nn : 0 ≤ weightedKLDiv ρ b (prStep v ρ K bt) :=
      weightedKLDiv_nonneg hρ_pos (fun i j ↦ ((mem_shmyrevDomain_iff.mp hb_dom) i).1 j)
        (mem_shmyrevInterior_iff.mp hc_int).2
    exact (weightedKLDiv_eq_zero_iff hρ_pos
      (fun i j ↦ ((mem_shmyrevDomain_iff.mp hb_dom) i).1 j)
      (mem_shmyrevInterior_iff.mp hc_int).2).mp (by linarith)
  · rintro rfl
    exact isMirrorDescentStep_prStep hv hρ_pos hK hbt

/-! ### 3. Convergence of `PR-QCES` Dynamics to Market Equilibria -/

/-- Per-step monotonicity of `shmyrevObj` under a single Proportional Response step from any
interior feasible allocation when $0 < \rho_i \le 1$. -/
theorem shmyrevObj_prStep_le [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i) {bt : ι → κ → ℝ} (hbt : bt ∈ shmyrevInterior K) :
    shmyrevObj v ρ K (prStep v ρ K bt) ≤ shmyrevObj v ρ K bt := by
  refine mirrorDescentStep_obj_le (shmyrevInterior_subset_shmyrevDomain K) zero_lt_one
    (weightedKLDiv_self ρ) (isLBregmanConvexOn_shmyrevObj v K hρ_pos hρ_le) hbt ?_
  rw [div_one]
  exact isMirrorDescentStep_prStep hv hρ_pos hK (mem_shmyrevInterior_iff.mp hbt).2

/-- Monotonicity of `shmyrevObj` along `prTrajectory` for all $t \ge 0$ when initialized in
`shmyrevInterior K`. -/
theorem shmyrevObj_prTrajectory_succ_le [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i) {b0 : ι → κ → ℝ} (hb0 : b0 ∈ shmyrevInterior K) (t : ℕ) :
    shmyrevObj v ρ K (prTrajectory v ρ K b0 (t + 1)) ≤
      shmyrevObj v ρ K (prTrajectory v ρ K b0 t) := by
  rw [prTrajectory_succ]
  exact shmyrevObj_prStep_le hv hρ_pos hρ_le hK (prTrajectory_mem_shmyrevInterior hv ρ hK hb0 t)

/-- Monotonicity of `shmyrevObj` along `prTrajectory` for all $t \ge 1$ from any strictly positive
initial spending matrix $b^0 > 0$. -/
theorem shmyrevObj_prTrajectory_succ_le_of_pos [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i)
    {b0 : ι → κ → ℝ} (hb0 : ∀ i k, 0 < b0 i k) {t : ℕ} (ht : 1 ≤ t) :
    shmyrevObj v ρ K (prTrajectory v ρ K b0 (t + 1)) ≤
      shmyrevObj v ρ K (prTrajectory v ρ K b0 t) := by
  rw [prTrajectory_succ]
  exact shmyrevObj_prStep_le hv hρ_pos hρ_le hK
    (prTrajectory_mem_shmyrevInterior_of_pos hv ρ hK hb0 ht)

/-- Non-asymptotic $O(1 / T)$ suboptimality bound for `prTrajectory` initialized in
`shmyrevInterior K` against any feasible spending profile $b^* \in C$. -/
theorem shmyrevObj_prTrajectory_sub_le [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i) {b0 : ι → κ → ℝ} (hb0 : b0 ∈ shmyrevInterior K)
    {bStar : ι → κ → ℝ} (hbStar : bStar ∈ shmyrevDomain K) {T : ℕ} (hT : 1 ≤ T) :
    shmyrevObj v ρ K (prTrajectory v ρ K b0 T) - shmyrevObj v ρ K bStar ≤
      weightedKLDiv ρ bStar b0 / (T : ℝ) := by
  have hrate := mirrorDescent_rate_weightedKLDiv hρ_pos zero_lt_one
    (isLBregmanConvexOn_shmyrevObj v K hρ_pos hρ_le) hT
    (fun t _ ↦ prTrajectory_mem_shmyrevInterior hv ρ hK hb0 t)
    (fun t _ ↦ by
      rw [div_one, prTrajectory_succ]
      exact isMirrorDescentStep_prStep hv hρ_pos hK
        (mem_shmyrevInterior_iff.mp (prTrajectory_mem_shmyrevInterior hv ρ hK hb0 t)).2)
    hbStar
  simpa [one_mul, prTrajectory_zero] using hrate

/-- One-step shifted non-asymptotic $O(1 / T)$ suboptimality bound for `prTrajectory` initialized
at any strictly positive spending matrix $b^0 > 0$ (without assuming $b^0 \in C$). -/
theorem shmyrevObj_prTrajectory_succ_sub_le_of_pos
    [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i) {b0 : ι → κ → ℝ} (hb0 : ∀ i k, 0 < b0 i k)
    {bStar : ι → κ → ℝ} (hbStar : bStar ∈ shmyrevDomain K) {T : ℕ} (hT : 1 ≤ T) :
    shmyrevObj v ρ K (prTrajectory v ρ K b0 (T + 1)) - shmyrevObj v ρ K bStar ≤
      weightedKLDiv ρ bStar (prStep v ρ K b0) / (T : ℝ) := by
  rw [prTrajectory_succ_eq_prTrajectory_prStep]
  exact shmyrevObj_prTrajectory_sub_le hv hρ_pos hρ_le hK
    (prStep_mem_shmyrevInterior hv ρ hK hb0) hbStar hT

/-- Exact asymptotic convergence of `shmyrevObj` along `prTrajectory` to the global minimum on
`shmyrevDomain K` from any strictly positive initial spending matrix $b^0 > 0$. -/
theorem tendsto_shmyrevObj_prTrajectory [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i) {b0 : ι → κ → ℝ} (hb0 : ∀ i k, 0 < b0 i k)
    {bMin : ι → κ → ℝ} (hbMin : bMin ∈ shmyrevDomain K)
    (hMin : IsMinOn (shmyrevObj v ρ K) (shmyrevDomain K) bMin) :
    Filter.Tendsto (fun t ↦ shmyrevObj v ρ K (prTrajectory v ρ K b0 t))
      Filter.atTop (nhds (shmyrevObj v ρ K bMin)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  let b1 := prStep v ρ K b0
  have hlower : ∀ t : ℕ,
      shmyrevObj v ρ K bMin ≤ shmyrevObj v ρ K (prTrajectory v ρ K b0 (t + 2)) := fun t ↦
    hMin (mem_shmyrevInterior_iff.mp
      (prTrajectory_mem_shmyrevInterior_of_pos hv ρ hK hb0 (by omega : 1 ≤ t + 2))).1
  have hupper : ∀ t : ℕ,
      shmyrevObj v ρ K (prTrajectory v ρ K b0 (t + 2)) ≤
        shmyrevObj v ρ K bMin + weightedKLDiv ρ bMin b1 * (1 / ((t : ℝ) + 1)) := by
    intro t
    have hstep := shmyrevObj_prTrajectory_succ_sub_le_of_pos hv hρ_pos hρ_le hK hb0 hbMin
      (Nat.succ_pos t)
    have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    have hdiv : weightedKLDiv ρ bMin b1 / ((t + 1 : ℕ) : ℝ) =
        weightedKLDiv ρ bMin b1 * (1 / ((t : ℝ) + 1)) := by rw [hcast, div_eq_mul_one_div]
    dsimp [b1] at hdiv ⊢
    linarith
  have htend_inv : Filter.Tendsto (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_upper : Filter.Tendsto
      (fun t : ℕ ↦ shmyrevObj v ρ K bMin + weightedKLDiv ρ bMin b1 * (1 / ((t : ℝ) + 1)))
      Filter.atTop (nhds (shmyrevObj v ρ K bMin)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul htend_inv)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_upper hlower hupper

/-- Every asymptotic cluster point of `prTrajectory` from any strictly positive initial allocation
lies in `shmyrevDomain K` and globally minimizes `shmyrevObj` on `shmyrevDomain K`. -/
theorem isMinOn_shmyrevObj_of_mapClusterPt_prTrajectory
    [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i) {b0 bLim : ι → κ → ℝ} (hb0 : ∀ i k, 0 < b0 i k)
    (hclus : MapClusterPt bLim Filter.atTop (prTrajectory v ρ K b0)) :
    bLim ∈ shmyrevDomain K ∧ IsMinOn (shmyrevObj v ρ K) (shmyrevDomain K) bLim := by
  have hev_dom : ∀ᶠ t in Filter.atTop, prTrajectory v ρ K b0 t ∈ shmyrevDomain K := by
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    exact (mem_shmyrevInterior_iff.mp (prTrajectory_mem_shmyrevInterior_of_pos hv ρ hK hb0 ht)).1
  have hbLim_dom : bLim ∈ shmyrevDomain K :=
    (isCompact_shmyrevDomain K).isClosed.mem_of_mapClusterPt hclus hev_dom
  obtain ⟨bMin, hbMin_dom, hMin⟩ := exists_isMinOn_shmyrevObj v ρ fun i ↦ (hK i).le
  have htend_obj := tendsto_shmyrevObj_prTrajectory hv hρ_pos hρ_le hK hb0 hbMin_dom hMin
  let G : Filter (ι → κ → ℝ) := nhds bLim ⊓ Filter.map (prTrajectory v ρ K b0) Filter.atTop
  have hG : G.NeBot := hclus.neBot
  have ht1 : Filter.Tendsto (shmyrevObj v ρ K) G (nhds (shmyrevObj v ρ K bLim)) :=
    (continuous_shmyrevObj v ρ K).continuousAt.tendsto.mono_left inf_le_left
  have ht2 : Filter.Tendsto (shmyrevObj v ρ K) G (nhds (shmyrevObj v ρ K bMin)) :=
    (Filter.tendsto_map'_iff.mpr htend_obj).mono_left inf_le_right
  have heq : shmyrevObj v ρ K bLim = shmyrevObj v ρ K bMin := tendsto_nhds_unique ht1 ht2
  refine ⟨hbLim_dom, fun b hb ↦ ?_⟩
  change shmyrevObj v ρ K bLim ≤ shmyrevObj v ρ K b
  rw [heq]; exact hMin hb

/-- Every asymptotic cluster point of `prTrajectory` from any strictly positive initial allocation
is a market equilibrium spending of the quasi-CES Fisher market. -/
theorem isMarketEquilibriumSpending_of_mapClusterPt_prTrajectory
    [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i) {b0 bLim : ι → κ → ℝ} (hb0 : ∀ i k, 0 < b0 i k)
    (hclus : MapClusterPt bLim Filter.atTop (prTrajectory v ρ K b0)) :
    IsMarketEquilibriumSpending v ρ K bLim := by
  obtain ⟨hbLim_dom, hbLim_min⟩ :=
    isMinOn_shmyrevObj_of_mapClusterPt_prTrajectory hv hρ_pos hρ_le hK hb0 hclus
  exact isMarketEquilibriumSpending_of_isMinOn_shmyrevObj hv hρ_pos hρ_le hK hbLim_dom hbLim_min

/-- Existence of a market-equilibrium cluster point of `prTrajectory` from any strictly positive
initial spending matrix $b^0 > 0$. -/
theorem exists_mapClusterPt_prTrajectory_marketEquilibrium
    [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i) {b0 : ι → κ → ℝ} (hb0 : ∀ i k, 0 < b0 i k) :
    ∃ bStar, MapClusterPt bStar Filter.atTop (prTrajectory v ρ K b0) ∧
      IsMarketEquilibriumSpending v ρ K bStar := by
  have hev_dom : Filter.map (prTrajectory v ρ K b0) Filter.atTop ≤
      Filter.principal (shmyrevDomain K) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    exact (mem_shmyrevInterior_iff.mp (prTrajectory_mem_shmyrevInterior_of_pos hv ρ hK hb0 ht)).1
  obtain ⟨bStar, _, hclus⟩ := (isCompact_shmyrevDomain K).exists_mapClusterPt hev_dom
  exact ⟨bStar, hclus,
    isMarketEquilibriumSpending_of_mapClusterPt_prTrajectory hv hρ_pos hρ_le hK hb0 hclus⟩

/-- Topological neighborhood-set (`nhdsSet`) convergence of `prTrajectory` from any strictly
positive initial spending matrix $b^0 > 0$ to the set of market equilibrium spendings. -/
theorem tendsto_nhdsSet_prTrajectory_marketEquilibrium
    [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i) {b0 : ι → κ → ℝ} (hb0 : ∀ i k, 0 < b0 i k) :
    Filter.Tendsto (prTrajectory v ρ K b0) Filter.atTop
      (nhdsSet {bStar | IsMarketEquilibriumSpending v ρ K bStar}) := by
  have hev_dom : ∀ᶠ t in Filter.atTop, prTrajectory v ρ K b0 t ∈ shmyrevDomain K := by
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    exact (mem_shmyrevInterior_iff.mp (prTrajectory_mem_shmyrevInterior_of_pos hv ρ hK hb0 ht)).1
  exact (isCompact_shmyrevDomain K).tendsto_nhdsSet_of_mapClusterPt hev_dom fun bLim _ hclus ↦
    isMarketEquilibriumSpending_of_mapClusterPt_prTrajectory hv hρ_pos hρ_le hK hb0 hclus

/-- **Convergence of Proportional Response to Market Equilibria**: for any strictly positive
initial spending matrix $b^0 > 0$, the distance from `prTrajectory v ρ K b0 t` to the set of
market equilibrium spendings converges to $0$ as $t \to \infty$. -/
theorem tendsto_infDist_prTrajectory_marketEquilibrium
    [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {v : ι → κ → ℝ} (hv : ∀ i k, 0 < v i k)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i) {b0 : ι → κ → ℝ} (hb0 : ∀ i k, 0 < b0 i k) :
    Filter.Tendsto
      (fun t ↦ Metric.infDist (prTrajectory v ρ K b0 t)
        {bStar | IsMarketEquilibriumSpending v ρ K bStar})
      Filter.atTop (nhds 0) := by
  let S : Set (ι → κ → ℝ) := {bStar | IsMarketEquilibriumSpending v ρ K bStar}
  have htend_set := tendsto_nhdsSet_prTrajectory_marketEquilibrium hv hρ_pos hρ_le hK hb0
  rw [Metric.tendsto_nhds]
  intro ε hε
  let V : Set (ι → κ → ℝ) := {b | Metric.infDist b S < ε}
  have hV_open : IsOpen V := isOpen_lt (Metric.continuous_infDist_pt S) continuous_const
  have hSV : S ⊆ V := fun b hb ↦ by
    change Metric.infDist b S < ε
    rw [Metric.infDist_zero_of_mem hb]; exact hε
  filter_upwards [htend_set.eventually (hV_open.mem_nhdsSet.mpr hSV)] with t ht
  change Metric.infDist (prTrajectory v ρ K b0 t) S < ε at ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact ht

/-- **Convergence of Proportional Response in Multi-Blockchain Mining Economies**: for any positive
coin revenues, positive heterogeneous miner unit costs, substitution parameters $\rho_i \in
(0, 1]$, positive miner budget capacities, and strictly positive initial spending $b^0 > 0$, the
`PR-QCES` trajectory converges in `Metric.infDist` to the set of market equilibrium spendings of
the blockchain mining economy. -/
theorem tendsto_infDist_prTrajectory_miningEconomy
    [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {vCoin : κ → ℝ} (hvCoin : ∀ k, 0 < vCoin k) {c : ι → κ → ℝ} (hc : ∀ i k, 0 < c i k)
    {ρ : ι → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1)
    {K : ι → ℝ} (hK : ∀ i, 0 < K i) {b0 : ι → κ → ℝ} (hb0 : ∀ i k, 0 < b0 i k) :
    Filter.Tendsto
      (fun t ↦ Metric.infDist (prTrajectory (economyValuation vCoin c ρ) ρ K b0 t)
        {bStar | IsMarketEquilibriumSpending (economyValuation vCoin c ρ) ρ K bStar})
      Filter.atTop (nhds 0) :=
  tendsto_infDist_prTrajectory_marketEquilibrium (economyValuation_pos hvCoin hc ρ)
    hρ_pos hρ_le hK hb0

/-! ### 4. Joint Intended-Domain Non-Vacuity on a Two-Miner, Three-Coin Economy -/

/-- Joint intended-domain non-vacuity witness on a concrete two-miner, three-coin blockchain mining
economy with distinct positive coin revenues, pairwise-distinct positive miner unit costs,
heterogeneous substitution parameters $\rho = (1/2, 1)$, distinct positive capacities, and a
strictly positive initial spending matrix outside `shmyrevDomain`: all hypotheses hold jointly, the
trajectory enters `shmyrevInterior` at $t = 1$, a market equilibrium exists, and `prTrajectory`
converges in `Metric.infDist` to the set of market equilibrium spendings. -/
theorem miningEconomy_twoMiner_threeCoin_nonvacuous :
    ∃ (vCoin : Fin 3 → ℝ) (c : Fin 2 → Fin 3 → ℝ) (ρ K : Fin 2 → ℝ) (b0 : Fin 2 → Fin 3 → ℝ),
      (∀ k, 0 < vCoin k) ∧ Function.Injective vCoin ∧
      (∀ i k, 0 < c i k) ∧ Function.Injective (Function.uncurry c) ∧
      ρ 0 = 1 / 2 ∧ ρ 1 = 1 ∧ (∀ i, 0 < K i) ∧ K 0 ≠ K 1 ∧
      (∀ i k, 0 < b0 i k) ∧ b0 ∉ shmyrevDomain K ∧
      (∀ t ≥ 1, prTrajectory (economyValuation vCoin c ρ) ρ K b0 t ∈ shmyrevInterior K) ∧
      (∃ bStar, IsMarketEquilibriumSpending (economyValuation vCoin c ρ) ρ K bStar) ∧
      Filter.Tendsto
        (fun t ↦ Metric.infDist (prTrajectory (economyValuation vCoin c ρ) ρ K b0 t)
          {bStar | IsMarketEquilibriumSpending (economyValuation vCoin c ρ) ρ K bStar})
        Filter.atTop (nhds 0) := by
  let vCoin : Fin 3 → ℝ := ![120, 80, 50]
  let c : Fin 2 → Fin 3 → ℝ := ![![2, 4, 5], ![3, 6, 7]]
  let ρ : Fin 2 → ℝ := ![1 / 2, 1]
  let K : Fin 2 → ℝ := ![100, 150]
  let b0 : Fin 2 → Fin 3 → ℝ := ![![60, 50, 40], ![20, 30, 10]]
  have hvCoin : ∀ k : Fin 3, 0 < vCoin k := fun k ↦ by fin_cases k <;> norm_num [vCoin]
  have hvCoin_inj : Function.Injective vCoin := fun k₁ k₂ h ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> simp [vCoin] at h ⊢
  have hc : ∀ (i : Fin 2) (k : Fin 3), 0 < c i k := fun i k ↦ by
    fin_cases i <;> fin_cases k <;> norm_num [c]
  have hc_inj : Function.Injective (Function.uncurry c) := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
    fin_cases i₁ <;> fin_cases k₁ <;> fin_cases i₂ <;> fin_cases k₂ <;>
      simp [Function.uncurry, c] at h ⊢
  have hρ_pos : ∀ i : Fin 2, 0 < ρ i := fun i ↦ by fin_cases i <;> norm_num [ρ]
  have hρ_le : ∀ i : Fin 2, ρ i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [ρ]
  have hK : ∀ i : Fin 2, 0 < K i := fun i ↦ by fin_cases i <;> norm_num [K]
  have hb0 : ∀ (i : Fin 2) (k : Fin 3), 0 < b0 i k := fun i k ↦ by
    fin_cases i <;> fin_cases k <;> norm_num [b0]
  have hb0_not_dom : b0 ∉ shmyrevDomain K := fun hmem ↦ by
    have h0 := ((mem_shmyrevDomain_iff.mp hmem) 0).2
    rw [totalSpent_def, Fin.sum_univ_three] at h0; norm_num [b0, K] at h0
  have hvEcon := economyValuation_pos hvCoin hc ρ
  exact ⟨vCoin, c, ρ, K, b0, hvCoin, hvCoin_inj, hc, hc_inj, rfl, by norm_num [ρ], hK,
    by norm_num [K], hb0, hb0_not_dom,
    fun _ ht ↦ prTrajectory_mem_shmyrevInterior_of_pos hvEcon ρ hK hb0 ht,
    exists_isMarketEquilibriumSpending hvEcon hρ_pos hρ_le hK,
    tendsto_infDist_prTrajectory_miningEconomy hvCoin hc hρ_pos hρ_le hK hb0⟩

end Papers.arxiv_2106_12332
