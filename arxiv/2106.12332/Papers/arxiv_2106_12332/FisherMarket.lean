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

public import PaperLib.Optimization.FirstOrder.BregmanMirrorDescent
public import PaperLib.Optimization.FirstOrder.EntropicMirror
public import Papers.arxiv_2106_12332.Defs

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Multi-Blockchain Quasi-CES Fisher Markets and Shmyrev Convex Programs

Definitions and foundational API for the multi-blockchain mining economy and quasi-CES Fisher
market model of `arXiv:2106.12332v1` (*From Griefing to Stability in Blockchain Mining Economies*
by Yun Kuen Cheung, Stefanos Leonardos, Georgios Piliouras, and Shyam Sridhar):

- Multi-blockchain strategic payoffs (`multiCoinStrategicPayoff`), spending rates
  (`minerCoinRate`), and quasi-linear / quasi-CES spending utilities (`quasiLinearSpendingPayoff`,
  `quasiCESPayoff`).
- Fisher-market prices, budgets, feasible spending domains, buyer payoffs, and market equilibrium
  spendings (`marketPrice`, `totalSpent`, `unspentBudget`, `buyerBudgetSet`, `shmyrevDomain`,
  `shmyrevInterior`, `fisherBuyerPayoff`, `economyValuation`, `IsMarketEquilibriumSpending`).
- Objective function `shmyrevObj` of the Shmyrev convex program `SH-QCES` (with global continuity
  and exact log-product expansion on the positive orthant), vector and weighted Kullback-Leibler
  divergences (`vecKLDiv`, `weightedKLDiv`) built on `Optimization.klDivergenceScalar`,
  two-sided $L$-Bregman convexity and mirror descent (`IsLBregmanConvexOn`,
  `IsMirrorDescentStep`), Proportional Response `PR-QCES` dynamics (`prStep`, `prTrajectory`),
  and empirical profitability ratios (`dailyUnitHashCost`, `profitabilityRatio`,
  `propProfitabilityRatio`).

## Main declarations

- `Papers.arxiv_2106_12332.multiCoinStrategicPayoff`,
  `Papers.arxiv_2106_12332.quasiLinearSpendingPayoff`,
  `Papers.arxiv_2106_12332.quasiCESPayoff`
- `Papers.arxiv_2106_12332.shmyrevDomain`, `Papers.arxiv_2106_12332.shmyrevInterior`,
  `Papers.arxiv_2106_12332.fisherBuyerPayoff`,
  `Papers.arxiv_2106_12332.IsMarketEquilibriumSpending`,
  `Papers.arxiv_2106_12332.shmyrevObj`, `Papers.arxiv_2106_12332.continuous_shmyrevObj`,
  `Papers.arxiv_2106_12332.shmyrevObj_eq_expanded_of_pos`
- `Papers.arxiv_2106_12332.vecKLDiv`, `Papers.arxiv_2106_12332.weightedKLDiv`,
  `Papers.arxiv_2106_12332.IsLBregmanConvexOn`,
  `Papers.arxiv_2106_12332.IsMirrorDescentStep`
- `Papers.arxiv_2106_12332.prStep`, `Papers.arxiv_2106_12332.prTrajectory`,
  `Papers.arxiv_2106_12332.profitabilityRatio`,
  `Papers.arxiv_2106_12332.propProfitabilityRatio`

## Source correspondence

- `Griefing_arxiv.tex`, `arXiv:2106.12332v1`:
  - `\label{eq:multiplex}`, `\label{eq:ces}`: `coinTotalAlloc`,
    `multiCoinStrategicPayoff`, `minerCoinRate`, `quasiLinearSpendingPayoff`, `quasiCESPayoff`.
  - `\label{eq:proportional}`, `\label{alg:proportional}`: `economyValuation`,
    `prGrossCoinUtility`, `prGrossUtility`, `prThreshold`, `prStep`, `prTrajectory`.
  - `\label{def:ppr}`, `\label{eq:pprk}`: `dailyUnitHashCost`,
    `profitabilityRatio`, `propProfitabilityRatio`.
  - `\label{app:proportional}`, `\label{alg:md}`:
    `marketPrice`, `totalSpent`, `unspentBudget`, `buyerBudgetSet`, `shmyrevDomain`,
    `shmyrevInterior`, `fisherBuyerPayoff`, `IsMarketEquilibriumSpending`, `shmyrevObj`,
    `vecKLDiv`, `weightedKLDiv`, `IsLBregmanConvexOn`, `IsMirrorDescentStep`.

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2106_12332

variable {ι κ α : Type*}

private lemma cont_finset_sum {X β : Type*} [TopologicalSpace X] {s : Finset β}
    {f : β → X → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have ha_cont := hf a (Finset.mem_insert_self a s)
    have hs_cont := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    have h_eq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x
      exact Finset.sum_insert ha
    rw [h_eq]
    exact Continuous.add ha_cont hs_cont

/-- Aggregate physical mining resource $X_k = \sum_{i \in \iota} x_{ik}$ on blockchain $k$. -/
def coinTotalAlloc [Fintype ι] (x : ι → κ → ℝ) (k : κ) : ℝ := ∑ i, x i k

theorem coinTotalAlloc_def [Fintype ι] (x : ι → κ → ℝ) (k : κ) :
    coinTotalAlloc x k = ∑ i, x i k := by rfl

/-- Multi-blockchain strategic quasi-linear payoff $\sum_k \frac{x_{ik}}{X_k} v_k -
\sum_k c_{ik} x_{ik}$. -/
noncomputable def multiCoinStrategicPayoff [Fintype ι] [Fintype κ]
    (v : κ → ℝ) (c : ι → κ → ℝ) (i : ι) (x : ι → κ → ℝ) : ℝ :=
  (∑ k, x i k / coinTotalAlloc x k * v k) - ∑ k, c i k * x i k

theorem multiCoinStrategicPayoff_def [Fintype ι] [Fintype κ]
    (v : κ → ℝ) (c : ι → κ → ℝ) (i : ι) (x : ι → κ → ℝ) :
    multiCoinStrategicPayoff v c i x =
      (∑ k, x i k / coinTotalAlloc x k * v k) - ∑ k, c i k * x i k := by rfl

/-- Revenue-per-unit-spending rate $v_{ik} = \frac{v_k}{X_k c_{ik}}$ for miner $i$ on coin $k$. -/
noncomputable def minerCoinRate [Fintype ι]
    (v : κ → ℝ) (c : ι → κ → ℝ) (x : ι → κ → ℝ) (i : ι) (k : κ) : ℝ :=
  v k / (coinTotalAlloc x k * c i k)

theorem minerCoinRate_def [Fintype ι]
    (v : κ → ℝ) (c : ι → κ → ℝ) (x : ι → κ → ℝ) (i : ι) (k : κ) :
    minerCoinRate v c x i k = v k / (coinTotalAlloc x k * c i k) := by rfl

/-- Quasi-linear spending utility $\sum_k v_{ik} b_{ik} - \sum_k b_{ik}$ at fixed return rates. -/
def quasiLinearSpendingPayoff [Fintype κ] (rate b : κ → ℝ) : ℝ :=
  (∑ k, rate k * b k) - ∑ k, b k

theorem quasiLinearSpendingPayoff_def [Fintype κ] (rate b : κ → ℝ) :
    quasiLinearSpendingPayoff rate b = (∑ k, rate k * b k) - ∑ k, b k := by rfl

/-- Quasi-CES spending utility $(\sum_k (v_{ik} b_{ik})^\rho)^{1/\rho} - \sum_k b_{ik}$ at fixed
return rates and substitution parameter $\rho$. -/
noncomputable def quasiCESPayoff [Fintype κ] (rate : κ → ℝ) (ρ : ℝ) (b : κ → ℝ) : ℝ :=
  (∑ k, (rate k * b k) ^ ρ) ^ (1 / ρ) - ∑ k, b k

theorem quasiCESPayoff_def [Fintype κ] (rate : κ → ℝ) (ρ : ℝ) (b : κ → ℝ) :
    quasiCESPayoff rate ρ b = (∑ k, (rate k * b k) ^ ρ) ^ (1 / ρ) - ∑ k, b k := by rfl

/-- Aggregate market price (total spending) $p_j = \sum_{i \in \iota} b_{ij}$ on good/coin $j$. -/
def marketPrice [Fintype ι] (b : ι → κ → ℝ) (j : κ) : ℝ := ∑ i, b i j

theorem marketPrice_def [Fintype ι] (b : ι → κ → ℝ) (j : κ) :
    marketPrice b j = ∑ i, b i j := by rfl

/-- Total invested spending $q_i = \sum_{j \in \kappa} b_{ij}$ of buyer/miner $i$. -/
def totalSpent [Fintype κ] (b : ι → κ → ℝ) (i : ι) : ℝ := ∑ j, b i j

theorem totalSpent_def [Fintype κ] (b : ι → κ → ℝ) (i : ι) :
    totalSpent b i = ∑ j, b i j := by rfl

/-- Unspent budget $w_i = K_i - \sum_{j \in \kappa} b_{ij}$ of buyer/miner $i$. -/
def unspentBudget [Fintype κ] (K : ι → ℝ) (b : ι → κ → ℝ) (i : ι) : ℝ :=
  K i - totalSpent b i

theorem unspentBudget_def [Fintype κ] (K : ι → ℝ) (b : ι → κ → ℝ) (i : ι) :
    unspentBudget K b i = K i - totalSpent b i := by rfl

/-- Single-buyer feasible spending simplex $\{b_i \ge 0 \mid \sum_j b_{ij} \le K_i\}$. -/
def buyerBudgetSet [Fintype κ] (Ki : ℝ) : Set (κ → ℝ) :=
  {bi | (∀ j, 0 ≤ bi j) ∧ (∑ j, bi j) ≤ Ki}

theorem buyerBudgetSet_def [Fintype κ] (Ki : ℝ) :
    buyerBudgetSet (κ := κ) Ki = {bi | (∀ j, 0 ≤ bi j) ∧ (∑ j, bi j) ≤ Ki} := by rfl

@[simp]
theorem mem_buyerBudgetSet_iff [Fintype κ] {Ki : ℝ} {bi : κ → ℝ} :
    bi ∈ buyerBudgetSet Ki ↔ (∀ j, 0 ≤ bi j) ∧ (∑ j, bi j) ≤ Ki := by rfl

/-- Feasible spending domain $C = \{b \ge 0 \mid \forall i, \sum_j b_{ij} \le K_i\}$ of the
Shmyrev convex program `SH-QCES`. -/
def shmyrevDomain [Fintype κ] (K : ι → ℝ) : Set (ι → κ → ℝ) :=
  {b | ∀ i, b i ∈ buyerBudgetSet (K i)}

theorem shmyrevDomain_def [Fintype κ] (K : ι → ℝ) :
    shmyrevDomain (κ := κ) K = {b | ∀ i, b i ∈ buyerBudgetSet (K i)} := by rfl

@[simp]
theorem mem_shmyrevDomain_iff [Fintype κ] {K : ι → ℝ} {b : ι → κ → ℝ} :
    b ∈ shmyrevDomain K ↔ ∀ i, (∀ j, 0 ≤ b i j) ∧ totalSpent b i ≤ K i := by
  simp [shmyrevDomain, totalSpent]

/-- Positive-spending subset $\{b \in C \mid \forall i, j,\ 0 < b_{ij}\}$ of the Shmyrev domain. -/
def shmyrevInterior [Fintype κ] (K : ι → ℝ) : Set (ι → κ → ℝ) :=
  {b ∈ shmyrevDomain K | ∀ i j, 0 < b i j}

theorem shmyrevInterior_def [Fintype κ] (K : ι → ℝ) :
    shmyrevInterior (κ := κ) K = {b ∈ shmyrevDomain K | ∀ i j, 0 < b i j} := by rfl

@[simp]
theorem mem_shmyrevInterior_iff [Fintype κ] {K : ι → ℝ} {b : ι → κ → ℝ} :
    b ∈ shmyrevInterior K ↔ b ∈ shmyrevDomain K ∧ ∀ i j, 0 < b i j := by rfl

/-- Fisher-market quasi-CES buyer payoff $(\sum_j v_{ij} (b_{ij} / p_j)^{\rho_i})^{1/\rho_i} -
\sum_j b_{ij}$ evaluated at price vector $p$. -/
noncomputable def fisherBuyerPayoff [Fintype κ]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) (p : κ → ℝ) (i : ι) (bi : κ → ℝ) : ℝ :=
  (∑ j, v i j * (bi j / p j) ^ (ρ i)) ^ (1 / ρ i) - ∑ j, bi j

theorem fisherBuyerPayoff_def [Fintype κ]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) (p : κ → ℝ) (i : ι) (bi : κ → ℝ) :
    fisherBuyerPayoff v ρ p i bi =
      (∑ j, v i j * (bi j / p j) ^ (ρ i)) ^ (1 / ρ i) - ∑ j, bi j := by rfl

/-- Fisher-market valuation weights $v_{ik}^{\mathrm{FM}} = (v_k / c_{ik})^{\rho_i}$ induced by
coin revenues $v_k$ and miner unit costs $c_{ik}$. -/
noncomputable def economyValuation
    (vCoin : κ → ℝ) (c : ι → κ → ℝ) (ρ : ι → ℝ) (i : ι) (k : κ) : ℝ :=
  (vCoin k / c i k) ^ (ρ i)

theorem economyValuation_def
    (vCoin : κ → ℝ) (c : ι → κ → ℝ) (ρ : ι → ℝ) (i : ι) (k : κ) :
    economyValuation vCoin c ρ i k = (vCoin k / c i k) ^ (ρ i) := by rfl

/-- Market equilibrium spending of a quasi-CES Fisher market: a feasible spending profile $b \in C$
inducing strictly positive market prices $p_j = \sum_i b_{ij} > 0$ such that each buyer $i$'s
spending vector $b_i$ maximizes `fisherBuyerPayoff` over `buyerBudgetSet (K i)` at prices $p$. -/
def IsMarketEquilibriumSpending [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) (b : ι → κ → ℝ) : Prop :=
  b ∈ shmyrevDomain K ∧
    (∀ j, 0 < marketPrice b j) ∧
      ∀ i, ∀ bi' ∈ buyerBudgetSet (K i),
        fisherBuyerPayoff v ρ (marketPrice b) i bi' ≤
          fisherBuyerPayoff v ρ (marketPrice b) i (b i)

theorem isMarketEquilibriumSpending_def [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) (b : ι → κ → ℝ) :
    IsMarketEquilibriumSpending v ρ K b =
      (b ∈ shmyrevDomain K ∧
        (∀ j, 0 < marketPrice b j) ∧
          ∀ i, ∀ bi' ∈ buyerBudgetSet (K i),
            fisherBuyerPayoff v ρ (marketPrice b) i bi' ≤
              fisherBuyerPayoff v ρ (marketPrice b) i (b i)) := by rfl

theorem isMarketEquilibriumSpending_iff [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} {ρ K : ι → ℝ} {b : ι → κ → ℝ} :
    IsMarketEquilibriumSpending v ρ K b ↔
      b ∈ shmyrevDomain K ∧
        (∀ j, 0 < marketPrice b j) ∧
          ∀ i, ∀ bi' ∈ buyerBudgetSet (K i),
            fisherBuyerPayoff v ρ (marketPrice b) i bi' ≤
              fisherBuyerPayoff v ρ (marketPrice b) i (b i) := by rfl

/-- Objective function $F(b, w, p)$ of the Shmyrev convex program `SH-QCES` expressed on reduced
spending variables $b$ with $p_j = \sum_i b_{ij}$ and $K_i - w_i = \sum_j b_{ij}$, using
continuous $u \mapsto u \ln u$ extensions at $0$. -/
noncomputable def shmyrevObj [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) (b : ι → κ → ℝ) : ℝ :=
  (∑ i, ∑ j,
      (-(1 / ρ i) * b i j * Real.log (v i j) +
        ((1 - ρ i) / ρ i) * (b i j * Real.log (b i j)))) +
    (∑ j, marketPrice b j * Real.log (marketPrice b j)) +
    ∑ i, (unspentBudget K b i +
      ((ρ i - 1) / ρ i) * (totalSpent b i * Real.log (totalSpent b i)))

theorem shmyrevObj_def [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) (b : ι → κ → ℝ) :
    shmyrevObj v ρ K b =
      (∑ i, ∑ j,
          (-(1 / ρ i) * b i j * Real.log (v i j) +
            ((1 - ρ i) / ρ i) * (b i j * Real.log (b i j)))) +
        (∑ j, marketPrice b j * Real.log (marketPrice b j)) +
        ∑ i, (unspentBudget K b i +
          ((ρ i - 1) / ρ i) * (totalSpent b i * Real.log (totalSpent b i))) := by rfl

/-- Global continuity of `shmyrevObj` on $\mathbb{R}^{\iota \times \kappa}$ via
`Real.continuous_mul_log`. -/
theorem continuous_shmyrevObj [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) : Continuous (shmyrevObj v ρ K) := by
  unfold shmyrevObj marketPrice unspentBudget totalSpent
  have hcoord : ∀ (i : ι) (j : κ), Continuous fun b : ι → κ → ℝ ↦ b i j :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  refine ((cont_finset_sum fun i _ ↦ cont_finset_sum fun j _ ↦ ?_).add
    (cont_finset_sum fun j _ ↦ ?_)).add (cont_finset_sum fun i _ ↦ ?_)
  · exact ((continuous_const.mul (hcoord i j)).mul continuous_const).add
      (continuous_const.mul (Real.continuous_mul_log.comp (hcoord i j)))
  · exact Real.continuous_mul_log.comp (cont_finset_sum fun i _ ↦ hcoord i j)
  · have htot : Continuous fun b : ι → κ → ℝ ↦ ∑ j, b i j :=
      cont_finset_sum fun j _ ↦ hcoord i j
    exact (continuous_const.sub htot).add
      (continuous_const.mul (Real.continuous_mul_log.comp htot))

/-- Agreement of `shmyrevObj` with the unreduced `(b, w, p)` log-product expression whenever all
valuations and spendings are strictly positive. -/
theorem shmyrevObj_eq_expanded_of_pos [Fintype ι] [Fintype κ]
    {v : ι → κ → ℝ} (hv : ∀ i j, 0 < v i j) (ρ K : ι → ℝ)
    {b : ι → κ → ℝ} (hb : ∀ i j, 0 < b i j) :
    shmyrevObj v ρ K b =
      -(∑ i, (1 / ρ i) * ∑ j, b i j * Real.log (v i j * (b i j) ^ (ρ i - 1))) +
        (∑ j, marketPrice b j * Real.log (marketPrice b j)) +
        ∑ i, (unspentBudget K b i +
          ((ρ i - 1) / ρ i) *
            ((K i - unspentBudget K b i) * Real.log (K i - unspentBudget K b i))) := by
  have h1 :
      (∑ i, ∑ j,
          (-(1 / ρ i) * b i j * Real.log (v i j) +
            ((1 - ρ i) / ρ i) * (b i j * Real.log (b i j)))) =
        -(∑ i, (1 / ρ i) * ∑ j, b i j * Real.log (v i j * (b i j) ^ (ρ i - 1))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrpow_pos : 0 < (b i j) ^ (ρ i - 1) := Real.rpow_pos_of_pos (hb i j) (ρ i - 1)
    rw [Real.log_mul (hv i j).ne' hrpow_pos.ne', Real.log_rpow (hb i j)]
    ring
  have h3 :
      (∑ i, (unspentBudget K b i +
          ((ρ i - 1) / ρ i) * (totalSpent b i * Real.log (totalSpent b i)))) =
        ∑ i, (unspentBudget K b i +
          ((ρ i - 1) / ρ i) *
            ((K i - unspentBudget K b i) * Real.log (K i - unspentBudget K b i))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : K i - unspentBudget K b i = totalSpent b i := by
      rw [unspentBudget]; ring
    rw [hsub]
  rw [shmyrevObj, h1, h3]

/-- Unnormalized vector Kullback-Leibler divergence $\mathrm{KL}(a \| b) =
\sum_k (a_k \ln(a_k / b_k) - a_k + b_k)$ built from canonical
`Optimization.klDivergenceScalar`. -/
noncomputable def vecKLDiv [Fintype α] (a b : α → ℝ) : ℝ :=
  ∑ k, Optimization.klDivergenceScalar (a k) (b k)

theorem vecKLDiv_def [Fintype α] (a b : α → ℝ) :
    vecKLDiv a b = ∑ k, Optimization.klDivergenceScalar (a k) (b k) := by rfl

@[simp]
theorem vecKLDiv_self [Fintype α] (a : α → ℝ) : vecKLDiv a a = 0 := by
  simp [vecKLDiv, Optimization.klDivergenceScalar_self]

theorem vecKLDiv_nonneg [Fintype α] {a b : α → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 < b k) : 0 ≤ vecKLDiv a b :=
  Finset.sum_nonneg fun k _ ↦ Optimization.klDivergenceScalar_nonneg (ha k) (hb k)

theorem vecKLDiv_eq_zero_iff [Fintype α] {a b : α → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 < b k) : vecKLDiv a b = 0 ↔ a = b := by
  rw [vecKLDiv, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    Optimization.klDivergenceScalar_nonneg (ha k) (hb k)]
  constructor
  · intro h
    ext k
    exact ((Optimization.klDivergenceScalar_eq_zero_iff (ha k) (hb k)).mp
      (h k (Finset.mem_univ k))).symm
  · rintro rfl k _
    exact Optimization.klDivergenceScalar_self (a k)

/-- Inverse-$\rho$ weighted Kullback-Leibler divergence $\sum_i \frac{1}{\rho_i}
\mathrm{KL}(b'_i \| b_i)$ governing mirror descent on `SH-QCES`. -/
noncomputable def weightedKLDiv [Fintype ι] [Fintype κ]
    (ρ : ι → ℝ) (b' b : ι → κ → ℝ) : ℝ :=
  ∑ i, (1 / ρ i) * vecKLDiv (b' i) (b i)

theorem weightedKLDiv_def [Fintype ι] [Fintype κ]
    (ρ : ι → ℝ) (b' b : ι → κ → ℝ) :
    weightedKLDiv ρ b' b = ∑ i, (1 / ρ i) * vecKLDiv (b' i) (b i) := by rfl

@[simp]
theorem weightedKLDiv_self [Fintype ι] [Fintype κ] (ρ : ι → ℝ) (b : ι → κ → ℝ) :
    weightedKLDiv ρ b b = 0 := by
  simp [weightedKLDiv]

theorem weightedKLDiv_nonneg [Fintype ι] [Fintype κ] {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i)
    {b' b : ι → κ → ℝ} (hb' : ∀ i j, 0 ≤ b' i j) (hb : ∀ i j, 0 < b i j) :
    0 ≤ weightedKLDiv ρ b' b :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (one_div_nonneg.mpr (hρ i).le) (vecKLDiv_nonneg (hb' i) (hb i))

/-- Two-sided $L$-Bregman convexity of a function $f$ on domain $C$ relative to interior subset
$U \subseteq C$, linear gradient family $df$, and divergence $d$:
$f(a) + \langle \nabla f(a), b - a \rangle \le f(b) \le
f(a) + \langle \nabla f(a), b - a \rangle + L \cdot d(b, a)$ for all $b \in C$ and $a \in U$. -/
public abbrev IsLBregmanConvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C U : Set E) (L : ℝ) (d : E → E → ℝ) (f : E → ℝ) (df : E → E →ₗ[ℝ] ℝ) : Prop :=
  Optimization.IsLBregmanConvexOn C U L d f df

theorem isLBregmanConvexOn_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C U : Set E) (L : ℝ) (d : E → E → ℝ) (f : E → ℝ) (df : E → E →ₗ[ℝ] ℝ) :
    IsLBregmanConvexOn C U L d f df =
      (∀ b ∈ C, ∀ a ∈ U,
        f a + df a (b - a) ≤ f b ∧ f b ≤ f a + df a (b - a) + L * d b a) :=
  Optimization.isLBregmanConvexOn_def C U L d f df

theorem isLBregmanConvexOn_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C U : Set E} {L : ℝ} {d : E → E → ℝ} {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ} :
    IsLBregmanConvexOn C U L d f df ↔
      ∀ b ∈ C, ∀ a ∈ U,
        f a + df a (b - a) ≤ f b ∧ f b ≤ f a + df a (b - a) + L * d b a :=
  Optimization.isLBregmanConvexOn_iff

/-- Single-step optimality relation $b^{t+1} \in \arg\min_{b \in C} \{\langle \nabla f(b^t),
b - b^t \rangle + d_h(b, b^t) / \Gamma\}$ of Mirror Descent (`alg:md`). -/
public abbrev IsMirrorDescentStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Set E) (γ : ℝ) (d : E → E → ℝ) (df : E → E →ₗ[ℝ] ℝ) (bt btNext : E) : Prop :=
  Optimization.IsMirrorDescentStep C γ d df bt btNext

theorem isMirrorDescentStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Set E) (γ : ℝ) (d : E → E → ℝ) (df : E → E →ₗ[ℝ] ℝ) (bt btNext : E) :
    IsMirrorDescentStep C γ d df bt btNext =
      (btNext ∈ C ∧
        ∀ b ∈ C, df bt (btNext - bt) + d btNext bt / γ ≤ df bt (b - bt) + d b bt / γ) :=
  Optimization.isMirrorDescentStep_def C γ d df bt btNext

theorem isMirrorDescentStep_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {γ : ℝ} {d : E → E → ℝ} {df : E → E →ₗ[ℝ] ℝ} {bt btNext : E} :
    IsMirrorDescentStep C γ d df bt btNext ↔
      btNext ∈ C ∧
        ∀ b ∈ C, df bt (btNext - bt) + d btNext bt / γ ≤ df bt (b - bt) + d b bt / γ :=
  Optimization.isMirrorDescentStep_iff

/-- Gross coin utility $u_{ik}(t) = v_{ik} (b_{ik} / p_k)^{\rho_i}$ before subtracting costs. -/
noncomputable def prGrossCoinUtility [Fintype ι]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) (b : ι → κ → ℝ) (i : ι) (k : κ) : ℝ :=
  v i k * (b i k / marketPrice b k) ^ (ρ i)

theorem prGrossCoinUtility_def [Fintype ι]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) (b : ι → κ → ℝ) (i : ι) (k : κ) :
    prGrossCoinUtility v ρ b i k = v i k * (b i k / marketPrice b k) ^ (ρ i) := by rfl

/-- Aggregate gross utility $u_i(t) = \sum_{k \in \kappa} u_{ik}(t)$ of buyer/miner $i$. -/
noncomputable def prGrossUtility [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) (b : ι → κ → ℝ) (i : ι) : ℝ :=
  ∑ k, prGrossCoinUtility v ρ b i k

theorem prGrossUtility_def [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) (b : ι → κ → ℝ) (i : ι) :
    prGrossUtility v ρ b i = ∑ k, prGrossCoinUtility v ρ b i k := by rfl

/-- Caution threshold $\tilde{K}_i(t) = K_i (K_i - w_i(t))^{\rho_i - 1} =
K_i (\sum_k b_{ik}(t))^{\rho_i - 1}$ in Proportional Response dynamics. -/
noncomputable def prThreshold [Fintype κ]
    (ρ K : ι → ℝ) (b : ι → κ → ℝ) (i : ι) : ℝ :=
  K i * totalSpent b i ^ (ρ i - 1)

theorem prThreshold_def [Fintype κ] (ρ K : ι → ℝ) (b : ι → κ → ℝ) (i : ι) :
    prThreshold ρ K b i = K i * totalSpent b i ^ (ρ i - 1) := by rfl

/-- Proportional Response (`PR-QCES`) spending update
$b_{ik}(t+1) = K_i \frac{u_{ik}(t)}{\max\{u_i(t), \tilde{K}_i(t)\}}$. -/
noncomputable def prStep [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) (b : ι → κ → ℝ) (i : ι) (k : κ) : ℝ :=
  K i * prGrossCoinUtility v ρ b i k / max (prGrossUtility v ρ b i) (prThreshold ρ K b i)

theorem prStep_def [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) (b : ι → κ → ℝ) (i : ι) (k : κ) :
    prStep v ρ K b i k =
      K i * prGrossCoinUtility v ρ b i k /
        max (prGrossUtility v ρ b i) (prThreshold ρ K b i) := by rfl

/-- Discrete-time trajectory $t \mapsto b(t)$ generated by iterating `prStep` from $b^0$. -/
noncomputable def prTrajectory [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) (b0 : ι → κ → ℝ) : ℕ → ι → κ → ℝ
  | 0 => b0
  | t + 1 => prStep v ρ K (prTrajectory v ρ K b0 t)

@[simp]
theorem prTrajectory_zero [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) (b0 : ι → κ → ℝ) :
    prTrajectory v ρ K b0 0 = b0 := by rfl

@[simp]
theorem prTrajectory_succ [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) (b0 : ι → κ → ℝ) (t : ℕ) :
    prTrajectory v ρ K b0 (t + 1) = prStep v ρ K (prTrajectory v ρ K b0 t) := by rfl

/-- Estimated daily cost to produce one unit of hashrate from hardware price $P$, lifespan $L_s$
(in years), hashrate $H_s$, power draw $W$ (in Watts), and electricity price $c_{\mathrm{kWh}}$. -/
noncomputable def dailyUnitHashCost (P Ls Hs W cKwh : ℝ) : ℝ :=
  P / (365 * Ls * Hs) + ((W / 1000) * cKwh * 24) / Hs

theorem dailyUnitHashCost_def (P Ls Hs W cKwh : ℝ) :
    dailyUnitHashCost P Ls Hs W cKwh =
      P / (365 * Ls * Hs) + ((W / 1000) * cKwh * 24) / Hs := by rfl

/-- Coin profitability ratio $\mathrm{PFR}_k = v_k / b_k$ of aggregate network revenue over
aggregate network spending. -/
noncomputable def profitabilityRatio (v b : κ → ℝ) (k : κ) : ℝ := v k / b k

theorem profitabilityRatio_def (v b : κ → ℝ) (k : κ) :
    profitabilityRatio v b k = v k / b k := by rfl

/-- Normalized proportional profitability ratio
$\mathrm{PPR}_k = \frac{\mathrm{PFR}_k}{\sum_{j \in \kappa} \mathrm{PFR}_j}$. -/
noncomputable def propProfitabilityRatio [Fintype κ] (v b : κ → ℝ) (k : κ) : ℝ :=
  profitabilityRatio v b k / ∑ j, profitabilityRatio v b j

theorem propProfitabilityRatio_def [Fintype κ] (v b : κ → ℝ) (k : κ) :
    propProfitabilityRatio v b k =
      profitabilityRatio v b k / ∑ j, profitabilityRatio v b j := by rfl

end Papers.arxiv_2106_12332
