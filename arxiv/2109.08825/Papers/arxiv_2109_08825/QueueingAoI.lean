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

public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2109_08825.Defs
public import TauCeti.Probability.Distributions.Geometric.Basic

import Mathlib.Data.Nat.Nth
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.PathLaw.Basic
import TauCeti.Probability.StrongLaw

/-!
# Conditional Queueing Analysis of Buffer Activity and Definition 1 Equivalence (Lemma 3)

This module formalizes the discrete-time Geo/Geo/1/2 LCFS-R queueing dynamics and buffer-activity
stationarity from `arXiv:2109.08825v1`:

1. **Lemma 3 (`lma:Cndt_ActProb`)**: stochasticity and unichain structure of
   `bufferNonEmptyMatrix`, uniqueness of its stationary distribution `bufferActiveProb`,
   Cesàro matrix convergence, almost-sure and expected visit-frequency convergence under
   `markovChainLaw`, and the exact coupling bridge to `lcfsrStep` and `lcfsrTrajectory`.
2. **Definition 1 (`Section II.C`, eq. (1))**: explicit tracking of buffered and latest
   delivered packet generation times `lcfsrGenState`, `lcfsrLatestDelivGen`, proving
   `lcfsrAge arr tx (0, none) t = (t : ℝ) - lcfsrLatestDelivGen arr tx t` and the
   one-slot AoI reset recurrence `Δ(t + 1) = Δ(t) + 1` or `t - G_0(t) + 1`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2109_08825.slotMeasure`,
  `Papers.arxiv_2109_08825.lcfsrPreTxState`,
  `Papers.arxiv_2109_08825.lcfsrDelivSlot`,
  `Papers.arxiv_2109_08825.bufferNonEmptyKernel`.
* `Papers.arxiv_2109_08825.isStochasticMatrix_bufferNonEmptyMatrix`,
  `Papers.arxiv_2109_08825.isUnichain_bufferNonEmptyMatrix`,
  `Papers.arxiv_2109_08825.stationary_bufferNonEmptyMatrix`,
  `Papers.arxiv_2109_08825.ae_tendsto_lcfsrPreTxActiveFrac`,
  `Papers.arxiv_2109_08825.tendsto_integral_lcfsrPreTxActiveFrac`.
* `Papers.arxiv_2109_08825.lcfsrGenStep`,
  `Papers.arxiv_2109_08825.lcfsrGenState`,
  `Papers.arxiv_2109_08825.lcfsrLatestDelivGen`,
  `Papers.arxiv_2109_08825.lcfsrAge_eq_sub_latestDelivGen`,
  `Papers.arxiv_2109_08825.lcfsrAge_succ_eq_ite`.

## Source correspondence

* `AoI_RAN_TWC_v3.tex`:
  - Section II.C, Definition 1 and age evolution (lines 251–272).
  - Lemma 3 and Appendix C (lines 375–382, 925–946).

## Formalization Notes

None for the queueing buffer-activity and Definition 1 results in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08825

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Single-slot Bernoulli product law and queue observables -/

/-- Joint single-slot distribution of `(arr, tx)` with arrival probability `xi` and
transmission-success probability `q` (clamped to `[0, 1]`). -/
def slotMeasure (xi q : ℝ) : Measure (Bool × Bool) :=
  (ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one xi)).prod
    (ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one q))

/-- Defining equation for `slotMeasure`. -/
theorem slotMeasure_def (xi q : ℝ) :
    slotMeasure xi q =
      (ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one xi)).prod
        (ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one q)) :=
  (rfl)

/-- `slotMeasure xi q` is a probability measure for all real parameters `xi, q`. -/
scoped instance isProbabilityMeasure_slotMeasure (xi q : ℝ) :
    IsProbabilityMeasure (slotMeasure xi q) := by
  rw [slotMeasure_def]
  infer_instance

/-- Real singleton probability under `slotMeasure` when `xi, q ∈ [0, 1]`. -/
@[simp]
theorem slotMeasure_real_singleton {xi q : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a b : Bool) :
    (slotMeasure xi q).real {(a, b)} =
      (if a then xi else 1 - xi) * (if b then q else 1 - q) := by
  rw [slotMeasure_def, Measure.real_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
  have h1 :
      (ProbabilityTheory.bernoulliMeasure true false
        (Set.projIcc 0 1 zero_le_one xi)).real {a} = if a then xi else 1 - xi := by
    cases a
    · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
        (by simp) (by simp)]
      simp [Set.coe_projIcc, hxi0, hxi1]
    · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
        (by simp) (by simp)]
      simp [Set.coe_projIcc, hxi0, hxi1]
  have h2 :
      (ProbabilityTheory.bernoulliMeasure true false
        (Set.projIcc 0 1 zero_le_one q)).real {b} = if b then q else 1 - q := by
    cases b
    · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
        (by simp) (by simp)]
      simp [Set.coe_projIcc, hq0, hq1]
    · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
        (by simp) (by simp)]
      simp [Set.coe_projIcc, hq0, hq1]
  rw [h1, h2]

/-- Two-state pre-transmission buffer indicator (`0` = empty, `1` = non-empty) at slot `t`. -/
def lcfsrPreTxState (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) (t : ℕ) : Fin 2 :=
  if lcfsrPreTxBufferNonempty (lcfsrTrajectory arr tx s₀ t).2 (arr t) then 1 else 0

/-- Defining equation for `lcfsrPreTxState`. -/
theorem lcfsrPreTxState_def (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) (t : ℕ) :
    lcfsrPreTxState arr tx s₀ t =
      if lcfsrPreTxBufferNonempty (lcfsrTrajectory arr tx s₀ t).2 (arr t) then 1 else 0 :=
  (rfl)

/-- Evaluation of `lcfsrPreTxState`. -/
@[simp]
theorem lcfsrPreTxState_apply (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) (t : ℕ) :
    lcfsrPreTxState arr tx s₀ t =
      if lcfsrPreTxBufferNonempty (lcfsrTrajectory arr tx s₀ t).2 (arr t) then 1 else 0 :=
  (rfl)

/-- Delivery-slot sequence for `peakAoI`: `0` at index `0`, and the `(n + 1)`-th slot `t` at
which `lcfsrDelivered` holds at index `n + 1`. -/
def lcfsrDelivSlot (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.nth (fun t ↦ lcfsrDelivered arr tx s₀ t = true) n

/-- Base value of `lcfsrDelivSlot`. -/
@[simp]
theorem lcfsrDelivSlot_zero (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) :
    lcfsrDelivSlot arr tx s₀ 0 = 0 :=
  (rfl)

/-- Successor value of `lcfsrDelivSlot`. -/
@[simp]
theorem lcfsrDelivSlot_succ (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) (n : ℕ) :
    lcfsrDelivSlot arr tx s₀ (n + 1) = Nat.nth (fun t ↦ lcfsrDelivered arr tx s₀ t = true) n :=
  (rfl)

/-! ### Lemma 3 (`lma:Cndt_ActProb`): Two-state buffer Markov chain -/

/-- The buffer state transition matrix `bufferNonEmptyMatrix xi p mu` is row-stochastic when
`0 ≤ xi ≤ 1`, `0 ≤ p`, `0 ≤ mu`, and `p * mu ≤ 1`. -/
theorem isStochasticMatrix_bufferNonEmptyMatrix {xi p mu : ℝ}
    (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1) :
    IsStochasticMatrix (bufferNonEmptyMatrix xi p mu) := by
  refine ⟨?_, ?_⟩
  · rw [Fin.forall_fin_two]
    constructor <;> rw [Fin.forall_fin_two] <;> constructor
    · simp only [bufferNonEmptyMatrix_zero_zero]; linarith
    · simp only [bufferNonEmptyMatrix_zero_one]; exact hxi0
    · simp only [bufferNonEmptyMatrix_one_zero]
      exact mul_nonneg (mul_nonneg hp0 hmu0) (by linarith)
    · simp only [bufferNonEmptyMatrix_one_one]
      have h1 : 0 ≤ p * mu * xi := mul_nonneg (mul_nonneg hp0 hmu0) hxi0
      linarith
  · rw [Fin.forall_fin_two]
    simp only [Fin.sum_univ_two, Fin.isValue, bufferNonEmptyMatrix_zero_zero,
      bufferNonEmptyMatrix_zero_one, bufferNonEmptyMatrix_one_zero,
      bufferNonEmptyMatrix_one_one]
    constructor <;> ring

/-- For `0 < xi ≤ 1`, `0 ≤ p`, `0 ≤ mu`, `p * mu ≤ 1`, `bufferNonEmptyMatrix xi p mu` is unichain
because state `1` is reachable from every state in one step. -/
theorem isUnichain_bufferNonEmptyMatrix {xi p mu : ℝ}
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1) :
    (bufferNonEmptyMatrix xi p mu).IsUnichain := by
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos
    (isStochasticMatrix_bufferNonEmptyMatrix hxi0.le hxi1 hp0 hmu0 hpmu)]
  refine ⟨1, ?_⟩
  rw [Fin.forall_fin_two]
  constructor
  · refine ⟨1, ?_⟩; simpa using hxi0
  · refine ⟨1, ?_⟩
    simp only [pow_one, bufferNonEmptyMatrix_one_one]
    nlinarith

/-- Markov kernel on `Fin 2` induced by `bufferNonEmptyMatrix xi p mu`. -/
def bufferNonEmptyKernel {xi p mu : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1) : Kernel (Fin 2) (Fin 2) :=
  Matrix.rowStochastic.toKernel
    (ProbabilityTheory.IsStochasticMatrix.toRowStochastic
      (isStochasticMatrix_bufferNonEmptyMatrix hxi0 hxi1 hp0 hmu0 hpmu))

/-- Defining equation for `bufferNonEmptyKernel`. -/
theorem bufferNonEmptyKernel_def {xi p mu : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1) :
    bufferNonEmptyKernel hxi0 hxi1 hp0 hmu0 hpmu =
      Matrix.rowStochastic.toKernel
        (ProbabilityTheory.IsStochasticMatrix.toRowStochastic
          (isStochasticMatrix_bufferNonEmptyMatrix hxi0 hxi1 hp0 hmu0 hpmu)) :=
  (rfl)

/-- `bufferNonEmptyKernel` is a Markov kernel whenever the underlying transition matrix is
row-stochastic. -/
scoped instance isMarkovKernel_bufferNonEmptyKernel {xi p mu : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1) :
    IsMarkovKernel (bufferNonEmptyKernel hxi0 hxi1 hp0 hmu0 hpmu) := by
  rw [bufferNonEmptyKernel_def]
  infer_instance

/-- Singleton transition weight of `bufferNonEmptyKernel` as a real number. -/
@[simp]
theorem bufferNonEmptyKernel_real_singleton {xi p mu : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1) (i j : Fin 2) :
    (bufferNonEmptyKernel hxi0 hxi1 hp0 hmu0 hpmu i).real {j} =
      bufferNonEmptyMatrix xi p mu i j := by
  rw [bufferNonEmptyKernel_def, Measure.real_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.coe_toReal, IsStochasticMatrix.coe_toRowStochastic_apply]

/-- Singleton transition weight of `bufferNonEmptyKernel` in `ℝ≥0∞`. -/
@[simp]
theorem bufferNonEmptyKernel_apply_singleton {xi p mu : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1) (i j : Fin 2) :
    bufferNonEmptyKernel hxi0 hxi1 hp0 hmu0 hpmu i {j} =
      ENNReal.ofReal (bufferNonEmptyMatrix xi p mu i j) := by
  rw [bufferNonEmptyKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ← IsStochasticMatrix.coe_toRowStochastic_apply
      (isStochasticMatrix_bufferNonEmptyMatrix hxi0 hxi1 hp0 hmu0 hpmu) i j,
    ENNReal.ofReal_coe_nnreal]

private lemma buffer_denom_pos {xi p mu : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) : 0 < xi + (1 - xi) * p * mu := by
  have h1 : 0 ≤ (1 - xi) * p * mu := mul_nonneg (mul_nonneg (by linarith) hp0) hmu0
  linarith

private def bufferStatVec (xi p mu : ℝ) : Fin 2 → ℝ :=
  fun j ↦ if j = 1 then bufferActiveProb xi p mu else
    (1 - xi) * p * mu / (xi + (1 - xi) * p * mu)

private lemma isProbDist_bufferStatVec {xi p mu : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) : IsProbDist (bufferStatVec xi p mu) := by
  have hd : 0 < xi + (1 - xi) * p * mu := buffer_denom_pos hxi0 hxi1 hp0 hmu0
  rw [isProbDist_iff]
  refine ⟨?_, ?_⟩
  · rw [Fin.forall_fin_two]
    simp only [bufferStatVec, Fin.isValue, Fin.reduceEq, ↓reduceIte, bufferActiveProb_apply]
    exact ⟨div_nonneg (mul_nonneg (mul_nonneg (by linarith) hp0) hmu0) hd.le,
      div_nonneg hxi0.le hd.le⟩
  · simp only [Fin.sum_univ_two, Fin.isValue, bufferStatVec, Fin.reduceEq, ↓reduceIte,
      bufferActiveProb_apply]
    field_simp [hd.ne']
    ring

private lemma isStationaryMeasure_bufferStatVec {xi p mu : ℝ} (hxi0 : 0 < xi)
    (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) :
    IsStationaryMeasure (bufferNonEmptyMatrix xi p mu) (bufferStatVec xi p mu) := by
  have hd : 0 < xi + (1 - xi) * p * mu := buffer_denom_pos hxi0 hxi1 hp0 hmu0
  rw [isStationaryMeasure_iff]
  funext j
  revert j
  rw [Fin.forall_fin_two]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, bufferStatVec,
    Fin.reduceEq, ↓reduceIte, bufferActiveProb_apply, bufferNonEmptyMatrix_zero_zero,
    bufferNonEmptyMatrix_one_zero, bufferNonEmptyMatrix_zero_one, bufferNonEmptyMatrix_one_one]
  constructor
  · field_simp [hd.ne']; ring
  · field_simp [hd.ne']; ring

/-- **Lemma 3 (`lma:Cndt_ActProb`)**: the unique stationary probability distribution `(v₀, v₁)` of
`bufferNonEmptyMatrix xi p mu` has `v₁ = bufferActiveProb xi p mu` and
`v₀ = (1 - xi) * p * mu / (xi + (1 - xi) * p * mu)`. -/
theorem stationary_bufferNonEmptyMatrix {xi p mu : ℝ}
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1) :
    (isUnichain_bufferNonEmptyMatrix hxi0 hxi1 hp0 hmu0 hpmu).stationary 1 =
        bufferActiveProb xi p mu ∧
      (isUnichain_bufferNonEmptyMatrix hxi0 hxi1 hp0 hmu0 hpmu).stationary 0 =
        (1 - xi) * p * mu / (xi + (1 - xi) * p * mu) := by
  have hstat : bufferStatVec xi p mu =
      (isUnichain_bufferNonEmptyMatrix hxi0 hxi1 hp0 hmu0 hpmu).stationary :=
    (isUnichain_bufferNonEmptyMatrix hxi0 hxi1 hp0 hmu0 hpmu).eq_stationary
      (isProbDist_bufferStatVec hxi0 hxi1 hp0 hmu0)
      (isStationaryMeasure_bufferStatVec hxi0 hxi1 hp0 hmu0)
  rw [← hstat]
  simp [bufferStatVec]

/-- Cesàro matrix convergence for `bufferNonEmptyMatrix`: starting from either state `i`, the
long-run average probability of an active buffer converges to `bufferActiveProb xi p mu`. -/
theorem tendsto_cesaro_pow_bufferNonEmptyMatrix {xi p mu : ℝ}
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1)
    (i : Fin 2) :
    Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, ((bufferNonEmptyMatrix xi p mu) ^ t) i 1)
      atTop (𝓝 (bufferActiveProb xi p mu)) := by
  have hU := isUnichain_bufferNonEmptyMatrix hxi0 hxi1 hp0 hmu0 hpmu
  rw [← (stationary_bufferNonEmptyMatrix hxi0 hxi1 hp0 hmu0 hpmu).1]
  exact hU.tendsto_cesaro_pow i 1

/-- Almost-sure time-average occupancy convergence to `bufferActiveProb xi p mu` for the two-state
buffer Markov chain from any initial law `ν`. -/
theorem ae_tendsto_visitCount_div_bufferMarkovChain {xi p mu : ℝ}
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1)
    (ν : Measure (Fin 2)) :
    ∀ᵐ ω ∂markovChainLaw ν (bufferNonEmptyKernel hxi0.le hxi1 hp0 hmu0 hpmu),
      Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ ω (k + 1)) (1 : Fin 2) n : ℝ) / n)
        atTop (𝓝 (bufferActiveProb xi p mu)) := by
  have hU := isUnichain_bufferNonEmptyMatrix hxi0 hxi1 hp0 hmu0 hpmu
  have hStoch := isStochasticMatrix_bufferNonEmptyMatrix hxi0.le hxi1 hp0 hmu0 hpmu
  have hκ : (bufferNonEmptyKernel hxi0.le hxi1 hp0 hmu0 hpmu).IsUnichain := by
    rw [bufferNonEmptyKernel_def]
    exact (Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hStoch).mp hU
  have hstat : hκ.stationary.real {(1 : Fin 2)} = bufferActiveProb xi p mu := by
    rw [← (stationary_bufferNonEmptyMatrix hxi0 hxi1 hp0 hmu0 hpmu).1]
    exact (hU.stationary_eq_toKernel_stationary 1).symm
  simpa only [hstat] using hκ.ae_tendsto_visitCount_div_markovChainLaw ν 1

/-- Expected time-average occupancy convergence to `bufferActiveProb xi p mu` for the two-state
buffer Markov chain from any initial probability law `ν`. -/
theorem tendsto_integral_visitCount_div_bufferMarkovChain {xi p mu : ℝ}
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1)
    (ν : Measure (Fin 2)) [IsProbabilityMeasure ν] :
    Tendsto (fun n : ℕ ↦
      ∫ ω, (visitCount (fun k ↦ ω (k + 1)) (1 : Fin 2) n : ℝ) / n
        ∂markovChainLaw ν (bufferNonEmptyKernel hxi0.le hxi1 hp0 hmu0 hpmu))
      atTop (𝓝 (bufferActiveProb xi p mu)) := by
  have hU := isUnichain_bufferNonEmptyMatrix hxi0 hxi1 hp0 hmu0 hpmu
  have hStoch := isStochasticMatrix_bufferNonEmptyMatrix hxi0.le hxi1 hp0 hmu0 hpmu
  have hκ : (bufferNonEmptyKernel hxi0.le hxi1 hp0 hmu0 hpmu).IsUnichain := by
    rw [bufferNonEmptyKernel_def]
    exact (Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hStoch).mp hU
  have hstat : hκ.stationary.real {(1 : Fin 2)} = bufferActiveProb xi p mu := by
    rw [← (stationary_bufferNonEmptyMatrix hxi0 hxi1 hp0 hmu0 hpmu).1]
    exact (hU.stationary_eq_toKernel_stationary 1).symm
  simpa only [hstat] using hκ.tendsto_integral_visitCount_div_markovChainLaw ν 1

/-- **Coupling bridge to `lcfsrStep`**: given the current state `s`, current arrival `arr₀`, and a
single-slot independent draw `(arr', tx) ~ slotMeasure xi (p * mu)` where `tx` drives `lcfsrStep`
and `arr'` is the next-slot arrival, the next pre-transmission buffer state indicator has transition
probabilities given exactly by `bufferNonEmptyMatrix xi p mu`. -/
theorem slotMeasure_real_lcfsrStep_preTx {xi p mu : ℝ}
    (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1)
    (s : ℕ × Option ℕ) (arr₀ : Bool) (j : Fin 2) :
    (slotMeasure xi (p * mu)).real
        {z : Bool × Bool |
          (if lcfsrPreTxBufferNonempty (lcfsrStep s arr₀ z.2).2 z.1 then (1 : Fin 2) else 0) =
            j} =
      bufferNonEmptyMatrix xi p mu
        (if lcfsrPreTxBufferNonempty s.2 arr₀ then 1 else 0) j := by
  have hpmu0 : 0 ≤ p * mu := mul_nonneg hp0 hmu0
  have hstep (z : Bool × Bool) :
      lcfsrPreTxBufferNonempty (lcfsrStep s arr₀ z.2).2 z.1 =
        (z.1 || (lcfsrPreTxBufferNonempty s.2 arr₀ && !z.2)) := by
    rw [lcfsrPreTxBufferNonempty_apply, lcfsrStep_snd_isSome, lcfsrPreTxBufferNonempty_apply]
  simp_rw [hstep]
  cases hcur : lcfsrPreTxBufferNonempty s.2 arr₀
  · revert j
    rw [Fin.forall_fin_two]
    constructor
    · have hS : {z : Bool × Bool | (if (z.1 || false && !z.2) then (1 : Fin 2) else 0) = 0} =
          {(false, false), (false, true)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp
      rw [hS]
      have hdisj : Disjoint ({(false, false)} : Set (Bool × Bool)) {(false, true)} := by simp
      rw [Set.insert_eq, measureReal_union hdisj (by simp),
        slotMeasure_real_singleton hxi0 hxi1 hpmu0 hpmu false false,
        slotMeasure_real_singleton hxi0 hxi1 hpmu0 hpmu false true]
      simp only [Bool.false_eq_true, ↓reduceIte, bufferNonEmptyMatrix_zero_zero]; ring
    · have hS : {z : Bool × Bool | (if (z.1 || false && !z.2) then (1 : Fin 2) else 0) = 1} =
          {(true, false), (true, true)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp
      rw [hS]
      have hdisj : Disjoint ({(true, false)} : Set (Bool × Bool)) {(true, true)} := by simp
      rw [Set.insert_eq, measureReal_union hdisj (by simp),
        slotMeasure_real_singleton hxi0 hxi1 hpmu0 hpmu true false,
        slotMeasure_real_singleton hxi0 hxi1 hpmu0 hpmu true true]
      simp only [↓reduceIte, Bool.false_eq_true, bufferNonEmptyMatrix_zero_one]; ring
  · revert j
    rw [Fin.forall_fin_two]
    constructor
    · have hS : {z : Bool × Bool | (if (z.1 || true && !z.2) then (1 : Fin 2) else 0) = 0} =
          {(false, true)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp
      rw [hS, slotMeasure_real_singleton hxi0 hxi1 hpmu0 hpmu false true]
      simp only [Bool.false_eq_true, ↓reduceIte, bufferNonEmptyMatrix_one_zero]; ring
    · have hS : {z : Bool × Bool | (if (z.1 || true && !z.2) then (1 : Fin 2) else 0) = 1} =
          {(false, false), (true, false), (true, true)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp
      rw [hS]
      have hd1 : Disjoint ({(false, false)} : Set (Bool × Bool))
          ({(true, false), (true, true)} : Set (Bool × Bool)) := by simp
      have hd2 : Disjoint ({(true, false)} : Set (Bool × Bool)) {(true, true)} := by simp
      rw [Set.insert_eq, measureReal_union hd1 (by simp),
        Set.insert_eq, measureReal_union hd2 (by simp),
        slotMeasure_real_singleton hxi0 hxi1 hpmu0 hpmu false false,
        slotMeasure_real_singleton hxi0 hxi1 hpmu0 hpmu true false,
        slotMeasure_real_singleton hxi0 hxi1 hpmu0 hpmu true true]
      simp only [Bool.false_eq_true, ↓reduceIte, bufferNonEmptyMatrix_one_one]; ring

/-- Bridge constructing `HasLaw (fun ω t ↦ (arr t ω, tx t ω)) (Measure.infinitePi ...)` from
independent slot-wise arrivals and transmission successes with given marginal probabilities. -/
theorem hasLaw_infinitePi_slotMeasure_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {arr tx : ℕ → Ω → Bool} {xi q : ℝ}
    (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (harr_meas : ∀ t, AEMeasurable (arr t) P) (htx_meas : ∀ t, AEMeasurable (tx t) P)
    (harr_prob : ∀ t, P.real {ω | arr t ω = true} = xi)
    (htx_prob : ∀ t, P.real {ω | tx t ω = true} = q)
    (hindep_slots : iIndepFun (fun t ω ↦ (arr t ω, tx t ω)) P)
    (hindep_pair : ∀ t, IndepFun (arr t) (tx t) P) :
    HasLaw (fun ω t ↦ (arr t ω, tx t ω)) (Measure.infinitePi fun _ ↦ slotMeasure xi q) P := by
  have hslot_law (t : ℕ) : HasLaw (fun ω ↦ (arr t ω, tx t ω)) (slotMeasure xi q) P := by
    have hA : HasLaw (arr t)
        (ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one xi)) P := by
      refine ⟨harr_meas t, Measure.ext_of_singleton fun a ↦ ?_⟩
      apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
      rw [Measure.map_apply_of_aemeasurable (harr_meas t) (measurableSet_singleton a),
        ← Measure.real_def, ← Measure.real_def]
      cases a
      · have hc : (arr t) ⁻¹' {false} = {ω | arr t ω = true}ᶜ := by ext ω; simp
        have hnm : NullMeasurableSet {ω | arr t ω = true} P :=
          (harr_meas t).nullMeasurableSet_preimage (measurableSet_singleton true)
        rw [hc, probReal_compl_eq_one_sub₀ hnm,
          bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
            (by simp) (by simp),
          harr_prob t]
        simp [Set.coe_projIcc, hxi0, hxi1]
      · have hc : (arr t) ⁻¹' {true} = {ω | arr t ω = true} := rfl
        rw [hc, harr_prob t,
          bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
            (by simp) (by simp)]
        simp [Set.coe_projIcc, hxi0, hxi1]
    have hB : HasLaw (tx t)
        (ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one q)) P := by
      refine ⟨htx_meas t, Measure.ext_of_singleton fun b ↦ ?_⟩
      apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
      rw [Measure.map_apply_of_aemeasurable (htx_meas t) (measurableSet_singleton b),
        ← Measure.real_def, ← Measure.real_def]
      cases b
      · have hc : (tx t) ⁻¹' {false} = {ω | tx t ω = true}ᶜ := by ext ω; simp
        have hnm : NullMeasurableSet {ω | tx t ω = true} P :=
          (htx_meas t).nullMeasurableSet_preimage (measurableSet_singleton true)
        rw [hc, probReal_compl_eq_one_sub₀ hnm,
          bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
            (by simp) (by simp),
          htx_prob t]
        simp [Set.coe_projIcc, hq0, hq1]
      · have hc : (tx t) ⁻¹' {true} = {ω | tx t ω = true} := rfl
        rw [hc, htx_prob t,
          bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
            (by simp) (by simp)]
        simp [Set.coe_projIcc, hq0, hq1]
    rw [slotMeasure_def]
    exact (indepFun_iff_hasLaw_prodMk_prod hA hB).mp (hindep_pair t)
  exact hindep_slots.hasLaw_infinitePi hslot_law
    (aemeasurable_pi_iff.mpr fun t ↦ (harr_meas t).prodMk (htx_meas t))

private lemma lcfsrPreTxState_zero (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) :
    lcfsrPreTxState arr tx s₀ 0 = if (arr 0 || s₀.2.isSome) then 1 else 0 := by
  rw [lcfsrPreTxState_apply, lcfsrTrajectory_zero, lcfsrPreTxBufferNonempty_apply]

private lemma lcfsrPreTxState_succ (arr tx : ℕ → Bool) (s₀ : ℕ × Option ℕ) (t : ℕ) :
    lcfsrPreTxState arr tx s₀ (t + 1) =
      if (arr (t + 1) || (decide (lcfsrPreTxState arr tx s₀ t = 1) && !tx t)) then 1
      else 0 := by
  rw [lcfsrPreTxState_apply, lcfsrPreTxState_apply, lcfsrTrajectory_succ,
    lcfsrPreTxBufferNonempty_apply, lcfsrStep_snd_isSome, lcfsrPreTxBufferNonempty_apply]
  cases arr t <;> cases s₀.2 <;> cases (lcfsrTrajectory arr tx s₀ t).2 <;> simp

private lemma measurable_lcfsrPreTxState (s₀ : ℕ × Option ℕ) (t : ℕ) :
    Measurable fun x : ℕ → Bool × Bool ↦
      lcfsrPreTxState (fun k ↦ (x k).1) (fun k ↦ (x k).2) s₀ t := by
  induction t with
  | zero =>
    simp_rw [lcfsrPreTxState_zero]
    exact (measurable_of_countable (fun a : Bool ↦
      if (a || s₀.2.isSome) then (1 : Fin 2) else 0)).comp
      (measurable_fst.comp (measurable_pi_apply 0))
  | succ t ih =>
    simp_rw [lcfsrPreTxState_succ]
    have hm : Measurable fun x : ℕ → Bool × Bool ↦
        ((x (t + 1)).1, lcfsrPreTxState (fun k ↦ (x k).1) (fun k ↦ (x k).2) s₀ t, (x t).2) :=
      (measurable_fst.comp (measurable_pi_apply (t + 1))).prodMk
        (ih.prodMk (measurable_snd.comp (measurable_pi_apply t)))
    exact (measurable_of_countable (fun p : Bool × Fin 2 × Bool ↦
      if (p.1 || (decide (p.2.1 = 1) && !p.2.2)) then (1 : Fin 2) else 0)).comp hm

private def preTxPrefixMap (s₀ : ℕ × Option ℕ) :
    ∀ n : ℕ, (Fin n → Bool × Bool) → Bool → Fin (n + 1) → Fin 2
  | 0, _, a₀ => fun _ ↦ if (a₀ || s₀.2.isSome) then 1 else 0
  | n + 1, p, a₁ => Fin.snoc (preTxPrefixMap s₀ n (Fin.init p) (p (Fin.last n)).1)
      (if (a₁ || (decide ((preTxPrefixMap s₀ n (Fin.init p) (p (Fin.last n)).1) (Fin.last n) = 1)
        && !(p (Fin.last n)).2)) then 1 else 0)

private lemma preTxPrefixMap_eq (s₀ : ℕ × Option ℕ) (n : ℕ) (x : ℕ → Bool × Bool)
    (i : Fin (n + 1)) :
    preTxPrefixMap s₀ n (prefixProj (Bool × Bool) n x) (x n).1 i =
      lcfsrPreTxState (fun k ↦ (x k).1) (fun k ↦ (x k).2) s₀ i.val := by
  induction n with
  | zero =>
    rw [Fin.fin_one_eq_zero i]
    simp [preTxPrefixMap]
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [preTxPrefixMap, Fin.snoc_last, Fin.val_last]
      rw [lcfsrPreTxState_succ]
      have hinit : Fin.init (prefixProj (Bool × Bool) (n + 1) x) =
          prefixProj (Bool × Bool) n x := by
        funext k; rfl
      have hlast : prefixProj (Bool × Bool) (n + 1) x (Fin.last n) = x n := rfl
      rw [hinit, hlast, ih (Fin.last n)]
      simp
    · simp only [preTxPrefixMap, Fin.snoc_castSucc, Fin.val_castSucc]
      have hinit : Fin.init (prefixProj (Bool × Bool) (n + 1) x) =
          prefixProj (Bool × Bool) n x := by
        funext k; rfl
      have hlast : prefixProj (Bool × Bool) (n + 1) x (Fin.last n) = x n := rfl
      rw [hinit, hlast]
      exact ih j

private lemma infinitePi_slotMeasure_map_prefixArr_stepPair (xi q : ℝ) (n : ℕ) :
    let μ₀ := Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi q
    μ₀.map (fun x ↦ ((prefixProj (Bool × Bool) n x, (x n).1), ((x (n + 1)).1, (x n).2))) =
      (μ₀.map (fun x ↦ (prefixProj (Bool × Bool) n x, (x n).1))).prod (slotMeasure xi q) := by
  intro μ₀
  refine Measure.ext_of_singleton fun ⟨⟨p, a₀⟩, ⟨a₁, b₀⟩⟩ ↦ ?_
  have hm1 : Measurable fun x : ℕ → Bool × Bool ↦
      ((prefixProj (Bool × Bool) n x, (x n).1), ((x (n + 1)).1, (x n).2)) := by
    exact ((measurable_prefixProj n).prodMk (measurable_fst.comp (measurable_pi_apply n))).prodMk
      ((measurable_fst.comp (measurable_pi_apply (n + 1))).prodMk
        (measurable_snd.comp (measurable_pi_apply n)))
  have hm0 : Measurable fun x : ℕ → Bool × Bool ↦ (prefixProj (Bool × Bool) n x, (x n).1) :=
    (measurable_prefixProj n).prodMk (measurable_fst.comp (measurable_pi_apply n))
  let t : ℕ → Set (Bool × Bool) := fun k ↦
    if hk : k < n then {p ⟨k, hk⟩} else if k = n then {(a₀, b₀)} else {a₁} ×ˢ Set.univ
  have hpre1 : (fun x : ℕ → Bool × Bool ↦
      ((prefixProj (Bool × Bool) n x, (x n).1), ((x (n + 1)).1, (x n).2))) ⁻¹'
        {((p, a₀), (a₁, b₀))} = Set.pi (Finset.range (n + 2)) t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff,
      prefixProj_apply, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨⟨hp, ha0⟩, ha1, hb0⟩ k hk
      by_cases hkn : k < n
      · simp only [t, hkn, ↓reduceDIte, Set.mem_singleton_iff]
        exact hp ⟨k, hkn⟩
      · by_cases hkeq : k = n
        · subst hkeq
          simp only [t, lt_irrefl, ↓reduceDIte]
          exact Prod.ext ha0 hb0
        · have hk1 : k = n + 1 := by omega
          subst hk1
          dsimp only [t]
          rw [dite_eq_right (by omega), ite_eq_right (by omega)]
          exact ⟨ha1, trivial⟩
    · intro h
      refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_, ?_⟩
      · have hi := h i.1 (by omega)
        simpa [t, i.isLt] using hi
      · have hn := h n (by omega)
        simp only [t, lt_irrefl, ↓reduceDIte] at hn
        exact congrArg Prod.fst hn
      · have hn1 := h (n + 1) (by omega)
        dsimp only [t] at hn1
        rw [dite_eq_right (by omega), ite_eq_right (by omega)] at hn1
        exact hn1.1
      · have hn := h n (by omega)
        simp only [t, lt_irrefl, ↓reduceDIte] at hn
        exact congrArg Prod.snd hn
  let t₀ : ℕ → Set (Bool × Bool) := fun k ↦
    if hk : k < n then {p ⟨k, hk⟩} else {a₀} ×ˢ Set.univ
  have hpre0 : (fun x : ℕ → Bool × Bool ↦ (prefixProj (Bool × Bool) n x, (x n).1)) ⁻¹'
      {(p, a₀)} = Set.pi (Finset.range (n + 1)) t₀ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff,
      prefixProj_apply, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨hp, ha0⟩ k hk
      by_cases hkn : k < n
      · simp only [t₀, hkn, ↓reduceDIte, Set.mem_singleton_iff]
        exact hp ⟨k, hkn⟩
      · have hkeq : k = n := by omega
        subst hkeq
        simp only [t₀, lt_irrefl, ↓reduceDIte, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
          and_true]
        exact ha0
    · intro h
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi := h i.1 (by omega)
        simpa [t₀, i.isLt] using hi
      · have hn := h n (by omega)
        simp only [t₀, lt_irrefl, ↓reduceDIte, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
          and_true] at hn
        exact hn
  rw [Measure.map_apply hm1 (measurableSet_singleton _), hpre1]
  conv_rhs =>
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.map_apply hm0 (measurableSet_singleton _), hpre0]
  dsimp only [μ₀]
  rw [Measure.infinitePi_pi (μ := fun _ : ℕ ↦ slotMeasure xi q)
      (s := Finset.range (n + 2)) (t := t) (fun _ _ ↦ MeasurableSet.of_discrete),
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ slotMeasure xi q)
      (s := Finset.range (n + 1)) (t := t₀) (fun _ _ ↦ MeasurableSet.of_discrete)]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
  have hprod_eq :
      ∏ i ∈ Finset.range n, slotMeasure xi q (t i) =
        ∏ i ∈ Finset.range n, slotMeasure xi q (t₀ i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    simp [t, t₀, hin]
  have htn : t n = {(a₀, b₀)} := by simp [t]
  have htn1 : t (n + 1) = {a₁} ×ˢ Set.univ := by simp [t]
  have ht0n : t₀ n = {a₀} ×ˢ Set.univ := by simp [t₀]
  rw [hprod_eq, htn, htn1, ht0n]
  simp only [slotMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod]
  rw [measure_univ, mul_one, mul_one]
  ring

private lemma hasLaw_lcfsrPreTxState_canonical {xi p mu : ℝ}
    (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1)
    (s₀ : ℕ × Option ℕ) :
    let μ₀ := Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi (p * mu)
    let Y : (ℕ → Bool × Bool) → ℕ → Fin 2 :=
      fun x t ↦ lcfsrPreTxState (fun k ↦ (x k).1) (fun k ↦ (x k).2) s₀ t
    HasLaw Y
      (markovChainLaw (μ₀.map fun x ↦ Y x 0)
        (bufferNonEmptyKernel hxi0 hxi1 hp0 hmu0 hpmu)) μ₀ := by
  intro μ₀ Y
  set κ := bufferNonEmptyKernel hxi0 hxi1 hp0 hmu0 hpmu
  set ν₀ := μ₀.map fun x ↦ Y x 0
  have hYmeas : ∀ t, AEMeasurable (fun x : ℕ → Bool × Bool ↦ Y x t) μ₀ := fun t ↦
    (measurable_lcfsrPreTxState s₀ t).aemeasurable
  refine (hasLaw_markovChainLaw_iff_prefixLaw_singleton ν₀ κ hYmeas).mpr fun n w ↦ ?_
  induction n with
  | zero =>
    rw [prefixLaw_singleton_eq_measure hYmeas w, Fin.prod_univ_zero, mul_one]
    rw [Measure.map_apply (measurable_lcfsrPreTxState s₀ 0) (measurableSet_singleton (w 0))]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ hx 0, fun hx i ↦ by rw [Fin.fin_one_eq_zero i]; exact hx⟩
  | succ n ih =>
    rw [prefixLaw_singleton_eq_measure hYmeas w]
    set S₁ : Set ((Fin n → Bool × Bool) × Bool) :=
      {q | preTxPrefixMap s₀ n q.1 q.2 = Fin.init w}
    set bLast := decide (w (Fin.last n).castSucc = 1)
    set S₂ : Set (Bool × Bool) :=
      {z : Bool × Bool |
        (if (z.1 || (bLast && !z.2)) then (1 : Fin 2) else 0) = w (Fin.last (n + 1))}
    have hsplit : {x : ℕ → Bool × Bool | ∀ i : Fin (n + 2), Y x i.val = w i} =
        ((fun x ↦ (prefixProj (Bool × Bool) n x, (x n).1)) ⁻¹' S₁) ∩
          ((fun x ↦ ((x (n + 1)).1, (x n).2)) ⁻¹' S₂) := by
      ext x
      rw [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage]
      dsimp only [S₁, S₂]
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      constructor
      · intro hx
        refine ⟨funext fun i ↦ ?_, ?_⟩
        · rw [preTxPrefixMap_eq]
          exact hx i.castSucc
        · have hlast : Y x (n + 1) = w (Fin.last (n + 1)) := hx (Fin.last (n + 1))
          have hn : Y x n = w (Fin.last n).castSucc := hx (Fin.last n).castSucc
          have hsucc := lcfsrPreTxState_succ (fun k ↦ (x k).1) (fun k ↦ (x k).2) s₀ n
          have hYn : lcfsrPreTxState (fun k ↦ (x k).1) (fun k ↦ (x k).2) s₀ n = Y x n := rfl
          have hYn1 :
              lcfsrPreTxState (fun k ↦ (x k).1) (fun k ↦ (x k).2) s₀ (n + 1) = Y x (n + 1) :=
            rfl
          rw [hYn, hYn1] at hsucc
          rw [← hlast, hsucc, hn]
      · rintro ⟨h1, h2⟩ i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have hn : Y x n = w (Fin.last n).castSucc := by
            have hj := congrFun h1 (Fin.last n)
            rw [preTxPrefixMap_eq] at hj
            exact hj
          have hsucc := lcfsrPreTxState_succ (fun k ↦ (x k).1) (fun k ↦ (x k).2) s₀ n
          have hYn : lcfsrPreTxState (fun k ↦ (x k).1) (fun k ↦ (x k).2) s₀ n = Y x n := rfl
          have hYn1 :
              lcfsrPreTxState (fun k ↦ (x k).1) (fun k ↦ (x k).2) s₀ (n + 1) = Y x (n + 1) :=
            rfl
          rw [hYn, hYn1] at hsucc
          rw [Fin.val_last, hsucc, hn]
          exact h2
        · have hj := congrFun h1 j
          rw [preTxPrefixMap_eq] at hj
          exact hj
    have hpre1 : (fun x : ℕ → Bool × Bool ↦ (prefixProj (Bool × Bool) n x, (x n).1)) ⁻¹' S₁ =
        {x : ℕ → Bool × Bool | ∀ i : Fin (n + 1), Y x i.val = Fin.init w i} := by
      ext x
      rw [Set.mem_preimage, Set.mem_ofPred_eq]
      dsimp only [S₁]
      rw [Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun i ↦ ?_
      rw [preTxPrefixMap_eq]
    have hm1 : Measurable fun x : ℕ → Bool × Bool ↦
        (prefixProj (Bool × Bool) n x, (x n).1) :=
      (measurable_prefixProj n).prodMk (measurable_fst.comp (measurable_pi_apply n))
    have hm2 : Measurable fun x : ℕ → Bool × Bool ↦ ((x (n + 1)).1, (x n).2) :=
      (measurable_fst.comp (measurable_pi_apply (n + 1))).prodMk
        (measurable_snd.comp (measurable_pi_apply n))
    have hmap_pair := infinitePi_slotMeasure_map_prefixArr_stepPair xi (p * mu) n
    have hprod_apply : μ₀ ((fun x ↦ (prefixProj (Bool × Bool) n x, (x n).1)) ⁻¹' S₁ ∩
          (fun x ↦ ((x (n + 1)).1, (x n).2)) ⁻¹' S₂) =
        μ₀ ((fun x ↦ (prefixProj (Bool × Bool) n x, (x n).1)) ⁻¹' S₁) *
          slotMeasure xi (p * mu) S₂ := by
      have hset : ((fun x ↦ (prefixProj (Bool × Bool) n x, (x n).1)) ⁻¹' S₁ ∩
            (fun x ↦ ((x (n + 1)).1, (x n).2)) ⁻¹' S₂) =
          (fun x ↦ ((prefixProj (Bool × Bool) n x, (x n).1),
            ((x (n + 1)).1, (x n).2))) ⁻¹' (S₁ ×ˢ S₂) := by
        ext x; simp
      rw [hset, ← Measure.map_apply (hm1.prodMk hm2) (MeasurableSet.of_discrete),
        hmap_pair, Measure.prod_prod, Measure.map_apply hm1 (MeasurableSet.of_discrete)]
    rw [hsplit, hprod_apply, hpre1, ← prefixLaw_singleton_eq_measure hYmeas (Fin.init w), ih]
    have hstep_prob : slotMeasure xi (p * mu) S₂ =
        κ (w (Fin.last n).castSucc) {w (Fin.last (n + 1))} := by
      let sDummy : ℕ × Option ℕ := (0, if bLast then some 0 else none)
      have hpre_dummy : lcfsrPreTxBufferNonempty sDummy.2 false = bLast := by
        rw [lcfsrPreTxBufferNonempty_apply]
        dsimp only [sDummy]
        cases bLast <;> simp
      have hS₂_eq : S₂ = {z : Bool × Bool |
          (if lcfsrPreTxBufferNonempty (lcfsrStep sDummy false z.2).2 z.1 then (1 : Fin 2) else 0) =
            w (Fin.last (n + 1))} := by
        ext ⟨a, b⟩
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
        dsimp only [S₂]
        rw [lcfsrPreTxBufferNonempty_apply, lcfsrStep_snd_isSome,
          ← lcfsrPreTxBufferNonempty_apply, hpre_dummy]
      have hreal := slotMeasure_real_lcfsrStep_preTx hxi0 hxi1 hp0 hmu0 hpmu
        sDummy false (w (Fin.last (n + 1)))
      rw [← hS₂_eq, hpre_dummy] at hreal
      have hif : (if bLast = true then (1 : Fin 2) else 0) = w (Fin.last n).castSucc := by
        cases hw : w (Fin.last n).castSucc using Fin.cases with
        | zero => simp [bLast, hw]
        | succ j =>
          rw [Fin.fin_one_eq_zero j] at hw ⊢
          simp [bLast, hw]
      rw [hif] at hreal
      rw [bufferNonEmptyKernel_apply_singleton, ← hreal, Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hstep_prob, mul_assoc, Fin.prod_univ_castSucc]
    simp only [Fin.init, Fin.castSucc_zero, Fin.succ_last, Fin.succ_castSucc]

/-- **Coupling bridge on trajectories**: if `(arr, tx)` has law
`Measure.infinitePi (fun _ ↦ slotMeasure xi (p * mu))`, then the pre-transmission buffer state
indicator `t ↦ lcfsrPreTxState (fun k ↦ arr k ω) (fun k ↦ tx k ω) s₀ t` has the exact Markov
chain path law `markovChainLaw ν₀ (bufferNonEmptyKernel ...)` starting from the slot-0 law
`ν₀`. -/
theorem hasLaw_lcfsrPreTxState {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {arr tx : ℕ → Ω → Bool} {xi p mu : ℝ}
    (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1)
    (hLaw : HasLaw (fun ω t ↦ (arr t ω, tx t ω))
      (Measure.infinitePi fun _ ↦ slotMeasure xi (p * mu)) P)
    (s₀ : ℕ × Option ℕ) :
    HasLaw (fun ω t ↦ lcfsrPreTxState (fun k ↦ arr k ω) (fun k ↦ tx k ω) s₀ t)
      (markovChainLaw
        (P.map fun ω ↦ lcfsrPreTxState (fun k ↦ arr k ω) (fun k ↦ tx k ω) s₀ 0)
        (bufferNonEmptyKernel hxi0 hxi1 hp0 hmu0 hpmu)) P := by
  have h0 : P.map (fun ω ↦ lcfsrPreTxState (fun k ↦ arr k ω) (fun k ↦ tx k ω) s₀ 0) =
      (Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi (p * mu)).map
        (fun x ↦ lcfsrPreTxState (fun k ↦ (x k).1) (fun k ↦ (x k).2) s₀ 0) := by
    rw [← hLaw.map_eq, AEMeasurable.map_map_of_aemeasurable
      (by rw [hLaw.map_eq]; exact (measurable_lcfsrPreTxState s₀ 0).aemeasurable) hLaw.aemeasurable]
    rfl
  rw [h0]
  exact (hasLaw_lcfsrPreTxState_canonical hxi0 hxi1 hp0 hmu0 hpmu s₀).comp hLaw

/-- **Lemma 3 on the LCFS-R trajectory (a.s. limit)**: along an i.i.d. slot stream
`(arr, tx) ~ infinitePi (slotMeasure xi (p * mu))`, the long-run time-average fraction of slots
with a non-empty pre-transmission buffer converges almost surely to `bufferActiveProb xi p mu`. -/
theorem ae_tendsto_lcfsrPreTxActiveFrac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {arr tx : ℕ → Ω → Bool} {xi p mu : ℝ}
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1)
    (hLaw : HasLaw (fun ω t ↦ (arr t ω, tx t ω))
      (Measure.infinitePi fun _ ↦ slotMeasure xi (p * mu)) P)
    (s₀ : ℕ × Option ℕ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T,
        if lcfsrPreTxBufferNonempty (lcfsrTrajectory (fun k ↦ arr k ω) (fun k ↦ tx k ω) s₀ t).2
          (arr t ω) then (1 : ℝ) else 0) / T)
        atTop (𝓝 (bufferActiveProb xi p mu)) := by
  let Z : Ω → ℕ → Fin 2 := fun ω t ↦ lcfsrPreTxState (fun k ↦ arr k ω) (fun k ↦ tx k ω) s₀ t
  have hZ := hasLaw_lcfsrPreTxState hxi0.le hxi1 hp0 hmu0 hpmu hLaw s₀
  have hae_mc := ae_tendsto_visitCount_div_bufferMarkovChain hxi0 hxi1 hp0 hmu0 hpmu
    (P.map fun ω ↦ Z ω 0)
  rw [← hZ.map_eq] at hae_mc
  have hae_shift : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ Z ω (k + 1)) (1 : Fin 2) n : ℝ) / n)
        atTop (𝓝 (bufferActiveProb xi p mu)) :=
    ae_of_ae_map hZ.aemeasurable hae_mc
  filter_upwards [hae_shift] with ω hω
  have hiff := (tendsto_visitCount_shift_iterate_div_iff (Z ω) (1 : Fin 2) 1
    (bufferActiveProb xi p mu)).mp hω
  refine hiff.congr fun T ↦ ?_
  congr 1
  rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Z, lcfsrPreTxState_apply]
  cases lcfsrPreTxBufferNonempty (lcfsrTrajectory (fun k ↦ arr k ω) (fun k ↦ tx k ω) s₀ t).2
    (arr t ω) <;> simp

/-- **Lemma 3 on the LCFS-R trajectory (expected limit)**: the expected time-average fraction of
active slots converges to `bufferActiveProb xi p mu`. -/
theorem tendsto_integral_lcfsrPreTxActiveFrac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {arr tx : ℕ → Ω → Bool} {xi p mu : ℝ}
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1)
    (hLaw : HasLaw (fun ω t ↦ (arr t ω, tx t ω))
      (Measure.infinitePi fun _ ↦ slotMeasure xi (p * mu)) P)
    (s₀ : ℕ × Option ℕ) :
    Tendsto (fun T : ℕ ↦ ∫ ω, (∑ t ∈ Finset.range T,
        if lcfsrPreTxBufferNonempty (lcfsrTrajectory (fun k ↦ arr k ω) (fun k ↦ tx k ω) s₀ t).2
          (arr t ω) then (1 : ℝ) else 0) / T ∂P)
      atTop (𝓝 (bufferActiveProb xi p mu)) := by
  have : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  let f : ℕ → (ℕ → Bool × Bool) → ℝ := fun T x ↦
    (∑ t ∈ Finset.range T,
      if lcfsrPreTxBufferNonempty
        (lcfsrTrajectory (fun k ↦ (x k).1) (fun k ↦ (x k).2) s₀ t).2 (x t).1
      then (1 : ℝ) else 0) / T
  have hf_meas (T : ℕ) : Measurable (f T) := by
    refine Measurable.div_const (Finset.measurable_sum _ fun t _ ↦ ?_) _
    have heq : (fun x : ℕ → Bool × Bool ↦
        if lcfsrPreTxBufferNonempty
          (lcfsrTrajectory (fun k ↦ (x k).1) (fun k ↦ (x k).2) s₀ t).2 (x t).1
        then (1 : ℝ) else 0) =
        (fun b : Fin 2 ↦ if b = 1 then (1 : ℝ) else 0) ∘
          (fun x ↦ lcfsrPreTxState (fun k ↦ (x k).1) (fun k ↦ (x k).2) s₀ t) := by
      ext x
      simp only [Function.comp_apply, lcfsrPreTxState_apply]
      cases lcfsrPreTxBufferNonempty
        (lcfsrTrajectory (fun k ↦ (x k).1) (fun k ↦ (x k).2) s₀ t).2 (x t).1 <;> simp
    rw [heq]
    exact (measurable_of_countable _).comp (measurable_lcfsrPreTxState s₀ t)
  have hcomp (T : ℕ) :
      (fun ω ↦ (∑ t ∈ Finset.range T,
        if lcfsrPreTxBufferNonempty (lcfsrTrajectory (fun k ↦ arr k ω) (fun k ↦ tx k ω) s₀ t).2
          (arr t ω) then (1 : ℝ) else 0) / T) =
        f T ∘ (fun ω t ↦ (arr t ω, tx t ω)) := rfl
  have hae_can : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi (p * mu)),
      Tendsto (fun T ↦ f T x) atTop (𝓝 (bufferActiveProb xi p mu)) :=
    ae_tendsto_lcfsrPreTxActiveFrac hxi0 hxi1 hp0 hmu0 hpmu HasLaw.id s₀
  have hbound (T : ℕ) : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi (p * mu)),
      ‖f T x‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hT : T = 0
    · simp [f, hT]
    · have hsum_le : ∑ t ∈ Finset.range T,
          (if lcfsrPreTxBufferNonempty
            (lcfsrTrajectory (fun k ↦ (x k).1) (fun k ↦ (x k).2) s₀ t).2 (x t).1
          then (1 : ℝ) else 0) ≤ T := by
        calc _ ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) :=
              Finset.sum_le_sum fun t _ ↦ by split_ifs <;> norm_num
          _ = T := by simp
      have hnn : 0 ≤ f T x := by
        refine div_nonneg (Finset.sum_nonneg fun t _ ↦ by split_ifs <;> norm_num)
          (Nat.cast_nonneg T)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT))).mpr hsum_le
  have hlim_can : Tendsto (fun T : ℕ ↦
      ∫ x, f T x ∂(Measure.infinitePi fun _ : ℕ ↦ slotMeasure xi (p * mu)))
      atTop (𝓝 (bufferActiveProb xi p mu)) := by
    simpa only [integral_const, probReal_univ, one_smul] using
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun T ↦ (hf_meas T).aestronglyMeasurable) (integrable_const (1 : ℝ)) hbound hae_can
  refine hlim_can.congr fun T ↦ ?_
  rw [hcomp T, hLaw.integral_comp (hf_meas T).aestronglyMeasurable]

/-! ### Definition 1 (`Section II.C`, eq. (1)): Generation-time representation of LCFS-R AoI -/

/-- One-slot transition on `(bufGen?, delivGen)` tracking the generation time of the currently
buffered packet (`Option ℕ`) and the latest delivered packet (`ℕ`) at slot `t`. -/
def lcfsrGenStep (t : ℕ) (state : Option ℕ × ℕ) (arr tx : Bool) : Option ℕ × ℕ :=
  match if arr then some t else state.1 with
  | none => (none, state.2)
  | some g => if tx then (none, g) else (some g, state.2)

/-- Defining equation for `lcfsrGenStep`. -/
theorem lcfsrGenStep_def (t : ℕ) (state : Option ℕ × ℕ) (arr tx : Bool) :
    lcfsrGenStep t state arr tx =
      match if arr then some t else state.1 with
      | none => (none, state.2)
      | some g => if tx then (none, g) else (some g, state.2) := (rfl)

/-- Recursive trajectory of `(bufGen?_t, delivGen_t)` initialized with empty buffer and initial
reference generation time `0`. -/
def lcfsrGenState (arr tx : ℕ → Bool) : ℕ → Option ℕ × ℕ
  | 0 => (none, 0)
  | t + 1 => lcfsrGenStep t (lcfsrGenState arr tx t) (arr t) (tx t)

/-- Base case of `lcfsrGenState`. -/
@[simp]
theorem lcfsrGenState_zero (arr tx : ℕ → Bool) : lcfsrGenState arr tx 0 = (none, 0) := (rfl)

/-- Successor step of `lcfsrGenState`. -/
@[simp]
theorem lcfsrGenState_succ (arr tx : ℕ → Bool) (t : ℕ) :
    lcfsrGenState arr tx (t + 1) =
      lcfsrGenStep t (lcfsrGenState arr tx t) (arr t) (tx t) := (rfl)

/-- Generation time `G(t_{n_t})` of the latest delivered packet up to time `t`. -/
def lcfsrLatestDelivGen (arr tx : ℕ → Bool) (t : ℕ) : ℕ :=
  (lcfsrGenState arr tx t).2

/-- Defining equation for `lcfsrLatestDelivGen`. -/
theorem lcfsrLatestDelivGen_def (arr tx : ℕ → Bool) (t : ℕ) :
    lcfsrLatestDelivGen arr tx t = (lcfsrGenState arr tx t).2 := (rfl)

private lemma lcfsrTrajectory_eq_genState (arr tx : ℕ → Bool) (t : ℕ) :
    (lcfsrTrajectory arr tx (0, none) t).1 = t - (lcfsrGenState arr tx t).2 ∧
      (lcfsrGenState arr tx t).2 ≤ t ∧
      (lcfsrTrajectory arr tx (0, none) t).2 =
        (lcfsrGenState arr tx t).1.map (fun g ↦ t - g) ∧
      ∀ g ∈ (lcfsrGenState arr tx t).1, g ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with ⟨hΔ, hdel_le, hbuf, hg_le⟩
    rw [lcfsrTrajectory_succ, lcfsrStep_def, lcfsrGenState_succ, lcfsrGenStep_def]
    cases harr : arr t <;> simp only [Bool.false_eq_true, ↓reduceIte, lcfsrPostArrivalBuffer_apply]
    · cases hg : (lcfsrGenState arr tx t).1 with
      | none =>
        rw [hbuf, hg]; simp only [Option.map_none]
        exact ⟨by omega, by omega, by simp, by simp⟩
      | some g =>
        have hgt : g ≤ t := hg_le g (by rw [hg]; rfl)
        rw [hbuf, hg]; simp only [Option.map_some]
        cases htx : tx t <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.map_none,
          Option.map_some]
        · exact ⟨by omega, by omega, by congr 1; omega, fun g' hg' ↦ by cases hg'; omega⟩
        · exact ⟨by omega, by omega, by simp, by simp⟩
    · cases htx : tx t <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.map_none,
        Option.map_some]
      · exact ⟨by omega, by omega, by simp, fun g' hg' ↦ by cases hg'; omega⟩
      · exact ⟨by omega, by omega, by simp, by simp⟩

/-- **Definition 1 equivalence (`AoI_RAN_TWC_v3.tex:251-254`)**: starting from `(0, none)`, the
LCFS-R age `Δ(t)` equals `t - G(t_{n_t})`, where `G(t_{n_t})` is `lcfsrLatestDelivGen arr tx t`. -/
theorem lcfsrAge_eq_sub_latestDelivGen (arr tx : ℕ → Bool) (t : ℕ) :
    lcfsrAge arr tx (0, none) t = (t : ℝ) - (lcfsrLatestDelivGen arr tx t : ℝ) := by
  rcases lcfsrTrajectory_eq_genState arr tx t with ⟨hΔ, hle, _, _⟩
  rw [lcfsrAge_apply, hΔ, lcfsrLatestDelivGen_def, Nat.cast_sub hle]

/-- Pre-transmission generation time `G_0(t)` of the packet transmitted at slot `t`, equal to
`t` on arrival and to the buffered packet's generation time otherwise. -/
def lcfsrPreTxGen (arr tx : ℕ → Bool) (t : ℕ) : ℕ :=
  if arr t then t else (lcfsrGenState arr tx t).1.getD t

/-- Defining equation for `lcfsrPreTxGen`. -/
theorem lcfsrPreTxGen_def (arr tx : ℕ → Bool) (t : ℕ) :
    lcfsrPreTxGen arr tx t = if arr t then t else (lcfsrGenState arr tx t).1.getD t := (rfl)

/-- **One-slot AoI recurrence (`AoI_RAN_TWC_v3.tex:264-272`)**: `Δ_0(t + 1)` equals
`t - G_0(t) + 1` when a packet is delivered in slot `t`, and `Δ_0(t) + 1` otherwise. -/
theorem lcfsrAge_succ_eq_ite (arr tx : ℕ → Bool) (t : ℕ) :
    lcfsrAge arr tx (0, none) (t + 1) =
      if lcfsrDelivered arr tx (0, none) t then
        (t : ℝ) - (lcfsrPreTxGen arr tx t : ℝ) + 1
      else lcfsrAge arr tx (0, none) t + 1 := by
  rcases lcfsrTrajectory_eq_genState arr tx t with ⟨hΔ, hle, hbuf, hg_le⟩
  rw [lcfsrAge_apply, lcfsrTrajectory_succ, lcfsrStep_def, lcfsrDelivered_apply,
    lcfsrPreTxBufferNonempty_apply, lcfsrPreTxGen_def, lcfsrAge_apply]
  cases harr : arr t <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.false_or,
    lcfsrPostArrivalBuffer_apply]
  · cases hg : (lcfsrGenState arr tx t).1 with
    | none =>
      rw [hbuf, hg]; simp
    | some g =>
      have hgt : g ≤ t := hg_le g (by rw [hg]; rfl)
      rw [hbuf, hg]
      cases htx : tx t <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_some,
        Bool.and_false, Bool.and_true, Option.getD_some, Option.map_some]
      · simp [Nat.cast_add, Nat.cast_one]
      · rw [Nat.cast_add, Nat.cast_sub hgt, Nat.cast_one]
  · cases htx : tx t <;> simp [Nat.cast_add, Nat.cast_one]

end Papers.arxiv_2109_08825
