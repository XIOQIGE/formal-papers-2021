module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert R. Nerem, Daya R. Gaur, "Conditions
   for Advantageous Quantum Bitcoin Mining", arXiv:2110.00878, https://arxiv.org/abs/2110.00878.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.HittingTime
public import Papers.arxiv_2110_00878.GroverMining

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Bitcoin Mining Markov Chain and Success Probability (`arXiv:2110.00878`)

This module formalizes the 8-state discrete-time Markov chain for peaceful and aggressive quantum
Bitcoin mining (Section 3.2, Figure 1 / `fig:markov`), Lemma 1 (the absorption probability
`p₁₄`), Theorem 2 (`thm:success`, total success probability `P = p₁₄ + p₁₈`), and the
small-computational-power approximations `p̃₁₄`, `p̃₁₈`, and `P̃` (`eq:probility of success`,
Section 4.1.2) from Robert R. Nerem and Daya R. Gaur, *"Conditions for Advantageous Quantum
Bitcoin Mining"* (`arXiv:2110.00878`).

## Main definitions

* `Papers.arxiv_2110_00878.MiningState`: the 8 states `(1)`–`(8)` of Figure 1 (`fig:markov`).
* `Papers.arxiv_2110_00878.miningMarkovChain`: the `Cslib.Probability.MarkovChain MiningState`
  transition kernel with transition probabilities `μ, ν, φ, γ ∈ [0, 1]`.
* `Papers.arxiv_2110_00878.p14`, `p12`, `p18`, `successProb`: closed-form absorption and
  hitting probabilities.
* `Papers.arxiv_2110_00878.approxP14`, `approxP18`, `approxSuccessProb`: closed-form
  small-computational-power approximations (`eq:probility of success`).

## Main results

* `Papers.arxiv_2110_00878.firstHit_s4_tsum` and `Papers.arxiv_2110_00878.tendsto_pow_s1_s4`:
  **Lemma 1** (exact first-hitting series and infinite-step absorption limit `p₁₄`).
* `Papers.arxiv_2110_00878.firstHit_s2_tsum`, `Papers.arxiv_2110_00878.firstHit_s8_tsum`,
  `Papers.arxiv_2110_00878.tendsto_pow_s1_s8`, and
  `Papers.arxiv_2110_00878.tendsto_pow_s1_success`: **Theorem 2** (`thm:success`,
  `P = p₁₄ + p₁₈` and `p₁₂ = 1 - p₁₄`).
* `Papers.arxiv_2110_00878.approxP14_eq_p14`, `Papers.arxiv_2110_00878.approxP18_eq_p18`, and
  `Papers.arxiv_2110_00878.approxSuccessProb_eq_successProb`: exact substitution identities
  yielding `eq:probility of success`.
-/

public section

namespace Papers.arxiv_2110_00878

open Cslib.Probability Cslib.Probability.MarkovChain Filter Finset Topology
open scoped ENNReal

/-! ### The 8-State Quantum Mining Markov Chain (Section 3.2, Figure 1 / `fig:markov`) -/

/-- The eight states `(1)`–`(8)` of the quantum Bitcoin mining Markov chain (Figure 1,
`fig:markov`). -/
inductive MiningState : Type
  /-- State `(1)`: initial state (start of a round of `K` Grover iterations). -/
  | s1
  /-- State `(2)`: a classical miner found a valid block before time `T`. -/
  | s2
  /-- State `(3)`: no classical miner found a block before time `T`. -/
  | s3
  /-- State `(4)`: quantum miner finds a valid block at time `T` (absorbing success). -/
  | s4
  /-- State `(5)`: aggressive measurement fails; classical block accepted (absorbing failure). -/
  | s5
  /-- State `(6)`: aggressive measurement finds a valid block, creating a fork. -/
  | s6
  /-- State `(7)`: classical block wins the fork (absorbing failure). -/
  | s7
  /-- State `(8)`: quantum miner's block wins the fork (absorbing success). -/
  | s8
  deriving DecidableEq, Repr

instance : Fintype MiningState where
  elems := {.s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8}
  complete := by
    intro s
    cases s <;> simp

/-- Expanding a finite sum over the 8 states of `MiningState`. -/
theorem sum_miningState {α : Type*} [AddCommMonoid α] (f : MiningState → α) :
    ∑ s : MiningState, f s =
      f .s1 + f .s2 + f .s3 + f .s4 + f .s5 + f .s6 + f .s7 + f .s8 := by
  change ∑ s ∈ ({.s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8} : Finset MiningState), f s = _
  simp [Finset.sum_insert, add_assoc]

/-- Two-point probability mass function placing mass `p` on `a` and `1 - p` on `b`. -/
private noncomputable def twoStatePMF (a b : MiningState) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF MiningState :=
  ⟨fun s ↦ (if s = a then ENNReal.ofReal p else 0) +
      (if s = b then ENNReal.ofReal (1 - p) else 0), by
    have hsum : ∑ s : MiningState,
        ((if s = a then ENNReal.ofReal p else 0) +
          (if s = b then ENNReal.ofReal (1 - p) else 0)) = 1 := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

private theorem twoStatePMF_apply (a b s : MiningState) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoStatePMF a b p hp0 hp1 s =
      (if s = a then ENNReal.ofReal p else 0) +
        (if s = b then ENNReal.ofReal (1 - p) else 0) :=
  rfl

/-- The discrete-time Markov chain for quantum Bitcoin mining (Figure 1, `fig:markov`), built on
`Cslib.Probability.MarkovChain`. Setting `φ = 0` specializes to peaceful mining. -/
noncomputable def miningMarkovChain {μ ν φ γ : ℝ}
    (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    MarkovChain MiningState where
  step
    | .s1 => twoStatePMF .s2 .s3 μ hμ.1 hμ.2
    | .s2 => twoStatePMF .s6 .s5 φ hφ.1 hφ.2
    | .s3 => twoStatePMF .s4 .s1 ν hν.1 hν.2
    | .s4 => PMF.pure .s4
    | .s5 => PMF.pure .s5
    | .s6 => twoStatePMF .s8 .s7 γ hγ.1 hγ.2
    | .s7 => PMF.pure .s7
    | .s8 => PMF.pure .s8

/-- Transition probabilities from state `(1)`: `μ` to `(2)` and `1 - μ` to `(3)`. -/
theorem miningMarkovChain_apply_s1 {μ ν φ γ : ℝ} (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (s : MiningState) :
    miningMarkovChain hμ hν hφ hγ .s1 s =
      (if s = .s2 then ENNReal.ofReal μ else 0) +
        (if s = .s3 then ENNReal.ofReal (1 - μ) else 0) :=
  twoStatePMF_apply .s2 .s3 s μ hμ.1 hμ.2

/-- Transition probabilities from state `(2)`: `φ` to `(6)` and `1 - φ` to `(5)`. -/
theorem miningMarkovChain_apply_s2 {μ ν φ γ : ℝ} (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (s : MiningState) :
    miningMarkovChain hμ hν hφ hγ .s2 s =
      (if s = .s6 then ENNReal.ofReal φ else 0) +
        (if s = .s5 then ENNReal.ofReal (1 - φ) else 0) :=
  twoStatePMF_apply .s6 .s5 s φ hφ.1 hφ.2

/-- Transition probabilities from state `(3)`: `ν` to `(4)` and `1 - ν` to `(1)`. -/
theorem miningMarkovChain_apply_s3 {μ ν φ γ : ℝ} (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (s : MiningState) :
    miningMarkovChain hμ hν hφ hγ .s3 s =
      (if s = .s4 then ENNReal.ofReal ν else 0) +
        (if s = .s1 then ENNReal.ofReal (1 - ν) else 0) :=
  twoStatePMF_apply .s4 .s1 s ν hν.1 hν.2

/-- State `(4)` is absorbing (self-loop of weight `1`). -/
theorem miningMarkovChain_apply_s4 {μ ν φ γ : ℝ} (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (s : MiningState) :
    miningMarkovChain hμ hν hφ hγ .s4 s = if s = .s4 then 1 else 0 := by
  change PMF.pure .s4 s = _
  simp [PMF.pure_apply]

/-- State `(5)` is absorbing (self-loop of weight `1`). -/
theorem miningMarkovChain_apply_s5 {μ ν φ γ : ℝ} (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (s : MiningState) :
    miningMarkovChain hμ hν hφ hγ .s5 s = if s = .s5 then 1 else 0 := by
  change PMF.pure .s5 s = _
  simp [PMF.pure_apply]

/-- Transition probabilities from state `(6)`: `γ` to `(8)` and `1 - γ` to `(7)`. -/
theorem miningMarkovChain_apply_s6 {μ ν φ γ : ℝ} (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (s : MiningState) :
    miningMarkovChain hμ hν hφ hγ .s6 s =
      (if s = .s8 then ENNReal.ofReal γ else 0) +
        (if s = .s7 then ENNReal.ofReal (1 - γ) else 0) :=
  twoStatePMF_apply .s8 .s7 s γ hγ.1 hγ.2

/-- State `(7)` is absorbing (self-loop of weight `1`). -/
theorem miningMarkovChain_apply_s7 {μ ν φ γ : ℝ} (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (s : MiningState) :
    miningMarkovChain hμ hν hφ hγ .s7 s = if s = .s7 then 1 else 0 := by
  change PMF.pure .s7 s = _
  simp [PMF.pure_apply]

/-- State `(8)` is absorbing (self-loop of weight `1`). -/
theorem miningMarkovChain_apply_s8 {μ ν φ γ : ℝ} (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (s : MiningState) :
    miningMarkovChain hμ hν hφ hγ .s8 s = if s = .s8 then 1 else 0 := by
  change PMF.pure .s8 s = _
  simp [PMF.pure_apply]

/-! ### Closed-Form Absorption and Success Probabilities (Section 4.1.2) -/

/-- Closed-form probability `p₁₄ = ν(1 - μ) / (1 - (1 - μ)(1 - ν))` of ending in state `(4)`
(Lemma 1). -/
noncomputable def p14 (μ ν : ℝ) : ℝ :=
  ν * (1 - μ) / (1 - (1 - μ) * (1 - ν))

/-- Closed-form rational expression for `p₁₄`. -/
theorem p14_eq (μ ν : ℝ) : p14 μ ν = ν * (1 - μ) / (1 - (1 - μ) * (1 - ν)) := by rfl

/-- Closed-form probability `p₁₂ = 1 - p₁₄` that state `(2)` is visited from `(1)`
(proof of Theorem 2). -/
noncomputable def p12 (μ ν : ℝ) : ℝ :=
  1 - p14 μ ν

/-- Formula `p₁₂ = 1 - p₁₄`. -/
theorem p12_eq (μ ν : ℝ) : p12 μ ν = 1 - p14 μ ν := by rfl

/-- Closed-form probability `p₁₈ = (1 - p₁₄) φ γ` of ending in state `(8)` via aggressive mining
(`eq:p18`, proof of Theorem 2). -/
noncomputable def p18 (μ ν φ γ : ℝ) : ℝ :=
  (1 - p14 μ ν) * φ * γ

/-- Formula `p₁₈ = (1 - p₁₄) φ γ`. -/
theorem p18_eq (μ ν φ γ : ℝ) : p18 μ ν φ γ = (1 - p14 μ ν) * φ * γ := by rfl

/-- Total probability `P = p₁₄ + p₁₈` that the quantum miner successfully adds a block to the
blockchain (Theorem 2, `thm:success`). -/
noncomputable def successProb (μ ν φ γ : ℝ) : ℝ :=
  p14 μ ν + γ * φ * (1 - p14 μ ν)

/-- Formula `P = p₁₄ + γ φ (1 - p₁₄)` (Theorem 2, `thm:success`). -/
theorem successProb_eq (μ ν φ γ : ℝ) :
    successProb μ ν φ γ = p14 μ ν + γ * φ * (1 - p14 μ ν) := by rfl

/-- Equivalent algebraic form `p₁₂ = μ / (1 - (1 - μ)(1 - ν))` whenever `(1 - μ)(1 - ν) ≠ 1`. -/
theorem p12_eq_div {μ ν : ℝ} (hden : 1 - (1 - μ) * (1 - ν) ≠ 0) :
    p12 μ ν = μ / (1 - (1 - μ) * (1 - ν)) := by
  rw [p12, p14]
  field_simp [hden]
  ring

/-- The denominator `1 - (1 - μ)(1 - ν)` is strictly positive for `μ, ν ∈ [0, 1]` whenever at
least one of `μ, ν` is strictly positive. -/
theorem one_sub_cycle_pos {μ ν : ℝ} (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hne : 0 < μ ∨ 0 < ν) : 0 < 1 - (1 - μ) * (1 - ν) := by
  have hμ0 : 0 ≤ μ := hμ.1
  have hμ1 : μ ≤ 1 := hμ.2
  have hν0 : 0 ≤ ν := hν.1
  have hν1 : ν ≤ 1 := hν.2
  rcases hne with hpos | hpos <;> nlinarith

/-- The return-to-`(1)` loop weight `q = (1 - μ)(1 - ν)` satisfies `q < 1` under
`0 < μ ∨ 0 < ν`. -/
private theorem cycle_weight_lt_one {μ ν : ℝ} (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hne : 0 < μ ∨ 0 < ν) : (1 - μ) * (1 - ν) < 1 := by
  linarith [one_sub_cycle_pos hμ hν hne]

/-- Under `μ, ν ∈ [0, 1]` with `0 < μ ∨ 0 < ν`, `p₁₄` lies in `[0, 1]`. -/
theorem p14_mem_Icc {μ ν : ℝ} (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hne : 0 < μ ∨ 0 < ν) : p14 μ ν ∈ Set.Icc 0 1 := by
  have hden := one_sub_cycle_pos hμ hν hne
  refine ⟨?_, ?_⟩
  · rw [p14]
    exact div_nonneg (mul_nonneg hν.1 (sub_nonneg.mpr hμ.2)) hden.le
  · rw [p14, div_le_one hden]
    nlinarith [hμ.1]

/-- For peaceful mining (`φ = 0`), `p₁₈ = 0` and total success probability equals `p₁₄`
(Section 3.2). -/
theorem successProb_peaceful (μ ν γ : ℝ) : successProb μ ν 0 γ = p14 μ ν := by
  simp [successProb]

/-- Aggressive mining (`φ ≥ 0, γ ≥ 0`) achieves at least the peaceful success probability `p₁₄`
(Section 1.2). -/
theorem p14_le_successProb {μ ν φ γ : ℝ} (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hne : 0 < μ ∨ 0 < ν) (hφ0 : 0 ≤ φ) (hγ0 : 0 ≤ γ) :
    p14 μ ν ≤ successProb μ ν φ γ := by
  have hp14 := (p14_mem_Icc hμ hν hne).2
  rw [successProb]
  have hterm : 0 ≤ γ * φ * (1 - p14 μ ν) := mul_nonneg (mul_nonneg hγ0 hφ0) (sub_nonneg.mpr hp14)
  linarith

/-- The four absorbing-state probabilities sum to `1`. -/
theorem absorbing_probs_sum_eq_one (μ ν φ γ : ℝ) :
    p14 μ ν + (1 - p14 μ ν) * (1 - φ) + (1 - p14 μ ν) * φ * (1 - γ) + p18 μ ν φ γ = 1 := by
  rw [p18]
  ring

/-! ### Exact `n`-Step Transition Distributions and Limits (Lemma 1 and Theorem 2) -/

/-- Partial geometric sum `∑_{j < k} q^j`. -/
private def geomSum (q : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, q ^ j

private theorem geomSum_zero (q : ℝ) : geomSum q 0 = 0 := by
  simp [geomSum]

private theorem geomSum_succ (q : ℝ) (k : ℕ) : geomSum q (k + 1) = geomSum q k + q ^ k := by
  simp [geomSum, Finset.sum_range_succ]

private theorem tendsto_geomSum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (geomSum q) atTop (𝓝 ((1 - q)⁻¹)) :=
  (hasSum_geometric_of_lt_one hq0 hq1).tendsto_sum_nat

/-- Exact real probability distribution at even step `2 * k` starting from state `(1)`. -/
private def evenStateProb (μ ν φ γ : ℝ) (k : ℕ) : MiningState → ℝ
  | .s1 => ((1 - μ) * (1 - ν)) ^ k
  | .s2 => 0
  | .s3 => 0
  | .s4 => ν * (1 - μ) * geomSum ((1 - μ) * (1 - ν)) k
  | .s5 => μ * (1 - φ) * geomSum ((1 - μ) * (1 - ν)) k
  | .s6 => if k = 0 then 0 else μ * φ * ((1 - μ) * (1 - ν)) ^ (k - 1)
  | .s7 => μ * φ * (1 - γ) * geomSum ((1 - μ) * (1 - ν)) (k - 1)
  | .s8 => μ * φ * γ * geomSum ((1 - μ) * (1 - ν)) (k - 1)

/-- Exact real probability distribution at odd step `2 * k + 1` starting from state `(1)`. -/
private def oddStateProb (μ ν φ γ : ℝ) (k : ℕ) : MiningState → ℝ
  | .s1 => 0
  | .s2 => μ * ((1 - μ) * (1 - ν)) ^ k
  | .s3 => (1 - μ) * ((1 - μ) * (1 - ν)) ^ k
  | .s4 => ν * (1 - μ) * geomSum ((1 - μ) * (1 - ν)) k
  | .s5 => μ * (1 - φ) * geomSum ((1 - μ) * (1 - ν)) k
  | .s6 => 0
  | .s7 => μ * φ * (1 - γ) * geomSum ((1 - μ) * (1 - ν)) k
  | .s8 => μ * φ * γ * geomSum ((1 - μ) * (1 - ν)) k

private theorem pow_even_and_odd_toReal {μ ν φ γ : ℝ}
    (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (k : ℕ) :
    (∀ s, (((miningMarkovChain hμ hν hφ hγ) ^ (2 * k)) .s1 s).toReal =
      evenStateProb μ ν φ γ k s) ∧
    (∀ s, (((miningMarkovChain hμ hν hφ hγ) ^ (2 * k + 1)) .s1 s).toReal =
      oddStateProb μ ν φ γ k s) := by
  have hμ0 : 0 ≤ μ := hμ.1
  have h1μ : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2
  have hν0 : 0 ≤ ν := hν.1
  have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν.2
  have hφ0 : 0 ≤ φ := hφ.1
  have h1φ : 0 ≤ 1 - φ := sub_nonneg.mpr hφ.2
  have hγ0 : 0 ≤ γ := hγ.1
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
  have hodd_of_even :
      ∀ n, (∀ s, (((miningMarkovChain hμ hν hφ hγ) ^ (2 * n)) .s1 s).toReal =
          evenStateProb μ ν φ γ n s) →
        ∀ s, (((miningMarkovChain hμ hν hφ hγ) ^ (2 * n + 1)) .s1 s).toReal =
          oddStateProb μ ν φ γ n s := by
    intro n heven s
    rw [MarkovChain.pow_succ_apply, Cslib.Probability.PMF.bind_apply_toReal, sum_miningState]
    simp_rw [heven, evenStateProb, miningMarkovChain_apply_s1, miningMarkovChain_apply_s2,
      miningMarkovChain_apply_s3, miningMarkovChain_apply_s4,
      miningMarkovChain_apply_s5, miningMarkovChain_apply_s6, miningMarkovChain_apply_s7,
        miningMarkovChain_apply_s8]
    cases s with
    | s1 => simp [oddStateProb]
    | s2 =>
      simp only [oddStateProb, reduceCtorEq, ite_true, ite_false, add_zero, mul_zero,
        ENNReal.toReal_zero, ENNReal.toReal_ofReal hμ0]
      ring
    | s3 =>
      simp only [oddStateProb, reduceCtorEq, ite_true, ite_false, add_zero, zero_add, mul_zero,
        ENNReal.toReal_zero, ENNReal.toReal_ofReal h1μ]
      ring
    | s4 =>
      simp [oddStateProb]
    | s5 =>
      simp [oddStateProb]
    | s6 =>
      simp [oddStateProb]
    | s7 =>
      simp only [oddStateProb, reduceCtorEq, ite_true, ite_false, add_zero, zero_add, mul_zero,
        mul_one, ENNReal.toReal_zero, ENNReal.toReal_one, ENNReal.toReal_ofReal h1γ]
      cases n with
      | zero => simp [geomSum_zero]
      | succ m =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, geomSum_succ]
        ring
    | s8 =>
      simp only [oddStateProb, reduceCtorEq, ite_true, ite_false, add_zero, zero_add, mul_zero,
        mul_one, ENNReal.toReal_zero, ENNReal.toReal_one, ENNReal.toReal_ofReal hγ0]
      cases n with
      | zero => simp [geomSum_zero]
      | succ m =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, geomSum_succ]
        ring
  induction k with
  | zero =>
    have heven0 : ∀ s, (((miningMarkovChain hμ hν hφ hγ) ^ (2 * 0)) .s1 s).toReal =
        evenStateProb μ ν φ γ 0 s := by
      intro s
      simp only [mul_zero, pow_zero, MarkovChain.one_apply]
      cases s <;> simp [PMF.pure_apply, evenStateProb, geomSum_zero]
    exact ⟨heven0, hodd_of_even 0 heven0⟩
  | succ k ih =>
    have heven_succ :
        ∀ s, (((miningMarkovChain hμ hν hφ hγ) ^ (2 * (k + 1))) .s1 s).toReal =
          evenStateProb μ ν φ γ (k + 1) s := by
      intro s
      have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [hidx, MarkovChain.pow_succ_apply, Cslib.Probability.PMF.bind_apply_toReal,
        sum_miningState]
      simp_rw [ih.2, oddStateProb, miningMarkovChain_apply_s1, miningMarkovChain_apply_s2,
        miningMarkovChain_apply_s3, miningMarkovChain_apply_s4,
        miningMarkovChain_apply_s5, miningMarkovChain_apply_s6, miningMarkovChain_apply_s7,
          miningMarkovChain_apply_s8]
      cases s with
      | s1 =>
        simp only [evenStateProb, reduceCtorEq, ite_true, ite_false, add_zero, zero_add, mul_zero,
          ENNReal.toReal_zero, ENNReal.toReal_ofReal h1ν]
        rw [pow_succ]
        ring
      | s2 => simp [evenStateProb]
      | s3 => simp [evenStateProb]
      | s4 =>
        simp only [evenStateProb, reduceCtorEq, ite_true, ite_false, add_zero, zero_add, mul_zero,
          mul_one, ENNReal.toReal_zero, ENNReal.toReal_one, ENNReal.toReal_ofReal hν0,
          geomSum_succ]
        ring
      | s5 =>
        simp only [evenStateProb, reduceCtorEq, ite_true, ite_false, add_zero, zero_add, mul_zero,
          mul_one, ENNReal.toReal_zero, ENNReal.toReal_one, ENNReal.toReal_ofReal h1φ,
          geomSum_succ]
        ring
      | s6 =>
        simp only [evenStateProb, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, reduceCtorEq,
          ite_true, add_zero, zero_add, mul_zero, ENNReal.toReal_zero, ENNReal.toReal_ofReal hφ0]
        ring
      | s7 =>
        simp [evenStateProb]
      | s8 =>
        simp [evenStateProb]
    exact ⟨heven_succ, hodd_of_even (k + 1) heven_succ⟩

/-- Helper turning separate limits along `2 * k` and `2 * k + 1` into a limit along `n → ∞`. -/
private theorem tendsto_nat_of_even_odd {f : ℕ → ℝ} {L : ℝ}
    (heven : Tendsto (fun k ↦ f (2 * k)) atTop (𝓝 L))
    (hodd : Tendsto (fun k ↦ f (2 * k + 1)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := heven ε hε
  obtain ⟨N₂, hN₂⟩ := hodd ε hε
  refine ⟨2 * max N₁ N₂, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN₁ k (by omega)
  · exact hN₂ k (by omega)

/-- **Lemma 1** (infinite-step limit form): starting at state `(1)` of the quantum mining Markov
chain (with `0 < μ ∨ 0 < ν`), the probability of being in state `(4)` after `n` steps converges
to `p₁₄ = ν(1 - μ) / (1 - (1 - μ)(1 - ν))` as `n → ∞`. -/
theorem tendsto_pow_s1_s4 {μ ν φ γ : ℝ}
    (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    (hne : 0 < μ ∨ 0 < ν) :
    Tendsto (fun n ↦ (((miningMarkovChain hμ hν hφ hγ) ^ n) .s1 .s4).toReal)
      atTop (𝓝 (p14 μ ν)) := by
  have hq0 : 0 ≤ (1 - μ) * (1 - ν) := mul_nonneg (sub_nonneg.mpr hμ.2) (sub_nonneg.mpr hν.2)
  have hq1 : (1 - μ) * (1 - ν) < 1 := cycle_weight_lt_one hμ hν hne
  have hlim : Tendsto (fun k ↦ ν * (1 - μ) * geomSum ((1 - μ) * (1 - ν)) k) atTop
      (𝓝 (p14 μ ν)) := by
    rw [p14, div_eq_mul_inv]
    exact (tendsto_geomSum hq0 hq1).const_mul (ν * (1 - μ))
  refine tendsto_nat_of_even_odd ?_ ?_
  · exact hlim.congr fun k ↦ ((pow_even_and_odd_toReal hμ hν hφ hγ k).1 .s4).symm
  · exact hlim.congr fun k ↦ ((pow_even_and_odd_toReal hμ hν hφ hγ k).2 .s4).symm

/-- Exact infinite-step absorption limit at state `(8)` (`eq:p18`, proof of Theorem 2):
starting at state `(1)`, the probability of being in state `(8)` converges to
`p₁₈ = (1 - p₁₄) φ γ`. -/
theorem tendsto_pow_s1_s8 {μ ν φ γ : ℝ}
    (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    (hne : 0 < μ ∨ 0 < ν) :
    Tendsto (fun n ↦ (((miningMarkovChain hμ hν hφ hγ) ^ n) .s1 .s8).toReal)
      atTop (𝓝 (p18 μ ν φ γ)) := by
  have hq0 : 0 ≤ (1 - μ) * (1 - ν) := mul_nonneg (sub_nonneg.mpr hμ.2) (sub_nonneg.mpr hν.2)
  have hq1 : (1 - μ) * (1 - ν) < 1 := cycle_weight_lt_one hμ hν hne
  have hden : 1 - (1 - μ) * (1 - ν) ≠ 0 := (one_sub_cycle_pos hμ hν hne).ne'
  have hp18 : μ * φ * γ * (1 - (1 - μ) * (1 - ν))⁻¹ = p18 μ ν φ γ := by
    rw [p18, ← p12, p12_eq_div hden]
    ring
  have hlim : Tendsto (fun k ↦ μ * φ * γ * geomSum ((1 - μ) * (1 - ν)) k) atTop
      (𝓝 (p18 μ ν φ γ)) := by
    rw [← hp18]
    exact (tendsto_geomSum hq0 hq1).const_mul (μ * φ * γ)
  have hlim_sub : Tendsto (fun k ↦ μ * φ * γ * geomSum ((1 - μ) * (1 - ν)) (k - 1)) atTop
      (𝓝 (p18 μ ν φ γ)) :=
    hlim.comp (tendsto_sub_atTop_nat 1)
  refine tendsto_nat_of_even_odd ?_ ?_
  · exact hlim_sub.congr fun k ↦ ((pow_even_and_odd_toReal hμ hν hφ hγ k).1 .s8).symm
  · exact hlim.congr fun k ↦ ((pow_even_and_odd_toReal hμ hν hφ hγ k).2 .s8).symm

/-- **Theorem 2** (`thm:success`, infinite-step limit form): starting at state `(1)`, the total
probability `P = p₁₄ + p₁₈` of reaching a quantum-miner success state `(4)` or `(8)` equals
`ν(1 - μ) / (1 - (1 - μ)(1 - ν)) + γ φ (1 - ν(1 - μ) / (1 - (1 - μ)(1 - ν)))`. -/
theorem tendsto_pow_s1_success {μ ν φ γ : ℝ}
    (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    (hne : 0 < μ ∨ 0 < ν) :
    Tendsto
      (fun n ↦
        (((miningMarkovChain hμ hν hφ hγ) ^ n) .s1 .s4).toReal +
          (((miningMarkovChain hμ hν hφ hγ) ^ n) .s1 .s8).toReal)
      atTop (𝓝 (successProb μ ν φ γ)) := by
  have hsum := (tendsto_pow_s1_s4 hμ hν hφ hγ hne).add (tendsto_pow_s1_s8 hμ hν hφ hγ hne)
  have heq : p14 μ ν + p18 μ ν φ γ = successProb μ ν φ γ := by
    rw [p18, successProb]
    ring
  simpa [heq] using hsum

/-! ### Exact First-Hitting Path Probabilities via `Cslib.Probability.MarkovChain.firstHit` -/

/-- Splitting an `ℝ≥0∞` series over `ℕ` into even and odd indices. -/
private theorem tsum_nat_even_add_odd (f : ℕ → ℝ≥0∞) :
    ∑' n, f n = (∑' k, f (2 * k)) + ∑' k, f (2 * k + 1) := by
  rw [← (Nat.divModEquiv 2).symm.tsum_eq, tsum_prod', ← tsum_add]
  refine tsum_congr fun k ↦ ?_
  rw [tsum_fintype, Fin.sum_univ_two]
  simp [Nat.divModEquiv, mul_comm]

/-- A chain starting at state `v` hits `v` for the first time at step `0` with probability `1`. -/
private theorem firstHit_self_zero (P : MarkovChain MiningState) (v : MiningState) :
    firstHit P v 0 v = 1 := by
  have h := sum_firstHit_add_survival (P := P) v 0 v
  simpa [survival_self] using h

/-- Exact first-hitting distribution of state `(4)` from `(1)` and `(3)` (proof of Lemma 1):
state `(4)` is first reached from `(1)` only at even steps `2k + 2` with probability
`ν (1 - μ) ((1 - μ)(1 - ν))^k`. -/
theorem firstHit_s4_formulas {μ ν φ γ : ℝ}
    (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    (∀ t,
      firstHit (miningMarkovChain hμ hν hφ hγ) .s4 t .s2 = 0 ∧
      firstHit (miningMarkovChain hμ hν hφ hγ) .s4 t .s5 = 0 ∧
      firstHit (miningMarkovChain hμ hν hφ hγ) .s4 t .s6 = 0 ∧
      firstHit (miningMarkovChain hμ hν hφ hγ) .s4 t .s7 = 0 ∧
      firstHit (miningMarkovChain hμ hν hφ hγ) .s4 t .s8 = 0) ∧
    (∀ k,
      firstHit (miningMarkovChain hμ hν hφ hγ) .s4 (2 * k + 1) .s1 = 0 ∧
      firstHit (miningMarkovChain hμ hν hφ hγ) .s4 (2 * k + 1) .s3 =
        ENNReal.ofReal (ν * ((1 - μ) * (1 - ν)) ^ k) ∧
      firstHit (miningMarkovChain hμ hν hφ hγ) .s4 (2 * k + 2) .s1 =
        ENNReal.ofReal (ν * (1 - μ) * ((1 - μ) * (1 - ν)) ^ k) ∧
      firstHit (miningMarkovChain hμ hν hφ hγ) .s4 (2 * k + 2) .s3 = 0) := by
  have hdead : ∀ t,
      firstHit (miningMarkovChain hμ hν hφ hγ) .s4 t .s2 = 0 ∧
      firstHit (miningMarkovChain hμ hν hφ hγ) .s4 t .s5 = 0 ∧
      firstHit (miningMarkovChain hμ hν hφ hγ) .s4 t .s6 = 0 ∧
      firstHit (miningMarkovChain hμ hν hφ hγ) .s4 t .s7 = 0 ∧
      firstHit (miningMarkovChain hμ hν hφ hγ) .s4 t .s8 = 0 := by
    intro t
    induction t with
    | zero =>
      refine ⟨firstHit_zero_of_ne (by decide), firstHit_zero_of_ne (by decide),
        firstHit_zero_of_ne (by decide), firstHit_zero_of_ne (by decide),
        firstHit_zero_of_ne (by decide)⟩
    | succ t ih =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [firstHit_succ_of_ne (by decide), sum_miningState]
        simp [miningMarkovChain_apply_s2, ih.2.1, ih.2.2.1]
      · rw [firstHit_succ_of_ne (by decide), sum_miningState]
        simp [miningMarkovChain_apply_s5, ih.2.1]
      · rw [firstHit_succ_of_ne (by decide), sum_miningState]
        simp [miningMarkovChain_apply_s6, ih.2.2.2.1, ih.2.2.2.2]
      · rw [firstHit_succ_of_ne (by decide), sum_miningState]
        simp [miningMarkovChain_apply_s7, ih.2.2.2.1]
      · rw [firstHit_succ_of_ne (by decide), sum_miningState]
        simp [miningMarkovChain_apply_s8, ih.2.2.2.2]
  refine ⟨hdead, fun k ↦ ?_⟩
  have h1m : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2
  have h1n : 0 ≤ 1 - ν := sub_nonneg.mpr hν.2
  induction k with
  | zero =>
    have h11 : firstHit (miningMarkovChain hμ hν hφ hγ) .s4 1 .s1 = 0 := by
      rw [firstHit_succ_of_ne (by decide), sum_miningState]
      simp [miningMarkovChain_apply_s1, (hdead 0).1,
        firstHit_zero_of_ne (by decide : MiningState.s3 ≠ .s4)]
    have h31 : firstHit (miningMarkovChain hμ hν hφ hγ) .s4 1 .s3 = ENNReal.ofReal ν := by
      rw [firstHit_succ_of_ne (by decide), sum_miningState]
      simp [miningMarkovChain_apply_s3, firstHit_zero_of_ne (by decide : MiningState.s1 ≠
        .s4), firstHit_self_zero]
    have h12 : firstHit (miningMarkovChain hμ hν hφ hγ) .s4 2 .s1 =
        ENNReal.ofReal (ν * (1 - μ)) := by
      rw [firstHit_succ_of_ne (by decide), sum_miningState]
      simp [miningMarkovChain_apply_s1, (hdead 1).1, h31, ← ENNReal.ofReal_mul h1m, mul_comm]
    have h32 : firstHit (miningMarkovChain hμ hν hφ hγ) .s4 2 .s3 = 0 := by
      rw [firstHit_succ_of_ne (by decide), sum_miningState]
      simp [miningMarkovChain_apply_s3, firstHit_self_succ, h11]
    simpa using ⟨h11, h31, h12, h32⟩
  | succ k ih =>
    have hodd1 : firstHit (miningMarkovChain hμ hν hφ hγ) .s4 (2 * (k + 1) + 1) .s1 = 0 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, firstHit_succ_of_ne (by decide),
        sum_miningState]
      simp [miningMarkovChain_apply_s1, (hdead (2 * k + 2)).1, ih.2.2.2]
    have hodd3 : firstHit (miningMarkovChain hμ hν hφ hγ) .s4 (2 * (k + 1) + 1) .s3 =
        ENNReal.ofReal (ν * ((1 - μ) * (1 - ν)) ^ (k + 1)) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, firstHit_succ_of_ne (by decide),
        sum_miningState]
      simp only [miningMarkovChain_apply_s3, reduceCtorEq, ite_true, ite_false, add_zero, zero_add,
        zero_mul,
        firstHit_self_succ, mul_zero, ih.2.2.1, ← ENNReal.ofReal_mul h1n]
      congr 1
      rw [pow_succ]
      ring
    have heven1 : firstHit (miningMarkovChain hμ hν hφ hγ) .s4 (2 * (k + 1) + 2) .s1 =
        ENNReal.ofReal (ν * (1 - μ) * ((1 - μ) * (1 - ν)) ^ (k + 1)) := by
      rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by ring, firstHit_succ_of_ne (by decide),
        sum_miningState]
      simp only [miningMarkovChain_apply_s1, reduceCtorEq, ite_true, ite_false, add_zero, zero_add,
        zero_mul,
        (hdead (2 * (k + 1) + 1)).1, mul_zero, hodd3, ← ENNReal.ofReal_mul h1m]
      congr 1
      ring
    have heven3 : firstHit (miningMarkovChain hμ hν hφ hγ) .s4 (2 * (k + 1) + 2) .s3 = 0 := by
      rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by ring, firstHit_succ_of_ne (by decide),
        sum_miningState]
      simp [miningMarkovChain_apply_s3, firstHit_self_succ, hodd1]
    exact ⟨hodd1, hodd3, heven1, heven3⟩

/-- **Lemma 1** (`firstHit` geometric-series form): summing the exact first-hitting probabilities
of state `(4)` from state `(1)` over all step counts yields `ENNReal.ofReal (p14 μ ν)`. -/
theorem firstHit_s4_tsum {μ ν φ γ : ℝ}
    (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    (hne : 0 < μ ∨ 0 < ν) :
    ∑' t, firstHit (miningMarkovChain hμ hν hφ hγ) .s4 t .s1 = ENNReal.ofReal (p14 μ ν) := by
  have hf := (firstHit_s4_formulas hμ hν hφ hγ).2
  have hq0 : 0 ≤ (1 - μ) * (1 - ν) := mul_nonneg (sub_nonneg.mpr hμ.2) (sub_nonneg.mpr hν.2)
  have hq1 : (1 - μ) * (1 - ν) < 1 := cycle_weight_lt_one hμ hν hne
  rw [tsum_nat_even_add_odd]
  have hodd : ∑' k, firstHit (miningMarkovChain hμ hν hφ hγ) .s4 (2 * k + 1) .s1 = 0 := by
    simp [fun k ↦ (hf k).1]
  rw [hodd, add_zero, tsum_eq_zero_add' CompleteLattice.summable, mul_zero,
    firstHit_zero_of_ne (by decide), zero_add]
  have heven : (fun k ↦ firstHit (miningMarkovChain hμ hν hφ hγ) .s4 (2 * (k + 1)) .s1) =
      fun k ↦ ENNReal.ofReal (ν * (1 - μ) * ((1 - μ) * (1 - ν)) ^ k) := by
    funext k
    exact (hf k).2.2.1
  rw [heven]
  have hsum : HasSum (fun k : ℕ ↦ ν * (1 - μ) * ((1 - μ) * (1 - ν)) ^ k) (p14 μ ν) := by
    rw [p14, div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hq0 hq1).mul_left (ν * (1 - μ))
  have hnn : ∀ k : ℕ, 0 ≤ ν * (1 - μ) * ((1 - μ) * (1 - ν)) ^ k := fun k ↦
    mul_nonneg (mul_nonneg hν.1 (sub_nonneg.mpr hμ.2)) (pow_nonneg hq0 k)
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable]

/-- Exact first-hitting distribution of state `(2)` from `(1)` and `(3)` (proof of Theorem 2). -/
theorem firstHit_s2_formulas {μ ν φ γ : ℝ}
    (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    (∀ t, firstHit (miningMarkovChain hμ hν hφ hγ) .s2 t .s4 = 0) ∧
    (∀ k,
      firstHit (miningMarkovChain hμ hν hφ hγ) .s2 (2 * k + 1) .s1 =
        ENNReal.ofReal (μ * ((1 - μ) * (1 - ν)) ^ k) ∧
      firstHit (miningMarkovChain hμ hν hφ hγ) .s2 (2 * k + 1) .s3 = 0 ∧
      firstHit (miningMarkovChain hμ hν hφ hγ) .s2 (2 * k + 2) .s1 = 0 ∧
      firstHit (miningMarkovChain hμ hν hφ hγ) .s2 (2 * k + 2) .s3 =
        ENNReal.ofReal (μ * (1 - ν) * ((1 - μ) * (1 - ν)) ^ k)) := by
  have hs4 : ∀ t, firstHit (miningMarkovChain hμ hν hφ hγ) .s2 t .s4 = 0 := by
    intro t
    induction t with
    | zero => exact firstHit_zero_of_ne (by decide)
    | succ t ih =>
      rw [firstHit_succ_of_ne (by decide), sum_miningState]
      simp [miningMarkovChain_apply_s4, ih]
  refine ⟨hs4, fun k ↦ ?_⟩
  have h1m : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2
  have h1n : 0 ≤ 1 - ν := sub_nonneg.mpr hν.2
  induction k with
  | zero =>
    have h11 : firstHit (miningMarkovChain hμ hν hφ hγ) .s2 1 .s1 = ENNReal.ofReal μ := by
      rw [firstHit_succ_of_ne (by decide), sum_miningState]
      simp [miningMarkovChain_apply_s1, firstHit_zero_of_ne (by decide : MiningState.s3 ≠
        .s2), firstHit_self_zero]
    have h31 : firstHit (miningMarkovChain hμ hν hφ hγ) .s2 1 .s3 = 0 := by
      rw [firstHit_succ_of_ne (by decide), sum_miningState]
      simp [miningMarkovChain_apply_s3, hs4 0, firstHit_zero_of_ne (by decide : MiningState.s1 ≠
        .s2)]
    have h12 : firstHit (miningMarkovChain hμ hν hφ hγ) .s2 2 .s1 = 0 := by
      rw [firstHit_succ_of_ne (by decide), sum_miningState]
      simp [miningMarkovChain_apply_s1, firstHit_self_succ, h31]
    have h32 : firstHit (miningMarkovChain hμ hν hφ hγ) .s2 2 .s3 =
        ENNReal.ofReal (μ * (1 - ν)) := by
      rw [firstHit_succ_of_ne (by decide), sum_miningState]
      simp [miningMarkovChain_apply_s3, hs4 1, h11, ← ENNReal.ofReal_mul h1n, mul_comm]
    simpa using ⟨h11, h31, h12, h32⟩
  | succ k ih =>
    have hodd1 : firstHit (miningMarkovChain hμ hν hφ hγ) .s2 (2 * (k + 1) + 1) .s1 =
        ENNReal.ofReal (μ * ((1 - μ) * (1 - ν)) ^ (k + 1)) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, firstHit_succ_of_ne (by decide),
        sum_miningState]
      simp only [miningMarkovChain_apply_s1, reduceCtorEq, ite_true, ite_false, add_zero, zero_add,
        zero_mul,
        firstHit_self_succ, mul_zero, ih.2.2.2, ← ENNReal.ofReal_mul h1m]
      congr 1
      rw [pow_succ]
      ring
    have hodd3 : firstHit (miningMarkovChain hμ hν hφ hγ) .s2 (2 * (k + 1) + 1) .s3 = 0 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, firstHit_succ_of_ne (by decide),
        sum_miningState]
      simp [miningMarkovChain_apply_s3, hs4 (2 * k + 2), ih.2.2.1]
    have heven1 : firstHit (miningMarkovChain hμ hν hφ hγ) .s2 (2 * (k + 1) + 2) .s1 = 0 := by
      rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by ring, firstHit_succ_of_ne (by decide),
        sum_miningState]
      simp [miningMarkovChain_apply_s1, firstHit_self_succ, hodd3]
    have heven3 : firstHit (miningMarkovChain hμ hν hφ hγ) .s2 (2 * (k + 1) + 2) .s3 =
        ENNReal.ofReal (μ * (1 - ν) * ((1 - μ) * (1 - ν)) ^ (k + 1)) := by
      rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by ring, firstHit_succ_of_ne (by decide),
        sum_miningState]
      simp only [miningMarkovChain_apply_s3, reduceCtorEq, ite_true, ite_false, add_zero, zero_add,
        zero_mul,
        hs4 (2 * (k + 1) + 1), mul_zero, hodd1, ← ENNReal.ofReal_mul h1n]
      congr 1
      ring
    exact ⟨hodd1, hodd3, heven1, heven3⟩

/-- Proof step of Theorem 2 (`p₁₂ = 1 - p₁₄`): the total probability of ever visiting state `(2)`
from state `(1)` equals `ENNReal.ofReal (1 - p14 μ ν)`. -/
theorem firstHit_s2_tsum {μ ν φ γ : ℝ}
    (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    (hne : 0 < μ ∨ 0 < ν) :
    ∑' t, firstHit (miningMarkovChain hμ hν hφ hγ) .s2 t .s1 = ENNReal.ofReal (1 - p14 μ ν) := by
  have hf := (firstHit_s2_formulas hμ hν hφ hγ).2
  have hq0 : 0 ≤ (1 - μ) * (1 - ν) := mul_nonneg (sub_nonneg.mpr hμ.2) (sub_nonneg.mpr hν.2)
  have hq1 : (1 - μ) * (1 - ν) < 1 := cycle_weight_lt_one hμ hν hne
  have hden : 1 - (1 - μ) * (1 - ν) ≠ 0 := (one_sub_cycle_pos hμ hν hne).ne'
  rw [tsum_nat_even_add_odd]
  have heven : ∑' k, firstHit (miningMarkovChain hμ hν hφ hγ) .s2 (2 * k) .s1 = 0 := by
    rw [tsum_eq_zero_add' CompleteLattice.summable, mul_zero, firstHit_zero_of_ne (by decide),
      zero_add]
    have hz : ∀ k, firstHit (miningMarkovChain hμ hν hφ hγ) .s2 (2 * (k + 1)) .s1 = 0 :=
      fun k ↦ (hf k).2.2.1
    simp [hz]
  rw [heven, zero_add]
  simp_rw [fun k ↦ (hf k).1]
  have hsum : HasSum (fun k : ℕ ↦ μ * ((1 - μ) * (1 - ν)) ^ k) (1 - p14 μ ν) := by
    rw [← p12, p12_eq_div hden, div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hq0 hq1).mul_left μ
  have hnn : ∀ k : ℕ, 0 ≤ μ * ((1 - μ) * (1 - ν)) ^ k := fun k ↦
    mul_nonneg hμ.1 (pow_nonneg hq0 k)
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable]

/-- Exact first-hitting distribution of state `(8)` from `(1)` (`eq:p18`, proof of Theorem 2). -/
theorem firstHit_s8_tsum {μ ν φ γ : ℝ}
    (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1)
    (hφ : φ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    (hne : 0 < μ ∨ 0 < ν) :
    ∑' t, firstHit (miningMarkovChain hμ hν hφ hγ) .s8 t .s1 = ENNReal.ofReal (p18 μ ν φ γ) := by
  let P := miningMarkovChain hμ hν hφ hγ
  have hdead : ∀ t, firstHit P .s8 t .s4 = 0 ∧ firstHit P .s8 t .s5 = 0 ∧
      firstHit P .s8 t .s7 = 0 := by
    intro t
    induction t with
    | zero =>
      exact ⟨firstHit_zero_of_ne (by decide), firstHit_zero_of_ne (by decide),
        firstHit_zero_of_ne (by decide)⟩
    | succ t ih =>
      refine ⟨?_, ?_, ?_⟩
      · rw [firstHit_succ_of_ne (by decide), sum_miningState]; simp [P, miningMarkovChain_apply_s4,
        ih.1]
      · rw [firstHit_succ_of_ne (by decide), sum_miningState]; simp [P, miningMarkovChain_apply_s5,
        ih.2.1]
      · rw [firstHit_succ_of_ne (by decide), sum_miningState]; simp [P, miningMarkovChain_apply_s7,
        ih.2.2]
  have hs6 : ∀ t, firstHit P .s8 t .s6 = if t = 1 then ENNReal.ofReal γ else 0 := by
    intro t
    cases t with
    | zero => simp [firstHit_zero_of_ne (by decide : MiningState.s6 ≠ .s8)]
    | succ t =>
      cases t with
      | zero =>
        rw [firstHit_succ_of_ne (by decide), sum_miningState]
        simp [P, miningMarkovChain_apply_s6, (hdead 0).2.2, firstHit_self_zero]
      | succ t =>
        rw [firstHit_succ_of_ne (by decide), sum_miningState]
        simp [P, miningMarkovChain_apply_s6, (hdead (t + 1)).2.2, firstHit_self_succ]
  have hs2 : ∀ t, firstHit P .s8 t .s2 = if t = 2 then ENNReal.ofReal (φ * γ) else 0 := by
    intro t
    cases t with
    | zero => simp [firstHit_zero_of_ne (by decide : MiningState.s2 ≠ .s8)]
    | succ t =>
      rw [firstHit_succ_of_ne (by decide), sum_miningState]
      simp only [P, miningMarkovChain_apply_s2, reduceCtorEq, ite_true, ite_false, add_zero,
        zero_add, zero_mul,
        (hdead t).2.1, mul_zero, hs6 t]
      cases t with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp [← ENNReal.ofReal_mul hφ.1]
        | succ m => simp
  have hs1_shift : ∀ t,
      firstHit P .s8 (t + 2) .s1 = firstHit P .s2 t .s1 * ENNReal.ofReal (φ * γ) ∧
      firstHit P .s8 (t + 2) .s3 = firstHit P .s2 t .s3 * ENNReal.ofReal (φ * γ) := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [zero_add, firstHit_succ_of_ne (by decide), sum_miningState]
        have h31 : firstHit P .s8 1 .s3 = 0 := by
          rw [firstHit_succ_of_ne (by decide), sum_miningState]
          simp [P, miningMarkovChain_apply_s3, (hdead 0).1,
            firstHit_zero_of_ne (by decide : MiningState.s1 ≠ .s8)]
        simp [P, miningMarkovChain_apply_s1, hs2 1, h31,
          firstHit_zero_of_ne (by decide : MiningState.s1 ≠ .s2)]
      · rw [zero_add, firstHit_succ_of_ne (by decide), sum_miningState]
        have h11 : firstHit P .s8 1 .s1 = 0 := by
          rw [firstHit_succ_of_ne (by decide), sum_miningState]
          simp [P, miningMarkovChain_apply_s1, hs2 0,
            firstHit_zero_of_ne (by decide : MiningState.s3 ≠ .s8)]
        simp [P, miningMarkovChain_apply_s3, (hdead 1).1, h11,
          firstHit_zero_of_ne (by decide : MiningState.s3 ≠ .s2)]
    | succ t ih =>
      refine ⟨?_, ?_⟩
      · rw [show t + 1 + 2 = (t + 2) + 1 by ring, firstHit_succ_of_ne (by decide),
          firstHit_succ_of_ne (by decide), sum_miningState, sum_miningState]
        simp only [P, miningMarkovChain_apply_s1, reduceCtorEq, ite_true, ite_false, add_zero,
          zero_add, zero_mul,
          hs2 (t + 2), ih.2]
        cases t with
        | zero =>
          simp [firstHit_self_zero, firstHit_zero_of_ne (by decide : MiningState.s3 ≠ .s2)]
        | succ m =>
          simp [firstHit_self_succ, mul_assoc]
      · rw [show t + 1 + 2 = (t + 2) + 1 by ring, firstHit_succ_of_ne (by decide),
          firstHit_succ_of_ne (by decide), sum_miningState, sum_miningState]
        have hs4z : firstHit P .s2 t .s4 = 0 := (firstHit_s2_formulas hμ hν hφ hγ).1 t
        simp [P, miningMarkovChain_apply_s3, (hdead (t + 2)).1, hs4z, ih.1, mul_assoc]
  have h10 : firstHit P .s8 0 .s1 = 0 := firstHit_zero_of_ne (by decide)
  have h11 : firstHit P .s8 1 .s1 = 0 := by
    rw [firstHit_succ_of_ne (by decide), sum_miningState]
    simp [P, miningMarkovChain_apply_s1, hs2 0, firstHit_zero_of_ne (by decide : MiningState.s3 ≠
      .s8)]
  change ∑' t, firstHit P .s8 t .s1 = ENNReal.ofReal (p18 μ ν φ γ)
  rw [tsum_eq_zero_add' CompleteLattice.summable, h10, zero_add,
    tsum_eq_zero_add' CompleteLattice.summable, h11, zero_add]
  have hfun : (fun t ↦ firstHit P .s8 (t + 1 + 1) .s1) =
      fun t ↦ firstHit P .s2 t .s1 * ENNReal.ofReal (φ * γ) := by
    funext t
    exact (hs1_shift t).1
  rw [hfun, ENNReal.tsum_mul_right, firstHit_s2_tsum hμ hν hφ hγ hne,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr (p14_mem_Icc hμ hν hne).2), p18, mul_assoc]

/-! ### Small-Computational-Power Closed-Form Approximations (`eq:probility of success`) -/

/-- Closed-form approximation `p̃₁₄` obtained by substituting `μ = 1 - e^{-λ K / r}` and
`ν̃ = 4 m K² / D` into `p₁₄` (Section 4.1.2). -/
noncomputable def approxP14 (D m r lam K : ℝ) : ℝ :=
  (4 * m * K ^ 2 / D) * Real.exp (-(lam * K / r)) /
    (1 - Real.exp (-(lam * K / r)) * (1 - 4 * m * K ^ 2 / D))

/-- Explicit rational-exponential formula for `approxP14`. -/
theorem approxP14_eq_div (D m r lam K : ℝ) :
    approxP14 D m r lam K =
      (4 * m * K ^ 2 / D) * Real.exp (-(lam * K / r)) /
        (1 - Real.exp (-(lam * K / r)) * (1 - 4 * m * K ^ 2 / D)) := by rfl

/-- Closed-form approximation `p̃₁₈` obtained by substituting `μ`, `ν̃`, and `φ̃` (at `T = K / r`)
into `p₁₈` (Section 4.1.2). -/
noncomputable def approxP18 (D m r lam γ K : ℝ) : ℝ :=
  (1 - approxP14 D m r lam K) *
    (4 * m * r ^ 2 * γ / (D * lam ^ 2 * (1 - Real.exp (-(lam * K / r))))) *
      (Real.exp (-(K * lam / r)) * (-(K * lam / r) * (K * lam / r + 2) - 2) + 2)

/-- Explicit formula for `approxP18`. -/
theorem approxP18_eq (D m r lam γ K : ℝ) :
    approxP18 D m r lam γ K =
      (1 - approxP14 D m r lam K) *
        (4 * m * r ^ 2 * γ / (D * lam ^ 2 * (1 - Real.exp (-(lam * K / r))))) *
          (Real.exp (-(K * lam / r)) * (-(K * lam / r) * (K * lam / r + 2) - 2) + 2) := by rfl

/-- Closed-form approximation `P̃ = p̃₁₄ + p̃₁₈` to the total quantum mining success probability
(`eq:probility of success`, Section 4.1.2). -/
noncomputable def approxSuccessProb (D m r lam γ K : ℝ) : ℝ :=
  approxP14 D m r lam K + approxP18 D m r lam γ K

/-- Explicit formula `P̃ = p̃₁₄ + p̃₁₈` (`eq:probility of success`). -/
theorem approxSuccessProb_eq (D m r lam γ K : ℝ) :
    approxSuccessProb D m r lam γ K = approxP14 D m r lam K + approxP18 D m r lam γ K := by rfl

/-- Substituting `μ = classicalArrivalProb λ (K / r)` and `ν = approxNu D m K` into `p₁₄` gives
`approxP14` (Section 4.1.2). -/
theorem approxP14_eq_p14 (D m r lam K : ℝ) :
    p14 (classicalArrivalProb lam (K / r)) (approxNu D m K) = approxP14 D m r lam K := by
  rw [p14, one_sub_classicalArrivalProb, approxNu_eq_div, approxP14]
  have h1 : lam * (K / r) = lam * K / r := by ring
  rw [h1]

/-- Substituting `μ = classicalArrivalProb λ (K / r)`, `ν = approxNu D m K`, and
`φ = approxPhi D m r λ (K / r)` into `p₁₈` gives `approxP18` (Section 4.1.2). -/
theorem approxP18_eq_p18 (D m r lam γ K : ℝ) :
    p18 (classicalArrivalProb lam (K / r)) (approxNu D m K) (approxPhi D m r lam (K / r)) γ =
      approxP18 D m r lam γ K := by
  rw [p18, approxP14_eq_p14, approxPhi_eq_closed_form, approxP18]
  have he1 : -(lam * (K / r)) = -(lam * K / r) := by ring
  have he2 : K / r * lam = K * lam / r := by ring
  rw [he1, he2]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Substituting `μ`, `ν̃`, and `φ̃` into Theorem 2 (`thm:success`) gives `approxSuccessProb`
(`eq:probility of success`, Section 4.1.2). -/
theorem approxSuccessProb_eq_successProb (D m r lam γ K : ℝ) :
    successProb (classicalArrivalProb lam (K / r)) (approxNu D m K)
      (approxPhi D m r lam (K / r)) γ =
      approxSuccessProb D m r lam γ K := by
  have h : successProb (classicalArrivalProb lam (K / r)) (approxNu D m K)
        (approxPhi D m r lam (K / r)) γ =
      p14 (classicalArrivalProb lam (K / r)) (approxNu D m K) +
        p18 (classicalArrivalProb lam (K / r)) (approxNu D m K)
          (approxPhi D m r lam (K / r)) γ := by
    rw [successProb, p18]
    ring
  rw [h, approxP14_eq_p14, approxP18_eq_p18, approxSuccessProb]

end Papers.arxiv_2110_00878
