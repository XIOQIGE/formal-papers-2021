module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks Butler, Ciyuan Zhang, Ian Walter,
   Nishant Nair, Raphael Stern, Philip E. Paré, "The Effect of Population Flow on Epidemic
   Spread: Analysis and Control", arXiv:2104.07600 (v1), https://arxiv.org/abs/2104.07600.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import Mathlib.Topology.Order.Real
public import Papers.arxiv_2104_07600.Model

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Population-Weighted Conservation, Static Bounds, and Well-Definedness Counterexamples

Formalization of population-weighted compartmental conservation laws, trajectory monotonicity,
static parameter sufficiency criteria, and explicit counterexamples to the literal parameter
assumptions of Brooks Butler, Ciyuan Zhang, Ian Walter, Nishant Nair, Raphael Stern, and
Philip E. Paré, *"The Effect of Population Flow on Epidemic Spread: Analysis and Control"*
(`arXiv:2104.07600v1`, Sections II and III.1), under standard Lean axioms.

## Main declarations

- **Population-weighted compartmental conservation & monotonicity**: `weightedSusceptible`,
  `weightedExposed`, `weightedInfected`, `weightedRecovered`,
  `weightedSusceptible_add_weightedExposed_add_weightedInfected_add_weightedRecovered`,
  uniform-population identities (`*_of_const_pop`), single-step Euler identities
  (`weightedSusceptible_seirFlowStep`, `weightedExposed_seirFlowStep`,
  `weightedInfected_seirFlowStep`, `weightedRecovered_seirFlowStep`,
  `weightedSusceptible_add_weightedExposed_seirFlowStep`, `weightedActive_seirFlowStep`,
  `weightedTotal_seirFlowStep`, `weightedSusceptible_seirFlowStep_of_const_pop`),
  `isSimplexState_seirFlowStep_of_bounds`, monotonicity (`weightedSusceptible_antitone`,
  `weightedSusceptible_add_weightedExposed_antitone`, `weightedActive_antitone`,
  `weightedRecovered_monotone`), simplex bounds (`*_mem_Icc`), limit existence
  (`exists_tendsto_weighted*`), and vanishing step decrements
  (`tendsto_weightedIncidence_step_zero`, `tendsto_weightedExposed_step_zero`,
  `tendsto_weightedInfected_step_zero`).
- **Static trajectory-independent sufficient conditions**: `isWellPosedParams_of_static_bound`
  and `isWellPosedParams_of_eq_outflowRate`.
- **Counterexamples to literal ``**:
  `counterexample_paperParamAssump_infected_outflow` (`x_0^1 = -1 / 40`),
  `counterexample_paperParamAssump_travel_exceeds_outflow` (`s_1^1 = -21 / 100`), and
  `counterexample_paperParamAssump_depleted_noninfected` (`nodeMass (z 1) 0 = 3 / 2`).

## Source correspondence (`arXiv2021.tex`, `arXiv:2104.07600v1`)

- `\eqref{eq:flows_ind_node_disc_sum_simplified}` (§III.1): `weightedSusceptible_seirFlowStep`,
  `weightedExposed_seirFlowStep`, `weightedInfected_seirFlowStep`,
  `weightedRecovered_seirFlowStep`, `weightedSusceptible_seirFlowStep_of_const_pop`,
  `exists_tendsto_weightedSusceptible`, `tendsto_weightedIncidence_step_zero`,
  `tendsto_weightedExposed_step_zero`, `tendsto_weightedInfected_step_zero`
- ``, `` (§II):
  `isWellPosedParams_of_static_bound`, `isWellPosedParams_of_eq_outflowRate`,
  `counterexample_paperParamAssump_infected_outflow`,
  `counterexample_paperParamAssump_travel_exceeds_outflow`,
  `counterexample_paperParamAssump_depleted_noninfected`

## Formalization Notes

Proves formally via `counterexample_paperParamAssump_infected_outflow`,
`counterexample_paperParamAssump_travel_exceeds_outflow`, and
`counterexample_paperParamAssump_depleted_noninfected` that the literal inequalities in
`` do not preserve `[0, 1]` without `h(\delta_i^k + p_i^{x,k}) \leq 1`,
`p_i^{x,k} x_i^k \leq \gamma_i^k`, and `s_i^k + e_i^k + r_i^k = 0 \implies
p_i^{x,k} x_i^k = \gamma_i^k`, and establishes static sufficient conditions for
`IsWellPosedParams`.
-/

@[expose] public section

namespace Papers.arxiv_2104_07600

section PopulationWeightedConservation

variable {n : ℕ}

/-- Population-weighted susceptible total `∑ i, N i * z.s i` across all sub-populations. -/
def weightedSusceptible (N : Fin n → ℝ) (z : PopulationProportions n) : ℝ :=
  ∑ i : Fin n, N i * z.s i
lemma weightedSusceptible_def (N : Fin n → ℝ) (z : PopulationProportions n) :
    weightedSusceptible N z = ∑ i : Fin n, N i * z.s i := rfl
@[simp, grind =] theorem weightedSusceptible_apply (N : Fin n → ℝ)
    (z : PopulationProportions n) : weightedSusceptible N z = ∑ i : Fin n, N i * z.s i := rfl

/-- Population-weighted exposed total `∑ i, N i * z.e i` across all sub-populations. -/
def weightedExposed (N : Fin n → ℝ) (z : PopulationProportions n) : ℝ :=
  ∑ i : Fin n, N i * z.e i
lemma weightedExposed_def (N : Fin n → ℝ) (z : PopulationProportions n) :
    weightedExposed N z = ∑ i : Fin n, N i * z.e i := rfl
@[simp, grind =] theorem weightedExposed_apply (N : Fin n → ℝ)
    (z : PopulationProportions n) : weightedExposed N z = ∑ i : Fin n, N i * z.e i := rfl

/-- Population-weighted infected total `∑ i, N i * z.x i` across all sub-populations. -/
def weightedInfected (N : Fin n → ℝ) (z : PopulationProportions n) : ℝ :=
  ∑ i : Fin n, N i * z.x i
lemma weightedInfected_def (N : Fin n → ℝ) (z : PopulationProportions n) :
    weightedInfected N z = ∑ i : Fin n, N i * z.x i := rfl
@[simp, grind =] theorem weightedInfected_apply (N : Fin n → ℝ)
    (z : PopulationProportions n) : weightedInfected N z = ∑ i : Fin n, N i * z.x i := rfl

/-- Population-weighted recovered total `∑ i, N i * z.r i` across all sub-populations. -/
def weightedRecovered (N : Fin n → ℝ) (z : PopulationProportions n) : ℝ :=
  ∑ i : Fin n, N i * z.r i
lemma weightedRecovered_def (N : Fin n → ℝ) (z : PopulationProportions n) :
    weightedRecovered N z = ∑ i : Fin n, N i * z.r i := rfl
@[simp, grind =] theorem weightedRecovered_apply (N : Fin n → ℝ)
    (z : PopulationProportions n) : weightedRecovered N z = ∑ i : Fin n, N i * z.r i := rfl

/-- Decomposition of total network population `∑ i, N i * nodeMass z i` into the four
population-weighted compartments. -/
theorem weightedSusceptible_add_weightedExposed_add_weightedInfected_add_weightedRecovered
    (N : Fin n → ℝ) (z : PopulationProportions n) :
    weightedSusceptible N z + weightedExposed N z + weightedInfected N z +
      weightedRecovered N z = ∑ i : Fin n, N i * nodeMass z i := by
  simp only [weightedSusceptible_apply, weightedExposed_apply, weightedInfected_apply,
    weightedRecovered_apply, ← Finset.sum_add_distrib, nodeMass_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma sum_const_pop_mul_eq (N f : Fin n → ℝ) (N₀ : ℝ) (hN : ∀ i, N i = N₀) :
    ∑ i : Fin n, N i * f i = (n : ℝ) * N₀ * ((∑ i : Fin n, f i) / n) := by
  simp_rw [hN, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp

/-- Relation between `weightedSusceptible` and `meanSusceptible` for uniform populations. -/
theorem weightedSusceptible_of_const_pop {N : Fin n → ℝ} {N₀ : ℝ} (hN : ∀ i, N i = N₀)
    (z : PopulationProportions n) :
    weightedSusceptible N z = (n : ℝ) * N₀ * meanSusceptible z :=
  sum_const_pop_mul_eq N z.s N₀ hN

/-- Relation between `weightedExposed` and `meanExposed` for uniform populations. -/
theorem weightedExposed_of_const_pop {N : Fin n → ℝ} {N₀ : ℝ} (hN : ∀ i, N i = N₀)
    (z : PopulationProportions n) :
    weightedExposed N z = (n : ℝ) * N₀ * meanExposed z :=
  sum_const_pop_mul_eq N z.e N₀ hN

/-- Relation between `weightedInfected` and `meanInfected` for uniform populations. -/
theorem weightedInfected_of_const_pop {N : Fin n → ℝ} {N₀ : ℝ} (hN : ∀ i, N i = N₀)
    (z : PopulationProportions n) :
    weightedInfected N z = (n : ℝ) * N₀ * meanInfected z :=
  sum_const_pop_mul_eq N z.x N₀ hN

/-- Relation between `weightedRecovered` and `meanRecovered` for uniform populations. -/
theorem weightedRecovered_of_const_pop {N : Fin n → ℝ} {N₀ : ℝ} (hN : ∀ i, N i = N₀)
    (z : PopulationProportions n) :
    weightedRecovered N z = (n : ℝ) * N₀ * meanRecovered z :=
  sum_const_pop_mul_eq N z.r N₀ hN

private lemma weighted_transport_sum_eq_zero {N p q : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} (hN : ∀ i, N i ≠ 0) (hF : ∀ i j, 0 ≤ F i j)
    (hpq_zero : ∀ j, (∑ l ∈ Finset.univ.erase j, F l j) = 0 → p j * q j = 0) :
    ∑ i : Fin n, N i * (-p i * q i +
      ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * p j * q j) = 0 := by
  have hsplit : ∀ i : Fin n, N i * (-p i * q i +
      ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * p j * q j) =
      -(N i * p i * q i) + ∑ j : Fin n, routingWeight F i j * (N j * p j * q j) := by
    intro i; rw [mul_add, Finset.mul_sum]
    have hinner : ∑ j ∈ Finset.univ.erase i,
        N i * ((N j / N i) * routingWeight F i j * p j * q j) =
        ∑ j : Fin n, routingWeight F i j * (N j * p j * q j) := by
      rw [← Finset.sum_erase Finset.univ (f := fun j ↦ routingWeight F i j * (N j * p j * q j))
        (by rw [routingWeight_self, zero_mul])]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hNi : N i ≠ 0 := hN i; field_simp
    rw [hinner]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ routingWeight F i j * (N j * p j * q j))]
  have hcol : ∑ j : Fin n, ∑ i : Fin n, routingWeight F i j * (N j * p j * q j) =
      ∑ j : Fin n, N j * p j * q j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    by_cases hsum : ∑ l ∈ Finset.univ.erase j, F l j = 0
    · have hpq : p j * q j = 0 := hpq_zero j hsum
      have h0 : N j * p j * q j = 0 := by rw [mul_assoc, hpq, mul_zero]
      rw [h0, mul_zero]
    · have hpos : 0 < ∑ l ∈ Finset.univ.erase j, F l j :=
        lt_of_le_of_ne (Finset.sum_nonneg fun l _ ↦ hF l j) (Ne.symm hsum)
      rw [sum_univ_routingWeight_eq_one hpos, one_mul]
  rw [hcol, Finset.sum_neg_distrib, neg_add_cancel]

private lemma nonInfectedTravelProb_mul_eq_zero_of_sum_zero {N px : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {z : PopulationProportions n} {j : Fin n}
    (hpx : 0 ≤ px j) (hx : 0 ≤ z.x j) (hle : px j * z.x j ≤ outflowRate N F j)
    (hsum : ∑ l ∈ Finset.univ.erase j, F l j = 0) (q : ℝ) :
    nonInfectedTravelProb N F px z j * q = 0 := by
  have hγ0 : outflowRate N F j = 0 := by rw [outflowRate_apply, hsum, zero_div]
  have hpx0 : px j * z.x j = 0 := le_antisymm (hγ0 ▸ hle) (mul_nonneg hpx hx)
  rw [nonInfectedTravelProb_apply, hγ0, hpx0, sub_zero, zero_div, zero_mul]

private lemma weighted_nonInfected_transport_eq_zero {N px : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {z : PopulationProportions n}
    (hN : ∀ i, N i ≠ 0) (hF : ∀ i j, 0 ≤ F i j) (hpx : ∀ i, 0 ≤ px i)
    (hx : ∀ i, 0 ≤ z.x i) (hle : ∀ i, px i * z.x i ≤ outflowRate N F i) (q : Fin n → ℝ) :
    ∑ i : Fin n, N i * (-nonInfectedTravelProb N F px z i * q i +
      ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j *
        nonInfectedTravelProb N F px z j * q j) = 0 :=
  weighted_transport_sum_eq_zero hN hF fun j hj ↦
    nonInfectedTravelProb_mul_eq_zero_of_sum_zero (hpx j) (hx j) (hle j) hj (q j)

/-- Single-step population-weighted susceptible balance for `seirFlowStep`:
`S_w(z') = S_w(z) - h ∑ i, N i * β i * z.x i * z.s i`. -/
theorem weightedSusceptible_seirFlowStep {h : ℝ} {N β σ δ : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n}
    (hN : ∀ i, N i ≠ 0) (hF : ∀ i j, 0 ≤ F i j) (hpx : ∀ i, 0 ≤ px i) (hx : ∀ i, 0 ≤ z.x i)
    (hle : ∀ i, px i * z.x i ≤ outflowRate N F i) :
    weightedSusceptible N (seirFlowStep h N β σ δ F px z) =
      weightedSusceptible N z - h * ∑ i : Fin n, N i * β i * z.x i * z.s i := by
  have htr := weighted_nonInfected_transport_eq_zero hN hF hpx hx hle z.s
  have hterm : ∀ i : Fin n, N i * (seirFlowStep h N β σ δ F px z).s i =
      N i * z.s i - h * (N i * β i * z.x i * z.s i) + h * (N i *
        (-nonInfectedTravelProb N F px z i * z.s i + ∑ j ∈ Finset.univ.erase i,
          (N j / N i) * routingWeight F i j * nonInfectedTravelProb N F px z j * z.s j)) :=
    fun i ↦ by rw [seirFlowStep_s]; ring
  simp only [weightedSusceptible_apply, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, htr, mul_zero, add_zero]

/-- Single-step population-weighted exposed balance for `seirFlowStep`:
`E_w(z') = E_w(z) + h (∑ i, N i * β i * z.x i * z.s i - ∑ i, N i * σ i * z.e i)`. -/
theorem weightedExposed_seirFlowStep {h : ℝ} {N β σ δ : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n}
    (hN : ∀ i, N i ≠ 0) (hF : ∀ i j, 0 ≤ F i j) (hpx : ∀ i, 0 ≤ px i) (hx : ∀ i, 0 ≤ z.x i)
    (hle : ∀ i, px i * z.x i ≤ outflowRate N F i) :
    weightedExposed N (seirFlowStep h N β σ δ F px z) = weightedExposed N z +
      h * (∑ i : Fin n, N i * β i * z.x i * z.s i - ∑ i : Fin n, N i * σ i * z.e i) := by
  have htr := weighted_nonInfected_transport_eq_zero hN hF hpx hx hle z.e
  have hterm : ∀ i : Fin n, N i * (seirFlowStep h N β σ δ F px z).e i =
      N i * z.e i + h * (N i * β i * z.x i * z.s i - N i * σ i * z.e i) + h * (N i *
        (-nonInfectedTravelProb N F px z i * z.e i + ∑ j ∈ Finset.univ.erase i,
          (N j / N i) * routingWeight F i j * nonInfectedTravelProb N F px z j * z.e j)) :=
    fun i ↦ by rw [seirFlowStep_e]; ring
  simp only [weightedExposed_apply, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, htr, mul_zero, add_zero]

/-- Single-step population-weighted infected balance for `seirFlowStep`:
`X_w(z') = X_w(z) + h (∑ i, N i * σ i * z.e i - ∑ i, N i * δ i * z.x i)`. -/
theorem weightedInfected_seirFlowStep {h : ℝ} {N β σ δ : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n}
    (hN : ∀ i, N i ≠ 0) (hF : ∀ i j, 0 ≤ F i j) (hpx : ∀ i, 0 ≤ px i) (hx : ∀ i, 0 ≤ z.x i)
    (hle : ∀ i, px i * z.x i ≤ outflowRate N F i) :
    weightedInfected N (seirFlowStep h N β σ δ F px z) = weightedInfected N z +
      h * (∑ i : Fin n, N i * σ i * z.e i - ∑ i : Fin n, N i * δ i * z.x i) := by
  have htr : ∑ i : Fin n, N i * (-px i * z.x i +
      ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * px j * z.x j) = 0 :=
    weighted_transport_sum_eq_zero hN hF fun j hj ↦ by
      have hγ0 : outflowRate N F j = 0 := by rw [outflowRate_apply, hj, zero_div]
      exact le_antisymm (hγ0 ▸ hle j) (mul_nonneg (hpx j) (hx j))
  have hterm : ∀ i : Fin n, N i * (seirFlowStep h N β σ δ F px z).x i =
      N i * z.x i + h * (N i * σ i * z.e i - N i * δ i * z.x i) + h * (N i *
        (-px i * z.x i + ∑ j ∈ Finset.univ.erase i,
          (N j / N i) * routingWeight F i j * px j * z.x j)) :=
    fun i ↦ by rw [seirFlowStep_x]; ring
  simp only [weightedInfected_apply, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, htr, mul_zero, add_zero]

/-- Single-step population-weighted recovered balance for `seirFlowStep`:
`R_w(z') = R_w(z) + h ∑ i, N i * δ i * z.x i`. -/
theorem weightedRecovered_seirFlowStep {h : ℝ} {N β σ δ : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n}
    (hN : ∀ i, N i ≠ 0) (hF : ∀ i j, 0 ≤ F i j) (hpx : ∀ i, 0 ≤ px i) (hx : ∀ i, 0 ≤ z.x i)
    (hle : ∀ i, px i * z.x i ≤ outflowRate N F i) :
    weightedRecovered N (seirFlowStep h N β σ δ F px z) =
      weightedRecovered N z + h * ∑ i : Fin n, N i * δ i * z.x i := by
  have htr := weighted_nonInfected_transport_eq_zero hN hF hpx hx hle z.r
  have hterm : ∀ i : Fin n, N i * (seirFlowStep h N β σ δ F px z).r i =
      N i * z.r i + h * (N i * δ i * z.x i) + h * (N i *
        (-nonInfectedTravelProb N F px z i * z.r i + ∑ j ∈ Finset.univ.erase i,
          (N j / N i) * routingWeight F i j * nonInfectedTravelProb N F px z j * z.r j)) :=
    fun i ↦ by rw [seirFlowStep_r]; ring
  simp only [weightedRecovered_apply, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, htr,
    mul_zero, add_zero]

/-- Combined single-step balance for `S_w + E_w`:
`S_w(z') + E_w(z') = S_w(z) + E_w(z) - h ∑ i, N i * σ i * z.e i`. -/
theorem weightedSusceptible_add_weightedExposed_seirFlowStep {h : ℝ} {N β σ δ : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n}
    (hN : ∀ i, N i ≠ 0) (hF : ∀ i j, 0 ≤ F i j) (hpx : ∀ i, 0 ≤ px i) (hx : ∀ i, 0 ≤ z.x i)
    (hle : ∀ i, px i * z.x i ≤ outflowRate N F i) :
    weightedSusceptible N (seirFlowStep h N β σ δ F px z) +
        weightedExposed N (seirFlowStep h N β σ δ F px z) =
      weightedSusceptible N z + weightedExposed N z - h * ∑ i : Fin n, N i * σ i * z.e i := by
  rw [weightedSusceptible_seirFlowStep hN hF hpx hx hle,
    weightedExposed_seirFlowStep hN hF hpx hx hle]; ring

/-- Combined single-step balance for active compartments `S_w + E_w + X_w`:
`S_w(z') + E_w(z') + X_w(z') = S_w(z) + E_w(z) + X_w(z) - h ∑ i, N i * δ i * z.x i`. -/
theorem weightedActive_seirFlowStep {h : ℝ} {N β σ δ : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n}
    (hN : ∀ i, N i ≠ 0) (hF : ∀ i j, 0 ≤ F i j) (hpx : ∀ i, 0 ≤ px i) (hx : ∀ i, 0 ≤ z.x i)
    (hle : ∀ i, px i * z.x i ≤ outflowRate N F i) :
    weightedSusceptible N (seirFlowStep h N β σ δ F px z) +
        weightedExposed N (seirFlowStep h N β σ δ F px z) +
        weightedInfected N (seirFlowStep h N β σ δ F px z) =
      weightedSusceptible N z + weightedExposed N z + weightedInfected N z -
        h * ∑ i : Fin n, N i * δ i * z.x i := by
  rw [weightedSusceptible_add_weightedExposed_seirFlowStep hN hF hpx hx hle,
    weightedInfected_seirFlowStep hN hF hpx hx hle]; ring

/-- Global discrete population conservation law: `S_w + E_w + X_w + R_w` is invariant under
`seirFlowStep`. -/
theorem weightedTotal_seirFlowStep {h : ℝ} {N β σ δ : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n}
    (hN : ∀ i, N i ≠ 0) (hF : ∀ i j, 0 ≤ F i j) (hpx : ∀ i, 0 ≤ px i) (hx : ∀ i, 0 ≤ z.x i)
    (hle : ∀ i, px i * z.x i ≤ outflowRate N F i) :
    weightedSusceptible N (seirFlowStep h N β σ δ F px z) +
        weightedExposed N (seirFlowStep h N β σ δ F px z) +
        weightedInfected N (seirFlowStep h N β σ δ F px z) +
        weightedRecovered N (seirFlowStep h N β σ δ F px z) =
      weightedSusceptible N z + weightedExposed N z + weightedInfected N z +
        weightedRecovered N z := by
  rw [weightedActive_seirFlowStep hN hF hpx hx hle,
    weightedRecovered_seirFlowStep hN hF hpx hx hle]; ring

/-- Uniform-population specialization of `weightedSusceptible_seirFlowStep` matching the
network-summed susceptible update equation for `N i = N₀ ≠ 0`. -/
theorem weightedSusceptible_seirFlowStep_of_const_pop {h : ℝ} {N β σ δ : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n} {N₀ : ℝ}
    (hN : ∀ i, N i = N₀) (hN0 : N₀ ≠ 0) (hF : ∀ i j, 0 ≤ F i j) (hpx : ∀ i, 0 ≤ px i)
    (hx : ∀ i, 0 ≤ z.x i) (hle : ∀ i, px i * z.x i ≤ outflowRate N F i) :
    meanSusceptible (seirFlowStep h N β σ δ F px z) =
      meanSusceptible z - h * ((∑ i : Fin n, β i * z.x i * z.s i) / n) := by
  have hNe : ∀ i, N i ≠ 0 := fun i ↦ (hN i).symm ▸ hN0
  have hws := weightedSusceptible_seirFlowStep (h := h) (β := β) (σ := σ) (δ := δ)
    hNe hF hpx hx hle
  rw [weightedSusceptible_of_const_pop hN, weightedSusceptible_of_const_pop hN] at hws
  have hsum : ∑ i : Fin n, N i * β i * z.x i * z.s i =
      N₀ * ∑ i : Fin n, β i * z.x i * z.s i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hN i]; ring
  rw [hsum] at hws
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [meanSusceptible_apply]
  · have hprod : (n : ℝ) * N₀ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hN0
    have hdiv : meanSusceptible (seirFlowStep h N β σ δ F px z) =
        ((n : ℝ) * N₀ * meanSusceptible z - h * (N₀ * ∑ i : Fin n, β i * z.x i * z.s i)) /
          ((n : ℝ) * N₀) := (eq_div_iff_mul_eq hprod).mpr (by linarith)
    rw [hdiv]; field_simp

private lemma euler_coord_nonneg_step (h z0 c prod inflow : ℝ)
    (hh : 0 ≤ h) (hz0 : 0 ≤ z0) (hc : h * c ≤ 1) (hprod : 0 ≤ prod) (hinflow : 0 ≤ inflow) :
    0 ≤ z0 + h * (-c * z0 + prod + inflow) := by
  nlinarith [mul_nonneg hh hprod, mul_nonneg hh hinflow]

/-- Single-step simplex invariance theorem for `seirFlowStep` under step-wise parameter and
travel bounds. -/
theorem isSimplexState_seirFlowStep_of_bounds {h : ℝ} {N β σ δ : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ} {z : PopulationProportions n}
    (hh : 0 < h) (hN : ∀ i, 0 < N i) (hF : ∀ i j, 0 ≤ F i j) (hdiag : ∀ i, F i i = 0)
    (hbal : ∀ i, ∑ j ∈ Finset.univ.erase i, F i j = ∑ j ∈ Finset.univ.erase i, F j i)
    (hpx : ∀ i, px i ∈ Set.Icc 0 1)
    (hstep : ∀ i, 0 < β i ∧ 0 < δ i ∧ 0 < σ i ∧
      h * (β i + nonInfectedTravelProb N F px z i) ≤ 1 ∧
      h * (σ i + nonInfectedTravelProb N F px z i) ≤ 1 ∧
      h * (δ i + nonInfectedTravelProb N F px z i) ≤ 1 ∧
      h * (δ i + px i) ≤ 1 ∧ px i * z.x i ≤ outflowRate N F i ∧
      (nonInfectedMass z i = 0 → px i * z.x i = outflowRate N F i))
    (hz : IsSimplexState z) : IsSimplexState (seirFlowStep h N β σ δ F px z) := by
  rw [isSimplexState_iff] at hz ⊢; intro i
  obtain ⟨hβ, hδ, hσ, hhs, hhe, hhr, hhx, _, _⟩ := hstep i
  obtain ⟨hsi, hei, hxi, hri, hmassi⟩ := hz i
  have hpT_nn : ∀ m, 0 ≤ nonInfectedTravelProb N F px z m := fun m ↦ nonInfectedTravelProb_nonneg
    (hstep m).2.2.2.2.2.2.2.1 (by rw [nonInfectedMass_apply]; linarith [(hz m).1.1,
      (hz m).2.1.1, (hz m).2.2.2.1.1])
  have hinflow_nn : ∀ p q : Fin n → ℝ, (∀ m, 0 ≤ p m) → (∀ m, 0 ≤ q m) → 0 ≤
      ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight F i j * p j * q j := fun p q hp hq ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (hN j).le
      (hN i).le) (routingWeight_nonneg fun l _ ↦ hF l j)) (hp j)) (hq j)
  have hs_nn : 0 ≤ (seirFlowStep h N β σ δ F px z).s i := by
    have hle : β i * z.x i ≤ β i := mul_le_of_le_one_right hβ.le hxi.2
    rw [seirFlowStep_s]; linarith [euler_coord_nonneg_step h (z.s i)
      (β i * z.x i + nonInfectedTravelProb N F px z i) 0 _ hh.le hsi.1 (by nlinarith) le_rfl
      (hinflow_nn (nonInfectedTravelProb N F px z) z.s hpT_nn fun m ↦ (hz m).1.1)]
  have he_nn : 0 ≤ (seirFlowStep h N β σ δ F px z).e i := by
    rw [seirFlowStep_e]; linarith [euler_coord_nonneg_step h (z.e i)
      (σ i + nonInfectedTravelProb N F px z i) (β i * z.x i * z.s i) _ hh.le hei.1 hhe
      (mul_nonneg (mul_nonneg hβ.le hxi.1) hsi.1)
      (hinflow_nn (nonInfectedTravelProb N F px z) z.e hpT_nn fun m ↦ (hz m).2.1.1)]
  have hx_nn : 0 ≤ (seirFlowStep h N β σ δ F px z).x i := by
    rw [seirFlowStep_x]; linarith [euler_coord_nonneg_step h (z.x i) (δ i + px i) (σ i * z.e i) _
      hh.le hxi.1 hhx (mul_nonneg hσ.le hei.1)
      (hinflow_nn px z.x (fun m ↦ (hpx m).1) fun m ↦ (hz m).2.2.1.1)]
  have hr_nn : 0 ≤ (seirFlowStep h N β σ δ F px z).r i := by
    rw [seirFlowStep_r]; linarith [euler_coord_nonneg_step h (z.r i)
      (nonInfectedTravelProb N F px z i) (δ i * z.x i) _ hh.le hri.1
      (by linarith [mul_nonneg hh.le hδ.le]) (mul_nonneg hδ.le hxi.1)
      (hinflow_nn (nonInfectedTravelProb N F px z) z.r hpT_nn fun m ↦ (hz m).2.2.2.1.1)]
  have hmass_next : nodeMass (seirFlowStep h N β σ δ F px z) i = 1 := by
    rw [nodeMass_seirFlowStep, hmassi, nodeMass_seirFlowContField_eq_div_netFlow
      (fun m ↦ (hN m).ne') hF hdiag (fun m ↦ Classical.em (nonInfectedMass z m = 0)
        |>.symm.imp_right (hstep m).2.2.2.2.2.2.2.2) i, Finset.sum_sub_distrib, hbal i,
      sub_self, zero_div, mul_zero, add_zero]
  rw [nodeMass_apply] at hmass_next
  exact ⟨⟨hs_nn, by linarith⟩, ⟨he_nn, by linarith⟩,
    ⟨hx_nn, by linarith⟩, ⟨hr_nn, by linarith⟩, hmass_next⟩

section TrajectoryMonotonicity

private lemma step_hyp_at {h : ℝ} {N : Fin n → ℝ} {β σ δ : ℕ → Fin n → ℝ}
    {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {px : ℕ → Fin n → ℝ} {z₀ : PopulationProportions n}
    (hbal : IsFlowBalanced F) (hwp : IsWellPosedParams h N β σ δ F px z₀)
    (hz₀ : IsSimplexState z₀) (k : ℕ) :
    0 < h ∧ (∀ i, 0 < N i) ∧ (∀ i j, 0 ≤ F k i j) ∧ (∀ i, 0 ≤ px k i) ∧
      (∀ i, 0 < β k i) ∧ (∀ i, 0 < δ k i) ∧ (∀ i, 0 < σ k i) ∧
      IsSimplexState (seirFlowTraj h N β σ δ F px z₀ k) ∧
      (∀ i, px k i * (seirFlowTraj h N β σ δ F px z₀ k).x i ≤ outflowRate N (F k) i) := by
  have hz := isSimplexState_seirFlowTraj hbal hwp hz₀ k
  obtain ⟨hh, hN, hF, _, hpx, hpaper, hextra⟩ := hwp
  exact ⟨hh, hN, hF k, fun i ↦ (hpx k i).1, fun i ↦ (hpaper k i).1,
    fun i ↦ (hpaper k i).2.1, fun i ↦ (hpaper k i).2.2.1, hz, fun i ↦ (hextra k i).2.1⟩

variable {h : ℝ} {N : Fin n → ℝ} {β σ δ : ℕ → Fin n → ℝ}
  {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {px : ℕ → Fin n → ℝ} {z₀ : PopulationProportions n}

/-- Along any well-posed simplex trajectory, `weightedSusceptible` is antitone in `k`. -/
theorem weightedSusceptible_antitone (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀) :
    Antitone fun k ↦ weightedSusceptible N (seirFlowTraj h N β σ δ F px z₀ k) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  obtain ⟨hh, hN, hFk, hpxk, hβk, _, _, hz, hle⟩ := step_hyp_at hbal hwp hz₀ k
  rw [isSimplexState_iff] at hz
  rw [seirFlowTraj_succ, weightedSusceptible_seirFlowStep (fun i ↦ (hN i).ne') hFk hpxk
    (fun i ↦ (hz i).2.2.1.1) hle]
  linarith [mul_nonneg hh.le (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ mul_nonneg
    (mul_nonneg (mul_nonneg (hN i).le (hβk i).le) (hz i).2.2.1.1) (hz i).1.1)]

/-- Along any well-posed simplex trajectory, `weightedSusceptible + weightedExposed` is antitone
in `k`. -/
theorem weightedSusceptible_add_weightedExposed_antitone (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀) :
    Antitone fun k ↦ weightedSusceptible N (seirFlowTraj h N β σ δ F px z₀ k) +
      weightedExposed N (seirFlowTraj h N β σ δ F px z₀ k) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  obtain ⟨hh, hN, hFk, hpxk, _, _, hσk, hz, hle⟩ := step_hyp_at hbal hwp hz₀ k
  rw [isSimplexState_iff] at hz
  rw [seirFlowTraj_succ, weightedSusceptible_add_weightedExposed_seirFlowStep
    (fun i ↦ (hN i).ne') hFk hpxk (fun i ↦ (hz i).2.2.1.1) hle]
  linarith [mul_nonneg hh.le (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
    mul_nonneg (mul_nonneg (hN i).le (hσk i).le) (hz i).2.1.1)]

/-- Along any well-posed simplex trajectory, total active population `S_w + E_w + X_w` is
antitone in `k`. -/
theorem weightedActive_antitone (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀) :
    Antitone fun k ↦ weightedSusceptible N (seirFlowTraj h N β σ δ F px z₀ k) +
      weightedExposed N (seirFlowTraj h N β σ δ F px z₀ k) +
      weightedInfected N (seirFlowTraj h N β σ δ F px z₀ k) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  obtain ⟨hh, hN, hFk, hpxk, _, hδk, _, hz, hle⟩ := step_hyp_at hbal hwp hz₀ k
  rw [isSimplexState_iff] at hz
  rw [seirFlowTraj_succ, weightedActive_seirFlowStep
    (fun i ↦ (hN i).ne') hFk hpxk (fun i ↦ (hz i).2.2.1.1) hle]
  linarith [mul_nonneg hh.le (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
    mul_nonneg (mul_nonneg (hN i).le (hδk i).le) (hz i).2.2.1.1)]

/-- Along any well-posed simplex trajectory, `weightedRecovered` is monotone in `k`. -/
theorem weightedRecovered_monotone (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀) :
    Monotone fun k ↦ weightedRecovered N (seirFlowTraj h N β σ δ F px z₀ k) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  obtain ⟨hh, hN, hFk, hpxk, _, hδk, _, hz, hle⟩ := step_hyp_at hbal hwp hz₀ k
  rw [isSimplexState_iff] at hz
  rw [seirFlowTraj_succ, weightedRecovered_seirFlowStep
    (fun i ↦ (hN i).ne') hFk hpxk (fun i ↦ (hz i).2.2.1.1) hle]
  linarith [mul_nonneg hh.le (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
    mul_nonneg (mul_nonneg (hN i).le (hδk i).le) (hz i).2.2.1.1)]

private lemma weighted_comp_mem_Icc (hN : ∀ i, 0 < N i)
    (q : Fin n → ℝ) (hq : ∀ i, q i ∈ Set.Icc 0 1) :
    (∑ i : Fin n, N i * q i) ∈ Set.Icc 0 (∑ i : Fin n, N i) :=
  ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hN i).le (hq i).1,
   Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hN i).le (hq i).2⟩

/-- `weightedSusceptible` stays in `[0, ∑ i, N i]` along any well-posed simplex trajectory. -/
theorem weightedSusceptible_mem_Icc (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀) (k : ℕ) :
    weightedSusceptible N (seirFlowTraj h N β σ δ F px z₀ k) ∈ Set.Icc 0 (∑ i : Fin n, N i) :=
  weighted_comp_mem_Icc hwp.2.1 _ fun i ↦
    ((isSimplexState_iff _).mp (isSimplexState_seirFlowTraj hbal hwp hz₀ k) i).1

/-- `weightedExposed` stays in `[0, ∑ i, N i]` along any well-posed simplex trajectory. -/
theorem weightedExposed_mem_Icc (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀) (k : ℕ) :
    weightedExposed N (seirFlowTraj h N β σ δ F px z₀ k) ∈ Set.Icc 0 (∑ i : Fin n, N i) :=
  weighted_comp_mem_Icc hwp.2.1 _ fun i ↦
    ((isSimplexState_iff _).mp (isSimplexState_seirFlowTraj hbal hwp hz₀ k) i).2.1

/-- `weightedInfected` stays in `[0, ∑ i, N i]` along any well-posed simplex trajectory. -/
theorem weightedInfected_mem_Icc (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀) (k : ℕ) :
    weightedInfected N (seirFlowTraj h N β σ δ F px z₀ k) ∈ Set.Icc 0 (∑ i : Fin n, N i) :=
  weighted_comp_mem_Icc hwp.2.1 _ fun i ↦
    ((isSimplexState_iff _).mp (isSimplexState_seirFlowTraj hbal hwp hz₀ k) i).2.2.1

/-- `weightedRecovered` stays in `[0, ∑ i, N i]` along any well-posed simplex trajectory. -/
theorem weightedRecovered_mem_Icc (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀) (k : ℕ) :
    weightedRecovered N (seirFlowTraj h N β σ δ F px z₀ k) ∈ Set.Icc 0 (∑ i : Fin n, N i) :=
  weighted_comp_mem_Icc hwp.2.1 _ fun i ↦
    ((isSimplexState_iff _).mp (isSimplexState_seirFlowTraj hbal hwp hz₀ k) i).2.2.2.1

/-- Active population `S_w + E_w + X_w` stays in `[0, ∑ i, N i]` along any well-posed simplex
trajectory. -/
theorem weightedActive_mem_Icc (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀) (k : ℕ) :
    weightedSusceptible N (seirFlowTraj h N β σ δ F px z₀ k) +
      weightedExposed N (seirFlowTraj h N β σ δ F px z₀ k) +
      weightedInfected N (seirFlowTraj h N β σ δ F px z₀ k) ∈ Set.Icc 0 (∑ i : Fin n, N i) := by
  have hz := (isSimplexState_iff _).mp (isSimplexState_seirFlowTraj hbal hwp hz₀ k)
  have hsum : weightedSusceptible N (seirFlowTraj h N β σ δ F px z₀ k) +
      weightedExposed N (seirFlowTraj h N β σ δ F px z₀ k) +
      weightedInfected N (seirFlowTraj h N β σ δ F px z₀ k) =
      ∑ i : Fin n, N i * ((seirFlowTraj h N β σ δ F px z₀ k).s i +
        (seirFlowTraj h N β σ δ F px z₀ k).e i + (seirFlowTraj h N β σ δ F px z₀ k).x i) := by
    simp only [weightedSusceptible_apply, weightedExposed_apply, weightedInfected_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hsum]
  refine weighted_comp_mem_Icc hwp.2.1 _ fun i ↦
    ⟨by linarith [(hz i).1.1, (hz i).2.1.1, (hz i).2.2.1.1],
     by have hm := (hz i).2.2.2.2; rw [nodeMass_apply] at hm; linarith [(hz i).2.2.2.1.1]⟩

private lemma exists_tendsto_of_antitone_Icc {a : ℕ → ℝ} {M : ℝ}
    (hanti : Antitone a) (hmem : ∀ k, a k ∈ Set.Icc 0 M) :
    ∃ L : ℝ, L ∈ Set.Icc 0 M ∧ Filter.Tendsto a Filter.atTop (nhds L) := by
  have hbdd : BddBelow (Set.range a) := ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ (hmem k).1⟩
  refine ⟨⨅ k, a k, ⟨le_ciInf fun k ↦ (hmem k).1, le_trans (ciInf_le hbdd 0) (hmem 0).2⟩,
    tendsto_atTop_ciInf hanti hbdd⟩

/-- Convergence of `weightedSusceptible` along any well-posed simplex trajectory to a limit in
`[0, ∑ i, N i]`. -/
theorem exists_tendsto_weightedSusceptible (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀) :
    ∃ S : ℝ, S ∈ Set.Icc 0 (∑ i : Fin n, N i) ∧
      Filter.Tendsto (fun k ↦ weightedSusceptible N (seirFlowTraj h N β σ δ F px z₀ k))
        Filter.atTop (nhds S) :=
  exists_tendsto_of_antitone_Icc (weightedSusceptible_antitone hbal hwp hz₀)
    (weightedSusceptible_mem_Icc hbal hwp hz₀)

/-- Convergence of `weightedSusceptible + weightedExposed` along any well-posed simplex
trajectory to a limit in `[0, ∑ i, N i]`. -/
theorem exists_tendsto_weightedSusceptible_add_weightedExposed (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀) :
    ∃ SE : ℝ, SE ∈ Set.Icc 0 (∑ i : Fin n, N i) ∧
      Filter.Tendsto (fun k ↦ weightedSusceptible N (seirFlowTraj h N β σ δ F px z₀ k) +
        weightedExposed N (seirFlowTraj h N β σ δ F px z₀ k)) Filter.atTop (nhds SE) :=
  exists_tendsto_of_antitone_Icc
    (weightedSusceptible_add_weightedExposed_antitone hbal hwp hz₀) fun k ↦
      ⟨by linarith [(weightedSusceptible_mem_Icc hbal hwp hz₀ k).1,
          (weightedExposed_mem_Icc hbal hwp hz₀ k).1],
       by linarith [(weightedActive_mem_Icc hbal hwp hz₀ k).2,
          (weightedInfected_mem_Icc hbal hwp hz₀ k).1]⟩

/-- Convergence of active population `S_w + E_w + X_w` along any well-posed simplex trajectory
to a limit in `[0, ∑ i, N i]`. -/
theorem exists_tendsto_weightedActive (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀) :
    ∃ A : ℝ, A ∈ Set.Icc 0 (∑ i : Fin n, N i) ∧
      Filter.Tendsto (fun k ↦ weightedSusceptible N (seirFlowTraj h N β σ δ F px z₀ k) +
        weightedExposed N (seirFlowTraj h N β σ δ F px z₀ k) +
        weightedInfected N (seirFlowTraj h N β σ δ F px z₀ k)) Filter.atTop (nhds A) :=
  exists_tendsto_of_antitone_Icc (weightedActive_antitone hbal hwp hz₀)
    (weightedActive_mem_Icc hbal hwp hz₀)

/-- Convergence of `weightedRecovered` along any well-posed simplex trajectory to a limit in
`[0, ∑ i, N i]`. -/
theorem exists_tendsto_weightedRecovered (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀) :
    ∃ R : ℝ, R ∈ Set.Icc 0 (∑ i : Fin n, N i) ∧
      Filter.Tendsto (fun k ↦ weightedRecovered N (seirFlowTraj h N β σ δ F px z₀ k))
        Filter.atTop (nhds R) := by
  have hmem := weightedRecovered_mem_Icc hbal hwp hz₀
  have hbdd : BddAbove (Set.range fun k ↦
      weightedRecovered N (seirFlowTraj h N β σ δ F px z₀ k)) :=
    ⟨∑ i : Fin n, N i, fun _ ⟨k, hk⟩ ↦ hk ▸ (hmem k).2⟩
  refine ⟨⨆ k, weightedRecovered N (seirFlowTraj h N β σ δ F px z₀ k),
    ⟨le_trans (hmem 0).1 (le_ciSup hbdd 0), ciSup_le fun k ↦ (hmem k).2⟩,
    tendsto_atTop_ciSup (weightedRecovered_monotone hbal hwp hz₀) hbdd⟩

private lemma tendsto_step_diff_zero {a d : ℕ → ℝ} {L : ℝ}
    (ha : Filter.Tendsto a Filter.atTop (nhds L)) (hd : ∀ k, d k = a k - a (k + 1)) :
    Filter.Tendsto d Filter.atTop (nhds 0) := by
  have hd' : d = fun k ↦ a k - a (k + 1) := funext hd
  rw [hd', ← sub_self L]; exact ha.sub ((Filter.tendsto_add_atTop_iff_nat 1).mpr ha)

/-- Vanishing of the per-step population-weighted incidence decrement
`h ∑ i, N i * β k i * x_i^k * s_i^k` as `k → ∞`. -/
theorem tendsto_weightedIncidence_step_zero (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀) :
    Filter.Tendsto (fun k ↦ h * ∑ i : Fin n, N i * β k i *
      (seirFlowTraj h N β σ δ F px z₀ k).x i * (seirFlowTraj h N β σ δ F px z₀ k).s i)
      Filter.atTop (nhds 0) := by
  obtain ⟨S, _, hS⟩ := exists_tendsto_weightedSusceptible hbal hwp hz₀
  refine tendsto_step_diff_zero hS fun k ↦ ?_
  obtain ⟨_, hN, hFk, hpxk, _, _, _, hz, hle⟩ := step_hyp_at hbal hwp hz₀ k
  rw [isSimplexState_iff] at hz; rw [seirFlowTraj_succ, weightedSusceptible_seirFlowStep
    (fun i ↦ (hN i).ne') hFk hpxk (fun i ↦ (hz i).2.2.1.1) hle]; ring

/-- Vanishing of the per-step population-weighted exposed transition decrement
`h ∑ i, N i * σ k i * e_i^k` as `k → ∞`. -/
theorem tendsto_weightedExposed_step_zero (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀) :
    Filter.Tendsto (fun k ↦ h * ∑ i : Fin n,
      N i * σ k i * (seirFlowTraj h N β σ δ F px z₀ k).e i) Filter.atTop (nhds 0) := by
  obtain ⟨SE, _, hSE⟩ := exists_tendsto_weightedSusceptible_add_weightedExposed hbal hwp hz₀
  refine tendsto_step_diff_zero hSE fun k ↦ ?_
  obtain ⟨_, hN, hFk, hpxk, _, _, _, hz, hle⟩ := step_hyp_at hbal hwp hz₀ k
  rw [isSimplexState_iff] at hz; rw [seirFlowTraj_succ,
    weightedSusceptible_add_weightedExposed_seirFlowStep (fun i ↦ (hN i).ne') hFk hpxk
      (fun i ↦ (hz i).2.2.1.1) hle]; ring

/-- Vanishing of the per-step population-weighted recovery decrement
`h ∑ i, N i * δ k i * x_i^k` as `k → ∞`. -/
theorem tendsto_weightedInfected_step_zero (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀) :
    Filter.Tendsto (fun k ↦ h * ∑ i : Fin n,
      N i * δ k i * (seirFlowTraj h N β σ δ F px z₀ k).x i) Filter.atTop (nhds 0) := by
  obtain ⟨A, _, hA⟩ := exists_tendsto_weightedActive hbal hwp hz₀
  refine tendsto_step_diff_zero hA fun k ↦ ?_
  obtain ⟨_, hN, hFk, hpxk, _, _, _, hz, hle⟩ := step_hyp_at hbal hwp hz₀ k
  rw [isSimplexState_iff] at hz; rw [seirFlowTraj_succ, weightedActive_seirFlowStep
    (fun i ↦ (hN i).ne') hFk hpxk (fun i ↦ (hz i).2.2.1.1) hle]; ring

end TrajectoryMonotonicity

end PopulationWeightedConservation

section StaticSufficientConditions

variable {n : ℕ}

private lemma step_bounds_of_travel_le {h β δ σ pT B : ℝ} (hh : 0 < h) (hβ : 0 < β)
    (hδ : 0 < δ) (hσ : 0 < σ) (hpT : pT ≤ B) (hB : 0 ≤ B)
    (hhβ : h * (β + B) ≤ 1) (hhσ : h * (σ + B) ≤ 1) (hhδ : h * (δ + B) ≤ 1) :
    h * β ∈ Set.Ioc 0 1 ∧ h * δ ∈ Set.Ioc 0 1 ∧ h * σ ∈ Set.Ioc 0 1 ∧
      h * (β + pT) ≤ 1 ∧ h * (σ + pT) ≤ 1 ∧ h * (δ + pT) ≤ 1 :=
  ⟨⟨mul_pos hh hβ, le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB) hh.le) hhβ⟩,
   ⟨mul_pos hh hδ, le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB) hh.le) hhδ⟩,
   ⟨mul_pos hh hσ, le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB) hh.le) hhσ⟩,
   le_trans (mul_le_mul_of_nonneg_left (add_le_add_right hpT β) hh.le) hhβ,
   le_trans (mul_le_mul_of_nonneg_left (add_le_add_right hpT σ) hh.le) hhσ,
   le_trans (mul_le_mul_of_nonneg_left (add_le_add_right hpT δ) hh.le) hhδ⟩

/-- Static, trajectory-independent sufficient condition ensuring both forward invariance of the
simplex with uniform infection cap `Xmax ∈ (0, 1)` and `IsWellPosedParams` for heterogeneous
infected travel rates `px k i ≤ outflowRate N (F k) i`. -/
theorem isWellPosedParams_of_static_bound {h : ℝ} {N : Fin n → ℝ}
    {β σ δ : ℕ → Fin n → ℝ} {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {px : ℕ → Fin n → ℝ}
    {z₀ : PopulationProportions n} {Xmax : ℝ}
    (hh : 0 < h) (hN : ∀ i, 0 < N i) (hF : ∀ k i j, 0 ≤ F k i j) (hdiag : ∀ k i, F k i i = 0)
    (hbal : IsFlowBalanced F) (hβ : ∀ k i, 0 < β k i) (hδ : ∀ k i, 0 < δ k i)
    (hσ : ∀ k i, 0 < σ k i)
    (hpx : ∀ k i, 0 ≤ px k i ∧ px k i ≤ outflowRate N (F k) i ∧ outflowRate N (F k) i ≤ 1)
    (hz₀ : IsSimplexState z₀) (hXmax : Xmax ∈ Set.Ioo (0 : ℝ) 1)
    (hx₀ : ∀ i, z₀.x i ≤ Xmax)
    (hdrift : ∀ k i,
      σ k i * (1 - Xmax) + outflowRate N (F k) i * Xmax ≤ (δ k i + px k i) * Xmax)
    (hstep_bd : ∀ k i, h * (δ k i + px k i + σ k i) ≤ 1 ∧
      let pMax := px k i + (outflowRate N (F k) i - px k i) / (1 - Xmax)
      h * (β k i + pMax) ≤ 1 ∧ h * (σ k i + pMax) ≤ 1 ∧ h * (δ k i + pMax) ≤ 1) :
    (∀ k, IsSimplexState (seirFlowTraj h N β σ δ F px z₀ k) ∧
      ∀ i, (seirFlowTraj h N β σ δ F px z₀ k).x i ≤ Xmax) ∧
    IsWellPosedParams h N β σ δ F px z₀ := by
  have h1mX : 0 < 1 - Xmax := sub_pos.mpr hXmax.2
  have hlocal : ∀ k (z : PopulationProportions n), IsSimplexState z → (∀ i, z.x i ≤ Xmax) →
      ∀ i, (h * β k i ∈ Set.Ioc 0 1 ∧ h * δ k i ∈ Set.Ioc 0 1 ∧ h * σ k i ∈ Set.Ioc 0 1 ∧
        h * (β k i + nonInfectedTravelProb N (F k) (px k) z i) ≤ 1 ∧
        h * (σ k i + nonInfectedTravelProb N (F k) (px k) z i) ≤ 1 ∧
        h * (δ k i + nonInfectedTravelProb N (F k) (px k) z i) ≤ 1) ∧
        (h * (δ k i + px k i) ≤ 1 ∧ px k i * z.x i ≤ outflowRate N (F k) i ∧
          (nonInfectedMass z i = 0 → px k i * z.x i = outflowRate N (F k) i)) := by
    intro k z hz hxle i
    have hzi := (isSimplexState_iff z).mp hz i
    have hm_eq : nonInfectedMass z i = 1 - z.x i := by
      linarith [nonInfectedMass_add_x z i, hzi.2.2.2.2]
    have hm_ge : 1 - Xmax ≤ nonInfectedMass z i := by linarith [hxle i]
    have hm_ne : nonInfectedMass z i ≠ 0 := (lt_of_lt_of_le h1mX hm_ge).ne'
    let pMax := px k i + (outflowRate N (F k) i - px k i) / (1 - Xmax)
    have hpMax_nn : 0 ≤ pMax :=
      add_nonneg (hpx k i).1 (div_nonneg (sub_nonneg.mpr (hpx k i).2.1) h1mX.le)
    have hpT_le : nonInfectedTravelProb N (F k) (px k) z i ≤ pMax := by
      rw [nonInfectedTravelProb_apply, show outflowRate N (F k) i - px k i * z.x i =
          px k i * nonInfectedMass z i + (outflowRate N (F k) i - px k i) by rw [hm_eq]; ring,
        add_div, mul_div_cancel_right₀ _ hm_ne]
      exact add_le_add_right
        (div_le_div_of_nonneg_left (sub_nonneg.mpr (hpx k i).2.1) h1mX hm_ge) (px k i)
    obtain ⟨hhδpxσ, hhβM, hhσM, hhδM⟩ := hstep_bd k i
    exact ⟨step_bounds_of_travel_le hh (hβ k i) (hδ k i) (hσ k i) hpT_le hpMax_nn
        hhβM hhσM hhδM,
      ⟨le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hσ k i).le) hh.le) hhδpxσ,
       le_trans (mul_le_of_le_one_right (hpx k i).1 hzi.2.2.1.2) (hpx k i).2.1,
       fun hm0 ↦ absurd hm0 hm_ne⟩⟩
  have hinv : ∀ k, IsSimplexState (seirFlowTraj h N β σ δ F px z₀ k) ∧
      ∀ i, (seirFlowTraj h N β σ δ F px z₀ k).x i ≤ Xmax := by
    intro k; induction k with
    | zero => exact ⟨hz₀, hx₀⟩
    | @succ k ih =>
      obtain ⟨hzk, hxlek⟩ := ih
      set z := seirFlowTraj h N β σ δ F px z₀ k
      have hloc := hlocal k z hzk hxlek
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [seirFlowTraj_succ]
        exact isSimplexState_seirFlowStep_of_bounds hh hN (hF k) (hdiag k)
          ((isFlowBalanced_iff F).mp hbal k)
          (fun i ↦ ⟨(hpx k i).1, le_trans (hpx k i).2.1 (hpx k i).2.2⟩)
          (fun i ↦ ⟨hβ k i, hδ k i, hσ k i, (hloc i).1.2.2.2.1, (hloc i).1.2.2.2.2.1,
            (hloc i).1.2.2.2.2.2, (hloc i).2⟩) hzk
      · rw [seirFlowTraj_succ, seirFlowStep_x]
        have hzi := (isSimplexState_iff z).mp hzk i
        have hmass := hzi.2.2.2.2; rw [nodeMass_apply] at hmass
        have hσe : σ k i * z.e i ≤ σ k i * (1 - z.x i) :=
          mul_le_mul_of_nonneg_left (by linarith [hzi.1.1, hzi.2.2.2.1.1]) (hσ k i).le
        have hinflow_le : ∑ j ∈ Finset.univ.erase i,
            (N j / N i) * routingWeight (F k) i j * px k j * z.x j ≤
            outflowRate N (F k) i * Xmax := by
          have hterm_le : ∀ j ∈ Finset.univ.erase i,
              (N j / N i) * routingWeight (F k) i j * px k j * z.x j ≤
                (F k i j / N i) * Xmax := fun j _ ↦ by
            have hzj := (isSimplexState_iff z).mp hzk j
            have hpxz_le : px k j * z.x j ≤ outflowRate N (F k) j * Xmax :=
              mul_le_mul (hpx k j).2.1 (hxlek j) hzj.2.2.1.1
                (outflowRate_nonneg (hN j).le fun l _ ↦ hF k l j)
            have hNi : N i ≠ 0 := (hN i).ne'
            have h2 : ((N j / N i) * routingWeight (F k) i j) *
                (outflowRate N (F k) j * Xmax) =
                ((outflowRate N (F k) j * routingWeight (F k) i j * N j) / N i) * Xmax := by
              field_simp
            rw [show (N j / N i) * routingWeight (F k) i j * px k j * z.x j =
              ((N j / N i) * routingWeight (F k) i j) * (px k j * z.x j) by ring]
            refine le_trans (mul_le_mul_of_nonneg_left hpxz_le (mul_nonneg
              (div_nonneg (hN j).le (hN i).le) (routingWeight_nonneg fun l _ ↦ hF k l j))) ?_
            rw [h2, ← flow_eq_outflowRate_mul_routingWeight_mul_pop (hN j).ne'
              (fun l ↦ hF k l j) (hdiag k j)]
          refine le_trans (Finset.sum_le_sum hterm_le) ?_
          rw [← Finset.sum_mul, ← Finset.sum_div, (isFlowBalanced_iff F).mp hbal k i,
            ← outflowRate_apply]
        have hmul_le : h * (σ k i * z.e i - (δ k i + px k i) * z.x i +
            ∑ j ∈ Finset.univ.erase i,
              (N j / N i) * routingWeight (F k) i j * px k j * z.x j) ≤
            h * (σ k i * (1 - z.x i) - (δ k i + px k i) * z.x i +
              outflowRate N (F k) i * Xmax) := mul_le_mul_of_nonneg_left (by linarith) hh.le
        have hzx_le : (1 - h * (δ k i + px k i + σ k i)) * z.x i ≤
            (1 - h * (δ k i + px k i + σ k i)) * Xmax :=
          mul_le_mul_of_nonneg_left (hxlek i) (sub_nonneg.mpr (hstep_bd k i).1)
        have hdrift_neg : h * (σ k i * (1 - Xmax) + outflowRate N (F k) i * Xmax -
            (δ k i + px k i) * Xmax) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hh.le (sub_nonpos.mpr (hdrift k i))
        linarith
  refine ⟨hinv, ?_⟩
  rw [isWellPosedParams_iff, isPaperParamAssump_iff]
  refine ⟨hh, hN, hF, hdiag, fun k i ↦ ⟨(hpx k i).1, le_trans (hpx k i).2.1 (hpx k i).2.2⟩,
    fun k i ↦ ?_, fun k i ↦ (hlocal k _ (hinv k).1 (hinv k).2 i).2⟩
  have h1 := (hlocal k _ (hinv k).1 (hinv k).2 i).1
  exact ⟨hβ k i, hδ k i, hσ k i, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩

/-- Static sufficient condition ensuring forward invariance of the simplex and `IsWellPosedParams`
when infected individuals travel at the exact node outflow rate `px k i = outflowRate N (F k) i`,
valid for arbitrary initial simplex states (including `z₀.x i = 1`). -/
theorem isWellPosedParams_of_eq_outflowRate {h : ℝ} {N : Fin n → ℝ}
    {β σ δ : ℕ → Fin n → ℝ} {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {px : ℕ → Fin n → ℝ}
    {z₀ : PopulationProportions n}
    (hh : 0 < h) (hN : ∀ i, 0 < N i) (hF : ∀ k i j, 0 ≤ F k i j) (hdiag : ∀ k i, F k i i = 0)
    (hbal : IsFlowBalanced F) (hpx_eq : ∀ k i, px k i = outflowRate N (F k) i)
    (hγ_le : ∀ k i, outflowRate N (F k) i ≤ 1)
    (hrate_pos : ∀ k i, 0 < β k i ∧ 0 < δ k i ∧ 0 < σ k i)
    (hstep_le : ∀ k i, h * (β k i + outflowRate N (F k) i) ≤ 1 ∧
      h * (σ k i + outflowRate N (F k) i) ≤ 1 ∧ h * (δ k i + outflowRate N (F k) i) ≤ 1)
    (hz₀ : IsSimplexState z₀) :
    (∀ k, IsSimplexState (seirFlowTraj h N β σ δ F px z₀ k)) ∧
      IsWellPosedParams h N β σ δ F px z₀ := by
  have hγ_nn : ∀ k i, 0 ≤ outflowRate N (F k) i :=
    fun k i ↦ outflowRate_nonneg (hN i).le fun j _ ↦ hF k j i
  have hlocal : ∀ k (z : PopulationProportions n), IsSimplexState z →
      ∀ i, (h * β k i ∈ Set.Ioc 0 1 ∧ h * δ k i ∈ Set.Ioc 0 1 ∧ h * σ k i ∈ Set.Ioc 0 1 ∧
        h * (β k i + nonInfectedTravelProb N (F k) (px k) z i) ≤ 1 ∧
        h * (σ k i + nonInfectedTravelProb N (F k) (px k) z i) ≤ 1 ∧
        h * (δ k i + nonInfectedTravelProb N (F k) (px k) z i) ≤ 1) ∧
        (h * (δ k i + px k i) ≤ 1 ∧ px k i * z.x i ≤ outflowRate N (F k) i ∧
          (nonInfectedMass z i = 0 → px k i * z.x i = outflowRate N (F k) i)) := by
    intro k z hz i
    have hzi := (isSimplexState_iff z).mp hz i
    have hm_eq : nonInfectedMass z i = 1 - z.x i := by
      linarith [nonInfectedMass_add_x z i, hzi.2.2.2.2]
    have hpT_le : nonInfectedTravelProb N (F k) (px k) z i ≤ outflowRate N (F k) i := by
      rw [nonInfectedTravelProb_apply, hpx_eq k i]
      by_cases hm0 : nonInfectedMass z i = 0
      · rw [hm0, div_zero]; exact hγ_nn k i
      · rw [show outflowRate N (F k) i - outflowRate N (F k) i * z.x i =
            outflowRate N (F k) i * nonInfectedMass z i by rw [hm_eq]; ring,
          mul_div_cancel_right₀ _ hm0]
    obtain ⟨hβ, hδ, hσ⟩ := hrate_pos k i
    obtain ⟨hhβγ, hhσγ, hhδγ⟩ := hstep_le k i
    exact ⟨step_bounds_of_travel_le hh hβ hδ hσ hpT_le (hγ_nn k i) hhβγ hhσγ hhδγ,
      ⟨by rw [hpx_eq k i]; exact hhδγ,
       by rw [hpx_eq k i]; exact mul_le_of_le_one_right (hγ_nn k i) hzi.2.2.1.2,
       fun hm0 ↦ by rw [hpx_eq k i, show z.x i = 1 by linarith, mul_one]⟩⟩
  have hinv : ∀ k, IsSimplexState (seirFlowTraj h N β σ δ F px z₀ k) := fun k ↦ by
    induction k with
    | zero => exact hz₀
    | @succ k ih =>
      rw [seirFlowTraj_succ]; have hloc := hlocal k _ ih
      exact isSimplexState_seirFlowStep_of_bounds hh hN (hF k) (hdiag k)
        ((isFlowBalanced_iff F).mp hbal k)
        (fun i ↦ ⟨hpx_eq k i ▸ hγ_nn k i, hpx_eq k i ▸ hγ_le k i⟩)
        (fun i ↦ ⟨(hrate_pos k i).1, (hrate_pos k i).2.1, (hrate_pos k i).2.2,
          (hloc i).1.2.2.2.1, (hloc i).1.2.2.2.2.1, (hloc i).1.2.2.2.2.2, (hloc i).2⟩) ih
  refine ⟨hinv, ?_⟩
  rw [isWellPosedParams_iff, isPaperParamAssump_iff]
  refine ⟨hh, hN, hF, hdiag, fun k i ↦ ⟨hpx_eq k i ▸ hγ_nn k i, hpx_eq k i ▸ hγ_le k i⟩,
    fun k i ↦ ?_, fun k i ↦ (hlocal k _ (hinv k) i).2⟩
  have h1 := (hlocal k _ (hinv k) i).1
  exact ⟨(hrate_pos k i).1, (hrate_pos k i).2.1, (hrate_pos k i).2.2,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩

end StaticSufficientConditions

section Counterexamples

/-- Explicit counterexample showing that the literal preprint parameter inequalities
(`IsPaperParamAssump`), together with standing positivity, simplex initial conditions, balanced
flows, and travel-rate feasibility `p_i^{x,k} x_i^k ≤ γ_i^k`, do not preserve simplex
non-negativity when the infected outflow step bound `h (δ_i^k + p_i^{x,k}) ≤ 1` fails:
here `x_0^1 = -1 / 40`. -/
theorem counterexample_paperParamAssump_infected_outflow :
    ∃ (h : ℝ) (N : Fin 2 → ℝ) (β σ δ : ℕ → Fin 2 → ℝ)
      (F : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (px : ℕ → Fin 2 → ℝ)
      (z₀ : PopulationProportions 2),
      (0 < h ∧ (∀ i, 0 < N i) ∧ (∀ k i j, 0 ≤ F k i j) ∧ (∀ k i, F k i i = 0) ∧
        (∀ k i, px k i ∈ Set.Icc 0 1)) ∧
      IsSimplexState z₀ ∧ IsFlowBalanced F ∧
      (∀ k i, px k i * (seirFlowTraj h N β σ δ F px z₀ k).x i ≤ outflowRate N (F k) i ∧
        (nonInfectedMass (seirFlowTraj h N β σ δ F px z₀ k) i = 0 →
          px k i * (seirFlowTraj h N β σ δ F px z₀ k).x i = outflowRate N (F k) i)) ∧
      IsPaperParamAssump h N β σ δ F px z₀ ∧
      (seirFlowTraj h N β σ δ F px z₀ 1).x 0 = -1 / 40 ∧
      ¬ IsSimplexState (seirFlowTraj h N β σ δ F px z₀ 1) := by
  let N : Fin 2 → ℝ := fun _ ↦ 1
  let F : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ if k = 0 then Matrix.of fun i j ↦ if i = j then 0 else 1 / 2 else 0
  let β : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
  let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
  let δ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
  let px : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then ![4 / 5, 0] else 0
  let z₀ : PopulationProportions 2 :=
    { s := ![1 / 2, 1], e := ![0, 0], x := ![1 / 2, 0], r := ![0, 0] }
  let h : ℝ := 1
  have hγ0 : ∀ i, outflowRate N (F 0) i = 1 / 2 := fun i ↦ by
    fin_cases i <;> simp [outflowRate_apply, F, N]
  have hsucc : ∀ m i, outflowRate N (F (m + 1)) i = 0 ∧
      ∀ z, nonInfectedTravelProb N (F (m + 1)) (px (m + 1)) z i = 0 := fun m i ↦ by
    have hγm : outflowRate N (F (m + 1)) i = 0 := by simp [outflowRate_apply, F]
    exact ⟨hγm, fun z ↦ by rw [nonInfectedTravelProb_apply, hγm]; simp [px]⟩
  have hx10 : (seirFlowTraj h N β σ δ F px z₀ 1).x 0 = -1 / 40 := by
    rw [seirFlowTraj_succ, seirFlowTraj_zero, seirFlowStep_x]
    have hfin : ∑ j ∈ Finset.univ.erase (0 : Fin 2),
        (N j / N 0) * routingWeight (F 0) 0 j * px 0 j * z₀.x j = 0 := by
      rw [show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.sum_singleton]
      simp [px, z₀]
    rw [hfin]; simp [h, σ, δ, px, z₀]; norm_num
  refine ⟨h, N, β, σ, δ, F, px, z₀, ⟨by norm_num [h], fun _ ↦ by norm_num [N], ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, hx10, ?_⟩
  · intro k i j; rcases k with _ | m
    · fin_cases i <;> fin_cases j <;> simp [F]
    · simp [F]
  · intro k i; rcases k with _ | m <;> simp [F]
  · intro k i; rcases k with _ | m
    · fin_cases i <;> simp [px]; norm_num
    · simp [px]
  · rw [isSimplexState_iff]; intro i
    fin_cases i <;> simp [nodeMass_apply, z₀]; norm_num
  · rw [isFlowBalanced_iff]; intro k i; rcases k with _ | m
    · fin_cases i <;> simp [F]
    · simp [F]
  · intro k i; rcases k with _ | m
    · rw [seirFlowTraj_zero, hγ0 i]
      fin_cases i <;> simp [nonInfectedMass_apply, px, z₀]; norm_num
    · rw [(hsucc m i).1]; simp [px]
  · rw [isPaperParamAssump_iff]; dsimp only; intro k i; rcases k with _ | m
    · rw [seirFlowTraj_zero]
      fin_cases i <;> simp [outflowRate_apply, nonInfectedMass_apply, F, N, px, z₀] <;>
        norm_num [h, β, δ, σ]
    · rw [(hsucc m i).2 _]; norm_num [h, β, δ, σ]
  · intro hsim; linarith [((isSimplexState_iff _).mp hsim 0).2.2.1.1]

/-- Explicit counterexample showing that the literal preprint parameter inequalities
(`IsPaperParamAssump`), together with standing positivity, simplex initial conditions, balanced
flows, and the infected outflow step bound `h (δ_i^k + p_i^{x,k}) ≤ 1`, do not preserve simplex
non-negativity when `p_i^{x,k} x_i^k > γ_i^k` forces `p_i^{T,k} < 0`: here `s_1^1 = -21 / 100`.
-/
theorem counterexample_paperParamAssump_travel_exceeds_outflow :
    ∃ (h : ℝ) (N : Fin 2 → ℝ) (β σ δ : ℕ → Fin 2 → ℝ)
      (F : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (px : ℕ → Fin 2 → ℝ)
      (z₀ : PopulationProportions 2),
      (0 < h ∧ (∀ i, 0 < N i) ∧ (∀ k i j, 0 ≤ F k i j) ∧ (∀ k i, F k i i = 0) ∧
        (∀ k i, px k i ∈ Set.Icc 0 1)) ∧
      IsSimplexState z₀ ∧ IsFlowBalanced F ∧
      (∀ k i, h * (δ k i + px k i) ≤ 1) ∧
      IsPaperParamAssump h N β σ δ F px z₀ ∧
      (seirFlowTraj h N β σ δ F px z₀ 1).s 1 = -21 / 100 ∧
      ¬ IsSimplexState (seirFlowTraj h N β σ δ F px z₀ 1) := by
  let N : Fin 2 → ℝ := fun _ ↦ 1
  let F : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ if k = 0 then Matrix.of fun i j ↦ if i = j then 0 else 1 / 10 else 0
  let β : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 10
  let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 10
  let δ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 10
  let px : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then ![4 / 5, 0] else 0
  let z₀ : PopulationProportions 2 :=
    { s := ![1 / 2, 1 / 10], e := ![0, 0], x := ![1 / 2, 0], r := ![0, 9 / 10] }
  let h : ℝ := 1
  have hγ0 : ∀ i, outflowRate N (F 0) i = 1 / 10 := fun i ↦ by
    fin_cases i <;> simp [outflowRate_apply, F, N]
  have hpT00 : nonInfectedTravelProb N (F 0) (px 0) z₀ 0 = -3 / 5 := by
    rw [nonInfectedTravelProb_apply, hγ0 0, nonInfectedMass_apply]; simp [px, z₀]; norm_num
  have hpT01 : nonInfectedTravelProb N (F 0) (px 0) z₀ 1 = 1 / 10 := by
    rw [nonInfectedTravelProb_apply, hγ0 1, nonInfectedMass_apply]; simp [px, z₀]; norm_num
  have hsucc : ∀ m i, nonInfectedTravelProb N (F (m + 1)) (px (m + 1))
      (seirFlowTraj h N β σ δ F px z₀ (m + 1)) i = 0 := fun m i ↦ by
    rw [nonInfectedTravelProb_apply]; simp [outflowRate_apply, F, px]
  have hs11 : (seirFlowTraj h N β σ δ F px z₀ 1).s 1 = -21 / 100 := by
    rw [seirFlowTraj_succ, seirFlowTraj_zero, seirFlowStep_s]
    have hfin : ∑ j ∈ Finset.univ.erase (1 : Fin 2),
        (N j / N 1) * routingWeight (F 0) 1 j *
          nonInfectedTravelProb N (F 0) (px 0) z₀ j * z₀.s j =
        (N 0 / N 1) * routingWeight (F 0) 1 0 *
          nonInfectedTravelProb N (F 0) (px 0) z₀ 0 * z₀.s 0 := by
      rw [show (Finset.univ.erase (1 : Fin 2)) = {0} by decide, Finset.sum_singleton]
    have hw10 : routingWeight (F 0) 1 0 = 1 := by
      rw [routingWeight_of_ne (F 0) (by decide)]; simp [F]
    rw [hfin, hw10, hpT00, hpT01]; simp [h, N, β, z₀]; norm_num
  refine ⟨h, N, β, σ, δ, F, px, z₀, ⟨by norm_num [h], fun _ ↦ by norm_num [N], ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, hs11, ?_⟩
  · intro k i j; rcases k with _ | m
    · fin_cases i <;> fin_cases j <;> simp [F]
    · simp [F]
  · intro k i; rcases k with _ | m <;> simp [F]
  · intro k i; rcases k with _ | m
    · fin_cases i <;> simp [px]; norm_num
    · simp [px]
  · rw [isSimplexState_iff]; intro i; fin_cases i <;> simp [nodeMass_apply, z₀] <;> norm_num
  · rw [isFlowBalanced_iff]; intro k i; rcases k with _ | m
    · fin_cases i <;> simp [F]
    · simp [F]
  · intro k i; rcases k with _ | m
    · fin_cases i <;> simp [h, δ, px] <;> norm_num
    · simp [h, δ, px]; norm_num
  · rw [isPaperParamAssump_iff]; dsimp only; intro k i; rcases k with _ | m
    · rw [seirFlowTraj_zero]
      fin_cases i <;> simp [outflowRate_apply, nonInfectedMass_apply, F, N, px, z₀] <;>
        norm_num [h, β, δ, σ]
    · rw [hsucc m i]; norm_num [h, β, δ, σ]
  · intro hsim; linarith [((isSimplexState_iff _).mp hsim 1).1.1]

/-- Explicit counterexample showing that the literal preprint parameter inequalities
(`IsPaperParamAssump`), together with standing positivity, simplex initial conditions, balanced
flows, `h (δ_i^k + p_i^{x,k}) ≤ 1`, and `p_i^{x,k} x_i^k ≤ γ_i^k`, still fail to conserve node
mass or preserve `[0, 1]` when `s_i^k + e_i^k + r_i^k = 0` and `p_i^{x,k} x_i^k < γ_i^k`:
here `nodeMass (z 1) 0 = 3 / 2`. -/
theorem counterexample_paperParamAssump_depleted_noninfected :
    ∃ (h : ℝ) (N : Fin 2 → ℝ) (β σ δ : ℕ → Fin 2 → ℝ)
      (F : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (px : ℕ → Fin 2 → ℝ)
      (z₀ : PopulationProportions 2),
      (0 < h ∧ (∀ i, 0 < N i) ∧ (∀ k i j, 0 ≤ F k i j) ∧ (∀ k i, F k i i = 0) ∧
        (∀ k i, px k i ∈ Set.Icc 0 1)) ∧
      IsSimplexState z₀ ∧ IsFlowBalanced F ∧
      (∀ k i, h * (δ k i + px k i) ≤ 1 ∧
        px k i * (seirFlowTraj h N β σ δ F px z₀ k).x i ≤ outflowRate N (F k) i) ∧
      IsPaperParamAssump h N β σ δ F px z₀ ∧
      nonInfectedMass z₀ 0 = 0 ∧
      nodeMass (seirFlowTraj h N β σ δ F px z₀ 1) 0 = 3 / 2 ∧
      ¬ IsSimplexState (seirFlowTraj h N β σ δ F px z₀ 1) := by
  let N : Fin 2 → ℝ := fun _ ↦ 1
  let F : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ if k = 0 then Matrix.of fun i j ↦ if i = j then 0 else 1 / 2 else 0
  let β : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let δ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let px : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then ![0, 1 / 2] else 0
  let z₀ : PopulationProportions 2 :=
    { s := ![0, 1 / 2], e := ![0, 0], x := ![1, 1 / 2], r := ![0, 0] }
  let h : ℝ := 1
  have hγ0 : ∀ i, outflowRate N (F 0) i = 1 / 2 := fun i ↦ by
    fin_cases i <;> simp [outflowRate_apply, F, N]
  have hpT00 : nonInfectedTravelProb N (F 0) (px 0) z₀ 0 = 0 := by
    rw [nonInfectedTravelProb_apply, nonInfectedMass_apply]; simp [z₀]
  have hpT01 : nonInfectedTravelProb N (F 0) (px 0) z₀ 1 = 1 / 2 := by
    rw [nonInfectedTravelProb_apply, hγ0 1, nonInfectedMass_apply]; simp [px, z₀]; norm_num
  have hsucc : ∀ m i, outflowRate N (F (m + 1)) i = 0 ∧
      ∀ z, nonInfectedTravelProb N (F (m + 1)) (px (m + 1)) z i = 0 := fun m i ↦ by
    have hγm : outflowRate N (F (m + 1)) i = 0 := by simp [outflowRate_apply, F]
    exact ⟨hγm, fun z ↦ by rw [nonInfectedTravelProb_apply, hγm]; simp [px]⟩
  have hw01 : routingWeight (F 0) 0 1 = 1 := by
    rw [routingWeight_of_ne (F 0) (by decide)]; simp [F]
  have her0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have hs10 : (seirFlowTraj h N β σ δ F px z₀ 1).s 0 = 1 / 4 := by
    rw [seirFlowTraj_succ, seirFlowTraj_zero, seirFlowStep_s, her0, Finset.sum_singleton,
      hw01, hpT00, hpT01]
    simp [h, N, β, z₀]; norm_num
  have he10 : (seirFlowTraj h N β σ δ F px z₀ 1).e 0 = 0 := by
    rw [seirFlowTraj_succ, seirFlowTraj_zero, seirFlowStep_e, her0, Finset.sum_singleton,
      hw01, hpT00, hpT01]
    simp [h, N, β, σ, z₀]
  have hx10 : (seirFlowTraj h N β σ δ F px z₀ 1).x 0 = 3 / 4 := by
    rw [seirFlowTraj_succ, seirFlowTraj_zero, seirFlowStep_x, her0, Finset.sum_singleton, hw01]
    simp [h, N, σ, δ, px, z₀]; norm_num
  have hr10 : (seirFlowTraj h N β σ δ F px z₀ 1).r 0 = 1 / 2 := by
    rw [seirFlowTraj_succ, seirFlowTraj_zero, seirFlowStep_r, her0, Finset.sum_singleton,
      hw01, hpT00, hpT01]
    simp [h, N, δ, z₀]
  have hmass10 : nodeMass (seirFlowTraj h N β σ δ F px z₀ 1) 0 = 3 / 2 := by
    rw [nodeMass_apply, hs10, he10, hx10, hr10]; norm_num
  refine ⟨h, N, β, σ, δ, F, px, z₀, ⟨by norm_num [h], fun _ ↦ by norm_num [N], ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, by simp [nonInfectedMass_apply, z₀], hmass10, ?_⟩
  · intro k i j; rcases k with _ | m
    · fin_cases i <;> fin_cases j <;> simp [F]
    · simp [F]
  · intro k i; rcases k with _ | m <;> simp [F]
  · intro k i; rcases k with _ | m
    · fin_cases i <;> simp [px]; norm_num
    · simp [px]
  · rw [isSimplexState_iff]; intro i
    fin_cases i <;> simp [nodeMass_apply, z₀]; norm_num
  · rw [isFlowBalanced_iff]; intro k i; rcases k with _ | m
    · fin_cases i <;> simp [F]
    · simp [F]
  · intro k i; rcases k with _ | m
    · rw [seirFlowTraj_zero, hγ0 i]
      fin_cases i <;> simp [h, δ, px, z₀] <;> norm_num
    · rw [(hsucc m i).1]; simp [h, δ, px]; norm_num
  · rw [isPaperParamAssump_iff]; dsimp only; intro k i; rcases k with _ | m
    · rw [seirFlowTraj_zero]
      fin_cases i <;> simp [outflowRate_apply, nonInfectedMass_apply, F, N, px, z₀] <;>
        norm_num [h, β, δ, σ]
    · rw [(hsucc m i).2 _]; norm_num [h, β, δ, σ]
  · intro hsim; linarith [((isSimplexState_iff _).mp hsim 0).2.2.2.2]

end Counterexamples

end Papers.arxiv_2104_07600

