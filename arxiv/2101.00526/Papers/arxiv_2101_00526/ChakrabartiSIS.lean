module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Rodriguez Lucatero, "Analysis of
   some Epidemic Models in complex networks and some ideas about isolation strategies",
   arXiv:2101.00526 (v1), https://arxiv.org/abs/2101.00526. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Data.Set.Card

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Chakrabarti Discrete Network SIS Model and Fast Extinction

This module formalizes under standard Lean axioms the discrete-time nonlinear network SIS
epidemic model of Chakrabarti et al. as presented in Carlos Rodriguez Lucatero, *Analysis of some
Epidemic Models in complex networks and some ideas about isolation strategies* (`arXiv:2101.00526`,
v1), together with its Markov simplex-invariance characterization, linearized survival matrix,
spectral survivability score, trajectory-level and Markov-invariant global exponential
fast-extinction theorems, homogeneous undirected-network specialization, and concrete `K_3` and
`K_5` sharpness counterexamples.

Each node `i : V` in a finite network evolves across three mutually exclusive states at discrete
time steps `t : ℕ`:
* carrier / infected (`Has Info`), with probability `p_i(t)`;
* susceptible (`No Info`, operational without the virus), with probability `q_i(t)`;
* failed / dead (`Dead`), with complementary probability `1 - p_i(t) - q_i(t)`.

At each step, node `j` attempts to broadcast with probability `r_j`, directed link `j → i` is up
with probability `β_{ji}` (`β_{ii} = 0`), active nodes fail with probability `δ_i > 0`, and dead
nodes recover to the susceptible state with probability `γ_i`. Under node-state independence, the
probability `ζ_i` that node `i` receives no infection from its neighbors is
`∏_j (1 - r_j β_{ji} p_j)`, and the nonlinear evolution preserves the probability simplex for every
initial probability state if and only if `δ_i ≤ ∏_j (1 - r_j β_{ji})`
(`ChakrabartiSIS.IsMarkovStep`). Summing the carrier and susceptible equations cancels the nonlinear
product `ζ_i` identically, yielding a closed-form geometric trajectory for the operational
probability `p_i(t) + q_i(t)` toward `γ_i / (γ_i + δ_i)`. Combining this decoupled relaxation with
the Bernoulli union bound and Perron–Frobenius perturbation theory for reducible nonnegative
matrices establishes global exponential decay of the expected carrier count `∑_i p_i(t)` whenever
the survivability score `s = |λ_{1,S}|` is strictly less than `1`.

## Main declarations

* `Papers.arxiv_2101_00526.ChakrabartiSIS`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.IsMarkovStep`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.forall_step_isProb_iff`: heterogeneous network
  parameters `(r, β, δ, γ)`, Markov stay condition, and exact simplex-invariance characterization.
* `Papers.arxiv_2101_00526.SISNodeState`, `Papers.arxiv_2101_00526.SISNodeState.deadProb`,
  `Papers.arxiv_2101_00526.SISNodeState.IsProb`,
  `Papers.arxiv_2101_00526.SISNodeState.fullCarrierState`: node state probability pairs `(p, q)`
  and simplex membership.
* `Papers.arxiv_2101_00526.ChakrabartiSIS.zeta`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.delta_le_zeta`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.zeta_le_one`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.one_sub_zeta_le_sum`: independent non-infection
  probability `ζ_i` and its lower, upper, and Bernoulli union bounds.
* `Papers.arxiv_2101_00526.ChakrabartiSIS.step`, `Papers.arxiv_2101_00526.ChakrabartiSIS.orbit`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.step_isProb`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.orbit_isProb`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.step_up_prob_eq`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.orbit_up_prob_eq`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.diseaseFreeState`: discrete-time map, iterated orbits,
  simplex invariance, exact operational-probability closed form, and disease-free fixed point.
* `Papers.arxiv_2101_00526.ChakrabartiSIS.survivalMatrix`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.survivabilityScore`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.norm_le_survivabilityScore_of_mem_spectrum`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.exists_nonneg_eigenvector_survivabilityScore`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.expectedCarriers`: survival matrix `S`, survivability
  score `s = |λ_{1,S}|`, spectral-radius characterization, and expected carrier count `\widehat{C}`.
* `Papers.arxiv_2101_00526.ChakrabartiSIS.fast_extinction_of_orbit_isProb`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.tendsto_expectedCarriers_atTop_zero_of_orbit_isProb`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.fast_extinction_of_survivabilityScore_lt_one`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.tendsto_expectedCarriers_atTop_zero`: trajectory-level
  and unconditional Markov global exponential fast extinction when `s < 1`.
* `Papers.arxiv_2101_00526.homogeneousChakrabartiSIS`,
  `Papers.arxiv_2101_00526.isMarkovStep_homogeneousChakrabartiSIS_iff`,
  `Papers.arxiv_2101_00526.survivalMatrix_homogeneousChakrabartiSIS`,
  `Papers.arxiv_2101_00526.survivabilityScore_homogeneousChakrabartiSIS`,
  `Papers.arxiv_2101_00526.survivabilityScore_homogeneous_lt_one_iff`,
  `Papers.arxiv_2101_00526.homogeneous_fast_extinction_of_threshold_lt_one`,
  `Papers.arxiv_2101_00526.survivabilityScore_homogeneous_one_lt_one_iff`: homogeneous simple
  graph specialization (unconditional on the stay bound), Markov step characterization, exact
  spectral identity `(1 - δ) + (r γ / (γ + δ)) λ_{1,B}`, repaired fast-extinction threshold, and
  `r = 1` specialization.
* `Papers.arxiv_2101_00526.k3HomogeneousCounterexample`,
  `Papers.arxiv_2101_00526.survivabilityScore_k3HomogeneousCounterexample`,
  `Papers.arxiv_2101_00526.k3_homogeneous_omitted_r_counterexample`: concrete `K_3` Markov
  witness separating the exact threshold from the `r`-omitted formula.
* `Papers.arxiv_2101_00526.k5NonMarkovCounterexample`, `Papers.arxiv_2101_00526.k5HalfState`,
  `Papers.arxiv_2101_00526.survivabilityScore_k5NonMarkovCounterexample`,
  `Papers.arxiv_2101_00526.k5_non_markov_divergence_counterexample`: concrete `K_5` finite-step
  witness in `(0, 1]` with `s = 1 / 2 < 1` whose trajectory leaves the simplex at `t = 1` and
  diverges to `-∞` when `IsMarkovStep` is omitted.

## Source correspondence

Corresponds to `SpreadIsolCRL.tex`, Section
(Subsection *Discrete SIS epidemic model*, lines 328–395):
* Node transition diagram Figure : `ChakrabartiSIS`,
  `ChakrabartiSIS.IsMarkovStep`, `ChakrabartiSIS.forall_step_isProb_iff`, `SISNodeState`,
  `SISNodeState.deadProb`, `SISNodeState.IsProb`, `ChakrabartiSIS.step_isProb`.
* Equation  (Eq. 9): `ChakrabartiSIS.zeta`.
* Equations  and  (Eqs. 10–11): `ChakrabartiSIS.step`,
  `ChakrabartiSIS.orbit`, `ChakrabartiSIS.orbit_up_prob_eq`, `ChakrabartiSIS.diseaseFreeState`.
* Definition  (Definition 3.5): `ChakrabartiSIS.survivalMatrix`,
  `ChakrabartiSIS.survivabilityScore`, `ChakrabartiSIS.expectedCarriers`.
* Theorem  (Theorem 3.6): `ChakrabartiSIS.fast_extinction_of_orbit_isProb`,
  `ChakrabartiSIS.tendsto_expectedCarriers_atTop_zero_of_orbit_isProb`,
  `ChakrabartiSIS.fast_extinction_of_survivabilityScore_lt_one`,
  `ChakrabartiSIS.tendsto_expectedCarriers_atTop_zero`, `k5_non_markov_divergence_counterexample`.
* Corollary  (Corollary 3.7): `homogeneousChakrabartiSIS`,
  `isMarkovStep_homogeneousChakrabartiSIS_iff`, `survivalMatrix_homogeneousChakrabartiSIS`,
  `survivabilityScore_homogeneousChakrabartiSIS`, `survivabilityScore_homogeneous_lt_one_iff`,
  `homogeneous_fast_extinction_of_threshold_lt_one`,
  `survivabilityScore_homogeneous_one_lt_one_iff`, `k3_homogeneous_omitted_r_counterexample`.

## Formalization Notes

1. **Small-timestep Markov stay condition in Theorem **
   (`arXiv:2101.00526v1`, `SpreadIsolCRL.tex` lines 331, 356–362, and 380–382): The prose motivating
   Section  notes that Chakrabarti et al. consider small discrete timesteps
   `\Delta t \to 0`, whereas the formal recurrence (Equations –) and
   Theorem  are stated for discrete parameters `r_i, \beta_{ij}, \delta_i > 0,
   \gamma_i` without writing an explicit upper bound on `\delta_i` relative to
   `\prod_j (1 - r_j \beta_{ji})`. For fixed discrete-step parameters in `(0, 1]`, the susceptible
   stay coefficient `\zeta_i(p) - \delta_i` in Equation  preserves the node
   probability simplex across all probability states if and only if
   `\delta_i \le \prod_j (1 - r_j \beta_{ji})` (`ChakrabartiSIS.IsMarkovStep`, characterized by
   `ChakrabartiSIS.forall_step_isProb_iff`), a condition automatically satisfied when the per-step
   rates `r_j, \delta_i = O(\Delta t)` are sufficiently small. Without either
   `ChakrabartiSIS.IsMarkovStep` (`ChakrabartiSIS.fast_extinction_of_survivabilityScore_lt_one`) or
   simplex invariance along the trajectory (`ChakrabartiSIS.fast_extinction_of_orbit_isProb`),
   parameters in `(0, 1]` with `s < 1` can exit the simplex and diverge: on `K_5` with `r = 1`,
   `\delta = 9/10`, `\gamma = 1/10`, and initial probability state `p_i(0) = q_i(0) = 1/2`
   (`k5_non_markov_divergence_counterexample`), `s = 1/2 < 1`, yet `q_i(1) = -67/160 < 0` and
   `\widehat{C}(t) \to -\infty` as `t \to \infty`.
2. **Broadcast probability factor `r` in Corollary **
   (`arXiv:2101.00526v1`, `SpreadIsolCRL.tex` line 390): For homogeneous parameters `\delta_i =
   \delta`, `r_i = r`, `\gamma_i = \gamma` and symmetric binary link matrix `B`, the printed
   fast-extinction condition `\frac{\gamma}{\delta(\gamma+\delta)}\lambda_{1,B} < 1` omits the
   broadcast-probability factor `r` in the numerator. Because the survival matrix of Definition
    specializes to `S = (1 - \delta) I + \frac{r\gamma}{\gamma+\delta} B`
   (`survivalMatrix_homogeneousChakrabartiSIS`), its spectral radius on any nonempty finite simple
   graph is `(1 - \delta) + \frac{r\gamma}{\gamma+\delta} \lambda_{1,B}`
   (`survivabilityScore_homogeneousChakrabartiSIS`), so `s < 1` is equivalent to
   `\frac{r\gamma}{\delta(\gamma+\delta)}\lambda_{1,B} < 1`
   (`survivabilityScore_homogeneous_lt_one_iff`). This coincides with the printed formula when
   `r = 1` (`survivabilityScore_homogeneous_one_lt_one_iff`), whereas on `K_3` with `r = 1/10`,
   `\delta = 1/2`, and `\gamma = 1/2` (`k3_homogeneous_omitted_r_counterexample`), all model and
   Markov-step assumptions hold and `s = 3/5 < 1` yields global exponential extinction even though
   `\frac{\gamma}{\delta(\gamma+\delta)}\lambda_{1,B} = 2 \not< 1`.
-/

@[expose] public section

open scoped Matrix NNReal ENNReal Topology
open Filter

namespace Papers.arxiv_2101_00526

/-! ### 1. Chakrabarti Discrete SIS Parameters and Node Probability State Space -/

/-- Network and transition parameters for the Chakrabarti discrete-time 3-state SIS epidemic model
on a finite vertex set `V`. Here `r i` is the broadcast probability of node `i`, `β i j` is the
directed link-up probability from `i` to `j` (with no self-loops `β i i = 0`), `δ i > 0` is the
node failure probability, and `γ i` is the dead-to-susceptible recovery probability. The
small-timestep Markov stay condition `δ i ≤ ∏ j, (1 - r j * β j i)` is formulated separately as
`ChakrabartiSIS.IsMarkovStep`. -/
structure ChakrabartiSIS (V : Type*) [Fintype V] where
  /-- Node broadcast attempt probability `r_i ∈ [0, 1]`. -/
  r : V → ℝ
  /-- Directed link-up propagation probability `β_{ij} ∈ [0, 1]` from `i` to `j`. -/
  β : V → V → ℝ
  /-- Node failure probability `δ_i ∈ (0, 1]`. -/
  δ : V → ℝ
  /-- Dead-to-susceptible recovery probability `γ_i ∈ [0, 1]`. -/
  γ : V → ℝ
  /-- Broadcast probabilities are nonnegative. -/
  r_nonneg : ∀ i, 0 ≤ r i
  /-- Broadcast probabilities are at most `1`. -/
  r_le_one : ∀ i, r i ≤ 1
  /-- Link-up probabilities are nonnegative. -/
  β_nonneg : ∀ i j, 0 ≤ β i j
  /-- Link-up probabilities are at most `1`. -/
  β_le_one : ∀ i j, β i j ≤ 1
  /-- Self-links carry zero infection probability. -/
  β_diag : ∀ i, β i i = 0
  /-- Every node has strictly positive failure probability. -/
  δ_pos : ∀ i, 0 < δ i
  /-- Node failure probabilities are at most `1`. -/
  δ_le_one : ∀ i, δ i ≤ 1
  /-- Recovery probabilities are nonnegative. -/
  γ_nonneg : ∀ i, 0 ≤ γ i
  /-- Recovery probabilities are at most `1`. -/
  γ_le_one : ∀ i, γ i ≤ 1

/-- Small-timestep Markov transition condition `∀ i, δ_i ≤ ∏_j (1 - r_j β_{ji})`, ensuring that the
susceptible stay coefficient `ζ_i(p) - δ_i` is nonnegative on the entire node probability simplex.
-/
def ChakrabartiSIS.IsMarkovStep {V : Type*} [Fintype V] (M : ChakrabartiSIS V) : Prop :=
  ∀ i : V, M.δ i ≤ ∏ j : V, (1 - M.r j * M.β j i)

/-- Definitional unfolding of `ChakrabartiSIS.IsMarkovStep`. -/
theorem ChakrabartiSIS.isMarkovStep_def {V : Type*} [Fintype V] (M : ChakrabartiSIS V) :
    M.IsMarkovStep = ∀ i : V, M.δ i ≤ ∏ j : V, (1 - M.r j * M.β j i) := rfl

/-- Pointwise characterization of `ChakrabartiSIS.IsMarkovStep`. -/
@[simp, grind =]
theorem ChakrabartiSIS.isMarkovStep_iff {V : Type*} [Fintype V] {M : ChakrabartiSIS V} :
    M.IsMarkovStep ↔ ∀ i : V, M.δ i ≤ ∏ j : V, (1 - M.r j * M.β j i) := Iff.rfl

/-- For every node `i`, the denominator `γ_i + δ_i` is strictly positive. -/
theorem ChakrabartiSIS.gamma_add_delta_pos {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) (i : V) : 0 < M.γ i + M.δ i :=
  add_pos_of_nonneg_of_pos (M.γ_nonneg i) (M.δ_pos i)

/-- For every node `i`, the asymptotic operational probability `γ_i / (γ_i + δ_i)` is nonnegative.
-/
theorem ChakrabartiSIS.div_gamma_add_delta_nonneg {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) (i : V) : 0 ≤ M.γ i / (M.γ i + M.δ i) :=
  div_nonneg (M.γ_nonneg i) (M.gamma_add_delta_pos i).le

/-- For every node `i`, the asymptotic operational probability `γ_i / (γ_i + δ_i)` is `< 1`. -/
theorem ChakrabartiSIS.div_gamma_add_delta_lt_one {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) (i : V) : M.γ i / (M.γ i + M.δ i) < 1 :=
  (div_lt_one (M.gamma_add_delta_pos i)).mpr (lt_add_of_pos_right (M.γ i) (M.δ_pos i))

/-- Instantaneous node-state probability distribution across `V`, recording at each node `i` the
carrier (`Has Info`) probability `p i` and the susceptible (`No Info`) probability `q i`. -/
@[ext]
structure SISNodeState (V : Type*) where
  /-- Probability `p_i` that node `i` is in the carrier (`Has Info` / infected) state. -/
  p : V → ℝ
  /-- Probability `q_i` that node `i` is in the susceptible (`No Info`) state. -/
  q : V → ℝ

/-- Complementary probability `1 - p_i - q_i` that node `i` is in the failed (`Dead`) state. -/
def SISNodeState.deadProb {V : Type*} (x : SISNodeState V) (i : V) : ℝ := 1 - x.p i - x.q i

/-- Function-level unfolding of `SISNodeState.deadProb`. -/
theorem SISNodeState.deadProb_def {V : Type*} (x : SISNodeState V) :
    x.deadProb = fun i ↦ 1 - x.p i - x.q i := rfl

/-- Pointwise evaluation of `SISNodeState.deadProb`. -/
@[simp, grind =]
theorem SISNodeState.deadProb_apply {V : Type*} (x : SISNodeState V) (i : V) :
    x.deadProb i = 1 - x.p i - x.q i := rfl

/-- Predicate asserting that `(p_i, q_i, 1 - p_i - q_i)` lies in the 3-state probability simplex at
every node `i : V`. -/
def SISNodeState.IsProb {V : Type*} (x : SISNodeState V) : Prop :=
  ∀ i, 0 ≤ x.p i ∧ 0 ≤ x.q i ∧ x.p i + x.q i ≤ 1

/-- Definitional unfolding of `SISNodeState.IsProb`. -/
theorem SISNodeState.isProb_def {V : Type*} (x : SISNodeState V) :
    x.IsProb = ∀ i, 0 ≤ x.p i ∧ 0 ≤ x.q i ∧ x.p i + x.q i ≤ 1 := rfl

/-- Simplex characterization of `SISNodeState.IsProb`. -/
@[simp, grind =]
theorem SISNodeState.isProb_iff {V : Type*} {x : SISNodeState V} :
    x.IsProb ↔ ∀ i, 0 ≤ x.p i ∧ 0 ≤ x.q i ∧ x.p i + x.q i ≤ 1 := Iff.rfl

theorem SISNodeState.IsProb.p_nonneg {V : Type*} {x : SISNodeState V}
    (hx : x.IsProb) (i : V) : 0 ≤ x.p i := (hx i).1

theorem SISNodeState.IsProb.q_nonneg {V : Type*} {x : SISNodeState V}
    (hx : x.IsProb) (i : V) : 0 ≤ x.q i := (hx i).2.1

theorem SISNodeState.IsProb.add_le_one {V : Type*} {x : SISNodeState V}
    (hx : x.IsProb) (i : V) : x.p i + x.q i ≤ 1 := (hx i).2.2

theorem SISNodeState.IsProb.p_le_one {V : Type*} {x : SISNodeState V}
    (hx : x.IsProb) (i : V) : x.p i ≤ 1 :=
  le_trans (le_add_of_nonneg_right (hx.q_nonneg i)) (hx.add_le_one i)

theorem SISNodeState.IsProb.q_le_one {V : Type*} {x : SISNodeState V}
    (hx : x.IsProb) (i : V) : x.q i ≤ 1 :=
  le_trans (le_add_of_nonneg_left (hx.p_nonneg i)) (hx.add_le_one i)

theorem SISNodeState.IsProb.deadProb_nonneg {V : Type*} {x : SISNodeState V}
    (hx : x.IsProb) (i : V) : 0 ≤ x.deadProb i := by
  have h := hx.add_le_one i; simp only [deadProb_apply]; linarith

/-- Initial state in which every node is an active carrier (`p_i = 1`, `q_i = 0`). -/
def SISNodeState.fullCarrierState (V : Type*) : SISNodeState V := ⟨fun _ ↦ 1, fun _ ↦ 0⟩

@[simp, grind =]
theorem SISNodeState.fullCarrierState_p {V : Type*} (i : V) :
    (SISNodeState.fullCarrierState V).p i = 1 := rfl

@[simp, grind =]
theorem SISNodeState.fullCarrierState_q {V : Type*} (i : V) :
    (SISNodeState.fullCarrierState V).q i = 0 := rfl

/-- The all-carrier state lies in the node probability simplex. -/
theorem SISNodeState.fullCarrierState_isProb (V : Type*) :
    (SISNodeState.fullCarrierState V).IsProb := fun _ ↦ ⟨zero_le_one, le_rfl, by norm_num⟩

/-! ### 2. Nonlinear Independence Product, Discrete Dynamics, and Exact Up-State Trajectory -/

private theorem one_sub_prod_one_sub_le_sum {α : Type*} (s : Finset α) (a : α → ℝ)
    (ha0 : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∀ j ∈ s, a j ≤ 1) :
    1 - ∏ j ∈ s, (1 - a j) ≤ ∑ j ∈ s, a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks, Finset.sum_insert hks]
    have hak0 : 0 ≤ a k := ha0 k (Finset.mem_insert_self k s)
    have hs0 : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)
    have hs1 : ∀ j ∈ s, a j ≤ 1 := fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj)
    have hP_le : ∏ j ∈ s, (1 - a j) ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj ↦ sub_nonneg.mpr (hs1 j hj))
        (fun j hj ↦ sub_le_self 1 (hs0 j hj))
    linarith [mul_le_of_le_one_right hak0 hP_le, ih hs0 hs1]

/-- Independent non-infection probability `ζ_i(p) = ∏_j (1 - r_j β_{ji} p_j)` that node `i`
receives no infectious broadcast from any neighbor in a single step. -/
def ChakrabartiSIS.zeta {V : Type*} [Fintype V] (M : ChakrabartiSIS V) (p : V → ℝ) (i : V) : ℝ :=
  ∏ j : V, (1 - M.r j * M.β j i * p j)

/-- Definitional unfolding of `ChakrabartiSIS.zeta`. -/
theorem ChakrabartiSIS.zeta_def {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    (p : V → ℝ) (i : V) : M.zeta p i = ∏ j : V, (1 - M.r j * M.β j i * p j) := rfl

@[simp, grind =]
theorem ChakrabartiSIS.zeta_zero {V : Type*} [Fintype V] (M : ChakrabartiSIS V) (i : V) :
    M.zeta 0 i = 1 := by simp [zeta_def]

private theorem r_mul_beta_nonneg {V : Type*} [Fintype V] (M : ChakrabartiSIS V) (j i : V) :
    0 ≤ M.r j * M.β j i := mul_nonneg (M.r_nonneg j) (M.β_nonneg j i)

private theorem r_mul_beta_le_one {V : Type*} [Fintype V] (M : ChakrabartiSIS V) (j i : V) :
    M.r j * M.β j i ≤ 1 :=
  (mul_le_of_le_one_right (M.r_nonneg j) (M.β_le_one j i)).trans (M.r_le_one j)

/-- Under `M.IsMarkovStep`, on any probability state `x`, `δ_i ≤ ζ_i(x.p)`, ensuring nonnegative
stay transition probabilities `ζ_i(x.p) - δ_i ≥ 0` in the susceptible state. -/
theorem ChakrabartiSIS.delta_le_zeta {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    (hM : M.IsMarkovStep) {x : SISNodeState V} (hx : x.IsProb) (i : V) :
    M.δ i ≤ M.zeta x.p i := by
  refine (hM i).trans (Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr (r_mul_beta_le_one M j i)) ?_)
  intro j _
  linarith [mul_le_of_le_one_right (r_mul_beta_nonneg M j i) (hx.p_le_one j)]

/-- On any probability state `x`, the non-infection probability `ζ_i(x.p)` is at most `1`. -/
theorem ChakrabartiSIS.zeta_le_one {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    {x : SISNodeState V} (hx : x.IsProb) (i : V) : M.zeta x.p i ≤ 1 := by
  rw [zeta_def]
  refine Finset.prod_le_one₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · linarith [(mul_le_of_le_one_right (r_mul_beta_nonneg M j i) (hx.p_le_one j)).trans
      (r_mul_beta_le_one M j i)]
  · exact sub_le_self 1 (mul_nonneg (r_mul_beta_nonneg M j i) (hx.p_nonneg j))

/-- Bernoulli / union-bound linear upper bound `1 - ζ_i(x.p) ≤ ∑_j r_j β_{ji} x.p_j` on any
probability state `x`. -/
theorem ChakrabartiSIS.one_sub_zeta_le_sum {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    {x : SISNodeState V} (hx : x.IsProb) (i : V) :
    1 - M.zeta x.p i ≤ ∑ j : V, M.r j * M.β j i * x.p j :=
  one_sub_prod_one_sub_le_sum Finset.univ (fun j ↦ M.r j * M.β j i * x.p j)
    (fun j _ ↦ mul_nonneg (r_mul_beta_nonneg M j i) (hx.p_nonneg j))
    (fun j _ ↦ (mul_le_of_le_one_right (r_mul_beta_nonneg M j i) (hx.p_le_one j)).trans
      (r_mul_beta_le_one M j i))

/-- One-step nonlinear transition map `(p(t-1), q(t-1)) ↦ (p(t), q(t))` of the Chakrabarti
discrete network SIS dynamical system. -/
def ChakrabartiSIS.step {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    (x : SISNodeState V) : SISNodeState V where
  p i := x.p i * (1 - M.δ i) + x.q i * (1 - M.zeta x.p i)
  q i := x.q i * (M.zeta x.p i - M.δ i) + (1 - x.p i - x.q i) * M.γ i

/-- Definitional unfolding of `ChakrabartiSIS.step`. -/
theorem ChakrabartiSIS.step_def {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    (x : SISNodeState V) :
    M.step x =
      { p := fun i ↦ x.p i * (1 - M.δ i) + x.q i * (1 - M.zeta x.p i)
        q := fun i ↦ x.q i * (M.zeta x.p i - M.δ i) + (1 - x.p i - x.q i) * M.γ i } := rfl

@[simp, grind =]
theorem ChakrabartiSIS.step_p {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    (x : SISNodeState V) (i : V) :
    (M.step x).p i = x.p i * (1 - M.δ i) + x.q i * (1 - M.zeta x.p i) := rfl

@[simp, grind =]
theorem ChakrabartiSIS.step_q {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    (x : SISNodeState V) (i : V) :
    (M.step x).q i = x.q i * (M.zeta x.p i - M.δ i) + (1 - x.p i - x.q i) * M.γ i := rfl

/-- Exact cancellation of the nonlinear term `ζ_i`: the total operational probability `p_i + q_i`
satisfies a decoupled affine one-step recurrence at every node `i`. -/
theorem ChakrabartiSIS.step_up_prob_eq {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    (x : SISNodeState V) (i : V) :
    (M.step x).p i + (M.step x).q i = (1 - M.δ i - M.γ i) * (x.p i + x.q i) + M.γ i := by
  simp only [step_p, step_q]; ring

/-- Exact dead-state transition identity `deadProb_i(t) = (p_i + q_i) δ_i + deadProb_i (1 - γ_i)`.
-/
theorem ChakrabartiSIS.step_deadProb_eq {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    (x : SISNodeState V) (i : V) :
    (M.step x).deadProb i = (x.p i + x.q i) * M.δ i + x.deadProb i * (1 - M.γ i) := by
  simp only [SISNodeState.deadProb_apply, step_p, step_q]; ring

/-- Under `M.IsMarkovStep`, the one-step transition map `M.step` preserves the node probability
simplex. -/
theorem ChakrabartiSIS.step_isProb {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    (hM : M.IsMarkovStep) {x : SISNodeState V} (hx : x.IsProb) : (M.step x).IsProb := fun i ↦ by
  refine ⟨add_nonneg (mul_nonneg (hx.p_nonneg i) (sub_nonneg.mpr (M.δ_le_one i)))
      (mul_nonneg (hx.q_nonneg i) (sub_nonneg.mpr (M.zeta_le_one hx i))),
    add_nonneg (mul_nonneg (hx.q_nonneg i) (sub_nonneg.mpr (M.delta_le_zeta hM hx i)))
      (mul_nonneg (hx.deadProb_nonneg i) (M.γ_nonneg i)), ?_⟩
  have hdead : 0 ≤ (M.step x).deadProb i := by
    rw [M.step_deadProb_eq x i]
    exact add_nonneg (mul_nonneg (add_nonneg (hx.p_nonneg i) (hx.q_nonneg i)) (M.δ_pos i).le)
      (mul_nonneg (hx.deadProb_nonneg i) (sub_nonneg.mpr (M.γ_le_one i)))
  simp only [SISNodeState.deadProb_apply] at hdead
  linarith

/-- Exact simplex-invariance characterization: `M.step` maps every probability state into the node
probability simplex if and only if `M.IsMarkovStep` holds. -/
theorem ChakrabartiSIS.forall_step_isProb_iff {V : Type*} [Fintype V] (M : ChakrabartiSIS V) :
    (∀ x : SISNodeState V, x.IsProb → (M.step x).IsProb) ↔ M.IsMarkovStep := by
  refine ⟨fun h i ↦ ?_, fun hM x hx ↦ M.step_isProb hM hx⟩
  classical
  let x : SISNodeState V :=
    { p := fun j ↦ if j = i then 0 else 1, q := fun j ↦ if j = i then 1 else 0 }
  have hx : x.IsProb := fun j ↦ by dsimp only [x]; split_ifs <;> norm_num
  have hqi : 0 ≤ (M.step x).q i := (h x hx).q_nonneg i
  have hzeta : M.zeta x.p i = ∏ j : V, (1 - M.r j * M.β j i) := by
    rw [zeta_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [x]
    split_ifs with hji
    · subst hji; simp [M.β_diag]
    · ring
  have hstep_q : (M.step x).q i = ∏ j : V, (1 - M.r j * M.β j i) - M.δ i := by
    simp only [step_q, x, ↓reduceIte, hzeta]; ring
  linarith

/-- Discrete-time trajectory `t ↦ (M.step)^[t] x₀` starting from initial state `x₀`. -/
def ChakrabartiSIS.orbit {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    (x₀ : SISNodeState V) (t : ℕ) : SISNodeState V := M.step^[t] x₀

/-- Definitional unfolding of `ChakrabartiSIS.orbit`. -/
theorem ChakrabartiSIS.orbit_def {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    (x₀ : SISNodeState V) (t : ℕ) : M.orbit x₀ t = M.step^[t] x₀ := rfl

@[simp, grind =]
theorem ChakrabartiSIS.orbit_zero {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    (x₀ : SISNodeState V) : M.orbit x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem ChakrabartiSIS.orbit_succ {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    (x₀ : SISNodeState V) (t : ℕ) : M.orbit x₀ (t + 1) = M.step (M.orbit x₀ t) :=
  Function.iterate_succ_apply' M.step t x₀

/-- Under `M.IsMarkovStep`, the node probability simplex is forward invariant along all discrete
times `t : ℕ`. -/
theorem ChakrabartiSIS.orbit_isProb {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    (hM : M.IsMarkovStep) {x₀ : SISNodeState V} (hx₀ : x₀.IsProb) (t : ℕ) :
    (M.orbit x₀ t).IsProb := by
  induction t with
  | zero => exact hx₀
  | succ t ih => rw [orbit_succ]; exact M.step_isProb hM ih

/-- Closed-form geometric solution for the operational probability `p_i(t) + q_i(t)` at node `i`.
-/
theorem ChakrabartiSIS.orbit_up_prob_eq {V : Type*} [Fintype V] (M : ChakrabartiSIS V)
    (x₀ : SISNodeState V) (t : ℕ) (i : V) :
    (M.orbit x₀ t).p i + (M.orbit x₀ t).q i =
      M.γ i / (M.γ i + M.δ i) +
        (1 - M.δ i - M.γ i) ^ t * (x₀.p i + x₀.q i - M.γ i / (M.γ i + M.δ i)) := by
  have hden : M.γ i + M.δ i ≠ 0 := (M.gamma_add_delta_pos i).ne'
  induction t with
  | zero => simp
  | succ t ih => rw [orbit_succ, step_up_prob_eq, ih, pow_succ']; field_simp [hden]; ring

/-- The canonical disease-free equilibrium `(0, i ↦ γ_i / (γ_i + δ_i))` of `M`. -/
noncomputable def ChakrabartiSIS.diseaseFreeState {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) : SISNodeState V := ⟨0, fun i ↦ M.γ i / (M.γ i + M.δ i)⟩

/-- Definitional unfolding of `ChakrabartiSIS.diseaseFreeState`. -/
theorem ChakrabartiSIS.diseaseFreeState_def {V : Type*} [Fintype V] (M : ChakrabartiSIS V) :
    M.diseaseFreeState = { p := 0, q := fun i ↦ M.γ i / (M.γ i + M.δ i) } := rfl

@[simp, grind =]
theorem ChakrabartiSIS.diseaseFreeState_p {V : Type*} [Fintype V] (M : ChakrabartiSIS V) :
    M.diseaseFreeState.p = 0 := rfl

@[simp, grind =]
theorem ChakrabartiSIS.diseaseFreeState_q {V : Type*} [Fintype V] (M : ChakrabartiSIS V) (i : V) :
    M.diseaseFreeState.q i = M.γ i / (M.γ i + M.δ i) := rfl

/-- The disease-free state lies in the node probability simplex. -/
theorem ChakrabartiSIS.diseaseFreeState_isProb {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) : M.diseaseFreeState.IsProb := fun i ↦
  ⟨by simp, M.div_gamma_add_delta_nonneg i, by simpa using (M.div_gamma_add_delta_lt_one i).le⟩

/-- The disease-free state is an exact fixed point of `M.step`. -/
@[simp, grind =]
theorem ChakrabartiSIS.step_diseaseFreeState {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) : M.step M.diseaseFreeState = M.diseaseFreeState := by
  ext i
  · simp
  · have hden : M.γ i + M.δ i ≠ 0 := (M.gamma_add_delta_pos i).ne'
    simp only [step_q, diseaseFreeState_p, Pi.zero_apply, diseaseFreeState_q, zeta_zero, sub_zero]
    field_simp [hden]; ring

/-- Orbits starting at the disease-free equilibrium remain stationary for all `t : ℕ`. -/
@[simp, grind =]
theorem ChakrabartiSIS.orbit_diseaseFreeState {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) (t : ℕ) : M.orbit M.diseaseFreeState t = M.diseaseFreeState := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit_succ, ih, step_diseaseFreeState]

/-! ### 3. Survival Matrix `S`, Survivability Score `s = |λ_{1,S}|`, and Expected Carriers -/

/-- The `V × V` linearized survival matrix `S` of `M`, with diagonal entries `1 - δ_i` and
off-diagonal entries `r_j β_{ji} γ_i / (γ_i + δ_i)`. -/
noncomputable def ChakrabartiSIS.survivalMatrix {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then 1 - M.δ i else M.r j * M.β j i * (M.γ i / (M.γ i + M.δ i))

/-- Definitional unfolding of `ChakrabartiSIS.survivalMatrix`. -/
theorem ChakrabartiSIS.survivalMatrix_def {V : Type*} [Fintype V] (M : ChakrabartiSIS V) :
    M.survivalMatrix = by
      classical
      exact Matrix.of fun i j ↦
        if i = j then 1 - M.δ i else M.r j * M.β j i * (M.γ i / (M.γ i + M.δ i)) := rfl

/-- Entrywise formula for `M.survivalMatrix` under a `[DecidableEq V]` instance. -/
theorem ChakrabartiSIS.survivalMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (M : ChakrabartiSIS V) (i j : V) :
    M.survivalMatrix i j =
      if i = j then 1 - M.δ i else M.r j * M.β j i * (M.γ i / (M.γ i + M.δ i)) := by
  rw [survivalMatrix_def]; simp only [Matrix.of_apply]; split_ifs <;> rfl

/-- Diagonal entry `S_{ii} = 1 - δ_i` of `M.survivalMatrix`. -/
@[simp, grind =]
theorem ChakrabartiSIS.survivalMatrix_apply_same {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) (i : V) : M.survivalMatrix i i = 1 - M.δ i := by
  rw [survivalMatrix_def]; simp

/-- Off-diagonal entry `S_{ij} = r_j β_{ji} γ_i / (γ_i + δ_i)` (`i ≠ j`) of `M.survivalMatrix`. -/
theorem ChakrabartiSIS.survivalMatrix_apply_of_ne {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) {i j : V} (hij : i ≠ j) :
    M.survivalMatrix i j = M.r j * M.β j i * (M.γ i / (M.γ i + M.δ i)) := by
  rw [survivalMatrix_def]; simp [hij]

/-- Every entry of `M.survivalMatrix` is nonnegative. -/
theorem ChakrabartiSIS.survivalMatrix_nonneg {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) (i j : V) :
    0 ≤ M.survivalMatrix i j := by
  classical
  by_cases hij : i = j
  · subst hij
    rw [survivalMatrix_apply_same]
    exact sub_nonneg.mpr (M.δ_le_one i)
  · rw [survivalMatrix_apply_of_ne M hij]
    exact mul_nonneg (r_mul_beta_nonneg M j i) (M.div_gamma_add_delta_nonneg i)

/-- The spectral survivability score `s = |λ_{1,S}|` of `M`, defined as the Perron root (spectral
radius) of `M.survivalMatrix`. -/
noncomputable def ChakrabartiSIS.survivabilityScore {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) : ℝ :=
  Matrix.perronRoot M.survivalMatrix

/-- Definitional unfolding of `ChakrabartiSIS.survivabilityScore`. -/
theorem ChakrabartiSIS.survivabilityScore_def {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) :
    M.survivabilityScore = Matrix.perronRoot M.survivalMatrix := rfl

/-- Nonnegativity of `M.survivabilityScore`. -/
theorem ChakrabartiSIS.survivabilityScore_nonneg {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) : 0 ≤ M.survivabilityScore :=
  Matrix.perronRoot_nonneg M.survivalMatrix

/-- `M.survivabilityScore` coincides with `M.survivalMatrix.realSpectralRadius`. -/
theorem ChakrabartiSIS.survivabilityScore_eq_realSpectralRadius {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) :
    M.survivabilityScore = M.survivalMatrix.realSpectralRadius := rfl

/-- Every complex eigenvalue of `M.survivalMatrix` has modulus at most `M.survivabilityScore`. -/
theorem ChakrabartiSIS.norm_le_survivabilityScore_of_mem_spectrum
    {V : Type*} [Fintype V] [DecidableEq V] (M : ChakrabartiSIS V) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (M.survivalMatrix.map Complex.ofReal)) :
    ‖μ‖ ≤ M.survivabilityScore := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [spectrum.of_subsingleton] at hμ
    exact False.elim hμ
  · have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (M.survivalMatrix.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ _) ↦ (‖z‖₊ : ℝ≥0∞)) μ hμ
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot M.survivalMatrix,
      ENNReal.coe_nnreal_eq, coe_nnNorm] at hle
    exact (ENNReal.ofReal_le_ofReal_iff M.survivabilityScore_nonneg).mp hle

/-- Every real eigenvalue of `M.survivalMatrix` with a nonzero real eigenvector has absolute value
at most `M.survivabilityScore`. -/
theorem ChakrabartiSIS.abs_le_survivabilityScore_of_mulVec_eq_smul {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) {μ : ℝ} {v : V → ℝ} (hv : v ≠ 0)
    (heig : M.survivalMatrix *ᵥ v = μ • v) :
    |μ| ≤ M.survivabilityScore :=
  Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hv heig

/-- On a nonempty vertex set, `M.survivabilityScore` is itself a real eigenvalue of
`M.survivalMatrix` with a nonzero entrywise nonnegative eigenvector, and hence belongs to the
complex spectrum of `M.survivalMatrix` achieving the maximum eigenvalue modulus. -/
theorem ChakrabartiSIS.exists_nonneg_eigenvector_survivabilityScore
    {V : Type*} [Fintype V] [Nonempty V] (M : ChakrabartiSIS V) :
    ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧
      M.survivalMatrix *ᵥ v = M.survivabilityScore • v := by
  obtain ⟨r, hr0, hρ, v, hv_nn, hv_ne, hSv⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg M.survivalMatrix_nonneg
  have hr_eq : M.survivabilityScore = r := by
    rw [survivabilityScore_def, Matrix.perronRoot_def, hρ, ENNReal.toReal_ofReal hr0]
  exact ⟨v, hv_nn, hv_ne, hr_eq ▸ hSv⟩

/-- On a nonempty vertex set, `M.survivabilityScore` belongs to the complex spectrum of
`M.survivalMatrix`. -/
theorem ChakrabartiSIS.ofReal_survivabilityScore_mem_spectrum
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (M : ChakrabartiSIS V) :
    (M.survivabilityScore : ℂ) ∈ spectrum ℂ (M.survivalMatrix.map Complex.ofReal) := by
  obtain ⟨v, -, hv_ne, hSv⟩ := M.exists_nonneg_eigenvector_survivabilityScore
  let z : V → ℂ := fun i ↦ (v i : ℂ)
  have hz : z ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
    exact Function.ne_iff.mpr ⟨i, by simpa [z] using hi⟩
  have hSz : M.survivalMatrix.map Complex.ofReal *ᵥ z = (M.survivabilityScore : ℂ) • z := by
    ext i
    simpa [z, Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hSv i)
  exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hSz⟩

/-- Expected number of active carriers `\widehat{C}(t) = ∑_i p_i(t)` at discrete step `t`. -/
def ChakrabartiSIS.expectedCarriers {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) (x₀ : SISNodeState V) (t : ℕ) : ℝ :=
  ∑ i : V, (M.orbit x₀ t).p i

/-- Definitional unfolding of `ChakrabartiSIS.expectedCarriers`. -/
theorem ChakrabartiSIS.expectedCarriers_def {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) (x₀ : SISNodeState V) (t : ℕ) :
    M.expectedCarriers x₀ t = ∑ i : V, (M.orbit x₀ t).p i := rfl

@[simp, grind =]
theorem ChakrabartiSIS.expectedCarriers_zero {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) (x₀ : SISNodeState V) :
    M.expectedCarriers x₀ 0 = ∑ i : V, x₀.p i := rfl

/-- At `t = 0`, the full-carrier state has `Fintype.card V` expected carriers. -/
@[grind =]
theorem ChakrabartiSIS.expectedCarriers_fullCarrierState_zero {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) :
    M.expectedCarriers (SISNodeState.fullCarrierState V) 0 = Fintype.card V := by
  simp [expectedCarriers_def]

/-- Expected carriers are nonnegative at step `t` whenever `(M.orbit x₀ t).IsProb` holds. -/
theorem ChakrabartiSIS.expectedCarriers_nonneg_of_isProb {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) {x₀ : SISNodeState V} {t : ℕ}
    (ht : (M.orbit x₀ t).IsProb) :
    0 ≤ M.expectedCarriers x₀ t :=
  Finset.sum_nonneg fun i _ ↦ ht.p_nonneg i

/-- Expected carriers are bounded by `Fintype.card V` at step `t` whenever `(M.orbit x₀ t).IsProb`
holds. -/
theorem ChakrabartiSIS.expectedCarriers_le_card_of_isProb {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) {x₀ : SISNodeState V} {t : ℕ}
    (ht : (M.orbit x₀ t).IsProb) :
    M.expectedCarriers x₀ t ≤ Fintype.card V := by
  calc ∑ i : V, (M.orbit x₀ t).p i
      ≤ ∑ _i : V, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ ht.p_le_one i
    _ = Fintype.card V := by simp

/-- Under `M.IsMarkovStep`, expected carriers are nonnegative at every step `t` for any initial
probability state `x₀`. -/
theorem ChakrabartiSIS.expectedCarriers_nonneg {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) (hM : M.IsMarkovStep) {x₀ : SISNodeState V}
    (hx₀ : x₀.IsProb) (t : ℕ) :
    0 ≤ M.expectedCarriers x₀ t :=
  M.expectedCarriers_nonneg_of_isProb (M.orbit_isProb hM hx₀ t)

/-- Under `M.IsMarkovStep`, expected carriers never exceed `Fintype.card V` on probability orbits.
-/
theorem ChakrabartiSIS.expectedCarriers_le_card {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) (hM : M.IsMarkovStep) {x₀ : SISNodeState V}
    (hx₀ : x₀.IsProb) (t : ℕ) :
    M.expectedCarriers x₀ t ≤ Fintype.card V :=
  M.expectedCarriers_le_card_of_isProb (M.orbit_isProb hM hx₀ t)

/-! ### 4. Global Exponential Fast Extinction for Subcritical Survivability Score -/

private def offDiagPerturb {V : Type*} [Fintype V] (M : ChakrabartiSIS V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ M.r j * M.β j i

private theorem offDiagPerturb_nonneg {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) (i j : V) : 0 ≤ offDiagPerturb M i j :=
  r_mul_beta_nonneg M j i

private theorem offDiagPerturb_diag {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) (i : V) : offDiagPerturb M i i = 0 := by
  simp [offDiagPerturb, M.β_diag i]

private theorem eventually_orbit_p_le_perturbed_mulVec {V : Type*} [Fintype V]
    (M : ChakrabartiSIS V) {x₀ : SISNodeState V}
    (horbit : ∀ t : ℕ, (M.orbit x₀ t).IsProb)
    (hnode_cond : ∀ i : V, M.δ i + M.γ i < 2 ∨ (M.δ i = 1 ∧ M.IsMarkovStep))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ i : V,
      (M.orbit x₀ (t + 1)).p i ≤
        ((M.survivalMatrix + ε • offDiagPerturb M) *ᵥ (M.orbit x₀ t).p) i := by
  classical
  have hnode : ∀ i : V, ∃ Ti : ℕ, M.δ i + M.γ i < 2 → ∀ t ≥ Ti,
      (M.orbit x₀ t).q i ≤ M.γ i / (M.γ i + M.δ i) + ε := fun i ↦ by
    by_cases hδγi : M.δ i + M.γ i < 2
    · have habs : |1 - M.δ i - M.γ i| < 1 := by
        rw [abs_lt]
        exact ⟨by linarith, by linarith [M.δ_pos i, M.γ_nonneg i]⟩
      set c₀ : ℝ := x₀.p i + x₀.q i - M.γ i / (M.γ i + M.δ i)
      have hlim : Tendsto (fun t : ℕ ↦ (1 - M.δ i - M.γ i) ^ t * c₀) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const c₀
      obtain ⟨Ti, hTi⟩ := (hlim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
      refine ⟨Ti, fun _ t ht ↦ ?_⟩
      have hup := M.orbit_up_prob_eq x₀ t i
      have hp0 : 0 ≤ (M.orbit x₀ t).p i := (horbit t).p_nonneg i
      have hlt : (1 - M.δ i - M.γ i) ^ t * c₀ < ε := hTi t ht
      linarith
    · exact ⟨0, fun h ↦ absurd h hδγi⟩
  choose T_fn hT_fn using hnode
  refine ⟨Finset.univ.sup T_fn, fun t ht i ↦ ?_⟩
  set x := M.orbit x₀ t
  have hx : x.IsProb := horbit t
  rw [M.orbit_succ]
  rcases hnode_cond i with hδγi | ⟨hδ1, hM⟩
  · have hq_le : x.q i ≤ M.γ i / (M.γ i + M.δ i) + ε :=
      hT_fn i hδγi t ((Finset.le_sup (Finset.mem_univ i)).trans ht)
    have hzeta_nn : 0 ≤ 1 - M.zeta x.p i := sub_nonneg.mpr (M.zeta_le_one hx i)
    have hsum_le : 1 - M.zeta x.p i ≤ ∑ j : V, M.r j * M.β j i * x.p j :=
      M.one_sub_zeta_le_sum hx i
    have hcoef_nn : 0 ≤ M.γ i / (M.γ i + M.δ i) + ε :=
      add_nonneg (M.div_gamma_add_delta_nonneg i) hε.le
    have hstep_le : (M.step x).p i ≤
        x.p i * (1 - M.δ i) +
          (M.γ i / (M.γ i + M.δ i) + ε) * ∑ j : V, M.r j * M.β j i * x.p j := by
      rw [M.step_p]
      have h1 : x.q i * (1 - M.zeta x.p i) ≤
          (M.γ i / (M.γ i + M.δ i) + ε) * (1 - M.zeta x.p i) :=
        mul_le_mul_of_nonneg_right hq_le hzeta_nn
      have h2 : (M.γ i / (M.γ i + M.δ i) + ε) * (1 - M.zeta x.p i) ≤
          (M.γ i / (M.γ i + M.δ i) + ε) * ∑ j : V, M.r j * M.β j i * x.p j :=
        mul_le_mul_of_nonneg_left hsum_le hcoef_nn
      linarith
    refine hstep_le.trans_eq ?_
    change x.p i * (1 - M.δ i) +
        (M.γ i / (M.γ i + M.δ i) + ε) * ∑ j : V, M.r j * M.β j i * x.p j =
      ∑ j : V, (M.survivalMatrix i j + ε * offDiagPerturb M i j) * x.p j
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [M.β_diag i, mul_zero, zero_mul, mul_zero, zero_add,
      M.survivalMatrix_apply_same i, offDiagPerturb_diag M i, mul_zero, add_zero, mul_comm (x.p i)]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [M.survivalMatrix_apply_of_ne hij]
    simp only [offDiagPerturb, Matrix.of_apply]
    ring
  · have hzeta1 : M.zeta x.p i = 1 :=
      le_antisymm (M.zeta_le_one hx i) (hδ1 ▸ M.delta_le_zeta hM hx i)
    have hp0 : (M.step x).p i = 0 := by simp [hδ1, hzeta1]
    rw [hp0]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (add_nonneg (M.survivalMatrix_nonneg i j)
        (mul_nonneg hε.le (offDiagPerturb_nonneg M i j)))
      (hx.p_nonneg j)

private theorem continuous_pow_add_smul_apply {V : Type*} [Fintype V] [DecidableEq V]
    (A E : Matrix V V ℝ) (k : ℕ) (i j : V) :
    Continuous fun x : ℝ ↦ ((A + x • E) ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    simpa only [pow_zero] using continuous_const
  | succ k ih =>
    have hexp : (fun x : ℝ ↦ ((A + x • E) ^ (k + 1)) i j) =
        fun x : ℝ ↦ ∑ l : V, ((A + x • E) ^ k) i l * (A l j + x * E l j) := by
      ext x
      simp [pow_succ, Matrix.mul_apply]
    rw [hexp]
    exact continuous_finsetSum _ fun l _ ↦
      (ih i l).mul (continuous_const.add (continuous_id.mul continuous_const))

private theorem exists_eps_perronRoot_perturbed_lt {V : Type*} [Fintype V] [Nonempty V]
    {A E : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hE : ∀ i j, 0 ≤ E i j)
    {θ : ℝ} (hθ : Matrix.perronRoot A < θ) :
    ∃ ε : ℝ, 0 < ε ∧ Matrix.perronRoot (A + ε • E) < θ := by
  classical
  have hθ_pos : 0 < θ := lt_of_le_of_lt (Matrix.perronRoot_nonneg A) hθ
  obtain ⟨C₁, hC₁, ρ₁, ⟨hρ₁_pos, hρ₁_lt⟩, hpow⟩ :=
    Matrix.exists_norm_pow_le_of_perronRoot_lt hθ
  have hdiv_nn : 0 ≤ ρ₁ / θ := div_nonneg hρ₁_pos.le hθ_pos.le
  have hdiv_lt : ρ₁ / θ < 1 := (div_lt_one hθ_pos).mpr hρ₁_lt
  have hlim : Tendsto (fun m : ℕ ↦ (Fintype.card V : ℝ) * C₁ * (ρ₁ / θ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hdiv_nn hdiv_lt).const_mul
      ((Fintype.card V : ℝ) * C₁)
  obtain ⟨M₀, hM₀⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  set m : ℕ := M₀ + 1
  have hm_pos : 0 < m := Nat.succ_pos M₀
  have hcard_lt : (Fintype.card V : ℝ) * C₁ * ρ₁ ^ m < θ ^ m := by
    have hlt1 : (Fintype.card V : ℝ) * C₁ * (ρ₁ / θ) ^ m < 1 := hM₀ m (Nat.le_succ M₀)
    rw [div_pow, ← mul_div_assoc] at hlt1
    exact (div_lt_one (pow_pos hθ_pos m)).mp hlt1
  have hrow0 : ∀ i : V, ∑ j : V, (A ^ m) i j < θ ^ m := fun i ↦ by
    calc ∑ j : V, (A ^ m) i j
        ≤ ∑ j : V, |(A ^ m) i j| := Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ ≤ ∑ _j : V, C₁ * ρ₁ ^ m := Finset.sum_le_sum fun j _ ↦ hpow m i j
      _ = (Fintype.card V : ℝ) * C₁ * ρ₁ ^ m := by simp [mul_assoc]
      _ < θ ^ m := hcard_lt
  have hev : ∀ᶠ x : ℝ in 𝓝 0, ∀ i : V, ∑ j : V, ((A + x • E) ^ m) i j < θ ^ m := by
    rw [eventually_all]
    intro i
    have hcont : Continuous fun x : ℝ ↦ ∑ j : V, ((A + x • E) ^ m) i j :=
      continuous_finsetSum _ fun j _ ↦ continuous_pow_add_smul_apply A E m i j
    have h0 : (∑ j : V, ((A + (0 : ℝ) • E) ^ m) i j) < θ ^ m := by simpa using hrow0 i
    exact hcont.tendsto 0 (gt_mem_nhds h0)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hev
  set ε : ℝ := r₀ / 2
  have hε_pos : 0 < ε := half_pos hr₀_pos
  have hdist : dist ε 0 < r₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact half_lt_self hr₀_pos
  have hnn_ε : ∀ i j : V, 0 ≤ (A + ε • E) i j := fun i j ↦ by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (hA i j) (mul_nonneg hε_pos.le (hE i j))
  have hpow_lt : Matrix.perronRoot (A + ε • E) ^ m < θ ^ m :=
    Matrix.perronRoot_lt_of_pow_rowSum_lt hnn_ε hm_pos (hr₀ hdist)
  exact ⟨ε, hε_pos,
    (pow_lt_pow_iff_left₀ (Matrix.perronRoot_nonneg _) hθ_pos.le hm_pos.ne').mp hpow_lt⟩

private theorem fast_extinction_core
    {V : Type*} [Fintype V] [Nonempty V] (M : ChakrabartiSIS V)
    (hs : M.survivabilityScore < 1) {x₀ : SISNodeState V}
    (horbit : ∀ t : ℕ, (M.orbit x₀ t).IsProb)
    (hnode_cond : ∀ i : V, M.δ i + M.γ i < 2 ∨ (M.δ i = 1 ∧ M.IsMarkovStep)) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ,
      0 ≤ M.expectedCarriers x₀ t ∧ M.expectedCarriers x₀ t ≤ C * ρ ^ t := by
  classical
  obtain ⟨ε, hε, hperron_lt⟩ := exists_eps_perronRoot_perturbed_lt
    M.survivalMatrix_nonneg (offDiagPerturb_nonneg M) hs
  set Sε : Matrix V V ℝ := M.survivalMatrix + ε • offDiagPerturb M
  have hSε_nn : ∀ i j : V, 0 ≤ Sε i j := fun i j ↦ by
    simp only [Sε, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (M.survivalMatrix_nonneg i j)
      (mul_nonneg hε.le (offDiagPerturb_nonneg M i j))
  obtain ⟨T, hT⟩ := eventually_orbit_p_le_perturbed_mulVec M horbit hnode_cond hε
  have hiter : ∀ k : ℕ, ∀ i : V,
      (M.orbit x₀ (T + k)).p i ≤ ((Sε ^ k) *ᵥ (M.orbit x₀ T).p) i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      have hstep := hT (T + k) (Nat.le_add_right T k) i
      rw [← Nat.add_assoc]
      refine hstep.trans ?_
      have hmul : (Sε *ᵥ (M.orbit x₀ (T + k)).p) i ≤
          (Sε *ᵥ ((Sε ^ k) *ᵥ (M.orbit x₀ T).p)) i :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (hSε_nn i j)
      simpa only [Matrix.mulVec_mulVec, pow_succ'] using hmul
  obtain ⟨C₂, hC₂_pos, ρ, ⟨hρ_pos, hρ_lt⟩, hSε_pow⟩ :=
    Matrix.exists_norm_pow_le_of_perronRoot_lt hperron_lt
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hρT_pos : 0 < ρ ^ T := pow_pos hρ_pos T
  set C_tail : ℝ := ((Fintype.card V : ℝ) ^ 2 * C₂) / ρ ^ T
  set C_init : ℝ := (Fintype.card V : ℝ) / ρ ^ T
  set C : ℝ := max C_tail C_init
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos hcard_pos hρT_pos) (le_max_right _ _)
  refine ⟨C, hC_pos, ρ, ⟨hρ_pos, hρ_lt⟩,
    fun t ↦ ⟨M.expectedCarriers_nonneg_of_isProb (horbit t), ?_⟩⟩
  by_cases ht : t ≤ T
  · have hpow_le : ρ ^ T ≤ ρ ^ t := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le ht
    calc M.expectedCarriers x₀ t
        ≤ Fintype.card V := M.expectedCarriers_le_card_of_isProb (horbit t)
      _ = C_init * ρ ^ T := by simp [C_init, div_mul_cancel₀ _ hρT_pos.ne']
      _ ≤ C_init * ρ ^ t := mul_le_mul_of_nonneg_left hpow_le (div_pos hcard_pos hρT_pos).le
      _ ≤ C * ρ ^ t := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ_pos.le t)
  · push Not at ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht.le
    have hpT_le : ∀ j : V, (M.orbit x₀ T).p j ≤ 1 := (horbit T).p_le_one
    have hpT_nn : ∀ j : V, 0 ≤ (M.orbit x₀ T).p j := (horbit T).p_nonneg
    have hnode_k : ∀ i : V, (M.orbit x₀ (T + k)).p i ≤ (Fintype.card V : ℝ) * C₂ * ρ ^ k :=
      fun i ↦ by
        calc (M.orbit x₀ (T + k)).p i
            ≤ ∑ j : V, (Sε ^ k) i j * (M.orbit x₀ T).p j := hiter k i
          _ ≤ ∑ j : V, |(Sε ^ k) i j| * 1 := Finset.sum_le_sum fun j _ ↦
              mul_le_mul (le_abs_self _) (hpT_le j) (hpT_nn j) (abs_nonneg _)
          _ ≤ ∑ _j : V, C₂ * ρ ^ k := Finset.sum_le_sum fun j _ ↦ by
              simpa only [mul_one] using hSε_pow k i j
          _ = (Fintype.card V : ℝ) * C₂ * ρ ^ k := by simp [mul_assoc]
    calc M.expectedCarriers x₀ (T + k)
        ≤ ∑ _i : V, (Fintype.card V : ℝ) * C₂ * ρ ^ k :=
          Finset.sum_le_sum fun i _ ↦ hnode_k i
      _ = ((Fintype.card V : ℝ) ^ 2 * C₂) * ρ ^ k := by simp [sq, mul_assoc]
      _ = C_tail * ρ ^ (T + k) := by
          simp only [C_tail, pow_add]
          field_simp [hρT_pos.ne']
      _ ≤ C * ρ ^ (T + k) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ_pos.le (T + k))

/-- **Trajectory-level exponential fast extinction**: if `∀ i, M.δ i + M.γ i < 2` and
`M.survivabilityScore < 1`, then along every trajectory `t ↦ M.orbit x₀ t` remaining in the node
probability simplex, `M.expectedCarriers x₀ t` decays exponentially to `0`. -/
theorem ChakrabartiSIS.fast_extinction_of_orbit_isProb
    {V : Type*} [Fintype V] [Nonempty V] (M : ChakrabartiSIS V)
    (hδγ : ∀ i, M.δ i + M.γ i < 2) (hs : M.survivabilityScore < 1)
    {x₀ : SISNodeState V} (horbit : ∀ t : ℕ, (M.orbit x₀ t).IsProb) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ,
      0 ≤ M.expectedCarriers x₀ t ∧ M.expectedCarriers x₀ t ≤ C * ρ ^ t :=
  fast_extinction_core M hs horbit fun i ↦ Or.inl (hδγ i)

/-- Under `∀ i, M.δ i + M.γ i < 2` and `M.survivabilityScore < 1`, the expected number of carriers
converges to `0` as `t → ∞` along every probability-simplex trajectory `M.orbit x₀`. -/
theorem ChakrabartiSIS.tendsto_expectedCarriers_atTop_zero_of_orbit_isProb
    {V : Type*} [Fintype V] [Nonempty V] (M : ChakrabartiSIS V)
    (hδγ : ∀ i, M.δ i + M.γ i < 2) (hs : M.survivabilityScore < 1)
    {x₀ : SISNodeState V} (horbit : ∀ t : ℕ, (M.orbit x₀ t).IsProb) :
    Tendsto (M.expectedCarriers x₀) atTop (𝓝 0) := by
  obtain ⟨C, _, ρ, ⟨hρ0, hρ1⟩, hbound⟩ :=
    M.fast_extinction_of_orbit_isProb hδγ hs horbit
  have hupper : Tendsto (fun t : ℕ ↦ C * ρ ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun t ↦ (hbound t).1) (fun t ↦ (hbound t).2)

/-- **Global Markov exponential fast extinction**: under `M.IsMarkovStep`, if the spectral
survivability score satisfies `M.survivabilityScore < 1`, then for every initial probability state
`x₀`, the expected number of carriers `M.expectedCarriers x₀ t` decays exponentially to `0`. -/
theorem ChakrabartiSIS.fast_extinction_of_survivabilityScore_lt_one
    {V : Type*} [Fintype V] [Nonempty V] (M : ChakrabartiSIS V)
    (hM : M.IsMarkovStep) (hs : M.survivabilityScore < 1)
    {x₀ : SISNodeState V} (hx₀ : x₀.IsProb) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ,
      0 ≤ M.expectedCarriers x₀ t ∧ M.expectedCarriers x₀ t ≤ C * ρ ^ t := by
  refine fast_extinction_core M hs (M.orbit_isProb hM hx₀) fun i ↦ ?_
  by_cases hδ1 : M.δ i = 1
  · exact Or.inr ⟨hδ1, hM⟩
  · have hlt : M.δ i < 1 := lt_of_le_of_ne (M.δ_le_one i) hδ1
    exact Or.inl (by linarith [M.γ_le_one i])

/-- Under `M.IsMarkovStep` and `M.survivabilityScore < 1`, the expected number of carriers
converges to `0` as `t → ∞` for every initial probability state `x₀`. -/
theorem ChakrabartiSIS.tendsto_expectedCarriers_atTop_zero
    {V : Type*} [Fintype V] [Nonempty V] (M : ChakrabartiSIS V)
    (hM : M.IsMarkovStep) (hs : M.survivabilityScore < 1)
    {x₀ : SISNodeState V} (hx₀ : x₀.IsProb) :
    Tendsto (M.expectedCarriers x₀) atTop (𝓝 0) := by
  obtain ⟨C, _, ρ, ⟨hρ0, hρ1⟩, hbound⟩ :=
    M.fast_extinction_of_survivabilityScore_lt_one hM hs hx₀
  have hupper : Tendsto (fun t : ℕ ↦ C * ρ ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun t ↦ (hbound t).1) (fun t ↦ (hbound t).2)

/-! ### 5. Homogeneous Simple-Graph Specialization, Repaired Threshold, and `K_3` Counterexample -/

/-- Homogeneous Chakrabarti network SIS model on a finite simple graph `G` with constant broadcast
probability `r`, node failure probability `δ`, recovery probability `γ`, and binary symmetric link
matrix `B = G.adjMatrix ℝ`. -/
noncomputable def homogeneousChakrabartiSIS {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r δ γ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : ChakrabartiSIS V where
  r _ := r
  β := by classical exact fun i j ↦ G.adjMatrix ℝ i j
  δ _ := δ
  γ _ := γ
  r_nonneg _ := hr0
  r_le_one _ := hr1
  β_nonneg := by
    classical intro i j; simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  β_le_one := by
    classical intro i j; simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  β_diag := by classical intro i; simp [SimpleGraph.adjMatrix_apply]
  δ_pos _ := hδ0
  δ_le_one _ := hδ1
  γ_nonneg _ := hγ0
  γ_le_one _ := hγ1

@[simp, grind =]
theorem homogeneousChakrabartiSIS_r {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r δ γ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (i : V) :
    (homogeneousChakrabartiSIS G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1).r i = r := rfl

@[simp, grind =]
theorem homogeneousChakrabartiSIS_δ {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r δ γ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (i : V) :
    (homogeneousChakrabartiSIS G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1).δ i = δ := rfl

@[simp, grind =]
theorem homogeneousChakrabartiSIS_γ {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r δ γ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (i : V) :
    (homogeneousChakrabartiSIS G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1).γ i = γ := rfl

theorem homogeneousChakrabartiSIS_β {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r δ γ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (i j : V) :
    (homogeneousChakrabartiSIS G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1).β i j = G.adjMatrix ℝ i j := by
  by_cases h : G.Adj i j <;> simp [homogeneousChakrabartiSIS, SimpleGraph.adjMatrix_apply, h]

/-- Degree-based characterization of `ChakrabartiSIS.IsMarkovStep` for the homogeneous model on a
finite simple graph `G`: `IsMarkovStep` holds if and only if `δ ≤ (1 - r) ^ (G.neighborSet i).ncard`
at every vertex `i : V`. -/
theorem isMarkovStep_homogeneousChakrabartiSIS_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r δ γ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (homogeneousChakrabartiSIS G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1).IsMarkovStep ↔
      ∀ i : V, δ ≤ (1 - r) ^ (G.neighborSet i).ncard := by
  classical
  set M := homogeneousChakrabartiSIS G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1
  rw [ChakrabartiSIS.isMarkovStep_iff]
  refine forall_congr' fun i ↦ ?_
  have hprod : (∏ j : V, (1 - M.r j * M.β j i)) = (1 - r) ^ (G.neighborSet i).ncard := by
    have hterm : ∀ j : V, 1 - M.r j * M.β j i =
        if j ∈ G.neighborFinset i then 1 - r else 1 := fun j ↦ by
      rw [homogeneousChakrabartiSIS_r, homogeneousChakrabartiSIS_β]
      simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborFinset, G.adj_comm j i]
      split_ifs <;> ring
    have hfilt : (Finset.univ.filter fun j : V ↦ j ∈ G.neighborFinset i) =
        G.neighborFinset i := by ext j; simp
    simp only [hterm, Finset.prod_ite, Finset.prod_const, hfilt,
      one_pow, mul_one, SimpleGraph.card_neighborFinset_eq_degree, G.ncard_neighborSet i]
  rw [homogeneousChakrabartiSIS_δ, hprod]

/-- Decomposition `S = (1 - δ) I + (r γ / (γ + δ)) A_G` of the homogeneous survival matrix. -/
theorem survivalMatrix_homogeneousChakrabartiSIS {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r δ γ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (homogeneousChakrabartiSIS G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1).survivalMatrix =
      (1 - δ) • (1 : Matrix V V ℝ) + (r * γ / (γ + δ)) • G.adjMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [SimpleGraph.adjMatrix_apply]
  · rw [ChakrabartiSIS.survivalMatrix_apply_of_ne _ hij, homogeneousChakrabartiSIS_β]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
      mul_zero, zero_add, homogeneousChakrabartiSIS_r, homogeneousChakrabartiSIS_γ,
      homogeneousChakrabartiSIS_δ, SimpleGraph.adjMatrix_apply, G.adj_comm j i]
    ring

/-- Exact spectral survivability identity for the homogeneous Chakrabarti SIS model on any nonempty
finite simple graph: `s = (1 - δ) + (r γ / (γ + δ)) λ_{1,B}`. -/
theorem survivabilityScore_homogeneousChakrabartiSIS
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r δ γ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (homogeneousChakrabartiSIS G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1).survivabilityScore =
      (1 - δ) + (r * γ / (γ + δ)) * G.adjSpectralRadius := by
  classical
  set M := homogeneousChakrabartiSIS G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1
  set c : ℝ := r * γ / (γ + δ)
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg hr0 hγ0) (add_pos_of_nonneg_of_pos hγ0 hδ0).le
  have hS : M.survivalMatrix = (1 - δ) • (1 : Matrix V V ℝ) + c • G.adjMatrix ℝ :=
    survivalMatrix_homogeneousChakrabartiSIS G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1
  refine le_antisymm ?_ ?_
  · obtain ⟨w, -, hw_ne, hSw⟩ := M.exists_nonneg_eigenvector_survivabilityScore
    have hw_pos : 0 < w ⬝ᵥ w := by
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
    have hRay_eq : w ⬝ᵥ (M.survivalMatrix *ᵥ w) = M.survivabilityScore * (w ⬝ᵥ w) := by
      rw [hSw, dotProduct_smul, smul_eq_mul]
    have hRay_le : w ⬝ᵥ (M.survivalMatrix *ᵥ w) ≤
        ((1 - δ) + c * G.adjSpectralRadius) * (w ⬝ᵥ w) := by
      rw [hS, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (G.adjSpectralRadius_dotProduct_mulVec_le w) hc_nn]
    exact le_of_mul_le_mul_right (hRay_eq ▸ hRay_le) hw_pos
  · obtain ⟨u, -, hu1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
    have hSu : M.survivalMatrix *ᵥ u = ((1 - δ) + c * G.adjSpectralRadius) • u := by
      rw [hS, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        heig, smul_smul, add_smul]
    exact (le_abs_self _).trans (M.abs_le_survivabilityScore_of_mulVec_eq_smul hu_ne hSu)

/-- Exact subcriticality equivalence for the homogeneous Chakrabarti SIS model:
`s < 1 ↔ (r γ / (δ (γ + δ))) λ_{1,B} < 1` (retaining the broadcast probability factor `r`). -/
theorem survivabilityScore_homogeneous_lt_one_iff
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r δ γ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (homogeneousChakrabartiSIS G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1).survivabilityScore < 1 ↔
      (r * γ / (δ * (γ + δ))) * G.adjSpectralRadius < 1 := by
  rw [survivabilityScore_homogeneousChakrabartiSIS]
  have hγδ_pos : 0 < γ + δ := add_pos_of_nonneg_of_pos hγ0 hδ0
  have h1 : (1 - δ) + (r * γ / (γ + δ)) * G.adjSpectralRadius < 1 ↔
      r * γ * G.adjSpectralRadius < δ * (γ + δ) := by
    rw [div_mul_eq_mul_div]
    exact ⟨fun h ↦ (div_lt_iff₀ hγδ_pos).mp (by linarith),
      fun h ↦ by linarith [(div_lt_iff₀ hγδ_pos).mpr h]⟩
  have h2 : (r * γ / (δ * (γ + δ))) * G.adjSpectralRadius < 1 ↔
      r * γ * G.adjSpectralRadius < δ * (γ + δ) := by
    rw [div_mul_eq_mul_div, div_lt_one (mul_pos hδ0 hγδ_pos)]
  exact h1.trans h2.symm

/-- Global exponential fast extinction for the homogeneous Chakrabarti SIS model under the Markov
stay bound `∀ i, δ ≤ (1 - r) ^ (G.neighborSet i).ncard` and the exact spectral threshold
`(r γ / (δ (γ + δ))) λ_{1,B} < 1`. -/
theorem homogeneous_fast_extinction_of_threshold_lt_one
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r δ γ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstay : ∀ i : V, δ ≤ (1 - r) ^ (G.neighborSet i).ncard)
    (hthr : (r * γ / (δ * (γ + δ))) * G.adjSpectralRadius < 1)
    {x₀ : SISNodeState V} (hx₀ : x₀.IsProb) :
    let M := homogeneousChakrabartiSIS G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ,
      0 ≤ M.expectedCarriers x₀ t ∧ M.expectedCarriers x₀ t ≤ C * ρ ^ t :=
  ChakrabartiSIS.fast_extinction_of_survivabilityScore_lt_one _
    ((isMarkovStep_homogeneousChakrabartiSIS_iff G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1).mpr hstay)
    ((survivabilityScore_homogeneous_lt_one_iff G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1).mpr hthr) hx₀

/-- Unit-broadcast (`r = 1`) specialization of the homogeneous spectral threshold on any nonempty
finite simple graph, matching the `r`-omitted expression `(γ / (δ (γ + δ))) λ_{1,B} < 1`. -/
theorem survivabilityScore_homogeneous_one_lt_one_iff
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ γ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (homogeneousChakrabartiSIS G 1 δ γ zero_le_one le_rfl hδ0 hδ1 hγ0 hγ1).survivabilityScore < 1 ↔
      (γ / (δ * (γ + δ))) * G.adjSpectralRadius < 1 := by
  simpa only [one_mul] using
    survivabilityScore_homogeneous_lt_one_iff G 1 δ γ zero_le_one le_rfl hδ0 hδ1 hγ0 hγ1

/-- Concrete homogeneous Chakrabarti SIS model on `K_3 = (⊤ : SimpleGraph (Fin 3))` with parameters
`r = 1 / 10`, `δ = 1 / 2`, and `γ = 1 / 2`. -/
noncomputable def k3HomogeneousCounterexample : ChakrabartiSIS (Fin 3) :=
  homogeneousChakrabartiSIS (⊤ : SimpleGraph (Fin 3)) (1 / 10) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- On `K_3` with `r = 1 / 10`, `δ = 1 / 2`, and `γ = 1 / 2`, the Markov step condition holds
(`1 / 2 ≤ (9 / 10) ^ 2 = 81 / 100`). -/
theorem isMarkovStep_k3HomogeneousCounterexample :
    k3HomogeneousCounterexample.IsMarkovStep := by
  rw [k3HomogeneousCounterexample, isMarkovStep_homogeneousChakrabartiSIS_iff]
  intro i
  rw [(⊤ : SimpleGraph (Fin 3)).ncard_neighborSet i]
  have hdeg : (⊤ : SimpleGraph (Fin 3)).degree i = 2 := by
    rw [((⊤ : SimpleGraph (Fin 3)).degree_eq_card_sub_one i).mpr
      fun _ h ↦ (SimpleGraph.top_adj i _).mpr h]
    decide
  rw [hdeg]; norm_num

/-- On `K_3` with `r = 1 / 10`, `δ = 1 / 2`, and `γ = 1 / 2`, the exact survivability score is
`3 / 5`. -/
theorem survivabilityScore_k3HomogeneousCounterexample :
    k3HomogeneousCounterexample.survivabilityScore = 3 / 5 := by
  rw [k3HomogeneousCounterexample, survivabilityScore_homogeneousChakrabartiSIS,
    SimpleGraph.adjSpectralRadius_completeGraph_fin_three]; norm_num

/-- Counterexample on the connected undirected simple graph `K_3` (`r = 1 / 10`, `δ = 1 / 2`,
`γ = 1 / 2`) demonstrating that all parameter and Markov-step hypotheses hold,
`survivabilityScore = 3 / 5 < 1`, and global exponential fast extinction holds for every initial
probability state, whereas the `r`-omitted expression `(γ / (δ (γ + δ))) λ_{1,B}` evaluates to `2`
and fails `< 1`. -/
theorem k3_homogeneous_omitted_r_counterexample :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      k3HomogeneousCounterexample.IsMarkovStep ∧
      k3HomogeneousCounterexample.survivabilityScore = 3 / 5 ∧
      k3HomogeneousCounterexample.survivabilityScore < 1 ∧
      (∀ x₀ : SISNodeState (Fin 3), x₀.IsProb →
        ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ,
          0 ≤ k3HomogeneousCounterexample.expectedCarriers x₀ t ∧
            k3HomogeneousCounterexample.expectedCarriers x₀ t ≤ C * ρ ^ t) ∧
      ((1 / 2 : ℝ) / ((1 / 2) * (1 / 2 + 1 / 2))) *
          (⊤ : SimpleGraph (Fin 3)).adjSpectralRadius = 2 ∧
      ¬ (((1 / 2 : ℝ) / ((1 / 2) * (1 / 2 + 1 / 2))) *
          (⊤ : SimpleGraph (Fin 3)).adjSpectralRadius < 1) := by
  have hM := isMarkovStep_k3HomogeneousCounterexample
  have hs := survivabilityScore_k3HomogeneousCounterexample
  have hs_lt : k3HomogeneousCounterexample.survivabilityScore < 1 := by rw [hs]; norm_num
  have homit : ((1 / 2 : ℝ) / ((1 / 2) * (1 / 2 + 1 / 2))) *
      (⊤ : SimpleGraph (Fin 3)).adjSpectralRadius = 2 := by
    rw [SimpleGraph.adjSpectralRadius_completeGraph_fin_three]; norm_num
  refine ⟨SimpleGraph.connected_top, hM, hs, hs_lt, fun x₀ hx₀ ↦
      k3HomogeneousCounterexample.fast_extinction_of_survivabilityScore_lt_one hM hs_lt hx₀,
    homit, by rw [homit]; norm_num⟩

/-! ### 6. Finite-Step Non-Markov Divergence Counterexample on `K_5` -/

/-- Concrete homogeneous Chakrabarti SIS model on `K_5 = (⊤ : SimpleGraph (Fin 5))` with strictly
positive parameters `r = 1`, `δ = 9 / 10`, and `γ = 1 / 10` in `(0, 1]`. -/
noncomputable def k5NonMarkovCounterexample : ChakrabartiSIS (Fin 5) :=
  homogeneousChakrabartiSIS (⊤ : SimpleGraph (Fin 5)) 1 (9 / 10) (1 / 10)
    zero_le_one le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Symmetric initial probability state on `Fin 5` with `p_i = 1 / 2` and `q_i = 1 / 2` at every
node. -/
noncomputable def k5HalfState : SISNodeState (Fin 5) := ⟨fun _ ↦ 1 / 2, fun _ ↦ 1 / 2⟩

/-- Definitional unfolding of `k5HalfState`. -/
theorem k5HalfState_def : k5HalfState = ⟨fun _ ↦ 1 / 2, fun _ ↦ 1 / 2⟩ := rfl

@[simp, grind =]
theorem k5HalfState_p (i : Fin 5) : k5HalfState.p i = 1 / 2 := rfl

@[simp, grind =]
theorem k5HalfState_q (i : Fin 5) : k5HalfState.q i = 1 / 2 := rfl

/-- `k5HalfState` lies in the 3-state probability simplex at every vertex of `Fin 5`. -/
theorem k5HalfState_isProb : k5HalfState.IsProb :=
  fun _ ↦ ⟨by norm_num, by norm_num, by norm_num⟩

/-- On `K_5` with `r = 1`, `δ = 9 / 10`, and `γ = 1 / 10`, the exact spectral survivability score
is `1 / 2`. -/
theorem survivabilityScore_k5NonMarkovCounterexample :
    k5NonMarkovCounterexample.survivabilityScore = 1 / 2 := by
  rw [k5NonMarkovCounterexample, survivabilityScore_homogeneousChakrabartiSIS,
    SimpleGraph.adjSpectralRadius_top, Fintype.card_fin]; norm_num

private noncomputable def k5StepPQ (pq : ℝ × ℝ) : ℝ × ℝ :=
  ((1 / 10) * pq.1 + pq.2 * (1 - (1 - pq.1) ^ 4),
    pq.2 * ((1 - pq.1) ^ 4 - 9 / 10) + (1 - pq.1 - pq.2) * (1 / 10))

private noncomputable def k5Seq (t : ℕ) : ℝ × ℝ := k5StepPQ^[t] (1 / 2, 1 / 2)

private theorem k5Seq_succ (t : ℕ) : k5Seq (t + 1) = k5StepPQ (k5Seq t) :=
  Function.iterate_succ_apply' k5StepPQ t (1 / 2, 1 / 2)

private theorem zeta_k5NonMarkov_const (p : ℝ) (i : Fin 5) :
    k5NonMarkovCounterexample.zeta (fun _ ↦ p) i = (1 - p) ^ 4 := by
  rw [ChakrabartiSIS.zeta_def]
  have hβ : ∀ j : Fin 5, k5NonMarkovCounterexample.r j * k5NonMarkovCounterexample.β j i =
      (⊤ : SimpleGraph (Fin 5)).adjMatrix ℝ j i := fun j ↦ by
    simp [k5NonMarkovCounterexample, homogeneousChakrabartiSIS_β]
  simp only [hβ]
  fin_cases i <;>
    { simp only [Fin.prod_univ_succ, SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj, ne_eq]
      norm_num; ring }

private theorem orbit_k5HalfState_eq (t : ℕ) :
    k5NonMarkovCounterexample.orbit k5HalfState t =
      ⟨fun _ ↦ (k5Seq t).1, fun _ ↦ (k5Seq t).2⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ChakrabartiSIS.orbit_succ, ih, k5Seq_succ]
    ext i
    · have hδ : k5NonMarkovCounterexample.δ i = 9 / 10 := rfl
      simp only [ChakrabartiSIS.step_p, zeta_k5NonMarkov_const, hδ, k5StepPQ]; ring
    · have hδ : k5NonMarkovCounterexample.δ i = 9 / 10 := rfl
      have hγ : k5NonMarkovCounterexample.γ i = 1 / 10 := rfl
      simp only [ChakrabartiSIS.step_q, zeta_k5NonMarkov_const, hδ, hγ, k5StepPQ]

private theorem expectedCarriers_k5HalfState_eq (t : ℕ) :
    k5NonMarkovCounterexample.expectedCarriers k5HalfState t = 5 * (k5Seq t).1 := by
  simp only [ChakrabartiSIS.expectedCarriers_def, orbit_k5HalfState_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

private theorem k5Seq_sum_succ (t : ℕ) : (k5Seq (t + 1)).1 + (k5Seq (t + 1)).2 = 1 / 10 := by
  rw [k5Seq_succ]; simp only [k5StepPQ]; ring

private theorem k5Seq_one : k5Seq 1 = (83 / 160, -67 / 160) := by
  have h1 : k5Seq 1 = k5StepPQ (1 / 2, 1 / 2) := rfl
  rw [h1]; norm_num [k5StepPQ]

private theorem k5Seq_two_fst_le : (k5Seq 2).1 ≤ -1 / 3 := by
  rw [k5Seq_succ 1, k5Seq_one]; norm_num [k5StepPQ]

private theorem k5Seq_two_add_fst_le (k : ℕ) :
    (k5Seq (2 + k)).1 ≤ -(1 / 3) * (4 / 3) ^ k := by
  induction k with
  | zero => simp only [Nat.add_zero, pow_zero]; linarith [k5Seq_two_fst_le]
  | succ k ih =>
    have hstep : k5Seq (2 + (k + 1)) = k5StepPQ (k5Seq (2 + k)) := by
      rw [← Nat.add_assoc]; exact k5Seq_succ (2 + k)
    have hsum : (k5Seq (2 + k)).1 + (k5Seq (2 + k)).2 = 1 / 10 := by
      have hidx : 2 + k = (1 + k) + 1 := by omega
      rw [hidx]; exact k5Seq_sum_succ (1 + k)
    set p : ℝ := (k5Seq (2 + k)).1
    set q : ℝ := (k5Seq (2 + k)).2
    set x : ℝ := -p
    have hpow1 : (1 : ℝ) ≤ (4 / 3) ^ k := one_le_pow₀ (by norm_num)
    have hx_ge : (1 / 3) * (4 / 3) ^ k ≤ x := by linarith
    have hx_pos : 0 < x := by linarith
    have hq_ge : x ≤ q := by linarith
    have hpoly : 1 - (1 - p) ^ 4 ≤ -4 * x := by
      have hexp : 1 - (1 - p) ^ 4 - (-4 * x) = -(6 * x ^ 2 + 4 * x ^ 3 + x ^ 4) := by
        simp only [x]; ring
      have hpos : 0 ≤ 6 * x ^ 2 + 4 * x ^ 3 + x ^ 4 := by positivity
      linarith
    have hmul1 : q * (1 - (1 - p) ^ 4) ≤ q * (-4 * x) :=
      mul_le_mul_of_nonneg_left hpoly (by linarith)
    have hmul2 : q * (-4 * x) ≤ x * (-4 * x) :=
      mul_le_mul_of_nonpos_right hq_ge (by linarith)
    have hmul3 : x * (-4 * x) = -(4 * x ^ 2) := by ring
    have hsq : (4 / 3 : ℝ) * ((1 / 3) * (4 / 3) ^ k) ≤ 4 * x ^ 2 := by
      calc (4 / 3 : ℝ) * ((1 / 3) * (4 / 3) ^ k)
          ≤ (4 * x) * x := mul_le_mul (by linarith) hx_ge (by positivity) (by linarith)
        _ = 4 * x ^ 2 := by ring
    rw [hstep]
    simp only [k5StepPQ, pow_succ]
    change (1 / 10) * p + q * (1 - (1 - p) ^ 4) ≤ -(1 / 3) * ((4 / 3) ^ k * (4 / 3))
    linarith

/-- Finite-step non-Markov divergence counterexample on the connected simple graph `K_5`
(`r = 1`, `δ = 9 / 10`, `γ = 1 / 10`, initial state `p_i(0) = q_i(0) = 1 / 2`): all parameters lie
in `(0, 1]`, `k5HalfState.IsProb` holds, and `survivabilityScore = 1 / 2 < 1`, yet without
`ChakrabartiSIS.IsMarkovStep` the orbit exits the probability simplex at `t = 1`
(`q_i(1) = -67 / 160 < 0`) and `expectedCarriers` diverges to `-∞` rather than converging to `0`. -/
theorem k5_non_markov_divergence_counterexample :
    (⊤ : SimpleGraph (Fin 5)).Connected ∧
      k5HalfState.IsProb ∧
      k5NonMarkovCounterexample.survivabilityScore = 1 / 2 ∧
      k5NonMarkovCounterexample.survivabilityScore < 1 ∧
      ¬ (k5NonMarkovCounterexample.orbit k5HalfState 1).IsProb ∧
      Tendsto (k5NonMarkovCounterexample.expectedCarriers k5HalfState) atTop atBot ∧
      ¬ Tendsto (k5NonMarkovCounterexample.expectedCarriers k5HalfState) atTop (𝓝 0) := by
  have hs := survivabilityScore_k5NonMarkovCounterexample
  have hs_lt : k5NonMarkovCounterexample.survivabilityScore < 1 := by rw [hs]; norm_num
  have hnot_prob : ¬ (k5NonMarkovCounterexample.orbit k5HalfState 1).IsProb := fun hprob ↦ by
    have hq0 := hprob.q_nonneg 0
    rw [orbit_k5HalfState_eq 1, k5Seq_one] at hq0; norm_num at hq0
  have hbot_shift : Tendsto
      (fun k : ℕ ↦ k5NonMarkovCounterexample.expectedCarriers k5HalfState (k + 2))
      atTop atBot := by
    refine tendsto_atBot_mono (fun k ↦ ?_) (tendsto_neg_atTop_atBot.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)))
    dsimp only [Function.comp_apply]
    have hk := k5Seq_two_add_fst_le k
    have hpow_pos : (0 : ℝ) < (4 / 3) ^ k := pow_pos (by norm_num) k
    rw [Nat.add_comm k 2, expectedCarriers_k5HalfState_eq]; linarith
  have hbot : Tendsto (k5NonMarkovCounterexample.expectedCarriers k5HalfState) atTop atBot :=
    (tendsto_add_atTop_iff_nat 2).mp hbot_shift
  have hnot_zero :
      ¬ Tendsto (k5NonMarkovCounterexample.expectedCarriers k5HalfState) atTop (𝓝 0) := by
    intro hzero
    obtain ⟨T, hT⟩ :=
      (hzero.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))).exists_forall_of_atTop
    have hgt := hT (2 + T) (Nat.le_add_left T 2)
    have hk := k5Seq_two_add_fst_le T
    have hpow1 : (1 : ℝ) ≤ (4 / 3) ^ T := one_le_pow₀ (by norm_num)
    rw [expectedCarriers_k5HalfState_eq] at hgt; linarith
  exact ⟨SimpleGraph.connected_top, k5HalfState_isProb, hs, hs_lt, hnot_prob, hbot, hnot_zero⟩

end Papers.arxiv_2101_00526
