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

public import Papers.arxiv_2101_00526.ChakrabartiSIS
public import Papers.arxiv_2101_00526.NetworkTopologies

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Discrete Network SIRS Epidemic Model with Warning/Vaccination and Topology Isolation

This module formalizes under standard Lean axioms the discrete-time 4-state nonlinear network SIRS
epidemic model with warning messages and vaccination presented in Carlos Rodriguez Lucatero,
*Analysis of some Epidemic Models in complex networks and some ideas about isolation strategies*
(`arXiv:2101.00526`, v1), together with its exact Markov simplex-invariance characterization,
operational-probability decoupling, reduction to the Chakrabarti SIS dynamics at `ν = 1`, linearized
survival matrix, warning/vaccination spectral monotonicity against SIS, global exponential
fast-extinction theorems, homogeneous undirected-network specialization, and a concrete 9-node
supercritical-to-subcritical `K_9 → torusLattice4 3 3` topology-isolation witness.

Each node `i : V` evolves across four states (`Infected` `p_i`, `No Info` `q_i`, `Warn Info` `w_i`,
and `Dead` `1 - p_i - q_i - w_i`). Upon viral contact (`1 - ζ_i(p)`), a susceptible node becomes
infected with fraction `ν_i ∈ [0, 1]` and transitions to `Warn Info` with fraction `1 - ν_i`; warned
nodes return to `No Info` at rate `χ_i ∈ [0, 1]`, operational states fail at rate `δ_i > 0`, and
dead nodes recover to `No Info` at rate `γ_i ∈ [0, 1]`. Summing the three operational equations
cancels `ζ_i`, `ν_i`, and `χ_i` identically, driving `p_i(t) + q_i(t) + w_i(t)` geometrically to
`γ_i / (γ_i + δ_i)` and yielding global exponential fast extinction whenever the Perron
survivability score satisfies `s < 1`.

## Main declarations

* `Papers.arxiv_2101_00526.SIRSNodeState`, `Papers.arxiv_2101_00526.SIRSNodeState.deadProb`,
  `Papers.arxiv_2101_00526.SIRSNodeState.IsProb`,
  `Papers.arxiv_2101_00526.SIRSNodeState.toSISNodeState`,
  `Papers.arxiv_2101_00526.SIRSNodeState.fullCarrierState`: 4-state node probability distributions
  `(p, q, w)` and simplex membership.
* `Papers.arxiv_2101_00526.DiscreteSIRS`, `Papers.arxiv_2101_00526.DiscreteSIRS.IsMarkovStep`,
  `Papers.arxiv_2101_00526.DiscreteSIRS.forall_step_isProb_iff`: heterogeneous SIRS parameters
  extending `ChakrabartiSIS` and exact 4-state simplex-invariance characterization.
* `Papers.arxiv_2101_00526.DiscreteSIRS.zeta`, `Papers.arxiv_2101_00526.DiscreteSIRS.step`,
  `Papers.arxiv_2101_00526.DiscreteSIRS.step_up_prob_eq`,
  `Papers.arxiv_2101_00526.DiscreteSIRS.orbit`,
  `Papers.arxiv_2101_00526.DiscreteSIRS.orbit_up_prob_eq`,
  `Papers.arxiv_2101_00526.DiscreteSIRS.diseaseFreeState`,
  `Papers.arxiv_2101_00526.DiscreteSIRS.orbit_eq_chakrabartiSIS_of_nu_eq_one`,
  `Papers.arxiv_2101_00526.DiscreteSIRS.orbit_p_eq_pow_of_nu_eq_zero`: nonlinear SIRS dynamics,
  operational decoupling, disease-free fixed point, and `ν = 1` / `ν = 0` reductions.
* `Papers.arxiv_2101_00526.DiscreteSIRS.survivalMatrix`,
  `Papers.arxiv_2101_00526.DiscreteSIRS.survivabilityScore`,
  `Papers.arxiv_2101_00526.DiscreteSIRS.survivabilityScore_le_toChakrabartiSIS`,
  `Papers.arxiv_2101_00526.DiscreteSIRS.expectedCarriers`,
  `Papers.arxiv_2101_00526.DiscreteSIRS.fast_extinction_of_orbit_isProb`,
  `Papers.arxiv_2101_00526.DiscreteSIRS.fast_extinction_of_survivabilityScore_lt_one`,
  `Papers.arxiv_2101_00526.DiscreteSIRS.tendsto_expectedCarriers_atTop_zero`: survival matrix,
  spectral monotonicity vs. SIS, and global exponential fast extinction.
* `Papers.arxiv_2101_00526.homogeneousDiscreteSIRS`,
  `Papers.arxiv_2101_00526.isMarkovStep_homogeneousDiscreteSIRS_iff`,
  `Papers.arxiv_2101_00526.survivalMatrix_homogeneousDiscreteSIRS`,
  `Papers.arxiv_2101_00526.survivabilityScore_homogeneousDiscreteSIRS`,
  `Papers.arxiv_2101_00526.survivabilityScore_homogeneousDiscreteSIRS_lt_one_iff`,
  `Papers.arxiv_2101_00526.survivabilityScore_homogeneousDiscreteSIRS_zero_nu_lt_one`,
  `Papers.arxiv_2101_00526.survivabilityScore_homogeneousDiscreteSIRS_mono`,
  `Papers.arxiv_2101_00526.survivabilityScore_homogeneousDiscreteSIRS_lt_of_lt`,
  `Papers.arxiv_2101_00526.k9_to_torusLattice4_sirs_isolation_extinction`: homogeneous graph
  specialization, vaccine eradication, subgraph monotonicity, and 9-node Lattice-4 isolation.

## Source correspondence

Corresponds to `SpreadIsolCRL.tex`, Section
(lines 451–520) and Section  (lines 524–535):
* Figure  (lines 458–471): `SIRSNodeState`, `SIRSNodeState.IsProb`,
  `DiscreteSIRS`, `DiscreteSIRS.IsMarkovStep`, `DiscreteSIRS.forall_step_isProb_iff`.
* Equations , ,  (lines 477–490):
  `DiscreteSIRS.zeta`, `DiscreteSIRS.step`, `DiscreteSIRS.step_up_prob_eq`, `DiscreteSIRS.orbit`,
  `DiscreteSIRS.orbit_up_prob_eq`, `DiscreteSIRS.diseaseFreeState`.
* Prevention / vaccine eradication and fast extinction (lines 454–456):
  `DiscreteSIRS.survivalMatrix`, `DiscreteSIRS.survivabilityScore`,
  `DiscreteSIRS.survivabilityScore_le_toChakrabartiSIS`,
  `DiscreteSIRS.fast_extinction_of_orbit_isProb`,
  `DiscreteSIRS.fast_extinction_of_survivabilityScore_lt_one`,
  `DiscreteSIRS.tendsto_expectedCarriers_atTop_zero`,
  `survivabilityScore_homogeneousDiscreteSIRS_zero_nu_lt_one`.
* Figures  and  (`ν = 1, χ = 1`, lines 494–519):
  `DiscreteSIRS.orbit_eq_chakrabartiSIS_of_nu_eq_one`, `homogeneousDiscreteSIRS`,
  `survivabilityScore_homogeneousDiscreteSIRS`.
* Section  Lattice-4 isolation strategy (lines 524–535):
  `survivabilityScore_homogeneousDiscreteSIRS_mono`,
  `survivabilityScore_homogeneousDiscreteSIRS_lt_of_lt`,
  `k9_to_torusLattice4_sirs_isolation_extinction`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix NNReal ENNReal Topology
open Filter

namespace Papers.arxiv_2101_00526

/-! ### 1. Four-State Node Probability Space and Discrete SIRS Parameters -/

/-- Instantaneous 4-state node probability distribution across `V`, recording at each node `i` the
carrier (`Infected`) probability `p i`, the susceptible (`No Info`) probability `q i`, and the
warned / immunized (`Warn Info`) probability `w i`. -/
@[ext]
structure SIRSNodeState (V : Type*) where
  /-- Probability `p_i` that node `i` is in the carrier (`Infected`) state. -/
  p : V → ℝ
  /-- Probability `q_i` that node `i` is in the susceptible (`No Info`) state. -/
  q : V → ℝ
  /-- Probability `w_i` that node `i` is in the warned / immunized (`Warn Info`) state. -/
  w : V → ℝ

/-- Complementary probability `1 - p_i - q_i - w_i` that node `i` is in the failed (`Dead`) state.
-/
def SIRSNodeState.deadProb {V : Type*} (x : SIRSNodeState V) (i : V) : ℝ :=
  1 - x.p i - x.q i - x.w i

theorem SIRSNodeState.deadProb_def {V : Type*} (x : SIRSNodeState V) :
    x.deadProb = fun i ↦ 1 - x.p i - x.q i - x.w i := rfl

@[simp, grind =]
theorem SIRSNodeState.deadProb_apply {V : Type*} (x : SIRSNodeState V) (i : V) :
    x.deadProb i = 1 - x.p i - x.q i - x.w i := rfl

/-- Predicate asserting that `(p_i, q_i, w_i, 1 - p_i - q_i - w_i)` lies in the 4-state probability
simplex at every node `i : V`. -/
def SIRSNodeState.IsProb {V : Type*} (x : SIRSNodeState V) : Prop :=
  ∀ i, 0 ≤ x.p i ∧ 0 ≤ x.q i ∧ 0 ≤ x.w i ∧ x.p i + x.q i + x.w i ≤ 1

theorem SIRSNodeState.isProb_def {V : Type*} (x : SIRSNodeState V) :
    x.IsProb = ∀ i, 0 ≤ x.p i ∧ 0 ≤ x.q i ∧ 0 ≤ x.w i ∧ x.p i + x.q i + x.w i ≤ 1 := rfl

@[simp, grind =]
theorem SIRSNodeState.isProb_iff {V : Type*} {x : SIRSNodeState V} :
    x.IsProb ↔ ∀ i, 0 ≤ x.p i ∧ 0 ≤ x.q i ∧ 0 ≤ x.w i ∧ x.p i + x.q i + x.w i ≤ 1 := Iff.rfl

theorem SIRSNodeState.IsProb.p_nonneg {V : Type*} {x : SIRSNodeState V}
    (hx : x.IsProb) (i : V) : 0 ≤ x.p i := (hx i).1

theorem SIRSNodeState.IsProb.q_nonneg {V : Type*} {x : SIRSNodeState V}
    (hx : x.IsProb) (i : V) : 0 ≤ x.q i := (hx i).2.1

theorem SIRSNodeState.IsProb.w_nonneg {V : Type*} {x : SIRSNodeState V}
    (hx : x.IsProb) (i : V) : 0 ≤ x.w i := (hx i).2.2.1

theorem SIRSNodeState.IsProb.add_le_one {V : Type*} {x : SIRSNodeState V}
    (hx : x.IsProb) (i : V) : x.p i + x.q i + x.w i ≤ 1 := (hx i).2.2.2

theorem SIRSNodeState.IsProb.pq_add_le_one {V : Type*} {x : SIRSNodeState V}
    (hx : x.IsProb) (i : V) : x.p i + x.q i ≤ 1 := by
  linarith [hx.w_nonneg i, hx.add_le_one i]

theorem SIRSNodeState.IsProb.p_le_one {V : Type*} {x : SIRSNodeState V}
    (hx : x.IsProb) (i : V) : x.p i ≤ 1 := by
  linarith [hx.q_nonneg i, hx.w_nonneg i, hx.add_le_one i]

theorem SIRSNodeState.IsProb.q_le_one {V : Type*} {x : SIRSNodeState V}
    (hx : x.IsProb) (i : V) : x.q i ≤ 1 := by
  linarith [hx.p_nonneg i, hx.w_nonneg i, hx.add_le_one i]

theorem SIRSNodeState.IsProb.w_le_one {V : Type*} {x : SIRSNodeState V}
    (hx : x.IsProb) (i : V) : x.w i ≤ 1 := by
  linarith [hx.p_nonneg i, hx.q_nonneg i, hx.add_le_one i]

theorem SIRSNodeState.IsProb.deadProb_nonneg {V : Type*} {x : SIRSNodeState V}
    (hx : x.IsProb) (i : V) : 0 ≤ x.deadProb i := by
  have h := hx.add_le_one i; simp only [deadProb_apply]; linarith

/-- Projection of a 4-state SIRS node distribution `(p, q, w)` onto its `(p, q)` carrier-susceptible
pair in `SISNodeState V`. -/
def SIRSNodeState.toSISNodeState {V : Type*} (x : SIRSNodeState V) : SISNodeState V := ⟨x.p, x.q⟩

theorem SIRSNodeState.toSISNodeState_def {V : Type*} (x : SIRSNodeState V) :
    x.toSISNodeState = ⟨x.p, x.q⟩ := rfl

@[simp, grind =]
theorem SIRSNodeState.toSISNodeState_p {V : Type*} (x : SIRSNodeState V) :
    x.toSISNodeState.p = x.p := rfl

@[simp, grind =]
theorem SIRSNodeState.toSISNodeState_q {V : Type*} (x : SIRSNodeState V) :
    x.toSISNodeState.q = x.q := rfl

/-- Projecting any 4-state probability distribution `(p, q, w)` to `(p, q)` yields a valid 3-state
probability distribution in `SISNodeState V`. -/
theorem SIRSNodeState.IsProb.toSISNodeState {V : Type*} {x : SIRSNodeState V}
    (hx : x.IsProb) : x.toSISNodeState.IsProb :=
  SISNodeState.isProb_iff.mpr fun i ↦ ⟨hx.p_nonneg i, hx.q_nonneg i, hx.pq_add_le_one i⟩

/-- Initial 4-state configuration in which every node is an active carrier
(`p_i = 1`, `q_i = 0`, `w_i = 0`). -/
def SIRSNodeState.fullCarrierState (V : Type*) : SIRSNodeState V :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩

theorem SIRSNodeState.fullCarrierState_def (V : Type*) :
    SIRSNodeState.fullCarrierState V = ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩ := rfl

@[simp, grind =]
theorem SIRSNodeState.fullCarrierState_p {V : Type*} (i : V) :
    (SIRSNodeState.fullCarrierState V).p i = 1 := rfl

@[simp, grind =]
theorem SIRSNodeState.fullCarrierState_q {V : Type*} (i : V) :
    (SIRSNodeState.fullCarrierState V).q i = 0 := rfl

@[simp, grind =]
theorem SIRSNodeState.fullCarrierState_w {V : Type*} (i : V) :
    (SIRSNodeState.fullCarrierState V).w i = 0 := rfl

/-- The all-carrier state lies in the 4-state node probability simplex. -/
theorem SIRSNodeState.fullCarrierState_isProb (V : Type*) :
    (SIRSNodeState.fullCarrierState V).IsProb :=
  fun _ ↦ ⟨zero_le_one, le_rfl, le_rfl, by norm_num⟩

/-- Network and transition parameters for the discrete-time 4-state SIRS epidemic model on a finite
vertex set `V`, extending `ChakrabartiSIS V` with node infection susceptibility fraction
`ν_i ∈ [0, 1]` upon viral contact (`1 - ν_i` transitions to `Warn Info`) and immunity-waning
probability `χ_i ∈ [0, 1]` from `Warn Info` back to `No Info`. The Markov stay conditions are
formulated separately as `DiscreteSIRS.IsMarkovStep` so boundary parameter regimes such as
`ν = 1, χ = 1` are directly inhabited. -/
structure DiscreteSIRS (V : Type*) [Fintype V] extends ChakrabartiSIS V where
  /-- Infection susceptibility fraction `ν_i ∈ [0, 1]` upon viral contact (`1 - ν_i` enters
  `Warn Info`). -/
  ν : V → ℝ
  /-- Immunity-waning / return probability `χ_i ∈ [0, 1]` from `Warn Info` to `No Info`. -/
  χ : V → ℝ
  /-- Infection susceptibility fractions are nonnegative. -/
  ν_nonneg : ∀ i, 0 ≤ ν i
  /-- Infection susceptibility fractions are at most `1`. -/
  ν_le_one : ∀ i, ν i ≤ 1
  /-- Immunity-waning probabilities are nonnegative. -/
  χ_nonneg : ∀ i, 0 ≤ χ i
  /-- Immunity-waning probabilities are at most `1`. -/
  χ_le_one : ∀ i, χ i ≤ 1

/-- Markov transition stay condition for the 4-state SIRS model: both the susceptible stay bound
`δ_i ≤ ∏_j (1 - r_j β_{ji})` (`N.toChakrabartiSIS.IsMarkovStep`) and the warned-state stay bound
`χ_i + δ_i ≤ 1` hold at every node `i : V`. -/
def DiscreteSIRS.IsMarkovStep {V : Type*} [Fintype V] (N : DiscreteSIRS V) : Prop :=
  N.toChakrabartiSIS.IsMarkovStep ∧ ∀ i : V, N.χ i + N.δ i ≤ 1

theorem DiscreteSIRS.isMarkovStep_def {V : Type*} [Fintype V] (N : DiscreteSIRS V) :
    N.IsMarkovStep = (N.toChakrabartiSIS.IsMarkovStep ∧ ∀ i : V, N.χ i + N.δ i ≤ 1) := rfl

@[simp, grind =]
theorem DiscreteSIRS.isMarkovStep_iff {V : Type*} [Fintype V] {N : DiscreteSIRS V} :
    N.IsMarkovStep ↔ N.toChakrabartiSIS.IsMarkovStep ∧ ∀ i : V, N.χ i + N.δ i ≤ 1 := Iff.rfl

theorem DiscreteSIRS.IsMarkovStep.toChakrabartiSIS {V : Type*} [Fintype V] {N : DiscreteSIRS V}
    (hN : N.IsMarkovStep) : N.toChakrabartiSIS.IsMarkovStep := hN.1

theorem DiscreteSIRS.IsMarkovStep.chi_add_delta_le_one {V : Type*} [Fintype V] {N : DiscreteSIRS V}
    (hN : N.IsMarkovStep) (i : V) : N.χ i + N.δ i ≤ 1 := hN.2 i

/-! ### 2. Nonlinear SIRS Transition Dynamics, Up-State Decoupling, and SIS Reduction -/

/-- Independent non-infection probability `ζ_i(p) = ∏_j (1 - r_j β_{ji} p_j)` that node `i`
receives no viral broadcast from any neighbor in a single step. -/
def DiscreteSIRS.zeta {V : Type*} [Fintype V] (N : DiscreteSIRS V) (p : V → ℝ) (i : V) : ℝ :=
  N.toChakrabartiSIS.zeta p i

theorem DiscreteSIRS.zeta_def {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (p : V → ℝ) (i : V) : N.zeta p i = N.toChakrabartiSIS.zeta p i := rfl

/-- Explicit product formula `ζ_i(p) = ∏_j (1 - r_j β_{ji} p_j)` for `DiscreteSIRS.zeta`. -/
theorem DiscreteSIRS.zeta_eq_prod {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (p : V → ℝ) (i : V) : N.zeta p i = ∏ j : V, (1 - N.r j * N.β j i * p j) :=
  N.toChakrabartiSIS.zeta_def p i

@[simp, grind =]
theorem DiscreteSIRS.zeta_zero {V : Type*} [Fintype V] (N : DiscreteSIRS V) (i : V) :
    N.zeta 0 i = 1 := by rw [zeta_def, ChakrabartiSIS.zeta_zero]

/-- Under `N.IsMarkovStep`, `δ_i ≤ ζ_i(x.p)` holds on every 4-state probability distribution `x`. -/
theorem DiscreteSIRS.delta_le_zeta {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (hN : N.IsMarkovStep) {x : SIRSNodeState V} (hx : x.IsProb) (i : V) :
    N.δ i ≤ N.zeta x.p i :=
  N.toChakrabartiSIS.delta_le_zeta hN.toChakrabartiSIS hx.toSISNodeState i

/-- On any 4-state probability distribution `x`, `ζ_i(x.p) ≤ 1`. -/
theorem DiscreteSIRS.zeta_le_one {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    {x : SIRSNodeState V} (hx : x.IsProb) (i : V) : N.zeta x.p i ≤ 1 :=
  N.toChakrabartiSIS.zeta_le_one hx.toSISNodeState i

/-- Bernoulli union bound `1 - ζ_i(x.p) ≤ ∑_j r_j β_{ji} x.p_j` on any 4-state probability
distribution `x`. -/
theorem DiscreteSIRS.one_sub_zeta_le_sum {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    {x : SIRSNodeState V} (hx : x.IsProb) (i : V) :
    1 - N.zeta x.p i ≤ ∑ j : V, N.r j * N.β j i * x.p j :=
  N.toChakrabartiSIS.one_sub_zeta_le_sum hx.toSISNodeState i

/-- One-step nonlinear transition map `(p(t-1), q(t-1), w(t-1)) ↦ (p(t), q(t), w(t))` of the
discrete network SIRS epidemic model with warning/vaccination. -/
def DiscreteSIRS.step {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (x : SIRSNodeState V) : SIRSNodeState V where
  p i := x.p i * (1 - N.δ i) + x.q i * (1 - N.zeta x.p i) * N.ν i
  q i := x.q i * (N.zeta x.p i - N.δ i) + (1 - x.p i - x.q i - x.w i) * N.γ i + N.χ i * x.w i
  w i := (1 - N.zeta x.p i) * (1 - N.ν i) * x.q i + (1 - N.χ i - N.δ i) * x.w i

theorem DiscreteSIRS.step_def {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (x : SIRSNodeState V) :
    N.step x =
      { p := fun i ↦ x.p i * (1 - N.δ i) + x.q i * (1 - N.zeta x.p i) * N.ν i
        q := fun i ↦
          x.q i * (N.zeta x.p i - N.δ i) + (1 - x.p i - x.q i - x.w i) * N.γ i + N.χ i * x.w i
        w := fun i ↦
          (1 - N.zeta x.p i) * (1 - N.ν i) * x.q i + (1 - N.χ i - N.δ i) * x.w i } := rfl

@[simp, grind =]
theorem DiscreteSIRS.step_p {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (x : SIRSNodeState V) (i : V) :
    (N.step x).p i = x.p i * (1 - N.δ i) + x.q i * (1 - N.zeta x.p i) * N.ν i := rfl

@[simp, grind =]
theorem DiscreteSIRS.step_q {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (x : SIRSNodeState V) (i : V) :
    (N.step x).q i =
      x.q i * (N.zeta x.p i - N.δ i) + (1 - x.p i - x.q i - x.w i) * N.γ i + N.χ i * x.w i := rfl

@[simp, grind =]
theorem DiscreteSIRS.step_w {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (x : SIRSNodeState V) (i : V) :
    (N.step x).w i =
      (1 - N.zeta x.p i) * (1 - N.ν i) * x.q i + (1 - N.χ i - N.δ i) * x.w i := rfl

/-- Exact cancellation of `ζ_i`, `ν_i`, and `χ_i`: the total operational probability
`p_i + q_i + w_i` satisfies a decoupled affine one-step recurrence at every node `i`. -/
theorem DiscreteSIRS.step_up_prob_eq {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (x : SIRSNodeState V) (i : V) :
    (N.step x).p i + (N.step x).q i + (N.step x).w i =
      (1 - N.δ i - N.γ i) * (x.p i + x.q i + x.w i) + N.γ i := by
  simp only [step_p, step_q, step_w]; ring

/-- Exact dead-state transition identity
`deadProb_i(t) = (p_i + q_i + w_i) δ_i + deadProb_i (1 - γ_i)`. -/
theorem DiscreteSIRS.step_deadProb_eq {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (x : SIRSNodeState V) (i : V) :
    (N.step x).deadProb i =
      (x.p i + x.q i + x.w i) * N.δ i + x.deadProb i * (1 - N.γ i) := by
  simp only [SIRSNodeState.deadProb_apply, step_p, step_q, step_w]; ring

/-- Under `N.IsMarkovStep`, the one-step SIRS transition map `N.step` preserves the 4-state node
probability simplex. -/
theorem DiscreteSIRS.step_isProb {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (hN : N.IsMarkovStep) {x : SIRSNodeState V} (hx : x.IsProb) : (N.step x).IsProb := fun i ↦ by
  have h1z : 0 ≤ 1 - N.zeta x.p i := sub_nonneg.mpr (N.zeta_le_one hx i)
  have hp : 0 ≤ (N.step x).p i :=
    add_nonneg (mul_nonneg (hx.p_nonneg i) (sub_nonneg.mpr (N.δ_le_one i)))
      (mul_nonneg (mul_nonneg (hx.q_nonneg i) h1z) (N.ν_nonneg i))
  have hq : 0 ≤ (N.step x).q i :=
    add_nonneg (add_nonneg (mul_nonneg (hx.q_nonneg i) (sub_nonneg.mpr (N.delta_le_zeta hN hx i)))
        (mul_nonneg (hx.deadProb_nonneg i) (N.γ_nonneg i)))
      (mul_nonneg (N.χ_nonneg i) (hx.w_nonneg i))
  have hw : 0 ≤ (N.step x).w i :=
    add_nonneg (mul_nonneg (mul_nonneg h1z (sub_nonneg.mpr (N.ν_le_one i))) (hx.q_nonneg i))
      (mul_nonneg (by linarith [hN.chi_add_delta_le_one i]) (hx.w_nonneg i))
  have hdead : 0 ≤ (N.step x).deadProb i := by
    rw [N.step_deadProb_eq x i]
    exact add_nonneg
      (mul_nonneg (add_nonneg (add_nonneg (hx.p_nonneg i) (hx.q_nonneg i)) (hx.w_nonneg i))
        (N.δ_pos i).le)
      (mul_nonneg (hx.deadProb_nonneg i) (sub_nonneg.mpr (N.γ_le_one i)))
  simp only [SIRSNodeState.deadProb_apply] at hdead
  exact ⟨hp, hq, hw, by linarith⟩

/-- Exact 4-state simplex-invariance characterization: `N.step` maps every 4-state probability
distribution into the 4-state probability simplex if and only if `N.IsMarkovStep` holds. -/
theorem DiscreteSIRS.forall_step_isProb_iff {V : Type*} [Fintype V] (N : DiscreteSIRS V) :
    (∀ x : SIRSNodeState V, x.IsProb → (N.step x).IsProb) ↔ N.IsMarkovStep := by
  refine ⟨fun h ↦ ?_, fun hN x hx ↦ N.step_isProb hN hx⟩
  rw [isMarkovStep_iff, ChakrabartiSIS.isMarkovStep_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · classical
    let x₁ : SIRSNodeState V :=
      { p := fun j ↦ if j = i then 0 else 1, q := fun j ↦ if j = i then 1 else 0, w := 0 }
    have hx₁ : x₁.IsProb := fun j ↦ by dsimp only [x₁, Pi.zero_apply]; split_ifs <;> norm_num
    have hqi : 0 ≤ (N.step x₁).q i := (h x₁ hx₁).q_nonneg i
    have hzeta : N.zeta x₁.p i = ∏ j : V, (1 - N.r j * N.β j i) := by
      rw [zeta_eq_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [x₁]; split_ifs with hji
      · subst hji; simp [N.β_diag]
      · ring
    have hstep_q : (N.step x₁).q i = ∏ j : V, (1 - N.r j * N.β j i) - N.δ i := by
      simp only [step_q, x₁, Pi.zero_apply, ↓reduceIte, hzeta]; ring
    linarith
  · let x₂ : SIRSNodeState V := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1⟩
    have hx₂ : x₂.IsProb := fun _ ↦ ⟨le_rfl, le_rfl, zero_le_one, by norm_num⟩
    have hwi : 0 ≤ (N.step x₂).w i := (h x₂ hx₂).w_nonneg i
    have hstep_w : (N.step x₂).w i = 1 - N.χ i - N.δ i := by simp [step_w, x₂]
    linarith

/-- Discrete-time trajectory `t ↦ (N.step)^[t] x₀` starting from initial 4-state distribution `x₀`.
-/
def DiscreteSIRS.orbit {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (x₀ : SIRSNodeState V) (t : ℕ) : SIRSNodeState V := N.step^[t] x₀

theorem DiscreteSIRS.orbit_def {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (x₀ : SIRSNodeState V) (t : ℕ) : N.orbit x₀ t = N.step^[t] x₀ := rfl

@[simp, grind =]
theorem DiscreteSIRS.orbit_zero {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (x₀ : SIRSNodeState V) : N.orbit x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem DiscreteSIRS.orbit_succ {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (x₀ : SIRSNodeState V) (t : ℕ) : N.orbit x₀ (t + 1) = N.step (N.orbit x₀ t) :=
  Function.iterate_succ_apply' N.step t x₀

/-- Under `N.IsMarkovStep`, the 4-state node probability simplex is forward invariant along all
discrete times `t : ℕ`. -/
theorem DiscreteSIRS.orbit_isProb {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (hN : N.IsMarkovStep) {x₀ : SIRSNodeState V} (hx₀ : x₀.IsProb) (t : ℕ) :
    (N.orbit x₀ t).IsProb := by
  induction t with
  | zero => exact hx₀
  | succ t ih => rw [orbit_succ]; exact N.step_isProb hN ih

/-- Closed-form geometric trajectory for the total operational probability
`p_i(t) + q_i(t) + w_i(t)` at every node `i : V`. -/
theorem DiscreteSIRS.orbit_up_prob_eq {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (x₀ : SIRSNodeState V) (t : ℕ) (i : V) :
    (N.orbit x₀ t).p i + (N.orbit x₀ t).q i + (N.orbit x₀ t).w i =
      N.γ i / (N.γ i + N.δ i) +
        (1 - N.δ i - N.γ i) ^ t * (x₀.p i + x₀.q i + x₀.w i - N.γ i / (N.γ i + N.δ i)) := by
  have hden : N.γ i + N.δ i ≠ 0 := (N.gamma_add_delta_pos i).ne'
  induction t with
  | zero => simp
  | succ t ih => rw [orbit_succ, step_up_prob_eq, ih, pow_succ']; field_simp [hden]; ring

/-- The canonical disease-free equilibrium `(0, i ↦ γ_i / (γ_i + δ_i), 0)` of `N`. -/
noncomputable def DiscreteSIRS.diseaseFreeState {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) : SIRSNodeState V := ⟨0, fun i ↦ N.γ i / (N.γ i + N.δ i), 0⟩

theorem DiscreteSIRS.diseaseFreeState_def {V : Type*} [Fintype V] (N : DiscreteSIRS V) :
    N.diseaseFreeState = { p := 0, q := fun i ↦ N.γ i / (N.γ i + N.δ i), w := 0 } := rfl

@[simp, grind =]
theorem DiscreteSIRS.diseaseFreeState_p {V : Type*} [Fintype V] (N : DiscreteSIRS V) :
    N.diseaseFreeState.p = 0 := rfl

@[simp, grind =]
theorem DiscreteSIRS.diseaseFreeState_q {V : Type*} [Fintype V] (N : DiscreteSIRS V) (i : V) :
    N.diseaseFreeState.q i = N.γ i / (N.γ i + N.δ i) := rfl

@[simp, grind =]
theorem DiscreteSIRS.diseaseFreeState_w {V : Type*} [Fintype V] (N : DiscreteSIRS V) :
    N.diseaseFreeState.w = 0 := rfl

/-- The disease-free state lies in the 4-state node probability simplex. -/
theorem DiscreteSIRS.diseaseFreeState_isProb {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) : N.diseaseFreeState.IsProb := fun i ↦
  ⟨by simp, N.div_gamma_add_delta_nonneg i, by simp,
    by simpa using (N.div_gamma_add_delta_lt_one i).le⟩

/-- The disease-free state is an exact fixed point of `N.step`. -/
@[simp, grind =]
theorem DiscreteSIRS.step_diseaseFreeState {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) : N.step N.diseaseFreeState = N.diseaseFreeState := by
  ext i
  · simp
  · have hden : N.γ i + N.δ i ≠ 0 := (N.gamma_add_delta_pos i).ne'
    simp only [step_q, diseaseFreeState_p, Pi.zero_apply, diseaseFreeState_q, diseaseFreeState_w,
      zeta_zero, sub_zero, mul_zero, add_zero]
    field_simp [hden]; ring
  · simp

/-- Orbits starting at the disease-free equilibrium remain stationary for all `t : ℕ`. -/
@[simp, grind =]
theorem DiscreteSIRS.orbit_diseaseFreeState {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (t : ℕ) : N.orbit N.diseaseFreeState t = N.diseaseFreeState := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit_succ, ih, step_diseaseFreeState]

/-- One-step reduction at full susceptibility `∀ i, ν_i = 1` and zero warned mass `x.w = 0`:
the warned coordinate remains `0` and `(p, q)` evolves identically to `N.toChakrabartiSIS.step`. -/
theorem DiscreteSIRS.step_toSISNodeState_of_nu_eq_one {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (hν : ∀ i, N.ν i = 1) {x : SIRSNodeState V} (hw : x.w = 0) :
    (N.step x).w = 0 ∧
      (N.step x).toSISNodeState = N.toChakrabartiSIS.step x.toSISNodeState := by
  refine ⟨funext fun i ↦ ?_, SISNodeState.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩
  · simp [step_w, hν i, hw]
  · simp [step_p, ChakrabartiSIS.step_p, zeta_def, hν i]
  · simp [step_q, ChakrabartiSIS.step_q, zeta_def, hw]

/-- Exact multi-step reduction of `DiscreteSIRS` to `ChakrabartiSIS` at `∀ i, ν_i = 1` and initial
`x₀.w = 0` (independent of the immunity-waning rate `χ`): for every `t : ℕ`, `(N.orbit x₀ t).w = 0`
and the `(p, q)` coordinates agree identically with `N.toChakrabartiSIS.orbit ⟨x₀.p, x₀.q⟩ t`. -/
theorem DiscreteSIRS.orbit_eq_chakrabartiSIS_of_nu_eq_one {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (hν : ∀ i, N.ν i = 1) {x₀ : SIRSNodeState V} (hw₀ : x₀.w = 0) (t : ℕ) :
    (N.orbit x₀ t).w = 0 ∧
      (N.orbit x₀ t).p = (N.toChakrabartiSIS.orbit ⟨x₀.p, x₀.q⟩ t).p ∧
      (N.orbit x₀ t).q = (N.toChakrabartiSIS.orbit ⟨x₀.p, x₀.q⟩ t).q := by
  suffices h : (N.orbit x₀ t).w = 0 ∧
      (N.orbit x₀ t).toSISNodeState = N.toChakrabartiSIS.orbit x₀.toSISNodeState t by
    exact ⟨h.1, congrArg SISNodeState.p h.2, congrArg SISNodeState.q h.2⟩
  induction t with
  | zero => exact ⟨hw₀, rfl⟩
  | succ t ih =>
    rw [orbit_succ, ChakrabartiSIS.orbit_succ, ← ih.2]
    exact N.step_toSISNodeState_of_nu_eq_one hν ih.1

theorem DiscreteSIRS.orbit_w_eq_zero_of_nu_eq_one {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (hν : ∀ i, N.ν i = 1) {x₀ : SIRSNodeState V} (hw₀ : x₀.w = 0) (t : ℕ) :
    (N.orbit x₀ t).w = 0 := (N.orbit_eq_chakrabartiSIS_of_nu_eq_one hν hw₀ t).1

theorem DiscreteSIRS.orbit_p_eq_of_nu_eq_one {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (hν : ∀ i, N.ν i = 1) {x₀ : SIRSNodeState V} (hw₀ : x₀.w = 0) (t : ℕ) :
    (N.orbit x₀ t).p = (N.toChakrabartiSIS.orbit ⟨x₀.p, x₀.q⟩ t).p :=
  (N.orbit_eq_chakrabartiSIS_of_nu_eq_one hν hw₀ t).2.1

theorem DiscreteSIRS.orbit_q_eq_of_nu_eq_one {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (hν : ∀ i, N.ν i = 1) {x₀ : SIRSNodeState V} (hw₀ : x₀.w = 0) (t : ℕ) :
    (N.orbit x₀ t).q = (N.toChakrabartiSIS.orbit ⟨x₀.p, x₀.q⟩ t).q :=
  (N.orbit_eq_chakrabartiSIS_of_nu_eq_one hν hw₀ t).2.2

/-- Complete warning/vaccine protection (`∀ i, ν_i = 0`) decouples carrier decay unconditionally:
every node's infected probability satisfies `(N.orbit x₀ t).p i = x₀.p i * (1 - N.δ i) ^ t`. -/
theorem DiscreteSIRS.orbit_p_eq_pow_of_nu_eq_zero {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (hν : ∀ i, N.ν i = 0) (x₀ : SIRSNodeState V) (t : ℕ) (i : V) :
    (N.orbit x₀ t).p i = x₀.p i * (1 - N.δ i) ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [orbit_succ, step_p, hν i, mul_zero, add_zero, ih, pow_succ, mul_assoc]

/-! ### 3. SIRS Survival Matrix, Spectral Monotonicity vs. SIS, and Global Fast Extinction -/

/-- The `V × V` linearized survival matrix `S` of `N`, with diagonal entries `1 - δ_i` and
susceptibility-attenuated off-diagonal entries `r_j β_{ji} (ν_i γ_i / (γ_i + δ_i))`. -/
noncomputable def DiscreteSIRS.survivalMatrix {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then 1 - N.δ i else N.r j * N.β j i * (N.ν i * N.γ i / (N.γ i + N.δ i))

theorem DiscreteSIRS.survivalMatrix_def {V : Type*} [Fintype V] (N : DiscreteSIRS V) :
    N.survivalMatrix = by
      classical
      exact Matrix.of fun i j ↦
        if i = j then 1 - N.δ i else N.r j * N.β j i * (N.ν i * N.γ i / (N.γ i + N.δ i)) := rfl

/-- Entrywise formula for `N.survivalMatrix` under `[DecidableEq V]`. -/
theorem DiscreteSIRS.survivalMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (N : DiscreteSIRS V) (i j : V) :
    N.survivalMatrix i j =
      if i = j then 1 - N.δ i else N.r j * N.β j i * (N.ν i * N.γ i / (N.γ i + N.δ i)) := by
  rw [survivalMatrix_def]; simp only [Matrix.of_apply]; split_ifs <;> rfl

@[simp, grind =]
theorem DiscreteSIRS.survivalMatrix_apply_same {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (i : V) : N.survivalMatrix i i = 1 - N.δ i := by
  rw [survivalMatrix_def]; simp

theorem DiscreteSIRS.survivalMatrix_apply_of_ne {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) {i j : V} (hij : i ≠ j) :
    N.survivalMatrix i j = N.r j * N.β j i * (N.ν i * N.γ i / (N.γ i + N.δ i)) := by
  rw [survivalMatrix_def]; simp [hij]

/-- Every entry of `N.survivalMatrix` is nonnegative. -/
theorem DiscreteSIRS.survivalMatrix_nonneg {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (i j : V) : 0 ≤ N.survivalMatrix i j := by
  classical
  by_cases hij : i = j
  · subst hij; rw [survivalMatrix_apply_same]; exact sub_nonneg.mpr (N.δ_le_one i)
  · rw [survivalMatrix_apply_of_ne N hij]
    exact mul_nonneg (mul_nonneg (N.r_nonneg j) (N.β_nonneg j i))
      (div_nonneg (mul_nonneg (N.ν_nonneg i) (N.γ_nonneg i)) (N.gamma_add_delta_pos i).le)

/-- Entrywise comparison `N.survivalMatrix i j ≤ N.toChakrabartiSIS.survivalMatrix i j` induced by
`ν_i ≤ 1`. -/
theorem DiscreteSIRS.survivalMatrix_le_toChakrabartiSIS {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (i j : V) :
    N.survivalMatrix i j ≤ N.toChakrabartiSIS.survivalMatrix i j := by
  classical
  by_cases hij : i = j
  · subst hij; rw [survivalMatrix_apply_same, ChakrabartiSIS.survivalMatrix_apply_same]
  · rw [survivalMatrix_apply_of_ne N hij,
      ChakrabartiSIS.survivalMatrix_apply_of_ne N.toChakrabartiSIS hij]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (N.r_nonneg j) (N.β_nonneg j i))
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (N.γ_nonneg i) (N.ν_le_one i)) (N.gamma_add_delta_pos i).le

/-- When `∀ i, ν_i = 1`, `N.survivalMatrix` equals `N.toChakrabartiSIS.survivalMatrix`. -/
theorem DiscreteSIRS.survivalMatrix_eq_toChakrabartiSIS_of_nu_eq_one {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (hν : ∀ i, N.ν i = 1) :
    N.survivalMatrix = N.toChakrabartiSIS.survivalMatrix := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij; rw [survivalMatrix_apply_same, ChakrabartiSIS.survivalMatrix_apply_same]
  · rw [survivalMatrix_apply_of_ne N hij,
      ChakrabartiSIS.survivalMatrix_apply_of_ne N.toChakrabartiSIS hij, hν i, one_mul]

/-- The spectral survivability score `s = |λ_{1,S}|` of `N`, defined as the Perron root (spectral
radius) of `N.survivalMatrix`. -/
noncomputable def DiscreteSIRS.survivabilityScore {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) : ℝ := Matrix.perronRoot N.survivalMatrix

theorem DiscreteSIRS.survivabilityScore_def {V : Type*} [Fintype V] (N : DiscreteSIRS V) :
    N.survivabilityScore = Matrix.perronRoot N.survivalMatrix := rfl

theorem DiscreteSIRS.survivabilityScore_nonneg {V : Type*} [Fintype V] (N : DiscreteSIRS V) :
    0 ≤ N.survivabilityScore := Matrix.perronRoot_nonneg N.survivalMatrix

/-- On a nonempty vertex set, `N.survivabilityScore` is a real eigenvalue of `N.survivalMatrix`
with a nonzero entrywise nonnegative eigenvector. -/
theorem DiscreteSIRS.exists_nonneg_eigenvector_survivabilityScore
    {V : Type*} [Fintype V] [Nonempty V] (N : DiscreteSIRS V) :
    ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧
      N.survivalMatrix *ᵥ v = N.survivabilityScore • v := by
  obtain ⟨r, hr0, hρ, v, hv_nn, hv_ne, hSv⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg N.survivalMatrix_nonneg
  have hr_eq : N.survivabilityScore = r := by
    rw [survivabilityScore_def, Matrix.perronRoot_def, hρ, ENNReal.toReal_ofReal hr0]
  exact ⟨v, hv_nn, hv_ne, hr_eq ▸ hSv⟩

private theorem pow_le_pow_of_nonneg_matrix {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    ∀ (m : ℕ) (i j : V), 0 ≤ (B ^ m) i j ∧ (A ^ m) i j ≤ (B ^ m) i j
  | 0, i, j => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | m + 1, i, j => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have ih := pow_le_pow_of_nonneg_matrix hA hAB m
    exact ⟨Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l).1 ((hA l j).trans (hAB l j)),
      Finset.sum_le_sum fun l _ ↦ mul_le_mul (ih i l).2 (hAB l j) (hA l j) (ih i l).1⟩

private theorem exists_pow_abs_rowSum_lt_of_perronRoot_lt {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} {θ : ℝ} (hθ : Matrix.perronRoot B < θ) :
    0 < θ ∧ ∃ m > 0, ∀ i : V, ∑ j : V, |(B ^ m) i j| < θ ^ m := by
  have hθ_pos : 0 < θ := lt_of_le_of_lt (Matrix.perronRoot_nonneg B) hθ
  obtain ⟨C₁, hC₁, ρ₁, ⟨hρ₁_pos, hρ₁_lt⟩, hpow⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hθ
  have hlim : Tendsto (fun m : ℕ ↦ (Fintype.card V : ℝ) * C₁ * (ρ₁ / θ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ₁_pos.le hθ_pos.le)
      ((div_lt_one hθ_pos).mpr hρ₁_lt)).const_mul ((Fintype.card V : ℝ) * C₁)
  obtain ⟨M₀, hM₀⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  refine ⟨hθ_pos, M₀ + 1, Nat.succ_pos M₀, fun i ↦ ?_⟩
  have hlt1 : (Fintype.card V : ℝ) * C₁ * (ρ₁ / θ) ^ (M₀ + 1) < 1 := hM₀ (M₀ + 1) (Nat.le_succ M₀)
  rw [div_pow, ← mul_div_assoc] at hlt1
  calc ∑ j : V, |(B ^ (M₀ + 1)) i j|
      ≤ ∑ _j : V, C₁ * ρ₁ ^ (M₀ + 1) := Finset.sum_le_sum fun j _ ↦ hpow (M₀ + 1) i j
    _ = (Fintype.card V : ℝ) * C₁ * ρ₁ ^ (M₀ + 1) := by simp [mul_assoc]
    _ < θ ^ (M₀ + 1) := (div_lt_one (pow_pos hθ_pos (M₀ + 1))).mp hlt1

private theorem perronRoot_mono_of_nonneg {V : Type*} [Fintype V]
    {A B : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    Matrix.perronRoot A ≤ Matrix.perronRoot B := by
  classical
  rcases isEmpty_or_nonempty V with _ | _
  · rw [Matrix.perronRoot_def, Matrix.perronRoot_def,
      spectrum.SpectralRadius.of_subsingleton, spectrum.SpectralRadius.of_subsingleton]
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨hθ_pos, m, hm_pos, hrowB⟩ :=
      exists_pow_abs_rowSum_lt_of_perronRoot_lt (lt_add_of_pos_right (Matrix.perronRoot B) hε)
    have hrowA : ∀ i : V, ∑ j : V, (A ^ m) i j < (Matrix.perronRoot B + ε) ^ m := fun i ↦
      (Finset.sum_le_sum fun j _ ↦ (pow_le_pow_of_nonneg_matrix hA hAB m i j).2.trans
        (le_abs_self _)).trans_lt (hrowB i)
    exact (pow_lt_pow_iff_left₀ (Matrix.perronRoot_nonneg A) hθ_pos.le hm_pos.ne').mp
      (Matrix.perronRoot_lt_of_pow_rowSum_lt hA hm_pos hrowA)

/-- **Warning/vaccination spectral monotonicity**: diverting a fraction `1 - ν_i ≥ 0` of viral
contacts into `Warn Info` never increases the survivability score relative to the underlying
Chakrabarti SIS network (`N.survivabilityScore ≤ N.toChakrabartiSIS.survivabilityScore`). -/
theorem DiscreteSIRS.survivabilityScore_le_toChakrabartiSIS {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) :
    N.survivabilityScore ≤ N.toChakrabartiSIS.survivabilityScore := by
  rw [survivabilityScore_def, ChakrabartiSIS.survivabilityScore_def]
  exact perronRoot_mono_of_nonneg N.survivalMatrix_nonneg N.survivalMatrix_le_toChakrabartiSIS

/-- Monotonicity of `DiscreteSIRS.survivabilityScore` with respect to the infection susceptibility
profile `ν` when the underlying `(r, β, δ, γ)` network is fixed. -/
theorem DiscreteSIRS.survivabilityScore_mono_nu {V : Type*} [Fintype V]
    {N₁ N₂ : DiscreteSIRS V} (hbase : N₁.toChakrabartiSIS = N₂.toChakrabartiSIS)
    (hν : ∀ i, N₁.ν i ≤ N₂.ν i) :
    N₁.survivabilityScore ≤ N₂.survivabilityScore := by
  classical
  rw [survivabilityScore_def, survivabilityScore_def]
  refine perronRoot_mono_of_nonneg N₁.survivalMatrix_nonneg fun i j ↦ ?_
  have hr : N₁.r j = N₂.r j := congrFun (congrArg ChakrabartiSIS.r hbase) j
  have hβ : N₁.β j i = N₂.β j i := congrFun (congrFun (congrArg ChakrabartiSIS.β hbase) j) i
  have hδ : N₁.δ i = N₂.δ i := congrFun (congrArg ChakrabartiSIS.δ hbase) i
  have hγ : N₁.γ i = N₂.γ i := congrFun (congrArg ChakrabartiSIS.γ hbase) i
  by_cases hij : i = j
  · subst hij; simp [hδ]
  · rw [survivalMatrix_apply_of_ne N₁ hij, survivalMatrix_apply_of_ne N₂ hij, hr, hβ, hδ, hγ]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (N₂.r_nonneg j) (N₂.β_nonneg j i))
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hν i) (N₂.γ_nonneg i)) (N₂.gamma_add_delta_pos i).le

/-- When `∀ i, ν_i = 1`, `N.survivabilityScore` equals `N.toChakrabartiSIS.survivabilityScore`. -/
theorem DiscreteSIRS.survivabilityScore_eq_toChakrabartiSIS_of_nu_eq_one {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (hν : ∀ i, N.ν i = 1) :
    N.survivabilityScore = N.toChakrabartiSIS.survivabilityScore := by
  rw [survivabilityScore_def, ChakrabartiSIS.survivabilityScore_def,
    N.survivalMatrix_eq_toChakrabartiSIS_of_nu_eq_one hν]

/-- Expected number of active carriers `\widehat{C}(t) = ∑_i p_i(t)` at discrete step `t`. -/
def DiscreteSIRS.expectedCarriers {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (x₀ : SIRSNodeState V) (t : ℕ) : ℝ := ∑ i : V, (N.orbit x₀ t).p i

theorem DiscreteSIRS.expectedCarriers_def {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (x₀ : SIRSNodeState V) (t : ℕ) :
    N.expectedCarriers x₀ t = ∑ i : V, (N.orbit x₀ t).p i := rfl

@[simp, grind =]
theorem DiscreteSIRS.expectedCarriers_zero {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (x₀ : SIRSNodeState V) :
    N.expectedCarriers x₀ 0 = ∑ i : V, x₀.p i := rfl

@[grind =]
theorem DiscreteSIRS.expectedCarriers_fullCarrierState_zero {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) :
    N.expectedCarriers (SIRSNodeState.fullCarrierState V) 0 = Fintype.card V := by
  simp [expectedCarriers_def]

theorem DiscreteSIRS.expectedCarriers_nonneg_of_isProb {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) {x₀ : SIRSNodeState V} {t : ℕ}
    (ht : (N.orbit x₀ t).IsProb) : 0 ≤ N.expectedCarriers x₀ t :=
  Finset.sum_nonneg fun i _ ↦ ht.p_nonneg i

theorem DiscreteSIRS.expectedCarriers_le_card_of_isProb {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) {x₀ : SIRSNodeState V} {t : ℕ}
    (ht : (N.orbit x₀ t).IsProb) : N.expectedCarriers x₀ t ≤ Fintype.card V := by
  calc ∑ i : V, (N.orbit x₀ t).p i
      ≤ ∑ _i : V, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ ht.p_le_one i
    _ = Fintype.card V := by simp

theorem DiscreteSIRS.expectedCarriers_nonneg {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (hN : N.IsMarkovStep) {x₀ : SIRSNodeState V}
    (hx₀ : x₀.IsProb) (t : ℕ) : 0 ≤ N.expectedCarriers x₀ t :=
  N.expectedCarriers_nonneg_of_isProb (N.orbit_isProb hN hx₀ t)

theorem DiscreteSIRS.expectedCarriers_le_card {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (hN : N.IsMarkovStep) {x₀ : SIRSNodeState V}
    (hx₀ : x₀.IsProb) (t : ℕ) : N.expectedCarriers x₀ t ≤ Fintype.card V :=
  N.expectedCarriers_le_card_of_isProb (N.orbit_isProb hN hx₀ t)

private def sirsOffDiagPerturb {V : Type*} [Fintype V] (N : DiscreteSIRS V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ N.r j * N.β j i

private theorem sirsOffDiagPerturb_nonneg {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (i j : V) : 0 ≤ sirsOffDiagPerturb N i j :=
  mul_nonneg (N.r_nonneg j) (N.β_nonneg j i)

private theorem sirsOffDiagPerturb_diag {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) (i : V) : sirsOffDiagPerturb N i i = 0 := by
  simp [sirsOffDiagPerturb, N.β_diag i]

private theorem eventually_sirs_orbit_p_le_perturbed_mulVec {V : Type*} [Fintype V]
    (N : DiscreteSIRS V) {x₀ : SIRSNodeState V}
    (horbit : ∀ t : ℕ, (N.orbit x₀ t).IsProb)
    (hnode_cond : ∀ i : V, N.δ i + N.γ i < 2 ∨ (N.δ i = 1 ∧ N.IsMarkovStep))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ i : V,
      (N.orbit x₀ (t + 1)).p i ≤
        ((N.survivalMatrix + ε • sirsOffDiagPerturb N) *ᵥ (N.orbit x₀ t).p) i := by
  classical
  have hnode : ∀ i : V, ∃ Ti : ℕ, N.δ i + N.γ i < 2 → ∀ t ≥ Ti,
      (N.orbit x₀ t).q i ≤ N.γ i / (N.γ i + N.δ i) + ε := fun i ↦ by
    by_cases hδγi : N.δ i + N.γ i < 2
    · have habs : |1 - N.δ i - N.γ i| < 1 :=
        abs_lt.mpr ⟨by linarith, by linarith [N.δ_pos i, N.γ_nonneg i]⟩
      set c₀ : ℝ := x₀.p i + x₀.q i + x₀.w i - N.γ i / (N.γ i + N.δ i)
      have hlim : Tendsto (fun t : ℕ ↦ (1 - N.δ i - N.γ i) ^ t * c₀) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const c₀
      obtain ⟨Ti, hTi⟩ := (hlim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
      exact ⟨Ti, fun _ t ht ↦ by
        linarith [N.orbit_up_prob_eq x₀ t i, (horbit t).p_nonneg i, (horbit t).w_nonneg i,
          hTi t ht]⟩
    · exact ⟨0, fun h ↦ absurd h hδγi⟩
  choose T_fn hT_fn using hnode
  refine ⟨Finset.univ.sup T_fn, fun t ht i ↦ ?_⟩
  set x := N.orbit x₀ t
  have hx : x.IsProb := horbit t
  rw [N.orbit_succ]
  rcases hnode_cond i with hδγi | ⟨hδ1, hN⟩
  · have hq_le : x.q i ≤ N.γ i / (N.γ i + N.δ i) + ε :=
      hT_fn i hδγi t ((Finset.le_sup (Finset.mem_univ i)).trans ht)
    have hzeta_nn : 0 ≤ 1 - N.zeta x.p i := sub_nonneg.mpr (N.zeta_le_one hx i)
    have hcoef_nn : 0 ≤ N.ν i * N.γ i / (N.γ i + N.δ i) + ε :=
      add_nonneg (div_nonneg (mul_nonneg (N.ν_nonneg i) (N.γ_nonneg i))
        (N.gamma_add_delta_pos i).le) hε.le
    have hstep_le : (N.step x).p i ≤ x.p i * (1 - N.δ i) +
        (N.ν i * N.γ i / (N.γ i + N.δ i) + ε) * ∑ j : V, N.r j * N.β j i * x.p j := by
      rw [N.step_p]
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hq_le hzeta_nn) (N.ν_nonneg i)
      have h2 : (N.γ i / (N.γ i + N.δ i) + ε) * N.ν i ≤ N.ν i * N.γ i / (N.γ i + N.δ i) + ε := by
        have hε_nu : ε * N.ν i ≤ ε := mul_le_of_le_one_right hε.le (N.ν_le_one i)
        have hid : (N.γ i / (N.γ i + N.δ i) + ε) * N.ν i =
            N.ν i * N.γ i / (N.γ i + N.δ i) + ε * N.ν i := by ring
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 hzeta_nn
      have h4 := mul_le_mul_of_nonneg_left (N.one_sub_zeta_le_sum hx i) hcoef_nn
      linarith
    refine hstep_le.trans_eq ?_
    change x.p i * (1 - N.δ i) +
        (N.ν i * N.γ i / (N.γ i + N.δ i) + ε) * ∑ j : V, N.r j * N.β j i * x.p j =
      ∑ j : V, (N.survivalMatrix i j + ε * sirsOffDiagPerturb N i j) * x.p j
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [N.β_diag i, mul_zero, zero_mul, mul_zero, zero_add, N.survivalMatrix_apply_same i,
      sirsOffDiagPerturb_diag N i, mul_zero, add_zero, mul_comm (x.p i)]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [N.survivalMatrix_apply_of_ne (Finset.ne_of_mem_erase hj).symm]
    simp only [sirsOffDiagPerturb, Matrix.of_apply]; ring
  · have hzeta1 : N.zeta x.p i = 1 :=
      le_antisymm (N.zeta_le_one hx i) (hδ1 ▸ N.delta_le_zeta hN hx i)
    have hp0 : (N.step x).p i = 0 := by simp [hδ1, hzeta1]
    rw [hp0]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (add_nonneg (N.survivalMatrix_nonneg i j)
      (mul_nonneg hε.le (sirsOffDiagPerturb_nonneg N i j))) (hx.p_nonneg j)

private theorem sirs_continuous_pow_add_smul_apply {V : Type*} [Fintype V] [DecidableEq V]
    (A E : Matrix V V ℝ) (k : ℕ) (i j : V) :
    Continuous fun x : ℝ ↦ ((A + x • E) ^ k) i j := by
  induction k generalizing i j with
  | zero => simpa only [pow_zero] using continuous_const
  | succ k ih =>
    have hexp : (fun x : ℝ ↦ ((A + x • E) ^ (k + 1)) i j) =
        fun x : ℝ ↦ ∑ l : V, ((A + x • E) ^ k) i l * (A l j + x * E l j) := by
      ext x; simp [pow_succ, Matrix.mul_apply]
    rw [hexp]
    exact continuous_finsetSum _ fun l _ ↦
      (ih i l).mul (continuous_const.add (continuous_id.mul continuous_const))

private theorem sirs_exists_eps_perronRoot_perturbed_lt {V : Type*} [Fintype V] [Nonempty V]
    {A E : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hE : ∀ i j, 0 ≤ E i j)
    {θ : ℝ} (hθ : Matrix.perronRoot A < θ) :
    ∃ ε : ℝ, 0 < ε ∧ Matrix.perronRoot (A + ε • E) < θ := by
  classical
  obtain ⟨hθ_pos, m, hm_pos, hrowA⟩ := exists_pow_abs_rowSum_lt_of_perronRoot_lt hθ
  have hev : ∀ᶠ x : ℝ in 𝓝 0, ∀ i : V, ∑ j : V, ((A + x • E) ^ m) i j < θ ^ m := by
    rw [eventually_all]
    intro i
    have hcont : Continuous fun x : ℝ ↦ ∑ j : V, ((A + x • E) ^ m) i j :=
      continuous_finsetSum _ fun j _ ↦ sirs_continuous_pow_add_smul_apply A E m i j
    have h0 : (∑ j : V, ((A + (0 : ℝ) • E) ^ m) i j) < θ ^ m := by
      simpa using (Finset.sum_le_sum fun j _ ↦ le_abs_self ((A ^ m) i j)).trans_lt (hrowA i)
    exact hcont.tendsto 0 (gt_mem_nhds h0)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hev
  set ε : ℝ := r₀ / 2
  have hε_pos : 0 < ε := half_pos hr₀_pos
  have hdist : dist ε 0 < r₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hr₀_pos
  have hnn_ε : ∀ i j : V, 0 ≤ (A + ε • E) i j := fun i j ↦
    add_nonneg (hA i j) (mul_nonneg hε_pos.le (hE i j))
  exact ⟨ε, hε_pos, (pow_lt_pow_iff_left₀ (Matrix.perronRoot_nonneg _) hθ_pos.le hm_pos.ne').mp
    (Matrix.perronRoot_lt_of_pow_rowSum_lt hnn_ε hm_pos (hr₀ hdist))⟩

private theorem sirs_fast_extinction_core
    {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (hs : N.survivabilityScore < 1) {x₀ : SIRSNodeState V}
    (horbit : ∀ t : ℕ, (N.orbit x₀ t).IsProb)
    (hnode_cond : ∀ i : V, N.δ i + N.γ i < 2 ∨ (N.δ i = 1 ∧ N.IsMarkovStep)) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ,
      0 ≤ N.expectedCarriers x₀ t ∧ N.expectedCarriers x₀ t ≤ C * ρ ^ t := by
  classical
  rcases isEmpty_or_nonempty V with _ | _
  · refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun t ↦ ?_⟩
    simp only [DiscreteSIRS.expectedCarriers_def, Finset.univ_eq_empty, Finset.sum_empty,
      le_rfl, one_mul, true_and]
    positivity
  · obtain ⟨ε, hε, hperron_lt⟩ := sirs_exists_eps_perronRoot_perturbed_lt
      N.survivalMatrix_nonneg (sirsOffDiagPerturb_nonneg N) hs
    set Sε : Matrix V V ℝ := N.survivalMatrix + ε • sirsOffDiagPerturb N
    have hSε_nn : ∀ i j : V, 0 ≤ Sε i j := fun i j ↦
      add_nonneg (N.survivalMatrix_nonneg i j) (mul_nonneg hε.le (sirsOffDiagPerturb_nonneg N i j))
    obtain ⟨T, hT⟩ := eventually_sirs_orbit_p_le_perturbed_mulVec N horbit hnode_cond hε
    have hiter : ∀ k : ℕ, ∀ i : V,
        (N.orbit x₀ (T + k)).p i ≤ ((Sε ^ k) *ᵥ (N.orbit x₀ T).p) i := fun k ↦ by
      induction k with
      | zero => intro i; simp
      | succ k ih =>
        intro i
        have hstep := hT (T + k) (Nat.le_add_right T k) i
        rw [← Nat.add_assoc]
        refine hstep.trans ?_
        have hmul : (Sε *ᵥ (N.orbit x₀ (T + k)).p) i ≤
            (Sε *ᵥ ((Sε ^ k) *ᵥ (N.orbit x₀ T).p)) i :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (hSε_nn i j)
        simpa only [Matrix.mulVec_mulVec, pow_succ'] using hmul
    obtain ⟨C₂, _, ρ, ⟨hρ_pos, hρ_lt⟩, hSε_pow⟩ :=
      Matrix.exists_norm_pow_le_of_perronRoot_lt hperron_lt
    have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hρT_pos : 0 < ρ ^ T := pow_pos hρ_pos T
    set C_tail : ℝ := ((Fintype.card V : ℝ) ^ 2 * C₂) / ρ ^ T
    set C_init : ℝ := (Fintype.card V : ℝ) / ρ ^ T
    set C : ℝ := max C_tail C_init
    refine ⟨C, lt_of_lt_of_le (div_pos hcard_pos hρT_pos) (le_max_right _ _), ρ,
      ⟨hρ_pos, hρ_lt⟩, fun t ↦ ⟨N.expectedCarriers_nonneg_of_isProb (horbit t), ?_⟩⟩
    by_cases ht : t ≤ T
    · calc N.expectedCarriers x₀ t
          ≤ Fintype.card V := N.expectedCarriers_le_card_of_isProb (horbit t)
        _ = C_init * ρ ^ T := by simp [C_init, div_mul_cancel₀ _ hρT_pos.ne']
        _ ≤ C_init * ρ ^ t := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hρ_pos.le hρ_lt.le ht) (div_pos hcard_pos hρT_pos).le
        _ ≤ C * ρ ^ t := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ_pos.le t)
    · push Not at ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht.le
      have hnode_k : ∀ i : V, (N.orbit x₀ (T + k)).p i ≤ (Fintype.card V : ℝ) * C₂ * ρ ^ k :=
        fun i ↦ by
          calc (N.orbit x₀ (T + k)).p i
              ≤ ∑ j : V, (Sε ^ k) i j * (N.orbit x₀ T).p j := hiter k i
            _ ≤ ∑ j : V, |(Sε ^ k) i j| * 1 := Finset.sum_le_sum fun j _ ↦
                mul_le_mul (le_abs_self _) ((horbit T).p_le_one j)
                  ((horbit T).p_nonneg j) (abs_nonneg _)
            _ ≤ ∑ _j : V, C₂ * ρ ^ k := Finset.sum_le_sum fun j _ ↦ by
                simpa only [mul_one] using hSε_pow k i j
            _ = (Fintype.card V : ℝ) * C₂ * ρ ^ k := by simp [mul_assoc]
      calc N.expectedCarriers x₀ (T + k)
          ≤ ∑ _i : V, (Fintype.card V : ℝ) * C₂ * ρ ^ k := Finset.sum_le_sum fun i _ ↦ hnode_k i
        _ = ((Fintype.card V : ℝ) ^ 2 * C₂) * ρ ^ k := by simp [sq, mul_assoc]
        _ = C_tail * ρ ^ (T + k) := by simp only [C_tail, pow_add]; field_simp [hρT_pos.ne']
        _ ≤ C * ρ ^ (T + k) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ_pos.le (T + k))

/-- **Trajectory-level SIRS exponential fast extinction**: if `∀ i, N.δ i + N.γ i < 2` and
`N.survivabilityScore < 1`, then along every trajectory `t ↦ N.orbit x₀ t` remaining in the 4-state
node probability simplex, `N.expectedCarriers x₀ t` decays exponentially to `0`. -/
theorem DiscreteSIRS.fast_extinction_of_orbit_isProb
    {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (hδγ : ∀ i, N.δ i + N.γ i < 2) (hs : N.survivabilityScore < 1)
    {x₀ : SIRSNodeState V} (horbit : ∀ t : ℕ, (N.orbit x₀ t).IsProb) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ,
      0 ≤ N.expectedCarriers x₀ t ∧ N.expectedCarriers x₀ t ≤ C * ρ ^ t :=
  sirs_fast_extinction_core N hs horbit fun i ↦ Or.inl (hδγ i)

/-- Under `∀ i, N.δ i + N.γ i < 2` and `N.survivabilityScore < 1`, the expected number of carriers
converges to `0` as `t → ∞` along every 4-state probability trajectory `N.orbit x₀`. -/
theorem DiscreteSIRS.tendsto_expectedCarriers_atTop_zero_of_orbit_isProb
    {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (hδγ : ∀ i, N.δ i + N.γ i < 2) (hs : N.survivabilityScore < 1)
    {x₀ : SIRSNodeState V} (horbit : ∀ t : ℕ, (N.orbit x₀ t).IsProb) :
    Tendsto (N.expectedCarriers x₀) atTop (𝓝 0) := by
  obtain ⟨C, _, ρ, ⟨hρ0, hρ1⟩, hbound⟩ := N.fast_extinction_of_orbit_isProb hδγ hs horbit
  have hupper : Tendsto (fun t : ℕ ↦ C * ρ ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun t ↦ (hbound t).1) (fun t ↦ (hbound t).2)

/-- **Global Markov SIRS exponential fast extinction**: under `N.IsMarkovStep`, if the SIRS
survivability score satisfies `N.survivabilityScore < 1`, then for every initial 4-state probability
distribution `x₀`, `N.expectedCarriers x₀ t` decays exponentially to `0`. -/
theorem DiscreteSIRS.fast_extinction_of_survivabilityScore_lt_one
    {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (hN : N.IsMarkovStep) (hs : N.survivabilityScore < 1)
    {x₀ : SIRSNodeState V} (hx₀ : x₀.IsProb) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ,
      0 ≤ N.expectedCarriers x₀ t ∧ N.expectedCarriers x₀ t ≤ C * ρ ^ t := by
  refine sirs_fast_extinction_core N hs (N.orbit_isProb hN hx₀) fun i ↦ ?_
  by_cases hδ1 : N.δ i = 1
  · exact Or.inr ⟨hδ1, hN⟩
  · exact Or.inl (by linarith [lt_of_le_of_ne (N.δ_le_one i) hδ1, N.γ_le_one i])

/-- Under `N.IsMarkovStep` and `N.survivabilityScore < 1`, the expected number of carriers converges
to `0` as `t → ∞` for every initial 4-state probability distribution `x₀`. -/
theorem DiscreteSIRS.tendsto_expectedCarriers_atTop_zero
    {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (hN : N.IsMarkovStep) (hs : N.survivabilityScore < 1)
    {x₀ : SIRSNodeState V} (hx₀ : x₀.IsProb) :
    Tendsto (N.expectedCarriers x₀) atTop (𝓝 0) := by
  obtain ⟨C, _, ρ, ⟨hρ0, hρ1⟩, hbound⟩ := N.fast_extinction_of_survivabilityScore_lt_one hN hs hx₀
  have hupper : Tendsto (fun t : ℕ ↦ C * ρ ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun t ↦ (hbound t).1) (fun t ↦ (hbound t).2)

/-- Whenever the underlying Chakrabarti SIS survivability score satisfies
`N.toChakrabartiSIS.survivabilityScore < 1`, warning/vaccination preserves subcriticality and yields
global exponential fast extinction under `N.IsMarkovStep`. -/
theorem DiscreteSIRS.fast_extinction_of_sis_survivabilityScore_lt_one
    {V : Type*} [Fintype V] (N : DiscreteSIRS V)
    (hN : N.IsMarkovStep) (hs_sis : N.toChakrabartiSIS.survivabilityScore < 1)
    {x₀ : SIRSNodeState V} (hx₀ : x₀.IsProb) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ,
      0 ≤ N.expectedCarriers x₀ t ∧ N.expectedCarriers x₀ t ≤ C * ρ ^ t :=
  N.fast_extinction_of_survivabilityScore_lt_one hN
    (N.survivabilityScore_le_toChakrabartiSIS.trans_lt hs_sis) hx₀

/-! ### 4. Homogeneous Simple-Graph SIRS Specialization and 9-Node Lattice-4 Isolation Witness -/

/-- Homogeneous discrete SIRS model on a finite simple graph `G` with constant broadcast probability
`r`, failure probability `δ`, recovery probability `γ`, infection susceptibility `ν`, immunity
waning rate `χ`, and binary symmetric link matrix `B = G.adjMatrix ℝ`. -/
noncomputable def homogeneousDiscreteSIRS {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r δ γ ν χ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) : DiscreteSIRS V where
  toChakrabartiSIS := homogeneousChakrabartiSIS G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1
  ν _ := ν
  χ _ := χ
  ν_nonneg _ := hν0
  ν_le_one _ := hν1
  χ_nonneg _ := hχ0
  χ_le_one _ := hχ1

section Homogeneous

variable {V : Type*} [Fintype V]

@[simp, grind =]
theorem homogeneousDiscreteSIRS_toChakrabartiSIS (G : SimpleGraph V) (r δ γ ν χ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    (homogeneousDiscreteSIRS G r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1 hν0 hν1 hχ0 hχ1).toChakrabartiSIS =
      homogeneousChakrabartiSIS G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1 := rfl

theorem homogeneousDiscreteSIRS_r (G : SimpleGraph V) (r δ γ ν χ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (i : V) :
    (homogeneousDiscreteSIRS G r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1 hν0 hν1 hχ0 hχ1).r i = r :=
  homogeneousChakrabartiSIS_r G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1 i

theorem homogeneousDiscreteSIRS_δ (G : SimpleGraph V) (r δ γ ν χ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (i : V) :
    (homogeneousDiscreteSIRS G r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1 hν0 hν1 hχ0 hχ1).δ i = δ :=
  homogeneousChakrabartiSIS_δ G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1 i

theorem homogeneousDiscreteSIRS_γ (G : SimpleGraph V) (r δ γ ν χ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (i : V) :
    (homogeneousDiscreteSIRS G r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1 hν0 hν1 hχ0 hχ1).γ i = γ :=
  homogeneousChakrabartiSIS_γ G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1 i

theorem homogeneousDiscreteSIRS_β (G : SimpleGraph V) [DecidableRel G.Adj] (r δ γ ν χ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (i j : V) :
    (homogeneousDiscreteSIRS G r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1 hν0 hν1 hχ0 hχ1).β i j =
      G.adjMatrix ℝ i j :=
  homogeneousChakrabartiSIS_β G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1 i j

@[simp, grind =]
theorem homogeneousDiscreteSIRS_ν (G : SimpleGraph V) (r δ γ ν χ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (i : V) :
    (homogeneousDiscreteSIRS G r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1 hν0 hν1 hχ0 hχ1).ν i = ν := rfl

@[simp, grind =]
theorem homogeneousDiscreteSIRS_χ (G : SimpleGraph V) (r δ γ ν χ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (i : V) :
    (homogeneousDiscreteSIRS G r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1 hν0 hν1 hχ0 hχ1).χ i = χ := rfl

/-- Degree-based characterization of `DiscreteSIRS.IsMarkovStep` for the homogeneous SIRS model on
a finite simple graph `G`: `IsMarkovStep` holds if and only if
`δ ≤ (1 - r) ^ (G.neighborSet i).ncard` and `χ + δ ≤ 1` at every vertex `i : V`. -/
theorem isMarkovStep_homogeneousDiscreteSIRS_iff (G : SimpleGraph V) (r δ γ ν χ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    (homogeneousDiscreteSIRS G r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1 hν0 hν1 hχ0 hχ1).IsMarkovStep ↔
      ∀ i : V, δ ≤ (1 - r) ^ (G.neighborSet i).ncard ∧ χ + δ ≤ 1 := by
  rw [DiscreteSIRS.isMarkovStep_iff, homogeneousDiscreteSIRS_toChakrabartiSIS,
    isMarkovStep_homogeneousChakrabartiSIS_iff]
  simp only [homogeneousDiscreteSIRS_χ, homogeneousChakrabartiSIS_δ, forall_and]

/-- Subgraph monotonicity of `IsMarkovStep`: deleting edges (`H ≤ G`) preserves Markov simplex
invariance for the homogeneous SIRS model. -/
theorem isMarkovStep_homogeneousDiscreteSIRS_of_le {H G : SimpleGraph V} (hHG : H ≤ G)
    (r δ γ ν χ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (hG : (homogeneousDiscreteSIRS G r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1
      hν0 hν1 hχ0 hχ1).IsMarkovStep) :
    (homogeneousDiscreteSIRS H r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1
      hν0 hν1 hχ0 hχ1).IsMarkovStep := by
  rw [isMarkovStep_homogeneousDiscreteSIRS_iff] at hG ⊢
  intro i
  obtain ⟨hstayG, hχδ⟩ := hG i
  exact ⟨hstayG.trans (pow_le_pow_of_le_one (sub_nonneg.mpr hr1) (sub_le_self 1 hr0)
    (Set.ncard_le_ncard (fun _ hj ↦ hHG hj) (Set.toFinite _))), hχδ⟩

/-- Decomposition `S = (1 - δ) I + (ν r γ / (γ + δ)) A_G` of the homogeneous SIRS survival matrix.
-/
theorem survivalMatrix_homogeneousDiscreteSIRS [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r δ γ ν χ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    (homogeneousDiscreteSIRS G r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1
      hν0 hν1 hχ0 hχ1).survivalMatrix =
      (1 - δ) • (1 : Matrix V V ℝ) + (ν * r * γ / (γ + δ)) • G.adjMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [SimpleGraph.adjMatrix_apply]
  · rw [DiscreteSIRS.survivalMatrix_apply_of_ne _ hij, homogeneousDiscreteSIRS_β]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
      mul_zero, zero_add, homogeneousDiscreteSIRS_r, homogeneousDiscreteSIRS_γ,
      homogeneousDiscreteSIRS_δ, homogeneousDiscreteSIRS_ν, SimpleGraph.adjMatrix_apply,
      G.adj_comm j i]
    ring

/-- Exact spectral survivability identity for the homogeneous discrete SIRS model on any nonempty
finite simple graph: `s = (1 - δ) + (ν r γ / (γ + δ)) λ_{1,B}`. -/
theorem survivabilityScore_homogeneousDiscreteSIRS [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r δ γ ν χ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    (homogeneousDiscreteSIRS G r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1
      hν0 hν1 hχ0 hχ1).survivabilityScore =
      (1 - δ) + (ν * r * γ / (γ + δ)) * G.adjSpectralRadius := by
  classical
  have hνr0 : 0 ≤ ν * r := mul_nonneg hν0 hr0
  have hνr1 : ν * r ≤ 1 := (mul_le_of_le_one_right hν0 hr1).trans hν1
  set N := homogeneousDiscreteSIRS G r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1 hν0 hν1 hχ0 hχ1
  set M := homogeneousChakrabartiSIS G (ν * r) δ γ hνr0 hνr1 hδ0 hδ1 hγ0 hγ1
  have hS : N.survivalMatrix = M.survivalMatrix := by
    rw [survivalMatrix_homogeneousDiscreteSIRS, survivalMatrix_homogeneousChakrabartiSIS]
  rw [DiscreteSIRS.survivabilityScore_def, hS, ← ChakrabartiSIS.survivabilityScore_def,
    survivabilityScore_homogeneousChakrabartiSIS]

/-- Exact subcriticality equivalence for the homogeneous discrete SIRS model on any nonempty finite
simple graph: `s < 1 ↔ (ν r γ / (δ (γ + δ))) λ_{1,B} < 1`. -/
theorem survivabilityScore_homogeneousDiscreteSIRS_lt_one_iff [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r δ γ ν χ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    (homogeneousDiscreteSIRS G r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1
      hν0 hν1 hχ0 hχ1).survivabilityScore < 1 ↔
      (ν * r * γ / (δ * (γ + δ))) * G.adjSpectralRadius < 1 := by
  rw [survivabilityScore_homogeneousDiscreteSIRS]
  have hγδ_pos : 0 < γ + δ := add_pos_of_nonneg_of_pos hγ0 hδ0
  have h1 : (1 - δ) + (ν * r * γ / (γ + δ)) * G.adjSpectralRadius < 1 ↔
      ν * r * γ * G.adjSpectralRadius < δ * (γ + δ) := by
    rw [div_mul_eq_mul_div]
    exact ⟨fun h ↦ (div_lt_iff₀ hγδ_pos).mp (by linarith),
      fun h ↦ by linarith [(div_lt_iff₀ hγδ_pos).mpr h]⟩
  have h2 : (ν * r * γ / (δ * (γ + δ))) * G.adjSpectralRadius < 1 ↔
      ν * r * γ * G.adjSpectralRadius < δ * (γ + δ) := by
    rw [div_mul_eq_mul_div, div_lt_one (mul_pos hδ0 hγδ_pos)]
  exact h1.trans h2.symm

/-- Global exponential fast extinction for the homogeneous discrete SIRS model under the Markov stay
bounds and the exact spectral threshold `(ν r γ / (δ (γ + δ))) λ_{1,B} < 1`. -/
theorem homogeneous_sirs_fast_extinction_of_threshold_lt_one [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r δ γ ν χ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (hstay : ∀ i : V, δ ≤ (1 - r) ^ (G.neighborSet i).ncard ∧ χ + δ ≤ 1)
    (hthr : (ν * r * γ / (δ * (γ + δ))) * G.adjSpectralRadius < 1)
    {x₀ : SIRSNodeState V} (hx₀ : x₀.IsProb) :
    let N := homogeneousDiscreteSIRS G r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1 hν0 hν1 hχ0 hχ1
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ,
      0 ≤ N.expectedCarriers x₀ t ∧ N.expectedCarriers x₀ t ≤ C * ρ ^ t :=
  DiscreteSIRS.fast_extinction_of_survivabilityScore_lt_one _
    ((isMarkovStep_homogeneousDiscreteSIRS_iff G r δ γ ν χ hr0 hr1 hδ0 hδ1
      hγ0 hγ1 hν0 hν1 hχ0 hχ1).mpr hstay)
    ((survivabilityScore_homogeneousDiscreteSIRS_lt_one_iff G r δ γ ν χ hr0 hr1 hδ0 hδ1
      hγ0 hγ1 hν0 hν1 hχ0 hχ1).mpr hthr) hx₀

/-- Complete warning/vaccine eradication (`ν = 0`): on any nonempty finite simple graph `G`, the
homogeneous SIRS survivability score reduces to `1 - δ` independent of network topology. -/
theorem survivabilityScore_homogeneousDiscreteSIRS_zero_nu [Nonempty V] (G : SimpleGraph V)
    (r δ γ χ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    (homogeneousDiscreteSIRS G r δ γ 0 χ hr0 hr1 hδ0 hδ1 hγ0 hγ1
      le_rfl zero_le_one hχ0 hχ1).survivabilityScore = 1 - δ := by
  classical
  rw [survivabilityScore_homogeneousDiscreteSIRS]; simp

/-- Complete warning/vaccine eradication (`ν = 0`) is strictly subcritical (`s = 1 - δ < 1`) on
every nonempty finite simple graph `G`. -/
theorem survivabilityScore_homogeneousDiscreteSIRS_zero_nu_lt_one [Nonempty V] (G : SimpleGraph V)
    (r δ γ χ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    (homogeneousDiscreteSIRS G r δ γ 0 χ hr0 hr1 hδ0 hδ1 hγ0 hγ1
      le_rfl zero_le_one hχ0 hχ1).survivabilityScore < 1 := by
  rw [survivabilityScore_homogeneousDiscreteSIRS_zero_nu]; linarith

/-- Subgraph monotonicity of the homogeneous SIRS survivability score: isolating edges (`H ≤ G`)
monotonically decreases or preserves the survivability score. -/
theorem survivabilityScore_homogeneousDiscreteSIRS_mono {H G : SimpleGraph V} (hHG : H ≤ G)
    (r δ γ ν χ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    (homogeneousDiscreteSIRS H r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1
      hν0 hν1 hχ0 hχ1).survivabilityScore ≤
      (homogeneousDiscreteSIRS G r δ γ ν χ hr0 hr1 hδ0 hδ1 hγ0 hγ1
        hν0 hν1 hχ0 hχ1).survivabilityScore := by
  classical
  rcases isEmpty_or_nonempty V with _ | _
  · rw [DiscreteSIRS.survivabilityScore_def, DiscreteSIRS.survivabilityScore_def,
      Matrix.perronRoot_def, Matrix.perronRoot_def,
      spectrum.SpectralRadius.of_subsingleton, spectrum.SpectralRadius.of_subsingleton]
  · rw [survivabilityScore_homogeneousDiscreteSIRS, survivabilityScore_homogeneousDiscreteSIRS]
    have hc : 0 ≤ ν * r * γ / (γ + δ) :=
      div_nonneg (mul_nonneg (mul_nonneg hν0 hr0) hγ0) (add_pos_of_nonneg_of_pos hγ0 hδ0).le
    linarith [mul_le_mul_of_nonneg_left (SimpleGraph.adjSpectralRadius_mono hHG) hc]

/-- Strict subgraph monotonicity of the homogeneous SIRS survivability score: removing at least one
edge (`H < G`) from a connected graph `G` strictly reduces `survivabilityScore` whenever
`0 < ν`, `0 < r`, and `0 < γ`. -/
theorem survivabilityScore_homogeneousDiscreteSIRS_lt_of_lt {H G : SimpleGraph V}
    (hG : G.Connected) (hHG : H < G) (r δ γ ν χ : ℝ)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    (homogeneousDiscreteSIRS H r δ γ ν χ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1
      hν0.le hν1 hχ0 hχ1).survivabilityScore <
      (homogeneousDiscreteSIRS G r δ γ ν χ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1
        hν0.le hν1 hχ0 hχ1).survivabilityScore := by
  classical
  have : Nonempty V := hG.nonempty
  rw [survivabilityScore_homogeneousDiscreteSIRS, survivabilityScore_homogeneousDiscreteSIRS]
  have hc : 0 < ν * r * γ / (γ + δ) :=
    div_pos (mul_pos (mul_pos hν0 hr0) hγ0) (add_pos hγ0 hδ0)
  linarith [mul_lt_mul_of_pos_left (hG.adjSpectralRadius_lt_of_lt_right hHG) hc]

end Homogeneous

/-- Concrete 9-node homogeneous SIRS model on the complete graph `K_9` over `ZMod 3 × ZMod 3` with
`r = 1 / 10`, `δ = 2 / 5`, `γ = 3 / 5`, `ν = 9 / 10`, and `χ = 1 / 2`. -/
noncomputable def k9IsolationSIRS : DiscreteSIRS (ZMod 3 × ZMod 3) :=
  homogeneousDiscreteSIRS (⊤ : SimpleGraph (ZMod 3 × ZMod 3))
    (1 / 10) (2 / 5) (3 / 5) (9 / 10) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete 9-node homogeneous SIRS model on the 2D discrete Lattice-4 torus `torusLattice4 3 3`
with identical epidemic parameters `r = 1 / 10`, `δ = 2 / 5`, `γ = 3 / 5`, `ν = 9 / 10`, and
`χ = 1 / 2`. -/
noncomputable def torus3x3IsolationSIRS : DiscreteSIRS (ZMod 3 × ZMod 3) :=
  homogeneousDiscreteSIRS (torusLattice4 3 3)
    (1 / 10) (2 / 5) (3 / 5) (9 / 10) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem torusLattice4_three_lt_top :
    torusLattice4 3 3 < (⊤ : SimpleGraph (ZMod 3 × ZMod 3)) := by
  refine lt_of_le_of_ne le_top fun heq ↦ ?_
  have hadj : (⊤ : SimpleGraph (ZMod 3 × ZMod 3)).Adj (0, 0) (1, 1) := by decide
  rw [← heq, torusLattice4_adj] at hadj
  rcases hadj with ⟨-, ⟨-, h2⟩ | ⟨h1, -⟩⟩
  · exact absurd h2 (by decide)
  · exact absurd h1 (by decide)

/-- `IsMarkovStep` holds on the dense 9-node complete graph `K_9` (`2 / 5 ≤ (9 / 10) ^ 8` and
`1 / 2 + 2 / 5 ≤ 1`). -/
theorem isMarkovStep_k9IsolationSIRS : k9IsolationSIRS.IsMarkovStep := by
  rw [k9IsolationSIRS, isMarkovStep_homogeneousDiscreteSIRS_iff]
  intro i
  rw [(⊤ : SimpleGraph (ZMod 3 × ZMod 3)).ncard_neighborSet i]
  have hdeg : (⊤ : SimpleGraph (ZMod 3 × ZMod 3)).degree i = 8 := by
    rw [((⊤ : SimpleGraph (ZMod 3 × ZMod 3)).degree_eq_card_sub_one i).mpr
      fun _ h ↦ (SimpleGraph.top_adj i _).mpr h]
    decide
  rw [hdeg]; norm_num

/-- `IsMarkovStep` holds on the isolated 4-regular torus `torusLattice4 3 3`. -/
theorem isMarkovStep_torus3x3IsolationSIRS : torus3x3IsolationSIRS.IsMarkovStep :=
  isMarkovStep_homogeneousDiscreteSIRS_of_le le_top
    (1 / 10) (2 / 5) (3 / 5) (9 / 10) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    isMarkovStep_k9IsolationSIRS

/-- On `K_9` (`adjSpectralRadius = 8`), `k9IsolationSIRS` has strictly supercritical survivability
score `129 / 125 > 1`. -/
theorem survivabilityScore_k9IsolationSIRS :
    k9IsolationSIRS.survivabilityScore = 129 / 125 := by
  have hcard : Fintype.card (ZMod 3 × ZMod 3) = 9 := by decide
  rw [k9IsolationSIRS, survivabilityScore_homogeneousDiscreteSIRS,
    SimpleGraph.adjSpectralRadius_top, hcard]
  norm_num

/-- On `torusLattice4 3 3` (`adjSpectralRadius = 4`), `torus3x3IsolationSIRS` has strictly
subcritical survivability score `102 / 125 < 1`. -/
theorem survivabilityScore_torus3x3IsolationSIRS :
    torus3x3IsolationSIRS.survivabilityScore = 102 / 125 := by
  rw [torus3x3IsolationSIRS, survivabilityScore_homogeneousDiscreteSIRS,
    adjSpectralRadius_torusLattice4 (by decide) (by decide)]
  norm_num

/-- **9-node supercritical-to-subcritical Lattice-4 isolation theorem**: on `ZMod 3 × ZMod 3` with
fixed Markov SIRS parameters `r = 1 / 10`, `δ = 2 / 5`, `γ = 3 / 5`, `ν = 9 / 10`, `χ = 1 / 2`,
isolating edges of the supercritical complete network `K_9` (`survivabilityScore = 129 / 125 > 1`)
down to the connected 4-regular Lattice-4 subgraph `torusLattice4 3 3` reduces the survivability
score to `102 / 125 < 1` while preserving `IsMarkovStep`, guaranteeing global exponential fast
extinction for every initial 4-state probability distribution. -/
theorem k9_to_torusLattice4_sirs_isolation_extinction :
    torusLattice4 3 3 ≤ (⊤ : SimpleGraph (ZMod 3 × ZMod 3)) ∧
      IsLattice4Graph (torusLattice4 3 3) ∧
      k9IsolationSIRS.IsMarkovStep ∧
      torus3x3IsolationSIRS.IsMarkovStep ∧
      k9IsolationSIRS.survivabilityScore = 129 / 125 ∧
      1 < k9IsolationSIRS.survivabilityScore ∧
      torus3x3IsolationSIRS.survivabilityScore = 102 / 125 ∧
      torus3x3IsolationSIRS.survivabilityScore < 1 ∧
      ∀ x₀ : SIRSNodeState (ZMod 3 × ZMod 3), x₀.IsProb →
        ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ,
          0 ≤ torus3x3IsolationSIRS.expectedCarriers x₀ t ∧
            torus3x3IsolationSIRS.expectedCarriers x₀ t ≤ C * ρ ^ t := by
  have hs_k9 := survivabilityScore_k9IsolationSIRS
  have hs_tor := survivabilityScore_torus3x3IsolationSIRS
  have hs_tor_lt : torus3x3IsolationSIRS.survivabilityScore < 1 := by rw [hs_tor]; norm_num
  refine ⟨le_top, isLattice4Graph_torusLattice4 (by decide) (by decide),
    isMarkovStep_k9IsolationSIRS, isMarkovStep_torus3x3IsolationSIRS,
    hs_k9, by rw [hs_k9]; norm_num, hs_tor, hs_tor_lt, fun x₀ hx₀ ↦
      torus3x3IsolationSIRS.fast_extinction_of_survivabilityScore_lt_one
        isMarkovStep_torus3x3IsolationSIRS hs_tor_lt hx₀⟩

end Papers.arxiv_2101_00526
