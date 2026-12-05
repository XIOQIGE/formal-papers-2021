module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GlobalOptimization.ParticleSwarm
public import Papers.arxiv_2103_08871.SystemModel.Channel

/-!
# Shared Definitions for RIS Phase-Shift Optimization and Adaptive PSO

This module gathers the core sets, fitness function, projection/clamping maps, and adaptive
inertia state shared across `Papers.arxiv_2103_08871.PhaseOptimization.*`
(`arXiv:2103.08871v2`, Section IV, Eq. (24), Algorithms 1 & 2, and Section V PSO settings).

## Main declarations

* `Papers.arxiv_2103_08871.continuousPhaseSet`,
  `Papers.arxiv_2103_08871.halfOpenPhaseSet`,
  `Papers.arxiv_2103_08871.discretePhasePoints`,
  `Papers.arxiv_2103_08871.discretePhaseSet`.
* `Papers.arxiv_2103_08871.psoFitness`.
* `Papers.arxiv_2103_08871.AdaptiveInertiaRule`,
  `Papers.arxiv_2103_08871.adjustAdaptiveInertia`,
  `Papers.arxiv_2103_08871.clampedAdaptiveInertia`.
* `Papers.arxiv_2103_08871.risContinuousBox`,
  `Papers.arxiv_2103_08871.boxProjectPhase`,
  `Papers.arxiv_2103_08871.clampVelocity`,
  `Papers.arxiv_2103_08871.paperMaxVelocity`,
  `Papers.arxiv_2103_08871.paperSwarmCoeffs`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open PaperLib

/-! ### Continuous and Discrete RIS Phase-Shift Feasible Sets -/

/-- Continuous RIS phase-shift feasible set `[0, 2π]^N`. -/
def continuousPhaseSet (N : ℕ) : Set (Fin N → ℝ) :=
  {θ | ∀ n : Fin N, θ n ∈ Set.Icc 0 (2 * Real.pi)}

/-- Half-open RIS phase-shift feasible set `[0, 2π)^N`. -/
def halfOpenPhaseSet (N : ℕ) : Set (Fin N → ℝ) :=
  {θ | ∀ n : Fin N, θ n ∈ Set.Ico 0 (2 * Real.pi)}

/-- `B`-bit uniform discrete phase constellation `{2π m / 2^B | 0 ≤ m < 2^B}` in `[0, 2π)`,
reusing `InformationTheory.quantizedPhaseSet`. -/
def discretePhasePoints (B : ℕ) : Finset ℝ :=
  InformationTheory.quantizedPhaseSet B

/-- Discrete `B`-bit RIS phase-shift feasible set. -/
def discretePhaseSet (N B : ℕ) : Set (Fin N → ℝ) :=
  {θ | ∀ n : Fin N, θ n ∈ discretePhasePoints B}

/-- Defining equation for `discretePhasePoints`. -/
theorem discretePhasePoints_def (B : ℕ) :
    discretePhasePoints B = InformationTheory.quantizedPhaseSet B := by
  rfl

/-- Membership characterization for `continuousPhaseSet`. -/
@[simp, grind =]
lemma mem_continuousPhaseSet_iff {N : ℕ} {θ : Fin N → ℝ} :
    θ ∈ continuousPhaseSet N ↔ ∀ n : Fin N, θ n ∈ Set.Icc 0 (2 * Real.pi) := by
  rfl

/-- Membership characterization for `halfOpenPhaseSet`. -/
@[simp, grind =]
lemma mem_halfOpenPhaseSet_iff {N : ℕ} {θ : Fin N → ℝ} :
    θ ∈ halfOpenPhaseSet N ↔ ∀ n : Fin N, θ n ∈ Set.Ico 0 (2 * Real.pi) := by
  rfl

/-- Membership characterization for `discretePhaseSet`. -/
@[simp, grind =]
lemma mem_discretePhaseSet_iff {N B : ℕ} {θ : Fin N → ℝ} :
    θ ∈ discretePhaseSet N B ↔ ∀ n : Fin N, θ n ∈ discretePhasePoints B := by
  rfl

/-- Membership characterization for `discretePhasePoints`. -/
lemma mem_discretePhasePoints_iff {B : ℕ} {φ : ℝ} :
    φ ∈ discretePhasePoints B ↔
      ∃ m : ℕ, m < 2 ^ B ∧ (2 * Real.pi * (m : ℝ)) / (2 ^ B : ℝ) = φ := by
  rw [discretePhasePoints_def, InformationTheory.quantizedPhaseSet_def, Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, Finset.mem_range.mp hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, Finset.mem_range.mpr hm, rfl⟩

/-! ### PSO Fitness Function -/

/-- PSO minimization fitness function `R'(θ) = -R_sum(θ)`. -/
def psoFitness {N : ℕ} (R_sum : (Fin N → ℝ) → ℝ) (θ : Fin N → ℝ) : ℝ :=
  -R_sum θ

/-- Definitional unfolding of `psoFitness`. -/
theorem psoFitness_def {N : ℕ} (R_sum : (Fin N → ℝ) → ℝ) (θ : Fin N → ℝ) :
    psoFitness R_sum θ = -R_sum θ := by
  rfl

/-- Pointwise evaluation of `psoFitness`. -/
@[simp, grind =]
lemma psoFitness_apply {N : ℕ} (R_sum : (Fin N → ℝ) → ℝ) (θ : Fin N → ℝ) :
    psoFitness R_sum θ = -R_sum θ := by
  rfl

/-! ### Adaptive Inertia Weight Schedule -/

/-- State of the adaptive inertia weight schedule, pairing inertia weight `ω` with stagnation
counter `c`. -/
@[ext]
structure AdaptiveInertiaRule where
  /-- Current inertia weight `ω`. -/
  ω : ℝ
  /-- Stagnation counter `c`. -/
  c : ℕ

/-- Unclamped adaptive inertia weight and stagnation counter update (Algorithm 2, `alg:AAP` in
`arXiv:2103.08871v2`). -/
def adjustAdaptiveInertia (improved : Bool) (st : AdaptiveInertiaRule) :
    AdaptiveInertiaRule :=
  match improved with
  | false => { ω := st.ω, c := st.c + 1 }
  | true =>
    let c' := st.c - 1
    let ω' := if c' < 2 then 2 * st.ω else if 5 < c' then st.ω / 2 else st.ω
    { ω := ω', c := c' }

/-- Box-clamped adaptive inertia weight and stagnation counter update restricting `ω` to
`[ω_min, ω_max]`. -/
def clampedAdaptiveInertia (ω_min ω_max : ℝ) (improved : Bool) (st : AdaptiveInertiaRule) :
    AdaptiveInertiaRule :=
  let st' := adjustAdaptiveInertia improved st
  { st' with ω := max ω_min (min ω_max st'.ω) }

/-- When no strict global-best improvement occurs (`improved = false`), `c` increments and `ω`
remains unchanged. -/
@[simp, grind =]
theorem adjustAdaptiveInertia_false (st : AdaptiveInertiaRule) :
    adjustAdaptiveInertia false st = { ω := st.ω, c := st.c + 1 } := by
  rfl

/-- When strict global-best improvement occurs (`improved = true`), `c` updates to `st.c - 1`. -/
@[simp]
theorem adjustAdaptiveInertia_true_c (st : AdaptiveInertiaRule) :
    (adjustAdaptiveInertia true st).c = st.c - 1 := by
  rfl

/-- When `improved = true` and `st.c - 1 < 2`, `ω` doubles to `2 * st.ω`. -/
theorem adjustAdaptiveInertia_true_of_lt_two (st : AdaptiveInertiaRule) (hc : st.c - 1 < 2) :
    adjustAdaptiveInertia true st = { ω := 2 * st.ω, c := st.c - 1 } := by
  simp [adjustAdaptiveInertia, hc]

/-- When `improved = true` and `5 < st.c - 1`, `ω` halves to `st.ω / 2`. -/
theorem adjustAdaptiveInertia_true_of_five_lt (st : AdaptiveInertiaRule) (hc : 5 < st.c - 1) :
    adjustAdaptiveInertia true st = { ω := st.ω / 2, c := st.c - 1 } := by
  have hnot : ¬ (st.c - 1 < 2) := by omega
  simp [adjustAdaptiveInertia, hnot, hc]

/-- When `improved = true` and `2 ≤ st.c - 1 ≤ 5`, `ω` remains unchanged. -/
theorem adjustAdaptiveInertia_true_of_two_le_le_five (st : AdaptiveInertiaRule)
    (hc1 : 2 ≤ st.c - 1) (hc2 : st.c - 1 ≤ 5) :
    adjustAdaptiveInertia true st = { ω := st.ω, c := st.c - 1 } := by
  have h1 : ¬ (st.c - 1 < 2) := by omega
  have h2 : ¬ (5 < st.c - 1) := by omega
  simp [adjustAdaptiveInertia, h1, h2]

/-- Stagnation counter projection of `clampedAdaptiveInertia`. -/
@[simp]
theorem clampedAdaptiveInertia_c (ω_min ω_max : ℝ) (improved : Bool)
    (st : AdaptiveInertiaRule) :
    (clampedAdaptiveInertia ω_min ω_max improved st).c =
      (adjustAdaptiveInertia improved st).c := by
  rfl

/-- Inertia weight projection of `clampedAdaptiveInertia`. -/
@[simp]
theorem clampedAdaptiveInertia_ω (ω_min ω_max : ℝ) (improved : Bool)
    (st : AdaptiveInertiaRule) :
    (clampedAdaptiveInertia ω_min ω_max improved st).ω =
      max ω_min (min ω_max (adjustAdaptiveInertia improved st).ω) := by
  rfl

/-! ### Phase Box, Projections, and Section V PSO Parameters -/

/-- Continuous RIS phase-shift hypercube `[0, 2π]^N` embedded in `EuclideanSpace ℝ (Fin N)`. -/
def risContinuousBox (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∀ n : Fin N, x.ofLp n ∈ Set.Icc 0 (2 * Real.pi)}

/-- Membership characterization for `risContinuousBox`. -/
@[simp, grind =]
lemma mem_risContinuousBox_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ risContinuousBox N ↔ ∀ n : Fin N, x.ofLp n ∈ Set.Icc 0 (2 * Real.pi) := by
  rfl

/-- `risContinuousBox N` corresponds to `continuousPhaseSet N` under `WithLp.ofLp`. -/
lemma mem_risContinuousBox_iff_ofLp {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ risContinuousBox N ↔ x.ofLp ∈ continuousPhaseSet N := by
  rfl

/-- Coordinatewise box projection onto `[0, 2π]^N`. -/
def boxProjectPhase (N : ℕ) (θ : Fin N → ℝ) : Fin N → ℝ :=
  fun n ↦ max 0 (min (2 * Real.pi) (θ n))

/-- Pointwise evaluation of `boxProjectPhase`. -/
@[simp, grind =]
lemma boxProjectPhase_apply (N : ℕ) (θ : Fin N → ℝ) (n : Fin N) :
    boxProjectPhase N θ n = max 0 (min (2 * Real.pi) (θ n)) := by
  rfl

/-- Coordinatewise velocity clamping to `[-v_max, v_max]`. -/
def clampVelocity (N : ℕ) (v_max : ℝ) (v : Fin N → ℝ) : Fin N → ℝ :=
  fun n ↦ max (-v_max) (min v_max (v n))

/-- Pointwise evaluation of `clampVelocity`. -/
@[simp, grind =]
lemma clampVelocity_apply (N : ℕ) (v_max : ℝ) (v : Fin N → ℝ) (n : Fin N) :
    clampVelocity N v_max v n = max (-v_max) (min v_max (v n)) := by
  rfl

/-- Default maximum particle velocity `v_max = 2π` used in the numerical simulations. -/
@[expose]
def paperMaxVelocity : ℝ := 2 * Real.pi

/-- Default PSO coefficient schedule with `ω = 0.9` and `c₁ = c₂ = 1.49`. -/
@[expose]
def paperSwarmCoeffs (L : ℕ) (r₁ r₂ : ℕ → Fin L → ℝ) : ParticleSwarm.SwarmCoeffs (Fin L) where
  inertia _ := 9 / 10
  cognitive := 149 / 100
  social := 149 / 100
  cogRand := r₁
  socRand := r₂

end Papers.arxiv_2103_08871

end
