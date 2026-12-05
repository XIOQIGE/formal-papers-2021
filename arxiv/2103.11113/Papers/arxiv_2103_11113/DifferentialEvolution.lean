module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kwok Pui Choi, Enzio Hai Hong Kam,
Tze Leung Lai, Xin T. Tong, and Weng Kee Wong, "Exploration Enhancement of Nature-Inspired
Swarm-based Optimization Algorithms", arXiv:2103.11113 (v1), https://arxiv.org/abs/2103.11113.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2103_11113.ExplorationConvergence
public import Papers.arxiv_2103_11113.TestFunctions

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Differential Evolution and Perturbation-Projection Modifications

This module formalizes Differential Evolution (`DE`), its perturbation-projection modification
(`mDE`), and its heterogeneous perturbation-projection modification (`hmDE`) from Appendix C of
Choi, Kam, Lai, Tong, and Wong, *Exploration Enhancement of Nature-Inspired Swarm-based
Optimization Algorithms* (arXiv:2103.11113v1):

1. **Differential mutation and binomial crossover (`deOtherPairs`, `deDonor`, `deTrial`)**:
   for each agent `i : Fin n`, two distinct comparison agents `(j, k) ∈ deOtherPairs n i` generate
   the donor vector `x i + F_wt • (x j - x k)`, and binomial crossover retains mandatory coordinate
   `ℓ : Fin d` while replacing each remaining coordinate `m ≠ ℓ` by `x i m` whenever
   `crProb ≤ uCross m` (which occurs with probability `1 - crProb` under `uniformMeasure 0 1`).
2. **Original `DE`, modified `mDE`, and heterogeneous `hmDE` updates and sample-path laws**:
   `deStep` and `deTrajectory` formalize greedy selection on raw trial vectors; `hmDECandidate`,
   `hmDEStep`, `mDEStep`, `hmDETrajectory`, and `mDETrajectory` formalize greedy selection after
   applying `ppUpdate D` to exploration agents `i ∈ expl` (`Set.univ` for `mDE`, `deFirstHalf n`
   for half-swarm `hmDE`) and `CompactProjection.metricProjection D` to exploitation agents
   `i ∉ expl`, driven by the canonical product innovation measure `mDEMeasure n d σ`.
3. **Greedy descent, domain invariance, and almost-sure global convergence**:
   every `DE`, `hmDE`, and `mDE` trajectory satisfies per-agent monotonic objective descent at
   every step; `hmDE` and `mDE` satisfy domain invariance `(C1)`, time improvement `(C3)`,
   filtration adaptedness on compact domains with `ContinuousOn f D`, conditional strict-improvement
   ball acceptance, and almost-sure global convergence `swarmMinVal f (X t ω) → sInf (f '' D)`
   whenever `f` attains its minimum over `D` at an interior point (`hmDE_ae_tendsto_sInf`,
   `mDE_ae_tendsto_sInf`), instantiated concretely on Rastrigin (F16) and Ackley (F1) over
   `[-5, 5]^d` with `n = 32`, `F_wt = 0.8`, `crProb = 0.9`, and Gaussian variance `σ = 0.005 ^ 2`.

## Main declarations

- `Papers.arxiv_2103_11113.deOtherPairs`, `Papers.arxiv_2103_11113.deFirstHalf`,
  `Papers.arxiv_2103_11113.deDonor`,
  `Papers.arxiv_2103_11113.deTrial`: distinct comparison pairs, half-swarm exploration index set,
  donor
  mutation vector, and mandatory-coordinate binomial crossover.
- `Papers.arxiv_2103_11113.deStep`, `Papers.arxiv_2103_11113.hmDECandidate`,
  `Papers.arxiv_2103_11113.hmDEStep`,
  `Papers.arxiv_2103_11113.mDEStep`, `Papers.arxiv_2103_11113.deTrajectory`,
  `Papers.arxiv_2103_11113.hmDETrajectory`,
  `Papers.arxiv_2103_11113.mDETrajectory`: one-step operators and recursive trajectories for `DE`,
  `hmDE`,
  and `mDE`.
- `Papers.arxiv_2103_11113.deAgentPreNoiseLaw`, `Papers.arxiv_2103_11113.dePreNoiseLaw`,
  `Papers.arxiv_2103_11113.deMeasure`, `Papers.arxiv_2103_11113.mDENoiseVecLaw`,
  `Papers.arxiv_2103_11113.mDEMeasure`:
  canonical discrete-uniform, uniform-crossover, and isotropic Gaussian innovation laws.
- `Papers.arxiv_2103_11113.deTrajectory_obj_succ_le`,
  `Papers.arxiv_2103_11113.hmDETrajectory_obj_succ_le`,
  `Papers.arxiv_2103_11113.hmDE_isDomainInvariant`,
  `Papers.arxiv_2103_11113.hmDE_isTimeImproving`,
  `Papers.arxiv_2103_11113.hmDE_ae_le_condProb_strict_ball`: per-agent greedy descent, domain
  invariance
  `(C1)`, time improvement `(C3)`, and conditional strict-improvement ball exploration.
- `Papers.arxiv_2103_11113.hmDE_ae_tendsto_sInf`, `Papers.arxiv_2103_11113.mDE_ae_tendsto_sInf`,
  `Papers.arxiv_2103_11113.mDE_ae_tendsto_rastriginFun_zero`,
  `Papers.arxiv_2103_11113.mDE_ae_tendsto_ackleyFun_zero`,
  `Papers.arxiv_2103_11113.hmDE_ae_tendsto_rastriginFun_zero`,
  `Papers.arxiv_2103_11113.hmDE_ae_tendsto_ackleyFun_zero`: almost-sure global convergence of
  `hmDE` and
  `mDE` and concrete multi-modal benchmark instantiations.

## Source correspondence

Anchored to `TCYB-mA-arxiv.tex` (arXiv:2103.11113v1):

- Appendix C, `` (lines 1519–1530): `deOtherPairs`,
  `deDonor`, `deTrial`, `deStep`, `deTrajectory`, `dePreNoiseLaw`, `deMeasure`,
  `deAgentPreNoiseLaw_crossover_replace_prob`, and `deTrajectory_obj_succ_le`.
- Appendix C, `` (lines 1532–1543), together with Section IV (lines 1018–1032),
  Section V-A (line 1048), and Section VI (lines 1225–1226): `deFirstHalf`, `hmDECandidate`,
  `hmDEStep`, `mDEStep`, `hmDETrajectory`, `mDETrajectory`, `mDEMeasure`,
  `hmDETrajectory_obj_succ_le`, `hmDE_isDomainInvariant`, `hmDE_isTimeImproving`,
  `hmDE_ae_tendsto_sInf`, `mDE_ae_tendsto_sInf`, `mDE_ae_tendsto_rastriginFun_zero`, and
  `mDE_ae_tendsto_ackleyFun_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2103_11113

/-! ### 1. Comparison Pairs, Donor Mutation, and Binomial Crossover -/

section MutationAndCrossover

/-- Ordered pairs `(j, k)` of distinct agents in `Fin n` both different from agent `i`. -/
def deOtherPairs (n : ℕ) (i : Fin n) : Set (Fin n × Fin n) :=
  {p | p.1 ≠ i ∧ p.2 ≠ i ∧ p.1 ≠ p.2}

/-- Definitional unfolding of `Papers.arxiv_2103_11113.deOtherPairs`. -/
theorem deOtherPairs_def (n : ℕ) (i : Fin n) :
    deOtherPairs n i = {p : Fin n × Fin n | p.1 ≠ i ∧ p.2 ≠ i ∧ p.1 ≠ p.2} :=
  rfl

@[simp, grind =]
theorem deOtherPairs_mem_iff {n : ℕ} {i : Fin n} {p : Fin n × Fin n} :
    p ∈ deOtherPairs n i ↔ p.1 ≠ i ∧ p.2 ≠ i ∧ p.1 ≠ p.2 :=
  Iff.rfl

/-- `deOtherPairs n i` is finite for every `n : ℕ` and `i : Fin n`. -/
theorem deOtherPairs_finite (n : ℕ) (i : Fin n) : (deOtherPairs n i).Finite :=
  Set.toFinite (deOtherPairs n i)

/-- Whenever `3 ≤ n`, every agent `i : Fin n` admits at least one pair `(j, k)` of distinct other
agents in `deOtherPairs n i`. -/
theorem deOtherPairs_nonempty {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (deOtherPairs n i).Nonempty := by
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨1, by omega⟩
  let a₂ : Fin n := ⟨2, by omega⟩
  by_cases hi0 : i.1 = 0
  · refine ⟨(a₁, a₂), ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
      dsimp [a₁, a₂] at hv <;> omega
  · by_cases hi1 : i.1 = 1
    · refine ⟨(a₀, a₂), ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
        dsimp [a₀, a₂] at hv <;> omega
    · refine ⟨(a₀, a₁), ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
        dsimp [a₀, a₁] at hv <;> omega

/-- First-half exploration index subset `{i : Fin n | i.1 < n / 2}` for heterogeneous `hmDE`. -/
def deFirstHalf (n : ℕ) : Set (Fin n) :=
  {i : Fin n | i.1 < n / 2}

/-- Definitional unfolding of `Papers.arxiv_2103_11113.deFirstHalf`. -/
theorem deFirstHalf_def (n : ℕ) : deFirstHalf n = {i : Fin n | i.1 < n / 2} :=
  rfl

@[simp, grind =]
theorem deFirstHalf_mem_iff {n : ℕ} {i : Fin n} :
    i ∈ deFirstHalf n ↔ i.1 < n / 2 :=
  Iff.rfl

/-- Whenever `2 ≤ n`, the first-half exploration set `deFirstHalf n` is nonempty. -/
theorem deFirstHalf_nonempty {n : ℕ} (hn : 2 ≤ n) : (deFirstHalf n).Nonempty :=
  ⟨⟨0, by omega⟩, by simp; omega⟩

/-- Differential Evolution donor vector `x i + F_wt • (x j - x k)` for agent `i` using differential
weight `F_wt` and comparison agents `j, k : Fin n`. -/
def deDonor {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (F_wt : ℝ) (i j k : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  x i + F_wt • (x j - x k)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.deDonor`. -/
theorem deDonor_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (F_wt : ℝ)
    (i j k : Fin n) :
    deDonor x F_wt i j k = x i + F_wt • (x j - x k) :=
  rfl

@[simp, grind =]
theorem deDonor_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (F_wt : ℝ)
    (i j k : Fin n) (m : Fin d) :
    deDonor x F_wt i j k m = x i m + F_wt * (x j m - x k m) := by
  simp [deDonor_def]

@[simp, grind =]
theorem deDonor_zero_weight {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j k : Fin n) :
    deDonor x 0 i j k = x i := by
  simp [deDonor_def]

@[simp, grind =]
theorem deDonor_self_pair {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (F_wt : ℝ)
    (i j : Fin n) :
    deDonor x F_wt i j j = x i := by
  simp [deDonor_def]

/-- Differential Evolution binomial crossover trial vector: coordinate `ℓ` always comes from
`deDonor x F_wt i j k`, while every other coordinate `m ≠ ℓ` comes from `deDonor x F_wt i j k` when
`uCross m < crProb` and is replaced by `x i m` otherwise. -/
def deTrial {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (F_wt crProb : ℝ)
    (i j k : Fin n) (ℓ : Fin d) (uCross : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun m : Fin d ↦
    if m = ℓ ∨ uCross m < crProb then deDonor x F_wt i j k m else x i m)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.deTrial`. -/
theorem deTrial_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (F_wt crProb : ℝ)
    (i j k : Fin n) (ℓ : Fin d) (uCross : Fin d → ℝ) :
    deTrial x F_wt crProb i j k ℓ uCross =
      WithLp.toLp 2 (fun m : Fin d ↦
        if m = ℓ ∨ uCross m < crProb then deDonor x F_wt i j k m else x i m) :=
  rfl

@[simp, grind =]
theorem deTrial_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (F_wt crProb : ℝ)
    (i j k : Fin n) (ℓ : Fin d) (uCross : Fin d → ℝ) (m : Fin d) :
    deTrial x F_wt crProb i j k ℓ uCross m =
      if m = ℓ ∨ uCross m < crProb then deDonor x F_wt i j k m else x i m :=
  rfl

/-- At the mandatory crossover coordinate `ℓ`, `deTrial` always retains `deDonor x F_wt i j k ℓ`
regardless of `uCross` and `crProb`. -/
theorem deTrial_apply_mandatory {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (F_wt crProb : ℝ) (i j k : Fin n) (ℓ : Fin d) (uCross : Fin d → ℝ) :
    deTrial x F_wt crProb i j k ℓ uCross ℓ = deDonor x F_wt i j k ℓ := by
  simp

/-- At any non-mandatory coordinate `m ≠ ℓ`, `deTrial` retains the donor coordinate iff
`uCross m < crProb` and replaces it with `x i m` otherwise. -/
theorem deTrial_apply_of_ne {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (F_wt crProb : ℝ) (i j k : Fin n) {ℓ m : Fin d} (hm : m ≠ ℓ) (uCross : Fin d → ℝ) :
    deTrial x F_wt crProb i j k ℓ uCross m =
      if uCross m < crProb then deDonor x F_wt i j k m else x i m := by
  simp [hm]

end MutationAndCrossover

/-! ### 2. Innovation Carriers, `DE` / `hmDE` / `mDE` Operators, and Canonical Laws -/

section DynamicsAndLaws

/-- Single-agent pre-noise DE innovation `((j, k), ℓ, uCross)` comprising a pair of comparison
agent indices, a mandatory crossover coordinate, and `d` uniform crossover draws. -/
abbrev deAgentPreNoise (n d : ℕ) : Type :=
  (Fin n × Fin n) × Fin d × (Fin d → ℝ)

/-- Swarm-wide pre-noise DE innovation across all `n` agents at a single iteration. -/
abbrev dePreNoise (n d : ℕ) : Type :=
  Fin n → deAgentPreNoise n d

/-- Swarm-wide additive perturbation vectors across all `n` agents at a single iteration. -/
abbrev mDENoiseVec (n d : ℕ) : Type :=
  Fin n → EuclideanSpace ℝ (Fin d)

/-- Full single-step innovation `(pre, wNoise)` for `mDE` and `hmDE`, factored into pre-noise DE
sampling paired with additive Gaussian perturbations. -/
abbrev mDEInnov (n d : ℕ) : Type :=
  dePreNoise n d × mDENoiseVec n d

private def deAgentTrial {n d : ℕ} (F_wt crProb : ℝ) (i : Fin n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : deAgentPreNoise n d) :
    EuclideanSpace ℝ (Fin d) :=
  deTrial x F_wt crProb i ξ.1.1 ξ.1.2 ξ.2.1 ξ.2.2

private lemma measurable_deAgentTrial {n d : ℕ} (F_wt crProb : ℝ) (i : Fin n) :
    Measurable (Function.uncurry (deAgentTrial (n := n) (d := d) F_wt crProb i)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr ?_)
  intro m
  have hcoord (j : Fin n) :
      Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × deAgentPreNoise n d ↦ q.1 j m) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) m).measurable.comp
      ((measurable_pi_apply j).comp measurable_fst)
  let Q := (Fin n → EuclideanSpace ℝ (Fin d)) × deAgentPreNoise n d
  have hj1 : Measurable (fun q : Q ↦ q.1 q.2.1.1 m) :=
    measurable_select_of_measurableSet_fiber (Y := fun (q : Q) (j : Fin n) ↦ q.1 j m)
      (idx := fun (q : Q) ↦ q.2.1.1) hcoord fun j ↦
        (measurable_fst.comp (measurable_fst.comp measurable_snd)) (measurableSet_singleton j)
  have hj2 : Measurable (fun q : Q ↦ q.1 q.2.1.2 m) :=
    measurable_select_of_measurableSet_fiber (Y := fun (q : Q) (j : Fin n) ↦ q.1 j m)
      (idx := fun (q : Q) ↦ q.2.1.2) hcoord fun j ↦
        (measurable_snd.comp (measurable_fst.comp measurable_snd)) (measurableSet_singleton j)
  have hdonor :
      Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × deAgentPreNoise n d ↦
        deDonor q.1 F_wt i q.2.1.1 q.2.1.2 m) := by
    simp only [deDonor_apply]
    exact (hcoord i).add (measurable_const.mul (hj1.sub hj2))
  have hcond_eq : MeasurableSet
      {q : (Fin n → EuclideanSpace ℝ (Fin d)) × deAgentPreNoise n d | m = q.2.2.1} :=
    measurableSet_eq_fun measurable_const
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hcond_lt : MeasurableSet
      {q : (Fin n → EuclideanSpace ℝ (Fin d)) × deAgentPreNoise n d | q.2.2.2 m < crProb} :=
    measurableSet_lt
      ((measurable_pi_apply m).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      measurable_const
  exact Measurable.ite (hcond_eq.union hcond_lt) hdonor (hcoord i)

/-- Original `DE` one-step update: each agent `i` moves to its trial vector if it strictly improves
the objective `f`, and stays at `x i` otherwise. -/
def deStep {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (pre : dePreNoise n d) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦
    let y := deTrial x F_wt crProb i (pre i).1.1 (pre i).1.2 (pre i).2.1 (pre i).2.2
    if f y < f (x i) then y else x i

/-- Definitional unfolding of `Papers.arxiv_2103_11113.deStep`. -/
theorem deStep_def {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (pre : dePreNoise n d) :
    deStep f F_wt crProb x pre =
      fun i ↦
        let y := deTrial x F_wt crProb i (pre i).1.1 (pre i).1.2 (pre i).2.1 (pre i).2.2
        if f y < f (x i) then y else x i :=
  rfl

@[simp, grind =]
theorem deStep_apply {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (pre : dePreNoise n d) (i : Fin n) :
    deStep f F_wt crProb x pre i =
      let y := deTrial x F_wt crProb i (pre i).1.1 (pre i).1.2 (pre i).2.1 (pre i).2.2
      if f y < f (x i) then y else x i :=
  rfl

/-- Candidate post-projection location `y' i` in `hmDE`: exploration agents `i ∈ expl` apply
`ppUpdate D` with perturbation `ξ.2 i`, whereas exploitation agents `i ∉ expl` apply
`CompactProjection.metricProjection D` without additive noise. -/
def hmDECandidate {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (F_wt crProb : ℝ)
    (expl : Set (Fin n)) (x : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : mDEInnov n d)
    (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  let y := deTrial x F_wt crProb i (ξ.1 i).1.1 (ξ.1 i).1.2 (ξ.1 i).2.1 (ξ.1 i).2.2
  @ite _ (i ∈ expl) (Classical.propDecidable (i ∈ expl))
    (ppUpdate D y (ξ.2 i))
    (CompactProjection.metricProjection D y)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.hmDECandidate`. -/
theorem hmDECandidate_def {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (F_wt crProb : ℝ)
    (expl : Set (Fin n)) (x : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : mDEInnov n d)
    (i : Fin n) :
    hmDECandidate D F_wt crProb expl x ξ i =
      let y := deTrial x F_wt crProb i (ξ.1 i).1.1 (ξ.1 i).1.2 (ξ.1 i).2.1 (ξ.1 i).2.2
      @ite _ (i ∈ expl) (Classical.propDecidable (i ∈ expl))
        (ppUpdate D y (ξ.2 i))
        (CompactProjection.metricProjection D y) :=
  rfl

@[simp, grind =]
theorem hmDECandidate_of_mem {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (F_wt crProb : ℝ)
    {expl : Set (Fin n)} (x : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : mDEInnov n d)
    {i : Fin n} (hi : i ∈ expl) :
    hmDECandidate D F_wt crProb expl x ξ i =
      ppUpdate D (deTrial x F_wt crProb i (ξ.1 i).1.1 (ξ.1 i).1.2 (ξ.1 i).2.1 (ξ.1 i).2.2)
        (ξ.2 i) := by
  simp [hmDECandidate_def, hi]

@[simp, grind =]
theorem hmDECandidate_of_notMem {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (F_wt crProb : ℝ)
    {expl : Set (Fin n)} (x : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : mDEInnov n d)
    {i : Fin n} (hi : i ∉ expl) :
    hmDECandidate D F_wt crProb expl x ξ i =
      CompactProjection.metricProjection D
        (deTrial x F_wt crProb i (ξ.1 i).1.1 (ξ.1 i).1.2 (ξ.1 i).2.1 (ξ.1 i).2.2) := by
  simp [hmDECandidate_def, hi]

/-- On any nonempty compact domain `D`, every candidate location `hmDECandidate D ... i` lies in
`D`. -/
theorem hmDECandidate_mem {n d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (hne : D.Nonempty) (F_wt crProb : ℝ) (expl : Set (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : mDEInnov n d) (i : Fin n) :
    hmDECandidate D F_wt crProb expl x ξ i ∈ D := by
  by_cases hi : i ∈ expl
  · rw [hmDECandidate_of_mem D F_wt crProb x ξ hi]
    exact ppUpdate_mem hD hne _ _
  · rw [hmDECandidate_of_notMem D F_wt crProb x ξ hi]
    exact CompactProjection.metricProjection_mem hD hne _

/-- Joint measurability of `(x, ξ) ↦ hmDECandidate D F_wt crProb expl x ξ i` for each agent `i`. -/
@[fun_prop]
theorem hmDECandidate_measurable {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (F_wt crProb : ℝ) (expl : Set (Fin n)) (i : Fin n) :
    Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × mDEInnov n d ↦
      hmDECandidate D F_wt crProb expl q.1 q.2 i) := by
  have htrial : Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × mDEInnov n d ↦
      deTrial q.1 F_wt crProb i (q.2.1 i).1.1 (q.2.1 i).1.2 (q.2.1 i).2.1 (q.2.1 i).2.2) :=
    (measurable_deAgentTrial F_wt crProb i).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
  by_cases hi : i ∈ expl
  · simp only [hmDECandidate_of_mem D F_wt crProb _ _ hi]
    exact Measurable.ppUpdate D htrial
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  · simp only [hmDECandidate_of_notMem D F_wt crProb _ _ hi]
    exact (CompactProjection.measurable_metricProjection D).comp htrial

/-- Heterogeneous perturbation-projection DE (`hmDE`) one-step update: each agent `i` compares its
projected/perturbed candidate `y' i = hmDECandidate D F_wt crProb expl x ξ i` against `x i` and
moves to `y' i` iff `f (y' i) < f (x i)`. -/
def hmDEStep {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ) (expl : Set (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : mDEInnov n d) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦
    let y' := hmDECandidate D F_wt crProb expl x ξ i
    if f y' < f (x i) then y' else x i

/-- Definitional unfolding of `Papers.arxiv_2103_11113.hmDEStep`. -/
theorem hmDEStep_def {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ) (expl : Set (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : mDEInnov n d) :
    hmDEStep D f F_wt crProb expl x ξ =
      fun i ↦
        let y' := hmDECandidate D F_wt crProb expl x ξ i
        if f y' < f (x i) then y' else x i :=
  rfl

@[simp, grind =]
theorem hmDEStep_apply {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ) (expl : Set (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : mDEInnov n d) (i : Fin n) :
    hmDEStep D f F_wt crProb expl x ξ i =
      let y' := hmDECandidate D F_wt crProb expl x ξ i
      if f y' < f (x i) then y' else x i :=
  rfl

/-- Explicit `hmDEStep` formula for an exploration agent `i ∈ expl`. -/
theorem hmDEStep_apply_of_mem {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ) {expl : Set (Fin n)}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : mDEInnov n d) {i : Fin n} (hi : i ∈ expl) :
    hmDEStep D f F_wt crProb expl x ξ i =
      let y' := ppUpdate D
        (deTrial x F_wt crProb i (ξ.1 i).1.1 (ξ.1 i).1.2 (ξ.1 i).2.1 (ξ.1 i).2.2) (ξ.2 i)
      if f y' < f (x i) then y' else x i := by
  simp [hi]

/-- Explicit `hmDEStep` formula for an exploitation agent `i ∉ expl`. -/
theorem hmDEStep_apply_of_notMem {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ) {expl : Set (Fin n)}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : mDEInnov n d) {i : Fin n} (hi : i ∉ expl) :
    hmDEStep D f F_wt crProb expl x ξ i =
      let y' := CompactProjection.metricProjection D
        (deTrial x F_wt crProb i (ξ.1 i).1.1 (ξ.1 i).1.2 (ξ.1 i).2.1 (ξ.1 i).2.2)
      if f y' < f (x i) then y' else x i := by
  simp [hi]

/-- Homogeneous perturbation-projection DE (`mDE`) one-step update (`expl = Set.univ`), applying
`ppUpdate D` followed by greedy selection to every agent `i : Fin n`. -/
def mDEStep {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : mDEInnov n d) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  hmDEStep D f F_wt crProb Set.univ x ξ

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mDEStep`. -/
theorem mDEStep_def {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : mDEInnov n d) :
    mDEStep D f F_wt crProb x ξ = hmDEStep D f F_wt crProb Set.univ x ξ :=
  rfl

@[simp, grind =]
theorem mDEStep_apply {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : mDEInnov n d) (i : Fin n) :
    mDEStep D f F_wt crProb x ξ i =
      let y' := ppUpdate D
        (deTrial x F_wt crProb i (ξ.1 i).1.1 (ξ.1 i).1.2 (ξ.1 i).2.1 (ξ.1 i).2.2) (ξ.2 i)
      if f y' < f (x i) then y' else x i := by
  simp [mDEStep_def]

/-- Recursive sample-path trajectory of original `DE` starting from initial swarm `X₀`. -/
def deTrajectory {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → dePreNoise n d) → Fin n → EuclideanSpace ℝ (Fin d)
  | 0, _ => X₀
  | t + 1, ω => deStep f F_wt crProb (deTrajectory f F_wt crProb X₀ t ω) (ω t)

@[simp, grind =]
theorem deTrajectory_zero {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (ω : ℕ → dePreNoise n d) :
    deTrajectory f F_wt crProb X₀ 0 ω = X₀ :=
  rfl

@[simp, grind =]
theorem deTrajectory_succ {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → dePreNoise n d) :
    deTrajectory f F_wt crProb X₀ (t + 1) ω =
      deStep f F_wt crProb (deTrajectory f F_wt crProb X₀ t ω) (ω t) :=
  rfl

/-- Recursive sample-path trajectory of heterogeneous `hmDE` starting from initial swarm `X₀`. -/
def hmDETrajectory {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ) (expl : Set (Fin n))
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → mDEInnov n d) → Fin n → EuclideanSpace ℝ (Fin d)
  | 0, _ => X₀
  | t + 1, ω => hmDEStep D f F_wt crProb expl (hmDETrajectory D f F_wt crProb expl X₀ t ω) (ω t)

@[simp, grind =]
theorem hmDETrajectory_zero {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ) (expl : Set (Fin n))
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (ω : ℕ → mDEInnov n d) :
    hmDETrajectory D f F_wt crProb expl X₀ 0 ω = X₀ :=
  rfl

@[simp, grind =]
theorem hmDETrajectory_succ {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ) (expl : Set (Fin n))
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → mDEInnov n d) :
    hmDETrajectory D f F_wt crProb expl X₀ (t + 1) ω =
      hmDEStep D f F_wt crProb expl (hmDETrajectory D f F_wt crProb expl X₀ t ω) (ω t) :=
  rfl

/-- Recursive sample-path trajectory of homogeneous `mDE` (`expl = Set.univ`) starting from `X₀`. -/
def mDETrajectory {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → mDEInnov n d) → Fin n → EuclideanSpace ℝ (Fin d) :=
  hmDETrajectory D f F_wt crProb Set.univ X₀

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mDETrajectory`. -/
theorem mDETrajectory_def {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    mDETrajectory D f F_wt crProb X₀ = hmDETrajectory D f F_wt crProb Set.univ X₀ :=
  rfl

@[simp, grind =]
theorem mDETrajectory_zero {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (ω : ℕ → mDEInnov n d) :
    mDETrajectory D f F_wt crProb X₀ 0 ω = X₀ :=
  rfl

@[simp, grind =]
theorem mDETrajectory_succ {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → mDEInnov n d) :
    mDETrajectory D f F_wt crProb X₀ (t + 1) ω =
      mDEStep D f F_wt crProb (mDETrajectory D f F_wt crProb X₀ t ω) (ω t) :=
  rfl

/-- Single-agent pre-noise DE sampling law for agent `i : Fin n`: discrete uniform over
`deOtherPairs n i`, discrete uniform over mandatory coordinate `Fin d`, and `d` independent
`uniformMeasure 0 1` crossover draws. -/
def deAgentPreNoiseLaw (n d : ℕ) (i : Fin n) : Measure (deAgentPreNoise n d) :=
  (ProbabilityTheory.uniformOn (deOtherPairs n i)).prod
    ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin d))).prod
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1))

/-- Definitional unfolding of `Papers.arxiv_2103_11113.deAgentPreNoiseLaw`. -/
theorem deAgentPreNoiseLaw_def (n d : ℕ) (i : Fin n) :
    deAgentPreNoiseLaw n d i =
      (ProbabilityTheory.uniformOn (deOtherPairs n i)).prod
        ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin d))).prod
          (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1)) :=
  rfl

/-- Whenever `3 ≤ n` and `d ≠ 0`, `deAgentPreNoiseLaw n d i` is a probability measure. -/
theorem deAgentPreNoiseLaw_isProbabilityMeasure {n d : ℕ} [NeZero d] (hn : 3 ≤ n) (i : Fin n) :
    IsProbabilityMeasure (deAgentPreNoiseLaw n d i) := by
  rw [deAgentPreNoiseLaw_def]
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (deOtherPairs n i)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn
      (deOtherPairs_finite n i) (deOtherPairs_nonempty hn i)
  infer_instance

/-- Under `deAgentPreNoiseLaw n d i` (`3 ≤ n`, `d ≠ 0`), the comparison pair `ξ.1` is almost surely
in `deOtherPairs n i` (both indices distinct from `i` and from each other). -/
theorem deAgentPreNoiseLaw_ae_mem_otherPairs {n d : ℕ} [NeZero d] (hn : 3 ≤ n) (i : Fin n) :
    ∀ᵐ ξ ∂(deAgentPreNoiseLaw n d i), ξ.1 ∈ deOtherPairs n i := by
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (deOtherPairs n i)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn
      (deOtherPairs_finite n i) (deOtherPairs_nonempty hn i)
  have hmap : (deAgentPreNoiseLaw n d i).map Prod.fst =
      ProbabilityTheory.uniformOn (deOtherPairs n i) := by
    rw [deAgentPreNoiseLaw_def, Measure.map_fst_prod, measure_univ, one_smul]
  have hcompl : (ProbabilityTheory.uniformOn (deOtherPairs n i)) (deOtherPairs n i)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (deOtherPairs_finite n i).measurableSet]
    exact ProbabilityTheory.uniformOn_self (deOtherPairs_finite n i) (deOtherPairs_nonempty hn i)
  rw [ae_iff]
  change (deAgentPreNoiseLaw n d i) (Prod.fst ⁻¹' (deOtherPairs n i)ᶜ) = 0
  rw [← Measure.map_apply measurable_fst (deOtherPairs_finite n i).measurableSet.compl, hmap]
  exact hcompl

/-- For `crProb ∈ Set.Icc 0 1` and any non-mandatory coordinate `m ≠ ℓ`, the event that `deTrial`
replaces the `m`-th donor coordinate by `x i m` (`crProb ≤ ξ.2.2 m`) has probability `1 - crProb`
under `deAgentPreNoiseLaw n d i` (`3 ≤ n`, `d ≠ 0`). -/
theorem deAgentPreNoiseLaw_crossover_replace_prob {n d : ℕ} [NeZero d] (hn : 3 ≤ n)
    {crProb : ℝ} (hcr : crProb ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) {ℓ m : Fin d} (hm : m ≠ ℓ) :
    (deAgentPreNoiseLaw n d i).real {ξ | ¬(m = ℓ ∨ ξ.2.2 m < crProb)} = 1 - crProb := by
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (deOtherPairs n i)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn
      (deOtherPairs_finite n i) (deOtherPairs_nonempty hn i)
  have hset : {ξ : deAgentPreNoise n d | ¬(m = ℓ ∨ ξ.2.2 m < crProb)} =
      (fun ξ : deAgentPreNoise n d ↦ ξ.2.2 m) ⁻¹' Set.Ici crProb := by
    ext ξ
    simp [hm]
  have hmeas_proj : Measurable (fun ξ : deAgentPreNoise n d ↦ ξ.2.2 m) :=
    (measurable_pi_apply m).comp (measurable_snd.comp measurable_snd)
  have hmap_u : (deAgentPreNoiseLaw n d i).map (fun ξ ↦ ξ.2.2) =
      Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1) := by
    have hcomp : (fun ξ : deAgentPreNoise n d ↦ ξ.2.2) = Prod.snd ∘ Prod.snd := rfl
    rw [deAgentPreNoiseLaw_def, hcomp, ← Measure.map_map measurable_snd measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hmap_m : (deAgentPreNoiseLaw n d i).map (fun ξ ↦ ξ.2.2 m) =
      TauCeti.Probability.uniformMeasure 0 1 := by
    let uProj : deAgentPreNoise n d → (Fin d → ℝ) := fun ξ ↦ ξ.2.2
    have huProj : Measurable uProj := measurable_snd.comp measurable_snd
    have hcomp : (fun ξ : deAgentPreNoise n d ↦ ξ.2.2 m) =
        (fun u : Fin d → ℝ ↦ u m) ∘ uProj := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply m) huProj, hmap_u]
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1) m).map_eq
  rw [hset, measureReal_def, ← Measure.map_apply hmeas_proj measurableSet_Ici, hmap_m,
    TauCeti.Probability.uniformMeasure_Ici zero_lt_one hcr.1]
  have hsub : (1 - crProb) / (1 - (0 : ℝ)) = 1 - crProb := by ring
  rw [hsub, ENNReal.toReal_ofReal (sub_nonneg.mpr hcr.2)]

/-- Swarm-wide pre-noise DE sampling law across all `n` agents at one step. -/
def dePreNoiseLaw (n d : ℕ) : Measure (dePreNoise n d) :=
  Measure.pi (deAgentPreNoiseLaw n d)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.dePreNoiseLaw`. -/
theorem dePreNoiseLaw_def (n d : ℕ) :
    dePreNoiseLaw n d = Measure.pi (deAgentPreNoiseLaw n d) :=
  rfl

/-- Whenever `3 ≤ n` and `d ≠ 0`, `dePreNoiseLaw n d` is a probability measure. -/
theorem dePreNoiseLaw_isProbabilityMeasure {n d : ℕ} [NeZero d] (hn : 3 ≤ n) :
    IsProbabilityMeasure (dePreNoiseLaw n d) := by
  rw [dePreNoiseLaw_def]
  have : ∀ i : Fin n, IsProbabilityMeasure (deAgentPreNoiseLaw n d i) :=
    deAgentPreNoiseLaw_isProbabilityMeasure hn
  infer_instance

/-- Canonical infinite-horizon innovation probability measure for original `DE`. -/
def deMeasure (n d : ℕ) : Measure (ℕ → dePreNoise n d) :=
  Measure.infinitePi fun _ : ℕ ↦ dePreNoiseLaw n d

/-- Definitional unfolding of `Papers.arxiv_2103_11113.deMeasure`. -/
theorem deMeasure_def (n d : ℕ) :
    deMeasure n d = Measure.infinitePi fun _ : ℕ ↦ dePreNoiseLaw n d :=
  rfl

/-- Whenever `3 ≤ n` and `d ≠ 0`, `deMeasure n d` is a probability measure. -/
theorem deMeasure_isProbabilityMeasure {n d : ℕ} [NeZero d] (hn : 3 ≤ n) :
    IsProbabilityMeasure (deMeasure n d) := by
  rw [deMeasure_def]
  have : IsProbabilityMeasure (dePreNoiseLaw n d) := dePreNoiseLaw_isProbabilityMeasure hn
  infer_instance

/-- Swarm-wide isotropic Gaussian perturbation law `∏_{i : Fin n} N(0, σ I_d)` at one step. -/
def mDENoiseVecLaw (n d : ℕ) (σ : ℝ) : Measure (mDENoiseVec n d) :=
  Measure.pi fun _ : Fin n ↦
    ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (σ • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mDENoiseVecLaw`. -/
theorem mDENoiseVecLaw_def (n d : ℕ) (σ : ℝ) :
    mDENoiseVecLaw n d σ =
      Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  rfl

/-- `mDENoiseVecLaw n d σ` is unconditionally a probability measure. -/
instance mDENoiseVecLawIsProbabilityMeasure (n d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (mDENoiseVecLaw n d σ) := by
  rw [mDENoiseVecLaw_def]
  infer_instance

/-- Canonical infinite-horizon innovation probability measure for `mDE` and `hmDE`, constructed as
`Measure.infinitePi` of `(dePreNoiseLaw n d).prod (mDENoiseVecLaw n d σ)`. -/
def mDEMeasure (n d : ℕ) (σ : ℝ) : Measure (ℕ → mDEInnov n d) :=
  Measure.infinitePi fun _ : ℕ ↦ (dePreNoiseLaw n d).prod (mDENoiseVecLaw n d σ)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mDEMeasure`. -/
theorem mDEMeasure_def (n d : ℕ) (σ : ℝ) :
    mDEMeasure n d σ =
      Measure.infinitePi fun _ : ℕ ↦ (dePreNoiseLaw n d).prod (mDENoiseVecLaw n d σ) :=
  rfl

/-- Whenever `3 ≤ n` and `d ≠ 0`, `mDEMeasure n d σ` is a probability measure. -/
theorem mDEMeasure_isProbabilityMeasure {n d : ℕ} [NeZero d] (hn : 3 ≤ n) (σ : ℝ) :
    IsProbabilityMeasure (mDEMeasure n d σ) := by
  rw [mDEMeasure_def]
  have : IsProbabilityMeasure (dePreNoiseLaw n d) := dePreNoiseLaw_isProbabilityMeasure hn
  infer_instance

/-- Under `mDEMeasure n d σ` (`3 ≤ n`, `d ≠ 0`), each agent's step-`t` perturbation `(ω t).2 i` has
marginal law `multivariateGaussian 0 (σ • 1)`. -/
theorem mDEMeasure_map_noise {n d : ℕ} [NeZero d] (hn : 3 ≤ n) (σ : ℝ) (t : ℕ) (i : Fin n) :
    (mDEMeasure n d σ).map (fun ω ↦ (ω t).2 i) =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have : IsProbabilityMeasure (dePreNoiseLaw n d) := dePreNoiseLaw_isProbabilityMeasure hn
  let sndEval : (ℕ → mDEInnov n d) → mDENoiseVec n d := fun ω ↦ (ω t).2
  have hsnd : Measurable sndEval := measurable_snd.comp (measurable_pi_apply t)
  have hcomp : (fun ω : ℕ → mDEInnov n d ↦ (ω t).2 i) =
      (fun w : mDENoiseVec n d ↦ w i) ∘ sndEval := rfl
  rw [mDEMeasure_def, hcomp, ← Measure.map_map (measurable_pi_apply i) hsnd,
    map_snd_infinitePi_prod, mDENoiseVecLaw_def]
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (σ • (1 : Matrix (Fin d) (Fin d) ℝ))) i).map_eq

end DynamicsAndLaws

/-! ### 3. Greedy Descent, Domain Invariance, Adaptedness, and Global Convergence -/

section InvariantsAndConvergence

/-- Per-agent greedy descent for a single original `DE` step. -/
theorem deStep_obj_le {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (pre : dePreNoise n d) (i : Fin n) :
    f (deStep f F_wt crProb x pre i) ≤ f (x i) := by
  rw [deStep_apply]
  dsimp only
  split_ifs with h
  · exact h.le
  · exact le_rfl

/-- Per-agent greedy descent along every step of an original `DE` trajectory. -/
theorem deTrajectory_obj_succ_le {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → dePreNoise n d) (i : Fin n) :
    f (deTrajectory f F_wt crProb X₀ (t + 1) ω i) ≤
      f (deTrajectory f F_wt crProb X₀ t ω i) :=
  deStep_obj_le f F_wt crProb (deTrajectory f F_wt crProb X₀ t ω) (ω t) i

/-- Every agent's objective value `t ↦ f (deTrajectory f F_wt crProb X₀ t ω i)` is antitone. -/
theorem deTrajectory_obj_antitone {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (ω : ℕ → dePreNoise n d) (i : Fin n) :
    Antitone (fun t ↦ f (deTrajectory f F_wt crProb X₀ t ω i)) :=
  antitone_nat_of_succ_le fun t ↦ deTrajectory_obj_succ_le f F_wt crProb X₀ t ω i

/-- Swarm-minimum objective descent along every step of an original `DE` trajectory. -/
theorem deTrajectory_swarmMinVal_succ_le {n d : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → dePreNoise n d) :
    swarmMinVal f (deTrajectory f F_wt crProb X₀ (t + 1) ω) ≤
      swarmMinVal f (deTrajectory f F_wt crProb X₀ t ω) := by
  obtain ⟨i, hi⟩ := exists_eq_swarmMinVal f (deTrajectory f F_wt crProb X₀ t ω)
  exact (swarmMinVal_le f _ i).trans ((deTrajectory_obj_succ_le f F_wt crProb X₀ t ω i).trans hi.le)

/-- Original `DE` satisfies condition `(C3)` (`IsTimeImprovingSwarm`) under any measure `μ`. -/
theorem de_isTimeImproving {n d : ℕ} [NeZero n] (μ : Measure (ℕ → dePreNoise n d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsTimeImprovingSwarm μ f (deTrajectory f F_wt crProb X₀) :=
  isTimeImprovingSwarm_iff.mpr fun t ↦
    Eventually.of_forall (deTrajectory_swarmMinVal_succ_le f F_wt crProb X₀ t)

/-- Per-agent greedy descent for a single `hmDE` step. -/
theorem hmDEStep_obj_le {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ) (expl : Set (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : mDEInnov n d) (i : Fin n) :
    f (hmDEStep D f F_wt crProb expl x ξ i) ≤ f (x i) := by
  rw [hmDEStep_apply]
  dsimp only
  split_ifs with h
  · exact h.le
  · exact le_rfl

/-- Per-agent greedy descent along every step of an `hmDE` trajectory. -/
theorem hmDETrajectory_obj_succ_le {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ) (expl : Set (Fin n))
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → mDEInnov n d) (i : Fin n) :
    f (hmDETrajectory D f F_wt crProb expl X₀ (t + 1) ω i) ≤
      f (hmDETrajectory D f F_wt crProb expl X₀ t ω i) :=
  hmDEStep_obj_le D f F_wt crProb expl (hmDETrajectory D f F_wt crProb expl X₀ t ω) (ω t) i

/-- Every agent's objective value `t ↦ f (hmDETrajectory D f F_wt crProb expl X₀ t ω i)` is
antitone. -/
theorem hmDETrajectory_obj_antitone {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ) (expl : Set (Fin n))
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (ω : ℕ → mDEInnov n d) (i : Fin n) :
    Antitone (fun t ↦ f (hmDETrajectory D f F_wt crProb expl X₀ t ω i)) :=
  antitone_nat_of_succ_le fun t ↦ hmDETrajectory_obj_succ_le D f F_wt crProb expl X₀ t ω i

/-- Per-agent greedy descent along every step of an `mDE` trajectory. -/
theorem mDETrajectory_obj_succ_le {n d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → mDEInnov n d) (i : Fin n) :
    f (mDETrajectory D f F_wt crProb X₀ (t + 1) ω i) ≤
      f (mDETrajectory D f F_wt crProb X₀ t ω i) :=
  hmDETrajectory_obj_succ_le D f F_wt crProb Set.univ X₀ t ω i

/-- Swarm-minimum objective descent along every step of an `hmDE` trajectory. -/
theorem hmDETrajectory_swarmMinVal_succ_le {n d : ℕ} [NeZero n]
    (D : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (expl : Set (Fin n)) (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (ω : ℕ → mDEInnov n d) :
    swarmMinVal f (hmDETrajectory D f F_wt crProb expl X₀ (t + 1) ω) ≤
      swarmMinVal f (hmDETrajectory D f F_wt crProb expl X₀ t ω) := by
  obtain ⟨i, hi⟩ := exists_eq_swarmMinVal f (hmDETrajectory D f F_wt crProb expl X₀ t ω)
  exact (swarmMinVal_le f _ i).trans
    ((hmDETrajectory_obj_succ_le D f F_wt crProb expl X₀ t ω i).trans hi.le)

/-- Swarm-minimum objective descent along every step of an `mDE` trajectory. -/
theorem mDETrajectory_swarmMinVal_succ_le {n d : ℕ} [NeZero n]
    (D : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → mDEInnov n d) :
    swarmMinVal f (mDETrajectory D f F_wt crProb X₀ (t + 1) ω) ≤
      swarmMinVal f (mDETrajectory D f F_wt crProb X₀ t ω) :=
  hmDETrajectory_swarmMinVal_succ_le D f F_wt crProb Set.univ X₀ t ω

/-- **Domain invariance `(C1)` for `hmDE`**: when `D` is compact and all initial agents `X₀ i` lie
in `D` (`n ≠ 0`), `hmDETrajectory` remains in `D` for all steps `t`, sample paths `ω`, and agents
`i`. -/
theorem hmDE_isDomainInvariant {n d : ℕ} [NeZero n] {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ) (expl : Set (Fin n))
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D) :
    IsDomainInvariantSwarm D (hmDETrajectory D f F_wt crProb expl X₀) := by
  have hne : D.Nonempty := ⟨X₀ 0, hX₀ 0⟩
  rw [isDomainInvariantSwarm_iff]
  intro t
  induction t with
  | zero => exact fun _ i ↦ hX₀ i
  | succ t ih =>
    intro ω i
    rw [hmDETrajectory_succ, hmDEStep_apply]
    dsimp only
    split_ifs
    · exact hmDECandidate_mem hD hne F_wt crProb expl _ (ω t) i
    · exact ih ω i

/-- **Domain invariance `(C1)` for `mDE`** when `D` is compact and `∀ i, X₀ i ∈ D` (`n ≠ 0`). -/
theorem mDE_isDomainInvariant {n d : ℕ} [NeZero n] {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D) :
    IsDomainInvariantSwarm D (mDETrajectory D f F_wt crProb X₀) :=
  hmDE_isDomainInvariant hD f F_wt crProb Set.univ hX₀

/-- **Time improvement `(C3)` for `hmDE`** under any measure `μ` (`n ≠ 0`). -/
theorem hmDE_isTimeImproving {n d : ℕ} [NeZero n] (μ : Measure (ℕ → mDEInnov n d))
    (D : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (expl : Set (Fin n)) (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsTimeImprovingSwarm μ f (hmDETrajectory D f F_wt crProb expl X₀) :=
  isTimeImprovingSwarm_iff.mpr fun t ↦
    Eventually.of_forall (hmDETrajectory_swarmMinVal_succ_le D f F_wt crProb expl X₀ t)

/-- **Time improvement `(C3)` for `mDE`** under any measure `μ` (`n ≠ 0`). -/
theorem mDE_isTimeImproving {n d : ℕ} [NeZero n] (μ : Measure (ℕ → mDEInnov n d))
    (D : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) (F_wt crProb : ℝ)
    (X₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsTimeImprovingSwarm μ f (mDETrajectory D f F_wt crProb X₀) :=
  hmDE_isTimeImproving μ D f F_wt crProb Set.univ X₀

/-- On a compact domain `D` where `f` is continuous (`ContinuousOn f D`) and `∀ i, X₀ i ∈ D`,
`hmDETrajectory` is adapted to `innovationFiltration (mDEInnov n d)`. -/
theorem hmDE_adapted {n d : ℕ} [NeZero n] {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (F_wt crProb : ℝ) (expl : Set (Fin n))
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D) :
    Adapted (innovationFiltration (mDEInnov n d)) (hmDETrajectory D f F_wt crProb expl X₀) := by
  have hne : D.Nonempty := ⟨X₀ 0, hX₀ 0⟩
  have hinv := hmDE_isDomainInvariant hD f F_wt crProb expl hX₀
  have hf_meas : Measurable (D.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  set ℱ := innovationFiltration (mDEInnov n d)
  set X := hmDETrajectory D f F_wt crProb expl X₀
  intro t
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hXt : Measurable[ℱ (t + 1)] (X t) := ih.mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have hξ : Measurable[ℱ (t + 1)] (fun ω : ℕ → mDEInnov n d ↦ ω t) :=
      measurable_eval_lt_innovationFiltration (Nat.lt_succ_self t)
    refine (@measurable_pi_iff _ _ _ (ℱ (t + 1)) _ _).mpr fun i ↦ ?_
    let cand : (ℕ → mDEInnov n d) → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ hmDECandidate D F_wt crProb expl (X t ω) (ω t) i
    have hcand_meas : Measurable[ℱ (t + 1)] cand :=
      (hmDECandidate_measurable D F_wt crProb expl i).comp (hXt.prodMk hξ)
    have hcand_mem : ∀ ω, cand ω ∈ D := fun ω ↦
      hmDECandidate_mem hD hne F_wt crProb expl (X t ω) (ω t) i
    have hXti_meas : Measurable[ℱ (t + 1)] (fun ω ↦ X t ω i) :=
      (measurable_pi_apply i).comp hXt
    have hXti_mem : ∀ ω, X t ω i ∈ D := fun ω ↦ hinv.mem t ω i
    have hfcand_meas : Measurable[ℱ (t + 1)] (fun ω ↦ f (cand ω)) :=
      hf_meas.comp (hcand_meas.subtype_mk (h := hcand_mem))
    have hfXti_meas : Measurable[ℱ (t + 1)] (fun ω ↦ f (X t ω i)) :=
      hf_meas.comp (hXti_meas.subtype_mk (h := hXti_mem))
    have hlt_meas : MeasurableSet[ℱ (t + 1)] {ω | f (cand ω) < f (X t ω i)} :=
      (hfcand_meas.prodMk hfXti_meas) (isOpen_lt continuous_fst continuous_snd).measurableSet
    change Measurable[ℱ (t + 1)]
      (fun ω ↦ if f (cand ω) < f (X t ω i) then cand ω else X t ω i)
    exact Measurable.ite hlt_meas hcand_meas hXti_meas

/-- `mDETrajectory` is adapted to `innovationFiltration (mDEInnov n d)` when `IsCompact D`,
`ContinuousOn f D`, and `∀ i, X₀ i ∈ D` (`n ≠ 0`). -/
theorem mDE_adapted {n d : ℕ} [NeZero n] {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (F_wt crProb : ℝ) {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D) :
    Adapted (innovationFiltration (mDEInnov n d)) (mDETrajectory D f F_wt crProb X₀) :=
  hmDE_adapted hD hf F_wt crProb Set.univ hX₀

private lemma hmDE_ae_le_condProb_candidate_mem
    {n d : ℕ} [NeZero n] [NeZero d] (hn : 3 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (hne : D.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (F_wt crProb : ℝ) {expl : Set (Fin n)} {i₀ : Fin n} (hi₀ : i₀ ∈ expl)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    {σ α : ℝ} (hσ : 0 < σ)
    (hp : HasUniformLowerDensityOn D α
      (TauCeti.Probability.multivariateGaussianPDFReal 0
        (σ • (1 : Matrix (Fin d) (Fin d) ℝ))))
    (t : ℕ) {B : Set (EuclideanSpace ℝ (Fin d))} (hB_meas : MeasurableSet B) (hBD : B ⊆ D) :
    have : IsProbabilityMeasure (mDEMeasure n d σ) := mDEMeasure_isProbabilityMeasure hn σ
    (fun _ : ℕ → mDEInnov n d ↦ α * Measure.real volume B) ≤ᵐ[mDEMeasure n d σ]
      condProb (mDEMeasure n d σ) (innovationFiltration (mDEInnov n d)) t
        {ω | hmDECandidate D F_wt crProb expl
          (hmDETrajectory D f F_wt crProb expl X₀ t ω) (ω t) i₀ ∈ B} := by
  have : IsProbabilityMeasure (dePreNoiseLaw n d) := dePreNoiseLaw_isProbabilityMeasure hn
  have : IsProbabilityMeasure (mDEMeasure n d σ) := mDEMeasure_isProbabilityMeasure hn σ
  set μ := mDEMeasure n d σ
  set X := hmDETrajectory D f F_wt crProb expl X₀
  have hadapt := hmDE_adapted hD hf F_wt crProb expl hX₀
  let X' : (ℕ → mDEInnov n d) → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ deTrial (X t ω) F_wt crProb i₀
      ((ω t).1 i₀).1.1 ((ω t).1 i₀).1.2 ((ω t).1 i₀).2.1 ((ω t).1 i₀).2.2
  let W : (ℕ → mDEInnov n d) → EuclideanSpace ℝ (Fin d) := fun ω ↦ (ω t).2 i₀
  have hW_meas : Measurable W :=
    (measurable_pi_apply i₀).comp (measurable_snd.comp (measurable_pi_apply t))
  have hX'_meas :
      Measurable[splitInnovationSigma (dePreNoise n d) (mDENoiseVec n d) t] X' := by
    have hXtG :
        Measurable[splitInnovationSigma (dePreNoise n d) (mDENoiseVec n d) t] (X t) :=
      measurable_of_innovationFiltration_splitInnovationSigma (hadapt t)
    have hpreG :
        Measurable[splitInnovationSigma (dePreNoise n d) (mDENoiseVec n d) t]
          (fun ω : ℕ → mDEInnov n d ↦ (ω t).1 i₀) :=
      (measurable_pi_apply i₀).comp (measurable_fst_splitInnovationSigma t)
    exact (measurable_deAgentTrial F_wt crProb i₀).comp (hXtG.prodMk hpreG)
  have hindep :
      ProbabilityTheory.Indep
        (splitInnovationSigma (dePreNoise n d) (mDENoiseVec n d) t)
        (MeasurableSpace.comap W inferInstance) μ := by
    dsimp only [μ]
    rw [mDEMeasure_def]
    refine indep_of_indep_of_le_right
      (indep_splitInnovationSigma_snd (dePreNoiseLaw n d) (mDENoiseVecLaw n d σ) t) ?_
    have hcomp : W = (fun w : mDENoiseVec n d ↦ w i₀) ∘ (fun ω : ℕ → mDEInnov n d ↦ (ω t).2) :=
      rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply i₀).comap_le
  have hlaw : μ.map W = volume.withDensity (fun z ↦ ENNReal.ofReal
      (TauCeti.Probability.multivariateGaussianPDFReal 0
        (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) z)) :=
    (mDEMeasure_map_noise hn σ t i₀).trans (multivariateGaussian_zero_smul_one_eq_withDensity hσ)
  have hcand_eq : {ω | hmDECandidate D F_wt crProb expl (X t ω) (ω t) i₀ ∈ B} =
      {ω | ppUpdate D (X' ω) (W ω) ∈ B} := by
    ext ω
    simp [hmDECandidate_of_mem D F_wt crProb _ _ hi₀, X', W]
  rw [hcand_eq]
  exact ae_le_condProb_ppUpdateWith_mem
    (le_splitInnovationSigma (dePreNoise n d) (mDENoiseVec n d) t)
    (splitInnovationSigma_le (dePreNoise n d) (mDENoiseVec n d) t)
    (CompactProjection.isMeasurableProjectionOn_metricProjection hD hne)
    hX'_meas hW_meas hindep hlaw hp hB_meas hBD

/-- **Conditional strict-improvement exploration bound for `hmDE`**: for `3 ≤ n`, `d ≠ 0`, `0 < σ`,
and `expl.Nonempty` (`i₀ ∈ expl`), there exists `α > 0` such that on every closed ball
`B = Metric.closedBall c r ⊆ D` (`0 < r`), almost surely whenever every `y ∈ B` strictly improves
upon `swarmMinVal f (X t ω)`, greedy selection accepts `y' i₀ ∈ B` with conditional probability at
least `α * volume.real B`. -/
theorem hmDE_ae_le_condProb_strict_ball
    {n d : ℕ} [NeZero n] [NeZero d] (hn : 3 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (F_wt crProb : ℝ) {expl : Set (Fin n)} {i₀ : Fin n} (hi₀ : i₀ ∈ expl)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ α > (0 : ℝ), ∀ (t : ℕ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      0 < r → Metric.closedBall c r ⊆ D →
        ∀ᵐ ω ∂(mDEMeasure n d σ),
          (∀ y ∈ Metric.closedBall c r,
            f y < swarmMinVal f (hmDETrajectory D f F_wt crProb expl X₀ t ω)) →
            α * Measure.real volume (Metric.closedBall c r) ≤
              condProb (mDEMeasure n d σ) (innovationFiltration (mDEInnov n d)) t
                {ω' | hmDETrajectory D f F_wt crProb expl X₀ (t + 1) ω' i₀ ∈
                  Metric.closedBall c r} ω := by
  have hne : D.Nonempty := ⟨X₀ 0, hX₀ 0⟩
  have : IsProbabilityMeasure (mDEMeasure n d σ) := mDEMeasure_isProbabilityMeasure hn σ
  obtain ⟨α, hα_pos, hp⟩ := exists_hasUniformLowerDensityOn_multivariateGaussian hD hσ
  refine ⟨α, hα_pos, fun t c r hr hBD ↦ ?_⟩
  set μ := mDEMeasure n d σ
  set ℱ := innovationFiltration (mDEInnov n d)
  set X := hmDETrajectory D f F_wt crProb expl X₀
  set B := Metric.closedBall c r
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_compact : IsCompact B := ProperSpace.isCompact_closedBall c r
  have hB_ne : B.Nonempty := Metric.nonempty_closedBall.mpr hr.le
  obtain ⟨y_max, hy_max_mem, hy_max⟩ := hB_compact.exists_isMaxOn hB_ne (hf.mono hBD)
  have hinv := hmDE_isDomainInvariant hD f F_wt crProb expl hX₀
  have hadapt := hmDE_adapted hD hf F_wt crProb expl hX₀
  let S : Set (ℕ → mDEInnov n d) := {ω | f y_max < swarmMinVal f (X t ω)}
  have hS_measF : MeasurableSet[ℱ t] S :=
    measurableSet_lt measurable_const (measurable_swarmMinVal hf (hinv.mem t) (hadapt t))
  have hS_meas : MeasurableSet S := ℱ.le t S hS_measF
  let Hcand : Set (ℕ → mDEInnov n d) :=
    {ω | hmDECandidate D F_wt crProb expl (X t ω) (ω t) i₀ ∈ B}
  let Hnext : Set (ℕ → mDEInnov n d) := {ω | X (t + 1) ω i₀ ∈ B}
  have hHcand_meas : MeasurableSet Hcand := by
    have hXt : Measurable (X t) := (hadapt t).mono (ℱ.le t) le_rfl
    exact ((hmDECandidate_measurable D F_wt crProb expl i₀).comp
      (hXt.prodMk (measurable_pi_apply t))) hB_meas
  have hHnext_meas : MeasurableSet Hnext :=
    ((measurable_pi_apply i₀).comp ((hadapt (t + 1)).mono (ℱ.le (t + 1)) le_rfl)) hB_meas
  have hHcand_int : Integrable (Hcand.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hHcand_meas
  have hHnext_int : Integrable (Hnext.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hHnext_meas
  have hsub : S ∩ Hcand ⊆ S ∩ Hnext := fun ω ⟨hωS, hωB⟩ ↦ by
    refine ⟨hωS, ?_⟩
    change hmDETrajectory D f F_wt crProb expl X₀ (t + 1) ω i₀ ∈ B
    rw [hmDETrajectory_succ, hmDEStep_apply]
    dsimp only
    have hlt : f (hmDECandidate D F_wt crProb expl (X t ω) (ω t) i₀) < f (X t ω i₀) :=
      (hy_max hωB).trans_lt (hωS.trans_le (swarmMinVal_le f (X t ω) i₀))
    rw [ite_eq_left hlt]
    exact hωB
  have hind_le : ∀ ω, S.indicator (Hcand.indicator (fun _ ↦ (1 : ℝ))) ω ≤
      S.indicator (Hnext.indicator (fun _ ↦ (1 : ℝ))) ω := fun ω ↦ by
    by_cases hωS : ω ∈ S
    · rw [Set.indicator_of_mem hωS, Set.indicator_of_mem hωS]
      by_cases hωB : ω ∈ Hcand
      · have hωN : ω ∈ Hnext := (hsub ⟨hωS, hωB⟩).2
        simp [hωB, hωN]
      · exact (by simp [hωB] : Hcand.indicator (fun _ ↦ (1 : ℝ)) ω = 0).trans_le
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    · simp [hωS]
  have h1 := (condExp_indicator hHcand_int hS_measF).symm
  have h2 := condExp_mono (hHcand_int.indicator hS_meas) (hHnext_int.indicator hS_meas)
    (Eventually.of_forall hind_le) (m := ℱ t)
  have h3 := condExp_indicator hHnext_int hS_measF
  have hcand_ge := hmDE_ae_le_condProb_candidate_mem hn hD hne hf F_wt crProb hi₀ hX₀ hσ hp t
    hB_meas hBD
  filter_upwards [hcand_ge, h1.trans_le (h2.trans_eq h3)] with ω hω_ge hω_ind hstrict
  have hωS : ω ∈ S := hstrict y_max hy_max_mem
  rw [Set.indicator_of_mem hωS, Set.indicator_of_mem hωS] at hω_ind
  exact hω_ge.trans hω_ind

/-- **Almost-sure global convergence of heterogeneous `hmDE`**: when `3 ≤ n`, `d ≠ 0`, `0 < σ`,
`expl.Nonempty`, `D` is compact, `f` is continuous on `D` and attains its minimum on `D` at some
interior point `x₀ ∈ interior D`, and all initial agents `X₀ i` lie in `D`, the best objective
value `swarmMinVal f (hmDETrajectory D f F_wt crProb expl X₀ t ω)` converges almost surely under
`mDEMeasure n d σ` to `sInf (f '' D)` as `t → ∞`. -/
theorem hmDE_ae_tendsto_sInf
    {n d : ℕ} [NeZero n] [NeZero d] (hn : 3 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (hmin : ∃ x₀ ∈ interior D, IsMinOn f D x₀)
    (F_wt crProb : ℝ) {expl : Set (Fin n)} (hexpl : expl.Nonempty)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ ω ∂(mDEMeasure n d σ),
      Filter.Tendsto
        (fun t ↦ swarmMinVal f (hmDETrajectory D f F_wt crProb expl X₀ t ω))
        Filter.atTop (nhds (sInf (f '' D))) := by
  have : IsProbabilityMeasure (mDEMeasure n d σ) := mDEMeasure_isProbabilityMeasure hn σ
  obtain ⟨x₀, hx₀_int, hx₀_min⟩ := hmin
  obtain ⟨i₀, hi₀⟩ := hexpl
  have hx₀_D : x₀ ∈ D := interior_subset hx₀_int
  have hne : D.Nonempty := ⟨x₀, hx₀_D⟩
  have hfx₀_eq : f x₀ = sInf (f '' D) := by
    have hbdd : BddBelow (f '' D) := (hD.image_of_continuousOn hf).bddBelow
    refine le_antisymm ?_ (csInf_le hbdd ⟨x₀, hx₀_D, rfl⟩)
    exact le_csInf ⟨f x₀, x₀, hx₀_D, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hx₀_min hy)
  obtain ⟨α, hα_pos, hp⟩ := exists_hasUniformLowerDensityOn_multivariateGaussian hD hσ
  set μ := mDEMeasure n d σ
  set ℱ := innovationFiltration (mDEInnov n d)
  set X := hmDETrajectory D f F_wt crProb expl X₀
  have hinv := hmDE_isDomainInvariant hD f F_wt crProb expl hX₀
  have hadapt := hmDE_adapted hD hf F_wt crProb expl hX₀
  have hhit (k : ℕ) : ∀ᵐ ω ∂μ, ∃ T : ℕ, swarmMinVal f (X T ω) ≤ f x₀ + 1 / ((k : ℝ) + 1) := by
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε_pos : 0 < ε := Nat.one_div_pos_of_nat
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
    obtain ⟨r₂, hr₂_pos, hr₂_cont⟩ := Metric.continuousWithinAt_iff.mp (hf x₀ hx₀_D) ε hε_pos
    let δ := min (r₁ / 2) (r₂ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
    set B := Metric.closedBall x₀ δ
    have hB_sub : B ⊆ D := fun y hy ↦ hr₁_sub <| Metric.mem_ball.mpr <|
      (Metric.mem_closedBall.mp hy).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁_pos))
    have hB_le : ∀ y ∈ B, f y ≤ f x₀ + ε := fun y hy ↦ by
      have hdist : dist y x₀ < r₂ :=
        (Metric.mem_closedBall.mp hy).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂_pos))
      have hfdist : |f y - f x₀| < ε := by
        simpa [Real.dist_eq] using hr₂_cont (hB_sub hy) hdist
      linarith [(abs_lt.mp hfdist).2]
    have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hvol_pos : 0 < Measure.real volume B := by
      have hpos : 0 < volume B :=
        lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hδ_pos))
          (measure_mono Metric.ball_subset_closedBall)
      exact ENNReal.toReal_pos hpos.ne' (ProperSpace.isCompact_closedBall x₀ δ).measure_lt_top.ne
    set q := α * Measure.real volume B
    have hq_pos : 0 < q := mul_pos hα_pos hvol_pos
    set r := max (0 : ℝ) (1 - q)
    have hr_nonneg : 0 ≤ r := le_max_left 0 (1 - q)
    have hr_lt_one : r < 1 := max_lt zero_lt_one (by linarith)
    set E : ℕ → Set (ℕ → mDEInnov n d) := fun t ↦ {ω | f x₀ + ε < swarmMinVal f (X t ω)}
    have hstep (t : ℕ) : μ.real (E (t + 1)) ≤ r * μ.real (E t) := by
      have hEt_measF : MeasurableSet[ℱ t] (E t) :=
        measurableSet_lt measurable_const (measurable_swarmMinVal hf (hinv.mem t) (hadapt t))
      have hEt_meas : MeasurableSet (E t) := ℱ.le t _ hEt_measF
      let Hcand : Set (ℕ → mDEInnov n d) :=
        {ω | hmDECandidate D F_wt crProb expl (X t ω) (ω t) i₀ ∈ B}
      have hHcand_meas : MeasurableSet Hcand :=
        ((hmDECandidate_measurable D F_wt crProb expl i₀).comp
          (((hadapt t).mono (ℱ.le t) le_rfl).prodMk (measurable_pi_apply t))) hB_meas
      have hcand_ge := hmDE_ae_le_condProb_candidate_mem hn hD hne hf F_wt crProb hi₀ hX₀ hσ hp t
        hB_meas hB_sub
      have hcell : q * μ.real (E t) ≤ μ.real (E t ∩ Hcand) := by
        have hae : ∀ᵐ ω ∂(μ.restrict (E t)), q ≤ condProb μ ℱ t Hcand ω :=
          ae_restrict_of_ae hcand_ge
        calc
          q * μ.real (E t) = ∫ _ in E t, q ∂μ := by simp [mul_comm]
          _ ≤ ∫ ω in E t, condProb μ ℱ t Hcand ω ∂μ :=
            setIntegral_mono_ae_restrict integrableOn_const integrable_condExp.integrableOn hae
          _ = μ.real (E t ∩ Hcand) := setIntegral_condProb μ ℱ t hEt_measF hHcand_meas
      have hdisj : Disjoint (E (t + 1)) (E t ∩ Hcand) := by
        refine Set.disjoint_left.mpr fun ω hω1 ⟨hω0, hωB⟩ ↦ ?_
        have hlt : f (hmDECandidate D F_wt crProb expl (X t ω) (ω t) i₀) < f (X t ω i₀) :=
          (hB_le _ hωB).trans_lt (hω0.trans_le (swarmMinVal_le f (X t ω) i₀))
        have hacc : X (t + 1) ω i₀ = hmDECandidate D F_wt crProb expl (X t ω) (ω t) i₀ := by
          change hmDETrajectory D f F_wt crProb expl X₀ (t + 1) ω i₀ = _
          rw [hmDETrajectory_succ, hmDEStep_apply]
          dsimp only
          rw [ite_eq_left hlt]
        have hmin_le : swarmMinVal f (X (t + 1) ω) ≤ f x₀ + ε :=
          (swarmMinVal_le f (X (t + 1) ω) i₀).trans (hacc.symm ▸ hB_le _ hωB)
        exact not_lt_of_ge hmin_le hω1
      have hunion_sub : E (t + 1) ∪ (E t ∩ Hcand) ⊆ E t := by
        rintro ω (hω1 | ⟨hω0, -⟩)
        · exact lt_of_lt_of_le hω1
            (hmDETrajectory_swarmMinVal_succ_le D f F_wt crProb expl X₀ t ω)
        · exact hω0
      have hsum_le : μ.real (E (t + 1)) + μ.real (E t ∩ Hcand) ≤ μ.real (E t) := by
        rw [← measureReal_union hdisj (hEt_meas.inter hHcand_meas)]
        exact measureReal_mono hunion_sub
      have hlin : μ.real (E (t + 1)) ≤ (1 - q) * μ.real (E t) := by linarith
      exact hlin.trans (mul_le_mul_of_nonneg_right (le_max_right 0 (1 - q)) measureReal_nonneg)
    have hpow (t : ℕ) : μ.real (E t) ≤ r ^ t := by
      induction t with
      | zero => exact (measureReal_mono (subset_univ (E 0))).trans_eq (by simp)
      | succ t ih =>
        calc
          μ.real (E (t + 1)) ≤ r * μ.real (E t) := hstep t
          _ ≤ r * r ^ t := mul_le_mul_of_nonneg_left ih hr_nonneg
          _ = r ^ (t + 1) := by rw [pow_succ']
    have hlim : Tendsto (fun t ↦ μ.real (E t)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ measureReal_nonneg) hpow
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one)
    have hinter_le (t : ℕ) : μ.real (⋂ m : ℕ, E m) ≤ μ.real (E t) :=
      measureReal_mono (iInter_subset E t)
    have hinter_zero : μ.real (⋂ m : ℕ, E m) = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hinter_le) measureReal_nonneg
    have hμ_zero : μ (⋂ m : ℕ, E m) = 0 := (measureReal_eq_zero_iff).mp hinter_zero
    rw [ae_iff]
    refine measure_mono_null (fun ω hnot ↦ ?_) hμ_zero
    push Not at hnot
    exact mem_iInter.mpr hnot
  filter_upwards [(hmDE_isTimeImproving μ D f F_wt crProb expl X₀).ae_antitone,
    ae_all_iff.mpr hhit] with ω hanti hω_hit
  rw [← hfx₀_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨T, hT⟩ := hω_hit k
  refine ⟨T, fun t ht ↦ ?_⟩
  have hlo : f x₀ ≤ swarmMinVal f (X t ω) :=
    hfx₀_eq ▸ sInf_image_le_swarmMinVal hD hf (hinv.mem t ω)
  have hhi : swarmMinVal f (X t ω) ≤ f x₀ + 1 / ((k : ℝ) + 1) := (hanti ht).trans hT
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- **Almost-sure global convergence of homogeneous `mDE`**: when `3 ≤ n`, `d ≠ 0`, `0 < σ`, `D` is
compact, `f` is continuous on `D` and attains its minimum on `D` at an interior point
`x₀ ∈ interior D`, and all initial agents `X₀ i` lie in `D`,
`swarmMinVal f (mDETrajectory D f F_wt crProb X₀ t ω)` converges almost surely under
`mDEMeasure n d σ` to `sInf (f '' D)` as `t → ∞`. -/
theorem mDE_ae_tendsto_sInf
    {n d : ℕ} [NeZero n] [NeZero d] (hn : 3 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (hmin : ∃ x₀ ∈ interior D, IsMinOn f D x₀)
    (F_wt crProb : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ ω ∂(mDEMeasure n d σ),
      Filter.Tendsto
        (fun t ↦ swarmMinVal f (mDETrajectory D f F_wt crProb X₀ t ω))
        Filter.atTop (nhds (sInf (f '' D))) :=
  hmDE_ae_tendsto_sInf hn hD hf hmin F_wt crProb Set.univ_nonempty hX₀ hσ

end InvariantsAndConvergence

/-! ### 4. Concrete Multi-Modal Benchmark Instantiations (Rastrigin F16 and Ackley F1) -/

section BenchmarkInstantiations

/-- Concrete multi-modal benchmark convergence for `mDE` on the `d`-dimensional Rastrigin function
`rastriginFun d` (Table S1, F16) over `hypercubeBox d 5 = [-5, 5]^d` with experimental parameters
`n = 32`, `F_wt = 0.8`, `crProb = 0.9`, and Gaussian noise variance `σ = 0.005 ^ 2`: the best
objective value converges almost surely to the global minimum `0`. -/
theorem mDE_ae_tendsto_rastriginFun_zero
    {d : ℕ} [NeZero d]
    {X₀ : Fin 32 → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ hypercubeBox d 5) :
    ∀ᵐ ω ∂(mDEMeasure 32 d (0.005 ^ 2)),
      Filter.Tendsto
        (fun t ↦ swarmMinVal (rastriginFun d)
          (mDETrajectory (hypercubeBox d 5) (rastriginFun d) 0.8 0.9 X₀ t ω))
        Filter.atTop (nhds 0) := by
  have hsInf : sInf (rastriginFun d '' hypercubeBox d 5) = 0 :=
    sInf_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) ≤ 5)
  rw [← hsInf]
  exact mDE_ae_tendsto_sInf (by decide : 3 ≤ 32) (isCompact_hypercubeBox d 5)
    (continuous_rastriginFun d).continuousOn
    (exists_interior_isMinOn_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) < 5))
    0.8 0.9 hX₀ (by norm_num : (0 : ℝ) < 0.005 ^ 2)

/-- Concrete non-separable multi-modal benchmark convergence for `mDE` on the `d`-dimensional
Ackley function `ackleyFun d` (Table S1, F1) over `hypercubeBox d 5 = [-5, 5]^d` with experimental
parameters `n = 32`, `F_wt = 0.8`, `crProb = 0.9`, and Gaussian noise variance `σ = 0.005 ^ 2`: the
best objective value converges almost surely to the global minimum `0`. -/
theorem mDE_ae_tendsto_ackleyFun_zero
    {d : ℕ} [NeZero d]
    {X₀ : Fin 32 → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ hypercubeBox d 5) :
    ∀ᵐ ω ∂(mDEMeasure 32 d (0.005 ^ 2)),
      Filter.Tendsto
        (fun t ↦ swarmMinVal (ackleyFun d)
          (mDETrajectory (hypercubeBox d 5) (ackleyFun d) 0.8 0.9 X₀ t ω))
        Filter.atTop (nhds 0) := by
  have hsInf : sInf (ackleyFun d '' hypercubeBox d 5) = 0 :=
    sInf_ackleyFun_hypercubeBox (by norm_num : (0 : ℝ) ≤ 5)
  rw [← hsInf]
  exact mDE_ae_tendsto_sInf (by decide : 3 ≤ 32) (isCompact_hypercubeBox d 5)
    (continuous_ackleyFun d).continuousOn
    (exists_interior_isMinOn_ackleyFun_hypercubeBox (by norm_num : (0 : ℝ) < 5))
    0.8 0.9 hX₀ (by norm_num : (0 : ℝ) < 0.005 ^ 2)

/-- Concrete multi-modal benchmark convergence for heterogeneous half-swarm `hmDE`
(`expl = deFirstHalf 32`) on `rastriginFun d` (F16) over `hypercubeBox d 5 = [-5, 5]^d` with
`n = 32`, `F_wt = 0.8`, `crProb = 0.9`, and `σ = 0.005 ^ 2`. -/
theorem hmDE_ae_tendsto_rastriginFun_zero
    {d : ℕ} [NeZero d]
    {X₀ : Fin 32 → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ hypercubeBox d 5) :
    ∀ᵐ ω ∂(mDEMeasure 32 d (0.005 ^ 2)),
      Filter.Tendsto
        (fun t ↦ swarmMinVal (rastriginFun d)
          (hmDETrajectory (hypercubeBox d 5) (rastriginFun d) 0.8 0.9 (deFirstHalf 32) X₀ t ω))
        Filter.atTop (nhds 0) := by
  have hsInf : sInf (rastriginFun d '' hypercubeBox d 5) = 0 :=
    sInf_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) ≤ 5)
  rw [← hsInf]
  exact hmDE_ae_tendsto_sInf (by decide : 3 ≤ 32) (isCompact_hypercubeBox d 5)
    (continuous_rastriginFun d).continuousOn
    (exists_interior_isMinOn_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) < 5))
    0.8 0.9 (deFirstHalf_nonempty (by decide : 2 ≤ 32)) hX₀ (by norm_num : (0 : ℝ) < 0.005 ^ 2)

/-- Concrete non-separable multi-modal benchmark convergence for heterogeneous half-swarm `hmDE`
(`expl = deFirstHalf 32`) on `ackleyFun d` (F1) over `hypercubeBox d 5 = [-5, 5]^d` with `n = 32`,
`F_wt = 0.8`, `crProb = 0.9`, and `σ = 0.005 ^ 2`. -/
theorem hmDE_ae_tendsto_ackleyFun_zero
    {d : ℕ} [NeZero d]
    {X₀ : Fin 32 → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ hypercubeBox d 5) :
    ∀ᵐ ω ∂(mDEMeasure 32 d (0.005 ^ 2)),
      Filter.Tendsto
        (fun t ↦ swarmMinVal (ackleyFun d)
          (hmDETrajectory (hypercubeBox d 5) (ackleyFun d) 0.8 0.9 (deFirstHalf 32) X₀ t ω))
        Filter.atTop (nhds 0) := by
  have hsInf : sInf (ackleyFun d '' hypercubeBox d 5) = 0 :=
    sInf_ackleyFun_hypercubeBox (by norm_num : (0 : ℝ) ≤ 5)
  rw [← hsInf]
  exact hmDE_ae_tendsto_sInf (by decide : 3 ≤ 32) (isCompact_hypercubeBox d 5)
    (continuous_ackleyFun d).continuousOn
    (exists_interior_isMinOn_ackleyFun_hypercubeBox (by norm_num : (0 : ℝ) < 5))
    0.8 0.9 (deFirstHalf_nonempty (by decide : 2 ≤ 32)) hX₀ (by norm_num : (0 : ℝ) < 0.005 ^ 2)

end BenchmarkInstantiations

end Papers.arxiv_2103_11113
