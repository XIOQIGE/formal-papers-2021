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

public import PaperLib.Optimization.GlobalOptimization.ParticleSwarm
public import Papers.arxiv_2103_11113.ExplorationConvergence
public import Papers.arxiv_2103_11113.TestFunctions

/-!
# Exploration-Enhanced Particle Swarm Optimization (`mPSO` and `hmPSO`)

This module formalizes Particle Swarm Optimization (PSO) with Perturbation-Projection (`mPSO`,
Section III-A) and Heterogeneous Perturbation-Projection (`hmPSO`, Section IV), together with the
heavy-tailed scaled Student-$t$ perturbation variant (Section V-C(ii)) and concrete multi-modal
benchmark instantiations (Section V-A), from Choi, Kam, Lai, Tong, and Wong, *Exploration
Enhancement of Nature-Inspired Swarm-based Optimization Algorithms* (arXiv:2103.11113v1):

1. **PSO, `hmPSO`, and `mPSO` transition dynamics**: reusing `ParticleSwarm.SwarmState`,
   `ParticleSwarm.swarmInit`, `ParticleSwarm.bestParticleIdx`, `ParticleSwarm.nextPBest`, and
   `ParticleSwarm.nextGBest` from `PaperLib.Optimization.ParticleSwarm.Basic`, we define the
   Hadamard velocity update `psoNextVel`, the basic PSO transition `psoStep` and trajectory
   `psoTrajectory`, the heterogeneous perturbation-projection transition `hmPSOStep` parameterized
   by an exploration agent subset `expl : Set (Fin n)`, the full perturbation-projection transition
   `mPSOStep` (`expl = Set.univ`), the first-half exploration subset `psoFirstHalf`, and the
   canonical sample-space measures `mPSOMeasure` (Gaussian) and `mPSOStudentTMeasure` (scaled
   Student-$t$).
2. **Full `(2n + 1)`-agent ensemble and measurable state-space lifting**: `psoEnsemble` assembles
   the `n` position agents `x_i(t)`, the `n` personal-best memory agents `x_i^*(t)`, and the
   global-best memory agent `x^*(t)` over `Fin n ⊕ Fin n ⊕ Unit`, proving the deterministic
   dominance invariant `swarmMinVal f (psoEnsemble s) = f s.gbest = swarmMinVal f s.pbest` and
   establishing `innovationFiltration`-adaptedness via subtype-restricted Borel measurability on
   `D`.
3. **Verification of `(C1)`–`(C3)` and almost-sure global convergence**: we verify domain
   invariance (`hmPSO_isDomainInvariant`), conditional exploration (`hmPSO_isExploratory` for
   Gaussian perturbations and `studentTMPSO_hm_isExploratory` for scaled Student-$t$ perturbations
   whenever `expl.Nonempty`), and time improvement (`hmPSO_isTimeImproving`), proving almost-sure
   global convergence of `hmPSO` (`hmPSO_ae_tendsto_sInf`), `mPSO` (`mPSO_ae_tendsto_sInf`,
   Proposition 3.1), first-half `hmPSO` (`hmPSO_firstHalf_ae_tendsto_sInf`), and heavy-tailed
   Student-$t$ `mPSO` (`studentTMPSO_ae_tendsto_sInf`).
4. **Benchmark instantiation on Rastrigin**: we instantiate both `mPSO_ae_tendsto_sInf` and
   `hmPSO_firstHalf_ae_tendsto_sInf` on the multi-modal `rastriginFun d` over `hypercubeBox d 5`
   under the Section V experimental parameters (`n = 32`, `w = 0.729`, `c₁ = c₂ = 1.5`, standard
   deviation `0.005`, variance `σ = 0.005 ^ 2`), proving almost-sure convergence to `0` despite the
   strict suboptimal interior local minima certified by
   `exists_strict_suboptimal_localMin_rastriginFun`, and showing that Gaussian `mPSO`, first-half
   `hmPSO`, and heavy-tailed Student-$t$ `mPSO` escape such local minima where classical
   `psoTrajectory` stays trapped (`mPSO_and_hmPSO_escape_rastrigin_localMin`).

## Main declarations

- `Papers.arxiv_2103_11113.psoNextVel`, `Papers.arxiv_2103_11113.psoStep`,
  `Papers.arxiv_2103_11113.psoTrajectory`,
  `Papers.arxiv_2103_11113.hmPSOPosUpdate`, `Papers.arxiv_2103_11113.hmPSOStep`,
  `Papers.arxiv_2103_11113.mPSOStep`,
  `Papers.arxiv_2103_11113.psoFirstHalf`, `Papers.arxiv_2103_11113.hmPSOTrajectory`,
  `Papers.arxiv_2103_11113.mPSOTrajectory`: basic PSO, `hmPSO`, and `mPSO` dynamics.
- `Papers.arxiv_2103_11113.psoUniformPairMeasure`,
  `Papers.arxiv_2103_11113.psoGaussianVecMeasure`,
  `Papers.arxiv_2103_11113.mPSOStepMeasure`, `Papers.arxiv_2103_11113.mPSOMeasure`,
  `Papers.arxiv_2103_11113.psoStudentTVecMeasure`,
  `Papers.arxiv_2103_11113.mPSOStudentTStepMeasure`,
  `Papers.arxiv_2103_11113.mPSOStudentTMeasure`: canonical Gaussian and scaled Student-$t$
  innovation
  probability laws.
- `Papers.arxiv_2103_11113.psoEnsemble`,
  `Papers.arxiv_2103_11113.swarmMinVal_psoEnsemble_hmPSOTrajectory`,
  `Papers.arxiv_2103_11113.hmPSO_adapted_psoEnsemble`,
  `Papers.arxiv_2103_11113.hmPSO_isDomainInvariant`,
  `Papers.arxiv_2103_11113.hmPSO_isExploratory`,
  `Papers.arxiv_2103_11113.hmPSO_isTimeImproving`: `(2n + 1)`-agent
  ensemble, adaptedness, and verification of conditions `(C1)`, `(C2)`, and `(C3)`.
- `Papers.arxiv_2103_11113.hmPSO_ae_tendsto_sInf`,
  `Papers.arxiv_2103_11113.mPSO_ae_tendsto_sInf`,
  `Papers.arxiv_2103_11113.mPSO_pbest_ae_tendsto_sInf`,
  `Papers.arxiv_2103_11113.hmPSO_firstHalf_ae_tendsto_sInf`,
  `Papers.arxiv_2103_11113.studentTMPSO_hm_ae_tendsto_sInf`,
  `Papers.arxiv_2103_11113.studentTMPSO_ae_tendsto_sInf`: almost-sure global convergence theorems
  for
  `hmPSO`, `mPSO`, and Student-$t$ `mPSO`.
- `Papers.arxiv_2103_11113.mPSO_rastrigin_paper_ae_tendsto_zero`,
  `Papers.arxiv_2103_11113.hmPSO_firstHalf_rastrigin_paper_ae_tendsto_zero`,
  `Papers.arxiv_2103_11113.psoTrajectory_const_zero_eq`,
  `Papers.arxiv_2103_11113.mPSO_and_hmPSO_escape_rastrigin_localMin`: multi-modal Rastrigin
  instantiations and local-minimum escape under the Section V benchmark configuration.

## Source correspondence

Anchored to `TCYB-mA-arxiv.tex` (arXiv:2103.11113v1):

- Section III-A, lines 721–755 (``): `psoNextVel`, `psoStep`, `psoTrajectory`,
  `mPSOStep`, `mPSOTrajectory`, and `mPSOMeasure`.
- Section III-A, Proposition 3.1 (``, lines 759–783): `psoEnsemble`,
  `mPSO_isDomainInvariant`, `mPSO_isExploratory`, `mPSO_isTimeImproving`, `mPSO_ae_tendsto_sInf`,
  and `mPSO_pbest_ae_tendsto_sInf`.
- Section IV, lines 1018–1032: `hmPSOPosUpdate`, `hmPSOStep`, `hmPSOTrajectory`, `psoFirstHalf`,
  `hmPSO_ae_tendsto_sInf`, and `hmPSO_firstHalf_ae_tendsto_sInf`.
- Section V-A & V-C(ii), lines 1048–1055 and 1114–1116: `mPSOStudentTMeasure`,
  `studentTMPSO_ae_tendsto_sInf`, `mPSO_rastrigin_paper_ae_tendsto_zero`,
  `hmPSO_firstHalf_rastrigin_paper_ae_tendsto_zero`, and `mPSO_and_hmPSO_escape_rastrigin_localMin`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open PaperLib
open scoped ENNReal Topology

namespace Papers.arxiv_2103_11113

/-! ### 1. PSO, `hmPSO`, and `mPSO` Dynamics and Canonical Innovation Measures -/

section PSODynamicsAndMeasures

/-- Type of a single-step stochastic innovation `((U₁, U₂), W)` for an `n`-particle swarm in
`EuclideanSpace ℝ (Fin d)`, pairing two uniform hypercube vectors `U₁, U₂` with an additive
perturbation vector `W`. -/
abbrev PSOInnovation (n d : ℕ) : Type :=
  ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) ×
    (Fin n → EuclideanSpace ℝ (Fin d))

/-- Step 1 of PSO: Hadamard velocity update
`v_i(t + 1) = w • v_i(t) + c₁ • (U₁_i ∘ (x_i^*(t) - x_i(t))) + c₂ • (U₂_i ∘ (x^*(t) - x_i(t)))`. -/
def psoNextVel {d n : ℕ} (w c₁ c₂ : ℝ) (u₁ u₂ : Fin n → EuclideanSpace ℝ (Fin d))
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  w • s.vel i + c₁ • hadamard (u₁ i) (s.pbest i - s.pos i) +
    c₂ • hadamard (u₂ i) (s.gbest - s.pos i)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.psoNextVel`. -/
theorem psoNextVel_def {d n : ℕ} (w c₁ c₂ : ℝ) (u₁ u₂ : Fin n → EuclideanSpace ℝ (Fin d))
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))) (i : Fin n) :
    psoNextVel w c₁ c₂ u₁ u₂ s i =
      w • s.vel i + c₁ • hadamard (u₁ i) (s.pbest i - s.pos i) +
        c₂ • hadamard (u₂ i) (s.gbest - s.pos i) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2103_11113.psoNextVel`. -/
@[simp, grind =]
theorem psoNextVel_apply {d n : ℕ} (w c₁ c₂ : ℝ) (u₁ u₂ : Fin n → EuclideanSpace ℝ (Fin d))
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))) (i : Fin n) (j : Fin d) :
    psoNextVel w c₁ c₂ u₁ u₂ s i j =
      w * s.vel i j + c₁ * (u₁ i j * (s.pbest i j - s.pos i j)) +
        c₂ * (u₂ i j * (s.gbest j - s.pos i j)) := rfl

/-- Single transition step of the basic (unprojected, unperturbed) PSO algorithm (Steps 1–4). -/
def psoStep {d n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d)))
    (u : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) :
    ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d)) :=
  let v' : Fin n → EuclideanSpace ℝ (Fin d) := psoNextVel w c₁ c₂ u.1 u.2 s
  let x' : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ s.pos i + v' i
  let p' : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ ParticleSwarm.nextPBest f (x' i) (s.pbest i)
  { pos := x', vel := v', pbest := p', gbest := ParticleSwarm.nextGBest f p' s.gbest }

/-- Definitional unfolding of `Papers.arxiv_2103_11113.psoStep`. -/
theorem psoStep_def {d n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d)))
    (u : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) :
    psoStep f w c₁ c₂ s u =
      let v' := psoNextVel w c₁ c₂ u.1 u.2 s
      let x' := fun i ↦ s.pos i + v' i
      let p' := fun i ↦ ParticleSwarm.nextPBest f (x' i) (s.pbest i)
      { pos := x', vel := v', pbest := p', gbest := ParticleSwarm.nextGBest f p' s.gbest } := rfl

/-- Sample-path trajectory of basic PSO initialized at `(X₀, V₀)`. -/
def psoTrajectory {d n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) →
      ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))
  | 0, _ => ParticleSwarm.swarmInit f X₀ V₀
  | t + 1, ω => psoStep f w c₁ c₂ (psoTrajectory f w c₁ c₂ X₀ V₀ t ω) (ω t)

@[simp, grind =]
theorem psoTrajectory_zero {d n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) :
    psoTrajectory f w c₁ c₂ X₀ V₀ 0 ω = ParticleSwarm.swarmInit f X₀ V₀ := rfl

@[simp, grind =]
theorem psoTrajectory_succ {d n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (ω : ℕ → (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) :
    psoTrajectory f w c₁ c₂ X₀ V₀ (t + 1) ω =
      psoStep f w c₁ c₂ (psoTrajectory f w c₁ c₂ X₀ V₀ t ω) (ω t) := rfl

/-- Heterogeneous perturbation-projection (`hmPSO`) position update for agent `i`: applies full
perturbation-projection `ppUpdate D xRaw wNoise` when `i ∈ expl` and pure metric projection
`CompactProjection.metricProjection D xRaw` when `i ∉ expl`. -/
def hmPSOPosUpdate {d n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (expl : Set (Fin n))
    (i : Fin n) (xRaw wNoise : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if i ∈ expl then ppUpdate D xRaw wNoise else CompactProjection.metricProjection D xRaw

/-- Definitional unfolding of `Papers.arxiv_2103_11113.hmPSOPosUpdate`. -/
theorem hmPSOPosUpdate_def {d n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (expl : Set (Fin n))
    (i : Fin n) (xRaw wNoise : EuclideanSpace ℝ (Fin d)) :
    hmPSOPosUpdate D expl i xRaw wNoise =
      @ite _ (i ∈ expl) (Classical.propDecidable _) (ppUpdate D xRaw wNoise)
        (CompactProjection.metricProjection D xRaw) := rfl

/-- Evaluation of `hmPSOPosUpdate` on an exploration agent `i ∈ expl`. -/
theorem hmPSOPosUpdate_of_mem {d n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) {expl : Set (Fin n)}
    {i : Fin n} (hi : i ∈ expl) (xRaw wNoise : EuclideanSpace ℝ (Fin d)) :
    hmPSOPosUpdate D expl i xRaw wNoise = ppUpdate D xRaw wNoise := by
  rw [hmPSOPosUpdate_def, ite_eq_left hi]

/-- Evaluation of `hmPSOPosUpdate` on an exploitation agent `i ∉ expl`. -/
theorem hmPSOPosUpdate_of_notMem {d n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    {expl : Set (Fin n)} {i : Fin n} (hi : i ∉ expl) (xRaw wNoise : EuclideanSpace ℝ (Fin d)) :
    hmPSOPosUpdate D expl i xRaw wNoise = CompactProjection.metricProjection D xRaw := by
  rw [hmPSOPosUpdate_def, ite_eq_right hi]

/-- When `expl = Set.univ`, `hmPSOPosUpdate` applies `ppUpdate D` to every agent `i`. -/
@[simp, grind =]
theorem hmPSOPosUpdate_univ {d n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (i : Fin n)
    (xRaw wNoise : EuclideanSpace ℝ (Fin d)) :
    hmPSOPosUpdate D Set.univ i xRaw wNoise = ppUpdate D xRaw wNoise :=
  hmPSOPosUpdate_of_mem D (Set.mem_univ i) xRaw wNoise

/-- Every output of `hmPSOPosUpdate D expl i` equals `CompactProjection.metricProjection D z` for
some `z : EuclideanSpace ℝ (Fin d)`. -/
theorem exists_eq_metricProjection_hmPSOPosUpdate {d n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (expl : Set (Fin n)) (i : Fin n) (xRaw wNoise : EuclideanSpace ℝ (Fin d)) :
    ∃ z, hmPSOPosUpdate D expl i xRaw wNoise = CompactProjection.metricProjection D z := by
  by_cases hi : i ∈ expl
  · rw [hmPSOPosUpdate_of_mem D hi, ppUpdate_def, ppUpdateWith_def]
    exact ⟨_, rfl⟩
  · rw [hmPSOPosUpdate_of_notMem D hi]
    exact ⟨xRaw, rfl⟩

/-- Every output of `hmPSOPosUpdate D expl i` lies in a nonempty compact domain `D`. -/
theorem hmPSOPosUpdate_mem {d n : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (hne : D.Nonempty) (expl : Set (Fin n)) (i : Fin n) (xRaw wNoise : EuclideanSpace ℝ (Fin d)) :
    hmPSOPosUpdate D expl i xRaw wNoise ∈ D := by
  obtain ⟨z, hz⟩ := exists_eq_metricProjection_hmPSOPosUpdate D expl i xRaw wNoise
  exact hz ▸ CompactProjection.metricProjection_mem hD hne z

/-- Joint measurability of `Function.uncurry (hmPSOPosUpdate D expl i)`. -/
@[fun_prop]
theorem measurable_hmPSOPosUpdate {d n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (expl : Set (Fin n)) (i : Fin n) :
    Measurable (Function.uncurry (hmPSOPosUpdate D expl i)) := by
  by_cases hi : i ∈ expl
  · have heq : Function.uncurry (hmPSOPosUpdate D expl i) = Function.uncurry (ppUpdate D) :=
      funext fun q ↦ hmPSOPosUpdate_of_mem D hi q.1 q.2
    rw [heq]
    exact measurable_ppUpdate D
  · have heq : Function.uncurry (hmPSOPosUpdate D expl i) =
        fun q ↦ CompactProjection.metricProjection D q.1 :=
      funext fun q ↦ hmPSOPosUpdate_of_notMem D hi q.1 q.2
    rw [heq]
    exact (CompactProjection.measurable_metricProjection D).comp measurable_fst

/-- Single transition step of Heterogeneous Perturbation-Projection PSO (`hmPSO`), parameterized by
exploration subset `expl : Set (Fin n)`. -/
def hmPSOStep {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d))) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d)))
    (ξ : PSOInnovation n d) :
    ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d)) :=
  let v' : Fin n → EuclideanSpace ℝ (Fin d) := psoNextVel w c₁ c₂ ξ.1.1 ξ.1.2 s
  let x' : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ hmPSOPosUpdate D expl i (s.pos i + v' i) (ξ.2 i)
  let p' : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ ParticleSwarm.nextPBest f (x' i) (s.pbest i)
  { pos := x', vel := v', pbest := p', gbest := ParticleSwarm.nextGBest f p' s.gbest }

/-- Definitional unfolding of `Papers.arxiv_2103_11113.hmPSOStep`. -/
theorem hmPSOStep_def {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d))) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))) (ξ : PSOInnovation n d) :
    hmPSOStep D expl f w c₁ c₂ s ξ =
      let v' := psoNextVel w c₁ c₂ ξ.1.1 ξ.1.2 s
      let x' := fun i ↦ hmPSOPosUpdate D expl i (s.pos i + v' i) (ξ.2 i)
      let p' := fun i ↦ ParticleSwarm.nextPBest f (x' i) (s.pbest i)
      { pos := x', vel := v', pbest := p', gbest := ParticleSwarm.nextGBest f p' s.gbest } := rfl

@[simp, grind =]
theorem hmPSOStep_pos {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d))) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))) (ξ : PSOInnovation n d)
    (i : Fin n) :
    (hmPSOStep D expl f w c₁ c₂ s ξ).pos i =
      hmPSOPosUpdate D expl i (s.pos i + psoNextVel w c₁ c₂ ξ.1.1 ξ.1.2 s i) (ξ.2 i) := rfl

@[simp, grind =]
theorem hmPSOStep_vel {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d))) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))) (ξ : PSOInnovation n d) :
    (hmPSOStep D expl f w c₁ c₂ s ξ).vel = psoNextVel w c₁ c₂ ξ.1.1 ξ.1.2 s := rfl

@[simp, grind =]
theorem hmPSOStep_pbest {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (expl : Set (Fin n)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))) (ξ : PSOInnovation n d)
    (i : Fin n) :
    (hmPSOStep D expl f w c₁ c₂ s ξ).pbest i =
      ParticleSwarm.nextPBest f ((hmPSOStep D expl f w c₁ c₂ s ξ).pos i) (s.pbest i) := rfl

@[simp, grind =]
theorem hmPSOStep_gbest {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (expl : Set (Fin n)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))) (ξ : PSOInnovation n d) :
    (hmPSOStep D expl f w c₁ c₂ s ξ).gbest =
      ParticleSwarm.nextGBest f (hmPSOStep D expl f w c₁ c₂ s ξ).pbest s.gbest := rfl

/-- Single transition step of Perturbation-Projection PSO (`mPSO`), where all `n` position agents
receive perturbation-projection (`expl = Set.univ`). -/
def mPSOStep {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))) (ξ : PSOInnovation n d) :
    ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d)) :=
  hmPSOStep D Set.univ f w c₁ c₂ s ξ

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mPSOStep`. -/
theorem mPSOStep_def {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))) (ξ : PSOInnovation n d) :
    mPSOStep D f w c₁ c₂ s ξ = hmPSOStep D Set.univ f w c₁ c₂ s ξ := rfl

@[simp, grind =]
theorem mPSOStep_pos {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))) (ξ : PSOInnovation n d)
    (i : Fin n) :
    (mPSOStep D f w c₁ c₂ s ξ).pos i =
      ppUpdate D (s.pos i + psoNextVel w c₁ c₂ ξ.1.1 ξ.1.2 s i) (ξ.2 i) := by
  rw [mPSOStep_def, hmPSOStep_pos, hmPSOPosUpdate_univ]

/-- Canonical first-half exploration subset `{i : Fin n | i.1 < n / 2}` for `hmPSO`, perturbing the
first `⌊n / 2⌋` particles while projecting the remaining particles without additive noise. -/
def psoFirstHalf (n : ℕ) : Set (Fin n) :=
  {i : Fin n | i.1 < n / 2}

/-- Definitional unfolding of `Papers.arxiv_2103_11113.psoFirstHalf`. -/
theorem psoFirstHalf_def (n : ℕ) : psoFirstHalf n = {i : Fin n | i.1 < n / 2} := rfl

@[simp, grind =]
theorem mem_psoFirstHalf_iff {n : ℕ} {i : Fin n} : i ∈ psoFirstHalf n ↔ i.1 < n / 2 := Iff.rfl

/-- Whenever the swarm has at least `2` particles (`2 ≤ n`), `psoFirstHalf n` is nonempty. -/
theorem psoFirstHalf_nonempty {n : ℕ} (hn : 2 ≤ n) : (psoFirstHalf n).Nonempty :=
  ⟨⟨0, by omega⟩, by simp; omega⟩

/-- Sample-path trajectory of `hmPSO` initialized at `ParticleSwarm.swarmInit f X₀ V₀`. -/
def hmPSOTrajectory {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (expl : Set (Fin n)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → PSOInnovation n d) →
      ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))
  | 0, _ => ParticleSwarm.swarmInit f X₀ V₀
  | t + 1, ω => hmPSOStep D expl f w c₁ c₂ (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω) (ω t)

@[simp, grind =]
theorem hmPSOTrajectory_zero {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (expl : Set (Fin n)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (ω : ℕ → PSOInnovation n d) :
    hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ 0 ω = ParticleSwarm.swarmInit f X₀ V₀ := rfl

@[simp, grind =]
theorem hmPSOTrajectory_succ {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (expl : Set (Fin n)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → PSOInnovation n d) :
    hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ (t + 1) ω =
      hmPSOStep D expl f w c₁ c₂ (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω) (ω t) := rfl

/-- Sample-path trajectory of `mPSO` (`expl = Set.univ`) initialized at
`ParticleSwarm.swarmInit f X₀ V₀`. -/
def mPSOTrajectory {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → PSOInnovation n d) →
      ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d)) :=
  hmPSOTrajectory D Set.univ f w c₁ c₂ X₀ V₀

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mPSOTrajectory`. -/
theorem mPSOTrajectory_def {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    mPSOTrajectory D f w c₁ c₂ X₀ V₀ = hmPSOTrajectory D Set.univ f w c₁ c₂ X₀ V₀ := rfl

@[simp, grind =]
theorem mPSOTrajectory_zero {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (ω : ℕ → PSOInnovation n d) :
    mPSOTrajectory D f w c₁ c₂ X₀ V₀ 0 ω = ParticleSwarm.swarmInit f X₀ V₀ := rfl

@[simp, grind =]
theorem mPSOTrajectory_succ {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → PSOInnovation n d) :
    mPSOTrajectory D f w c₁ c₂ X₀ V₀ (t + 1) ω =
      mPSOStep D f w c₁ c₂ (mPSOTrajectory D f w c₁ c₂ X₀ V₀ t ω) (ω t) := rfl

/-- Product probability law of the independent uniform `[0, 1]^d` multiplier arrays `(U₁, U₂)`
across `n` particles. -/
def psoUniformPairMeasure (n d : ℕ) :
    Measure ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
  (Measure.pi fun _ : Fin n ↦ uniformCubeMeasure d).prod
    (Measure.pi fun _ : Fin n ↦ uniformCubeMeasure d)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.psoUniformPairMeasure`. -/
theorem psoUniformPairMeasure_def (n d : ℕ) :
    psoUniformPairMeasure n d =
      (Measure.pi fun _ : Fin n ↦ uniformCubeMeasure d).prod
        (Measure.pi fun _ : Fin n ↦ uniformCubeMeasure d) := rfl

instance isProbabilityMeasure_psoUniformPairMeasure (n d : ℕ) :
    IsProbabilityMeasure (psoUniformPairMeasure n d) := by
  rw [psoUniformPairMeasure_def]
  infer_instance

/-- Product probability law of `n` independent centered isotropic Gaussian perturbations
`N(0, σ I_d)` on `EuclideanSpace ℝ (Fin d)`. -/
def psoGaussianVecMeasure (n d : ℕ) (σ : ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n ↦
    ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (σ • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional unfolding of `Papers.arxiv_2103_11113.psoGaussianVecMeasure`. -/
theorem psoGaussianVecMeasure_def (n d : ℕ) (σ : ℝ) :
    psoGaussianVecMeasure n d σ =
      Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

instance isProbabilityMeasure_psoGaussianVecMeasure (n d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (psoGaussianVecMeasure n d σ) := by
  rw [psoGaussianVecMeasure_def]
  infer_instance

/-- Single-step innovation probability measure for `mPSO` and `hmPSO` with Gaussian perturbation
variance parameter `σ`. -/
def mPSOStepMeasure (n d : ℕ) (σ : ℝ) : Measure (PSOInnovation n d) :=
  (psoUniformPairMeasure n d).prod (psoGaussianVecMeasure n d σ)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mPSOStepMeasure`. -/
theorem mPSOStepMeasure_def (n d : ℕ) (σ : ℝ) :
    mPSOStepMeasure n d σ =
      (psoUniformPairMeasure n d).prod (psoGaussianVecMeasure n d σ) := rfl

instance isProbabilityMeasure_mPSOStepMeasure (n d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (mPSOStepMeasure n d σ) := by
  rw [mPSOStepMeasure_def]
  infer_instance

/-- Infinite-horizon canonical sample-path probability measure for `mPSO` and `hmPSO` under
i.i.d. step innovations `mPSOStepMeasure n d σ`. -/
def mPSOMeasure (n d : ℕ) (σ : ℝ) : Measure (ℕ → PSOInnovation n d) :=
  Measure.infinitePi fun _ : ℕ ↦ mPSOStepMeasure n d σ

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mPSOMeasure`. -/
theorem mPSOMeasure_def (n d : ℕ) (σ : ℝ) :
    mPSOMeasure n d σ = Measure.infinitePi fun _ : ℕ ↦ mPSOStepMeasure n d σ := rfl

instance isProbabilityMeasure_mPSOMeasure (n d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (mPSOMeasure n d σ) := by
  rw [mPSOMeasure_def]
  infer_instance

/-- Product law of `n` independent isotropic scaled Student-$t$ perturbations
`scaledStudentTMeasure d σ df` on `EuclideanSpace ℝ (Fin d)`. -/
def psoStudentTVecMeasure (n d : ℕ) (σ df : ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n ↦ scaledStudentTMeasure d σ df

/-- Definitional unfolding of `Papers.arxiv_2103_11113.psoStudentTVecMeasure`. -/
theorem psoStudentTVecMeasure_def (n d : ℕ) (σ df : ℝ) :
    psoStudentTVecMeasure n d σ df =
      Measure.pi fun _ : Fin n ↦ scaledStudentTMeasure d σ df := rfl

/-- For `0 < df`, `psoStudentTVecMeasure n d σ df` is a probability measure. -/
theorem isProbabilityMeasure_psoStudentTVecMeasure (n d : ℕ) (σ : ℝ) {df : ℝ} (hdf : 0 < df) :
    IsProbabilityMeasure (psoStudentTVecMeasure n d σ df) := by
  let _ : ∀ _ : Fin n, IsProbabilityMeasure (scaledStudentTMeasure d σ df) :=
    fun _ ↦ isProbabilityMeasure_scaledStudentTMeasure d σ hdf
  rw [psoStudentTVecMeasure_def]
  infer_instance

/-- Single-step innovation measure for heavy-tailed scaled Student-$t$ `mPSO` and `hmPSO`. -/
def mPSOStudentTStepMeasure (n d : ℕ) (σ df : ℝ) : Measure (PSOInnovation n d) :=
  (psoUniformPairMeasure n d).prod (psoStudentTVecMeasure n d σ df)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mPSOStudentTStepMeasure`. -/
theorem mPSOStudentTStepMeasure_def (n d : ℕ) (σ df : ℝ) :
    mPSOStudentTStepMeasure n d σ df =
      (psoUniformPairMeasure n d).prod (psoStudentTVecMeasure n d σ df) := rfl

/-- For `0 < df`, `mPSOStudentTStepMeasure n d σ df` is a probability measure. -/
theorem isProbabilityMeasure_mPSOStudentTStepMeasure (n d : ℕ) (σ : ℝ) {df : ℝ} (hdf : 0 < df) :
    IsProbabilityMeasure (mPSOStudentTStepMeasure n d σ df) := by
  let _ : IsProbabilityMeasure (psoStudentTVecMeasure n d σ df) :=
    isProbabilityMeasure_psoStudentTVecMeasure n d σ hdf
  rw [mPSOStudentTStepMeasure_def]
  infer_instance

/-- Infinite-horizon sample-path measure for heavy-tailed scaled Student-$t$ `mPSO` and `hmPSO`. -/
def mPSOStudentTMeasure (n d : ℕ) (σ df : ℝ) : Measure (ℕ → PSOInnovation n d) :=
  Measure.infinitePi fun _ : ℕ ↦ mPSOStudentTStepMeasure n d σ df

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mPSOStudentTMeasure`. -/
theorem mPSOStudentTMeasure_def (n d : ℕ) (σ df : ℝ) :
    mPSOStudentTMeasure n d σ df =
      Measure.infinitePi fun _ : ℕ ↦ mPSOStudentTStepMeasure n d σ df := rfl

/-- For `0 < df`, `mPSOStudentTMeasure n d σ df` is a probability measure. -/
theorem isProbabilityMeasure_mPSOStudentTMeasure (n d : ℕ) (σ : ℝ) {df : ℝ} (hdf : 0 < df) :
    IsProbabilityMeasure (mPSOStudentTMeasure n d σ df) := by
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (mPSOStudentTStepMeasure n d σ df) :=
    fun _ ↦ isProbabilityMeasure_mPSOStudentTStepMeasure n d σ hdf
  rw [mPSOStudentTMeasure_def]
  infer_instance

end PSODynamicsAndMeasures

/-! ### 2. Full `(2n + 1)`-Agent Ensemble, Deterministic Invariants, and Adaptedness -/

section EnsembleInvariantsAndMeasurability

/-- Index type `Fin n ⊕ Fin n ⊕ Unit` of the `(2n + 1)`-agent PSO ensemble comprising the `n`
position agents `x_i`, the `n` personal-best memory agents `x_i^*`, and the global-best memory
agent `x^*`. -/
abbrev PSOAgentIdx (n : ℕ) : Type := Fin n ⊕ Fin n ⊕ Unit

/-- Full `(2n + 1)`-agent ensemble associated with a PSO state `s`, mapping `Sum.inl i ↦ s.pos i`,
`Sum.inr (Sum.inl i) ↦ s.pbest i`, and `Sum.inr (Sum.inr ()) ↦ s.gbest`. -/
def psoEnsemble {d n : ℕ}
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))) :
    PSOAgentIdx n → EuclideanSpace ℝ (Fin d)
  | Sum.inl i => s.pos i
  | Sum.inr (Sum.inl i) => s.pbest i
  | Sum.inr (Sum.inr _) => s.gbest

@[simp, grind =]
theorem psoEnsemble_inl {d n : ℕ}
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))) (i : Fin n) :
    psoEnsemble s (Sum.inl i) = s.pos i := rfl

@[simp, grind =]
theorem psoEnsemble_inr_inl {d n : ℕ}
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))) (i : Fin n) :
    psoEnsemble s (Sum.inr (Sum.inl i)) = s.pbest i := rfl

@[simp, grind =]
theorem psoEnsemble_inr_inr {d n : ℕ}
    (s : ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d))) (u : Unit) :
    psoEnsemble s (Sum.inr (Sum.inr u)) = s.gbest := rfl

/-- Deterministic dominance and feasibility invariants along `hmPSOTrajectory`: when `D` is
compact and `X₀` lies in `D`, all positions, personal bests, and the global best stay in `D`,
`f s.gbest ≤ f (s.pbest i) ≤ f (s.pos i)`, and `s.gbest = s.pbest j` for some particle `j`. -/
theorem hmPSOTrajectory_invariants {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → PSOInnovation n d) :
    (∀ i, (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).pos i ∈ D) ∧
      (∀ i, (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).pbest i ∈ D) ∧
      (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).gbest ∈ D ∧
      (∀ i, f (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).gbest ≤
        f ((hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).pbest i)) ∧
      (∀ i, f ((hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).pbest i) ≤
        f ((hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).pos i)) ∧
      (∃ j : Fin n, (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).gbest =
        (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).pbest j) := by
  have hne : D.Nonempty := ⟨X₀ 0, hX₀ 0⟩
  induction t with
  | zero =>
    simp only [hmPSOTrajectory_zero, ParticleSwarm.swarmInit_pos, ParticleSwarm.swarmInit_pbest,
      ParticleSwarm.swarmInit_gbest]
    exact ⟨hX₀, hX₀, hX₀ _, fun i ↦ ParticleSwarm.f_bestParticleIdx_le f X₀ i,
      fun _ ↦ le_rfl, ⟨ParticleSwarm.bestParticleIdx f X₀, rfl⟩⟩
  | succ t ih =>
    rcases ih with ⟨_, hp_mem, hg_mem, _, _, ⟨j, hj⟩⟩
    set s := hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω
    rw [hmPSOTrajectory_succ]
    have hx'_mem : ∀ i, (hmPSOStep D expl f w c₁ c₂ s (ω t)).pos i ∈ D :=
      fun i ↦ hmPSOPosUpdate_mem hD hne expl i _ _
    have hp'_mem : ∀ i, (hmPSOStep D expl f w c₁ c₂ s (ω t)).pbest i ∈ D :=
      fun i ↦ ParticleSwarm.nextPBest_mem f (hx'_mem i) (hp_mem i)
    have hg'_mem : (hmPSOStep D expl f w c₁ c₂ s (ω t)).gbest ∈ D :=
      ParticleSwarm.nextGBest_mem f hp'_mem hg_mem
    refine ⟨hx'_mem, hp'_mem, hg'_mem,
      fun i ↦ ParticleSwarm.f_nextGBest_le_pbest f
        (hmPSOStep D expl f w c₁ c₂ s (ω t)).pbest s.gbest i,
      fun i ↦ ParticleSwarm.f_nextPBest_le_cand f
        ((hmPSOStep D expl f w c₁ c₂ s (ω t)).pos i) (s.pbest i), ?_⟩
    set p' := (hmPSOStep D expl f w c₁ c₂ s (ω t)).pbest
    let iStar := ParticleSwarm.bestParticleIdx f p'
    by_cases hlt : f (p' iStar) < f s.gbest
    · exact ⟨iStar, ParticleSwarm.nextGBest_of_lt hlt⟩
    · have hnot : ¬ f ((hmPSOStep D expl f w c₁ c₂ s (ω t)).pos j) < f (s.pbest j) := fun hc ↦ by
        have h1 := ParticleSwarm.f_bestParticleIdx_le f p' j
        have h2 : f (p' j) = f ((hmPSOStep D expl f w c₁ c₂ s (ω t)).pos j) := by
          change f (ParticleSwarm.nextPBest f ((hmPSOStep D expl f w c₁ c₂ s (ω t)).pos j)
            (s.pbest j)) = _
          rw [ParticleSwarm.nextPBest_of_lt hc]
        linarith [congrArg f hj.symm]
      refine ⟨j, ?_⟩
      rw [hmPSOStep_gbest, ParticleSwarm.nextGBest_of_le (not_lt.mp hlt)]
      change s.gbest = ParticleSwarm.nextPBest f ((hmPSOStep D expl f w c₁ c₂ s (ω t)).pos j)
        (s.pbest j)
      rw [ParticleSwarm.nextPBest_of_le (not_lt.mp hnot), hj]

/-- Along `hmPSOTrajectory`, `f (gbest)` coincides with `swarmMinVal f pbest`. -/
theorem f_gbest_eq_swarmMinVal_pbest_hmPSOTrajectory {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → PSOInnovation n d) :
    f (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).gbest =
      swarmMinVal f (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).pbest := by
  obtain ⟨_, _, _, hg_le_p, _, ⟨j, hj⟩⟩ :=
    hmPSOTrajectory_invariants hD expl f w c₁ c₂ hX₀ V₀ t ω
  refine le_antisymm (le_swarmMinVal_iff.mpr hg_le_p) ?_
  rw [hj]
  exact swarmMinVal_le f _ j

/-- Along `hmPSOTrajectory`, the minimum of `f` across the full `(2n + 1)`-agent ensemble equals
`f (gbest)`. -/
theorem swarmMinVal_psoEnsemble_hmPSOTrajectory {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → PSOInnovation n d) :
    swarmMinVal f (psoEnsemble (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω)) =
      f (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).gbest := by
  obtain ⟨_, _, _, hg_le_p, hp_le_x, _⟩ :=
    hmPSOTrajectory_invariants hD expl f w c₁ c₂ hX₀ V₀ t ω
  refine le_antisymm (swarmMinVal_le f _ (Sum.inr (Sum.inr ()))) (le_swarmMinVal_iff.mpr ?_)
  rintro (i | (i | _))
  · exact (hg_le_p i).trans (hp_le_x i)
  · exact hg_le_p i
  · exact le_rfl

/-- Every step of `hmPSOTrajectory` produces an antitone global-best objective value. -/
theorem f_hmPSOTrajectory_gbest_succ_le {d n : ℕ} [NeZero n]
    (D : Set (EuclideanSpace ℝ (Fin d))) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → PSOInnovation n d) :
    f (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ (t + 1) ω).gbest ≤
      f (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).gbest := by
  rw [hmPSOTrajectory_succ, hmPSOStep_gbest]
  exact ParticleSwarm.f_nextGBest_le_curr f _ _

/-- Restricted PSO state space whose position, personal-best, and global-best entries are typed in
the subspace `↥D`, enabling direct Borel measurability when `f` is only `ContinuousOn f D`. -/
private abbrev PSORestrictedState {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) : Type :=
  (Fin n → ↥D) × (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ↥D) × ↥D

private def psoEmbedState {d n : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (r : PSORestrictedState D n) :
    ParticleSwarm.SwarmState (Fin n) (EuclideanSpace ℝ (Fin d)) :=
  { pos := fun i ↦ (r.1 i).1
    vel := r.2.1
    pbest := fun i ↦ (r.2.2.1 i).1
    gbest := r.2.2.2.1 }

private def hmPSORestrictedStep {d n : ℕ} [NeZero n] {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) (hne : D.Nonempty) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (r : PSORestrictedState D n) (ξ : PSOInnovation n d) : PSORestrictedState D n :=
  let v' : Fin n → EuclideanSpace ℝ (Fin d) := psoNextVel w c₁ c₂ ξ.1.1 ξ.1.2 (psoEmbedState r)
  let xSub : Fin n → ↥D := fun i ↦
    ⟨hmPSOPosUpdate D expl i ((r.1 i).1 + v' i) (ξ.2 i),
      hmPSOPosUpdate_mem hD hne expl i _ _⟩
  let pSub : Fin n → ↥D := fun i ↦
    ⟨ParticleSwarm.nextPBest f (xSub i).1 (r.2.2.1 i).1,
      ParticleSwarm.nextPBest_mem f (xSub i).2 (r.2.2.1 i).2⟩
  let gSub : ↥D :=
    ⟨ParticleSwarm.nextGBest f (fun i ↦ (pSub i).1) r.2.2.2.1,
      ParticleSwarm.nextGBest_mem f (fun i ↦ (pSub i).2) r.2.2.2.2⟩
  (xSub, v', pSub, gSub)

private lemma psoEmbedState_hmPSORestrictedStep {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (hne : D.Nonempty)
    (expl : Set (Fin n)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    (r : PSORestrictedState D n) (ξ : PSOInnovation n d) :
    psoEmbedState (hmPSORestrictedStep hD hne expl f w c₁ c₂ r ξ) =
      hmPSOStep D expl f w c₁ c₂ (psoEmbedState r) ξ := rfl

private lemma measurable_nextPBest_sub {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) :
    Measurable (fun q : ↥D × ↥D ↦
      (⟨ParticleSwarm.nextPBest f q.1.1 q.2.1,
        ParticleSwarm.nextPBest_mem f q.1.2 q.2.2⟩ : ↥D)) := by
  classical
  have hf_meas : Measurable (D.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  have hS : MeasurableSet {q : ↥D × ↥D | D.domRestrict f q.1 < D.domRestrict f q.2} :=
    measurableSet_lt (hf_meas.comp measurable_fst) (hf_meas.comp measurable_snd)
  have heq : (fun q : ↥D × ↥D ↦
        (⟨ParticleSwarm.nextPBest f q.1.1 q.2.1,
          ParticleSwarm.nextPBest_mem f q.1.2 q.2.2⟩ : ↥D)) =
      fun q ↦ if q ∈ {q' : ↥D × ↥D | D.domRestrict f q'.1 < D.domRestrict f q'.2}
        then q.1 else q.2 := by
    funext q
    apply Subtype.ext
    by_cases hlt : f q.1.1 < f q.2.1
    · have hmem : q ∈ {q' : ↥D × ↥D | D.domRestrict f q'.1 < D.domRestrict f q'.2} := hlt
      rw [ite_eq_left hmem]
      exact ParticleSwarm.nextPBest_of_lt hlt
    · have hnot : q ∉ {q' : ↥D × ↥D | D.domRestrict f q'.1 < D.domRestrict f q'.2} := hlt
      rw [ite_eq_right hnot]
      exact ParticleSwarm.nextPBest_of_le (not_lt.mp hlt)
  rw [heq]
  exact Measurable.ite hS measurable_fst measurable_snd

private lemma measurableSet_bestParticleIdx_sub {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f D) (i : Fin n) :
    MeasurableSet {P : Fin n → ↥D |
      ParticleSwarm.bestParticleIdx f (fun j ↦ (P j).1) = i} := by
  have hf_meas : Measurable (D.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  have hcoord : ∀ j : Fin n, Measurable (fun P : Fin n → ↥D ↦ f (P j).1) :=
    fun j ↦ hf_meas.comp (measurable_pi_apply j)
  have heq : {P : Fin n → ↥D | ParticleSwarm.bestParticleIdx f (fun j ↦ (P j).1) = i} =
      (⋂ j : Fin n, {P : Fin n → ↥D | f (P i).1 ≤ f (P j).1}) ∩
        ⋂ j : {j : Fin n // j < i}, {P : Fin n → ↥D | f (P i).1 < f (P j.1).1} := by
    ext P
    simp [ParticleSwarm.bestParticleIdx_eq_iff]
  rw [heq]
  exact (MeasurableSet.iInter fun j ↦ measurableSet_le (hcoord i) (hcoord j)).inter
    (MeasurableSet.iInter fun j ↦ measurableSet_lt (hcoord i) (hcoord j.1))

private lemma measurable_nextGBest_sub {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f D) :
    Measurable (fun q : (Fin n → ↥D) × ↥D ↦
      (⟨ParticleSwarm.nextGBest f (fun j ↦ (q.1 j).1) q.2.1,
        ParticleSwarm.nextGBest_mem f (fun j ↦ (q.1 j).2) q.2.2⟩ : ↥D)) := by
  classical
  have hf_meas : Measurable (D.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  let cand : (Fin n → ↥D) × ↥D → ↥D :=
    fun q ↦ q.1 (ParticleSwarm.bestParticleIdx f (fun j ↦ (q.1 j).1))
  have hcand : Measurable cand :=
    measurable_select_of_measurableSet_fiber
      (Y := fun (q : (Fin n → ↥D) × ↥D) (i : Fin n) ↦ q.1 i)
      (idx := fun q : (Fin n → ↥D) × ↥D ↦
        ParticleSwarm.bestParticleIdx f (fun j ↦ (q.1 j).1))
      (fun i ↦ (measurable_pi_apply i).comp measurable_fst)
      (fun i ↦ (measurableSet_bestParticleIdx_sub hf i).preimage measurable_fst)
  have hS : MeasurableSet {q : (Fin n → ↥D) × ↥D |
      D.domRestrict f (cand q) < D.domRestrict f q.2} :=
    measurableSet_lt (hf_meas.comp hcand) (hf_meas.comp measurable_snd)
  have heq : (fun q : (Fin n → ↥D) × ↥D ↦
        (⟨ParticleSwarm.nextGBest f (fun j ↦ (q.1 j).1) q.2.1,
          ParticleSwarm.nextGBest_mem f (fun j ↦ (q.1 j).2) q.2.2⟩ : ↥D)) =
      fun q ↦ if q ∈ {q' : (Fin n → ↥D) × ↥D |
        D.domRestrict f (cand q') < D.domRestrict f q'.2} then cand q else q.2 := by
    funext q
    apply Subtype.ext
    by_cases hlt : f (cand q).1 < f q.2.1
    · have hmem : q ∈ {q' : (Fin n → ↥D) × ↥D |
        D.domRestrict f (cand q') < D.domRestrict f q'.2} := hlt
      rw [ite_eq_left hmem]
      exact ParticleSwarm.nextGBest_of_lt (f := f) (P := fun j ↦ (q.1 j).1) (g := q.2.1) hlt
    · have hnot : q ∉ {q' : (Fin n → ↥D) × ↥D |
        D.domRestrict f (cand q') < D.domRestrict f q'.2} := hlt
      rw [ite_eq_right hnot]
      exact ParticleSwarm.nextGBest_of_le (f := f) (P := fun j ↦ (q.1 j).1) (g := q.2.1)
        (not_lt.mp hlt)
  rw [heq]
  exact Measurable.ite hS hcand measurable_snd

private lemma measurable_hmPSORestrictedStep {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (hne : D.Nonempty)
    (expl : Set (Fin n)) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (w c₁ c₂ : ℝ) :
    Measurable (Function.uncurry (hmPSORestrictedStep hD hne expl f w c₁ c₂)) := by
  let Z := PSORestrictedState D n × PSOInnovation n d
  have hpos_i : ∀ i : Fin n, Measurable (fun z : Z ↦ (z.1.1 i).1) :=
    fun i ↦ measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst.fst)
  have hvel_i : ∀ i : Fin n, Measurable (fun z : Z ↦ z.1.2.1 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_fst.snd.fst
  have hpbest_sub : ∀ i : Fin n, Measurable (fun z : Z ↦ z.1.2.2.1 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_fst.snd.snd.fst
  have hpbest_i : ∀ i : Fin n, Measurable (fun z : Z ↦ (z.1.2.2.1 i).1) :=
    fun i ↦ measurable_subtype_coe.comp (hpbest_sub i)
  have hgbest_sub : Measurable (fun z : Z ↦ z.1.2.2.2) := measurable_fst.snd.snd.snd
  have hgbest : Measurable (fun z : Z ↦ z.1.2.2.2.1) := measurable_subtype_coe.comp hgbest_sub
  have hu₁_i : ∀ i : Fin n, Measurable (fun z : Z ↦ z.2.1.1 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_snd.fst.fst
  have hu₂_i : ∀ i : Fin n, Measurable (fun z : Z ↦ z.2.1.2 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_snd.fst.snd
  have hw_i : ∀ i : Fin n, Measurable (fun z : Z ↦ z.2.2 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_snd.snd
  have hv'_i : ∀ i : Fin n, Measurable
      (fun z : Z ↦ psoNextVel w c₁ c₂ z.2.1.1 z.2.1.2 (psoEmbedState z.1) i) := fun i ↦ by
    simp only [psoNextVel_def, psoEmbedState]
    exact (((hvel_i i).const_smul w).add
      ((Measurable.hadamard (hu₁_i i) ((hpbest_i i).sub (hpos_i i))).const_smul c₁)).add
        ((Measurable.hadamard (hu₂_i i) (hgbest.sub (hpos_i i))).const_smul c₂)
  have hv' : Measurable (fun z : Z ↦ psoNextVel w c₁ c₂ z.2.1.1 z.2.1.2 (psoEmbedState z.1)) :=
    Measurable.of_eval hv'_i
  have hxSub_i : ∀ i : Fin n, Measurable (fun z : Z ↦
      (⟨hmPSOPosUpdate D expl i ((z.1.1 i).1 +
          psoNextVel w c₁ c₂ z.2.1.1 z.2.1.2 (psoEmbedState z.1) i) (z.2.2 i),
        hmPSOPosUpdate_mem hD hne expl i _ _⟩ : ↥D)) := fun i ↦
    ((measurable_hmPSOPosUpdate D expl i).comp
      (((hpos_i i).add (hv'_i i)).prodMk (hw_i i))).subtype_mk
  have hxSub : Measurable (fun z : Z ↦ fun i : Fin n ↦
      (⟨hmPSOPosUpdate D expl i ((z.1.1 i).1 +
          psoNextVel w c₁ c₂ z.2.1.1 z.2.1.2 (psoEmbedState z.1) i) (z.2.2 i),
        hmPSOPosUpdate_mem hD hne expl i _ _⟩ : ↥D)) :=
    Measurable.of_eval hxSub_i
  have hpSub_i : ∀ i : Fin n, Measurable (fun z : Z ↦
      (⟨ParticleSwarm.nextPBest f
          (hmPSOPosUpdate D expl i ((z.1.1 i).1 +
            psoNextVel w c₁ c₂ z.2.1.1 z.2.1.2 (psoEmbedState z.1) i) (z.2.2 i))
          (z.1.2.2.1 i).1,
        ParticleSwarm.nextPBest_mem f (hmPSOPosUpdate_mem hD hne expl i _ _)
          (z.1.2.2.1 i).2⟩ : ↥D)) := fun i ↦
    (measurable_nextPBest_sub hf).comp ((hxSub_i i).prodMk (hpbest_sub i))
  have hpSub : Measurable (fun z : Z ↦ fun i : Fin n ↦
      (⟨ParticleSwarm.nextPBest f
          (hmPSOPosUpdate D expl i ((z.1.1 i).1 +
            psoNextVel w c₁ c₂ z.2.1.1 z.2.1.2 (psoEmbedState z.1) i) (z.2.2 i))
          (z.1.2.2.1 i).1,
        ParticleSwarm.nextPBest_mem f (hmPSOPosUpdate_mem hD hne expl i _ _)
          (z.1.2.2.1 i).2⟩ : ↥D)) :=
    Measurable.of_eval hpSub_i
  have hgSub := (measurable_nextGBest_sub (n := n) hf).comp (hpSub.prodMk hgbest_sub)
  exact hxSub.prodMk (hv'.prodMk (hpSub.prodMk hgSub))

private def hmPSORestrictedTraj {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → PSOInnovation n d) → PSORestrictedState D n
  | 0, _ =>
    (fun i ↦ ⟨X₀ i, hX₀ i⟩, V₀, fun i ↦ ⟨X₀ i, hX₀ i⟩,
      ⟨X₀ (ParticleSwarm.bestParticleIdx f X₀), hX₀ _⟩)
  | t + 1, ω =>
    hmPSORestrictedStep hD ⟨X₀ 0, hX₀ 0⟩ expl f w c₁ c₂
      (hmPSORestrictedTraj hD expl f w c₁ c₂ hX₀ V₀ t ω) (ω t)

private lemma psoEmbedState_hmPSORestrictedTraj {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → PSOInnovation n d) :
    psoEmbedState (hmPSORestrictedTraj hD expl f w c₁ c₂ hX₀ V₀ t ω) =
      hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [hmPSORestrictedTraj, hmPSOTrajectory_succ, ← ih]
    rfl

private lemma adapted_hmPSORestrictedTraj {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (w c₁ c₂ : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Adapted (innovationFiltration (PSOInnovation n d))
      (hmPSORestrictedTraj hD expl f w c₁ c₂ hX₀ V₀) :=
  adapted_rec_innovationFiltration
    (fun i ↦ ⟨X₀ i, hX₀ i⟩, V₀, fun i ↦ ⟨X₀ i, hX₀ i⟩,
      ⟨X₀ (ParticleSwarm.bestParticleIdx f X₀), hX₀ _⟩)
    (fun _ ↦ measurable_hmPSORestrictedStep hD ⟨X₀ 0, hX₀ 0⟩ expl hf w c₁ c₂)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Position vectors along `hmPSOTrajectory` form an `innovationFiltration`-adapted process. -/
theorem hmPSO_adapted_pos {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (w c₁ c₂ : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Adapted (innovationFiltration (PSOInnovation n d))
      (fun t ω ↦ (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).pos) := by
  have hadapt := adapted_hmPSORestrictedTraj hD expl hf w c₁ c₂ hX₀ V₀
  intro t
  dsimp only
  have heq : (fun ω ↦ (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).pos) =
      (fun r : PSORestrictedState D n ↦ fun i ↦ (r.1 i).1) ∘
        hmPSORestrictedTraj hD expl f w c₁ c₂ hX₀ V₀ t := by
    ext ω i
    rw [← psoEmbedState_hmPSORestrictedTraj hD expl f w c₁ c₂ hX₀ V₀ t ω]
    rfl
  rw [heq]
  exact (Measurable.of_eval fun i ↦
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst)).comp (hadapt t)

/-- Velocity vectors along `hmPSOTrajectory` form an `innovationFiltration`-adapted process. -/
theorem hmPSO_adapted_vel {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (w c₁ c₂ : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Adapted (innovationFiltration (PSOInnovation n d))
      (fun t ω ↦ (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).vel) := by
  have hadapt := adapted_hmPSORestrictedTraj hD expl hf w c₁ c₂ hX₀ V₀
  intro t
  dsimp only
  have heq : (fun ω ↦ (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).vel) =
      (fun r : PSORestrictedState D n ↦ r.2.1) ∘
        hmPSORestrictedTraj hD expl f w c₁ c₂ hX₀ V₀ t := by
    ext ω i
    rw [← psoEmbedState_hmPSORestrictedTraj hD expl f w c₁ c₂ hX₀ V₀ t ω]
    rfl
  rw [heq]
  exact measurable_snd.fst.comp (hadapt t)

/-- Personal-best vectors along `hmPSOTrajectory` form an `innovationFiltration`-adapted
process. -/
theorem hmPSO_adapted_pbest {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (w c₁ c₂ : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Adapted (innovationFiltration (PSOInnovation n d))
      (fun t ω ↦ (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).pbest) := by
  have hadapt := adapted_hmPSORestrictedTraj hD expl hf w c₁ c₂ hX₀ V₀
  intro t
  dsimp only
  have heq : (fun ω ↦ (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).pbest) =
      (fun r : PSORestrictedState D n ↦ fun i ↦ (r.2.2.1 i).1) ∘
        hmPSORestrictedTraj hD expl f w c₁ c₂ hX₀ V₀ t := by
    ext ω i
    rw [← psoEmbedState_hmPSORestrictedTraj hD expl f w c₁ c₂ hX₀ V₀ t ω]
    rfl
  rw [heq]
  exact (Measurable.of_eval fun i ↦
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd.snd.fst)).comp
      (hadapt t)

/-- Global-best positions along `hmPSOTrajectory` form an `innovationFiltration`-adapted
process. -/
theorem hmPSO_adapted_gbest {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (w c₁ c₂ : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Adapted (innovationFiltration (PSOInnovation n d))
      (fun t ω ↦ (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).gbest) := by
  have hadapt := adapted_hmPSORestrictedTraj hD expl hf w c₁ c₂ hX₀ V₀
  intro t
  dsimp only
  have heq : (fun ω ↦ (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).gbest) =
      (fun r : PSORestrictedState D n ↦ r.2.2.2.1) ∘
        hmPSORestrictedTraj hD expl f w c₁ c₂ hX₀ V₀ t := by
    ext ω
    rw [← psoEmbedState_hmPSORestrictedTraj hD expl f w c₁ c₂ hX₀ V₀ t ω]
    rfl
  rw [heq]
  exact (measurable_subtype_coe.comp measurable_snd.snd.snd).comp (hadapt t)

/-- The full `(2n + 1)`-agent ensemble `psoEnsemble ∘ hmPSOTrajectory` is adapted to
`innovationFiltration (PSOInnovation n d)`. -/
theorem hmPSO_adapted_psoEnsemble {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (w c₁ c₂ : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Adapted (innovationFiltration (PSOInnovation n d))
      (fun t ω ↦ psoEnsemble (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω)) := by
  intro t
  refine (@measurable_pi_iff _ _ _ (innovationFiltration (PSOInnovation n d) t) _ _).mpr ?_
  rintro (i | (i | u))
  · exact (measurable_pi_apply i).comp (hmPSO_adapted_pos hD expl hf w c₁ c₂ hX₀ V₀ t)
  · exact (measurable_pi_apply i).comp (hmPSO_adapted_pbest hD expl hf w c₁ c₂ hX₀ V₀ t)
  · exact hmPSO_adapted_gbest hD expl hf w c₁ c₂ hX₀ V₀ t

end EnsembleInvariantsAndMeasurability

/-! ### 3. Verification of `(C1)`–`(C3)` and Global Convergence of `hmPSO` and `mPSO` -/

section ConvergenceTheorems

/-- **Condition `(C1)` for `hmPSO`**: when `D` is compact and `X₀` lies in `D`, every agent in the
`(2n + 1)`-agent ensemble of `hmPSOTrajectory` stays in `D` at all times `t`. -/
theorem hmPSO_isDomainInvariant {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsDomainInvariantSwarm D
      (fun t ω ↦ psoEnsemble (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω)) := by
  rw [isDomainInvariantSwarm_iff]
  intro t ω idx
  obtain ⟨hpos, hpbest, hgbest, _, _, _⟩ :=
    hmPSOTrajectory_invariants hD expl f w c₁ c₂ hX₀ V₀ t ω
  rcases idx with i | (i | _)
  · exact hpos i
  · exact hpbest i
  · exact hgbest

/-- **Condition `(C1)` for `mPSO`**. -/
theorem mPSO_isDomainInvariant {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsDomainInvariantSwarm D
      (fun t ω ↦ psoEnsemble (mPSOTrajectory D f w c₁ c₂ X₀ V₀ t ω)) :=
  hmPSO_isDomainInvariant hD Set.univ f w c₁ c₂ hX₀ V₀

/-- **Condition `(C3)` for `hmPSO`**: when `D` is compact and `X₀` lies in `D`, the ensemble
minimum objective value along `hmPSOTrajectory` is non-increasing along every sample path (and hence
almost surely under any measure `μ`). -/
theorem hmPSO_isTimeImproving {d n : ℕ} [NeZero n]
    (μ : Measure (ℕ → PSOInnovation n d))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsTimeImprovingSwarm μ f
      (fun t ω ↦ psoEnsemble (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω)) := by
  rw [isTimeImprovingSwarm_iff]
  intro t
  refine Eventually.of_forall fun ω ↦ ?_
  rw [swarmMinVal_psoEnsemble_hmPSOTrajectory hD expl f w c₁ c₂ hX₀ V₀ (t + 1) ω,
    swarmMinVal_psoEnsemble_hmPSOTrajectory hD expl f w c₁ c₂ hX₀ V₀ t ω]
  exact f_hmPSOTrajectory_gbest_succ_le D expl f w c₁ c₂ X₀ V₀ t ω

/-- **Condition `(C3)` for `mPSO`**. -/
theorem mPSO_isTimeImproving {d n : ℕ} [NeZero n]
    (μ : Measure (ℕ → PSOInnovation n d))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w c₁ c₂ : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsTimeImprovingSwarm μ f
      (fun t ω ↦ psoEnsemble (mPSOTrajectory D f w c₁ c₂ X₀ V₀ t ω)) :=
  hmPSO_isTimeImproving μ hD Set.univ f w c₁ c₂ hX₀ V₀

/-- Shared exploration proof for `hmPSO` under any i.i.d. per-agent perturbation law `νW` admitting
a uniform positive lower density on `D`. -/
private lemma hmPSO_isExploratory_of_noiseLaw {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {expl : Set (Fin n)} (hexpl : expl.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (w c₁ c₂ : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d))
    {νW : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure νW]
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ} (hα : 0 < α)
    (hνW_eq : νW = volume.withDensity (fun z ↦ ENNReal.ofReal (p z)))
    (hp : HasUniformLowerDensityOn D α p) :
    IsExploratorySwarm
      (Measure.infinitePi fun _ : ℕ ↦
        (psoUniformPairMeasure n d).prod (Measure.pi fun _ : Fin n ↦ νW))
      (innovationFiltration (PSOInnovation n d)) D f
      (fun t ω ↦ psoEnsemble (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω)) := by
  obtain ⟨i₀, hi₀⟩ := hexpl
  have hne : D.Nonempty := ⟨X₀ 0, hX₀ 0⟩
  let Ξ₁ := (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))
  let Ξ₂ := Fin n → EuclideanSpace ℝ (Fin d)
  let ν₂ : Measure Ξ₂ := Measure.pi fun _ : Fin n ↦ νW
  let μ := Measure.infinitePi fun _ : ℕ ↦ (psoUniformPairMeasure n d).prod ν₂
  let 𝒢 : ℕ → MeasurableSpace (ℕ → PSOInnovation n d) := splitInnovationSigma Ξ₁ Ξ₂
  let X' : ℕ → (ℕ → PSOInnovation n d) → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).pos i₀ +
      psoNextVel w c₁ c₂ (ω t).1.1 (ω t).1.2 (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω) i₀
  let W : ℕ → (ℕ → PSOInnovation n d) → EuclideanSpace ℝ (Fin d) := fun t ω ↦ (ω t).2 i₀
  have h0_mem : ∀ ω idx, psoEnsemble (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ 0 ω) idx ∈ D :=
    fun ω idx ↦ hmPSO_isDomainInvariant hD expl f w c₁ c₂ hX₀ V₀ 0 ω idx
  have hproj : ∀ t ω idx, ∃ z,
      psoEnsemble (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ (t + 1) ω) idx =
        CompactProjection.metricProjection D z := by
    intro t ω idx
    have hmem : psoEnsemble (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ (t + 1) ω) idx ∈ D :=
      hmPSO_isDomainInvariant hD expl f w c₁ c₂ hX₀ V₀ (t + 1) ω idx
    exact ⟨_, (CompactProjection.metricProjection_eq_self hD hmem).symm⟩
  have hX'_meas (t : ℕ) : Measurable[𝒢 t] (X' t) := by
    have hpos : Measurable[𝒢 t]
        (fun ω ↦ (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).pos i₀) :=
      measurable_of_innovationFiltration_splitInnovationSigma
        ((measurable_pi_apply i₀).comp (hmPSO_adapted_pos hD expl hf w c₁ c₂ hX₀ V₀ t))
    have hvel : Measurable[𝒢 t]
        (fun ω ↦ (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).vel i₀) :=
      measurable_of_innovationFiltration_splitInnovationSigma
        ((measurable_pi_apply i₀).comp (hmPSO_adapted_vel hD expl hf w c₁ c₂ hX₀ V₀ t))
    have hpbest : Measurable[𝒢 t]
        (fun ω ↦ (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).pbest i₀) :=
      measurable_of_innovationFiltration_splitInnovationSigma
        ((measurable_pi_apply i₀).comp (hmPSO_adapted_pbest hD expl hf w c₁ c₂ hX₀ V₀ t))
    have hgbest : Measurable[𝒢 t]
        (fun ω ↦ (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).gbest) :=
      measurable_of_innovationFiltration_splitInnovationSigma
        (hmPSO_adapted_gbest hD expl hf w c₁ c₂ hX₀ V₀ t)
    have hu₁ : Measurable[𝒢 t] (fun ω : ℕ → PSOInnovation n d ↦ (ω t).1.1 i₀) :=
      (measurable_pi_apply i₀).comp (measurable_fst.comp (measurable_fst_splitInnovationSigma t))
    have hu₂ : Measurable[𝒢 t] (fun ω : ℕ → PSOInnovation n d ↦ (ω t).1.2 i₀) :=
      (measurable_pi_apply i₀).comp (measurable_snd.comp (measurable_fst_splitInnovationSigma t))
    dsimp only [X']
    simp only [psoNextVel_def]
    exact hpos.add
      (((hvel.const_smul w).add
        ((measurable_hadamard.comp (hu₁.prodMk (hpbest.sub hpos))).const_smul c₁)).add
          ((measurable_hadamard.comp (hu₂.prodMk (hgbest.sub hpos))).const_smul c₂))
  have hW_meas (t : ℕ) : Measurable (W t) :=
    (measurable_pi_apply i₀).comp
      (measurable_snd.comp (measurable_pi_apply (a := t)))
  have hindep (t : ℕ) :
      ProbabilityTheory.Indep (𝒢 t) (MeasurableSpace.comap (W t) inferInstance) μ := by
    refine indep_of_indep_of_le_right
      (indep_splitInnovationSigma_snd (psoUniformPairMeasure n d) ν₂ t) ?_
    have hcomp : W t = (fun v : Ξ₂ ↦ v i₀) ∘ (fun ω : ℕ → PSOInnovation n d ↦ (ω t).2) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply i₀).comap_le
  have hlaw (t : ℕ) : μ.map (W t) = volume.withDensity (fun z ↦ ENNReal.ofReal (p z)) := by
    have hsnd : Measurable (fun ω : ℕ → PSOInnovation n d ↦ (ω t).2) :=
      measurable_snd.comp (measurable_pi_apply t)
    have hcomp : W t = Function.eval i₀ ∘ (fun ω : ℕ → PSOInnovation n d ↦ (ω t).2) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i₀) hsnd,
      map_snd_infinitePi_prod (psoUniformPairMeasure n d) ν₂ t,
      (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin n ↦ νW) i₀).map_eq, hνW_eq]
  have hmod (t : ℕ) (ω : ℕ → PSOInnovation n d) :
      psoEnsemble (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ (t + 1) ω) (Sum.inl i₀) =
        ppUpdate D (X' t ω) (W t ω) := by
    rw [psoEnsemble_inl, hmPSOTrajectory_succ, hmPSOStep_pos, hmPSOPosUpdate_of_mem D hi₀]
  exact (isDomainInvariant_and_isExploratory_of_const_pp hD hne f h0_mem hproj
    (fun t ↦ le_splitInnovationSigma Ξ₁ Ξ₂ t) (fun t ↦ splitInnovationSigma_le Ξ₁ Ξ₂ t)
    (fun _ ↦ Sum.inl i₀) hX'_meas hW_meas hindep hα hlaw (fun _ ↦ hp) hmod).2

/-- **Condition `(C2)` for `hmPSO` under Gaussian perturbations**: when `D` is compact, `f` is
continuous on `D`, `expl` is nonempty, `0 < σ`, and `X₀` lies in `D`, the `(2n + 1)`-agent ensemble
of `hmPSOTrajectory` satisfies `IsExploratorySwarm` under `mPSOMeasure n d σ`. -/
theorem hmPSO_isExploratory {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {expl : Set (Fin n)} (hexpl : expl.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (w c₁ c₂ : ℝ)
    {σ : ℝ} (hσ : 0 < σ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsExploratorySwarm (mPSOMeasure n d σ) (innovationFiltration (PSOInnovation n d)) D f
      (fun t ω ↦ psoEnsemble (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω)) := by
  obtain ⟨α, hα, hp⟩ := exists_hasUniformLowerDensityOn_multivariateGaussian hD hσ
  rw [mPSOMeasure_def]
  exact hmPSO_isExploratory_of_noiseLaw hD hexpl hf w c₁ c₂ hX₀ V₀ hα
    (multivariateGaussian_zero_smul_one_eq_withDensity hσ) hp

/-- **Condition `(C2)` for `mPSO` under Gaussian perturbations**. -/
theorem mPSO_isExploratory {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (w c₁ c₂ : ℝ)
    {σ : ℝ} (hσ : 0 < σ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsExploratorySwarm (mPSOMeasure n d σ) (innovationFiltration (PSOInnovation n d)) D f
      (fun t ω ↦ psoEnsemble (mPSOTrajectory D f w c₁ c₂ X₀ V₀ t ω)) :=
  hmPSO_isExploratory hD Set.univ_nonempty hf w c₁ c₂ hσ hX₀ V₀

/-- **Almost-sure global convergence of Heterogeneous Perturbation-Projection PSO (`hmPSO`,
Section IV)**: if `D` is compact, `f` is continuous on `D` with at least one global minimizer in
`interior D`, `expl` is nonempty, `0 < σ`, and `X₀` lies in `D`, then `f (gbest)` along
`hmPSOTrajectory` converges almost surely to `sInf (f '' D)` under `mPSOMeasure n d σ`. -/
theorem hmPSO_ae_tendsto_sInf
    {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {expl : Set (Fin n)} (hexpl : expl.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (hmin : ∃ x₀ ∈ interior D, IsMinOn f D x₀)
    (w c₁ c₂ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (hX₀ : ∀ i, X₀ i ∈ D) :
    ∀ᵐ ω ∂mPSOMeasure n d σ,
      Filter.Tendsto (fun t ↦ f (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).gbest)
        Filter.atTop (nhds (sInf (f '' D))) := by
  have hae := ae_tendsto_swarmMinVal_sInf hD hf hmin
    (hmPSO_adapted_psoEnsemble hD expl hf w c₁ c₂ hX₀ V₀)
    (hmPSO_isDomainInvariant hD expl f w c₁ c₂ hX₀ V₀)
    (hmPSO_isExploratory hD hexpl hf w c₁ c₂ hσ hX₀ V₀)
    (hmPSO_isTimeImproving (mPSOMeasure n d σ) hD expl f w c₁ c₂ hX₀ V₀)
  filter_upwards [hae] with ω hω
  simpa only [swarmMinVal_psoEnsemble_hmPSOTrajectory hD expl f w c₁ c₂ hX₀ V₀ _ ω] using hω

/-- **Proposition 3.1 (``) — Almost-sure global convergence of `mPSO`**: if `f` is
continuous on a compact subset `D ⊆ EuclideanSpace ℝ (Fin d)` and attains its minimum on `D` at
least once in `interior D`, then for any `0 < σ` and initial positions `X₀` in `D`, the global-best
value `f (gbest)` of `mPSO` converges almost surely to `sInf (f '' D)`. -/
theorem mPSO_ae_tendsto_sInf
    {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (hmin : ∃ x₀ ∈ interior D, IsMinOn f D x₀)
    (w c₁ c₂ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (hX₀ : ∀ i, X₀ i ∈ D) :
    ∀ᵐ ω ∂mPSOMeasure n d σ,
      Filter.Tendsto (fun t ↦ f (mPSOTrajectory D f w c₁ c₂ X₀ V₀ t ω).gbest)
        Filter.atTop (nhds (sInf (f '' D))) :=
  hmPSO_ae_tendsto_sInf hD Set.univ_nonempty hf hmin w c₁ c₂ hσ X₀ V₀ hX₀

/-- Companion personal-best minimum convergence for `mPSO`: under the hypotheses of Proposition 3.1,
`swarmMinVal f (mPSOTrajectory D f w c₁ c₂ X₀ V₀ t ω).pbest` converges almost surely to
`sInf (f '' D)`. -/
theorem mPSO_pbest_ae_tendsto_sInf
    {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (hmin : ∃ x₀ ∈ interior D, IsMinOn f D x₀)
    (w c₁ c₂ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (hX₀ : ∀ i, X₀ i ∈ D) :
    ∀ᵐ ω ∂mPSOMeasure n d σ,
      Filter.Tendsto (fun t ↦ swarmMinVal f (mPSOTrajectory D f w c₁ c₂ X₀ V₀ t ω).pbest)
        Filter.atTop (nhds (sInf (f '' D))) := by
  filter_upwards [mPSO_ae_tendsto_sInf hD hf hmin w c₁ c₂ hσ X₀ V₀ hX₀] with ω hω
  have hfun : (fun t ↦ swarmMinVal f (mPSOTrajectory D f w c₁ c₂ X₀ V₀ t ω).pbest) =
      fun t ↦ f (mPSOTrajectory D f w c₁ c₂ X₀ V₀ t ω).gbest :=
    funext fun t ↦ (f_gbest_eq_swarmMinVal_pbest_hmPSOTrajectory hD Set.univ f w c₁ c₂ hX₀ V₀
      t ω).symm
  rwa [hfun]

/-- Specialization of `hmPSO_ae_tendsto_sInf` to the canonical first-half exploration split
`psoFirstHalf n` whenever `2 ≤ n`. -/
theorem hmPSO_firstHalf_ae_tendsto_sInf
    {d n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (hmin : ∃ x₀ ∈ interior D, IsMinOn f D x₀)
    (w c₁ c₂ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (hX₀ : ∀ i, X₀ i ∈ D) :
    ∀ᵐ ω ∂mPSOMeasure n d σ,
      Filter.Tendsto
        (fun t ↦ f (hmPSOTrajectory D (psoFirstHalf n) f w c₁ c₂ X₀ V₀ t ω).gbest)
        Filter.atTop (nhds (sInf (f '' D))) :=
  hmPSO_ae_tendsto_sInf hD (psoFirstHalf_nonempty hn) hf hmin w c₁ c₂ hσ X₀ V₀ hX₀

/-- **Condition `(C2)` for `hmPSO` under heavy-tailed scaled Student-$t$ perturbations**
(`0 < σ`, `2 < df`, Section V-C(ii)). -/
theorem studentTMPSO_hm_isExploratory {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {expl : Set (Fin n)} (hexpl : expl.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (w c₁ c₂ : ℝ)
    {σ df : ℝ} (hσ : 0 < σ) (hdf : 2 < df)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsExploratorySwarm (mPSOStudentTMeasure n d σ df)
      (innovationFiltration (PSOInnovation n d)) D f
      (fun t ω ↦ psoEnsemble (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω)) := by
  let _ : IsProbabilityMeasure (scaledStudentTMeasure d σ df) :=
    isProbabilityMeasure_scaledStudentTMeasure d σ (lt_trans zero_lt_two hdf)
  obtain ⟨α, hα, hp⟩ := exists_hasUniformLowerDensityOn_scaledStudentT hD hσ hdf
  rw [mPSOStudentTMeasure_def]
  exact hmPSO_isExploratory_of_noiseLaw hD hexpl hf w c₁ c₂ hX₀ V₀ hα
    (scaledStudentTMeasure_eq_withDensity d hσ hdf) hp

/-- **Almost-sure global convergence of `hmPSO` under heavy-tailed scaled Student-$t$
perturbations** (`0 < σ`, `2 < df`, Section V-C(ii)). -/
theorem studentTMPSO_hm_ae_tendsto_sInf
    {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {expl : Set (Fin n)} (hexpl : expl.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (hmin : ∃ x₀ ∈ interior D, IsMinOn f D x₀)
    (w c₁ c₂ : ℝ) {σ df : ℝ} (hσ : 0 < σ) (hdf : 2 < df)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (hX₀ : ∀ i, X₀ i ∈ D) :
    ∀ᵐ ω ∂mPSOStudentTMeasure n d σ df,
      Filter.Tendsto (fun t ↦ f (hmPSOTrajectory D expl f w c₁ c₂ X₀ V₀ t ω).gbest)
        Filter.atTop (nhds (sInf (f '' D))) := by
  let _ : IsProbabilityMeasure (mPSOStudentTMeasure n d σ df) :=
    isProbabilityMeasure_mPSOStudentTMeasure n d σ (lt_trans zero_lt_two hdf)
  have hae := ae_tendsto_swarmMinVal_sInf hD hf hmin
    (hmPSO_adapted_psoEnsemble hD expl hf w c₁ c₂ hX₀ V₀)
    (hmPSO_isDomainInvariant hD expl f w c₁ c₂ hX₀ V₀)
    (studentTMPSO_hm_isExploratory hD hexpl hf w c₁ c₂ hσ hdf hX₀ V₀)
    (hmPSO_isTimeImproving (mPSOStudentTMeasure n d σ df) hD expl f w c₁ c₂ hX₀ V₀)
  filter_upwards [hae] with ω hω
  simpa only [swarmMinVal_psoEnsemble_hmPSOTrajectory hD expl f w c₁ c₂ hX₀ V₀ _ ω] using hω

/-- **Almost-sure global convergence of `mPSO` under heavy-tailed scaled Student-$t$
perturbations** (`0 < σ`, `2 < df`, Section V-C(ii)). -/
theorem studentTMPSO_ae_tendsto_sInf
    {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (hmin : ∃ x₀ ∈ interior D, IsMinOn f D x₀)
    (w c₁ c₂ : ℝ) {σ df : ℝ} (hσ : 0 < σ) (hdf : 2 < df)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (hX₀ : ∀ i, X₀ i ∈ D) :
    ∀ᵐ ω ∂mPSOStudentTMeasure n d σ df,
      Filter.Tendsto (fun t ↦ f (mPSOTrajectory D f w c₁ c₂ X₀ V₀ t ω).gbest)
        Filter.atTop (nhds (sInf (f '' D))) :=
  studentTMPSO_hm_ae_tendsto_sInf hD Set.univ_nonempty hf hmin w c₁ c₂ hσ hdf X₀ V₀ hX₀

end ConvergenceTheorems

/-! ### 4. Multi-Modal Rastrigin Benchmark Instantiation (Section V Parameters) -/

section RastriginBenchmarkInstantiation

/-- **Intended-domain multi-modal instantiation for `mPSO`**: on `hypercubeBox d 5` (`[-5, 5]^d`,
`d ≥ 1`), `rastriginFun d` possesses strict suboptimal interior local minima, yet `mPSO` with the
Section V experimental parameter configuration (`n = 32`, `w = 0.729`, `c₁ = 1.5`, `c₂ = 1.5`,
Gaussian standard deviation `0.005`, variance `σ = 0.005 ^ 2`) initialized at the origin converges
almost surely to the global minimum value `0`. -/
theorem mPSO_rastrigin_paper_ae_tendsto_zero (d : ℕ) [NeZero d] :
    (∃ x_loc ∈ interior (hypercubeBox d 5),
      IsLocalMin (rastriginFun d) x_loc ∧ 0 < rastriginFun d x_loc) ∧
    ∀ᵐ ω ∂mPSOMeasure 32 d (0.005 ^ 2),
      Filter.Tendsto
        (fun t ↦ rastriginFun d
          (mPSOTrajectory (hypercubeBox d 5) (rastriginFun d) 0.729 1.5 1.5 0 0 t ω).gbest)
        Filter.atTop (nhds 0) := by
  refine ⟨exists_strict_suboptimal_localMin_rastriginFun (by norm_num : (5 / 4 : ℝ) < 5), ?_⟩
  have hconv := mPSO_ae_tendsto_sInf (n := 32)
    (isCompact_hypercubeBox d 5)
    (continuous_rastriginFun d).continuousOn
    (exists_interior_isMinOn_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) < 5))
    0.729 1.5 1.5 (by norm_num : (0 : ℝ) < 0.005 ^ 2) 0 0
    (fun _ ↦ zero_mem_hypercubeBox (by norm_num : (0 : ℝ) ≤ 5))
  rwa [sInf_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) ≤ 5)] at hconv

/-- **Intended-domain multi-modal instantiation for first-half `hmPSO`**: under the same Section V
experimental setup (`n = 32`, `w = 0.729`, `c₁ = 1.5`, `c₂ = 1.5`, `σ = 0.005 ^ 2`) on
`hypercubeBox d 5`, perturbing only the first `16` particles (`psoFirstHalf 32`) while purely
projecting the remaining `16` particles still guarantees almost-sure convergence to the global
minimum `0` of `rastriginFun d`. -/
theorem hmPSO_firstHalf_rastrigin_paper_ae_tendsto_zero (d : ℕ) [NeZero d] :
    (∃ x_loc ∈ interior (hypercubeBox d 5),
      IsLocalMin (rastriginFun d) x_loc ∧ 0 < rastriginFun d x_loc) ∧
    ∀ᵐ ω ∂mPSOMeasure 32 d (0.005 ^ 2),
      Filter.Tendsto
        (fun t ↦ rastriginFun d
          (hmPSOTrajectory (hypercubeBox d 5) (psoFirstHalf 32) (rastriginFun d)
            0.729 1.5 1.5 0 0 t ω).gbest)
        Filter.atTop (nhds 0) := by
  refine ⟨exists_strict_suboptimal_localMin_rastriginFun (by norm_num : (5 / 4 : ℝ) < 5), ?_⟩
  have hconv := hmPSO_firstHalf_ae_tendsto_sInf (n := 32) (by decide : 2 ≤ 32)
    (isCompact_hypercubeBox d 5)
    (continuous_rastriginFun d).continuousOn
    (exists_interior_isMinOn_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) < 5))
    0.729 1.5 1.5 (by norm_num : (0 : ℝ) < 0.005 ^ 2) 0 0
    (fun _ ↦ zero_mem_hypercubeBox (by norm_num : (0 : ℝ) ≤ 5))
  rwa [sInf_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) ≤ 5)] at hconv

/-- When all `n` (`n ≠ 0`) particles start at consensus position `x₀` with zero initial velocity,
the unperturbed, unprojected classical PSO trajectory `psoTrajectory` remains trapped at
`{ pos := fun _ ↦ x₀, vel := 0, pbest := fun _ ↦ x₀, gbest := x₀ }` for every step `t : ℕ`. -/
theorem psoTrajectory_const_zero_eq {d n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w c₁ c₂ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (ω : ℕ → (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) :
    psoTrajectory f w c₁ c₂ (fun _ ↦ x₀) 0 t ω =
      { pos := fun _ ↦ x₀, vel := 0, pbest := fun _ ↦ x₀, gbest := x₀ } := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [psoTrajectory_succ, ih, psoStep_def]
    have hv : psoNextVel w c₁ c₂ (ω t).1 (ω t).2
        { pos := fun _ ↦ x₀, vel := 0, pbest := fun _ ↦ x₀, gbest := x₀ } = 0 := by
      ext i j
      simp [psoNextVel_apply]
    have hp : (fun _ : Fin n ↦ ParticleSwarm.nextPBest f x₀ x₀) = fun _ ↦ x₀ :=
      funext fun _ ↦ ParticleSwarm.nextPBest_of_le le_rfl
    have hg : ParticleSwarm.nextGBest f (fun _ : Fin n ↦ x₀) x₀ = x₀ :=
      ParticleSwarm.nextGBest_of_le le_rfl
    simp [hv, hp, hg]

/-- **Escape from a strict suboptimal local minimum on multi-modal Rastrigin**: in any positive
dimension `d` (`[NeZero d]`), `rastriginFun d` admits a strict suboptimal interior local minimum
`x_loc ∈ interior (hypercubeBox d 5)` (`0 < rastriginFun d x_loc`) such that when all `32`
particles start at `x_loc` with zero initial velocity (`w = 0.729`, `c₁ = c₂ = 1.5`), classical
`psoTrajectory` stays permanently trapped at `rastriginFun d x_loc > 0`, whereas Gaussian `mPSO`,
first-half `hmPSO` (`σ = 0.005 ^ 2`), and heavy-tailed Student-$t$ `mPSO` (`σ = 0.01`,
`df ∈ {5, 10, 30, 60}`) all converge almost surely to the global minimum `0`. -/
theorem mPSO_and_hmPSO_escape_rastrigin_localMin (d : ℕ) [NeZero d] :
    ∃ x_loc ∈ interior (hypercubeBox d 5),
      IsLocalMin (rastriginFun d) x_loc ∧
      0 < rastriginFun d x_loc ∧
      (∀ (t : ℕ)
          (ω : ℕ → (Fin 32 → EuclideanSpace ℝ (Fin d)) × (Fin 32 → EuclideanSpace ℝ (Fin d))),
        rastriginFun d
          (psoTrajectory (rastriginFun d) 0.729 1.5 1.5 (fun _ ↦ x_loc) 0 t ω).gbest =
            rastriginFun d x_loc) ∧
      (∀ᵐ ω ∂mPSOMeasure 32 d (0.005 ^ 2),
        Filter.Tendsto
          (fun t ↦ rastriginFun d
            (mPSOTrajectory (hypercubeBox d 5) (rastriginFun d) 0.729 1.5 1.5
              (fun _ ↦ x_loc) 0 t ω).gbest)
          Filter.atTop (nhds 0)) ∧
      (∀ᵐ ω ∂mPSOMeasure 32 d (0.005 ^ 2),
        Filter.Tendsto
          (fun t ↦ rastriginFun d
            (hmPSOTrajectory (hypercubeBox d 5) (psoFirstHalf 32) (rastriginFun d) 0.729 1.5 1.5
              (fun _ ↦ x_loc) 0 t ω).gbest)
          Filter.atTop (nhds 0)) ∧
      (∀ m ∈ ({5, 10, 30, 60} : Finset ℕ),
        ∀ᵐ ω ∂mPSOStudentTMeasure 32 d 0.01 (m : ℝ),
          Filter.Tendsto
            (fun t ↦ rastriginFun d
              (mPSOTrajectory (hypercubeBox d 5) (rastriginFun d) 0.729 1.5 1.5
                (fun _ ↦ x_loc) 0 t ω).gbest)
            Filter.atTop (nhds 0)) := by
  obtain ⟨x_loc, hx_int, hx_loc, hx_pos⟩ :=
    exists_strict_suboptimal_localMin_rastriginFun (d := d) (r := 5) (by norm_num)
  have hx_mem : ∀ _ : Fin 32, x_loc ∈ hypercubeBox d 5 := fun _ ↦ interior_subset hx_int
  have hsInf : sInf (rastriginFun d '' hypercubeBox d 5) = 0 :=
    sInf_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) ≤ 5)
  have hmin : ∃ x₀ ∈ interior (hypercubeBox d 5), IsMinOn (rastriginFun d) (hypercubeBox d 5) x₀ :=
    exists_interior_isMinOn_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) < 5)
  refine ⟨x_loc, hx_int, hx_loc, hx_pos, fun t ω ↦ ?_, ?_, ?_, fun m hm ↦ ?_⟩
  · rw [psoTrajectory_const_zero_eq]
  · have hm := mPSO_ae_tendsto_sInf (n := 32) (isCompact_hypercubeBox d 5)
      (continuous_rastriginFun d).continuousOn hmin 0.729 1.5 1.5
      (by norm_num : (0 : ℝ) < 0.005 ^ 2) (fun _ ↦ x_loc) 0 hx_mem
    rwa [hsInf] at hm
  · have hhm := hmPSO_firstHalf_ae_tendsto_sInf (n := 32) (by decide : 2 ≤ 32)
      (isCompact_hypercubeBox d 5) (continuous_rastriginFun d).continuousOn hmin
      0.729 1.5 1.5 (by norm_num : (0 : ℝ) < 0.005 ^ 2) (fun _ ↦ x_loc) 0 hx_mem
    rwa [hsInf] at hhm
  · have hm_gt : (2 : ℝ) < m := by
      exact_mod_cast (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega : 2 < m)
    have ht := studentTMPSO_ae_tendsto_sInf (n := 32) (isCompact_hypercubeBox d 5)
      (continuous_rastriginFun d).continuousOn hmin 0.729 1.5 1.5
      (by norm_num : (0 : ℝ) < 0.01) hm_gt (fun _ ↦ x_loc) 0 hx_mem
    rwa [hsInf] at ht

end RastriginBenchmarkInstantiation

end Papers.arxiv_2103_11113
