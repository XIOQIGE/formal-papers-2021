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

/-!
# Bat Algorithm (`BAT`, `mBAT`, and `hmBAT`) Dynamics, Probability Laws, and Adaptedness

This module formalizes the state space, transition operators, canonical innovation probability
measures, `(n + 1)`-agent ensemble, deterministic domain/objective invariants, and filtration
adaptedness for the Bat Algorithm (`BAT`), its Perturbation-Projection modification (`mBAT`,
Section III-B), and its Heterogeneous Perturbation-Projection modification (`hmBAT`, Section IV)
from Choi, Kam, Lai, Tong, and Wong, *Exploration Enhancement of Nature-Inspired Swarm-based
Optimization Algorithms* (arXiv:2103.11113v1):

1. **BAT, `hmBAT`, and `mBAT` transition dynamics**: `BATState n d` records the `n` bat positions
   `pos`, velocities `vel`, and global-best location `gbest` in `EuclideanSpace ℝ (Fin d)`.
   Starting from `batInit f X₀ V₀`, each iteration draws frequency multipliers `U_i ∈ [fMin, fMax]`
   (`batNextVel`), pulse-rate draws `r_{1,i} ∈ [0, 1]` and local Gaussian walk perturbations
   `ε_i ~ N(0, σ_ε I_d)` (`batProposedPos`), applies `ppUpdate D` to exploration bats `i ∈ expl`
   and `CompactProjection.metricProjection D` to exploitation bats `i ∉ expl` (`hmBATCandidate`),
   filters via loudness `r_{2,i} < rA` and greedy objective comparison (`batAcceptPos`), and
   updates `gbest` to the current best bat (`batStep`, `hmBATStep`, `mBATStep`, `batFirstHalf`,
   `hmBATTrajectory`, `mBATTrajectory`).
2. **Canonical innovation probability laws and `(n + 1)`-agent ensemble**: `mBATStepMeasure` and
   `mBATMeasure` construct the product innovation probability laws on `ℕ → BATInnovation n d`;
   `batEnsemble` combines the `n` bat positions and `gbest` over `Fin n ⊕ Unit`, proving
   `swarmMinVal f (batEnsemble s) = f s.gbest` and establishing `innovationFiltration`-adaptedness
   (`hmBAT_adapted_batEnsemble`) via subtype-restricted Borel measurability on `D`.

## Main declarations

- `Papers.arxiv_2103_11113.BATState`, `Papers.arxiv_2103_11113.batInit`,
  `Papers.arxiv_2103_11113.BATProposalNoise`, `Papers.arxiv_2103_11113.BATPreNoise`,
  `Papers.arxiv_2103_11113.BATInnovation`: BAT state space, initialization, and innovation types.
- `Papers.arxiv_2103_11113.batNextVel`, `Papers.arxiv_2103_11113.batProposedPos`,
  `Papers.arxiv_2103_11113.hmBATCandidate`, `Papers.arxiv_2103_11113.batAcceptPos`,
  `Papers.arxiv_2103_11113.batStep`, `Papers.arxiv_2103_11113.hmBATStep`,
  `Papers.arxiv_2103_11113.mBATStep`, `Papers.arxiv_2103_11113.batFirstHalf`,
  `Papers.arxiv_2103_11113.hmBATTrajectory`, `Papers.arxiv_2103_11113.mBATTrajectory`: basic
  `BAT`, `hmBAT`, and `mBAT` transition dynamics.
- `Papers.arxiv_2103_11113.batFreqVecMeasure`, `Papers.arxiv_2103_11113.batUnif01VecMeasure`,
  `Papers.arxiv_2103_11113.batGaussianVecMeasure`, `Papers.arxiv_2103_11113.mBATStepMeasure`,
  `Papers.arxiv_2103_11113.mBATMeasure`: canonical innovation probability measures.
- `Papers.arxiv_2103_11113.batEnsemble`, `Papers.arxiv_2103_11113.hmBATTrajectory_invariants`,
  `Papers.arxiv_2103_11113.swarmMinVal_batEnsemble_hmBATTrajectory`,
  `Papers.arxiv_2103_11113.f_hmBATTrajectory_gbest_succ_le`,
  `Papers.arxiv_2103_11113.hmBAT_adapted_batEnsemble`: `(n + 1)`-agent ensemble, invariants, and
  filtration adaptedness.

## Source correspondence

Anchored to `TCYB-mA-arxiv.tex` (arXiv:2103.11113v1):

- Section III-B, lines 792–832 (``): `BATState`, `batInit`, `batNextVel`,
  `batProposedPos`, `hmBATCandidate`, `batAcceptPos`, `batStep`, `hmBATStep`, `mBATStep`,
  `hmBATTrajectory`, `mBATTrajectory`, and `mBATMeasure`.
- Section III-B, Proposition 3.2 (``, lines 845–868): `batEnsemble`,
  `swarmMinVal_batEnsemble_hmBATTrajectory`, `f_hmBATTrajectory_gbest_succ_le`, and
  `hmBAT_adapted_batEnsemble`.
- Section IV, lines 1018–1032: `batFirstHalf`.

## Formalization Notes

- Section III-B (`TCYB-mA-arxiv.tex`, lines 825–832 vs. lines 857–867, `arXiv:2103.11113v1`):
  `hmBATCandidate` and `batAcceptPos` implement the candidate-then-filter ordering used in the
  proof of Proposition 3.2 (``, lines 857–867); see `ModifiedBAT.lean`
  (`postFilterMBAT_not_isTimeImproving`) and `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open PaperLib
open scoped ENNReal Topology

namespace Papers.arxiv_2103_11113

/-! ### 1. BAT, `hmBAT`, and `mBAT` Dynamics and Canonical Innovation Measures -/

section BATDynamicsAndMeasures

/-- State of a `BAT`, `mBAT`, or `hmBAT` swarm of `n` bats in `EuclideanSpace ℝ (Fin d)`, recording
bat positions `pos`, velocities `vel`, and the global best location `gbest`. -/
@[ext] structure BATState (n d : ℕ) : Type where
  /-- Current bat positions `x_i(t)` (`i : Fin n`). -/
  pos : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Current bat velocities `v_i(t)` (`i : Fin n`). -/
  vel : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Current global best position `x^*(t)` across the cauldron of bats. -/
  gbest : EuclideanSpace ℝ (Fin d)

/-- Canonical BAT initialization at `t = 0`: positions `X₀`, velocities `V₀`, and initial global
best `X₀ (bestParticleIdx f X₀)` minimizing `f` over `X₀`. -/
def batInit {d n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) : BATState n d where
  pos := X₀
  vel := V₀
  gbest := X₀ (ParticleSwarm.bestParticleIdx f X₀)

@[simp, grind =]
theorem batInit_pos {d n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) : (batInit f X₀ V₀).pos = X₀ := rfl

@[simp, grind =]
theorem batInit_vel {d n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) : (batInit f X₀ V₀).vel = V₀ := rfl

@[simp, grind =]
theorem batInit_gbest {d n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    (batInit f X₀ V₀).gbest = X₀ (ParticleSwarm.bestParticleIdx f X₀) := rfl

/-- Proposal random draws `(uFreq, rPulse, eps)` at one BAT iteration: frequency draws
`uFreq : Fin n → ℝ`, pulse-rate draws `rPulse : Fin n → ℝ`, and local random-walk perturbations
`eps : Fin n → EuclideanSpace ℝ (Fin d)`. -/
abbrev BATProposalNoise (n d : ℕ) : Type :=
  (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin d))

/-- Pre-PP stochastic draws `(proposal, rLoud)` pairing proposal draws with loudness acceptance
uniform draws `rLoud : Fin n → ℝ`. -/
abbrev BATPreNoise (n d : ℕ) : Type :=
  BATProposalNoise n d × (Fin n → ℝ)

/-- Full single-step innovation `(pre, w)` for `mBAT` / `hmBAT`, pairing pre-PP draws `pre` with
additive perturbation vectors `w : Fin n → EuclideanSpace ℝ (Fin d)`. -/
abbrev BATInnovation (n d : ℕ) : Type :=
  BATPreNoise n d × (Fin n → EuclideanSpace ℝ (Fin d))

/-- Step 1 of BAT: frequency-modulated velocity update
`v_i(t + 1) = v_i(t) + U_i • (x_i(t) - x^*(t))`. -/
def batNextVel {d n : ℕ} (uFreq : Fin n → ℝ) (s : BATState n d) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ s.vel i + uFreq i • (s.pos i - s.gbest)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.batNextVel`. -/
theorem batNextVel_def {d n : ℕ} (uFreq : Fin n → ℝ) (s : BATState n d) :
    batNextVel uFreq s = fun i ↦ s.vel i + uFreq i • (s.pos i - s.gbest) := rfl

@[simp, grind =]
theorem batNextVel_apply {d n : ℕ} (uFreq : Fin n → ℝ) (s : BATState n d) (i : Fin n) :
    batNextVel uFreq s i = s.vel i + uFreq i • (s.pos i - s.gbest) := rfl

/-- Step 2 of BAT: pulse-rate selection between global-flight proposal `x_i(t) + v_i(t + 1)`
(when `r_{1,i} < r₀`) and local random walk around `x^*(t)` (`x^*(t) + ε_i(t)` when
`r_{1,i} ≥ r₀`). -/
def batProposedPos {d n : ℕ} (r₀ : ℝ) (rPulse : Fin n → ℝ)
    (eps : Fin n → EuclideanSpace ℝ (Fin d)) (s : BATState n d)
    (v' : Fin n → EuclideanSpace ℝ (Fin d)) : Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ if rPulse i < r₀ then s.pos i + v' i else s.gbest + eps i

/-- Definitional unfolding of `Papers.arxiv_2103_11113.batProposedPos`. -/
theorem batProposedPos_def {d n : ℕ} (r₀ : ℝ) (rPulse : Fin n → ℝ)
    (eps : Fin n → EuclideanSpace ℝ (Fin d)) (s : BATState n d)
    (v' : Fin n → EuclideanSpace ℝ (Fin d)) :
    batProposedPos r₀ rPulse eps s v' =
      fun i ↦ if rPulse i < r₀ then s.pos i + v' i else s.gbest + eps i := rfl

@[simp, grind =]
theorem batProposedPos_apply {d n : ℕ} (r₀ : ℝ) (rPulse : Fin n → ℝ)
    (eps : Fin n → EuclideanSpace ℝ (Fin d)) (s : BATState n d)
    (v' : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    batProposedPos r₀ rPulse eps s v' i =
      if rPulse i < r₀ then s.pos i + v' i else s.gbest + eps i := rfl

/-- Step 3' candidate update for `hmBAT` / `mBAT`: applies `ppUpdate D xCand w` to exploration bats
`i ∈ expl` and pure `CompactProjection.metricProjection D xCand` to exploitation bats `i ∉ expl`. -/
def hmBATCandidate {d n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (expl : Set (Fin n)) (i : Fin n)
    (xCand w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if i ∈ expl then ppUpdate D xCand w else CompactProjection.metricProjection D xCand

/-- Definitional unfolding of `Papers.arxiv_2103_11113.hmBATCandidate`. -/
theorem hmBATCandidate_def {d n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (expl : Set (Fin n))
    (i : Fin n) (xCand w : EuclideanSpace ℝ (Fin d)) :
    hmBATCandidate D expl i xCand w = by
      classical
      exact if i ∈ expl then ppUpdate D xCand w else CompactProjection.metricProjection D xCand :=
  rfl

@[simp, grind =]
theorem hmBATCandidate_of_mem {d n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) {expl : Set (Fin n)}
    {i : Fin n} (hi : i ∈ expl) (xCand w : EuclideanSpace ℝ (Fin d)) :
    hmBATCandidate D expl i xCand w = ppUpdate D xCand w := by classical simp [hmBATCandidate, hi]

@[simp, grind =]
theorem hmBATCandidate_of_notMem {d n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    {expl : Set (Fin n)} {i : Fin n} (hi : i ∉ expl) (xCand w : EuclideanSpace ℝ (Fin d)) :
    hmBATCandidate D expl i xCand w = CompactProjection.metricProjection D xCand := by
  classical simp [hmBATCandidate, hi]

@[grind =]
theorem hmBATCandidate_univ {d n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (i : Fin n)
    (xCand w : EuclideanSpace ℝ (Fin d)) :
    hmBATCandidate D Set.univ i xCand w = ppUpdate D xCand w :=
  hmBATCandidate_of_mem D (Set.mem_univ i) xCand w

theorem hmBATCandidate_mem {d n : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (hne : D.Nonempty) (expl : Set (Fin n)) (i : Fin n) (xCand w : EuclideanSpace ℝ (Fin d)) :
    hmBATCandidate D expl i xCand w ∈ D := by
  by_cases hi : i ∈ expl
  · rw [hmBATCandidate_of_mem D hi]; exact ppUpdate_mem hD hne xCand w
  · rw [hmBATCandidate_of_notMem D hi]; exact CompactProjection.metricProjection_mem hD hne xCand

theorem measurable_hmBATCandidate {d n : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (expl : Set (Fin n)) (i : Fin n) :
    Measurable (Function.uncurry (hmBATCandidate D expl i)) := by
  by_cases hi : i ∈ expl
  · have heq : Function.uncurry (hmBATCandidate D expl i) = Function.uncurry (ppUpdate D) :=
      funext fun q ↦ hmBATCandidate_of_mem D hi q.1 q.2
    rw [heq]; exact measurable_ppUpdate D
  · have heq : Function.uncurry (hmBATCandidate D expl i) =
        fun q ↦ CompactProjection.metricProjection D q.1 :=
      funext fun q ↦ hmBATCandidate_of_notMem D hi q.1 q.2
    rw [heq]; exact (CompactProjection.measurable_metricProjection D).comp measurable_fst

/-- Step 3 loudness and greedy acceptance filter of BAT: if `r_{2,i} < rA` or
`f (χ_D(x_i(t))) < f (yCand)`, revert to `χ_D(x_i(t))`; otherwise accept `yCand`. -/
def batAcceptPos {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (rA rLoud : ℝ)
    (xCurr yCand : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  by
    classical
    exact if rLoud < rA ∨ f (CompactProjection.metricProjection D xCurr) < f yCand then
      CompactProjection.metricProjection D xCurr
    else yCand

/-- Definitional unfolding of `Papers.arxiv_2103_11113.batAcceptPos`. -/
theorem batAcceptPos_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (rA rLoud : ℝ)
    (xCurr yCand : EuclideanSpace ℝ (Fin d)) :
    batAcceptPos D f rA rLoud xCurr yCand =
      by
        classical
        exact if rLoud < rA ∨ f (CompactProjection.metricProjection D xCurr) < f yCand then
          CompactProjection.metricProjection D xCurr
        else yCand := rfl

theorem batAcceptPos_mem {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (hne : D.Nonempty) (f : EuclideanSpace ℝ (Fin d) → ℝ) (rA rLoud : ℝ)
    (xCurr : EuclideanSpace ℝ (Fin d)) {yCand : EuclideanSpace ℝ (Fin d)} (hy : yCand ∈ D) :
    batAcceptPos D f rA rLoud xCurr yCand ∈ D := by
  classical
  rw [batAcceptPos_def]
  split_ifs
  · exact CompactProjection.metricProjection_mem hD hne xCurr
  · exact hy

theorem f_batAcceptPos_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (rA rLoud : ℝ)
    {xCurr : EuclideanSpace ℝ (Fin d)} (hx : xCurr ∈ D) (yCand : EuclideanSpace ℝ (Fin d)) :
    f (batAcceptPos D f rA rLoud xCurr yCand) ≤ f xCurr := by
  classical
  rw [batAcceptPos_def, CompactProjection.metricProjection_eq_self hD hx]
  split_ifs with hcond
  · exact le_rfl
  · push Not at hcond
    exact hcond.2

theorem batAcceptPos_eq_of_ge_of_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {rA rLoud : ℝ} (hr : rA ≤ rLoud)
    {xCurr yCand : EuclideanSpace ℝ (Fin d)} (hx : xCurr ∈ D) (hf : f yCand ≤ f xCurr) :
    batAcceptPos D f rA rLoud xCurr yCand = yCand := by
  classical
  rw [batAcceptPos_def, CompactProjection.metricProjection_eq_self hD hx]
  have hnot : ¬ (rLoud < rA ∨ f xCurr < f yCand) := by
    push Not
    exact ⟨hr, hf⟩
  exact ite_eq_right hnot

/-- Single transition step of the basic Bat Algorithm (`BAT`, Section III-B, lines 793–818). -/
def batStep {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ) (s : BATState n d)
    (pre : BATPreNoise n d) : BATState n d :=
  let v' := batNextVel pre.1.1 s
  let xProp := batProposedPos r₀ pre.1.2.1 pre.1.2.2 s v'
  let x' := fun i ↦ batAcceptPos D f rA (pre.2 i) (s.pos i) (xProp i)
  { pos := x', vel := v', gbest := x' (ParticleSwarm.bestParticleIdx f x') }

/-- Single transition step of Heterogeneous Perturbation-Projection BAT (`hmBAT`, Section IV),
parameterized by exploration subset `expl : Set (Fin n)`. -/
def hmBATStep {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d))) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ) (s : BATState n d)
    (ξ : BATInnovation n d) : BATState n d :=
  let v' := batNextVel ξ.1.1.1 s
  let xProp := batProposedPos r₀ ξ.1.1.2.1 ξ.1.1.2.2 s v'
  let yCand := fun i ↦ hmBATCandidate D expl i (xProp i) (ξ.2 i)
  let x' := fun i ↦ batAcceptPos D f rA (ξ.1.2 i) (s.pos i) (yCand i)
  { pos := x', vel := v', gbest := x' (ParticleSwarm.bestParticleIdx f x') }

/-- Definitional unfolding of `Papers.arxiv_2103_11113.hmBATStep`. -/
theorem hmBATStep_def {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d))) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ) (s : BATState n d)
    (ξ : BATInnovation n d) :
    hmBATStep D expl f r₀ rA s ξ =
      let v' := batNextVel ξ.1.1.1 s
      let xProp := batProposedPos r₀ ξ.1.1.2.1 ξ.1.1.2.2 s v'
      let yCand := fun i ↦ hmBATCandidate D expl i (xProp i) (ξ.2 i)
      let x' := fun i ↦ batAcceptPos D f rA (ξ.1.2 i) (s.pos i) (yCand i)
      { pos := x', vel := v', gbest := x' (ParticleSwarm.bestParticleIdx f x') } := rfl

@[simp, grind =]
theorem hmBATStep_pos {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d))) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ) (s : BATState n d)
    (ξ : BATInnovation n d) (i : Fin n) :
    (hmBATStep D expl f r₀ rA s ξ).pos i =
      batAcceptPos D f rA (ξ.1.2 i) (s.pos i)
        (hmBATCandidate D expl i
          (batProposedPos r₀ ξ.1.1.2.1 ξ.1.1.2.2 s (batNextVel ξ.1.1.1 s) i) (ξ.2 i)) := rfl

@[simp, grind =]
theorem hmBATStep_vel {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d))) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ) (s : BATState n d)
    (ξ : BATInnovation n d) :
    (hmBATStep D expl f r₀ rA s ξ).vel = batNextVel ξ.1.1.1 s := rfl

@[simp, grind =]
theorem hmBATStep_gbest {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (expl : Set (Fin n)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ) (s : BATState n d)
    (ξ : BATInnovation n d) :
    (hmBATStep D expl f r₀ rA s ξ).gbest =
      (hmBATStep D expl f r₀ rA s ξ).pos
        (ParticleSwarm.bestParticleIdx f (hmBATStep D expl f r₀ rA s ξ).pos) := rfl

/-- Single transition step of Perturbation-Projection BAT (`mBAT`), where all `n` bats receive
perturbation-projection (`expl = Set.univ`). -/
def mBATStep {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ) (s : BATState n d)
    (ξ : BATInnovation n d) : BATState n d :=
  hmBATStep D Set.univ f r₀ rA s ξ

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mBATStep`. -/
theorem mBATStep_def {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ) (s : BATState n d)
    (ξ : BATInnovation n d) :
    mBATStep D f r₀ rA s ξ = hmBATStep D Set.univ f r₀ rA s ξ := rfl

/-- Canonical first-half exploration subset `{i : Fin n | i.1 < n / 2}` for `hmBAT`. -/
def batFirstHalf (n : ℕ) : Set (Fin n) :=
  {i : Fin n | i.1 < n / 2}

/-- Definitional unfolding of `Papers.arxiv_2103_11113.batFirstHalf`. -/
theorem batFirstHalf_def (n : ℕ) : batFirstHalf n = {i : Fin n | i.1 < n / 2} := rfl

@[simp, grind =]
theorem mem_batFirstHalf_iff {n : ℕ} {i : Fin n} : i ∈ batFirstHalf n ↔ i.1 < n / 2 := Iff.rfl

/-- Whenever the cauldron has at least `2` bats (`2 ≤ n`), `batFirstHalf n` is nonempty. -/
theorem batFirstHalf_nonempty {n : ℕ} (hn : 2 ≤ n) : (batFirstHalf n).Nonempty :=
  ⟨⟨0, by omega⟩, by simp; omega⟩

/-- Sample-path trajectory of `hmBAT` initialized at `batInit f X₀ V₀`. -/
def hmBATTrajectory {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d))) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → BATInnovation n d) → BATState n d
  | 0, _ => batInit f X₀ V₀
  | t + 1, ω => hmBATStep D expl f r₀ rA (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω) (ω t)

@[simp, grind =]
theorem hmBATTrajectory_zero {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (expl : Set (Fin n)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (ω : ℕ → BATInnovation n d) :
    hmBATTrajectory D expl f r₀ rA X₀ V₀ 0 ω = batInit f X₀ V₀ := rfl

@[simp, grind =]
theorem hmBATTrajectory_succ {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (expl : Set (Fin n)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → BATInnovation n d) :
    hmBATTrajectory D expl f r₀ rA X₀ V₀ (t + 1) ω =
      hmBATStep D expl f r₀ rA (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω) (ω t) := rfl

/-- Sample-path trajectory of `mBAT` (`expl = Set.univ`) initialized at `batInit f X₀ V₀`. -/
def mBATTrajectory {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → BATInnovation n d) → BATState n d :=
  hmBATTrajectory D Set.univ f r₀ rA X₀ V₀

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mBATTrajectory`. -/
theorem mBATTrajectory_def {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    mBATTrajectory D f r₀ rA X₀ V₀ = hmBATTrajectory D Set.univ f r₀ rA X₀ V₀ := rfl

@[simp, grind =]
theorem mBATTrajectory_zero {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (ω : ℕ → BATInnovation n d) :
    mBATTrajectory D f r₀ rA X₀ V₀ 0 ω = batInit f X₀ V₀ := rfl

@[simp, grind =]
theorem mBATTrajectory_succ {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → BATInnovation n d) :
    mBATTrajectory D f r₀ rA X₀ V₀ (t + 1) ω =
      mBATStep D f r₀ rA (mBATTrajectory D f r₀ rA X₀ V₀ t ω) (ω t) := rfl

/-- Product probability law of `n` independent frequency draws `U_i ~ Unif([fMin, fMax])`. -/
def batFreqVecMeasure (n : ℕ) (fMin fMax : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure fMin fMax

/-- Definitional unfolding of `Papers.arxiv_2103_11113.batFreqVecMeasure`. -/
theorem batFreqVecMeasure_def (n : ℕ) (fMin fMax : ℝ) :
    batFreqVecMeasure n fMin fMax =
      Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure fMin fMax := rfl

/-- For `fMin < fMax`, `batFreqVecMeasure n fMin fMax` is a probability measure. -/
theorem isProbabilityMeasure_batFreqVecMeasure (n : ℕ) {fMin fMax : ℝ} (hf : fMin < fMax) :
    IsProbabilityMeasure (batFreqVecMeasure n fMin fMax) := by
  let _ : ∀ _ : Fin n, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure fMin fMax) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure hf
  rw [batFreqVecMeasure_def]; infer_instance

/-- Product probability law of `n` independent `Unif([0, 1])` scalar draws. -/
def batUnif01VecMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1

/-- Definitional unfolding of `Papers.arxiv_2103_11113.batUnif01VecMeasure`. -/
theorem batUnif01VecMeasure_def (n : ℕ) :
    batUnif01VecMeasure n =
      Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1 := rfl

instance isProbabilityMeasure_batUnif01VecMeasure (n : ℕ) :
    IsProbabilityMeasure (batUnif01VecMeasure n) := by
  rw [batUnif01VecMeasure_def]; infer_instance

/-- Product probability law of `n` independent centered isotropic Gaussian perturbations
`N(0, σ I_d)` on `EuclideanSpace ℝ (Fin d)`. -/
def batGaussianVecMeasure (n d : ℕ) (σ : ℝ) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n ↦
    ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (σ • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional unfolding of `Papers.arxiv_2103_11113.batGaussianVecMeasure`. -/
theorem batGaussianVecMeasure_def (n d : ℕ) (σ : ℝ) :
    batGaussianVecMeasure n d σ =
      Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

instance isProbabilityMeasure_batGaussianVecMeasure (n d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (batGaussianVecMeasure n d σ) := by
  rw [batGaussianVecMeasure_def]; infer_instance

/-- Single-step proposal innovation measure `(uFreq, rPulse, eps)` for BAT. -/
def batProposalMeasure (n d : ℕ) (fMin fMax σEps : ℝ) : Measure (BATProposalNoise n d) :=
  (batFreqVecMeasure n fMin fMax).prod
    ((batUnif01VecMeasure n).prod (batGaussianVecMeasure n d σEps))

/-- Definitional unfolding of `Papers.arxiv_2103_11113.batProposalMeasure`. -/
theorem batProposalMeasure_def (n d : ℕ) (fMin fMax σEps : ℝ) :
    batProposalMeasure n d fMin fMax σEps =
      (batFreqVecMeasure n fMin fMax).prod
        ((batUnif01VecMeasure n).prod (batGaussianVecMeasure n d σEps)) := rfl

/-- For `fMin < fMax`, `batProposalMeasure n d fMin fMax σEps` is a probability measure. -/
theorem isProbabilityMeasure_batProposalMeasure (n d : ℕ) {fMin fMax : ℝ} (hf : fMin < fMax)
    (σEps : ℝ) : IsProbabilityMeasure (batProposalMeasure n d fMin fMax σEps) := by
  let _ : IsProbabilityMeasure (batFreqVecMeasure n fMin fMax) :=
    isProbabilityMeasure_batFreqVecMeasure n hf
  rw [batProposalMeasure_def]; infer_instance

/-- Single-step pre-PP innovation measure `((uFreq, rPulse, eps), rLoud)` for BAT. -/
def batPreNoiseMeasure (n d : ℕ) (fMin fMax σEps : ℝ) : Measure (BATPreNoise n d) :=
  (batProposalMeasure n d fMin fMax σEps).prod (batUnif01VecMeasure n)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.batPreNoiseMeasure`. -/
theorem batPreNoiseMeasure_def (n d : ℕ) (fMin fMax σEps : ℝ) :
    batPreNoiseMeasure n d fMin fMax σEps =
      (batProposalMeasure n d fMin fMax σEps).prod (batUnif01VecMeasure n) := rfl

/-- For `fMin < fMax`, `batPreNoiseMeasure n d fMin fMax σEps` is a probability measure. -/
theorem isProbabilityMeasure_batPreNoiseMeasure (n d : ℕ) {fMin fMax : ℝ} (hf : fMin < fMax)
    (σEps : ℝ) : IsProbabilityMeasure (batPreNoiseMeasure n d fMin fMax σEps) := by
  let _ : IsProbabilityMeasure (batProposalMeasure n d fMin fMax σEps) :=
    isProbabilityMeasure_batProposalMeasure n d hf σEps
  rw [batPreNoiseMeasure_def]; infer_instance

/-- Single-step innovation probability measure for `mBAT` and `hmBAT`. -/
def mBATStepMeasure (n d : ℕ) (fMin fMax σEps σ : ℝ) : Measure (BATInnovation n d) :=
  (batPreNoiseMeasure n d fMin fMax σEps).prod (batGaussianVecMeasure n d σ)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mBATStepMeasure`. -/
theorem mBATStepMeasure_def (n d : ℕ) (fMin fMax σEps σ : ℝ) :
    mBATStepMeasure n d fMin fMax σEps σ =
      (batPreNoiseMeasure n d fMin fMax σEps).prod (batGaussianVecMeasure n d σ) := rfl

/-- For `fMin < fMax`, `mBATStepMeasure n d fMin fMax σEps σ` is a probability measure. -/
theorem isProbabilityMeasure_mBATStepMeasure (n d : ℕ) {fMin fMax : ℝ} (hf : fMin < fMax)
    (σEps σ : ℝ) : IsProbabilityMeasure (mBATStepMeasure n d fMin fMax σEps σ) := by
  let _ : IsProbabilityMeasure (batPreNoiseMeasure n d fMin fMax σEps) :=
    isProbabilityMeasure_batPreNoiseMeasure n d hf σEps
  rw [mBATStepMeasure_def]; infer_instance

/-- Infinite-horizon canonical sample-path probability measure for `mBAT` and `hmBAT`. -/
def mBATMeasure (n d : ℕ) (fMin fMax σEps σ : ℝ) : Measure (ℕ → BATInnovation n d) :=
  Measure.infinitePi fun _ : ℕ ↦ mBATStepMeasure n d fMin fMax σEps σ

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mBATMeasure`. -/
theorem mBATMeasure_def (n d : ℕ) (fMin fMax σEps σ : ℝ) :
    mBATMeasure n d fMin fMax σEps σ =
      Measure.infinitePi fun _ : ℕ ↦ mBATStepMeasure n d fMin fMax σEps σ := rfl

/-- For `fMin < fMax`, `mBATMeasure n d fMin fMax σEps σ` is a probability measure. -/
theorem isProbabilityMeasure_mBATMeasure (n d : ℕ) {fMin fMax : ℝ} (hf : fMin < fMax)
    (σEps σ : ℝ) : IsProbabilityMeasure (mBATMeasure n d fMin fMax σEps σ) := by
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (mBATStepMeasure n d fMin fMax σEps σ) :=
    fun _ ↦ isProbabilityMeasure_mBATStepMeasure n d hf σEps σ
  rw [mBATMeasure_def]; infer_instance

end BATDynamicsAndMeasures

/-! ### 2. Full `(n + 1)`-Agent Ensemble, Deterministic Invariants, and Adaptedness -/

section BATEnsembleAndMeasurability

/-- Index type `Fin n ⊕ Unit` of the `(n + 1)`-agent BAT ensemble comprising the `n` bat positions
`x_i` and the global-best location `x^*`. -/
abbrev BATAgentIdx (n : ℕ) : Type := Fin n ⊕ Unit

/-- Full `(n + 1)`-agent ensemble associated with a BAT state `s`, mapping `Sum.inl i ↦ s.pos i`
and `Sum.inr () ↦ s.gbest`. -/
def batEnsemble {d n : ℕ} (s : BATState n d) : BATAgentIdx n → EuclideanSpace ℝ (Fin d)
  | Sum.inl i => s.pos i
  | Sum.inr _ => s.gbest

@[simp, grind =]
theorem batEnsemble_inl {d n : ℕ} (s : BATState n d) (i : Fin n) :
    batEnsemble s (Sum.inl i) = s.pos i := rfl

@[simp, grind =]
theorem batEnsemble_inr {d n : ℕ} (s : BATState n d) (u : Unit) :
    batEnsemble s (Sum.inr u) = s.gbest := rfl

/-- Deterministic feasibility and global-best dominance invariants along `hmBATTrajectory`: when
`D` is compact and `X₀` lies in `D`, all bat positions and `gbest` remain in `D` and
`f s.gbest = swarmMinVal f s.pos ≤ f (s.pos i)`. -/
theorem hmBATTrajectory_invariants {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → BATInnovation n d) :
    (∀ i, (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω).pos i ∈ D) ∧
      (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω).gbest ∈ D ∧
      (∀ i, f (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω).gbest ≤
        f ((hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω).pos i)) := by
  have hne : D.Nonempty := ⟨X₀ 0, hX₀ 0⟩
  induction t with
  | zero =>
    simp only [hmBATTrajectory_zero, batInit_pos, batInit_gbest]
    exact ⟨hX₀, hX₀ _, fun i ↦ ParticleSwarm.f_bestParticleIdx_le f X₀ i⟩
  | succ t ih =>
    rcases ih with ⟨hx_mem, _, _⟩
    set s := hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω
    rw [hmBATTrajectory_succ]
    have hx'_mem : ∀ i, (hmBATStep D expl f r₀ rA s (ω t)).pos i ∈ D := fun i ↦
      batAcceptPos_mem hD hne f rA _ (s.pos i) (hmBATCandidate_mem hD hne expl i _ _)
    refine ⟨hx'_mem, hx'_mem _, fun i ↦ ?_⟩
    rw [hmBATStep_gbest]
    exact ParticleSwarm.f_bestParticleIdx_le f (hmBATStep D expl f r₀ rA s (ω t)).pos i

/-- Along `hmBATTrajectory`, the minimum of `f` across `batEnsemble` equals `f (gbest)`. -/
theorem swarmMinVal_batEnsemble_hmBATTrajectory {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → BATInnovation n d) :
    swarmMinVal f (batEnsemble (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω)) =
      f (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω).gbest := by
  obtain ⟨_, _, hg_le⟩ := hmBATTrajectory_invariants hD expl f r₀ rA hX₀ V₀ t ω
  refine le_antisymm (swarmMinVal_le f _ (Sum.inr ())) (le_swarmMinVal_iff.mpr ?_)
  rintro (i | _)
  · exact hg_le i
  · exact le_rfl

/-- Every step of `hmBATTrajectory` produces a non-increasing global-best objective value. -/
theorem f_hmBATTrajectory_gbest_succ_le {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → BATInnovation n d) :
    f (hmBATTrajectory D expl f r₀ rA X₀ V₀ (t + 1) ω).gbest ≤
      f (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω).gbest := by
  obtain ⟨hx_mem, _, _⟩ := hmBATTrajectory_invariants hD expl f r₀ rA hX₀ V₀ t ω
  set s := hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω
  obtain ⟨iStar, hiStar⟩ : ∃ i : Fin n, s.gbest = s.pos i := by
    rcases t with _ | t
    · exact ⟨ParticleSwarm.bestParticleIdx f X₀, rfl⟩
    · exact ⟨ParticleSwarm.bestParticleIdx f s.pos, rfl⟩
  rw [hmBATTrajectory_succ, hmBATStep_gbest]
  calc
    f ((hmBATStep D expl f r₀ rA s (ω t)).pos
        (ParticleSwarm.bestParticleIdx f (hmBATStep D expl f r₀ rA s (ω t)).pos))
      ≤ f ((hmBATStep D expl f r₀ rA s (ω t)).pos iStar) :=
        ParticleSwarm.f_bestParticleIdx_le f _ iStar
    _ ≤ f (s.pos iStar) := f_batAcceptPos_le hD f rA _ (hx_mem iStar) _
    _ = f s.gbest := congrArg f hiStar.symm

private abbrev BATRestrictedState {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) : Type :=
  (Fin n → ↥D) × (Fin n → EuclideanSpace ℝ (Fin d)) × ↥D

private def batEmbedState {d n : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (r : BATRestrictedState D n) : BATState n d where
  pos := fun i ↦ (r.1 i).1
  vel := r.2.1
  gbest := r.2.2.1

private def hmBATRestrictedStep {d n : ℕ} [NeZero n] {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) (hne : D.Nonempty) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    (r : BATRestrictedState D n) (ξ : BATInnovation n d) : BATRestrictedState D n :=
  let v' := batNextVel ξ.1.1.1 (batEmbedState r)
  let xProp := batProposedPos r₀ ξ.1.1.2.1 ξ.1.1.2.2 (batEmbedState r) v'
  let yCand := fun i ↦ hmBATCandidate D expl i (xProp i) (ξ.2 i)
  let xSub : Fin n → ↥D := fun i ↦
    ⟨batAcceptPos D f rA (ξ.1.2 i) (r.1 i).1 (yCand i),
      batAcceptPos_mem hD hne f rA _ _ (hmBATCandidate_mem hD hne expl i _ _)⟩
  let gSub : ↥D :=
    ⟨(xSub (ParticleSwarm.bestParticleIdx f (fun i ↦ (xSub i).1))).1,
      (xSub _).2⟩
  (xSub, v', gSub)

private lemma batEmbedState_hmBATRestrictedStep {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (hne : D.Nonempty)
    (expl : Set (Fin n)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    (r : BATRestrictedState D n) (ξ : BATInnovation n d) :
    batEmbedState (hmBATRestrictedStep hD hne expl f r₀ rA r ξ) =
      hmBATStep D expl f r₀ rA (batEmbedState r) ξ := rfl

private lemma measurable_batAcceptPos_sub {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) (hne : D.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (rA : ℝ) :
    Measurable (fun q : ℝ × ↥D × ↥D ↦
      (⟨batAcceptPos D f rA q.1 q.2.1.1 q.2.2.1,
        batAcceptPos_mem hD hne f rA q.1 q.2.1.1 q.2.2.2⟩ : ↥D)) := by
  classical
  have hf_meas : Measurable (D.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  let S : Set (ℝ × ↥D × ↥D) :=
    {q | q.1 < rA ∨ D.domRestrict f q.2.1 < D.domRestrict f q.2.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_fst measurable_const).union
      (measurableSet_lt (hf_meas.comp measurable_snd.fst) (hf_meas.comp measurable_snd.snd))
  have heq : (fun q : ℝ × ↥D × ↥D ↦
        (⟨batAcceptPos D f rA q.1 q.2.1.1 q.2.2.1,
          batAcceptPos_mem hD hne f rA q.1 q.2.1.1 q.2.2.2⟩ : ↥D)) =
      fun q ↦ if q ∈ S then q.2.1 else q.2.2 := by
    funext q
    apply Subtype.ext
    have hproj : CompactProjection.metricProjection D q.2.1.1 = q.2.1.1 :=
      CompactProjection.metricProjection_eq_self hD q.2.1.2
    have hiff : (q.1 < rA ∨ f (CompactProjection.metricProjection D q.2.1.1) < f q.2.2.1) ↔
        q ∈ S := by
      rw [hproj]
      rfl
    by_cases hcond : q ∈ S
    · rw [ite_eq_left hcond]
      change batAcceptPos D f rA q.1 q.2.1.1 q.2.2.1 = q.2.1.1
      rw [batAcceptPos_def, ite_eq_left (hiff.mpr hcond), hproj]
    · rw [ite_eq_right hcond]
      change batAcceptPos D f rA q.1 q.2.1.1 q.2.2.1 = q.2.2.1
      rw [batAcceptPos_def, ite_eq_right (mt hiff.mp hcond)]
  rw [heq]
  exact Measurable.ite hS measurable_snd.fst measurable_snd.snd

private lemma measurableSet_bestBatIdx_sub {d n : ℕ} [NeZero n]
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

private lemma measurable_hmBATRestrictedStep {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (hne : D.Nonempty)
    (expl : Set (Fin n)) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (r₀ rA : ℝ) :
    Measurable (Function.uncurry (hmBATRestrictedStep hD hne expl f r₀ rA)) := by
  classical
  let Z := BATRestrictedState D n × BATInnovation n d
  have hpos_sub : ∀ i : Fin n, Measurable (fun z : Z ↦ z.1.1 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_fst.fst
  have hpos_i : ∀ i : Fin n, Measurable (fun z : Z ↦ (z.1.1 i).1) :=
    fun i ↦ measurable_subtype_coe.comp (hpos_sub i)
  have hvel_i : ∀ i : Fin n, Measurable (fun z : Z ↦ z.1.2.1 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_fst.snd.fst
  have hgbest : Measurable (fun z : Z ↦ z.1.2.2.1) :=
    measurable_subtype_coe.comp measurable_fst.snd.snd
  have huf_i : ∀ i : Fin n, Measurable (fun z : Z ↦ z.2.1.1.1 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_snd.fst.fst.fst
  have hrp_i : ∀ i : Fin n, Measurable (fun z : Z ↦ z.2.1.1.2.1 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_snd.fst.fst.snd.fst
  have heps_i : ∀ i : Fin n, Measurable (fun z : Z ↦ z.2.1.1.2.2 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_snd.fst.fst.snd.snd
  have hrl_i : ∀ i : Fin n, Measurable (fun z : Z ↦ z.2.1.2 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_snd.fst.snd
  have hw_i : ∀ i : Fin n, Measurable (fun z : Z ↦ z.2.2 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_snd.snd
  have hv'_i : ∀ i : Fin n, Measurable
      (fun z : Z ↦ batNextVel z.2.1.1.1 (batEmbedState z.1) i) := fun i ↦
    (hvel_i i).add ((huf_i i).smul ((hpos_i i).sub hgbest))
  have hv' : Measurable (fun z : Z ↦ batNextVel z.2.1.1.1 (batEmbedState z.1)) :=
    Measurable.of_eval hv'_i
  let xPropFun : Z → Fin n → EuclideanSpace ℝ (Fin d) := fun z ↦
    batProposedPos r₀ z.2.1.1.2.1 z.2.1.1.2.2 (batEmbedState z.1)
      (batNextVel z.2.1.1.1 (batEmbedState z.1))
  have hxProp_i : ∀ i : Fin n, Measurable (fun z : Z ↦ xPropFun z i) := fun i ↦
    Measurable.ite (measurableSet_lt (hrp_i i) measurable_const)
      ((hpos_i i).add (hv'_i i)) (hgbest.add (heps_i i))
  have hySub_i : ∀ i : Fin n, Measurable (fun z : Z ↦
      (⟨hmBATCandidate D expl i (xPropFun z i) (z.2.2 i),
        hmBATCandidate_mem hD hne expl i _ _⟩ : ↥D)) := fun i ↦
    ((measurable_hmBATCandidate D expl i).comp ((hxProp_i i).prodMk (hw_i i))).subtype_mk
  let xSubFun : Z → Fin n → ↥D := fun z i ↦
    ⟨batAcceptPos D f rA (z.2.1.2 i) (z.1.1 i).1
        (hmBATCandidate D expl i (xPropFun z i) (z.2.2 i)),
      batAcceptPos_mem hD hne f rA _ _ (hmBATCandidate_mem hD hne expl i _ _)⟩
  have hxSub_i : ∀ i : Fin n, Measurable (fun z : Z ↦ xSubFun z i) := fun i ↦
    (measurable_batAcceptPos_sub hD hne hf rA).comp
      ((hrl_i i).prodMk ((hpos_sub i).prodMk (hySub_i i)))
  have hxSub : Measurable xSubFun := Measurable.of_eval hxSub_i
  have hgSub : Measurable (fun z : Z ↦
      xSubFun z (ParticleSwarm.bestParticleIdx f (fun i ↦ (xSubFun z i).1))) :=
    measurable_select_of_measurableSet_fiber (Y := xSubFun)
      (idx := fun z : Z ↦ ParticleSwarm.bestParticleIdx f (fun i ↦ (xSubFun z i).1))
      hxSub_i (fun i ↦ (measurableSet_bestBatIdx_sub hf i).preimage hxSub)
  exact hxSub.prodMk (hv'.prodMk hgSub)

private def hmBATRestrictedTraj {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → BATInnovation n d) → BATRestrictedState D n
  | 0, _ => (fun i ↦ ⟨X₀ i, hX₀ i⟩, V₀, ⟨X₀ (ParticleSwarm.bestParticleIdx f X₀), hX₀ _⟩)
  | t + 1, ω =>
    hmBATRestrictedStep hD ⟨X₀ 0, hX₀ 0⟩ expl f r₀ rA
      (hmBATRestrictedTraj hD expl f r₀ rA hX₀ V₀ t ω) (ω t)

private lemma batEmbedState_hmBATRestrictedTraj {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → BATInnovation n d) :
    batEmbedState (hmBATRestrictedTraj hD expl f r₀ rA hX₀ V₀ t ω) =
      hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [hmBATRestrictedTraj, hmBATTrajectory_succ, ← ih]; rfl

private lemma adapted_hmBATRestrictedTraj {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (r₀ rA : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Adapted (innovationFiltration (BATInnovation n d))
      (hmBATRestrictedTraj hD expl f r₀ rA hX₀ V₀) :=
  adapted_rec_innovationFiltration
    (fun i ↦ ⟨X₀ i, hX₀ i⟩, V₀, ⟨X₀ (ParticleSwarm.bestParticleIdx f X₀), hX₀ _⟩)
    (fun _ ↦ measurable_hmBATRestrictedStep hD ⟨X₀ 0, hX₀ 0⟩ expl hf r₀ rA)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Bat positions along `hmBATTrajectory` form an `innovationFiltration`-adapted process. -/
theorem hmBAT_adapted_pos {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (r₀ rA : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Adapted (innovationFiltration (BATInnovation n d))
      (fun t ω ↦ (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω).pos) := fun t ↦ by
  have hadapt := adapted_hmBATRestrictedTraj hD expl hf r₀ rA hX₀ V₀ t
  have heq : (fun ω ↦ (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω).pos) =
      (fun r : BATRestrictedState D n ↦ fun i ↦ (r.1 i).1) ∘
        hmBATRestrictedTraj hD expl f r₀ rA hX₀ V₀ t := by
    ext ω i; rw [← batEmbedState_hmBATRestrictedTraj hD expl f r₀ rA hX₀ V₀ t ω]; rfl
  dsimp only; rw [heq]
  exact (Measurable.of_eval fun i ↦
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst)).comp hadapt

/-- Bat velocities along `hmBATTrajectory` form an `innovationFiltration`-adapted process. -/
theorem hmBAT_adapted_vel {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (r₀ rA : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Adapted (innovationFiltration (BATInnovation n d))
      (fun t ω ↦ (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω).vel) := fun t ↦ by
  have hadapt := adapted_hmBATRestrictedTraj hD expl hf r₀ rA hX₀ V₀ t
  have heq : (fun ω ↦ (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω).vel) =
      (fun r : BATRestrictedState D n ↦ r.2.1) ∘
        hmBATRestrictedTraj hD expl f r₀ rA hX₀ V₀ t := by
    ext ω i; rw [← batEmbedState_hmBATRestrictedTraj hD expl f r₀ rA hX₀ V₀ t ω]; rfl
  dsimp only; rw [heq]
  exact measurable_snd.fst.comp hadapt

/-- Global-best positions along `hmBATTrajectory` form an `innovationFiltration`-adapted process. -/
theorem hmBAT_adapted_gbest {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (r₀ rA : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Adapted (innovationFiltration (BATInnovation n d))
      (fun t ω ↦ (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω).gbest) := fun t ↦ by
  have hadapt := adapted_hmBATRestrictedTraj hD expl hf r₀ rA hX₀ V₀ t
  have heq : (fun ω ↦ (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω).gbest) =
      (fun r : BATRestrictedState D n ↦ r.2.2.1) ∘
        hmBATRestrictedTraj hD expl f r₀ rA hX₀ V₀ t := by
    ext ω; rw [← batEmbedState_hmBATRestrictedTraj hD expl f r₀ rA hX₀ V₀ t ω]; rfl
  dsimp only; rw [heq]
  exact (measurable_subtype_coe.comp measurable_snd.snd).comp hadapt

/-- The full `(n + 1)`-agent ensemble `batEnsemble ∘ hmBATTrajectory` is adapted to
`innovationFiltration (BATInnovation n d)`. -/
theorem hmBAT_adapted_batEnsemble {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (r₀ rA : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Adapted (innovationFiltration (BATInnovation n d))
      (fun t ω ↦ batEnsemble (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω)) := by
  intro t
  refine (@measurable_pi_iff _ _ _ (innovationFiltration (BATInnovation n d) t) _ _).mpr ?_
  rintro (i | _)
  · exact (measurable_pi_apply i).comp (hmBAT_adapted_pos hD expl hf r₀ rA hX₀ V₀ t)
  · exact hmBAT_adapted_gbest hD expl hf r₀ rA hX₀ V₀ t

end BATEnsembleAndMeasurability

end Papers.arxiv_2103_11113
