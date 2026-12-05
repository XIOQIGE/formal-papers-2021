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

public import Papers.arxiv_2103_08871.PhaseOptimization.Defs
public import Papers.arxiv_2103_08871.PhaseOptimization.Quantization
public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Adaptive Particle Swarm Optimization and Phase-Shift Quantization

Section IV (Algorithms 1 & 2) and Section V PSO dynamics, feasibility persistence, monotone
sum-rate ascent, adaptive inertia, and discrete phase quantization (`arXiv:2103.08871v2`).

## Main definitions

* `risPSOTrajectory`, `risPSOBestVal` — Hilbert-projected PSO on `risContinuousBox`.
* `clampedPSOStep`, `clampedPSOTrajectory`, `clampedPSOBestVal` — clamped and box-projected PSO.
* `adaptivePSOStepWith`, `adaptivePSOTrajectoryWith`, `unclampedAdaptivePSOStep`,
  `unclampedAdaptivePSOTrajectory`, `adaptivePSOStep`, `adaptivePSOTrajectory` — adaptive-inertia
  PSO for literal Algorithm 2 (`adjustAdaptiveInertia`) and `[0.1, 1.1]`-clamped inertia.
* `quantizedPSOPhase`, `circleQuantizedPSOPhase` — Euclidean and chordal `B`-bit quantizations.

## Main results

* `clampedAdaptiveInertia_ω_mem_Icc`, `clampedAdaptiveInertia_paper_ω_mem_Icc` — clamping bounds.
* `hilbertProjection_risContinuousBox_eq`, `clampedPSOStep_eq_swarmStep_of_vel_mem`,
  `clampedPSOTrajectory_eq_swarmTrajectory_of_bound` — identification with `ParticleSwarm`.
* `monotone_risPSO_sumRate`, `monotone_clampedPSO_sumRate`,
  `monotone_unclampedAdaptivePSO_sumRate`, `monotone_adaptivePSO_sumRate` — monotone ascent.
* `risPSOTrajectory_circleQuantizedPSOPhase_approx`,
  `clampedPSOTrajectory_circleQuantizedPSOPhase_approx` — entrywise `π / 2^B` phase-matrix bounds.

## References

* J. Dai, Y. Wang, C. Pan, K. Zhi, H. Ren, and K. Wang, "Reconfigurable Intelligent Surface aided
  Massive MIMO Systems with Low-Resolution DACs", `arXiv:2103.08871v2`, Sections IV–V.

## Formalization notes

* Algorithm 2 (`alg:AAP`, `IRS-DAC.tex:605–636`) omits inertia bounds (`unclampedAdaptivePSO*`);
  `adaptivePSOStep`/`adaptivePSOTrajectory` add the `[0.1, 1.1]` guard (`clampedAdaptiveInertia`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open PaperLib

/-! ### Clamped Adaptive Inertia Interval Invariance -/

/-- Whenever `ω_min ≤ ω_max`, the clamped inertia weight lies in `[ω_min, ω_max]`. -/
theorem clampedAdaptiveInertia_ω_mem_Icc {ω_min ω_max : ℝ} (hω : ω_min ≤ ω_max)
    (improved : Bool) (st : AdaptiveInertiaRule) :
    (clampedAdaptiveInertia ω_min ω_max improved st).ω ∈ Set.Icc ω_min ω_max := by
  rw [clampedAdaptiveInertia_ω]
  exact ⟨le_max_left _ _, max_le hω (min_le_left _ _)⟩

/-- For the formalization's `[0.1, 1.1]` boundedness-guard interval (not specified in
`IRS-DAC.tex`), the clamped inertia weight lies in `[1 / 10, 11 / 10]`. -/
theorem clampedAdaptiveInertia_paper_ω_mem_Icc (improved : Bool) (st : AdaptiveInertiaRule) :
    (clampedAdaptiveInertia (1 / 10) (11 / 10) improved st).ω ∈ Set.Icc (1 / 10) (11 / 10) :=
  clampedAdaptiveInertia_ω_mem_Icc (by norm_num) improved st

/-- Decimal-literal form of `clampedAdaptiveInertia_paper_ω_mem_Icc` for `0.1` and `1.1`. -/
theorem clampedAdaptiveInertia_decimal_ω_mem_Icc (improved : Bool) (st : AdaptiveInertiaRule) :
    (clampedAdaptiveInertia 0.1 1.1 improved st).ω ∈ Set.Icc 0.1 1.1 :=
  clampedAdaptiveInertia_ω_mem_Icc (by norm_num) improved st

/-! ### Continuous Phase Box, Hilbert Projection, and Hilbert-Projected PSO -/

/-- `risContinuousBox N` is nonempty. -/
theorem risContinuousBox_nonempty (N : ℕ) : (risContinuousBox N).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ 0),
    mem_risContinuousBox_iff.mpr fun _ ↦ ⟨le_rfl, Real.two_pi_pos.le⟩⟩

/-- `risContinuousBox N` is closed in `EuclideanSpace ℝ (Fin N)`. -/
theorem isClosed_risContinuousBox (N : ℕ) : IsClosed (risContinuousBox N) := by
  have heq : risContinuousBox N =
      ⋂ n : Fin N, (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp n) ⁻¹' Set.Icc 0 (2 * Real.pi) := by
    ext x; simp only [mem_risContinuousBox_iff, Set.mem_iInter, Set.mem_preimage]
  rw [heq]; exact isClosed_iInter fun n ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ n)

/-- `risContinuousBox N` is complete in `EuclideanSpace ℝ (Fin N)`. -/
theorem isComplete_risContinuousBox (N : ℕ) : IsComplete (risContinuousBox N) :=
  (isClosed_risContinuousBox N).isComplete

/-- `risContinuousBox N` is convex. -/
theorem convex_risContinuousBox (N : ℕ) : Convex ℝ (risContinuousBox N) := by
  intro x hx y hy a b ha hb hab
  rw [mem_risContinuousBox_iff] at hx hy ⊢
  exact fun n ↦ convex_Icc 0 (2 * Real.pi) (hx n) (hy n) ha hb hab

/-- `boxProjectPhase N θ` always lies in `continuousPhaseSet N`. -/
theorem boxProjectPhase_mem (N : ℕ) (θ : Fin N → ℝ) :
    boxProjectPhase N θ ∈ continuousPhaseSet N := by
  rw [mem_continuousPhaseSet_iff]; intro n; rw [boxProjectPhase_apply]
  exact ⟨le_max_left _ _, max_le Real.two_pi_pos.le (min_le_left _ _)⟩

/-- The range of `boxProjectPhase N` is contained in `continuousPhaseSet N`. -/
theorem range_boxProjectPhase_subset (N : ℕ) :
    Set.range (boxProjectPhase N) ⊆ continuousPhaseSet N :=
  Set.range_subset_iff.mpr (boxProjectPhase_mem N)

/-- `boxProjectPhase N` fixes points already in `continuousPhaseSet N`. -/
theorem boxProjectPhase_eq_self {N : ℕ} {θ : Fin N → ℝ} (hθ : θ ∈ continuousPhaseSet N) :
    boxProjectPhase N θ = θ := by
  rw [mem_continuousPhaseSet_iff] at hθ; ext n
  rw [boxProjectPhase_apply, min_eq_right (hθ n).2, max_eq_right (hθ n).1]

private lemma phaseClamp_ineq {t u : ℝ} (hu : u ∈ Set.Icc 0 (2 * Real.pi)) :
    (t - max 0 (min (2 * Real.pi) t)) * (u - max 0 (min (2 * Real.pi) t)) ≤ 0 := by
  rcases le_total t 0 with ht0 | ht0
  · rw [min_eq_right (ht0.trans Real.two_pi_pos.le), max_eq_left ht0]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht0) (sub_nonneg.mpr hu.1)
  · rcases le_total t (2 * Real.pi) with ht2 | ht2
    · rw [min_eq_right ht2, max_eq_right ht0, sub_self, zero_mul]
    · rw [min_eq_left ht2, max_eq_right Real.two_pi_pos.le]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht2) (sub_nonpos.mpr hu.2)

/-- `GameTheory.hilbertProjection` onto `risContinuousBox N` equals coordinatewise clamping via
`boxProjectPhase N`. -/
theorem hilbertProjection_risContinuousBox_eq (N : ℕ) (z : EuclideanSpace ℝ (Fin N)) :
    GameTheory.hilbertProjection (risContinuousBox N) (risContinuousBox_nonempty N)
        (isComplete_risContinuousBox N) (convex_risContinuousBox N) z =
      WithLp.toLp 2 (boxProjectPhase N z.ofLp) := by
  symm; rw [GameTheory.eq_hilbertProjection_iff]
  refine ⟨mem_risContinuousBox_iff.mpr fun n ↦
    mem_continuousPhaseSet_iff.mp (boxProjectPhase_mem N z.ofLp) n, fun y hy ↦ ?_⟩
  rw [mem_risContinuousBox_iff] at hy; rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun n _ ↦ ?_
  change (y.ofLp n - boxProjectPhase N z.ofLp n) * (z.ofLp n - boxProjectPhase N z.ofLp n) ≤ 0
  rw [mul_comm, boxProjectPhase_apply]; exact phaseClamp_ineq (hy n)

section RisPSO

variable {L N : ℕ} [NeZero L] (R_sum : (Fin N → ℝ) → ℝ) (c : ParticleSwarm.SwarmCoeffs (Fin L))

/-- Hilbert-projected PSO trajectory on `risContinuousBox N` minimizing `psoFitness R_sum`. -/
noncomputable def risPSOTrajectory (X₀ V₀ : Fin L → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    ParticleSwarm.SwarmState (Fin L) (EuclideanSpace ℝ (Fin N)) :=
  ParticleSwarm.hilbertSwarmTrajectory (fun x : EuclideanSpace ℝ (Fin N) ↦ psoFitness R_sum x.ofLp)
    (risContinuousBox N) (risContinuousBox_nonempty N) (isComplete_risContinuousBox N)
    (convex_risContinuousBox N) c X₀ V₀ t
/-- Definitional unfolding of `risPSOTrajectory`. -/
theorem risPSOTrajectory_def (X₀ V₀ : Fin L → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    risPSOTrajectory R_sum c X₀ V₀ t = ParticleSwarm.hilbertSwarmTrajectory
      (fun x : EuclideanSpace ℝ (Fin N) ↦ psoFitness R_sum x.ofLp) (risContinuousBox N)
      (risContinuousBox_nonempty N) (isComplete_risContinuousBox N)
      (convex_risContinuousBox N) c X₀ V₀ t := by rfl

/-- Global-best fitness value along `risPSOTrajectory`. -/
noncomputable def risPSOBestVal (X₀ V₀ : Fin L → EuclideanSpace ℝ (Fin N)) (t : ℕ) : ℝ :=
  ParticleSwarm.swarmBestVal (fun x : EuclideanSpace ℝ (Fin N) ↦ psoFitness R_sum x.ofLp)
    (GameTheory.hilbertProjection (risContinuousBox N) (risContinuousBox_nonempty N)
      (isComplete_risContinuousBox N) (convex_risContinuousBox N)) c X₀ V₀ t
/-- Definitional unfolding of `risPSOBestVal`. -/
theorem risPSOBestVal_def (X₀ V₀ : Fin L → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    risPSOBestVal R_sum c X₀ V₀ t = ParticleSwarm.swarmBestVal
      (fun x : EuclideanSpace ℝ (Fin N) ↦ psoFitness R_sum x.ofLp)
      (GameTheory.hilbertProjection (risContinuousBox N) (risContinuousBox_nonempty N)
        (isComplete_risContinuousBox N) (convex_risContinuousBox N)) c X₀ V₀ t := by rfl

/-- `risPSOBestVal` equals `-R_sum` evaluated at the global-best phase vector. -/
theorem risPSOBestVal_eq_neg_sumRate (X₀ V₀ : Fin L → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    risPSOBestVal R_sum c X₀ V₀ t = -R_sum (risPSOTrajectory R_sum c X₀ V₀ t).gbest.ofLp := by
  rw [risPSOBestVal_def, ParticleSwarm.swarmBestVal_apply,
    ← ParticleSwarm.hilbertSwarmTrajectory_def, ← risPSOTrajectory_def, psoFitness_apply]

/-- At every positive step `t + 1`, particle positions of `risPSOTrajectory` lie in
`risContinuousBox N`. -/
theorem risPSOTrajectory_pos_mem_succ (X₀ V₀ : Fin L → EuclideanSpace ℝ (Fin N)) (t : ℕ)
    (i : Fin L) : (risPSOTrajectory R_sum c X₀ V₀ (t + 1)).pos i ∈ risContinuousBox N :=
  ParticleSwarm.hilbertSwarmTrajectory_pos_mem_succ _ (risContinuousBox_nonempty N)
    (isComplete_risContinuousBox N) (convex_risContinuousBox N) c X₀ V₀ t i
/-- Feasibility persistence of particle positions along `risPSOTrajectory`. -/
theorem risPSOTrajectory_pos_mem {X₀ : Fin L → EuclideanSpace ℝ (Fin N)}
    (hX₀ : ∀ i : Fin L, X₀ i ∈ risContinuousBox N) (V₀ : Fin L → EuclideanSpace ℝ (Fin N))
    (t : ℕ) (i : Fin L) : (risPSOTrajectory R_sum c X₀ V₀ t).pos i ∈ risContinuousBox N :=
  ParticleSwarm.hilbertSwarmTrajectory_pos_mem _ (risContinuousBox_nonempty N)
    (isComplete_risContinuousBox N) (convex_risContinuousBox N) c hX₀ V₀ t i
/-- Feasibility persistence of personal bests along `risPSOTrajectory`. -/
theorem risPSOTrajectory_pbest_mem {X₀ : Fin L → EuclideanSpace ℝ (Fin N)}
    (hX₀ : ∀ i : Fin L, X₀ i ∈ risContinuousBox N) (V₀ : Fin L → EuclideanSpace ℝ (Fin N))
    (t : ℕ) (i : Fin L) : (risPSOTrajectory R_sum c X₀ V₀ t).pbest i ∈ risContinuousBox N :=
  ParticleSwarm.hilbertSwarmTrajectory_pbest_mem _ (risContinuousBox_nonempty N)
    (isComplete_risContinuousBox N) (convex_risContinuousBox N) c hX₀ V₀ t i
/-- Feasibility persistence of global best along `risPSOTrajectory`. -/
theorem risPSOTrajectory_gbest_mem {X₀ : Fin L → EuclideanSpace ℝ (Fin N)}
    (hX₀ : ∀ i : Fin L, X₀ i ∈ risContinuousBox N) (V₀ : Fin L → EuclideanSpace ℝ (Fin N))
    (t : ℕ) : (risPSOTrajectory R_sum c X₀ V₀ t).gbest ∈ risContinuousBox N :=
  ParticleSwarm.hilbertSwarmTrajectory_gbest_mem _ (risContinuousBox_nonempty N)
    (isComplete_risContinuousBox N) (convex_risContinuousBox N) c hX₀ V₀ t
/-- The global-best phase vector extracted from `risPSOTrajectory` belongs to
`continuousPhaseSet N`. -/
theorem risPSOTrajectory_gbest_ofLp_mem {X₀ : Fin L → EuclideanSpace ℝ (Fin N)}
    (hX₀ : ∀ i : Fin L, X₀ i ∈ risContinuousBox N) (V₀ : Fin L → EuclideanSpace ℝ (Fin N))
    (t : ℕ) : (risPSOTrajectory R_sum c X₀ V₀ t).gbest.ofLp ∈ continuousPhaseSet N :=
  mem_risContinuousBox_iff_ofLp.mp (risPSOTrajectory_gbest_mem R_sum c hX₀ V₀ t)

/-- The global-best PSO fitness value is antitone across iterations. -/
theorem risPSOBestVal_antitone (X₀ V₀ : Fin L → EuclideanSpace ℝ (Fin N)) :
    Antitone (risPSOBestVal R_sum c X₀ V₀) := ParticleSwarm.swarmBestVal_antitone _ _ c X₀ V₀

/-- The global-best sum achievable rate along `risPSOTrajectory` is monotone nondecreasing across
iterations. -/
theorem monotone_risPSO_sumRate (X₀ V₀ : Fin L → EuclideanSpace ℝ (Fin N)) :
    Monotone fun t ↦ R_sum (risPSOTrajectory R_sum c X₀ V₀ t).gbest.ofLp := by
  intro t₁ t₂ hle; have hant := risPSOBestVal_antitone R_sum c X₀ V₀ hle
  rw [risPSOBestVal_eq_neg_sumRate, risPSOBestVal_eq_neg_sumRate] at hant
  exact neg_le_neg_iff.mp hant

end RisPSO

/-! ### Velocity-Clamped and Box-Projected PSO Dynamics -/

/-- For `0 ≤ v_max`, every coordinate of `clampVelocity N v_max v` lies in `[-v_max, v_max]`. -/
theorem clampVelocity_mem_Icc {N : ℕ} {v_max : ℝ} (hv : 0 ≤ v_max) (v : Fin N → ℝ)
    (n : Fin N) : clampVelocity N v_max v n ∈ Set.Icc (-v_max) v_max := by
  rw [clampVelocity_apply]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- For `0 ≤ v_max`, the sup norm of `clampVelocity N v_max v` is at most `v_max`. -/
theorem norm_clampVelocity_le {N : ℕ} {v_max : ℝ} (hv : 0 ≤ v_max) (v : Fin N → ℝ) :
    ‖clampVelocity N v_max v‖ ≤ v_max := by
  rw [pi_norm_le_iff_of_nonneg hv]
  intro n; rw [Real.norm_eq_abs, abs_le]; exact clampVelocity_mem_Icc hv v n

/-- `clampVelocity N v_max` fixes velocities already lying in `[-v_max, v_max]^N`. -/
theorem clampVelocity_eq_self {N : ℕ} {v_max : ℝ} {v : Fin N → ℝ}
    (hv : ∀ n : Fin N, v n ∈ Set.Icc (-v_max) v_max) : clampVelocity N v_max v = v := by
  ext n; rw [clampVelocity_apply, min_eq_right (hv n).2, max_eq_right (hv n).1]

section ClampedPSO

variable {L N : ℕ} [NeZero L] (R_sum : (Fin N → ℝ) → ℝ) (v_max : ℝ)
  (c : ParticleSwarm.SwarmCoeffs (Fin L))

/-- Single step of velocity-clamped (`[-v_max, v_max]^N`) and box-projected (`[0, 2π]^N`) PSO. -/
noncomputable def clampedPSOStep (t : ℕ) (s : ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ)) :
    ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ) :=
  let v' : Fin L → Fin N → ℝ := fun i ↦ clampVelocity N v_max (ParticleSwarm.nextVel c t s i)
  let x' : Fin L → Fin N → ℝ := fun i ↦ boxProjectPhase N (s.pos i + v' i)
  let p' : Fin L → Fin N → ℝ :=
    fun i ↦ ParticleSwarm.nextPBest (psoFitness R_sum) (x' i) (s.pbest i)
  { pos := x', vel := v', pbest := p', gbest :=
    ParticleSwarm.nextGBest (psoFitness R_sum) p' s.gbest }
/-- Positions after one `clampedPSOStep`. -/
@[simp, grind =] lemma clampedPSOStep_pos (t : ℕ) (s : ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ))
    (i : Fin L) : (clampedPSOStep R_sum v_max c t s).pos i =
      boxProjectPhase N (s.pos i + clampVelocity N v_max (ParticleSwarm.nextVel c t s i)) := by
  rfl
/-- Velocities after one `clampedPSOStep`. -/
@[simp, grind =] lemma clampedPSOStep_vel (t : ℕ) (s : ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ))
    (i : Fin L) : (clampedPSOStep R_sum v_max c t s).vel i =
      clampVelocity N v_max (ParticleSwarm.nextVel c t s i) := by rfl
/-- Personal bests after one `clampedPSOStep`. -/
@[simp, grind =] lemma clampedPSOStep_pbest (t : ℕ)
    (s : ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ)) (i : Fin L) :
    (clampedPSOStep R_sum v_max c t s).pbest i = ParticleSwarm.nextPBest (psoFitness R_sum)
      ((clampedPSOStep R_sum v_max c t s).pos i) (s.pbest i) := by rfl
/-- Global best after one `clampedPSOStep`. -/
@[simp, grind =] lemma clampedPSOStep_gbest (t : ℕ)
    (s : ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ)) :
    (clampedPSOStep R_sum v_max c t s).gbest =
      ParticleSwarm.nextGBest (psoFitness R_sum) (clampedPSOStep R_sum v_max c t s).pbest s.gbest :=
  by rfl

/-- When all unclamped velocities lie in `[-v_max, v_max]^N`, `clampedPSOStep` coincides with
`ParticleSwarm.swarmStep` using box projection `boxProjectPhase N`. -/
theorem clampedPSOStep_eq_swarmStep_of_vel_mem (t : ℕ)
    (s : ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ))
    (hv : ∀ i : Fin L, ∀ n : Fin N, ParticleSwarm.nextVel c t s i n ∈ Set.Icc (-v_max) v_max) :
    clampedPSOStep R_sum v_max c t s =
      ParticleSwarm.swarmStep (psoFitness R_sum) (boxProjectPhase N) c t s := by
  have hv_eq : (fun i ↦ clampVelocity N v_max (ParticleSwarm.nextVel c t s i)) =
      ParticleSwarm.nextVel c t s := funext fun i ↦ clampVelocity_eq_self (hv i)
  have hx_eq : (fun i ↦ boxProjectPhase N
      (s.pos i + clampVelocity N v_max (ParticleSwarm.nextVel c t s i))) =
      ParticleSwarm.nextPos (boxProjectPhase N) c t s := by
    funext i; rw [congrFun hv_eq i, ParticleSwarm.nextPos_def]
  refine ParticleSwarm.SwarmState.ext hx_eq hv_eq (funext fun i ↦ ?_) ?_
  · rw [clampedPSOStep_pbest, ParticleSwarm.swarmStep_pbest, clampedPSOStep_pos, congrFun hx_eq i]
  · rw [clampedPSOStep_gbest, ParticleSwarm.swarmStep_gbest]
    congr 1; funext j; rw [clampedPSOStep_pbest, clampedPSOStep_pos, congrFun hx_eq j]

/-- Trajectory of velocity-clamped and box-projected PSO initialized at `(X₀, V₀)`. -/
noncomputable def clampedPSOTrajectory (X₀ V₀ : Fin L → Fin N → ℝ) :
    ℕ → ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ)
  | 0 => ParticleSwarm.swarmInit (psoFitness R_sum) X₀ V₀
  | t + 1 => clampedPSOStep R_sum v_max c t (clampedPSOTrajectory X₀ V₀ t)
/-- Step 0 state of `clampedPSOTrajectory`. -/
@[simp, grind =] lemma clampedPSOTrajectory_zero (X₀ V₀ : Fin L → Fin N → ℝ) :
    clampedPSOTrajectory R_sum v_max c X₀ V₀ 0 =
      ParticleSwarm.swarmInit (psoFitness R_sum) X₀ V₀ := by rfl
/-- Step `t + 1` transition of `clampedPSOTrajectory`. -/
@[simp, grind =] lemma clampedPSOTrajectory_succ (X₀ V₀ : Fin L → Fin N → ℝ) (t : ℕ) :
    clampedPSOTrajectory R_sum v_max c X₀ V₀ (t + 1) =
      clampedPSOStep R_sum v_max c t (clampedPSOTrajectory R_sum v_max c X₀ V₀ t) := by rfl

/-- Global-best fitness value along `clampedPSOTrajectory`. -/
noncomputable def clampedPSOBestVal (X₀ V₀ : Fin L → Fin N → ℝ) (t : ℕ) : ℝ :=
  psoFitness R_sum (clampedPSOTrajectory R_sum v_max c X₀ V₀ t).gbest
/-- Pointwise evaluation of `clampedPSOBestVal`. -/
@[simp, grind =] lemma clampedPSOBestVal_apply (X₀ V₀ : Fin L → Fin N → ℝ) (t : ℕ) :
    clampedPSOBestVal R_sum v_max c X₀ V₀ t =
      -R_sum (clampedPSOTrajectory R_sum v_max c X₀ V₀ t).gbest := by
  exact psoFitness_apply R_sum _

private lemma clampedPSOTrajectory_mem_aux {X₀ : Fin L → Fin N → ℝ}
    (hX₀ : ∀ i : Fin L, X₀ i ∈ continuousPhaseSet N) (V₀ : Fin L → Fin N → ℝ) (t : ℕ) :
    (∀ i, (clampedPSOTrajectory R_sum v_max c X₀ V₀ t).pos i ∈ continuousPhaseSet N) ∧
      (∀ i, (clampedPSOTrajectory R_sum v_max c X₀ V₀ t).pbest i ∈ continuousPhaseSet N) ∧
      (clampedPSOTrajectory R_sum v_max c X₀ V₀ t).gbest ∈ continuousPhaseSet N := by
  induction t with
  | zero =>
    refine ⟨hX₀, hX₀, ?_⟩
    rw [clampedPSOTrajectory_zero, ParticleSwarm.swarmInit_gbest]; exact hX₀ _
  | succ t ih =>
    rcases ih with ⟨_, ihp, ihg⟩
    have hx' : ∀ i, (clampedPSOTrajectory R_sum v_max c X₀ V₀ (t + 1)).pos i ∈
        continuousPhaseSet N := fun i ↦ by
      rw [clampedPSOTrajectory_succ, clampedPSOStep_pos]; exact boxProjectPhase_mem N _
    have hp' : ∀ i, (clampedPSOTrajectory R_sum v_max c X₀ V₀ (t + 1)).pbest i ∈
        continuousPhaseSet N := fun i ↦ by
      rw [clampedPSOTrajectory_succ, clampedPSOStep_pbest]
      refine ParticleSwarm.nextPBest_mem _ ?_ (ihp i)
      rw [← clampedPSOTrajectory_succ]; exact hx' i
    refine ⟨hx', hp', ?_⟩
    rw [clampedPSOTrajectory_succ, clampedPSOStep_gbest]
    refine ParticleSwarm.nextGBest_mem _ (fun i ↦ ?_) ihg
    rw [← clampedPSOTrajectory_succ]; exact hp' i

/-- Feasibility persistence of particle positions along `clampedPSOTrajectory`. -/
theorem clampedPSOTrajectory_pos_mem {X₀ : Fin L → Fin N → ℝ}
    (hX₀ : ∀ i : Fin L, X₀ i ∈ continuousPhaseSet N) (V₀ : Fin L → Fin N → ℝ) (t : ℕ)
    (i : Fin L) : (clampedPSOTrajectory R_sum v_max c X₀ V₀ t).pos i ∈ continuousPhaseSet N :=
  (clampedPSOTrajectory_mem_aux R_sum v_max c hX₀ V₀ t).1 i
/-- Feasibility persistence of personal bests along `clampedPSOTrajectory`. -/
theorem clampedPSOTrajectory_pbest_mem {X₀ : Fin L → Fin N → ℝ}
    (hX₀ : ∀ i : Fin L, X₀ i ∈ continuousPhaseSet N) (V₀ : Fin L → Fin N → ℝ) (t : ℕ)
    (i : Fin L) : (clampedPSOTrajectory R_sum v_max c X₀ V₀ t).pbest i ∈ continuousPhaseSet N :=
  (clampedPSOTrajectory_mem_aux R_sum v_max c hX₀ V₀ t).2.1 i
/-- Feasibility persistence of global best along `clampedPSOTrajectory`. -/
theorem clampedPSOTrajectory_gbest_mem {X₀ : Fin L → Fin N → ℝ}
    (hX₀ : ∀ i : Fin L, X₀ i ∈ continuousPhaseSet N) (V₀ : Fin L → Fin N → ℝ) (t : ℕ) :
    (clampedPSOTrajectory R_sum v_max c X₀ V₀ t).gbest ∈ continuousPhaseSet N :=
  (clampedPSOTrajectory_mem_aux R_sum v_max c hX₀ V₀ t).2.2

/-- `clampedPSOBestVal` is antitone across iterations. -/
theorem clampedPSOBestVal_antitone (X₀ V₀ : Fin L → Fin N → ℝ) :
    Antitone (clampedPSOBestVal R_sum v_max c X₀ V₀) := by
  refine antitone_nat_of_succ_le (f := clampedPSOBestVal R_sum v_max c X₀ V₀) fun t ↦ ?_
  change psoFitness R_sum (clampedPSOTrajectory R_sum v_max c X₀ V₀ (t + 1)).gbest ≤
    psoFitness R_sum (clampedPSOTrajectory R_sum v_max c X₀ V₀ t).gbest
  rw [clampedPSOTrajectory_succ, clampedPSOStep_gbest]
  exact ParticleSwarm.f_nextGBest_le_curr _ _ _

/-- The global-best sum achievable rate along `clampedPSOTrajectory` is monotone nondecreasing
across iterations. -/
theorem monotone_clampedPSO_sumRate (X₀ V₀ : Fin L → Fin N → ℝ) :
    Monotone fun t ↦ R_sum (clampedPSOTrajectory R_sum v_max c X₀ V₀ t).gbest := by
  intro t₁ t₂ hle; have hant := clampedPSOBestVal_antitone R_sum v_max c X₀ V₀ hle
  rw [clampedPSOBestVal_apply, clampedPSOBestVal_apply] at hant; exact neg_le_neg_iff.mp hant

end ClampedPSO

/-- Velocity bound persistence along `clampedPSOTrajectory` when `0 ≤ v_max`. -/
theorem clampedPSOTrajectory_vel_mem {L N : ℕ} [NeZero L] (R_sum : (Fin N → ℝ) → ℝ)
    {v_max : ℝ} (hv : 0 ≤ v_max) (c : ParticleSwarm.SwarmCoeffs (Fin L))
    (X₀ : Fin L → Fin N → ℝ) {V₀ : Fin L → Fin N → ℝ}
    (hV₀ : ∀ i : Fin L, ∀ n : Fin N, V₀ i n ∈ Set.Icc (-v_max) v_max)
    (t : ℕ) (i : Fin L) (n : Fin N) :
    (clampedPSOTrajectory R_sum v_max c X₀ V₀ t).vel i n ∈ Set.Icc (-v_max) v_max := by
  cases t with
  | zero => exact hV₀ i n
  | succ t => rw [clampedPSOTrajectory_succ, clampedPSOStep_vel]; exact clampVelocity_mem_Icc hv _ n

/-- When the velocity bound `v_max` is never exceeded by `ParticleSwarm.nextVel`,
`clampedPSOTrajectory` coincides identically with `ParticleSwarm.swarmTrajectory`. -/
theorem clampedPSOTrajectory_eq_swarmTrajectory_of_bound {L N : ℕ} [NeZero L]
    (R_sum : (Fin N → ℝ) → ℝ) {v_max : ℝ} (hv : 0 ≤ v_max)
    (c : ParticleSwarm.SwarmCoeffs (Fin L))
    (hω : ∀ t : ℕ, 0 ≤ c.inertia t) (hc₁ : 0 ≤ c.cognitive) (hc₂ : 0 ≤ c.social)
    (hr₁ : ∀ t : ℕ, ∀ i : Fin L, c.cogRand t i ∈ Set.Icc 0 1)
    (hr₂ : ∀ t : ℕ, ∀ i : Fin L, c.socRand t i ∈ Set.Icc 0 1)
    (hbound : ∀ t : ℕ, c.inertia t * v_max + (c.cognitive + c.social) * (2 * Real.pi) ≤ v_max)
    {X₀ V₀ : Fin L → Fin N → ℝ} (hX₀ : ∀ i : Fin L, X₀ i ∈ continuousPhaseSet N)
    (hV₀ : ∀ i : Fin L, ∀ n : Fin N, V₀ i n ∈ Set.Icc (-v_max) v_max) (t : ℕ) :
    clampedPSOTrajectory R_sum v_max c X₀ V₀ t =
      ParticleSwarm.swarmTrajectory (psoFitness R_sum) (boxProjectPhase N) c X₀ V₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [clampedPSOTrajectory_succ, ParticleSwarm.swarmTrajectory_succ, ih]
    refine clampedPSOStep_eq_swarmStep_of_vel_mem R_sum v_max c t _ fun i n ↦ ?_
    let s := ParticleSwarm.swarmTrajectory (psoFitness R_sum) (boxProjectPhase N) c X₀ V₀ t
    have hs_pos : ∀ m, s.pos i m ∈ Set.Icc 0 (2 * Real.pi) := mem_continuousPhaseSet_iff.mp
      (ParticleSwarm.swarmTrajectory_pos_mem (range_boxProjectPhase_subset N) hX₀ _ c V₀ t i)
    have hs_pbest : ∀ m, s.pbest i m ∈ Set.Icc 0 (2 * Real.pi) := mem_continuousPhaseSet_iff.mp
      (ParticleSwarm.swarmTrajectory_pbest_mem (range_boxProjectPhase_subset N) hX₀ _ c V₀ t i)
    have hs_gbest : ∀ m, s.gbest m ∈ Set.Icc 0 (2 * Real.pi) := mem_continuousPhaseSet_iff.mp
      (ParticleSwarm.swarmTrajectory_gbest_mem (range_boxProjectPhase_subset N) hX₀ _ c V₀ t)
    have hs_vel : s.vel i n ∈ Set.Icc (-v_max) v_max := by
      have hvel_eq : s.vel i n = (clampedPSOTrajectory R_sum v_max c X₀ V₀ t).vel i n := by
        dsimp only [s]; rw [← ih]
      rw [hvel_eq]; exact clampedPSOTrajectory_vel_mem R_sum hv c X₀ hV₀ t i n
    have hdiff_p : |s.pbest i n - s.pos i n| ≤ 2 * Real.pi := abs_le.mpr
      ⟨by linarith [(hs_pbest n).1, (hs_pos n).2], by linarith [(hs_pbest n).2, (hs_pos n).1]⟩
    have hdiff_g : |s.gbest n - s.pos i n| ≤ 2 * Real.pi := abs_le.mpr
      ⟨by linarith [(hs_gbest n).1, (hs_pos n).2], by linarith [(hs_gbest n).2, (hs_pos n).1]⟩
    have hnext : |ParticleSwarm.nextVel c t s i n| ≤ v_max := by
      rw [ParticleSwarm.nextVel_apply]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : |c.inertia t * s.vel i n| ≤ c.inertia t * v_max := by
        rw [abs_mul, abs_of_nonneg (hω t)]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr hs_vel) (hω t)
      have h2 : |(c.cognitive * c.cogRand t i) * (s.pbest i n - s.pos i n)| ≤
          c.cognitive * (2 * Real.pi) := by
        have hcr : 0 ≤ c.cognitive * c.cogRand t i := mul_nonneg hc₁ (hr₁ t i).1
        rw [abs_mul, abs_of_nonneg hcr]
        exact (mul_le_mul_of_nonneg_left hdiff_p hcr).trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc₁ (hr₁ t i).2) Real.two_pi_pos.le)
      have h3 : |(c.social * c.socRand t i) * (s.gbest n - s.pos i n)| ≤
          c.social * (2 * Real.pi) := by
        have hsr : 0 ≤ c.social * c.socRand t i := mul_nonneg hc₂ (hr₂ t i).1
        rw [abs_mul, abs_of_nonneg hsr]
        exact (mul_le_mul_of_nonneg_left hdiff_g hsr).trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc₂ (hr₂ t i).2) Real.two_pi_pos.le)
      have htri := (abs_add_le
        (c.inertia t * s.vel i n + (c.cognitive * c.cogRand t i) * (s.pbest i n - s.pos i n))
        ((c.social * c.socRand t i) * (s.gbest n - s.pos i n))).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      linarith [hbound t]
    exact abs_le.mp hnext

/-! ### Section V Parameters and Coupled Adaptive-Inertia PSO -/

/-- Whenever the random multipliers lie in `[0, 1]`, `paperSwarmCoeffs` satisfies
`ParticleSwarm.HasAdmissibleCoeffs`. -/
theorem hasAdmissibleCoeffs_paperSwarmCoeffs (L : ℕ) {r₁ r₂ : ℕ → Fin L → ℝ}
    (hr₁ : ∀ t : ℕ, ∀ i : Fin L, r₁ t i ∈ Set.Icc 0 1)
    (hr₂ : ∀ t : ℕ, ∀ i : Fin L, r₂ t i ∈ Set.Icc 0 1) :
    ParticleSwarm.HasAdmissibleCoeffs (paperSwarmCoeffs L r₁ r₂) := by
  rw [ParticleSwarm.hasAdmissibleCoeffs_iff]
  exact ⟨fun _ ↦ ⟨show (0 : ℝ) < 9 / 10 by norm_num, show (9 : ℝ) / 10 < 1 by norm_num⟩,
    show (0 : ℝ) < 149 / 100 by norm_num, show (0 : ℝ) < 149 / 100 by norm_num, hr₁, hr₂⟩

section AdaptivePSOWith

variable (stepInertia : Bool → AdaptiveInertiaRule → AdaptiveInertiaRule) {L N : ℕ} [NeZero L]
  (R_sum : (Fin N → ℝ) → ℝ) (v_max c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin L → ℝ)

/-- Single coupled step of velocity-clamped, box-projected PSO parameterized by an adaptive
inertia update rule `stepInertia : Bool → AdaptiveInertiaRule → AdaptiveInertiaRule`. -/
noncomputable def adaptivePSOStepWith (t : ℕ)
    (st : ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ) × AdaptiveInertiaRule) :
    ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ) × AdaptiveInertiaRule :=
  let coeffs : ParticleSwarm.SwarmCoeffs (Fin L) :=
    { inertia := fun _ ↦ st.2.ω, cognitive := c₁, social := c₂, cogRand := r₁, socRand := r₂ }
  let s' := clampedPSOStep R_sum v_max coeffs t st.1
  let improved := decide (psoFitness R_sum s'.gbest < psoFitness R_sum st.1.gbest)
  (s', stepInertia improved st.2)
/-- Swarm state projection after one `adaptivePSOStepWith`. -/
@[simp, grind =] lemma adaptivePSOStepWith_fst (t : ℕ)
    (st : ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ) × AdaptiveInertiaRule) :
    (adaptivePSOStepWith stepInertia R_sum v_max c₁ c₂ r₁ r₂ t st).1 = clampedPSOStep R_sum v_max
      { inertia := fun _ ↦ st.2.ω, cognitive := c₁, social := c₂, cogRand := r₁, socRand := r₂ }
      t st.1 := by rfl
/-- Adaptive inertia state projection after one `adaptivePSOStepWith`. -/
@[simp, grind =] lemma adaptivePSOStepWith_snd (t : ℕ)
    (st : ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ) × AdaptiveInertiaRule) :
    (adaptivePSOStepWith stepInertia R_sum v_max c₁ c₂ r₁ r₂ t st).2 =
      stepInertia (decide (psoFitness R_sum (clampedPSOStep R_sum v_max
        { inertia := fun _ ↦ st.2.ω, cognitive := c₁, social := c₂, cogRand := r₁, socRand := r₂ }
        t st.1).gbest < psoFitness R_sum st.1.gbest)) st.2 := by rfl

/-- Coupled adaptive-inertia PSO trajectory parameterized by `stepInertia`. -/
noncomputable def adaptivePSOTrajectoryWith (X₀ V₀ : Fin L → Fin N → ℝ)
    (st₀ : AdaptiveInertiaRule) :
    ℕ → ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ) × AdaptiveInertiaRule
  | 0 => (ParticleSwarm.swarmInit (psoFitness R_sum) X₀ V₀, st₀)
  | t + 1 => adaptivePSOStepWith stepInertia R_sum v_max c₁ c₂ r₁ r₂ t
      (adaptivePSOTrajectoryWith X₀ V₀ st₀ t)
/-- Step 0 state of `adaptivePSOTrajectoryWith`. -/
@[simp, grind =] lemma adaptivePSOTrajectoryWith_zero (X₀ V₀ : Fin L → Fin N → ℝ)
    (st₀ : AdaptiveInertiaRule) :
    adaptivePSOTrajectoryWith stepInertia R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ 0 =
      (ParticleSwarm.swarmInit (psoFitness R_sum) X₀ V₀, st₀) := by rfl
/-- Step `t + 1` transition of `adaptivePSOTrajectoryWith`. -/
@[simp, grind =] lemma adaptivePSOTrajectoryWith_succ (X₀ V₀ : Fin L → Fin N → ℝ)
    (st₀ : AdaptiveInertiaRule) (t : ℕ) :
    adaptivePSOTrajectoryWith stepInertia R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ (t + 1) =
      adaptivePSOStepWith stepInertia R_sum v_max c₁ c₂ r₁ r₂ t
        (adaptivePSOTrajectoryWith stepInertia R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t) := by rfl

private lemma adaptivePSOTrajectoryWith_pbest_mem {X₀ : Fin L → Fin N → ℝ}
    (hX₀ : ∀ i : Fin L, X₀ i ∈ continuousPhaseSet N) (V₀ : Fin L → Fin N → ℝ)
    (st₀ : AdaptiveInertiaRule) (t : ℕ) (i : Fin L) :
    (adaptivePSOTrajectoryWith stepInertia R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).1.pbest i ∈
      continuousPhaseSet N := by
  induction t with
  | zero => exact hX₀ i
  | succ t ih =>
    rw [adaptivePSOTrajectoryWith_succ, adaptivePSOStepWith_fst, clampedPSOStep_pbest]
    refine ParticleSwarm.nextPBest_mem _ ?_ ih
    rw [clampedPSOStep_pos]; exact boxProjectPhase_mem N _

/-- Global-best feasibility persistence along `adaptivePSOTrajectoryWith`. -/
theorem adaptivePSOTrajectoryWith_gbest_mem {X₀ : Fin L → Fin N → ℝ}
    (hX₀ : ∀ i : Fin L, X₀ i ∈ continuousPhaseSet N) (V₀ : Fin L → Fin N → ℝ)
    (st₀ : AdaptiveInertiaRule) (t : ℕ) :
    (adaptivePSOTrajectoryWith stepInertia R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).1.gbest ∈
      continuousPhaseSet N := by
  induction t with
  | zero => rw [adaptivePSOTrajectoryWith_zero, ParticleSwarm.swarmInit_gbest]; exact hX₀ _
  | succ t ih =>
    have hp : ∀ i : Fin L, (adaptivePSOTrajectoryWith stepInertia R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀
        st₀ (t + 1)).1.pbest i ∈ continuousPhaseSet N :=
      adaptivePSOTrajectoryWith_pbest_mem stepInertia R_sum v_max c₁ c₂ r₁ r₂ hX₀ V₀ st₀ (t + 1)
    rw [adaptivePSOTrajectoryWith_succ, adaptivePSOStepWith_fst, clampedPSOStep_gbest]
    refine ParticleSwarm.nextGBest_mem _ (fun i ↦ ?_) ih
    have hpi := hp i; rw [adaptivePSOTrajectoryWith_succ, adaptivePSOStepWith_fst] at hpi; exact hpi

/-- Global-best sum achievable rate along `adaptivePSOTrajectoryWith` is monotone nondecreasing. -/
theorem monotone_adaptivePSOWith_sumRate (X₀ V₀ : Fin L → Fin N → ℝ) (st₀ : AdaptiveInertiaRule) :
    Monotone fun t ↦ R_sum
      (adaptivePSOTrajectoryWith stepInertia R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).1.gbest := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [adaptivePSOTrajectoryWith_succ, adaptivePSOStepWith_fst, clampedPSOStep_gbest]
  have hle := ParticleSwarm.f_nextGBest_le_curr (psoFitness R_sum) (clampedPSOStep R_sum v_max
    { inertia := fun _ ↦
        (adaptivePSOTrajectoryWith stepInertia R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).2.ω
      cognitive := c₁, social := c₂, cogRand := r₁, socRand := r₂ } t
    (adaptivePSOTrajectoryWith stepInertia R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).1).pbest
    (adaptivePSOTrajectoryWith stepInertia R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).1.gbest
  simp only [psoFitness_apply, neg_le_neg_iff] at hle; exact hle

end AdaptivePSOWith

section AdaptivePSO

variable {L N : ℕ} [NeZero L] (R_sum : (Fin N → ℝ) → ℝ) (v_max c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin L → ℝ)

/-- Single coupled step of velocity-clamped, box-projected PSO using the literal unclamped
Algorithm 2 (`alg:AAP`, `arXiv:2103.08871v2`) adaptive inertia update `adjustAdaptiveInertia`. -/
noncomputable def unclampedAdaptivePSOStep (t : ℕ)
    (st : ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ) × AdaptiveInertiaRule) :
    ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ) × AdaptiveInertiaRule :=
  adaptivePSOStepWith adjustAdaptiveInertia R_sum v_max c₁ c₂ r₁ r₂ t st
/-- Definitional unfolding of `unclampedAdaptivePSOStep`. -/
theorem unclampedAdaptivePSOStep_def (t : ℕ)
    (st : ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ) × AdaptiveInertiaRule) :
    unclampedAdaptivePSOStep R_sum v_max c₁ c₂ r₁ r₂ t st =
      adaptivePSOStepWith adjustAdaptiveInertia R_sum v_max c₁ c₂ r₁ r₂ t st := by rfl

/-- Coupled adaptive-inertia PSO trajectory using the literal unclamped Algorithm 2 update
`adjustAdaptiveInertia`. -/
noncomputable def unclampedAdaptivePSOTrajectory (X₀ V₀ : Fin L → Fin N → ℝ)
    (st₀ : AdaptiveInertiaRule) :
    ℕ → ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ) × AdaptiveInertiaRule :=
  adaptivePSOTrajectoryWith adjustAdaptiveInertia R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀
/-- Definitional unfolding of `unclampedAdaptivePSOTrajectory`. -/
theorem unclampedAdaptivePSOTrajectory_def (X₀ V₀ : Fin L → Fin N → ℝ) (st₀ : AdaptiveInertiaRule)
    (t : ℕ) : unclampedAdaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t =
      adaptivePSOTrajectoryWith adjustAdaptiveInertia R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t := by
  rfl
/-- Step 0 state of `unclampedAdaptivePSOTrajectory`. -/
@[simp, grind =] lemma unclampedAdaptivePSOTrajectory_zero (X₀ V₀ : Fin L → Fin N → ℝ)
    (st₀ : AdaptiveInertiaRule) :
    unclampedAdaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ 0 =
      (ParticleSwarm.swarmInit (psoFitness R_sum) X₀ V₀, st₀) := by rfl
/-- Step `t + 1` transition of `unclampedAdaptivePSOTrajectory`. -/
@[simp, grind =] lemma unclampedAdaptivePSOTrajectory_succ (X₀ V₀ : Fin L → Fin N → ℝ)
    (st₀ : AdaptiveInertiaRule) (t : ℕ) :
    unclampedAdaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ (t + 1) =
      unclampedAdaptivePSOStep R_sum v_max c₁ c₂ r₁ r₂ t
        (unclampedAdaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t) := by rfl

/-- Global-best feasibility persistence along `unclampedAdaptivePSOTrajectory`. -/
theorem unclampedAdaptivePSOTrajectory_gbest_mem {X₀ : Fin L → Fin N → ℝ}
    (hX₀ : ∀ i : Fin L, X₀ i ∈ continuousPhaseSet N) (V₀ : Fin L → Fin N → ℝ)
    (st₀ : AdaptiveInertiaRule) (t : ℕ) :
    (unclampedAdaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).1.gbest ∈
      continuousPhaseSet N :=
  adaptivePSOTrajectoryWith_gbest_mem adjustAdaptiveInertia R_sum v_max c₁ c₂ r₁ r₂ hX₀ V₀ st₀ t

/-- Global-best sum achievable rate along `unclampedAdaptivePSOTrajectory` is monotone. -/
theorem monotone_unclampedAdaptivePSO_sumRate (X₀ V₀ : Fin L → Fin N → ℝ)
    (st₀ : AdaptiveInertiaRule) : Monotone fun t ↦
      R_sum (unclampedAdaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).1.gbest :=
  monotone_adaptivePSOWith_sumRate adjustAdaptiveInertia R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀

/-- Single coupled step of velocity-clamped, box-projected PSO with adaptive inertia weight
adjustment and the formalization's `[0.1, 1.1]` boundedness guard (not in `IRS-DAC.tex`). -/
noncomputable def adaptivePSOStep (t : ℕ)
    (st : ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ) × AdaptiveInertiaRule) :
    ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ) × AdaptiveInertiaRule :=
  adaptivePSOStepWith (clampedAdaptiveInertia (1 / 10) (11 / 10)) R_sum v_max c₁ c₂ r₁ r₂ t st
/-- Definitional unfolding of `adaptivePSOStep`. -/
theorem adaptivePSOStep_def (t : ℕ)
    (st : ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ) × AdaptiveInertiaRule) :
    adaptivePSOStep R_sum v_max c₁ c₂ r₁ r₂ t st =
      adaptivePSOStepWith (clampedAdaptiveInertia (1 / 10) (11 / 10))
        R_sum v_max c₁ c₂ r₁ r₂ t st := by rfl

/-- Coupled adaptive-inertia PSO trajectory initialized at `(X₀, V₀)` and `st₀`. -/
noncomputable def adaptivePSOTrajectory (X₀ V₀ : Fin L → Fin N → ℝ) (st₀ : AdaptiveInertiaRule) :
    ℕ → ParticleSwarm.SwarmState (Fin L) (Fin N → ℝ) × AdaptiveInertiaRule :=
  adaptivePSOTrajectoryWith (clampedAdaptiveInertia (1 / 10) (11 / 10))
    R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀
/-- Definitional unfolding of `adaptivePSOTrajectory`. -/
theorem adaptivePSOTrajectory_def (X₀ V₀ : Fin L → Fin N → ℝ) (st₀ : AdaptiveInertiaRule) (t : ℕ) :
    adaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t =
      adaptivePSOTrajectoryWith (clampedAdaptiveInertia (1 / 10) (11 / 10))
        R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t := by rfl
/-- Step 0 state of `adaptivePSOTrajectory`. -/
@[simp, grind =] lemma adaptivePSOTrajectory_zero (X₀ V₀ : Fin L → Fin N → ℝ)
    (st₀ : AdaptiveInertiaRule) : adaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ 0 =
      (ParticleSwarm.swarmInit (psoFitness R_sum) X₀ V₀, st₀) := by rfl
/-- Step `t + 1` transition of `adaptivePSOTrajectory`. -/
@[simp, grind =] lemma adaptivePSOTrajectory_succ (X₀ V₀ : Fin L → Fin N → ℝ)
    (st₀ : AdaptiveInertiaRule) (t : ℕ) :
    adaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ (t + 1) =
      adaptivePSOStep R_sum v_max c₁ c₂ r₁ r₂ t
        (adaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t) := by rfl

/-- If the initial inertia weight lies in `[1 / 10, 11 / 10]`, it remains there along
`adaptivePSOTrajectory`. -/
theorem adaptivePSOTrajectory_ω_mem_Icc (X₀ V₀ : Fin L → Fin N → ℝ) {st₀ : AdaptiveInertiaRule}
    (hω₀ : st₀.ω ∈ Set.Icc (1 / 10) (11 / 10)) (t : ℕ) :
    (adaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).2.ω ∈
      Set.Icc (1 / 10) (11 / 10) := by
  cases t with
  | zero => exact hω₀
  | succ t =>
    rw [adaptivePSOTrajectory_succ, adaptivePSOStep_def, adaptivePSOStepWith_snd]
    exact clampedAdaptiveInertia_paper_ω_mem_Icc _ _

/-- Global-best feasibility persistence along `adaptivePSOTrajectory`. -/
theorem adaptivePSOTrajectory_gbest_mem {X₀ : Fin L → Fin N → ℝ}
    (hX₀ : ∀ i : Fin L, X₀ i ∈ continuousPhaseSet N) (V₀ : Fin L → Fin N → ℝ)
    (st₀ : AdaptiveInertiaRule) (t : ℕ) :
    (adaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).1.gbest ∈ continuousPhaseSet N :=
  adaptivePSOTrajectoryWith_gbest_mem (clampedAdaptiveInertia (1 / 10) (11 / 10))
    R_sum v_max c₁ c₂ r₁ r₂ hX₀ V₀ st₀ t

/-- Global-best sum achievable rate along `adaptivePSOTrajectory` is monotone nondecreasing. -/
theorem monotone_adaptivePSO_sumRate (X₀ V₀ : Fin L → Fin N → ℝ) (st₀ : AdaptiveInertiaRule) :
    Monotone fun t ↦
      R_sum (adaptivePSOTrajectory R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀ t).1.gbest :=
  monotone_adaptivePSOWith_sumRate (clampedAdaptiveInertia (1 / 10) (11 / 10))
    R_sum v_max c₁ c₂ r₁ r₂ X₀ V₀ st₀

end AdaptivePSO

/-! ### Discrete Quantization of PSO Solutions -/

/-- Quantized `B`-bit discrete RIS phase-shift vector obtained by nearest-point Euclidean
quantization of a continuous PSO solution `θ_best`. -/
noncomputable def quantizedPSOPhase (N B : ℕ) (θ_best : Fin N → ℝ) : Fin N → ℝ :=
  nearestDiscretePhase N B θ_best
/-- Definitional unfolding of `quantizedPSOPhase`. -/
theorem quantizedPSOPhase_def (N B : ℕ) (θ_best : Fin N → ℝ) :
    quantizedPSOPhase N B θ_best = nearestDiscretePhase N B θ_best := by rfl

/-- `quantizedPSOPhase N B θ_best` always belongs to `discretePhaseSet N B`. -/
theorem quantizedPSOPhase_mem (N B : ℕ) (θ_best : Fin N → ℝ) :
    quantizedPSOPhase N B θ_best ∈ discretePhaseSet N B := nearestDiscretePhase_mem N B θ_best

/-- On `[0, 2π - π / 2^B]^N`, `quantizedPSOPhase N B θ_best` approximates `θ_best` within
`π / 2^B` in sup norm. -/
theorem norm_quantizedPSOPhase_sub_le_of_le (N B : ℕ) {θ_best : Fin N → ℝ}
    (h0 : ∀ n : Fin N, 0 ≤ θ_best n)
    (h1 : ∀ n : Fin N, θ_best n ≤ 2 * Real.pi - Real.pi / (2 ^ B : ℝ)) :
    ‖quantizedPSOPhase N B θ_best - θ_best‖ ≤ Real.pi / (2 ^ B : ℝ) :=
  norm_nearestDiscretePhase_sub_le_of_le N B h0 h1

/-- On `continuousPhaseSet N`, `quantizedPSOPhase N B θ_best` approximates `θ_best` within
`2π / 2^B` in sup norm. -/
theorem norm_quantizedPSOPhase_sub_le (N B : ℕ) {θ_best : Fin N → ℝ}
    (hθ : θ_best ∈ continuousPhaseSet N) :
    ‖quantizedPSOPhase N B θ_best - θ_best‖ ≤ 2 * Real.pi / (2 ^ B : ℝ) :=
  norm_nearestDiscretePhase_sub_le N B hθ

/-- Quantized `B`-bit discrete RIS phase-shift vector obtained by unit-circle chordal
quantization of `θ_best`. -/
noncomputable def circleQuantizedPSOPhase (N B : ℕ) (θ_best : Fin N → ℝ) : Fin N → ℝ :=
  nearestCircleDiscretePhase N B θ_best
/-- Definitional unfolding of `circleQuantizedPSOPhase`. -/
theorem circleQuantizedPSOPhase_def (N B : ℕ) (θ_best : Fin N → ℝ) :
    circleQuantizedPSOPhase N B θ_best = nearestCircleDiscretePhase N B θ_best := by rfl

/-- `circleQuantizedPSOPhase N B θ_best` always belongs to `discretePhaseSet N B`. -/
theorem circleQuantizedPSOPhase_mem (N B : ℕ) (θ_best : Fin N → ℝ) :
    circleQuantizedPSOPhase N B θ_best ∈ discretePhaseSet N B :=
  nearestCircleDiscretePhase_mem N B θ_best

/-- Entrywise RIS phase matrix approximation bound `≤ π / 2^B` for `circleQuantizedPSOPhase`. -/
theorem norm_risPhaseMatrix_circleQuantizedPSOPhase_sub_apply_le (N B : ℕ) (θ_best : Fin N → ℝ)
    (i j : Fin N) : ‖risPhaseMatrix (circleQuantizedPSOPhase N B θ_best) i j -
      risPhaseMatrix θ_best i j‖ ≤ Real.pi / (2 ^ B : ℝ) :=
  norm_risPhaseMatrix_nearestCircleDiscretePhase_sub_apply_le N B θ_best i j

/-- The quantized output of `risPSOTrajectory` at step `T` lies in `discretePhaseSet N B`. -/
theorem risPSOTrajectory_quantizedPSOPhase_mem {L N B : ℕ} [NeZero L]
    (R_sum : (Fin N → ℝ) → ℝ) (c : ParticleSwarm.SwarmCoeffs (Fin L))
    (X₀ V₀ : Fin L → EuclideanSpace ℝ (Fin N)) (T : ℕ) :
    quantizedPSOPhase N B (risPSOTrajectory R_sum c X₀ V₀ T).gbest.ofLp ∈ discretePhaseSet N B :=
  quantizedPSOPhase_mem N B _

/-- The quantized output of `clampedPSOTrajectory` at step `T` lies in `discretePhaseSet N B`. -/
theorem clampedPSOTrajectory_quantizedPSOPhase_mem {L N B : ℕ} [NeZero L]
    (R_sum : (Fin N → ℝ) → ℝ) (v_max : ℝ) (c : ParticleSwarm.SwarmCoeffs (Fin L))
    (X₀ V₀ : Fin L → Fin N → ℝ) (T : ℕ) :
    quantizedPSOPhase N B (clampedPSOTrajectory R_sum v_max c X₀ V₀ T).gbest ∈
      discretePhaseSet N B := quantizedPSOPhase_mem N B _

/-- Quantized `risPSOTrajectory` global-best RIS phase matrix approximates `gbest T` within
`π / 2^B` entrywise. -/
theorem risPSOTrajectory_circleQuantizedPSOPhase_approx {L N B : ℕ} [NeZero L]
    (R_sum : (Fin N → ℝ) → ℝ) (c : ParticleSwarm.SwarmCoeffs (Fin L))
    (X₀ V₀ : Fin L → EuclideanSpace ℝ (Fin N)) (T : ℕ) (i j : Fin N) :
    ‖risPhaseMatrix (circleQuantizedPSOPhase N B
        (risPSOTrajectory R_sum c X₀ V₀ T).gbest.ofLp) i j -
      risPhaseMatrix (risPSOTrajectory R_sum c X₀ V₀ T).gbest.ofLp i j‖ ≤
      Real.pi / (2 ^ B : ℝ) := norm_risPhaseMatrix_circleQuantizedPSOPhase_sub_apply_le N B _ i j

/-- Quantized `clampedPSOTrajectory` global-best RIS phase matrix approximates `gbest T` within
`π / 2^B` entrywise. -/
theorem clampedPSOTrajectory_circleQuantizedPSOPhase_approx {L N B : ℕ} [NeZero L]
    (R_sum : (Fin N → ℝ) → ℝ) (v_max : ℝ) (c : ParticleSwarm.SwarmCoeffs (Fin L))
    (X₀ V₀ : Fin L → Fin N → ℝ) (T : ℕ) (i j : Fin N) :
    ‖risPhaseMatrix (circleQuantizedPSOPhase N B
        (clampedPSOTrajectory R_sum v_max c X₀ V₀ T).gbest) i j -
      risPhaseMatrix (clampedPSOTrajectory R_sum v_max c X₀ V₀ T).gbest i j‖ ≤
      Real.pi / (2 ^ B : ℝ) := norm_risPhaseMatrix_circleQuantizedPSOPhase_sub_apply_le N B _ i j

end Papers.arxiv_2103_08871

end
