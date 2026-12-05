module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2102_12016.ErrataHelpers

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Chernoff Counterexample Simulation Trajectory and Invariants (`arXiv:2102.12016`)

Algebraic `α` sign discrepancy counterexample (`chernoff_alpha_typo_counterexample`), finite
product Bernoulli space `(Fin chernoffN → Bool, chernoffP)`, deterministic simulation state
`SimState`, step/run dynamics (`simStep`, `simRun`, `stateOfSim`, `chernoffTraj`), and proof that
every realization `chernoffTraj ω` is a valid repaired `IsRSDFOTrajectory`.

## Main declarations

- `Papers.arxiv_2102_12016.chernoff_alpha_typo_counterexample`
- `chernoffJ`, `chernoffK`, `chernoffN`, `chernoffP`, `chernoffJ_eq`, `chernoffK_eq`,
  `chernoffN_eq`, `chernoffP_def`
- `SimState`, `simStep`, `simRun`, `stateOfSim`, `chernoffTraj`, and state/step accessor lemmas
- `simRun_invariants`, `chernoff_step_exact_e0`, `chernoffTraj_isRSDFOTrajectory`

## Source correspondence

- `dfbgn.tex` (`arXiv:2102.12016`):
  - `` (lines 716–781): `chernoff_alpha_typo_counterexample` and trajectory
    construction supporting `Papers/arxiv_2102_12016/ChernoffErrata.lean`.

## Formalization Notes

Witnesses the `(1 - δ)(1 - δ_S) ≠ 1 - (δ + δ_S + δ δ_S)` sign discrepancy and provides the
repaired `IsRSDFOTrajectory` family used in `Papers/arxiv_2102_12016/ChernoffErrata.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2102_12016

section Erratum3ChernoffSim

/-- **Algebraic identity discrepancy (`dfbgn.tex` line 769)**: `α := δ + δ_S + δ * δ_S` versus
`1 - (1 - δ) * (1 - δ_S) = δ + δ_S - δ * δ_S`. -/
public theorem chernoff_alpha_typo_counterexample :
    ∃ δ δ_S : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < δ_S ∧ δ_S < 1 ∧
      (1 - δ) * (1 - δ_S) ≠ 1 - (δ + δ_S + δ * δ_S) :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

public section

/-- Number of Bernoulli coin indices examined in the Chernoff counterexample simulation. -/
abbrev chernoffJ : ℕ := 20000
/-- Horizon iteration index `K` in the Chernoff counterexample. -/
abbrev chernoffK : ℕ := 28999
/-- Total number of coin coordinates `N = K + 1` in the product probability space. -/
abbrev chernoffN : ℕ := 29000

theorem chernoffJ_eq : chernoffJ = 20000 := by dsimp [chernoffJ]
theorem chernoffK_eq : chernoffK = 28999 := by dsimp [chernoffK]
theorem chernoffN_eq : chernoffN = 29000 := by dsimp [chernoffN]

/-- Product uniform Bernoulli measure on `Fin chernoffN → Bool`. -/
noncomputable abbrev chernoffP : Measure (Fin chernoffN → Bool) :=
  Measure.pi fun _ : Fin chernoffN ↦ uniformOn (Set.univ : Set Bool)

theorem chernoffP_def :
    chernoffP = Measure.pi fun _ : Fin chernoffN ↦ uniformOn (Set.univ : Set Bool) := by
  dsimp [chernoffP]

end

@[expose] public section

/-- Simulation state tracking coordinate `t`, radius `Δ`, `CHECK_MODEL`, and coin index `j`. -/
structure SimState where
  /-- Current scalar coordinate along `e₀`. -/
  t : ℝ
  /-- Current trust-region radius `Δ`. -/
  Δ : ℝ
  /-- Next `CHECK_MODEL` flag. -/
  cm : Bool
  /-- Next unconsumed Bernoulli coin index. -/
  j : ℕ

end

public section

/-- One deterministic transition of the Chernoff counterexample simulation given outcomes `ω`. -/
noncomputable def simStep (ω : Fin chernoffN → Bool) (s : SimState) : SimState :=
  if s.cm then { t := s.t, Δ := (1 / 2 : ℝ) * s.Δ, cm := false, j := s.j }
  else if h : s.j < chernoffN then
    if ω ⟨s.j, h⟩ then { t := s.t - s.Δ, Δ := min (64 * s.Δ) 10, cm := false, j := s.j + 1 }
    else { t := s.t, Δ := (1 / 2 : ℝ) * s.Δ, cm := true, j := s.j + 1 }
  else
    let mHat : ReducedQuadModel 1 :=
      { constVal := (1 / 2 : ℝ) * s.t ^ 2, gradHat := EuclideanSpace.single 0 s.t,
        hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) }
    let sHat := Optimization.cauchyPoint
      (Matrix.toEuclideanCLM (𝕜 := ℝ) mHat.hessHat) mHat.gradHat s.Δ
    @ite SimState (IsCriticalityCondition errataParams1 mHat s.Δ True)
      (Classical.propDecidable _)
      { t := s.t, Δ := (1 / 2 : ℝ) * s.Δ, cm := false, j := s.j + 1 }
      (if ‖sHat‖ < (1 / 4 : ℝ) * s.Δ then
        { t := s.t, Δ := (1 / 2 : ℝ) * s.Δ, cm := false, j := s.j + 1 }
      else
        { t := s.t + sHat.ofLp 0, Δ := min (max (64 * s.Δ) (64 * ‖sHat‖)) 10,
          cm := false, j := s.j + 1 })

/-- Simulated `SimState` at iteration `k` starting from `t = 10^7, Δ = 1, cm = false, j = 0`. -/
noncomputable def simRun (ω : Fin chernoffN → Bool) : ℕ → SimState
  | 0 => { t := 10 ^ 7, Δ := 1, cm := false, j := 0 }
  | k + 1 => simStep ω (simRun ω k)

/-- Embedding of `SimState` into a genuine `RSDFOState 2 1` state. -/
noncomputable def stateOfSim (ω : Fin chernoffN → Bool) (s : SimState) : RSDFOState 2 1 :=
  let x := s.t • EuclideanSpace.single (0 : Fin 2) 1
  if s.cm then
    { x := x, Δ := s.Δ, checkModel := true, Q := unitCol 2 1,
      mHat := { constVal := quadObj 2 x, gradHat := 0,
                hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) }, sHat := 0 }
  else if h : s.j < chernoffN then
    if ω ⟨s.j, h⟩ then
      { x := x, Δ := s.Δ, checkModel := false, Q := unitCol 2 0,
        mHat := { constVal := quadObj 2 x, gradHat := EuclideanSpace.single 0 s.t,
                  hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) },
        sHat := EuclideanSpace.single 0 (-s.Δ) }
    else
      { x := x, Δ := s.Δ, checkModel := false, Q := unitCol 2 1,
        mHat := { constVal := quadObj 2 x, gradHat := EuclideanSpace.single 0 11,
                  hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) },
        sHat := EuclideanSpace.single 0 (-s.Δ) }
  else
    { x := x, Δ := s.Δ, checkModel := false, Q := unitCol 2 0,
      mHat := { constVal := quadObj 2 x, gradHat := EuclideanSpace.single 0 s.t,
                hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) },
      sHat := Optimization.cauchyPoint
        (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        (EuclideanSpace.single 0 s.t) s.Δ }

/-- Realized `RSDFOState 2 1` trajectory for outcome `ω`. -/
noncomputable def chernoffTraj (ω : Fin chernoffN → Bool) (k : ℕ) : RSDFOState 2 1 :=
  stateOfSim ω (simRun ω k)

theorem chernoffTraj_def (ω : Fin chernoffN → Bool) (k : ℕ) :
    chernoffTraj ω k = stateOfSim ω (simRun ω k) := by dsimp [chernoffTraj]
theorem simRun_zero (ω : Fin chernoffN → Bool) :
    simRun ω 0 = { t := 10 ^ 7, Δ := 1, cm := false, j := 0 } := by dsimp [simRun]
theorem simRun_succ (ω : Fin chernoffN → Bool) (k : ℕ) :
    simRun ω (k + 1) = simStep ω (simRun ω k) := by dsimp [simRun]
theorem simStep_of_cm (ω : Fin chernoffN → Bool) {s : SimState} (hcm : s.cm = true) :
    simStep ω s = { t := s.t, Δ := (1 / 2 : ℝ) * s.Δ, cm := false, j := s.j } := by
  dsimp [simStep]; rw [ite_eq_left hcm]
theorem simStep_of_cm_false_lt_true (ω : Fin chernoffN → Bool) {s : SimState}
    (hcm : s.cm = false) (hj : s.j < chernoffN) (hω : ω ⟨s.j, hj⟩ = true) :
    simStep ω s = { t := s.t - s.Δ, Δ := min (64 * s.Δ) 10, cm := false, j := s.j + 1 } := by
  dsimp [simStep]; rw [ite_eq_right (by simp [hcm]), dite_eq_left hj, ite_eq_left hω]
theorem simStep_of_cm_false_lt_false (ω : Fin chernoffN → Bool) {s : SimState}
    (hcm : s.cm = false) (hj : s.j < chernoffN) (hω : ω ⟨s.j, hj⟩ = false) :
    simStep ω s = { t := s.t, Δ := (1 / 2 : ℝ) * s.Δ, cm := true, j := s.j + 1 } := by
  dsimp [simStep]
  rw [ite_eq_right (by simp [hcm]), dite_eq_left hj, ite_eq_right (by simp [hω])]
theorem simStep_j_ge (ω : Fin chernoffN → Bool) (s : SimState) : s.j ≤ (simStep ω s).j := by
  dsimp [simStep]; split_ifs <;> simp
theorem simStep_j_le_succ (ω : Fin chernoffN → Bool) (s : SimState) :
    (simStep ω s).j ≤ s.j + 1 := by dsimp [simStep]; split_ifs <;> simp
theorem simStep_j_of_not_cm_of_lt (ω : Fin chernoffN → Bool) {s : SimState}
    (hcm : s.cm = false) (hj : s.j < chernoffN) : (simStep ω s).j = s.j + 1 := by
  dsimp [simStep]; rw [ite_eq_right (by simp [hcm]), dite_eq_left hj]; split_ifs <;> rfl
theorem simStep_and_stateOfSim_eq_of_coin_eq (ω ω' : Fin chernoffN → Bool) (s : SimState)
    (hcoin : s.cm = false → ∀ h : s.j < chernoffN, ω ⟨s.j, h⟩ = ω' ⟨s.j, h⟩) :
    simStep ω s = simStep ω' s ∧ stateOfSim ω s = stateOfSim ω' s := by
  by_cases hcm : s.cm = true
  · exact ⟨by dsimp [simStep]; rw [ite_eq_left hcm, ite_eq_left hcm],
      by dsimp [stateOfSim]; rw [ite_eq_left hcm, ite_eq_left hcm]⟩
  · by_cases hj : s.j < chernoffN
    · have hc := hcoin (Bool.eq_false_iff.mpr hcm) hj
      exact ⟨by dsimp [simStep]; rw [ite_eq_right hcm, dite_eq_left hj, ite_eq_right hcm,
          dite_eq_left hj, hc],
        by dsimp [stateOfSim]; rw [ite_eq_right hcm, dite_eq_left hj, ite_eq_right hcm,
          dite_eq_left hj, hc]⟩
    · exact ⟨by dsimp [simStep]; rw [ite_eq_right hcm, dite_eq_right hj, ite_eq_right hcm,
          dite_eq_right hj],
        by dsimp [stateOfSim]; rw [ite_eq_right hcm, dite_eq_right hj, ite_eq_right hcm,
          dite_eq_right hj]⟩
theorem stateOfSim_x (ω : Fin chernoffN → Bool) (s : SimState) :
    (stateOfSim ω s).x = s.t • EuclideanSpace.single 0 1 := by
  dsimp [stateOfSim]; split_ifs <;> rfl
theorem stateOfSim_Δ (ω : Fin chernoffN → Bool) (s : SimState) : (stateOfSim ω s).Δ = s.Δ := by
  dsimp [stateOfSim]; split_ifs <;> rfl
theorem stateOfSim_cm (ω : Fin chernoffN → Bool) (s : SimState) :
    (stateOfSim ω s).checkModel = s.cm := by
  dsimp [stateOfSim]; split_ifs with h1 <;> [exact h1.symm;
    exact (Bool.eq_false_iff.mpr h1).symm; exact (Bool.eq_false_iff.mpr h1).symm;
    exact (Bool.eq_false_iff.mpr h1).symm]
theorem stateOfSim_Q_of_cm (ω : Fin chernoffN → Bool) {s : SimState} (hcm : s.cm = true) :
    (stateOfSim ω s).Q = unitCol 2 1 := by dsimp [stateOfSim]; rw [ite_eq_left hcm]
theorem stateOfSim_Q_of_not_cm_of_lt_true (ω : Fin chernoffN → Bool) {s : SimState}
    (hcm : s.cm = false) (hj : s.j < chernoffN) (hω : ω ⟨s.j, hj⟩ = true) :
    (stateOfSim ω s).Q = unitCol 2 0 := by
  dsimp [stateOfSim]; rw [ite_eq_right (by simp [hcm]), dite_eq_left hj, ite_eq_left hω]
theorem stateOfSim_Q_of_not_cm_of_lt_false (ω : Fin chernoffN → Bool) {s : SimState}
    (hcm : s.cm = false) (hj : s.j < chernoffN) (hω : ω ⟨s.j, hj⟩ = false) :
    (stateOfSim ω s).Q = unitCol 2 1 := by
  dsimp [stateOfSim]
  rw [ite_eq_right (by simp [hcm]), dite_eq_left hj, ite_eq_right (by simp [hω])]
theorem stateOfSim_Q_of_not_cm_of_not_lt (ω : Fin chernoffN → Bool) {s : SimState}
    (hcm : s.cm = false) (hj : ¬ s.j < chernoffN) : (stateOfSim ω s).Q = unitCol 2 0 := by
  dsimp [stateOfSim]; rw [ite_eq_right (by simp [hcm]), dite_eq_right hj]
theorem stateOfSim_Q_norm_le_one (ω : Fin chernoffN → Bool) (s : SimState) :
    ‖(stateOfSim ω s).Q‖ ≤ 1 := by dsimp [stateOfSim]; split_ifs <;> exact norm_unitCol_le_one 2 _

/-- Invariants of `simRun ω k`: positivity and upper bound on `Δ`, lower bound on `t`, and
preceding `Q = e₁` whenever `cm = true`. -/
theorem simRun_invariants (ω : Fin chernoffN → Bool) (k : ℕ) :
    0 < (simRun ω k).Δ ∧ (simRun ω k).Δ ≤ 10 ∧
      ((10 ^ 7 : ℝ) - 10 * ((simRun ω k).j : ℝ) ≤ (simRun ω k).t) ∧
      ((simRun ω k).cm = true → k ≠ 0 ∧ (simRun ω (k - 1)).cm = false ∧
        (stateOfSim ω (simRun ω (k - 1))).Q = unitCol 2 1) := by
  induction k with
  | zero => exact ⟨by norm_num [simRun], by norm_num [simRun], by norm_num [simRun],
      fun h ↦ by simp [simRun] at h⟩
  | succ k ih =>
    rcases ih with ⟨hΔpos, hΔle, ht_lb, _⟩
    change 0 < (simStep ω (simRun ω k)).Δ ∧ (simStep ω (simRun ω k)).Δ ≤ 10 ∧
      ((10 ^ 7 : ℝ) - 10 * ((simStep ω (simRun ω k)).j : ℝ) ≤ (simStep ω (simRun ω k)).t) ∧
      ((simStep ω (simRun ω k)).cm = true → k + 1 ≠ 0 ∧ (simRun ω (k + 1 - 1)).cm = false ∧
        (stateOfSim ω (simRun ω (k + 1 - 1))).Q = unitCol 2 1)
    have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    by_cases hcm : (simRun ω k).cm = true
    · simp only [simStep, hcm, ↓reduceIte, hsub]
      exact ⟨by positivity, by linarith, ht_lb, fun hf ↦ by cases hf⟩
    · have hcm_f : (simRun ω k).cm = false := Bool.eq_false_iff.mpr hcm
      by_cases hj : (simRun ω k).j < chernoffN
      · by_cases hω : ω ⟨(simRun ω k).j, hj⟩ = true
        · dsimp [simStep]; rw [ite_eq_right hcm, dite_eq_left hj, ite_eq_left hω]
          exact ⟨lt_min (by positivity) (by norm_num), min_le_right _ _,
            by push_cast; linarith, fun hf ↦ by cases hf⟩
        · dsimp [simStep]; rw [ite_eq_right hcm, dite_eq_left hj, ite_eq_right hω]
          refine ⟨by positivity, by linarith, by push_cast; linarith, fun _ ↦ ?_⟩
          exact ⟨Nat.succ_ne_zero k, hcm_f, by
            dsimp [stateOfSim]; rw [ite_eq_right hcm, dite_eq_left hj, ite_eq_right hω]⟩
      · dsimp [simStep]; rw [ite_eq_right hcm, dite_eq_right hj]
        split_ifs
        · exact ⟨by positivity, by linarith, by push_cast; linarith, fun hf ↦ by cases hf⟩
        · exact ⟨by positivity, by linarith, by push_cast; linarith, fun hf ↦ by cases hf⟩
        · refine ⟨lt_min (lt_max_of_lt_left (by positivity)) (by norm_num), min_le_right _ _,
            ?_, fun hf ↦ by cases hf⟩
          have hnorm_s := Optimization.norm_cauchyPoint_le
            (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
            (EuclideanSpace.single 0 (simRun ω k).t) hΔpos.le
          rw [fin_one_norm_eq] at hnorm_s
          have hge := (abs_le.mp (hnorm_s.trans hΔle)).1
          push_cast; linarith

/-- Exact `IsRSDFOStep` transition lemma along coordinate `e₀` when `mHat` is `Q`-fully linear. -/
theorem chernoff_step_exact_e0 {t Δ : ℝ} (hΔ : 0 < Δ)
    {cm : Bool} (hcm : cm = false) {stNext : RSDFOState 2 1}
    (hQNext : stNext.checkModel = true → stNext.Q = unitCol 2 0)
    (hcrit_branch : IsCriticalityCondition errataParams1
      { constVal := quadObj 2 (t • EuclideanSpace.single 0 1), gradHat := EuclideanSpace.single 0 t,
        hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) } Δ True →
      stNext.x = t • EuclideanSpace.single 0 1 ∧ stNext.Δ = (1 / 2 : ℝ) * Δ ∧
        stNext.checkModel = false)
    (hsaf_branch : ¬ IsCriticalityCondition errataParams1
      { constVal := quadObj 2 (t • EuclideanSpace.single 0 1), gradHat := EuclideanSpace.single 0 t,
        hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) } Δ True →
      ‖Optimization.cauchyPoint (Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        (EuclideanSpace.single 0 t) Δ‖ < (1 / 4 : ℝ) * Δ →
      stNext.x = t • EuclideanSpace.single 0 1 ∧ stNext.Δ = (1 / 2 : ℝ) * Δ ∧
        stNext.checkModel = false)
    (hrat_branch : ¬ IsCriticalityCondition errataParams1
      { constVal := quadObj 2 (t • EuclideanSpace.single 0 1), gradHat := EuclideanSpace.single 0 t,
        hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) } Δ True →
      (1 / 4 : ℝ) * Δ ≤ ‖Optimization.cauchyPoint (Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        (EuclideanSpace.single 0 t) Δ‖ →
      stNext.x = (t + (Optimization.cauchyPoint (Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        (EuclideanSpace.single 0 t) Δ).ofLp 0) • EuclideanSpace.single 0 1 ∧
      stNext.Δ = min (max (64 * Δ) (64 * ‖Optimization.cauchyPoint (Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        (EuclideanSpace.single 0 t) Δ‖)) 10 ∧
      stNext.checkModel = false) :
    let x := t • EuclideanSpace.single (0 : Fin 2) 1
    let mHat : ReducedQuadModel 1 :=
      { constVal := quadObj 2 x, gradHat := EuclideanSpace.single 0 t,
        hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) }
    let sHat := Optimization.cauchyPoint
      (Matrix.toEuclideanCLM (𝕜 := ℝ) mHat.hessHat) mHat.gradHat Δ
    IsRSDFOStep errataParams1 (quadObj 2)
      { x := x, Δ := Δ, checkModel := cm, Q := unitCol 2 0, mHat := mHat, sHat := sHat }
      stNext := by
  intro x mHat sHat
  have hx0 : x.ofLp 0 = t := by simp [x]
  have hlin : IsQFullyLinear (quadObj 2) (unitCol 2 0) x Δ
      errataParams1.κef errataParams1.κeg mHat := by
    simpa [mHat] using isQFullyLinear_quadObj_unitCol_one_of_le 2 0 x hΔ.le
      (κef := 1) (κeg := 1) (g := t)
      (by rw [hx0, sub_self, abs_zero]; exact mul_nonneg zero_le_one hΔ.le)
      (by rw [hx0, sub_self, abs_zero]; exact mul_nonneg zero_le_one hΔ.le)
  have hcauchy : IsCauchyStep errataParams1 mHat Δ sHat :=
    isCauchyStep_cauchyPoint (by simp) (by simp) _ hΔ.le
  have hcrit_iff : IsCriticalityCondition errataParams1 mHat Δ
      (IsQFullyLinear (quadObj 2) (unitCol 2 0) x Δ errataParams1.κef errataParams1.κeg mHat) ↔
      IsCriticalityCondition errataParams1 mHat Δ True := by
    simp only [isCriticalityCondition_iff, hlin]
  rw [isRSDFOStep_def]
  refine ⟨by simp [mHat], fin_one_smul_one_isSymm 1, by simp [mHat],
    hcauchy, fun hc ↦ absurd (hcm.symm.trans hc) (by decide), hQNext, ?_, ?_, ?_⟩
  · intro hC; obtain ⟨hx', hΔ', hcm'⟩ := hcrit_branch (hcrit_iff.mp hC)
    exact ⟨hx', by simpa only [errataParams1_γC] using hΔ',
      ⟨fun h ↦ absurd (hcm'.symm.trans h) (by decide), fun hn ↦ absurd hlin hn⟩⟩
  · intro hnotC hs
    have hnotC' : ¬ IsCriticalityCondition errataParams1 mHat Δ True := fun h ↦
      hnotC (hcrit_iff.mpr h)
    have hs' : ‖sHat‖ < (1 / 4 : ℝ) * Δ := by simpa only [errataParams1_βF] using hs
    obtain ⟨hx', hΔ', hcm'⟩ := hsaf_branch hnotC' hs'
    exact ⟨hx', by simpa only [errataParams1_γF] using hΔ',
      ⟨fun h ↦ absurd (hcm'.symm.trans h) (by decide), fun hn ↦ absurd hlin hn⟩⟩
  · intro hnotC hs
    have hnotC' : ¬ IsCriticalityCondition errataParams1 mHat Δ True := fun h ↦
      hnotC (hcrit_iff.mpr h)
    have hnotF : (1 / 4 : ℝ) * Δ ≤ ‖sHat‖ := by simpa only [errataParams1_βF] using hs
    obtain ⟨hx', hΔ', hcm'⟩ := hrat_branch hnotC' hnotF
    have hden_pos : 0 < mHat.eval 0 - mHat.eval sHat := by
      have hg_pos := lt_of_lt_of_le (lt_min errataParams1_admissible.1.εC_pos
          (mul_pos (inv_pos.mpr errataParams1_admissible.1.μ_pos) hΔ))
        (norm_gradHat_ge_min_of_not_isCriticalityCondition hnotC)
      have hM_pos : 0 < max ‖mHat.hessHat‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      exact lt_of_lt_of_le (mul_pos (mul_pos errataParams1_admissible.1.c₁_pos hg_pos)
        (lt_min hΔ (div_pos hg_pos hM_pos))) hcauchy.reduction_ge
    have heval_eq : mHat.eval sHat = quadObj 2 (x + (unitCol 2 0).toEuclideanLin sHat) := by
      have h1 := single_model_eval (quadObj 2 x) t 1 sHat
      have h2 := quadObj_add_unitCol 2 0 x sHat
      rw [hx0] at h2; dsimp [mHat]; rw [h1, h2]; ring
    have hρ : rsdfoRatio (quadObj 2) (unitCol 2 0) x mHat sHat = 1 := by
      rw [rsdfoRatio_def, ← heval_eq, show quadObj 2 x = mHat.eval 0 by simp [mHat],
        div_self hden_pos.ne']
    have hx_add : x + (unitCol 2 0).toEuclideanLin sHat =
        (t + sHat.ofLp 0) • EuclideanSpace.single (0 : Fin 2) 1 := by
      rw [unitCol_toEuclideanLin, add_smul]
    refine ⟨fun _ ↦ hx_add ▸ hx',
      fun hna ↦ absurd (Or.inl (by rw [hρ]; simp; norm_num)) hna,
      fun _ ↦ by simpa only [errataParams1_γinc, errataParams1_γincBar, errataParams1_Δmax]
        using hΔ',
      fun _ hlt _ ↦ by linarith [hρ, show errataParams1.η₂ ≤ 1 by simp; norm_num],
      fun hna ↦ absurd (Or.inl (by rw [hρ]; simp; norm_num)) hna,
      ⟨fun h ↦ absurd (hcm'.symm.trans h) (by decide),
        fun ⟨hlt, _⟩ ↦ by linarith [hρ, show errataParams1.η₂ ≤ 1 by simp; norm_num]⟩⟩

end

private lemma chernoff_step_false_coin_false (ω : Fin chernoffN → Bool) (k : ℕ)
    (hcm : ¬ (simRun ω k).cm = true) (hj : (simRun ω k).j < chernoffN)
    (hω : ¬ ω ⟨(simRun ω k).j, hj⟩ = true)
    (hΔpos : 0 < (simRun ω k).Δ) (hΔle : (simRun ω k).Δ ≤ 10)
    (hQ_next : (chernoffTraj ω (k + 1)).checkModel = true →
      (chernoffTraj ω (k + 1)).Q = (chernoffTraj ω k).Q) :
    IsRSDFOStep errataParams1 (quadObj 2) (chernoffTraj ω k) (chernoffTraj ω (k + 1)) := by
  have hcm_f : (simRun ω k).cm = false := Bool.eq_false_iff.mpr hcm
  have hω_f : ω ⟨(simRun ω k).j, hj⟩ = false := Bool.eq_false_iff.mpr hω
  rw [isRSDFOStep_def]
  have hx1 : ((simRun ω k).t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0 := by simp
  have hnlin0 : ¬ IsQFullyLinear (quadObj 2) (unitCol 2 1)
      ((simRun ω k).t • EuclideanSpace.single 0 1) (simRun ω k).Δ 1 1
      { constVal := quadObj 2 ((simRun ω k).t • EuclideanSpace.single 0 1),
        gradHat := EuclideanSpace.single 0 11, hessHat := (1 : ℝ) • 1 } :=
    not_isQFullyLinear_quadObj_unitCol_of_gt 2 1
      ((simRun ω k).t • EuclideanSpace.single 0 1) hΔpos.le (by rw [hx1]; simp; linarith)
  have hnlin : ¬ IsQFullyLinear (quadObj 2) (chernoffTraj ω k).Q (chernoffTraj ω k).x
      (chernoffTraj ω k).Δ errataParams1.κef errataParams1.κeg (chernoffTraj ω k).mHat := by
    simpa [chernoffTraj, stateOfSim, hcm_f, hj, hω_f] using hnlin0
  have hnc : ¬ IsCriticalityCondition errataParams1 (chernoffTraj ω k).mHat
      (chernoffTraj ω k).Δ (IsQFullyLinear (quadObj 2) (chernoffTraj ω k).Q
        (chernoffTraj ω k).x (chernoffTraj ω k).Δ errataParams1.κef errataParams1.κeg
        (chernoffTraj ω k).mHat) := by
    rw [not_isCriticalityCondition_iff]; left
    simp [chernoffTraj, stateOfSim, hcm_f, hj, hω_f, PiLp.norm_single]
  have hcauchy : IsCauchyStep errataParams1 (chernoffTraj ω k).mHat
      (chernoffTraj ω k).Δ (chernoffTraj ω k).sHat := by
    have hcp : (chernoffTraj ω k).sHat = Optimization.cauchyPoint
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (chernoffTraj ω k).mHat.hessHat)
        (chernoffTraj ω k).mHat.gradHat (chernoffTraj ω k).Δ := by
      simpa [chernoffTraj, stateOfSim, hcm_f, hj, hω_f] using
        (cauchyPoint_fin_one_smul_one_lt (g := 11) (h := 1)
          (Δ := (simRun ω k).Δ) (by norm_num) hΔpos (by linarith)).symm
    rw [hcp]
    exact isCauchyStep_cauchyPoint (by simp) (by simp) _
      (by rw [chernoffTraj, stateOfSim_Δ]; exact hΔpos.le)
  have hnorm_s : ‖(chernoffTraj ω k).sHat‖ = (simRun ω k).Δ := by
    simp [chernoffTraj, stateOfSim, hcm_f, hj, hω_f, PiLp.norm_single,
      Real.norm_of_nonneg hΔpos.le]
  have hx_add : (chernoffTraj ω k).x +
      (chernoffTraj ω k).Q.toEuclideanLin (chernoffTraj ω k).sHat =
      (simRun ω k).t • EuclideanSpace.single (0 : Fin 2) 1 +
        (-(simRun ω k).Δ) • EuclideanSpace.single 1 1 := by
    simp [chernoffTraj, stateOfSim, hcm_f, hj, hω_f, unitCol_toEuclideanLin]
  have hact : quadObj 2 ((simRun ω k).t • EuclideanSpace.single 0 1) -
      quadObj 2 ((simRun ω k).t • EuclideanSpace.single 0 1 +
        (-(simRun ω k).Δ) • EuclideanSpace.single 1 1) =
      -(1 / 2 : ℝ) * (simRun ω k).Δ ^ 2 := by
    have h01 : ⟪(simRun ω k).t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        (-(simRun ω k).Δ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 0 := by
      rw [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_right]; simp
    simp only [quadObj_def, norm_add_sq_real, h01, norm_smul, PiLp.norm_single,
      norm_one, mul_one, Real.norm_eq_abs, sq_abs]; ring
  have hden : (chernoffTraj ω k).mHat.eval 0 -
      (chernoffTraj ω k).mHat.eval (chernoffTraj ω k).sHat =
      11 * (simRun ω k).Δ - (1 / 2 : ℝ) * (simRun ω k).Δ ^ 2 := by
    have he1 := single_model_eval (quadObj 2 ((simRun ω k).t • EuclideanSpace.single 0 1))
      11 1 (EuclideanSpace.single 0 (-(simRun ω k).Δ))
    dsimp [chernoffTraj, stateOfSim]
    rw [ite_eq_right hcm, dite_eq_left hj, ite_eq_right hω]
    simp only [ReducedQuadModel.eval_zero]; rw [he1]; simp; ring
  have hρ_neg : rsdfoRatio (quadObj 2) (chernoffTraj ω k).Q (chernoffTraj ω k).x
      (chernoffTraj ω k).mHat (chernoffTraj ω k).sHat < 0 := by
    rw [rsdfoRatio_def, hx_add, hden]
    have hfx : quadObj 2 (chernoffTraj ω k).x =
        quadObj 2 ((simRun ω k).t • EuclideanSpace.single 0 1) := by
      rw [chernoffTraj, stateOfSim_x]
    rw [hfx, hact]; exact div_neg_of_neg_of_pos (by nlinarith) (by nlinarith)
  have hnext_cm : (chernoffTraj ω (k + 1)).checkModel = true := by
    rw [chernoffTraj, stateOfSim_cm]; change (simStep ω (simRun ω k)).cm = true
    dsimp [simStep]; rw [ite_eq_right hcm, dite_eq_left hj, ite_eq_right hω]
  have hnext_x : (chernoffTraj ω (k + 1)).x = (chernoffTraj ω k).x := by
    rw [chernoffTraj, stateOfSim_x, chernoffTraj, stateOfSim_x]
    change (simStep ω (simRun ω k)).t • _ = _
    dsimp [simStep]; rw [ite_eq_right hcm, dite_eq_left hj, ite_eq_right hω]
  have hnext_Δ : (chernoffTraj ω (k + 1)).Δ = (1 / 2 : ℝ) * (simRun ω k).Δ := by
    rw [chernoffTraj, stateOfSim_Δ]; change (simStep ω (simRun ω k)).Δ = _
    dsimp [simStep]; rw [ite_eq_right hcm, dite_eq_left hj, ite_eq_right hω]
  refine ⟨by simp [chernoffTraj, stateOfSim, hcm_f, hj, hω_f],
    by simp [chernoffTraj, stateOfSim, hcm_f, hj, hω_f],
    by simp [chernoffTraj, stateOfSim, hcm_f, hj, hω_f],
    hcauchy, fun hc ↦ by simp [chernoffTraj, stateOfSim, hcm_f, hj, hω_f] at hc, hQ_next,
    fun hc ↦ absurd hc hnc,
    fun _ hs ↦ by
      rw [hnorm_s, chernoffTraj, stateOfSim_Δ] at hs
      have : (simRun ω k).Δ < (1 / 4 : ℝ) * (simRun ω k).Δ := by simpa using hs
      linarith,
    fun _ _ ↦ ⟨fun ha ↦ absurd ha (fun ha' ↦ ha'.elim
        (fun h2 ↦ absurd hρ_neg (not_lt.mpr (by
          have : (3 / 4 : ℝ) ≤ errataParams1.η₂ := by simp
          linarith)))
        (fun ⟨_, hl⟩ ↦ hnlin hl)),
      fun _ ↦ hnext_x,
      fun h2 ↦ absurd hρ_neg (not_lt.mpr (by
        have : (3 / 4 : ℝ) ≤ errataParams1.η₂ := by simp
        linarith)),
      fun h1 _ _ ↦ absurd hρ_neg (not_lt.mpr (by
        have : (1 / 4 : ℝ) ≤ errataParams1.η₁ := by simp
        linarith)),
      fun _ ↦ by
        rw [hnext_Δ, hnorm_s, chernoffTraj, stateOfSim_Δ]
        simpa using (min_eq_left (by linarith : (1 / 2 : ℝ) * (simRun ω k).Δ ≤
          (simRun ω k).Δ)).symm,
      by
        rw [hnext_cm]
        have hlt₂ : rsdfoRatio (quadObj 2) (chernoffTraj ω k).Q (chernoffTraj ω k).x
            (chernoffTraj ω k).mHat (chernoffTraj ω k).sHat < errataParams1.η₂ :=
          lt_trans hρ_neg (by simp)
        exact ⟨fun _ ↦ ⟨hlt₂, hnlin⟩, fun _ ↦ rfl⟩⟩⟩

/-- Every outcome `ω : Fin chernoffN → Bool` realizes a valid repaired `IsRSDFOTrajectory`. -/
public theorem chernoffTraj_isRSDFOTrajectory (ω : Fin chernoffN → Bool) :
    IsRSDFOTrajectory errataParams1 (quadObj 2)
      ((10 ^ 7 : ℝ) • EuclideanSpace.single 0 1) (chernoffTraj ω) := by
  rw [isRSDFOTrajectory_def]
  refine ⟨by rw [chernoffTraj, stateOfSim_x]; rfl,
    by rw [chernoffTraj, stateOfSim_Δ, simRun_zero]; simp,
    by rw [chernoffTraj, stateOfSim_cm]; rfl, fun k ↦ ?_⟩
  rcases simRun_invariants ω k with ⟨hΔpos, hΔle, ht_lb, _⟩
  have hQ_next : (chernoffTraj ω (k + 1)).checkModel = true →
      (chernoffTraj ω (k + 1)).Q = (chernoffTraj ω k).Q := by
    intro hcm1
    have hcm_sim : (simRun ω (k + 1)).cm = true := by rwa [chernoffTraj, stateOfSim_cm] at hcm1
    have hprev := ((simRun_invariants ω (k + 1)).2.2.2 hcm_sim).2.2
    rw [Nat.add_sub_cancel] at hprev
    dsimp [chernoffTraj, stateOfSim]; rw [ite_eq_left hcm_sim]; exact hprev.symm
  by_cases hcm : (simRun ω k).cm = true
  · rw [isRSDFOStep_def]
    have hx1 : ((simRun ω k).t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0 := by simp
    have hlin : IsQFullyLinear (quadObj 2) (chernoffTraj ω k).Q (chernoffTraj ω k).x
        (chernoffTraj ω k).Δ errataParams1.κef errataParams1.κeg (chernoffTraj ω k).mHat := by
      have hs0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by ext i; simp
      have h1 := isQFullyLinear_quadObj_unitCol_one_of_le 2 1
        ((simRun ω k).t • EuclideanSpace.single 0 (1 : ℝ)) (Δ := (simRun ω k).Δ) (κef := 1)
        (κeg := 1) (g := 0) hΔpos.le
        (by rw [hx1, sub_zero, abs_zero, one_mul]; exact hΔpos.le)
        (by rw [hx1, sub_zero, abs_zero, one_mul]; exact hΔpos.le)
      rw [hs0] at h1; simpa [chernoffTraj, stateOfSim, hcm] using h1
    have hcrit : IsCriticalityCondition errataParams1 (chernoffTraj ω k).mHat
        (chernoffTraj ω k).Δ (IsQFullyLinear (quadObj 2) (chernoffTraj ω k).Q
          (chernoffTraj ω k).x (chernoffTraj ω k).Δ errataParams1.κef errataParams1.κeg
          (chernoffTraj ω k).mHat) := by
      rw [isCriticalityCondition_iff]
      refine ⟨by simp [chernoffTraj, stateOfSim, hcm], Or.inl ?_⟩
      simpa [chernoffTraj, stateOfSim, hcm] using hΔpos
    have hnext_cm : (chernoffTraj ω (k + 1)).checkModel = false := by
      rw [chernoffTraj, stateOfSim_cm]; simp [simRun, simStep, hcm]
    have hnext_x : (chernoffTraj ω (k + 1)).x = (chernoffTraj ω k).x := by
      rw [chernoffTraj, stateOfSim_x, chernoffTraj, stateOfSim_x]; simp [simRun, simStep, hcm]
    have hnext_Δ : (chernoffTraj ω (k + 1)).Δ = errataParams1.γC * (chernoffTraj ω k).Δ := by
      rw [chernoffTraj, stateOfSim_Δ, chernoffTraj, stateOfSim_Δ]; simp [simRun, simStep, hcm]
    have hcauchy : IsCauchyStep errataParams1 (chernoffTraj ω k).mHat (chernoffTraj ω k).Δ
        (chernoffTraj ω k).sHat := by
      rw [isCauchyStep_iff]
      exact ⟨by simp [chernoffTraj, stateOfSim, hcm, hΔpos.le],
        by simp [chernoffTraj, stateOfSim, hcm]⟩
    refine ⟨by simp [chernoffTraj, stateOfSim, hcm], by simp [chernoffTraj, stateOfSim, hcm],
      by simp [chernoffTraj, stateOfSim, hcm], hcauchy, fun _ ↦ hlin, hQ_next,
      fun _ ↦ ⟨hnext_x, hnext_Δ, ⟨fun h ↦ absurd (hnext_cm.symm.trans h) (by decide),
        fun hn ↦ absurd hlin hn⟩⟩, fun hc ↦ absurd hcrit hc, fun hc ↦ absurd hcrit hc⟩
  · by_cases hj : (simRun ω k).j < chernoffN
    · have ht_ge : (10 ^ 6 : ℝ) ≤ (simRun ω k).t := by
        have : ((simRun ω k).j : ℝ) ≤ 29000 := by exact_mod_cast hj.le
        linarith
      by_cases hω : ω ⟨(simRun ω k).j, hj⟩ = true
      · have hcp : Optimization.cauchyPoint (Matrix.toEuclideanCLM (𝕜 := ℝ)
            ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
            (EuclideanSpace.single 0 (simRun ω k).t) (simRun ω k).Δ =
            EuclideanSpace.single 0 (-(simRun ω k).Δ) :=
          cauchyPoint_fin_one_smul_one_lt (by linarith) hΔpos (by linarith)
        have hst_eq : chernoffTraj ω k =
            { x := (simRun ω k).t • EuclideanSpace.single 0 1, Δ := (simRun ω k).Δ,
              checkModel := false, Q := unitCol 2 0,
              mHat := { constVal := quadObj 2 ((simRun ω k).t • EuclideanSpace.single 0 1),
                        gradHat := EuclideanSpace.single 0 (simRun ω k).t,
                        hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) },
              sHat := Optimization.cauchyPoint (Matrix.toEuclideanCLM (𝕜 := ℝ)
                  ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
                (EuclideanSpace.single 0 (simRun ω k).t) (simRun ω k).Δ } := by
          dsimp [chernoffTraj, stateOfSim]
          rw [ite_eq_right hcm, dite_eq_left hj, ite_eq_left hω, hcp]
        rw [hst_eq]
        refine chernoff_step_exact_e0 hΔpos rfl
          (fun h ↦ by have hQ1 := hQ_next h; rwa [hst_eq] at hQ1)
          (fun hC ↦ by
            rw [isCriticalityCondition_iff] at hC
            simp only [PiLp.norm_single, Real.norm_of_nonneg (by linarith :
              0 ≤ (simRun ω k).t)] at hC
            linarith [hC.1, errataParams1_εC])
          (fun _ hs ↦ by
            rw [hcp, PiLp.norm_single, norm_neg, Real.norm_of_nonneg hΔpos.le] at hs; linarith)
          (fun _ _ ↦ by
            have hnext_cm : (chernoffTraj ω (k + 1)).checkModel = false := by
              rw [chernoffTraj, stateOfSim_cm]; change (simStep ω (simRun ω k)).cm = false
              dsimp [simStep]; rw [ite_eq_right hcm, dite_eq_left hj, ite_eq_left hω]
            have hnext_x : (chernoffTraj ω (k + 1)).x =
                ((simRun ω k).t + -(simRun ω k).Δ) • EuclideanSpace.single 0 1 := by
              rw [chernoffTraj, stateOfSim_x]; change (simStep ω (simRun ω k)).t • _ = _
              dsimp [simStep]
              rw [ite_eq_right hcm, dite_eq_left hj, ite_eq_left hω, sub_eq_add_neg]
            have hnext_Δ : (chernoffTraj ω (k + 1)).Δ = min (64 * (simRun ω k).Δ) 10 := by
              rw [chernoffTraj, stateOfSim_Δ]; change (simStep ω (simRun ω k)).Δ = _
              dsimp [simStep]; rw [ite_eq_right hcm, dite_eq_left hj, ite_eq_left hω]
            rw [hcp]
            refine ⟨by simpa [PiLp.single_apply] using hnext_x, ?_, hnext_cm⟩
            simpa [PiLp.norm_single, norm_neg, Real.norm_of_nonneg hΔpos.le, max_self]
              using hnext_Δ)
      · exact chernoff_step_false_coin_false ω k hcm hj hω hΔpos hΔle hQ_next
    · have hst_eq : chernoffTraj ω k =
          { x := (simRun ω k).t • EuclideanSpace.single 0 1, Δ := (simRun ω k).Δ,
            checkModel := false, Q := unitCol 2 0,
            mHat := { constVal := quadObj 2 ((simRun ω k).t • EuclideanSpace.single 0 1),
                      gradHat := EuclideanSpace.single 0 (simRun ω k).t,
                      hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) },
            sHat := Optimization.cauchyPoint (Matrix.toEuclideanCLM (𝕜 := ℝ)
                ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
              (EuclideanSpace.single 0 (simRun ω k).t) (simRun ω k).Δ } := by
        dsimp [chernoffTraj, stateOfSim]; rw [ite_eq_right hcm, dite_eq_right hj]
      have hqt : quadObj 2 ((simRun ω k).t • EuclideanSpace.single 0 1) =
          (1 / 2 : ℝ) * (simRun ω k).t ^ 2 := quadObj_smul_single 2 0 (simRun ω k).t
      rw [hst_eq]
      refine chernoff_step_exact_e0 hΔpos rfl
        (fun h ↦ by have hQ1 := hQ_next h; rwa [hst_eq] at hQ1)
        (fun hC ↦ by
          rw [chernoffTraj, stateOfSim_x, stateOfSim_Δ, stateOfSim_cm]
          dsimp [simRun, simStep]; rw [ite_eq_right hcm, dite_eq_right hj, ← hqt, ite_eq_left hC]
          exact ⟨rfl, rfl, rfl⟩)
        (fun hnotC hs ↦ by
          rw [chernoffTraj, stateOfSim_x, stateOfSim_Δ, stateOfSim_cm]
          dsimp [simRun, simStep]
          rw [ite_eq_right hcm, dite_eq_right hj, ← hqt, ite_eq_right hnotC, ite_eq_left hs]
          exact ⟨rfl, rfl, rfl⟩)
        (fun hnotC hs ↦ by
          rw [chernoffTraj, stateOfSim_x, stateOfSim_Δ, stateOfSim_cm]
          dsimp [simRun, simStep]
          rw [ite_eq_right hcm, dite_eq_right hj, ← hqt, ite_eq_right hnotC,
            ite_eq_right (not_lt.mpr hs)]
          exact ⟨rfl, rfl, rfl⟩)

end Erratum3ChernoffSim

end Papers.arxiv_2102_12016
