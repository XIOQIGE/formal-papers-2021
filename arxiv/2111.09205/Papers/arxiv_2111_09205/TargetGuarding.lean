module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Dorothy, Dipankar Maity, Daigo
   Shishika, Alexander Von Moll, "One Apollonius Circle is Enough for Many Pursuit-Evasion
   Games", arXiv:2111.09205, https://arxiv.org/abs/2111.09205. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Thickening
public import Papers.arxiv_2111_09205.FinalLocationGame
public import Papers.arxiv_2111_09205.Examples
public import Papers.arxiv_2111_09205.TwoTargetExample

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Generalized Target Guarding, Uncertain Speeds, Critical Speed, and Two-Target Escape

Formalizes Generalized Target Guarding (Corollary 5), uncertain-speed robustness (Corollary 7),
critical-speed analysis (Corollary 8), and the Appendix A target-intersection escape continuation
from `arXiv:2111.09205`:

1. **Win Predicates**: `EvaderWinsTargetGuarding` (ties go to the evader),
   `PursuerWinsTargetGuarding`, and `not_evaderWins_and_pursuerWins`.
2. **Corollary 5**: `corollary_generalized_target_guarding`,
   `evader_wins_target_guarding_of_not_disjoint`, and `apDisk_target_dist_pos_and_disjoint`.
3. **Corollary 7**: `corollary_uncertain_max_speed` and `corollary_uncertain_max_speed_nesting`.
4. **Corollary 8**: `IsCriticalSpeed`, `existsUnique_isCriticalSpeed`, `corollary_critical_speed`,
   `target_guarding_wins_all_subsonic_of_voronoi`, `corollary_eight_proof_delta_counterexample`,
   and dynamical evader-win failure witness `corollary_eight_proof_delta_evader_wins`.
5. **Appendix A**: `twoGoal_straightUp_apDisk_intersects_targets_of_gt` for all
   `ν ∈ (goldenSeparationThreshold, 1)` (with specialization
   `twoGoal_straightUp_apDisk_intersects_targets` at `ν = 4 / 5`).

## Main declarations

* `Papers.arxiv_2111_09205.EvaderWinsTargetGuarding`,
  `Papers.arxiv_2111_09205.PursuerWinsTargetGuarding`,
  `Papers.arxiv_2111_09205.not_evaderWins_and_pursuerWins`
* `Papers.arxiv_2111_09205.evader_wins_target_guarding_of_not_disjoint`,
  `Papers.arxiv_2111_09205.apDisk_target_dist_pos_and_disjoint`,
  `Papers.arxiv_2111_09205.corollary_generalized_target_guarding`,
  `Papers.arxiv_2111_09205.corollary_generalized_target_guarding_strategy`
* `Papers.arxiv_2111_09205.corollary_uncertain_max_speed`,
  `Papers.arxiv_2111_09205.corollary_uncertain_max_speed_nesting`
* `Papers.arxiv_2111_09205.IsCriticalSpeed`,
  `Papers.arxiv_2111_09205.existsUnique_isCriticalSpeed`,
  `Papers.arxiv_2111_09205.criticalSpeed_clearance_formula`,
  `Papers.arxiv_2111_09205.corollary_critical_speed`,
  `Papers.arxiv_2111_09205.target_guarding_wins_all_subsonic_of_voronoi`,
  `Papers.arxiv_2111_09205.corollary_eight_proof_delta_counterexample`,
  `Papers.arxiv_2111_09205.corollary_eight_proof_delta_evader_wins`
* `Papers.arxiv_2111_09205.twoGoal_straightUp_apDisk_intersects_targets_of_gt`,
  `Papers.arxiv_2111_09205.twoGoal_straightUp_apDisk_intersects_targets`

## Source correspondence

* `Sections/Implications.tex`: Definition (Generalized Target
  Guarding), Corollary 5, Corollary 7 (``), and Corollary 8
  (``).
* `Sections/appendix.tex`: Appendix A target-intersection escape
  from the symmetric two-target singular surface (``).

## Formalization Notes

* `Sections/Implications.tex` (line 108, proof of Corollary 8,
  `arXiv:2111.09205`): the proof specifies
  `δ = (νCrit / (1 - νCrit)^2 - νEst / (1 - νEst)^2) * ‖r(t₀)‖`, which exceeds the true
  clearance `(νCrit - νEst) / ((1 + νEst) * (1 + νCrit)) * ‖r(t₀)‖` keeping
  `C(νEst, δ) ⊆ A°(νCrit)`. Not only can `C(νEst, δ)` intersect `T`
  (`corollary_eight_proof_delta_counterexample`), but playing Theorem 1 with `δProof` can lose
  target guarding dynamically (`corollary_eight_proof_delta_evader_wins`). The statement of
  Corollary 8 itself holds (`corollary_critical_speed`, `criticalSpeed_clearance_formula`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_09205

open Filter Metric Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Generalized Target Guarding Win Predicates -/

/-- **Evader win condition** (ties go to the evader): `xE t ∈ T` at some `t ≥ t₀` with no
capture strictly before `t` (`∀ s ∈ [t₀, t), xP s ≠ xE s`). -/
def EvaderWinsTargetGuarding {E : Type*} (T : Set E) (t₀ : ℝ) (xE xP : ℝ → E) : Prop :=
  ∃ t ∈ Ici t₀, xE t ∈ T ∧ ∀ s ∈ Ico t₀ t, xP s ≠ xE s

theorem evaderWinsTargetGuarding_def {E : Type*} (T : Set E) (t₀ : ℝ) (xE xP : ℝ → E) :
    EvaderWinsTargetGuarding T t₀ xE xP =
      (∃ t ∈ Ici t₀, xE t ∈ T ∧ ∀ s ∈ Ico t₀ t, xP s ≠ xE s) := rfl

@[simp, grind =]
theorem evaderWinsTargetGuarding_iff {E : Type*} (T : Set E) (t₀ : ℝ) (xE xP : ℝ → E) :
    EvaderWinsTargetGuarding T t₀ xE xP ↔
      ∃ t ∈ Ici t₀, xE t ∈ T ∧ ∀ s ∈ Ico t₀ t, xP s ≠ xE s := Iff.rfl

/-- **Pursuer win condition**: capture occurs at `tCapture ≥ t₀` (`xP tCapture = xE tCapture`)
while `xE` avoids `T` on `[t₀, tCapture]`. -/
def PursuerWinsTargetGuarding {E : Type*} (T : Set E) (t₀ : ℝ) (xE xP : ℝ → E) : Prop :=
  ∃ tCapture ∈ Ici t₀, xP tCapture = xE tCapture ∧ ∀ t ∈ Icc t₀ tCapture, xE t ∉ T

theorem pursuerWinsTargetGuarding_def {E : Type*} (T : Set E) (t₀ : ℝ) (xE xP : ℝ → E) :
    PursuerWinsTargetGuarding T t₀ xE xP =
      (∃ tCapture ∈ Ici t₀, xP tCapture = xE tCapture ∧ ∀ t ∈ Icc t₀ tCapture, xE t ∉ T) := rfl

@[simp, grind =]
theorem pursuerWinsTargetGuarding_iff {E : Type*} (T : Set E) (t₀ : ℝ) (xE xP : ℝ → E) :
    PursuerWinsTargetGuarding T t₀ xE xP ↔
      ∃ tCapture ∈ Ici t₀, xP tCapture = xE tCapture ∧ ∀ t ∈ Icc t₀ tCapture, xE t ∉ T := Iff.rfl

/-- Mutual exclusivity of `EvaderWinsTargetGuarding` and `PursuerWinsTargetGuarding`. -/
theorem not_evaderWins_and_pursuerWins {E : Type*} (T : Set E) (t₀ : ℝ) (xE xP : ℝ → E) :
    ¬ (EvaderWinsTargetGuarding T t₀ xE xP ∧ PursuerWinsTargetGuarding T t₀ xE xP) := by
  rintro ⟨⟨t, ht, hxE_T, hno_cap⟩, ⟨tCap, htCap, hcap, hno_T⟩⟩
  rcases le_or_gt t tCap with hle | hlt
  · exact hno_T t ⟨ht, hle⟩ hxE_T
  · exact hno_cap tCap ⟨htCap, hlt⟩ hcap

/-- If `xE t₀ ∈ T`, the evader wins immediately regardless of `xP`. -/
theorem evaderWins_of_init_mem_target {E : Type*} {T : Set E} {t₀ : ℝ} {xE xP : ℝ → E}
    (hxE : xE t₀ ∈ T) : EvaderWinsTargetGuarding T t₀ xE xP :=
  ⟨t₀, le_rfl, hxE, fun _ hs ↦ absurd hs.2 (not_lt.mpr hs.1)⟩

/-- If `interior (captureDisk ν xE₀ xP₀ δ)` is disjoint from `T`, `pursuitStrategyOfDelta` wins
target guarding against every `ν`-simple-motion evader curve. -/
theorem pursuerWins_of_disjoint_interior_captureDisk {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : Set E} {ν t₀ δ : ℝ} (hν₀ : 0 ≤ ν)
    (hν₁ : ν < 1) (hδ : 0 < δ) {xE₀ xP₀ : E}
    (hdisj : Disjoint (interior (captureDisk ν xE₀ xP₀ δ)) T) {xE : ℝ → E}
    (hxE : IsSimpleMotionCurve xE₀ t₀ ν xE) :
    let xP := pursuitStrategyOfDelta ν t₀ δ xE₀ xP₀ xE
    IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP (firstCaptureTime t₀ xE xP) ∧
      PursuerWinsTargetGuarding T t₀ xE xP := by
  have hspec := pursuitStrategyOfDelta_spec hν₀ hν₁ hδ xE₀ xP₀ hxE
  exact ⟨hspec.1, firstCaptureTime t₀ xE _, hspec.1.le_capture, hspec.1.capture,
    fun t ht hT ↦ Set.disjoint_left.mp hdisj (hspec.2.2.2 t ht) hT⟩

/-- If `captureDisk ν xE₀ xP₀ δ` is disjoint from `T`, `pursuitStrategyOfDelta` wins target
guarding against every `ν`-simple-motion evader curve. -/
theorem pursuerWins_of_disjoint_captureDisk {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : Set E} {ν t₀ δ : ℝ} (hν₀ : 0 ≤ ν)
    (hν₁ : ν < 1) (hδ : 0 < δ) {xE₀ xP₀ : E}
    (hdisj : Disjoint (captureDisk ν xE₀ xP₀ δ) T) {xE : ℝ → E}
    (hxE : IsSimpleMotionCurve xE₀ t₀ ν xE) :
    let xP := pursuitStrategyOfDelta ν t₀ δ xE₀ xP₀ xE
    IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP (firstCaptureTime t₀ xE xP) ∧
      PursuerWinsTargetGuarding T t₀ xE xP :=
  pursuerWins_of_disjoint_interior_captureDisk hν₀ hν₁ hδ (hdisj.mono_left interior_subset) hxE

/-! ### 2. Corollary 5: Generalized Target Guarding -/

section GeneralizedTargetGuarding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Necessity of `apDisk` disjointness**: if `xStar ∈ apDisk ν xE₀ xP₀ ∩ T`, then
`straightLineWait xE₀ xStar t₀ ν` beats every `1`-simple-motion pursuer curve `xP` in target
guarding (whether or not `xP` captures). -/
theorem evader_wins_target_guarding_of_not_disjoint {ν t₀ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {xE₀ xP₀ xStar : E} {T : Set E} (hxStar : xStar ∈ apDisk ν xE₀ xP₀ ∩ T)
    {xP : ℝ → E} (hxP : IsSimpleMotionCurve xP₀ t₀ 1 xP) :
    EvaderWinsTargetGuarding T t₀ (straightLineWait xE₀ xStar t₀ ν) xP ∧
      ¬ PursuerWinsTargetGuarding T t₀ (straightLineWait xE₀ xStar t₀ ν) xP := by
  have hev : EvaderWinsTargetGuarding T t₀ (straightLineWait xE₀ xStar t₀ ν) xP := by
    rcases hν₀.eq_or_lt with rfl | hν_pos
    · have hx_ap := hxStar.1
      rw [mem_apDisk_iff_norm_le le_rfl hν₁, zero_mul, norm_le_zero_iff, sub_eq_zero] at hx_ap
      exact evaderWins_of_init_mem_target
        (by rw [straightLineWait_init xE₀ xStar t₀ le_rfl, ← hx_ap]; exact hxStar.2)
    · refine ⟨t₀ + ‖xStar - xE₀‖ / ν,
        le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hν_pos.le),
        by rw [straightLineWait_at_arrival xE₀ xStar hν_pos]; exact hxStar.2, fun s hs hcap ↦ ?_⟩
      linarith [(evader_dominance_apDisk hν₀ hν₁ hxStar.1 hxP hs.1 hcap).1 hν_pos, hs.2]
  exact ⟨hev, fun hpur ↦ not_evaderWins_and_pursuerWins T t₀ _ xP ⟨hev, hpur⟩⟩

/-- **Explicit half-distance inflation (`δ = d* / 2`)**: for any nonempty closed target `T`
disjoint from `apDisk ν xE₀ xP₀` in a proper space, `d* > 0` and
`captureDisk ν xE₀ xP₀ (d* / 2)` is disjoint from `T`. -/
theorem apDisk_target_dist_pos_and_disjoint [ProperSpace E] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (xE₀ xP₀ : E) {T : Set E} (hT_closed : IsClosed T) (hT_ne : T.Nonempty)
    (hdisj : Disjoint (apDisk ν xE₀ xP₀) T) :
    let dStar : ℝ := sInf ((fun p : E × E ↦ dist p.1 p.2) '' (apDisk ν xE₀ xP₀ ×ˢ T))
    0 < dStar ∧ Disjoint (captureDisk ν xE₀ xP₀ (dStar / 2)) T := by
  intro dStar
  have hcont : ContinuousOn (targetDistanceField T) (apDisk ν xE₀ xP₀) :=
    (continuous_targetDistanceField T).continuousOn
  obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ :=
    exists_mem_finalLocationMinimizers hν₀ hν₁ xE₀ xP₀ hcont
  let D : Set ℝ := (fun p : E × E ↦ dist p.1 p.2) '' (apDisk ν xE₀ xP₀ ×ˢ T)
  have hD_bdd : BddBelow D := ⟨0, by rintro _ ⟨p, _, rfl⟩; exact dist_nonneg⟩
  have hdist_eq : finalLocationMinValue ν xE₀ xP₀ (targetDistanceField T) = dStar := by
    have hneT : Nonempty T := hT_ne.to_subtype
    have ⟨z, hz⟩ := hT_ne
    refine le_antisymm (le_csInf ⟨dist xE₀ z, (xE₀, z),
        ⟨evader_mem_apDisk hν₀ hν₁ xE₀ xP₀, hz⟩, rfl⟩ fun _ ⟨⟨x, w⟩, ⟨hx, hw⟩, heq⟩ ↦ heq ▸
        (finalLocationMinValue_le hcont hx).trans (Metric.infDist_le_dist_of_mem hw))
      (le_csInf ((apDisk_nonempty hν₀ hν₁ xE₀ xP₀).image _) fun _ ⟨x, hx, heq⟩ ↦ ?_)
    rw [← heq, targetDistanceField_def, Metric.infDist_eq_iInf]
    exact le_ciInf fun w ↦ csInf_le hD_bdd ⟨(x, w.1), ⟨hx, w.2⟩, rfl⟩
  have hd_pos : 0 < dStar := by
    by_contra hle
    exact Set.disjoint_left.mp hdisj hxStar_mem ((hT_closed.mem_iff_infDist_zero hT_ne).mpr
      (le_antisymm (by rw [← targetDistanceField_def, hxStar_eq, hdist_eq]; exact not_lt.mp hle)
        Metric.infDist_nonneg))
  have hthick := captureDisk_subset_thickening_of_lt hν₀ hν₁ xE₀ xP₀ (half_pos hd_pos).le
    (half_lt_self hd_pos)
  refine ⟨hd_pos, Set.disjoint_left.mpr fun x hx hT ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp (hthick hx)
  linarith [csInf_le hD_bdd ⟨(y, x), ⟨hy, hT⟩, rfl⟩, dist_comm y x]

private lemma exists_disjoint_captureDisk_of_closed [ProperSpace E] {ν : ℝ} (hν₀ : 0 ≤ ν)
    (hν₁ : ν < 1) (xE₀ xP₀ : E) {T : Set E} (hT_closed : IsClosed T)
    (hdisj : Disjoint (apDisk ν xE₀ xP₀) T) :
    ∃ δ > 0, Disjoint (captureDisk ν xE₀ xP₀ δ) T := by
  obtain ⟨δ, hδ, hsub⟩ := exists_captureDisk_subset_open hν₀ hν₁ xE₀ xP₀ hT_closed.isOpen_compl
    (Set.subset_compl_iff_disjoint_right.mpr hdisj)
  exact ⟨δ, hδ, Set.subset_compl_iff_disjoint_right.mp hsub⟩

/-- **Corollary 5 (Generalized Target Guarding)**:
For any closed target `T` in a proper real Hilbert space and `0 ≤ ν < 1`, there exists `δ > 0`
giving a winning Theorem 1 pursuit strategy iff `Disjoint (apDisk ν xE₀ xP₀) T`. -/
theorem corollary_generalized_target_guarding [ProperSpace E] {ν t₀ : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (xE₀ xP₀ : E) {T : Set E} (hT_closed : IsClosed T) :
    (∃ δ > 0, ∀ xE, IsSimpleMotionCurve xE₀ t₀ ν xE →
      ∃ tCapture xP, IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture ∧
        PursuerWinsTargetGuarding T t₀ xE xP) ↔ Disjoint (apDisk ν xE₀ xP₀) T := by
  constructor
  · rintro ⟨_, _, hwin⟩; by_contra hnot
    obtain ⟨xStar, hx_ap, hx_T⟩ := Set.not_disjoint_iff.mp hnot
    obtain ⟨_, xP, hsol, hpur⟩ := hwin (straightLineWait xE₀ xStar t₀ ν)
      (isSimpleMotionCurve_straightLineWait xE₀ xStar t₀ hν₀)
    exact (evader_wins_target_guarding_of_not_disjoint hν₀ hν₁ ⟨hx_ap, hx_T⟩
      hsol.simpleMotion).2 hpur
  · intro hdisj
    obtain ⟨δ, hδ, hcap⟩ := exists_disjoint_captureDisk_of_closed hν₀ hν₁ xE₀ xP₀ hT_closed hdisj
    exact ⟨δ, hδ, fun xE hxE ↦
      let hres := pursuerWins_of_disjoint_captureDisk hν₀ hν₁ hδ hcap hxE
      ⟨firstCaptureTime t₀ xE _, pursuitStrategyOfDelta ν t₀ δ xE₀ xP₀ xE, hres.1, hres.2⟩⟩

/-- Strategy-space version of Corollary 5 for `admCausalPursuitStrategies` and
`admPursuitStrategies`. -/
theorem corollary_generalized_target_guarding_strategy [ProperSpace E]
    {ν t₀ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (xE₀ xP₀ : E) {T : Set E}
    (hT_closed : IsClosed T) :
    ((∃ σP ∈ admCausalPursuitStrategies xE₀ xP₀ t₀ ν,
        ∀ xE ∈ admEvaderCurves xE₀ t₀ ν, PursuerWinsTargetGuarding T t₀ xE (σP xE)) ↔
      Disjoint (apDisk ν xE₀ xP₀) T) ∧
    ((∃ σP ∈ admPursuitStrategies xE₀ xP₀ t₀ ν,
        ∀ xE ∈ admEvaderCurves xE₀ t₀ ν, PursuerWinsTargetGuarding T t₀ xE (σP xE)) ↔
      Disjoint (apDisk ν xE₀ xP₀) T) := by
  have h1 : Disjoint (apDisk ν xE₀ xP₀) T →
      ∃ σP ∈ admCausalPursuitStrategies xE₀ xP₀ t₀ ν,
        ∀ xE ∈ admEvaderCurves xE₀ t₀ ν, PursuerWinsTargetGuarding T t₀ xE (σP xE) := fun hdisj ↦
    let ⟨δ, hδ, hcap⟩ := exists_disjoint_captureDisk_of_closed hν₀ hν₁ xE₀ xP₀ hT_closed hdisj
    ⟨pursuitStrategyOfDelta ν t₀ δ xE₀ xP₀,
      pursuitStrategyOfDelta_mem_admCausal hν₀ hν₁ hδ xE₀ xP₀,
      fun _ hxE ↦ (pursuerWins_of_disjoint_captureDisk hν₀ hν₁ hδ hcap hxE).2⟩
  have h2 : (∃ σP ∈ admPursuitStrategies xE₀ xP₀ t₀ ν,
        ∀ xE ∈ admEvaderCurves xE₀ t₀ ν, PursuerWinsTargetGuarding T t₀ xE (σP xE)) →
      Disjoint (apDisk ν xE₀ xP₀) T := by
    rintro ⟨σP, hσP, hwin⟩; by_contra hnot
    obtain ⟨xStar, hx_ap, hx_T⟩ := Set.not_disjoint_iff.mp hnot
    have hxE := isSimpleMotionCurve_straightLineWait xE₀ xStar t₀ hν₀
    exact (evader_wins_target_guarding_of_not_disjoint hν₀ hν₁ ⟨hx_ap, hx_T⟩
      (hσP _ hxE).1).2 (hwin _ hxE)
  exact ⟨⟨fun ⟨σP, hσP, hwin⟩ ↦ h2 ⟨σP, admCausalPursuitStrategies_subset _ _ _ _ hσP, hwin⟩,
      h1⟩, ⟨h2, fun hdisj ↦ let ⟨σP, hσP, hwin⟩ := h1 hdisj
      ⟨σP, admCausalPursuitStrategies_subset _ _ _ _ hσP, hwin⟩⟩⟩

end GeneralizedTargetGuarding

/-! ### 3. Corollary 7: Uncertain Maximum Speed -/

section UncertainMaxSpeed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Using any overestimate `νEst ∈ [νTrue, 1)`, `pursuitStrategyOfDelta νEst t₀ δ xE₀ xP₀` is a
causal admissible pursuit strategy for `νTrue`-simple-motion evaders. -/
theorem pursuitStrategyOfDelta_mem_admCausal_of_le [CompleteSpace E] {νTrue νEst t₀ δ : ℝ}
    (hνTrue0 : 0 ≤ νTrue) (hle : νTrue ≤ νEst) (hνEst1 : νEst < 1) (hδ : 0 < δ)
    (xE₀ xP₀ : E) :
    pursuitStrategyOfDelta νEst t₀ δ xE₀ xP₀ ∈
      admCausalPursuitStrategies xE₀ xP₀ t₀ νTrue := by
  have hνEst0 : 0 ≤ νEst := hνTrue0.trans hle
  refine ⟨fun xE hxE ↦ ?_, fun xE₁ hxE₁ xE₂ hxE₂ T hT heq ↦ pursuitStrategyOfDelta_causal hνEst0
    hνEst1 hδ xE₀ xP₀ (hxE₁.mono_speed hle) (hxE₂.mono_speed hle) hT heq⟩
  have hspec := pursuitStrategyOfDelta_spec hνEst0 hνEst1 hδ xE₀ xP₀ (hxE.mono_speed hle)
  exact ⟨hspec.1.simpleMotion, firstCaptureTime t₀ xE _, hspec.1.le_capture, hspec.1.capture⟩

/-- **Corollary 7 (Uncertain Maximum Speed, `corr:robust_strategy`)**:
If `0 ≤ νTrue ≤ νEst < 1` and `δ > 0`, `pursuitStrategyOfDelta νEst t₀ δ xE₀ xP₀` captures every
`νTrue`-simple-motion evader at `tCapture` inside `interior (captureDisk νEst xE₀ xP₀ δ)`. -/
theorem corollary_uncertain_max_speed [CompleteSpace E] {νTrue νEst t₀ δ : ℝ}
    (hνTrue0 : 0 ≤ νTrue) (hle : νTrue ≤ νEst) (hνEst1 : νEst < 1) (hδ : 0 < δ)
    (xE₀ xP₀ : E) {xE : ℝ → E} (hxE : IsSimpleMotionCurve xE₀ t₀ νTrue xE) :
    let xP := pursuitStrategyOfDelta νEst t₀ δ xE₀ xP₀ xE
    let tCapture := firstCaptureTime t₀ xE xP
    IsClosedLoopPursuitSol νEst t₀ δ xE₀ xP₀ xE xP tCapture ∧
      (∀ t, tCapture ≤ t → xP t = xP tCapture) ∧
      (∀ t ∈ Icc t₀ tCapture,
        apDisk νEst (xE t) (xP t) ⊆ interior (captureDisk νEst xE₀ xP₀ δ)) ∧
      (∀ t ∈ Icc t₀ tCapture, xE t ∈ interior (captureDisk νEst xE₀ xP₀ δ)) :=
  pursuitStrategyOfDelta_spec (hνTrue0.trans hle) hνEst1 hδ xE₀ xP₀ (hxE.mono_speed hle)

/-- Capture-region monotonicity (`C°(νTrue) ⊆ C°(νEst)`, strict if `νTrue < νEst` and
`xE₀ ≠ xP₀`) and target-guarding consequence for Corollary 7. -/
theorem corollary_uncertain_max_speed_nesting [CompleteSpace E] {νTrue νEst t₀ δ : ℝ}
    (hνTrue0 : 0 ≤ νTrue) (hle : νTrue ≤ νEst) (hνEst1 : νEst < 1) (hδ : 0 < δ)
    (xE₀ xP₀ : E) :
    interior (captureDisk νTrue xE₀ xP₀ δ) ⊆ interior (captureDisk νEst xE₀ xP₀ δ) ∧
    (νTrue < νEst → xE₀ ≠ xP₀ →
      interior (captureDisk νTrue xE₀ xP₀ δ) ⊂ interior (captureDisk νEst xE₀ xP₀ δ)) ∧
    ∀ T : Set E, Disjoint (captureDisk νEst xE₀ xP₀ δ) T →
      ∀ xE, IsSimpleMotionCurve xE₀ t₀ νTrue xE →
        PursuerWinsTargetGuarding T t₀ xE (pursuitStrategyOfDelta νEst t₀ δ xE₀ xP₀ xE) :=
  ⟨interior_captureDisk_subset_interior_captureDisk_of_le hνTrue0 hle hνEst1 xE₀ xP₀ hδ,
    fun hlt hne ↦
      interior_captureDisk_ssubset_interior_captureDisk_of_lt hνTrue0 hlt hνEst1 hne hδ,
    fun _ hdisj _ hxE ↦ (pursuerWins_of_disjoint_captureDisk (hνTrue0.trans hle) hνEst1 hδ
      hdisj (hxE.mono_speed hle)).2⟩

end UncertainMaxSpeed

/-! ### 4. Corollary 8: Critical Speed and Proof-Formula Witness -/

section CriticalSpeed

/-- Critical speed ratio `νCrit ∈ [0, 1)`: the least `ν ∈ [0, 1)` at which `apDisk ν xE₀ xP₀`
intersects `T`. -/
def IsCriticalSpeed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Set E) (xE₀ xP₀ : E) (νCrit : ℝ) : Prop :=
  νCrit ∈ Ico 0 1 ∧ IsLeast {ν ∈ Ico 0 1 | ¬ Disjoint (apDisk ν xE₀ xP₀) T} νCrit

theorem isCriticalSpeed_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Set E) (xE₀ xP₀ : E) (νCrit : ℝ) :
    IsCriticalSpeed T xE₀ xP₀ νCrit =
      (νCrit ∈ Ico 0 1 ∧ IsLeast {ν ∈ Ico 0 1 | ¬ Disjoint (apDisk ν xE₀ xP₀) T} νCrit) := rfl

@[simp, grind =]
theorem isCriticalSpeed_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Set E) (xE₀ xP₀ : E) (νCrit : ℝ) :
    IsCriticalSpeed T xE₀ xP₀ νCrit ↔
      νCrit ∈ Ico 0 1 ∧ IsLeast {ν ∈ Ico 0 1 | ¬ Disjoint (apDisk ν xE₀ xP₀) T} νCrit := Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equivalence between `IsCriticalSpeed` and `min_{x ∈ A(t₀; ν)} dist(x, T) = 0`. -/
theorem isCriticalSpeed_iff_minDist_eq_zero [ProperSpace E] {T : Set E}
    (hT_closed : IsClosed T) (hT_ne : T.Nonempty) (xE₀ xP₀ : E) (νCrit : ℝ) :
    IsCriticalSpeed T xE₀ xP₀ νCrit ↔ νCrit ∈ Ico 0 1 ∧
      IsLeast {ν ∈ Ico 0 1 | finalLocationMinValue ν xE₀ xP₀ (targetDistanceField T) = 0}
        νCrit := by
  have heq : {ν ∈ Ico 0 1 | ¬ Disjoint (apDisk ν xE₀ xP₀) T} =
      {ν ∈ Ico 0 1 | finalLocationMinValue ν xE₀ xP₀ (targetDistanceField T) = 0} := by
    ext ν; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro hν; constructor
    · intro hnot
      obtain ⟨x, hx_ap, hx_T⟩ := Set.not_disjoint_iff.mp hnot
      have hle := finalLocationMinValue_le (continuous_targetDistanceField T).continuousOn hx_ap
      rw [targetDistanceField_def, Metric.infDist_zero_of_mem hx_T] at hle
      exact le_antisymm hle (le_csInf ((apDisk_nonempty hν.1 hν.2 xE₀ xP₀).image _)
        fun _ ⟨_, _, hy⟩ ↦ hy ▸ Metric.infDist_nonneg)
    · intro hzero
      obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ := exists_mem_finalLocationMinimizers hν.1 hν.2
        xE₀ xP₀ (continuous_targetDistanceField T).continuousOn
      exact Set.not_disjoint_iff.mpr ⟨xStar, hxStar_mem,
        (hT_closed.mem_iff_infDist_zero hT_ne).mpr
          (by rw [← targetDistanceField_def, hxStar_eq, hzero])⟩
  rw [isCriticalSpeed_iff, heq]

/-- **Existence and uniqueness of the critical speed**: if `T` is closed in a proper space and
contains a point `z` with `‖z - xE₀‖ < ‖z - xP₀‖`, there exists a unique `νCrit ∈ [0, 1)`
satisfying `IsCriticalSpeed T xE₀ xP₀ νCrit`. -/
theorem existsUnique_isCriticalSpeed [ProperSpace E] {T : Set E} (hT_closed : IsClosed T)
    (xE₀ xP₀ : E) (hz_ex : ∃ z ∈ T, ‖z - xE₀‖ < ‖z - xP₀‖) :
    ∃! νCrit, IsCriticalSpeed T xE₀ xP₀ νCrit := by
  let S : Set ℝ := {ν ∈ Ico 0 1 | ¬ Disjoint (apDisk ν xE₀ xP₀) T}
  obtain ⟨z, hz_T, hz_lt⟩ := hz_ex
  have hzP_pos : 0 < ‖z - xP₀‖ := lt_of_le_of_lt (norm_nonneg _) hz_lt
  let ν₀ : ℝ := ‖z - xE₀‖ / ‖z - xP₀‖
  have hν₀_mem : ν₀ ∈ Ico 0 1 :=
    ⟨div_nonneg (norm_nonneg _) hzP_pos.le, (div_lt_one hzP_pos).mpr hz_lt⟩
  have hν₀_in : ν₀ ∈ S := ⟨hν₀_mem, Set.not_disjoint_iff.mpr ⟨z,
    (mem_apDisk_iff_norm_le hν₀_mem.1 hν₀_mem.2).mpr
      (by dsimp only [ν₀]; rw [div_mul_cancel₀ _ hzP_pos.ne']), hz_T⟩⟩
  have hS_ne : S.Nonempty := ⟨ν₀, hν₀_in⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  let νCrit : ℝ := sInf S
  have hνCrit_ge : 0 ≤ νCrit := le_csInf hS_ne fun _ h ↦ h.1.1
  have hνCrit_lt : νCrit < 1 := (csInf_le hS_bdd hν₀_in).trans_lt hν₀_mem.2
  let ν₂ : ℝ := (νCrit + 1) / 2
  have hν₂_gt : νCrit < ν₂ := by dsimp only [ν₂]; linarith
  have hν₂_lt : ν₂ < 1 := by dsimp only [ν₂]; linarith
  have hseq_ex : ∀ n : ℕ, ∃ ν ∈ S, ν < min ν₂ (νCrit + 1 / ((n : ℝ) + 1)) := fun n ↦ by
    by_contra hnone
    linarith [le_csInf hS_ne fun ν hν ↦ not_lt.mp fun hlt ↦ hnone ⟨ν, hν, hlt⟩, lt_min hν₂_gt
      (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity] :
        νCrit < νCrit + 1 / ((n : ℝ) + 1))]
  choose νSeq hνSeq_in hνSeq_lt using hseq_ex
  have hνSeq_tend : Tendsto νSeq atTop (𝓝 νCrit) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ csInf_le hS_bdd (hνSeq_in n))
      (fun n ↦ ((hνSeq_lt n).trans_le (min_le_right _ _)).le)
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose xSeq hxSeq using fun n ↦ Set.not_disjoint_iff.mp (hνSeq_in n).2
  have hxSeq_K : ∀ n : ℕ, xSeq n ∈ apDisk ν₂ xE₀ xP₀ ∩ T := fun n ↦ ⟨apDisk_subset_apDisk_of_le
    (hνSeq_in n).1.1 ((hνSeq_lt n).trans_le (min_le_left _ _)).le hν₂_lt xE₀ xP₀ (hxSeq n).1,
    (hxSeq n).2⟩
  obtain ⟨xStar, hxStar_K, φ, hφ_mono, hx_tend⟩ :=
    ((isCompact_apDisk ν₂ xE₀ xP₀).inter_right hT_closed).isSeqCompact hxSeq_K
  have hxStar_mem : xStar ∈ apDisk νCrit xE₀ xP₀ :=
    (mem_apDisk_iff_norm_le hνCrit_ge hνCrit_lt).mpr <| le_of_tendsto_of_tendsto
      ((hx_tend.sub tendsto_const_nhds).norm)
      ((hνSeq_tend.comp hφ_mono.tendsto_atTop).mul (hx_tend.sub tendsto_const_nhds).norm)
      (Eventually.of_forall fun k ↦
        (mem_apDisk_iff_norm_le (hνSeq_in (φ k)).1.1 (hνSeq_in (φ k)).1.2).mp (hxSeq (φ k)).1)
  have hcrit : IsCriticalSpeed T xE₀ xP₀ νCrit := ⟨⟨hνCrit_ge, hνCrit_lt⟩,
    ⟨⟨⟨hνCrit_ge, hνCrit_lt⟩, Set.not_disjoint_iff.mpr ⟨xStar, hxStar_mem, hxStar_K.2⟩⟩,
      fun _ hν ↦ csInf_le hS_bdd hν⟩⟩
  exact ⟨νCrit, hcrit, fun _ h' ↦ h'.2.unique hcrit.2⟩

/-- For `ν ∈ [0, 1)`, `apDisk ν xE₀ xP₀` is disjoint from `T` iff `ν < νCrit`. -/
theorem disjoint_apDisk_iff_lt_of_isCriticalSpeed {T : Set E} {xE₀ xP₀ : E} {νCrit ν : ℝ}
    (hcrit : IsCriticalSpeed T xE₀ xP₀ νCrit) (hν : ν ∈ Ico 0 1) :
    Disjoint (apDisk ν xE₀ xP₀) T ↔ ν < νCrit := by
  constructor
  · intro hdisj; by_contra hge
    obtain ⟨z, hz_ap, hz_T⟩ := Set.not_disjoint_iff.mp hcrit.2.1.2
    exact Set.disjoint_left.mp hdisj
      (apDisk_subset_apDisk_of_le hcrit.1.1 (not_lt.mp hge) hν.2 xE₀ xP₀ hz_ap) hz_T
  · intro hlt; by_contra hnot; linarith [hcrit.2.2 ⟨hν, hnot⟩]

/-- Whenever `xE₀ ≠ xP₀` and `IsCriticalSpeed T xE₀ xP₀ νCrit`,
`interior (apDisk νCrit xE₀ xP₀)` is disjoint from `T`. -/
theorem disjoint_interior_apDisk_of_isCriticalSpeed {T : Set E} {xE₀ xP₀ : E} {νCrit : ℝ}
    (hcrit : IsCriticalSpeed T xE₀ xP₀ νCrit) (hne : xE₀ ≠ xP₀) :
    Disjoint (interior (apDisk νCrit xE₀ xP₀)) T := by
  have : Nontrivial E := ⟨⟨xE₀, xP₀, hne⟩⟩
  rw [Set.disjoint_left]; intro z hz_int hz_T
  have hlt_norm := (mem_interior_apDisk_iff_norm_lt hcrit.1.1 hcrit.1.2).mp hz_int
  have hzP_pos : 0 < ‖z - xP₀‖ := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg _), mul_zero] at hlt_norm
    exact not_lt_of_ge (norm_nonneg _) hlt_norm
  have hν'_lt : ‖z - xE₀‖ / ‖z - xP₀‖ < νCrit := (div_lt_iff₀ hzP_pos).mpr hlt_norm
  have hν'_mem : ‖z - xE₀‖ / ‖z - xP₀‖ ∈ Ico 0 1 :=
    ⟨div_nonneg (norm_nonneg _) hzP_pos.le, hν'_lt.trans hcrit.1.2⟩
  exact Set.disjoint_left.mp
    ((disjoint_apDisk_iff_lt_of_isCriticalSpeed hcrit hν'_mem).mpr hν'_lt)
    ((mem_apDisk_iff_norm_le hν'_mem.1 hν'_mem.2).mpr (div_mul_cancel₀ _ hzP_pos.ne').ge) hz_T

/-- **Repaired clearance formula for Corollary 8**: for `0 ≤ νEst < νCrit < 1` and `xE₀ ≠ xP₀`,
every `δ < (νCrit - νEst) / ((1 + νEst) * (1 + νCrit)) * ‖xE₀ - xP₀‖` keeps
`captureDisk νEst xE₀ xP₀ δ ⊆ interior (apDisk νCrit xE₀ xP₀)`. -/
theorem criticalSpeed_clearance_formula {νEst νCrit : ℝ} (hEst : 0 ≤ νEst)
    (hlt : νEst < νCrit) (hCrit : νCrit < 1) {xE₀ xP₀ : E} (hne : xE₀ ≠ xP₀) {δ : ℝ}
    (hδ : δ < (νCrit - νEst) / ((1 + νEst) * (1 + νCrit)) * ‖xE₀ - xP₀‖) :
    captureDisk νEst xE₀ xP₀ δ ⊆ interior (apDisk νCrit xE₀ xP₀) :=
  captureDisk_subset_interior_apDisk_of_lt hEst hlt hCrit hne hδ

/-- **Corollary 8 (Critical Speed, `corr:critical_speed`)**:
Under `IsCriticalSpeed T xE₀ xP₀ νCrit` for closed `T`: winning pursuer strategies exist iff
`νTrue < νCrit`; any overestimate `νEst ∈ [νTrue, νCrit)` gives a causal winning strategy without
knowing `νTrue`; and for `xE₀ ≠ xP₀`, any positive `δ` below the exact clearance bound wins. -/
theorem corollary_critical_speed [ProperSpace E] {T : Set E}
    (hT_closed : IsClosed T) {xE₀ xP₀ : E} {νCrit : ℝ}
    (hcrit : IsCriticalSpeed T xE₀ xP₀ νCrit) {t₀ νTrue : ℝ} (hν₀ : 0 ≤ νTrue)
    (hν₁ : νTrue < 1) :
    ((∃ σP ∈ admPursuitStrategies xE₀ xP₀ t₀ νTrue,
        ∀ xE ∈ admEvaderCurves xE₀ t₀ νTrue, PursuerWinsTargetGuarding T t₀ xE (σP xE)) ↔
      νTrue < νCrit) ∧
    ((∃ σP ∈ admCausalPursuitStrategies xE₀ xP₀ t₀ νTrue,
        ∀ xE ∈ admEvaderCurves xE₀ t₀ νTrue, PursuerWinsTargetGuarding T t₀ xE (σP xE)) ↔
      νTrue < νCrit) ∧
    (∀ νEst, νTrue ≤ νEst → νEst < νCrit →
      ∃ δ > 0,
        let σP := pursuitStrategyOfDelta νEst t₀ δ xE₀ xP₀
        σP ∈ admCausalPursuitStrategies xE₀ xP₀ t₀ νTrue ∧
        ∀ xE, IsSimpleMotionCurve xE₀ t₀ νTrue xE →
          PursuerWinsTargetGuarding T t₀ xE (σP xE) ∧
          ∀ t ∈ Icc t₀ (firstCaptureTime t₀ xE (σP xE)),
            xE t ∈ interior (captureDisk νEst xE₀ xP₀ δ)) ∧
    (xE₀ ≠ xP₀ → ∀ νEst δ, νTrue ≤ νEst → νEst < νCrit → 0 < δ →
      δ < (νCrit - νEst) / ((1 + νEst) * (1 + νCrit)) * ‖xE₀ - xP₀‖ →
      Disjoint (captureDisk νEst xE₀ xP₀ δ) T ∧
      ∀ xE, IsSimpleMotionCurve xE₀ t₀ νTrue xE →
        PursuerWinsTargetGuarding T t₀ xE (pursuitStrategyOfDelta νEst t₀ δ xE₀ xP₀ xE)) := by
  have hstrat :=
    corollary_generalized_target_guarding_strategy (t₀ := t₀) hν₀ hν₁ xE₀ xP₀ hT_closed
  have hdisj_iff := disjoint_apDisk_iff_lt_of_isCriticalSpeed hcrit ⟨hν₀, hν₁⟩
  refine ⟨hstrat.2.trans hdisj_iff, hstrat.1.trans hdisj_iff, fun νEst hle hlt ↦ ?_,
    fun hne νEst δ hle hlt hδ_pos hδ_lt ↦ ?_⟩
  · have hEst0 : 0 ≤ νEst := hν₀.trans hle
    have hEst1 : νEst < 1 := hlt.trans hcrit.1.2
    obtain ⟨δ, hδ, hcap⟩ := exists_disjoint_captureDisk_of_closed hEst0 hEst1 xE₀ xP₀ hT_closed
      ((disjoint_apDisk_iff_lt_of_isCriticalSpeed hcrit ⟨hEst0, hEst1⟩).mpr hlt)
    exact ⟨δ, hδ, pursuitStrategyOfDelta_mem_admCausal_of_le hν₀ hle hEst1 hδ xE₀ xP₀,
      fun xE hxE ↦ ⟨(pursuerWins_of_disjoint_captureDisk hEst0 hEst1 hδ hcap
        (hxE.mono_speed hle)).2,
        (corollary_uncertain_max_speed hν₀ hle hEst1 hδ xE₀ xP₀ hxE).2.2.2⟩⟩
  · have hcap : Disjoint (captureDisk νEst xE₀ xP₀ δ) T :=
      (disjoint_interior_apDisk_of_isCriticalSpeed hcrit hne).mono_left
        (criticalSpeed_clearance_formula (hν₀.trans hle) hlt hcrit.1.2 hne hδ_lt)
    exact ⟨hcap, fun xE hxE ↦ (pursuerWins_of_disjoint_captureDisk (hν₀.trans hle)
      (hlt.trans hcrit.1.2) hδ_pos hcap (hxE.mono_speed hle)).2⟩

omit [InnerProductSpace ℝ E] in
/-- In the Voronoi-dominated case (`∀ z ∈ T, ‖z - xP₀‖ ≤ ‖z - xE₀‖`) with `xE₀ ≠ xP₀`,
`xE₀ ∉ T`. -/
theorem not_mem_target_of_voronoi_ne {T : Set E} {xE₀ xP₀ : E} (hne : xE₀ ≠ xP₀)
    (hvor : ∀ z ∈ T, ‖z - xP₀‖ ≤ ‖z - xE₀‖) : xE₀ ∉ T := fun hx ↦ by
  have h1 := hvor xE₀ hx; rw [sub_self, norm_zero] at h1
  exact hne (sub_eq_zero.mp (norm_le_zero_iff.mp h1))

/-- **Voronoi non-critical edge case**: when `T` is closed, `∀ z ∈ T, ‖z - xP₀‖ ≤ ‖z - xE₀‖`,
and `xE₀ ∉ T`, no critical speed exists in `[0, 1)` and the pursuer wins target guarding for
every subsonic speed `νTrue ∈ [0, 1)`. -/
theorem target_guarding_wins_all_subsonic_of_voronoi [ProperSpace E] {T : Set E}
    (hT_closed : IsClosed T) {xE₀ xP₀ : E} (hxE₀ : xE₀ ∉ T)
    (hvor : ∀ z ∈ T, ‖z - xP₀‖ ≤ ‖z - xE₀‖) (t₀ : ℝ) :
    (¬ ∃ νCrit, IsCriticalSpeed T xE₀ xP₀ νCrit) ∧
    ∀ νTrue ∈ Ico 0 1,
      ∃ σP ∈ admCausalPursuitStrategies xE₀ xP₀ t₀ νTrue,
        ∀ xE ∈ admEvaderCurves xE₀ t₀ νTrue, PursuerWinsTargetGuarding T t₀ xE (σP xE) := by
  have hall_disj : ∀ ν ∈ Ico 0 1, Disjoint (apDisk ν xE₀ xP₀) T := fun ν hν ↦
    Set.disjoint_left.mpr fun z hz_ap hz_T ↦ by
      have h1 := (mem_apDisk_iff_norm_le hν.1 hν.2).mp hz_ap
      have h2 := hvor z hz_T
      have hzP : ‖z - xP₀‖ = 0 := by nlinarith [norm_nonneg (z - xP₀), hν.2]
      exact hxE₀
        (sub_eq_zero.mp (norm_le_zero_iff.mp (by rw [hzP, mul_zero] at h1; exact h1)) ▸ hz_T)
  exact ⟨fun ⟨νCrit, hcrit⟩ ↦ hcrit.2.1.2 (hall_disj νCrit hcrit.1),
    fun _ hν ↦ (corollary_generalized_target_guarding_strategy hν.1 hν.2 xE₀ xP₀
      hT_closed).1.mpr (hall_disj _ hν)⟩

/-- Variant of `target_guarding_wins_all_subsonic_of_voronoi` under `xE₀ ≠ xP₀`. -/
theorem target_guarding_wins_all_subsonic_of_voronoi_ne [ProperSpace E]
    {T : Set E} (hT_closed : IsClosed T) {xE₀ xP₀ : E} (hne : xE₀ ≠ xP₀)
    (hvor : ∀ z ∈ T, ‖z - xP₀‖ ≤ ‖z - xE₀‖) (t₀ : ℝ) :
    (¬ ∃ νCrit, IsCriticalSpeed T xE₀ xP₀ νCrit) ∧
    ∀ νTrue ∈ Ico 0 1,
      ∃ σP ∈ admCausalPursuitStrategies xE₀ xP₀ t₀ νTrue,
        ∀ xE ∈ admEvaderCurves xE₀ t₀ νTrue, PursuerWinsTargetGuarding T t₀ xE (σP xE) :=
  target_guarding_wins_all_subsonic_of_voronoi hT_closed
    (not_mem_target_of_voronoi_ne hne hvor) hvor t₀

/-- **Proof-formula discrepancy witness for `Implications.tex` L108**:
at `xE₀ = !₂[1, 0]`, `xP₀ = !₂[0, 0]`, `T = {!₂[1, 3 / 4]}`, `IsCriticalSpeed T xE₀ xP₀ (3 / 5)`
holds; taking `νEst = 1 / 2`, the proof formula gives `δProof = 7 / 4` with
`!₂[1, 3 / 4] ∈ interior (captureDisk νEst xE₀ xP₀ δProof)`, whereas every `δ ∈ (0, 1 / 24)` keeps
`captureDisk` disjoint from `T` and wins for all `0 ≤ νTrue ≤ 1 / 2`. -/
theorem corollary_eight_proof_delta_counterexample :
    let xE₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let xP₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let z : EuclideanSpace ℝ (Fin 2) := !₂[1, 3 / 4]
    let T : Set (EuclideanSpace ℝ (Fin 2)) := {z}
    let νCrit : ℝ := 3 / 5
    let νEst : ℝ := 1 / 2
    let δProof : ℝ := (νCrit / (1 - νCrit) ^ 2 - νEst / (1 - νEst) ^ 2) * ‖xE₀ - xP₀‖
    xE₀ ≠ xP₀ ∧ IsCriticalSpeed T xE₀ xP₀ νCrit ∧ δProof = 7 / 4 ∧
    z ∈ interior (captureDisk νEst xE₀ xP₀ δProof) ∧
    ¬ Disjoint (captureDisk νEst xE₀ xP₀ δProof) T ∧
    ∀ δ ∈ Ioo 0 ((νCrit - νEst) / ((1 + νEst) * (1 + νCrit)) * ‖xE₀ - xP₀‖),
      Disjoint (captureDisk νEst xE₀ xP₀ δ) T ∧
      ∀ νTrue ∈ Icc 0 νEst, ∀ t₀ xE, IsSimpleMotionCurve xE₀ t₀ νTrue xE →
        PursuerWinsTargetGuarding T t₀ xE (pursuitStrategyOfDelta νEst t₀ δ xE₀ xP₀ xE) := by
  intro xE₀ xP₀ z T νCrit νEst δProof
  have hne : xE₀ ≠ xP₀ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [xE₀, xP₀, Matrix.cons_val_zero] at h0; norm_num at h0
  have hnorm_sub (a b c d r : ℝ) (hr : 0 ≤ r) (h : (a - c) ^ 2 + (b - d) ^ 2 = r ^ 2) :
      ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[c, d]‖ = r :=
    (sq_eq_sq₀ (norm_nonneg _) hr).mp <| by rw [← vec2_def, ← vec2_def, vec2_sub, norm_sq_vec2, h]
  have hnorm_init : ‖xE₀ - xP₀‖ = 1 := hnorm_sub 1 0 0 0 1 zero_le_one (by norm_num)
  have hnorm_zE : ‖z - xE₀‖ = 3 / 4 := hnorm_sub 1 (3 / 4) 1 0 (3 / 4) (by norm_num) (by norm_num)
  have hnorm_zP : ‖z - xP₀‖ = 5 / 4 := hnorm_sub 1 (3 / 4) 0 0 (5 / 4) (by norm_num) (by norm_num)
  have hcrit : IsCriticalSpeed T xE₀ xP₀ νCrit := by
    refine ⟨⟨by norm_num [νCrit], by norm_num [νCrit]⟩,
      ⟨⟨⟨by norm_num [νCrit], by norm_num [νCrit]⟩,
        Set.not_disjoint_iff.mpr ⟨z, ?_, mem_singleton z⟩⟩, fun ν hν ↦ ?_⟩⟩
    · rw [mem_apDisk_iff_norm_le (by norm_num [νCrit]) (by norm_num [νCrit]), hnorm_zE, hnorm_zP]
      norm_num [νCrit]
    · obtain ⟨w, hw_ap, hw_T⟩ := Set.not_disjoint_iff.mp hν.2
      rw [mem_singleton_iff] at hw_T; subst hw_T
      rw [mem_apDisk_iff_norm_le hν.1.1 hν.1.2, hnorm_zE, hnorm_zP] at hw_ap
      dsimp only [νCrit]; linarith
  have hδProof_eq : δProof = 7 / 4 := by
    dsimp only [δProof]; rw [hnorm_init]; norm_num [νCrit, νEst]
  have hEst : (0 : ℝ) ≤ νEst ∧ νEst < 1 := ⟨by norm_num [νEst], by norm_num [νEst]⟩
  have hα : apAlpha νEst = 4 / 3 := by rw [apAlpha_def]; norm_num [νEst]
  have hβ : apBeta νEst = 1 / 3 := by rw [apBeta_def, hα]; norm_num [νEst]
  have hγ : apGamma νEst = 2 / 3 := by rw [apGamma_def, hα]; norm_num [νEst]
  have hcenter : captureCenter νEst xE₀ xP₀ = !₂[4 / 3, 0] := by
    rw [captureCenter_def, apCenter_def, hα, hβ]; dsimp only [xE₀, xP₀]
    rw [← vec2_def, ← vec2_def, ← vec2_def, vec2_smul, vec2_smul, vec2_sub]
    congr 1 <;> norm_num
  have hrad : captureRadius νEst xE₀ xP₀ δProof = 29 / 12 := by
    rw [captureRadius_def, apRadius_def, hγ, hnorm_init, hδProof_eq]; norm_num
  have hz_int : z ∈ interior (captureDisk νEst xE₀ xP₀ δProof) := by
    rw [interior_captureDisk hEst.1 hEst.2 xE₀ xP₀ (by rw [hδProof_eq]; norm_num),
      mem_ball_iff_norm, hcenter, hrad]
    refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [show z - !₂[4 / 3, 0] = vec2 (-1 / 3) (3 / 4) from by
      dsimp only [z]; rw [← vec2_def, ← vec2_def, vec2_sub]; congr 1 <;> norm_num, norm_sq_vec2]
    norm_num
  refine ⟨hne, hcrit, hδProof_eq, hz_int,
    Set.not_disjoint_iff.mpr ⟨z, interior_subset hz_int, mem_singleton z⟩, fun δ hδ ↦ ?_⟩
  have hdisj : Disjoint (captureDisk νEst xE₀ xP₀ δ) T :=
    (disjoint_interior_apDisk_of_isCriticalSpeed hcrit hne).mono_left
      (criticalSpeed_clearance_formula hEst.1 (by norm_num [νEst, νCrit]) hcrit.1.2 hne hδ.2)
  exact ⟨hdisj, fun νTrue hνTrue t₀ xE hxE ↦
    (pursuerWins_of_disjoint_captureDisk hEst.1 hEst.2 hδ.1 hdisj (hxE.mono_speed hνTrue.2)).2⟩

/-- **Dynamical win-failure witness for `Implications.tex:108`**:
at `xE₀ = (0, 0)`, `xP₀ = (-1, 0)`, `T = {(0, 20)}`, `νCrit = 20 / √401`, and `νEst = 99 / 100`,
all standing hypotheses hold, yet playing Theorem 1 with the proof's inflated `δProof > 630100`
against `xE(t) = (0, (99 / 100) t)` loses target guarding dynamically
(`EvaderWinsTargetGuarding T 0 xE xP` and `¬ PursuerWinsTargetGuarding T 0 xE xP`), whereas every
`δ ∈ (0, (νCrit - νEst) / ((1 + νEst) * (1 + νCrit)) * ‖xE₀ - xP₀‖)` wins for `νTrue ≤ νEst`. -/
theorem corollary_eight_proof_delta_evader_wins :
    let xE₀ : EuclideanSpace ℝ (Fin 2) := vec2 0 0
    let xP₀ : EuclideanSpace ℝ (Fin 2) := vec2 (-1) 0
    let z : EuclideanSpace ℝ (Fin 2) := vec2 0 20
    let T : Set (EuclideanSpace ℝ (Fin 2)) := {z}
    let νCrit : ℝ := 20 / Real.sqrt 401
    let νEst : ℝ := 99 / 100
    let δProof : ℝ := (νCrit / (1 - νCrit) ^ 2 - νEst / (1 - νEst) ^ 2) * ‖xE₀ - xP₀‖
    let xE : ℝ → EuclideanSpace ℝ (Fin 2) := constHeadingEvader xE₀ νEst (vec2 0 1)
    let xP := pursuitStrategyOfDelta νEst 0 δProof xE₀ xP₀ xE
    xE₀ ≠ xP₀ ∧ IsCriticalSpeed T xE₀ xP₀ νCrit ∧ 0 < νEst ∧ νEst < νCrit ∧ νCrit < 1 ∧
    630100 < δProof ∧ IsSimpleMotionCurve xE₀ 0 νEst xE ∧
    EvaderWinsTargetGuarding T 0 xE xP ∧ ¬ PursuerWinsTargetGuarding T 0 xE xP ∧
    ∀ δ ∈ Ioo 0 ((νCrit - νEst) / ((1 + νEst) * (1 + νCrit)) * ‖xE₀ - xP₀‖),
      ∀ νTrue ∈ Icc 0 νEst, ∀ t₀ xE', IsSimpleMotionCurve xE₀ t₀ νTrue xE' →
        PursuerWinsTargetGuarding T t₀ xE' (pursuitStrategyOfDelta νEst t₀ δ xE₀ xP₀ xE') := by
  intro xE₀ xP₀ z T νCrit νEst δProof xE xP
  have hne : xE₀ ≠ xP₀ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [xE₀, xP₀] at h0
  have hnorm_init : ‖xE₀ - xP₀‖ = 1 := by
    rw [show xE₀ - xP₀ = vec2 1 0 by dsimp [xE₀, xP₀]; rw [vec2_sub]; congr 1 <;> norm_num,
      norm_vec2]
    norm_num
  have hnorm_zE : ‖z - xE₀‖ = 20 := by
    rw [show z - xE₀ = vec2 0 20 by dsimp [z, xE₀]; rw [vec2_sub]; congr 1 <;> norm_num,
      norm_vec2, show (0 : ℝ) ^ 2 + 20 ^ 2 = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm_zP : ‖z - xP₀‖ = Real.sqrt 401 := by
    rw [show z - xP₀ = vec2 1 20 by dsimp [z, xP₀]; rw [vec2_sub]; congr 1 <;> norm_num,
      norm_vec2]
    norm_num
  have hs401_gt : 20 < Real.sqrt 401 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs401_sq : Real.sqrt 401 ^ 2 = 401 := Real.sq_sqrt (by norm_num)
  have hνCrit_pos : 0 < νCrit := by dsimp [νCrit]; positivity
  have hνCrit_lt : νCrit < 1 := by dsimp [νCrit]; rw [div_lt_one (by positivity)]; exact hs401_gt
  have hνEst_pos : (0 : ℝ) < νEst := by norm_num [νEst]
  have hνEst_lt : νEst < νCrit := by
    dsimp [νEst, νCrit]
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    have h99 : 99 * Real.sqrt 401 < 2000 := by
      refine (sq_lt_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, hs401_sq]; norm_num
    linarith
  have hcrit : IsCriticalSpeed T xE₀ xP₀ νCrit := by
    refine ⟨⟨hνCrit_pos.le, hνCrit_lt⟩,
      ⟨⟨⟨hνCrit_pos.le, hνCrit_lt⟩, Set.not_disjoint_iff.mpr ⟨z, ?_, mem_singleton z⟩⟩,
        fun ν hν ↦ ?_⟩⟩
    · rw [mem_apDisk_iff_norm_le hνCrit_pos.le hνCrit_lt, hnorm_zE, hnorm_zP]
      dsimp [νCrit]; rw [div_mul_cancel₀ _ (by positivity)]
    · obtain ⟨w, hw_ap, hw_T⟩ := Set.not_disjoint_iff.mp hν.2
      rw [mem_singleton_iff] at hw_T; subst hw_T
      rw [mem_apDisk_iff_norm_le hν.1.1 hν.1.2, hnorm_zE, hnorm_zP] at hw_ap
      exact (div_le_iff₀ (by positivity)).mpr hw_ap
  have hδProof_gt : 630100 < δProof := by
    have h1_eq : 1 - νCrit = 1 / (Real.sqrt 401 * (Real.sqrt 401 + 20)) := by
      dsimp [νCrit]; field_simp [(by positivity : Real.sqrt 401 ≠ 0)]; nlinarith [hs401_sq]
    have hterm1 : νCrit / (1 - νCrit) ^ 2 = 20 * Real.sqrt 401 * (Real.sqrt 401 + 20) ^ 2 := by
      rw [h1_eq]; dsimp [νCrit]; field_simp [(by positivity : Real.sqrt 401 ≠ 0)]
    have hterm1_gt : 640000 < νCrit / (1 - νCrit) ^ 2 := by
      rw [hterm1]; nlinarith [hs401_gt]
    have hterm2 : νEst / (1 - νEst) ^ 2 = 9900 := by norm_num [νEst]
    dsimp [δProof]; rw [hnorm_init, mul_one, hterm2]; linarith
  have hδProof_pos : 0 < δProof := by linarith
  have he2_norm : ‖(vec2 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by rw [norm_vec2]; norm_num
  have he2_inner : ⟪(vec2 0 1 : EuclideanSpace ℝ (Fin 2)), vec2 0 1⟫ = 1 := by
    rw [inner_vec2]; norm_num
  have hxE_sm : IsSimpleMotionCurve xE₀ 0 νEst xE :=
    isSimpleMotionCurve_constHeadingEvader xE₀ hνEst_pos.le he2_norm.le
  have hspec := pursuitStrategyOfDelta_spec hνEst_pos.le (hνEst_lt.trans hνCrit_lt)
    hδProof_pos xE₀ xP₀ hxE_sm
  set tCapture := firstCaptureTime 0 xE xP
  have hsol : IsClosedLoopPursuitSol νEst 0 δProof xE₀ xP₀ xE xP tCapture := hspec.1
  have htCapture_gt : 2000 / 99 < tCapture := by
    by_contra hle; push Not at hle
    let e2 : EuclideanSpace ℝ (Fin 2) := vec2 0 1
    let Φ : ℝ → ℝ := fun u ↦ -(‖xE u - xP u‖ + νEst * ⟪xE u - xP u, e2⟫)
    have hΦ_cont : ContinuousOn Φ (Icc 0 tCapture) := by
      have hxE_c : ContinuousOn xE (Icc 0 tCapture) := hxE_sm.continuousOn.mono Icc_subset_Ici_self
      have hxP_c : ContinuousOn xP (Icc 0 tCapture) := hsol.continuousOn.mono Icc_subset_Ici_self
      exact (((hxE_c.sub hxP_c).norm).add (continuousOn_const.mul
        ((hxE_c.sub hxP_c).inner continuousOn_const))).neg
    have hΦ_deriv : ∀ t ∈ Ico 0 tCapture,
        HasDerivWithinAt Φ (-(⟪unitVec (xE t - xP t), νEst • e2 -
          pursuitFeedbackLaw νEst xE₀ xP₀ δProof (xE t) (xP t)⟫ +
          νEst * ⟪νEst • e2 - pursuitFeedbackLaw νEst xE₀ xP₀ δProof (xE t) (xP t), e2⟫))
          (Ici t) t := fun t ht ↦ by
      have hxE_d := hasDerivWithinAt_constHeadingEvader xE₀ νEst e2 (Ici t) t
      have hxP_d := hsol.hasDerivWithinAt_Ici ht
      have hnorm_d := hasDerivWithinAt_norm_separation hxE_d hxP_d
        (hsol.ne_of_mem_Ico ht).symm
      have hinner_d : HasDerivWithinAt (fun u ↦ ⟪xE u - xP u, e2⟫)
          ⟪νEst • e2 - pursuitFeedbackLaw νEst xE₀ xP₀ δProof (xE t) (xP t), e2⟫ (Ici t) t := by
        have hd := (innerSL ℝ e2).hasFDerivAt.comp_hasDerivWithinAt t (hxE_d.sub hxP_d)
        rw [real_inner_comm]
        exact hd.congr (fun u _ ↦ by
          change ⟪xE u - xP u, e2⟫ = (innerSL ℝ e2) (xE u - xP u)
          rw [innerSL_apply_apply, real_inner_comm]) (by
          change ⟪xE t - xP t, e2⟫ = (innerSL ℝ e2) (xE t - xP t)
          rw [innerSL_apply_apply, real_inner_comm])
      exact (hnorm_d.add (hinner_d.const_mul νEst)).neg
    have hΦ_bound : ∀ t ∈ Ico 0 tCapture,
        -(⟪unitVec (xE t - xP t), νEst • e2 -
          pursuitFeedbackLaw νEst xE₀ xP₀ δProof (xE t) (xP t)⟫ +
          νEst * ⟪νEst • e2 - pursuitFeedbackLaw νEst xE₀ xP₀ δProof (xE t) (xP t), e2⟫) ≤
          9 / 200 := fun t ht ↦ by
      have ht_ub : t ≤ 2000 / 99 := ht.2.le.trans hle
      have hxE_norm : ‖xE t - xE₀‖ ≤ 20 := by
        rw [show xE t - xE₀ = (νEst * t) • e2 by dsimp [xE]; rw [constHeadingEvader_def]; module,
          norm_smul_of_nonneg (mul_nonneg hνEst_pos.le ht.1), he2_norm, mul_one]
        dsimp [νEst]; linarith
      have hxP_norm : ‖xP t - xP₀‖ ≤ 21 := by
        have h1 := hsol.simpleMotion.norm_sub_le le_rfl ht.1
        rw [hsol.apply_init, sub_zero, one_mul, abs_of_nonneg ht.1] at h1
        linarith
      have hr_norm : ‖xE t - xP t‖ ≤ 42 := by
        rw [show xE t - xP t = (xE t - xE₀) + (xE₀ - xP₀) - (xP t - xP₀) by abel]
        have h1 := norm_sub_le ((xE t - xE₀) + (xE₀ - xP₀)) (xP t - xP₀)
        have h2 := norm_add_le (xE t - xE₀) (xE₀ - xP₀)
        linarith [hnorm_init]
      have hα : apAlpha νEst = 10000 / 199 := by rw [apAlpha_def]; norm_num [νEst]
      have hβ : apBeta νEst = 9801 / 199 := by rw [apBeta_def, hα]; norm_num [νEst]
      have hγ : apGamma νEst = 9900 / 199 := by rw [apGamma_def, hα]; norm_num [νEst]
      have hRA_ub : apRadius νEst (xE t) (xP t) ≤ 2100 := by
        rw [apRadius_def, hγ]; linarith
      have hy_ub : ‖centerShift νEst (captureCenter νEst xE₀ xP₀) (xE t) (xP t)‖ ≤ 2100 := by
        rw [centerShift_def, captureCenter_def, apCenter_def, apCenter_def,
          show apAlpha νEst • xE t - apBeta νEst • xP t - (apAlpha νEst • xE₀ - apBeta νEst • xP₀)
            = apAlpha νEst • (xE t - xE₀) - apBeta νEst • (xP t - xP₀) by module]
        calc ‖apAlpha νEst • (xE t - xE₀) - apBeta νEst • (xP t - xP₀)‖
            ≤ ‖apAlpha νEst • (xE t - xE₀)‖ + ‖apBeta νEst • (xP t - xP₀)‖ := norm_sub_le _ _
          _ = apAlpha νEst * ‖xE t - xE₀‖ + apBeta νEst * ‖xP t - xP₀‖ := by
              rw [norm_smul_of_nonneg (by rw [hα]; norm_num),
                norm_smul_of_nonneg (by rw [hβ]; norm_num)]
          _ ≤ (10000 / 199) * 20 + (9801 / 199) * 21 := by rw [hα, hβ]; gcongr
          _ ≤ 2100 := by norm_num
      have hRC_diff : 628000 <
          captureRadius νEst xE₀ xP₀ δProof - apRadius νEst (xE t) (xP t) := by
        rw [captureRadius_def]
        linarith [hδProof_gt, hRA_ub,
          apRadius_nonneg hνEst_pos.le (hνEst_lt.trans hνCrit_lt) xE₀ xP₀]
      set xC := captureCenter νEst xE₀ xP₀
      set RC := captureRadius νEst xE₀ xP₀ δProof
      set RA := apRadius νEst (xE t) (xP t)
      set y := centerShift νEst xC (xE t) (xP t)
      set rHat := unitVec (xE t - xP t)
      set vP := pursuitFeedbackLaw νEst xE₀ xP₀ δProof (xE t) (xP t)
      have hne_r : xE t - xP t ≠ 0 := sub_ne_zero.mpr (hsol.ne_of_mem_Ico ht).symm
      have hrHat_norm : ‖rHat‖ = 1 := norm_unitVec hne_r
      have hrHat_ne : rHat ≠ 0 := norm_pos_iff.mp (by rw [hrHat_norm]; exact zero_lt_one)
      have hpos_d : 0 < RC - RA := by dsimp [RC, RA]; linarith [hRC_diff]
      set w := (νEst / (RC - RA)) • y
      have hw_ub : ‖w‖ ≤ 1 / 250 := by
        rw [norm_smul_of_nonneg (div_nonneg hνEst_pos.le hpos_d.le),
          div_mul_eq_mul_div, div_le_iff₀ hpos_d]
        have hy_n : ‖y‖ ≤ 2100 := hy_ub
        have hRC_gt : (628000 : ℝ) < RC - RA := hRC_diff
        dsimp [νEst]
        linarith
      have hvP_eq : vP = unitVec (rHat + w) := by
        have hz_eq : zPursuer νEst xC RC (xE t) (xP t) = (RC - RA) • (rHat + w) := by
          rw [zPursuer_eq, smul_add, smul_smul, mul_div_cancel₀ νEst hpos_d.ne']
        dsimp only [vP]
        rw [pursuitFeedbackLaw_def, hz_eq, unitVec_def, norm_smul_of_nonneg hpos_d.le, mul_inv,
          smul_smul, show (RC - RA)⁻¹ * ‖rHat + w‖⁻¹ * (RC - RA) = ‖rHat + w‖⁻¹ by
            field_simp [hpos_d.ne'], ← unitVec_def]
      have hvP_diff : ‖rHat - vP‖ ≤ 1 / 125 := by
        have hunit_r : unitVec rHat = rHat := by
          rw [unitVec_def, hrHat_norm, inv_one, one_smul]
        calc ‖rHat - vP‖ = ‖unitVec rHat - unitVec (rHat + w)‖ := by rw [hunit_r, hvP_eq]
          _ ≤ 2 * ‖rHat‖⁻¹ * ‖rHat - (rHat + w)‖ := norm_unitVec_sub_unitVec_le hrHat_ne _
          _ = 2 * ‖w‖ := by rw [hrHat_norm, inv_one, mul_one, sub_add_cancel_left, norm_neg]
          _ ≤ 2 * (1 / 250) := by linarith
          _ = 1 / 125 := by norm_num
      have hd_eq : ⟪rHat, νEst • e2 - vP⟫ + νEst * ⟪νEst • e2 - vP, e2⟫ =
          -(1 - νEst ^ 2) - ⟪rHat + νEst • e2, vP - rHat⟫ := by
        rw [inner_sub_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
          he2_inner, inner_add_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
          real_inner_smul_left, inner_unitVec_self hne_r, real_inner_comm vP e2,
          real_inner_comm e2 rHat]
        ring
      have hcs : |⟪rHat + νEst • e2, vP - rHat⟫| ≤ (1 + νEst) * (1 / 125) := by
        calc |⟪rHat + νEst • e2, vP - rHat⟫|
            ≤ ‖rHat + νEst • e2‖ * ‖vP - rHat‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖rHat‖ + ‖νEst • e2‖) * (1 / 125) := by
              rw [norm_sub_rev]
              gcongr
              exact norm_add_le _ _
          _ = (1 + νEst) * (1 / 125) := by
              rw [hrHat_norm, norm_smul_of_nonneg hνEst_pos.le, he2_norm, mul_one]
      have hlower : -(9 / 200 : ℝ) ≤
          -(1 - νEst ^ 2) - ⟪rHat + νEst • e2, vP - rHat⟫ := by
        have h1 := (abs_le.mp hcs).2
        dsimp [νEst] at h1 ⊢; linarith
      rw [hd_eq]; linarith
    have hB : ∀ t, HasDerivAt (fun s : ℝ ↦ -1 + (9 / 200 : ℝ) * s) (9 / 200) t := fun t ↦ by
      simpa using ((hasDerivAt_id t).const_mul (9 / 200 : ℝ)).const_add (-1 : ℝ)
    have hΦ_init : Φ 0 ≤ -1 + (9 / 200 : ℝ) * 0 := by
      have hr0_eq : xE 0 - xP 0 = vec2 1 0 := by
        rw [hxE_sm.apply_init, hsol.apply_init]
        dsimp [xE₀, xP₀]; rw [vec2_sub]; congr 1 <;> norm_num
      have hinner0 : ⟪vec2 1 0, e2⟫ = 0 := by dsimp [e2]; rw [inner_vec2]; norm_num
      dsimp [Φ]; rw [hr0_eq, show ‖vec2 1 0‖ = 1 by rw [norm_vec2]; norm_num, hinner0]; norm_num
    have hmv := image_le_of_deriv_right_le_deriv_boundary hΦ_cont hΦ_deriv hΦ_init
      (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hB t).hasDerivWithinAt) hΦ_bound ⟨hsol.le_capture, le_rfl⟩
    have hΦ_cap : Φ tCapture = 0 := by
      dsimp [Φ]; rw [hsol.capture, sub_self, norm_zero, inner_zero_left]; ring
    rw [hΦ_cap] at hmv
    linarith
  have hxE_hit : xE (2000 / 99) ∈ T := by
    rw [mem_singleton_iff]
    dsimp [xE, xE₀, z]
    rw [constHeadingEvader_def, vec2_smul, vec2_add]
    congr 1 <;> norm_num [νEst]
  have hno_early : ∀ s ∈ Ico 0 (2000 / 99), xP s ≠ xE s := fun s hs ↦
    hsol.ne_of_mem_Ico ⟨hs.1, hs.2.trans htCapture_gt⟩
  have hev : EvaderWinsTargetGuarding T 0 xE xP := ⟨2000 / 99, by norm_num, hxE_hit, hno_early⟩
  refine ⟨hne, hcrit, hνEst_pos, hνEst_lt, hνCrit_lt, hδProof_gt, hxE_sm, hev,
    fun hpur ↦ not_evaderWins_and_pursuerWins T 0 xE xP ⟨hev, hpur⟩,
    fun δ hδ νTrue hνTrue t₀ xE' hxE' ↦ ?_⟩
  have hdisj : Disjoint (captureDisk νEst xE₀ xP₀ δ) T :=
    (disjoint_interior_apDisk_of_isCriticalSpeed hcrit hne).mono_left
      (criticalSpeed_clearance_formula hνEst_pos.le hνEst_lt hνCrit_lt hne hδ.2)
  exact (pursuerWins_of_disjoint_captureDisk hνEst_pos.le (hνEst_lt.trans hνCrit_lt) hδ.1 hdisj
    (hxE'.mono_speed hνTrue.2)).2

end CriticalSpeed

/-! ### 5. Appendix A Target-Intersection Escape Connection -/

/-- Splicing two `IsSimpleMotionCurve` trajectories at `t₁ ≥ t₀` yields a single
`IsSimpleMotionCurve` trajectory on `[t₀, ∞)`. -/
theorem isSimpleMotionCurve_piecewise {E : Type*} [NormedAddCommGroup E] {x₀ : E} {t₀ t₁ ν : ℝ}
    (ht : t₀ ≤ t₁) {f g : ℝ → E} (hf : IsSimpleMotionCurve x₀ t₀ ν f)
    (hg : IsSimpleMotionCurve (f t₁) t₁ ν g) :
    IsSimpleMotionCurve x₀ t₀ ν (fun s ↦ if s ≤ t₁ then f s else g s) := by
  refine ⟨by dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, hf.apply_init],
    fun s hs u hu ↦ ?_⟩
  wlog hsu : s ≤ u generalizing s u
  · simpa only [norm_sub_rev, abs_sub_comm] using this u hu s hs (le_of_not_ge hsu)
  dsimp only; rcases le_total u t₁ with hut | htu
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hsu.trans hut) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hut h]; exact hf.norm_sub_le hs hu
  · rcases le_or_gt s t₁ with hst | hts
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hst h]
      rcases htu.eq_or_lt with rfl | htu_lt
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; exact hf.norm_sub_le hs hu
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htu_lt.not_ge]
        have h1 : ‖g u - f s‖ ≤ ‖g u - g t₁‖ + ‖f t₁ - f s‖ := by
          rw [show g u - f s = (g u - g t₁) + (f t₁ - f s) by rw [hg.apply_init]; abel_nf]
          exact norm_add_le _ _
        have h2 := add_le_add (hg.norm_sub_le le_rfl htu) (hf.norm_sub_le hs ht)
        rw [abs_of_nonneg (sub_nonneg.mpr htu), abs_of_nonneg (sub_nonneg.mpr hst)] at h2
        rw [abs_of_nonneg (sub_nonneg.mpr hsu)]; linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hts.not_ge,
        ite_eq_right_iff.mpr fun h ↦ absurd h (hts.trans_le hsu).not_ge]
      exact hg.norm_sub_le hts.le (hts.le.trans hsu)

/-- **Appendix A Target-Intersection Escape Connection (General `ν`)**:
In the symmetric two-target setup of `TwoTargetExample.lean`, for any `r₀ > 0`, `g > 0`, and
*every* `ν ∈ (goldenSeparationThreshold, 1)`, along the straight-up evader `xE(t)` against the
`I₂`-pursuer `xP(t)`, there exists `t > 0` before capture and target hit where
`pTop ∈ interior (apDisk ν (xE t) (xP t))`, yielding a winning `straightLineWait` continuation
against every admissible pursuer agreeing with `xP` on `[0, t]`. -/
theorem twoGoal_straightUp_apDisk_intersects_targets_of_gt {ν r₀ g : ℝ}
    (hν_gt : goldenSeparationThreshold < ν) (hν₁ : ν < 1) (hr₀ : 0 < r₀) (hg : 0 < g) :
    let xP₀ := twoGoalPursuer
    let xE₀ := twoGoalEvader r₀
    let uE := unitVec (xE₀ - xP₀)
    let vP := unitVec (twoGoalRightCrit ν r₀ - xP₀)
    let xE := constHeadingEvader xE₀ ν uE
    let xP := constHeadingEvader xP₀ 1 vP
    let pTop := vec2 (-(apGamma ν * r₀ + g)) (apAlpha ν * r₀ + apGamma ν * r₀)
    ∃ t > 0,
      pTop ∈ twoGoalLeftTarget ν r₀ g ∧ pTop ∈ twoGoalLeftLine ν r₀ g ∧
      (∀ s ∈ Icc 0 t, xP s ≠ xE s) ∧
      (∀ s ∈ Icc 0 t, xE s ∉ twoGoalLeftLine ν r₀ g ∧ xE s ∉ twoGoalLeftTarget ν r₀ g) ∧
      pTop ∈ interior (apDisk ν (xE t) (xP t)) ∧
      ¬ Disjoint (interior (apDisk ν (xE t) (xP t))) (twoGoalLeftTarget ν r₀ g) ∧
      ¬ Disjoint (interior (apDisk ν (xE t) (xP t))) (twoGoalLeftLine ν r₀ g) ∧
      let xEWin := fun s ↦ if s ≤ t then xE s else straightLineWait (xE t) pTop t ν s
      IsSimpleMotionCurve xE₀ 0 ν xEWin ∧
      ∀ xP' : ℝ → EuclideanSpace ℝ (Fin 2),
        IsSimpleMotionCurve xP₀ 0 1 xP' → EqOn xP' xP (Icc 0 t) →
          EvaderWinsTargetGuarding (twoGoalLeftTarget ν r₀ g) 0 xEWin xP' ∧
          EvaderWinsTargetGuarding (twoGoalLeftLine ν r₀ g) 0 xEWin xP' ∧
          ¬ PursuerWinsTargetGuarding (twoGoalLeftTarget ν r₀ g) 0 xEWin xP' := by
  intro xP₀ xE₀ uE vP xE xP pTop
  have hν₀ : 0 < ν := goldenSeparationThreshold_pos.trans hν_gt
  have hν : (0 : ℝ) < ν ∧ ν < 1 := ⟨hν₀, hν₁⟩
  obtain ⟨hxE_sm, _, _, _, hsep_gt⟩ := evader_escapes_symm_twoGoal hν_gt hν₁ hr₀
  let sRad : ℝ := Real.sqrt (ν ^ 2 + 1)
  have hsRad_gt1 : 1 < sRad := Real.lt_sqrt_of_sq_lt (by linarith [sq_pos_of_pos hν₀])
  have hsRad_sq : sRad ^ 2 = ν ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hvP_eq : vP = sRad⁻¹ • vec2 ν 1 := by
    dsimp only [vP, xP₀]
    rw [twoGoalRightCrit_def, twoGoalPursuer_def, vec2_zero_zero, sub_zero,
      ← one_mul (apGamma ν * r₀)]
    simpa [one_mul, sRad] using twoGoal_unitVec_crit hν₀.le hν₁ hr₀ (s := 1) (one_pow 2)
  have hxE_coord : ∀ u, xE u = vec2 0 (r₀ + ν * u) := fun u ↦ by
    dsimp only [xE, uE, xE₀, xP₀]
    rw [constHeadingEvader_def, twoGoalEvader_def, twoGoalPursuer_def, vec2_zero_zero, sub_zero,
      unitVec_vec2_zero_pos hr₀, vec2_smul, vec2_add]; ring_nf
  have hxP_coord : ∀ u, xP u = vec2 (ν * u / sRad) (u / sRad) := fun u ↦ by
    dsimp only [xP, xP₀]
    rw [constHeadingEvader_def, twoGoalPursuer_def, vec2_zero_zero, zero_add, one_mul, hvP_eq,
      vec2_smul, vec2_smul]
    congr 1 <;> ring
  let a : ℝ := -(apGamma ν * r₀ + g)
  let b : ℝ := apAlpha ν * r₀ + apGamma ν * r₀
  have hpTop_coord : pTop = vec2 a b := rfl
  let C₁ : ℝ := 2 * ν ^ 2 *
    (ν * g / sRad + r₀ * ((apAlpha ν + apGamma ν) - (1 + apGamma ν) / sRad))
  have h1_nu_sq : 0 < 1 - ν ^ 2 := by nlinarith
  have hα_gt1 : 1 < apAlpha ν := by
    rw [apAlpha_def]; exact (one_lt_inv₀ h1_nu_sq).mpr (by nlinarith [sq_pos_of_pos hν₀])
  have hγ_nn : 0 ≤ apGamma ν := apGamma_nonneg hν₀.le hν₁
  have hC₁_pos : 0 < C₁ := by
    have hfrac_lt : (1 + apGamma ν) / sRad < 1 + apGamma ν :=
      div_lt_self (by linarith) hsRad_gt1
    have hcoef : 0 < (apAlpha ν + apGamma ν) - (1 + apGamma ν) / sRad := by linarith
    dsimp only [C₁]; positivity
  let C₀ : ℝ := a ^ 2 + (b - r₀) ^ 2 - ν ^ 2 * (a ^ 2 + b ^ 2)
  let t : ℝ := (max C₀ 0 + 1) / C₁
  have ht_pos : 0 < t := div_pos (by positivity) hC₁_pos
  have hpTop_targ : pTop ∈ twoGoalLeftTarget ν r₀ g :=
    ⟨rfl, by rw [vec2_one, mem_Icc]; constructor <;>
      linarith [mul_nonneg (apAlpha_pos hν₀.le hν₁).le hr₀.le, mul_nonneg hγ_nn hr₀.le]⟩
  have hno_cap : ∀ u ∈ Icc 0 t, xP u ≠ xE u := fun u hu hcap ↦ by
    rcases hu.1.eq_or_lt with rfl | hu_pos
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcap
      rw [hxP_coord 0, hxE_coord 0, vec2_one, vec2_one] at h1; ring_nf at h1; linarith
    · have hgt : r₀ < ‖xE u - xP u‖ := hsep_gt u hu_pos
      rw [hcap, sub_self, norm_zero] at hgt; linarith
  have hno_targ : ∀ u ∈ Icc 0 t,
      xE u ∉ twoGoalLeftLine ν r₀ g ∧ xE u ∉ twoGoalLeftTarget ν r₀ g := fun u _ ↦
    have hnot : xE u ∉ twoGoalLeftLine ν r₀ g := fun hmem ↦ by
      have heq : (0 : ℝ) = -(apGamma ν * r₀ + g) :=
        (by rw [hxE_coord u, vec2_zero] : xE u 0 = 0).symm.trans hmem
      nlinarith [apGamma_nonneg hν₀.le hν₁]
    ⟨hnot, fun hmem ↦ hnot hmem.1⟩
  have hpTop_int : pTop ∈ interior (apDisk ν (xE t) (xP t)) := by
    rw [mem_interior_apDisk_iff_norm_lt hν₀.le hν₁]
    refine (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hν₀.le (norm_nonneg _))).mp ?_
    rw [mul_pow]
    have hsqE : ‖pTop - xE t‖ ^ 2 =
        a ^ 2 + (b - r₀) ^ 2 - 2 * ν * (b - r₀) * t + ν ^ 2 * t ^ 2 := by
      rw [hpTop_coord, hxE_coord t, vec2_sub, norm_sq_vec2]; ring
    have hsqP : ‖pTop - xP t‖ ^ 2 =
        a ^ 2 + b ^ 2 - 2 * (a * ν + b) / sRad * t + t ^ 2 := by
      rw [hpTop_coord, hxP_coord t, vec2_sub, norm_sq_vec2]
      have hpart : (ν * t / sRad) ^ 2 + (t / sRad) ^ 2 = t ^ 2 := by
        calc (ν * t / sRad) ^ 2 + (t / sRad) ^ 2
            = (ν ^ 2 + 1) * t ^ 2 / sRad ^ 2 := by ring
          _ = sRad ^ 2 * t ^ 2 / sRad ^ 2 := by rw [hsRad_sq]
          _ = t ^ 2 := by field_simp [hsRad_gt1.ne']
      linear_combination hpart
    have hb_sub : b - r₀ = ν * (apAlpha ν + apGamma ν) * r₀ := by
      dsimp only [b]; rw [apGamma_def, apAlpha_def]
      field_simp [h1_nu_sq.ne']; ring
    have hab : a * ν + b = (1 + apGamma ν) * r₀ - ν * g := by
      dsimp only [a, b]; rw [apGamma_def, apAlpha_def]
      field_simp [h1_nu_sq.ne']; ring
    have hC₁_eq : 2 * ν * (b - r₀) - 2 * ν ^ 2 * (a * ν + b) / sRad = C₁ := by
      rw [hb_sub, hab]; dsimp only [C₁]; ring
    have hdiff : ν ^ 2 * ‖pTop - xP t‖ ^ 2 - ‖pTop - xE t‖ ^ 2 = C₁ * t - C₀ := by
      rw [hsqE, hsqP, ← hC₁_eq]; dsimp only [C₀]; ring
    have hval : C₁ * t - C₀ = max C₀ 0 + 1 - C₀ := by
      dsimp only [t]; field_simp [hC₁_pos.ne']
    exact sub_pos.mp (by rw [hdiff, hval]; linarith [le_max_left C₀ 0])
  refine ⟨t, ht_pos, hpTop_targ, rfl, hno_cap, hno_targ, hpTop_int,
    Set.not_disjoint_iff.mpr ⟨pTop, hpTop_int, hpTop_targ⟩,
    Set.not_disjoint_iff.mpr ⟨pTop, hpTop_int, rfl⟩, ?_⟩
  intro xEWin
  refine ⟨isSimpleMotionCurve_piecewise ht_pos.le hxE_sm
    (isSimpleMotionCurve_straightLineWait (xE t) pTop t hν₀.le), fun xP' hxP' heq_on ↦ ?_⟩
  have hxP'_cont : IsSimpleMotionCurve (xP t) t 1 xP' := ⟨heq_on ⟨ht_pos.le, le_rfl⟩,
    fun u hu w hw ↦ hxP'.norm_sub_le (ht_pos.le.trans hu) (ht_pos.le.trans hw)⟩
  let tHit : ℝ := t + ‖pTop - xE t‖ / ν
  have htHit_gt : t < tHit := by
    have hpTop_ne : pTop ≠ xE t := fun heq ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      rw [hpTop_coord, hxE_coord t, vec2_zero, vec2_zero] at h0
      dsimp only [a] at h0; linarith [mul_nonneg hγ_nn hr₀.le]
    dsimp only [tHit]; linarith [div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpTop_ne)) hν₀]
  have hxEWin_hit : xEWin tHit = pTop := by
    dsimp only [xEWin]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h htHit_gt.not_ge]
    exact straightLineWait_at_arrival _ _ hν₀
  have hno_cap_win : ∀ u ∈ Ico 0 tHit, xP' u ≠ xEWin u := fun u hu hcap ↦ by
    rcases le_total u t with hut | htu
    · rw [show xEWin u = xE u from by
        dsimp only [xEWin]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hut h],
        heq_on ⟨hu.1, hut⟩] at hcap; exact hno_cap u ⟨hu.1, hut⟩ hcap
    · have h1 : xEWin u = straightLineWait (xE t) pTop t ν u := by
        dsimp only [xEWin]
        rcases htu.eq_or_lt with rfl | htu_lt
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, straightLineWait_init _ _ _ hν₀.le]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htu_lt.not_ge]
      rw [h1] at hcap
      have hge := (evader_dominance_apDisk hν₀.le hν₁ (interior_subset hpTop_int)
        hxP'_cont htu hcap).1 hν₀
      dsimp only [tHit] at hu; linarith [hu.2]
  let hev : EvaderWinsTargetGuarding (twoGoalLeftTarget ν r₀ g) 0 xEWin xP' :=
    ⟨tHit, ht_pos.le.trans htHit_gt.le, hxEWin_hit ▸ hpTop_targ, hno_cap_win⟩
  exact ⟨hev, ⟨tHit, ht_pos.le.trans htHit_gt.le, hxEWin_hit ▸ rfl, hno_cap_win⟩,
    fun hpur ↦ not_evaderWins_and_pursuerWins _ 0 xEWin xP' ⟨hev, hpur⟩⟩

/-- **Appendix A Target-Intersection Escape Connection (`ν = 4 / 5`)**:
specialization of `twoGoal_straightUp_apDisk_intersects_targets_of_gt` at `ν = 4 / 5`. -/
theorem twoGoal_straightUp_apDisk_intersects_targets {r₀ g : ℝ} (hr₀ : 0 < r₀) (hg : 0 < g) :
    let ν : ℝ := 4 / 5
    let xP₀ := twoGoalPursuer
    let xE₀ := twoGoalEvader r₀
    let uE := unitVec (xE₀ - xP₀)
    let vP := unitVec (twoGoalRightCrit ν r₀ - xP₀)
    let xE := constHeadingEvader xE₀ ν uE
    let xP := constHeadingEvader xP₀ 1 vP
    let pTop := vec2 (-(apGamma ν * r₀ + g)) (apAlpha ν * r₀ + apGamma ν * r₀)
    ∃ t > 0,
      pTop ∈ twoGoalLeftTarget ν r₀ g ∧ pTop ∈ twoGoalLeftLine ν r₀ g ∧
      (∀ s ∈ Icc 0 t, xP s ≠ xE s) ∧
      (∀ s ∈ Icc 0 t, xE s ∉ twoGoalLeftLine ν r₀ g ∧ xE s ∉ twoGoalLeftTarget ν r₀ g) ∧
      pTop ∈ interior (apDisk ν (xE t) (xP t)) ∧
      ¬ Disjoint (interior (apDisk ν (xE t) (xP t))) (twoGoalLeftTarget ν r₀ g) ∧
      ¬ Disjoint (interior (apDisk ν (xE t) (xP t))) (twoGoalLeftLine ν r₀ g) ∧
      let xEWin := fun s ↦ if s ≤ t then xE s else straightLineWait (xE t) pTop t ν s
      IsSimpleMotionCurve xE₀ 0 ν xEWin ∧
      ∀ xP' : ℝ → EuclideanSpace ℝ (Fin 2),
        IsSimpleMotionCurve xP₀ 0 1 xP' → EqOn xP' xP (Icc 0 t) →
          EvaderWinsTargetGuarding (twoGoalLeftTarget ν r₀ g) 0 xEWin xP' ∧
          EvaderWinsTargetGuarding (twoGoalLeftLine ν r₀ g) 0 xEWin xP' ∧
          ¬ PursuerWinsTargetGuarding (twoGoalLeftTarget ν r₀ g) 0 xEWin xP' :=
  twoGoal_straightUp_apDisk_intersects_targets_of_gt
    (goldenSeparationThreshold_bounds.2.trans (by norm_num)) (by norm_num) hr₀ hg

end Papers.arxiv_2111_09205

end
