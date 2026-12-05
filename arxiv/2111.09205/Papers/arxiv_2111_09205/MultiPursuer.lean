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

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Papers.arxiv_2111_09205.FinalLocationGame

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Multi-Pursuer Game, Decentralized Pursuit, Final Location, and Target Guarding

Formalizes Corollary 6 (Multi-pursuer Game) from Section 3 of `arXiv:2111.09205`
(`Sections/Implications.tex`) on any real Hilbert space `E` under standard Lean axioms:
speed-rescaled decentralized pursuit (`decentralizedMultiPursuitStrategy`), the Apollonius disk
intersection `ℐ` (`multiPursuerApIntersection`), multi-pursuer dominance
(`multiPursuer_evader_dominance`), capture close to `ℐ`, Game of Final Location, Target Guarding
(`corollary_multi_pursuer_capture`, `corollary_multi_pursuer_game_of_final_location`,
`corollary_multi_pursuer_target_guarding`), and `erratum_multi_pursuer_value_min_not_max`.

## Main declarations

* `Papers.arxiv_2111_09205.decentralizedMultiPursuitStrategy`,
  `Papers.arxiv_2111_09205.decentralizedMultiPursuitStrategy_causal`,
  `Papers.arxiv_2111_09205.decentralizedMultiPursuitStrategy_spec`
* `Papers.arxiv_2111_09205.multiPursuerApIntersection`,
  `Papers.arxiv_2111_09205.exists_iInter_captureDisk_subset_open`,
  `Papers.arxiv_2111_09205.multiPursuer_evader_dominance`
* `Papers.arxiv_2111_09205.firstTeamCaptureTime`,
  `Papers.arxiv_2111_09205.decentralized_team_capture_mem_open_hetero`,
  `Papers.arxiv_2111_09205.corollary_multi_pursuer_capture`,
  `Papers.arxiv_2111_09205.corollary_multi_pursuer_capture_decentralized`
* `Papers.arxiv_2111_09205.corollary_multi_pursuer_game_of_final_location`
* `Papers.arxiv_2111_09205.EvaderWinsMultiTargetGuarding`,
  `Papers.arxiv_2111_09205.PursuerWinsMultiTargetGuarding`,
  `Papers.arxiv_2111_09205.corollary_multi_pursuer_target_guarding`,
  `Papers.arxiv_2111_09205.corollary_multi_pursuer_target_guarding_decentralized`
* `Papers.arxiv_2111_09205.erratum_multi_pursuer_value_min_not_max`

## Source correspondence

* `Sections/Implications.tex`: Corollary 6 (Multi-pursuer Game).

## Formalization Notes

* `Sections/Implications.tex` (line 82, Corollary 6,
  `arXiv:2111.09205`): states that the Value of the multi-pursuer Game of Final Location is the
  *maximum* of `ϕ` over `ℐ`. Since the evader minimizes `ϕ` and dominates all of `ℐ`, the true
  Value is the *minimum* `min_{x ∈ ℐ} ϕ(x)` (`corollary_multi_pursuer_game_of_final_location`),
  with a planar counterexample in `erratum_multi_pursuer_value_min_not_max`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2111_09205

/-! ### 1. Speed-Rescaled Decentralized Pursuit Policy -/

section SpeedRescaling
variable {E : Type*} [NormedAddCommGroup E]

/-- Time-rescaling a `vX`-simple-motion curve by `1 / vP` (`0 < vP`) yields `(vX / vP)`-motion. -/
theorem simpleMotion_speed_rescale {x₀ : E} {t₀ vX vP : ℝ} (hvP : 0 < vP) {x : ℝ → E}
    (hx : IsSimpleMotionCurve x₀ t₀ vX x) :
    IsSimpleMotionCurve x₀ t₀ (vX / vP) (fun τ ↦ x (t₀ + (τ - t₀) / vP)) :=
  ⟨by dsimp only; rw [sub_self, zero_div, add_zero]; exact hx.apply_init, fun τ₁ h₁ τ₂ h₂ ↦ by
    have h := hx.norm_sub_le (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h₁) hvP.le))
      (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h₂) hvP.le))
    rw [show (t₀ + (τ₂ - t₀) / vP) - (t₀ + (τ₁ - t₀) / vP) = (τ₂ - τ₁) / vP by ring,
      abs_div, abs_of_pos hvP] at h; exact h.trans_eq (by ring)⟩

/-- Inverse time-rescaling: `t ↦ y (t₀ + vP * (t - t₀))` is `vP`-simple-motion when `y` is `1`. -/
theorem simpleMotion_speed_rescale_inv {x₀ : E} {t₀ vP : ℝ} (hvP : 0 < vP) {y : ℝ → E}
    (hy : IsSimpleMotionCurve x₀ t₀ 1 y) :
    IsSimpleMotionCurve x₀ t₀ vP (fun t ↦ y (t₀ + vP * (t - t₀))) :=
  ⟨by dsimp only; rw [sub_self, mul_zero, add_zero]; exact hy.apply_init, fun s hs t ht ↦ by
    have h := hy.norm_sub_le (le_add_of_nonneg_right (mul_nonneg hvP.le (sub_nonneg.mpr hs)))
      (le_add_of_nonneg_right (mul_nonneg hvP.le (sub_nonneg.mpr ht)))
    rw [one_mul, show (t₀ + vP * (t - t₀)) - (t₀ + vP * (s - t₀)) = vP * (t - s) by ring,
      abs_mul, abs_of_pos hvP] at h; exact h⟩

/-- Time-rescaling invariance of `straightLineWait` under `vP > 0`. -/
theorem straightLineWait_speed_rescale [NormedSpace ℝ E] (x₀ x₁ : E) (t₀ vEMax : ℝ)
    {vP : ℝ} (hvP : 0 < vP) (τ : ℝ) : straightLineWait x₀ x₁ t₀ vEMax (t₀ + (τ - t₀) / vP) =
      straightLineWait x₀ x₁ t₀ (vEMax / vP) τ := by
  rw [straightLineWait_def, straightLineWait_def, add_sub_cancel_left]
  by_cases hnorm : ‖x₁ - x₀‖ = 0; · simp only [hnorm, zero_div, div_zero]
  by_cases hvE : vEMax = 0; · simp only [hvE, div_zero, zero_div]
  rw [show ((τ - t₀) / vP) / (‖x₁ - x₀‖ / vEMax) = (τ - t₀) / (‖x₁ - x₀‖ / (vEMax / vP)) by
    field_simp [hvP.ne', hnorm, hvE]]
end SpeedRescaling

section DecentralizedStrategy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Speed-rescaled decentralized closed-loop pursuit strategy for speed `vP > 0`. -/
def decentralizedMultiPursuitStrategy [CompleteSpace E] (vEMax vP t₀ δ : ℝ)
    (xE₀ xP₀i : E) (xE : ℝ → E) (t : ℝ) : E :=
  pursuitStrategyOfDelta (vEMax / vP) t₀ δ xE₀ xP₀i
    (fun τ ↦ xE (t₀ + (τ - t₀) / vP)) (t₀ + vP * (t - t₀))
theorem decentralizedMultiPursuitStrategy_def [CompleteSpace E] (vEMax vP t₀ δ : ℝ)
    (xE₀ xP₀i : E) (xE : ℝ → E) : decentralizedMultiPursuitStrategy vEMax vP t₀ δ xE₀ xP₀i xE =
      fun t ↦ pursuitStrategyOfDelta (vEMax / vP) t₀ δ xE₀ xP₀i
        (fun τ ↦ xE (t₀ + (τ - t₀) / vP)) (t₀ + vP * (t - t₀)) := rfl
@[simp, grind =]
theorem decentralizedMultiPursuitStrategy_apply [CompleteSpace E] (vEMax vP t₀ δ : ℝ)
    (xE₀ xP₀i : E) (xE : ℝ → E) (t : ℝ) :
    decentralizedMultiPursuitStrategy vEMax vP t₀ δ xE₀ xP₀i xE t =
      pursuitStrategyOfDelta (vEMax / vP) t₀ δ xE₀ xP₀i
        (fun τ ↦ xE (t₀ + (τ - t₀) / vP)) (t₀ + vP * (t - t₀)) := rfl

/-- Prefix causality of `decentralizedMultiPursuitStrategy` on `[t₀, T]`. -/
theorem decentralizedMultiPursuitStrategy_causal [CompleteSpace E] {vEMax vP : ℝ} (t₀ : ℝ)
    {δ : ℝ} (hvE : 0 ≤ vEMax) (hlt : vEMax < vP) (hδ : 0 < δ) (xE₀ xP₀i : E) {xE₁ xE₂ : ℝ → E}
    (hxE₁ : IsSimpleMotionCurve xE₀ t₀ vEMax xE₁) (hxE₂ : IsSimpleMotionCurve xE₀ t₀ vEMax xE₂)
    {T : ℝ} (ht₀ : t₀ ≤ T) (heq : EqOn xE₁ xE₂ (Icc t₀ T)) :
    EqOn (decentralizedMultiPursuitStrategy vEMax vP t₀ δ xE₀ xP₀i xE₁)
      (decentralizedMultiPursuitStrategy vEMax vP t₀ δ xE₀ xP₀i xE₂) (Icc t₀ T) := by
  have hvP : 0 < vP := hvE.trans_lt hlt
  exact fun t ht ↦ pursuitStrategyOfDelta_causal (div_nonneg hvE hvP.le)
    ((div_lt_one hvP).mpr hlt) hδ xE₀ xP₀i (simpleMotion_speed_rescale hvP hxE₁)
    (simpleMotion_speed_rescale hvP hxE₂) (le_add_of_nonneg_right (mul_nonneg hvP.le
      (sub_nonneg.mpr ht₀))) (fun τ hτ ↦ heq ⟨le_add_of_nonneg_right
      (div_nonneg (sub_nonneg.mpr hτ.1) hvP.le), by
        linarith [(div_le_iff₀ hvP).mpr (by linarith [hτ.2] : τ - t₀ ≤ (T - t₀) * vP)]⟩)
    ⟨le_add_of_nonneg_right (mul_nonneg hvP.le (sub_nonneg.mpr ht.1)), by nlinarith [ht.2, hvP]⟩

/-- Specification of `decentralizedMultiPursuitStrategy`: speed-`vP` simple motion, finite-time
capture, post-capture stationarity, capture-disk invariance, and rescaled feedback ODE. -/
theorem decentralizedMultiPursuitStrategy_spec [CompleteSpace E] {vEMax vP t₀ δ : ℝ}
    (hvE : 0 ≤ vEMax) (hlt : vEMax < vP) (hδ : 0 < δ) (xE₀ xP₀i : E) {xE : ℝ → E}
    (hxE : IsSimpleMotionCurve xE₀ t₀ vEMax xE) :
    let xPi := decentralizedMultiPursuitStrategy vEMax vP t₀ δ xE₀ xP₀i xE
    let tCapture := firstCaptureTime t₀ xE xPi
    IsSimpleMotionCurve xP₀i t₀ vP xPi ∧ t₀ ≤ tCapture ∧ xPi tCapture = xE tCapture ∧
      (∀ t ∈ Ico t₀ tCapture, xPi t ≠ xE t) ∧ (∀ t, tCapture ≤ t → xPi t = xPi tCapture) ∧
      (∀ t ∈ Icc t₀ tCapture, apDisk (vEMax / vP) (xE t) (xPi t) ⊆
        interior (captureDisk (vEMax / vP) xE₀ xP₀i δ)) ∧
      (∀ t ∈ Icc t₀ tCapture, xE t ∈ interior (captureDisk (vEMax / vP) xE₀ xP₀i δ)) ∧
      (∀ t ∈ Ico t₀ tCapture, HasDerivWithinAt xPi
        (vP • pursuitFeedbackLaw (vEMax / vP) xE₀ xP₀i δ (xE t) (xPi t))
        (Ico t₀ tCapture) t) := by
  intro xPi tCapture; have hvP : 0 < vP := hvE.trans_lt hlt
  let yE : ℝ → E := fun τ ↦ xE (t₀ + (τ - t₀) / vP)
  let yP : ℝ → E := pursuitStrategyOfDelta (vEMax / vP) t₀ δ xE₀ xP₀i yE
  let τCap : ℝ := firstCaptureTime t₀ yE yP
  have hspec_y : IsClosedLoopPursuitSol (vEMax / vP) t₀ δ xE₀ xP₀i yE yP τCap ∧
      (∀ t, τCap ≤ t → yP t = yP τCap) ∧ (∀ t ∈ Icc t₀ τCap, apDisk (vEMax / vP) (yE t) (yP t) ⊆
        interior (captureDisk (vEMax / vP) xE₀ xP₀i δ)) ∧
      (∀ t ∈ Icc t₀ τCap, yE t ∈ interior (captureDisk (vEMax / vP) xE₀ xP₀i δ)) :=
    pursuitStrategyOfDelta_spec (div_nonneg hvE hvP.le) ((div_lt_one hvP).mpr hlt) hδ xE₀ xP₀i
      (simpleMotion_speed_rescale hvP hxE)
  rcases hspec_y with ⟨hsol, hstay_y, hinv_y, hxE_y⟩
  let φ : ℝ → ℝ := fun t ↦ t₀ + vP * (t - t₀); let tCap : ℝ := t₀ + (τCap - t₀) / vP
  have hyE_inv (t) : yE (φ t) = xE t := by
    dsimp [yE, φ]; rw [show t₀ + (t₀ + vP * (t - t₀) - t₀) / vP = t by field_simp [hvP.ne']; ring]
  have htCap_ge : t₀ ≤ tCap :=
    le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hsol.le_capture) hvP.le)
  have hφ_tCap : φ tCap = τCap := by dsimp [φ, tCap]; field_simp [hvP.ne']; ring
  have hmaps_ico : MapsTo φ (Ico t₀ tCap) (Ico t₀ τCap) := fun u hu ↦
    ⟨le_add_of_nonneg_right (mul_nonneg hvP.le (sub_nonneg.mpr hu.1)),
      by rw [← hφ_tCap]; dsimp [φ]; gcongr; exact hu.2⟩
  have hmaps_icc : MapsTo φ (Icc t₀ tCap) (Icc t₀ τCap) := fun u hu ↦
    ⟨le_add_of_nonneg_right (mul_nonneg hvP.le (sub_nonneg.mpr hu.1)),
      by rw [← hφ_tCap]; dsimp [φ]; gcongr; exact hu.2⟩
  have hcap_at : xPi tCap = xE tCap := by
    change yP (φ tCap) = _; rw [hφ_tCap, hsol.capture, ← hyE_inv tCap, hφ_tCap]
  have hno_early : ∀ t ∈ Ico t₀ tCap, xPi t ≠ xE t := fun t ht heq ↦
    hsol.ne_of_mem_Ico (hmaps_ico ht) (by rw [hyE_inv]; exact heq)
  rw [show tCapture = tCap from le_antisymm (csInf_le ⟨t₀, fun _ h ↦ h.1⟩ ⟨htCap_ge, hcap_at⟩)
    (le_csInf ⟨tCap, htCap_ge, hcap_at⟩ fun t ht ↦ by
      by_contra hlt_t; exact hno_early t ⟨ht.1, not_le.mp hlt_t⟩ ht.2)]
  refine ⟨simpleMotion_speed_rescale_inv hvP hsol.simpleMotion, htCap_ge, hcap_at, hno_early,
    fun t ht ↦ show yP (φ t) = yP (φ tCap) by
      rw [hφ_tCap, hstay_y _ (by rw [← hφ_tCap]; dsimp [φ]; gcongr)],
    fun t ht ↦ by rw [← hyE_inv t]; exact hinv_y _ (hmaps_icc ht),
    fun t ht ↦ by rw [← hyE_inv t]; exact hxE_y _ (hmaps_icc ht), fun t ht ↦ ?_⟩
  have hlin := (((hasDerivAt_id' t).sub_const t₀).const_mul vP).const_add t₀; rw [mul_one] at hlin
  have hcomp := (hsol.hasDerivWithinAt (hmaps_ico ht)).scomp t hlin.hasDerivWithinAt hmaps_ico
  rwa [show yP ∘ φ = xPi from rfl, hyE_inv t] at hcomp
end DecentralizedStrategy

/-! ### 2. Intersection of Initial Apollonius Disks -/

section MultiApIntersection
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Intersection `ℐ = ⋂ i, A_i(t₀)` of initial Apollonius disks across pursuers `i : ι`. -/
def multiPursuerApIntersection (vEMax : ℝ) (vPMax : ι → ℝ) (xE₀ : E) (xP₀ : ι → E) : Set E :=
  ⋂ i : ι, apDisk (vEMax / vPMax i) xE₀ (xP₀ i)
theorem multiPursuerApIntersection_def (vEMax : ℝ) (vPMax : ι → ℝ) (xE₀ : E) (xP₀ : ι → E) :
    multiPursuerApIntersection vEMax vPMax xE₀ xP₀ =
      ⋂ i : ι, apDisk (vEMax / vPMax i) xE₀ (xP₀ i) := rfl
@[simp, grind =]
theorem mem_multiPursuerApIntersection_iff {vEMax : ℝ} {vPMax : ι → ℝ} {xE₀ : E} {xP₀ : ι → E}
    {x : E} : x ∈ multiPursuerApIntersection vEMax vPMax xE₀ xP₀ ↔
      ∀ i : ι, x ∈ apDisk (vEMax / vPMax i) xE₀ (xP₀ i) := by
  simp only [multiPursuerApIntersection_def, mem_iInter]

theorem evader_mem_multiPursuerApIntersection {vEMax : ℝ} {vPMax : ι → ℝ} (hvE : 0 ≤ vEMax)
    (hlt : ∀ i : ι, vEMax < vPMax i) (xE₀ : E) (xP₀ : ι → E) :
    xE₀ ∈ multiPursuerApIntersection vEMax vPMax xE₀ xP₀ :=
  mem_multiPursuerApIntersection_iff.mpr fun i ↦ evader_mem_apDisk (div_nonneg hvE
    (hvE.trans_lt (hlt i)).le) ((div_lt_one (hvE.trans_lt (hlt i))).mpr (hlt i)) xE₀ (xP₀ i)
theorem multiPursuerApIntersection_nonempty {vEMax : ℝ} {vPMax : ι → ℝ} (hvE : 0 ≤ vEMax)
    (hlt : ∀ i : ι, vEMax < vPMax i) (xE₀ : E) (xP₀ : ι → E) :
    (multiPursuerApIntersection vEMax vPMax xE₀ xP₀).Nonempty :=
  ⟨xE₀, evader_mem_multiPursuerApIntersection hvE hlt xE₀ xP₀⟩
theorem isClosed_multiPursuerApIntersection (vEMax : ℝ) (vPMax : ι → ℝ) (xE₀ : E) (xP₀ : ι → E) :
    IsClosed (multiPursuerApIntersection vEMax vPMax xE₀ xP₀) :=
  isClosed_iInter fun i ↦ isClosed_apDisk (vEMax / vPMax i) xE₀ (xP₀ i)
theorem convex_multiPursuerApIntersection (vEMax : ℝ) (vPMax : ι → ℝ) (xE₀ : E) (xP₀ : ι → E) :
    Convex ℝ (multiPursuerApIntersection vEMax vPMax xE₀ xP₀) :=
  convex_iInter fun i ↦ convex_apDisk (vEMax / vPMax i) xE₀ (xP₀ i)
theorem isCompact_multiPursuerApIntersection [Nonempty ι] [ProperSpace E] (vEMax : ℝ)
    (vPMax : ι → ℝ) (xE₀ : E) (xP₀ : ι → E) :
    IsCompact (multiPursuerApIntersection vEMax vPMax xE₀ xP₀) :=
  (isCompact_apDisk (vEMax / vPMax (Classical.arbitrary ι)) xE₀ _).of_isClosed_subset
    (isClosed_multiPursuerApIntersection _ _ _ _) (iInter_subset _ _)

/-- On proper spaces with `[Nonempty ι]`, every open `U ⊇ ℐ` contains `⋂ i, C_i(δ)` (`δ > 0`). -/
theorem exists_iInter_captureDisk_subset_open [Nonempty ι] [ProperSpace E] (vEMax : ℝ)
    (vPMax : ι → ℝ) (xE₀ : E) (xP₀ : ι → E) {U : Set E} (hU : IsOpen U)
    (hsub : multiPursuerApIntersection vEMax vPMax xE₀ xP₀ ⊆ U) :
    ∃ δ > 0, (⋂ i : ι, captureDisk (vEMax / vPMax i) xE₀ (xP₀ i) δ) ⊆ U := by
  let i₀ : ι := Classical.arbitrary ι
  let K (n : ℕ) : Set E :=
    (⋂ i : ι, captureDisk (vEMax / vPMax i) xE₀ (xP₀ i) (1 / ((n : ℝ) + 1))) \ U
  have hK_closed (n : ℕ) : IsClosed (K n) :=
    (isClosed_iInter fun i ↦ isClosed_captureDisk _ _ _ _).inter hU.isClosed_compl
  have hK_empty : ⋂ n : ℕ, K n = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
    (mem_iInter.mp hx 0).2 (hsub (mem_multiPursuerApIntersection_iff.mpr fun i ↦ by
      rw [apDisk_def, Metric.mem_closedBall]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hmem := mem_iInter.mp (mem_iInter.mp hx n).1 i
      rw [captureDisk_def, captureCenter_def, captureRadius_def, Metric.mem_closedBall] at hmem
      linarith [show (1 : ℝ) / ((n : ℝ) + 1) < ε from by simpa only [one_div] using hn]))
  by_contra hnone; push Not at hnone
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n x hx ↦ ⟨mem_iInter.mpr fun i ↦ by
      have hmem := mem_iInter.mp hx.1 i; rw [captureDisk_def, captureRadius_def] at hmem ⊢
      exact Metric.closedBall_subset_closedBall (by gcongr; norm_num) hmem, hx.2⟩)
    (fun n ↦ not_subset.mp (hnone (1 / ((n : ℝ) + 1)) (by positivity)))
    ((isCompact_captureDisk (vEMax / vPMax i₀) xE₀ (xP₀ i₀) _).of_isClosed_subset
      (hK_closed 0) (Set.sdiff_subset.trans (iInter_subset _ i₀))) hK_closed
  exact (hK_empty ▸ hx : x ∈ (∅ : Set E))
end MultiApIntersection

/-! ### 3. Multi-Pursuer Evader Dominance -/

section MultiDominance

/-- **Multi-pursuer evader dominance**: for `xStar ∈ ℐ` and `xE := straightLineWait xE₀ xStar t₀
vEMax`, capture `xP i t = xE t` (`t ≥ t₀`) forces `xE t = xStar` and arrival time `≤ t`. -/
theorem multiPursuer_evader_dominance {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {vEMax t₀ : ℝ} {vPMax : ι → ℝ} (hvE : 0 ≤ vEMax)
    (hlt : ∀ i : ι, vEMax < vPMax i) {xE₀ xStar : E} {xP₀ : ι → E}
    (hx : xStar ∈ multiPursuerApIntersection vEMax vPMax xE₀ xP₀)
    {xP : ι → ℝ → E} (hxP : ∀ i : ι, IsSimpleMotionCurve (xP₀ i) t₀ (vPMax i) (xP i))
    {i : ι} {t : ℝ} (ht : t₀ ≤ t) (hcap : xP i t = straightLineWait xE₀ xStar t₀ vEMax t) :
    (0 < vEMax → t₀ + ‖xStar - xE₀‖ / vEMax ≤ t) ∧
      straightLineWait xE₀ xStar t₀ vEMax t = xStar := by
  have hvPi : 0 < vPMax i := hvE.trans_lt (hlt i)
  let τ : ℝ := t₀ + vPMax i * (t - t₀)
  have hτ_inv : t₀ + (τ - t₀) / vPMax i = t := by dsimp [τ]; field_simp [hvPi.ne']; ring
  have hdom := evader_dominance_apDisk (div_nonneg hvE hvPi.le) ((div_lt_one hvPi).mpr (hlt i))
    (mem_multiPursuerApIntersection_iff.mp hx i)
    (by have := simpleMotion_speed_rescale hvPi (hxP i); rwa [div_self hvPi.ne'] at this)
    (le_add_of_nonneg_right (mul_nonneg hvPi.le (sub_nonneg.mpr ht)))
    (show xP i (t₀ + (τ - t₀) / vPMax i) = straightLineWait xE₀ xStar t₀ (vEMax / vPMax i) τ by
      rw [hτ_inv, hcap, ← hτ_inv, straightLineWait_speed_rescale _ _ _ _ hvPi])
  refine ⟨fun hv_pos ↦ ?_, (by rw [← straightLineWait_speed_rescale _ _ _ _ hvPi τ, hτ_inv] :
    straightLineWait xE₀ xStar t₀ (vEMax / vPMax i) τ = _) ▸ hdom.2⟩
  have hsub := hdom.1 (div_pos hv_pos hvPi)
  rw [show ‖xStar - xE₀‖ / (vEMax / vPMax i) = vPMax i * (‖xStar - xE₀‖ / vEMax) by
    field_simp [hvPi.ne', hv_pos.ne']] at hsub
  have hle := (mul_le_mul_iff_right₀ hvPi).mp (le_of_add_le_add_left hsub)
  linarith
end MultiDominance

/-! ### 4. Corollary 6: Multi-Pursuer Capture, Final Location Game, and Target Guarding -/

section MultiTeamCapture

/-- Earliest team capture time `inf {t ≥ t₀ | ∃ i, xP i t = xE t}`. -/
def firstTeamCaptureTime {E ι : Type*} (t₀ : ℝ) (xE : ℝ → E) (xP : ι → ℝ → E) : ℝ :=
  sInf {t ∈ Ici t₀ | ∃ i : ι, xP i t = xE t}
theorem firstTeamCaptureTime_def {E ι : Type*} (t₀ : ℝ) (xE : ℝ → E) (xP : ι → ℝ → E) :
    firstTeamCaptureTime t₀ xE xP = sInf {t ∈ Ici t₀ | ∃ i : ι, xP i t = xE t} := rfl

/-- Along finitely many continuous pursuer curves and a continuous evader curve on `[t₀, ∞)` that
meet, `firstTeamCaptureTime` attains capture and minimizes capture time over the team. -/
theorem firstTeamCaptureTime_spec {E ι : Type*} [NormedAddCommGroup E] [Finite ι] {t₀ : ℝ}
    {xE : ℝ → E} {xP : ι → ℝ → E} (hxE : ContinuousOn xE (Ici t₀))
    (hxP : ∀ i : ι, ContinuousOn (xP i) (Ici t₀))
    (hcap : ∃ i : ι, ∃ t ∈ Ici t₀, xP i t = xE t) :
    let t_f := firstTeamCaptureTime t₀ xE xP
    t₀ ≤ t_f ∧ (∃ i : ι, xP i t_f = xE t_f) ∧
      (∀ i : ι, ∀ t ∈ Ici t₀, xP i t = xE t → t_f ≤ t) ∧
      (∀ i : ι, ∀ t ∈ Ico t₀ t_f, xP i t ≠ xE t) := by
  intro t_f; let S : Set ℝ := {t ∈ Ici t₀ | ∃ i : ι, xP i t = xE t}
  obtain ⟨i₀, t₀', ht₀', hcap₀⟩ := hcap; have hS_bdd : BddBelow S := ⟨t₀, fun _ h ↦ h.1⟩
  have hSi_closed (i : ι) : IsClosed {t ∈ Ici t₀ | xP i t = xE t} := by
    let f : ↥(Ici t₀) → E := fun t ↦ xP i t.1 - xE t.1
    have hcl : IsClosed (Subtype.val '' (f ⁻¹' ({0} : Set E))) :=
      isClosed_Ici.isClosedEmbedding_subtypeVal.isClosedMap _
        (isClosed_singleton.preimage (((hxP i).sub hxE).domRestrict))
    convert hcl using 1; ext t; exact ⟨fun ht ↦ ⟨⟨t, ht.1⟩, sub_eq_zero.mpr ht.2, rfl⟩,
      by rintro ⟨⟨u, hu⟩, hfu, rfl⟩; exact ⟨hu, sub_eq_zero.mp hfu⟩⟩
  have hmem : t_f ∈ S := ((by ext t; simp only [S, mem_iUnion, mem_ofPred_eq]; exact
    ⟨fun ⟨h, i, hi⟩ ↦ ⟨i, h, hi⟩, fun ⟨i, h, hi⟩ ↦ ⟨h, i, hi⟩⟩ :
    S = ⋃ i : ι, {t ∈ Ici t₀ | xP i t = xE t}) ▸ isClosed_iUnion_of_finite hSi_closed).csInf_mem
    ⟨t₀', ht₀', i₀, hcap₀⟩ hS_bdd
  exact ⟨hmem.1, hmem.2, fun i t ht htx ↦ csInf_le hS_bdd ⟨ht, i, htx⟩, fun i t ht heq ↦
    absurd (csInf_le hS_bdd ⟨ht.1, i, heq⟩) (not_le.mpr ht.2)⟩

theorem firstTeamCaptureTime_le_firstCaptureTime {E ι : Type*} {t₀ : ℝ} {xE : ℝ → E}
    {xP : ι → ℝ → E} (i : ι) (hcap : ∃ t ∈ Ici t₀, xP i t = xE t) :
    firstTeamCaptureTime t₀ xE xP ≤ firstCaptureTime t₀ xE (xP i) :=
  let ⟨t, ht, htx⟩ := hcap
  le_csInf ⟨t, ht, htx⟩ fun _ hu ↦ csInf_le ⟨t₀, fun _ h ↦ h.1⟩ ⟨hu.1, i, hu.2⟩

/-- Heterogeneous independent-`δ` decentralized capture inside an open set `U ⊇ ℐ`: there exists
`δ₀ > 0` such that if each pursuer `i` independently chooses any tolerance `δ i ∈ (0, δ₀]`
(with no coordination required), the team captures in finite time with `xE t ∈ U` throughout
`[t₀, tCapture]`. -/
theorem decentralized_team_capture_mem_open_hetero {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [Finite ι] [Nonempty ι]
    {vEMax t₀ : ℝ} {vPMax : ι → ℝ} (hvE : 0 ≤ vEMax) (hlt : ∀ i : ι, vEMax < vPMax i)
    (xE₀ : E) (xP₀ : ι → E) {U : Set E} (hU : IsOpen U)
    (hsub : multiPursuerApIntersection vEMax vPMax xE₀ xP₀ ⊆ U) :
    ∃ δ₀ > 0, ∀ δ : ι → ℝ, (∀ i : ι, 0 < δ i ∧ δ i ≤ δ₀) →
      ∀ xE : ℝ → E, IsSimpleMotionCurve xE₀ t₀ vEMax xE →
        let xP := fun i ↦ decentralizedMultiPursuitStrategy vEMax (vPMax i) t₀ (δ i) xE₀ (xP₀ i) xE
        let tCapture := firstTeamCaptureTime t₀ xE xP
        (∀ i : ι, IsSimpleMotionCurve (xP₀ i) t₀ (vPMax i) (xP i)) ∧ t₀ ≤ tCapture ∧
          (∃ i : ι, xP i tCapture = xE tCapture) ∧
          (∀ i : ι, ∀ t ∈ Ico t₀ tCapture, xP i t ≠ xE t) ∧
          (∀ t ∈ Icc t₀ tCapture, ∀ i : ι,
            xE t ∈ interior (captureDisk (vEMax / vPMax i) xE₀ (xP₀ i) (δ i))) ∧
          ∀ t ∈ Icc t₀ tCapture, xE t ∈ U := by
  obtain ⟨δ₀, hδ₀, hdisk_sub⟩ := exists_iInter_captureDisk_subset_open vEMax vPMax xE₀ xP₀ hU hsub
  refine ⟨δ₀, hδ₀, fun δ hδ xE hxE ↦ ?_⟩; dsimp only
  let xP := fun i ↦ decentralizedMultiPursuitStrategy vEMax (vPMax i) t₀ (δ i) xE₀ (xP₀ i) xE
  have hspec (i : ι) :=
    decentralizedMultiPursuitStrategy_spec hvE (hlt i) (hδ i).1 xE₀ (xP₀ i) hxE
  have hteam := firstTeamCaptureTime_spec hxE.continuousOn (fun i ↦ (hspec i).1.continuousOn)
    ⟨Classical.arbitrary ι, _, (hspec _).2.1, (hspec _).2.2.1⟩
  have hxE_in (t) (ht : t ∈ Icc t₀ (firstTeamCaptureTime t₀ xE xP)) (i : ι) :=
    (hspec i).2.2.2.2.2.2.1 t ⟨ht.1, ht.2.trans (firstTeamCaptureTime_le_firstCaptureTime i
      ⟨_, (hspec i).2.1, (hspec i).2.2.1⟩)⟩
  refine ⟨fun i ↦ (hspec i).1, hteam.1, hteam.2.1, hteam.2.2.2, hxE_in, fun t ht ↦ hdisk_sub ?_⟩
  refine mem_iInter.mpr fun i ↦ ?_
  have hmem := interior_subset (hxE_in t ht i)
  rw [captureDisk_def, captureRadius_def, Metric.mem_closedBall] at hmem ⊢
  linarith [(hδ i).2]

private lemma decentralized_team_capture_mem_open {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [Finite ι] [Nonempty ι]
    {vEMax t₀ : ℝ} {vPMax : ι → ℝ} (hvE : 0 ≤ vEMax) (hlt : ∀ i : ι, vEMax < vPMax i)
    (xE₀ : E) (xP₀ : ι → E) {U : Set E} (hU : IsOpen U)
    (hsub : multiPursuerApIntersection vEMax vPMax xE₀ xP₀ ⊆ U) :
    ∃ δ > 0, ∀ xE : ℝ → E, IsSimpleMotionCurve xE₀ t₀ vEMax xE →
      let xP := fun i ↦ decentralizedMultiPursuitStrategy vEMax (vPMax i) t₀ δ xE₀ (xP₀ i) xE
      let tCapture := firstTeamCaptureTime t₀ xE xP
      (∀ i : ι, IsSimpleMotionCurve (xP₀ i) t₀ (vPMax i) (xP i)) ∧ t₀ ≤ tCapture ∧
        (∃ i : ι, xP i tCapture = xE tCapture) ∧ (∀ i : ι, ∀ t ∈ Ico t₀ tCapture, xP i t ≠ xE t) ∧
        (∀ t ∈ Icc t₀ tCapture, ∀ i : ι,
          xE t ∈ interior (captureDisk (vEMax / vPMax i) xE₀ (xP₀ i) δ)) ∧
        ∀ t ∈ Icc t₀ tCapture, xE t ∈ U :=
  let ⟨δ₀, hδ₀, hcap⟩ := decentralized_team_capture_mem_open_hetero hvE hlt xE₀ xP₀ hU hsub
  ⟨δ₀, hδ₀, fun xE hxE ↦ hcap (fun _ ↦ δ₀) (fun _ ↦ ⟨hδ₀, le_rfl⟩) xE hxE⟩

/-- **Multi-Pursuer Capture Arbitrarily Close to `ℐ`**: for `ε > 0`, decentralized `δ`-strategies
capture every evader with `xE tCapture ∈ thickening ε ℐ`. -/
theorem corollary_multi_pursuer_capture {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [Finite ι] [Nonempty ι]
    {vEMax t₀ ε : ℝ} {vPMax : ι → ℝ} (hvE : 0 ≤ vEMax) (hlt : ∀ i : ι, vEMax < vPMax i)
    (hε : 0 < ε) (xE₀ : E) (xP₀ : ι → E) :
    ∃ δ > 0, ∀ xE : ℝ → E, IsSimpleMotionCurve xE₀ t₀ vEMax xE →
      let xP := fun i ↦ decentralizedMultiPursuitStrategy vEMax (vPMax i) t₀ δ xE₀ (xP₀ i) xE
      let tCapture := firstTeamCaptureTime t₀ xE xP
      (∀ i : ι, IsSimpleMotionCurve (xP₀ i) t₀ (vPMax i) (xP i)) ∧ t₀ ≤ tCapture ∧
        (∃ i : ι, xP i tCapture = xE tCapture) ∧ (∀ i : ι, ∀ t ∈ Ico t₀ tCapture, xP i t ≠ xE t) ∧
        (∀ t ∈ Icc t₀ tCapture, ∀ i : ι,
          xE t ∈ interior (captureDisk (vEMax / vPMax i) xE₀ (xP₀ i) δ)) ∧
        xE tCapture ∈ Metric.thickening ε (multiPursuerApIntersection vEMax vPMax xE₀ xP₀) :=
  let ⟨δ, hδ, hcap⟩ := decentralized_team_capture_mem_open hvE hlt xE₀ xP₀
    Metric.isOpen_thickening (Metric.self_subset_thickening hε _)
  ⟨δ, hδ, fun xE hxE ↦ let ⟨h1, h2, h3, h4, h5, hU⟩ := hcap xE hxE
    ⟨h1, h2, h3, h4, h5, hU _ ⟨h2, le_rfl⟩⟩⟩

/-- **Uncoordinated Heterogeneous Multi-Pursuer Capture**: for `ε > 0`, there exists `δ₀ > 0`
such that independent per-pursuer choices `δ : ι → ℝ` with `0 < δ i ≤ δ₀` capture every
evader inside `thickening ε ℐ`. -/
theorem corollary_multi_pursuer_capture_decentralized {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [Finite ι] [Nonempty ι]
    {vEMax t₀ ε : ℝ} {vPMax : ι → ℝ} (hvE : 0 ≤ vEMax) (hlt : ∀ i : ι, vEMax < vPMax i)
    (hε : 0 < ε) (xE₀ : E) (xP₀ : ι → E) :
    ∃ δ₀ > 0, ∀ δ : ι → ℝ, (∀ i : ι, 0 < δ i ∧ δ i ≤ δ₀) →
      ∀ xE : ℝ → E, IsSimpleMotionCurve xE₀ t₀ vEMax xE →
        let xP := fun i ↦ decentralizedMultiPursuitStrategy vEMax (vPMax i) t₀ (δ i) xE₀ (xP₀ i) xE
        let tCapture := firstTeamCaptureTime t₀ xE xP
        (∀ i : ι, IsSimpleMotionCurve (xP₀ i) t₀ (vPMax i) (xP i)) ∧ t₀ ≤ tCapture ∧
          (∃ i : ι, xP i tCapture = xE tCapture) ∧
          (∀ i : ι, ∀ t ∈ Ico t₀ tCapture, xP i t ≠ xE t) ∧
          (∀ t ∈ Icc t₀ tCapture, ∀ i : ι,
            xE t ∈ interior (captureDisk (vEMax / vPMax i) xE₀ (xP₀ i) (δ i))) ∧
          xE tCapture ∈ Metric.thickening ε (multiPursuerApIntersection vEMax vPMax xE₀ xP₀) :=
  let ⟨δ₀, hδ₀, hcap⟩ := decentralized_team_capture_mem_open_hetero hvE hlt xE₀ xP₀
    Metric.isOpen_thickening (Metric.self_subset_thickening hε _)
  ⟨δ₀, hδ₀, fun δ hδ xE hxE ↦ let ⟨h1, h2, h3, h4, h5, hU⟩ := hcap δ hδ xE hxE
    ⟨h1, h2, h3, h4, h5, hU _ ⟨h2, le_rfl⟩⟩⟩
end MultiTeamCapture

section MultiFinalLocationDefs
variable {E ι : Type*}

/-- Terminal payoff `ϕ(xE(t_f))` evaluated at the earliest team capture time `t_f`. -/
def multiFinalLocationPayoff (t₀ : ℝ) (ϕ : E → ℝ) (σP : ι → (ℝ → E) → (ℝ → E))
    (xE : ℝ → E) : ℝ := ϕ (xE (firstTeamCaptureTime t₀ xE (fun i ↦ σP i xE)))
theorem multiFinalLocationPayoff_def (t₀ : ℝ) (ϕ : E → ℝ) (σP : ι → (ℝ → E) → (ℝ → E))
    (xE : ℝ → E) : multiFinalLocationPayoff t₀ ϕ σP xE =
      ϕ (xE (firstTeamCaptureTime t₀ xE (fun i ↦ σP i xE))) := rfl

/-- Strategy type family indexed by `Option ι` (`none` = evader, `some i` = pursuer `i`). -/
def multiGameStrategyTypes (E ι : Type*) : Option ι → Type _
  | none => ℝ → E | some _ => (ℝ → E) → (ℝ → E)

/-- Zero-sum utilities for the `(1 + |ι|)`-player Game of Final Location on `Option ι`. -/
def multiGameUtilities (t₀ : ℝ) (ϕ : E → ℝ) :
    Option ι → (∀ p : Option ι, multiGameStrategyTypes E ι p) → ℝ
  | none, x => -multiFinalLocationPayoff t₀ ϕ (fun i ↦ x (some i)) (x none)
  | some _, x => multiFinalLocationPayoff t₀ ϕ (fun i ↦ x (some i)) (x none)

/-- Combined strategy profile `(xE, σP)` in `∀ p : Option ι, multiGameStrategyTypes E ι p`. -/
def multiGameProfile (σP : ι → (ℝ → E) → (ℝ → E)) (xE : ℝ → E) :
    ∀ p : Option ι, multiGameStrategyTypes E ι p
  | none => xE | some i => σP i

/-- Upper Value `inf_{xE} sup_{σP} ϕ(xE(t_f))` of the multi-pursuer Game of Final Location. -/
def upperValueMultiGame (S_P : Set (ι → (ℝ → E) → (ℝ → E))) (S_E : Set (ℝ → E))
    (t₀ : ℝ) (ϕ : E → ℝ) : EReal :=
  ⨅ xE : S_E, ⨆ σP : S_P, (multiFinalLocationPayoff t₀ ϕ σP.1 xE.1 : EReal)
/-- Lower Value `sup_{σP} inf_{xE} ϕ(xE(t_f))` of the multi-pursuer Game of Final Location. -/
def lowerValueMultiGame (S_P : Set (ι → (ℝ → E) → (ℝ → E))) (S_E : Set (ℝ → E))
    (t₀ : ℝ) (ϕ : E → ℝ) : EReal :=
  ⨆ σP : S_P, ⨅ xE : S_E, (multiFinalLocationPayoff t₀ ϕ σP.1 xE.1 : EReal)

section StrategySets
variable [NormedAddCommGroup E]

/-- Admissible speed-`vP` capturing strategies for a single pursuer starting at `xP₀i`. -/
def admSpeedPursuitStrategies (xE₀ xP₀i : E) (t₀ vEMax vP : ℝ) : Set ((ℝ → E) → (ℝ → E)) :=
  {σP | ∀ xE ∈ admEvaderCurves xE₀ t₀ vEMax,
    IsSimpleMotionCurve xP₀i t₀ vP (σP xE) ∧ ∃ t ∈ Ici t₀, σP xE t = xE t}
@[simp, grind =]
theorem mem_admSpeedPursuitStrategies_iff (xE₀ xP₀i : E) (t₀ vEMax vP : ℝ)
    (σP : (ℝ → E) → (ℝ → E)) : σP ∈ admSpeedPursuitStrategies xE₀ xP₀i t₀ vEMax vP ↔
      ∀ xE, IsSimpleMotionCurve xE₀ t₀ vEMax xE →
        IsSimpleMotionCurve xP₀i t₀ vP (σP xE) ∧ ∃ t ≥ t₀, σP xE t = xE t := Iff.rfl

/-- Causal admissible speed-`vP` capturing strategies for a single pursuer at `xP₀i`. -/
def admSpeedCausalPursuitStrategies (xE₀ xP₀i : E) (t₀ vEMax vP : ℝ) :
    Set ((ℝ → E) → (ℝ → E)) :=
  {σP ∈ admSpeedPursuitStrategies xE₀ xP₀i t₀ vEMax vP |
    ∀ xE₁ ∈ admEvaderCurves xE₀ t₀ vEMax, ∀ xE₂ ∈ admEvaderCurves xE₀ t₀ vEMax, ∀ T ≥ t₀,
      EqOn xE₁ xE₂ (Icc t₀ T) → EqOn (σP xE₁) (σP xE₂) (Icc t₀ T)}
theorem admSpeedCausalPursuitStrategies_subset (xE₀ xP₀i : E) (t₀ vEMax vP : ℝ) :
    admSpeedCausalPursuitStrategies xE₀ xP₀i t₀ vEMax vP ⊆
      admSpeedPursuitStrategies xE₀ xP₀i t₀ vEMax vP := fun _ h ↦ h.1

/-- Admissible team pursuit strategies: each `i` obeys `vPMax i` and the team captures. -/
def admTeamPursuitStrategies (xE₀ : E) (xP₀ : ι → E) (t₀ vEMax : ℝ) (vPMax : ι → ℝ) :
    Set (ι → (ℝ → E) → (ℝ → E)) :=
  {σP | (∀ i : ι, ∀ xE ∈ admEvaderCurves xE₀ t₀ vEMax,
      IsSimpleMotionCurve (xP₀ i) t₀ (vPMax i) (σP i xE)) ∧
    ∀ xE ∈ admEvaderCurves xE₀ t₀ vEMax, ∃ i : ι, ∃ t ∈ Ici t₀, σP i xE t = xE t}
@[simp, grind =]
theorem mem_admTeamPursuitStrategies_iff (xE₀ : E) (xP₀ : ι → E) (t₀ vEMax : ℝ)
    (vPMax : ι → ℝ) (σP : ι → (ℝ → E) → (ℝ → E)) :
    σP ∈ admTeamPursuitStrategies xE₀ xP₀ t₀ vEMax vPMax ↔
      (∀ i : ι, ∀ xE, IsSimpleMotionCurve xE₀ t₀ vEMax xE →
        IsSimpleMotionCurve (xP₀ i) t₀ (vPMax i) (σP i xE)) ∧
      ∀ xE, IsSimpleMotionCurve xE₀ t₀ vEMax xE → ∃ i : ι, ∃ t ≥ t₀, σP i xE t = xE t := Iff.rfl

/-- Causal admissible team pursuit strategies. -/
def admTeamCausalPursuitStrategies (xE₀ : E) (xP₀ : ι → E) (t₀ vEMax : ℝ) (vPMax : ι → ℝ) :
    Set (ι → (ℝ → E) → (ℝ → E)) :=
  {σP ∈ admTeamPursuitStrategies xE₀ xP₀ t₀ vEMax vPMax |
    ∀ i : ι, ∀ xE₁ ∈ admEvaderCurves xE₀ t₀ vEMax, ∀ xE₂ ∈ admEvaderCurves xE₀ t₀ vEMax, ∀ T ≥ t₀,
      EqOn xE₁ xE₂ (Icc t₀ T) → EqOn (σP i xE₁) (σP i xE₂) (Icc t₀ T)}
theorem admTeamCausalPursuitStrategies_subset (xE₀ : E) (xP₀ : ι → E) (t₀ vEMax : ℝ)
    (vPMax : ι → ℝ) : admTeamCausalPursuitStrategies xE₀ xP₀ t₀ vEMax vPMax ⊆
      admTeamPursuitStrategies xE₀ xP₀ t₀ vEMax vPMax := fun _ h ↦ h.1

/-- Feasible strategy sets indexed by `Option ι` (`causal` toggles causal vs unrestricted). -/
def multiGameStrategySets (xE₀ : E) (xP₀ : ι → E) (t₀ vEMax : ℝ) (vPMax : ι → ℝ)
    (causal : Bool) : ∀ p : Option ι, Set (multiGameStrategyTypes E ι p)
  | none => admEvaderCurves xE₀ t₀ vEMax
  | some i => if causal then admSpeedCausalPursuitStrategies xE₀ (xP₀ i) t₀ vEMax (vPMax i)
      else admSpeedPursuitStrategies xE₀ (xP₀ i) t₀ vEMax (vPMax i)
end StrategySets
end MultiFinalLocationDefs

section MultiFinalLocationExtremal
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Infimum `inf_{x ∈ ℐ} ϕ(x)` over the initial Apollonius disk intersection `ℐ`. -/
def multiFinalLocationMinValue (vEMax : ℝ) (vPMax : ι → ℝ) (xE₀ : E) (xP₀ : ι → E)
    (ϕ : E → ℝ) : ℝ := sInf (ϕ '' multiPursuerApIntersection vEMax vPMax xE₀ xP₀)
theorem multiFinalLocationMinValue_def (vEMax : ℝ) (vPMax : ι → ℝ) (xE₀ : E) (xP₀ : ι → E)
    (ϕ : E → ℝ) : multiFinalLocationMinValue vEMax vPMax xE₀ xP₀ ϕ =
      sInf (ϕ '' multiPursuerApIntersection vEMax vPMax xE₀ xP₀) := rfl

/-- Supremum `sup_{x ∈ ℐ} ϕ(x)` over the initial Apollonius disk intersection `ℐ`. -/
def multiFinalLocationMaxValue (vEMax : ℝ) (vPMax : ι → ℝ) (xE₀ : E) (xP₀ : ι → E)
    (ϕ : E → ℝ) : ℝ := sSup (ϕ '' multiPursuerApIntersection vEMax vPMax xE₀ xP₀)
theorem multiFinalLocationMaxValue_def (vEMax : ℝ) (vPMax : ι → ℝ) (xE₀ : E) (xP₀ : ι → E)
    (ϕ : E → ℝ) : multiFinalLocationMaxValue vEMax vPMax xE₀ xP₀ ϕ =
      sSup (ϕ '' multiPursuerApIntersection vEMax vPMax xE₀ xP₀) := rfl

/-- Minimizer set `argmin_{x ∈ ℐ} ϕ(x)`. -/
def multiFinalLocationMinimizers (vEMax : ℝ) (vPMax : ι → ℝ) (xE₀ : E) (xP₀ : ι → E)
    (ϕ : E → ℝ) : Set E := {x ∈ multiPursuerApIntersection vEMax vPMax xE₀ xP₀ |
      ϕ x = multiFinalLocationMinValue vEMax vPMax xE₀ xP₀ ϕ}
theorem multiFinalLocationMinimizers_def (vEMax : ℝ) (vPMax : ι → ℝ) (xE₀ : E) (xP₀ : ι → E)
    (ϕ : E → ℝ) : multiFinalLocationMinimizers vEMax vPMax xE₀ xP₀ ϕ =
      {x ∈ multiPursuerApIntersection vEMax vPMax xE₀ xP₀ |
        ϕ x = multiFinalLocationMinValue vEMax vPMax xE₀ xP₀ ϕ} := rfl

theorem multiFinalLocationMinValue_le [Nonempty ι] [ProperSpace E] {vEMax : ℝ} {vPMax : ι → ℝ}
    {xE₀ : E} {xP₀ : ι → E} {ϕ : E → ℝ}
    (hϕ : ContinuousOn ϕ (multiPursuerApIntersection vEMax vPMax xE₀ xP₀))
    {x : E} (hx : x ∈ multiPursuerApIntersection vEMax vPMax xE₀ xP₀) :
    multiFinalLocationMinValue vEMax vPMax xE₀ xP₀ ϕ ≤ ϕ x :=
  csInf_le ((isCompact_multiPursuerApIntersection _ _ _ _).image_of_continuousOn hϕ).bddBelow
    ⟨x, hx, rfl⟩
theorem le_multiFinalLocationMaxValue [Nonempty ι] [ProperSpace E] {vEMax : ℝ} {vPMax : ι → ℝ}
    {xE₀ : E} {xP₀ : ι → E} {ϕ : E → ℝ}
    (hϕ : ContinuousOn ϕ (multiPursuerApIntersection vEMax vPMax xE₀ xP₀))
    {x : E} (hx : x ∈ multiPursuerApIntersection vEMax vPMax xE₀ xP₀) :
    ϕ x ≤ multiFinalLocationMaxValue vEMax vPMax xE₀ xP₀ ϕ :=
  le_csSup ((isCompact_multiPursuerApIntersection _ _ _ _).image_of_continuousOn hϕ).bddAbove
    ⟨x, hx, rfl⟩
theorem exists_mem_multiFinalLocationMinimizers [Nonempty ι] [ProperSpace E] {vEMax : ℝ}
    {vPMax : ι → ℝ} (hvE : 0 ≤ vEMax) (hlt : ∀ i : ι, vEMax < vPMax i) (xE₀ : E) (xP₀ : ι → E)
    {ϕ : E → ℝ} (hϕ : ContinuousOn ϕ (multiPursuerApIntersection vEMax vPMax xE₀ xP₀)) :
    (multiFinalLocationMinimizers vEMax vPMax xE₀ xP₀ ϕ).Nonempty :=
  let hne := multiPursuerApIntersection_nonempty hvE hlt xE₀ xP₀
  let ⟨x, hx_mem, hxmin⟩ :=
    (isCompact_multiPursuerApIntersection vEMax vPMax xE₀ xP₀).exists_isMinOn hne hϕ
  ⟨x, hx_mem, le_antisymm (le_csInf (hne.image ϕ) (by rintro _ ⟨y, hy, rfl⟩; exact hxmin hy))
    (multiFinalLocationMinValue_le hϕ hx_mem)⟩
end MultiFinalLocationExtremal

section MultiFinalLocationGame
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem decentralizedMultiPursuitStrategy_mem_admSpeedCausal [CompleteSpace E] {vEMax vP : ℝ}
    (t₀ : ℝ) {δ : ℝ} (hvE : 0 ≤ vEMax) (hlt : vEMax < vP) (hδ : 0 < δ) (xE₀ xP₀i : E) :
    decentralizedMultiPursuitStrategy vEMax vP t₀ δ xE₀ xP₀i ∈
      admSpeedCausalPursuitStrategies xE₀ xP₀i t₀ vEMax vP :=
  ⟨fun _ hxE ↦ let h := decentralizedMultiPursuitStrategy_spec hvE hlt hδ xE₀ xP₀i hxE
    ⟨h.1, _, h.2.1, h.2.2.1⟩, fun _ hx₁ _ hx₂ _ hT heq ↦
    decentralizedMultiPursuitStrategy_causal t₀ hvE hlt hδ xE₀ xP₀i hx₁ hx₂ hT heq⟩

theorem decentralizedMultiPursuitStrategy_team_mem_admTeamCausal [CompleteSpace E] [Nonempty ι]
    {vEMax : ℝ} (t₀ : ℝ) {δ : ℝ} {vPMax : ι → ℝ} (hvE : 0 ≤ vEMax)
    (hlt : ∀ i : ι, vEMax < vPMax i) (hδ : 0 < δ) (xE₀ : E) (xP₀ : ι → E) :
    (fun i ↦ decentralizedMultiPursuitStrategy vEMax (vPMax i) t₀ δ xE₀ (xP₀ i)) ∈
      admTeamCausalPursuitStrategies xE₀ xP₀ t₀ vEMax vPMax :=
  ⟨⟨fun i _ hxE ↦ (decentralizedMultiPursuitStrategy_spec hvE (hlt i) hδ xE₀ (xP₀ i) hxE).1,
    fun _ hxE ↦ let i₀ := Classical.arbitrary ι
      let h := decentralizedMultiPursuitStrategy_spec hvE (hlt i₀) hδ xE₀ (xP₀ i₀) hxE
      ⟨i₀, _, h.2.1, h.2.2.1⟩⟩, fun i _ hx₁ _ hx₂ _ hT heq ↦
    decentralizedMultiPursuitStrategy_causal t₀ hvE (hlt i) hδ xE₀ (xP₀ i) hx₁ hx₂ hT heq⟩

theorem multiFinalLocationPayoff_evader_target [Finite ι] {vEMax t₀ : ℝ} {vPMax : ι → ℝ}
    (hvE : 0 ≤ vEMax) (hlt : ∀ i : ι, vEMax < vPMax i) {xE₀ xStar : E} {xP₀ : ι → E}
    (hx : xStar ∈ multiPursuerApIntersection vEMax vPMax xE₀ xP₀) (ϕ : E → ℝ)
    {σP : ι → (ℝ → E) → (ℝ → E)} (hσP : σP ∈ admTeamPursuitStrategies xE₀ xP₀ t₀ vEMax vPMax) :
    multiFinalLocationPayoff t₀ ϕ σP (straightLineWait xE₀ xStar t₀ vEMax) = ϕ xStar :=
  let hxE := isSimpleMotionCurve_straightLineWait xE₀ xStar t₀ hvE
  let hspec := firstTeamCaptureTime_spec hxE.continuousOn
    (fun i ↦ (hσP.1 i _ hxE).continuousOn) (hσP.2 _ hxE)
  by rw [multiFinalLocationPayoff_def, (multiPursuer_evader_dominance hvE hlt hx
    (fun i ↦ hσP.1 i _ hxE) hspec.1 hspec.2.1.choose_spec).2]

/-- **Multi-Pursuer Game of Final Location Value and `ε`-Nash Equilibrium**:
Upper and Lower Values both equal `multiFinalLocationMinValue` over `ℐ`, and for `ε > 0` the
decentralized strategies with `straightLineWait xE₀ xStar t₀ vEMax` (`xStar ∈ argmin_{ℐ} ϕ`) form
a constrained `(1 + |ι|)`-player `ε`-Nash equilibrium. -/
theorem corollary_multi_pursuer_game_of_final_location [ProperSpace E]
    [Finite ι] [Nonempty ι] [DecidableEq ι] {vEMax t₀ : ℝ} {vPMax : ι → ℝ}
    (hvE : 0 ≤ vEMax) (hlt : ∀ i : ι, vEMax < vPMax i) (xE₀ : E) (xP₀ : ι → E)
    {ϕ : E → ℝ} (hϕ : Continuous ϕ) {S_P : Set (ι → (ℝ → E) → (ℝ → E))}
    (hS_sub : admTeamCausalPursuitStrategies xE₀ xP₀ t₀ vEMax vPMax ⊆ S_P)
    (hS_sup : S_P ⊆ admTeamPursuitStrategies xE₀ xP₀ t₀ vEMax vPMax) :
    lowerValueMultiGame S_P (admEvaderCurves xE₀ t₀ vEMax) t₀ ϕ =
      (multiFinalLocationMinValue vEMax vPMax xE₀ xP₀ ϕ : EReal) ∧
    upperValueMultiGame S_P (admEvaderCurves xE₀ t₀ vEMax) t₀ ϕ =
      (multiFinalLocationMinValue vEMax vPMax xE₀ xP₀ ϕ : EReal) ∧
    ∀ ε > 0, ∃ xStar ∈ multiFinalLocationMinimizers vEMax vPMax xE₀ xP₀ ϕ, ∃ δ > 0,
      let σP := fun i ↦ decentralizedMultiPursuitStrategy vEMax (vPMax i) t₀ δ xE₀ (xP₀ i)
      let xE := straightLineWait xE₀ xStar t₀ vEMax
      (∀ causal : Bool, GameTheory.IsEpsNashEquilibriumOn
        (multiGameStrategySets xE₀ xP₀ t₀ vEMax vPMax causal)
        (multiGameUtilities t₀ ϕ) ε (multiGameProfile σP xE)) ∧
      multiFinalLocationPayoff t₀ ϕ σP xE = multiFinalLocationMinValue vEMax vPMax xE₀ xP₀ ϕ := by
  let S_E := admEvaderCurves xE₀ t₀ vEMax
  let φStar := multiFinalLocationMinValue vEMax vPMax xE₀ xP₀ ϕ
  obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ :=
    exists_mem_multiFinalLocationMinimizers hvE hlt xE₀ xP₀ hϕ.continuousOn
  have hupper_le : upperValueMultiGame S_P S_E t₀ ϕ ≤ (φStar : EReal) :=
    (iInf_le _ ⟨_, isSimpleMotionCurve_straightLineWait xE₀ xStar t₀ hvE⟩).trans (iSup_le fun σP ↦
      by rw [multiFinalLocationPayoff_evader_target hvE hlt hxStar_mem ϕ (hS_sup σP.2),
        hxStar_eq])
  have heps_lower (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ xE ∈ S_E, φStar - ε < multiFinalLocationPayoff
      t₀ ϕ (fun i ↦ decentralizedMultiPursuitStrategy vEMax (vPMax i) t₀ δ xE₀ (xP₀ i)) xE :=
    let ⟨δ, hδ, hcap⟩ := decentralized_team_capture_mem_open hvE hlt xE₀ xP₀
      (isOpen_lt continuous_const hϕ) fun x hx ↦
        show φStar - ε < ϕ x by linarith [multiFinalLocationMinValue_le hϕ.continuousOn hx]
    ⟨δ, hδ, fun xE hxE ↦ let ⟨_, h2, _, _, _, hU⟩ := hcap xE hxE; hU _ ⟨h2, le_rfl⟩⟩
  have hlower_ge : (φStar : EReal) ≤ lowerValueMultiGame S_P S_E t₀ ϕ := by
    have heps (ε : ℝ) (hε : 0 < ε) : ((φStar - ε : ℝ) : EReal) ≤
        lowerValueMultiGame S_P S_E t₀ ϕ := let ⟨δ, hδ, hpay⟩ := heps_lower ε hε
      (le_iInf fun xE : S_E ↦ EReal.coe_le_coe_iff.mpr (hpay xE.1 xE.2).le).trans (le_iSup
        (fun σ : S_P ↦ ⨅ xE : S_E, (multiFinalLocationPayoff t₀ ϕ σ.1 xE.1 : EReal))
        ⟨_, hS_sub (decentralizedMultiPursuitStrategy_team_mem_admTeamCausal t₀ hvE hlt hδ xE₀
          xP₀)⟩)
    cases hV : lowerValueMultiGame S_P S_E t₀ ϕ with
    | bot => exact absurd (le_bot_iff.mp (hV ▸ heps 1 one_pos)) (EReal.coe_ne_bot _)
    | top => exact le_top
    | coe v => exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ by
        have h1 := heps ε hε; rw [hV, EReal.coe_le_coe_iff] at h1; linarith)
  refine ⟨le_antisymm ((iSup_iInf_le_iInf_iSup _).trans hupper_le) hlower_ge,
    le_antisymm hupper_le (hlower_ge.trans (iSup_iInf_le_iInf_iSup _)), fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hpay_gt⟩ := heps_lower ε hε
  refine ⟨xStar, ⟨hxStar_mem, hxStar_eq⟩, δ, hδ, ?_⟩; intro σP xE
  have hσP_team :=
    (decentralizedMultiPursuitStrategy_team_mem_admTeamCausal t₀ hvE hlt hδ xE₀ xP₀).1
  have hpay_eq : multiFinalLocationPayoff t₀ ϕ σP xE = φStar := by
    rw [multiFinalLocationPayoff_evader_target hvE hlt hxStar_mem ϕ hσP_team, hxStar_eq]
  refine ⟨fun causal ↦ ⟨fun p ↦ ?_, fun p y hy ↦ ?_⟩, hpay_eq⟩
  · rcases p with _ | i
    · exact isSimpleMotionCurve_straightLineWait xE₀ xStar t₀ hvE
    · have hc :=
        decentralizedMultiPursuitStrategy_mem_admSpeedCausal t₀ hvE (hlt i) hδ xE₀ (xP₀ i)
      cases causal <;> [exact hc.1; exact hc]
  · rcases p with _ | i
    · rw [show Function.update (multiGameProfile σP xE) none y = multiGameProfile σP y from by
        ext q; cases q <;> rfl]
      dsimp only [multiGameUtilities, multiGameProfile]; linarith [hpay_gt y hy]
    · let y' : (ℝ → E) → (ℝ → E) := y
      have hupd : Function.update (multiGameProfile σP xE) (some i) y =
          multiGameProfile (Function.update σP i y') xE := by
        ext q; rcases q with _ | j; · rfl
        rcases eq_or_ne j i with rfl | hji <;>
          change Function.update (multiGameProfile σP xE) (some _) y (some _) =
            Function.update σP _ y' _
        · rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h ↦ hji (Option.some.inj h)), Function.update_of_ne hji]
          rfl
      have hy_adm : y' ∈ admSpeedPursuitStrategies xE₀ (xP₀ i) t₀ vEMax (vPMax i) := by
        cases causal <;> [exact hy; exact hy.1]
      have hteam_upd :
          Function.update σP i y' ∈ admTeamPursuitStrategies xE₀ xP₀ t₀ vEMax vPMax :=
        ⟨fun j z hz ↦ if hji : j = i then by
            subst hji; rw [Function.update_self]; exact (hy_adm z hz).1
          else by rw [Function.update_of_ne hji]; exact hσP_team.1 j z hz,
         fun z hz ↦ let ⟨t, ht, hc⟩ := (hy_adm z hz).2
          ⟨i, t, ht, by rw [Function.update_self]; exact hc⟩⟩
      dsimp only [multiGameUtilities]; rw [hupd]; dsimp only [multiGameProfile]
      rw [multiFinalLocationPayoff_evader_target hvE hlt hxStar_mem ϕ hteam_upd, hpay_eq,
        hxStar_eq]; linarith
end MultiFinalLocationGame

section MultiTargetGuarding

/-- Evader wins multi-pursuer Generalized Target Guarding (ties go to the evader). -/
def EvaderWinsMultiTargetGuarding {E ι : Type*} (T : Set E) (t₀ : ℝ) (xE : ℝ → E)
    (xP : ι → ℝ → E) : Prop :=
  ∃ t ∈ Ici t₀, xE t ∈ T ∧ ∀ i : ι, ∀ s ∈ Ico t₀ t, xP i s ≠ xE s
@[simp, grind =]
theorem evaderWinsMultiTargetGuarding_iff {E ι : Type*} (T : Set E) (t₀ : ℝ) (xE : ℝ → E)
    (xP : ι → ℝ → E) : EvaderWinsMultiTargetGuarding T t₀ xE xP ↔
      ∃ t ≥ t₀, xE t ∈ T ∧ ∀ i : ι, ∀ s, t₀ ≤ s ∧ s < t → xP i s ≠ xE s := Iff.rfl

/-- Pursuer team wins multi-pursuer Generalized Target Guarding. -/
def PursuerWinsMultiTargetGuarding {E ι : Type*} (T : Set E) (t₀ : ℝ) (xE : ℝ → E)
    (xP : ι → ℝ → E) : Prop :=
  ∃ tCapture ∈ Ici t₀, (∃ i : ι, xP i tCapture = xE tCapture) ∧ ∀ t ∈ Icc t₀ tCapture, xE t ∉ T
@[simp, grind =]
theorem pursuerWinsMultiTargetGuarding_iff {E ι : Type*} (T : Set E) (t₀ : ℝ) (xE : ℝ → E)
    (xP : ι → ℝ → E) : PursuerWinsMultiTargetGuarding T t₀ xE xP ↔
      ∃ tCapture ≥ t₀, (∃ i : ι, xP i tCapture = xE tCapture) ∧
        ∀ t, t₀ ≤ t ∧ t ≤ tCapture → xE t ∉ T := Iff.rfl

theorem not_evaderWinsMultiTargetGuarding_of_pursuerWins {E ι : Type*} {T : Set E} {t₀ : ℝ}
    {xE : ℝ → E} {xP : ι → ℝ → E} (hp : PursuerWinsMultiTargetGuarding T t₀ xE xP) :
    ¬ EvaderWinsMultiTargetGuarding T t₀ xE xP := by
  rintro ⟨t, ht, hxT, hno⟩; obtain ⟨tCap, htCap, ⟨i, hcap⟩, hout⟩ := hp
  rcases le_or_gt t tCap with hle | hlt; · exact hout t ⟨ht, hle⟩ hxT
  exact hno i tCap ⟨htCap, hlt⟩ hcap

theorem evader_wins_multi_target_guarding_of_mem_inter {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nonempty ι] {T : Set E} {vEMax t₀ : ℝ} {vPMax : ι → ℝ}
    (hvE : 0 ≤ vEMax) (hlt : ∀ i : ι, vEMax < vPMax i) {xE₀ xStar : E} {xP₀ : ι → E}
    (hxI : xStar ∈ multiPursuerApIntersection vEMax vPMax xE₀ xP₀) (hxT : xStar ∈ T)
    {xP : ι → ℝ → E} (hxP : ∀ i : ι, IsSimpleMotionCurve (xP₀ i) t₀ (vPMax i) (xP i)) :
    EvaderWinsMultiTargetGuarding T t₀ (straightLineWait xE₀ xStar t₀ vEMax) xP := by
  rcases hvE.eq_or_lt with rfl | hvE_pos
  · have hxi₀ := mem_multiPursuerApIntersection_iff.mp hxI (Classical.arbitrary ι)
    rw [zero_div, mem_apDisk_iff_norm_le le_rfl zero_lt_one, zero_mul, norm_le_zero_iff,
      sub_eq_zero] at hxi₀
    exact ⟨t₀, le_rfl, by rw [straightLineWait_init _ _ _ le_rfl, ← hxi₀]; exact hxT,
      fun _ _ hs ↦ absurd hs.2 (not_lt.mpr hs.1)⟩
  · refine ⟨t₀ + ‖xStar - xE₀‖ / vEMax, le_add_of_nonneg_right (by positivity),
      by rw [straightLineWait_at_arrival _ _ hvE_pos]; exact hxT, fun i s hs hcap ↦ ?_⟩
    linarith [(multiPursuer_evader_dominance hvE hlt hxI hxP hs.1 hcap).1 hvE_pos, hs.2]

/-- **Multi-Pursuer Target Guarding**:
for closed `T`, decentralized `δ`-strategies and admissible teams win iff `Disjoint ℐ T`. -/
theorem corollary_multi_pursuer_target_guarding {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [Finite ι] [Nonempty ι]
    {T : Set E} (hT : IsClosed T) {vEMax t₀ : ℝ} {vPMax : ι → ℝ} (hvE : 0 ≤ vEMax)
    (hlt : ∀ i : ι, vEMax < vPMax i) (xE₀ : E) (xP₀ : ι → E) :
    ((∃ δ > 0, ∀ xE : ℝ → E, IsSimpleMotionCurve xE₀ t₀ vEMax xE →
        PursuerWinsMultiTargetGuarding T t₀ xE
          (fun i ↦ decentralizedMultiPursuitStrategy vEMax (vPMax i) t₀ δ xE₀ (xP₀ i) xE)) ↔
      Disjoint (multiPursuerApIntersection vEMax vPMax xE₀ xP₀) T) ∧
    ((∃ σP : ι → (ℝ → E) → (ℝ → E),
        (∀ i : ι, ∀ xE, IsSimpleMotionCurve xE₀ t₀ vEMax xE →
          IsSimpleMotionCurve (xP₀ i) t₀ (vPMax i) (σP i xE)) ∧
        ∀ xE, IsSimpleMotionCurve xE₀ t₀ vEMax xE →
          PursuerWinsMultiTargetGuarding T t₀ xE (fun i ↦ σP i xE)) ↔
      Disjoint (multiPursuerApIntersection vEMax vPMax xE₀ xP₀) T) := by
  have hdec (hd : Disjoint (multiPursuerApIntersection vEMax vPMax xE₀ xP₀) T) :
      ∃ δ > 0, ∀ xE : ℝ → E, IsSimpleMotionCurve xE₀ t₀ vEMax xE →
        PursuerWinsMultiTargetGuarding T t₀ xE
          (fun i ↦ decentralizedMultiPursuitStrategy vEMax (vPMax i) t₀ δ xE₀ (xP₀ i) xE) :=
    let ⟨δ, hδ, hcap⟩ := decentralized_team_capture_mem_open hvE hlt xE₀ xP₀
      hT.isOpen_compl hd.subset_compl_right
    ⟨δ, hδ, fun xE hxE ↦ let ⟨_, h2, h3, _, _, hU⟩ := hcap xE hxE; ⟨_, h2, h3, hU⟩⟩
  have hdisj (σP : ι → (ℝ → E) → (ℝ → E)) (hsm : ∀ i : ι, ∀ xE, IsSimpleMotionCurve xE₀ t₀ vEMax
      xE → IsSimpleMotionCurve (xP₀ i) t₀ (vPMax i) (σP i xE)) (hwin : ∀ xE, IsSimpleMotionCurve
      xE₀ t₀ vEMax xE → PursuerWinsMultiTargetGuarding T t₀ xE (fun i ↦ σP i xE)) :
      Disjoint (multiPursuerApIntersection vEMax vPMax xE₀ xP₀) T :=
    Set.disjoint_left.mpr fun xStar hxI hxT ↦
      let hxE := isSimpleMotionCurve_straightLineWait xE₀ xStar t₀ hvE
      not_evaderWinsMultiTargetGuarding_of_pursuerWins (hwin _ hxE)
        (evader_wins_multi_target_guarding_of_mem_inter hvE hlt hxI hxT fun i ↦ hsm i _ hxE)
  exact ⟨⟨fun ⟨δ, hδ, hwin⟩ ↦ hdisj _ (fun i _ hxE ↦
      (decentralizedMultiPursuitStrategy_spec hvE (hlt i) hδ xE₀ (xP₀ i) hxE).1) hwin, hdec⟩,
    ⟨fun ⟨σP, hsm, hwin⟩ ↦ hdisj σP hsm hwin, fun hd ↦ let ⟨δ, hδ, hwin⟩ := hdec hd
      ⟨_, fun i _ hxE ↦ (decentralizedMultiPursuitStrategy_spec hvE (hlt i) hδ xE₀ (xP₀ i) hxE).1,
        hwin⟩⟩⟩

/-- **Uncoordinated Heterogeneous Multi-Pursuer Target Guarding**:
for closed `T`, there exists `δ₀ > 0` such that *every* independent choice `δ : ι → ℝ` with
`0 < δ i ≤ δ₀` yields a winning decentralized team strategy iff `Disjoint ℐ T`. -/
theorem corollary_multi_pursuer_target_guarding_decentralized {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] [Finite ι] [Nonempty ι]
    {T : Set E} (hT : IsClosed T) {vEMax t₀ : ℝ} {vPMax : ι → ℝ} (hvE : 0 ≤ vEMax)
    (hlt : ∀ i : ι, vEMax < vPMax i) (xE₀ : E) (xP₀ : ι → E) :
    (∃ δ₀ > 0, ∀ δ : ι → ℝ, (∀ i : ι, 0 < δ i ∧ δ i ≤ δ₀) →
      ∀ xE : ℝ → E, IsSimpleMotionCurve xE₀ t₀ vEMax xE →
        PursuerWinsMultiTargetGuarding T t₀ xE
          (fun i ↦ decentralizedMultiPursuitStrategy vEMax (vPMax i) t₀ (δ i) xE₀ (xP₀ i) xE)) ↔
      Disjoint (multiPursuerApIntersection vEMax vPMax xE₀ xP₀) T := by
  constructor
  · rintro ⟨δ₀, hδ₀, hwin⟩
    exact (corollary_multi_pursuer_target_guarding hT hvE hlt xE₀ xP₀).1.mp
      ⟨δ₀, hδ₀, hwin (fun _ ↦ δ₀) (fun _ ↦ ⟨hδ₀, le_rfl⟩)⟩
  · intro hdisj
    obtain ⟨δ₀, hδ₀, hcap⟩ := decentralized_team_capture_mem_open_hetero hvE hlt xE₀ xP₀
      hT.isOpen_compl hdisj.subset_compl_right
    exact ⟨δ₀, hδ₀, fun δ hδ xE hxE ↦
      let ⟨_, h2, h3, _, _, hU⟩ := hcap δ hδ xE hxE; ⟨_, h2, h3, hU⟩⟩
end MultiTargetGuarding

/-! ### 5. Erratum Witness for Corollary 6 (Value is Minimum, Not Maximum) -/

section MultiPursuerErratum

private lemma mem_twoPursuer_inter_y (y : ℝ) (hy : y ^ 2 = 1) :
    (!₂[0, y] : EuclideanSpace ℝ (Fin 2)) ∈ multiPursuerApIntersection (1 / 2) ![1, 1]
      (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ![!₂[-2, 0], !₂[2, 0]] := by
  rw [mem_multiPursuerApIntersection_iff]; intro i
  rw [show (1 / 2 : ℝ) / (![1, 1] : Fin 2 → ℝ) i = 1 / 2 by fin_cases i <;> norm_num,
    mem_apDisk_iff_norm_le (by norm_num) (by norm_num),
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)), mul_pow]
  have hdiff (c : ℝ) : ‖(!₂[0, y] - !₂[c, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = c ^ 2 + 1 := by
    rw [show (!₂[0, y] - !₂[c, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[-c, y] by
        ext k; fin_cases k <;> norm_num, EuclideanSpace.norm_eq, Real.sq_sqrt
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]; linarith
  have hP : ‖(!₂[0, y] - (![!₂[-2, 0], !₂[2, 0]] : Fin 2 → _) i :
      EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 5 := by
    fin_cases i <;>
      [change ‖(!₂[0, y] - !₂[-2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 5;
       change ‖(!₂[0, y] - !₂[2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 5] <;>
      rw [hdiff] <;> norm_num
  rw [hdiff 0, hP]; norm_num

/-- **Erratum Witness for Multi-Pursuer Game Value**:
for unit-speed pursuers at `(-2, 0)` and `(2, 0)`, evader at `(0, 0)` with speed `1 / 2`, and
`ϕ(x) = x₁`, `(0, -1)` and `(0, 1)` lie in `ℐ`, giving `min_{ℐ} ϕ ≤ -1 < 1 ≤ sup_{ℐ} ϕ`,
and `straightLineWait (0, 0) (0, -1) 0 (1 / 2)` enforces payoff `-1 < 1 ≤ sup_{ℐ} ϕ`. -/
theorem erratum_multi_pursuer_value_min_not_max :
    let vEMax : ℝ := 1 / 2; let vPMax : Fin 2 → ℝ := ![1, 1]
    let xE₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let xP₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[-2, 0], !₂[2, 0]]
    let ϕ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1
    let ℐ := multiPursuerApIntersection vEMax vPMax xE₀ xP₀
    let xMin : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
    let xMax : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let xEStar : ℝ → EuclideanSpace ℝ (Fin 2) := straightLineWait xE₀ xMin 0 vEMax
    xMin ∈ ℐ ∧ xMax ∈ ℐ ∧ multiFinalLocationMinValue vEMax vPMax xE₀ xP₀ ϕ ≤ -1 ∧
      (1 : ℝ) ≤ multiFinalLocationMaxValue vEMax vPMax xE₀ xP₀ ϕ ∧
      (lowerValueMultiGame (admTeamPursuitStrategies xE₀ xP₀ 0 vEMax vPMax)
          (admEvaderCurves xE₀ 0 vEMax) 0 ϕ =
        (multiFinalLocationMinValue vEMax vPMax xE₀ xP₀ ϕ : EReal) ∧
      upperValueMultiGame (admTeamPursuitStrategies xE₀ xP₀ 0 vEMax vPMax)
          (admEvaderCurves xE₀ 0 vEMax) 0 ϕ =
        (multiFinalLocationMinValue vEMax vPMax xE₀ xP₀ ϕ : EReal)) ∧
      (∀ xP : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ i : Fin 2, IsSimpleMotionCurve (xP₀ i) 0 (vPMax i) (xP i)) →
        (∃ i : Fin 2, ∃ t ∈ Ici (0 : ℝ), xP i t = xEStar t) →
        ϕ (xEStar (firstTeamCaptureTime 0 xEStar xP)) = -1 ∧
          ϕ (xEStar (firstTeamCaptureTime 0 xEStar xP)) <
            multiFinalLocationMaxValue vEMax vPMax xE₀ xP₀ ϕ) := by
  intro vEMax vPMax xE₀ xP₀ ϕ ℐ xMin xMax xEStar
  have hvE : 0 ≤ vEMax := by norm_num [vEMax]
  have hlt (i : Fin 2) : vEMax < vPMax i := by fin_cases i <;> norm_num [vEMax, vPMax]
  have hxMin : xMin ∈ ℐ := mem_twoPursuer_inter_y (-1) (by norm_num)
  have hxMax : xMax ∈ ℐ := mem_twoPursuer_inter_y 1 (by norm_num)
  have hϕ : Continuous ϕ := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hmax : (1 : ℝ) ≤ multiFinalLocationMaxValue vEMax vPMax xE₀ xP₀ ϕ :=
    (by simp [ϕ, xMax] : (1 : ℝ) = ϕ xMax).trans_le
      (le_multiFinalLocationMaxValue hϕ.continuousOn hxMax)
  have hval := corollary_multi_pursuer_game_of_final_location hvE hlt xE₀ xP₀ hϕ
    (admTeamCausalPursuitStrategies_subset xE₀ xP₀ 0 vEMax vPMax) Subset.rfl
  refine ⟨hxMin, hxMax, (multiFinalLocationMinValue_le hϕ.continuousOn hxMin).trans_eq
    (by simp [ϕ, xMin]), hmax, ⟨hval.1, hval.2.1⟩, fun xP hxP hcap ↦ ?_⟩
  have hspec := firstTeamCaptureTime_spec
    (isSimpleMotionCurve_straightLineWait _ _ _ hvE).continuousOn
    (fun i ↦ (hxP i).continuousOn) hcap
  have hxE_eq : xEStar (firstTeamCaptureTime 0 xEStar xP) = xMin :=
    (multiPursuer_evader_dominance hvE hlt hxMin hxP hspec.1 hspec.2.1.choose_spec).2
  have hpay : ϕ (xEStar (firstTeamCaptureTime 0 xEStar xP)) = -1 := by rw [hxE_eq]; simp [ϕ, xMin]
  exact ⟨hpay, by linarith⟩
end MultiPursuerErratum

end Papers.arxiv_2111_09205

end
