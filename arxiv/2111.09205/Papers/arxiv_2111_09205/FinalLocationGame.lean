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
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2111_09205.PursuitCorollaries

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact

/-!
# Game of Final Location, Evader Dominance, Epsilon-Nash Equilibrium, and Game Value

This module formalizes the Game of Final Location results from Section 3 of `arXiv:2111.09205`
(`Sections/Implications.tex`) on any real Hilbert space `E` (with `[ProperSpace E]` where
compactness of the Apollonius disk is used):

1. **Unified Pursuit Existence, Uniqueness, and Non-Anticipativity**:
   `theorem_pursuer_strategy_all` unites Theorem 1 with the `ν = 0` and `xE₀ = xP₀` base cases;
   `IsClosedLoopPursuitSol.eqOn_Icc` and `IsClosedLoopPursuitSol.eqOn_Icc_of_stay` establish
   uniqueness and non-anticipativity (causality) across agreeing evader prefixes;
   `pursuitStrategyOfDelta` packages the canonical causal Theorem 1 strategy.
2. **Evader Dominance on the Initial Apollonius Disk**:
   `evader_dominance_apDisk` and `evader_dominance_interior_apDisk` show that for any point
   `xStar ∈ apDisk ν xE₀ xP₀`, the straight-line-then-wait trajectory `straightLineWait xE₀ xStar
   t₀ ν` guarantees that no `1`-simple-motion pursuer captures strictly before reaching `xStar`, and
   any capture occurs at `xStar` itself.
3. **Game of Final Location, Epsilon-Nash Equilibria, and Game Value**:
   For a continuous value field `ϕ : E → ℝ`, `finalLocationMinValue` (`ϕ^*`) and
   `finalLocationMinimizers` (`X^*`) exist and are nonempty on proper spaces.
   `corollary_eps_nash_equilibrium` establishes `(pursuitStrategyOfDelta, straightLineWait)` as a
   constrained `ε`-Nash equilibrium (`GameTheory.IsEpsNashEquilibriumOn`) for every `ε > 0`;
   `corollary_game_of_final_location_value` proves `lowerValueGame = upperValueGame = (ϕ^* :
   EReal)`; and `corollary_game_of_distance_to_target` specializes both results to the distance
   field `targetDistanceField T x = Metric.infDist x T` of a nonempty target set `T`.

## Main declarations

* `Papers.arxiv_2111_09205.theorem_pursuer_strategy_all`
* `Papers.arxiv_2111_09205.IsClosedLoopPursuitSol.eqOn_Icc`,
  `Papers.arxiv_2111_09205.IsClosedLoopPursuitSol.eqOn_Icc_of_stay`
* `Papers.arxiv_2111_09205.firstCaptureTime`,
  `Papers.arxiv_2111_09205.pursuitStrategyOfDelta`,
  `Papers.arxiv_2111_09205.pursuitStrategyOfDelta_causal`
* `Papers.arxiv_2111_09205.evader_dominance_apDisk`,
  `Papers.arxiv_2111_09205.evader_dominance_interior_apDisk`
* `Papers.arxiv_2111_09205.finalLocationMinValue`,
  `Papers.arxiv_2111_09205.finalLocationMinimizers`
* `Papers.arxiv_2111_09205.corollary_eps_nash_equilibrium`,
  `Papers.arxiv_2111_09205.corollary_game_of_final_location_value`,
  `Papers.arxiv_2111_09205.targetDistanceField`,
  `Papers.arxiv_2111_09205.corollary_game_of_distance_to_target`

## Source correspondence

* `Sections/Implications.tex`: Definition (Game of Final Location),
  Corollary 3 (``), Corollary 4 (``), and Game of
  Distance to Target.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2111_09205

/-! ### 1. Unified Pursuit Strategy Existence, Uniqueness, and Non-Anticipativity -/

section FirstCaptureDefs

/-- Earliest capture time `inf {t ≥ t₀ | xP t = xE t}` for trajectories `(xE, xP)`. -/
def firstCaptureTime {E : Type*} (t₀ : ℝ) (xE xP : ℝ → E) : ℝ :=
  sInf {t ∈ Ici t₀ | xP t = xE t}

theorem firstCaptureTime_def {E : Type*} (t₀ : ℝ) (xE xP : ℝ → E) :
    firstCaptureTime t₀ xE xP = sInf {t ∈ Ici t₀ | xP t = xE t} :=
  rfl

/-- Along continuous trajectories `xE, xP` on `[t₀, ∞)` that eventually meet, `firstCaptureTime`
lies in `[t₀, ∞)`, attains `xP t_f = xE t_f`, minimizes capture time, and stays distinct on
`[t₀, t_f)`. -/
theorem firstCaptureTime_spec {E : Type*} [NormedAddCommGroup E] {t₀ : ℝ} {xE xP : ℝ → E}
    (hxE : ContinuousOn xE (Ici t₀)) (hxP : ContinuousOn xP (Ici t₀))
    (hcap : ∃ t ∈ Ici t₀, xP t = xE t) :
    let t_f := firstCaptureTime t₀ xE xP
    t₀ ≤ t_f ∧ xP t_f = xE t_f ∧ (∀ t ∈ Ici t₀, xP t = xE t → t_f ≤ t) ∧
      ∀ t ∈ Ico t₀ t_f, xP t ≠ xE t := by
  intro t_f
  let S : Set ℝ := {t ∈ Ici t₀ | xP t = xE t}
  have hS_ne : S.Nonempty := hcap
  have hS_bdd : BddBelow S := ⟨t₀, fun _ ht ↦ ht.1⟩
  let f : ↥(Ici t₀) → E := fun t ↦ xP t.1 - xE t.1
  have hf_cont : Continuous f := (hxP.sub hxE).domRestrict
  have hcl_sub : IsClosed (f ⁻¹' {0}) := isClosed_singleton.preimage hf_cont
  have hcl_img : IsClosed (Subtype.val '' (f ⁻¹' {0})) :=
    isClosed_Ici.isClosedEmbedding_subtypeVal.isClosedMap _ hcl_sub
  have hset : S = Subtype.val '' (f ⁻¹' {0}) := by
    ext t
    constructor
    · intro ht
      exact ⟨⟨t, ht.1⟩, by simpa [f, sub_eq_zero] using ht.2, rfl⟩
    · rintro ⟨⟨u, hu⟩, hfu, rfl⟩
      exact ⟨hu, sub_eq_zero.mp (by simpa [f] using hfu)⟩
  have hS_closed : IsClosed S := hset ▸ hcl_img
  have hmem : t_f ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  refine ⟨hmem.1, hmem.2, fun t ht htx ↦ csInf_le hS_bdd ⟨ht, htx⟩, fun t ht heq ↦ ?_⟩
  have hle : t_f ≤ t := csInf_le hS_bdd ⟨ht.1, heq⟩
  linarith [ht.2]

end FirstCaptureDefs

section PursuitStrategyAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Unified pursuit strategy theorem** (combining Theorem 1 with the `ν = 0` and `xE₀ = xP₀`
base cases): for all `0 ≤ ν < 1`, `δ > 0`, and `xE₀ xP₀ : E`, every `ν`-simple-motion evader curve
admits a closed-loop pursuit trajectory staying stationary after capture while keeping
`apDisk ν (xE t) (xP t) ⊆ interior (captureDisk ν xE₀ xP₀ δ)` throughout `[t₀, tCapture]`. -/
theorem theorem_pursuer_strategy_all [CompleteSpace E] {ν t₀ δ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hδ : 0 < δ) {xE₀ xP₀ : E} {xE : ℝ → E} (hxE : IsSimpleMotionCurve xE₀ t₀ ν xE) :
    ∃ tCapture : ℝ, ∃ xP : ℝ → E,
      IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture ∧
      (∀ t, tCapture ≤ t → xP t = xP tCapture) ∧
      (∀ t ∈ Icc t₀ tCapture, apDisk ν (xE t) (xP t) ⊆ interior (captureDisk ν xE₀ xP₀ δ)) ∧
      ∀ t ∈ Icc t₀ tCapture, xE t ∈ interior (captureDisk ν xE₀ xP₀ δ) := by
  rcases eq_or_ne xE₀ xP₀ with rfl | hne
  · obtain ⟨hsol, hinv⟩ := pursuit_strategy_init_capture hν₀ hν₁ hδ hxE
    exact ⟨t₀, fun _ ↦ xE₀, hsol, fun _ _ ↦ rfl, hinv,
      fun t ht ↦ hinv t ht (evader_mem_apDisk hν₀ hν₁ (xE t) xE₀)⟩
  rcases hν₀.eq_or_lt with rfl | hν_pos
  · obtain ⟨hsol, hinv⟩ := pursuit_strategy_zero_speed hδ (xP₀ := xP₀) hxE
    refine ⟨t₀ + ‖xE₀ - xP₀‖, straightLineWait xP₀ xE₀ t₀ 1, hsol, fun t ht ↦ ?_, hinv,
      fun t ht ↦ hinv t ht (evader_mem_apDisk le_rfl hν₁ (xE t) _)⟩
    rw [straightLineWait_of_ge xP₀ zero_lt_one (by rw [div_one]; exact ht),
      straightLineWait_of_ge xP₀ zero_lt_one (by rw [div_one])]
  · obtain ⟨tCapture, xP, hsol, hstay, hinv, _, _⟩ :=
      theorem_pursuer_strategy hν_pos hν₁ hδ hne hxE
    exact ⟨tCapture, xP, hsol, hstay, hinv,
      fun t ht ↦ hinv t ht (evader_mem_apDisk hν₀ hν₁ (xE t) (xP t))⟩

private lemma isLocalForwardODESol_aug_of_pursuit {ν t₀ δ T : ℝ} {xE₀ xP₀ : E} {xE xP : ℝ → E}
    {tCapture : ℝ} (hsol : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture)
    (hT0 : 0 ≤ T) (hT : t₀ + T < tCapture) :
    ODE.IsLocalForwardODESol (augField ν t₀ δ xE₀ xP₀ xE) (augDomain ν t₀ δ xE₀ xP₀ xE)
      (0, xP₀) T (fun s ↦ (s, xP (t₀ + s))) := by
  refine ⟨hT0, by simp [hsol.apply_init], fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hmem : t₀ + s ∈ Ico t₀ tCapture := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have heq : clampedEvader t₀ xE s = xE (t₀ + s) := clampedEvader_of_nonneg t₀ xE hs.1
    refine ⟨?_, ?_⟩
    · rw [heq]; exact hsol.ne_of_mem_Ico hmem
    · rw [heq]; exact hsol.zPursuer_ne_zero hmem
  · have hmaps : MapsTo (fun u : ℝ ↦ t₀ + u) (Icc 0 T) (Ico t₀ tCapture) :=
      fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hmem : t₀ + s ∈ Ico t₀ tCapture := hmaps ⟨hs.1, hs.2⟩
    have hxP_d : HasDerivWithinAt (fun u ↦ xP (t₀ + u))
        (pursuitFeedbackLaw ν xE₀ xP₀ δ (xE (t₀ + s)) (xP (t₀ + s))) (Icc 0 T) s := by
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ t₀ + u) 1 (Icc 0 T) s :=
        ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt
      simpa only [Function.comp_def, smul_eq_mul, one_smul] using
        (hsol.hasDerivWithinAt hmem).scomp s hlin hmaps
    have hid_d : HasDerivWithinAt (fun u : ℝ ↦ u) (1 : ℝ) (Icc 0 T) s :=
      (hasDerivAt_id s).hasDerivWithinAt
    have heq : clampedEvader t₀ xE s = xE (t₀ + s) := clampedEvader_of_nonneg t₀ xE hs.1
    change HasDerivWithinAt (fun u ↦ (u, xP (t₀ + u)))
      (1, pursuitFeedbackLaw ν xE₀ xP₀ δ (clampedEvader t₀ xE s) (xP (t₀ + s))) (Icc 0 T) s
    rw [heq]
    exact hid_d.prodMk hxP_d

/-- **Local prefix uniqueness and causality** for closed-loop pursuit solutions: if two evader
simple-motion trajectories `xE₁, xE₂` agree on `[t₀, T]` with `t₀ ≤ T ≤ min tCap₁ tCap₂`, then
any closed-loop pursuit solutions `(xP₁, tCap₁)` and `(xP₂, tCap₂)` agree on `[t₀, T]`. -/
theorem IsClosedLoopPursuitSol.eqOn_Icc {ν t₀ δ T : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {xE₀ xP₀ : E} {xE₁ xE₂ xP₁ xP₂ : ℝ → E} {tCap₁ tCap₂ : ℝ}
    (hxE₁ : IsSimpleMotionCurve xE₀ t₀ ν xE₁)
    (h₁ : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE₁ xP₁ tCap₁)
    (h₂ : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE₂ xP₂ tCap₂)
    (ht₀ : t₀ ≤ T) (hT₁ : T ≤ tCap₁) (hT₂ : T ≤ tCap₂) (heq : EqOn xE₁ xE₂ (Icc t₀ T)) :
    EqOn xP₁ xP₂ (Icc t₀ T) := by
  rcases ht₀.eq_or_lt with ht_eq | ht_lt
  · intro t ht
    have hteq : t = t₀ := le_antisymm (ht.2.trans_eq ht_eq.symm) ht.1
    rw [hteq, h₁.apply_init, h₂.apply_init]
  have hico : EqOn xP₁ xP₂ (Ico t₀ T) := by
    intro t ht
    let s : ℝ := t - t₀
    have hs0 : 0 ≤ s := sub_nonneg.mpr ht.1
    have hst₁ : t₀ + s < tCap₁ := by dsimp [s]; linarith [ht.2, hT₁]
    have hst₂ : t₀ + s < tCap₂ := by dsimp [s]; linarith [ht.2, hT₂]
    have hq₁ := isLocalForwardODESol_aug_of_pursuit h₁ hs0 hst₁
    have hq₂_raw := isLocalForwardODESol_aug_of_pursuit h₂ hs0 hst₂
    have hclamped : ∀ u ∈ Icc 0 s, clampedEvader t₀ xE₂ u = clampedEvader t₀ xE₁ u := by
      intro u hu
      rw [clampedEvader_of_nonneg t₀ xE₂ hu.1, clampedEvader_of_nonneg t₀ xE₁ hu.1]
      exact (heq ⟨by linarith [hu.1], by dsimp [s] at hu; linarith [hu.2, ht.2]⟩).symm
    have hq₂ : ODE.IsLocalForwardODESol (augField ν t₀ δ xE₀ xP₀ xE₁)
        (augDomain ν t₀ δ xE₀ xP₀ xE₁) (0, xP₀) s (fun u ↦ (u, xP₂ (t₀ + u))) := by
      refine ⟨hq₂_raw.nonneg, hq₂_raw.apply_zero, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · have hmem := hq₂_raw.mem_domain hu
        exact ⟨by rw [← hclamped u hu]; exact hmem.1,
          by rw [← hclamped u hu]; exact hmem.2⟩
      · have hd := hq₂_raw.hasDerivWithinAt hu
        change HasDerivWithinAt (fun w ↦ (w, xP₂ (t₀ + w)))
          (1, pursuitFeedbackLaw ν xE₀ xP₀ δ (clampedEvader t₀ xE₂ u) (xP₂ (t₀ + u))) (Icc 0 s) u
          at hd
        rwa [hclamped u hu] at hd
    have hsame := ODE.eqOn_Icc_of_locallyLipschitzOn
      (locallyLipschitzOn_augField hν₀ hν₁ hxE₁) hq₁ hq₂ ⟨hs0, le_rfl⟩
    have hval := congrArg Prod.snd hsame
    simpa [s] using hval
  intro t ht
  rcases ht.2.eq_or_lt with ht_eq | hlt
  · have hsub_nhds : 𝓝[<] T ≤ 𝓝[Ici t₀] T :=
      le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (mem_of_superset (Ico_mem_nhdsLT ht_lt) Ico_subset_Ici_self))
    have hlim₁ : Tendsto xP₁ (𝓝[<] T) (𝓝 (xP₁ T)) :=
      (h₁.continuousOn T ht₀).tendsto.mono_left hsub_nhds
    have hlim₂ : Tendsto xP₂ (𝓝[<] T) (𝓝 (xP₂ T)) :=
      (h₂.continuousOn T ht₀).tendsto.mono_left hsub_nhds
    have hev : xP₁ =ᶠ[𝓝[<] T] xP₂ :=
      Filter.mem_of_superset (Ico_mem_nhdsLT ht_lt) fun _ hu ↦ hico hu
    rw [ht_eq]
    exact tendsto_nhds_unique (hlim₁.congr' hev) hlim₂
  · exact hico ⟨ht.1, hlt⟩

/-- **Global prefix causality and capture-time equality**: when two closed-loop pursuit solutions
both remain stationary after capture and their evader curves agree on `[t₀, T]`, then either both
capture times exceed `T`, or they agree (`tCap₁ = tCap₂ ≤ T`), and in both cases `xP₁ = xP₂` on
`[t₀, T]`. -/
theorem IsClosedLoopPursuitSol.eqOn_Icc_of_stay {ν t₀ δ T : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {xE₀ xP₀ : E} {xE₁ xE₂ xP₁ xP₂ : ℝ → E} {tCap₁ tCap₂ : ℝ}
    (hxE₁ : IsSimpleMotionCurve xE₀ t₀ ν xE₁)
    (h₁ : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE₁ xP₁ tCap₁)
    (h₂ : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE₂ xP₂ tCap₂)
    (hstay₁ : ∀ t, tCap₁ ≤ t → xP₁ t = xP₁ tCap₁)
    (hstay₂ : ∀ t, tCap₂ ≤ t → xP₂ t = xP₂ tCap₂)
    (ht₀ : t₀ ≤ T) (heq : EqOn xE₁ xE₂ (Icc t₀ T)) :
    (tCap₁ ≤ T → tCap₁ = tCap₂) ∧ (tCap₂ ≤ T → tCap₂ = tCap₁) ∧ EqOn xP₁ xP₂ (Icc t₀ T) := by
  let M : ℝ := min tCap₁ tCap₂
  have hM0 : t₀ ≤ M := le_min h₁.le_capture h₂.le_capture
  by_cases hMT : M ≤ T
  · have heqM : EqOn xE₁ xE₂ (Icc t₀ M) := heq.mono (Icc_subset_Icc_right hMT)
    have hpM : EqOn xP₁ xP₂ (Icc t₀ M) :=
      IsClosedLoopPursuitSol.eqOn_Icc hν₀ hν₁ hxE₁ h₁ h₂ hM0 (min_le_left _ _)
        (min_le_right _ _) heqM
    have hcap_eq : tCap₁ = tCap₂ := by
      rcases lt_trichotomy tCap₁ tCap₂ with hlt | heq_c | hgt
      · have hM1 : M = tCap₁ := min_eq_left hlt.le
        have hmem : tCap₁ ∈ Ico t₀ tCap₂ := ⟨h₁.le_capture, hlt⟩
        have hpx := hpM ⟨h₁.le_capture, hM1.ge⟩
        have hex := heqM ⟨h₁.le_capture, hM1.ge⟩
        exact absurd (hpx.symm.trans (h₁.capture.trans hex)) (h₂.ne_of_mem_Ico hmem)
      · exact heq_c
      · have hM2 : M = tCap₂ := min_eq_right hgt.le
        have hmem : tCap₂ ∈ Ico t₀ tCap₁ := ⟨h₂.le_capture, hgt⟩
        have hpx := hpM ⟨h₂.le_capture, hM2.ge⟩
        have hex := heqM ⟨h₂.le_capture, hM2.ge⟩
        exact absurd (hpx.trans (h₂.capture.trans hex.symm)) (h₁.ne_of_mem_Ico hmem)
    refine ⟨fun _ ↦ hcap_eq, fun _ ↦ hcap_eq.symm, fun t ht ↦ ?_⟩
    rcases le_total t tCap₁ with hle | hge
    · exact hpM ⟨ht.1, by rw [show M = tCap₁ from min_eq_left hcap_eq.le]; exact hle⟩
    · rw [hstay₁ t hge, hstay₂ t (hcap_eq ▸ hge), ← hcap_eq]
      exact hpM ⟨h₁.le_capture, by simp [M, hcap_eq]⟩
  · have hltM : T < M := lt_of_not_ge hMT
    have hT₁ : T < tCap₁ := hltM.trans_le (min_le_left _ _)
    have hT₂ : T < tCap₂ := hltM.trans_le (min_le_right _ _)
    exact ⟨fun h ↦ absurd h (not_le.mpr hT₁), fun h ↦ absurd h (not_le.mpr hT₂),
      IsClosedLoopPursuitSol.eqOn_Icc hν₀ hν₁ hxE₁ h₁ h₂ ht₀ hT₁.le hT₂.le heq⟩

/-- For any `IsClosedLoopPursuitSol`, `firstCaptureTime` coincides with `tCapture`. -/
theorem firstCaptureTime_eq_of_isClosedLoopPursuitSol {ν t₀ δ : ℝ} {xE₀ xP₀ : E}
    {xE xP : ℝ → E} {tCapture : ℝ} (hsol : IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture) :
    firstCaptureTime t₀ xE xP = tCapture := by
  let S : Set ℝ := {t ∈ Ici t₀ | xP t = xE t}
  have hne : S.Nonempty := ⟨tCapture, hsol.le_capture, hsol.capture⟩
  refine le_antisymm (csInf_le ⟨t₀, fun _ h ↦ h.1⟩ ⟨hsol.le_capture, hsol.capture⟩)
    (le_csInf hne fun t ht ↦ ?_)
  by_contra hlt
  exact hsol.ne_of_mem_Ico ⟨ht.1, not_le.mp hlt⟩ ht.2

/-- Canonical Theorem 1 feedback strategy `pursuitStrategyOfDelta`: maps any admissible
`ν`-simple-motion evader curve `xE` to its closed-loop pursuit trajectory (and defaults outside the
admissible set to `fun _ ↦ xP₀`). -/
def pursuitStrategyOfDelta [CompleteSpace E] (ν t₀ δ : ℝ) (xE₀ xP₀ : E) (xE : ℝ → E) : ℝ → E :=
  by
    classical
    exact if h : 0 ≤ ν ∧ ν < 1 ∧ 0 < δ ∧ IsSimpleMotionCurve xE₀ t₀ ν xE then
      (theorem_pursuer_strategy_all h.1 h.2.1 h.2.2.1 (xP₀ := xP₀) h.2.2.2).choose_spec.choose
    else fun _ ↦ xP₀

/-- Specification of `pursuitStrategyOfDelta`: for every `ν ∈ [0, 1)`, `δ > 0`, and
`IsSimpleMotionCurve xE₀ t₀ ν xE`, the strategy captures in finite time with invariant capture disk
containment and post-capture stationarity. -/
theorem pursuitStrategyOfDelta_spec [CompleteSpace E] {ν t₀ δ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hδ : 0 < δ) (xE₀ xP₀ : E) {xE : ℝ → E} (hxE : IsSimpleMotionCurve xE₀ t₀ ν xE) :
    let xP := pursuitStrategyOfDelta ν t₀ δ xE₀ xP₀ xE
    let tCapture := firstCaptureTime t₀ xE xP
    IsClosedLoopPursuitSol ν t₀ δ xE₀ xP₀ xE xP tCapture ∧
      (∀ t, tCapture ≤ t → xP t = xP tCapture) ∧
      (∀ t ∈ Icc t₀ tCapture, apDisk ν (xE t) (xP t) ⊆ interior (captureDisk ν xE₀ xP₀ δ)) ∧
      ∀ t ∈ Icc t₀ tCapture, xE t ∈ interior (captureDisk ν xE₀ xP₀ δ) := by
  classical
  have hcond : 0 ≤ ν ∧ ν < 1 ∧ 0 < δ ∧ IsSimpleMotionCurve xE₀ t₀ ν xE := ⟨hν₀, hν₁, hδ, hxE⟩
  let hEx := theorem_pursuer_strategy_all hν₀ hν₁ hδ (xP₀ := xP₀) hxE
  have hxP_eq : pursuitStrategyOfDelta ν t₀ δ xE₀ xP₀ xE = hEx.choose_spec.choose := by
    simp only [pursuitStrategyOfDelta, dite_eq_left hcond]
  have hspec := hEx.choose_spec.choose_spec
  have hcap_eq : firstCaptureTime t₀ xE hEx.choose_spec.choose = hEx.choose :=
    firstCaptureTime_eq_of_isClosedLoopPursuitSol hspec.1
  dsimp only
  rw [hxP_eq, hcap_eq]
  exact hspec

/-- `pursuitStrategyOfDelta` is causal (non-anticipative) across all admissible evader curves. -/
theorem pursuitStrategyOfDelta_causal [CompleteSpace E] {ν t₀ δ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hδ : 0 < δ) (xE₀ xP₀ : E) {xE₁ xE₂ : ℝ → E}
    (hxE₁ : IsSimpleMotionCurve xE₀ t₀ ν xE₁) (hxE₂ : IsSimpleMotionCurve xE₀ t₀ ν xE₂)
    {T : ℝ} (ht₀ : t₀ ≤ T) (heq : EqOn xE₁ xE₂ (Icc t₀ T)) :
    EqOn (pursuitStrategyOfDelta ν t₀ δ xE₀ xP₀ xE₁)
      (pursuitStrategyOfDelta ν t₀ δ xE₀ xP₀ xE₂) (Icc t₀ T) := by
  have h₁ := pursuitStrategyOfDelta_spec hν₀ hν₁ hδ xE₀ xP₀ hxE₁
  have h₂ := pursuitStrategyOfDelta_spec hν₀ hν₁ hδ xE₀ xP₀ hxE₂
  exact (IsClosedLoopPursuitSol.eqOn_Icc_of_stay hν₀ hν₁ hxE₁ h₁.1 h₂.1 h₁.2.1 h₂.2.1
    ht₀ heq).2.2

end PursuitStrategyAPI

/-! ### 2. Evader Dominance on the Initial Apollonius Disk -/

section EvaderDominance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Evader dominance on `apDisk`**: for `0 ≤ ν < 1` and any point `xStar ∈ apDisk ν xE₀ xP₀`,
if the evader follows `xE := straightLineWait xE₀ xStar t₀ ν`, then against *any* `1`-simple-motion
pursuer curve `xP` (`IsSimpleMotionCurve xP₀ t₀ 1 xP`), any capture event `xP t = xE t` (`t ≥ t₀`)
forces `xE t = xStar` (and when `ν > 0`, `t₀ + ‖xStar - xE₀‖ / ν ≤ t`). -/
theorem evader_dominance_apDisk {ν t₀ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {xE₀ xP₀ xStar : E} (hx : xStar ∈ apDisk ν xE₀ xP₀)
    {xP : ℝ → E} (hxP : IsSimpleMotionCurve xP₀ t₀ 1 xP)
    {t : ℝ} (ht : t₀ ≤ t) (hcap : xP t = straightLineWait xE₀ xStar t₀ ν t) :
    (0 < ν → t₀ + ‖xStar - xE₀‖ / ν ≤ t) ∧ straightLineWait xE₀ xStar t₀ ν t = xStar := by
  rcases hν₀.eq_or_lt with rfl | hν_pos
  · have hstar_eq : xStar = xE₀ := by
      rw [mem_apDisk_iff_norm_le le_rfl hν₁, zero_mul, norm_le_zero_iff, sub_eq_zero] at hx
      exact hx
    refine ⟨fun h ↦ absurd h (lt_irrefl 0), ?_⟩
    subst hstar_eq
    simp [straightLineWait_def]
  have hmem_norm : ‖xStar - xE₀‖ ≤ ν * ‖xStar - xP₀‖ :=
    (mem_apDisk_iff_norm_le hν₀ hν₁).mp hx
  have ht_ge : t₀ + ‖xStar - xE₀‖ / ν ≤ t := by
    by_contra hlt
    have hlt' : t < t₀ + ‖xStar - xE₀‖ / ν := not_le.mp hlt
    have hne : xStar ≠ xE₀ := fun h0 ↦ by
      rw [h0, sub_self, norm_zero, zero_div, add_zero] at hlt'
      exact not_lt_of_ge ht hlt'
    have ht_icc : t ∈ Icc t₀ (t₀ + ‖xStar - xE₀‖ / ν) := ⟨ht, hlt'.le⟩
    have hxE_eq := straightLineWait_of_mem_Icc hν_pos hne ht_icc
    let T : ℝ := ‖xStar - xE₀‖ / ν
    have hT_pos : 0 < T := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hν_pos
    let θ : ℝ := (t - t₀) / T
    have hθ_lt : θ < 1 := (div_lt_one hT_pos).mpr (sub_lt_iff_lt_add'.mpr hlt')
    have hrem : xStar - straightLineWait xE₀ xStar t₀ ν t = (1 - θ) • (xStar - xE₀) := by
      rw [hxE_eq]
      change xStar - (xE₀ + θ • (xStar - xE₀)) = (1 - θ) • (xStar - xE₀)
      module
    have hrem_norm : ‖xStar - straightLineWait xE₀ xStar t₀ ν t‖ =
        (1 - θ) * ‖xStar - xE₀‖ := by
      rw [hrem, norm_smul_of_nonneg (sub_nonneg.mpr hθ_lt.le)]
    have hrem_pos : 0 < ‖xStar - straightLineWait xE₀ xStar t₀ ν t‖ := by
      rw [hrem_norm]
      exact mul_pos (sub_pos.mpr hθ_lt) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hstep_norm : θ * ‖xStar - xE₀‖ = ν * (t - t₀) := by
      dsimp [θ, T]
      field_simp [hν_pos.ne', (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).ne']
    have hsum_norm : ‖xStar - xE₀‖ =
        ‖xStar - straightLineWait xE₀ xStar t₀ ν t‖ + ν * (t - t₀) := by
      rw [hrem_norm, ← hstep_norm]
      ring
    have hxP_bound : ‖straightLineWait xE₀ xStar t₀ ν t - xP₀‖ ≤ t - t₀ := by
      have h1 := hxP.norm_sub_le le_rfl ht
      rw [hxP.apply_init, hcap, one_mul, abs_of_nonneg (sub_nonneg.mpr ht)] at h1
      exact h1
    have htri : ‖xStar - xP₀‖ ≤
        ‖xStar - straightLineWait xE₀ xStar t₀ ν t‖ + (t - t₀) := by
      calc ‖xStar - xP₀‖
          ≤ ‖xStar - straightLineWait xE₀ xStar t₀ ν t‖ +
              ‖straightLineWait xE₀ xStar t₀ ν t - xP₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add (le_refl _) hxP_bound
    have hstrict : ν * ‖xStar - xP₀‖ < ‖xStar - xE₀‖ := by
      calc ν * ‖xStar - xP₀‖
          ≤ ν * (‖xStar - straightLineWait xE₀ xStar t₀ ν t‖ + (t - t₀)) :=
            mul_le_mul_of_nonneg_left htri hν₀
        _ = ν * ‖xStar - straightLineWait xE₀ xStar t₀ ν t‖ + ν * (t - t₀) := by ring
        _ < 1 * ‖xStar - straightLineWait xE₀ xStar t₀ ν t‖ + ν * (t - t₀) := by gcongr
        _ = ‖xStar - xE₀‖ := by rw [one_mul, ← hsum_norm]
    exact not_le_of_gt hstrict hmem_norm
  exact ⟨fun _ ↦ ht_ge, straightLineWait_of_ge xE₀ hν_pos ht_ge⟩

/-- **Strict interior evader dominance**: for `xStar ∈ interior (apDisk ν xE₀ xP₀)` (`[Nontrivial
E]`, `0 ≤ ν < 1`), we automatically have `0 < ν` and *every* `1`-simple-motion pursuer reaches
`xStar` strictly after the evader arrives (`t₀ + ‖xStar - xE₀‖ / ν < t`). -/
theorem evader_dominance_interior_apDisk [Nontrivial E] {ν t₀ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {xE₀ xP₀ xStar : E} (hx : xStar ∈ interior (apDisk ν xE₀ xP₀))
    {xP : ℝ → E} (hxP : IsSimpleMotionCurve xP₀ t₀ 1 xP)
    {t : ℝ} (ht : t₀ ≤ t) (hcap : xP t = straightLineWait xE₀ xStar t₀ ν t) :
    0 < ν ∧ t₀ + ‖xStar - xE₀‖ / ν < t ∧ straightLineWait xE₀ xStar t₀ ν t = xStar := by
  have hlt_norm : ‖xStar - xE₀‖ < ν * ‖xStar - xP₀‖ :=
    (mem_interior_apDisk_iff_norm_lt hν₀ hν₁).mp hx
  have hν_pos : 0 < ν := by
    by_contra hle
    have h0 : ν = 0 := le_antisymm (not_lt.mp hle) hν₀
    subst h0
    rw [zero_mul] at hlt_norm
    exact not_lt_of_ge (norm_nonneg _) hlt_norm
  obtain ⟨ht_ge, heq⟩ :=
    evader_dominance_apDisk hν₀ hν₁ (interior_subset hx) hxP ht hcap
  have hxP_bound : ‖xStar - xP₀‖ ≤ t - t₀ := by
    have h1 := hxP.norm_sub_le le_rfl ht
    rw [hxP.apply_init, hcap, heq, one_mul, abs_of_nonneg (sub_nonneg.mpr ht)] at h1
    exact h1
  have hstrict : t₀ + ‖xStar - xE₀‖ / ν < t := by
    have hdiv : ‖xStar - xE₀‖ / ν < ‖xStar - xP₀‖ := (div_lt_iff₀ hν_pos).mpr (by linarith)
    linarith [ht_ge hν_pos]
  exact ⟨hν_pos, hstrict, heq⟩

end EvaderDominance

/-! ### 3. Game of Final Location, Epsilon-Nash Equilibrium, and Game Value -/

section GameDefs

/-- Admissible evader curves `S_E = {xE | IsSimpleMotionCurve xE₀ t₀ ν xE}`. -/
def admEvaderCurves {E : Type*} [NormedAddCommGroup E] (xE₀ : E) (t₀ ν : ℝ) : Set (ℝ → E) :=
  {xE | IsSimpleMotionCurve xE₀ t₀ ν xE}

@[simp, grind =]
theorem mem_admEvaderCurves_iff {E : Type*} [NormedAddCommGroup E] (xE₀ : E) (t₀ ν : ℝ)
    (xE : ℝ → E) :
    xE ∈ admEvaderCurves xE₀ t₀ ν ↔ IsSimpleMotionCurve xE₀ t₀ ν xE :=
  Iff.rfl

/-- Admissible capturing pursuer strategies `S_P`: response maps `σP : (ℝ → E) → (ℝ → E)`
producing a `1`-simple-motion pursuer curve capturing every admissible evader curve in finite
time. -/
def admPursuitStrategies {E : Type*} [NormedAddCommGroup E] (xE₀ xP₀ : E) (t₀ ν : ℝ) :
    Set ((ℝ → E) → (ℝ → E)) :=
  {σP | ∀ xE ∈ admEvaderCurves xE₀ t₀ ν,
    IsSimpleMotionCurve xP₀ t₀ 1 (σP xE) ∧ ∃ t ∈ Ici t₀, σP xE t = xE t}

@[simp, grind =]
theorem mem_admPursuitStrategies_iff {E : Type*} [NormedAddCommGroup E] (xE₀ xP₀ : E)
    (t₀ ν : ℝ) (σP : (ℝ → E) → (ℝ → E)) :
    σP ∈ admPursuitStrategies xE₀ xP₀ t₀ ν ↔
      ∀ xE ∈ admEvaderCurves xE₀ t₀ ν,
        IsSimpleMotionCurve xP₀ t₀ 1 (σP xE) ∧ ∃ t ∈ Ici t₀, σP xE t = xE t :=
  Iff.rfl

/-- Non-anticipative (causal) admissible pursuer strategies: admissible strategies whose
trajectories on `[t₀, T]` depend only on the evader trajectory on `[t₀, T]`. -/
def admCausalPursuitStrategies {E : Type*} [NormedAddCommGroup E] (xE₀ xP₀ : E) (t₀ ν : ℝ) :
    Set ((ℝ → E) → (ℝ → E)) :=
  {σP ∈ admPursuitStrategies xE₀ xP₀ t₀ ν |
    ∀ xE₁ ∈ admEvaderCurves xE₀ t₀ ν, ∀ xE₂ ∈ admEvaderCurves xE₀ t₀ ν, ∀ T ≥ t₀,
      EqOn xE₁ xE₂ (Icc t₀ T) → EqOn (σP xE₁) (σP xE₂) (Icc t₀ T)}

theorem admCausalPursuitStrategies_subset {E : Type*} [NormedAddCommGroup E] (xE₀ xP₀ : E)
    (t₀ ν : ℝ) :
    admCausalPursuitStrategies xE₀ xP₀ t₀ ν ⊆ admPursuitStrategies xE₀ xP₀ t₀ ν :=
  fun _ h ↦ h.1

/-- Terminal payoff `P_P(σP, xE) = ϕ(xE(t_f))` evaluated at the first capture time `t_f`. -/
def finalLocationPayoff {E : Type*} (t₀ : ℝ) (ϕ : E → ℝ) (σP : (ℝ → E) → (ℝ → E))
    (xE : ℝ → E) : ℝ :=
  ϕ (xE (firstCaptureTime t₀ xE (σP xE)))

theorem finalLocationPayoff_def {E : Type*} (t₀ : ℝ) (ϕ : E → ℝ) (σP : (ℝ → E) → (ℝ → E))
    (xE : ℝ → E) :
    finalLocationPayoff t₀ ϕ σP xE = ϕ (xE (firstCaptureTime t₀ xE (σP xE))) :=
  rfl

/-- Strategy space family `(S_P, S_E)` in heterogeneous product form for `GameTheory` (`Fin 2`,
where `0` is the pursuer and `1` is the evader). -/
def finalLocationStrategyTypes (E : Type*) : Fin 2 → Type _
  | 0 => (ℝ → E) → (ℝ → E)
  | 1 => ℝ → E

/-- Admissible strategy subsets for the two-player Game of Final Location. -/
def finalLocationStrategySets {E : Type*} [NormedAddCommGroup E] (xE₀ xP₀ : E) (t₀ ν : ℝ)
    (causal : Bool) : ∀ i : Fin 2, Set (finalLocationStrategyTypes E i)
  | 0 => if causal then admCausalPursuitStrategies xE₀ xP₀ t₀ ν
      else admPursuitStrategies xE₀ xP₀ t₀ ν
  | 1 => admEvaderCurves xE₀ t₀ ν

/-- Two-player zero-sum utilities `u 0 = P_P = ϕ(xE(t_f))`, `u 1 = P_E = -ϕ(xE(t_f))`. -/
def finalLocationUtilities {E : Type*} (t₀ : ℝ) (ϕ : E → ℝ) :
    Fin 2 → (∀ j : Fin 2, finalLocationStrategyTypes E j) → ℝ
  | 0, x => finalLocationPayoff t₀ ϕ (x 0) (x 1)
  | 1, x => -finalLocationPayoff t₀ ϕ (x 0) (x 1)

/-- Two-player strategy profile `(σP, xE)` in `finalLocationStrategyTypes E`. -/
def finalLocationProfile {E : Type*} (σP : (ℝ → E) → (ℝ → E)) (xE : ℝ → E) :
    ∀ j : Fin 2, finalLocationStrategyTypes E j
  | 0 => σP
  | 1 => xE

/-- Upper Value `inf_{xE ∈ S_E} sup_{σP ∈ S_P} P_P(σP, xE)` in `EReal`. -/
def upperValueGame {E : Type*} (S_P : Set ((ℝ → E) → (ℝ → E))) (S_E : Set (ℝ → E))
    (t₀ : ℝ) (ϕ : E → ℝ) : EReal :=
  ⨅ xE : S_E, ⨆ σP : S_P, (finalLocationPayoff t₀ ϕ σP.1 xE.1 : EReal)

/-- Lower Value `sup_{σP ∈ S_P} inf_{xE ∈ S_E} P_P(σP, xE)` in `EReal`. -/
def lowerValueGame {E : Type*} (S_P : Set ((ℝ → E) → (ℝ → E))) (S_E : Set (ℝ → E))
    (t₀ : ℝ) (ϕ : E → ℝ) : EReal :=
  ⨆ σP : S_P, ⨅ xE : S_E, (finalLocationPayoff t₀ ϕ σP.1 xE.1 : EReal)

/-- Value field for the **Game of Distance to Target**: `ϕ(x) = inf_{z ∈ T} dist x z`. -/
def targetDistanceField {E : Type*} [PseudoMetricSpace E] (T : Set E) (x : E) : ℝ :=
  Metric.infDist x T

theorem targetDistanceField_def {E : Type*} [PseudoMetricSpace E] (T : Set E) (x : E) :
    targetDistanceField T x = Metric.infDist x T :=
  rfl

theorem continuous_targetDistanceField {E : Type*} [PseudoMetricSpace E] (T : Set E) :
    Continuous (targetDistanceField T) :=
  Metric.continuous_infDist_pt T

end GameDefs

section FinalLocationGame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minimum value `ϕ^* = min_{x ∈ A(t₀)} ϕ(x)` of a value field `ϕ` over the initial Apollonius
disk `apDisk ν xE₀ xP₀`. -/
def finalLocationMinValue (ν : ℝ) (xE₀ xP₀ : E) (ϕ : E → ℝ) : ℝ :=
  sInf (ϕ '' apDisk ν xE₀ xP₀)

theorem finalLocationMinValue_def (ν : ℝ) (xE₀ xP₀ : E) (ϕ : E → ℝ) :
    finalLocationMinValue ν xE₀ xP₀ ϕ = sInf (ϕ '' apDisk ν xE₀ xP₀) :=
  rfl

/-- Set of minimizers `X^* = argmin_{x ∈ A(t₀)} ϕ(x)`. -/
def finalLocationMinimizers (ν : ℝ) (xE₀ xP₀ : E) (ϕ : E → ℝ) : Set E :=
  {x ∈ apDisk ν xE₀ xP₀ | ϕ x = finalLocationMinValue ν xE₀ xP₀ ϕ}

theorem finalLocationMinimizers_def (ν : ℝ) (xE₀ xP₀ : E) (ϕ : E → ℝ) :
    finalLocationMinimizers ν xE₀ xP₀ ϕ =
      {x ∈ apDisk ν xE₀ xP₀ | ϕ x = finalLocationMinValue ν xE₀ xP₀ ϕ} :=
  rfl

/-- Lower-bound property: for every `x ∈ apDisk ν xE₀ xP₀`, `ϕ^* ≤ ϕ x` when `ϕ` is continuous on
`apDisk ν xE₀ xP₀` and `E` is proper. -/
theorem finalLocationMinValue_le [ProperSpace E] {ν : ℝ} {xE₀ xP₀ : E} {ϕ : E → ℝ}
    (hϕ : ContinuousOn ϕ (apDisk ν xE₀ xP₀)) {x : E} (hx : x ∈ apDisk ν xE₀ xP₀) :
    finalLocationMinValue ν xE₀ xP₀ ϕ ≤ ϕ x := by
  have hcomp : IsCompact (ϕ '' apDisk ν xE₀ xP₀) :=
    (isCompact_apDisk ν xE₀ xP₀).image_of_continuousOn hϕ
  exact csInf_le hcomp.bddBelow ⟨x, hx, rfl⟩

/-- Existence of a minimizer `x^* ∈ X^* ⊆ A(t₀)` whenever `ν ∈ [0, 1)`, `ϕ` is continuous on
`apDisk ν xE₀ xP₀`, and `E` is proper. -/
theorem exists_mem_finalLocationMinimizers [ProperSpace E] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (xE₀ xP₀ : E) {ϕ : E → ℝ} (hϕ : ContinuousOn ϕ (apDisk ν xE₀ xP₀)) :
    (finalLocationMinimizers ν xE₀ xP₀ ϕ).Nonempty := by
  obtain ⟨x, hx_mem, hxmin⟩ :=
    (isCompact_apDisk ν xE₀ xP₀).exists_isMinOn (apDisk_nonempty hν₀ hν₁ xE₀ xP₀) hϕ
  refine ⟨x, hx_mem, le_antisymm ?_ (finalLocationMinValue_le hϕ hx_mem)⟩
  refine le_csInf ((apDisk_nonempty hν₀ hν₁ xE₀ xP₀).image ϕ) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hxmin hy

/-- `pursuitStrategyOfDelta` belongs to `admCausalPursuitStrategies` (and hence to
`admPursuitStrategies`). -/
theorem pursuitStrategyOfDelta_mem_admCausal [CompleteSpace E] {ν t₀ δ : ℝ} (hν₀ : 0 ≤ ν)
    (hν₁ : ν < 1) (hδ : 0 < δ) (xE₀ xP₀ : E) :
    pursuitStrategyOfDelta ν t₀ δ xE₀ xP₀ ∈ admCausalPursuitStrategies xE₀ xP₀ t₀ ν := by
  refine ⟨fun xE hxE ↦ ?_, fun xE₁ hxE₁ xE₂ hxE₂ T hT heq ↦
    pursuitStrategyOfDelta_causal hν₀ hν₁ hδ xE₀ xP₀ hxE₁ hxE₂ hT heq⟩
  have hspec := pursuitStrategyOfDelta_spec hν₀ hν₁ hδ xE₀ xP₀ hxE
  exact ⟨hspec.1.simpleMotion, firstCaptureTime t₀ xE _, hspec.1.le_capture, hspec.1.capture⟩

/-- Any capture disk `captureDisk ν xE₀ xP₀ δ` (`0 ≤ δ < r`) lies inside the open `r`-thickening
of `apDisk ν xE₀ xP₀`. -/
theorem captureDisk_subset_thickening_of_lt {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (xE₀ xP₀ : E) {δ r : ℝ} (hδ : 0 ≤ δ) (hδr : δ < r) :
    captureDisk ν xE₀ xP₀ δ ⊆ Metric.thickening r (apDisk ν xE₀ xP₀) := by
  intro x hx
  have hx_dist : dist x (apCenter ν xE₀ xP₀) ≤ apRadius ν xE₀ xP₀ + δ := by
    simpa [captureDisk_def, captureCenter_def, captureRadius_def] using hx
  have hR0 : 0 ≤ apRadius ν xE₀ xP₀ := apRadius_nonneg hν₀ hν₁ xE₀ xP₀
  have hr_pos : 0 < r := hδ.trans_lt hδr
  rw [Metric.mem_thickening_iff]
  by_cases hin : dist x (apCenter ν xE₀ xP₀) ≤ apRadius ν xE₀ xP₀
  · exact ⟨x, by simpa [apDisk_def] using hin, by simpa [dist_self] using hr_pos⟩
  · push Not at hin
    let xC := apCenter ν xE₀ xP₀
    let R0 := apRadius ν xE₀ xP₀
    have hpos : 0 < dist x xC := lt_of_le_of_lt hR0 hin
    let w : E := xC + (R0 / dist x xC) • (x - xC)
    have hw_mem : w ∈ apDisk ν xE₀ xP₀ := by
      rw [mem_apDisk_iff, show w - xC = (R0 / dist x xC) • (x - xC) by dsimp [w]; module,
        norm_smul_of_nonneg (div_nonneg hR0 hpos.le), ← dist_eq_norm, div_mul_cancel₀ _ hpos.ne']
    have hxw : dist x w = dist x xC - R0 := by
      rw [dist_eq_norm, show x - w = (1 - R0 / dist x xC) • (x - xC) by dsimp [w]; module]
      have hcoef : 0 ≤ 1 - R0 / dist x xC := sub_nonneg.mpr ((div_le_one hpos).mpr hin.le)
      rw [norm_smul_of_nonneg hcoef, ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    exact ⟨w, hw_mem, by rw [hxw]; linarith⟩

/-- Uniform neighborhood bound over the capture disk: for any open set `U` containing `apDisk ν
xE₀ xP₀` in a proper space, there exists `δ > 0` such that `captureDisk ν xE₀ xP₀ δ ⊆ U`. -/
theorem exists_captureDisk_subset_open [ProperSpace E] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (xE₀ xP₀ : E) {U : Set E} (hU : IsOpen U) (hsub : apDisk ν xE₀ xP₀ ⊆ U) :
    ∃ δ > 0, captureDisk ν xE₀ xP₀ δ ⊆ U := by
  obtain ⟨r, hr, hr_sub⟩ := (isCompact_apDisk ν xE₀ xP₀).exists_thickening_subset_open hU hsub
  refine ⟨r / 2, half_pos hr,
    (captureDisk_subset_thickening_of_lt hν₀ hν₁ xE₀ xP₀ (half_pos hr).le
      (half_lt_self hr)).trans hr_sub⟩

/-- Against `straightLineWait xE₀ xStar t₀ ν` with `xStar ∈ apDisk ν xE₀ xP₀`, every admissible
pursuer strategy achieves payoff exactly `ϕ xStar`. -/
theorem finalLocationPayoff_evader_target {ν t₀ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {xE₀ xP₀ xStar : E} (hx : xStar ∈ apDisk ν xE₀ xP₀) (ϕ : E → ℝ)
    {σP : (ℝ → E) → (ℝ → E)} (hσP : σP ∈ admPursuitStrategies xE₀ xP₀ t₀ ν) :
    finalLocationPayoff t₀ ϕ σP (straightLineWait xE₀ xStar t₀ ν) = ϕ xStar := by
  let xE := straightLineWait xE₀ xStar t₀ ν
  have hxE : xE ∈ admEvaderCurves xE₀ t₀ ν := isSimpleMotionCurve_straightLineWait xE₀ xStar t₀ hν₀
  obtain ⟨hxP_sm, hcap_ex⟩ := hσP xE hxE
  have hspec := firstCaptureTime_spec hxE.continuousOn hxP_sm.continuousOn hcap_ex
  have hdom := evader_dominance_apDisk hν₀ hν₁ hx hxP_sm hspec.1 hspec.2.1
  rw [finalLocationPayoff_def, hdom.2]

/-- **Corollary 3 (Universal Minimizer Form)**:
For any continuous value field `ϕ : E → ℝ`, `ν ∈ [0, 1)`, and `ε > 0`, `X^*` is nonempty and
there exists a uniform `δ > 0` such that for *every* `xStar ∈ finalLocationMinimizers ν xE₀ xP₀ ϕ`,
`(pursuitStrategyOfDelta ν t₀ δ xE₀ xP₀, straightLineWait xE₀ xStar t₀ ν)` is an `ε`-Nash
equilibrium (`GameTheory.IsEpsNashEquilibriumOn`) over both causal and unrestricted strategies. -/
theorem corollary_eps_nash_equilibrium_forall [ProperSpace E] {ν t₀ ε : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (hε : 0 < ε) (xE₀ xP₀ : E) {ϕ : E → ℝ} (hϕ : Continuous ϕ) :
    (finalLocationMinimizers ν xE₀ xP₀ ϕ).Nonempty ∧
    ∃ δ > 0, ∀ xStar ∈ finalLocationMinimizers ν xE₀ xP₀ ϕ,
      let σP := pursuitStrategyOfDelta ν t₀ δ xE₀ xP₀
      let xE := straightLineWait xE₀ xStar t₀ ν
      (∀ causal : Bool,
        GameTheory.IsEpsNashEquilibriumOn
          (finalLocationStrategySets xE₀ xP₀ t₀ ν causal)
          (finalLocationUtilities t₀ ϕ) ε (finalLocationProfile σP xE)) ∧
      finalLocationPayoff t₀ ϕ σP xE = finalLocationMinValue ν xE₀ xP₀ ϕ := by
  have hne := exists_mem_finalLocationMinimizers hν₀ hν₁ xE₀ xP₀ hϕ.continuousOn
  let U : Set E := {x | finalLocationMinValue ν xE₀ xP₀ ϕ - ε < ϕ x}
  have hU_open : IsOpen U := isOpen_lt continuous_const hϕ
  have hU_sub : apDisk ν xE₀ xP₀ ⊆ U := fun x hx ↦ by
    have hle := finalLocationMinValue_le hϕ.continuousOn hx
    change finalLocationMinValue ν xE₀ xP₀ ϕ - ε < ϕ x
    linarith
  obtain ⟨δ, hδ, hdisk_sub⟩ := exists_captureDisk_subset_open hν₀ hν₁ xE₀ xP₀ hU_open hU_sub
  refine ⟨hne, δ, hδ, fun xStar ⟨hxStar_mem, hxStar_eq⟩ ↦ ?_⟩
  intro σP xE
  have hσP_causal : σP ∈ admCausalPursuitStrategies xE₀ xP₀ t₀ ν :=
    pursuitStrategyOfDelta_mem_admCausal hν₀ hν₁ hδ xE₀ xP₀
  have hσP_adm : σP ∈ admPursuitStrategies xE₀ xP₀ t₀ ν :=
    admCausalPursuitStrategies_subset xE₀ xP₀ t₀ ν hσP_causal
  have hxE_adm : xE ∈ admEvaderCurves xE₀ t₀ ν :=
    isSimpleMotionCurve_straightLineWait xE₀ xStar t₀ hν₀
  have hpay_eq : finalLocationPayoff t₀ ϕ σP xE = finalLocationMinValue ν xE₀ xP₀ ϕ := by
    rw [finalLocationPayoff_evader_target hν₀ hν₁ hxStar_mem ϕ hσP_adm, hxStar_eq]
  refine ⟨fun causal ↦ ⟨fun i ↦ ?_, fun i y hy ↦ ?_⟩, hpay_eq⟩
  · fin_cases i
    · cases causal
      · exact hσP_adm
      · exact hσP_causal
    · exact hxE_adm
  · fin_cases i
    · have hy_adm : y ∈ admPursuitStrategies xE₀ xP₀ t₀ ν := by
        cases causal
        · exact hy
        · exact admCausalPursuitStrategies_subset xE₀ xP₀ t₀ ν hy
      have hupd : Function.update (finalLocationProfile σP xE) 0 y =
          finalLocationProfile y xE := by
        ext j; fin_cases j <;> rfl
      change finalLocationUtilities t₀ ϕ 0 (Function.update (finalLocationProfile σP xE) 0 y) ≤
        finalLocationUtilities t₀ ϕ 0 (finalLocationProfile σP xE) + ε
      rw [hupd]
      change finalLocationPayoff t₀ ϕ y xE ≤ finalLocationPayoff t₀ ϕ σP xE + ε
      rw [finalLocationPayoff_evader_target hν₀ hν₁ hxStar_mem ϕ hy_adm, hpay_eq, hxStar_eq]
      linarith
    · have hupd : Function.update (finalLocationProfile σP xE) 1 y =
          finalLocationProfile σP y := by
        ext j; fin_cases j <;> rfl
      change finalLocationUtilities t₀ ϕ 1 (Function.update (finalLocationProfile σP xE) 1 y) ≤
        finalLocationUtilities t₀ ϕ 1 (finalLocationProfile σP xE) + ε
      rw [hupd]
      change -finalLocationPayoff t₀ ϕ σP y ≤ -finalLocationPayoff t₀ ϕ σP xE + ε
      have hy_sm : IsSimpleMotionCurve xE₀ t₀ ν y := hy
      have hspec := pursuitStrategyOfDelta_spec hν₀ hν₁ hδ xE₀ xP₀ hy_sm
      have hy_cap := hspec.2.2.2 (firstCaptureTime t₀ y (σP y)) ⟨hspec.1.le_capture, le_rfl⟩
      have hy_low : finalLocationMinValue ν xE₀ xP₀ ϕ - ε <
          finalLocationPayoff t₀ ϕ σP y :=
        hdisk_sub (interior_subset hy_cap)
      rw [hpay_eq]
      linarith

/-- **Corollary 3 (Epsilon-Nash Equilibrium)**:
For any continuous value field `ϕ : E → ℝ`, any `ν ∈ [0, 1)`, any `xStar ∈ finalLocationMinimizers
ν xE₀ xP₀ ϕ` (`X^*`), and any `ε > 0`, there exists `δ > 0` such that the closed-loop pursuit
strategy `pursuitStrategyOfDelta ν t₀ δ xE₀ xP₀` and the straight-line-then-wait evader trajectory
`straightLineWait xE₀ xStar t₀ ν` form a constrained `ε`-Nash equilibrium
(`GameTheory.IsEpsNashEquilibriumOn`) over both causal and unrestricted admissible strategies. -/
theorem corollary_eps_nash_equilibrium [ProperSpace E] {ν t₀ ε : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (hε : 0 < ε) (xE₀ xP₀ : E) {ϕ : E → ℝ} (hϕ : Continuous ϕ) :
    ∃ xStar ∈ finalLocationMinimizers ν xE₀ xP₀ ϕ, ∃ δ > 0,
      let σP := pursuitStrategyOfDelta ν t₀ δ xE₀ xP₀
      let xE := straightLineWait xE₀ xStar t₀ ν
      (∀ causal : Bool,
        GameTheory.IsEpsNashEquilibriumOn
          (finalLocationStrategySets xE₀ xP₀ t₀ ν causal)
          (finalLocationUtilities t₀ ϕ) ε (finalLocationProfile σP xE)) ∧
      finalLocationPayoff t₀ ϕ σP xE = finalLocationMinValue ν xE₀ xP₀ ϕ := by
  obtain ⟨⟨xStar, hxStar⟩, δ, hδ, hfor⟩ :=
    corollary_eps_nash_equilibrium_forall hν₀ hν₁ hε xE₀ xP₀ hϕ
  exact ⟨xStar, hxStar, δ, hδ, hfor xStar hxStar⟩

/-- **Corollary 4 (Value of the Game of Final Location)**:
For any continuous value field `ϕ : E → ℝ`, any `ν ∈ [0, 1)`, and any pursuer strategy set `S_P`
containing `admCausalPursuitStrategies` and contained in `admPursuitStrategies` (in particular both
causal and unrestricted capturing pursuer strategies), the Upper Value and Lower Value coincide and
equal `ϕ^* = finalLocationMinValue ν xE₀ xP₀ ϕ`. -/
theorem corollary_game_of_final_location_value [ProperSpace E] {ν t₀ : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (xE₀ xP₀ : E) {ϕ : E → ℝ} (hϕ : Continuous ϕ)
    {S_P : Set ((ℝ → E) → (ℝ → E))}
    (hS_sub : admCausalPursuitStrategies xE₀ xP₀ t₀ ν ⊆ S_P)
    (hS_sup : S_P ⊆ admPursuitStrategies xE₀ xP₀ t₀ ν) :
    lowerValueGame S_P (admEvaderCurves xE₀ t₀ ν) t₀ ϕ =
      (finalLocationMinValue ν xE₀ xP₀ ϕ : EReal) ∧
    upperValueGame S_P (admEvaderCurves xE₀ t₀ ν) t₀ ϕ =
      (finalLocationMinValue ν xE₀ xP₀ ϕ : EReal) := by
  let S_E := admEvaderCurves xE₀ t₀ ν
  let φStar := finalLocationMinValue ν xE₀ xP₀ ϕ
  have hle_minmax : lowerValueGame S_P S_E t₀ ϕ ≤ upperValueGame S_P S_E t₀ ϕ :=
    iSup_iInf_le_iInf_iSup _
  have hupper_le : upperValueGame S_P S_E t₀ ϕ ≤ (φStar : EReal) := by
    obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ :=
      exists_mem_finalLocationMinimizers hν₀ hν₁ xE₀ xP₀ hϕ.continuousOn
    let xEStar : ℝ → E := straightLineWait xE₀ xStar t₀ ν
    have hxEStar_mem : xEStar ∈ S_E := isSimpleMotionCurve_straightLineWait xE₀ xStar t₀ hν₀
    refine (iInf_le _ ⟨xEStar, hxEStar_mem⟩).trans (iSup_le fun σP ↦ ?_)
    rw [finalLocationPayoff_evader_target hν₀ hν₁ hxStar_mem ϕ (hS_sup σP.2), hxStar_eq]
  have hlower_ge : (φStar : EReal) ≤ lowerValueGame S_P S_E t₀ ϕ := by
    have heps : ∀ ε > 0, ((φStar - ε : ℝ) : EReal) ≤ lowerValueGame S_P S_E t₀ ϕ := by
      intro ε hε
      let U : Set E := {x | φStar - ε < ϕ x}
      have hU_open : IsOpen U := isOpen_lt continuous_const hϕ
      have hU_sub : apDisk ν xE₀ xP₀ ⊆ U := fun x hx ↦ by
        have hle := finalLocationMinValue_le hϕ.continuousOn hx
        change φStar - ε < ϕ x
        linarith
      obtain ⟨δ, hδ, hdisk_sub⟩ := exists_captureDisk_subset_open hν₀ hν₁ xE₀ xP₀ hU_open hU_sub
      let σP := pursuitStrategyOfDelta ν t₀ δ xE₀ xP₀
      have hσP_mem : σP ∈ S_P := hS_sub (pursuitStrategyOfDelta_mem_admCausal hν₀ hν₁ hδ xE₀ xP₀)
      refine le_trans (le_iInf fun xE ↦ ?_)
        (le_iSup (fun σ : S_P ↦ ⨅ xE : S_E, (finalLocationPayoff t₀ ϕ σ.1 xE.1 : EReal))
          ⟨σP, hσP_mem⟩)
      have hspec := pursuitStrategyOfDelta_spec hν₀ hν₁ hδ xE₀ xP₀ xE.2
      have hmem := hspec.2.2.2 (firstCaptureTime t₀ xE.1 (σP xE.1)) ⟨hspec.1.le_capture, le_rfl⟩
      have hlt : φStar - ε < finalLocationPayoff t₀ ϕ σP xE.1 :=
        hdisk_sub (interior_subset hmem)
      exact EReal.coe_le_coe_iff.mpr hlt.le
    cases hV : lowerValueGame S_P S_E t₀ ϕ with
    | bot =>
      have h1 := heps 1 one_pos
      rw [hV] at h1
      exact absurd (le_bot_iff.mp h1) (EReal.coe_ne_bot _)
    | top => exact le_top
    | coe v =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := heps ε hε
      rw [hV, EReal.coe_le_coe_iff] at h1
      linarith
  exact ⟨le_antisymm (hle_minmax.trans hupper_le) hlower_ge,
    le_antisymm hupper_le (hlower_ge.trans hle_minmax)⟩

omit [InnerProductSpace ℝ E] in
/-- Attainment of `targetDistanceField T x = min_{z ∈ T} ‖x - z‖` for any nonempty closed target
set `T` in a proper real Hilbert space. -/
theorem targetDistanceField_eq_min_of_isClosed [ProperSpace E] {T : Set E}
    (hT_closed : IsClosed T) (hT : T.Nonempty) (x : E) :
    ∃ z ∈ T, targetDistanceField T x = ‖x - z‖ ∧ ∀ w ∈ T, ‖x - z‖ ≤ ‖x - w‖ := by
  have ⟨z₀, hz₀⟩ := hT
  let K : Set E := T ∩ Metric.closedBall x (dist x z₀)
  have hK_comp : IsCompact K := (ProperSpace.isCompact_closedBall x (dist x z₀)).of_isClosed_subset
    (hT_closed.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have hK_ne : K.Nonempty := ⟨z₀, hz₀, Metric.mem_closedBall.mpr (by rw [dist_comm])⟩
  obtain ⟨z, hzK, hz_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_const.dist continuous_id).continuousOn
  have hmin_all : ∀ w ∈ T, dist x z ≤ dist x w := fun w hw ↦ by
    by_cases hball : dist x w ≤ dist x z₀
    · exact hz_min ⟨hw, by simpa only [Metric.mem_closedBall, dist_comm] using hball⟩
    · have hz_le0 : dist x z ≤ dist x z₀ := by
        simpa only [Metric.mem_closedBall, dist_comm] using hzK.2
      exact hz_le0.trans (le_of_not_ge hball)
  refine ⟨z, hzK.1, ?_, fun w hw ↦ by simpa only [dist_eq_norm] using hmin_all w hw⟩
  rw [targetDistanceField_def, ← dist_eq_norm]
  exact le_antisymm (Metric.infDist_le_dist_of_mem hzK.1) ((Metric.le_infDist hT).mpr hmin_all)

/-- **Game of Distance to Target** (specialization of Corollaries 3 and 4): for any nonempty
target set `T` and `ν ∈ [0, 1)`, the Value of the Game of Distance to Target (both causal and
unrestricted) equals `min_{x ∈ A(t₀)} dist(x, T) = inf_{x ∈ A(t₀), z ∈ T} dist x z` and admits
constrained `ε`-Nash equilibria. -/
theorem corollary_game_of_distance_to_target [ProperSpace E] {ν t₀ : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (xE₀ xP₀ : E) {T : Set E} (hT : T.Nonempty) :
    (finalLocationMinValue ν xE₀ xP₀ (targetDistanceField T) =
      sInf ((fun p : E × E ↦ dist p.1 p.2) '' (apDisk ν xE₀ xP₀ ×ˢ T))) ∧
    (∀ S_P, admCausalPursuitStrategies xE₀ xP₀ t₀ ν ⊆ S_P →
      S_P ⊆ admPursuitStrategies xE₀ xP₀ t₀ ν →
      lowerValueGame S_P (admEvaderCurves xE₀ t₀ ν) t₀ (targetDistanceField T) =
        (finalLocationMinValue ν xE₀ xP₀ (targetDistanceField T) : EReal) ∧
      upperValueGame S_P (admEvaderCurves xE₀ t₀ ν) t₀ (targetDistanceField T) =
        (finalLocationMinValue ν xE₀ xP₀ (targetDistanceField T) : EReal)) ∧
    ∀ ε > 0, ∃ xStar ∈ finalLocationMinimizers ν xE₀ xP₀ (targetDistanceField T), ∃ δ > 0,
      ∀ causal : Bool,
        GameTheory.IsEpsNashEquilibriumOn
          (finalLocationStrategySets xE₀ xP₀ t₀ ν causal)
          (finalLocationUtilities t₀ (targetDistanceField T)) ε
          (finalLocationProfile (pursuitStrategyOfDelta ν t₀ δ xE₀ xP₀)
            (straightLineWait xE₀ xStar t₀ ν)) := by
  have hdist_eq :
      finalLocationMinValue ν xE₀ xP₀ (targetDistanceField T) =
        sInf ((fun p : E × E ↦ dist p.1 p.2) '' (apDisk ν xE₀ xP₀ ×ˢ T)) := by
    let D : Set ℝ := (fun p : E × E ↦ dist p.1 p.2) '' (apDisk ν xE₀ xP₀ ×ˢ T)
    have hD_ne : D.Nonempty := by
      obtain ⟨z, hz⟩ := hT
      exact ⟨dist xE₀ z, (xE₀, z), ⟨evader_mem_apDisk hν₀ hν₁ xE₀ xP₀, hz⟩, rfl⟩
    have hD_bdd : BddBelow D := ⟨0, by rintro _ ⟨p, _, rfl⟩; exact dist_nonneg⟩
    refine le_antisymm (le_csInf hD_ne ?_) ?_
    · rintro _ ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
      exact (finalLocationMinValue_le (continuous_targetDistanceField T).continuousOn hx).trans
        (Metric.infDist_le_dist_of_mem hz)
    · refine le_csInf ((apDisk_nonempty hν₀ hν₁ xE₀ xP₀).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      let _ : Nonempty T := hT.to_subtype
      rw [targetDistanceField_def, Metric.infDist_eq_iInf]
      exact le_ciInf fun z ↦ csInf_le hD_bdd ⟨(x, z.1), ⟨hx, z.2⟩, rfl⟩
  refine ⟨hdist_eq, fun S_P h1 h2 ↦ corollary_game_of_final_location_value hν₀ hν₁ xE₀ xP₀
    (continuous_targetDistanceField T) h1 h2, fun ε hε ↦ ?_⟩
  obtain ⟨xStar, hxStar, δ, hδ, heps, _⟩ :=
    corollary_eps_nash_equilibrium hν₀ hν₁ hε xE₀ xP₀ (continuous_targetDistanceField T)
  exact ⟨xStar, hxStar, δ, hδ, heps⟩

end FinalLocationGame

end Papers.arxiv_2111_09205

end
