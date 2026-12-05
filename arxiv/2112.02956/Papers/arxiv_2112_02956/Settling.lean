module
/- Source paper attribution (adapted work):
   Adapted from: Hsin-Lun Li, "Mixed Deffuant Dynamics", arXiv:2112.02956v1,
   https://arxiv.org/abs/2112.02956v1. Copyright (c) 2021 Hsin-Lun Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original author is implied.
-/
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2112_02956.Model

import Papers.arxiv_2112_02956.Geometry

/-!
# Consensus Event, Profile Settling Times, and Connected-Graph Trivialization

This module formalizes the consensus event $\mathscr{C}$, the boundary case $\mu(t) = 0$, the
literal and repaired profile settling times $T_\delta$, the deterministic connected-graph path
induction showing that an anchor opinion within $\epsilon - \mathbf{r} - \eta$ of $\mathbf{c}$
forces $\epsilon$-triviality and collapses the profile $G(s) \cap \mathscr{G}(s)$ to $G(s)$ for
all $s \ge T_\delta$, and the accompanying sharpness counterexamples on open Euclidean balls.

## Main declarations

- **Consensus event and zero-rate identity**: `consensusEvent`, `consensusEvent_def`,
  `mem_consensusEvent_iff`, `tendsto_maxOpinionDiam_mixedDeffuantTrajectory_ciInf`,
  `limsup_maxOpinionDiam_mixedDeffuantTrajectory_eq_ciInf`,
  `mem_consensusEvent_iff_tendsto_zero`, `mem_consensusEvent_iff_forall_pos_exists`,
  `measurableSet_consensusEvent`, `mem_consensusEvent_iff_exists_common_limit`,
  `mixedDeffuantTrajectory_eq_of_forall_eq_zero`, `consensusEvent_of_forall_eq_zero`,
  `measure_consensusEvent_of_forall_eq_zero`.
- **Literal vs. social-graph settling times**: `literalProfileSettlingTime`,
  `literalProfileSettlingTime_def`, `literalProfileSettlingTime_lt_top_iff`,
  `literalProfileSettlingTime_eq_top_iff`, `measure_literalProfileSettlingTime_eq_top_pos`,
  `socialProfileSettlingTime`, `socialProfileSettlingTime_def`,
  `socialProfileSettlingTime_lt_top_iff`, `socialProfileSettlingTime_eq_top_iff`,
  `socialProfileSettlingTime_spec`, `socialProfileSettlingTime_le_of_connected`,
  `measurableSet_socialProfileSettlingTime_eq_coe`,
  `measurableSet_socialProfileSettlingTime_lt_top`.
- **Connected-graph path induction and quantifier-order sharpness**:
  `norm_sub_le_of_connected_of_adj_le`, `norm_sub_anchor_le_of_connected_of_profile_le`,
  `adj_norm_sub_le_of_connected_of_profile_le`, `norm_sub_le_of_connected_of_profile_le`,
  `isDeltaTrivial_of_connected_of_profile_le`, `isDeltaTrivial_eps_of_connected_of_profile_le`,
  `norm_mixedDeffuantTrajectory_sub_le_of_init`,
  `isDeltaTrivial_mixedDeffuantTrajectory_of_connected_of_profile_le`,
  `profileGraph_mixedDeffuantTrajectory_eq_of_connected_of_profile_le`,
  `not_exists_uniform_delta_for_all_eta`.

## Source correspondence

- `main.tex` (`arXiv:2112.02956v1`), line 173: consensus event
  $\mathscr{C} = \{\limsup_{t \to \infty} \max_{i, j \in V} \|x_i(t) - x_j(t)\| = 0\}$
  (`consensusEvent`, monotone-diameter convergence, $\delta$-triviality equivalence, measurability,
  and coordinatewise common-limit characterization).
- `main.tex`, line 217: zero-rate identity
  $P(\mathscr{C}) = P(\text{consensus at time } 0)$ when $\mu(t) = 0$ for all $t$
  (`consensusEvent_of_forall_eq_zero`, `measure_consensusEvent_of_forall_eq_zero`).
- `main.tex`, lines 175–178: literal profile-connected settling time
  (`literalProfileSettlingTime`) and repaired social-graph-connected settling time
  (`socialProfileSettlingTime`).
- `main.tex`, lines 180–196 (Lemma 4): deterministic
  path-length induction from an anchor agent $i$ satisfying
  $\|x_i(T_\delta) - \mathbf{c}\| \le \epsilon - \mathbf{r} - \eta$ at $\delta = \eta / |V|$,
  deducing $\eta$-triviality, $\epsilon$-triviality, and $G(s) \cap \mathscr{G}(s) = G(s)$ for all
  $s \ge T_\delta$.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Sym2 Topology

namespace Papers.arxiv_2112_02956

universe u v

/-! ### 1. Consensus event $\mathscr{C}$ and $\mu = 0$ exact characterization -/

section ConsensusEvent

section ZeroRateTrajectory

variable {Ω : Type v} {V E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- When `∀ t, μ t = 0`, `mixedDeffuantTrajectory` stays identically equal to `x₀`. -/
theorem mixedDeffuantTrajectory_eq_of_forall_eq_zero (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t = 0) (x₀ : Ω → V → E) (sel : ℕ → Ω → SocialSelection V) (t : ℕ) :
    mixedDeffuantTrajectory ε μ x₀ sel t = x₀ := by
  induction t with
  | zero => exact mixedDeffuantTrajectory_zero ε μ x₀ sel
  | succ k ih =>
    ext ω i
    rw [mixedDeffuantTrajectory_succ, mixedDeffuantStep_eq_self_of_zero (hμ k), ih]

end ZeroRateTrajectory

section Seminormed

variable {Ω : Type v} {V E : Type u} [Fintype V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Event $\mathscr{C}$ of sample points along which the maximum pairwise opinion diameter has
limit superior equal to `0` as `t → ∞`. -/
def consensusEvent (ε : ℝ) (μ : ℕ → ℝ) (x₀ : Ω → V → E)
    (sel : ℕ → Ω → SocialSelection V) : Set Ω :=
  {ω | Filter.limsup
    (fun t ↦ maxOpinionDiam (mixedDeffuantTrajectory ε μ x₀ sel t ω)) Filter.atTop = 0}

/-- Explicit definition of `consensusEvent`. -/
theorem consensusEvent_def (ε : ℝ) (μ : ℕ → ℝ) (x₀ : Ω → V → E)
    (sel : ℕ → Ω → SocialSelection V) :
    consensusEvent ε μ x₀ sel =
      {ω | Filter.limsup
        (fun t ↦ maxOpinionDiam (mixedDeffuantTrajectory ε μ x₀ sel t ω)) Filter.atTop = 0} := by
  rfl

@[simp, grind =]
theorem mem_consensusEvent_iff {ε : ℝ} {μ : ℕ → ℝ} {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} {ω : Ω} :
    ω ∈ consensusEvent ε μ x₀ sel ↔
      Filter.limsup
        (fun t ↦ maxOpinionDiam (mixedDeffuantTrajectory ε μ x₀ sel t ω)) Filter.atTop = 0 := by
  rfl

private lemma mem_Icc_zero_one_of_half {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (t : ℕ) :
    μ t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(hμ t).1, (hμ t).2.trans (by norm_num)⟩

/-- When `∀ t, μ t ∈ [0, 1 / 2]`, the nonincreasing nonnegative sequence
`t ↦ maxOpinionDiam (mixedDeffuantTrajectory ε μ x₀ sel t ω)` converges to its infimum. -/
theorem tendsto_maxOpinionDiam_mixedDeffuantTrajectory_ciInf (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (x₀ : Ω → V → E)
    (sel : ℕ → Ω → SocialSelection V) (ω : Ω) :
    Filter.Tendsto
      (fun t ↦ maxOpinionDiam (mixedDeffuantTrajectory ε μ x₀ sel t ω))
      Filter.atTop
      (𝓝 (⨅ t, maxOpinionDiam (mixedDeffuantTrajectory ε μ x₀ sel t ω))) := by
  have hanti := antitone_maxOpinionDiam_mixedDeffuantTrajectory ε
    (mem_Icc_zero_one_of_half hμ) x₀ sel ω
  have hbdd : BddBelow
      (Set.range (fun t ↦ maxOpinionDiam (mixedDeffuantTrajectory ε μ x₀ sel t ω))) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact maxOpinionDiam_nonneg _⟩
  exact tendsto_atTop_ciInf hanti hbdd

/-- When `∀ t, μ t ∈ [0, 1 / 2]`, the limit superior of `maxOpinionDiam` along
`mixedDeffuantTrajectory` equals its infimum over `t : ℕ`. -/
theorem limsup_maxOpinionDiam_mixedDeffuantTrajectory_eq_ciInf (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (x₀ : Ω → V → E)
    (sel : ℕ → Ω → SocialSelection V) (ω : Ω) :
    Filter.limsup
      (fun t ↦ maxOpinionDiam (mixedDeffuantTrajectory ε μ x₀ sel t ω)) Filter.atTop =
      ⨅ t, maxOpinionDiam (mixedDeffuantTrajectory ε μ x₀ sel t ω) :=
  (tendsto_maxOpinionDiam_mixedDeffuantTrajectory_ciInf ε hμ x₀ sel ω).limsup_eq

/-- Under `∀ t, μ t ∈ [0, 1 / 2]`, `ω ∈ consensusEvent ε μ x₀ sel` holds if and only if
`maxOpinionDiam (mixedDeffuantTrajectory ε μ x₀ sel t ω)` tends to `0` as `t → ∞`. -/
theorem mem_consensusEvent_iff_tendsto_zero {ε : ℝ} {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} {ω : Ω} :
    ω ∈ consensusEvent ε μ x₀ sel ↔
      Filter.Tendsto
        (fun t ↦ maxOpinionDiam (mixedDeffuantTrajectory ε μ x₀ sel t ω))
        Filter.atTop (𝓝 0) := by
  rw [mem_consensusEvent_iff]
  refine ⟨fun hlim ↦ ?_, fun htend ↦ htend.limsup_eq⟩
  rw [limsup_maxOpinionDiam_mixedDeffuantTrajectory_eq_ciInf ε hμ x₀ sel ω] at hlim
  simpa [hlim] using tendsto_maxOpinionDiam_mixedDeffuantTrajectory_ciInf ε hμ x₀ sel ω

/-- Under `∀ t, μ t ∈ [0, 1 / 2]`, `ω ∈ consensusEvent ε μ x₀ sel` holds if and only if for every
`δ > 0` the trajectory becomes `δ`-trivial at some finite time `t : ℕ`. -/
theorem mem_consensusEvent_iff_forall_pos_exists {ε : ℝ} {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} {ω : Ω} :
    ω ∈ consensusEvent ε μ x₀ sel ↔
      ∀ δ > 0, ∃ t : ℕ, IsDeltaTrivial δ (mixedDeffuantTrajectory ε μ x₀ sel t ω) := by
  rw [mem_consensusEvent_iff_tendsto_zero hμ, Metric.tendsto_atTop]
  refine ⟨fun htend δ hδ ↦ ?_, fun hall δ hδ ↦ ?_⟩
  · obtain ⟨t, ht⟩ := htend δ hδ
    refine ⟨t, (maxOpinionDiam_le_iff hδ.le).mp ?_⟩
    have hlt := ht t le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (maxOpinionDiam_nonneg _)] at hlt
    exact hlt.le
  · obtain ⟨t, ht⟩ := hall (δ / 2) (half_pos hδ)
    refine ⟨t, fun s hs ↦ ?_⟩
    have htriv : IsDeltaTrivial (δ / 2) (mixedDeffuantTrajectory ε μ x₀ sel s ω) :=
      isDeltaTrivial_mixedDeffuantTrajectory_of_le ε (mem_Icc_zero_one_of_half hμ) hs ht
    have hle : maxOpinionDiam (mixedDeffuantTrajectory ε μ x₀ sel s ω) ≤ δ / 2 :=
      (maxOpinionDiam_le_iff (half_pos hδ).le).mpr htriv
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (maxOpinionDiam_nonneg _)]
    linarith

/-- When `∀ t, μ t = 0`, the consensus event coincides with initial consensus at time `0`. -/
theorem consensusEvent_of_forall_eq_zero (ε : ℝ) {μ : ℕ → ℝ} (hμ : ∀ t, μ t = 0)
    (x₀ : Ω → V → E) (sel : ℕ → Ω → SocialSelection V) :
    consensusEvent ε μ x₀ sel = {ω | maxOpinionDiam (x₀ ω) = 0} := by
  ext ω
  rw [mem_consensusEvent_iff]
  simp_rw [mixedDeffuantTrajectory_eq_of_forall_eq_zero ε hμ x₀ sel]
  rw [(tendsto_const_nhds (x := maxOpinionDiam (x₀ ω))).limsup_eq]
  rfl

/-- When `∀ t, μ t = 0`, the measure of `consensusEvent` equals the measure of initial consensus
`{ω | maxOpinionDiam (x₀ ω) = 0}`. -/
theorem measure_consensusEvent_of_forall_eq_zero [MeasurableSpace Ω] (P : Measure Ω)
    (ε : ℝ) {μ : ℕ → ℝ} (hμ : ∀ t, μ t = 0) (x₀ : Ω → V → E)
    (sel : ℕ → Ω → SocialSelection V) :
    P (consensusEvent ε μ x₀ sel) = P {ω | maxOpinionDiam (x₀ ω) = 0} := by
  rw [consensusEvent_of_forall_eq_zero ε hμ x₀ sel]

end Seminormed

section Normed

variable {Ω : Type v} {V E : Type u} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a nonempty finite agent set `V`, once every agent's trajectory converges to an individual
limit opinion, `ω ∈ consensusEvent ε μ x₀ sel` holds if and only if all agents converge to a
single common limit opinion `c_lim : E`. -/
theorem mem_consensusEvent_iff_exists_common_limit [Nonempty V] {ε : ℝ} {μ : ℕ → ℝ}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V} {ω : Ω}
    (hx_lim : ∃ x_lim : V → E, ∀ i : V,
      Filter.Tendsto (fun t ↦ mixedDeffuantTrajectory ε μ x₀ sel t ω i)
        Filter.atTop (𝓝 (x_lim i))) :
    ω ∈ consensusEvent ε μ x₀ sel ↔
      ∃ c_lim : E, ∀ i : V,
        Filter.Tendsto (fun t ↦ mixedDeffuantTrajectory ε μ x₀ sel t ω i)
          Filter.atTop (𝓝 c_lim) := by
  obtain ⟨x_lim, hx⟩ := hx_lim
  have hpi : Filter.Tendsto (fun t ↦ mixedDeffuantTrajectory ε μ x₀ sel t ω)
      Filter.atTop (𝓝 x_lim) := tendsto_pi_nhds.mpr hx
  have hdiam : Filter.Tendsto
      (fun t ↦ maxOpinionDiam (mixedDeffuantTrajectory ε μ x₀ sel t ω))
      Filter.atTop (𝓝 (maxOpinionDiam x_lim)) :=
    (continuous_maxOpinionDiam.tendsto x_lim).comp hpi
  rw [mem_consensusEvent_iff, hdiam.limsup_eq]
  refine ⟨fun hzero ↦ ?_, fun ⟨c_lim, hc⟩ ↦ ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty V›
    refine ⟨x_lim i₀, fun i ↦ ?_⟩
    have hle : ‖x_lim i - x_lim i₀‖ ≤ 0 :=
      (norm_sub_le_maxOpinionDiam x_lim i i₀).trans_eq hzero
    have heq : x_lim i = x_lim i₀ :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    exact heq ▸ hx i
  · have heq : ∀ i : V, x_lim i = c_lim := fun i ↦ tendsto_nhds_unique (hx i) (hc i)
    have htriv : IsDeltaTrivial 0 x_lim := by
      rw [isDeltaTrivial_iff]; intro i j; rw [heq i, heq j, sub_self, norm_zero]
    exact le_antisymm ((maxOpinionDiam_le_iff le_rfl).mpr htriv) (maxOpinionDiam_nonneg x_lim)

/-- Measurability of `consensusEvent ε μ x₀ sel` when `∀ t, μ t ∈ [0, 1 / 2]`, `x₀` is measurable,
and every selection `sel t` is measurable. -/
theorem measurableSet_consensusEvent [MeasurableSpace Ω] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} (hx₀ : Measurable x₀)
    (hsel : ∀ t, Measurable (sel t)) :
    MeasurableSet (consensusEvent ε μ x₀ sel) := by
  have heq : consensusEvent ε μ x₀ sel =
      ⋂ m : ℕ, ⋃ t : ℕ, ⋂ i : V, ⋂ j : V,
        {ω | ‖mixedDeffuantTrajectory ε μ x₀ sel t ω i -
          mixedDeffuantTrajectory ε μ x₀ sel t ω j‖ ≤ ((m : ℝ) + 1)⁻¹} := by
    ext ω
    rw [mem_consensusEvent_iff_forall_pos_exists hμ]
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, isDeltaTrivial_iff]
    refine ⟨fun hall m ↦ hall (((m : ℝ) + 1)⁻¹) (by positivity), fun hseq δ hδ ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    rw [one_div] at hm
    obtain ⟨t, ht⟩ := hseq m
    exact ⟨t, fun i j ↦ (ht i j).trans hm.le⟩
  rw [heq]
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun t ↦
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  have hXt : Measurable (mixedDeffuantTrajectory ε μ x₀ sel t) :=
    (measurable_mixedDeffuantTrajectory ε μ hx₀ hsel t).mono
      ((mixedDeffuantFiltration hx₀ hsel).le t) le_rfl
  have hnorm : Measurable (fun ω ↦
      ‖mixedDeffuantTrajectory ε μ x₀ sel t ω i -
        mixedDeffuantTrajectory ε μ x₀ sel t ω j‖) :=
    measurable_norm.comp (((measurable_pi_apply i).comp hXt).sub ((measurable_pi_apply j).comp hXt))
  exact hnorm measurableSet_Iic

end Normed

end ConsensusEvent

/-! ### 2. Literal vs. repaired settling time $T_\delta$ and open-ball counterexample -/

section SettlingTimes

section GeneralSettling

variable {Ω : Type v} {V E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Profile-connected settling time: infimum in `WithTop ℕ` of times `n : ℕ` at which the profile
graph `profileGraph (G n) ε (x n ω)` is connected and all profile edges from `n` onward have
length at most `δ`. -/
noncomputable def literalProfileSettlingTime (G : ℕ → SimpleGraph V) (ε : ℝ) (μ : ℕ → ℝ)
    (x₀ : Ω → V → E) (sel : ℕ → Ω → SocialSelection V) (δ : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf {t : WithTop ℕ | ∃ n : ℕ, t = n ∧
    (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)).Connected ∧
    ∀ s ≥ n, ∀ i j : V,
      (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
        ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
          mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ}

/-- Explicit definition of `literalProfileSettlingTime`. -/
theorem literalProfileSettlingTime_def (G : ℕ → SimpleGraph V) (ε : ℝ) (μ : ℕ → ℝ)
    (x₀ : Ω → V → E) (sel : ℕ → Ω → SocialSelection V) (δ : ℝ) (ω : Ω) :
    literalProfileSettlingTime G ε μ x₀ sel δ ω =
      sInf {t : WithTop ℕ | ∃ n : ℕ, t = n ∧
        (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)).Connected ∧
        ∀ s ≥ n, ∀ i j : V,
          (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
            ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
              mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ} := by
  rfl

@[simp, grind =]
theorem literalProfileSettlingTime_lt_top_iff {G : ℕ → SimpleGraph V} {ε : ℝ} {μ : ℕ → ℝ}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V} {δ : ℝ} {ω : Ω} :
    literalProfileSettlingTime G ε μ x₀ sel δ ω < ⊤ ↔
      ∃ n : ℕ,
        (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)).Connected ∧
        ∀ s ≥ n, ∀ i j : V,
          (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
            ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
              mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ := by
  rw [literalProfileSettlingTime_def, sInf_lt_iff]
  refine ⟨fun ⟨_, ⟨n, _, hconn, hall⟩, _⟩ ↦ ⟨n, hconn, hall⟩, fun ⟨n, hconn, hall⟩ ↦ ?_⟩
  exact ⟨(n : WithTop ℕ), ⟨n, rfl, hconn, hall⟩, WithTop.coe_lt_top n⟩

/-- Characterization of `literalProfileSettlingTime G ε μ x₀ sel δ ω = ⊤`. -/
theorem literalProfileSettlingTime_eq_top_iff {G : ℕ → SimpleGraph V} {ε : ℝ} {μ : ℕ → ℝ}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V} {δ : ℝ} {ω : Ω} :
    literalProfileSettlingTime G ε μ x₀ sel δ ω = ⊤ ↔
      ¬ ∃ n : ℕ,
        (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)).Connected ∧
        ∀ s ≥ n, ∀ i j : V,
          (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
            ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
              mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ := by
  rw [← not_lt_top_iff, literalProfileSettlingTime_lt_top_iff]

/-- Social-graph-connected settling time: infimum in `WithTop ℕ` of times `n : ℕ` at which
`(G n).Connected` holds and every profile edge from `n` onward has length at most `δ`. -/
noncomputable def socialProfileSettlingTime (G : ℕ → SimpleGraph V) (ε : ℝ) (μ : ℕ → ℝ)
    (x₀ : Ω → V → E) (sel : ℕ → Ω → SocialSelection V) (δ : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf {t : WithTop ℕ | ∃ n : ℕ, t = n ∧ (G n).Connected ∧
    ∀ s ≥ n, ∀ i j : V,
      (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
        ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
          mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ}

/-- Explicit definition of `socialProfileSettlingTime`. -/
theorem socialProfileSettlingTime_def (G : ℕ → SimpleGraph V) (ε : ℝ) (μ : ℕ → ℝ)
    (x₀ : Ω → V → E) (sel : ℕ → Ω → SocialSelection V) (δ : ℝ) (ω : Ω) :
    socialProfileSettlingTime G ε μ x₀ sel δ ω =
      sInf {t : WithTop ℕ | ∃ n : ℕ, t = n ∧ (G n).Connected ∧
        ∀ s ≥ n, ∀ i j : V,
          (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
            ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
              mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ} := by
  rfl

@[simp, grind =]
theorem socialProfileSettlingTime_lt_top_iff {G : ℕ → SimpleGraph V} {ε : ℝ} {μ : ℕ → ℝ}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V} {δ : ℝ} {ω : Ω} :
    socialProfileSettlingTime G ε μ x₀ sel δ ω < ⊤ ↔
      ∃ n : ℕ, (G n).Connected ∧
        ∀ s ≥ n, ∀ i j : V,
          (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
            ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
              mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ := by
  rw [socialProfileSettlingTime_def, sInf_lt_iff]
  refine ⟨fun ⟨_, ⟨n, _, hconn, hall⟩, _⟩ ↦ ⟨n, hconn, hall⟩, fun ⟨n, hconn, hall⟩ ↦ ?_⟩
  exact ⟨(n : WithTop ℕ), ⟨n, rfl, hconn, hall⟩, WithTop.coe_lt_top n⟩

/-- Characterization of `socialProfileSettlingTime G ε μ x₀ sel δ ω = ⊤`. -/
theorem socialProfileSettlingTime_eq_top_iff {G : ℕ → SimpleGraph V} {ε : ℝ} {μ : ℕ → ℝ}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V} {δ : ℝ} {ω : Ω} :
    socialProfileSettlingTime G ε μ x₀ sel δ ω = ⊤ ↔
      ¬ ∃ n : ℕ, (G n).Connected ∧
        ∀ s ≥ n, ∀ i j : V,
          (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
            ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
              mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ := by
  rw [← not_lt_top_iff, socialProfileSettlingTime_lt_top_iff]

/-- Upper bound `socialProfileSettlingTime G ε μ x₀ sel δ ω ≤ n` whenever `(G n).Connected` holds
and all profile edges at times `s ≥ n` have length at most `δ`. -/
theorem socialProfileSettlingTime_le_of_connected {G : ℕ → SimpleGraph V} {ε : ℝ} {μ : ℕ → ℝ}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V} {δ : ℝ} {ω : Ω} {n : ℕ}
    (hconn : (G n).Connected)
    (hall : ∀ s ≥ n, ∀ i j : V,
      (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
        ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
          mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ) :
    socialProfileSettlingTime G ε μ x₀ sel δ ω ≤ n :=
  sInf_le ⟨n, rfl, hconn, hall⟩

/-- Whenever `socialProfileSettlingTime G ε μ x₀ sel δ ω = (n : ℕ)`, `(G n).Connected` holds and
every profile edge at time `s ≥ n` has length at most `δ`. -/
theorem socialProfileSettlingTime_spec {G : ℕ → SimpleGraph V} {ε : ℝ} {μ : ℕ → ℝ}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V} {δ : ℝ} {ω : Ω} {n : ℕ}
    (hT : socialProfileSettlingTime G ε μ x₀ sel δ ω = n) :
    (G n).Connected ∧
      ∀ s ≥ n, ∀ i j : V,
        (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
          ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
            mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ := by
  let S : Set ℕ := {k : ℕ | (G k).Connected ∧
    ∀ s ≥ k, ∀ i j : V,
      (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
        ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
          mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ}
  have hlt : socialProfileSettlingTime G ε μ x₀ sel δ ω < ⊤ :=
    hT ▸ WithTop.coe_lt_top n
  have hne : S.Nonempty := socialProfileSettlingTime_lt_top_iff.mp hlt
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have hInf_eq : socialProfileSettlingTime G ε μ x₀ sel δ ω = ((sInf S : ℕ) : WithTop ℕ) := by
    apply le_antisymm
    · exact socialProfileSettlingTime_le_of_connected hmem.1 hmem.2
    · rw [socialProfileSettlingTime_def]
      refine le_sInf ?_
      rintro _ ⟨k, rfl, hk⟩
      have hkS : k ∈ S := hk
      exact Nat.cast_le.mpr (Nat.sInf_le hkS)
  have hn_eq : sInf S = n := Nat.cast_inj.mp (hInf_eq.symm.trans hT)
  exact hn_eq ▸ hmem

end GeneralSettling

section SettlingMeasurability

variable {Ω : Type v} {V E : Type u} [MeasurableSpace Ω] [Finite V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measurableSet_settlingAt (G : ℕ → SimpleGraph V) (ε : ℝ) (μ : ℕ → ℝ)
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hx₀ : Measurable x₀) (hsel : ∀ t, Measurable (sel t)) (δ : ℝ) (k : ℕ) :
    MeasurableSet {ω | (G k).Connected ∧
      ∀ s ≥ k, ∀ i j : V,
        (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
          ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
            mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ} := by
  have heq : {ω | (G k).Connected ∧
      ∀ s ≥ k, ∀ i j : V,
        (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
          ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
            mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ} =
      {ω | (G k).Connected} ∩ ⋂ (s : ℕ) (_ : k ≤ s) (i : V) (j : V),
        ({ω | (G s).Adj i j} ∩ {ω | ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
          mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ ε})ᶜ ∪
        {ω | ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
          mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ} := by
    ext ω; simp [imp_iff_not_or]
  rw [heq]
  refine (MeasurableSet.const _).inter
    (MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)
  have hXs : Measurable (mixedDeffuantTrajectory ε μ x₀ sel s) :=
    (measurable_mixedDeffuantTrajectory ε μ hx₀ hsel s).mono
      ((mixedDeffuantFiltration hx₀ hsel).le s) le_rfl
  have hnorm : Measurable (fun ω ↦
      ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
        mixedDeffuantTrajectory ε μ x₀ sel s ω j‖) :=
    measurable_norm.comp
      (((measurable_pi_apply i).comp hXs).sub ((measurable_pi_apply j).comp hXs))
  exact ((MeasurableSet.const _).inter (hnorm measurableSet_Iic)).compl.union
    (hnorm measurableSet_Iic)

/-- For every `n : ℕ`, the level set `{ω | socialProfileSettlingTime G ε μ x₀ sel δ ω = n}` is
measurable when `V` is finite and `x₀`, `sel t` are measurable. -/
theorem measurableSet_socialProfileSettlingTime_eq_coe (G : ℕ → SimpleGraph V) (ε : ℝ)
    (μ : ℕ → ℝ) {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hx₀ : Measurable x₀) (hsel : ∀ t, Measurable (sel t)) (δ : ℝ) (n : ℕ) :
    MeasurableSet {ω | socialProfileSettlingTime G ε μ x₀ sel δ ω = n} := by
  let A : ℕ → Set Ω := fun k ↦ {ω | (G k).Connected ∧
    ∀ s ≥ k, ∀ i j : V,
      (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
        ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
          mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ}
  have heq : {ω | socialProfileSettlingTime G ε μ x₀ sel δ ω = n} =
      A n ∩ ⋂ (k : ℕ) (_ : k < n), (A k)ᶜ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    refine ⟨fun hT ↦ ⟨socialProfileSettlingTime_spec hT, fun k hkn hk ↦ ?_⟩,
      fun ⟨hn, hlt⟩ ↦ le_antisymm (socialProfileSettlingTime_le_of_connected hn.1 hn.2) ?_⟩
    · have hle := socialProfileSettlingTime_le_of_connected hk.1 hk.2
      rw [hT, Nat.cast_le] at hle
      omega
    · rw [socialProfileSettlingTime_def]
      refine le_sInf ?_
      rintro _ ⟨k, rfl, hk⟩
      rw [Nat.cast_le]
      by_contra hnk
      exact hlt k (by omega) hk
  rw [heq]
  exact (measurableSet_settlingAt G ε μ hx₀ hsel δ n).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_settlingAt G ε μ hx₀ hsel δ k).compl)

/-- The finite-settling event `{ω | socialProfileSettlingTime G ε μ x₀ sel δ ω < ⊤}` is measurable
when `V` is finite and `x₀`, `sel t` are measurable. -/
theorem measurableSet_socialProfileSettlingTime_lt_top (G : ℕ → SimpleGraph V) (ε : ℝ)
    (μ : ℕ → ℝ) {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hx₀ : Measurable x₀) (hsel : ∀ t, Measurable (sel t)) (δ : ℝ) :
    MeasurableSet {ω | socialProfileSettlingTime G ε μ x₀ sel δ ω < ⊤} := by
  have heq : {ω | socialProfileSettlingTime G ε μ x₀ sel δ ω < ⊤} =
      ⋃ n : ℕ, {ω | socialProfileSettlingTime G ε μ x₀ sel δ ω = n} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, lt_top_iff_ne_top, WithTop.ne_top_iff_exists]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion (measurableSet_socialProfileSettlingTime_eq_coe G ε μ hx₀ hsel δ)

end SettlingMeasurability

/-! ### Counterexample to literal profile-connected settling time (`V = Fin 2`, `Δ = B(0, 5)`) -/

private lemma hasLaw_measure_preimage {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {X : Ω → 𝓧} {μ : Measure 𝓧} {P : Measure Ω} (hX : HasLaw X μ P) {s : Set 𝓧}
    (hs : MeasurableSet s) : P (X ⁻¹' s) = μ s :=
  hX.measure_eq hs

private lemma norm_euclidean_fin_one (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma ball_single_subset_ball_zero {c_val ρ r : ℝ}
    (h1 : -r ≤ c_val - ρ) (h2 : c_val + ρ ≤ r) :
    Metric.ball (EuclideanSpace.single (0 : Fin 1) c_val) ρ ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm, norm_euclidean_fin_one] at hz ⊢
  simp only [PiLp.sub_apply, PiLp.single_apply, ite_true, sub_zero] at hz ⊢
  rw [abs_lt] at hz ⊢; constructor <;> linarith

private lemma cond_volume_ball_pos_of_subset {r c_val ρ : ℝ} (hρ : 0 < ρ)
    (hsub : Metric.ball (EuclideanSpace.single (0 : Fin 1) c_val) ρ ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r) :
    0 < (MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r])
      (Metric.ball (EuclideanSpace.single (0 : Fin 1) c_val) ρ) := by
  let B := Metric.ball (EuclideanSpace.single (0 : Fin 1) c_val) ρ
  rw [cond_apply measurableSet_ball, Set.inter_eq_right.mpr hsub]
  have hinv : (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne
  have hB : MeasureTheory.volume B ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero MeasureTheory.volume ⟨_, Metric.mem_ball_self hρ⟩
  exact pos_iff_ne_zero.mpr (mul_ne_zero hinv hB)

/-- On `V = Fin 2` with opinion space `Δ = Metric.ball 0 5 ⊆ EuclideanSpace ℝ (Fin 1)`
(`circumcenter = 0`, `circumradius = 5`), constant connected social graph `G t = ⊤`, constant rate
`μ t = 1 / 4`, threshold `ε = 6 > 5`, and i.i.d. uniform initial law `volume[|Δ]`, the literal
profile settling time `literalProfileSettlingTime` equals `⊤` with strictly positive probability
for every `δ : ℝ`. -/
theorem measure_literalProfileSettlingTime_eq_top_pos (δ : ℝ) :
    let Δ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 5
    let G : ℕ → SimpleGraph (Fin 2) := fun _ ↦ ⊤
    let lawX : Measure (EuclideanSpace ℝ (Fin 1)) := MeasureTheory.volume[|Δ]
    let P := mixedDeffuantMeasure G (fun _ : Fin 2 ↦ lawX)
    0 < P {ω | literalProfileSettlingTime G 6 (fun _ ↦ 1 / 4)
      canonicalInitOpinion canonicalEdgeSel δ ω = ⊤} := by
  dsimp only
  let Δ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 5
  let G : ℕ → SimpleGraph (Fin 2) := fun _ ↦ ⊤
  let lawX : Measure (EuclideanSpace ℝ (Fin 1)) := MeasureTheory.volume[|Δ]
  let P := mixedDeffuantMeasure G (fun _ : Fin 2 ↦ lawX)
  let _ : IsProbabilityMeasure lawX := isProbabilityMeasure_cond_volume_ball (by norm_num)
  let S_left := Metric.ball (EuclideanSpace.single (0 : Fin 1) (-17 / 4 : ℝ)) (3 / 4)
  let S_right := Metric.ball (EuclideanSpace.single (0 : Fin 1) (17 / 4 : ℝ)) (3 / 4)
  have hpos_left : 0 < lawX S_left :=
    cond_volume_ball_pos_of_subset (by norm_num)
      (ball_single_subset_ball_zero (by norm_num) (by norm_num))
  have hpos_right : 0 < lawX S_right :=
    cond_volume_ball_pos_of_subset (by norm_num)
      (ball_single_subset_ball_zero (by norm_num) (by norm_num))
  let R : Set (MixedDeffuantSample (Fin 2) (EuclideanSpace ℝ (Fin 1))) :=
    (fun ω ↦ canonicalInitOpinion ω 0) ⁻¹' S_left ∩
      (fun ω ↦ canonicalInitOpinion ω 1) ⁻¹' S_right
  have hR_pos : 0 < P R := by
    have hind : IndepFun (fun ω ↦ canonicalInitOpinion ω (0 : Fin 2))
        (fun ω ↦ canonicalInitOpinion ω (1 : Fin 2)) P :=
      (iIndepFun_canonicalInitOpinion G (fun _ : Fin 2 ↦ lawX)).indepFun (by decide)
    rw [hind.measure_inter_preimage_eq_mul _ _ measurableSet_ball measurableSet_ball,
      hasLaw_measure_preimage (hasLaw_canonicalInitOpinion_apply G (fun _ : Fin 2 ↦ lawX) 0)
        measurableSet_ball,
      hasLaw_measure_preimage (hasLaw_canonicalInitOpinion_apply G (fun _ : Fin 2 ↦ lawX) 1)
        measurableSet_ball]
    exact ENNReal.mul_pos hpos_left.ne' hpos_right.ne'
  refine hR_pos.trans_le (measure_mono fun ω ⟨h0, h1⟩ ↦ ?_)
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, norm_euclidean_fin_one] at h0 h1
  simp only [PiLp.sub_apply, PiLp.single_apply, ite_true] at h0 h1
  have hgap : 6 < ‖canonicalInitOpinion ω 0 - canonicalInitOpinion ω 1‖ := by
    rw [norm_euclidean_fin_one, PiLp.sub_apply]
    rw [abs_lt] at h0 h1
    rw [lt_abs]; right; linarith
  have hfin2 (u : Fin 2) : u = 0 ∨ u = 1 := by omega
  have hstay : ∀ n : ℕ, mixedDeffuantTrajectory 6 (fun _ ↦ 1 / 4)
      canonicalInitOpinion canonicalEdgeSel n ω = canonicalInitOpinion ω := by
    intro n
    induction n with
    | zero => rw [mixedDeffuantTrajectory_zero]
    | succ k ih =>
      rw [mixedDeffuantTrajectory_succ, ih]
      cases hsel : (canonicalEdgeSel k ω).edge with
      | none => exact mixedDeffuantStep_none 6 (1 / 4) (canonicalInitOpinion ω)
      | some e =>
        induction e using Sym2.ind with
        | _ u v =>
          rcases hfin2 u with rfl | rfl <;> rcases hfin2 v with rfl | rfl
          · exact mixedDeffuantStep_some_diag 6 (1 / 4) (canonicalInitOpinion ω) 0
          · exact mixedDeffuantStep_some_of_gt (1 / 4) hgap
          · exact mixedDeffuantStep_some_of_gt (1 / 4)
              (by rwa [norm_sub_rev] : 6 < ‖canonicalInitOpinion ω 1 - canonicalInitOpinion ω 0‖)
          · exact mixedDeffuantStep_some_diag 6 (1 / 4) (canonicalInitOpinion ω) 1
  rw [Set.mem_ofPred_eq, literalProfileSettlingTime_eq_top_iff]
  rintro ⟨n, hconn, -⟩
  rw [hstay n] at hconn
  obtain ⟨p⟩ := hconn 0 1
  cases p with
  | @cons _ w _ hadj _ =>
    rw [profileGraph_adj] at hadj
    rcases hfin2 w with rfl | rfl
    · exact ((⊤ : SimpleGraph (Fin 2)).loopless.irrefl 0 hadj.1).elim
    · linarith [hadj.2]

end SettlingTimes

/-! ### 3. Deterministic graph-path induction core and quantifier-order sharpness -/

section GraphPathInduction

section StaticGraph

variable {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]

/-- Along any connected graph `G_t` on finite `V`, if all opinions lie in `Metric.closedBall c r`,
every profile edge of `profileGraph G_t ε x` has length at most `η / Fintype.card V` with
`0 < η`, and anchor `i : V` satisfies `‖x i - c‖ ≤ ε - r - η`, then every agent `k : V` is at
distance at most `((Fintype.card V - 1 : ℕ) : ℝ) * (η / Fintype.card V)` from `x i`. -/
theorem norm_sub_anchor_le_of_connected_of_profile_le (G_t : SimpleGraph V) (hconn : G_t.Connected)
    (x : V → E) {c : E} {ε r η : ℝ} (hη_pos : 0 < η) (hx_rad : ∀ j : V, ‖x j - c‖ ≤ r)
    (hprof : ∀ j k : V, (profileGraph G_t ε x).Adj j k → ‖x j - x k‖ ≤ η / Fintype.card V)
    {i : V} (hi : ‖x i - c‖ ≤ ε - r - η) (k : V) :
    ‖x k - x i‖ ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * (η / Fintype.card V) := by
  classical
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcard_real : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hcard_pos
  let δ : ℝ := η / Fintype.card V
  have hδ_pos : 0 < δ := div_pos hη_pos hcard_real
  obtain ⟨p, hp⟩ := hconn.exists_isPath i k
  have hp_len : p.length < Fintype.card V := hp.length_lt
  have hind : ∀ m ≤ p.length, ‖x (p.getVert m) - x i‖ ≤ (m : ℝ) * δ := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [SimpleGraph.Walk.getVert_zero, sub_self, norm_zero, Nat.cast_zero, zero_mul]
    | succ m ih =>
      intro hm1
      have hm_lt : m < p.length := Nat.lt_of_succ_le hm1
      have hadj : G_t.Adj (p.getVert m) (p.getVert (m + 1)) := p.adj_getVert_succ hm_lt
      have hm_step : ‖x (p.getVert m) - x i‖ ≤ (m : ℝ) * δ := ih hm_lt.le
      have hm_card : (m : ℝ) < Fintype.card V := by exact_mod_cast hm_lt.trans hp_len
      have hmδ_lt : (m : ℝ) * δ < η := by
        calc
          (m : ℝ) * δ < (Fintype.card V : ℝ) * (η / Fintype.card V) :=
            mul_lt_mul_of_pos_right hm_card hδ_pos
          _ = η := mul_div_cancel₀ η hcard_real.ne'
      have hvi_le : ‖x (p.getVert (m + 1)) - x i‖ ≤ ε - η := by
        calc
          ‖x (p.getVert (m + 1)) - x i‖
            = ‖(x (p.getVert (m + 1)) - c) - (x i - c)‖ := by abel_nf
          _ ≤ ‖x (p.getVert (m + 1)) - c‖ + ‖x i - c‖ := norm_sub_le _ _
          _ ≤ r + (ε - r - η) := add_le_add (hx_rad (p.getVert (m + 1))) hi
          _ = ε - η := by ring
      have hedge_le_eps : ‖x (p.getVert m) - x (p.getVert (m + 1))‖ ≤ ε := by
        by_contra hgt
        push Not at hgt
        have htri : ‖x (p.getVert m) - x (p.getVert (m + 1))‖ ≤
            ‖x (p.getVert m) - x i‖ + ‖x (p.getVert (m + 1)) - x i‖ := by
          calc
            ‖x (p.getVert m) - x (p.getVert (m + 1))‖
              = ‖(x (p.getVert m) - x i) - (x (p.getVert (m + 1)) - x i)‖ := by abel_nf
            _ ≤ ‖x (p.getVert m) - x i‖ + ‖x (p.getVert (m + 1)) - x i‖ := norm_sub_le _ _
        linarith
      have hprof_adj : (profileGraph G_t ε x).Adj (p.getVert m) (p.getVert (m + 1)) :=
        profileGraph_adj.mpr ⟨hadj, hedge_le_eps⟩
      have hedge_le_δ : ‖x (p.getVert (m + 1)) - x (p.getVert m)‖ ≤ δ := by
        rw [norm_sub_rev]; exact hprof _ _ hprof_adj
      calc
        ‖x (p.getVert (m + 1)) - x i‖
          = ‖(x (p.getVert (m + 1)) - x (p.getVert m)) + (x (p.getVert m) - x i)‖ := by abel_nf
        _ ≤ ‖x (p.getVert (m + 1)) - x (p.getVert m)‖ + ‖x (p.getVert m) - x i‖ := norm_add_le _ _
        _ ≤ δ + (m : ℝ) * δ := add_le_add hedge_le_δ hm_step
        _ = ((m + 1 : ℕ) : ℝ) * δ := by push_cast; ring
  have hlen_le : (p.length : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_sub_one_of_lt hp_len
  calc
    ‖x k - x i‖ = ‖x (p.getVert p.length) - x i‖ := by rw [SimpleGraph.Walk.getVert_length]
    _ ≤ (p.length : ℝ) * δ := hind p.length le_rfl
    _ ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_right hlen_le hδ_pos.le

/-- Under the hypotheses of `norm_sub_anchor_le_of_connected_of_profile_le`, every social edge
`G_t.Adj j k` belongs to `profileGraph G_t ε x` and satisfies `‖x j - x k‖ ≤ η / Fintype.card V`. -/
theorem adj_norm_sub_le_of_connected_of_profile_le (G_t : SimpleGraph V) (hconn : G_t.Connected)
    (x : V → E) {c : E} {ε r η : ℝ} (hη_pos : 0 < η) (hx_rad : ∀ j : V, ‖x j - c‖ ≤ r)
    (hprof : ∀ j k : V, (profileGraph G_t ε x).Adj j k → ‖x j - x k‖ ≤ η / Fintype.card V)
    {i : V} (hi : ‖x i - c‖ ≤ ε - r - η) {j k : V} (hadj : G_t.Adj j k) :
    ‖x j - x k‖ ≤ η / Fintype.card V := by
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcard_real : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hcard_pos
  have hδ_pos : 0 < η / Fintype.card V := div_pos hη_pos hcard_real
  have hsub_lt : ((Fintype.card V - 1 : ℕ) : ℝ) < Fintype.card V := by
    exact_mod_cast Nat.sub_lt hcard_pos Nat.one_pos
  have hji_lt : ‖x j - x i‖ < η := by
    calc
      ‖x j - x i‖ ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * (η / Fintype.card V) :=
        norm_sub_anchor_le_of_connected_of_profile_le G_t hconn x hη_pos hx_rad hprof hi j
      _ < (Fintype.card V : ℝ) * (η / Fintype.card V) :=
        mul_lt_mul_of_pos_right hsub_lt hδ_pos
      _ = η := mul_div_cancel₀ η hcard_real.ne'
  have hik_le : ‖x i - x k‖ ≤ ε - η := by
    calc
      ‖x i - x k‖ = ‖(x i - c) - (x k - c)‖ := by abel_nf
      _ ≤ ‖x i - c‖ + ‖x k - c‖ := norm_sub_le _ _
      _ ≤ (ε - r - η) + r := add_le_add hi (hx_rad k)
      _ = ε - η := by ring
  have hjk_le_eps : ‖x j - x k‖ ≤ ε := by
    calc
      ‖x j - x k‖ = ‖(x j - x i) + (x i - x k)‖ := by abel_nf
      _ ≤ ‖x j - x i‖ + ‖x i - x k‖ := norm_add_le _ _
      _ ≤ η + (ε - η) := add_le_add hji_lt.le hik_le
      _ = ε := by ring
  exact hprof j k (profileGraph_adj.mpr ⟨hadj, hjk_le_eps⟩)

/-- Along any connected graph `H` on finite `V`, if `0 ≤ δ` and every edge `H.Adj j k` satisfies
`‖x j - x k‖ ≤ δ`, then every pair of agents `j, k : V` satisfies
`‖x j - x k‖ ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * δ`. -/
theorem norm_sub_le_of_connected_of_adj_le (H : SimpleGraph V) (hconn : H.Connected)
    (x : V → E) {δ : ℝ} (hδ : 0 ≤ δ) (hadj_le : ∀ j k : V, H.Adj j k → ‖x j - x k‖ ≤ δ)
    (j k : V) :
    ‖x j - x k‖ ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * δ := by
  classical
  obtain ⟨q, hq⟩ := hconn.exists_isPath j k
  have hq_len : q.length < Fintype.card V := hq.length_lt
  have hind : ∀ m ≤ q.length, ‖x j - x (q.getVert m)‖ ≤ (m : ℝ) * δ := by
    intro m
    induction m with
    | zero =>
      intro _; rw [SimpleGraph.Walk.getVert_zero, sub_self, norm_zero, Nat.cast_zero, zero_mul]
    | succ m ih =>
      intro hm1
      have hm_lt : m < q.length := Nat.lt_of_succ_le hm1
      calc
        ‖x j - x (q.getVert (m + 1))‖
          = ‖(x j - x (q.getVert m)) + (x (q.getVert m) - x (q.getVert (m + 1)))‖ := by abel_nf
        _ ≤ ‖x j - x (q.getVert m)‖ + ‖x (q.getVert m) - x (q.getVert (m + 1))‖ := norm_add_le _ _
        _ ≤ (m : ℝ) * δ + δ := add_le_add (ih hm_lt.le) (hadj_le _ _ (q.adj_getVert_succ hm_lt))
        _ = ((m + 1 : ℕ) : ℝ) * δ := by push_cast; ring
  have hlen_le : (q.length : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_sub_one_of_lt hq_len
  calc
    ‖x j - x k‖ = ‖x j - x (q.getVert q.length)‖ := by rw [SimpleGraph.Walk.getVert_length]
    _ ≤ (q.length : ℝ) * δ := hind q.length le_rfl
    _ ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_right hlen_le hδ

/-- Along any connected graph `G_t` on finite `V`, if all opinions lie in `Metric.closedBall c r`,
every profile edge of `profileGraph G_t ε x` has length at most `η / Fintype.card V` with
`0 < η`, and some anchor `i : V` satisfies `‖x i - c‖ ≤ ε - r - η`, then every pair of agents
`j, k : V` satisfies `‖x j - x k‖ ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * (η / Fintype.card V)`. -/
theorem norm_sub_le_of_connected_of_profile_le (G_t : SimpleGraph V) (hconn : G_t.Connected)
    (x : V → E) {c : E} {ε r η : ℝ} (hη_pos : 0 < η) (hx_rad : ∀ j : V, ‖x j - c‖ ≤ r)
    (hprof : ∀ j k : V, (profileGraph G_t ε x).Adj j k → ‖x j - x k‖ ≤ η / Fintype.card V)
    {i : V} (hi : ‖x i - c‖ ≤ ε - r - η) (j k : V) :
    ‖x j - x k‖ ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * (η / Fintype.card V) :=
  norm_sub_le_of_connected_of_adj_le G_t hconn x (div_nonneg hη_pos.le (Nat.cast_nonneg _))
    (fun _ _ huv ↦
      adj_norm_sub_le_of_connected_of_profile_le G_t hconn x hη_pos hx_rad hprof hi huv) j k

/-- Under the hypotheses of `norm_sub_le_of_connected_of_profile_le`, the configuration `x` is
`η`-trivial. -/
theorem isDeltaTrivial_of_connected_of_profile_le (G_t : SimpleGraph V) (hconn : G_t.Connected)
    (x : V → E) {c : E} {ε r η : ℝ} (hη_pos : 0 < η) (hx_rad : ∀ j : V, ‖x j - c‖ ≤ r)
    (hprof : ∀ j k : V, (profileGraph G_t ε x).Adj j k → ‖x j - x k‖ ≤ η / Fintype.card V)
    {i : V} (hi : ‖x i - c‖ ≤ ε - r - η) :
    IsDeltaTrivial η x := by
  rw [isDeltaTrivial_iff]
  intro j k
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcard_real : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hcard_pos
  have hsub_le : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Nat.sub_le (Fintype.card V) 1
  calc
    ‖x j - x k‖ ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * (η / Fintype.card V) :=
      norm_sub_le_of_connected_of_profile_le G_t hconn x hη_pos hx_rad hprof hi j k
    _ ≤ (Fintype.card V : ℝ) * (η / Fintype.card V) :=
      mul_le_mul_of_nonneg_right hsub_le (div_nonneg hη_pos.le hcard_real.le)
    _ = η := mul_div_cancel₀ η hcard_real.ne'

/-- Under the hypotheses of `norm_sub_le_of_connected_of_profile_le`, the configuration `x` is
`ε`-trivial. -/
theorem isDeltaTrivial_eps_of_connected_of_profile_le (G_t : SimpleGraph V) (hconn : G_t.Connected)
    (x : V → E) {c : E} {ε r η : ℝ} (hη_pos : 0 < η) (hx_rad : ∀ j : V, ‖x j - c‖ ≤ r)
    (hprof : ∀ j k : V, (profileGraph G_t ε x).Adj j k → ‖x j - x k‖ ≤ η / Fintype.card V)
    {i : V} (hi : ‖x i - c‖ ≤ ε - r - η) :
    IsDeltaTrivial ε x := by
  have hr_nonneg : 0 ≤ r := (norm_nonneg _).trans (hx_rad i)
  have hxi_nonneg : 0 ≤ ‖x i - c‖ := norm_nonneg _
  exact (isDeltaTrivial_of_connected_of_profile_le G_t hconn x hη_pos hx_rad hprof hi).mono
    (by linarith)

end StaticGraph

section TrajectoryPropagation

variable {Ω : Type v} {V E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If every initial opinion `x₀ ω j` lies within radius `r` of `c` and `∀ t, μ t ∈ [0, 1 / 2]`,
then every agent's opinion along `mixedDeffuantTrajectory` remains within radius `r` of `c` at
all times `t : ℕ`. -/
theorem norm_mixedDeffuantTrajectory_sub_le_of_init (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) {x₀ : Ω → V → E}
    (sel : ℕ → Ω → SocialSelection V) {c : E} {r : ℝ} {ω : Ω}
    (hx₀ : ∀ j : V, ‖x₀ ω j - c‖ ≤ r) (t : ℕ) (j : V) :
    ‖mixedDeffuantTrajectory ε μ x₀ sel t ω j - c‖ ≤ r := by
  have hmem := mixedDeffuantTrajectory_apply_mem_convexHull ε
    (fun k ↦ ⟨(hμ k).1, (hμ k).2.trans (by norm_num)⟩) x₀ sel t ω j
  have hsub : convexHull ℝ (Set.range (x₀ ω)) ⊆ Metric.closedBall c r := by
    refine convexHull_min ?_ (convex_closedBall c r)
    rintro _ ⟨u, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hx₀ u
  have hball := hsub hmem
  rwa [Metric.mem_closedBall, dist_eq_norm] at hball

/-- If at time `n` the social graph `G n` is connected, all opinions lie within radius `r` of `c`,
every profile edge at time `n` has length at most `η / Fintype.card V` (`0 < η`), and some agent
`i` satisfies `‖x n ω i - c‖ ≤ ε - r - η`, then under `∀ t, μ t ∈ [0, 1 / 2]` the trajectory is
`ε`-trivial at all subsequent times `s ≥ n`. -/
theorem isDeltaTrivial_mixedDeffuantTrajectory_of_connected_of_profile_le [Fintype V]
    (G : ℕ → SimpleGraph V) {ε r η : ℝ} {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} {c : E} {ω : Ω} {n : ℕ}
    (hconn : (G n).Connected) (hη_pos : 0 < η)
    (hx_rad : ∀ j : V, ‖mixedDeffuantTrajectory ε μ x₀ sel n ω j - c‖ ≤ r)
    (hprof : ∀ j k : V,
      (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)).Adj j k →
        ‖mixedDeffuantTrajectory ε μ x₀ sel n ω j -
          mixedDeffuantTrajectory ε μ x₀ sel n ω k‖ ≤ η / Fintype.card V)
    {i : V} (hi : ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i - c‖ ≤ ε - r - η)
    {s : ℕ} (hns : n ≤ s) :
    IsDeltaTrivial ε (mixedDeffuantTrajectory ε μ x₀ sel s ω) := by
  have hn_triv := isDeltaTrivial_eps_of_connected_of_profile_le (G n) hconn
    (mixedDeffuantTrajectory ε μ x₀ sel n ω) hη_pos hx_rad hprof hi
  exact isDeltaTrivial_mixedDeffuantTrajectory_of_le ε
    (fun k ↦ ⟨(hμ k).1, (hμ k).2.trans (by norm_num)⟩) hns hn_triv

/-- Under the hypotheses of `isDeltaTrivial_mixedDeffuantTrajectory_of_connected_of_profile_le`,
the profile graph collapses to the social graph `G s` at every time `s ≥ n`. -/
theorem profileGraph_mixedDeffuantTrajectory_eq_of_connected_of_profile_le [Fintype V]
    (G : ℕ → SimpleGraph V) {ε r η : ℝ} {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} {c : E} {ω : Ω} {n : ℕ}
    (hconn : (G n).Connected) (hη_pos : 0 < η)
    (hx_rad : ∀ j : V, ‖mixedDeffuantTrajectory ε μ x₀ sel n ω j - c‖ ≤ r)
    (hprof : ∀ j k : V,
      (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)).Adj j k →
        ‖mixedDeffuantTrajectory ε μ x₀ sel n ω j -
          mixedDeffuantTrajectory ε μ x₀ sel n ω k‖ ≤ η / Fintype.card V)
    {i : V} (hi : ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i - c‖ ≤ ε - r - η)
    {s : ℕ} (hns : n ≤ s) :
    profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω) = G s :=
  profileGraph_eq_of_isDeltaTrivial (G s)
    (isDeltaTrivial_mixedDeffuantTrajectory_of_connected_of_profile_le G hμ hconn hη_pos
      hx_rad hprof hi hns)

end TrajectoryPropagation

/-! ### Quantifier-order sharpness on the 3-vertex path graph `SimpleGraph.pathGraph 3` -/

private lemma mixedDeffuantStep_some_eq_self_of_eq {V E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (ε μ : ℝ) (x : V → E) {u v : V} (heq : x u = x v) :
    mixedDeffuantStep ε μ x (Option.some s(u, v)) = x := by
  classical
  by_cases huv : u = v
  · subst huv; exact mixedDeffuantStep_some_diag ε μ x u
  · by_cases hle : ‖x u - x v‖ ≤ ε
    · ext k
      by_cases hku : k = u
      · subst hku
        rw [mixedDeffuantStep_some_left_of_le μ huv hle, heq, sub_self, smul_zero, add_zero]
      · by_cases hkv : k = v
        · subst hkv
          rw [mixedDeffuantStep_some_right_of_le μ huv hle, heq, sub_self, smul_zero, add_zero]
        · exact mixedDeffuantStep_some_other ε μ x hku hkv
    · push Not at hle; exact mixedDeffuantStep_some_of_gt μ hle

private lemma measure_pathGraph3_box_sel_pos {d : ℝ} (hd_pos : 0 < d) (hd_le_one : d ≤ 1) :
    let lawX := MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 5]
    let G : ℕ → SimpleGraph (Fin 3) := fun _ ↦ SimpleGraph.pathGraph 3
    let B : Fin 3 → Set (EuclideanSpace ℝ (Fin 1)) :=
      ![Metric.ball (EuclideanSpace.single 0 (1 - 3 * d / 16)) (d / 16),
        Metric.ball (EuclideanSpace.single 0 (1 + 9 * d / 16)) (d / 16),
        Metric.ball (EuclideanSpace.single 0 (-5 + d / 32)) (d / 32)]
    0 < mixedDeffuantMeasure G (fun _ : Fin 3 ↦ lawX)
      (canonicalInitOpinion ⁻¹' Set.pi Set.univ B ∩
        (canonicalEdgeSel 0) ⁻¹' {SocialSelection.some s(0, 1)}) := by
  dsimp only
  let lawX := MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 5]
  let G : ℕ → SimpleGraph (Fin 3) := fun _ ↦ SimpleGraph.pathGraph 3
  let _ : IsProbabilityMeasure lawX := isProbabilityMeasure_cond_volume_ball (by norm_num)
  let B₀ := Metric.ball (EuclideanSpace.single (0 : Fin 1) (1 - 3 * d / 16)) (d / 16)
  let B₁ := Metric.ball (EuclideanSpace.single (0 : Fin 1) (1 + 9 * d / 16)) (d / 16)
  let B₂ := Metric.ball (EuclideanSpace.single (0 : Fin 1) (-5 + d / 32)) (d / 32)
  have hpos₀ : 0 < lawX B₀ := cond_volume_ball_pos_of_subset (by positivity)
    (ball_single_subset_ball_zero (by linarith) (by linarith))
  have hpos₁ : 0 < lawX B₁ := cond_volume_ball_pos_of_subset (by positivity)
    (ball_single_subset_ball_zero (by linarith) (by linarith))
  have hpos₂ : 0 < lawX B₂ := cond_volume_ball_pos_of_subset (by positivity)
    (ball_single_subset_ball_zero (by linarith) (by linarith))
  let B : Fin 3 → Set (EuclideanSpace ℝ (Fin 1)) := ![B₀, B₁, B₂]
  have hfin3 (u : Fin 3) : u = 0 ∨ u = 1 ∨ u = 2 := by omega
  have hB_meas : ∀ j : Fin 3, MeasurableSet (B j) := fun j ↦ by
    rcases hfin3 j with rfl | rfl | rfl <;> exact measurableSet_ball
  let S_init : Set (Fin 3 → EuclideanSpace ℝ (Fin 1)) := Set.pi Set.univ B
  let P := mixedDeffuantMeasure G (fun _ : Fin 3 ↦ lawX)
  have hproc := isMixedDeffuantProcess_mixedDeffuantMeasure G (fun _ : Fin 3 ↦ lawX)
  rw [(hproc.indepFun_x₀_sel_at 0).measure_inter_preimage_eq_mul _ _
    (MeasurableSet.univ_pi hB_meas) MeasurableSet.of_discrete]
  have hpre_init : canonicalInitOpinion ⁻¹' S_init =
      ⋂ j ∈ (Finset.univ : Finset (Fin 3)), (fun ω ↦ canonicalInitOpinion ω j) ⁻¹' B j := by
    ext ω; simp [S_init]
  have hinit_eq : P (canonicalInitOpinion ⁻¹' S_init) =
      ∏ j : Fin 3, P ((fun ω ↦ canonicalInitOpinion ω j) ⁻¹' B j) := by
    rw [hpre_init]
    exact (iIndepFun_canonicalInitOpinion G (fun _ : Fin 3 ↦ lawX)).meas_biInter
      (S := Finset.univ) fun j _ ↦ ⟨B j, hB_meas j, rfl⟩
  have hinit_pos : 0 < P (canonicalInitOpinion ⁻¹' S_init) := by
    rw [hinit_eq, Fin.prod_univ_three]
    simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hasLaw_measure_preimage
          (hasLaw_canonicalInitOpinion_apply G (fun _ : Fin 3 ↦ lawX) 0) measurableSet_ball,
        hasLaw_measure_preimage
          (hasLaw_canonicalInitOpinion_apply G (fun _ : Fin 3 ↦ lawX) 1) measurableSet_ball,
        hasLaw_measure_preimage
          (hasLaw_canonicalInitOpinion_apply G (fun _ : Fin 3 ↦ lawX) 2) measurableSet_ball]
    exact ENNReal.mul_pos (ENNReal.mul_pos hpos₀.ne' hpos₁.ne').ne' hpos₂.ne'
  have hadj01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by
    rw [SimpleGraph.pathGraph_adj]; left; rfl
  have hsel_pos : 0 < P ((canonicalEdgeSel 0) ⁻¹' {SocialSelection.some s(0, 1)}) := by
    rw [hasLaw_measure_preimage (hproc.hasLaw_sel 0) MeasurableSet.of_discrete]
    exact (by simp : (0 : ℝ≥0∞) < ((Fintype.card (Fin 3)).choose 2 : ℝ≥0∞)⁻¹).trans_le
      (inv_choose_two_le_socialEdgeStepMeasure_of_adj hadj01)
  exact ENNReal.mul_pos hinit_pos.ne' hsel_pos.ne'

/-- On the connected 3-vertex path graph `SimpleGraph.pathGraph 3` (`0 ~ 1`, `1 ~ 2`), with
`E = EuclideanSpace ℝ (Fin 1)`, `Δ = Metric.ball 0 5` (`r = 5`), `ε = 6`, `μ t = 1 / 2`, and
product measure `P = mixedDeffuantMeasure (fun _ ↦ SimpleGraph.pathGraph 3) (fun _ ↦ volume[|Δ])`,
for every `δ > 0` there exists `η ∈ Set.Ioo 0 (6 - 5)` such that with strictly positive probability
all initial opinions lie in `Metric.closedBall 0 5`, `socialProfileSettlingTime = 0`, and some
agent starts within `6 - 5 - η` of `0`, yet consensus fails (`ω ∉ consensusEvent`). In particular,
no single `δ > 0` satisfies the inclusion across all `η ∈ Set.Ioo 0 (6 - 5)`. -/
theorem not_exists_uniform_delta_for_all_eta :
    let Δ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 5
    let G : ℕ → SimpleGraph (Fin 3) := fun _ ↦ SimpleGraph.pathGraph 3
    let lawX : Measure (EuclideanSpace ℝ (Fin 1)) := MeasureTheory.volume[|Δ]
    let P := mixedDeffuantMeasure G (fun _ : Fin 3 ↦ lawX)
    (∀ δ > 0, ∃ η ∈ Set.Ioo (0 : ℝ) (6 - 5),
      0 < P ({ω : MixedDeffuantSample (Fin 3) (EuclideanSpace ℝ (Fin 1)) |
        (∀ j : Fin 3, canonicalInitOpinion ω j ∈ Metric.closedBall 0 5) ∧
        socialProfileSettlingTime G 6 (fun _ ↦ 1 / 2)
          canonicalInitOpinion canonicalEdgeSel δ ω = 0 ∧
        ∃ i : Fin 3,
          ‖mixedDeffuantTrajectory 6 (fun _ ↦ 1 / 2)
            canonicalInitOpinion canonicalEdgeSel 0 ω i - 0‖ ≤ 6 - 5 - η} \
        consensusEvent 6 (fun _ ↦ 1 / 2) canonicalInitOpinion canonicalEdgeSel)) ∧
    ¬ ∃ δ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) (6 - 5),
      {ω : MixedDeffuantSample (Fin 3) (EuclideanSpace ℝ (Fin 1)) |
        (∀ j : Fin 3, canonicalInitOpinion ω j ∈ Metric.closedBall 0 5) ∧
        socialProfileSettlingTime G 6 (fun _ ↦ 1 / 2)
          canonicalInitOpinion canonicalEdgeSel δ ω = 0 ∧
        ∃ i : Fin 3,
          ‖mixedDeffuantTrajectory 6 (fun _ ↦ 1 / 2)
            canonicalInitOpinion canonicalEdgeSel 0 ω i - 0‖ ≤ 6 - 5 - η} ⊆
        consensusEvent 6 (fun _ ↦ 1 / 2) canonicalInitOpinion canonicalEdgeSel := by
  dsimp only
  let Δ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 5
  let G : ℕ → SimpleGraph (Fin 3) := fun _ ↦ SimpleGraph.pathGraph 3
  let lawX : Measure (EuclideanSpace ℝ (Fin 1)) := MeasureTheory.volume[|Δ]
  let P := mixedDeffuantMeasure G (fun _ : Fin 3 ↦ lawX)
  have hmain : ∀ δ > 0, ∃ η ∈ Set.Ioo (0 : ℝ) (6 - 5),
      0 < P ({ω : MixedDeffuantSample (Fin 3) (EuclideanSpace ℝ (Fin 1)) |
        (∀ j : Fin 3, canonicalInitOpinion ω j ∈ Metric.closedBall 0 5) ∧
        socialProfileSettlingTime G 6 (fun _ ↦ 1 / 2)
          canonicalInitOpinion canonicalEdgeSel δ ω = 0 ∧
        ∃ i : Fin 3,
          ‖mixedDeffuantTrajectory 6 (fun _ ↦ 1 / 2)
            canonicalInitOpinion canonicalEdgeSel 0 ω i - 0‖ ≤ 6 - 5 - η} \
        consensusEvent 6 (fun _ ↦ 1 / 2) canonicalInitOpinion canonicalEdgeSel) := by
    intro δ hδ
    let d : ℝ := min δ 1
    have hd_pos : 0 < d := lt_min hδ zero_lt_one
    have hd_le_δ : d ≤ δ := min_le_left δ 1
    have hd_le_one : d ≤ 1 := min_le_right δ 1
    let η : ℝ := d / 8
    refine ⟨η, ⟨by positivity, by dsimp [η]; linarith⟩, ?_⟩
    let B₀ := Metric.ball (EuclideanSpace.single (0 : Fin 1) (1 - 3 * d / 16)) (d / 16)
    let B₁ := Metric.ball (EuclideanSpace.single (0 : Fin 1) (1 + 9 * d / 16)) (d / 16)
    let B₂ := Metric.ball (EuclideanSpace.single (0 : Fin 1) (-5 + d / 32)) (d / 32)
    have hfin3 (u : Fin 3) : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    refine (measure_pathGraph3_box_sel_pos hd_pos hd_le_one).trans_le
      (measure_mono fun ω ⟨hinit, hsel0⟩ ↦ ?_)
    have h0B : canonicalInitOpinion ω 0 ∈ B₀ := hinit 0 (Set.mem_univ 0)
    have h1B : canonicalInitOpinion ω 1 ∈ B₁ := hinit 1 (Set.mem_univ 1)
    have h2B : canonicalInitOpinion ω 2 ∈ B₂ := hinit 2 (Set.mem_univ 2)
    have hclosed : ∀ j : Fin 3, canonicalInitOpinion ω j ∈ Metric.closedBall 0 5 := fun j ↦ by
      rcases hfin3 j with rfl | rfl | rfl
      · exact Metric.ball_subset_closedBall
          (ball_single_subset_ball_zero (by linarith) (by linarith) h0B)
      · exact Metric.ball_subset_closedBall
          (ball_single_subset_ball_zero (by linarith) (by linarith) h1B)
      · exact Metric.ball_subset_closedBall
          (ball_single_subset_ball_zero (by linarith) (by linarith) h2B)
    rw [Metric.mem_ball, dist_eq_norm, norm_euclidean_fin_one] at h0B h1B h2B
    simp only [PiLp.sub_apply, PiLp.single_apply, ite_true] at h0B h1B h2B
    rw [abs_lt] at h0B h1B h2B
    have h01_le_δ : ‖canonicalInitOpinion ω 0 - canonicalInitOpinion ω 1‖ ≤ δ := by
      rw [norm_euclidean_fin_one, PiLp.sub_apply, abs_le]; constructor <;> linarith
    have h01_le_6 : ‖canonicalInitOpinion ω 0 - canonicalInitOpinion ω 1‖ ≤ 6 := by
      rw [norm_euclidean_fin_one, PiLp.sub_apply, abs_le]; constructor <;> linarith
    have h12_gt_6 : 6 < ‖canonicalInitOpinion ω 1 - canonicalInitOpinion ω 2‖ := by
      rw [norm_euclidean_fin_one, PiLp.sub_apply, lt_abs]; left; linarith
    let x₁ := mixedDeffuantTrajectory 6 (fun _ ↦ 1 / 2)
      canonicalInitOpinion canonicalEdgeSel 1 ω
    have hsel0_eq : (canonicalEdgeSel 0 ω).edge = Option.some s(0, 1) := by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hsel0
      rw [hsel0, SocialSelection.edge_some]
    have hx₁_0 : x₁ 0 = canonicalInitOpinion ω 0 +
        (1 / 2 : ℝ) • (canonicalInitOpinion ω 1 - canonicalInitOpinion ω 0) := by
      dsimp [x₁]; rw [mixedDeffuantTrajectory_succ, mixedDeffuantTrajectory_zero, hsel0_eq]
      exact mixedDeffuantStep_some_left_of_le (1 / 2) (by decide) h01_le_6
    have hx₁_1 : x₁ 1 = x₁ 0 := by
      dsimp [x₁]
      rw [mixedDeffuantTrajectory_succ, mixedDeffuantTrajectory_zero, hsel0_eq,
        mixedDeffuantStep_some_left_of_le (1 / 2) (by decide) h01_le_6,
        mixedDeffuantStep_some_right_of_le (1 / 2) (by decide) h01_le_6]
      ext k; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have hx₁_2 : x₁ 2 = canonicalInitOpinion ω 2 := by
      dsimp [x₁]; rw [mixedDeffuantTrajectory_succ, mixedDeffuantTrajectory_zero, hsel0_eq]
      exact mixedDeffuantStep_some_other 6 (1 / 2) (canonicalInitOpinion ω) (by decide) (by decide)
    have hx₁_02_gt : 6 < ‖x₁ 0 - x₁ 2‖ := by
      rw [hx₁_0, hx₁_2, norm_euclidean_fin_one]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [lt_abs]; left; linarith
    have hx₁_cases (u v : Fin 3) : x₁ u = x₁ v ∨ 6 < ‖x₁ u - x₁ v‖ := by
      rcases hfin3 u with rfl | rfl | rfl <;> rcases hfin3 v with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl hx₁_1.symm
      · exact Or.inr hx₁_02_gt
      · exact Or.inl hx₁_1
      · exact Or.inl rfl
      · exact Or.inr (hx₁_1 ▸ hx₁_02_gt)
      · exact Or.inr (by rwa [norm_sub_rev])
      · exact Or.inr (by rw [norm_sub_rev, hx₁_1]; exact hx₁_02_gt)
      · exact Or.inl rfl
    have hstay : ∀ s ≥ 1, mixedDeffuantTrajectory 6 (fun _ ↦ 1 / 2)
        canonicalInitOpinion canonicalEdgeSel s ω = x₁ := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => rfl
      | succ k _ ih =>
        rw [mixedDeffuantTrajectory_succ, ih]
        cases hsel : (canonicalEdgeSel k ω).edge with
        | none => exact mixedDeffuantStep_none 6 (1 / 2) x₁
        | some e =>
          induction e using Sym2.ind with
          | _ u v =>
            rcases hx₁_cases u v with heq | hgt
            · exact mixedDeffuantStep_some_eq_self_of_eq 6 (1 / 2) x₁ heq
            · exact mixedDeffuantStep_some_of_gt (1 / 2) hgt
    have hT0 : socialProfileSettlingTime G 6 (fun _ ↦ 1 / 2)
        canonicalInitOpinion canonicalEdgeSel δ ω = 0 := by
      refine le_antisymm ?_ (by simp)
      refine socialProfileSettlingTime_le_of_connected
        (SimpleGraph.connected_pathGraph.mpr (by decide)) fun s _ u v hadj ↦ ?_
      rw [profileGraph_adj] at hadj
      rcases s.eq_zero_or_pos with rfl | hs_pos
      · rw [mixedDeffuantTrajectory_zero] at hadj ⊢
        rcases hfin3 u with rfl | rfl | rfl <;> rcases hfin3 v with rfl | rfl | rfl <;>
          simp only [G, SimpleGraph.pathGraph_adj] at hadj
        · omega
        · exact h01_le_δ
        · omega
        · rw [norm_sub_rev]; exact h01_le_δ
        · omega
        · linarith [hadj.2]
        · omega
        · rw [norm_sub_rev] at hadj; linarith [hadj.2]
        · omega
      · rw [hstay s hs_pos] at hadj ⊢
        rcases hx₁_cases u v with heq | hgt
        · rw [heq, sub_self, norm_zero]; exact hδ.le
        · linarith [hadj.2]
    have hanchor : ∃ i : Fin 3, ‖mixedDeffuantTrajectory 6 (fun _ ↦ 1 / 2)
        canonicalInitOpinion canonicalEdgeSel 0 ω i - 0‖ ≤ 6 - 5 - η := by
      refine ⟨0, ?_⟩
      rw [mixedDeffuantTrajectory_zero, sub_zero, norm_euclidean_fin_one, abs_le]
      dsimp [η]; constructor <;> linarith
    have hnot_cons : ω ∉ consensusEvent 6 (fun _ ↦ 1 / 2)
        canonicalInitOpinion canonicalEdgeSel := by
      rw [mem_consensusEvent_iff_forall_pos_exists (fun _ ↦ ⟨by norm_num, le_rfl⟩)]
      intro hall
      obtain ⟨t, ht⟩ := hall 1 zero_lt_one
      have ht' := isDeltaTrivial_mixedDeffuantTrajectory_of_le 6
        (fun _ ↦ ⟨by norm_num, by norm_num⟩) (le_max_left t 1) ht
      rw [hstay (max t 1) (le_max_right t 1), isDeltaTrivial_iff] at ht'
      linarith [ht' 0 2]
    exact ⟨⟨hclosed, hT0, hanchor⟩, hnot_cons⟩
  refine ⟨hmain, ?_⟩
  rintro ⟨δ, hδ, hsub⟩
  obtain ⟨η, hη, hpos⟩ := hmain δ hδ
  obtain ⟨ω, hωA, hωC⟩ := nonempty_of_measure_ne_zero hpos.ne'
  exact hωC (hsub η hη hωA)

end GraphPathInduction

end Papers.arxiv_2112_02956
