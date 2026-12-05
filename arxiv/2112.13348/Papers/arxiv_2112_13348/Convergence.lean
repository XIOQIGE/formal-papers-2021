/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Mixed Hegselmann-Krause
   Dynamics II", arXiv:2112.13348, https://arxiv.org/abs/2112.13348, DOI:
   https://doi.org/10.3934/dcdsb.2022200. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13348.Models
public import Papers.arxiv_2112_13348.EnergyAndSpectral
public import Papers.arxiv_2112_13348.TypeSymmetricLyapunov

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration

/-!
# Finite-Time Componentwise $\delta$-Triviality, Asymptotic Stability, and Consensus

This module formalizes the main convergence results of Section 2 of Hsin-Lun Li,
*Mixed Hegselmann-Krause Dynamics II* (`arXiv:2112.13348`,
`main.tex`, Theorem 5 `\label{Thm:fin}`, Corollary 6
`\label{cor:asym}`, and Corollary 7 `\label{cor:consensus}`), together with their specializations
to the synchronous Hegselmann–Krause, asynchronous Hegselmann–Krause, and Deffuant models.

## Main declarations

- **Pathwise consensus criterion (Corollary 7 `\label{cor:consensus}`)**:
  `Papers.arxiv_2112_13348.tendsto_maxDist_zero_of_eventually_allComponentsDeltaTrivial`,
  `Papers.arxiv_2112_13348.tendsto_maxDist_zero_of_isDeltaTrivial_init_of_frequently_connected`,
  `Papers.arxiv_2112_13348.limsup_maxActiveStubbornness_lt_one_of_iSup_lt_one`.
- **Group-interaction convergence on arbitrary constant social graphs `G : SimpleGraph V`**
  (combining the generalized graph energy `graphClippedEnergy`, independent factorization of
  `(1 - α_i(t)) ^ 2`, Lemma 13 at `α = 0`, and the First Borel–Cantelli lemma — covering both
  synchronous and asynchronous Hegselmann–Krause without full-participation or completeness
  assumptions):
  `Papers.arxiv_2112_13348.sum_norm_sub_mixedHKStep_sq_gt_of_not_allComponentsDeltaTrivial`,
  `Papers.arxiv_2112_13348.eventually_allComponentsDeltaTrivial_ae_of_group_const`,
  `Papers.arxiv_2112_13348.hittingTime_lt_top_ae_of_group_const`,
  `Papers.arxiv_2112_13348.tendsto_maxDist_zero_ae_of_group_const`,
  `Papers.arxiv_2112_13348.eventually_allComponentsDeltaTrivial_ae_asyncHK`,
  `Papers.arxiv_2112_13348.hittingTime_lt_top_ae_asyncHK`,
  `Papers.arxiv_2112_13348.tendsto_maxDist_zero_ae_asyncHK`,
  `Papers.arxiv_2112_13348.tendsto_maxDist_zero_ae_syncHK`.
- **Group-interaction convergence on arbitrary time-varying social graphs `G : ℕ → SimpleGraph V`**
  (full generality of `main.tex` via the expected `coordWeightedEnergy` Lyapunov drop, covering
  both synchronous and asynchronous Hegselmann–Krause without full-participation assumptions):
  `Papers.arxiv_2112_13348.eventually_allComponentsDeltaTrivial_ae_of_group`,
  `Papers.arxiv_2112_13348.hittingTime_lt_top_ae_of_group`,
  `Papers.arxiv_2112_13348.tendsto_maxDist_zero_ae_of_group`,
  `Papers.arxiv_2112_13348.eventually_allComponentsDeltaTrivial_ae_asyncHK_timeVarying`,
  `Papers.arxiv_2112_13348.hittingTime_lt_top_ae_asyncHK_timeVarying`,
  `Papers.arxiv_2112_13348.tendsto_maxDist_zero_ae_asyncHK_timeVarying`,
  `Papers.arxiv_2112_13348.eventually_allComponentsDeltaTrivial_syncHK_timeVarying`,
  `Papers.arxiv_2112_13348.tendsto_maxDist_zero_syncHK_timeVarying`,
  `Papers.arxiv_2112_13348.tendsto_maxDist_zero_ae_syncHK_timeVarying`.
- **Pair-interaction and Deffuant convergence on arbitrary time-varying social graphs with
  arbitrary asymmetric agent-dependent rates** (full generality of `main.tex` via
  `coordWeightedEnergy`):
  `Papers.arxiv_2112_13348.eventually_allComponentsDeltaTrivial_ae_of_pair`,
  `Papers.arxiv_2112_13348.hittingTime_lt_top_ae_of_pair`,
  `Papers.arxiv_2112_13348.tendsto_maxDist_zero_ae_of_pair`,
  `Papers.arxiv_2112_13348.eventually_allComponentsDeltaTrivial_ae_deffuant`,
  `Papers.arxiv_2112_13348.hittingTime_lt_top_ae_deffuant`,
  `Papers.arxiv_2112_13348.tendsto_maxDist_zero_ae_deffuant_fin_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.13348`):
- Theorem 5 (`\label{Thm:fin}`, `main.tex`, lines 154–157, 256–284):
  `hittingTime_lt_top_ae_of_group_const`, `hittingTime_lt_top_ae_of_group`,
  `hittingTime_lt_top_ae_of_pair`, `hittingTime_lt_top_ae_asyncHK`,
  `hittingTime_lt_top_ae_asyncHK_timeVarying`, `hittingTime_lt_top_ae_deffuant`.
- Corollary 6 (`\label{cor:asym}`, `main.tex`, lines 160–163, 286–301):
  `eventually_allComponentsDeltaTrivial_ae_of_group_const`,
  `eventually_allComponentsDeltaTrivial_ae_of_group`,
  `eventually_allComponentsDeltaTrivial_ae_of_pair`,
  `eventually_allComponentsDeltaTrivial_ae_asyncHK`,
  `eventually_allComponentsDeltaTrivial_ae_asyncHK_timeVarying`,
  `eventually_allComponentsDeltaTrivial_ae_deffuant`.
- Corollary 7 (`\label{cor:consensus}`, `main.tex`, lines 164–167):
  `tendsto_maxDist_zero_of_eventually_allComponentsDeltaTrivial`,
  `tendsto_maxDist_zero_ae_of_group_const`, `tendsto_maxDist_zero_ae_of_group`,
  `tendsto_maxDist_zero_ae_of_pair`, `tendsto_maxDist_zero_ae_syncHK`,
  `tendsto_maxDist_zero_ae_asyncHK`, `tendsto_maxDist_zero_ae_asyncHK_timeVarying`,
  `tendsto_maxDist_zero_ae_syncHK_timeVarying`, `tendsto_maxDist_zero_ae_deffuant_fin_two`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2112_13348/README.md` and
`Papers.arxiv_2112_13348.ErrataCounterexamples`:
1. In `main.tex` line 120, the pair-interaction active set uses `α_i < 1 ∨ α_j < 1` instead of
   `α_i < 1 ∧ α_j < 1` (`matchingVerts (U t ω) = {i | α t ω i < 1}` in `IsPairMixedHK`).
2. In `main.tex` lines 176–181 (Lemma 8) and line 263 (Equation `(2)`), the unweighted clipped
energy `Z(t)` fails to be nonincreasing on incomplete or
   time-varying update graphs. Here, constant-graph group interaction is proved via the generalized
   graph energy `graphClippedEnergy` and independent expectation factorization, while full
   time-varying group interaction and fully general time-varying asymmetric pair interaction are
   proved via the type-symmetric weighted-order-statistic Lyapunov functional `coordWeightedEnergy`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_13348

/-! ### 1. Pathwise Consensus Criterion and Limsup Utilities (Corollary 7) -/

section ConsensusDeterministic

variable {V E : Type*} [Fintype V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Pathwise consensus criterion**: if `0 < ε`, `α t i ∈ [0, 1]`, the trajectory `x t` is
`ε`-trivial at every step, `G_tilde t` is connected for infinitely many `t`, and for every `δ > 0`
all components of `profileGraph ε (G_tilde t) (x t)` are eventually `δ`-trivial, then
`maxDist (x t) → 0` as `t → ∞`. -/
theorem tendsto_maxDist_zero_of_eventually_allComponentsDeltaTrivial
    {ε : ℝ} (hε : 0 < ε) (G_tilde : ℕ → SimpleGraph V) {α : ℕ → V → ℝ}
    (hα : ∀ t : ℕ, ∀ i : V, α t i ∈ Set.Icc 0 1) (x₀ : V → E)
    (heps : ∀ t : ℕ, IsDeltaTrivial ε (mixedHKTrajectory ε G_tilde α x₀ t))
    (hasym : ∀ δ : ℝ, 0 < δ → ∀ᶠ t : ℕ in atTop,
      let x := mixedHKTrajectory ε G_tilde α x₀
      AllComponentsDeltaTrivial δ (profileGraph ε (G_tilde t) (x t)) (x t))
    (hconn : ∃ᶠ t : ℕ in atTop, (G_tilde t).Connected) :
    Tendsto (fun t : ℕ ↦ maxDist (mixedHKTrajectory ε G_tilde α x₀ t)) atTop (nhds 0) := by
  let x := mixedHKTrajectory ε G_tilde α x₀
  rw [Metric.tendsto_atTop]
  intro η hη
  let δ : ℝ := min (η / 2) ε
  have hδ : 0 < δ := lt_min (half_pos hη) hε
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hasym δ hδ)
  obtain ⟨T, hT_ge, hT_conn⟩ := frequently_atTop.mp hconn T₀
  have hT_all : AllComponentsDeltaTrivial δ (profileGraph ε (G_tilde T) (x T)) (x T) :=
    hT₀ T hT_ge
  have hprof_eq : profileGraph ε (G_tilde T) (x T) = G_tilde T :=
    profileGraph_eq_of_isDeltaTrivial (heps T)
  have hprof_conn : (profileGraph ε (G_tilde T) (x T)).Connected := by
    rw [hprof_eq]; exact hT_conn
  have hT_triv : IsDeltaTrivial δ (x T) := isDeltaTrivial_of_connected hprof_conn hT_all
  have hT_max : maxDist (x T) ≤ δ := (maxDist_le_iff hδ.le).mpr hT_triv
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (maxDist_nonneg (x t))]
  calc maxDist (x t) ≤ maxDist (x T) := maxDist_mixedHKTrajectory_antitone hα x₀ ht
    _ ≤ δ := hT_max
    _ ≤ η / 2 := min_le_left _ _
    _ < η := half_lt_self hη

/-- **Pathwise consensus criterion from `ε`-trivial initial opinions**: if `x₀` is `ε`-trivial
(`0 < ε`), `α t i ∈ [0, 1]`, `G_tilde t` is connected for infinitely many `t`, and all profile
components are eventually `δ`-trivial for every `δ > 0`, then `maxDist (x t) → 0`. -/
theorem tendsto_maxDist_zero_of_isDeltaTrivial_init_of_frequently_connected
    {ε : ℝ} (hε : 0 < ε) (G_tilde : ℕ → SimpleGraph V) {α : ℕ → V → ℝ}
    (hα : ∀ t : ℕ, ∀ i : V, α t i ∈ Set.Icc 0 1) {x₀ : V → E}
    (hx₀ : IsDeltaTrivial ε x₀)
    (hasym : ∀ δ : ℝ, 0 < δ → ∀ᶠ t : ℕ in atTop,
      let x := mixedHKTrajectory ε G_tilde α x₀
      AllComponentsDeltaTrivial δ (profileGraph ε (G_tilde t) (x t)) (x t))
    (hconn : ∃ᶠ t : ℕ in atTop, (G_tilde t).Connected) :
    Tendsto (fun t : ℕ ↦ maxDist (mixedHKTrajectory ε G_tilde α x₀ t)) atTop (nhds 0) :=
  tendsto_maxDist_zero_of_eventually_allComponentsDeltaTrivial
    hε G_tilde hα x₀ (fun t ↦ hx₀.mixedHKTrajectory hα t) hasym hconn

/-- Bridge from a uniform supremum condition `⨆ t, maxActiveStubbornness (α t) < 1` to the
limsup condition `limsup (fun t ↦ maxActiveStubbornness (α t)) atTop < 1`. -/
theorem limsup_maxActiveStubbornness_lt_one_of_iSup_lt_one {α : ℕ → V → ℝ}
    (hsup : (⨆ t : ℕ, maxActiveStubbornness (α t)) < 1) :
    limsup (fun t : ℕ ↦ maxActiveStubbornness (α t)) atTop < 1 := by
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) (fun t : ℕ ↦ maxActiveStubbornness (α t)) :=
    Filter.isCoboundedUnder_le_of_le atTop fun t ↦ maxActiveStubbornness_nonneg (α t)
  have hbdd : BddAbove (Set.range fun t : ℕ ↦ maxActiveStubbornness (α t)) :=
    ⟨1, Set.forall_mem_range.mpr fun t ↦ maxActiveStubbornness_le_one (α t)⟩
  have hle : limsup (fun t : ℕ ↦ maxActiveStubbornness (α t)) atTop ≤
      ⨆ t : ℕ, maxActiveStubbornness (α t) :=
    Filter.limsup_le_of_le hcob (Eventually.of_forall fun t ↦ le_ciSup hbdd t)
  exact lt_of_le_of_lt hle hsup

private lemma exists_gamma_eventually_le_of_limsup_lt_one {a : ℕ → ℝ}
    (ha : ∀ t : ℕ, a t ∈ Set.Icc 0 1) (hlim : limsup a atTop < 1) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ ∀ᶠ t : ℕ in atTop, a t ≤ γ := by
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) a :=
    Filter.isCoboundedUnder_le_of_le atTop fun t ↦ (ha t).1
  have hbnd : atTop.IsBoundedUnder (· ≤ ·) a :=
    ⟨1, Filter.eventually_map.mpr (Eventually.of_forall fun t ↦ (ha t).2)⟩
  let γ : ℝ := max 0 ((limsup a atTop + 1) / 2)
  have hγ0 : 0 ≤ γ := le_max_left _ _
  have hγ1 : γ < 1 := max_lt zero_lt_one (by linarith)
  have hlim_lt : limsup a atTop < γ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hev_lt : ∀ᶠ t : ℕ in atTop, a t < γ :=
    (Filter.limsup_le_iff hcob hbnd).mp le_rfl γ hlim_lt
  exact ⟨γ, hγ0, hγ1, hev_lt.mono fun _ h ↦ h.le⟩

private lemma ae_forall_pos_eventually_allComponentsDeltaTrivial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℝ} {G_tilde : ℕ → Ω → SimpleGraph V} {α : ℕ → Ω → V → ℝ}
    {x₀ : V → E}
    (hδ : ∀ δ : ℝ, 0 < δ → ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
      let x := mixedHKTrajectory ε (fun s ↦ G_tilde s ω) (fun s ↦ α s ω) x₀
      AllComponentsDeltaTrivial δ (profileGraph ε (G_tilde t ω) (x t)) (x t)) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∀ᶠ t : ℕ in atTop,
      let x := mixedHKTrajectory ε (fun s ↦ G_tilde s ω) (fun s ↦ α s ω) x₀
      AllComponentsDeltaTrivial δ (profileGraph ε (G_tilde t ω) (x t)) (x t) := by
  have hcount : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ t : ℕ in atTop,
      let x := mixedHKTrajectory ε (fun s ↦ G_tilde s ω) (fun s ↦ α s ω) x₀
      AllComponentsDeltaTrivial ((1 : ℝ) / ((k : ℝ) + 1))
        (profileGraph ε (G_tilde t ω) (x t)) (x t) :=
    ae_all_iff.mpr fun k ↦ hδ ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity)
  filter_upwards [hcount] with ω hω δ hδ_pos
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ_pos
  exact (hω k).mono fun t ht ↦ ht.mono_delta hk.le

end ConsensusDeterministic

/-! ### 2. Group-Interaction Convergence on Constant Graphs (Theorem 5, Corollaries 6–7) -/

section GroupConstantGraph

/-- **Global squared-step lower bound for any update graph `G_tilde`**: if every agent `i : V`
satisfies `α i < 1` (`α i ∈ [0, 1]`) and `profileGraph ε G_tilde x` is not componentwise
`δ`-trivial (`0 ≤ δ`), then
$$2 \delta^2 (1 - \mathrm{maxActiveStubbornness}\ \alpha)^2 / |V|^8 <
  \sum_{i \in V} \|x_i - \mathrm{mixedHKStep}\ \varepsilon\ G_{\mathrm{tilde}}\ \alpha\ x\ i\|^2.$$
-/
theorem sum_norm_sub_mixedHKStep_sq_gt_of_not_allComponentsDeltaTrivial
    {V : Type*} [Fintype V] {d : ℕ} {ε δ : ℝ} (hδ : 0 ≤ δ) (G_tilde : SimpleGraph V) {α : V → ℝ}
    (hα_mem : ∀ i : V, α i ∈ Set.Icc 0 1) (hα_lt : ∀ i : V, α i < 1)
    (x : V → EuclideanSpace ℝ (Fin d))
    (hnontriv : ¬ AllComponentsDeltaTrivial δ (profileGraph ε G_tilde x) x) :
    2 * δ ^ 2 * (1 - maxActiveStubbornness α) ^ 2 / ((Fintype.card V : ℝ) ^ 8) <
      ∑ i : V, ‖x i - mixedHKStep ε G_tilde α x i‖ ^ 2 := by
  classical
  rw [allComponentsDeltaTrivial_def] at hnontriv
  push Not at hnontriv
  obtain ⟨C, hC_nontriv⟩ := hnontriv
  have hC_lb := sum_norm_sub_mixedHKStep_sq_gt_of_not_isDeltaTrivialOn hδ G_tilde hα_mem x C
    hC_nontriv (fun i _ ↦ hα_lt i)
  dsimp only at hC_lb
  set α_max := (Finset.univ.filter (· ∈ C.supp)).sup'
    (by
      obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
      exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩) α
  have hα_max_le : α_max ≤ maxActiveStubbornness α := by
    rw [Finset.sup'_le_iff]
    intro v _
    exact le_maxActiveStubbornness_of_lt_one (hα_lt v)
  have hcard_C_pos : (0 : ℝ) < Fintype.card C.supp :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr C.nonempty_supp.to_subtype)
  have hcard_C_le : (Fintype.card C.supp : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Fintype.card_subtype_le (p := (· ∈ C.supp))
  have hnum_le :
      2 * δ ^ 2 * (1 - maxActiveStubbornness α) ^ 2 ≤ 2 * δ ^ 2 * (1 - α_max) ^ 2 := by
    have h1 : 0 ≤ 1 - maxActiveStubbornness α := sub_nonneg.mpr (maxActiveStubbornness_le_one α)
    have hsq : (1 - maxActiveStubbornness α) ^ 2 ≤ (1 - α_max) ^ 2 :=
      pow_le_pow_left₀ h1 (sub_le_sub_left hα_max_le 1) 2
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hden_le : (Fintype.card C.supp : ℝ) ^ 8 ≤ (Fintype.card V : ℝ) ^ 8 :=
    pow_le_pow_left₀ hcard_C_pos.le hcard_C_le 8
  have hfrac_le :
      2 * δ ^ 2 * (1 - maxActiveStubbornness α) ^ 2 / ((Fintype.card V : ℝ) ^ 8) ≤
        2 * δ ^ 2 * (1 - α_max) ^ 2 / ((Fintype.card C.supp : ℝ) ^ 8) :=
    div_le_div₀ (by positivity) hnum_le (pow_pos hcard_C_pos 8) hden_le
  have hsum_C_le :
      (∑ i : C.supp, ‖x i.1 - mixedHKStep ε G_tilde α x i.1‖ ^ 2) ≤
        ∑ i : V, ‖x i - mixedHKStep ε G_tilde α x i‖ ^ 2 := by
    have heq_filter :
        (∑ i : C.supp, ‖x i.1 - mixedHKStep ε G_tilde α x i.1‖ ^ 2) =
          ∑ i ∈ Finset.univ.filter (· ∈ C.supp), ‖x i - mixedHKStep ε G_tilde α x i‖ ^ 2 := by
      rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ C.supp))
        (fun i ↦ by simp) (fun i ↦ ‖x i - mixedHKStep ε G_tilde α x i‖ ^ 2)]
    rw [heq_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ sq_nonneg _)
  exact lt_of_le_of_lt hfrac_le (lt_of_lt_of_le hC_lb hsum_C_le)

private lemma mixedHKTrajectory_congr_lt {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (ε : ℝ) (G : ℕ → SimpleGraph V) {α₁ α₂ : ℕ → V → ℝ}
    (x₀ : V → E) {t : ℕ} (h : ∀ s < t, α₁ s = α₂ s) :
    mixedHKTrajectory ε G α₁ x₀ t = mixedHKTrajectory ε G α₂ x₀ t := by
  induction t with
  | zero => rfl
  | succ m ih =>
    rw [mixedHKTrajectory_succ, mixedHKTrajectory_succ,
      ih fun s hs ↦ h s (Nat.lt_succ_of_lt hs), h m (Nat.lt_succ_self m)]

private lemma lintegral_finset_sum_meas {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ ω : Ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫⁻ ω : Ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left hf_a, ih hf_s]

private lemma pos_lintegral_one_sub_sq_of_group {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℕ → Ω → V → ℝ} (hG : IsGroupMixedHK P α) (i : V) :
    0 < ∫⁻ ω : Ω, ENNReal.ofReal ((1 - α 0 ω i) ^ 2) ∂P := by
  obtain ⟨_, hmeas_α, _, _, _, hcover⟩ := hG
  obtain ⟨S, hS_supp, hiS⟩ := hcover i
  have hS_pos : 0 < P ((fun ω ↦ activeAgents (α 0 ω)) ⁻¹' {S}) :=
    pos_iff_ne_zero.mpr (mem_discreteSupport.mp hS_supp)
  have hsub_lt : ((fun ω ↦ activeAgents (α 0 ω)) ⁻¹' {S}) ⊆ {ω : Ω | α 0 ω i < 1} := by
    intro ω hω
    have heq : activeAgents (α 0 ω) = S := Set.mem_singleton_iff.mp hω
    exact mem_activeAgents.mp (heq.symm ▸ hiS)
  have hlt_pos : 0 < P {ω : Ω | α 0 ω i < 1} :=
    lt_of_lt_of_le hS_pos (measure_mono hsub_lt)
  let A : ℕ → Set Ω := fun n ↦ {ω : Ω | (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 - α 0 ω i}
  have hunion : {ω : Ω | α 0 ω i < 1} ⊆ ⋃ n : ℕ, A n := by
    intro ω hω
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hω)
    exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
  have hex : ∃ n : ℕ, 0 < P (A n) := by
    by_contra hall
    push Not at hall
    have hzero : P (⋃ n : ℕ, A n) = 0 :=
      measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hall n)
    have hle : P {ω : Ω | α 0 ω i < 1} ≤ 0 := (measure_mono hunion).trans hzero.le
    exact (not_le_of_gt hlt_pos) hle
  obtain ⟨n, hn_pos⟩ := hex
  have hmeas_i : Measurable fun ω : Ω ↦ α 0 ω i := (measurable_pi_apply i).comp (hmeas_α 0)
  have hmeas_f : Measurable fun ω : Ω ↦ ENNReal.ofReal ((1 - α 0 ω i) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub hmeas_i).pow_const 2)
  let c : ℝ≥0∞ := ENNReal.ofReal (((1 : ℝ) / ((n : ℝ) + 1)) ^ 2)
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
  have hsub_ge : A n ⊆ {ω : Ω | c ≤ ENNReal.ofReal ((1 - α 0 ω i) ^ 2)} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hω 2)
  have hmarkov : c * P (A n) ≤ ∫⁻ ω : Ω, ENNReal.ofReal ((1 - α 0 ω i) ^ 2) ∂P :=
    (mul_le_mul_right (measure_mono hsub_ge) c).trans
      (mul_meas_ge_le_lintegral₀ hmeas_f.aemeasurable c)
  exact lt_of_lt_of_le (ENNReal.mul_pos hc_pos.ne' hn_pos.ne') hmarkov

/-- **Asymptotic componentwise `δ`-triviality for group interaction on a constant social graph
`G`**: for any group-interaction mixed HK process `IsGroupMixedHK P α` on any constant social graph
`G : SimpleGraph V` (`0 ≤ ε`, `0 < δ`), almost surely all connected components of the profile
graph are eventually `δ`-trivial.

This holds without full-participation or complete-graph assumptions (covering both synchronous and
asynchronous Hegselmann–Krause) via `graphClippedEnergy`, independent factorization of
`(1 - α_i(t)) ^ 2`, and the First Borel–Cantelli lemma. -/
theorem eventually_allComponentsDeltaTrivial_ae_of_group_const {V Ω : Type*} [Fintype V]
    [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} {α : ℕ → Ω → V → ℝ} (hG : IsGroupMixedHK P α)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (G : SimpleGraph V)
    (x₀ : V → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
      let x := mixedHKTrajectory ε (fun _ ↦ G) (fun s ↦ α s ω) x₀
      AllComponentsDeltaTrivial δ (profileGraph ε G (x t)) (x t) := by
  have ⟨hprob, hmeas_α, hmem_Icc, hindep, hident, _⟩ := hG
  have : IsProbabilityMeasure P := hprob
  by_cases hV : Nonempty V
  · -- Uniform positive lower bound `c_min = inf_i ∫⁻ (1 - α_i(0))^2 dP > 0`.
    let w₀ : V → ℝ≥0∞ := fun i ↦ ∫⁻ ω : Ω, ENNReal.ofReal ((1 - α 0 ω i) ^ 2) ∂P
    let c_min : ℝ≥0∞ := Finset.univ.inf' Finset.univ_nonempty w₀
    have hc_min_pos : 0 < c_min := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact pos_lintegral_one_sub_sq_of_group hG i
    have hc_min_le : ∀ i : V, c_min ≤ w₀ i := fun i ↦ Finset.inf'_le w₀ (Finset.mem_univ i)
    -- Uniform spectral dissipation constant `κ = 2 * δ^2 / |V|^8 > 0` at `α = 0`.
    have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    let κ_r : ℝ := 2 * δ ^ 2 / ((Fintype.card V : ℝ) ^ 8)
    have hκ_r_pos : 0 < κ_r := by positivity
    let κ : ℝ≥0∞ := ENNReal.ofReal κ_r
    have hκ_pos : 0 < κ := ENNReal.ofReal_pos.mpr hκ_r_pos
    -- Trajectory and bad-event sequence `B t`.
    let x : ℕ → Ω → V → EuclideanSpace ℝ (Fin d) := fun t ω ↦
      mixedHKTrajectory ε (fun _ ↦ G) (fun s ↦ α s ω) x₀ t
    let B : ℕ → Set Ω := fun t ↦
      {ω : Ω | ¬ AllComponentsDeltaTrivial δ (profileGraph ε G (x t ω)) (x t ω)}
    -- Measurability of `x t · i` and of the zero-stubbornness step jump.
    have hx_meas : ∀ (t : ℕ) (i : V), Measurable fun ω : Ω ↦ x t ω i := fun t i ↦
      measurable_mixedHKTrajectory_apply ε (fun _ u v ↦ MeasurableSet.const (G.Adj u v))
        (fun s j ↦ (measurable_pi_apply j).comp (hmeas_α s)) (x₀ := fun _ ↦ x₀)
        (fun _ ↦ measurable_const) t i
    have hzero_step_meas : ∀ (t : ℕ) (i : V),
        Measurable fun ω : Ω ↦ ‖x t ω i - mixedHKStep ε G 0 (x t ω) i‖ ^ 2 := fun t i ↦ by
      have hm_step : Measurable fun ω : Ω ↦ mixedHKStep ε G 0 (x t ω) i :=
        measurable_mixedHKStep_apply ε (fun u v ↦ MeasurableSet.const (G.Adj u v))
          (fun _ ↦ measurable_const) (hx_meas t) i
      exact (((hx_meas t i).sub hm_step).norm).pow_const 2
    -- Key step bound: `c_min * κ * P (B t) ≤ ∫⁻ ω, ∑ i, ‖x t ω i - x (t + 1) ω i‖^2 ∂P`.
    have hstep_bound : ∀ t : ℕ,
        c_min * κ * P (B t) ≤
          ∫⁻ ω : Ω, ENNReal.ofReal (∑ i : V, ‖x t ω i - x (t + 1) ω i‖ ^ 2) ∂P := by
      intro t
      -- Express `x t ω` as a measurable function `Φ` of the finite past `(α s ω)_{s < t}`.
      let pastSpace := (Finset.range t) → V → ℝ
      let Φ : pastSpace → V → EuclideanSpace ℝ (Fin d) := fun hist ↦
        mixedHKTrajectory ε (fun _ ↦ G)
          (fun s ↦ if hs : s ∈ Finset.range t then hist ⟨s, hs⟩ else 0) x₀ t
      have hΦ_eq : ∀ ω : Ω, x t ω = Φ (fun s : Finset.range t ↦ α s.1 ω) := fun ω ↦ by
        refine mixedHKTrajectory_congr_lt ε (fun _ ↦ G) x₀ fun s hs ↦ ?_
        have hmem : s ∈ Finset.range t := Finset.mem_range.mpr hs
        simp [hmem]
      have hΦ_meas : ∀ i : V, Measurable fun hist : pastSpace ↦ Φ hist i := fun i ↦ by
        refine measurable_mixedHKTrajectory_apply ε (fun _ u v ↦ MeasurableSet.const (G.Adj u v))
          (fun s j ↦ ?_) (x₀ := fun _ ↦ x₀) (fun _ ↦ measurable_const) t i
        by_cases hs : s ∈ Finset.range t
        · simp only [hs, ↓reduceDIte]
          exact (measurable_pi_apply j).comp (measurable_pi_apply (⟨s, hs⟩ : Finset.range t))
        · simp only [hs, ↓reduceDIte]; exact measurable_const
      -- Independence of `α t` from the finite past `(α s)_{s < t}`.
      have hdisj : Disjoint ({t} : Finset ℕ) (Finset.range t) := by simp
      have hind_blocks :
          IndepFun (fun ω (k : ({t} : Finset ℕ)) ↦ α k.1 ω)
            (fun ω (s : Finset.range t) ↦ α s.1 ω) P :=
        hindep.indepFun_finset {t} (Finset.range t) hdisj hmeas_α
      -- Per-agent independent factorization + identical distribution.
      have hagent_eq : ∀ i : V,
          ∫⁻ ω : Ω, ENNReal.ofReal (‖x t ω i - x (t + 1) ω i‖ ^ 2) ∂P =
            w₀ i * ∫⁻ ω : Ω, ENNReal.ofReal (‖x t ω i - mixedHKStep ε G 0 (x t ω) i‖ ^ 2) ∂P := by
        intro i
        let t_idx : ({t} : Finset ℕ) := ⟨t, Finset.mem_singleton_self t⟩
        let f_i : (({t} : Finset ℕ) → V → ℝ) → ℝ≥0∞ := fun a ↦
          ENNReal.ofReal ((1 - a t_idx i) ^ 2)
        let g_i : pastSpace → ℝ≥0∞ := fun hist ↦
          ENNReal.ofReal (‖Φ hist i - mixedHKStep ε G 0 (Φ hist) i‖ ^ 2)
        have hf_meas : Measurable f_i := by
          have hm_eval : Measurable fun a : (({t} : Finset ℕ) → V → ℝ) ↦ a t_idx i :=
            (measurable_pi_apply i).comp (measurable_pi_apply t_idx)
          exact ENNReal.measurable_ofReal.comp ((measurable_const.sub hm_eval).pow_const 2)
        have hg_meas : Measurable g_i := by
          have hm_step : Measurable fun hist : pastSpace ↦ mixedHKStep ε G 0 (Φ hist) i :=
            measurable_mixedHKStep_apply ε (fun u v ↦ MeasurableSet.const (G.Adj u v))
              (fun _ ↦ measurable_const) hΦ_meas i
          exact ENNReal.measurable_ofReal.comp ((((hΦ_meas i).sub hm_step).norm).pow_const 2)
        have hind_fg :
            IndepFun (fun ω ↦ ENNReal.ofReal ((1 - α t ω i) ^ 2))
              (fun ω ↦ ENNReal.ofReal (‖x t ω i - mixedHKStep ε G 0 (x t ω) i‖ ^ 2)) P := by
          have hcomp := hind_blocks.comp hf_meas hg_meas
          have hL : f_i ∘ (fun ω (k : ({t} : Finset ℕ)) ↦ α k.1 ω) =
              fun ω ↦ ENNReal.ofReal ((1 - α t ω i) ^ 2) := rfl
          have hR : g_i ∘ (fun ω (s : Finset.range t) ↦ α s.1 ω) =
              fun ω ↦ ENNReal.ofReal (‖x t ω i - mixedHKStep ε G 0 (x t ω) i‖ ^ 2) := by
            ext ω; dsimp only [Function.comp_apply, g_i]; rw [← hΦ_eq ω]
          rwa [hL, hR] at hcomp
        have hpoint : ∀ ω : Ω,
            ENNReal.ofReal (‖x t ω i - x (t + 1) ω i‖ ^ 2) =
              ENNReal.ofReal ((1 - α t ω i) ^ 2) *
                ENNReal.ofReal (‖x t ω i - mixedHKStep ε G 0 (x t ω) i‖ ^ 2) := fun ω ↦ by
          have hx_succ : x (t + 1) ω = mixedHKStep ε G (α t ω) (x t ω) := rfl
          rw [hx_succ, norm_sub_mixedHKStep_sq_eq,
            ENNReal.ofReal_mul (sq_nonneg _)]
        have hmeas_a : Measurable fun ω : Ω ↦ ENNReal.ofReal ((1 - α t ω i) ^ 2) :=
          ENNReal.measurable_ofReal.comp
            ((measurable_const.sub ((measurable_pi_apply i).comp (hmeas_α t))).pow_const 2)
        have hmeas_g : Measurable fun ω : Ω ↦
            ENNReal.ofReal (‖x t ω i - mixedHKStep ε G 0 (x t ω) i‖ ^ 2) :=
          ENNReal.measurable_ofReal.comp (hzero_step_meas t i)
        have hident_w :
            (∫⁻ ω : Ω, ENNReal.ofReal ((1 - α t ω i) ^ 2) ∂P) = w₀ i := by
          let ψ : (V → ℝ) → ℝ≥0∞ := fun a ↦ ENNReal.ofReal ((1 - a i) ^ 2)
          have hψ : Measurable ψ := ENNReal.measurable_ofReal.comp
            ((measurable_const.sub (measurable_pi_apply i)).pow_const 2)
          exact ((hident t).comp hψ).lintegral_eq
        simp_rw [hpoint]
        rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
          hmeas_a.aemeasurable hmeas_g.aemeasurable hind_fg, hident_w]
      -- Sum over all agents `i : V` and apply Lemma 13 at `α = 0` + Markov's inequality.
      have hmeas_step : ∀ i : V,
          Measurable fun ω : Ω ↦ ENNReal.ofReal (‖x t ω i - x (t + 1) ω i‖ ^ 2) := fun i ↦
        ENNReal.measurable_ofReal.comp ((((hx_meas t i).sub (hx_meas (t + 1) i)).norm).pow_const 2)
      have hmeas_z : ∀ i : V,
          Measurable fun ω : Ω ↦
            ENNReal.ofReal (‖x t ω i - mixedHKStep ε G 0 (x t ω) i‖ ^ 2) := fun i ↦
        ENNReal.measurable_ofReal.comp (hzero_step_meas t i)
      have hsum_lhs :
          (∫⁻ ω : Ω, ENNReal.ofReal (∑ i : V, ‖x t ω i - x (t + 1) ω i‖ ^ 2) ∂P) =
            ∑ i : V, ∫⁻ ω : Ω, ENNReal.ofReal (‖x t ω i - x (t + 1) ω i‖ ^ 2) ∂P := by
        simp_rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
        exact lintegral_finset_sum_meas P Finset.univ fun i _ ↦ hmeas_step i
      have hsum_z :
          (∫⁻ ω : Ω, ENNReal.ofReal (∑ i : V, ‖x t ω i - mixedHKStep ε G 0 (x t ω) i‖ ^ 2) ∂P) =
            ∑ i : V, ∫⁻ ω : Ω, ENNReal.ofReal (‖x t ω i - mixedHKStep ε G 0 (x t ω) i‖ ^ 2) ∂P := by
        simp_rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
        exact lintegral_finset_sum_meas P Finset.univ fun i _ ↦ hmeas_z i
      have hBt_sub : B t ⊆
          {ω : Ω | κ ≤ ENNReal.ofReal (∑ i : V, ‖x t ω i - mixedHKStep ε G 0 (x t ω) i‖ ^ 2)} := by
        intro ω hω
        have hlb := sum_norm_sub_mixedHKStep_sq_gt_of_not_allComponentsDeltaTrivial hδ.le G
          (α := (0 : V → ℝ)) (fun _ ↦ ⟨le_rfl, zero_le_one⟩) (fun _ ↦ zero_lt_one) (x t ω) hω
        have hmax0 : maxActiveStubbornness (0 : V → ℝ) = 0 := by
          rw [maxActiveStubbornness_def]; simp
        rw [hmax0, sub_zero, one_pow, mul_one] at hlb
        exact ENNReal.ofReal_le_ofReal hlb.le
      have hmeas_sum_z : Measurable fun ω : Ω ↦
          ENNReal.ofReal (∑ i : V, ‖x t ω i - mixedHKStep ε G 0 (x t ω) i‖ ^ 2) :=
        ENNReal.measurable_ofReal.comp (Finset.measurable_sum Finset.univ fun i _ ↦
          hzero_step_meas t i)
      have hmarkov : κ * P (B t) ≤
          ∫⁻ ω : Ω, ENNReal.ofReal (∑ i : V, ‖x t ω i - mixedHKStep ε G 0 (x t ω) i‖ ^ 2) ∂P :=
        (mul_le_mul_right (measure_mono hBt_sub) κ).trans
          (mul_meas_ge_le_lintegral₀ hmeas_sum_z.aemeasurable κ)
      calc c_min * κ * P (B t)
          = c_min * (κ * P (B t)) := mul_assoc _ _ _
        _ ≤ c_min *
              ∫⁻ ω : Ω, ENNReal.ofReal (∑ i : V, ‖x t ω i - mixedHKStep ε G 0 (x t ω) i‖ ^ 2) ∂P :=
            mul_le_mul_right hmarkov c_min
        _ = ∑ i : V, c_min *
              ∫⁻ ω : Ω, ENNReal.ofReal (‖x t ω i - mixedHKStep ε G 0 (x t ω) i‖ ^ 2) ∂P := by
            rw [hsum_z, Finset.mul_sum]
        _ ≤ ∑ i : V, w₀ i *
              ∫⁻ ω : Ω, ENNReal.ofReal (‖x t ω i - mixedHKStep ε G 0 (x t ω) i‖ ^ 2) ∂P :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_left (hc_min_le i) _
        _ = ∑ i : V, ∫⁻ ω : Ω, ENNReal.ofReal (‖x t ω i - x (t + 1) ω i‖ ^ 2) ∂P :=
            Finset.sum_congr rfl fun i _ ↦ (hagent_eq i).symm
        _ = ∫⁻ ω : Ω, ENNReal.ofReal (∑ i : V, ‖x t ω i - x (t + 1) ω i‖ ^ 2) ∂P :=
            hsum_lhs.symm
    -- Sum over `t < N`, telescope with `graphClippedEnergy`, and invoke First Borel–Cantelli.
    have hfin_bound : ∀ N : ℕ,
        4 * (c_min * κ) * ∑ t ∈ Finset.range N, P (B t) ≤
          ENNReal.ofReal ((Fintype.card V : ℝ) ^ 2 * ε ^ 2) := by
      intro N
      have hmeas_t : ∀ t : ℕ,
          Measurable fun ω : Ω ↦ ENNReal.ofReal (∑ i : V, ‖x t ω i - x (t + 1) ω i‖ ^ 2) :=
        fun t ↦ ENNReal.measurable_ofReal.comp (Finset.measurable_sum Finset.univ fun i _ ↦
          (((hx_meas t i).sub (hx_meas (t + 1) i)).norm).pow_const 2)
      calc 4 * (c_min * κ) * ∑ t ∈ Finset.range N, P (B t)
          = 4 * ∑ t ∈ Finset.range N, c_min * κ * P (B t) := by
            rw [mul_assoc, Finset.mul_sum]
        _ ≤ 4 * ∑ t ∈ Finset.range N,
              ∫⁻ ω : Ω, ENNReal.ofReal (∑ i : V, ‖x t ω i - x (t + 1) ω i‖ ^ 2) ∂P :=
            mul_le_mul_right (Finset.sum_le_sum fun t _ ↦ hstep_bound t) 4
        _ = ∫⁻ ω : Ω,
              4 * ∑ t ∈ Finset.range N,
                ENNReal.ofReal (∑ i : V, ‖x t ω i - x (t + 1) ω i‖ ^ 2) ∂P := by
            rw [← lintegral_finset_sum_meas P (Finset.range N) fun t _ ↦ hmeas_t t,
              ← lintegral_const_mul' 4 _ (by norm_num)]
        _ ≤ ∫⁻ _ω : Ω, ENNReal.ofReal ((Fintype.card V : ℝ) ^ 2 * ε ^ 2) ∂P := by
            refine lintegral_mono fun ω ↦ ?_
            have hE := sum_norm_sub_trajectory_sq_le hε G (fun s i ↦ hmem_Icc s ω i) x₀ N
            have hsum_eq :
                4 * ∑ t ∈ Finset.range N,
                  ENNReal.ofReal (∑ i : V, ‖x t ω i - x (t + 1) ω i‖ ^ 2) =
                  ENNReal.ofReal
                    (4 * ∑ t ∈ Finset.range N, ∑ i : V, ‖x t ω i - x (t + 1) ω i‖ ^ 2) := by
              rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦
                Finset.sum_nonneg fun i _ ↦ sq_nonneg _,
                ENNReal.ofReal_mul (by norm_num)]
              norm_num
            rw [hsum_eq]
            exact ENNReal.ofReal_le_ofReal hE
        _ = ENNReal.ofReal ((Fintype.card V : ℝ) ^ 2 * ε ^ 2) := by
            rw [lintegral_const, measure_univ, mul_one]
    have hcoeff_pos : 0 < 4 * (c_min * κ) :=
      ENNReal.mul_pos (by norm_num) (ENNReal.mul_pos hc_min_pos.ne' hκ_pos.ne').ne'
    have htsum_ne_top : (∑' t : ℕ, P (B t)) ≠ ∞ := by
      have hmul_le :
          4 * (c_min * κ) * (∑' t : ℕ, P (B t)) ≤
            ENNReal.ofReal ((Fintype.card V : ℝ) ^ 2 * ε ^ 2) := by
        rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
        exact iSup_le hfin_bound
      intro htop
      rw [htop, ENNReal.mul_top hcoeff_pos.ne'] at hmul_le
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hmul_le)
    have hbc : P (limsup B atTop) = 0 := MeasureTheory.measure_limsup_atTop_eq_zero htsum_ne_top
    rw [ae_iff]
    refine measure_mono_null ?_ hbc
    intro ω hω
    rw [Filter.mem_limsup_iff_frequently_mem]
    simpa only [Set.mem_ofPred_eq, not_eventually, B, x] using hω
  · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ C ↦
      False.elim (hV ⟨C.nonempty_supp.some⟩)

/-- **Finite-time hitting theorem (group interaction on any constant social graph `G`)**: under
`IsGroupMixedHK P α` on any constant social graph `G : SimpleGraph V` (`0 ≤ ε`, `0 < δ`), the
hitting time `τ_δ` is almost surely finite. -/
theorem hittingTime_lt_top_ae_of_group_const {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {α : ℕ → Ω → V → ℝ} (hG : IsGroupMixedHK P α) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 < δ) (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, hittingTime δ ε (fun _ ↦ G) (fun s ↦ α s ω) x₀ < ⊤ := by
  filter_upwards [eventually_allComponentsDeltaTrivial_ae_of_group_const hG hε hδ G x₀] with ω hω
  obtain ⟨t, ht⟩ := eventually_atTop.mp hω
  exact hittingTime_lt_top_iff.mpr ⟨t, ht t le_rfl⟩

/-- **Consensus theorem (group interaction on a connected constant graph `G`)**: under
`IsGroupMixedHK P α` on a connected social graph `G : SimpleGraph V` (`0 < ε`), if the opinion
trajectory is `ε`-trivial almost surely, then `maxDist (x t) → 0` almost surely. -/
theorem tendsto_maxDist_zero_ae_of_group_const {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {α : ℕ → Ω → V → ℝ} (hG : IsGroupMixedHK P α) {ε : ℝ}
    (hε : 0 < ε) {G : SimpleGraph V} (hG_conn : G.Connected)
    (x₀ : V → EuclideanSpace ℝ (Fin d))
    (heps : ∀ᵐ ω ∂P, ∀ t : ℕ,
      IsDeltaTrivial ε (mixedHKTrajectory ε (fun _ ↦ G) (fun s ↦ α s ω) x₀ t)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℕ ↦ maxDist (mixedHKTrajectory ε (fun _ ↦ G) (fun s ↦ α s ω) x₀ t))
      atTop (nhds 0) := by
  have hmem_Icc := hG.2.2.1
  have hasym := ae_forall_pos_eventually_allComponentsDeltaTrivial
    (G_tilde := fun _ _ ↦ G) (α := α) (x₀ := x₀)
    fun δ hδ ↦ eventually_allComponentsDeltaTrivial_ae_of_group_const hG hε.le hδ G x₀
  filter_upwards [heps, hasym] with ω hω_eps hω_asym
  exact tendsto_maxDist_zero_of_eventually_allComponentsDeltaTrivial hε (fun _ ↦ G)
    (fun t i ↦ hmem_Icc t ω i) x₀ hω_eps hω_asym (Frequently.of_forall fun _ ↦ hG_conn)

/-! #### Specializations to Asynchronous and Synchronous Hegselmann–Krause on Constant Graphs -/

/-- **Asynchronous HK asymptotic componentwise `δ`-triviality** on any constant social graph
`G : SimpleGraph (Fin (n + 1))`. -/
theorem eventually_allComponentsDeltaTrivial_ae_asyncHK {n d : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : 0 < δ) (G : SimpleGraph (Fin (n + 1))) (x₀ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(asyncHKMeasure n), ∀ᶠ t : ℕ in atTop,
      let x := mixedHKTrajectory ε (fun _ ↦ G) (fun s ↦ asyncHKStubbornness s ω) x₀
      AllComponentsDeltaTrivial δ (profileGraph ε G (x t)) (x t) :=
  eventually_allComponentsDeltaTrivial_ae_of_group_const (isGroupMixedHK_asyncHK n) hε hδ G x₀

/-- **Asynchronous HK finite-time hitting theorem** on any constant social graph `G`. -/
theorem hittingTime_lt_top_ae_asyncHK {n d : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (G : SimpleGraph (Fin (n + 1))) (x₀ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(asyncHKMeasure n),
      hittingTime δ ε (fun _ ↦ G) (fun s ↦ asyncHKStubbornness s ω) x₀ < ⊤ :=
  hittingTime_lt_top_ae_of_group_const (isGroupMixedHK_asyncHK n) hε hδ G x₀

/-- **Asynchronous HK consensus** on any connected constant social graph `G` (including the
complete graph `⊤`) from any `ε`-trivial initial profile `x₀`. -/
theorem tendsto_maxDist_zero_ae_asyncHK {n d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {G : SimpleGraph (Fin (n + 1))} (hG_conn : G.Connected)
    {x₀ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} (hx₀ : IsDeltaTrivial ε x₀) :
    ∀ᵐ ω ∂(asyncHKMeasure n), Tendsto
      (fun t : ℕ ↦
        maxDist (mixedHKTrajectory ε (fun _ ↦ G) (fun s ↦ asyncHKStubbornness s ω) x₀ t))
      atTop (nhds 0) :=
  tendsto_maxDist_zero_ae_of_group_const (isGroupMixedHK_asyncHK n) hε hG_conn x₀
    (Eventually.of_forall fun ω t ↦
      hx₀.mixedHKTrajectory (fun s i ↦ (isGroupMixedHK_asyncHK n).2.2.1 s ω i) t)

/-- **Synchronous HK consensus** on any connected constant social graph `G` (including `⊤`) from
any `ε`-trivial initial profile `x₀`. -/
theorem tendsto_maxDist_zero_ae_syncHK {V Ω : Type*} [Fintype V] [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε) {G : SimpleGraph V}
    (hG_conn : G.Connected) {x₀ : V → EuclideanSpace ℝ (Fin d)} (hx₀ : IsDeltaTrivial ε x₀) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℕ ↦
        maxDist (mixedHKTrajectory ε (fun _ ↦ G) (fun s ↦ syncHKStubbornness s ω) x₀ t))
      atTop (nhds 0) :=
  tendsto_maxDist_zero_ae_of_group_const (isGroupMixedHK_syncHK P) hε hG_conn x₀
    (Eventually.of_forall fun ω t ↦
      hx₀.mixedHKTrajectory (fun s i ↦ (isGroupMixedHK_syncHK P).2.2.1 s ω i) t)

end GroupConstantGraph

/-! ### 3. Time-Varying Group Interaction in Full Generality (Theorem 5, Corollaries 6–7) -/

section GroupTimeVarying

/-- Uniform strict-activity threshold `θ ∈ (0, 1]` and marginal lower bound `p_min > 0` for any
group-interaction process `IsGroupMixedHK P α` on a nonempty finite agent set `V`. -/
theorem exists_unif_theta_pmin_of_group {V Ω : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → Ω → V → ℝ} (hG : IsGroupMixedHK P α) :
    ∃ θ p_min : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < p_min ∧
      ∀ (t : ℕ) (j : V), p_min ≤ (P {ω : Ω | θ ≤ 1 - α t ω j}).toReal := by
  have hprob : IsProbabilityMeasure P := hG.1
  have hident := hG.2.2.2.2.1
  have hm_ex : ∀ j : V, ∃ m : ℕ, 0 < P {ω : Ω | (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 - α 0 ω j} := by
    intro j
    have hlt_pos := hG.measure_lt_one_pos 0 j
    let A : ℕ → Set Ω := fun m ↦ {ω : Ω | (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 - α 0 ω j}
    have hunion : {ω : Ω | α 0 ω j < 1} ⊆ ⋃ m : ℕ, A m := by
      intro ω hω
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hω)
      exact Set.mem_iUnion.mpr ⟨m, hm.le⟩
    by_contra hall
    push Not at hall
    have hzero : P (⋃ m : ℕ, A m) = 0 :=
      measure_iUnion_null fun m ↦ nonpos_iff_eq_zero.mp (hall m)
    exact (not_le_of_gt hlt_pos) ((measure_mono hunion).trans hzero.le)
  let m : V → ℕ := fun j ↦ Classical.choose (hm_ex j)
  let M : ℕ := Finset.univ.sup m
  let θ : ℝ := (1 : ℝ) / ((M : ℝ) + 1)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 :=
    div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ M from Nat.cast_nonneg M])
  have hpj_pos : ∀ j : V, 0 < (P {ω : Ω | θ ≤ 1 - α 0 ω j}).toReal := by
    intro j
    have hm_pos : 0 < P {ω : Ω | (1 : ℝ) / ((m j : ℝ) + 1) ≤ 1 - α 0 ω j} :=
      Classical.choose_spec (hm_ex j)
    have hle_m : m j ≤ M := Finset.le_sup (Finset.mem_univ j)
    have hθ_le : θ ≤ (1 : ℝ) / ((m j : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact add_le_add_left (Nat.cast_le.mpr hle_m) 1
    have hsub : {ω : Ω | (1 : ℝ) / ((m j : ℝ) + 1) ≤ 1 - α 0 ω j} ⊆
        {ω : Ω | θ ≤ 1 - α 0 ω j} := fun ω hω ↦ hθ_le.trans hω
    have hP_pos : 0 < P {ω : Ω | θ ≤ 1 - α 0 ω j} := lt_of_lt_of_le hm_pos (measure_mono hsub)
    exact ENNReal.toReal_pos hP_pos.ne' (measure_ne_top P _)
  let p_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : V ↦
    (P {ω : Ω | θ ≤ 1 - α 0 ω j}).toReal
  have hp_pos : 0 < p_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hpj_pos j
  refine ⟨θ, p_min, hθ0, hθ1, hp_pos, fun t j ↦ ?_⟩
  have h_eq : {ω : Ω | θ ≤ 1 - α t ω j} = (fun ω ↦ α t ω j) ⁻¹' Set.Iic (1 - θ) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]; constructor <;> intro h <;>
      linarith
  have h_eq0 : {ω : Ω | θ ≤ 1 - α 0 ω j} = (fun ω ↦ α 0 ω j) ⁻¹' Set.Iic (1 - θ) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]; constructor <;> intro h <;>
      linarith
  have hmeas_eq : P {ω : Ω | θ ≤ 1 - α t ω j} = P {ω : Ω | θ ≤ 1 - α 0 ω j} := by
    rw [h_eq, h_eq0]
    exact ((hident t).comp (measurable_pi_apply j)).measure_mem_eq measurableSet_Iic
  rw [hmeas_eq]
  exact Finset.inf'_le (fun u : V ↦ (P {ω : Ω | θ ≤ 1 - α 0 ω u}).toReal) (Finset.mem_univ j)

private noncomputable def clamp01 {V : Type*} (a : V → ℝ) : V → ℝ :=
  fun i ↦ max 0 (min 1 (a i))

private lemma clamp01_mem_Icc {V : Type*} (a : V → ℝ) (i : V) : clamp01 a i ∈ Set.Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_eq_self {V : Type*} {a : V → ℝ} (ha : ∀ i : V, a i ∈ Set.Icc 0 1) :
    clamp01 a = a :=
  funext fun i ↦ by rw [clamp01, min_eq_right (ha i).2, max_eq_right (ha i).1]

private lemma measurable_clamp01 {V : Type*} :
    Measurable (clamp01 : (V → ℝ) → (V → ℝ)) :=
  Measurable.of_eval fun i ↦ measurable_const.max (measurable_const.min (measurable_pi_apply i))

private lemma measurableSet_not_allComponentsDeltaTrivial_profileGraph
    {V α : Type*} [Finite V] [MeasurableSpace α] {d : ℕ} (ε δ : ℝ) (G_t : SimpleGraph V)
    {f : α → V → EuclideanSpace ℝ (Fin d)} (hf : ∀ i : V, Measurable fun z ↦ f z i) :
    MeasurableSet
      {z : α | ¬ AllComponentsDeltaTrivial δ (profileGraph ε G_t (f z)) (f z)} := by
  suffices hpos :
      MeasurableSet {z : α | AllComponentsDeltaTrivial δ (profileGraph ε G_t (f z)) (f z)} from
    hpos.compl
  have : Countable (SimpleGraph V) := Finite.to_countable
  have heq_union :
      {z : α | AllComponentsDeltaTrivial δ (profileGraph ε G_t (f z)) (f z)} =
        ⋃ H : SimpleGraph V,
          {z : α | profileGraph ε G_t (f z) = H} ∩
            {z : α | AllComponentsDeltaTrivial δ H (f z)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨profileGraph ε G_t (f z), rfl, h⟩, fun ⟨H, hH, hz⟩ ↦ hH ▸ hz⟩
  rw [heq_union]
  refine MeasurableSet.iUnion fun H ↦ MeasurableSet.inter ?_ ?_
  · have h_eq :
        {z : α | profileGraph ε G_t (f z) = H} =
          ⋂ (u : V) (v : V), {z : α | (profileGraph ε G_t (f z)).Adj u v ↔ H.Adj u v} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, SimpleGraph.ext_iff, funext_iff, eq_iff_iff]
    rw [h_eq]
    refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
    have hadj_m : MeasurableSet {z : α | (profileGraph ε G_t (f z)).Adj u v} := by
      have h_adj :
          {z : α | (profileGraph ε G_t (f z)).Adj u v} =
            {z : α | G_t.Adj u v ∧ ‖f z u - f z v‖ ≤ ε} := by
        ext z; simp [profileGraph_adj]
      rw [h_adj]
      exact (MeasurableSet.const (G_t.Adj u v)).inter
        (measurableSet_le ((hf u).sub (hf v)).norm measurable_const)
    by_cases hH : H.Adj u v
    · simpa [hH] using hadj_m
    · have hcompl : {z : α | (profileGraph ε G_t (f z)).Adj u v ↔ False} =
          {z : α | (profileGraph ε G_t (f z)).Adj u v}ᶜ := by
        ext z; simp
      simpa only [hH, hcompl] using hadj_m.compl
  · have h_eq :
        {z : α | AllComponentsDeltaTrivial δ H (f z)} =
          ⋂ (u : V) (v : V), {z : α | H.Reachable u v → ‖f z u - f z v‖ ≤ δ} := by
      ext z; simp [allComponentsDeltaTrivial_iff_reachable]
    rw [h_eq]
    refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
    by_cases huv : H.Reachable u v
    · simpa [huv] using measurableSet_le ((hf u).sub (hf v)).norm measurable_const
    · simp [huv]

private noncomputable def pastTrajectory {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (ε : ℝ) (G : ℕ → SimpleGraph V) (x₀ : V → E) (t : ℕ)
    (hist : Finset.range t → V → ℝ) : V → E :=
  mixedHKTrajectory ε G
    (fun s ↦ if hs : s ∈ Finset.range t then clamp01 (hist ⟨s, hs⟩) else 0) x₀ t

private lemma pastTrajectory_eq {V Ω E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (ε : ℝ) (G : ℕ → SimpleGraph V) {α : ℕ → Ω → V → ℝ}
    (hmem : ∀ s : ℕ, ∀ ω : Ω, ∀ i : V, α s ω i ∈ Set.Icc 0 1) (x₀ : V → E) (t : ℕ) (ω : Ω) :
    mixedHKTrajectory ε G (fun s ↦ α s ω) x₀ t =
      pastTrajectory ε G x₀ t (fun s : Finset.range t ↦ α s.1 ω) := by
  refine mixedHKTrajectory_congr_lt ε G x₀ fun s hs ↦ ?_
  have hmem_s : s ∈ Finset.range t := Finset.mem_range.mpr hs
  simp only [hmem_s, ↓reduceDIte]
  exact (clamp01_eq_self (hmem s ω)).symm

private lemma measurable_pastTrajectory_apply {V : Type*} [Fintype V] {d : ℕ} (ε : ℝ)
    (G : ℕ → SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : V) :
    Measurable fun hist : Finset.range t → V → ℝ ↦ pastTrajectory ε G x₀ t hist i := by
  refine measurable_mixedHKTrajectory_apply ε (fun s u v ↦ MeasurableSet.const ((G s).Adj u v))
    (fun s j ↦ ?_) (x₀ := fun _ ↦ x₀) (fun _ ↦ measurable_const) t i
  by_cases hs : s ∈ Finset.range t
  · simp only [hs, ↓reduceDIte]
    exact (measurable_pi_apply j).comp
      (measurable_clamp01.comp (measurable_pi_apply (⟨s, hs⟩ : Finset.range t)))
  · simp only [hs, ↓reduceDIte]; exact measurable_const

private lemma measurable_coordWeightedEnergy_comp {V α : Type*} [Fintype V] [MeasurableSpace α]
    {d : ℕ} {R : ℝ} (hR : 1 ≤ R) {f : α → V → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : V, Measurable fun z ↦ f z i) :
    Measurable fun z ↦ coordWeightedEnergy R (f z) := by
  simp_rw [coordWeightedEnergy_def]
  refine Finset.measurable_sum _ fun k _ ↦ (continuous_sortedWeightedSum hR).measurable.comp ?_
  exact Measurable.of_eval fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.comp (hf i)

private lemma measurable_pastStep_apply {V : Type*} [Fintype V] {d : ℕ} (ε : ℝ)
    (G : ℕ → SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : V) :
    Measurable fun p : (V → ℝ) × (Finset.range t → V → ℝ) ↦
      mixedHKStep ε (G t) (clamp01 p.1) (pastTrajectory ε G x₀ t p.2) i := by
  refine measurable_mixedHKStep_apply ε (G_tilde := fun _ ↦ G t)
    (fun u v ↦ MeasurableSet.const ((G t).Adj u v))
    (fun j ↦ (measurable_pi_apply j).comp (measurable_clamp01.comp measurable_fst))
    (fun j ↦ (measurable_pastTrajectory_apply ε G x₀ t j).comp measurable_snd) i

private noncomputable def pastStepDrop {V : Type*} [Fintype V] {d : ℕ} (ε R : ℝ)
    (G : ℕ → SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (p : (V → ℝ) × (Finset.range t → V → ℝ)) : ℝ :=
  coordWeightedEnergy R (pastTrajectory ε G x₀ t p.2) -
    coordWeightedEnergy R
      (mixedHKStep ε (G t) (clamp01 p.1) (pastTrajectory ε G x₀ t p.2))

private lemma measurable_pastStepDrop_fst {V : Type*} [Fintype V] {d : ℕ} {ε R : ℝ} (hR : 1 ≤ R)
    (G : ℕ → SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable fun p : (V → ℝ) × (Finset.range t → V → ℝ) ↦
      coordWeightedEnergy R (pastTrajectory ε G x₀ t p.2) :=
  (measurable_coordWeightedEnergy_comp hR (measurable_pastTrajectory_apply ε G x₀ t)).comp
    measurable_snd

private lemma measurable_pastStepDrop_snd {V : Type*} [Fintype V] {d : ℕ} {ε R : ℝ} (hR : 1 ≤ R)
    (G : ℕ → SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable fun p : (V → ℝ) × (Finset.range t → V → ℝ) ↦
      coordWeightedEnergy R (mixedHKStep ε (G t) (clamp01 p.1) (pastTrajectory ε G x₀ t p.2)) :=
  measurable_coordWeightedEnergy_comp hR (measurable_pastStep_apply ε G x₀ t)

private lemma measurable_pastStepDrop {V : Type*} [Fintype V] {d : ℕ} {ε R : ℝ} (hR : 1 ≤ R)
    (G : ℕ → SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable (pastStepDrop ε R G x₀ t) := by
  unfold pastStepDrop
  exact (measurable_pastStepDrop_fst hR G x₀ t).sub (measurable_pastStepDrop_snd hR G x₀ t)

private lemma norm_pastStepDrop_le {V : Type*} [Fintype V] [Nonempty V] {d : ℕ} {ε R : ℝ}
    (hR : 1 ≤ R) (G : ℕ → SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (p : (V → ℝ) × (Finset.range t → V → ℝ)) :
    let sumR : ℝ := ∑ r : Fin (Fintype.card V), R ^ (r : ℕ)
    let mCoord : Fin d → ℝ := fun k ↦
      Finset.univ.inf' Finset.univ_nonempty fun i : V ↦ (x₀ i).ofLp k
    let MCoord : Fin d → ℝ := fun k ↦
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ (x₀ i).ofLp k
    ‖pastStepDrop ε R G x₀ t p‖ ≤
      (∑ k : Fin d, sumR * MCoord k) - (∑ k : Fin d, sumR * mCoord k) := by
  intro sumR mCoord MCoord
  have hcl_past : ∀ s j,
      (if hs : s ∈ Finset.range t then clamp01 (p.2 ⟨s, hs⟩) else 0) j ∈ Set.Icc 0 1 := by
    intro s j; split_ifs
    · exact clamp01_mem_Icc _ j
    · exact ⟨le_rfl, zero_le_one⟩
  have hm_Φ : ∀ k i, mCoord k ≤ (pastTrajectory ε G x₀ t p.2 i).ofLp k := fun k i ↦
    le_mixedHKTrajectory_ofLp hcl_past
      (fun j ↦ Finset.inf'_le (fun u : V ↦ (x₀ u).ofLp k) (Finset.mem_univ j)) t i
  have hM_Φ : ∀ k i, (pastTrajectory ε G x₀ t p.2 i).ofLp k ≤ MCoord k := fun k i ↦
    mixedHKTrajectory_ofLp_le hcl_past
      (fun j ↦ Finset.le_sup' (fun u : V ↦ (x₀ u).ofLp k) (Finset.mem_univ j)) t i
  have hΦ_lo := le_coordWeightedEnergy_of_le hR hm_Φ
  have hΦ_hi := coordWeightedEnergy_le_of_le hR hM_Φ
  have hs_lo := le_coordWeightedEnergy_of_le hR fun k i ↦
    le_mixedHKStep_ofLp (ε := ε) (G_tilde := G t) (clamp01_mem_Icc p.1) (hm_Φ k) i
  have hs_hi := coordWeightedEnergy_le_of_le hR fun k i ↦
    mixedHKStep_ofLp_le (ε := ε) (G_tilde := G t) (clamp01_mem_Icc p.1) (hM_Φ k) i
  dsimp only [pastStepDrop, sumR]
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma step_prob_le_coordWeightedEnergy_drop_of_group {V Ω : Type*} [Fintype V]
    [Nonempty V] [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} {α : ℕ → Ω → V → ℝ}
    (hG : IsGroupMixedHK P α) (G : ℕ → SimpleGraph V) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {θ p_min : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hp_pos : 0 < p_min)
    (hp_le : ∀ (t : ℕ) (j : V), p_min ≤ (P {ω : Ω | θ ≤ 1 - α t ω j}).toReal)
    (x₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let η : ℝ := p_min * θ / (Fintype.card V : ℝ)
    let R : ℝ := 1 + 2 / η
    let x := fun s ω ↦ mixedHKTrajectory ε G (fun k ↦ α k ω) x₀ s
    (η * δ / 2) *
        P.real {ω : Ω | ¬ AllComponentsDeltaTrivial δ (profileGraph ε (G t) (x t ω)) (x t ω)} ≤
      ∫ ω : Ω, (coordWeightedEnergy R (x t ω) - coordWeightedEnergy R (x (t + 1) ω)) ∂P := by
  intro η R x
  have ⟨hprob, hmeas_α, hmem_Icc, hindep, _, _⟩ := hG
  have : IsProbabilityMeasure P := hprob
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hη_pos : 0 < η := div_pos (mul_pos hp_pos hθ0) hcard_pos
  have hR_ge : 1 ≤ R := by dsimp only [R]; linarith [div_pos zero_lt_two hη_pos]
  let pastSpace := Finset.range t → V → ℝ
  let X_a : Ω → (V → ℝ) := α t
  let X_h : Ω → pastSpace := fun ω s ↦ α s.1 ω
  have hXa : Measurable X_a := hmeas_α t
  have hXh : Measurable X_h := Measurable.of_eval fun s ↦ hmeas_α s.1
  have hΦ_eq : ∀ ω : Ω, x t ω = pastTrajectory ε G x₀ t (X_h ω) := fun ω ↦
    pastTrajectory_eq ε G hmem_Icc x₀ t ω
  let sumR : ℝ := ∑ r : Fin (Fintype.card V), R ^ (r : ℕ)
  let mCoord : Fin d → ℝ := fun k ↦
    Finset.univ.inf' Finset.univ_nonempty fun i : V ↦ (x₀ i).ofLp k
  let MCoord : Fin d → ℝ := fun k ↦
    Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ (x₀ i).ofLp k
  let C_b : ℝ := (∑ k : Fin d, sumR * MCoord k) - (∑ k : Fin d, sumR * mCoord k)
  let μ_a : Measure (V → ℝ) := P.map X_a
  let μ_h : Measure pastSpace := P.map X_h
  have hΔ'_meas : Measurable (pastStepDrop ε R G x₀ t) :=
    measurable_pastStepDrop hR_ge G x₀ t
  have hΔ'_int : Integrable (pastStepDrop ε R G x₀ t) (μ_a.prod μ_h) :=
    Integrable.of_bound hΔ'_meas.aestronglyMeasurable C_b
      (Eventually.of_forall (norm_pastStepDrop_le hR_ge G x₀ t))
  have hind_blocks : IndepFun (fun ω (k : ({t} : Finset ℕ)) ↦ α k.1 ω) X_h P :=
    hindep.indepFun_finset {t} (Finset.range t) (by simp) hmeas_α
  have hind_t_past : IndepFun X_a X_h P := by
    let t_idx : ({t} : Finset ℕ) := ⟨t, Finset.mem_singleton_self t⟩
    exact hind_blocks.comp (measurable_pi_apply t_idx) measurable_id
  have hmap_prod : P.map (fun ω ↦ (X_a ω, X_h ω)) = μ_a.prod μ_h :=
    hind_t_past.map_prod_eq_prod_map_map hXa.aemeasurable hXh.aemeasurable
  have hΔ'_eq_x : ∀ ω : Ω,
      pastStepDrop ε R G x₀ t (X_a ω, X_h ω) =
        coordWeightedEnergy R (x t ω) - coordWeightedEnergy R (x (t + 1) ω) := fun ω ↦ by
    have hx_succ : x (t + 1) ω = mixedHKStep ε (G t) (α t ω) (x t ω) := rfl
    dsimp only [pastStepDrop]
    rw [← hΦ_eq ω, clamp01_eq_self (hmem_Icc t ω), ← hx_succ]
  let F : pastSpace → ℝ := fun hist ↦ ∫ a : V → ℝ, pastStepDrop ε R G x₀ t (a, hist) ∂μ_a
  have hF_int : Integrable F μ_h := hΔ'_int.integral_prod_right
  have h_int_eq :
      (∫ ω : Ω, (coordWeightedEnergy R (x t ω) - coordWeightedEnergy R (x (t + 1) ω)) ∂P) =
        ∫ hist : pastSpace, F hist ∂μ_h := by
    calc (∫ ω : Ω, (coordWeightedEnergy R (x t ω) - coordWeightedEnergy R (x (t + 1) ω)) ∂P)
        = ∫ ω : Ω, pastStepDrop ε R G x₀ t (X_a ω, X_h ω) ∂P := by simp_rw [← hΔ'_eq_x]
      _ = ∫ p : (V → ℝ) × pastSpace, pastStepDrop ε R G x₀ t p
            ∂(P.map (fun ω ↦ (X_a ω, X_h ω))) :=
          (integral_map (hXa.prodMk hXh).aemeasurable hΔ'_meas.aestronglyMeasurable).symm
      _ = ∫ p : (V → ℝ) × pastSpace, pastStepDrop ε R G x₀ t p ∂(μ_a.prod μ_h) := by
          rw [hmap_prod]
      _ = ∫ hist : pastSpace, F hist ∂μ_h := integral_prod_symm _ hΔ'_int
  have hF_drop : ∀ hist : pastSpace,
      0 ≤ F hist ∧
        (¬ AllComponentsDeltaTrivial δ
            (profileGraph ε (G t) (pastTrajectory ε G x₀ t hist))
            (pastTrajectory ε G x₀ t hist) →
          η * δ / 2 ≤ F hist) := by
    intro hist
    have hF_eq :
        F hist =
          ∫ ω : Ω,
            (coordWeightedEnergy R (pastTrajectory ε G x₀ t hist) -
              coordWeightedEnergy R
                (mixedHKStep ε (G t) (α t ω) (pastTrajectory ε G x₀ t hist))) ∂P := by
      have hm_left : Measurable fun a : V → ℝ ↦ pastStepDrop ε R G x₀ t (a, hist) :=
        hΔ'_meas.comp (measurable_id.prodMk measurable_const)
      calc F hist = ∫ ω : Ω, pastStepDrop ε R G x₀ t (α t ω, hist) ∂P :=
            integral_map hXa.aemeasurable hm_left.aestronglyMeasurable
        _ = ∫ ω : Ω,
              (coordWeightedEnergy R (pastTrajectory ε G x₀ t hist) -
                coordWeightedEnergy R
                  (mixedHKStep ε (G t) (α t ω) (pastTrajectory ε G x₀ t hist))) ∂P := by
            refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
            dsimp only [pastStepDrop]
            rw [clamp01_eq_self (hmem_Icc t ω)]
    rw [hF_eq]
    have hres := integral_coordWeightedEnergy_sub_mixedHKStep_ge (ε := ε) hθ0 hθ1 hp_pos (G t)
      (hmeas_α t) (hmem_Icc t) (hp_le t) (pastTrajectory ε G x₀ t hist)
    dsimp only at hres
    exact ⟨hres.1, fun hbad ↦ (hres.2 hδ.le hbad).le⟩
  let E_h : Set pastSpace :=
    {hist : pastSpace |
      ¬ AllComponentsDeltaTrivial δ
          (profileGraph ε (G t) (pastTrajectory ε G x₀ t hist))
          (pastTrajectory ε G x₀ t hist)}
  have hEh_meas : MeasurableSet E_h :=
    measurableSet_not_allComponentsDeltaTrivial_profileGraph ε δ (G t)
      (measurable_pastTrajectory_apply ε G x₀ t)
  have hpre_eq : X_h ⁻¹' E_h =
      {ω : Ω | ¬ AllComponentsDeltaTrivial δ (profileGraph ε (G t) (x t ω)) (x t ω)} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_h, ← hΦ_eq ω]
  have hPreal_eq :
      μ_h.real E_h =
        P.real {ω : Ω | ¬ AllComponentsDeltaTrivial δ (profileGraph ε (G t) (x t ω)) (x t ω)} := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      Measure.map_apply hXh hEh_meas, hpre_eq]
  rw [h_int_eq, ← hPreal_eq]
  calc (η * δ / 2) * μ_h.real E_h
      ≤ ∫ hist in E_h, F hist ∂μ_h :=
        MeasureTheory.setIntegral_ge_of_const_le_real hEh_meas (measure_ne_top μ_h E_h)
          (fun hist hhist ↦ (hF_drop hist).2 hhist) hF_int.integrableOn
    _ ≤ ∫ hist : pastSpace, F hist ∂μ_h :=
        MeasureTheory.setIntegral_le_integral hF_int
          (Eventually.of_forall fun hist ↦ (hF_drop hist).1)

/-- **Asymptotic componentwise `δ`-triviality for group interaction in full generality**: for any
group-interaction mixed HK process `IsGroupMixedHK P α` on an **arbitrary time-varying social
graph sequence** `G : ℕ → SimpleGraph V` (`ε : ℝ`, `0 < δ`), almost surely all connected
components of the profile graph are eventually `δ`-trivial, without completeness or
full-participation assumptions. -/
theorem eventually_allComponentsDeltaTrivial_ae_of_group {V Ω : Type*} [Fintype V]
    [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} {α : ℕ → Ω → V → ℝ} (hG : IsGroupMixedHK P α)
    (G : ℕ → SimpleGraph V) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x₀ : V → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
      let x := mixedHKTrajectory ε G (fun s ↦ α s ω) x₀
      AllComponentsDeltaTrivial δ (profileGraph ε (G t) (x t)) (x t) := by
  by_cases hV : Nonempty V
  · have ⟨hprob, hmeas_α, hmem_Icc, _, _, _⟩ := hG
    have : IsProbabilityMeasure P := hprob
    obtain ⟨θ, p_min, hθ0, hθ1, hp_pos, hp_le⟩ := exists_unif_theta_pmin_of_group hG
    let η : ℝ := p_min * θ / (Fintype.card V : ℝ)
    let R : ℝ := 1 + 2 / η
    have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hη_pos : 0 < η := div_pos (mul_pos hp_pos hθ0) hcard_pos
    have hR_ge : 1 ≤ R := by dsimp only [R]; linarith [div_pos zero_lt_two hη_pos]
    let mCoord : Fin d → ℝ := fun k ↦
      Finset.univ.inf' Finset.univ_nonempty fun i : V ↦ (x₀ i).ofLp k
    let MCoord : Fin d → ℝ := fun k ↦
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ (x₀ i).ofLp k
    let sumR : ℝ := ∑ r : Fin (Fintype.card V), R ^ (r : ℕ)
    let B₀ : ℝ := ∑ k : Fin d, sumR * mCoord k
    let B₁ : ℝ := ∑ k : Fin d, sumR * MCoord k
    let x : ℕ → Ω → V → EuclideanSpace ℝ (Fin d) := fun t ω ↦
      mixedHKTrajectory ε G (fun s ↦ α s ω) x₀ t
    let B : ℕ → Set Ω := fun t ↦
      {ω : Ω | ¬ AllComponentsDeltaTrivial δ (profileGraph ε (G t) (x t ω)) (x t ω)}
    have hx_meas : ∀ (t : ℕ) (i : V), Measurable fun ω : Ω ↦ x t ω i := fun t i ↦
      measurable_mixedHKTrajectory_apply ε (fun s u v ↦ MeasurableSet.const ((G s).Adj u v))
        (fun s j ↦ (measurable_pi_apply j).comp (hmeas_α s)) (x₀ := fun _ ↦ x₀)
        (fun _ ↦ measurable_const) t i
    have hx_bounds : ∀ (t : ℕ) (ω : Ω),
        B₀ ≤ coordWeightedEnergy R (x t ω) ∧ coordWeightedEnergy R (x t ω) ≤ B₁ := by
      intro t ω
      refine ⟨le_coordWeightedEnergy_of_le hR_ge fun k i ↦ ?_,
        coordWeightedEnergy_le_of_le hR_ge fun k i ↦ ?_⟩
      · exact le_mixedHKTrajectory_ofLp (fun s j ↦ hmem_Icc s ω j)
          (fun j ↦ Finset.inf'_le (fun u : V ↦ (x₀ u).ofLp k) (Finset.mem_univ j)) t i
      · exact mixedHKTrajectory_ofLp_le (fun s j ↦ hmem_Icc s ω j)
          (fun j ↦ Finset.le_sup' (fun u : V ↦ (x₀ u).ofLp k) (Finset.mem_univ j)) t i
    have hE_int : ∀ t : ℕ, Integrable (fun ω : Ω ↦ coordWeightedEnergy R (x t ω)) P := by
      intro t
      have hm_E : Measurable fun ω : Ω ↦ coordWeightedEnergy R (x t ω) :=
        measurable_coordWeightedEnergy_comp hR_ge (hx_meas t)
      refine Integrable.of_bound hm_E.aestronglyMeasurable (max |B₀| |B₁|)
        (Eventually.of_forall fun ω ↦ ?_)
      have hb := hx_bounds t ω
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(neg_le.mp ((neg_le_abs B₀).trans (le_max_left _ _))).trans hb.1,
        hb.2.trans ((le_abs_self B₁).trans (le_max_right _ _))⟩
    let C_r : ℝ := (B₁ - B₀) / (η * δ / 2)
    have hcoeff_pos : 0 < η * δ / 2 := by positivity
    have hfin_bound : ∀ N : ℕ, ∑ t ∈ Finset.range N, P (B t) ≤ ENNReal.ofReal C_r := by
      intro N
      have hsum_real : (η * δ / 2) * ∑ t ∈ Finset.range N, P.real (B t) ≤ B₁ - B₀ := by
        calc (η * δ / 2) * ∑ t ∈ Finset.range N, P.real (B t)
            = ∑ t ∈ Finset.range N, (η * δ / 2) * P.real (B t) := Finset.mul_sum _ _ _
          _ ≤ ∑ t ∈ Finset.range N,
                ∫ ω : Ω,
                  (coordWeightedEnergy R (x t ω) - coordWeightedEnergy R (x (t + 1) ω)) ∂P :=
              Finset.sum_le_sum fun t _ ↦
                step_prob_le_coordWeightedEnergy_drop_of_group hG G ε hδ hθ0 hθ1 hp_pos hp_le x₀ t
          _ = ∫ ω : Ω,
                ∑ t ∈ Finset.range N,
                  (coordWeightedEnergy R (x t ω) - coordWeightedEnergy R (x (t + 1) ω)) ∂P :=
              (MeasureTheory.integral_finsetSum _ fun t _ ↦
                (hE_int t).sub (hE_int (t + 1))).symm
          _ = ∫ ω : Ω, (coordWeightedEnergy R (x 0 ω) - coordWeightedEnergy R (x N ω)) ∂P := by
              refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
              exact Finset.sum_range_sub' (fun t ↦ coordWeightedEnergy R (x t ω)) N
          _ ≤ ∫ _ω : Ω, (B₁ - B₀) ∂P :=
              integral_mono ((hE_int 0).sub (hE_int N)) (integrable_const _) fun ω ↦ by
                have h0 := hx_bounds 0 ω
                have hN := hx_bounds N ω
                linarith
          _ = B₁ - B₀ := by
              rw [integral_const, smul_eq_mul, MeasureTheory.measureReal_def,
                measure_univ, ENNReal.toReal_one, one_mul]
      have hsum_le_Cr : ∑ t ∈ Finset.range N, P.real (B t) ≤ C_r := by
        rw [← le_div_iff₀' hcoeff_pos] at hsum_real
        exact hsum_real
      calc ∑ t ∈ Finset.range N, P (B t)
          = ∑ t ∈ Finset.range N, ENNReal.ofReal (P.real (B t)) :=
            Finset.sum_congr rfl fun t _ ↦
              (MeasureTheory.ofReal_measureReal (measure_ne_top P (B t))).symm
        _ = ENNReal.ofReal (∑ t ∈ Finset.range N, P.real (B t)) :=
            (ENNReal.ofReal_sum_of_nonneg fun t _ ↦ ENNReal.toReal_nonneg).symm
        _ ≤ ENNReal.ofReal C_r := ENNReal.ofReal_le_ofReal hsum_le_Cr
    have htsum_ne_top : (∑' t : ℕ, P (B t)) ≠ ∞ := by
      have htsum_le : (∑' t : ℕ, P (B t)) ≤ ENNReal.ofReal C_r := by
        rw [ENNReal.tsum_eq_iSup_nat]
        exact iSup_le hfin_bound
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
    have hbc : P (limsup B atTop) = 0 := MeasureTheory.measure_limsup_atTop_eq_zero htsum_ne_top
    rw [ae_iff]
    refine measure_mono_null ?_ hbc
    intro ω hω
    rw [Filter.mem_limsup_iff_frequently_mem]
    simpa only [Set.mem_ofPred_eq, not_eventually, B, x] using hω
  · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ C ↦
      False.elim (hV ⟨C.nonempty_supp.some⟩)

/-- **Finite-time hitting theorem (group interaction in full generality)**: under
`IsGroupMixedHK P α` on any time-varying social graph sequence `G : ℕ → SimpleGraph V` (`ε : ℝ`,
`0 < δ`), the hitting time `τ_δ` is almost surely finite. -/
theorem hittingTime_lt_top_ae_of_group {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {α : ℕ → Ω → V → ℝ} (hG : IsGroupMixedHK P α)
    (G : ℕ → SimpleGraph V) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x₀ : V → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, hittingTime δ ε G (fun s ↦ α s ω) x₀ < ⊤ := by
  filter_upwards [eventually_allComponentsDeltaTrivial_ae_of_group hG G ε hδ x₀] with ω hω
  obtain ⟨t, ht⟩ := eventually_atTop.mp hω
  exact hittingTime_lt_top_iff.mpr ⟨t, ht t le_rfl⟩

/-- **Consensus theorem (group interaction in full generality)**: under `IsGroupMixedHK P α` on
any time-varying social graph sequence `G : ℕ → SimpleGraph V` (`0 < ε`), if `G t` is connected
infinitely often and the trajectory is `ε`-trivial almost surely, then `maxDist (x t) → 0`
almost surely. -/
theorem tendsto_maxDist_zero_ae_of_group {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {α : ℕ → Ω → V → ℝ} (hG : IsGroupMixedHK P α)
    (G : ℕ → SimpleGraph V) {ε : ℝ} (hε : 0 < ε) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (hconn : ∃ᶠ t : ℕ in atTop, (G t).Connected)
    (heps : ∀ᵐ ω ∂P, ∀ t : ℕ,
      IsDeltaTrivial ε (mixedHKTrajectory ε G (fun s ↦ α s ω) x₀ t)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ maxDist (mixedHKTrajectory ε G (fun s ↦ α s ω) x₀ t))
      atTop (nhds 0) := by
  have hmem_Icc := hG.2.2.1
  have hasym := ae_forall_pos_eventually_allComponentsDeltaTrivial
    (G_tilde := fun t _ ↦ G t) (α := α) (x₀ := x₀)
    fun δ hδ ↦ eventually_allComponentsDeltaTrivial_ae_of_group hG G ε hδ x₀
  filter_upwards [heps, hasym] with ω hω_eps hω_asym
  exact tendsto_maxDist_zero_of_eventually_allComponentsDeltaTrivial hε G
    (fun t i ↦ hmem_Icc t ω i) x₀ hω_eps hω_asym hconn

/-! #### Specializations to Asynchronous and Synchronous HK on Time-Varying Social Graphs -/

/-- **Asynchronous HK asymptotic componentwise `δ`-triviality on time-varying social graphs**
`G : ℕ → SimpleGraph (Fin (n + 1))`. -/
theorem eventually_allComponentsDeltaTrivial_ae_asyncHK_timeVarying {n d : ℕ}
    (G : ℕ → SimpleGraph (Fin (n + 1))) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x₀ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(asyncHKMeasure n), ∀ᶠ t : ℕ in atTop,
      let x := mixedHKTrajectory ε G (fun s ↦ asyncHKStubbornness s ω) x₀
      AllComponentsDeltaTrivial δ (profileGraph ε (G t) (x t)) (x t) :=
  eventually_allComponentsDeltaTrivial_ae_of_group (isGroupMixedHK_asyncHK n) G ε hδ x₀

/-- **Asynchronous HK finite-time hitting theorem on time-varying social graphs**
`G : ℕ → SimpleGraph (Fin (n + 1))`. -/
theorem hittingTime_lt_top_ae_asyncHK_timeVarying {n d : ℕ}
    (G : ℕ → SimpleGraph (Fin (n + 1))) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x₀ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(asyncHKMeasure n),
      hittingTime δ ε G (fun s ↦ asyncHKStubbornness s ω) x₀ < ⊤ :=
  hittingTime_lt_top_ae_of_group (isGroupMixedHK_asyncHK n) G ε hδ x₀

/-- **Asynchronous HK consensus on time-varying social graphs** `G : ℕ → SimpleGraph (Fin (n + 1))`
whenever `G t` is connected infinitely often and `x₀` is `ε`-trivial (`0 < ε`). -/
theorem tendsto_maxDist_zero_ae_asyncHK_timeVarying {n d : ℕ}
    (G : ℕ → SimpleGraph (Fin (n + 1))) {ε : ℝ} (hε : 0 < ε)
    {x₀ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} (hx₀ : IsDeltaTrivial ε x₀)
    (hconn : ∃ᶠ t : ℕ in atTop, (G t).Connected) :
    ∀ᵐ ω ∂(asyncHKMeasure n), Tendsto
      (fun t : ℕ ↦
        maxDist (mixedHKTrajectory ε G (fun s ↦ asyncHKStubbornness s ω) x₀ t))
      atTop (nhds 0) :=
  tendsto_maxDist_zero_ae_of_group (isGroupMixedHK_asyncHK n) G hε x₀ hconn
    (Eventually.of_forall fun ω t ↦
      hx₀.mixedHKTrajectory (fun s i ↦ (isGroupMixedHK_asyncHK n).2.2.1 s ω i) t)

/-- **Deterministic synchronous HK on arbitrary time-varying social graphs**
`G : ℕ → SimpleGraph V`: all components of `profileGraph ε (G t) (x t)` are eventually
`δ`-trivial for every `δ > 0`. -/
theorem eventually_allComponentsDeltaTrivial_syncHK_timeVarying {V : Type*} [Fintype V] {d : ℕ}
    (G : ℕ → SimpleGraph V) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (x₀ : V → EuclideanSpace ℝ (Fin d)) :
    ∀ᶠ t : ℕ in atTop,
      let x := mixedHKTrajectory ε G (fun _ _ ↦ (0 : ℝ)) x₀
      AllComponentsDeltaTrivial δ (profileGraph ε (G t) (x t)) (x t) :=
  eventually_allComponentsDeltaTrivial_of_eventually_typeSymmetric ε hδ G
    (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩) x₀ le_rfl zero_lt_one
    (Eventually.of_forall fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩)

/-- **Deterministic synchronous HK consensus on time-varying social graphs** whenever `G t` is
connected infinitely often and `x₀` is `ε`-trivial (`0 < ε`). -/
theorem tendsto_maxDist_zero_syncHK_timeVarying {V : Type*} [Fintype V] {d : ℕ}
    (G : ℕ → SimpleGraph V) {ε : ℝ} (hε : 0 < ε) {x₀ : V → EuclideanSpace ℝ (Fin d)}
    (hx₀ : IsDeltaTrivial ε x₀) (hconn : ∃ᶠ t : ℕ in atTop, (G t).Connected) :
    Tendsto (fun t : ℕ ↦ maxDist (mixedHKTrajectory ε G (fun _ _ ↦ (0 : ℝ)) x₀ t))
      atTop (nhds 0) :=
  tendsto_maxDist_zero_of_isDeltaTrivial_init_of_frequently_connected hε G
    (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩) hx₀
    (fun _ hδ ↦ eventually_allComponentsDeltaTrivial_syncHK_timeVarying G ε hδ x₀) hconn

/-- **Probabilistic synchronous HK consensus on time-varying social graphs** whenever `G t` is
connected infinitely often and `x₀` is `ε`-trivial (`0 < ε`). -/
theorem tendsto_maxDist_zero_ae_syncHK_timeVarying {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (G : ℕ → SimpleGraph V) {ε : ℝ}
    (hε : 0 < ε) {x₀ : V → EuclideanSpace ℝ (Fin d)} (hx₀ : IsDeltaTrivial ε x₀)
    (hconn : ∃ᶠ t : ℕ in atTop, (G t).Connected) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℕ ↦ maxDist (mixedHKTrajectory ε G (fun s ↦ syncHKStubbornness s ω) x₀ t))
      atTop (nhds 0) :=
  tendsto_maxDist_zero_ae_of_group (isGroupMixedHK_syncHK P) G hε x₀ hconn
    (Eventually.of_forall fun ω t ↦
      hx₀.mixedHKTrajectory (fun s i ↦ (isGroupMixedHK_syncHK P).2.2.1 s ω i) t)

end GroupTimeVarying

/-! ### 4. Pair-Interaction and Deffuant Convergence (Theorem 5, Corollaries 6–7) -/

section PairInteractionConvergence

/-- **Asymptotic componentwise `δ`-triviality (pair interaction in full generality)**: for any
pair-interaction mixed HK process `IsPairMixedHK P G α U` on an **arbitrary time-varying social
graph sequence** `G : ℕ → SimpleGraph V` with **arbitrary asymmetric agent-dependent rates**
`α t ω i`, if `limsup_{t → ∞} maxActiveStubbornness (α t ω) < 1` almost surely, then for every
`δ > 0`, almost surely all components of the profile graph are eventually `δ`-trivial. -/
theorem eventually_allComponentsDeltaTrivial_ae_of_pair {V Ω : Type*} [Fintype V]
    [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} {G : ℕ → SimpleGraph V} {α : ℕ → Ω → V → ℝ}
    {U : ℕ → Ω → Finset (Sym2 V)} (hP : IsPairMixedHK P G α U) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x₀ : V → EuclideanSpace ℝ (Fin d))
    (hlim : ∀ᵐ ω ∂P, limsup (fun t : ℕ ↦ maxActiveStubbornness (α t ω)) atTop < 1) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
      let x := mixedHKTrajectory ε (fun s ↦ pairUpdateGraph (U s ω) (G s)) (fun s ↦ α s ω) x₀
      AllComponentsDeltaTrivial δ
        (profileGraph ε (pairUpdateGraph (U t ω) (G t)) (x t)) (x t) := by
  obtain ⟨_, _, _, hmem_Icc, _, _, _, _, hsupp, _⟩ := hP
  filter_upwards [hlim] with ω hω_lim
  obtain ⟨γ, hγ0, hγ1, hγ_ev⟩ := exists_gamma_eventually_le_of_limsup_lt_one
    (fun t ↦ ⟨maxActiveStubbornness_nonneg _, maxActiveStubbornness_le_one _⟩) hω_lim
  refine eventually_allComponentsDeltaTrivial_of_eventually_typeSymmetric ε hδ
    (fun s ↦ pairUpdateGraph (U s ω) (G s)) (fun s i ↦ hmem_Icc s ω i) x₀ hγ0 hγ1 ?_
  filter_upwards [hγ_ev] with t ht_γ
  dsimp only
  intro i j hadj
  have hmemU : s(i, j) ∈ U t ω := (pairUpdateGraph_adj.mp (profileGraph_adj.mp hadj).1).1
  have hi_vert : i ∈ matchingVerts (U t ω) := ⟨s(i, j), hmemU, Sym2.mem_mk_left i j⟩
  have hj_vert : j ∈ matchingVerts (U t ω) := ⟨s(i, j), hmemU, Sym2.mem_mk_right i j⟩
  have hi_lt : α t ω i < 1 := by
    have : i ∈ {v : V | α t ω v < 1} := hsupp t ω ▸ hi_vert; exact this
  have hj_lt : α t ω j < 1 := by
    have : j ∈ {v : V | α t ω v < 1} := hsupp t ω ▸ hj_vert; exact this
  exact ⟨(le_maxActiveStubbornness_of_lt_one hi_lt).trans ht_γ,
    (le_maxActiveStubbornness_of_lt_one hj_lt).trans ht_γ⟩

/-- **Finite-time hitting theorem (pair interaction in full generality)**: for any
pair-interaction mixed HK process `IsPairMixedHK P G α U` on arbitrary time-varying `G` with
arbitrary asymmetric rates `α` satisfying `limsup maxActiveStubbornness < 1` almost surely, the
hitting time `τ_δ` is almost surely finite for every `δ > 0`. -/
theorem hittingTime_lt_top_ae_of_pair {V Ω : Type*} [Fintype V] [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {G : ℕ → SimpleGraph V} {α : ℕ → Ω → V → ℝ} {U : ℕ → Ω → Finset (Sym2 V)}
    (hP : IsPairMixedHK P G α U) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x₀ : V → EuclideanSpace ℝ (Fin d))
    (hlim : ∀ᵐ ω ∂P, limsup (fun t : ℕ ↦ maxActiveStubbornness (α t ω)) atTop < 1) :
    ∀ᵐ ω ∂P,
      hittingTime δ ε (fun s ↦ pairUpdateGraph (U s ω) (G s)) (fun s ↦ α s ω) x₀ < ⊤ := by
  filter_upwards [eventually_allComponentsDeltaTrivial_ae_of_pair hP ε hδ x₀ hlim] with ω hω
  obtain ⟨t, ht⟩ := eventually_atTop.mp hω
  exact hittingTime_lt_top_iff.mpr ⟨t, ht t le_rfl⟩

/-- **Consensus theorem (pair interaction in full generality)**: under `IsPairMixedHK P G α U`
(`0 < ε`) with `limsup maxActiveStubbornness < 1` almost surely, if the update graph
`pairUpdateGraph (U t ω) (G t)` is connected infinitely often almost surely and the trajectory is
`ε`-trivial almost surely, then `maxDist (x t) → 0` almost surely. -/
theorem tendsto_maxDist_zero_ae_of_pair {V Ω : Type*} [Fintype V] [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {G : ℕ → SimpleGraph V} {α : ℕ → Ω → V → ℝ} {U : ℕ → Ω → Finset (Sym2 V)}
    (hP : IsPairMixedHK P G α U) {ε : ℝ} (hε : 0 < ε) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (hlim : ∀ᵐ ω ∂P, limsup (fun t : ℕ ↦ maxActiveStubbornness (α t ω)) atTop < 1)
    (hconn : ∀ᵐ ω ∂P, ∃ᶠ t : ℕ in atTop, (pairUpdateGraph (U t ω) (G t)).Connected)
    (heps : ∀ᵐ ω ∂P, ∀ t : ℕ,
      IsDeltaTrivial ε
        (mixedHKTrajectory ε (fun s ↦ pairUpdateGraph (U s ω) (G s)) (fun s ↦ α s ω) x₀ t)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℕ ↦
        maxDist (mixedHKTrajectory ε (fun s ↦ pairUpdateGraph (U s ω) (G s))
          (fun s ↦ α s ω) x₀ t))
      atTop (nhds 0) := by
  have hmem_Icc := hP.2.2.2.1
  have hasym := ae_forall_pos_eventually_allComponentsDeltaTrivial
    (G_tilde := fun t ω ↦ pairUpdateGraph (U t ω) (G t)) (α := α) (x₀ := x₀)
    fun δ hδ ↦ eventually_allComponentsDeltaTrivial_ae_of_pair hP ε hδ x₀ hlim
  filter_upwards [heps, hconn, hasym] with ω hω_eps hω_conn hω_asym
  exact tendsto_maxDist_zero_of_eventually_allComponentsDeltaTrivial hε
    (fun s ↦ pairUpdateGraph (U s ω) (G s)) (fun s i ↦ hmem_Icc s ω i) x₀
    hω_eps hω_asym hω_conn

/-! #### Specializations to the Deffuant Model -/

/-- **Deffuant asymptotic componentwise `δ`-triviality** on any nonempty-edge graph `G ≠ ⊥` on
`Fin n` with convergence parameter `μ ∈ (0, 1/2]`. -/
theorem eventually_allComponentsDeltaTrivial_ae_deffuant {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ≠ ⊥) {μ : ℝ} (hμ : μ ∈ Set.Ioc 0 (1 / 2)) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(deffuantMeasure G), ∀ᶠ t : ℕ in atTop,
      let x := mixedHKTrajectory ε (fun s ↦ pairUpdateGraph (deffuantMatching G s ω) G)
        (fun s ↦ deffuantStubbornness G μ s ω) x₀
      AllComponentsDeltaTrivial δ
        (profileGraph ε (pairUpdateGraph (deffuantMatching G t ω) G) (x t)) (x t) := by
  refine eventually_allComponentsDeltaTrivial_ae_of_pair (isPairMixedHK_deffuant hG hμ) ε hδ x₀ ?_
  refine Eventually.of_forall fun ω ↦ ?_
  have hconst : (fun t : ℕ ↦ maxActiveStubbornness (deffuantStubbornness G μ t ω)) =
      fun _ ↦ 1 - 2 * μ :=
    funext fun t ↦ maxActiveStubbornness_deffuantStubbornness G hμ t ω
  rw [hconst, Filter.limsup_const]
  linarith [hμ.1]

/-- **Deffuant finite-time hitting theorem** on any nonempty-edge graph `G ≠ ⊥` on `Fin n` with
`μ ∈ (0, 1/2]`. -/
theorem hittingTime_lt_top_ae_deffuant {n d : ℕ} {G : SimpleGraph (Fin n)} (hG : G ≠ ⊥) {μ : ℝ}
    (hμ : μ ∈ Set.Ioc 0 (1 / 2)) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(deffuantMeasure G),
      hittingTime δ ε (fun s ↦ pairUpdateGraph (deffuantMatching G s ω) G)
        (fun s ↦ deffuantStubbornness G μ s ω) x₀ < ⊤ := by
  filter_upwards [eventually_allComponentsDeltaTrivial_ae_deffuant hG hμ ε hδ x₀] with ω hω
  obtain ⟨t, ht⟩ := eventually_atTop.mp hω
  exact hittingTime_lt_top_iff.mpr ⟨t, ht t le_rfl⟩

/-- **Deffuant consensus on two agents (non-vacuity witness for
`tendsto_maxDist_zero_ae_of_pair`)**: on `Fin 2` with `G = ⊤`, `0 < ε`, `μ ∈ (0, 1/2]`, and any
`ε`-trivial initial profile `x₀`, `pairUpdateGraph` is connected at every step and
`maxDist (x t) → 0` almost surely. -/
theorem tendsto_maxDist_zero_ae_deffuant_fin_two {d : ℕ} {μ : ℝ} (hμ : μ ∈ Set.Ioc 0 (1 / 2))
    {ε : ℝ} (hε : 0 < ε) {x₀ : Fin 2 → EuclideanSpace ℝ (Fin d)} (hx₀ : IsDeltaTrivial ε x₀) :
    ∀ᵐ ω ∂(deffuantMeasure (⊤ : SimpleGraph (Fin 2))), Tendsto
      (fun t : ℕ ↦
        maxDist (mixedHKTrajectory ε
          (fun s ↦ pairUpdateGraph (deffuantMatching (⊤ : SimpleGraph (Fin 2)) s ω) ⊤)
          (fun s ↦ deffuantStubbornness (⊤ : SimpleGraph (Fin 2)) μ s ω) x₀ t))
      atTop (nhds 0) := by
  have hP := isPairMixedHK_deffuant_top (n := 2) le_rfl hμ
  refine tendsto_maxDist_zero_ae_of_pair hP hε x₀ ?_ ?_ ?_
  · refine Eventually.of_forall fun ω ↦ ?_
    have hconst : (fun t : ℕ ↦
        maxActiveStubbornness (deffuantStubbornness (⊤ : SimpleGraph (Fin 2)) μ t ω)) =
        fun _ ↦ 1 - 2 * μ :=
      funext fun t ↦ maxActiveStubbornness_deffuantStubbornness ⊤ hμ t ω
    rw [hconst, Filter.limsup_const]
    linarith [hμ.1]
  · refine Eventually.of_forall fun ω ↦ Frequently.of_forall fun t ↦ ?_
    have hmem : deffuantEdgeOfIndex (⊤ : SimpleGraph (Fin 2)) (ω t) ∈
        (⊤ : SimpleGraph (Fin 2)).edgeSet :=
      deffuantEdgeOfIndex_mem_edgeSet ⊤ (ω t)
    have h01 : deffuantEdgeOfIndex (⊤ : SimpleGraph (Fin 2)) (ω t) = s((0 : Fin 2), 1) := by
      rcases Sym2.mk_surjective (deffuantEdgeOfIndex (⊤ : SimpleGraph (Fin 2)) (ω t)) with
        ⟨⟨u, v⟩, huv⟩
      rw [← huv] at hmem ⊢
      have hne : u ≠ v :=
        (SimpleGraph.top_adj u v).mp ((⊤ : SimpleGraph (Fin 2)).mem_edgeSet.mp hmem)
      fin_cases u <;> fin_cases v
      · exact (hne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hne rfl).elim
    have hadj01 :
        (pairUpdateGraph (deffuantMatching (⊤ : SimpleGraph (Fin 2)) t ω) ⊤).Adj 0 1 := by
      rw [pairUpdateGraph_adj, deffuantMatching_apply, h01]
      exact ⟨Finset.mem_singleton_self _, by decide⟩
    refine ⟨fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact hadj01.reachable
    · exact hadj01.symm.reachable
    · exact SimpleGraph.Reachable.refl 1
  · exact Eventually.of_forall fun ω t ↦ hx₀.mixedHKTrajectory (fun s i ↦ hP.2.2.2.1 s ω i) t

end PairInteractionConvergence

end Papers.arxiv_2112_13348
