module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2112_00073.CylinderMonotonicity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.Compact

/-!
# Parameter Continuity of Saddle Manifolds on Finite Cylinders

This module establishes pointwise-in-time continuity with respect to the bifurcation parameter `μ`
of the unstable and stable saddle manifolds `y^-_μ` and `y^+_μ` for finite-cylinder flows from
Section 3.2 of Kiessling, Ling, and Tahvildar-Zadeh (2022), `arXiv:2112.00073`:

* `continuousOn_unstableSaddleOrbit_eval`: continuity of
  `μ ↦ unstableSaddleOrbit V xFlow sMinus μ τ` on `V.I` for every `τ : ℝ`.
* `continuousOn_stableSaddleOrbit_eval`: continuity of
  `μ ↦ stableSaddleOrbit V xFlow sPlus μ τ` on `V.I` for every `τ : ℝ`.

## Main declarations

* `continuousOn_unstableSaddleOrbit_eval`.
* `continuousOn_stableSaddleOrbit_eval`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 3.2:
  parameter continuity used in the proof of Proposition `\label{saddles conn prop}` (Prop. 3.4).
-/

@[expose] public section

open Filter Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

private lemma convex_seq_add_mem {I : Set ℝ} (hI : Convex ℝ I) {μ₀ μ₁ : ℝ}
    (hμ₀ : μ₀ ∈ I) (hμ₁ : μ₁ ∈ I) (n : ℕ) :
    μ₀ + (μ₁ - μ₀) / ((n : ℝ) + 1) ∈ I := by
  have ht0 : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  have ht1 : 0 ≤ 1 - (1 : ℝ) / ((n : ℝ) + 1) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have hmem := hI hμ₀ hμ₁ ht1 ht0 (by ring)
  convert hmem using 1
  simp only [smul_eq_mul]
  ring

private lemma convex_seq_sub_mem {I : Set ℝ} (hI : Convex ℝ I) {μ₀ μ₁ : ℝ}
    (hμ₀ : μ₀ ∈ I) (hμ₁ : μ₁ ∈ I) (n : ℕ) :
    μ₀ - (μ₀ - μ₁) / ((n : ℝ) + 1) ∈ I := by
  convert convex_seq_add_mem hI hμ₀ hμ₁ n using 1
  ring

private lemma unstableSaddleOrbit_tendsto_of_seq_gt {V : CylinderVectorField}
    (hreg : IsCylinderReg V) {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ}
    {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) (hmono : IsMonotoneInParam V)
    {μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ V.I) (hμ₁ : μ₁ ∈ V.I) (hlt : μ₀ < μ₁) :
    ∀ τ : ℝ, Tendsto (fun n : ℕ ↦
      unstableSaddleOrbit V xFlow sMinus (μ₀ + (μ₁ - μ₀) / ((n : ℝ) + 1)) τ) atTop
      (𝓝 (unstableSaddleOrbit V xFlow sMinus μ₀ τ)) := by
  let μSeq : ℕ → ℝ := fun n ↦ μ₀ + (μ₁ - μ₀) / ((n : ℝ) + 1)
  have hμ_mem : ∀ n : ℕ, μSeq n ∈ V.I := fun n ↦ convex_seq_add_mem hreg.I_convex hμ₀ hμ₁ n
  have hμ_anti : Antitone μSeq := fun m n hmn ↦ by dsimp only [μSeq]; gcongr
  have hμ_lim : Tendsto μSeq atTop (𝓝 μ₀) := by
    have h0 : Tendsto (fun n : ℕ ↦ μ₀ + (μ₁ - μ₀) / ((n : ℝ) + 1)) atTop (𝓝 (μ₀ + 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [μSeq] using h0
  have hx_cont : Continuous xFlow :=
    continuous_iff_continuousAt.mpr fun t ↦ (hxFlow.hasDeriv t).continuousAt
  let L : ℝ → ℝ := fun t ↦ ⨆ n : ℕ, unstableSaddleOrbit V xFlow sMinus (μSeq n) t
  have hL_lim : ∀ t : ℝ, Tendsto (fun n ↦ unstableSaddleOrbit V xFlow sMinus (μSeq n) t) atTop
      (𝓝 (L t)) := fun t ↦ by
    refine tendsto_atTop_ciSup ?_ ?_
    · intro m n hmn
      exact antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono t (hμ_mem n) (hμ_mem m)
        (hμ_anti hmn)
    · refine ⟨unstableSaddleOrbit V xFlow sMinus μ₀ t, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hle_n : μ₀ ≤ μSeq n := by
        dsimp [μSeq]; linarith [show 0 < (μ₁ - μ₀) / ((n : ℝ) + 1) by positivity]
      exact antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono t hμ₀ (hμ_mem n) hle_n
  have hL_le : ∀ t : ℝ, L t ≤ unstableSaddleOrbit V xFlow sMinus μ₀ t := fun t ↦ by
    refine ciSup_le fun n ↦ ?_
    have hle_n : μ₀ ≤ μSeq n := by
      dsimp [μSeq]; linarith [show 0 < (μ₁ - μ₀) / ((n : ℝ) + 1) by positivity]
    exact antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono t hμ₀ (hμ_mem n) hle_n
  have hy_bdd : ∀ a b : ℝ, a ≤ b → ∃ B : ℝ, ∀ n : ℕ, ∀ t ∈ Set.Icc a b,
      |unstableSaddleOrbit V xFlow sMinus (μSeq n) t| ≤ B := by
    intro a b _
    have hcont₀ : Continuous (unstableSaddleOrbit V xFlow sMinus μ₀) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ₀ t).continuousAt
    have hcont₁ : Continuous (unstableSaddleOrbit V xFlow sMinus μ₁) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ₁ t).continuousAt
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₀.continuousOn
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₁.continuousOn
    refine ⟨max B₀ B₁, fun n t ht ↦ ?_⟩
    have hμ_ge : μ₀ ≤ μSeq n := by
      dsimp [μSeq]; linarith [show 0 < (μ₁ - μ₀) / ((n : ℝ) + 1) by positivity]
    have hμ_le : μSeq n ≤ μ₁ := by
      dsimp [μSeq]
      have hdiv : (μ₁ - μ₀) / ((n : ℝ) + 1) ≤ μ₁ - μ₀ :=
        div_le_self (sub_nonneg.mpr hlt.le) (by linarith)
      linarith
    have hup := antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono t hμ₀ (hμ_mem n) hμ_ge
    have hlo := antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono t (hμ_mem n) hμ₁ hμ_le
    rw [abs_le]
    have h0 := abs_le.mp (by simpa only [Real.norm_eq_abs] using hB₀ t ht)
    have h1 := abs_le.mp (by simpa only [Real.norm_eq_abs] using hB₁ t ht)
    exact ⟨by linarith [le_max_right B₀ B₁], by linarith [le_max_left B₀ B₁]⟩
  have hL_deriv : ∀ t : ℝ, HasDerivAt L (V.g μ₀ (xFlow t) (L t)) t :=
    orbit_of_tendsto_ode hreg.g_contOn hx_cont hμ_mem hμ₀ hμ_lim
      (fun n t ↦ unstableSaddleOrbit_hasDerivAt hreg hxFlow heq (hμ_mem n) t) hL_lim hy_bdd
  have hL_bot : Tendsto L atBot (𝓝 (sMinus μ₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨hn1, hn2, _⟩ := heq.fund_left μ₀ hμ₀
    set ε₀ : ℝ := min (ε / 2) ((sMinus μ₀ - nMinus μ₀) / 2)
    have hε₀ : 0 < ε₀ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hn2))
    have hmem_bar : sMinus μ₀ - ε₀ ∈ Set.Ioo (nMinus μ₀) (sMinus μ₀) :=
      ⟨by linarith [min_le_right (ε / 2) ((sMinus μ₀ - nMinus μ₀) / 2)], by linarith⟩
    have hg_pos : 0 < V.g μ₀ V.xMinus (sMinus μ₀ - ε₀) :=
      g_xMinus_pos_between hreg heq hμ₀ hmem_bar
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hreg.g_contOn
      (μ₀, V.xMinus, sMinus μ₀ - ε₀) ⟨hμ₀, mem_univ _⟩
      (V.g μ₀ V.xMinus (sMinus μ₀ - ε₀) / 2) (half_pos hg_pos)
    have hs_cont := (continuousOn_sMinus hreg heq) μ₀ hμ₀
    obtain ⟨δs, hδs, hs_near⟩ := Metric.tendsto_nhdsWithin_nhds.mp hs_cont (ε₀ / 2) (half_pos hε₀)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hμ_lim.eventually (Metric.ball_mem_nhds μ₀ hδ))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hμ_lim.eventually (Metric.ball_mem_nhds μ₀ hδs))
    set N : ℕ := max N₁ N₂
    have hμN_dist : dist (μSeq N) μ₀ < δ := hN₁ N (le_max_left _ _)
    have hsN_near : dist (sMinus (μSeq N)) (sMinus μ₀) < ε₀ / 2 :=
      hs_near (hμ_mem N) (hN₂ N (le_max_right _ _))
    have hsN_gt : sMinus μ₀ - ε₀ < sMinus (μSeq N) := by
      rw [Real.dist_eq, abs_lt] at hsN_near; linarith
    obtain ⟨T₁, hT₁⟩ := eventually_atBot.mp
      (hxFlow.tendsto_bot.eventually (Metric.ball_mem_nhds V.xMinus hδ))
    obtain ⟨T₂, hT₂⟩ := eventually_atBot.mp
      ((unstableSaddleOrbit_tendsto hreg hxFlow heq hμ₀).eventually
        (Metric.ball_mem_nhds (sMinus μ₀) (half_pos hε)))
    refine eventually_atBot.mpr ⟨min T₁ T₂, fun t ht ↦ ?_⟩
    have htT₁ : t ≤ T₁ := ht.trans (min_le_left _ _)
    have htT₂ : t ≤ T₂ := ht.trans (min_le_right _ _)
    have h_ub : L t < sMinus μ₀ + ε / 2 := by
      have h0 := hT₂ t htT₂
      rw [Real.dist_eq, abs_lt] at h0
      linarith [hL_le t]
    have h_lb : sMinus μ₀ - ε₀ < L t := by
      have hyN_bot := unstableSaddleOrbit_tendsto hreg hxFlow heq (hμ_mem N)
      obtain ⟨T₃, hT₃⟩ := eventually_atBot.mp (hyN_bot.eventually (Ioi_mem_nhds hsN_gt))
      set a : ℝ := min t T₃
      have hyN_d := unstableSaddleOrbit_hasDerivAt hreg hxFlow heq (hμ_mem N)
      have hyN_cont : Continuous (unstableSaddleOrbit V xFlow sMinus (μSeq N)) :=
        continuous_iff_continuousAt.mpr fun s ↦ (hyN_d s).continuousAt
      have hbar := barrier_lt_const_of_pos (min_le_left t T₃) hyN_cont.continuousOn
        (fun s _ ↦ hyN_d s) (fun s hs heq_s ↦ ?_) (hT₃ a (min_le_right t T₃))
      · have hle_sup : unstableSaddleOrbit V xFlow sMinus (μSeq N) t ≤ L t :=
          le_ciSup (⟨unstableSaddleOrbit V xFlow sMinus μ₀ t, by
            rintro _ ⟨m, rfl⟩
            exact antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono t hμ₀ (hμ_mem m)
              (by dsimp [μSeq]; linarith [show 0 < (μ₁ - μ₀) / ((m : ℝ) + 1) by positivity])⟩) N
        exact hbar.trans_le hle_sup
      · rw [heq_s]
        have hsT₁ : s ≤ T₁ := hs.2.trans htT₁
        have hdist_p : dist (μSeq N, xFlow s, sMinus μ₀ - ε₀) (μ₀, V.xMinus, sMinus μ₀ - ε₀) <
            δ := by
          simp only [Prod.dist_eq, dist_self]
          exact max_lt hμN_dist (max_lt (hT₁ s hsT₁) hδ)
        have hlt_ball := hball (μSeq N, xFlow s, sMinus μ₀ - ε₀) ⟨hμ_mem N, mem_univ _⟩ hdist_p
        rw [Real.dist_eq, abs_lt] at hlt_ball
        linarith
    rw [Real.dist_eq, abs_lt]
    have hε₀_le : ε₀ ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have huniq := isUniqueUnstableSaddle_of_hasCylinderEquilibria hreg hxFlow heq hμ₀ 0 L hL_deriv
    (by simpa using hL_bot)
  intro τ
  simpa [μSeq, huniq τ] using hL_lim τ

private lemma unstableSaddleOrbit_tendsto_of_seq_lt {V : CylinderVectorField}
    (hreg : IsCylinderReg V) {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ}
    {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) (hmono : IsMonotoneInParam V)
    {μ₁ μ₀ : ℝ} (hμ₁ : μ₁ ∈ V.I) (hμ₀ : μ₀ ∈ V.I) (hlt : μ₁ < μ₀) :
    ∀ τ : ℝ, Tendsto (fun n : ℕ ↦
      unstableSaddleOrbit V xFlow sMinus (μ₀ - (μ₀ - μ₁) / ((n : ℝ) + 1)) τ) atTop
      (𝓝 (unstableSaddleOrbit V xFlow sMinus μ₀ τ)) := by
  let νSeq : ℕ → ℝ := fun n ↦ μ₀ - (μ₀ - μ₁) / ((n : ℝ) + 1)
  have hμ_mem : ∀ n : ℕ, νSeq n ∈ V.I := fun n ↦ convex_seq_sub_mem hreg.I_convex hμ₀ hμ₁ n
  have hμ_mono : Monotone νSeq := fun m n hmn ↦ by
    dsimp only [νSeq]
    have hle_div : (μ₀ - μ₁) / ((n : ℝ) + 1) ≤ (μ₀ - μ₁) / ((m : ℝ) + 1) := by gcongr
    linarith
  have hμ_lim : Tendsto νSeq atTop (𝓝 μ₀) := by
    have h0 : Tendsto (fun n : ℕ ↦ μ₀ - (μ₀ - μ₁) / ((n : ℝ) + 1)) atTop (𝓝 (μ₀ - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [νSeq] using h0
  have hx_cont : Continuous xFlow :=
    continuous_iff_continuousAt.mpr fun t ↦ (hxFlow.hasDeriv t).continuousAt
  let L : ℝ → ℝ := fun t ↦ ⨅ n : ℕ, unstableSaddleOrbit V xFlow sMinus (νSeq n) t
  have hL_lim : ∀ t : ℝ, Tendsto (fun n ↦ unstableSaddleOrbit V xFlow sMinus (νSeq n) t) atTop
      (𝓝 (L t)) := fun t ↦ by
    refine tendsto_atTop_ciInf ?_ ?_
    · intro m n hmn
      exact antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono t (hμ_mem m) (hμ_mem n)
        (hμ_mono hmn)
    · refine ⟨unstableSaddleOrbit V xFlow sMinus μ₀ t, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hle_n : νSeq n ≤ μ₀ := by
        dsimp [νSeq]; linarith [show 0 < (μ₀ - μ₁) / ((n : ℝ) + 1) by positivity]
      exact antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono t (hμ_mem n) hμ₀ hle_n
  have hL_ge : ∀ t : ℝ, unstableSaddleOrbit V xFlow sMinus μ₀ t ≤ L t := fun t ↦ by
    refine le_ciInf fun n ↦ ?_
    have hle_n : νSeq n ≤ μ₀ := by
      dsimp [νSeq]; linarith [show 0 < (μ₀ - μ₁) / ((n : ℝ) + 1) by positivity]
    exact antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono t (hμ_mem n) hμ₀ hle_n
  have hy_bdd : ∀ a b : ℝ, a ≤ b → ∃ B : ℝ, ∀ n : ℕ, ∀ t ∈ Set.Icc a b,
      |unstableSaddleOrbit V xFlow sMinus (νSeq n) t| ≤ B := by
    intro a b _
    have hcont₀ : Continuous (unstableSaddleOrbit V xFlow sMinus μ₀) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ₀ t).continuousAt
    have hcont₁ : Continuous (unstableSaddleOrbit V xFlow sMinus μ₁) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ₁ t).continuousAt
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₀.continuousOn
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₁.continuousOn
    refine ⟨max B₀ B₁, fun n t ht ↦ ?_⟩
    have hμ_ge : μ₁ ≤ νSeq n := by
      dsimp [νSeq]
      have hdiv : (μ₀ - μ₁) / ((n : ℝ) + 1) ≤ μ₀ - μ₁ :=
        div_le_self (sub_nonneg.mpr hlt.le) (by linarith)
      linarith
    have hμ_le : νSeq n ≤ μ₀ := by
      dsimp [νSeq]; linarith [show 0 < (μ₀ - μ₁) / ((n : ℝ) + 1) by positivity]
    have hup := antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono t hμ₁ (hμ_mem n) hμ_ge
    have hlo := antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono t (hμ_mem n) hμ₀ hμ_le
    rw [abs_le]
    have h0 := abs_le.mp (by simpa only [Real.norm_eq_abs] using hB₀ t ht)
    have h1 := abs_le.mp (by simpa only [Real.norm_eq_abs] using hB₁ t ht)
    exact ⟨by linarith [le_max_left B₀ B₁], by linarith [le_max_right B₀ B₁]⟩
  have hL_deriv : ∀ t : ℝ, HasDerivAt L (V.g μ₀ (xFlow t) (L t)) t :=
    orbit_of_tendsto_ode hreg.g_contOn hx_cont hμ_mem hμ₀ hμ_lim
      (fun n t ↦ unstableSaddleOrbit_hasDerivAt hreg hxFlow heq (hμ_mem n) t) hL_lim hy_bdd
  have hL_bot : Tendsto L atBot (𝓝 (sMinus μ₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨hn1, hn2, hn3⟩ := heq.fund_left μ₀ hμ₀
    set ε₀ : ℝ := min (ε / 2) ((nMinus μ₀ + 2 * Real.pi - sMinus μ₀) / 2)
    have hgap : 0 < nMinus μ₀ + 2 * Real.pi - sMinus μ₀ := by linarith
    have hε₀ : 0 < ε₀ := lt_min (half_pos hε) (half_pos hgap)
    have hmem_bar : sMinus μ₀ + ε₀ ∈ Set.Ioo (sMinus μ₀) (nMinus μ₀ + 2 * Real.pi) :=
      ⟨by linarith, by linarith [min_le_right (ε / 2) ((nMinus μ₀ + 2 * Real.pi - sMinus μ₀) / 2)]⟩
    have hg_neg : V.g μ₀ V.xMinus (sMinus μ₀ + ε₀) < 0 :=
      g_xMinus_neg_above hreg heq hμ₀ hmem_bar
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hreg.g_contOn
      (μ₀, V.xMinus, sMinus μ₀ + ε₀) ⟨hμ₀, mem_univ _⟩
      (-V.g μ₀ V.xMinus (sMinus μ₀ + ε₀) / 2) (by linarith)
    have hs_cont := (continuousOn_sMinus hreg heq) μ₀ hμ₀
    obtain ⟨δs, hδs, hs_near⟩ := Metric.tendsto_nhdsWithin_nhds.mp hs_cont (ε₀ / 2) (half_pos hε₀)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hμ_lim.eventually (Metric.ball_mem_nhds μ₀ hδ))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hμ_lim.eventually (Metric.ball_mem_nhds μ₀ hδs))
    set N : ℕ := max N₁ N₂
    have hμN_dist : dist (νSeq N) μ₀ < δ := hN₁ N (le_max_left _ _)
    have hsN_near : dist (sMinus (νSeq N)) (sMinus μ₀) < ε₀ / 2 :=
      hs_near (hμ_mem N) (hN₂ N (le_max_right _ _))
    have hsN_lt : sMinus (νSeq N) < sMinus μ₀ + ε₀ := by
      rw [Real.dist_eq, abs_lt] at hsN_near; linarith
    obtain ⟨T₁, hT₁⟩ := eventually_atBot.mp
      (hxFlow.tendsto_bot.eventually (Metric.ball_mem_nhds V.xMinus hδ))
    obtain ⟨T₂, hT₂⟩ := eventually_atBot.mp
      ((unstableSaddleOrbit_tendsto hreg hxFlow heq hμ₀).eventually
        (Metric.ball_mem_nhds (sMinus μ₀) (half_pos hε)))
    refine eventually_atBot.mpr ⟨min T₁ T₂, fun t ht ↦ ?_⟩
    have htT₁ : t ≤ T₁ := ht.trans (min_le_left _ _)
    have htT₂ : t ≤ T₂ := ht.trans (min_le_right _ _)
    have h_lb : sMinus μ₀ - ε / 2 < L t := by
      have h0 := hT₂ t htT₂
      rw [Real.dist_eq, abs_lt] at h0
      linarith [hL_ge t]
    have h_ub : L t < sMinus μ₀ + ε₀ := by
      have hyN_bot := unstableSaddleOrbit_tendsto hreg hxFlow heq (hμ_mem N)
      obtain ⟨T₃, hT₃⟩ := eventually_atBot.mp (hyN_bot.eventually (Iio_mem_nhds hsN_lt))
      set a : ℝ := min t T₃
      have hyN_d := unstableSaddleOrbit_hasDerivAt hreg hxFlow heq (hμ_mem N)
      have hyN_cont : Continuous (unstableSaddleOrbit V xFlow sMinus (νSeq N)) :=
        continuous_iff_continuousAt.mpr fun s ↦ (hyN_d s).continuousAt
      have hbar := barrier_gt_const_of_neg (min_le_left t T₃) hyN_cont.continuousOn
        (fun s _ ↦ hyN_d s) (fun s hs heq_s ↦ ?_) (hT₃ a (min_le_right t T₃))
      · have hge_inf : L t ≤ unstableSaddleOrbit V xFlow sMinus (νSeq N) t :=
          ciInf_le (⟨unstableSaddleOrbit V xFlow sMinus μ₀ t, by
            rintro _ ⟨m, rfl⟩
            exact antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono t (hμ_mem m) hμ₀
              (by dsimp [νSeq]; linarith [show 0 < (μ₀ - μ₁) / ((m : ℝ) + 1) by positivity])⟩) N
        exact hge_inf.trans_lt hbar
      · rw [heq_s]
        have hsT₁ : s ≤ T₁ := hs.2.trans htT₁
        have hdist_p : dist (νSeq N, xFlow s, sMinus μ₀ + ε₀) (μ₀, V.xMinus, sMinus μ₀ + ε₀) <
            δ := by
          simp only [Prod.dist_eq, dist_self]
          exact max_lt hμN_dist (max_lt (hT₁ s hsT₁) hδ)
        have hlt_ball := hball (νSeq N, xFlow s, sMinus μ₀ + ε₀) ⟨hμ_mem N, mem_univ _⟩ hdist_p
        rw [Real.dist_eq, abs_lt] at hlt_ball
        linarith
    rw [Real.dist_eq, abs_lt]
    have hε₀_le : ε₀ ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have huniq := isUniqueUnstableSaddle_of_hasCylinderEquilibria hreg hxFlow heq hμ₀ 0 L hL_deriv
    (by simpa using hL_bot)
  intro τ
  simpa [νSeq, huniq τ] using hL_lim τ

/-- Continuity of `μ ↦ y^-_μ(τ)` on `V.I` for every `τ : ℝ`. -/
theorem continuousOn_unstableSaddleOrbit_eval {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hmono : IsMonotoneInParam V) (τ : ℝ) :
    ContinuousOn (fun μ ↦ unstableSaddleOrbit V xFlow sMinus μ τ) V.I := by
  rw [Metric.continuousOn_iff]
  intro μ₀ hμ₀ ε hε
  have hright : ∃ δ₁ > 0, ∀ μ ∈ V.I, μ₀ ≤ μ → μ - μ₀ < δ₁ →
      unstableSaddleOrbit V xFlow sMinus μ₀ τ - ε <
        unstableSaddleOrbit V xFlow sMinus μ τ := by
    by_cases hex : ∃ μ₁ ∈ V.I, μ₀ < μ₁
    · obtain ⟨μ₁, hμ₁, hlt⟩ := hex
      have hseq := unstableSaddleOrbit_tendsto_of_seq_gt hreg hxFlow heq hmono hμ₀ hμ₁ hlt τ
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hseq.eventually (Ioi_mem_nhds (by linarith :
          unstableSaddleOrbit V xFlow sMinus μ₀ τ - ε <
            unstableSaddleOrbit V xFlow sMinus μ₀ τ)))
      set μN := μ₀ + (μ₁ - μ₀) / ((N : ℝ) + 1)
      have hμN_mem : μN ∈ V.I := convex_seq_add_mem hreg.I_convex hμ₀ hμ₁ N
      have hμN_pos : 0 < μN - μ₀ := by
        dsimp [μN]
        rw [add_sub_cancel_left]
        exact div_pos (sub_pos.mpr hlt) (by positivity)
      refine ⟨μN - μ₀, hμN_pos, fun μ hμ hle hdist ↦ ?_⟩
      have hleN : μ ≤ μN := by linarith
      have hmono_le := antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono τ hμ hμN_mem hleN
      exact (hN N le_rfl).trans_le hmono_le
    · refine ⟨1, one_pos, fun μ hμ hle _ ↦ ?_⟩
      have hEq : μ = μ₀ := le_antisymm (not_lt.mp fun hgt ↦ hex ⟨μ, hμ, hgt⟩) hle
      rw [hEq]; linarith
  have hleft : ∃ δ₂ > 0, ∀ μ ∈ V.I, μ ≤ μ₀ → μ₀ - μ < δ₂ →
      unstableSaddleOrbit V xFlow sMinus μ τ <
        unstableSaddleOrbit V xFlow sMinus μ₀ τ + ε := by
    by_cases hex : ∃ μ₁ ∈ V.I, μ₁ < μ₀
    · obtain ⟨μ₁, hμ₁, hlt⟩ := hex
      have hseq := unstableSaddleOrbit_tendsto_of_seq_lt hreg hxFlow heq hmono hμ₁ hμ₀ hlt τ
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hseq.eventually (Iio_mem_nhds (by linarith :
          unstableSaddleOrbit V xFlow sMinus μ₀ τ <
            unstableSaddleOrbit V xFlow sMinus μ₀ τ + ε)))
      set νN := μ₀ - (μ₀ - μ₁) / ((N : ℝ) + 1)
      have hνN_mem : νN ∈ V.I := convex_seq_sub_mem hreg.I_convex hμ₀ hμ₁ N
      have hνN_pos : 0 < μ₀ - νN := by
        dsimp [νN]
        rw [sub_sub_cancel]
        exact div_pos (sub_pos.mpr hlt) (by positivity)
      refine ⟨μ₀ - νN, hνN_pos, fun μ hμ hle hdist ↦ ?_⟩
      have hleN : νN ≤ μ := by linarith
      have hmono_le := antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono τ hνN_mem hμ hleN
      exact hmono_le.trans_lt (hN N le_rfl)
    · refine ⟨1, one_pos, fun μ hμ hle _ ↦ ?_⟩
      have hEq : μ = μ₀ := le_antisymm hle (not_lt.mp fun hlt ↦ hex ⟨μ, hμ, hlt⟩)
      rw [hEq]; linarith
  obtain ⟨δ₁, hδ₁, hr⟩ := hright
  obtain ⟨δ₂, hδ₂, hl⟩ := hleft
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hμ hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  rcases le_total μ₀ μ with hle | hle
  · have hup : unstableSaddleOrbit V xFlow sMinus μ τ ≤
        unstableSaddleOrbit V xFlow sMinus μ₀ τ :=
      antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono τ hμ₀ hμ hle
    have hlo := hr μ hμ hle (by linarith [min_le_left δ₁ δ₂])
    exact ⟨by linarith, by linarith⟩
  · have hlo : unstableSaddleOrbit V xFlow sMinus μ₀ τ ≤
        unstableSaddleOrbit V xFlow sMinus μ τ :=
      antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono τ hμ hμ₀ hle
    have hup := hl μ hμ hle (by linarith [min_le_right δ₁ δ₂])
    exact ⟨by linarith, by linarith⟩

private lemma stableSaddleOrbit_tendsto_of_seq_gt {V : CylinderVectorField}
    (hreg : IsCylinderReg V) {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ}
    {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) (hmono : IsMonotoneInParam V)
    {μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ V.I) (hμ₁ : μ₁ ∈ V.I) (hlt : μ₀ < μ₁) :
    ∀ τ : ℝ, Tendsto (fun n : ℕ ↦
      stableSaddleOrbit V xFlow sPlus (μ₀ + (μ₁ - μ₀) / ((n : ℝ) + 1)) τ) atTop
      (𝓝 (stableSaddleOrbit V xFlow sPlus μ₀ τ)) := by
  let μSeq : ℕ → ℝ := fun n ↦ μ₀ + (μ₁ - μ₀) / ((n : ℝ) + 1)
  have hμ_mem : ∀ n : ℕ, μSeq n ∈ V.I := fun n ↦ convex_seq_add_mem hreg.I_convex hμ₀ hμ₁ n
  have hμ_anti : Antitone μSeq := fun m n hmn ↦ by dsimp only [μSeq]; gcongr
  have hμ_lim : Tendsto μSeq atTop (𝓝 μ₀) := by
    have h0 : Tendsto (fun n : ℕ ↦ μ₀ + (μ₁ - μ₀) / ((n : ℝ) + 1)) atTop (𝓝 (μ₀ + 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [μSeq] using h0
  have hx_cont : Continuous xFlow :=
    continuous_iff_continuousAt.mpr fun t ↦ (hxFlow.hasDeriv t).continuousAt
  let L : ℝ → ℝ := fun t ↦ ⨅ n : ℕ, stableSaddleOrbit V xFlow sPlus (μSeq n) t
  have hL_lim : ∀ t : ℝ, Tendsto (fun n ↦ stableSaddleOrbit V xFlow sPlus (μSeq n) t) atTop
      (𝓝 (L t)) := fun t ↦ by
    refine tendsto_atTop_ciInf ?_ ?_
    · intro m n hmn
      exact monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono t (hμ_mem n) (hμ_mem m)
        (hμ_anti hmn)
    · refine ⟨stableSaddleOrbit V xFlow sPlus μ₀ t, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hle_n : μ₀ ≤ μSeq n := by
        dsimp [μSeq]; linarith [show 0 < (μ₁ - μ₀) / ((n : ℝ) + 1) by positivity]
      exact monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono t hμ₀ (hμ_mem n) hle_n
  have hL_ge : ∀ t : ℝ, stableSaddleOrbit V xFlow sPlus μ₀ t ≤ L t := fun t ↦ by
    refine le_ciInf fun n ↦ ?_
    have hle_n : μ₀ ≤ μSeq n := by
      dsimp [μSeq]; linarith [show 0 < (μ₁ - μ₀) / ((n : ℝ) + 1) by positivity]
    exact monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono t hμ₀ (hμ_mem n) hle_n
  have hy_bdd : ∀ a b : ℝ, a ≤ b → ∃ B : ℝ, ∀ n : ℕ, ∀ t ∈ Set.Icc a b,
      |stableSaddleOrbit V xFlow sPlus (μSeq n) t| ≤ B := by
    intro a b _
    have hcont₀ : Continuous (stableSaddleOrbit V xFlow sPlus μ₀) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ₀ t).continuousAt
    have hcont₁ : Continuous (stableSaddleOrbit V xFlow sPlus μ₁) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ₁ t).continuousAt
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₀.continuousOn
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₁.continuousOn
    refine ⟨max B₀ B₁, fun n t ht ↦ ?_⟩
    have hμ_ge : μ₀ ≤ μSeq n := by
      dsimp [μSeq]; linarith [show 0 < (μ₁ - μ₀) / ((n : ℝ) + 1) by positivity]
    have hμ_le : μSeq n ≤ μ₁ := by
      dsimp [μSeq]
      have hdiv : (μ₁ - μ₀) / ((n : ℝ) + 1) ≤ μ₁ - μ₀ :=
        div_le_self (sub_nonneg.mpr hlt.le) (by linarith)
      linarith
    have hlo := monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono t hμ₀ (hμ_mem n) hμ_ge
    have hup := monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono t (hμ_mem n) hμ₁ hμ_le
    rw [abs_le]
    have h0 := abs_le.mp (by simpa only [Real.norm_eq_abs] using hB₀ t ht)
    have h1 := abs_le.mp (by simpa only [Real.norm_eq_abs] using hB₁ t ht)
    exact ⟨by linarith [le_max_left B₀ B₁], by linarith [le_max_right B₀ B₁]⟩
  have hL_deriv : ∀ t : ℝ, HasDerivAt L (V.g μ₀ (xFlow t) (L t)) t :=
    orbit_of_tendsto_ode hreg.g_contOn hx_cont hμ_mem hμ₀ hμ_lim
      (fun n t ↦ stableSaddleOrbit_hasDerivAt hreg hxFlow heq (hμ_mem n) t) hL_lim hy_bdd
  have hL_top : Tendsto L atTop (𝓝 (sPlus μ₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨hn1, hn2, _⟩ := heq.fund_right μ₀ hμ₀
    set ε₀ : ℝ := min (ε / 2) ((nPlus μ₀ - sPlus μ₀) / 2)
    have hε₀ : 0 < ε₀ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hn2))
    have hmem_bar : sPlus μ₀ + ε₀ ∈ Set.Ioo (sPlus μ₀) (nPlus μ₀) :=
      ⟨by linarith, by linarith [min_le_right (ε / 2) ((nPlus μ₀ - sPlus μ₀) / 2)]⟩
    have hg_pos : 0 < V.g μ₀ V.xPlus (sPlus μ₀ + ε₀) :=
      g_xPlus_pos_between hreg heq hμ₀ hmem_bar
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hreg.g_contOn
      (μ₀, V.xPlus, sPlus μ₀ + ε₀) ⟨hμ₀, mem_univ _⟩
      (V.g μ₀ V.xPlus (sPlus μ₀ + ε₀) / 2) (half_pos hg_pos)
    have hs_cont := (continuousOn_sPlus hreg heq) μ₀ hμ₀
    obtain ⟨δs, hδs, hs_near⟩ := Metric.tendsto_nhdsWithin_nhds.mp hs_cont (ε₀ / 2) (half_pos hε₀)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hμ_lim.eventually (Metric.ball_mem_nhds μ₀ hδ))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hμ_lim.eventually (Metric.ball_mem_nhds μ₀ hδs))
    set N : ℕ := max N₁ N₂
    have hμN_dist : dist (μSeq N) μ₀ < δ := hN₁ N (le_max_left _ _)
    have hsN_near : dist (sPlus (μSeq N)) (sPlus μ₀) < ε₀ / 2 :=
      hs_near (hμ_mem N) (hN₂ N (le_max_right _ _))
    have hsN_lt : sPlus (μSeq N) < sPlus μ₀ + ε₀ := by
      rw [Real.dist_eq, abs_lt] at hsN_near; linarith
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      (hxFlow.tendsto_top.eventually (Metric.ball_mem_nhds V.xPlus hδ))
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
      ((stableSaddleOrbit_tendsto hreg hxFlow heq hμ₀).eventually
        (Metric.ball_mem_nhds (sPlus μ₀) (half_pos hε)))
    refine eventually_atTop.mpr ⟨max T₁ T₂, fun t ht ↦ ?_⟩
    have htT₁ : T₁ ≤ t := (le_max_left _ _).trans ht
    have htT₂ : T₂ ≤ t := (le_max_right _ _).trans ht
    have h_lb : sPlus μ₀ - ε / 2 < L t := by
      have h0 := hT₂ t htT₂
      rw [Real.dist_eq, abs_lt] at h0
      linarith [hL_ge t]
    have h_ub : L t < sPlus μ₀ + ε₀ := by
      let zN : ℝ → ℝ := fun s ↦ stableSaddleOrbit V xFlow sPlus (μSeq N) (-s)
      have hzN_d : ∀ s : ℝ, HasDerivAt zN (-V.g (μSeq N) (xFlow (-s)) (zN s)) s := fun s ↦
        ((stableSaddleOrbit_hasDerivAt hreg hxFlow heq (hμ_mem N) (-s)).comp s
          (hasDerivAt_neg s)).congr_deriv (by ring)
      have hzN_cont : Continuous zN :=
        continuous_iff_continuousAt.mpr fun s ↦ (hzN_d s).continuousAt
      have hzN_bot : Tendsto zN atBot (𝓝 (sPlus (μSeq N))) :=
        (stableSaddleOrbit_tendsto hreg hxFlow heq (hμ_mem N)).comp tendsto_neg_atBot_atTop
      obtain ⟨T₃, hT₃⟩ := eventually_atBot.mp (hzN_bot.eventually (Iio_mem_nhds hsN_lt))
      set a : ℝ := min (-t) T₃
      have hbar := barrier_gt_const_of_neg (min_le_left (-t) T₃) hzN_cont.continuousOn
        (fun s _ ↦ hzN_d s) (fun s hs heq_s ↦ ?_) (hT₃ a (min_le_right (-t) T₃))
      · have hbar' : stableSaddleOrbit V xFlow sPlus (μSeq N) t < sPlus μ₀ + ε₀ := by
          simpa [zN] using hbar
        have hge_inf : L t ≤ stableSaddleOrbit V xFlow sPlus (μSeq N) t :=
          ciInf_le (⟨stableSaddleOrbit V xFlow sPlus μ₀ t, by
            rintro _ ⟨m, rfl⟩
            exact monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono t hμ₀ (hμ_mem m)
              (by dsimp [μSeq]; linarith [show 0 < (μ₁ - μ₀) / ((m : ℝ) + 1) by positivity])⟩) N
        exact hge_inf.trans_lt hbar'
      · rw [heq_s]
        have hsT₁ : T₁ ≤ -s := by linarith [hs.2]
        have hdist_p : dist (μSeq N, xFlow (-s), sPlus μ₀ + ε₀) (μ₀, V.xPlus, sPlus μ₀ + ε₀) <
            δ := by
          simp only [Prod.dist_eq, dist_self]
          exact max_lt hμN_dist (max_lt (hT₁ (-s) hsT₁) hδ)
        have hlt_ball := hball (μSeq N, xFlow (-s), sPlus μ₀ + ε₀) ⟨hμ_mem N, mem_univ _⟩ hdist_p
        rw [Real.dist_eq, abs_lt] at hlt_ball
        linarith
    rw [Real.dist_eq, abs_lt]
    have hε₀_le : ε₀ ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have huniq := isUniqueStableSaddle_of_hasCylinderEquilibria hreg hxFlow heq hμ₀ 0 L hL_deriv
    (by simpa using hL_top)
  intro τ
  simpa [μSeq, huniq τ] using hL_lim τ

private lemma stableSaddleOrbit_tendsto_of_seq_lt {V : CylinderVectorField}
    (hreg : IsCylinderReg V) {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ}
    {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus) (hmono : IsMonotoneInParam V)
    {μ₁ μ₀ : ℝ} (hμ₁ : μ₁ ∈ V.I) (hμ₀ : μ₀ ∈ V.I) (hlt : μ₁ < μ₀) :
    ∀ τ : ℝ, Tendsto (fun n : ℕ ↦
      stableSaddleOrbit V xFlow sPlus (μ₀ - (μ₀ - μ₁) / ((n : ℝ) + 1)) τ) atTop
      (𝓝 (stableSaddleOrbit V xFlow sPlus μ₀ τ)) := by
  let νSeq : ℕ → ℝ := fun n ↦ μ₀ - (μ₀ - μ₁) / ((n : ℝ) + 1)
  have hμ_mem : ∀ n : ℕ, νSeq n ∈ V.I := fun n ↦ convex_seq_sub_mem hreg.I_convex hμ₀ hμ₁ n
  have hμ_mono : Monotone νSeq := fun m n hmn ↦ by
    dsimp only [νSeq]
    have hle_div : (μ₀ - μ₁) / ((n : ℝ) + 1) ≤ (μ₀ - μ₁) / ((m : ℝ) + 1) := by gcongr
    linarith
  have hμ_lim : Tendsto νSeq atTop (𝓝 μ₀) := by
    have h0 : Tendsto (fun n : ℕ ↦ μ₀ - (μ₀ - μ₁) / ((n : ℝ) + 1)) atTop (𝓝 (μ₀ - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [νSeq] using h0
  have hx_cont : Continuous xFlow :=
    continuous_iff_continuousAt.mpr fun t ↦ (hxFlow.hasDeriv t).continuousAt
  let L : ℝ → ℝ := fun t ↦ ⨆ n : ℕ, stableSaddleOrbit V xFlow sPlus (νSeq n) t
  have hL_lim : ∀ t : ℝ, Tendsto (fun n ↦ stableSaddleOrbit V xFlow sPlus (νSeq n) t) atTop
      (𝓝 (L t)) := fun t ↦ by
    refine tendsto_atTop_ciSup ?_ ?_
    · intro m n hmn
      exact monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono t (hμ_mem m) (hμ_mem n)
        (hμ_mono hmn)
    · refine ⟨stableSaddleOrbit V xFlow sPlus μ₀ t, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hle_n : νSeq n ≤ μ₀ := by
        dsimp [νSeq]; linarith [show 0 < (μ₀ - μ₁) / ((n : ℝ) + 1) by positivity]
      exact monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono t (hμ_mem n) hμ₀ hle_n
  have hL_le : ∀ t : ℝ, L t ≤ stableSaddleOrbit V xFlow sPlus μ₀ t := fun t ↦ by
    refine ciSup_le fun n ↦ ?_
    have hle_n : νSeq n ≤ μ₀ := by
      dsimp [νSeq]; linarith [show 0 < (μ₀ - μ₁) / ((n : ℝ) + 1) by positivity]
    exact monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono t (hμ_mem n) hμ₀ hle_n
  have hy_bdd : ∀ a b : ℝ, a ≤ b → ∃ B : ℝ, ∀ n : ℕ, ∀ t ∈ Set.Icc a b,
      |stableSaddleOrbit V xFlow sPlus (νSeq n) t| ≤ B := by
    intro a b _
    have hcont₀ : Continuous (stableSaddleOrbit V xFlow sPlus μ₀) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ₀ t).continuousAt
    have hcont₁ : Continuous (stableSaddleOrbit V xFlow sPlus μ₁) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ₁ t).continuousAt
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₀.continuousOn
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₁.continuousOn
    refine ⟨max B₀ B₁, fun n t ht ↦ ?_⟩
    have hμ_ge : μ₁ ≤ νSeq n := by
      dsimp [νSeq]
      have hdiv : (μ₀ - μ₁) / ((n : ℝ) + 1) ≤ μ₀ - μ₁ :=
        div_le_self (sub_nonneg.mpr hlt.le) (by linarith)
      linarith
    have hμ_le : νSeq n ≤ μ₀ := by
      dsimp [νSeq]; linarith [show 0 < (μ₀ - μ₁) / ((n : ℝ) + 1) by positivity]
    have hlo := monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono t hμ₁ (hμ_mem n) hμ_ge
    have hup := monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono t (hμ_mem n) hμ₀ hμ_le
    rw [abs_le]
    have h0 := abs_le.mp (by simpa only [Real.norm_eq_abs] using hB₀ t ht)
    have h1 := abs_le.mp (by simpa only [Real.norm_eq_abs] using hB₁ t ht)
    exact ⟨by linarith [le_max_right B₀ B₁], by linarith [le_max_left B₀ B₁]⟩
  have hL_deriv : ∀ t : ℝ, HasDerivAt L (V.g μ₀ (xFlow t) (L t)) t :=
    orbit_of_tendsto_ode hreg.g_contOn hx_cont hμ_mem hμ₀ hμ_lim
      (fun n t ↦ stableSaddleOrbit_hasDerivAt hreg hxFlow heq (hμ_mem n) t) hL_lim hy_bdd
  have hL_top : Tendsto L atTop (𝓝 (sPlus μ₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨hn1, hn2, hn3⟩ := heq.fund_right μ₀ hμ₀
    set ε₀ : ℝ := min (ε / 2) ((sPlus μ₀ - (nPlus μ₀ - 2 * Real.pi)) / 2)
    have hgap : 0 < sPlus μ₀ - (nPlus μ₀ - 2 * Real.pi) := by linarith
    have hε₀ : 0 < ε₀ := lt_min (half_pos hε) (half_pos hgap)
    have hmem_bar : sPlus μ₀ - ε₀ ∈ Set.Ioo (nPlus μ₀ - 2 * Real.pi) (sPlus μ₀) :=
      ⟨by linarith [min_le_right (ε / 2) ((sPlus μ₀ - (nPlus μ₀ - 2 * Real.pi)) / 2)],
        by linarith⟩
    have hg_neg : V.g μ₀ V.xPlus (sPlus μ₀ - ε₀) < 0 :=
      g_xPlus_neg_below hreg heq hμ₀ hmem_bar
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hreg.g_contOn
      (μ₀, V.xPlus, sPlus μ₀ - ε₀) ⟨hμ₀, mem_univ _⟩
      (-V.g μ₀ V.xPlus (sPlus μ₀ - ε₀) / 2) (by linarith)
    have hs_cont := (continuousOn_sPlus hreg heq) μ₀ hμ₀
    obtain ⟨δs, hδs, hs_near⟩ := Metric.tendsto_nhdsWithin_nhds.mp hs_cont (ε₀ / 2) (half_pos hε₀)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hμ_lim.eventually (Metric.ball_mem_nhds μ₀ hδ))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hμ_lim.eventually (Metric.ball_mem_nhds μ₀ hδs))
    set N : ℕ := max N₁ N₂
    have hμN_dist : dist (νSeq N) μ₀ < δ := hN₁ N (le_max_left _ _)
    have hsN_near : dist (sPlus (νSeq N)) (sPlus μ₀) < ε₀ / 2 :=
      hs_near (hμ_mem N) (hN₂ N (le_max_right _ _))
    have hsN_gt : sPlus μ₀ - ε₀ < sPlus (νSeq N) := by
      rw [Real.dist_eq, abs_lt] at hsN_near; linarith
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      (hxFlow.tendsto_top.eventually (Metric.ball_mem_nhds V.xPlus hδ))
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
      ((stableSaddleOrbit_tendsto hreg hxFlow heq hμ₀).eventually
        (Metric.ball_mem_nhds (sPlus μ₀) (half_pos hε)))
    refine eventually_atTop.mpr ⟨max T₁ T₂, fun t ht ↦ ?_⟩
    have htT₁ : T₁ ≤ t := (le_max_left _ _).trans ht
    have htT₂ : T₂ ≤ t := (le_max_right _ _).trans ht
    have h_ub : L t < sPlus μ₀ + ε / 2 := by
      have h0 := hT₂ t htT₂
      rw [Real.dist_eq, abs_lt] at h0
      linarith [hL_le t]
    have h_lb : sPlus μ₀ - ε₀ < L t := by
      let zN : ℝ → ℝ := fun s ↦ stableSaddleOrbit V xFlow sPlus (νSeq N) (-s)
      have hzN_d : ∀ s : ℝ, HasDerivAt zN (-V.g (νSeq N) (xFlow (-s)) (zN s)) s := fun s ↦
        ((stableSaddleOrbit_hasDerivAt hreg hxFlow heq (hμ_mem N) (-s)).comp s
          (hasDerivAt_neg s)).congr_deriv (by ring)
      have hzN_cont : Continuous zN :=
        continuous_iff_continuousAt.mpr fun s ↦ (hzN_d s).continuousAt
      have hzN_bot : Tendsto zN atBot (𝓝 (sPlus (νSeq N))) :=
        (stableSaddleOrbit_tendsto hreg hxFlow heq (hμ_mem N)).comp tendsto_neg_atBot_atTop
      obtain ⟨T₃, hT₃⟩ := eventually_atBot.mp (hzN_bot.eventually (Ioi_mem_nhds hsN_gt))
      set a : ℝ := min (-t) T₃
      have hbar := barrier_lt_const_of_pos (min_le_left (-t) T₃) hzN_cont.continuousOn
        (fun s _ ↦ hzN_d s) (fun s hs heq_s ↦ ?_) (hT₃ a (min_le_right (-t) T₃))
      · have hbar' : sPlus μ₀ - ε₀ < stableSaddleOrbit V xFlow sPlus (νSeq N) t := by
          simpa [zN] using hbar
        have hle_sup : stableSaddleOrbit V xFlow sPlus (νSeq N) t ≤ L t :=
          le_ciSup (⟨stableSaddleOrbit V xFlow sPlus μ₀ t, by
            rintro _ ⟨m, rfl⟩
            exact monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono t (hμ_mem m) hμ₀
              (by dsimp [νSeq]; linarith [show 0 < (μ₀ - μ₁) / ((m : ℝ) + 1) by positivity])⟩) N
        exact hbar'.trans_le hle_sup
      · rw [heq_s]
        have hsT₁ : T₁ ≤ -s := by linarith [hs.2]
        have hdist_p : dist (νSeq N, xFlow (-s), sPlus μ₀ - ε₀) (μ₀, V.xPlus, sPlus μ₀ - ε₀) <
            δ := by
          simp only [Prod.dist_eq, dist_self]
          exact max_lt hμN_dist (max_lt (hT₁ (-s) hsT₁) hδ)
        have hlt_ball := hball (νSeq N, xFlow (-s), sPlus μ₀ - ε₀) ⟨hμ_mem N, mem_univ _⟩ hdist_p
        rw [Real.dist_eq, abs_lt] at hlt_ball
        linarith
    rw [Real.dist_eq, abs_lt]
    have hε₀_le : ε₀ ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have huniq := isUniqueStableSaddle_of_hasCylinderEquilibria hreg hxFlow heq hμ₀ 0 L hL_deriv
    (by simpa using hL_top)
  intro τ
  simpa [νSeq, huniq τ] using hL_lim τ

/-- Continuity of `μ ↦ y^+_μ(τ)` on `V.I` for every `τ : ℝ`. -/
theorem continuousOn_stableSaddleOrbit_eval {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hmono : IsMonotoneInParam V) (τ : ℝ) :
    ContinuousOn (fun μ ↦ stableSaddleOrbit V xFlow sPlus μ τ) V.I := by
  rw [Metric.continuousOn_iff]
  intro μ₀ hμ₀ ε hε
  have hright : ∃ δ₁ > 0, ∀ μ ∈ V.I, μ₀ ≤ μ → μ - μ₀ < δ₁ →
      stableSaddleOrbit V xFlow sPlus μ τ <
        stableSaddleOrbit V xFlow sPlus μ₀ τ + ε := by
    by_cases hex : ∃ μ₁ ∈ V.I, μ₀ < μ₁
    · obtain ⟨μ₁, hμ₁, hlt⟩ := hex
      have hseq := stableSaddleOrbit_tendsto_of_seq_gt hreg hxFlow heq hmono hμ₀ hμ₁ hlt τ
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hseq.eventually (Iio_mem_nhds (by linarith :
          stableSaddleOrbit V xFlow sPlus μ₀ τ <
            stableSaddleOrbit V xFlow sPlus μ₀ τ + ε)))
      set μN := μ₀ + (μ₁ - μ₀) / ((N : ℝ) + 1)
      have hμN_mem : μN ∈ V.I := convex_seq_add_mem hreg.I_convex hμ₀ hμ₁ N
      have hμN_pos : 0 < μN - μ₀ := by
        dsimp [μN]
        rw [add_sub_cancel_left]
        exact div_pos (sub_pos.mpr hlt) (by positivity)
      refine ⟨μN - μ₀, hμN_pos, fun μ hμ hle hdist ↦ ?_⟩
      have hleN : μ ≤ μN := by linarith
      have hmono_le := monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono τ hμ hμN_mem hleN
      exact hmono_le.trans_lt (hN N le_rfl)
    · refine ⟨1, one_pos, fun μ hμ hle _ ↦ ?_⟩
      have hEq : μ = μ₀ := le_antisymm (not_lt.mp fun hgt ↦ hex ⟨μ, hμ, hgt⟩) hle
      rw [hEq]; linarith
  have hleft : ∃ δ₂ > 0, ∀ μ ∈ V.I, μ ≤ μ₀ → μ₀ - μ < δ₂ →
      stableSaddleOrbit V xFlow sPlus μ₀ τ - ε <
        stableSaddleOrbit V xFlow sPlus μ τ := by
    by_cases hex : ∃ μ₁ ∈ V.I, μ₁ < μ₀
    · obtain ⟨μ₁, hμ₁, hlt⟩ := hex
      have hseq := stableSaddleOrbit_tendsto_of_seq_lt hreg hxFlow heq hmono hμ₁ hμ₀ hlt τ
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hseq.eventually (Ioi_mem_nhds (by linarith :
          stableSaddleOrbit V xFlow sPlus μ₀ τ - ε <
            stableSaddleOrbit V xFlow sPlus μ₀ τ)))
      set νN := μ₀ - (μ₀ - μ₁) / ((N : ℝ) + 1)
      have hνN_mem : νN ∈ V.I := convex_seq_sub_mem hreg.I_convex hμ₀ hμ₁ N
      have hνN_pos : 0 < μ₀ - νN := by
        dsimp [νN]
        rw [sub_sub_cancel]
        exact div_pos (sub_pos.mpr hlt) (by positivity)
      refine ⟨μ₀ - νN, hνN_pos, fun μ hμ hle hdist ↦ ?_⟩
      have hleN : νN ≤ μ := by linarith
      have hmono_le := monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono τ hνN_mem hμ hleN
      exact (hN N le_rfl).trans_le hmono_le
    · refine ⟨1, one_pos, fun μ hμ hle _ ↦ ?_⟩
      have hEq : μ = μ₀ := le_antisymm hle (not_lt.mp fun hlt ↦ hex ⟨μ, hμ, hlt⟩)
      rw [hEq]; linarith
  obtain ⟨δ₁, hδ₁, hr⟩ := hright
  obtain ⟨δ₂, hδ₂, hl⟩ := hleft
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hμ hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  rcases le_total μ₀ μ with hle | hle
  · have hlo : stableSaddleOrbit V xFlow sPlus μ₀ τ ≤
        stableSaddleOrbit V xFlow sPlus μ τ :=
      monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono τ hμ₀ hμ hle
    have hup := hr μ hμ hle (by linarith [min_le_left δ₁ δ₂])
    exact ⟨by linarith, by linarith⟩
  · have hup : stableSaddleOrbit V xFlow sPlus μ τ ≤
        stableSaddleOrbit V xFlow sPlus μ₀ τ :=
      monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono τ hμ hμ₀ hle
    have hlo := hl μ hμ hle (by linarith [min_le_right δ₁ δ₂])
    exact ⟨by linarith, by linarith⟩

end

end Papers.arxiv_2112_00073
