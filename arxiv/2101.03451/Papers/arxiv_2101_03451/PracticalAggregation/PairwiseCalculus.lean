module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Gyuyoung Hwang, Hansol Park,
   "Emergent behaviors of homogeneous Lohe Hermitian sphere particles under time-delayed
   interactions", arXiv:2101.03451 (v1), https://arxiv.org/abs/2101.03451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.ODE.Razumikhin
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2101_03451.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus


/-!
# Pairwise Deficit Calculus and Matrix Norm Comparisons for Delayed LHS

This module provides the analytical infrastructure for Section 4 of `arXiv:2101.03451v1`
(Ha–Hwang–Park):

1. Upper right Dini derivative finite-time absorption and `limsup` comparison helpers.
2. Matrix norm comparisons (`Lemma L4.2`): `norm_toEuclideanLin_le_frobeniusNorm`,
   `frobeniusNorm_le_mul_entryMaxNorm`, `opNorm_toEuclideanLin_le_mul_entryMaxNorm`,
   `generalOpDelayConst_le_generalEntryDelayConst`, and `omegaOpDiam_le_mul_omegaEntryDiam`.
3. Delayed pairwise Gram and squared-deficit ODE calculus and delay-deficit Lipschitz bounds
   (`Lemmas L4.6–L4.7`): `general_pairGram_hasDerivAt`,
   `general_norm_pairDeficit_sub_delayed_le_op`,
   `general_norm_pairDeficit_sub_delayed_le_entry`, and
   `general_norm_sq_pairDeficit_hasDerivAt`.

## Main declarations

* `norm_toEuclideanLin_le_frobeniusNorm`, `frobeniusNorm_le_mul_entryMaxNorm`,
  `opNorm_toEuclideanLin_le_mul_entryMaxNorm`
* `generalOpDelayConst_le_generalEntryDelayConst`, `omegaOpDiam_le_mul_omegaEntryDiam`
* `general_pairGram_hasDerivAt`, `general_norm_pairDeficit_sub_delayed_le_op`,
  `general_norm_pairDeficit_sub_delayed_le_entry`, `general_norm_sq_pairDeficit_hasDerivAt`

## Source correspondence

* `arXiv:2101.03451v1`, Section 4.1.1 (`Lemma L4.2`):
  `norm_toEuclideanLin_le_frobeniusNorm`.
* `arXiv:2101.03451v1`, Section 4.2.1 (`Lemma L4.6`, `Lemma L4.7`):
  `general_pairGram_hasDerivAt`, `general_norm_pairDeficit_sub_delayed_le_op`,
  `general_norm_pairDeficit_sub_delayed_le_entry`.

## Formalization notes

* In `arXiv:2101.03451v1`, Lemma `L4.7` states `|L_{ij}(t) - L_{ij}^τ(t)| ≤ τ 𝒞₃` without
  restricting to `τ ≤ t` and omits the dimension factor `d` when `‖Ω_i‖_∞` denotes the entrywise
  maximum norm. Both the `ℓ²` operator-norm bound (`general_norm_pairDeficit_sub_delayed_le_op`)
  and the `d`-scaled entrywise bound (`general_norm_pairDeficit_sub_delayed_le_entry`) are proved
  here for `τ ≤ t` (with counterexamples in `Counterexamples/DelayBounds.lean` and
  `Counterexamples/EntryMaxNorm.lean`).
-/

@[expose] public section

open Filter Finset Function Metric Real Set Topology
open scoped BigOperators ComplexConjugate Matrix NNReal

namespace Papers.arxiv_2101_03451


/-! ### 1. General Dini Finite-Time Absorption and `limsup` Helpers -/

private lemma eventually_le_zero_of_upperRightDini_le_neg {V : ℝ → ℝ} {a M η : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hη : 0 < η)
    (hcont : ContinuousOn V (Set.Ici (-a))) (hnonneg : ∀ t ≥ a, 0 ≤ V t) (ha_lt : V a < M)
    (hdini : ∀ t ≥ a, 0 < V t → V t ≤ M → Real.upperRightDini V t ≤ ((-η : ℝ) : EReal)) :
    ∀ t ≥ a + M / η, V t = 0 := by
  have hcont_a : ContinuousOn V (Set.Ici a) := hcont.mono (Set.Ici_subset_Ici.mpr (by linarith))
  have hlt_M : ∀ t ≥ a, V t < M := by
    by_contra! hnot
    obtain ⟨s, hs, hMs⟩ := hnot
    have hK_comp : IsCompact {u ∈ Set.Icc a s | M ≤ V u} :=
      isCompact_Icc.of_isClosed_subset
        ((hcont_a.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
          isClosed_Ici)
        fun _ hx ↦ hx.1
    obtain ⟨t0, ht0_mem, ht0_min⟩ :=
      hK_comp.exists_isMinOn ⟨s, ⟨⟨hs, le_rfl⟩, hMs⟩⟩ continuousOn_id
    have hat0 : a < t0 := lt_of_le_of_ne ht0_mem.1.1 (by rintro rfl; linarith [ht0_mem.2])
    have hVt0 : V t0 = M := le_antisymm (by
      by_contra! hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
        (hcont_a t0 ht0_mem.1.1) ((V t0 - M) / 2) (half_pos (sub_pos.mpr hgt))
      let u : ℝ := max a (t0 - δ / 2)
      have hut0 : u < t0 := max_lt hat0 (by linarith)
      have hdist : dist u t0 < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hut0)]
        linarith [le_max_right a (t0 - δ / 2)]
      exact hut0.not_ge (ht0_min ⟨⟨le_max_left _ _, hut0.le.trans ht0_mem.1.2⟩,
        by linarith [(abs_lt.mp (hball (le_max_left _ _) hdist)).1]⟩)) ht0_mem.2
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
      (hcont_a t0 ht0_mem.1.1) (M / 2) (half_pos hM)
    let u₁ : ℝ := max a (t0 - δ / 2)
    have hu₁_lt : u₁ < t0 := max_lt hat0 (by linarith)
    have hpos_on : ∀ u ∈ Set.Icc u₁ t0, 0 < V u := fun u hu ↦ by
      have hdist : dist u t0 < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)]
        linarith [le_max_right a (t0 - δ / 2), hu.1]
      linarith [(abs_lt.mp (hball ((le_max_left _ _).trans hu.1) hdist)).1, hVt0]
    have hanti : AntitoneOn V (Set.Icc u₁ t0) :=
      Real.antitoneOn_of_pos_of_upperRightDini_neg_Icc
        (hcont_a.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (le_max_left _ _))))
        (fun u hu ↦ (hpos_on u hu).le) fun u hu hu_pos ↦
          (hdini u ((le_max_left _ _).trans hu.1) hu_pos (by
            by_contra! hMu
            exact hu.2.not_ge (ht0_min ⟨⟨(le_max_left _ _).trans hu.1,
              hu.2.le.trans ht0_mem.1.2⟩, hMu.le⟩))).trans_lt
            (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hVu₁_lt : V u₁ < M := by
      by_contra! hMu
      exact hu₁_lt.not_ge (ht0_min ⟨⟨le_max_left _ _, hu₁_lt.le.trans ht0_mem.1.2⟩, hMu⟩)
    linarith [hanti (left_mem_Icc.mpr hu₁_lt.le) (right_mem_Icc.mpr hu₁_lt.le) hu₁_lt.le, hVt0]
  have hanti_W : ∀ u₁ u₂ ε : ℝ, a ≤ u₁ → u₁ ≤ u₂ → 0 < ε → ε < η →
      (∀ u ∈ Set.Icc u₁ u₂, 0 < V u) →
      V u₂ + (η - ε) * (u₂ - a) ≤ V u₁ + (η - ε) * (u₁ - a) := by
    intro u₁ u₂ ε hau₁ hu₁₂ hε hεη hVpos
    let W : ℝ → ℝ := fun u ↦ V u + (η - ε) * (u - a)
    have hW_cont : ContinuousOn W (Set.Icc u₁ u₂) :=
      (hcont_a.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hau₁))).add
        (Continuous.continuousOn (continuous_const.mul (continuous_id.sub continuous_const)))
    have hW_anti : AntitoneOn W (Set.Icc u₁ u₂) :=
      Real.antitoneOn_of_pos_of_upperRightDini_neg_Icc hW_cont
        (fun u hu ↦ add_nonneg (hVpos u hu).le (mul_nonneg (by linarith) (by linarith [hu.1])))
        fun u hu _ ↦ by
          have hg : HasDerivAt (fun s ↦ (η - ε) * (s - a)) (η - ε) u := by
            simpa using ((hasDerivAt_id u).sub_const a).const_mul (η - ε)
          have heq : Real.upperRightDini W u =
              Real.upperRightDini V u + ((η - ε : ℝ) : EReal) :=
            Real.upperRightDini_add_of_hasDerivWithinAt hg.hasDerivWithinAt
          have hd := hdini u (hau₁.trans hu.1) (hVpos u ⟨hu.1, hu.2.le⟩)
            (hlt_M u (hau₁.trans hu.1)).le
          have hlt0 : ((-η : ℝ) : EReal) + ((η - ε : ℝ) : EReal) < (0 : EReal) := by
            rw [← EReal.coe_add]
            exact EReal.coe_lt_coe_iff.mpr (by linarith)
          rw [heq]
          exact (add_le_add hd le_rfl).trans_lt hlt0
    exact hW_anti (left_mem_Icc.mpr hu₁₂) (right_mem_Icc.mpr hu₁₂) hu₁₂
  intro t ht
  have hat : a ≤ t := by linarith [div_pos hM hη]
  by_contra hpos
  have hVt_pos : 0 < V t := lt_of_le_of_ne (hnonneg t hat) (Ne.symm hpos)
  by_cases hzero : ∃ u ∈ Set.Icc a t, V u = 0
  · obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := hzero
    have hS_comp : IsCompact {u ∈ Set.Icc a t | V u = 0} :=
      isCompact_Icc.of_isClosed_subset
        ((hcont_a.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
          isClosed_singleton)
        fun _ hx ↦ hx.1
    obtain ⟨t0, ht0_mem, ht0_max⟩ :=
      hS_comp.exists_isMaxOn ⟨u₀, hu₀_mem, hu₀_eq⟩ continuousOn_id
    have ht0_lt : t0 < t := lt_of_le_of_ne ht0_mem.1.2 (by rintro rfl; linarith [ht0_mem.2])
    have htend : Tendsto (fun δ : ℝ ↦ V (t0 + δ) + (η / 2) * (t0 + δ - a)) (𝓝[>] 0)
        (𝓝 (V t0 + (η / 2) * (t0 - a))) := by
      have hcont_t0 : ContinuousWithinAt V (Set.Ici a) t0 := hcont_a t0 ht0_mem.1.1
      have hadd : Tendsto (fun δ : ℝ ↦ t0 + δ) (𝓝 0) (𝓝 (t0 + 0)) :=
        continuousAt_const.add continuousAt_id
      have hat0 : a ≤ t0 := ht0_mem.1.1
      have hmap : Tendsto (fun δ : ℝ ↦ t0 + δ) (𝓝[>] 0) (𝓝[Set.Ici a] t0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa using hadd.mono_left nhdsWithin_le_nhds,
          eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
            le_trans hat0 (le_add_of_nonneg_right (le_of_lt (Set.mem_Ioi.mp hδ)))⟩
      have hlin : Tendsto (fun δ : ℝ ↦ (η / 2) * (t0 + δ - a)) (𝓝 0)
          (𝓝 ((η / 2) * (t0 + 0 - a))) :=
        tendsto_const_nhds.mul ((continuousAt_const.add continuousAt_id).sub continuousAt_const)
      simpa using (hcont_t0.tendsto.comp hmap).add (tendsto_nhdsWithin_of_tendsto_nhds hlin)
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        V t + (η / 2) * (t - a) ≤ V (t0 + δ) + (η / 2) * (t0 + δ - a) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht0_lt)] with δ hδ
      have hVpos : ∀ u ∈ Set.Icc (t0 + δ) t, 0 < V u := fun u hu ↦ by
        refine lt_of_le_of_ne (hnonneg u (by linarith [ht0_mem.1.1, hδ.1, hu.1])) fun h0 ↦ ?_
        have hle : u ≤ t0 := ht0_max ⟨⟨by linarith [ht0_mem.1.1, hδ.1, hu.1], hu.2⟩, h0.symm⟩
        linarith [hδ.1, hu.1]
      simpa [show η - η / 2 = η / 2 by ring] using
        hanti_W (t0 + δ) t (η / 2) (by linarith [ht0_mem.1.1, hδ.1]) (by linarith [hδ.2])
          (half_pos hη) (half_lt_self hη) hVpos
    have hle := ge_of_tendsto htend hev
    rw [ht0_mem.2, zero_add] at hle
    nlinarith [ht0_lt, hη]
  · push Not at hzero
    have hVpos : ∀ u ∈ Set.Icc a t, 0 < V u :=
      fun u hu ↦ lt_of_le_of_ne (hnonneg u hu.1) (Ne.symm (hzero u hu))
    have htend : Tendsto (fun ε : ℝ ↦ V t + (η - ε) * (t - a)) (𝓝[>] 0)
        (𝓝 (V t + η * (t - a))) := by
      have hsub : Tendsto (fun ε : ℝ ↦ (η - ε) * (t - a)) (𝓝 0) (𝓝 ((η - 0) * (t - a))) :=
        (tendsto_const_nhds.sub continuousAt_id).mul tendsto_const_nhds
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.add hsub)
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), V t + (η - ε) * (t - a) ≤ M := by
      filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
      have hVa : V a + (η - ε) * (a - a) ≤ M := by
        simp only [sub_self, mul_zero, add_zero]
        exact ha_lt.le
      exact (hanti_W a t ε le_rfl hat hε.1 hε.2 hVpos).trans hVa
    have hle := le_of_tendsto htend hev
    have hM_le : M ≤ η * (t - a) := by
      have h1 : M / η ≤ t - a := by linarith
      rwa [div_le_iff₀ hη, mul_comm] at h1
    linarith

/-- Asymptotic upper bound on `Filter.limsup V Filter.atTop` when the upper right Dini
derivative of `V` is uniformly negative above `ε` up to `ε + M`. -/
lemma limsup_le_of_upperRightDini_le_neg {V : ℝ → ℝ} {a M ε η : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hη : 0 < η)
    (hcont : ContinuousOn V (Set.Ici (-a))) (hnonneg : ∀ t ≥ a, 0 ≤ V t) (ha_lt : V a < ε + M)
    (hdini : ∀ t ≥ a, ε < V t → V t ≤ ε + M → Real.upperRightDini V t ≤ ((-η : ℝ) : EReal)) :
    Filter.limsup V Filter.atTop ≤ ε := by
  let W : ℝ → ℝ := fun t ↦ max 0 (V t - ε)
  have hW_cont : ContinuousOn W (Set.Ici (-a)) :=
    ContinuousOn.sup continuousOn_const (hcont.sub continuousOn_const)
  have hW_dini : ∀ t ≥ a, 0 < W t → W t ≤ M →
      Real.upperRightDini W t ≤ ((-η : ℝ) : EReal) := by
    intro t ht hWt_pos hWt_le
    have hVt_gt : ε < V t := by
      by_contra hle
      have : W t = 0 := max_eq_left (sub_nonpos.mpr (not_lt.mp hle))
      linarith
    have hVt_le : V t ≤ ε + M := by have : V t - ε ≤ W t := le_max_right _ _; linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
      ((hcont.mono (Set.Ici_subset_Ici.mpr (by linarith))) t ht) ((V t - ε) / 2)
      (half_pos (by linarith))
    have hev : (fun s ↦ W s) =ᶠ[𝓝[>] t] fun s ↦ V s - ε := by
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ_pos)] with s hs
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2]
      exact max_eq_right (by linarith [(abs_lt.mp (hδ (ht.trans hs.1.le) hdist)).1])
    have heq0 : W t = V t - ε := max_eq_right (by linarith)
    rw [Real.upperRightDini_congr hev heq0]
    have hsub : Real.upperRightDini (fun s ↦ V s - ε) t = Real.upperRightDini V t := by
      simpa using
        Real.upperRightDini_sub_of_hasDerivWithinAt (hasDerivWithinAt_const t (Set.Ici t) ε)
    rw [hsub]
    exact hdini t ht hVt_gt hVt_le
  have hW_zero := eventually_le_zero_of_upperRightDini_le_neg ha hM hη hW_cont
    (fun _ _ ↦ le_max_left _ _) (max_lt hM (by linarith)) hW_dini
  have hV_ev : ∀ᶠ t in Filter.atTop, V t ≤ ε := by
    refine Filter.eventually_atTop.mpr ⟨a + M / η, fun t ht ↦ ?_⟩
    have h1 : V t - ε ≤ W t := le_max_right _ _
    rw [hW_zero t ht] at h1; linarith
  exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Filter.eventually_atTop.mpr ⟨a, hnonneg⟩)) hV_ev

/-- Continuous extension of an upper right Dini derivative bound `upperRightDini V s ≤ R s` from
the positive locus `{s ≥ t | 0 < V s}` to `t` itself whenever `V ≥ 0` is continuous on `[t, ∞)`,
`R` is right-continuous at `t`, and `0 ≤ R t` when `V t = 0`. -/
lemma upperRightDini_le_of_pos_nhdsGT {V R : ℝ → ℝ} {t : ℝ}
    (hV_cont : ContinuousOn V (Set.Ici t))
    (hV_nonneg : ∀ s ≥ t, 0 ≤ V s)
    (hR_cont : ContinuousWithinAt R (Set.Ici t) t)
    (hR_zero : V t = 0 → 0 ≤ R t)
    (hpos : ∀ s ≥ t, 0 < V s → Real.upperRightDini V s ≤ ((R s : ℝ) : EReal)) :
    Real.upperRightDini V t ≤ ((R t : ℝ) : EReal) := by
  rcases (hV_nonneg t le_rfl).eq_or_lt with hVt_eq | hVt_pos
  · have hVt : V t = 0 := hVt_eq.symm
    have hRt : 0 ≤ R t := hR_zero hVt
    have hall : ∀ ε : ℝ, 0 < ε → Real.upperRightDini V t ≤ ((R t + ε : ℝ) : EReal) := by
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hR_cont ε hε
      set δ₁ : ℝ := δ / 2
      have hδ₁_pos : 0 < δ₁ := half_pos hδ_pos
      set M : ℝ := R t + ε
      have hM_pos : 0 < M := by linarith
      have hRs_lt : ∀ s ∈ Set.Icc t (t + δ₁), R s < M := fun s hs ↦ by
        have hdist : dist s t < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          dsimp [δ₁] at hs; linarith [hs.2, hδ_pos]
        have hd := hδ hs.1 hdist
        rw [Real.dist_eq] at hd
        dsimp [M]; linarith [(abs_lt.mp hd).2]
      have hVu_le : ∀ u ∈ Set.Ioc t (t + δ₁), V u ≤ M * (u - t) := by
        intro u hu
        rcases le_or_gt (V u) 0 with hVu_le | hVu_pos
        · exact hVu_le.trans (mul_nonneg hM_pos.le (sub_nonneg.mpr hu.1.le))
        · have hZ_comp : IsCompact {s ∈ Set.Icc t u | V s = 0} :=
            isCompact_Icc.of_isClosed_subset
              ((hV_cont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
                isClosed_singleton) fun _ hs ↦ hs.1
          obtain ⟨s₀, hs₀_mem, hs₀_max⟩ :=
            hZ_comp.exists_isMaxOn ⟨t, ⟨le_rfl, hu.1.le⟩, hVt⟩ continuousOn_id
          have hs₀_lt_u : s₀ < u :=
            lt_of_le_of_ne hs₀_mem.1.2 (by rintro rfl; linarith [hs₀_mem.2])
          have hVs_pos : ∀ s ∈ Set.Ioc s₀ u, 0 < V s := fun s hs ↦
            lt_of_le_of_ne (hV_nonneg s (hs₀_mem.1.1.trans hs.1.le)) fun h0 ↦
              hs.1.not_ge (hs₀_max ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, h0.symm⟩)
          let f : ℝ → ℝ := fun s ↦ V s - M * (s - s₀)
          have hf_cont_cc : ContinuousOn f (Set.Icc s₀ u) :=
            (hV_cont.mono fun s (hs : s ∈ Set.Icc s₀ u) ↦ hs₀_mem.1.1.trans hs.1).sub
              (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
          have hanti : StrictAntiOn f (Set.Ioc s₀ u) :=
            Real.strictAntiOn_of_upperRightDini_neg (convex_Ioc s₀ u)
              (hf_cont_cc.mono Set.Ioc_subset_Icc_self) fun s hs ⟨y, hy, hsy⟩ ↦ by
                have hsu : s < u := hsy.trans_le hy.2
                have hg_deriv : HasDerivWithinAt (fun r ↦ M * (r - s₀)) M (Set.Ici s) s := by
                  simpa using (((hasDerivAt_id s).sub_const s₀).const_mul M).hasDerivWithinAt
                rw [Real.upperRightDini_sub_of_hasDerivWithinAt hg_deriv]
                have hv := hpos s (hs₀_mem.1.1.trans hs.1.le) (hVs_pos s hs)
                have hRs := hRs_lt s ⟨hs₀_mem.1.1.trans hs.1.le, hsu.le.trans hu.2⟩
                induction hd : Real.upperRightDini V s using EReal.rec with
                | bot => simp
                | coe r =>
                  rw [hd, EReal.coe_le_coe_iff] at hv
                  rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
                  linarith
                | top =>
                  rw [hd] at hv
                  exact absurd hv (not_le_of_gt (EReal.coe_lt_top _))
          let seq : ℕ → ℝ := fun n ↦ s₀ + (u - s₀) / ((n : ℝ) + 2)
          have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ioo s₀ u := fun n ↦ by
            have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hdiv_pos : 0 < (u - s₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hs₀_lt_u) hn
            have hdiv_lt : (u - s₀) / ((n : ℝ) + 2) < u - s₀ :=
              div_lt_self (sub_pos.mpr hs₀_lt_u) (by linarith [Nat.cast_nonneg (α := ℝ) n])
            exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
          have htend_seq : Tendsto seq atTop (𝓝[Set.Icc s₀ u] s₀) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨by simpa [seq] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
                  ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)),
                Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hseq_mem n)⟩
          have htend_f : Tendsto (f ∘ seq) atTop (𝓝 0) := by
            simpa [f, hs₀_mem.2] using
              (hf_cont_cc s₀ ⟨le_rfl, hs₀_lt_u.le⟩).tendsto.comp htend_seq
          have hfu_le : f u ≤ 0 := ge_of_tendsto htend_f (Eventually.of_forall fun n ↦
            (hanti ⟨(hseq_mem n).1, (hseq_mem n).2.le⟩ ⟨hs₀_lt_u, le_rfl⟩ (hseq_mem n).2).le)
          have h1 : V u ≤ M * (u - s₀) := by dsimp [f] at hfu_le; linarith
          exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hs₀_mem.1.1]) hM_pos.le)
      rw [Real.upperRightDini_eq_limsup_Ioi_zero]
      refine Filter.limsup_le_of_le
        (Filter.isCoboundedUnder_le_of_eventually_le (𝓝[>] (0 : ℝ))
          (Eventually.of_forall fun _ ↦ (bot_le : (⊥ : EReal) ≤ _))) ?_
      filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with h hh
      rw [EReal.coe_le_coe_iff, hVt, sub_zero, div_le_iff₀ hh.1]
      simpa using hVu_le (t + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩
    induction hx : Real.upperRightDini V t using EReal.rec with
    | bot => exact bot_le
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      by_contra! hgt
      have h := hall ((r - R t) / 2) (half_pos (sub_pos.mpr hgt))
      rw [hx, EReal.coe_le_coe_iff] at h
      linarith
    | top =>
      have h := hall 1 zero_lt_one
      rw [hx] at h
      exact absurd h (not_le_of_gt (EReal.coe_lt_top _))
  · exact hpos t le_rfl hVt_pos

/-- Upper bound on `Filter.limsup g l` when `0 ≤ g ≤ √(2 * f)` eventually along `l`. -/
lemma limsup_le_sqrt_two_mul {α : Type*} {l : Filter α} [l.NeBot] {f g : α → ℝ}
    (hf_bdd : Filter.IsBoundedUnder (· ≤ ·) l f)
    (hg_nonneg : ∀ᶠ x in l, 0 ≤ g x) (hle : ∀ᶠ x in l, g x ≤ Real.sqrt (2 * f x)) :
    0 ≤ Filter.limsup g l ∧ Filter.limsup g l ≤ Real.sqrt (2 * Filter.limsup f l) := by
  have hg_cobdd : Filter.IsCoboundedUnder (· ≤ ·) l g :=
    Filter.isCoboundedUnder_le_of_eventually_le l hg_nonneg
  rcases hf_bdd with ⟨B, hB⟩
  have hB' : ∀ᶠ x in l, f x ≤ B := Filter.eventually_map.mp hB
  have hg_bdd_ev : ∀ᶠ x in l, g x ≤ Real.sqrt (2 * max 0 B) := by
    filter_upwards [hB', hle] with x hfx hgx
    exact hgx.trans (Real.sqrt_le_sqrt (by linarith [le_max_right 0 B]))
  refine ⟨Filter.le_limsup_of_frequently_le hg_nonneg.frequently ⟨_, hg_bdd_ev⟩, ?_⟩
  have htend : Tendsto (fun δ : ℝ ↦ Real.sqrt (2 * (Filter.limsup f l + δ))) (𝓝[>] 0)
      (𝓝 (Real.sqrt (2 * Filter.limsup f l))) := by
    have hcont : Continuous (fun δ : ℝ ↦ Real.sqrt (2 * (Filter.limsup f l + δ))) :=
      (continuous_const.mul (continuous_const.add continuous_id)).sqrt
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hev_g : ∀ᶠ x in l, g x ≤ Real.sqrt (2 * (Filter.limsup f l + δ)) := by
    have hlt : Filter.limsup f l < Filter.limsup f l + δ := lt_add_of_pos_right _ hδ
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt ⟨B, hB⟩, hle] with x hfx hgx
    exact hgx.trans (Real.sqrt_le_sqrt (by linarith))
  exact Filter.limsup_le_of_le hg_cobdd hev_g

/-- Euclidean ensemble diameter is bounded by `√(2 * ensemblePairDeficit hN z t)` on the
unit sphere. -/
lemma ensembleDiam_le_sqrt_two_mul_ensemblePairDeficit {d N : ℕ} (hN : 0 < N)
    {z : ℝ → Ensemble d N} {t : ℝ} (hz : ∀ j : Fin N, ‖z t j‖ = 1) :
    ensembleDiam hN (z t) ≤ Real.sqrt (2 * ensemblePairDeficit hN z t) := by
  refine ensembleDiam_le hN fun i j ↦ Real.le_sqrt_of_sq_le ?_
  have hsq : ‖z t i - z t j‖ ^ 2 = 2 * (1 - (inner ℂ (z t i) (z t j)).re) :=
    norm_sub_sq_of_norm_eq_one (hz i) (hz j)
  have hre : 1 - (inner ℂ (z t i) (z t j)).re ≤ ‖pairDeficit z i j t‖ := by
    simpa [pairDeficit_def] using Complex.re_le_norm (pairDeficit z i j t)
  linarith [norm_pairDeficit_le hN z t i j]

/-! ### 2. Matrix Norm Comparison (`Lemma L4.2`) and General Delay-Deficit Estimates -/

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- For any complex `d × d` matrix `A` and vector `v : HS d`, the Euclidean operator application
satisfies `‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖` (using Mathlib's Frobenius norm). -/
theorem norm_toEuclideanLin_le_frobeniusNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : HS d) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  have hsq : ‖A.toEuclideanLin v‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ α : Fin d,
        ‖(A.toEuclideanLin v) α‖ ^ 2 ≤
          (∑ β : Fin d, ‖A α β‖ ^ 2) * (∑ β : Fin d, ‖v β‖ ^ 2) := fun α ↦ by
      have hnorm_le : ‖(A.toEuclideanLin v) α‖ ≤ ∑ β : Fin d, ‖A α β‖ * ‖v β‖ := by
        change ‖∑ β : Fin d, A α β * v β‖ ≤ ∑ β : Fin d, ‖A α β‖ * ‖v β‖
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ (norm_mul _ _).le)
      exact (sq_le_sq' (by linarith [norm_nonneg ((A.toEuclideanLin v) α)]) hnorm_le).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun β ↦ ‖A α β‖) (fun β ↦ ‖v β‖))
    have hfro : (∑ p : Fin d × Fin d, ‖A p.1 p.2‖ ^ 2) = ‖A‖ ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      exact (Real.rpow_two ‖A α β‖).symm
    calc
      ∑ α : Fin d, ‖(A.toEuclideanLin v) α‖ ^ 2
          ≤ ∑ α : Fin d, (∑ β : Fin d, ‖A α β‖ ^ 2) * (∑ β : Fin d, ‖v β‖ ^ 2) :=
            Finset.sum_le_sum fun α _ ↦ hrow α
      _ = (∑ p : Fin d × Fin d, ‖A p.1 p.2‖ ^ 2) * ‖v‖ ^ 2 := by
            rw [← Finset.sum_mul, Fintype.sum_prod_type (fun p : Fin d × Fin d ↦ ‖A p.1 p.2‖ ^ 2),
              EuclideanSpace.norm_sq_eq v]
      _ = (‖A‖ * ‖v‖) ^ 2 := by rw [hfro, mul_pow]
  nlinarith [norm_nonneg (A.toEuclideanLin v), mul_nonneg (norm_nonneg A) (norm_nonneg v)]

/-- The Frobenius norm of a complex `d × d` matrix is at most
`d * Matrix.entryMaxNorm (A.map norm)`. -/
theorem frobeniusNorm_le_mul_entryMaxNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖A‖ ≤ (d : ℝ) * Matrix.entryMaxNorm (A.map norm) := by
  have hsum : ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ ^ 2 ≤
      ((d : ℝ) * Matrix.entryMaxNorm (A.map norm)) ^ 2 := by
    calc
      ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ ^ 2
          ≤ ∑ _p : Fin d × Fin d, Matrix.entryMaxNorm (A.map norm) ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ sq_le_sq'
              (by linarith [norm_nonneg (A p.1 p.2), Matrix.entryMaxNorm_nonneg (A.map norm)])
              (by
                simpa [Matrix.map_apply, Real.norm_of_nonneg (norm_nonneg (A p.1 p.2))] using
                  Matrix.abs_entry_le_entryMaxNorm (A.map norm) p.1 p.2)
      _ = ((d : ℝ) * Matrix.entryMaxNorm (A.map norm)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast; ring
  have hfro_sq : ‖A‖ ^ 2 = ∑ p : Fin d × Fin d, ‖A p.1 p.2‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    exact Real.rpow_two ‖A α β‖
  nlinarith [norm_nonneg A,
    mul_nonneg (Nat.cast_nonneg d) (Matrix.entryMaxNorm_nonneg (A.map norm))]

end FrobeniusNorm

/-- The `ℓ²` operator norm of `A.toEuclideanLin` is at most
`d * Matrix.entryMaxNorm (A.map norm)`. -/
theorem opNorm_toEuclideanLin_le_mul_entryMaxNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ (d : ℝ) * Matrix.entryMaxNorm (A.map norm) :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Nat.cast_nonneg d) (Matrix.entryMaxNorm_nonneg (A.map norm)))
    fun v ↦ (norm_toEuclideanLin_le_frobeniusNorm A v).trans
      (mul_le_mul_of_nonneg_right (frobeniusNorm_le_mul_entryMaxNorm A) (norm_nonneg v))

private lemma sup_opNorm_le_mul_sup_entryMaxNorm {ι : Type*} [Fintype ι] {d : ℕ}
    (M : ι → Matrix (Fin d) (Fin d) ℂ) :
    ((Finset.univ.sup (fun x ↦ ‖(M x).toEuclideanLin.toContinuousLinearMap‖₊) : ℝ≥0) : ℝ) ≤
      (d : ℝ) * ((Finset.univ.sup
        (fun x ↦ ‖Matrix.entryMaxNorm ((M x).map norm)‖₊) : ℝ≥0) : ℝ) := by
  set S : ℝ≥0 := Finset.univ.sup (fun x ↦ ‖Matrix.entryMaxNorm ((M x).map norm)‖₊)
  have hsup : Finset.univ.sup (fun x ↦ ‖(M x).toEuclideanLin.toContinuousLinearMap‖₊) ≤
      (d : ℝ≥0) * S := by
    refine Finset.sup_le fun x hx ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm]
    have hd_coe : ((d : ℝ≥0) : ℝ) = (d : ℝ) := rfl
    rw [hd_coe]
    refine (opNorm_toEuclideanLin_le_mul_entryMaxNorm (M x)).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
    have h1 := NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun y ↦ ‖Matrix.entryMaxNorm ((M y).map norm)‖₊) hx)
    rwa [coe_nnNorm, Real.norm_of_nonneg (Matrix.entryMaxNorm_nonneg ((M x).map norm))] at h1
  exact NNReal.coe_le_coe.mpr hsup

/-- The operator-norm delay Lipschitz constant is bounded above by the dimension-scaled entrywise
delay Lipschitz constant (`generalOpDelayConst ≤ generalEntryDelayConst`). -/
theorem generalOpDelayConst_le_generalEntryDelayConst (κ₀ κ₁ : ℝ) {d N : ℕ}
    (a : Fin N → Fin N → ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    generalOpDelayConst κ₀ κ₁ a Ω ≤ generalEntryDelayConst κ₀ κ₁ a Ω := by
  rw [generalOpDelayConst_def, generalEntryDelayConst_def]
  gcongr
  exact sup_opNorm_le_mul_sup_entryMaxNorm Ω

/-- The operator-norm free-flow diameter is bounded above by `d * omegaEntryDiam Ω`. -/
theorem omegaOpDiam_le_mul_omegaEntryDiam {d N : ℕ} (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    omegaOpDiam Ω ≤ (d : ℝ) * omegaEntryDiam Ω := by
  rw [omegaOpDiam_def, omegaEntryDiam_def]
  exact sup_opNorm_le_mul_sup_entryMaxNorm (fun p : Fin N × Fin N ↦ Ω p.1 - Ω p.2)

private lemma norm_eq_one_of_ge_neg_tau (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z)
    (j : Fin N) {u : ℝ} (hu : -τ ≤ u) :
    ‖z u j‖ = 1 := by
  rcases le_or_gt u 0 with hu0 | hu0
  · rw [((isGlobalLHSSol_iff κ₀ κ₁ a Ω φ τ z).mp hz).1 u ⟨hu, hu0⟩]
    exact hφ j u ⟨hu, hu0⟩
  · exact norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a Ω hΩ φ τ hτ hφ hz j u hu0.le

private lemma hasDerivAt_conj_complex {u : ℝ → ℂ} {u' : ℂ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ starRingEnd ℂ (u s)) (starRingEnd ℂ u') t := by
  have hfun : (fun s ↦ starRingEnd ℂ (u s)) =
      fun s ↦ ((u s).re : ℂ) - ((u s).im : ℂ) * Complex.I :=
    funext fun s ↦ Complex.ext (by simp) (by simp)
  rw [hfun]
  have hre : HasDerivAt (fun s ↦ ((u s).re : ℂ)) (u'.re : ℂ) t :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu).ofReal_comp
  have him : HasDerivAt (fun s ↦ ((u s).im : ℂ) * Complex.I) ((u'.im : ℂ) * Complex.I) t :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu).ofReal_comp.mul_const Complex.I
  exact (hre.sub him).congr_deriv (Complex.ext (by simp) (by simp))

private lemma hasDerivAt_pairGram_aux {d : ℕ} {f g : ℝ → HS d} {f' g' : HS d} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ inner ℂ (f s) (g s)) (inner ℂ f' (g t) + inner ℂ (f t) g') t := by
  have hfun : (fun s ↦ inner ℂ (f s) (g s)) =
      fun s ↦ ∑ α : Fin d, starRingEnd ℂ (f s α) * g s α := funext fun s ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [RCLike.inner_apply, mul_comm]
  rw [hfun]
  have hcoord : ∀ α ∈ (Finset.univ : Finset (Fin d)),
      HasDerivAt (fun s ↦ starRingEnd ℂ (f s α) * g s α)
        (starRingEnd ℂ (f' α) * g t α + starRingEnd ℂ (f t α) * g' α) t := by
    intro α _
    have hcomp : HasDerivAt (fun s ↦ f s α) (f' α) t :=
      (((EuclideanSpace.proj α).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
        hf).congr_of_eventuallyEq (f₁ := fun s ↦ f s α) (Eventually.of_forall fun _ ↦ rfl)
    have hcompg : HasDerivAt (fun s ↦ g s α) (g' α) t :=
      (((EuclideanSpace.proj α).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
        hg).congr_of_eventuallyEq (f₁ := fun s ↦ g s α) (Eventually.of_forall fun _ ↦ rfl)
    have hre : HasDerivAt (fun s ↦ (f s α).re) (f' α).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
    have him : HasDerivAt (fun s ↦ (f s α).im) (f' α).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomp
    have hconj : HasDerivAt (fun s ↦ starRingEnd ℂ (f s α)) (starRingEnd ℂ (f' α)) t := by
      have h : HasDerivAt (fun s ↦ ((f s α).re : ℂ) - ((f s α).im : ℂ) * Complex.I)
          (((f' α).re : ℂ) - ((f' α).im : ℂ) * Complex.I) t :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hre).sub
          ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t him).mul_const Complex.I)
      have hev : (fun s ↦ ((f s α).re : ℂ) - ((f s α).im : ℂ) * Complex.I) =ᶠ[𝓝 t]
          fun s ↦ starRingEnd ℂ (f s α) :=
        Eventually.of_forall fun s ↦ by apply Complex.ext <;> simp
      exact (h.congr_of_eventuallyEq hev.symm).congr_deriv (by apply Complex.ext <;> simp)
    exact hconj.mul hcompg
  have hsum : HasDerivAt (fun s ↦ ∑ α : Fin d, starRingEnd ℂ (f s α) * g s α)
      (∑ α : Fin d, (starRingEnd ℂ (f' α) * g t α + starRingEnd ℂ (f t α) * g' α)) t := by
    convert HasDerivAt.sum hcoord; simp
  refine hsum.congr_deriv ?_
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [RCLike.inner_apply, RCLike.inner_apply]
  ring

private lemma inner_skewHermitian_add {d : ℕ} (M₁ M₂ : Matrix (Fin d) (Fin d) ℂ)
    (hM₂ : M₂ ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ)) (u v : HS d) :
    inner ℂ (M₁.toEuclideanLin u) v + inner ℂ u (M₂.toEuclideanLin v) =
      inner ℂ ((M₁ - M₂).toEuclideanLin u) v := by
  have hskew_mat : M₂ᴴ = -M₂ := by
    simpa [Matrix.star_eq_conjTranspose] using skewAdjoint.mem_iff.mp hM₂
  have hskew : ∀ α β : Fin d, starRingEnd ℂ (M₂ α β) = -M₂ β α := fun α β ↦ by
    have h := congr_fun (congr_fun hskew_mat β) α
    simpa [Matrix.conjTranspose_apply, Matrix.neg_apply] using h
  have hadj : inner ℂ u (M₂.toEuclideanLin v) = -inner ℂ (M₂.toEuclideanLin u) v := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp_rw [RCLike.inner_apply]
    have h1 : ∑ α : Fin d, (M₂.toEuclideanLin v) α * starRingEnd ℂ (u α) =
        ∑ α : Fin d, ∑ β : Fin d, M₂ α β * v β * starRingEnd ℂ (u α) := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      change (∑ β : Fin d, M₂ α β * v β) * starRingEnd ℂ (u α) = _
      rw [Finset.sum_mul]
    have h2 : ∑ β : Fin d, v β * starRingEnd ℂ ((M₂.toEuclideanLin u) β) =
        ∑ β : Fin d, ∑ α : Fin d, -(M₂ α β * v β * starRingEnd ℂ (u α)) := by
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      change v β * starRingEnd ℂ (∑ α : Fin d, M₂ β α * u α) = _
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_mul, hskew β α]; ring
    rw [h1, h2, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hadj, ← sub_eq_add_neg, ← inner_sub_left, map_sub]
  rfl

/-- Exact time derivative of `pairGram z i j` along a global solution to the general delayed LHS
system at any `t > 0`. -/
theorem general_pairGram_hasDerivAt (κ₀ κ₁ : ℝ) {d N : ℕ}
    (a : Fin N → Fin N → ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z)
    (i j : Fin N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (pairGram z i j)
      (inner ℂ ((Ω i - Ω j).toEuclideanLin (z t i)) (z t j) +
       ((κ₀ / (N : ℝ) : ℝ) : ℂ) *
         ∑ k ∈ Finset.univ.erase i, ((a i k : ℝ) : ℂ) *
           (delayedPairGram z τ k j t -
             starRingEnd ℂ (delayedPairGram z τ k i t) * pairGram z i j t) +
       ((κ₀ / (N : ℝ) : ℝ) : ℂ) *
         ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) *
           (starRingEnd ℂ (delayedPairGram z τ k i t) -
             delayedPairGram z τ k j t * pairGram z i j t) +
       ((κ₁ / (N : ℝ) : ℝ) : ℂ) *
         ∑ k ∈ Finset.univ.erase i, ((a i k : ℝ) : ℂ) *
           (delayedPairGram z τ k i t -
             starRingEnd ℂ (delayedPairGram z τ k i t)) * pairGram z i j t +
       ((κ₁ / (N : ℝ) : ℝ) : ℂ) *
         ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) *
           (starRingEnd ℂ (delayedPairGram z τ k j t) -
             delayedPairGram z τ k j t) * pairGram z i j t) t := by
  have hderiv := ((isGlobalLHSSol_iff κ₀ κ₁ a Ω φ τ z).mp hz).2.2
  have hzi : ‖z t i‖ = 1 := norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a Ω hΩ φ τ hτ hφ hz i t ht.le
  have hzj : ‖z t j‖ = 1 := norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a Ω hΩ φ τ hτ hφ hz j t ht.le
  have hii : inner ℂ (z t i) (z t i) = 1 := by rw [inner_self_eq_norm_sq_to_K, hzi]; norm_num
  have hjj : inner ℂ (z t j) (z t j) = 1 := by rw [inner_self_eq_norm_sq_to_K, hzj]; norm_num
  refine (hasDerivAt_pairGram_aux (hderiv i t ht) (hderiv j t ht)).congr_deriv ?_
  simp only [lhsRHS_apply, inner_add_left, inner_add_right, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hfree := inner_skewHermitian_add (Ω i) (Ω j) (hΩ j) (z t i) (z t j)
  have hk0i : ∑ k ∈ Finset.univ.erase i, ((a i k : ℝ) : ℂ) *
      inner ℂ (inner ℂ (z t i) (z t i) • z (t - τ) k -
        inner ℂ (z (t - τ) k) (z t i) • z t i) (z t j) =
      ∑ k ∈ Finset.univ.erase i, ((a i k : ℝ) : ℂ) * (delayedPairGram z τ k j t -
        starRingEnd ℂ (delayedPairGram z τ k i t) * pairGram z i j t) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sub_left, inner_smul_left, inner_smul_left, hii, map_one, one_mul]; rfl
  have hk0j : ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) *
      inner ℂ (z t i) (inner ℂ (z t j) (z t j) • z (t - τ) k -
        inner ℂ (z (t - τ) k) (z t j) • z t j) =
      ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) *
        (starRingEnd ℂ (delayedPairGram z τ k i t) -
          delayedPairGram z τ k j t * pairGram z i j t) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconj : inner ℂ (z t i) (z (t - τ) k) =
        starRingEnd ℂ (delayedPairGram z τ k i t) := by
      rw [delayedPairGram_def, inner_conj_symm]
    rw [inner_sub_right, inner_smul_right, inner_smul_right, hjj, one_mul, hconj]; rfl
  have hk1i : ∑ k ∈ Finset.univ.erase i, ((a i k : ℝ) : ℂ) *
      (starRingEnd ℂ (inner ℂ (z t i) (z (t - τ) k) - inner ℂ (z (t - τ) k) (z t i)) *
        inner ℂ (z t i) (z t j)) =
      ∑ k ∈ Finset.univ.erase i, ((a i k : ℝ) : ℂ) * (delayedPairGram z τ k i t -
        starRingEnd ℂ (delayedPairGram z τ k i t)) * pairGram z i j t := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconj : inner ℂ (z t i) (z (t - τ) k) =
        starRingEnd ℂ (delayedPairGram z τ k i t) := by
      rw [delayedPairGram_def, inner_conj_symm]
    rw [map_sub, hconj, Complex.conj_conj]; simp only [delayedPairGram_def, pairGram_def]; ring
  have hk1j : ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) *
      ((inner ℂ (z t j) (z (t - τ) k) - inner ℂ (z (t - τ) k) (z t j)) *
        inner ℂ (z t i) (z t j)) =
      ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) *
        (starRingEnd ℂ (delayedPairGram z τ k j t) -
          delayedPairGram z τ k j t) * pairGram z i j t := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconj : inner ℂ (z t j) (z (t - τ) k) =
        starRingEnd ℂ (delayedPairGram z τ k j t) := by
      rw [delayedPairGram_def, inner_conj_symm]
    rw [hconj]; simp only [delayedPairGram_def, pairGram_def]; ring
  rw [hk0i, hk0j, hk1i, hk1j, ← hfree]; ring

private lemma norm_lhsRHS_le_generalOpDelayConst (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 0 < N)
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (hκ₀ : 0 ≤ κ₀)
    {z zτ : Ensemble d N} (hz : ∀ k : Fin N, ‖z k‖ = 1) (hzτ : ∀ k : Fin N, ‖zτ k‖ = 1)
    (i : Fin N) :
    ‖lhsRHS κ₀ κ₁ a Ω z zτ i‖ ≤ generalOpDelayConst κ₀ κ₁ a Ω := by
  rw [lhsRHS_apply]
  have h1 : ‖(Ω i).toEuclideanLin (z i)‖ ≤
      ((Finset.univ.sup
        (fun m : Fin N ↦ ‖(Ω m).toEuclideanLin.toContinuousLinearMap‖₊) : ℝ≥0) : ℝ) := by
    calc
      ‖(Ω i).toEuclideanLin.toContinuousLinearMap (z i)‖
          ≤ ‖(Ω i).toEuclideanLin.toContinuousLinearMap‖ * ‖z i‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ = ‖(Ω i).toEuclideanLin.toContinuousLinearMap‖ := by rw [hz i, mul_one]
      _ ≤ _ := NNReal.coe_le_coe.mpr
            (Finset.le_sup (f := fun m : Fin N ↦ ‖(Ω m).toEuclideanLin.toContinuousLinearMap‖₊)
              (Finset.mem_univ i))
  have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.cast_sub hN,
      Nat.cast_one]
  have hsum_bound : ∀ f : Fin N → HS d, (∀ k ∈ Finset.univ.erase i, ‖f k‖ ≤ 2) →
      ∀ c : ℝ, 0 ≤ c →
      ‖((c / (N : ℝ) : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase i, ((a i k : ℝ) : ℂ) • f k‖ ≤
        2 * Matrix.entryMaxNorm (Matrix.of a) * (((N : ℝ) - 1) / (N : ℝ)) * c := by
    intro f hf c hc
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hc (Nat.cast_nonneg N))]
    have hsum : ‖∑ k ∈ Finset.univ.erase i, ((a i k : ℝ) : ℂ) • f k‖ ≤
        ((N : ℝ) - 1) * (Matrix.entryMaxNorm (Matrix.of a) * 2) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ k ∈ Finset.univ.erase i, ‖((a i k : ℝ) : ℂ) • f k‖
            ≤ ∑ _k ∈ Finset.univ.erase i, Matrix.entryMaxNorm (Matrix.of a) * 2 := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ha i k)]
              exact mul_le_mul ((abs_of_nonneg (ha i k)).symm.trans_le
                (Matrix.abs_entry_le_entryMaxNorm (Matrix.of a) i k)) (hf k hk) (norm_nonneg _)
                (Matrix.entryMaxNorm_nonneg (Matrix.of a))
        _ = ((N : ℝ) - 1) * (Matrix.entryMaxNorm (Matrix.of a) * 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
    calc
      (c / (N : ℝ)) * ‖∑ k ∈ Finset.univ.erase i, ((a i k : ℝ) : ℂ) • f k‖
          ≤ (c / (N : ℝ)) * (((N : ℝ) - 1) * (Matrix.entryMaxNorm (Matrix.of a) * 2)) :=
            mul_le_mul_of_nonneg_left hsum (div_nonneg hc (Nat.cast_nonneg N))
      _ = 2 * Matrix.entryMaxNorm (Matrix.of a) * (((N : ℝ) - 1) / (N : ℝ)) * c := by ring
  have h2 := hsum_bound (fun k ↦ inner ℂ (z i) (z i) • zτ k - inner ℂ (zτ k) (z i) • z i)
    (fun k _ ↦ by
      have ha1 : ‖inner ℂ (z i) (z i) • zτ k‖ ≤ 1 := by
        rw [norm_smul, hzτ k, mul_one]
        exact (norm_inner_le_norm (z i) (z i)).trans (by rw [hz i, mul_one])
      have ha2 : ‖inner ℂ (zτ k) (z i) • z i‖ ≤ 1 := by
        rw [norm_smul, hz i, mul_one]
        exact (norm_inner_le_norm (zτ k) (z i)).trans (by rw [hzτ k, hz i, mul_one])
      linarith [norm_sub_le (inner ℂ (z i) (z i) • zτ k) (inner ℂ (zτ k) (z i) • z i)])
    κ₀ hκ₀
  have h3_abs := hsum_bound (fun k ↦ (inner ℂ (z i) (zτ k) - inner ℂ (zτ k) (z i)) • z i)
    (fun k _ ↦ by
      rw [norm_smul, hz i, mul_one]
      have ha1 : ‖inner ℂ (z i) (zτ k)‖ ≤ 1 :=
        (norm_inner_le_norm (z i) (zτ k)).trans (by rw [hz i, hzτ k, mul_one])
      have ha2 : ‖inner ℂ (zτ k) (z i)‖ ≤ 1 :=
        (norm_inner_le_norm (zτ k) (z i)).trans (by rw [hzτ k, hz i, mul_one])
      linarith [norm_sub_le (inner ℂ (z i) (zτ k)) (inner ℂ (zτ k) (z i))])
    |κ₁| (abs_nonneg κ₁)
  have h3 : ‖((κ₁ / (N : ℝ) : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase i,
      ((a i k : ℝ) : ℂ) • ((inner ℂ (z i) (zτ k) - inner ℂ (zτ k) (z i)) • z i)‖ ≤
      2 * Matrix.entryMaxNorm (Matrix.of a) * (((N : ℝ) - 1) / (N : ℝ)) * |κ₁| := by
    have hnorm_eq :
        ‖((κ₁ / (N : ℝ) : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase i,
          ((a i k : ℝ) : ℂ) • ((inner ℂ (z i) (zτ k) - inner ℂ (zτ k) (z i)) • z i)‖ =
        ‖((|κ₁| / (N : ℝ) : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase i,
          ((a i k : ℝ) : ℂ) • ((inner ℂ (z i) (zτ k) - inner ℂ (zτ k) (z i)) • z i)‖ := by
      simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_abs]
    exact hnorm_eq ▸ h3_abs
  have hadd1 := norm_add_le ((Ω i).toEuclideanLin (z i))
    (((κ₀ / (N : ℝ) : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase i,
      ((a i k : ℝ) : ℂ) • (inner ℂ (z i) (z i) • zτ k - inner ℂ (zτ k) (z i) • z i))
  have hadd2 := norm_add_le
    ((Ω i).toEuclideanLin (z i) +
      ((κ₀ / (N : ℝ) : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase i,
        ((a i k : ℝ) : ℂ) • (inner ℂ (z i) (z i) • zτ k - inner ℂ (zτ k) (z i) • z i))
    (((κ₁ / (N : ℝ) : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase i,
      ((a i k : ℝ) : ℂ) • (inner ℂ (z i) (zτ k) - inner ℂ (zτ k) (z i)) • z i)
  have heq_const :
      ((Finset.univ.sup
        (fun m : Fin N ↦ ‖(Ω m).toEuclideanLin.toContinuousLinearMap‖₊) : ℝ≥0) : ℝ) +
      2 * Matrix.entryMaxNorm (Matrix.of a) * (((N : ℝ) - 1) / (N : ℝ)) * κ₀ +
      2 * Matrix.entryMaxNorm (Matrix.of a) * (((N : ℝ) - 1) / (N : ℝ)) * |κ₁| =
      generalOpDelayConst κ₀ κ₁ a Ω := by
    rw [generalOpDelayConst_def]; ring
  exact (hadd2.trans (add_le_add (hadd1.trans (add_le_add h1 h2)) h3)).trans_eq heq_const

/-- Particle displacement bound `‖z v i - z u i‖ ≤ (v - u) * generalOpDelayConst κ₀ κ₁ a Ω`
along a global solution to the general delayed LHS system for `0 ≤ u ≤ v`. -/
lemma norm_sub_le_mul_generalOpDelayConst (κ₀ κ₁ : ℝ) {d N : ℕ}
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z)
    (i : Fin N) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ‖z v i - z u i‖ ≤ (v - u) * generalOpDelayConst κ₀ κ₁ a Ω := by
  have hN : 0 < N := Fin.pos i
  have hcont_z : ContinuousOn (fun s ↦ z s i) (Set.Ici (-τ)) :=
    ((isGlobalLHSSol_iff κ₀ κ₁ a Ω φ τ z).mp hz).2.1 i
  have hderiv_z := ((isGlobalLHSSol_iff κ₀ κ₁ a Ω φ τ z).mp hz).2.2 i
  have hbound_pos : ∀ u' v' : ℝ, 0 < u' → u' ≤ v' →
      ‖z v' i - z u' i‖ ≤ generalOpDelayConst κ₀ κ₁ a Ω * (v' - u') := fun u' v' hu' huv' ↦
    norm_image_sub_le_of_norm_deriv_right_le_segment
      (hcont_z.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith))))
      (fun s hs ↦ (hderiv_z s (hu'.trans_le hs.1)).hasDerivWithinAt)
      (fun s hs ↦ norm_lhsRHS_le_generalOpDelayConst κ₀ κ₁ hN a ha Ω hκ₀
        (fun k ↦ norm_eq_one_of_ge_neg_tau κ₀ κ₁ a Ω hΩ φ τ hτ hφ hz k
          (by linarith [hu'.trans_le hs.1]))
        (fun k ↦ norm_eq_one_of_ge_neg_tau κ₀ κ₁ a Ω hΩ φ τ hτ hφ hz k
          (by linarith [hu'.trans_le hs.1])) i)
      v' (right_mem_Icc.mpr huv')
  rcases hu.eq_or_lt with rfl | hu_pos
  · rcases huv.eq_or_lt with rfl | hv_pos
    · simp
    · have hev : ∀ᶠ δ in 𝓝[>] 0,
          ‖z v i - z δ i‖ ≤ generalOpDelayConst κ₀ κ₁ a Ω * (v - δ) := by
        filter_upwards [Ioo_mem_nhdsGT hv_pos] with δ hδ
        exact hbound_pos δ v hδ.1 hδ.2.le
      have htend_lhs : Tendsto (fun δ ↦ ‖z v i - z δ i‖) (𝓝[>] 0) (𝓝 ‖z v i - z 0 i‖) :=
        (continuousWithinAt_const.sub
          ((hcont_z.mono (Set.Ici_subset_Ici.mpr (neg_nonpos.mpr hτ))) 0
            self_mem_Ici)).norm.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have htend_rhs : Tendsto (fun δ ↦ generalOpDelayConst κ₀ κ₁ a Ω * (v - δ)) (𝓝[>] 0)
          (𝓝 (generalOpDelayConst κ₀ κ₁ a Ω * (v - 0))) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto 0)
      exact (le_of_tendsto_of_tendsto htend_lhs htend_rhs hev).trans_eq (mul_comm _ _)
  · exact (hbound_pos u v hu_pos huv).trans_eq (mul_comm _ _)

/-- Operator-norm delay-deficit bound: along a global solution to the general delayed LHS system,
`‖pairDeficit z i j t - delayedPairDeficit z τ i j t‖ ≤ τ * generalOpDelayConst κ₀ κ₁ a Ω` for
all `t ≥ τ`. -/
theorem general_norm_pairDeficit_sub_delayed_le_op (κ₀ κ₁ : ℝ) {d N : ℕ}
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z)
    (i j : Fin N) {t : ℝ} (ht : τ ≤ t) :
    ‖pairDeficit z i j t - delayedPairDeficit z τ i j t‖ ≤
      τ * generalOpDelayConst κ₀ κ₁ a Ω := by
  have hzj : ‖z t j‖ = 1 :=
    norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a Ω hΩ φ τ hτ hφ hz j t (hτ.trans ht)
  have hdiff : pairDeficit z i j t - delayedPairDeficit z τ i j t =
      -inner ℂ (z t i - z (t - τ) i) (z t j) := by
    rw [pairDeficit_def, delayedPairDeficit_def, inner_sub_left]; ring
  calc
    ‖pairDeficit z i j t - delayedPairDeficit z τ i j t‖
        = ‖inner ℂ (z t i - z (t - τ) i) (z t j)‖ := by rw [hdiff, norm_neg]
    _ ≤ ‖z t i - z (t - τ) i‖ * ‖z t j‖ := norm_inner_le_norm _ _
    _ = ‖z t i - z (t - τ) i‖ := by rw [hzj, mul_one]
    _ ≤ (t - (t - τ)) * generalOpDelayConst κ₀ κ₁ a Ω :=
        norm_sub_le_mul_generalOpDelayConst κ₀ κ₁ a ha Ω hΩ φ τ hτ hκ₀ hφ hz i
          (sub_nonneg.mpr ht) (sub_le_self t hτ)
    _ = τ * generalOpDelayConst κ₀ κ₁ a Ω := by ring

/-- Dimension-corrected entrywise delay-deficit bound:
`‖pairDeficit z i j t - delayedPairDeficit z τ i j t‖ ≤ τ * generalEntryDelayConst κ₀ κ₁ a Ω`
for all `t ≥ τ`. -/
theorem general_norm_pairDeficit_sub_delayed_le_entry (κ₀ κ₁ : ℝ) {d N : ℕ}
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z)
    (i j : Fin N) {t : ℝ} (ht : τ ≤ t) :
    ‖pairDeficit z i j t - delayedPairDeficit z τ i j t‖ ≤
      τ * generalEntryDelayConst κ₀ κ₁ a Ω :=
  (general_norm_pairDeficit_sub_delayed_le_op κ₀ κ₁ a ha Ω hΩ φ τ hτ hκ₀ hφ hz i j ht).trans
    (mul_le_mul_of_nonneg_left (generalOpDelayConst_le_generalEntryDelayConst κ₀ κ₁ a Ω) hτ)

/-! ### 3. Pairwise Deficit Dynamics (`Lemma L4.8`) and General Practical Aggregation
(`Theorem T4.2`) -/

private lemma hasDerivAt_norm_sq_complex {w : ℝ → ℂ} {w' : ℂ} {t : ℝ} (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ ‖w s‖ ^ 2) (2 * (w' * starRingEnd ℂ (w t)).re) t := by
  have hre : HasDerivAt (fun s ↦ (w s).re) w'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw
  have him : HasDerivAt (fun s ↦ (w s).im) w'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw
  have hfun : (fun s ↦ ‖w s‖ ^ 2) = fun s ↦ (w s).re ^ 2 + (w s).im ^ 2 :=
    funext fun s ↦ by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hfun]
  refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- Exact derivative of `‖pairDeficit z i j s‖ ^ 2` along a delayed LHS solution for `t > 0`. -/
theorem general_norm_sq_pairDeficit_hasDerivAt (κ₀ κ₁ : ℝ) {d N : ℕ}
    (a : Fin N → Fin N → ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z)
    (i j : Fin N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ‖pairDeficit z i j s‖ ^ 2)
      (-2 * (pairDeficit z j i t * inner ℂ ((Ω i - Ω j).toEuclideanLin (z t i)) (z t j)).re -
       (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
         ((a i k + a j k - a i k * starRingEnd ℂ (delayedPairDeficit z τ k i t) -
             a j k * delayedPairDeficit z τ k j t) *
           ((‖pairDeficit z i j t‖ ^ 2 : ℝ) : ℂ) +
           (a i k - a j k) * (starRingEnd ℂ (delayedPairDeficit z τ k i t) -
             delayedPairDeficit z τ k j t) * pairDeficit z j i t).re +
       (2 * κ₀ / (N : ℝ)) *
         ((a i i + a j j - a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t) -
             a j j * delayedPairDeficit z τ j j t) *
           ((‖pairDeficit z i j t‖ ^ 2 : ℝ) : ℂ) +
           (a j j * delayedPairDeficit z τ j j t - a i i * delayedPairDeficit z τ i j t +
             a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t) -
             a j j * starRingEnd ℂ (delayedPairDeficit z τ j i t)) *
           pairDeficit z j i t).re +
       (4 * κ₁ / (N : ℝ)) * ∑ k : Fin N,
         (a i k * (delayedPairDeficit z τ k i t).im -
           a j k * (delayedPairDeficit z τ k j t).im) * (pairDeficit z i j t).im -
       (4 * κ₁ / (N : ℝ)) *
         (a i i * (delayedPairDeficit z τ i i t).im -
           a j j * (delayedPairDeficit z τ j j t).im) * (pairDeficit z i j t).im) t := by
  have hgram := general_pairGram_hasDerivAt κ₀ κ₁ a Ω hΩ φ τ hτ hφ hz i j ht
  refine (hasDerivAt_norm_sq_complex ((hasDerivAt_const t (1 : ℂ)).sub hgram)).congr_deriv ?_
  set Lij := pairDeficit z i j t
  set Lji := pairDeficit z j i t
  have hconjL : starRingEnd ℂ Lij = Lji := by
    dsimp only [Lij, Lji]
    rw [pairDeficit_def, pairDeficit_def, map_sub, map_one, inner_conj_symm]
  have hLsq : Lij * Lji = ((‖Lij‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hconjL, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hGij : pairGram z i j t = 1 - Lij := by
    dsimp only [Lij]; rw [pairDeficit_def, pairGram_def]; ring
  have hGτ : ∀ p q : Fin N, delayedPairGram z τ p q t = 1 - delayedPairDeficit z τ p q t :=
    fun p q ↦ by rw [delayedPairDeficit_def, delayedPairGram_def]; ring
  simp only [Pi.sub_apply, zero_sub]
  have hLij_eq : 1 - pairGram z i j t = Lij := rfl
  rw [hLij_eq, hconjL]
  have hk0_sum :
      (∑ k ∈ Finset.univ.erase i, ((a i k : ℝ) : ℂ) * (delayedPairGram z τ k j t -
        starRingEnd ℂ (delayedPairGram z τ k i t) * pairGram z i j t) +
       ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) *
        (starRingEnd ℂ (delayedPairGram z τ k i t) -
          delayedPairGram z τ k j t * pairGram z i j t)) * Lji =
      (∑ k : Fin N,
        ((a i k + a j k - a i k * starRingEnd ℂ (delayedPairDeficit z τ k i t) -
            a j k * delayedPairDeficit z τ k j t) * ((‖Lij‖ ^ 2 : ℝ) : ℂ) +
          (a i k - a j k) * (starRingEnd ℂ (delayedPairDeficit z τ k i t) -
            delayedPairDeficit z τ k j t) * Lji)) -
      ((a i i + a j j - a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t) -
          a j j * delayedPairDeficit z τ j j t) * ((‖Lij‖ ^ 2 : ℝ) : ℂ) +
        (a j j * delayedPairDeficit z τ j j t - a i i * delayedPairDeficit z τ i j t +
          a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t) -
          a j j * starRingEnd ℂ (delayedPairDeficit z τ j i t)) * Lji) := by
    let fi : Fin N → ℂ := fun k ↦ ((a i k : ℝ) : ℂ) * (delayedPairGram z τ k j t -
      starRingEnd ℂ (delayedPairGram z τ k i t) * pairGram z i j t)
    let fj : Fin N → ℂ := fun k ↦ ((a j k : ℝ) : ℂ) *
      (starRingEnd ℂ (delayedPairGram z τ k i t) -
        delayedPairGram z τ k j t * pairGram z i j t)
    have hi_eq := eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ fi (Finset.mem_univ i))
    have hj_eq := eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ fj (Finset.mem_univ j))
    change (∑ k ∈ Finset.univ.erase i, fi k + ∑ k ∈ Finset.univ.erase j, fj k) * Lji = _
    rw [hi_eq, hj_eq, show (∑ k : Fin N, fi k - fi i + (∑ k : Fin N, fj k - fj j)) * Lji =
      (∑ k : Fin N, fi k + ∑ k : Fin N, fj k) * Lji - (fi i + fj j) * Lji by ring]
    congr 1
    · rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [fi, fj]; rw [hGij, hGτ k j, hGτ k i]; simp only [map_sub, map_one]
      calc
        ((a i k : ℂ) * ((1 - delayedPairDeficit z τ k j t) -
            (1 - starRingEnd ℂ (delayedPairDeficit z τ k i t)) * (1 - Lij)) +
         (a j k : ℂ) * ((1 - starRingEnd ℂ (delayedPairDeficit z τ k i t)) -
            (1 - delayedPairDeficit z τ k j t) * (1 - Lij))) * Lji
            = (a i k + a j k - a i k * starRingEnd ℂ (delayedPairDeficit z τ k i t) -
                a j k * delayedPairDeficit z τ k j t) * (Lij * Lji) +
              (a i k - a j k) * (starRingEnd ℂ (delayedPairDeficit z τ k i t) -
                delayedPairDeficit z τ k j t) * Lji := by ring
        _ = _ := by rw [hLsq]
    · dsimp [fi, fj]; rw [hGij, hGτ i j, hGτ i i, hGτ j i, hGτ j j]; simp only [map_sub, map_one]
      calc
        ((a i i : ℂ) * ((1 - delayedPairDeficit z τ i j t) -
            (1 - starRingEnd ℂ (delayedPairDeficit z τ i i t)) * (1 - Lij)) +
         (a j j : ℂ) * ((1 - starRingEnd ℂ (delayedPairDeficit z τ j i t)) -
            (1 - delayedPairDeficit z τ j j t) * (1 - Lij))) * Lji
            = (a i i + a j j - a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t) -
                a j j * delayedPairDeficit z τ j j t) * (Lij * Lji) +
              (a j j * delayedPairDeficit z τ j j t - a i i * delayedPairDeficit z τ i j t +
                a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t) -
                a j j * starRingEnd ℂ (delayedPairDeficit z τ j i t)) * Lji := by ring
        _ = _ := by rw [hLsq]
  have hk1_re : ∀ r : ℝ,
      (((2 : ℂ) * Complex.I * (r : ℂ)) * pairGram z i j t * Lji).re = 2 * r * Lij.im := by
    intro r
    have hprod : ((2 : ℂ) * Complex.I * (r : ℂ)) * pairGram z i j t * Lji =
        (2 : ℂ) * Complex.I * (r : ℂ) * (Lji - ((‖Lij‖ ^ 2 : ℝ) : ℂ)) := by
      rw [hGij]
      calc
        (2 : ℂ) * Complex.I * (r : ℂ) * (1 - Lij) * Lji
            = (2 : ℂ) * Complex.I * (r : ℂ) * (Lji - Lij * Lji) := by ring
        _ = _ := by rw [hLsq]
    rw [hprod, ← hconjL]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hk1_diff : ∀ p q : Fin N, delayedPairGram z τ p q t -
      starRingEnd ℂ (delayedPairGram z τ p q t) =
      -((2 : ℂ) * Complex.I * ((delayedPairDeficit z τ p q t).im : ℂ)) := by
    intro p q
    rw [hGτ p q, map_sub, map_one]
    have hsub : 1 - delayedPairDeficit z τ p q t -
        (1 - starRingEnd ℂ (delayedPairDeficit z τ p q t)) =
        -(delayedPairDeficit z τ p q t - starRingEnd ℂ (delayedPairDeficit z τ p q t)) := by ring
    rw [hsub, Complex.sub_conj]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hk1_sum :
      (((κ₁ / (N : ℝ) : ℝ) : ℂ) *
        (∑ k ∈ Finset.univ.erase i, ((a i k : ℝ) : ℂ) * (delayedPairGram z τ k i t -
          starRingEnd ℂ (delayedPairGram z τ k i t)) * pairGram z i j t +
         ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) *
          (starRingEnd ℂ (delayedPairGram z τ k j t) -
            delayedPairGram z τ k j t) * pairGram z i j t) * Lji).re =
      -(2 * κ₁ / (N : ℝ)) * ∑ k : Fin N,
        (a i k * (delayedPairDeficit z τ k i t).im -
          a j k * (delayedPairDeficit z τ k j t).im) * Lij.im +
      (2 * κ₁ / (N : ℝ)) *
        (a i i * (delayedPairDeficit z τ i i t).im -
          a j j * (delayedPairDeficit z τ j j t).im) * Lij.im := by
    let gi : Fin N → ℂ := fun k ↦ ((a i k : ℝ) : ℂ) * (delayedPairGram z τ k i t -
      starRingEnd ℂ (delayedPairGram z τ k i t)) * pairGram z i j t
    let gj : Fin N → ℂ := fun k ↦ ((a j k : ℝ) : ℂ) *
      (starRingEnd ℂ (delayedPairGram z τ k j t) -
        delayedPairGram z τ k j t) * pairGram z i j t
    have hi_eq := eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ gi (Finset.mem_univ i))
    have hj_eq := eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ gj (Finset.mem_univ j))
    change (((κ₁ / (N : ℝ) : ℝ) : ℂ) *
      (∑ k ∈ Finset.univ.erase i, gi k + ∑ k ∈ Finset.univ.erase j, gj k) * Lji).re = _
    rw [hi_eq, hj_eq]
    have hterm_re : ∀ p q : Fin N,
        ((gi p + gj q) * Lji).re =
        -2 * (a i p * (delayedPairDeficit z τ p i t).im -
          a j q * (delayedPairDeficit z τ q j t).im) * Lij.im := by
      intro p q; dsimp [gi, gj]
      have h2 : starRingEnd ℂ (delayedPairGram z τ q j t) - delayedPairGram z τ q j t =
          (2 : ℂ) * Complex.I * ((delayedPairDeficit z τ q j t).im : ℂ) := by
        calc _ = -(delayedPairGram z τ q j t -
            starRingEnd ℂ (delayedPairGram z τ q j t)) := by ring
          _ = _ := by rw [hk1_diff q j, neg_neg]
      rw [hk1_diff p i, h2]
      have hsplit : (((a i p : ℝ) : ℂ) *
            -((2 : ℂ) * Complex.I * ((delayedPairDeficit z τ p i t).im : ℂ)) * pairGram z i j t +
           ((a j q : ℝ) : ℂ) *
            ((2 : ℂ) * Complex.I * ((delayedPairDeficit z τ q j t).im : ℂ)) * pairGram z i j t) *
            Lji =
          -((2 : ℂ) * Complex.I *
            (((a i p * (delayedPairDeficit z τ p i t).im : ℝ) : ℂ)) * pairGram z i j t * Lji) +
          ((2 : ℂ) * Complex.I *
            (((a j q * (delayedPairDeficit z τ q j t).im : ℝ) : ℂ)) * pairGram z i j t * Lji) := by
        simp only [Complex.ofReal_mul]; ring
      rw [hsplit, Complex.add_re, Complex.neg_re,
        hk1_re (a i p * (delayedPairDeficit z τ p i t).im),
        hk1_re (a j q * (delayedPairDeficit z τ q j t).im)]
      ring
    have hsum_re : ((∑ k : Fin N, gi k + ∑ k : Fin N, gj k) * Lji).re =
        -2 * ∑ k : Fin N, (a i k * (delayedPairDeficit z τ k i t).im -
          a j k * (delayedPairDeficit z τ k j t).im) * Lij.im := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [hterm_re k k]; ring
    have hscal : ∀ w : ℂ, (((κ₁ / (N : ℝ) : ℝ) : ℂ) * w).re = (κ₁ / (N : ℝ)) * w.re :=
      fun w ↦ by simp [Complex.mul_re]
    rw [show ((κ₁ / (N : ℝ) : ℝ) : ℂ) * (∑ k : Fin N, gi k - gi i + (∑ k : Fin N, gj k - gj j)) *
        Lji = ((κ₁ / (N : ℝ) : ℝ) : ℂ) *
        ((∑ k : Fin N, gi k + ∑ k : Fin N, gj k) * Lji - (gi i + gj j) * Lji) by ring,
      hscal, Complex.sub_re, hsum_re, hterm_re i j]
    ring
  have hscal0 : ∀ w : ℂ, (((κ₀ / (N : ℝ) : ℝ) : ℂ) * w).re = (κ₀ / (N : ℝ)) * w.re :=
    fun w ↦ by simp [Complex.mul_re]
  have hmain_split :
      -(inner ℂ ((Ω i - Ω j).toEuclideanLin (z t i)) (z t j) +
        ((κ₀ / (N : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.univ.erase i, ((a i k : ℝ) : ℂ) *
            (delayedPairGram z τ k j t -
              starRingEnd ℂ (delayedPairGram z τ k i t) * pairGram z i j t) +
        ((κ₀ / (N : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) *
            (starRingEnd ℂ (delayedPairGram z τ k i t) -
              delayedPairGram z τ k j t * pairGram z i j t) +
        ((κ₁ / (N : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.univ.erase i, ((a i k : ℝ) : ℂ) *
            (delayedPairGram z τ k i t -
              starRingEnd ℂ (delayedPairGram z τ k i t)) * pairGram z i j t +
        ((κ₁ / (N : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) *
            (starRingEnd ℂ (delayedPairGram z τ k j t) -
              delayedPairGram z τ k j t) * pairGram z i j t) * Lji =
      -(Lji * inner ℂ ((Ω i - Ω j).toEuclideanLin (z t i)) (z t j)) -
      ((κ₀ / (N : ℝ) : ℝ) : ℂ) *
        ((∑ k ∈ Finset.univ.erase i, ((a i k : ℝ) : ℂ) *
            (delayedPairGram z τ k j t -
              starRingEnd ℂ (delayedPairGram z τ k i t) * pairGram z i j t) +
          ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) *
            (starRingEnd ℂ (delayedPairGram z τ k i t) -
              delayedPairGram z τ k j t * pairGram z i j t)) * Lji) -
      ((κ₁ / (N : ℝ) : ℝ) : ℂ) *
        (∑ k ∈ Finset.univ.erase i, ((a i k : ℝ) : ℂ) *
            (delayedPairGram z τ k i t -
              starRingEnd ℂ (delayedPairGram z τ k i t)) * pairGram z i j t +
          ∑ k ∈ Finset.univ.erase j, ((a j k : ℝ) : ℂ) *
            (starRingEnd ℂ (delayedPairGram z τ k j t) -
              delayedPairGram z τ k j t) * pairGram z i j t) * Lji := by ring
  rw [hmain_split, Complex.sub_re, Complex.sub_re, Complex.neg_re, hscal0, hk0_sum, Complex.sub_re,
    Complex.re_sum, hk1_sum]
  ring

/-- Diagonal `κ₀` delay-deficit error bound for pairwise squared-deficit estimates. -/
lemma pairDeficit_hk0_diag_le {d N : ℕ} (a : Fin N → Fin N → ℝ)
    {i j : Fin N} (hai : 0 ≤ a i i) (haj : 0 ≤ a j j) (κ₀ C τ : ℝ) (hκ₀ : 0 ≤ κ₀)
    (z : ℝ → Ensemble d N) (t : ℝ)
    (hij : ‖pairDeficit z i j t - delayedPairDeficit z τ i j t‖ ≤ τ * C)
    (hji : ‖pairDeficit z j i t - delayedPairDeficit z τ j i t‖ ≤ τ * C)
    (hii : ‖delayedPairDeficit z τ i i t‖ ≤ τ * C)
    (hjj : ‖delayedPairDeficit z τ j j t‖ ≤ τ * C) :
    (2 * κ₀ / (N : ℝ)) *
      ((a i i + a j j - a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t) -
          a j j * delayedPairDeficit z τ j j t) *
        ((‖pairDeficit z i j t‖ ^ 2 : ℝ) : ℂ) +
        (a j j * delayedPairDeficit z τ j j t - a i i * delayedPairDeficit z τ i j t +
          a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t) -
          a j j * starRingEnd ℂ (delayedPairDeficit z τ j i t)) *
        pairDeficit z j i t).re ≤
    (2 * C * κ₀ * τ / (N : ℝ)) * (a i i + a j j) * ‖pairDeficit z i j t‖ +
    (2 * C * κ₀ * τ / (N : ℝ)) * (a i i + a j j) *
      (‖pairDeficit z i j t‖ ^ 2 + ‖pairDeficit z i j t‖) := by
  set Lij := pairDeficit z i j t
  set Lji := pairDeficit z j i t
  have hconjL : starRingEnd ℂ Lij = Lji := by
    dsimp only [Lij, Lji]; rw [pairDeficit_def, pairDeficit_def, map_sub, map_one, inner_conj_symm]
  have hnorm_ji : ‖Lji‖ = ‖Lij‖ := by rw [← hconjL, Complex.norm_conj]
  have hLsq : ((‖Lij‖ ^ 2 : ℝ) : ℂ) = Lij * Lji := by
    rw [← hconjL, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsplit :
      (a i i + a j j - a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t) -
          a j j * delayedPairDeficit z τ j j t) * ((‖Lij‖ ^ 2 : ℝ) : ℂ) +
        (a j j * delayedPairDeficit z τ j j t - a i i * delayedPairDeficit z τ i j t +
          a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t) -
          a j j * starRingEnd ℂ (delayedPairDeficit z τ j i t)) * Lji =
      (a i i : ℂ) * (Lij - delayedPairDeficit z τ i j t) * Lji +
      (a j j : ℂ) * (Lij - starRingEnd ℂ (delayedPairDeficit z τ j i t)) * Lji -
      (a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t) +
        a j j * delayedPairDeficit z τ j j t) * ((‖Lij‖ ^ 2 : ℝ) : ℂ) +
      (a j j * delayedPairDeficit z τ j j t +
        a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t)) * Lji := by rw [hLsq]; ring
  have hb1 : ((a i i : ℂ) * (Lij - delayedPairDeficit z τ i j t) * Lji).re ≤
      a i i * (τ * C) * ‖Lij‖ :=
    (Complex.re_le_norm _).trans (by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hai, hnorm_ji]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hij hai) (norm_nonneg _))
  have hb2 : ((a j j : ℂ) * (Lij - starRingEnd ℂ (delayedPairDeficit z τ j i t)) * Lji).re ≤
      a j j * (τ * C) * ‖Lij‖ := by
    have hcd : Lij - starRingEnd ℂ (delayedPairDeficit z τ j i t) =
        starRingEnd ℂ (Lji - delayedPairDeficit z τ j i t) := by
      rw [map_sub, ← hconjL, starRingEnd_self_apply]
    exact (Complex.re_le_norm _).trans (by
      rw [hcd, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg haj, Complex.norm_conj,
        hnorm_ji]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hji haj) (norm_nonneg _))
  have hb3 : -((a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t) +
      a j j * delayedPairDeficit z τ j j t) * ((‖Lij‖ ^ 2 : ℝ) : ℂ)).re ≤
      (a i i + a j j) * (τ * C) * ‖Lij‖ ^ 2 := by
    have hre : ((a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t) +
        a j j * delayedPairDeficit z τ j j t) * ((‖Lij‖ ^ 2 : ℝ) : ℂ)).re =
        (a i i * (delayedPairDeficit z τ i i t).re +
          a j j * (delayedPairDeficit z τ j j t).re) * ‖Lij‖ ^ 2 := by
      simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, mul_zero]
      ring
    rw [hre]
    have h1 : -(a i i * (delayedPairDeficit z τ i i t).re) ≤ a i i * (τ * C) := by
      have h := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hii)
      nlinarith
    have h2 : -(a j j * (delayedPairDeficit z τ j j t).re) ≤ a j j * (τ * C) := by
      have h := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hjj)
      nlinarith
    nlinarith [sq_nonneg ‖Lij‖]
  have hb4 : ((a j j * delayedPairDeficit z τ j j t +
      a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t)) * Lji).re ≤
      (a i i + a j j) * (τ * C) * ‖Lij‖ :=
    (Complex.re_le_norm _).trans (by
      rw [norm_mul, hnorm_ji]
      refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg haj,
        Real.norm_of_nonneg hai, Complex.norm_conj]
      linarith [mul_le_mul_of_nonneg_left hjj haj, mul_le_mul_of_nonneg_left hii hai])
  have hinner :
      ((a i i + a j j - a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t) -
          a j j * delayedPairDeficit z τ j j t) * ((‖Lij‖ ^ 2 : ℝ) : ℂ) +
        (a j j * delayedPairDeficit z τ j j t - a i i * delayedPairDeficit z τ i j t +
          a i i * starRingEnd ℂ (delayedPairDeficit z τ i i t) -
          a j j * starRingEnd ℂ (delayedPairDeficit z τ j i t)) * Lji).re ≤
      (a i i + a j j) * (τ * C) * ‖Lij‖ +
      (a i i + a j j) * (τ * C) * (‖Lij‖ ^ 2 + ‖Lij‖) := by
    rw [hsplit, Complex.add_re, Complex.sub_re, Complex.add_re]; linarith
  exact (mul_le_mul_of_nonneg_left hinner
    (div_nonneg (mul_nonneg zero_le_two hκ₀) (Nat.cast_nonneg N))).trans_eq (by ring)

/-- Diagonal `κ₁` delay-deficit error bound for pairwise squared-deficit estimates. -/
lemma pairDeficit_hk1_diag_le {d N : ℕ} (a : Fin N → Fin N → ℝ)
    {i j : Fin N} (hai : 0 ≤ a i i) (haj : 0 ≤ a j j) (κ₁ C τ : ℝ) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (z : ℝ → Ensemble d N) (t : ℝ)
    (hii : ‖delayedPairDeficit z τ i i t‖ ≤ τ * C)
    (hjj : ‖delayedPairDeficit z τ j j t‖ ≤ τ * C) :
    -(4 * κ₁ / (N : ℝ)) *
      (a i i * (delayedPairDeficit z τ i i t).im -
        a j j * (delayedPairDeficit z τ j j t).im) * (pairDeficit z i j t).im ≤
    (4 * C * |κ₁| * τ / (N : ℝ)) * (a i i + a j j) * ‖pairDeficit z i j t‖ := by
  set Lij := pairDeficit z i j t
  have him_d : |a i i * (delayedPairDeficit z τ i i t).im -
      a j j * (delayedPairDeficit z τ j j t).im| ≤ (a i i + a j j) * (τ * C) :=
    (abs_sub _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg hai, abs_of_nonneg haj]
      linarith [mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hii) hai,
        mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hjj) haj])
  calc
    -(4 * κ₁ / (N : ℝ)) *
        (a i i * (delayedPairDeficit z τ i i t).im -
          a j j * (delayedPairDeficit z τ j j t).im) * Lij.im
        ≤ |-(4 * κ₁ / (N : ℝ)) *
            (a i i * (delayedPairDeficit z τ i i t).im -
              a j j * (delayedPairDeficit z τ j j t).im) * Lij.im| := le_abs_self _
    _ = (4 * |κ₁| / (N : ℝ)) *
          |a i i * (delayedPairDeficit z τ i i t).im -
            a j j * (delayedPairDeficit z τ j j t).im| * |Lij.im| := by
          simp only [abs_mul, abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4),
            Nat.abs_cast]
    _ ≤ (4 * |κ₁| / (N : ℝ)) * ((a i i + a j j) * (τ * C)) * ‖Lij‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left him_d
            (div_nonneg (mul_nonneg (by positivity) (abs_nonneg κ₁)) (Nat.cast_nonneg N)))
            (Complex.abs_im_le_norm Lij) (abs_nonneg _)
            (mul_nonneg (div_nonneg (mul_nonneg (by positivity) (abs_nonneg κ₁))
              (Nat.cast_nonneg N)) (mul_nonneg (add_nonneg hai haj) (mul_nonneg hτ hC)))
    _ = (4 * C * |κ₁| * τ / (N : ℝ)) * (a i i + a j j) * ‖Lij‖ := by ring

/-- Nonnegativity of the operator-norm delay constant `generalOpDelayConst κ₀ κ₁ a Ω`
for `0 ≤ κ₀` and `N > 0`. -/
lemma generalOpDelayConst_nonneg (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 0 < N)
    (a : Fin N → Fin N → ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (hκ₀ : 0 ≤ κ₀) :
    0 ≤ generalOpDelayConst κ₀ κ₁ a Ω := by
  rw [generalOpDelayConst_def]
  exact add_nonneg (NNReal.coe_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
    (Matrix.entryMaxNorm_nonneg (Matrix.of a))) (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hN))
    (Nat.cast_nonneg N))) (add_nonneg hκ₀ (abs_nonneg κ₁)))

end Papers.arxiv_2101_03451
