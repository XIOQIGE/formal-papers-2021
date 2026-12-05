module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Bakharev, A. Enin, Yu. Petrova, N.
   Rastegaev, "Impact of dissipation ratio on vanishing viscosity solutions of the Riemann
   problem for chemical flooding model", arXiv:2111.15001, https://arxiv.org/abs/2111.15001,
   DOI: https://doi.org/10.1142/S0219891623500121. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15001.SeparatrixProperties

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shooting Existence, Uniqueness, Monotonicity, and Continuity (`\label{lm:existence_kappa}`--5)

Formalizes the shooting construction and Lemmas 2--5 (`05-Proof.tex`, `arXiv:2111.15001v1`)
on `(0, ∞) × (v_min, v_max)` for arbitrary `0 ≤ c⁺ < c_* < c⁻ ≤ 1` and both systems
`SystemKind.nonEq` and `SystemKind.diff`:

1. **Lemma 2 (`lemma2_exists_kappa`)**: for `v ∈ (v_min, v_max)`,
   IVT on `sStable - sUnstable` between `lower_barrier_separation` and `upper_barrier_separation`
   yields `κ > 0` with `HasSaddleConnection ... κ v`.
2. **Automatic endpoint turning-point lemmas**: any saddle connection at `v < v_tan(c⁺)` forces a
   negative `f_c(s₁(c⁺, v), c_neg)` on `(c⁺, c⁻)` (and symmetrically positive `f_c(s₂(c⁻, v),
   c_pos)` when `v < v_tan(c⁻)`), ensuring Proposition 2 C applies unconditionally for all
   `0 ≤ c⁺ < c_* < c⁻ ≤ 1`.
3. **Lemma 3 (`lemma3_unique_kappa`) & `kappaOfV`**: uniqueness of
   `κ(v)` via opposite separatrix monotonicity near `u⁻₂(v)` and `u⁺₁(v)` plus `prop1_E`.
4. **Lemma 4 (`lemma4_strictAntiOn_kappaOfV`) & Lemma 5
   (`lemma5_continuousOn_kappaOfV`)**: strict antitonicity and continuity of `v ↦ kappaOfV ... v`
   on `(v_min, v_max)`.

## Main declarations

* `Papers.arxiv_2111_15001.lemma2_exists_kappa`: existence of `κ > 0` for `v ∈ (v_min, v_max)`.
* `Papers.arxiv_2111_15001.exists_partialC_neg_at_sLower_of_hasSaddleConnection`,
  `exists_partialC_pos_at_sUpper_of_hasSaddleConnection`: turning-point witnesses from connections.
* `Papers.arxiv_2111_15001.lemma3_unique_kappa`, `kappaOfV`, `kappaOfV_spec`:
  uniqueness of `κ(v)` and canonical shooting map.
* `Papers.arxiv_2111_15001.lemma4_strictAntiOn_kappaOfV`, `lemma5_continuousOn_kappaOfV`:
  strict antitonicity and continuity of `kappaOfV` on `(v_min, v_max)`.

## Source correspondence

* `05-Proof.tex` lines 57--216 (`\label{lm:existence_kappa}`, and Lemma 5 on continuity).
-/

open Filter Metric Set Topology

noncomputable section

namespace Papers.arxiv_2111_15001

section Helpers

private lemma hasDerivAt_sSlice' {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ f (x, c)) (partialS f s c) s := by
  have hcd : ContDiffOn ℝ 2 (fun x ↦ f (x, c)) (Icc 0 1) :=
    hf.1.comp ((contDiffOn_id : ContDiffOn ℝ 2 id (Icc (0 : ℝ) 1)).prodMk contDiffOn_const)
      fun _ hx ↦ ⟨hx, hc⟩
  rw [partialS_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  exact ((hcd.differentiableOn (by decide) s (Ioo_subset_Icc_self hs)).differentiableAt
    (Icc_mem_nhds hs.1 hs.2)).hasDerivAt

private lemma hasDerivAt_cSlice' {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ f (s, y)) (partialC f s c) c := by
  have hcd : ContDiffOn ℝ 2 (fun y ↦ f (s, y)) (Icc 0 1) :=
    hf.1.comp (contDiffOn_const.prodMk (contDiffOn_id : ContDiffOn ℝ 2 id (Icc (0 : ℝ) 1)))
      fun _ hy ↦ ⟨hs, hy⟩
  rw [partialC_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hc.1 hc.2)]
  exact ((hcd.differentiableOn (by decide) c (Ioo_subset_Icc_self hc)).differentiableAt
    (Icc_mem_nhds hc.1 hc.2)).hasDerivAt

private lemma exists_crossing_up_diff {S₁ S₂ S₁' S₂' : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (hd₁ : ∀ c ∈ Ioo a₀ b₀, HasDerivAt S₁ (S₁' c) c)
    (hd₂ : ∀ c ∈ Ioo a₀ b₀, HasDerivAt S₂ (S₂' c) c)
    (hcont₁ : ContinuousOn S₁ (Icc a₀ b₀)) (hcont₂ : ContinuousOn S₂ (Icc a₀ b₀))
    (ha : S₁ a₀ < S₂ a₀) (hb : S₂ b₀ < S₁ b₀) :
    ∃ x ∈ Ioo a₀ b₀, S₁ x = S₂ x ∧ S₂' x ≤ S₁' x := by
  let g : ℝ → ℝ := fun c ↦ S₁ c - S₂ c
  have hg_cont : ContinuousOn g (Icc a₀ b₀) := hcont₁.sub hcont₂
  let E : Set ℝ := Icc a₀ b₀ ∩ g ⁻¹' Ici 0
  have hE_bdd : BddBelow E := bddBelow_Icc.mono inter_subset_left
  let x := sInf E
  have hx_mem : x ∈ E := (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
    ⟨b₀, right_mem_Icc.mpr hab.le, sub_nonneg.mpr hb.le⟩ hE_bdd
  have ha_lt : a₀ < x := lt_of_le_of_ne hx_mem.1.1 fun h ↦ by
    have h0 : 0 ≤ g x := hx_mem.2
    rw [← h] at h0
    exact (sub_neg.mpr ha).not_ge h0
  have hx_lt : x < b₀ := lt_of_le_of_ne hx_mem.1.2 fun h ↦ by
    have hb_mem : x = b₀ := h
    have hlt_before : ∀ c ∈ Ico a₀ b₀, g c < 0 := fun c hc ↦
      lt_of_not_ge fun hge ↦ (hb_mem ▸ hc.2).not_ge (csInf_le hE_bdd ⟨Ico_subset_Icc_self hc, hge⟩)
    have hb_eq : g b₀ = 0 := by
      have : x ∈ E := hx_mem
      have h0 : 0 ≤ g b₀ := hb_mem ▸ this.2
      exact le_antisymm (le_of_not_gt fun hgt ↦ by
        obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hab.le hg_cont ⟨(sub_neg.mpr ha).le, hgt.le⟩
        exact (hlt_before y ⟨hy.1, lt_of_le_of_ne hy.2 fun hyb ↦ by
          rw [hyb] at hy0; exact hgt.ne' hy0⟩).ne hy0) h0
    dsimp only [g] at hb_eq; exact hb.ne' (sub_eq_zero.mp hb_eq)
  have hx_Ioo : x ∈ Ioo a₀ b₀ := ⟨ha_lt, hx_lt⟩
  have hlt_before : ∀ c ∈ Ico a₀ x, g c < 0 := fun c hc ↦
    lt_of_not_ge fun hge ↦ hc.2.not_ge (csInf_le hE_bdd ⟨⟨hc.1, hc.2.le.trans hx_mem.1.2⟩, hge⟩)
  have hgx0 : g x = 0 := le_antisymm (le_of_not_gt fun hgt ↦ by
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc ha_lt.le
      (hg_cont.mono (Icc_subset_Icc_right hx_lt.le)) ⟨(sub_neg.mpr ha).le, hgt.le⟩
    exact (hlt_before y ⟨hy.1, lt_of_le_of_ne hy.2 fun hyx ↦
      (hyx ▸ hy0).not_gt hgt⟩).ne hy0) hx_mem.2
  have hg_der : HasDerivAt g (S₁' x - S₂' x) x := (hd₁ x hx_Ioo).sub (hd₂ x hx_Ioo)
  have hge0 : 0 ≤ S₁' x - S₂' x := by
    refine ge_of_tendsto hg_der.tendsto_slope_zero_left ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr ha_lt)] with t ht
    rw [smul_eq_mul, hgx0, sub_zero]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le)
      (hlt_before (x + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
  exact ⟨x, hx_Ioo, sub_eq_zero.mp hgx0, sub_nonneg.mp hge0⟩

private lemma chord_bounds {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1) :
    let d₁ := adsorptionChordSlope a cMinus cPlus
    cPlus < cMinus ∧ 0 < d₁ ∧ cPlus ∈ Icc (0 : ℝ) 1 ∧ cMinus ∈ Icc (0 : ℝ) 1 ∧
      1 / (1 + d₁) < vMin f d₁ ∧ vMin f d₁ < vMax f d₁ cPlus cMinus ∧
      vMax f d₁ cPlus cMinus ≤ min (vTan f d₁ cPlus) (vTan f d₁ cMinus) := by
  have hcPM := hcP_lt.trans hcM_gt
  have hd1 := (adsorption_chord_inequalities ha hcP0 hcPM hcM1).1
  have hcP : cPlus ∈ Icc (0 : ℝ) 1 := ⟨hcP0, hcPM.le.trans hcM1⟩
  have hcM : cMinus ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hcPM.le, hcM1⟩
  have hvm := (vMin_and_cStar_spec hf hd1).2.2.1
  have hvM := vMax_spec hf hd1 hcP hcM hcP_lt hcM_gt
  exact ⟨hcPM, hd1, hcP, hcM, hvm, hvM.1, hvM.2.1⟩

end Helpers

section ExistenceAndTurningPoints

variable (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
  {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)

public section

/-- **Lemma 2**: for every wave speed `v ∈ (v_min, v_max)`
and boundary concentrations `0 ≤ c⁺ < c_* < c⁻ ≤ 1`, there exists `κ > 0` admitting a
saddle-to-saddle connecting orbit in `Ω`. -/
theorem lemma2_exists_kappa {cPlus cMinus v : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hv : v ∈ Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) :
    ∃ κ > 0, HasSaddleConnection sys hf ha hA cMinus cPlus κ v := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  obtain ⟨hcPM, _, _, _, hvm_gt1, _, hvM_le⟩ :=
    chord_bounds hf ha hcP0 hcP_lt hcM_gt hcM1
  have hv_gt1 : 1 / (1 + d₁) < v := hvm_gt1.trans hv.1
  have hv_lt_end : v < min (vTan f d₁ cPlus) (vTan f d₁ cMinus) := hv.2.trans_le hvM_le
  have hv_pos : 0 < v := lt_trans (by positivity) hv_gt1
  have hv_ltP : v < vTan f d₁ cPlus := hv_lt_end.trans_le (min_le_left _ _)
  have hv_ltM : v < vTan f d₁ cMinus := hv_lt_end.trans_le (min_le_right _ _)
  set c₀ := (cPlus + cMinus) / 2
  have hc₀ : c₀ ∈ Ioo cPlus cMinus := ⟨by dsimp [c₀]; linarith, by dsimp [c₀]; linarith⟩
  let Δ : ℝ → ℝ := fun κ ↦
    sStable sys hf ha hA cMinus cPlus κ v c₀ - sUnstable sys hf ha hA cMinus cPlus κ v c₀
  obtain ⟨κ_lo, hκ_lo_pos, hlow⟩ :=
    lower_barrier_separation sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv
  obtain ⟨c₁, hc₁, κ_hi, hκ_hi_pos, hupp⟩ :=
    upper_barrier_separation sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 (Ioo_subset_Ioc_self hv)
  set κ_a := min (κ_lo / 2) (κ_hi + 1)
  set κ_b := max (κ_hi + 1) (κ_a + 1)
  have hκ_a_pos : 0 < κ_a := lt_min (half_pos hκ_lo_pos) (by linarith)
  have hκ_ab : κ_a ≤ κ_b := (min_le_right _ _).trans (le_max_left _ _)
  have hκ_a_mem : κ_a ∈ Ioo 0 κ_lo :=
    ⟨hκ_a_pos, (min_le_left _ _).trans_lt (half_lt_self hκ_lo_pos)⟩
  have hκ_hi_lt_b : κ_hi < κ_b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hΔ_a : Δ κ_a < 0 := by
    have hlt := hlow hκ_a_mem hc₀ hc₀
      ((tendsto_sUnstable_cMinus sys hf ha hA hcP0 hcPM hcM1 hκ_a_pos hv_gt1 hv_ltM).congr'
        (Eventually.mono (Ioo_mem_nhdsLT hcPM) fun c hc ↦
          (sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_a_pos hv_gt1 hv_ltM hc₀ hc).symm))
      ((tendsto_sStable_cPlus sys hf ha hA hcP0 hcPM hcM1 hκ_a_pos hv_pos hv_ltP).congr'
        (Eventually.mono (Ioo_mem_nhdsGT hcPM) fun c hc ↦
          (sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_a_pos hv_pos hv_ltP hc₀ hc).symm))
      c₀ hc₀
    rw [orbitS_self sys hf ha hA hcP0 hcM1 κ_a v _ hc₀,
      orbitS_self sys hf ha hA hcP0 hcM1 κ_a v _ hc₀] at hlt
    exact sub_neg.mpr hlt
  have hΔ_b : 0 < Δ κ_b := by
    have hκ_b_pos : 0 < κ_b := hκ_hi_pos.trans hκ_hi_lt_b
    have hsep := hupp hκ_hi_lt_b hc₀
      (fun c hc ↦ by
        rw [sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_b_pos hv_gt1 hv_ltM hc₀ hc]
        exact sUnstable_lt_one sys hf ha hA hcP0 hcPM hcM1 hκ_b_pos hv_gt1 hv_ltM c hc)
      (fun c hc ↦ by
        rw [sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_b_pos hv_pos hv_ltP hc₀ hc]
        exact sStable_pos sys hf ha hA hcP0 hcPM hcM1 hκ_b_pos hv_pos hv_ltP c hc)
    have hlt₁ : sUnstable sys hf ha hA cMinus cPlus κ_b v c₁ <
        sStable sys hf ha hA cMinus cPlus κ_b v c₁ := by
      simpa only [sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_b_pos hv_gt1 hv_ltM hc₀ hc₁,
        sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_b_pos hv_pos hv_ltP hc₀ hc₁] using
        hsep.2.2
    have hord := orbitS_strictMono_init sys hf ha hA cMinus cPlus κ_b v hlt₁ c₁ c₀
    rw [sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_b_pos hv_gt1 hv_ltM hc₁ hc₀,
      sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_b_pos hv_pos hv_ltP hc₁ hc₀] at hord
    exact sub_pos.mpr hord
  have hΔ_cont : ContinuousOn Δ (Icc κ_a κ_b) := by
    have hpair : ContinuousOn (fun κ : ℝ ↦ (κ, v)) (Icc κ_a κ_b) :=
      continuousOn_id.prodMk continuousOn_const
    have hcS := (continuousOn_sStable_param sys hf ha hA hcP0 hcPM hcM1 hc₀).comp hpair
      fun κ hκ ↦ ⟨hκ_a_pos.trans_le hκ.1, hv_gt1.le, hv_ltP⟩
    have hcU := (continuousOn_sUnstable_param sys hf ha hA hcP0 hcPM hcM1 hc₀).comp hpair
      fun κ hκ ↦ ⟨hκ_a_pos.trans_le hκ.1, hv_gt1, hv_ltM⟩
    exact hcS.sub hcU
  obtain ⟨κ, hκ_mem, hΔ0⟩ := intermediate_value_Icc hκ_ab hΔ_cont ⟨hΔ_a.le, hΔ_b.le⟩
  exact ⟨κ, hκ_a_pos.trans_le hκ_mem.1,
    (hasSaddleConnection_iff_sStable_eq_sUnstable sys hf ha hA hcP0 hcPM hcM1
      (hκ_a_pos.trans_le hκ_mem.1) hv_gt1 hv_lt_end hc₀).mpr (sub_eq_zero.mp hΔ0)⟩

/-- If `v < vTan c⁺` admits a saddle connection, then `partialC f (sLower c⁺ v) c_neg < 0`
for some `c_neg ∈ (c⁺, c⁻)` (automatic turning-point witness needed for Proposition 2 C). -/
theorem exists_partialC_neg_at_sLower_of_hasSaddleConnection {cPlus cMinus κ v : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hv_ge : 1 / (1 + adsorptionChordSlope a cMinus cPlus) ≤ v)
    (hv_ltP : v < vTan f (adsorptionChordSlope a cMinus cPlus) cPlus)
    (hv_leM : v ≤ vTan f (adsorptionChordSlope a cMinus cPlus) cMinus)
    (hconn : HasSaddleConnection sys hf ha hA cMinus cPlus κ v) :
    ∃ c_neg ∈ Ioo cPlus cMinus,
      partialC f (sLower f (adsorptionChordSlope a cMinus cPlus) cPlus v) c_neg < 0 := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  obtain ⟨hcPM, hd1, hcP_m, _, _, _, _⟩ := chord_bounds hf ha hcP0 hcP_lt hcM_gt hcM1
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_ge
  set s₁ := sLower f d₁ cPlus v
  have hLP := sLower_spec hf hd1 hcP_m hv_pos hv_ltP.le
  have hs₁_Ioo : s₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨hLP.1.1, (hLP.2.2.2.2.1 hv_ltP).1.trans (raySlope_unimodal hf hd1 hcP_m).1.2⟩
  rcases eq_or_lt_of_le hcP0 with rfl | hcP_pos
  · exact exists_partialC_neg_of_cPlus_eq_zero hf hcPM hs₁_Ioo
  · by_contra hno; push Not at hno
    obtain ⟨cₛ, hcₛ, hcₛ_neg, hcₛ_pos⟩ := hf.2.2.2.2.2 s₁ hs₁_Ioo
    have hcₛ_le : cₛ ≤ cPlus := by
      by_contra hcP_lt_s; push Not at hcP_lt_s
      let c_mid := (cPlus + min cₛ cMinus) / 2
      have hmin_gt : cPlus < min cₛ cMinus := lt_min hcP_lt_s hcPM
      have hc_mid_om : c_mid ∈ Ioo cPlus cMinus := ⟨by dsimp [c_mid]; linarith,
        by dsimp [c_mid]; linarith [min_le_right cₛ cMinus]⟩
      have hneg := hcₛ_neg c_mid ⟨hcP_pos.trans hc_mid_om.1,
        by dsimp [c_mid]; linarith [min_le_left cₛ cMinus]⟩
      exact (hno c_mid hc_mid_om).not_gt hneg
    have hcSlice_mono : StrictMonoOn (fun c ↦ f (s₁, c)) (Icc cPlus cMinus) :=
      strictMonoOn_of_deriv_pos (convex_Icc cPlus cMinus)
        (hf.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hc ↦
          ⟨Ioo_subset_Icc_self hs₁_Ioo, hcP0.trans hc.1, hc.2.trans hcM1⟩)
        fun c hc ↦ by
          rw [interior_Icc] at hc
          have hc_01 : c ∈ Ioo (0 : ℝ) 1 := ⟨hcP0.trans_lt hc.1, hc.2.trans_le hcM1⟩
          rw [(hasDerivAt_cSlice' hf (Ioo_subset_Icc_self hs₁_Ioo) hc_01).deriv]
          exact hcₛ_pos c ⟨hcₛ_le.trans_lt hc.1, hc_01.2⟩
    have hps_gt : v < partialS f s₁ cPlus := (hLP.2.2.2.2.1 hv_ltP).2
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
      ((continuousOn_partialS_and_partialC hf).1.continuousWithinAt (x := (s₁, cPlus))
        ⟨hs₁_Ioo, ⟨hcP_pos, hcPM.trans_le hcM1⟩⟩) ((partialS f s₁ cPlus - v) / 2)
      (half_pos (sub_pos.mpr hps_gt))
    set η := min (δ / 2) (min ((1 - s₁) / 2) ((cMinus - cPlus) / 2))
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos)
      (lt_min (half_pos (sub_pos.mpr hs₁_Ioo.2)) (half_pos (sub_pos.mpr hcPM)))
    have hη_le : η ≤ δ / 2 := min_le_left _ _
    obtain ⟨s₀, c₀, hconn'⟩ := hasSaddleConnection_iff.mp hconn
    have hP2D := prop2_D sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ hv_ge
      (le_min hv_ltP.le hv_leM) hconn'
    obtain ⟨hc₀, _, hIoo, hPlus, _⟩ := isConnectingOrbit_iff.mp hconn'
    obtain ⟨c, hc_lt, hc_mem⟩ :=
      ((hPlus.eventually (Iio_mem_nhds (by linarith : s₁ < s₁ + η))).and
        (Ioo_mem_nhdsGT (lt_min hcPM (by linarith : cPlus < cPlus + η)))).exists
    have hc_om : c ∈ Ioo cPlus cMinus := ⟨hc_mem.1, hc_mem.2.trans_le (min_le_left _ _)⟩
    set S := orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀
    have hs_gt : s₁ < S c := (hP2D.2.2.2 c hc_om).1
    have hS_01 : S c ∈ Ioo (0 : ℝ) 1 := hIoo c hc_om
    have hS_lt_plus : S c < s₁ + η := hc_lt
    have hc_lt_plus : c < cPlus + η := hc_mem.2.trans_le (min_le_right _ _)
    have hsub_x : Icc s₁ (S c) ⊆ Ioo 0 1 := fun x hx ↦
      ⟨hs₁_Ioo.1.trans_le hx.1, hx.2.trans_lt hS_01.2⟩
    have hc_01 : c ∈ Ioo (0 : ℝ) 1 := ⟨hcP_pos.trans hc_om.1, hc_om.2.trans_le hcM1⟩
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun x ↦ f (x, c) - v * (x + d₁))
      (fun x ↦ partialS f x c - v) hs_gt
      (fun x hx ↦ ((hasDerivAt_sSlice' hf (Ioo_subset_Icc_self hc_01)
        (hsub_x hx)).sub (((hasDerivAt_id x).add_const d₁).const_mul v)).continuousAt
          |>.continuousWithinAt)
      fun x hx ↦ (((hasDerivAt_sSlice' hf (Ioo_subset_Icc_self hc_01)
        (hsub_x (Ioo_subset_Icc_self hx))).sub
        (((hasDerivAt_id x).add_const d₁).const_mul v)).congr_deriv (by simp))
    have hξ_ball := hδ_ball (x := (ξ, c)) ⟨hsub_x (Ioo_subset_Icc_self hξ), hc_01⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      refine ⟨abs_sub_lt_iff.mpr ⟨by linarith [hξ.2], by linarith [hξ.1]⟩,
        abs_sub_lt_iff.mpr ⟨by linarith, by linarith [hc_om.1]⟩⟩)
    rw [Real.dist_eq, abs_lt] at hξ_ball
    have hps_ξ : v < partialS f ξ c := by dsimp only at hξ_ball; linarith [hξ_ball.1]
    have hdiff_s : 0 < (f (S c, c) - v * (S c + d₁)) - (f (s₁, c) - v * (s₁ + d₁)) := by
      have h := (div_pos_iff_of_pos_right (sub_pos.mpr hs_gt)).mp (hξ_eq.symm ▸ sub_pos.mpr hps_ξ)
      exact h
    have hf_s1_gt : v * (s₁ + d₁) < f (s₁, c) := by
      rw [← hLP.2.1]
      exact hcSlice_mono (left_mem_Icc.mpr hcPM.le) (Ioo_subset_Icc_self hc_om) hc_om.1
    have hf_S_lt : f (S c, c) < v * (S c + d₁) :=
      (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ hv_pos (p := (S c, c))
        (Ioo_subset_Icc_self hS_01) hc_om).mp (hP2D.2.1 c hc_om)
    linarith

/-- Symmetric turning-point witness at `u⁻₂(v)`: any saddle connection at `v < vTan c⁻` forces
`0 < partialC f (sUpper c⁻ v) c_pos` for some `c_pos ∈ (c⁺, c⁻)`. -/
theorem exists_partialC_pos_at_sUpper_of_hasSaddleConnection {cPlus cMinus κ v : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ : 0 < κ) (hv_gt : 1 / (1 + adsorptionChordSlope a cMinus cPlus) < v)
    (hv_leP : v ≤ vTan f (adsorptionChordSlope a cMinus cPlus) cPlus)
    (hv_ltM : v < vTan f (adsorptionChordSlope a cMinus cPlus) cMinus)
    (hconn : HasSaddleConnection sys hf ha hA cMinus cPlus κ v) :
    ∃ c_pos ∈ Ioo cPlus cMinus,
      0 < partialC f (sUpper f (adsorptionChordSlope a cMinus cPlus) cMinus v) c_pos := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  obtain ⟨hcPM, hd1, _, hcM_m, _, _, _⟩ := chord_bounds hf ha hcP0 hcP_lt hcM_gt hcM1
  have hv_pos : 0 < v := lt_trans (by positivity) hv_gt
  set s₂ := sUpper f d₁ cMinus v
  have hUM := sUpper_spec hf hd1 hcM_m hv_gt.le hv_ltM.le
  have hs₂_Ioo : s₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨(raySlope_unimodal hf hd1 hcM_m).1.1.trans (hUM.2.2.2.2.2.1 hv_ltM).1, hUM.2.2.2.2.1 hv_gt⟩
  rcases eq_or_lt_of_le hcM1 with rfl | hcM_lt1
  · exact exists_partialC_pos_of_cMinus_eq_one hf hcPM hs₂_Ioo
  · by_contra hno; push Not at hno
    obtain ⟨cₛ, hcₛ, hcₛ_neg, hcₛ_pos⟩ := hf.2.2.2.2.2 s₂ hs₂_Ioo
    have hcM_le : cMinus ≤ cₛ := by
      by_contra hcs_lt; push Not at hcs_lt
      let c_mid := (max cPlus cₛ + cMinus) / 2
      have hmax_lt : max cPlus cₛ < cMinus := max_lt hcPM hcs_lt
      have hc_mid_om : c_mid ∈ Ioo cPlus cMinus :=
        ⟨by dsimp [c_mid]; linarith [le_max_left cPlus cₛ], by dsimp [c_mid]; linarith⟩
      exact (hno c_mid hc_mid_om).not_gt (hcₛ_pos c_mid
        ⟨by dsimp [c_mid]; linarith [le_max_right cPlus cₛ], hc_mid_om.2.trans hcM_lt1⟩)
    have hcSlice_anti : StrictAntiOn (fun c ↦ f (s₂, c)) (Icc cPlus cMinus) :=
      strictAntiOn_of_deriv_neg (convex_Icc cPlus cMinus)
        (hf.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hc ↦
          ⟨Ioo_subset_Icc_self hs₂_Ioo, hcP0.trans hc.1, hc.2.trans hcM1⟩)
        fun c hc ↦ by
          rw [interior_Icc] at hc
          have hc_01 : c ∈ Ioo (0 : ℝ) 1 := ⟨hcP0.trans_lt hc.1, hc.2.trans hcM_lt1⟩
          rw [(hasDerivAt_cSlice' hf (Ioo_subset_Icc_self hs₂_Ioo) hc_01).deriv]
          exact hcₛ_neg c ⟨hc_01.1, hc.2.trans_le hcM_le⟩
    have hps_lt : partialS f s₂ cMinus < v := (hUM.2.2.2.2.2.1 hv_ltM).2
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
      ((continuousOn_partialS_and_partialC hf).1.continuousWithinAt (x := (s₂, cMinus))
        ⟨hs₂_Ioo, ⟨hcP0.trans_lt hcPM, hcM_lt1⟩⟩) ((v - partialS f s₂ cMinus) / 2)
      (half_pos (sub_pos.mpr hps_lt))
    set η := min (δ / 2) (min (s₂ / 2) ((cMinus - cPlus) / 2))
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos)
      (lt_min (half_pos hs₂_Ioo.1) (half_pos (sub_pos.mpr hcPM)))
    have hη_le : η ≤ δ / 2 := min_le_left _ _
    obtain ⟨s₀, c₀, hconn'⟩ := hasSaddleConnection_iff.mp hconn
    have hP2D := prop2_D sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ hv_gt.le
      (le_min hv_leP hv_ltM.le) hconn'
    obtain ⟨hc₀, _, hIoo, _, hMinus⟩ := isConnectingOrbit_iff.mp hconn'
    obtain ⟨c, hc_gt, hc_mem⟩ :=
      ((hMinus.eventually (Ioi_mem_nhds (by linarith : s₂ - η < s₂))).and
        (Ioo_mem_nhdsLT (max_lt hcPM (by linarith : cMinus - η < cMinus)))).exists
    have hc_om : c ∈ Ioo cPlus cMinus := ⟨(le_max_left _ _).trans_lt hc_mem.1, hc_mem.2⟩
    set S := orbitS sys hf ha hA cMinus cPlus κ v s₀ c₀
    have hs_lt : S c < s₂ := (hP2D.2.2.2 c hc_om).2
    have hS_01 : S c ∈ Ioo (0 : ℝ) 1 := hIoo c hc_om
    have hS_gt_sub : s₂ - η < S c := hc_gt
    have hc_gt_sub : cMinus - η < c := (le_max_right _ _).trans_lt hc_mem.1
    have hsub_x : Icc (S c) s₂ ⊆ Ioo 0 1 := fun x hx ↦
      ⟨hS_01.1.trans_le hx.1, hx.2.trans_lt hs₂_Ioo.2⟩
    have hc_01 : c ∈ Ioo (0 : ℝ) 1 := ⟨hcP0.trans_lt hc_om.1, hc_om.2.trans hcM_lt1⟩
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun x ↦ f (x, c) - v * (x + d₁))
      (fun x ↦ partialS f x c - v) hs_lt
      (fun x hx ↦ ((hasDerivAt_sSlice' hf (Ioo_subset_Icc_self hc_01)
        (hsub_x hx)).sub (((hasDerivAt_id x).add_const d₁).const_mul v)).continuousAt
          |>.continuousWithinAt)
      fun x hx ↦ (((hasDerivAt_sSlice' hf (Ioo_subset_Icc_self hc_01)
        (hsub_x (Ioo_subset_Icc_self hx))).sub
        (((hasDerivAt_id x).add_const d₁).const_mul v)).congr_deriv (by simp))
    have hξ_ball := hδ_ball (x := (ξ, c)) ⟨hsub_x (Ioo_subset_Icc_self hξ), hc_01⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      refine ⟨abs_sub_lt_iff.mpr ⟨by linarith [hξ.2], by linarith [hξ.1]⟩,
        abs_sub_lt_iff.mpr ⟨by linarith [hc_om.2], by linarith⟩⟩)
    rw [Real.dist_eq, abs_lt] at hξ_ball
    have hps_ξ : partialS f ξ c < v := by dsimp only at hξ_ball; linarith [hξ_ball.2]
    have hdiff_s : (f (s₂, c) - v * (s₂ + d₁)) - (f (S c, c) - v * (S c + d₁)) < 0 := by
      have hm : (f (s₂, c) - v * (s₂ + d₁)) - (f (S c, c) - v * (S c + d₁)) =
          (partialS f ξ c - v) * (s₂ - S c) := by
        rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hs_lt.ne')]
      nlinarith [sub_pos.mpr hs_lt]
    have hf_s2_gt : v * (s₂ + d₁) < f (s₂, c) := by
      rw [← hUM.2.1]
      exact hcSlice_anti (Ioo_subset_Icc_self hc_om) (right_mem_Icc.mpr hcPM.le) hc_om.2
    have hf_S_lt : f (S c, c) < v * (S c + d₁) :=
      (sSlope_pos_iff sys ha hA hcP0 hcPM hcM1 hκ hv_pos (p := (S c, c))
        (Ioo_subset_Icc_self hS_01) hc_om).mp (hP2D.2.1 c hc_om)
    linarith

end

end ExistenceAndTurningPoints

section UniquenessMonotonicityContinuity

variable (sys : SystemKind) {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
  {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)

private lemma not_sStable_and_sUnstable_same_order {cPlus cMinus κ₁ κ₂ v₁ v₂ : ℝ}
    (hcP0 : 0 ≤ cPlus) (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ₁ : 0 < κ₁) (hκ_le : κ₁ ≤ κ₂)
    (hv₁ : v₁ ∈ Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus))
    (hv₂ : v₂ ∈ Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus))
    (hv_le : v₁ ≤ v₂) (hne : κ₁ < κ₂ ∨ v₁ < v₂)
    (hc₁ : HasSaddleConnection sys hf ha hA cMinus cPlus κ₁ v₁)
    (hc₂ : HasSaddleConnection sys hf ha hA cMinus cPlus κ₂ v₂) : False := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  obtain ⟨hcPM, _, _, _, hvm_gt1, _, hvM_le⟩ := chord_bounds hf ha hcP0 hcP_lt hcM_gt hcM1
  have hv₁_gt1 : 1 / (1 + d₁) < v₁ := hvm_gt1.trans hv₁.1
  have hv₂_gt1 : 1 / (1 + d₁) < v₂ := hvm_gt1.trans hv₂.1
  have hv₁_pos : 0 < v₁ := lt_trans (by positivity) hv₁_gt1
  have hv₂_pos : 0 < v₂ := lt_trans (by positivity) hv₂_gt1
  have hv₁_end : v₁ < min (vTan f d₁ cPlus) (vTan f d₁ cMinus) := hv₁.2.trans_le hvM_le
  have hv₂_end : v₂ < min (vTan f d₁ cPlus) (vTan f d₁ cMinus) := hv₂.2.trans_le hvM_le
  have hv₁_ltP : v₁ < vTan f d₁ cPlus := hv₁_end.trans_le (min_le_left _ _)
  have hv₂_ltP : v₂ < vTan f d₁ cPlus := hv₂_end.trans_le (min_le_left _ _)
  have hv₁_ltM : v₁ < vTan f d₁ cMinus := hv₁_end.trans_le (min_le_right _ _)
  have hv₂_ltM : v₂ < vTan f d₁ cMinus := hv₂_end.trans_le (min_le_right _ _)
  have hκ₂ : 0 < κ₂ := hκ₁.trans_le hκ_le
  have hcP_turn := exists_partialC_neg_at_sLower_of_hasSaddleConnection sys hf ha hA
    hcP0 hcP_lt hcM_gt hcM1 hκ₁ hv₁_gt1.le hv₁_ltP hv₁_ltM.le hc₁
  have hcM_turn := exists_partialC_pos_at_sUpper_of_hasSaddleConnection sys hf ha hA
    hcP0 hcP_lt hcM_gt hcM1 hκ₁ hv₁_gt1 hv₁_ltP.le hv₁_ltM hc₁
  obtain ⟨c_L, hc_L, hmono_L⟩ := prop2_C_sStable_strictMono_param sys hf ha hA hcP0 hcPM hcM1
    hκ₁ hκ_le hv₁_gt1.le hv_le hv₂_ltP hne hcP_turn
  obtain ⟨c_R, hc_R, hanti_R⟩ := prop2_C_sUnstable_strictAnti_param sys hf ha hA hcP0 hcPM hcM1
    hκ₁ hκ_le hv₁_gt1 hv_le hv₂_ltM hne hcM_turn
  set a₀ := (cPlus + min c_L c_R) / 2
  set b₀ := (max c_L c_R + cMinus) / 2
  have ha₀ : a₀ ∈ Ioo cPlus cMinus :=
    ⟨by dsimp [a₀]; linarith [lt_min hc_L.1 hc_R.1],
      by dsimp [a₀]; linarith [(min_le_left c_L c_R).trans_lt hc_L.2]⟩
  have hb₀ : b₀ ∈ Ioo cPlus cMinus :=
    ⟨by dsimp [b₀]; linarith [hc_L.1.trans_le (le_max_left c_L c_R)],
      by dsimp [b₀]; linarith [max_lt hc_L.2 hc_R.2]⟩
  have hab : a₀ < b₀ := by
    dsimp [a₀, b₀]
    linarith [min_le_left c_L c_R, le_max_left c_L c_R, hc_L.1, hc_L.2]
  have ha₀_L : a₀ ∈ Ioo cPlus c_L :=
    ⟨ha₀.1, by dsimp [a₀]; linarith [lt_min hc_L.1 hc_R.1, min_le_left c_L c_R]⟩
  have hb₀_R : b₀ ∈ Ioo c_R cMinus :=
    ⟨by dsimp [b₀]; linarith [max_lt hc_L.2 hc_R.2, le_max_right c_L c_R], hb₀.2⟩
  set c_mid := (cPlus + cMinus) / 2
  have hc_mid : c_mid ∈ Ioo cPlus cMinus :=
    ⟨by dsimp [c_mid]; linarith, by dsimp [c_mid]; linarith⟩
  set S₁ := sStable sys hf ha hA cMinus cPlus κ₁ v₁
  set S₂ := sStable sys hf ha hA cMinus cPlus κ₂ v₂
  have heq₁ : ∀ c ∈ Ioo cPlus cMinus, S₁ c = sUnstable sys hf ha hA cMinus cPlus κ₁ v₁ c :=
    fun c hc ↦ (hasSaddleConnection_iff_sStable_eq_sUnstable sys hf ha hA hcP0 hcPM hcM1 hκ₁
      hv₁_gt1 hv₁_end hc).mp hc₁
  have heq₂ : ∀ c ∈ Ioo cPlus cMinus, S₂ c = sUnstable sys hf ha hA cMinus cPlus κ₂ v₂ c :=
    fun c hc ↦ (hasSaddleConnection_iff_sStable_eq_sUnstable sys hf ha hA hcP0 hcPM hcM1 hκ₂
      hv₂_gt1 hv₂_end hc).mp hc₂
  have hS₁_01 : ∀ c ∈ Ioo cPlus cMinus, S₁ c ∈ Ioo (0 : ℝ) 1 := fun c hc ↦
    ⟨sStable_pos sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv₁_pos hv₁_ltP c hc,
      heq₁ c hc ▸ sUnstable_lt_one sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv₁_gt1 hv₁_ltM c hc⟩
  have hS₂_01 : ∀ c ∈ Ioo cPlus cMinus, S₂ c ∈ Ioo (0 : ℝ) 1 := fun c hc ↦
    ⟨sStable_pos sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂_pos hv₂_ltP c hc,
      heq₂ c hc ▸ sUnstable_lt_one sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂_gt1 hv₂_ltM c hc⟩
  have hS₁_orb : ∀ c ∈ Ioo cPlus cMinus,
      orbitS sys hf ha hA cMinus cPlus κ₁ v₁ (S₁ c_mid) c_mid c = S₁ c :=
    fun c hc ↦ sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv₁_pos hv₁_ltP hc_mid hc
  have hS₂_orb : ∀ c ∈ Ioo cPlus cMinus,
      orbitS sys hf ha hA cMinus cPlus κ₂ v₂ (S₂ c_mid) c_mid c = S₂ c :=
    fun c hc ↦ sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂_pos hv₂_ltP hc_mid hc
  have hconn₁' : IsConnectingOrbit sys hf ha hA cMinus cPlus κ₁ v₁
      (sUpper f d₁ cMinus v₁) (sLower f d₁ cPlus v₁) (S₁ c_mid) c_mid :=
    ⟨hc_mid, hS₁_01 c_mid hc_mid, fun c hc ↦ (hS₁_orb c hc).symm ▸ hS₁_01 c hc,
      (tendsto_sStable_cPlus sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv₁_pos hv₁_ltP).congr'
        (Eventually.mono (Ioo_mem_nhdsGT hcPM) fun c hc ↦ (hS₁_orb c hc).symm),
      (tendsto_sUnstable_cMinus sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv₁_gt1 hv₁_ltM).congr'
        (Eventually.mono (Ioo_mem_nhdsLT hcPM) fun c hc ↦ by
          rw [← heq₁ c hc, hS₁_orb c hc])⟩
  have hS₁_pos : ∀ c ∈ Ioo cPlus cMinus,
      0 < sSlope sys f a A cMinus cPlus κ₁ v₁ (S₁ c, c) := fun c hc ↦ by
    have hp := (prop2_D sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ₁ hv₁_gt1.le
      (le_min hv₁_ltP.le hv₁_ltM.le) hconn₁').2.1 c hc
    rwa [hS₁_orb c hc] at hp
  have hsub : Icc a₀ b₀ ⊆ Ioo cPlus cMinus :=
    fun _ hc ↦ ⟨ha₀.1.trans_le hc.1, hc.2.trans_lt hb₀.2⟩
  have hcont₁ : ContinuousOn S₁ (Icc a₀ b₀) := by
    have harg : ContinuousOn (fun x : ℝ ↦ ((κ₁, v₁), (S₁ c_mid, (c_mid, x)))) (Ioo cPlus cMinus) :=
      continuousOn_const.prodMk
        (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
    exact (((continuousOn_orbitS sys hf ha hA hcP0 hcPM hcM1).comp harg
      fun _ hc ↦ ⟨⟨hκ₁, hv₁_pos⟩, trivial, hc_mid, hc⟩).mono hsub).congr
      fun c hc ↦ (hS₁_orb c (hsub hc)).symm
  have hcont₂ : ContinuousOn S₂ (Icc a₀ b₀) := by
    have harg : ContinuousOn (fun x : ℝ ↦ ((κ₂, v₂), (S₂ c_mid, (c_mid, x)))) (Ioo cPlus cMinus) :=
      continuousOn_const.prodMk
        (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
    exact (((continuousOn_orbitS sys hf ha hA hcP0 hcPM hcM1).comp harg
      fun _ hc ↦ ⟨⟨hκ₂, hv₂_pos⟩, trivial, hc_mid, hc⟩).mono hsub).congr
      fun c hc ↦ (hS₂_orb c (hsub hc)).symm
  have hder₁ : ∀ c ∈ Ioo a₀ b₀,
      HasDerivAt S₁ (sSlope sys f a A cMinus cPlus κ₁ v₁ (S₁ c, c)) c := fun c hc ↦ by
    have hcm := hsub (Ioo_subset_Icc_self hc)
    have hd := hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ₁ hv₁_pos
      (S₁ c_mid) hc_mid hcm (by rw [hS₁_orb c hcm]; exact Ioo_subset_Icc_self (hS₁_01 c hcm))
    rw [hS₁_orb c hcm] at hd
    exact hd.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hc.1 hc.2)
      fun x hx ↦ (hS₁_orb x (hsub (Ioo_subset_Icc_self hx))).symm)
  have hder₂ : ∀ c ∈ Ioo a₀ b₀,
      HasDerivAt S₂ (sSlope sys f a A cMinus cPlus κ₂ v₂ (S₂ c, c)) c := fun c hc ↦ by
    have hcm := hsub (Ioo_subset_Icc_self hc)
    have hd := hasDerivAt_orbitS_of_mem_Icc sys hf ha hA hcP0 hcPM hcM1 hκ₂ hv₂_pos
      (S₂ c_mid) hc_mid hcm (by rw [hS₂_orb c hcm]; exact Ioo_subset_Icc_self (hS₂_01 c hcm))
    rw [hS₂_orb c hcm] at hd
    exact hd.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hc.1 hc.2)
      fun x hx ↦ (hS₂_orb x (hsub (Ioo_subset_Icc_self hx))).symm)
  have hb₀_lt : S₂ b₀ < S₁ b₀ := by
    rw [heq₁ b₀ hb₀, heq₂ b₀ hb₀]; exact hanti_R b₀ hb₀_R
  obtain ⟨cX, hcX, hSeqX, hd_le⟩ := exists_crossing_up_diff hab hder₁ hder₂ hcont₁ hcont₂
    (hmono_L a₀ ha₀_L) hb₀_lt
  have hcX_om : cX ∈ Ioo cPlus cMinus := hsub (Ioo_subset_Icc_self hcX)
  have hsl_lt := prop1_E sys hf ha hA hcP0 hcM1 hκ₁ hκ_le hv₁_pos hv_le hne
    ⟨hS₁_01 cX hcX_om, hcX_om⟩ (hS₁_pos cX hcX_om)
  rw [← hSeqX] at hd_le
  linarith

private lemma delta_continuousOn_v {cPlus cMinus κ c₀ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hc₀ : c₀ ∈ Ioo cPlus cMinus) (hκ : 0 < κ)
    {v_lo v_hi : ℝ}
    (hlo : 1 / (1 + adsorptionChordSlope a cMinus cPlus) < v_lo)
    (hhi : v_hi ≤ min (vTan f (adsorptionChordSlope a cMinus cPlus) cPlus)
      (vTan f (adsorptionChordSlope a cMinus cPlus) cMinus)) :
    ContinuousOn (fun v : ℝ ↦
      sStable sys hf ha hA cMinus cPlus κ v c₀ - sUnstable sys hf ha hA cMinus cPlus κ v c₀)
      (Ioo v_lo v_hi) := by
  have hpair : ContinuousOn (fun v : ℝ ↦ (κ, v)) (Ioo v_lo v_hi) :=
    continuousOn_const.prodMk continuousOn_id
  have hcS := (continuousOn_sStable_param sys hf ha hA hcP0 hcPM hcM1 hc₀).comp hpair
    fun v hv ↦ ⟨hκ, (hlo.trans hv.1).le, (hv.2.trans_le hhi).trans_le (min_le_left _ _)⟩
  have hcU := (continuousOn_sUnstable_param sys hf ha hA hcP0 hcPM hcM1 hc₀).comp hpair
    fun v hv ↦ ⟨hκ, hlo.trans hv.1, (hv.2.trans_le hhi).trans_le (min_le_right _ _)⟩
  exact hcS.sub hcU

private lemma delta_continuousOn_kappa {cPlus cMinus v c₀ κ_a κ_b : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) (hc₀ : c₀ ∈ Ioo cPlus cMinus)
    (hκ_a : 0 < κ_a) (hv_gt1 : 1 / (1 + adsorptionChordSlope a cMinus cPlus) < v)
    (hv_end : v < min (vTan f (adsorptionChordSlope a cMinus cPlus) cPlus)
      (vTan f (adsorptionChordSlope a cMinus cPlus) cMinus)) :
    ContinuousOn (fun κ : ℝ ↦
      sStable sys hf ha hA cMinus cPlus κ v c₀ - sUnstable sys hf ha hA cMinus cPlus κ v c₀)
      (Icc κ_a κ_b) := by
  have hpair : ContinuousOn (fun κ : ℝ ↦ (κ, v)) (Icc κ_a κ_b) :=
    continuousOn_id.prodMk continuousOn_const
  have hcS := (continuousOn_sStable_param sys hf ha hA hcP0 hcPM hcM1 hc₀).comp hpair
    fun κ hκ ↦ ⟨hκ_a.trans_le hκ.1, hv_gt1.le, hv_end.trans_le (min_le_left _ _)⟩
  have hcU := (continuousOn_sUnstable_param sys hf ha hA hcP0 hcPM hcM1 hc₀).comp hpair
    fun κ hκ ↦ ⟨hκ_a.trans_le hκ.1, hv_gt1, hv_end.trans_le (min_le_right _ _)⟩
  exact hcS.sub hcU

public section

/-- **Lemma 3**: for each `v ∈ (vMin, vMax)`, at most one
dissipation ratio `κ > 0` admits a saddle-to-saddle connecting orbit in `Ω`. -/
theorem lemma3_unique_kappa {cPlus cMinus κ₁ κ₂ v : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hv : v ∈ Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus))
    (hc₁ : HasSaddleConnection sys hf ha hA cMinus cPlus κ₁ v)
    (hc₂ : HasSaddleConnection sys hf ha hA cMinus cPlus κ₂ v) : κ₁ = κ₂ := by
  rcases lt_trichotomy κ₁ κ₂ with h | rfl | h
  · exact False.elim (not_sStable_and_sUnstable_same_order sys hf ha hA hcP0 hcP_lt hcM_gt hcM1
      hκ₁ h.le hv hv le_rfl (Or.inl h) hc₁ hc₂)
  · rfl
  · exact False.elim (not_sStable_and_sUnstable_same_order sys hf ha hA hcP0 hcP_lt hcM_gt hcM1
      hκ₂ h.le hv hv le_rfl (Or.inl h) hc₂ hc₁)

/-- Canonical shooting map `v ↦ κ(v)` assigning to each `v ∈ (v_min, v_max)` the unique
dissipation ratio `κ > 0` admitting a saddle-to-saddle connecting orbit in `Ω` (returning `0`
outside the admissible parameter domain). -/
def kappaOfV (cMinus cPlus v : ℝ) : ℝ :=
  if h : 0 ≤ cPlus ∧
      cPlus < cStar f (adsorptionChordSlope a cMinus cPlus) ∧
      cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus ∧
      cMinus ≤ 1 ∧
      v ∈ Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus) then
    (lemma2_exists_kappa sys hf ha hA h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
  else 0

/-- Outside the admissible Type II parameter domain, `kappaOfV` returns `0`. -/
theorem kappaOfV_eq_zero_of_not_mem {cPlus cMinus v : ℝ}
    (hnot : ¬ (0 ≤ cPlus ∧
      cPlus < cStar f (adsorptionChordSlope a cMinus cPlus) ∧
      cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus ∧
      cMinus ≤ 1 ∧
      v ∈ Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus))) :
    kappaOfV sys hf ha hA cMinus cPlus v = 0 := by
  rw [kappaOfV, dite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- Uniqueness, positivity, and saddle-connection characterization of `kappaOfV` on
`v ∈ (vMin, vMax)`. -/
theorem kappaOfV_spec {cPlus cMinus v : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hv : v ∈ Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) :
    0 < kappaOfV sys hf ha hA cMinus cPlus v ∧
      HasSaddleConnection sys hf ha hA cMinus cPlus (kappaOfV sys hf ha hA cMinus cPlus v) v ∧
      ∀ ⦃κ : ℝ⦄, 0 < κ → HasSaddleConnection sys hf ha hA cMinus cPlus κ v →
        κ = kappaOfV sys hf ha hA cMinus cPlus v := by
  have hmem : 0 ≤ cPlus ∧ cPlus < cStar f (adsorptionChordSlope a cMinus cPlus) ∧
      cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus ∧ cMinus ≤ 1 ∧
      v ∈ Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus) :=
    ⟨hcP0, hcP_lt, hcM_gt, hcM1, hv⟩
  have hspec := (lemma2_exists_kappa sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv).choose_spec
  have heq : kappaOfV sys hf ha hA cMinus cPlus v =
      (lemma2_exists_kappa sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv).choose := by
    rw [kappaOfV, dite_eq_left_of_eq_true (eq_true hmem)]
  rw [heq]
  exact ⟨hspec.1, hspec.2, fun κ hκ hconn ↦
    lemma3_unique_kappa sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hκ hspec.1 hv hconn hspec.2⟩

/-- **Lemma 4**: `v ↦ kappaOfV ... v` is strictly decreasing on
`(vMin, vMax)`. -/
theorem lemma4_strictAntiOn_kappaOfV {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1) :
    StrictAntiOn (kappaOfV sys hf ha hA cMinus cPlus)
      (Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) := by
  intro v₁ hv₁ v₂ hv₂ hv12
  obtain ⟨hκ₁, hc₁, _⟩ := kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv₁
  obtain ⟨_, hc₂, _⟩ := kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv₂
  by_contra hle; push Not at hle
  exact not_sStable_and_sUnstable_same_order sys hf ha hA hcP0 hcP_lt hcM_gt hcM1
    hκ₁ hle hv₁ hv₂ hv12.le (Or.inr hv12) hc₁ hc₂

end

private lemma delta_lt_zero_of_lt_kappaOfV {cPlus cMinus v κ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hv : v ∈ Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus))
    (hκ : 0 < κ) (hκ_lt : κ < kappaOfV sys hf ha hA cMinus cPlus v) :
    let c₀ := (cPlus + cMinus) / 2
    sStable sys hf ha hA cMinus cPlus κ v c₀ <
      sUnstable sys hf ha hA cMinus cPlus κ v c₀ := by
  dsimp only
  set d₁ := adsorptionChordSlope a cMinus cPlus
  obtain ⟨hcPM, _, _, _, hvm_gt1, _, hvM_le⟩ := chord_bounds hf ha hcP0 hcP_lt hcM_gt hcM1
  have hv_gt1 : 1 / (1 + d₁) < v := hvm_gt1.trans hv.1
  have hv_end : v < min (vTan f d₁ cPlus) (vTan f d₁ cMinus) := hv.2.trans_le hvM_le
  have hv_pos : 0 < v := lt_trans (by positivity) hv_gt1
  have hv_ltP : v < vTan f d₁ cPlus := hv_end.trans_le (min_le_left _ _)
  have hv_ltM : v < vTan f d₁ cMinus := hv_end.trans_le (min_le_right _ _)
  set c₀ := (cPlus + cMinus) / 2
  have hc₀ : c₀ ∈ Ioo cPlus cMinus := ⟨by dsimp [c₀]; linarith, by dsimp [c₀]; linarith⟩
  let Δ : ℝ → ℝ := fun t ↦
    sStable sys hf ha hA cMinus cPlus t v c₀ - sUnstable sys hf ha hA cMinus cPlus t v c₀
  obtain ⟨κ_lo, hκ_lo_pos, hlow⟩ :=
    lower_barrier_separation sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv
  set κ_a := min (κ_lo / 2) (κ / 2)
  have hκ_a_pos : 0 < κ_a := lt_min (half_pos hκ_lo_pos) (half_pos hκ)
  have hκ_a_lt : κ_a < κ := (min_le_right _ _).trans_lt (half_lt_self hκ)
  have hκ_a_mem : κ_a ∈ Ioo 0 κ_lo :=
    ⟨hκ_a_pos, (min_le_left _ _).trans_lt (half_lt_self hκ_lo_pos)⟩
  have hΔ_a : Δ κ_a < 0 := by
    have hlt := hlow hκ_a_mem hc₀ hc₀
      ((tendsto_sUnstable_cMinus sys hf ha hA hcP0 hcPM hcM1 hκ_a_pos hv_gt1 hv_ltM).congr'
        (Eventually.mono (Ioo_mem_nhdsLT hcPM) fun c hc ↦
          (sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_a_pos hv_gt1 hv_ltM hc₀ hc).symm))
      ((tendsto_sStable_cPlus sys hf ha hA hcP0 hcPM hcM1 hκ_a_pos hv_pos hv_ltP).congr'
        (Eventually.mono (Ioo_mem_nhdsGT hcPM) fun c hc ↦
          (sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_a_pos hv_pos hv_ltP hc₀ hc).symm))
      c₀ hc₀
    rw [orbitS_self sys hf ha hA hcP0 hcM1 κ_a v _ hc₀,
      orbitS_self sys hf ha hA hcP0 hcM1 κ_a v _ hc₀] at hlt
    exact sub_neg.mpr hlt
  by_contra hle; push Not at hle
  obtain ⟨κ', hκ'_mem, hΔ0⟩ := intermediate_value_Icc hκ_a_lt.le
    (delta_continuousOn_kappa sys hf ha hA hcP0 hcPM hcM1 hc₀ hκ_a_pos hv_gt1 hv_end)
    ⟨hΔ_a.le, sub_nonneg.mpr hle⟩
  have hκ'_pos : 0 < κ' := hκ_a_pos.trans_le hκ'_mem.1
  have hconn' := (hasSaddleConnection_iff_sStable_eq_sUnstable sys hf ha hA hcP0 hcPM hcM1
    hκ'_pos hv_gt1 hv_end hc₀).mpr (sub_eq_zero.mp hΔ0)
  have heq := (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv).2.2 hκ'_pos hconn'
  linarith [hκ'_mem.2]

private lemma delta_gt_zero_of_kappaOfV_lt {cPlus cMinus v κ : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1)
    (hv : v ∈ Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
      (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus))
    (hκ_gt : kappaOfV sys hf ha hA cMinus cPlus v < κ) :
    let c₀ := (cPlus + cMinus) / 2
    sUnstable sys hf ha hA cMinus cPlus κ v c₀ <
      sStable sys hf ha hA cMinus cPlus κ v c₀ := by
  dsimp only
  set d₁ := adsorptionChordSlope a cMinus cPlus
  obtain ⟨hcPM, _, _, _, hvm_gt1, _, hvM_le⟩ := chord_bounds hf ha hcP0 hcP_lt hcM_gt hcM1
  have hv_gt1 : 1 / (1 + d₁) < v := hvm_gt1.trans hv.1
  have hv_end : v < min (vTan f d₁ cPlus) (vTan f d₁ cMinus) := hv.2.trans_le hvM_le
  have hv_pos : 0 < v := lt_trans (by positivity) hv_gt1
  have hv_ltP : v < vTan f d₁ cPlus := hv_end.trans_le (min_le_left _ _)
  have hv_ltM : v < vTan f d₁ cMinus := hv_end.trans_le (min_le_right _ _)
  have hκ_pos : 0 < κ := (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv).1.trans hκ_gt
  set c₀ := (cPlus + cMinus) / 2
  have hc₀ : c₀ ∈ Ioo cPlus cMinus := ⟨by dsimp [c₀]; linarith, by dsimp [c₀]; linarith⟩
  let Δ : ℝ → ℝ := fun t ↦
    sStable sys hf ha hA cMinus cPlus t v c₀ - sUnstable sys hf ha hA cMinus cPlus t v c₀
  obtain ⟨c₁, hc₁, κ_hi, hκ_hi_pos, hupp⟩ :=
    upper_barrier_separation sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 (Ioo_subset_Ioc_self hv)
  set κ_b := max (κ_hi + 1) (κ + 1)
  have hκ_lt_b : κ < κ_b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hκ_hi_lt_b : κ_hi < κ_b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hΔ_b : 0 < Δ κ_b := by
    have hκ_b_pos : 0 < κ_b := hκ_hi_pos.trans hκ_hi_lt_b
    have hsep := hupp hκ_hi_lt_b hc₀
      (fun c hc ↦ by
        rw [sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_b_pos hv_gt1 hv_ltM hc₀ hc]
        exact sUnstable_lt_one sys hf ha hA hcP0 hcPM hcM1 hκ_b_pos hv_gt1 hv_ltM c hc)
      (fun c hc ↦ by
        rw [sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_b_pos hv_pos hv_ltP hc₀ hc]
        exact sStable_pos sys hf ha hA hcP0 hcPM hcM1 hκ_b_pos hv_pos hv_ltP c hc)
    have hlt₁ : sUnstable sys hf ha hA cMinus cPlus κ_b v c₁ <
        sStable sys hf ha hA cMinus cPlus κ_b v c₁ := by
      simpa only [sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_b_pos hv_gt1 hv_ltM hc₀ hc₁,
        sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_b_pos hv_pos hv_ltP hc₀ hc₁] using hsep.2.2
    have hord := orbitS_strictMono_init sys hf ha hA cMinus cPlus κ_b v hlt₁ c₁ c₀
    rw [sUnstable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_b_pos hv_gt1 hv_ltM hc₁ hc₀,
      sStable_orbitS sys hf ha hA hcP0 hcPM hcM1 hκ_b_pos hv_pos hv_ltP hc₁ hc₀] at hord
    exact sub_pos.mpr hord
  by_contra hle; push Not at hle
  obtain ⟨κ', hκ'_mem, hΔ0⟩ := intermediate_value_Icc hκ_lt_b.le
    (delta_continuousOn_kappa sys hf ha hA hcP0 hcPM hcM1 hc₀ hκ_pos hv_gt1 hv_end)
    ⟨sub_nonpos.mpr hle, hΔ_b.le⟩
  have hκ'_pos : 0 < κ' := hκ_pos.trans_le hκ'_mem.1
  have hconn' := (hasSaddleConnection_iff_sStable_eq_sUnstable sys hf ha hA hcP0 hcPM hcM1
    hκ'_pos hv_gt1 hv_end hc₀).mpr (sub_eq_zero.mp hΔ0)
  have heq := (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv).2.2 hκ'_pos hconn'
  linarith [hκ'_mem.1]

public section

/-- **Lemma 5 (`05-Proof.tex` lines 211--216)**: `v ↦ kappaOfV ... v` is continuous on
`(vMin, vMax)`. -/
theorem lemma5_continuousOn_kappaOfV {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus)
    (hcP_lt : cPlus < cStar f (adsorptionChordSlope a cMinus cPlus))
    (hcM_gt : cStar f (adsorptionChordSlope a cMinus cPlus) < cMinus) (hcM1 : cMinus ≤ 1) :
    ContinuousOn (kappaOfV sys hf ha hA cMinus cPlus)
      (Ioo (vMin f (adsorptionChordSlope a cMinus cPlus))
        (vMax f (adsorptionChordSlope a cMinus cPlus) cPlus cMinus)) := by
  set d₁ := adsorptionChordSlope a cMinus cPlus
  set vm := vMin f d₁
  set vM := vMax f d₁ cPlus cMinus
  obtain ⟨hcPM, _, _, _, hvm_gt1, _, hvM_le⟩ := chord_bounds hf ha hcP0 hcP_lt hcM_gt hcM1
  set c₀ := (cPlus + cMinus) / 2
  have hc₀ : c₀ ∈ Ioo cPlus cMinus := ⟨by dsimp [c₀]; linarith, by dsimp [c₀]; linarith⟩
  rw [Metric.continuousOn_iff]
  intro v₀ hv₀ ε hε
  obtain ⟨hκ₀_pos, _, _⟩ := kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv₀
  set κ₀ := kappaOfV sys hf ha hA cMinus cPlus v₀
  set ε' := min (ε / 2) (κ₀ / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hκ₀_pos)
  set κ₁ := κ₀ - ε'
  set κ₂ := κ₀ + ε'
  have hκ₁_pos : 0 < κ₁ := by
    have : ε' ≤ κ₀ / 2 := min_le_right _ _
    dsimp [κ₁]; linarith
  have hκ₂_pos : 0 < κ₂ := by dsimp [κ₂]; linarith
  have hκ₁_lt : κ₁ < κ₀ := by dsimp [κ₁]; linarith
  have hκ₀_lt : κ₀ < κ₂ := by dsimp [κ₂]; linarith
  have hlt₀ := delta_lt_zero_of_lt_kappaOfV sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv₀
    hκ₁_pos hκ₁_lt
  have hgt₀ := delta_gt_zero_of_kappaOfV_lt sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv₀ hκ₀_lt
  have hcont₁ := (delta_continuousOn_v sys hf ha hA hcP0 hcPM hcM1 hc₀ hκ₁_pos
    hvm_gt1 hvM_le).continuousWithinAt hv₀
  have hcont₂ := (delta_continuousOn_v sys hf ha hA hcP0 hcPM hcM1 hc₀ hκ₂_pos
    hvm_gt1 hvM_le).continuousWithinAt hv₀
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hcont₁
    (-(sStable sys hf ha hA cMinus cPlus κ₁ v₀ c₀ -
      sUnstable sys hf ha hA cMinus cPlus κ₁ v₀ c₀) / 2) (by linarith)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp hcont₂
    ((sStable sys hf ha hA cMinus cPlus κ₂ v₀ c₀ -
      sUnstable sys hf ha hA cMinus cPlus κ₂ v₀ c₀) / 2) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun v hv hdist ↦ ?_⟩
  have hb₁ := hδ₁ hv (hdist.trans_le (min_le_left _ _))
  have hb₂ := hδ₂ hv (hdist.trans_le (min_le_right _ _))
  rw [Real.dist_eq, abs_lt] at hb₁ hb₂
  have hΔ₁_neg : sStable sys hf ha hA cMinus cPlus κ₁ v c₀ -
      sUnstable sys hf ha hA cMinus cPlus κ₁ v c₀ < 0 := by linarith [hb₁.2]
  have hΔ₂_pos : 0 < sStable sys hf ha hA cMinus cPlus κ₂ v c₀ -
      sUnstable sys hf ha hA cMinus cPlus κ₂ v c₀ := by linarith [hb₂.1]
  have hv_gt1 : 1 / (1 + d₁) < v := hvm_gt1.trans hv.1
  have hv_end : v < min (vTan f d₁ cPlus) (vTan f d₁ cMinus) := hv.2.trans_le hvM_le
  obtain ⟨κ, hκ_mem, hΔ0⟩ := intermediate_value_Icc (hκ₁_lt.trans hκ₀_lt).le
    (delta_continuousOn_kappa sys hf ha hA hcP0 hcPM hcM1 hc₀ hκ₁_pos hv_gt1 hv_end)
    ⟨hΔ₁_neg.le, hΔ₂_pos.le⟩
  have hκ_pos : 0 < κ := hκ₁_pos.trans_le hκ_mem.1
  have hconn := (hasSaddleConnection_iff_sStable_eq_sUnstable sys hf ha hA hcP0 hcPM hcM1
    hκ_pos hv_gt1 hv_end hc₀).mpr (sub_eq_zero.mp hΔ0)
  have heq := (kappaOfV_spec sys hf ha hA hcP0 hcP_lt hcM_gt hcM1 hv).2.2 hκ_pos hconn
  rw [Real.dist_eq, abs_lt, ← heq]
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  exact ⟨by linarith [hκ_mem.1], by linarith [hκ_mem.2]⟩

end

end UniquenessMonotonicityContinuity

end Papers.arxiv_2111_15001

end

