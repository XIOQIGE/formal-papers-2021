module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Dynamics.OmegaLimit
public import Papers.arxiv_2101_05532.PoincareCharts
public import Papers.arxiv_2101_05532.Qualitative
public import Papers.arxiv_2101_05532.SupercriticalBasins
public import Papers.arxiv_2101_05532.SupercriticalFlow
public import Papers.arxiv_2101_05532.SupercriticalSubregions

import Papers.arxiv_2101_05532.ChartStability
import Papers.arxiv_2101_05532.ChartU1Equilibria
import Papers.arxiv_2101_05532.SupercriticalConvergence
import Papers.arxiv_2101_05532.SupercriticalPortrait
import Papers.arxiv_2101_05532.SupercriticalStableManifold
import Papers.arxiv_2101_05532.SupercriticalTraps

/-!
# Explicit $\alpha$-Limit Witnesses in `basinP1Lower`

Constructive witnesses in the lower subregion `basinP1Lower` realizing both `{equatorP3}` and
`{-equatorP1}` as backward (`atBot`) $\omega$-limit sets in the supercritical regime
$k_2 e_T < k_0$ (`arXiv:2101.05532v1`, §6 Remark, lines 740--742).

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.exists_mem_basinP1Lower_omegaLimit_eq_equatorP3`.
* `Papers.arxiv_2101_05532.ReactionRates.exists_mem_basinP1Lower_omegaLimit_eq_neg_equatorP1`.

## Source correspondence

* `openMM1.tex` §6, Remark (lines 740--742): existence of `basinP1Lower` trajectories whose
  $\alpha$-limit sets are `{equatorP3}` and `{-equatorP1}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function Matrix MeasureTheory Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

namespace ReactionRates

/-- Explicit witness in `basinP1Lower` whose backward $\omega$-limit set equals `{equatorP3}`. -/
theorem exists_mem_basinP1Lower_omegaLimit_eq_equatorP3 {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) :
    ∃ X ∈ r.basinP1Lower, Tendsto (r.sphereSol X) atBot (𝓝 equatorP3) ∧
      omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} = {equatorP3} := by
  obtain ⟨_, heT_nn, _, _, _⟩ := isNonneg_iff.mp hr
  obtain ⟨_, δ₃, hδ₃, hattr₃⟩ := (isSphereAsymptoticallyStableOn_def _ _ _).mp
    (isSphereAsymptoticallyStableOn_neg_equatorP3 hr hgen)
  let flipXY : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun Z ↦ Z - (2 * Z 0) • equatorP1 - (2 * Z 1) • equatorP2
  have hflip_cont : Continuous flipXY := by
    have hc (i : Fin 3) : Continuous (fun Z : EuclideanSpace ℝ (Fin 3) ↦ Z i) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
    exact (continuous_id.sub ((continuous_const.mul (hc 0)).smul continuous_const)).sub
      ((continuous_const.mul (hc 1)).smul continuous_const)
  have hflip_P3 : flipXY (-equatorP3) = equatorP3 := by
    ext i; fin_cases i <;> simp [flipXY] <;> ring
  have hlim_neg : Tendsto (fun M : ℝ ↦ liftUpperHemisphere (-M, M)) atTop (𝓝 (-equatorP3)) :=
    tendsto_liftUpperHemisphere_neg_equatorP3_of tendsto_neg_atTop_atBot <|
      (tendsto_const_nhds (x := (-1 : ℝ))).congr'
        (eventually_gt_atTop 0 |>.mono fun M hM ↦ by simp [hM.ne'])
  have hlim_pos : Tendsto (fun M : ℝ ↦ liftUpperHemisphere (M, -M)) atTop (𝓝 equatorP3) := by
    have h1 := (hflip_P3 ▸ hflip_cont.tendsto (-equatorP3)).comp hlim_neg
    refine h1.congr fun M ↦ ?_
    ext i; fin_cases i <;> simp [flipXY] <;> ring
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0 : ℝ)).and (hlim_pos.eventually (ball_mem_nhds equatorP3 hδ₃)))
  obtain ⟨hM_pos, hM_ball⟩ := hM M le_rfl
  let X := liftUpperHemisphere (M, -M)
  have hX1 : X ∈ r.basinP1 := r.tendsto_sphereSol_equatorP1_of_le_eT hr hgen hcap
    (liftUpperHemisphere_mem_upperHemisphere _)
    (by dsimp only [X]; rw [centralProj_liftUpperHemisphere]; linarith)
  have hrev_d : ∀ s : ℝ, HasDerivAt (fun u ↦ r.sphereSol X (-u))
      (-r.sphereField (r.sphereSol X (-s))) s := fun s ↦
    ((r.hasDerivAt_sphereSol X (-s)).scomp s
      (hasDerivAt_id s).fun_neg).congr_deriv (neg_one_smul _ _)
  have hrev_lim := hattr₃ (fun s ↦ r.sphereSol X (-s)) hrev_d
    (by dsimp only [X]; rw [neg_zero, r.sphereSol_zero]
        exact liftUpperHemisphere_mem_poincareSphere (M, -M))
    (by dsimp only [X]; rw [neg_zero, r.sphereSol_zero, ← dist_eq_norm]; exact hM_ball)
  have hbot_lim : Tendsto (r.sphereSol X) atBot (𝓝 equatorP3) :=
    (hrev_lim.comp tendsto_neg_atBot_atTop).congr fun t ↦ by simp
  have hOmega := r.omegaLimit_atBot_eq_singleton_of_tendsto hbot_lim
  obtain ⟨γ₀, hγ₀_sp, hγ₀_d, hγ₀_bot, hγ₀_top, _, _⟩ :=
    r.existsUnique_trajectory_stationaryPt_to_equatorP1 hr hgen hcap
  obtain ⟨hunion, _, _, _, _⟩ := r.basinP1_subregions_partition hr hgen hcap
    (fun t ↦ mem_upperHemisphere_iff.mpr (hγ₀_sp t)) hγ₀_d hγ₀_bot hγ₀_top
  have hnot_range : X ∉ Set.range γ₀ := fun ⟨τ, hτ⟩ ↦ by
    have hγ₀_sol : r.sphereSol (γ₀ τ) = fun s ↦ γ₀ (s + τ) :=
      funext fun s ↦ (r.eq_sphereSol_of_hasDerivAt hγ₀_d s).symm
    have hP0_lim : Tendsto (r.sphereSol X) atBot (𝓝 (liftUpperHemisphere r.stationaryPt)) := by
      rw [← hτ, hγ₀_sol]
      exact hγ₀_bot.comp (tendsto_id.atBot_add tendsto_const_nhds)
    have heq := tendsto_nhds_unique hbot_lim hP0_lim
    linarith [congrArg (fun Z : EuclideanSpace ℝ (Fin 3) ↦ Z 2) heq,
      equatorP3_two, liftUpperHemisphere_two_pos r.stationaryPt]
  have hmem_ul : X ∈ r.basinP1Upper ∪ r.basinP1Lower := hunion ▸ ⟨hX1, hnot_range⟩
  rcases hmem_ul with hup | hlow
  · exfalso
    obtain ⟨hP2, _, _⟩ := r.omegaLimit_atBot_eq_equatorP2_of_mem_basinP1Upper hr hgen hcap hup
    have heq := tendsto_nhds_unique hbot_lim hP2
    have h1 := congrArg (fun Z : EuclideanSpace ℝ (Fin 3) ↦ Z 1) heq
    simp only [equatorP3_one, equatorP2_one] at h1
    linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]
  · exact ⟨X, hlow, hbot_lim, hOmega⟩

/-- Explicit witness in `basinP1Lower` whose backward $\omega$-limit set equals `{-equatorP1}`. -/
theorem exists_mem_basinP1Lower_omegaLimit_eq_neg_equatorP1 {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) :
    ∃ X ∈ r.basinP1Lower, Tendsto (r.sphereSol X) atBot (𝓝 (-equatorP1)) ∧
      omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} = {-equatorP1} := by
  obtain ⟨hk1, hk2, _, _, hs_neg, hc_gt, _, _, hb1_le, hs_id, _⟩ :=
    supercritical_saddle_data hr hgen hcap
  let c₀ : ℝ := (r.eT + r.stationaryPt.2) / 2
  have hc₀_gt : r.eT < c₀ := by dsimp [c₀]; linarith
  have hc₀_lt : c₀ < r.stationaryPt.2 := by dsimp [c₀]; linarith
  let X := liftUpperHemisphere (r.stationaryPt.1, c₀)
  have hX1 : X ∈ r.basinP1 := r.tendsto_sphereSol_equatorP1_of_se hr hgen hcap
    (liftUpperHemisphere_mem_upperHemisphere _) (Or.inl ⟨by
        dsimp only [X]; rw [centralProj_liftUpperHemisphere],
      by dsimp only [X]; rw [centralProj_liftUpperHemisphere]; exact hc₀_gt,
      by dsimp only [X]; rw [centralProj_liftUpperHemisphere]; exact hc₀_lt⟩)
  obtain ⟨hX1_U, _⟩ := mem_basinP1_iff.mp hX1
  let γ := r.sphereSol X
  have hU : ∀ t : ℝ, γ t ∈ upperHemisphere := r.sphereSol_mem_upperHemisphere hX1_U
  have hS : ∀ t : ℝ, γ t ∈ poincareSphere := fun t ↦ (mem_upperHemisphere_iff.mp (hU t)).1
  have h2 : ∀ t : ℝ, 0 < γ t 2 := fun t ↦ (mem_upperHemisphere_iff.mp (hU t)).2
  let y : ℝ → ℝ × ℝ := fun t ↦ centralProj (γ t)
  have hy0 : y 0 = (r.stationaryPt.1, c₀) := by simp [y, γ, r.sphereSol_zero, X]
  have hy_d : ∀ t : ℝ, HasDerivAt y ((γ t 2) • r.field (y t)) t :=
    fun t ↦ centralProj_hasDerivAt_of_upperHemisphere hU (r.hasDerivAt_sphereSol X) t
  have h1d : ∀ t : ℝ, HasDerivAt (fun u ↦ (y u).1)
      (γ t 2 * r.sDot (y t).1 (y t).2) t := fun t ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hy_d t)).congr_deriv
      (by simp [field_apply])
  have hsd0 : 0 < γ 0 2 * r.sDot (y 0).1 (y 0).2 := by
    rw [hy0, hs_id]
    have h1 : 0 < (r.k1 * r.stationaryPt.1 + r.km1) * (c₀ - r.stationaryPt.2) :=
      mul_pos_of_neg_of_neg (by linarith) (sub_neg.mpr hc₀_lt)
    exact mul_pos (h2 0) (by linarith)
  have hsl := ((hasDerivAt_iff_tendsto_slope.mp (h1d 0)).mono_left
    (nhdsWithin_mono 0 fun _ (hx : _ ∈ Iio 0) ↦ ne_of_lt hx)).eventually (Ioi_mem_nhds hsd0)
  have hcd_cont : Continuous (fun t ↦ (y t).2) :=
    continuous_snd.comp (continuous_centralProj_of_upperHemisphere hU
      (continuous_iff_continuousAt.mpr fun t ↦ (r.hasDerivAt_sphereSol X t).continuousAt))
  have hc_g_ev : ∀ᶠ t in 𝓝[<] 0, r.eT < (y t).2 :=
    (hcd_cont.continuousAt.continuousWithinAt (s := Iio 0)).tendsto.eventually
      (Ioi_mem_nhds (by rwa [hy0] : r.eT < (y 0).2))
  have hc_l_ev : ∀ᶠ t in 𝓝[<] 0, (y t).2 < r.stationaryPt.2 :=
    (hcd_cont.continuousAt.continuousWithinAt (s := Iio 0)).tendsto.eventually
      (Iio_mem_nhds (by rwa [hy0] : (y 0).2 < r.stationaryPt.2))
  obtain ⟨t₀, hslope, ht0_neg, hc_g, hc_l⟩ :=
    (hsl.and (eventually_mem_nhdsWithin.and (hc_g_ev.and hc_l_ev))).exists
  have hs_t₀ : (y t₀).1 < r.stationaryPt.1 := by
    rw [slope_def_field, sub_zero, hy0] at hslope
    have hm := mul_neg_of_pos_of_neg hslope (ht0_neg : t₀ < 0)
    rwa [div_mul_cancel₀ _ (ht0_neg : t₀ < 0).ne, sub_lt_zero] at hm
  have htrich := r.sphere_upper_hemisphere_trichotomy hr hgen hcap
  have hmem1 : ∀ t : ℝ, γ t ∈ r.basinP1 := fun t ↦ (r.sphereSol_mem_basinP1_iff hX1_U t).mpr hX1
  have hnot3 : ∀ t : ℝ, γ t ∉ r.basinNegP3 := fun t h3 ↦ disjoint_left.mp htrich.2.2.1 (hmem1 t) h3
  have hnot0 : ∀ t : ℝ, γ t ∉ r.stableManifoldP0 :=
    fun t h0 ↦ disjoint_left.mp htrich.2.1 (hmem1 t) h0
  have hce_le : ∀ t ≤ t₀, r.eT < (y t).2 := fun t ht ↦ by
    by_contra hle; push Not at hle
    obtain ⟨_, hx, hce, _, _, _⟩ := r.tendsto_equatorP1_of_le_eT hr hgen hcap hle
    have hsol_d : ∀ σ ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u ↦ γ (u + t))
        (r.sphereField (γ (σ + t))) (Ici 0) σ := fun σ _ ↦
      (((r.hasDerivAt_sphereSol X (σ + t)).scomp σ
        ((hasDerivAt_id σ).add_const t)).congr_deriv (one_smul _ _)).hasDerivWithinAt
    obtain ⟨T, _, hT_nn, _, hreparam⟩ := r.sphere_eq_lift_reparam_Ici hx
      (by simpa [γ] using (liftUpperHemisphere_centralProj (hS t) (h2 t)).symm) hsol_d
    have hsub := hreparam (t₀ - t) (sub_nonneg.mpr ht)
    rw [sub_add_cancel] at hsub
    have hc_eq := congrArg (fun Z ↦ (centralProj Z).2) hsub
    rw [centralProj_liftUpperHemisphere] at hc_eq
    exact absurd (hc_eq.symm ▸ hce (T (t₀ - t)) (hT_nn (t₀ - t) (sub_nonneg.mpr ht)))
      (not_le_of_gt hc_g)
  have hbox_le : ∀ t ≤ t₀, (y t).1 < r.stationaryPt.1 ∧ (y t).2 < r.stationaryPt.2 := by
    by_contra hnot; push Not at hnot
    obtain ⟨t, ht_le, hbad⟩ := hnot
    let γ_rev : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ ↦ γ (t₀ - σ)
    have hrev_cont : Continuous (fun σ ↦ centralProj (γ_rev σ)) :=
      continuous_centralProj_of_upperHemisphere (fun σ ↦ hU (t₀ - σ))
        (continuous_iff_continuousAt.mpr fun σ ↦
          ((r.hasDerivAt_sphereSol X (t₀ - σ)).scomp σ
            ((hasDerivAt_const σ t₀).sub (hasDerivAt_id σ))).continuousAt)
    let B : Set ℝ := Icc 0 (t₀ - t) ∩ {σ | r.stationaryPt.1 ≤ (centralProj (γ_rev σ)).1 ∨
      r.stationaryPt.2 ≤ (centralProj (γ_rev σ)).2}
    have hB_cl : IsClosed B := isClosed_Icc.inter <|
      (isClosed_le continuous_const (continuous_fst.comp hrev_cont)).union
      (isClosed_le continuous_const (continuous_snd.comp hrev_cont))
    obtain ⟨σ₁, hσ₁B, hσ₁_pos, hlt⟩ := first_hit_closed_Icc hB_cl inter_subset_left
      (fun h ↦ by
        rcases h.2 with h1 | h2'
        · dsimp only [γ_rev] at h1; rw [sub_zero] at h1; linarith [hs_t₀]
        · dsimp only [γ_rev] at h2'; rw [sub_zero] at h2'; linarith [hc_l])
      ⟨t₀ - t, ⟨sub_nonneg.mpr ht_le, le_rfl⟩, by
        simp only [mem_ofPred_eq, γ_rev, sub_sub_cancel]
        by_cases h1 : r.stationaryPt.1 ≤ (y t).1
        · exact Or.inl h1
        · exact Or.inr (hbad (lt_of_not_ge h1))⟩
    have hstay : ∀ u ∈ Ico 0 σ₁, (centralProj (γ_rev u)).1 < r.stationaryPt.1 ∧
        (centralProj (γ_rev u)).2 < r.stationaryPt.2 := fun u hu ↦ by
      by_contra hnot'
      refine hlt u hu ⟨⟨hu.1, hu.2.le.trans hσ₁B.1.2⟩, ?_⟩
      by_cases h1 : r.stationaryPt.1 ≤ (centralProj (γ_rev u)).1
      · exact Or.inl h1
      · exact Or.inr (le_of_not_gt fun h2' ↦ hnot' ⟨lt_of_not_ge h1, h2'⟩)
    have hle_s : (centralProj (γ_rev σ₁)).1 ≤ r.stationaryPt.1 :=
      le_of_tendsto ((continuous_fst.comp hrev_cont).continuousAt.mono_left
        (nhdsWithin_le_nhds (s := Iio σ₁)))
        (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds hσ₁_pos)
          fun u hu1 hu2 ↦ (hstay u ⟨hu1.le, hu2⟩).1.le)
    have hle_c : (centralProj (γ_rev σ₁)).2 ≤ r.stationaryPt.2 :=
      le_of_tendsto ((continuous_snd.comp hrev_cont).continuousAt.mono_left
        (nhdsWithin_le_nhds (s := Iio σ₁)))
        (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds hσ₁_pos)
          fun u hu1 hu2 ↦ (hstay u ⟨hu1.le, hu2⟩).2.le)
    have hne_P0 : centralProj (γ_rev σ₁) ≠ r.stationaryPt := fun heq ↦ by
      have hU1 := mem_upperHemisphere_iff.mp (hU (t₀ - σ₁))
      have hP0 : γ (t₀ - σ₁) = liftUpperHemisphere r.stationaryPt := by
        rw [← liftUpperHemisphere_centralProj hU1.1 hU1.2]; exact congrArg liftUpperHemisphere heq
      exact hnot0 (t₀ - σ₁) (hP0 ▸ r.lift_stationaryPt_mem_stableManifoldP0 hr hgen)
    rcases hσ₁B.2 with hs_ge | hc_ge
    · have hs_eq : (centralProj (γ_rev σ₁)).1 = r.stationaryPt.1 := le_antisymm hle_s hs_ge
      have hc_lt1 : (centralProj (γ_rev σ₁)).2 < r.stationaryPt.2 :=
        lt_of_le_of_ne hle_c fun heq ↦ hne_P0 (Prod.ext hs_eq heq)
      have h1d_rev : HasDerivAt (fun σ ↦ (centralProj (γ_rev σ)).1)
          (-(γ_rev σ₁ 2) * r.sDot (centralProj (γ_rev σ₁)).1 (centralProj (γ_rev σ₁)).2) σ₁ := by
        have hhd := (hy_d (t₀ - σ₁)).scomp σ₁ ((hasDerivAt_const σ₁ t₀).sub (hasDerivAt_id σ₁))
        exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ₁ hhd).congr_deriv
          (by dsimp only [γ_rev, y]; rw [zero_sub]
              simp only [ContinuousLinearMap.coe_fst', Prod.smul_fst, smul_eq_mul, field_apply,
                neg_mul, one_mul])
      have hsd_neg : -(γ_rev σ₁ 2) * r.sDot (centralProj (γ_rev σ₁)).1
          (centralProj (γ_rev σ₁)).2 < 0 := by
        rw [hs_id, hs_eq, sub_self, mul_zero, sub_zero]
        have hp : 0 < (r.k1 * r.stationaryPt.1 + r.km1) *
            ((centralProj (γ_rev σ₁)).2 - r.stationaryPt.2) :=
          mul_pos_of_neg_of_neg (by linarith) (sub_neg.mpr hc_lt1)
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos (h2 (t₀ - σ₁))) hp
      have hsl' := ((hasDerivAt_iff_tendsto_slope.mp h1d_rev).mono_left
        (nhdsWithin_mono σ₁ fun _ (hx : _ ∈ Iio σ₁) ↦ ne_of_lt hx)).eventually
        (Iio_mem_nhds hsd_neg)
      obtain ⟨u, hslope', hu0, hu1⟩ := (hsl'.and (Ioo_mem_nhdsLT hσ₁_pos)).exists
      rw [slope_def_field, hs_eq] at hslope'
      have hm := mul_pos_of_neg_of_neg hslope' (sub_neg.mpr hu1)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hu1.ne), sub_pos] at hm
      linarith [(hstay u ⟨hu0.le, hu1⟩).1]
    · have hc_eq : (centralProj (γ_rev σ₁)).2 = r.stationaryPt.2 := le_antisymm hle_c hc_ge
      have hs_lt1 : (centralProj (γ_rev σ₁)).1 < r.stationaryPt.1 :=
        lt_of_le_of_ne hle_s fun heq ↦ hne_P0 (Prod.ext heq hc_eq)
      exact hnot3 (t₀ - σ₁) (r.tendsto_sphereSol_negP3_of_nw hr hgen hcap (hU (t₀ - σ₁))
        (Or.inr (Or.inr ⟨hs_lt1, hc_eq⟩)))
  let γ_rev : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ ↦ γ (t₀ - σ)
  have hrev_d : ∀ σ : ℝ, HasDerivAt γ_rev ((-1 : ℝ) • r.sphereField (γ_rev σ)) σ := fun σ ↦
    ((r.hasDerivAt_sphereSol X (t₀ - σ)).scomp σ
      ((hasDerivAt_const σ t₀).sub (hasDerivAt_id σ))).congr_deriv
      (by dsimp only [γ_rev]; rw [zero_sub])
  have hrev_S : ∀ σ : ℝ, γ_rev σ ∈ poincareSphere := fun σ ↦ hS (t₀ - σ)
  have hrev_2 : ∀ σ : ℝ, 0 < γ_rev σ 2 := fun σ ↦ h2 (t₀ - σ)
  let yr : ℝ → ℝ × ℝ := fun σ ↦ centralProj (γ_rev σ)
  have hyr_d : ∀ σ : ℝ, HasDerivAt yr ((-(γ_rev σ 2)) • r.field (yr σ)) σ := fun σ ↦
    ((hy_d (t₀ - σ)).scomp σ ((hasDerivAt_const σ t₀).sub (hasDerivAt_id σ))).congr_deriv
      (by dsimp only [yr, γ_rev]; rw [zero_sub, smul_smul, neg_one_mul])
  have hsum_d : ∀ σ : ℝ, HasDerivAt (fun u ↦ (yr u).1 + (yr u).2)
      (γ_rev σ 2 * (r.k2 * (yr σ).2 - r.k0)) σ := fun σ ↦ by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ (hyr_d σ)
    have h2' := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ (hyr_d σ)
    refine (h1.add h2').congr_deriv ?_
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, field_apply]
    calc -(γ_rev σ 2) * r.sDot (yr σ).1 (yr σ).2 + -(γ_rev σ 2) * r.cDot (yr σ).1 (yr σ).2
        = -(γ_rev σ 2) * (r.sDot (yr σ).1 (yr σ).2 + r.cDot (yr σ).1 (yr σ).2) := by ring
      _ = _ := by rw [r.sDot_add_cDot]; ring
  have hsum_anti : AntitoneOn (fun σ ↦ (yr σ).1 + (yr σ).2) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun σ _ ↦ (hsum_d σ).continuousAt.continuousWithinAt)
      (fun σ _ ↦ (hsum_d σ).hasDerivWithinAt.mono interior_subset) fun σ hσ ↦ by
        have hc := (hbox_le (t₀ - σ) (by linarith [show 0 ≤ σ from interior_subset hσ])).2
        rw [stationaryPt_snd, lt_div_iff₀ hk2] at hc
        exact mul_nonpos_of_nonneg_of_nonpos (hrev_2 σ).le (by linarith)
  have hsum_bot : Tendsto (fun σ ↦ (yr σ).1 + (yr σ).2) atTop atBot := by
    by_contra hnb
    have hbdd : ∃ B : ℝ, ∀ σ ≥ 0, B ≤ (yr σ).1 + (yr σ).2 := by
      by_contra hno; push Not at hno
      refine hnb (tendsto_atBot.mpr fun B ↦ ?_)
      obtain ⟨σ₁, hσ₁, hσ₁B⟩ := hno B
      exact eventually_atTop.mpr
        ⟨σ₁, fun σ hσ ↦ (hsum_anti hσ₁ (hσ₁.trans hσ) hσ).trans hσ₁B.le⟩
    obtain ⟨B, hB⟩ := hbdd
    let K : Set (ℝ × ℝ) := Icc (B - r.stationaryPt.2) r.stationaryPt.1 ×ˢ Icc r.eT r.stationaryPt.2
    have hyK : ∀ σ ≥ 0, yr σ ∈ K := fun σ hσ ↦
      ⟨⟨by linarith [hB σ hσ, (hbox_le (t₀ - σ) (by linarith)).2],
        (hbox_le (t₀ - σ) (by linarith)).1.le⟩,
       ⟨(hce_le (t₀ - σ) (by linarith)).le, (hbox_le (t₀ - σ) (by linarith)).2.le⟩⟩
    have ha : Antitone (fun x : ℝ ↦ (yr (max x 0)).1 + (yr (max x 0)).2) := fun a b hab ↦
      hsum_anti (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
    have hbb : BddBelow (range (fun x : ℝ ↦ (yr (max x 0)).1 + (yr (max x 0)).2)) :=
      ⟨B, forall_mem_range.mpr fun x ↦ hB (max x 0) (le_max_right x 0)⟩
    have hsum_lim : Tendsto (fun σ ↦ (yr σ).1 + (yr σ).2) atTop
        (𝓝 (⨅ x : ℝ, (yr (max x 0)).1 + (yr (max x 0)).2)) :=
      (tendsto_atTop_ciInf ha hbb).congr'
        (eventually_ge_atTop 0 |>.mono fun x hx ↦ by simp [max_eq_left hx])
    have hP0_lim := r.tendsto_stationaryPt_of_compact_scaled_orbit hr hgen hcap (sgn := -1)
      (Or.inr rfl) hrev_d hrev_S hrev_2 (isCompact_Icc.prod isCompact_Icc) hyK hsum_lim
    have hyr_lim : Tendsto yr atTop (𝓝 r.stationaryPt) := by
      have hc := (continuousAt_centralProj
        (liftUpperHemisphere_two_pos r.stationaryPt).ne').tendsto.comp hP0_lim
      rwa [centralProj_liftUpperHemisphere] at hc
    have h0_in : r.stationaryPt.1 + r.stationaryPt.2 =
        ⨅ x : ℝ, (yr (max x 0)).1 + (yr (max x 0)).2 :=
      tendsto_nhds_unique ((continuous_fst.add continuous_snd).tendsto _ |>.comp hyr_lim) hsum_lim
    have hlt0 : (yr 0).1 + (yr 0).2 < r.stationaryPt.1 + r.stationaryPt.2 := by
      simp only [yr, γ_rev, sub_zero]; linarith [hs_t₀, hc_l]
    have hge0 : ⨅ x : ℝ, (yr (max x 0)).1 + (yr (max x 0)).2 ≤ (yr 0).1 + (yr 0).2 := by
      simpa using ciInf_le hbb 0
    linarith
  have hs_rev_bot : Tendsto (fun σ ↦ (yr σ).1) atTop atBot :=
    tendsto_atBot_mono' atTop (eventually_ge_atTop 0 |>.mono fun σ hσ ↦
      show (yr σ).1 ≤ (yr σ).1 + (yr σ).2 - r.eT by linarith [hce_le (t₀ - σ) (by linarith)])
      (hsum_bot.atBot_add tendsto_const_nhds)
  have hcs_lim : Tendsto (fun σ ↦ (yr σ).2 / (yr σ).1) atTop (𝓝 0) := by
    let Mc : ℝ := max (|r.eT|) (|r.stationaryPt.2|)
    have hbd : ∀ σ ≥ 0, |(yr σ).2| ≤ Mc := fun σ hσ ↦ abs_le.mpr
      ⟨by linarith [neg_abs_le r.eT, le_max_left (|r.eT|) (|r.stationaryPt.2|),
          hce_le (t₀ - σ) (by linarith)],
       by linarith [le_abs_self r.stationaryPt.2, le_max_right (|r.eT|) (|r.stationaryPt.2|),
          (hbox_le (t₀ - σ) (by linarith)).2]⟩
    refine squeeze_zero_norm'
      (((eventually_ge_atTop 0).and (hs_rev_bot.eventually_lt_atBot 0)).mono fun σ ⟨hσ, hlt⟩ ↦ ?_)
      ((tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp hs_rev_bot)).const_mul Mc
        |>.trans_eq (by rw [mul_zero]))
    rw [Real.norm_eq_abs, abs_div, abs_of_neg hlt]
    exact (div_le_div_of_nonneg_right (hbd σ hσ) (neg_pos.mpr hlt).le).trans_eq
      (div_eq_mul_inv _ _)
  have hP1_rev : Tendsto γ_rev atTop (𝓝 (-equatorP1)) :=
    (tendsto_liftUpperHemisphere_neg_equatorP1_of hs_rev_bot hcs_lim).congr'
      ((eventually_ge_atTop 0).mono fun σ _ ↦
        liftUpperHemisphere_centralProj (hrev_S σ) (hrev_2 σ))
  have hsub_top : Tendsto (fun t : ℝ ↦ t₀ - t) atBot atTop :=
    tendsto_atTop.mpr fun B ↦ eventually_atBot.mpr ⟨t₀ - B, fun t ht ↦ by linarith⟩
  have hbot_lim : Tendsto γ atBot (𝓝 (-equatorP1)) :=
    (hP1_rev.comp hsub_top).congr fun t ↦ by
      dsimp only [Function.comp_def, γ_rev]; rw [sub_sub_cancel]
  have hOmega := r.omegaLimit_atBot_eq_singleton_of_tendsto hbot_lim
  obtain ⟨γ₀, hγ₀_sp, hγ₀_d, hγ₀_bot, hγ₀_top, _, _⟩ :=
    r.existsUnique_trajectory_stationaryPt_to_equatorP1 hr hgen hcap
  obtain ⟨hunion, _, _, _, _⟩ := r.basinP1_subregions_partition hr hgen hcap
    (fun t ↦ mem_upperHemisphere_iff.mpr (hγ₀_sp t)) hγ₀_d hγ₀_bot hγ₀_top
  have hnot_range : X ∉ Set.range γ₀ := fun ⟨τ, hτ⟩ ↦ by
    have hγ₀_sol : r.sphereSol (γ₀ τ) = fun s ↦ γ₀ (s + τ) :=
      funext fun s ↦ (r.eq_sphereSol_of_hasDerivAt hγ₀_d s).symm
    have hP0_lim : Tendsto (r.sphereSol X) atBot (𝓝 (liftUpperHemisphere r.stationaryPt)) := by
      rw [← hτ, hγ₀_sol]
      exact hγ₀_bot.comp (tendsto_id.atBot_add tendsto_const_nhds)
    have heq := tendsto_nhds_unique hbot_lim hP0_lim
    have h2' := congrArg (fun Z : EuclideanSpace ℝ (Fin 3) ↦ Z 2) heq
    simp only [PiLp.neg_apply, equatorP1_two, neg_zero] at h2'
    linarith [liftUpperHemisphere_two_pos r.stationaryPt]
  have hmem_ul : X ∈ r.basinP1Upper ∪ r.basinP1Lower := hunion ▸ ⟨hX1, hnot_range⟩
  rcases hmem_ul with hup | hlow
  · exfalso
    obtain ⟨hP2, _, _⟩ := r.omegaLimit_atBot_eq_equatorP2_of_mem_basinP1Upper hr hgen hcap hup
    have heq := tendsto_nhds_unique hbot_lim hP2
    have h0' := congrArg (fun Z : EuclideanSpace ℝ (Fin 3) ↦ Z 0) heq
    simp only [PiLp.neg_apply, equatorP1_zero, equatorP2_zero] at h0'
    norm_num at h0'
  · exact ⟨X, hlow, hbot_lim, hOmega⟩

end ReactionRates

end Papers.arxiv_2101_05532
