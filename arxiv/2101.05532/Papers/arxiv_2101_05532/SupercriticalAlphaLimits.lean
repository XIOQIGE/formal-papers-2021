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

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2101_05532.ChartU1Equilibria
import Papers.arxiv_2101_05532.EquatorEquilibria
import Papers.arxiv_2101_05532.SupercriticalConvergence
import Papers.arxiv_2101_05532.SupercriticalStableManifold
import Papers.arxiv_2101_05532.SupercriticalTraps

/-!
# Backward $\alpha$-Limit Classification on `basinP1Lower`

Backward Poincaré-sphere $\omega$-limit classification for trajectories in the lower subregion
`basinP1Lower` in the supercritical regime $k_2 e_T < k_0$ (`arXiv:2101.05532v1`, §6 Remark,
lines 740--742): every point in `basinP1Lower` has a nonempty `atBot` $\omega$-limit set
contained in `{equatorP3, -equatorP2, -equatorP1}`, and in fact equal to one of these three
singleton equilibria with backward convergence to that equilibrium.

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.omegaLimit_atBot_subset_of_mem_basinP1Lower`.

## Source correspondence

* `openMM1.tex` §6, Remark (lines 740--742): backward $\alpha$-limit set of `basinP1Lower` lies
  in `{-equatorP1, -equatorP2, equatorP3}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function Matrix MeasureTheory Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

namespace ReactionRates

/-! ### 1. Backward $\omega$-Limit Invariance, Exclusion Criteria, and Equator Arcs -/

private lemma sphereSol_omegaLimit_atBot_props (r : ReactionRates)
    {X : EuclideanSpace ℝ (Fin 3)} (hS : X ∈ poincareSphere) :
    let Ω := omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X}
    Ω.Nonempty ∧ Ω ⊆ poincareSphere ∧ IsClosed Ω ∧
      ∀ Y ∈ Ω, ∀ t : ℝ, r.sphereSol Y t ∈ Ω := by
  intro Ω
  have hmemS : ∀ t : ℝ, r.sphereSol X t ∈ poincareSphere := r.sphereSol_mem_poincareSphere hS
  have hne : Ω.Nonempty := nonempty_omegaLimit_of_isCompact_absorbing atBot
    (fun t Y ↦ r.sphereSol Y t) {X} isCompact_poincareSphere
    ⟨Iic 0, Iic_mem_atBot 0, (isCompact_poincareSphere.isClosed).closure_subset_iff.mpr <| by
      rintro _ ⟨t, _, Y, rfl, rfl⟩; exact hmemS t⟩
    ⟨X, rfl⟩
  have hsub : Ω ⊆ poincareSphere := fun Y hY ↦
    (isCompact_poincareSphere.isClosed).closure_subset_iff.mpr
      (by rintro _ ⟨t, _, Z, rfl, rfl⟩; exact hmemS t)
      (omegaLimit_subset_closure_image2 atBot (fun t Y ↦ r.sphereSol Y t) {X}
        (Iic_mem_atBot 0) hY)
  refine ⟨hne, hsub, isClosed_omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X}, fun Y hY t ↦ ?_⟩
  have hcont := (r.continuous_sphereSol_at t) Y (hsub hY)
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently] at hY ⊢
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ, hδ, hmap⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
  have hYt := hY (ball Y δ) (ball_mem_nhds Y hδ)
  rw [frequently_atBot] at hYt ⊢
  intro a
  obtain ⟨s, hs, hVs⟩ := hYt (a - t)
  have hdt := hmap (hmemS s) (Metric.mem_ball.mp hVs)
  rw [← r.sphereSol_add X t s, add_comm t s] at hdt
  exact ⟨s + t, by linarith, hball (Metric.mem_ball.mpr hdt)⟩

private lemma notMem_omegaLimit_atBot_of_isSphereStableOn (r : ReactionRates)
    {X L : EuclideanSpace ℝ (Fin 3)} (hS : X ∈ poincareSphere) (hne : X ≠ L)
    (hstab : IsSphereStableOn r.sphereField poincareSphere L) :
    L ∉ omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} := fun hL ↦ by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently] at hL
  obtain ⟨_, _, hst⟩ := (isSphereStableOn_def _ _ _).mp hstab
  have hε : 0 < ‖X - L‖ := norm_sub_pos_iff.mpr hne
  obtain ⟨δ, hδ, hball⟩ := hst ‖X - L‖ hε
  have hL' := hL (ball L δ) (ball_mem_nhds L hδ)
  rw [frequently_atBot] at hL'
  obtain ⟨t₁, ht₁, hlt1⟩ := hL' 0
  have hstay := hball (fun s ↦ r.sphereSol X (s + t₁))
    (fun s ↦ ((r.hasDerivAt_sphereSol X (s + t₁)).scomp s
      ((hasDerivAt_id s).add_const t₁)).congr_deriv (one_smul _ _))
    (by simpa using r.sphereSol_mem_poincareSphere hS t₁)
    (by simpa [dist_eq_norm] using hlt1) (-t₁) (neg_nonneg.mpr ht₁)
  simp only [neg_add_cancel, r.sphereSol_zero] at hstay
  exact lt_irrefl _ hstay

private lemma bwd_isSphereAsymptoticallyStableOn_antipode (r : ReactionRates)
    {L : EuclideanSpace ℝ (Fin 3)}
    (h : IsSphereAsymptoticallyStableOn r.sphereField poincareSphere L) :
    IsSphereAsymptoticallyStableOn (fun Z ↦ -r.sphereField Z) poincareSphere (-L) := by
  rw [isSphereAsymptoticallyStableOn_def, isSphereStableOn_def] at h ⊢
  obtain ⟨⟨hmem, hF0, hstab⟩, δ_a, hδ_a, hattr⟩ := h
  have hneg_sol : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)},
      (∀ t, HasDerivAt γ (-r.sphereField (γ t)) t) →
      ∀ t, HasDerivAt (fun s ↦ -γ s) (r.sphereField (-γ t)) t := fun {γ} hγ t ↦ by
    rw [r.sphereField_neg (γ t)]; exact (hγ t).fun_neg.congr_deriv (neg_neg _)
  have hnorm_eq : ∀ Y : EuclideanSpace ℝ (Fin 3), ‖-Y - L‖ = ‖Y - -L‖ := fun Y ↦ by
    rw [← norm_neg (-Y - L)]; congr 1; abel
  refine ⟨⟨by rw [poincareSphere_def] at hmem ⊢; simpa using hmem,
    by rw [r.sphereField_neg, hF0, neg_zero], fun ε hε ↦ ?_⟩,
    δ_a, hδ_a, fun γ hγ hγ0 h0 ↦ ?_⟩
  · obtain ⟨δ, hδ, hs⟩ := hstab ε hε
    exact ⟨δ, hδ, fun γ hγ hγ0 h0 t ht ↦ by
      have hd := hs (fun s ↦ -γ s) (hneg_sol hγ)
        (by rw [poincareSphere_def] at hγ0 ⊢; simpa using hγ0) (by rwa [hnorm_eq]) t ht
      rwa [← hnorm_eq]⟩
  · simpa using (hattr (fun s ↦ -γ s) (hneg_sol hγ)
      (by rw [poincareSphere_def] at hγ0 ⊢; simpa using hγ0) (by rwa [hnorm_eq])).neg

private lemma omegaLimit_atBot_eq_singleton_of_mem_bwd_asympStable (r : ReactionRates)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin 3))} {X L : EuclideanSpace ℝ (Fin 3)}
    (hstab : IsSphereAsymptoticallyStableOn (fun Z ↦ -r.sphereField Z) Ω₀ L)
    (hinv : ∀ t ≤ 0, r.sphereSol X t ∈ Ω₀)
    (hL : L ∈ omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X}) :
    Tendsto (r.sphereSol X) atBot (𝓝 L) ∧
      omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} = {L} := by
  obtain ⟨_, δ, hδ, hattr⟩ := (isSphereAsymptoticallyStableOn_def _ _ _).mp hstab
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently] at hL
  have hL' := hL (ball L δ) (ball_mem_nhds L hδ)
  rw [frequently_atBot] at hL'
  obtain ⟨t₁, ht₁, hlt⟩ := hL' 0
  have hrev_d : ∀ s : ℝ, HasDerivAt (fun u ↦ r.sphereSol X (t₁ - u))
      (-r.sphereField (r.sphereSol X (t₁ - s))) s := fun s ↦ by
    have hd := (r.hasDerivAt_sphereSol X (t₁ - s)).scomp s
      ((hasDerivAt_const s t₁).sub (hasDerivAt_id s))
    exact hd.congr_deriv (by simp)
  have hlim_rev := hattr (fun s ↦ r.sphereSol X (t₁ - s)) hrev_d (by simpa using hinv t₁ ht₁)
    (by simpa [dist_eq_norm] using hlt)
  have hsub_top : Tendsto (fun t : ℝ ↦ t₁ - t) atBot atTop :=
    tendsto_atTop.mpr fun B ↦ eventually_atBot.mpr ⟨t₁ - B, fun t ht ↦ by linarith⟩
  have hlim_bot : Tendsto (r.sphereSol X) atBot (𝓝 L) :=
    (hlim_rev.comp hsub_top).congr fun t ↦ by
      dsimp only [Function.comp_def]; rw [sub_sub_cancel]
  exact ⟨hlim_bot, r.omegaLimit_atBot_eq_singleton_of_tendsto hlim_bot⟩

private lemma strictMono_clusterPt_atBot_tendsto {f : ℝ → ℝ} {L : ℝ}
    (hf : StrictMono f) (hcl : MapClusterPt L atBot f) :
    Tendsto f atBot (𝓝 L) ∧ ∀ t : ℝ, L < f t := by
  rw [mapClusterPt_iff_frequently] at hcl
  have hgt : ∀ t : ℝ, L < f t := fun t ↦ by
    by_contra hle; push Not at hle
    have hlt_prev : f (t - 1) < L := (hf (by linarith : t - 1 < t)).trans_le hle
    have hcl' := hcl (Ioi ((f (t - 1) + L) / 2)) (Ioi_mem_nhds (by linarith))
    rw [frequently_atBot] at hcl'
    obtain ⟨u, hu, hu_mem⟩ := hcl' (t - 1)
    have hle_u : f u ≤ f (t - 1) := hf.monotone hu
    linarith [show (f (t - 1) + L) / 2 < f u from hu_mem]
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ eventually_atBot.mpr ?_, hgt⟩
  have hcl' := hcl (ball L ε) (ball_mem_nhds L hε)
  rw [frequently_atBot] at hcl'
  obtain ⟨t₀, _, ht₀⟩ := hcl' 0
  refine ⟨t₀, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hgt t))]
  have h1 : f t ≤ f t₀ := hf.monotone ht
  have h2 := (abs_lt.mp (by simpa [Real.dist_eq] using ht₀)).2
  linarith

private lemma lift_stationaryPt_notMem_omegaLimit_of_mem_basinP1Lower {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0)
    {X : EuclideanSpace ℝ (Fin 3)} (hX : X ∈ r.basinP1Lower) :
    liftUpperHemisphere r.stationaryPt ∉ omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} := by
  intro hP0
  obtain ⟨hX1, hc_lt, hnbot⟩ := mem_basinP1Lower_iff.mp hX
  obtain ⟨hX1_U, _⟩ := mem_basinP1_iff.mp hX1
  obtain ⟨_, hk2, _, _, _, hc_gt, _, _, _, _, _⟩ := supercritical_saddle_data hr hgen hcap
  let γ := r.sphereSol X
  have hU : ∀ t : ℝ, γ t ∈ upperHemisphere := r.sphereSol_mem_upperHemisphere hX1_U
  have hS : ∀ t : ℝ, γ t ∈ poincareSphere := fun t ↦ (mem_upperHemisphere_iff.mp (hU t)).1
  have h2 : ∀ t : ℝ, 0 < γ t 2 := fun t ↦ (mem_upperHemisphere_iff.mp (hU t)).2
  let y : ℝ → ℝ × ℝ := fun t ↦ centralProj (γ t)
  have hsum_d : ∀ t : ℝ, HasDerivAt (fun s ↦ (y s).1 + (y s).2)
      (γ t 2 * (r.k0 - r.k2 * (y t).2)) t := fun t ↦ by
    have hyd := centralProj_hasDerivAt_of_upperHemisphere hU (r.hasDerivAt_sphereSol X) t
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hyd
    have h2' := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hyd
    refine (h1.add h2').congr_deriv ?_
    simp only [field_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [← mul_add, r.sDot_add_cDot]
  have hstrict : StrictMono (fun t ↦ (y t).1 + (y t).2) :=
    strictMono_of_deriv_pos fun t ↦ by
      rw [(hsum_d t).deriv]
      have hct := hc_lt t; rw [stationaryPt_snd, lt_div_iff₀ hk2] at hct
      exact mul_pos (h2 t) (by linarith)
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently] at hP0
  have hy_cl : MapClusterPt r.stationaryPt atBot y := by
    rw [mapClusterPt_iff_frequently]
    intro U hU
    have hc_sum : ContinuousAt (fun Z : EuclideanSpace ℝ (Fin 3) ↦ centralProj Z)
        (liftUpperHemisphere r.stationaryPt) :=
      continuousAt_centralProj (liftUpperHemisphere_two_pos r.stationaryPt).ne'
    exact hP0 _ (hc_sum.preimage_mem_nhds (by rwa [centralProj_liftUpperHemisphere]))
  have hsum_cl : MapClusterPt (r.stationaryPt.1 + r.stationaryPt.2) atBot
      (fun t ↦ (y t).1 + (y t).2) := by
    rw [mapClusterPt_iff_frequently]
    intro U hU
    exact (mapClusterPt_iff_frequently.mp hy_cl) _
      ((continuous_fst.add continuous_snd).continuousAt.preimage_mem_nhds hU)
  obtain ⟨hsum_lim, hsum_gt⟩ := strictMono_clusterPt_atBot_tendsto hstrict hsum_cl
  have hs_gt : ∀ t : ℝ, r.stationaryPt.1 < (y t).1 := fun t ↦ by
    linarith [hsum_gt t, hc_lt t]
  rw [mapClusterPt_iff_frequently] at hy_cl
  have hy_cl' := hy_cl (Prod.snd ⁻¹' Ioi r.eT) ((isOpen_Ioi.preimage continuous_snd).mem_nhds hc_gt)
  rw [frequently_atBot] at hy_cl'
  obtain ⟨T₁, _, hT₁c⟩ := hy_cl' 0
  have hc_gt_eT : ∀ t ≤ T₁, r.eT < (y t).2 := fun t ht ↦ by
    by_contra hle; push Not at hle
    obtain ⟨_, hx, hce, _, _, _⟩ := r.tendsto_equatorP1_of_le_eT hr hgen hcap hle
    have hsol_d : ∀ σ ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u ↦ γ (u + t))
        (r.sphereField (γ (σ + t))) (Ici 0) σ := fun σ _ ↦
      (((r.hasDerivAt_sphereSol X (σ + t)).scomp σ
        ((hasDerivAt_id σ).add_const t)).congr_deriv (one_smul _ _)).hasDerivWithinAt
    obtain ⟨T, _, hT_nn, _, hreparam⟩ := r.sphere_eq_lift_reparam_Ici hx
      (by simpa [γ] using (liftUpperHemisphere_centralProj (hS t) (h2 t)).symm) hsol_d
    have hsub := hreparam (T₁ - t) (sub_nonneg.mpr ht)
    rw [sub_add_cancel] at hsub
    have hc_eq := congrArg (fun Z ↦ (centralProj Z).2) hsub
    rw [centralProj_liftUpperHemisphere] at hc_eq
    exact absurd (hc_eq.symm ▸ hce (T (T₁ - t)) (hT_nn (T₁ - t) (sub_nonneg.mpr ht)))
      (not_le_of_gt hT₁c)
  let γ_rev : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ ↦ γ (T₁ - σ)
  have hrev_d : ∀ σ : ℝ, HasDerivAt γ_rev ((-1 : ℝ) • r.sphereField (γ_rev σ)) σ := fun σ ↦
    ((r.hasDerivAt_sphereSol X (T₁ - σ)).scomp σ
      ((hasDerivAt_const σ T₁).sub (hasDerivAt_id σ))).congr_deriv (by
        dsimp only [γ_rev]; rw [zero_sub])
  let K : Set (ℝ × ℝ) := Icc r.stationaryPt.1 ((y T₁).1 + (y T₁).2 - r.eT) ×ˢ
    Icc r.eT r.stationaryPt.2
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hyK : ∀ σ ≥ 0, centralProj (γ_rev σ) ∈ K := fun σ hσ ↦ by
    have hle_T₁ : T₁ - σ ≤ T₁ := by linarith
    have hmono := hstrict.monotone hle_T₁
    refine ⟨⟨(hs_gt (T₁ - σ)).le, ?_⟩, ⟨(hc_gt_eT (T₁ - σ) hle_T₁).le, (hc_lt (T₁ - σ)).le⟩⟩
    dsimp [γ_rev, y] at hmono ⊢
    linarith [hc_gt_eT (T₁ - σ) hle_T₁]
  have hsub_bot : Tendsto (fun σ : ℝ ↦ T₁ - σ) atTop atBot :=
    tendsto_atBot.mpr fun B ↦ eventually_atTop.mpr ⟨T₁ - B, fun σ hσ ↦ by linarith⟩
  have hsub_top : Tendsto (fun t : ℝ ↦ T₁ - t) atBot atTop :=
    tendsto_atTop.mpr fun B ↦ eventually_atBot.mpr ⟨T₁ - B, fun t ht ↦ by linarith⟩
  have hsum_rev : Tendsto (fun σ ↦ (centralProj (γ_rev σ)).1 + (centralProj (γ_rev σ)).2)
      atTop (𝓝 (r.stationaryPt.1 + r.stationaryPt.2)) :=
    hsum_lim.comp hsub_bot
  have hlim_rev := r.tendsto_stationaryPt_of_compact_scaled_orbit hr hgen hcap (sgn := -1)
    (Or.inr rfl) hrev_d (fun σ ↦ hS (T₁ - σ)) (fun σ ↦ h2 (T₁ - σ)) hK hyK hsum_rev
  have hlim_bot : Tendsto γ atBot (𝓝 (liftUpperHemisphere r.stationaryPt)) :=
    (hlim_rev.comp hsub_top).congr fun t ↦ by
      dsimp only [Function.comp_def, γ_rev]; rw [sub_sub_cancel]
  exact hnbot hlim_bot

private lemma sphereField_equator_arc2_tendsto_neg_equatorP3 (r : ReactionRates)
    (hk1 : 0 < r.k1) {Z : EuclideanSpace ℝ (Fin 3)} (hS0 : Z ∈ poincareSphere)
    (h2_0 : Z 2 = 0) (h0_neg : Z 0 < 0) (h1_pos : 0 < Z 1) (hsum_pos : 0 < Z 0 + Z 1) :
    Tendsto (r.sphereSol Z) atTop (𝓝 (-equatorP3)) := by
  let γ := r.sphereSol Z
  have hS : ∀ t : ℝ, γ t ∈ poincareSphere := r.sphereSol_mem_poincareSphere hS0
  have h2 : ∀ t : ℝ, γ t 2 = 0 := fun t ↦
    (r.sphereField_sol_equator_sign convex_univ.ordConnected
      (fun s _ ↦ (r.hasDerivAt_sphereSol Z s).hasDerivWithinAt) (mem_univ 0) (mem_univ t)).1
      (by simpa [γ, r.sphereSol_zero] using h2_0)
  have hcγ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t ↦ (r.hasDerivAt_sphereSol Z t).continuousAt
  have hc (i : Fin 3) : Continuous (fun t ↦ γ t i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hcγ
  have hconst_of_eq : ∀ {t₁ : ℝ}, r.sphereField (γ t₁) = 0 → ∀ s : ℝ, γ s = γ t₁ :=
    fun {t₁} hf s ↦ by
      have hd1 : ∀ u, HasDerivAt (fun τ ↦ γ (τ + t₁)) (r.sphereField (γ (u + t₁))) u := fun u ↦
        ((r.hasDerivAt_sphereSol Z (u + t₁)).scomp u
          ((hasDerivAt_id u).add_const t₁)).congr_deriv (by simp [γ])
      have hd2 : ∀ u, HasDerivAt (fun _ : ℝ ↦ γ t₁) (r.sphereField (γ t₁)) u := fun u ↦ by
        rw [hf]; exact hasDerivAt_const u (γ t₁)
      have huniq := (r.existsUnique_globalSolution_sphereField (γ t₁)).choose_spec.2.2.2
      have h1 := huniq (fun τ ↦ γ (τ + t₁)) (by simp) hd1
      have h2' := huniq (fun _ ↦ γ t₁) rfl hd2
      simpa [sub_add_cancel] using congrFun (h1.trans h2'.symm) (s - t₁)
  have h0_ne : ∀ t : ℝ, γ t 0 ≠ 0 := fun t h0 ↦ by
    have hn := mem_poincareSphere_iff.mp (hS t); rw [h0, h2 t] at hn
    have h1 : γ t 1 = 1 ∨ γ t 1 = -1 := sq_eq_one_iff.mp (by linarith)
    have hf : r.sphereField (γ t) = 0 :=
      (r.sphereField_equator_equilibria_iff hk1.ne' (hS t) (h2 t)).mpr <| by
        rcases h1 with h | h
        · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h, h2 t])))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h, h2 t]))))
    have h0eq := hconst_of_eq hf 0
    simp only [γ, r.sphereSol_zero] at h0eq
    linarith [congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 0) h0eq]
  have h1_ne : ∀ t : ℝ, γ t 1 ≠ 0 := fun t h1 ↦ by
    have hn := mem_poincareSphere_iff.mp (hS t); rw [h1, h2 t] at hn
    have h0 : γ t 0 = 1 ∨ γ t 0 = -1 := sq_eq_one_iff.mp (by linarith)
    have hf : r.sphereField (γ t) = 0 :=
      (r.sphereField_equator_equilibria_iff hk1.ne' (hS t) (h2 t)).mpr <| by
        rcases h0 with h | h
        · exact Or.inl (by ext i; fin_cases i <;> simp [h, h1, h2 t])
        · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h, h1, h2 t]))
    have h0eq := hconst_of_eq hf 0
    simp only [γ, r.sphereSol_zero] at h0eq
    linarith [congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 1) h0eq]
  have hsum_ne : ∀ t : ℝ, γ t 0 + γ t 1 ≠ 0 := fun t hs0 ↦ by
    have hX1 : γ t 1 = -γ t 0 := by linarith
    have hn := mem_poincareSphere_iff.mp (hS t); rw [h2 t, hX1] at hn
    have hsq : γ t 0 ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; linarith
    have hf : r.sphereField (γ t) = 0 :=
      (r.sphereField_equator_equilibria_iff hk1.ne' (hS t) (h2 t)).mpr <| by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (by ext i; fin_cases i <;> simp [h, hX1, h2 t])))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (by ext i; fin_cases i <;> simp [h, hX1, h2 t])))))
    have h0eq := hconst_of_eq hf 0
    simp only [γ, r.sphereSol_zero] at h0eq
    have heq0 := congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 0) h0eq
    have heq1 := congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 1) h0eq
    linarith
  have h0_neg_all : ∀ t ≥ 0, γ t 0 < 0 := fun t ht ↦ by
    by_contra hge; push Not at hge
    obtain ⟨t₁, _, ht₁⟩ := intermediate_value_Icc ht (hc 0).continuousOn
      ⟨by simpa [γ, r.sphereSol_zero] using h0_neg.le, hge⟩
    exact h0_ne t₁ ht₁
  have h1_pos_all : ∀ t ≥ 0, 0 < γ t 1 := fun t ht ↦ by
    by_contra hle; push Not at hle
    obtain ⟨t₁, _, ht₁⟩ := intermediate_value_Icc' ht (hc 1).continuousOn
      ⟨hle, by simpa [γ, r.sphereSol_zero] using h1_pos.le⟩
    exact h1_ne t₁ ht₁
  have hsum_pos_all : ∀ t ≥ 0, 0 < γ t 0 + γ t 1 := fun t ht ↦ by
    by_contra hle; push Not at hle
    obtain ⟨t₁, _, ht₁⟩ := intermediate_value_Icc' ht ((hc 0).add (hc 1)).continuousOn
      ⟨hle, by simpa [γ, r.sphereSol_zero] using hsum_pos.le⟩
    exact hsum_ne t₁ ht₁
  let x₁ : ℝ → ℝ := fun t ↦ γ t 0 / γ t 1
  have hx1_d : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x₁ (γ t 1 * r.k1 * x₁ t * (1 + x₁ t)) (Ici 0) t := fun t ht ↦ by
    have hconj := r.hasDerivWithinAt_projChartU2_of_sphereField (J := Ici 0)
      (fun s _ ↦ hS s) (fun s hs ↦ (h1_pos_all s hs).ne')
      (fun s _ ↦ (r.hasDerivAt_sphereSol Z s).hasDerivWithinAt) ht
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hconj
    refine (h1.congr (fun s _ ↦ (projChartU2_fst (γ s)).symm)
      (projChartU2_fst (γ t)).symm).congr_deriv ?_
    rw [ContinuousLinearMap.coe_fst', Prod.smul_fst, smul_eq_mul, poincareU2Field_fst,
      projChartU2_fst, projChartU2_snd, h2 t]
    dsimp only [x₁]; ring
  have hx1_bnd : ∀ t ≥ 0, -1 < x₁ t ∧ x₁ t < 0 := fun t ht ↦
    ⟨by dsimp [x₁]; rw [lt_div_iff₀ (h1_pos_all t ht)]; linarith [hsum_pos_all t ht],
     div_neg_of_neg_of_pos (h0_neg_all t ht) (h1_pos_all t ht)⟩
  have hx1_anti : AntitoneOn x₁ (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (hx1_d t ht).continuousWithinAt)
      (fun t ht ↦ (hx1_d t (interior_subset ht)).mono interior_subset) fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        have hb := hx1_bnd t ht0
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (h1_pos_all t ht0).le hk1.le) hb.2.le)
          (by linarith [hb.1])
  have hx1_lim : Tendsto x₁ atTop (𝓝 (-1)) := by
    have hmono : Antitone (fun t : ℝ ↦ x₁ (max t 0)) := fun a b hab ↦
      hx1_anti (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
    have hbb : BddBelow (range (fun t : ℝ ↦ x₁ (max t 0))) :=
      ⟨-1, forall_mem_range.mpr fun t ↦ (hx1_bnd (max t 0) (le_max_right t 0)).1.le⟩
    let L := ⨅ t : ℝ, x₁ (max t 0)
    have hL_tend : Tendsto x₁ atTop (𝓝 L) :=
      (tendsto_atTop_ciInf hmono hbb).congr'
        (eventually_ge_atTop 0 |>.mono fun t ht ↦ by simp [max_eq_left ht])
    have hL_ge : -1 ≤ L := le_ciInf fun t ↦ (hx1_bnd (max t 0) (le_max_right t 0)).1.le
    have hL_eq : L = -1 := by
      by_contra hne
      have hL_gt : -1 < L := lt_of_le_of_ne hL_ge (Ne.symm hne)
      have h_all_L : ∀ t ≥ 0, L ≤ x₁ t := fun t ht ↦ by
        have h := ciInf_le hbb t; simpa [max_eq_left ht] using h
      have h1_lb : ∀ t ≥ 0, 1 / Real.sqrt 2 ≤ γ t 1 := fun t ht ↦ by
        have hn := mem_poincareSphere_iff.mp (hS t)
        rw [h2 t, zero_pow two_ne_zero, add_zero] at hn
        have hmul : γ t 0 = x₁ t * γ t 1 := (div_mul_cancel₀ _ (h1_pos_all t ht).ne').symm
        rw [hmul] at hn
        have hx_sq : x₁ t ^ 2 ≤ 1 := by
          have hb := hx1_bnd t ht
          nlinarith [hb.1, hb.2]
        have hsq_ge : (1 / Real.sqrt 2) ^ 2 ≤ γ t 1 ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
          nlinarith [sq_nonneg (γ t 1)]
        rwa [← abs_of_pos (by positivity : 0 < 1 / Real.sqrt 2),
          ← abs_of_pos (h1_pos_all t ht), ← sq_le_sq]
      let η : ℝ := (1 / Real.sqrt 2) * r.k1 * (-x₁ 0) * (1 + L)
      have hη : 0 < η := mul_pos (mul_pos (mul_pos (by positivity) hk1)
        (neg_pos.mpr (hx1_bnd 0 le_rfl).2)) (by linarith)
      have hle_neg : ∀ t ≥ 0, x₁ t ≤ x₁ 0 - η * t := fun t ht ↦ by
        have hd_neg := linear_lower_on_Icc (f := fun u ↦ -x₁ u) (η := η) ht
          (fun u hu ↦ ((hx1_d u hu.1).mono Icc_subset_Ici_self).neg) fun u hu ↦ by
            have hu0 : 0 ≤ u := hu.1
            have hx_le : x₁ u ≤ x₁ 0 := hx1_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu0) hu0
            have hx_ge : L ≤ x₁ u := h_all_L u hu0
            have hm1 : (1 / Real.sqrt 2) * r.k1 * (-x₁ 0) ≤ γ u 1 * r.k1 * (-x₁ u) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (h1_lb u hu0) hk1.le)
                (by linarith) (by linarith [(hx1_bnd 0 le_rfl).2])
                (mul_nonneg (h1_pos_all u hu0).le hk1.le)
            have hm2 := mul_le_mul hm1 (show 1 + L ≤ 1 + x₁ u by linarith) (by linarith)
              (mul_nonneg (mul_nonneg (h1_pos_all u hu0).le hk1.le)
                (neg_nonneg.mpr (hx1_bnd u hu0).2.le))
            dsimp [η]; linarith
        linarith
      have hbig := hle_neg ((x₁ 0 + 2) / η)
        (div_nonneg (by linarith [(hx1_bnd 0 le_rfl).1]) hη.le)
      rw [mul_div_cancel₀ _ hη.ne'] at hbig
      linarith [(hx1_bnd ((x₁ 0 + 2) / η)
        (div_nonneg (by linarith [(hx1_bnd 0 le_rfl).1]) hη.le)).1]
    rwa [← hL_eq]
  have h1_lim : Tendsto (fun t ↦ γ t 1) atTop (𝓝 (1 / Real.sqrt 2)) := by
    have hlim : Tendsto (fun t ↦ 1 / Real.sqrt (1 + x₁ t ^ 2)) atTop (𝓝 (1 / Real.sqrt 2)) := by
      have hs := (Real.continuous_sqrt.tendsto 2).comp
        (by simpa [one_add_one_eq_two] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (hx1_lim.pow 2))
      exact tendsto_const_nhds.div hs (Real.sqrt_pos.mpr two_pos).ne'
    refine hlim.congr' (eventually_ge_atTop 0 |>.mono fun t ht ↦ ?_)
    have hn := mem_poincareSphere_iff.mp (hS t); rw [h2 t, zero_pow two_ne_zero, add_zero] at hn
    have hmul : γ t 0 = x₁ t * γ t 1 := (div_mul_cancel₀ _ (h1_pos_all t ht).ne').symm
    rw [hmul] at hn
    have hid : (γ t 1 * Real.sqrt (1 + x₁ t ^ 2)) ^ 2 = 1 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    have hpos_p : 0 < γ t 1 * Real.sqrt (1 + x₁ t ^ 2) :=
      mul_pos (h1_pos_all t ht) (Real.sqrt_pos.mpr (by positivity))
    have hpeq : γ t 1 * Real.sqrt (1 + x₁ t ^ 2) = 1 := by nlinarith
    exact (eq_div_of_mul_eq (Real.sqrt_pos.mpr (by positivity)).ne' hpeq).symm
  have h0_lim : Tendsto (fun t ↦ γ t 0) atTop (𝓝 (-(1 / Real.sqrt 2))) := by
    have hmul := hx1_lim.mul h1_lim
    rw [neg_one_mul] at hmul
    exact hmul.congr' (eventually_ge_atTop 0 |>.mono fun t ht ↦
      div_mul_cancel₀ _ (h1_pos_all t ht).ne')
  have h2_lim : Tendsto (fun t ↦ γ t 2) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun t ↦ (h2 t).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t ↦ (γ t 0 + 1 / Real.sqrt 2) ^ 2 +
      (γ t 1 - 1 / Real.sqrt 2) ^ 2 + (γ t 2) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t ↦ (γ t 0 + 1 / Real.sqrt 2) ^ 2) atTop (𝓝 0) := by
      simpa using (h0_lim.add_const (1 / Real.sqrt 2)).pow 2
    have h1 : Tendsto (fun t ↦ (γ t 1 - 1 / Real.sqrt 2) ^ 2) atTop (𝓝 0) := by
      simpa using (h1_lim.sub_const (1 / Real.sqrt 2)).pow 2
    have h2' : Tendsto (fun t ↦ (γ t 2) ^ 2) atTop (𝓝 0) := by
      simpa using h2_lim.pow 2
    simpa using (h0.add h1).add h2'
  have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hrt
  refine hrt.congr fun t ↦ ?_
  dsimp only [γ]
  rw [EuclideanSpace.norm_eq]
  simp only [Function.comp_apply, PiLp.sub_apply, PiLp.neg_apply, Real.norm_eq_abs, sq_abs,
    Fin.sum_univ_three, equatorP3_zero, equatorP3_one, equatorP3_two]
  congr 1; ring

/-! ### 2. Backward $\alpha$-Limit Classification Theorem on `basinP1Lower` -/

/-- Every point `X ∈ r.basinP1Lower` has a nonempty `atBot` $\omega$-limit set contained in
`{equatorP3, -equatorP2, -equatorP1}` (in fact equal to one of those three singletons, with
convergence to that equilibrium as $t \to -\infty$). -/
theorem omegaLimit_atBot_subset_of_mem_basinP1Lower {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ r.basinP1Lower) :
    (omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X}).Nonempty ∧
      omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} ⊆
        ({equatorP3, -equatorP2, -equatorP1} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ((omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} = {equatorP3} ∧
          Tendsto (r.sphereSol X) atBot (𝓝 equatorP3)) ∨
        (omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} = {-equatorP2} ∧
          Tendsto (r.sphereSol X) atBot (𝓝 (-equatorP2))) ∨
        (omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} = {-equatorP1} ∧
          Tendsto (r.sphereSol X) atBot (𝓝 (-equatorP1)))) := by
  obtain ⟨hk1, _⟩ := supercritical_saddle_data hr hgen hcap
  obtain ⟨hX1, hc_lt_all, _⟩ := mem_basinP1Lower_iff.mp hX
  obtain ⟨hX1_U, _⟩ := mem_basinP1_iff.mp hX1
  have hU : ∀ t : ℝ, r.sphereSol X t ∈ upperHemisphere := r.sphereSol_mem_upperHemisphere hX1_U
  have hS : X ∈ poincareSphere := (mem_upperHemisphere_iff.mp hX1_U).1
  obtain ⟨hne, hsubS, hcl, hinv⟩ := r.sphereSol_omegaLimit_atBot_props hS
  let Ω := omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X}
  have h0_nn : ∀ Y ∈ Ω, 0 ≤ Y 2 := fun Y hY ↦
    (isClosed_le continuous_const (EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous).closure_subset_iff.mpr
      (by rintro _ ⟨t, _, _, rfl, rfl⟩; exact (mem_upperHemisphere_iff.mp (hU t)).2.le)
      (omegaLimit_subset_closure_image2 atBot (fun t Y ↦ r.sphereSol Y t) {X}
        (Iic_mem_atBot 0) hY)
  have hnot_P1 : equatorP1 ∉ Ω := r.notMem_omegaLimit_atBot_of_isSphereStableOn hS
    (fun heq ↦ by linarith [(mem_upperHemisphere_iff.mp hX1_U).2, heq ▸ equatorP1_two])
    ((isSphereAsymptoticallyStableOn_def _ _ _).mp
      (isSphereAsymptoticallyStableOn_equatorP1_of_supercritical hr hgen hcap)).1
  have hnot_negP3 : -equatorP3 ∉ Ω := r.notMem_omegaLimit_atBot_of_isSphereStableOn hS
    (fun heq ↦ by
      have h2 := (mem_upperHemisphere_iff.mp hX1_U).2
      rw [heq] at h2; simp [equatorP3_two] at h2)
    ((isSphereAsymptoticallyStableOn_def _ _ _).mp
      (isSphereAsymptoticallyStableOn_antipode_P3 hr hgen)).1
  have hnot_P2 : equatorP2 ∉ Ω := fun hP2 ↦ by
    obtain ⟨hlim, _⟩ := r.omegaLimit_atBot_eq_singleton_of_mem_bwd_asympStable
      (isSphereAsymptoticallyStableOn_neg_upper_equatorP2 hr hgen)
      (fun t _ ↦ ⟨(mem_upperHemisphere_iff.mp (hU t)).1,
        (mem_upperHemisphere_iff.mp (hU t)).2.le⟩) hP2
    have h1_lim : Tendsto (fun t ↦ r.sphereSol X t 1) atBot (𝓝 1) := by
      simpa [Function.comp_def] using ((EuclideanSpace.proj (1 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto _).comp hlim
    have h2_lim : Tendsto (fun t ↦ r.sphereSol X t 2) atBot (𝓝 0) := by
      simpa [Function.comp_def] using ((EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto _).comp hlim
    obtain ⟨t, ht⟩ := eventually_atBot.mp <|
      (h1_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (h2_lim.eventually (Ioo_mem_nhds
        (sub_lt_self 0 (by positivity : (0 : ℝ) < 1 / (2 * (|r.stationaryPt.2| + 1))))
        (by positivity : (0 : ℝ) < 1 / (2 * (|r.stationaryPt.2| + 1)))))
    have ht1' := (ht t le_rfl).1
    have ht2' := (ht t le_rfl).2
    have hc_big : r.stationaryPt.2 < (centralProj (r.sphereSol X t)).2 := by
      rw [centralProj_snd, lt_div_iff₀ (mem_upperHemisphere_iff.mp (hU t)).2]
      have hden : r.sphereSol X t 2 * (|r.stationaryPt.2| + 1) < 1 / 2 := by
        have hlt := ht2'.2
        calc r.sphereSol X t 2 * (|r.stationaryPt.2| + 1)
            < (1 / (2 * (|r.stationaryPt.2| + 1))) * (|r.stationaryPt.2| + 1) :=
              mul_lt_mul_of_pos_right hlt (by positivity)
          _ = 1 / 2 := by field_simp [(by positivity : |r.stationaryPt.2| + 1 ≠ 0)]
      nlinarith [le_abs_self r.stationaryPt.2, (mem_upperHemisphere_iff.mp (hU t)).2]
    linarith [hc_lt_all t]
  have hnot_P0 : liftUpperHemisphere r.stationaryPt ∉ Ω :=
    r.lift_stationaryPt_notMem_omegaLimit_of_mem_basinP1Lower hr hgen hcap hX
  have hnot_upper : ∀ Y ∈ Ω, Y ∉ upperHemisphere := fun Y hY hYU ↦ by
    have htrich := r.sphere_upper_hemisphere_trichotomy hr hgen hcap
    have hmem := hYU; rw [← htrich.1] at hmem
    rcases hmem with (h1 | h0) | h3
    · exact hnot_P1 (hcl.mem_of_tendsto (mem_basinP1_iff.mp h1).2
        (Eventually.of_forall fun t ↦ hinv Y hY t))
    · exact hnot_P0 (hcl.mem_of_tendsto (mem_stableManifoldP0_iff.mp h0).2
        (Eventually.of_forall fun t ↦ hinv Y hY t))
    · exact hnot_negP3 (hcl.mem_of_tendsto (mem_basinNegP3_iff.mp h3).2
        (Eventually.of_forall fun t ↦ hinv Y hY t))
  have h2_eq : ∀ Y ∈ Ω, Y 2 = 0 := fun Y hY ↦
    le_antisymm (not_lt.mp fun hgt ↦
      hnot_upper Y hY (mem_upperHemisphere_iff.mpr ⟨hsubS hY, hgt⟩)) (h0_nn Y hY)
  have hsub3 : Ω ⊆ {equatorP3, -equatorP2, -equatorP1} := fun Y hY ↦ by
    by_contra hnot3
    have hY_S := hsubS hY
    have hY_2 := h2_eq Y hY
    have hn := mem_poincareSphere_iff.mp hY_S; rw [hY_2, zero_pow two_ne_zero, add_zero] at hn
    have hne0 : Y 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, zero_add] at hn
      rcases sq_eq_one_iff.mp hn with h | h
      · exact hnot_P2 ((show Y = equatorP2 by ext i; fin_cases i <;> simp [h0, h, hY_2]) ▸ hY)
      · exact hnot3 (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h, hY_2])))
    have hne1 : Y 1 ≠ 0 := fun h1 ↦ by
      rw [h1, zero_pow two_ne_zero, add_zero] at hn
      rcases sq_eq_one_iff.mp hn with h | h
      · exact hnot_P1 ((show Y = equatorP1 by ext i; fin_cases i <;> simp [h, h1, hY_2]) ▸ hY)
      · exact hnot3 (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h, h1, hY_2])))
    have hnesum : Y 0 + Y 1 ≠ 0 := fun hs0 ↦ by
      have hX1 : Y 1 = -Y 0 := by linarith
      have hsq : Y 0 ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        rw [hX1, neg_sq] at hn
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact hnot3 (Or.inl (by ext i; fin_cases i <;> simp [h, hX1, hY_2]))
      · exact hnot_negP3 ((show Y = -equatorP3 by
          ext i; fin_cases i <;> simp [h, hX1, hY_2]) ▸ hY)
    rcases lt_or_gt_of_ne hne0 with h0n | h0p
    · rcases lt_or_gt_of_ne hne1 with h1n | h1p
      · have hneg := r.sphereField_equator_arc_tendsto_equatorP1 hk1 (r.hasDerivAt_sphereSol (-Y))
          (by simpa [r.sphereSol_zero, poincareSphere_def] using hY_S)
          (by simp [r.sphereSol_zero, hY_2]) (by simp [r.sphereSol_zero, h0n])
          (by simp only [r.sphereSol_zero, PiLp.neg_apply, neg_neg]; linarith)
        have hbot_eq : Tendsto (r.sphereSol Y) atBot (𝓝 (-equatorP1)) :=
          (hneg.2.neg.comp tendsto_neg_atBot_atTop).congr fun t ↦ by
            rw [Function.comp_apply, r.sphereSol_neg_rev, neg_neg, neg_neg]
        have hmem_negP1 : -equatorP1 ∈ Ω :=
          hcl.mem_of_tendsto hbot_eq (Eventually.of_forall fun t ↦ hinv Y hY t)
        have h_all := (r.omegaLimit_atBot_eq_singleton_of_mem_bwd_asympStable
          (r.bwd_isSphereAsymptoticallyStableOn_antipode
            (isSphereAsymptoticallyStableOn_equatorP1_of_supercritical hr hgen hcap))
          (fun t _ ↦ r.sphereSol_mem_poincareSphere hS t) hmem_negP1).2
        have hY_eq : Y = -equatorP1 := by
          have hY' : Y ∈ omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} := hY
          rw [h_all, mem_singleton_iff] at hY'; exact hY'
        exact hnot3 (Or.inr (Or.inr hY_eq))
      · rcases lt_or_gt_of_ne hnesum with hsn | hsp
        · have hneg := r.sphereField_equator_arc_tendsto_equatorP1 hk1
            (r.hasDerivAt_sphereSol (-Y))
            (by simpa [r.sphereSol_zero, poincareSphere_def] using hY_S)
            (by simp [r.sphereSol_zero, hY_2]) (by simp [r.sphereSol_zero, h0n])
            (by simp only [r.sphereSol_zero, PiLp.neg_apply, neg_neg]; linarith)
          have hbot_eq : Tendsto (r.sphereSol Y) atBot (𝓝 (-equatorP1)) :=
            (hneg.2.neg.comp tendsto_neg_atBot_atTop).congr fun t ↦ by
              rw [Function.comp_apply, r.sphereSol_neg_rev, neg_neg, neg_neg]
          have hmem_negP1 : -equatorP1 ∈ Ω :=
            hcl.mem_of_tendsto hbot_eq (Eventually.of_forall fun t ↦ hinv Y hY t)
          have h_all := (r.omegaLimit_atBot_eq_singleton_of_mem_bwd_asympStable
            (r.bwd_isSphereAsymptoticallyStableOn_antipode
              (isSphereAsymptoticallyStableOn_equatorP1_of_supercritical hr hgen hcap))
            (fun t _ ↦ r.sphereSol_mem_poincareSphere hS t) hmem_negP1).2
          have hY_eq : Y = -equatorP1 := by
            have hY' : Y ∈ omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} := hY
            rw [h_all, mem_singleton_iff] at hY'; exact hY'
          exact hnot3 (Or.inr (Or.inr hY_eq))
        · have hf := r.sphereField_equator_arc2_tendsto_neg_equatorP3 hk1 (Z := Y)
            hY_S hY_2 h0n h1p hsp
          exact hnot_negP3 (hcl.mem_of_tendsto hf (Eventually.of_forall fun t ↦ hinv Y hY t))
    · rcases lt_or_gt_of_ne hne1 with h1n | h1p
      · rcases lt_or_gt_of_ne hnesum with hsn | hsp
        · have hf := r.sphereField_equator_arc2_tendsto_neg_equatorP3 hk1 (Z := -Y)
            (by simpa [poincareSphere_def] using hY_S) (by simp [hY_2])
            (by simp [h0p]) (by simp [h1n]) (by simp only [PiLp.neg_apply]; linarith)
          have hbot_eq : Tendsto (r.sphereSol Y) atBot (𝓝 equatorP3) := by
            have h1 : Tendsto (fun t ↦ -r.sphereSol (-Y) t) atTop (𝓝 equatorP3) := by
              simpa using hf.neg
            exact (h1.comp tendsto_neg_atBot_atTop).congr fun t ↦ by
              rw [Function.comp_apply, r.sphereSol_neg_rev, neg_neg, neg_neg]
          have hmem_P3 : equatorP3 ∈ Ω :=
            hcl.mem_of_tendsto hbot_eq (Eventually.of_forall fun t ↦ hinv Y hY t)
          have h_all := (r.omegaLimit_atBot_eq_singleton_of_mem_bwd_asympStable
            (isSphereAsymptoticallyStableOn_neg_equatorP3 hr hgen)
            (fun t _ ↦ r.sphereSol_mem_poincareSphere hS t) hmem_P3).2
          have hY_eq : Y = equatorP3 := by
            have hY' : Y ∈ omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} := hY
            rw [h_all, mem_singleton_iff] at hY'; exact hY'
          exact hnot3 (Or.inl hY_eq)
        · have hf := (r.sphereField_equator_arc_tendsto_equatorP1 hk1 (r.hasDerivAt_sphereSol Y)
            (by rwa [r.sphereSol_zero]) (by simp [r.sphereSol_zero, hY_2])
            (by simp [r.sphereSol_zero, h0p]) (by simp only [r.sphereSol_zero]; linarith)).2
          exact hnot_P1 (hcl.mem_of_tendsto hf (Eventually.of_forall fun t ↦ hinv Y hY t))
      · have hf := (r.sphereField_equator_arc_tendsto_equatorP1 hk1 (r.hasDerivAt_sphereSol Y)
          (by rwa [r.sphereSol_zero]) (by simp [r.sphereSol_zero, hY_2])
          (by simp [r.sphereSol_zero, h0p]) (by simp only [r.sphereSol_zero]; linarith)).2
        exact hnot_P1 (hcl.mem_of_tendsto hf (Eventually.of_forall fun t ↦ hinv Y hY t))
  refine ⟨hne, hsub3, ?_⟩
  by_cases hP3 : equatorP3 ∈ Ω
  · exact Or.inl ((r.omegaLimit_atBot_eq_singleton_of_mem_bwd_asympStable
      (isSphereAsymptoticallyStableOn_neg_equatorP3 hr hgen)
      (fun t _ ↦ r.sphereSol_mem_poincareSphere hS t) hP3).elim
      fun hl ho ↦ ⟨ho, hl⟩)
  · by_cases hnegP1 : -equatorP1 ∈ Ω
    · exact Or.inr (Or.inr ((r.omegaLimit_atBot_eq_singleton_of_mem_bwd_asympStable
        (r.bwd_isSphereAsymptoticallyStableOn_antipode
          (isSphereAsymptoticallyStableOn_equatorP1_of_supercritical hr hgen hcap))
        (fun t _ ↦ r.sphereSol_mem_poincareSphere hS t) hnegP1).elim
        fun hl ho ↦ ⟨ho, hl⟩))
    · have hsub_P2 : Ω ⊆ {-equatorP2} := fun Y hY ↦ by
        rcases hsub3 hY with rfl | rfl | rfl
        · exact absurd hY hP3
        · exact mem_singleton (-equatorP2)
        · exact absurd hY hnegP1
      have h_eq_P2 : Ω = {-equatorP2} := by
        obtain ⟨Y, hY⟩ := hne
        have hY_eq := mem_singleton_iff.mp (hsub_P2 hY)
        exact Subset.antisymm hsub_P2 (singleton_subset_iff.mpr (hY_eq ▸ hY))
      have hlim_P2 : Tendsto (r.sphereSol X) atBot (𝓝 (-equatorP2)) := by
        rw [_root_.tendsto_nhds]
        intro s hs hmem
        have hev := eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset
          (f := atBot) (ϕ := fun t Y ↦ r.sphereSol Y t) (s := {X}) isCompact_poincareSphere
          (Eventually.of_forall fun t Z (hZ : Z = X) ↦ hZ ▸ r.sphereSol_mem_poincareSphere hS t)
          hs (by rw [show omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} = {-equatorP2} from
            h_eq_P2]; exact singleton_subset_iff.mpr hmem)
        exact hev.mono fun t ht ↦ ht rfl
      exact Or.inr (Or.inl ⟨h_eq_P2, hlim_P2⟩)

end ReactionRates

end Papers.arxiv_2101_05532
