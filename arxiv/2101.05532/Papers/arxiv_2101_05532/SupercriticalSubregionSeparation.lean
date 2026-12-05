module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.OmegaLimit
public import Papers.arxiv_2101_05532.PoincareCharts
public import Papers.arxiv_2101_05532.Qualitative
public import Papers.arxiv_2101_05532.SupercriticalBasins
public import Papers.arxiv_2101_05532.SupercriticalFlow
public import Papers.arxiv_2101_05532.SupercriticalSubregions

import PaperLib.Topology.JordanCurve.Enclosure
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2101_05532.ChartU1Equilibria
import Papers.arxiv_2101_05532.SubcriticalLyapunov
import Papers.arxiv_2101_05532.SupercriticalAlphaLimits
import Papers.arxiv_2101_05532.SupercriticalAlphaWitnesses
import Papers.arxiv_2101_05532.SupercriticalJordanCurve
import Papers.arxiv_2101_05532.SupercriticalPortrait
import Papers.arxiv_2101_05532.SupercriticalTraps
import TauCeti.Topology.JordanCurve.Basic

/-!
# Topological Separation of `basinP1` into Subregions and Complete §6 Remark

Topological openness and separation of `basinP1 \ Set.range γ₀` into the two nonempty, open,
disjoint subregions `basinP1Upper` and `basinP1Lower` by the distinguished trajectory
$\gamma_0 : P_0 \to P_1$, completing the §6 Remark (`openMM1.tex`, lines 740--742) together with
full backward $\alpha$-limit characterization on both subregions.

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.isOpen_basinP1Upper_upperHemisphere`,
  `Papers.arxiv_2101_05532.ReactionRates.isOpen_basinP1Lower_upperHemisphere`.
* `Papers.arxiv_2101_05532.ReactionRates.distinguishedTrajectory_separates_basinP1`.
* `Papers.arxiv_2101_05532.ReactionRates.supercritical_basinP1_subregions`.

## Source correspondence

* `openMM1.tex` §6, Remark (lines 740--742): topological separation of the $P_1$-basin by the
  distinguished trajectory $\gamma_0$, `{equatorP2}` $\alpha$-limit on the upper subregion,
  and `{-equatorP1, -equatorP2, equatorP3}` $\alpha$-limit classification with `equatorP3` and
  `-equatorP1` witnesses on the lower subregion.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function Matrix MeasureTheory Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

namespace ReactionRates

/-! ### 1. Asymptotic $c(t) \to e_T$ on `basinP1` and Jordan Separation -/

private lemma tendsto_centralProj_snd_eT_of_mem_basinP1 {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ r.basinP1) :
    Tendsto (fun t ↦ (centralProj (r.sphereSol X t)).2) atTop (𝓝 r.eT) := by
  obtain ⟨hk1, _⟩ := supercritical_saddle_data hr hgen hcap
  obtain ⟨hX_U, hX_top⟩ := mem_basinP1_iff.mp hX
  let γ := r.sphereSol X
  have hU : ∀ t, γ t ∈ upperHemisphere := r.sphereSol_mem_upperHemisphere hX_U
  have hS : ∀ t, γ t ∈ poincareSphere := fun t ↦ (mem_upperHemisphere_iff.mp (hU t)).1
  have h2 : ∀ t, 0 < γ t 2 := fun t ↦ (mem_upperHemisphere_iff.mp (hU t)).2
  have hcγ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t ↦ (r.hasDerivAt_sphereSol X t).continuousAt
  have hγ0_lim : Tendsto (fun t ↦ γ t 0) atTop (𝓝 1) := by
    have ht := ((EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto equatorP1).comp hX_top
    simpa [γ, Function.comp_def] using ht
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (hγ0_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let q : ℝ → ℝ := fun s ↦ γ (max s 0 + T₀) 0
  have hq_cont : Continuous q := (EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      (hcγ.comp ((continuous_id.max continuous_const).add continuous_const))
  have hq_lb : ∀ s : ℝ, 1 / 2 ≤ q s := fun s ↦ hT₀ (max s 0 + T₀) (by linarith [le_max_right s 0])
  let φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, q s
  have hφ' : ∀ t : ℝ, HasStrictDerivAt φ (q t) t := fun t ↦
    intervalIntegral.integral_hasStrictDerivAt_right (hq_cont.intervalIntegrable 0 t)
      (hq_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hq_cont.continuousAt
  have hφ_top : Tendsto φ atTop atTop :=
    tendsto_atTop_mono' atTop (f₁ := fun t ↦ (1 / 2 : ℝ) * t)
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ by
        have hm := intervalIntegral.integral_mono_on ht
          (intervalIntegrable_const (μ := volume) (c := (1 / 2 : ℝ)))
          (hq_cont.intervalIntegrable 0 t) fun s _ ↦ hq_lb s
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm, φ] using hm)
      (Tendsto.const_mul_atTop (by norm_num) tendsto_id)
  have hφ_bot : Tendsto φ atBot atBot :=
    tendsto_atBot_mono' atBot (f₁ := fun t ↦ (1 / 2 : ℝ) * t)
      (eventually_le_atBot 0 |>.mono fun t ht ↦ by
        have hm := intervalIntegral.integral_mono_on ht
          (intervalIntegrable_const (μ := volume) (c := (1 / 2 : ℝ)))
          (hq_cont.intervalIntegrable t 0) fun s _ ↦ hq_lb s
        have hsym : φ t = -∫ s in t..(0 : ℝ), q s := intervalIntegral.integral_symm t 0
        simp only [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at hm
        linarith)
      (Tendsto.const_mul_atBot (by norm_num) tendsto_id)
  obtain ⟨S, hS_strict, hφS, hSφ, _, hS_top, hSd⟩ := exists_inv_global
    (fun t ↦ (hφ' t).hasDerivAt)
    (fun t ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hq_lb t)) hφ_bot hφ_top
  have hφ0 : φ 0 = 0 := intervalIntegral.integral_same
  have hS_nn : ∀ σ ≥ 0, 0 ≤ S σ := fun σ hσ ↦ by
    have hS0 : S 0 = 0 := by have h := hSφ 0; rwa [hφ0] at h
    exact hS0 ▸ hS_strict.monotone hσ
  let u : ℝ → ℝ × ℝ := fun σ ↦ projChartU1 (γ (S σ + T₀))
  have hu_d : ∀ σ ∈ Ici (0 : ℝ), HasDerivWithinAt u (r.poincareU1Field (u σ)) (Ici 0) σ :=
    fun σ hσ ↦ by
      have hpos0 : ∀ s ∈ Ici (0 : ℝ), γ (s + T₀) 0 ≠ 0 := fun s hs ↦
        ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
          (hT₀ (s + T₀) (by linarith [show 0 ≤ s from hs]))).ne'
      have hd_sh : ∀ s ∈ Ici (0 : ℝ),
          HasDerivWithinAt (fun τ ↦ γ (τ + T₀)) (r.sphereField (γ (s + T₀))) (Ici 0) s :=
        fun s _ ↦ (((r.hasDerivAt_sphereSol X (s + T₀)).scomp s
          ((hasDerivAt_id s).add_const T₀)).congr_deriv (one_smul _ _)).hasDerivWithinAt
      have hconj := r.hasDerivWithinAt_projChartU1_of_sphereField (J := Ici 0)
        (fun s _ ↦ hS (s + T₀)) hpos0 hd_sh (hS_nn σ hσ)
      refine (hconj.scomp σ (hSd σ).hasDerivWithinAt (fun s hs ↦ hS_nn s hs)).congr_deriv ?_
      dsimp only [q, u]; rw [max_eq_left (hS_nn σ hσ), smul_smul,
        inv_mul_cancel₀ ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
          (hT₀ (S σ + T₀) (by linarith [hS_nn σ hσ]))).ne', one_smul]
  have hu2_ne : (u 0).2 ≠ 0 := by
    rw [show u 0 = projChartU1 (γ (S 0 + T₀)) from rfl, projChartU1_snd]
    exact div_ne_zero (h2 _).ne'
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
        (hT₀ (S 0 + T₀) (by linarith [hS_nn 0 le_rfl]))).ne'
  have hu_lim : Tendsto u atTop (𝓝 (0, 0)) := by
    have hγS : Tendsto (fun σ ↦ γ (S σ + T₀)) atTop (𝓝 equatorP1) :=
      hX_top.comp (hS_top.atTop_add tendsto_const_nhds)
    have hcU1 : ContinuousAt projChartU1 equatorP1 := by
      have hc (i : Fin 3) : ContinuousAt (fun Z : EuclideanSpace ℝ (Fin 3) ↦ Z i) equatorP1 :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt
      rw [show projChartU1 = fun Z : EuclideanSpace ℝ (Fin 3) ↦ (Z 1 / Z 0, Z 2 / Z 0) from
        funext projChartU1_def]
      exact ((hc 1).div (hc 0) (by simp)).prodMk ((hc 2).div (hc 0) (by simp))
    have heq0 : projChartU1 equatorP1 = (0, 0) := by ext <;> simp
    dsimp only [u]
    simpa only [Function.comp_def, heq0] using hcU1.tendsto.comp hγS
  have htan := r.tendsto_poincareU1_tangent_atTop hk1 hu_d hu2_ne hu_lim
  have hc_sub : Tendsto (fun σ ↦ (centralProj (γ (S σ + T₀))).2 - r.eT) atTop (𝓝 0) := by
    refine htan.congr' (eventually_ge_atTop 0 |>.mono fun σ hσ ↦ ?_)
    have h0ne : γ (S σ + T₀) 0 ≠ 0 :=
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
        (hT₀ (S σ + T₀) (by linarith [hS_nn σ hσ]))).ne'
    have h2ne : γ (S σ + T₀) 2 ≠ 0 := (h2 _).ne'
    simp only [u, projChartU1_fst, projChartU1_snd, centralProj_snd]
    field_simp [h0ne, h2ne]
  have hc_sh : Tendsto (fun t ↦ (centralProj (γ (t + T₀))).2 - r.eT) atTop (𝓝 0) :=
    (hc_sub.comp hφ_top).congr fun t ↦ by simp [hSφ t]
  have hc_lim : Tendsto (fun t ↦ (centralProj (γ (t + T₀))).2) atTop (𝓝 r.eT) := by
    simpa using hc_sh.add_const r.eT
  exact (hc_lim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -T₀)))).congr
    fun t ↦ by simp [γ]

private lemma jordan_separation_of_basinP1 {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) {γ₀ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hU₀ : ∀ t : ℝ, γ₀ t ∈ upperHemisphere)
    (hd₀ : ∀ t : ℝ, HasDerivAt γ₀ (r.sphereField (γ₀ t)) t)
    (hbot₀ : Tendsto γ₀ atBot (𝓝 (liftUpperHemisphere r.stationaryPt)))
    (htop₀ : Tendsto γ₀ atTop (𝓝 equatorP1)) :
    IsOpen ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Upper) ∧
      IsOpen ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Lower) := by
  obtain ⟨C, hC, hIn_sub_ball, hw₀_in_C, ⟨δ₀, hδ₀, hball_compl⟩, ⟨M_s, hMs_1, hMs_2⟩,
    hrange_0, hUpper_compl, hLower_out, hNeg3_out, hStable_dich⟩ :=
    r.supercritical_jordanCurve_props hr hgen hcap hU₀ hd₀ hbot₀ htop₀
  let P₀ := r.stationaryPt
  let w₀ : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I
  have hw₀_cl : w₀ ∈ closure (TauCeti.jordanInside C) :=
    frontier_subset_closure (hC.frontier_jordanInside.symm ▸ hw₀_in_C)
  obtain ⟨z_in, hz_in, hz_dist⟩ := Metric.mem_closure_iff.mp hw₀_cl δ₀ hδ₀
  have hball_in : ball w₀ δ₀ ∩ ball (0 : ℂ) 1 ⊆ TauCeti.jordanInside C :=
    isPreconnected_compl_subset_jordanInside hC
      ((convex_ball w₀ δ₀).inter (convex_ball (0 : ℂ) 1)).isPreconnected hball_compl
      ⟨by simpa [dist_comm] using hz_dist, hIn_sub_ball hz_in⟩ hz_in
  have hdiag_lim : Tendsto (fun R : ℝ ↦ projDisk (liftUpperHemisphere (R, R))) atTop (𝓝 w₀) := by
    have h0 : Tendsto (fun R : ℝ ↦ R / Real.sqrt (1 + R ^ 2 + R ^ 2)) atTop
        (𝓝 (1 / Real.sqrt 2)) := by
      have hsq : Tendsto (fun R : ℝ ↦ Real.sqrt ((1 / R) ^ 2 + 2)) atTop (𝓝 (Real.sqrt 2)) := by
        have hlim : Tendsto (fun R : ℝ ↦ (1 / R) ^ 2 + 2) atTop (𝓝 2) := by
          simpa [one_div] using
            (tendsto_inv_atTop_zero.pow 2).add (tendsto_const_nhds (x := (2 : ℝ)))
        exact (Real.continuous_sqrt.tendsto 2).comp hlim
      have hinv := hsq.inv₀ (Real.sqrt_pos.mpr two_pos).ne'
      rw [one_div]
      refine hinv.congr' (eventually_gt_atTop 0 |>.mono fun R hR ↦ ?_)
      dsimp only
      have h1 : 1 + R ^ 2 + R ^ 2 = R ^ 2 * ((1 / R) ^ 2 + 2) := by field_simp [hR.ne']; ring
      rw [h1, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le, div_mul_eq_div_div,
        div_self hR.ne']
      simp only [one_div]
    have hp : Tendsto (fun R : ℝ ↦ ((R / Real.sqrt (1 + R ^ 2 + R ^ 2) : ℝ) : ℂ) +
        ((R / Real.sqrt (1 + R ^ 2 + R ^ 2) : ℝ) : ℂ) * Complex.I) atTop (𝓝 w₀) :=
      (Complex.continuous_ofReal.tendsto _ |>.comp h0).add
        ((Complex.continuous_ofReal.tendsto _ |>.comp h0).mul tendsto_const_nhds)
    refine hp.congr fun R ↦ ?_
    rw [projDisk_def, liftUpperHemisphere_zero, liftUpperHemisphere_one]
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (max (max M_s P₀.1) P₀.2 + 1)).and
      (hdiag_lim.eventually (ball_mem_nhds w₀ hδ₀)))
  obtain ⟨_, hR_ball⟩ := hR R le_rfl
  have hR_in : projDisk (liftUpperHemisphere (R, R)) ∈ TauCeti.jordanInside C :=
    hball_in ⟨hR_ball, projDisk_mem_ball_of_upperHemisphere
      (liftUpperHemisphere_mem_upperHemisphere _)⟩
  have hR_gt_Ms : M_s < R := by linarith [le_max_left M_s P₀.1, le_max_left (max M_s P₀.1) P₀.2]
  have hR_gt_s0 : P₀.1 < R := by linarith [le_max_right M_s P₀.1, le_max_left (max M_s P₀.1) P₀.2]
  have hR_gt_c0 : P₀.2 < R := by linarith [le_max_right (max M_s P₀.1) P₀.2]
  have hseg_compl : (fun c : ℝ ↦ projDisk (liftUpperHemisphere (R, c))) '' Icc P₀.2 R ⊆ Cᶜ := by
    rintro _ ⟨c, hc, rfl⟩
    exact hMs_1 c hc.1 R hR_gt_Ms
  have hc_seg : ContinuousOn (fun c : ℝ ↦ projDisk (liftUpperHemisphere (R, c))) (Icc P₀.2 R) :=
    (continuous_projDisk.comp (contDiff_liftUpperHemisphere.continuous.comp
      (continuous_const.prodMk continuous_id))).continuousOn
  have hRc0_in : projDisk (liftUpperHemisphere (R, P₀.2)) ∈ TauCeti.jordanInside C :=
    (isPreconnected_compl_subset_jordanInside hC ((isConnected_Icc hR_gt_c0.le).isPreconnected.image
      _ hc_seg) hseg_compl ⟨R, right_mem_Icc.mpr hR_gt_c0.le, rfl⟩ hR_in)
      ⟨P₀.2, left_mem_Icc.mpr hR_gt_c0.le, rfl⟩
  have hray_compl : (fun s : ℝ ↦ projDisk (liftUpperHemisphere (s, P₀.2))) '' Ioi P₀.1 ⊆ Cᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    exact hMs_2 s hs
  have hc_ray : ContinuousOn (fun s : ℝ ↦ projDisk (liftUpperHemisphere (s, P₀.2))) (Ioi P₀.1) :=
    (continuous_projDisk.comp (contDiff_liftUpperHemisphere.continuous.comp
      (continuous_id.prodMk continuous_const))).continuousOn
  have hray_in : ∀ s > P₀.1, projDisk (liftUpperHemisphere (s, P₀.2)) ∈ TauCeti.jordanInside C :=
    fun s hs ↦ (isPreconnected_compl_subset_jordanInside hC (isPreconnected_Ioi.image _ hc_ray)
      hray_compl ⟨R, hR_gt_s0, rfl⟩ hRc0_in) ⟨s, hs, rfl⟩
  have htrich := r.sphere_upper_hemisphere_trichotomy hr hgen hcap
  have hUpper_iff : ∀ X : EuclideanSpace ℝ (Fin 3),
      X ∈ r.basinP1Upper ↔ X ∈ upperHemisphere ∧ projDisk X ∈ TauCeti.jordanInside C := by
    intro X
    constructor
    · intro hXup
      obtain ⟨hX1, t₀, _, hc₀⟩ := mem_basinP1Upper_iff.mp hXup
      obtain ⟨hX1_U, _⟩ := mem_basinP1_iff.mp hX1
      have hc_lim := r.tendsto_centralProj_snd_eT_of_mem_basinP1 hr hgen hcap hX1
      obtain ⟨_, _, _, _, _, hc_gt, _, _, _, _, _⟩ := supercritical_saddle_data hr hgen hcap
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hc_lim.eventually (Iio_mem_nhds hc_gt))
      let t₁ : ℝ := max T₁ (t₀ + 1)
      have ht₁ : t₀ < t₁ := lt_of_lt_of_le (lt_add_one t₀) (le_max_right _ _)
      have hct1 : (centralProj (r.sphereSol X t₁)).2 < r.stationaryPt.2 :=
        hT₁ t₁ (le_max_left _ _)
      let γ := r.sphereSol X
      have hU : ∀ t, γ t ∈ upperHemisphere := r.sphereSol_mem_upperHemisphere hX1_U
      have hc_cont : Continuous (fun t ↦ (centralProj (γ t)).2) :=
        continuous_snd.comp (continuous_centralProj_of_upperHemisphere hU
          (continuous_iff_continuousAt.mpr fun t ↦ (r.hasDerivAt_sphereSol X t).continuousAt))
      obtain ⟨t_star, _, ht_star⟩ := intermediate_value_Icc' ht₁.le hc_cont.continuousOn
        ⟨hct1.le, hc₀.le⟩
      have hs_star : P₀.1 < (centralProj (γ t_star)).1 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with hs_eq | hs_lt
        · have hP0 : γ t_star = liftUpperHemisphere P₀ := by
            have hUt := mem_upperHemisphere_iff.mp (hU t_star)
            rw [← liftUpperHemisphere_centralProj hUt.1 hUt.2, Prod.ext hs_eq ht_star]
          exact disjoint_left.mp htrich.2.1 ((r.sphereSol_mem_basinP1_iff hX1_U t_star).mpr hX1)
            ((show r.sphereSol X t_star = liftUpperHemisphere r.stationaryPt from hP0) ▸
              r.lift_stationaryPt_mem_stableManifoldP0 hr hgen)
        · exact disjoint_left.mp htrich.2.2.1 ((r.sphereSol_mem_basinP1_iff hX1_U t_star).mpr hX1)
            (r.tendsto_sphereSol_negP3_of_nw hr hgen hcap (hU t_star)
              (Or.inr (Or.inr ⟨hs_lt, ht_star⟩)))
      have hUt_star := mem_upperHemisphere_iff.mp (hU t_star)
      have hγ_star : γ t_star = liftUpperHemisphere ((centralProj (γ t_star)).1, P₀.2) := by
        rw [← ht_star, Prod.mk.eta, liftUpperHemisphere_centralProj hUt_star.1 hUt_star.2]
      have h_in_star : projDisk (γ t_star) ∈ TauCeti.jordanInside C :=
        hγ_star ▸ hray_in _ hs_star
      have hc_orb : Continuous (fun s : ℝ ↦ projDisk (r.sphereSol X s)) :=
        continuous_projDisk.comp (continuous_iff_continuousAt.mpr fun s ↦
          (r.hasDerivAt_sphereSol X s).continuousAt)
      have hsub := isPreconnected_compl_subset_jordanInside hC
        (isPreconnected_univ.image _ hc_orb.continuousOn) (hUpper_compl hXup)
        ⟨t_star, mem_univ t_star, rfl⟩ h_in_star
      exact ⟨hX1_U, hsub ⟨0, mem_univ 0, by simp [r.sphereSol_zero]⟩⟩
    · rintro ⟨hXU, hXin⟩
      have hX_nC : projDisk X ∉ C := (TauCeti.mem_jordanInside_iff.mp hXin).2
      have hX_nOut : projDisk X ∉ TauCeti.jordanOutside C :=
        disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside C) hXin
      have hmem := hXU; rw [← htrich.1] at hmem
      have hX1 : X ∈ r.basinP1 := by
        rcases hmem with (h1 | h0) | h3
        · exact h1
        · exact ((hStable_dich X h0).elim (fun h ↦ absurd h hX_nC) (fun h ↦ absurd h hX_nOut))
        · exact absurd (hNeg3_out X h3) hX_nOut
      obtain ⟨_, hfull, _, _, _⟩ :=
        r.basinP1_subregions_partition hr hgen hcap hU₀ hd₀ hbot₀ htop₀
      have hsub : X ∈ r.basinP1Upper ∪ Set.range γ₀ ∪ r.basinP1Lower := hfull.symm ▸ hX1
      rcases hsub with (hup | ⟨t, rfl⟩) | hlow
      · exact hup
      · exact absurd (hrange_0 t) hX_nC
      · exact absurd (hLower_out X hlow) hX_nOut
  have hLower_iff : ∀ X : EuclideanSpace ℝ (Fin 3),
      X ∈ r.basinP1Lower ↔ X ∈ r.basinP1 ∧ projDisk X ∈ TauCeti.jordanOutside C := by
    intro X
    constructor
    · intro hX
      exact ⟨(mem_basinP1Lower_iff.mp hX).1, hLower_out X hX⟩
    · rintro ⟨hX1, hXout⟩
      obtain ⟨_, hfull, _, _, _⟩ :=
        r.basinP1_subregions_partition hr hgen hcap hU₀ hd₀ hbot₀ htop₀
      have hsub : X ∈ r.basinP1Upper ∪ Set.range γ₀ ∪ r.basinP1Lower := hfull.symm ▸ hX1
      rcases hsub with (hup | ⟨t, rfl⟩) | hlow
      · exact absurd ((hUpper_iff X).mp hup).2
          (disjoint_right.mp (TauCeti.disjoint_jordanInside_jordanOutside C) hXout)
      · exact absurd (hrange_0 t) (disjoint_right.mp (TauCeti.disjoint_self_jordanOutside C) hXout)
      · exact hlow
  have ho_up : IsOpen ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      r.basinP1Upper) := by
    have heq : (Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Upper =
        (Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          (projDisk ⁻¹' TauCeti.jordanInside C) := by
      ext ⟨X, hX⟩; exact (hUpper_iff X).trans (and_iff_right hX)
    rw [heq]
    exact (hC.isOpen_jordanInside.preimage continuous_projDisk).preimage continuous_subtype_val
  have ho_low : IsOpen ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      r.basinP1Lower) := by
    have heq : (Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Lower =
        ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1) ∩
        ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          (projDisk ⁻¹' TauCeti.jordanOutside C)) := by
      ext ⟨X, hX⟩; exact hLower_iff X
    rw [heq]
    exact (r.isOpen_basinP1_upperHemisphere hr hgen hcap).inter
      ((hC.isOpen_jordanOutside.preimage continuous_projDisk).preimage continuous_subtype_val)
  exact ⟨ho_up, ho_low⟩

/-! ### 2. Openness, Separation by $\gamma_0$, and Complete §6 Remark Summary -/

/-- In the supercritical regime ($k_2 e_T < k_0$) under nonnegative generic parameters,
`basinP1Upper` is open in `upperHemisphere`. -/
theorem isOpen_basinP1Upper_upperHemisphere {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) :
    IsOpen ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Upper) := by
  obtain ⟨γ₀, hsp, hd, hbot, htop, _, _, _⟩ :=
    r.existsUnique_trajectory_stationaryPt_to_equatorP1 hr hgen hcap
  exact (r.jordan_separation_of_basinP1 hr hgen hcap
    (fun t ↦ mem_upperHemisphere_iff.mpr (hsp t)) hd hbot htop).1

/-- In the supercritical regime ($k_2 e_T < k_0$) under nonnegative generic parameters,
`basinP1Lower` is open in `upperHemisphere`. -/
theorem isOpen_basinP1Lower_upperHemisphere {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) :
    IsOpen ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Lower) := by
  obtain ⟨γ₀, hsp, hd, hbot, htop, _, _, _⟩ :=
    r.existsUnique_trajectory_stationaryPt_to_equatorP1 hr hgen hcap
  exact (r.jordan_separation_of_basinP1 hr hgen hcap
    (fun t ↦ mem_upperHemisphere_iff.mpr (hsp t)) hd hbot htop).2

/-- **§6 Remark (remaining claims) — Separation of `basinP1` by $\gamma_0$**: for any
distinguished heteroclinic trajectory `γ₀ : P₀ → P₁`, `basinP1 \ Set.range γ₀` splits into two
nonempty, open, disjoint, separated subregions `basinP1Upper` and `basinP1Lower`, `Set.range γ₀`
is closed in `basinP1`, every continuous path in `basinP1` from `basinP1Upper` to `basinP1Lower`
intersects `Set.range γ₀`, every point in `basinP1Upper` has `atBot` $\omega$-limit set
`{equatorP2}` (with $c(t) \to +\infty$), and every point in `basinP1Lower` has nonempty `atBot`
$\omega$-limit set contained in `{equatorP3, -equatorP2, -equatorP1}`, with witnesses realizing
both `{equatorP3}` and `{-equatorP1}`. -/
theorem distinguishedTrajectory_separates_basinP1 {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) {γ₀ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hU₀ : ∀ t : ℝ, γ₀ t ∈ upperHemisphere)
    (hd₀ : ∀ t : ℝ, HasDerivAt γ₀ (r.sphereField (γ₀ t)) t)
    (hbot₀ : Tendsto γ₀ atBot (𝓝 (liftUpperHemisphere r.stationaryPt)))
    (htop₀ : Tendsto γ₀ atTop (𝓝 equatorP1)) :
    r.basinP1Upper.Nonempty ∧ r.basinP1Lower.Nonempty ∧ (Set.range γ₀).Nonempty ∧
    r.basinP1 \ Set.range γ₀ = r.basinP1Upper ∪ r.basinP1Lower ∧
    Disjoint r.basinP1Upper r.basinP1Lower ∧
    IsOpen ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Upper) ∧
    IsOpen ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Lower) ∧
    IsClosed ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' Set.range γ₀) ∧
    Disjoint (closure ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Upper))
      ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Lower) ∧
    Disjoint ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Upper)
      (closure ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Lower)) ∧
    (∀ p : ℝ → EuclideanSpace ℝ (Fin 3),
      ContinuousOn p (Icc 0 1) → MapsTo p (Icc 0 1) r.basinP1 →
      p 0 ∈ r.basinP1Upper → p 1 ∈ r.basinP1Lower →
      ∃ t ∈ Ioo (0 : ℝ) 1, p t ∈ Set.range γ₀) ∧
    (∀ X ∈ r.basinP1Upper,
      Tendsto (r.sphereSol X) atBot (𝓝 equatorP2) ∧
      Tendsto (fun t ↦ (centralProj (r.sphereSol X t)).2) atBot atTop ∧
      omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} = {equatorP2}) ∧
    (∀ X ∈ r.basinP1Lower,
      (omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X}).Nonempty ∧
      omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} ⊆
        ({equatorP3, -equatorP2, -equatorP1} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    (∃ X ∈ r.basinP1Lower, omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} = {equatorP3}) ∧
    (∃ X ∈ r.basinP1Lower, omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} = {-equatorP1}) := by
  obtain ⟨hk1, _, _, _, _, hc_gt, _, _, _, _, hc_id⟩ := supercritical_saddle_data hr hgen hcap
  have hne_up : r.basinP1Upper.Nonempty := by
    let X₀ := liftUpperHemisphere (r.stationaryPt.1 + 1, r.stationaryPt.2)
    have hX₀_1 : X₀ ∈ r.basinP1 := r.tendsto_sphereSol_equatorP1_of_se hr hgen hcap
      (liftUpperHemisphere_mem_upperHemisphere _) (Or.inr ⟨by simp [X₀], by simp [X₀]⟩)
    obtain ⟨hX₀_U, _⟩ := mem_basinP1_iff.mp hX₀_1
    have hU : ∀ t, r.sphereSol X₀ t ∈ upperHemisphere := r.sphereSol_mem_upperHemisphere hX₀_U
    have hyd := centralProj_hasDerivAt_of_upperHemisphere hU (r.hasDerivAt_sphereSol X₀) 0
    have h1d := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hyd
    have h2d := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hyd).congr_deriv
      (by simp only [ContinuousLinearMap.coe_snd', Prod.smul_snd, smul_eq_mul, field_apply]; rfl)
    have h0_eq : centralProj (r.sphereSol X₀ 0) = (r.stationaryPt.1 + 1, r.stationaryPt.2) := by
      simp [X₀, r.sphereSol_zero]
    have hcd_neg :
        r.cDot (centralProj (r.sphereSol X₀ 0)).1 (centralProj (r.sphereSol X₀ 0)).2 < 0 := by
      rw [h0_eq, hc_id]
      simp only [sub_self, mul_zero, zero_sub, add_sub_cancel_left, mul_one, neg_lt_zero]
      exact mul_pos hk1 (sub_pos.mpr hc_gt)
    have hsl := ((hasDerivAt_iff_tendsto_slope.mp h2d).mono_left
      (nhdsWithin_mono 0 fun _ (hx : _ ∈ Iio 0) ↦ ne_of_lt hx)).eventually
      (Iio_mem_nhds (mul_neg_of_pos_of_neg (mem_upperHemisphere_iff.mp (hU 0)).2 hcd_neg))
    have hs_cont := (h1d.continuousAt.continuousWithinAt (s := Iio 0)).tendsto.eventually
      (Ioi_mem_nhds (by
        dsimp only [Function.comp_def]
        rw [ContinuousLinearMap.coe_fst', h0_eq]
        exact lt_add_one r.stationaryPt.1))
    obtain ⟨t₁, hslope, hs1, ht1⟩ := (hsl.and (hs_cont.and eventually_mem_nhdsWithin)).exists
    dsimp only [Function.comp_def] at hslope hs1
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hslope hs1
    rw [slope_def_field, sub_zero, h0_eq] at hslope
    have hm := mul_pos_of_neg_of_neg hslope (ht1 : t₁ < 0)
    rw [div_mul_cancel₀ _ (ht1 : t₁ < 0).ne, sub_pos] at hm
    exact ⟨X₀, mem_basinP1Upper_iff.mpr ⟨hX₀_1, t₁, hs1, hm⟩⟩
  obtain ⟨X₃, hX₃_mem, _, hX₃_omega⟩ :=
    r.exists_mem_basinP1Lower_omegaLimit_eq_equatorP3 hr hgen hcap
  obtain ⟨X₁, hX₁_mem, _, hX₁_omega⟩ :=
    r.exists_mem_basinP1Lower_omegaLimit_eq_neg_equatorP1 hr hgen hcap
  obtain ⟨hunion, hfull, hdisj_ul, hdisj_u0, hdisj_l0⟩ :=
    r.basinP1_subregions_partition hr hgen hcap hU₀ hd₀ hbot₀ htop₀
  obtain ⟨ho_up, ho_low⟩ := r.jordan_separation_of_basinP1 hr hgen hcap hU₀ hd₀ hbot₀ htop₀
  let incl : r.basinP1 → upperHemisphere := fun x ↦ ⟨x.1, (mem_basinP1_iff.mp x.2).1⟩
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  have ho_up_b : IsOpen ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      r.basinP1Upper) := ho_up.preimage hincl
  have ho_low_b : IsOpen ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      r.basinP1Lower) := ho_low.preimage hincl
  have hpre_d : Disjoint ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Upper)
      ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Lower) :=
    hdisj_ul.preimage Subtype.val
  have hcl_0 : IsClosed ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      Set.range γ₀) := by
    have heq : (Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' Set.range γ₀ =
        (((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Upper) ∪
          ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Lower))ᶜ := by
      ext ⟨X, hX1⟩; simp only [mem_compl_iff, mem_union, mem_preimage]
      constructor
      · rintro h0 (hup | hlow)
        · exact disjoint_left.mp hdisj_u0 hup h0
        · exact disjoint_left.mp hdisj_l0 hlow h0
      · intro hnot
        have hmem : X ∈ r.basinP1Upper ∪ Set.range γ₀ ∪ r.basinP1Lower := hfull.symm ▸ hX1
        rcases hmem with (hup | h0) | hlow
        · exact absurd (Or.inl hup) hnot
        · exact h0
        · exact absurd (Or.inr hlow) hnot
    rw [heq]; exact (ho_up_b.union ho_low_b).isClosed_compl
  have hsep1 : Disjoint
      (closure ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Upper))
      ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Lower) :=
    disjoint_compl_left.mono_left
      (closure_minimal hpre_d.subset_compl_right ho_low_b.isClosed_compl)
  have hsep2 : Disjoint ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Upper)
      (closure ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Lower)) :=
    disjoint_compl_right.mono_right
      (closure_minimal hpre_d.subset_compl_left ho_up_b.isClosed_compl)
  refine ⟨hne_up, ⟨X₃, hX₃_mem⟩, ⟨γ₀ 0, 0, rfl⟩, hunion.symm, hdisj_ul, ho_up, ho_low, hcl_0,
    hsep1, hsep2, fun p hp hmaps hp0 hp1 ↦ ?_,
    fun X hX ↦ r.omegaLimit_atBot_eq_equatorP2_of_mem_basinP1Upper hr hgen hcap hX,
    fun X hX ↦ let ⟨hne, hsub, _⟩ := r.omegaLimit_atBot_subset_of_mem_basinP1Lower hr hgen hcap hX
      ⟨hne, hsub⟩,
    ⟨X₃, hX₃_mem, hX₃_omega⟩, ⟨X₁, hX₁_mem, hX₁_omega⟩⟩
  by_contra hno; push Not at hno
  let q : Icc (0 : ℝ) 1 → r.basinP1 := fun t ↦ ⟨p t.1, hmaps t.2⟩
  have hq_cont : Continuous q := hp.domRestrict.subtype_mk _
  let V₁ : Set (Icc (0 : ℝ) 1) :=
    q ⁻¹' ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Upper)
  let V₂ : Set (Icc (0 : ℝ) 1) :=
    q ⁻¹' ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Lower)
  have hV₁ : IsOpen V₁ := ho_up_b.preimage hq_cont
  have hV₂ : IsOpen V₂ := ho_low_b.preimage hq_cont
  have hcover : (univ : Set (Icc (0 : ℝ) 1)) ⊆ V₁ ∪ V₂ := fun t _ ↦ by
    have ht : p t.1 ∈ r.basinP1Upper ∪ Set.range γ₀ ∪ r.basinP1Lower :=
      hfull.symm ▸ hmaps t.2
    rcases ht with (hup | h0) | hlow
    · exact Or.inl hup
    · exfalso
      rcases eq_or_lt_of_le t.2.1 with h0' | h0'
      · exact disjoint_left.mp hdisj_u0 (h0' ▸ hp0) (by simpa [q] using h0)
      · rcases eq_or_lt_of_le t.2.2 with h1' | h1'
        · exact disjoint_left.mp hdisj_l0 (h1'.symm ▸ hp1) (by simpa [q] using h0)
        · exact hno t.1 ⟨h0', h1'⟩ h0
    · exact Or.inr hlow
  have hdisj : V₁ ∩ V₂ = ∅ := by
    ext t; simp only [V₁, V₂, mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false]
    intro ⟨h1, h2⟩; exact disjoint_left.mp hdisj_ul h1 h2
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp
    (isConnected_Icc zero_le_one).isPreconnected
  have hneV1 : (univ ∩ V₁).Nonempty := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, trivial, hp0⟩
  have hneV2 : (univ ∩ V₂).Nonempty := ⟨⟨1, right_mem_Icc.mpr zero_le_one⟩, trivial, hp1⟩
  exact (isPreconnected_iff_subset_of_disjoint.mp PreconnectedSpace.isPreconnected_univ
    V₁ V₂ hV₁ hV₂ hcover (by simpa using hdisj)).elim
    (fun hsub ↦ let ⟨t, _, ht⟩ := hneV2; disjoint_left.mp hdisj_ul (hsub trivial) ht)
    (fun hsub ↦ let ⟨t, _, ht⟩ := hneV1; disjoint_left.mp hdisj_ul ht (hsub trivial))

/-- Existence and uniqueness package for the §6 Remark (`openMM1.tex`, lines 740--742):
in the supercritical regime $k_2 e_T < k_0$ under nonnegative generic parameters, there exists a
unique (up to time shift) distinguished trajectory $\gamma_0 : P_0 \to P_1$ separating `basinP1`
into `basinP1Upper` (whose `atBot` $\omega$-limit is identically `{equatorP2}` with
$c(t) \to +\infty$) and `basinP1Lower` (whose `atBot` $\omega$-limit lies in
`{equatorP3, -equatorP2, -equatorP1}` and realizes both `{equatorP3}` and `{-equatorP1}`). -/
theorem supercritical_basinP1_subregions {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) :
    ∃ γ₀ : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t : ℝ, γ₀ t ∈ upperHemisphere) ∧
      (∀ t : ℝ, HasDerivAt γ₀ (r.sphereField (γ₀ t)) t) ∧
      Tendsto γ₀ atBot (𝓝 (liftUpperHemisphere r.stationaryPt)) ∧
      Tendsto γ₀ atTop (𝓝 equatorP1) ∧
      (∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t) →
        Tendsto γ atBot (𝓝 (liftUpperHemisphere r.stationaryPt)) →
        Tendsto γ atTop (𝓝 equatorP1) → ∃! τ : ℝ, ∀ t : ℝ, γ t = γ₀ (t + τ)) ∧
      r.basinP1Upper.Nonempty ∧ r.basinP1Lower.Nonempty ∧
      r.basinP1 \ Set.range γ₀ = r.basinP1Upper ∪ r.basinP1Lower ∧
      Disjoint r.basinP1Upper r.basinP1Lower ∧
      IsOpen ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Upper) ∧
      IsOpen ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1Lower) ∧
      IsClosed ((Subtype.val : r.basinP1 → EuclideanSpace ℝ (Fin 3)) ⁻¹' Set.range γ₀) ∧
      (∀ p : ℝ → EuclideanSpace ℝ (Fin 3),
        ContinuousOn p (Icc 0 1) → MapsTo p (Icc 0 1) r.basinP1 →
        p 0 ∈ r.basinP1Upper → p 1 ∈ r.basinP1Lower →
        ∃ t ∈ Ioo (0 : ℝ) 1, p t ∈ Set.range γ₀) ∧
      (∀ X ∈ r.basinP1Upper,
        Tendsto (r.sphereSol X) atBot (𝓝 equatorP2) ∧
        Tendsto (fun t ↦ (centralProj (r.sphereSol X t)).2) atBot atTop ∧
        omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} = {equatorP2}) ∧
      (∀ X ∈ r.basinP1Lower,
        (omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X}).Nonempty ∧
        omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} ⊆
          ({equatorP3, -equatorP2, -equatorP1} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (∃ X ∈ r.basinP1Lower, omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} = {equatorP3}) ∧
      (∃ X ∈ r.basinP1Lower,
        omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} = {-equatorP1}) := by
  obtain ⟨γ₀, hsp, hd, hbot, htop, _, _, huniq⟩ :=
    r.existsUnique_trajectory_stationaryPt_to_equatorP1 hr hgen hcap
  have hU₀ : ∀ t : ℝ, γ₀ t ∈ upperHemisphere := fun t ↦ mem_upperHemisphere_iff.mpr (hsp t)
  obtain ⟨h1, h2, _, h4, h5, h6, h7, h8, _, _, h11, h12, h13, h14, h15⟩ :=
    r.distinguishedTrajectory_separates_basinP1 hr hgen hcap hU₀ hd hbot htop
  exact ⟨γ₀, hU₀, hd, hbot, htop, huniq, h1, h2, h4, h5, h6, h7, h8, h11, h12, h13, h14, h15⟩

end ReactionRates

end Papers.arxiv_2101_05532
