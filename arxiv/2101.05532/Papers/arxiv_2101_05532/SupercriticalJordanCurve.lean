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

public import PaperLib.Topology.JordanCurve.Enclosure
public import Mathlib.Dynamics.OmegaLimit
public import Papers.arxiv_2101_05532.PoincareCharts
public import Papers.arxiv_2101_05532.Qualitative
public import Papers.arxiv_2101_05532.SupercriticalBasins
public import Papers.arxiv_2101_05532.SupercriticalFlow
public import Papers.arxiv_2101_05532.SupercriticalSubregions
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2101_05532.SupercriticalAlphaLimits
import Papers.arxiv_2101_05532.SupercriticalConvergence
import Papers.arxiv_2101_05532.SupercriticalStableManifold
import Papers.arxiv_2101_05532.SupercriticalTraps

/-!
# Poincaré Disk Projection and Separating Jordan Curve for `basinP1`

Orthogonal projection `projDisk` identifying the open upper hemisphere `upperHemisphere` with
the unit disk in $\mathbb{C}$ and construction of the closed Jordan curve `C` formed by the
northeast equatorial arc $P_1 \to P_2$, the northeast stable branch $\gamma_{\mathrm{ne}} :
P_2 \to P_0$, and the distinguished trajectory $\gamma_0 : P_0 \to P_1$ (`arXiv:2101.05532v1`, §6
Remark, lines 740--742).

## Main declarations

* `Papers.arxiv_2101_05532.projDisk`, `continuous_projDisk`, `projDisk_injOn_upperHemisphere`.
* `Papers.arxiv_2101_05532.isPreconnected_compl_subset_jordanOutside`,
  `Papers.arxiv_2101_05532.isPreconnected_compl_subset_jordanInside`.
* `Papers.arxiv_2101_05532.ReactionRates.supercritical_jordanCurve_props`.

## Source correspondence

* `openMM1.tex` §6, Remark (lines 740--742) and Figure `\ref{fig:PoinB}`: Jordan curve bounding
  the upper subregion of `basinP1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function Matrix MeasureTheory Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### 1. Poincaré Disk Projection and Jordan-Component Connectivity Helpers -/

/-- Orthogonal Poincaré-disk projection of $S^2 \subset \mathbb{R}^3$ onto $\mathbb{C}$,
sending $(X_1, X_2, X_3) \mapsto X_1 + i X_2$. -/
noncomputable def projDisk (X : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (X 0 : ℂ) + (X 1 : ℂ) * Complex.I

lemma projDisk_def (X : EuclideanSpace ℝ (Fin 3)) :
    projDisk X = (X 0 : ℂ) + (X 1 : ℂ) * Complex.I := by rfl

@[simp]
lemma projDisk_re (X : EuclideanSpace ℝ (Fin 3)) : (projDisk X).re = X 0 := by
  simp [projDisk]

@[simp]
lemma projDisk_im (X : EuclideanSpace ℝ (Fin 3)) : (projDisk X).im = X 1 := by
  simp [projDisk]

lemma continuous_projDisk : Continuous projDisk := by
  have hc (i : Fin 3) : Continuous (fun X : EuclideanSpace ℝ (Fin 3) ↦ X i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  unfold projDisk
  exact (Complex.continuous_ofReal.comp (hc 0)).add
    ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const)

private lemma norm_projDisk_sq (X : EuclideanSpace ℝ (Fin 3)) :
    ‖projDisk X‖ ^ 2 = X 0 ^ 2 + X 1 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, projDisk_re, projDisk_im]
  ring

lemma projDisk_mem_ball_of_upperHemisphere {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ upperHemisphere) : projDisk X ∈ ball (0 : ℂ) 1 := by
  obtain ⟨hXS, hX2⟩ := mem_upperHemisphere_iff.mp hX
  rw [mem_ball_zero_iff]
  have hsq : ‖projDisk X‖ ^ 2 < 1 ^ 2 := by
    rw [norm_projDisk_sq, one_pow]
    have hs := mem_poincareSphere_iff.mp hXS
    nlinarith [sq_pos_of_pos hX2]
  nlinarith [norm_nonneg (projDisk X)]

private lemma projDisk_mem_closedBall_of_poincareSphere {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ poincareSphere) : projDisk X ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  have hsq : ‖projDisk X‖ ^ 2 ≤ 1 ^ 2 := by
    rw [norm_projDisk_sq, one_pow]
    have hs := mem_poincareSphere_iff.mp hX
    nlinarith [sq_nonneg (X 2)]
  nlinarith [norm_nonneg (projDisk X)]

private lemma projDisk_mem_sphere_of_equator {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ poincareSphere) (h2 : X 2 = 0) : projDisk X ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖projDisk X‖ ^ 2 = 1 ^ 2 := by
    rw [norm_projDisk_sq, one_pow]
    have hs := mem_poincareSphere_iff.mp hX
    rw [h2, zero_pow two_ne_zero, add_zero] at hs
    exact hs
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

lemma projDisk_injOn_upperHemisphere : InjOn projDisk upperHemisphere := by
  intro X hX Y hY hxy
  obtain ⟨hXS, hX2⟩ := mem_upperHemisphere_iff.mp hX
  obtain ⟨hYS, hY2⟩ := mem_upperHemisphere_iff.mp hY
  have h0 : X 0 = Y 0 := by simpa using congrArg Complex.re hxy
  have h1 : X 1 = Y 1 := by simpa using congrArg Complex.im hxy
  have hXs := mem_poincareSphere_iff.mp hXS
  have hYs := mem_poincareSphere_iff.mp hYS
  have h2sq : X 2 ^ 2 = Y 2 ^ 2 := by rw [h0, h1] at hXs; linarith
  have h2 : X 2 = Y 2 := (sq_eq_sq₀ hX2.le hY2.le).mp h2sq
  ext i; fin_cases i <;> assumption

lemma isPreconnected_compl_subset_jordanOutside {C U : Set ℂ}
    (hC : TauCeti.IsJordanCurve C) (hU : IsPreconnected U) (hUC : U ⊆ Cᶜ) {w : ℂ}
    (hwU : w ∈ U) (hwO : w ∈ TauCeti.jordanOutside C) : U ⊆ TauCeti.jordanOutside C :=
  (hU.subset_connectedComponentIn hwU hUC).trans_eq
    (hC.connectedComponentIn_compl_eq_jordanOutside hwO)

lemma isPreconnected_compl_subset_jordanInside {C U : Set ℂ}
    (hC : TauCeti.IsJordanCurve C) (hU : IsPreconnected U) (hUC : U ⊆ Cᶜ) {w : ℂ}
    (hwU : w ∈ U) (hwI : w ∈ TauCeti.jordanInside C) : U ⊆ TauCeti.jordanInside C :=
  (hU.subset_connectedComponentIn hwU hUC).trans_eq
    (hC.connectedComponentIn_compl_eq_jordanInside hwI)

private noncomputable def curveParam (u : ℝ) : ℝ := (2 * u - 1) / (u * (1 - u))

private lemma strictMonoOn_curveParam : StrictMonoOn curveParam (Ioo 0 1) := by
  intro u hu v hv huv
  dsimp only [curveParam]
  have hu_pos : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.mpr hu.2)
  have hv_pos : 0 < v * (1 - v) := mul_pos hv.1 (sub_pos.mpr hv.2)
  rw [div_lt_div_iff₀ hu_pos hv_pos]
  have hid : (2 * v - 1) * (u * (1 - u)) - (2 * u - 1) * (v * (1 - v)) =
      (v - u) * (u * v + (1 - u) * (1 - v)) := by ring
  have hpos : 0 < (v - u) * (u * v + (1 - u) * (1 - v)) :=
    mul_pos (sub_pos.mpr huv) (add_pos (mul_pos hu.1 hv.1)
      (mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hv.2)))
  linarith

private lemma tendsto_curveParam_zero : Tendsto curveParam (𝓝[>] 0) atBot := by
  rw [tendsto_atBot]
  intro M
  let δ : ℝ := min (1 / 4) (1 / (4 * max (-M) 1))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds hδ] with u hu_lt hu_pos
  have hu0 : 0 < u := hu_pos
  have hu14 : u < 1 / 4 := hu_lt.trans_le (min_le_left _ _)
  have hnum : 2 * u - 1 ≤ -(1 / 2) := by linarith
  have hden_pos : 0 < u * (1 - u) := mul_pos hu0 (by linarith)
  have hden_le : u * (1 - u) ≤ u := mul_le_of_le_one_right hu0.le (by linarith)
  have hu_ub : u < 1 / (4 * max (-M) 1) := hu_lt.trans_le (min_le_right _ _)
  have hmax_pos : 0 < max (-M) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hdiv1 : (2 * u - 1) / (u * (1 - u)) ≤ -(1 / 2) / u := by
    calc (2 * u - 1) / (u * (1 - u)) ≤ -(1 / 2) / (u * (1 - u)) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ ≤ -(1 / 2) / u := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          have h := one_div_le_one_div_of_le hden_pos hden_le
          have hm := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)
          simpa [div_eq_mul_inv] using hm
  have hdiv2 : -(1 / 2) / u ≤ -2 * max (-M) 1 := by
    have hmul : 4 * max (-M) 1 * u < 1 := by
      have := mul_lt_mul_of_pos_left hu_ub (by positivity : 0 < 4 * max (-M) 1)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    rw [div_le_iff₀ hu0]
    linarith
  exact (hdiv1.trans hdiv2).trans (by linarith [le_max_left (-M) 1])

private lemma tendsto_curveParam_one : Tendsto curveParam (𝓝[<] 1) atTop := by
  have heq : curveParam = fun u ↦ -curveParam (1 - u) := by
    ext u; dsimp [curveParam]; field_simp; ring
  rw [heq]
  refine tendsto_neg_atBot_atTop.comp (tendsto_curveParam_zero.comp ?_)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)) (a := (1 : ℝ))))
  · filter_upwards [eventually_mem_nhdsWithin] with u (hu : u < 1)
    exact sub_pos.mpr hu

private lemma exists_curveParam_eq (t : ℝ) : ∃ u ∈ Ioo (0 : ℝ) 1, curveParam u = t := by
  have h0 := (tendsto_curveParam_zero.eventually (eventually_le_atBot t)).and
    (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨a, ⟨ha_le, ha_lt⟩, ha_pos⟩ := (h0.and eventually_mem_nhdsWithin).exists
  have h1 := (tendsto_curveParam_one.eventually (eventually_ge_atTop t)).and
    (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  obtain ⟨b, ⟨hb_ge, hb_gt⟩, hb_lt⟩ := (h1.and eventually_mem_nhdsWithin).exists
  have hab : a ≤ b := by linarith [show a < 1 / 2 from ha_lt, show 1 / 2 < b from hb_gt]
  have hcont : ContinuousOn curveParam (Icc a b) := fun u hu ↦ by
    have hu0 : 0 < u := lt_of_lt_of_le ha_pos hu.1
    have hu1 : u < 1 := lt_of_le_of_lt hu.2 hb_lt
    have hden : u * (1 - u) ≠ 0 := (mul_pos hu0 (sub_pos.mpr hu1)).ne'
    exact (((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div
      (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)) hden).continuousWithinAt
  obtain ⟨u, hu, hut⟩ := intermediate_value_Icc hab hcont ⟨ha_le, hb_ge⟩
  exact ⟨u, ⟨lt_of_lt_of_le ha_pos hu.1, lt_of_le_of_lt hu.2 hb_lt⟩, hut⟩

private lemma continuousOn_curve_Icc {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {A B : ℂ}
    (hγ : Continuous γ) (hbot : Tendsto (fun t ↦ projDisk (γ t)) atBot (𝓝 A))
    (htop : Tendsto (fun t ↦ projDisk (γ t)) atTop (𝓝 B)) :
    ContinuousOn (fun u : ℝ ↦
      if u ≤ 0 then A else if 1 ≤ u then B else projDisk (γ (curveParam u))) (Icc 0 1) := by
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE zero_lt_one]
    rw [show (if (0 : ℝ) ≤ 0 then A else if 1 ≤ (0 : ℝ) then B else
      projDisk (γ (curveParam 0))) = A by simp, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlim := hbot.comp tendsto_curveParam_zero
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    refine ⟨min δ₁ 1, lt_min hδ₁ one_pos, fun x hx hlt ↦ ?_⟩
    rcases eq_or_lt_of_le (hx : 0 ≤ x) with rfl | hx_pos
    · simpa using hε
    · have hdist : ‖x - 0‖ < min δ₁ 1 := hlt
      rw [sub_zero, Real.norm_eq_abs, abs_of_pos hx_pos] at hdist
      have hx1 : ¬ 1 ≤ x := not_le.mpr (hdist.trans_le (min_le_right δ₁ 1))
      have hxp : ¬ x ≤ 0 := not_le.mpr hx_pos
      simpa [hxp, hx1] using hball hx_pos (by
        have := hlt.trans_le (min_le_left δ₁ 1)
        simpa [Real.dist_eq] using this)
  · rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE zero_lt_one]
      rw [show (if (1 : ℝ) ≤ 0 then A else if 1 ≤ (1 : ℝ) then B else
        projDisk (γ (curveParam 1))) = B by norm_num, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hlim := htop.comp tendsto_curveParam_one
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
      refine ⟨min δ₁ 1, lt_min hδ₁ one_pos, fun x hx hlt ↦ ?_⟩
      rcases eq_or_lt_of_le (hx : x ≤ 1) with rfl | hx_lt
      · norm_num; exact hε
      · have hxp : ¬ x ≤ 0 := by
          have := (abs_lt.mp (by simpa [Real.dist_eq] using hlt : |x - 1| < min δ₁ 1)).1
          linarith [min_le_right δ₁ 1]
        have hx1 : ¬ 1 ≤ x := not_le.mpr hx_lt
        simpa [hxp, hx1] using hball hx_lt (by
          have := hlt.trans_le (min_le_left δ₁ 1)
          simpa [Real.dist_eq] using this)
    · have hcontAt : ContinuousAt (fun x ↦ projDisk (γ (curveParam x))) u := by
        have hden : u * (1 - u) ≠ 0 := (mul_pos hu0 (sub_pos.mpr hu1)).ne'
        have hp_cont : ContinuousAt curveParam u :=
          ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div
            (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)) hden
        exact ((continuous_projDisk.comp hγ).continuousAt).comp hp_cont
      refine (hcontAt.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds hu0 hu1] with x hx
      simp [hx.1.not_ge, hx.2.not_ge]

namespace ReactionRates

/-! ### 2. Supercritical Jordan Curve Bounding `basinP1Upper` -/

private lemma exists_fst_le_of_gamma_ne {r : ReactionRates} (hr : r.IsNonneg) (hgen : r.IsGeneric)
    (hcap : r.k2 * r.eT < r.k0) {γ_ne : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hU : ∀ t : ℝ, γ_ne t ∈ upperHemisphere ∧ r.stationaryPt.1 < (centralProj (γ_ne t)).1 ∧
      r.stationaryPt.2 < (centralProj (γ_ne t)).2)
    (hd : ∀ t : ℝ, HasDerivAt γ_ne (r.sphereField (γ_ne t)) t)
    (htop : Tendsto γ_ne atTop (𝓝 (liftUpperHemisphere r.stationaryPt))) :
    ∃ M_s : ℝ, ∀ t : ℝ, (centralProj (γ_ne t)).1 ≤ M_s := by
  obtain ⟨hk1, _, hk0, _, _, hc_gt, _, _, _, _, _⟩ := supercritical_saddle_data hr hgen hcap
  obtain ⟨_, heT_nn, _, _, hkm1_nn⟩ := isNonneg_iff.mp hr
  let y : ℝ → ℝ × ℝ := fun t ↦ centralProj (γ_ne t)
  have hy_cont : Continuous y :=
    continuous_centralProj_of_upperHemisphere (fun t ↦ (hU t).1)
      (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt)
  have hy_lim : Tendsto y atTop (𝓝 r.stationaryPt) := by
    have hc := (continuousAt_centralProj
      (liftUpperHemisphere_two_pos r.stationaryPt).ne').tendsto.comp htop
    rwa [centralProj_liftUpperHemisphere] at hc
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop (0 : ℝ)).and
      ((continuous_fst.continuousAt.tendsto.comp hy_lim).eventually
        (Iio_mem_nhds (lt_add_one r.stationaryPt.1)))
  have hT_bd' := fun t ht ↦ (hT t ht).2
  have hT0' : 0 ≤ T := (hT T le_rfl).1
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_fst.comp hy_cont).continuousOn
  have hle_bwd : ∀ σ ≥ 0, (y (-σ)).1 ≤ max (y 0).1 0 := fun σ hσ ↦ by
    have h1d : ∀ u : ℝ, HasDerivAt (fun s ↦ -(y (-s)).1)
        (γ_ne (-u) 2 * r.sDot (y (-u)).1 (y (-u)).2) u := fun u ↦ by
      have hyd := centralProj_hasDerivAt_of_upperHemisphere (fun t ↦ (hU t).1) hd (-u)
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (-u) hyd).scomp u
        (hasDerivAt_neg u)
      exact h1.neg.congr_deriv (by simp [y, field_apply, ContinuousLinearMap.coe_fst'])
    have hge := ge_on_Icc_of_deriv_nonneg_below (T₀ := 0) (t := σ) (L := -(max (y 0).1 0))
      (f := fun u ↦ -(y (-u)).1) (f' := fun u ↦ γ_ne (-u) 2 * r.sDot (y (-u)).1 (y (-u)).2)
      (fun u _ ↦ (h1d u).hasDerivWithinAt) (by simp)
      (fun u _ hle ↦ by
        have hs_nn : 0 ≤ (y (-u)).1 := by linarith [le_max_right (y 0).1 0]
        have hc_gt_eT : r.eT < (y (-u)).2 := hc_gt.trans (hU (-u)).2.2
        have hc_nn : 0 ≤ (y (-u)).2 := heT_nn.trans hc_gt_eT.le
        have hsd_pos : 0 < r.sDot (y (-u)).1 (y (-u)).2 := by
          rw [sDot_apply]
          have h1 : 0 ≤ r.k1 * ((y (-u)).2 - r.eT) * (y (-u)).1 :=
            mul_nonneg (mul_nonneg hk1.le (sub_pos.mpr hc_gt_eT).le) hs_nn
          have h2 : 0 ≤ r.km1 * (y (-u)).2 := mul_nonneg hkm1_nn hc_nn
          linarith
        exact mul_nonneg (mem_upperHemisphere_iff.mp (hU (-u)).1).2.le hsd_pos.le) hσ
    linarith
  refine ⟨max (max (r.stationaryPt.1 + 1) (|M₁|)) (max (y 0).1 0), fun t ↦ ?_⟩
  rcases le_or_gt t 0 with hle | hgt
  · have := hle_bwd (-t) (neg_nonneg.mpr hle)
    rw [neg_neg] at this
    exact this.trans (le_max_right _ _)
  · rcases le_or_gt t T with htT | htT
    · exact ((Real.le_norm_self ((y t).1)).trans (hM₁ t ⟨hgt.le, htT⟩)).trans
        ((le_abs_self M₁).trans
          ((le_max_right (r.stationaryPt.1 + 1) |M₁|).trans (le_max_left _ _)))
    · exact (hT_bd' t htT.le).le.trans ((le_max_left _ _).trans (le_max_left _ _))

/-- Jordan-curve decomposition in $\mathbb{C} \cong \mathbb{R}^2$ associated with any
distinguished heteroclinic trajectory `γ₀ : P₀ → P₁`, separating `basinP1Upper` from `γ₀`,
`W^s(P₀)`, `basinNegP3`, and `basinP1Lower`. -/
lemma supercritical_jordanCurve_props {r : ReactionRates} (hr : r.IsNonneg) (hgen : r.IsGeneric)
    (hcap : r.k2 * r.eT < r.k0) {γ₀ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hU₀ : ∀ t : ℝ, γ₀ t ∈ upperHemisphere)
    (hd₀ : ∀ t : ℝ, HasDerivAt γ₀ (r.sphereField (γ₀ t)) t)
    (hbot₀ : Tendsto γ₀ atBot (𝓝 (liftUpperHemisphere r.stationaryPt)))
    (htop₀ : Tendsto γ₀ atTop (𝓝 equatorP1)) :
    ∃ C : Set ℂ, TauCeti.IsJordanCurve C ∧
      TauCeti.jordanInside C ⊆ ball (0 : ℂ) 1 ∧
      (((1 / Real.sqrt 2 : ℝ) : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) ∈ C ∧
      (∃ δ₀ > 0,
        ball (((1 / Real.sqrt 2 : ℝ) : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) δ₀ ∩
          ball (0 : ℂ) 1 ⊆ Cᶜ) ∧
      (∃ M_s : ℝ,
        (∀ c : ℝ, r.stationaryPt.2 ≤ c → ∀ s : ℝ, M_s < s →
          projDisk (liftUpperHemisphere (s, c)) ∉ C) ∧
        (∀ s : ℝ, r.stationaryPt.1 < s →
          projDisk (liftUpperHemisphere (s, r.stationaryPt.2)) ∉ C)) ∧
      (∀ t : ℝ, projDisk (γ₀ t) ∈ C) ∧
      (∀ {X : EuclideanSpace ℝ (Fin 3)}, X ∈ r.basinP1Upper →
        (fun t ↦ projDisk (r.sphereSol X t)) '' univ ⊆ Cᶜ) ∧
      (∀ X ∈ r.basinP1Lower, projDisk X ∈ TauCeti.jordanOutside C) ∧
      (∀ X ∈ r.basinNegP3, projDisk X ∈ TauCeti.jordanOutside C) ∧
      (∀ X ∈ r.stableManifoldP0,
        projDisk X ∈ C ∨ projDisk X ∈ TauCeti.jordanOutside C) := by
  obtain ⟨γ_ne, γ_sw, hne_box, hne_d, hne_top, hne_bot, _, hsw_box, hsw_d, hsw_top,
    hsw_bot, _, _, hclass⟩ := r.exists_saddle_stable_branches_supercritical hr hgen hcap
  let P₀ := r.stationaryPt
  let p₀ : ℂ := projDisk (liftUpperHemisphere P₀)
  have hp₀_ball : p₀ ∈ ball (0 : ℂ) 1 :=
    projDisk_mem_ball_of_upperHemisphere (liftUpperHemisphere_mem_upperHemisphere _)
  have hcγ₀ : Continuous γ₀ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hd₀ t).continuousAt
  have hcγne : Continuous γ_ne :=
    continuous_iff_continuousAt.mpr fun t ↦ (hne_d t).continuousAt
  let arc1 : ℝ → ℂ := fun u ↦
    if u ≤ 0 then Complex.I else if 1 ≤ u then p₀ else projDisk (γ_ne (curveParam u))
  let arc2 : ℝ → ℂ := fun u ↦
    if u ≤ 0 then p₀ else if 1 ≤ u then 1 else projDisk (γ₀ (curveParam u))
  let jordanMap : ℂ → ℂ := fun z ↦
    if 0 ≤ z.re then (if 0 ≤ z.im then z else arc2 z.re) else arc1 ((1 - z.im) / 2)
  have harc1_cont : ContinuousOn arc1 (Icc 0 1) :=
    continuousOn_curve_Icc hcγne
      (by
        have heq : projDisk equatorP2 = Complex.I := by simp [projDisk]
        simpa only [Function.comp_def, heq] using
          (continuous_projDisk.tendsto equatorP2).comp hne_bot)
      ((continuous_projDisk.tendsto (liftUpperHemisphere P₀)).comp hne_top)
  have harc2_cont : ContinuousOn arc2 (Icc 0 1) :=
    continuousOn_curve_Icc hcγ₀
      ((continuous_projDisk.tendsto (liftUpperHemisphere P₀)).comp hbot₀)
      (by
        have heq : projDisk equatorP1 = (1 : ℂ) := by simp [projDisk]
        simpa only [Function.comp_def, heq] using
          (continuous_projDisk.tendsto equatorP1).comp htop₀)
  let S₃ : Set ℂ := sphere (0 : ℂ) 1 ∩ {z | 0 ≤ z.re ∧ 0 ≤ z.im}
  let S₁ : Set ℂ := sphere (0 : ℂ) 1 ∩ {z | z.re ≤ 0}
  let S₂ : Set ℂ := sphere (0 : ℂ) 1 ∩ {z | 0 ≤ z.re ∧ z.im ≤ 0}
  have hS₃_cl : IsClosed S₃ := isClosed_sphere.inter
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le continuous_const Complex.continuous_im))
  have hS₁_cl : IsClosed S₁ := isClosed_sphere.inter
    (isClosed_le Complex.continuous_re continuous_const)
  have hS₂_cl : IsClosed S₂ := isClosed_sphere.inter
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_im continuous_const))
  have hS_eq : sphere (0 : ℂ) 1 = S₃ ∪ (S₁ ∪ S₂) := by
    ext z; constructor
    · intro hz
      rcases le_or_gt 0 z.re with hre | hre
      · rcases le_or_gt 0 z.im with him | him
        · exact Or.inl ⟨hz, hre, him⟩
        · exact Or.inr (Or.inr ⟨hz, hre, him.le⟩)
      · exact Or.inr (Or.inl ⟨hz, hre.le⟩)
    · rintro (h | h | h) <;> exact h.1
  have hnorm_z : ∀ z ∈ sphere (0 : ℂ) 1, z.re ^ 2 + z.im ^ 2 = 1 := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    have hsq : ‖z‖ ^ 2 = 1 := by rw [hz, one_pow]
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at hsq
  have hEq3 : EqOn jordanMap id S₃ := fun z hz ↦ by simp [jordanMap, hz.2.1, hz.2.2]
  have hEq1 : EqOn jordanMap (fun z ↦ arc1 ((1 - z.im) / 2)) S₁ := fun z hz ↦ by
    by_cases hre : z.re < 0
    · simp [jordanMap, not_le.mpr hre]
    · have hre0 : z.re = 0 := le_antisymm hz.2 (not_lt.mp hre)
      have hn := hnorm_z z hz.1; rw [hre0, zero_pow two_ne_zero, zero_add] at hn
      rcases sq_eq_one_iff.mp hn with him1 | himn1
      · have hzI : z = Complex.I := Complex.ext hre0 him1
        subst hzI; simp [jordanMap, arc1]
      · have hznI : z = -Complex.I := Complex.ext (by simp [hre0]) (by simp [himn1])
        subst hznI
        simp only [jordanMap, Complex.neg_re, Complex.I_re, neg_zero, le_refl, ↓reduceIte,
          Complex.neg_im, Complex.I_im, not_le.mpr (by norm_num : (-1 : ℝ) < 0)]
        norm_num [arc1, arc2]
  have hEq2 : EqOn jordanMap (fun z ↦ arc2 z.re) S₂ := fun z hz ↦ by
    by_cases him : z.im < 0
    · simp [jordanMap, hz.2.1, not_le.mpr him]
    · have him0 : z.im = 0 := le_antisymm hz.2.2 (not_lt.mp him)
      have hn := hnorm_z z hz.1; rw [him0, zero_pow two_ne_zero, add_zero] at hn
      have hre1 : z.re = 1 := by nlinarith [hz.2.1]
      have hz1 : z = 1 := Complex.ext hre1 him0
      subst hz1; norm_num [jordanMap, arc2]
  have hf_cont : ContinuousOn jordanMap (sphere (0 : ℂ) 1) := by
    rw [hS_eq]
    refine ContinuousOn.union_of_isClosed (continuousOn_id.congr hEq3)
      (ContinuousOn.union_of_isClosed ?_ ?_ hS₁_cl hS₂_cl) hS₃_cl (hS₁_cl.union hS₂_cl)
    · refine (harc1_cont.comp ?_ ?_).congr hEq1
      · exact ((continuous_const.sub Complex.continuous_im).div_const 2).continuousOn
      · intro z hz
        have hn := hnorm_z z hz.1
        have h1 : z.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.re]
        exact ⟨by nlinarith, by nlinarith⟩
    · refine (harc2_cont.comp Complex.continuous_re.continuousOn ?_).congr hEq2
      · intro z hz
        have hn := hnorm_z z hz.1
        have h1 : z.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.im]
        exact ⟨hz.2.1, by nlinarith⟩
  have hγ₀_inj : Injective γ₀ := fun t₁ t₂ heq ↦ by
    have hsh : ∀ t : ℝ, γ₀ t = γ₀ (t + (t₂ - t₁)) := r.sphereField_eq_shift hd₀ hd₀ heq
    by_contra hne
    let d : ℝ := |t₂ - t₁|; have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hstep : ∀ t : ℝ, γ₀ (t + d) = γ₀ t := fun t ↦ by
      rcases le_or_gt (t₂ - t₁) 0 with hle | hgt
      · have h1 := hsh (t - (t₂ - t₁))
        rw [sub_add_cancel] at h1
        dsimp only [d]
        rw [abs_of_nonpos hle, show t + -(t₂ - t₁) = t - (t₂ - t₁) by ring]
        exact h1
      · dsimp only [d]
        rw [abs_of_pos hgt]
        exact (hsh t).symm
    have hper : ∀ n : ℕ, γ₀ (d * (n : ℝ)) = γ₀ 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, hstep, ih]
    have h0X : γ₀ 0 = equatorP1 := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun n ↦ (hper n).symm)
      (htop₀.comp (Tendsto.const_mul_atTop hd tendsto_natCast_atTop_atTop))
    linarith [congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 2) h0X,
      (mem_upperHemisphere_iff.mp (hU₀ 0)).2, equatorP1_two]
  have hγne_inj : Injective γ_ne := fun t₁ t₂ heq ↦ by
    have hsh : ∀ t : ℝ, γ_ne t = γ_ne (t + (t₂ - t₁)) := r.sphereField_eq_shift hne_d hne_d heq
    by_contra hne
    let d : ℝ := |t₂ - t₁|; have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hstep : ∀ t : ℝ, γ_ne (t - d) = γ_ne t := fun t ↦ by
      rcases le_or_gt (t₂ - t₁) 0 with hle | hgt
      · dsimp only [d]
        rw [abs_of_nonpos hle, sub_neg_eq_add]
        exact (hsh t).symm
      · have h1 := hsh (t - (t₂ - t₁)); rw [sub_add_cancel] at h1
        dsimp only [d]
        rw [abs_of_pos hgt]
        exact h1
    have hper : ∀ n : ℕ, γ_ne (-(d * (n : ℝ))) = γ_ne 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, mul_add, mul_one,
          show -(d * (n : ℝ) + d) = -(d * (n : ℝ)) - d by ring, hstep, ih]
    have h0X : γ_ne 0 = equatorP2 := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun n ↦ (hper n).symm)
      (hne_bot.comp (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop hd tendsto_natCast_atTop_atTop)))
    linarith [congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 2) h0X,
      (mem_upperHemisphere_iff.mp (hne_box 0).1).2, equatorP2_two]
  have hγ₀_sol : ∀ τ s : ℝ, r.sphereSol (γ₀ τ) s = γ₀ (s + τ) := fun τ s ↦
    (r.eq_sphereSol_of_hasDerivAt hd₀ s).symm
  have hγ₀_basin : ∀ t : ℝ, γ₀ t ∈ r.basinP1 := fun t ↦
    mem_basinP1_iff.mpr ⟨hU₀ t, (htop₀.comp (tendsto_id.atTop_add tendsto_const_nhds)).congr
      fun s ↦ (hγ₀_sol t s).symm⟩
  have hγne_sol : ∀ τ s : ℝ, r.sphereSol (γ_ne τ) s = γ_ne (s + τ) := fun τ s ↦
    (r.eq_sphereSol_of_hasDerivAt hne_d s).symm
  have hγne_stable : ∀ t : ℝ, γ_ne t ∈ r.stableManifoldP0 \ {liftUpperHemisphere P₀} := fun t ↦
    ⟨mem_stableManifoldP0_iff.mpr ⟨(hne_box t).1,
        (hne_top.comp (tendsto_id.atTop_add tendsto_const_nhds)).congr
          fun s ↦ (hγne_sol t s).symm⟩,
     fun heq ↦ by
       have hc2 : (centralProj (γ_ne t)).2 = P₀.2 := by
         rw [mem_singleton_iff] at heq
         rw [heq, centralProj_liftUpperHemisphere]
       linarith [(hne_box t).2.2, hc2]⟩
  have htrich := r.sphere_upper_hemisphere_trichotomy hr hgen hcap
  have hf_inj : InjOn jordanMap (sphere (0 : ℂ) 1) := by
    have hmap_ball : ∀ z ∈ sphere (0 : ℂ) 1,
        (z ∈ S₃ ∧ jordanMap z = z ∧ z ∈ sphere (0 : ℂ) 1) ∨
        (z = -Complex.I ∧ jordanMap z = p₀) ∨
        (z ∈ S₁ ∧ z.re < 0 ∧ (1 - z.im) / 2 ∈ Ioo (0 : ℝ) 1 ∧
          jordanMap z = projDisk (γ_ne (curveParam ((1 - z.im) / 2))) ∧
          jordanMap z ∈ projDisk '' Set.range γ_ne) ∨
        (z ∈ S₂ ∧ z.im < 0 ∧ z.re ∈ Ioo (0 : ℝ) 1 ∧
          jordanMap z = projDisk (γ₀ (curveParam z.re)) ∧
          jordanMap z ∈ projDisk '' Set.range γ₀) := fun z hz ↦ by
      have hn := hnorm_z z hz
      rcases lt_trichotomy z.re 0 with hre | hre | hre
      · have him_lt : |z.im| < 1 := by
          have : z.im ^ 2 < 1 := by nlinarith [sq_pos_of_neg hre]
          nlinarith [abs_nonneg z.im, sq_abs z.im]
        have hu : (1 - z.im) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [(abs_lt.mp him_lt).2],
          by linarith [(abs_lt.mp him_lt).1]⟩
        have heq : jordanMap z = projDisk (γ_ne (curveParam ((1 - z.im) / 2))) := by
          simp [jordanMap, not_le.mpr hre, arc1, hu.1.not_ge, hu.2.not_ge]
        exact Or.inr (Or.inr (Or.inl ⟨⟨hz, hre.le⟩, hre, hu, heq,
          ⟨_, ⟨curveParam ((1 - z.im) / 2), rfl⟩, heq.symm⟩⟩))
      · rcases lt_or_ge z.im 0 with him | him
        · have him1 : z.im = -1 := by
            rw [hre, zero_pow two_ne_zero, zero_add] at hn
            rcases sq_eq_one_iff.mp hn with h | h <;> [linarith; exact h]
          have hznI : z = -Complex.I := Complex.ext (by simp [hre]) (by simp [him1])
          subst hznI; exact Or.inr (Or.inl ⟨rfl, by simp [jordanMap, arc2]⟩)
        · exact Or.inl ⟨⟨hz, hre.ge, him⟩, hEq3 ⟨hz, hre.ge, him⟩, hz⟩
      · rcases lt_or_ge z.im 0 with him | him
        · have hre_lt : z.re < 1 := by
            have : z.re ^ 2 < 1 := by nlinarith [sq_pos_of_neg him]
            nlinarith
          have hu : z.re ∈ Ioo (0 : ℝ) 1 := ⟨hre, hre_lt⟩
          have heq : jordanMap z = projDisk (γ₀ (curveParam z.re)) := by
            simp [jordanMap, hre.le, not_le.mpr him, arc2, hu.1.not_ge, hu.2.not_ge]
          exact Or.inr (Or.inr (Or.inr ⟨⟨hz, hre.le, him.le⟩, him, hu, heq,
            ⟨_, ⟨curveParam z.re, rfl⟩, heq.symm⟩⟩))
        · exact Or.inl ⟨⟨hz, hre.le, him⟩, hEq3 ⟨hz, hre.le, him⟩, hz⟩
    intro z₁ hz₁ z₂ hz₂ hfeq
    rcases hmap_ball z₁ hz₁ with ⟨_, h1, hS1⟩ | ⟨rfl, h1⟩ | ⟨hS1, _, hu1, h1, hr1⟩ |
        ⟨hS2, _, hu1, h1, hr1⟩ <;>
      rcases hmap_ball z₂ hz₂ with ⟨_, h2, hS2'⟩ | ⟨rfl, h2⟩ | ⟨hS1', _, hu2, h2, hr2⟩ |
        ⟨hS2', _, hu2, h2, hr2⟩
    · rw [← h1, ← h2, hfeq]
    · exfalso; rw [h1, h2] at hfeq; rw [hfeq] at hS1; exact absurd hS1 (by
        rw [mem_sphere_zero_iff_norm]; exact (mem_ball_zero_iff.mp hp₀_ball).ne)
    · exfalso; obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hr2
      rw [h1, ← ht] at hfeq
      have hnb : projDisk (γ_ne t) ∈ ball (0 : ℂ) 1 :=
        projDisk_mem_ball_of_upperHemisphere (hne_box t).1
      rw [hfeq] at hS1
      exact (mem_ball_zero_iff.mp hnb).ne (mem_sphere_zero_iff_norm.mp hS1)
    · exfalso; obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hr2
      rw [h1, ← ht] at hfeq
      have hnb : projDisk (γ₀ t) ∈ ball (0 : ℂ) 1 :=
        projDisk_mem_ball_of_upperHemisphere (hU₀ t)
      rw [hfeq] at hS1
      exact (mem_ball_zero_iff.mp hnb).ne (mem_sphere_zero_iff_norm.mp hS1)
    · exfalso; rw [h1, h2] at hfeq; rw [← hfeq] at hS2'
      exact (mem_ball_zero_iff.mp hp₀_ball).ne (mem_sphere_zero_iff_norm.mp hS2')
    · rfl
    · exfalso; obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hr2
      rw [h1, ← ht] at hfeq
      have heq := projDisk_injOn_upperHemisphere (liftUpperHemisphere_mem_upperHemisphere _)
        (hne_box t).1 hfeq
      exact (hγne_stable t).2 heq.symm
    · exfalso; obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hr2
      rw [h1, ← ht] at hfeq
      have heq := projDisk_injOn_upperHemisphere (liftUpperHemisphere_mem_upperHemisphere _)
        (hU₀ t) hfeq
      exact disjoint_left.mp htrich.2.1 (hγ₀_basin t)
        (heq ▸ r.lift_stationaryPt_mem_stableManifoldP0 hr hgen)
    · exfalso; obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hr1
      rw [← ht, h2] at hfeq
      have hnb : projDisk (γ_ne t) ∈ ball (0 : ℂ) 1 :=
        projDisk_mem_ball_of_upperHemisphere (hne_box t).1
      rw [← hfeq] at hS2'
      exact (mem_ball_zero_iff.mp hnb).ne (mem_sphere_zero_iff_norm.mp hS2')
    · exfalso; obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hr1
      rw [← ht, h2] at hfeq
      have heq := projDisk_injOn_upperHemisphere (hne_box t).1
        (liftUpperHemisphere_mem_upperHemisphere _) hfeq
      exact (hγne_stable t).2 heq
    · rw [h1, h2] at hfeq
      have h_eq := hγne_inj (projDisk_injOn_upperHemisphere (hne_box _).1 (hne_box _).1 hfeq)
      have hu_eq : (1 - z₁.im) / 2 = (1 - z₂.im) / 2 := strictMonoOn_curveParam.injOn hu1 hu2 h_eq
      have him_eq : z₁.im = z₂.im := by linarith
      have hre_sq : z₁.re ^ 2 = z₂.re ^ 2 := by
        have hn1 := hnorm_z z₁ hz₁; have hn2 := hnorm_z z₂ hz₂
        rw [him_eq] at hn1; linarith
      have hre_eq : z₁.re = z₂.re := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hre_sq with h | h
        · exact h
        · linarith [hS1.2, hS1'.2]
      exact Complex.ext hre_eq him_eq
    · exfalso; obtain ⟨_, ⟨t₁, rfl⟩, ht₁⟩ := hr1; obtain ⟨_, ⟨t₂, rfl⟩, ht₂⟩ := hr2
      rw [← ht₁, ← ht₂] at hfeq
      have heq := projDisk_injOn_upperHemisphere (hne_box t₁).1 (hU₀ t₂) hfeq
      exact disjoint_left.mp htrich.2.1 (hγ₀_basin t₂) (heq ▸ (hγne_stable t₁).1)
    · exfalso; obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hr1
      rw [← ht, h2] at hfeq
      have hnb : projDisk (γ₀ t) ∈ ball (0 : ℂ) 1 := projDisk_mem_ball_of_upperHemisphere (hU₀ t)
      rw [← hfeq] at hS2'
      exact (mem_ball_zero_iff.mp hnb).ne (mem_sphere_zero_iff_norm.mp hS2')
    · exfalso; obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hr1
      rw [← ht, h2] at hfeq
      have heq := projDisk_injOn_upperHemisphere (hU₀ t)
        (liftUpperHemisphere_mem_upperHemisphere _) hfeq
      exact disjoint_left.mp htrich.2.1 (hγ₀_basin t)
        (heq ▸ r.lift_stationaryPt_mem_stableManifoldP0 hr hgen)
    · exfalso; obtain ⟨_, ⟨t₁, rfl⟩, ht₁⟩ := hr1; obtain ⟨_, ⟨t₂, rfl⟩, ht₂⟩ := hr2
      rw [← ht₁, ← ht₂] at hfeq
      have heq := projDisk_injOn_upperHemisphere (hU₀ t₁) (hne_box t₂).1 hfeq
      exact disjoint_left.mp htrich.2.1 (hγ₀_basin t₁) (heq ▸ (hγne_stable t₂).1)
    · rw [h1, h2] at hfeq
      have h_eq := hγ₀_inj (projDisk_injOn_upperHemisphere (hU₀ _) (hU₀ _) hfeq)
      have hre_eq : z₁.re = z₂.re := strictMonoOn_curveParam.injOn hu1 hu2 h_eq
      have him_sq : z₁.im ^ 2 = z₂.im ^ 2 := by
        have hn1 := hnorm_z z₁ hz₁; have hn2 := hnorm_z z₂ hz₂
        rw [hre_eq] at hn1; linarith
      have him_eq : z₁.im = z₂.im := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with h | h
        · exact h
        · linarith [hS2.2.2, hS2'.2.2]
      exact Complex.ext hre_eq him_eq
  let C : Set ℂ := jordanMap '' sphere (0 : ℂ) 1
  have hC : TauCeti.IsJordanCurve C :=
    (TauCeti.isJordanCurve_sphere (0 : ℂ) one_pos).image hf_cont hf_inj
  have hrange_ne : ∀ t : ℝ, projDisk (γ_ne t) ∈ C := fun t ↦ by
    obtain ⟨u, hu, rfl⟩ := exists_curveParam_eq t
    let y : ℝ := 1 - 2 * u
    have hy_bd : y ^ 2 < 1 := by
      have : |y| < 1 := abs_lt.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [← sq_abs y]; nlinarith [abs_nonneg y]
    let x : ℝ := -Real.sqrt (1 - y ^ 2)
    have hx_neg : x < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith))
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hz_sp : z ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖z‖ ^ 2 = 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, zero_add, one_pow]
        dsimp [x]; rw [neg_mul_neg, Real.mul_self_sqrt (by linarith)]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hjm : jordanMap z = projDisk (γ_ne (curveParam u)) := by
      have hz_re : z.re = x := by simp [z]
      have hz_im : z.im = y := by simp [z]
      have hu_eq : (1 - z.im) / 2 = u := by rw [hz_im]; dsimp [y]; ring
      simp only [jordanMap, not_le.mpr (hz_re ▸ hx_neg), ↓reduceIte, hu_eq, arc1,
        hu.1.not_ge, hu.2.not_ge]
    exact ⟨z, hz_sp, hjm⟩
  have hrange_0 : ∀ t : ℝ, projDisk (γ₀ t) ∈ C := fun t ↦ by
    obtain ⟨u, hu, rfl⟩ := exists_curveParam_eq t
    have hu_sq : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
    let y : ℝ := -Real.sqrt (1 - u ^ 2)
    have hy_neg : y < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith))
    let z : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
    have hz_sp : z ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖z‖ ^ 2 = 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, zero_add, one_pow]
        dsimp [y]; rw [neg_mul_neg, Real.mul_self_sqrt (by linarith)]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hjm : jordanMap z = projDisk (γ₀ (curveParam u)) := by
      have hz_re : z.re = u := by simp [z]
      have hz_im : z.im = y := by simp [z]
      simp only [jordanMap, hz_re, hz_im, hu.1.le, ↓reduceIte, not_le.mpr hy_neg, arc2,
        hu.1.not_ge, hu.2.not_ge]
    exact ⟨z, hz_sp, hjm⟩
  have hp₀_in_C : p₀ ∈ C := ⟨-Complex.I, by simp, by simp [jordanMap, arc2]⟩
  have hC_sub_decomp : C ⊆ S₃ ∪ (projDisk '' Set.range γ_ne ∪ projDisk '' Set.range γ₀ ∪ {p₀}) := by
    rintro w ⟨z, hz, rfl⟩
    rcases le_or_gt 0 z.re with hre | hre
    · rcases le_or_gt 0 z.im with him | him
      · exact Or.inl (by simpa [jordanMap, hre, him] using ⟨hz, hre, him⟩)
      · simp only [jordanMap, hre, ↓reduceIte, not_le.mpr him, arc2]
        split_ifs with h1 h2
        · exact Or.inr (Or.inr (mem_singleton p₀))
        · exact Or.inl ⟨by simp, by simp, by simp⟩
        · exact Or.inr (Or.inl (Or.inr ⟨_, ⟨curveParam z.re, rfl⟩, rfl⟩))
    · simp only [jordanMap, not_le.mpr hre, ↓reduceIte, arc1]
      split_ifs with h1 h2
      · exact Or.inl ⟨by simp, by simp, by simp⟩
      · exact Or.inr (Or.inr (mem_singleton p₀))
      · exact Or.inr (Or.inl (Or.inl ⟨_, ⟨curveParam ((1 - z.im) / 2), rfl⟩, rfl⟩))
  have hC_sub_cb : C ⊆ closedBall (0 : ℂ) 1 := fun w hw ↦ by
    rcases hC_sub_decomp hw with hS | (⟨_, ⟨t, rfl⟩, rfl⟩ | ⟨_, ⟨t, rfl⟩, rfl⟩) | rfl
    · exact sphere_subset_closedBall hS.1
    · exact projDisk_mem_closedBall_of_poincareSphere (mem_upperHemisphere_iff.mp (hne_box t).1).1
    · exact projDisk_mem_closedBall_of_poincareSphere (mem_upperHemisphere_iff.mp (hU₀ t)).1
    · exact ball_subset_closedBall hp₀_ball
  have hFH_sub_cb : TauCeti.filledHull C ⊆ closedBall (0 : ℂ) 1 := by
    have hFH_sp : TauCeti.filledHull (sphere (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := by
      rw [← compl_inj_iff, ← TauCeti.jordanOutside_def, TauCeti.jordanOutside_sphere 0 zero_le_one]
    rw [← hFH_sp] at hC_sub_cb ⊢
    exact TauCeti.subset_filledHull_iff.mp hC_sub_cb
  have hIn_sub_ball : TauCeti.jordanInside C ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
    have hcb : z ∈ closedBall (0 : ℂ) 1 := hFH_sub_cb (TauCeti.jordanInside_subset_filledHull C hz)
    rw [mem_closedBall_zero_iff] at hcb
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne hcb fun hnorm1 ↦ ?_
    have hz_nC : z ∉ C := (TauCeti.mem_jordanInside_iff.mp hz).2
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC.isClosed.isOpen_compl z hz_nC
    let w : ℂ := ((1 + ε / 2 : ℝ) : ℂ) * z
    have hw_ball : w ∈ ball z ε := by
      rw [mem_ball_iff_norm]
      have hsub : w - z = ((ε / 2 : ℝ) : ℂ) * z := by
        dsimp [w]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε),
        hnorm1, mul_one]
      exact half_lt_self hε
    have hw_out : w ∈ TauCeti.jordanOutside C := TauCeti.mem_jordanOutside_iff.mpr fun hw_fh ↦ by
      have hw_cb := hFH_sub_cb hw_fh
      rw [mem_closedBall_zero_iff] at hw_cb
      have hwn : ‖w‖ = 1 + ε / 2 := by
        dsimp [w]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
          hnorm1, mul_one]
      linarith
    have hsub_out := isPreconnected_compl_subset_jordanOutside hC (convex_ball z ε).isPreconnected
      hball hw_ball hw_out
    exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside C) hz
      (hsub_out (mem_ball_self hε))
  have hSp_sub_out : sphere (0 : ℂ) 1 \ C ⊆ TauCeti.jordanOutside C := fun z ⟨hzS, hzC⟩ ↦ by
    have huniv : z ∈ TauCeti.jordanInside C ∪ C ∪ TauCeti.jordanOutside C := by
      rw [TauCeti.jordanInside_union_self_union_jordanOutside]; trivial
    rcases huniv with (hI | hC') | hO
    · exfalso
      have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hzS
      have h2 : ‖z‖ < 1 := mem_ball_zero_iff.mp (hIn_sub_ball hI)
      linarith
    · exact absurd hC' hzC
    · exact hO
  have hC_inter_sp : C ∩ sphere (0 : ℂ) 1 ⊆ S₃ := fun w ⟨hwC, hwS⟩ ↦ by
    rcases hC_sub_decomp hwC with h3 | (⟨_, ⟨t, rfl⟩, h⟩ | ⟨_, ⟨t, rfl⟩, h⟩) | rfl
    · exact h3
    · exfalso
      have hb := projDisk_mem_ball_of_upperHemisphere (hne_box t).1
      rw [h, mem_ball_zero_iff] at hb; linarith [mem_sphere_zero_iff_norm.mp hwS]
    · exfalso
      have hb := projDisk_mem_ball_of_upperHemisphere (hU₀ t)
      rw [h, mem_ball_zero_iff] at hb; linarith [mem_sphere_zero_iff_norm.mp hwS]
    · exfalso; linarith [mem_ball_zero_iff.mp hp₀_ball, mem_sphere_zero_iff_norm.mp hwS]
  have hSp_nC : ∀ {Z : EuclideanSpace ℝ (Fin 3)}, Z ∈ poincareSphere → Z 2 = 0 →
      (Z 0 < 0 ∨ Z 1 < 0) → projDisk Z ∈ TauCeti.jordanOutside C := fun {Z} hZS hZ2 hneg ↦ by
    refine hSp_sub_out ⟨projDisk_mem_sphere_of_equator hZS hZ2, fun hZC ↦ ?_⟩
    have h3 := hC_inter_sp ⟨hZC, projDisk_mem_sphere_of_equator hZS hZ2⟩
    rcases hneg with h0 | h1
    · linarith [h3.2.1, projDisk_re Z]
    · linarith [h3.2.2, projDisk_im Z]
  have h_notC_of_upper : ∀ {X : EuclideanSpace ℝ (Fin 3)}, X ∈ upperHemisphere →
      X ∉ Set.range γ_ne → X ∉ Set.range γ₀ → X ≠ liftUpperHemisphere P₀ →
      projDisk X ∉ C := fun {X} hXU hnne hn0 hnP0 hC' ↦ by
    rcases hC_sub_decomp hC' with h3 | (⟨_, ⟨t, rfl⟩, h⟩ | ⟨_, ⟨t, rfl⟩, h⟩) | h
    · have hb := projDisk_mem_ball_of_upperHemisphere hXU
      rw [mem_ball_zero_iff] at hb; linarith [mem_sphere_zero_iff_norm.mp h3.1]
    · exact hnne ⟨t, projDisk_injOn_upperHemisphere (hne_box t).1 hXU h⟩
    · exact hn0 ⟨t, projDisk_injOn_upperHemisphere (hU₀ t) hXU h⟩
    · rw [mem_singleton_iff] at h
      exact hnP0 (projDisk_injOn_upperHemisphere hXU (liftUpperHemisphere_mem_upperHemisphere _) h)
  have h_traj_compl : ∀ {X : EuclideanSpace ℝ (Fin 3)}, X ∈ upperHemisphere →
      X ∉ Set.range γ_ne → X ∉ Set.range γ₀ → X ≠ liftUpperHemisphere P₀ →
      (fun t ↦ projDisk (r.sphereSol X t)) '' univ ⊆ Cᶜ := by
    rintro X hXU hnne hn0 hnP0 _ ⟨t, _, rfl⟩
    refine h_notC_of_upper (r.sphereSol_mem_upperHemisphere hXU t) ?_ ?_ ?_
    · rintro ⟨τ, hτ⟩
      have heq := r.sphereField_eq_shift (r.hasDerivAt_sphereSol X) hne_d hτ.symm 0
      rw [r.sphereSol_zero, zero_add] at heq
      exact hnne ⟨τ - t, heq.symm⟩
    · rintro ⟨τ, hτ⟩
      have heq := r.sphereField_eq_shift (r.hasDerivAt_sphereSol X) hd₀ hτ.symm 0
      rw [r.sphereSol_zero, zero_add] at heq
      exact hn0 ⟨τ - t, heq.symm⟩
    · intro hP0
      have hf0 : r.field P₀ = 0 := by
        rw [← mem_stationarySet_iff_field, r.stationarySet_eq_singleton_of_isGeneric hgen]
        simp [P₀]
      exact hnP0 (by simpa [r.sphereSol_zero] using
        r.sphereField_eq_lift_of_hit hf0 (r.hasDerivAt_sphereSol X) hP0 0)
  have h_out_of_tendsto : ∀ {X L : EuclideanSpace ℝ (Fin 3)}, X ∈ upperHemisphere →
      X ∉ Set.range γ_ne → X ∉ Set.range γ₀ → X ≠ liftUpperHemisphere P₀ →
      L ∈ poincareSphere → L 2 = 0 → (L 0 < 0 ∨ L 1 < 0) →
      (Tendsto (r.sphereSol X) atTop (𝓝 L) ∨ Tendsto (r.sphereSol X) atBot (𝓝 L)) →
      projDisk X ∈ TauCeti.jordanOutside C := fun {X L} hXU hnne hn0 hnP0 hLS hL2 hLneg hlim ↦ by
    have hL_out : projDisk L ∈ TauCeti.jordanOutside C := hSp_nC hLS hL2 hLneg
    have hpre_open : IsOpen (projDisk ⁻¹' TauCeti.jordanOutside C) :=
      hC.isOpen_jordanOutside.preimage continuous_projDisk
    have ht_hit : ∃ t : ℝ, projDisk (r.sphereSol X t) ∈ TauCeti.jordanOutside C := by
      rcases hlim with hf | hb
      · exact (hf.eventually (hpre_open.mem_nhds hL_out)).exists
      · exact (hb.eventually (hpre_open.mem_nhds hL_out)).exists
    obtain ⟨t, ht⟩ := ht_hit
    have hc_orb : Continuous (fun s : ℝ ↦ projDisk (r.sphereSol X s)) :=
      continuous_projDisk.comp (continuous_iff_continuousAt.mpr fun s ↦
        (r.hasDerivAt_sphereSol X s).continuousAt)
    have hpre : IsPreconnected ((fun s ↦ projDisk (r.sphereSol X s)) '' univ) :=
      (isPreconnected_univ.image _ hc_orb.continuousOn)
    have hsub := isPreconnected_compl_subset_jordanOutside hC hpre
      (h_traj_compl hXU hnne hn0 hnP0) ⟨t, mem_univ t, rfl⟩ ht
    exact hsub ⟨0, mem_univ 0, by simp [r.sphereSol_zero]⟩
  have hNeg3_out : ∀ X ∈ r.basinNegP3, projDisk X ∈ TauCeti.jordanOutside C := fun X hX ↦ by
    obtain ⟨hX_U, hX_top⟩ := mem_basinNegP3_iff.mp hX
    have hX0 : X ≠ liftUpperHemisphere P₀ := fun h ↦ disjoint_left.mp htrich.2.2.2
      (h ▸ r.lift_stationaryPt_mem_stableManifoldP0 hr hgen) hX
    have hXne : X ∉ Set.range γ_ne := fun ⟨t, ht⟩ ↦ disjoint_left.mp htrich.2.2.2
      (ht ▸ (hγne_stable t).1) hX
    have hX0' : X ∉ Set.range γ₀ := fun ⟨t, ht⟩ ↦ disjoint_left.mp htrich.2.2.1
      (ht ▸ hγ₀_basin t) hX
    exact h_out_of_tendsto hX_U hXne hX0' hX0
      (by simpa [poincareSphere_def] using equatorP3_mem_poincareSphere)
      (by simp [equatorP3_two]) (Or.inl (by simp [equatorP3_zero])) (Or.inl hX_top)
  have hSw_out : ∀ t : ℝ, projDisk (γ_sw t) ∈ TauCeti.jordanOutside C := fun t ↦ by
    have hγsw_sol : ∀ s : ℝ, r.sphereSol (γ_sw t) s = γ_sw (s + t) := fun s ↦
      (r.eq_sphereSol_of_hasDerivAt hsw_d s).symm
    have hst : γ_sw t ∈ r.stableManifoldP0 := mem_stableManifoldP0_iff.mpr ⟨(hsw_box t).1,
      (hsw_top.comp (tendsto_id.atTop_add tendsto_const_nhds)).congr fun s ↦ (hγsw_sol s).symm⟩
    have hneP0 : γ_sw t ≠ liftUpperHemisphere P₀ := fun h ↦ by
      linarith [(hsw_box t).2.1, show (centralProj (γ_sw t)).1 = P₀.1 by
        rw [h, centralProj_liftUpperHemisphere]]
    have hnne : γ_sw t ∉ Set.range γ_ne := fun ⟨τ, hτ⟩ ↦ by
      linarith [(hsw_box t).2.1, (hne_box τ).2.1, congrArg (fun Z ↦ (centralProj Z).1) hτ]
    have hn0 : γ_sw t ∉ Set.range γ₀ := fun ⟨τ, hτ⟩ ↦
      disjoint_left.mp htrich.2.1 (hτ ▸ hγ₀_basin τ) hst
    have hbot_sw : Tendsto (r.sphereSol (γ_sw t)) atBot (𝓝 (-equatorP1)) :=
      (hsw_bot.comp (tendsto_id.atBot_add tendsto_const_nhds)).congr fun s ↦ (hγsw_sol s).symm
    exact h_out_of_tendsto (hsw_box t).1 hnne hn0 hneP0
      (by simpa [poincareSphere_def] using equatorP1_mem_poincareSphere) (by simp)
      (Or.inl (by simp)) (Or.inr hbot_sw)
  have hLower_out : ∀ X ∈ r.basinP1Lower, projDisk X ∈ TauCeti.jordanOutside C := fun X hX ↦ by
    obtain ⟨⟨Y, hY⟩, hYsub, _⟩ := r.omegaLimit_atBot_subset_of_mem_basinP1Lower hr hgen hcap hX
    have hX1 := (mem_basinP1Lower_iff.mp hX).1
    obtain ⟨hX1_U, _⟩ := mem_basinP1_iff.mp hX1
    have hneP0 : X ≠ liftUpperHemisphere P₀ := fun h ↦ disjoint_left.mp htrich.2.1 hX1
      (h ▸ r.lift_stationaryPt_mem_stableManifoldP0 hr hgen)
    have hnne : X ∉ Set.range γ_ne := fun ⟨t, ht⟩ ↦ disjoint_left.mp htrich.2.1 hX1
      (ht ▸ (hγne_stable t).1)
    obtain ⟨_, _, _, _, hdisj_l0⟩ :=
      r.basinP1_subregions_partition hr hgen hcap hU₀ hd₀ hbot₀ htop₀
    have hn0 : X ∉ Set.range γ₀ := disjoint_left.mp hdisj_l0 hX
    have hY_out : projDisk Y ∈ TauCeti.jordanOutside C := by
      rcases hYsub hY with rfl | rfl | rfl
      · exact hSp_nC equatorP3_mem_poincareSphere equatorP3_two
          (Or.inr (by simp [equatorP3_one]))
      · exact hSp_nC (by simpa [poincareSphere_def] using equatorP2_mem_poincareSphere)
          (by simp) (Or.inr (by simp))
      · exact hSp_nC (by simpa [poincareSphere_def] using equatorP1_mem_poincareSphere)
          (by simp) (Or.inl (by simp))
    have hpre_open : IsOpen (projDisk ⁻¹' TauCeti.jordanOutside C) :=
      hC.isOpen_jordanOutside.preimage continuous_projDisk
    rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently] at hY
    have hY' := hY (projDisk ⁻¹' TauCeti.jordanOutside C) (hpre_open.mem_nhds hY_out)
    rw [frequently_atBot] at hY'
    obtain ⟨t, _, ht⟩ := hY' 0
    have hc_orb : Continuous (fun s : ℝ ↦ projDisk (r.sphereSol X s)) :=
      continuous_projDisk.comp (continuous_iff_continuousAt.mpr fun s ↦
        (r.hasDerivAt_sphereSol X s).continuousAt)
    have hsub := isPreconnected_compl_subset_jordanOutside hC (isPreconnected_univ.image _
      hc_orb.continuousOn) (h_traj_compl hX1_U hnne hn0 hneP0) ⟨t, mem_univ t, rfl⟩ ht
    exact hsub ⟨0, mem_univ 0, by simp [r.sphereSol_zero]⟩
  obtain ⟨M_s, hM_s⟩ := r.exists_fst_le_of_gamma_ne hr hgen hcap hne_box hne_d hne_top
  let w₀ : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I
  have hw₀_re : 0 < w₀.re := by simp [w₀]
  have hw₀_im : 0 < w₀.im := by simp [w₀]
  have hw₀_sp : w₀ ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖w₀‖ ^ 2 = 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [w₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add, one_pow]
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hw₀_in_C : w₀ ∈ C := ⟨w₀, hw₀_sp, by simp [jordanMap, hw₀_re.le, hw₀_im.le]⟩
  let S₁₂ : Set ℂ := S₁ ∪ S₂
  have hS₁₂_compact : IsCompact S₁₂ := (isCompact_sphere 0 1).of_isClosed_subset
    (hS₁_cl.union hS₂_cl) (union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1))
  let K_sub : Set ℂ := jordanMap '' S₁₂
  have hK_sub_cl : IsClosed K_sub :=
    (hS₁₂_compact.image_of_continuousOn (hf_cont.mono (union_subset (fun _ h ↦ h.1)
      (fun _ h ↦ h.1)))).isClosed
  have hw₀_nK : w₀ ∉ K_sub := by
    rintro ⟨z, hz, hz_eq⟩
    have hz12 : jordanMap z ∈ projDisk '' Set.range γ_ne ∪ projDisk '' Set.range γ₀ ∪
        {p₀, (1 : ℂ), Complex.I} := by
      rcases hz with h1 | h2
      · rw [hEq1 h1]
        dsimp only [arc1]
        split_ifs with ha hb
        · exact Or.inr (Or.inr (Or.inr (mem_singleton _)))
        · exact Or.inr (Or.inl (mem_singleton _))
        · exact Or.inl (Or.inl ⟨_, ⟨curveParam ((1 - z.im) / 2), rfl⟩, rfl⟩)
      · rw [hEq2 h2]
        dsimp only [arc2]
        split_ifs with ha hb
        · exact Or.inr (Or.inl (mem_singleton _))
        · exact Or.inr (Or.inr (Or.inl (mem_singleton _)))
        · exact Or.inl (Or.inr ⟨_, ⟨curveParam z.re, rfl⟩, rfl⟩)
    rw [hz_eq] at hz12
    rcases hz12 with (⟨_, ⟨t, rfl⟩, h⟩ | ⟨_, ⟨t, rfl⟩, h⟩) | h
    · have hb := projDisk_mem_ball_of_upperHemisphere (hne_box t).1
      rw [h, mem_ball_zero_iff] at hb; linarith [mem_sphere_zero_iff_norm.mp hw₀_sp]
    · have hb := projDisk_mem_ball_of_upperHemisphere (hU₀ t)
      rw [h, mem_ball_zero_iff] at hb; linarith [mem_sphere_zero_iff_norm.mp hw₀_sp]
    · rcases h with hp₀ | h1 | hI
      · rw [← hp₀] at hp₀_ball
        linarith [mem_ball_zero_iff.mp hp₀_ball, mem_sphere_zero_iff_norm.mp hw₀_sp]
      · have hre := congrArg Complex.re h1
        simp only [w₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.one_re] at hre
        have hrt2 : 1 < Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
        rw [div_eq_one_iff_eq (Real.sqrt_pos.mpr two_pos).ne'] at hre; linarith
      · have him := congrArg Complex.im hI
        simp only [w₀, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
          Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add, Complex.I_im] at him
        have hrt2 : 1 < Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
        rw [div_eq_one_iff_eq (Real.sqrt_pos.mpr two_pos).ne'] at him; linarith
  obtain ⟨δ₀, hδ₀, hball_K⟩ := Metric.isOpen_iff.mp hK_sub_cl.isOpen_compl w₀ hw₀_nK
  have hC_sub_SK : C ⊆ S₃ ∪ K_sub := by
    rintro w ⟨z, hz, rfl⟩
    rw [hS_eq] at hz
    rcases hz with h3 | h12
    · exact Or.inl ((hEq3 h3).symm ▸ h3)
    · exact Or.inr ⟨z, h12, rfl⟩
  have hball_compl : ball w₀ δ₀ ∩ ball (0 : ℂ) 1 ⊆ Cᶜ := fun z ⟨hz1, hz2⟩ hzC ↦ by
    rcases hC_sub_SK hzC with h3 | hK
    · exact (mem_ball_zero_iff.mp hz2).ne (mem_sphere_zero_iff_norm.mp h3.1)
    · exact hball_K hz1 hK
  have hbox0 := r.centralProj_trajectory_stationaryPt_to_equatorP1_mem_seBox hr hgen hcap
    hU₀ hd₀ hbot₀ htop₀
  have hMs_props : (∀ c : ℝ, P₀.2 ≤ c → ∀ s : ℝ, M_s < s →
      projDisk (liftUpperHemisphere (s, c)) ∉ C) ∧
      (∀ s : ℝ, P₀.1 < s → projDisk (liftUpperHemisphere (s, P₀.2)) ∉ C) := by
    refine ⟨fun c hc s hs ↦ ?_, fun s hs ↦ ?_⟩
    · refine h_notC_of_upper (liftUpperHemisphere_mem_upperHemisphere _) ?_ ?_ ?_
      · rintro ⟨t, ht⟩
        have h1 := congrArg (fun Z ↦ (centralProj Z).1) ht
        rw [centralProj_liftUpperHemisphere] at h1
        linarith [hM_s t]
      · rintro ⟨t, ht⟩
        have h2 := congrArg (fun Z ↦ (centralProj Z).2) ht
        rw [centralProj_liftUpperHemisphere] at h2
        linarith [(hbox0 t).2]
      · intro h
        have h1 := congrArg (fun Z ↦ (centralProj Z).1) h
        simp only [centralProj_liftUpperHemisphere] at h1
        have hs0_le : P₀.1 < (centralProj (γ_ne 0)).1 := (hne_box 0).2.1
        linarith [hM_s 0]
    · refine h_notC_of_upper (liftUpperHemisphere_mem_upperHemisphere _) ?_ ?_ ?_
      · rintro ⟨t, ht⟩
        have h2 := congrArg (fun Z ↦ (centralProj Z).2) ht
        rw [centralProj_liftUpperHemisphere] at h2
        linarith [(hne_box t).2.2]
      · rintro ⟨t, ht⟩
        have h2 := congrArg (fun Z ↦ (centralProj Z).2) ht
        rw [centralProj_liftUpperHemisphere] at h2
        linarith [(hbox0 t).2]
      · intro h
        have h1 := congrArg (fun Z ↦ (centralProj Z).1) h
        simp only [centralProj_liftUpperHemisphere] at h1
        linarith
  have hUpper_compl : ∀ {X : EuclideanSpace ℝ (Fin 3)}, X ∈ r.basinP1Upper →
      (fun t ↦ projDisk (r.sphereSol X t)) '' univ ⊆ Cᶜ := fun {X} hX ↦ by
    have hX1 := (mem_basinP1Upper_iff.mp hX).1
    obtain ⟨hX1_U, _⟩ := mem_basinP1_iff.mp hX1
    have hneP0 : X ≠ liftUpperHemisphere P₀ := fun h ↦ disjoint_left.mp htrich.2.1 hX1
      (h ▸ r.lift_stationaryPt_mem_stableManifoldP0 hr hgen)
    have hnne : X ∉ Set.range γ_ne := fun ⟨t, ht⟩ ↦ disjoint_left.mp htrich.2.1 hX1
      (ht ▸ (hγne_stable t).1)
    obtain ⟨_, _, _, hdisj_u0, _⟩ :=
      r.basinP1_subregions_partition hr hgen hcap hU₀ hd₀ hbot₀ htop₀
    have hn0 : X ∉ Set.range γ₀ := disjoint_left.mp hdisj_u0 hX
    exact h_traj_compl hX1_U hnne hn0 hneP0
  have hStable_dich : ∀ X ∈ r.stableManifoldP0,
      projDisk X ∈ C ∨ projDisk X ∈ TauCeti.jordanOutside C := fun X hX ↦ by
    by_cases hP0 : X = liftUpperHemisphere P₀
    · exact Or.inl (hP0 ▸ hp₀_in_C)
    · obtain ⟨_, hX_top⟩ := mem_stableManifoldP0_iff.mp hX
      rcases hclass (r.sphereSol X) (r.hasDerivAt_sphereSol X) hX_top
          ⟨0, by simpa [r.sphereSol_zero] using hP0⟩ with ⟨τ, hτ, _⟩ | ⟨τ, hτ, _⟩
      · have hXeq : X = γ_ne τ := by simpa [r.sphereSol_zero] using hτ 0
        exact Or.inl (hXeq ▸ hrange_ne τ)
      · have hXeq : X = γ_sw τ := by simpa [r.sphereSol_zero] using hτ 0
        exact Or.inr (hXeq ▸ hSw_out τ)
  exact ⟨C, hC, hIn_sub_ball, hw₀_in_C, ⟨δ₀, hδ₀, hball_compl⟩, ⟨M_s, hMs_props⟩,
    hrange_0, @hUpper_compl, hLower_out, hNeg3_out, hStable_dich⟩

end ReactionRates

end Papers.arxiv_2101_05532
