module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru-Han Chen, Longguang Li, Jian Zhang,
   Wenyi Zhang, Jing Zhou, "On the Capacity of MISO Optical Intensity Channels With Per-Antenna
   Intensity Constraints", arXiv:2111.11637, https://arxiv.org/abs/2111.11637, DOI:
   https://doi.org/10.1109/tit.2022.3150856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11637.Defs
public import PaperLib.Probability.ConvexOrder.Increasing

import PaperLib.Probability.Copula.Multivariate.Measure

/-!
# Quantiles, Stop-Loss Transform, Convex Order, and Comonotonicity Preliminaries

This module formalizes the mathematical preliminaries of Section III-A through III-D of:
Ru-Han Chen, Longguang Li, Jian Zhang, Wenyi Zhang, and Jing Zhou,
*On the Capacity of MISO Optical Intensity Channels With Per-Antenna Intensity Constraints*
(`arXiv:2111.11637v2`).

## Main declarations

* `IsUnitSupportLaw.quantile_le_iff` (`prop:galois`, `eq:Galois`): Galois inequality on `(0, 1]`
* `prop_quantile`, `quantile_eq_of_map_leftContinuous` (`thm:quantile`, `eq:17`, `eq:18`)
* `stopLossIntegral_eq_callPriceMeasure`, `(P1)-(P4)`, `prop_area` (`Def1`, `prop:area`)
* `convexOrder_iff_stopLossIntegral_le`, `variance_le_of_convexOrder` (`var_order`)
* `isComonotonicLaw_iff_quantile`: comonotonic law equivalence on `ℝⁿ`

## Source correspondence

* Section III-A to III-D (`sec:preliminaries`) of `revised_version_black.tex`
-/

public section

namespace Papers.arxiv_2111_11637

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Dimension and Unit-Support Moment Basics -/

/-- A normalized gain vector `h : Fin n → ℝ` forces positive dimension `0 < n`. -/
lemma IsGainVector.pos_dim {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) : 0 < n := by
  by_contra h0
  have hn : n = 0 := Nat.eq_zero_of_not_pos h0
  subst hn
  have hs := hh.sum_eq_one
  simp at hs

/-- A unit-support probability law has finite `p`-th moment, in particular `MemLp id 2 ν`. -/
theorem IsUnitSupportLaw.memLp_id_two {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) :
    MemLp id 2 ν := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [hν.ae_mem_Icc] with s hs
  rw [id_eq, Real.norm_of_nonneg hs.1]
  exact hs.2

/-- A unit-support probability law has integrable identity map. -/
theorem IsUnitSupportLaw.integrable_id {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) :
    Integrable id ν :=
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  hν.memLp_id_two.integrable one_le_two

/-- The CDF of a unit-support probability law vanishes strictly below `0`. -/
theorem IsUnitSupportLaw.cdf_eq_zero_of_lt {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    {x : ℝ} (hx : x < 0) : cdf ν x = 0 := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine Measure.cdf_eq_zero_of_ae_lt ν ?_
  filter_upwards [hν.ae_mem_Icc] with s hs
  exact hx.trans_le hs.1

/-- The CDF of a unit-support probability law equals `1` from `1` upward. -/
theorem IsUnitSupportLaw.cdf_eq_one_of_le {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    {x : ℝ} (hx : 1 ≤ x) : cdf ν x = 1 := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine Measure.cdf_eq_one_of_ae_le ν ?_
  filter_upwards [hν.ae_mem_Icc] with s hs
  exact hs.2.trans hx

/-! ### Quantile Function and Galois Inequality (`prop:galois`, `thm:quantile`) -/

private lemma le_cdf_quantile_one {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) :
    1 ≤ cdf ν (ν.quantile 1) := by
  have hne : {x : ℝ | (1 : ℝ) ≤ cdf ν x}.Nonempty := ⟨1, (hν.cdf_eq_one_of_le le_rfl).ge⟩
  have key : ∀ r : Set.Ioi (ν.quantile 1), (1 : ℝ) ≤ cdf ν r := by
    rintro ⟨r, hr⟩
    obtain ⟨y, hy, hyr⟩ := exists_lt_of_csInf_lt hne (by simpa [Measure.quantile_def] using hr)
    exact hy.trans (monotone_cdf ν hyr.le)
  have h := le_ciInf key
  rwa [StieltjesFunction.iInf_Ioi_eq] at h

/-- Galois inequality for unit-support laws on `(0, 1]` (`prop:galois`, `eq:Galois`,
`revisionV3_black.tex:434-441`). -/
theorem IsUnitSupportLaw.quantile_le_iff {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    {p x : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) : ν.quantile p ≤ x ↔ p ≤ cdf ν x := by
  rcases eq_or_lt_of_le hp.2 with rfl | hp1
  · constructor
    · intro h
      exact (le_cdf_quantile_one hν).trans (monotone_cdf ν h)
    · intro h
      rw [Measure.quantile_def]
      exact csInf_le (Measure.bddBelow_setOf_le_cdf ν hp.1) h
  · exact Measure.quantile_le_iff ν hp.1 hp1

/-- Strict contrapositive of the Galois inequality on `(0, 1]` (`revisionV3_black.tex:557`). -/
theorem IsUnitSupportLaw.lt_quantile_iff {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    {p x : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) : x < ν.quantile p ↔ cdf ν x < p := by
  simpa only [not_le] using (hν.quantile_le_iff (x := x) hp).not

/-- For a unit-support probability law, `ν.quantile p ∈ [0, 1]` for all `p ∈ (0, 1]`. -/
theorem IsUnitSupportLaw.quantile_mem_Icc {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) : ν.quantile p ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, (hν.quantile_le_iff hp).mpr ((hν.cdf_eq_one_of_le le_rfl).symm ▸ hp.2)⟩
  by_contra hlt
  have hneg : ν.quantile p < 0 := lt_of_not_ge hlt
  obtain ⟨r, hr0, hr1⟩ := exists_between hneg
  have hcdf : p ≤ cdf ν r := (hν.quantile_le_iff hp).mp hr0.le
  rw [hν.cdf_eq_zero_of_lt hr1] at hcdf
  exact hp.1.not_ge hcdf

/-- Equivalence with the paper's constrained `[0, 1]` infimum definition of `Q_X(p)`
(`def:quantile`, `revisionV3_black.tex:429`). -/
theorem IsUnitSupportLaw.quantile_eq_sInf_Icc {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    ν.quantile p = sInf {x ∈ Set.Icc (0 : ℝ) 1 | p ≤ cdf ν x} := by
  have hne : {x ∈ Set.Icc (0 : ℝ) 1 | p ≤ cdf ν x}.Nonempty :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, (hν.cdf_eq_one_of_le le_rfl).symm ▸ hp.2⟩
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_def]
    refine csInf_le_csInf (Measure.bddBelow_setOf_le_cdf ν hp.1) hne ?_
    rintro x ⟨_, hx⟩
    exact hx
  · refine csInf_le ⟨(0 : ℝ), fun _ hx ↦ hx.1.1⟩ ?_
    exact ⟨hν.quantile_mem_Icc hp, (hν.quantile_le_iff hp).mp le_rfl⟩

/-- Monotonicity of `ν.quantile` on the half-open interval `(0, 1]` for unit-support laws. -/
theorem IsUnitSupportLaw.monotoneOn_quantile_Ioc {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) :
    MonotoneOn ν.quantile (Set.Ioc (0 : ℝ) 1) := by
  intro p hp q hq hpq
  have hq_cdf : q ≤ cdf ν (ν.quantile q) := (hν.quantile_le_iff hq).mp le_rfl
  exact (hν.quantile_le_iff hp).mpr (hpq.trans hq_cdf)

/-- Left continuity of `ν.quantile` on `(0, 1]` for unit-support laws
(`revisionV3_black.tex:431`). -/
theorem IsUnitSupportLaw.continuousWithinAt_Iio_quantile_Ioc {ν : Measure ℝ}
    (hν : IsUnitSupportLaw ν) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    ContinuousWithinAt ν.quantile (Set.Iio p) p := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have ha' : max (cdf ν a) 0 < p := max_lt ((hν.lt_quantile_iff hp).mp ha) hp.1
    filter_upwards [Ioo_mem_nhdsLT ha'] with s hs
    exact (hν.lt_quantile_iff ⟨(le_max_right _ _).trans_lt hs.1, hs.2.le.trans hp.2⟩).mpr
      ((le_max_left _ _).trans_lt hs.1)
  · filter_upwards [Ioo_mem_nhdsLT hp.1] with s hs
    exact (hν.monotoneOn_quantile_Ioc ⟨hs.1, hs.2.le.trans hp.2⟩ hp hs.2.le).trans_lt hb

/-- Inverse transform sampling on `(0, 1]` and expectation formula for unit-support laws
(`thm:quantile`, `eq:17`, `eq:18`, `revisionV3_black.tex:449-457`). -/
theorem prop_quantile {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) :
    (volume.restrict (Set.Ioc (0 : ℝ) 1)).map ν.quantile = ν ∧
      ∫ x, x ∂ν = ∫ p in Set.Ioc (0 : ℝ) 1, ν.quantile p := by
  have hres : volume.restrict (Set.Ioo (0 : ℝ) 1) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine ⟨?_, ?_⟩
  · rw [← hres]
    exact Measure.map_quantile_volume_Ioo ν
  · rw [← hres]
    exact (Measure.setIntegral_quantile_eq_integral ν).symm

/-- Converse of Proposition `thm:quantile` (`revisionV3_black.tex:458-461`): if `f : ℝ → ℝ` is
nondecreasing, left-continuous, and `[0, 1]`-valued on `(0, 1]`, then the pushforward of
`Unif(0, 1]` under `f` has quantile function equal to `f` pointwise on `(0, 1]`. -/
theorem quantile_eq_of_map_leftContinuous {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ioc 0 1))
    (hf_lc : ∀ p ∈ Set.Ioc 0 1, ContinuousWithinAt f (Set.Iio p) p)
    (hf_range : ∀ p ∈ Set.Ioc 0 1, f p ∈ Set.Icc (0 : ℝ) 1) :
    let ν := (volume.restrict (Set.Ioc (0 : ℝ) 1)).map f
    IsUnitSupportLaw ν ∧ ∀ p ∈ Set.Ioc (0 : ℝ) 1, ν.quantile p = f p := by
  intro ν
  have hres : volume.restrict (Set.Ioo (0 : ℝ) 1) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hf_meas : AEMeasurable f (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [← hres]
    exact aemeasurable_restrict_of_monotoneOn measurableSet_Ioo
      (hf_mono.mono Set.Ioo_subset_Ioc_self)
  have hvol_prob : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hf_meas).mpr hvol_prob
  have hν_supp : IsUnitSupportLaw ν := by
    rw [isUnitSupportLaw_iff]
    refine ⟨hν_prob, (ae_map_iff hf_meas measurableSet_Icc).mpr ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    exact hf_range p hp
  refine ⟨hν_supp, fun p hp ↦ ?_⟩
  have hgalois : ∀ x : ℝ, p ≤ cdf ν x ↔ f p ≤ x := fun x ↦ by
    have hcdf : cdf ν x =
        (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (f ⁻¹' Set.Iic x) := by
      rw [cdf_eq_real, Measure.real_def,
        Measure.map_apply_of_aemeasurable hf_meas measurableSet_Iic, ← Measure.real_def]
    rw [hcdf]
    constructor
    · intro hle
      by_contra hlt
      have hxf : x < f p := lt_of_not_ge hlt
      have hmem : f ⁻¹' Set.Ioi x ∈ 𝓝[<] p :=
        (hf_lc p hp) (isOpen_Ioi.mem_nhds hxf)
      have hIoo : Set.Ioo (0 : ℝ) p ∈ 𝓝[<] p := Ioo_mem_nhdsLT hp.1
      have : (𝓝[<] p).NeBot := nhdsLT_neBot p
      obtain ⟨u₀, hu₀⟩ := Filter.nonempty_of_mem (Filter.inter_mem hIoo hmem)
      have hu₀_lt : u₀ ∈ Set.Ioo (0 : ℝ) p := hu₀.1
      have hu₀_sub : x < f u₀ := hu₀.2
      have hu₀_Ioc : u₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu₀_lt.1, hu₀_lt.2.le.trans hp.2⟩
      have hsub : f ⁻¹' Set.Iic x ∩ Set.Ioc 0 1 ⊆ Set.Ioc 0 u₀ := by
        intro u ⟨hux, hu_Ioc⟩
        refine ⟨hu_Ioc.1, ?_⟩
        by_contra hu_gt
        have hle_u : u₀ ≤ u := le_of_not_ge hu_gt
        have hfx_u : x < f u := hu₀_sub.trans_le (hf_mono hu₀_Ioc hu_Ioc hle_u)
        exact hfx_u.not_ge hux
      have hvol_le : (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (f ⁻¹' Set.Iic x) ≤ u₀ := by
        rw [Measure.real_def, Measure.restrict_apply' measurableSet_Ioc]
        refine (ENNReal.toReal_mono (by simp) (measure_mono hsub)).trans_eq ?_
        simp [hu₀_lt.1.le]
      exact (hle.trans hvol_le).not_gt hu₀_lt.2
    · intro hfx
      have hsub : Set.Ioc 0 p ⊆ f ⁻¹' Set.Iic x ∩ Set.Ioc 0 1 := fun u hu ↦
        ⟨(hf_mono ⟨hu.1, hu.2.trans hp.2⟩ hp hu.2).trans hfx, hu.1, hu.2.trans hp.2⟩
      rw [Measure.real_def, Measure.restrict_apply' measurableSet_Ioc]
      calc p = (volume (Set.Ioc 0 p)).toReal := by simp [hp.1.le]
        _ ≤ (volume (f ⁻¹' Set.Iic x ∩ Set.Ioc 0 1)).toReal :=
          ENNReal.toReal_mono (measure_ne_top_of_subset Set.inter_subset_right
            (by simp)) (measure_mono hsub)
  have hset : {x : ℝ | p ≤ cdf ν x} = Set.Ici (f p) := by
    ext x
    exact hgalois x
  rw [Measure.quantile_def, hset, csInf_Ici]

/-! ### Stop-Loss Transform (`Def1`, `(P1)-(P4)`, `prop:area`) and Variance Order -/

/-- For unit-support probability laws, `stopLossIntegral ν t` agrees with
`ProbabilityTheory.callPriceMeasure ν t` for every `t ≤ 1`. -/
theorem stopLossIntegral_eq_callPriceMeasure {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    {t : ℝ} (ht : t ≤ 1) : stopLossIntegral ν t = callPriceMeasure ν t := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [stopLossIntegral_def, callPriceMeasure_eq_setIntegral_survivalFun hν.integrable_id t,
    intervalIntegral.integral_of_le ht]
  have hsub : Set.Ioc t 1 ⊆ Set.Ioi t := Set.Ioc_subset_Ioi_self
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  congr 1
  ext x
  rw [Set.indicator_apply, Set.indicator_apply]
  split_ifs with h1 h2 h2
  · exact (survivalFun_def ν x).symm
  · exact absurd (hsub h1) h2
  · have hx1 : 1 < x := lt_of_not_ge fun hx ↦ h1 ⟨h2, hx⟩
    rw [survivalFun_def, hν.cdf_eq_one_of_le hx1.le, sub_self]
  · rfl

/-- `(P1)`: `stopLossIntegral ν t` is nonnegative on `[0, 1]`
(`revisionV3_black.tex:511`). -/
theorem stopLossIntegral_nonneg {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    {t : ℝ} (ht : t ≤ 1) : 0 ≤ stopLossIntegral ν t := by
  rw [stopLossIntegral_eq_callPriceMeasure hν ht]
  exact callPriceMeasure_nonneg ν t

/-- `(P1)`: `stopLossIntegral ν` is nonincreasing on `(-∞, 1]`
(`revisionV3_black.tex:511`). -/
theorem stopLossIntegral_antitoneOn {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) :
    AntitoneOn (stopLossIntegral ν) (Set.Iic 1) := fun _ ht₁ _ ht₂ hle ↦ by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [stopLossIntegral_eq_callPriceMeasure hν ht₁, stopLossIntegral_eq_callPriceMeasure hν ht₂]
  exact antitone_callPriceMeasure hν.integrable_id hle

/-- `(P2)`: `stopLossIntegral ν` is convex on `(-∞, 1]` (`revisionV3_black.tex:512`). -/
theorem stopLossIntegral_convexOn {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) :
    ConvexOn ℝ (Set.Iic 1) (stopLossIntegral ν) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine ⟨convex_Iic 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hconv := convexOn_callPriceMeasure hν.integrable_id
  have hle := hconv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hle ⊢
  have hxy : a * x + b * y ≤ 1 := by
    calc a * x + b * y ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  rw [stopLossIntegral_eq_callPriceMeasure hν hx, stopLossIntegral_eq_callPriceMeasure hν hy,
    stopLossIntegral_eq_callPriceMeasure hν hxy]
  exact hle

/-- `(P3)`: `0 ≤ stopLossIntegral ν t ≤ 1 - t` for `t ∈ [0, 1]` and `stopLossIntegral ν 1 = 0`
(`revisionV3_black.tex:513`). -/
theorem stopLossIntegral_le_one_sub {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    {t : ℝ} (ht : t ≤ 1) : stopLossIntegral ν t ≤ 1 - t := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [stopLossIntegral_eq_callPriceMeasure hν ht, callPriceMeasure_apply]
  have hint : Integrable (callPayoff t) ν :=
    integrable_callPayoff_of_integrable_id hν.integrable_id t
  calc ∫ x, callPayoff t x ∂ν ≤ ∫ _ : ℝ, (1 - t) ∂ν := by
        refine integral_mono_ae hint (integrable_const _) ?_
        filter_upwards [hν.ae_mem_Icc] with x hx
        rw [callPayoff_apply]
        exact max_le (sub_le_sub_right hx.2 t) (sub_nonneg.mpr ht)
    _ = 1 - t := by simp

@[simp]
theorem stopLossIntegral_one (ν : Measure ℝ) : stopLossIntegral ν 1 = 0 := by
  rw [stopLossIntegral_def, intervalIntegral.integral_same]

/-- `(P4)`: `stopLossIntegral ν t = ∫ x, max (x - t) 0 ∂ν` for `t ≤ 1`, and
`stopLossIntegral ν 0 = ∫ x, x ∂ν` (`revisionV3_black.tex:514`). -/
theorem stopLossIntegral_eq_integral_posPart {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    {t : ℝ} (ht : t ≤ 1) : stopLossIntegral ν t = ∫ x, max (x - t) 0 ∂ν := by
  rw [stopLossIntegral_eq_callPriceMeasure hν ht, callPriceMeasure_apply]
  simp only [callPayoff_apply]

theorem stopLossIntegral_zero {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) :
    stopLossIntegral ν 0 = ∫ x, x ∂ν := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [stopLossIntegral_eq_integral_posPart hν zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [hν.ae_mem_Icc] with x hx
  rw [sub_zero, max_eq_left hx.1]

/-- For `t ≤ 0`, `callPriceMeasure ν t = ∫ x, x ∂ν - t` for unit-support laws. -/
theorem callPriceMeasure_of_le_zero {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    {t : ℝ} (ht : t ≤ 0) : callPriceMeasure ν t = (∫ x, x ∂ν) - t := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [callPriceMeasure_apply]
  have hint : Integrable (fun x : ℝ ↦ x) ν := hν.integrable_id
  calc ∫ x, callPayoff t x ∂ν = ∫ x, (x - t) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hν.ae_mem_Icc] with x hx
        exact callPayoff_of_ge (ht.trans hx.1)
    _ = (∫ x, x ∂ν) - t := by
        rw [integral_sub hint (integrable_const t), integral_const, probReal_univ,
          smul_eq_mul, one_mul]

/-- For `1 ≤ t`, `callPriceMeasure ν t = 0` for unit-support laws. -/
theorem callPriceMeasure_of_one_le {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    {t : ℝ} (ht : 1 ≤ t) : callPriceMeasure ν t = 0 := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [callPriceMeasure_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hν.ae_mem_Icc] with x hx
  exact callPayoff_of_le (hx.2.trans ht)

/-- Area interpretation of the stop-loss transform (`prop:area`,
`revisionV3_black.tex:545-572`): `Area(R_t^X) = π_X(t)` for `t ∈ [0, 1]`. -/
theorem prop_area {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    MeasurableSet (quantileAreaRegion ν t) ∧
      (volume.prod volume).real (quantileAreaRegion ν t) = stopLossIntegral ν t := by
  have hmeas_reg : MeasurableSet (quantileAreaRegion ν t) := by
    rw [quantileAreaRegion_def]
    have hm1 : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Set.Ioc 0 1} :=
      measurableSet_Ioc.preimage measurable_fst
    have hm2 : MeasurableSet {q : ℝ × ℝ | t ≤ q.2} :=
      measurableSet_Ici.preimage measurable_snd
    have hm3 : MeasurableSet {q : ℝ × ℝ | q.2 < ν.quantile q.1} :=
      measurableSet_lt measurable_snd ((Measure.measurable_quantile ν).comp measurable_fst)
    exact hm1.inter (hm2.inter hm3)
  refine ⟨hmeas_reg, ?_⟩
  rw [Measure.real_def, Measure.prod_apply hmeas_reg]
  have hswap : ∫⁻ p : ℝ, volume (Prod.mk p ⁻¹' quantileAreaRegion ν t) =
      ∫⁻ y : ℝ, volume ((fun p ↦ (p, y)) ⁻¹' quantileAreaRegion ν t) := by
    have heq1 : ∫⁻ p : ℝ, volume (Prod.mk p ⁻¹' quantileAreaRegion ν t) =
        ∫⁻ q : ℝ × ℝ, (quantileAreaRegion ν t).indicator (fun _ ↦ 1) q ∂(volume.prod volume) :=
      calc ∫⁻ p : ℝ, volume (Prod.mk p ⁻¹' quantileAreaRegion ν t)
          = (volume.prod volume) (quantileAreaRegion ν t) := (Measure.prod_apply hmeas_reg).symm
        _ = ∫⁻ q : ℝ × ℝ, (quantileAreaRegion ν t).indicator (fun _ ↦ 1) q ∂(volume.prod volume) :=
          (lintegral_indicator_one hmeas_reg).symm
    have heq2 : ∫⁻ y : ℝ, volume ((fun p ↦ (p, y)) ⁻¹' quantileAreaRegion ν t) =
        ∫⁻ q : ℝ × ℝ, (quantileAreaRegion ν t).indicator (fun _ ↦ 1) q ∂(volume.prod volume) := by
      have hsym := lintegral_prod_symm
        (fun q : ℝ × ℝ ↦ (quantileAreaRegion ν t).indicator (fun _ ↦ (1 : ℝ≥0∞)) q)
        (measurable_const.indicator hmeas_reg).aemeasurable (μ := volume) (ν := volume)
      rw [hsym]
      refine lintegral_congr fun y ↦ ?_
      have hmeas_y : MeasurableSet ((fun p ↦ (p, y)) ⁻¹' quantileAreaRegion ν t) :=
        hmeas_reg.preimage (measurable_id.prodMk measurable_const)
      calc volume ((fun p ↦ (p, y)) ⁻¹' quantileAreaRegion ν t)
          = ∫⁻ p : ℝ, ((fun p ↦ (p, y)) ⁻¹' quantileAreaRegion ν t).indicator 1 p :=
            (lintegral_indicator_one hmeas_y).symm
        _ = ∫⁻ p : ℝ, (quantileAreaRegion ν t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, y) :=
            lintegral_congr fun p ↦ by
              by_cases hp : (p, y) ∈ quantileAreaRegion ν t <;> simp [hp]
    exact heq1.trans heq2.symm
  rw [hswap]
  have hslice : ∀ y : ℝ, volume ((fun p ↦ (p, y)) ⁻¹' quantileAreaRegion ν t) =
      if y ∈ Set.Icc t 1 then ENNReal.ofReal (1 - cdf ν y) else 0 := fun y ↦ by
    have hset : ((fun p ↦ (p, y)) ⁻¹' quantileAreaRegion ν t) =
        if y ∈ Set.Icc t 1 then Set.Ioc (cdf ν y) 1 else ∅ := by
      ext p
      simp only [Set.mem_preimage, mem_quantileAreaRegion_iff]
      split_ifs with hy
      · constructor
        · rintro ⟨hp, _, hyq⟩
          exact ⟨(hν.lt_quantile_iff hp).mp hyq, hp.2⟩
        · rintro ⟨hcp, hp1⟩
          have hp0 : 0 < p := (cdf_nonneg ν y).trans_lt hcp
          exact ⟨⟨hp0, hp1⟩, hy.1, (hν.lt_quantile_iff ⟨hp0, hp1⟩).mpr hcp⟩
      · constructor
        · rintro ⟨hp, hty, hyq⟩
          have hcp : cdf ν y < p := (hν.lt_quantile_iff hp).mp hyq
          have hy1 : y ≤ 1 := by
            by_contra hy_gt
            have hc1 : cdf ν y = 1 := hν.cdf_eq_one_of_le (le_of_not_ge hy_gt)
            rw [hc1] at hcp
            exact hcp.not_ge hp.2
          exact hy ⟨hty, hy1⟩
        · exact False.elim
    rw [hset]
    split_ifs with hy
    · rw [Real.volume_Ioc]
    · simp
  simp_rw [hslice]
  have hlint : (∫⁻ y : ℝ, if y ∈ Set.Icc t 1 then ENNReal.ofReal (1 - cdf ν y) else 0) =
      ∫⁻ y in Set.Ioc t 1, ENNReal.ofReal (1 - cdf ν y) := by
    have hfun : (fun y : ℝ ↦ if y ∈ Set.Icc t 1 then ENNReal.ofReal (1 - cdf ν y) else 0) =
        (Set.Icc t 1).indicator (fun y ↦ ENNReal.ofReal (1 - cdf ν y)) := by
      ext y; simp [Set.indicator_apply]
    rw [hfun, lintegral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [hlint]
  have hf_int : IntegrableOn (fun y ↦ 1 - cdf ν y) (Set.Ioc t 1) volume := by
    have hmeas : Measurable fun y ↦ 1 - cdf ν y :=
      measurable_const.sub (monotone_cdf ν).measurable
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards with y
    have h0 : 0 ≤ cdf ν y := cdf_nonneg ν y
    have h1 : cdf ν y ≤ 1 := cdf_le_one ν y
    rw [Real.norm_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  have hf_nn : ∀ᵐ y ∂(volume.restrict (Set.Ioc t 1)), 0 ≤ 1 - cdf ν y :=
    ae_of_all _ fun y ↦ sub_nonneg.mpr (cdf_le_one ν y)
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, ENNReal.toReal_ofReal]
  · rw [stopLossIntegral_def, intervalIntegral.integral_of_le ht.2]
  · exact setIntegral_nonneg measurableSet_Ioc fun y _ ↦ sub_nonneg.mpr (cdf_le_one ν y)

/-- Arbitrary-convex-function characterization of `ConvexOrder` on `ℝ` (`Muller1996IME`,
`revisionV3_black.tex:582-583`). -/
theorem ConvexOrder.integral_convex_le {ν₁ ν₂ : Measure ℝ} (hcx : ConvexOrder ν₁ ν₂)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (h1 : Integrable f ν₁) (h2 : Integrable f ν₂) :
    ∫ x, f x ∂ν₁ ≤ ∫ y, f y ∂ν₂ :=
  hcx.isConvexOrderLe.integral_le hf h1 h2

/-- Stop-loss characterization of `ConvexOrder` for unit-support probability laws
(`revisionV3_black.tex:584-587`): `X ≤_cx Y` iff `π_X(0) = π_Y(0)` and `π_X(t) ≤ π_Y(t)` on
`[0, 1]`. -/
theorem convexOrder_iff_stopLossIntegral_le {ν₁ ν₂ : Measure ℝ} (h₁ : IsUnitSupportLaw ν₁)
    (h₂ : IsUnitSupportLaw ν₂) :
    ConvexOrder ν₁ ν₂ ↔
      stopLossIntegral ν₁ 0 = stopLossIntegral ν₂ 0 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, stopLossIntegral ν₁ t ≤ stopLossIntegral ν₂ t := by
  have : IsProbabilityMeasure ν₁ := h₁.isProbabilityMeasure
  have : IsProbabilityMeasure ν₂ := h₂.isProbabilityMeasure
  rw [convexOrder_iff_isCallConvexOrder, isCallConvexOrder_iff]
  constructor
  · rintro ⟨_, _, hmean, hcall⟩
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [stopLossIntegral_zero h₁, stopLossIntegral_zero h₂, hmean]
    · rw [stopLossIntegral_eq_callPriceMeasure h₁ ht.2,
        stopLossIntegral_eq_callPriceMeasure h₂ ht.2]
      exact hcall t
  · rintro ⟨h0, hle⟩
    have hmean : ∫ x, x ∂ν₁ = ∫ y, y ∂ν₂ := by
      rwa [← stopLossIntegral_zero h₁, ← stopLossIntegral_zero h₂]
    refine ⟨h₁.integrable_id, h₂.integrable_id, hmean, fun K ↦ ?_⟩
    rcases le_or_gt K 0 with hK0 | hK0
    · rw [callPriceMeasure_of_le_zero h₁ hK0, callPriceMeasure_of_le_zero h₂ hK0, hmean]
    · rcases le_or_gt K 1 with hK1 | hK1
      · rw [← stopLossIntegral_eq_callPriceMeasure h₁ hK1,
          ← stopLossIntegral_eq_callPriceMeasure h₂ hK1]
        exact hle K ⟨hK0.le, hK1⟩
      · rw [callPriceMeasure_of_one_le h₁ hK1.le, callPriceMeasure_of_one_le h₂ hK1.le]

/-- Equivalent form of `convexOrder_iff_stopLossIntegral_le` stating `∫ x, x ∂ν₁ = ∫ y, y ∂ν₂`. -/
theorem convexOrder_iff_integral_eq_and_stopLossIntegral_le {ν₁ ν₂ : Measure ℝ}
    (h₁ : IsUnitSupportLaw ν₁) (h₂ : IsUnitSupportLaw ν₂) :
    ConvexOrder ν₁ ν₂ ↔
      ∫ x, x ∂ν₁ = ∫ y, y ∂ν₂ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, stopLossIntegral ν₁ t ≤ stopLossIntegral ν₂ t := by
  rw [convexOrder_iff_stopLossIntegral_le h₁ h₂, stopLossIntegral_zero h₁,
    stopLossIntegral_zero h₂]

/-- Variance monotonicity under convex order (`var_order`, `revisionV3_black.tex:591-596`). -/
theorem variance_le_of_convexOrder {ν₁ ν₂ : Measure ℝ} (h₁ : IsUnitSupportLaw ν₁)
    (h₂ : IsUnitSupportLaw ν₂) (hcx : ConvexOrder ν₁ ν₂) :
    Var[id; ν₁] ≤ Var[id; ν₂] :=
  hcx.isIncreasingConvexOrder.variance_le_of_integral_eq hcx.integral_id_eq
    h₁.memLp_id_two h₂.memLp_id_two

/-- Integral form of variance monotonicity (`var_order`, `revisionV3_black.tex:594`). -/
theorem integral_sq_sub_mean_le_of_convexOrder {ν₁ ν₂ : Measure ℝ} (h₁ : IsUnitSupportLaw ν₁)
    (h₂ : IsUnitSupportLaw ν₂) (hcx : ConvexOrder ν₁ ν₂) :
    ∫ x, (x - ∫ y, y ∂ν₁) ^ 2 ∂ν₁ ≤ ∫ x, (x - ∫ y, y ∂ν₂) ^ 2 ∂ν₂ := by
  have : IsProbabilityMeasure ν₁ := h₁.isProbabilityMeasure
  have : IsProbabilityMeasure ν₂ := h₂.isProbabilityMeasure
  have hv := variance_le_of_convexOrder h₁ h₂ hcx
  rw [variance_eq_integral aemeasurable_id, variance_eq_integral aemeasurable_id] at hv
  simpa only [id_eq] using hv

/-! ### Comonotonicity Characterizations (`Def1`, `revisionV3_black.tex:603-616`) -/

/-- The range of a family of nondecreasing functions on a preordered domain is a comonotonic set
in `Fin n → ℝ`. -/
theorem isComonotonicSet_image_of_monotoneOn {n : ℕ} {D : Set ℝ} {φ : ℝ → Fin n → ℝ}
    (hφ : ∀ k, MonotoneOn (fun u ↦ φ u k) D) : IsComonotonicSet (φ '' D) := by
  rw [isComonotonicSet_iff]
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  rcases le_total u v with huv | hvu
  · exact Or.inl fun k ↦ hφ k hu hv huv
  · exact Or.inr fun k ↦ hφ k hv hu hvu

/-- Pushforward of any measure on `ℝ` concentrated on `D` under a family of monotone-on-`D` maps
is a comonotonic law. -/
theorem isComonotonicLaw_map_of_monotoneOn {n : ℕ} {ρ : Measure ℝ}
    {D : Set ℝ} (hD : ρ Dᶜ = 0) {φ : ℝ → Fin n → ℝ}
    (hφ_meas : AEMeasurable φ ρ) (hφ_mono : ∀ k, MonotoneOn (fun u ↦ φ u k) D) :
    IsComonotonicLaw (ρ.map φ) := by
  rw [isComonotonicLaw_iff]
  refine ⟨closure (φ '' D), isClosed_closure.measurableSet, ?_, ?_⟩
  · rw [isComonotonicSet_iff]
    intro x hx y hy
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hxy, hyx⟩
    simp only [Pi.le_def, not_forall, not_le] at hxy hyx
    rcases hxy with ⟨i, hi⟩
    rcases hyx with ⟨j, hj⟩
    let mi : ℝ := (y i + x i) / 2
    let mj : ℝ := (x j + y j) / 2
    let U : Set (Fin n → ℝ) := {z | mi < z i ∧ z j < mj}
    let V : Set (Fin n → ℝ) := {w | w i < mi ∧ mj < w j}
    have hU : IsOpen U := (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply j) continuous_const)
    have hV : IsOpen V := (isOpen_lt (continuous_apply i) continuous_const).inter
      (isOpen_lt continuous_const (continuous_apply j))
    have hxU : x ∈ U := ⟨by dsimp only [mi]; linarith, by dsimp only [mj]; linarith⟩
    have hyV : y ∈ V := ⟨by dsimp only [mi]; linarith, by dsimp only [mj]; linarith⟩
    obtain ⟨z, hzU, ⟨u, hu, hzu⟩⟩ := mem_closure_iff.mp hx U hU hxU
    obtain ⟨w, hwV, ⟨v, hv, hwv⟩⟩ := mem_closure_iff.mp hy V hV hyV
    subst hzu
    subst hwv
    rcases le_total u v with huv | hvu
    · exact (hφ_mono i hu hv huv).not_gt (hwV.1.trans hzU.1)
    · exact (hφ_mono j hv hu hvu).not_gt (hzU.2.trans hwV.2)
  · rw [Measure.map_apply_of_aemeasurable hφ_meas isClosed_closure.measurableSet.compl]
    have hsub : φ ⁻¹' (closure (φ '' D))ᶜ ⊆ Dᶜ := fun u hu hD_mem ↦
      hu (subset_closure ⟨u, hD_mem, rfl⟩)
    exact measure_mono_null hsub hD

private lemma measureReal_inter_full {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {S T : Set α} (hS : MeasurableSet S) (hS_null : μ Sᶜ = 0) :
    μ.real (S ∩ T) = μ.real T := by
  rw [Set.inter_comm, Measure.real_def, Measure.real_def]
  congr 1
  have hdiff : μ (T \ S) = 0 := measure_mono_null (fun _ h ↦ h.2) hS_null
  have hadd := measure_inter_add_sdiff (μ := μ) T hS
  rw [hdiff, add_zero] at hadd
  exact hadd

/-- Characterization of comonotonic probability laws on `ℝⁿ` via marginal quantile transforms of
`Unif(0, 1]` (`Def1`, `revisionV3_black.tex:609-616`). -/
theorem isComonotonicLaw_iff_quantile {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] :
    IsComonotonicLaw μ ↔
      μ = (volume.restrict (Set.Ioc (0 : ℝ) 1)).map
        (fun u k ↦ (μ.map (fun x ↦ x k)).quantile u) := by
  let f : ℝ → Fin n → ℝ := fun u k ↦ (μ.map (fun x ↦ x k)).quantile u
  have hres : volume.restrict (Set.Ioo (0 : ℝ) 1) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hf_meas : Measurable f :=
    Measurable.of_eval fun k ↦ Measure.measurable_quantile _
  constructor
  · rw [isComonotonicLaw_iff]
    rintro ⟨S, hS_meas, hS_comon, hS_null⟩
    rw [isComonotonicSet_iff] at hS_comon
    have hprob_vol : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    have hprob_map : IsProbabilityMeasure ((volume.restrict (Set.Ioc (0 : ℝ) 1)).map f) :=
      (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr hprob_vol
    refine eq_of_forall_measureReal_Iic_eq fun x ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hx1 : Set.Iic x = Set.univ := by
        ext y; simp [Subsingleton.elim y x]
      rw [hx1]
      simp
    · let A : Fin n → Set (Fin n → ℝ) := fun k ↦ S ∩ {y | y k ≤ x k}
      have hchain : ∀ j k : Fin n, A j ⊆ A k ∨ A k ⊆ A j := by
        intro j k
        by_contra hnot
        rw [not_or] at hnot
        rcases Set.not_subset.mp hnot.1 with ⟨y₁, ⟨hy₁S, hy₁j⟩, hy₁k⟩
        rcases Set.not_subset.mp hnot.2 with ⟨y₂, ⟨hy₂S, hy₂k⟩, hy₂j⟩
        have hy₁k' : x k < y₁ k := lt_of_not_ge fun hle ↦ hy₁k ⟨hy₁S, hle⟩
        have hy₂j' : x j < y₂ j := lt_of_not_ge fun hle ↦ hy₂j ⟨hy₂S, hle⟩
        rcases hS_comon y₁ hy₁S y₂ hy₂S with h12 | h21
        · exact (hy₁k'.trans_le (h12 k)).not_ge hy₂k
        · exact (hy₂j'.trans_le (h21 j)).not_ge hy₁j
      have hmin : ∃ k₀ : Fin n, ∀ k : Fin n, A k₀ ⊆ A k := by
        have hstep : ∀ (t : Finset (Fin n)), t.Nonempty →
            ∃ k₀ ∈ t, ∀ k ∈ t, A k₀ ⊆ A k := by
          intro t ht
          induction t using Finset.induction with
          | empty => exact absurd rfl ht.ne_empty
          | @insert a s ha ih =>
            rcases s.eq_empty_or_nonempty with rfl | hs_ne
            · exact ⟨a, Finset.mem_singleton_self a, fun k hk ↦ by
                rw [Finset.mem_singleton.mp hk]⟩
            · obtain ⟨k₁, hk₁s, hk₁_min⟩ := ih hs_ne
              rcases hchain a k₁ with hak₁ | hk₁a
              · refine ⟨a, Finset.mem_insert_self a s, fun k hk ↦ ?_⟩
                rcases Finset.mem_insert.mp hk with rfl | hks
                · exact Subset.rfl
                · exact hak₁.trans (hk₁_min k hks)
              · refine ⟨k₁, Finset.mem_insert_of_mem hk₁s, fun k hk ↦ ?_⟩
                rcases Finset.mem_insert.mp hk with rfl | hks
                · exact hk₁a
                · exact hk₁_min k hks
        obtain ⟨k₀, _, hk₀⟩ := hstep Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        exact ⟨k₀, fun k ↦ hk₀ k (Finset.mem_univ k)⟩
      rcases hmin with ⟨k₀, hk₀⟩
      have hinter : S ∩ Set.Iic x = A k₀ := by
        refine Subset.antisymm (fun y ⟨hyS, hyx⟩ ↦ ⟨hyS, hyx k₀⟩) ?_
        intro y hy
        exact ⟨(hk₀ k₀ hy).1, fun k ↦ (hk₀ k hy).2⟩
      have hμ_Ak : ∀ k, μ.real (A k) = cdf (μ.map fun y ↦ y k) (x k) := fun k ↦ by
        have hm : μ.real {y : Fin n → ℝ | y k ≤ x k} = cdf (μ.map fun y ↦ y k) (x k) := by
          rw [Measure.cdf_map μ (fun y ↦ y k) (measurable_pi_apply k).aemeasurable (x k)]
          rfl
        rw [← hm]
        exact measureReal_inter_full μ hS_meas hS_null
      have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let c : ℝ := Finset.univ.inf' hne_fin fun k ↦ cdf (μ.map fun y ↦ y k) (x k)
      have hμ_Iic : μ.real (Set.Iic x) = c := by
        have h1 : μ.real (Set.Iic x) = μ.real (S ∩ Set.Iic x) :=
          (measureReal_inter_full μ hS_meas hS_null).symm
        rw [h1, hinter, hμ_Ak k₀]
        refine le_antisymm ?_ (Finset.inf'_le _ (Finset.mem_univ k₀))
        refine (Finset.le_inf'_iff _ _).mpr fun k _ ↦ ?_
        rw [← hμ_Ak k₀, ← hμ_Ak k]
        exact measureReal_mono (hk₀ k)
      rw [hμ_Iic, ← hres, Measure.real_def, Measure.map_apply hf_meas measurableSet_Iic,
        Measure.restrict_apply (hf_meas measurableSet_Iic)]
      have hc0 : 0 ≤ c := (Finset.le_inf'_iff _ _).mpr fun k _ ↦ cdf_nonneg _ _
      have hc1 : c ≤ 1 := (Finset.inf'_le _ (Finset.mem_univ k₀)).trans (cdf_le_one _ _)
      have hpre : f ⁻¹' Set.Iic x ∩ Set.Ioo 0 1 = Set.Ioo 0 1 ∩ Set.Iic c := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo]
        constructor
        · rintro ⟨hu_le, hu0, hu1⟩
          refine ⟨⟨hu0, hu1⟩, (Finset.le_inf'_iff _ _).mpr fun k _ ↦ ?_⟩
          exact (Measure.quantile_le_iff _ hu0 hu1).mp (hu_le k)
        · rintro ⟨⟨hu0, hu1⟩, huc⟩
          refine ⟨fun k ↦ ?_, hu0, hu1⟩
          exact (Measure.quantile_le_iff _ hu0 hu1).mpr
            (huc.trans (Finset.inf'_le _ (Finset.mem_univ k)))
      rw [hpre]
      rcases eq_or_lt_of_le hc1 with hc_eq | hc_lt
      · have hset_eq : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic c = Set.Ioo 0 1 := by
          rw [hc_eq]
          ext u
          simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, and_iff_left_iff_imp]
          intro hu; exact hu.2.le
        rw [hset_eq, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, hc_eq]
      · have hset_eq : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic c = Set.Ioc 0 c := by
          ext u
          simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
          exact ⟨fun ⟨⟨h0, _⟩, huc⟩ ↦ ⟨h0, huc⟩,
            fun ⟨h0, huc⟩ ↦ ⟨⟨h0, huc.trans_lt hc_lt⟩, huc⟩⟩
        rw [hset_eq, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hc0]
  · intro hμ
    rw [hμ, ← hres]
    have hD : (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.restrict_apply' measurableSet_Ioo, Set.compl_inter_self, measure_empty]
    exact isComonotonicLaw_map_of_monotoneOn hD hf_meas.aemeasurable fun k ↦
      Measure.monotoneOn_quantile _

/-- Variant of `isComonotonicLaw_iff_quantile` using `volume.restrict (Set.Ioo 0 1)`. -/
theorem isComonotonicLaw_iff_quantile_Ioo {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] :
    IsComonotonicLaw μ ↔
      μ = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
        (fun u k ↦ (μ.map (fun x ↦ x k)).quantile u) := by
  have hres : volume.restrict (Set.Ioo (0 : ℝ) 1) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [hres]
  exact isComonotonicLaw_iff_quantile μ

end Papers.arxiv_2111_11637

end
