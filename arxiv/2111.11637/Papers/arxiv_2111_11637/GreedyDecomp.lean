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

public import Papers.arxiv_2111_11637.MaxConvex

/-!
# Greedily-Constructed Quantiles, Necessity Lemma, and Iterative Greedy Decomposition

This module formalizes Proposition `prop:SLT`, Lemma `lemma:necessary`, and the core
iterative greedy-decomposition engine of Section VI-A and VI-B (`sec:proof_main`) of:
Ru-Han Chen, Longguang Li, Jian Zhang, Wenyi Zhang, and Jing Zhou,
*On the Capacity of MISO Optical Intensity Channels With Per-Antenna Intensity Constraints*
(`arXiv:2111.11637v2`).

## Main declarations

* `stopLossIntegral_eq_callPriceMeasure_of_real`, `continuous_stopLossIntegral`:
  extension of `stopLossIntegral` to all `t : ℝ` and global continuity for unit-support laws
* `greedyMap_eq_min_add_posPart`, `continuous_greedyMap`, `monotone_greedyMap`:
  algebraic normal form, continuity, and monotonicity of `φ(s; v, z)` (`eq:parametric2`)
* `prop_slt`: Proposition 9 (`revised_version_black.tex`) characterizing the quantile
  function `ψ_S(p; v, z)` and stop-loss transform `π_R(t)` of `R = φ(S; v, z)`
* `lemma_necessary`: Lemma 1 (`revised_version_black.tex`) bounding
  `π_S(H_J)` for every `(h, α)`-decomposable law and every subset `J ⊆ Fin n`
* `greedyMap_step`, `exists_greedyMap_chain`: constructive one-step and full-chain greedy
  decomposition under `ConvexOrder ν (maxConvexMeasure h α)` (`revised_version_black.tex`)

## Source correspondence

* Section VI-A (`sec:main_proof`) of `revised_version_black.tex` (`arXiv:2111.11637v2`)
* Section VI-B (`sec:proof_main`) of `revised_version_black.tex`
-/

public section

namespace Papers.arxiv_2111_11637

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

/-! ### Global Stop-Loss Identities and Continuity -/

/-- For a unit-support law `ν` and `t ≥ 1`, `stopLossIntegral ν t = 0`. -/
lemma stopLossIntegral_of_one_le {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) {t : ℝ}
    (ht : 1 ≤ t) : stopLossIntegral ν t = 0 := by
  rw [stopLossIntegral_def, intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
  have hzero : ∫ x in Set.Ioc 1 t, (1 - cdf ν x) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [hν.cdf_eq_one_of_le hx.1.le, sub_self]
  rw [hzero, neg_zero]

/-- For a unit-support law `ν`, `stopLossIntegral ν t = callPriceMeasure ν t` for all `t : ℝ`. -/
theorem stopLossIntegral_eq_callPriceMeasure_of_real {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    (t : ℝ) : stopLossIntegral ν t = callPriceMeasure ν t := by
  rcases le_or_gt t 1 with ht | ht
  · exact stopLossIntegral_eq_callPriceMeasure hν ht
  · rw [stopLossIntegral_of_one_le hν ht.le, callPriceMeasure_of_one_le hν ht.le]

/-- Global continuity of `stopLossIntegral ν` on `ℝ` for unit-support laws. -/
theorem continuous_stopLossIntegral {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) :
    Continuous (stopLossIntegral ν) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hfun : stopLossIntegral ν = callPriceMeasure ν :=
    funext (stopLossIntegral_eq_callPriceMeasure_of_real hν)
  rw [hfun]
  have hconv : ConvexOn ℝ Set.univ (callPriceMeasure ν) :=
    convexOn_callPriceMeasure hν.integrable_id
  simpa only [continuousOn_univ] using hconv.continuousOn isOpen_univ

/-- For `x ≤ M` a.e. under `ν` (`IsUnitSupportLaw ν`), `stopLossIntegral ν M = 0`. -/
lemma stopLossIntegral_eq_zero_of_ae_le {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) {M : ℝ}
    (hM : ∀ᵐ x ∂ν, x ≤ M) : stopLossIntegral ν M = 0 := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [stopLossIntegral_eq_callPriceMeasure_of_real hν, callPriceMeasure_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hM] with x hx
  exact callPayoff_of_le hx

/-! ### Algebraic Normal Form and Regularity of `greedyMap` (`eq:parametric2`) -/

/-- Algebraic decomposition `greedyMap v z s = min s v + max (s - (v + z)) 0` for `0 ≤ z`. -/
lemma greedyMap_eq_min_add_posPart {v z : ℝ} (hz : 0 ≤ z) (s : ℝ) :
    greedyMap v z s = min s v + max (s - (v + z)) 0 := by
  rw [greedyMap_apply]
  split_ifs with h1 h2
  · rw [min_eq_left h1, max_eq_right (by linarith), add_zero]
  · have hlt : v < s := lt_of_not_ge h1
    rw [min_eq_right hlt.le, max_eq_right (sub_nonpos.mpr h2), add_zero]
  · have hgt : v + z < s := lt_of_not_ge h2
    rw [min_eq_right (by linarith), max_eq_left (sub_nonneg.mpr hgt.le)]
    ring

/-- Continuity of `greedyMap v z` on `ℝ` for `0 ≤ z`. -/
theorem continuous_greedyMap {v z : ℝ} (hz : 0 ≤ z) : Continuous (greedyMap v z) := by
  have hfun : greedyMap v z = fun s ↦ min s v + max (s - (v + z)) 0 :=
    funext (greedyMap_eq_min_add_posPart hz)
  rw [hfun]
  fun_prop

/-- Monotonicity of `greedyMap v z` on `ℝ` for `0 ≤ z`. -/
theorem monotone_greedyMap {v z : ℝ} (hz : 0 ≤ z) : Monotone (greedyMap v z) := by
  intro s₁ s₂ hs
  rw [greedyMap_eq_min_add_posPart hz, greedyMap_eq_min_add_posPart hz]
  exact add_le_add (min_le_min hs le_rfl) (max_le_max (sub_le_sub_right hs _) le_rfl)

/-- Pointwise bounds `0 ≤ greedyMap v z s ≤ s` when `0 ≤ v`, `0 ≤ z`, and `0 ≤ s`. -/
lemma greedyMap_mem_Icc_of_nonneg {v z s : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z) (hs : 0 ≤ s) :
    greedyMap v z s ∈ Set.Icc 0 s := by
  rw [greedyMap_apply]
  split_ifs with h1 h2
  · exact ⟨hs, le_rfl⟩
  · exact ⟨hv, (lt_of_not_ge h1).le⟩
  · have hgt : v + z < s := lt_of_not_ge h2
    exact ⟨by linarith, by linarith⟩

/-- Pointwise upper bound `greedyMap v z s ≤ M` whenever `s ≤ M + z` and `v ≤ M`. -/
lemma greedyMap_le_of_le {v z M s : ℝ} (hz : 0 ≤ z) (hvM : v ≤ M) (hsM : s ≤ M + z) :
    greedyMap v z s ≤ M := by
  rw [greedyMap_eq_min_add_posPart hz]
  rcases le_total s (v + z) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), add_zero]
    exact (min_le_right s v).trans hvM
  · rw [min_eq_right (by linarith), max_eq_left (sub_nonneg.mpr h)]
    linarith

/-- Continuity and monotonicity of the increment `(s - greedyMap v z s) / z` for `0 < z`. -/
lemma continuous_sub_greedyMap_div {v z : ℝ} (hz : 0 < z) :
    Continuous (fun s ↦ (s - greedyMap v z s) / z) :=
  (continuous_id.sub (continuous_greedyMap hz.le)).div_const z

lemma monotone_sub_greedyMap_div {v z : ℝ} (hz : 0 < z) :
    Monotone (fun s ↦ (s - greedyMap v z s) / z) := by
  have heq : (fun s ↦ (s - greedyMap v z s) / z) =
      fun s ↦ min (max (s - v) 0) z / z := by
    ext s
    rw [greedyMap_eq_min_add_posPart hz.le]
    congr 1
    rcases le_total s v with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith), max_eq_right (sub_nonpos.mpr h1),
        min_eq_left hz.le]
      ring
    · rcases le_total s (v + z) with h2 | h2
      · rw [min_eq_right h1, max_eq_right (sub_nonpos.mpr h2), max_eq_left (sub_nonneg.mpr h1),
          min_eq_left (by linarith)]
        ring
      · rw [min_eq_right h1, max_eq_left (sub_nonneg.mpr h2), max_eq_left (sub_nonneg.mpr h1),
          min_eq_right (by linarith)]
        ring
  rw [heq]
  intro s₁ s₂ hs
  exact div_le_div_of_nonneg_right
    (min_le_min (max_le_max (sub_le_sub_right hs v) le_rfl) le_rfl) hz.le

lemma sub_greedyMap_div_mem_Icc {v z : ℝ} (hz : 0 < z) (s : ℝ) :
    (s - greedyMap v z s) / z ∈ Set.Icc (0 : ℝ) 1 := by
  rw [greedyMap_eq_min_add_posPart hz.le]
  rcases le_total s v with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith), add_zero, sub_self, zero_div]
    exact ⟨le_rfl, zero_le_one⟩
  · rcases le_total s (v + z) with h2 | h2
    · rw [min_eq_right h1, max_eq_right (sub_nonpos.mpr h2), add_zero]
      exact ⟨div_nonneg (sub_nonneg.mpr h1) hz.le, (div_le_one hz).mpr (by linarith)⟩
    · rw [min_eq_right h1, max_eq_left (sub_nonneg.mpr h2)]
      have heq : (s - (v + (s - (v + z)))) / z = 1 := by
        rw [show s - (v + (s - (v + z))) = z by ring, div_self hz.ne']
      rw [heq]
      exact ⟨zero_le_one, le_rfl⟩

/-- Pointwise call-payoff decomposition for `greedyMap v z s`. -/
private lemma callPayoff_greedyMap_eq {v z : ℝ} (hz : 0 ≤ z) (t s : ℝ) :
    callPayoff t (greedyMap v z s) =
      if t ≤ v then callPayoff t s - callPayoff v s + callPayoff (v + z) s
      else callPayoff (t + z) s := by
  simp only [callPayoff_apply]
  split_ifs with htv
  · rw [greedyMap_apply]
    split_ifs with h1 h2
    · have hvs : max (s - v) 0 = 0 := max_eq_right (sub_nonpos.mpr h1)
      have hvzs : max (s - (v + z)) 0 = 0 := max_eq_right (by linarith)
      rw [hvs, hvzs, sub_zero, add_zero]
    · have hsv : v < s := lt_of_not_ge h1
      rw [max_eq_left (sub_nonneg.mpr htv), max_eq_left (sub_nonneg.mpr (htv.trans hsv.le)),
        max_eq_left (sub_nonneg.mpr hsv.le), max_eq_right (sub_nonpos.mpr h2)]
      ring
    · have hsvz : v + z < s := lt_of_not_ge h2
      rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_left (sub_nonneg.mpr hsvz.le)]
      ring
  · have hvt : v < t := lt_of_not_ge htv
    rw [greedyMap_apply]
    split_ifs with h1 h2
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    · congr 1
      ring

/-! ### Proposition `prop:SLT` (`revised_version_black.tex:1207-1279`) -/

/-- Proposition `prop:SLT` (`revised_version_black.tex:1207-1279`):
for a unit-support probability law `ν` and parameters `v ∈ [0, 1]`, `z ∈ [0, 1 - v]`:
1. `R = ν.map (greedyMap v z)` is a unit-support probability law whose quantile function on
   `(0, 1]` equals `greedyQuantile ν v z`;
2. its stop-loss transform satisfies `π_R(t) = π_S(t) - π_S(v) + π_S(v + z)` for `t ≤ v` and
   `π_R(t) = π_S(t + z)` for `t > v`. -/
theorem prop_slt {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) {v z : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) (1 - v)) :
    let R : Measure ℝ := ν.map (greedyMap v z)
    IsUnitSupportLaw R ∧
      (∀ p ∈ Set.Ioc (0 : ℝ) 1, R.quantile p = greedyQuantile ν v z p) ∧
      (∀ t : ℝ, stopLossIntegral R t =
        if t ≤ v then stopLossIntegral ν t - stopLossIntegral ν v + stopLossIntegral ν (v + z)
        else stopLossIntegral ν (t + z)) := by
  intro R
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hcont : Continuous (greedyMap v z) := continuous_greedyMap hz.1
  have hmeas : Measurable (greedyMap v z) := hcont.measurable
  have hmono : Monotone (greedyMap v z) := monotone_greedyMap hz.1
  have hR_prob : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hR_unit : IsUnitSupportLaw R := by
    rw [isUnitSupportLaw_iff]
    refine ⟨hR_prob, (ae_map_iff hmeas.aemeasurable measurableSet_Icc).mpr ?_⟩
    filter_upwards [hν.ae_mem_Icc] with s hs
    have hmem := greedyMap_mem_Icc_of_nonneg hv.1 hz.1 hs.1
    exact ⟨hmem.1, hmem.2.trans hs.2⟩
  have hcomp : ∀ p ∈ Set.Ioc (0 : ℝ) 1,
      greedyQuantile ν v z p = greedyMap v z (ν.quantile p) := fun p hp ↦ by
    simp only [greedyQuantile_apply, greedyMap_apply, hν.quantile_le_iff hp]
  have hR_map : R = (volume.restrict (Set.Ioc (0 : ℝ) 1)).map (greedyQuantile ν v z) := by
    have h1 : R = ((volume.restrict (Set.Ioc (0 : ℝ) 1)).map ν.quantile).map (greedyMap v z) := by
      rw [(prop_quantile hν).1]
    rw [h1, Measure.map_map hmeas (Measure.measurable_quantile ν)]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    exact (hcomp p hp).symm
  have hq_mono : MonotoneOn (greedyQuantile ν v z) (Set.Ioc (0 : ℝ) 1) := by
    intro p hp q hq hpq
    rw [hcomp p hp, hcomp q hq]
    exact hmono (hν.monotoneOn_quantile_Ioc hp hq hpq)
  have hq_lc : ∀ p ∈ Set.Ioc (0 : ℝ) 1,
      ContinuousWithinAt (greedyQuantile ν v z) (Set.Iio p) p := by
    intro p hp
    have hev : greedyQuantile ν v z =ᶠ[𝓝[<] p] fun u ↦ greedyMap v z (ν.quantile u) := by
      have hmem : Set.Ioo (0 : ℝ) p ∈ 𝓝[<] p := Ioo_mem_nhdsLT hp.1
      filter_upwards [hmem] with u hu
      exact hcomp u ⟨hu.1, hu.2.le.trans hp.2⟩
    refine (ContinuousWithinAt.congr_of_eventuallyEq ?_ hev (hcomp p hp))
    exact hcont.continuousAt.comp_continuousWithinAt
      (hν.continuousWithinAt_Iio_quantile_Ioc hp)
  have hq_range : ∀ p ∈ Set.Ioc (0 : ℝ) 1, greedyQuantile ν v z p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p hp
    rw [hcomp p hp]
    have hq_mem := hν.quantile_mem_Icc hp
    have hmem := greedyMap_mem_Icc_of_nonneg hv.1 hz.1 hq_mem.1
    exact ⟨hmem.1, hmem.2.trans hq_mem.2⟩
  have hq_eq : ∀ p ∈ Set.Ioc (0 : ℝ) 1, R.quantile p = greedyQuantile ν v z p := by
    have hres := quantile_eq_of_map_leftContinuous hq_mono hq_lc hq_range
    rw [← hR_map] at hres
    exact hres.2
  refine ⟨hR_unit, hq_eq, fun t ↦ ?_⟩
  rw [stopLossIntegral_eq_callPriceMeasure_of_real hR_unit,
    stopLossIntegral_eq_callPriceMeasure_of_real hν t,
    stopLossIntegral_eq_callPriceMeasure_of_real hν v,
    stopLossIntegral_eq_callPriceMeasure_of_real hν (v + z),
    stopLossIntegral_eq_callPriceMeasure_of_real hν (t + z),
    callPriceMeasure_apply, callPriceMeasure_apply, callPriceMeasure_apply,
    callPriceMeasure_apply, callPriceMeasure_apply]
  dsimp only [R]
  have hint_c : ∀ u : ℝ, Integrable (callPayoff u) ν := fun u ↦
    integrable_callPayoff_of_integrable_id hν.integrable_id u
  have hcont_c : Continuous (callPayoff t) := by
    rw [show callPayoff t = fun s ↦ max (s - t) 0 from funext (callPayoff_apply t)]
    fun_prop
  rw [integral_map hmeas.aemeasurable hcont_c.aestronglyMeasurable]
  simp_rw [callPayoff_greedyMap_eq hz.1 t]
  split_ifs with htv
  · rw [integral_add (f := fun x ↦ callPayoff t x - callPayoff v x)
        ((hint_c t).sub (hint_c v)) (hint_c (v + z)),
      integral_sub (hint_c t) (hint_c v)]
  · rfl

/-! ### Lemma `lemma:necessary` (`revised_version_black.tex:1285-1311`) -/

/-- Necessary stop-loss condition for `(h, α)`-decomposability across all subsets `J ⊆ Fin n`
(`lemma:necessary`, `revised_version_black.tex:1285-1311`). -/
theorem lemma_necessary {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (_hα : IsIntensityVector α) {ν : Measure ℝ} (hdec : IsDecomposable h α ν) :
    IsUnitSupportLaw ν ∧
      ∀ J : Finset (Fin n),
        stopLossIntegral ν (gainSubsetSum h J) ≤ ∑ k ∈ Finset.univ \ J, h k * α k := by
  rw [isDecomposable_iff] at hdec
  rcases hdec with ⟨μ, hμ, rfl⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdot_meas : Measurable (fun w : Fin n → ℝ ↦ ∑ k, h k * w k) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  have hsupp_ae : ∀ᵐ w ∂μ, ∀ k, w k ∈ Set.Icc (0 : ℝ) 1 := hμ.ae_mem_Icc
  have hunit : IsUnitSupportLaw (μ.map fun w ↦ ∑ k, h k * w k) := by
    rw [isUnitSupportLaw_iff]
    refine ⟨(Measure.isProbabilityMeasure_map_iff hdot_meas.aemeasurable).mpr inferInstance, ?_⟩
    refine (ae_map_iff hdot_meas.aemeasurable measurableSet_Icc).mpr ?_
    filter_upwards [hsupp_ae] with w hw
    constructor
    · exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hh.pos k).le (hw k).1
    · calc ∑ k, h k * w k ≤ ∑ k, h k * 1 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hw k).2 (hh.pos k).le
        _ = 1 := by simp [hh.sum_eq_one]
  refine ⟨hunit, fun J ↦ ?_⟩
  have hJ_le : gainSubsetSum h J ≤ 1 := by
    rw [gainSubsetSum_def, ← hh.sum_eq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      fun k _ _ ↦ (hh.pos k).le
  rw [stopLossIntegral_eq_integral_posPart hunit hJ_le,
    integral_map hdot_meas.aemeasurable (by fun_prop)]
  have hint_coord : ∀ k : Fin n, Integrable (fun w : Fin n → ℝ ↦ w k) μ := fun k ↦ by
    refine Integrable.of_bound (measurable_pi_apply k).aestronglyMeasurable 1 ?_
    filter_upwards [hsupp_ae] with w hw
    rw [Real.norm_of_nonneg (hw k).1]
    exact (hw k).2
  have hmax_meas : Measurable (fun w : Fin n → ℝ ↦ max ((∑ k, h k * w k) - gainSubsetSum h J) 0) :=
    (hdot_meas.sub measurable_const).max measurable_const
  have hint_lhs : Integrable (fun w : Fin n → ℝ ↦ max ((∑ k, h k * w k) - gainSubsetSum h J) 0)
      μ := by
    refine Integrable.of_bound hmax_meas.aestronglyMeasurable 2 ?_
    filter_upwards [hsupp_ae] with w hw
    have h0 : 0 ≤ ∑ k, h k * w k := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hh.pos k).le (hw k).1
    have h1 : ∑ k, h k * w k ≤ 1 := by
      calc ∑ k, h k * w k ≤ ∑ k, h k * 1 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hw k).2 (hh.pos k).le
        _ = 1 := by simp [hh.sum_eq_one]
    have hJ0 : 0 ≤ gainSubsetSum h J := by
      rw [gainSubsetSum_def]
      exact Finset.sum_nonneg fun k _ ↦ (hh.pos k).le
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) zero_le_two
  have hint_rhs : Integrable (fun w : Fin n → ℝ ↦ ∑ k ∈ Finset.univ \ J, h k * w k) μ :=
    integrable_finsetSum _ fun k _ ↦ (hint_coord k).const_mul (h k)
  have hmono_ae : (fun w : Fin n → ℝ ↦ max ((∑ k, h k * w k) - gainSubsetSum h J) 0) ≤ᵐ[μ]
      fun w ↦ ∑ k ∈ Finset.univ \ J, h k * w k := by
    filter_upwards [hsupp_ae] with w hw
    refine max_le ?_ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hh.pos k).le (hw k).1)
    rw [gainSubsetSum_def, ← Finset.sum_sdiff (Finset.subset_univ J) (f := fun k ↦ h k * w k),
      add_sub_assoc]
    have hdiff_le : (∑ k ∈ J, h k * w k) - ∑ k ∈ J, h k ≤ 0 := by
      rw [sub_nonpos]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (hh.pos k).le (hw k).2
    linarith
  calc ∫ w, max ((∑ k, h k * w k) - gainSubsetSum h J) 0 ∂μ
      ≤ ∫ w, ∑ k ∈ Finset.univ \ J, h k * w k ∂μ := integral_mono_ae hint_lhs hint_rhs hmono_ae
    _ = ∑ k ∈ Finset.univ \ J, h k * α k := by
        rw [integral_finsetSum _ fun k _ ↦ (hint_coord k).const_mul (h k)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, hμ.integral_eq k]

/-! ### Iterative Greedy Decomposition Step (`revised_version_black.tex:1332-1441`) -/

private lemma partialGainSum_sdiff_add {n : ℕ} (h : Fin n → ℝ) (k : ℕ) {i : ℕ} (_hik : k ≤ i) :
    ∑ m : Fin n, (if m ∈ Finset.filter (fun m : Fin n ↦ (m : ℕ) < k ∨ (m : ℕ) = i)
        Finset.univ then h m else 0) =
      partialGainSum h k + (if hi : i < n then h ⟨i, hi⟩ else 0) := by
  have hpart : ∀ m : Fin n,
      (if m ∈ Finset.filter (fun m : Fin n ↦ (m : ℕ) < k ∨ (m : ℕ) = i) Finset.univ
        then h m else 0) =
        (if (m : ℕ) < k then h m else 0) + (if (m : ℕ) = i then h m else 0) := fun m ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : (m : ℕ) < k <;> by_cases h2 : (m : ℕ) = i <;> simp [h1, h2] <;> omega
  simp_rw [hpart, Finset.sum_add_distrib, ← partialGainSum_def]
  congr 1
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro m _ hm
      have hne : (m : ℕ) ≠ i := fun hv ↦ hm (Fin.ext hv)
      simp [hne]
    · simp
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hne : (m : ℕ) ≠ i := by omega
    simp [hne]

/-- Helper connecting `gainSubsetSum` of `{m | m < k ∨ m = i}` with `H_{[k]} + h_i`. -/
lemma gainSubsetSum_lt_insert {n : ℕ} (h : Fin n → ℝ) {k i : ℕ} (hki : k ≤ i) (hi : i < n) :
    let J : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < k ∨ (m : ℕ) = i
    gainSubsetSum h J = partialGainSum h k + h ⟨i, hi⟩ := by
  intro J
  rw [gainSubsetSum_def, Finset.sum_filter]
  have h1 := partialGainSum_sdiff_add h k hki
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hi, ↓reduceDIte] using h1

/-- Expectation formula for `greedyMap v z` under any unit-support law (`eq:parametric1` /
`eqn:expectation`, `revised_version_black.tex:1344`). -/
theorem integral_greedyMap {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) {v z : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) (1 - v)) :
    ∫ s, greedyMap v z s ∂ν =
      stopLossIntegral ν 0 - stopLossIntegral ν v + stopLossIntegral ν (v + z) := by
  have hslt := (prop_slt hν hv hz).2.2 0
  have hR := (prop_slt hν hv hz).1
  rw [stopLossIntegral_zero hR] at hslt
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hcont : Continuous (greedyMap v z) := continuous_greedyMap hz.1
  rw [integral_map (f := fun x : ℝ ↦ x) hcont.measurable.aemeasurable
    aestronglyMeasurable_id] at hslt
  simp only [hv.1, ↓reduceIte] at hslt
  exact hslt

/-- Continuity of `v ↦ ∫ s, greedyMap v z s ∂ν` on `[0, 1 - z]`
(`revised_version_black.tex:1346`). -/
theorem continuousOn_integral_greedyMap {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun v ↦ ∫ s, greedyMap v z s ∂ν) (Set.Icc (0 : ℝ) (1 - z)) := by
  have hcont := continuous_stopLossIntegral hν
  have heq : Set.EqOn (fun v ↦ ∫ s, greedyMap v z s ∂ν)
      (fun v ↦ stopLossIntegral ν 0 - stopLossIntegral ν v + stopLossIntegral ν (v + z))
      (Set.Icc (0 : ℝ) (1 - z)) := fun v hv ↦ by
    exact integral_greedyMap hν ⟨hv.1, by linarith [hv.2, hz.1]⟩ ⟨hz.1, by linarith [hv.2]⟩
  refine ContinuousOn.congr ?_ heq
  exact ((continuousOn_const.sub hcont.continuousOn).add
    (hcont.comp (continuous_id.add continuous_const)).continuousOn)

/-- One-step greedy decomposition (`revised_version_black.tex:1333-1431`): given `1 ≤ i < n` and a
law `R` supported on `[0, H_{[i+1]}]` with
`ConvexOrder R (maxConvexMeasure h (truncIntensity α (i+1)))`, there exists `v ∈ [0, H_{[i]}]`
such that `R' = R.map (greedyMap v (h i))` has support in `[0, H_{[i]}]`, mean `∑ m < i, h m * α m`,
and `ConvexOrder R' (maxConvexMeasure h (truncIntensity α i))`. -/
theorem greedy_decomp_step {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {i : ℕ} (_hi0 : 0 < i) (hi : i < n) {R : Measure ℝ}
    (hR_supp : IsProbabilityMeasure R ∧ ∀ᵐ s ∂R, s ∈ Set.Icc (0 : ℝ) (partialGainSum h (i + 1)))
    (hR_cx : ConvexOrder R (maxConvexMeasure h (truncIntensity α (i + 1)))) :
    ∃ v ∈ Set.Icc (0 : ℝ) (partialGainSum h i),
      let R' := R.map (greedyMap v (h ⟨i, hi⟩))
      IsUnitSupportLaw R' ∧
      (∀ᵐ s ∂R', s ∈ Set.Icc (0 : ℝ) (partialGainSum h i)) ∧
      (∫ s, s ∂R' = ∑ m : Fin n, if (m : ℕ) < i then h m * α m else 0) ∧
      ConvexOrder R' (maxConvexMeasure h (truncIntensity α i)) := by
  have hR_unit : IsUnitSupportLaw R := by
    rw [isUnitSupportLaw_iff]
    refine ⟨hR_supp.1, ?_⟩
    filter_upwards [hR_supp.2] with s hs
    exact ⟨hs.1, hs.2.trans (partialGainSum_le_one hh (i + 1))⟩
  have htrunc_ord : ∀ j : ℕ, IsOrderedIntensity (truncIntensity α j) := fun j ↦ by
    rw [isOrderedIntensity_iff]
    refine ⟨isIntensityVector_iff.mpr fun m ↦ ?_, fun m₁ m₂ hm ↦ ?_⟩
    · rw [truncIntensity_apply]
      split_ifs
      · exact hα.isIntensityVector.mem_Icc m
      · exact ⟨le_rfl, zero_le_one⟩
    · rw [truncIntensity_apply, truncIntensity_apply]
      have hm' : (m₁ : ℕ) ≤ (m₂ : ℕ) := hm
      split_ifs with h1 h2 h2
      · exact hα.antitone hm
      · omega
      · exact (hα.isIntensityVector.mem_Icc m₁).1
      · exact le_rfl
  have hmc_ord1 := htrunc_ord (i + 1)
  have hmc_ord0 := htrunc_ord i
  have hmc_unit1 : IsUnitSupportLaw (maxConvexMeasure h (truncIntensity α (i + 1))) :=
    isUnitSupportLaw_maxConvexMeasure hh hmc_ord1
  have hmc_unit0 : IsUnitSupportLaw (maxConvexMeasure h (truncIntensity α i)) :=
    isUnitSupportLaw_maxConvexMeasure hh hmc_ord0
  have hmc_dec1 : IsDecomposable h (truncIntensity α (i + 1))
      (maxConvexMeasure h (truncIntensity α (i + 1))) := by
    have hmcd := prop_mcd hh hmc_ord1
    rw [isComonotoneDecomposable_iff] at hmcd
    rcases hmcd with ⟨marginals, hmarg, hnu⟩
    rw [isDecomposable_iff]
    let φ : ℝ → Fin n → ℝ := fun u k ↦ (marginals k).quantile u
    have hφ_meas : Measurable φ := Measurable.of_eval fun k ↦ Measure.measurable_quantile _
    let ρ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    have hρ_prob : IsProbabilityMeasure ρ := ⟨by simp [ρ]⟩
    refine ⟨ρ.map φ, isEqualCostLaw_iff.mpr
      ⟨(Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr hρ_prob, ?_, ?_⟩, ?_⟩
    · refine (ae_map_iff hφ_meas.aemeasurable ?_).mpr ?_
      · have heq : {x : Fin n → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1} =
            Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
        rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu k
        exact (hmarg k).1.quantile_mem_Icc ⟨hu.1, hu.2.le⟩
    · intro k
      rw [integral_map hφ_meas.aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
      have hres : ρ = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc
      change ∫ u, (marginals k).quantile u ∂ρ = truncIntensity α (i + 1) k
      rw [hres, ← (prop_quantile (hmarg k).1).2, (hmarg k).2]
    · have hdot : Measurable fun w : Fin n → ℝ ↦ ∑ k, h k * w k :=
        Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
      rw [Measure.map_map hdot hφ_meas, hnu]
      rfl
  have hcomb : ∀ J : Finset (Fin n),
      stopLossIntegral R (gainSubsetSum h J) ≤
        ∑ m ∈ Finset.univ \ J, h m * truncIntensity α (i + 1) m := fun J ↦ by
    have hJ_le : gainSubsetSum h J ≤ 1 := by
      rw [gainSubsetSum_def, ← hh.sum_eq_one]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun m _ _ ↦ (hh.pos m).le
    have h1 := ((convexOrder_iff_stopLossIntegral_le hR_unit hmc_unit1).mp hR_cx).2
      (gainSubsetSum h J) ⟨by rw [gainSubsetSum_def]; exact Finset.sum_nonneg fun m _ ↦
        (hh.pos m).le, hJ_le⟩
    have h2 := (lemma_necessary hh hmc_ord1.isIntensityVector hmc_dec1).2 J
    exact h1.trans h2
  have hHi_mem : partialGainSum h i ∈ Set.Icc (0 : ℝ) 1 := partialGainSum_mem_Icc hh i
  have hhi_mem : h ⟨i, hi⟩ ∈ Set.Icc (0 : ℝ) (1 - partialGainSum h i) := by
    have hstep := partialGainSum_succ_of_lt h hi
    have hle1 := partialGainSum_le_one hh (i + 1)
    exact ⟨(hh.pos ⟨i, hi⟩).le, by linarith⟩
  have hhi_mem1 : h ⟨i, hi⟩ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hhi_mem.1, hhi_mem.2.trans (by linarith [hHi_mem.1])⟩
  let F : ℝ → ℝ := fun v ↦ ∫ s, greedyMap v (h ⟨i, hi⟩) s ∂R
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) (partialGainSum h i)) :=
    (continuousOn_integral_greedyMap hR_unit hhi_mem1).mono
      (Set.Icc_subset_Icc_right (by linarith [hhi_mem.2]))
  have hR_mean : ∫ s, s ∂R = ∑ m : Fin n, if (m : ℕ) < i + 1 then h m * α m else 0 := by
    have hm_eq := ((convexOrder_iff_integral_eq_and_stopLossIntegral_le hR_unit hmc_unit1).mp
      hR_cx).1
    rw [hm_eq, integral_id_maxConvexMeasure hh hmc_ord1]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [truncIntensity_apply]
    split_ifs <;> ring
  have hF_zero : F 0 ≤ ∑ m : Fin n, if (m : ℕ) < i then h m * α m else 0 := by
    have hzero_eq : F 0 = stopLossIntegral R (h ⟨i, hi⟩) := by
      dsimp only [F]
      rw [integral_greedyMap hR_unit ⟨le_rfl, zero_le_one⟩ ⟨hhi_mem1.1, by linarith [hhi_mem1.2]⟩,
        stopLossIntegral_zero hR_unit, sub_self, zero_add, zero_add]
    have hJ : stopLossIntegral R (h ⟨i, hi⟩) ≤
        ∑ m ∈ Finset.univ \ {⟨i, hi⟩}, h m * truncIntensity α (i + 1) m := by
      have hsub := hcomb {⟨i, hi⟩}
      simpa only [gainSubsetSum_def, Finset.sum_singleton] using hsub
    rw [hzero_eq]
    refine hJ.trans_eq ?_
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ ({⟨i, hi⟩} : Finset (Fin n))),
      Finset.sum_singleton]
    have hsum_all : (∑ m : Fin n, h m * truncIntensity α (i + 1) m) =
        (∑ m : Fin n, if (m : ℕ) < i then h m * α m else 0) + h ⟨i, hi⟩ * α ⟨i, hi⟩ := by
      have hterm : h ⟨i, hi⟩ * α ⟨i, hi⟩ =
          ∑ m : Fin n, if (m : ℕ) = i then h m * α m else 0 := by
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro m _ hm
          have hne : (m : ℕ) ≠ i := fun hv ↦ hm (Fin.ext hv)
          simp [hne]
        · simp
      rw [hterm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [truncIntensity_apply]
      by_cases h1 : (m : ℕ) < i <;> by_cases h2 : (m : ℕ) = i <;> simp [h1, h2] <;> omega
    have hi_val : h ⟨i, hi⟩ * truncIntensity α (i + 1) ⟨i, hi⟩ = h ⟨i, hi⟩ * α ⟨i, hi⟩ := by
      simp [truncIntensity_apply]
    rw [hsum_all, hi_val, add_sub_cancel_right]
  have hF_top : ∑ m : Fin n, (if (m : ℕ) < i then h m * α m else 0) ≤ F (partialGainSum h i) := by
    have htop_eq : F (partialGainSum h i) =
        stopLossIntegral R 0 - stopLossIntegral R (partialGainSum h i) := by
      dsimp only [F]
      rw [integral_greedyMap hR_unit hHi_mem hhi_mem, ← partialGainSum_succ_of_lt h hi]
      rw [stopLossIntegral_eq_zero_of_ae_le hR_unit (hR_supp.2.mono fun s hs ↦ hs.2), add_zero]
    have hPi : stopLossIntegral R (partialGainSum h i) ≤
        h ⟨i, hi⟩ * α ⟨i, hi⟩ := by
      have hJ : partialGainSum h i =
          gainSubsetSum h (Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < i) := by
        rw [gainSubsetSum_def, Finset.sum_filter, partialGainSum_def]
      rw [hJ]
      have hnec := hcomb (Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < i)
      refine hnec.trans_eq ?_
      have hsdiff : Finset.univ \ (Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < i) = {⟨i, hi⟩} ∪
          (Finset.univ.filter fun m : Fin n ↦ i + 1 ≤ (m : ℕ)) := by
        ext m; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_lt,
          Finset.mem_union, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hsdiff, Finset.sum_union (by simp), Finset.sum_singleton]
      have hrest : ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ i + 1 ≤ (m : ℕ)),
          h m * truncIntensity α (i + 1) m = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          simp [truncIntensity_apply, show ¬ (m : ℕ) < i + 1 by omega]
      rw [hrest, add_zero, truncIntensity_apply,
        ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.lt_succ_self i) hnot]
    rw [htop_eq, stopLossIntegral_zero hR_unit, hR_mean]
    have hsplit : (∑ m : Fin n, if (m : ℕ) < i + 1 then h m * α m else 0) =
        (∑ m : Fin n, if (m : ℕ) < i then h m * α m else 0) + h ⟨i, hi⟩ * α ⟨i, hi⟩ := by
      have hterm : h ⟨i, hi⟩ * α ⟨i, hi⟩ =
          ∑ m : Fin n, if (m : ℕ) = i then h m * α m else 0 := by
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro m _ hm
          have hne : (m : ℕ) ≠ i := fun hv ↦ hm (Fin.ext hv)
          simp [hne]
        · simp
      rw [hterm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases h1 : (m : ℕ) < i <;> by_cases h2 : (m : ℕ) = i <;> simp [h1, h2] <;> omega
    linarith
  have htarget_mem : (∑ m : Fin n, if (m : ℕ) < i then h m * α m else 0) ∈
      Set.Icc (F 0) (F (partialGainSum h i)) := ⟨hF_zero, hF_top⟩
  have hivt := intermediate_value_Icc (partialGainSum_nonneg (fun j ↦ (hh.pos j).le) i) hF_cont
    htarget_mem
  rcases hivt with ⟨v, hv_mem, hv_eq⟩
  have hv1 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv_mem.1, hv_mem.2.trans (partialGainSum_le_one hh i)⟩
  have hz1 : h ⟨i, hi⟩ ∈ Set.Icc (0 : ℝ) (1 - v) :=
    ⟨(hh.pos ⟨i, hi⟩).le, by linarith [hv_mem.2, hhi_mem.2]⟩
  let R' := R.map (greedyMap v (h ⟨i, hi⟩))
  have hslt := prop_slt hR_unit hv1 hz1
  have hR'_unit : IsUnitSupportLaw R' := hslt.1
  have hR'_supp : ∀ᵐ s ∂R', s ∈ Set.Icc (0 : ℝ) (partialGainSum h i) := by
    have hcont_g : Continuous (greedyMap v (h ⟨i, hi⟩)) := continuous_greedyMap (hh.pos ⟨i, hi⟩).le
    refine (ae_map_iff hcont_g.measurable.aemeasurable measurableSet_Icc).mpr ?_
    filter_upwards [hR_supp.2] with s hs
    have hmem := greedyMap_mem_Icc_of_nonneg hv_mem.1 (hh.pos ⟨i, hi⟩).le hs.1
    have hle := greedyMap_le_of_le (hh.pos ⟨i, hi⟩).le hv_mem.2
      (hs.2.trans_eq (partialGainSum_succ_of_lt h hi))
    exact ⟨hmem.1, hle⟩
  have hR'_mean : ∫ s, s ∂R' = ∑ m : Fin n, if (m : ℕ) < i then h m * α m else 0 := by
    have hcont_g : Continuous (greedyMap v (h ⟨i, hi⟩)) := continuous_greedyMap (hh.pos ⟨i, hi⟩).le
    have : IsProbabilityMeasure R := hR_supp.1
    rw [← hv_eq]
    exact integral_map hcont_g.measurable.aemeasurable aestronglyMeasurable_id
  have hgap : stopLossIntegral R v - stopLossIntegral R (v + h ⟨i, hi⟩) =
      h ⟨i, hi⟩ * α ⟨i, hi⟩ := by
    have hint_g := integral_greedyMap hR_unit hv1 hz1
    dsimp only [F] at hv_eq
    rw [hv_eq, stopLossIntegral_zero hR_unit, hR_mean] at hint_g
    have hsplit : (∑ m : Fin n, if (m : ℕ) < i + 1 then h m * α m else 0) =
        (∑ m : Fin n, if (m : ℕ) < i then h m * α m else 0) + h ⟨i, hi⟩ * α ⟨i, hi⟩ := by
      have hterm : h ⟨i, hi⟩ * α ⟨i, hi⟩ =
          ∑ m : Fin n, if (m : ℕ) = i then h m * α m else 0 := by
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro m _ hm
          have hne : (m : ℕ) ≠ i := fun hv ↦ hm (Fin.ext hv)
          simp [hne]
        · simp
      rw [hterm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases h1 : (m : ℕ) < i <;> by_cases h2 : (m : ℕ) = i <;> simp [h1, h2] <;> omega
    linarith
  have hR'_cx : ConvexOrder R' (maxConvexMeasure h (truncIntensity α i)) := by
    rw [convexOrder_iff_integral_eq_and_stopLossIntegral_le hR'_unit hmc_unit0]
    refine ⟨?_, ?_⟩
    · rw [integral_id_maxConvexMeasure hh hmc_ord0, hR'_mean]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [truncIntensity_apply]
      split_ifs <;> ring
    · intro t ht
      rw [← maxConvexSLT_eq_stopLossIntegral hh hmc_ord0 ht.2]
      refine convexOn_le_maxConvexSLT hh hmc_ord0
        ((stopLossIntegral_convexOn hR'_unit).subset Set.Icc_subset_Iic_self (convex_Icc 0 1))
        (fun k _ ↦ ?_) t ht
      rw [maxConvexSLT_partialGainSum hh hmc_ord0 k]
      have hmc_eq : (∑ m : Fin n, if k ≤ (m : ℕ) then h m * truncIntensity α i m else 0) =
          ∑ m : Fin n, if k ≤ (m : ℕ) ∧ (m : ℕ) < i then h m * α m else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [truncIntensity_apply]
        by_cases h1 : k ≤ (m : ℕ) <;> by_cases h2 : (m : ℕ) < i <;> simp [h1, h2]
      rw [hmc_eq]
      rcases lt_or_ge k i with hki | hik
      · rw [hslt.2.2 (partialGainSum h k)]
        split_ifs with hkv
        · have hJ : partialGainSum h k =
              gainSubsetSum h (Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < k) := by
            rw [gainSubsetSum_def, Finset.sum_filter, partialGainSum_def]
          have hnec : stopLossIntegral R (partialGainSum h k) ≤
              (∑ m : Fin n, if k ≤ (m : ℕ) ∧ (m : ℕ) < i then h m * α m else 0) +
                h ⟨i, hi⟩ * α ⟨i, hi⟩ := by
            rw [hJ]
            refine (hcomb (Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < k)).trans_eq ?_
            have hpart : (∑ m ∈ Finset.univ \ (Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < k),
                h m * truncIntensity α (i + 1) m) =
                ∑ m : Fin n, if k ≤ (m : ℕ) ∧ (m : ℕ) < i + 1 then h m * α m else 0 := by
              have hf : Finset.univ \ (Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < k) =
                  Finset.univ.filter fun m : Fin n ↦ ¬ (m : ℕ) < k := by
                ext m; simp
              rw [hf, Finset.sum_filter]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [truncIntensity_apply]
              by_cases h1 : k ≤ (m : ℕ) <;> by_cases h2 : (m : ℕ) < i + 1 <;> simp [h1, h2]
            rw [hpart]
            have hterm : h ⟨i, hi⟩ * α ⟨i, hi⟩ =
                ∑ m : Fin n, if (m : ℕ) = i then h m * α m else 0 := by
              rw [Finset.sum_eq_single ⟨i, hi⟩]
              · simp
              · intro m _ hm
                have hne : (m : ℕ) ≠ i := fun hv ↦ hm (Fin.ext hv)
                simp [hne]
              · simp
            rw [hterm, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            by_cases h1 : k ≤ (m : ℕ) <;> by_cases h2 : (m : ℕ) < i <;>
              by_cases h3 : (m : ℕ) = i <;> simp [h1, h2, h3] <;> omega
          linarith
        · have hsum_eq : partialGainSum h k + h ⟨i, hi⟩ =
              gainSubsetSum h (Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < k ∨ (m : ℕ) = i) :=
            (gainSubsetSum_lt_insert h hki.le hi).symm
          rw [hsum_eq]
          refine (hcomb _).trans_eq ?_
          have hf : Finset.univ \ (Finset.univ.filter fun m : Fin n ↦
              (m : ℕ) < k ∨ (m : ℕ) = i) =
              Finset.univ.filter fun m : Fin n ↦ ¬ ((m : ℕ) < k ∨ (m : ℕ) = i) := by
            ext m; simp
          rw [hf, Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [truncIntensity_apply]
          by_cases h1 : k ≤ (m : ℕ) <;> by_cases h2 : (m : ℕ) < i <;> by_cases h3 : (m : ℕ) = i <;>
            simp [h1, h2, h3] <;> omega
      · have hge : partialGainSum h i ≤ partialGainSum h k :=
          monotone_partialGainSum (fun j ↦ (hh.pos j).le) hik
        have hzero1 : stopLossIntegral R' (partialGainSum h k) = 0 :=
          stopLossIntegral_eq_zero_of_ae_le hR'_unit (hR'_supp.mono fun s hs ↦ hs.2.trans hge)
        have hzero2 : (∑ m : Fin n,
            if k ≤ (m : ℕ) ∧ (m : ℕ) < i then h m * α m else 0) = 0 :=
          Finset.sum_eq_zero fun m _ ↦ by
            split_ifs with hm
            · omega
            · rfl
        rw [hzero1, hzero2]
  exact ⟨v, hv_mem, hR'_unit, hR'_supp, hR'_mean, hR'_cx⟩

/-- Constructive greedy decomposition chain (`3 → 4` of `thm:main`,
`revised_version_black.tex:1332-1441`): if `ν` is a unit-support probability law dominated in convex
order by `maxConvexMeasure h α`, then `ν` is comonotonically `(h, α)`-decomposable via an
explicit family of continuous monotone maps `ψ : Fin n → ℝ → ℝ` satisfying
`∑ k, h k * ψ k s = s` for all `s ∈ [0, 1]` and `∫ s, ψ k s ∂ν = α k`. -/
theorem exists_greedyMap_chain {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    (hcx : ConvexOrder ν (maxConvexMeasure h α)) :
    ∃ ψ : Fin n → ℝ → ℝ,
      (∀ k, Continuous (ψ k) ∧ Monotone (ψ k) ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ψ k s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∑ k, h k * ψ k s = s) ∧
      (∀ k, ∫ s, ψ k s ∂ν = α k) ∧
      IsComonotoneDecomposable h α ν := by
  have hrec : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∃ r : ℝ → ℝ, Continuous r ∧ Monotone r ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, r s ∈ Set.Icc 0 (partialGainSum h m)) ∧
        (∫ s, r s ∂ν = ∑ k : Fin n, if (k : ℕ) < m then h k * α k else 0) ∧
        ConvexOrder (ν.map r) (maxConvexMeasure h (truncIntensity α m)) ∧
        ∃ ψ : Fin n → ℝ → ℝ,
          (∀ k : Fin n, m ≤ (k : ℕ) → Continuous (ψ k) ∧ Monotone (ψ k) ∧
            ∀ s ∈ Set.Icc (0 : ℝ) 1, ψ k s ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ k : Fin n, m ≤ (k : ℕ) → ∫ s, ψ k s ∂ν = α k) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1,
            r s + ∑ k : Fin n, (if m ≤ (k : ℕ) then h k * ψ k s else 0) = s) := by
    intro m hm1 hmn
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
    induction d generalizing m with
    | zero =>
      have hm_eq : m = n := by omega
      refine ⟨id, continuous_id, monotone_id, fun s hs ↦ ?_, ?_, ?_, fun _ _ ↦ 0, ?_, ?_, ?_⟩
      · rwa [hm_eq, partialGainSum_n hh]
      · have hmean := ((convexOrder_iff_integral_eq_and_stopLossIntegral_le hν
          (isUnitSupportLaw_maxConvexMeasure hh hα)).mp hcx).1
        change ∫ s, s ∂ν = ∑ k : Fin n, if (k : ℕ) < m then h k * α k else 0
        rw [hmean, integral_id_maxConvexMeasure hh hα, hm_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [k.isLt]
      · have heq : truncIntensity α m = α := by
          rw [hm_eq]
          ext k
          simp [truncIntensity_apply]
        rw [heq, Measure.map_id]
        exact hcx
      · intro k hk; exact absurd (hm_eq ▸ k.isLt) (Nat.not_lt_of_ge hk)
      · intro k hk; exact absurd (hm_eq ▸ k.isLt) (Nat.not_lt_of_ge hk)
      · intro s _
        have hzero : (∑ k : Fin n, if m ≤ (k : ℕ) then h k * 0 else 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            have hk : ¬ m ≤ (k : ℕ) := by omega
            simp [hk]
        rw [hzero, add_zero, id_eq]
    | succ d ih =>
      have hmn' : m + 1 ≤ n := by omega
      have hmi : m < n := by omega
      obtain ⟨r', hr'_cont, hr'_mono, hr'_Icc, hr'_mean, hr'_cx, ψ', hψ'_reg, hψ'_mean,
        hψ'_sum⟩ := ih (m + 1) (by omega) hmn' (by omega)
      let R' := ν.map r'
      have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
      have hR'_prob : IsProbabilityMeasure R' :=
        (Measure.isProbabilityMeasure_map_iff hr'_cont.measurable.aemeasurable).mpr inferInstance
      have hR'_supp : IsProbabilityMeasure R' ∧
          ∀ᵐ x ∂R', x ∈ Set.Icc (0 : ℝ) (partialGainSum h (m + 1)) := by
        refine ⟨hR'_prob, (ae_map_iff hr'_cont.measurable.aemeasurable measurableSet_Icc).mpr ?_⟩
        filter_upwards [hν.ae_mem_Icc] with s hs
        exact hr'_Icc s hs
      obtain ⟨v, hv_mem, _, _, hr_mean, hr_cx⟩ :=
        greedy_decomp_step hh hα hm1 hmi hR'_supp hr'_cx
      let g : ℝ → ℝ := greedyMap v (h ⟨m, hmi⟩)
      have hg_cont : Continuous g := continuous_greedyMap (hh.pos ⟨m, hmi⟩).le
      have hg_mono : Monotone g := monotone_greedyMap (hh.pos ⟨m, hmi⟩).le
      let r : ℝ → ℝ := fun s ↦ g (r' s)
      have hr_cont : Continuous r := hg_cont.comp hr'_cont
      have hr_mono : Monotone r := hg_mono.comp hr'_mono
      have hr_map : ν.map r = R'.map g :=
        (Measure.map_map hg_cont.measurable hr'_cont.measurable).symm
      have hr_Icc : ∀ s ∈ Set.Icc (0 : ℝ) 1, r s ∈ Set.Icc 0 (partialGainSum h m) := fun s hs ↦ by
        have hmem' := hr'_Icc s hs
        have hg0 := greedyMap_mem_Icc_of_nonneg hv_mem.1 (hh.pos ⟨m, hmi⟩).le hmem'.1
        have hg1 := greedyMap_le_of_le (hh.pos ⟨m, hmi⟩).le hv_mem.2
          (hmem'.2.trans_eq (partialGainSum_succ_of_lt h hmi))
        exact ⟨hg0.1, hg1⟩
      have hr_mean_eq : ∫ s, r s ∂ν = ∑ k : Fin n, if (k : ℕ) < m then h k * α k else 0 := by
        rw [← integral_map hr'_cont.measurable.aemeasurable
          hg_cont.measurable.aestronglyMeasurable]
        rw [← integral_map (f := fun x : ℝ ↦ x) hg_cont.measurable.aemeasurable
          aestronglyMeasurable_id]
        exact hr_mean
      let ψ_m : ℝ → ℝ := fun s ↦ (r' s - r s) / h ⟨m, hmi⟩
      let ψ : Fin n → ℝ → ℝ := fun k s ↦ if (k : ℕ) = m then ψ_m s else ψ' k s
      have hψ_m_cont : Continuous ψ_m :=
        (continuous_sub_greedyMap_div (hh.pos ⟨m, hmi⟩)).comp hr'_cont
      have hψ_m_mono : Monotone ψ_m :=
        (monotone_sub_greedyMap_div (hh.pos ⟨m, hmi⟩)).comp hr'_mono
      have hψ_m_Icc : ∀ s, ψ_m s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦
        sub_greedyMap_div_mem_Icc (hh.pos ⟨m, hmi⟩) (r' s)
      have hψ_m_int : ∫ s, ψ_m s ∂ν = α ⟨m, hmi⟩ := by
        have hint_r' : Integrable r' ν :=
          Integrable.of_bound hr'_cont.aestronglyMeasurable 1 <| by
            filter_upwards [hν.ae_mem_Icc] with s hs
            have hm' := hr'_Icc s hs
            rw [Real.norm_of_nonneg hm'.1]
            exact hm'.2.trans (partialGainSum_le_one hh (m + 1))
        have hint_r : Integrable r ν :=
          Integrable.of_bound hr_cont.aestronglyMeasurable 1 <| by
            filter_upwards [hν.ae_mem_Icc] with s hs
            have hm' := hr_Icc s hs
            rw [Real.norm_of_nonneg hm'.1]
            exact hm'.2.trans (partialGainSum_le_one hh m)
        have heq_fn : ψ_m = fun s ↦ (r' s - r s) / h ⟨m, hmi⟩ := rfl
        rw [heq_fn, integral_div, integral_sub hint_r' hint_r, hr'_mean, hr_mean_eq]
        have hsplit_num : (∑ k : Fin n, if (k : ℕ) < m + 1 then h k * α k else 0) -
            (∑ k : Fin n, if (k : ℕ) < m then h k * α k else 0) =
            h ⟨m, hmi⟩ * α ⟨m, hmi⟩ := by
          rw [← Finset.sum_sub_distrib]
          have hterm : (∑ k : Fin n, ((if (k : ℕ) < m + 1 then h k * α k else 0) -
              (if (k : ℕ) < m then h k * α k else 0))) =
              ∑ k : Fin n, if (k : ℕ) = m then h k * α k else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases h1 : (k : ℕ) < m <;> by_cases h2 : (k : ℕ) = m <;>
              by_cases h3 : (k : ℕ) < m + 1 <;> simp [h1, h2, h3] <;> omega
          rw [hterm, Finset.sum_eq_single ⟨m, hmi⟩]
          · simp
          · intro k _ hk
            have hne : (k : ℕ) ≠ m := fun hv ↦ hk (Fin.ext hv)
            simp [hne]
          · simp
        rw [hsplit_num, mul_div_cancel_left₀ _ (hh.pos ⟨m, hmi⟩).ne']
      refine ⟨r, hr_cont, hr_mono, hr_Icc, hr_mean_eq, hr_map ▸ hr_cx, ψ, ?_, ?_, ?_⟩
      · intro k hk
        dsimp only [ψ]
        split_ifs with hkm
        · exact ⟨hψ_m_cont, hψ_m_mono, fun s _ ↦ hψ_m_Icc s⟩
        · exact hψ'_reg k (by omega)
      · intro k hk
        dsimp only [ψ]
        split_ifs with hkm
        · have hkeq : k = ⟨m, hmi⟩ := Fin.ext hkm
          rw [hkeq]
          exact hψ_m_int
        · exact hψ'_mean k (by omega)
      · intro s hs
        have hsum' := hψ'_sum s hs
        have hsplit_sum : (∑ k : Fin n, if m ≤ (k : ℕ) then h k * ψ k s else 0) =
            h ⟨m, hmi⟩ * ψ_m s + ∑ k : Fin n, if m + 1 ≤ (k : ℕ) then h k * ψ' k s else 0 := by
          have hterm : h ⟨m, hmi⟩ * ψ_m s =
              ∑ k : Fin n, if (k : ℕ) = m then h k * ψ_m s else 0 := by
            rw [Finset.sum_eq_single ⟨m, hmi⟩]
            · simp
            · intro k _ hk
              have hne : (k : ℕ) ≠ m := fun hv ↦ hk (Fin.ext hv)
              simp [hne]
            · simp
          rw [hterm, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [ψ]
          by_cases h1 : m ≤ (k : ℕ) <;> by_cases h2 : (k : ℕ) = m <;>
            by_cases h3 : m + 1 ≤ (k : ℕ) <;> simp [h1, h2, h3] <;> omega
        have hstep_s : r s + h ⟨m, hmi⟩ * ψ_m s = r' s := by
          dsimp only [ψ_m]
          rw [mul_div_cancel₀ _ (hh.pos ⟨m, hmi⟩).ne']
          ring
        linarith
  have hn := hh.pos_dim
  obtain ⟨r₁, hr₁_cont, hr₁_mono, hr₁_Icc, hr₁_mean, _, ψ₁, hψ₁_reg, hψ₁_mean, hψ₁_sum⟩ :=
    hrec 1 le_rfl hn
  let h0 : ℝ := h ⟨0, hn⟩
  have hh0_pos : 0 < h0 := hh.pos ⟨0, hn⟩
  let ψ : Fin n → ℝ → ℝ := fun k s ↦ if (k : ℕ) = 0 then r₁ s / h0 else ψ₁ k s
  have hH1 : partialGainSum h 1 = h0 := by
    rw [partialGainSum_succ_of_lt h hn, partialGainSum_zero, zero_add]
  have hψ_reg : ∀ k, Continuous (ψ k) ∧ Monotone (ψ k) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ψ k s ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    dsimp only [ψ]
    split_ifs with hk0
    · refine ⟨hr₁_cont.div_const h0, fun s₁ s₂ hs ↦
        div_le_div_of_nonneg_right (hr₁_mono hs) hh0_pos.le, fun s hs ↦ ?_⟩
      have hm1 := hr₁_Icc s hs
      rw [hH1] at hm1
      exact ⟨div_nonneg hm1.1 hh0_pos.le, (div_le_one hh0_pos).mpr hm1.2⟩
    · exact hψ₁_reg k (Nat.pos_of_ne_zero hk0)
  have hψ_sum : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∑ k, h k * ψ k s = s := fun s hs ↦ by
    have hsplit : ∑ k : Fin n, h k * ψ k s =
        h0 * (r₁ s / h0) + ∑ k : Fin n, if 1 ≤ (k : ℕ) then h k * ψ₁ k s else 0 := by
      have hterm : h0 * (r₁ s / h0) =
          ∑ k : Fin n, if (k : ℕ) = 0 then h k * (r₁ s / h0) else 0 := by
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp [h0]
        · intro k _ hk
          have hne : (k : ℕ) ≠ 0 := fun hv ↦ hk (Fin.ext hv)
          simp [hne]
        · simp
      rw [hterm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [ψ]
      by_cases h0k : (k : ℕ) = 0
      · simp [h0k]
      · simp [h0k, Nat.one_le_iff_ne_zero.mpr h0k]
    rw [hsplit, mul_div_cancel₀ _ hh0_pos.ne']
    exact hψ₁_sum s hs
  have hψ_mean : ∀ k, ∫ s, ψ k s ∂ν = α k := fun k ↦ by
    dsimp only [ψ]
    split_ifs with hk0
    · have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk0
      rw [integral_div, hr₁_mean]
      have hterm : (∑ m : Fin n, if (m : ℕ) < 1 then h m * α m else 0) =
          h0 * α ⟨0, hn⟩ := by
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp [h0]
        · intro m _ hm
          have hne : ¬ (m : ℕ) < 1 := by
            intro hlt
            exact hm (Fin.ext (Nat.lt_one_iff.mp hlt))
          simp [hne]
        · simp
      rw [hterm, mul_div_cancel_left₀ _ hh0_pos.ne', hk_eq]
    · exact hψ₁_mean k (Nat.pos_of_ne_zero hk0)
  refine ⟨ψ, hψ_reg, hψ_sum, hψ_mean, ?_⟩
  rw [isComonotoneDecomposable_iff]
  have hν_prop := prop_quantile hν
  let marginals : Fin n → Measure ℝ := fun k ↦
    (volume.restrict (Set.Ioc (0 : ℝ) 1)).map (fun u ↦ ψ k (ν.quantile u))
  have hmarg_prop : ∀ k : Fin n, IsUnitSupportLaw (marginals k) ∧
      ∀ p ∈ Set.Ioc (0 : ℝ) 1, (marginals k).quantile p = ψ k (ν.quantile p) := fun k ↦ by
    refine quantile_eq_of_map_leftContinuous ?_ ?_ ?_
    · intro p hp q hq hpq
      exact (hψ_reg k).2.1 (hν.monotoneOn_quantile_Ioc hp hq hpq)
    · intro p hp
      exact (hψ_reg k).1.continuousAt.comp_continuousWithinAt
        (hν.continuousWithinAt_Iio_quantile_Ioc hp)
    · intro p hp
      exact (hψ_reg k).2.2 _ (hν.quantile_mem_Icc hp)
  refine ⟨marginals, fun k ↦ ⟨(hmarg_prop k).1, ?_⟩, ?_⟩
  · have hmeas_q : AEMeasurable ν.quantile (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (Measure.measurable_quantile ν).aemeasurable
    have hcomp : ∫ p in Set.Ioc (0 : ℝ) 1, ψ k (ν.quantile p) = ∫ s, ψ k s ∂ν := by
      have hm_eq := hν_prop.1
      calc ∫ p in Set.Ioc (0 : ℝ) 1, ψ k (ν.quantile p)
          = ∫ s, ψ k s ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).map ν.quantile) :=
            (integral_map hmeas_q (hψ_reg k).1.aestronglyMeasurable).symm
        _ = ∫ s, ψ k s ∂ν := by rw [hm_eq]
    have hmeas_φ : AEMeasurable (fun u ↦ ψ k (ν.quantile u))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (hψ_reg k).1.measurable.aemeasurable.comp_aemeasurable hmeas_q
    dsimp only [marginals]
    rw [integral_map (f := fun x : ℝ ↦ x) hmeas_φ aestronglyMeasurable_id, hcomp, hψ_mean k]
  · have hres : volume.restrict (Set.Ioo (0 : ℝ) 1) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    rw [← hν_prop.1, ← hres]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu_Ioc : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
    have hq_mem : ν.quantile u ∈ Set.Icc (0 : ℝ) 1 := hν.quantile_mem_Icc hu_Ioc
    have heq : ∑ k : Fin n, h k * (marginals k).quantile u =
        ∑ k : Fin n, h k * ψ k (ν.quantile u) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(hmarg_prop k).2 u hu_Ioc]
    rw [heq]
    exact (hψ_sum _ hq_mem).symm

end Papers.arxiv_2111_11637

end
