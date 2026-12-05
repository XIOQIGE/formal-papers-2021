/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Leonardos, Barnabé Monnot, Daniël
   Reijsbergen, Stratis Skoulakis, Georgios Piliouras, "Dynamical Analysis of the EIP-1559
   Ethereum Fee Market", arXiv:2102.10567 (v3), https://arxiv.org/abs/2102.10567. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10567.Model
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Separation.Hausdorff

/-!
# Directional Stability and Boundary Oscillations of the EIP-1559 Base Fee

This module formalizes Lemma 3.4, Eq. (7), Example 3.5, and the
associated domain-condition notes from Section 3.1 of Leonardos et al. (`arXiv:2102.10567v3`),
under standard Lean axioms.

## Main results

* `Papers.«arxiv-2102.10567».isFixedPt_equilibriumBaseFee` and
  `Papers.«arxiv-2102.10567».eq_equilibriumBaseFee_of_isFixedPt_pos`: `equilibriumBaseFee μ lam eps`
  is a fixed point of `nonAtomicMap μ d lam eps`, and is the unique fixed point on `(0, ∞)` when
  `d ≠ 0` and `cdf μ` is continuous and strictly increasing on `(cdf μ)⁻¹' Ioo 0 1` (while `0` is
  always a spurious fixed point via `isFixedPt_nonAtomicMap_zero`).
* `Papers.«arxiv-2102.10567».isDirectionallyStable_nonAtomicMap`: for `0 < d < 1` and
  `1 / 2 < lam`, `equilibriumBaseFee μ lam eps` is directionally stable along every positive orbit.
* `Papers.«arxiv-2102.10567».mapsTo_nonAtomicMap_Icc_Ioo` and
  `Papers.«arxiv-2102.10567».eventually_mem_Icc_nonAtomicMap`: when `0 < d < 1` and
  `0 < equilibriumBaseFee μ lam eps`, the band `Icc ((1 - d) * bStar) ((1 + d) * bStar)` is
  forward invariant (mapping into its open interior) and globally attracting from every `b0 > 0`.
* `Papers.«arxiv-2102.10567».edgeMap_iterate_mem_Icc`,
  `Papers.«arxiv-2102.10567».edgeIncludedLoad_iterate_nine`, and
  `Papers.«arxiv-2102.10567».edgeIncludedLoad_iterate_ten`: formalization of Example 3.5 for `3000`
  linearly spaced valuations in `[200, 230]` (`T = 1000`, `d = 1 / 8`, `eps = 1`, `b0 = 100`),
  showing entry into `[196, 252]` at `t = 7`, forward invariance thereafter, and full-to-empty
  load oscillations (`0` at `t = 9`, `1000` at `t = 10`), alongside the `uniformMeasure 200 230`
  fluid baseline (`bStar = 224`).
* `Papers.«arxiv-2102.10567».erratum_stepSize_gt_one_not_directionallyStable`,
  `Papers.«arxiv-2102.10567».erratum_stepSize_eq_one_not_directionallyStable`, and
  `Papers.«arxiv-2102.10567».erratum_equilibriumBaseFee_neg_empty_band`: counterexample witnesses
  showing why `0 < d < 1` and `cdf μ eps < 1 - 1 / (2 * lam)` (`bStar > 0`) are needed in
  Lemma 3.4.

## Source correspondence

* `theoretical_analysis.tex`: Definition 3.3, Lemma 3.4, Eq. (7), Eq. (*), and Example 3.5.
-/

public section

namespace Papers.arxiv_2102_10567

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology

section UniformHelpers

/-- Probability threshold `1 - 1 / (2 * lam)` lies in `Ioo 0 1` whenever `1 / 2 < lam`. -/
theorem one_sub_inv_two_mul_mem_Ioo {lam : ℝ} (hlam : 1 / 2 < lam) :
    1 - 1 / (2 * lam) ∈ Ioo 0 1 := by
  have h2lam : 1 < 2 * lam := by linarith
  have hinv_pos : 0 < 1 / (2 * lam) := by positivity
  have hinv_lt : 1 / (2 * lam) < 1 := (div_lt_one (by linarith)).mpr h2lam
  exact ⟨by linarith, by linarith⟩

/-- A globally strictly increasing `cdf` is strictly increasing on `(cdf μ)⁻¹' Ioo 0 1`. -/
theorem strictMonoOn_cdf_of_strictMono {μ : Measure ℝ} (hmono : StrictMono (cdf μ)) :
    StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1) :=
  hmono.strictMonoOn _

/-- If a probability measure `μ` has `OrdConnected` topological support, then `cdf μ ⁻¹' Ioo 0 1`
is contained in `μ.support`, and hence `cdf μ` is strictly increasing on `cdf μ ⁻¹' Ioo 0 1`. -/
theorem strictMonoOn_cdf_of_ordConnected_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : μ.support.OrdConnected) : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1) := by
  have hsub : cdf μ ⁻¹' Ioo 0 1 ⊆ μ.support := by
    intro x hx
    by_contra hnx
    have hside : (∀ y ∈ μ.support, x < y) ∨ ∀ y ∈ μ.support, y < x := by
      by_contra! h
      obtain ⟨⟨a, ha, hax⟩, b, hb, hxb⟩ := h
      exact hnx (hs.out ha hb ⟨hax, hxb⟩)
    have hae : ∀ᵐ y ∂μ, y ∈ μ.support := μ.support_mem_ae
    rcases hside with hlt | hgt
    · have h0 : cdf μ x = 0 := Measure.cdf_eq_zero_of_ae_lt μ (hae.mono hlt)
      linarith [hx.1]
    · have h1 : cdf μ x = 1 :=
        Measure.cdf_eq_one_of_ae_le μ (hae.mono fun y hy ↦ (hgt y hy).le)
      linarith [hx.2]
  exact (Measure.strictMonoOn_cdf_of_subset_support μ hs Subset.rfl).mono hsub

/-- The uniform probability measure on `(a, b]` has continuous cumulative distribution function
when `a < b`. -/
theorem continuous_cdf_uniformMeasure {a b : ℝ} (hab : a < b) :
    Continuous (cdf (uniformMeasure a b)) := by
  have hprob : IsProbabilityMeasure (uniformMeasure a b) := isProbabilityMeasure_uniformMeasure hab
  have hno : NullSingletonClass (uniformMeasure a b) := by
    refine ⟨fun x ↦ ?_⟩
    rw [uniformMeasure_apply]
    have hzero : volume ({x} ∩ Ioc a b) = 0 :=
      measure_mono_null Set.inter_subset_left (measure_singleton x)
    rw [hzero, mul_zero]
  exact Measure.continuous_cdf_of_noAtoms (uniformMeasure a b)

/-- For `a < b`, the cumulative distribution function of `uniformMeasure a b` takes values in
`Ioo 0 1` precisely on `Ioo a b`. -/
theorem cdf_uniformMeasure_mem_Ioo_iff {a b x : ℝ} (hab : a < b) :
    cdf (uniformMeasure a b) x ∈ Ioo 0 1 ↔ x ∈ Ioo a b := by
  rw [cdf_uniformMeasure hab]
  by_cases hxa : x ≤ a
  · simp [hxa, not_lt_of_ge hxa]
  · have hax : a < x := lt_of_not_ge hxa
    by_cases hbx : b ≤ x
    · simp [hxa, hbx, not_lt_of_ge hbx]
    · have hxb : x < b := lt_of_not_ge hbx
      simp only [hxa, hbx, ↓reduceIte, mem_Ioo, hax, hxb, and_self, iff_true]
      have hba : 0 < b - a := sub_pos.mpr hab
      exact ⟨div_pos (sub_pos.mpr hax) hba, (div_lt_one hba).mpr (by linarith)⟩

/-- For `a < b`, the cumulative distribution function of `uniformMeasure a b` is strictly
increasing on the preimage of `Ioo 0 1`. -/
theorem strictMonoOn_cdf_uniformMeasure {a b : ℝ} (hab : a < b) :
    StrictMonoOn (cdf (uniformMeasure a b)) (cdf (uniformMeasure a b) ⁻¹' Ioo 0 1) := by
  intro x hx y hy hxy
  rw [mem_preimage, cdf_uniformMeasure_mem_Ioo_iff hab] at hx hy
  rw [cdf_uniformMeasure hab, cdf_uniformMeasure hab]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd hx.1 (not_lt.mpr h)]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd hx.2 (not_lt.mpr h)]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd hy.1 (not_lt.mpr h)]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd hy.2 (not_lt.mpr h)]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hxy a) (sub_pos.mpr hab)

/-- For `a < b` and `t ∈ Ioo 0 1`, the `t`-quantile of `uniformMeasure a b` is `a + t * (b - a)`. -/
theorem quantile_uniformMeasure {a b t : ℝ} (hab : a < b) (ht : t ∈ Ioo 0 1) :
    (uniformMeasure a b).quantile t = a + t * (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmem_a : a < a + t * (b - a) := by nlinarith [ht.1]
  have hmem_b : a + t * (b - a) < b := by nlinarith [ht.2]
  have hcdf : cdf (uniformMeasure a b) (a + t * (b - a)) = t := by
    rw [cdf_uniformMeasure hab]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd hmem_a (not_lt.mpr h)]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd hmem_b (not_lt.mpr h)]
    field_simp
    ring
  exact Measure.quantile_eq_of_cdf_eq _ (strictMonoOn_cdf_uniformMeasure hab) hcdf ht

/-- Closed-form equilibrium base fee for a uniform valuation distribution on `[a, b]`. -/
theorem equilibriumBaseFee_uniformMeasure {a b lam eps : ℝ} (hab : a < b) (hlam : 1 / 2 < lam) :
    equilibriumBaseFee (uniformMeasure a b) lam eps = a + (1 - 1 / (2 * lam)) * (b - a) - eps := by
  rw [equilibriumBaseFee_apply, quantile_uniformMeasure hab (one_sub_inv_two_mul_mem_Ioo hlam)]

end UniformHelpers

section LemmaFixed

/-- Zero is always fixed by `nonAtomicMap μ d lam eps`. -/
theorem nonAtomicMap_zero (μ : Measure ℝ) (d lam eps : ℝ) :
    nonAtomicMap μ d lam eps 0 = 0 := by
  rw [nonAtomicMap_apply]
  ring

/-- Zero is always a fixed point of `nonAtomicMap μ d lam eps`. -/
theorem isFixedPt_nonAtomicMap_zero (μ : Measure ℝ) (d lam eps : ℝ) :
    Function.IsFixedPt (nonAtomicMap μ d lam eps) 0 :=
  nonAtomicMap_zero μ d lam eps

/-- Eq. (*) of Lemma 3.4: at `bStar := equilibriumBaseFee μ lam eps`, the rate
coefficient `2 * lam * survivalFun μ (bStar + eps) - 1` vanishes. -/
theorem two_mul_survivalFun_equilibriumBaseFee_sub_one {μ : Measure ℝ}
    (hcont : Continuous (cdf μ)) {lam eps : ℝ} (hlam : 1 / 2 < lam) :
    2 * lam * survivalFun μ (equilibriumBaseFee μ lam eps + eps) - 1 = 0 := by
  have hp := one_sub_inv_two_mul_mem_Ioo hlam
  have hcdf : cdf μ (equilibriumBaseFee μ lam eps + eps) = 1 - 1 / (2 * lam) := by
    rw [equilibriumBaseFee_apply, sub_add_cancel]
    exact Measure.cdf_quantile μ hcont hp.1 hp.2
  rw [survivalFun_apply, hcdf]
  have hlam_ne : lam ≠ 0 := by linarith
  field_simp
  ring

/-- At `bStar := equilibriumBaseFee μ lam eps`, `min 1 (2 * lam * survivalFun μ (bStar + eps) - 1)`
equals `0` (`theoretical_analysis.tex`, Eq. (*)). -/
theorem min_one_two_mul_survivalFun_equilibriumBaseFee {μ : Measure ℝ}
    (hcont : Continuous (cdf μ)) {lam eps : ℝ} (hlam : 1 / 2 < lam) :
    min 1 (2 * lam * survivalFun μ (equilibriumBaseFee μ lam eps + eps) - 1) = 0 := by
  rw [two_mul_survivalFun_equilibriumBaseFee_sub_one hcont hlam]
  norm_num

/-- Lemma 3.4 (fixed point): `equilibriumBaseFee μ lam eps` is a fixed point of
`nonAtomicMap μ d lam eps` whenever `cdf μ` is continuous and `1 / 2 < lam`. -/
theorem isFixedPt_equilibriumBaseFee {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    {d lam eps : ℝ} (hlam : 1 / 2 < lam) :
    Function.IsFixedPt (nonAtomicMap μ d lam eps) (equilibriumBaseFee μ lam eps) := by
  change nonAtomicMap μ d lam eps (equilibriumBaseFee μ lam eps) = equilibriumBaseFee μ lam eps
  rw [nonAtomicMap_apply, min_one_two_mul_survivalFun_equilibriumBaseFee hcont hlam]
  ring

/-- Lemma 3.4 (uniqueness on `(0, ∞)`): any positive fixed point of
`nonAtomicMap μ d lam eps` with `d ≠ 0` and `1 / 2 < lam` must equal `equilibriumBaseFee μ lam eps`,
provided `cdf μ` is strictly increasing on `(cdf μ)⁻¹' Ioo 0 1`. -/
theorem eq_equilibriumBaseFee_of_isFixedPt_pos {μ : Measure ℝ}
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) {d lam eps b : ℝ}
    (hd : d ≠ 0) (hlam : 1 / 2 < lam) (hb : 0 < b)
    (hfix : Function.IsFixedPt (nonAtomicMap μ d lam eps) b) :
    b = equilibriumBaseFee μ lam eps := by
  change nonAtomicMap μ d lam eps b = b at hfix
  rw [nonAtomicMap_apply] at hfix
  have hmul : b * d * min 1 (2 * lam * survivalFun μ (b + eps) - 1) = 0 := by linarith
  have hbd : b * d ≠ 0 := mul_ne_zero hb.ne' hd
  have hmin : min 1 (2 * lam * survivalFun μ (b + eps) - 1) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hbd
  have hrate : 2 * lam * survivalFun μ (b + eps) - 1 = 0 := by
    by_cases h1 : 1 ≤ 2 * lam * survivalFun μ (b + eps) - 1
    · rw [min_eq_left h1] at hmin
      norm_num at hmin
    · rwa [min_eq_right (le_of_not_ge h1)] at hmin
  have hlam_ne : lam ≠ 0 := by linarith
  have hcdf : cdf μ (b + eps) = 1 - 1 / (2 * lam) := by
    rw [survivalFun_apply] at hrate
    have hsub : 1 - cdf μ (b + eps) = 1 / (2 * lam) := by
      field_simp at hrate ⊢
      linarith
    linarith
  have hp := one_sub_inv_two_mul_mem_Ioo hlam
  have hq := Measure.quantile_eq_of_cdf_eq μ hmono hcdf hp
  rw [equilibriumBaseFee_apply, hq]
  ring

/-- Variant of `eq_equilibriumBaseFee_of_isFixedPt_pos` assuming global `StrictMono (cdf μ)`. -/
theorem eq_equilibriumBaseFee_of_isFixedPt_pos_of_strictMono {μ : Measure ℝ}
    (hmono : StrictMono (cdf μ)) {d lam eps b : ℝ} (hd : d ≠ 0) (hlam : 1 / 2 < lam)
    (hb : 0 < b) (hfix : Function.IsFixedPt (nonAtomicMap μ d lam eps) b) :
    b = equilibriumBaseFee μ lam eps :=
  eq_equilibriumBaseFee_of_isFixedPt_pos (strictMonoOn_cdf_of_strictMono hmono) hd hlam hb hfix

/-- Characterization of positivity of `equilibriumBaseFee μ lam eps`: it lies in `(0, ∞)` if and
only if `cdf μ eps < 1 - 1 / (2 * lam)`. -/
theorem equilibriumBaseFee_pos_iff {μ : Measure ℝ} {lam eps : ℝ} (hlam : 1 / 2 < lam) :
    0 < equilibriumBaseFee μ lam eps ↔ cdf μ eps < 1 - 1 / (2 * lam) := by
  have hp := one_sub_inv_two_mul_mem_Ioo hlam
  rw [equilibriumBaseFee_apply, sub_pos, Measure.lt_quantile_iff μ hp.1 hp.2]

/-- Sign analysis of Lemma 3.4 below equilibrium: when `0 < b < bStar` and `0 < d`,
`nonAtomicMap μ d lam eps` strictly increases `b`. -/
theorem nonAtomicMap_gt_self_of_lt {μ : Measure ℝ} {d lam eps b : ℝ}
    (hd : 0 < d) (hlam : 1 / 2 < lam) (hb_pos : 0 < b)
    (hb_lt : b < equilibriumBaseFee μ lam eps) :
    b < nonAtomicMap μ d lam eps b := by
  have hp := one_sub_inv_two_mul_mem_Ioo hlam
  have hlt_q : b + eps < μ.quantile (1 - 1 / (2 * lam)) := by
    rw [equilibriumBaseFee_apply] at hb_lt
    linarith
  have hcdf : cdf μ (b + eps) < 1 - 1 / (2 * lam) :=
    (Measure.lt_quantile_iff μ hp.1 hp.2).mp hlt_q
  have hsurv : 1 / (2 * lam) < survivalFun μ (b + eps) := by
    rw [survivalFun_apply]
    linarith
  have hrate : 0 < 2 * lam * survivalFun μ (b + eps) - 1 := by
    have h2lam : 0 < 2 * lam := by linarith
    have hmul : 1 < 2 * lam * survivalFun μ (b + eps) := by
      calc (1 : ℝ) = (2 * lam) * (1 / (2 * lam)) := by field_simp
        _ < 2 * lam * survivalFun μ (b + eps) := mul_lt_mul_of_pos_left hsurv h2lam
    linarith
  have hmin : 0 < min 1 (2 * lam * survivalFun μ (b + eps) - 1) := lt_min one_pos hrate
  rw [nonAtomicMap_apply]
  have hinc : 0 < b * d * min 1 (2 * lam * survivalFun μ (b + eps) - 1) := by positivity
  linarith

/-- Sign analysis of Lemma 3.4 above equilibrium: when `bStar < b` and `0 < b`, `0 < d`,
`nonAtomicMap μ d lam eps` strictly decreases `b`. -/
theorem nonAtomicMap_lt_self_of_gt {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) {d lam eps b : ℝ}
    (hd : 0 < d) (hlam : 1 / 2 < lam) (hb_pos : 0 < b)
    (hb_gt : equilibriumBaseFee μ lam eps < b) :
    nonAtomicMap μ d lam eps b < b := by
  have hp := one_sub_inv_two_mul_mem_Ioo hlam
  have hq_lt : μ.quantile (1 - 1 / (2 * lam)) < b + eps := by
    rw [equilibriumBaseFee_apply] at hb_gt
    linarith
  have hcdf : 1 - 1 / (2 * lam) < cdf μ (b + eps) :=
    (Measure.quantile_lt_iff μ hcont hmono hp.1 hp.2).mp hq_lt
  have hsurv : survivalFun μ (b + eps) < 1 / (2 * lam) := by
    rw [survivalFun_apply]
    linarith
  have hrate : 2 * lam * survivalFun μ (b + eps) - 1 < 0 := by
    have h2lam : 0 < 2 * lam := by linarith
    have hmul : 2 * lam * survivalFun μ (b + eps) < 1 := by
      calc 2 * lam * survivalFun μ (b + eps)
          < (2 * lam) * (1 / (2 * lam)) := mul_lt_mul_of_pos_left hsurv h2lam
        _ = 1 := by field_simp
    linarith
  have hmin : min 1 (2 * lam * survivalFun μ (b + eps) - 1) < 0 :=
    lt_of_le_of_lt (min_le_right _ _) hrate
  rw [nonAtomicMap_apply]
  have hbd : 0 < b * d := mul_pos hb_pos hd
  have hdec : b * d * min 1 (2 * lam * survivalFun μ (b + eps) - 1) < 0 :=
    mul_neg_of_pos_of_neg hbd hmin
  linarith

/-- Directional-stability quotient `(g b - b) / (b - bStar) < 0` at every positive `b ≠ bStar`. -/
theorem directional_quot_neg_of_pos_ne {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) {d lam eps b : ℝ}
    (hd : 0 < d) (hlam : 1 / 2 < lam) (hb_pos : 0 < b)
    (hb_ne : b ≠ equilibriumBaseFee μ lam eps) :
    (nonAtomicMap μ d lam eps b - b) / (b - equilibriumBaseFee μ lam eps) < 0 := by
  rcases lt_or_gt_of_ne hb_ne with hlt | hgt
  · have hnum : 0 < nonAtomicMap μ d lam eps b - b :=
      sub_pos.mpr (nonAtomicMap_gt_self_of_lt hd hlam hb_pos hlt)
    have hden : b - equilibriumBaseFee μ lam eps < 0 := sub_neg.mpr hlt
    exact div_neg_of_pos_of_neg hnum hden
  · have hnum : nonAtomicMap μ d lam eps b - b < 0 :=
      sub_neg.mpr (nonAtomicMap_lt_self_of_gt hcont hmono hd hlam hb_pos hgt)
    have hden : 0 < b - equilibriumBaseFee μ lam eps := sub_pos.mpr hgt
    exact div_neg_of_neg_of_pos hnum hden

/-- Lower envelope bound `b * (1 - d) ≤ nonAtomicMap μ d lam eps b` for `0 ≤ d`, `0 ≤ lam`,
`0 ≤ b`. -/
theorem mul_one_sub_le_nonAtomicMap {μ : Measure ℝ} {d lam eps b : ℝ}
    (hd : 0 ≤ d) (hlam : 0 ≤ lam) (hb : 0 ≤ b) :
    b * (1 - d) ≤ nonAtomicMap μ d lam eps b := by
  have hsurv : 0 ≤ survivalFun μ (b + eps) := survivalFun_nonneg μ (b + eps)
  have hrate : -1 ≤ 2 * lam * survivalFun μ (b + eps) - 1 := by
    have hprod : 0 ≤ 2 * lam * survivalFun μ (b + eps) := by positivity
    linarith
  have hmin : -1 ≤ min 1 (2 * lam * survivalFun μ (b + eps) - 1) :=
    le_min (by norm_num) hrate
  rw [nonAtomicMap_eq_mul]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hb

/-- Upper envelope bound `nonAtomicMap μ d lam eps b ≤ b * (1 + d)` for `0 ≤ d`, `0 ≤ b`. -/
theorem nonAtomicMap_le_mul_one_add {μ : Measure ℝ} {d lam eps b : ℝ}
    (hd : 0 ≤ d) (hb : 0 ≤ b) :
    nonAtomicMap μ d lam eps b ≤ b * (1 + d) := by
  have hmin : min 1 (2 * lam * survivalFun μ (b + eps) - 1) ≤ 1 := min_le_left _ _
  rw [nonAtomicMap_eq_mul]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hb

/-- Single-step positivity preservation when `0 ≤ d < 1`, `0 ≤ lam`, and `0 < b`. -/
theorem nonAtomicMap_pos {μ : Measure ℝ} {d lam eps b : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) (hlam : 0 ≤ lam) (hb : 0 < b) :
    0 < nonAtomicMap μ d lam eps b := by
  have h1d : 0 < 1 - d := sub_pos.mpr hd1
  exact lt_of_lt_of_le (mul_pos hb h1d) (mul_one_sub_le_nonAtomicMap hd0 hlam hb.le)

/-- Orbit positivity preservation along all iterates `(nonAtomicMap μ d lam eps)^[t] b0` when
`0 ≤ d < 1`, `0 ≤ lam`, and `0 < b0`. -/
theorem iterate_nonAtomicMap_pos {μ : Measure ℝ} {d lam eps b0 : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) (hlam : 0 ≤ lam) (hb0 : 0 < b0) (t : ℕ) :
    0 < (nonAtomicMap μ d lam eps)^[t] b0 := by
  induction t with
  | zero => simpa using hb0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact nonAtomicMap_pos hd0 hd1 hlam ih

/-- Lemma 3.4 (directional stability): for `0 < d < 1` and `1 / 2 < lam`,
`equilibriumBaseFee μ lam eps` is directionally stable for the orbit from any `b0 > 0`. -/
theorem isDirectionallyStable_nonAtomicMap {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) {d lam eps b0 : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hlam : 1 / 2 < lam) (hb0 : 0 < b0) :
    IsDirectionallyStable (nonAtomicMap μ d lam eps) b0 (equilibriumBaseFee μ lam eps) := by
  rw [isDirectionallyStable_iff]
  refine ⟨isFixedPt_equilibriumBaseFee hcont hlam, fun t ht ↦ ?_⟩
  have hpos : 0 < (nonAtomicMap μ d lam eps)^[t] b0 :=
    iterate_nonAtomicMap_pos hd0.le hd1 (by linarith) hb0 t
  exact directional_quot_neg_of_pos_ne hcont hmono hd0 hlam hpos ht

/-- Variant of `isDirectionallyStable_nonAtomicMap` assuming global `StrictMono (cdf μ)`. -/
theorem isDirectionallyStable_nonAtomicMap_of_strictMono {μ : Measure ℝ}
    (hcont : Continuous (cdf μ)) (hmono : StrictMono (cdf μ)) {d lam eps b0 : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hlam : 1 / 2 < lam) (hb0 : 0 < b0) :
    IsDirectionallyStable (nonAtomicMap μ d lam eps) b0 (equilibriumBaseFee μ lam eps) :=
  isDirectionallyStable_nonAtomicMap hcont (strictMonoOn_cdf_of_strictMono hmono)
    hd0 hd1 hlam hb0

/-- Forward invariance of the trapping band: for `0 < d < 1` and `0 < bStar`, `nonAtomicMap`
maps the closed band `Icc ((1 - d) * bStar) ((1 + d) * bStar)` into its open interior
`Ioo ((1 - d) * bStar) ((1 + d) * bStar)`. -/
theorem mapsTo_nonAtomicMap_Icc_Ioo {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) {d lam eps : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hlam : 1 / 2 < lam) (hbStar : 0 < equilibriumBaseFee μ lam eps) :
    MapsTo (nonAtomicMap μ d lam eps)
      (Icc ((1 - d) * equilibriumBaseFee μ lam eps) ((1 + d) * equilibriumBaseFee μ lam eps))
      (Ioo ((1 - d) * equilibriumBaseFee μ lam eps) ((1 + d) * equilibriumBaseFee μ lam eps)) := by
  intro b hb
  set bStar := equilibriumBaseFee μ lam eps
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos (sub_pos.mpr hd1) hbStar) hb.1
  rcases lt_trichotomy b bStar with hlt | rfl | hgt
  · have hinc : b < nonAtomicMap μ d lam eps b :=
      nonAtomicMap_gt_self_of_lt hd0 hlam hb_pos hlt
    have hlow : (1 - d) * bStar < nonAtomicMap μ d lam eps b := lt_of_le_of_lt hb.1 hinc
    have hle_mul : nonAtomicMap μ d lam eps b ≤ b * (1 + d) :=
      nonAtomicMap_le_mul_one_add hd0.le hb_pos.le
    have hhigh : nonAtomicMap μ d lam eps b < (1 + d) * bStar :=
      lt_of_le_of_lt hle_mul (by nlinarith)
    exact ⟨hlow, hhigh⟩
  · have hfix : nonAtomicMap μ d lam eps bStar = bStar :=
      isFixedPt_equilibriumBaseFee hcont hlam
    rw [hfix]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hdec : nonAtomicMap μ d lam eps b < b :=
      nonAtomicMap_lt_self_of_gt hcont hmono hd0 hlam hb_pos hgt
    have hhigh : nonAtomicMap μ d lam eps b < (1 + d) * bStar := lt_of_lt_of_le hdec hb.2
    have hge_mul : b * (1 - d) ≤ nonAtomicMap μ d lam eps b :=
      mul_one_sub_le_nonAtomicMap hd0.le (by linarith) hb_pos.le
    have hlow : (1 - d) * bStar < nonAtomicMap μ d lam eps b :=
      lt_of_lt_of_le (by nlinarith) hge_mul
    exact ⟨hlow, hhigh⟩

/-- Closed-band forward invariance of `Icc ((1 - d) * bStar) ((1 + d) * bStar)`. -/
theorem mapsTo_nonAtomicMap_Icc {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) {d lam eps : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hlam : 1 / 2 < lam) (hbStar : 0 < equilibriumBaseFee μ lam eps) :
    MapsTo (nonAtomicMap μ d lam eps)
      (Icc ((1 - d) * equilibriumBaseFee μ lam eps) ((1 + d) * equilibriumBaseFee μ lam eps))
      (Icc ((1 - d) * equilibriumBaseFee μ lam eps) ((1 + d) * equilibriumBaseFee μ lam eps)) :=
  (mapsTo_nonAtomicMap_Icc_Ioo hcont hmono hd0 hd1 hlam hbStar).mono_right Ioo_subset_Icc_self

/-- Once an orbit enters `Icc ((1 - d) * bStar) ((1 + d) * bStar)` at step `t0`, it remains in
`Icc` for all `t ≥ t0` and strictly inside `Ioo` for all `t > t0`. -/
theorem iterate_nonAtomicMap_mem_Ioo_of_mem {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) {d lam eps b0 : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hlam : 1 / 2 < lam) (hbStar : 0 < equilibriumBaseFee μ lam eps)
    {t0 : ℕ}
    (ht0 : (nonAtomicMap μ d lam eps)^[t0] b0 ∈
      Icc ((1 - d) * equilibriumBaseFee μ lam eps) ((1 + d) * equilibriumBaseFee μ lam eps)) :
    ∀ t > t0, (nonAtomicMap μ d lam eps)^[t] b0 ∈
      Ioo ((1 - d) * equilibriumBaseFee μ lam eps) ((1 + d) * equilibriumBaseFee μ lam eps) := by
  have hmaps_ioo := mapsTo_nonAtomicMap_Icc_Ioo hcont hmono hd0 hd1 hlam hbStar
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = t0 + 1 + k := ⟨t - (t0 + 1), by omega⟩
  have hbase : (nonAtomicMap μ d lam eps)^[t0 + 1] b0 ∈
      Ioo ((1 - d) * equilibriumBaseFee μ lam eps) ((1 + d) * equilibriumBaseFee μ lam eps) := by
    rw [Function.iterate_succ_apply']
    exact hmaps_ioo ht0
  induction k with
  | zero => simpa using hbase
  | succ m ih =>
    have hadd : t0 + 1 + (m + 1) = (t0 + 1 + m) + 1 := by omega
    rw [hadd, Function.iterate_succ_apply']
    exact hmaps_ioo (Ioo_subset_Icc_self (ih (by omega)))

/-- Lemma 3.4 (global attraction into the open trapping band): for `0 < d < 1`,
`1 / 2 < lam`, `0 < bStar`, and every initial condition `b0 > 0`, the orbit eventually enters and
remains inside `Ioo ((1 - d) * bStar) ((1 + d) * bStar)`. -/
theorem eventually_mem_Ioo_nonAtomicMap {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) {d lam eps b0 : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hlam : 1 / 2 < lam) (hbStar : 0 < equilibriumBaseFee μ lam eps)
    (hb0 : 0 < b0) :
    ∃ t_bar : ℕ, ∀ t ≥ t_bar, (nonAtomicMap μ d lam eps)^[t] b0 ∈
      Ioo ((1 - d) * equilibriumBaseFee μ lam eps) ((1 + d) * equilibriumBaseFee μ lam eps) := by
  set g := nonAtomicMap μ d lam eps
  set bStar := equilibriumBaseFee μ lam eps
  set S := Icc ((1 - d) * bStar) ((1 + d) * bStar)
  by_cases hhit : ∃ t0 : ℕ, g^[t0] b0 ∈ S
  · obtain ⟨t0, ht0⟩ := hhit
    refine ⟨t0 + 1, fun t ht ↦ ?_⟩
    exact iterate_nonAtomicMap_mem_Ioo_of_mem hcont hmono hd0 hd1 hlam hbStar ht0 t (by omega)
  · exfalso
    push Not at hhit
    have hg_cont : Continuous g := continuous_nonAtomicMap hcont d lam eps
    have hpos : ∀ t, 0 < g^[t] b0 := iterate_nonAtomicMap_pos hd0.le hd1 (by linarith) hb0
    rcases lt_or_gt_of_ne (fun hmem0 : b0 = (1 - d) * bStar ↦
        hhit 0 ⟨le_of_eq hmem0.symm, by simp only [Function.iterate_zero, id_eq]; nlinarith⟩)
      with hb0_lt | hb0_gt
    · have hstay : ∀ t : ℕ, g^[t] b0 < (1 - d) * bStar := by
        intro t
        induction t with
        | zero => simpa using hb0_lt
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          have hup : g (g^[n] b0) ≤ (g^[n] b0) * (1 + d) :=
            nonAtomicMap_le_mul_one_add hd0.le (hpos n).le
          have hnot : g (g^[n] b0) ∉ S := by
            simpa [Function.iterate_succ_apply'] using hhit (n + 1)
          have hle_high : g (g^[n] b0) ≤ (1 + d) * bStar := by
            have hd2 : (1 - d) * (1 + d) < 1 + d := by nlinarith
            nlinarith
          by_contra hge
          have hlow : (1 - d) * bStar ≤ g (g^[n] b0) := le_of_not_gt hge
          exact hnot ⟨hlow, hle_high⟩
      have hinc : ∀ t : ℕ, g^[t] b0 < g^[t + 1] b0 := by
        intro t
        rw [Function.iterate_succ_apply']
        have hlt_star : g^[t] b0 < bStar := lt_of_lt_of_le (hstay t) (by nlinarith)
        exact nonAtomicMap_gt_self_of_lt hd0 hlam (hpos t) hlt_star
      have hmono_seq : Monotone (fun t ↦ g^[t] b0) :=
        strictMono_nat_of_lt_succ hinc |>.monotone
      have hbdd : BddAbove (range (fun t ↦ g^[t] b0)) :=
        ⟨(1 - d) * bStar, by rintro _ ⟨t, rfl⟩; exact (hstay t).le⟩
      have htend : Tendsto (fun t ↦ g^[t] b0) atTop (𝓝 (⨆ t, g^[t] b0)) :=
        tendsto_atTop_ciSup hmono_seq hbdd
      set L := ⨆ t, g^[t] b0
      have hL_ge : b0 ≤ L := by simpa using le_ciSup hbdd 0
      have hL_le : L ≤ (1 - d) * bStar := ciSup_le fun t ↦ (hstay t).le
      have htend_shift : Tendsto (fun t ↦ g (g^[t] b0)) atTop (𝓝 L) := by
        have hshift : (fun t ↦ g (g^[t] b0)) = (fun t ↦ g^[t + 1] b0) := by
          ext t; rw [Function.iterate_succ_apply']
        rw [hshift]
        exact (tendsto_add_atTop_iff_nat 1).mpr htend
      have hfix : g L = L :=
        tendsto_nhds_unique ((hg_cont.tendsto L).comp htend) htend_shift
      have hL_eq : L = bStar :=
        eq_equilibriumBaseFee_of_isFixedPt_pos hmono hd0.ne' hlam (lt_of_lt_of_le hb0 hL_ge) hfix
      nlinarith
    · have hb0_gt_high : (1 + d) * bStar < b0 := by
        by_contra hle
        exact hhit 0 ⟨hb0_gt.le, le_of_not_gt hle⟩
      have hstay : ∀ t : ℕ, (1 + d) * bStar < g^[t] b0 := by
        intro t
        induction t with
        | zero => simpa using hb0_gt_high
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          have hlow : (g^[n] b0) * (1 - d) ≤ g (g^[n] b0) :=
            mul_one_sub_le_nonAtomicMap hd0.le (by linarith) (hpos n).le
          have hnot : g (g^[n] b0) ∉ S := by
            simpa [Function.iterate_succ_apply'] using hhit (n + 1)
          have hge_low : (1 - d) * bStar ≤ g (g^[n] b0) := by
            have h1d : 0 < 1 - d := sub_pos.mpr hd1
            have hgt_star : bStar < g^[n] b0 := by nlinarith
            have hmul : (1 - d) * bStar < g^[n] b0 * (1 - d) := by
              rw [mul_comm (1 - d) bStar]
              exact mul_lt_mul_of_pos_right hgt_star h1d
            linarith
          by_contra hle
          exact hnot ⟨hge_low, le_of_not_gt hle⟩
      have hdec : ∀ t : ℕ, g^[t + 1] b0 < g^[t] b0 := by
        intro t
        rw [Function.iterate_succ_apply']
        have hgt_star : bStar < g^[t] b0 := lt_of_le_of_lt (by nlinarith) (hstay t)
        exact nonAtomicMap_lt_self_of_gt hcont hmono hd0 hlam (hpos t) hgt_star
      have hanti_seq : Antitone (fun t ↦ g^[t] b0) :=
        strictAnti_nat_of_succ_lt hdec |>.antitone
      have hbdd : BddBelow (range (fun t ↦ g^[t] b0)) :=
        ⟨(1 + d) * bStar, by rintro _ ⟨t, rfl⟩; exact (hstay t).le⟩
      have htend : Tendsto (fun t ↦ g^[t] b0) atTop (𝓝 (⨅ t, g^[t] b0)) :=
        tendsto_atTop_ciInf hanti_seq hbdd
      set L := ⨅ t, g^[t] b0
      have hL_ge : (1 + d) * bStar ≤ L := le_ciInf fun t ↦ (hstay t).le
      have htend_shift : Tendsto (fun t ↦ g (g^[t] b0)) atTop (𝓝 L) := by
        have hshift : (fun t ↦ g (g^[t] b0)) = (fun t ↦ g^[t + 1] b0) := by
          ext t; rw [Function.iterate_succ_apply']
        rw [hshift]
        exact (tendsto_add_atTop_iff_nat 1).mpr htend
      have hfix : g L = L :=
        tendsto_nhds_unique ((hg_cont.tendsto L).comp htend) htend_shift
      have hL_pos : 0 < L := by nlinarith
      have hL_eq : L = bStar :=
        eq_equilibriumBaseFee_of_isFixedPt_pos hmono hd0.ne' hlam hL_pos hfix
      nlinarith

/-- Lemma 3.4 (closed-band global attraction): for `0 < d < 1`, `1 / 2 < lam`,
`0 < bStar`, and every initial condition `b0 > 0`, there exists `t_bar` such that
`g^[t] b0 ∈ Icc ((1 - d) * bStar) ((1 + d) * bStar)` for all `t ≥ t_bar`. -/
theorem eventually_mem_Icc_nonAtomicMap {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) {d lam eps b0 : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hlam : 1 / 2 < lam) (hbStar : 0 < equilibriumBaseFee μ lam eps)
    (hb0 : 0 < b0) :
    ∃ t_bar : ℕ, ∀ t ≥ t_bar, (nonAtomicMap μ d lam eps)^[t] b0 ∈
      Icc ((1 - d) * equilibriumBaseFee μ lam eps) ((1 + d) * equilibriumBaseFee μ lam eps) := by
  obtain ⟨t_bar, ht_bar⟩ :=
    eventually_mem_Ioo_nonAtomicMap hcont hmono hd0 hd1 hlam hbStar hb0
  exact ⟨t_bar, fun t ht ↦ Ioo_subset_Icc_self (ht_bar t ht)⟩

/-- Strict-inequality phrasing of Lemma 3.4:
`∃ t_bar, ∀ t > t_bar, |g^[t] b0 - bStar| < d * bStar`. -/
theorem eventually_abs_sub_lt_nonAtomicMap {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) {d lam eps b0 : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hlam : 1 / 2 < lam) (hbStar : 0 < equilibriumBaseFee μ lam eps)
    (hb0 : 0 < b0) :
    ∃ t_bar : ℕ, ∀ t > t_bar,
      |(nonAtomicMap μ d lam eps)^[t] b0 - equilibriumBaseFee μ lam eps| <
        d * equilibriumBaseFee μ lam eps := by
  obtain ⟨t_bar, ht_bar⟩ :=
    eventually_mem_Ioo_nonAtomicMap hcont hmono hd0 hd1 hlam hbStar hb0
  refine ⟨t_bar, fun t ht ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := ht_bar t (le_of_lt ht)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Combined statement of Lemma 3.4 (`theoretical_analysis.tex`): fixed point, uniqueness
on `(0, ∞)`, directional stability, and global attraction into `[(1 - d) * bStar, (1 + d) * bStar]`.
Variant assuming `StrictMono (cdf μ)` directly is also available via
`strictMonoOn_cdf_of_strictMono`. -/
theorem lemma_fixed {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) {d lam eps : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hlam : 1 / 2 < lam) (hbStar : 0 < equilibriumBaseFee μ lam eps) :
    Function.IsFixedPt (nonAtomicMap μ d lam eps) (equilibriumBaseFee μ lam eps) ∧
      (∀ b > 0, Function.IsFixedPt (nonAtomicMap μ d lam eps) b →
        b = equilibriumBaseFee μ lam eps) ∧
      (∀ b0 > 0,
        IsDirectionallyStable (nonAtomicMap μ d lam eps) b0 (equilibriumBaseFee μ lam eps)) ∧
      (∀ b0 > 0, ∃ t_bar : ℕ, ∀ t ≥ t_bar, (nonAtomicMap μ d lam eps)^[t] b0 ∈
        Icc ((1 - d) * equilibriumBaseFee μ lam eps)
          ((1 + d) * equilibriumBaseFee μ lam eps)) :=
  ⟨isFixedPt_equilibriumBaseFee hcont hlam,
    fun _ hb hfix ↦ eq_equilibriumBaseFee_of_isFixedPt_pos hmono hd0.ne' hlam hb hfix,
    fun _ hb0 ↦ isDirectionallyStable_nonAtomicMap hcont hmono hd0 hd1 hlam hb0,
    fun _ hb0 ↦ eventually_mem_Icc_nonAtomicMap hcont hmono hd0 hd1 hlam hbStar hb0⟩

/-- Variant of `lemma_fixed` assuming global `StrictMono (cdf μ)`. -/
theorem lemma_fixed_of_strictMono {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    (hmono : StrictMono (cdf μ)) {d lam eps : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hlam : 1 / 2 < lam) (hbStar : 0 < equilibriumBaseFee μ lam eps) :
    Function.IsFixedPt (nonAtomicMap μ d lam eps) (equilibriumBaseFee μ lam eps) ∧
      (∀ b > 0, Function.IsFixedPt (nonAtomicMap μ d lam eps) b →
        b = equilibriumBaseFee μ lam eps) ∧
      (∀ b0 > 0,
        IsDirectionallyStable (nonAtomicMap μ d lam eps) b0 (equilibriumBaseFee μ lam eps)) ∧
      (∀ b0 > 0, ∃ t_bar : ℕ, ∀ t ≥ t_bar, (nonAtomicMap μ d lam eps)^[t] b0 ∈
        Icc ((1 - d) * equilibriumBaseFee μ lam eps)
          ((1 + d) * equilibriumBaseFee μ lam eps)) :=
  lemma_fixed hcont (strictMonoOn_cdf_of_strictMono hmono) hd0 hd1 hlam hbStar

/-- Variant of `lemma_fixed` for any probability measure with continuous `cdf` and
`OrdConnected` topological support (for example, any compact interval `[L, U]`). -/
theorem lemma_fixed_of_ordConnected_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (hs : μ.support.OrdConnected) {d lam eps : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hlam : 1 / 2 < lam) (hbStar : 0 < equilibriumBaseFee μ lam eps) :
    Function.IsFixedPt (nonAtomicMap μ d lam eps) (equilibriumBaseFee μ lam eps) ∧
      (∀ b > 0, Function.IsFixedPt (nonAtomicMap μ d lam eps) b →
        b = equilibriumBaseFee μ lam eps) ∧
      (∀ b0 > 0,
        IsDirectionallyStable (nonAtomicMap μ d lam eps) b0 (equilibriumBaseFee μ lam eps)) ∧
      (∀ b0 > 0, ∃ t_bar : ℕ, ∀ t ≥ t_bar, (nonAtomicMap μ d lam eps)^[t] b0 ∈
        Icc ((1 - d) * equilibriumBaseFee μ lam eps)
          ((1 + d) * equilibriumBaseFee μ lam eps)) :=
  lemma_fixed hcont (strictMonoOn_cdf_of_ordConnected_support hs) hd0 hd1 hlam hbStar

end LemmaFixed

section EdgeExample

/-- Linearly spaced deterministic valuations in `[200, 230]` for `3000` arriving transactions
(`theoretical_analysis.tex`, Example 3.5). -/
noncomputable def edgeValuations (i : Fin 3000) : ℝ :=
  200 + 30 * (i : ℝ) / 2999

/-- Definitional unfolding of `edgeValuations`. -/
theorem edgeValuations_def :
    edgeValuations = fun i : Fin 3000 ↦ 200 + 30 * (i : ℝ) / 2999 := by
  rfl

/-- Evaluation lemma for `edgeValuations`. -/
@[simp, grind =]
theorem edgeValuations_apply (i : Fin 3000) :
    edgeValuations i = 200 + 30 * (i : ℝ) / 2999 := by
  rfl

/-- All `3000` valuations in Example 3.5 lie in `[200, 230]`. -/
theorem edgeValuations_mem_Icc (i : Fin 3000) : edgeValuations i ∈ Icc 200 230 := by
  rw [edgeValuations_apply]
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.val
  have hi_le : (i : ℝ) ≤ 2999 := by exact_mod_cast Nat.le_pred_of_lt i.isLt
  exact ⟨by nlinarith, by nlinarith⟩

/-- Monotonicity of `edgeValuations` with respect to the index value. -/
theorem edgeValuations_mono {i j : Fin 3000} (hij : i.val ≤ j.val) :
    edgeValuations i ≤ edgeValuations j := by
  rw [edgeValuations_apply, edgeValuations_apply]
  have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  linarith

/-- Discrete block load in Example 3.5 (`T = 1000`, `eps = 1`): the number of non-strategic
transactions `(v_i, 1)` meeting `InclusionReq` at base fee `b`, capped at `T = 1000`. -/
noncomputable def edgeIncludedLoad (b : ℝ) : ℝ :=
  min 1000
    ((@Finset.filter (Fin 3000) (fun i ↦ b + 1 ≤ edgeValuations i)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ)

/-- Definitional unfolding of `edgeIncludedLoad`. -/
theorem edgeIncludedLoad_def :
    edgeIncludedLoad = fun b ↦ min 1000
      ((@Finset.filter (Fin 3000) (fun i ↦ b + 1 ≤ edgeValuations i)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) := by
  rfl

/-- Evaluation lemma for `edgeIncludedLoad`. -/
@[grind =]
theorem edgeIncludedLoad_apply (b : ℝ) :
    edgeIncludedLoad b = min 1000
      ((@Finset.filter (Fin 3000) (fun i ↦ b + 1 ≤ edgeValuations i)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) := by
  rfl

/-- Connection between `edgeIncludedLoad` and the non-strategic `InclusionReq` predicate. -/
theorem edgeIncludedLoad_eq_min_card_inclusionReq (b : ℝ) :
    edgeIncludedLoad b = min 1000
      ((@Finset.filter (Fin 3000) (fun i ↦ InclusionReq (edgeValuations i) 1 b 1)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) := by
  classical
  rw [edgeIncludedLoad_apply]
  have hfilter :
      ((Finset.univ : Finset (Fin 3000)).filter fun i ↦ b + 1 ≤ edgeValuations i) =
        ((Finset.univ : Finset (Fin 3000)).filter
          fun i ↦ InclusionReq (edgeValuations i) 1 b 1) := by
    ext i
    simp only [inclusionReq_nonstrategic_iff]
  rw [hfilter]

/-- Discrete single-block base-fee update map for Example 3.5 (`d = 1 / 8`, `T = 1000`). -/
noncomputable def edgeMap (b : ℝ) : ℝ :=
  baseFeeStep (1 / 8) 1000 (edgeIncludedLoad b) b

/-- Definitional unfolding of `edgeMap`. -/
theorem edgeMap_def :
    edgeMap = fun b ↦ baseFeeStep (1 / 8) 1000 (edgeIncludedLoad b) b := by
  rfl

/-- Evaluation lemma for `edgeMap`. -/
@[grind =]
theorem edgeMap_apply (b : ℝ) :
    edgeMap b = baseFeeStep (1 / 8) 1000 (edgeIncludedLoad b) b := by
  rfl

private theorem card_filter_le_fin (m : ℕ) (hm : m ≤ 3000) :
    ((Finset.univ : Finset (Fin 3000)).filter fun i ↦ m ≤ i.val).card = 3000 - m := by
  have hsum :
      ((Finset.univ : Finset (Fin 3000)).filter fun i ↦ i.val < m).card +
        ((Finset.univ : Finset (Fin 3000)).filter fun i ↦ ¬ i.val < m).card =
        (Finset.univ : Finset (Fin 3000)).card :=
    Finset.card_filter_add_card_filter_not _
  have hlt : ((Finset.univ : Finset (Fin 3000)).filter fun i ↦ i.val < m).card = m := by
    simpa [Nat.min_eq_right hm] using (Fin.card_filter_val_lt (n := 3000) (m := m))
  have heq :
      ((Finset.univ : Finset (Fin 3000)).filter fun i ↦ m ≤ i.val) =
        (Finset.univ : Finset (Fin 3000)).filter fun i ↦ ¬ i.val < m := by
    ext i
    simp [not_lt]
  rw [heq]
  have huniv : (Finset.univ : Finset (Fin 3000)).card = 3000 := Finset.card_fin 3000
  omega

/-- Bounds `0 ≤ edgeIncludedLoad b ≤ 1000`. -/
theorem edgeIncludedLoad_nonneg (b : ℝ) : 0 ≤ edgeIncludedLoad b := by
  rw [edgeIncludedLoad_apply]
  exact le_min (by norm_num) (Nat.cast_nonneg _)

/-- Upper bound `edgeIncludedLoad b ≤ 1000`. -/
theorem edgeIncludedLoad_le_1000 (b : ℝ) : edgeIncludedLoad b ≤ 1000 := by
  rw [edgeIncludedLoad_apply]
  exact min_le_left _ _

/-- Step-multiplier bounds `(7 / 8) * b ≤ edgeMap b ≤ (9 / 8) * b` for `b ≥ 0`. -/
theorem edgeMap_ge_seven_eighths {b : ℝ} (hb : 0 ≤ b) : (7 / 8) * b ≤ edgeMap b := by
  rw [edgeMap_apply, baseFeeStep_apply]
  have h0 := edgeIncludedLoad_nonneg b
  nlinarith

/-- Upper step-multiplier bound `edgeMap b ≤ (9 / 8) * b` for `b ≥ 0`. -/
theorem edgeMap_le_nine_eighths {b : ℝ} (hb : 0 ≤ b) : edgeMap b ≤ (9 / 8) * b := by
  rw [edgeMap_apply, baseFeeStep_apply]
  have h1000 := edgeIncludedLoad_le_1000 b
  nlinarith

/-- Full-block load `1000` whenever `b ≤ 219`. -/
theorem edgeIncludedLoad_eq_1000_of_le {b : ℝ} (hb : b ≤ 219) : edgeIncludedLoad b = 1000 := by
  classical
  rw [edgeIncludedLoad_apply]
  refine min_eq_left ?_
  have hsub :
      ((Finset.univ : Finset (Fin 3000)).filter fun i ↦ 2000 ≤ i.val) ⊆
        ((Finset.univ : Finset (Fin 3000)).filter fun i ↦ b + 1 ≤ edgeValuations i) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have hval : 220 ≤ edgeValuations i := by
      have h2000 : (2000 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.2
      rw [edgeValuations_apply]
      linarith
    linarith
  have hcard : 1000 ≤ ((Finset.univ : Finset (Fin 3000)).filter
      fun i ↦ b + 1 ≤ edgeValuations i).card := by
    have h := Finset.card_le_card hsub
    rw [card_filter_le_fin 2000 (by norm_num)] at h
    omega
  exact_mod_cast hcard

/-- Empty-block load `0` whenever `229 < b`. -/
theorem edgeIncludedLoad_eq_0_of_gt {b : ℝ} (hb : 229 < b) : edgeIncludedLoad b = 0 := by
  classical
  rw [edgeIncludedLoad_apply]
  have hemp :
      ((Finset.univ : Finset (Fin 3000)).filter fun i ↦ b + 1 ≤ edgeValuations i) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [Finset.mem_filter] at hi
    have hmem := (edgeValuations_mem_Icc i).2
    linarith
  rw [hemp, Finset.card_empty, Nat.cast_zero]
  norm_num

/-- At or below the fluid equilibrium `b = 224`, at least `500` transactions pass inclusion. -/
theorem edgeIncludedLoad_ge_500_of_le {b : ℝ} (hb : b ≤ 224) : 500 ≤ edgeIncludedLoad b := by
  classical
  rw [edgeIncludedLoad_apply]
  refine le_min (by norm_num) ?_
  have hsub :
      ((Finset.univ : Finset (Fin 3000)).filter fun i ↦ 2500 ≤ i.val) ⊆
        ((Finset.univ : Finset (Fin 3000)).filter fun i ↦ b + 1 ≤ edgeValuations i) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have h2500 : (2500 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.2
    rw [edgeValuations_apply]
    linarith
  have hcard : 500 ≤ ((Finset.univ : Finset (Fin 3000)).filter
      fun i ↦ b + 1 ≤ edgeValuations i).card := by
    have h := Finset.card_le_card hsub
    rw [card_filter_le_fin 2500 (by norm_num)] at h
    omega
  exact_mod_cast hcard

/-- Above the fluid equilibrium `224 < b`, at most `500` transactions pass inclusion. -/
theorem edgeIncludedLoad_le_500_of_gt {b : ℝ} (hb : 224 < b) : edgeIncludedLoad b ≤ 500 := by
  classical
  rw [edgeIncludedLoad_apply]
  refine min_le_of_right_le ?_
  have hsub :
      ((Finset.univ : Finset (Fin 3000)).filter fun i ↦ b + 1 ≤ edgeValuations i) ⊆
        ((Finset.univ : Finset (Fin 3000)).filter fun i ↦ 2500 ≤ i.val) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    by_contra hlt
    have hi_le : (i : ℝ) ≤ 2499 := by
      have : i.val ≤ 2499 := by omega
      exact_mod_cast this
    have hval := hi.2
    rw [edgeValuations_apply] at hval
    linarith
  have hcard : ((Finset.univ : Finset (Fin 3000)).filter
      fun i ↦ b + 1 ≤ edgeValuations i).card ≤ 500 := by
    have h := Finset.card_le_card hsub
    rw [card_filter_le_fin 2500 (by norm_num)] at h
    omega
  exact_mod_cast hcard

/-- When `b ≤ 219`, `edgeMap` scales `b` by `9 / 8`. -/
theorem edgeMap_eq_nine_eighths_of_le {b : ℝ} (hb : b ≤ 219) : edgeMap b = (9 / 8) * b := by
  rw [edgeMap_apply, edgeIncludedLoad_eq_1000_of_le hb, baseFeeStep_apply]
  ring

/-- When `229 < b`, `edgeMap` scales `b` by `7 / 8`. -/
theorem edgeMap_eq_seven_eighths_of_gt {b : ℝ} (hb : 229 < b) : edgeMap b = (7 / 8) * b := by
  rw [edgeMap_apply, edgeIncludedLoad_eq_0_of_gt hb, baseFeeStep_apply]
  ring

/-- Exact discrete block load `93` at `b_7 = 100 * (9 / 8) ^ 7`. -/
theorem edgeIncludedLoad_at_seven :
    edgeIncludedLoad (100 * (9 / 8 : ℝ) ^ 7) = 93 := by
  classical
  rw [edgeIncludedLoad_apply]
  have hfilter :
      ((Finset.univ : Finset (Fin 3000)).filter
        fun i ↦ 100 * (9 / 8 : ℝ) ^ 7 + 1 ≤ edgeValuations i) =
        ((Finset.univ : Finset (Fin 3000)).filter fun i ↦ 2907 ≤ i.val) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter, and_congr_right_iff]
    intro _
    rw [edgeValuations_apply]
    constructor
    · intro hle
      by_contra hlt
      have hi_le : (i : ℝ) ≤ 2906 := by
        have : i.val ≤ 2906 := by omega
        exact_mod_cast this
      linarith
    · intro hi
      have h2907 : (2907 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      linarith
  rw [hfilter, card_filter_le_fin 2907 (by norm_num)]
  norm_num

/-- Universal trapping band `[196, 252]` is forward invariant under the discrete `edgeMap`. -/
theorem mapsTo_edgeMap_Icc : MapsTo edgeMap (Icc 196 252) (Icc 196 252) := by
  intro b hb
  have hb0 : 0 ≤ b := by linarith [hb.1]
  rcases le_or_gt b 224 with hle | hgt
  · have h500 := edgeIncludedLoad_ge_500_of_le hle
    have hlow : 196 ≤ edgeMap b := by
      rw [edgeMap_apply, baseFeeStep_apply]
      nlinarith [hb.1]
    have hhigh : edgeMap b ≤ 252 :=
      (edgeMap_le_nine_eighths hb0).trans (by linarith)
    exact ⟨hlow, hhigh⟩
  · have h500 := edgeIncludedLoad_le_500_of_gt hgt
    have hlow : 196 ≤ edgeMap b :=
      le_trans (by linarith) (edgeMap_ge_seven_eighths hb0)
    have hhigh : edgeMap b ≤ 252 := by
      rw [edgeMap_apply, baseFeeStep_apply]
      nlinarith [hb.2]
    exact ⟨hlow, hhigh⟩

/-- Any point starting in `[196, 252]` remains in `[196, 252]` under all iterates of `edgeMap`. -/
theorem edgeMap_iterate_mem_Icc_of_mem {b : ℝ} (hb : b ∈ Icc 196 252) (k : ℕ) :
    edgeMap^[k] b ∈ Icc 196 252 := by
  induction k with
  | zero => simpa using hb
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact mapsTo_edgeMap_Icc ih

/-- Exact values `edgeMap^[t] 100 = 100 * (9 / 8) ^ t` for `t ≤ 7`. -/
theorem edgeMap_iterate_le_seven (t : ℕ) (ht : t ≤ 7) :
    edgeMap^[t] 100 = 100 * (9 / 8 : ℝ) ^ t := by
  induction t with
  | zero => simp
  | succ n ih =>
    have hle6 : n ≤ 6 := by omega
    have ih' := ih (by omega)
    have hbound : 100 * (9 / 8 : ℝ) ^ n ≤ 219 := by
      have hpow : (9 / 8 : ℝ) ^ n ≤ (9 / 8 : ℝ) ^ 6 :=
        pow_le_pow_right₀ (by norm_num) hle6
      nlinarith [show (100 : ℝ) * (9 / 8 : ℝ) ^ 6 ≤ 219 by norm_num]
    rw [Function.iterate_succ_apply', ih', edgeMap_eq_nine_eighths_of_le hbound]
    ring

/-- Blocks `t = 0, ..., 6` in Example 3.5 are completely full (`1000`). -/
theorem edgeIncludedLoad_iterate_le_six (t : ℕ) (ht : t ≤ 6) :
    edgeIncludedLoad (edgeMap^[t] 100) = 1000 := by
  rw [edgeMap_iterate_le_seven t (by omega)]
  refine edgeIncludedLoad_eq_1000_of_le ?_
  have hpow : (9 / 8 : ℝ) ^ t ≤ (9 / 8 : ℝ) ^ 6 :=
    pow_le_pow_right₀ (by norm_num) ht
  nlinarith [show (100 : ℝ) * (9 / 8 : ℝ) ^ 6 ≤ 219 by norm_num]

/-- Exact base fee at `t = 7` in Example 3.5: `100 * (9 / 8) ^ 7`. -/
theorem edgeMap_iterate_seven : edgeMap^[7] 100 = 100 * (9 / 8 : ℝ) ^ 7 :=
  edgeMap_iterate_le_seven 7 le_rfl

/-- At `t = 7`, the base fee enters the trapping band `[196, 252]`. -/
theorem edgeMap_iterate_seven_mem_Icc : edgeMap^[7] 100 ∈ Icc 196 252 := by
  rw [edgeMap_iterate_seven]
  norm_num

/-- Example 3.5: for every `t ≥ 7`, the discrete trajectory remains in `[196, 252]`. -/
theorem edgeMap_iterate_mem_Icc (t : ℕ) (ht : 7 ≤ t) :
    edgeMap^[t] 100 ∈ Icc 196 252 := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 7 := ⟨t - 7, by omega⟩
  rw [Function.iterate_add_apply]
  exact edgeMap_iterate_mem_Icc_of_mem edgeMap_iterate_seven_mem_Icc k

/-- At `t = 7`, the included load drops to `93`. -/
theorem edgeIncludedLoad_iterate_seven :
    edgeIncludedLoad (edgeMap^[7] 100) = 93 := by
  rw [edgeMap_iterate_seven]
  exact edgeIncludedLoad_at_seven

/-- Exact base fee at `t = 8` in Example 3.5. -/
theorem edgeMap_iterate_eight :
    edgeMap^[8] 100 = 100 * (9 / 8 : ℝ) ^ 7 * (3593 / 4000) := by
  rw [Function.iterate_succ_apply' edgeMap 7 100, edgeMap_apply,
    edgeIncludedLoad_iterate_seven, edgeMap_iterate_seven, baseFeeStep_apply]
  ring

/-- At `t = 8`, the base fee drops below `219` so block `8` is full again (`1000`). -/
theorem edgeIncludedLoad_iterate_eight :
    edgeIncludedLoad (edgeMap^[8] 100) = 1000 := by
  rw [edgeMap_iterate_eight]
  refine edgeIncludedLoad_eq_1000_of_le ?_
  norm_num

/-- Exact base fee at `t = 9` in Example 3.5. -/
theorem edgeMap_iterate_nine :
    edgeMap^[9] 100 = 100 * (9 / 8 : ℝ) ^ 8 * (3593 / 4000) := by
  rw [Function.iterate_succ_apply' edgeMap 8 100, edgeMap_apply,
    edgeIncludedLoad_iterate_eight, edgeMap_iterate_eight, baseFeeStep_apply]
  ring

/-- Example 3.5: at `t = 9`, the base fee exceeds `229`, swinging the block load to empty
(`0`). -/
theorem edgeIncludedLoad_iterate_nine :
    edgeIncludedLoad (edgeMap^[9] 100) = 0 := by
  rw [edgeMap_iterate_nine]
  refine edgeIncludedLoad_eq_0_of_gt ?_
  norm_num

/-- Exact base fee at `t = 10` in Example 3.5. -/
theorem edgeMap_iterate_ten :
    edgeMap^[10] 100 = 100 * (9 / 8 : ℝ) ^ 8 * (3593 / 4000) * (7 / 8) := by
  rw [Function.iterate_succ_apply' edgeMap 9 100, edgeMap_apply,
    edgeIncludedLoad_iterate_nine, edgeMap_iterate_nine, baseFeeStep_apply]
  ring

/-- Example 3.5: at `t = 10`, the block load bounces immediately back to full (`1000`). -/
theorem edgeIncludedLoad_iterate_ten :
    edgeIncludedLoad (edgeMap^[10] 100) = 1000 := by
  rw [edgeMap_iterate_ten]
  refine edgeIncludedLoad_eq_1000_of_le ?_
  norm_num

/-- Fluid baseline equilibrium base fee for `uniformMeasure 200 230` (`lam = 3`, `eps = 1`):
`bStar = 224`, giving trapping band `[196, 252]` at `d = 1 / 8`. -/
theorem equilibriumBaseFee_edge_fluid :
    equilibriumBaseFee (uniformMeasure 200 230) 3 1 = 224 := by
  rw [equilibriumBaseFee_uniformMeasure (by norm_num) (by norm_num)]
  norm_num

/-- Fluid baseline directional stability for Example 3.5 on `uniformMeasure 200 230`. -/
theorem isDirectionallyStable_edge_fluid :
    IsDirectionallyStable (nonAtomicMap (uniformMeasure 200 230) (1 / 8) 3 1) 100 224 := by
  rw [← equilibriumBaseFee_edge_fluid]
  exact isDirectionallyStable_nonAtomicMap
    (continuous_cdf_uniformMeasure (by norm_num))
    (strictMonoOn_cdf_uniformMeasure (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Fluid baseline global attraction into `[196, 252]` for Example 3.5 on `uniformMeasure 200
230`. -/
theorem eventually_mem_Icc_edge_fluid :
    ∃ t_bar : ℕ, ∀ t ≥ t_bar,
      (nonAtomicMap (uniformMeasure 200 230) (1 / 8) 3 1)^[t] 100 ∈ Icc 196 252 := by
  have h := eventually_mem_Icc_nonAtomicMap
    (continuous_cdf_uniformMeasure (a := 200) (b := 230) (by norm_num))
    (strictMonoOn_cdf_uniformMeasure (a := 200) (b := 230) (by norm_num))
    (d := (1 / 8 : ℝ)) (lam := 3) (eps := 1) (b0 := 100)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [equilibriumBaseFee_edge_fluid]; norm_num) (by norm_num)
  rw [equilibriumBaseFee_edge_fluid] at h
  obtain ⟨t_bar, ht_bar⟩ := h
  refine ⟨t_bar, fun t ht ↦ ?_⟩
  obtain ⟨h1, h2⟩ := ht_bar t ht
  exact ⟨by linarith, by linarith⟩

end EdgeExample

section ErrataCounterexamples

/-- Equilibrium base fee `3 / 2` for `uniformMeasure 1 2` with `lam = 1`, `eps = 0`. -/
theorem equilibriumBaseFee_uniform_one_two :
    equilibriumBaseFee (uniformMeasure 1 2) 1 0 = 3 / 2 := by
  rw [equilibriumBaseFee_uniformMeasure (by norm_num) (by norm_num)]
  norm_num

/-- Erratum 1 (`d = 2 > 1`, step 1): starting from `b0 = 3`, `nonAtomicMap` overshoots into `-3`. -/
theorem erratum_stepSize_gt_one_step1 :
    nonAtomicMap (uniformMeasure 1 2) 2 1 0 3 = -3 := by
  rw [nonAtomicMap_one_zero, cdf_uniformMeasure (by norm_num)]
  norm_num

/-- Erratum 1 (`d = 2 > 1`, step 2): from `-3`, `nonAtomicMap` moves further away to `-9`. -/
theorem erratum_stepSize_gt_one_step2 :
    nonAtomicMap (uniformMeasure 1 2) 2 1 0 (-3) = -9 := by
  rw [nonAtomicMap_one_zero, cdf_uniformMeasure (by norm_num)]
  norm_num

/-- Erratum 1 (`d = 2 > 1`): the trajectory diverges exponentially as `-(3 : ℝ) ^ t` for
`t ≥ 1`. -/
theorem erratum_stepSize_gt_one_iterate (t : ℕ) (ht : 1 ≤ t) :
    (nonAtomicMap (uniformMeasure 1 2) 2 1 0)^[t] 3 = -(3 : ℝ) ^ t := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  induction k with
  | zero => simpa using erratum_stepSize_gt_one_step1
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hstep := ih hm1
    have hadd : m + 1 + 1 = (m + 1) + 1 := rfl
    rw [hadd, Function.iterate_succ_apply', hstep, nonAtomicMap_one_zero,
      cdf_uniformMeasure (by norm_num)]
    have hle : -(3 : ℝ) ^ (m + 1) ≤ 1 := by
      have hp : (0 : ℝ) ≤ (3 : ℝ) ^ (m + 1) := by positivity
      linarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    ring

/-- Erratum 1 (`d = 2 > 1`): directional stability fails at `t = 1`, where
`(g (-3) - (-3)) / (-3 - 3 / 2) = 4 / 3 > 0`. -/
theorem erratum_stepSize_gt_one_not_directionallyStable :
    ¬ IsDirectionallyStable (nonAtomicMap (uniformMeasure 1 2) 2 1 0) 3
        (equilibriumBaseFee (uniformMeasure 1 2) 1 0) := by
  rw [isDirectionallyStable_iff, equilibriumBaseFee_uniform_one_two]
  rintro ⟨_, hquot⟩
  have h1 := hquot 1 (by
    rw [Function.iterate_one, erratum_stepSize_gt_one_step1]
    norm_num)
  rw [Function.iterate_one, erratum_stepSize_gt_one_step1, erratum_stepSize_gt_one_step2] at h1
  norm_num at h1

/-- Erratum 1 (`d = 2 > 1`): the orbit diverges to `-∞` and never stays in
`Icc ((1 - 2) * bStar) ((1 + 2) * bStar)`. -/
theorem erratum_stepSize_gt_one_escapes :
    ¬ ∃ t_bar : ℕ, ∀ t ≥ t_bar,
      (nonAtomicMap (uniformMeasure 1 2) 2 1 0)^[t] 3 ∈
        Icc ((1 - 2) * equilibriumBaseFee (uniformMeasure 1 2) 1 0)
          ((1 + 2) * equilibriumBaseFee (uniformMeasure 1 2) 1 0) := by
  rw [equilibriumBaseFee_uniform_one_two]
  rintro ⟨t_bar, ht_bar⟩
  have hm := ht_bar (max t_bar 1) (le_max_left _ _)
  rw [erratum_stepSize_gt_one_iterate _ (le_max_right _ _)] at hm
  have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ max t_bar 1 := by
    calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
      _ ≤ (3 : ℝ) ^ max t_bar 1 := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  linarith [hm.1]

/-- Erratum 2 (`d = 1`): starting from `b0 = 3`, step 1 collapses to the spurious
fixed point `0`. -/
theorem erratum_stepSize_eq_one_step1 :
    nonAtomicMap (uniformMeasure 1 2) 1 1 0 3 = 0 := by
  rw [nonAtomicMap_one_zero, cdf_uniformMeasure (by norm_num)]
  norm_num

/-- Erratum 2 (`d = 1`): the orbit remains identically `0` for all `t ≥ 1`. -/
theorem erratum_stepSize_eq_one_iterate (t : ℕ) (ht : 1 ≤ t) :
    (nonAtomicMap (uniformMeasure 1 2) 1 1 0)^[t] 3 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  induction k with
  | zero => simpa using erratum_stepSize_eq_one_step1
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Function.iterate_succ_apply', ih hm1,
      nonAtomicMap_zero]

/-- Erratum 2 (`d = 1`): directional stability fails at `t = 1`, where
`(g 0 - 0) / (0 - 3 / 2) = 0`, not `< 0`. -/
theorem erratum_stepSize_eq_one_not_directionallyStable :
    ¬ IsDirectionallyStable (nonAtomicMap (uniformMeasure 1 2) 1 1 0) 3
        (equilibriumBaseFee (uniformMeasure 1 2) 1 0) := by
  rw [isDirectionallyStable_iff, equilibriumBaseFee_uniform_one_two]
  rintro ⟨_, hquot⟩
  have h1 := hquot 1 (by
    rw [Function.iterate_one, erratum_stepSize_eq_one_step1]
    norm_num)
  rw [Function.iterate_one, erratum_stepSize_eq_one_step1, nonAtomicMap_zero] at h1
  norm_num at h1

/-- Erratum 2 (`d = 1`): the orbit stays at `0` and fails to converge to `bStar = 3 / 2`. -/
theorem erratum_stepSize_eq_one_not_tendsto :
    ¬ Tendsto (fun t ↦ (nonAtomicMap (uniformMeasure 1 2) 1 1 0)^[t] 3) atTop
        (𝓝 (equilibriumBaseFee (uniformMeasure 1 2) 1 0)) := by
  rw [equilibriumBaseFee_uniform_one_two]
  intro hlim
  have hzero : Tendsto (fun t ↦ (nonAtomicMap (uniformMeasure 1 2) 1 1 0)^[t] 3) atTop (𝓝 0) :=
    tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨1, fun t ht ↦ (erratum_stepSize_eq_one_iterate t ht).symm⟩)
  have heq := tendsto_nhds_unique hzero hlim
  norm_num at heq

/-- Erratum 2 (`d = 1`): the orbit never enters the open trapping interval `Ioo 0 (2 * bStar)`. -/
theorem erratum_stepSize_eq_one_not_mem_Ioo (t : ℕ) (ht : 1 ≤ t) :
    (nonAtomicMap (uniformMeasure 1 2) 1 1 0)^[t] 3 ∉
      Ioo ((1 - 1) * equilibriumBaseFee (uniformMeasure 1 2) 1 0)
        ((1 + 1) * equilibriumBaseFee (uniformMeasure 1 2) 1 0) := by
  rw [erratum_stepSize_eq_one_iterate t ht]
  intro hmem
  linarith [hmem.1]

/-- Erratum 3 (`cdf μ eps ≥ 1 - 1 / (2 * lam)`): for `uniformMeasure 1 2`, `lam = 1`, `eps = 2`,
the candidate equilibrium is negative (`bStar = -1 / 2`). -/
theorem erratum_equilibriumBaseFee_neg :
    equilibriumBaseFee (uniformMeasure 1 2) 1 2 = -1 / 2 := by
  rw [equilibriumBaseFee_uniformMeasure (by norm_num) (by norm_num)]
  norm_num

/-- Erratum 3 (`bStar < 0`): when `0 < d` and `bStar = -1 / 2 < 0`, the purported trapping
interval `Icc ((1 - d) * bStar) ((1 + d) * bStar)` is empty. -/
theorem erratum_equilibriumBaseFee_neg_empty_band {d : ℝ} (hd0 : 0 < d) :
    Icc ((1 - d) * equilibriumBaseFee (uniformMeasure 1 2) 1 2)
      ((1 + d) * equilibriumBaseFee (uniformMeasure 1 2) 1 2) = ∅ := by
  rw [erratum_equilibriumBaseFee_neg]
  apply Icc_eq_empty_of_lt
  nlinarith

/-- Erratum 3 (`bStar < 0`): consequently no orbit can enter the trapping band. -/
theorem erratum_equilibriumBaseFee_neg_not_mem_band {d : ℝ} (hd0 : 0 < d) (b0 : ℝ) :
    ¬ ∃ t_bar : ℕ, ∀ t ≥ t_bar,
      (nonAtomicMap (uniformMeasure 1 2) d 1 2)^[t] b0 ∈
        Icc ((1 - d) * equilibriumBaseFee (uniformMeasure 1 2) 1 2)
          ((1 + d) * equilibriumBaseFee (uniformMeasure 1 2) 1 2) := by
  rw [erratum_equilibriumBaseFee_neg_empty_band hd0]
  rintro ⟨t_bar, ht_bar⟩
  exact ht_bar t_bar le_rfl

/-- Erratum 3 boundary (`bStar = 0`): for `uniformMeasure 1 2`, `lam = 1`, `eps = 3 / 2`,
`bStar = 0`, while every positive orbit stays strictly positive and outside `{0}`. -/
theorem erratum_equilibriumBaseFee_zero :
    equilibriumBaseFee (uniformMeasure 1 2) 1 (3 / 2) = 0 := by
  rw [equilibriumBaseFee_uniformMeasure (by norm_num) (by norm_num)]
  norm_num

/-- Erratum 3 boundary (`bStar = 0`): for `0 ≤ d < 1` and `b0 > 0`, the orbit never enters
`Icc ((1 - d) * 0) ((1 + d) * 0)`. -/
theorem erratum_equilibriumBaseFee_zero_not_mem_band {d b0 : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) (hb0 : 0 < b0) (t : ℕ) :
    (nonAtomicMap (uniformMeasure 1 2) d 1 (3 / 2))^[t] b0 ∉
      Icc ((1 - d) * equilibriumBaseFee (uniformMeasure 1 2) 1 (3 / 2))
        ((1 + d) * equilibriumBaseFee (uniformMeasure 1 2) 1 (3 / 2)) := by
  rw [erratum_equilibriumBaseFee_zero, mul_zero, mul_zero]
  intro hmem
  have hpos : 0 < (nonAtomicMap (uniformMeasure 1 2) d 1 (3 / 2))^[t] b0 :=
    iterate_nonAtomicMap_pos hd0 hd1 zero_le_one hb0 t
  linarith [hmem.2]

end ErrataCounterexamples

end Papers.arxiv_2102_10567
