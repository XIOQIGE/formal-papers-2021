module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import Papers.arxiv_2107_06040.TailNull

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.CDF

/-!
# Counterexamples to Ordered-Pair-Only Conditions (D1) and (D2)

Formal counterexamples witnessing the source formalization notes in
`TSA-MAIN-With-Details-With_supp.tex:192–201, 250–265`, where Conditions (D1) and (D2) are
printed only for strictly ordered pairs `1 ≤ i < j ≤ m` instead of all distinct pairs `i ≠ j` (as
used in the Supplementary Materials Bonferroni bounds).

Constructing `p₀ = U` and `p₁ = if U < 1/2 then U + 1/2 else 1 - U` on `unitUniformMeasure`
gives exact `U(0, 1)` marginals whose `i < j` lower-lower and lower-upper joint tail sets are
eventually empty, yet `(1/2) (tan((0.5 - p₀)π) + tan((0.5 - p₁)π))` equals `tan((0.5 - 2U)π)` on
`(0, 1/2)` and `0` on `[1/2, 1)`, so `P(CCT > t) = stdCauchyTail t / 2` for all `t > 0`, violating
both Theorem 1 and Theorem 3 (`HasStdCauchyTailApprox`).

## Main declarations

- `Papers.arxiv_2107_06040.skewedPairPValue`
- `Papers.arxiv_2107_06040.hasLaw_skewedPairPValue`
- `Papers.arxiv_2107_06040.condD1_lt_only_not_sufficient_for_theorem1`
- `Papers.arxiv_2107_06040.condD2_lt_only_not_sufficient_for_theorem2`

## Source correspondence

- `TSA-MAIN-With-Details-With_supp.tex` (`arXiv:2107.06040v4`):
  - Section 2.1, Condition (D1) & Theorem 1 (lines 192–201):
    `condD1_lt_only_not_sufficient_for_theorem1`.
  - Section 2.2, Condition (D2) & Theorem 3 (lines 250–265; Lean identifier
    `condD2_lt_only_not_sufficient_for_theorem2`).

## Formalization notes

- Both `condD1_lt_only_not_sufficient_for_theorem1` and `condD2_lt_only_not_sufficient_for_theorem2`
  refute the printed `1 ≤ i < j ≤ m` quantifiers in `(D1)` and `(D2)`, showing the necessity of
  quantifying over all off-diagonal pairs `i ≠ j` (`SatisfiesCondD1`, `SatisfiesCondD2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics
open scoped ENNReal NNReal Topology

/-! ### 1. Skewed Uniform Pair `(p₀, p₁)` -/

/-- Counterexample pair of `U(0, 1)` $p$-values on `ℝ` equipped with `unitUniformMeasure`:
`p₀(u) = u` and `p₁(u) = u + 1/2` for `u < 1/2`, `1 - u` for `1/2 ≤ u`. -/
def skewedPairPValue (i : Fin 2) (u : ℝ) : ℝ :=
  if i = 0 then u else if u < 1 / 2 then u + 1 / 2 else 1 - u

private lemma measurable_skewedPairPValue (i : Fin 2) : Measurable (skewedPairPValue i) := by
  match i with
  | ⟨0, _⟩ =>
    change Measurable (skewedPairPValue 0)
    have h0 : skewedPairPValue 0 = id := by ext u; simp [skewedPairPValue]
    rw [h0]; exact measurable_id
  | ⟨1, _⟩ =>
    change Measurable (skewedPairPValue 1)
    have heq : skewedPairPValue 1 = fun u : ℝ ↦ if u < 1 / 2 then u + 1 / 2 else 1 - u := by
      ext u; simp [skewedPairPValue]
    rw [heq]
    exact Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)

private lemma real_volume_Ioo_inter_eq {s : Set ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hs : s ∩ Ioo 0 1 = Ioo l r ∨ s ∩ Ioo 0 1 = Ico l r ∨ s ∩ Ioo 0 1 = Ioc l r ∨
      s ∩ Ioo 0 1 = Icc l r) :
    unitUniformMeasure.real s = r - l := by
  rw [unitUniformMeasure_eq_Ioo, measureReal_def, Measure.restrict_apply' measurableSet_Ioo]
  rcases hs with h | h | h | h
  · rw [h, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)]
  · rw [h, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)]
  · rw [h, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)]
  · rw [h, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)]

/-- Each coordinate of `skewedPairPValue` has law `unitUniformMeasure` on `(ℝ, unitUniformMeasure)`.
-/
theorem hasLaw_skewedPairPValue (i : Fin 2) :
    HasLaw (skewedPairPValue i) unitUniformMeasure unitUniformMeasure := by
  refine ⟨(measurable_skewedPairPValue i).aemeasurable, ?_⟩
  match i with
  | ⟨0, _⟩ =>
    change Measure.map (skewedPairPValue 0) unitUniformMeasure = unitUniformMeasure
    have h0 : skewedPairPValue 0 = id := by ext u; simp [skewedPairPValue]
    rw [h0, Measure.map_id]
  | ⟨1, _⟩ =>
    change Measure.map (skewedPairPValue 1) unitUniformMeasure = unitUniformMeasure
    have hmeas : Measurable (skewedPairPValue 1) := measurable_skewedPairPValue 1
    have hprob : IsProbabilityMeasure (unitUniformMeasure.map (skewedPairPValue 1)) :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
    refine Measure.eq_of_cdf (unitUniformMeasure.map (skewedPairPValue 1)) unitUniformMeasure
      (StieltjesFunction.ext fun x ↦ ?_)
    rw [cdf_eq_real, cdf_unitUniformMeasure, map_measureReal_apply hmeas measurableSet_Iic]
    have hpre_eq : (skewedPairPValue 1) ⁻¹' Iic x =
        {u : ℝ | (if u < 1 / 2 then u + 1 / 2 else 1 - u) ≤ x} := by
      ext u; simp [skewedPairPValue]
    rw [hpre_eq]
    rcases le_or_gt x 0 with hx0 | hx0
    · have hinter : {u : ℝ | (if u < 1 / 2 then u + 1 / 2 else 1 - u) ≤ x} ∩ Ioo 0 1 = ∅ := by
        ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨hu, hu0, hu1⟩
        split_ifs at hu with h <;> linarith
      rw [unitUniformMeasure_eq_Ioo, measureReal_def, Measure.restrict_apply' measurableSet_Ioo,
        hinter, measure_empty, ENNReal.toReal_zero, min_eq_left (hx0.trans zero_le_one),
        max_eq_left hx0]
    · rcases le_or_gt 1 x with hx1 | hx1
      · have hinter : {u : ℝ | (if u < 1 / 2 then u + 1 / 2 else 1 - u) ≤ x} ∩ Ioo 0 1 =
            Ioo 0 1 := by
          ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, and_iff_right_iff_imp]
          intro ⟨hu0, hu1⟩
          split_ifs with h <;> linarith
        rw [real_volume_Ioo_inter_eq zero_le_one (Or.inl hinter), sub_zero,
          min_eq_right hx1, max_eq_right zero_le_one]
      · rcases le_or_gt x (1 / 2) with hxh | hxh
        · have hinter : {u : ℝ | (if u < 1 / 2 then u + 1 / 2 else 1 - u) ≤ x} ∩ Ioo 0 1 =
              Ico (1 - x) 1 := by
            ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_Ico]
            constructor
            · rintro ⟨hu, _, hu1⟩
              split_ifs at hu with h
              · linarith
              · exact ⟨by linarith, hu1⟩
            · rintro ⟨h1x, hu1⟩
              have hu_ge : 1 / 2 ≤ u := by linarith
              refine ⟨?_, by linarith, hu1⟩
              rw [ite_eq_right_iff.mpr fun hn ↦ absurd hu_ge (not_le_of_gt hn)]; linarith
          rw [real_volume_Ioo_inter_eq (by linarith : 1 - x ≤ 1) (Or.inr (Or.inl hinter)),
            sub_sub_cancel, min_eq_left hx1.le, max_eq_right hx0.le]
        · set A : Set ℝ := {u : ℝ | (if u < 1 / 2 then u + 1 / 2 else 1 - u) ≤ x}
          have h_split : A ∩ Ioo 0 1 = Ioc 0 (x - 1 / 2) ∪ Ico (1 / 2) 1 := by
            ext u; simp only [A, mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_union, mem_Ioc, mem_Ico]
            constructor
            · rintro ⟨hu, hu0, hu1⟩
              by_cases h : u < 1 / 2
              · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn] at hu
                exact Or.inl ⟨hu0, by linarith⟩
              · exact Or.inr ⟨le_of_not_gt h, hu1⟩
            · rintro (⟨hu0, hux⟩ | ⟨hu_half, hu1⟩)
              · have h : u < 1 / 2 := by linarith
                refine ⟨?_, hu0, by linarith⟩
                rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]; linarith
              · refine ⟨?_, by linarith, hu1⟩
                rw [ite_eq_right_iff.mpr fun hn ↦ absurd hu_half (not_le_of_gt hn)]; linarith
          have hdisj : Disjoint (Ioc (0 : ℝ) (x - 1 / 2)) (Ico (1 / 2) 1) :=
            Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
              simp only [mem_Ioc] at hu1
              simp only [mem_Ico] at hu2
              linarith
          rw [unitUniformMeasure_eq_Ioo, measureReal_def, Measure.restrict_apply' measurableSet_Ioo,
            h_split, measure_union hdisj measurableSet_Ico, Real.volume_Ioc, Real.volume_Ico,
            ENNReal.toReal_add (by simp) (by simp),
            ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by norm_num),
            min_eq_left hx1.le, max_eq_right hx0.le]
          ring

private lemma cctRandomVar_skewedPairPValue_eq {u : ℝ} (hu0 : 0 < u) (_hu1 : u < 1) :
    cctRandomVar (uniformCctWeights 2) skewedPairPValue u =
      if u < 1 / 2 then cauchyTransform (2 * u) else 0 := by
  rw [cctRandomVar_apply, Fin.sum_univ_two]
  have hw0 : uniformCctWeights 2 0 = 1 / 2 := by norm_num [uniformCctWeights_apply]
  have hw1 : uniformCctWeights 2 1 = 1 / 2 := by norm_num [uniformCctWeights_apply]
  have hp0 : skewedPairPValue 0 u = u := by simp [skewedPairPValue]
  have hp1 : skewedPairPValue 1 u = if u < 1 / 2 then u + 1 / 2 else 1 - u := by
    simp [skewedPairPValue]
  rw [hw0, hw1, hp0, hp1]
  split_ifs with hu_half
  · have hθ : u * π ∈ Ioo (0 : ℝ) (π / 2) := ⟨mul_pos hu0 pi_pos, by nlinarith [pi_pos]⟩
    have hsin : 0 < Real.sin (u * π) :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [pi_pos]))
    have hcos : 0 < Real.cos (u * π) :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hθ.1, hθ.2⟩
    have h1 : cauchyTransform u = Real.cos (u * π) / Real.sin (u * π) := by
      rw [cauchyTransform_apply, show (1 / 2 - u) * π = π / 2 - u * π by ring,
        Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    have h2 : cauchyTransform (u + 1 / 2) = -(Real.sin (u * π) / Real.cos (u * π)) := by
      rw [cauchyTransform_apply, show (1 / 2 - (u + 1 / 2)) * π = -(u * π) by ring,
        Real.tan_neg, Real.tan_eq_sin_div_cos]
    have h3 : cauchyTransform (2 * u) = Real.cos (2 * (u * π)) / Real.sin (2 * (u * π)) := by
      rw [cauchyTransform_apply, show (1 / 2 - 2 * u) * π = π / 2 - 2 * (u * π) by ring,
        Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    rw [h1, h2, h3, Real.cos_two_mul, Real.sin_two_mul]
    have hpyth := Real.cos_sq_add_sin_sq (u * π)
    field_simp [hsin.ne', hcos.ne']
    linarith [hpyth]
  · have harg : (1 / 2 - (1 - u)) * π = -((1 / 2 - u) * π) := by ring
    rw [cauchyTransform_apply, cauchyTransform_apply, harg, Real.tan_neg]
    ring

private lemma measureReal_cctRandomVar_skewedPairPValue_Ioi {t : ℝ} (ht : 0 < t) :
    unitUniformMeasure.real
        {u | t < cctRandomVar (uniformCctWeights 2) skewedPairPValue u} =
      (1 / 2 : ℝ) * stdCauchyTail t := by
  have htail : stdCauchyTail t ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨stdCauchyTail_pos t, ?_⟩
    rw [stdCauchyTail_def]
    have hat := div_pos (Real.arctan_pos.mpr ht) pi_pos
    linarith
  have heq : {u : ℝ | t < cctRandomVar (uniformCctWeights 2) skewedPairPValue u} ∩ Ioo 0 1 =
      Ioo 0 ((1 / 2) * stdCauchyTail t) := by
    ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨hut, hu0, hu1⟩
      rw [cctRandomVar_skewedPairPValue_eq hu0 hu1] at hut
      split_ifs at hut with hu_half
      · have h2u : 2 * u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hlt := (cauchyTransform_gt_iff_of_mem_Ioo h2u).mp hut
        rw [← stdCauchyTail_def] at hlt
        exact ⟨hu0, by linarith⟩
      · linarith
    · rintro ⟨hu0, hlt⟩
      have hu_half : u < 1 / 2 := by linarith [htail.2]
      have hu1 : u < 1 := by linarith
      refine ⟨?_, hu0, hu1⟩
      rw [cctRandomVar_skewedPairPValue_eq hu0 hu1, ite_eq_left_iff.mpr fun hn ↦ absurd hu_half hn]
      have h2u : 2 * u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [cauchyTransform_gt_iff_of_mem_Ioo h2u, ← stdCauchyTail_def]
      linarith
  exact (real_volume_Ioo_inter_eq (mul_nonneg (by norm_num) (stdCauchyTail_pos t).le)
    (Or.inl heq)).trans (sub_zero _)

private lemma not_hasStdCauchyTailApprox_skewedPairPValue :
    ¬ HasStdCauchyTailApprox
        (fun t ↦ unitUniformMeasure.real
          {u | t < cctRandomVar (uniformCctWeights 2) skewedPairPValue u}) := by
  rw [hasStdCauchyTailApprox_iff]
  intro hlim
  have hhalf : (fun t : ℝ ↦ unitUniformMeasure.real
        {u | t < cctRandomVar (uniformCctWeights 2) skewedPairPValue u} / stdCauchyTail t)
      =ᶠ[atTop] (fun _ : ℝ ↦ (1 / 2 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [measureReal_cctRandomVar_skewedPairPValue_Ioi ht]
    have hpos := stdCauchyTail_pos t
    field_simp [hpos.ne']
  have hlim_half : Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ)) atTop (𝓝 1) := hlim.congr' hhalf
  have h12 : (1 / 2 : ℝ) = 1 := tendsto_const_nhds_iff.mp hlim_half
  norm_num at h12

private lemma skewedPair_lt_events_empty {a b a' : ℝ}
    (ha_lt : a < 1 / 4) (hb_lt : b < 1 / 4) (ha'_le : a' ≤ a) :
    {u ∈ Ioo (0 : ℝ) 1 | 0 < skewedPairPValue 0 u ∧ skewedPairPValue 0 u < a ∧
        0 < skewedPairPValue 1 u ∧ skewedPairPValue 1 u < b} = ∅ ∧
    {u ∈ Ioo (0 : ℝ) 1 | 0 < skewedPairPValue 0 u ∧ skewedPairPValue 0 u < a' ∧
        1 - b < skewedPairPValue 1 u ∧ skewedPairPValue 1 u < 1} = ∅ := by
  refine ⟨?_, ?_⟩
  · ext u; simp only [mem_empty_iff_false, iff_false, mem_Ioo]
    rintro ⟨_, _, hua, _, hub⟩
    have hu0 : u < a := by simpa [skewedPairPValue] using hua
    have hu_half : u < 1 / 2 := hu0.trans (by linarith)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hp1 : skewedPairPValue 1 u = u + 1 / 2 := by
      dsimp only [skewedPairPValue]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h10),
        ite_eq_left_iff.mpr (fun h ↦ absurd hu_half h)]
    rw [hp1] at hub
    linarith
  · ext u; simp only [mem_empty_iff_false, iff_false, mem_Ioo]
    rintro ⟨⟨hu0, _⟩, _, hua', h1b, _⟩
    have hua : u < a := by
      have h' : u < a' := by simpa [skewedPairPValue] using hua'
      exact h'.trans_le ha'_le
    have hu_half : u < 1 / 2 := hua.trans (by linarith)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hp1 : skewedPairPValue 1 u = u + 1 / 2 := by
      dsimp only [skewedPairPValue]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h10),
        ite_eq_left_iff.mpr (fun h ↦ absurd hu_half h)]
    rw [hp1] at h1b
    linarith

private lemma measureReal_eq_zero_of_inter_Ioo_empty {s : Set ℝ} (hs : s ∩ Ioo 0 1 = ∅) :
    unitUniformMeasure.real s = 0 := by
  rw [unitUniformMeasure_eq_Ioo, measureReal_def, Measure.restrict_apply' measurableSet_Ioo,
    hs, measure_empty, ENNReal.toReal_zero]

/-! ### 2. Disproof of Ordered-Pair-Only (D1) and (D2) (`ArkivCCT.tex:116–129, 162–176`) -/

/-- **Counterexample to ordered-pair-only Condition (D1)** (`ArkivCCT.tex:116–129`):
with `m = 2`, equal weights `ω = uniformCctWeights 2`, and `p = skewedPairPValue` on
`unitUniformMeasure`, both `i < j` tail probabilities vanish identically for large `t` (with
`δ_t = t^{-1/2}`), yet `P(CCT > t) / stdCauchyTail t = 1 / 2` for all `t > 0`, refuting
Theorem 1 when (D1) is restricted to `1 ≤ i < j ≤ m`. -/
theorem condD1_lt_only_not_sufficient_for_theorem1 :
    ∃ (m : ℕ) (ω : Fin m → ℝ) (p : Fin m → ℝ → ℝ),
      IsPosCctWeights ω ∧
      (∀ i : Fin m, HasLaw (p i) unitUniformMeasure unitUniformMeasure) ∧
      (∃ δ : ℝ → ℝ, (∀ᶠ t in atTop, 0 < δ t) ∧ Tendsto δ atTop (𝓝 0) ∧
        Tendsto (fun t ↦ δ t * t) atTop atTop ∧
        ∀ ⦃i j : Fin m⦄, i < j →
          (fun t : ℝ ↦ unitUniformMeasure.real {x | 0 < p i x ∧ p i x < (ω i / π) * (m / t) ∧
            0 < p j x ∧ p j x < (ω j / π) * (m / (δ t * t))}) =o[atTop] (fun t : ℝ ↦ 1 / t) ∧
          (fun t : ℝ ↦ unitUniformMeasure.real {x | 0 < p i x ∧
            p i x < (ω i / π) * (m / ((1 + δ t) * t)) ∧
            1 - (ω j / π) * (m / (δ t * t)) < p j x ∧ p j x < 1}) =o[atTop]
              (fun t : ℝ ↦ 1 / t)) ∧
      ¬ HasStdCauchyTailApprox
          (fun t ↦ unitUniformMeasure.real {x | t < cctRandomVar ω p x}) := by
  refine ⟨2, uniformCctWeights 2, skewedPairPValue, isPosCctWeights_uniformCctWeights 2,
    hasLaw_skewedPairPValue, ?_, not_hasStdCauchyTailApprox_skewedPairPValue⟩
  let δ : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ))
  have hδ_pos : ∀ᶠ t in atTop, 0 < δ t :=
    (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ Real.rpow_pos_of_pos ht _
  have hδ_zero : Tendsto δ atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
  have hδt : Tendsto (fun t ↦ δ t * t) atTop atTop := by
    refine (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hmul : t ^ (-(1 / 2 : ℝ)) * t = t ^ (-(1 / 2 : ℝ)) * t ^ (1 : ℝ) := by
      rw [Real.rpow_one]
    dsimp only [δ]
    rw [hmul, ← Real.rpow_add ht]
    norm_num
  refine ⟨δ, hδ_pos, hδ_zero, hδt, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  have hev : ∀ᶠ t : ℝ in atTop,
      unitUniformMeasure.real {x | 0 < skewedPairPValue 0 x ∧
        skewedPairPValue 0 x < (uniformCctWeights 2 0 / π) * ((2 : ℕ) / t) ∧
        0 < skewedPairPValue 1 x ∧
        skewedPairPValue 1 x < (uniformCctWeights 2 1 / π) * ((2 : ℕ) / (δ t * t))} = 0 ∧
      unitUniformMeasure.real {x | 0 < skewedPairPValue 0 x ∧
        skewedPairPValue 0 x < (uniformCctWeights 2 0 / π) * ((2 : ℕ) / ((1 + δ t) * t)) ∧
        1 - (uniformCctWeights 2 1 / π) * ((2 : ℕ) / (δ t * t)) < skewedPairPValue 1 x ∧
        skewedPairPValue 1 x < 1} = 0 := by
    have hδt_big : ∀ᶠ t : ℝ in atTop, 4 < δ t * t := hδt.eventually (eventually_gt_atTop 4)
    filter_upwards [eventually_gt_atTop (4 : ℝ), hδ_pos, hδt_big] with t ht hδ hδt4
    have ha_eq : (uniformCctWeights 2 0 / π) * ((2 : ℕ) / t) = 1 / (π * t) := by
      simp [uniformCctWeights_apply]; field_simp [pi_ne_zero, ht.ne']
    have hb_eq : (uniformCctWeights 2 1 / π) * ((2 : ℕ) / (δ t * t)) = 1 / (π * (δ t * t)) := by
      simp [uniformCctWeights_apply]; field_simp [pi_ne_zero, hδ.ne', ht.ne']
    have ha'_eq : (uniformCctWeights 2 0 / π) * ((2 : ℕ) / ((1 + δ t) * t)) =
        1 / (π * ((1 + δ t) * t)) := by
      simp [uniformCctWeights_apply]
      field_simp [pi_ne_zero, ht.ne', (show 1 + δ t ≠ 0 by linarith)]
    have hpi1 : (1 : ℝ) < π := by linarith [Real.two_le_pi]
    have ha_lt : 1 / (π * t) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; nlinarith
    have hb_lt : 1 / (π * (δ t * t)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; nlinarith
    have ha'_le : 1 / (π * ((1 + δ t) * t)) ≤ 1 / (π * t) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left (by nlinarith) pi_pos.le)
    obtain ⟨he1, he2⟩ := skewedPair_lt_events_empty ha_lt hb_lt ha'_le
    rw [ha_eq, hb_eq, ha'_eq]
    refine ⟨measureReal_eq_zero_of_inter_Ioo_empty ?_, measureReal_eq_zero_of_inter_Ioo_empty ?_⟩
    · convert he1 using 1; ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]; tauto
    · convert he2 using 1; ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]; tauto
  refine ⟨(Asymptotics.isLittleO_zero (fun t : ℝ ↦ 1 / t) atTop).congr'
      (hev.mono fun t h ↦ h.1.symm) EventuallyEq.rfl,
    (Asymptotics.isLittleO_zero (fun t : ℝ ↦ 1 / t) atTop).congr'
      (hev.mono fun t h ↦ h.2.symm) EventuallyEq.rfl⟩

/-- **Counterexample to ordered-pair-only Condition (D2)** (`ArkivCCT.tex:162–176`):
for `γ = 1 / 2`, `m(t) = max 2 ⌊t^{1/4}⌋₊ = O(t^{γ/2})`, weights `ω_t = ![1/2, 1/2, 0, ...]`, and
$p$-values `(p₀, p₁, p₁, ...)` from `skewedPairPValue` on `unitUniformMeasure`, the ordered-pair
(`i < j`) suprema in (D2) vanish identically for large `t` (since `i = 0, j = 1` matches the `(D1)`
empty-intersection mechanism and `ω_{t,j} = 0` for `j ≥ 2`), yet `CCT(ω_t, p_t)` fails
`HasStdCauchyTailApprox`. -/
theorem condD2_lt_only_not_sufficient_for_theorem2 :
    let γ : ℝ := 1 / 2
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊
    let ω : ∀ t, Fin (m t) → ℝ := fun _ j ↦ if (j : ℕ) < 2 then 1 / 2 else 0
    let p : ∀ t, Fin (m t) → ℝ → ℝ := fun _ j ↦
      if (j : ℕ) = 0 then skewedPairPValue 0 else skewedPairPValue 1
    (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)) ∧
      (∀ᶠ t in atTop, IsCctWeights (ω t)) ∧
      (∀ t (i : Fin (m t)), HasLaw (p t i) unitUniformMeasure unitUniformMeasure) ∧
      (∃ δ : ℝ → ℝ, (∀ᶠ t in atTop, 0 < δ t) ∧ Tendsto δ atTop (𝓝 0) ∧
        Tendsto (fun t ↦ δ t * t) atTop atTop ∧
        (fun t : ℝ ↦ sSup (Set.range fun q : {q : Fin (m t) × Fin (m t) // q.1 < q.2} ↦
          unitUniformMeasure.real {x | 0 < p t q.1.1 x ∧
            p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / t) ∧
            0 < p t q.1.2 x ∧
            p t q.1.2 x < (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t))}))
          =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ)) ∧
        (fun t : ℝ ↦ sSup (Set.range fun q : {q : Fin (m t) × Fin (m t) // q.1 < q.2} ↦
          unitUniformMeasure.real {x | 0 < p t q.1.1 x ∧
            p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / ((1 + δ t) * t)) ∧
            1 - (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t)) < p t q.1.2 x ∧
            p t q.1.2 x < 1}))
          =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ))) ∧
      ¬ HasStdCauchyTailApprox
          (fun t ↦ unitUniformMeasure.real {x | t < cctRandomVar (ω t) (p t) x}) := by
  intro γ m ω p
  have hm_bigO : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop (16 : ℝ)] with t ht16
    have ht0 : 0 < t := by linarith
    have h4 : (2 : ℝ) ≤ t ^ (1 / 4 : ℝ) := by
      have h16 : (2 : ℝ) ^ (4 : ℝ) ≤ t := by norm_num; linarith
      have hr := Real.rpow_le_rpow (by positivity) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_mul (by norm_num), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
        Real.rpow_one] at hr
    have hfl : 2 ≤ ⌊t ^ (1 / 4 : ℝ)⌋₊ := Nat.le_floor h4
    have hm_eq : m t = ⌊t ^ (1 / 4 : ℝ)⌋₊ := max_eq_right hfl
    have hg : γ / 2 = (1 / 4 : ℝ) := by norm_num [γ]
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), hm_eq, hg]
    exact Nat.floor_le (Real.rpow_nonneg ht0.le _)
  have hω_valid : ∀ t, IsCctWeights (ω t) := fun t ↦ by
    refine ⟨fun j ↦ by dsimp only [ω]; split_ifs <;> norm_num, ?_⟩
    have hm2 : 2 ≤ m t := le_max_left _ _
    let i0 : Fin (m t) := ⟨0, by omega⟩
    let i1 : Fin (m t) := ⟨1, by omega⟩
    let s2 : Finset (Fin (m t)) := {i0, i1}
    have hne01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have h_univ : ∑ j : Fin (m t), ω t j = ∑ j ∈ s2, ω t j := by
      refine (Finset.sum_subset (Finset.subset_univ s2) fun j _ hj ↦ ?_).symm
      dsimp only [s2, i0, i1] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hj
      have hj2 : ¬((j : ℕ) < 2) := by omega
      dsimp only [ω]
      exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hj2
    rw [h_univ, Finset.sum_insert (Finset.notMem_singleton.mpr hne01), Finset.sum_singleton]
    have h0 : ω t i0 = 1 / 2 := by dsimp only [ω, i0]; norm_num
    have h1 : ω t i1 = 1 / 2 := by dsimp only [ω, i1]; norm_num
    rw [h0, h1]; norm_num
  have hp_law : ∀ t (i : Fin (m t)), HasLaw (p t i) unitUniformMeasure unitUniformMeasure := by
    intro t i
    dsimp only [p]
    split_ifs
    · exact hasLaw_skewedPairPValue 0
    · exact hasLaw_skewedPairPValue 1
  have h_cct_eq : ∀ t u : ℝ, cctRandomVar (ω t) (p t) u =
      cctRandomVar (uniformCctWeights 2) skewedPairPValue u := by
    intro t u
    have hm2 : 2 ≤ m t := le_max_left _ _
    let i0 : Fin (m t) := ⟨0, by omega⟩
    let i1 : Fin (m t) := ⟨1, by omega⟩
    let s2 : Finset (Fin (m t)) := {i0, i1}
    have hne01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have h_sum : ∑ j : Fin (m t), ω t j * cauchyTransform (p t j u) =
        ∑ j ∈ s2, ω t j * cauchyTransform (p t j u) := by
      refine (Finset.sum_subset (Finset.subset_univ s2) fun j _ hj ↦ ?_).symm
      dsimp only [s2, i0, i1] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hj
      have hj2 : ¬((j : ℕ) < 2) := by omega
      have hj0 : ω t j = 0 := by
        dsimp only [ω]; exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hj2
      simp [hj0]
    rw [cctRandomVar_apply, h_sum, Finset.sum_insert (Finset.notMem_singleton.mpr hne01),
      Finset.sum_singleton, cctRandomVar_apply, Fin.sum_univ_two]
    have hω0 : ω t i0 = 1 / 2 := by dsimp only [ω, i0]; norm_num
    have hω1 : ω t i1 = 1 / 2 := by dsimp only [ω, i1]; norm_num
    have hp0 : p t i0 = skewedPairPValue 0 := by dsimp only [p, i0]; norm_num
    have hp1 : p t i1 = skewedPairPValue 1 := by dsimp only [p, i1]; norm_num
    rw [hω0, hω1, hp0, hp1]
    simp [uniformCctWeights_apply]
  refine ⟨hm_bigO, Eventually.of_forall hω_valid, hp_law, ?_, ?_⟩
  · let δ : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ))
    have hδ_pos : ∀ᶠ t in atTop, 0 < δ t :=
      (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ Real.rpow_pos_of_pos ht _
    have hδ_zero : Tendsto δ atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
    have hδt : Tendsto (fun t ↦ δ t * t) atTop atTop := by
      refine (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hmul : t ^ (-(1 / 2 : ℝ)) * t = t ^ (-(1 / 2 : ℝ)) * t ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      dsimp only [δ]
      rw [hmul, ← Real.rpow_add ht]; norm_num
    have h_ratio0 : Tendsto (fun t : ℝ ↦ (m t : ℝ) / (δ t * t)) atTop (𝓝 0) := by
      have h_pow : (fun t : ℝ ↦ (m t : ℝ) / (δ t * t)) =O[atTop]
          (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ))) := by
        have hinv : (fun t : ℝ ↦ (δ t * t)⁻¹) =ᶠ[atTop] (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have heq : δ t * t = t ^ (1 / 2 : ℝ) := by
            have hmul : t ^ (-(1 / 2 : ℝ)) * t = t ^ (-(1 / 2 : ℝ)) * t ^ (1 : ℝ) := by
              rw [Real.rpow_one]
            dsimp only [δ]; rw [hmul, ← Real.rpow_add ht]; norm_num
          rw [heq, Real.rpow_neg ht.le]
        have h1 := hm_bigO.mul ((Asymptotics.isBigO_refl _ atTop).congr' EventuallyEq.rfl hinv)
        refine h1.congr' (Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _) ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hg : γ / 2 = (1 / 4 : ℝ) := by norm_num [γ]
        rw [hg, ← Real.rpow_add ht]; norm_num
      exact h_pow.trans_tendsto (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4))
    have hev_zero : ∀ᶠ t : ℝ in atTop,
        (sSup (Set.range fun q : {q : Fin (m t) × Fin (m t) // q.1 < q.2} ↦
          unitUniformMeasure.real {x | 0 < p t q.1.1 x ∧
            p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / t) ∧
            0 < p t q.1.2 x ∧
            p t q.1.2 x < (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t))}) = 0) ∧
        (sSup (Set.range fun q : {q : Fin (m t) × Fin (m t) // q.1 < q.2} ↦
          unitUniformMeasure.real {x | 0 < p t q.1.1 x ∧
            p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / ((1 + δ t) * t)) ∧
            1 - (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t)) < p t q.1.2 x ∧
            p t q.1.2 x < 1}) = 0) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ), hδ_pos,
        hδ_zero.eventually (Iic_mem_nhds zero_lt_one),
        h_ratio0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with
        t ht1 hδ hδ1 hr_lt
      have ht : 0 < t := zero_lt_one.trans ht1
      have hm2 : 2 ≤ m t := le_max_left _ _
      have hm_pos : (0 : ℝ) < m t := by positivity
      have hpi : (1 : ℝ) ≤ π := by linarith [Real.two_le_pi]
      have hdiv : (1 / 2 : ℝ) / π ≤ 1 := by rw [div_le_iff₀ pi_pos]; nlinarith
      have h1 : (m t : ℝ) / t ≤ (m t : ℝ) / (δ t * t) :=
        div_le_div_of_nonneg_left hm_pos.le (mul_pos hδ ht) (mul_le_of_le_one_left ht.le hδ1)
      have hb_lt : (1 / 2 / π) * ((m t : ℝ) / (δ t * t)) < 1 / 4 :=
        calc (1 / 2 / π) * ((m t : ℝ) / (δ t * t))
            ≤ 1 * ((m t : ℝ) / (δ t * t)) := mul_le_mul_of_nonneg_right hdiv (by positivity)
          _ < 1 / 4 := by linarith
      have ha_lt : (1 / 2 / π) * ((m t : ℝ) / t) < 1 / 4 :=
        (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_lt hb_lt
      have ha'_le : (1 / 2 / π) * ((m t : ℝ) / ((1 + δ t) * t)) ≤
          (1 / 2 / π) * ((m t : ℝ) / t) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hm_pos.le ht (by nlinarith))
          (by positivity)
      obtain ⟨he1, he2⟩ := skewedPair_lt_events_empty ha_lt hb_lt ha'_le
      have hne_q : Nonempty {q : Fin (m t) × Fin (m t) // q.1 < q.2} :=
        ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩⟩
      have hpair1 : ∀ q : {q : Fin (m t) × Fin (m t) // q.1 < q.2},
          unitUniformMeasure.real {x | 0 < p t q.1.1 x ∧
            p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / t) ∧
            0 < p t q.1.2 x ∧
            p t q.1.2 x < (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t))} = 0 := by
        rintro ⟨⟨i, j⟩, hij⟩
        have hij_nat : (i : ℕ) < (j : ℕ) := hij
        by_cases hj2 : 2 ≤ (j : ℕ)
        · have hωj : ω t j = 0 := by
            dsimp only [ω]; exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by omega)
          have h_empty : {x : ℝ | 0 < p t i x ∧
              p t i x < (ω t i / π) * ((m t : ℝ) / t) ∧
              0 < p t j x ∧ p t j x < (ω t j / π) * ((m t : ℝ) / (δ t * t))} = ∅ := by
            ext x
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, hωj, zero_div, zero_mul]
            rintro ⟨_, _, h0, hlt⟩; linarith
          rw [h_empty, measureReal_empty]
        · have hi0 : (i : ℕ) = 0 := by omega
          have hωi : ω t i = 1 / 2 := by
            dsimp only [ω]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
          have hωj : ω t j = 1 / 2 := by
            dsimp only [ω]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
          have hpi : p t i = skewedPairPValue 0 := by
            dsimp only [p]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi0 h
          have hpj : p t j = skewedPairPValue 1 := by
            dsimp only [p]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
          rw [hωi, hωj, hpi, hpj]
          refine measureReal_eq_zero_of_inter_Ioo_empty ?_
          convert he1 using 1; ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]; tauto
      have hpair2 : ∀ q : {q : Fin (m t) × Fin (m t) // q.1 < q.2},
          unitUniformMeasure.real {x | 0 < p t q.1.1 x ∧
            p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / ((1 + δ t) * t)) ∧
            1 - (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t)) < p t q.1.2 x ∧
            p t q.1.2 x < 1} = 0 := by
        rintro ⟨⟨i, j⟩, hij⟩
        have hij_nat : (i : ℕ) < (j : ℕ) := hij
        by_cases hj2 : 2 ≤ (j : ℕ)
        · have hωj : ω t j = 0 := by
            dsimp only [ω]; exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by omega)
          have h_empty : {x : ℝ | 0 < p t i x ∧
              p t i x < (ω t i / π) * ((m t : ℝ) / ((1 + δ t) * t)) ∧
              1 - (ω t j / π) * ((m t : ℝ) / (δ t * t)) < p t j x ∧ p t j x < 1} = ∅ := by
            ext x
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, hωj, zero_div, zero_mul,
              sub_zero]
            rintro ⟨_, _, h1, hlt⟩; linarith
          rw [h_empty, measureReal_empty]
        · have hi0 : (i : ℕ) = 0 := by omega
          have hωi : ω t i = 1 / 2 := by
            dsimp only [ω]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
          have hωj : ω t j = 1 / 2 := by
            dsimp only [ω]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
          have hpi : p t i = skewedPairPValue 0 := by
            dsimp only [p]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi0 h
          have hpj : p t j = skewedPairPValue 1 := by
            dsimp only [p]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
          rw [hωi, hωj, hpi, hpj]
          refine measureReal_eq_zero_of_inter_Ioo_empty ?_
          convert he2 using 1; ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]; tauto
      have hr1 : Set.range (fun q : {q : Fin (m t) × Fin (m t) // q.1 < q.2} ↦
          unitUniformMeasure.real {x | 0 < p t q.1.1 x ∧
            p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / t) ∧
            0 < p t q.1.2 x ∧
            p t q.1.2 x < (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t))}) = {0} := by
        ext r; simp only [mem_range, mem_singleton_iff]
        constructor
        · rintro ⟨q, rfl⟩; exact hpair1 q
        · rintro rfl; exact ⟨hne_q.some, hpair1 hne_q.some⟩
      have hr2 : Set.range (fun q : {q : Fin (m t) × Fin (m t) // q.1 < q.2} ↦
          unitUniformMeasure.real {x | 0 < p t q.1.1 x ∧
            p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / ((1 + δ t) * t)) ∧
            1 - (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t)) < p t q.1.2 x ∧
            p t q.1.2 x < 1}) = {0} := by
        ext r; simp only [mem_range, mem_singleton_iff]
        constructor
        · rintro ⟨q, rfl⟩; exact hpair2 q
        · rintro rfl; exact ⟨hne_q.some, hpair2 hne_q.some⟩
      rw [hr1, hr2, csSup_singleton]
      exact ⟨rfl, rfl⟩
    refine ⟨δ, hδ_pos, hδ_zero, hδt,
      (Asymptotics.isLittleO_zero _ atTop).congr' (hev_zero.mono fun t h ↦ h.1.symm)
        EventuallyEq.rfl,
      (Asymptotics.isLittleO_zero _ atTop).congr' (hev_zero.mono fun t h ↦ h.2.symm)
        EventuallyEq.rfl⟩
  · intro h_approx
    apply not_hasStdCauchyTailApprox_skewedPairPValue
    refine (hasStdCauchyTailApprox_iff.mp h_approx).congr' ?_
    filter_upwards with t
    congr 1
    exact congrArg unitUniformMeasure.real
      (Set.ext fun u ↦ by rw [mem_ofPred_eq, mem_ofPred_eq, h_cct_eq])

end Papers.arxiv_2107_06040
