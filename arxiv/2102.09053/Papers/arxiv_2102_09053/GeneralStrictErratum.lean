module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: X. Jessie Jeng, "Estimating The Proportion
   of Signal Variables Under Arbitrary Covariance Dependence", arXiv:2102.09053 (v1),
   https://arxiv.org/abs/2102.09053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09053.Defs
public import Papers.arxiv_2102_09053.ErrataCoupling

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Strict-Inequality Counterexample Without Antitone `δ` (`Theorem 1`, `arXiv:2102.09053v1`)

Formalizes the counterexample (using only standard Lean axioms) showing that the strict
inequality `< π` in `Theorem 1` Part 1 (`thm:general_MR`) fails when `δ` is not antitone on
`(0, ∞)`, even when `IsSignalMixtureModel`, `0 < π < 1`, `δ > 0`, and both Properties (a) and (b)
hold with `α = 1 / 2`.

## Main declarations

* `Papers.arxiv_2102_09053.erratum_generalMR_strict_without_antitone`

## Source correspondence

* `Proportion.tex` (`arXiv:2102.09053v1`, Section 2.1,
  `thm:general_MR`, lines 193–203, and Appendix proof at lines 620–628).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_09053

private def swapHalf (u : ℝ) : ℝ := if u < 1 / 2 then u + 1 / 2 else u - 1 / 2

private lemma measurable_swapHalf : Measurable swapHalf :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.add measurable_const) (measurable_id.sub measurable_const)

private lemma map_swapHalf_μU : μU.map swapHalf = μU := by
  have := isProbabilityMeasure_μU
  have : IsProbabilityMeasure (μU.map swapHalf) :=
    ⟨by rw [Measure.map_apply measurable_swapHalf .univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  have hL : (μU.map swapHalf).real (Set.Iic x) = μU.real (swapHalf ⁻¹' Set.Iic x) := by
    rw [Measure.real, Measure.map_apply measurable_swapHalf measurableSet_Iic, ← Measure.real]
  rw [cdf_eq_real, cdf_eq_real, hL]
  rcases le_or_gt x 0 with hx0 | hx0
  · have hsub : swapHalf ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 ⊆ {(1 / 2 : ℝ)} := by
      intro u ⟨hu, h0, _⟩
      simp only [mem_preimage, mem_Iic, swapHalf] at hu
      split_ifs at hu with h
      · linarith
      · exact mem_singleton_iff.mpr (by linarith)
    have h0 : μU.real (swapHalf ⁻¹' Set.Iic x) = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      calc μU.real (swapHalf ⁻¹' Set.Iic x)
          = (volume (swapHalf ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1)).toReal := by
              rw [Measure.real, μU_def,
                Measure.restrict_apply (measurable_swapHalf measurableSet_Iic)]
        _ ≤ (volume ({(1 / 2 : ℝ)} : Set ℝ)).toReal :=
              ENNReal.toReal_mono (by simp) (measure_mono hsub)
        _ = 0 := by simp
    rw [h0, μU_real_Iic_of_nonpos hx0]
  · rcases le_or_gt 1 x with hx1 | hx1
    · have hsub : Set.Ioo (0 : ℝ) 1 ⊆ swapHalf ⁻¹' Set.Iic x := fun u hu ↦ by
        simp only [mem_preimage, mem_Iic, swapHalf]
        split_ifs <;> linarith [hu.1, hu.2]
      have h1 : μU.real (swapHalf ⁻¹' Set.Iic x) = 1 := by
        rw [Measure.real, μU_def, Measure.restrict_apply (measurable_swapHalf measurableSet_Iic),
          Set.inter_eq_right.mpr hsub, Real.volume_Ioo]
        norm_num
      rw [h1, μU_real_Iic_of_one_le hx1]
    · rw [μU_real_Iic_eq ⟨hx0.le, hx1.le⟩]
      rcases lt_or_ge x (1 / 2) with hx12 | hx12
      · have heq : swapHalf ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Icc (1 / 2) (x + 1 / 2) := by
          ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Icc, swapHalf]
          constructor
          · rintro ⟨hu, _, _⟩
            split_ifs at hu with h
            · linarith
            · exact ⟨not_lt.mp h, by linarith⟩
          · rintro ⟨hlo, hhi⟩
            refine ⟨?_, by linarith, by linarith⟩
            simp only [not_lt.mpr hlo, ↓reduceIte]; linarith
        rw [Measure.real, μU_def, Measure.restrict_apply (measurable_swapHalf measurableSet_Iic),
          heq, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        ring
      · have heq : swapHalf ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 =
            Set.Ioc 0 (x - 1 / 2) ∪ Set.Ico (1 / 2) 1 := by
          ext u
          simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_union, mem_Ioc, mem_Ico,
            swapHalf]
          constructor
          · rintro ⟨hu, h0, h1⟩
            split_ifs at hu with h
            · left; exact ⟨h0, by linarith⟩
            · right; exact ⟨not_lt.mp h, h1⟩
          · rintro (⟨h0, _⟩ | ⟨hlo, h1⟩)
            · refine ⟨?_, h0, by linarith⟩
              simp only [show u < 1 / 2 by linarith, ↓reduceIte]; linarith
            · refine ⟨?_, by linarith, h1⟩
              simp only [not_lt.mpr hlo, ↓reduceIte]; linarith
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) (x - 1 / 2)) (Set.Ico (1 / 2) 1) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
        rw [Measure.real, μU_def, Measure.restrict_apply (measurable_swapHalf measurableSet_Iic),
          heq, measure_union hdisj measurableSet_Ico, Real.volume_Ioc, Real.volume_Ico,
          ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal (by linarith),
          ENNReal.toReal_ofReal (by norm_num)]
        ring

private lemma stdGaussianSurvInv_half : stdGaussianSurvInv (1 / 2) = 0 := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  exact le_antisymm
    ((stdGaussianSurvInv_le_iff hmem).mpr (by rw [stdGaussianSurv_zero]))
    ((le_stdGaussianSurvInv_iff hmem).mpr (by rw [stdGaussianSurv_zero]))

private lemma stdGaussianSurv_abs_stdNormQuantile {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    stdGaussianSurv |stdNormQuantile v| = min v (1 - v) := by
  have h1v : 1 - v ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rw [stdNormQuantile_eq hv]
  rcases le_total v (1 / 2) with hv12 | hv12
  · have hle : stdGaussianSurvInv (1 - v) ≤ 0 := by
      rw [← stdGaussianSurvInv_half]
      exact strictAntiOn_stdGaussianSurvInv.antitoneOn (by norm_num) h1v (by linarith)
    rw [abs_of_nonpos hle, stdGaussianSurv_neg, stdGaussianSurv_stdGaussianSurvInv h1v,
      min_eq_left (by linarith)]
    ring
  · have hge : 0 ≤ stdGaussianSurvInv (1 - v) := by
      rw [← stdGaussianSurvInv_half]
      exact strictAntiOn_stdGaussianSurvInv.antitoneOn h1v (by norm_num) (by linarith)
    rw [abs_of_nonneg hge, stdGaussianSurv_stdGaussianSurvInv h1v, min_eq_right (by linarith)]

private lemma μU_real_Ioo_disj4 {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ} (h0 : 0 ≤ a₁) (h1 : a₁ ≤ b₁)
    (h2 : b₁ ≤ a₂) (h3 : a₂ ≤ b₂) (h4 : b₂ ≤ a₃) (h5 : a₃ ≤ b₃) (h6 : b₃ ≤ a₄)
    (h7 : a₄ ≤ b₄) (h8 : b₄ ≤ 1) :
    μU.real (Set.Ioo a₁ b₁ ∪ Set.Ioo a₂ b₂ ∪ Set.Ioo a₃ b₃ ∪ Set.Ioo a₄ b₄) =
      (b₁ - a₁) + (b₂ - a₂) + (b₃ - a₃) + (b₄ - a₄) := by
  have := isProbabilityMeasure_μU
  have htop : ∀ s : Set ℝ, μU s ≠ ⊤ := fun s ↦ measure_ne_top μU s
  have hd12 : Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) :=
    Set.disjoint_left.mpr fun _ hA hB ↦ by linarith [hA.2, hB.1]
  have hd123 : Disjoint (Set.Ioo a₁ b₁ ∪ Set.Ioo a₂ b₂) (Set.Ioo a₃ b₃) :=
    Set.disjoint_left.mpr fun _ hA hB ↦ by
      rcases hA with hA | hA <;> linarith [hA.2, hB.1]
  have hd1234 : Disjoint (Set.Ioo a₁ b₁ ∪ Set.Ioo a₂ b₂ ∪ Set.Ioo a₃ b₃) (Set.Ioo a₄ b₄) :=
    Set.disjoint_left.mpr fun _ hA hB ↦ by
      rcases hA with (hA | hA) | hA <;> linarith [hA.2, hB.1]
  rw [measureReal_union hd1234 measurableSet_Ioo (htop _) (htop _),
    measureReal_union hd123 measurableSet_Ioo (htop _) (htop _),
    measureReal_union hd12 measurableSet_Ioo (htop _) (htop _),
    μU_real_Ioo h0 h1 (by linarith), μU_real_Ioo (by linarith) h3 (by linarith),
    μU_real_Ioo (by linarith) h5 (by linarith), μU_real_Ioo (by linarith) h7 h8]

/-- Counterexample showing strict `< π` in Theorem 1 Part 1 (`thm:general_MR`) fails when `δ`
is not antitone on `(0, ∞)`, even when `IsSignalMixtureModel`, `0 < π < 1`, `δ > 0`, and both
properties `(a)` and `(b)` hold with `α = 1 / 2`. -/
theorem erratum_generalMR_strict_without_antitone :
    let p : ℕ := 4
    let I₁ : Finset (Fin p) := {2, 3}
    let t₀ : ℝ := stdGaussianSurvInv (1 / 4)
    let δ : ℝ → ℝ := fun t ↦ if t = t₀ then 1 else min |t - t₀| 1
    let G : Measure ℝ := Measure.dirac (t₀ + 1)
    let c₀ : ℝ := 8
    let c : ℝ := 9
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z W : Ω → Fin p → ℝ),
      IsProbabilityMeasure P ∧ I₁.Nonempty ∧ (I₁ᶜ : Finset (Fin p)).Nonempty ∧
      IsSignalMixtureModel P Z W I₁ G ∧
      (∀ t > 0, 0 < δ t) ∧ 0 < signalProp p I₁ ∧ signalProp p I₁ < 1 ∧ 0 ≤ c₀ ∧
      (((I₁ᶜ : Finset (Fin p)).card : ℝ) * c₀ < (p : ℝ) * c) ∧
      P.real {ω | ENNReal.ofReal c₀ < nullStat (fun i ↦ W ω (subsetEnum (I₁ᶜ) i)) δ} < 1 / 2 ∧
      P.real {ω | ENNReal.ofReal c < nullStat (W ω) δ} < 1 / 2 ∧
      P.real {ω | hatPiDelta (Z ω) δ c < signalProp p I₁} < 1 - 1 / 2 := by
  intro p I₁ t₀ δ G c₀ c
  let W : ℝ → Fin p → ℝ := fun u j ↦ stdNormQuantile (if j.1 % 2 = 0 then u else swapHalf u)
  let Z : ℝ → Fin p → ℝ := fun u j ↦ if j ∈ I₁ then t₀ + 1 else W u j
  have ht₀_pos : 0 < t₀ := by
    rw [← stdGaussianSurvInv_half]
    exact strictAntiOn_stdGaussianSurvInv (by norm_num) (by norm_num) (by norm_num)
  have hG_law : HasLaw (fun _ : ℝ ↦ t₀ + 1) G μU :=
    ⟨measurable_const.aemeasurable, by simp [G, (isProbabilityMeasure_μU).measure_univ]⟩
  have hW_meas : ∀ j : Fin p, Measurable (fun u ↦ W u j) := fun j ↦ by
    by_cases hj : j.1 % 2 = 0
    · simpa [W, hj] using measurable_stdNormQuantile
    · rw [show (fun u ↦ W u j) = stdNormQuantile ∘ swapHalf from
        funext fun u ↦ by simp [W, hj]]
      exact measurable_stdNormQuantile.comp measurable_swapHalf
  have hW_law : ∀ j : Fin p, HasLaw (fun u ↦ W u j) (gaussianReal 0 1) μU := fun j ↦ by
    by_cases hj : j.1 % 2 = 0
    · exact ⟨(hW_meas j).aemeasurable, by simpa [W, hj] using map_stdNormQuantile_μU⟩
    · refine ⟨(hW_meas j).aemeasurable, ?_⟩
      simp only [W, hj, ↓reduceIte]
      rw [← Function.comp_def stdNormQuantile swapHalf,
        ← Measure.map_map measurable_stdNormQuantile measurable_swapHalf,
        map_swapHalf_μU, map_stdNormQuantile_μU]
  have h_empW : ∀ u t,
      empTailProp (fun i ↦ W u (subsetEnum (I₁ᶜ) i)) t = empTailProp (W u) t := by
    intro u t
    have hcard : (I₁ᶜ : Finset (Fin p)).card = 2 := by decide
    have hI0_eq : (I₁ᶜ : Finset (Fin p)) = {0, 1} := by decide
    rw [empTailProp_def, empTailProp_def,
      sum_subsetEnum (I₁ᶜ) (fun j ↦ if t < |W u j| then (1 : ℝ) else 0),
      hcard, hI0_eq, Finset.sum_pair (by decide), Fin.sum_univ_four]
    have hW0 : W u 2 = W u 0 := by dsimp [W, p]; simp
    have hW1 : W u 3 = W u 1 := by dsimp [W, p]; simp
    rw [hW0, hW1]
    ring
  let E_good : Set ℝ := Set.Ioo (0 : ℝ) (3 / 16) ∪ Set.Ioo (5 / 16) (1 / 2) ∪
    Set.Ioo (1 / 2) (11 / 16) ∪ Set.Ioo (13 / 16) 1
  have hE_good_swap : ∀ {u : ℝ}, u ∈ E_good → swapHalf u ∈ E_good := by
    intro u hu
    rcases hu with ((h | h) | h) | h
    · left; right; dsimp [swapHalf]
      simp only [show u < 1 / 2 by linarith [h.2], ↓reduceIte]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · right; dsimp [swapHalf]
      simp only [h.2, ↓reduceIte]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · left; left; left; dsimp [swapHalf]
      simp only [not_lt.mpr h.1.le, ↓reduceIte]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · left; left; right; dsimp [swapHalf]
      simp only [not_lt.mpr (by linarith [h.1] : 1 / 2 ≤ u), ↓reduceIte]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hE_good_gap : ∀ {v : ℝ}, v ∈ E_good →
      v ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 / 8 : ℝ) < |t₀ - (|stdNormQuantile v|)| := by
    intro v hv
    have hv01 : v ∈ Set.Ioo (0 : ℝ) 1 := by
      rcases hv with ((h | h) | h) | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hsurv : stdGaussianSurv t₀ = 1 / 4 := stdGaussianSurv_stdGaussianSurvInv (by norm_num)
    have hmin_gap : (1 / 16 : ℝ) < |1 / 4 - min v (1 - v)| := by
      rcases hv with ((h | h) | h) | h
      · rw [min_eq_left (by linarith [h.2]), abs_of_pos (by linarith [h.2])]; linarith [h.2]
      · rw [min_eq_left (by linarith [h.2]), abs_of_neg (by linarith [h.1])]; linarith [h.1]
      · rw [min_eq_right (by linarith [h.1]), abs_of_neg (by linarith [h.2])]; linarith [h.2]
      · rw [min_eq_right (by linarith [h.1]), abs_of_pos (by linarith [h.1])]; linarith [h.1]
    have hlip := stdGaussianSurv_lipschitz t₀ |stdNormQuantile v|
    rw [hsurv, stdGaussianSurv_abs_stdNormQuantile hv01] at hlip
    exact ⟨hv01, by linarith⟩
  have h_emp_good : ∀ {u : ℝ}, u ∈ E_good → ∀ {t : ℝ}, |t - t₀| < 1 / 8 →
      empTailProp (W u) t = 1 / 2 := by
    intro u hu t ht
    have hside : ∀ {v : ℝ}, v ∈ E_good → (t < |stdNormQuantile v| ↔ min v (1 - v) < 1 / 4) := by
      intro v hv
      have hgv := hE_good_gap hv
      have hsplit : t < |stdNormQuantile v| ↔ t₀ < |stdNormQuantile v| := by
        constructor <;> intro h
        · by_contra! hle
          have h1 : |t₀ - (|stdNormQuantile v|)| = t₀ - |stdNormQuantile v| :=
            abs_of_nonneg (sub_nonneg.mpr hle)
          linarith [(abs_lt.mp ht).1, hgv.2]
        · have h1 : |t₀ - (|stdNormQuantile v|)| = |stdNormQuantile v| - t₀ :=
            (abs_of_neg (sub_neg.mpr h)).trans (neg_sub _ _)
          linarith [(abs_lt.mp ht).2, hgv.2]
      rw [hsplit, abs_gt_stdNormQuantile_iff hgv.1 (t := t₀),
        stdGaussianSurv_stdGaussianSurvInv (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1)]
      rcases hv with ((h | h) | h) | h
      · rw [min_eq_left (by linarith [h.2])]
        exact ⟨fun _ ↦ by linarith [h.2], fun _ ↦ Or.inl (by linarith [h.2])⟩
      · rw [min_eq_left (by linarith [h.2])]
        constructor
        · rintro (a | a) <;> linarith [h.1, h.2]
        · intro hm; linarith [h.1]
      · rw [min_eq_right (by linarith [h.1])]
        constructor
        · rintro (a | a) <;> linarith [h.1, h.2]
        · intro hm; linarith [h.2]
      · rw [min_eq_right (by linarith [h.1])]
        exact ⟨fun _ ↦ by linarith [h.1], fun _ ↦ Or.inr (by linarith [h.1])⟩
    have hcomp : (min u (1 - u) < 1 / 4) ↔ ¬ (min (swapHalf u) (1 - swapHalf u) < 1 / 4) := by
      rcases hu with ((h | h) | h) | h <;> dsimp [swapHalf]
      · simp only [show u < 1 / 2 by linarith [h.2], ↓reduceIte]
        rw [min_eq_left (by linarith [h.2]), min_eq_right (by linarith [h.1])]
        constructor <;> intro <;> linarith [h.1, h.2]
      · simp only [h.2, ↓reduceIte]
        rw [min_eq_left (by linarith [h.2]), min_eq_right (by linarith [h.1])]
        constructor <;> intro <;> linarith [h.1, h.2]
      · simp only [not_lt.mpr h.1.le, ↓reduceIte]
        rw [min_eq_right (by linarith [h.1]), min_eq_left (by linarith [h.2])]
        constructor <;> intro <;> linarith [h.1, h.2]
      · simp only [not_lt.mpr (by linarith [h.1] : 1 / 2 ≤ u), ↓reduceIte]
        rw [min_eq_right (by linarith [h.1]), min_eq_left (by linarith [h.2])]
        constructor <;> intro <;> linarith [h.1, h.2]
    rw [empTailProp_def, Fin.sum_univ_four]
    have hW0 : W u 0 = stdNormQuantile u := by simp [W, p]
    have hW1 : W u 1 = stdNormQuantile (swapHalf u) := by simp [W, p]
    have hW2 : W u 2 = stdNormQuantile u := by simp [W, p]
    have hW3 : W u 3 = stdNormQuantile (swapHalf u) := by simp [W, p]
    rw [hW0, hW1, hW2, hW3]
    by_cases hA : t < |stdNormQuantile u|
    · have hB : ¬ t < |stdNormQuantile (swapHalf u)| :=
        (hside (hE_good_swap hu)).not.mpr (hcomp.mp ((hside hu).mp hA))
      simp [hA, hB]; norm_num
    · have hB : t < |stdNormQuantile (swapHalf u)| :=
        (hside (hE_good_swap hu)).mpr (not_not.mp ((not_congr hcomp).mp ((hside hu).not.mp hA)))
      simp [hA, hB]; norm_num
  have h_null_good : ∀ u ∈ E_good, nullStat (W u) δ ≤ ENNReal.ofReal c₀ := fun u hu ↦ by
    rw [nullStat_le_ofReal_iff (by norm_num)]
    intro t ht
    by_cases hte : t = t₀
    · subst hte
      have hδ0 : δ t₀ = 1 := by simp [δ]
      rw [hδ0, div_one, h_emp_good hu (by simp), stdGaussianSurv_stdGaussianSurvInv (by norm_num)]
      norm_num
    · have hδt : δ t = min |t - t₀| 1 := by simp [δ, hte]
      have hpos : 0 < |t - t₀| := abs_sub_pos.mpr hte
      rw [hδt]
      rcases lt_or_ge |t - t₀| (1 / 8) with hlt | hge
      · have hmin : min |t - t₀| 1 = |t - t₀| := min_eq_left (by linarith)
        rw [hmin, h_emp_good hu hlt, show (1 / 2 : ℝ) = 2 * stdGaussianSurv t₀ by
          rw [stdGaussianSurv_stdGaussianSurvInv (by norm_num)]; norm_num]
        have hlip := stdGaussianSurv_lipschitz t₀ t
        rw [abs_sub_comm t₀ t] at hlip
        rw [show 2 * stdGaussianSurv t₀ - 2 * stdGaussianSurv t =
            2 * (stdGaussianSurv t₀ - stdGaussianSurv t) by ring, abs_mul, abs_of_pos two_pos]
        have hdiv1 : 2 * |stdGaussianSurv t₀ - stdGaussianSurv t| / |t - t₀| ≤ 1 :=
          (div_le_iff₀ hpos).mpr (by linarith)
        exact hdiv1.trans (by norm_num : (1 : ℝ) ≤ c₀)
      · have hmin : (1 / 8 : ℝ) ≤ min |t - t₀| 1 := le_min hge (by norm_num)
        have hsurv_le : 2 * stdGaussianSurv t ≤ 1 := by
          linarith [one_sub_two_mul_stdGaussianSurv_pos ht]
        have hnum : |empTailProp (W u) t - 2 * stdGaussianSurv t| ≤ 1 := abs_le.mpr
          ⟨by linarith [empTailProp_nonneg (W u) t],
           by linarith [empTailProp_le_one (W u) t, stdGaussianSurv_pos t]⟩
        exact (div_le_div₀ zero_le_one hnum (by norm_num) hmin).trans
          (by norm_num : (1 / (1 / 8) : ℝ) ≤ c₀)
  have hE_good_prob : μU.real E_goodᶜ < 1 / 2 := by
    have := isProbabilityMeasure_μU
    have hmeas : MeasurableSet E_good :=
      ((measurableSet_Ioo.union measurableSet_Ioo).union measurableSet_Ioo).union measurableSet_Ioo
    have h34 : μU.real E_good = 3 / 4 := by
      rw [μU_real_Ioo_disj4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    rw [probReal_compl_eq_one_sub hmeas, h34]; norm_num
  have hδ_pos : ∀ t > 0, 0 < δ t := fun t _ ↦ by
    dsimp [δ]; split_ifs with h
    · exact zero_lt_one
    · exact lt_min (abs_sub_pos.mpr h) zero_lt_one
  have : IsProbabilityMeasure μU := isProbabilityMeasure_μU
  refine ⟨ℝ, inferInstance, μU, Z, W, isProbabilityMeasure_μU, ⟨2, by decide⟩, ⟨0, by decide⟩,
    ?_, hδ_pos, by rw [signalProp_def]; norm_num [I₁], by rw [signalProp_def]; norm_num [I₁],
    by norm_num, by rw [show (I₁ᶜ : Finset (Fin 4)).card = 2 by decide]; norm_num [c₀, c],
    ?_, ?_, ?_⟩
  · refine (isSignalMixtureModel_def μU Z W I₁ G).mpr ⟨fun j ↦ ?_, hW_meas, hW_law,
      congrArg μU.map (funext fun u ↦ funext fun ⟨j, hj⟩ ↦ by
        simp only [Z, Finset.mem_compl.mp hj, ↓reduceIte]),
      fun j hj ↦ by simpa [Z, hj] using hG_law⟩
    by_cases hj : j ∈ I₁
    · simp [Z, hj]
    · simpa [Z, hj] using hW_meas j
  · have hsub : {ω : ℝ | ENNReal.ofReal c₀ < nullStat (fun i ↦ W ω (subsetEnum (I₁ᶜ) i)) δ} ⊆
        E_goodᶜ := fun u hu hgood ↦ by
      have hu' := h_null_good u hgood
      change ENNReal.ofReal c₀ < nullStat (fun i ↦ W u (subsetEnum (I₁ᶜ) i)) δ at hu
      rw [show nullStat (fun i ↦ W u (subsetEnum (I₁ᶜ) i)) δ = nullStat (W u) δ by
        simp_rw [nullStat_def, h_empW]] at hu
      exact not_le.mpr hu hu'
    exact (measureReal_mono hsub (measure_ne_top μU E_goodᶜ)).trans_lt hE_good_prob
  · have hsub : {ω : ℝ | ENNReal.ofReal c < nullStat (W ω) δ} ⊆ E_goodᶜ := fun u hu hgood ↦ by
      change ENNReal.ofReal c < nullStat (W u) δ at hu
      exact not_le.mpr hu ((h_null_good u hgood).trans (ENNReal.ofReal_le_ofReal (by norm_num)))
    exact (measureReal_mono hsub (measure_ne_top μU E_goodᶜ)).trans_lt hE_good_prob
  · let E₁ : Set ℝ := Set.Ioo (0 : ℝ) (1 / 4) ∪ Set.Ioo (1 / 4) (1 / 2) ∪
      Set.Ioo (1 / 2) (3 / 4) ∪ Set.Ioo (3 / 4) 1
    have hE₁_compl : μU.real E₁ᶜ = 0 := by
      have hmeas : MeasurableSet E₁ :=
        ((measurableSet_Ioo.union measurableSet_Ioo).union measurableSet_Ioo).union
          measurableSet_Ioo
      have h1 : μU.real E₁ = 1 := by
        rw [μU_real_Ioo_disj4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
      rw [probReal_compl_eq_one_sub hmeas, h1]; norm_num
    have hhat_ge : ∀ u ∈ E₁, signalProp p I₁ ≤ hatPiDelta (Z u) δ c := fun u hu ↦ by
      have hπ_eq : signalProp p I₁ = 1 / 2 := by rw [signalProp_def]; norm_num [I₁]
      rw [hπ_eq]
      have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := by
        rcases hu with ((h | h) | h) | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      have hsu01 : swapHalf u ∈ Set.Ioo (0 : ℝ) 1 := by
        rcases hu with ((h | h) | h) | h <;> dsimp [swapHalf]
        · simp only [show u < 1 / 2 by linarith [h.2], ↓reduceIte]
          exact ⟨by linarith [h.1], by linarith [h.2]⟩
        · simp only [h.2, ↓reduceIte]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
        · simp only [not_lt.mpr h.1.le, ↓reduceIte]
          exact ⟨by linarith [h.1], by linarith [h.2]⟩
        · simp only [not_lt.mpr (by linarith [h.1] : 1 / 2 ≤ u), ↓reduceIte]
          exact ⟨by linarith [h.1], by linarith [h.2]⟩
      have hne_u : |stdNormQuantile u| ≠ t₀ := fun h ↦ by
        have h0 := congrArg stdGaussianSurv h
        rw [stdGaussianSurv_abs_stdNormQuantile hu01,
          stdGaussianSurv_stdGaussianSurvInv (by norm_num)] at h0
        rcases hu with ((h1 | h1) | h1) | h1
        · rw [min_eq_left (by linarith [h1.2])] at h0; linarith [h1.2]
        · rw [min_eq_left (by linarith [h1.2])] at h0; linarith [h1.1]
        · rw [min_eq_right (by linarith [h1.1])] at h0; linarith [h1.2]
        · rw [min_eq_right (by linarith [h1.1])] at h0; linarith [h1.1]
      have hne_su : |stdNormQuantile (swapHalf u)| ≠ t₀ := fun h ↦ by
        have h0 := congrArg stdGaussianSurv h
        rw [stdGaussianSurv_abs_stdNormQuantile hsu01,
          stdGaussianSurv_stdGaussianSurvInv (by norm_num)] at h0
        rcases hu with ((h1 | h1) | h1) | h1 <;> dsimp [swapHalf] at h0
        · simp only [show u < 1 / 2 by linarith [h1.2], ↓reduceIte] at h0
          rw [min_eq_right (by linarith [h1.1])] at h0; linarith [h1.2]
        · simp only [h1.2, ↓reduceIte] at h0
          rw [min_eq_right (by linarith [h1.1])] at h0; linarith [h1.1]
        · simp only [not_lt.mpr h1.1.le, ↓reduceIte] at h0
          rw [min_eq_left (by linarith [h1.2])] at h0; linarith [h1.2]
        · simp only [not_lt.mpr (by linarith [h1.1] : 1 / 2 ≤ u), ↓reduceIte] at h0
          rw [min_eq_left (by linarith [h1.2])] at h0; linarith [h1.1]
      have hxor : (t₀ < |stdNormQuantile u|) ↔ ¬ (t₀ < |stdNormQuantile (swapHalf u)|) := by
        rw [abs_gt_stdNormQuantile_iff hu01, abs_gt_stdNormQuantile_iff hsu01,
          stdGaussianSurv_stdGaussianSurvInv (by norm_num)]
        rcases hu with ((h | h) | h) | h <;> dsimp [swapHalf]
        · simp only [show u < 1 / 2 by linarith [h.2], ↓reduceIte]
          constructor
          · intro _; rintro (a | a) <;> linarith [h.1, h.2]
          · intro _; exact Or.inl (by linarith [h.2])
        · simp only [h.2, ↓reduceIte]
          constructor
          · rintro (a | a) <;> linarith [h.1, h.2]
          · intro h_not; exact False.elim (h_not (Or.inr (by linarith [h.1])))
        · simp only [not_lt.mpr h.1.le, ↓reduceIte]
          constructor
          · rintro (a | a) <;> linarith [h.1, h.2]
          · intro h_not; exact False.elim (h_not (Or.inl (by linarith [h.2])))
        · simp only [not_lt.mpr (by linarith [h.1] : 1 / 2 ≤ u), ↓reduceIte]
          constructor
          · intro _; rintro (a | a) <;> linarith [h.1, h.2]
          · intro _; exact Or.inr (by linarith [h.1])
      let η := min (min |(|stdNormQuantile u|) - t₀| |(|stdNormQuantile (swapHalf u)|) - t₀|)
        (1 / 2)
      have hη : 0 < η := lt_min (lt_min (abs_sub_pos.mpr hne_u) (abs_sub_pos.mpr hne_su))
        (by norm_num)
      let f : ℝ → ℝ := fun ε ↦
        (3 / 4 - 2 * stdGaussianSurv (t₀ + ε) - c * ε) / (1 - 2 * stdGaussianSurv (t₀ + ε))
      have ht₀_surv : stdGaussianSurv t₀ = 1 / 4 := stdGaussianSurv_stdGaussianSurvInv (by norm_num)
      have hf_tend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
        have hnum : Tendsto (fun ε ↦ 3 / 4 - 2 * stdGaussianSurv (t₀ + ε) - c * ε)
            (𝓝[>] (0 : ℝ)) (𝓝 (3 / 4 - 2 * stdGaussianSurv t₀ - c * 0)) :=
          ((tendsto_const_nhds.sub ((continuous_stdGaussianSurv.comp
            (continuous_const.add continuous_id)).continuousWithinAt.const_mul 2)).sub
            (continuousWithinAt_id.const_mul c)).trans_eq (by dsimp [t₀]; rw [add_zero])
        have hden : Tendsto (fun ε ↦ 1 - 2 * stdGaussianSurv (t₀ + ε))
            (𝓝[>] (0 : ℝ)) (𝓝 (1 - 2 * stdGaussianSurv t₀)) :=
          (tendsto_const_nhds.sub ((continuous_stdGaussianSurv.comp
            (continuous_const.add continuous_id)).continuousWithinAt.const_mul 2)).trans_eq
            (by dsimp [t₀]; rw [add_zero])
        have hlim : (3 / 4 - 2 * stdGaussianSurv t₀ - c * 0) / (1 - 2 * stdGaussianSurv t₀) =
            1 / 2 := by rw [ht₀_surv]; norm_num
        have hden0 : 1 - 2 * stdGaussianSurv t₀ ≠ 0 := by rw [ht₀_surv]; norm_num
        exact hlim ▸ hnum.div hden hden0
      have hf_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≤ hatPiDelta (Z u) δ c := by
        filter_upwards [Ioo_mem_nhdsGT hη] with ε ⟨hε0, hεη⟩
        have hε1 : ε < 1 := hεη.trans_le ((min_le_right _ _).trans (by norm_num))
        have hε_u : (t₀ + ε < |stdNormQuantile u|) ↔ (t₀ < |stdNormQuantile u|) := by
          have hg : η ≤ |(|stdNormQuantile u|) - t₀| :=
            (min_le_left _ _).trans (min_le_left _ _)
          rcases lt_or_gt_of_ne hne_u with hlt | hgt
          · constructor <;> intro <;> linarith
          · rw [abs_of_pos (sub_pos.mpr hgt)] at hg
            constructor <;> intro <;> linarith
        have hε_su : (t₀ + ε < |stdNormQuantile (swapHalf u)|) ↔
            (t₀ < |stdNormQuantile (swapHalf u)|) := by
          have hg : η ≤ |(|stdNormQuantile (swapHalf u)|) - t₀| :=
            (min_le_left _ _).trans (min_le_right _ _)
          rcases lt_or_gt_of_ne hne_su with hlt | hgt
          · constructor <;> intro <;> linarith
          · rw [abs_of_pos (sub_pos.mpr hgt)] at hg
            constructor <;> intro <;> linarith
        have hempZ : empTailProp (Z u) (t₀ + ε) = 3 / 4 := by
          rw [empTailProp_def, Fin.sum_univ_four]
          have hs2 : t₀ + ε < |Z u 2| := by
            simp only [Z, show (2 : Fin 4) ∈ I₁ by decide, ↓reduceIte,
              abs_of_pos (by linarith : 0 < t₀ + 1)]; linarith
          have hs3 : t₀ + ε < |Z u 3| := by
            simp only [Z, show (3 : Fin 4) ∈ I₁ by decide, ↓reduceIte,
              abs_of_pos (by linarith : 0 < t₀ + 1)]; linarith
          have hz0 : Z u 0 = stdNormQuantile u := by
            dsimp [Z, W, p]; simp [I₁]
          have hz1 : Z u 1 = stdNormQuantile (swapHalf u) := by
            dsimp [Z, W, p]; simp [I₁]
          simp only [hs2, hs3, ↓reduceIte, hz0, hz1]
          by_cases hA : t₀ < |stdNormQuantile u|
          · have hA' := hε_u.mpr hA
            have hB' : ¬ (t₀ + ε < |stdNormQuantile (swapHalf u)|) :=
              hε_su.not.mpr (hxor.mp hA)
            simp [hA', hB']; norm_num
          · have hA' : ¬ (t₀ + ε < |stdNormQuantile u|) := hε_u.not.mpr hA
            have hB' := hε_su.mpr (not_not.mp (hxor.not.mp hA))
            simp [hA', hB']; norm_num
        have hδ_eq : δ (t₀ + ε) = ε := by
          dsimp [δ]
          simp only [show t₀ + ε ≠ t₀ by linarith, ↓reduceIte, add_sub_cancel_left,
            abs_of_pos hε0, min_eq_left hε1.le]
        have hpos_t : 0 < t₀ + ε := by linarith
        simpa [f, hempZ, hδ_eq] using le_hatPiDelta (Z u) hδ_pos (by norm_num) hpos_t
      exact le_of_tendsto hf_tend hf_le
    have hsub : {ω : ℝ | hatPiDelta (Z ω) δ c < signalProp p I₁} ⊆ E₁ᶜ := fun u hu hE₁ ↦ by
      change hatPiDelta (Z u) δ c < signalProp p I₁ at hu
      exact absurd (hhat_ge u hE₁) (not_le.mpr hu)
    exact (measureReal_mono hsub (measure_ne_top μU E₁ᶜ)).trans_lt (by rw [hE₁_compl]; norm_num)

end Papers.arxiv_2102_09053
