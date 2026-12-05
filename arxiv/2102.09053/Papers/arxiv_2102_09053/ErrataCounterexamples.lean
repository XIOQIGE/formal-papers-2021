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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Fixed-`α` Counterexample for `Lemma 1` and `Theorem 1` Part 2 (`arXiv:2102.09053v1`)

Formalizes the counterexample (using only standard Lean axioms) showing that both Appendix
`Lemma 1` (`lemma:Z^0(tau)`) and `Theorem 1` Part 2 (`thm:general_MR`) fail when `α ∈ (0, 1)` is
fixed rather than degenerating (`α_p → 0`), even when all stated hypotheses hold. See
`GeneralStrictErratum.lean`, `GeneralNegAtomErratum.lean`, and `DiscreteErrata.lean` for the
remaining errata counterexamples.

## Main declarations

* `Papers.arxiv_2102_09053.erratum_lemma1_and_generalMR_fixed_alpha`: counterexample showing
  both Appendix Lemma 1 (`lemma:Z^0(tau)`) and Theorem 1 Part 2 (`thm:general_MR`) fail when
  `α ∈ (0, 1)` is fixed rather than degenerating (`α_p → 0`).

## Source correspondence

* `Proportion.tex` (`arXiv:2102.09053v1`):
  - Theorem 1 (`thm:general_MR`, lines 193–203) and Lemma 1 (`lemma:Z^0(tau)`, lines 648–653).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_09053

/-! ### Four-Component Quantile Mixture and Fixed-`α` Counterexample -/

private def mixWeights4 (q : ℝ) (k : Fin 4) : ℝ :=
  match k with
  | 0 => 19 / 20 | 1 => (1 / 20) * (1 - q) | 2 => (1 / 20) * (q / 2) | 3 => (1 / 20) * (q / 2)

private def mixFin4 (q : ℝ) : Measure (Fin 4) :=
  ∑ k : Fin 4, ENNReal.ofReal (mixWeights4 q k) • Measure.dirac k

private def mixMeas4 (q : ℝ) (p₀ s : ℕ) : Measure (Fin 4 × Fin p₀ × Fin s × ℝ × ℝ) :=
  (mixFin4 q).prod ((unifFin p₀).prod ((unifFin s).prod (μU.prod (gaussianReal 0 1))))

private def quantMap4 (q : ℝ) (k : Fin 4) (u : ℝ) : ℝ :=
  match k with
  | 0 => u | 1 => q / 2 + (1 - q) * u | 2 => (q / 2) * u | 3 => (1 - q / 2) + (q / 2) * u

private lemma mixWeights4_nonneg {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (k : Fin 4) :
    0 ≤ mixWeights4 q k := by fin_cases k <;> simp [mixWeights4] <;> linarith [hq.1, hq.2]

private lemma isProbabilityMeasure_mixFin4 {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (mixFin4 q) := ⟨by
  have hsum : ∑ k : Fin 4, mixWeights4 q k = 1 := by simp [Fin.sum_univ_four, mixWeights4]; ring
  rw [show mixFin4 q Set.univ = ∑ k : Fin 4, ENNReal.ofReal (mixWeights4 q k) by simp [mixFin4],
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mixWeights4_nonneg hq k), hsum, ENNReal.ofReal_one]⟩

private lemma mixFin4_real_singleton {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (k : Fin 4) :
    (mixFin4 q).real {k} = mixWeights4 q k := by
  have h : mixFin4 q {k} = ENNReal.ofReal (mixWeights4 q k) := by
    simp [mixFin4, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply]
  rw [Measure.real, h, ENNReal.toReal_ofReal (mixWeights4_nonneg hq k)]

private lemma mixMeas4_real_evt {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {p₀ s : ℕ}
    (hp₀ : 0 < p₀) (hs : 0 < s) (k : Fin 4) (A B : Set ℝ) :
    (mixMeas4 q p₀ s).real {ω | ω.1 = k ∧ ω.2.2.2.1 ∈ A ∧ ω.2.2.2.2 ∈ B} =
      mixWeights4 q k * μU.real A * (gaussianReal 0 1).real B := by
  have := isProbabilityMeasure_mixFin4 hq; have := isProbabilityMeasure_unifFin hp₀
  have := isProbabilityMeasure_unifFin hs; have := isProbabilityMeasure_μU
  rw [show {ω : Fin 4 × Fin p₀ × Fin s × ℝ × ℝ | ω.1 = k ∧ ω.2.2.2.1 ∈ A ∧ ω.2.2.2.2 ∈ B} =
      ({k} : Set (Fin 4)) ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ (A ×ˢ B))) from by ext ⟨_, _, _, _, _⟩; simp,
    mixMeas4, measureReal_def, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
    mixFin4_real_singleton hq k, mul_assoc]

private lemma measurable_quantMap4 (q : ℝ) :
    Measurable (fun p : Fin 4 × ℝ ↦ quantMap4 q p.1 p.2) := by
  rw [show (fun p : Fin 4 × ℝ ↦ quantMap4 q p.1 p.2) = fun p ↦
      if p.1 = 0 then p.2 else if p.1 = 1 then q / 2 + (1 - q) * p.2 else
        if p.1 = 2 then (q / 2) * p.2 else (1 - q / 2) + (q / 2) * p.2 from by
      ext ⟨k, u⟩; fin_cases k <;> rfl]
  exact Measurable.ite (measurable_fst (measurableSet_singleton 0)) measurable_snd
    (Measurable.ite (measurable_fst (measurableSet_singleton 1))
      (measurable_const.add (measurable_const.mul measurable_snd))
      (Measurable.ite (measurable_fst (measurableSet_singleton 2))
        (measurable_const.mul measurable_snd)
        (measurable_const.add (measurable_const.mul measurable_snd))))

private lemma μU_real_affine_Iic {a b x : ℝ} (hb : 0 < b) :
    b * μU.real {u : ℝ | a + b * u ≤ x} = min b (max 0 (x - a)) := by
  rw [show {u : ℝ | a + b * u ≤ x} = Set.Iic ((x - a) / b) from by
    ext u; simp only [mem_ofPred_eq, mem_Iic, le_div_iff₀ hb]; constructor <;> intro h <;> linarith]
  rcases le_or_gt ((x - a) / b) 0 with h0 | h0
  · rw [μU_real_Iic_of_nonpos h0, mul_zero,
      max_eq_left (by nlinarith [div_mul_cancel₀ (x - a) hb.ne']), min_eq_right hb.le]
  · rcases le_or_gt 1 ((x - a) / b) with h1 | h1
    · have hxb : b ≤ x - a := (one_le_div hb).mp h1
      rw [μU_real_Iic_of_one_le h1, mul_one, max_eq_right (hb.le.trans hxb), min_eq_left hxb]
    · rw [μU_real_Iic_eq ⟨h0.le, h1.le⟩, mul_div_cancel₀ _ hb.ne',
        max_eq_right (by nlinarith [div_mul_cancel₀ (x - a) hb.ne']),
        min_eq_right ((div_le_one hb).mp h1.le)]

private lemma map_quantMap4_prod {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ((mixFin4 q).prod μU).map (fun p : Fin 4 × ℝ ↦ quantMap4 q p.1 p.2) = μU := by
  have := isProbabilityMeasure_mixFin4 ⟨hq.1.le, hq.2.le⟩; have := isProbabilityMeasure_μU
  have hmeas := measurable_quantMap4 q
  have : IsProbabilityMeasure (((mixFin4 q).prod μU).map
      (fun p : Fin 4 × ℝ ↦ quantMap4 q p.1 p.2)) :=
    ⟨by rw [Measure.map_apply hmeas .univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.map_apply hmeas measurableSet_Iic,
    ← Measure.real]
  have hk_meas : ∀ k : Fin 4, Measurable (quantMap4 q k) := fun k ↦
    hmeas.comp (measurable_const.prodMk measurable_id)
  have hsum : ((mixFin4 q).prod μU).real
      ((fun p : Fin 4 × ℝ ↦ quantMap4 q p.1 p.2) ⁻¹' Set.Iic x) =
      ∑ k : Fin 4, mixWeights4 q k * μU.real (quantMap4 q k ⁻¹' Set.Iic x) := by
    rw [show (fun p : Fin 4 × ℝ ↦ quantMap4 q p.1 p.2) ⁻¹' Set.Iic x = ⋃ k ∈ Finset.univ,
        ({k} : Set (Fin 4)) ×ˢ (quantMap4 q k ⁻¹' Set.Iic x) from by ext ⟨k, u⟩; simp,
      measureReal_biUnion_finset]
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
          ← measureReal_def, mixFin4_real_singleton ⟨hq.1.le, hq.2.le⟩ k]
    · exact fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (by simp_all)
    · exact fun k _ ↦ (measurableSet_singleton k).prod ((hk_meas k) measurableSet_Iic)
  rw [hsum, Fin.sum_univ_four]
  rcases le_or_gt x 0 with hx0 | hx0
  · have h0 : ∀ k : Fin 4, μU.real (quantMap4 q k ⁻¹' Set.Iic x) = 0 := fun k ↦ by
      have hmt : quantMap4 q k ⁻¹' Set.Iic x ∩ Set.Ioo 0 1 = ∅ := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_empty_iff_false,
          iff_false, not_and]; intro hqx _ _
        fin_cases k <;> dsimp [quantMap4] at hqx <;> nlinarith [hq.1, hq.2]
      rw [Measure.real, μU_def, Measure.restrict_apply ((hk_meas k) measurableSet_Iic), hmt,
        measure_empty, ENNReal.toReal_zero]
    simp [h0, μU_real_Iic_of_nonpos hx0]
  · rcases le_or_gt 1 x with hx1 | hx1
    · have h1 : ∀ k : Fin 4, μU.real (quantMap4 q k ⁻¹' Set.Iic x) = 1 := fun k ↦ by
        have hsub : Set.Ioo (0 : ℝ) 1 ⊆ quantMap4 q k ⁻¹' Set.Iic x := fun u hu ↦ by
          simp only [mem_preimage, mem_Iic]
          fin_cases k <;> dsimp [quantMap4] <;> nlinarith [hq.1, hq.2, hu.1, hu.2]
        rw [Measure.real, μU_def, Measure.restrict_apply ((hk_meas k) measurableSet_Iic),
          Set.inter_eq_right.mpr hsub, Real.volume_Ioo]; norm_num
      rw [h1 0, h1 1, h1 2, h1 3, μU_real_Iic_of_one_le hx1]; simp [mixWeights4]; ring
    · rw [μU_real_Iic_eq ⟨hx0.le, hx1.le⟩]
      have h0 : μU.real (quantMap4 q 0 ⁻¹' Set.Iic x) = x := by
        rw [show quantMap4 q 0 ⁻¹' Set.Iic x = Set.Iic x by ext u; simp [quantMap4]]
        exact μU_real_Iic_eq ⟨hx0.le, hx1.le⟩
      have h1 : (1 - q) * μU.real (quantMap4 q 1 ⁻¹' Set.Iic x) =
          min (1 - q) (max 0 (x - q / 2)) :=
        μU_real_affine_Iic (a := q / 2) (b := 1 - q) (x := x) (by linarith [hq.2])
      have h2 : (q / 2) * μU.real (quantMap4 q 2 ⁻¹' Set.Iic x) = min (q / 2) (max 0 x) := by
        rw [show quantMap4 q 2 ⁻¹' Set.Iic x = {u : ℝ | 0 + (q / 2) * u ≤ x} by
          ext u; simp [quantMap4]]
        simpa using μU_real_affine_Iic (a := 0) (b := q / 2) (x := x) (by linarith [hq.1])
      have h3 : (q / 2) * μU.real (quantMap4 q 3 ⁻¹' Set.Iic x) =
          min (q / 2) (max 0 (x - (1 - q / 2))) :=
        μU_real_affine_Iic (a := 1 - q / 2) (b := q / 2) (x := x) (by linarith [hq.1])
      have hcomb : min (1 - q) (max 0 (x - q / 2)) + min (q / 2) (max 0 x) +
          min (q / 2) (max 0 (x - (1 - q / 2))) = x := by
        rcases le_or_gt x (q / 2) with hxq | hxq
        · rw [max_eq_left (by linarith), min_eq_right (by linarith [hq.2]), max_eq_right hx0.le,
            min_eq_right hxq, max_eq_left (by linarith [hq.2]), min_eq_right (by linarith [hq.1])]
          ring
        · rcases le_or_gt x (1 - q / 2) with hxq1 | hxq1
          · rw [max_eq_right (by linarith), min_eq_right (by linarith), max_eq_right hx0.le,
              min_eq_left hxq.le, max_eq_left (by linarith), min_eq_right (by linarith [hq.1])]
            ring
          · rw [max_eq_right (by linarith), min_eq_left (by linarith), max_eq_right hx0.le,
              min_eq_left (by linarith [hq.2]), max_eq_right (by linarith),
              min_eq_right (by linarith)]; ring
      dsimp [mixWeights4]; rw [h0]; linear_combination (1 / 20 : ℝ) * (h1 + h2 + h3 + hcomb)

private lemma hasLaw_quantMap4_strat {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {p₀ s : ℕ}
    (hp₀ : 0 < p₀) (hs : 0 < s) (j : Fin p₀) :
    HasLaw (fun ω : Fin 4 × Fin p₀ × Fin s × ℝ × ℝ ↦
        stdNormQuantile (quantMap4 q ω.1 (stratCoord p₀ j ω.2.1 ω.2.2.2.1)))
      (gaussianReal 0 1) (mixMeas4 q p₀ s) := by
  have := isProbabilityMeasure_mixFin4 ⟨hq.1.le, hq.2.le⟩; have := isProbabilityMeasure_unifFin hp₀
  have := isProbabilityMeasure_unifFin hs; have := isProbabilityMeasure_μU
  have hm_r' : Measurable (fun x : Fin s × ℝ × ℝ ↦ x.2.1) := measurable_fst.comp measurable_snd
  have hm_pr : Measurable (Prod.map (id : Fin p₀ → Fin p₀) (fun x : Fin s × ℝ × ℝ ↦ x.2.1)) :=
    measurable_id.prodMap hm_r'
  have hm_proj : Measurable (fun ω : Fin 4 × Fin p₀ × Fin s × ℝ × ℝ ↦
      (ω.1, ω.2.1, ω.2.2.2.1)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hm_strat : Measurable (Prod.map (id : Fin 4 → Fin 4)
      (fun kr : Fin p₀ × ℝ ↦ stratCoord p₀ j kr.1 kr.2)) :=
    measurable_id.prodMap (measurable_stratCoord p₀ j)
  have hm_q4 := measurable_quantMap4 q
  refine ⟨(measurable_stdNormQuantile.comp (hm_q4.comp (hm_strat.comp hm_proj))).aemeasurable, ?_⟩
  have h1 : ((unifFin s).prod (μU.prod (gaussianReal 0 1))).map
      (fun x : Fin s × ℝ × ℝ ↦ x.2.1) = μU := by
    rw [show (fun x : Fin s × ℝ × ℝ ↦ x.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have hproj : (mixMeas4 q p₀ s).map (fun ω ↦ (ω.1, ω.2.1, ω.2.2.2.1)) =
      (mixFin4 q).prod ((unifFin p₀).prod μU) := by
    rw [mixMeas4, show (fun ω : Fin 4 × Fin p₀ × Fin s × ℝ × ℝ ↦ (ω.1, ω.2.1, ω.2.2.2.1)) =
        Prod.map id (Prod.map id (fun x : Fin s × ℝ × ℝ ↦ x.2.1)) from rfl,
      ← Measure.map_prod_map _ _ measurable_id hm_pr, Measure.map_id,
      ← Measure.map_prod_map _ _ measurable_id hm_r', Measure.map_id, h1]
  rw [show (fun ω : Fin 4 × Fin p₀ × Fin s × ℝ × ℝ ↦
      stdNormQuantile (quantMap4 q ω.1 (stratCoord p₀ j ω.2.1 ω.2.2.2.1))) =
      stdNormQuantile ∘ (fun p : Fin 4 × ℝ ↦ quantMap4 q p.1 p.2) ∘
        Prod.map id (fun kr : Fin p₀ × ℝ ↦ stratCoord p₀ j kr.1 kr.2) ∘
        (fun ω ↦ (ω.1, ω.2.1, ω.2.2.2.1)) from rfl,
    ← Measure.map_map measurable_stdNormQuantile (hm_q4.comp (hm_strat.comp hm_proj)),
    ← Measure.map_map hm_q4 (hm_strat.comp hm_proj), ← Measure.map_map hm_strat hm_proj, hproj,
    ← Measure.map_prod_map _ _ measurable_id (measurable_stratCoord p₀ j), Measure.map_id,
    map_stratCoord_unifFin hp₀ j, map_quantMap4_prod hq, map_stdNormQuantile_μU]

private lemma hasLaw_strat_second {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {p₀ s : ℕ}
    (hp₀ : 0 < p₀) (hs : 0 < s) (j : Fin s) :
    HasLaw (fun ω : Fin 4 × Fin p₀ × Fin s × ℝ × ℝ ↦
        stdNormQuantile (stratCoord s j ω.2.2.1 ω.2.2.2.1))
      (gaussianReal 0 1) (mixMeas4 q p₀ s) := by
  have := isProbabilityMeasure_mixFin4 hq; have := isProbabilityMeasure_unifFin hp₀
  have := isProbabilityMeasure_unifFin hs; have := isProbabilityMeasure_μU
  have hm_proj : Measurable (fun ω : Fin 4 × Fin p₀ × Fin s × ℝ × ℝ ↦ (ω.2.2.1, ω.2.2.2.1)) :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hm_strat := measurable_stratCoord s j
  refine ⟨(measurable_stdNormQuantile.comp (hm_strat.comp hm_proj)).aemeasurable, ?_⟩
  have hproj : (mixMeas4 q p₀ s).map (fun ω ↦ (ω.2.2.1, ω.2.2.2.1)) = (unifFin s).prod μU := by
    rw [mixMeas4, show (fun ω : Fin 4 × Fin p₀ × Fin s × ℝ × ℝ ↦ (ω.2.2.1, ω.2.2.2.1)) =
        Prod.map id Prod.fst ∘ Prod.snd ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_id.prodMap measurable_fst) (measurable_snd.comp measurable_snd),
      ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul, ← Measure.map_prod_map _ _ measurable_id
        measurable_fst, Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul]
  rw [show (fun ω : Fin 4 × Fin p₀ × Fin s × ℝ × ℝ ↦
      stdNormQuantile (stratCoord s j ω.2.2.1 ω.2.2.2.1)) =
      stdNormQuantile ∘ (fun kr : Fin s × ℝ ↦ stratCoord s j kr.1 kr.2) ∘
        (fun ω ↦ (ω.2.2.1, ω.2.2.2.1)) from rfl,
    ← Measure.map_map measurable_stdNormQuantile (hm_strat.comp hm_proj),
    ← Measure.map_map hm_strat hm_proj, hproj, map_stratCoord_unifFin hs j, map_stdNormQuantile_μU]

private lemma hasLaw_snd_mixMeas4 {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {p₀ s : ℕ}
    (hp₀ : 0 < p₀) (hs : 0 < s) :
    HasLaw (fun ω : Fin 4 × Fin p₀ × Fin s × ℝ × ℝ ↦ ω.2.2.2.2)
      (gaussianReal 0 1) (mixMeas4 q p₀ s) := by
  have := isProbabilityMeasure_mixFin4 hq; have := isProbabilityMeasure_unifFin hp₀
  have := isProbabilityMeasure_unifFin hs; have := isProbabilityMeasure_μU
  have hm : Measurable (fun ω : Fin 4 × Fin p₀ × Fin s × ℝ × ℝ ↦ ω.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  refine ⟨hm.aemeasurable, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hm hA, show (fun ω : Fin 4 × Fin p₀ × Fin s × ℝ × ℝ ↦ ω.2.2.2.2) ⁻¹' A =
      Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ A))) from by ext ⟨_, _, _, _, _⟩; simp,
    mixMeas4, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, measure_univ, measure_univ, one_mul, one_mul, one_mul, one_mul]

private lemma trunc_block4_bounds {m : ℕ} (hm : 0 < m) (k : Fin m)
    {r : ℝ} (hr : r ∈ Set.Ioo (1 / 200 : ℝ) (199 / 200)) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    let q := 2 * stdGaussianSurv τ
    let w : Fin m → ℝ := fun j ↦ stdNormQuantile (quantMap4 q 1 (stratCoord m j k r))
    (τ ≤ t → empTailProp w t = 0) ∧
      (t < τ → empTailProp w t ≤
        2 * stdGaussianSurv t - q * (1 - 2 * stdGaussianSurv t) / (1 - q) + 2 / (m : ℝ)) := by
  intro q w; have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hq1 : q < 1 := by have := stdGaussianSurv_zero ▸ strictAnti_stdGaussianSurv hτ; linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hqm : ∀ j : Fin m, quantMap4 q 1 (stratCoord m j k r) ∈
      Set.Ioo (stdGaussianSurv τ) (1 - stdGaussianSurv τ) := fun j ↦ by
    have hr' : r ∈ Set.Ioo (1 / 200 : ℝ) (1 - 1 / 200) := ⟨hr.1, by linarith [hr.2]⟩
    have hv := stratCoord_mem_Ioo hm j k hr'
    have h1m : (0 : ℝ) < (1 / 200 : ℝ) / (m : ℝ) := by positivity
    dsimp [quantMap4, q]; constructor <;> nlinarith [hv.1, hv.2]
  have hq01 : ∀ j : Fin m, quantMap4 q 1 (stratCoord m j k r) ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦
    ⟨(stdGaussianSurv_pos τ).trans (hqm j).1, (hqm j).2.trans (by linarith [stdGaussianSurv_pos τ])⟩
  constructor
  · intro hτt; rw [empTailProp_def]
    have h0 : ∀ j : Fin m, ¬ (t < |w j|) := fun j ↦ by
      rw [show w j = stdNormQuantile (quantMap4 q 1 (stratCoord m j k r)) from rfl,
        abs_gt_stdNormQuantile_iff (hq01 j)]
      have hst := antitone_stdGaussianSurv hτt
      rintro (h1 | h2) <;> linarith [(hqm j).1, (hqm j).2]
    simp [h0]
  · intro htτ; let b := (stdGaussianSurv t - q / 2) / (1 - q)
    have hb0 : 0 ≤ b := div_nonneg (by
      have := strictAnti_stdGaussianSurv htτ; dsimp [q]; linarith) h1q.le
    have hsub : (Finset.univ.filter fun j : Fin m ↦ t < |w j|) ⊆
        (Finset.univ.filter fun j : Fin m ↦ stratCoord m j k r < b) ∪
          (Finset.univ.filter fun j : Fin m ↦ 1 - b < stratCoord m j k r) := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
      rw [show w j = stdNormQuantile (quantMap4 q 1 (stratCoord m j k r)) from rfl,
        abs_gt_stdNormQuantile_iff (hq01 j)] at hj
      dsimp [quantMap4] at hj; dsimp [b]; rcases hj with h1 | h2
      · left; exact (lt_div_iff₀ h1q).mpr (by linarith)
      · right; have hlt : 1 - stratCoord m j k r < (stdGaussianSurv t - q / 2) / (1 - q) :=
          (lt_div_iff₀ h1q).mpr (by linarith); linarith
    have h1 : ((Finset.univ.filter fun j : Fin m ↦ stratCoord m j k r < b).card : ℝ) ≤
        (m : ℝ) * b + 1 := by
      rw [stratCoord_filter_card hm k r (· < b)]
      exact shiftFrac_count_lt_le hm (by linarith [hr.1]) hb0
    have h2 : ((Finset.univ.filter fun j : Fin m ↦ 1 - b < stratCoord m j k r).card : ℝ) ≤
        (m : ℝ) * b + 1 := by
      rw [stratCoord_filter_card hm k r (1 - b < ·), shiftFrac_card_rev hm]
      exact shiftFrac_count_lt_le hm (by linarith [hr.2]) hb0
    have hcard : ((Finset.univ.filter fun j : Fin m ↦ t < |w j|).card : ℝ) ≤
        2 * (m : ℝ) * b + 2 :=
      (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))).trans
        (by push_cast; linarith)
    have hbe : 2 * b = 2 * stdGaussianSurv t - q * (1 - 2 * stdGaussianSurv t) / (1 - q) := by
      dsimp [b]; field_simp [h1q.ne']; ring
    rw [empTailProp_eq_card_filter]
    calc (m : ℝ)⁻¹ * ((Finset.univ.filter fun j : Fin m ↦ t < |w j|).card : ℝ)
        ≤ (m : ℝ)⁻¹ * (2 * (m : ℝ) * b + 2) := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = 2 * stdGaussianSurv t - q * (1 - 2 * stdGaussianSurv t) / (1 - q) + 2 / m := by
          rw [← hbe]; field_simp [hmR.ne']

private lemma div_sqrt_200_le {m : ℕ} (hm : 0 < m) :
    2 / Real.sqrt ((1 / 200 : ℝ) * m) ≤ 30 / Real.sqrt m := by
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have h15 : (1 / 15 : ℝ) ≤ Real.sqrt (1 / 200 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  rw [Real.sqrt_mul (by norm_num)]
  calc 2 / (Real.sqrt (1 / 200) * Real.sqrt m)
      ≤ 2 / ((1 / 15) * Real.sqrt m) := by gcongr
    _ = 30 / Real.sqrt m := by ring

private lemma fixedAlpha_hsurv_ratio :
    Tendsto (fun n : ℕ ↦ stdGaussianSurv (Real.sqrt (3 * Real.log (n + 2 : ℝ)) + 2) /
      ((n + 2 : ℝ) ^ 2)⁻¹) atTop atTop := by
  have hln : Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  let C : ℝ := 2 * Real.sqrt (2 * π) * (19 / 17 : ℝ) * Real.sqrt 3
  have hC : 0 < C := by positivity
  have hinv_tend : Tendsto (fun n : ℕ ↦
      Real.exp ((1 / 10 : ℝ) * Real.log (n + 2 : ℝ)) / (C * Real.sqrt (Real.log (n + 2 : ℝ))))
      atTop atTop := by
    have h0 : Tendsto (fun x : ℝ ↦ (C * x ^ (1 / 2 : ℝ) * Real.exp (-(1 / 10 : ℝ) * x))⁻¹)
        atTop atTop := Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [mul_zero] using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        (1 / 2) (1 / 10) (by norm_num)).const_mul C).congr fun x ↦ by ring,
      by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
         exact Set.mem_Ioi.mpr (by positivity)⟩)
    refine (h0.comp hln).congr' ?_
    filter_upwards [hln.eventually (eventually_gt_atTop (0 : ℝ))] with n hx
    dsimp only [Function.comp_apply]
    rw [show -(1 / 10 : ℝ) * Real.log (n + 2 : ℝ) = -((1 / 10 : ℝ) * Real.log (n + 2 : ℝ)) by ring,
      Real.exp_neg, Real.sqrt_eq_rpow, mul_inv, mul_inv, inv_inv, div_eq_mul_inv]; ring
  refine tendsto_atTop_mono' atTop ?_ hinv_tend
  filter_upwards [hln.eventually (eventually_ge_atTop (100 : ℝ))] with n hL
  set L := Real.log (n + 2 : ℝ); set A := Real.sqrt (3 * L)
  have hA17 : 17 ≤ A := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hsq_le : (A + 2) ^ 2 ≤ (38 / 10 : ℝ) * L := by
    have h1 := pow_le_pow_left₀ (by linarith) (by linarith : A + 2 ≤ (19 / 17 : ℝ) * A) 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at h1; linarith
  have hinv : (((n + 2 : ℝ) ^ 2)⁻¹)⁻¹ = Real.exp (2 * L) := by
    rw [inv_inv, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; dsimp [L]; ring_nf
  have hden_le : 2 * Real.sqrt (2 * π) * (A + 2) ≤ C * Real.sqrt L := by
    rw [show C * Real.sqrt L = 2 * Real.sqrt (2 * π) * ((19 / 17 : ℝ) * A) by
      dsimp [C, A]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; ring]
    gcongr; linarith
  rw [div_eq_mul_inv (stdGaussianSurv (A + 2)), hinv,
    show Real.exp ((1 / 10 : ℝ) * L) = Real.exp (-(19 / 10) * L) * Real.exp (2 * L) by
      rw [← Real.exp_add]; congr 1; ring]
  calc (Real.exp (-(19 / 10 : ℝ) * L) * Real.exp (2 * L)) / (C * Real.sqrt L)
      = (Real.exp (-(19 / 10 : ℝ) * L) / (C * Real.sqrt L)) * Real.exp (2 * L) := by ring
    _ ≤ (Real.exp (-(A + 2) ^ 2 / 2) / (2 * Real.sqrt (2 * π) * (A + 2))) * Real.exp (2 * L) := by
        gcongr; linarith
    _ ≤ stdGaussianSurv (A + 2) * Real.exp (2 * L) := by
        gcongr; exact stdGaussianSurv_ge_exp_div (by linarith)

private lemma fixedAlpha_hatPiDelta_lt {p : ℕ} (hp : 0 < p) {I₁ : Finset (Fin p)}
    (hI1 : I₁.Nonempty) (hI0 : 0 < ((I₁ᶜ : Finset (Fin p)).card)) {z : Fin p → ℝ}
    {τ A c r ξ : ℝ} (hτ12 : 1 / 2 < τ) (hτA : τ ≤ A) (hc0 : 0 ≤ c)
    (hr : r ∈ Set.Ioo (1 / 200 : ℝ) (199 / 200)) (hξ : ξ ∈ Set.Icc (-2 : ℝ) 2)
    (hq1 : 2 * stdGaussianSurv τ < 1) (hc_lb : 3 * signalProp p I₁ ≤ (1 / 2) * c)
    (hπ14 : signalProp p I₁ ≤ 1 / 4)
    (h2p0 : 2 / ((I₁ᶜ : Finset (Fin p)).card : ℝ) ≤ 2 * signalProp p I₁)
    (h60A : 60 * signalProp p I₁ < stdGaussianSurv (A + 2))
    (k : Fin ((I₁ᶜ : Finset (Fin p)).card))
    (hz0 : (fun i ↦ z (subsetEnum (I₁ᶜ) i)) =
      fun i ↦ stdNormQuantile (quantMap4 (2 * stdGaussianSurv τ) 1
        (stratCoord ((I₁ᶜ : Finset (Fin p)).card) i k r)))
    (hz1 : ∀ j ∈ I₁, z j = A + ξ) :
    hatPiDelta z (thetaBoundingFun (1 / 2)) c < (1 - 1 / 2 : ℝ) * signalProp p I₁ := by
  have hπ_pos : 0 < signalProp p I₁ := by
    rw [signalProp_def]; exact div_pos (Nat.cast_pos.mpr hI1.card_pos) (Nat.cast_pos.mpr hp)
  have hτ_pos : 0 < τ := by linarith
  have h60τ : 60 * signalProp p I₁ < stdGaussianSurv τ :=
    h60A.trans_le (antitone_stdGaussianSurv (by linarith))
  refine hatPiDelta_lt_of_forall z c ⟨0, mul_pos (by norm_num) hπ_pos, fun t ht ↦ ?_⟩
  refine div_nonpos_of_nonpos_of_nonneg ?_ (one_sub_two_mul_stdGaussianSurv_pos ht).le
  have htrunc := trunc_block4_bounds hI0 k hr hτ_pos t; dsimp only at htrunc; rw [← hz0] at htrunc
  have hsplit := empTailProp_le_null_add_signalProp hp z I₁ t
  have hq0 : 0 ≤ 2 * stdGaussianSurv τ := mul_nonneg two_pos.le (stdGaussianSurv_nonneg τ)
  have h1π_nn : 0 ≤ 1 - signalProp p I₁ := sub_nonneg.mpr (signalProp_le_one p I₁)
  rcases le_or_gt t (1 / 2) with ht12 | ht12
  · have hδ_ge : (1 / 2 : ℝ) ≤ thetaBoundingFun (1 / 2) t := by
      rw [thetaBoundingFun_def]
      calc (1 / 2 : ℝ) = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
        _ ≤ (stdGaussianSurv t) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num)
            (stdGaussianSurv_half_bounds.1.trans (antitone_stdGaussianSurv ht12)) (by norm_num)
    have hnn : 0 ≤ (2 * stdGaussianSurv τ) * (1 - 2 * stdGaussianSurv t) /
        (1 - 2 * stdGaussianSurv τ) :=
      div_nonneg (mul_nonneg hq0 (one_sub_two_mul_stdGaussianSurv_pos ht).le) (sub_pos.mpr hq1).le
    have hz0_le : empTailProp (fun i ↦ z (subsetEnum (I₁ᶜ) i)) t ≤
        2 * stdGaussianSurv t + 2 / ((I₁ᶜ : Finset (Fin p)).card : ℝ) := by
      linarith [htrunc.2 (ht12.trans_lt hτ12)]
    nlinarith [mul_le_mul_of_nonneg_left hδ_ge hc0, mul_le_mul_of_nonneg_left hz0_le h1π_nn,
      mul_nonneg hπ_pos.le (stdGaussianSurv_nonneg t)]
  · have hcδ_nn := mul_nonneg hc0 (thetaBoundingFun_pos (1 / 2) t).le
    rcases lt_or_ge t τ with htτ | htτ
    · have h1_sub : 1 / 9 ≤ 1 - 2 * stdGaussianSurv t :=
        stdGaussianSurv_half_bounds.2.trans (by linarith [(strictAnti_stdGaussianSurv ht12).le])
      have hden1 := le_div_self (mul_nonneg hq0 (one_sub_two_mul_stdGaussianSurv_pos ht).le)
        (sub_pos.mpr hq1) (by linarith)
      have hq_div : stdGaussianSurv τ / 9 ≤ (1 - signalProp p I₁) * ((2 * stdGaussianSurv τ) *
          (1 - 2 * stdGaussianSurv t) / (1 - 2 * stdGaussianSurv τ)) := by
        linarith [mul_le_mul (by linarith : (1 / 2 : ℝ) ≤ 1 - signalProp p I₁)
          ((mul_le_mul_of_nonneg_left h1_sub hq0).trans hden1) (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left (htrunc.2 htτ) h1π_nn,
        mul_nonneg hπ_pos.le (stdGaussianSurv_nonneg t)]
    · rcases le_or_gt t (A + 2) with htA | htA
      · have hsurv_ge := antitone_stdGaussianSurv htA
        rw [htrunc.1 htτ, mul_zero, zero_add] at hsplit; linarith
      · have hemp_split := empTailProp_split hp z I₁ t
        have hsig0 : ∀ i : Fin I₁.card, ¬ (t < |z (subsetEnum I₁ i)|) := fun i ↦ by
          rw [hz1 _ (subsetEnum_mem I₁ i)]
          linarith [(abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ : |A + ξ| ≤ A + 2)]
        have hemp1 : empTailProp (fun i ↦ z (subsetEnum I₁ i)) t = 0 := by
          rw [empTailProp_def]; simp [hsig0]
        rw [htrunc.1 htτ, hemp1, mul_zero, mul_zero, add_zero] at hemp_split
        linarith [stdGaussianSurv_pos t]

/-- Counterexample showing both Appendix Lemma 1 (`lemma:Z^0(tau)`) and Theorem 1 Part 2
(`thm:general_MR`) fail when `α ∈ (0, 1)` is fixed (`α = 1 / 10`), even when all structural
assumptions (`IsSignalMixtureModel`, `(a)`, `(b)` for both `W` and `W₀`, `τ_n → ∞`,
`c_n δ(τ_n) / π_n → 0`, and `G_n(Iic τ_n) → 0`) hold. -/
theorem erratum_lemma1_and_generalMR_fixed_alpha :
    let p : ℕ → ℕ := fun n ↦ (n + 2) ^ 3
    let I₁ : ∀ n, Finset (Fin (p n)) := fun n ↦ Finset.univ.filter fun j ↦ j.1 < n + 2
    let τ : ℕ → ℝ := fun n ↦ Real.sqrt ((5 / 2 : ℝ) * Real.log (n + 2 : ℝ))
    let A : ℕ → ℝ := fun n ↦ Real.sqrt (3 * Real.log (n + 2 : ℝ))
    let G : ℕ → Measure ℝ := fun n ↦ gaussianReal (A n) 1
    let δ : ℝ → ℝ := thetaBoundingFun (1 / 2)
    let c₀ : ℕ → ℝ := fun n ↦ 60 / Real.sqrt (((I₁ n)ᶜ : Finset (Fin (p n))).card)
    let c : ℕ → ℝ := fun n ↦ 60 / Real.sqrt (p n)
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (Z W : ∀ n, Ω n → Fin (p n) → ℝ),
      (∀ n, IsProbabilityMeasure (P n)) ∧
      (∀ n, 0 < (I₁ n).card) ∧
      (∀ n, 0 < ((I₁ n)ᶜ : Finset (Fin (p n))).card) ∧
      (∀ n, IsSignalMixtureModel (P n) (Z n) (W n) (I₁ n) (G n)) ∧
      (∀ t > 0, 0 < δ t) ∧ AntitoneOn δ (Set.Ioi 0) ∧
      (∀ n, 0 < signalProp (p n) (I₁ n)) ∧
      Tendsto (fun n ↦ signalProp (p n) (I₁ n)) atTop (𝓝 0) ∧
      (∀ n, 0 ≤ c₀ n) ∧
      (∀ n, (((I₁ n)ᶜ : Finset (Fin (p n))).card : ℝ) * c₀ n < (p n : ℝ) * c n) ∧
      (∀ n, (P n).real {ω | ENNReal.ofReal (c₀ n) <
        nullStat (fun i ↦ W n ω (subsetEnum ((I₁ n)ᶜ) i)) δ} < 1 / 10) ∧
      (∀ n, (P n).real {ω | ENNReal.ofReal (c n) < nullStat (W n ω) δ} < 1 / 10) ∧
      Tendsto τ atTop atTop ∧
      Tendsto (fun n ↦ c n * δ (τ n) / signalProp (p n) (I₁ n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (G n).real (Set.Iic (τ n))) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ (P n).real {ω | (1 : ℝ) <
        |empTailProp (fun i ↦ Z n ω (subsetEnum ((I₁ n)ᶜ) i)) (τ n) -
          2 * stdGaussianSurv (τ n)| / signalProp (p n) (I₁ n)}) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ (P n).real {ω |
        (1 - 1 / 2 : ℝ) * signalProp (p n) (I₁ n) < hatPiDelta (Z n ω) δ (c n)}) atTop (𝓝 1) := by
  intro p I₁ τ A G δ c₀ c
  let p₀ : ℕ → ℕ := fun n ↦ ((I₁ n)ᶜ : Finset (Fin (p n))).card
  let s : ℕ → ℕ := fun n ↦ (I₁ n).card
  let Ω : ℕ → Type := fun n ↦ Fin 4 × Fin (p₀ n) × Fin (s n) × ℝ × ℝ
  let q : ℕ → ℝ := fun n ↦ 2 * stdGaussianSurv (τ n)
  let P : ∀ n, Measure (Ω n) := fun n ↦ mixMeas4 (q n) (p₀ n) (s n)
  let W : ∀ n, Ω n → Fin (p n) → ℝ := fun n ω j ↦
    if hj : j ∈ I₁ n then
      stdNormQuantile (stratCoord (s n) ((subsetEquiv (I₁ n)).symm ⟨j, hj⟩) ω.2.2.1 ω.2.2.2.1)
    else
      stdNormQuantile (quantMap4 (q n) ω.1 (stratCoord (p₀ n)
        ((subsetEquiv (I₁ n)ᶜ).symm ⟨j, Finset.mem_compl.mpr hj⟩) ω.2.1 ω.2.2.2.1))
  let Z : ∀ n, Ω n → Fin (p n) → ℝ := fun n ω j ↦ if j ∈ I₁ n then A n + ω.2.2.2.2 else W n ω j
  have hm_r : ∀ n, Measurable (fun ω : Ω n ↦ ω.2.2.2.1) := fun _ ↦
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hm_ξ : ∀ n, Measurable (fun ω : Ω n ↦ ω.2.2.2.2) := fun _ ↦
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hs_lt : ∀ n, n + 2 < p n := fun n ↦ by
    have : 4 ≤ (n + 2) ^ 2 := by simpa using Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 2
    nlinarith [show p n = (n + 2) * (n + 2) ^ 2 from by dsimp [p]; ring]
  have hp_pos_all : ∀ n, 0 < p n := fun n ↦ lt_of_lt_of_le (by omega) (hs_lt n).le
  have hI1_card : ∀ n, s n = n + 2 := fun n ↦
    (Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ by simpa [I₁] using hj)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ⟨⟨x, (Finset.mem_range.mp hx).trans (hs_lt n)⟩,
        by simpa [I₁] using hx, rfl⟩)).trans (Finset.card_range _)
  have hI0_card : ∀ n, p₀ n = (n + 2) ^ 3 - (n + 2) := fun n ↦ by
    have := Finset.card_compl_add_card (I₁ n); rw [Fintype.card_fin] at this
    change p₀ n + s n = p n at this; rw [hI1_card n] at this; dsimp [p] at this; omega
  have hI1_pos : ∀ n, 0 < s n := fun n ↦ by rw [hI1_card n]; omega
  have hI0_pos : ∀ n, 0 < p₀ n := fun n ↦ by
    rw [hI0_card n]; have := hs_lt n; dsimp [p] at this; omega
  have hp₀_ge : ∀ n, (p n : ℝ) / 2 ≤ (p₀ n : ℝ) := fun n ↦ by
    have h2 : (2 : ℝ) ≤ n + 2 := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have h4 : (4 : ℝ) ≤ (n + 2 : ℝ) ^ 2 := by nlinarith
    have hcard : (p₀ n : ℝ) = (p n : ℝ) - (n + 2 : ℝ) := by
      rw [hI0_card n, Nat.cast_sub (hs_lt n).le]; push_cast; rfl
    rw [hcard]; dsimp [p]; push_cast; nlinarith
  have hlog_ge : ∀ n : ℕ, 1 / 2 < Real.log (n + 2 : ℝ) := fun n ↦ one_half_lt_log_two.trans_le
    (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n + 2)))
  have hτ_pos : ∀ n, 0 < τ n := fun n ↦ Real.sqrt_pos.mpr (by linarith [hlog_ge n])
  have hτ_ge12 : ∀ n, 1 / 2 < τ n := fun n ↦
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_lt
      (Real.sqrt_lt_sqrt (by norm_num) (by linarith [hlog_ge n]))
  have hq_mem : ∀ n, q n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
    ⟨mul_pos two_pos (stdGaussianSurv_pos _), by
      have := stdGaussianSurv_zero ▸ strictAnti_stdGaussianSurv (hτ_pos n); dsimp [q]; linarith⟩
  have hP_prob : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ ⟨by
    have := isProbabilityMeasure_mixFin4 ⟨(hq_mem n).1.le, (hq_mem n).2.le⟩
    have := isProbabilityMeasure_unifFin (hI0_pos n)
    have := isProbabilityMeasure_unifFin (hI1_pos n); have := isProbabilityMeasure_μU
    change (mixFin4 (q n)).prod _ Set.univ = 1; simp⟩
  have hπ_eq : ∀ n, signalProp (p n) (I₁ n) = ((n + 2 : ℝ) ^ 2)⁻¹ := fun n ↦ by
    rw [signalProp_def]; change (s n : ℝ) / (p n : ℝ) = _
    rw [hI1_card n]; dsimp [p]; push_cast; field_simp
  have hln : Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have hq_tend : Tendsto q atTop (𝓝 0) := by
    simpa [q] using (tendsto_stdGaussianSurv_atTop.comp (tendsto_sqrt_atTop.comp
      (hln.const_mul_atTop (by norm_num : (0 : ℝ) < 5 / 2)))).const_mul 2
  have hsurv_ratio : Tendsto (fun n ↦ stdGaussianSurv (A n + 2) / signalProp (p n) (I₁ n))
      atTop atTop := by simpa [A, hπ_eq] using fixedAlpha_hsurv_ratio
  have hP_evt : ∀ n k B, (P n).real
      {ω : Ω n | ω.1 = k ∧ ω.2.2.2.1 ∈ Set.Ioo (1 / 200 : ℝ) (199 / 200) ∧ ω.2.2.2.2 ∈ B} =
      mixWeights4 (q n) k * (99 / 100) * (gaussianReal 0 1).real B := fun n k B ↦ by
    have hmv := mixMeas4_real_evt ⟨(hq_mem n).1.le, (hq_mem n).2.le⟩ (hI0_pos n) (hI1_pos n) k
      (Set.Ioo (1 / 200 : ℝ) (199 / 200)) B
    rwa [μU_real_Ioo (by norm_num) (by norm_num) (by norm_num),
      show (199 / 200 : ℝ) - 1 / 200 = 99 / 100 by norm_num] at hmv
  have hE₀_compl : ∀ n, (P n).real ({ω : Ω n | ω.1 = 0 ∧
      ω.2.2.2.1 ∈ Set.Ioo (1 / 200 : ℝ) (199 / 200)}ᶜ) ≤ 119 / 2000 := fun n ↦ by
    let E₀ : Set (Ω n) := {ω | ω.1 = 0 ∧ ω.2.2.2.1 ∈ Set.Ioo (1 / 200 : ℝ) (199 / 200)}
    have hmeas : MeasurableSet E₀ :=
      (measurable_fst (measurableSet_singleton 0)).inter (measurableSet_Ioo.preimage (hm_r n))
    have hmv := hP_evt n 0 Set.univ; simp only [probReal_univ, mul_one] at hmv
    change (P n).real E₀ᶜ ≤ 119 / 2000; rw [probReal_compl_eq_one_sub hmeas]
    have hE0 : E₀ = {ω | ω.1 = 0 ∧ ω.2.2.2.1 ∈ Set.Ioo (1 / 200 : ℝ) (199 / 200) ∧
        ω.2.2.2.2 ∈ Set.univ} := by ext ω; simp [E₀]
    rw [← hE0] at hmv; linarith [show (1881 / 2000 : ℝ) ≤ (P n).real E₀ by
      rw [hmv]; norm_num [mixWeights4]]
  have hw0_eq : ∀ n (ω : Ω n), ω.1 = 0 → ∀ i, W n ω (subsetEnum ((I₁ n)ᶜ) i) =
      stdNormQuantile (stratCoord (p₀ n) i ω.2.1 ω.2.2.2.1) := fun n ω h0 i ↦ by
    simp only [W, Finset.mem_compl.mp (subsetEnum_mem ((I₁ n)ᶜ) i), ↓reduceDIte, h0,
      subsetEquiv_symm_subsetEnum, quantMap4]
  have hz_eq1 : ∀ n (ω : Ω n), ω.1 = 1 → (fun i ↦ Z n ω (subsetEnum ((I₁ n)ᶜ) i)) =
      fun i ↦ stdNormQuantile (quantMap4 (q n) 1
        (stratCoord (p₀ n) i ω.2.1 ω.2.2.2.1)) := fun n ω h1 ↦ funext fun i ↦ by
    simp only [Z, W, Finset.mem_compl.mp (subsetEnum_mem ((I₁ n)ᶜ) i), ↓reduceIte, ↓reduceDIte, h1,
      subsetEquiv_symm_subsetEnum]
  refine ⟨Ω, inferInstance, P, Z, W, hP_prob, hI1_pos, hI0_pos, ?_,
    fun t _ ↦ thetaBoundingFun_pos (1 / 2) t,
    (antitone_thetaBoundingFun (by norm_num)).antitoneOn _, fun n ↦ by rw [hπ_eq n]; positivity, ?_,
    fun _ ↦ by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; rw [isSignalMixtureModel_def]
    have hm_s : Measurable (fun ω : Ω n ↦ ω.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hm_p0 : Measurable (fun ω : Ω n ↦ ω.2.1) := measurable_fst.comp measurable_snd
    have hW_meas : ∀ j : Fin (p n), Measurable (fun ω : Ω n ↦ W n ω j) := fun j ↦ by
      by_cases hj : j ∈ I₁ n
      · rw [show (fun ω : Ω n ↦ W n ω j) = fun ω ↦ stdNormQuantile (stratCoord (s n)
          ((subsetEquiv (I₁ n)).symm ⟨j, hj⟩) ω.2.2.1 ω.2.2.2.1) from
          funext fun ω ↦ by simp only [W, hj, ↓reduceDIte]]
        exact measurable_stdNormQuantile.comp (measurable_stratCoord_comp _ hm_s (hm_r n))
      · rw [show (fun ω : Ω n ↦ W n ω j) = fun ω ↦ stdNormQuantile (quantMap4 (q n) ω.1
          (stratCoord (p₀ n) ((subsetEquiv (I₁ n)ᶜ).symm ⟨j, Finset.mem_compl.mpr hj⟩)
            ω.2.1 ω.2.2.2.1)) from funext fun ω ↦ by simp only [W, hj, ↓reduceDIte]]
        exact measurable_stdNormQuantile.comp ((measurable_quantMap4 (q n)).comp
          (measurable_fst.prodMk (measurable_stratCoord_comp _ hm_p0 (hm_r n))))
    refine ⟨fun j ↦ ?_, hW_meas, fun j ↦ ?_, congrArg (P n).map (funext fun ω ↦ funext
        fun ⟨j, hj⟩ ↦ by simp [Z, Finset.mem_compl.mp hj]), fun j hj ↦ ?_⟩
    · by_cases hj : j ∈ I₁ n
      · rw [show (fun ω : Ω n ↦ Z n ω j) = fun ω ↦ A n + ω.2.2.2.2 from
          funext fun ω ↦ by simp [Z, hj]]
        exact measurable_const.add (hm_ξ n)
      · rw [show (fun ω : Ω n ↦ Z n ω j) = fun ω ↦ W n ω j from funext fun ω ↦ by simp [Z, hj]]
        exact hW_meas j
    · by_cases hj : j ∈ I₁ n
      · rw [show (fun ω : Ω n ↦ W n ω j) = fun ω ↦ stdNormQuantile (stratCoord (s n)
          ((subsetEquiv (I₁ n)).symm ⟨j, hj⟩) ω.2.2.1 ω.2.2.2.1) from
          funext fun ω ↦ by simp only [W, hj, ↓reduceDIte]]
        exact hasLaw_strat_second ⟨(hq_mem n).1.le, (hq_mem n).2.le⟩
          (hI0_pos n) (hI1_pos n) ((subsetEquiv (I₁ n)).symm ⟨j, hj⟩)
      · rw [show (fun ω : Ω n ↦ W n ω j) = fun ω ↦ stdNormQuantile (quantMap4 (q n) ω.1
          (stratCoord (p₀ n) ((subsetEquiv (I₁ n)ᶜ).symm ⟨j, Finset.mem_compl.mpr hj⟩)
            ω.2.1 ω.2.2.2.1)) from funext fun ω ↦ by simp only [W, hj, ↓reduceDIte]]
        exact hasLaw_quantMap4_strat (hq_mem n) (hI0_pos n) (hI1_pos n)
          ((subsetEquiv (I₁ n)ᶜ).symm ⟨j, Finset.mem_compl.mpr hj⟩)
    · have hξ_law := hasLaw_snd_mixMeas4 ⟨(hq_mem n).1.le, (hq_mem n).2.le⟩ (hI0_pos n) (hI1_pos n)
      have hm_add : Measurable (fun x : ℝ ↦ A n + 1 * x) :=
        measurable_const.add (measurable_const.mul measurable_id)
      rw [show (fun ω : Ω n ↦ Z n ω j) = (fun x : ℝ ↦ A n + 1 * x) ∘ (fun ω ↦ ω.2.2.2.2) from
          funext fun ω ↦ by simp [Z, hj]]
      refine ⟨(hm_add.comp (hm_ξ n)).aemeasurable, ?_⟩
      rw [← Measure.map_map hm_add (hm_ξ n), hξ_law.map_eq, gaussianReal_map_const_add_const_mul]
      simp [G]
  · simp_rw [hπ_eq]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  · intro n; dsimp [c₀, c]
    have hcard_lt : (p₀ n : ℝ) < (p n : ℝ) := by
      have : (0 : ℝ) < s n := Nat.cast_pos.mpr (hI1_pos n)
      have : (p₀ n : ℝ) + s n = p n := by
        exact_mod_cast (Finset.card_compl_add_card (I₁ n)).trans (Fintype.card_fin (p n))
      linarith
    have hmul : ∀ {m : ℕ}, 0 < m → (m : ℝ) * (60 / Real.sqrt m) = 60 * Real.sqrt m := fun hm ↦ by
      have hs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
      field_simp [hs.ne']; rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    change (p₀ n : ℝ) * (60 / Real.sqrt (p₀ n : ℝ)) < (p n : ℝ) * (60 / Real.sqrt (p n : ℝ))
    rw [hmul (hI0_pos n), hmul (hp_pos_all n)]
    linarith [Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hcard_lt]
  · intro n
    have hsub : {ω : Ω n | ENNReal.ofReal (c₀ n) <
        nullStat (fun i ↦ W n ω (subsetEnum ((I₁ n)ᶜ) i)) δ} ⊆
        {ω : Ω n | ω.1 = 0 ∧ ω.2.2.2.1 ∈ Set.Ioo (1 / 200 : ℝ) (199 / 200)}ᶜ :=
      fun ω hω ⟨h0, hr⟩ ↦ by
        have hr' : ω.2.2.2.1 ∈ Set.Ioo (1 / 200 : ℝ) (1 - 1 / 200) := ⟨hr.1, by linarith [hr.2]⟩
        have hle : nullStat (fun i ↦ W n ω (subsetEnum ((I₁ n)ᶜ) i)) δ ≤
            ENNReal.ofReal (30 / Real.sqrt (p₀ n)) := by
          rw [show (fun i ↦ W n ω (subsetEnum ((I₁ n)ᶜ) i)) =
            fun i ↦ stdNormQuantile (stratCoord (p₀ n) i ω.2.1 ω.2.2.2.1)
            from funext (hw0_eq n ω h0), nullStat_le_ofReal_iff (by positivity)]
          intro t ht; dsimp only [δ]; rw [thetaBoundingFun_def, ← Real.sqrt_eq_rpow]
          exact (strat_block_ratio_le (hI0_pos n) ω.2.1 (by norm_num) (by norm_num) hr' ht).trans
            (div_sqrt_200_le (hI0_pos n))
        exact absurd (hle.trans (ENNReal.ofReal_le_ofReal (by dsimp [c₀]; gcongr; norm_num)))
          (not_le.mpr hω)
    exact (measureReal_mono hsub (measure_ne_top (P n) _)).trans_lt
      ((hE₀_compl n).trans_lt (by norm_num))
  · intro n
    have hw1 : ∀ ω : Ω n, ∀ i, W n ω (subsetEnum (I₁ n) i) =
        stdNormQuantile (stratCoord (s n) i ω.2.2.1 ω.2.2.2.1) := fun ω i ↦ by
      simp only [W, subsetEnum_mem (I₁ n) i, ↓reduceDIte, subsetEquiv_symm_subsetEnum]
    have hsub : {ω : Ω n | ENNReal.ofReal (c n) < nullStat (W n ω) δ} ⊆
        {ω : Ω n | ω.1 = 0 ∧ ω.2.2.2.1 ∈ Set.Ioo (1 / 200 : ℝ) (199 / 200)}ᶜ :=
      fun ω hω ⟨h0, hr⟩ ↦ by
        have hr' : ω.2.2.2.1 ∈ Set.Ioo (1 / 200 : ℝ) (1 - 1 / 200) := ⟨hr.1, by linarith [hr.2]⟩
        have hle := stratCoord_split_nullStat_le (hp_pos_all n) (hI1_pos n) (hI0_pos n)
          ω.2.1 ω.2.2.1 (by norm_num) (by norm_num) hr' (hw0_eq n ω h0) (hw1 ω)
        have hc_eq : 4 / Real.sqrt ((1 / 200 : ℝ) * p n) ≤ c n := by
          dsimp [c]
          calc 4 / Real.sqrt ((1 / 200 : ℝ) * p n)
              = 2 * (2 / Real.sqrt ((1 / 200 : ℝ) * p n)) := by ring
            _ ≤ 2 * (30 / Real.sqrt (p n)) :=
                mul_le_mul_of_nonneg_left (div_sqrt_200_le (hp_pos_all n)) zero_le_two
            _ = 60 / Real.sqrt (p n) := by ring
        exact absurd (hle.trans (ENNReal.ofReal_le_ofReal hc_eq)) (not_le.mpr hω)
    exact (measureReal_mono hsub (measure_ne_top (P n) _)).trans_lt
      ((hE₀_compl n).trans_lt (by norm_num))
  · exact tendsto_sqrt_atTop.comp (hln.const_mul_atTop (by norm_num : (0 : ℝ) < 5 / 2))
  · have hmaj : Tendsto (fun n : ℕ ↦ 60 * Real.exp (-(1 / 8 : ℝ) * Real.log (n + 2 : ℝ)))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (hln.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8)))).const_mul 60
    refine squeeze_zero (fun n ↦ div_nonneg (mul_nonneg (by dsimp [c]; positivity)
      (thetaBoundingFun_pos (1 / 2) (τ n)).le) (by rw [hπ_eq n]; positivity)) (fun n ↦ ?_) hmaj
    set L := Real.log (n + 2 : ℝ)
    have hcp : c n / signalProp (p n) (I₁ n) = 60 * Real.exp ((1 / 2 : ℝ) * L) := by
      dsimp [c, p]; rw [hπ_eq n, div_inv_eq_mul]; push_cast
      have hx : (0 : ℝ) < n + 2 := by positivity
      have hrt : Real.sqrt ((n + 2 : ℝ) ^ 3) = (n + 2 : ℝ) * Real.sqrt (n + 2 : ℝ) := by
        rw [show (n + 2 : ℝ) ^ 3 = (n + 2 : ℝ) ^ 2 * (n + 2 : ℝ) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx.le]
      rw [hrt, div_mul_eq_mul_div, show 60 * (n + 2 : ℝ) ^ 2 / ((n + 2 : ℝ) * Real.sqrt (n + 2)) =
          60 * Real.sqrt (n + 2) by
          field_simp [hx.ne', (Real.sqrt_pos.mpr hx).ne']; rw [Real.sq_sqrt hx.le],
        Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]; dsimp [L]; ring_nf
    have hδ_le : δ (τ n) ≤ Real.exp (-(5 / 8 : ℝ) * L) := by
      have h1 : stdGaussianSurv (τ n) ≤ Real.exp (-(5 / 4 : ℝ) * L) := by
        refine (stdGaussianSurv_le_half_exp (hτ_pos n).le).trans ?_
        have hsq : τ n ^ 2 = (5 / 2 : ℝ) * L := by
          dsimp [τ]; exact Real.sq_sqrt (by linarith [hlog_ge n])
        rw [hsq, show -((5 / 2 : ℝ) * L) / 2 = -(5 / 4 : ℝ) * L by ring]
        linarith [Real.exp_pos (-(5 / 4 : ℝ) * L)]
      dsimp only [δ]; rw [thetaBoundingFun_def]
      calc (stdGaussianSurv (τ n)) ^ (1 / 2 : ℝ)
          ≤ (Real.exp (-(5 / 4 : ℝ) * L)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (stdGaussianSurv_nonneg _) h1 (by norm_num)
        _ = Real.exp (-(5 / 8 : ℝ) * L) := by rw [← Real.exp_mul]; ring_nf
    rw [mul_div_right_comm, hcp]
    calc 60 * Real.exp ((1 / 2 : ℝ) * L) * δ (τ n)
        ≤ 60 * Real.exp ((1 / 2 : ℝ) * L) * Real.exp (-(5 / 8 : ℝ) * L) := by gcongr
      _ = 60 * Real.exp (-(1 / 8 : ℝ) * L) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · have hG_eq : ∀ n, (G n).real (Set.Iic (τ n)) = stdGaussianSurv (A n - τ n) := fun n ↦ by
      rw [show (G n).real (Set.Iic (τ n)) = cdf (gaussianReal (A n) 1) (τ n) from
          (cdf_eq_real _ _).symm, cdf_gaussianReal_eq_cdf_zero_one (A n) one_ne_zero (τ n)]
      simp only [NNReal.coe_one, Real.sqrt_one, div_one]
      rw [show τ n - A n = -(A n - τ n) by ring, ← stdGaussianSurv_eq_cdf_neg]
    simp_rw [hG_eq]; refine tendsto_stdGaussianSurv_atTop.comp ?_
    simp_rw [show ∀ n, A n - τ n = (Real.sqrt 3 - Real.sqrt (5 / 2)) *
        Real.sqrt (Real.log (n + 2 : ℝ)) from fun n ↦ by
      dsimp [A, τ]; rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]; ring]
    exact (tendsto_sqrt_atTop.comp hln).const_mul_atTop
      (sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)))
  · intro htend
    have hev : ∀ᶠ n in atTop, (1 / 50 : ℝ) ≤ (P n).real {ω : Ω n | (1 : ℝ) <
        |empTailProp (fun i ↦ Z n ω (subsetEnum ((I₁ n)ᶜ) i)) (τ n) -
          2 * stdGaussianSurv (τ n)| / signalProp (p n) (I₁ n)} := by
      filter_upwards [hq_tend.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hsurv_ratio.eventually (eventually_gt_atTop (1 : ℝ))] with n hqn hratio
      have hτA := antitone_stdGaussianSurv (show τ n ≤ A n + 2 by
        linarith [Real.sqrt_le_sqrt (by linarith [hlog_ge n] :
          (5 / 2 : ℝ) * Real.log (n + 2 : ℝ) ≤ 3 * Real.log (n + 2 : ℝ))])
      have hratio_τ : (1 : ℝ) < 2 * stdGaussianSurv (τ n) / signalProp (p n) (I₁ n) := by
        have hπ_pos : 0 < signalProp (p n) (I₁ n) := by rw [hπ_eq n]; positivity
        exact hratio.trans_le (div_le_div_of_nonneg_right
          (by linarith [stdGaussianSurv_nonneg (A n + 2), hτA]) hπ_pos.le)
      let E₁ : Set (Ω n) := {ω | ω.1 = 1 ∧ ω.2.2.2.1 ∈ Set.Ioo (1 / 200 : ℝ) (199 / 200)}
      have hsub : E₁ ⊆ {ω : Ω n | (1 : ℝ) < |empTailProp (fun i ↦ Z n ω
          (subsetEnum ((I₁ n)ᶜ) i)) (τ n) - 2 * stdGaussianSurv (τ n)| /
            signalProp (p n) (I₁ n)} := fun ω ⟨h1, hr⟩ ↦ by
        have hemp0 : empTailProp (fun i ↦ Z n ω (subsetEnum ((I₁ n)ᶜ) i)) (τ n) = 0 := by
          rw [hz_eq1 n ω h1]
          exact (trunc_block4_bounds (hI0_pos n) ω.2.1 hr (hτ_pos n) (τ n)).1 le_rfl
        simp only [mem_ofPred_eq, hemp0, zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg two_pos.le (stdGaussianSurv_nonneg (τ n)))]
        exact hratio_τ
      have hmv := hP_evt n 1 Set.univ; simp only [probReal_univ, mul_one] at hmv
      have hE₁ : E₁ = {ω | ω.1 = 1 ∧ ω.2.2.2.1 ∈ Set.Ioo (1 / 200 : ℝ) (199 / 200) ∧
          ω.2.2.2.2 ∈ Set.univ} := by ext ω; simp [E₁]
      rw [← hE₁] at hmv
      exact (by dsimp [mixWeights4] at hmv; nlinarith : (1 / 50 : ℝ) ≤ (P n).real E₁).trans
        (measureReal_mono hsub (measure_ne_top (P n) _))
    have hle0 := ge_of_tendsto htend hev; norm_num at hle0
  · intro htend
    have hev : ∀ᶠ n in atTop, (P n).real {ω : Ω n |
        (1 - 1 / 2 : ℝ) * signalProp (p n) (I₁ n) < hatPiDelta (Z n ω) δ (c n)} ≤ 99 / 100 := by
      filter_upwards [hq_tend.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hsurv_ratio.eventually (eventually_gt_atTop (60 : ℝ))] with n hqn hratio
      have hπ_pos : 0 < signalProp (p n) (I₁ n) := by rw [hπ_eq n]; positivity
      have hp_pos := hp_pos_all n
      have h60A : 60 * signalProp (p n) (I₁ n) < stdGaussianSurv (A n + 2) :=
        (lt_div_iff₀ hπ_pos).mp hratio
      have hπ14 : signalProp (p n) (I₁ n) ≤ 1 / 4 := by
        rw [hπ_eq n, inv_le_iff_one_le_mul₀ (by positivity)]
        nlinarith [show (2 : ℝ) ≤ n + 2 from by exact_mod_cast (by omega : 2 ≤ n + 2)]
      have h2p0 : 2 / ((I₁ n)ᶜ.card : ℝ) ≤ 2 * signalProp (p n) (I₁ n) := by
        have h2 : (2 / (p₀ n : ℝ)) ≤ 4 / (p n : ℝ) := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hI0_pos n)) (Nat.cast_pos.mpr hp_pos)]
          linarith [hp₀_ge n]
        refine h2.trans ?_; rw [hπ_eq n]; dsimp [p]; push_cast
        have hn2 : (2 : ℝ) ≤ n + 2 := by exact_mod_cast (by omega : 2 ≤ n + 2)
        rw [div_le_iff₀ (by positivity)]; calc (4 : ℝ) ≤ 2 * (n + 2 : ℝ) := by linarith
          _ = 2 * ((n + 2 : ℝ) ^ 2)⁻¹ * (n + 2 : ℝ) ^ 3 := by field_simp
      have hc_lb : 3 * signalProp (p n) (I₁ n) ≤ (1 / 2) * c n := by
        have hrt : Real.sqrt ((n + 2 : ℝ) ^ 3) ≤ (n + 2 : ℝ) ^ 2 := by
          rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
          nlinarith [show (2 : ℝ) ≤ n + 2 from by exact_mod_cast (by omega : 2 ≤ n + 2)]
        rw [hπ_eq n, show c n = 60 / Real.sqrt ((n + 2 : ℝ) ^ 3) from by
          dsimp [c, p]; push_cast; rfl]
        have h30 : 3 * ((n + 2 : ℝ) ^ 2)⁻¹ ≤ 30 / Real.sqrt ((n + 2 : ℝ) ^ 3) := by
          rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
          calc 3 * ((n + 2 : ℝ) ^ 2)⁻¹ * Real.sqrt ((n + 2 : ℝ) ^ 3)
              ≤ 3 * ((n + 2 : ℝ) ^ 2)⁻¹ * (n + 2 : ℝ) ^ 2 := by gcongr
            _ = 3 := by field_simp
            _ ≤ 30 := by norm_num
        linarith [show 1 / 2 * (60 / Real.sqrt ((n + 2 : ℝ) ^ 3)) =
          30 / Real.sqrt ((n + 2 : ℝ) ^ 3) from by ring]
      let E₂ : Set (Ω n) := {ω | ω.1 = 1 ∧ ω.2.2.2.1 ∈ Set.Ioo (1 / 200 : ℝ) (199 / 200) ∧
        ω.2.2.2.2 ∈ Set.Icc (-2) 2}
      have hsub_compl : {ω : Ω n | (1 - 1 / 2 : ℝ) * signalProp (p n) (I₁ n) <
          hatPiDelta (Z n ω) δ (c n)} ⊆ E₂ᶜ := fun ω hω ⟨h1, hr, hξ⟩ ↦ by
        exact absurd (fixedAlpha_hatPiDelta_lt hp_pos ⟨⟨0, hp_pos⟩, by simp [I₁]⟩ (hI0_pos n)
          (hτ_ge12 n) (Real.sqrt_le_sqrt (by linarith [hlog_ge n])) (by dsimp [c]; positivity)
          hr hξ (hq_mem n).2 hc_lb hπ14 h2p0 h60A ω.2.1 (hz_eq1 n ω h1)
          fun j hj ↦ by simp only [Z, hj, ↓reduceIte]; rfl) (not_lt.mpr (le_of_lt hω))
      have hmeas_E₂ : MeasurableSet E₂ := (measurable_fst (measurableSet_singleton 1)).inter
        ((measurableSet_Ioo.preimage (hm_r n)).inter (measurableSet_Icc.preimage (hm_ξ n)))
      have hmv := hP_evt n 1 (Set.Icc (-2) 2)
      have hE₂_ge : (1 / 100 : ℝ) ≤ (P n).real E₂ := by
        dsimp [mixWeights4] at hmv; nlinarith [measureReal_gaussianReal_Icc_neg_two_two]
      exact (measureReal_mono hsub_compl (measure_ne_top (P n) _)).trans
        (by rw [probReal_compl_eq_one_sub hmeas_E₂]; linarith)
    have hle1 := le_of_tendsto htend hev; norm_num at hle1

end Papers.arxiv_2102_09053
