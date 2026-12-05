module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Singh, Justin Khim, "Optimal
   Binary Classification Beyond Accuracy", arXiv:2107.01777, https://arxiv.org/abs/2107.01777.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2107_01777.Defs
public import Papers.arxiv_2107_01777.EstimationError
public import Papers.arxiv_2107_01777.KNNBiasVariance
public import Papers.arxiv_2107_01777.KNNDefs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Numerical Experiments and Empirical Threshold-Optimization Algorithm

Formalization of all mathematical claims in Section 6 (Experiments 1 and 2, `main.tex:554-579`)
and Appendix D (Algorithm 1, `appendix.tex:864-907`) of Singh and Khim, *Optimal Binary
Classification Beyond Accuracy* (`arXiv:2107.01777`).

## Main declarations

- `uniformUnitInterval`: the uniform probability measure on `Set.Icc (0 : ℝ) 1`.
- `exp1Eta`, `exp1CMM`, `isCMM_exp1CMM`, `exp1_cmm_le_opt`, `exp1_stochastic_rtc_achieves_opt`,
  `exp1_deterministic_rtc_le_one_sixth`, `exp1_deterministic_rtc_achieves_one_sixth`,
  `erratum_exp1_deterministic_classifier_exceeds_one_sixth`: Experiment 1 optimality analysis,
  the sharp `1 / 6` ceiling for deterministic RTCs, and the deterministic non-RTC counterexample
  achieving the global optimum `25 / 144`.
- `exp2Eta1`, `exp2Eta2`, `exp2_overall_imbalance_eq`, `exp2_eta1_uci`,
  `exp2_eta2_no_nontrivial_uci`, `exp2_k_omega_rn_general`, `exp2_k_omega_rn`,
  `integral_knnRegressor_eq_integral_knnSmoothMean`, `exp2_eta2_knn_inconsistent_at_zero`:
  Experiment 2 class-imbalance comparison, UCI contrast, asymptotic scaling `k ∈ ω(r n)`, and
  inconsistency of the $k$NN regressor at `0` under `exp2Eta2`.
- `sweepKey`, `sweepPerm`, `sweepConfusionMatrix`, `sweepConfusionMatrix_zero`,
  `sweepConfusionMatrix_succ`, `sweepConfusionMatrix_last`, `sweepThreshold`,
  `exists_sweep_eq_empiricalConfusionMatrix_rtc`, `empiricalConfusionMatrix_rtc_range_ncard_le`,
  `empiricalConfusionMatrix_sweepThreshold`, `exists_empirical_rtc_opt_among_n_plus_one_candidates`,
  `ae_sampleMeasure_sweep_valid`: the $n + 1$-candidate lexicographic sweep algorithm, its $O(1)$
  incremental recurrence, exactness, global empirical optimality, and almost-sure validity under
  `sampleMeasure`.

## Source correspondence

- Experiment 1: `main.tex:554-567`.
- Experiment 2: `main.tex:572-579`.
- Appendix D empirical threshold sweep: `appendix.tex:864-907` (`app:computation`,
  `alg:threshold_selection`).

## Formalization Notes

- In `main.tex:566` (Experiment 1), the paper states that $M(C) = \mathrm{TP} \cdot \mathrm{TN}
  = 25 / 144$ is achievable only by a stochastic classifier and that deterministic classifiers
  achieve at most $1 / 6 < 25 / 144$. Because $\eta \equiv 1/2$ on $[1/3, 2/3)$, the deterministic
  non-RTC classifier predicting class `1` on $[1/3, 1/2) \cup [2/3, 1]$ achieves $25 / 144 > 1 / 6$
  (`erratum_exp1_deterministic_classifier_exceeds_one_sixth`). The sharp ceiling $1 / 6$ holds
  specifically for deterministic RTCs (`exp1_deterministic_rtc_le_one_sixth`).
-/

public section

namespace Papers.arxiv_2107_01777

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### Uniform Probability Measure on `[0, 1]` and Finite-Index Counting Helper -/

section UniformUnitInterval

/-- The uniform probability measure on the compact unit interval `Set.Icc (0 : ℝ) 1`. -/
noncomputable def uniformUnitInterval : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap Subtype.val uniformIcc

theorem uniformUnitInterval_def :
    uniformUnitInterval = Measure.comap Subtype.val uniformIcc := by rfl

theorem map_coe_uniformUnitInterval :
    Measure.map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) uniformUnitInterval = uniformIcc := by
  rw [uniformUnitInterval_def, map_comap_subtype_coe measurableSet_Icc,
    uniformIcc_def, Measure.restrict_restrict measurableSet_Icc, Set.inter_self]

instance instIsProbabilityMeasureUniformUnitInterval :
    IsProbabilityMeasure uniformUnitInterval where
  measure_univ := by
    have h := Measure.map_apply (μ := uniformUnitInterval) measurable_subtype_coe MeasurableSet.univ
    rw [map_coe_uniformUnitInterval] at h
    simpa using h.symm

theorem uniformUnitInterval_real_preimage {S : Set ℝ} (hS : MeasurableSet S) :
    uniformUnitInterval.real (Subtype.val ⁻¹' S) = uniformIcc.real S := by
  rw [measureReal_def, measureReal_def, ← map_coe_uniformUnitInterval,
    Measure.map_apply measurable_subtype_coe hS]

private lemma uniformUnitInterval_real_preimage_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    uniformUnitInterval.real (Subtype.val ⁻¹' Set.Ico a b) = b - a := by
  rw [uniformUnitInterval_real_preimage measurableSet_Ico, uniformIcc_def, measureReal_def,
    Measure.restrict_apply measurableSet_Ico]
  have hinter : Set.Ico a b ∩ Set.Icc (0 : ℝ) 1 = Set.Ico a b :=
    Set.inter_eq_left.mpr fun x hx => ⟨ha.trans hx.1, hx.2.le.trans hb⟩
  rw [hinter, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem integral_uniformUnitInterval_comp {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x : Set.Icc (0 : ℝ) 1, f x.1 ∂uniformUnitInterval = ∫ x in (0 : ℝ)..1, f x := by
  calc
    ∫ x : Set.Icc (0 : ℝ) 1, f x.1 ∂uniformUnitInterval
        = ∫ x : ℝ, f x ∂(Measure.map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) uniformUnitInterval) :=
          (integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ x : ℝ, f x ∂uniformIcc := by rw [map_coe_uniformUnitInterval]
    _ = ∫ x in Set.Icc (0 : ℝ) 1, f x ∂volume := by rw [uniformIcc_def]
    _ = ∫ x in Set.Ioc (0 : ℝ) 1, f x ∂volume := integral_Icc_eq_integral_Ioc
    _ = ∫ x in (0 : ℝ)..1, f x := (intervalIntegral.integral_of_le zero_le_one).symm

private lemma card_fin_filter_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun l : Fin n => l.val < m).card = m := by
  have hmap : (Finset.univ.filter fun l : Fin n => l.val < m) =
      (Finset.range m).attach.map
        ⟨fun a => ⟨a.1, lt_of_lt_of_le (Finset.mem_range.mp a.2) hm⟩,
          fun _ _ h => Subtype.ext (Fin.mk.inj h)⟩ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach]
    exact ⟨fun hl => ⟨⟨l.val, Finset.mem_range.mpr hl⟩, rfl⟩,
      fun ⟨a, ha⟩ => ha ▸ Finset.mem_range.mp a.2⟩
  rw [hmap, Finset.card_map, Finset.card_attach, Finset.card_range]

end UniformUnitInterval

/-! ### Part 1: Experiment 1 (`main.tex:554-567`) and Deterministic Classifier Counterexample -/

section Experiment1

/-- Piecewise-constant regression function on `[0, 1]` taking values `0` on `[0, 1/3)`,
`1/2` on `[1/3, 2/3)`, and `1` on `[2/3, 1]`. -/
noncomputable def exp1Eta (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  if x.1 < 1 / 3 then 0 else if x.1 < 2 / 3 then 1 / 2 else 1

theorem exp1Eta_def (x : Set.Icc (0 : ℝ) 1) :
    exp1Eta x = if x.1 < 1 / 3 then 0 else if x.1 < 2 / 3 then 1 / 2 else 1 := by rfl

theorem exp1Eta_eq_indicator (x : Set.Icc (0 : ℝ) 1) :
    exp1Eta x =
      (1 / 2 : ℝ) * (if 1 / 3 ≤ x.1 ∧ x.1 < 2 / 3 then 1 else 0) +
        (if 2 / 3 ≤ x.1 then 1 else 0) := by
  rw [exp1Eta_def]
  by_cases h1 : x.1 < 1 / 3
  · have ha : ¬ (1 / 3 ≤ x.1 ∧ x.1 < 2 / 3) := fun h => by linarith [h.1]
    have hb : ¬ (2 / 3 ≤ x.1) := by linarith
    rw [ite_eq_left_iff.mpr fun hn => absurd h1 hn,
      ite_eq_right_iff.mpr fun hp => absurd hp ha,
      ite_eq_right_iff.mpr fun hp => absurd hp hb]
    ring
  · by_cases h2 : x.1 < 2 / 3
    · have ha : 1 / 3 ≤ x.1 ∧ x.1 < 2 / 3 := ⟨not_lt.mp h1, h2⟩
      have hb : ¬ (2 / 3 ≤ x.1) := by linarith
      rw [ite_eq_right_iff.mpr fun hp => absurd hp h1,
        ite_eq_left_iff.mpr fun hn => absurd h2 hn,
        ite_eq_left_iff.mpr fun hn => absurd ha hn,
        ite_eq_right_iff.mpr fun hp => absurd hp hb]
      ring
    · have ha : ¬ (1 / 3 ≤ x.1 ∧ x.1 < 2 / 3) := fun h => h2 h.2
      have hb : 2 / 3 ≤ x.1 := not_lt.mp h2
      rw [ite_eq_right_iff.mpr fun hp => absurd hp h1,
        ite_eq_right_iff.mpr fun hp => absurd hp h2,
        ite_eq_right_iff.mpr fun hp => absurd hp ha,
        ite_eq_left_iff.mpr fun hn => absurd hb hn]
      ring

@[fun_prop]
theorem measurable_exp1Eta : Measurable exp1Eta := by
  have heq : exp1Eta = fun x : Set.Icc (0 : ℝ) 1 =>
      if x.1 < 1 / 3 then (0 : ℝ) else if x.1 < 2 / 3 then 1 / 2 else 1 := funext exp1Eta_def
  rw [heq]
  exact Measurable.ite (measurable_subtype_coe measurableSet_Iio) measurable_const
    (Measurable.ite (measurable_subtype_coe measurableSet_Iio) measurable_const measurable_const)

theorem exp1Eta_mem_Icc (x : Set.Icc (0 : ℝ) 1) : exp1Eta x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [exp1Eta_def]
  split_ifs <;> constructor <;> norm_num

/-- Confusion matrix measure `C ↦ C.tp * C.tn`. -/
def exp1CMM (C : ConfusionMatrix) : ℝ := C.tp * C.tn

@[simp]
theorem exp1CMM_apply (C : ConfusionMatrix) : exp1CMM C = C.tp * C.tn := by rfl

/-- `C ↦ C.tp * C.tn` is a valid confusion matrix measure. -/
theorem isCMM_exp1CMM : IsCMM exp1CMM := by
  rw [isCMM_def]
  intro C ε₁ ε₂ h₁₀ _ h₂₀ _
  simp only [exp1CMM_apply, ConfusionMatrix.correct_tp, ConfusionMatrix.correct_tn]
  nlinarith [C.tp_nonneg, C.tn_nonneg]

private noncomputable def exp1A1 : Set (Set.Icc (0 : ℝ) 1) :=
  Subtype.val ⁻¹' Set.Iio (1 / 3 : ℝ)
private noncomputable def exp1A2 : Set (Set.Icc (0 : ℝ) 1) :=
  Subtype.val ⁻¹' Set.Ico (1 / 3 : ℝ) (2 / 3 : ℝ)
private noncomputable def exp1A3 : Set (Set.Icc (0 : ℝ) 1) :=
  Subtype.val ⁻¹' Set.Ici (2 / 3 : ℝ)

private lemma measurableSet_exp1A1 : MeasurableSet exp1A1 :=
  measurable_subtype_coe measurableSet_Iio
private lemma measurableSet_exp1A2 : MeasurableSet exp1A2 :=
  measurable_subtype_coe measurableSet_Ico
private lemma measurableSet_exp1A3 : MeasurableSet exp1A3 :=
  measurable_subtype_coe measurableSet_Ici

private lemma exp1Eta_of_mem_A1 {x : Set.Icc (0 : ℝ) 1} (hx : x ∈ exp1A1) : exp1Eta x = 0 := by
  have h : x.1 < 1 / 3 := hx
  rw [exp1Eta_def, ite_eq_left_iff.mpr fun hn => absurd h hn]

private lemma exp1Eta_of_mem_A2 {x : Set.Icc (0 : ℝ) 1} (hx : x ∈ exp1A2) :
    exp1Eta x = 1 / 2 := by
  have h1 : 1 / 3 ≤ x.1 := hx.1
  have h2 : x.1 < 2 / 3 := hx.2
  rw [exp1Eta_def]; split_ifs <;> linarith

private lemma exp1Eta_of_mem_A3 {x : Set.Icc (0 : ℝ) 1} (hx : x ∈ exp1A3) : exp1Eta x = 1 := by
  have h : 2 / 3 ≤ x.1 := hx
  rw [exp1Eta_def]; split_ifs <;> linarith

private lemma uniformUnitInterval_real_exp1A1 : uniformUnitInterval.real exp1A1 = 1 / 3 := by
  rw [exp1A1, uniformUnitInterval_real_preimage measurableSet_Iio,
    uniformIcc_real_Iio ⟨by norm_num, by norm_num⟩]

private lemma uniformUnitInterval_real_exp1A2 : uniformUnitInterval.real exp1A2 = 1 / 3 := by
  rw [exp1A2, uniformUnitInterval_real_preimage_Ico (by norm_num) (by norm_num) (by norm_num)]
  norm_num

private lemma uniformUnitInterval_real_exp1A3 : uniformUnitInterval.real exp1A3 = 1 / 3 := by
  rw [exp1A3, uniformUnitInterval_real_preimage measurableSet_Ici,
    uniformIcc_real_Ici ⟨by norm_num, by norm_num⟩]
  norm_num

private lemma integral_exp1_split {f : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf : Integrable f uniformUnitInterval) :
    ∫ x, f x ∂uniformUnitInterval =
      (∫ x in exp1A1, f x ∂uniformUnitInterval) +
        (∫ x in exp1A2, f x ∂uniformUnitInterval) +
        (∫ x in exp1A3, f x ∂uniformUnitInterval) := by
  have hd12 : Disjoint exp1A1 exp1A2 := Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ => by
    have : x.1 < 1 / 3 := h1; have : 1 / 3 ≤ x.1 := h2.1; linarith
  have hd123 : Disjoint (exp1A1 ∪ exp1A2) exp1A3 := Set.disjoint_iff.mpr fun x ⟨h12, h3⟩ => by
    have h3' : 2 / 3 ≤ x.1 := h3
    rcases h12 with h1 | h2
    · have : x.1 < 1 / 3 := h1; linarith
    · have : x.1 < 2 / 3 := h2.2; linarith
  have hunion : (exp1A1 ∪ exp1A2) ∪ exp1A3 = Set.univ := by
    ext x
    simp only [exp1A1, exp1A2, exp1A3, Set.mem_union, Set.mem_preimage, Set.mem_Iio, Set.mem_Ico,
      Set.mem_Ici, Set.mem_univ, iff_true]
    by_cases h1 : x.1 < 1 / 3
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x.1 < 2 / 3
      · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
      · exact Or.inr (not_lt.mp h2)
  rw [← setIntegral_univ, ← hunion,
    setIntegral_union hd123 measurableSet_exp1A3 hf.integrableOn hf.integrableOn,
    setIntegral_union hd12 measurableSet_exp1A2 hf.integrableOn hf.integrableOn]

private lemma exp1_tp_tn_eq (s : StochasticClassifier (Set.Icc (0 : ℝ) 1)) :
    let a := ∫ x in exp1A1, s x ∂uniformUnitInterval
    let b := ∫ x in exp1A2, s x ∂uniformUnitInterval
    let c := ∫ x in exp1A3, s x ∂uniformUnitInterval
    let C := confusionMatrixOf uniformUnitInterval exp1Eta measurable_exp1Eta exp1Eta_mem_Icc s
    C.tp = b / 2 + c ∧ C.tn = 1 / 2 - a - b / 2 ∧
      a ∈ Set.Icc (0 : ℝ) (1 / 3) ∧ b ∈ Set.Icc (0 : ℝ) (1 / 3) ∧ c ∈ Set.Icc (0 : ℝ) (1 / 3) := by
  intro a b c C
  have hs_int : Integrable s uniformUnitInterval := s.integrable uniformUnitInterval
  have htp_int : Integrable (fun x => exp1Eta x * s x) uniformUnitInterval :=
    Integrable.of_mem_Icc 0 1 (measurable_exp1Eta.mul s.measurable).aemeasurable
      (ae_of_all _ fun x => ⟨mul_nonneg (exp1Eta_mem_Icc x).1 (s.nonneg x),
        (mul_le_of_le_one_left (s.nonneg x) (exp1Eta_mem_Icc x).2).trans (s.le_one x)⟩)
  have htn_int : Integrable (fun x => (1 - exp1Eta x) * (1 - s x)) uniformUnitInterval :=
    Integrable.of_mem_Icc 0 1
      ((measurable_const.sub measurable_exp1Eta).mul
        (measurable_const.sub s.measurable)).aemeasurable
      (ae_of_all _ fun x =>
        ⟨mul_nonneg (sub_nonneg.mpr (exp1Eta_mem_Icc x).2) (sub_nonneg.mpr (s.le_one x)),
          (mul_le_of_le_one_left (sub_nonneg.mpr (s.le_one x))
            (sub_le_self 1 (exp1Eta_mem_Icc x).1)).trans (sub_le_self 1 (s.nonneg x))⟩)
  have htp1 : ∫ x in exp1A1, exp1Eta x * s x ∂uniformUnitInterval = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [exp1Eta_of_mem_A1 hx, zero_mul]
  have htp2 : ∫ x in exp1A2, exp1Eta x * s x ∂uniformUnitInterval = b / 2 := by
    rw [setIntegral_congr_fun measurableSet_exp1A2 fun x hx => by rw [exp1Eta_of_mem_A2 hx],
      integral_const_mul]
    dsimp only [b]; ring
  have htp3 : ∫ x in exp1A3, exp1Eta x * s x ∂uniformUnitInterval = c :=
    setIntegral_congr_fun measurableSet_exp1A3 fun x hx => by rw [exp1Eta_of_mem_A3 hx, one_mul]
  have htp : C.tp = b / 2 + c := by
    dsimp only [C]
    rw [confusionMatrixOf_tp, integral_exp1_split htp_int, htp1, htp2, htp3, zero_add]
  have htn1 : ∫ x in exp1A1, (1 - exp1Eta x) * (1 - s x) ∂uniformUnitInterval = 1 / 3 - a := by
    rw [setIntegral_congr_fun measurableSet_exp1A1 fun x hx => by
        rw [exp1Eta_of_mem_A1 hx, sub_zero, one_mul],
      integral_sub (integrable_const (1 : ℝ)).integrableOn hs_int.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, uniformUnitInterval_real_exp1A1]
  have htn2 : ∫ x in exp1A2, (1 - exp1Eta x) * (1 - s x) ∂uniformUnitInterval = 1 / 6 - b / 2 := by
    have hcongr : ∫ x in exp1A2, (1 - exp1Eta x) * (1 - s x) ∂uniformUnitInterval =
        ∫ x in exp1A2, (1 / 2 : ℝ) * (1 - s x) ∂uniformUnitInterval :=
      setIntegral_congr_fun measurableSet_exp1A2 fun x hx => by
        rw [exp1Eta_of_mem_A2 hx]; ring
    rw [hcongr, integral_const_mul,
      integral_sub (integrable_const (1 : ℝ)).integrableOn hs_int.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, uniformUnitInterval_real_exp1A2]
    dsimp only [b]; ring
  have htn3 : ∫ x in exp1A3, (1 - exp1Eta x) * (1 - s x) ∂uniformUnitInterval = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      rw [exp1Eta_of_mem_A3 hx, sub_self, zero_mul]
  have htn : C.tn = 1 / 2 - a - b / 2 := by
    dsimp only [C]
    rw [confusionMatrixOf_tn, integral_exp1_split htn_int, htn1, htn2, htn3]; ring
  have hbdd : ∀ A : Set (Set.Icc (0 : ℝ) 1),
      uniformUnitInterval.real A = 1 / 3 →
      (∫ x in A, s x ∂uniformUnitInterval) ∈ Set.Icc (0 : ℝ) (1 / 3) := fun A hA => by
    refine ⟨integral_nonneg fun x => s.nonneg x, ?_⟩
    calc
      ∫ x in A, s x ∂uniformUnitInterval
          ≤ ∫ _ in A, (1 : ℝ) ∂uniformUnitInterval :=
            integral_mono hs_int.integrableOn (integrable_const (1 : ℝ)).integrableOn s.le_one
      _ = 1 / 3 := by simp [hA]
  exact ⟨htp, htn, hbdd exp1A1 uniformUnitInterval_real_exp1A1,
    hbdd exp1A2 uniformUnitInterval_real_exp1A2, hbdd exp1A3 uniformUnitInterval_real_exp1A3⟩

/-- Global upper bound `exp1CMM ≤ 25 / 144` over all stochastic classifiers on `[0, 1]`. -/
theorem exp1_cmm_le_opt (s : StochasticClassifier (Set.Icc (0 : ℝ) 1)) :
    exp1CMM (confusionMatrixOf uniformUnitInterval exp1Eta measurable_exp1Eta exp1Eta_mem_Icc s) ≤
      25 / 144 := by
  obtain ⟨htp, htn, ha, _, hc⟩ := exp1_tp_tn_eq s
  set C := confusionMatrixOf uniformUnitInterval exp1Eta measurable_exp1Eta exp1Eta_mem_Icc s
  rw [exp1CMM_apply]
  have hsum : C.tp + C.tn ≤ 5 / 6 := by linarith [ha.1, hc.2]
  have hnn : 0 ≤ C.tp + C.tn := add_nonneg C.tp_nonneg C.tn_nonneg
  nlinarith [sq_nonneg (C.tp - C.tn)]

private lemma exp1_rtc_tp_tn {p t : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let s := rtc p t hp ht exp1Eta measurable_exp1Eta
    let C := confusionMatrixOf uniformUnitInterval exp1Eta measurable_exp1Eta exp1Eta_mem_Icc s
    C.tp = rtcScore p t id (1 / 2) / 6 + rtcScore p t id 1 / 3 ∧
    C.tn = 1 / 2 - rtcScore p t id 0 / 3 - rtcScore p t id (1 / 2) / 6 := by
  intro s C
  obtain ⟨htp, htn, _, _, _⟩ := exp1_tp_tn_eq s
  have ha : ∫ x in exp1A1, s x ∂uniformUnitInterval = rtcScore p t id 0 / 3 := by
    have hcongr : ∫ x in exp1A1, s x ∂uniformUnitInterval =
        ∫ _ in exp1A1, rtcScore p t id 0 ∂uniformUnitInterval :=
      setIntegral_congr_fun measurableSet_exp1A1 fun x hx => by
        rw [rtc_apply, rtcScore_def, exp1Eta_of_mem_A1 hx, rtcScore_def]; rfl
    rw [hcongr, setIntegral_const, smul_eq_mul, uniformUnitInterval_real_exp1A1]; ring
  have hb : ∫ x in exp1A2, s x ∂uniformUnitInterval = rtcScore p t id (1 / 2) / 3 := by
    have hcongr : ∫ x in exp1A2, s x ∂uniformUnitInterval =
        ∫ _ in exp1A2, rtcScore p t id (1 / 2) ∂uniformUnitInterval :=
      setIntegral_congr_fun measurableSet_exp1A2 fun x hx => by
        rw [rtc_apply, rtcScore_def, exp1Eta_of_mem_A2 hx, rtcScore_def]; rfl
    rw [hcongr, setIntegral_const, smul_eq_mul, uniformUnitInterval_real_exp1A2]; ring
  have hc : ∫ x in exp1A3, s x ∂uniformUnitInterval = rtcScore p t id 1 / 3 := by
    have hcongr : ∫ x in exp1A3, s x ∂uniformUnitInterval =
        ∫ _ in exp1A3, rtcScore p t id 1 ∂uniformUnitInterval :=
      setIntegral_congr_fun measurableSet_exp1A3 fun x hx => by
        rw [rtc_apply, rtcScore_def, exp1Eta_of_mem_A3 hx, rtcScore_def]; rfl
    rw [hcongr, setIntegral_const, smul_eq_mul, uniformUnitInterval_real_exp1A3]; ring
  rw [hb, hc] at htp
  rw [ha, hb] at htn
  exact ⟨by linarith, by linarith⟩

/-- The stochastic RTC with `p = 1/2` and `t = 1/2` achieves the exact global optimum
`exp1CMM = 25 / 144` with `tp = 5/12` and `tn = 5/12`. -/
theorem exp1_stochastic_rtc_achieves_opt :
    let hp : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let s := rtc (1 / 2) (1 / 2) hp hp exp1Eta measurable_exp1Eta
    let C := confusionMatrixOf uniformUnitInterval exp1Eta measurable_exp1Eta exp1Eta_mem_Icc s
    C.tp = 5 / 12 ∧ C.tn = 5 / 12 ∧ exp1CMM C = 25 / 144 := by
  intro hp s C
  obtain ⟨htp, htn⟩ := exp1_rtc_tp_tn hp hp
  have h0 : rtcScore (1 / 2) (1 / 2) id 0 = 0 := rtcScore_of_lt (by norm_num)
  have h12 : rtcScore (1 / 2) (1 / 2) id (1 / 2) = 1 / 2 := rtcScore_of_eq rfl
  have h1 : rtcScore (1 / 2) (1 / 2) id 1 = 1 := rtcScore_of_gt (by norm_num)
  rw [h12, h1] at htp
  rw [h0, h12] at htn
  refine ⟨by linarith, by linarith, ?_⟩
  rw [exp1CMM_apply, htp, htn]; norm_num

/-- Every deterministic RTC on `exp1Eta` achieves at most `1 / 6 < 25 / 144`. -/
theorem exp1_deterministic_rtc_le_one_sixth {p t : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hdet : (rtc p t hp ht exp1Eta measurable_exp1Eta).IsDeterministic) :
    exp1CMM (confusionMatrixOf uniformUnitInterval exp1Eta measurable_exp1Eta exp1Eta_mem_Icc
      (rtc p t hp ht exp1Eta measurable_exp1Eta)) ≤ 1 / 6 := by
  obtain ⟨htp, htn⟩ := exp1_rtc_tp_tn hp ht
  have hx1 : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ exp1A1 := by
    change (0 : ℝ) < 1 / 3; norm_num
  have hx2 : (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ exp1A2 := by
    change 1 / 3 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 2 / 3; norm_num
  have hx3 : (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) ∈ exp1A3 := by
    change (2 / 3 : ℝ) ≤ 1; norm_num
  have hs1 : rtcScore p t id 0 = 0 ∨ rtcScore p t id 0 = 1 := by
    have h := (StochasticClassifier.isDeterministic_def _).mp hdet ⟨0, le_rfl, zero_le_one⟩
    have heq : rtc p t hp ht exp1Eta measurable_exp1Eta ⟨0, le_rfl, zero_le_one⟩ =
        rtcScore p t id 0 := by
      rw [rtc_apply, rtcScore_def, exp1Eta_of_mem_A1 hx1, rtcScore_def]; rfl
    rwa [heq] at h
  have hs2 : rtcScore p t id (1 / 2) = 0 ∨ rtcScore p t id (1 / 2) = 1 := by
    have h := (StochasticClassifier.isDeterministic_def _).mp hdet
      ⟨1 / 2, by norm_num, by norm_num⟩
    have heq : rtc p t hp ht exp1Eta measurable_exp1Eta ⟨1 / 2, by norm_num, by norm_num⟩ =
        rtcScore p t id (1 / 2) := by
      rw [rtc_apply, rtcScore_def, exp1Eta_of_mem_A2 hx2, rtcScore_def]; rfl
    rwa [heq] at h
  have hs3 : rtcScore p t id 1 = 0 ∨ rtcScore p t id 1 = 1 := by
    have h := (StochasticClassifier.isDeterministic_def _).mp hdet ⟨1, zero_le_one, le_rfl⟩
    have heq : rtc p t hp ht exp1Eta measurable_exp1Eta ⟨1, zero_le_one, le_rfl⟩ =
        rtcScore p t id 1 := by
      rw [rtc_apply, rtcScore_def, exp1Eta_of_mem_A3 hx3, rtcScore_def]; rfl
    rwa [heq] at h
  rw [exp1CMM_apply, htp, htn]
  rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;> rcases hs3 with h3 | h3 <;>
    rw [h1, h2, h3] <;> norm_num

/-- Deterministic RTCs with `(p, t) = (0, 1/2)` and `(p, t) = (1, 1/2)` attain the sharp
deterministic-RTC ceiling `1 / 6`. -/
theorem exp1_deterministic_rtc_achieves_one_sixth :
    let hp0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    let hp1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    let ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    (rtc 0 (1 / 2) hp0 ht exp1Eta measurable_exp1Eta).IsDeterministic ∧
    (rtc 1 (1 / 2) hp1 ht exp1Eta measurable_exp1Eta).IsDeterministic ∧
    exp1CMM (confusionMatrixOf uniformUnitInterval exp1Eta measurable_exp1Eta exp1Eta_mem_Icc
      (rtc 0 (1 / 2) hp0 ht exp1Eta measurable_exp1Eta)) = 1 / 6 ∧
    exp1CMM (confusionMatrixOf uniformUnitInterval exp1Eta measurable_exp1Eta exp1Eta_mem_Icc
      (rtc 1 (1 / 2) hp1 ht exp1Eta measurable_exp1Eta)) = 1 / 6 := by
  intro hp0 hp1 ht
  have hdet : ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1), (p = 0 ∨ p = 1) →
      (rtc p (1 / 2) hp ht exp1Eta measurable_exp1Eta).IsDeterministic := fun p hp hp01 => by
    rw [StochasticClassifier.isDeterministic_def]
    intro x; rw [rtc_apply, rtcScore_def]; split_ifs <;> simp [hp01]
  obtain ⟨htp0, htn0⟩ := exp1_rtc_tp_tn hp0 ht
  obtain ⟨htp1, htn1⟩ := exp1_rtc_tp_tn hp1 ht
  refine ⟨hdet 0 hp0 (Or.inl rfl), hdet 1 hp1 (Or.inr rfl), ?_, ?_⟩
  · have h0 : rtcScore 0 (1 / 2) id 0 = 0 := rtcScore_of_lt (by norm_num)
    have h12 : rtcScore 0 (1 / 2) id (1 / 2) = 0 := rtcScore_of_eq rfl
    have h1 : rtcScore 0 (1 / 2) id 1 = 1 := rtcScore_of_gt (by norm_num)
    rw [exp1CMM_apply, htp0, htn0, h0, h12, h1]; norm_num
  · have h0 : rtcScore 1 (1 / 2) id 0 = 0 := rtcScore_of_lt (by norm_num)
    have h12 : rtcScore 1 (1 / 2) id (1 / 2) = 1 := rtcScore_of_eq rfl
    have h1 : rtcScore 1 (1 / 2) id 1 = 1 := rtcScore_of_gt (by norm_num)
    rw [exp1CMM_apply, htp1, htn1, h0, h12, h1]; norm_num

/-- Counterexample showing that a deterministic non-RTC classifier on `[0, 1]` achieves the
global optimum `25 / 144 > 1 / 6` for `exp1Eta` and `exp1CMM` by splitting `[1/3, 2/3)` in half. -/
theorem erratum_exp1_deterministic_classifier_exceeds_one_sixth :
    ∃ s : StochasticClassifier (Set.Icc (0 : ℝ) 1),
      s.IsDeterministic ∧
      exp1CMM (confusionMatrixOf uniformUnitInterval exp1Eta measurable_exp1Eta exp1Eta_mem_Icc s) =
        25 / 144 ∧
      (1 / 6 : ℝ) <
        exp1CMM (confusionMatrixOf uniformUnitInterval exp1Eta measurable_exp1Eta
          exp1Eta_mem_Icc s) := by
  let A : Set (Set.Icc (0 : ℝ) 1) :=
    Subtype.val ⁻¹' (Set.Ico (1 / 3 : ℝ) (1 / 2 : ℝ) ∪ Set.Ici (2 / 3 : ℝ))
  have hA : MeasurableSet A :=
    measurable_subtype_coe (measurableSet_Ico.union measurableSet_Ici)
  let s := StochasticClassifier.ofSet A hA
  refine ⟨s, StochasticClassifier.isDeterministic_ofSet A hA, ?_⟩
  obtain ⟨htp, htn, _, _, _⟩ := exp1_tp_tn_eq s
  have ha : ∫ x in exp1A1, s x ∂uniformUnitInterval = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hx' : x.1 < 1 / 3 := hx
    have hnot : x ∉ A := by
      simp only [A, Set.mem_preimage, Set.mem_union, Set.mem_Ico, Set.mem_Ici, not_or, not_and,
        not_le]
      exact ⟨fun h => by linarith, by linarith⟩
    simp [s, StochasticClassifier.ofSet_apply, hnot]
  have hb : ∫ x in exp1A2, s x ∂uniformUnitInterval = 1 / 6 := by
    have hinter : exp1A2 ∩ A = Subtype.val ⁻¹' Set.Ico (1 / 3 : ℝ) (1 / 2 : ℝ) := by
      ext x
      simp only [exp1A2, A, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union, Set.mem_Ico,
        Set.mem_Ici]
      exact ⟨fun ⟨_, h⟩ => h.elim id (fun h5 => by linarith),
        fun h => ⟨⟨h.1, by linarith [h.2]⟩, Or.inl h⟩⟩
    have hcongr : ∫ x in exp1A2, s x ∂uniformUnitInterval =
        ∫ x in exp1A2, A.indicator (fun _ => (1 : ℝ)) x ∂uniformUnitInterval :=
      setIntegral_congr_fun measurableSet_exp1A2 fun x _ => StochasticClassifier.ofSet_apply A hA x
    rw [hcongr, setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, hinter,
      uniformUnitInterval_real_preimage_Ico (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hc : ∫ x in exp1A3, s x ∂uniformUnitInterval = 1 / 3 := by
    have hcongr : ∫ x in exp1A3, s x ∂uniformUnitInterval =
        ∫ _ in exp1A3, (1 : ℝ) ∂uniformUnitInterval :=
      setIntegral_congr_fun measurableSet_exp1A3 fun x hx => by
        have hmem : x ∈ A := Or.inr hx
        simp [s, StochasticClassifier.ofSet_apply, hmem]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, uniformUnitInterval_real_exp1A3]
  rw [hb, hc] at htp
  rw [ha, hb] at htn
  have hval :
      exp1CMM (confusionMatrixOf uniformUnitInterval exp1Eta measurable_exp1Eta exp1Eta_mem_Icc s) =
        25 / 144 := by
    rw [exp1CMM_apply, htp, htn]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end Experiment1

/-! ### Part 2: Experiment 2 (`main.tex:572-579`) — UCI vs. Non-Uniform Class Imbalance -/

section Experiment2

/-- Uniformly class-imbalanced linear regression function `x ↦ r * (1 - x)` on `[0, 1]`. -/
def exp2Eta1 (r : ℝ) (x : Set.Icc (0 : ℝ) 1) : ℝ := r * (1 - x.1)

@[simp]
theorem exp2Eta1_apply (r : ℝ) (x : Set.Icc (0 : ℝ) 1) : exp2Eta1 r x = r * (1 - x.1) := by rfl

@[fun_prop]
theorem measurable_exp2Eta1 (r : ℝ) : Measurable (exp2Eta1 r) :=
  measurable_const.mul (measurable_const.sub measurable_subtype_coe)

theorem exp2Eta1_mem_Icc {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (x : Set.Icc (0 : ℝ) 1) :
    exp2Eta1 r x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [exp2Eta1_apply]
  exact ⟨mul_nonneg hr.1.le (sub_nonneg.mpr x.2.2),
    (mul_le_of_le_one_right hr.1.le (sub_le_self 1 x.2.1)).trans hr.2.le⟩

/-- Non-uniformly class-imbalanced regression function `x ↦ max 0 (1 - x / r)` on `[0, 1]`. -/
noncomputable def exp2Eta2 (r : ℝ) (x : Set.Icc (0 : ℝ) 1) : ℝ := max 0 (1 - x.1 / r)

@[simp]
theorem exp2Eta2_apply (r : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    exp2Eta2 r x = max 0 (1 - x.1 / r) := by rfl

@[fun_prop]
theorem measurable_exp2Eta2 (r : ℝ) : Measurable (exp2Eta2 r) :=
  measurable_const.max (measurable_const.sub (measurable_subtype_coe.div_const r))

theorem exp2Eta2_mem_Icc {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (x : Set.Icc (0 : ℝ) 1) :
    exp2Eta2 r x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [exp2Eta2_apply]
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  linarith [div_nonneg x.2.1 hr.1.le]

/-- Both `exp2Eta1 r` and `exp2Eta2 r` have the exact same overall class-1 proportion `r / 2`. -/
theorem exp2_overall_imbalance_eq {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x, exp2Eta1 r x ∂uniformUnitInterval = r / 2) ∧
    (∫ x, exp2Eta2 r x ∂uniformUnitInterval = r / 2) := by
  constructor
  · have hm : Measurable (fun x : ℝ => r * (1 - x)) :=
      measurable_const.mul (measurable_const.sub measurable_id)
    have hid_int : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
      (continuous_id : Continuous fun x : ℝ => x).intervalIntegrable 0 1
    rw [show (fun x : Set.Icc (0 : ℝ) 1 => exp2Eta1 r x) = fun x => r * (1 - x.1) from rfl,
      integral_uniformUnitInterval_comp hm, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const hid_int,
      intervalIntegral.integral_const, integral_id]
    norm_num; ring
  · have hm : Measurable (fun x : ℝ => max (0 : ℝ) (1 - x / r)) :=
      measurable_const.max (measurable_const.sub (measurable_id.div_const r))
    have hc : Continuous (fun x : ℝ => max (0 : ℝ) (1 - x / r)) :=
      continuous_const.max (continuous_const.sub (continuous_id.div_const r))
    rw [show (fun x : Set.Icc (0 : ℝ) 1 => exp2Eta2 r x) = fun x => max (0 : ℝ) (1 - x.1 / r) from
        rfl,
      integral_uniformUnitInterval_comp hm,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 r) (hc.intervalIntegrable r 1)]
    have h1 : ∫ x in (0 : ℝ)..r, max (0 : ℝ) (1 - x / r) = r / 2 := by
      have hcongr : ∫ x in (0 : ℝ)..r, max (0 : ℝ) (1 - x / r) =
          ∫ x in (0 : ℝ)..r, (1 - x / r) :=
        intervalIntegral.integral_congr fun x hx => by
          rw [Set.uIcc_of_le hr.1.le] at hx
          exact max_eq_right (sub_nonneg.mpr ((div_le_one hr.1).mpr hx.2))
      have hdiv_int : IntervalIntegrable (fun x : ℝ => x / r) volume 0 r :=
        ((continuous_id : Continuous fun x : ℝ => x).div_const r).intervalIntegrable 0 r
      rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hdiv_int,
        intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
      field_simp [hr.1.ne']; ring
    have h2 : ∫ x in r..1, max (0 : ℝ) (1 - x / r) = 0 := by
      have hcongr : ∫ x in r..1, max (0 : ℝ) (1 - x / r) = ∫ _ in r..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun x hx => by
          rw [Set.uIcc_of_le hr.2.le] at hx
          exact max_eq_left (sub_nonpos.mpr ((one_le_div hr.1).mpr hx.1))
      rw [hcongr, intervalIntegral.integral_zero]
    rw [h1, h2, add_zero]

/-- `exp2Eta1 r` satisfies Uniform Class Imbalance (UCI) of degree `r`. -/
theorem exp2_eta1_uci {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IsUniformClassImbalance (exp2Eta1 r) (fun x : Set.Icc (0 : ℝ) 1 => 1 - x.1) r := by
  rw [isUniformClassImbalance_def]
  refine ⟨⟨hr.1, hr.2.le⟩, fun x => ⟨sub_nonneg.mpr x.2.2, sub_le_self 1 x.2.1⟩, ?_, fun _ => rfl⟩
  apply le_antisymm
  · refine csSup_le ⟨1 - (0 : ℝ), ⟨0, le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩; exact sub_le_self 1 x.2.1
  · refine le_csSup ⟨1, ?_⟩ ⟨⟨0, le_rfl, zero_le_one⟩, by simp⟩
    rintro _ ⟨x, rfl⟩; exact sub_le_self 1 x.2.1

/-- `exp2Eta2 r` admits no nontrivial UCI factorization: any UCI degree `r'` must equal `1`. -/
theorem exp2_eta2_no_nontrivial_uci {r r' : ℝ} (_hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {ζ : Set.Icc (0 : ℝ) 1 → ℝ} (huci : IsUniformClassImbalance (exp2Eta2 r) ζ r') :
    r' = 1 := by
  obtain ⟨hr', hζ, _, hfac⟩ := (isUniformClassImbalance_def _ _ _).mp huci
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have h0 : exp2Eta2 r x₀ = 1 := by simp [exp2Eta2_apply, x₀]
  have heq : 1 = r' * ζ x₀ := h0.symm.trans (hfac x₀)
  have hle : r' * ζ x₀ ≤ r' := mul_le_of_le_one_right hr'.1.le (hζ x₀).2
  linarith [hr'.2]

/-- General asymptotic scaling: when `r_n ∈ o(n^(-d/(2α+2d)))` and
`k_n ≥ c₁ * n^(2α/(2α+d)) * r_n^(-d/(2α+d))`, we have `k_n / (r_n * n) → ∞`. -/
theorem exp2_k_omega_rn_general {d α c₁ : ℝ} (hd : 0 < d) (hα : 0 < α) (hc₁ : 0 < c₁)
    {r : ℕ → ℝ} {k : ℕ → ℕ}
    (hr_pos : ∀ᶠ n in atTop, 0 < r n)
    (hr_small : Tendsto (fun n : ℕ => r n * (n : ℝ) ^ (d / (2 * α + 2 * d))) atTop (nhds 0))
    (hk_ge : ∀ᶠ (n : ℕ) in atTop,
      c₁ * (n : ℝ) ^ (2 * α / (2 * α + d)) * (r n) ^ (-d / (2 * α + d)) ≤ (k n : ℝ)) :
    Tendsto (fun n : ℕ => (k n : ℝ) / (r n * (n : ℝ))) atTop atTop := by
  let p : ℝ := (2 * α + 2 * d) / (2 * α + d)
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  let u : ℕ → ℝ := fun n => r n * (n : ℝ) ^ (d / (2 * α + 2 * d))
  have hu_pos : ∀ᶠ n in atTop, 0 < u n := by
    filter_upwards [hr_pos, eventually_gt_atTop (0 : ℕ)] with n hrn hn
    exact mul_pos hrn (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have hu_inv : Tendsto (fun n : ℕ => (u n)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hr_small (hu_pos.mono fun _ h => h))
  have hpow : Tendsto (fun n : ℕ => c₁ * ((u n)⁻¹) ^ p) atTop atTop :=
    Tendsto.const_mul_atTop hc₁ ((tendsto_rpow_atTop hp_pos).comp hu_inv)
  refine tendsto_atTop_mono' atTop ?_ hpow
  filter_upwards [hr_pos, eventually_gt_atTop (0 : ℕ), hk_ge] with n hrn hn hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < r n * (n : ℝ) := mul_pos hrn hn_pos
  have h2αd : 2 * α + d ≠ 0 := by positivity
  have h2α2d : 2 * α + 2 * d ≠ 0 := by positivity
  have halg : c₁ * ((u n)⁻¹) ^ p =
      c₁ * (n : ℝ) ^ (2 * α / (2 * α + d)) * (r n) ^ (-d / (2 * α + d)) / (r n * (n : ℝ)) := by
    have hu_nn : 0 ≤ u n := (mul_pos hrn (Real.rpow_pos_of_pos hn_pos _)).le
    rw [Real.inv_rpow hu_nn, ← Real.rpow_neg hu_nn,
      Real.mul_rpow hrn.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le]
    have hexp_n : d / (2 * α + 2 * d) * -p = 2 * α / (2 * α + d) - 1 := by
      dsimp only [p]; field_simp [h2αd, h2α2d]; ring
    have hexp_r : -p = -d / (2 * α + d) - 1 := by
      dsimp only [p]; field_simp [h2αd]; ring
    rw [hexp_n, hexp_r, Real.rpow_sub hn_pos, Real.rpow_sub hrn, Real.rpow_one, Real.rpow_one]
    field_simp [hrn.ne', hn_pos.ne']
  rw [halg]
  exact div_le_div_of_nonneg_right hkn hden.le

/-- One-dimensional Lipschitz specialization (`d = 1, α = 1`): if `r_n * n^(1/4) → 0` and
`k_n ≥ c₁ * n^(2/3) * r_n^(-1/3)` eventually, then `k_n / (r_n * n) → ∞`. -/
theorem exp2_k_omega_rn {c₁ : ℝ} (hc₁ : 0 < c₁) {r : ℕ → ℝ} {k : ℕ → ℕ}
    (hr_pos : ∀ᶠ n in atTop, 0 < r n)
    (hr_small : Tendsto (fun n : ℕ => r n * (n : ℝ) ^ ((1 : ℝ) / 4)) atTop (nhds 0))
    (hk_ge : ∀ᶠ (n : ℕ) in atTop,
      c₁ * (n : ℝ) ^ ((2 : ℝ) / 3) * (r n) ^ (-(1 : ℝ) / 3) ≤ (k n : ℝ)) :
    Tendsto (fun n : ℕ => (k n : ℝ) / (r n * (n : ℝ))) atTop atTop := by
  have h1 : (1 : ℝ) / (2 * (1 : ℝ) + 2 * 1) = (1 : ℝ) / 4 := by norm_num
  have h2 : 2 * (1 : ℝ) / (2 * 1 + 1) = (2 : ℝ) / 3 := by norm_num
  have h3 : -(1 : ℝ) / (2 * (1 : ℝ) + 1) = -(1 : ℝ) / 3 := by norm_num
  rw [← h1] at hr_small
  rw [← h2, ← h3] at hk_ge
  exact exp2_k_omega_rn_general zero_lt_one zero_lt_one hc₁ hr_pos hr_small hk_ge

private lemma mem_knnSet_iff_card_lt {X : Type*} [PseudoMetricSpace X] {n k : ℕ} (hk : k ≤ n)
    (xs : Fin n → X) (x : X) (i : Fin n) :
    i ∈ knnSet k hk xs x ↔
      (Finset.univ.filter fun j : Fin n =>
        dist (xs j) x < dist (xs i) x ∨ (dist (xs j) x = dist (xs i) x ∧ j.val < i.val)).card <
        k := by
  rw [mem_knnSet_iff]
  let σ := knnPerm xs x
  have hpred : ∀ j : Fin n,
      (dist (xs j) x < dist (xs i) x ∨ (dist (xs j) x = dist (xs i) x ∧ j.val < i.val)) ↔
        (σ.symm j).val < (σ.symm i).val := fun j => by
    constructor
    · rintro (hlt | ⟨heq, hjlt⟩)
      · by_contra hge
        have hd := knnPerm_mono xs x (Fin.le_def.mpr (not_lt.mp hge))
        simp only [σ, Equiv.apply_symm_apply] at hd; linarith
      · by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq_pos | hlt_pos
        · have hij : i = j := σ.symm.injective (Fin.ext heq_pos)
          subst hij; exact lt_irrefl _ hjlt
        · have htie := knnPerm_tie_lt xs x (i := σ.symm i) (j := σ.symm j)
            (by simpa [σ] using heq.symm) (Fin.lt_def.mpr hlt_pos)
          simp only [σ, Equiv.apply_symm_apply] at htie; omega
    · intro hlt_pos
      have hd := knnPerm_mono xs x (Fin.le_def.mpr hlt_pos.le)
      simp only [σ, Equiv.apply_symm_apply] at hd
      rcases lt_or_eq_of_le hd with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        have htie := knnPerm_tie_lt xs x (i := σ.symm j) (j := σ.symm i)
          (by simpa [σ] using heq) (Fin.lt_def.mpr hlt_pos)
        simpa [σ] using htie
  have hfilt : (Finset.univ.filter fun j : Fin n =>
      dist (xs j) x < dist (xs i) x ∨ (dist (xs j) x = dist (xs i) x ∧ j.val < i.val)) =
      Finset.univ.filter fun j : Fin n => (σ.symm j).val < (σ.symm i).val := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hpred j
  have hbij : (Finset.univ.filter fun j : Fin n => (σ.symm j).val < (σ.symm i).val).card =
      (Finset.univ.filter fun l : Fin n => l.val < (σ.symm i).val).card :=
    Finset.card_bij (fun j _ => σ.symm j)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => σ.symm.injective h)
      (fun l hl => ⟨σ l,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hl).2⟩,
        by simp⟩)
  rw [hfilt, hbij, card_fin_filter_lt (σ.symm i).isLt.le]

private lemma measurableSet_mem_knnSet {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {n k : ℕ} (hk : k ≤ n) (x : X) (i : Fin n) :
    MeasurableSet { xs : Fin n → X | i ∈ knnSet k hk xs x } := by
  have hd : ∀ l : Fin n, Measurable (fun xs : Fin n → X => dist (xs l) x) := fun l =>
    (continuous_id.dist continuous_const).measurable.comp (measurable_pi_apply l)
  have hpair : ∀ j : Fin n,
      MeasurableSet { xs : Fin n → X |
        dist (xs j) x < dist (xs i) x ∨ (dist (xs j) x = dist (xs i) x ∧ j.val < i.val) } :=
    fun j => by
      have hunion : { xs : Fin n → X |
          dist (xs j) x < dist (xs i) x ∨ (dist (xs j) x = dist (xs i) x ∧ j.val < i.val) } =
          { xs : Fin n → X | dist (xs j) x < dist (xs i) x } ∪
          { xs : Fin n → X | dist (xs j) x = dist (xs i) x ∧ j.val < i.val } := rfl
      rw [hunion]
      refine (measurableSet_lt (hd j) (hd i)).union ?_
      by_cases hji : j.val < i.val
      · simpa [hji] using measurableSet_eq_fun (hd j) (hd i)
      · simp [hji]
  have hsum_meas : Measurable (fun xs : Fin n → X =>
      ∑ j : Fin n,
        if dist (xs j) x < dist (xs i) x ∨ (dist (xs j) x = dist (xs i) x ∧ j.val < i.val) then
          (1 : ℝ)
        else 0) :=
    Finset.measurable_sum _ fun j _ => Measurable.ite (hpair j) measurable_const measurable_const
  have hset : { xs : Fin n → X | i ∈ knnSet k hk xs x } =
      { xs : Fin n → X |
        (∑ j : Fin n,
          if dist (xs j) x < dist (xs i) x ∨ (dist (xs j) x = dist (xs i) x ∧ j.val < i.val) then
            (1 : ℝ)
          else 0) < (k : ℝ) } := by
    ext xs
    simp only [Set.mem_ofPred_eq, mem_knnSet_iff_card_lt hk xs x i]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Iff.rfl
  rw [hset]
  exact measurableSet_lt hsum_meas measurable_const

private lemma knn_avg_mem_Icc {X : Type*} [PseudoMetricSpace X] {n k : ℕ} (hk : k ≤ n)
    (xs : Fin n → X) (x : X) (w : Fin n → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) :
    (1 / (k : ℝ)) * (∑ i ∈ knnSet k hk xs x, w i) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hw i).1), ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hsum : (∑ i ∈ knnSet k hk xs x, w i) ≤ (k : ℝ) :=
      (Finset.sum_le_sum fun i _ => (hw i).2).trans (by simp [knnSet_card])
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (one_div_mul_cancel hk_rpos.ne')

private lemma condBernoulliLaw_real_true {X : Type*} [MeasurableSpace X]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ z, η z ∈ Set.Icc (0 : ℝ) 1) (x : X) :
    (condBernoulliLaw η hηI x).real {true} = η x := by
  let ber : Measure Bool := ProbabilityTheory.bernoulliMeasure true false ⟨η x, hηI x⟩
  let PXY : Measure (X × Bool) := (Measure.dirac x).prod ber
  have hfst : PXY.map Prod.fst = Measure.dirac x := by
    dsimp only [PXY]; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hber_real : ber.real {true} = η x :=
    ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
      ⟨η x, hηI x⟩ (measurableSet_singleton true) (by simp) (by simp)
  have hber_toReal : (ber {true}).toReal = η x := by rwa [← measureReal_def]
  have hcond : ∀ A : Set X, MeasurableSet A →
      PXY.real (A ×ˢ {true}) = ∫ y in A, η y ∂(PXY.map Prod.fst) := fun A hA => by
    rw [hfst, measureReal_def]
    have hprod : PXY (A ×ˢ {true}) = Measure.dirac x A * ber {true} :=
      Measure.prod_prod A {true}
    rw [hprod, ENNReal.toReal_mul, hber_toReal, ← integral_indicator hA,
      integral_dirac' _ x (hη.indicator hA).stronglyMeasurable]
    by_cases hx : x ∈ A <;> simp [hx, Measure.dirac_apply' _ hA]
  have hmap := map_pi_eq_knnSampleMeasure PXY 1 η hη hηI hcond
  let E : Set ((Fin 1 → X) × (Fin 1 → Bool)) := Set.univ ×ˢ {fun _ : Fin 1 => true}
  have hE : MeasurableSet E := MeasurableSet.univ.prod (measurableSet_singleton _)
  have hEq := congrArg (fun m : Measure ((Fin 1 → X) × (Fin 1 → Bool)) => m E) hmap
  have hpi_dirac : (Measure.pi fun _ : Fin 1 => Measure.dirac x) =
      Measure.dirac (fun _ : Fin 1 => x) := by
    refine Measure.pi_eq fun A hA => ?_
    rw [Fin.prod_univ_one, Measure.dirac_apply' _ (MeasurableSet.univ_pi hA),
      Measure.dirac_apply' _ (hA 0)]
    have hiff : (fun _ : Fin 1 => x) ∈ Set.univ.pi A ↔ x ∈ A 0 := by simp [Fin.forall_fin_one]
    by_cases hx : x ∈ A 0
    · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
  have hrhs : knnSampleMeasure (PXY.map Prod.fst) 1 η hη hηI E =
      condBernoulliLaw η hηI x {true} := by
    have hk_meas : Measurable (fun xs : Fin 1 → X =>
        piCondBernoulliKernel 1 η hη hηI xs {fun _ : Fin 1 => true}) :=
      (piCondBernoulliKernel 1 η hη hηI).measurable_coe (measurableSet_singleton _)
    rw [hfst, knnSampleMeasure_def, Measure.compProd_apply_prod MeasurableSet.univ
      (measurableSet_singleton _), hpi_dirac, setLIntegral_univ, lintegral_dirac' _ hk_meas,
      piCondBernoulliKernel_apply, piCondBernoulliLaw_def, Measure.pi_singleton,
      Fin.prod_univ_one]
  have hlhs : ((Measure.pi fun _ : Fin 1 => PXY).map
      (fun xy : Fin 1 → X × Bool => (fun i => (xy i).1, fun i => (xy i).2))) E =
      ber {true} := by
    have hsplit : Measurable
        (fun xy : Fin 1 → X × Bool => (fun i => (xy i).1, fun i => (xy i).2)) :=
      (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i))
    rw [Measure.map_apply hsplit hE]
    have hpre : (fun xy : Fin 1 → X × Bool => (fun i => (xy i).1, fun i => (xy i).2)) ⁻¹' E =
        Set.univ.pi (fun _ : Fin 1 => Set.univ ×ˢ ({true} : Set Bool)) := by
      ext xy
      simp only [E, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
        Set.mem_singleton_iff, funext_iff, Fin.forall_fin_one, Set.mem_univ_pi]
    rw [hpre, Measure.pi_pi, Fin.prod_univ_one]
    dsimp only [PXY]
    rw [Measure.prod_prod, measure_univ, one_mul]
  rw [hlhs, hrhs] at hEq
  rw [measureReal_def, ← hEq, ← measureReal_def, hber_real]

/-- Exact expectation identity for the $k$NN regressor under `knnSampleMeasure`: its unconditional
expectation at any `x` equals the covariate-marginal expectation of `knnSmoothMean`. -/
theorem integral_knnRegressor_eq_integral_knnSmoothMean {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
    {n k : ℕ} (hk : k ≤ n) (η : X → ℝ) (hη : Measurable η) (hηI : ∀ z, η z ∈ Set.Icc (0 : ℝ) 1)
    (x : X) :
    ∫ p, knnRegressor k hk p.1 p.2 x ∂(knnSampleMeasure PX n η hη hηI) =
      ∫ xs, knnSmoothMean k hk xs η x ∂(Measure.pi fun _ : Fin n => PX) := by
  have hreg_eq : (fun p : (Fin n → X) × (Fin n → Bool) => knnRegressor k hk p.1 p.2 x) =
      fun p => (1 / (k : ℝ)) * ∑ i : Fin n,
        if i ∈ knnSet k hk p.1 x then (if p.2 i then (1 : ℝ) else 0) else 0 := by
    funext ⟨xs, ys⟩
    rw [knnRegressor_def]
    congr 1; symm; rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have hreg_meas : Measurable (fun p : (Fin n → X) × (Fin n → Bool) =>
      knnRegressor k hk p.1 p.2 x) := by
    rw [hreg_eq]
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
    have hmem : MeasurableSet { p : (Fin n → X) × (Fin n → Bool) | i ∈ knnSet k hk p.1 x } :=
      (measurableSet_mem_knnSet hk x i).preimage measurable_fst
    have hlbl : Measurable (fun p : (Fin n → X) × (Fin n → Bool) =>
        if p.2 i then (1 : ℝ) else 0) :=
      (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp
        ((measurable_pi_apply i).comp measurable_snd)
    exact Measurable.ite hmem hlbl measurable_const
  have hint : Integrable (fun p : (Fin n → X) × (Fin n → Bool) => knnRegressor k hk p.1 p.2 x)
      ((Measure.pi fun _ : Fin n => PX) ⊗ₘ piCondBernoulliKernel n η hη hηI) := by
    rw [← knnSampleMeasure_def]
    exact Integrable.of_mem_Icc 0 1 hreg_meas.aemeasurable (ae_of_all _ fun ⟨xs, ys⟩ => by
      rw [knnRegressor_def]
      exact knn_avg_mem_Icc hk xs x _ fun i => by by_cases h : ys i <;> simp [h])
  rw [knnSampleMeasure_def, Measure.integral_compProd hint]
  refine integral_congr_ae (ae_of_all _ fun xs => ?_)
  dsimp only
  rw [piCondBernoulliKernel_apply]
  have hinner_int : ∀ i : Fin n,
      Integrable (fun ys : Fin n → Bool => if ys i then (1 : ℝ) else 0)
        (piCondBernoulliLaw η hηI xs) := fun i =>
    Integrable.of_mem_Icc 0 1
      ((Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp
        (measurable_pi_apply i)).aemeasurable
      (ae_of_all _ fun ys => by by_cases h : ys i <;> simp [h])
  have hinner_eval : ∀ i : Fin n,
      ∫ ys : Fin n → Bool, (if ys i then (1 : ℝ) else 0) ∂(piCondBernoulliLaw η hηI xs) =
        η (xs i) := fun i => by
    have hmp : MeasurePreserving (Function.eval i) (piCondBernoulliLaw η hηI xs)
        (condBernoulliLaw η hηI (xs i)) := by
      rw [piCondBernoulliLaw_def]; exact measurePreserving_eval _ i
    have hmap := integral_map (μ := piCondBernoulliLaw η hηI xs) (φ := Function.eval i)
      (f := fun b : Bool => if b then (1 : ℝ) else 0)
      (measurable_pi_apply i).aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    have hind : (fun b : Bool => if b then (1 : ℝ) else 0) =
        ({true} : Set Bool).indicator (1 : Bool → ℝ) := by
      ext b; cases b <;> simp
    rw [← hmap, hind, integral_indicator_one (measurableSet_singleton true)]
    exact condBernoulliLaw_real_true η hη hηI (xs i)
  simp_rw [knnRegressor_def]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hinner_int i]
  simp_rw [hinner_eval]
  rw [← knnSmoothMean_def]

/-- Inconsistency of the $k$NN regressor at `0` under `exp2Eta2`: whenever `k_n / (r_n * n) → ∞`,
the expected $k_n$-NN estimate at `0` converges to `0` while `exp2Eta2 (r n) 0 = 1`. -/
theorem exp2_eta2_knn_inconsistent_at_zero {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n)
    (hkn : Tendsto (fun n : ℕ => (k n : ℝ) / (r n * (n : ℝ))) atTop atTop) :
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    (∀ n, exp2Eta2 (r n) x₀ = 1) ∧
    Tendsto (fun n : ℕ =>
      ∫ p, knnRegressor (k n) (hk n) p.1 p.2 x₀
        ∂(knnSampleMeasure uniformUnitInterval n (exp2Eta2 (r n))
          (measurable_exp2Eta2 (r n)) (exp2Eta2_mem_Icc (hr n))))
      atTop (nhds 0) := by
  intro x₀
  refine ⟨fun n => by simp [exp2Eta2_apply, x₀], ?_⟩
  have hup_tendsto : Tendsto (fun n : ℕ => r n * (n : ℝ) / (2 * (k n : ℝ))) atTop (nhds 0) := by
    have hmul : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * ((k n : ℝ) / (r n * (n : ℝ)))⁻¹)
        atTop (nhds ((1 / 2 : ℝ) * 0)) := (tendsto_inv_atTop_zero.comp hkn).const_mul (1 / 2 : ℝ)
    rw [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    rw [inv_div]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tendsto
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · rw [integral_knnRegressor_eq_integral_knnSmoothMean]
    refine integral_nonneg fun xs => ?_
    rw [knnSmoothMean_def]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => (exp2Eta2_mem_Icc (hr n) (xs i)).1)
  · rw [integral_knnRegressor_eq_integral_knnSmoothMean]
    let μ := Measure.pi fun _ : Fin n => uniformUnitInterval
    have hsm_meas : Measurable (fun xs : Fin n → Set.Icc (0 : ℝ) 1 =>
        knnSmoothMean (k n) (hk n) xs (exp2Eta2 (r n)) x₀) := by
      have heq : (fun xs : Fin n → Set.Icc (0 : ℝ) 1 =>
          knnSmoothMean (k n) (hk n) xs (exp2Eta2 (r n)) x₀) =
          fun xs => (1 / (k n : ℝ)) * ∑ i : Fin n,
            if i ∈ knnSet (k n) (hk n) xs x₀ then exp2Eta2 (r n) (xs i) else 0 := by
        funext xs; rw [knnSmoothMean_def]; congr 1; symm; rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
      rw [heq]
      refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
      exact Measurable.ite (measurableSet_mem_knnSet (hk n) x₀ i)
        ((measurable_exp2Eta2 (r n)).comp (measurable_pi_apply i)) measurable_const
    have hsm_int : Integrable (fun xs : Fin n → Set.Icc (0 : ℝ) 1 =>
        knnSmoothMean (k n) (hk n) xs (exp2Eta2 (r n)) x₀) μ :=
      Integrable.of_mem_Icc 0 1 hsm_meas.aemeasurable (ae_of_all _ fun xs => by
        rw [knnSmoothMean_def]
        exact knn_avg_mem_Icc (hk n) xs x₀ _ fun i => exp2Eta2_mem_Icc (hr n) (xs i))
    have hterm_int : ∀ i : Fin n,
        Integrable (fun xs : Fin n → Set.Icc (0 : ℝ) 1 => exp2Eta2 (r n) (xs i)) μ := fun i =>
      Integrable.of_mem_Icc 0 1
        ((measurable_exp2Eta2 (r n)).comp (measurable_pi_apply i)).aemeasurable
        (ae_of_all _ fun xs => exp2Eta2_mem_Icc (hr n) (xs i))
    have hdom_int : Integrable (fun xs : Fin n → Set.Icc (0 : ℝ) 1 =>
        (1 / (k n : ℝ)) * ∑ i : Fin n, exp2Eta2 (r n) (xs i)) μ :=
      (integrable_finsetSum _ fun i _ => hterm_int i).const_mul _
    have hle_pt : ∀ xs : Fin n → Set.Icc (0 : ℝ) 1,
        knnSmoothMean (k n) (hk n) xs (exp2Eta2 (r n)) x₀ ≤
          (1 / (k n : ℝ)) * ∑ i : Fin n, exp2Eta2 (r n) (xs i) := fun xs => by
      rw [knnSmoothMean_def]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_univ_sum_of_nonneg fun i => (exp2Eta2_mem_Icc (hr n) (xs i)).1)
        (by positivity)
    have hterm_eval : ∀ i : Fin n, ∫ xs, exp2Eta2 (r n) (xs i) ∂μ = r n / 2 := fun i => by
      have hmp := measurePreserving_eval (fun _ : Fin n => uniformUnitInterval) i
      have hmap := integral_map (μ := μ) (φ := Function.eval i) (f := exp2Eta2 (r n))
        (measurable_pi_apply i).aemeasurable (measurable_exp2Eta2 (r n)).aestronglyMeasurable
      rw [hmp.map_eq] at hmap
      rw [← hmap]
      exact (exp2_overall_imbalance_eq (hr n)).2
    calc
      ∫ xs, knnSmoothMean (k n) (hk n) xs (exp2Eta2 (r n)) x₀ ∂μ
          ≤ ∫ xs, (1 / (k n : ℝ)) * ∑ i : Fin n, exp2Eta2 (r n) (xs i) ∂μ :=
            integral_mono hsm_int hdom_int hle_pt
      _ = (1 / (k n : ℝ)) * ∑ i : Fin n, ∫ xs, exp2Eta2 (r n) (xs i) ∂μ := by
            rw [integral_const_mul, integral_finsetSum _ fun i _ => hterm_int i]
      _ = (1 / (k n : ℝ)) * ((n : ℝ) * (r n / 2)) := by
            simp_rw [hterm_eval]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = r n * (n : ℝ) / (2 * (k n : ℝ)) := by ring

end Experiment2

/-! ### Part 3: Appendix D — Empirical Threshold-Optimization Sweep (`appendix.tex:864-907`) -/

section EmpiricalThresholdSweep

variable {X : Type*}

/-- Lexicographic sweep key `(ηHat(X_i), -Z_i)` ordering samples ascending in `ηHat(X_i)` and
descending in the auxiliary uniform variable `Z_i`. -/
def sweepKey {n : ℕ} (ηHat : X → ℝ) (ω : Fin n → (X × Bool) × ℝ) (i : Fin n) : ℝ ×ₗ ℝ :=
  toLex (ηHat (ω i).1.1, -(ω i).2)

theorem sweepKey_def {n : ℕ} (ηHat : X → ℝ) (ω : Fin n → (X × Bool) × ℝ) (i : Fin n) :
    sweepKey ηHat ω i = toLex (ηHat (ω i).1.1, -(ω i).2) := by rfl

/-- Permutation of sample indices sorting `sweepKey ηHat ω` in nondecreasing lexicographic
order. -/
noncomputable def sweepPerm {n : ℕ} (ηHat : X → ℝ) (ω : Fin n → (X × Bool) × ℝ) :
    Equiv.Perm (Fin n) :=
  Tuple.sort (sweepKey ηHat ω)

theorem sweepPerm_def {n : ℕ} (ηHat : X → ℝ) (ω : Fin n → (X × Bool) × ℝ) :
    sweepPerm ηHat ω = Tuple.sort (sweepKey ηHat ω) := by rfl

theorem sweepPerm_mono {n : ℕ} (ηHat : X → ℝ) (ω : Fin n → (X × Bool) × ℝ) :
    Monotone (sweepKey ηHat ω ∘ sweepPerm ηHat ω) :=
  Tuple.monotone_sort (sweepKey ηHat ω)

private lemma rtc_pred_iff_lex_lt {n : ℕ} {ηHat : X → ℝ} {ω : Fin n → (X × Bool) × ℝ}
    (hZ : ∀ i : Fin n, (ω i).2 ∈ Set.Ioo (0 : ℝ) 1) (p t : ℝ) (i : Fin n) :
    ((ω i).2 < rtcScore p t ηHat (ω i).1.1) ↔
      toLex (t, -p) < sweepKey ηHat ω i := by
  rw [rtcScore_def, sweepKey_def, Prod.Lex.lt_iff]
  rcases lt_trichotomy t (ηHat (ω i).1.1) with hlt | heq | hgt
  · simp [hlt.ne', hlt, (hZ i).2]
  · simp [heq.symm]
  · simp [hgt.ne, hgt.ne', hgt.not_gt, not_lt.mpr (hZ i).1.le]

/-- Empirical confusion matrix at step `k ∈ {0, ..., n}` of the lexicographic sweep, predicting
class `1` on the upper suffix `{ i | k ≤ (sweepPerm ηHat ω).symm i }`. -/
noncomputable def sweepConfusionMatrix (n : ℕ) (hn : 0 < n) (ηHat : X → ℝ)
    (ω : Fin n → (X × Bool) × ℝ) (k : Fin (n + 1)) : ConfusionMatrix where
  tn := (n : ℝ)⁻¹ * ∑ i : Fin n,
    if !(ω i).1.2 ∧ ((sweepPerm ηHat ω).symm i).val < k.val then (1 : ℝ) else 0
  fp := (n : ℝ)⁻¹ * ∑ i : Fin n,
    if !(ω i).1.2 ∧ k.val ≤ ((sweepPerm ηHat ω).symm i).val then (1 : ℝ) else 0
  fn := (n : ℝ)⁻¹ * ∑ i : Fin n,
    if (ω i).1.2 ∧ ((sweepPerm ηHat ω).symm i).val < k.val then (1 : ℝ) else 0
  tp := (n : ℝ)⁻¹ * ∑ i : Fin n,
    if (ω i).1.2 ∧ k.val ≤ ((sweepPerm ηHat ω).symm i).val then (1 : ℝ) else 0
  tn_nonneg := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  fp_nonneg := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  fn_nonneg := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  tp_nonneg := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  sum_eq_one := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin n,
        ((if !(ω i).1.2 ∧ ((sweepPerm ηHat ω).symm i).val < k.val then (1 : ℝ) else 0) +
          (if !(ω i).1.2 ∧ k.val ≤ ((sweepPerm ηHat ω).symm i).val then (1 : ℝ) else 0)) +
          (if (ω i).1.2 ∧ ((sweepPerm ηHat ω).symm i).val < k.val then (1 : ℝ) else 0) +
          (if (ω i).1.2 ∧ k.val ≤ ((sweepPerm ηHat ω).symm i).val then (1 : ℝ) else 0) = 1 :=
      fun i => by
        cases (ω i).1.2 <;> by_cases hlt : ((sweepPerm ηHat ω).symm i).val < k.val
        · simp [hlt, not_le.mpr hlt]
        · simp [hlt, not_lt.mp hlt]
        · simp [hlt, not_le.mpr hlt]
        · simp [hlt, not_lt.mp hlt]
    simp_rw [hpt]; simp [hn_pos.ne']

@[simp]
theorem sweepConfusionMatrix_tn (n : ℕ) (hn : 0 < n) (ηHat : X → ℝ)
    (ω : Fin n → (X × Bool) × ℝ) (k : Fin (n + 1)) :
    (sweepConfusionMatrix n hn ηHat ω k).tn =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        if !(ω i).1.2 ∧ ((sweepPerm ηHat ω).symm i).val < k.val then (1 : ℝ) else 0 := by rfl

@[simp]
theorem sweepConfusionMatrix_fp (n : ℕ) (hn : 0 < n) (ηHat : X → ℝ)
    (ω : Fin n → (X × Bool) × ℝ) (k : Fin (n + 1)) :
    (sweepConfusionMatrix n hn ηHat ω k).fp =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        if !(ω i).1.2 ∧ k.val ≤ ((sweepPerm ηHat ω).symm i).val then (1 : ℝ) else 0 := by rfl

@[simp]
theorem sweepConfusionMatrix_fn (n : ℕ) (hn : 0 < n) (ηHat : X → ℝ)
    (ω : Fin n → (X × Bool) × ℝ) (k : Fin (n + 1)) :
    (sweepConfusionMatrix n hn ηHat ω k).fn =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        if (ω i).1.2 ∧ ((sweepPerm ηHat ω).symm i).val < k.val then (1 : ℝ) else 0 := by rfl

@[simp]
theorem sweepConfusionMatrix_tp (n : ℕ) (hn : 0 < n) (ηHat : X → ℝ)
    (ω : Fin n → (X × Bool) × ℝ) (k : Fin (n + 1)) :
    (sweepConfusionMatrix n hn ηHat ω k).tp =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        if (ω i).1.2 ∧ k.val ≤ ((sweepPerm ηHat ω).symm i).val then (1 : ℝ) else 0 := by rfl

/-- Initialization of the sweep at `k = 0`: all samples predicted positive. -/
theorem sweepConfusionMatrix_zero (n : ℕ) (hn : 0 < n) (ηHat : X → ℝ)
    (ω : Fin n → (X × Bool) × ℝ) :
    let C := sweepConfusionMatrix n hn ηHat ω 0
    C.tn = 0 ∧ C.fn = 0 ∧ C.tp = empiricalPosRate n hn ω ∧
      C.fp = 1 - empiricalPosRate n hn ω := by
  intro C
  have htn : C.tn = 0 := by simp [C]
  have hfn : C.fn = 0 := by simp [C]
  have htp : C.tp = empiricalPosRate n hn ω := by simp [C, empiricalPosRate_def]
  exact ⟨htn, hfn, htp, by linarith [C.sum_eq_one]⟩

/-- Exact `O(1)` incremental recurrence of the sweep from step `k` to `k + 1` upon moving index
`i = sweepPerm ηHat ω ⟨k, hk⟩` from predicted positive to predicted negative. -/
theorem sweepConfusionMatrix_succ (n : ℕ) (hn : 0 < n) (ηHat : X → ℝ)
    (ω : Fin n → (X × Bool) × ℝ) {k : ℕ} (hk : k < n) :
    let Ck := sweepConfusionMatrix n hn ηHat ω ⟨k, Nat.lt_succ_of_lt hk⟩
    let Ck1 := sweepConfusionMatrix n hn ηHat ω ⟨k + 1, Nat.succ_lt_succ hk⟩
    let i := sweepPerm ηHat ω ⟨k, hk⟩
    Ck1.tp = Ck.tp - (if (ω i).1.2 then (1 : ℝ) else 0) / (n : ℝ) ∧
    Ck1.fp = Ck.fp - (if (ω i).1.2 then (0 : ℝ) else 1) / (n : ℝ) ∧
    Ck1.tn = Ck.tn + (if (ω i).1.2 then (0 : ℝ) else 1) / (n : ℝ) ∧
    Ck1.fn = Ck.fn + (if (ω i).1.2 then (1 : ℝ) else 0) / (n : ℝ) := by
  intro Ck Ck1 i
  have hi_pos : ((sweepPerm ηHat ω).symm i).val = k := by simp [i]
  have hne_of_erase : ∀ j ∈ Finset.univ.erase i, ((sweepPerm ηHat ω).symm j).val ≠ k :=
    fun j hj hEq =>
      (Finset.mem_erase.mp hj).1
        ((sweepPerm ηHat ω).symm.injective (Fin.ext (hEq.trans hi_pos.symm)))
  have hdiff_lt : ∀ (w : Fin n → ℝ),
      (n : ℝ)⁻¹ * (∑ j : Fin n, if ((sweepPerm ηHat ω).symm j).val < k + 1 then w j else 0) =
      (n : ℝ)⁻¹ * (∑ j : Fin n, if ((sweepPerm ηHat ω).symm j).val < k then w j else 0) +
        w i / (n : ℝ) := fun w => by
    have hsum :
        (∑ j : Fin n, if ((sweepPerm ηHat ω).symm j).val < k + 1 then w j else 0) =
        (∑ j : Fin n, if ((sweepPerm ηHat ω).symm j).val < k then w j else 0) + w i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hother :
          (∑ j ∈ Finset.univ.erase i,
              if ((sweepPerm ηHat ω).symm j).val < k + 1 then w j else 0) =
          (∑ j ∈ Finset.univ.erase i,
              if ((sweepPerm ηHat ω).symm j).val < k then w j else 0) :=
        Finset.sum_congr rfl fun j hj => by
          have hne := hne_of_erase j hj
          have hiff : ((sweepPerm ηHat ω).symm j).val < k + 1 ↔
              ((sweepPerm ηHat ω).symm j).val < k := by omega
          simp [hiff]
      simp only [hi_pos, Nat.lt_succ_self, ↓reduceIte, lt_irrefl, zero_add, hother]; ring
    rw [hsum, mul_add, div_eq_inv_mul]
  have hdiff_ge : ∀ (w : Fin n → ℝ),
      (n : ℝ)⁻¹ * (∑ j : Fin n, if k + 1 ≤ ((sweepPerm ηHat ω).symm j).val then w j else 0) =
      (n : ℝ)⁻¹ * (∑ j : Fin n, if k ≤ ((sweepPerm ηHat ω).symm j).val then w j else 0) -
        w i / (n : ℝ) := fun w => by
    have hsum :
        (∑ j : Fin n, if k ≤ ((sweepPerm ηHat ω).symm j).val then w j else 0) =
        (∑ j : Fin n, if k + 1 ≤ ((sweepPerm ηHat ω).symm j).val then w j else 0) + w i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hother :
          (∑ j ∈ Finset.univ.erase i,
              if k ≤ ((sweepPerm ηHat ω).symm j).val then w j else 0) =
          (∑ j ∈ Finset.univ.erase i,
              if k + 1 ≤ ((sweepPerm ηHat ω).symm j).val then w j else 0) :=
        Finset.sum_congr rfl fun j hj => by
          have hne := hne_of_erase j hj
          have hiff : k ≤ ((sweepPerm ηHat ω).symm j).val ↔
              k + 1 ≤ ((sweepPerm ηHat ω).symm j).val := by omega
          simp [hiff]
      have hnot : ¬ k + 1 ≤ k := by omega
      simp only [hi_pos, le_rfl, ↓reduceIte, hnot, zero_add, hother]; ring
    rw [hsum, mul_add, div_eq_inv_mul]; ring
  have hrw_pos : ∀ (P : Fin n → Prop) [DecidablePred P],
      (∑ j : Fin n, if (ω j).1.2 ∧ P j then (1 : ℝ) else 0) =
      (∑ j : Fin n, if P j then (if (ω j).1.2 then (1 : ℝ) else 0) else 0) := fun P _ =>
    Finset.sum_congr rfl fun j _ => by cases (ω j).1.2 <;> by_cases hp : P j <;> simp [hp]
  have hrw_neg : ∀ (P : Fin n → Prop) [DecidablePred P],
      (∑ j : Fin n, if !(ω j).1.2 ∧ P j then (1 : ℝ) else 0) =
      (∑ j : Fin n, if P j then (if (ω j).1.2 then (0 : ℝ) else 1) else 0) := fun P _ =>
    Finset.sum_congr rfl fun j _ => by cases (ω j).1.2 <;> by_cases hp : P j <;> simp [hp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Ck, Ck1, sweepConfusionMatrix_tp, hrw_pos]; exact hdiff_ge _
  · simp only [Ck, Ck1, sweepConfusionMatrix_fp, hrw_neg]; exact hdiff_ge _
  · simp only [Ck, Ck1, sweepConfusionMatrix_tn, hrw_neg]; exact hdiff_lt _
  · simp only [Ck, Ck1, sweepConfusionMatrix_fn, hrw_pos]; exact hdiff_lt _

/-- Terminal state of the sweep at `k = n`: all samples predicted negative. -/
theorem sweepConfusionMatrix_last (n : ℕ) (hn : 0 < n) (ηHat : X → ℝ)
    (ω : Fin n → (X × Bool) × ℝ) :
    let C := sweepConfusionMatrix n hn ηHat ω (Fin.last n)
    C.tp = 0 ∧ C.fp = 0 ∧ C.fn = empiricalPosRate n hn ω ∧
      C.tn = 1 - empiricalPosRate n hn ω := by
  intro C
  have hnot : ∀ i : Fin n, ¬ n ≤ ((sweepPerm ηHat ω).symm i).val := fun i =>
    not_le.mpr ((sweepPerm ηHat ω).symm i).isLt
  have htp : C.tp = 0 := by simp [C, hnot]
  have hfp : C.fp = 0 := by simp [C, hnot]
  have hfn : C.fn = empiricalPosRate n hn ω := by
    simp only [C, sweepConfusionMatrix_fn, Fin.val_last, empiricalPosRate_def]
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp [((sweepPerm ηHat ω).symm i).isLt]
  exact ⟨htp, hfp, hfn, by linarith [C.sum_eq_one]⟩

/-- Candidate threshold `(p_k, t_k)` associated with sweep step `k : Fin (n + 1)`: `(1, 0)` at
`k = 0`, and `(Z_{σ(k-1)}, ηHat(X_{σ(k-1)}))` for `1 ≤ k ≤ n`. -/
noncomputable def sweepThreshold {n : ℕ} (ηHat : X → ℝ) (ω : Fin n → (X × Bool) × ℝ)
    (k : Fin (n + 1)) : ℝ × ℝ :=
  if h : k.val = 0 then (1, 0)
  else
    let i := sweepPerm ηHat ω ⟨k.val - 1, by omega⟩
    ((ω i).2, ηHat (ω i).1.1)

theorem sweepThreshold_mem_Icc {n : ℕ} {ηHat : X → ℝ} (hηHatI : ∀ x, ηHat x ∈ Set.Icc (0 : ℝ) 1)
    {ω : Fin n → (X × Bool) × ℝ} (hZ : ∀ i : Fin n, (ω i).2 ∈ Set.Ioo (0 : ℝ) 1)
    (k : Fin (n + 1)) :
    (sweepThreshold ηHat ω k).1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (sweepThreshold ηHat ω k).2 ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [sweepThreshold]
  split_ifs with h0
  · exact ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  · let i := sweepPerm ηHat ω ⟨k.val - 1, by omega⟩
    exact ⟨⟨(hZ i).1.le, (hZ i).2.le⟩, hηHatI (ω i).1.1⟩

private lemma monotone_fin_le_iff_lt_card {α : Type*} [LinearOrder α] {n : ℕ}
    {u : Fin n → α} (hu : Monotone u) (c : α) (j : Fin n) :
    u j ≤ c ↔ j.val < (Finset.univ.filter fun l : Fin n => u l ≤ c).card := by
  let S : Finset (Fin n) := Finset.univ.filter fun l : Fin n => u l ≤ c
  have hS_eq : S = Finset.univ.filter fun l : Fin n => l.val < S.card := by
    by_cases hne : S.Nonempty
    · let m : Fin n := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      have hS_lt : S = Finset.univ.filter fun l : Fin n => l.val < m.val + 1 := by
        ext l
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
        exact ⟨fun hl =>
            Fin.le_def.mp (Finset.le_max' S l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)),
          fun hl => (hu (Fin.le_def.mpr hl)).trans (Finset.mem_filter.mp hm_mem).2⟩
      have hcard : S.card = m.val + 1 := by rw [hS_lt, card_fin_filter_lt m.isLt]
      rw [hcard]; exact hS_lt
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
  have hmem : j ∈ S ↔ j.val < S.card := by
    conv_lhs => rw [hS_eq]
    simp
  simpa [S] using hmem

private lemma empiricalConfusionMatrix_eq_sweep_of_pred [MeasurableSpace X] (n : ℕ) (hn : 0 < n)
    (ηHat : X → ℝ) (ω : Fin n → (X × Bool) × ℝ) (s : StochasticClassifier X) (k : Fin (n + 1))
    (hpred : ∀ i : Fin n, ((ω i).2 < s (ω i).1.1) ↔ k.val ≤ ((sweepPerm ηHat ω).symm i).val) :
    empiricalConfusionMatrix n hn s ω = sweepConfusionMatrix n hn ηHat ω k := by
  ext
  · simp only [empiricalConfusionMatrix_tn, sweepConfusionMatrix_tn]
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp only [hpred i, not_le]
  · simp only [empiricalConfusionMatrix_fp, sweepConfusionMatrix_fp]
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp only [hpred i]
  · simp only [empiricalConfusionMatrix_fn, sweepConfusionMatrix_fn]
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp only [hpred i, not_le]
  · simp only [empiricalConfusionMatrix_tp, sweepConfusionMatrix_tp]
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp only [hpred i]

/-- Every empirical RTC confusion matrix over `(p, t) ∈ [0, 1]^2` equals one of the `n + 1`
lexicographic sweep matrices whenever all `Z_i ∈ (0, 1)`. -/
theorem exists_sweep_eq_empiricalConfusionMatrix_rtc [MeasurableSpace X] (n : ℕ) (hn : 0 < n)
    (ηHat : X → ℝ) (hηHat : Measurable ηHat) {ω : Fin n → (X × Bool) × ℝ}
    (hZ : ∀ i : Fin n, (ω i).2 ∈ Set.Ioo (0 : ℝ) 1) {p t : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : Fin (n + 1),
      empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω =
        sweepConfusionMatrix n hn ηHat ω k := by
  let u : Fin n → ℝ ×ₗ ℝ := sweepKey ηHat ω ∘ sweepPerm ηHat ω
  let kNat : ℕ := (Finset.univ.filter fun j : Fin n => u j ≤ toLex (t, -p)).card
  have hk_le : kNat ≤ n := by
    simpa [kNat] using (Finset.univ.filter fun j : Fin n => u j ≤ toLex (t, -p)).card_le_univ
  refine ⟨⟨kNat, Nat.lt_succ_of_le hk_le⟩,
    empiricalConfusionMatrix_eq_sweep_of_pred n hn ηHat ω _ _ fun i => ?_⟩
  rw [rtc_apply, rtc_pred_iff_lex_lt hZ p t i]
  have hkey : sweepKey ηHat ω i = u ((sweepPerm ηHat ω).symm i) := by simp [u]
  rw [hkey, ← not_le, monotone_fin_le_iff_lt_card (sweepPerm_mono ηHat ω) (toLex (t, -p)), not_lt]

/-- Across all `(p, t) ∈ [0, 1]^2`, at most `n + 1` distinct empirical RTC confusion matrices can
arise on an `n`-sample with `Z_i ∈ (0, 1)`. -/
theorem empiricalConfusionMatrix_rtc_range_ncard_le [MeasurableSpace X] (n : ℕ) (hn : 0 < n)
    (ηHat : X → ℝ) (hηHat : Measurable ηHat) {ω : Fin n → (X × Bool) × ℝ}
    (hZ : ∀ i : Fin n, (ω i).2 ∈ Set.Ioo (0 : ℝ) 1) :
    let S : Set ConfusionMatrix :=
      { C | ∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        C = empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω }
    S.Finite ∧ S.ncard ≤ n + 1 := by
  intro S
  have hsub : S ⊆ Set.range (sweepConfusionMatrix n hn ηHat ω) := by
    rintro C ⟨p, hp, t, ht, rfl⟩
    obtain ⟨k, hk⟩ := exists_sweep_eq_empiricalConfusionMatrix_rtc n hn ηHat hηHat hZ hp ht
    exact ⟨k, hk.symm⟩
  have hfin_range : (Set.range (sweepConfusionMatrix n hn ηHat ω)).Finite := Set.finite_range _
  refine ⟨hfin_range.subset hsub, ?_⟩
  calc
    S.ncard ≤ (Set.range (sweepConfusionMatrix n hn ηHat ω)).ncard :=
      Set.ncard_le_ncard hsub hfin_range
    _ = (sweepConfusionMatrix n hn ηHat ω '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Fin (n + 1))).ncard := Set.ncard_image_le
    _ = n + 1 := by simp [Set.ncard_univ]

/-- Exactness of the sweep thresholds: when the keys `(ηHat(X_i), -Z_i)` are pairwise distinct,
every sweep step `k : Fin (n + 1)` is realized exactly by `sweepThreshold ηHat ω k`. -/
theorem empiricalConfusionMatrix_sweepThreshold [MeasurableSpace X] (n : ℕ) (hn : 0 < n)
    (ηHat : X → ℝ) (hηHat : Measurable ηHat) (hηHatI : ∀ x, ηHat x ∈ Set.Icc (0 : ℝ) 1)
    {ω : Fin n → (X × Bool) × ℝ} (hZ : ∀ i : Fin n, (ω i).2 ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective (sweepKey ηHat ω)) (k : Fin (n + 1)) :
    let pt := sweepThreshold ηHat ω k
    let hpt := sweepThreshold_mem_Icc hηHatI hZ k
    empiricalConfusionMatrix n hn (rtc pt.1 pt.2 hpt.1 hpt.2 ηHat hηHat) ω =
      sweepConfusionMatrix n hn ηHat ω k := by
  intro pt hpt
  have hstrict : StrictMono (sweepKey ηHat ω ∘ sweepPerm ηHat ω) :=
    (sweepPerm_mono ηHat ω).strictMono_of_injective (hinj.comp (sweepPerm ηHat ω).injective)
  refine empiricalConfusionMatrix_eq_sweep_of_pred n hn ηHat ω _ k fun i => ?_
  rw [rtc_apply, rtc_pred_iff_lex_lt hZ pt.1 pt.2 i]
  dsimp only [pt, sweepThreshold]
  split_ifs with h0
  · simp only [h0, Nat.zero_le, iff_true, sweepKey_def, Prod.Lex.lt_iff, ofLex_toLex]
    rcases eq_or_lt_of_le (hηHatI (ω i).1.1).1 with heq | hlt
    · exact Or.inr ⟨heq, by linarith [(hZ i).2]⟩
    · exact Or.inl hlt
  · let j₀ : Fin n := ⟨k.val - 1, by omega⟩
    have hkey0 : toLex (ηHat (ω (sweepPerm ηHat ω j₀)).1.1, -(ω (sweepPerm ηHat ω j₀)).2) =
        (sweepKey ηHat ω ∘ sweepPerm ηHat ω) j₀ := rfl
    have hkeyi : sweepKey ηHat ω i =
        (sweepKey ηHat ω ∘ sweepPerm ηHat ω) ((sweepPerm ηHat ω).symm i) := by simp
    rw [hkey0, hkeyi, hstrict.lt_iff_lt, Fin.lt_def]
    dsimp only [j₀]; omega

/-- Global optimality of the `n + 1`-candidate sweep: maximizing any metric `M` over the `n + 1`
sweep steps yields an explicit threshold `(p*, t*) ∈ [0, 1]^2` maximizing
`M (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω)` over all `(p, t) ∈ [0, 1]^2`. -/
theorem exists_empirical_rtc_opt_among_n_plus_one_candidates [MeasurableSpace X]
    (n : ℕ) (hn : 0 < n) (ηHat : X → ℝ) (hηHat : Measurable ηHat)
    (hηHatI : ∀ x, ηHat x ∈ Set.Icc (0 : ℝ) 1) {ω : Fin n → (X × Bool) × ℝ}
    (hZ : ∀ i : Fin n, (ω i).2 ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective (sweepKey ηHat ω)) (M : ConfusionMatrix → ℝ) :
    ∃ kStar : Fin (n + 1),
      let pt := sweepThreshold ηHat ω kStar
      let hpt := sweepThreshold_mem_Icc hηHatI hZ kStar
      let valStar := M (empiricalConfusionMatrix n hn (rtc pt.1 pt.2 hpt.1 hpt.2 ηHat hηHat) ω)
      valStar = Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin (n + 1) => M (sweepConfusionMatrix n hn ηHat ω k)) ∧
      (∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        M (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω) ≤ valStar) ∧
      valStar = sSup { y : ℝ |
        ∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
          y = M (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω) } := by
  obtain ⟨kStar, _, hkStar_max⟩ :=
    Finset.exists_max_image Finset.univ
      (fun k : Fin (n + 1) => M (sweepConfusionMatrix n hn ηHat ω k)) Finset.univ_nonempty
  refine ⟨kStar, ?_⟩
  intro pt hpt valStar
  have hval_eq : valStar = M (sweepConfusionMatrix n hn ηHat ω kStar) := by
    dsimp only [valStar]
    rw [empiricalConfusionMatrix_sweepThreshold n hn ηHat hηHat hηHatI hZ hinj kStar]
  have hsup_eq : valStar = Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin (n + 1) => M (sweepConfusionMatrix n hn ηHat ω k)) := by
    rw [hval_eq]
    exact le_antisymm
      (Finset.le_sup' (f := fun k : Fin (n + 1) => M (sweepConfusionMatrix n hn ηHat ω k))
        (Finset.mem_univ kStar))
      (Finset.sup'_le _ _ fun k _ => hkStar_max k (Finset.mem_univ k))
  have hle_all : ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      M (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω) ≤ valStar := by
    intro p hp t ht
    obtain ⟨k, hk⟩ := exists_sweep_eq_empiricalConfusionMatrix_rtc n hn ηHat hηHat hZ hp ht
    rw [hk, hval_eq]; exact hkStar_max k (Finset.mem_univ k)
  refine ⟨hsup_eq, hle_all, le_antisymm ?_ ?_⟩
  · exact le_csSup ⟨valStar, fun _ ⟨p, hp, t, ht, hy⟩ => hy ▸ hle_all p hp t ht⟩
      ⟨pt.1, hpt.1, pt.2, hpt.2, rfl⟩
  · exact csSup_le ⟨valStar, pt.1, hpt.1, pt.2, hpt.2, rfl⟩
      fun _ ⟨p, hp, t, ht, hy⟩ => hy ▸ hle_all p hp t ht

/-- Under `sampleMeasure PXY n`, almost surely every auxiliary uniform variable `Z_i` lies in
`(0, 1)` and all `Z_i` are pairwise distinct (hence `sweepKey ηHat ω` is injective for every
`ηHat`). -/
theorem ae_sampleMeasure_sweep_valid [MeasurableSpace X] (PXY : Measure (X × Bool))
    [IsProbabilityMeasure PXY] (n : ℕ) :
    ∀ᵐ ω ∂(sampleMeasure PXY n),
      (∀ i : Fin n, (ω i).2 ∈ Set.Ioo (0 : ℝ) 1) ∧
        Function.Injective (fun i : Fin n => (ω i).2) := by
  have hIoo : ∀ i : Fin n, ∀ᵐ ω ∂(sampleMeasure PXY n), (ω i).2 ∈ Set.Ioo (0 : ℝ) 1 := fun i => by
    have hcoord : (sampleMeasure PXY n).map (Prod.snd ∘ Function.eval i) = uniformIcc := by
      have hmp := measurePreserving_eval (fun _ : Fin n => PXY.prod uniformIcc) i
      rw [sampleMeasure_def, ← Measure.map_map measurable_snd (measurable_pi_apply i), hmp.map_eq,
        Measure.map_snd_prod, measure_univ, one_smul]
    exact ae_of_ae_map (measurable_snd.comp (measurable_pi_apply i)).aemeasurable
      (by rw [hcoord]; exact uniformIcc_ae_mem_Ioo)
  have hpair : ∀ i j : Fin n, i ≠ j →
      ∀ᵐ ω ∂(sampleMeasure PXY n), (ω i).2 ≠ (ω j).2 := fun i j hij => by
    let proj : (Fin n → (X × Bool) × ℝ) → ℝ × ℝ := fun ω => ((ω i).2, (ω j).2)
    have hproj_meas : Measurable proj :=
      (measurable_snd.comp (measurable_pi_apply i)).prodMk
        (measurable_snd.comp (measurable_pi_apply j))
    have hmap_eq : (sampleMeasure PXY n).map proj = uniformIcc.prod uniformIcc := by
      symm
      refine Measure.prod_eq fun A B hA hB => ?_
      rw [Measure.map_apply hproj_meas (hA.prod hB), sampleMeasure_def]
      let S : Fin n → Set ((X × Bool) × ℝ) := fun l =>
        if l = i then Set.univ ×ˢ A else if l = j then Set.univ ×ˢ B else Set.univ
      have hpre : proj ⁻¹' (A ×ˢ B) = Set.univ.pi S := by
        ext ω
        simp only [proj, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, S]
        refine ⟨fun ⟨hiA, hjB⟩ l => ?_, fun h => ?_⟩
        · split_ifs with hli hlj
          · subst hli; exact ⟨Set.mem_univ _, hiA⟩
          · subst hlj; exact ⟨Set.mem_univ _, hjB⟩
          · exact Set.mem_univ _
        · have hi := h i
          have hj := h j
          simp only [↓reduceIte] at hi
          simp only [hij.symm, ↓reduceIte] at hj
          exact ⟨hi.2, hj.2⟩
      rw [hpre, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : (∏ l ∈ (Finset.univ.erase i).erase j, (PXY.prod uniformIcc) (S l)) = 1 :=
        Finset.prod_eq_one fun l hl => by
          have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
          have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp [S, hli, hlj]
      rw [hrest, mul_one]; simp [S, hij.symm, Measure.prod_prod]
    have hdiag_meas : MeasurableSet { p : ℝ × ℝ | p.1 = p.2 } :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hdiag_zero : (uniformIcc.prod uniformIcc) { p : ℝ × ℝ | p.1 = p.2 } = 0 := by
      rw [Measure.prod_apply hdiag_meas]
      have hslice : ∀ x : ℝ, uniformIcc (Prod.mk x ⁻¹' { p : ℝ × ℝ | p.1 = p.2 }) = 0 :=
        fun x => by
          have hset : Prod.mk x ⁻¹' { p : ℝ × ℝ | p.1 = p.2 } = {x} := by ext y; simp [eq_comm]
          rw [hset, uniformIcc_def, Measure.restrict_apply (measurableSet_singleton x)]
          exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      simp_rw [hslice]; simp
    have hnull : (sampleMeasure PXY n) { ω : Fin n → (X × Bool) × ℝ | (ω i).2 = (ω j).2 } = 0 := by
      have hpre : proj ⁻¹' { p : ℝ × ℝ | p.1 = p.2 } =
          { ω : Fin n → (X × Bool) × ℝ | (ω i).2 = (ω j).2 } := rfl
      rw [← hpre, ← Measure.map_apply hproj_meas hdiag_meas, hmap_eq, hdiag_zero]
    rw [ae_iff]; simpa using hnull
  have hinj_all : ∀ᵐ ω ∂(sampleMeasure PXY n), ∀ i j : Fin n, i ≠ j → (ω i).2 ≠ (ω j).2 := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h => absurd hij h
    · exact (hpair i j hij).mono fun _ h _ => h
  filter_upwards [ae_all_iff.mpr hIoo, hinj_all] with ω h1 h2
  refine ⟨h1, fun i j heq => ?_⟩
  by_contra hne; exact h2 i j hne heq

end EmpiricalThresholdSweep

end Papers.arxiv_2107_01777
