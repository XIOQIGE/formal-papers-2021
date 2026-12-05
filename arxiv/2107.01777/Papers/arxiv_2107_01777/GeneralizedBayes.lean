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

public import Papers.arxiv_2107_01777.Defs
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Generalized Bayes Classifiers for Confusion Matrix Measures

Formalization of the generalized Bayes optimality theorem for arbitrary confusion matrix measures
(CMMs) via regression-thresholding classifiers (RTCs), together with supporting measure-theoretic
and Neyman--Pearson optimization lemmas from Singh and Khim, *Optimal Binary Classification Beyond
Accuracy* (`arXiv:2107.01777`).

## Main declarations

- `regression_based_classifier`: every stochastic classifier has the same population confusion
  matrix as a measurable function of the true regression function $\eta$.
- `cmm_neyman_pearson_equivalence`: equivalence between maximizing a CMM and Neyman--Pearson
  true-positive maximization under a false-positive budget.
- `positive_measure_interval_counterexample`, `exists_mem_Icc_measure_Ioo_pos`,
  `exists_mem_Icc_measure_Ioc_pos`: `Measure.dirac 1` counterexample to the left-open interval
  claim and two sharp repairs (symmetric open balls and half-open `(z - \varepsilon, z]`).
- `exists_subsets_inf_gt_sup_of_essSup_gt_essInf`: positive-measure subset separation from strict
  essential supremum/infimum inequality on nonzero-measure sets.
- `exists_rtc_opt_of_Icc`, `exists_stochastic_threshold_sol_of_opt`: Neyman--Pearson existence and
  optimality of stochastic threshold solutions.
- `generalized_bayes_optimality`, `generalized_bayes_argmax`,
  `generalized_bayes_argmax_nonempty`: generalized Bayes theorem showing every stochastic
  classifier is dominated under every CMM by an RTC on $\eta$.

## Source correspondence

- `regression_based_classifier`: `appendix.tex` Lemma 18 (`lemma:regression_based_classifier`).
- `cmm_neyman_pearson_equivalence`: `appendix.tex` Lemma 19
  (`lemma:CMM_neyman_pearson_equivalence`).
- `positive_measure_interval_counterexample`, `exists_mem_Icc_measure_Ioo_pos`,
  `exists_mem_Icc_measure_Ioc_pos`: `appendix.tex` Lemma 20 (`lemma:positive_measure_interval`).
- `exists_subsets_inf_gt_sup_of_essSup_gt_essInf`: `appendix.tex` Lemma 21 (`lemma:inf_sup`).
- `exists_rtc_opt_of_Icc`, `exists_stochastic_threshold_sol_of_opt`: `appendix.tex` Lemma 22
  (`lemma:opt_problem`).
- `generalized_bayes_optimality`, `generalized_bayes_argmax`,
  `generalized_bayes_argmax_nonempty`: `main.tex` Theorem 3 and `appendix.tex` Theorem 3
  (`thm:generalized_bayes`, `thm:generalized_bayes_app`).

## Formalization Notes

- In `appendix.tex` (`lemma:positive_measure_interval`), the claim that any measure $\mu$ on
  $[0, 1]$ with $\mu([0, 1]) > 0$ admits $z \in \mathbb{R}$ with
  $\mu([0, 1] \cap (z - \varepsilon, z)) > 0$ for all $\varepsilon > 0$ fails for
  $\mu = \delta_1$ (`positive_measure_interval_counterexample`). The sharp forms hold for
  symmetric open intervals $(z - \varepsilon, z + \varepsilon)$ (`exists_mem_Icc_measure_Ioo_pos`)
  and half-open intervals $(z - \varepsilon, z]$ (`exists_mem_Icc_measure_Ioc_pos`).
-/

public section

namespace Papers.arxiv_2107_01777

open MeasureTheory Filter Set Topology
open scoped unitInterval

private lemma integrable_unit_prod_gb {X : Type*} [MeasurableSpace X] (PX : Measure X)
    [IsFiniteMeasure PX] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfI : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hgI : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x => f x * g x) PX := by
  refine Integrable.of_mem_Icc 0 1 (hf.mul hg).aemeasurable ?_
  filter_upwards with x
  exact ⟨mul_nonneg (hfI x).1 (hgI x).1,
    (mul_le_of_le_one_left (hgI x).1 (hfI x).2).trans (hgI x).2⟩

/-! ### Reduction to Regression-Based Classifiers and Neyman--Pearson Equivalence -/

section RegressionReduction

variable {X : Type*} [MeasurableSpace X]

private lemma regression_condExp_exists (PX : Measure X)
    (η : X → ℝ) (s : StochasticClassifier X) :
    ∃ f : ℝ → ℝ, Measurable f ∧ (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) ∧
      (fun x => f (η x)) =ᵐ[PX] PX[s | MeasurableSpace.comap η inferInstance] := by
  have hg_meas : Measurable[MeasurableSpace.comap η inferInstance]
      (PX[s | MeasurableSpace.comap η inferInstance]) :=
    stronglyMeasurable_condExp.measurable
  obtain ⟨f₀, hf₀_meas, hg_eq⟩ := hg_meas.exists_eq_measurable_comp
  let f : ℝ → ℝ := fun z => max 0 (min 1 (f₀ z))
  have hf_meas : Measurable f := measurable_const.max (measurable_const.min hf₀_meas)
  have hfI : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1 := fun z =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg_nonneg : 0 ≤ᵐ[PX] PX[s | MeasurableSpace.comap η inferInstance] :=
    condExp_nonneg (ae_of_all _ s.nonneg)
  have hg_le_one : ∀ᵐ x ∂PX, PX[s | MeasurableSpace.comap η inferInstance] x ≤ 1 :=
    condExp_le_nonneg_const zero_le_one (ae_of_all _ s.le_one)
  refine ⟨f, hf_meas, hfI, ?_⟩
  filter_upwards [hg_nonneg, hg_le_one] with x hx0 hx1
  simp only [Pi.zero_apply] at hx0
  have hgx : f₀ (η x) = PX[s | MeasurableSpace.comap η inferInstance] x := congrFun hg_eq.symm x
  simp only [f, hgx, min_eq_right hx1, max_eq_right hx0]

/-- Any stochastic classifier admits a measurable `[0, 1]`-valued function `f` of the true
regression function `η` with the exact same population confusion matrix. -/
theorem regression_based_classifier (PX : Measure X) [IsProbabilityMeasure PX]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (s : StochasticClassifier X) :
    ∃ (f : ℝ → ℝ) (hf : Measurable f) (hfI : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1),
      confusionMatrixOf PX η hη hηI (StochasticClassifier.comp η hη f hf hfI) =
        confusionMatrixOf PX η hη hηI s := by
  have hmη : MeasurableSpace.comap η inferInstance ≤ ‹MeasurableSpace X› := hη.comap_le
  obtain ⟨f, hf_meas, hfI, hf_ae⟩ := regression_condExp_exists PX η s
  have hη_sm : StronglyMeasurable[MeasurableSpace.comap η inferInstance] η :=
    (Measurable.of_comap_le le_rfl).stronglyMeasurable
  have hpull : PX[fun x => η x * s x | MeasurableSpace.comap η inferInstance] =ᵐ[PX]
      fun x => η x * PX[s | MeasurableSpace.comap η inferInstance] x :=
    condExp_mul_of_stronglyMeasurable_left hη_sm
      (integrable_unit_prod_gb PX hη s.measurable hηI s.mem_Icc) (s.integrable PX)
  let s' := StochasticClassifier.comp η hη f hf_meas hfI
  refine ⟨f, hf_meas, hfI, confusionMatrixOf_eq_of_integral_eq PX η hη hηI ?_ ?_⟩
  · calc
      ∫ x, s' x ∂PX = ∫ x, PX[s | MeasurableSpace.comap η inferInstance] x ∂PX :=
          integral_congr_ae (hf_ae.mono fun x hx => by simp [s', hx])
      _ = ∫ x, s x ∂PX := integral_condExp hmη
  · calc
      ∫ x, η x * s' x ∂PX
          = ∫ x, η x * PX[s | MeasurableSpace.comap η inferInstance] x ∂PX :=
            integral_congr_ae (hf_ae.mono fun x hx => by simp [s', hx])
      _ = ∫ x, PX[fun y => η y * s y | MeasurableSpace.comap η inferInstance] x ∂PX :=
          (integral_congr_ae hpull).symm
      _ = ∫ x, η x * s x ∂PX := integral_condExp hmη

private theorem cmm_le_of_fp_le_of_tp_ge (PX : Measure X) [IsProbabilityMeasure PX]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    {M : ConfusionMatrix → ℝ} (hM : IsCMM M) {s₁ s₂ : StochasticClassifier X}
    (hfp : (confusionMatrixOf PX η hη hηI s₂).fp ≤ (confusionMatrixOf PX η hη hηI s₁).fp)
    (htp : (confusionMatrixOf PX η hη hηI s₁).tp ≤ (confusionMatrixOf PX η hη hηI s₂).tp) :
    M (confusionMatrixOf PX η hη hηI s₁) ≤ M (confusionMatrixOf PX η hη hηI s₂) := by
  refine hM.le_of_marginals ?_ ?_ hfp htp
  · rw [confusionMatrixOf_tn_add_fp, confusionMatrixOf_tn_add_fp]
  · rw [confusionMatrixOf_tp_add_fn, confusionMatrixOf_tp_add_fn]

/-- Neyman--Pearson reduction for CMMs: if `fStar ∘ η` maximizes a CMM `M` and `f` solves the
constrained Neyman--Pearson maximization problem at the false-positive level of `fStar ∘ η`,
then `f ∘ η` also maximizes `M`. -/
theorem cmm_neyman_pearson_equivalence (PX : Measure X) [IsProbabilityMeasure PX]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    {M : ConfusionMatrix → ℝ} (hM : IsCMM M)
    (fStar : ℝ → ℝ) (hfStar : Measurable fStar) (hfStarI : ∀ z, fStar z ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ s : StochasticClassifier X,
      M (confusionMatrixOf PX η hη hηI s) ≤
        M (confusionMatrixOf PX η hη hηI (StochasticClassifier.comp η hη fStar hfStar hfStarI)))
    (f : ℝ → ℝ) (hf : Measurable f) (hfI : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    (hfeas : ∫ x, (1 - η x) * f (η x) ∂PX ≤ ∫ x, (1 - η x) * fStar (η x) ∂PX)
    (hopt : ∀ g : ℝ → ℝ, Measurable g → (∀ z, g z ∈ Set.Icc (0 : ℝ) 1) →
      ∫ x, (1 - η x) * g (η x) ∂PX ≤ ∫ x, (1 - η x) * fStar (η x) ∂PX →
      ∫ x, η x * g (η x) ∂PX ≤ ∫ x, η x * f (η x) ∂PX) :
    ∀ s : StochasticClassifier X,
      M (confusionMatrixOf PX η hη hηI s) ≤
        M (confusionMatrixOf PX η hη hηI (StochasticClassifier.comp η hη f hf hfI)) := by
  let sStar := StochasticClassifier.comp η hη fStar hfStar hfStarI
  let s' := StochasticClassifier.comp η hη f hf hfI
  have htp : (confusionMatrixOf PX η hη hηI sStar).tp ≤
      (confusionMatrixOf PX η hη hηI s').tp := by
    simpa [sStar, s'] using hopt fStar hfStar hfStarI le_rfl
  have hfp : (confusionMatrixOf PX η hη hηI s').fp ≤
      (confusionMatrixOf PX η hη hηI sStar).fp := by simpa [sStar, s'] using hfeas
  have hle : M (confusionMatrixOf PX η hη hηI sStar) ≤ M (confusionMatrixOf PX η hη hηI s') :=
    cmm_le_of_fp_le_of_tp_ge PX η hη hηI hM hfp htp
  intro s
  exact (hmax s).trans hle

end RegressionReduction

/-! ### Measure-Theoretic Technical Lemmas -/

section MeasureLemmas

/-- Counterexample to the left-open interval claim (`lemma:positive_measure_interval` in
`appendix.tex`): the Dirac probability measure at `1` puts mass `1` on `[0, 1]`, yet for every
`z : ℝ` there exists `ε > 0` such that `[0, 1] ∩ (z - ε, z)` has measure `0`. -/
theorem positive_measure_interval_counterexample :
    let μ : Measure ℝ := Measure.dirac (1 : ℝ)
    0 < μ (Set.Icc 0 1) ∧
      ∀ z : ℝ, ∃ ε > 0, μ (Set.Icc 0 1 ∩ Set.Ioo (z - ε) z) = 0 := by
  refine ⟨by simp, fun z => ?_⟩
  by_cases hz : z ≤ 1
  · refine ⟨1, zero_lt_one, ?_⟩
    have hnot : (1 : ℝ) ∉ Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (z - 1) z := by rintro ⟨_, _, h1z⟩; linarith
    simp [Measure.dirac_apply' _ (measurableSet_Icc.inter measurableSet_Ioo), hnot]
  · refine ⟨(z - 1) / 2, by linarith, ?_⟩
    have hnot : (1 : ℝ) ∉ Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (z - (z - 1) / 2) z := by
      rintro ⟨_, hlt, _⟩; linarith
    simp [Measure.dirac_apply' _ (measurableSet_Icc.inter measurableSet_Ioo), hnot]

/-- Sharp repair (symmetric open neighborhoods) of `lemma:positive_measure_interval`: any measure
`μ` giving positive mass to `[0, 1]` admits `z ∈ [0, 1]` such that every symmetric open ball
around `z` meets `[0, 1]` in positive measure. -/
theorem exists_mem_Icc_measure_Ioo_pos (μ : Measure ℝ) (hμ : 0 < μ (Set.Icc 0 1)) :
    ∃ z ∈ Set.Icc (0 : ℝ) 1, ∀ ε > 0, 0 < μ (Set.Icc 0 1 ∩ Set.Ioo (z - ε) (z + ε)) := by
  by_contra h
  push Not at h
  have hcov : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∃ ε > 0, μ (Set.Icc 0 1 ∩ Set.Ioo (z - ε) (z + ε)) = 0 :=
    fun z hz => by
      obtain ⟨ε, hε, h0⟩ := h z hz
      exact ⟨ε, hε, le_antisymm h0 bot_le⟩
  choose ε hε_pos hε_zero using fun z : Set.Icc (0 : ℝ) 1 => hcov z z.2
  have hsub : Set.Icc (0 : ℝ) 1 ⊆
      ⋃ z : Set.Icc (0 : ℝ) 1, Set.Ioo ((z : ℝ) - ε z) ((z : ℝ) + ε z) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by linarith [hε_pos ⟨x, hx⟩], by linarith [hε_pos ⟨x, hx⟩]⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
    (fun z : Set.Icc (0 : ℝ) 1 => Set.Ioo ((z : ℝ) - ε z) ((z : ℝ) + ε z))
    (fun _ => isOpen_Ioo) hsub
  have hnull : μ (Set.Icc 0 1) = 0 := by
    refine measure_mono_null (fun x hx => ?_)
      ((measure_biUnion_null_iff t.countable_toSet).mpr fun z _ => hε_zero z)
    obtain ⟨z, hz, hzx⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact Set.mem_iUnion₂.mpr ⟨z, hz, ⟨hx, hzx⟩⟩
  exact hμ.ne' hnull

/-- Sharp repair (left half-open intervals) of `lemma:positive_measure_interval`: any measure `μ`
giving positive mass to `[0, 1]` admits `z ∈ [0, 1]` such that `[0, 1] ∩ (z - ε, z]` has positive
measure for every `ε > 0`. -/
theorem exists_mem_Icc_measure_Ioc_pos (μ : Measure ℝ) (hμ : 0 < μ (Set.Icc 0 1)) :
    ∃ z ∈ Set.Icc (0 : ℝ) 1, ∀ ε > 0, 0 < μ (Set.Icc 0 1 ∩ Set.Ioc (z - ε) z) := by
  by_contra h
  push Not at h
  have hcov : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∃ ε > 0, μ (Set.Icc 0 1 ∩ Set.Ioc (z - ε) z) = 0 :=
    fun z hz => by
      obtain ⟨ε, hε, h0⟩ := h z hz
      exact ⟨ε, hε, le_antisymm h0 bot_le⟩
  let A : Set ℝ := { a ∈ Set.Icc (0 : ℝ) 1 | μ (Set.Icc a 1) = 0 }
  have h1_mem : (1 : ℝ) ∈ A := by
    obtain ⟨ε₁, hε₁, hμ₁⟩ := hcov 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨⟨zero_le_one, le_rfl⟩, measure_mono_null (fun x hx => ?_) hμ₁⟩
    obtain rfl : x = 1 := le_antisymm hx.2 hx.1
    exact ⟨⟨zero_le_one, le_rfl⟩, by linarith, le_rfl⟩
  have hA_ne : A.Nonempty := ⟨1, h1_mem⟩
  have hA_bdd : BddBelow A := ⟨0, fun a ha => ha.1.1⟩
  let a₀ : ℝ := sInf A
  have ha₀_Icc : a₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csInf hA_ne fun a ha => ha.1.1, csInf_le hA_bdd h1_mem⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_zero⟩ := hcov a₀ ha₀_Icc
  have ha₀_pt : μ {a₀} = 0 := by
    refine measure_mono_null (fun x hx => ?_) hε₀_zero
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨ha₀_Icc, by linarith, le_rfl⟩
  have h_ex : ∀ n : ℕ, ∃ a ∈ A, a < a₀ + 1 / ((n : ℝ) + 1) := fun n =>
    exists_lt_of_csInf_lt hA_ne (lt_add_of_pos_right a₀ (by positivity))
  choose seq hseq_mem hseq_lt using h_ex
  have ha₀_Ioc : μ (Set.Ioc a₀ 1) = 0 := by
    have hsub : Set.Ioc a₀ 1 ⊆ ⋃ n : ℕ, Set.Icc (seq n) 1 := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.1)
      exact Set.mem_iUnion.mpr ⟨n, by linarith [hseq_lt n], hx.2⟩
    exact measure_mono_null hsub (measure_iUnion_null fun n => (hseq_mem n).2)
  have ha₀_tail : μ (Set.Icc a₀ 1) = 0 := by
    have hsub : Set.Icc a₀ 1 ⊆ {a₀} ∪ Set.Ioc a₀ 1 := fun x hx =>
      (eq_or_lt_of_le hx.1).imp (fun he => he.symm) (fun hlt => ⟨hlt, hx.2⟩)
    exact measure_mono_null hsub (measure_union_null ha₀_pt ha₀_Ioc)
  have ha₀_zero : a₀ = 0 := by
    by_contra ha₀_ne
    have ha₀_pos : 0 < a₀ := lt_of_le_of_ne ha₀_Icc.1 (Ne.symm ha₀_ne)
    let a' : ℝ := max 0 (a₀ - ε₀ / 2)
    have ha'_lt : a' < a₀ := max_lt ha₀_pos (by linarith)
    have ha'_Icc : a' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ha'_lt.le.trans ha₀_Icc.2⟩
    have ha'_left : μ (Set.Icc a' a₀) = 0 := by
      refine measure_mono_null (fun x hx => ?_) hε₀_zero
      exact ⟨⟨ha'_Icc.1.trans hx.1, hx.2.trans ha₀_Icc.2⟩,
        lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hx.1), hx.2⟩
    have ha'_mem : a' ∈ A := by
      refine ⟨ha'_Icc, measure_mono_null (fun x hx => ?_) (measure_union_null ha'_left ha₀_tail)⟩
      rcases le_or_gt x a₀ with hle | hgt
      · exact Or.inl ⟨hx.1, hle⟩
      · exact Or.inr ⟨hgt.le, hx.2⟩
    exact (csInf_le hA_bdd ha'_mem).not_gt ha'_lt
  rw [ha₀_zero] at ha₀_tail
  exact hμ.ne' ha₀_tail

private lemma ae_isCoboundedUnder_le {α : Type*} [MeasurableSpace α] (ν : Measure α) (hν : ν ≠ 0)
    (f : α → ℝ) : (ae ν).IsCoboundedUnder (· ≤ ·) f := by
  by_contra h
  rw [IsCoboundedUnder, IsCobounded] at h
  push Not at h
  have h_all : ∀ n : ℕ, ∀ᵐ x ∂ν, f x ≤ -(n : ℝ) := fun n => by
    obtain ⟨a, ha, han⟩ := h (-(n : ℝ))
    exact ha.mono fun x hx => hx.trans han.le
  have h_false : ∀ᵐ x ∂ν, False := (ae_all_iff.mpr h_all).mono fun x hx => by
    obtain ⟨n, hn⟩ := exists_nat_gt (-f x)
    linarith [hx n]
  exact hν (ae_eq_bot.mp (eventually_false_iff_eq_bot.mp h_false))

private lemma ae_isCoboundedUnder_ge {α : Type*} [MeasurableSpace α] (ν : Measure α) (hν : ν ≠ 0)
    (f : α → ℝ) : (ae ν).IsCoboundedUnder (· ≥ ·) f := by
  by_contra h
  rw [IsCoboundedUnder, IsCobounded] at h
  push Not at h
  have h_all : ∀ n : ℕ, ∀ᵐ x ∂ν, (n : ℝ) ≤ f x := fun n => by
    obtain ⟨a, ha, han⟩ := h (n : ℝ)
    exact ha.mono fun x hx => han.le.trans hx
  have h_false : ∀ᵐ x ∂ν, False := (ae_all_iff.mpr h_all).mono fun x hx => by
    obtain ⟨n, hn⟩ := exists_nat_gt (f x)
    linarith [hx n]
  exact hν (ae_eq_bot.mp (eventually_false_iff_eq_bot.mp h_false))

/-- Subset separation from essential extrema (`lemma:inf_sup` in `appendix.tex`), with nonzero
measure assumptions `μ E ≠ 0` and `μ F ≠ 0`. -/
theorem exists_subsets_inf_gt_sup_of_essSup_gt_essInf {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {E F : Set α} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hμE : μ E ≠ 0) (hμF : μ F ≠ 0) {f : α → ℝ} (hf : Measurable f)
    (h_gt : essInf f (μ.restrict F) < essSup f (μ.restrict E)) :
    ∃ (A B : Set α), MeasurableSet A ∧ MeasurableSet B ∧ A ⊆ E ∧ B ⊆ F ∧
      0 < μ A ∧ 0 < μ B ∧
      (∀ x ∈ A, ∀ y ∈ B, f y < f x) ∧
      (A.Nonempty ∧ B.Nonempty ∧ sSup (f '' B) < sInf (f '' A)) := by
  have hνE : μ.restrict E ≠ 0 := by rwa [ne_eq, Measure.restrict_eq_zero]
  have hνF : μ.restrict F ≠ 0 := by rwa [ne_eq, Measure.restrict_eq_zero]
  obtain ⟨m, hm₁, hm₂⟩ := exists_between h_gt
  obtain ⟨b, hb₁, hb₂⟩ := exists_between hm₁
  obtain ⟨a, ha₁, ha₂⟩ := exists_between hm₂
  have hfreqA : ∃ᶠ x in ae (μ.restrict E), a < f x :=
    frequently_lt_of_lt_limsup (ae_isCoboundedUnder_le (μ.restrict E) hνE f) ha₂
  have hfreqB : ∃ᶠ y in ae (μ.restrict F), f y < b :=
    frequently_lt_of_liminf_lt (ae_isCoboundedUnder_ge (μ.restrict F) hνF f) hb₁
  let A : Set α := E ∩ { x | a ≤ f x }
  let B : Set α := F ∩ { y | f y ≤ b }
  have hμA : 0 < μ A := by
    rw [pos_iff_ne_zero]
    intro hzero
    have hres : (μ.restrict E) { x | a < f x } = 0 := by
      rw [Measure.restrict_apply' hE]
      have hsub : { x | a < f x } ∩ E ⊆ A := by
        rintro x ⟨h1, h2⟩
        exact ⟨h2, le_of_lt (Set.mem_ofPred_eq.mp h1)⟩
      exact measure_mono_null hsub hzero
    exact hfreqA ((ae_iff.mpr (by simpa [not_lt] using hres)).mono fun x hx => not_lt.mpr hx)
  have hμB : 0 < μ B := by
    rw [pos_iff_ne_zero]
    intro hzero
    have hres : (μ.restrict F) { y | f y < b } = 0 := by
      rw [Measure.restrict_apply' hF]
      have hsub : { y | f y < b } ∩ F ⊆ B := by
        rintro y ⟨h1, h2⟩
        exact ⟨h2, le_of_lt (Set.mem_ofPred_eq.mp h1)⟩
      exact measure_mono_null hsub hzero
    exact hfreqB ((ae_iff.mpr (by simpa [not_lt] using hres)).mono fun y hy => not_lt.mpr hy)
  have hA_ne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun he => by simp [he] at hμA)
  have hB_ne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun he => by simp [he] at hμB)
  have h_sSup_le : sSup (f '' B) ≤ b :=
    csSup_le (hB_ne.image f) (by rintro _ ⟨y, hy, rfl⟩; exact hy.2)
  have h_le_sInf : a ≤ sInf (f '' A) :=
    le_csInf (hA_ne.image f) (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)
  have h_lt_ab : b < a := hb₂.trans ha₁
  refine ⟨A, B, hE.inter (hf measurableSet_Ici), hF.inter (hf measurableSet_Iic),
    Set.inter_subset_left, Set.inter_subset_left, hμA, hμB,
    fun x hx y hy => lt_of_le_of_lt hy.2 (lt_of_lt_of_le h_lt_ab hx.2),
    hA_ne, hB_ne, lt_of_le_of_lt h_sSup_le (lt_of_lt_of_le h_lt_ab h_le_sInf)⟩

end MeasureLemmas

/-! ### Constrained Optimization and Generalized Bayes Theorem -/

section NeymanPearsonAndGeneralizedBayes

private lemma integrable_Icc_real (PZ : Measure ℝ) [IsFiniteMeasure PZ]
    (hPZ : ∀ᵐ z ∂PZ, z ∈ Set.Icc (0 : ℝ) 1) : Integrable (fun z : ℝ => z) PZ := by
  refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [hPZ] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
  exact hz.2

private lemma integrable_one_sub_Icc_real (PZ : Measure ℝ) [IsFiniteMeasure PZ]
    (hPZ : ∀ᵐ z ∂PZ, z ∈ Set.Icc (0 : ℝ) 1) : Integrable (fun z : ℝ => 1 - z) PZ :=
  (integrable_const 1).sub (integrable_Icc_real PZ hPZ)

private lemma integrable_mul_Icc_real (PZ : Measure ℝ) [IsFiniteMeasure PZ]
    (hPZ : ∀ᵐ z ∂PZ, z ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : Measurable f)
    (hfI : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun z : ℝ => z * f z) PZ ∧ Integrable (fun z : ℝ => (1 - z) * f z) PZ := by
  refine ⟨Integrable.of_bound (measurable_id.mul hf).aestronglyMeasurable 1 ?_,
    Integrable.of_bound ((measurable_const.sub measurable_id).mul hf).aestronglyMeasurable 1 ?_⟩
  · filter_upwards [hPZ] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz.1 (hfI z).1)]
    exact (mul_le_of_le_one_left (hfI z).1 hz.2).trans (hfI z).2
  · filter_upwards [hPZ] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (hfI z).1)]
    exact (mul_le_of_le_one_left (hfI z).1 (sub_le_self 1 hz.1)).trans (hfI z).2

private lemma integral_one_sub_rtcScore (PZ : Measure ℝ) [IsFiniteMeasure PZ]
    (hPZ : ∀ᵐ z ∂PZ, z ∈ Set.Icc (0 : ℝ) 1) (p t : ℝ) :
    ∫ z, (1 - z) * rtcScore p t id z ∂PZ =
      p * (1 - t) * PZ.real {t} + ∫ z in Set.Ioi t, (1 - z) ∂PZ := by
  have hsplit : (fun z : ℝ => (1 - z) * rtcScore p t id z) =
      fun z => ({t} : Set ℝ).indicator (fun w => p * (1 - w)) z +
        (Set.Ioi t).indicator (fun w => 1 - w) z := by
    ext z
    rw [rtcScore_def]
    rcases lt_trichotomy z t with hlt | rfl | hgt
    · simp [hlt.ne, hlt.not_gt, Set.indicator_of_notMem]
    · simp [Set.indicator_of_mem, Set.indicator_of_notMem, mul_comm]
    · simp [hgt.ne', hgt, Set.indicator_of_notMem, Set.indicator_of_mem]
  have i1s : Integrable (fun z : ℝ => 1 - z) PZ := integrable_one_sub_Icc_real PZ hPZ
  rw [hsplit, integral_add ((i1s.const_mul p).indicator (measurableSet_singleton t))
      (i1s.indicator measurableSet_Ioi),
    integral_indicator (measurableSet_singleton t), integral_indicator measurableSet_Ioi]
  congr 1
  have hcon : Set.EqOn (fun w => p * (1 - w)) (fun _ => p * (1 - t)) {t} :=
    fun w hw => by rw [Set.mem_singleton_iff.mp hw]
  rw [setIntegral_congr_fun (measurableSet_singleton t) hcon, setIntegral_const, smul_eq_mul,
    mul_comm]

private lemma tendsto_setIntegral_Ioi_one_sub (PZ : Measure ℝ) [IsFiniteMeasure PZ]
    (hPZ : ∀ᵐ z ∂PZ, z ∈ Set.Icc (0 : ℝ) 1) (s : ℕ → ℝ) (S_lim : Set ℝ)
    (hS_lim : MeasurableSet S_lim)
    (h_lim : ∀ z : ℝ, Tendsto (fun n => (Set.Ioi (s n)).indicator (fun w => 1 - w) z) atTop
      (𝓝 (S_lim.indicator (fun w => 1 - w) z))) :
    Tendsto (fun n => ∫ z in Set.Ioi (s n), (1 - z) ∂PZ) atTop
      (𝓝 (∫ z in S_lim, (1 - z) ∂PZ)) := by
  let g : ℕ → ℝ → ℝ := fun n => (Set.Ioi (s n)).indicator (fun z => 1 - z)
  have h1z_int := integrable_one_sub_Icc_real PZ hPZ
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) PZ := fun n =>
    ((measurable_const.sub measurable_id).indicator measurableSet_Ioi).aestronglyMeasurable
  have hg_bound : ∀ n, ∀ᵐ z ∂PZ, ‖g n z‖ ≤ ‖(1 : ℝ) - z‖ := fun n =>
    ae_of_all _ fun z => by by_cases hz : z ∈ Set.Ioi (s n) <;> simp [g, hz]
  have h_tend := tendsto_integral_of_dominated_convergence (fun z => ‖(1 : ℝ) - z‖)
    hg_meas h1z_int.norm hg_bound (ae_of_all _ h_lim)
  simpa only [g, integral_indicator measurableSet_Ioi, integral_indicator hS_lim] using h_tend

private lemma pointwise_neyman_pearson_ineq (p t : ℝ) {f : ℝ → ℝ}
    (hfI : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    t * ((1 - z) * rtcScore p t id z - (1 - z) * f z) ≤
      (1 - t) * (z * rtcScore p t id z - z * f z) := by
  have hprod : 0 ≤ (z - t) * (rtcScore p t id z - f z) := by
    rw [rtcScore_def]
    rcases lt_trichotomy z t with hlt | rfl | hgt
    · simp only [id_eq, hlt.ne, ↓reduceIte, hlt.not_gt, zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (neg_nonpos.mpr (hfI z).1)
    · simp
    · simp only [id_eq, hgt.ne', ↓reduceIte, hgt]
      exact mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr (hfI z).2)
  linarith

/-- Unconditional Neyman--Pearson optimality of stochastic threshold functions on `(ℝ, PZ)` when
`PZ` is a probability measure supported on `[0, 1]`. -/
theorem exists_rtc_opt_of_Icc (PZ : Measure ℝ) [IsProbabilityMeasure PZ]
    (hPZ : ∀ᵐ z ∂PZ, z ∈ Set.Icc (0 : ℝ) 1) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ z, (1 - z) * rtcScore p t id z ∂PZ ≤ c ∧
      ∀ f : ℝ → ℝ, Measurable f → (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        ∫ z, (1 - z) * f z ∂PZ ≤ c →
        ∫ z, z * f z ∂PZ ≤ ∫ z, z * rtcScore p t id z ∂PZ := by
  let S : Set ℝ := { t ∈ Set.Icc (0 : ℝ) 1 | ∫ z in Set.Ioi t, (1 - z) ∂PZ ≤ c }
  have h1_null : PZ (Set.Ioi (1 : ℝ)) = 0 := by
    have hsub : Set.Ioi (1 : ℝ) ⊆ { z : ℝ | ¬ z ∈ Set.Icc (0 : ℝ) 1 } :=
      fun z hz hIcc => (lt_irrefl (1 : ℝ)) (lt_of_lt_of_le hz hIcc.2)
    exact measure_mono_null hsub (ae_iff.mp hPZ)
  have h1_mem : (1 : ℝ) ∈ S := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [Measure.restrict_eq_zero.mpr h1_null, integral_zero_measure]
    exact hc.1
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csInf hS_ne fun t ht => ht.1.1, csInf_le hS_bdd h1_mem⟩
  have h1z_int : Integrable (fun z : ℝ => 1 - z) PZ := integrable_one_sub_Icc_real PZ hPZ
  have h_oi_le : ∫ z in Set.Ioi t₀, (1 - z) ∂PZ ≤ c := by
    by_cases ht₀ : t₀ ∈ S
    · exact ht₀.2
    · have h_ex : ∀ n : ℕ, ∃ t ∈ S, t₀ ≤ t ∧ t < t₀ + 1 / ((n : ℝ) + 1) := fun n => by
        obtain ⟨t, htS, hlt⟩ := exists_lt_of_csInf_lt hS_ne
          (lt_add_of_pos_right t₀ (one_div_pos.mpr (Nat.cast_add_one_pos n)))
        exact ⟨t, htS, csInf_le hS_bdd htS, hlt⟩
      choose t htS htle htlt using h_ex
      have ht_strict : ∀ n, t₀ < t n := fun n =>
        lt_of_le_of_ne (htle n) (fun heq => ht₀ (heq ▸ htS n))
      have ht_tend : Tendsto t atTop (𝓝 t₀) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ htle
          (fun n => (htlt n).le)
        simpa only [add_zero] using
          (tendsto_const_nhds (x := t₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
      have h_lim := tendsto_setIntegral_Ioi_one_sub PZ hPZ t (Set.Ioi t₀) measurableSet_Ioi
        fun z => by
          by_cases hz : t₀ < z
          · refine Tendsto.congr' ((ht_tend.eventually_lt_const hz).mono fun n hn => ?_)
              tendsto_const_nhds
            simp [Set.mem_Ioi, hn, hz]
          · refine Tendsto.congr' (Eventually.of_forall fun n => ?_) tendsto_const_nhds
            have hle : ¬ t n < z := fun hlt => hz ((ht_strict n).trans hlt)
            simp [Set.mem_Ioi, hle, hz]
      exact le_of_tendsto h_lim (Eventually.of_forall fun n => (htS n).2)
  by_cases h_zero_all : t₀ = 0 ∧ ∫ z in Set.Ici (0 : ℝ), (1 - z) ∂PZ ≤ c
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · rw [integral_one_sub_rtcScore PZ hPZ 1 0]
      have hsplit : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by ext z; simp [le_iff_eq_or_lt, eq_comm]
      have hcon : Set.EqOn (fun z : ℝ => 1 - z) (fun _ => (1 : ℝ)) {0} :=
        fun z hz => by simp [Set.mem_singleton_iff.mp hz]
      have hset : ∫ z in {0}, (1 - z) ∂PZ = (1 : ℝ) * (1 - 0) * PZ.real {0} := by
        rw [setIntegral_congr_fun (measurableSet_singleton 0) hcon, setIntegral_const, smul_eq_mul]
        ring
      rw [← hset, ← setIntegral_union (by simp) measurableSet_Ioi
        h1z_int.integrableOn h1z_int.integrableOn, ← hsplit]
      exact h_zero_all.2
    · intro f hf hfI _
      obtain ⟨izf, _⟩ := integrable_mul_Icc_real PZ hPZ hf hfI
      obtain ⟨izrtc, _⟩ := integrable_mul_Icc_real PZ hPZ
        (measurable_rtcScore 1 0 measurable_id) (rtcScore_mem_Icc ⟨zero_le_one, le_rfl⟩ 0 id)
      refine integral_mono_ae izf izrtc ?_
      filter_upwards [hPZ] with z hz
      have hrtc1 : rtcScore 1 0 id z = 1 := by
        rw [rtcScore_def]
        rcases eq_or_lt_of_le hz.1 with rfl | hgt
        · simp
        · simp [hgt, hgt.ne']
      rw [hrtc1, mul_one]
      exact mul_le_of_le_one_right hz.1 (hfI z).2
  · have h_ci_ge : c ≤ ∫ z in Set.Ici t₀, (1 - z) ∂PZ := by
      rcases eq_or_lt_of_le ht₀_Icc.1 with ht₀_eq | ht₀_pos
      · rw [← ht₀_eq]
        push Not at h_zero_all
        exact (h_zero_all ht₀_eq.symm).le
      · obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht₀_pos
        let s : ℕ → ℝ := fun n => t₀ - 1 / ((n : ℝ) + 1)
        have hs_tend : Tendsto s atTop (𝓝 t₀) := by
          simpa only [s, sub_zero] using
            (tendsto_const_nhds (x := t₀)).sub tendsto_one_div_add_atTop_nhds_zero_nat
        have hs_lt : ∀ n, s n < t₀ := fun n => sub_lt_self t₀ (by positivity)
        have hs_nonneg : ∀ n ≥ N, 0 ≤ s n := fun n hn => by
          have h1n : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
          dsimp [s]; linarith
        have hs_gt_c : ∀ n ≥ N, c < ∫ z in Set.Ioi (s n), (1 - z) ∂PZ := fun n hn => by
          by_contra hle
          push Not at hle
          exact (csInf_le hS_bdd ⟨⟨hs_nonneg n hn, (hs_lt n).le.trans ht₀_Icc.2⟩, hle⟩).not_gt
            (hs_lt n)
        have h_lim := tendsto_setIntegral_Ioi_one_sub PZ hPZ s (Set.Ici t₀) measurableSet_Ici
          fun z => by
            by_cases hz : t₀ ≤ z
            · refine Tendsto.congr' (Eventually.of_forall fun n => ?_) tendsto_const_nhds
              simp [Set.mem_Ici, Set.mem_Ioi, lt_of_lt_of_le (hs_lt n) hz, hz]
            · have hev : ∀ᶠ n in atTop, z < s n := hs_tend.eventually_const_lt (lt_of_not_ge hz)
              refine Tendsto.congr' (hev.mono fun n hn => ?_) tendsto_const_nhds
              simp [Set.mem_Ici, Set.mem_Ioi, hn.not_gt, hz]
        exact ge_of_tendsto h_lim (eventually_atTop.mpr ⟨N, fun n hn => (hs_gt_c n hn).le⟩)
    have hsplit : Set.Ici t₀ = {t₀} ∪ Set.Ioi t₀ := by ext z; simp [le_iff_eq_or_lt, eq_comm]
    have hcon : Set.EqOn (fun z : ℝ => 1 - z) (fun _ => 1 - t₀) {t₀} :=
      fun z hz => by simp [Set.mem_singleton_iff.mp hz]
    have hci_eq : ∫ z in Set.Ici t₀, (1 - z) ∂PZ =
        (1 - t₀) * PZ.real {t₀} + ∫ z in Set.Ioi t₀, (1 - z) ∂PZ := by
      rw [hsplit, setIntegral_union (by simp) measurableSet_Ioi
        h1z_int.integrableOn h1z_int.integrableOn,
        setIntegral_congr_fun (measurableSet_singleton t₀) hcon, setIntegral_const, smul_eq_mul,
        mul_comm]
    let A : ℝ := ∫ z in Set.Ioi t₀, (1 - z) ∂PZ
    let B : ℝ := (1 - t₀) * PZ.real {t₀}
    have hB_nonneg : 0 ≤ B := mul_nonneg (sub_nonneg.mpr ht₀_Icc.2) measureReal_nonneg
    have hc_range : A ≤ c ∧ c ≤ B + A := ⟨h_oi_le, hci_eq ▸ h_ci_ge⟩
    let p₀ : ℝ := if B = 0 then 1 else (c - A) / B
    have hp₀_Icc : p₀ ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases hB : B = 0
      · simp [p₀, hB]
      · have hB_pos : 0 < B := lt_of_le_of_ne hB_nonneg (Ne.symm hB)
        simp only [p₀, hB, ↓reduceIte]
        exact ⟨div_nonneg (sub_nonneg.mpr hc_range.1) hB_pos.le,
          (div_le_one hB_pos).mpr (by linarith [hc_range.2])⟩
    have h_rtc_feas : ∫ z, (1 - z) * rtcScore p₀ t₀ id z ∂PZ = c := by
      rw [integral_one_sub_rtcScore PZ hPZ p₀ t₀, mul_assoc]
      change p₀ * B + A = c
      by_cases hB : B = 0
      · simp only [p₀, hB, ↓reduceIte, mul_zero, zero_add]
        linarith [hc_range.1, hc_range.2, hB]
      · simp only [p₀, hB, ↓reduceIte, div_mul_cancel₀ _ hB]
        ring
    refine ⟨p₀, hp₀_Icc, t₀, ht₀_Icc, h_rtc_feas.le, ?_⟩
    intro f hf hfI hfc
    obtain ⟨izf, i1zf⟩ := integrable_mul_Icc_real PZ hPZ hf hfI
    obtain ⟨izrtc, i1zrtc⟩ := integrable_mul_Icc_real PZ hPZ
      (measurable_rtcScore p₀ t₀ measurable_id) (rtcScore_mem_Icc hp₀_Icc t₀ id)
    rcases eq_or_lt_of_le ht₀_Icc.2 with ht₀_one | ht₀_lt_one
    · have hc_zero : c = 0 := by
        have hA0 : A = 0 := by
          dsimp [A]
          rw [ht₀_one, Measure.restrict_eq_zero.mpr h1_null, integral_zero_measure]
        have hB0 : B = 0 := by simp [B, ht₀_one]
        linarith [hc_range.1, hc_range.2]
      have h_one_sub_zero : ∫ z, (1 - z) * f z ∂PZ = 0 :=
        le_antisymm (hfc.trans hc_zero.le) (integral_nonneg_of_ae (hPZ.mono fun z hz =>
          mul_nonneg (sub_nonneg.mpr hz.2) (hfI z).1))
      have h_ae_zero : (fun z => (1 - z) * f z) =ᵐ[PZ] 0 := by
        rw [← integral_eq_zero_iff_of_nonneg_ae
          (hPZ.mono fun z hz => mul_nonneg (sub_nonneg.mpr hz.2) (hfI z).1) i1zf]
        exact h_one_sub_zero
      refine integral_mono_ae izf izrtc ?_
      filter_upwards [hPZ, h_ae_zero] with z hz hfz0
      rcases eq_or_lt_of_le hz.2 with rfl | hlt
      · have hp₀_one : p₀ = 1 := by simp [p₀, B, ht₀_one]
        simp only [rtcScore_def, id_eq, ht₀_one, ↓reduceIte, hp₀_one, mul_one]
        simpa using (hfI 1).2
      · have hf0 : f z = 0 := (mul_eq_zero.mp hfz0).resolve_left (sub_pos.mpr hlt).ne'
        rw [hf0, mul_zero]
        exact mul_nonneg hz.1 (rtcScore_mem_Icc hp₀_Icc t₀ id z).1
    · have h_int_ineq :
          t₀ * (∫ z, (1 - z) * rtcScore p₀ t₀ id z ∂PZ - ∫ z, (1 - z) * f z ∂PZ) ≤
            (1 - t₀) * (∫ z, z * rtcScore p₀ t₀ id z ∂PZ - ∫ z, z * f z ∂PZ) := by
        rw [← integral_sub i1zrtc i1zf, ← integral_sub izrtc izf,
          ← integral_const_mul t₀, ← integral_const_mul (1 - t₀)]
        exact integral_mono ((i1zrtc.sub i1zf).const_mul t₀)
          ((izrtc.sub izf).const_mul (1 - t₀)) (pointwise_neyman_pearson_ineq p₀ t₀ hfI)
      have h_lhs_nonneg :
          0 ≤ t₀ * (∫ z, (1 - z) * rtcScore p₀ t₀ id z ∂PZ - ∫ z, (1 - z) * f z ∂PZ) :=
        mul_nonneg ht₀_Icc.1 (by linarith [h_rtc_feas, hfc])
      have h_diff_nonneg : 0 ≤ ∫ z, z * rtcScore p₀ t₀ id z ∂PZ - ∫ z, z * f z ∂PZ :=
        nonneg_of_mul_nonneg_right (h_lhs_nonneg.trans h_int_ineq) (sub_pos.mpr ht₀_lt_one)
      linarith

/-- Characterization of optimal solutions to the Neyman--Pearson problem on `[0, 1]`
(`lemma:opt_problem` in `appendix.tex`): whenever the optimization problem admits a solution,
it admits a solution that is a stochastic threshold function. -/
theorem exists_stochastic_threshold_sol_of_opt (PZ : Measure ℝ) [IsProbabilityMeasure PZ]
    (hPZ : ∀ᵐ z ∂PZ, z ∈ Set.Icc (0 : ℝ) 1) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (f₀ : ℝ → ℝ) (hf₀ : Measurable f₀) (hf₀I : ∀ z, f₀ z ∈ Set.Icc (0 : ℝ) 1)
    (hfeas₀ : ∫ z, (1 - z) * f₀ z ∂PZ ≤ c)
    (hopt₀ : ∀ g : ℝ → ℝ, Measurable g → (∀ z, g z ∈ Set.Icc (0 : ℝ) 1) →
      ∫ z, (1 - z) * g z ∂PZ ≤ c → ∫ z, z * g z ∂PZ ≤ ∫ z, z * f₀ z ∂PZ) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ z, (1 - z) * rtcScore p t id z ∂PZ ≤ c ∧
      (∀ g : ℝ → ℝ, Measurable g → (∀ z, g z ∈ Set.Icc (0 : ℝ) 1) →
        ∫ z, (1 - z) * g z ∂PZ ≤ c →
        ∫ z, z * g z ∂PZ ≤ ∫ z, z * rtcScore p t id z ∂PZ) ∧
      ∫ z, z * rtcScore p t id z ∂PZ = ∫ z, z * f₀ z ∂PZ := by
  obtain ⟨p, hp, t, ht, hfeas, hopt⟩ := exists_rtc_opt_of_Icc PZ hPZ hc
  refine ⟨p, hp, t, ht, hfeas, hopt, le_antisymm ?_ (hopt f₀ hf₀ hf₀I hfeas₀)⟩
  exact hopt₀ (rtcScore p t id) (measurable_rtcScore p t measurable_id)
    (rtcScore_mem_Icc hp t id) hfeas

/-- Generalized Bayes Optimality Theorem (`thm:generalized_bayes` in `main.tex`): for any CMM `M`
and any stochastic classifier `s`, there exists a regression-thresholding classifier
`rtc p t hp ht η hη` achieving `M`-value at least that of `s`. -/
theorem generalized_bayes_optimality {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    {M : ConfusionMatrix → ℝ} (hM : IsCMM M) (s : StochasticClassifier X) :
    ∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      M (confusionMatrixOf PX η hη hηI s) ≤
        M (confusionMatrixOf PX η hη hηI (rtc p t hp ht η hη)) := by
  obtain ⟨f, hf, hfI, hcm⟩ := regression_based_classifier PX η hη hηI s
  let PZ : Measure ℝ := PX.map η
  have hPZ_Icc : ∀ᵐ z ∂PZ, z ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_iff hη.aemeasurable measurableSet_Icc).mpr (ae_of_all _ hηI)
  let c : ℝ := ∫ x, (1 - η x) * f (η x) ∂PX
  have hc_Icc : c ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun x => mul_nonneg (sub_nonneg.mpr (hηI x).2) (hfI (η x)).1, ?_⟩
    calc
      c ≤ ∫ _ : X, (1 : ℝ) ∂PX :=
          integral_mono (integrable_unit_prod_gb PX (measurable_const.sub hη) (hf.comp hη)
              (fun y => ⟨sub_nonneg.mpr (hηI y).2, sub_le_self 1 (hηI y).1⟩) (fun y => hfI (η y)))
            (integrable_const 1)
            (fun x => (mul_le_of_le_one_left (hfI (η x)).1 (sub_le_self 1 (hηI x).1)).trans
              (hfI (η x)).2)
      _ = 1 := by simp
  obtain ⟨p, hp, t, ht, hfeas_pz, hopt_pz⟩ := exists_rtc_opt_of_Icc PZ hPZ_Icc hc_Icc
  have h_pull (g : ℝ → ℝ) (hg : Measurable g) :
      ∫ z, z * g z ∂PZ = ∫ x, η x * g (η x) ∂PX ∧
      ∫ z, (1 - z) * g z ∂PZ = ∫ x, (1 - η x) * g (η x) ∂PX :=
    ⟨integral_map hη.aemeasurable (by fun_prop), integral_map hη.aemeasurable (by fun_prop)⟩
  have hrtc_pull := h_pull (rtcScore p t id) (measurable_rtcScore p t measurable_id)
  have hf_pull := h_pull f hf
  have hrtc_comp : ∀ x, rtcScore p t id (η x) = rtcScore p t η x := fun x => by
    simp [rtcScore_def]
  have hfp_le : (confusionMatrixOf PX η hη hηI (rtc p t hp ht η hη)).fp ≤
      (confusionMatrixOf PX η hη hηI (StochasticClassifier.comp η hη f hf hfI)).fp := by
    simp only [confusionMatrixOf_fp, rtc_apply, StochasticClassifier.comp_apply]
    simp_rw [← hrtc_comp]
    rw [← hrtc_pull.2]
    exact hfeas_pz
  have htp_ge : (confusionMatrixOf PX η hη hηI (StochasticClassifier.comp η hη f hf hfI)).tp ≤
      (confusionMatrixOf PX η hη hηI (rtc p t hp ht η hη)).tp := by
    simp only [confusionMatrixOf_tp, rtc_apply, StochasticClassifier.comp_apply]
    simp_rw [← hrtc_comp]
    rw [← hrtc_pull.1, ← hf_pull.1]
    exact hopt_pz f hf hfI hf_pull.2.le
  refine ⟨p, hp, t, ht, ?_⟩
  rw [← hcm]
  exact cmm_le_of_fp_le_of_tp_ge PX η hη hηI hM hfp_le htp_ge

/-- Generalized Bayes argmax statement (`thm:generalized_bayes_app` in `appendix.tex`): if some
stochastic classifier maximizes a CMM `M`, then an RTC on `η` maximizes `M`. -/
theorem generalized_bayes_argmax {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    {M : ConfusionMatrix → ℝ} (hM : IsCMM M) (sStar : StochasticClassifier X)
    (hmax : ∀ s : StochasticClassifier X,
      M (confusionMatrixOf PX η hη hηI s) ≤ M (confusionMatrixOf PX η hη hηI sStar)) :
    ∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      ∀ s : StochasticClassifier X,
        M (confusionMatrixOf PX η hη hηI s) ≤
          M (confusionMatrixOf PX η hη hηI (rtc p t hp ht η hη)) := by
  obtain ⟨p, hp, t, ht, hle⟩ := generalized_bayes_optimality PX η hη hηI hM sStar
  exact ⟨p, hp, t, ht, fun s => (hmax s).trans hle⟩

/-- Set-theoretic `argmax` formulation of `thm:generalized_bayes_app`. -/
theorem generalized_bayes_argmax_nonempty {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    {M : ConfusionMatrix → ℝ} (hM : IsCMM M)
    (hne : ({ s : StochasticClassifier X | ∀ s' : StochasticClassifier X,
      M (confusionMatrixOf PX η hη hηI s') ≤ M (confusionMatrixOf PX η hη hηI s) }).Nonempty) :
    ∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      rtc p t hp ht η hη ∈ { s : StochasticClassifier X | ∀ s' : StochasticClassifier X,
        M (confusionMatrixOf PX η hη hηI s') ≤ M (confusionMatrixOf PX η hη hηI s) } := by
  obtain ⟨sStar, hsStar⟩ := hne
  exact generalized_bayes_argmax PX η hη hηI hM sStar hsStar

end NeymanPearsonAndGeneralizedBayes

end Papers.arxiv_2107_01777
